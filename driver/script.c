/* Script driver v3: executes a PUBLIC script of BoringSSL EVP_AEAD calls given on argv, reading
 * every SECRET (keys, nonces, AD, inputs, tags) from stdin in script order, and covering every
 * public function of the ChaCha20-Poly1305 / XChaCha20-Poly1305 AEAD API.
 * No fixed caps: buffers are malloc'd per call at the sizes the script names, and the context table
 * grows on the heap; the only bound is memory (the statement's `pre` bounds it by a function of the
 * public script).
 *
 * Fields are decimal; a LIST is "-" (empty) or comma-separated decimals. A = c (ChaCha20-Poly1305)
 * or x (XChaCha20-Poly1305). K key length, T tag length (0 = default), N nonce length, AD/IN/EX
 * byte counts, MO/MT output buffer sizes. ":p" = in place (out == in). S = a slot index.
 *   new:A:K:T            EVP_AEAD_CTX_new; status byte
 *   init:A:K:T           EVP_AEAD_CTX_init on caller storage (OPENSSL_malloc'd); status byte
 *   initd:A:K:T:D        EVP_AEAD_CTX_init_with_direction, D = o (open) or s (seal); status byte
 *       new/init/initd read K key bytes and take the LOWEST free slot (else append); on failure
 *       the slot stays free.
 *   zero:S               EVP_AEAD_CTX_zero; the slot is then only good for `aead` and `free`
 *   free:S               EVP_AEAD_CTX_free (new) or EVP_AEAD_CTX_cleanup + OPENSSL_free (init/initd)
 *   seal:S:N:AD:IN:MO[:p]          EVP_AEAD_CTX_seal into an MO-byte buffer
 *   open:S:N:AD:IN:MO[:p]          EVP_AEAD_CTX_open into an MO-byte buffer
 *       status byte; on success the out_len output bytes
 *   scatter:S:N:AD:IN:EX:MT[:p]    EVP_AEAD_CTX_seal_scatter (extra_in EX bytes, out_tag MT bytes)
 *       status; on success IN output bytes, then the out_tag_len tag bytes
 *   gather:S:N:AD:IN:T[:p]         EVP_AEAD_CTX_open_gather with a T-byte tag; status; IN bytes
 *   sealv:S:N:MT:ADLIST:IOLIST[:p] EVP_AEAD_CTX_sealv: AD chunks and iovecs of the listed sizes;
 *       status; on success every iovec's output, then the tag
 *   openv:S:N:ADLIST:IOLIST[:p]    EVP_AEAD_CTX_openv (the tag is the trailing bytes of the iovecs);
 *       status; on success out_total_bytes (8 bytes LE) and that many bytes of output
 *   openvd:S:N:T:ADLIST:IOLIST[:p] EVP_AEAD_CTX_openv_detached with a T-byte tag; status; outputs
 *   aead:S               EVP_AEAD_CTX_aead: 1 byte, 0 NULL, 1 ChaCha20-Poly1305, 2 XChaCha, 3 other
 *   getiv:S              EVP_AEAD_CTX_get_iv: status byte (+ 8-byte length and the IV if ok)
 *   taglen:S:IN:EX       EVP_AEAD_CTX_tag_len (IN, EX up to 2^64-1): status + 8-byte LE value
 *   query:A              EVP_AEAD_key_length, _nonce_length, _max_overhead, _max_tag_len: 4 x 8 bytes
 *   err                  ERR_get_error(), 4 bytes little-endian
 *   clear                ERR_clear_error()
 * Stdin order within a call: key; or nonce, then the AD chunks, then the inputs (iovecs in order),
 * then extra_in, then the tag.
 * Exit: 0 after the whole script; 2 on a malformed script, a use of a zeroed or free slot, or short
 * stdin; 3 if an allocation returns NULL (all public).
 * Every buffer that held a secret, and the caller storage of an `init` context, is released with
 * OPENSSL_free (which wipes it): musl mallocng's enframe branches on stale bytes of reused memory,
 * so a plain free() of secret data makes later malloc calls secret-dependent; and
 * EVP_AEAD_CTX_cleanup leaves the ChaCha key in the storage (its cleanup hook is empty). */
#include <openssl/aead.h>
#include <openssl/err.h>
#include <openssl/mem.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define MAXLEN ((size_t)1 << 40) /* parse bound for buffer sizes (no overflow in sums below) */
enum { FREE = 0, LIVE = 1, ZEROED = 2 };
struct slot { EVP_AEAD_CTX *ctx; unsigned char heap, live; };
static struct slot *slots;
static size_t nslots, cap;

static int read_all(unsigned char *p, size_t n) {
  while (n > 0) { ssize_t r = read(0, p, n); if (r <= 0) return 0; p += r; n -= (size_t)r; }
  return 1;
}
static int write_all(const unsigned char *p, size_t n) {
  while (n > 0) { ssize_t w = write(1, p, n); if (w <= 0) return 0; p += w; n -= (size_t)w; }
  return 1;
}
static int write_u64(uint64_t v) {
  unsigned char b[8];
  for (int i = 0; i < 8; i++) b[i] = (unsigned char)(v >> (8 * i));
  return write_all(b, 8);
}
static int status(int ok) { unsigned char b = (unsigned char)(ok != 0); return write_all(&b, 1); }

/* a decimal field ending at ':', ',' or NUL, at most `max`; returns the delimiter, or 0 */
static const char *num(const char *s, size_t *v, size_t max) {
  size_t x = 0; int any = 0;
  for (; *s >= '0' && *s <= '9'; s++) {
    size_t d = (size_t)(*s - '0');
    if (x > (max - d) / 10) return 0;
    x = x * 10 + d; any = 1;
  }
  if (!any || (*s != ':' && *s != ',' && *s != 0)) return 0;
  *v = x; return s;
}
/* `:field` -> value; advances *p past it */
static int field(const char **p, size_t *v, size_t max) {
  if (**p != ':') return 0;
  const char *q = num(*p + 1, v, max);
  if (!q) return 0;
  *p = q; return 1;
}
/* `:LIST` -> heap array of sizes; "-" is the empty list */
static int list(const char **p, size_t **out, size_t *n) {
  if (**p != ':') return 0;
  const char *s = *p + 1; size_t k = 0, c = 0; size_t *a = 0;
  if (*s == '-') { *p = s + 1; *out = 0; *n = 0; return **p == ':' || **p == 0; }
  for (;;) {
    size_t v; const char *q = num(s, &v, MAXLEN);
    if (!q) { free(a); return 0; }
    if (k == c) {
      size_t nc = c ? 2 * c : 4; size_t *na = realloc(a, nc * sizeof *na);
      if (!na) { free(a); exit(3); }
      a = na; c = nc;
    }
    a[k++] = v; s = q;
    if (*s != ',') break;
    s++;
  }
  *p = s; *out = a; *n = k; return 1;
}
/* optional trailing ":p"; returns -1 if anything else follows */
static int inplace_tail(const char *p) {
  if (*p == 0) return 0;
  return strcmp(p, ":p") ? -1 : 1;
}
static const EVP_AEAD *aead_of(char a) {
  return a == 'c' ? EVP_aead_chacha20_poly1305() : a == 'x' ? EVP_aead_xchacha20_poly1305() : 0;
}
/* the slot named by `:S` that is LIVE (or, with any_state, LIVE or ZEROED) */
static long slot_field(const char **p, int any_state) {
  size_t s;
  if (!field(p, &s, MAXLEN) || s >= nslots) return -1;
  if (slots[s].live != LIVE && !(any_state && slots[s].live == ZEROED)) return -1;
  return (long)s;
}
static unsigned char *xalloc(size_t n) {
  unsigned char *b = OPENSSL_malloc(n ? n : 1);
  if (!b) exit(3);
  return b;
}
/* reads n secret bytes into a fresh buffer of size max(n, room) */
static unsigned char *secret(size_t n, size_t room) {
  unsigned char *b = xalloc(n > room ? n : room);
  if (!read_all(b, n)) exit(2);
  return b;
}
static size_t sum(const size_t *a, size_t n) { size_t t = 0; for (size_t i = 0; i < n; i++) t += a[i]; return t; }

static int do_new(const char *t) {
  int kind = t[0] == 'n' ? 0 : t[4] == 'd' ? 2 : 1; /* new, init, initd */
  const char *p = t + (kind == 0 ? 3 : kind == 1 ? 4 : 5);
  if (*p != ':' || !p[1]) return 0;
  const EVP_AEAD *ae = aead_of(p[1]);
  p += 2;
  size_t k, tl, dir = 0;
  if (!ae || !field(&p, &k, MAXLEN) || !field(&p, &tl, MAXLEN)) return 0;
  if (kind == 2) {
    if (p[0] != ':' || (p[1] != 'o' && p[1] != 's')) return 0;
    dir = p[1] == 's'; p += 2;
  }
  if (*p) return 0;
  size_t s = 0;
  while (s < nslots && slots[s].live != FREE) s++;
  if (s == nslots) {
    if (nslots == cap) {
      size_t nc = cap ? 2 * cap : 4;
      struct slot *ns = realloc(slots, nc * sizeof *ns);
      if (!ns) exit(3);
      slots = ns; cap = nc;
    }
    slots[nslots++].live = FREE;
  }
  unsigned char *key = secret(k, 0);
  struct slot *sl = &slots[s];
  int ok;
  sl->heap = kind == 0;
  if (kind == 0) { sl->ctx = EVP_AEAD_CTX_new(ae, key, k, tl); ok = sl->ctx != 0; }
  else {
    sl->ctx = (EVP_AEAD_CTX *)xalloc(sizeof *sl->ctx);
    ok = kind == 1 ? EVP_AEAD_CTX_init(sl->ctx, ae, key, k, tl, 0)
                   : EVP_AEAD_CTX_init_with_direction(sl->ctx, ae, key, k, tl,
                                                      dir ? evp_aead_seal : evp_aead_open);
    if (!ok) { OPENSSL_free(sl->ctx); sl->ctx = 0; }
  }
  OPENSSL_free(key);
  sl->live = ok ? LIVE : FREE;
  if (!status(ok)) exit(2);
  return 1;
}

static int do_seal_open(const char *t, int sealing) {
  const char *p = t + 4;
  long s = slot_field(&p, 0);
  size_t nl, ad, in, mo;
  if (s < 0 || !field(&p, &nl, MAXLEN) || !field(&p, &ad, MAXLEN) || !field(&p, &in, MAXLEN) ||
      !field(&p, &mo, MAXLEN))
    return 0;
  int ip = inplace_tail(p);
  if (ip < 0) return 0;
  unsigned char *nonce = secret(nl, 0), *a = secret(ad, 0);
  unsigned char *inb = secret(in, ip ? mo : 0);
  unsigned char *o = ip ? inb : xalloc(mo);
  size_t ol = 0;
  int ok = sealing ? EVP_AEAD_CTX_seal(slots[s].ctx, o, &ol, mo, nonce, nl, inb, in, a, ad)
                   : EVP_AEAD_CTX_open(slots[s].ctx, o, &ol, mo, nonce, nl, inb, in, a, ad);
  if (!status(ok) || (ok && !write_all(o, ol))) exit(2);
  if (!ip) OPENSSL_free(o);
  OPENSSL_free(inb); OPENSSL_free(a); OPENSSL_free(nonce);
  return 1;
}

static int do_scatter(const char *t) {
  const char *p = t + 7;
  long s = slot_field(&p, 0);
  size_t nl, ad, in, ex, mt;
  if (s < 0 || !field(&p, &nl, MAXLEN) || !field(&p, &ad, MAXLEN) || !field(&p, &in, MAXLEN) ||
      !field(&p, &ex, MAXLEN) || !field(&p, &mt, MAXLEN))
    return 0;
  int ip = inplace_tail(p);
  if (ip < 0) return 0;
  unsigned char *nonce = secret(nl, 0), *a = secret(ad, 0), *inb = secret(in, 0);
  unsigned char *exb = secret(ex, 0);
  unsigned char *o = ip ? inb : xalloc(in), *tag = xalloc(mt);
  size_t tl = 0;
  int ok = EVP_AEAD_CTX_seal_scatter(slots[s].ctx, o, tag, &tl, mt, nonce, nl, inb, in, exb, ex, a, ad);
  if (!status(ok) || (ok && (!write_all(o, in) || !write_all(tag, tl)))) exit(2);
  OPENSSL_free(tag);
  if (!ip) OPENSSL_free(o);
  OPENSSL_free(exb); OPENSSL_free(inb); OPENSSL_free(a); OPENSSL_free(nonce);
  return 1;
}

static int do_gather(const char *t) {
  const char *p = t + 6;
  long s = slot_field(&p, 0);
  size_t nl, ad, in, tl;
  if (s < 0 || !field(&p, &nl, MAXLEN) || !field(&p, &ad, MAXLEN) || !field(&p, &in, MAXLEN) ||
      !field(&p, &tl, MAXLEN))
    return 0;
  int ip = inplace_tail(p);
  if (ip < 0) return 0;
  unsigned char *nonce = secret(nl, 0), *a = secret(ad, 0), *inb = secret(in, 0);
  unsigned char *tag = secret(tl, 0);
  unsigned char *o = ip ? inb : xalloc(in);
  int ok = EVP_AEAD_CTX_open_gather(slots[s].ctx, o, nonce, nl, inb, in, tag, tl, a, ad);
  if (!status(ok) || (ok && !write_all(o, in))) exit(2);
  if (!ip) OPENSSL_free(o);
  OPENSSL_free(tag); OPENSSL_free(inb); OPENSSL_free(a); OPENSSL_free(nonce);
  return 1;
}

/* sealv / openv / openvd: kind 0, 1, 2 */
static int do_vec(const char *t, int kind) {
  const char *p = t + (kind == 0 ? 5 : kind == 1 ? 5 : 6);
  long s = slot_field(&p, 0);
  size_t nl, mt = 0, tl = 0, *adl = 0, nad = 0, *iol = 0, nio = 0;
  if (s < 0 || !field(&p, &nl, MAXLEN)) return 0;
  if (kind == 0 && !field(&p, &mt, MAXLEN)) return 0;
  if (kind == 2 && !field(&p, &tl, MAXLEN)) return 0;
  if (!list(&p, &adl, &nad)) return 0;
  if (!list(&p, &iol, &nio)) { free(adl); return 0; }
  int ip = inplace_tail(p);
  if (ip < 0) { free(adl); free(iol); return 0; }
  unsigned char *nonce = secret(nl, 0);
  CRYPTO_IVEC *av = (CRYPTO_IVEC *)xalloc(nad * sizeof *av);
  for (size_t i = 0; i < nad; i++) { av[i].in = secret(adl[i], 0); av[i].len = adl[i]; }
  CRYPTO_IOVEC *iv = (CRYPTO_IOVEC *)xalloc(nio * sizeof *iv);
  for (size_t i = 0; i < nio; i++) {
    unsigned char *b = secret(iol[i], 0);
    iv[i].in = b; iv[i].out = ip ? b : xalloc(iol[i]); iv[i].len = iol[i];
  }
  unsigned char *tag = kind == 0 ? xalloc(mt) : kind == 2 ? secret(tl, 0) : 0;
  size_t olen = 0;
  int ok = kind == 0 ? EVP_AEAD_CTX_sealv(slots[s].ctx, iv, nio, tag, &olen, mt, nonce, nl, av, nad)
         : kind == 1 ? EVP_AEAD_CTX_openv(slots[s].ctx, iv, nio, &olen, nonce, nl, av, nad)
                     : EVP_AEAD_CTX_openv_detached(slots[s].ctx, iv, nio, nonce, nl, tag, tl, av, nad);
  if (!status(ok)) exit(2);
  if (ok) {
    if (kind == 1 && !write_u64(olen)) exit(2);
    size_t left = kind == 1 ? olen : sum(iol, nio);
    for (size_t i = 0; i < nio && left > 0; i++) {
      size_t w = iol[i] < left ? iol[i] : left;
      if (!write_all(iv[i].out, w)) exit(2);
      left -= w;
    }
    if (kind == 0 && !write_all(tag, olen)) exit(2);
  }
  if (tag) OPENSSL_free(tag);
  for (size_t i = 0; i < nio; i++) {
    if (!ip) OPENSSL_free(iv[i].out);
    OPENSSL_free((void *)iv[i].in);
  }
  for (size_t i = 0; i < nad; i++) OPENSSL_free((void *)av[i].in);
  OPENSSL_free(iv); OPENSSL_free(av); OPENSSL_free(nonce);
  free(adl); free(iol);
  return 1;
}

static int step(const char *t) {
  if (!strncmp(t, "new:", 4) || !strncmp(t, "init:", 5) || !strncmp(t, "initd:", 6)) return do_new(t);
  if (!strncmp(t, "seal:", 5)) return do_seal_open(t, 1);
  if (!strncmp(t, "open:", 5)) return do_seal_open(t, 0);
  if (!strncmp(t, "scatter:", 8)) return do_scatter(t);
  if (!strncmp(t, "gather:", 7)) return do_gather(t);
  if (!strncmp(t, "sealv:", 6)) return do_vec(t, 0);
  if (!strncmp(t, "openv:", 6)) return do_vec(t, 1);
  if (!strncmp(t, "openvd:", 7)) return do_vec(t, 2);
  if (!strncmp(t, "zero:", 5) || !strncmp(t, "free:", 5) || !strncmp(t, "aead:", 5) ||
      !strncmp(t, "getiv:", 6)) {
    int g = t[0] == 'g'; const char *p = t + (g ? 5 : 4);
    long s = slot_field(&p, t[0] != 'z' && !g);
    if (s < 0 || *p) return 0;
    struct slot *sl = &slots[s];
    if (t[0] == 'z') { EVP_AEAD_CTX_zero(sl->ctx); sl->live = ZEROED; }
    else if (t[0] == 'f') {
      if (sl->heap) EVP_AEAD_CTX_free(sl->ctx);
      else { EVP_AEAD_CTX_cleanup(sl->ctx); OPENSSL_free(sl->ctx); }
      sl->ctx = 0; sl->live = FREE;
    } else if (t[0] == 'a') {
      const EVP_AEAD *e = EVP_AEAD_CTX_aead(sl->ctx);
      unsigned char b = !e ? 0 : e == EVP_aead_chacha20_poly1305() ? 1
                      : e == EVP_aead_xchacha20_poly1305() ? 2 : 3;
      if (!write_all(&b, 1)) exit(2);
    } else {
      const uint8_t *iv = 0; size_t n = 0;
      int ok = EVP_AEAD_CTX_get_iv(sl->ctx, &iv, &n);
      if (!status(ok) || (ok && (!write_u64(n) || !write_all(iv, n)))) exit(2);
    }
    return 1;
  }
  if (!strncmp(t, "taglen:", 7)) {
    const char *p = t + 6;
    long s = slot_field(&p, 0);
    size_t in, ex, out = 0;
    if (s < 0 || !field(&p, &in, SIZE_MAX) || !field(&p, &ex, SIZE_MAX) || *p) return 0;
    int ok = EVP_AEAD_CTX_tag_len(slots[s].ctx, &out, in, ex);
    if (!status(ok) || !write_u64(out)) exit(2);
    return 1;
  }
  if (!strncmp(t, "query:", 6)) {
    const EVP_AEAD *ae = t[6] ? aead_of(t[6]) : 0;
    if (!ae || t[7]) return 0;
    if (!write_u64(EVP_AEAD_key_length(ae)) || !write_u64(EVP_AEAD_nonce_length(ae)) ||
        !write_u64(EVP_AEAD_max_overhead(ae)) || !write_u64(EVP_AEAD_max_tag_len(ae)))
      exit(2);
    return 1;
  }
  if (!strcmp(t, "err")) {
    unsigned v = (unsigned)ERR_get_error();
    unsigned char b[4] = {(unsigned char)v, (unsigned char)(v >> 8), (unsigned char)(v >> 16), (unsigned char)(v >> 24)};
    if (!write_all(b, 4)) exit(2);
    return 1;
  }
  if (!strcmp(t, "clear")) { ERR_clear_error(); return 1; }
  return 0;
}

int main(int argc, char **argv) {
  __asm__ volatile(".inst 0xd503415f" ::: "memory"); /* MSR DIT, #1 */
  for (int i = 1; i < argc; i++)
    if (!step(argv[i])) return 2;
  return 0;
}
