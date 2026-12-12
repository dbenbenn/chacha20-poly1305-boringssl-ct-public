// q769: aliasing the Draft's ApiPre allows and BoringSSL does not support.
// ZIG=<zig 0.16> ; API=$API (driver/build_libcrypto.sh output)
// $ZIG cc -target aarch64-linux-musl -O2 -static -I$API/src/include alias.c $API/libcrypto.a -lc++ -o alias && qemu-aarch64 ./alias
// (API is the library `driver/script.elf` links.)
#include <openssl/aead.h>
#include <stdio.h>
#include <string.h>
int main(void) {
  unsigned char key[32] = {1}, nonce[12] = {2}, pt[256], ct[64], tag[64], out[64], ad[4] = {9};
  memset(pt, 0x5a, sizeof pt);
  EVP_AEAD_CTX c;
  if (!EVP_AEAD_CTX_init(&c, EVP_aead_chacha20_poly1305(), key, 32, 16, NULL)) return 2;
  size_t tl;
  EVP_AEAD_CTX_seal_scatter(&c, ct, tag, &tl, 16, nonce, 12, pt, 32, NULL, 0, ad, 4);
  /* control: open_gather with separate output */
  int r0 = EVP_AEAD_CTX_open_gather(&c, out, nonce, 12, ct, 32, tag, tl, ad, 4);
  unsigned char t2[64]; memcpy(t2, tag, 16);
  /* out == in_tag, disjoint from in */
  int r1 = EVP_AEAD_CTX_open_gather(&c, t2, nonce, 12, ct, 32, t2, tl, ad, 4);
  printf("control=%d out==tag=%d\n", r0, r1);
  /* vectored: out of chunk 0 starts at in of chunk 1 */
  unsigned char a[256], o1[128];
  size_t tl2;
  EVP_AEAD_CTX_seal_scatter(&c, a, tag, &tl2, 16, nonce, 12, pt, 128, NULL, 0, ad, 4);
  unsigned char c0[64], c1[64]; memcpy(c0, a, 64); memcpy(c1, a+64, 64);
  CRYPTO_IOVEC v[2] = {{c1, c0, 64}, {o1, c1, 64}};
  CRYPTO_IVEC av[1] = {{ad, 4}};
  unsigned char o0[64], d0[64], d1[64];
  memcpy(d0, a, 64); memcpy(d1, a + 64, 64);
  CRYPTO_IOVEC w[2] = {{o0, d0, 64}, {o1, d1, 64}};
  int r3 = EVP_AEAD_CTX_openv_detached(&c, w, 2, nonce, 12, tag, 16, av, 1);
  int r2 = EVP_AEAD_CTX_openv_detached(&c, v, 2, nonce, 12, tag, 16, av, 1);
  printf("iovec control=%d cross-iovec=%d\n", r3, r2);
  return 0;
}
