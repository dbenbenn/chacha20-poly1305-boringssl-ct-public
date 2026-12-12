"""Reference interpreter for script driver v3 (script.c), from RFC 8439, draft-irtf-cfrg-xchacha-03
and BoringSSL 18d1ab4f's documented and coded failure conditions (aead.cc.inc, e_chacha20poly1305.cc).

run(toks, stdin) -> (exit_code, stdout, verdicts, err_spans)
  verdicts:  one bool per authenticating call (open, gather, openv, openvd) that reaches the tag
             check or fails before it: True iff the call succeeds. This list is the public view's
             secret-dependent part.
  err_spans: (offset, 4) byte ranges of stdout holding ERR_get_error values, which this model does
             not predict (the battery compares them with qemu only).
Model of the build: ChaCha20-Poly1305 and XChaCha20-Poly1305 only, release build (NDEBUG), in which
the only aliasing check is same-index in/out of each iovec; the driver never aliases otherwise."""
import struct
import ref

MAXLEN = 1 << 40
SIZE_MAX = (1 << 64) - 1
MAX_OPEN_OVERHEAD = 320


class Malformed(Exception):
    pass


class ShortStdin(Exception):
    pass


def _num(s, mx):
    if not s or not s.isdigit():
        raise Malformed(s)
    v = int(s)
    if v > mx:
        raise Malformed(s)
    return v


def _list(s):
    if s == '-':
        return []
    return [_num(x, MAXLEN) for x in s.split(',')]


def _tail(fields, n):
    """fields after the n fixed ones: '' or 'p'"""
    rest = fields[n:]
    if not rest:
        return False
    if rest == ['p']:
        return True
    raise Malformed(':'.join(rest))


class Ctx:
    def __init__(self, aead, key, tag_len, heap):
        self.aead, self.key, self.tag_len, self.heap, self.state = aead, key, tag_len, heap, 'live'


def _keystream_seal(ctx, nonce, pt, ad):
    """(ciphertext, full 16-byte tag), or None if the nonce length is wrong"""
    if ctx.aead == 'c':
        if len(nonce) != 12:
            return None
        k, n = ctx.key, nonce
    else:
        if len(nonce) != 24:
            return None
        k, n = ref.hchacha20(ctx.key, nonce[:16]), b'\0\0\0\0' + nonce[16:]
    ct = ref.chacha20(k, 1, n, pt)
    return ct, ref._tag(k, n, ad, ct)


def _open_detached(ctx, nonce, ct, tag, ad):
    """plaintext or None (BoringSSL's chacha20_poly1305_openv_detached and its xchacha wrapper)"""
    if len(nonce) != (12 if ctx.aead == 'c' else 24):
        return None
    if len(tag) != ctx.tag_len:
        return None
    if ctx.aead == 'c':
        k, n = ctx.key, nonce
    else:
        k, n = ref.hchacha20(ctx.key, nonce[:16]), b'\0\0\0\0' + nonce[16:]
    if ref._tag(k, n, ad, ct)[:ctx.tag_len] != tag:
        return None
    return ref.chacha20(k, 1, n, ct)


def run(toks, stdin):
    out = bytearray()
    verdicts, err_spans = [], []
    slots = []
    pos = [0]

    def read(n):
        if pos[0] + n > len(stdin):
            raise ShortStdin()
        b = stdin[pos[0]:pos[0] + n]
        pos[0] += n
        return bytes(b)

    def slot(s, any_state=False):
        i = _num(s, MAXLEN)
        if i >= len(slots) or slots[i] is None:
            raise Malformed(s)
        c = slots[i]
        if c.state != 'live' and not (any_state and c.state == 'zeroed'):
            raise Malformed(s)
        return i, c

    def status(ok):
        out.append(1 if ok else 0)

    try:
        for t in toks:
            f = t.split(':')
            op = f[0]
            if op in ('new', 'init', 'initd'):
                n_fixed = 5 if op == 'initd' else 4
                if len(f) != n_fixed or f[1] not in ('c', 'x'):
                    raise Malformed(t)
                k, tl = _num(f[2], MAXLEN), _num(f[3], MAXLEN)
                if op == 'initd' and f[4] not in ('o', 's'):
                    raise Malformed(t)
                key = read(k)
                ok = k == 32 and tl <= 16
                if ok:
                    c = Ctx(f[1], key, tl or 16, op == 'new')
                    free = [i for i, x in enumerate(slots) if x is None]
                    if free:
                        slots[free[0]] = c
                    else:
                        slots.append(c)
                status(ok)
            elif op in ('seal', 'open'):
                if len(f) < 6:
                    raise Malformed(t)
                _, c = slot(f[1])
                nl, adl, inl, mo = (_num(x, MAXLEN) for x in f[2:6])
                _tail(f, 6)
                nonce, ad, inp = read(nl), read(adl), read(inl)
                if op == 'seal':
                    r = None
                    if mo >= inl and mo - inl >= c.tag_len:
                        r = _keystream_seal(c, nonce, inp, ad)
                    status(r is not None)
                    if r:
                        out.extend(r[0] + r[1][:c.tag_len])
                else:
                    pt = None
                    if inl >= c.tag_len and mo >= inl - c.tag_len:
                        pt = _open_detached(c, nonce, inp[:inl - c.tag_len], inp[inl - c.tag_len:], ad)
                    verdicts.append(pt is not None)
                    status(pt is not None)
                    if pt is not None:
                        out.extend(pt)
            elif op == 'scatter':
                if len(f) < 7:
                    raise Malformed(t)
                _, c = slot(f[1])
                nl, adl, inl, ex, mt = (_num(x, MAXLEN) for x in f[2:7])
                _tail(f, 7)
                nonce, ad, inp, exb = read(nl), read(adl), read(inl), read(ex)
                r = None
                if mt >= ex and mt - ex >= c.tag_len:
                    r = _keystream_seal(c, nonce, inp + exb, ad)
                status(r is not None)
                if r:
                    out.extend(r[0][:inl] + r[0][inl:] + r[1][:c.tag_len])
            elif op == 'gather':
                if len(f) < 6:
                    raise Malformed(t)
                _, c = slot(f[1])
                nl, adl, inl, tl = (_num(x, MAXLEN) for x in f[2:6])
                _tail(f, 6)
                nonce, ad, inp, tag = read(nl), read(adl), read(inl), read(tl)
                pt = None if tl > MAX_OPEN_OVERHEAD else _open_detached(c, nonce, inp, tag, ad)
                verdicts.append(pt is not None)
                status(pt is not None)
                if pt is not None:
                    out.extend(pt)
            elif op in ('sealv', 'openv', 'openvd'):
                nfix = {'sealv': 5, 'openv': 4, 'openvd': 5}[op]
                if len(f) < nfix + 1:
                    raise Malformed(t)
                _, c = slot(f[1])
                nl = _num(f[2], MAXLEN)
                extra = _num(f[3], MAXLEN) if op != 'openv' else None
                adls, iols = _list(f[nfix - 1]), _list(f[nfix])
                _tail(f, nfix + 1)
                nonce = read(nl)
                ad = b''.join(read(n) for n in adls)
                data = b''.join(read(n) for n in iols)
                if op == 'sealv':
                    r = _keystream_seal(c, nonce, data, ad) if extra >= c.tag_len else None
                    status(r is not None)
                    if r:
                        out.extend(r[0] + r[1][:c.tag_len])
                else:
                    if op == 'openvd':
                        tag = read(extra)
                        pt = None if extra > MAX_OPEN_OVERHEAD else _open_detached(c, nonce, data, tag, ad)
                    else:
                        pt = None
                        if len(data) >= c.tag_len:
                            cut = len(data) - c.tag_len
                            pt = _open_detached(c, nonce, data[:cut], data[cut:], ad)
                    verdicts.append(pt is not None)
                    status(pt is not None)
                    if pt is not None:
                        if op == 'openv':
                            out.extend(struct.pack('<Q', len(pt)))
                        out.extend(pt)
            elif op in ('zero', 'free', 'aead', 'getiv'):
                if len(f) != 2:
                    raise Malformed(t)
                i, c = slot(f[1], any_state=op in ('free', 'aead'))
                if op == 'zero':
                    c.state = 'zeroed'
                elif op == 'free':
                    slots[i] = None
                elif op == 'aead':
                    out.append(0 if c.state == 'zeroed' else 1 if c.aead == 'c' else 2)
                else:
                    status(False)
            elif op == 'taglen':
                if len(f) != 4:
                    raise Malformed(t)
                _, c = slot(f[1])
                inl, ex = _num(f[2], SIZE_MAX), _num(f[3], SIZE_MAX)
                ok = ex + c.tag_len <= SIZE_MAX
                status(ok)
                out.extend(struct.pack('<Q', ex + c.tag_len if ok else 0))
            elif op == 'query':
                if len(f) != 2 or f[1] not in ('c', 'x'):
                    raise Malformed(t)
                out.extend(struct.pack('<4Q', 32, 12 if f[1] == 'c' else 24, 16, 16))
            elif t == 'err':
                err_spans.append((len(out), 4))
                out.extend(b'\0\0\0\0')
            elif t == 'clear':
                pass
            else:
                raise Malformed(t)
    except Malformed:
        return 2, bytes(out), verdicts, err_spans
    except ShortStdin:
        return 2, bytes(out), verdicts, err_spans
    return 0, bytes(out), verdicts, err_spans
