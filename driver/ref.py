"""Pure-Python RFC 8439 ChaCha20-Poly1305 and XChaCha20-Poly1305 (draft-irtf-cfrg-xchacha-03),
the reference model for the script battery."""
import struct
M32 = 0xffffffff
def _rotl(v, c): return ((v << c) & M32) | (v >> (32 - c))
def _qr(s, a, b, c, d):
    s[a] = (s[a] + s[b]) & M32; s[d] = _rotl(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & M32; s[b] = _rotl(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b]) & M32; s[d] = _rotl(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & M32; s[b] = _rotl(s[b] ^ s[c], 7)
def _rounds(s):
    for _ in range(10):
        _qr(s,0,4,8,12); _qr(s,1,5,9,13); _qr(s,2,6,10,14); _qr(s,3,7,11,15)
        _qr(s,0,5,10,15); _qr(s,1,6,11,12); _qr(s,2,7,8,13); _qr(s,3,4,9,14)
CONST = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]
def block(key, counter, nonce):
    init = CONST + list(struct.unpack('<8I', key)) + [counter & M32] + list(struct.unpack('<3I', nonce))
    s = init[:]; _rounds(s)
    return struct.pack('<16I', *[(a + b) & M32 for a, b in zip(s, init)])
def chacha20(key, counter, nonce, data):
    out = bytearray()
    for i in range(0, len(data), 64):
        ks = block(key, counter + i // 64, nonce)
        out += bytes(x ^ y for x, y in zip(data[i:i+64], ks))
    return bytes(out)
def poly1305(key, msg):
    r = int.from_bytes(key[:16], 'little') & 0x0ffffffc0ffffffc0ffffffc0fffffff
    s = int.from_bytes(key[16:], 'little'); p = (1 << 130) - 5; a = 0
    for i in range(0, len(msg), 16):
        n = int.from_bytes(msg[i:i+16] + b'\x01', 'little'); a = (a + n) * r % p
    return ((a + s) & ((1 << 128) - 1)).to_bytes(16, 'little')
def _pad(x): return b'\x00' * (-len(x) % 16)
def _tag(key, nonce, ad, ct):
    otk = block(key, 0, nonce)[:32]
    mac = ad + _pad(ad) + ct + _pad(ct) + struct.pack('<QQ', len(ad), len(ct))
    return poly1305(otk, mac)
def seal(key, nonce, pt, ad):
    ct = chacha20(key, 1, nonce, pt); return ct + _tag(key, nonce, ad, ct)
def open_(key, nonce, ct_tag, ad):
    if len(ct_tag) < 16: return None
    ct, tag = ct_tag[:-16], ct_tag[-16:]
    if _tag(key, nonce, ad, ct) != tag: return None
    return chacha20(key, 1, nonce, ct)
def hchacha20(key, nonce16):
    s = CONST + list(struct.unpack('<8I', key)) + list(struct.unpack('<4I', nonce16)); _rounds(s)
    return struct.pack('<8I', *(s[0:4] + s[12:16]))
def xseal(key, nonce24, pt, ad): return seal(hchacha20(key, nonce24[:16]), b'\0\0\0\0' + nonce24[16:], pt, ad)
def xopen(key, nonce24, ct, ad): return open_(hchacha20(key, nonce24[:16]), b'\0\0\0\0' + nonce24[16:], ct, ad)

if __name__ == '__main__':
    k = bytes(range(0x80, 0xa0)); n = bytes.fromhex('070000004041424344454647')
    ad = bytes.fromhex('50515253c0c1c2c3c4c5c6c7')
    pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."
    c = seal(k, n, pt, ad)
    assert c[-16:].hex() == '1ae10b594f09e26a7e902ecbd0600691' and c[:4].hex() == 'd31a8d34', c.hex()
    assert open_(k, n, c, ad) == pt
    # draft-irtf-cfrg-xchacha-03 A.3.1
    xk = bytes(range(0x80, 0xa0)); xn = bytes.fromhex('404142434445464748494a4b4c4d4e4f5051525354555657')
    xc = xseal(xk, xn, pt, ad)
    assert xc[:16].hex() == 'bd6d179d3e83d43b9576579493c0e939' and xc[-16:].hex() == 'c0875924c1c7987947deafd8780acf49', xc.hex()
    # HChaCha20 test vector 2.2.1
    hk = bytes(range(32)); hn = bytes.fromhex('000000090000004a0000000031415927')
    assert hchacha20(hk, hn).hex() == '82413b4227b27bfed30e42508a877d73a0f9e4d58a74a853c12ec41326d3ecdc'
    print('ref: RFC 8439 2.8.2, XChaCha A.3.1, HChaCha20 2.2.1 OK')
