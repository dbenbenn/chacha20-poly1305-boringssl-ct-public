#!/usr/bin/env python3
"""Write lib/Def_ChachaPolyCt_Elf.lean: the driver's static ELF (stripped) as 256-byte chunks, its
byte function, and the image `ElfImage.parse` makes of it (`scriptImg`, computed here by mirroring
upstream v0.80.0's `parseProgramHeader`; statement `scriptElf_parse` asks the two to agree).
Usage: make_elf_bundle.py [ELF]   (default driver/script.elf, the stripped executable)

Why chunks (q758, 2026-12-11): the earlier one-String hex encoding cannot be computed with at the
verifier's limits (one byte: > 7 GB). With `scriptElf := (List.range scriptElfLen).map scriptElfAt`
the length and every `getD` rewrite by `List` lemmas, and `scriptElfAt k` costs one lookup in a
short list of `Nat`s."""
import hashlib, pathlib, struct, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
elf = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / 'driver/script.elf').read_bytes()
h = hashlib.sha256(elf).hexdigest()
CH = 256
chunks = [elf[i:i + CH] for i in range(0, len(elf), CH)]
PAGE = 0x1000
up = lambda x: (x + PAGE - 1) // PAGE * PAGE
down = lambda x: x // PAGE * PAGE

# --- mirror ElfImage.parse (program headers only; the stripped file has no SHT_SYMTAB) ---
fsize = len(elf)
e_entry, e_phoff = struct.unpack_from('<QQ', elf, 24)
e_phnum, = struct.unpack_from('<H', elf, 56)
e_shoff, = struct.unpack_from('<Q', elf, 40)
e_shnum, = struct.unpack_from('<H', elf, 60)
for i in range(e_shnum):
    assert struct.unpack_from('<I', elf, e_shoff + 64 * i + 4)[0] != 2, 'not stripped: SHT_SYMTAB present'
regions, phdr_vaddr, max_end = [], 0, 0
ph_bytes = e_phnum * 56
for i in range(e_phnum):
    t, fl, off, va, pa, fs, ms, al = struct.unpack_from('<IIQQQQQQ', elf, e_phoff + 56 * i)
    if t == 6:
        phdr_vaddr = va
        continue
    if t != 1 or ms == 0:
        assert t in (0, 4, 7, 0x6474e550, 0x6474e551, 0x6474e552, 0x6474e553, 0x70000002), t
        continue
    perm = (bool(fl & 4), bool(fl & 2), bool(fl & 1))
    ps, lead, pe = down(va), va - down(va), up(va + ms)
    size = pe - ps
    fstart = off - lead
    if fs == ms:
        avail = min(size, fsize - fstart)
        flen, pad = avail, size - avail
    else:
        assert fs > 0
        flen, pad = (off + fs) - fstart, pe - (va + fs)
    nonanon = up(va + fs) - ps if fs > 0 else 0
    regions.append(dict(start=ps, perm=perm, fstart=fstart, flen=flen, pad=pad, nonanon=nonanon))
    if phdr_vaddr == 0:
        fms = off - lead if off >= lead and fs > 0 else off
        if fms <= e_phoff and e_phoff + ph_bytes <= off + fs:
            phdr_vaddr = ps + (e_phoff - fms) + (lead if fms == off else 0)
    max_end = max(max_end, pe)
regions.sort(key=lambda r: r['start'])

def perm_lean(p):
    return '{ r := %s, w := %s, x := %s }' % tuple('true' if b else 'false' for b in p)

def region_lean(r):
    b = f'fileBytes {r["fstart"]:#x} {r["flen"]:#x}'
    if r['pad']:
        b += f' ++ List.replicate {r["pad"]:#x} 0#8'
    return (f'  {{ start := {r["start"]:#x}#64, perm := {perm_lean(r["perm"])},\n'
            f'    bytes := {b}, nonAnonLen := {r["nonanon"]:#x} }}')

chunk_lines = ',\n  '.join(hex(int.from_bytes(c, 'little')) for c in chunks)
regions_lean = ',\n'.join(region_lean(r) for r in regions)
out = f'''import Definitions.Def_Arm64v080_Process_Types

/-!
# The constant-time driver's executable

`scriptElf` is the static AArch64 Linux executable (`ET_EXEC`) of the script driver, byte for
byte: {len(elf):,} bytes, sha256 `{h}`.
It is built by `driver/build.sh` of the mission's public repository from `driver/script.c`, BoringSSL at
commit 18d1ab4f (`libcrypto.a`, compiled with `rust-obj2lean print-cflags`) and musl 1.2.5
(`crt1.o`, `crti.o`, `libc.a`, `crtn.o` of Rust 1.98.1's `aarch64-unknown-linux-musl`
self-contained sysroot), linked by zig 0.16's `ld.lld` with `--gc-sections`, then stripped of its
symbol table (`strip --strip-all`, GNU binutils 2.46; the loaded segments are unchanged except
the ELF header's section-table fields, which the code never reads; upstream's semantics do not
use symbols).

Encoding: the file in {CH}-byte little-endian chunks (`scriptElfChunks`, the last one short);
`scriptElfAt k` is byte `k`; `scriptElf` lists them.

`scriptImg` is the image upstream's loader makes of the file (`ElfImage.parse`): its `PT_LOAD`
segments, page-aligned, each the file bytes it maps followed by zeros. Statement
`scriptElf_parse` asks `ElfImage.parse scriptElf = .ok scriptImg`.
-/

namespace ChachaPolyCt

open Arm64 Arm64.Process

/-- The file, {CH} bytes per number (byte `j` of a chunk is bits `8j`–`8j+7`). -/
def scriptElfChunks : List Nat := [
  {chunk_lines}]

/-- The file's length in bytes. -/
def scriptElfLen : Nat := {len(elf)}

/-- Byte `k` of the file (0 past its end). -/
def scriptElfAt (k : Nat) : BitVec 8 :=
  BitVec.ofNat 8 ((scriptElfChunks.getD (k / {CH}) 0) >>> (8 * (k % {CH})))

/-- The executable's bytes. -/
def scriptElf : List (BitVec 8) := (List.range scriptElfLen).map scriptElfAt

/-- `n` bytes of the file from offset `off`. -/
def fileBytes (off n : Nat) : List (BitVec 8) := (List.range n).map fun i => scriptElfAt (off + i)

/-- The image `ElfImage.parse scriptElf` makes: entry {e_entry:#x}, program headers at
{phdr_vaddr:#x}, {len(regions)} `PT_LOAD` regions in ascending order, program break {max_end:#x}, no
symbols. -/
def scriptImg : ElfImage where
  entry := {e_entry:#x}#64
  phdrVaddr := {phdr_vaddr:#x}#64
  phent := 56
  phnum := {e_phnum}
  segments := [
{regions_lean}]
  brkStart := {max_end:#x}#64
  symbols := []

end ChachaPolyCt
'''
(ROOT / 'lib/Def_ChachaPolyCt_Elf.lean').write_text(out)
print(f'wrote lib/Def_ChachaPolyCt_Elf.lean: {len(elf)} bytes, sha256 {h}, {len(chunks)} chunks, '
      f'{len(regions)} regions, {len(out)} chars')
for r in regions:
    print(f"  region {r['start']:#x} perm {r['perm']} file[{r['fstart']:#x}+{r['flen']:#x}] pad {r['pad']:#x}")
