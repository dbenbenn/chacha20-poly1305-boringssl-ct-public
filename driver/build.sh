#!/bin/sh
# Link the pilot driver statically (aarch64-linux-musl, ET_EXEC) against the ChaCha20-Poly1305
# mission's libcrypto.a (BoringSSL 18d1ab4f, rust-obj2lean print-cflags, unchanged in v0.80.0).
set -eu
cd "$(dirname "$0")"
ZIG=${ZIG:?set ZIG to zig 0.16.0}
API=${API:?set API to the output directory of build_libcrypto.sh}
CFLAGS="-target aarch64-linux-musl -mcpu=generic -O2 -g0 -fno-pic -fno-pie -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-common -ffunction-sections -fdata-sections -fno-ident"
"$ZIG" cc $CFLAGS -I"$API/src/include" -c script.c -o script.o
# Link with genuine musl 1.2.5 from Rust 1.98.1's aarch64-unknown-linux-musl self-contained sysroot
# (the libc.a upstream's VerifiedLibraries/Mallocng is extracted from), NOT zig's bundled libc,
# whose malloc is Zig's SmpAllocator (sched_getaffinity + udiv: varTime / divOp in the trace).
M=${MUSL_SYSROOT:?set MUSL_SYSROOT to Rust 1.98.1 aarch64-unknown-linux-musl lib/self-contained}
"$ZIG" cc -target aarch64-linux-musl -nostdlib -static -no-pie -Wl,--gc-sections -Wl,--build-id=none \
  -Wl,-z,max-page-size=4096 -o script-full.elf "$M/crt1.o" "$M/crti.o" script.o "$API/libcrypto.a" "$M/libc.a" "$M/crtn.o"
# Strip the symbol table (q758: upstream's semantics never read symbols, and parsing them is the
# costliest part of `ElfImage.parse`); the loaded bytes are unchanged except the ELF header's
# section-table fields.
STRIP=${STRIP:?set STRIP to an aarch64 binutils 2.46 strip}
"$STRIP" --strip-all -o script.elf script-full.elf
sha256sum script-full.elf script.elf
