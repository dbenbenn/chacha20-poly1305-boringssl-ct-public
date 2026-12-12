#!/bin/sh
# Compile all of BoringSSL's libcrypto at commit 18d1ab4f for AArch64 Linux (every `crypto` and `bcm`
# source and their linux-aarch64 assembly from gen/sources.json), with DeepMind's deterministic flags
# (`rust-obj2lean print-cflags`) plus BoringSSL's own (CMakeLists.txt: -DBORINGSSL_IMPLEMENTATION,
# -fno-strict-aliasing -fno-common -fvisibility=hidden, C++17), and -fno-exceptions -fno-rtti as for
# the Poly1305 object. Objects land in build/obj/<path>.o; libcrypto.a collects them.
set -eu
cd "$(dirname "$0")"
B=${BORINGSSL_SRC:?set BORINGSSL_SRC to a BoringSSL clone containing the commit below}
REV=18d1ab4f10edab007a1d297deadef93d38e659b8
ZIG=${ZIG:?set ZIG to zig 0.16.0}
R2L=${R2L:?set R2L to upstream arm64-semantics rust-obj2lean (tools/), commit 72cffaef}
JOBS=${JOBS:-8}
rm -rf build && mkdir -p build/src build/obj
git -C "$B" archive "$REV" | tar -x -C build/src
CFLAGS="$("$R2L" print-cflags) -DBORINGSSL_IMPLEMENTATION -fno-strict-aliasing -fno-common -fvisibility=hidden"
python3 - build/src/gen/sources.json > build/list.txt <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
for k in ('bcm', 'crypto'):
    for s in d[k]['srcs']:
        print(s)
    for s in d[k].get('asm', []):
        if s.endswith('-linux.S') and 'armv8' in s:
            print(s)
PY
export ZIG CFLAGS
xargs -P "$JOBS" -I{} sh -c 'o=build/obj/$(echo {} | tr / _).o; case {} in
  *.S) "$ZIG" cc $CFLAGS -Ibuild/src/include -c build/src/{} -o $o ;;
  *) "$ZIG" c++ $CFLAGS -std=c++17 -fno-exceptions -fno-rtti -Ibuild/src/include -c build/src/{} -o $o ;;
esac' < build/list.txt
"$ZIG" ar rcs build/libcrypto.a build/obj/*.o
echo "built $(ls build/obj | wc -l) objects"
