# BoringSSL ChaCha20-Poly1305 constant time on AArch64: public companion

This is the public companion repository of the prove2.me mission that proves a statically linked
AArch64 program calling BoringSSL's ChaCha20-Poly1305 AEAD API runs in constant time: its trace
of branches, memory addresses and variable-time instructions does not depend on secret data. The
semantics is DeepMind's `arm64-semantics`, as republished on prove2.me (v0.80.0).

The mission's statements and definition bundles name files here: the driver the ELF was built
from, the generator of the return-site table, and the executed checks the bundles' docstrings
cite. Proofs are not here; they are submitted on prove2.me.

## Layout

- `driver/`
  - `script.c` is the driver program. It reads a script of AEAD calls from standard input and
    makes them through BoringSSL's `EVP_AEAD` API.
  - `build.sh` links it statically against `libcrypto.a`. `build_libcrypto.sh` compiles that
    library from BoringSSL commit `18d1ab4f10edab007a1d297deadef93d38e659b8`.
  - `script.elf` is the stripped binary the mission is about. `script-full.elf` is the same
    binary before stripping. `SHA256SUMS` lists the checksums.
  - `ref.py` and `ref_script.py` are pure-Python reference models: RFC 8439, XChaCha20-Poly1305,
    and the driver's script language.
  - `battery.py`, `run_battery*.sh` and `battery-*.log` are the random-script battery and its
    results. It compares the semantics, qemu and the reference model, then checks that two
    runs with the same public data have equal traces.
- `tools/`
  - `return_sites.py` generates `return_sites.json`, the return-site table the `Calls` bundle
    states.
  - `make_elf_bundle.py` writes the ELF definition bundle.
- `checks/` holds the executed checks behind the bundles: Lean files run against the bundles,
  and Python drivers with their logs. Each contract was run on the semantics before it was
  stated. Comments name the internal prover runs (`q7xx`) and drafting sessions in which a check
  was written. These are provenance labels only.
- `source/script.nm.txt` and `source/script.disasm.txt` are the symbol table of `script-full.elf`
  and the disassembly of `script.elf`. The addresses in the bundles come from them.
- `checks/havoc/` is the randomized-start battery. At call entries it randomizes everything the
  call's own precondition leaves free, then checks that the call still returns safely. Its
  `README.md` lists what is varied per function family.
- `pilot/` is a Lean project on upstream `arm64-semantics` at commit `72cffaef`. Its executables
  (`ctrun`, `callprobe`, `heapprobe`, `lowdiff`, `leafrun`, `havocprobe`) run the ELF on the
  semantics and record what the checks compare.
- `lean/lib` holds the mission's definition bundles and `lean/statements` its statements, as
  uploaded. The copies on prove2.me are authoritative.

## Rebuilding the ELF

```sh
ZIG=/path/to/zig-0.16.0 BORINGSSL_SRC=/path/to/boringssl R2L=/path/to/rust-obj2lean \
  driver/build_libcrypto.sh
ZIG=/path/to/zig-0.16.0 API=$PWD/driver/build \
  MUSL_SYSROOT=/path/to/rust-1.98.1/lib/rustlib/aarch64-unknown-linux-musl/lib/self-contained \
  STRIP=/path/to/aarch64-binutils-2.46/strip driver/build.sh
```

`build.sh` prints both checksums. Compare them with `driver/SHA256SUMS`.

## Running the checks

```sh
(cd pilot && lake build ctrun callprobe heapprobe lowdiff leafrun havocprobe)
export CT_PILOT=$PWD/pilot
cd driver && HWCAP=3 BATTERY_OUT=runs-h3 python3 battery.py 400 12 1000
```

The battery needs `qemu-aarch64` on `PATH`. The checks under `checks/` read the battery's run
directories and use the same `CT_PILOT` variable. The Lean checks compile against the mission's
bundles in a prove2.me workspace, located through `P2M_WORKSPACE`. The usage line at the top of
each script gives its arguments.
