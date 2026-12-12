# Randomized-start battery (`havocprobe`)

The executed battery in `checks/calls/` starts every call from a real program state, so a byte that
is the same in every real run (musl's `vmlock`, always 0) is never varied, and a contract that
forgets to constrain it looks fine. This battery varies it: at a call's entry it randomizes every
place the call's **own** precondition leaves unconstrained, runs the call to its stop, and reports
any copy that does not reach its return safely.

Probe: the pilot's `havocprobe` (`pilot/CtPilot/HavocProbe.lean`,
`lake build havocprobe`). Driver: `run_havoc.py`; summary: `summarize.py`; spec: `spec_havoc.txt`.

## What one entry does

For the first `K` entries of each function in `spec_havoc.txt` in a recorded run (and the entries
numbered 2^j after them, up to 4096; the driver's loop head counts as a function, `@loop`), at a
state where `EnvOk`'s thread pointer is already set (the pre-main `memset` of `__init_libc` is
skipped: it is inside `StartOk`, not a `CtCallOut` use):

1. reference: run the real entry state to its stop (`CallStop`: `x30` with the entry `sp`, or the
   end of the process; for `@loop`, `TokStop`); `n0` steps;
2. `NPERT` perturbed copies (strategy `j mod 3`: uniform random values; "special" values
   0/1/-1/2^63/0xff/0x80...; sparse: each free place with probability 1/8), each run to its stop
   within `8 n0 + 200000` steps (entries with `n0 > 50000` get 2 copies);
3. a copy fails when it: ends in a non-`Running` status (`Exception` fault, unmodeled futex or
   syscall, `Halted`; `Exited`/`Signaled` for anything but `exit`), exhausts its budget (hang),
   rises above its entry `sp` or enters `main` before returning (`StaysNested`), or returns with
   `EnvKept` broken (thread pointer, image permissions, `FrozenStatic` bytes vs the perturbed
   entry) or with a callee-saved register (`x19`-`x29`, low `v8`-`v15`) not restored
   (`AbiReturn`). `@loop` copies are judged on safety only (`Running` or `Exited` at the stop);
4. the first failing copy of each failure kind per entry (at most 2 per function per script) is
   bisected (divide and conquer over the perturbation list, at most 400 runs) to a minimal set of
   perturbed places that still fails: the `CULPRIT` line.

## What is randomized, per family (and why)

Always randomized: the general registers `x0`-`x29` not named by the Pre (see below), all 32
SIMD/FP registers (both halves), `NZCV`, `FPSR`, the store-exclusive failure schedule `exclFails`
(a random list of up to 8), the stack bytes `[sp - need, sp)` (`StackOk` makes them read-write but
says nothing of their contents), and the bytes of the image's writable segments
`[0x100fe10, +0x1f0)` and `[0x1010e78, +0xfb0)` except the family's protected statics below and the
buffers the function's own Pre constrains (spec items). Never changed: `sp`, `pc`, `x30` (public
return address in `returnSites`; randomized only for `@loop`, which `DrvAt` does not name), `tp`,
`PSTATE.DIT`, memory permissions/metadata, the OS state, and memory outside the writable image and
the stack window (heap blocks, `argv`, the caller's frame above `sp`).

Protected writable-image bytes (kept at their real values), per family:

| family | functions | protected (from the Pre) |
|---|---|---|
| all | | GOT `[0x100fe10,+0x68)` (`ImageLoaded`); `vmlock` `[0x1011e20,+8)` (`EnvOk`) |
| `leaf` | memcpy, memmove, memset, strcmp, strncmp, CRYPTO_memcmp, hchacha, chacha20, ctr32_{neon,nohw}, poly_{init,update,finish}, kseal, kopen, read, write, exit, pthread_once, key_create, tss_get (getspecific), setspecific, mutex_lock/unlock | nothing more: `PlainPre` names only the argument registers, its buffers and the stack. So `libc`, the thread descriptor (all but `tp`), `__malloc_context`, the error queue's and the driver's statics, `errno`, `__hwcap`, `__stderr_FILE`, ... are all random. Per function, the buffers the function's own pre constrains are protected: strcmp/strncmp the two C strings; ctr32 the 16-byte counter block (`readLe nonce 4 = ctr`); poly_update/finish the 512-byte state (`PolyHolds`); kseal/kopen the data block (`KPre`); exit `ExitBytes` (`ExitView`); pthread_once the control word, `g_thread_local_*` (12 bytes), `keys`, `next_key`, `key_lock`, `tsd` (onceInit's `KeysReady`); key_create its cell + the key machinery; tss_get/setspecific `tsd`, the `tsd` array, `tsd_used`; mutex_lock/unlock the 40-byte mutex |
| `heap` | malloc, calloc, realloc, free, OPENSSL_malloc, OPENSSL_free | `HeapStatic` (`__malloc_context`, `__malloc_lock`, `__malloc_replaced`) and the `libc` fields `HeapInit` names (`need_locks` +3, `auxv` +8, `page_size` +48). `HeapFrame` lets other code change every other non-`FrozenStatic` image byte between calls, and `HeapInit` leaves the rest of `libc` and of the thread descriptor free at the start (they are frozen afterwards, so a value free at init is free at every call). OPENSSL_free: its 8-byte size prefix (`OsslBlock`) |
| `err` | ERR_put_error, ERR_get_error, ERR_clear_error | `heap` + `ErrStatic` (BoringSSL's thread-local statics `[0x1011020,+0x60)`, musl's tsd tables `[0x10115e0,+0x840)`, `tsd`, `tsd_used`) (`ErrFrame`) |
| `api` | EVP_AEAD_CTX_* (new, init, init_with_direction, cleanup, free, zero, aead, get_iv, tag_len, seal, open, seal_scatter, open_gather, sealv, openv, openv_detached) and the four methods (`gseal_*`, `gopen_*`) | as `err` (`ApiPre` = `HInv` + `EInv` + `OsslHooksOff` (GOT) + buffers off the image; `CInv` depends only on the object, off the image) |
| `drv` | `@loop` (a token, `DrvOk`) | `err` + `DrvGlobals` + `ExitStatics` and `libc.need_locks` (`ExitView`); also `argc` at `sp+0x78`; `main`'s frame `[sp, sp+0x100)` otherwise randomized (`TokPre` names only `argc` there) |

Named registers (kept): the argument registers each Pre fixes. `ArgsAt`/`ArgsAtExcept` fix
`x0`..`x(min(8,|args|)-1)` for the API calls and methods (`gopen_*`: `x7` is `free`); a leaf fixes
its `args` (and `nregs` only makes the others *public*, not fixed). Partially fixed: `memset` `w1`
low byte only (`(x1).setWidth 8 = c`), `chacha20` `w5` low 32 bits (`setWidth 32 = ctr`),
`ERR_put_error` `w0`, `w2` low 32 bits (its `x1`, `x3`, `x4` are public but free); `exit` no
register (`x0` is public but any code is fine). `@loop`: `x20`, `x21`, `x22`, `x24`, `x25`, `x26`,
`x29` (`DrvAt`).

## Rerun

```
cd pilot && lake build havocprobe
cd checks/havoc && python3 run_havoc.py ../../driver/battery-strip-h3.log ../../driver/runs-strip-h3 havoc-h3.log 400 3 12 12
```
(N scripts, K, NPERT, jobs; seed per script = 20261212 + index). One script by hand:
`havocprobe driver/script.elf driver/runs-strip-h3/NNNNa.in 3 2000000000 checks/havoc/spec_havoc.txt K NPERT SEED 2 script TOKENS...`.
Positive control: `HAVOC_UNPROTECT=0x1011e20:8` (take `vmlock` out of every family's protected
set) reproduces the round-5 `vmlock` finding.

## Results
2026-12-12, session-14 bundles (vmlock + nonempty `FreshBlock` repairs), HWCAP 3, the 400 scripts
of `driver/battery-strip-h3.log`, K = 3 (+ entries 2^j), NPERT = 12, 12 jobs:

- main run (`havoc-h3.log`, summary `havoc-h3.log.summary`, 59 min): 400 scripts, **36,769 call
  entries** (54 functions + the driver's loop head, 1,604 tokens), **438,238 perturbed copies,
  0 failing**, 0 reference failures, 0 run errors. Each copy randomized ~4.6k (leaf) to ~67k
  (`@loop`) places.
- supplement (`havoc-supp-h3.log`, 4 min): the main run's spec named three registers more fully
  than the Pre does; with `memset` `w1` kept to its low byte, `chacha20` `w5` to its low 32 bits
  and `exit`'s `x0` free (the spec now says so): 3,075 entries, 36,780 copies, 0 failing.
- positive controls (same probe): randomizing `memcpy`'s argument registers faults at once
  (bisected to `x0`); `HAVOC_UNPROTECT=0x1011e20:8` (vmlock unprotected) makes the first
  `malloc`/`calloc`/`realloc` of a run stop on `Exception "unmodeled futex op"` at 0x100e710
  (`__vm_wait`'s futex), bisected to the single byte `vmlock` 0x1011e20: the round-5 q787 finding,
  rediscovered without a prover.

No contract gap of the vmlock kind was found: every place the session-14 preconditions leave free
(listed above) can take any value at these entries without the call faulting, hanging, leaving its
nesting, or breaking `EnvKept`/`AbiReturn`.

Limits (what this does not vary): memory off the writable image and the stack window (heap block
contents and allocator metadata, `argv`, the caller's frame above `sp`), memory permissions and
mappings, the OS state (file offsets, `brk`, `physMemAvail`), and states not reachable from a
recorded run's entry by changing free places (a call entered with argument values no script
produces). The `heap`/`err`/`api`/`drv` families keep `FrozenStatic` bytes other than the GOT at
their real values only where `HeapInit` names them; the rest of `libc` and the thread descriptor are
randomized for every family (justified in the table). Only the first 3 entries and the 2^j-th of
each function per script are perturbed, so state reached only at, e.g., the 5th `malloc` of a run
is covered only through other scripts.
