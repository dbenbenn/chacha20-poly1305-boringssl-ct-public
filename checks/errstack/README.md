# The `tsd` word inside the stack (q761)

`TpRun.lean` is the pilot's `leafrun` with two more fields, `tp=` (TPIDR_EL0) and `x19=`.
Run: `cd pilot && lake env lean --run <this dir>/TpRun.lean <repo>/driver/script.elf <this dir>/cases.txt`.
Output in `out.txt`. `clear_tsd_in_frame` faults at 0x100dc50 (`pthread_getspecific`'s `ldr x0, [x1, w0, uxtw #3]`)
with `tsd = x19 = 1`. The two controls pass `pthread_getspecific` and stop later in
`__malloc_alloc_meta` (leafrun has no kernel or initialised allocator), so they are not full runs.
Lean side: `../ErrStackGap.lean`.
