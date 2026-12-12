import Definitions.Def_ChachaPolyCt_Sys
import Definitions.Def_ChachaPolyCt_Pthread

/-! # The shared environment's fixed layout (session 13)

Facts about the static regions the bundles name, all at fixed addresses once `EnvOk` fixes the
thread pointer: the descriptor's fields agree with musl's offsets from `TPIDR_EL0`; the regions
code writes (allocator, error queue, driver, `errno`) are pairwise disjoint, disjoint from
`FrozenStatic` and from the exit path's data, and inside the writable segments. -/

open ChachaPolyCt

namespace EnvLayout

theorem tp_offsets :
    tpAddr - 200#64 = threadDescAddr ∧ tpAddr - 0xa4#64 = errnoAddr ∧
    tpAddr - 88#64 = tdTsdAddr ∧ tpAddr - 150#64 = tdTsdUsedAddr := by decide

theorem pthread_addrs :
    tsdPtrAddr tpAddr = tdTsdAddr ∧ tsdUsedAddr tpAddr = tdTsdUsedAddr := by decide

macro "regs" : tactic => `(tactic| (intro a h1 h2; simp only [InRange, HeapStatic, ErrStatic,
  DrvGlobals, InErrno, FrozenStatic, InGot, InThreadDesc, ExitStatics, OsslHookBytes,
  InWritableImage, InImage, InVmlock, vmlockAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, bsslThreadLocalAddr,
  muslTsdAddr, tdTsdAddr, tdTsdUsedAddr, slotsAddr, errnoAddr, libcAddr, gotAddr, gotLen,
  threadDescAddr, finiBoundsAddr, oflHeadAddr, oflLockAddr, stdinUsedAddr, stdoutUsedAddr,
  stderrUsedAddr, stderrFileAddr, osslHooksAddr, BitVec.toNat_ofNat] at *; omega))

/-- The writers' static regions are pairwise disjoint. -/
theorem heap_err : ∀ a, HeapStatic a → ¬ ErrStatic a := by regs
theorem heap_drv : ∀ a, HeapStatic a → ¬ DrvGlobals a := by regs
theorem heap_errno : ∀ a, HeapStatic a → ¬ InErrno a := by regs
theorem err_drv : ∀ a, ErrStatic a → ¬ DrvGlobals a := by regs
theorem err_errno : ∀ a, ErrStatic a → ¬ InErrno a := by regs
theorem drv_errno : ∀ a, DrvGlobals a → ¬ InErrno a := by regs

/-- None of them is frozen or the exit path's data. -/
theorem heap_frozen : ∀ a, HeapStatic a → ¬ FrozenStatic a := by regs
theorem err_frozen : ∀ a, ErrStatic a → ¬ FrozenStatic a := by regs
theorem drv_frozen : ∀ a, DrvGlobals a → ¬ FrozenStatic a := by regs
theorem errno_frozen : ∀ a, InErrno a → ¬ FrozenStatic a := by regs
theorem heap_exit : ∀ a, HeapStatic a → ¬ ExitStatics a := by regs
theorem err_exit : ∀ a, ErrStatic a → ¬ ExitStatics a := by regs
theorem drv_exit : ∀ a, DrvGlobals a → ¬ ExitStatics a := by regs
theorem errno_exit : ∀ a, InErrno a → ¬ ExitStatics a := by regs

/-- Every named static region is in the image's writable segments (so `EnvOk` makes it
read-write), and the GOT words the contracts read are frozen. -/
theorem heap_w : ∀ a, HeapStatic a → InWritableImage a := by
  intro a h; simp only [InRange, HeapStatic, InWritableImage, mallocCtxAddr, mallocLockAddr,
    mallocReplacedAddr, BitVec.toNat_ofNat] at *; omega
theorem err_w : ∀ a, ErrStatic a → InWritableImage a := by
  intro a h; simp only [InRange, ErrStatic, InWritableImage, bsslThreadLocalAddr, muslTsdAddr,
    tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega
theorem drv_w : ∀ a, DrvGlobals a → InWritableImage a := by
  intro a h; simp only [InRange, DrvGlobals, InWritableImage, slotsAddr, BitVec.toNat_ofNat] at *; omega
theorem exit_w : ∀ a, ExitStatics a → InWritableImage a := by
  intro a h; simp only [InRange, ExitStatics, InWritableImage, finiBoundsAddr, oflHeadAddr,
    oflLockAddr, stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr,
    BitVec.toNat_ofNat] at *; omega
theorem frozen_w : ∀ a, FrozenStatic a → InWritableImage a := by
  intro a h; simp only [InRange, FrozenStatic, InGot, InThreadDesc, InErrno, InWritableImage,
    InVmlock, vmlockAddr, gotAddr, gotLen, libcAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr,
    BitVec.toNat_ofNat] at *; omega
theorem hooks_frozen : ∀ a, OsslHookBytes a → FrozenStatic a := by
  intro a h; simp only [InRange, OsslHookBytes, FrozenStatic, InGot, InVmlock, vmlockAddr, osslHooksAddr, gotAddr, gotLen,
    BitVec.toNat_ofNat] at *; omega
/-- `vmlock` (session 14): frozen, in `.bss`, and none of the writers' regions. -/
theorem vmlock_frozen : ∀ a, InVmlock a → FrozenStatic a := by
  intro a h; exact Or.inr (Or.inr (Or.inl h))
theorem vmlock_heap : ∀ a, InVmlock a → ¬ HeapStatic a := by regs
theorem vmlock_err : ∀ a, InVmlock a → ¬ ErrStatic a := by regs
theorem vmlock_drv : ∀ a, InVmlock a → ¬ DrvGlobals a := by regs
theorem vmlock_errno : ∀ a, InVmlock a → ¬ InErrno a := by regs
theorem vmlock_exit : ∀ a, InVmlock a → ¬ ExitStatics a := by regs

theorem w_image : ∀ a, InWritableImage a → InImage a := by
  intro a h; simp only [InRange, InWritableImage, InImage, BitVec.toNat_ofNat] at *; omega

end EnvLayout
