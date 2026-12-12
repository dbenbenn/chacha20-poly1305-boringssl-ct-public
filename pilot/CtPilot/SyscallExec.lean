/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted

/-!
# Deterministic Executable Linux Syscall Runner for Testing (`Arm64.Testing.Harness.SyscallExec`)

- **Layer / Role**: Untrusted testing harness (`Lib::Arm64Testing`, `Role::Test`, outside the TCB).
- **Purpose & Key Exports**: Provides deterministic executable witnesses for the 5 relational Linux
  AArch64 syscalls (`mmap`, `mremap`, `sched_getaffinity`, `clock_gettime`, `getrandom`) alongside
  the 27 deterministic syscall handlers in `Arm64.Trusted.Syscalls`:
  - `findMappedByte`, `findUnmappedAreaLoop`, `findUnmappedArea`, `sanitizeMmapAddr`: low-to-high
    page-aligned unmapped-gap search and candidate sanitization over `[MMAP_MIN_ADDR, USER_VA_LIMIT)`.
  - `execMmapWith` / `execMmapDefault`, `execMremapWith` / `execMremapDefault`,
    `execSchedGetaffinityWith` / `execSchedGetaffinityDefault`, `execClockGettimeWith` /
    `execClockGettimeDefault`, `execGetrandomWith` / `execGetrandomDefault`.
  - `execSyscallDefault` (full 32-syscall deterministic dispatcher) and `execInstLinuxDefault`
    for differential testing, syscall traces, and ELF runners, together with kernel-checked
    soundness theorems certifying every executable witness against `Syscall.standard`.
-/

set_option autoImplicit false

@[expose] public section

namespace Arm64

/-- Default candidate base address (`0x0000_6000_0000_0000`) for deterministic anonymous `mmap` /
    `mremap(..., MREMAP_MAYMOVE)` placement in executable test harnesses. -/
def defaultMmapCandidate : BitVec 64 := 0x0000600000000000#64

/-- Smallest byte offset `curOff ≤ off < curOff + rem` such that
    `(m.perm (base + BitVec.ofNat 64 off)).mapped = true`, or `none` if
    `[base + curOff, base + curOff + rem)` is completely unmapped. Tail-recursive so large probes
    run in constant stack space. -/
def findMappedByte (m : Memory) (base : BitVec 64) (curOff : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if (m.perm (base + BitVec.ofNat 64 curOff)).mapped then some curOff
    else findMappedByte m base (curOff + 1) rem

/-- Low-to-high page-aligned gap search over `[addr, USER_VA_LIMIT)` (`vm_unmapped_area` in
    `mm/mmap.c`), advancing past the page containing any mapped byte on collision. -/
def findUnmappedAreaLoop (m : Memory) (size : Nat) : Nat → Nat → Option (BitVec 64)
  | 0, _ => none
  | fuel + 1, addr =>
    if !decide (addr + size ≤ USER_VA_LIMIT) then
      none
    else
      let base := BitVec.ofNat 64 addr
      match findMappedByte m base 0 size with
      | none => some base
      | some off =>
        let nextPage := ((addr + off) / PAGE_SIZE + 1) * PAGE_SIZE
        findUnmappedAreaLoop m size fuel nextPage

/-- Lowest page-aligned unmapped range `[base, base + size)` within `[MMAP_MIN_ADDR, USER_VA_LIMIT)`
    (`arch_get_unmapped_area` / `vm_unmapped_area` in `mm/mmap.c`), or `none` when `size = 0`,
    `size` is not page-aligned, or no free gap of `size` bytes exists. -/
def findUnmappedArea (m : Memory) (size : Nat) : Option (BitVec 64) :=
  if size == 0 || size % PAGE_SIZE != 0 then
    none
  else
    findUnmappedAreaLoop m size ((USER_VA_LIMIT - MMAP_MIN_ADDR) / PAGE_SIZE + 1) MMAP_MIN_ADDR

/-- Sanitize a placement candidate `cand` for a page-aligned request of `size` bytes (`size > 0`,
    `size % PAGE_SIZE = 0`):
    - if `MMAP_MIN_ADDR ≤ cand.toNat`, `cand` is `PAGE_SIZE`-aligned,
      `cand.toNat + size ≤ USER_VA_LIMIT`, and `m.canMap cand size = true`, accepts `cand` directly;
    - otherwise substitutes `findUnmappedArea m size`, returning `none` only when no unmapped
      page-aligned range of `size` bytes fits in `[MMAP_MIN_ADDR, USER_VA_LIMIT)`. -/
def sanitizeMmapAddr (m : Memory) (cand : BitVec 64) (size : Nat) : Option (BitVec 64) :=
  if size == 0 || size % PAGE_SIZE != 0 then
    none
  else if decide (MMAP_MIN_ADDR ≤ cand.toNat) && cand.toNat % PAGE_SIZE == 0 &&
      decide (cand.toNat + size ≤ USER_VA_LIMIT) && m.canMap cand size then
    some cand
  else
    findUnmappedArea m size

/-- Testing-only refusal selector for exercising the non-deterministic `-ENOMEM` and `-EFAULT`
    branches of `execMremapRel`. -/
inductive MremapRefusal where
  | enomem
  | efault
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Deterministic executable witness for `execMmapRel`, placing non-fixed anonymous mappings via
    `sanitizeMmapAddr s.mem cand (pageAlignUp len)`. -/
def execMmapWith (cand : BitVec 64) (s : State) : State :=
  let len := (s.readReg64 Reg.x1).toNat
  let prot := s.readReg64 Reg.x2
  let flags := s.readReg64 Reg.x3
  if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE) ||
      (flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        flags != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      s.readReg64 Reg.x5 != 0#64 then
    s.setStatus (.Exception "unmodeled mmap (only anonymous private mappings, PROT_NONE or PROT_READ|PROT_WRITE)")
  else if len == 0 then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if flags == MMAP_FLAGS_PRIVATE_ANON_FIXED then
    let addr := s.readReg64 Reg.x0
    let size := pageAlignUp len
    if addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
        !decide (addr.toNat + size ≤ 2 ^ 48) then
      s.setStatus (.Exception "unmodeled MAP_FIXED address")
    else if !s.mem.allPerm (fun p => !p.frozen) addr size then
      s.setStatus (.Exception "MAP_FIXED on frozen memory")
    else
      let reclaimed := s.mem.countRw addr size
      execMmapAt s addr size prot (s.mem.unmapNonFrozen addr size) reclaimed
  else
    let size := pageAlignUp len
    match sanitizeMmapAddr s.mem cand size with
    | some base => execMmapAt s base size prot
    | none => s.setStatus .OutOfMemory

/-- Default deterministic executable `mmap` handler (`defaultMmapCandidate` with `findUnmappedArea`
    fallback). -/
def execMmapDefault (s : State) : State :=
  execMmapWith defaultMmapCandidate s

/-- Deterministic executable witness for `execMremapRel`, parameterized by relocation candidate
    `cand` and optional non-deterministic refusal (`none`, `some .enomem`, or `some .efault`). -/
def execMremapWith (cand : BitVec 64 := defaultMmapCandidate)
    (refusal : Option MremapRefusal := none) (s : State) : State :=
  let oldAddr := untaggedAddr (s.readReg64 Reg.x0)
  let oldLen  := (s.readReg64 Reg.x1).toNat
  let newLen  := (s.readReg64 Reg.x2).toNat
  let flags   := s.readReg64 Reg.x3
  if flags != 0#64 && flags != MREMAP_MAYMOVE then
    s.setStatus (.Exception "unmodeled mremap flags")
  else if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ USER_VA_LIMIT) then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE) then
    s.setStatus (.Exception "unmodeled mremap (old_size == 0)")
  else if refusal == some .enomem then
    (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
  else
    let oldAligned := pageAlignUp oldLen
    let newAligned := pageAlignUp newLen
    if !decide (oldAddr.toNat + oldAligned ≤ USER_VA_LIMIT) then
      if !decide (oldAddr.toNat < USER_VA_LIMIT) || s.mem.canMap oldAddr PAGE_SIZE then
        (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
      else if newAligned == oldAligned then
        (s.writeReg64 Reg.x0 oldAddr).advancePC
      else if decide (newAligned < oldAligned) then
        (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
      else
        (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else if !s.mem.allPerm (fun p => !p.frozen) oldAddr oldAligned then
      s.setStatus (.Exception "mremap on frozen memory")
    else if s.mem.canMap oldAddr oldAligned then
      (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else if !s.mem.allPerm (· == some Perm.rw) oldAddr oldAligned then
      s.setStatus (.Exception "unmodeled mremap (range not uniformly PROT_READ|PROT_WRITE)")
    else if !s.mem.allAnon oldAddr oldAligned then
      s.setStatus (.Exception "unmodeled mremap on non-anonymous memory")
    else if refusal == some .efault then
      (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else if flags == 0#64 then
      if decide (newAligned ≤ oldAligned) then
        let mem' := s.mem.remapRw oldAddr oldAligned oldAddr newAligned
        (((s.setMem mem').setPhysMemAvail
          (s.physMemAvail + oldAligned - newAligned)).writeReg64
          Reg.x0 oldAddr).advancePC
      else if !decide (oldAddr.toNat + newAligned ≤ USER_VA_LIMIT) ||
          !s.mem.canMap (oldAddr + BitVec.ofNat 64 oldAligned) (newAligned - oldAligned) then
        (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
      else if !decide (newAligned ≤ s.physMemAvail + oldAligned) then
        s.setStatus .OutOfMemory
      else
        let mem' := s.mem.remapRw oldAddr oldAligned oldAddr newAligned
        (((s.setMem mem').setPhysMemAvail
          (s.physMemAvail + oldAligned - newAligned)).writeReg64
          Reg.x0 oldAddr).advancePC
    else
      let mUnmapped := s.mem.unmapNonFrozen oldAddr oldAligned
      match sanitizeMmapAddr mUnmapped cand newAligned with
      | none =>
        (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
      | some newBase =>
        if !decide (newAligned ≤ s.physMemAvail + oldAligned) then
          s.setStatus .OutOfMemory
        else
          let mem' := s.mem.remapRw oldAddr oldAligned newBase newAligned
          (((s.setMem mem').setPhysMemAvail
            (s.physMemAvail + oldAligned - newAligned)).writeReg64
            Reg.x0 newBase).advancePC

/-- Default deterministic executable `mremap` handler (`defaultMmapCandidate`, no refusal). -/
def execMremapDefault (s : State) : State :=
  execMremapWith defaultMmapCandidate none s

/-- Testing-only selector for exercising the non-deterministic outcomes of
    `execSchedGetaffinityRel`. -/
inductive SchedAffinityChoice where
  /-- Single online CPU (`nrCpuIds = 1`, `cpumask = [1#64]`). -/
  | singleCpu0
  /-- Kernel `zalloc_cpumask_var` `-ENOMEM` refusal. -/
  | refuseEnomem
  /-- LSM `security_task_getscheduler` `-EPERM` refusal. -/
  | refuseEperm
  /-- Custom host `nrCpuIds` (clamped to `[1, 8192]`) and `cpumask_t` word list. -/
  | hostMask (nrCpuIds : Nat) (words : List (BitVec 64))
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Deterministic executable witness for `execSchedGetaffinityRel`, parameterized by
    `SchedAffinityChoice`. -/
def execSchedGetaffinityWith (s : State) (choice : SchedAffinityChoice) : State :=
  let pid   := s.readReg32 Reg.x0
  let len32 := s.readReg32 Reg.x1
  let mask  := s.readReg64 Reg.x2
  if (len32 * 8#32) == 0#32 || (len32 &&& 7#32) != 0#32 then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else
    match choice with
    | .refuseEnomem =>
      (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
    | .refuseEperm =>
      if pid.slt 0#32 then
        (s.writeReg64 Reg.x0 (-ESRCH)).advancePC
      else if pid != 0#32 && pid != 1#32 then
        s.setStatus (.Exception "unmodeled sched_getaffinity pid")
      else
        (s.writeReg64 Reg.x0 (-EPERM)).advancePC
    | .singleCpu0 =>
      if pid.slt 0#32 then
        (s.writeReg64 Reg.x0 (-ESRCH)).advancePC
      else if pid != 0#32 && pid != 1#32 then
        s.setStatus (.Exception "unmodeled sched_getaffinity pid")
      else
        let retlen := min len32.toNat 8
        if !decide (mask.toNat + retlen ≤ USER_VA_LIMIT) || !s.mem.canWrite mask retlen then
          if !decide (mask.toNat + retlen ≤ USER_VA_LIMIT) || !s.mem.canWrite mask 1 then
            (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
          else
            s.setStatus (.Exception "unmodeled sched_getaffinity partial-fault copy_to_user")
        else
          let outBytes := encodeSchedAffinityMask 1 [1#64] (retlen / 8)
          ((s.setMem (s.mem.writeBytes mask outBytes)).writeReg64
            Reg.x0 (BitVec.ofNat 64 retlen)).advancePC
    | .hostMask rawNr words =>
      let nrCpuIds := max 1 (min 8192 rawNr)
      if (len32 * 8#32).toNat < nrCpuIds then
        (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
      else if pid.slt 0#32 then
        (s.writeReg64 Reg.x0 (-ESRCH)).advancePC
      else if pid != 0#32 && pid != 1#32 then
        s.setStatus (.Exception "unmodeled sched_getaffinity pid")
      else
        let cpumaskSize := ((nrCpuIds + 63) / 64) * 8
        let retlen := min len32.toNat cpumaskSize
        if !decide (mask.toNat + retlen ≤ USER_VA_LIMIT) || !s.mem.canWrite mask retlen then
          if !decide (mask.toNat + retlen ≤ USER_VA_LIMIT) || !s.mem.canWrite mask 1 then
            (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
          else
            s.setStatus (.Exception "unmodeled sched_getaffinity partial-fault copy_to_user")
        else
          let outBytes := encodeSchedAffinityMask nrCpuIds words (retlen / 8)
          ((s.setMem (s.mem.writeBytes mask outBytes)).writeReg64
            Reg.x0 (BitVec.ofNat 64 retlen)).advancePC

/-- Default deterministic executable `sched_getaffinity` handler (`.singleCpu0`). -/
def execSchedGetaffinityDefault (s : State) : State :=
  execSchedGetaffinityWith s .singleCpu0

/-- Deterministic executable witness for `execClockGettimeRel` writing timestamp `ts`. -/
def execClockGettimeWith (ts : Timespec) (s : State) : State :=
  let clk := s.readReg32 Reg.x0
  let tp  := s.readReg64 Reg.x1
  if clk.toNat > 7 then
    s.setStatus (.Exception "unmodeled clock_gettime clockid")
  else if !s.mem.canWrite tp 16 then
    (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
  else
    ((s.setMem (s.mem.writeBytes tp (encodeTimespec ts))).writeReg64 Reg.x0 0#64).advancePC

/-- Default deterministic executable `clock_gettime` handler (writes zeroed `Timespec`). -/
def execClockGettimeDefault (s : State) : State :=
  execClockGettimeWith {} s

/-- Deterministic executable witness for `execGetrandomRel` filling byte `i` with `byteFn i`. -/
def execGetrandomWith (byteFn : Nat → BitVec 8) (s : State) : State :=
  let buf := s.readReg64 Reg.x0
  let count := s.readReg64 Reg.x1
  let flags := s.readReg32 Reg.x2
  if (flags &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (flags &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE) then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if count.toNat > MAX_RW_COUNT then
    s.setStatus (.Exception "unmodeled getrandom count > MAX_RW_COUNT (short read)")
  else if count == 0#64 then
    if !decide (buf.toNat ≤ USER_VA_LIMIT) then
      (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else
      (s.writeReg64 Reg.x0 0#64).advancePC
  else if !s.mem.canWrite buf count.toNat then
    if !s.mem.canWrite buf 1 then
      (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else s.setStatus (.Exception "unmodeled getrandom partial-fault short read")
  else
    let bytes := (List.range count.toNat).map byteFn
    ((s.setMem (s.mem.writeBytes buf bytes)).writeReg64 Reg.x0 count).advancePC

/-- Default deterministic executable `getrandom` handler (fills `0#8` bytes). -/
def execGetrandomDefault (s : State) : State :=
  execGetrandomWith (fun _ => 0#8) s

/-- Deterministic table dispatcher matching `Syscall.dispatch` for executable test harnesses. -/
def dispatchSyscallDefault (table : List (BitVec 64 × (State → State))) (s : State) : State :=
  match table.find? (·.1 == s.readReg64 Reg.x8) with
  | some (_, h) => h s
  | none        => s.setStatus (.Exception "unmodeled syscall (svc)")

/-- Complete 32-syscall deterministic dispatch table mirroring `Syscall.standardTable`. -/
def standardDefaultTable : List (BitVec 64 × (State → State)) :=
  [(SYS_READ, execRead),
   (SYS_WRITE, execWrite),
   (SYS_READV, execReadv),
   (SYS_WRITEV, execWritev),
   (SYS_EXIT, execExit),
   (SYS_EXIT_GROUP, execExit),
   (SYS_FCNTL, execFcntl),
   (SYS_IOCTL, execIoctl),
   (SYS_OPENAT, execOpenat),
   (SYS_CLOSE, execClose),
   (SYS_LSEEK, execLseek),
   (SYS_PREAD64, execPread64),
   (SYS_FSTAT, execFstat),
   (SYS_PPOLL, execPpoll),
   (SYS_BRK, execBrk),
   (SYS_MUNMAP, execMunmap),
   (SYS_MREMAP, execMremapDefault),
   (SYS_MMAP, execMmapDefault),
   (SYS_MPROTECT, execMprotect),
   (SYS_MADVISE, execMadvise),
   (SYS_TKILL, execTkill),
   (SYS_TGKILL, execTgkill),
   (SYS_SIGALTSTACK, execSigaltstack),
   (SYS_RT_SIGACTION, execRtSigaction),
   (SYS_RT_SIGPROCMASK, execRtSigprocmask),
   (SYS_CLOCK_GETTIME, execClockGettimeDefault),
   (SYS_GETRANDOM, execGetrandomDefault),
   (SYS_SET_TID_ADDRESS, execSetTidAddress),
   (SYS_FUTEX, execFutex),
   (SYS_SCHED_GETAFFINITY, execSchedGetaffinityDefault),
   (SYS_GETPID, execGetpid),
   (SYS_GETTID, execGetpid)]

/-- Deterministic executable default Linux AArch64 syscall runner covering all 32 modeled
    syscalls (using `execMmapDefault`, `execMremapDefault`, `execSchedGetaffinityDefault`,
    `execClockGettimeDefault`, and `execGetrandomDefault` for the 5 relational syscalls). -/
def execSyscallDefault (s : State) : State :=
  dispatchSyscallDefault standardDefaultTable s

/-- Deterministic supervisor-call application matching `evalSvcRel (SvcRel.ofFn svc)`. -/
def evalSvcExec {OsExt VmExt : Type}
    (svc : CpuState OsExt VmExt → CpuState OsExt VmExt)
    (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  wrapSvcState s (svc s)

/-- Execute a single AArch64 `Instr` on Linux user-space `State` using deterministic
    `execSyscallDefault` for `SVC #0` and `execInstPure` for all other instructions. -/
def execInstLinuxDefault (inst : Instr) (s : State) : State :=
  match inst with
  | .system false 0#16 => evalSvcExec execSyscallDefault s
  | _ => execInstPure inst s

/-! ## Soundness Proofs Certifying `SyscallExec` Against `Syscall.standard` -/

private theorem allPerm_iff {V : Type} (m : Mem V) (p : Option Perm → Bool)
    (base : BitVec 64) (n : Nat) :
    m.allPerm p base n = true ↔
      ∀ i, i < n → p (m.perm (base + BitVec.ofNat 64 i)) = true := by
  induction n generalizing base with
  | zero =>
    simp [Mem.allPerm]
  | succ k ih =>
    simp only [Mem.allPerm, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ j =>
        have hstep := hrest j (by omega)
        have haddr : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by
          bv_omega
        rwa [haddr] at hstep
    · intro hall
      refine ⟨by simpa using hall 0 (by omega), fun j hj => ?_⟩
      have haddr : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by
        bv_omega
      rw [haddr]
      exact hall (j + 1) (by omega)

private theorem findMappedByte_none (m : Memory) (base : BitVec 64) (curOff rem : Nat)
    (h : findMappedByte m base curOff rem = none) :
    ∀ i, curOff ≤ i → i < curOff + rem → (m.perm (base + BitVec.ofNat 64 i)).mapped = false := by
  induction rem generalizing curOff with
  | zero => intro i hlo hhi; omega
  | succ k ih =>
    unfold findMappedByte at h
    split at h
    · cases h
    · rename_i hcur
      have hcurF : (m.perm (base + BitVec.ofNat 64 curOff)).mapped = false := by
        cases hm : (m.perm (base + BitVec.ofNat 64 curOff)).mapped <;> simp_all
      intro i hlo hhi
      by_cases heq : i = curOff
      · subst heq; exact hcurF
      · exact ih (curOff + 1) h i (by omega) (by omega)

private theorem findMappedByte_some (m : Memory) (base : BitVec 64) (curOff rem off : Nat)
    (h : findMappedByte m base curOff rem = some off) :
    curOff ≤ off ∧ off < curOff + rem ∧ (m.perm (base + BitVec.ofNat 64 off)).mapped = true := by
  induction rem generalizing curOff with
  | zero => cases h
  | succ k ih =>
    unfold findMappedByte at h
    split at h
    · rename_i hcur
      cases h
      exact ⟨Nat.le_refl _, by omega, hcur⟩
    · have ⟨hlo, hhi, hmap⟩ := ih (curOff + 1) h
      exact ⟨by omega, by omega, hmap⟩

private theorem findUnmappedAreaLoop_some (m : Memory) (size fuel addr : Nat) (base : BitVec 64)
    (hszPos : 0 < size) (hszAlign : size % PAGE_SIZE = 0)
    (hlo : MMAP_MIN_ADDR ≤ addr) (halign : addr % PAGE_SIZE = 0)
    (h : findUnmappedAreaLoop m size fuel addr = some base) :
    ValidMmapAddr m base size := by
  induction fuel generalizing addr with
  | zero => cases h
  | succ k ih =>
    unfold findUnmappedAreaLoop at h
    by_cases hlim : addr + size ≤ USER_VA_LIMIT
    · simp only [hlim, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hf : findMappedByte m (BitVec.ofNat 64 addr) 0 size with
      | none =>
        simp only [hf] at h
        cases h
        have haddrLt : addr < 2 ^ 64 := by
          unfold USER_VA_LIMIT at hlim; omega
        have htoNat : (BitVec.ofNat 64 addr).toNat = addr := by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddrLt]
        refine ⟨hszPos, hszAlign, ?_, ?_, ?_, ?_⟩
        · simpa [htoNat] using hlo
        · simpa [htoNat] using halign
        · simpa [htoNat] using hlim
        · rw [Mem.canMap, allPerm_iff]
          intro i hi
          have hm := findMappedByte_none m (BitVec.ofNat 64 addr) 0 size hf i (Nat.zero_le _) (by omega)
          simp [hm]
      | some off =>
        simp only [hf] at h
        have hnextLo : MMAP_MIN_ADDR ≤ ((addr + off) / PAGE_SIZE + 1) * PAGE_SIZE := by
          have : addr ≤ ((addr + off) / PAGE_SIZE + 1) * PAGE_SIZE := by
            unfold PAGE_SIZE at *; omega
          omega
        have hnextAlign : (((addr + off) / PAGE_SIZE + 1) * PAGE_SIZE) % PAGE_SIZE = 0 :=
          Nat.mul_mod_left _ _
        exact ih (((addr + off) / PAGE_SIZE + 1) * PAGE_SIZE) hnextLo hnextAlign h
    · simp only [hlim, decide_false, Bool.not_false, ↓reduceIte] at h
      cases h

private theorem findUnmappedAreaLoop_none (m : Memory) (size fuel addr : Nat)
    (halign : addr % PAGE_SIZE = 0)
    (hfuel : USER_VA_LIMIT < addr + fuel * PAGE_SIZE)
    (h : findUnmappedAreaLoop m size fuel addr = none) :
    ∀ b : BitVec 64, addr ≤ b.toNat → ¬ ValidMmapAddr m b size := by
  induction fuel generalizing addr with
  | zero =>
    intro b hb hvalid
    have := hvalid.2.2.2.2.1
    omega
  | succ k ih =>
    unfold findUnmappedAreaLoop at h
    by_cases hlim : addr + size ≤ USER_VA_LIMIT
    · simp only [hlim, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hf : findMappedByte m (BitVec.ofNat 64 addr) 0 size with
      | none =>
        simp only [hf] at h
        cases h
      | some off =>
        simp only [hf] at h
        have ⟨_, hoffLt, hmapped⟩ := findMappedByte_some m (BitVec.ofNat 64 addr) 0 size off hf
        let nextPage := ((addr + off) / PAGE_SIZE + 1) * PAGE_SIZE
        have hnextGe : addr + PAGE_SIZE ≤ nextPage := by
          dsimp only [nextPage]; unfold PAGE_SIZE at *; omega
        have hnextAlign : nextPage % PAGE_SIZE = 0 := Nat.mul_mod_left _ _
        have hnextFuel : USER_VA_LIMIT < nextPage + k * PAGE_SIZE := by
          have : addr + (k + 1) * PAGE_SIZE = addr + PAGE_SIZE + k * PAGE_SIZE := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          omega
        intro b hb hvalid
        by_cases hbNext : nextPage ≤ b.toNat
        · exact ih nextPage hnextAlign hnextFuel h b hbNext hvalid
        · have hbAlign : b.toNat % PAGE_SIZE = 0 := hvalid.2.2.2.1
          have hbLe : b.toNat ≤ addr + off := by
            dsimp only [nextPage] at hbNext
            unfold PAGE_SIZE at *
            omega
          let i := addr + off - b.toNat
          have hiLt : i < size := by omega
          have hcanMap := (allPerm_iff m (fun p => !p.mapped) b size).mp hvalid.2.2.2.2.2 i hiLt
          have haddrEq : b + BitVec.ofNat 64 i = BitVec.ofNat 64 addr + BitVec.ofNat 64 off := by
            apply BitVec.eq_of_toNat_eq
            have haddLt : addr + off < 2 ^ 64 := by
              unfold USER_VA_LIMIT at hlim; omega
            have hbLt : b.toNat < 2 ^ 64 := b.isLt
            simp [BitVec.toNat_add, BitVec.toNat_ofNat, i, Nat.mod_eq_of_lt (by omega : addr < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : addr + off - b.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt haddLt]
            omega
          rw [haddrEq, hmapped] at hcanMap
          cases hcanMap
    · intro b hb hvalid
      have := hvalid.2.2.2.2.1
      omega

/-- Soundness of `sanitizeMmapAddr`: any returned placement `some base` satisfies `ValidMmapAddr`. -/
theorem sanitizeMmapAddr_some_valid (m : Memory) (cand : BitVec 64) (size : Nat) (base : BitVec 64)
    (h : sanitizeMmapAddr m cand size = some base) :
    ValidMmapAddr m base size := by
  unfold sanitizeMmapAddr at h
  cases hbad : (size == 0 || size % PAGE_SIZE != 0)
  · have hszPos : 0 < size := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hbad
      omega
    have hszAlign : size % PAGE_SIZE = 0 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hbad
      exact hbad.2
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    cases hcand : (decide (MMAP_MIN_ADDR ≤ cand.toNat) && cand.toNat % PAGE_SIZE == 0 &&
        decide (cand.toNat + size ≤ USER_VA_LIMIT) && m.canMap cand size)
    · simp only [hcand, Bool.false_eq_true, ↓reduceIte] at h
      unfold findUnmappedArea at h
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      exact findUnmappedAreaLoop_some m size _ MMAP_MIN_ADDR base hszPos hszAlign
        (Nat.le_refl _) (by decide) h
    · simp only [hcand, ↓reduceIte] at h
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcand
      exact ⟨hszPos, hszAlign, hcand.1.1.1, hcand.1.1.2, hcand.1.2, hcand.2⟩
  · simp only [hbad, ↓reduceIte] at h; cases h

/-- Completeness of `sanitizeMmapAddr`: returning `none` for a positive page-aligned `size`
    guarantees that no `ValidMmapAddr` placement exists anywhere in `[MMAP_MIN_ADDR, USER_VA_LIMIT)`. -/
theorem sanitizeMmapAddr_none_not_valid (m : Memory) (cand : BitVec 64) (size : Nat)
    (hszPos : 0 < size) (hszAlign : size % PAGE_SIZE = 0)
    (h : sanitizeMmapAddr m cand size = none) :
    ¬ ∃ base, ValidMmapAddr m base size := by
  have hbad : (size == 0 || size % PAGE_SIZE != 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
    exact ⟨by omega, hszAlign⟩
  unfold sanitizeMmapAddr at h
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
  cases hcand : (decide (MMAP_MIN_ADDR ≤ cand.toNat) && cand.toNat % PAGE_SIZE == 0 &&
      decide (cand.toNat + size ≤ USER_VA_LIMIT) && m.canMap cand size)
  · simp only [hcand, Bool.false_eq_true, ↓reduceIte] at h
    unfold findUnmappedArea at h
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    rintro ⟨b, hb⟩
    have hfuel : USER_VA_LIMIT < MMAP_MIN_ADDR + ((USER_VA_LIMIT - MMAP_MIN_ADDR) / PAGE_SIZE + 1) * PAGE_SIZE := by
      decide
    exact findUnmappedAreaLoop_none m size _ MMAP_MIN_ADDR (by decide) hfuel h
      b hb.2.2.1 hb
  · simp only [hcand, ↓reduceIte] at h; cases h

private theorem pageAlignUp_pos_and_aligned {len : Nat} (hlen : len ≠ 0) :
    0 < pageAlignUp len ∧ pageAlignUp len % PAGE_SIZE = 0 := by
  unfold pageAlignUp PAGE_SIZE
  exact ⟨by omega, Nat.mul_mod_left _ _⟩

/-- `execMmapWith cand` is a sound deterministic witness of `execMmapRel`. -/
theorem execMmapWith_rel (cand : BitVec 64) (s : State) :
    execMmapRel s (execMmapWith cand s) := by
  unfold execMmapRel execMmapWith
  dsimp only
  cases ((s.readReg64 Reg.x2 != MMAP_PROT_RW && s.readReg64 Reg.x2 != MMAP_PROT_NONE) ||
      (s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON &&
        s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      s.readReg64 Reg.x5 != 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hlen : ((s.readReg64 Reg.x1).toNat == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlenNe : (s.readReg64 Reg.x1).toNat ≠ 0 := by
        simpa [beq_eq_false_iff_ne] using hlen
      cases (s.readReg64 Reg.x3 == MMAP_FLAGS_PRIVATE_ANON_FIXED)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hszPos, hszAlign⟩ := pageAlignUp_pos_and_aligned hlenNe
        cases hs : sanitizeMmapAddr s.mem cand (pageAlignUp (s.readReg64 Reg.x1).toNat) with
        | some base =>
          exact Or.inl ⟨base, sanitizeMmapAddr_some_valid _ _ _ _ hs, rfl⟩
        | none =>
          exact Or.inr ⟨sanitizeMmapAddr_none_not_valid _ _ _ hszPos hszAlign hs, rfl⟩
      · simp only [↓reduceIte]
        cases ((s.readReg64 Reg.x0).toNat % PAGE_SIZE != 0 ||
            (s.readReg64 Reg.x0).toNat < MMAP_MIN_ADDR ||
            !decide ((s.readReg64 Reg.x0).toNat + pageAlignUp (s.readReg64 Reg.x1).toNat ≤ 2 ^ 48))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases (!s.mem.allPerm (fun p => !p.frozen) (s.readReg64 Reg.x0)
              (pageAlignUp (s.readReg64 Reg.x1).toNat)) <;>
            simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
    · simp only [↓reduceIte]
  · simp only [↓reduceIte]

/-- `execMremapWith cand refusal` is a sound deterministic witness of `execMremapRel`. -/
theorem execMremapWith_rel (cand : BitVec 64) (refusal : Option MremapRefusal) (s : State) :
    execMremapRel s (execMremapWith cand refusal s) := by
  unfold execMremapRel execMremapWith
  dsimp only
  cases (s.readReg64 Reg.x3 != 0#64 && s.readReg64 Reg.x3 != MREMAP_MAYMOVE)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hbad : ((untaggedAddr (s.readReg64 Reg.x0)).toNat % PAGE_SIZE != 0 ||
        (s.readReg64 Reg.x2).toNat == 0 ||
        !decide ((s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnewNe : (s.readReg64 Reg.x2).toNat ≠ 0 := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hbad
        exact hbad.1.2
      cases ((s.readReg64 Reg.x1).toNat == 0 ||
          !decide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - PAGE_SIZE))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (refusal == some .enomem)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine Or.inr ?_
          cases (!decide ((untaggedAddr (s.readReg64 Reg.x0)).toNat +
              pageAlignUp (s.readReg64 Reg.x1).toNat ≤ USER_VA_LIMIT))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases (!s.mem.allPerm (fun p => !p.frozen) (untaggedAddr (s.readReg64 Reg.x0))
                (pageAlignUp (s.readReg64 Reg.x1).toNat))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases (s.mem.canMap (untaggedAddr (s.readReg64 Reg.x0))
                  (pageAlignUp (s.readReg64 Reg.x1).toNat))
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases (!s.mem.allPerm (· == some Perm.rw) (untaggedAddr (s.readReg64 Reg.x0))
                    (pageAlignUp (s.readReg64 Reg.x1).toNat))
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  cases (!s.mem.allAnon (untaggedAddr (s.readReg64 Reg.x0))
                      (pageAlignUp (s.readReg64 Reg.x1).toNat))
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    cases (refusal == some .efault)
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      refine Or.inr ?_
                      cases (s.readReg64 Reg.x3 == 0#64)
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        have ⟨hszPos, hszAlign⟩ := pageAlignUp_pos_and_aligned hnewNe
                        cases hs : sanitizeMmapAddr
                            (s.mem.unmapNonFrozen (untaggedAddr (s.readReg64 Reg.x0))
                              (pageAlignUp (s.readReg64 Reg.x1).toNat))
                            cand (pageAlignUp (s.readReg64 Reg.x2).toNat) with
                        | none =>
                          exact Or.inr ⟨sanitizeMmapAddr_none_not_valid _ _ _ hszPos hszAlign hs, rfl⟩
                        | some newBase =>
                          exact Or.inl ⟨newBase, sanitizeMmapAddr_some_valid _ _ _ _ hs, rfl⟩
                      · simp only [↓reduceIte]
                        cases (decide (pageAlignUp (s.readReg64 Reg.x2).toNat ≤
                            pageAlignUp (s.readReg64 Reg.x1).toNat))
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          cases (!decide ((untaggedAddr (s.readReg64 Reg.x0)).toNat +
                                pageAlignUp (s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT) ||
                              !s.mem.canMap (untaggedAddr (s.readReg64 Reg.x0) +
                                BitVec.ofNat 64 (pageAlignUp (s.readReg64 Reg.x1).toNat))
                                (pageAlignUp (s.readReg64 Reg.x2).toNat -
                                  pageAlignUp (s.readReg64 Reg.x1).toNat))
                          · simp only [Bool.false_eq_true, ↓reduceIte]
                            cases (!decide (pageAlignUp (s.readReg64 Reg.x2).toNat ≤
                                s.physMemAvail + pageAlignUp (s.readReg64 Reg.x1).toNat)) <;>
                              simp only [Bool.false_eq_true, ↓reduceIte]
                          · simp only [↓reduceIte]
                        · simp only [↓reduceIte]
                    · simp only [↓reduceIte]; exact Or.inl trivial
                  · simp only [↓reduceIte]
                · simp only [↓reduceIte]
              · simp only [↓reduceIte]
            · simp only [↓reduceIte]
          · simp only [↓reduceIte]
            cases (!decide ((untaggedAddr (s.readReg64 Reg.x0)).toNat < USER_VA_LIMIT) ||
                s.mem.canMap (untaggedAddr (s.readReg64 Reg.x0)) PAGE_SIZE)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases (pageAlignUp (s.readReg64 Reg.x2).toNat == pageAlignUp (s.readReg64 Reg.x1).toNat)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases (decide (pageAlignUp (s.readReg64 Reg.x2).toNat <
                    pageAlignUp (s.readReg64 Reg.x1).toNat)) <;>
                  simp only [Bool.false_eq_true, ↓reduceIte]
              · simp only [↓reduceIte]
            · simp only [↓reduceIte]
        · simp only [↓reduceIte]; exact Or.inl trivial
      · simp only [↓reduceIte]
    · simp only [↓reduceIte]
  · simp only [↓reduceIte]

/-- `execClockGettimeWith ts` is a sound deterministic witness of `execClockGettimeRel`. -/
theorem execClockGettimeWith_rel (ts : Timespec) (s : State) :
    execClockGettimeRel s (execClockGettimeWith ts s) := by
  unfold execClockGettimeRel execClockGettimeWith
  by_cases h1 : (s.readReg32 Reg.x0).toNat > 7
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    cases !s.mem.canWrite (s.readReg64 Reg.x1) 16
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨ts, rfl⟩
    · simp only [↓reduceIte]

/-- `execGetrandomWith byteFn` is a sound deterministic witness of `execGetrandomRel`. -/
theorem execGetrandomWith_rel (byteFn : Nat → BitVec 8) (s : State) :
    execGetrandomRel s (execGetrandomWith byteFn s) := by
  unfold execGetrandomRel execGetrandomWith
  cases h1 : (((s.readReg32 Reg.x2) &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      ((s.readReg32 Reg.x2) &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE))
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (s.readReg64 Reg.x1).toNat > MAX_RW_COUNT
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      cases (s.readReg64 Reg.x1 == 0#64)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases !s.mem.canWrite (s.readReg64 Reg.x0) (s.readReg64 Reg.x1).toNat
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨(List.range (s.readReg64 Reg.x1).toNat).map byteFn,
            by simp only [List.length_map, List.length_range], rfl⟩
        · simp only [↓reduceIte]
          cases !s.mem.canWrite (s.readReg64 Reg.x0) 1 <;>
            simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        cases !decide ((s.readReg64 Reg.x0).toNat ≤ USER_VA_LIMIT) <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [h1, ↓reduceIte]

/-- `execSchedGetaffinityWith s choice` is a sound deterministic witness of
    `execSchedGetaffinityRel`. -/
theorem execSchedGetaffinityWith_rel (choice : SchedAffinityChoice) (s : State) :
    execSchedGetaffinityRel s (execSchedGetaffinityWith s choice) := by
  unfold execSchedGetaffinityRel execSchedGetaffinityWith
  dsimp only
  cases hlen : ((s.readReg32 Reg.x1 * 8#32) == 0#32 || (s.readReg32 Reg.x1 &&& 7#32) != 0#32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmulPos : ¬ (s.readReg32 Reg.x1 * 8#32).toNat < 1 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hlen
      have hne : (s.readReg32 Reg.x1 * 8#32).toNat ≠ 0 := fun h0 =>
        hlen.1 (BitVec.eq_of_toNat_eq (by simpa using h0))
      omega
    cases choice with
    | refuseEnomem =>
      refine ⟨1, by omega, by omega, ?_⟩
      simp only [hmulPos, ↓reduceIte]
      exact Or.inl trivial
    | refuseEperm =>
      refine ⟨1, by omega, by omega, ?_⟩
      simp only [hmulPos, ↓reduceIte]
      refine Or.inr ?_
      cases (s.readReg32 Reg.x0).slt 0#32
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (s.readReg32 Reg.x0 != 0#32 && s.readReg32 Reg.x0 != 1#32)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inl trivial
        · simp only [↓reduceIte]
      · simp only [↓reduceIte]
    | singleCpu0 =>
      refine ⟨1, by omega, by omega, ?_⟩
      simp only [hmulPos, ↓reduceIte]
      refine Or.inr ?_
      cases (s.readReg32 Reg.x0).slt 0#32
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (s.readReg32 Reg.x0 != 0#32 && s.readReg32 Reg.x0 != 1#32)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine Or.inr ?_
          have hcpusz : ((1 + 63) / 64) * 8 = 8 := rfl
          simp only [hcpusz]
          cases (!decide ((s.readReg64 Reg.x2).toNat + min (s.readReg32 Reg.x1).toNat 8 ≤ USER_VA_LIMIT) ||
              !s.mem.canWrite (s.readReg64 Reg.x2) (min (s.readReg32 Reg.x1).toNat 8))
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨[1#64], rfl⟩
          · simp only [↓reduceIte]
            cases (!decide ((s.readReg64 Reg.x2).toNat + min (s.readReg32 Reg.x1).toNat 8 ≤ USER_VA_LIMIT) ||
                !s.mem.canWrite (s.readReg64 Reg.x2) 1) <;>
              simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
      · simp only [↓reduceIte]
    | hostMask rawNr words =>
      let nr := max 1 (min 8192 rawNr)
      refine ⟨nr, by dsimp [nr]; omega, by dsimp [nr]; omega, ?_⟩
      dsimp only [nr]
      by_cases hlt : (s.readReg32 Reg.x1 * 8#32).toNat < max 1 (min 8192 rawNr)
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        refine Or.inr ?_
        cases (s.readReg32 Reg.x0).slt 0#32
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases (s.readReg32 Reg.x0 != 0#32 && s.readReg32 Reg.x0 != 1#32)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine Or.inr ?_
            cases (!decide ((s.readReg64 Reg.x2).toNat +
                  min (s.readReg32 Reg.x1).toNat ((max 1 (min 8192 rawNr) + 63) / 64 * 8) ≤ USER_VA_LIMIT) ||
                !s.mem.canWrite (s.readReg64 Reg.x2)
                  (min (s.readReg32 Reg.x1).toNat ((max 1 (min 8192 rawNr) + 63) / 64 * 8)))
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨words, rfl⟩
            · simp only [↓reduceIte]
              cases (!decide ((s.readReg64 Reg.x2).toNat +
                    min (s.readReg32 Reg.x1).toNat ((max 1 (min 8192 rawNr) + 63) / 64 * 8) ≤ USER_VA_LIMIT) ||
                  !s.mem.canWrite (s.readReg64 Reg.x2) 1) <;>
                simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte]
        · simp only [↓reduceIte]
  · simp only [↓reduceIte]

/-- `execSchedGetaffinityDefault` is a sound deterministic witness of `execSchedGetaffinityRel`. -/
theorem execSchedGetaffinityDefault_rel (s : State) :
    execSchedGetaffinityRel s (execSchedGetaffinityDefault s) :=
  execSchedGetaffinityWith_rel .singleCpu0 s

private inductive DispatchTableSound :
    List (BitVec 64 × Syscall.SyscallRel) → List (BitVec 64 × (State → State)) → Prop where
  | nil : DispatchTableSound [] []
  | cons {k : BitVec 64} {r : Syscall.SyscallRel} {f : State → State} {rs fs}
      (hsound : ∀ s, r s (f s))
      (hrest : DispatchTableSound rs fs) :
      DispatchTableSound ((k, r) :: rs) ((k, f) :: fs)

private theorem dispatchSyscallDefault_rel
    (relTab : List (BitVec 64 × Syscall.SyscallRel))
    (fnTab : List (BitVec 64 × (State → State)))
    (h : DispatchTableSound relTab fnTab)
    (s : State) :
    Syscall.dispatch relTab s (dispatchSyscallDefault fnTab s) := by
  induction h with
  | nil =>
    simp [Syscall.dispatch, dispatchSyscallDefault]
  | @cons k _ _ _ _ hsound _ ih =>
    unfold Syscall.dispatch dispatchSyscallDefault
    simp only [List.find?_cons]
    cases (k == s.readReg64 Reg.x8)
    · simpa [Syscall.dispatch, dispatchSyscallDefault] using ih
    · exact hsound s

/-- `execSyscallDefault` is a sound deterministic witness of `Syscall.standard` across all 32
    modeled Linux AArch64 syscalls. -/
theorem execSyscallDefault_rel (s : State) :
    Syscall.standard s (execSyscallDefault s) := by
  apply dispatchSyscallDefault_rel Syscall.standardTable standardDefaultTable
  unfold Syscall.standardTable standardDefaultTable
    Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable Syscall.allocTable
    Syscall.signalsTable Syscall.timeTable Syscall.randomTable Syscall.miscTable
  simp only [List.cons_append, List.nil_append]
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (execMremapWith_rel defaultMmapCandidate none) ?_
  refine DispatchTableSound.cons (execMmapWith_rel defaultMmapCandidate) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (execClockGettimeWith_rel {}) ?_
  refine DispatchTableSound.cons (execGetrandomWith_rel (fun _ => 0#8)) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons execSchedGetaffinityDefault_rel ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  exact DispatchTableSound.nil

end Arm64
