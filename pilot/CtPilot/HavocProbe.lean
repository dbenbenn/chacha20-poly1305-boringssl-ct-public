/-
havocprobe (untrusted): the randomized-start battery for the constant-time mission's call contracts.

Runs one input of the driver ELF as `callprobe` does. At the entry of the first `K` calls of every
watched function (and the first `K` loop heads of `main`), it takes the real entry state, runs it
unperturbed to its stop (the reference), then makes `NPERT` perturbed copies in which every place
the call's own precondition leaves unconstrained is randomized (per the SPEC line: the family's
protected statics, the named argument registers, the named buffers), runs each to its stop, and
reports any copy that faults, ends, hits an unmodeled syscall, exceeds its step budget, leaves the
stack above its entry `sp` or enters `main` (StaysNested), or returns with `EnvKept` or the AAPCS64
callee-saved registers violated. A failing copy is bisected down to a minimal set of perturbed
places (divide and conquer over the perturbation list).

Usage: havocprobe ELF STDIN HWCAP FUEL SPEC K NPERT SEED MAXBISECT ARGV...
SPEC: lines `HEXADDR NAME FAMILY NEED REGS ITEM...` (`#` comments):
  FAMILY  leaf | heap | err | api | drv (which statics of the writable image are protected);
  NEED    bytes below `sp` that are randomized (the contract's stack need);
  REGS    named general registers, comma separated (`-` for none); `N` keeps xN, `NL` keeps only
          its low 32 bits, `NB` its low 8 bits (the rest is randomized); x30 is kept for every
          family but `drv`;
  ITEM    `n=A:L` a protected buffer; `str=A` a protected C string (with its terminator);
          `H=A:L` an extra range to randomize (protected buffers excepted).
  A, L: `xN`, `*xN`, `sN` (stack word N), `sp`, `tp`, `*tp-K`, a decimal or 0x-hex constant,
  optionally `+K` / `-K`.
Output lines: `ENTRY`, `FAIL`, `CULPRIT`, `SKIP`, `END` (see checks/havoc/README.md).
-/
import CtPilot.Runner

open Arm64 Arm64.Process

namespace CtPilot.Havoc

structure Run where
  s : State
  base : Mem LinuxVmMeta
  bp : Std.HashSet Nat
  pages : Pages

def Run.step (r : Run) : Except String (Option Run) := do
  let s := r.s
  let svc := atSvc s
  match stepState s with
  | none => return none
  | some s' =>
    let s' := match (if svc then flattenRead s s' else none) with
      | none => s'
      | some f => f
    let effs := stepEffects Program.pureMem s s'
    match (if svc then svcPages s s' else some #[]) with
    | none => throw s!"unknown syscall x8={(s.regs.read 8).toNat} at {s.pc.toHex}"
    | some extra =>
      let pages := effs.foldl (fun pg e => match e with
        | .memWrite a b => refreshBytes s'.mem pg a.toNat b
        | _ => pg) r.pages
      let pages := extra.foldl (copyPage s'.mem) pages
      let m := overlay r.base (some r.bp) pages
      return some ({ r with s := flattenRegs { s' with mem := m }, pages })

def mkRun (img : ElfImage) (inputs : ProcessInputs) : Except String Run := do
  let s0 ← img.loadState inputs
  let m ← fastInitMem img inputs
  let (_, st) ← buildInitialStack img inputs
  let rs := (img.segments ++ [st]).map fun r => (r.start.toNat, r.bytes.length)
  let stackBase := inputs.init.stackTop.toNat - inputs.init.stackSize
  let bp := (rs ++ [(stackBase, inputs.init.stackSize)]).foldl
    (fun h (a, l) => (pagesOf a l #[]).foldl (·.insert ·) h) ({} : Std.HashSet Nat)
  return { s := { s0 with mem := m }, base := m, bp, pages := {} }

def rd (m : Memory) (a : Nat) : Nat := (m.read8 (BitVec.ofNat 64 a)).toNat
def rdLe (m : Memory) (a n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => rd m (a + i) + 256 * acc) 0

def parseNum (t : String) : Nat :=
  if t.startsWith "0x" then
    (t.toList.drop 2).foldl (fun acc c =>
      acc * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0
  else t.toNat!

/-- An address or length expression of the spec, at the entry state `s`. -/
def evalExpr (s : State) (e : String) : Nat :=
  if e.startsWith "*tp-" then rdLe s.mem (s.tpidrEl0.toNat - parseNum (e.drop 4).toString) 8 else
  let (base, off, neg) := match e.splitOn "+" with
    | [b, o] => (b, parseNum o, false)
    | _ => match e.splitOn "-" with
      | [b, o] => (b, parseNum o, true)
      | _ => (e, 0, false)
  let v :=
    if base == "tp" then s.tpidrEl0.toNat else
    if base == "sp" then s.sp.toNat else
    if base.startsWith "*x" then rdLe s.mem (s.regs.read (BitVec.ofNat 5 (base.drop 2).toNat!)).toNat 8
    else if base.startsWith "x" then (s.regs.read (BitVec.ofNat 5 (base.drop 1).toNat!)).toNat
    else if base.startsWith "s" then rdLe s.mem (s.sp.toNat + 8 * (base.drop 1).toNat!) 8
    else parseNum base
  (if neg then v + 2 ^ 64 - off else v + off) % 2 ^ 64

/-! ## Families: the writable image's statics each precondition constrains -/

def writableRanges : List (Nat × Nat) := [(0x100fe10, 0x1f0), (0x1010e78, 0xfb0)]
/-- `ImageLoaded` (the GOT) and `EnvOk` (`vmlock` zero): every family. -/
def baseK : List (Nat × Nat) := [(0x100fe10, 0x68), (0x1011e20, 8)]
/-- `HeapInit`/`HeapFrame`: `HeapStatic`, and the `libc` fields `HeapInit` names
(`need_locks`, `auxv`, `page_size`). -/
def heapK : List (Nat × Nat) :=
  [(0x1011218, 0x3a0), (0x1011000, 4), (0x1011004, 4), (0x1010f78 + 3, 1), (0x1010f78 + 8, 8),
   (0x1010f78 + 48, 8)]
/-- `ErrFrame`: `ErrStatic`. -/
def errK : List (Nat × Nat) :=
  heapK ++ [(0x1011020, 0x60), (0x10115e0, 0x840), (0x10110f8, 8), (0x10110ba, 1)]
/-- `DrvMem`: `DrvGlobals`, `ExitView`'s bytes (`ExitStatics`, `libc.need_locks`). -/
def drvK : List (Nat × Nat) :=
  errK ++ [(0x1011008, 24), (0x100fe68, 16), (0x10115c8, 8), (0x10115d0, 4), (0x10115c0, 8),
    (0x10115b8, 8), (0x1010f60, 8), (0x1010e78, 0xe8)]

/-- `HAVOC_UNPROTECT=A:L,...` (positive controls only): ranges taken out of every family's
protected statics. -/
def famK (unprot : List (Nat × Nat)) (fam : String) : List (Nat × Nat) :=
  let rs := baseK ++ (match fam with
    | "heap" => heapK
    | "err" | "api" => errK
    | "drv" => drvK
    | _ => [])
  if unprot.isEmpty then rs else
  -- split each protected range around the unprotected ones, byte by byte
  (rs.flatMap fun (b, l) => (List.range l).map (b + ·)).filter (fun a => !(unprot.any fun (u, ul) => u ≤ a && a < u + ul))
    |>.map (·, 1)

def inRanges (rs : List (Nat × Nat)) (a : Nat) : Bool := rs.any fun (b, l) => b ≤ a && a < b + l

/-! ## Perturbations -/

inductive Loc where
  | reg (i : Nat) (keepBits : Nat)
  | vreg (i : Nat)
  | flags
  | fpsr
  | excl
  | mem (a : Nat)
  deriving BEq, Inhabited

structure PItem where
  loc : Loc
  v : Nat
  ex : List Bool := []
  deriving Inhabited

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def PItem.show (p : PItem) : String :=
  match p.loc with
  | .reg i k => s!"x{i}{if k > 0 then s!"[{k}:64]" else ""}={hex ((p.v / 2 ^ k) * 2 ^ k % 2 ^ 64)}"
  | .vreg i => s!"v{i}={hex p.v}"
  | .flags => s!"nzcv={p.v}"
  | .fpsr => s!"fpsr={hex p.v}"
  | .excl => s!"excl={p.ex.length}:{(p.ex.map fun b => if b then "1" else "0") |> String.join}"
  | .mem a => s!"m{hex a}={hex p.v}"

/-- splitmix64. -/
def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/-- Apply the perturbation items to the run's state. -/
def applyP (r : Run) (ps : Array PItem) : Run := Id.run do
  let s := r.s
  let mut g := Array.ofFn (n := 32) fun i => s.regs.regs (BitVec.ofNat 5 i.val)
  let mut v := Array.ofFn (n := 32) fun i => s.vregs.regs (BitVec.ofNat 5 i.val)
  let mut pst := s.pstate
  let mut fpsr := s.fpsr
  let mut excl := s.exclFails
  let mut byPage : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for p in ps do
    match p.loc with
    | .reg i k =>
      g := g.set! i (BitVec.ofNat 64 ((p.v / 2 ^ k) * 2 ^ k + (g[i]!).toNat % 2 ^ k))
    | .vreg i => v := v.set! i (BitVec.ofNat 128 p.v)
    | .flags => pst := PState.ofBits4 (BitVec.ofNat 4 p.v)
    | .fpsr => fpsr := BitVec.ofNat 32 p.v &&& fpsrMask
    | .excl => excl := p.ex
    | .mem a => byPage := byPage.insert (a / 4096) (((byPage.get? (a / 4096)).getD #[]).push (a % 4096, p.v))
  let mut pages := r.pages
  for (pg, ws) in byPage.toList do
    let mut arr := match pages.get? pg with
      | some arr => arr
      | none => Array.ofFn (n := 4096) fun i => s.mem.cells (BitVec.ofNat 64 (pg * 4096 + i.val))
    pages := pages.erase pg
    for (o, b) in ws do
      match arr[o]! with
      | some (pv, _) => arr := arr.set! o (some (pv, BitVec.ofNat 8 b))
      | none => pure ()
    pages := pages.insert pg arr
  let m := overlay r.base (some r.bp) pages
  let gArr := g
  let vArr := v
  let rf : RegFile := { regs := fun i => gArr[i.toNat]! }
  let vf : VRegFile := { regs := fun i => vArr[i.toNat]! }
  let s' : State := { s with regs := rf, vregs := vf, pstate := pst, fpsr := fpsr, exclFails := excl, mem := m }
  return { r with pages := pages, s := s' }

/-! ## Running a copy to its stop -/

inductive Kind where
  | call (ret sp : Nat) (isExit : Bool)
  | token (sp x24 : Nat)

def isStop (k : Kind) (s : State) : Bool :=
  s.status != .Running ||
  match k with
  | .call ret sp _ => s.pc.toNat == ret && s.sp.toNat == sp
  | .token sp x24 => s.sp.toNat == sp &&
      ((s.pc.toNat == 0x1001758 && (s.regs.read 24).toNat == (x24 + 1) % 2 ^ 64) || s.pc.toNat == 0x100294c)

def frozenAddrs : List Nat :=
  (List.range 0x68).map (0x100fe10 + ·) ++ (List.range 0x68).map (0x1010f78 + ·) ++
  (List.range 8).map (0x1011e20 + ·) ++ ((List.range 200).map (0x1011088 + ·)).filter fun a =>
    !(0x10110ac ≤ a && a < 0x10110b0) && !(0x10110f8 ≤ a && a < 0x1011100) && a != 0x10110ba
def imagePages : List Nat := (List.range 0x12).map fun i => 0x1000000 + 0x1000 * i
def permSnap (s : State) : List String :=
  imagePages.map fun a => s!"{repr (s.mem.perm (BitVec.ofNat 64 a))}/{s.mem.metaReadable (BitVec.ofNat 64 a)}"

def vlo (s : State) (i : Nat) : BitVec 64 := (s.vregs.read (BitVec.ofNat 5 i)).extractLsb' 0 64

/-- Run `r` to its stop within `budget` steps; `none` = fine, else the failure. -/
partial def runTo (k : Kind) (r : Run) (budget : Nat) (n : Nat := 0) : Run × Nat × Option String :=
  let s := r.s
  if isStop k s then (r, n, none) else
  if n ≥ budget then (r, n, some "BUDGET") else
  let pc := s.pc.toNat
  match k with
  | .call _ sp _ =>
    if s.sp.toNat > sp then (r, n, some s!"NEST sp>{sp} pc={hex pc}") else
    if n > 0 && 0x1001704 ≤ pc && pc < 0x100297c then (r, n, some s!"NEST inMain pc={hex pc}") else
    match r.step with
    | .error e => (r, n, some s!"SYSCALL {e}")
    | .ok none => (r, n, some s!"STUCK pc={hex pc}")
    | .ok (some r') => runTo k r' budget (n + 1)
  | .token _ _ =>
    match r.step with
    | .error e => (r, n, some s!"SYSCALL {e}")
    | .ok none => (r, n, some s!"STUCK pc={hex pc}")
    | .ok (some r') => runTo k r' budget (n + 1)

/-- Run a copy from the entry `r0` and judge its stop: `none` when the contract's safety, `EnvKept`
and AAPCS64 return hold there. -/
def judge (k : Kind) (r0 : Run) (budget : Nat) : Nat × Option String :=
  let (r, n, f) := runTo k r0 budget
  match f with
  | some e => (n, some s!"{e} pc={hex r.s.pc.toNat}")
  | none =>
    let s := r.s
    let s0 := r0.s
    match k with
    | .token _ _ =>
      match s.status with
      | .Running | .Exited _ => (n, none)
      | st => (n, some s!"STATUS {repr st} pc={hex s.pc.toNat}")
    | .call _ _ isExit =>
      match s.status with
      | .Running =>
        if isExit then (n, some "RETURNED from exit") else
        let fz0 := frozenAddrs.map (rd s0.mem); let fz1 := frozenAddrs.map (rd s.mem)
        let bad := ((frozenAddrs.zip (fz0.zip fz1)).filter fun (_, x, y) => x != y).map (·.1)
        if s.tpidrEl0 != s0.tpidrEl0 then (n, some "ENVKEPT tp") else
        if !bad.isEmpty then (n, some s!"ENVKEPT frozen {(bad.take 8).map hex}") else
        if permSnap s != permSnap s0 then (n, some "ENVKEPT image perms") else
        let cs := (List.range 11).filter fun j => s.regs.read (BitVec.ofNat 5 (19 + j)) != s0.regs.read (BitVec.ofNat 5 (19 + j))
        let cv := (List.range 8).filter fun j => vlo s (8 + j) != vlo s0 (8 + j)
        if !cs.isEmpty || !cv.isEmpty then (n, some s!"ABI x{cs.map (· + 19)} v{cv.map (· + 8)}") else
        (n, none)
      | .Exited c => if isExit then (n, none) else (n, some s!"TERM Exited {c.toNat} pc={hex s.pc.toNat}")
      | st => (n, some s!"STATUS {repr st} pc={hex s.pc.toNat}")

/-! ## The perturbation of one entry -/

structure SpecLine where
  name : String
  fam : String
  need : Nat
  /-- Named registers with the number of low bits the precondition fixes (64: all). -/
  regs : List (Nat × Nat)
  items : List String

/-- Protected and extra ranges of the line's items at the entry state. -/
def itemRanges (s : State) (items : List String) : List (Nat × Nat) × List (Nat × Nat) := Id.run do
  let mut prot : List (Nat × Nat) := []
  let mut extra : List (Nat × Nat) := []
  for it in items do
    match it.splitOn "=" with
    | ["str", a] =>
      let a := evalExpr s a
      let mut l := 0
      while l < 65536 && rd s.mem (a + l) != 0 do l := l + 1
      prot := prot ++ [(a, l + 1)]
    | ["H", rest] =>
      match rest.splitOn ":" with
      | [a, l] => extra := extra ++ [(evalExpr s a, evalExpr s l)]
      | _ => pure ()
    | [_, rest] =>
      match rest.splitOn ":" with
      | [a, l] => prot := prot ++ [(evalExpr s a, evalExpr s l)]
      | _ => pure ()
    | _ => pure ()
  return (prot, extra)

/-- The places this entry may randomize (values are filled per perturbation). -/
def freeLocs (unprot : List (Nat × Nat)) (sl : SpecLine) (s : State) : Array Loc := Id.run do
  let (prot, extra) := itemRanges s sl.items
  let fk := famK unprot sl.fam
  let mut out : Array Loc := #[]
  for i in [0:30] do
    match sl.regs.find? (·.1 == i) with
    | some (_, 64) => pure ()
    | some (_, k) => out := out.push (.reg i k)
    | none => out := out.push (.reg i 0)
  if sl.fam == "drv" && !(sl.regs.any (·.1 == 30)) then out := out.push (.reg 30 0)
  for i in [0:32] do out := out.push (.vreg i)
  out := out.push .flags |>.push .fpsr |>.push .excl
  let sp := s.sp.toNat
  let ranges := writableRanges.map (fun (b, l) => (b, l, true)) ++ [(sp - sl.need, sl.need, false)] ++
    extra.map fun (b, l) => (b, l, false)
  let mut seen : Std.HashSet Nat := {}
  for (b, l, img) in ranges do
    for i in [0:l] do
      let a := b + i
      if seen.contains a then continue
      seen := seen.insert a
      if img && inRanges fk a then continue
      if inRanges prot a then continue
      if (s.mem.perm (BitVec.ofNat 64 a)) != some Perm.rw then continue
      out := out.push (.mem a)
  return out

def special64 : Array Nat := #[0, 1, 2 ^ 64 - 1, 2 ^ 63, 0x1011150, 0x7fffffff]
def special8 : Array Nat := #[0, 0xff, 1, 0x80]

/-- Values for the places: strategy 0 uniform, 1 special values, 2 sparse (each place with
probability 1/8, uniform). -/
def mkPert (locs : Array Loc) (seed : UInt64) (strat : Nat) : Array PItem := Id.run do
  let mut x := seed
  let mut out : Array PItem := #[]
  for l in locs do
    x := mix x
    let r := x.toNat
    if strat == 2 && r % 8 != 0 then continue
    x := mix x
    let r := x.toNat
    x := mix x
    let r2 := x.toNat
    let item : PItem := match l with
      | .mem _ => { loc := l, v := if strat == 1 then special8[r % 4]! else r % 256 }
      | .reg _ _ => { loc := l, v := if strat == 1 then special64[r % 6]! else r }
      | .vreg _ => { loc := l, v := if strat == 1 then (special64[r % 6]!) * (2 ^ 64 + 1) % 2 ^ 128 else r * 2 ^ 64 + r2 }
      | .flags => { loc := l, v := r % 16 }
      | .fpsr => { loc := l, v := r % 2 ^ 32 }
      | .excl => { loc := l, v := 0, ex := (List.range (r % 9)).map fun i => (r2 >>> i) % 2 == 1 }
    out := out.push item
  return out

/-- Minimal subset `M ⊆ S` with `fails (ctx ++ M)`, given `fails (ctx ++ S)` (divide and conquer;
at most `cap` tests in all). -/
partial def minimize (fails : Array PItem → IO Bool) (cnt : IO.Ref Nat) (cap : Nat)
    (ctx S : Array PItem) : IO (Array PItem) := do
  if S.size ≤ 1 || (← cnt.get) ≥ cap then return S
  let h := S.size / 2
  let A := S.extract 0 h
  let B := S.extract h S.size
  if ← fails (ctx ++ A) then return ← minimize fails cnt cap ctx A
  if ← fails (ctx ++ B) then return ← minimize fails cnt cap ctx B
  let ma ← minimize fails cnt cap (ctx ++ B) A
  let mb ← minimize fails cnt cap (ctx ++ ma) B
  return ma ++ mb

structure Cfg where
  unprot : List (Nat × Nat)
  k : Nat
  npert : Nat
  seed : UInt64
  maxBisect : Nat
  /-- Entries whose reference run is longer than `big` steps get only `bigPert` copies. -/
  big : Nat := 50000
  bigPert : Nat := 2

/-- The randomized-start work at one entry. -/
def doEntry (cfg : Cfg) (nid c : Nat) (sl : SpecLine) (r0 : Run) (bisects : IO.Ref (Std.HashMap String Nat)) : IO Unit := do
  let s := r0.s
  let kind : Kind := if sl.fam == "drv" then .token s.sp.toNat (s.regs.read 24).toNat
    else .call (s.regs.read 30).toNat s.sp.toNat (sl.name == "exit")
  let (n0, ref) := judge kind r0 100000000
  if let some e := ref then
    IO.println s!"ENTRY {nid} {sl.name} {sl.fam} c={c} ref=FAIL n0={n0} {e}"
    return
  let locs := freeLocs cfg.unprot sl s
  let nmem := (locs.filter fun l => match l with | .mem _ => true | _ => false).size
  let budget := 8 * n0 + 200000
  let mut nf := 0
  let mut kinds : List String := []
  let np := if n0 > cfg.big then min cfg.npert cfg.bigPert else cfg.npert
  for j in [0:np] do
    let strat := j % 3
    let ps := mkPert locs (mix (cfg.seed ^^^ (mix (UInt64.ofNat (nid * 1000 + j))))) strat
    let (n, f) := judge kind (applyP r0 ps) budget
    match f with
    | none => pure ()
    | some e =>
      nf := nf + 1
      IO.println s!"FAIL {nid} {sl.name} j={j} strat={strat} steps={n} items={ps.size} | {e}"
      let kw := (e.splitOn " ").headD ""
      let done := ((← bisects.get).get? sl.name).getD 0
      if !(kinds.contains kw) && done < cfg.maxBisect then
        kinds := kinds ++ [kw]
        bisects.modify (·.insert sl.name (done + 1))
        let cnt ← IO.mkRef 0
        let fails := fun (sub : Array PItem) => do
          cnt.modify (· + 1)
          return (judge kind (applyP r0 sub) budget).2.isSome
        let m ← minimize fails cnt 400 #[] ps
        let (_, fm) := judge kind (applyP r0 m) budget
        IO.println s!"CULPRIT {nid} {sl.name} j={j} tests={← cnt.get} size={m.size} | {fm.getD "ok?"} | {" ".intercalate (m.toList.map PItem.show)}"
  IO.println s!"ENTRY {nid} {sl.name} {sl.fam} c={c} ref=ok n0={n0} locs={locs.size} mem={nmem} fails={nf}/{np}"

partial def go (cfg : Cfg) (r : Run) (fuel n : Nat) (spec : Std.HashMap Nat SpecLine)
    (counts : Std.HashMap String Nat) (nid : Nat) (bisects : IO.Ref (Std.HashMap String Nat)) : IO Unit := do
  if fuel == 0 then IO.println s!"END fuel {n}"; return
  let s := r.s
  if s.status != .Running then IO.println s!"END {repr s.status} {n}"; return
  let pc := s.pc.toNat
  let mut counts := counts
  let mut nid := nid
  match spec.get? pc with
  | some sl =>
    let c := (counts.get? sl.name).getD 0
    -- the first `k` entries, then the entries numbered 2^j (j ≥ log2 k) up to 4096
    if c < cfg.k || (c ≤ 4096 && c &&& (c - 1) == 0) then
      if s.tpidrEl0.toNat != 0x1011150 then
        IO.println s!"SKIP {nid} {sl.name} tp={s.tpidrEl0.toNat} (before main's environment)"
      else
        doEntry cfg nid c sl r bisects
    counts := counts.insert sl.name (c + 1)
    nid := nid + 1
  | none => pure ()
  match r.step with
  | .error e => IO.println s!"ERROR {e}"
  | .ok none => IO.println s!"END stuck {n}"
  | .ok (some r') => go cfg r' (fuel - 1) (n + 1) spec counts nid bisects

end CtPilot.Havoc

open CtPilot CtPilot.Havoc in
def main (args : List String) : IO UInt32 := do
  match args with
  | elf :: inF :: hw :: fuelS :: specF :: kS :: npS :: seedS :: mbS :: argv =>
    let elfBytes := bytesOf (← IO.FS.readBinFile elf)
    let hwcap : BitVec 64 := BitVec.ofNat 64 (String.toNat! hw)
    let mut spec : Std.HashMap Nat SpecLine := {}
    for line in (← IO.FS.lines specF) do
      if line.startsWith "#" then continue
      match (line.splitOn " ").filter (· ≠ "") with
      | a :: nm :: fam :: need :: regs :: items =>
        let rs := if regs == "-" then [] else (regs.splitOn ",").map fun t =>
          if t.endsWith "L" then ((String.ofList t.toList.dropLast).toNat!, 32)
          else if t.endsWith "B" then ((String.ofList t.toList.dropLast).toNat!, 8) else (t.toNat!, 64)
        let rs := if fam == "drv" then rs else rs ++ [(30, 64)]
        spec := spec.insert (parseNum a) { name := nm, fam, need := need.toNat!, regs := rs, items }
      | _ => pure ()
    match ElfImage.parse elfBytes with
    | .error e => IO.eprintln s!"parse: {e}"; return 2
    | .ok img =>
      let stdin := bytesOf (← IO.FS.readBinFile inF)
      let inputs : ProcessInputs :=
        { argv := argv.map bytesOfString, stdin := stdin, init := { auxv := { hwcap := hwcap }, physMemAvail := 2 ^ 30 } }
      match mkRun img inputs with
      | .error e => IO.eprintln e; return 2
      | .ok r =>
        let bisects ← IO.mkRef ({} : Std.HashMap String Nat)
        let up := ((← IO.getEnv "HAVOC_UNPROTECT").getD "").splitOn "," |>.filterMap fun t =>
          match t.splitOn ":" with
          | [a, l] => some (parseNum a, parseNum l)
          | _ => none
        let big := ((← IO.getEnv "HAVOC_BIG").bind String.toNat?).getD 50000
        let bigPert := ((← IO.getEnv "HAVOC_BIGPERT").bind String.toNat?).getD 2
        go { unprot := up, big, bigPert, k := kS.toNat!, npert := npS.toNat!, seed := UInt64.ofNat seedS.toNat!, maxBisect := mbS.toNat! }
          r fuelS.toNat! 0 spec {} 0 bisects
        return 0
  | _ => IO.eprintln "usage: havocprobe ELF STDIN HWCAP FUEL SPEC K NPERT SEED MAXBISECT ARGV..."; return 2
