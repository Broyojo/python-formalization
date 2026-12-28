import PyLean.CoreLibs.ProfMod.Model

/-! Lib/profile.py, CPython 3.15.2: running a program under the profiler, the reports, and calibration. -/

namespace PyLean.CoreLibs.ProfMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod

/-- An object that a method takes or gives back: None, the profiler itself, or another one, by its number -/
inductive Ref where
  | none | self | obj (n : Nat)
  deriving DecidableEq, Repr
/-- Outside: the files and streams of pstats, the clocks, `sys.setprofile` with a method of the profiler or None, and what the program does, whose events change the profiler. Dicts and objects are known by number. -/
structure World (ω : Type) where
  ps : PstatsMod.World ω
  T : Timers ω
  setprofile : Option Hook → ω → Option Exc × ω
  /-- `exec(cmd, globals, locals)` -/
  exec : Txt → Nat → Nat → Prof → ω → R Unit × (Prof × ω)
  /-- `func(*args, **kw)`, and `repr(func)` -/
  call : Nat → List Ref → List (Txt × Ref) → Prof → ω → R Ref × (Prof × ω)
  reprFunc : Nat → ω → R Txt × ω
  /-- `__main__.__dict__` -/
  main : Nat
  /-- `f(m)` of `_calibrate_inner` without a profiler; its `globals()` and `locals()`; the text of a number -/
  work : Int → ω → R Unit × ω
  globals : Nat
  locals : Nat
  num : Num → Txt
variable {ω : Type} (W : World ω)

/-- `sys.setprofile(self.dispatcher)`, then `m`, then `sys.setprofile(None)` in any case; if the first raises, `m` does not run. :431-435, :441-445 -/
def profiled {α : Type} (m : Prof → ω → R α × (Prof × ω)) (s : Prof) (w : ω) : R α × (Prof × ω) :=
  match W.setprofile (some s.clock.hook) w with
  | (some e, w) => (.error e, (s, w))
  | (none, w) =>
    let r := m s w
    match W.setprofile none r.2.2 with
    | (some e, w) => (.error e, (r.2.1, w))
    | (none, w) => (r.1, (r.2.1, w))
/-- `Profile.runctx`, :429-436; it returns the profiler itself. -/
def runctx (cmd : Txt) (globals locals : Nat) (s : Prof) (w : ω) : R Ref × (Prof × ω) :=
  match setCmd cmd s with
  | (.error e, s) => (.error e, (s, w))
  | (.ok _, s) => let r := profiled W (W.exec cmd globals locals) s w; (r.1.map fun _ => .self, r.2)
/-- `Profile.run`, :424-427 -/
def run (cmd : Txt) (s : Prof) (w : ω) : R Ref × (Prof × ω) := runctx W cmd W.main W.main s w
/-- `Profile.runcall`, :439-445 -/
def runcall (func : Nat) (args : List Ref) (kw : List (Txt × Ref)) (s : Prof) (w : ω) : R Ref × (Prof × ω) :=
  match W.reprFunc func w with
  | (.error e, w) => (.error e, (s, w))
  | (.ok t, w) => match setCmd t s with
    | (.error e, s) => (.error e, (s, w))
    | (.ok _, s) => profiled W (W.call func args kw) s w

/-- A profiler object as pstats sees it: `create_stats()`, and its attribute `stats`, which may be missing -/
structure Holder (σ ω : Type) where
  ps : PstatsMod.World ω
  create : σ → ω → R Unit × (σ × ω)
  get : σ → Option Stats
  put : σ → Stats → σ
/-- The world of pstats with this profiler as its only profile object -/
def liftG {σ : Type} (H : Holder σ ω) : PstatsMod.World (σ × ω) where
  write i t s := let r := H.ps.write i t s.2; (r.1, (s.1, r.2))
  opens t wb s := let r := H.ps.opens t wb s.2; (r.1, (s.1, r.2))
  load f s := let r := H.ps.load f s.2; (r.1, (s.1, r.2))
  dump f st s := let r := H.ps.dump f st s.2; (r.1, (s.1, r.2))
  close f s := let r := H.ps.close f s.2; (r.1, (s.1, r.2))
  stamp t s := let r := H.ps.stamp t s.2; (r.1, (s.1, r.2))
  create _ s := match H.create s.1 s.2 with | (.ok _, s) => (none, s) | (.error e, s) => (some e, s)
  getStats _ s := (match H.get s.1 with | some st => .ok (st.map fun p => .entry p.1 p.2) | none => .error (.raised (tx "AttributeError") (tx "stats")), s)
  clear _ s := (none, (H.put s.1 [], s.2))
  repr := H.ps.repr
  reprObj := H.ps.reprObj
  reprCls := H.ps.reprCls
  isOS := H.ps.isOS
  isExc := H.ps.isExc
  str := H.ps.str
  cls := H.ps.cls
  arg1 := H.ps.arg1
  split := H.ps.split
  toInt := H.ps.toInt
  toFloat := H.ps.toFloat
abbrev holder : Holder Prof ω := ⟨W.ps, createStats W.T, Prof.stats, fun s st => { s with stats := some st }⟩
abbrev lift : PstatsMod.World (Prof × ω) := liftG (holder W)
/-- The argument `sort`: a tuple, or anything else -/
inductive SortArg where
  | tuple (l : List Field) | one (f : Field)
  deriving DecidableEq, Repr
/-- `if not isinstance(sort, tuple): sort = (sort,)` -/
def SortArg.fields : SortArg → List Field | .tuple l => l | .one f => [f]
/-- `pstats.Stats(self).strip_dirs().sort_stats(*sort).print_stats()`; no pattern is searched. -/
def printG {σ : Type} (H : Holder σ ω) (X : Outside) (sort : SortArg) (s : σ) (w : ω) : R Unit × (σ × ω) :=
  match newStats (liftG H) false [.arg (.profile 0)] none (s, w) with
  | (.error e, s) => (.error e, s)
  | (.ok (o, st), s) => match stripDirs o with
    | (_, .error e) => (.error e, s)
    | (o, .ok _) => match sortStats sortDefault o sort.fields with
      | (_, .error e) => (.error e, s)
      | (o, .ok _) =>
        let r := PstatsMod.printStats ((liftG H).write st) X [] (o, s)
        (r.1, r.2.2)
/-- `self.create_stats(); marshal.dump(self.stats, f)` -/
def bodyG {σ : Type} (H : Holder σ ω) (f : Nat) (s : σ × ω) : R Unit × (σ × ω) := match H.create s.1 s.2 with
  | (.error e, s) => (.error e, s)
  | (.ok _, s) => (liftG H).dump f ((H.get s.1).getD []) s
/-- `with open(file, 'wb') as f: ...` -/
def dumpG {σ : Type} (H : Holder σ ω) (file : Txt) (s : σ) (w : ω) : R Unit × (σ × ω) := withFile (liftG H) file true (bodyG H) (s, w)
/-- `Profile.print_stats`, :396-400 -/
def printStats (X : Outside) (sort : SortArg) (s : Prof) (w : ω) : R Unit × (Prof × ω) := printG (holder W) X sort s w
/-- `print_stats()`: the sort is -1. -/
def printPlain (X : Outside) (s : Prof) (w : ω) : R Unit × (Prof × ω) := printStats W X (.one (.int false (-1))) s w
abbrev body := bodyG (holder W)
/-- `Profile.dump_stats`, :402-405 -/
def dumpStats (file : Txt) (s : Prof) (w : ω) : R Unit × (Prof × ω) := dumpG (holder W) file s w

/-! ### `_Utils`, and the functions of the module -/

/-- A profiler class, whose objects are known by number, and whether an exception is a SystemExit -/
structure Cls (ω : Type) where
  new : ω → R Nat × ω
  run : Nat → Txt → ω → R Unit × ω
  runctx : Nat → Txt → Nat → Nat → ω → R Unit × ω
  dump : Nat → Txt → ω → R Unit × ω
  print : Nat → SortArg → ω → R Unit × ω
  isExit : Exc → Bool
variable (C : Cls ω)
/-- `_Utils._show`, :78-82 -/
def utilsShow (prof : Nat) (filename : Option Txt) (sort : SortArg) (w : ω) : R Unit × ω := match filename with
  | some f => C.dump prof f w
  | none => C.print prof sort w
/-- The common body of :60-67 and :69-76 -/
def utilsBody (go : Nat → ω → R Unit × ω) (filename : Option Txt) (sort : SortArg) (w : ω) : R Unit × ω :=
  match C.new w with
  | (.error e, w) => (.error e, w)
  | (.ok prof, w) =>
    let r := go prof w
    let left : R Unit := match r.1 with | .error e => if C.isExit e then .ok () else .error e | .ok _ => .ok ()
    match utilsShow C prof filename sort r.2 with
    | (.error e, w) => (.error e, w)
    | (.ok _, w) => (left, w)
def utilsRun (statement : Txt) := utilsBody C fun p => C.run p statement
def utilsRunctx (statement : Txt) (globals locals : Nat) := utilsBody C fun p => C.runctx p statement globals locals
/-- `run(statement, filename=None, sort=-1)`, :90-101 -/
def moduleRun (statement : Txt) (filename : Option Txt := none) (sort : SortArg := .one (.int false (-1))) : ω → R Unit × ω := utilsRun C statement filename sort
/-- `runctx(...)`, :103-109 -/
def moduleRunctx (statement : Txt) (globals locals : Nat) (filename : Option Txt := none) (sort : SortArg := .one (.int false (-1))) : ω → R Unit × ω := utilsRunctx C statement globals locals filename sort

/-! ### Calibration -/

/-- `'%d' % x` of a finite float -/
def intText (x : F64) : Txt := dec x.truncInt
/-- `if verbose: print(text, x)` -/
def tell (verbose : Bool) (text : String) (x : Num) (w : ω) : Option Exc × ω :=
  if verbose then match wrs (W.ps.write 0) (piece [tx text, W.num x]) ({}, w) with
    | (.error e, (_, w)) => (some e, w)
    | (.ok _, (_, w)) => (none, w)
  else (none, w)
/-- The loop over `p.timings`, :538-544: `total_calls` and `reported_time` -/
def tally (l : Dict Func Timing) : Num × Num :=
  l.foldl (fun r p => if p.1.name = tx "f" ∨ p.1.name = tx "f1" then (r.1.add (.i p.2.cc), r.2.add p.2.tt) else r) (.f (F64.ofInt 0), .f (F64.ofInt 0))
abbrev IO' (ω α : Type) := ω → R α × ω
def andThen {α β : Type} (m : IO' ω α) (k : α → IO' ω β) : IO' ω β := fun w => match m w with | (.ok a, w) => k a w | (.error e, w) => (.error e, w)
def telling (verbose : Bool) (text : String) (x : Num) : IO' ω Unit := fun w => match tell W verbose text x w with | (none, w) => (.ok (), w) | (some e, w) => (.error e, w)
/-- `_calibrate_inner`, :499-559 -/
def calibrateInner (cls : Num) (m : Int) (verbose : Bool) (s : Prof) : IO' ω Num :=
  let time := getTime W.T s.clock
  andThen (W.work m) fun _ =>
  andThen time fun t0 =>
  andThen (W.work m) fun _ =>
  andThen time fun t1 =>
  let plain := t1.sub t0
  andThen (telling W verbose "elapsed time without profiling =" plain) fun _ =>
  andThen (newProfile W.T cls .off none) fun p =>
  andThen time fun t0 =>
  andThen (fun w => match runctx W (tx "f(m)") W.globals W.locals p w with | (.ok _, (p, w)) => (.ok p, w) | (.error e, (_, w)) => (.error e, w)) fun p =>
  andThen time fun t1 =>
  andThen (telling W verbose "elapsed time with profiling =" (t1.sub t0)) fun _ =>
  let r := tally p.timings
  andThen (telling W verbose "'CPU seconds' profiler reported =" r.2) fun _ =>
  andThen (telling W verbose "total # calls =" r.1) fun _ => fun w =>
  if r.1.val ≠ (Num.i (m + 1)).val then (.error (.raised (tx "ValueError") (tx "internal error: total calls = " ++ intText r.1.toF)), w) else
  if r.1.val = (0, 0) then (.error (.raised (tx "ZeroDivisionError") (tx "division by zero")), w) else
  let mean := Num.f (F64.div (F64.div (r.2.sub plain).toF (F64.ofInt 2)) r.1.toF)
  andThen (telling W verbose "mean stopwatch overhead per profile event =" mean) (fun _ w => (.ok mean, w)) w
/-- `calibrate`, :488-497; `exact`: the class is Profile itself. The bias is 0 for the object while it runs, and as before afterwards. -/
def calibrate (exact : Bool) (cls : Num) (m : Int) (verbose : Bool) (s : Prof) (w : ω) : R Num × (Prof × ω) :=
  if exact = false then (.error (.typeError (tx "Subclasses must override .calibrate().")), (s, w)) else
  let saved := s.bias
  let s := { s with bias := .i 0 }
  let r := calibrateInner W cls m verbose s w
  (r.1, ({ s with bias := saved }, r.2))
end PyLean.CoreLibs.ProfMod
