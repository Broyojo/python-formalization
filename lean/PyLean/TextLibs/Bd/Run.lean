import PyLean.TextLibs.Bd.Step

/-! Lib/bdb.py: a new Bdb, set_trace, and the methods that run a program -/

namespace PyLean.TextLibs.Bd

open PyLean PyLean.CoreLibs.Cli

/-- `reset` (:244-249) -/
def reset (w : W) : W := setStop none none 0 false none none { w with bot := none }
/-- `Bdb.__init__` (:194-213). stopframe and the like are not set by it; reset does that. -/
def mkBdb (skip : Option (List T)) (backend : T) (w : W) : R Unit :=
  let w1 := { w with skip := skip.getD [], breaks := [], cache := [], saved := [], returning := none, opcodes := false, enter := none, cmdf := none, cmdl := none }
  if backend = cs "monitoring" then (.ok (), loadBreaks { w1 with mon := true })
  else if backend = cs "settrace" then (.ok (), loadBreaks { w1 with mon := false })
  else (.error (err "ValueError" (cs "Invalid backend '" ++ backend ++ cs "'")), w)
/-- The loop of set_trace over the frames (:615-621) -/
def traceUp : Nat → Option Nat → W → W
  | 0, _, w => w
  | _, none, w => w
  | n + 1, some f, w =>
    let w := { w.setFr f (fun x => { x with trace := true }) with bot := some f }
    let w := { w with saved := dset f ((w.fr f).lns, (w.fr f).ops) w.saved }
    let w := w.setFr f fun x => { x with lns := true }
    traceUp n (w.fr f).back w
/-- `if frame is None: frame = sys._getframe().f_back` -/
def orCaller (cur : Option Nat) : Option Nat → Option Nat | none => cur | some f => some f
/-- `set_trace` (:599-625), called from the frame `cur` -/
def setTrace (cur frame : Option Nat) (w : W) : W :=
  if w.enter ≠ none then w else
  let w := stopTrace w
  let frame := orCaller cur frame
  let w := reset w
  let w := { w with enter := frame }
  let w := traceUp (fuel frame) frame w
  let w := setStepinstr w
  startTrace { w with enter := none }
/-- A command: a text that compile refuses, or a program, which is run in two namespaces and may do anything to the state. Namespaces are numbers; 0 is that of `__main__`. -/
inductive Cmd (α : Type) | bad (e : E) | code (p : Nat → Nat → W → R α)
/-- `try: ... except BdbQuit: pass finally: self.quitting = True; self.stop_trace()` -/
def guarded {α : Type} (p : W → R α) (w : W) : R (Option α) :=
  let r : R (Option α) := match p w with
    | (.ok v, w) => (.ok (some v), w)
    | (.error e, w) => if e.cls = "BdbQuit" then (.ok none, w) else (.error e, w)
  (r.1, stopTrace { r.2 with quitting := true })
/-- `if namespace is None: namespace = d` -/
def spaceOr (d : Nat) : Option Nat → Nat | none => d | some x => x
/-- `run` (:897-917); `runctx` (:939-942) is it. -/
def runCmd {α : Type} (cmd : Cmd α) (g l : Option Nat) (w : W) : R Unit :=
  let g := spaceOr 0 g
  let l := spaceOr g l
  let w := reset w
  match cmd with
  | .bad e => (.error e, w)
  | .code p => bnd (guarded (p g l) (startTrace w)) fun _ w => (.ok (), w)
def runctx {α : Type} (cmd : Cmd α) (g l : Option Nat) (w : W) : R Unit := runCmd cmd g l w
/-- `runeval` (:919-937); eval compiles the text itself, so that a bad one raises inside. -/
def runeval {α : Type} (p : Nat → Nat → W → R α) (g l : Option Nat) (w : W) : R (Option α) :=
  let g := spaceOr 0 g
  let l := spaceOr g l
  guarded (p g l) (startTrace (reset w))
/-- An argument of a call: any object, by its number; `args` in order, `kwds` by their names -/
structure Args where
  args : List Nat := []
  kwds : List (T × Nat) := []
  deriving DecidableEq, Repr
/-- `runcall` (:946-961): func is any program that is given arguments. -/
def runcall {α : Type} (func : Args → W → R α) (a : Args) (w : W) : R (Option α) := guarded (func a) (startTrace (reset w))
end PyLean.TextLibs.Bd
