import PyLean.Pickle.ToolsDis

/-!
`pickletools.dis` (`Lib/pickletools.py:2423-2592`, 3.15.2) with its output as a user
callback and with the colour theme.

* `out.write`: `dis` prints through `print(..., file=out)`, and `print`
  (`Python/bltinmodule.c:2316-2391`) calls `out.write` once per argument, once per
  separator and once for `end`. Each call is a `Writer`: any action on the state of the
  output that may raise; an exception propagates out of `dis` at once. With `out=None`,
  `print` writes to `sys.stdout`, which is one more writer (one that keeps nothing when
  `sys.stdout` is `None`, `:2329-2333`).
* the theme: `t = get_theme(tty_file=out).pickletools` (`:2474`) is an action of its own
  (`_colorize.can_colorize` reads the environment and calls `out.fileno()` and
  `out.isatty()`); its result is a `PTheme`, the colourless one or the default one in
  practice, but any strings here.
* `decolor(line)` (`:2559`): the visible length of a line is the length of the same line
  with every theme string empty. Scope (stated): this equals `len(decolor(line))` when
  the theme's strings are ANSI codes, as in every theme `_colorize` builds (no argument
  text holds an escape character: `repr` and `ascii` escape it).
* the memo dict is part of the state, so its final value is observable after an
  exception too. Scope (stated): its keys are ints and its values are stack objects
  (named by `name`); `out.write` and the theme do not touch it.
* the pickle is bytes or a file over bytes whose `read` and `readline` do not raise, as
  in `genops` (`Tools.lean`); `tell` works, is missing, or always raises (as on
  `sys.stdin.buffer` over a pipe: `OSError: [Errno 29] Illegal seek`).

`ToolsDisIO.lean` proves that this model, with the colourless theme and a writer that
appends to a string, is the `dis` of `Tools.lean`, so `DisChecks`, `DisFollowsGenops`
and `DisNoIndexError` speak of it.
-/

namespace PyLean.Pickle

open PyLean

/-- `get_theme(...).pickletools`, `Lib/_colorize.py:386-399`. -/
structure PTheme where
  annotation : String
  arg_number : String
  arg_string : String
  mark : String
  op_call : String
  op_container : String
  op_memo : String
  op_meta : String
  op_stack : String
  opcode_code : String
  position : String
  proto : String
  reset : String
  deriving Repr, DecidableEq, Inhabited

/-- `theme_no_color`: every string empty (`Lib/_colorize.py:152-156`, :608). -/
def PTheme.none : PTheme := ⟨"", "", "", "", "", "", "", "", "", "", "", "", ""⟩

/-- The default `Pickletools` section (`Lib/_colorize.py:16-39`, :386-399). -/
def PTheme.dflt : PTheme :=
  { annotation := "\x1b[90m", arg_number := "\x1b[33m", arg_string := "\x1b[32m",
    mark := "\x1b[90m", op_call := "\x1b[32m", op_container := "\x1b[94m",
    op_memo := "\x1b[35m", op_meta := "\x1b[90m", op_stack := "\x1b[1;31m",
    opcode_code := "\x1b[36m", position := "\x1b[90m", proto := "\x1b[33m",
    reset := "\x1b[0m" }

/-- `_opcode_color_attr.get(name)`, `:2214-2239`. -/
def opAttr (t : PTheme) (name : String) : Option String :=
  if name ∈ ["BUILD", "EXT1", "EXT2", "EXT4", "GLOBAL", "INST", "NEWOBJ", "NEWOBJ_EX", "OBJ",
      "REDUCE", "STACK_GLOBAL"] then some t.op_call
  else if name ∈ ["ADDITEMS", "APPEND", "APPENDS", "DICT", "EMPTY_DICT", "EMPTY_LIST",
      "EMPTY_SET", "EMPTY_TUPLE", "FROZENSET", "LIST", "SETITEM", "SETITEMS", "TUPLE",
      "TUPLE1", "TUPLE2", "TUPLE3"] then some t.op_container
  else if name ∈ ["BINGET", "BINPUT", "GET", "LONG_BINGET", "LONG_BINPUT", "MEMOIZE", "PUT"] then
    some t.op_memo
  else if name ∈ ["BINPERSID", "FRAME", "MARK", "PERSID", "PROTO"] then some t.op_meta
  else if name ∈ ["DUP", "POP", "POP_MARK", "STOP"] then some t.op_stack
  else none

/-- `opcode_color` and `opcode_reset`, `:2479-2481`. -/
def opColor (t : PTheme) (name : String) : String × String :=
  match opAttr t name with
  | some c => (c, t.reset)
  | none => ("", "")

/-- The state of the output and the memo dict `dis` mutates. -/
structure DW (σ : Type) where
  out : σ
  memo : List (Int × String)

/-- `out.write(x)`: the new state of the output, and the exception it raised. -/
abbrev Writer (σ : Type) := σ → String → σ × Option PyExc

/-- An exception keeps the output and the memo as they were when it was raised. -/
abbrev DIO (σ α : Type) := StateT (DW σ) (Except (PyExc × DW σ)) α

def dWrite {σ : Type} (w : Writer σ) (x : String) : DIO σ Unit := fun st =>
  match w st.out x with
  | (o, none) => .ok ((), { st with out := o })
  | (o, some e) => .error (e, { st with out := o })

def dThrow {σ α : Type} (e : PyExc) : DIO σ α := fun st => .error (e, st)

def dLift {σ α : Type} (r : Py α) : DIO σ α := fun st =>
  match r with
  | .ok a => .ok (a, st)
  | .error e => .error (e, st)

/-- Writes in order, stopping at the first that raises. -/
def dWrites {σ : Type} (w : Writer σ) : List String → DIO σ Unit
  | [] => pure ()
  | x :: r => do dWrite w x; dWrites w r

/-- `print(*xs, end=e, file=out)` with the default `sep`, `Python/bltinmodule.c:2360-2389`:
each argument, `" "` between two, then `end`. -/
def dPrint {σ : Type} (w : Writer σ) (xs : List String) (e : String) : DIO σ Unit :=
  dWrites w (xs.intersperse " " ++ [e])

/-- `print(f"{t.position}{pos:5d}:{t.reset}", end=' ', file=out)`, `:2476-2477`. -/
def posPrint {σ : Type} (w : Writer σ) (t : PTheme) : Option Nat → DIO σ Unit
  | some p => dPrint w [t.position ++ fmt5 p ++ ":" ++ t.reset] " "
  | none => pure ()

/-- The start of the line, `:2482-2486`, and its visible length. `indentchunk *
len(markstack)` is `' ' * indentlevel` repeated (`''` for a negative `indentlevel`). -/
def lineHead (t : PTheme) (il : Int) (depth : Nat) (info : OpInfo) : String × Nat :=
  let code := pad4 (codeRepr info.code)
  let ind := spaces (il.toNat * depth)
  (t.opcode_code ++ code ++ t.reset ++ " " ++ ind ++ (opColor t info.name).1 ++ info.name ++
    (opColor t info.name).2, code.length + 1 + ind.length + info.name.length)

/-- `isinstance(arg, (int, float))`, `:2550-2554`: bools are ints. -/
def argNum : TV → Bool
  | .int _ | .bool _ | .float _ => true
  | _ => false

/-- `line += f" {arg_color}{arg_text}{t.reset}"`, `:2545-2555`. -/
def argPiece (t : PTheme) (info : OpInfo) : Option TV → Py (String × Nat)
  | none => .ok ("", 0)
  | some a =>
    match argRepr info.name a with
    | .ok r => .ok (" " ++ (if argNum a then t.arg_number else t.arg_string) ++ r ++ t.reset,
        1 + r.length)
    | .error e => .error e

/-- `:2542-2557`, with the visible length. -/
def argTextC (t : PTheme) (info : OpInfo) (arg : Option TV) (mm : Option String) (line : String)
    (vis : Nat) : Py (String × Nat) :=
  if arg.isNone && mm.isNone then .ok (line, vis)
  else
    let pad := spaces (10 - info.name.length)
    match argPiece t info arg with
    | .error e => .error e
    | .ok (ap, av) =>
      match mm with
      | some m => .ok (line ++ pad ++ ap ++ " " ++ t.mark ++ m ++ t.reset,
          vis + pad.length + av + 1 + m.length)
      | none => .ok (line ++ pad ++ ap, vis + pad.length + av)

/-- `:2558-2566`: the line and the new `annocol`. -/
def annotateC (t : PTheme) (info : OpInfo) (ann annocol : Int) (line : String) (vis : Nat) :
    String × Int :=
  if ann = 0 then (line, annocol)
  else
    let col := max (vis : Int) annocol
    (line ++ spaces (annocol - vis).toNat ++ " " ++ t.annotation ++ info.doc ++ t.reset,
      if col > 50 then ann else col)

/-- The emulated stack (top first), the highest protocol, the mark stack and the
annotation column. -/
structure DisS where
  stack : List String := []
  maxproto : Int := -1
  markstack : List (Option Nat) := []
  annocol : Int

/-- The stack effects, `:2574-2584`. -/
def stackEff (stack : List String) (markstack : List (Option Nat)) (numtopop : Nat)
    (after : List String) (pos : Option Nat) : Py (List String × List (Option Nat)) :=
  if stack.length < numtopop then
    .error (.valueError s!"tries to pop {numtopop} items from stack with only {stack.length} items")
  else
    .ok (after.reverse ++ stack.drop numtopop,
      if after.contains markObj then pos :: markstack else markstack)

/-- `:2568-2584`: the delayed complaint, then the stack effects. -/
def disFinish {σ : Type} (errormsg : Option String) (stack : List String)
    (markstack : List (Option Nat)) (numtopop : Nat) (after : List String) (pos : Option Nat)
    (maxproto annocol : Int) : DIO σ DisS :=
  match errormsg with
  | some msg => dThrow (.valueError msg)
  | none => do
    let (st, ms) ← dLift (stackEff stack markstack numtopop after pos)
    return { stack := st, maxproto, markstack := ms, annocol }

/-- `memo` in the state, `memo[k] = v` included. -/
def getMemo {σ : Type} : DIO σ (List (Int × String)) := fun st => .ok (st.memo, st)
def setMemo {σ : Type} (m : List (Int × String)) : DIO σ Unit := fun st => .ok ((), { st with memo := m })

/-- The body of the loop of `dis`, `:2476-2584`. -/
def disStepIO {σ : Type} (w : Writer σ) (t : PTheme) (il ann : Int) (s : DisS) (op : GenOp) :
    DIO σ DisS := do
  posPrint w t op.pos
  let hd := lineHead t il s.markstack.length op.info
  let maxproto := max s.maxproto (op.info.proto : Int)
  let m ← dLift (markPhase op.info s.stack s.markstack)
  let memo ← getMemo
  let k ← dLift (memoPhase op.info op.arg m.stack memo m.markmsg m.errormsg)
  setMemo k.memo
  let la ← dLift (argTextC t op.info op.arg k.markmsg hd.1 hd.2)
  let lc := annotateC t op.info ann s.annocol la.1 la.2
  dPrint w [lc.1] "\n"
  disFinish k.errormsg m.stack m.markstack m.numtopop k.after op.pos maxproto lc.2

/-- `:2586-2592`. -/
def disEndIO {σ : Type} (w : Writer σ) (t : PTheme) (s : DisS) : DIO σ Unit := do
  dPrint w ["highest protocol among opcodes =", t.proto ++ toString s.maxproto ++ t.reset] "\n"
  if s.stack.isEmpty then pure ()
  else dThrow (.valueError s!"stack not empty after STOP: [{", ".intercalate s.stack.reverse}]")

/-- The loop of `dis` over `genops` (`:2475`), which parses lazily. -/
def disLoopIO {σ : Type} (w : Writer σ) (t : PTheme) (tell : Bool) (il ann : Int) (data : Bytes) :
    Nat → Nat → DisS → DIO σ Unit
  | 0, _, _ => dThrow .modelFuel
  | f + 1, pos, s => do
    let r ← dLift (genopStep tell pos data)
    let s' ← disStepIO w t il ann s r.1
    if r.1.info.code == oSTOP then disEndIO w t s'
    else disLoopIO w t tell il ann data f r.2 s'

/-- How the pickle answers `tell()`: it works, the file has none (`pos` is `None`), or it
always raises (the first `getpos()` of `_genops`, `:2306`, raises before anything is
read). -/
inductive TellMode where
  | yes
  | no
  | raises (e : PyExc)
  deriving Repr, DecidableEq

/-- What follows `get_theme`, `:2475-2592`. -/
def disRun {σ : Type} (w : Writer σ) (t : PTheme) (tell : TellMode) (il ann : Int) (data : Bytes) :
    DIO σ Unit :=
  match tell with
  | .raises e => dThrow e
  | .yes => disLoopIO w t true il ann data (data.length + 1) 0 { annocol := ann }
  | .no => disLoopIO w t false il ann data (data.length + 1) 0 { annocol := ann }

/-- `dis(pickle, out, memo, indentlevel, annotate)`, `:2423-2592`: the output and the memo
afterwards, and the exception raised. `theme` is `get_theme(tty_file=out).pickletools`. -/
def disIO {σ : Type} (w : Writer σ) (theme : DIO σ PTheme) (tell : TellMode) (data : Bytes)
    (memo : List (Int × String)) (il ann : Int) (out : σ) : DW σ × Option PyExc :=
  let prog : DIO σ Unit := do
    let t ← theme
    disRun w t tell il ann data
  match prog ⟨out, memo⟩ with
  | .ok ((), st) => (st, none)
  | .error (e, st) => (st, some e)

/-- A writer that appends to a string and never raises: `io.StringIO`. -/
def strW : Writer String := fun o x => (o ++ x, none)

end PyLean.Pickle
