import PyLean.CoreLibs.DisMod.Fmt
import PyLean.CoreLibs.Cli.Argparse

/-! Lib/dis.py, CPython 3.15.2: from an object to its code, and what is printed for it. The outside is a structure of answers; an object answers a second question about the same attribute as the first. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

variable {U : Type}
/-- The fields of a code object that are read. `locals` has the names that `_varname_from_oparg` gives, `lines` is `co_lines()`, `poss` is `co_positions()`; `exec` is `get_executor(co, i)`: None, or the opcode and the argument of the executor, or an exception. -/
structure Code (U : Type) where
  name : PStr
  filename : PStr
  argcount : Int
  posonly : Int
  kwonly : Int
  nlocals : Int
  stacksize : Int
  flags : Int
  consts : List U
  names : List PStr
  varnames : List PStr
  freevars : List PStr
  cellvars : List PStr
  locals : List PStr
  code : List Nat
  adaptive : List Nat
  exctable : List Nat
  lines : List (Nat × Nat × Option Int)
  poss : List Pos
  firstline : Int
  exec : List (Nat × R (Option (Int × Int))) := []
/-- `rep` is `repr`, `has` is `hasattr`, `get` an attribute that is read, `code` the fields of an object with `co_code`; `isStr` and `isBytes` are for a str and for bytes or a bytearray; `compile` has the source, the name and the mode; `dict` is `sorted(x.__dict__.items())`; `haveCode` is `isinstance(x, _have_code)`. -/
structure W (U : Type) where
  rep : U → R PStr
  has : U → String → R Bool
  get : U → String → R U
  code : U → Code U
  isStr : U → Bool
  isBytes : U → Option (List Nat)
  tyName : U → PStr
  compile : U → PStr → String → R U
  dict : U → R (List (PStr × U))
  haveCode : U → Bool
  isNone : U → Bool
def isSyntax (c : String) : Bool := c ∈ ["SyntaxError", "IndentationError", "TabError", "_IncompleteInputError"]
variable (Q : W U)
/-- `_try_compile`, :73-84. -/
def tryCompile (i : U × PStr) : R U := match Q.compile i.1 i.2 "eval" with
  | .ok u => .ok u
  | .error e => if isSyntax e.1 then Q.compile i.1 i.2 "exec" else .error e
/-- The chain of `hasattr`, :104-112 and :198-205. -/
def firstAttr (x : U) : List String → R U
  | [] => .ok x
  | n :: l => do if ← Q.has x n then Q.get x n else firstAttr x l
def unwrap (x : U) : R U := do
  let x ← if ← Q.has x "__func__" then Q.get x "__func__" else pure x
  firstAttr Q x ["__code__", "gi_code", "ag_code", "cr_code"]
def noDis (x : U) : String × String := ("TypeError", "don't know how to disassemble " ++ String.ofList ((Q.tyName x).map Char.ofNat) ++ " objects")
/-- `_get_code_object`, :192-213. -/
def getCode (x : U) : R U := do
  let x ← unwrap Q x
  let x ← if Q.isStr x then tryCompile Q (x, cs "<disassembly>") else pure x
  if ← Q.has x "co_code" then pure x else .error (noDis Q x)

/-! ### `_format_code_info`, :246-276 -/

def numbered (l : List PStr) : List PStr := l.mapIdx fun i s => rjust 4 (dec i) ++ cs ": " ++ s
def section' (title : String) (l : List PStr) : List PStr := if l ≠ [] then cs title :: numbered l else []
def reprs (rep : U → R PStr) : List U → R (List PStr)
  | [] => .ok []
  | u :: l => do let s ← rep u; pure (s :: (← reprs rep l))
/-- The fields are read in this order; only the repr of a constant can raise. -/
def codeInfo (rep : U → R PStr) (c : Code U) : R PStr := do
  let k ← reprs rep c.consts
  pure (join [10] ([cs "Name:              " ++ c.name, cs "Filename:          " ++ c.filename, cs "Argument count:    " ++ dec c.argcount, cs "Positional-only arguments: " ++ dec c.posonly, cs "Kw-only arguments: " ++ dec c.kwonly,
    cs "Number of locals:  " ++ dec c.nlocals, cs "Stack size:        " ++ dec c.stacksize, cs "Flags:             " ++ prettyFlags c.flags] ++
    section' "Constants:" k ++ section' "Names:" c.names ++ section' "Variable names:" c.varnames ++ section' "Free variables:" c.freevars ++ section' "Cell variables:" c.cellvars))
/-- `code_info`, :242-244; `show_code`, :278-283, prints it. -/
def codeInfoOf (x : U) : R PStr := do codeInfo Q.rep (Q.code (← getCode Q x))
def ofR : R PStr → Text
  | .ok s => ([s], none)
  | .error e => ([], some e)
def showCode (x : U) : Text := ofR (codeInfoOf Q x)

/-! ### `_get_code_array`, :219-240 -/

def toByte (n : Int) : R Nat := if n < 0 then .error ("OverflowError", "can't convert negative int to unsigned") else if n < 256 then .ok n.toNat else .error ("OverflowError", "int too big to convert")
def swallowed (c : String) : Bool := c = "ValueError" ∨ c = "RuntimeError"
/-- One code unit: what is appended, and whether an executor was found. -/
def unitOf (c : Code U) (i op arg : Nat) : R (List Nat × Bool) :=
  if op = Tab.ENTER_EXECUTOR then do
    let ex ← match (c.exec.lookup i).getD (.ok none) with | .ok e => (.ok e : R (Option (Int × Int))) | .error e => if swallowed e.1 then .ok none else .error e
    match ex with
    | some (o, a) => do let o ← toByte o; let a ← toByte a; pure ([o, a], true)
    | none => pure ([op, arg], false)
  else pure ([op, arg], false)
def unitsGo (c : Code U) (i : Nat) : List Nat → R (List Nat × Bool)
  | [] => .ok ([], false)
  | [_] => .error ("IndexError", "index out of range")
  | op :: a :: l => do
    let u ← unitOf c i op a
    let r ← unitsGo c (i + 2) l
    pure (u.1 ++ r.1, u.2 || r.2)
def codeArray (i : Code U × Bool) : R (List Nat) := if i.2 then do let r ← unitsGo i.1 0 i.1.adaptive; pure (if ¬ r.2 then i.1.adaptive else r.1) else .ok i.1.code

/-! ### Labels, instructions, the disassembly of a code object -/

/-- `dict(pairs)`: the last value of a key, at the place of the first. -/
def dictOf {α : Type} (l : List (Nat × α)) : List (Nat × α) := l.foldl (fun d p => if (d.lookup p.1).isSome then d.map fun q => if q.1 = p.1 then p else q else d ++ [p]) []
def startsOf (c : Code U) : List (Nat × Option Int) := dictOf (lineStarts c.lines)
/-- `labels_map` as a dict. -/
def mapOf (L : List Int) : List (Int × Int) := L.mapIdx fun i x => (x, (i : Int) + 1)
/-- `labels_map[x]`, for an offset with a label. -/
def labelNo (L : List Int) (x : Nat) : Int := ((labelAt L x).getD 0 : Nat)
def labeled (L : List Int) (es : List Entry) : List ((Int × Int × Int) × Entry) := es.map fun e => ((labelNo L e.start, labelNo L e.stop, labelNo L e.target), e)
structure Opts where
  caches : Bool := false
  adaptive : Bool := false
  offsets : Bool := false
  positions : Bool := false
  deriving DecidableEq, Repr
def resOf (c : Code U) (L : List Int) : Res U := { consts := some c.consts, names := some c.names, vars := some c.locals, labels := mapOf L }
def offWidth (b : Bool) (n : Nat) : Nat := if b then (dec (max ((n : Int) - 2) 9999)).length else 0
def srcWidth (o : Opts) (c : Code U) (starts : List (Nat × Option Int)) : Nat := if o.positions then positionsWidth c.poss else linenoWidth (some (starts.map (·.2)))
/-- `get_instructions`, :659-687: an exception of the call, or the generator. `show_caches` is not looked at. -/
def getInstrs (i : U × Option Int × Bool) : R (Gen (Instr U)) := do
  let c := Q.code (← getCode Q i.1)
  let L ← labelsMap (c.code, [])
  let a ← codeArray (c, i.2.2)
  pure (genInstrs Q.rep { code := a, starts := some (startsOf c), off := match i.2.1 with | some n => n - c.firstline | none => 0, poss := c.poss, orig := c.code, res := some (resOf c L) })
/-- `_disassemble_bytes`, :908-922: `f` is the formatter, None for each that is missing. -/
def disBytes (rep : U → R PStr) (i : GC U × Int × List ((Int × Int × Int) × Entry) × Option Fmt) : Text := match i.2.2.2 with
  | none => ([], some ("AssertionError", ""))
  | some f => if i.1.res.isNone then ([], some ("AssertionError", "")) else printInstrs f i.2.1 i.2.2.1 (genInstrs rep i.1)
def andThen {α : Type} (m : R α) (k : α → Text) : Text := match m with | .ok a => k a | .error e => ([], some e)
def Text.seq (t r : Text) : Text := match t.2 with | none => (t.1 ++ r.1, r.2) | some e => (t.1, some e)
/-- `disassemble`, :822-845. -/
def disassemble (i : U × Int × Opts) : Text :=
  let c := Q.code i.1
  let es := parseTable c.exctable
  andThen (labelsMap (c.code, es)) fun L => andThen (codeArray (c, i.2.2.adaptive)) fun a =>
    disBytes Q.rep ({ code := a, starts := some (startsOf c), poss := c.poss, orig := c.code, res := some (resOf c L) }, i.2.1, labeled L es,
      some { lineW := srcWidth i.2.2 c (startsOf c), offW := offWidth i.2.2.offsets c.code.length, labW := 4 + (dec L.length).length, caches := i.2.2.caches, positions := i.2.2.positions })
/-- `RecursionError` stands for the end of the fuel `n`, the depth of the nesting. -/
def tooDeep : Text := ([], some ("RecursionError", "~"))
def constsGo (rec : U → Text) : List U → Text
  | [] => ([], none)
  | x :: l => andThen (Q.has x "co_code") fun b => if b then
      Text.seq ([[]], none) (andThen (Q.rep x) fun s => Text.seq ([cs "Disassembly of " ++ s ++ cs ":"], none) (Text.seq (rec x) (constsGo rec l)))
    else constsGo rec l
/-- `_disassemble_recursive`, :847-859. -/
def disRec (o : Opts) : Nat → U → Option Int → Text
  | 0, _, _ => tooDeep
  | n + 1, x, depth => Text.seq (disassemble Q (x, -1, o)) (if (match depth with | none => true | some d => decide (d > 0)) = true then constsGo Q (fun y => disRec o n y (depth.map (· - 1))) (Q.code x).consts else ([], none))
/-- `_disassemble_str`, :934-936. -/
def disStr (o : Opts) (n : Nat) (i : U × Option Int) : Text := andThen (tryCompile Q (i.1, cs "<dis>")) fun c => disRec Q o n c i.2

/-! ### `distb` and `dis` -/

/-- A traceback: the code and `tb_lasti` of its frame, and of those behind `tb_next`. -/
abbrev Tb (U : Type) := (U × Int) × List (U × Int)
def lastTb (t : Tb U) : U × Int := t.2.getLast?.getD t.1
/-- `sys.last_exc.__traceback__` and `sys.last_traceback`: not there, or None, or a traceback. -/
structure Sys (U : Type) where
  lastExc : Option (Option (Tb U)) := none
  lastTraceback : Option (Option (Tb U)) := none
/-- `distb`, :140-151. Only a traceback that is not given is followed to its last frame. -/
def distb (S : Sys U) (i : Option (Tb U) × Opts) : Text := match i.1 with
  | some t => disassemble Q (t.1.1, t.1.2, i.2)
  | none => match (match S.lastExc with | some t => some t | none => S.lastTraceback) with
    | none => ([], some ("RuntimeError", "no last traceback to disassemble"))
    | some none => ([], some ("AttributeError", "'NoneType' object has no attribute 'tb_next'"))
    | some (some t) => disassemble Q ((lastTb t).1, (lastTb t).2, i.2)
/-- The loop over the attributes of a class or module, :115-124. -/
def dictGo (rec : U → Text) : List (PStr × U) → Text
  | [] => ([], none)
  | (n, x) :: l => if Q.haveCode x then
      let t := rec x
      let t := match t.2 with | some e => if e.1 = "TypeError" then (t.1 ++ [cs "Sorry: " ++ cs e.2], none) else t | none => t
      Text.seq ([cs "Disassembly of " ++ n ++ cs ":"], none) (Text.seq t (Text.seq ([[]], none) (dictGo rec l)))
    else dictGo rec l
/-- `dis`, :86-138. -/
def dis (S : Sys U) (o : Opts) : Nat → U → Option Int → Text
  | 0, _, _ => tooDeep
  | n + 1, x, depth =>
    if Q.isNone x then distb Q S (none, o) else
    andThen (unwrap Q x) fun x => andThen (Q.has x "__dict__") fun b => if b then andThen (Q.dict x) (dictGo Q fun y => dis S o n y depth)
      else andThen (Q.has x "co_code") fun b => if b then disRec Q o n x depth
      else match Q.isBytes x with
      | some l => andThen (labelsMap (l, [])) fun L => disBytes Q.rep ({ code := l, res := some { labels := mapOf L } }, -1, [], some { offW := offWidth o.offsets l.length, labW := 4 + (dec L.length).length, caches := o.caches })
      | none => if Q.isStr x then disStr Q o n (x, depth) else ([], some (noDis Q x))

/-! ### `Bytecode`, :1049-1143 -/

structure BC (U : Type) where
  co : U
  firstLine : Int
  lineOff : Int
  starts : List (Nat × Option Int)
  orig : U
  cur : Option Int
  entries : List Entry
  opts : Opts
  deriving DecidableEq
/-- `__init__`, :1057-1072. -/
def bcInit (i : U × Option Int × Option Int × Opts) : R (BC U) := do
  let x ← getCode Q i.1
  let c := Q.code x
  pure { co := x, firstLine := i.2.1.getD c.firstline, lineOff := match i.2.1 with | none => 0 | some n => n - c.firstline, starts := startsOf c, orig := i.1, cur := i.2.2.1, entries := parseTable c.exctable, opts := i.2.2.2 }
/-- `__iter__`, :1074-1087. -/
def bcIter (b : BC U) : R (Gen (Instr U)) := do
  let c := Q.code b.co
  let L ← labelsMap (c.code, b.entries)
  let a ← codeArray (c, b.opts.adaptive)
  pure (genInstrs Q.rep { code := a, starts := some b.starts, off := b.lineOff, poss := c.poss, orig := c.code, res := some (resOf c L) })
/-- `__repr__`, :1089-1091, with the name of the class. -/
def bcRepr (i : PStr × BC U) : R PStr := do pure (i.1 ++ cs "(" ++ (← Q.rep i.2.orig) ++ cs ")")
/-- `from_traceback`, :1094-1100. -/
def bcFromTb (i : Tb U × Bool × Bool) : R (BC U) := bcInit Q ((lastTb i.1).1, none, some (lastTb i.1).2, { caches := i.2.1, adaptive := i.2.2 })
/-- `info`, :1102-1104. -/
def bcInfo (b : BC U) : R PStr := codeInfo Q.rep (Q.code b.co)
/-- The value of the StringIO, unless an exception came. -/
def value (t : Text) : R PStr := match t.2 with | some e => .error e | none => .ok (t.1.flatMap (· ++ [10]))
/-- `dis`, :1106-1143. The width of the lines is that of the numbers before `first_line` is added. -/
def bcDis (b : BC U) : R PStr := do
  let c := Q.code b.co
  let a ← codeArray (c, b.opts.adaptive)
  let L ← labelsMap (c.code, b.entries)
  value (disBytes Q.rep ({ code := a, starts := some b.starts, off := b.lineOff, poss := c.poss, orig := c.code, res := some (resOf c L) }, b.cur.getD (-1), labeled L b.entries,
    some { lineW := srcWidth b.opts c b.starts, offW := offWidth b.opts.offsets a.length, labW := 4 + (dec L.length).length, caches := b.opts.caches, positions := b.opts.positions }))

/-! ### `main`, :1146-1169 -/

def flagAct {V : Type} (a b : String) (d : String) (h : String) : Argparse.Act V := { opts := [cs a, cs b], dest := d, nargs := .zero, kind := .const true, dflt := .bool false, help := some (cs h) }
def mainParser {V : Type} : Argparse.Parser V where
  acts := [
    { opts := [cs "-h", cs "--help"], dest := "help", nargs := .zero, kind := .help, help := some (cs "show this help message and exit") },
    flagAct "-C" "--show-caches" "show_caches" "show inline caches", flagAct "-O" "--show-offsets" "show_offsets" "show instruction offsets",
    flagAct "-P" "--show-positions" "show_positions" "show instruction positions", flagAct "-S" "--specialized" "specialized" "show specialized bytecode",
    { opts := [], dest := "infile", nargs := .opt, dflt := .str (cs "-"), help := none }]
/-- `parse_args` ends with the help or with an error; or this is printed. -/
inductive Main where
  | help
  | usage (msg : PStr)
  | text (t : Text)
  deriving DecidableEq, Repr
/-- `read none` is `sys.stdin.buffer.read()`, `read (some p)` opens and reads the file `p`. -/
def main {V : Type} (E : Argparse.Env V) (S : Sys U) (read : Option PStr → R U) (n : Nat) (args : List PStr) : Main := match Argparse.parse E mainParser args with
  | .error .help => .help
  | .error (.error m) => .usage m
  | .ok ns => .text (
    let f := ns.str "infile"
    andThen (read (if f = cs "-" then none else some f)) fun s => andThen (Q.compile s (if f = cs "-" then cs "<stdin>" else f) "exec") fun c =>
      dis Q S { caches := ns.bool "show_caches", adaptive := ns.bool "specialized", offsets := ns.bool "show_offsets", positions := ns.bool "show_positions" } n c none)
end PyLean.CoreLibs.DisMod
