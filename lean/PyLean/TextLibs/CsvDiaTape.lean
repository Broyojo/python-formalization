import PyLean.TextLibs.CsvDiaSpec
import PyLean.DiffCore

/-!
A concrete world for the bodies of `CsvDia.lean`: a scripted object, a scripted instance of a subclass of `str` and one of a
subclass of `_csv.Dialect`. Every attribute read, truth test, `__hash__`, `__eq__` and `__init__` of one writes a line to a log and
takes its outcome, an object or an exception, from a tape (an empty tape raises `StopIteration`); on the way it can register and
unregister dialects. The registry is a dict of texts. The `csv.dia` cases of difftest/textlibs_diff.py run the same scripts on
real objects and compare the outcome, the log and the registry. `CsvDiaWrong.lean` runs wrong functions in it.
-/

namespace PyLean.TextLibs.Csv.Dia.Tape

open PyLean PyLean.CoreLibs.Functools.Eff

inductive DV where
  /-- A scripted object, a scripted `str` with a text, a scripted `Dialect`. -/
  | n (i : Nat)
  | sub (i : Nat) (s : List Nat)
  | ds (i : Nat)
  | none
  | int (i : Int)
  | str (s : List Nat)
  | bool (b : Bool)
  /-- An exact `_csv.Dialect`: its number in `DS.made`. -/
  | d (k : Nat)
  /-- `_csv.Dialect`. -/
  | base
  deriving Repr, Inhabited, DecidableEq

def rep : DV → String
  | .n i => "N" ++ toString i
  | .sub i _ => "S" ++ toString i
  | .ds i => "D" ++ toString i
  | .none => "None"
  | .int i => toString i
  | .str s => "s" ++ toString s
  | .bool b => if b then "True" else "False"
  | .d _ => "dialect"
  | .base => "<Dialect>"

/-- What a script does before its outcome: `register_dialect(name, delimiter=';')` or `unregister_dialect(name)`. -/
structure Op where
  reg : Bool
  name : List Nat
  deriving Repr

structure DS where
  tape : List (List Op × Py DV)
  log : List String
  reg : List (DV × DV)
  made : List (Dialect × Option DV)

abbrev M := EM DS

def note (l : String) : M Unit := fun s => (.ok (), { s with log := l :: s.log })
def stopExc : PyExc := .named "StopIteration" ""

def textOf : DV → Option (List Nat)
  | .str s | .sub _ s => some s
  | _ => Option.none

def put (k v : DV) : List (DV × DV) → List (DV × DV)
  | [] => [(k, v)]
  | (a, b) :: r => if textOf a = textOf k then (a, v) :: r else (a, b) :: put k v r

def runOp (s : DS) (o : Op) : DS :=
  if o.reg then
    { s with reg := put (.str o.name) (.d s.made.length) s.reg, made := s.made ++ [({ excel with delimiter := 59 }, Option.none)] }
  else { s with reg := s.reg.filter fun p => textOf p.1 ≠ some o.name }

def pop (effects : Bool) : M DV := fun s =>
  match s.tape with
  | [] => (.error stopExc, s)
  | (ops, x) :: t => (x, (if effects then ops else []).foldl runOp { s with tape := t })

def attrErr {α : Type} : M α := raise (.named "AttributeError" "~")

def isFalse : DV → Bool
  | .bool false => true
  | _ => false

def charV (c : Nat) : DV := if c = NOT_SET then .none else .str [c]

def fieldOf (d : Dialect) (lt : Option DV) : String → Option DV
  | "delimiter" => some (charV d.delimiter)
  | "doublequote" => some (.bool d.doublequote)
  | "escapechar" => some (charV d.escapechar)
  | "lineterminator" => some (lt.getD (.str [13, 10]))
  | "quotechar" => some (charV d.quotechar)
  | "quoting" => some (.int d.quoting)
  | "skipinitialspace" => some (.bool d.skipinitialspace)
  | "strict" => some (.bool d.strict)
  | _ => Option.none

def getT (o : DV) (a : String) : M DV :=
  match o with
  | .n _ | .ds _ => do note s!"get {rep o}.{a}"; pop true
  | .d k => fun s =>
    match (s.made[k]?).bind fun p => fieldOf p.1 p.2 a with
    | some v => (.ok v, s)
    | Option.none => (.error (.named "AttributeError" "~"), s)
  | _ => attrErr

def truthT : DV → M Bool
  | .n i => do note s!"truth N{i}"; let x ← pop true; pure (!isFalse x)
  | .none => pure false
  | .int i => pure (i != 0)
  | .str s | .sub _ s => pure (!s.isEmpty)
  | .bool b => pure b
  | _ => pure true

def tyT : DV → String
  | .n _ => "m.N"
  | .sub _ _ => "m.S"
  | .ds _ => "m.D"
  | .none => "NoneType"
  | .int _ => "int"
  | .str _ => "str"
  | .bool _ => "bool"
  | .d _ => "_csv.Dialect"
  | .base => "type"

/-- `hash(name)` inside a dict operation; a `TypeError` is raised again with the type of the key, Objects/dictobject.c. -/
def hashT : DV → M Unit
  | .sub i s => fun st =>
    match (do note s!"hash S{i}"; let _ ← pop true; pure () : M Unit) st with
    | (.error (.typeError m), st) => (.error (.typeError s!"cannot use '{tyT (.sub i s)}' as a dict key ({m})"), st)
    | r => r
  | _ => pure ()

/-- The entry whose key equals `name`; the keys are exact strings, and only the `__eq__` of a scripted name can be asked. -/
def searchT (name : DV) : List (DV × DV) → M (Option DV)
  | [] => pure Option.none
  | (k, v) :: r =>
    if textOf k = textOf name then
      match name with
      | .sub i _ => do
        note s!"eq S{i}"
        let x ← pop false
        if isFalse x then searchT name r else pure (some v)
      | _ => pure (some v)
    else searchT name r

def findT (name : DV) : M (Option DV) := do
  hashT name
  fun s => searchT name s.reg s

def storeT (name d : DV) : M Unit := do
  hashT name
  let r ← (fun s => searchT name s.reg s : M (Option DV))
  fun s => (.ok (), { s with reg := match r with
    | some _ => put name d s.reg
    | Option.none => s.reg ++ [(name, d)] })

def callText (args : List DV) (kwds : List (String × DV)) : String :=
  ", ".intercalate (args.map rep ++ kwds.map fun p => p.1 ++ "=" ++ rep p.2)

def world : DWorld DS DV where
  text := textOf
  isNone o := o == .none
  exactInt o := match o with
    | .int i => some i
    | _ => Option.none
  isDialect o := match o with
    | .ds _ | .d _ => true
    | _ => false
  tyName := tyT
  truth := truthT
  getattr := getT
  isAttr e := match e with
    | .named "AttributeError" _ | .named "SubAttr" _ => true
    | _ => false
  find := findT
  store := storeT
  alloc _ s := (.ok (.d s.made.length), { s with made := s.made ++ [(excel, Option.none)] })
  fill o d lt s := match o with
    | .d k => { s with made := s.made.set k (d, lt) }
    | _ => s
  base := .base
  ownInit o := match o with
    | .ds _ => true
    | _ => false
  init o args kw := do note s!"init {rep o}({callText args kw})"; let _ ← pop true; pure ()
  none := .none
  hint _ := ""

/-- The state at the start: the registry after `import csv`. -/
def start (tape : List (List Op × Py DV)) : DS :=
  ⟨tape, [], [(.str (strToList "excel"), .d 0), (.str (strToList "excel-tab"), .d 1), (.str (strToList "unix"), .d 2)],
    [(excel, Option.none), (excelTab, Option.none), (unixDialect, some (.str [10]))]⟩

/-! ### Difftest -/

open Lean PyLean.Diff

partial def decV (j : Json) : Except String DV := do
  if j.isNull then return .none
  if let .ok b := j.getBool? then return .bool b
  if let .ok i := j.getInt? then return .int i
  if let .ok n := j.getObjVal? "n" then return .n (← n.getNat?)
  if let .ok n := j.getObjVal? "D" then return .ds (← n.getNat?)
  let s ← (← (← field j "s").getArr?).toList.mapM Json.getNat?
  if let .ok n := j.getObjVal? "S" then return .sub (← n.getNat?) s
  return .str s

def decOut (j : Json) : Except String (List Op × Py DV) := do
  let ops ← (← (← field j "ops").getArr?).toList.mapM fun o => do
    let a ← o.getArr?
    return (⟨← a[0]!.getBool?, strToList (← a[1]!.getStr?)⟩ : Op)
  if let .ok x := j.getObjVal? "x" then
    let m ← getStr j "m"
    return (ops, .error (match (← x.getStr?) with
      | "ValueError" => .valueError m
      | "TypeError" => .typeError m
      | c => .named c m))
  return (ops, .ok (← decV (← field j "v")))

def encChar (c : Nat) : Json := if c = NOT_SET then Json.null else toJson [c]

/-- A dialect: one of `import csv` by its name, a scripted one by its number, a new one by its settings. -/
def encD (s : DS) : DV → Json
  | .d 0 => "excel"
  | .d 1 => "excel-tab"
  | .d 2 => "unix"
  | .d k => match s.made[k]? with
    | some (d, lt) => Json.arr #[encChar d.delimiter, toJson d.doublequote, encChar d.escapechar, toJson d.lineterminator,
        toJson (rep (lt.getD (.str [13, 10]))), encChar d.quotechar, toJson d.quoting, toJson d.skipinitialspace, toJson d.strict]
    | Option.none => "?"
  | v => toJson (rep v)

def runDia (j : Json) : Except String Json := do
  let pos ← (← (← field j "pos").getArr?).toList.mapM decV
  let kw ← (← (← field j "kw").getArr?).toList.mapM fun p => do
    let p ← p.getArr?
    return ((← p[0]!.getStr?), ← decV p[1]!)
  let tape ← (← (← field j "tape").getArr?).toList.mapM decOut
  let (r, s) ← (match ← getStr j "m" with
    | "new" => pure (dialectNew world .base pos kw (start tape))
    | "call" => pure (typeCall world pos kw (start tape))
    | _ => pure (registerDialect world pos kw (start tape)) : Except String (Py DV × DS))
  let out : Json := match r with
    | .ok v => Json.arr #["ok", encD s v]
    | .error e => Json.arr #["exc", toJson e.className, toJson e.message]
  return Json.mkObj [("ok", Json.arr #[out, toJson s.log.reverse,
    Json.arr (s.reg.map fun p => Json.arr #[toJson (rep p.1), encD s p.2]).toArray])]

end PyLean.TextLibs.Csv.Dia.Tape
