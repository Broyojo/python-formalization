import PyLean.DiffCore
import PyLean.ImportSys.ZipDiff
import PyLean.ImportSys.ZipReprObj
import PyLean.ImportSys.ResKnot

/-!
Differential-testing handler for `zipimporter.__repr__` over arbitrary attribute values
(`ImportSys/ZipReprObj.lean`) and for the `importlib.resources` models
(`ImportSys/Resources*.lean`); cases from `difftest/importsys_res.py`. Every case records the
Python-level callbacks it runs, in order (`log`), and the outcome is that log with the value or
exception.
-/

namespace PyLean.ImportSys.Rsrc

open Lean PyLean.ImportSys PyLean.ImportSys.Zip PyLean.ImportSys.CachePath

/-- The outcome: `{"ok": {"log": [...], "val": v}}` or `{"ok": {"log": [...], "exc": c, "msg": m}}`. -/
def encOut (log : List String) (r : Except Exc Json) : Json :=
  match r with
  | .ok v => Json.mkObj [("ok", Json.mkObj [("log", toJson log), ("val", v)])]
  | .error e => Json.mkObj [("ok", Json.mkObj [("log", toJson log), ("exc", toJson e.cls),
      ("msg", toJson e.msg)])]

/-! ### `zrepr`: `vals` = [archive, path_sep, prefix]

A value is `{"absent": true}` (attribute deleted / global deleted), `{"s": t}` (an exact `str`),
`{"int": n}`, `{"path": t}` (`pathlib.PurePosixPath(t)`, formatted by `object.__format__` as
`str()`), `{"obj": tag, "res": r}` (an instance of `F`) or `{"sub": text, "tag": tag, "res": r}`
(an instance of the `str` subclass `SS`); `F`/`SS.__format__` logs `fmt:<tag>:<spec>` and then
does `r`: `{"str": t}` returns `t`, `{"bad": true}` returns `5`, `{"raise": m}` raises
`ValueError(m)`. -/

def reprEnv (vals : Array Json) : ReprEnv (List String) Json where
  archive _ s := match (vals.getD 0 .null) with
    | v => if (v.getObjVal? "absent").isOk then
        (s, .error (.attrError "'zipimporter' object has no attribute 'archive'"))
      else match v.getObjValAs? String "s" with
        | .ok t => (s, .ok (.exact (u t)))
        | .error _ => (s, .ok (.obj v))
  pathSep s := match (vals.getD 1 .null) with
    | v => if (v.getObjVal? "absent").isOk then
        (s, .error { cls := "NameError", msg := "name 'path_sep' is not defined" })
      else match v.getObjValAs? String "s" with
        | .ok t => (s, .ok (.exact (u t)))
        | .error _ => (s, .ok (.obj v))
  prefixAttr _ s := match (vals.getD 2 .null) with
    | v => if (v.getObjVal? "absent").isOk then
        (s, .error (.attrError "'zipimporter' object has no attribute 'prefix'"))
      else match v.getObjValAs? String "s" with
        | .ok t => (s, .ok (.exact (u t)))
        | .error _ => (s, .ok (.obj v))
  fmtCall o spec s :=
    match o.getObjValAs? Int "int", o.getObjValAs? String "path" with
    | .ok n, _ => (s, .ok (.isStr (u (toString n))))
    | _, .ok t => (s, .ok (.isStr (u t)))
    | _, _ =>
      let tag := (o.getObjValAs? String "tag").toOption.getD
        ((o.getObjValAs? String "obj").toOption.getD "?")
      let s := s ++ [s!"fmt:{tag}:{String.ofList (spec.map Char.ofNat)}"]
      let r := (o.getObjVal? "res").toOption.getD .null
      match r.getObjValAs? String "str", r.getObjValAs? String "raise" with
      | .ok t, _ => (s, .ok (.isStr (u t)))
      | _, .ok m => (s, .error (.valueError m))
      | _, _ => (s, .ok (.notStr (Json.num 5)))
  qual o := if (o.getObjVal? "sub").isOk then "importsys_res.SS"
    else if (o.getObjVal? "obj").isOk then "importsys_res.F" else "int"

def runZRepr (j : Json) : Except String Json := do
  let vals ← (← j.getObjVal? "vals").getArr?
  let r := zreprObj (reprEnv vals) .null []
  pure (encOut r.1 (r.2.map encU))

/-! ### `rf`: `importlib.resources` over scripted objects

Objects are numbered; `objs[i]` = `{"a": {name: OUT}, "call": OUT, "bool": OUT, "items": [OUT],
"fmt": text, "eq": OUT, "enter": OUT, "exit": OUT}`; `OUT` = `{"v": VAL}` or `{"r": [cls, msg]}`;
`VAL` = `null`, a bool, `{"s": t}` or `{"o": i}`. A missing entry: `getattr` is
`AttributeError("'Obj' object has no attribute 'a'")`, `call` returns `None`, `bool` is `True`,
`fmt` is `'obj<i>'`, `==` is `False`, `__enter__` returns the object, `__exit__` returns `None`.
Iterating an object with `items` gives the object itself; `next` takes the next item (state:
positions). Each callback appends to the log exactly what the Python side logs. -/

structure RS where
  log : List String := []
  pos : List (Nat × Nat) := []

partial def encV : V Nat → String
  | .none => "N" | .bool b => if b then "T" else "F"
  | .str s => "s:" ++ toS s | .obj o => s!"o{o}"
  | .tup xs => "[" ++ ",".intercalate (xs.map encV) ++ "]"
  | .orphan ps => "orphan(" ++ ",".intercalate (ps.map encV) ++ ")"
  | .child r n => s!"child({encV r},{encV n})"
  | .specPath sp r => s!"specpath({encV sp},{encV r})"
  | .compat sp => s!"compat({encV sp})"
  | .trl sp => s!"trl({encV sp})"
  | .sla sp l => s!"sla({encV sp},{encV l})"
  | .cls n => n
  | v => v.tname

def encKw (kw : List (String × V Nat)) : String :=
  ",".intercalate (kw.map fun (k, v) => k ++ "=" ++ encV v)

def jVal (j : Json) : V Nat :=
  match j with
  | .null => .none
  | .bool b => .bool b
  | _ => match j.getObjValAs? String "s", j.getObjValAs? Nat "o" with
    | .ok t, _ => .str (u t)
    | _, .ok i => .obj i
    | _, _ => .none

def egMro : List String := ["ExceptionGroup", "BaseExceptionGroup", "Exception", "BaseException"]

/-- `ExceptionGroup('g', [C(...) for C in leaves])`. -/
def mkEG (leaves : List String) : PE Nat :=
  { mro := egMro, args := [.str (u "g"), .tup (leaves.map .cls)] }

def jExcP (a : Json) : PE Nat :=
  let cls := ((a.getArrVal? 0).toOption.bind (·.getStr?.toOption)).getD "ValueError"
  let msg := ((a.getArrVal? 1).toOption.bind (·.getStr?.toOption)).getD ""
  if cls == "EG" then mkEG (if msg == "mixed" then ["AttributeError", "ValueError"] else ["AttributeError"])
  else mkE cls msg

def logR (ev : String) : R RS Nat Unit := fun s => ({ s with log := s.log ++ [ev] }, .ok ())

/-- Run an `OUT` script entry. -/
def runOut (out : Option Json) (dflt : R RS Nat (V Nat)) : R RS Nat (V Nat) :=
  match out with
  | none => dflt
  | some j => match j.getObjVal? "r" with
    | .ok a => RE.raise (jExcP a)
    | .error _ => pure (jVal ((j.getObjVal? "v").toOption.getD .null))

def objOf (objs : Array Json) (i : Nat) : Json := objs.getD i .null
def field (objs : Array Json) (i : Nat) (k : String) : Option Json :=
  ((objOf objs i).getObjVal? k).toOption

def scriptX (objs : Array Json) : OExt RS Nat where
  getattr o a :=
    if a == "__class__" then
      match field objs o "cls" with
      | none => pure (.cls "Obj")
      | some c => do logR s!"get:o{o}:{a}"; runOut (some c) (pure .none)
    else do
    logR s!"get:o{o}:{a}"
    runOut ((field objs o "a").bind (fun t => (t.getObjVal? a).toOption))
      (RE.raise (mkE "AttributeError" s!"'Obj' object has no attribute '{a}'"))
  call o args kw := do
    logR s!"call:o{o}:{",".intercalate (args.map encV)}:{encKw kw}"
    runOut (field objs o "call") (pure .none)
  truth o := do
    logR s!"bool:o{o}"
    let v ← runOut (field objs o "bool") (pure (.bool true))
    match v with
    | .bool b => pure b
    | _ => pure true
  iter o := do
    logR s!"iter:o{o}"
    match field objs o "items" with
    | some _ => pure (.obj o)
    | none => RE.raise (mkE "TypeError" "'Obj' object is not iterable")
  next o := fun s =>
    let s := { s with log := s.log ++ [s!"next:o{o}"] }
    let items := ((field objs o "items").bind (fun j => j.getArr?.toOption)).getD #[]
    let p := (s.pos.lookup o).getD 0
    let s' := { s with pos := (o, p + 1) :: s.pos.filter (·.1 != o) }
    if h : p < items.size then
      match (runOut (some items[p]) (pure .none)) s' with
      | (s2, .ok v) => (s2, .ok (some v))
      -- `__next__` raising `StopIteration` is the end of the iteration (`D.next`'s `none`)
      | (s2, .error e) => if e.isA "StopIteration" then (s2, .ok none) else (s2, .error e)
    else (s, .ok none)
  fmt o := do
    logR s!"fmt:o{o}"
    pure (u (((field objs o "fmt").bind (·.getStr?.toOption)).getD s!"obj{o}"))
  eq o b := do
    logR s!"eq:o{o}:{encV b}"
    runOut (field objs o "eq") (pure (.bool false))
  split e c := pure (match e.args with
    | [g, .tup ls] =>
      let rest := ls.filter (fun l => match l with | .cls n => (mroOf n).contains c = false | _ => true)
      if rest.isEmpty then none else some { mro := egMro, args := [g, .tup rest] }
    | _ => none)
  cm := {
    enter := fun v => match v with
      | .obj o => do logR s!"enter:o{o}"; runOut (field objs o "enter") (pure v)
      | v => RE.raise (mkE "TypeError" s!"'{v.tname}' object does not support the context manager protocol (missed __exit__ method)")
    exit := fun v e => match v with
      | .obj o => do
        logR s!"exit:o{o}:{match e with | some e => e.cls | none => "N"}"
        runOut (field objs o "exit") (pure .none)
      | _ => pure .none }

def scriptT : Ext RS Nat where
  importModule v := match v with
    | .str t => RE.raise (mkE "ModuleNotFoundError" s!"No module named '{toS t}'")
    | _ => RE.raise (mkE "TypeError" "~import")
  textIO f args kw := do
    logR s!"textio:{encV f}:{",".intercalate (args.map encV)}:{encKw kw}"
    pure (.str (u "TEXT"))
  warn cat msg lvl := logR s!"warn:{cat}:{msg}:{lvl}"
  stack := RE.raise (mkE "RuntimeError" "~stack")
  getitem _ _ := RE.raise (mkE "RuntimeError" "~getitem")
  isStr _ := false
  isPath _ := false
  dispatch c reg := pure (match c with
    | .cls n => (reg.lookup n).getD ((reg.lookup "object").getD .dflt)
    | _ => (reg.lookup "object").getD .dflt)

def encPE (e : PE Nat) : Json :=
  Json.mkObj [("exc", toJson e.cls), ("args", toJson (e.args.map encV))]

/-- Drain a generator the model built (the Python side drains with `list()`). -/
def drain (d : D RS Nat) : Nat → V Nat → List (V Nat) → R RS Nat (List (V Nat))
  | 0, _, _ => RE.raise fuelE
  | n + 1, g, acc => do
    match ← d.next g with
    | none => pure acc
    | some x => drain d n g (acc ++ [x])

def isGen : V Nat → Bool
  | .emptyIt | .childGen _ _ | .nameGen _ => true
  | _ => false

def runRf (j : Json) : Except String Json := do
  let objs ← (← j.getObjVal? "objs").getArr?
  let X := scriptX objs
  let d := knot X scriptT 40
  let op ← (← j.getObjVal? "op").getStr?
  let anchor := jVal ((j.getObjVal? "anchor").toOption.getD .null)
  let names := ((← (← j.getObjVal? "names").getArr?).toList.map jVal)
  let enc := (j.getObjVal? "encoding").toOption.map jVal
  let errors := (j.getObjVal? "errors").toOption.map jVal
  let call : R RS Nat (V Nat) := match op with
    | "open_binary" => openBinary d scriptT 5 anchor names
    | "open_text" => openTextCall d scriptT 5 anchor names enc errors
    | "read_binary" => readBinary d scriptT 5 anchor names
    | "read_text" => readTextCall d scriptT 5 anchor names enc errors
    | "is_resource" => isResource d scriptT 5 anchor names
    | "contents" => contents d scriptT 5 anchor names
    | "get_resource_reader" => getResourceReader d anchor
    | _ => files d scriptT 5 anchor
  let thenJ := match (j.getObjVal? "then").toOption with | some .null => none | t => t
  let full : R RS Nat Json := do
    let v ← call
    let v ← match thenJ with
      | some t => match v with
        | .none | .bool _ | .str _ => pure v
        | _ => do
          let m := ((t.getArrVal? 0).toOption.bind (·.getStr?.toOption)).getD ""
          let args := (((t.getArrVal? 1).toOption.bind (·.getArr?.toOption)).getD #[]).toList.map jVal
          if m == "name" then d.getattr v "name" else callm d v m args []
      | none => pure v
    if isGen v then
      let xs ← drain d 50 v []
      pure (Json.arr #[toJson "gen", toJson (xs.map encV)])
    else pure (toJson (encV v))
  let r := full {}
  pure (Json.mkObj [("ok", Json.mkObj [("log", toJson r.1.log),
    ("res", match r.2 with | .ok v => Json.mkObj [("val", v)] | .error e => encPE e)])])

def resFns : List String := ["zrepr", "rf"]

def runRes (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "zrepr" => runZRepr j
  | "rf" => runRf j
  | o => throw s!"unknown fn {o}"

end PyLean.ImportSys.Rsrc
