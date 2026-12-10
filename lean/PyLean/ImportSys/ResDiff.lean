import PyLean.DiffCore
import PyLean.ImportSys.ZipDiff
import PyLean.ImportSys.ZipReprObj
import PyLean.ImportSys.ResKnot
import PyLean.ImportSys.ResReaders
import PyLean.ImportSys.ResMplex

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
  /-- The state of the map `MultiplexedPath.iterdir()` returned (`mp_iterdir`), at the lens `mpL`. -/
  mp : MapSt Nat := { gb := { rest := [] }, gen := .done }
  /-- The `mds` cases of `importsys_meta.py` (`MetaDiffS.lean`): a `bucket`'s cache, its
  `_get_values` generators, its `__iter__` generator (state, keys iterator) and the
  `_prefer_valid` chain's position. -/
  bk : List (V Nat × List (V Nat)) := []
  gens : List GenSt := []
  bitGen : GenSt := .ready
  bitKeys : Option (Nat × Nat × Nat) := none
  pvc : Nat := 0
  /-- The `fast` cases: `FastPath.__new__`'s cache, each instance's (root, stored joinpath,
  lookup cache), the `Lookup`s made (infos, eggs). -/
  fpN : List (V Nat × V Nat) := []
  spl : List (V Nat) := []
  spa : List (V Nat) := []
  fps : List (V Nat × Option (V Nat) × Option (List (V Nat × V Nat))) := []
  lks : List (List (UStr × List (V Nat)) × List (UStr × List (V Nat))) := []
  /-- The `md2_*` cases (`MetaDiffS2.lean`): the new message's instance dictionary, the iterator
  over a `_headers` tuple, `FoldedCase.lower`'s per-instance cache entries. -/
  md2 : List (String × V Nat) := []
  hit2 : List (V Nat) := []
  lc2 : Option (List (V Nat × V Nat)) := none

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
  | .int i => s!"i:{i}"
  | .fileReader p => s!"filereader({encV p})"
  | .zipReader p a => s!"zipreader({encV p},{encV a})"
  | .resHandle par nm => s!"rh({encV par},{encV nm})"
  | .resCont r => s!"rc({encV r})"
  | .clsAttr _ a => "clsattr:" ++ a
  | .mplex ps => "mplex(" ++ ",".intercalate (ps.map encV) ++ ")"
  | .nsReader p => s!"nsreader({encV p})"
  | v => v.tname

def encKw (kw : List (String × V Nat)) : String :=
  ",".intercalate (kw.map fun (k, v) => k ++ "=" ++ encV v)

instance : Inhabited (V Nat) := ⟨.none⟩

partial def jVal (j : Json) : V Nat :=
  match j with
  | .null => .none
  | .bool b => .bool b
  | _ => match j.getObjValAs? String "s", j.getObjValAs? Nat "o" with
    | .ok t, _ => .str (u t)
    | _, .ok i => .obj i
    | _, _ => match j.getObjValAs? (Array Json) "t", j.getObjValAs? String "c", j.getObjValAs? Int "i" with
      | .ok xs, _, _ => .tup (xs.toList.map jVal)
      | _, .ok c, _ => .cls c
      | _, _, .ok i => .int i
      | _, _, _ => .none

def egMro : List String := ["ExceptionGroup", "BaseExceptionGroup", "Exception", "BaseException"]

/-- `ExceptionGroup('g', [C(...) for C in leaves])`. -/
def mkEG (leaves : List String) : PE Nat :=
  { mro := egMro, args := [.str (u "g"), .tup (leaves.map .cls)] }

def jExcP (a : Json) : PE Nat :=
  let cls := ((a.getArrVal? 0).toOption.bind (·.getStr?.toOption)).getD "ValueError"
  let msg := ((a.getArrVal? 1).toOption.bind (·.getStr?.toOption)).getD ""
  if cls == "EG" then mkEG (if msg == "mixed" then ["AttributeError", "ValueError"]
    else if msg == "fnf" then ["FileNotFoundError"] else ["AttributeError"])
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

/-- The kind of a scripted object: `plain` (an instance of a class without `__iter__`), `list`
or `dict` (exact containers of the items, iterated without callbacks), or a scripted `Obj`. -/
def kindOf (objs : Array Json) (o : Nat) : String :=
  match field objs o "kind" with
  | some (.str k) => k
  | _ => ""

def scriptX (objs : Array Json) : OExt RS Nat where
  getattr o a :=
    if a == "__class__" then
      if (field objs o "ispath").isSome then pure (.cls "Path") else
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
  iter o :=
    let k := kindOf objs o
    if k == "plain" then RE.raise (mkE "TypeError" "'Plain' object is not iterable")
    else if k == "list" || k == "dict" then pure (.obj o)
    else do
    logR s!"iter:o{o}"
    match field objs o "items" with
    | some _ => pure (.obj o)
    | none => RE.raise (mkE "TypeError" "'Obj' object is not iterable")
  next o := fun s =>
    let k := kindOf objs o
    let s := if k == "list" || k == "dict" then s else { s with log := s.log ++ [s!"next:o{o}"] }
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
    match field objs o "fmt" with
    | some (.str t) => pure (u t)
    | some j => do
      let v ← runOut (some j) (pure .none)
      match v with
      | .str t => pure t
      | _ => pure (u "~")
    | none => pure (u s!"obj{o}")
  eq o b := do
    logR s!"eq:o{o}:{encV b}"
    runOut (field objs o "eq") (pure (.bool false))
  split e cs := pure (match e.args with
    | [g, .tup ls] =>
      let rest := ls.filter (fun l => match l with | .cls n => !(cs.any (mroOf n).contains) | _ => true)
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

/-- `type(v).__name__` for the scripted values (`Obj` for the scripted class). -/
def pyTN : V Nat → String
  | .obj _ => "Obj"
  | v => v.tname

def envOut (env : Json) (k : String) : Option Json := (env.getObjVal? k).toOption

/-- The external functions: `importlib.import_module` refuses; `TextIOWrapper`, `warnings.warn`,
`pathlib.Path`, `zipfile.Path`, `tempfile.mkstemp`, `os.write`, `os.close` and
`tempfile.TemporaryDirectory` are the logging fakes of `difftest/importsys_res.py`, the last six
running the case's `env` entries `P`, `Z`, `MK`, `W`, `CL`, `TD`; `_os_remove` is object `rm`. -/
def scriptT (objs : Array Json) (env : Json) (rm : Nat) : Ext RS Nat where
  iterKind o :=
    let n := ((field objs o "items").bind (fun j => j.getArr?.toOption)).getD #[]
    match kindOf objs o with
    | "plain" => .noIter "Plain"
    | "list" | "dict" => .exact n.size
    | _ => .other
  importModule v := match v with
    | .str t => RE.raise (mkE "ModuleNotFoundError" s!"No module named '{toS t}'")
    | _ => RE.raise (mkE "TypeError" "~import")
  textIO f args kw := do
    logR s!"textio:{encV f}:{",".intercalate (args.map encV)}:{encKw kw}"
    pure (.str (u "TEXT"))
  warn cat msg lvl := logR s!"warn:{cat}:{msg}:{lvl}"
  stack := RE.raise (mkE "RuntimeError" "~stack")
  getitem ps _ := match ps with
    | .str t => match t.getLast? with
      | some c => pure (.str [c])
      | none => RE.raise (mkE "IndexError" "string index out of range")
    | .tup xs => match xs.getLast? with
      | some x => pure x
      | none => RE.raise (mkE "IndexError" "tuple index out of range")
    | v => RE.raise (mkE "TypeError" s!"'{pyTN v}' object is not subscriptable")
  isStr _ := false
  isPath _ := false
  dispatch c reg := pure (match c with
    | .cls n => (reg.lookup n).getD ((reg.lookup "object").getD .dflt)
    | _ => (reg.lookup "object").getD .dflt)
  pathOf v := do logR s!"pathof:{encV v}"; runOut (envOut env "P") (pure v)
  zipPath a b := do logR s!"zippath:{encV a}:{encV b}"; runOut (envOut env "Z") (pure .none)
  strOf v := match v with
    | .str t => pure t
    | .none => pure (u "None")
    | .bool b => pure (u (if b then "True" else "False"))
    | .obj o => do
      logR s!"str:o{o}"
      let r ← runOut (field objs o "str") (pure (.str (u s!"obj{o}")))
      match r with
      | .str t => pure t
      | x => RE.raise (mkE "TypeError" s!"__str__ returned non-string (type {pyTN x})")
    | _ => RE.raise (mkE "RuntimeError" "~str")
  binop op a b := match a, b with
    | .str x, .str y => pure (.str (x ++ y))
    | .obj o, _ => do
      logR s!"binop:{op}:o{o}:{encV b}"
      runOut (field objs o "add") (pure .none)
    | .str _, _ => RE.raise (mkE "TypeError" s!"can only concatenate str (not \"{pyTN b}\") to str")
    | _, _ => RE.raise (mkE "TypeError" s!"unsupported operand type(s) for {op}: '{pyTN a}' and '{pyTN b}'")
  contains _ v := RE.raise (mkE "TypeError" s!"argument of type '{pyTN v}' is not a container or iterable")
  clsSubStr _ c := match c with
    | .cls "strsub" => true
    | _ => false
  mkstemp suf := do
    logR s!"mkstemp:{encV suf}"
    let v ← runOut (envOut env "MK") (pure (.tup [.str (u "fd"), .str (u "raw")]))
    match v with
    | .tup [a, b] => pure (a, b)
    | _ => RE.raise (mkE "RuntimeError" "~mkstemp")
  osWrite fd data := do
    logR s!"write:{encV fd}:{encV data}"
    let _ ← runOut (envOut env "W") (pure .none)
    pure ()
  osClose fd := do
    logR s!"close:{encV fd}"
    let _ ← runOut (envOut env "CL") (pure .none)
    pure ()
  osRemove := .obj rm
  tempDir := do logR "tempdir"; runOut (envOut env "TD") (pure .none)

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

/-- Keyword arguments as a JSON list of `[name, VAL]` pairs (their order kept). -/
def jKw (j : Json) : List (String × V Nat) :=
  ((j.getArr?.toOption.getD #[]).toList.filterMap fun p =>
    match (p.getArrVal? 0).toOption.bind (·.getStr?.toOption) with
    | some k => some (k, jVal ((p.getArrVal? 1).toOption.getD .null))
    | none => none)

def runRf (j : Json) : Except String Json := do
  let objs ← (← j.getObjVal? "objs").getArr?
  let X := scriptX objs
  let scriptT := scriptT objs (Json.mkObj []) 0
  let d := knot X scriptT 40
  let op ← (← j.getObjVal? "op").getStr?
  let anchor := jVal ((j.getObjVal? "anchor").toOption.getD .null)
  let names := ((← (← j.getObjVal? "names").getArr?).toList.map jVal)
  let enc := (j.getObjVal? "encoding").toOption.map jVal
  let errors := (j.getObjVal? "errors").toOption.map jVal
  let ckw := jKw ((j.getObjVal? "kw").toOption.getD (Json.arr #[]))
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
          let tkw := jKw ((t.getArrVal? 2).toOption.getD (Json.arr #[]))
          if m == "name" then d.getattr v "name" else callm d v m args tkw
      | none => pure v
    if isGen v then
      let xs ← drain d 50 v []
      pure (Json.arr #[toJson "gen", toJson (xs.map encV)])
    else pure (toJson (encV v))
  let full : R RS Nat Json := match op with
    | "adapter_get" => do
      let which := (j.getObjValAs? String "which").toOption.getD ""
      let a := (j.getObjValAs? String "attr").toOption.getD ""
      let x ← if which == "sla" then wrapSpec d (.obj 0) else pure (.compat (.obj 1))
      let v ← d.getattr x a
      pure (toJson (if a == "__class__" then (match v with | .cls n => n | v => encV v) else encV v))
    | "trl_grr" => do
      let v ← d.call (.bound (.trl (.obj 1)) "get_resource_reader") names ckw
      pure (toJson (encV v))
    | _ => full
  let r := full {}
  pure (Json.mkObj [("ok", Json.mkObj [("log", toJson r.1.log),
    ("res", match r.2 with | .ok v => Json.mkObj [("val", v)] | .error e => encPE e)])])

/-! ### `rd`: the `readers.py`, `simple.py` and `_common.py` bodies called directly

`objs` as in `rf` (plus `"str"`: `__str__`, `"add"`: `__add__`/`__iadd__`, `"fmt"` may raise,
`"ispath"`: a real `pathlib.Path`); `env` scripts the fakes; `args` are the arguments; `body` is
the with-block (`body:<p>` logged, then the `OUT`). -/

/-- The `ResourceHandle` subclasses of the `rh_open` cases (`RH`, `RHn`, `RHnp` for `k % 3` =
0, 1, 2): `parent` and `name` in the instance `__dict__`, `name` a logging property (`get:name`,
then the case's `NAME` entry, else the stored name), or both properties (`get:parent`, `PAR`). -/
def rhD (d : D RS Nat) (env : Json) (k : Nat) : D RS Nat :=
  { d with getattr := fun v a => match v with
    | .resHandle p n =>
      if a == "parent" then
        if k % 3 == 2 then do logR "get:parent"; runOut (envOut env "PAR") (pure p) else pure p
      else if a == "name" then
        if k % 3 == 0 then pure n else do logR "get:name"; runOut (envOut env "NAME") (pure n)
      else d.getattr v a
    | _ => d.getattr v a }

/-- The externals of `ResMplex.lean` over the scripted objects: `__hash__` of an object with a
`"hash"` entry is logged (`hash:o<i>`) and scripted (`-1` read as `-2`), else its identity hash
(`1000000 + i`, as the Python side's default); the
`is` test is the object number; a `str` hashes as the Python process did (the case's `shash`); `list.sort` on keys that are not all `str` meets an object
without `__lt__` or `None` and raises (`TypeError`, its message normalised to `~sort` on both
sides); `raise C` of an exception class raises `C()`, of anything else `TypeError`. -/
def scriptM (objs : Array Json) (shash : List (UStr × Int)) : MX RS Nat where
  hash v := match v with
    | .obj o => match field objs o "hash" with
      | some h => do
        logR s!"hash:o{o}"
        let r ← runOut (some h) (pure .none)
        match r with
        | .int i => pure (if i = -1 then -2 else i)
        | _ => RE.raise (mkE "TypeError" "__hash__ method should return an integer")
      | none => pure (1000000 + o)
    | .str t => pure ((shash.lookup t).getD 0)
    | .none => pure 7777777
    | .bool b => pure (if b then 1 else 0)
    | .int i => pure (if i = -1 then -2 else i)
    | _ => pure 9999999
  isId a b := match a, b with
    | .obj x, .obj y => x == y
    | .none, .none => true
    | .bool x, .bool y => x == y
    | _, _ => false
  sortRest _ := RE.raise (mkE "TypeError" "~sort")
  raiseObj v := match v with
    | .cls c => pure (mkE0 c)
    | _ => pure (mkE "TypeError" "exceptions must derive from BaseException")
  resolveOther _ := RE.raise (mkE "RuntimeError" "~resolve")

/-- `repr()` of the scripted values: an object with a `"repr"` entry logs `repr:o<i>` and runs it. -/
def reprD (objs : Array Json) (d : D RS Nat) : D RS Nat :=
  { d with repr := fun v => match v with
    | .obj o => match field objs o "repr" with
      | some j => do
        logR s!"repr:o{o}"
        let r ← runOut (some j) (pure .none)
        match r with
        | .str t => pure t
        | _ => RE.raise (mkE "TypeError" "__repr__ returned non-string")
      | none => pure (u "~")
    | .none => pure (u "None")
    | .bool b => pure (u (if b then "True" else "False"))
    | .str t => pure (u "'" ++ t ++ u "'")
    | _ => pure (u "~") }

/-- `MultiplexedPath` subclass `MPx` of the `mp_join` cases: `iterdir()` is `OBJS[k].iterdir()`. -/
def mpxD (d : D RS Nat) (k : Nat) : D RS Nat :=
  { d with
    getattr := fun v a => match v with
      | .mplex _ => if a == "iterdir" then pure (.bound v a) else d.getattr v a
      | _ => d.getattr v a
    call := fun f args kw => match f with
      | .bound (.mplex _) "iterdir" => callm d (.obj k) "iterdir" []
      | _ => d.call f args kw }

/-- `PurePosixPath(t).parts` for the relative descendants the cases use (`a`, `a/b`). -/
def simpleParts : PartsFn RS Nat := fun v => match v with
  | .str t => pure (((t.splitOn 47).filter (fun p => p ≠ [] ∧ p ≠ [46])).map .str)
  | _ => RE.raise (mkE "TypeError" "~parts")

def drainOd (d : D RS Nat) (M : MX RS Nat) : Nat → OIt Nat → List (V Nat) → R RS Nat (List (V Nat))
  | 0, _, _ => RE.raise fuelE
  | n + 1, it, acc => do
    match ← pyNext (odIterNext d M it) with
    | none => pure acc
    | some (k, it1) => drainOd d M n it1 (acc ++ [k])

/-- The place `RS` holds the `mp_iterdir` map's state. -/
def mpL : Lens RS (MapSt Nat) := ⟨(·.mp), fun s m => { s with mp := m }⟩

/-- `list(m.iterdir())`: `mpIterNextL` until the end (a `StopIteration` out of `map_next` is the
end too, `list_extend`). -/
def drainMp (d : D RS Nat) (X : Ext RS Nat) (M : MX RS Nat) :
    Nat → List (V Nat) → R RS Nat (List (V Nat))
  | 0, _ => RE.raise fuelE
  | n + 1, acc => do
    match ← pyNext (mpIterNextL d X M mpL 60) with
    | none => pure acc
    | some v => drainMp d X M n (acc ++ [v])

def runRd (j : Json) : Except String Json := do
  let objs ← (← j.getObjVal? "objs").getArr?
  let env := (j.getObjVal? "env").toOption.getD (Json.mkObj [])
  let rm := (j.getObjValAs? Nat "rm").toOption.getD 0
  let X := scriptX objs
  let T := scriptT objs env rm
  let d := knot X T 40
  let C := X.cm
  let shash : List (UStr × Int) := (((j.getObjVal? "shash").toOption.bind (·.getArr?.toOption)).getD #[]).toList.filterMap fun p =>
    match (p.getArrVal? 0).toOption.bind (·.getStr?.toOption), (p.getArrVal? 1).toOption.bind (·.getInt?.toOption) with
    | some t, some h => some (u t, h)
    | _, _ => none
  let M := scriptM objs shash
  let dR := reprD objs d
  let op ← (← j.getObjVal? "op").getStr?
  let a : List (V Nat) :=
    (((j.getObjVal? "args").toOption.bind (·.getArr?.toOption)).getD #[]).toList.map jVal
  let kw : List (String × V Nat) := jKw ((j.getObjVal? "kw").toOption.getD (Json.arr #[]))
  let k := (j.getObjValAs? Nat "k").toOption.getD 0
  let bodyJ := (j.getObjVal? "body").toOption
  let body : V Nat → R RS Nat (V Nat) := fun p => do
    logR s!"body:{encV p}"
    runOut bodyJ (pure .none)
  let a0 := a.getD 0 .none
  let a1 := a.getD 1 .none
  let call : R RS Nat (V Nat) := match op with
    | "fr_init" => fileReaderInit d T a0
    | "fr_rp" | "ns_rp" => pathResourcePath d T a0 a1
    | "zr_init" => zipReaderInit d T a0 a1
    | "zr_files" => zipFiles T a0 a1
    | "zr_open" => zipOpenResource d (.obj k) a0
    | "zr_isres" => zipIsResource d (.obj k) a0
    | "mp_repr" => do let r ← mplexRepr d a; pure (.str r)
    | "mp_nf" => mplexNotFile d a
    | "mp_name" => mplexName d a
    | "ns_resolve" => match a0 with
      | .str t => nsResolve d T t
      | _ => RE.raise (mkE "RuntimeError" "~ns")
    | "ensure" => ensureTraversable d T a0
    | "simple_name" => simpleName d T a0
    | "rc_list" => do
      let c ← rcIterdir d (.resCont a0) a0
      match c with
      | .rcChain _ it it2 => do
        let xs ← rcDrain d it it2
        pure (.tup xs)
      | v => pure v
    | "tr_files" => travReaderFiles
    | "rh_open" => rhOpenCall (rhD d env k) T (.resHandle a0 a1) (a.drop 2) kw
    | "rm_dups" => do
      let it ← removeDuplicates dR M 60 a0
      let xs ← drainOd dR M 60 it []
      pure (.tup xs)
    | "mp_init" => mplexInit dR T M 60 a
    | "mp_iterdir" => do
      mpIterdirL dR M mpL 60 a
      let xs ← drainMp dR T M 60 []
      pure (.tup xs)
    | "mp_join" => mplexJoinpath (mpxD dR k) simpleParts 60 (.mplex a) a
        ((((j.getObjVal? "desc").toOption.bind (·.getArr?.toOption)).getD #[]).toList.map jVal)
    | "ns_init" => nsReaderInit dR T M 60 a0
    | "only" => onlyCall dR M a kw
    | "rh_init" =>
      let setter : SetSlot RS Nat := .desc (fun v => do
        logR s!"set:name:{encV v}"
        let _ ← runOut (envOut env "SET") (pure .none)
        pure ())
      match k % 3 with
      | 0 => rhInit "RHd" .dict .dict a kw
      | 1 => rhInit "RHp" .dict (.roProp (some "name")) a kw
      | _ => rhInit "RHs" .dict setter a kw
    | "io_wrapper" => ioWrapperCall d T a kw
    | "sp_new" => specPathNew a kw
    | "cp_new" => childPathNew a kw
    | "tempfile" => tempfileCall d T a kw body
    | "temp_file" => tempFileRun d T a0 body
    | "is_present_dir" => isPresentDir d a0
    | "temp_path" => tempPathRun d T C a0 body
    | "temp_dir" => tempDirRun d T C 60 a0 body
    | "as_file" => asFileRun d T C 60 a0 body
    | "fpath" => pathRun d T C 60 a0 (a.drop 1) body
    | _ => RE.raise (mkE "RuntimeError" "~op")
  let r := call {}
  pure (Json.mkObj [("ok", Json.mkObj [("log", toJson r.1.log),
    ("res", match r.2 with
      | .ok v => Json.mkObj [("val", toJson (encV v))]
      | .error e => encPE e)])])

def resFns : List String := ["zrepr", "rf", "rd"]

def runRes (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "zrepr" => runZRepr j
  | "rf" => runRf j
  | "rd" => runRd j
  | o => throw s!"unknown fn {o}"

end PyLean.ImportSys.Rsrc
