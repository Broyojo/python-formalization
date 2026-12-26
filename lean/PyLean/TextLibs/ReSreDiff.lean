import PyLean.DiffCore
import PyLean.TextLibs.ReSreObj
import PyLean.TextLibs.ReSreMatchDiff

/-! `re.sre` difftest cases (`difftest/textlibs_diff.py`, `ReSre`): the `Modules/_sre/sre.c` layer
of `TextLibs/ReSre.lean` and `TextLibs/ReSreObj.lean`, with the engine model of
`TextLibs/ReEngine.lean` as the oracle and the code words `re._compiler` made for the pattern. -/

namespace PyLean.TextLibs.Re.Sre

open Lean PyLean PyLean.Diff PyLean.TextLibs.Re

def natsJ (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM Json.getNat?

/-- The engine model as the oracle. -/
def modelEng : Eng := fun _ search e st =>
  match (if search then sreSearch e st else matchAt e e.mfuel 0 true st) with
  | none => .exc .modelFuel st
  | some (b, st') => .done (if b then 1 else 0) st'

def decObj (j : Json) : Except String SObj := do
  let t ← getStr j "t"
  let d : List Nat := match j.getObjVal? "d" with
    | .ok v => (natsJ v).toOption.getD []
    | .error _ => []
  match t with
  | "str" => return .str d true "str"
  | "strsub" => return .str d false "S"
  | "bytes" => return .buf d .bytes false "bytes"
  | "bytessub" => return .buf d .bytesSub false "B"
  | "bytearray" => return .buf d .other false "bytearray"
  | "mv" | "mvw" => return .buf d .other false "memoryview"
  | "array" => return .buf d .other false "array.array"
  | "bf" => return .buf d .other false "BF"
  | "mvnc" => return .badbuf "memoryview" (.ok [97, 99])
  | "mvrel" => return .badbuf "memoryview" (.error (.valueError "operation forbidden on released memoryview object"))
  | "int" => return .other "int"
  | "none" => return .other "NoneType"
  | "list" => return .other "list"
  | "float" => return .other "float"
  | _ => throw s!"bad obj {t}"

def decIArg (j : Json) : Except String IArg := do
  if let .ok v := j.getObjVal? "i" then return .int (← v.getInt?)
  if let .ok v := j.getObjVal? "idx" then return .index (.ok (← v.getInt?))
  if let .ok v := j.getObjVal? "raise" then return .index (.error (.valueError (← v.getStr?)))
  if let .ok v := j.getObjVal? "badret" then return .indexBad "I" (← v.getStr?)
  if let .ok v := j.getObjVal? "noidx" then return .noIndex (← v.getStr?)
  throw "bad iarg"

/-- A `m[key]` key of the difftest (`ReSre.gen_key`). -/
def decKey (j : Json) : Except String GKey := do
  if let .ok v := j.getObjVal? "bool" then return .index (.int (← v.getInt?))
  if let .ok v := j.getObjVal? "name" then return .str (← natsJ v)
  if let .ok _ := j.getObjVal? "unh" then return .raises (.typeError "cannot use 'list' as a dict key (unhashable type: 'list')")
  if let .ok v := j.getObjVal? "hraise" then return .raises (.valueError (← v.getStr?))
  if let .ok _ := j.getObjVal? "oth" then return .other
  return .index (← decIArg j)

def optIArg (j : Json) (k : String) (d : IArg) : Except String IArg :=
  match j.getObjVal? k with
  | .ok v => decIArg v
  | .error _ => .ok d

/-- The pattern: the arguments the harness passed to `_sre.compile`. -/
def decPat (j : Json) : Except String PatO := do
  let pj ← field j "p"
  let pattern ← match pj.getObjVal? "src" with
    | .ok .null => pure none
    | .ok v => some <$> decObj v
    | .error _ => pure none
  let code ← natsJ (← field pj "code")
  let groups ← getNat pj "groups"
  let gi ← (← (← field pj "gi").getArr?).toList.mapM fun x => do
    let a ← x.getArrVal? 0
    let b ← x.getArrVal? 1
    return ((← natsJ a), (← b.getInt?))
  let ig ← (← (← field pj "ig").getArr?).toList.mapM fun x =>
    if x.isNull then pure none else some <$> natsJ x
  let isbytes : Int := match pattern with
    | none => -1
    | some (.str ..) => 0
    | some _ => 1
  return ⟨1, pattern, ← getInt pj "flags", code.toArray, groups,
    if gi.isEmpty then none else some (7, gi), if gi.isEmpty ∨ ig.isEmpty then none else some ig, isbytes⟩

/-- Who a value is, as the harness reports it: only for two or more characters (shorter `str` and
`bytes` objects are shared singletons). -/
def encId (v : Val) (len : Nat) : Json :=
  if len < 2 then toJson "x"
  else match v.id with
    | .subject => toJson "subject"
    | .repl => toJson "repl"
    | .ret k => toJson s!"ret:{k}"
    | _ => toJson "x"

def encVal (v : Val) : Json :=
  match v.o with
  | .str cs _ _ => Json.mkObj [("s", toJson cs), ("b", toJson false), ("id", encId v cs.length)]
  | .buf bs _ _ _ => Json.mkObj [("s", toJson bs), ("b", toJson true), ("id", encId v bs.length)]
  | .badbuf c _ | .other c => Json.mkObj [("o", toJson c)]

def encOptVal : Option Val → Json
  | some v => encVal v
  | none => Json.null

def encM (m : MObj) : Json :=
  Json.mkObj [("regs", Json.arr (m.mark.map fun x => Json.arr #[toJson x.1, toJson x.2]).toArray),
    ("pos", toJson m.pos), ("endpos", toJson m.endpos),
    ("li", (match matchLastindex m with
      | some i => toJson i
      | none => Json.null)),
    ("lg", (match matchLastgroup m with
      | some n => toJson n
      | none => Json.null))]

def encOptM : Option MObj → Json
  | some m => encM m
  | none => Json.null

def encFItem : FItem → Json
  | .one v => encVal v
  | .tuple vs => Json.mkObj [("t", Json.arr (vs.map encVal).toArray)]

/-- `re._compile_template(pattern, repl)` as `Lib/re/__init__.py:376-379` runs it on the objects the
harness makes: the `lru_cache` key hash (the pattern first: a pattern made from a `bytearray` is
unhashable), `parse_template`, `_sre.template`. `kind` is the harness kind of `repl`. -/
def ctOfJ (p : PatO) (kind : String) : SObj → Py CTOut := fun o => do
  if let some (.buf _ _ _ "bytearray") := p.pattern then throw (.typeError "unhashable type: 'bytearray'")
  let (istext, s) ← match o with
    | .str cs _ _ => pure (true, cs)
    | .buf _ _ _ "bytearray" => throw (.typeError "unhashable type: 'bytearray'")
    | .buf _ _ _ "array.array" => throw (.typeError "unhashable type: 'array.array'")
    | .buf bs _ _ _ =>
      if kind == "mvw" then throw (.valueError "cannot hash writable memoryview object") else pure (false, bs)
    | .other "list" => throw (.typeError "unhashable type: 'list'")
    | .badbuf _ (.error e) => throw e
    | .badbuf _ (.ok bs) => pure (false, bs)
    | .other c => throw (.typeError s!"decoding to str: need a bytes-like object, {c} found")
  let gi : List (List Nat × Nat) := match p.groupindex with
    | some (_, items) => items.map fun x => (x.1, x.2.toNat)
    | none => []
  let items ← parseTemplate istext s p.groups gi
  let targs := items.map fun
    | .lit l => TArg.obj (if istext then mkStr l else mkBytes l)
    | .group g => TArg.int g
  return .tpl (← templateImpl targs)

def decTArg (j : Json) : Except String TArg := do
  if let .ok v := j.getObjVal? "int" then return .int (← v.getInt?)
  return .obj (← decObj j)

def encPair (x : Int × Int) : Json := Json.arr #[toJson x.1, toJson x.2]

def run (j : Json) : Except String Json := do
  let op ← getStr j "op"
  if op == "uni" then
    let f ← getStr j "f"
    let a ← decIArg (← field j "a")
    return match f with
      | "uic" => encPy toJson (unicodeIscasedF a)
      | "uil" => encPy toJson (unicodeTolowerF a)
      | "aic" => encPy toJson (asciiIscasedF a)
      | _ => encPy toJson (asciiTolowerF a)
  if op == "cat" || op == "loc" then return ← Live.runCat j
  let p ← decPat j
  match op with
  | "match" | "prefixmatch" | "fullmatch" | "search" =>
    let mode := if op == "fullmatch" then Mode.full else if op == "search" then .search else .prefix
    let s ← decObj (← field j "s")
    return encPy encOptM
      (matchLike modelEng mode p s (← optIArg j "pos" posDefault) (← optIArg j "endpos" endposDefault))
  | "findall" =>
    let s ← decObj (← field j "s")
    return encPy (fun l => Json.arr (l.map encFItem).toArray)
      (findall modelEng p s (← optIArg j "pos" posDefault) (← optIArg j "endpos" endposDefault))
  | "finditer" =>
    let s ← decObj (← field j "s")
    let n ← getNat j "n"
    match finditer p s (← optIArg j "pos" posDefault) (← optIArg j "endpos" endposDefault) with
    | .error e => return encPy (fun (_ : Unit) => Json.null) (.error e)
    | .ok it =>
      let rec go : Nat → Nat → FIter → List Json
        | 0, _, _ => []
        | n + 1, k, it =>
          let (r, it') := finditerNext modelEng k it
          let k' := if it.done || it.sc.start.isNone then k else k + 1
          encPy encM r :: go n k' it'
      return Json.mkObj [("ok", Json.arr (go n 0 it).toArray)]
  | "scanner" =>
    let s ← decObj (← field j "s")
    let ops ← (← (← field j "ops").getArr?).toList.mapM Json.getStr?
    match scanner p s (← optIArg j "pos" posDefault) (← optIArg j "endpos" endposDefault) with
    | .error e => return encPy (fun (_ : Unit) => Json.null) (.error e)
    | .ok sc =>
      let rec goS : List String → Nat → ScanO → List Json
        | [], _, _ => []
        | o :: os, k, sc =>
          let calls := sc.start.isSome
          let (r, sc') := scanStep modelEng k (o == "s") sc
          encPy encOptM r :: goS os (if calls then k + 1 else k) sc'
      return Json.mkObj [("ok", Json.mkObj [("held", toJson sc.held), ("r", Json.arr (goS ops 0 sc).toArray)])]
  | "split" =>
    let s ← decObj (← field j "s")
    return encPy (fun l => Json.arr (l.map encOptVal).toArray)
      (split modelEng p s (← optIArg j "maxsplit" (.int 0)))
  | "sub" | "subn" =>
    let s ← decObj (← field j "s")
    let count ← optIArg j "count" (.int 0)
    let kind : String := match j.getObjVal? "repl" with
      | .ok r => (getStr r "t").toOption.getD ""
      | .error _ => ""
    let repl ← match j.getObjVal? "script" with
      | .ok sj => do
        let steps ← (← sj.getArr?).toList.mapM fun x => do
          if let .ok v := x.getObjVal? "raise" then
            return (.error (.valueError (← v.getStr?)) : Py (Option SObj))
          if x.isNull then return (.ok none : Py (Option SObj))
          if (getStr x "t").toOption == some "none" then return (.ok none : Py (Option SObj))
          return (.ok (some (← decObj x)) : Py (Option SObj))
        pure (Repl.callable fun k _ => steps.getD k (.ok none))
      | .error _ => do pure (Repl.obj (← decObj (← field j "repl")))
    return encPy (fun (x : Val × Int) => Json.arr #[encVal x.1, if op == "sub" then Json.null else toJson x.2])
      (subx modelEng (ctOfJ p kind) p repl s count)
  | "expand" =>
    let s ← decObj (← field j "s")
    let kind ← getStr (← field j "tpl") "t"
    let t ← decObj (← field j "tpl")
    return encPy (fun x => x) (do
      match ← matchLike modelEng .search p s posDefault endposDefault with
      | none => return Json.null
      | some m => return encVal (← matchExpand (ctOfJ p kind) m t))
  | "tpl" =>
    let items ← (← (← field j "items").getArr?).toList.mapM decTArg
    return encPy (fun (_ : TplO) => Json.null) (templateImpl items)
  | "repr" => return encPy toJson (patternRepr p (reprOf p.pattern))
  | "hash" =>
    let hp ← getInt j "hp"
    let hbv ← getInt j "hb"
    return encPy toJson (patternHash (fun _ => hbv) p (.ok hp))
  | "eq" =>
    let opn ← getStr j "cmp"
    let cop := match opn with
      | "lt" => CmpOp.lt | "le" => .le | "eq" => .eq | "ne" => .ne | "gt" => .gt | _ => .ge
    let oth ← match j.getObjVal? "q" with
      | .ok .null => pure Other.other
      | .ok qj => do
        let q ← decPat (Json.mkObj [("p", qj)])
        let same ← getBool j "same"
        pure (Other.pat { q with id := if same then 1 else 2 })
      | .error _ => pure Other.other
    let peq ← getBool j "peq"
    return encPy (fun (r : Option Bool) => match r with
      | some b => toJson b
      | none => toJson "NotImplemented") (patternRichcompare p oth cop (.ok peq))
  | "groupindex" =>
    return Json.mkObj [("ok", match patternGroupindex p with
      | .newEmpty => Json.mkObj [("kind", toJson "dict"), ("items", Json.arr #[]), ("live", toJson false)]
      | .proxy _ items => Json.mkObj [("kind", toJson "mappingproxy"),
          ("items", Json.arr (items.map fun x => Json.arr #[toJson x.1, toJson x.2]).toArray),
          ("live", toJson true)])]
  | "compile" =>
    let cj ← field j "c"
    let pattern ← match cj.getObjVal? "pattern" with
      | .ok .null => pure none
      | .ok v => some <$> decObj v
      | .error _ => pure none
    let flags ← decIArg (← field cj "flags")
    let code : Typed (List CodeItem) ← match cj.getObjVal? "code" with
      | .ok (.arr a) => do pure (.ok (← a.toList.mapM fun x =>
          match x.getInt? with
          | .ok v => pure (CodeItem.int v)
          | .error _ => do pure (CodeItem.other (← x.getStr?))))
      | .ok v => do pure (.error (← v.getStr?))
      | .error _ => throw "code"
    let groups ← decIArg (← field cj "groups")
    let gi : Typed (Nat × List (List Nat × Int)) ← match cj.getObjVal? "gi" with
      | .ok (.arr a) => do pure (.ok (3, ← a.toList.mapM fun x => do
          return ((← natsJ (← x.getArrVal? 0)), (← (← x.getArrVal? 1).getInt?))))
      | .ok v => do pure (.error (← v.getStr?))
      | .error _ => throw "gi"
    let ig : Typed (List IGItem) ← match cj.getObjVal? "ig" with
      | .ok (.arr a) => do pure (.ok (← a.toList.mapM fun x =>
          if x.isNull then pure none else some <$> natsJ x))
      | .ok v => do pure (.error (← v.getStr?))
      | .error _ => throw "ig"
    return encPy (fun (q : PatO) => Json.mkObj [("isbytes", toJson q.isbytes), ("flags", toJson q.flags),
        ("groups", toJson q.groups), ("gi", toJson (patternGroupindex q != .newEmpty))])
      (sreCompile 1 pattern flags code groups gi ig)
  | "getitem" =>
    let s ← decObj (← field j "s")
    let k ← decKey (← field j "key")
    return encPy (fun x => x) (do
      match ← matchLike modelEng .search p s posDefault endposDefault with
      | none => return toJson "nomatch"
      | some m => return encOptVal (← matchGetitem m k))
  | "live" =>
    let s ← decObj (← field j "s")
    match matchLike modelEng .search p s posDefault endposDefault with
    | .error e => throw s!"live: {e.message}"
    | .ok none => return Json.mkObj [("ok", toJson "nomatch")]
    | .ok (some m) => Live.runLive decIArg m j
  | "reprf" =>
    let pattern ← match j.getObjVal? "obj" with
      | .ok .null => pure none
      | .ok v => some <$> decObj v
      | .error _ => pure none
    let fl ← getInt j "flags"
    return encPy toJson (do
      let q ← sreCompile 1 pattern (.int fl) (.ok [.int 1]) (.int 0) (.ok (3, [])) (.ok [])
      patternRepr q (reprOf q.pattern))
  | "mget" =>
    let s ← decObj (← field j "s")
    return encPy (fun x => x) (do
      match ← matchLike modelEng .search p s posDefault endposDefault with
      | none => return Json.null
      | some m =>
        let ((r1, c1), m1) := matchRegsGet m
        let ((r2, c2), _) := matchRegsGet m1
        let rep ← matchRepr m
        return Json.mkObj [("m", encM m), ("regs", Json.arr (r1.map encPair).toArray),
          ("same", toJson (!c1 && c2 && r1 == r2)), ("repr", toJson rep)])
  | _ => throw s!"unknown sre op {op}"

end PyLean.TextLibs.Re.Sre
