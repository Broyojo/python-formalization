import PyLean.DiffCore
import PyLean.StrSearch.Diff
import PyLean.UnicodeObj.CodecsPyStream

/-! Difftest handler for `codecspy_stream` cases: the stream wrappers, `open` and `EncodedFile`
over the scripted `StP` objects of `difftest/unicodeobj_diff.py`. Every `StP` operation logs and
answers with the next entry of the case's script. -/

namespace PyLean.UnicodeObj.CodecsPyStreamDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj PyLean.UnicodeObj.Codecs
  PyLean.UnicodeObj.CodecsPy

structure SW where
  script : List Json
  log : Array Json := #[]
  warn : Bool := false

abbrev S := St SW

partial def decV (j : Json) : Except String Val := do
  match ← getStr j "t" with
  | "none" => return .none
  | "true" => return vTrue
  | "false" => return vFalse
  | "int" => return .int (← getInt j "v")
  | "str" => return .str (← getSeq j "v")
  | "bytes" => return .bytes (← getSeq j "v")
  | "ba" => return .bytearray (← getSeq j "v")
  | "tuple" => return .tuple 0 (← (← (← field j "v").getArr?).toList.mapM decV) true
  | "p" => return .obj (← getNat j "id") "StP"
  | t => throw s!"bad val {t}"

partial def encV : Val → Json
  | .none => Json.mkObj [("t", "none")]
  | .int n => Json.mkObj [("t", "int"), ("v", toJson n)]
  | .str s => Json.mkObj [("t", "str"), ("v", toJson s)]
  | .bytes b => Json.mkObj [("t", "bytes"), ("v", toJson b)]
  | .bytearray b => Json.mkObj [("t", "ba"), ("v", toJson b)]
  | .tuple _ items _ => Json.mkObj [("t", "tuple"), ("v", Json.arr (items.map encV).toArray)]
  | .obj 1 "bool" => Json.mkObj [("t", "true")]
  | .obj 0 "bool" => Json.mkObj [("t", "false")]
  | .obj id "StP" => Json.mkObj [("t", "p"), ("id", toJson id)]
  | .obj _ tp => Json.mkObj [("t", "other"), ("tp", toJson tp)]

def encRes {α : Type} (f : α → Json) : Py α → Json
  | .ok v => Json.mkObj [("ok", f v)]
  | .error e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]

def isP : Val → Option Nat
  | .obj id "StP" => some id
  | _ => none

def logE (j : Json) : S → S := fun s => (s.1, { s.2 with log := s.2.log.push j })

def stopExc : PyExc := .named "StopIteration" ""

/-- The next scripted answer. -/
def resp : PyS S Val := fun s =>
  match s.2.script with
  | [] => (s, .ok .none)
  | r :: rest =>
    let s : S := (s.1, { s.2 with script := rest })
    match r.getObjValAs? String "raise" with
    | .ok m => (s, .error (.valueError m))
    | .error _ =>
      match r.getObjVal? "stop" with
      | .ok _ => (s, .error stopExc)
      | .error _ =>
        match (do decV (← r.getObjVal? "ret")) with
        | .ok v => (s, .ok v)
        | .error e => (s, .error (.named "HarnessError" e))

def args (l : List Val) : Json := Json.arr (l.map encV).toArray

def notCallable (v : Val) : PyExc := .typeError s!"'{v.tpName}' object is not callable"

def hooks : Hooks S where
  add a b := match a, b with
    | .tuple _ x true, .tuple _ y true => PyS.pure' (.tuple 0 (x ++ y) true)
    | .tuple _ _ true, _ => PyS.raise' (.typeError s!"can only concatenate tuple (not \"{b.tpName}\") to tuple")
    | _, _ => PyS.raise' (.typeError s!"unsupported operand type(s) for +: '{a.tpName}' and '{b.tpName}'")
  index _ := PyS.raise' (.named "HarnessError" "index")
  truth v := fun s =>
    match v with
    | .obj 1 "bool" => (s, .ok true)
    | .obj 0 "bool" => (s, .ok false)
    | .obj id "StP" =>
      match resp (logE (Json.arr #["bool", toJson id]) s) with
      | (s, .ok (.obj 1 "bool")) => (s, .ok true)
      | (s, .ok (.obj 0 "bool")) => (s, .ok false)
      | (s, .ok r) => (s, .error (.typeError s!"StP.__bool__() must return a bool, not {r.tpName}"))
      | (s, .error e) => (s, .error e)
    | _ => (s, .error (.named "HarnessError" "truth"))
  str _ := PyS.raise' (.named "HarnessError" "str")
  slice _ _ := PyS.raise' (.named "HarnessError" "slice")
  item0 _ := PyS.raise' (.named "HarnessError" "item0")
  iter v := PyS.raise' (.typeError s!"'{v.tpName}' object is not iterable")
  ownIter _ := false
  noIter _ := true
  next v := fun s =>
    match isP v with
    | some id =>
      match resp (logE (Json.arr #["next", toJson id]) s) with
      | (s, .error (.named "StopIteration" _)) => (s, .ok none)
      | (s, .ok r) => (s, .ok (some r))
      | (s, .error e) => (s, .error e)
    | none => (s, .error (.typeError s!"'{v.tpName}' object is not an iterator"))
  method v name as := fun s =>
    match isP v with
    | some id => resp (logE (Json.arr #["call", toJson id, toJson name, args as]) s)
    | none => (s, .error (attrMissing v.tpName name))
  call f as _ := fun s =>
    match isP f with
    | some id => resp (logE (Json.arr #["call", toJson id, "__call__", args as]) s)
    | none => (s, .error (notCallable f))

def stMethods : List String :=
  ["read", "write", "seek", "close", "reset", "readline", "readlines", "writelines", "splitlines"]

def sx : SX S where
  getattr v n := fun s =>
    let name := String.ofList (n.map Char.ofNat)
    match isP v with
    | some id =>
      if stMethods.contains name then (s, .ok (.obj 0 "function"))
      else resp (logE (Json.arr #["getattr", toJson id, toJson name]) s)
    | none =>
      match v, name with
      | .str _, "encode" | .bytes _, "decode" | .bytearray _, "decode" =>
        (s, .ok (.obj 0 "builtin_function_or_method"))
      | _, _ => (s, .error (attrMissing v.tpName name))
  setattr v n x := fun s =>
    match isP v with
    | some id =>
      match resp (logE (Json.arr #["setattr", toJson id, toJson n, encV x]) s) with
      | (s, .ok _) => (s, .ok ())
      | (s, .error e) => (s, .error e)
    | none => (s, .error (noDictErr v.tpName n))
  eqZero v := fun s =>
    match v with
    | .obj 1 "bool" => (s, .ok false)
    | .obj 0 "bool" => (s, .ok true)
    | .obj id "StP" =>
      match resp (logE (Json.arr #["eq0", toJson id]) s) with
      | (s, .ok r) => truthV hooks r s
      | (s, .error e) => (s, .error e)
    | _ => (s, .error (.named "HarnessError" "eq0"))
  methodKw v name as kw := fun s =>
    match isP v with
    | some id => resp (logE (Json.arr #["callkw", toJson id, toJson name, args as,
        Json.arr (kw.map fun (k, x) => Json.arr #[toJson k, encV x]).toArray]) s)
    | none => (s, .error (attrMissing v.tpName name))
  buffer _ := PyS.pure' none
  containsB v := fun s =>
    match isP v with
    | some id =>
      match resp (logE (Json.arr #["contains", toJson id]) s) with
      | (s, .ok r) => truthV hooks r s
      | (s, .error e) => (s, .error e)
    | none => (s, .error (.named "HarnessError" "contains"))
  warnOpen := fun s =>
    if s.2.warn then (s, .error (.named "DeprecationWarning" "codecs.open() is deprecated. Use open() instead."))
    else (s, .ok ())
  lookup e := fun s => resp (logE (Json.arr #["lookup", encV e]) s)

def pv (k : Nat) : Val := .obj k "StP"
def bm : Val := .obj 0 "method"
def pfn (k : Nat) : CAttr SW := .fn bm (fun as => hooks.call (pv k) as [])
def notImpl : CAttr SW := .fn bm (fun _ => PyS.raise' (.named "NotImplementedError" ""))

/-- The case's class `K`; `fuel` bounds the base methods' references to the class itself. -/
def mkC (kind : String) (ca : String → Bool) : Nat → SCls SW
  | 0 => ⟨"K", fun _ => none⟩
  | n + 1 =>
    let C' := mkC kind ca n
    ⟨"K", fun a => match kind, a with
      | "sw", "encode" => some (if ca "encode" then pfn 12 else notImpl)
      | "sw", "decode" => some notImpl
      | "sw", "write" => some (if ca "write" then pfn 15 else .fn bm (fun as => match as with
          | [o] => swWrite C' hooks sx o
          | _ => PyS.raise' (.named "HarnessError" "write")))
      | "sw", "reset" => some (if ca "reset" then pfn 14 else .fn bm (fun _ => PyS.pure' .none))
      | "sr", "encode" | "sr", "decode" => some notImpl
      | "sr", "charbuffertype" => some (if ca "charbuffertype" then .val (pv 18) else .strType)
      | "sr", "reset" => some (if ca "reset" then pfn 14 else .fn bm (fun _ => srReset C' sx))
      | "sr", "readline" => some (pfn 16)
      | "sr", "read" => some (pfn 17)
      | "srw", "encoding" => some (.val (.str (lit "unknown")))
      | "rec", "encode" => if ca "encode" then some (pfn 12) else none
      | "rec", "data_encoding" | "rec", "file_encoding" => some (.val (.str (lit "unknown")))
      | _, _ => none⟩

def encLines : Lines → Json
  | .list items => Json.mkObj [("t", "list"), ("v", Json.arr (items.map encV).toArray)]
  | .other v => encV v

def strName (n : Str) : String := String.ofList (n.map Char.ofNat)

def runStream (j : Json) : Except String Json := do
  let script := (← (← field j "script").getArr?).toList
  let kind ← getStr j "kind"
  let as ← match j.getObjVal? "args" with
    | .ok a => do (← a.getArr?).toList.mapM decV
    | .error _ => pure []
  let a := fun i => as.getD i .none
  let warn := (j.getObjValAs? Bool "warn").toOption == some true
  let w : SW := { script, warn }
  if kind == "open" || kind == "encfile" then
    let (s, r) := if kind == "open" then cOpen hooks sx (pv 9) (pv 7) (a 0) (a 1) (a 2) (a 3) (a 4) (([] : Dict), w)
      else encodedFile hooks sx (pv 8) (a 0) (a 1) (a 2) (a 3) (([] : Dict), w)
    return Json.mkObj [("ok", Json.mkObj [("res", encRes encV r), ("log", Json.arr s.2.log)])]
  let d ← (← (← field j "dict").getArr?).toList.mapM fun e => do
    let e ← e.getArr?
    let k ← e[0]!.getStr?
    let v ← decV e[1]!
    pure (k, v)
  let caJ ← field j "cls"
  let ca : String → Bool := fun k => (caJ.getObjValAs? Bool k).toOption == some true
  let C := mkC kind ca 4
  let H := hooks
  let X := sx
  let op ← getStr j "op"
  let s0 : S := (d, w)
  let valR (r : S × Py Val) : S × Json := (r.1, encRes encV r.2)
  let (s, res) : S × Json := match kind, op with
    | _, "getattr" => match a 0 with
      | .str n => valR (selfGet C X (strName n) s0)
      | v => valR (wGetattr C X v s0)
    | _, "exit" => valR (wExit C H X s0)
    | _, "reduce" => valR (wReduceEx C s0)
    | "sw", "init" => valR (swInit (a 0) (a 1) s0)
    | "sw", "write" => valR (swWrite C H X (a 0) s0)
    | "sw", "writelines" => valR (swWritelines C H X 50 (a 0) s0)
    | "sw", "seek" => valR (swSeek C H X (a 0) (a 1) s0)
    | "sr", "init" => valR (srInit C H X (a 0) (a 1) s0)
    | "sr", "reset" => valR (srReset C X s0)
    | "sr", "seek" => valR (srSeek C H X (a 0) (a 1) s0)
    | "sr", "next" => valR (srNext C H X s0)
    | "sr", "readlines" => let r := srReadlines C H X (a 1) s0; (r.1, encRes encLines r.2)
    | "srw", "init" => valR (srwInit H (a 0) (a 1) (a 2) (a 3) s0)
    | "srw", "read" => valR (srwDelegate C H X "reader" "read" [a 0] s0)
    | "srw", "readline" => valR (srwDelegate C H X "reader" "readline" [a 0, a 1] s0)
    | "srw", "readlines" => valR (srwDelegate C H X "reader" "readlines" [a 0, a 1] s0)
    | "srw", "next" => valR (srwNext C H X s0)
    | "srw", "write" => valR (srwDelegate C H X "writer" "write" [a 0] s0)
    | "srw", "writelines" => valR (srwDelegate C H X "writer" "writelines" [a 0] s0)
    | "srw", "reset" => valR (srwReset C H X s0)
    | "srw", "seek" => valR (srwSeek C H X (a 0) (a 1) s0)
    | "rec", "init" => valR (recInit H (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) s0)
    | "rec", "read" => valR (recRead C H X (a 0) s0)
    | "rec", "readline" => valR (recReadline C H X (a 0) s0)
    | "rec", "readlines" => let r := recReadlines C H X s0; (r.1, encRes encLines r.2)
    | "rec", "next" => valR (recNext C H X s0)
    | "rec", "write" => valR (recWrite C H X (a 0) s0)
    | "rec", "writelines" => valR (recWritelines C H X 50 (a 0) s0)
    | "rec", "reset" => valR (srwReset C H X s0)
    | "rec", "seek" => valR (recSeek C H X (a 0) (a 1) s0)
    | _, _ => (s0, Json.mkObj [("exc", "HarnessError"), ("msg", toJson s!"{kind} {op}")])
  return Json.mkObj [("ok", Json.mkObj [("res", res), ("log", Json.arr s.2.log),
    ("dict", Json.arr (s.1.map fun (k, v) => Json.arr #[toJson k, encV v]).toArray)])]

end PyLean.UnicodeObj.CodecsPyStreamDiff
