import PyLean.DiffCore
import PyLean.StrSearch.Diff
import PyLean.UnicodeObj.CodecUtf8
import PyLean.UnicodeObj.CodecWide
import PyLean.UnicodeObj.CodecsPyRead
import PyLean.UnicodeObj.CodecsPyStreamDiff

/-! Difftest handler for `codecspy_read` cases: `StreamReader.read`/`readline` on a subclass of
`codecs.StreamReader` whose `decode` is `codecs.utf_8_decode`, `codecs.utf_16_le_decode`,
`codecs.latin_1_decode`, an identity bytes decoder or a scripted decoder, over a stream that answers
`read` with the case's chunks (then `b''`). A case runs several calls in turn and records each
result and the reader's state after it. -/

namespace PyLean.UnicodeObj.CodecsPyReadDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj PyLean.UnicodeObj.Codecs
  PyLean.UnicodeObj.CodecsPy

structure RW where
  chunks : List Val
  dscript : List Json
  log : Array Json := #[]
  dec : String
  /-- `self.decode` rebound (in the instance `__dict__`) to the case's `alt` function. -/
  alt : Bool := false
  /-- `decode` is a class property: 0 no, 1 logging its load, 2 also setting `self.errors = 'ignore'`. -/
  pload : Nat := 0

abbrev S := RS RW

def decV := CodecsPyStreamDiff.decV
def encV := CodecsPyStreamDiff.encV
def encRes {α : Type} := @CodecsPyStreamDiff.encRes α

def logE (j : Json) : S → S := fun s => (s.1, { s.2 with log := s.2.log.push j })

def harness {α : Type} (m : String) : PyS S α := PyS.raise' (.named "HarnessError" m)

def streamV : Val := .obj 7 "Stream"

/-- `"m3"` is -3, `"7"` is 7 (the case's class names carry signed ints this way). -/
def intTag (t : String) : Option Int :=
  if t.startsWith "m" then (t.drop 1).toNat?.map (fun n => -(n : Int)) else t.toNat?.map Int.ofNat

def hooks : Hooks S where
  add _ _ := harness "add"
  index v := match v with
    | .obj 1 "bool" => PyS.pure' 1
    | .obj 0 "bool" => PyS.pure' 0
    | .obj 51 "IdxR" => fun s =>
        (logE (Json.arr #["index", "r"]) s, .error (.valueError "idx"))
    | .obj 60 "float" => PyS.raise' (.typeError sliceIdxMsg)
    | .obj 52 t => match intTag (t.drop 4).toString with
      | some n => fun s => (logE (Json.arr #["index", toJson n]) s, .ok n)
      | none => harness "index"
    | .obj 54 t => match intTag (t.drop 3).toString with
      | some n => fun s =>
        let s := logE (Json.arr #["index", toJson n]) s
        ((s.1, { s.2 with alt := true }), .ok n)
      | none => harness "index"
    | _ => harness "index"
  truth v := match v with
    | .obj 1 "bool" => PyS.pure' true
    | .obj 0 "bool" => PyS.pure' false
    | _ => harness "truth"
  str _ := harness "str"
  slice _ _ := harness "slice"
  item0 _ := harness "item0"
  iter _ := harness "iter"
  ownIter _ := false
  noIter _ := true
  next _ := harness "next"
  method v name as := fun s =>
    match v, name with
    | .obj 7 "Stream", "read" =>
      let s := logE (Json.arr #["read", Json.arr (as.map encV).toArray]) s
      match s.2.chunks with
      | [] => (s, .ok (.bytes []))
      | c :: rest => ((s.1, { s.2 with chunks := rest }), .ok c)
    | _, _ => harness s!"method {name}" s
  call _ _ _ := harness "call"

def handlerOf : Val → ErrHandler
  | .str s => if s == lit "replace" then .replace else if s == lit "ignore" then .ignore else .strict
  | _ => .strict

def bytesOf : Val → Option Bytes
  | .bytes b | .bytearray b => some b
  | _ => none

def pair (a : Val) (n : Nat) : Val := .tuple 0 [a, .int n] true

/-- `start` of a `UnicodeDecodeError` from its message ("... in position N..."). -/
def startOfMsg (m : String) : Option Int :=
  match m.splitOn "position " with
  | _ :: rest :: _ =>
    let neg := rest.startsWith "-"
    let ds := (if neg then rest.drop 1 else rest).takeWhile Char.isDigit
    if ds.isEmpty then none else
    let n : Int := ds.toNat!
    some (if neg then -n else n)
  | _ => none

/-- The case's `self.decode(data, errors)`. -/
def decode (data errors : Val) : PyS S Val := fun s =>
  let s := logE (Json.arr #["decode", encV data, encV errors]) s
  let notBytes : PyExc := .typeError s!"a bytes-like object is required, not '{data.tpName}'"
  let ofPy (r : Py (Str × Nat)) : Py Val := match r with
    | .ok (t, n) => .ok (pair (.str t) n)
    | .error e => .error e
  match s.2.dec with
  | "utf8" => match bytesOf data with
    | some b => (s, ofPy (utf8DecodeStateful b (handlerOf errors)))
    | none => (s, .error notBytes)
  | "utf16le" => match bytesOf data with
    | some b => (s, ofPy (utf16DecodeFull b (-1) (handlerOf errors) false))
    | none => (s, .error notBytes)
  | "latin1" => match bytesOf data with
    | some b => (s, .ok (pair (.str b) b.length))
    | none => (s, .error notBytes)
  | "ident" => match data with
    | .bytes b | .bytearray b => (s, .ok (pair (.bytes b) b.length))
    | .str _ => (s, .error (.typeError "string argument without an encoding"))
    | _ => (s, .error (.named "HarnessError" "ident"))
  | _ =>
    match s.2.dscript with
    | [] => (s, .ok (pair (.str []) 0))
    | r :: rest =>
      let s : S := (s.1, { s.2 with dscript := rest })
      match r.getObjValAs? String "udemsg" with
      | .ok m =>
        let cls := match (r.getObjValAs? String "startk").toOption with
          | some k => "UDE_" ++ k
          | none => if (r.getObjValAs? Bool "sub").toOption == some true then "UDESub" else "UnicodeDecodeError"
        (s, .error (.named cls m))
      | .error _ =>
      match r.getObjValAs? String "uerr" with
      | .ok m => (s, .error (.named "UnicodeError" m))
      | .error _ =>
      match r.getObjValAs? String "raise" with
      | .ok m => (s, .error (.valueError m))
      | .error _ =>
        match (do decV (← r.getObjVal? "ret")) with
        | .ok v => (s, .ok v)
        | .error e => (s, .error (.named "HarnessError" e))

/-- The case's `alt(data, errors)`, bound in the instance `__dict__` by a rebinding hook: logged,
answers `("Z", len(data))`. -/
def altDecode (data errors : Val) : PyS S Val := fun s =>
  let s := logE (Json.arr #["alt", encV data, encV errors]) s
  match data with
  | .str t | .bytes t | .bytearray t => (s, .ok (pair (.str (lit "Z")) t.length))
  | _ => (s, .error (.named "HarnessError" "alt"))

/-- The load of `self.decode`: the property's getter (logged; with `pload = 2` it sets
`self.errors = 'ignore'`), then the instance `__dict__`'s `alt` or the class's function. -/
def decodeLoad : PyS S (Val → Val → PyS S Val) := fun s =>
  let s := if s.2.pload ≥ 1 then logE (Json.arr #["load"]) s else s
  let s : S := if s.2.pload == 2 then ({ s.1 with errors := .str (lit "ignore") }, s.2) else s
  (s, .ok (if s.2.alt then altDecode else decode))

/-- `exc.start` on the case's classes: `UDE_<kind>` subclasses override it (a class attribute
`None`, `"x"`, `b"x"`, `1.5`, an int, an `__index__` object, or a property that raises or sets
`self.errors`); `UnicodeDecodeError` and `UDESub` keep the member. -/
def startAttr (e : PyExc) : StartAttr S :=
  let m := match e with
    | .named _ m => m
    | _ => ""
  let mem : StartAttr S := .member ((startOfMsg m).getD 0)
  match e with
  | .named c _ =>
    if c == "UDE_none" then .user (PyS.pure' .none)
    else if c == "UDE_str" then .user (PyS.pure' (.str (lit "x")))
    else if c == "UDE_bytes" then .user (PyS.pure' (.bytes [120]))
    else if c == "UDE_float" then .user (PyS.pure' (.obj 60 "float"))
    else if c == "UDE_idxr" then .user (PyS.pure' (.obj 51 "IdxR"))
    else if c == "UDE_raise" then .user (fun s =>
      (logE (Json.arr #["start"]) s, .error (.valueError "prop")))
    else if c == "UDE_mut" then .user (fun s =>
      let s := logE (Json.arr #["start"]) s
      (({ s.1 with errors := .str (lit "ignore") }, s.2), .ok (.int 2)))
    else if c == "UDE_rbmut" then .user (fun s =>
      let s := logE (Json.arr #["start"]) s
      ((s.1, { s.2 with alt := true }), .ok (.int 2)))
    else if c.startsWith "UDE_rb_" then .user (PyS.pure' (.obj 54 s!"Rb_{c.drop 7}"))
    else if c.startsWith "UDE_int_" then
      match intTag (c.drop 8).toString with
      | some n => .user (PyS.pure' (.int n))
      | none => mem
    else if c.startsWith "UDE_idx_" then .user (PyS.pure' (.obj 52 s!"Idx_{c.drop 8}"))
    else mem
  | _ => mem

def rx : RX S where
  decode := decodeLoad
  ude e := match e with
    | .named c _ => c == "UnicodeDecodeError" || c == "UDESub" || c.startsWith "UDE_"
    | _ => false
  start := startAttr
  cmp op _ _ := harness s!"cmp {op}"
  len _ := harness "len"
  sliceTo _ _ := harness "sliceTo"
  iadd _ _ := harness "iadd"
  imul v _ := match v with
    | .obj 1 "bool" => PyS.pure' (.int 2)
    | .obj 0 "bool" => PyS.pure' (.int 0)
    | _ => harness "imul"
  splitlines _ _ := harness "splitlines"
  join _ := harness "join"
  buffer _ := PyS.pure' none

def encLB : Option (List Val) → Json
  | none => Json.mkObj [("t", "none")]
  | some xs => Json.mkObj [("t", "list"), ("v", Json.arr (xs.map encV).toArray)]

def stateJ (b : RB) : Json := Json.arr #[encV b.bytebuffer, encV b.charbuffer, encLB b.linebuffer]

def runOps (fuel : Nat) : List Json → S → Except String (List Json × S)
  | [], s => pure ([], s)
  | op :: ops, s => do
    let a ← op.getArr?
    let name ← a[0]!.getStr?
    let args ← (a.toList.drop 1).mapM decV
    let arg := fun i d => args.getD i d
    let H := hooks
    let X := rx
    let (s1, r) := match name with
      | "read" => srRead H X fuel (arg 0 (.int (-1))) (arg 1 (.int (-1))) (arg 2 vFalse) s
      | _ => srReadline H X (srReadCall H X fuel) fuel (arg 0 .none) (arg 1 vTrue) s
    let (rest, s2) ← runOps fuel ops s1
    pure (Json.mkObj [("res", encRes encV r), ("st", stateJ s1.1)] :: rest, s2)

def runRead (j : Json) : Except String Json := do
  let chunks ← (← (← field j "chunks").getArr?).toList.mapM decV
  let dscript := match j.getObjVal? "dscript" with
    | .ok a => (a.getArr?.toOption.getD #[]).toList
    | .error _ => []
  let dec ← getStr j "dec"
  let errors := Val.str (lit (← getStr j "errors"))
  let empty : Val := if (← getStr j "cbt") == "bytes" then .bytes [] else .str []
  let init ← field j "init"
  let bb ← match init.getObjVal? "bytebuffer" with
    | .ok v => decV v
    | .error _ => pure (.bytes [])
  let cb ← match init.getObjVal? "charbuffer" with
    | .ok v => decV v
    | .error _ => pure empty
  let lb ← match init.getObjVal? "linebuffer" with
    | .ok v => do
      match v.getArr? with
      | .ok xs => pure (some (← xs.toList.mapM decV))
      | .error _ => pure none
    | .error _ => pure none
  let b : RB := { stream := streamV, errors, bytebuffer := bb, empty, charbuffer := cb, linebuffer := lb }
  let pload := match j.getObjValAs? Nat "pload" with
    | .ok n => n
    | .error _ => 0
  let w : RW := { chunks, dscript, dec, pload }
  let ops := (← (← field j "ops").getArr?).toList
  let (steps, s) ← runOps 200 ops (b, w)
  return Json.mkObj [("ok", Json.mkObj [("steps", Json.arr steps.toArray), ("log", Json.arr s.2.log)])]

end PyLean.UnicodeObj.CodecsPyReadDiff
