import PyLean.DiffCore
import PyLean.StrSearch.Diff
import PyLean.UnicodeObj.EncApiNorm

/-! Difftest handler for `difftest/unicodeobj_enc_diff.py` (`fn` "uenc"): the encode/decode
entry points of `EncApi` through `bytes.decode`, `bytearray.decode`, `str()`, `str.encode`,
`codecs.decode`/`codecs.encode` (the twin) and ctypes, with the codec world of that script. -/

namespace PyLean.UnicodeObj.EncApiDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

/-- The test codecs of the script, by the prefix their normalized name starts with. -/
def tags : List (String × Nat) :=
  [("uoenc-good", 0), ("uoenc-swap", 1), ("uoenc-ba", 2), ("uoenc-int", 3), ("uoenc-raise", 4),
   ("uoenc-bad", 5), ("uoenc-nontext", 6), ("uoenc-tuple", 7)]

def tagOf (v : Str) : Option Nat :=
  (tags.find? fun (p, _) => v == lit p || (lit (p ++ "-")).isPrefixOf v).map (·.2)

def infoOf (i : Nat) : Val :=
  .tuple (100 + i) [.obj (200 + 2 * i) "function", .obj (201 + 2 * i) "function", .none, .none] (i == 7)

/-- What the coders of codec `k` return for `args`; `enc` is the encoder. -/
def coderOut (k : Nat) (enc : Bool) (args : List Val) : Py Val :=
  let pair (v : Val) : Py Val := .ok (.tuple 9000 [v, .int 0] true)
  let n := args.length
  if k == 0 || k == 6 || k == 7 then
    if enc then pair (.bytes (lit "enc" ++ [n])) else pair (.str (lit ("dec" ++ toString n)))
  else if k == 1 then (if enc then pair (.str (lit "s")) else pair (.bytes (lit "b")))
  else if k == 2 then pair (.bytearray (lit "ba"))
  else if k == 3 then pair (.int 7)
  else if k == 4 then .error (.valueError "boom")
  else .ok (.str (lit "x"))

/-- `codecs.utf_8_encode`/`utf_8_decode` on what the ABI functions pass (an ASCII `str`). -/
def utf8CoderOut (enc : Bool) (args : List Val) : Py Val :=
  match args with
  | .str s :: _ =>
    if enc then .ok (.tuple 9001 [.bytes s, .int s.length] true)
    else .error (.typeError "a bytes-like object is required, not 'str'")
  | _ => .error (.typeError "bad args")

/-- The world of the script: `encodings.search_function`, which finds a codec for every name
that normalizes to one of the twelve shortcut names (the only real codec names the script sends
to the registry; the coders model `utf_8`, which only the ABI functions call, with an ASCII `str`
and `NULL` encoding), then the test search function. -/
def ueWorld : World where
  call f args :=
    match f with
    | .obj 0 _ =>
      match args with
      | [.str v] => if keyShortcut (normKeep false v false []) != .registry then ([], .ok (.tuple 120 [.obj 240 "function",
          .obj 241 "function", .none, .none] false)) else ([], .ok .none)
      | _ => ([], .ok .none)
    | .obj 1 _ =>
      match args with
      | [.str v] => ([], .ok ((tagOf v).map infoOf |>.getD .none))
      | _ => ([], .ok .none)
    | .obj i tp =>
      if 200 ≤ i ∧ i < 216 then ([], coderOut ((i - 200) / 2) ((i - 200) % 2 == 0) args)
      else if i == 240 then ([], utf8CoderOut true args)
      else if i == 241 then ([], utf8CoderOut false args)
      else ([], .error (.typeError s!"'{tp}' object is not callable"))
    | v => ([], .error (.typeError s!"'{v.tpName}' object is not callable"))
  getattr v name :=
    match v with
    | .tuple i _ false =>
      if name == "_is_text_encoding" then .ok (some (.int (if i == 106 then 0 else 1))) else .ok none
    | _ => .ok none
  truth v :=
    match v with
    | .int n => .ok (n != 0)
    | _ => .ok true
  callable _ := true

def ueReg : Reg :=
  { path := [.obj 0 "function", .obj 1 "function"], cache := [],
    errors := builtinNames.zipIdx.map fun (n, k) => (n, .obj (500 + k) "builtin_function_or_method") }

def stdNames : List (String × ErrHandler) :=
  [("strict", .strict), ("ignore", .ignore), ("replace", .replace),
   ("surrogateescape", .surrogateescape), ("backslashreplace", .backslashreplace),
   ("surrogatepass", .surrogatepass), ("xmlcharrefreplace", .xmlcharrefreplace),
   ("namereplace", .namereplace)]

/-- The handler an `errors` name stands for. -/
def dhOf : Option Str → DH
  | none => .std .strict
  | some e => match stdNames.lookup (toLeanString e) with
    | some h => .std h
    | none => .missing (toLeanString e)

def ehOf : Option Str → EH
  | none => .std .strict
  | some e => match stdNames.lookup (toLeanString e) with
    | some h => .std h
    | none => .missing (toLeanString e)

def encV : Val → Json
  | .str s => Json.mkObj [("str", toJson s)]
  | .bytes b => Json.mkObj [("bytes", toJson b)]
  | .bytearray b => Json.mkObj [("bytearray", toJson b)]
  | .int n => Json.mkObj [("int", toJson n)]
  | v => Json.mkObj [("other", toJson v.tpName)]

def encR (r : NPy Val) : Json :=
  match r with
  | .ok v => Json.mkObj [("ok", Json.mkObj [("v", encV v)])]
  | .error ⟨e, notes⟩ => Json.mkObj [("ok", Json.mkObj [("exc", toJson e.className),
      ("msg", toJson e.message), ("notes", toJson notes)])]

def getSrc (j : Json) : Except String EncSrc := do
  let o ← field j "obj"
  match ← getStr o "k" with
  | "null" => return .null
  | "bytes" => return .bytes (← getSeq o "v")
  | "str" => return .str (← getSeq o "v")
  | "bytearray" => return .obj "bytearray" (some (← getSeq o "v"))
  | "mv" => return .obj "memoryview" (some (← getSeq o "v"))
  | "ncmv" => return .obj "memoryview" none
  | "int" => return .obj "int" none
  | k => throw s!"bad obj {k}"

/-- The object as a `Val` for the functions that take a `str`. -/
def getVal (j : Json) : Except String Val := do
  let o ← field j "obj"
  match ← getStr o "k" with
  | "str" => return .str (← getSeq o "v")
  | "bytes" => return .bytes (← getSeq o "v")
  | "int" => return .int 5
  | k => throw s!"bad val {k}"

def getArg (j : Json) (k : String) : Except String (Option StrArg) := do
  match j.getObjVal? k with
  | .ok .null | .error _ => return none
  | .ok a =>
    match ← getStr a "k" with
    | "str" => return some (.str (← getSeq a "s"))
    | "none" => return some .pyNone
    | "cls" => return some (.other (toLeanString (← getSeq a "s")))
    | _ => return some (.other "int")

def run (j : Json) : Except String Json := do
  let api ← getStr j "api"
  let enc ← getOptSeq j "enc"
  let errors ← getOptSeq j "errors"
  let E : CheckEnv := { debug := false, devMode := ← getBool j "dev", fsReady := true, finalizing := false }
  let werr ← getBool j "werr"
  let hook : String := match j.getObjValAs? String "hook" with | .ok h => h | .error _ => ""
  let hx : Bytes := (← getOptSeq j "hx").getD []
  -- The warnings machinery of the script: an error filter, or a `showwarning` hook that raises,
  -- appends to, rewrites or clears the encoder's bytearray, or nothing (the warning ignored).
  let warn : WarnHook := fun m st b =>
    if werr then (st, .error (.named "RuntimeWarning" m))
    else if hook == "raise" then (st, .error (.valueError "hook"))
    else if hook == "append" then (st, .ok (b ++ hx))
    else if hook == "set" then (st, .ok hx)
    else if hook == "clear" then (st, .ok [])
    else (st, .ok b)
  let view : Val := .obj 9999 "memoryview"
  let fuel (n : Nat) := 4 * n + 400
  let F (n : Nat) := realDec (dhOf errors) errors.isNone (fuel n)
  let FE (s : Str) := realEnc s false (ehOf errors) (fun _ => none) (fuel s.length)
  let W := ueWorld
  let st := ueReg
  match api with
  | "bytes" | "bytearray" | "strnew" | "fromenc" =>
    let src ← getSrc j
    let n := match src with | .bytes b => b.length | .obj _ (some b) => b.length | _ => 0
    let enc := if api == "bytearray" then some (enc.getD defaultEncoding) else enc
    return encR (pyUnicodeFromEncodedObject E (F n) W st view src enc errors).2
  | "decode" =>
    let b ← getSeq j "data"
    return encR (pyUnicodeDecode E (F b.length) W st view b enc errors).2
  | "encode" =>
    let s ← getSeq j "s"
    let errarg ← getArg j "errarg"
    let eh := match errarg with
      | some (.str t) => ehOf (some t)
      | _ => ehOf none
    return encR (strEncodeMethod E (realEnc s false eh (fun _ => none) (fuel s.length)) W st warn s
      (← getArg j "encarg") errarg).2
  | "asenc" =>
    let v ← getVal j
    let s := match v with | .str s => s | _ => []
    return encR (pyUnicodeAsEncodedString E (FE s) W st warn v enc errors).2
  | "asencobj" => return encR (pyUnicodeAsEncodedObject W st (← getVal j) enc errors).2
  | "asdecobj" => return encR (pyUnicodeAsDecodedObject W st (← getVal j) enc errors).2
  | "asencuni" => return encR (pyUnicodeAsEncodedUnicode W st (← getVal j) enc errors).2
  | "asdecuni" => return encR (pyUnicodeAsDecodedUnicode W st (← getVal j) enc errors).2
  | "twin_dec" =>
    let b ← getSeq j "data"
    let name := enc.getD []
    match (F b.length).pick (fastShortcut name) with
    | some dec => return encR (match dec b with
        | .ok s => .ok (.str s)
        | .error e => .error ⟨e, [s!"decoding with '{cFmtS none name}' codec failed"]⟩)
    | none => throw "twin case without a shortcut"
  | "twin_enc" =>
    let s ← getSeq j "s"
    let name := enc.getD []
    match (FE s).pick (fastShortcut name) with
    | some r => return encR (match r with
        | .ok b => .ok (.bytes b)
        | .error e => .error ⟨e, [s!"encoding with '{cFmtS none name}' codec failed"]⟩)
    | none => throw "twin case without a shortcut"
  | a => throw s!"bad api {a}"

def handler : Handler := fun fn j =>
  if fn == "uenc" then some (run j) else none

end PyLean.UnicodeObj.EncApiDiff
