import PyLean.DiffCore
import PyLean.PyGrammar.Lexer.TokPyRepr
import PyLean.PyGrammar.Lexer.TokPyOpen
import PyLean.PyGrammar.Lexer.TokPyFormat

/-! Difftest handler for the `Lib/tokenize.py` models of `TokPy`: `fn` starts with `tok.`. -/

namespace PyLean.PyGrammar.Lexer.TokPy

open Lean PyLean PyLean.Diff

def jOptInt : Option Int → Json
  | some i => toJson i
  | none => Json.null

def decExn (j : Json) : Except String Exn := do
  let mro : List String ← fromJson? (← field j "mro")
  let msg ← getStr j "msg"
  let lineno ← getOptInt j "lineno"
  let offset ← getOptInt j "offset"
  return { mro, msg, lineno, offset }

def encExn (e : Exn) : Json :=
  Json.arr #[toJson "exc", toJson e.cls, toJson e.msg, jOptInt e.lineno, jOptInt e.offset,
    match e.ctx with | some c => toJson c | none => Json.null, toJson e.suppress]

def decLVal (j : Json) : Except String LVal := do
  let k ← getStr j "k"
  if k == "bytes" then return .bytes (← fromJson? (← field j "v"))
  else if k == "barr" then return .barr (← fromJson? (← field j "v"))
  else if k == "str" then return .str (← fromJson? (← field j "v"))
  else return .other (← getStr j "tp") (← getBool j "t")

def encLVal : LVal → Json
  | .bytes b => Json.mkObj [("k", "bytes"), ("v", toJson b)]
  | .barr b => Json.mkObj [("k", "barr"), ("v", toJson b)]
  | .str b => Json.mkObj [("k", "str"), ("v", toJson b)]
  | .other tp t => Json.mkObj [("k", "other"), ("tp", toJson tp), ("t", toJson t)]

def decOut (j : Json) : Except String (Except Exn LVal) := do
  match j.getObjVal? "ret" with
  | .ok v => return .ok (← decLVal v)
  | .error _ => return .error (← decExn (← field j "raise"))

/-- `readline` from a list of outcomes; after the list it returns `b""`. -/
def decReadline (j : Json) : Except String Readline := do
  let arr ← (← field j "rl").getArr?
  let outs ← arr.toList.mapM decOut
  return fun n => outs.getD n (.ok (.bytes []))

def decFname (j : Json) : Except String FnameOut := do
  let f ← field j "fname"
  let k ← getStr f "k"
  if k == "noself" then return .error (attrErr "no attribute")
  else if k == "raise" then return .error (← decExn (← field f "e"))
  else if k == "none" then return .ok none
  else if k == "obj" then return .ok (some { repr := .ok (← getStr f "repr") })
  else return .ok (some { repr := .error (← decExn (← field f "e")) })

def decOptExn (j : Json) : Except String (Option Exn) :=
  if j.isNull then .ok none else (decExn j).map some

/-- The registry tables CPython filled in; a query outside them raises `MISSING`. -/
def decCodecs (j : Json) : Except String Codecs := do
  let ls ← (← field j "lookup").getArr?
  let lk ← ls.toList.mapM fun e => do
    let a ← e.getArr?
    let n : List Nat ← fromJson? a[0]!
    return (n, ← decOptExn a[1]!)
  let ds ← (← field j "decode").getArr?
  let dk ← ds.toList.mapM fun e => do
    let a ← e.getArr?
    let n : List Nat ← fromJson? a[0]!
    let b : List Nat ← fromJson? a[1]!
    return ((n, b), ← decOptExn a[2]!)
  let missing := excOf "MISSING" ""
  return { lookup := fun n => (lk.lookup n).getD (some missing),
           decode := fun n b => (dk.lookup (n, b)).getD (some missing) }

def encDE (r : DEOut) : Json :=
  Json.mkObj [("ok", Json.mkObj [("r", match r.1 with
      | .ok (enc, lines) => Json.arr #[toJson enc, Json.arr (lines.map encLVal).toArray]
      | .error e => encExn e),
    ("n", toJson r.2)])]

def encGOut : GOut → Json
  | .yield t => Json.arr #[toJson "y", toJson t.type, toJson t.str, toJson t.lineno, toJson t.col,
      toJson t.endLineno, toJson t.endCol, toJson t.line]
  | .stop => Json.arr #[toJson "s"]
  | .raise e => encExn e

/-- How the fake `TokenizerIter` of the difftest records one call of its `source`. -/
def srcCode : Except Exn LVal → List Nat
  | .ok (.bytes b) => 0 :: b
  | .ok (.barr b) => 1 :: b
  | .ok (.str s) => 2 :: s
  | .ok (.other tp _) => 3 :: lit tp
  | .error e => 4 :: lit e.cls

/-- The fake `TokenizerIter`: the constructor raises `ctor`, or the `n`-th `next()` for `n < N`
calls `source()` once and yields a NAME token recording it, then the end (`StopIteration` or an
exception). -/
def fakeTI (N : Nat) (ctor : Option Exn) (fin : Option Exn) : TIter := fun src enc extra =>
  match ctor with
  | some e => .error e
  | none => .ok fun n =>
    if n < N then
      .tok { type := 1, str := srcCode (src n), lineno := n, col := 0, endLineno := n, endCol := 0,
             line := enc.getD [63] ++ [if extra then 49 else 48] }
    else match fin with
      | some e => .raise e
      | none => .stop

def decPair (j : Json) : Except String (Int × Int) := do
  let a ← j.getArr?
  return (← a[0]!.getInt?, ← a[1]!.getInt?)

def decUTok (j : Json) : Except String UTok := do
  return { len := ← getNat j "n", type := ← getInt j "t", str := ← fromJson? (← field j "s"),
           start := ← decPair (← field j "a"), stop := ← decPair (← field j "b"),
           line := ← fromJson? (← field j "l") }

/-- `{"items": [...], "fin": exc-or-null}` or `{"iterr": exc}`. -/
def decUIterable (j : Json) : Except String UIterable := do
  match j.getObjVal? "iterr" with
  | .ok e => return .error (← decExn e)
  | .error _ =>
    let items ← (← field j "items").getArr?
    return .ok { items := ← items.toList.mapM decUTok, fin := ← decOptExn (← field j "fin") }

/-- The `str.encode` answers CPython gave; a query outside them raises `MISSING`. -/
def decUEnc (j : Json) : Except String UEnc := do
  let es ← (← field j "enc").getArr?
  let tab ← es.toList.mapM fun e => do
    let a ← e.getArr?
    let n : List Nat ← fromJson? a[0]!
    let s : List Nat ← fromJson? a[1]!
    let r : Except Exn (List Nat) ← match a[2]!.getObjVal? "ok" with
      | .ok v => do let b : List Nat ← fromJson? v; pure (.ok b)
      | .error _ => do pure (.error (← decExn (← field a[2]! "raise")))
    return ((n, s), r)
  return fun n s => (tab.lookup (n, s)).getD (.error (excOf "MISSING" ""))

def encUExn (e : Exn) : Json := Json.arr #[toJson "exc", toJson e.mro, toJson (lit e.msg)]

/-- `{"e": exc}` or the value `ok` decodes. -/
def decOrExn {α : Type} (j : Json) (ok : Json → Except String α) : Except String (Except Exn α) :=
  match j.getObjVal? "e" with
  | .ok e => return .error (← decExn e)
  | .error _ => return .ok (← ok j)

/-- An object's attributes, as `[name, {"s": str} | {"e": exc}]` pairs; others are missing. -/
def decAttrs (j : Json) : Except String Attrs := do
  let ps ← j.getArr?
  let es ← ps.toList.mapM fun p => do
    let a ← p.getArr?
    let k ← a[0]!.getStr?
    return (k, ← decOrExn a[1]! fun v => do fromJson? (← field v "s"))
  return fun name => (es.lookup name).getD (.error (excOf "AttributeError" name))

def decFTok (j : Json) : Except String FTok := do
  let a ← j.getArr?
  return { type := ← a[0]!.getInt?, string := ← fromJson? a[1]!, start := ← decPair a[2]!,
           stop := ← decPair a[3]! }

def decTheme (j : Json) : Except String (Except Exn FTheme) :=
  decOrExn j fun v => do
    return { syn := ← decOrExn (← field v "syn") fun w => do decAttrs (← field w "a"),
             tok := ← decOrExn (← field v "tok") fun w => do decAttrs (← field w "a") }

def encUState (s : UState) : Json :=
  Json.arr #[toJson s.tokens, toJson s.prevRow, toJson s.prevCol,
    match s.prevType with | some t => toJson t | none => Json.null, toJson s.prevLine,
    match s.encoding with | some e => toJson e | none => Json.null]

def decUState (j : Json) : Except String UState := do
  let a ← j.getArr?
  let pt : Option Int ← if a[3]!.isNull then pure none else some <$> a[3]!.getInt?
  let en : Option (List Nat) ← if a[5]!.isNull then pure none else some <$> fromJson? a[5]!
  return { tokens := ← fromJson? a[0]!, prevRow := ← a[1]!.getInt?, prevCol := ← a[2]!.getInt?,
           prevType := pt, prevLine := ← fromJson? a[4]!, encoding := en }

/-- A token object for `compat`: `{"k": "seq", "seq", "n", "t", "s"}` (`UTok.toC`),
`{"k": "nonsub", "tp"}` (`nonSubC`), or `{"k": "obj", "i0", "hd"}` with the two reads. -/
def decCTok (j : Json) : Except String CTok := do
  let k ← getStr j "k"
  if k == "seq" then
    let t : UTok := { len := ← getNat j "n", type := ← getInt j "t", str := ← fromJson? (← field j "s") }
    return t.toC (← getStr j "seq")
  else if k == "nonsub" then return nonSubC (← getStr j "tp")
  else
    let i0 ← decOrExn (← field j "i0") fun v => do (← field v "ok").getInt?
    let hd ← decOrExn (← field j "hd") fun v => do
      let a ← (← field v "ok").getArr?
      let s : List Nat ← fromJson? a[1]!
      return (← a[0]!.getInt?, s)
    return { item0 := i0, head := hd }

/-- `{"items": [...], "fin": exc-or-null}` or `{"iterr": exc}`. -/
def decCIterable (j : Json) : Except String CIterable := do
  match j.getObjVal? "iterr" with
  | .ok e => return .error (← decExn e)
  | .error _ =>
    let items ← (← field j "items").getArr?
    return .ok { items := ← items.toList.mapM decCTok, fin := ← decOptExn (← field j "fin") }

def handler : Handler := fun fn j =>
  if fn == "tok.untok" then
    some do
      let (r, n) := untokenizeMod (← decUEnc j) (← decUIterable j)
      return Json.mkObj [("ok", Json.arr #[match r with
        | .ok (.str s) => Json.arr #[toJson "str", toJson s]
        | .ok (.bytes b) => Json.arr #[toJson "bytes", toJson b]
        | .error e => encUExn e, toJson n])]
  else if fn == "tok.untokm" then
    some do
      let (r, s, n) := untokenizeM (← decUIterable j) (← decUState (← field j "st"))
      return Json.mkObj [("ok", Json.arr #[match r with
        | .ok out => toJson out
        | .error e => encUExn e, encUState s, toJson n])]
  else if fn == "tok.compat" then
    some do
      let it ← decCIterable (← field j "it")
      let (r, s, n) := compat (← decCTok (← field j "tok")) it (← decUState (← field j "st")) 0
      return Json.mkObj [("ok", Json.arr #[match r with
        | .ok () => Json.null
        | .error e => encUExn e, encUState s, toJson n])]
  else if fn == "tok.addws" then
    some do
      let s ← decUState (← field j "st")
      let st ← decPair (← field j "start")
      let r := if (← getBool j "bc") then .ok (addBackslash s st.1) else addWs s st
      return Json.mkObj [("ok", match r with | .ok s => encUState s | .error e => encUExn e)]
  else if fn == "tok.repr" then
    some do
      let r := tokenInfoRepr (← getInt j "t") (← fromJson? (← field j "s")) (← decPair (← field j "a"))
        (← decPair (← field j "b")) (← fromJson? (← field j "l"))
      return Json.mkObj [("ok", match r with | .ok s => toJson s | .error e => encUExn e)]
  else if fn == "tok.fmt" then
    some do
      let gt ← (← field j "gt").getArr?
      let t0 ← decTheme gt[0]!
      let t1 ← decTheme gt[1]!
      let G : GetTheme := fun b => if b then t1 else t0
      let toks ← decOrExn (← field j "toks") fun v => do
        let items ← (← (← field v "items").getArr?).toList.mapM decFTok
        return (items, ← decOptExn (← field v "fin"))
      let F := formatTokens G (← getBool j "color") (← getBool j "exact") toks
      let outs := (List.range (← getNat j "n")).map fun k => match F k with
        | .yield l => Json.arr #[toJson "y", toJson l]
        | .stop => Json.arr #[toJson "stop"]
        | .raise e => encUExn e
      return Json.mkObj [("ok", Json.arr outs.toArray)]
  else if fn == "tok.open" then
    some do
      let res (k : String) : Except String (Except Exn Unit) := do
        let v ← field j k
        if v.isNull then return .ok () else return .error (← decExn v)
      let b : OBuf := { readline := ← decReadline j, name := ← decFname j, seek := ← res "seek",
                        close := ← res "close" }
      let bopen : Except Exn OBuf := match ← res "bopen" with | .ok () => .ok b | .error e => .error e
      let wr ← res "wrap"
      let E : OEnv := { bopen, codecs := ← decCodecs j, wrap := fun _ => wr, setMode := ← res "mode" }
      let (r, evs) := openM E
      let ev : OEv → Json
        | .readlines n => Json.arr #[toJson "rl", toJson n]
        | .seek => Json.arr #[toJson "seek", toJson [0]]
        | .wrap enc lb => Json.arr #[toJson "wrap", toJson enc, toJson lb, toJson true]
        | .mode => Json.arr #[toJson "mode", toJson [114]]
        | .close => Json.arr #[toJson "close"]
      return Json.mkObj [("ok", Json.arr #[match r with
        | .ok _ => Json.arr #[toJson "ok", toJson true]
        | .error e => encExn e, Json.arr (evs.map ev).toArray])]
  else if fn == "tok.esc" then
    some do
      let t : List Nat ← fromJson? (← field j "s")
      return Json.mkObj [("ok", toJson (escapeBrackets t [] false))]
  else if fn == "tok.detect" then
    some do
      return encDE (detectEncoding (← decCodecs j) (← decFname j) (← decReadline j))
  else if fn == "tok.normal" then
    some do
      let s : List Nat ← fromJson? (← field j "s")
      return Json.mkObj [("ok", toJson (getNormalName s))]
  else if fn == "tok.exact" then
    some do
      return Json.mkObj [("ok", toJson (exactType (← getInt j "type") (← getStr j "s")))]
  else if fn == "tok.transform" then
    some do
      return Json.mkObj [("ok", toJson (transformMsg (← getStr j "s")))]
  else if fn == "tok.group" || fn == "tok.any" || fn == "tok.maybe" then
    some do
      let raw ← (← field j "items").getArr?
      let items ← raw.toList.mapM fun (x : Json) => do
        let k ← getStr x "k"
        if k == "exact" then return UnicodeObj.JItem.exact (← fromJson? (← field x "v"))
        else if k == "sub" then return UnicodeObj.JItem.sub (← fromJson? (← field x "v"))
        else return UnicodeObj.JItem.other (← getStr x "tp")
      let f := if fn == "tok.group" then group else if fn == "tok.any" then anyRe else maybe
      return encPy toJson (f items)
  else if fn == "tok.prefixes" then
    some do
      return Json.mkObj [("ok", toJson allStringPrefixes)]
  else if fn == "tok.colors" then
    some do
      -- `{"syn": [[name, value-or-null], ...], "tok": ...}`: null raises AttributeError
      let tab (key : String) : Except String (List (String × Option Nat)) := do
        let a ← (← field j key).getArr?
        a.toList.mapM fun e => do
          let p ← e.getArr?
          let n ← p[0]!.getStr?
          let v : Option Nat := (p[1]!.getNat?).toOption
          return (n, v)
      let syn ← tab "syn"
      let tok ← tab "tok"
      let get (t : List (String × Option Nat)) (a : String) : Except Exn Nat :=
        match t.lookup a with
        | some (some v) => .ok v
        | _ => .error (attrErr a)
      return Json.mkObj [("ok", match getTokenColors (get syn) (get tok) with
        | .ok l => toJson (l.map fun (k, v) => [k, v])
        | .error e => encExn e)]
  else if fn == "tok.gen" then
    some do
      let kind ← getStr j "kind"
      let rl ← decReadline j
      let N ← getNat j "N"
      let ctor ← decOptExn (← field j "ctor")
      let fin ← decOptExn (← field j "end")
      let TI := fakeTI N ctor fin
      let steps ← getNat j "steps"
      let C ← decCodecs j
      let fnm ← decFname j
      let encJ ← field j "enc"
      let enc : Option (List Nat) ← if encJ.isNull then pure none else some <$> fromJson? encJ
      let extra ← getBool j "extra"
      let g : Nat → GOut :=
        if kind == "tokenize" then tokenizeGen TI C fnm rl
        else if kind == "generate" then generateTokens TI rl
        else cGen TI rl enc extra
      return Json.mkObj [("ok", Json.arr ((List.range steps).map fun k => encGOut (g k)).toArray)]
  else none

end PyLean.PyGrammar.Lexer.TokPy
