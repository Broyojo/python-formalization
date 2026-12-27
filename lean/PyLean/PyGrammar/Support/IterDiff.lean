import PyLean.PyGrammar.Support.PegDiff
import PyLean.PyGrammar.Support.Iter

/-! Difftest handler for the functions of `Iter.lean`; the stand-ins are those of difftest/pygrammar_support_iter.h. -/

namespace PyLean.PyGrammar.Support

open Lean PyLean PyLean.Diff
open PyLean.PyGrammar.Lexer (utf8Decode translateNewlines)

def encIter (it : Iter) : Json :=
  .arr #[toJson (b2 it.done), encL it.lastLine, toJson it.lastLineno, toJson it.lastEndLineno, toJson it.diff]

/-- The same facts as `raw_dump` in the harness; `text` is the address of the buffer. -/
def encRaw (t : Raw) (text : Int) (enc : List Nat) : Json :=
  let same (x : Int) : Int := if x = 0 then 0 else if x = t.buf then 1 else 2
  .arr #[toJson (b2 (t.cur = t.buf && t.buf = text)), toJson (b2 (t.inp = t.buf)), toJson (t.stop - t.buf), toJson enc, toJson t.decodingState,
    toJson (b2 (t.enc = 0 && t.fp = 0 && t.filename = 0)), toJson (same t.str), toJson (same t.input), toJson t.done, toJson t.lineno, toJson t.col,
    toJson t.startingCol, toJson t.atbol, toJson t.reportWarnings]

def realCodec : Codec := fun enc b =>
  if b = [] then .ok []
  else if enc = ofS "utf-8" then .ok (utf8Decode b)
  else if enc = ofS "latin-1" then .ok b
  else .error (mkExn "LookupError" ("unknown encoding: " ++ strOf enc))

def iterCase (fn : String) (j : Json) : Except String Json := do
  let s ← decTok (← field j "st")
  let a ← field j "args"
  let exc ← match a.getObjVal? "exc" with | .ok v => decExn v | .error _ => pure none
  let ptr (k : String) : Except String (Option Nat) := return (← getOptInt a k).map Int.toNat
  let x := (← intD a "x" 0) ≠ 0
  let y := (← intD a "y" 0) ≠ 0
  let enc ← optL a "enc"
  let it : Iter := { tok := s, done := (← intD a "done" 0) ≠ 0, lastLine := ← optL a "line", lastLineno := ← intD a "last" 0,
                     lastEndLineno := ← intD a "lastEnd" 0, diff := ← intD a "diff" 0 }
  let prog : ProgramText ← match a.getObjVal? "prog" with
    | .error _ => pure fun _ _ => none
    | .ok v => do
      let file : List Nat ← fromJson? (← v.getArrVal? 0)
      let lines : List (List Nat) ← fromJson? (← v.getArrVal? 1)
      pure fun f l => if f = some file && l > 0 then lines[(l - 1).toNat]? else none
  match fn with
  | "readString" | "underflowReadline" =>
    let ret ← field a "ret"
    let v : Except Exn Obj ← match ret.getObjVal? "exc", ret.getObjVal? "bytes", ret.getObjVal? "str" with
      | .ok e, _, _ => (do match ← decExn e with | some e => pure (Except.error e) | none => throw "exc")
      | _, .ok b, _ => (do pure (Except.ok (Obj.bytes (← fromJson? b))))
      | _, _, .ok b => (do pure (Except.ok (Obj.str (← fromJson? b))))
      | _, _, _ => pure (Except.ok Obj.other)
    let poke ← getOptInt a "poke"
    let call : Readline := fun s => (v, { s with lineno := poke.getD s.lineno })
    let e ← field a "ensure"
    let good : Nat ← fromJson? (← e.getArrVal? 0)
    let done : Nat ← fromJson? (← e.getArrVal? 1)
    let ensure : Underflow := fun s => if good = 0 then (false, { s with err := some (mkExn "ValueError" "ensure") }) else (true, { s with done })
    let r := if fn = "readString" then readlineString call realCodec (fun _ _ => true) s
      else underflowReadline call realCodec (fun _ _ => true) ensure s
    return ok (.arr #[toJson (b2 r.1), if r.2.null then .null else toJson (r.2.bytes 0 (r.2.inp + 1))]) (encTok r.2)
  | "fromReadline" =>
    match (fromReadline 3 1000 5 6 enc x y none).1 with
    | none => throw "no memory"
    | some (t, e) => return ok (.arr #[encRaw t 1000 (if t.encoding = 5 then e.getD [] else ofS "NULL"), toJson (b2 (t.underflow = UNDERFLOW_READLINE)),
        toJson (b2 (t.readline = 6))]) (encTok s)
  | "fromUtf8" =>
    match (fromUtf8 (fun s x y => some (translateNewlines s x y)) 2 1000 5 ((← optL a "s").getD []) x y none).1 with
    | none => throw "no memory"
    | some (t, e) => return ok (.arr #[encRaw t 1000 (if t.encoding = 5 then e.encoding else ofS "NULL"),
        toJson (b2 (t.underflow = UNDERFLOW_STRING)), toJson e.source]) (encTok s)
  | "iterNew" =>
    let make : Option (List Nat) → Bool → Bool → Except Exn Tok := fun _ _ _ => match exc with | some e => .error e | none => .ok s
    let probe := match iterNew 2 (fun e x y => .error (mkExn (if x then "1" else "0") (strOf (e.getD (ofS "NULL")) ++ if y then "1" else "0"))) x enc with
      | .error e => Json.arr #[toJson (e.msg.toList.dropLast.map Char.toNat), toJson (if e.mro.headD "" = "1" then 1 else 0 : Nat),
          toJson (if e.msg.endsWith "1" then 1 else 0 : Nat)]
      | .ok _ => .null
    match iterNew 2 make x enc with
    | .error e => return ok (.arr #[.null, probe]) (encTok { s with err := some e })
    | .ok i => return ok (.arr #[.arr #[encIter i, encL i.tok.filename], probe]) (encTok i.tok)
  | "tokenizerError" => let r := tokenizerError prog it; return ok (.arr #[toJson r.1, encIter r.2]) (encTok r.2.tok)
  | "currentLine" =>
    let r := currentLine it (← natD a "p" 0) (← intD a "size" 0) ((← intD a "ch" 1) ≠ 0)
    return ok (.arr #[.arr #[encL r.1, toJson (b2 r.2.1)], encIter r.2.2]) (encTok r.2.2.tok)
  | "colOffsets" =>
    let r := colOffsets it (← ptr "start") (← ptr "stop") (← natD a "p" 0) ((← optL a "text").getD []) ((← intD a "ch" 1) ≠ 0) (← intD a "l" 0)
      (← intD a "el" 0) (← intD a "c0" (-1)) (← intD a "e0" (-1))
    return ok (.arr #[.arr #[toJson r.1, toJson r.2.1], encIter r.2.2]) (encTok r.2.2.tok)
  | "iterNext" =>
    let type ← intD a "type" 0
    let start ← ptr "start"
    let stop ← ptr "stop"
    let r := iterNext (fun t => (type, start, stop, { t with err := exc })) prog it
    let v := match r.1 with
      | none => .null
      | some v => .arr #[toJson v.type, toJson v.str, .arr #[toJson v.lineno, toJson v.col], .arr #[toJson v.endLineno, toJson v.endCol], toJson v.line]
    return ok (.arr #[v, encIter r.2]) (encTok r.2.tok)
  | _ => throw s!"unknown fn {fn}"

def iterHandler : Handler := fun fn j =>
  if fn.startsWith "sup." then
    match iterCase (fn.drop 4).toString j with
    | .error e => if e.startsWith "unknown fn" then handler' fn j else some (.error e)
    | .ok r => some (.ok r)
  else none

end PyLean.PyGrammar.Support
