import PyLean.DiffCore
import PyLean.PyGrammar.Support.StateLaw

/-! Difftest handler: `fn` starts with `sup.`. The driver is difftest/pygrammar_support_diff.py. -/

namespace PyLean.PyGrammar.Support

open Lean PyLean PyLean.Diff

def optL (j : Json) (k : String) : Except String (Option (List Nat)) :=
  match j.getObjVal? k with
  | .ok .null | .error _ => .ok none
  | .ok v => some <$> fromJson? v

def intD (j : Json) (k : String) (d : Int) : Except String Int := return (← getOptInt j k).getD d
def natD (j : Json) (k : String) (d : Nat) : Except String Nat := return ((← getOptInt j k).map Int.toNat).getD d
def boolD (j : Json) (k : String) (d : Bool) : Bool := match j.getObjVal? k with | .ok (.bool b) => b | _ => d

def decTok (j : Json) : Except String Tok := do
  return {
    mem := (← optL j "mem").getD [], buf := ← natD j "buf" 0, cur := ← natD j "cur" 0, inp := ← natD j "inp" 0,
    null := boolD j "null" false, start := (← getOptInt j "start").map Int.toNat, done := ← natD j "done" 10,
    lineno := ← intD j "lineno" 0, firstLineno := ← intD j "firstLineno" 0, startingCol := ← intD j "startingCol" (-1),
    col := ← intD j "col" (-1), level := ← intD j "level" 0, lineStart := ← natD j "lineStart" 0,
    multiLineStart := ← natD j "multiLineStart" 0, decodingErred := boolD j "decodingErred" false, decState := ← natD j "decState" 0,
    encoding := ← optL j "encoding", enc := ← optL j "enc", contLine := boolD j "contLine" false, extra := boolD j "extra" false,
    implicitNewline := boolD j "implicitNewline" false, reportWarnings := boolD j "reportWarnings" true,
    modeIndex := ← natD j "modeIndex" 0, filename := ← optL j "filename", module := ← optL j "module" }

def encL : Option (List Nat) → Json
  | none => .null
  | some l => toJson l

def encOI : Option Int → Json
  | none => .null
  | some l => toJson l

def encExn (e : Exn) : Json :=
  .arr #[toJson (e.mro.headD ""), toJson e.msg, match e.loc with
    | none => .null
    | some l => .arr #[encL l.file, encOI l.line, encOI l.col, encL l.text, encOI l.endLine, encOI l.endCol]]

def encTok (s : Tok) : Json :=
  let n (x : Nat) := toJson x
  .arr #[n s.buf, n s.cur, n s.inp, toJson s.null, encOI (s.start.map (↑·)), n s.done, toJson s.lineno, toJson s.firstLineno,
    toJson s.startingCol, toJson s.col, toJson s.level, n s.lineStart, n s.multiLineStart, toJson s.decodingErred, n s.decState,
    encL s.encoding, encL s.enc, toJson s.contLine, toJson s.extra, toJson s.implicitNewline, toJson s.reportWarnings, n s.modeIndex,
    match s.err with | none => .null | some e => encExn e,
    .arr (s.warns.reverse.map fun w => Json.arr #[toJson w.cat, toJson w.msg, encL w.file, toJson w.line, encL w.module]).toArray]

/-- The scripted `tok->underflow` of the harness: step `lineno - step0`, a tuple `(rc, bytes, done, move)`. -/
def scripted (step0 : Int) (script : List (Nat × List Nat × Nat × Nat)) : Underflow := fun s =>
  let i := s.lineno - step0
  let s := { s with lineno := s.lineno + 1 }
  match if i < 0 then none else script[i.toNat]? with
  | none => (false, { s with done := 11 })
  | some (rc, b, done, move) =>
    if rc = 0 then (false, { s with done })
    else
      let mem := (s.mem ++ List.replicate (s.inp - s.mem.length) 0).take s.inp ++ b ++ s.mem.drop (s.inp + b.length)
      (true, { s with mem, buf := if move ≠ 0 then s.cur else s.buf, inp := s.inp + b.length, col := 0 })

def decExn (j : Json) : Except String (Option Exn) :=
  match j with
  | .null => .ok none
  | _ => do
    let mro : List String ← fromJson? (← field j "mro")
    return some ⟨mro, ← getStr j "msg", none⟩

def ok (r s : Json) : Json := Json.mkObj [("ok", .arr #[r, s])]
def fatal : R (Json × Tok) → Json
  | .ok (r, s) => ok r (encTok s)
  | .error m => Json.mkObj [("ok", toJson m)]

def tokCase (fn : String) (j : Json) : Except String Json := do
  let s ← decTok (← field j "st")
  let a ← field j "args"
  let script : List (Nat × List Nat × Nat × Nat) ← match (← field j "st").getObjVal? "script" with
    | .ok v => (← v.getArr?).toList.mapM fun t => return (← fromJson? (← t.getArrVal? 0), ← fromJson? (← t.getArrVal? 1),
        ← fromJson? (← t.getArrVal? 2), ← fromJson? (← t.getArrVal? 3))
    | .error _ => pure []
  let U := scripted s.lineno script
  let hooks ← match a.getObjVal? "warn" with | .ok v => (do (← v.getArr?).toList.mapM decExn) | .error _ => pure []
  let W : Filter := fun ws _ => (hooks[ws.length]?).join
  let c ← intD a "c" 0
  let msg := match a.getObjVal? "msg" with | .ok (.str m) => m | _ => ""
  let p ← natD a "p" 0
  let n ← natD a "n" 0
  let b (r : R (Bool × Tok)) := fatal (r.map fun r => (toJson (if r.1 then 1 else 0 : Nat), r.2))
  let i (r : R (Int × Tok)) := fatal (r.map fun r => (toJson r.1, r.2))
  let ptr (k : String) : Except String (Option Nat) := return (← getOptInt a k).map Int.toNat
  match fn with
  | "containsNull" => return b (.ok (containsNull s p n, s))
  | "nextc" => return i (.ok (nextc U s))
  | "backup" => return i ((backup s c).map fun s => (0, s))
  | "lookahead" => return b (lookahead U s ((← optL a "test").getD []))
  | "verifyEnd" => return b (verifyEnd U W s c msg)
  | "verifyIdentifier" => return b (.ok (verifyIdentifier s))
  | "decimalTail" => match decimalTail U 300 s with
    | none => throw "fuel"
    | some r => return i r
  | "continuationLine" => return i (continuationLine U s)
  | "syntaxerror" => return i (.ok (syntaxerror s msg))
  | "syntaxerrorKnown" => return i (.ok (syntaxerrorKnown s (← intD a "col" 0) (← intD a "ecol" 0) msg))
  | "indenterror" => return i (.ok (indenterror s))
  | "warnInvalidEscape" => return i (.ok (warnInvalidEscape W s c))
  | "parserWarn" => return i (.ok (parserWarn W s (← getStr a "cat") msg))
  | "normalName" => return ok (toJson (getNormalName s.mem)) (encTok s)
  | "codingSpec" => return ok (encL (getCodingSpec s p n)) (encTok s)
  | "checkCodingSpec" =>
    let rc ← intD a "rc" 1
    let e ← match a.getObjVal? "exc" with | .ok v => decExn v | .error _ => pure none
    return b (.ok (checkCodingSpec (fun s cs => (rc ≠ 0, { s with enc := some cs, err := e.or s.err })) s p n))
  | "tokenSetup" | "typeCommentSetup" =>
    let t : CToken := ⟨7, 7, 7, 7, 7, some 0, some 0, some 0⟩
    let t := if (← intD a "init" 0) ≠ 0 then tokenInit t else t
    let ty ← intD a "type" 0
    let pa ← ptr "a"
    let pb ← ptr "b"
    let col ← intD a "col" 0
    let ecol ← intD a "ecol" 0
    let r := if fn == "tokenSetup" then tokenSetup s t ty pa pb else typeCommentSetup s t ty col ecol pa pb
    let q (x : Option Nat) := encOI (x.map (↑·))
    return ok (.arr #[toJson r.2.level, toJson r.2.lineno, toJson r.2.col, toJson r.2.endLineno, toJson r.2.endCol, q r.2.start,
      q r.2.stop, toJson (if r.2.metadata.isSome then 1 else 0 : Nat)]) (encTok s)
  | "tokNew" => match (tokNew true none).1 with
    | none => throw "no memory"
    | some t =>
      let k := c.toNat
      let mode (m : RawMode) := [m.kind, m.quote, m.quoteSize, m.raw, m.inDebug, m.lastExprStart]
      return ok (toJson ([t.buf, t.cur, t.inp, t.fpInteractive, t.interactiveSrcStart, t.interactiveSrcEnd, t.stop, t.start, t.done, t.fp,
        t.tabsize, t.indent, t.indstack 0, t.indstack 99, t.atbol, t.pendin, t.prompt, t.nextprompt, t.lineno, t.firstLineno, t.startingCol,
        t.col, t.level, t.parenstack k, t.parenlinenostack k, t.parencolstack k, t.filename, t.module, t.altindstack 0, t.altindstack 1,
        t.decodingState, t.decodingErred, t.encoding, t.contLine, t.lineStart, t.multiLineStart, t.decodingReadline, t.decodingBuffer,
        t.readline, t.enc, t.str, t.input, t.typeComments, t.interactiveUnderflow, t.underflow, t.reportWarnings] ++
        mode (t.modeStack 0) ++ mode (t.modeStack k) ++ [t.modeIndex, t.extraTokens, t.commentNewline, t.implicitNewline, t.barryAsBdfl]))
        (encTok s)
  | _ => throw s!"unknown fn {fn}"

def handler : Handler := fun fn j =>
  if fn.startsWith "sup." then some (tokCase (fn.drop 4).toString j) else none

end PyLean.PyGrammar.Support
