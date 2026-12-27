import PyLean.PyGrammar.Support.Diff
import PyLean.PyGrammar.Support.Peg

/-! Difftest handler for the functions of `Peg.lean`; the stand-ins are those of difftest/pygrammar_support_peg.h. -/

namespace PyLean.PyGrammar.Support

open Lean PyLean PyLean.Diff

def decPToken (j : Json) : Except String PToken := do
  let i (k : Nat) : Except String Int := do fromJson? (← j.getArrVal? k)
  let o (k : Nat) : Except String (Option Json) := do match ← j.getArrVal? k with | .null => return none | v => return some v
  return { type := ← i 0, bytes := ← (← o 1).mapM fromJson?, level := ← i 2, lineno := ← i 3, col := ← i 4, endLineno := ← i 5,
           endCol := ← i 6, memo := ← fromJson? (← j.getArrVal? 7), metadata := ← (← o 8).mapM fromJson? }

def decParser (j : Json) : Except String Parser := do
  let t ← decTok j
  let toks ← match j.getObjVal? "toks" with | .ok v => (do (← v.getArr?).toList.mapM decPToken) | .error _ => pure []
  let l ← intD j "last" 0
  return {
    tok := { t with typeComments := boolD j "typeComments" false, fpInteractive := boolD j "fpInteractive" false, src := ← optL j "src",
                    srcLen := ← intD j "srcLen" 0, str := ← optL j "str", strLen := ← intD j "strLen" 0 }
    tokens := toks, mark := ← intD j "mark" 0, fill := ← intD j "fill" 0, size := toks.length, nKeywordLists := ← intD j "nKeywordLists" 9
    startRule := 257, parsingStarted := ← intD j "parsingStarted" 0, normalize := boolD j "normalize" false
    startingLineno := ← intD j "startingLineno" 0, startingCol := ← intD j "startingColP" 0, errorIndicator := ← intD j "errorIndicator" 0
    flags := ← natD j "flags" 0, featureVersion := ← intD j "featureVersion" 15, level := ← intD j "levelP" 0
    callInvalid := ← intD j "callInvalid" 0, last := (l, l, l, l) }

def b2 (b : Bool) : Int := if b then 1 else 0
def ints (l : List Int) : Json := toJson l

def encPToken (t : PToken) : Json :=
  .arr #[toJson t.type, encL t.bytes, toJson t.level, toJson t.lineno, toJson t.col, toJson t.endLineno, toJson t.endCol, toJson t.memo,
    encOI (t.metadata.map (↑·))]

def encParser (p : Parser) : Json :=
  .arr #[.arr (p.tokens.map encPToken).toArray, ints [p.mark, p.fill, p.size, p.nKeywordLists, p.startRule, b2 p.hasErrcode, p.parsingStarted],
    ints [b2 p.normalize, p.startingLineno, p.startingCol, p.errorIndicator, p.flags, p.featureVersion, p.typeIgnores.length, p.typeIgnoreSize],
    match p.knownErr with | none => .null | some t => encPToken t,
    ints [p.level, p.callInvalid], ints [p.last.1, p.last.2.1, p.last.2.2.1, p.last.2.2.2],
    ints [b2 p.tok.typeComments, p.tok.iunderflow, b2 p.tok.fpInteractive]]

def getToken (j : Json) : Except String (NewToken × Int × Nat) := do
  let x := (← optL j "text").getD []
  return (⟨← intD j "level" 0, ← intD j "lineno" 0, ← intD j "col" 0, ← intD j "endLineno" 0, ← intD j "endCol" 0, x,
    (← getOptInt j "metadata").map Int.toNat⟩, ← intD j "type" 0, ← natD j "done" 10)

def failing' (m : String) : Fill := fun p => (-1, p.setErr (some (mkExn "ValueError" m)))

/-- `_PyPegen_fill_token` for a file, `Parser/pegen.c:245-293`, when the tokenizer gives `g`. -/
def scriptedFill (g : NewToken × Int × Nat) : Fill := fun p =>
  let p := { p with tok := { p.tok with done := g.2.2 }, parsingStarted := 1 }
  let p := if p.fill = p.size then { p with tokens := p.tokens ++ List.replicate p.size.toNat {}, size := p.size * 2 } else p
  initializeToken reserved (failing' "decode") (failing' "tokenizer") p g.1 g.2.1

def scriptedAt : RaiseAt := fun p l c el ec m =>
  p.setErr (some ⟨syntaxMro, m, some ⟨none, some l, some (c + 1), none, some el, some (ec + 1)⟩⟩)

/-- `PyLong_FromString(s, NULL, 0)` for the text of a number. -/
def realBig : Big := fun s =>
  let v (b : Nat) (ds : List Nat) : Except Exn Int := .ok (digitsValue b ds)
  match s with
  | 48 :: c :: r => if c = 120 || c = 88 then v 16 r else if c = 111 || c = 79 then v 8 r else if c = 98 || c = 66 then v 2 r else v 10 s
  | _ => if s.length > 4300 then .error (mkExn "ValueError" ("Exceeds the limit (4300 digits) for integer string conversion: value has " ++
      toString s.length ++ " digits; use sys.set_int_max_str_digits() to increase the limit")) else v 10 s

/-- Whether `PyLong_FromString` was called shows in the message of a number that it refuses. -/
def usesBig (s : List Nat) : Bool :=
  match parseNumber (F := Unit) (fun _ => .error (mkExn "big" "")) (fun _ _ => .ok ()) s with
  | .error _ => true
  | .ok _ => false

def encNum (big : Bool) : Num (Bool × List Nat) → Json
  | .int v => .arr #["int", toJson (toString v), toJson big]
  | .float x => .arr #["float", toJson x.1, toJson x.2]
  | .imag x => .arr #["imag", toJson x.1, toJson x.2]

/-- `_PyBytes_DecodeEscape2`, for the difftest only. -/
partial def unescape (s : List Nat) : Except Exn (List Nat × Option Nat) :=
  let hexv (c : Nat) := digitValue c
  let isO (c : Nat) := 48 ≤ c && c < 56
  let rec go (i : Nat) (s : List Nat) (acc : List Nat) (bad : Option Nat) : Except Exn (List Nat × Option Nat) :=
    match s with
    | [] => .ok (acc.reverse, bad)
    | 92 :: [] => .error (mkExn "ValueError" "Trailing \\ in string")
    | 92 :: c :: r =>
      if c = 10 then go (i + 2) r acc bad
      else if c = 92 || c = 39 || c = 34 then go (i + 2) r (c :: acc) bad
      else if let some v := [(110, 10), (97, 7), (98, 8), (102, 12), (116, 9), (114, 13), (118, 11)].lookup c then go (i + 2) r (v :: acc) bad
      else if isO c then
        let ds := c :: (r.take 2).takeWhile isO
        let v := digitsValue 8 ds
        go (i + 1 + ds.length) (r.drop (ds.length - 1)) ((v % 256) :: acc) (if v > 255 then bad.or (some (i + 1)) else bad)
      else if c = 120 then
        match r with
        | a :: b :: r' => if hexv a < 16 && hexv b < 16 then go (i + 4) r' ((hexv a * 16 + hexv b) :: acc) bad
          else .error (mkExn "ValueError" ("invalid \\x escape at position " ++ toString i))
        | _ => .error (mkExn "ValueError" ("invalid \\x escape at position " ++ toString i))
      else go (i + 1) (c :: r) (92 :: acc) (bad.or (some (i + 1)))
    | c :: r => go (i + 1) r (c :: acc) bad
  go 0 s [] none

def out (r : Json) (p : Option Parser) (s : Tok) : Json := ok (.arr #[r, match p with | none => .null | some p => encParser p]) (encTok s)

def pegCase (fn : String) (j : Json) : Except String Json := do
  let p ← decParser (← field j "st")
  let a ← field j "args"
  let tok := p.tok.toTok
  let withErr (e : Option Exn) : Tok := { tok with err := e }
  let whole (r : Json) (p : Parser) : Json := out r (some p) p.tok.toTok
  let c ← intD a "c" 0
  let s := (← optL a "s").getD []
  let line := (← optL a "line").getD []
  let exc (k : String) : Except String (Option Exn) := match a.getObjVal? k with | .ok v => decExn v | .error _ => pure none
  let hooks ← match a.getObjVal? "warn" with | .ok v => (do (← v.getArr?).toList.mapM decExn) | .error _ => pure []
  let W : Filter := fun ws _ => (hooks[ws.length]?).join
  let get ← match a.getObjVal? "get" with | .ok g => getToken g | .error _ => pure (default, 0, 10)
  let fill := scriptedFill get
  let raise : Raise := fun p m => p.setErr (some ⟨syntaxMro, m, none⟩)
  let num (s : List Nat) := encNum (usesBig s)
  match fn with
  | "exit" => let r := interactiveExit (if c ≠ 0 then some 0 else none); return out (ints [b2 r.1.isSome, r.2.getD 0]) none tok
  | "offsetLine" => let r := offsetLine line (← natD a "col" 0) (← natD a "stop" 0); return out (toJson r.1) none (withErr r.2)
  | "offsetRaw" => return out (toJson (offsetRaw s (← natD a "col" 0))) none tok
  | "offsetStr" => let r := offsetStr line (← natD a "col" 0); return out (toJson r.1) none (withErr r.2)
  | "flags" => return out (toJson (computeParserFlags ((← getOptInt a "cf").map Int.toNat))) none tok
  | "decodeUtf8" =>
    let t := s.take (← natD a "n" 0)
    let r := decodeUtf8 t
    let n : Int := t.length - r.2.length
    match r.1 with
    | .error e => return out (.arr #[.null, toJson n]) none (withErr (some e))
    | .ok v => return out (.arr #[toJson v, toJson n]) none tok
  | "runString" =>
    let rule ← intD a "rule" 257
    let e ← exc "make"
    let mnull ← intD a "makeNull" 0
    let mk : Make := fun _ => match e with
      | some e => .error (some e)
      | none => if mnull ≠ 0 then .error none else .ok {}
    let re ← exc "run"
    let cf ← getOptInt a "cf"
    let g : Parser := default
    let show' (p : Parser) : Json := .arr #[toJson p.startRule, toJson p.flags, toJson p.featureVersion, toJson (b2 p.hasErrcode),
      toJson p.tok.barry, encL p.tok.filename, encL p.tok.module, toJson (b2 p.tok.typeComments), toJson p.size]
    let run : Parser → Option Json × Option Exn := fun p => (some (show' p), re)
    let r := runParserFromString mk mk 4 g run rule (← optL a "file") (← cf.mapM fun f => return (f.toNat, ← intD a "fv" 0)) (← optL a "module")
    -- which constructor, and with what
    let probe (k : String) : Make := fun b => .error (some (mkExn k (if b then "1" else "0")))
    let q := (runParserFromString (probe "utf8") (probe "string") 4 g run rule none (cf.map fun f => (f.toNat, 0)) none).2.getD default
    return out (.arr #[toJson (b2 (r.1.isSome && r.2.isNone)), toJson (q.mro.headD ""), toJson (if q.msg = "1" then 1 else 0 : Nat),
      r.1.getD .null]) none (withErr r.2)
  | "parserNew" =>
    match parserNew 4 { p with mark := 7, level := 3, normalize := true, knownErr := some {} } p.tok (← intD a "rule" 0) (← natD a "flags" 0)
        (← intD a "fv" 0) (decide (c ≠ 0)) with
    | .error _ => throw "no memory"
    | .ok q => return whole (toJson (0 : Nat)) q
  | "number" => match parseNumber realBig (fun w s => .ok (w, s)) s with
    | .error e => return out .null none (withErr (some e))
    | .ok v => return out (num s v) none tok
  | "keyword" => return whole (toJson (keywordOrName reserved p.nKeywordLists get.1)) { p with tok := { p.tok with done := get.2.2 } }
  | "initToken" =>
    let r := initializeToken reserved (failing' "decode") (failing' "tokenizer") { p with tok := { p.tok with done := get.2.2 } } get.1 get.2.1
    return whole (toJson r.1) r.2
  | "stringToken" => let r := stringToken fill p; return whole (encOI r.1) r.2
  | "forced" =>
    let r := expectForcedResult raise p ((← getOptInt a "c")) (← getStr a "msg")
    return whole (encOI r.1) r.2
  | "identifier" =>
    let nj ← field a "norm"
    let nrm ← match nj.getObjVal? "err", nj.getObjVal? "other" with
      | .ok e, _ => (do match ← decExn e with | some e => pure (Except.error e) | none => throw "err")
      | _, .ok t => (do pure (Except.ok (NormOut.other (← fromJson? t))))
      | _, _ => (do pure (Except.ok (NormOut.str ((← optL nj "str").getD []))))
    let imp ← exc "imp"
    let r := newIdentifier imp (fun _ => nrm) p s
    let imported := !p.normalize && (newIdentifier (some (mkExn "imp" "")) (fun _ => nrm) p s).2.err.any (·.mro.headD "" = "imp")
    let normed := match (newIdentifier imp (fun cs => .error (mkExn "norm" (strOf cs))) p s).2.err with
      | some e => if e.mro.headD "" = "norm" then toJson (e.msg.toList.map Char.toNat) else .null
      | none => .null
    return whole (.arr #[encL r.1, toJson imported, normed]) r.2
  | "numberToken" =>
    let r := numberToken fill raise scriptedAt realBig (fun w s => .ok (w, s)) p
    let i := (expectToken fill p 2)
    let txt := ((i.2.token (i.1.getD 0)).bytes.getD [])
    return whole (match r.1 with
      | none => .null
      | some n => .arr #[num txt n.value, .null, toJson n.lineno, toJson n.col, toJson n.endLineno, toJson n.endCol]) r.2
  | "badSingle" => return whole (toJson (b2 (badSingleStatement p))) p
  | "reset" => return whole (toJson (0 : Nat)) (resetForErrorPass p)
  | "endOfSource" => return whole (toJson (b2 (isEndOfSource p))) p
  | "overflow" => return whole (toJson (0 : Nat)) (stackOverflow p)
  | "errorLine" => return whole (toJson (errorLine p (← intD a "lineno" 0))) p
  | "warnEscape" =>
    let i ← natD a "i" 0
    let r := warnEscape W scriptedAt p (s.take i) (s.drop i) (p.token 0)
    return whole (toJson r.1) r.2
  | "bytesEscapes" =>
    let r := decodeBytesEscapes unescape W scriptedAt p s (p.token 0)
    return whole (encL r.1) r.2
  | _ => throw s!"unknown fn {fn}"

def handler' : Handler := fun fn j =>
  if fn.startsWith "sup." then
    let n := (fn.drop 4).toString
    some (match pegCase n j with
      | .error e => if e.startsWith "unknown fn" then tokCase n j else .error e
      | .ok r => .ok r)
  else none

end PyLean.PyGrammar.Support
