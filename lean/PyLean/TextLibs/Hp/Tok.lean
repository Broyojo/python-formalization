import PyLean.TextLibs.Hp.ParserOnly

/-!
`HTMLParser` as a function from a text to its pieces, each with what is reported for it. The pieces, in order, are the text (`TokLaw.lean`), so every
character is in one of them. That the parser of Parser.lean, with handlers that only record, is this function is proved in `TokRun.lean`.

All positions are relative to the piece: nothing before it matters.
-/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

/-- What a handler is called with. -/
inductive Ev where
  | starttag (tag : T) (attrs : Attrs)
  | startendtag (tag : T) (attrs : Attrs)
  | endtag (tag : T)
  | data (t : T)
  | charref (t : T)
  | entityref (t : T)
  | comment (t : T)
  | decl (t : T)
  | pi (t : T)
  | unknown (t : T)
  deriving Repr, DecidableEq, Inhabited

/-- `convert_charrefs`, `scripting`, and whether CDATA sections are supported. -/
structure Cfg where
  convert : Bool := true
  scripting : Bool := false
  support : Bool := true
  deriving Repr, DecidableEq

/-- `interesting`, `cdata_elem` and `_escapable`. -/
structure Md where
  int : Interest := .normal
  elem : Option T := none
  esc : Bool := true
  deriving Repr, DecidableEq, Inhabited
def Md.on (m : Md) : Bool := match m.elem with
  | none | some [] => false
  | _ => true

/-- A piece of the text, and the calls that it makes. -/
structure Seg where
  text : T
  evs : List Ev
  deriving Repr, DecidableEq, Inhabited

/-- The construct at the beginning of a text: not finished; an exception; or so many characters, with the calls and the mode after them. -/
inductive Tok where
  | wait
  | fail (e : PyExc)
  | eat (k : Nat) (evs : List Ev) (md : Md)
  deriving Repr, DecidableEq, Inhabited

/-- The mode after a start tag. -/
def modeAfter (C : Cfg) (tag : T) (md : Md) : Md :=
  let e := lower tag
  let set (esc : Bool) : Md := ⟨if e = cs "plaintext" then .eof else if esc = true ∧ C.convert = false then .ampClose e else .close e, some e, esc⟩
  if tag ∈ ["script", "style", "xmp", "iframe", "noembed", "noframes"].map cs ∨ (C.scripting = true ∧ tag = cs "noscript") ∨ tag = cs "plaintext" then set false
  else if tag ∈ ["textarea", "title"].map cs then set true else md

/-- The end of the tag whose name begins at `c`, if it is whole. -/
def tagEnd (t : T) (c : Nat) : Option Nat := match rmatch locatetagendRx t c with
  | none => none
  | some m => if at? t (m.stop - 1) = some 62 then some m.stop else none

def startTok (C : Cfg) (md : Md) (t : T) : Tok := match tagEnd t 1, rmatch tagfindRx t 1 with
  | some e, some m => match attrLoop t e (t.length + 1) m.stop [] with
    | .error x => .fail x
    | .ok (k, attrs) =>
      let tag := lower ((m.group 1).getD [])
      let fin := strip (sl t k e)
      if fin = cs ">" then .eat e [.starttag tag attrs] (modeAfter C tag md)
      else if fin = cs "/>" then .eat e [.startendtag tag attrs] md
      else .eat e [.data (sl t 0 e)] md
  | _, _ => .wait

/-- Up to `p`, from `a` on, what stands between being for `ev`. -/
def upTo (md : Md) (t p : T) (a b : Nat) (ev : T → Ev) : Tok :=
  if find t p b < 0 then .wait else .eat ((find t p b).toNat + p.length) [ev (sl t a (find t p b))] md

def endTok (md : Md) (t : T) : Tok :=
  if find t [62] 2 < 0 then .wait
  else if (rmatch endtagopenRx t 0).isSome then match tagEnd t 2, rmatch tagfindRx t 2 with
    | some e, some m => .eat e [.endtag (lower ((m.group 1).getD []))] {}
    | _, _ => .wait
  else if sl t 2 3 = cs ">" then .eat 3 [] md
  else upTo md t [62] 2 2 .comment

def commentTok (md : Md) (t : T) : Tok := match (rmatch commentabruptcloseRx t 4).orElse fun _ => rsearch commentcloseRx' t 4 with
  | none => .wait
  | some m => .eat m.stop [.comment (sl t 4 m.start)] md

def piTok (md : Md) (t : T) : Tok := match rsearch picloseRx t 2 with
  | none => .wait
  | some m => .eat m.stop [.pi (sl t 2 m.start)] md

def declTok (C : Cfg) (md : Md) (t : T) : Tok :=
  if sl t 0 9 = cs "<![CDATA[" ∧ C.support = true then upTo md t (cs "]]>") 3 9 .unknown
  else if lower (sl t 0 9) = cs "<!doctype" then upTo md t [62] 2 9 .decl
  else upTo md t [62] 2 2 .comment

/-- What the end of the input makes of a construct that is not finished. -/
def unfinished (C : Cfg) (t : T) : List Ev :=
  if (rmatch starttagopenRx t 0).isSome then []
  else if startsAt t (cs "</") 0 then if t.length = 2 then [.data t] else if (rmatch endtagopenRx t 0).isSome then [] else [.comment (t.drop 2)]
  else if startsAt t (cs "<!--") 0 then [.comment (sl t 4 (commentEnd t 0))]
  else if startsAt t (cs "<![CDATA[") 0 = true ∧ C.support = true then [.unknown (t.drop 3)]
  else if lower (sl t 0 9) = cs "<!doctype" then [.decl (t.drop 2)]
  else if startsAt t (cs "<!") 0 then [.comment (t.drop 2)]
  else [.pi (t.drop 2)]

/-- `<`: the kind of construct, `none` if the character begins none. -/
def openTok (C : Cfg) (md : Md) (t : T) : Option Tok :=
  if (rmatch starttagopenRx t 0).isSome then some (startTok C md t)
  else if startsAt t (cs "</") 0 then some (endTok md t)
  else if startsAt t (cs "<!--") 0 then some (commentTok md t)
  else if startsAt t (cs "<?") 0 then some (piTok md t)
  else if startsAt t (cs "<!") 0 then some (declTok C md t)
  else none

def markTok (C : Cfg) (e : Bool) (md : Md) (t : T) : Tok := match openTok C md t with
  | some .wait => if e then .eat t.length (unfinished C t) md else .wait
  | some x => x
  | none => if 1 < t.length ∨ e = true then .eat 1 [.data (cs "<")] md else .wait

def charTok (e : Bool) (md : Md) (t : T) : Tok := match rmatch charrefRx t 0 with
  | some m => .eat (semiEnd t m.stop).toNat [.charref (sl (sl t 0 m.stop) 2 (-1))] md
  | none =>
    if (rmatch incompleteCharrefRx t 0).isSome then if e then .eat t.length [.charref (t.drop 2)] md else .wait
    else if 3 < t.length then .eat 2 [.data (cs "&#")] md else .wait

def entTok (e : Bool) (md : Md) (t : T) : Tok := match rmatch entityrefRx t 0 with
  | some m => .eat (semiEnd t m.stop).toNat [.entityref ((m.group 1).getD [])] md
  | none =>
    if (rmatch incompleteRx t 0).isSome then if e then .eat t.length [.entityref (t.drop 1)] md else .wait
    else if 1 < t.length then .eat 1 [.data (cs "&")] md else .wait

/-- What stands where the data ends. -/
def thing (C : Cfg) (e : Bool) (md : Md) (t : T) : Tok :=
  if startsAt t (cs "<") 0 then markTok C e md t
  else if startsAt t (cs "&#") 0 then charTok e md t
  else if startsAt t (cs "&") 0 then entTok e md t
  else .fail (.assertionError "interesting.search() lied")

/-- `dataEnd` for these settings, from the beginning of the text. -/
def dataLen (C : Cfg) (md : Md) (t : T) : Option Nat :=
  (dataEnd (U := Unit) t { convert := C.convert, interesting := md.int, cdataElem := md.elem, u := () } 0).map Int.toNat

/-- A piece of data. Its references are replaced if `convert_charrefs` and the mode allow it. -/
def dataSeg (C : Cfg) (md : Md) (t : T) : Py Seg :=
  if C.convert = true ∧ md.esc = true then (Html.unescape t).map fun u => ⟨t, [.data u]⟩ else .ok ⟨t, [.data t]⟩

/-- One pass of the loop: data, if there is any, and what stands behind it, if there is something. The pieces, the mode, the text that is left, and
whether to go on. -/
def pass (C : Cfg) (e : Bool) (md : Md) (t : T) : Py (List Seg × Md × T × Bool) := match dataLen C md t with
  | none => .ok ([], md, t, false)
  | some j => match (if j = 0 then .ok [] else (dataSeg C md (t.take j)).map fun d => [d] : Py (List Seg)) with
    | .error x => .error x
    | .ok d =>
      if t.drop j = [] then .ok (d, md, [], false)
      else match thing C e md (t.drop j) with
        | .wait => .ok (d, md, t.drop j, false)
        | .fail x => .error x
        | .eat k evs md' => .ok (d ++ [⟨(t.drop j).take k, evs⟩], md', (t.drop j).drop k, true)

/-- Passes until one ends the loop, or the text is at its end. -/
def passes (C : Cfg) (e : Bool) : Nat → Md → T → Py (List Seg × Md × T)
  | 0, _, _ => .error .modelFuel
  | n + 1, md, t =>
    if t = [] then .ok ([], md, [])
    else match pass C e md t with
      | .error x => .error x
      | .ok (segs, md', r, false) => .ok (segs, md', r)
      | .ok (segs, md', r, true) => match passes C e n md' r with
        | .error x => .error x
        | .ok (segs', q) => .ok (segs ++ segs', q)

/-- `goahead(end)`: at the end of the input what is left is data. -/
def go (C : Cfg) (e : Bool) (md : Md) (t : T) : Py (List Seg × Md × T) := match passes C e (t.length + 1) md t with
  | .error x => .error x
  | .ok (segs, md, r) =>
    if e = true ∧ r ≠ [] then match dataSeg C md r with
      | .error x => .error x
      | .ok d => .ok (segs ++ [d], md, [])
    else .ok (segs, md, r)

/-- The parser between two calls: the mode, `rawdata`, `_pending` and `_parse_threshold`. -/
structure Q where
  md : Md := {}
  raw : T := []
  pend : T := []
  thr : Nat := 1
  deriving Repr, DecidableEq, Inhabited

def feedQ (C : Cfg) (q : Q) (d : T) : Py (List Seg × Q) :=
  if (q.pend ++ d).length < q.thr then .ok ([], { q with pend := q.pend ++ d })
  else match go C false q.md (q.raw ++ q.pend ++ d) with
    | .error x => .error x
    | .ok (segs, md, r) => .ok (segs, ⟨md, r, [], if r.length < (q.raw ++ q.pend ++ d).length then 1 else r.length⟩)
def closeQ (C : Cfg) (q : Q) : Py (List Seg) := (go C true q.md (q.raw ++ q.pend)).map (·.1)

/-- The pieces of all the texts of a list, fed one after another, and then `close`. -/
def feedAll (C : Cfg) : Q → List T → Py (List Seg)
  | q, [] => closeQ C q
  | q, d :: ds => match feedQ C q d with
    | .error x => .error x
    | .ok (segs, q) => (feedAll C q ds).map (segs ++ ·)

/-- Line and column behind a text: one more than its newlines, and the characters after the last one. -/
def posOf (t : T) : Int × Int := (1 + t.count 10, (t.reverse.takeWhile (· != 10)).length)

/-- The calls with the position of the parser at each: that of the beginning of the piece. -/
def calls : T → List Seg → List ((Int × Int) × Ev)
  | _, [] => []
  | done, s :: r => s.evs.map (posOf done, ·) ++ calls (done ++ s.text) r

end PyLean.TextLibs.Hp
