import PyLean.TextLibs.Hp.MarkupSpec

/-!
What the bodies of Lib/html/parser.py do, on every path, for every text, every position and any methods of `self`.
-/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

section
variable {U : Type}

/-! ### Attribute values -/

/-- `s` is `''`, or its first characters are a match of `p`, which `f` replaces, or its first character stands for itself; then the rest. The first
exception of `f` is the outcome. -/
def SubSteps (p : Rx) (f : T → Py T) (g : T → Py T) : Prop :=
  g [] = .ok [] ∧ ∀ c r, g (c :: r) = match rmatch p (c :: r) 0 with
    | some m => (f ((c :: r).take m.stop)).bind fun a => (g ((c :: r).drop (max m.stop 1))).map (a ++ ·)
    | none => (g r).map (c :: ·)

/-- What an attribute value gives for one reference: `html.unescape` of it if it is numeric, or if it does not end in `=` and is in the table
`html5` without its `&`; else the reference as it stands. -/
def attrRef (ref : T) : Py T :=
  if (cs "&#").isPrefixOf ref = true ∨ (ref.getLast? ≠ some 61 ∧ (Html.html5.lookup (ref.drop 1)).isSome = true) then Html.unescape ref else .ok ref

/-- The value of an attribute from groups 2 and 3 of a match: None without an `=`; else group 3 without its quotes and with its references replaced. -/
def attrValue (rest val : Option T) : Py (Option T) :=
  if rest.getD [] = [] then .ok none
  else (unescapeAttrvalue (unquote (val.getD []))).map some

/-- From `k` and the attributes so far: one more for every match of the pattern, each where the one before ended, up to `endpos`; it ends where
none matches. -/
inductive AttrRun (raw : T) (endpos : Int) : Int → Attrs → Py (Int × Attrs) → Prop
  | past {k a} : ¬k < endpos → AttrRun raw endpos k a (.ok (k, a))
  | stop {k a} : k < endpos → rmatch attrfindRx raw k = none → AttrRun raw endpos k a (.ok (k, a))
  | err {k a m e} : k < endpos → rmatch attrfindRx raw k = some m → attrValue (m.group 2) (m.group 3) = .error e → AttrRun raw endpos k a (.error e)
  | more {k a m v r} : k < endpos → rmatch attrfindRx raw k = some m → attrValue (m.group 2) (m.group 3) = .ok v →
      AttrRun raw endpos m.stop (a ++ [(lower ((m.group 1).getD []), v)]) r → AttrRun raw endpos k a r

/-! ### The state -/

/-- A new parser: no text, position (1, 0), no mode, and the attributes that `convert`, `scripting` and what a subclass has beside them keep. -/
def fresh (s : PS U) : PS U :=
  { s with rawdata := [], lasttag := cs "???", interesting := .normal, cdataElem := none, supportCdata := true, escapable := true, pending := [],
           pendingLen := 0, threshold := 1, lineno := 1, offset := 0 }

def InitSteps (S : Meths U) (a : Bool × Bool) (s : PS U) (R : Res U Unit) : Prop := R = S.reset { s with convert := a.1, scripting := a.2 }

/-- With fewer characters waiting, the new ones included, than the threshold, the text is only kept. Else all that waited and the new text go to
`rawdata`, and `goahead(0)` runs; the threshold is 1 if it shortened `rawdata`, else the length of `rawdata`. -/
def FeedSteps (S : Meths U) (data : T) (s : PS U) (R : Res U Unit) : Prop :=
  if s.pendingLen + data.length < s.threshold then Ret R () { s with pendingLen := s.pendingLen + data.length, pending := s.pending ++ [data] }
  else
    let raw := s.rawdata ++ s.pending.flatten ++ data
    Then (S.goahead false { s with rawdata := raw, pending := [], pendingLen := 0 }) R fun _ s =>
      Ret R () { s with threshold := if s.rawdata.length < raw.length then 1 else s.rawdata.length }

/-- What waited goes to `rawdata`, and `goahead(1)` runs. -/
def CloseSteps (S : Meths U) (_ : Unit) (s : PS U) (R : Res U Unit) : Prop :=
  R = S.goahead true (if s.pending = [] then s else { s with rawdata := s.rawdata ++ s.pending.flatten, pending := [], pendingLen := 0 })

/-- The element whose end tag ends the mode, in lower case. `plaintext` never ends. Where references are not converted and are allowed, a `&` is of
interest too. -/
def SetCdataSteps (a : T × Bool) (s : PS U) (R : Res U Unit) : Prop :=
  let e := lower a.1
  Ret R () { s with cdataElem := some e, escapable := a.2,
                    interesting := if e = cs "plaintext" then .eof else if a.2 = true ∧ s.convert = false then .ampClose e else .close e }
def ClearCdataSteps (_ : Unit) (s : PS U) (R : Res U Unit) : Prop := Ret R () { s with interesting := .normal, cdataElem := none, escapable := true }
def SupportSteps (b : Bool) (s : PS U) (R : Res U Unit) : Prop := Ret R () { s with supportCdata := b }

/-! ### `goahead` -/

/-- Where the data from `i` on ends; `none`: wait. References being converted and outside of the raw modes: at the next `<`. Without one, at the
end, but not if a `&` stands within the last 34 characters with neither white space nor `;` after it. Otherwise: where `self.interesting` is found,
else at the end, but wait in a raw mode. -/
def dataEnd (raw : T) (s : PS U) (i : Int) : Option Int :=
  let n : Int := raw.length
  if s.convert = true ∧ cdataOn s = false then
    if find raw [60] i < 0 then match rfind raw 38 (max i (n - 34)) n with
      | none => some n
      | some amp => if (rsearch (.set fun c => sp c || c == 59) raw amp).isSome then some n else none
    else some (find raw [60] i)
  else match rsearch s.interesting.rx raw i with
    | some m => some m.start
    | none => if cdataOn s then none else some n

/-- `handle_data(t)`, with the references of `t` replaced if `convert_charrefs` and the mode allow it. -/
def Data (S : Meths U) (t : T) (R : Res U Unit) (s : PS U) (k : PS U → Prop) : Prop :=
  if s.convert = true ∧ s.escapable = true then match Html.unescape t with
    | .error e => Err R e s
    | .ok t => Then (S.handleData t s) R fun _ s => k s
  else Then (S.handleData t s) R fun _ s => k s

/-- At the end of the input a construct that is not finished: a tag is dropped without a call; `</` alone is data; a comment, a CDATA section, a doctype,
a processing instruction and any other `<!` or `</` go to their handler with all the text that is left, a comment without a `--!`, `--` or `-` at the end. -/
def Unfinished (S : Meths U) (raw : T) (i : Int) (R : Res U Unit) (s : PS U) (k : PS U → Prop) : Prop :=
  let call (m : M U Unit) : Prop := Then (m s) R fun _ s => k s
  if (rmatch starttagopenRx raw i).isSome then k s
  else if startsAt raw (cs "</") i then
    if i + 2 = raw.length then call (S.handleData (cs "</"))
    else if (rmatch endtagopenRx raw i).isSome then k s
    else call (S.handleComment (slFrom raw (i + 2)))
  else if startsAt raw (cs "<!--") i then call (S.handleComment (sl raw (i + 4) (commentEnd raw i)))
  else if startsAt raw (cs "<![CDATA[") i = true ∧ s.supportCdata = true then call (S.unknownDecl (slFrom raw (i + 3)))
  else if lower (sl raw i (i + 9)) = cs "<!doctype" then call (S.handleDecl (slFrom raw (i + 2)))
  else if startsAt raw (cs "<!") i then call (S.handleComment (slFrom raw (i + 2)))
  else if startsAt raw (cs "<?") i then call (S.handlePi (slFrom raw (i + 2)))
  else Assert R "we should not get here!" s

/-- The method for the construct that begins at `i`, `none` if a `<` is only a character. -/
def construct (S : Meths U) (raw : T) (i : Int) : Option (M U Int) :=
  if (rmatch starttagopenRx raw i).isSome then some (S.parseStarttag i)
  else if startsAt raw (cs "</") i then some (S.parseEndtag i)
  else if startsAt raw (cs "<!--") i then some (S.parseComment i true)
  else if startsAt raw (cs "<?") i then some (S.parsePi i)
  else if startsAt raw (cs "<!") i then some (S.parseHtmlDeclaration i)
  else none

/-- The position moves from `i` to `k`. -/
def Move (S : Meths U) (i k : Int) (R : Res U Unit) (s : PS U) (next : Int → PS U → Prop) : Prop := Then (S.updatepos i k s) R next

/-- A `<` at `i`. Its method gives the end of the construct; the position moves there. A negative one is a construct that is not finished: wait, or at
the end of the input `Unfinished` and move to the end of the text. A `<` that begins nothing is data, but wait for more if it is the last character. -/
def GaMarkup (S : Meths U) (raw : T) (end_ : Bool) (R : Res U Unit) (i : Int) (s : PS U) (again done : Int → PS U → Prop) : Prop :=
  let n : Int := raw.length
  let after (k : Int) (s : PS U) : Prop :=
    if k < 0 then if end_ then Unfinished S raw i R s fun s => Move S i n R s again else done i s else Move S i k R s again
  match construct S raw i with
  | some m => Then (m s) R after
  | none => if i + 1 < n ∨ end_ = true then Then (S.handleData (cs "<") s) R fun _ s => after (i + 1) s else done i s

/-- `&#` at `i`. A whole reference with one more character: its digits, with the `x`, go to `handle_charref`, and the position moves over it and a `;`.
One that may go on: wait, or at the end of the input ALL the text after `&#` goes to `handle_charref`. No reference: the two characters are data
if at least two more follow. -/
def GaCharref (S : Meths U) (raw : T) (end_ : Bool) (R : Res U Unit) (i : Int) (s : PS U) (again done : Int → PS U → Prop) : Prop :=
  let n : Int := raw.length
  match rmatch charrefRx raw i with
  | some m => Then (S.handleCharref (sl (sl raw m.start m.stop) 2 (-1)) s) R fun _ s => Move S i (semiEnd raw m.stop) R s again
  | none =>
    if (rmatch incompleteCharrefRx raw i).isSome then
      if end_ then Then (S.handleCharref (slFrom raw (i + 2)) s) R fun _ s => Move S i n R s done else done i s
    else if i + 3 < n then Then (S.handleData (cs "&#") s) R fun _ s => Move S i (i + 2) R s again
    else done i s

/-- Another `&` at `i`: the same with a name and `handle_entityref`; the `&` alone is data if at least one more character follows. -/
def GaEntityref (S : Meths U) (raw : T) (end_ : Bool) (R : Res U Unit) (i : Int) (s : PS U) (again done : Int → PS U → Prop) : Prop :=
  let n : Int := raw.length
  match rmatch entityrefRx raw i with
  | some m => Then (S.handleEntityref ((m.group 1).getD []) s) R fun _ s => Move S i (semiEnd raw m.stop) R s again
  | none =>
    if (rmatch incompleteRx raw i).isSome then
      if end_ then Then (S.handleEntityref (slFrom raw (i + 1)) s) R fun _ s => Move S i n R s done else done i s
    else if i + 1 < n then Then (S.handleData (cs "&") s) R fun _ s => Move S i (i + 1) R s again
    else done i s

/-- A pass of the loop: the data up to the next thing of interest, then that thing. The position moves over each after its handler has returned. -/
def GaPass (S : Meths U) (raw : T) (end_ : Bool) (R : Res U Unit) (i : Int) (s : PS U) (again done : Int → PS U → Prop) : Prop :=
  let n : Int := raw.length
  if i < n then match dataEnd raw s i with
    | none => done i s
    | some j =>
      let thing (s : PS U) : Prop := Move S i j R s fun i s =>
        if i = n then done i s
        else if startsAt raw (cs "<") i then GaMarkup S raw end_ R i s again done
        else if startsAt raw (cs "&#") i then GaCharref S raw end_ R i s again done
        else if startsAt raw (cs "&") i then GaEntityref S raw end_ R i s again done
        else Assert R "interesting.search() lied" s
      if i < j then Data S (sl raw i j) R s thing else thing s
  else done i s

/-- Passes from 0 on; `end`: what is left is data. `rawdata` is then the text from the last position on. -/
def GoaheadSteps (S : Meths U) (fuel : Nat) (end_ : Bool) (s : PS U) (R : Res U Unit) : Prop :=
  let raw := s.rawdata
  let n : Int := raw.length
  let rest (i : Int) (s : PS U) : Prop := Ret R () { s with rawdata := slFrom raw i }
  LoopThen (GaPass S raw end_ R) R (fun i s =>
    if end_ = true ∧ i < n then Data S (sl raw i n) R s fun s => Then (S.updatepos i n s) R rest else rest i s) fuel 0 s

/-! ### The constructs -/

/-- `<!--` is left to `parse_comment`. A CDATA section, if they are supported, goes up to the first `]]>`, and a doctype, in any case of letters, up to
the first `>`: `-1` without it, else the handler gets what stands between, `[CDATA[` included. Anything else is a bogus comment. -/
def HtmlDeclSteps (S : Meths U) (i : Int) (s : PS U) (R : Res U Int) : Prop :=
  let raw := s.rawdata
  let upTo (p : T) (a : Int) (h : T → M U Unit) (b : Int) : Prop :=
    if find raw p b < 0 then Ret R (-1) s else Then (h (sl raw a (find raw p b)) s) R fun _ s => Ret R (find raw p b + p.length) s
  if sl raw i (i + 2) ≠ cs "<!" then Assert R "unexpected call to parse_html_declaration()" s
  else if sl raw i (i + 4) = cs "<!--" then R = S.parseComment i true s
  else if sl raw i (i + 9) = cs "<![CDATA[" ∧ s.supportCdata = true then upTo (cs "]]>") (i + 3) S.unknownDecl (i + 9)
  else if lower (sl raw i (i + 9)) = cs "<!doctype" then upTo [62] (i + 2) S.handleDecl (i + 9)
  else R = S.parseBogusComment i s

/-- The comment ends at once if `>` or `->` follows `<!--`, else at the first `-->` or `--!>`; `-1` without one. What stands before goes to
`handle_comment`, if `report`. -/
def HtmlCommentSteps (S : Meths U) (a : Int × Bool) (s : PS U) (R : Res U Int) : Prop :=
  let raw := s.rawdata
  let i := a.1
  let close (m : Mt) : Prop := if a.2 then Then (S.handleComment (sl raw (i + 4) m.start) s) R fun _ s => Ret R m.stop s else Ret R m.stop s
  if startsAt raw (cs "<!--") i = false then Assert R "unexpected call to parse_comment()" s
  else match rmatch commentabruptcloseRx raw (i + 4), rsearch commentcloseRx' raw (i + 4) with
    | some m, _ => close m
    | none, some m => close m
    | none, none => Ret R (-1) s

/-- Up to the first `>` from `i + 2` on; `-1` without one. -/
def BogusSteps (S : Meths U) (a : Int × Bool) (s : PS U) (R : Res U Int) : Prop :=
  let raw := s.rawdata
  let i := a.1
  let pos := find raw [62] (i + 2)
  if ¬(sl raw i (i + 2) = cs "<!" ∨ sl raw i (i + 2) = cs "</") then Assert R "unexpected call to parse_bogus_comment()" s
  else if pos = -1 then Ret R (-1) s
  else if a.2 then Then (S.handleComment (sl raw (i + 2) pos) s) R fun _ s => Ret R (pos + 1) s else Ret R (pos + 1) s

/-- Up to the first `>` from `i + 2` on, which is not reported; `-1` without one. -/
def PiSteps (S : Meths U) (i : Int) (s : PS U) (R : Res U Int) : Prop :=
  let raw := s.rawdata
  if sl raw i (i + 2) ≠ cs "<?" then Assert R "unexpected call to parse_pi()" s
  else match rsearch picloseRx raw (i + 2) with
    | none => Ret R (-1) s
    | some m => Then (S.handlePi (sl raw (i + 2) m.start) s) R fun _ s => Ret R m.stop s

/-- The end of the match of `locatetagend` from `i + 1` on if its last character is a `>`, else `-1`; without a letter at `i + 1` an AssertionError. -/
def WholeSteps (i : Int) (s : PS U) (R : Res U Int) : Prop :=
  match rmatch locatetagendRx s.rawdata (i + 1) with
  | none => Assert R "" s
  | some m => if at? s.rawdata (m.stop - 1) = some 62 then Ret R m.stop s else Ret R (-1) s

/-- `None`, `False` and `True`: no raw mode, one without references, one with them. -/
def rawMode (s : PS U) (tag : T) : Option Bool :=
  if tag ∈ s.cdataElements ∨ (s.scripting = true ∧ tag = cs "noscript") ∨ tag = cs "plaintext" then some false
  else if tag ∈ s.rcdataElements then some true else none

/-- The text of the last start tag is forgotten, and `check_for_whole_start_tag` asked for the end: a negative one is the result. Else the text is
kept, the name and the attributes are read, and what follows them, without white space, decides: `/>` is `handle_startendtag`; `>` is
`handle_starttag`, after which a raw element sets its mode; for anything else the whole tag is data. The end is the result. -/
def StarttagSteps (S : Meths U) (i : Int) (s : PS U) (R : Res U Int) : Prop :=
  Then (S.checkWhole i { s with starttagText := none }) R fun endpos s =>
    let raw := s.rawdata
    if endpos < 0 then Ret R endpos s
    else match rmatch tagfindRx raw (i + 1) with
      | none => Assert R "unexpected call to parse_starttag()" { s with starttagText := some (sl raw i endpos) }
      | some m =>
        let tag := lower ((m.group 1).getD [])
        let s := { s with starttagText := some (sl raw i endpos), lasttag := tag }
        match attrLoop raw endpos (raw.length + 1) m.stop [] with
        | .error e => Err R e s
        | .ok (k, attrs) =>
          let fin := strip (sl raw k endpos)
          if fin = cs ">" then Then (S.handleStarttag tag attrs s) R fun _ s => match rawMode s tag with
            | none => Ret R endpos s
            | some b => Then (S.setCdataMode tag b s) R fun _ s => Ret R endpos s
          else if fin = cs "/>" then Then (S.handleStartendtag tag attrs s) R fun _ s => Ret R endpos s
          else Then (S.handleData (sl raw i endpos) s) R fun _ s => Ret R endpos s

/-- `-1` without a `>`. `</>` is passed without a call, and `</` before anything but a letter begins a bogus comment. Else the tag ends as a start tag
does, `-1` if it is not whole; its name goes to `handle_endtag`, its attributes are dropped, and a raw mode ends. -/
def EndtagSteps (S : Meths U) (i : Int) (s : PS U) (R : Res U Int) : Prop :=
  let raw := s.rawdata
  if sl raw i (i + 2) ≠ cs "</" then Assert R "unexpected call to parse_endtag" s
  else if find raw [62] (i + 2) < 0 then Ret R (-1) s
  else if (rmatch endtagopenRx raw i).isSome then match rmatch locatetagendRx raw (i + 2), rmatch tagfindRx raw (i + 2) with
    | none, _ => Assert R "" s
    | some m, t =>
      if at? raw (m.stop - 1) = some 62 then match t with
        | none => Assert R "" s
        | some t => Then (S.handleEndtag (lower ((t.group 1).getD [])) s) R fun _ s => Then (S.clearCdataMode s) R fun _ s => Ret R m.stop s
      else Ret R (-1) s
  else if sl raw (i + 2) (i + 3) = cs ">" then Ret R (i + 3) s
  else R = S.parseBogusComment i s

/-- `handle_starttag`, then `handle_endtag`. -/
def StartendSteps (S : Meths U) (a : T × Attrs) (s : PS U) (R : Res U Unit) : Prop :=
  Then (S.handleStarttag a.1 a.2 s) R fun _ s => R = S.handleEndtag a.1 s
end

end PyLean.TextLibs.Hp
