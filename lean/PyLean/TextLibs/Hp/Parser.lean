import PyLean.TextLibs.Hp.Markup

/-!
The bodies of Lib/html/parser.py, CPython 3.15.2. `S` is `self`: its methods are any code, which can change the parser and raise. What a body
reads from `self` into a variable is read where the source reads it.
-/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

/-- `[\t\n\r\f ]` -/
def sp (c : Nat) : Bool := c == 9 || c == 10 || c == 13 || c == 12 || c == 32
def slash (c : Nat) : Bool := c == 47
def gt (c : Nat) : Bool := c == 62
def isHexC (c : Nat) : Bool := isDig c || (97 ≤ c && c ≤ 102) || (65 ≤ c && c ≤ 70)
/-- `[-.a-zA-Z0-9]` -/
def entCh (c : Nat) : Bool := c == 45 || c == 46 || isAlpha c || isDig c

/-- `[&<]`, :22 -/
def interestingRx : Rx := .set fun c => c == 38 || c == 60
/-- `&[a-zA-Z#]`, :23 -/
def incompleteRx : Rx := rx [ch '&', .set fun c => isAlpha c || c == 35]
/-- `&([a-zA-Z][-.a-zA-Z0-9]*)[^a-zA-Z0-9]`, :25 -/
def entityrefRx : Rx := rx [ch '&', .grp 1 (rx [.set isAlpha, .star (.set entCh)]), .set fun c => !(isAlpha c || isDig c)]
/-- `[0-9]+|[xX][0-9a-fA-F]+` -/
def numRx : Rx := .alt (Rx.plus (.set isDig)) (rx [.set fun c => c == 120 || c == 88, Rx.plus (.set isHexC)])
/-- `&#(?:[0-9]+|[xX][0-9a-fA-F]+)[^0-9a-fA-F]`, :26 -/
def charrefRx : Rx := rx [ch '&', ch '#', numRx, .set fun c => !isHexC c]
/-- `&#(?:[0-9]|[xX][0-9a-fA-F])`, :27 -/
def incompleteCharrefRx : Rx := rx [ch '&', ch '#', .alt (.set isDig) (rx [.set fun c => c == 120 || c == 88, .set isHexC])]
/-- `&(#[0-9]+|#[xX][0-9a-fA-F]+|[a-zA-Z][a-zA-Z0-9]*)[;=]?`, :28 -/
def attrCharrefRx : Rx := rx [ch '&',
  .grp 1 (.alt (rx [ch '#', Rx.plus (.set isDig)]) (.alt (rx [ch '#', .set fun c => c == 120 || c == 88, Rx.plus (.set isHexC)])
    (rx [.set isAlpha, .star (.set fun c => isAlpha c || isDig c)]))),
  Rx.opt (.set fun c => c == 59 || c == 61)]
/-- `<[a-zA-Z]`, :30, `</[a-zA-Z]`, :31, and `>`, :32 -/
def starttagopenRx : Rx := rx [ch '<', .set isAlpha]
def endtagopenRx : Rx := rx [ch '<', ch '/', .set isAlpha]
def picloseRx : Rx := ch '>'
/-- `--!?>`, :33, and `-?>`, :34 -/
def commentcloseRx' : Rx := rx [ch '-', ch '-', Rx.opt (ch '!'), ch '>']
def commentabruptcloseRx : Rx := rx [Rx.opt (ch '-'), ch '>']

/-- `[^\t\n\r\f />]*` and the like -/
def tagCh (c : Nat) : Bool := !(sp c || slash c || gt c)
def nameCh (c : Nat) : Bool := !(sp c || slash c || c == 61 || gt c)
/-- `(?:[\t\n\r\f ]|/(?!>))*` -/
def afterRx : Rx := .star (.alt (.set sp) (rx [ch '/', .notAhead gt]))
/-- `([a-zA-Z][^\t\n\r\f />]*)(?:[\t\n\r\f ]|/(?!>))*`, :44 -/
def tagfindRx : Rx := rx [.grp 1 (rx [.set isAlpha, .star (.set tagCh)]), afterRx]
/-- `(?<=['"\t\n\r\f /])[^\t\n\r\f />][^\t\n\r\f /=>]*` -/
def attrnameRx : Rx := rx [.behind fun c => quoteCh c || sp c || slash c, .set tagCh, .star (.set nameCh)]
/-- `'[^']*'|"[^"]*"|(?!['"])[^>\t\n\r\f ]*` -/
def valueRx : Rx := .alt (rx [ch '\'', .star (.set (· != 39)), ch '\'']) (.alt (rx [ch '"', .star (.set (· != 34)), ch '"'])
  (rx [.notAhead quoteCh, .star (.set fun c => !(gt c || sp c))]))
/-- `[\t\n\r\f ]*=[\t\n\r\f ]*` -/
def eqRx : Rx := rx [.star (.set sp), ch '=', .star (.set sp)]
/-- `attrfind_tolerant`, :45-56 -/
def attrfindRx : Rx := rx [.grp 1 attrnameRx, Rx.opt (.grp 2 (rx [eqRx, .grp 3 valueRx])), afterRx]
/-- `locatetagend`, :57-70 -/
def locatetagendRx : Rx := rx [.set isAlpha, .star (.set tagCh), .star (.set fun c => sp c || slash c),
  .star (rx [attrnameRx, Rx.opt (rx [eqRx, valueRx]), .star (.set fun c => sp c || slash c)]), Rx.opt (ch '>')]

/-- A character without regard to ASCII case. -/
def lowA (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
/-- `</elem(?=[\t\n\r\f />])` with IGNORECASE and ASCII, :215-219. `elem` is taken letter by letter: one with a character that is special in a
pattern is out of scope. -/
def closeRx (elem : T) : Rx := rx ([ch '<', ch '/'] ++ elem.map (fun e => .set fun c => lowA c == lowA e) ++ [.ahead fun c => sp c || slash c || gt c])
def Interest.rx : Interest → Rx
  | .normal => interestingRx
  | .eof => .eof
  | .close e => closeRx e
  | .ampClose e => .alt (ch '&') (closeRx e)

/-! ### Attribute values -/

/-- `_replace_attr_charref`, :93-103, on `match.group(0)` -/
def replaceAttrCharref (ref : T) : Py T :=
  if (cs "&#").isPrefixOf ref then Html.unescape ref
  else if ref.getLast? ≠ some 61 ∧ (Html.html5.lookup (ref.drop 1)).isSome then Html.unescape ref
  else .ok ref

/-- `p.sub(f, s)`; `n` bounds the steps. -/
def subRx (p : Rx) (f : T → Py T) : Nat → T → Py T
  | 0, _ => .error .modelFuel
  | _ + 1, [] => .ok []
  | n + 1, c :: r => match rmatch p (c :: r) 0 with
    | some m => do
      let a ← f ((c :: r).take m.stop)
      let b ← subRx p f n ((c :: r).drop (max m.stop 1))
      return a ++ b
    | none => do
      let b ← subRx p f n r
      return c :: b
/-- `_unescape_attrvalue`, :105-106 -/
def unescapeAttrvalue (s : T) : Py T := subRx attrCharrefRx replaceAttrCharref (s.length + 1) s

/-- `attrvalue[1:-1]` if its first and last characters are one of the two quotes, :479-481 -/
def unquote (v : T) : T :=
  if (v.head? = some 39 ∧ v.getLast? = some 39) ∨ (v.head? = some 34 ∧ v.getLast? = some 34) then sl v 1 (-1) else v

/-- :476-483: `attrvalue`, from the match of `attrfind_tolerant`. -/
def attrVal (m : Mt) : Py (Option T) := match m.group 2 with
  | none | some [] => .ok none
  | some (_ :: _) => match unquote ((m.group 3).getD []) with
    | [] => .ok (some [])
    | v => match unescapeAttrvalue v with
      | .error e => .error e
      | .ok v => .ok (some v)

/-- The loop over the attributes, :472-485: from `k`, `attrs` so far. The result is `k` and the attributes. -/
def attrLoop (raw : T) (endpos : Int) : Nat → Int → Attrs → Py (Int × Attrs)
  | 0, _, _ => .error .modelFuel
  | n + 1, k, attrs =>
    if k < endpos then match rmatch attrfindRx raw k with
      | none => .ok (k, attrs)
      | some m => do
        let v ← attrVal m
        attrLoop raw endpos n m.stop (attrs ++ [(lower ((m.group 1).getD []), v)])
    else .ok (k, attrs)

section
variable {U : Type}

/-- `reset`, :152-163 -/
def resetB : M U Unit := do
  put fun s => { s with rawdata := [] }
  put fun s => { s with lasttag := cs "???" }
  put fun s => { s with interesting := .normal }
  put fun s => { s with cdataElem := none }
  put fun s => { s with supportCdata := true }
  put fun s => { s with escapable := true }
  put fun s => { s with pending := [] }
  put fun s => { s with pendingLen := 0 }
  put fun s => { s with threshold := 1 }
  baseReset

/-- `__init__`, :137-150, for a class that is not `ParserBase` -/
def initB (S : Meths U) (convert scripting : Bool) : M U Unit := do
  baseInit false
  put fun s => { s with convert := convert }
  put fun s => { s with scripting := scripting }
  S.reset

/-- `feed`, :165-193 -/
def feedB (S : Meths U) (data : T) : M U Unit := do
  let l ← get (·.pendingLen)
  put fun s => { s with pendingLen := l + data.length }
  if (← get (·.pendingLen)) < (← get (·.threshold)) then put fun s => { s with pending := s.pending ++ [data] }
  else
    if (← get (·.pending)) = [] then put fun s => { s with rawdata := s.rawdata ++ data }
    else
      put fun s => { s with pending := s.pending ++ [data] }
      put fun s => { s with rawdata := s.rawdata ++ s.pending.flatten }
      put fun s => { s with pending := [] }
    put fun s => { s with pendingLen := 0 }
    let n := (← get (·.rawdata)).length
    S.goahead false
    if (← get (·.rawdata)).length < n then put fun s => { s with threshold := 1 }
    else put fun s => { s with threshold := s.rawdata.length }

/-- `close`, :195-201 -/
def closeB (S : Meths U) : M U Unit := do
  if (← get (·.pending)) ≠ [] then
    put fun s => { s with rawdata := s.rawdata ++ s.pending.flatten }
    put fun s => { s with pending := [] }
    put fun s => { s with pendingLen := 0 }
  S.goahead true

/-- The handlers that a subclass overrides: the body of each is `pass`, whatever the arguments are. `handle_starttag`, :551-552; `handle_endtag`,
:555-556; `handle_charref`, :559-560; `handle_entityref`, :563-564; `handle_data`, :567-568; `handle_comment`, :571-572; `handle_decl`, :575-576;
`handle_pi`, :579-580; `unknown_decl`, :582-583, and that of `ParserBase`, Lib/_markupbase.py:395-396. -/
def handleStarttagB {A B : Type} (_tag : A) (_attrs : B) : M U Unit := pure ()
def handleEndtagB {A : Type} (_tag : A) : M U Unit := pure ()
def handleCharrefB {A : Type} (_name : A) : M U Unit := pure ()
def handleEntityrefB {A : Type} (_name : A) : M U Unit := pure ()
def handleDataB {A : Type} (_data : A) : M U Unit := pure ()
def handleCommentB {A : Type} (_data : A) : M U Unit := pure ()
def handleDeclB {A : Type} (_decl : A) : M U Unit := pure ()
def handlePiB {A : Type} (_data : A) : M U Unit := pure ()
def unknownDeclB {A : Type} (_data : A) : M U Unit := pure ()
def baseUnknownDeclB {A : Type} (_data : A) : M U Unit := pure ()

/-- `get_starttag_text`, :205-207 -/
def getStarttagText : M U (Option T) := get (·.starttagText)

/-- `set_cdata_mode`, :209-219 -/
def setCdataModeB (elem : T) (escapable : Bool) : M U Unit := do
  put fun s => { s with cdataElem := some (lower elem) }
  put fun s => { s with escapable := escapable }
  if lower elem = cs "plaintext" then put fun s => { s with interesting := .eof }
  else if escapable && !(← get (·.convert)) then put fun s => { s with interesting := .ampClose (lower elem) }
  else put fun s => { s with interesting := .close (lower elem) }

/-- `clear_cdata_mode`, :221-224 -/
def clearCdataModeB : M U Unit := do
  put fun s => { s with interesting := .normal }
  put fun s => { s with cdataElem := none }
  put fun s => { s with escapable := true }

/-- `_set_support_cdata`, :226-237 -/
def setSupportCdata (flag : Bool) : M U Unit := put fun s => { s with supportCdata := flag }

/-- `self.cdata_elem` as a condition: neither None nor `''`. -/
def cdataOn (s : PS U) : Bool := match s.cdataElem with
  | none | some [] => false
  | _ => true

/-- :247-268: where the text from `i` on ends, `none` for `break`. -/
def gaText (raw : T) (i : Int) : M U (Option Int) := do
  let n : Int := raw.length
  let text ← get fun s => s.convert && !cdataOn s
  if text then
    let j := find raw [60] i
    if j < 0 then
      match rfind raw 38 (max i (n - 34)) n with
      | none => return some n
      | some amppos =>
        if (rsearch (.set fun c => sp c || c == 59) raw amppos).isNone then return none
        else return some n
    else return some j
  else
    match rsearch (← get (·.interesting)).rx raw i with
    | some m => return some m.start
    | none => if (← get cdataOn) then return none else return some n

/-- `if self.convert_charrefs and self._escapable: self.handle_data(unescape(t)) else: self.handle_data(t)`, :270-273 and :380-383 -/
def gaData (S : Meths U) (t : T) : M U Unit := do
  let c ← get fun s => s.convert && s.escapable
  if c then
    let t ← liftP (Html.unescape t)
    S.handleData t
  else S.handleData t

/-- `n` minus the length of the first suffix of the three that the text from `i + 4` on ends with, :307-311 -/
def commentEnd (raw : T) (i : Int) : Int :=
  let r := slFrom raw (i + 4)
  let n : Int := raw.length
  if (cs "--!").isSuffixOf r then n - 3 else if (cs "--").isSuffixOf r then n - 2 else if (cs "-").isSuffixOf r then n - 1 else n

/-- :296-323: what the end of the input does with a construct that is not finished. -/
def gaUnfinished (S : Meths U) (raw : T) (i : Int) : M U Unit := do
  let n : Int := raw.length
  if (rmatch starttagopenRx raw i).isSome then pure ()
  else if startsAt raw (cs "</") i then
    if i + 2 = n then S.handleData (cs "</")
    else if (rmatch endtagopenRx raw i).isSome then pure ()
    else S.handleComment (slFrom raw (i + 2))
  else if startsAt raw (cs "<!--") i then S.handleComment (sl raw (i + 4) (commentEnd raw i))
  else
    let c ← get fun s => startsAt raw (cs "<![CDATA[") i && s.supportCdata
    if c then S.unknownDecl (slFrom raw (i + 3))
    else if lower (sl raw i (i + 9)) = cs "<!doctype" then S.handleDecl (slFrom raw (i + 2))
    else if startsAt raw (cs "<!") i then S.handleComment (slFrom raw (i + 2))
    else if startsAt raw (cs "<?") i then S.handlePi (slFrom raw (i + 2))
    else assertErr "we should not get here!"

/-- :277-325: the construct that begins with the `<` at `i`. -/
def gaMarkup (S : Meths U) (raw : T) (end_ : Bool) (i : Int) : M U (Int ⊕ Int) := do
  let n : Int := raw.length
  let done (k : Int) : M U (Int ⊕ Int) := do
    if k < 0 then
      if !end_ then return .inr i
      else
        gaUnfinished S raw i
        let i ← S.updatepos i n
        return .inl i
    else
      let i ← S.updatepos i k
      return .inl i
  if (rmatch starttagopenRx raw i).isSome then S.parseStarttag i >>= done
  else if startsAt raw (cs "</") i then S.parseEndtag i >>= done
  else if startsAt raw (cs "<!--") i then S.parseComment i true >>= done
  else if startsAt raw (cs "<?") i then S.parsePi i >>= done
  else if startsAt raw (cs "<!") i then S.parseHtmlDeclaration i >>= done
  else if i + 1 < n ∨ end_ = true then
    S.handleData (cs "<")
    done (i + 1)
  else return .inr i

/-- `k`, or `k - 1` if there is no `;` at `k - 1`, :332-333 and :357-358 -/
def semiEnd (raw : T) (k : Int) : Int := if startsAt raw (cs ";") (k - 1) then k else k - 1

/-- :326-350: `&#` at `i`. -/
def gaCharref (S : Meths U) (raw : T) (end_ : Bool) (i : Int) : M U (Int ⊕ Int) := do
  let n : Int := raw.length
  match rmatch charrefRx raw i with
  | some m =>
    S.handleCharref (sl (sl raw m.start m.stop) 2 (-1))
    let i ← S.updatepos i (semiEnd raw m.stop)
    return .inl i
  | none =>
    if (rmatch incompleteCharrefRx raw i).isSome then
      if end_ then
        S.handleCharref (slFrom raw (i + 2))
        let i ← S.updatepos i n
        return .inr i
      else return .inr i
    else if i + 3 < n then
      S.handleData (cs "&#")
      let i ← S.updatepos i (i + 2)
      return .inl i
    else return .inr i

/-- :351-375: `&` at `i`. -/
def gaEntityref (S : Meths U) (raw : T) (end_ : Bool) (i : Int) : M U (Int ⊕ Int) := do
  let n : Int := raw.length
  match rmatch entityrefRx raw i with
  | some m =>
    S.handleEntityref ((m.group 1).getD [])
    let i ← S.updatepos i (semiEnd raw m.stop)
    return .inl i
  | none =>
    if (rmatch incompleteRx raw i).isSome then
      if end_ then
        S.handleEntityref (slFrom raw (i + 1))
        let i ← S.updatepos i n
        return .inr i
      else return .inr i
    else if i + 1 < n then
      S.handleData (cs "&")
      let i ← S.updatepos i (i + 1)
      return .inl i
    else return .inr i

/-- The loop of `goahead`, :246-377 -/
def gaPass (S : Meths U) (raw : T) (end_ : Bool) (i : Int) : M U (Int ⊕ Int) := do
  let n : Int := raw.length
  if i < n then
    match ← gaText raw i with
    | none => return .inr i
    | some j =>
      if i < j then gaData S (sl raw i j)
      let i ← S.updatepos i j
      if i = n then return .inr i
      else if startsAt raw (cs "<") i then gaMarkup S raw end_ i
      else if startsAt raw (cs "&#") i then gaCharref S raw end_ i
      else if startsAt raw (cs "&") i then gaEntityref S raw end_ i
      else assertErr "interesting.search() lied"
  else return .inr i

/-- `goahead`, :242-385 -/
def goaheadB (S : Meths U) (fuel : Nat) (end_ : Bool) : M U Unit := do
  let raw ← get (·.rawdata)
  let n : Int := raw.length
  let i ← whileX (gaPass S raw end_) fuel 0
  let i ← if end_ = true ∧ i < n then do
      gaData S (sl raw i n)
      S.updatepos i n
    else pure i
  put fun s => { s with rawdata := slFrom raw i }

/-- `parse_html_declaration`, :390-411 -/
def parseHtmlDeclarationB (S : Meths U) (i : Int) : M U Int := do
  let raw ← get (·.rawdata)
  if sl raw i (i + 2) ≠ cs "<!" then assertErr "unexpected call to parse_html_declaration()"
  else if sl raw i (i + 4) = cs "<!--" then S.parseComment i true
  else
    let c ← get fun s => sl raw i (i + 9) == cs "<![CDATA[" && s.supportCdata
    if c then
      let j := find raw (cs "]]>") (i + 9)
      if j < 0 then return -1
      else
        S.unknownDecl (sl raw (i + 3) j)
        return j + 3
    else if lower (sl raw i (i + 9)) = cs "<!doctype" then
      let gtpos := find raw [62] (i + 9)
      if gtpos = -1 then return -1
      else
        S.handleDecl (sl raw (i + 2) gtpos)
        return gtpos + 1
    else S.parseBogusComment i

/-- `parse_comment`, :415-428 -/
def parseCommentH (S : Meths U) (i : Int) (report : Bool) : M U Int := do
  let raw ← get (·.rawdata)
  if !startsAt raw (cs "<!--") i then assertErr "unexpected call to parse_comment()"
  else
    match (rmatch commentabruptcloseRx raw (i + 4)).orElse fun _ => rsearch commentcloseRx' raw (i + 4) with
    | none => return -1
    | some m =>
      if report then S.handleComment (sl raw (i + 4) m.start)
      return m.stop

/-- `parse_bogus_comment`, :432-441 -/
def parseBogusCommentB (S : Meths U) (i : Int) (report : Bool) : M U Int := do
  let raw ← get (·.rawdata)
  if sl raw i (i + 2) ≠ cs "<!" ∧ sl raw i (i + 2) ≠ cs "</" then assertErr "unexpected call to parse_bogus_comment()"
  else
    let pos := find raw [62] (i + 2)
    if pos = -1 then return -1
    else
      if report then S.handleComment (sl raw (i + 2) pos)
      return pos + 1

/-- `parse_pi`, :444-453 -/
def parsePiB (S : Meths U) (i : Int) : M U Int := do
  let raw ← get (·.rawdata)
  if sl raw i (i + 2) ≠ cs "<?" then assertErr "unexpected call to parse_pi()"
  else match rsearch picloseRx raw (i + 2) with
    | none => return -1
    | some m =>
      S.handlePi (sl raw (i + 2) m.start)
      return m.stop

/-- `check_for_whole_start_tag`, :506-513 -/
def checkWholeB (i : Int) : M U Int := do
  let raw ← get (·.rawdata)
  match rmatch locatetagendRx raw (i + 1) with
  | none => assertErr ""
  | some m => if at? raw (m.stop - 1) ≠ some 62 then return -1 else return m.stop

/-- `parse_starttag`, :456-502 -/
def parseStarttagB (S : Meths U) (i : Int) : M U Int := do
  put fun s => { s with starttagText := none }
  let endpos ← S.checkWhole i
  if endpos < 0 then return endpos
  else
    let raw ← get (·.rawdata)
    put fun s => { s with starttagText := some (sl raw i endpos) }
    match rmatch tagfindRx raw (i + 1) with
    | none => assertErr "unexpected call to parse_starttag()"
    | some m =>
      let tag := lower ((m.group 1).getD [])
      put fun s => { s with lasttag := tag }
      let r ← liftP (attrLoop raw endpos (raw.length + 1) m.stop [])
      let fin := strip (sl raw r.1 endpos)
      if fin ≠ cs ">" ∧ fin ≠ cs "/>" then
        S.handleData (sl raw i endpos)
        return endpos
      else if fin = cs "/>" then
        S.handleStartendtag tag r.2
        return endpos
      else
        S.handleStarttag tag r.2
        if (← get (·.cdataElements)).contains tag then S.setCdataMode tag false
        else if (← get (·.scripting)) && tag == cs "noscript" then S.setCdataMode tag false
        else if tag = cs "plaintext" then S.setCdataMode tag false
        else if (← get (·.rcdataElements)).contains tag then S.setCdataMode tag true
        return endpos

/-- `parse_endtag`, :516-543 -/
def parseEndtagB (S : Meths U) (i : Int) : M U Int := do
  let raw ← get (·.rawdata)
  if sl raw i (i + 2) ≠ cs "</" then assertErr "unexpected call to parse_endtag"
  else if find raw [62] (i + 2) < 0 then return -1
  else if (rmatch endtagopenRx raw i).isNone then
    if sl raw (i + 2) (i + 3) = cs ">" then return i + 3 else S.parseBogusComment i
  else match rmatch locatetagendRx raw (i + 2) with
    | none => assertErr ""
    | some m =>
      if at? raw (m.stop - 1) ≠ some 62 then return -1
      else match rmatch tagfindRx raw (i + 2) with
        | none => assertErr ""
        | some t =>
          S.handleEndtag (lower ((t.group 1).getD []))
          S.clearCdataMode
          return m.stop

/-- `handle_startendtag`, :546-548 -/
def handleStartendtagB (S : Meths U) (tag : T) (attrs : Attrs) : M U Unit := do
  S.handleStarttag tag attrs
  S.handleEndtag tag

/-! ### The class -/

/-- The handlers that a subclass of `HTMLParser` gives; `startend` is `none` if it keeps `handle_startendtag`. -/
structure Handlers (U : Type) where
  starttag : T → Attrs → M U Unit
  endtag : T → M U Unit
  startend : Option (T → Attrs → M U Unit) := none
  data : T → M U Unit
  charref : T → M U Unit
  entityref : T → M U Unit
  comment : T → M U Unit
  decl : T → M U Unit
  pi : T → M U Unit
  unknown : T → M U Unit

/-- How many passes the loops get: more than the text has characters. -/
def enough (s : PS U) : Nat := s.rawdata.length + 2
def fueled {α : Type} (f : Nat → M U α) : M U α := fun s => f (enough s) s

/-- Methods that only the ones above them call, first; no method of the two modules calls itself. -/
def leaf (H : Handlers U) : Meths U where
  handleStarttag := H.starttag
  handleEndtag := H.endtag
  handleStartendtag := H.startend.getD fun t a => do H.starttag t a; H.endtag t
  handleData := H.data
  handleCharref := H.charref
  handleEntityref := H.entityref
  handleComment := H.comment
  handleDecl := H.decl
  handlePi := H.pi
  unknownDecl := H.unknown
  reset := resetB
  updatepos := updateposB
  scanName := fun _ _ => assertErr "leaf"
  parseMarkedSection := fun _ => assertErr "leaf"
  parseComment := fun _ _ => assertErr "leaf"
  doctypeSubset := fun _ _ => assertErr "leaf"
  doctypeElement := fun _ _ => assertErr "leaf"
  doctypeAttlist := fun _ _ => assertErr "leaf"
  doctypeNotation := fun _ _ => assertErr "leaf"
  doctypeEntity := fun _ _ => assertErr "leaf"
  goahead := fun _ => assertErr "leaf"
  parseHtmlDeclaration := fun _ => assertErr "leaf"
  parseBogusComment := fun _ => assertErr "leaf"
  parsePi := fun _ => assertErr "leaf"
  parseStarttag := fun _ => assertErr "leaf"
  checkWhole := checkWholeB
  parseEndtag := fun _ => assertErr "leaf"
  setCdataMode := setCdataModeB
  clearCdataMode := clearCdataModeB

/-- The methods of the modules that call only leaves. -/
def mid (H : Handlers U) : Meths U :=
  let S := leaf H
  { S with
    scanName := scanNameB S
    parseComment := parseCommentH S
    parseBogusComment := fun i => parseBogusCommentB S i true
    parsePi := parsePiB S
    parseStarttag := parseStarttagB S }
def mid2 (H : Handlers U) : Meths U :=
  let S := mid H
  { S with
    parseEndtag := parseEndtagB S
    parseHtmlDeclaration := parseHtmlDeclarationB S
    parseMarkedSection := fun i => parseMarkedSectionB S i true
    doctypeElement := doctypeElementB S
    doctypeAttlist := fun i d => fueled fun n => doctypeAttlistB S n i d
    doctypeNotation := fun i d => fueled fun n => doctypeNotationB S n i d
    doctypeEntity := fun i d => fueled fun n => doctypeEntityB S n i d }
def mid3 (H : Handlers U) : Meths U :=
  let S := mid2 H
  { S with
    doctypeSubset := fun i d => fueled fun n => doctypeSubsetB S n i d
    goahead := fun e => fueled fun n => goaheadB S n e }

/-- An `HTMLParser` with these handlers. -/
def html (H : Handlers U) : Meths U := mid3 H
/-- `parse_declaration` of such a parser, which `HTMLParser` itself never calls. -/
def htmlDeclaration (H : Handlers U) (i : Int) : M U Int := fueled fun n => parseDeclaration (html H) n i

/-- A direct subclass of `ParserBase`, with its own `parse_comment`. -/
def base (H : Handlers U) : Meths U :=
  let S := { mid H with parseComment := parseCommentB (leaf H) }
  let S := { S with
    parseMarkedSection := fun i => parseMarkedSectionB S i true
    doctypeElement := doctypeElementB S
    doctypeAttlist := fun i d => fueled fun n => doctypeAttlistB S n i d
    doctypeNotation := fun i d => fueled fun n => doctypeNotationB S n i d
    doctypeEntity := fun i d => fueled fun n => doctypeEntityB S n i d }
  { S with doctypeSubset := fun i d => fueled fun n => doctypeSubsetB S n i d }
def baseDeclaration (H : Handlers U) (i : Int) : M U Int := fueled fun n => parseDeclaration (base H) n i
end

end PyLean.TextLibs.Hp
