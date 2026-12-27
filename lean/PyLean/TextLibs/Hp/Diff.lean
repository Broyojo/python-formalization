import PyLean.DiffCore
import PyLean.TextLibs.HtmlDiff
import PyLean.TextLibs.Hp.Tok
import PyLean.TextLibs.Hp.Call

/-!
`hp.*` difftest cases, see difftest/textlibs_htmlparser.py. The handlers of a parser, and in `hp.body` every method that a body calls, write a
line to a log and take what they do from a tape: they raise, change the parser, or call back into it.
-/

namespace PyLean.TextLibs.Hp

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Html (nats decRaise)

inductive Act where
  | none
  | raise (e : PyExc)
  | feed (t : T)
  | close
  | reset
  | cdata (t : T) (esc : Bool)
  | clear
  | support (b : Bool)
  | setraw (t : T)
  | setconvert (b : Bool)
  | ret (name : Option T) (j : Int)
  deriving Inhabited

structure D where
  tape : List Act := []
  log : List Json := []

def J (t : T) : Json := toJson t
def JO (t : Option T) : Json := match t with | some t => J t | none => Json.null

def decAct (j : Json) : Except String Act := do
  match ← (← j.getObjVal? "a").getStr? with
  | "none" => return .none
  | "raise" => return .raise (← decRaise (← j.getObjVal? "e"))
  | "feed" => return .feed (← nats (← j.getObjVal? "t"))
  | "close" => return .close
  | "reset" => return .reset
  | "cdata" => return .cdata (← nats (← j.getObjVal? "t")) (← (← j.getObjVal? "b").getBool?)
  | "clear" => return .clear
  | "support" => return .support (← (← j.getObjVal? "b").getBool?)
  | "setraw" => return .setraw (← nats (← j.getObjVal? "t"))
  | "setconvert" => return .setconvert (← (← j.getObjVal? "b").getBool?)
  | "ret" => return .ret (← match j.getObjVal? "t" with | .ok t => some <$> nats t | .error _ => pure Option.none) (← (← j.getObjVal? "j").getInt?)
  | a => throw s!"act {a}"

def writeLog (l : Json) : M D Unit := put fun s => { s with u := { s.u with log := s.u.log ++ [l] } }
def pop : M D Act := fun s => match s.u.tape with
  | [] => (.ok .none, s)
  | a :: r => (.ok a, { s with u := { s.u with tape := r } })

def attrsJ (a : Attrs) : Json := toJson (a.map fun p => toJson [J p.1, JO p.2])

/-- What an action does to the parser `S`. -/
def act (S : Meths D) : Act → M D Unit
  | .raise e => raise e
  | .feed t => feedB S t
  | .close => closeB S
  | .reset => S.reset
  | .cdata t b => setCdataModeB t b
  | .clear => clearCdataModeB
  | .support b => setSupportCdata b
  | .setraw t => put fun s => { s with rawdata := t }
  | .setconvert b => put fun s => { s with convert := b }
  | _ => pure ()

def event (S : Meths D) (name : String) (args : List Json) : M D Unit := do
  let p ← getpos
  let t ← getStarttagText
  writeLog (toJson ([toJson name, toJson p.1, toJson p.2, JO t] ++ args))
  act S (← pop)

/-- The scripted handlers; `n` bounds how deep they call back. -/
def hand (se : Bool) : Nat → Handlers D
  | 0 => let e (n : String) (a : List Json) : M D Unit := raise (.named "model" n)
    { starttag := fun t a => e "s" [J t, attrsJ a], endtag := fun t => e "e" [J t], data := fun t => e "d" [J t], charref := fun t => e "c" [J t]
      entityref := fun t => e "r" [J t], comment := fun t => e "m" [J t], decl := fun t => e "l" [J t], pi := fun t => e "p" [J t]
      unknown := fun t => e "u" [J t] }
  | n + 1 =>
    let e := event (html (hand se n))
    { starttag := fun t a => e "starttag" [J t, attrsJ a], endtag := fun t => e "endtag" [J t]
      startend := if se then some fun t a => e "startendtag" [J t, attrsJ a] else none
      data := fun t => e "data" [J t], charref := fun t => e "charref" [J t], entityref := fun t => e "entityref" [J t]
      comment := fun t => e "comment" [J t], decl := fun t => e "decl" [J t], pi := fun t => e "pi" [J t], unknown := fun t => e "unknown" [J t] }

def interestJ : Interest → Json
  | .normal => J (cs "[&<]")
  | .eof => J (cs "\\z")
  | .close e => J (cs "</" ++ e ++ cs "(?=[\\t\\n\\r\\f />])")
  | .ampClose e => J (cs "&|</" ++ e ++ cs "(?=[\\t\\n\\r\\f />])")

def stateJ (s : PS D) : Json := toJson [J s.rawdata, toJson s.lineno, toJson s.offset, J s.lasttag, interestJ s.interesting, JO s.cdataElem,
  toJson s.supportCdata, toJson s.escapable, toJson s.pending, toJson s.pendingLen, toJson s.threshold, JO s.starttagText]

def excJ (e : PyExc) : Json := toJson [e.className, e.message]

/-- The operations of a case on the parser, each with its outcome; an exception does not end the case. -/
def ops (S : Meths D) : List Act → M D Unit
  | [] => pure ()
  | a :: r => fun s => match act S a s with
    | (.ok _, s) => ops S r s
    | (.error e, s) => (do writeLog (toJson [toJson "exc", toJson e.className, toJson e.message]); ops S r) s

/-- `self` with all methods scripted: each writes its name and its arguments, does an action, and gives the position the tape says, or a default. -/
def scripted : Meths D :=
  let S := html (hand true 0)
  let quiet : Act → M D Unit := fun a => match a with | .feed _ | .close => pure () | a => act S a
  let v (name : String) (args : List Json) : M D Unit := do writeLog (toJson (toJson name :: args)); quiet (← pop)
  let i (name : String) (d : Int) (args : List Json) : M D Int := do
    writeLog (toJson (toJson name :: args))
    let a ← pop
    quiet a
    return match a with | .ret _ j => j | _ => d
  { handleStarttag := fun t a => v "starttag" [J t, attrsJ a], handleEndtag := fun t => v "endtag" [J t]
    handleStartendtag := fun t a => v "startendtag" [J t, attrsJ a]
    handleData := fun t => v "data" [J t], handleCharref := fun t => v "charref" [J t], handleEntityref := fun t => v "entityref" [J t]
    handleComment := fun t => v "comment" [J t], handleDecl := fun t => v "decl" [J t], handlePi := fun t => v "pi" [J t]
    unknownDecl := fun t => v "unknown" [J t], reset := v "reset" [], goahead := fun b => v "goahead" [toJson b]
    setCdataMode := fun t b => v "set_cdata_mode" [J t, toJson b], clearCdataMode := v "clear_cdata_mode" []
    updatepos := fun a b => i "updatepos" b [toJson a, toJson b]
    scanName := fun a b => do
      writeLog (toJson [toJson "_scan_name", toJson a, toJson b])
      let x ← pop
      quiet x
      return match x with | .ret t j => (t, j) | _ => (none, -1)
    parseMarkedSection := fun a => i "parse_marked_section" (-1) [toJson a]
    parseComment := fun a b => i "parse_comment" (-1) [toJson a, toJson b]
    doctypeSubset := fun a b => i "_parse_doctype_subset" (-1) [toJson a, toJson b]
    doctypeElement := fun a b => i "_parse_doctype_element" (-1) [toJson a, toJson b]
    doctypeAttlist := fun a b => i "_parse_doctype_attlist" (-1) [toJson a, toJson b]
    doctypeNotation := fun a b => i "_parse_doctype_notation" (-1) [toJson a, toJson b]
    doctypeEntity := fun a b => i "_parse_doctype_entity" (-1) [toJson a, toJson b]
    parseHtmlDeclaration := fun a => i "parse_html_declaration" (-1) [toJson a]
    parseBogusComment := fun a => i "parse_bogus_comment" (-1) [toJson a]
    parsePi := fun a => i "parse_pi" (-1) [toJson a]
    parseStarttag := fun a => i "parse_starttag" (-1) [toJson a]
    checkWhole := fun a => i "check_for_whole_start_tag" (-1) [toJson a]
    parseEndtag := fun a => i "parse_endtag" (-1) [toJson a] }

def outJ {α : Type} (enc : α → Json) (r : Out PyExc (PS D) α) : Json :=
  toJson [match r.1 with | .ok a => enc a | .error e => excJ e, toJson r.2.u.log, stateJ r.2]

def rxNamed : String → Option Rx
  | "_declname_match" => some declnameRx | "_declstringlit_match" => some declstringRx | "_commentclose" => some commentcloseRx
  | "_markedsectionclose" => some markedcloseRx | "_msmarkedsectionclose" => some msmarkedcloseRx
  | "interesting_normal" => some interestingRx | "incomplete" => some incompleteRx | "entityref" => some entityrefRx | "charref" => some charrefRx
  | "incomplete_charref" => some incompleteCharrefRx | "attr_charref" => some attrCharrefRx | "starttagopen" => some starttagopenRx
  | "endtagopen" => some endtagopenRx | "piclose" => some picloseRx | "commentclose" => some commentcloseRx' | "commentabruptclose" => some commentabruptcloseRx
  | "tagfind_tolerant" => some tagfindRx | "attrfind_tolerant" => some attrfindRx | "locatetagend" => some locatetagendRx
  | "cdata script" => some (closeRx (cs "script")) | "cdata k&" => some (Interest.ampClose (cs "sk")).rx
  | _ => none

def mtJ : Option Mt → Json
  | none => Json.null
  | some m => toJson [toJson m.start, toJson m.stop, JO (m.group 1), JO (m.group 2), JO (m.group 3)]

def intJ (i : Int) : Json := toJson i

def body (S : Meths D) (fuel : Nat) (fn : String) (t : T) (i k : Int) (b : Bool) (s : PS D) : Except String Json :=
  let I (m : M D Int) : Except String Json := .ok (outJ intJ (m s))
  let V (m : M D Unit) : Except String Json := .ok (outJ (fun _ => Json.null) (m s))
  match fn with
  | "reset" => V resetB | "ParserBase.reset" => V baseReset | "__init__" => V (initB S b (i == 1))
  | "getpos" => .ok (outJ (fun p => toJson [p.1, p.2]) (getpos s))
  | "get_starttag_text" => .ok (outJ JO (getStarttagText s))
  | "updatepos" => I (updateposB i k)
  | "_scan_name" => .ok (outJ (fun p => toJson [JO p.1, toJson p.2]) (scanNameB S i k s))
  | "parse_declaration" => I (parseDeclaration S fuel i) | "parse_marked_section" => I (parseMarkedSectionB S i b)
  | "ParserBase.parse_comment" => I (parseCommentB S i b) | "_parse_doctype_subset" => I (doctypeSubsetB S fuel i k)
  | "_parse_doctype_element" => I (doctypeElementB S i k) | "_parse_doctype_attlist" => I (doctypeAttlistB S fuel i k)
  | "_parse_doctype_notation" => I (doctypeNotationB S fuel i k) | "_parse_doctype_entity" => I (doctypeEntityB S fuel i k)
  | "feed" => V (feedB S t) | "close" => V (closeB S) | "set_cdata_mode" => V (setCdataModeB t b) | "clear_cdata_mode" => V clearCdataModeB
  | "_set_support_cdata" => V (setSupportCdata b) | "goahead" => V (goaheadB S fuel b)
  | "parse_html_declaration" => I (parseHtmlDeclarationB S i) | "parse_comment" => I (parseCommentH S i b)
  | "parse_bogus_comment" => I (parseBogusCommentB S i b) | "parse_pi" => I (parsePiB S i) | "parse_starttag" => I (parseStarttagB S i)
  | "check_for_whole_start_tag" => I (checkWholeB i) | "parse_endtag" => I (parseEndtagB S i)
  | "handle_startendtag" => V (handleStartendtagB S t [(t, none)])
  | "handle_starttag" => V (handleStarttagB t i) | "handle_endtag" => V (handleEndtagB t) | "handle_charref" => V (handleCharrefB t)
  | "handle_entityref" => V (handleEntityrefB t) | "handle_data" => V (handleDataB t) | "handle_comment" => V (handleCommentB t)
  | "handle_decl" => V (handleDeclB t) | "handle_pi" => V (handlePiB t) | "unknown_decl" => V (unknownDeclB t)
  | "ParserBase.unknown_decl" => V (baseUnknownDeclB t)
  | _ => .error s!"unknown body {fn}"

def evJ (p : (Int × Int) × Ev) : Json :=
  let e (n : String) (l : List Json) : Json := toJson ([toJson n, toJson p.1.1, toJson p.1.2] ++ l)
  match p.2 with
  | .starttag t a => e "starttag" [J t, attrsJ a] | .startendtag t a => e "startendtag" [J t, attrsJ a] | .endtag t => e "endtag" [J t]
  | .data t => e "data" [J t] | .charref t => e "charref" [J t] | .entityref t => e "entityref" [J t] | .comment t => e "comment" [J t]
  | .decl t => e "decl" [J t] | .pi t => e "pi" [J t] | .unknown t => e "unknown" [J t]

def optT (j : Json) (k : String) : Except String (Option T) := match j.getObjVal? k with
  | .ok .null | .error _ => .ok none
  | .ok t => some <$> nats t

def run (fn : String) (j : Json) : Except String Json := do
  let acts (k : String) : Except String (List Act) := do (← (← j.getObjVal? k).getArr?).toList.mapM decAct
  let bool (k : String) : Except String Bool := do (← j.getObjVal? k).getBool?
  let int (k : String) : Except String Int := do (← j.getObjVal? k).getInt?
  let text (k : String) : Except String T := do nats (← j.getObjVal? k)
  match fn with
  | "hp.run" =>
    let tape ← acts "tape"
    let S := html (hand (← bool "se") (tape.length + 1))
    let s0 : PS D := { u := { tape } }
    let conv ← bool "convert"
    let scr ← bool "scripting"
    let r := initB S conv scr s0
    let todo ← acts "ops"
    return ← ok (outJ (fun _ => Json.null) (ops S todo r.2))
  | "hp.tok" =>
    let ds ← (← (← j.getObjVal? "pieces").getArr?).toList.mapM nats
    return ← ok (match feedAll ⟨← bool "convert", ← bool "scripting", ← bool "support"⟩ {} ds with
      | .error e => excJ e
      | .ok segs => toJson ((calls [] segs).map evJ))
  | "hp.decl" =>
    let tape ← acts "tape"
    let H := hand true (tape.length + 1)
    let s : PS D := { rawdata := (← text "raw"), lasttag := cs "???", otherchars := (← text "other"), u := { tape } }
    let i ← int "i"
    return ← ok (outJ intJ ((if (← bool "html") then htmlDeclaration H i else baseDeclaration H i) s))
  | "hp.body" =>
    let tape ← acts "tape"
    let raw ← text "raw"
    let mut s : PS D := {
      rawdata := raw, lineno := (← int "lineno"), offset := (← int "offset"), otherchars := (← text "other"), convert := (← bool "convert"),
      scripting := (← bool "scripting"), supportCdata := (← bool "support"), escapable := (← bool "escapable"), threshold := (← int "threshold"),
      cdataElem := (← optT j "elem"), lasttag := cs "???", u := { tape } }
    if let .ok p := j.getObjVal? "pending" then
      let p ← (← p.getArr?).toList.mapM nats
      s := { s with pending := p, pendingLen := (p.map List.length).sum }
    if let some e := s.cdataElem then
      s := { s with interesting := if e = cs "plaintext" then .eof else if s.escapable && !s.convert then .ampClose e else .close e }
    ok (← body scripted (3 * raw.length + 3 * tape.length + 50) (← (← j.getObjVal? "name").getStr?) (← text "t") (← int "i") (← int "k") (← bool "b") s)
  | "hp.rx" =>
    let name ← (← j.getObjVal? "name").getStr?
    let some r := rxNamed name | throw s!"no pattern {name}"
    let t ← text "t"
    ok (toJson [mtJ (rmatch r t (← int "i")), mtJ (rsearch r t (← int "i"))])
  | "hp.init" =>
    let kw ← (← (← j.getObjVal? "kw").getArr?).toList.mapM fun p => do return ((← nats (← p.getArrVal? 0)), (← (← p.getArrVal? 1).getBool?))
    let args ← (← (← j.getObjVal? "args").getArr?).toList.mapM (·.getBool?)
    let r := initCall (scripted : Meths D) args kw { u := { tape := (← acts "tape") } }
    ok (match r.1 with | .error (.typeError _) => "TypeError" | _ => toJson [toJson r.2.convert, toJson r.2.scripting])
  | "hp.attr" =>
    let t ← text "t"
    let e (r : Py T) : Json := match r with | .ok t => J t | .error e => excJ e
    ok (toJson [e (unescapeAttrvalue t), e (replaceAttrCharref t)])
  | _ => throw s!"unknown fn {fn}"
where ok (j : Json) : Except String Json := .ok (Json.mkObj [("ok", j)])

end PyLean.TextLibs.Hp
