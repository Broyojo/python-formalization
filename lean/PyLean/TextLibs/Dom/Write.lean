import PyLean.TextLibs.Dom.Node

/-! `writexml`, `_write_data`, `toxml` and `toprettyxml` (Lib/xml/dom/minidom.py). The writer is the text that it has got. -/

namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-- `text.replace(c, by)` for one character -/
def repl (c : Nat) (by_ : T) (t : T) : T := t.flatMap fun x => if x = c then by_ else [x]
/-- `_write_data` (:299-320): what it writes. A `replace` is done only if the character is there. -/
def escData (text : T) (attr : Bool) : T :=
  if text = [] then [] else
  let text := if 38 ∈ text then repl 38 (cs "&amp;") text else text
  let text := if 60 ∈ text then repl 60 (cs "&lt;") text else text
  let text := if 62 ∈ text then repl 62 (cs "&gt;") text else text
  if attr = true then
    let text := if 34 ∈ text then repl 34 (cs "&quot;") text else text
    let text := if 13 ∈ text then repl 13 (cs "&#13;") text else text
    let text := if 10 ∈ text then repl 10 (cs "&#10;") text else text
    if 9 ∈ text then repl 9 (cs "&#9;") text else text
  else text

/-- What a writer has got, and the heap: `writexml` of an Element makes its dicts. -/
abbrev W := T × H
abbrev Wr := Except E Unit × W
def wbnd (r : Wr) (f : W → Wr) : Wr := match r with | (.ok (), w) => f w | (.error e, w) => (.error e, w)
def put (t : T) (w : W) : W := (w.1 ++ t, w.2)
def hasPair (a b : Nat) : T → Bool
  | x :: y :: r => (x == a && y == b) || hasPair a b (y :: r)
  | _ => false
def hasCdEnd : T → Bool
  | 93 :: 93 :: 62 :: _ => true
  | _ :: r => hasCdEnd r
  | [] => false
/-- `for a_name in attrs.keys(): ...` (:898-901) -/
def putAttrs (h : H) : List (T × Nat) → T → T
  | [], t => t
  | (k, a) :: r, t => putAttrs h r (t ++ (cs " " ++ k ++ cs "=\"") ++ escData (h.nd a).data true ++ cs "\"")
def eachW (f : Nat → W → Wr) : List Nat → W → Wr
  | [], w => (.ok (), w)
  | c :: r, w => wbnd (f c w) (eachW f r)
def quoted (l r : String) (t : T) : T := cs l ++ t ++ cs r
/-- What `StringIO.write(None)` raises (Modules/_io/stringio.c) -/
def noText : E := err "TypeError" "string argument expected, got 'NoneType'"
/-- `node.writexml(writer, indent, addindent, newl)`: Element (:885-915), ProcessingInstruction (:1028-1029), Text (:1128-1129), Comment (:1223-1226), CDATASection (:1235-1238), DocumentType (:1368-1380), Document without encoding and standalone (:1830-1842). The other classes have no such method. -/
def writexml : Nat → Nat → T → T → T → W → Wr
  | 0, _, _, _, _, w => (.error outOfFuel, w)
  | n + 1, x, ind, add, nl, w =>
    let N := w.2.nd x
    match N.ty with
    | 1 =>
      let w := put (ind ++ cs "<" ++ N.name) w
      let w : W := (w.1, ensure x w.2)
      let w : W := (putAttrs w.2 (attrsOf w.2 x) w.1, w.2)
      match N.kids with
      | [] => (.ok (), put (cs "/>" ++ nl) w)
      | k :: r =>
        let w := put (cs ">") w
        wbnd (if r = [] ∧ isText (w.2.nd k).ty = true then writexml n k [] [] [] w
          else wbnd (eachW (fun c w => writexml n c (ind ++ add) add nl w) (k :: r) (put nl w)) fun w => (.ok (), put ind w)) fun w =>
        (.ok (), put (quoted "</" ">" N.name ++ nl) w)
    | 7 => (.ok (), put (ind ++ quoted "<?" "?>" (N.name ++ cs " " ++ N.data) ++ nl) w)
    | 3 => (.ok (), put (escData (ind ++ N.data ++ nl) false) w)
    | 8 => if hasPair 45 45 N.data = true then (.error (err "ValueError" "'--' is not allowed in a comment node"), w)
      else (.ok (), put (ind ++ quoted "<!--" "-->" N.data ++ nl) w)
    | 4 => if hasCdEnd N.data = true then (.error (err "ValueError" "']]>' not allowed in a CDATA section"), w)
      else (.ok (), put (quoted "<![CDATA[" "]]>" N.data) w)
    | 10 =>
      let w := put (cs "<!DOCTYPE ") w
      if N.noName = true then (.error noText, w) else
      let w := put N.name w
      let w := if full N.pub = true then put (nl ++ cs "  PUBLIC '" ++ N.pub.getD [] ++ cs "'" ++ nl ++ cs "  '" ++ N.sys.getD (cs "None") ++ cs "'") w
        else if full N.sys = true then put (nl ++ cs "  SYSTEM '" ++ N.sys.getD [] ++ cs "'") w else w
      let w := match N.sub with | some s => put (quoted " [" "]" s) w | none => w
      (.ok (), put (cs ">" ++ nl) w)
    | 9 => eachW (fun c w => writexml n c ind add nl w) N.kids (put (cs "<?xml version=\"1.0\" ?>" ++ nl) w)
    | t => (.error (err "AttributeError" ("'" ++ className t ++ "' object has no attribute 'writexml'")), w)
/-- `Document.writexml` with its last two arguments (:1830-1842) -/
def writeDoc (n x : Nat) (ind add nl : T) (enc : Option T) (alone : Option Bool) (w : W) : Wr :=
  let decl := (if full enc = true then [quoted "encoding=\"" "\"" (enc.getD [])] else []) ++
    (match alone with | some b => [quoted "standalone=\"" "\"" (cs (if b then "yes" else "no"))] | none => [])
  let line := cs "<?xml version=\"1.0\" " ++ (cs " ").intercalate decl ++ cs "?>" ++ nl
  eachW (fun c w => writexml n c ind add nl w) (w.2.nd x).kids (put line w)
/-- `toprettyxml(indent, newl, encoding, standalone)` (:52-69). `codec e` is what a TextIOWrapper with the encoding e makes of a text; none for an encoding that is not known: then the wrapper is not made and nothing is written. Without encoding the writer is a StringIO, and the result is its text; None for a text is a TypeError of the writer. `toxml(encoding, standalone)` (:49-50) is this with two empty texts. -/
def toprettyxml (codec : T → Option (T → T)) (n x : Nat) (indent newl : T) (enc : Option T) (alone : Option Bool) (h : H) : R T :=
  let code : Except E (T → T) := match enc with
    | none => .ok id
    | some e => match codec e with | some f => .ok f | none => .error ⟨"LookupError", [.s (cs "unknown encoding: " ++ e)]⟩
  match code with
  | .error e => (.error e, h)
  | .ok f => match (if (h.nd x).ty = 9 then writeDoc n x [] indent newl enc alone ([], h) else writexml n x [] indent newl ([], h)) with
    | (.error e, w) => (.error (if enc ≠ none ∧ e = noText then err "TypeError" "write() argument must be str, not None" else e), w.2)
    | (.ok (), w) => (.ok (f w.1), w.2)
def toxml (codec : T → Option (T → T)) (n x : Nat) (enc : Option T) (alone : Option Bool) (h : H) : R T := toprettyxml codec n x [] [] enc alone h
end PyLean.TextLibs.Dom
