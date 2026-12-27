import PyLean.Registry
import PyLean.CoreLibs.EmailRest.MsgWorld

/-! What is known of the message as a whole: the law of the pieces, and three statements that are open -/

namespace PyLean.CoreLibs.EmailRest
open PyLean.Registry
open PyLean.CoreLibs.EmailMod
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

/-- The law of the pieces, for any parser `f` -/
def PiecesLawOf (f : ∀ {X : Type}, World X Val → (Val → T → Bool) → Nat → Nat → Val → List T → X → Except Val Val × X) : Prop := ∀ {X : Type} (E : World X Val) (m : Val → T → Bool) (self : Val) (x : X) (ds ds' : List T) (n n' k k' : Nat), ds.flatten = ds'.flatten →
  (f E m n k self ds x).1 ≠ .error tooLongV → (f E m n' k' self ds' x).1 ≠ .error tooLongV → f E m n k self ds x = f E m n' k' self ds' x
example : PiecesLawOf @feedParse := piecesGiveTheMessage_proven
/-- A wrong parser: each piece is cut into lines alone, so a line in two pieces is two lines. -/
def feedEach {X : Type} (E : World X Val) (m : Val → T → Bool) (n k : Nat) (self : Val) (pieces : List T) (x : X) : Except Val Val × X :=
  let r := (do genAt E m n k self; feedClose (worldP E (call0 E m)) self) (x, ⟨pieces.flatMap linesOf, [], true, [], []⟩)
  (r.1, r.2.1)
def ended? : Except Val Val → Bool | .ok _ => true | _ => false
theorem ended?_ne {r : Except Val Val} (h : ended? r = true) : r ≠ .error tooLongV := by intro e; rw [e] at h; cases h
theorem feedEach_wrong : ¬PiecesLawOf @feedEach := by
  intro h
  have := h (msgOut simpleKinds).W matcher (.obj "self") ⟨{}, []⟩ [cs "a: bc\n"] [cs "a: b", cs "c\n"] 20 20 3 3 (by decide +kernel) (ended?_ne (by decide +kernel)) (ended?_ne (by decide +kernel))
  have := congrArg (fun r => r.2.s.msgs.map (·.heads)) this
  revert this; decide +kernel

def restLaws : List Entry := [
  { id := "email-pieces-message-law", pyFile := "Lib/email/feedparser.py", pyFns := ["FeedParser._parsegen", "FeedParser._parse_headers", "FeedParser.close", "BufferedSubFile.readline"]
    statement := "A text may be fed to a parser in any pieces. For every outside that does not see the buffer, all matchers of an end of the parts, and all two lists of pieces of the same text: if both runs of the parser, fed with one piece after the other and closed, end within their numbers of passes and of parts inside parts, they give the same value or raise the same exception, and leave everything outside in the same state: so all messages with their headers, payloads, preambles, epilogues and defects, in the same order of all steps, are the same."
    source := "Lib/email/feedparser.py:173-541; Doc/library/email.parser.rst:97-104", status := .proven, prop := ``PiecesGiveTheMessage, thm := some ``piecesGiveTheMessage_proven
    notes := "The mirrored bodies of `_parsegen`, for each depth of parts, of `_parse_headers` and of `close` run on the buffer of email-read-law; every other step (the methods of messages and of the policy, the patterns) goes to an outside that is any function of the arguments and of its own state. A matcher of an end is any function of the line. Assumptions: the outside does not touch the buffer; a caller feeds the next piece exactly when the parser yields and closes it after the last; the generator is run where the caller of the model asks for more, so what a caller does to the message between two pieces is not covered. `feedEach_wrong` refutes the law for a parser that cuts each piece into lines alone. Direct test: email-pieces-law." },
  { id := "email-lossless-open", pyFile := "Lib/email/feedparser.py", pyFns := []
    statement := "Nothing is lost outside of the known cases. For every way to read the type and the boundary, in which the boundary stands in the value of a header, and every text in which no line begins with a colon: if the parser ends, and no message of the tree has the defect that its start boundary was not found, then each word of the text (letters and digits, with none next to it) is in a text that some message of the tree holds: a name or value of a header, the payload, the preamble, the epilogue, the unix line or the line of a defect."
    source := "Lib/email/feedparser.py:219-541", status := .open, prop := ``NothingIsLost
    notes := "Not proven; only tested on CPython (email-lossless-unproved), on texts of random lines with any line ends. The two exclusions are the known losses: corelibs-email-epilogue-lost, and the header line that begins with a colon. The parser here is the mirrored one in the outside `msgOut` (MsgWorld.lean), which answers as Message and compat32 do; the difftest `emailrest.parsed` compares its whole runs with CPython. Missing: an invariant that the lines read so far are in the tree, for each loop of `_parsegen`." },
  { id := "email-roundtrip-open", pyFile := "Lib/email/feedparser.py", pyFns := []
    statement := "Parse and flatten both ways, for a tree in normal form: every header is one line of printable ascii of at most 78 characters, its value not empty and without a blank at its ends; the headers name the kind of the node: a text, whose type has another main type than `multipart` and `message`; a message/rfc822 with one message; or a multipart/mixed whose first Content-Transfer-Encoding, if there is one, is `7bit`, `8bit` or `binary`, with at least one part and a boundary of letters and digits that begins no line of its preamble or parts; no text has a carriage return. For every such tree the parser finds the same tree in the text of the tree, without a defect. So parse after flatten gives the tree, and flatten after parse gives the text."
    source := "Lib/email/feedparser.py:219-541; Lib/email/generator.py:226-346", status := .open, prop := ``ParseOfFlat
    notes := "Not proven; only tested on CPython (email-roundtrip-unproved), with trees of the whole class, the types and boundaries that Message reads, and Generator writes the same text. In Lean the text of a tree is the function `Tree.flat`; that the mirrored bodies of Generator write this text is not proven either and is not part of the statement. Missing: both. With another Content-Transfer-Encoding a multipart gets an InvalidMultipartContentTransferEncodingDefect (feedparser.py:323-326), so without that condition the statement is false on CPython (`base64`, which the difftest `emailrest.parsed` draws too)." },
  { id := "email-params-open", pyFile := "Lib/email/message.py", pyFns := []
    statement := "On a message whose content type is text/plain, any parameters are set one after the other with `set_param`, with names of letters, digits and `-` and values of printable ascii that are not empty and do not end in a backslash. Then `get_param` gives for every such name the value that was last set for a name that is the same in lower case, or None if there is none."
    source := "Lib/email/message.py:711-794", status := .open, prop := ``WrittenIsRead
    notes := "Not proven; only tested on CPython (email-params-unproved), with names and values of the whole class, and one run is evaluated in Lean. The mirrored bodies of set_param, get_param, get_params, _get_params_preserve, _parseparam, _formatparam and _unquotevalue run in each other; `utils.quote`, `unquote` and `decode_params` and the methods of texts are functions of MsgWorld.lean. email-param-backslash is the case that is left out. email-quoted-law is the step for the first of two parameters; missing: the same for any number of them, and the way through `decode_params`." }
]
end PyLean.CoreLibs.EmailRest
