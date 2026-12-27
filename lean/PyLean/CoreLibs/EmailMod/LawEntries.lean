import PyLean.Registry
import PyLean.CoreLibs.EmailMod.HeadLaws
import PyLean.CoreLibs.EmailMod.PushLaws
import PyLean.CoreLibs.EmailMod.BoundaryLaws
import PyLean.CoreLibs.EmailMod.WalkLaw
import PyLean.CoreLibs.EmailMod.ReadLaw
import PyLean.CoreLibs.EmailMod.ParamLaw

/-! Laws of the email package -/

namespace PyLean.CoreLibs.EmailMod
open PyLean.Registry
def lawWorld : String := "The mirrored body, the same as that of the row, runs in a world (`LawWorld.lean`) whose steps answer as Python does; that they do is an assumption, tested on CPython by difftest/corelibs_email_laws.py. "

def lawEntries : List Entry := [
  { id := "email-headers-compute-law", pyFile := "Lib/email/message.py", pyFns := ["Message.__delitem__", "Message.get_all", "Message.get", "Message.__contains__", "Message.keys", "Message.values", "Message.items", "Message.__setitem__", "Message.replace_header"]
    statement := "The headers of a message are a list of names and values, and two names are the same if `lower()` of both is equal. For every such list, every name, value and policy: `del` leaves the list without the headers of the name. `get_all` gives their values, each as the policy reads it, in order, or failobj if there are none. `get` gives the first of them or failobj. `in` says whether there is one. `keys`, `values` and `items` give all names, values and pairs in order. Setting a header adds one at the end, with the value that the policy stores; a ValueError, and no change, if the policy has a maximum that is not 0 and there are as many of the name already. `replace_header` gives the first of the name the new value, under its old name and in its place; a KeyError with the lowered name, and no change, if there is none."
    source := "Lib/email/message.py:433-516, 541-557 and 589-602; Doc/library/email.message.rst", status := .proven, prop := ``HeadersCompute, thm := some ``headersCompute_proven
    notes := lawWorld ++ "Limits: `lower`, the maximum and what the policy makes of a value are any functions; they do not raise or change the message, and the stored name is the given one, as in the policies of the package (a policy that refuses a name or value raises before anything is changed). The text of the ValueError is not said here. Direct test: email-headers-law." },
  { id := "email-headers-multimap-law", pyFile := "Lib/email/message.py", pyFns := ["Message.__delitem__", "Message.get_all", "Message.__contains__", "Message.__setitem__", "Message.replace_header"]
    statement := "The headers are a multimap whose names do not look at the case and which keeps its order. Names that differ only in the case have the same values. After `del` none of the name are left, all values of other names are, and the rest is in its old order. A header that is set comes after all others of its name, and changes no other name. A name is in the message exactly if it has a value. `replace_header` refuses exactly a name without a value; else all names and their order stay, the values of all other names stay, and of the name itself only the first value is new."
    source := "Doc/library/email.message.rst:38-42", status := .proven, prop := ``HeadersMultimap, thm := some ``headersMultimap_proven
    notes := "About the functions on lists that email-headers-compute-law proves the bodies to compute, with the limits said there. Direct test: email-headers-law." },
  { id := "email-pieces-lines-law", pyFile := "Lib/email/feedparser.py", pyFns := ["BufferedSubFile.push", "BufferedSubFile.close"]
    statement := "A text may be fed in any pieces. For every list of pieces, empty ones too, there are the lines that each `push` puts at the end of the list for the reader and those that `close` puts there. They depend only on the pieces, not on what is on the list or on what a reader does to the list between the pieces. All of them together, in order, are the lines of the whole text, where a line ends with `\\r\\n`, `\\n` or `\\r` and a last line may have no end. So a `\\r\\n` that is cut in two is one end of a line. After `close` nothing is left in the buffer."
    source := "Lib/email/feedparser.py:71-77 and 102-121; Doc/library/email.parser.rst:97-104", status := .proven, prop := ``PiecesGiveTheLines, thm := some ``piecesGiveTheLines_proven
    notes := lawWorld ++ "`_partial` is a StringIO(newline='') with its text and its place; `pushlines` is a step that adds the lines, which `pushLines_computes` proves of its body. `lines_whole`: the lines joined are the text, so no character is lost here. Limits: this is about the lines, not the whole message; email-read-law goes on from here. That the message is the same too is only tested (email-pieces-unproved: random well-formed, damaged and nested texts, defects compared), and open. Direct test: email-push-law." },
  { id := "email-read-law", pyFile := "Lib/email/feedparser.py", pyFns := ["BufferedSubFile.readline"]
    statement := "What the parser reads does not depend on the pieces. For every state of the buffer, all matchers of the end and every way to cut the rest of the text into pieces: a read of the parser, which yields NeedMoreData and asks again as long as there is no line, gives the next line of the whole text, and exactly this line is gone from what is still to be read. At the end of the text, or if one of the matchers on the stack takes the line, it gives '' and nothing is gone. `readline` itself gives '' for a closed buffer without lines, NeedMoreData for an open one, '' for a line that a matcher takes, which stays, and else the first line."
    source := "Lib/email/feedparser.py:79-95, and the reads in _parsegen, as 374-378", status := .proven, prop := ``ReadLaw, thm := some ``readLaw_proven
    notes := lawWorld ++ "The caller feeds the next piece when the parser yields, and closes it after the last one; what `push` and `close` then add is what email-pieces-lines-law proves of their bodies. The matchers are any functions of the line. Limits: one read, not the whole of `_parsegen`; that the message is the same for all pieces is only tested (email-pieces-unproved), and open. Direct test: email-read-law." },
  { id := "email-boundary-law", pyFile := "Lib/email/generator.py", pyFns := ["Generator._make_boundary"]
    statement := "For every text and every random token: with more passes than four times the lines of the text the search ends, and it gives a boundary b such that no line of the text is `--b` or `--b--`, with or without a `\\r` after it. It is the first such one of the token between `=` signs and then this with `.0`, `.1` and so on after it: each one before it is on a line of the text."
    source := "Lib/email/generator.py:385-400", status := .proven, prop := ``BoundaryIsNoLine, thm := some ``boundaryIsNoLine_proven
    notes := lawWorld ++ "What the pattern `^--`, the escaped boundary, `(--)?\\r?$` finds with re.MULTILINE is part of the world: a piece between two `\\n` that is one of these four lines. Limits: `re` itself and the format of the number are not looked at; a line `--b` with blanks after it, which the parser takes for a boundary line too, is not looked for by the function. Direct test: email-boundary-law." },
  { id := "email-walk-law", pyFile := "Lib/email/iterators.py", pyFns := []
    statement := "For every tree of messages, of any depth and width, `walk` gives the messages at a list of places in which every place of the tree is, none twice; a message comes before all messages inside it, and those before all of later parts."
    source := "Lib/email/iterators.py:20-28; Doc/library/email.message.rst:472-477", status := .proven, prop := ``WalkOnceInOrder, thm := some ``walkOnceInOrder_proven
    notes := lawWorld ++ "The generator is modelled by the list of what it gives. Limits: the tree does not change while it is walked. The row of `walk` in iterators.py is not claimed by this entry. Direct test: email-walk-law." },
  { id := "email-related-empty", pyFile := "Lib/email/message.py", pyFns := ["MIMEPart.iter_attachments"]
    statement := "For every multipart/related without a parameter start and every list of its parts, `iter_attachments` ends without an exception."
    source := "Lib/email/message.py:1074-1127; Doc/library/email.message.rst:571-585", status := .refuted, prop := ``RelatedNeverRaises, thm := some ``relatedNeverRaises_refuted, bug := some "corelibs-email-related-empty"
    notes := lawWorld ++ "Without parts it is an IndexError of `parts.pop(0)`. `related_some` proves that with one part or more all but the first are given (test: email-related-law)." },
  { id := "email-param-backslash", pyFile := "Lib/email/message.py", pyFns := ["_parseparam"]
    statement := "For every value: if a parameter with this value in quotes, with a backslash before each backslash and quote as `utils.quote` puts it, and a second parameter are written after each other, `_parseparam` finds these two."
    source := "Lib/email/message.py:73-96", status := .refuted, prop := ``WrittenIsFound, thm := some ``writtenIsFound_refuted, bug := some "corelibs-email-param-backslash"
    notes := lawWorld ++ "With the value `x\\` both become one parameter. Limits of this world: `lower` and `strip` know ascii only. For all other values it holds: email-quoted-law." },
  { id := "email-quoted-law", pyFile := "Lib/email/message.py", pyFns := ["_parseparam"]
    statement := "For every value that does not end in a backslash, with any quotes, semicolons and other backslashes in it: if a parameter with this value, quoted as `utils.quote` does it, and a second parameter are written after each other, `_parseparam` finds exactly these two."
    source := "Lib/email/message.py:73-96", status := .proven, prop := ``QuotedIsFound, thm := some ``quotedIsFound_proven
    notes := lawWorld ++ "email-param-backslash is the case that is left out. Limits: the names are `a` and `b` and the second value is `y`; the split alone, not `set_param` and `get_param`. That `get_param` reads what `set_param` writes, after any further `set_param` and `del_param`, is only tested for these values (email-params-unproved), and open. Direct test: email-quoted-law." },
  { id := "email-epilogue-lost", pyFile := "Lib/email/feedparser.py", pyFns := ["FeedParser._parsegen"]
    statement := "For every multipart in which the end boundary comes before any start boundary: the lines before it and those after it are in the payload and the epilogue of the message."
    source := "Lib/email/feedparser.py:423-433; Doc/library/email.message.rst:721-726", status := .refuted, prop := ``RestIsKept, thm := some ``restIsKept_refuted, bug := some "corelibs-email-epilogue-lost"
    notes := lawWorld ++ "The part of the body that runs here is `noStart`; the epilogue is always empty and the text after the end boundary is in no part. So it is false that a parsed message has every character of its text. A header line that begins with a colon (feedparser.py:519-522) is dropped too, with an InvalidHeaderDefect that does not have the text. That every word is kept in all other cases, a defect included, is only tested (email-lossless-unproved). Also only tested: parse after flatten gives the same tree, and flatten after parse the same text, for messages in the normal form that is said in email-roundtrip-unproved." }
]
end PyLean.CoreLibs.EmailMod
