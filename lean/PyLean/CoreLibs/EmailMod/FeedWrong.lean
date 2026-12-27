import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.EmailMod.FeedWrongDefs
import PyLean.CoreLibs.EmailMod.FeedSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/email/feedparser.py that it is named after. -/

namespace PyLean.CoreLibs.EmailMod
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (none_)

/-- `BufferedSubFile.__init__` with a StringIO that translates the ends of lines -/
theorem BufferedSubFile___init_wrong1 : Refuted (subInit_only eW) (subUniversal eW) :=
  bad (subInit_only eW), ob 1, { tape := [err "OSError" 0] }
/-- `BufferedSubFile.__init__` of a file that is closed at once -/
theorem BufferedSubFile___init_wrong2 : Refuted (subInit_only eW) (subShut eW) :=
  bad (subInit_only eW), ob 2, { tape := [ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 4), ok (ob 0), ok (ob 0)] }
/-- `BufferedSubFile.__init__`: without `StringIO(newline=_)`, as if it gave None -/
theorem BufferedSubFile___init_wrong3 : Refuted (subInit_only eW) (subInit (skip "StringIO(newline=_)" eW)) :=
  bad (subInit_only eW), ob 1, { tape := [err "OSError" 0] }
/-- `push_eof_matcher` that puts the matcher at the bottom -/
theorem BufferedSubFile_push_eof_matcher_wrong1 : Refuted (pushMatcher_only eW) (pushBottom eW) :=
  bad (pushMatcher_only eW), (ob 0, ob 5), { tape := [ok (ob 0), ok (ob 2)] }
/-- `push_eof_matcher` that forgets the others -/
theorem BufferedSubFile_push_eof_matcher_wrong2 : Refuted (pushMatcher_only eW) (pushOnly eW) :=
  bad (pushMatcher_only eW), (ob 0, ob 5), { tape := [ok (ob 0), ok (ob 2)] }
/-- `push_eof_matcher` with a new list, which others who hold the old one do not see -/
theorem BufferedSubFile_push_eof_matcher_wrong3 : Refuted (pushMatcher_only eW) (pushCopy eW) :=
  bad (pushMatcher_only eW), (ob 0, ob 5), { tape := [ok (ob 0), ok (ob 2)] }
/-- `pop_eof_matcher` from the bottom -/
theorem BufferedSubFile_pop_eof_matcher_wrong1 : Refuted (popMatcher_only eW) (popBottom eW) :=
  bad (popMatcher_only eW), ob 4, { tape := [ok (ob 4), ok (ob 4)] }
/-- `pop_eof_matcher` that leaves the matcher there -/
theorem BufferedSubFile_pop_eof_matcher_wrong2 : Refuted (popMatcher_only eW) (popPeek eW) :=
  bad (popMatcher_only eW), ob 4, { tape := [ok (ob 4), ok (ob 4)] }
/-- `BufferedSubFile.pop_eof_matcher`: without `_.pop()`, as if it gave None -/
theorem BufferedSubFile_pop_eof_matcher_wrong3 : Refuted (popMatcher_only eW) (popMatcher (skip "_.pop()" eW)) :=
  bad (popMatcher_only eW), ob 4, { tape := [ok (ob 4), ok (ob 4)] }
/-- `BufferedSubFile.close` that loses the last line without an end -/
theorem BufferedSubFile_close_wrong1 : Refuted (subClose_only eW) (closeLoses eW) :=
  bad (subClose_only eW), ob 3, { tape := [ok (ob 2), ok (ob 0), ok (ob 4), err "OSError" 0] }
/-- `BufferedSubFile.close`: without `_.seek(_)`, as if it gave None -/
theorem BufferedSubFile_close_wrong2 : Refuted (subClose_only eW) (subClose (skip "_.seek(_)" eW)) :=
  bad (subClose_only eW), ob 1, { tape := [ok (ob 0), err "OSError" 0] }
/-- `BufferedSubFile.close`: the arguments of `_.seek(_)` the other way round -/
theorem BufferedSubFile_close_wrong3 : Refuted (subClose_only eW) (subClose (turn "_.seek(_)" eW)) :=
  bad (subClose_only eW), ob 1, { tape := [ok (ob 0), err "OSError" 0] }
/-- `BufferedSubFile.readline` that asks the matchers from the first to the last -/
theorem BufferedSubFile_readline_wrong1 : Refuted (subReadline_only eW fuel) (readOldest eW fuel) :=
  bad (subReadline_only eW fuel), ob 0, { tape := [ok (ob 2), yes, ok (ob 4), ok (ob 5), ok (ob 2), ok (ob 2), ok (ob 5), no] }
/-- `BufferedSubFile.readline` that does not put the line back at a false end -/
theorem BufferedSubFile_readline_wrong2 : Refuted (subReadline_only eW fuel) (readLoses eW fuel) :=
  bad (subReadline_only eW fuel), ob 3, { tape := [ok (ob 0), yes, ok (ob 5), ok (ob 5), ok (ob 0), ok (ob 1), ok (ob 5), item (ob 3), ok (ob 0), yes, ok (ob 5), ok (ob 2)] }
/-- `BufferedSubFile.readline`: the opposite of each truth of an object -/
theorem BufferedSubFile_readline_wrong3 : Refuted (subReadline_only eW fuel) (subReadline (denyAll eW) fuel) :=
  bad (subReadline_only eW fuel), ob 0, { tape := [ok (ob 0), no, ok (ob 4), yes] }
/-- `unreadline` at the end of the lines -/
theorem BufferedSubFile_unreadline_wrong1 : Refuted (unreadline_only eW) (unreadEnd eW) :=
  bad (unreadline_only eW), (ob 4, ob 3), { tape := [ok (ob 5), ok (ob 3)] }
/-- `unreadline` that takes NeedMoreData for a line -/
theorem BufferedSubFile_unreadline_wrong2 : Refuted (unreadline_only eW) (unreadAny eW) :=
  bad (unreadline_only eW), (ob 2, gl "NeedMoreData"), { tape := [] }
/-- `unreadline` that does nothing for the empty text -/
theorem BufferedSubFile_unreadline_wrong3 : Refuted (unreadline_only eW) (unreadTrue eW) :=
  bad (unreadline_only eW), (ob 4, ob 3), { tape := [ok (ob 5), ok (ob 3)] }
/-- `push` that waits for a `\n`, also after a `\r` -/
theorem BufferedSubFile_push_wrong1 : Refuted (subPush_only eW) (pushNewline eW) :=
  bad (subPush_only eW), (ob 4, ob 4), { tape := [err "OSError" 2] }
/-- `push` that takes a last line for complete, whatever its end -/
theorem BufferedSubFile_push_wrong2 : Refuted (subPush_only eW) (pushWhole eW) :=
  bad (subPush_only eW), (ob 5, ob 5), { tape := [ok (ob 3), ok (ob 4), yes, ok (ob 5), ok (ob 5), ok (ob 2), ok (ob 3), ok (ob 0), ok (ob 4), ok (ob 1), ok (ob 2), err "OSError" 2] }
/-- `BufferedSubFile.push`: the opposite of what `_ in _` says -/
theorem BufferedSubFile_push_wrong3 : Refuted (subPush_only eW) (subPush (deny "_ in _" eW)) :=
  bad (subPush_only eW), (ob 2, ob 2), { tape := [ok (ob 4), ok (ob 3), no, no] }
/-- `pushlines` in front of the lines that are there -/
theorem BufferedSubFile_pushlines_wrong1 : Refuted (pushLines_only eW) (linesFront eW) :=
  bad (pushLines_only eW), (ob 2, ob 5), { tape := [ok (ob 1), ok (ob 1)] }
/-- `pushlines` that puts the list in as one line -/
theorem BufferedSubFile_pushlines_wrong2 : Refuted (pushLines_only eW) (linesOne eW) :=
  bad (pushLines_only eW), (ob 2, ob 5), { tape := [ok (ob 1), ok (ob 1)] }
/-- `pushlines` that replaces the lines that are there -/
theorem BufferedSubFile_pushlines_wrong3 : Refuted (pushLines_only eW) (linesSet eW) :=
  bad (pushLines_only eW), (ob 2, ob 5), { tape := [ok (ob 1), ok (ob 1)] }
/-- `__iter__` over the lines that are there now -/
theorem BufferedSubFile___iter_wrong1 : Refuted (subIter_only eW) (iterLines eW) :=
  bad (subIter_only eW), ob 4, { tape := [] }
/-- `__next__` that also ends at NeedMoreData -/
theorem BufferedSubFile___next_wrong1 : Refuted (subNext_only eW) (nextEnds eW) :=
  bad (subNext_only eW), ob 4, { tape := [ok (gl "NeedMoreData"), no] }
/-- `BufferedSubFile.__next__`: the opposite of what `_ == _` says -/
theorem BufferedSubFile___next_wrong2 : Refuted (subNext_only eW) (subNext (deny "_ == _" eW)) :=
  bad (subNext_only eW), ob 5, { tape := [ok (tx "")] }
/-- `BufferedSubFile.__next__`: without `_.readline()`, as if it gave None -/
theorem BufferedSubFile___next_wrong3 : Refuted (subNext_only eW) (subNext (skip "_.readline()" eW)) :=
  bad (subNext_only eW), ob 5, { tape := [ok (tx "")] }
/-- `FeedParser.__init__` that does not try the factory -/
theorem FeedParser___init_wrong1 : Refuted (feedInit_only eW) (initUntried eW) :=
  bad (feedInit_only eW), (ob 4, some (ob 5), some (ob 3)), { tape := [ok (ob 3), ok (ob 5), ok (ob 3), err "OSError" 1] }
/-- `FeedParser.__init__`: without `_(policy=_)`, as if it gave None -/
theorem FeedParser___init_wrong2 : Refuted (feedInit_only eW) (feedInit (skip "_(policy=_)" eW)) :=
  bad (feedInit_only eW), (ob 0, some (ob 0), none), { tape := [ok (ob 1), ok (ob 1), ok (ob 1), ok (ob 5), err "OSError" 0] }
/-- `FeedParser.__init__`: the arguments of `_(policy=_)` the other way round -/
theorem FeedParser___init_wrong3 : Refuted (feedInit_only eW) (feedInit (turn "_(policy=_)" eW)) :=
  bad (feedInit_only eW), (ob 0, some (ob 0), none), { tape := [ok (ob 1), ok (ob 1), ok (ob 1), ok (ob 5), err "OSError" 0] }
/-- `_set_headersonly` that sets False -/
theorem FeedParser__set_headersonly_wrong1 : Refuted (setHeadersonly_only eW) (headersonlyFalse eW) :=
  bad (setHeadersonly_only eW), ob 5, { tape := [ok (ob 1)] }
/-- `feed` that only stores the data -/
theorem FeedParser_feed_wrong1 : Refuted (feed_only eW) (feedStores eW) :=
  bad (feed_only eW), (ob 1, ob 1), { tape := [ok (ob 3), ok (ob 4), ok (ob 4)] }
/-- `FeedParser.feed`: without `_.push(_)`, as if it gave None -/
theorem FeedParser_feed_wrong2 : Refuted (feed_only eW) (feed (skip "_.push(_)" eW)) :=
  bad (feed_only eW), (ob 1, ob 1), { tape := [ok (ob 3), ok (ob 4), ok (ob 4)] }
/-- `FeedParser.feed`: the arguments of `_.push(_)` the other way round -/
theorem FeedParser_feed_wrong3 : Refuted (feed_only eW) (feed (turn "_.push(_)" eW)) :=
  bad (feed_only eW), (ob 1, ob 1), { tape := [ok (ob 3), ok (ob 4), ok (ob 4)] }
/-- `_call_parse` that drops every exception -/
theorem FeedParser__call_parse_wrong1 : Refuted (callParse_only eW) (callQuiet eW) :=
  bad (callParse_only eW), ob 1, { tape := [err "OSError" 2] }
/-- `_call_parse` that lets StopIteration through -/
theorem FeedParser__call_parse_wrong2 : Refuted (callParse_only eW) (callLoud eW) :=
  bad (callParse_only eW), ob 3, { tape := [err "StopIteration" 1] }
/-- `FeedParser._call_parse`: without `_._parse()`, as if it gave None -/
theorem FeedParser__call_parse_wrong3 : Refuted (callParse_only eW) (callParse (skip "_._parse()" eW)) :=
  bad (callParse_only eW), ob 4, { tape := [ok (ob 5)] }
/-- `close` that does not look at the stack -/
theorem FeedParser_close_wrong1 : Refuted (feedClose_only eW) (closeUnchecked eW) :=
  bad (feedClose_only eW), ob 2, { tape := [ok (ob 0), ok (ob 1), ok (ob 1), ok (ob 4), ok (ob 4), yes] }
/-- `FeedParser.close`: the opposite of what `_ == _` says -/
theorem FeedParser_close_wrong2 : Refuted (feedClose_only eW) (feedClose (deny "_ == _" eW)) :=
  bad (feedClose_only eW), ob 3, { tape := [ok (ob 0), ok (ob 1), ok (ob 4), ok (ob 0), ok (ob 5), no, ok (ob 4), no] }
/-- `FeedParser.close`: without `_.close()`, as if it gave None -/
theorem FeedParser_close_wrong3 : Refuted (feedClose_only eW) (feedClose (skip "_.close()" eW)) :=
  bad (feedClose_only eW), ob 3, { tape := [ok (ob 0), err "OSError" 2] }
/-- `_new_message` that is not attached to the message around it -/
theorem FeedParser__new_message_wrong1 : Refuted (newMessage_only eW) (newAlone eW) :=
  bad (newMessage_only eW), ob 4, { tape := [ok (ob 1), yes, ok (ob 0), ok none_, ok (ob 0), err "OSError" 0] }
/-- `FeedParser._new_message`: the opposite of what `_ == _` says -/
theorem FeedParser__new_message_wrong2 : Refuted (newMessage_only eW) (newMessage (deny "_ == _" eW)) :=
  bad (newMessage_only eW), ob 4, { tape := [ok (ob 1), yes, ok (ob 1), ok (ob 4), yes, ok none_, ok (ob 3), no, ok (ob 4), no, ok (ob 2), ok (ob 1), ok (ob 4), ok (ob 3)] }
/-- `FeedParser._new_message`: without `_._factory()`, as if it gave None -/
theorem FeedParser__new_message_wrong3 : Refuted (newMessage_only eW) (newMessage (skip "_._factory()" eW)) :=
  bad (newMessage_only eW), ob 5, { tape := [ok (ob 3), yes, err "OSError" 2] }
/-- `_pop_message` that leaves the message current -/
theorem FeedParser__pop_message_wrong1 : Refuted (popMessage_only eW) (popStays eW) :=
  bad (popMessage_only eW), ob 4, { tape := [ok (ob 0), ok (ob 0), ok (ob 1), no, ok (ob 1)] }
/-- `FeedParser._pop_message`: the opposite of each truth of an object -/
theorem FeedParser__pop_message_wrong2 : Refuted (popMessage_only eW) (popMessage (denyAll eW)) :=
  bad (popMessage_only eW), ob 4, { tape := [ok (ob 0), ok (ob 0), ok (ob 1), no, ok (ob 1)] }
/-- `FeedParser._pop_message`: without `_.pop()`, as if it gave None -/
theorem FeedParser__pop_message_wrong3 : Refuted (popMessage_only eW) (popMessage (skip "_.pop()" eW)) :=
  bad (popMessage_only eW), ob 4, { tape := [ok (ob 4), err "OSError" 2] }
/-- `_parsegen` that takes message/delivery-status for one message, as any message/* -/
theorem FeedParser__parsegen_wrong1 : Refuted (parsegen_only eW fuel) (parseStatusAsOne eW fuel) :=
  bad (parsegen_only eW fuel), ob 5, { tape := [ok (ob 0), ok (ob 5), ok (ob 3), no, ok (ob 1), ok (boolV false), ok (ob 5), err "ValueError" 1] }
/-- `_parsegen` that parses the body even with `_headersonly` -/
theorem FeedParser__parsegen_wrong2 : Refuted (parsegen_only eW fuel) (parseAlways eW fuel) :=
  bad (parsegen_only eW fuel), ob 5, { tape := [ok (ob 2), ok (ob 0), ok (ob 2), no, ok (ob 2), err "OSError" 1] }
/-- `FeedParser._parsegen`: the opposite of what `_ == _` says -/
theorem FeedParser__parsegen_wrong3 : Refuted (parsegen_only eW fuel) (parsegen (deny "_ == _" eW) fuel) :=
  bad (parsegen_only eW fuel), ob 2, { tape := [ok (ob 0), ok (ob 0), ok (ob 1), no, ok (ob 4), ok (boolV false), ok (ob 1), ok (tx "x/y"), err "OSError" 0] }
/-- `_parse_headers` that forgets the last header -/
theorem FeedParser__parse_headers_wrong1 : Refuted (parseHeaders_only eW) (headersNoLast eW) :=
  bad (parseHeaders_only eW), (ob 3, [ob 2]), { tape := [ok (ob 3), no, ok (ob 2), no, is 1, ok (ob 4), no] }
/-- `_parse_headers` that takes every line for one in the middle -/
theorem FeedParser__parse_headers_wrong2 : Refuted (parseHeaders_only eW) (headersMiddle eW) :=
  bad (parseHeaders_only eW), (ob 4, [ob 2]), { tape := [ok (ob 2), no, ok (ob 5), yes, err "OSError" 2] }
/-- `FeedParser._parse_headers`: the opposite of what `_ in _` says -/
theorem FeedParser__parse_headers_wrong3 : Refuted (parseHeaders_only eW) (parseHeaders (deny "_ in _" eW)) :=
  bad (parseHeaders_only eW), (ob 4, [ob 0]), { tape := [ok (ob 0), no, ok (ob 3), no, is (-1)] }
/-- `_parse_headers` whose AssertionError has another text -/
theorem FeedParser__parse_headers_wrong4 : Refuted (parseHeaders_only eW) (parseHeaders (text' "_parse_headers fed line with no : and no leading WS" "" eW)) :=
  bad (parseHeaders_only eW), (ob 4, [ob 0]), { tape := [ok (ob 0), no, ok (ob 3), no, is (-1)] }
/-- `BytesFeedParser.feed` that fails for bytes that are not ascii -/
theorem BytesFeedParser_feed_wrong1 : Refuted (bytesFeed_only eW) (bytesStrict eW) :=
  bad (bytesFeed_only eW), (ob 0, ob 3), { tape := [ok (ob 1), ok (ob 2)] }
/-- `BytesFeedParser.feed`: without `_.decode(_, _)`, as if it gave None -/
theorem BytesFeedParser_feed_wrong2 : Refuted (bytesFeed_only eW) (bytesFeed (skip "_.decode(_, _)" eW)) :=
  bad (bytesFeed_only eW), (ob 0, ob 3), { tape := [ok (ob 1), ok (ob 2)] }
/-- `BytesFeedParser.feed`: the arguments of `_.decode(_, _)` the other way round -/
theorem BytesFeedParser_feed_wrong3 : Refuted (bytesFeed_only eW) (bytesFeed (turn "_.decode(_, _)" eW)) :=
  bad (bytesFeed_only eW), (ob 0, ob 3), { tape := [ok (ob 1), ok (ob 2)] }
end PyLean.CoreLibs.EmailMod
