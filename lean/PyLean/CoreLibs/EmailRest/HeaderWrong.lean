import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.EmailRest.RTape
import PyLean.CoreLibs.EmailRest.HeaderWrongDefs
import PyLean.CoreLibs.EmailRest.HeaderSpec

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

namespace PyLean.CoreLibs.EmailRest
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.TextLibs.Op (none_)

/-- A `decode_header` that keeps the white space between two encoded words -/
theorem decode_header_wrong1 : Refuted (decodeHeader_only rW EmailMod.fuel) (dhBlanks rW EmailMod.fuel) :=
  bad (decodeHeader_only rW EmailMod.fuel), (ob 1), { tape := [no, ok (ob 4), yes, ok (ob 5), ok (ob 4), item (ob 2), ok (ob 1), yes, ok (ob 4), ok (ob 2), yes, no, no, item (ob 4), ok (ob 1), yes, ok (ob 4), ok (ob 2), yes, yes, ok (ob 5), ok (tx "b"), ok (ob 2), ok (ob 4)] }
/-- A `decode_header` that puts neighbours without a charset together with no blank between -/
theorem decode_header_wrong2 : Refuted (decodeHeader_only rW EmailMod.fuel) (dhGlue rW EmailMod.fuel) :=
  bad (decodeHeader_only rW EmailMod.fuel), (ob 1), { tape := [no, ok (ob 1), yes, ok (ob 0), ok (ob 1), item (ob 4), ok (ob 4), yes, ok (ob 0), ok (ob 4), yes, yes] }
/-- A `decode_header` that does not add the `=` that are missing -/
theorem decode_header_wrong3 : Refuted (decodeHeader_only rW EmailMod.fuel) (dhPad rW EmailMod.fuel) :=
  bad (decodeHeader_only rW EmailMod.fuel), (ob 0), { tape := [no, ok (ob 2), yes, ok (ob 5), ok (ob 4), item (ob 3), ok (ob 0), yes, ok (ob 4), ok (ob 4), yes, yes, ok (ob 0), ok (ob 0), ok (ob 0), ok (tx "b")] }
/-- A `decode_header` that does not have the step `hasattr(_, '_chunks')`, as if it gave None, no or 0 -/
theorem decode_header_wrong4 : Refuted (decodeHeader_only rW EmailMod.fuel) (decodeHeader (skip "hasattr(_, '_chunks')" rW) EmailMod.fuel) :=
  bad (decodeHeader_only rW EmailMod.fuel), (ob 2), { tape := [] }
/-- A `make_header` that makes `USASCII` of a charset that is None -/
theorem make_header_wrong1 : Refuted (makeHeader_only rW EmailMod.fuel) (mhAscii rW EmailMod.fuel) :=
  bad (makeHeader_only rW EmailMod.fuel), (ob 2, some (none_), some (ob 2), none), { tape := [ok (ob 0), ok (ob 5), item (ob 1), ok (tupV [ob 5, none_])] }
/-- A `make_header` that leaves out the parts without a charset -/
theorem make_header_wrong2 : Refuted (makeHeader_only rW EmailMod.fuel) (mhSkip rW EmailMod.fuel) :=
  bad (makeHeader_only rW EmailMod.fuel), (ob 2, some (none_), some (ob 2), none), { tape := [ok (ob 0), ok (ob 5), item (ob 1), ok (tupV [ob 5, none_])] }
/-- A `make_header` that does not have the step `isinstance(_, Charset)`, as if it gave None, no or 0 -/
theorem make_header_wrong3 : Refuted (makeHeader_only rW EmailMod.fuel) (makeHeader (skip "isinstance(_, Charset)" rW) EmailMod.fuel) :=
  bad (makeHeader_only rW EmailMod.fuel), (ob 3, some (none_), none, none), { tape := [ok (ob 5), ok (ob 2), item (ob 1), ok (tupV [ob 3, tx "unknown-8bit"])] }
/-- A `Header.__init__` that takes 76 as the line length where none is given -/
theorem Header___init___wrong1 : Refuted (headerInit_only rW) (hiZero rW) :=
  bad (headerInit_only rW), ⟨ob 4, some (none_), none, some (none_), none, some (ob 0), some (ob 3)⟩, { tape := [] }
/-- A `Header.__init__` that forgets the blank after the colon of the header's name -/
theorem Header___init___wrong2 : Refuted (headerInit_only rW) (hiColon rW) :=
  bad (headerInit_only rW), ⟨ob 2, some (none_), some (ob 3), some (none_), some (ob 4), some (none_), some (none_)⟩, { tape := [] }
/-- A `Header.__init__` that does not have the step `_chunks`, as if it gave None, no or 0 -/
theorem Header___init___wrong3 : Refuted (headerInit_only rW) (headerInit (skip "_chunks" rW)) :=
  bad (headerInit_only rW), ⟨ob 4, some (none_), none, some (none_), none, some (ob 0), some (ob 3)⟩, { tape := [] }
/-- A `Header.__str__` that puts a blank between any two chunks -/
theorem Header___str___wrong1 : Refuted (headerStr_only rW EmailMod.fuel) (hsAlways rW EmailMod.fuel) :=
  bad (headerStr_only rW EmailMod.fuel), (ob 2), { tape := [ok (ob 0), ok (ob 3), ok (ob 3), item (ob 4), ok (tupV [ob 0, tx "utf-8"])] }
/-- A `Header.__str__` that joins the chunks with nothing between -/
theorem Header___str___wrong2 : Refuted (headerStr_only rW EmailMod.fuel) (hsNever rW EmailMod.fuel) :=
  bad (headerStr_only rW EmailMod.fuel), (ob 2), { tape := [ok (ob 0), ok (ob 3), ok (ob 3), item (ob 4), ok (tupV [ob 0, tx "utf-8"])] }
/-- A `Header.__str__` that takes the opposite of each truth of an object -/
theorem Header___str___wrong3 : Refuted (headerStr_only rW EmailMod.fuel) (headerStr (denyAll rW) EmailMod.fuel) :=
  bad (headerStr_only rW EmailMod.fuel), (ob 2), { tape := [ok (ob 0), ok (ob 3), ok (ob 3), item (ob 4), ok (tupV [ob 0, tx "utf-8"])] }
/-- A `Header.__eq__` that has its own text at the left -/
theorem Header___eq___wrong1 : Refuted (headerEq_only rW) (heTurned rW) :=
  bad (headerEq_only rW), (ob 1, ob 5), { tape := [] }
/-- A `Header.__eq__` that compares the texts of both, so that a header is equal to any object with that text -/
theorem Header___eq___wrong2 : Refuted (headerEq_only rW) (heText rW) :=
  bad (headerEq_only rW), (ob 1, ob 5), { tape := [] }
/-- A `Header.__eq__` that does not have the step `_ == _`, as if it gave None, no or 0 -/
theorem Header___eq___wrong3 : Refuted (headerEq_only rW) (headerEq (skip "_ == _" rW)) :=
  bad (headerEq_only rW), (ob 1, ob 5), { tape := [] }
/-- A `Header.append` that takes utf-8 for every text that the charset cannot encode -/
theorem Header_append_wrong1 : Refuted (headerAppend_only rW) (haUtf8 rW) :=
  bad (headerAppend_only rW), (ob 5, ob 4, none, some (none_)), { tape := [ok (ob 1), yes, ok (ob 5), yes, yes, err "UnicodeEncodeError" 0] }
/-- A `Header.append` that stores the text before it is tested, so that it stays when an exception is raised -/
theorem Header_append_wrong2 : Refuted (headerAppend_only rW) (haLate rW) :=
  bad (headerAppend_only rW), (ob 1, ob 5, some (ob 5), none), { tape := [yes] }
/-- A `Header.append` that takes the object itself for its `input_codec` -/
theorem Header_append_wrong3 : Refuted (headerAppend_only rW) (headerAppend (skip1 "input_codec" rW)) :=
  bad (headerAppend_only rW), (ob 5, ob 1, some (ob 5), some (none_)), { tape := [] }
/-- A `Header._nonctext` that knows only white space -/
theorem Header__nonctext_wrong1 : Refuted (nonctext_only rW) (ncSpace rW) :=
  bad (nonctext_only rW), (ob 5, tx "a"), { tape := [] }
/-- A `Header._nonctext` that takes a quotation mark for one of the characters, and not the backslash -/
theorem Header__nonctext_wrong2 : Refuted (nonctext_only rW) (ncQuote rW) :=
  bad (nonctext_only rW), (ob 5, ob 1), { tape := [] }
/-- A `Header._nonctext` that does not have the step `_ == _`, as if it gave None, no or 0 -/
theorem Header__nonctext_wrong3 : Refuted (nonctext_only rW) (nonctext (skip "_ == _" rW)) :=
  bad (nonctext_only rW), (ob 5, ob 1), { tape := [] }
/-- A `Header.encode` that takes a line length of 0 as it is, so that every place is split -/
theorem Header_encode_wrong1 : Refuted (headerEncode2_only rW EmailMod.fuel) (enZero rW EmailMod.fuel) :=
  bad (headerEncode2_only rW EmailMod.fuel), (ob 0, some (ob 1), some (.int 0), some (none_)), { tape := [] }
/-- A `Header.encode` that gives a value with an embedded header to the caller -/
theorem Header_encode_wrong2 : Refuted (headerEncode2_only rW EmailMod.fuel) (enSilent rW EmailMod.fuel) :=
  bad (headerEncode2_only rW EmailMod.fuel), (ob 3, none, some (.int 5), none), { tape := [ok (ob 5), ok (ob 3), ok (ob 5), ok (ob 0), ok (ob 4), ok (ob 0), no, ok (ob 4), no, ok (ob 3), ok (ob 3), yes] }
/-- A `Header.encode` that does not add the transition at the end -/
theorem Header_encode_wrong3 : Refuted (headerEncode2_only rW EmailMod.fuel) (enNoTransition rW EmailMod.fuel) :=
  bad (headerEncode2_only rW EmailMod.fuel), (ob 0, some (ob 1), some (.int 0), some (none_)), { tape := [] }
/-- A `Header.encode` that takes the object itself for its `_maxlinelen` -/
theorem Header_encode_wrong4 : Refuted (headerEncode2_only rW EmailMod.fuel) (headerEncode2 (skip1 "_maxlinelen" rW) EmailMod.fuel) :=
  bad (headerEncode2_only rW EmailMod.fuel), (ob 5, none, some (none_), some (none_)), { tape := [] }
/-- A `Header._normalize` that joins the texts of a run with nothing between -/
theorem Header__normalize_wrong1 : Refuted (normalize_only rW EmailMod.fuel) (noJoin rW EmailMod.fuel) :=
  bad (normalize_only rW EmailMod.fuel), (ob 2), { tape := [ok (ob 0), ok (ob 4), item (ob 0), ok (tupV [ob 5, none_])] }
/-- A `Header._normalize` that forgets the last run -/
theorem Header__normalize_wrong2 : Refuted (normalize_only rW EmailMod.fuel) (noLast rW EmailMod.fuel) :=
  bad (normalize_only rW EmailMod.fuel), (ob 2), { tape := [ok (ob 0), ok (ob 4), item (ob 0), ok (tupV [ob 5, none_])] }
/-- A `Header._normalize` that does not have the step `_.join(_)`, as if it gave None, no or 0 -/
theorem Header__normalize_wrong3 : Refuted (normalize_only rW EmailMod.fuel) (normalize (skip "_.join(_)" rW) EmailMod.fuel) :=
  bad (normalize_only rW EmailMod.fuel), (ob 2), { tape := [ok (ob 0), ok (ob 4), item (ob 0), ok (tupV [ob 5, none_])] }
/-- A `_ValueFormatter.__init__` that counts the white space of continuation lines as one character -/
theorem _ValueFormatter___init___wrong1 : Refuted (formatterInit_only rW) (fiLen rW) :=
  bad (formatterInit_only rW), (ob 2, ob 3, ob 0, ob 5, ob 1), { tape := [] }
/-- A `_ValueFormatter.__init__` that does not count the header's name on the first line -/
theorem _ValueFormatter___init___wrong2 : Refuted (formatterInit_only rW) (fiNoHeader rW) :=
  bad (formatterInit_only rW), (ob 2, ob 3, ob 0, ob 5, ob 1), { tape := [] }
/-- A `_ValueFormatter.__init__` that does not have the step `_continuation_ws`, as if it gave None, no or 0 -/
theorem _ValueFormatter___init___wrong3 : Refuted (formatterInit_only rW) (formatterInit (skip "_continuation_ws" rW)) :=
  bad (formatterInit_only rW), (ob 2, ob 3, ob 0, ob 5, ob 1), { tape := [] }
/-- A `_ValueFormatter._str` that leaves the current line out -/
theorem _ValueFormatter__str_wrong1 : Refuted (formatterJoin_only rW) (fjNoFlush rW) :=
  bad (formatterJoin_only rW), (ob 1, ob 4), { tape := [] }
/-- A `_ValueFormatter._str` that joins first and ends the line then -/
theorem _ValueFormatter__str_wrong2 : Refuted (formatterJoin_only rW) (fjTurned rW) :=
  bad (formatterJoin_only rW), (ob 1, ob 4), { tape := [] }
/-- A `_ValueFormatter._str` that takes the object itself for its `_lines` -/
theorem _ValueFormatter__str_wrong3 : Refuted (formatterJoin_only rW) (formatterJoin (skip1 "_lines" rW)) :=
  bad (formatterJoin_only rW), (ob 1, ob 4), { tape := [] }
/-- A `_ValueFormatter.__str__` that joins with a carriage return and a line feed -/
theorem _ValueFormatter___str___wrong1 : Refuted (formatterStr_only rW) (fsCrlf rW) :=
  bad (formatterStr_only rW), (ob 3), { tape := [] }
/-- A `_ValueFormatter.__str__` that joins with nothing -/
theorem _ValueFormatter___str___wrong2 : Refuted (formatterStr_only rW) (fsPlain rW) :=
  bad (formatterStr_only rW), (ob 3), { tape := [] }
/-- A `_ValueFormatter.__str__` that does not have the step `_._str(_)`, as if it gave None, no or 0 -/
theorem _ValueFormatter___str___wrong3 : Refuted (formatterStr_only rW) (formatterStr (skip "_._str(_)" rW)) :=
  bad (formatterStr_only rW), (ob 3), { tape := [] }
/-- A `_ValueFormatter.newline` that keeps a transition at the end of the line -/
theorem _ValueFormatter_newline_wrong1 : Refuted (newline_only rW) (nlKeeps rW) :=
  bad (newline_only rW), (ob 2), { tape := [] }
/-- A `_ValueFormatter.newline` that makes a line of its own of white space -/
theorem _ValueFormatter_newline_wrong2 : Refuted (newline_only rW) (nlOwnLine rW) :=
  bad (newline_only rW), (ob 1), { tape := [ok (ob 0), ok (ob 2), no, ok (ob 3), is 6] }
/-- A `_ValueFormatter.newline` that does not have the step `_ += _`, as if it gave None, no or 0 -/
theorem _ValueFormatter_newline_wrong3 : Refuted (newline_only rW) (newline (skip "_ += _" rW)) :=
  bad (newline_only rW), (ob 1), { tape := [ok (ob 0), ok (ob 2), no, ok (ob 3), is 6, ok (ob 1), ok (ob 5), yes, ok (ob 4), yes] }
/-- A `_ValueFormatter.add_transition` that pushes empty white space -/
theorem _ValueFormatter_add_transition_wrong1 : Refuted (addTransition_only rW) (atEmpty rW) :=
  bad (addTransition_only rW), (ob 5), { tape := [] }
/-- A `_ValueFormatter.add_transition` that pushes the blank as text -/
theorem _ValueFormatter_add_transition_wrong2 : Refuted (addTransition_only rW) (atTurned rW) :=
  bad (addTransition_only rW), (ob 5), { tape := [] }
/-- A `_ValueFormatter.add_transition` that does not have the step `_.push(_, _)`, as if it gave None, no or 0 -/
theorem _ValueFormatter_add_transition_wrong3 : Refuted (addTransition_only rW) (addTransition (skip "_.push(_, _)" rW)) :=
  bad (addTransition_only rW), (ob 5), { tape := [] }
/-- A `_ValueFormatter.feed` that appends the first line also if it is None -/
theorem _ValueFormatter_feed_wrong1 : Refuted (feed_only rW EmailMod.fuel) (feFirst rW EmailMod.fuel) :=
  bad (feed_only rW EmailMod.fuel), (ob 1, ob 0, ob 3, ob 2), { tape := [ok (ob 5)] }
/-- A `_ValueFormatter.feed` that makes a line of its own of the last line too, so that nothing can follow on it -/
theorem _ValueFormatter_feed_wrong2 : Refuted (feed_only rW EmailMod.fuel) (feLast rW EmailMod.fuel) :=
  bad (feed_only rW EmailMod.fuel), (ob 1, ob 0, ob 3, ob 2), { tape := [ok (ob 5)] }
/-- A `_ValueFormatter.feed` that does not have the step `_._ascii_split(_, _, _)`, as if it gave None, no or 0 -/
theorem _ValueFormatter_feed_wrong3 : Refuted (feed_only rW EmailMod.fuel) (feed (skip "_._ascii_split(_, _, _)" rW) EmailMod.fuel) :=
  bad (feed_only rW EmailMod.fuel), (ob 1, ob 0, ob 3, ob 2), { tape := [] }
/-- A `_ValueFormatter._maxlengths` that gives the whole length for the first line -/
theorem _ValueFormatter__maxlengths_wrong1 : Refuted (maxlengths_only rW EmailMod.fuel) (mlFull rW EmailMod.fuel) :=
  bad (maxlengths_only rW EmailMod.fuel), (ob 4), { tape := [] }
/-- A `_ValueFormatter._maxlengths` that ends after two items -/
theorem _ValueFormatter__maxlengths_wrong2 : Refuted (maxlengths_only rW EmailMod.fuel) (mlOnce rW EmailMod.fuel) :=
  bad (maxlengths_only rW EmailMod.fuel), (ob 4), { tape := [] }
/-- A `_ValueFormatter._maxlengths` that does not have the step `_ - _`, as if it gave None, no or 0 -/
theorem _ValueFormatter__maxlengths_wrong3 : Refuted (maxlengths_only rW EmailMod.fuel) (maxlengths (skip "_ - _" rW) EmailMod.fuel) :=
  bad (maxlengths_only rW EmailMod.fuel), (ob 4), { tape := [] }
/-- A `_ValueFormatter._ascii_split` that splits at each blank or tab alone -/
theorem _ValueFormatter__ascii_split_wrong1 : Refuted (asciiSplit_only rW EmailMod.fuel) (asOne rW EmailMod.fuel) :=
  bad (asciiSplit_only rW EmailMod.fuel), (ob 0, tx " ", tx "", ob 2), { tape := [] }
/-- A `_ValueFormatter._ascii_split` that drops the white space before the text -/
theorem _ValueFormatter__ascii_split_wrong2 : Refuted (asciiSplit_only rW EmailMod.fuel) (asDrop rW EmailMod.fuel) :=
  bad (asciiSplit_only rW EmailMod.fuel), (ob 0, tx " ", tx "", ob 2), { tape := [] }
/-- A `_ValueFormatter._ascii_split` that takes the opposite of each truth of an object -/
theorem _ValueFormatter__ascii_split_wrong3 : Refuted (asciiSplit_only rW EmailMod.fuel) (asciiSplit (denyAll rW) EmailMod.fuel) :=
  bad (asciiSplit_only rW EmailMod.fuel), (ob 0, tx " ", tx "", ob 2), { tape := [] }
/-- A `_ValueFormatter._append_chunk` that splits a line also if it has just the length that is allowed -/
theorem _ValueFormatter__append_chunk_wrong1 : Refuted (appendChunk_only rW EmailMod.fuel) (acOver rW EmailMod.fuel) :=
  bad (appendChunk_only rW EmailMod.fuel), (ob 2, ob 4, ob 5), { tape := [] }
/-- A `_ValueFormatter._append_chunk` that forgets the parts that go to the next line -/
theorem _ValueFormatter__append_chunk_wrong2 : Refuted (appendChunk_only rW EmailMod.fuel) (acLose rW EmailMod.fuel) :=
  bad (appendChunk_only rW EmailMod.fuel), (ob 4, ob 2, ob 4), { tape := [ok (ob 2), ok (ob 1), ok (ob 5), is 4, ok (ob 5), yes] }
/-- A `_ValueFormatter._append_chunk` that does not have the step `_.append(_)`, as if it gave None, no or 0 -/
theorem _ValueFormatter__append_chunk_wrong3 : Refuted (appendChunk_only rW EmailMod.fuel) (appendChunk (skip "_.append(_)" rW) EmailMod.fuel) :=
  bad (appendChunk_only rW EmailMod.fuel), (ob 2, ob 4, ob 4), { tape := [ok (ob 3), ok (ob 4), ok (ob 5), is 7, ok (ob 3), yes, ok (ob 2), ok (ob 3), item (ob 2), ok (ob 0), is 3, ok (ob 0), no, ok (ob 3), ok (ob 5), ok (tx " "), ok (ob 1), yes] }
/-- A `_Accumulator.__init__` that always begins with the size 0 -/
theorem _Accumulator___init___wrong1 : Refuted (accInit_only rW) (aiZero rW) :=
  bad (accInit_only rW), (ob 5, some (ob 5)), { tape := [] }
/-- A `_Accumulator.__init__` that does not call the `__init__` of list -/
theorem _Accumulator___init___wrong2 : Refuted (accInit_only rW) (aiNoList rW) :=
  bad (accInit_only rW), (ob 5, some (ob 5)), { tape := [] }
/-- A `_Accumulator.__init__` that does not have the step `_initial_size`, as if it gave None, no or 0 -/
theorem _Accumulator___init___wrong3 : Refuted (accInit_only rW) (accInit (skip "_initial_size" rW)) :=
  bad (accInit_only rW), (ob 5, some (ob 5)), { tape := [] }
/-- A `_Accumulator.push` that stores the text before the white space -/
theorem _Accumulator_push_wrong1 : Refuted (accPush_only rW) (apTurned rW) :=
  bad (accPush_only rW), (ob 4, ob 3, ob 4), { tape := [] }
/-- A `_Accumulator.push` that appends white space and text as two parts -/
theorem _Accumulator_push_wrong2 : Refuted (accPush_only rW) (apTwo rW) :=
  bad (accPush_only rW), (ob 4, ob 3, ob 4), { tape := [] }
/-- A `_Accumulator.push` that does not have the step `_.append(_)`, as if it gave None, no or 0 -/
theorem _Accumulator_push_wrong3 : Refuted (accPush_only rW) (accPush (skip "_.append(_)" rW)) :=
  bad (accPush_only rW), (ob 4, ob 3, ob 4), { tape := [] }
/-- A `_Accumulator.pop_from` that leaves the parts in the list -/
theorem _Accumulator_pop_from_wrong1 : Refuted (accPopFrom_only rW) (pfKeeps rW) :=
  bad (accPopFrom_only rW), (ob 4, some (none_)), { tape := [] }
/-- A `_Accumulator.pop_from` that empties the list -/
theorem _Accumulator_pop_from_wrong2 : Refuted (accPopFrom_only rW) (pfAll rW) :=
  bad (accPopFrom_only rW), (ob 4, some (none_)), { tape := [] }
/-- A `_Accumulator.pop_from` that does not have the step `_[_:]`, as if it gave None, no or 0 -/
theorem _Accumulator_pop_from_wrong3 : Refuted (accPopFrom_only rW) (accPopFrom (skip "_[_:]" rW)) :=
  bad (accPopFrom_only rW), (ob 4, some (none_)), { tape := [] }
/-- A `_Accumulator.pop` that raises the IndexError of list for no parts -/
theorem _Accumulator_pop_wrong1 : Refuted (accPop_only rW) (poRaises rW) :=
  bad (accPop_only rW), (ob 2), { tape := [] }
/-- A `_Accumulator.pop` that gives None for no parts -/
theorem _Accumulator_pop_wrong2 : Refuted (accPop_only rW) (poNone rW) :=
  bad (accPop_only rW), (ob 2), { tape := [] }
/-- A `_Accumulator.pop` that does not have the step `super().pop()`, as if it gave None, no or 0 -/
theorem _Accumulator_pop_wrong3 : Refuted (accPop_only rW) (accPop (skip "super().pop()" rW)) :=
  bad (accPop_only rW), (ob 2), { tape := [is 4] }
/-- A `_Accumulator.__len__` that counts the parts -/
theorem _Accumulator___len___wrong1 : Refuted (accLen_only rW EmailMod.fuel) (alParts rW EmailMod.fuel) :=
  bad (accLen_only rW EmailMod.fuel), (ob 1), { tape := [] }
/-- A `_Accumulator.__len__` that does not count the initial size -/
theorem _Accumulator___len___wrong2 : Refuted (accLen_only rW EmailMod.fuel) (alNoSize rW EmailMod.fuel) :=
  bad (accLen_only rW EmailMod.fuel), (ob 1), { tape := [ok (ob 5), is (-1)] }
/-- A `_Accumulator.__len__` that does not have the step `len(_)`, as if it gave None, no or 0 -/
theorem _Accumulator___len___wrong3 : Refuted (accLen_only rW EmailMod.fuel) (accLen (skip "len(_)" rW) EmailMod.fuel) :=
  bad (accLen_only rW EmailMod.fuel), (ob 1), { tape := [ok (ob 5), is (-1), item (ob 1), ok (tupV [ob 4, tx "utf-8"])] }
/-- A `_Accumulator.__str__` that leaves the white space out -/
theorem _Accumulator___str___wrong1 : Refuted (accStr_only rW EmailMod.fuel) (asText rW EmailMod.fuel) :=
  bad (accStr_only rW EmailMod.fuel), (ob 3), { tape := [ok (ob 5), item (ob 4), ok (tupV [ob 4, ob 5])] }
/-- A `_Accumulator.__str__` that puts a blank between the parts -/
theorem _Accumulator___str___wrong2 : Refuted (accStr_only rW EmailMod.fuel) (asLines rW EmailMod.fuel) :=
  bad (accStr_only rW EmailMod.fuel), (ob 3), { tape := [] }
/-- A `_Accumulator.__str__` that does not have the step `_.join(_)`, as if it gave None, no or 0 -/
theorem _Accumulator___str___wrong3 : Refuted (accStr_only rW EmailMod.fuel) (accStr (skip "_.join(_)" rW) EmailMod.fuel) :=
  bad (accStr_only rW EmailMod.fuel), (ob 3), { tape := [] }
/-- A `_Accumulator.reset` that keeps the parts that are there and adds the new ones -/
theorem _Accumulator_reset_wrong1 : Refuted (accReset_only rW) (arKeeps rW) :=
  bad (accReset_only rW), (ob 5, some (ob 2)), { tape := [] }
/-- A `_Accumulator.reset` that keeps the initial size, so that every line is as short as the first -/
theorem _Accumulator_reset_wrong2 : Refuted (accReset_only rW) (arSize rW) :=
  bad (accReset_only rW), (ob 5, some (ob 2)), { tape := [] }
/-- A `_Accumulator.reset` that does not have the step `_[:] = _`, as if it gave None, no or 0 -/
theorem _Accumulator_reset_wrong3 : Refuted (accReset_only rW) (accReset (skip "_[:] = _" rW)) :=
  bad (accReset_only rW), (ob 5, some (ob 2)), { tape := [] }
/-- A `_Accumulator.is_onlyws` that does not look whether there is a header's name on the line -/
theorem _Accumulator_is_onlyws_wrong1 : Refuted (accOnlyws_only rW) (aoHeader rW) :=
  bad (accOnlyws_only rW), (ob 3), { tape := [] }
/-- A `_Accumulator.is_onlyws` that says no for an empty line, as `isspace()` does -/
theorem _Accumulator_is_onlyws_wrong2 : Refuted (accOnlyws_only rW) (aoEmpty rW) :=
  bad (accOnlyws_only rW), (ob 3), { tape := [] }
/-- A `_Accumulator.is_onlyws` that does not have the step `_.isspace()`, as if it gave None, no or 0 -/
theorem _Accumulator_is_onlyws_wrong3 : Refuted (accOnlyws_only rW) (accOnlyws (skip "_.isspace()" rW)) :=
  bad (accOnlyws_only rW), (ob 1), { tape := [is 0, yes] }
/-- A `_Accumulator.part_count` that gives `len()`, the number of characters -/
theorem _Accumulator_part_count_wrong1 : Refuted (accCount_only rW) (cnLen rW) :=
  bad (accCount_only rW), (ob 2), { tape := [] }
/-- A `_Accumulator.part_count` that leaves the last part out -/
theorem _Accumulator_part_count_wrong2 : Refuted (accCount_only rW) (cnMinus rW) :=
  bad (accCount_only rW), (ob 2), { tape := [] }
/-- A `_Accumulator.part_count` that does not have the step `super().__len__()`, as if it gave None, no or 0 -/
theorem _Accumulator_part_count_wrong3 : Refuted (accCount_only rW) (accCount (skip "super().__len__()" rW)) :=
  bad (accCount_only rW), (ob 2), { tape := [] }
end PyLean.CoreLibs.EmailRest
