import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.EmailRest.RTape
import PyLean.CoreLibs.EmailRest.ContentWrongDefs
import PyLean.CoreLibs.EmailRest.ContentSpec

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

namespace PyLean.CoreLibs.EmailRest
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.TextLibs.Op (none_)

/-- A `ContentManager.__init__` that begins with handlers that are there already -/
theorem ContentManager___init___wrong1 : Refuted (managerInit_only rW) (cmShared rW) :=
  bad (managerInit_only rW), (ob 2), { tape := [] }
/-- A `ContentManager.__init__` that makes no `set_handlers` -/
theorem ContentManager___init___wrong2 : Refuted (managerInit_only rW) (cmGetOnly rW) :=
  bad (managerInit_only rW), (ob 2), { tape := [] }
/-- A `ContentManager.__init__` that does not have the step `get_handlers`, as if it gave None, no or 0 -/
theorem ContentManager___init___wrong3 : Refuted (managerInit_only rW) (managerInit (skip "get_handlers" rW)) :=
  bad (managerInit_only rW), (ob 2), { tape := [] }
/-- A `ContentManager.__init__` that makes lists and no dicts -/
theorem ContentManager___init___wrong4 : Refuted (managerInit_only rW) (cmLists rW) :=
  bad (managerInit_only rW), (ob 2), { tape := [] }
/-- A `ContentManager.__init__` that has one dict for both -/
theorem ContentManager___init___wrong5 : Refuted (managerInit_only rW) (cmOneDict rW) :=
  bad (managerInit_only rW), (ob 2), { tape := [] }
/-- A `ContentManager.add_get_handler` that stores among the set handlers -/
theorem ContentManager_add_get_handler_wrong1 : Refuted (addGet_only rW) (agSet rW) :=
  bad (addGet_only rW), (ob 2, ob 2, ob 5), { tape := [] }
/-- A `ContentManager.add_get_handler` that takes the handler for the key -/
theorem ContentManager_add_get_handler_wrong2 : Refuted (addGet_only rW) (agTurned rW) :=
  bad (addGet_only rW), (ob 2, ob 2, ob 5), { tape := [] }
/-- A `ContentManager.add_get_handler` that does not have the step `_[_] = _`, as if it gave None, no or 0 -/
theorem ContentManager_add_get_handler_wrong3 : Refuted (addGet_only rW) (addGet (skip "_[_] = _" rW)) :=
  bad (addGet_only rW), (ob 2, ob 2, ob 5), { tape := [] }
/-- A `ContentManager.get_content` that prefers the handler of the main type -/
theorem ContentManager_get_content_wrong1 : Refuted (getContent_only rW) (gcMainFirst rW) :=
  bad (getContent_only rW), (ob 1, ob 0, tupV [], lstV []), { tape := [] }
/-- A `ContentManager.get_content` that does not know the handler for the empty text -/
theorem ContentManager_get_content_wrong2 : Refuted (getContent_only rW) (gcNoDefault rW) :=
  bad (getContent_only rW), (ob 1, ob 0, tupV [], lstV []), { tape := [] }
/-- A `ContentManager.get_content` that does not have the step `_ in _`, as if it gave None, no or 0 -/
theorem ContentManager_get_content_wrong3 : Refuted (getContent_only rW) (getContent (skip "_ in _" rW)) :=
  bad (getContent_only rW), (ob 1, ob 0, tupV [], lstV []), { tape := [] }
/-- A `ContentManager.add_set_handler` that stores among the get handlers -/
theorem ContentManager_add_set_handler_wrong1 : Refuted (addSet_only rW) (asGet rW) :=
  bad (addSet_only rW), (ob 3, ob 3, ob 0), { tape := [] }
/-- A `ContentManager.add_set_handler` that takes the handler for the key -/
theorem ContentManager_add_set_handler_wrong2 : Refuted (addSet_only rW) (asTurned rW) :=
  bad (addSet_only rW), (ob 3, ob 3, ob 0), { tape := [] }
/-- A `ContentManager.add_set_handler` that does not have the step `_[_] = _`, as if it gave None, no or 0 -/
theorem ContentManager_add_set_handler_wrong3 : Refuted (addSet_only rW) (addSet (skip "_[_] = _" rW)) :=
  bad (addSet_only rW), (ob 3, ob 3, ob 0), { tape := [] }
/-- A `ContentManager.set_content` that clears the message before it looks for the handler, so that the content is lost if there is none -/
theorem ContentManager_set_content_wrong1 : Refuted (setContent_only rW) (scClearFirst rW) :=
  bad (setContent_only rW), (ob 3, ob 0, ob 5, tupV [], lstV []), { tape := [] }
/-- A `ContentManager.set_content` that replaces the content of a multipart too -/
theorem ContentManager_set_content_wrong2 : Refuted (setContent_only rW) (scMulti rW) :=
  bad (setContent_only rW), (ob 3, ob 0, ob 5, tupV [], lstV []), { tape := [] }
/-- A `ContentManager.set_content` that does not have the step `_.clear_content()`, as if it gave None, no or 0 -/
theorem ContentManager_set_content_wrong3 : Refuted (setContent_only rW) (setContent (skip "_.clear_content()" rW)) :=
  bad (setContent_only rW), (ob 3, ob 0, ob 5, tupV [], lstV []), { tape := [] }
/-- A `ContentManager._find_set_handler` that has the path of the last class in its error -/
theorem ContentManager__find_set_handler_wrong1 : Refuted (findSet_only rW EmailMod.fuel) (fsLastPath rW EmailMod.fuel) :=
  bad (findSet_only rW EmailMod.fuel), (ob 3, ob 3, ob 4), { tape := [ok (ob 3), ok (ob 1), ok (ob 0), item (ob 1), ok (ob 1), no, ok (ob 5), ok (tx ""), ok (ob 3), no, ok (ob 3), no, ok (ob 3), ok (ob 5), no, item (ob 4)] }
/-- A `ContentManager._find_set_handler` that looks only at the class itself and not at its bases -/
theorem ContentManager__find_set_handler_wrong2 : Refuted (findSet_only rW EmailMod.fuel) (fsFirstOnly rW EmailMod.fuel) :=
  bad (findSet_only rW EmailMod.fuel), (ob 4, ob 3, ob 1), { tape := [ok (ob 4), ok (ob 1), ok (ob 4), item (ob 4)] }
/-- A `ContentManager._find_set_handler` that takes the object itself for its `__qualname__` -/
theorem ContentManager__find_set_handler_wrong3 : Refuted (findSet_only rW EmailMod.fuel) (findSet (skip1 "__qualname__" rW) EmailMod.fuel) :=
  bad (findSet_only rW EmailMod.fuel), (ob 4, ob 3, ob 1), { tape := [ok (ob 4), ok (ob 1), ok (ob 4), item (ob 4)] }
/-- A `get_text_content` that decodes strictly if `errors` is left out -/
theorem get_text_content_wrong1 : Refuted (getText_only rW) (gtStrict rW) :=
  bad (getText_only rW), (ob 2, none), { tape := [] }
/-- A `get_text_content` that does not undo the transfer encoding -/
theorem get_text_content_wrong2 : Refuted (getText_only rW) (gtRaw rW) :=
  bad (getText_only rW), (ob 1, some (none_)), { tape := [] }
/-- A `get_text_content` that does not have the step `_.get_payload(decode=_)`, as if it gave None, no or 0 -/
theorem get_text_content_wrong3 : Refuted (getText_only rW) (getText (skip "_.get_payload(decode=_)" rW)) :=
  bad (getText_only rW), (ob 1, some (none_)), { tape := [] }
/-- A `get_non_text_content` that does not undo the transfer encoding -/
theorem get_non_text_content_wrong1 : Refuted (getNonText_only rW) (gnRaw rW) :=
  bad (getNonText_only rW), (ob 4), { tape := [] }
/-- A `get_non_text_content` that takes the first part -/
theorem get_non_text_content_wrong2 : Refuted (getNonText_only rW) (gnFirst rW) :=
  bad (getNonText_only rW), (ob 4), { tape := [] }
/-- A `get_non_text_content` that does not have the step `_.get_payload(decode=_)`, as if it gave None, no or 0 -/
theorem get_non_text_content_wrong3 : Refuted (getNonText_only rW) (getNonText (skip "_.get_payload(decode=_)" rW)) :=
  bad (getNonText_only rW), (ob 4), { tape := [] }
/-- A `get_message_content` that gives the list of the parts -/
theorem get_message_content_wrong1 : Refuted (getMessage_only rW) (gmList rW) :=
  bad (getMessage_only rW), (ob 1), { tape := [] }
/-- A `get_message_content` that decodes the payload -/
theorem get_message_content_wrong2 : Refuted (getMessage_only rW) (gmDecode rW) :=
  bad (getMessage_only rW), (ob 1), { tape := [] }
/-- A `get_message_content` that does not have the step `_.get_payload(_)`, as if it gave None, no or 0 -/
theorem get_message_content_wrong3 : Refuted (getMessage_only rW) (getMessage (skip "_.get_payload(_)" rW)) :=
  bad (getMessage_only rW), (ob 1), { tape := [] }
/-- A `get_and_fixup_unknown_message_content` that gives the message and not its bytes -/
theorem get_and_fixup_unknown_message_content_wrong1 : Refuted (getUnknown_only rW) (guMessage rW) :=
  bad (getUnknown_only rW), (ob 2), { tape := [] }
/-- A `get_and_fixup_unknown_message_content` that gives the text of the message -/
theorem get_and_fixup_unknown_message_content_wrong2 : Refuted (getUnknown_only rW) (guStr rW) :=
  bad (getUnknown_only rW), (ob 2), { tape := [] }
/-- A `get_and_fixup_unknown_message_content` that does not have the step `bytes(_)`, as if it gave None, no or 0 -/
theorem get_and_fixup_unknown_message_content_wrong3 : Refuted (getUnknown_only rW) (getUnknown (skip "bytes(_)" rW)) :=
  bad (getUnknown_only rW), (ob 2), { tape := [] }
/-- A `_prepare_set` that sets a header with defects too -/
theorem _prepare_set_wrong1 : Refuted (prepareSet_only rW EmailMod.fuel) (psNoDefects rW EmailMod.fuel) :=
  bad (prepareSet_only rW EmailMod.fuel), (ob 2, ob 5, ob 5, ob 4), { tape := [ok (ob 0), ok (ob 3), yes, ok (errV "email.errors.HeaderDefect" 1), yes, err "email.errors.HeaderDefect" 2] }
/-- A `_prepare_set` that lets the HeaderDefect go to the caller -/
theorem _prepare_set_wrong2 : Refuted (prepareSet_only rW EmailMod.fuel) (psRawError rW EmailMod.fuel) :=
  bad (prepareSet_only rW EmailMod.fuel), (ob 2, ob 5, ob 5, ob 4), { tape := [ok (ob 0), ok (ob 3), yes, ok (errV "email.errors.HeaderDefect" 1), yes, err "email.errors.HeaderDefect" 2] }
/-- A `_prepare_set` that sets only the Content-Type -/
theorem _prepare_set_wrong3 : Refuted (prepareSet_only rW EmailMod.fuel) (psFirst rW EmailMod.fuel) :=
  bad (prepareSet_only rW EmailMod.fuel), (ob 4, ob 1, ob 0, ob 1), { tape := [] }
/-- A `_prepare_set` that takes the object itself for its `name` -/
theorem _prepare_set_wrong4 : Refuted (prepareSet_only rW EmailMod.fuel) (prepareSet (skip1 "name" rW) EmailMod.fuel) :=
  bad (prepareSet_only rW EmailMod.fuel), (ob 0, ob 0, ob 5, ob 3), { tape := [ok (ob 0), ok (ob 5), yes, ok (errV "email.errors.HeaderDefect" 2), yes, ok (ob 5), item (ob 4)] }
/-- A `_finalize_set` that takes `inline` for a filename without a disposition -/
theorem _finalize_set_wrong1 : Refuted (finalizeSet_only rW EmailMod.fuel) (fnInline rW EmailMod.fuel) :=
  bad (finalizeSet_only rW EmailMod.fuel), (ob 1, none_, ob 5, none_, none_), { tape := [] }
/-- A `_finalize_set` that sets no disposition for a filename alone -/
theorem _finalize_set_wrong2 : Refuted (finalizeSet_only rW EmailMod.fuel) (fnNoName rW EmailMod.fuel) :=
  bad (finalizeSet_only rW EmailMod.fuel), (ob 1, none_, ob 5, none_, none_), { tape := [] }
/-- A `_finalize_set` that does not have the step `_.set_param(_, _)`, as if it gave None, no or 0 -/
theorem _finalize_set_wrong3 : Refuted (finalizeSet_only rW EmailMod.fuel) (finalizeSet (skip "_.set_param(_, _)" rW) EmailMod.fuel) :=
  bad (finalizeSet_only rW EmailMod.fuel), (ob 1, none_, none_, none_, ob 4), { tape := [ok (ob 4), ok (ob 3), item (ob 1), ok (tupV [ob 3, ob 3])] }
/-- A `_encode_text` that takes a line of just the greatest length for too long -/
theorem _encode_text_wrong1 : Refuted (encodeText_only rW EmailMod.fuel) (etShort rW EmailMod.fuel) :=
  bad (encodeText_only rW EmailMod.fuel), (ob 5, ob 2, none_, ob 2), { tape := [] }
/-- A `_encode_text` that does not split the base64 into lines -/
theorem _encode_text_wrong2 : Refuted (encodeText_only rW EmailMod.fuel) (etWrap rW EmailMod.fuel) :=
  bad (encodeText_only rW EmailMod.fuel), (ob 0, ob 0, ob 2, ob 0), { tape := [] }
/-- A `_encode_text` that does not look at the length of the lines -/
theorem _encode_text_wrong3 : Refuted (encodeText_only rW EmailMod.fuel) (etLines rW EmailMod.fuel) :=
  bad (encodeText_only rW EmailMod.fuel), (ob 5, ob 2, none_, ob 2), { tape := [] }
/-- A `_encode_text` that does not have the step `quoprimime.body_encode(_, _)`, as if it gave None, no or 0 -/
theorem _encode_text_wrong4 : Refuted (encodeText_only rW EmailMod.fuel) (encodeText (skip "quoprimime.body_encode(_, _)" rW) EmailMod.fuel) :=
  bad (encodeText_only rW EmailMod.fuel), (ob 5, ob 2, none_, ob 2), { tape := [] }
/-- A `set_text_content` that encodes with the input charset -/
theorem set_text_content_wrong1 : Refuted (setText_only rW) (stInput rW) :=
  bad (setText_only rW), (ob 1, ob 1, some (none_), none, some (none_), ⟨none, some (ob 3), some (none_), some (ob 4), some (ob 5)⟩), { tape := [] }
/-- A `set_text_content` that encodes the text before it sets any header -/
theorem set_text_content_wrong2 : Refuted (setText_only rW) (stEarly rW) :=
  bad (setText_only rW), (ob 1, ob 1, some (none_), none, some (none_), ⟨none, some (ob 3), some (none_), some (ob 4), some (ob 5)⟩), { tape := [] }
/-- A `set_text_content` that does not have the step `_encode_text(_, _, _, _)`, as if it gave None, no or 0 -/
theorem set_text_content_wrong3 : Refuted (setText_only rW) (setText (skip "_encode_text(_, _, _, _)" rW)) :=
  bad (setText_only rW), (ob 1, ob 1, some (none_), none, some (none_), ⟨none, some (ob 3), some (none_), some (ob 4), some (ob 5)⟩), { tape := [ok (ob 1), ok (ob 4)] }
/-- A `set_message_content` that takes any encoding for a message, also base64, which RFC 2046 forbids -/
theorem set_message_content_wrong1 : Refuted (setMessage_only rW) (smAny rW) :=
  bad (setMessage_only rW), (ob 2, ob 3, some (tx "x"), none, ⟨some (none_), none, some (none_), none, some (none_)⟩), { tape := [] }
/-- A `set_message_content` that says `7bit` where nothing is given for `rfc822` -/
theorem set_message_content_wrong2 : Refuted (setMessage_only rW) (smSeven rW) :=
  bad (setMessage_only rW), (ob 4, ob 3, none, some (none_), ⟨some (none_), some (none_), none, none, some (ob 0)⟩), { tape := [] }
/-- A `set_message_content` that does not have the step `_ == _`, as if it gave None, no or 0 -/
theorem set_message_content_wrong3 : Refuted (setMessage_only rW) (setMessage (skip "_ == _" rW)) :=
  bad (setMessage_only rW), (ob 0, ob 2, some (ob 5), some (none_), ⟨none, some (ob 2), some (ob 0), some (none_), some (ob 2)⟩), { tape := [] }
/-- A `set_bytes_content` that encodes the data as a text in quoted-printable, which loses the kind of the line ends -/
theorem set_bytes_content_wrong1 : Refuted (setBytes_only rW) (sbText rW) :=
  bad (setBytes_only rW), (ob 0, ob 5, ob 4, ob 2, some (none_), ⟨some (none_), some (ob 4), some (none_), some (ob 5), some (ob 4)⟩), { tape := [] }
/-- A `set_bytes_content` that does not split the base64 into lines -/
theorem set_bytes_content_wrong2 : Refuted (setBytes_only rW) (sbNoWrap rW) :=
  bad (setBytes_only rW), (ob 0, ob 5, ob 4, ob 2, some (none_), ⟨some (none_), some (ob 4), some (none_), some (ob 5), some (ob 4)⟩), { tape := [] }
/-- A `set_bytes_content` that takes the object itself for its `policy` -/
theorem set_bytes_content_wrong3 : Refuted (setBytes_only rW) (setBytes (skip1 "policy" rW)) :=
  bad (setBytes_only rW), (ob 2, ob 2, ob 3, ob 5, none, ⟨some (none_), some (none_), some (none_), some (ob 3), some (ob 2)⟩), { tape := [] }
end PyLean.CoreLibs.EmailRest
