import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.EmailMod.MsgWrongDefs
import PyLean.CoreLibs.EmailMod.MsgOneSpec
import PyLean.CoreLibs.EmailMod.MsgTwoSpec
import PyLean.CoreLibs.EmailMod.MsgThreeSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/email/message.py that it is named after. -/

namespace PyLean.CoreLibs.EmailMod
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (none_)

/-- `Message.get_content_disposition` with the parameters -/
theorem Message_get_content_disposition_wrong1 : Refuted (disposition_only eW) (dispositionAll eW) :=
  bad (disposition_only eW), ob 1, { tape := [ok (ob 4), ok (ob 5), ok (ob 2), ok (ob 2)] }
/-- `Message.get_content_disposition`: without `_.get(_)`, as if it gave None -/
theorem Message_get_content_disposition_wrong2 : Refuted (disposition_only eW) (disposition (skip "_.get(_)" eW)) :=
  bad (disposition_only eW), ob 5, { tape := [ok none_] }
/-- `Message.get_content_disposition`: the arguments of `_.get(_)` the other way round -/
theorem Message_get_content_disposition_wrong3 : Refuted (disposition_only eW) (disposition (turn "_.get(_)" eW)) :=
  bad (disposition_only eW), ob 5, { tape := [ok none_] }
/-- `MIMEPart.__init__` that keeps None for `Message.__init__` -/
theorem MIMEPart___init_wrong1 : Refuted (partInit_only eW) (partCompat eW) :=
  bad (partInit_only eW), (ob 3, some none_), { tape := [ok (ob 5), ok (ob 5)] }
/-- `MIMEPart.__init__`: without `super().__init__(_)`, as if it gave None -/
theorem MIMEPart___init_wrong2 : Refuted (partInit_only eW) (partInit (skip "super().__init__(_)" eW)) :=
  bad (partInit_only eW), (ob 4, some (ob 5)), { tape := [ok (ob 0)] }
/-- `MIMEPart.__init__`: the arguments of `super().__init__(_)` the other way round -/
theorem MIMEPart___init_wrong3 : Refuted (partInit_only eW) (partInit (turn "super().__init__(_)" eW)) :=
  bad (partInit_only eW), (ob 4, some (ob 5)), { tape := [ok (ob 0)] }
/-- `MIMEPart.as_string` with the length 0 where Message has it -/
theorem MIMEPart_as_string_wrong1 : Refuted (partString_only eW) (partZero eW) :=
  bad (partString_only eW), (ob 4, some none_, some none_, some (ob 4)), { tape := [ok (ob 1), ok (ob 5)] }
/-- `MIMEPart.as_string`: without `super().as_string(_, _, _)`, as if it gave None -/
theorem MIMEPart_as_string_wrong2 : Refuted (partString_only eW) (partString (skip "super().as_string(_, _, _)" eW)) :=
  bad (partString_only eW), (ob 0, some none_, some (ob 1), some (ob 4)), { tape := [ok (ob 3)] }
/-- `MIMEPart.as_string`: the arguments of `super().as_string(_, _, _)` the other way round -/
theorem MIMEPart_as_string_wrong3 : Refuted (partString_only eW) (partString (turn "super().as_string(_, _, _)" eW)) :=
  bad (partString_only eW), (ob 0, some none_, some (ob 1), some (ob 4)), { tape := [ok (ob 3)] }
/-- `MIMEPart.__str__` without utf8 -/
theorem MIMEPart___str_wrong1 : Refuted (partStr_only eW) (partAscii eW) :=
  bad (partStr_only eW), ob 4, { tape := [ok (ob 4), ok (ob 3), ok (ob 1)] }
/-- `MIMEPart.__str__`: without `_.clone(utf8=_)`, as if it gave None -/
theorem MIMEPart___str_wrong2 : Refuted (partStr_only eW) (partStr (skip "_.clone(utf8=_)" eW)) :=
  bad (partStr_only eW), ob 4, { tape := [ok (ob 4), ok (ob 3), ok (ob 1)] }
/-- `MIMEPart.__str__`: the arguments of `_.clone(utf8=_)` the other way round -/
theorem MIMEPart___str_wrong3 : Refuted (partStr_only eW) (partStr (turn "_.clone(utf8=_)" eW)) :=
  bad (partStr_only eW), ob 4, { tape := [ok (ob 4), ok (ob 3), ok (ob 1)] }
/-- `MIMEPart.is_attachment` that takes every content-disposition for an attachment -/
theorem MIMEPart_is_attachment_wrong1 : Refuted (isAttachment_only eW) (anyDisposition eW) :=
  bad (isAttachment_only eW), ob 5, { tape := [ok (ob 5), ok (ob 2), ok (ob 0)] }
/-- `MIMEPart.is_attachment`: without `_.get(_)`, as if it gave None -/
theorem MIMEPart_is_attachment_wrong2 : Refuted (isAttachment_only eW) (isAttachment (skip "_.get(_)" eW)) :=
  bad (isAttachment_only eW), ob 1, { tape := [ok none_] }
/-- `MIMEPart.is_attachment`: the arguments of `_.get(_)` the other way round -/
theorem MIMEPart_is_attachment_wrong3 : Refuted (isAttachment_only eW) (isAttachment (turn "_.get(_)" eW)) :=
  bad (isAttachment_only eW), ob 1, { tape := [ok none_] }
/-- `MIMEPart._find_body` that searches all parts of a multipart/related, not its root alone -/
theorem MIMEPart__find_body_wrong1 : Refuted (findBody_only eW fuel) (findAll eW fuel) :=
  bad (findBody_only eW fuel), (ob 4, ob 2, ob 5), { tape := [ok (ob 3), no, ok (ob 0), ok (ob 4), ok (tupV [tx "multipart", tx "related"]), ok (ob 2), yes, no, ok (ob 1), no, ok (ob 3), no] }
/-- `MIMEPart._find_body`: the opposite of what `_ == _` says -/
theorem MIMEPart__find_body_wrong2 : Refuted (findBody_only eW fuel) (findBody (deny "_ == _" eW) fuel) :=
  bad (findBody_only eW fuel), (ob 2, ob 4, ob 1), { tape := [ok (ob 2), no, ok (ob 2), ok (ob 1), ok (tupV [ob 5, ob 4]), yes, no] }
/-- `MIMEPart._find_body`: without `_.is_attachment()`, as if it gave None -/
theorem MIMEPart__find_body_wrong3 : Refuted (findBody_only eW fuel) (findBody (skip "_.is_attachment()" eW) fuel) :=
  bad (findBody_only eW fuel), (ob 4, ob 4, ob 3), { tape := [ok (ob 0), yes] }
/-- `MIMEPart.get_body` that gives the first part found, whatever its place in the list -/
theorem MIMEPart_get_body_wrong1 : Refuted (getBody_only eW fuel) (bodyFirst eW fuel) :=
  bad (getBody_only eW fuel), (ob 5, none), { tape := [ok (ob 3), ok (ob 4), item (tupV [.int 3, ob 3]), no] }
/-- `MIMEPart.get_body`: the opposite of what `_ < _` says -/
theorem MIMEPart_get_body_wrong2 : Refuted (getBody_only eW fuel) (getBody (deny "_ < _" eW) fuel) :=
  bad (getBody_only eW fuel), (ob 2, none), { tape := [ok (ob 4), ok (ob 4), item (tupV [.int 0, ob 5])] }
/-- `MIMEPart.get_body`: without `_._find_body(_, _)`, as if it gave None -/
theorem MIMEPart_get_body_wrong3 : Refuted (getBody_only eW fuel) (getBody (skip "_._find_body(_, _)" eW) fuel) :=
  bad (getBody_only eW fuel), (ob 2, none), { tape := [ok (ob 2), ok (ob 1), no] }
/-- `MIMEPart.iter_attachments` that gives a second body of a subtype no more than the first -/
theorem MIMEPart_iter_attachments_wrong1 : Refuted (iterAttachments_only eW fuel) (noBodies eW fuel) :=
  bad (iterAttachments_only eW fuel), ob 3, { tape := [ok (ob 4), ok (ob 4), ok (tupV [tx "multipart", tx "mixed"]), ok (ob 4), err "AttributeError" 1] }
/-- `MIMEPart.iter_attachments`: the opposite of what `_ != _` says -/
theorem MIMEPart_iter_attachments_wrong2 : Refuted (iterAttachments_only eW fuel) (iterAttachments (deny "_ != _" eW) fuel) :=
  bad (iterAttachments_only eW fuel), ob 5, { tape := [ok (ob 2), ok (ob 4), ok (tupV [ob 5, ob 1]), yes] }
/-- `MIMEPart.iter_attachments`: without `_.get_content_type()`, as if it gave None -/
theorem MIMEPart_iter_attachments_wrong3 : Refuted (iterAttachments_only eW fuel) (iterAttachments (skip "_.get_content_type()" eW) fuel) :=
  bad (iterAttachments_only eW fuel), ob 3, { tape := [err "OSError" 2] }
/-- `MIMEPart.iter_parts` that does not ask if it is a multipart -/
theorem MIMEPart_iter_parts_wrong1 : Refuted (iterParts_only eW) (partsBare eW) :=
  bad (iterParts_only eW), ob 0, { tape := [ok (ob 0), no] }
/-- `MIMEPart.iter_parts`: the opposite of each truth of an object -/
theorem MIMEPart_iter_parts_wrong2 : Refuted (iterParts_only eW) (iterParts (denyAll eW)) :=
  bad (iterParts_only eW), ob 0, { tape := [ok (ob 0), no] }
/-- `MIMEPart.iter_parts`: without `_.is_multipart()`, as if it gave None -/
theorem MIMEPart_iter_parts_wrong3 : Refuted (iterParts_only eW) (iterParts (skip "_.is_multipart()" eW)) :=
  bad (iterParts_only eW), ob 0, { tape := [ok (ob 0), no] }
/-- `MIMEPart.get_content` that always uses the manager of the policy -/
theorem MIMEPart_get_content_wrong1 : Refuted (partGetContent_only eW) (contentOfPolicy eW) :=
  bad (partGetContent_only eW), (⟨ob 1, [], []⟩, some (ob 3)), { tape := [ok (ob 1)] }
/-- `MIMEPart.get_content`: without `_.get_content(_, *_, **_)`, as if it gave None -/
theorem MIMEPart_get_content_wrong2 : Refuted (partGetContent_only eW) (partGetContent (skip "_.get_content(_, *_, **_)" eW)) :=
  bad (partGetContent_only eW), (⟨ob 1, [], []⟩, some (ob 3)), { tape := [ok (ob 1)] }
/-- `MIMEPart.get_content`: the arguments of `_.get_content(_, *_, **_)` the other way round -/
theorem MIMEPart_get_content_wrong3 : Refuted (partGetContent_only eW) (partGetContent (turn "_.get_content(_, *_, **_)" eW)) :=
  bad (partGetContent_only eW), (⟨ob 1, [], []⟩, some (ob 3)), { tape := [ok (ob 1)] }
/-- `MIMEPart.set_content` without the keywords -/
theorem MIMEPart_set_content_wrong1 : Refuted (partSetContent_only eW) (contentNoKw eW) :=
  bad (partSetContent_only eW), (⟨ob 2, [], [(tx "x", ob 1)]⟩, some (ob 2)), { tape := [ok (ob 4)] }
/-- `MIMEPart.set_content`: without `_.set_content(_, *_, **_)`, as if it gave None -/
theorem MIMEPart_set_content_wrong2 : Refuted (partSetContent_only eW) (partSetContent (skip "_.set_content(_, *_, **_)" eW)) :=
  bad (partSetContent_only eW), (⟨ob 3, [], []⟩, some (ob 1)), { tape := [ok (ob 3)] }
/-- `MIMEPart.set_content`: the arguments of `_.set_content(_, *_, **_)` the other way round -/
theorem MIMEPart_set_content_wrong3 : Refuted (partSetContent_only eW) (partSetContent (turn "_.set_content(_, *_, **_)" eW)) :=
  bad (partSetContent_only eW), (⟨ob 3, [], []⟩, some (ob 1)), { tape := [ok (ob 3)] }
/-- `MIMEPart._make_multipart` that keeps the payload where there are no content headers -/
theorem MIMEPart__make_multipart_wrong1 : Refuted (makeMultipart_only eW fuel) (multiKeeps eW fuel) :=
  bad (makeMultipart_only eW fuel), (ob 5, ob 2, ob 0, none_), { tape := [ok (tx "text"), ok (ob 5), ok (ob 5), no, err "ValueError" 0] }
/-- `MIMEPart._make_multipart`: the opposite of what `_ == _` says -/
theorem MIMEPart__make_multipart_wrong2 : Refuted (makeMultipart_only eW fuel) (makeMultipart (deny "_ == _" eW) fuel) :=
  bad (makeMultipart_only eW fuel), (ob 5, ob 2, ob 0, ob 2), { tape := [ok (tx "text"), err "OSError" 1] }
/-- `MIMEPart._make_multipart`: without `_.get_content_maintype()`, as if it gave None -/
theorem MIMEPart__make_multipart_wrong3 : Refuted (makeMultipart_only eW fuel) (makeMultipart (skip "_.get_content_maintype()" eW) fuel) :=
  bad (makeMultipart_only eW fuel), (ob 2, ob 2, ob 1, none_), { tape := [err "OSError" 0] }
/-- `MIMEPart.make_related` as `makeKind W "related" ["alternative"]` -/
theorem MIMEPart_make_related_wrong1 : Refuted (makeRelated_only eW) (makeKind eW "related" ["alternative"]) :=
  bad (makeRelated_only eW), (ob 4, some none_), { tape := [ok (ob 0)] }
/-- `MIMEPart.make_related`: without `_._make_multipart(_, _, _)`, as if it gave None -/
theorem MIMEPart_make_related_wrong2 : Refuted (makeRelated_only eW) (makeKind (skip "_._make_multipart(_, _, _)" eW) "related" ["alternative", "mixed"]) :=
  bad (makeRelated_only eW), (ob 4, some none_), { tape := [ok (ob 0)] }
/-- `MIMEPart.make_related`: the arguments of `_._make_multipart(_, _, _)` the other way round -/
theorem MIMEPart_make_related_wrong3 : Refuted (makeRelated_only eW) (makeKind (turn "_._make_multipart(_, _, _)" eW) "related" ["alternative", "mixed"]) :=
  bad (makeRelated_only eW), (ob 4, some none_), { tape := [ok (ob 0)] }
/-- `MIMEPart.make_alternative` as `makeKind W "alternative" ["related", "mixed"]` -/
theorem MIMEPart_make_alternative_wrong1 : Refuted (makeAlternative_only eW) (makeKind eW "alternative" ["related", "mixed"]) :=
  bad (makeAlternative_only eW), (ob 5, some none_), { tape := [ok (ob 0)] }
/-- `MIMEPart.make_alternative`: without `_._make_multipart(_, _, _)`, as if it gave None -/
theorem MIMEPart_make_alternative_wrong2 : Refuted (makeAlternative_only eW) (makeKind (skip "_._make_multipart(_, _, _)" eW) "alternative" ["mixed"]) :=
  bad (makeAlternative_only eW), (ob 5, some none_), { tape := [ok (ob 0)] }
/-- `MIMEPart.make_alternative`: the arguments of `_._make_multipart(_, _, _)` the other way round -/
theorem MIMEPart_make_alternative_wrong3 : Refuted (makeAlternative_only eW) (makeKind (turn "_._make_multipart(_, _, _)" eW) "alternative" ["mixed"]) :=
  bad (makeAlternative_only eW), (ob 5, some none_), { tape := [ok (ob 0)] }
/-- `MIMEPart.make_mixed` as `makeKind W "mixed" ["mixed"]` -/
theorem MIMEPart_make_mixed_wrong1 : Refuted (makeMixed_only eW) (makeKind eW "mixed" ["mixed"]) :=
  bad (makeMixed_only eW), (ob 4, some none_), { tape := [ok (ob 1)] }
/-- `MIMEPart.make_mixed`: without `_._make_multipart(_, _, _)`, as if it gave None -/
theorem MIMEPart_make_mixed_wrong2 : Refuted (makeMixed_only eW) (makeKind (skip "_._make_multipart(_, _, _)" eW) "mixed" []) :=
  bad (makeMixed_only eW), (ob 4, some none_), { tape := [ok (ob 1)] }
/-- `MIMEPart.make_mixed`: the arguments of `_._make_multipart(_, _, _)` the other way round -/
theorem MIMEPart_make_mixed_wrong3 : Refuted (makeMixed_only eW) (makeKind (turn "_._make_multipart(_, _, _)" eW) "mixed" []) :=
  bad (makeMixed_only eW), (ob 4, some none_), { tape := [ok (ob 1)] }
/-- `MIMEPart._add_multipart` that always makes a new multipart of the message -/
theorem MIMEPart__add_multipart_wrong1 : Refuted (addMultipart_only eW) (addAlways eW) :=
  bad (addMultipart_only eW), (⟨ob 2, [], []⟩, tx "mixed", some (ob 1)), { tape := [err "OSError" 0] }
/-- `MIMEPart._add_multipart`: the opposite of what `_ != _` says -/
theorem MIMEPart__add_multipart_wrong2 : Refuted (addMultipart_only eW) (addMultipart (deny "_ != _" eW)) :=
  bad (addMultipart_only eW), (⟨ob 1, [ob 5], []⟩, tx "mixed", none), { tape := [ok (ob 3), no, err "OSError" 1] }
/-- `MIMEPart._add_multipart`: without `_.get_content_maintype()`, as if it gave None -/
theorem MIMEPart__add_multipart_wrong3 : Refuted (addMultipart_only eW) (addMultipart (skip "_.get_content_maintype()" eW)) :=
  bad (addMultipart_only eW), (⟨ob 2, [], []⟩, tx "mixed", some (ob 1)), { tape := [err "OSError" 0] }
/-- `MIMEPart.add_related` as `addKind W "related" "attachment"` -/
theorem MIMEPart_add_related_wrong1 : Refuted (addRelated_only eW) (addKind eW "related" "attachment") :=
  bad (addRelated_only eW), ⟨ob 5, [], []⟩, { tape := [ok (ob 3)] }
/-- `MIMEPart.add_related`: without `_._add_multipart(_, *_, _disp=_, **_)`, as if it gave None -/
theorem MIMEPart_add_related_wrong2 : Refuted (addRelated_only eW) (addKind (skip "_._add_multipart(_, *_, _disp=_, **_)" eW) "related" "inline") :=
  bad (addRelated_only eW), ⟨ob 5, [], []⟩, { tape := [ok (ob 3)] }
/-- `MIMEPart.add_related`: the arguments of `_._add_multipart(_, *_, _disp=_, **_)` the other way round -/
theorem MIMEPart_add_related_wrong3 : Refuted (addRelated_only eW) (addKind (turn "_._add_multipart(_, *_, _disp=_, **_)" eW) "related" "inline") :=
  bad (addRelated_only eW), ⟨ob 5, [], []⟩, { tape := [ok (ob 3)] }
/-- `MIMEPart.add_alternative` as `addKind W "alternative" "inline"` -/
theorem MIMEPart_add_alternative_wrong1 : Refuted (addAlternative_only eW) (addKind eW "alternative" "inline") :=
  bad (addAlternative_only eW), ⟨ob 1, [], []⟩, { tape := [ok (ob 4)] }
/-- `MIMEPart.add_alternative`: without `_._add_multipart(_, *_, **_)`, as if it gave None -/
theorem MIMEPart_add_alternative_wrong2 : Refuted (addAlternative_only eW) (addAlternative (skip "_._add_multipart(_, *_, **_)" eW)) :=
  bad (addAlternative_only eW), ⟨ob 1, [], []⟩, { tape := [ok (ob 4)] }
/-- `MIMEPart.add_alternative`: the arguments of `_._add_multipart(_, *_, **_)` the other way round -/
theorem MIMEPart_add_alternative_wrong3 : Refuted (addAlternative_only eW) (addAlternative (turn "_._add_multipart(_, *_, **_)" eW)) :=
  bad (addAlternative_only eW), ⟨ob 1, [], []⟩, { tape := [ok (ob 4)] }
/-- `MIMEPart.add_attachment` as `addKind W "mixed" "inline"` -/
theorem MIMEPart_add_attachment_wrong1 : Refuted (addAttachment_only eW) (addKind eW "mixed" "inline") :=
  bad (addAttachment_only eW), ⟨ob 4, [], []⟩, { tape := [ok (ob 3)] }
/-- `MIMEPart.add_attachment`: without `_._add_multipart(_, *_, _disp=_, **_)`, as if it gave None -/
theorem MIMEPart_add_attachment_wrong2 : Refuted (addAttachment_only eW) (addKind (skip "_._add_multipart(_, *_, _disp=_, **_)" eW) "mixed" "attachment") :=
  bad (addAttachment_only eW), ⟨ob 4, [], []⟩, { tape := [ok (ob 3)] }
/-- `MIMEPart.add_attachment`: the arguments of `_._add_multipart(_, *_, _disp=_, **_)` the other way round -/
theorem MIMEPart_add_attachment_wrong3 : Refuted (addAttachment_only eW) (addKind (turn "_._add_multipart(_, *_, _disp=_, **_)" eW) "mixed" "attachment") :=
  bad (addAttachment_only eW), ⟨ob 4, [], []⟩, { tape := [ok (ob 3)] }
/-- `MIMEPart.clear` that keeps the headers -/
theorem MIMEPart_clear_wrong1 : Refuted (clearAll_only eW) (clearPayload eW) :=
  bad (clearAll_only eW), ob 2, { tape := [ok (ob 2), ok (ob 4)] }
/-- `MIMEPart.clear` with an empty list as the payload -/
theorem MIMEPart_clear_wrong2 : Refuted (clearAll_only eW) (clearToList eW) :=
  bad (clearAll_only eW), ob 2, { tape := [ok (ob 2), ok (ob 4)] }
/-- `MIMEPart.clear` that forgets the charset too -/
theorem MIMEPart_clear_wrong3 : Refuted (clearAll_only eW) (clearCharset eW) :=
  bad (clearAll_only eW), ob 2, { tape := [ok (ob 2), ok (ob 4)] }
/-- `MIMEPart.clear_content` that keeps the payload -/
theorem MIMEPart_clear_content_wrong1 : Refuted (clearContent_only eW fuel) (clearHeaders eW fuel) :=
  bad (clearContent_only eW fuel), ob 1, { tape := [ok (ob 1), ok (ob 4), no, ok (ob 1), ok (ob 0)] }
/-- `MIMEPart.clear_content`: the opposite of each truth of an object -/
theorem MIMEPart_clear_content_wrong2 : Refuted (clearContent_only eW fuel) (clearContent (denyAll eW) fuel) :=
  bad (clearContent_only eW fuel), ob 1, { tape := [ok (ob 0), ok (ob 4), item (ob 2), ok (tupV [ob 5, ob 0]), ok (ob 2), ok (ob 5), yes, no, ok (ob 1), ok (ob 3)] }
/-- `MIMEPart.clear_content`: without `_.lower()`, as if it gave None -/
theorem MIMEPart_clear_content_wrong3 : Refuted (clearContent_only eW fuel) (clearContent (skip "_.lower()" eW) fuel) :=
  bad (clearContent_only eW fuel), ob 3, { tape := [ok (ob 2), ok (ob 1), item (ob 1), ok (tupV [ob 2, ob 1]), err "OSError" 1] }
/-- `EmailMessage.set_content` that sets a second MIME-Version -/
theorem EmailMessage_set_content_wrong1 : Refuted (emailSetContent_only eW) (versionAlways eW) :=
  bad (emailSetContent_only eW), ⟨ob 2, [], []⟩, { tape := [ok (ob 1), yes] }
/-- `EmailMessage.set_content`: the opposite of what `_ in _` says -/
theorem EmailMessage_set_content_wrong2 : Refuted (emailSetContent_only eW) (emailSetContent (deny "_ in _" eW)) :=
  bad (emailSetContent_only eW), ⟨ob 2, [], []⟩, { tape := [ok (ob 1), yes] }
/-- `EmailMessage.set_content`: without `super().set_content(*_, **_)`, as if it gave None -/
theorem EmailMessage_set_content_wrong3 : Refuted (emailSetContent_only eW) (emailSetContent (skip "super().set_content(*_, **_)" eW)) :=
  bad (emailSetContent_only eW), ⟨ob 2, [], []⟩, { tape := [ok (ob 1), yes] }
end PyLean.CoreLibs.EmailMod
