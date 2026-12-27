import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.EmailMod.GenWrongDefs
import PyLean.CoreLibs.EmailMod.GenSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/email/generator.py that it is named after. -/

namespace PyLean.CoreLibs.EmailMod
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (none_)

/-- `Generator.__init__` where `mangle_from_` is True if it is left out, whatever the policy says -/
theorem Generator___init_wrong1 : Refuted (genInit_only eW) (genAlwaysMangle eW) :=
  bad (genInit_only eW), ⟨ob 2, ob 0, some none_, none, some (ob 1)⟩, { tape := [err "OSError" 1] }
/-- `Generator.__init__` with 78 for a length that is left out -/
theorem Generator___init_wrong2 : Refuted (genInit_only eW) (gen78 eW) :=
  bad (genInit_only eW), ⟨ob 3, ob 4, some none_, some none_, some none_⟩, { tape := [ok (ob 5), ok (ob 1), ok (ob 1), ok (ob 0)] }
/-- `Generator.__init__` that takes `mangle_from_` false for left out -/
theorem Generator___init_wrong3 : Refuted (genInit_only eW) (genFalse eW) :=
  bad (genInit_only eW), ⟨ob 4, ob 1, some (ob 1), none, some none_⟩, { tape := [err "OSError" 0] }
/-- `Generator.write` with the end of a line after the text -/
theorem Generator_write_wrong1 : Refuted (genWrite_only eW) (writeLine eW) :=
  bad (genWrite_only eW), (ob 3, ob 2), { tape := [ok (ob 4), ok (ob 2)] }
/-- `Generator.write` through `_encode` -/
theorem Generator_write_wrong2 : Refuted (genWrite_only eW) (writeEncoded eW) :=
  bad (genWrite_only eW), (ob 3, ob 2), { tape := [ok (ob 4), ok (ob 2)] }
/-- `Generator.write`: without `_.write(_)`, as if it gave None -/
theorem Generator_write_wrong3 : Refuted (genWrite_only eW) (genWrite (skip "_.write(_)" eW)) :=
  bad (genWrite_only eW), (ob 3, ob 2), { tape := [ok (ob 4), ok (ob 2)] }
/-- `Generator.flatten` that prefers the policy of the message -/
theorem Generator_flatten_wrong1 : Refuted (genFlatten_only eW) (flattenMsgPolicy eW) :=
  bad (genFlatten_only eW), (ob 5, ob 4, some (boolV false), some none_), { tape := [ok none_, ok none_, ok none_] }
/-- `Generator.flatten` that leaves the new policy in the message after an exception -/
theorem Generator_flatten_wrong2 : Refuted (genFlatten_only eW) (flattenKeeps eW) :=
  bad (genFlatten_only eW), (ob 2, ob 4, some (ob 1), none), { tape := [ok none_, ok none_, ok (.int 0), ok (.int 0), ok (ob 1), ok (ob 4), ok (ob 2), ok (ob 0), ok (ob 5), ok (ob 5), ok (ob 4), ok (ob 3), ok (ob 3), ok (ob 0), ok none_, ok none_, ok (ob 1), err "ValueError" 1, ok (ob 0), ok (ob 0)] }
/-- `Generator.flatten`: the opposite of each truth of an object -/
theorem Generator_flatten_wrong3 : Refuted (genFlatten_only eW) (genFlatten (denyAll eW)) :=
  bad (genFlatten_only eW), (ob 3, ob 5, some (boolV false), none), { tape := [ok none_, ok (ob 3), ok none_, ok (ob 4), ok (ob 4), ok (ob 3), ok (ob 0), ok (ob 2), ok (ob 1), ok (ob 1), ok (ob 3), ok (ob 2), ok none_, ok none_, ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 3), ok (ob 5)] }
/-- `Generator.clone` with the length of the generator, not None -/
theorem Generator_clone_wrong1 : Refuted (genClone_only eW) (cloneLength eW) :=
  bad (genClone_only eW), (ob 5, ob 5), { tape := [ok (ob 2), ok (ob 1), ok (ob 3)] }
/-- `Generator.clone`: without `_.__class__(_, _, _, policy=_)`, as if it gave None -/
theorem Generator_clone_wrong2 : Refuted (genClone_only eW) (genClone (skip "_.__class__(_, _, _, policy=_)" eW)) :=
  bad (genClone_only eW), (ob 5, ob 5), { tape := [ok (ob 2), ok (ob 1), ok (ob 3)] }
/-- `Generator.clone`: the arguments of `_.__class__(_, _, _, policy=_)` the other way round -/
theorem Generator_clone_wrong3 : Refuted (genClone_only eW) (genClone (turn "_.__class__(_, _, _, policy=_)" eW)) :=
  bad (genClone_only eW), (ob 5, ob 5), { tape := [ok (ob 2), ok (ob 1), ok (ob 3)] }
/-- `Generator._new_buffer` as `bytesBuffer` -/
theorem Generator__new_buffer_wrong1 : Refuted (genBuffer_only eW) (bytesBuffer eW) :=
  bad (genBuffer_only eW), ob 5, { tape := [ok (ob 4)] }
/-- `Generator._new_buffer`: without `StringIO()`, as if it gave None -/
theorem Generator__new_buffer_wrong2 : Refuted (genBuffer_only eW) (genBuffer (skip "StringIO()" eW)) :=
  bad (genBuffer_only eW), ob 5, { tape := [ok (ob 4)] }
/-- `Generator._encode` that encodes -/
theorem Generator__encode_wrong1 : Refuted (genEncode_only eW) (encodeAscii eW) :=
  bad (genEncode_only eW), (ob 3, ob 2), { tape := [] }
/-- `Generator._write_lines` with an end after the last line too -/
theorem Generator__write_lines_wrong1 : Refuted (writeLines_only eW fuel) (linesClosed eW fuel) :=
  bad (writeLines_only eW fuel), (ob 1, ob 2), { tape := [yes, ok (ob 4), ok (ob 0), ok (ob 4), no, ok (ob 0), no] }
/-- `Generator._write_lines` that keeps the ends of the lines as they are -/
theorem Generator__write_lines_wrong2 : Refuted (writeLines_only eW fuel) (linesAsIs eW) :=
  bad (writeLines_only eW fuel), (ob 4, ob 2), { tape := [yes, err "OSError" 0] }
/-- `Generator._write_lines`: the opposite of each truth of an object -/
theorem Generator__write_lines_wrong3 : Refuted (writeLines_only eW fuel) (writeLines (denyAll eW) fuel) :=
  bad (writeLines_only eW fuel), (ob 1, ob 5), { tape := [no] }
/-- `Generator._write` that writes the headers before the body is made -/
theorem Generator__write_wrong1 : Refuted (genWriteMsg_only eW) (writeHeadsFirst eW) :=
  bad (genWriteMsg_only eW), (ob 4, ob 3), { tape := [err "OSError" 2] }
/-- `Generator._write` that leaves the buffer in `_fp` after an exception -/
theorem Generator__write_wrong2 : Refuted (genWriteMsg_only eW) (writeUnsafe eW) :=
  bad (genWriteMsg_only eW), (ob 2, ob 3), { tape := [ok (ob 5), err "OSError" 0, ok (ob 4), ok none_, ok (ob 5)] }
/-- `Generator._write`: the opposite of each truth of an object -/
theorem Generator__write_wrong3 : Refuted (genWriteMsg_only eW) (genWriteMsg (denyAll eW)) :=
  bad (genWriteMsg_only eW), (ob 3, ob 0), { tape := [ok (ob 0), ok (ob 1), ok (ob 5), ok (ob 1), ok (ob 3), ok (ob 2), ok none_, ok (ob 4), err "OSError" 1] }
/-- `Generator._dispatch` that knows only the main type -/
theorem Generator__dispatch_wrong1 : Refuted (genDispatch_only eW) (dispatchMain eW) :=
  bad (genDispatch_only eW), (ob 4, ob 0), { tape := [ok (ob 5), err "OSError" 0] }
/-- `Generator._dispatch`: without `_.get_content_maintype()`, as if it gave None -/
theorem Generator__dispatch_wrong2 : Refuted (genDispatch_only eW) (genDispatch (skip "_.get_content_maintype()" eW)) :=
  bad (genDispatch_only eW), (ob 3, ob 5), { tape := [err "OSError" 1] }
/-- `Generator._dispatch`: the arguments of `_.join(_)` the other way round -/
theorem Generator__dispatch_wrong3 : Refuted (genDispatch_only eW) (genDispatch (turn "_.join(_)" eW)) :=
  bad (genDispatch_only eW), (ob 4, ob 5), { tape := [ok (ob 4), ok (ob 4), err "OSError" 0] }
/-- `Generator._write_headers` without a check -/
theorem Generator__write_headers_wrong1 : Refuted (genHeaders_only eW fuel) (headersUnchecked eW fuel) :=
  bad (genHeaders_only eW fuel), (ob 2, ob 3), { tape := [ok (ob 3), ok (ob 5), item (ob 4), ok (tupV [ob 0, ob 2]), ok (ob 0), ok (ob 4), err "OSError" 2] }
/-- `Generator._write_headers`: the opposite of each truth of an object -/
theorem Generator__write_headers_wrong2 : Refuted (genHeaders_only eW fuel) (genHeaders (denyAll eW) fuel) :=
  bad (genHeaders_only eW fuel), (ob 4, ob 1), { tape := [ok (ob 1), ok (ob 4), item (ob 2), ok (tupV [ob 2, ob 0]), ok (ob 0), ok (ob 4), ok (ob 1), ok (ob 2), no, ok (ob 3), no, ok (ob 3), ok (ob 3)] }
/-- `Generator._write_headers`: without `_.raw_items()`, as if it gave None -/
theorem Generator__write_headers_wrong3 : Refuted (genHeaders_only eW fuel) (genHeaders (skip "_.raw_items()" eW) fuel) :=
  bad (genHeaders_only eW fuel), (ob 4, ob 3), { tape := [err "OSError" 2] }
/-- `Generator._handle_text` that recodes the message itself, not a copy -/
theorem Generator__handle_text_wrong1 : Refuted (genText_only eW) (textInPlace eW) :=
  bad (genText_only eW), (ob 1, ob 2), { tape := [ok (ob 1), yes, ok (ob 3), ok (ob 1), yes, ok none_, ok (ob 3), no, ok (ob 0)] }
/-- `Generator._handle_text` that never mangles -/
theorem Generator__handle_text_wrong2 : Refuted (genText_only eW) (textUnmangled eW) :=
  bad (genText_only eW), (ob 2, ob 5), { tape := [ok (ob 3), yes, ok (ob 1), ok (ob 2), no, ok (ob 0), no, ok (ob 4)] }
/-- `Generator._handle_text`: the opposite of what `isinstance(_, str)` says -/
theorem Generator__handle_text_wrong3 : Refuted (genText_only eW) (genText (deny "isinstance(_, str)" eW)) :=
  bad (genText_only eW), (ob 5, ob 2), { tape := [ok (ob 0), no, ok (ob 0), ok (ob 4)] }
/-- `Generator._handle_multipart` that writes a boundary also for a payload that is a text -/
theorem Generator__handle_multipart_wrong1 : Refuted (genMultipart_only eW fuel) (multiText eW fuel) :=
  bad (genMultipart_only eW fuel), (ob 2, ob 3), { tape := [ok (ob 1), yes, ok (ob 0)] }
/-- `Generator._handle_multipart` that drops all parts but the first -/
theorem Generator__handle_multipart_wrong2 : Refuted (genMultipart_only eW fuel) (multiOne eW fuel) :=
  bad (genMultipart_only eW fuel), (ob 4, ob 4), { tape := [ok (ob 1), no, yes, ok (ob 2), item (ob 3), ok (ob 1), ok (ob 0), ok (ob 0), ok (ob 3), ok (ob 3), item (ob 3), ok (ob 3), ok (ob 2), ok (ob 0), ok (ob 2), ok (ob 0), no, ok (ob 2), no, ok (ob 0), err "OSError" 0] }
/-- `Generator._handle_multipart`: the opposite of what `isinstance(_, str)` says -/
theorem Generator__handle_multipart_wrong3 : Refuted (genMultipart_only eW fuel) (genMultipart (deny "isinstance(_, str)" eW) fuel) :=
  bad (genMultipart_only eW fuel), (ob 2, ob 3), { tape := [ok (ob 1), yes, ok (ob 0)] }
/-- `Generator._handle_multipart_signed` that wraps headers as any other -/
theorem Generator__handle_multipart_signed_wrong1 : Refuted (genSigned_only eW) (signedPlain eW) :=
  bad (genSigned_only eW), (ob 0, ob 5), { tape := [err "OSError" 1] }
/-- `Generator._handle_multipart_signed` that does not restore the policy after an exception -/
theorem Generator__handle_multipart_signed_wrong2 : Refuted (genSigned_only eW) (signedUnsafe eW) :=
  bad (genSigned_only eW), (ob 5, ob 3), { tape := [ok (ob 3), ok (ob 0), ok (ob 4), err "OSError" 2, ok (ob 1)] }
/-- `Generator._handle_multipart_signed`: without `_.clone(max_line_length=_)`, as if it gave None -/
theorem Generator__handle_multipart_signed_wrong3 : Refuted (genSigned_only eW) (genSigned (skip "_.clone(max_line_length=_)" eW)) :=
  bad (genSigned_only eW), (ob 2, ob 2), { tape := [ok (ob 4), err "OSError" 2] }
/-- `Generator._handle_message_delivery_status` that keeps the empty line at the end of each block -/
theorem Generator__handle_message_delivery_status_wrong1 : Refuted (genStatus_only eW fuel) (statusWhole eW fuel) :=
  bad (genStatus_only eW fuel), (ob 2, ob 2), { tape := [ok (ob 4), ok (ob 0), item (ob 2), ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 5), ok (ob 5), err "OSError" 0] }
/-- `Generator._handle_message_delivery_status`: the opposite of what `_ == _` says -/
theorem Generator__handle_message_delivery_status_wrong2 : Refuted (genStatus_only eW fuel) (genStatus (deny "_ == _" eW) fuel) :=
  bad (genStatus_only eW fuel), (ob 3, ob 1), { tape := [ok (ob 3), ok (ob 1), item (ob 0), ok (ob 4), ok (ob 2), ok (ob 3), ok (ob 4), ok (ob 0), ok (ob 4), ok (ob 0), yes, ok (ob 4), ok (ob 0), yes, ok (ob 2), err "OSError" 0] }
/-- `Generator._handle_message_delivery_status`: without `_.get_payload()`, as if it gave None -/
theorem Generator__handle_message_delivery_status_wrong3 : Refuted (genStatus_only eW fuel) (genStatus (skip "_.get_payload()" eW) fuel) :=
  bad (genStatus_only eW fuel), (ob 2, ob 1), { tape := [err "OSError" 1] }
/-- `Generator._handle_message` that writes a text payload without `_encode` -/
theorem Generator__handle_message_wrong1 : Refuted (genMessage_only eW) (messageRaw eW) :=
  bad (genMessage_only eW), (ob 0, ob 0), { tape := [ok (ob 3), ok (ob 5), ok (ob 5), no, ok (ob 2), ok (ob 2), ok (ob 1)] }
/-- `Generator._handle_message`: the opposite of what `isinstance(_, list)` says -/
theorem Generator__handle_message_wrong2 : Refuted (genMessage_only eW) (genMessage (deny "isinstance(_, list)" eW)) :=
  bad (genMessage_only eW), (ob 0, ob 0), { tape := [ok (ob 3), ok (ob 5), ok (ob 5), no, ok (ob 2), ok (ob 2), ok (ob 1)] }
/-- `Generator._handle_message`: without `_._new_buffer()`, as if it gave None -/
theorem Generator__handle_message_wrong3 : Refuted (genMessage_only eW) (genMessage (skip "_._new_buffer()" eW)) :=
  bad (genMessage_only eW), (ob 1, ob 3), { tape := [err "OSError" 1] }
/-- `Generator._make_boundary` that does not look at the text -/
theorem Generator__make_boundary_wrong1 : Refuted (makeBoundary_only eW fuel) (boundaryBlind eW) :=
  bad (makeBoundary_only eW fuel), (ob 5, some (ob 3)), { tape := [ok (ob 4), ok (ob 1), ok (ob 1), ok (ob 3), err "OSError" 2] }
/-- `Generator._make_boundary` that counts from 1 -/
theorem Generator__make_boundary_wrong2 : Refuted (makeBoundary_only eW fuel) (boundaryFromOne eW fuel) :=
  bad (makeBoundary_only eW fuel), (ob 3, some (ob 4)), { tape := [ok (ob 2), ok (ob 2), ok (ob 1), ok (ob 0), ok (ob 0), ok (ob 5), ok (ob 0), ok (ob 0), ok (ob 4), yes, ok (ob 0), err "OSError" 1] }
/-- `Generator._make_boundary`: the opposite of each truth of an object -/
theorem Generator__make_boundary_wrong3 : Refuted (makeBoundary_only eW fuel) (makeBoundary (denyAll eW) fuel) :=
  bad (makeBoundary_only eW fuel), (ob 4, some (ob 1)), { tape := [ok (ob 1), ok (ob 1), ok (ob 1), ok (ob 0), ok (ob 2), ok (ob 4), ok (ob 1), ok (ob 2), ok (ob 0), no] }
/-- `_compile_re` without the flags -/
theorem Generator__compile_re_wrong1 : Refuted (genCompile_only eW) (compileNoFlags eW) :=
  bad (genCompile_only eW), (ob 2, ob 2, ob 1), { tape := [ok (ob 2)] }
/-- `_compile_re` with the flags first -/
theorem Generator__compile_re_wrong2 : Refuted (genCompile_only eW) (compileTurned eW) :=
  bad (genCompile_only eW), (ob 2, ob 2, ob 1), { tape := [ok (ob 2)] }
/-- `Generator._compile_re`: without `re.compile(_, _)`, as if it gave None -/
theorem Generator__compile_re_wrong3 : Refuted (genCompile_only eW) (genCompile (skip "re.compile(_, _)" eW)) :=
  bad (genCompile_only eW), (ob 2, ob 2, ob 1), { tape := [ok (ob 2)] }
/-- `BytesGenerator.write` that fails for surrogates -/
theorem BytesGenerator_write_wrong1 : Refuted (bytesWrite_only eW) (bytesWriteStrict eW) :=
  bad (bytesWrite_only eW), (ob 1, ob 1), { tape := [ok (ob 3), ok (ob 1), ok (ob 3)] }
/-- `BytesGenerator.write`: without `_.encode(_, _)`, as if it gave None -/
theorem BytesGenerator_write_wrong2 : Refuted (bytesWrite_only eW) (bytesWrite (skip "_.encode(_, _)" eW)) :=
  bad (bytesWrite_only eW), (ob 1, ob 1), { tape := [ok (ob 3), ok (ob 1), ok (ob 3)] }
/-- `BytesGenerator.write`: the arguments of `_.encode(_, _)` the other way round -/
theorem BytesGenerator_write_wrong3 : Refuted (bytesWrite_only eW) (bytesWrite (turn "_.encode(_, _)" eW)) :=
  bad (bytesWrite_only eW), (ob 1, ob 1), { tape := [ok (ob 3), ok (ob 1), ok (ob 3)] }
/-- `BytesGenerator._new_buffer` as `genBuffer` -/
theorem BytesGenerator__new_buffer_wrong1 : Refuted (bytesBuffer_only eW) (genBuffer eW) :=
  bad (bytesBuffer_only eW), ob 5, { tape := [ok (ob 3)] }
/-- `BytesGenerator._new_buffer`: without `BytesIO()`, as if it gave None -/
theorem BytesGenerator__new_buffer_wrong2 : Refuted (bytesBuffer_only eW) (bytesBuffer (skip "BytesIO()" eW)) :=
  bad (bytesBuffer_only eW), ob 5, { tape := [ok (ob 3)] }
/-- `BytesGenerator._encode` with surrogateescape -/
theorem BytesGenerator__encode_wrong1 : Refuted (bytesEncode_only eW) (bytesEncodeEsc eW) :=
  bad (bytesEncode_only eW), (ob 1, ob 0), { tape := [ok (ob 1)] }
/-- `BytesGenerator._encode` as `genEncode` -/
theorem BytesGenerator__encode_wrong2 : Refuted (bytesEncode_only eW) (genEncode eW) :=
  bad (bytesEncode_only eW), (ob 1, ob 0), { tape := [ok (ob 1)] }
/-- `BytesGenerator._encode`: without `_.encode(_)`, as if it gave None -/
theorem BytesGenerator__encode_wrong3 : Refuted (bytesEncode_only eW) (bytesEncode (skip "_.encode(_)" eW)) :=
  bad (bytesEncode_only eW), (ob 1, ob 0), { tape := [ok (ob 1)] }
/-- `BytesGenerator._write_headers` with the text of `fold` -/
theorem BytesGenerator__write_headers_wrong1 : Refuted (bytesHeaders_only eW fuel) (bytesFoldText eW fuel) :=
  bad (bytesHeaders_only eW fuel), (ob 5, ob 0), { tape := [ok (ob 2), ok (ob 2), item (ob 2), ok (tupV [ob 5, ob 2]), ok (ob 2), err "OSError" 0] }
/-- `BytesGenerator._write_headers`: the opposite of each truth of an object -/
theorem BytesGenerator__write_headers_wrong2 : Refuted (bytesHeaders_only eW fuel) (bytesHeaders (denyAll eW) fuel) :=
  bad (bytesHeaders_only eW fuel), (ob 2, ob 3), { tape := [ok (ob 4), ok (ob 0), item (ob 1), ok (tupV [ob 2, ob 3]), ok (ob 5), ok (ob 2), ok (ob 0), ok (ob 5), yes, err "ValueError" 1] }
/-- `BytesGenerator._write_headers`: without `_.raw_items()`, as if it gave None -/
theorem BytesGenerator__write_headers_wrong3 : Refuted (bytesHeaders_only eW fuel) (bytesHeaders (skip "_.raw_items()" eW) fuel) :=
  bad (bytesHeaders_only eW fuel), (ob 2, ob 1), { tape := [err "OSError" 1] }
/-- `BytesGenerator._handle_text` that leaves the message as it is -/
theorem BytesGenerator__handle_text_wrong1 : Refuted (bytesText_only eW) (bytesTextPure eW) :=
  bad (bytesText_only eW), (ob 2, ob 0), { tape := [ok (ob 0), ok (ob 1), ok (ob 5), yes, ok (ob 5), ok (ob 0), no, ok (ob 5), yes, ok none_, ok (ob 0), ok (ob 0), ok none_, ok (ob 5)] }
/-- `BytesGenerator._handle_text`: the opposite of what `_ == _` says -/
theorem BytesGenerator__handle_text_wrong2 : Refuted (bytesText_only eW) (bytesText (deny "_ == _" eW)) :=
  bad (bytesText_only eW), (ob 0, ob 4), { tape := [ok (ob 0), ok none_, ok (ob 0), yes, ok (ob 1), ok (ob 2), yes, ok (ob 1)] }
/-- `BytesGenerator._handle_text`: without `_has_surrogates(_)`, as if it gave None -/
theorem BytesGenerator__handle_text_wrong3 : Refuted (bytesText_only eW) (bytesText (skip "_has_surrogates(_)" eW)) :=
  bad (bytesText_only eW), (ob 5, ob 5), { tape := [ok (ob 2), ok none_, ok (ob 5), no, ok (ob 3)] }
/-- `BytesGenerator._compile_re` as `genCompile` -/
theorem BytesGenerator__compile_re_wrong1 : Refuted (bytesCompile_only eW) (genCompile eW) :=
  bad (bytesCompile_only eW), (ob 2, ob 1, ob 4), { tape := [ok (ob 0), ok (ob 5)] }
/-- `BytesGenerator._compile_re`: without `_.encode(_)`, as if it gave None -/
theorem BytesGenerator__compile_re_wrong2 : Refuted (bytesCompile_only eW) (bytesCompile (skip "_.encode(_)" eW)) :=
  bad (bytesCompile_only eW), (ob 2, ob 1, ob 4), { tape := [ok (ob 0), ok (ob 5)] }
/-- `BytesGenerator._compile_re`: the arguments of `_.encode(_)` the other way round -/
theorem BytesGenerator__compile_re_wrong3 : Refuted (bytesCompile_only eW) (bytesCompile (turn "_.encode(_)" eW)) :=
  bad (bytesCompile_only eW), (ob 2, ob 1, ob 4), { tape := [ok (ob 0), ok (ob 5)] }
/-- `DecodedGenerator.__init__` without the length -/
theorem DecodedGenerator___init_wrong1 : Refuted (decodedInit_only eW) (decodedNoLength eW) :=
  bad (decodedInit_only eW), (⟨ob 3, ob 3, some none_, some (ob 1), some none_⟩, some none_), { tape := [ok (ob 3), ok (ob 4)] }
/-- `DecodedGenerator.__init__`: without `Generator.__init__(_, _, _, _, policy=_)`, as if it gave None -/
theorem DecodedGenerator___init_wrong2 : Refuted (decodedInit_only eW) (decodedInit (skip "Generator.__init__(_, _, _, _, policy=_)" eW)) :=
  bad (decodedInit_only eW), (⟨ob 2, ob 3, some none_, some none_, some none_⟩, some none_), { tape := [ok (ob 4), ok (ob 3)] }
/-- `DecodedGenerator.__init__`: the arguments of `Generator.__init__(_, _, _, _, policy=_)` the other way round -/
theorem DecodedGenerator___init_wrong3 : Refuted (decodedInit_only eW) (decodedInit (turn "Generator.__init__(_, _, _, _, policy=_)" eW)) :=
  bad (decodedInit_only eW), (⟨ob 2, ob 3, some none_, some none_, some none_⟩, some none_), { tape := [ok (ob 4), ok (ob 3)] }
/-- `DecodedGenerator._dispatch` that describes a multipart too -/
theorem DecodedGenerator__dispatch_wrong1 : Refuted (decodedDispatch_only eW fuel) (decodedMulti eW fuel) :=
  bad (decodedDispatch_only eW fuel), (ob 3, ob 5), { tape := [ok (ob 4), ok (ob 4), item (ob 5), ok (ob 3), no, yes, no] }
/-- `DecodedGenerator._dispatch`: the opposite of what `_ == _` says -/
theorem DecodedGenerator__dispatch_wrong2 : Refuted (decodedDispatch_only eW fuel) (decodedDispatch (deny "_ == _" eW) fuel) :=
  bad (decodedDispatch_only eW fuel), (ob 3, ob 5), { tape := [ok (ob 4), ok (ob 4), item (ob 5), ok (ob 3), no, yes, no] }
/-- `DecodedGenerator._dispatch`: without `_.walk()`, as if it gave None -/
theorem DecodedGenerator__dispatch_wrong3 : Refuted (decodedDispatch_only eW fuel) (decodedDispatch (skip "_.walk()" eW) fuel) :=
  bad (decodedDispatch_only eW fuel), (ob 1, ob 3), { tape := [ok (ob 1), ok (ob 1), no] }
end PyLean.CoreLibs.EmailMod
