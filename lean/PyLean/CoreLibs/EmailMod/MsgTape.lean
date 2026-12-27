import PyLean.CoreLibs.EmailMod.Tape
import PyLean.CoreLibs.EmailMod.MsgOne
import PyLean.CoreLibs.EmailMod.MsgTwo
import PyLean.CoreLibs.EmailMod.MsgThree

/-! The functions of message.py by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh

def msgIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "_splitparam" => splitParam W (x.v 0)
  | "_formatparam" => formatParam W (x.v 0, x.o 1, x.o 2)
  | "_parseparam" => parseParam W fuel (x.v 0)
  | "_unquotevalue" => unquoteValue W (x.v 0)
  | "_decode_uu" => decodeUu W fuel (x.v 0)
  | "Message.__init__" => unit (msgInit W (x.v 0, x.o 1))
  | "Message.__str__" => callSelf W "_.as_string()" (x.v 0)
  | "Message.as_string" => asString W ⟨x.v 0, x.o 1, x.o 2, x.o 3⟩
  | "Message.__bytes__" => callSelf W "_.as_bytes()" (x.v 0)
  | "Message.as_bytes" => asBytes W (x.v 0, x.o 1, x.o 2)
  | "Message.is_multipart" => isMultipart W (x.v 0)
  | "Message.set_unixfrom" => unit (setOne W "_unixfrom" (x.v 0, x.v 1))
  | "Message.get_unixfrom" => getOne W "_unixfrom" (x.v 0)
  | "Message.attach" => unit (attach W (x.v 0, x.v 1))
  | "Message.get_payload" => getPayload W fuel (x.v 0, x.o 1, x.o 2)
  | "Message.set_payload" => unit (setPayload W (x.v 0, x.v 1, x.o 2))
  | "Message.set_charset" => unit (setCharset W (x.v 0, x.v 1))
  | "Message.get_charset" => getOne W "_charset" (x.v 0)
  | "Message.__len__" => msgLen W (x.v 0)
  | "Message.__getitem__" => msgGetitem W (x.v 0, x.v 1)
  | "Message.__setitem__" => unit (msgSetitem W fuel (x.v 0, x.v 1, x.v 2))
  | "Message.__delitem__" => unit (msgDelitem W fuel (x.v 0, x.v 1))
  | "Message.__contains__" => msgContains W fuel (x.v 0, x.v 1)
  | "Message.__iter__" => unit (msgIter W fuel (x.v 0))
  | "Message.keys" => msgKeys W fuel (x.v 0)
  | "Message.values" => msgValues W fuel (x.v 0)
  | "Message.items" => msgItems W fuel (x.v 0)
  | "Message.get" => msgGet W fuel (x.v 0, x.v 1, x.o 2)
  | "Message.set_raw" => unit (setRaw W (x.v 0, x.v 1, x.v 2))
  | "Message.raw_items" => rawItems W (x.v 0)
  | "Message.get_all" => getAll W fuel (x.v 0, x.v 1, x.o 2)
  | "Message.add_header" => unit (addHeader W (x.v 0, x.v 1, x.v 2, pairs (x.v 3)))
  | "Message.replace_header" => unit (replaceHeader W fuel (x.v 0, x.v 1, x.v 2))
  | "Message.get_content_type" => contentType W (x.v 0)
  | "Message.get_content_maintype" => typePart W 0 (x.v 0)
  | "Message.get_content_subtype" => typePart W 1 (x.v 0)
  | "Message.get_default_type" => getOne W "_default_type" (x.v 0)
  | "Message.set_default_type" => unit (setOne W "_default_type" (x.v 0, x.v 1))
  | "Message._get_params_preserve" => paramsKept W fuel (x.v 0, x.v 1, x.v 2)
  | "Message.get_params" => getParams W fuel ⟨x.v 0, x.o 1, x.o 2, x.o 3⟩
  | "Message.get_param" => getParam W fuel (x.v 1, ⟨x.v 0, x.o 2, x.o 3, x.o 4⟩)
  | "Message.set_param" => unit (setParam W fuel ⟨x.v 0, x.v 1, x.v 2, x.o 3, x.o 4, x.o 5, x.o 6, x.o 7⟩)
  | "Message.del_param" => unit (delParam W fuel (x.v 0, x.v 1, x.o 2, x.o 3))
  | "Message.set_type" => unit (setType W fuel (x.v 0, x.v 1, x.o 2, x.o 3))
  | "Message.get_filename" => getFilename W (x.v 0, x.o 1)
  | "Message.get_boundary" => getBoundary W (x.v 0, x.o 1)
  | "Message.set_boundary" => unit (setBoundary W fuel (x.v 0, x.v 1))
  | "Message.get_content_charset" => contentCharset W (x.v 0, x.o 1)
  | "Message.get_charsets" => getCharsets W fuel (x.v 0, x.o 1)
  | "Message.get_content_disposition" => disposition W (x.v 0)
  | "MIMEPart.__init__" => unit (partInit W (x.v 0, x.o 1))
  | "MIMEPart.as_string" => partString W (x.v 0, x.o 1, x.o 2, x.o 3)
  | "MIMEPart.__str__" => partStr W (x.v 0)
  | "MIMEPart.is_attachment" => isAttachment W (x.v 0)
  | "MIMEPart._find_body" => unit (findBody W fuel (x.v 0, x.v 1, x.v 2))
  | "MIMEPart.get_body" => getBody W fuel (x.v 0, x.o 1)
  | "MIMEPart.iter_attachments" => unit (iterAttachments W fuel (x.v 0))
  | "MIMEPart.iter_parts" => unit (iterParts W (x.v 0))
  | "MIMEPart.get_content" => partGetContent W (⟨x.v 0, elems (x.v 1), pairs (x.v 2)⟩, x.o 3)
  | "MIMEPart.set_content" => unit (partSetContent W (⟨x.v 0, elems (x.v 1), pairs (x.v 2)⟩, x.o 3))
  | "MIMEPart._make_multipart" => unit (makeMultipart W fuel (x.v 0, x.v 1, x.v 2, x.v 3))
  | "MIMEPart.make_related" => unit (makeKind W "related" ["alternative", "mixed"] (x.v 0, x.o 1))
  | "MIMEPart.make_alternative" => unit (makeKind W "alternative" ["mixed"] (x.v 0, x.o 1))
  | "MIMEPart.make_mixed" => unit (makeKind W "mixed" [] (x.v 0, x.o 1))
  | "MIMEPart._add_multipart" => unit (addMultipart W (⟨x.v 0, elems (x.v 2), pairs (x.v 3)⟩, x.v 1, x.o 4))
  | "MIMEPart.add_related" => unit (addKind W "related" "inline" ⟨x.v 0, elems (x.v 1), pairs (x.v 2)⟩)
  | "MIMEPart.add_alternative" => unit (addAlternative W ⟨x.v 0, elems (x.v 1), pairs (x.v 2)⟩)
  | "MIMEPart.add_attachment" => unit (addKind W "mixed" "attachment" ⟨x.v 0, elems (x.v 1), pairs (x.v 2)⟩)
  | "MIMEPart.clear" => unit (clearAll W (x.v 0))
  | "MIMEPart.clear_content" => unit (clearContent W fuel (x.v 0))
  | "EmailMessage.set_content" => unit (emailSetContent W ⟨x.v 0, elems (x.v 1), pairs (x.v 2)⟩)
  | _ => none
end PyLean.CoreLibs.EmailMod
