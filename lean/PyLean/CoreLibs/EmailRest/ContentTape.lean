import PyLean.CoreLibs.EmailRest.RTape
import PyLean.CoreLibs.EmailRest.Content

/-! The functions of Lib/email/contentmanager.py by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def contentIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "content:ContentManager.__init__" => unit (managerInit W (x.v 0))
  | "content:ContentManager.add_get_handler" => unit (addGet W (x.v 0, x.v 1, x.v 2))
  | "content:ContentManager.get_content" => getContent W (x.v 0, x.v 1, x.v 2, x.v 3)
  | "content:ContentManager.add_set_handler" => unit (addSet W (x.v 0, x.v 1, x.v 2))
  | "content:ContentManager.set_content" => unit (setContent W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4))
  | "content:ContentManager._find_set_handler" => findSet W EmailMod.fuel (x.v 0, x.v 1, x.v 2)
  | "content:get_text_content" => getText W (x.v 0, x.o 1)
  | "content:get_non_text_content" => getNonText W (x.v 0)
  | "content:get_message_content" => getMessage W (x.v 0)
  | "content:get_and_fixup_unknown_message_content" => getUnknown W (x.v 0)
  | "content:_prepare_set" => unit (prepareSet W EmailMod.fuel (x.v 0, x.v 1, x.v 2, x.v 3))
  | "content:_finalize_set" => unit (finalizeSet W EmailMod.fuel (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4))
  | "content:_encode_text" => encodeText W EmailMod.fuel (x.v 0, x.v 1, x.v 2, x.v 3)
  | "content:set_text_content" => unit (setText W (x.v 0, x.v 1, x.o 2, x.o 3, x.o 4, ⟨x.o 5, x.o 6, x.o 7, x.o 8, x.o 9⟩))
  | "content:set_message_content" => unit (setMessage W (x.v 0, x.v 1, x.o 2, x.o 3, ⟨x.o 4, x.o 5, x.o 6, x.o 7, x.o 8⟩))
  | "content:set_bytes_content" => unit (setBytes W (x.v 0, x.v 1, x.v 2, x.v 3, x.o 4, ⟨x.o 5, x.o 6, x.o 7, x.o 8, x.o 9⟩))
  | _ => none
end PyLean.CoreLibs.EmailRest
