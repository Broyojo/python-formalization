import PyLean.CoreLibs.EmailMod.Tape
import PyLean.CoreLibs.EmailMod.Policy

/-! The functions of _policybase.py and policy.py by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh

def policyIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "validate_header_name" => unit (validateName W (x.v 0))
  | "_PolicyBase.__init__" => unit (baseInit W (x.v 0, pairs (x.v 1)))
  | "_PolicyBase.__repr__" => baseRepr W fuel (x.v 0)
  | "_PolicyBase.clone" => clone W fuel (x.v 0, pairs (x.v 1))
  | "_PolicyBase.__setattr__" => unit (baseSetattr W (x.v 0, x.v 1, x.v 2))
  | "_PolicyBase.__add__" => baseAdd W (x.v 0, x.v 1)
  | "_append_doc" => appendDoc W (x.v 0, x.v 1)
  | "_extend_docstrings" => extendDocs W fuel (x.v 0)
  | "Policy.handle_defect" => unit (handleDefect W (x.v 0, x.v 1, x.v 2))
  | "Policy.register_defect" => unit (registerDefect W (x.v 0, x.v 1, x.v 2))
  | "Policy.header_max_count" => maxCount W (x.v 0, x.v 1)
  | "Policy.header_source_parse" | "Policy.header_store_parse" | "Policy.header_fetch_parse" | "Policy.fold" | "Policy.fold_binary" => notHere W (x.v 0, l.drop 1)
  | "Compat32._sanitize_header" => sanitize W (x.v 0, x.v 1, x.v 2)
  | "Compat32.header_source_parse" | "EmailPolicy.header_source_parse" => sourceParse W (x.v 0, x.v 1)
  | "Compat32.header_store_parse" => storeParse W (x.v 0, x.v 1, x.v 2)
  | "Compat32.header_fetch_parse" => fetchParse W (x.v 0, x.v 1, x.v 2)
  | "Compat32.fold" => fold W (x.v 0, x.v 1, x.v 2)
  | "Compat32.fold_binary" => foldBinary W (x.v 0, x.v 1, x.v 2)
  | "Compat32._fold" => foldWith W (x.v 0, x.v 1, x.v 2, x.v 3)
  | "EmailPolicy.__init__" => unit (newInit W (x.v 0, pairs (x.v 1)))
  | "EmailPolicy.header_max_count" => newMaxCount W (x.v 0, x.v 1)
  | "EmailPolicy.header_store_parse" => newStore W (x.v 0, x.v 1, x.v 2)
  | "EmailPolicy.header_fetch_parse" => newFetch W (x.v 0, x.v 1, x.v 2)
  | "EmailPolicy.fold" => newFold W (x.v 0, x.v 1, x.v 2)
  | "EmailPolicy.fold_binary" => newFoldBinary W (x.v 0, x.v 1, x.v 2)
  | "EmailPolicy._fold" => newFoldWith W fuel (x.v 0, x.v 1, x.v 2, x.o 3)
  | _ => none
end PyLean.CoreLibs.EmailMod
