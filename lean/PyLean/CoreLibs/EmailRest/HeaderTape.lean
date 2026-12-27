import PyLean.CoreLibs.EmailRest.RTape
import PyLean.CoreLibs.EmailRest.Header

/-! The functions of Lib/email/header.py by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def headerIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "header:decode_header" => decodeHeader W EmailMod.fuel (x.v 0)
  | "header:make_header" => makeHeader W EmailMod.fuel (x.v 0, x.o 1, x.o 2, x.o 3)
  | "header:Header.__init__" => unit (headerInit W ⟨x.v 0, x.o 1, x.o 2, x.o 3, x.o 4, x.o 5, x.o 6⟩)
  | "header:Header.__str__" => headerStr W EmailMod.fuel (x.v 0)
  | "header:Header.__eq__" => headerEq W (x.v 0, x.v 1)
  | "header:Header.append" => unit (headerAppend W (x.v 0, x.v 1, x.o 2, x.o 3))
  | "header:Header._nonctext" => nonctext W (x.v 0, x.v 1)
  | "header:Header.encode" => headerEncode2 W EmailMod.fuel (x.v 0, x.o 1, x.o 2, x.o 3)
  | "header:Header._normalize" => unit (normalize W EmailMod.fuel (x.v 0))
  | "header:_ValueFormatter.__init__" => unit (formatterInit W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4))
  | "header:_ValueFormatter._str" => formatterJoin W (x.v 0, x.v 1)
  | "header:_ValueFormatter.__str__" => formatterStr W (x.v 0)
  | "header:_ValueFormatter.newline" => unit (newline W (x.v 0))
  | "header:_ValueFormatter.add_transition" => unit (addTransition W (x.v 0))
  | "header:_ValueFormatter.feed" => unit (feed W EmailMod.fuel (x.v 0, x.v 1, x.v 2, x.v 3))
  | "header:_ValueFormatter._maxlengths" => unit (maxlengths W EmailMod.fuel (x.v 0))
  | "header:_ValueFormatter._ascii_split" => unit (asciiSplit W EmailMod.fuel (x.v 0, x.v 1, x.v 2, x.v 3))
  | "header:_ValueFormatter._append_chunk" => unit (appendChunk W EmailMod.fuel (x.v 0, x.v 1, x.v 2))
  | "header:_Accumulator.__init__" => unit (accInit W (x.v 0, x.o 1))
  | "header:_Accumulator.push" => unit (accPush W (x.v 0, x.v 1, x.v 2))
  | "header:_Accumulator.pop_from" => accPopFrom W (x.v 0, x.o 1)
  | "header:_Accumulator.pop" => accPop W (x.v 0)
  | "header:_Accumulator.__len__" => accLen W EmailMod.fuel (x.v 0)
  | "header:_Accumulator.__str__" => accStr W EmailMod.fuel (x.v 0)
  | "header:_Accumulator.reset" => unit (accReset W (x.v 0, x.o 1))
  | "header:_Accumulator.is_onlyws" => accOnlyws W (x.v 0)
  | "header:_Accumulator.part_count" => accCount W (x.v 0)
  | _ => none
end PyLean.CoreLibs.EmailRest
