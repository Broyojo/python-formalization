import PyLean.CoreLibs.EmailMod.Tape
import PyLean.CoreLibs.EmailMod.Gen

/-! The functions of generator.py by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh

def genIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "Generator.__init__" => unit (genInit W ⟨x.v 0, x.v 1, x.o 2, x.o 3, x.o 4⟩)
  | "Generator.write" => unit (genWrite W (x.v 0, x.v 1))
  | "Generator.flatten" => unit (genFlatten W (x.v 0, x.v 1, x.o 2, x.o 3))
  | "Generator.clone" => genClone W (x.v 0, x.v 1)
  | "Generator._new_buffer" => genBuffer W (x.v 0)
  | "Generator._encode" => genEncode W (x.v 0, x.v 1)
  | "Generator._write_lines" => unit (writeLines W fuel (x.v 0, x.v 1))
  | "Generator._write" => unit (genWriteMsg W (x.v 0, x.v 1))
  | "Generator._dispatch" => unit (genDispatch W (x.v 0, x.v 1))
  | "Generator._write_headers" => unit (genHeaders W fuel (x.v 0, x.v 1))
  | "Generator._handle_text" => unit (genText W (x.v 0, x.v 1))
  | "Generator._handle_multipart" => unit (genMultipart W fuel (x.v 0, x.v 1))
  | "Generator._handle_multipart_signed" => unit (genSigned W (x.v 0, x.v 1))
  | "Generator._handle_message_delivery_status" => unit (genStatus W fuel (x.v 0, x.v 1))
  | "Generator._handle_message" => unit (genMessage W (x.v 0, x.v 1))
  | "Generator._make_boundary" => makeBoundary W fuel (x.v 0, x.o 1)
  | "Generator._compile_re" => genCompile W (x.v 0, x.v 1, x.v 2)
  | "BytesGenerator.write" => unit (bytesWrite W (x.v 0, x.v 1))
  | "BytesGenerator._new_buffer" => bytesBuffer W (x.v 0)
  | "BytesGenerator._encode" => bytesEncode W (x.v 0, x.v 1)
  | "BytesGenerator._write_headers" => unit (bytesHeaders W fuel (x.v 0, x.v 1))
  | "BytesGenerator._handle_text" => unit (bytesText W (x.v 0, x.v 1))
  | "BytesGenerator._compile_re" => bytesCompile W (x.v 0, x.v 1, x.v 2)
  | "DecodedGenerator.__init__" => unit (decodedInit W (⟨x.v 0, x.v 1, x.o 2, x.o 3, x.o 5⟩, x.o 4))
  | "DecodedGenerator._dispatch" => unit (decodedDispatch W fuel (x.v 0, x.v 1))
  | _ => none
end PyLean.CoreLibs.EmailMod
