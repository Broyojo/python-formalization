import PyLean.CoreLibs.Easy.Chain

/-! Placeholder bodies of base classes, CPython 3.15.2. Each function is its body; the row of a file has one conjunct for each. -/

namespace PyLean.CoreLibs.Easy

open PyLean PyLean.CoreLibs.Cli

/-! ### Lib/numbers.py -/

/-- `Complex.__complex__`, :71-72. -/
def numbers_Complex___complex__ : Body := fun _ _ _ _ => pure (.none)
/-- `Complex.real`, :80-85. -/
def numbers_Complex_real : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Complex.imag`, :89-94. -/
def numbers_Complex_imag : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Complex.__add__`, :97-99. -/
def numbers_Complex___add__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Complex.__radd__`, :102-104. -/
def numbers_Complex___radd__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Complex.__neg__`, :107-109. -/
def numbers_Complex___neg__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Complex.__pos__`, :112-114. -/
def numbers_Complex___pos__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Complex.__mul__`, :125-127. -/
def numbers_Complex___mul__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Complex.__rmul__`, :130-132. -/
def numbers_Complex___rmul__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Complex.__truediv__`, :135-137. -/
def numbers_Complex___truediv__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Complex.__rtruediv__`, :140-142. -/
def numbers_Complex___rtruediv__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Complex.__pow__`, :145-147. -/
def numbers_Complex___pow__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Complex.__rpow__`, :150-152. -/
def numbers_Complex___rpow__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Complex.__abs__`, :155-157. -/
def numbers_Complex___abs__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Complex.conjugate`, :160-162. -/
def numbers_Complex_conjugate : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Complex.__eq__`, :165-167. -/
def numbers_Complex___eq__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Real.__float__`, :184-188. -/
def numbers_Real___float__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Real.__trunc__`, :191-201. -/
def numbers_Real___trunc__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Real.__floor__`, :204-206. -/
def numbers_Real___floor__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Real.__ceil__`, :209-211. -/
def numbers_Real___ceil__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Real.__round__`, :214-220. -/
def numbers_Real___round__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Real.__floordiv__`, :239-241. -/
def numbers_Real___floordiv__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Real.__rfloordiv__`, :244-246. -/
def numbers_Real___rfloordiv__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Real.__mod__`, :249-251. -/
def numbers_Real___mod__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Real.__rmod__`, :254-256. -/
def numbers_Real___rmod__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Real.__lt__`, :259-263. -/
def numbers_Real___lt__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Real.__le__`, :266-268. -/
def numbers_Real___le__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Rational.numerator`, :303-305. -/
def numbers_Rational_numerator : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Rational.denominator`, :309-314. -/
def numbers_Rational_denominator : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Integral.__int__`, :338-340. -/
def numbers_Integral___int__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Integral.__pow__`, :347-355. -/
def numbers_Integral___pow__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Integral.__lshift__`, :358-360. -/
def numbers_Integral___lshift__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Integral.__rlshift__`, :363-365. -/
def numbers_Integral___rlshift__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Integral.__rshift__`, :368-370. -/
def numbers_Integral___rshift__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Integral.__rrshift__`, :373-375. -/
def numbers_Integral___rrshift__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Integral.__and__`, :378-380. -/
def numbers_Integral___and__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Integral.__rand__`, :383-385. -/
def numbers_Integral___rand__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Integral.__xor__`, :388-390. -/
def numbers_Integral___xor__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Integral.__rxor__`, :393-395. -/
def numbers_Integral___rxor__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Integral.__or__`, :398-400. -/
def numbers_Integral___or__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Integral.__ror__`, :403-405. -/
def numbers_Integral___ror__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Integral.__invert__`, :408-410. -/
def numbers_Integral___invert__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Real.imag`, :281-283. -/
def numbers_Real_imag : Body := fun _ _ _ _ => pure (.int 0)
/-- `Integral.denominator`, :423-425. -/
def numbers_Integral_denominator : Body := fun _ _ _ _ => pure (.int 1)
def numbers_row : Prop :=
  Gives numbers_Complex___complex__ (.ok (.none)) ∧
  Gives numbers_Complex_real (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Complex_imag (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Complex___add__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Complex___radd__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Complex___neg__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Complex___pos__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Complex___mul__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Complex___rmul__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Complex___truediv__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Complex___rtruediv__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Complex___pow__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Complex___rpow__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Complex___abs__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Complex_conjugate (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Complex___eq__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Real___float__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Real___trunc__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Real___floor__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Real___ceil__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Real___round__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Real___floordiv__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Real___rfloordiv__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Real___mod__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Real___rmod__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Real___lt__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Real___le__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Rational_numerator (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Rational_denominator (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Integral___int__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Integral___pow__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Integral___lshift__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Integral___rlshift__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Integral___rshift__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Integral___rrshift__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Integral___and__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Integral___rand__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Integral___xor__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Integral___rxor__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Integral___or__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Integral___ror__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Integral___invert__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives numbers_Real_imag (.ok (.int 0)) ∧
  Gives numbers_Integral_denominator (.ok (.int 1)) ∧
  Pins
theorem numbers_row_proven : numbers_row := ⟨gives_pure _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_pure _, gives_pure _, pins⟩

/-! ### Lib/codecs.py -/

/-- `Codec.encode`, :141-158. -/
def codecs_Codec_encode : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Codec.decode`, :160-181. -/
def codecs_Codec_decode : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `IncrementalEncoder.encode`, :200-204. -/
def codecs_IncrementalEncoder_encode : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `IncrementalEncoder.getstate`, :211-215. -/
def codecs_IncrementalEncoder_getstate : Body := fun _ _ _ _ => pure (.int 0)
/-- `BufferedIncrementalEncoder._buffer_encode`, :234-237. -/
def codecs_BufferedIncrementalEncoder__buffer_encode : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `IncrementalDecoder.decode`, :273-277. -/
def codecs_IncrementalDecoder_decode : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `IncrementalDecoder.getstate`, :284-296. -/
def codecs_IncrementalDecoder_getstate : Body := fun _ _ _ _ => pure (.tuple [.bytes [], .int 0])
/-- `BufferedIncrementalDecoder._buffer_decode`, :317-320. -/
def codecs_BufferedIncrementalDecoder__buffer_decode : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `StreamReader.decode`, :454-455. -/
def codecs_StreamReader_decode : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `StreamWriter.__enter__`, :414-415. -/
def codecs_StreamWriter___enter__ : Body := fun _ _ self _ => pure self
/-- `StreamReader.__iter__`, :656-657. -/
def codecs_StreamReader___iter__ : Body := fun _ _ self _ => pure self
/-- `StreamReader.__enter__`, :666-667. -/
def codecs_StreamReader___enter__ : Body := fun _ _ self _ => pure self
/-- `StreamReaderWriter.__iter__`, :725-726. -/
def codecs_StreamReaderWriter___iter__ : Body := fun _ _ self _ => pure self
/-- `StreamReaderWriter.__enter__`, :756-757. -/
def codecs_StreamReaderWriter___enter__ : Body := fun _ _ self _ => pure self
/-- `StreamRecoder.__iter__`, :843-844. -/
def codecs_StreamRecoder___iter__ : Body := fun _ _ self _ => pure self
/-- `StreamRecoder.__enter__`, :875-876. -/
def codecs_StreamRecoder___enter__ : Body := fun _ _ self _ => pure self
def codecs_row : Prop :=
  Gives codecs_Codec_encode (.error ⟨"NotImplementedError", []⟩) ∧
  Gives codecs_Codec_decode (.error ⟨"NotImplementedError", []⟩) ∧
  Gives codecs_IncrementalEncoder_encode (.error ⟨"NotImplementedError", []⟩) ∧
  Gives codecs_IncrementalEncoder_getstate (.ok (.int 0)) ∧
  Gives codecs_BufferedIncrementalEncoder__buffer_encode (.error ⟨"NotImplementedError", []⟩) ∧
  Gives codecs_IncrementalDecoder_decode (.error ⟨"NotImplementedError", []⟩) ∧
  Gives codecs_IncrementalDecoder_getstate (.ok (.tuple [.bytes [], .int 0])) ∧
  Gives codecs_BufferedIncrementalDecoder__buffer_decode (.error ⟨"NotImplementedError", []⟩) ∧
  Gives codecs_StreamReader_decode (.error ⟨"NotImplementedError", []⟩) ∧
  GivesSelf codecs_StreamWriter___enter__ ∧
  GivesSelf codecs_StreamReader___iter__ ∧
  GivesSelf codecs_StreamReader___enter__ ∧
  GivesSelf codecs_StreamReaderWriter___iter__ ∧
  GivesSelf codecs_StreamReaderWriter___enter__ ∧
  GivesSelf codecs_StreamRecoder___iter__ ∧
  GivesSelf codecs_StreamRecoder___enter__ ∧
  Pins
theorem codecs_row_proven : codecs_row := ⟨gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_pure _, gives_throw _ _, gives_throw _ _, gives_pure _, gives_throw _ _, gives_throw _ _, gives_self, gives_self, gives_self, gives_self, gives_self, gives_self, gives_self, pins⟩

/-! ### Lib/glob.py -/

/-- `_GlobberBase.lexists`, :356-359. -/
def glob__GlobberBase_lexists : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `_GlobberBase.scandir`, :362-365. -/
def glob__GlobberBase_scandir : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `_GlobberBase.concat_path`, :368-371. -/
def glob__GlobberBase_concat_path : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `_GlobberBase.stringify_path`, :374-377. -/
def glob__GlobberBase_stringify_path : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `_StringGlobber.stringify_path`, :552-553. -/
def glob__StringGlobber_stringify_path : Body := fun _ _ self _ => pure self
def glob_row : Prop :=
  Gives glob__GlobberBase_lexists (.error ⟨"NotImplementedError", []⟩) ∧
  Gives glob__GlobberBase_scandir (.error ⟨"NotImplementedError", []⟩) ∧
  Gives glob__GlobberBase_concat_path (.error ⟨"NotImplementedError", []⟩) ∧
  Gives glob__GlobberBase_stringify_path (.error ⟨"NotImplementedError", []⟩) ∧
  GivesSelf glob__StringGlobber_stringify_path ∧
  Pins
theorem glob_row_proven : glob_row := ⟨gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_self, pins⟩

/-! ### Lib/uuid.py -/

/-- `UUID.__setattr__`, :328-329. -/
def uuid_UUID___setattr__ : Body := fun _ _ _ _ => throw "TypeError" [.str "UUID objects are immutable"]
/-- `UUID.__int__`, :322-323. -/
def uuid_UUID___int__ : Body := fun _ W self _ => getA W self "int"
/-- A UUID with the slots `int` and `is_safe`. -/
def uuidObj (v : Val) : St Unit := { heap := fun _ => ⟨"UUID", [("int", .value v), ("is_safe", .value (.glob "SafeUUID.unknown"))], []⟩, next := 1, ext := () }
def nameOf : List Val → String | .str n :: _ => n | _ => ""
def valueOf : List Val → Val | [_, v] => v | _ => .none
def immutable {ω : Type} : M ω Val := throw "TypeError" [.str "UUID objects are immutable"]
/-- Wrong ones: it sets the attribute; it refuses `int` and `is_safe` only; it sets the attribute and then raises. -/
def uuidWrong : Prop :=
  let r : Except Exc Val := .error ⟨"TypeError", [.str "UUID objects are immutable"]⟩
  ¬ Gives (fun _ W self args => do setA W self (nameOf args) (valueOf args); pure .none) r ∧
  ¬ Gives (fun _ W self args => if nameOf args = "int" ∨ nameOf args = "is_safe" then immutable else do setA W self (nameOf args) (valueOf args); pure .none) r ∧
  ¬ Gives (fun _ W self args => do setA W self (nameOf args) (valueOf args); immutable) r
theorem uuidWrong_proven : uuidWrong := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun p => p.1.isOk) (h Unit W0 (.ref 0) [.str "int", .int 3] (uuidObj .none)); revert this; decide
  · have := congrArg (fun p => p.1.isOk) (h Unit W0 (.ref 0) [.str "x", .int 3] (uuidObj .none)); revert this; decide
  · have := congrArg (fun p => (p.2.heap 0).attrs.length) (h Unit W0 (.ref 0) [.str "x", .int 3] (uuidObj .none)); revert this; decide
def uuid_row : Prop :=
  Gives uuid_UUID___setattr__ (.error ⟨"TypeError", [.str "UUID objects are immutable"]⟩) ∧
  GivesAttr uuid_UUID___int__ "int" ∧
  (∀ (v : Val), let s := uuidObj v; ∀ name, (uuid_UUID___setattr__ Unit W0 (.ref 0) [.str name, .int 3] s).2 = s) ∧
  uuidWrong ∧ Pins
theorem uuid_row_proven : uuid_row := ⟨gives_throw _ _, gives_attr _, fun _ _ => rfl, uuidWrong_proven, pins⟩
end PyLean.CoreLibs.Easy
