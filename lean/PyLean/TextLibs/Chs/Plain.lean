import PyLean.TextLibs.Chs.Row

/-!
Lib/encodings/ascii.py, latin_1.py, utf_7.py, utf_8.py, utf_16_le.py, utf_16_be.py, utf_32_le.py,
utf_32_be.py, raw_unicode_escape.py and unicode_escape.py (CPython 3.15.2): the functions that are
written in Python. Each hands its arguments to one function of `_codecs`, whose model is in
UnicodeObj/CodecsWrap.lean. Codec.encode and the like are these C functions themselves. The laws say
what goes into the codec and what becomes of its answer.
-/

namespace PyLean.TextLibs.Chs

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Wrap

def boolO (b : Bool) : O := { tp := "bool", truth := .ok b, index := some (.ok (if b then 1 else 0)) }

/-- The names and the two C functions of a file; the decoders of ascii and latin-1 have no final. -/
structure Codec where
  encName : String
  decName : String
  enc : Fn (Bytes × Nat)
  dec : Fn (Str × Nat)
  /-- The decoder takes a text too, by its UTF-8. -/
  text : Bool := false
  /-- The codec itself: of the characters, the handler, the names of characters and the steps -/
  encode : Str → EH → (Nat → Option Str) → Nat → Py Bytes
  /-- of the data, the handler, whether the data ends here, and the steps: the text and how many bytes are used -/
  decode : Env → Bytes → DH → Bool → Nat → Py (Str × Nat)

/-! ### The mirrors -/

/-- decode(input, errors='strict') (utf_8.py:15-16) -/
def plDecode (C : Codec) (E : Env) (n : Nat) (input : O) (errors : Option O) : Py (Str × Nat) := C.dec E n [input, errors.getD strictO, boolO true]
/-- IncrementalEncoder.encode(self, input, final=False) (utf_8.py:19-20) -/
def plEncode (C : Codec) (E : Env) (n : Nat) (self : Inc) (input : O) (_final : Option O) : Py Bytes := self.read.bind fun e => (C.enc E n [input, e]).bind fun r => .ok r.1
/-- IncrementalDecoder.decode(self, input, final=False) (ascii.py:25-26) -/
def plIncDecode (C : Codec) (E : Env) (n : Nat) (self : Inc) (input : O) (_final : Option O) : Py Str := self.read.bind fun e => (C.dec E n [input, e]).bind fun r => .ok r.1
/-- IncrementalDecoder._buffer_decode(self, input, errors, final) (unicode_escape.py:25-26) -/
def plBuffer (C : Codec) (E : Env) (n : Nat) (_self : Inc) (input errors final : O) : Py (Str × Nat) := C.dec E n [input, errors, final]
/-- StreamReader.decode(self, input, errors='strict') (unicode_escape.py:32-33) -/
def plReader (C : Codec) (E : Env) (n : Nat) (_self : Inc) (input : O) (errors : Option O) : Py (Str × Nat) := C.dec E n [input, errors.getD strictO, boolO false]

/-! ### The laws -/

/-- The bytes of an object with a buffer, and for some of the codecs the UTF-8 of a text -/
def Data {β} (text : Bool) (o : O) (y : Py β) (K : Bytes → Prop) : Prop := (text = true → BufferOrText o y K) ∧ (text = false → Buffer o y K)
def PlDecodeAt (C : Codec) (E : Env) (n : Nat) (input : O) (errors : Option O) (y : Py (Str × Nat)) : Prop :=
  Data C.text input y fun data => ErrorsD C.decName errors y fun e => Then (C.decode E data (decH E e) true n) y fun p => y = .ok (p.1, data.length)
def PlEncodeAt (C : Codec) (E : Env) (n : Nat) (self : Inc) (input : O) (y : Py Bytes) : Prop :=
  SelfErrors self y fun e => Text C.encName "argument 1" input y fun s => Errors C.encName (some e) y fun e => y = C.encode s (encH E e) E.name n
def PlIncDecodeAt (C : Codec) (E : Env) (n : Nat) (self : Inc) (input : O) (y : Py Str) : Prop :=
  SelfErrors self y fun e => Data C.text input y fun data => Errors C.decName (some e) y fun e => Then (C.decode E data (decH E e) true n) y fun p => y = .ok p.1
def PlBufferAt (C : Codec) (E : Env) (n : Nat) (input errors final : O) (y : Py (Str × Nat)) : Prop :=
  Data C.text input y fun data => Errors C.decName (some errors) y fun e => Then final.truth y fun f =>
  Then (C.decode E data (decH E e) f n) y fun p => (f = true → y = .ok (p.1, data.length)) ∧ (f = false → y = .ok p)
def PlReaderAt (C : Codec) (E : Env) (n : Nat) (input : O) (errors : Option O) (y : Py (Str × Nat)) : Prop :=
  Data C.text input y fun data => ErrorsD C.decName errors y fun e => Then (C.decode E data (decH E e) false n) y fun p => y = .ok p

theorem data_iff {β} {t o} {y : Py β} {K} {k : Bytes → Py β} (h : ∀ v, K v ↔ y = k v) : Data t o y K ↔ y = ((if t then bufferOrText else bufferOf) o).bind k := by
  unfold Data
  cases t <;> simp only [reduceCtorEq, false_implies, true_implies, true_and, and_true, if_true, if_false, Bool.false_eq_true]
  · exact buffer_iff h
  · exact bufferOrText_iff h
theorem self_iff {β} {self : Inc} {y : Py β} {K} {k : O → Py β} (h : ∀ v, K v ↔ y = k v) : SelfErrors self y K ↔ y = self.read.bind k := by
  unfold SelfErrors Inc.read
  cases self.errors with
  | none => simp [noErrors, Except.bind]
  | some o => simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']; exact h o

/-- The two C functions are the codec behind the conversion of the arguments. -/
structure Codec.Real (C : Codec) : Prop where
  enc : ∀ E n i e, C.enc E n [i, e] = (textArg C.encName "argument 1" i).bind fun s => (errorsArg C.encName (some e)).bind fun e => Codecs.codecTuple (C.encode s (encH E e) E.name n) s.length
/-- of a decoder with final -/
def Codec.Final (C : Codec) : Prop := ∀ E n i e f, C.dec E n [i, e, f] = ((if C.text then bufferOrText else bufferOf) i).bind fun d =>
  (errorsArg C.decName (some e)).bind fun e => f.truth.bind fun f => decoded d f (C.decode E d (decH E e) f n)
/-- of a decoder without final -/
def Codec.Whole (C : Codec) : Prop := ∀ E n i e, C.dec E n [i, e] = ((if C.text then bufferOrText else bufferOf) i).bind fun d =>
  (errorsArg C.decName (some e)).bind fun e => decoded d true (C.decode E d (decH E e) true n)

theorem bind_bind {α β γ : Type} (x : Py α) (f : α → Py β) (g : β → Py γ) : (x.bind f).bind g = x.bind fun a => (f a).bind g := by cases x <;> rfl

variable {C : Codec} {E : Env} {n : Nat}
theorem plEncode_iff (h : C.Real) {self input final y} : PlEncodeAt C E n self input y ↔ y = plEncode C E n self input final := by
  have e : ∀ o, (C.enc E n [input, o]).bind (fun r => .ok r.1) = (textArg C.encName "argument 1" input).bind fun s =>
      (errorsArg C.encName (some o)).bind fun e => C.encode s (encH E e) E.name n := by
    intro o; rw [h.enc]; simp only [bind_bind]
    congr 1; funext s; congr 1; funext e
    cases C.encode s (encH E e) E.name n <;> rfl
  unfold plEncode; simp only [e]
  exact self_iff fun o => text_iff fun s => errors_iff fun e => Iff.rfl
theorem decoded_true {d : Bytes} {r : Py (Str × Nat)} {y} : (Then r y fun p => y = .ok (p.1, d.length)) ↔ y = decoded d true r := by
  rw [then_iff (k := fun p : Str × Nat => (.ok (p.1, d.length) : Py (Str × Nat))) fun _ => Iff.rfl]; rcases r with _ | ⟨_, _⟩ <;> rfl
theorem decoded_false {d : Bytes} {r : Py (Str × Nat)} {y} : (Then r y fun p => y = .ok p) ↔ y = decoded d false r := by
  rw [then_iff (k := fun p : Str × Nat => (.ok p : Py (Str × Nat))) fun _ => Iff.rfl]; rcases r with _ | ⟨_, _⟩ <;> rfl
theorem plDecode_iff (h : C.Final) {input errors y} : PlDecodeAt C E n input errors y ↔ y = plDecode C E n input errors := by
  unfold plDecode; rw [h]
  exact data_iff fun d => errorsD_iff fun e => decoded_true
theorem plReader_iff (h : C.Final) {self input errors y} : PlReaderAt C E n input errors y ↔ y = plReader C E n self input errors := by
  unfold plReader; rw [h]
  exact data_iff fun d => errorsD_iff fun e => decoded_false
theorem plBuffer_iff (h : C.Final) {self input errors final y} : PlBufferAt C E n input errors final y ↔ y = plBuffer C E n self input errors final := by
  unfold plBuffer; rw [h]
  exact data_iff fun d => errors_iff fun e => then_iff fun f => decoded_iff
theorem plIncDecode_iff (h : C.Whole) {self input final y} : PlIncDecodeAt C E n self input y ↔ y = plIncDecode C E n self input final := by
  have e : ∀ o, (C.dec E n [input, o]).bind (fun r => .ok r.1) = ((if C.text then bufferOrText else bufferOf) input).bind fun d =>
      (errorsArg C.decName (some o)).bind fun e => (C.decode E d (decH E e) true n).bind fun p => .ok p.1 := by
    intro o; rw [h]; simp only [bind_bind]
    congr 1; funext d; congr 1; funext e
    rcases C.decode E d (decH E e) true n with _ | ⟨_, _⟩ <;> rfl
  unfold plIncDecode; simp only [e]
  exact self_iff fun o => data_iff fun d => errors_iff fun e => then_iff fun _ => Iff.rfl

/-! ### The files -/

def asciiC : Codec := { encName := "ascii_encode", decName := "ascii_decode", enc := asciiEnc, dec := asciiDec
                        encode := fun s H nm n => ucs1Api 128 (.str s) H nm n, decode := fun _ d H _ n => (asciiDecodeX d H n).map fun t => (t, d.length) }
def latin1C : Codec := { encName := "latin_1_encode", decName := "latin_1_decode", enc := latin1Enc, dec := latin1Dec
                         encode := fun s H nm n => ucs1Api 256 (.str s) H nm n, decode := fun _ d H _ _ => (latin1DecodeC d H).map fun t => (t.1, d.length) }
def utf7C : Codec := { encName := "utf_7_encode", decName := "utf_7_decode", enc := utf7Enc, dec := utf7Dec
                       encode := fun s _ _ _ => .ok (utf7Encode s), decode := fun _ d H f n => utf7DecodeX d H f n }
def utf8C : Codec := { encName := "utf_8_encode", decName := "utf_8_decode", enc := utf8Enc, dec := utf8Dec
                       encode := fun s H nm n => utf8EncodeLoopX s H nm n [] 0 s [], decode := fun _ d H f n => utf8DecodeX d H (!f) n }
def utf16C (le : Bool) : Codec where
  encName := if le then "utf_16_le_encode" else "utf_16_be_encode"
  decName := if le then "utf_16_le_decode" else "utf_16_be_decode"
  enc := if le then utf16LeEnc else utf16BeEnc
  dec := if le then utf16LeDec else utf16BeDec
  encode := fun s H nm n => (utf16Encode315 s (if le then -1 else 1) H nm n).2
  decode := fun _ d H f n => utf16DecodeX d (if le then -1 else 1) H f n
def utf32C (le : Bool) : Codec where
  encName := if le then "utf_32_le_encode" else "utf_32_be_encode"
  decName := if le then "utf_32_le_decode" else "utf_32_be_decode"
  enc := if le then utf32LeEnc else utf32BeEnc
  dec := if le then utf32LeDec else utf32BeDec
  encode := fun s H nm n => (utf32Encode315 s (if le then -1 else 1) H nm n).2
  decode := fun _ d H f n => utf32DecodeX d (if le then -1 else 1) H f n
def rawC : Codec := { encName := "raw_unicode_escape_encode", decName := "raw_unicode_escape_decode", enc := rawEscEnc, dec := rawEscDec, text := true
                      encode := fun s _ _ _ => .ok (rawEscapeEncode s), decode := fun _ d H f n => rawEscapeDecodeX d H f n }
/-- E.code knows the names of characters, and E.warn says that a warning about a wrong escape is an error. -/
def uniC : Codec := { encName := "unicode_escape_encode", decName := "unicode_escape_decode", enc := uniEscEnc, dec := uniEscDec, text := true
                      encode := fun s _ _ _ => .ok (unicodeEscapeEncode s), decode := fun E d H f n => unicodeEscapeStateful d H E.code f E.warn n }

/-- utf_7.py, utf_8.py, utf_16_le.py and the like: decode(), IncrementalEncoder.encode() and getregentry() -/
def Utf (C : Codec) (name : String) : Prop :=
  (∀ E n input errors y, PlDecodeAt C E n input errors y ↔ y = plDecode C E n input errors) ∧
  (∀ E n self input final y, PlEncodeAt C E n self input y ↔ y = plEncode C E n self input final) ∧
  Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ChsPlainOf true name "encode" "decode"
/-- ascii.py and latin_1.py: the two incremental classes and getregentry() -/
def Latin (C : Codec) (readerFirst : Bool) (name : String) : Prop :=
  (∀ E n self input final y, PlEncodeAt C E n self input y ↔ y = plEncode C E n self input final) ∧
  (∀ E n self input final y, PlIncDecodeAt C E n self input y ↔ y = plIncDecode C E n self input final) ∧
  Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ChsPlainOf readerFirst name "Codec.encode" "Codec.decode"
/-- raw_unicode_escape.py and unicode_escape.py -/
def Escape (C : Codec) (name : String) : Prop :=
  (∀ E n self input final y, PlEncodeAt C E n self input y ↔ y = plEncode C E n self input final) ∧
  (∀ E n self input errors final y, PlBufferAt C E n input errors final y ↔ y = plBuffer C E n self input errors final) ∧
  (∀ E n self input errors y, PlReaderAt C E n input errors y ↔ y = plReader C E n self input errors) ∧
  Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ChsPlainOf false name "Codec.encode" "Codec.decode"
theorem utf (C : Codec) (h : C.Real) (g : C.Final) (name) : Utf C name := ⟨fun _ _ _ _ _ => plDecode_iff g, fun _ _ _ _ _ _ => plEncode_iff h, Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.chsPlainOf _ _ _ _⟩
theorem latin (C : Codec) (h : C.Real) (g : C.Whole) (b name) : Latin C b name := ⟨fun _ _ _ _ _ _ => plEncode_iff h, fun _ _ _ _ _ _ => plIncDecode_iff g, Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.chsPlainOf _ _ _ _⟩
theorem escape (C : Codec) (h : C.Real) (g : C.Final) (name) : Escape C name := ⟨fun _ _ _ _ _ _ => plEncode_iff h, fun _ _ _ _ _ _ _ => plBuffer_iff g, fun _ _ _ _ _ _ => plReader_iff g, Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.chsPlainOf _ _ _ _⟩

def Utf7File : Prop := Utf utf7C "utf-7"
theorem utf7File : Utf7File := utf _ ⟨fun _ _ _ _ => rfl⟩ (fun _ _ _ _ _ => rfl) _
def Utf8File : Prop := Utf utf8C "utf-8"
theorem utf8File : Utf8File := utf _ ⟨fun _ _ _ _ => rfl⟩ (fun _ _ _ _ _ => rfl) _
def Utf16LeFile : Prop := Utf (utf16C true) "utf-16-le"
theorem utf16LeFile : Utf16LeFile := utf _ ⟨fun _ _ _ _ => rfl⟩ (fun _ _ _ _ _ => rfl) _
def Utf16BeFile : Prop := Utf (utf16C false) "utf-16-be"
theorem utf16BeFile : Utf16BeFile := utf _ ⟨fun _ _ _ _ => rfl⟩ (fun _ _ _ _ _ => rfl) _
def Utf32LeFile : Prop := Utf (utf32C true) "utf-32-le"
theorem utf32LeFile : Utf32LeFile := utf _ ⟨fun _ _ _ _ => rfl⟩ (fun _ _ _ _ _ => rfl) _
def Utf32BeFile : Prop := Utf (utf32C false) "utf-32-be"
theorem utf32BeFile : Utf32BeFile := utf _ ⟨fun _ _ _ _ => rfl⟩ (fun _ _ _ _ _ => rfl) _
def AsciiFile : Prop := Latin asciiC false "ascii"
theorem asciiFile : AsciiFile := latin _ ⟨fun _ _ _ _ => rfl⟩ (fun E n i e => by
  show (bufferOf i).bind _ = (bufferOf i).bind _
  congr 1; funext d; congr 1; funext e
  simp only [asciiC]; cases asciiDecodeX d (decH E e) n <;> rfl) _ _
def Latin1File : Prop := Latin latin1C true "iso8859-1"
theorem latin1File : Latin1File := latin _ ⟨fun _ _ _ _ => rfl⟩ (fun E n i e => by
  show (bufferOf i).bind _ = (bufferOf i).bind _
  congr 1; funext d; congr 1; funext e
  simp only [latin1C]; cases latin1DecodeC d (decH E e) <;> rfl) _ _
def RawFile : Prop := Escape rawC "raw-unicode-escape"
theorem rawFile : RawFile := escape _ ⟨fun _ _ _ _ => rfl⟩ (fun _ _ _ _ _ => rfl) _
def UniFile : Prop := Escape uniC "unicode-escape"
theorem uniFile : UniFile := escape _ ⟨fun _ _ _ _ => rfl⟩ (fun _ _ _ _ _ => rfl) _

end PyLean.TextLibs.Chs
