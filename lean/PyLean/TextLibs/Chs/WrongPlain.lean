import PyLean.TextLibs.Chs.Plain
import PyLean.TextLibs.Chs.Wrong

/-! Wrong functions that the laws of Chs/Plain.lean refuse. -/

namespace PyLean.TextLibs.Chs

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Wrap

def inc (e : String) : Inc := { errors := some (textO (lit e)) }
def DecodeLaw (C : Codec) (g : Env → Nat → O → Option O → Py (Str × Nat)) : Prop := ∀ E n i e, PlDecodeAt C E n i e (g E n i e)
def EncodeLaw (C : Codec) (g : Env → Nat → Inc → O → Py Bytes) : Prop := ∀ E n s i, PlEncodeAt C E n s i (g E n s i)
def IncDecodeLaw (C : Codec) (g : Env → Nat → Inc → O → Py Str) : Prop := ∀ E n s i, PlIncDecodeAt C E n s i (g E n s i)
def BufferLaw (C : Codec) (g : Env → Nat → O → O → O → Py (Str × Nat)) : Prop := ∀ E n i e f, PlBufferAt C E n i e f (g E n i e f)
def ReaderLaw (C : Codec) (g : Env → Nat → O → Option O → Py (Str × Nat)) : Prop := ∀ E n i e, PlReaderAt C E n i e (g E n i e)
variable {C : Codec} {name : String} {b : Bool}
theorem noDecode {g} (r : Utf C name) (i e) (w : g {} 9 i e ≠ plDecode C {} 9 i e) : ¬DecodeLaw C g := fun l => w ((r.1 {} 9 i e _).1 (l {} 9 i e))
theorem noEncode {g} (r : ∀ E n self input final y, PlEncodeAt C E n self input y ↔ y = plEncode C E n self input final) (s i) (w : g {} 9 s i ≠ plEncode C {} 9 s i none) : ¬EncodeLaw C g := fun l => w ((r {} 9 s i none _).1 (l {} 9 s i))
theorem noIncDecode {g} (r : Latin C b name) (s i) (w : g {} 9 s i ≠ plIncDecode C {} 9 s i none) : ¬IncDecodeLaw C g := fun l => w ((r.2.1 {} 9 s i none _).1 (l {} 9 s i))
theorem noBuffer {g} (r : Escape C name) (i e f) (w : g {} 9 i e f ≠ plBuffer C {} 9 (inc "") i e f) : ¬BufferLaw C g := fun l => w ((r.2.1 {} 9 (inc "") i e f _).1 (l {} 9 i e f))
theorem noReader {g} (r : Escape C name) (i e) (w : g {} 9 i e ≠ plReader C {} 9 (inc "") i e) : ¬ReaderLaw C g := fun l => w ((r.2.2.1 {} 9 (inc "") i e _).1 (l {} 9 i e))

/-- The end of the data is not the end of the input. -/
theorem plDecode_wrong1 : ¬DecodeLaw utf8C (fun E n i e => plReader utf8C E n (inc "") i e) := noDecode utf8File (bytesO [0x41, 0xc3]) none (by decide +kernel)
/-- errors is not given on. -/
theorem plDecode_wrong2 : ¬DecodeLaw utf8C (fun E n i _ => plDecode utf8C E n i none) := noDecode utf8File (bytesO [0xff]) (some (textO (lit "ignore"))) (by decide +kernel)
/-- The other byte order -/
theorem plDecode_wrong3 : ¬DecodeLaw (utf16C true) (plDecode (utf16C false)) := noDecode utf16LeFile (bytesO [0x41, 0]) none (by decide +kernel)
/-- The number is that of the characters. -/
theorem plDecode_wrong4 : ¬DecodeLaw utf8C (fun E n i e => (plDecode utf8C E n i e).map fun r => (r.1, r.1.length)) := noDecode utf8File (bytesO [0xc3, 0xa9]) none (by decide +kernel)
theorem plEncode_wrong1 : ¬EncodeLaw utf8C (fun E n _ i => plEncode utf8C E n (inc "strict") i none) := noEncode utf8File.2.1 (inc "ignore") (textO [0xd800]) (by decide +kernel)
/-- Without the attribute it is 'strict'. -/
theorem plEncode_wrong2 : ¬EncodeLaw utf8C (fun E n s i => plEncode utf8C E n { s with errors := some (s.errors.getD strictO) } i none) := noEncode utf8File.2.1 { errors := none } (textO [0x41]) (by decide +kernel)
theorem plEncode_wrong3 : ¬EncodeLaw (utf16C true) (fun E n s i => plEncode (utf16C false) E n s i none) := noEncode utf16LeFile.2.1 (inc "strict") (textO [0x41]) (by decide +kernel)
/-- ascii.py with the encoder of latin_1.py -/
theorem plEncode_wrong4 : ¬EncodeLaw asciiC (fun E n s i => plEncode latin1C E n s i none) := noEncode asciiFile.1 (inc "strict") (textO [0xe9]) (by decide +kernel)
theorem plIncDecode_wrong1 : ¬IncDecodeLaw asciiC (fun E n s i => plIncDecode latin1C E n s i none) := noIncDecode asciiFile (inc "strict") (bytesO [0xe9]) (by decide +kernel)
theorem plIncDecode_wrong2 : ¬IncDecodeLaw asciiC (fun E n _ i => plIncDecode asciiC E n (inc "strict") i none) := noIncDecode asciiFile (inc "ignore") (bytesO [0xe9]) (by decide +kernel)
theorem plIncDecode_wrong3 : ¬IncDecodeLaw latin1C (fun E n s i => plIncDecode latin1C E n { s with errors := some (s.errors.getD strictO) } i none) := noIncDecode latin1File { errors := none } (bytesO [0xe9]) (by decide +kernel)
/-- final is always true. -/
theorem plBuffer_wrong1 : ¬BufferLaw uniC (fun E n i e _ => plBuffer uniC E n (inc "") i e (boolO true)) := noBuffer uniFile (bytesO [92]) (textO (lit "strict")) (boolO false) (by decide +kernel)
theorem plBuffer_wrong2 : ¬BufferLaw uniC (fun E n i _ f => plBuffer uniC E n (inc "") i strictO f) := noBuffer uniFile (bytesO [92]) (textO (lit "ignore")) (boolO true) (by decide +kernel)
/-- A backslash and its x are no escape for the other file. -/
theorem plBuffer_wrong3 : ¬BufferLaw uniC (fun E n i e f => plBuffer rawC E n (inc "") i e f) := noBuffer uniFile (bytesO [92, 120, 52, 49]) (textO (lit "strict")) (boolO true) (by decide +kernel)
/-- A text is refused. -/
theorem plBuffer_wrong4 : ¬BufferLaw rawC (fun E n i e f => match i.text with | some _ => (bufferOf i).map fun d => (d, 0) | none => plBuffer rawC E n (inc "") i e f) := noBuffer rawFile (textO [0x41]) (textO (lit "strict")) (boolO true) (by decide +kernel)
theorem plReader_wrong1 : ¬ReaderLaw uniC (fun E n i e => plDecode uniC E n i e) := noReader uniFile (bytesO [0x41, 92]) none (by decide +kernel)
theorem plReader_wrong2 : ¬ReaderLaw uniC (fun E n i _ => plReader uniC E n (inc "") i none) := noReader uniFile (bytesO [92, 120, 65, 65 + 20]) (some (textO (lit "ignore"))) (by decide +kernel)
theorem plReader_wrong3 : ¬ReaderLaw uniC (fun E n i e => (plReader uniC E n (inc "") i e).map fun r => (r.1, (i.buffer.getD (.ok [])).toOption.getD [] |>.length)) := noReader uniFile (bytesO [0x41, 92]) none (by decide +kernel)

end PyLean.TextLibs.Chs
