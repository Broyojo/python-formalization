import PyLean.TextLibs.Pun.Laws

/-! Lib/encodings/punycode.py: wrong functions that the laws refuse, and what the decoder raises for a big number. -/

namespace PyLean.TextLibs.Pun

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def buch : T := cs "bücher"
/-- The other characters in the order of the text -/
theorem segregate_wrong1 : ¬Law SegregateAt fun s => (s.filter (· < 128), s.filter (128 ≤ ·)) := wrong segregate_law [252, 228] (by decide)
/-- 128 counts as ASCII. -/
theorem segregate_wrong2 : ¬Law SegregateAt fun s => (s.filter (· ≤ 128), (segregate s).2) := wrong segregate_law [128] (by decide)
/-- A character that stands twice is given twice. -/
theorem segregate_wrong3 : ¬Law SegregateAt fun s => ((segregate s).1, (s.filter (128 ≤ ·)).foldr ins []) := wrong segregate_law [228, 228] (by decide)
theorem selectiveLen_wrong1 : ¬Law SelectiveLenAt fun a => ((a.1.countP fun (c : Nat) => decide ((c : Int) ≤ a.2) : Nat) : Int) := wrong selectiveLen_law ([97], 97) (by decide)
theorem selectiveLen_wrong2 : ¬Law SelectiveLenAt fun a => (a.1.length : Int) := wrong selectiveLen_law ([97], 97) (by decide)
theorem selectiveLen_wrong3 : ¬Law SelectiveLenAt fun _ => 0 := wrong selectiveLen_law ([97], 98) (by decide)
/-- index is not raised for the character itself. -/
theorem selectiveFind_wrong1 : ¬Law SelectiveFindAt fun a => (selectiveFind a.1 a.2.1 a.2.2.1 a.2.2.2).map fun p => (p.1 - 1, p.2) := wrong selectiveFind_law (buch, 252, -1, -1) (by decide)
/-- index is raised for the greater characters too. -/
theorem selectiveFind_wrong2 : ¬Law SelectiveFindAt fun a => (selectiveFind a.1 a.2.1 a.2.2.1 a.2.2.2).map fun p => (p.2, p.2) := wrong selectiveFind_law (buch, 99, -1, -1) (by decide)
/-- The search begins at pos itself. -/
theorem selectiveFind_wrong3 : ¬Law SelectiveFindAt fun a => selectiveFind a.1 a.2.1 a.2.2.1 (a.2.2.2 - 1) := wrong selectiveFind_law ([252, 252], 252, 0, 0) (by decide)
/-- A pos behind the end is no exception. -/
theorem selectiveFind_wrong4 : ¬Law SelectiveFindAt fun a => match selectiveFind a.1 a.2.1 a.2.2.1 a.2.2.2 with | .ok p => .ok p | .error _ => .ok (-1, -1) := wrong selectiveFind_law ([252], 252, 0, 1) (by decide)
/-- oldindex begins with 0. -/
theorem insertionUnsort_wrong1 : ¬Law InsertionUnsortAt fun a => unsortL a.1 a.2 0x80 [] 0 := wrong insertionUnsort_law (buch, [252]) (by decide)
/-- oldchar stays at 0x80. -/
theorem insertionUnsort_wrong2 : ¬Law InsertionUnsortAt fun a => a.2.foldlM (fun r c => (unsortL a.1 [c] 0x80 [] (-1)).map (r ++ ·)) [] := wrong insertionUnsort_law ([228, 252], [228, 252]) (by decide)
/-- Only the first place of each character is written. -/
theorem insertionUnsort_wrong3 : ¬Law InsertionUnsortAt fun a => insertionUnsort (a.1.foldr (fun c l => c :: l.filter (· ≠ c)) []) a.2 := wrong insertionUnsort_law ([228, 228], [228]) (by decide)
theorem tee_wrong1 : ¬Law TAt fun a => 36 * (a.1 + 1) - a.2 := wrong tee_law (0, 72) (by decide)
theorem tee_wrong2 : ¬Law TAt fun a => tee (a.1 - 1) a.2 := wrong tee_law (1, 60) (by decide)
theorem tee_wrong3 : ¬Law TAt fun a => max 1 (min 36 (36 * (a.1 + 1) - a.2)) := wrong tee_law (2, 72) (by decide)
theorem generateInteger_wrong1 : ¬Law GenerateIntegerAt fun a => generateInteger a.1 72 := wrong generateInteger_law (10, 0) (by decide)
/-- The digits in the other order -/
theorem generateInteger_wrong2 : ¬Law GenerateIntegerAt fun a => (generateInteger a.1 a.2).map List.reverse := wrong generateInteger_law (745, 72) (by decide)
/-- Capital letters -/
theorem generateInteger_wrong3 : ¬Law GenerateIntegerAt fun a => (generateInteger a.1 a.2).map upperB := wrong generateInteger_law (745, 72) (by decide)
/-- A number below 0 is taken for 0. -/
theorem generateInteger_wrong4 : ¬Law GenerateIntegerAt fun a => generateInteger (max 0 a.1) a.2 := wrong generateInteger_law (-1, 72) (by decide)
theorem adapt_wrong1 : ¬Law AdaptAt fun a => adapt a.1 false a.2.2 := wrong adapt_law (745, true, 6) (by decide)
theorem adapt_wrong2 : ¬Law AdaptAt fun a => adapt a.1 a.2.1 1 := wrong adapt_law (745, false, 6) (by decide)
/-- The loop runs once at most. -/
theorem adapt_wrong3 : ¬Law AdaptAt fun a => adapt (min a.1 20000) a.2.1 a.2.2 := wrong adapt_law (100000000, false, 1) (by decide)
/-- No division by zero for numchars 0 -/
theorem adapt_wrong4 : ¬Law AdaptAt fun a => adapt a.1 a.2.1 (if a.2.2 = 0 then 1 else a.2.2) := wrong adapt_law (5, false, 0) (by decide)
theorem generateIntegers_wrong1 : ¬Law GenerateIntegersAt fun a => intsL a.1 a.2 1 72 [] := wrong generateIntegers_law (0, [5000, 5000]) (by decide)
/-- baselen is not looked at. -/
theorem generateIntegers_wrong2 : ¬Law GenerateIntegersAt fun a => generateIntegers 0 a.2 := wrong generateIntegers_law (40, [100000, 100000]) (by decide)
/-- The bias stays at 72. -/
theorem generateIntegers_wrong3 : ¬Law GenerateIntegersAt fun a => a.2.foldlM (fun r d => (generateInteger d 72).map (r ++ ·)) [] := wrong generateIntegers_law (0, [5000, 5000]) (by decide)
/-- No '-' behind the ASCII characters -/
theorem punycodeEncode_wrong1 : ¬Law EncodeAt fun i => (punycodeEncode i).map (·.filter (· ≠ 45)) := wrong punycodeEncode_law (.str buch) (by decide)
/-- A '-' also when there are none -/
theorem punycodeEncode_wrong2 : ¬Law EncodeAt fun i => match i with | .str [252] => .ok (cs "-tda") | i => punycodeEncode i := wrong punycodeEncode_law (.str [252]) (by decide)
/-- Bytes are taken for a text. -/
theorem punycodeEncode_wrong3 : ¬Law EncodeAt fun i => match i with | .bytes b => encodeT b | i => punycodeEncode i := wrong punycodeEncode_law (.bytes [97]) (by decide)
/-- None is an AttributeError. -/
theorem punycodeEncode_wrong4 : ¬Law EncodeAt fun i => match i with | .other k => .error (.exc "AttributeError" k) | i => punycodeEncode i := wrong punycodeEncode_law (.other (cs "NoneType")) (by decide)
/-- extpos stays at a wrong character. -/
theorem decodeNumber_wrong1 : ¬Law DecodeNumberAt fun a => (decodeNumber a.1 a.2.1 a.2.2.1 a.2.2.2).map fun p => (p.1 - 1, p.2) := wrong decodeNumber_law (cs "!", 0, 72, cs "ignore") (by decide)
/-- Small letters are digits. -/
theorem decodeNumber_wrong2 : ¬Law DecodeNumberAt fun a => decodeNumber (upperB a.1) a.2.1 a.2.2.1 a.2.2.2 := wrong decodeNumber_law (cs "a", 0, 72, cs "strict") (by decide)
/-- The end of extended is never an exception. -/
theorem decodeNumber_wrong3 : ¬Law DecodeNumberAt fun a => decodeNumber a.1 a.2.1 a.2.2.1 (cs "ignore") := wrong decodeNumber_law (cs "9", 0, 72, cs "strict") (by decide)
/-- The weight of each digit is that of the first threshold. -/
theorem decodeNumber_wrong4 : ¬Law DecodeNumberAt fun a => decodeNumber a.1 a.2.1 0 a.2.2.2 := wrong decodeNumber_law (cs "KVA", 0, 72, cs "strict") (by decide)
theorem insertionSort_wrong1 : ¬Law InsertionSortAt fun a => sortL a.2.1 a.2.2 (a.2.1.length + 1) a.1 0x80 0 72 0 := wrong insertionSort_law (cs "bcher", cs "KVA", cs "strict") (by decide)
/-- The first error gives nothing at all. -/
theorem insertionSort_wrong2 : ¬Law InsertionSortAt fun a => match insertionSort a.1 a.2.1 (cs "strict") with | .ok t => .ok t | .error e => if a.2.2 = cs "strict" then .error e else .ok [] := wrong insertionSort_law (cs "a", cs "!", cs "ignore") (by decide)
/-- A character above U+10FFFF is left out. -/
theorem insertionSort_wrong3 : ¬Law InsertionSortAt fun a => (insertionSort a.1 a.2.1 a.2.2).map (·.filter (· ≠ 63)) := wrong insertionSort_law ([], cs "99999A", cs "replace") (by decide)
/-- The first '-' is taken for the last one. -/
theorem punycodeDecode_wrong1 : ¬Law DecodeAt fun a => match a.1 with | .bytes b => (insertionSort (b.takeWhile (· ≠ 45)) (upperB ((b.dropWhile (· ≠ 45)).drop 1)) a.2) | i => punycodeDecode i a.2 := wrong punycodeDecode_law (.bytes (cs "a-b-tda"), cs "ignore") (by decide)
/-- The places in the exception are those of extended. -/
theorem punycodeDecode_wrong2 : ¬Law DecodeAt fun a => match a.1 with | .bytes b => (match halves b a.2 with | .ok (x, y) => insertionSort x y a.2 | .error e => .error e) | i => punycodeDecode i a.2 := wrong punycodeDecode_law (.bytes (cs "a-!"), cs "strict") (by decide)
/-- replace leaves a byte above 127 out. -/
theorem punycodeDecode_wrong3 : ¬Law DecodeAt fun a => punycodeDecode a.1 (if a.2 = cs "replace" then cs "ignore" else a.2) := wrong punycodeDecode_law (.bytes [255, 45], cs "replace") (by decide)
/-- A text with other characters than ASCII is taken by its numbers. -/
theorem punycodeDecode_wrong4 : ¬Law DecodeAt fun a => match a.1 with | .str t => decodeB t a.2 | i => punycodeDecode i a.2 := wrong punycodeDecode_law (.str [252], cs "strict") (by decide)
/-- An mmap is taken for bytes. -/
theorem punycodeDecode_wrong5 : ¬Law DecodeAt fun a => match a.1 with | .mmap (some (b, _)) => punycodeDecode (.bytes b) a.2 | i => punycodeDecode i a.2 := wrong punycodeDecode_law (.mmap (some (cs "tda", 0)), cs "strict") (by decide)
/-- An mmap has no rfind(). -/
theorem punycodeDecode_wrong6 : ¬Law DecodeAt fun a => match a.1 with | .mmap (some _) => punycodeDecode (.other (cs "mmap.mmap")) a.2 | i => punycodeDecode i a.2 := wrong punycodeDecode_law (.mmap (some (cs "bcher-kva", 0)), cs "strict") (by decide)
/-- The position of an mmap is not looked at. -/
theorem punycodeDecode_wrong8 : ¬Law DecodeAt fun a => match a.1 with | .mmap (some (b, _)) => punycodeDecode (.mmap (some (b, 0))) a.2 | i => punycodeDecode i a.2 := wrong punycodeDecode_law (.mmap (some (cs "bcher-kva", 9)), cs "strict") (by decide)
/-- Only what is behind the position of an mmap is decoded. -/
theorem punycodeDecode_wrong9 : ¬Law DecodeAt fun a => match a.1 with | .mmap (some (b, p)) => punycodeDecode (.mmap (some (b.drop p, 0))) a.2 | i => punycodeDecode i a.2 := wrong punycodeDecode_law (.mmap (some (cs "bcher-kva", 2)), cs "strict") (by decide)
/-- An array is taken for bytes. -/
theorem punycodeDecode_wrong7 : ¬Law DecodeAt fun a => match a.1 with | .array b _ => punycodeDecode (.bytes b) a.2 | i => punycodeDecode i a.2 := wrong punycodeDecode_law (.array (cs "tda") 3, cs "strict") (by decide)
theorem codecEncode_wrong1 : ¬Law CodecEncodeAt fun i => (codecEncode i).map fun p => (p.1, p.1.length) := wrong codecEncode_law (.str buch) (by decide)
theorem codecEncode_wrong2 : ¬Law CodecEncodeAt fun i => (codecEncode i).map fun p => (p.1, 0) := wrong codecEncode_law (.str buch) (by decide)
theorem codecEncode_wrong3 : ¬Law CodecEncodeAt fun i => match codecEncode i with | .error _ => .ok ([], 0) | r => r := wrong codecEncode_law (.bytes [97]) (by decide)
/-- The length is that of the bytes of a memoryview. -/
theorem codecDecode_wrong1 : ¬Law CodecDecodeAt fun a => match a.1 with | .view (some (b, _)) => codecDecode (.bytes b) a.2 | i => codecDecode i a.2 := wrong codecDecode_law (.view (some (cs "ab-a", 2)), none) (by decide)
/-- Without errors the decoder ignores. -/
theorem codecDecode_wrong2 : ¬Law CodecDecodeAt fun a => codecDecode a.1 (some (a.2.getD (.str (cs "ignore")))) := wrong codecDecode_law (.bytes (cs "!"), none) (by decide)
/-- Another errors is taken for strict. -/
theorem codecDecode_wrong3 : ¬Law CodecDecodeAt fun a => match codecDecode a.1 a.2 with | .error (.exc "UnicodeError" _) => codecDecode a.1 none | r => r := wrong codecDecode_law (.bytes [], some (.other (cs "None"))) (by decide)
/-- errors is looked at behind the decoding. -/
theorem codecDecode_wrong4 : ¬Law CodecDecodeAt fun a => match a.1 with | .other _ => codecDecode a.1 none | i => codecDecode i a.2 := wrong codecDecode_law (.other (cs "int"), some (.str (cs "x"))) (by decide)
/-- An mmap is taken for bytes by the codec. -/
theorem codecDecode_wrong5 : ¬Law CodecDecodeAt fun a => match a.1 with | .mmap (some (b, _)) => codecDecode (.bytes b) a.2 | i => codecDecode i a.2 := wrong codecDecode_law (.mmap (some (cs "tda", 0)), none) (by decide)
/-- The codec takes an mmap from its beginning. -/
theorem codecDecode_wrong6 : ¬Law CodecDecodeAt fun a => match a.1 with | .mmap (some (b, _)) => codecDecode (.mmap (some (b, 0))) a.2 | i => codecDecode i a.2 := wrong codecDecode_law (.mmap (some (cs "bcher-kva", 9)), none) (by decide)
theorem incEncode_wrong1 : ¬Law (IncEncodeAt (σ := Nat)) fun a => (.ok [], a.1) := wrong incEncode_law (0, .str buch, none) (by decide)
theorem incEncode_wrong2 : ¬Law (IncEncodeAt (σ := Nat)) fun a => (punycodeEncode a.2.1, a.1 + 1) := wrong incEncode_law (0, .str [], none) (by decide)
/-- Nothing comes until final is true. -/
theorem incEncode_wrong3 : ¬Law (IncEncodeAt (σ := Nat)) fun a => if a.2.2 = none then (.ok [], a.1) else incEncode a.1 a.2.1 a.2.2 := wrong incEncode_law (0, .str buch, none) (by decide)
theorem incDecode_wrong1 : ¬Law IncDecodeAt fun a => incDecode (.str (cs "strict")) a.2.1 a.2.2 := wrong incDecode_law (.str (cs "ignore"), .bytes (cs "!"), none) (by decide)
theorem incDecode_wrong2 : ¬Law IncDecodeAt fun a => (match a.1 with | .str t => punycodeDecode a.2.1 t | .other _ => punycodeDecode a.2.1 (cs "strict"), a.1) := wrong incDecode_law (.other (cs "None"), .bytes [], none) (by decide)
theorem incDecode_wrong3 : ¬Law IncDecodeAt fun a => if a.2.2 = none then (.ok [], a.1) else incDecode a.1 a.2.1 a.2.2 := wrong incDecode_law (.str (cs "strict"), .bytes (cs "a-"), none) (by decide)
/-- The position of an mmap is not looked at. -/
theorem incDecode_wrong4 : ¬Law IncDecodeAt fun a => match a.2.1 with | .mmap (some (b, _)) => incDecode a.1 (.mmap (some (b, 0))) a.2.2 | i => incDecode a.1 i a.2.2 := wrong incDecode_law (.str (cs "strict"), .mmap (some (cs "bcher-kva", 9)), none) (by decide)

/-! ### What the decoder raises -/
/-- The decoder refuses bytes that are no Punycode with a UnicodeError, for each of the three errors. -/
def OnlyUnicodeErrors : Prop := ∀ b errors, IsHandler errors → ∀ c m, punycodeDecode (.bytes b) errors = .error (.exc c m) → c = "UnicodeError"
theorem onlyUnicodeErrors_refuted : ¬OnlyUnicodeErrors := fun h =>
  absurd (h (cs "99999999999999999999a") (cs "strict") (.inl rfl) "OverflowError" (cs "Python int too large to convert to C ssize_t") (by decide)) (by decide)

end PyLean.TextLibs.Pun
