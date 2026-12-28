import PyLean.CoreLibs.Operator.NameCut
import PyLean.UnicodeObj.CodecsPyModel
import PyLean.TextLibs.CsvModel

/-! The cut of `NameCut` is the one that the models of codecs.py (`cutUtf8`, `cut100`) and `_csv` (`cutBytes`) use. -/

namespace PyLean.NameCut

theorem cutChars_eq_cutUtf8 : ∀ (n : Nat) (l : List Char), cutChars n l = UnicodeObj.CodecsPy.cutUtf8 n l
  | _, [] => rfl
  | n, c :: cs => by simp only [cutChars, UnicodeObj.CodecsPy.cutUtf8, cutChars_eq_cutUtf8]

theorem cut100_eq (s : String) : cut100 s = UnicodeObj.CodecsPy.cut100 s := by
  simp only [cut100, cut, UnicodeObj.CodecsPy.cut100, cutChars_eq_cutUtf8]

theorem cutChars_eq_cutBytes : ∀ (n : Nat) (l : List Char), cutChars n l = TextLibs.Csv.cutBytes n l
  | _, [] => rfl
  | n, c :: cs => by simp only [cutChars, TextLibs.Csv.cutBytes, cutChars_eq_cutBytes]

end PyLean.NameCut
