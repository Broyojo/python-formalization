import PyLean.UnicodeObj.ObjectDiff
import PyLean.UnicodeObj.CodecDiff
import PyLean.UnicodeObj.FormatDiff
import PyLean.UnicodeObj.TextDiff
import PyLean.UnicodeObj.MethDiff
import PyLean.UnicodeObj.CodecsDiff
import PyLean.UnicodeObj.Utf8EncDiff
import PyLean.UnicodeObj.L1CmDiff
import PyLean.UnicodeObj.CmTrDiff
import PyLean.UnicodeObj.CodecsPyDiff
import PyLean.UnicodeObj.WriterCoreDiff
import PyLean.UnicodeObj.Utf8ExDiff
import PyLean.UnicodeObj.SccDiff
import PyLean.UnicodeObj.RepTabDiff
import PyLean.UnicodeObj.JrsDiff
import PyLean.UnicodeObj.SrDiff
import PyLean.UnicodeObj.EncApiDiff
import PyLean.UnicodeObj.CapiNewDiff
import PyLean.UnicodeObj.CapiWideDiff
import PyLean.UnicodeObj.CapiFsDiff
import PyLean.UnicodeObj.CtorDiff
import PyLean.UnicodeObj.MiscDiff
import PyLean.UnicodeObj.CodecsWrapDiff

/-! Differential-testing handler for `unicodeobj` cases (`"mod": "unicodeobj"`). -/

namespace PyLean.UnicodeObj

open Lean PyLean PyLean.Diff

def handler : Handler := fun fn j =>
  (ObjectDiff.handler fn j) <|> (CodecDiff.handler fn j) <|> (FormatDiff.handler fn j)
    <|> (TextDiff.handler fn j) <|> (MethDiff.handler fn j) <|> (CodecsDiff.handler fn j)
    <|> (Utf8EncDiff.handler fn j) <|> (L1CmDiff.handler fn j) <|> (CmTrDiff.handler fn j) <|> (CodecsPyDiff.handler fn j) <|> (WriterCoreDiff.handler fn j) <|> (Utf8ExDiff.handler fn j) <|> (SccDiff.handler fn j) <|> (RepTabDiff.handler fn j) <|> (JrsDiff.handler fn j) <|> (SrDiff.handler fn j) <|> (EncApiDiff.handler fn j) <|> (CapiNewDiff.handler fn j) <|> (CapiWideDiff.handler fn j) <|> (CapiFsDiff.handler fn j) <|> (CtorDiff.handler fn j) <|> (MiscDiff.handler fn j) <|> (Wrap.Diff.handler fn j) <|> some (throw s!"unknown fn {fn}")

end PyLean.UnicodeObj
