import PyLean.Registry
import PyLean.UnicodeObj.Diff
import PyLean.UnicodeObj.ObjectReg
import PyLean.UnicodeObj.CodecReg
import PyLean.UnicodeObj.FormatReg
import PyLean.UnicodeObj.TextReg
import PyLean.UnicodeObj.MethReg
import PyLean.UnicodeObj.CodecsEntries
import PyLean.UnicodeObj.WideReg
import PyLean.UnicodeObj.Utf8Reg
import PyLean.UnicodeObj.Utf8EncReg
import PyLean.UnicodeObj.Utf7Reg
import PyLean.UnicodeObj.Ucs1Reg
import PyLean.UnicodeObj.CharmapReg
import PyLean.UnicodeObj.CodecsPyEntries
import PyLean.UnicodeObj.WriterCoreReg
import PyLean.UnicodeObj.Utf8ExReg
import PyLean.UnicodeObj.CmTrReg
import PyLean.UnicodeObj.SccReg
import PyLean.UnicodeObj.RepTabReg
import PyLean.UnicodeObj.JrsReg
import PyLean.UnicodeObj.FromFormatReg
import PyLean.UnicodeObj.SrReg
import PyLean.UnicodeObj.TpWrong
import PyLean.UnicodeObj.CharmapCutWrong
import PyLean.UnicodeObj.EncApiReg
import PyLean.UnicodeObj.CapiNewReg
import PyLean.UnicodeObj.CapiWideReg
import PyLean.UnicodeObj.CapiFsReg
import PyLean.UnicodeObj.CtorReg
import PyLean.UnicodeObj.MiscReg
import PyLean.UnicodeObj.CodecsInitReg
import PyLean.UnicodeObj.CodecsWrapReg

/-!
All of `Objects/unicodeobject.c`, `Objects/unicode_writer.c`, `Objects/unicode_format.c`,
`Objects/unicode_formatter.c`, `Objects/stringlib/`, `Objects/unicodectype.c`, CPython 3.15.2. The registry is split by slice:
`ObjectReg` (kinds, compare, concat, writer, iterators, stringlib glue),
`CodecReg` (codecs and error handlers), `FormatReg` (`%`, `str.format`, the format
spec mini-language) and `TextReg` (ctype, case mapping, translate, repr).
-/

namespace PyLean.UnicodeObj

open PyLean.Registry

def entries : List Entry := objectEntries ++ codecEntries ++ formatEntries ++ textEntries ++ methEntries ++ codecsEntries ++ wideEntries ++ utf8Entries ++ utf8EncEntries ++ utf7Entries ++ ucs1Entries ++ charmapEntries ++ codecsPyEntries ++ writerCoreEntries ++ utf8ExEntries ++ cmtrEntries ++ sccSearchEntries ++ sccCompareEntries ++ sccConcatEntries ++ rtxEntries ++ jrsEntries ++ fromFormatEntries ++ srEntries ++ uencEntries ++ capiNewEntries ++ capiWideEntries ++ capiFsEntries ++ ctorEntries ++ miscEntries ++ codecsInitEntries ++ codecsWrapEntries

end PyLean.UnicodeObj
