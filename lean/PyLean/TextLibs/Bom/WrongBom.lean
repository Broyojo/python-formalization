import PyLean.TextLibs.Bom.Model
import PyLean.TextLibs.Lzb.WrongStreams

/-! Lib/encodings/utf_8_sig.py, utf_16.py and utf_32.py: wrong functions that the laws of Bom/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def bomP (l : List V) : A := .ok (V.list l)
/-- self at the begin of a text -/
def boW (r : List (String × List A) := []) (x : List (String × A) := []) : World := slW (x ++ [("first", int 1), ("errors", txt "strict"), ("encoder", nn), ("decoder", nn), ("byteorder", txt "little")])
  (r ++ [("codecs.utf_8_encode", [bomP [bz "ab", .int 2]]), ("codecs.utf_8_decode", [bomP [st "ab", .int 2]]), ("codecs.utf_16_encode", [bomP [bz "xa", .int 1]]), ("codecs.utf_16_decode", [bomP [st "a", .int 4]]), ("codecs.utf_16_ex_decode", [bomP [st "a", .int 4, .int (-1)]]), ("", [bomP [bz "q", .int 1]]), ("codecs.BufferedIncrementalDecoder.getstate", [bomP [bz "s", .int 0]]), ("codecs.CodecInfo", [o 20]), ("codecs.IncrementalEncoder.__init__", [nn]), ("codecs.BOM_UTF8.startswith", [no]), ("delattr", [nn])])
/-- The same later -/
def boL (r : List (String × List A) := []) : World := boW r [("first", int 0), ("encoder", o 30), ("decoder", .ok (cls "codecs.utf_16_be_decode"))]
def boBig : World := boW [] [("byteorder", txt "big")]
def bomI : V := bytesV (bomT ++ cs "ab")
def biA : BomIncBy := ⟨me1, st "ab", none⟩
def bbA : BomBufBy := ⟨me1, bomI, st "strict", .bool false⟩
def bsA : BomStreamBy := ⟨me1, bomI, none⟩
def knA : V → T := fun _ => cs "X"
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
