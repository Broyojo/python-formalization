import PyLean.TextLibs.Chs.PairDiff
import PyLean.TextLibs.Chs.Coders

/-! Handler for the cases of difftest/textlibs_codercodecs.py (`ZK.`) -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli

/-- x i is the i-th argument that may be left out. -/
def chcOps (x : Nat → Option V) (s : String) (args : List V) : Option (L V) := match s, args with
  | "incEncInit", [o] => chcInit "codecs.IncrementalEncoder" { self := o, errors := x 0, mapping := x 1 }
  | "incDecInit", [o] => chcInit "codecs.IncrementalDecoder" { self := o, errors := x 0, mapping := x 1 }
  | "writerInit", [o, t] => chcInit "codecs.StreamWriter" { self := o, stream := [t], errors := x 0, mapping := x 1 }
  | "readerInit", [o, t] => chcInit "codecs.StreamReader" { self := o, stream := [t], errors := x 0, mapping := x 1 }
  | "incEnc", [o, i] => chcStep "codecs.charmap_encode" (o, i, x 0)
  | "incDec", [o, i] => chcStep "codecs.charmap_decode" (o, i, x 0)
  | "writerEnc", [o, i] => chcStream "Codec.encode" (o, i, x 0)
  | "readerDec", [o, i] => chcStream "Codec.decode" (o, i, x 0)
  | "hexEnc", [i] => zcoCode "binascii.b2a_hex" (i, x 0)
  | "hexDec", [i] => zcoCode "binascii.a2b_hex" (i, x 0)
  | "hexEncM", [o, i] => zcoMethod "binascii.b2a_hex" (o, i, x 0)
  | "hexDecM", [o, i] => zcoMethod "binascii.a2b_hex" (o, i, x 0)
  | "hexEncI", [o, i] => chcWhole "binascii.b2a_hex" (o, i, x 0)
  | "hexDecI", [o, i] => chcWhole "binascii.a2b_hex" (o, i, x 0)
  | "b64Enc", [i] => zcoCode "base64.encodebytes" (i, x 0)
  | "b64Dec", [i] => zcoCode "base64.decodebytes" (i, x 0)
  | "b64EncM", [o, i] => zcoMethod "base64.encodebytes" (o, i, x 0)
  | "b64DecM", [o, i] => zcoMethod "base64.decodebytes" (o, i, x 0)
  | "b64EncI", [o, i] => chcWhole "base64.encodebytes" (o, i, x 0)
  | "b64DecI", [o, i] => chcWhole "base64.decodebytes" (o, i, x 0)
  | "qpEnc", [i] => chqCode true (i, x 0)
  | "qpDec", [i] => chqCode false (i, x 0)
  | "qpEncM", [o, i] => chqMethod true (o, i, x 0)
  | "qpDecM", [o, i] => chqMethod false (o, i, x 0)
  | "qpEncI", [o, i] => chqWhole true (o, i, x 0)
  | "qpDecI", [o, i] => chqWhole false (o, i, x 0)
  | "rotEntry", [] => rotEntry ()
  | "rotFile", [f, g] => rotFile (f, g)
  | "undefEnc", [o, i] => undefBody (o, i, x 0)
  | "undefDec", [o, i] => undefBody (o, i, x 0)
  | "undefEncI", [o, i] => undefBody (o, i, x 0)
  | "undefDecI", [o, i] => undefBody (o, i, x 0)
  | _, _ => none

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
