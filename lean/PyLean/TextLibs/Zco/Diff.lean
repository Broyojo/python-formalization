import PyLean.TextLibs.Chs.CodersDiff
import PyLean.TextLibs.Zco.Model
import PyLean.TextLibs.Bom.Diff

/-! Handler for the cases of difftest/textlibs_zipcodecs.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The codecs of zlib and bz2, and the registry entries of punycode and idna; `x i` is the i-th argument that may be left out. -/
def kopZco (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if s.startsWith "ZE." then match chsNames.lookup (s.drop 3).toString with | some p => return (← go p) | none => throw s
  if s.startsWith "ZK." then match chcOps x (s.drop 3).toString args with | some p => return (← go p) | none => throw s
  let z := s.startsWith "ZZ"
  let k := if z then zcoZ else zcoB
  let n := if z then "zlib" else "bz2"
  if !(z || s.startsWith "ZB.") then throw s else
  match (s.drop 3).toString, args with
  | "encodeF", [i] => go (zcoCode k.compress (i, x 0))
  | "decodeF", [i] => go (zcoCode k.decompress (i, x 0))
  | "encode", [o, i] => go (zcoMethod k.compress (o, i, x 0))
  | "decode", [o, i] => go (zcoMethod k.decompress (o, i, x 0))
  | "encInit", [o] => go (zcoInit "compressobj" k.comp (o, x 0))
  | "decInit", [o] => go (zcoInit "decompressobj" k.decomp (o, x 0))
  | "encReset", [o] => go (zcoReset "compressobj" k.comp o)
  | "decReset", [o] => go (zcoReset "decompressobj" k.decomp o)
  | "feed", [o, i] => go (zcoFeed "compressobj" "compress" ⟨o, i, x 0⟩)
  | "take", [o, i] => go (if z then zcoFeed "decompressobj" "decompress" ⟨o, i, x 0⟩ else zcoTake ⟨o, i, x 0⟩)
  | "entry", [] => go (zcoEntry z n (n ++ "_encode") (n ++ "_decode") ())
  | "puny", [] => go (zcoPair "punycode" ())
  | "idna", [] => go (zcoPair "idna" ())
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
