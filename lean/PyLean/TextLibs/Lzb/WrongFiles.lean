import PyLean.TextLibs.Lzb.Files
import PyLean.TextLibs.Lzb.WrongStreams

/-! Lib/lzma.py and Lib/bz2.py: wrong functions that the laws of Lzb/Files.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- self of a file that is open for writing; w is the number of the mode. -/
def lzP (w : Int := 3) (r : List (String × List A) := []) (x : List (String × A) := []) : World := lzSW r (x ++ [("_mode", int w)])
/-- What is opened and made -/
def lzM (r : List (String × List A) := []) (x : List (String × A) := []) : World := lzSW (r ++ [("builtins.open", [o 50]), ("LZMACompressor", [o 51]), ("BZ2Compressor", [o 52]), ("_streams.DecompressReader", [o 53]), ("io.BufferedReader", [o 54]), ("LZMAFile", [o 55]), ("BZ2File", [o 56]), ("io.TextIOWrapper", [o 57]), ("io.text_encoding", [txt "locale"]), ("LZMADecompressor", [o 58]), ("BZ2Decompressor", [o 59]), ("_streams.BaseStream.writelines", [o 60]), ("repr", [txt "R"])]) x
def lmA : LzmBy := ⟨me1, some (st "/x"), none, none, none, none, none⟩
def lmP : LzmBy := { lmA with mode := some (st "w") }
def lbA : LzbBy := ⟨me1, st "/x", none, none⟩
def lbP : LzbBy := { lbA with mode := some (st "w") }
def loA : LzmOpenBy := ⟨st "/x", none, none, none, none, none, none, none, none⟩
def loT : LzmOpenBy := { loA with mode := some (st "rt") }
def boA : LzbOpenBy := ⟨st "/x", none, none, none, none, none⟩
def boT : LzbOpenBy := { boA with mode := some (st "rt") }
def luA : LzmUnpackBy := ⟨bz "zz", none, none, none, fun _ => cs "X"⟩
/-- One stream, and then one that is broken: e is what decompress() raises. -/
def lzU (e : A) : World := { run := fun c s => if c.fn = cs "getattr" && (match c.args with | [_, .str n] => decide (n = cs "unused_data") | _ => false) then ((if s.log.any fun d => d.fn = cs "getattr" && (match d.args with | [_, .str n] => decide (n = cs "unused_data") | _ => false) then bzA "" else bzA "u"), s.attrs) else (lzM [("decompress", [bzA "ab", e])] [("eof", yes)]).run c s }
def lzQ : World := lzM [] [("eof", yes)]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
