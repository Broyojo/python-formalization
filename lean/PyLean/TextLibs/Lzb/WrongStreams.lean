import PyLean.TextLibs.Lzb.Streams
import PyLean.TextLibs.Dbm.WrongDumb

/-! Lib/compression/_common/_streams.py: wrong functions that the laws of Lzb/Streams.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def bzA (t : String) : A := .ok (bz t)
def clsA (t : String) : A := .ok (cls t)
/-- self of a reader or of a file that is open for reading, at the position 100 -/
def lzSW (r : List (String × List A) := []) (x : List (String × A) := []) : World := slW (x ++ [("_fp", o 10), ("_buffer", o 11), ("_compressor", o 12), ("_decompressor", o 13), ("_decomp_factory", o 14), ("_decomp_args", .ok (dictV [(cs "format", .int 0)])), ("_trailing_error", .ok (V.list [])), ("_eof", no), ("_pos", int 100), ("_size", int (-1)), ("_mode", int 1), ("closed", no), ("eof", no), ("needs_input", yes),
  ("unused_data", bzA ""), ("_closefp", yes), ("_close_fp", yes), ("name", txt "/x"), ("nbytes", int 7), ("FLUSH_BLOCK", int 1), ("FLUSH_FRAME", int 2), ("last_mode", int 0)])
  (r ++ [("", [bzA "ab", bzA ""]), ("read", [bzA "zz", bzA ""]), ("decompress", [bzA "ab", bzA "c"]), ("compress", [bzA "pq"]), ("flush", [bzA "rs"]), ("write", [int 2]), ("memoryview", [o 31]), ("with", [o 32, o 34]), ("cast", [o 33]), ("len", [int 4]), ("seekable", [yes]), ("readable", [yes]), ("writable", [yes]), ("seek", [int 3]), ("tell", [int 4]), ("fileno", [int 5]), ("isinstance", [yes]), ("readall", [o 16])])
/-- The decoder is at its end, and more is behind: what decompress() raises then. -/
def lzE (e : A) (t : A := .ok (V.list [])) : World := lzSW [("decompress", [e]), ("", [o 13])] [("eof", yes), ("unused_data", bzA "x"), ("_trailing_error", t)]
/-- Nothing is left. -/
def lzZ : World := lzSW [("read", [bzA ""])] [("eof", yes)]
def lzB : LzBy := ⟨me1, .obj 10, .obj 14, none, [(cs "options", .none)]⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
