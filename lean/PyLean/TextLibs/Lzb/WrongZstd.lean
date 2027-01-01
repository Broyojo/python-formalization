import PyLean.TextLibs.Lzb.Zstd
import PyLean.TextLibs.Lzb.WrongFiles

/-! Lib/compression/zstd/_zstdfile.py and __init__.py: wrong functions that the laws of Lzb/Zstd.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def zfW (r : List (String × List A) := []) (x : List (String × A) := []) : World := lzM (r ++ [("io.open", [o 50]), ("ZstdCompressor", [o 61]), ("ZstdDecompressor", [o 62]), ("ZstdFile", [o 63]), ("_zstd.get_frame_info", [.ok (V.list [.int 5, .int 0])]), ("FrameInfo", [o 64]), ("_zstd.train_dict", [bzA "d"]), ("_zstd.finalize_dict", [bzA "e"]), ("ZstdDict", [o 65]), ("_zstd.get_param_bounds", [o 66]), ("super().__setattr__", [nn]), ("readline", [bzA "l"])])
  (x ++ [("decompressed_size", int 5), ("dictionary_id", int 0), ("value", int 100), ("dict_content", bzA "c")])
def zfP (r : List (String × List A) := []) (x : List (String × A) := []) : World := zfW r (x ++ [("_mode", int 2)])
def zsA : LzsBy := ⟨me1, st "/x", none, none, none, none⟩
def zsO : LzsBy := { zsA with mode := some (st "w"), level := some (.int 3) }
def zopA : LzsOpenBy := ⟨st "/x", none, none, none, none, none, none, none⟩
def zopT : LzsOpenBy := { zopA with mode := some (st "rt") }
def ztrA : LzsTrainBy := ⟨V.list [bz "ab", bz "c"], .int 9, fun _ => cs "X"⟩
def zfiA : LzsEndBy := ⟨.obj 70, V.list [bz "ab", bz "c"], .int 9, .int 3, fun _ => cs "X"⟩
def zpaA : LzsPackBy := ⟨bz "abc", none, none, none⟩
def zunA : LzsUnpackBy := ⟨bz "zz", none, none, fun _ => cs "X"⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
