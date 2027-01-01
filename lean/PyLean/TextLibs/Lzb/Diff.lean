import PyLean.TextLibs.Lzb.Zstd
import PyLean.TextLibs.Cma.Diff

/-! Handler for the cases of difftest/textlibs_lzbfiles.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The three classes of files and compression/_common/_streams.py; `x i` is the i-th argument that may be left out. -/
def kopLzb (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  let k : V → T := fun _ => cs "AnObject"
  let r := "_check_can_read"
  match s, args with
  | "B.open", [o] => go (lzOpen o)
  | "B.mayRead", [o] => go (lzMay "readable" "File not open for reading" o)
  | "B.mayWrite", [o] => go (lzMay "writable" "File not open for writing" o)
  | "B.maySeek", [o] => go (lzMaySeek o)
  | "D.readable", [o] => go (lzYes o)
  | "D.make", [o, f, g] => go (lzMake ⟨o, f, g, x 0, match x 1 with | some v => [(cs "a", v)] | none => []⟩)
  | "D.close", [o] => go (lzEnd o)
  | "D.seekable", [o] => go (lzCan o)
  | "D.readinto", [o, b] => go (lzInto (o, b))
  | "D.read", [o] => go (lzRead (o, x 0))
  | "D.readall", [o] => go (lzAll (o, k))
  | "D.rewind", [o] => go (lzBack o)
  | "D.seek", [o, n] => go (lzSeek (o, n, x 0))
  | "D.tell", [o] => go (lzTell o)
  | s, args => match s, args with
    | "L.make", [o] => go (lzmMake ⟨o, x 0, x 1, x 2, x 3, x 4, x 5⟩)
    | "L.close", [o] => go (lzClose false o)
    | "L.closed", [o] => go (lzGone o)
    | "L.name", [o] => go (lzName o)
    | "L.mode", [o] => go (lzMode 3 o)
    | "L.fileno", [o] => go (lzNo o)
    | "L.seekable", [o] => go (lzSeeks o)
    | "L.readable", [o] => go (lzHas 1 o)
    | "L.writable", [o] => go (lzHas 3 o)
    | "L.peek", [o] => go (lzAsk r "peek" (.int (-1)) (o, x 0))
    | "L.read", [o] => go (lzAsk r "read" (.int (-1)) (o, x 0))
    | "L.read1", [o] => go (lzRead1 (o, x 0))
    | "L.readline", [o] => go (lzAsk r "readline" (.int (-1)) (o, x 0))
    | "L.write", [o, d] => go (lzWrite (o, d))
    | "L.seek", [o, n] => go (lzGoto "_check_can_seek" (o, n, x 0))
    | "L.tell", [o] => go (lzTellF o)
    | "L.open", [f] => go (lzmOpen ⟨f, x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7⟩)
    | "L.compress", [d] => go (lzmPack ⟨d, x 0, x 1, x 2, x 3⟩)
    | "L.decompress", [d] => go (lzmUnpack ⟨d, x 0, x 1, x 2, k⟩)
    | s, args => match s, args with
      | "Z.make", [o, f] => go (lzbMake ⟨o, f, x 0, x 1⟩)
      | "Z.close", [o] => go (lzClose true o)
      | "Z.closed", [o] => go (lzGone o)
      | "Z.name", [o] => go (lzName o)
      | "Z.mode", [o] => go (lzMode 3 o)
      | "Z.fileno", [o] => go (lzNo o)
      | "Z.seekable", [o] => go (lzSeeks o)
      | "Z.readable", [o] => go (lzHas 1 o)
      | "Z.writable", [o] => go (lzHas 3 o)
      | "Z.peek", [o] => go (lzAsk r "peek" (.int 0) (o, x 0))
      | "Z.read", [o] => go (lzAsk r "read" (.int (-1)) (o, x 0))
      | "Z.read1", [o] => go (lzRead1 (o, x 0))
      | "Z.readinto", [o, b] => go (lzAsk1 r "readinto" (o, b))
      | "Z.readline", [o] => go (lzbLines "readline" (o, x 0))
      | "Z.readlines", [o] => go (lzbLines "readlines" (o, x 0))
      | "Z.write", [o, d] => go (lzWrite (o, d))
      | "Z.writelines", [o, d] => go (lzbPutAll (o, d))
      | "Z.seek", [o, n] => go (lzGoto "_check_can_seek" (o, n, x 0))
      | "Z.tell", [o] => go (lzTellF o)
      | "Z.open", [f] => go (lzbOpen ⟨f, x 0, x 1, x 2, x 3, x 4⟩)
      | "Z.compress", [d] => go (lzbPack (d, x 0))
      | "Z.decompress", [d] => go (lzbUnpack (d, k))
      | s, args => match s, args with
        | "S.nbytes", [d] => go (lzsBytes d)
        | "S.make", [o, f] => go (lzsMake ⟨o, f, x 0, x 1, x 2, x 3⟩)
        | "S.close", [o] => go (lzsClose o)
        | "S.write", [o, d] => go (lzsWrite (o, d))
        | "S.flush", [o] => go (lzsSync (o, x 0))
        | "S.read", [o] => go (lzsRead (o, x 0))
        | "S.read1", [o] => go (lzRead1 (o, x 0))
        | "S.readinto", [o, b] => go (lzAsk1 r "readinto" (o, b))
        | "S.readinto1", [o, b] => go (lzAsk1 r "readinto1" (o, b))
        | "S.readline", [o] => go (lzAsk r "readline" (.int (-1)) (o, x 0))
        | "S.seek", [o, n] => go (lzGoto r (o, n, x 0))
        | "S.peek", [o] => go (lzAsk r "peek" (.int (-1)) (o, x 0))
        | "S.next", [o] => go (lzsNext o)
        | "S.tell", [o] => go (lzsTell o)
        | "S.fileno", [o] => go (lzNo o)
        | "S.name", [o] => go (lzName o)
        | "S.mode", [o] => go (lzMode 2 o)
        | "S.closed", [o] => go (lzsGone o)
        | "S.seekable", [o] => go (lzSeeks o)
        | "S.readable", [o] => go (lzHas 1 o)
        | "S.writable", [o] => go (lzHas 2 o)
        | "S.open", [f] => go (lzsOpen ⟨f, x 0, x 1, x 2, x 3, x 4, x 5, x 6⟩)
        | s, args => match s, args with
          | "I.make", [o, a, b] => go (lzsInfo (o, a, b))
          | "I.repr", [o] => go (lzsShow o)
          | "I.set", [o, n, v] => go (lzsFixed (o, n, v))
          | "I.head", [v] => go (lzsHead v)
          | "I.train", [v, n] => go (lzsTrain ⟨v, n, k⟩)
          | "I.final", [d, v, n, l] => go (lzsFinal ⟨d, v, n, l, k⟩)
          | "I.compress", [d] => go (lzsPack ⟨d, x 0, x 1, x 2⟩)
          | "I.decompress", [d] => go (lzsUnpack ⟨d, x 0, x 1, k⟩)
          | "I.boundsC", [o] => go (lzsBounds true o)
          | "I.boundsD", [o] => go (lzsBounds false o)
          | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
