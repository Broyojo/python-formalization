import PyLean.TextLibs.Bom.Model
import PyLean.TextLibs.Lzb.Diff

/-! Handler for the cases of difftest/textlibs_bomcodecs.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The codecs with a mark at the begin; `x i` is the i-th argument that may be left out. -/
def kopBom (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  let n : Nat := 5000000
  let t : BomView := ⟨fun v => if v = .obj (n + 3) then cs "é" ++ List.replicate 120 'n'.toNat else cs "AnObject", fun v =>
    if v = .obj n ∨ v = .obj (n + 4) ∨ v = .obj (n + 5) then some none else if v = .obj (n + 1) then some (some (Ut.valueX (cs "operation forbidden on released memoryview object")))
    else if v = .obj (n + 2) then some (some (builtinX "BufferError" [] (cs "memoryview: underlying buffer is not C-contiguous"))) else none⟩
  let ie := "codecs.IncrementalEncoder"
  let id := "codecs.BufferedIncrementalDecoder"
  match s, args with
  | "E8.encode", [i] => go (bomEncode (i, x 0))
  | "E8.decode", [i] => go (bomDecode (i, x 0))
  | "E8.incInit", [o] => go (bomInit ie "first" (.int 1) (o, x 0))
  | "E8.incEncode", [o, i] => go (bomIncEnc ⟨o, i, x 0⟩)
  | "E8.incReset", [o] => go (bomReset ie "first" (.int 1) o)
  | "E8.incGet", [o] => go (bomState o)
  | "E8.incSet", [o, v] => go (bomPut (o, v))
  | "E8.decInit", [o] => go (bomInit id "first" (.int 1) (o, x 0))
  | "E8.buffer", [o, i, e, f] => go (bomBuffer ⟨o, i, e, f⟩)
  | "E8.decReset", [o] => go (bomReset id "first" (.int 1) o)
  | "E8.decGet", [o] => go (bomDecState o)
  | "E8.decSet", [o, v] => go (bomDecPut (o, v))
  | "E8.writeReset", [o] => go (bomClear "codecs.StreamWriter" "encode" o)
  | "E8.write", [o, i] => go (bomWrite ⟨o, i, x 0⟩)
  | "E8.readReset", [o] => go (bomClear "codecs.StreamReader" "decode" o)
  | "E8.read", [o, i] => go (bomRead ⟨o, i, x 0⟩)
  | "E8.entry", [] => go (bomEntry "utf-8-sig" ())
  | s, args =>
    let k := if s.startsWith "E16" then bom16 else bom32
    if !(s.startsWith "E16." || s.startsWith "E32.") then throw s else
    match (s.drop 4).toString, args with
    | "decode", [i] => go (bomWide k (i, x 0))
    | "incInit", [o] => go (bomInit ie "encoder" .none (o, x 0))
    | "incEncode", [o, i] => go (bomWideInc k ⟨o, i, x 0⟩)
    | "incReset", [o] => go (bomReset ie "encoder" .none o)
    | "incGet", [o] => go (bomWideState o)
    | "incSet", [o, v] => go (bomWidePut k (o, v))
    | "decInit", [o] => go (bomInit id "decoder" .none (o, x 0))
    | "buffer", [o, i, e, f] => go (bomWideBuf k (⟨o, i, e, f⟩, t))
    | "decReset", [o] => go (bomReset id "decoder" .none o)
    | "decGet", [o] => go (bomWideDec k o)
    | "decSet", [o, v] => go (bomWideSet k (o, v))
    | "writeInit", [o, f] => go ((if s.startsWith "E16" then bomWriter else bomEarly) "encoder" (o, f, x 0))
    | "writeReset", [o] => go (bomReset "codecs.StreamWriter" "encoder" .none o)
    | "write", [o, i] => go (bomWideWrite k ⟨o, i, x 0⟩)
    | "readReset", [o] => go (bomClear "codecs.StreamReader" "decode" o)
    | "read", [o, i] => go (bomWideRead k (⟨o, i, x 0⟩, t))
    | "entry", [] => go (bomEntry k.name ())
    | _, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
