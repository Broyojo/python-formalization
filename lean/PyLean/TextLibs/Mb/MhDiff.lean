import PyLean.TextLibs.Mb.MaildirDiff
import PyLean.TextLibs.Mb.Mh

/-! `mb.mh` difftest cases for `MH`, see difftest/textlibs_mbmh.py. -/

namespace PyLean.TextLibs.Mb.Mh

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf PyLean.TextLibs.Ta
open PyLean.TextLibs.Wv (B outE nul mp inJ ot oi low lift set_ self_)
open PyLean.TextLibs.Gz (nat)
open PyLean.TextLibs.Mb.Md (mdD jTs)

def mhD (p : Json) (ls : B) : MhW DS Fi :=
  { mdD p ls with
    osNew := fun p => ask "osnew" [p] [] inJ, osTrunc := fun p => ask "ostrunc" [p] [] inJ
    openT := fun p m => ask "opent" [p, m] [] (fun j => (nat j, p)), nextLine := fun f => ask "line" [[f.1]] [] (jOpt jT), writeT := fun f t => ask "writet" [[f.1], t] [] jU
    buildM := fun f => ask "build" [[f.1]] [] nat, addSeq := fun m t => ask "addseq" [t] [m] jU }
def sqJ (d : Sq) : Json := toJson (d.map fun p => toJson [toJson p.1, toJson p.2])
def jSq (j : Json) : Sq := (jList j).map fun p => let l := jList p; (jT (l.getD 0 .null), (jList (l.getD 1 .null)).map inJ)
def mhJ (s : Mbx Fi) : Json := toJson [toJson s.path, (match s.factory with | none => .null | some n => toJson n), toJson s.locked, (match s.file with | none => .null | some f => toJson f.1), (match s.nextKey with | none => .null | some n => toJson n)]
def jHIn (j : Json) : HIn := let l := jList j; ⟨jIn (l.getD 0 .null), jOpt jTs (l.getD 1 .null)⟩
def mhOp (W : MhW DS Fi) (j : Json) : HM DS Fi Json := do
  let l := jList j; let g (k : Nat) := l.getD k .null
  let k := inJ (g 1)
  match (g 0).getStr?.toOption.getD "" with
  | "add" => mp toJson (add W 2000 (jHIn (g 1)))
  | "remove" => nul (remove W k)
  | "set" => nul (setitem W 2000 k (jHIn (g 2)))
  | "message" => mp toJson (getMessage W 2000 k)
  | "bytes" => mp toJson (getBytes W k)
  | "file" => mp (fun p => pxJ ⟨p.cls, p.part, p.file.map (·.1), p.pos, p.start, p.stop⟩) (getFile W k)
  | "keys" => mp toJson (iterkeys W)
  | "has" => mp toJson (contains W k)
  | "len" => mp toJson (len W)
  | "lock" => nul (lock W 50)
  | "unlock" => nul (unlock W)
  | "close" => nul (close W)
  | "flush" => nul flush
  | "folders" => mp toJson (listFolders W)
  | "folder" => mp mhJ (getFolder W (jT (g 1)))
  | "addfolder" => mp mhJ (addFolder W (jT (g 1)))
  | "rmfolder" => nul (removeFolder W (jT (g 1)))
  | "getseq" => mp sqJ (getSequences W 2000)
  | "setseq" => nul (setSequences W 50 (jSq (g 1)))
  | "pack" => nul (pack W 2000)
  | _ => raise .modelFuel
def mhRun (W : MhW DS Fi) (ops : List Json) : Mbx Fi → Ta.M DS (List Json) := fun s => match ops with
  | [] => return []
  | o :: r => fun u =>
    let (x, s, u) := mhOp W o (s, u)
    let e := toJson [match x with | .ok j => Json.mkObj [("ok", j)] | .error e => toJson [e.className, e.message], mhJ s]
    match mhRun W r s u with | (.ok l, u) => (.ok (e :: l), u) | (.error x, u) => (.error x, u)
def runMh (j : Json) : Except String Json := do
  let g (k : String) := fld j k
  let W := mhD (g "plat") (jT (g "linesep"))
  let l := jList (g "new"); let a (k : Nat) := l.getD k .null
  let m : Ta.M DS Json := do
    let s ← init W (jT (a 0)) (jONat (a 1)) (jB (a 2))
    return toJson (mhJ s :: (← mhRun W (jList (g "ops")) s))
  let r := m { tape := jList (g "tape") }
  return Json.mkObj [("ok", toJson [outE id r.1, toJson (r.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])])]
end PyLean.TextLibs.Mb.Mh
