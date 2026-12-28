import PyLean.TextLibs.Mb.SingleDiff
import PyLean.TextLibs.Mb.Maildir

/-! `mb.md` difftest cases for `Maildir`, see difftest/textlibs_mbmd.py. -/

namespace PyLean.TextLibs.Mb.Md

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf PyLean.TextLibs.Ta
open PyLean.TextLibs.Wv (B outE nul mp inJ ot oi low lift set_ self_)
open PyLean.TextLibs.Gz (nat)
open PyLean.Binary64 (F64)

def jF (j : Json) : F64 := F64.ofBits (nat j)
def fT (x : F64) : T := (toString x.bits).toList.map (·.toNat)
def jTs (j : Json) : List T := (jList j).map jT
def mdD (p : Json) (ls : B) : MdW DS Fi :=
  { sfD p ls with
    now := ask "now" [] [] jF, mtime := fun a => ask "mtime" [a] [] jF, atime := fun a => ask "atime" [a] [] jF, utime := fun p a m => ask "utime" [p, fT a, fT m] [] jU
    isdir := fun p => ask "isdir" [p] [] jB, listdir := fun p => ask "listdir" [p] [] jTs, mkdir := fun p => ask "mkdir" [p] [] jU, rmdir := fun p => ask "rmdir" [p] [] jU, look := fun p => ask "look" [p] [] jU
    osOpen := fun p => ask "osopen" [p] [] inJ, osClose := fun n => ask "osclose" [] [n] jU, walk := fun p => ask "walk" [p] [] nat
    walkNext := fun n => ask "walknext" [] [n] (jOpt fun j => let l := jList j; (jT (l.getD 0 .null), jTs (l.getD 1 .null), jTs (l.getD 2 .null)))
    build := fun g f => ask "build" [[f.1]] (match g with | some g => [g] | none => []) nat
    setSub := fun m t => ask "setsub" [t] [m] jU, setInf := fun m t => ask "setinf" [t] [m] jU, setDat := fun m d => ask "setdat" [fT d] [m] jU }
def mdJ (s : Mdir) : Json := toJson [toJson s.path, (match s.factory with | none => .null | some n => toJson n), toJson [s.tmp, s.new, s.cur], toJson (s.toc.map fun p => [p.1, p.2]), toJson [fT s.mcur, fT s.mnew, fT s.read, fT s.skew], toJson s.colon, toJson s.count]
def jMIn (j : Json) : MIn := let l := jList j; ⟨jIn (l.getD 0 .null), jOpt (fun j => let l := jList j; (jT (l.getD 0 .null), jT (l.getD 1 .null), jF (l.getD 2 .null))) (l.getD 1 .null)⟩
def jArg (j : Json) : Arg := let l := jList j; if jB (l.getD 0 .null) then .inl (jT (l.getD 1 .null)) else .inr (jT (l.getD 1 .null))
def mdOp (W : MdW DS Fi) (j : Json) : DM DS Json := do
  let l := jList j; let g (k : Nat) := l.getD k .null
  let k := jT (g 1)
  match (g 0).getStr?.toOption.getD "" with
  | "add" => mp toJson (add W 2000 (jMIn (g 1)))
  | "remove" => nul (remove W k)
  | "discard" => nul (discard W k)
  | "set" => nul (setitem W 2000 k (jMIn (g 2)))
  | "message" => mp toJson (getMessage W k)
  | "bytes" => mp toJson (getBytes W k)
  | "file" => mp (fun p => pxJ ⟨p.cls, p.part, p.file.map (·.1), p.pos, p.start, p.stop⟩) (getFile W k)
  | "info" => mp toJson (getInfo W k)
  | "setinfo" => nul (setInfo W k (jArg (g 2)))
  | "flags" => mp toJson (getFlags W k)
  | "setflags" => nul (setFlags W k (jArg (g 2)))
  | "addflag" => nul (addFlag W k (jArg (g 2)))
  | "rmflag" => nul (removeFlag W k (jArg (g 2)))
  | "keys" => mp toJson (iterkeys W)
  | "has" => mp toJson (contains W k)
  | "len" => mp toJson (len W)
  | "folders" => mp toJson (listFolders W)
  | "folder" => mp mdJ (getFolder W k)
  | "addfolder" => mp mdJ (addFolder W k)
  | "rmfolder" => nul (removeFolder W 200 k)
  | "clean" => nul (clean W)
  | "next" => mp (fun o => match o with | none => .null | some n => toJson n) (next W (fun k => low (ask "item" [k] [] nat)) 50)
  | "noop" => nul noop
  | _ => raise .modelFuel
def mdRun (W : MdW DS Fi) (ops : List Json) : Mdir → Ta.M DS (List Json) := fun s => match ops with
  | [] => return []
  | o :: r => fun u =>
    let (x, s, u) := mdOp W o (s, u)
    let e := toJson [match x with | .ok j => Json.mkObj [("ok", j)] | .error e => toJson [e.className, e.message], mdJ s]
    match mdRun W r s u with | (.ok l, u) => (.ok (e :: l), u) | (.error x, u) => (.error x, u)
def runMd (j : Json) : Except String Json := do
  let g (k : String) := fld j k
  let W := mdD (g "plat") (jT (g "linesep"))
  let l := jList (g "new"); let a (k : Nat) := l.getD k .null
  let m : Ta.M DS Json := do
    let s ← init W (jT (a 0)) (jONat (a 1)) (jB (a 2)) (inJ (g "count"))
    let s := { s with colon := nat (g "colon") }
    return toJson (mdJ s :: (← mdRun W (jList (g "ops")) s))
  let r := m { tape := jList (g "tape") }
  return Json.mkObj [("ok", toJson [outE id r.1, toJson (r.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])])]
end PyLean.TextLibs.Mb.Md
