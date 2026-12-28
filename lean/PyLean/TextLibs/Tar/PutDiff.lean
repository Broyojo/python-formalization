import PyLean.TextLibs.Tar.Diff
import PyLean.TextLibs.Tar.Extract
import PyLean.TextLibs.Ta.InfoDiff
import PyLean.TextLibs.Zm.Diff

/-! `tarx.*` difftest cases, see difftest/textlibs_tarput.py. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Taf

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf PyLean.TextLibs.Ta
open PyLean.TextLibs.Wv (B outE nul mp inJ ot oi low lift set_ self_)
open PyLean.TextLibs.Gz (nat t1 i1 b1)

def jStat (j : Json) : Stat := let l := jList j; let g (k : Nat) := inJ (l.getD k .null)
  ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, jNum (l.getD 7 .null), g 8⟩
def jClock (j : Json) : Clock := let l := jList j; let g (k : Nat) := inJ (l.getD k .null); ⟨g 0, g 1, g 2, g 3, g 4, g 5⟩
def isaX (c : String) (e : PyExc) : Bool := if c = "FilterError" then isFilterE e else isaD c e
def gone : String := "[Errno 99] gone: \"f'n\""
def bad : String := "[Errno 98] bad"
/-- The attributes of the OSErrors of the difftest, which their class and text tell there -/
def infoX (e : PyExc) : T × Option T := if e.message = gone then (cs "gone", some (cs "\"f'n\"")) else if e.message = bad then (cs "bad", none) else (cs "None", none)
def reprX (e : PyExc) : T := if e.message = gone then cs e.className ++ cs "(99, 'gone')" else if e.message = bad then cs e.className ++ cs "(98, 'bad')" else excRepr e
/-- What a filter of the difftest answers: None; the member; another; the member, after it has closed the archive; the member with another name and type, a copy of it -/
def filterX (g : Nat) (m : Mem) (p : T) : AM DS Nat (Option Mem) := do
  let j ← low (ask "filter" [p, m.ti.name] [g, m.id] id)
  let l := jList j
  match nat (l.getD 0 .null) with
  | 0 => return none
  | 1 => return some m
  | 2 => return some (jMem (l.getD 1 .null))
  | 3 => do close (fileD .null); return some m
  | _ => do let c ← copyOf m.ti; return some ⟨c.id, { c.ti with name := jT (l.getD 1 .null), type := jT (l.getD 2 .null) }⟩
def plat (j : Json) (k : Nat) : Bool := jB ((jList j).getD k .null)
def exD (tab pl : Json) (sep : Nat) : ExW DS Nat T Nat := { walkD tab with
  isA := isaX
  paths := { pathD sep with copy := fun _ t => return t }
  out := owD
  newline := ask "newline" [] [] jU
  localtime := fun n => ask "localtime" [nT n] [] jClock
  filemode := fun n => ask "filemode" [] [n] jT
  abspath := fun p => ask "abspath" [p] [] jT
  drive := fun p => ask "splitdrive" [p] [] jT
  listdir := fun p => ask "listdir" [p] [] fun j => (jList j).map jT
  openF := fun p m => ask "bopen" [p, m] [] nat
  nameOf := fun f => ask "fname" [[f]] [] jT
  fileno := fun f => ask "fileno" [[f]] [] inJ
  lstat := fun p => ask "lstat" [p] [] jStat
  stat := fun p => ask "stat" [p] [] jStat
  fstat := fun n => ask "fstat" [] [n] jStat
  readlink := fun p => ask "readlink" [p] [] jT
  hasPwd := plat pl 0
  hasGrp := plat pl 1
  hasDev := plat pl 2
  pwuid := fun n => ask "pwuid" [] [n] jT
  grgid := fun n => ask "grgid" [] [n] jT
  major := fun n => ask "major" [] [n] inJ
  minor := fun n => ask "minor" [] [n] inJ
  call := filterX
  osInfo := infoX
  reprE := reprX
  isStream := fun f => f == 9
  buffered := fun f => ask "buffered" [f.name] ([(f.fileobj : Int), f.offset, f.size, f.position, if f.closed = true then 1 else 0, f.index] ++ f.map.flatMap blkI) jU
  exists_ := fun p => ask "exists" [p] [] jB
  lexists := fun p => ask "lexists" [p] [] jB
  isdirP := fun p => ask "isdir" [p] [] jB
  realpath := fun p => ask "realpath1" [p] [] jT
  makedirs := fun p => ask "makedirs" [p] [] jU
  mkdir := fun p m => ask "mkdir" [p] (oI m) jU
  unlink := fun p => ask "unlink" [p] [] jU
  symlink := fun a b => ask "symlink" [a, b] [] jU
  link := fun a b => ask "link" [a, b] [] jU
  mkfifo := fun p => ask "mkfifo" [p] [] jU
  mknod := fun p m d => ask "mknod" [p] [m, d] jU
  makedev := fun a b => ask "makedev" [] [a, b] inJ
  truncate := fun f => ask "ftruncate" [[f]] [] jU
  geteuid := ask "geteuid" [] [] inJ
  grnam := fun t => ask "grnam" [t] [] inJ
  pwnam := fun t => ask "pwnam" [t] [] inJ
  lchown := fun p a b => ask "lchown" [p] [a, b] jU
  chown := fun p a b => ask "chown" [p] [a, b] jU
  chmod := fun p m => ask "chmod" [p] [m] jU
  utime := fun p t => ask "utime" [p, nT t] [] jU
  nt := plat pl 3
  hasMkfifo := plat pl 4
  hasMknod := plat pl 5
  hasMakedev := plat pl 6
  hasGeteuid := plat pl 7
  hasLchown := plat pl 8
  hasUtime := plat pl 9 }
def jFlt (j : Json) : Flt Nat := match j with | .str "trusted" => .trusted | .str "tar" => .tar | .str "data" => .data | j => .given (nat j)
def fltJ (f : Flt Nat) : Json := match f with | .trusted => "trusted" | .tar => "tar" | .data => "data" | .given g => toJson g
def jExc (j : Json) : PyExc := let l := jList j; .named ((l.getD 0 .null).getStr?.toOption.getD "") ((l.getD 1 .null).getStr?.toOption.getD "")
def jFArg (j : Json) : FArg Nat := let l := jList j; match (l.getD 0 .null).getStr?.toOption.getD "" with
  | "text" => .text (jT (l.getD 1 .null))
  | "call" => .call (nat (l.getD 1 .null))
  | "other" => .other (jT (l.getD 1 .null)) (jOpt jExc (l.getD 2 .null))
  | _ => .none_
def jXArg (j : Json) : XArg Nat := let l := jList j; match (l.getD 0 .null).getStr?.toOption.getD "" with
  | "text" => .text (jT (l.getD 1 .null))
  | "call" => .obj (nat (l.getD 1 .null))
  | _ => .none_
def opX (tab pl : Json) (W : CompW DS Nat) (C : Cls) (xf : XArg Nat) (j : Json) : Ta.M (Held × DS) Json := do
  let l := jList j; let g (k : Nat) := l.getD k .null
  let s ← self_
  let V := exD tab pl (if plat pl 10 = true then 92 else 47)
  let m0 : Mem := (ref s (g 1)).getD ⟨0, tiInit []⟩
  let either := fun (j : Json) => match jList j with | [.str _, n] => Sum.inl (jT n) | _ => Sum.inr ((ref s j).getD ⟨0, tiInit []⟩)
  match (g 0).getStr?.toOption.getD "" with
  | "gettarinfo" => onT (mp mj (gettarinfo V.toAddW (jT (g 1)) (jOpt jT (g 2)) (jOpt nat (g 3))))
  | "list" => onT (nul (listAll V.toAddW fuel (jB (g 1)) (jOpt (fun l => (jList l).filterMap (ref s)) (g 2))))
  | "add" => onT (nul (add V.toAddW (match g 4 with | .null => none | k => some fun m => filterX (nat k) m []) (jB (g 3)) fuel (jT (g 1)) (jOpt jT (g 2))))
  | "addfile" => onT (nul (addfile V.toFileW m0.ti (jOpt nat (g 2))))
  | "getfilter" => onT (mp fltJ (lift (getFilter xf (jFArg (g 1)))))
  | "extractall" => onT (nul (extractall V fuel fuel xf (jT (g 1)) (jOpt (fun l => (jList l).map either) (g 2)) (jB (g 3)) (jFArg (g 4))))
  | "nofix" => onT (nul (noFixup V m0.ti.name (jT (g 2))))
  | "extract" => onT (nul (extract V fuel fuel xf (either (g 1)) (jT (g 2)) (jB (g 3)) (jB (g 4)) (jFArg (g 5))))
  | "getextract" => onT (mp (fun r => match r with | none => .null | some (a, b) => toJson [memJ a, memJ b]) (getExtract V fuel (either (g 1)) (jFlt (g 2)) (jT (g 3))))
  | "extractone" => onT (nul (extractOne V fuel fuel m0 (jT (g 2)) (jB (g 3)) (jB (g 4)) (jOpt jFlt (g 5))))
  | "nonfatal" => onT (nul (nonfatal V (jExc (g 1))))
  | "fatal" => onT (nul (fatal V (jExc (g 1))))
  | "extractfile" => onT (mp mj (extractfile V fuel fuel (either (g 1))))
  | "member" => onT (nul (extractMember V fuel fuel m0 (jT (g 2)) (jB (g 3)) (jB (g 4)) (jOpt jFlt (g 5)) (jOpt jT (g 6))))
  | "makedir" => onT (nul (makedir V m0.ti (jT (g 2))))
  | "makefile" => onT (nul (makefile V m0.ti (jT (g 2))))
  | "makeunknown" => onT (nul (makeunknown V m0.ti (jT (g 2))))
  | "makefifo" => onT (nul (low (makefifo V (jT (g 2)))))
  | "makedev" => onT (nul (low (makedevice V m0.ti (jT (g 2)))))
  | "makelink" => onT (nul (makelink V fuel fuel m0 (jT (g 2))))
  | "makelinkwith" => onT (nul (makelinkWith V fuel (fun m => extractMember V fuel fuel m (jT (g 2)) true false (jOpt jFlt (g 3)) (jOpt jT (g 4))) m0 (jT (g 2)) (jOpt jFlt (g 3)) (jOpt jT (g 4))))
  | "chown" => onT (nul (low (chown V m0.ti (jT (g 2)) (jB (g 3)))))
  | "chmod" => onT (nul (low (chmod V m0.ti (jT (g 2)))))
  | "utime" => onT (nul (low (utime V m0.ti (jT (g 2)))))
  | _ => top W C j
def mainD : MainW DS Nat where
  parse d l := ask "parse" (d :: l.map Zm.declT) [] fun j =>
    let g (k : String) := fld j k
    { verbose := jB (g "verbose"), filter := jOpt jT (g "filter"), list := jOpt jT (g "list"), extract := jOpt (fun l => (jList l).map jT) (g "extract"), create := jOpt (fun l => (jList l).map jT) (g "create"), test := jOpt jT (g "test") }
  bye n t := ask "bye" [t] [n] jU
  help := ask "help" [] [] jT
  say t := ask "say" [t] [] jU
  sayErr t := ask "sayerr" [t] [] jU
  ext t := ask "splitext" [t] [] jT
  isTar t := ask "istar" [t] [] jB
  opened a b := ask "open" [a, b] [] nat
  enter h := ask "enter" [] [h] nat
  leave h b := ask "exit" [] [h, if b = true then 1 else 0] jU
  members h := ask "members" [] [h] jT
  list h v := ask "list" [] [h, if v = true then 1 else 0] jU
  extractall h p f := ask "extractall" [p, oo f] [h] jU
  add h f := ask "add" [f] [h] jU
def runX (fn : String) (j : Json) : Except String Json := do
  let s : DS := { tape := jList (fld j "tape") }
  let logJ (s : DS) := toJson (s.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])
  match fn with
  | "tarx.seq" =>
    let tab := fld j "tab"
    let r := seqC heldJ (opX tab (fld j "plat") (compD tab) (jCls (fld j "cls")) (jXArg (fld j "xf"))) (jList (fld j "args")) ({ tf := jOpt jTF (fld j "tf") }, s)
    return Json.mkObj [("ok", toJson [toJson r.1, logJ r.2])]
  | "tarx.main" =>
    let r := nul (main mainD) s
    return Json.mkObj [("ok", toJson [outE id r.1, logJ r.2])]
  | f => throw s!"unknown fn {f}"
end PyLean.TextLibs.Taf
