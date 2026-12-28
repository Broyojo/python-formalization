import PyLean.TextLibs.Ta.ProcDiff
import PyLean.TextLibs.Tar.Open

/-! `tarf.*` difftest cases, see difftest/textlibs_tarfile.py. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Taf

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf PyLean.TextLibs.Ta
open PyLean.TextLibs.Wv (B outE nul mp inJ ot oi low lift set_ self_)
open PyLean.TextLibs.Gz (nat t1 i1 b1)

def oo (o : Option T) : T := match o with | none => [0] | some t => 1 :: t
def isaD (c : String) (e : PyExc) : Bool :=
  let n := e.className
  let os := ["OSError", "FileNotFoundError", "FileExistsError", "PermissionError"]
  if c = "Exception" then n != "KeyboardInterrupt" else if c = "zlib.error" then n == "error" else if c = "lzma.LZMAError" then n == "LZMAError" else if c = "zstd.ZstdError" then n == "ZstdError" else if c = "OSError" then os.contains n else n == c
def fileD (tab : Json) : FileW DS Nat where
  read f n := ask "fread" [[f]] [n] jT
  tell f := ask "ftell" [[f]] [] inJ
  seek f n := ask "fseek" [[f]] [n] jU
  write f b := ask "fwrite" [[f], b] [] jU
  close f := ask "fclose" [[f]] [] jU
  err m := ask "err" [m] [] jU
  txt := txtD tab
  intB b := txtD.look tab "intb" (toJson b) inJ
  isA := isaD
def walkD (tab : Json) : WalkW DS Nat := { fileD tab with
  normpath := fun p => ask "normpath" [p] [] jT
  dirname := fun p => ask "dirname" [p] [] jT
  zlib := ask "import" [cs "zlib"] [] jU }
def openD (tab : Json) : OpenW DS Nat := { walkD tab with
  exists_ := fun n => ask "exists" [oo n] [] jB
  abspath := fun n => ask "abspath" [n] [] jT
  openF := fun n m => ask "bopen" [oo n, m] [] nat
  truth := fun f => ask "truth" [[f]] [] jB
  nameOf := fun f => ask "nameof" [[f]] [] fun j => match j.getInt? with | .ok _ => none | _ => jOpt jT j
  modeOf := fun f => ask "modeof" [[f]] [] (jOpt jT) }
def nT : Num → T | .none => [] | .int n => cs (toString n) | .float x => cs ("f" ++ toString x.bits)
def oI (o : Option Int) : List Int := match o with | none => [0] | some n => [1, n]
def oN (o : Option Nat) : List Int := match o with | none => [0] | some n => [1, n]
def srcT : Nat ⊕ Option T → T | .inl f => [2, f] | .inr n => oo n
def compD (tab : Json) : CompW DS Nat := { openD tab with
  imp := fun m => ask "import" [cs m] [] jU
  gzip := fun n m l f t => ask "gzip" [oo n, m, nT t] (l :: oN f) nat
  bz2 := fun s m l => ask "bz2" [srcT s, m] [l] nat
  xz := fun s m p => ask "xz" [srcT s, m] (oI p) nat
  zst := fun s m l o d => ask "zst" [srcT s, m] (oI l ++ oN o ++ oN d) nat
  stream := fun n m c f b l p t => ask "stream" [oo n, m, c, nT t] (oN f ++ [b, l] ++ oI p) nat
  deprecated := ask "deprecated" [cs "version"] [3, 20] jU }

def memJ (m : Mem) : Json := toJson [toJson m.id, tiJ' m.ti]
def jMem (j : Json) : Mem := let l := jList j; ⟨nat (l.getD 0 .null), jTI (l.getD 1 .null)⟩
def dictJ (l : List (Int × T)) : Json := toJson (l.map fun p => toJson [toJson p.1, toJson p.2])
def jDict (j : Json) : List (Int × T) := (jList j).map fun p => let l := jList p; (inJ (l.getD 0 .null), jT (l.getD 1 .null))
def tfJ (s : TF Nat) : Json := toJson [toJson s.cls, ot s.name, toJson s.mode, toJson s.rawMode, toJson s.fileobj, toJson s.ext, toJson s.stream, toJson s.fmt, toJson s.dereference, toJson s.ignoreZeros, toJson s.encoding, toJson s.errors, toJson (s.pax.map fun p => [p.1, p.2]), toJson s.debug, toJson s.errorlevel, oi s.copybufsize, toJson s.closed,
  toJson (s.members.map memJ), toJson s.loaded, toJson s.offset, toJson (s.inodes.map fun p => toJson [toJson p.1.1, toJson p.1.2, toJson p.2]), dictJ s.unames, dictJ s.gnames, match s.first with | none => unset | some none => .null | some (some m) => memJ m, toJson s.made]
def jTF (j : Json) : TF Nat := let l := jList j; let g (k : Nat) := l.getD k .null
  { cls := jT (g 0), name := jOpt jT (g 1), mode := jT (g 2), rawMode := jT (g 3), fileobj := nat (g 4), ext := jB (g 5), stream := jB (g 6), fmt := inJ (g 7), dereference := jB (g 8), ignoreZeros := jB (g 9), encoding := jT (g 10), errors := jT (g 11), pax := jPairs (g 12), debug := inJ (g 13), errorlevel := inJ (g 14), copybufsize := jOI (g 15), closed := jB (g 16),
    members := (jList (g 17)).map jMem, loaded := jB (g 18), offset := inJ (g 19), inodes := (jList (g 20)).map fun p => let l := jList p; ((inJ (l.getD 0 .null), inJ (l.getD 1 .null)), jT (l.getD 2 .null)), unames := jDict (g 21), gnames := jDict (g 22), first := match g 23 with | .str _ => none | .null => some none | m => some (some (jMem m)), made := nat (g 24) }
def jKw (j : Json) : Kw := let g (k : String) : Option Json := (j.getObjVal? k).toOption
  { fmt := (g "format").bind jOI, dereference := (g "dereference").bind (jOpt jB), ignoreZeros := (g "ignore_zeros").bind (jOpt jB), encoding := (g "encoding").bind (jOpt jT), errors := match g "errors" with | some e => jT e | none => cs "surrogateescape", pax := (g "pax_headers").bind (jOpt jPairs), debug := (g "debug").bind jOI, errorlevel := (g "errorlevel").bind jOI, copybufsize := (g "copybufsize").bind jOI, stream := match g "stream" with | some b => jB b | none => false,
    compresslevel := (g "compresslevel").map inJ, preset := (g "preset").map jOI, mtime := (g "mtime").map jNum, level := (g "level").map jOI, options := (g "options").map (jOpt nat), dict := (g "zstd_dict").map (jOpt nat) }
def jCls (j : Json) : Cls := let l := jList j; let g (k : Nat) := l.getD k .null
  { cls := jT (g 0), fmt := inJ (g 1), dereference := jB (g 2), ignoreZeros := jB (g 3), encoding := jT (g 4), debug := inJ (g 5), errorlevel := inJ (g 6) }
structure Held where
  tf : Option (TF Nat)
  its : List It := []
def heldJ (h : Held) : Json := match h.tf with | none => .null | some t => tfJ t
/-- A method of the archive, if there is one -/
def onT {α : Type} (m : AM DS Nat α) : Ta.M (Held × DS) α := fun s => match s.1.tf with
  | none => (.error .modelFuel, s)
  | some t => let r := m (t, s.2); (r.1, { s.1 with tf := some r.2.1 }, r.2.2)
def mj (m : Option Mem) : Json := match m with | none => .null | some m => memJ m
/-- A member: one of the archive by its place, or another -/
def ref (s : Held) (j : Json) : Option Mem := match j with
  | .null => none
  | j => let l := jList j; let ms := match s.tf with | some t => t.members | none => []
    match jOI (l.getD 0 .null) with
    | some k => match ms[k.toNat % ms.length]? with | some m => some m | none => some (jMem (l.getD 1 .null))
    | none => some (jMem (l.getD 1 .null))
def fuel : Nat := 60
def top (W : CompW DS Nat) (C : Cls) (j : Json) : Ta.M (Held × DS) Json := do
  let l := jList j; let g (k : Nat) := l.getD k .null
  let s ← self_
  let keep := fun (m : Ta.M DS (TF Nat)) => do let t ← low m; set_ fun s => { s with tf := some t, its := [] }; return Json.null
  match (g 0).getStr?.toOption.getD "" with
  | "init" => keep (construct W C fuel (jOpt jT (g 1)) (jT (g 2)) (jOpt nat (g 3)) (jKw (g 4)))
  | "method" => keep (methodOf W C fuel (jT (g 5)) (jOpt jT (g 1)) (jT (g 2)) (jOpt nat (g 3)) (jKw (g 4)))
  | "open" => keep (openTar W C fuel (jOpt jT (g 1)) (jT (g 2)) (jOpt nat (g 3)) (inJ (g 5)) (jKw (g 4)))
  | "istar" => low (mp b1 (isTarfile W C fuel (match jOpt nat (g 1) with | some f => .inl f | none => .inr (jT (g 2)))))
  | "attr" => low (mp t1 (moduleAttr W (jT (g 1))))
  | "check" => onT (nul (check (jOpt jT (g 1))))
  | "dbg" => onT (nul (dbg W.toFileW (inJ (g 1)) (jT (g 2))))
  | "close" => onT (nul (close W.toFileW))
  | "enter" => onT (mp toJson (enter 7))
  | "exit" => onT (nul (exit W.toFileW (jB (g 1))))
  | "next" => onT (mp mj (next W.toWalkW fuel))
  | "load" => onT (nul (load W.toWalkW fuel))
  | "getmembers" => onT (mp (fun l => toJson (l.map memJ)) (getmembers W.toWalkW fuel))
  | "getnames" => onT (mp toJson (getnames W.toWalkW fuel))
  | "getone" => onT (mp mj (getOne W.toWalkW fuel (jT (g 1)) (ref s (g 2)) (jB (g 3))))
  | "getmember" => onT (mp memJ (getmember W.toWalkW fuel (jT (g 1))))
  | "target" => match ref s (g 1) with
    | some m => onT (mp memJ (linkTarget W.toWalkW fuel m))
    | none => return .null
  | "iter" => do set_ fun s => { s with its := s.its ++ [.start] }; return .null
  | "step" => do
    let k := nat (g 1) % s.its.length
    match s.its[k]? with
    | none => return .null
    | some it => do
      -- a generator that raises has ended
      set_ fun s => { s with its := s.its.set k .done }
      let r ← onT (iterStep W.toWalkW fuel it)
      set_ fun s => { s with its := s.its.set k r.2 }
      return match r.1 with | none => "stop" | some m => toJson [mj m]
  | _ => raise .modelFuel
def run (fn : String) (j : Json) : Except String Json := do
  let s : DS := { tape := jList (fld j "tape") }
  let W := compD (fld j "tab")
  match fn with
  | "tarf.seq" =>
    let r := seqC heldJ (top W (jCls (fld j "cls"))) (jList (fld j "args")) ({ tf := jOpt jTF (fld j "tf") }, s)
    return Json.mkObj [("ok", toJson [toJson r.1, toJson (r.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])])]
  | f => throw s!"unknown fn {f}"
end PyLean.TextLibs.Taf
