import PyLean.TextLibs.Zm.ToolSpec
import PyLean.TextLibs.Zf.StreamWrong

/-! A small world for the wrong functions: one file in memory that every number and name gives, and a log of the calls. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within)

deriving instance DecidableEq for Shared
deriving instance DecidableEq for Reader
deriving instance DecidableEq for Handle
/-- What is on the disk, and the calls that raise -/
structure Disk where
  fail : List String := []
  dirs : List T := []
  files : List T := []
  names : List T := []
  mode : Nat := 0o100644
  os : Os := posix
  noSeek : Bool := false
def put (d : B) : M Mem Int := fun s => (.ok d.length, ⟨s.data.take s.pos ++ List.replicate (s.pos - s.data.length) 0 ++ d ++ s.data.drop (s.pos + d.length), s.pos + d.length⟩)
/-- A call with what it is given in the log -/
def lt {α : Type} (n : String) (x : T) (m : M Mem α) (fail : List String) : M Fl α := fun s => if fail.contains n = true then (.error (.named "OSError" n), s.1, s.2 ++ [(n, x)]) else let r := m s.1; (r.1, r.2, s.2 ++ [(n, x)])
def lastSlash (t : T) : T := ((t.reverse.dropWhile (· ≠ 47)).drop 1).reverse
def paths (k : Disk) : Paths Fl where
  getcwd := lf "getcwd" (yes (cs "cwd")) k.fail
  splitroot t := if t.head? = some 47 then ([], [47], t.drop 1) else ([], [], t)
  join a b := if a = [] then b else a ++ [47] ++ b
  normpath t := t
  dirname := lastSlash
  exists_ t := lt "exists" t (yes (k.dirs.contains t)) k.fail
  isdir t := lt "isdir" t (yes (k.dirs.contains t)) k.fail
  makedirs t := lt "makedirs" t (yes ()) k.fail
  mkdir t := lt "mkdir" t (yes ()) k.fail
  isExists _ := true
def zw (k : Disk := {}) : ZW Fl Nat T Nat where
  write n d := lt "write" (n :: d) (put d) k.fail
  read n c := lt "read" [n] ((mem false).read c) k.fail
  seek n p w := lt "seek" [n] ((mem false).seek p w) k.fail
  tell n := lt "tell" [n] (mem false).tell k.fail
  flush n := lt "flush" [n] (yes ()) k.fail
  truncate n := lt "truncate" [n] (fun s => (.ok (), ⟨s.data.take s.pos, s.pos⟩)) k.fail
  close n := lt "close" [n] (yes ()) k.fail
  canSeek n := lt "seekable" [n] (yes true) k.fail
  look n := lt "look" [n] (yes 9) k.fail
  nameOf n := lt "name" [n] (yes (some (cs "nm"))) k.fail
  reprF f := lt "repr" [f.id] (yes (cs "<file>")) k.fail
  openF t m := lt "open" (t ++ m) (yes 6) k.fail
  fspath p := lt "fspath" p (yes p) k.fail
  openP p := lt "openP" p (yes 7) k.fail
  paths := paths k
  bufsize := 64
  enter := lf "enter" (yes ()) k.fail
  exit := lf "exit" (yes ()) k.fail
  isOS e := e.className == "OSError"
  isAttr e := e.className == "AttributeError"
  isBad e := e.className == "BadZipFile"
  isType e := e.className == "TypeError"
  os_os _ := rfl
  bad_os _ := (by decide : ("BadZipFile" == "OSError") = false)
  bad_bad _ := (by decide : ("BadZipFile" == "BadZipFile") = true)
  mods := { bz2 := false }
  make _ := lf "make" (yes 1) k.fail
  compress _ d := lt "compress" d (yes d) k.fail
  cflush _ := lf "cflush" (yes [9]) k.fail
  crc d x := x + d.length
  tail _ := lf "tail" (yes []) k.fail
  decompress _ d _ := lt "decompress" d (yes d) k.fail
  deof _ := lf "deof" (yes true) k.fail
  dflush _ := lf "dflush" (yes []) k.fail
  needs _ := lf "needs" (yes true) k.fail
  warn t := lt "warn" t (yes ()) k.fail
  print t l := lt "print" (t ++ l.map Int.toNat) (yes ()) k.fail
  decode e d := lt "decode" (e ++ d) (yes d) k.fail
  os := k.os
  filemode _ := cs "?mode"
  date := { epoch := lf "epoch" (yes none) k.fail, int := fun _ => lf "int" (yes 0) k.fail, gmtime := fun _ => lf "gmtime" (yes [1980, 1, 1, 0, 0, 0]) k.fail, now := lf "now" (yes 3) k.fail, localtime := fun _ => lf "localtime" (yes [2020, 1, 2, 3, 4, 6]) k.fail }
  from_ := { isPathLike := fun _ => false, fspath := fun p => lt "fspath" p (yes p) k.fail, stat := fun p => lt "stat" p (yes (k.mode, 7, 2)) k.fail, localtime := fun _ => lf "localtime" (yes [2020, 1, 2, 3, 4, 6]) k.fail, text := fun p => p, dropDrive := fun t => lf "splitdrive" (yes t) k.fail, normpath := fun t => lf "normpath" (yes t) k.fail }
/-- An archive with a member `a`, whose contents are 1, 2; its crc here is its length -/
def loc : B := [80, 75, 3, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 97, 1, 2]
def cen : B := [80, 75, 1, 2, 20, 3, 20, 0, 0, 0, 0, 0, 0, 0, 33, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 97]
def one : B := loc ++ cen ++ [80, 75, 5, 6, 0, 0, 0, 0, 1, 0, 1, 0, 47, 0, 0, 0, 33, 0, 0, 0, 0, 0]
/-- The archive opened in a mode, with an empty log -/
def opened (mode : T) (d : B) : Zip × Fl := let s := (zInit (zw) { file := .obj 5, mode } ({}, fl d)).2; (s.1, s.2.1, [])
def ro : Zip × Fl := opened (cs "r") one
def wo : Zip × Fl := opened (cs "w") []
def ao : Zip × Fl := opened (cs "a") one
example : (zRead (zw) 9 (.name [97]) .none_ ro).1 = .ok [1, 2] := by decide +kernel
example : ((do writestr (zw) (.inl [97]) (.inr [1, 2]) none none; zClose (zw) : Z Fl Unit) wo).1 = .ok () := by decide +kernel
def tv (k : Disk := {}) : TW Fl T T Nat where
  split t := (lastSlash t, t.drop (if t.contains 47 = true then (lastSlash t).length + 1 else 0))
  splitext t := if t.drop (t.length - 3) = cs ".py" then (t.take (t.length - 3), cs ".py") else (t, [])
  basename t := t.drop (if t.contains 47 = true then (lastSlash t).length + 1 else 0)
  isfile t := lt "isfile" t (yes (k.files.contains t)) k.fail
  listdir t := lt "listdir" t (yes k.names) k.fail
  getData t := lt "get" t (yes [1, 2]) k.fail
  toCode d n := lt "toCode" (d ++ n) (yes (cs "code")) k.fail
  stats t := lt "stats" t (yes (3, 4)) k.fail
  pyc c m n := lt "pyc" (c ++ [m, n.toNat]) (yes (c ++ [m, n.toNat])) k.fail
  isException _ := true
  errText e t := lt "errText" t (yes (cs "msg")) k.fail
  say l := lt "say" l.flatten (yes ()) k.fail
  sayErr l := lt "sayErr" l.flatten (yes ()) k.fail
  ofT t := t
  parse d l := lt "parse" (d ++ (l.map fun x => x.names.flatten ++ x.help).flatten) (yes { test := some (cs "z") }) k.fail
end PyLean.TextLibs.Zm
