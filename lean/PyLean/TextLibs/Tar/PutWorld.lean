import PyLean.TextLibs.Tar.ReadWrong
import PyLean.TextLibs.Tar.PullSpec

/-! A small world for the wrong functions of writing and extraction. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Taf.Rw

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta PyLean.TextLibs.Taf
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Ret Err)

/-- `spec` holds for only one function: `g` differs in the world `W` for the arguments `a` in the state `s`. -/
macro "ka" h:term "," W:term "," a:term "," s:term : term => `(fun x => Only.wrong ($h Wd Nat Nat Nat $W) $a $s (by decide +kernel) (x Wd Nat Nat Nat $W))
macro "kw" h:term "," W:term "," a:term "," s:term : term => `(fun x => Only.wrong ($h Wd Nat Nat $W) $a $s (by decide +kernel) (x Wd Nat Nat $W))
macro "kn" h:term "," W:term "," a:term "," s:term : term => `(fun x => Only.wrong ($h Wd Nat Nat $W 4) $a $s (by decide +kernel) (x Wd Nat Nat $W 4))

/-- By the last character of the name: d a directory, l a symbolic link, p a fifo, c a character and b a block device, s a socket; else a regular file with two links -/
def stOf (p : T) : Stat :=
  let m := match p.getLast? with | some 100 => 0o040755 | some 108 => 0o120777 | some 112 => 0o010600 | some 99 => 0o020600 | some 98 => 0o060600 | some 115 => 0o140600 | _ => 0o100644
  ⟨m, 7, 1, 2, 10, 20, 3, .int 9, 5⟩
def joinT (p : T) (l : List T) : T := l.foldl (fun p x => if p = [] then x else p ++ [47] ++ x) p
def pathW (bad : List (String × PyExc)) : PathW Wd Nat where
  sep := 47
  realpath p := note bad "realpath" [p] p
  isabs p := note bad "isabs" [p] (p.head? = some 47)
  normpath p := note bad "normpath" [p] p
  join p l := note bad "join" (p :: l) (joinT p l)
  dirname p := note bad "dirname" [p] ((p.reverse.dropWhile (· ≠ 47)).reverse.dropLast)
  commonpath a b := note bad "commonpath" [a, b] (if b.isPrefixOf a = true then b else [47])
  copy _ t := note bad "copy" [t.name] t
def aw (bad : List (String × PyExc) := []) : AddW Wd Nat Nat := { (tw bad).toWalkW with
  paths := pathW bad
  out := { encoding := fun u => (.ok none, u), encode := fun s _ _ u => (.ok s, u), decode := fun b _ u => (.ok b, u), print := fun s e => note bad "print" [s, cs e] () }
  newline := note bad "newline" [] ()
  localtime := fun _ => note bad "localtime" [] ⟨2000, 1, 2, 3, 4, 5⟩
  filemode := fun n => note bad "filemode" [nn n] (cs "rwx")
  abspath := fun p => note bad "abspath" [p] (cs "/w/" ++ p)
  drive := fun p => note bad "drive" [p] p
  listdir := fun p => note bad "listdir" [p] [cs "y", cs "x"]
  openF := fun p m => note bad "open" [p, m] 5
  nameOf := fun f => note bad "name" [[f]] (cs "fn")
  fileno := fun f => note bad "fileno" [[f]] 9
  lstat := fun p => note bad "lstat" [p] (stOf p)
  stat := fun p => note bad "stat" [p] (stOf p)
  fstat := fun n => note bad "fstat" [nn n] (stOf [])
  readlink := fun p => note bad "readlink" [p] (cs "to")
  hasPwd := true
  hasGrp := true
  hasDev := true
  pwuid := fun n => note bad "pwuid" [nn n] (cs "u")
  grgid := fun n => note bad "grgid" [nn n] (cs "g")
  major := fun n => note bad "major" [nn n] 1
  minor := fun n => note bad "minor" [nn n] 2 }
/-- The filter 0 refuses, 1 gives the member, 2 gives it with another name, 3 raises; every OSError has the strerror 'bad' and the filename 'fn' -/
def xw (bad : List (String × PyExc) := []) : ExW Wd Nat Nat Nat := { aw bad with
  call := fun g m p => (do
    low (note bad "filter" [[g], m.ti.name, p] ())
    if g = 0 then return none else if g = 1 then return some m else if g = 2 then return some ⟨50, { m.ti with name := cs "new" }⟩ else raise (.named "FilterError" "no"))
  osInfo := fun _ => (cs "bad", some (cs "fn"))
  reprE := fun _ => cs "repr"
  isStream := fun f => f = 9
  buffered := fun x => note bad "buffered" [[x.fileobj], nn x.offset, nn x.size, x.name, [x.map.length]] ()
  exists_ := fun p => note bad "exists" [p] (p ≠ cs "gone")
  lexists := fun p => note bad "lexists" [p] (p ≠ cs "new")
  isdirP := fun p => note bad "isdir" [p] (p.getLast? = some 100)
  realpath := fun p => note bad "realpath1" [p] p
  makedirs := fun p => note bad "makedirs" [p] ()
  mkdir := fun p m => note bad "mkdir" [p, nn (m.getD (-1))] ()
  unlink := fun p => note bad "unlink" [p] ()
  symlink := fun a b => note bad "symlink" [a, b] ()
  link := fun a b => note bad "link" [a, b] ()
  mkfifo := fun p => note bad "mkfifo" [p] ()
  mknod := fun p m d => note bad "mknod" [p, nn m, nn d] ()
  makedev := fun a b => note bad "makedev" [nn a, nn b] 77
  truncate := fun f => note bad "truncate" [[f]] ()
  geteuid := note bad "geteuid" [] 0
  grnam := fun n => note bad "grnam" [n] 101
  pwnam := fun n => note bad "pwnam" [n] 102
  lchown := fun p u g => note bad "lchown" [p, nn u, nn g] ()
  chown := fun p u g => note bad "chown" [p, nn u, nn g] ()
  chmod := fun p m => note bad "chmod" [p, nn m] ()
  utime := fun p m => note bad "utime" [p, match m with | .int n => nn n | _ => []] ()
  nt := false
  hasMkfifo := true
  hasMknod := true
  hasMakedev := true
  hasGeteuid := true
  hasLchown := true
  hasUtime := true }
/-- `mk` with ids, mode and time -/
def me (id : Nat) (n : String) (type : Nat := 48) (link : String := "") (size : Int := 0) : Mem := let m := mk id n type link; ⟨id, { m.ti with mode := some 0o644, uid := some 1, gid := some 2, uname := some (cs "un"), gname := some (cs "gn"), size := size, mtime := .int 9 }⟩
/-- An archive to read, loaded: a file, a directory with a file, a symbolic link to the first and a hard link to it -/
def tree : TF Nat := { ar "r" with members := [me 0 "a", me 1 "d" 53, me 2 "d/x", me 3 "l" 50 "a", me 4 "h" 49 "a"], loaded := true, first := some none, made := 5 }
end PyLean.TextLibs.Taf.Rw
