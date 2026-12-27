import PyLean.TextLibs.Zm.Tool
import PyLean.TextLibs.Tar.WalkSpec

/-!
What is put into an archive, and its listing: `gettarinfo`, `list`, `add`, `addfile` (Lib/tarfile.py:2236-2465).
-/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Zm (sortT)

/-- What `os.lstat` and the like give, as far as it is looked at -/
structure Stat where
  mode : Int
  ino : Int
  dev : Int
  nlink : Int
  uid : Int
  gid : Int
  size : Int
  mtime : Num
  rdev : Int
  deriving DecidableEq
/-- The first six fields of `time.localtime` -/
structure Clock where
  y : Int
  mo : Int
  d : Int
  h : Int
  mi : Int
  s : Int
  deriving DecidableEq
/-- What these methods need of the outside. `paths` has os.sep and os.path; `drive` is the second part of `os.path.splitdrive`; `hasPwd` is whether `pwd` could be imported, `hasGrp` the same for `grp`, `hasDev` whether os has `major` and `minor`; `pwuid` is `pwd.getpwuid(_)[0]`, `grgid` is `grp.getgrgid(_)[0]`. `filemode` is `stat.filemode`, `newline` is `print()`, `out` is what `_safe_print` uses. -/
structure AddW (U F E : Type) extends WalkW U F where
  paths : PathW U Nat
  out : OutW U E
  newline : M U Unit
  localtime : Num → M U Clock
  filemode : Int → M U T
  abspath : T → M U T
  drive : T → M U T
  listdir : T → M U (List T)
  openF : T → T → M U F
  nameOf : F → M U T
  fileno : F → M U Int
  lstat : T → M U Stat
  stat : T → M U Stat
  fstat : Int → M U Stat
  readlink : T → M U T
  hasPwd : Bool
  hasGrp : Bool
  hasDev : Bool
  pwuid : Int → M U T
  grgid : Int → M U T
  major : Int → M U Int
  minor : Int → M U Int

/-- `s.replace(a, "/")` for one character `a` -/
def slashed (a : Nat) (s : T) : T := s.map fun c => if c = a then 47 else c
/-- `d[k] = v`: the place of a key that is there stays -/
def put {K V : Type} [DecidableEq K] (l : List (K × V)) (k : K) (v : V) : List (K × V) := if l.any (·.1 = k) = true then l.map fun p => if p.1 = k then (k, v) else p else l ++ [(k, v)]
def get {K V : Type} [DecidableEq K] (l : List (K × V)) (k : K) : Option V := (l.find? (·.1 = k)).map (·.2)
/-- The bits that `stat.S_IFMT` leaves, shifted down: 8 a regular file, 4 a directory, 1 a fifo, 10 a symbolic link, 2 and 6 a character and a block device -/
def fileType (mode : Int) : Int := mode / 4096 % 16

section
variable {U F E : Type} (W : AddW U F E)
/-- :2283-2297: the type REGTYPE or LNKTYPE, and the linkname -/
def regular (st : Stat) (arc : T) : AM U F (B × T) := do
  let s ← self_
  match (if s.dereference = false ∧ 1 < st.nlink then get s.inodes (st.ino, st.dev) else none) with
  | some n => if arc ≠ n then return ([49], n) else keep
  | none => keep
where keep : AM U F (B × T) := do
  if st.ino ≠ 0 then set_ fun s => { s with inodes := put s.inodes (st.ino, st.dev) arc }
  return ([48], [])
/-- :2280-2311, `none` for a type that is not known -/
def kindOf (name : T) (st : Stat) (arc : T) : AM U F (Option (B × T)) :=
  let k := fileType st.mode
  if k = 8 then do return some (← regular st arc)
  else if k = 4 then return some ([53], [])
  else if k = 1 then return some ([54], [])
  else if k = 10 then do return some ([50], slashed W.paths.sep (← low (W.readlink name)))
  else if k = 2 then return some ([51], [])
  else if k = 6 then return some ([52], [])
  else return none
/-- :2327-2333 and :2334-2340: a name for a number, from the dictionary, which gets it if it is not there -/
def cached (ask : Int → M U T) (dict : TF F → List (Int × T)) (upd : TF F → List (Int × T) → TF F) (n : Int) : AM U F T := do
  match get (dict (← self_)) n with
  | some t => return t
  | none => do
    let t ← catch_ (W.isA "KeyError") (low (ask n)) fun _ => return []
    set_ fun s => upd s (put (dict s) n t)
    return t
/-- With the module `pwd` or `grp`, else the '' of a new member -/
def nameFor (has : Bool) (ask : Int → M U T) (dict : TF F → List (Int × T)) (upd : TF F → List (Int × T) → TF F) (n : Int) : AM U F T := if has = true then cached W ask dict upd n else return []
/-- :2336-2339, or the zeros of a new member -/
def devsOf (type : B) (rdev : Int) : M U (Int × Int) :=
  if (type = [51] ∨ type = [52]) ∧ W.hasDev = true then do
    let a ← W.major rdev
    return (a, ← W.minor rdev)
  else return (0, 0)
/-- :2313-2340: the member `id`, of a type and with a linkname -/
def filled (st : Stat) (arc : T) (id : Nat) (type : B) (link : T) : AM U F Mem := do
  let uname ← nameFor W W.hasPwd W.pwuid (·.unames) (fun s d => { s with unames := d }) st.uid
  let gname ← nameFor W W.hasGrp W.grgid (·.gnames) (fun s d => { s with gnames := d }) st.gid
  let dev ← low (devsOf W type st.rdev)
  return ⟨id, { (tiInit arc : TI Nat) with mode := some st.mode, uid := some st.uid, gid := some st.gid, size := if type = [48] then st.size else 0, mtime := st.mtime, type := type, linkname := link, uname := some uname, gname := some gname, devmajor := dev.1, devminor := dev.2, tarfile := some (some 0) }⟩
/-- The status of the file -/
def look (name : T) (fileobj : Option F) : AM U F Stat := match fileobj with
  | none => (do if (← self_).dereference = false then low (W.lstat name) else low (W.stat name))
  | some f => (do low (W.fstat (← low (W.fileno f))))
/-- `gettarinfo` from :2262 on, with the name -/
def named (name : T) (arcname : Option T) (fileobj : Option F) : AM U F (Option Mem) := do
  let arc ← low (W.drive (arcname.getD name))
  let arc := (slashed W.paths.sep arc).dropWhile (· = 47)
  let id := (← self_).made
  set_ fun s => { s with made := s.made + 1 }
  let st ← look W name fileobj
  match ← kindOf W name st arc with
  | none => return none
  | some (type, link) => do return some (← filled W st arc id type link)
/-- `gettarinfo(name, arcname, fileobj)` (:2236-2340) -/
def gettarinfo (name : T) (arcname : Option T) (fileobj : Option F) : AM U F (Option Mem) := do
  check (some (cs "awx"))
  match fileobj with
  | some f => do named W (← low (W.nameOf f)) arcname fileobj
  | none => named W name arcname fileobj

/-! ### `list` -/

def padL (n : Nat) (t : T) : T := List.replicate (n - t.length) 32 ++ t
/-- `%02d` -/
def two (n : Int) : T := let t := Zf.dec n; List.replicate (2 - t.length) 48 ++ t
/-- `"%d-%02d-%02d %02d:%02d:%02d" % ...` -/
def clockT (c : Clock) : T := Zf.dec c.y ++ [45] ++ two c.mo ++ [45] ++ two c.d ++ [32] ++ two c.h ++ [58] ++ two c.mi ++ [58] ++ two c.s
/-- `type2mode.get(type, 0)`; only the exact REGTYPE b"0" is a regular file here. -/
def modeType (t : B) : Int := if t = [48] then 0o100000 else if t = [50] then 0o120000 else if t = [54] then 0o010000 else if t = [51] then 0o020000 else if t = [53] then 0o040000 else if t = [52] then 0o060000 else 0
/-- `name or number`, as `%s` -/
def owner (name : Option T) (n : Option Int) : T := match name with
  | some (c :: r) => c :: r
  | _ => match n with | some n => Zf.dec n | none => cs "None"
/-- :2358-2374 -/
def frontOne (t : TI Nat) : M U Unit := do
  match t.mode with
  | none => safePrint W.out (cs "??????????")
  | some m => do safePrint W.out (← W.filemode (Zf.orI (modeType t.type) m))
  safePrint W.out (owner t.uname t.uid ++ [47] ++ owner t.gname t.gid)
  safePrint W.out (padL 10 (if ischr t = true ∨ isblk t = true then Zf.dec t.devmajor ++ [44] ++ Zf.dec t.devminor else Zf.dec t.size))
  if t.mtime = .none then safePrint W.out (cs "????-??-?? ??:??:??") else do safePrint W.out (clockT (← W.localtime t.mtime))
/-- One pass of the loop of `list` (:2357-2384) -/
def listOne (verbose : Bool) (t : TI Nat) : M U Unit := do
  if verbose = true then frontOne W t
  safePrint W.out (t.name ++ if isdir t = true then [47] else [])
  if verbose = true ∧ issym t = true then safePrint W.out (cs "-> " ++ t.linkname)
  if verbose = true ∧ islnk t = true then safePrint W.out (cs "link to " ++ t.linkname)
  W.newline
/-- `for x in src:` where `src` is a list, or the archive itself (`none`), whose members `inj` makes items. The pass of a list goes on with what the one before left. -/
def eachIn {α β : Type} (body : α → β → AM U F β) : List α → β → AM U F β
  | [], b => return b
  | x :: l, b => do eachIn body l (← body x b)
def eachOf {α β : Type} (W : WalkW U F) (n : Nat) (inj : Mem → α) (src : Option (List α)) (body : α → β → AM U F β) (b : β) : AM U F β := match src with
  | some l => eachIn body l b
  | none => loopM (fun (v : It × β) => do
      let (r, it) ← iterStep W n v.1
      match r with
      | none => return .inr v.2
      | some none => raise .modelFuel
      | some (some m) => do return .inl (it, ← body (inj m) v.2)) n (.start, b)
/-- `list(verbose, members=members)` (:2342-2384) -/
def listAll (n : Nat) (verbose : Bool) (members : Option (List Mem)) : AM U F Unit := do
  check none
  eachOf W.toWalkW n id members (fun m _ => low (listOne W verbose m.ti)) ()

/-! ### `addfile`, `add` -/

/-- `copy.copy(t)` -/
def copyOf (t : TI Nat) : AM U F Mem := do
  let s ← self_
  set_ fun s => { s with made := s.made + 1 }
  return ⟨s.made, t⟩
/-- `src` and `dst` of `copyfileobj` -/
def pair (W : FileW U F) (src dst : F) : CopyW U := { read := W.read src, write := W.write dst, copyAll := fun _ => pure () }
/-- The data of a member and the zeros behind it (:2456-2463) -/
def dataOf (W : FileW U F) (size : Int) (f : F) : AM U F Unit := do
  let s ← self_
  low (copyfileobj (pair W f s.fileobj) (fun m => .named "OSError" m) (some size) s.copybufsize)
  let rest := size.fmod 512
  let blocks := size.fdiv 512
  let blocks ← if rest > 0 then (do low (W.write s.fileobj (zeros (512 - rest))); return blocks + 1) else pure blocks
  set_ fun s => { s with offset := s.offset + blocks * 512 }
/-- `addfile(tarinfo, fileobj)` (:2437-2465) -/
def addfile (W : FileW U F) (t : TI Nat) (fileobj : Option F) : AM U F Unit := do
  check (some (cs "awx"))
  if fileobj.isNone = true ∧ isreg t = true ∧ t.size ≠ 0 then raise (.valueError "fileobj not provided for non zero-size regular file") else do
  let t ← copyOf t
  let s ← self_
  let buf ← lift (tobuf W.txt t.ti s.fmt s.encoding s.errors)
  low (W.write s.fileobj buf)
  set_ fun s => { s with offset := s.offset + buf.length }
  eachIn (fun f _ => dataOf W t.ti.size f) fileobj.toList ()
  set_ fun s => { s with members := s.members ++ [t] }
/-- The member goes in, with its data or with what is in the directory (:2423-2435) -/
def putIn (recursive : Bool) (again : T → T → AM U F Unit) (name arc : T) (t : TI Nat) : AM U F Unit :=
  if isreg t = true then do
    let f ← low (W.openF name (cs "rb"))
    finallyX (addfile W.toFileW t (some f)) (low (W.close f))
  else if isdir t = true then do
    addfile W.toFileW t none
    if recursive = true then do
      let l ← low (W.listdir name)
      eachIn (fun x _ => do let p ← low (W.paths.join name [x]); again p (← low (W.paths.join arc [x]))) (sortT l) ()
  else addfile W.toFileW t none
/-- `add` after the check for the archive itself (:2406-2435) -/
def addNew (filter : Option (Mem → AM U F (Option Mem))) (recursive : Bool) (again : T → T → AM U F Unit) (name arc : T) : AM U F Unit := do
  dbg W.toFileW 1 name
  match ← gettarinfo W name (some arc) none with
  | none => dbg W.toFileW 1 (cs "tarfile: Unsupported type " ++ UnicodeObj.unicodeRepr name)
  | some t => match filter with
    | none => putIn W recursive again name arc t.ti
    | some f => do match ← f t with
      | none => dbg W.toFileW 2 (cs "tarfile: Excluded " ++ UnicodeObj.unicodeRepr name)
      | some t => putIn W recursive again name arc t.ti
/-- One call of `add(name, arcname, recursive, filter=filter)` (:2386-2435); `again` are the calls inside it. The filter may do anything to the archive too. -/
def addOnce (filter : Option (Mem → AM U F (Option Mem))) (recursive : Bool) (again : T → T → AM U F Unit) (name : T) (arcname : Option T) : AM U F Unit := do
  check (some (cs "awx"))
  match (← self_).name with
  | none => addNew W filter recursive again name (arcname.getD name)
  | some n => do
    if (← low (W.abspath name)) = n then dbg W.toFileW 2 (cs "tarfile: Skipped " ++ UnicodeObj.unicodeRepr name) else addNew W filter recursive again name (arcname.getD name)
/-- `add`, at most so many directories deep -/
def add (filter : Option (Mem → AM U F (Option Mem))) (recursive : Bool) : Nat → T → Option T → AM U F Unit
  | 0 => fun _ _ => raise .modelFuel
  | k + 1 => addOnce W filter recursive fun p a => add filter recursive k p (some a)
end
end PyLean.TextLibs.Taf
