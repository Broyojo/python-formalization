import PyLean.TextLibs.Zf.Wr
import PyLean.TextLibs.Zf.RecSpec
import PyLean.Binary64.Model

/-!
Lib/zipfile/__init__.py:1417-2436, CPython 3.15.2: what the methods of `ZipFile` share. An object is a record of its attributes. The `ZipInfo` objects that exist are a list, and an object is named by its place in it, so two names of one object see each other's changes. File objects are numbers; each call of one is a step outside.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within)

/-- What `self.fp` is: a file of the outside, or a `_Tellable` around one -/
inductive FpO | raw (n : Nat) | tl (t : Tl)
  deriving DecidableEq
/-- The attributes of a ZipFile. `filelist` and `NameToInfo` name objects of `objs`; `skipBad` is `_ignore_invalid_names`; `optimize` is `_optimize` of a PyZipFile; `winTable` is `_windows_illegal_name_trans_table`, which the class has, not the object. `_lock` is not here: it is an object that only this one has. `start_dir` is set by every `__init__` that returns. -/
structure Zip where
  objs : List Info := []
  fp : Option FpO := none
  passed : Bool := false
  filename : Option T := none
  refCnt : Int := 0
  seekable : Bool := false
  writing : Bool := false
  allow64 : Bool := false
  didModify : Bool := false
  debug : Int := 0
  names : List (T × Nat) := []
  files : List Nat := []
  compression : Int := 0
  level : Option Int := none
  mode : T := []
  pwd : Option B := none
  comment : B := []
  strict : Bool := false
  menc : Option T := none
  startDir : Int := 0
  skipBad : Bool := false
  optimize : Option Int := none
  winTable : List (Nat × Nat) := []
  deriving DecidableEq
/-- `os.path` and the calls on names of files that extracting and `writepy` make; the pure ones can be any functions. `isExists` is `except FileExistsError`. -/
structure Paths (U : Type) where
  getcwd : M U T
  splitroot : T → T × T × T
  join : T → T → T
  normpath : T → T
  dirname : T → T
  exists_ : T → M U Bool
  isdir : T → M U Bool
  makedirs : T → M U Unit
  mkdir : T → M U Unit
  isExists : PyExc → Bool
/-- The outside. `write` to `needsSeek` are methods of the file with the number; `look` is the attribute `seekable` of it, `nameOf` is `getattr(file, 'name', None)`. `decode` is `bytes.decode(encoding)`. `warn` is `warnings.warn` with the text, `print` gets a text and numbers. The compressors are as in Zf. -/
structure ZW (U O P Mt : Type) where
  write : Nat → B → M U Int
  read : Nat → Int → M U B
  seek : Nat → Int → Option Int → M U Unit
  tell : Nat → M U Int
  flush : Nat → M U Unit
  truncate : Nat → M U Unit
  close : Nat → M U Unit
  canSeek : Nat → M U Bool
  look : Nat → M U Nat
  nameOf : Nat → M U (Option T)
  /-- `repr(self.fp)` -/
  reprF : FpO → M U T
  /-- `io.open(file, mode)`, `os.fspath(p)` -/
  openF : T → T → M U Nat
  fspath : P → M U T
  /-- `open(p, 'rb')` for a name of a file as it was given -/
  openP : P → M U Nat
  paths : Paths U
  /-- `shutil.COPY_BUFSIZE` -/
  bufsize : Nat
  enter : M U Unit
  exit : M U Unit
  isOS : PyExc → Bool
  isAttr : PyExc → Bool
  isBad : PyExc → Bool
  isType : PyExc → Bool
  os_os : ∀ m, isOS (.named "OSError" m) = true
  bad_os : ∀ m, isOS (.named "BadZipFile" m) = false
  bad_bad : ∀ m, isBad (.named "BadZipFile" m) = true
  mods : Mods
  make : Make → M U O
  compress : O → B → M U B
  cflush : O → M U B
  crc : B → Int → Int
  tail : O → M U B
  decompress : O → B → Option Int → M U B
  deof : O → M U Bool
  dflush : O → M U B
  needs : O → M U Bool
  warn : T → M U Unit
  print : T → List Int → M U Unit
  decode : T → B → M U T
  os : Os
  filemode : Int → T
  date : DateW U Mt
  from_ : FromW U P Mt

abbrev Z (U α : Type) := M (Zip × U) α
section
variable {U O P Mt α : Type}
def noTl (a : String) : PyExc := .named "AttributeError" s!"'_Tellable' object has no attribute '{a}'"
/-- `self.fp.<name>(...)`: `raw` for a file of the outside, `tl` for a `_Tellable` -/
def onSelf (name : String) (raw : Nat → M U α) (tl : M (Tl × U) α) : Z U α := do
  match (← self_).fp with
  | none => raise (noAttr name)
  | some (.raw n) => low (raw n)
  | some (.tl t) => fun s => let r := tl (t, s.2); (r.1, { s.1 with fp := some (.tl r.2.1) }, r.2.2)
variable (W : ZW U O P Mt)
def fpWrite (d : B) : Z U Unit := onSelf "write" (fun n => do let _ ← W.write n d) (do let _ ← tlWrite W.write d)
def fpTell : Z U Int := onSelf "tell" W.tell tlTell
def fpSeek (p : Int) (w : Option Int) : Z U Unit := onSelf "seek" (fun n => W.seek n p w) (raise (noTl "seek"))
def fpFlush : Z U Unit := onSelf "flush" W.flush (tlFlush W.flush)
def fpTruncate : Z U Unit := onSelf "truncate" W.truncate (raise (noTl "truncate"))
/-- A file for reading, as `_EndRecData` uses it -/
def asFp (n : Nat) : Fp U where
  read := W.read n
  seek := W.seek n
  tell := W.tell n
  isOS := W.isOS
  os_os := W.os_os
  bad_os := W.bad_os
/-- `with self._lock:` -/
def withLock (m : Z U α) : Z U α := do
  low W.enter
  finallyX m (low W.exit)
/-- `_fpclose(fp)` (:2232-2236); `assert` is on -/
def fpclose (fp : FpO) : Z U Unit := do
  if (← self_).refCnt ≤ 0 then raise (.assertionError "")
  set_ fun z => { z with refCnt := z.refCnt - 1 }
  let z ← self_
  if z.refCnt = 0 ∧ z.passed = false then match fp with
    | .raw n => low (W.close n)
    | .tl t => low (W.close t.fp)

/-! ### Entries -/

/-- The slots of the object `r` -/
def Zip.obj (z : Zip) (r : Nat) : Info := z.objs.getD r {}
/-- An assignment to slots of the object `r` -/
def setObj (r : Nat) (f : Info → Info) : Z U Unit := set_ fun z => { z with objs := z.objs.modify r f }
/-- A method of the object `r` -/
def onObj (r : Nat) (m : M (Info × U) α) : Z U α := fun s => let x := m (s.1.obj r, s.2); (x.1, { s.1 with objs := s.1.objs.set r x.2.1 }, x.2.2)
/-- A new object, and its name -/
def newObj (i : Info) : Z U Nat := do
  let z ← self_
  set_ fun z => { z with objs := z.objs ++ [i] }
  return z.objs.length

/-! ### Readers and writers that belong to the archive -/

/-- The file and the callbacks of a `_SharedFile` that `open` makes; `n` is the file, which stays that of the reader when the archive is closed -/
def shOf (n : Nat) : ShW (Zip × U) where
  read k := low (W.read n k)
  seek p w := low (W.seek n p w)
  tell := low (W.tell n)
  isOS := W.isOS
  os_os := W.os_os
  bad_os := W.bad_os
  enter := low W.enter
  exit := low W.exit
  writing := do return (← self_).writing
  onClose := fpclose W (.raw n)
/-- The world of a `ZipExtFile` whose `_fileobj` is such a `_SharedFile` -/
def extOf (n : Nat) : ExtW (Shared × (Zip × U)) O where
  read := shRead (shOf W n)
  seek p w := do let _ ← shSeek (shOf W n) p (w.getD 0)
  tell := shTell
  seekable := low (low (W.canSeek n))
  close := shClose (shOf W n)
  isAttr := W.isAttr
  isType := W.isType
  crc := W.crc
  mods := W.mods
  make m := low (low (W.make m))
  tail o := low (low (W.tail o))
  decompress o d k := low (low (W.decompress o d k))
  deof o := low (low (W.deof o))
  dflush o := low (low (W.dflush o))
  needs o := low (low (W.needs o))
/-- A `ZipExtFile`, and the `_SharedFile` under it; the number is the file -/
structure Reader (O : Type) where
  n : Nat
  ext : Ext O
  sh : Shared
/-- A method of a reader. If it raises, nobody has the reader any more: only bodies that end with its `close` are run so. -/
def onReader (f : Reader O) (m : X (Shared × (Zip × U)) O α) : Z U (α × Reader O) := fun s => match m (f.ext, f.sh, s) with
  | (.ok a, e, sh, s) => (.ok (a, { f with ext := e, sh := sh }), s)
  | (.error e, _, _, s) => (.error e, s)

/-- What a `_ZipWriteFile` calls: the file is always the `fp` that the archive has now -/
def wrOf : WrW (Zip × U) O where
  write _ d := fpWrite W d
  seek _ p := fpSeek W p none
  tell _ := fpTell W
  mods := W.mods
  make m := low (W.make m)
  compress o d := low (W.compress o d)
  flush o := low (W.cflush o)
  crc := W.crc
def FpO.id : FpO → Nat | .raw n => n | .tl t => t.fp
def Zip.arch (z : Zip) : Arch := ⟨z.fp.map FpO.id, z.startDir, z.files, z.names, z.writing⟩
/-- What the writer sees of the archive and of its entry when a call begins, and what they are after it: its `_zinfo` and `_zipfile` are these same objects. -/
def load (w : Wr O) (z : Zip) : Wr O := { w with info := z.obj w.ref, fp := z.fp.map FpO.id, startDir := z.startDir, files := z.files, names := z.names, writing := z.writing }
def store (w : Wr O) (z : Zip) : Zip := { z with objs := z.objs.set w.ref w.info, startDir := w.startDir, files := w.files, names := w.names, writing := w.writing }
/-- A method of a writer on the archive -/
def onArch (m : Y (Zip × U) O α) : M (Wr O × (Zip × U)) α := fun s => let r := m (load s.1 s.2.1, s.2); (r.1, r.2.1, store r.2.1 r.2.2.1, r.2.2.2)
end
end PyLean.TextLibs.Zm
