import PyLean.TextLibs.Sh.Copy

/-! What the functions of Lib/shutil.py:98-543 do: every step in its order, after a value (`k`) and after an exception (`h`). Each statement holds for only one function. -/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O α : Type} (W : World U O)

/-- The descriptor of the source, then that of the target; an Exception of one is the argument of _GiveupOnFastCopy. -/
def FilenosIs (src dst : O) (s : U) (k : O × O → U → Prop) (h : O → U → Prop) : Prop :=
  let h := Exc W "Exception" (fun e s => h (gave W [e]) s) h
  Go h (W.call "_.fileno()" [src]) s fun a s => Go h (W.call "_.fileno()" [dst]) s fun b s => k (a, b) s
theorem filenos_is {src dst : O} {s : U} {k : O × O → U → Prop} {h : O → U → Prop} : Tries (filenos W src dst s) k h ↔ FilenosIs W src dst s k h := by unfold filenos FilenosIs; push []
/-- The error gets the names of both files. -/
def NamesIs (src dst e : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.attr "name" src) s fun n s => Go h (W.setattr "filename" e n) s fun _ s => Go h (W.attr "name" dst) s fun n s => Go h (W.setattr "filename2" e n) s fun _ s => k () s
theorem names_is {src dst e : O} {s : U} {k : Unit → U → Prop} {h : O → U → Prop} : Tries (names W src dst e s) k h ↔ NamesIs W src dst e s k h := by unfold names NamesIs; push []
/-- One call of `_fcopyfile`. An OSError with EINVAL or ENOTSUP becomes _GiveupOnFastCopy, any other goes on; both with the names of the files. -/
def FcopyfileIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (src, dst, flags) := a
  FilenosIs W src dst s (fun p s => Go (Exc W "OSError" (fun e s => NamesIs W src dst e s (fun _ s => Go h (W.attr "errno" e) s fun n s => if isIn W n [22, 95] = true then h (gave W [e]) s else h e s) h) h)
    (W.call "posix._fcopyfile(_, _, _)" [p.1, p.2, flags]) s fun _ s => k () s) h
theorem fcopyfile_only : Only (fun a s R => FcopyfileIs W a s (Ret R) (Err R)) fun a => fcopyfile W a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold FcopyfileIs fcopyfile; push [filenos_is, names_is]
/-- The size of the file, at least 2 ^ 23; 2 ^ 27 if fstat raises OSError; on a machine of 32 bits at most 2 ^ 30 -/
def BlocksizeIs (fd : O) (s : U) (k : Int → U → Prop) (h : O → U → Prop) : Prop :=
  let small (b : Int) (s : U) : Prop := Go h (W.num "sys.maxsize" []) s fun m s => if m < 2 ^ 32 then k (min b (2 ^ 30)) s else k b s
  let h := Exc W "OSError" (fun _ s => small (2 ^ 27) s) h
  Go h (W.call "os.fstat(_)" [fd]) s fun st s => Go h (W.num "_.st_size" [st]) s fun z s => small (max z (2 ^ 23)) s
theorem blocksize_only : Only (fun a s R => BlocksizeIs W a s (Ret R) (Err R)) (blocksize W) := by
  intro a s R; rw [run_iff]; unfold BlocksizeIs blocksize; push []
/-- ENOSPC goes on. Else, if nothing has been copied and the target is still at its beginning, _GiveupOnFastCopy; else the error goes on. -/
def FailedIs (b e : O) (offset : Int) (s : U) (h : O → U → Prop) : Prop :=
  Go h (W.attr "errno" e) s fun n s => if isIn W n [28] = true then h e s else if offset = 0 then Go h (W.num "os.lseek(_, _, _)" [b, W.int 0, W.int 1]) s fun p s => if p = 0 then h (gave W [e]) s else h e s else h e s
theorem failed_is {b e : O} {offset : Int} {s : U} {k : Int → U → Prop} {h : O → U → Prop} : Tries (failed W b e offset s) k h ↔ FailedIs W b e offset s h := by unfold failed FailedIs; push []
/-- Copies of blocks until one of 0 bytes, each at the offset of all bytes so far. If the very first gives 0: _GiveupOnFastCopy without arguments. -/
def RangePass (src dst a b : O) (size : Int) (h : O → U → Prop) (offset : Int) (s : U) (k : Int ⊕ Unit → U → Prop) : Prop :=
  Go (Exc W "OSError" (fun e s => NamesIs W src dst e s (fun _ s => FailedIs W b e offset s h) h) h) (W.num "os.copy_file_range(_, _, _, offset_dst=_)" [a, b, W.int size, W.int offset]) s fun n s =>
    if n = 0 then if offset = 0 then h (gave W []) s else k (.inr ()) s else k (.inl (offset + n)) s
def CopyRangeIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  FilenosIs W a.1 a.2 s (fun p s => Go h (W.num "_determine_linux_fastcopy_blocksize(_)" [p.1]) s fun size s => While W h (RangePass W a.1 a.2 p.1 p.2 size h) n 0 s k) h
theorem copyRange_only (n : Nat) : Only (fun a s R => CopyRangeIs W n a s (Ret R) (Err R)) fun a => copyRange W n a.1 a.2 := by
  intro a s R; rw [run_iff]; unfold CopyRangeIs copyRange; push [filenos_is]
  unfold FilenosIs; push []; nx; nx; nx
  loop RangePass [names_is, failed_is]
/-- Blocks are sent until one of 0 bytes, each from the offset of all bytes so far. ENOTSOCK gives up, and `sendfile` is not tried again by the module. -/
def SendPass (src dst a b : O) (size : Int) (h : O → U → Prop) (offset : Int) (s : U) (k : Int ⊕ Unit → U → Prop) : Prop :=
  Go (Exc W "OSError" (fun e s => NamesIs W src dst e s (fun _ s => Go h (W.attr "errno" e) s fun n s => if isIn W n [88] = true then Go h (W.call "_USE_CP_SENDFILE = False" []) s fun _ s => h (gave W [e]) s
    else FailedIs W b e offset s h) h) h) (W.num "os.sendfile(_, _, _, _)" [b, a, W.int offset, W.int size]) s fun n s => if n = 0 then k (.inr ()) s else k (.inl (offset + n)) s
def SendfileIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  FilenosIs W a.1 a.2 s (fun p s => Go h (W.num "_determine_linux_fastcopy_blocksize(_)" [p.1]) s fun size s => While W h (SendPass W a.1 a.2 p.1 p.2 size h) n 0 s k) h
theorem sendfile_only (n : Nat) : Only (fun a s R => SendfileIs W n a s (Ret R) (Err R)) fun a => sendfile W n a.1 a.2 := by
  intro a s R; rw [run_iff]; unfold SendfileIs sendfile; push [filenos_is]
  unfold FilenosIs; push []; nx; nx; nx
  loop SendPass [sendPass, names_is, failed_is]
/-- A buffer of `length` bytes is filled and written, the whole of it while it is full; the first part of it, with what was read, if it is not, and that is the end, as is a false count. The buffer and the
part are released in any case. -/
def ReadintoPass (r w mv length : O) (h : O → U → Prop) (_ : Unit) (s : U) (k : Unit ⊕ Unit → U → Prop) : Prop :=
  Go h (W.call "_(_)" [r, mv]) s fun n s => Go h (W.truth n) s fun t s => if t = false then k (.inr ()) s else
  Go h (W.test "_ < _" [n, length]) s fun t s => if t = true then
    Go h (W.call "_[:_]" [mv, n]) s fun p s => Within W h p s (fun (_ : Unit) s => k (.inr ()) s) fun smv s k h => Go h (W.call "_(_)" [w, smv]) s fun _ s => k () s
  else Go h (W.call "_(_)" [w, mv]) s fun _ s => k (.inl ()) s
def ReadintoIs (n : Nat) (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let length := a.2.2.getD (W.int 262144)
  Go h (W.attr "readinto" a.1) s fun r s => Go h (W.attr "write" a.2.1) s fun w s => Go h (W.call "bytearray(_)" [length]) s fun b s => Go h (W.call "memoryview(_)" [b]) s fun m s =>
  Within W h m s k fun mv s k h => While W h (ReadintoPass W r w mv length h) n () s k
theorem readinto_only (n : Nat) : Only (fun a s R => ReadintoIs W n a s (Ret R) (Err R)) fun a => readintoCopy W n a.1 a.2.1 a.2.2 := by
  intro a s R; rw [run_iff]; unfold ReadintoIs readintoCopy bufsize; push []; nx; nx; nx; nx; nx
  loop ReadintoPass []
/-- `read` and `write` are looked up once. What `read(length)` gives is written as it is, until it is false; the length is 256 KiB for a false one. -/
def CopyPass (r w length : O) (h : O → U → Prop) (_ : Unit) (s : U) (k : Unit ⊕ Unit → U → Prop) : Prop :=
  Go h (W.call "_(_)" [r, length]) s fun b s => Go h (W.truth b) s fun t s => if t = true then Go h (W.call "_(_)" [w, b]) s fun _ s => k (.inl ()) s else k (.inr ()) s
def CopyfileobjIs (n : Nat) (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.truth (a.2.2.getD (W.int 0))) s fun t s => Go h (W.attr "read" a.1) s fun r s => Go h (W.attr "write" a.2.1) s fun w s =>
  While W h (CopyPass W r w (if t = true then a.2.2.getD (W.int 0) else W.int 262144) h) n () s k
theorem copyfileobj_only (n : Nat) : Only (fun a s R => CopyfileobjIs W n a s (Ret R) (Err R)) fun a => copyfileobj W n a.1 a.2.1 a.2.2 := by
  intro a s R; rw [run_iff]; unfold CopyfileobjIs copyfileobj bufsize; push []; nx; nx; nx
  loop CopyPass [bufPass]

/-- A DirEntry is compared by its own `stat()` with that of the target, and other paths by `os.path.samefile`; an OSError is False. Where `os.path` has neither, the names are compared, made absolute and
in the normal case. -/
def SamefileIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let no := Exc W "OSError" (fun _ s => k (W.bool false) s) h
  let other (s : U) : Prop := Go h (W.test "hasattr(os.path, 'samefile')" []) s fun b s => if b = true then Go no (W.call "os.path.samefile(_, _)" [a.1, a.2]) s k else
    Go h (W.call "os.path.abspath(_)" [a.1]) s fun x s => Go h (W.call "os.path.normcase(_)" [x]) s fun x s => Go h (W.call "os.path.abspath(_)" [a.2]) s fun y s => Go h (W.call "os.path.normcase(_)" [y]) s fun y s =>
    Go h (W.test "_ == _" [x, y]) s fun b s => k (W.bool b) s
  Go h (W.test "isinstance(_, os.DirEntry)" [a.1]) s fun e s => if e = true then Go h (W.test "hasattr(os.path, 'samestat')" []) s fun b s => if b = true then
      Go no (W.call "_.stat()" [a.1]) s fun x s => Go no (W.call "os.stat(_)" [a.2]) s fun y s => Go no (W.call "os.path.samestat(_, _)" [x, y]) s k
    else other s else other s
theorem samefile_only : Only (fun a s R => SamefileIs W a s (Ret R) (Err R)) fun a => samefile W a.1 a.2 := by
  intro a s R; rw [run_iff]; unfold SamefileIs samefile isEntry; push [Bool.false_eq_true, ite_false]
/-- The method of a DirEntry, the function of `os` for any other path -/
def EntryIs (m f : String) (fn : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.test "isinstance(_, os.DirEntry)" [fn]) s fun e s => Go h (W.call (if e = true then m else f) [fn]) s k
theorem stat_only : Only (fun a s R => EntryIs W "_.stat()" "os.stat(_)" a s (Ret R) (Err R)) (stat_ W) := by
  intro a s R; rw [run_iff]; unfold EntryIs stat_ isEntry; push []; nx; split <;> rfl
theorem islink_only : Only (fun a s R => EntryIs W "_.is_symlink()" "os.path.islink(_)" a s (Ret R) (Err R)) (islink_ W) := by
  intro a s R; rw [run_iff]; unfold EntryIs islink_ isEntry; push []; nx; split <;> rfl

/-- A path whose `_stat` raises OSError passes; a named pipe is a SpecialFileError with the path; on Windows the size of the source is kept. -/
def PipeIs (first : Bool) (size fn : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go (Exc W "OSError" (fun _ s => k size s) h) (W.call "_stat(_)" [fn]) s fun st s => Go h (W.attr "st_mode" st) s fun m s => Go h (W.test "stat.S_ISFIFO(_)" [m]) s fun b s =>
    let err (fn : O) (s : U) : Prop := Go h (W.text fn) s fun t s => Fail W h "SpecialFileError" (cs "`" ++ t ++ cs "` is a named pipe") s
    if b = true then Go h (W.test "isinstance(_, os.DirEntry)" [fn]) s fun e s => if e = true then Go h (W.attr "path" fn) s err else err fn s
    else Go h (W.test "_WINDOWS" []) s fun b s => if b = true then if first = true then Go h (W.attr "st_size" st) s k else k size s else k size s
theorem pipe_is {first : Bool} {size fn : O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (pipeCheck W first size fn s) k h ↔ PipeIs W first size fn s k h := by
  unfold pipeCheck PipeIs isEntry; push []
/-- The fast copies in this order: `_fcopyfile` where it is there; else `copy_file_range` and then `sendfile`, those that are in use; else on Windows `readinto` for a size over 0. `copyfileobj` if there is none,
or if all of them give up. -/
def DataIs (size src dst : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let slow (s : U) : Prop := Go h (W.call "copyfileobj(_, _)" [src, dst]) s fun _ s => k () s
  let fast (n : String) (a : List O) (s : U) (next : U → Prop) : Prop := Go (Exc W "_GiveupOnFastCopy" (fun _ s => next s) h) (W.call n a) s fun _ s => k () s
  let range (s : U) : Prop :=
    let send (s : U) : Prop := Go h (W.test "_USE_CP_SENDFILE" []) s fun b s => if b = true then fast "_fastcopy_sendfile(_, _)" [src, dst] s slow else slow s
    Go h (W.test "_USE_CP_COPY_FILE_RANGE" []) s fun b s => if b = true then fast "_fastcopy_copy_file_range(_, _)" [src, dst] s send else send s
  let windows (s : U) : Prop := Go h (W.test "_WINDOWS" []) s fun b s => if b = true then if W.same size (W.int 0) = true then slow s else Go h (W.test "_ > _" [size, W.int 0]) s fun b s => if b = true then
      Go h (W.call "min(_, _)" [size, W.int 262144]) s fun n s => Go h (W.call "_copyfileobj_readinto(_, _, _)" [src, dst, n]) s fun _ s => k () s
    else slow s else slow s
  Go h (W.test "_HAS_FCOPYFILE" []) s fun b s => if b = true then
      Go (Exc W "_GiveupOnFastCopy" (fun _ s => slow s) h) (W.call "posix._COPYFILE_DATA" []) s fun f s => fast "_fastcopy_fcopyfile(_, _, _)" [src, dst, f] s slow
    else Go h (W.test "_USE_CP_SENDFILE" []) s fun b s => if b = true then range s else Go h (W.test "_USE_CP_COPY_FILE_RANGE" []) s fun b s => if b = true then range s else windows s
theorem data_is {size src dst : O} {s : U} {k : Unit → U → Prop} {h : O → U → Prop} : Tries (copyData W size src dst s) k h ↔ DataIs W size src dst s k h := by
  unfold copyData DataIs fast bufsize; push [Bool.false_eq_true, ite_false, ite_true]
/-- SameFileError for the same file, then a named pipe as the source or the target. A link that is not followed is made again. Else the source is opened, then the target, and the data copied; both are closed in
any case. An IsADirectoryError of the inner part is FileNotFoundError if there is no target. The target is given back. -/
def CopyfileIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (src, dst, follow) := a
  Go h (W.call "sys.audit(_, _, _)" [W.str (cs "shutil.copyfile"), src, dst]) s fun _ s => Asks W h "_samefile(_, _)" [src, dst] s fun b s =>
  if b = true then Go h (W.repr src) s fun x s => Go h (W.repr dst) s fun y s => Fail W h "SameFileError" (x ++ cs " and " ++ y ++ cs " are the same file") s else
  PipeIs W true (W.int 0) src s (fun size s => PipeIs W false size dst s (fun size s =>
    let data (s : U) : Prop := Go h (W.call "open(_, _)" [src, W.str (cs "rb")]) s fun f s => Within W h f s (fun (_ : Unit) s => k dst s) fun fsrc s k h =>
      let h := Exc W "IsADirectoryError" (fun e s => Asks W h "os.path.exists(_)" [dst] s fun b s => if b = true then h e s else Go h (W.text dst) s fun t s => Fail W h "FileNotFoundError" (cs "Directory does not exist: " ++ t) s) h
      Go h (W.call "open(_, _)" [dst, W.str (cs "wb")]) s fun f s => Within W h f s k fun fdst s k h => DataIs W size fsrc fdst s k h
    Go h (W.truth (follow.getD (W.bool true))) s fun b s => if b = true then data s else Asks W h "_islink(_)" [src] s fun b s => if b = true then
      Go h (W.call "os.readlink(_)" [src]) s fun l s => Go h (W.call "os.symlink(_, _)" [l, dst]) s fun _ s => k dst s else data s) h) h
theorem copyfile_only : Only (fun a s R => CopyfileIs W a s (Ret R) (Err R)) fun a => copyfile W a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold CopyfileIs copyfile; push [pipe_is, data_is, Bool.false_eq_true, ite_false]

/-- Whether links are not followed and both paths are links; the target is asked for only after the source -/
def LinksIs (follow src dst : O) (s : U) (k : Bool → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.truth follow) s fun b s => if b = true then k false s else Asks W h "_islink(_)" [src] s fun b s => if b = true then Asks W h "os.path.islink(_)" [dst] s k else k false s
theorem links_is {f a b : O} {s : U} {k : Bool → U → Prop} {h : O → U → Prop} : Tries (bothLinks W f a b s) k h ↔ LinksIs W f a b s k h := by unfold bothLinks LinksIs; push []
/-- The permission bits of the source for the target. For two links that are not followed, those of the links, by `lchmod`, or nothing where that is not there. -/
def CopymodeIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (src, dst, follow) := a
  let go (stat chmod : String) (more : List O) (s : U) : Prop := Go h (W.call stat [src]) s fun st s => Go h (W.attr "st_mode" st) s fun m s => Go h (W.call "stat.S_IMODE(_)" [m]) s fun m s =>
    Go h (W.call chmod ([dst, m] ++ more)) s fun _ s => k () s
  let plain (s : U) : Prop := go "_stat(_)" "os.chmod(_, _)" [] s
  Go h (W.call "sys.audit(_, _, _)" [W.str (cs "shutil.copymode"), src, dst]) s fun _ s => LinksIs W (follow.getD (W.bool true)) src dst s (fun b s =>
    if b = true then Go h (W.test "hasattr(os, 'lchmod')" []) s fun b s => if b = true then go "os.lstat(_)" "os.lchmod(_, _)" [] s else k () s
    else Go h (W.test "os.name == 'nt'" []) s fun b s => if b = true then Asks W h "os.path.islink(_)" [dst] s fun b s => if b = true then go "_stat(_)" "os.chmod(_, _, follow_symlinks=_)" [W.bool true] s else plain s
      else plain s) h
theorem copymode_only : Only (fun a s R => CopymodeIs W a s (Ret R) (Err R)) fun a => copymode W a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold CopymodeIs copymode; push [links_is, Bool.false_eq_true, ite_false]

/-- An OSError goes on, but for these numbers -/
def But (l : List Int) (k : U → Prop) (h : O → U → Prop) : O → U → Prop := Exc W "OSError" (fun e s => Go h (W.attr "errno" e) s fun n s => if isIn W n l = true then k s else h e s) h
/-- Each attribute of the source is read and set at the target. Nothing without attributes (ENOTSUP, ENODATA, EINVAL); an attribute that cannot be copied (also EPERM, EACCES) is left out. -/
def CopyxattrIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (src, dst, follow) := a
  let f := follow.getD (W.bool true)
  Go (But W [95, 61, 22] (k ()) h) (W.call "os.listxattr(_, follow_symlinks=_)" [src, f]) s fun l s => Go h (W.items l) s fun l s =>
  Each (fun (_ : Unit) name s k => let h := But W [1, 95, 61, 22, 13] (k ()) h
    Go h (W.call "os.getxattr(_, _, follow_symlinks=_)" [src, name, f]) s fun v s => Go h (W.call "os.setxattr(_, _, _, follow_symlinks=_)" [dst, name, v, f]) s fun _ s => k () s) l () s k
theorem copyxattr_only : Only (fun a s R => CopyxattrIs W a s (Ret R) (Err R)) fun a => copyxattr W a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold CopyxattrIs copyxattr But; push []; nx; nx
  each []
/-- None, whatever the arguments are -/
def NoxattrIs (_ : List O × List (O × O)) (s : U) (k : Unit → U → Prop) (_ : O → U → Prop) : Prop := k () s
theorem noxattr_only : Only (fun a s R => NoxattrIs a s (Ret R) (Err R)) fun a => noxattr (U := U) (O := O) a.1 a.2 := by
  intro a s R; rw [run_iff]; unfold NoxattrIs noxattr; push []

/-- The function of `os`, or `_nop` if there is none, or if links are not followed and it does not support that -/
def LookupIs (follow : Bool) (name : String) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call ("getattr(os, '" ++ name ++ "', _nop)") []) s fun f s => if follow = true then k f s else Go h (W.test "_ in os.supports_follow_symlinks" [f]) s fun b s => k (if b = true then f else nop W) s
theorem lookup_is {f : Bool} {n : String} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (lookup W f n s) k h ↔ LookupIs W f n s k h := by
  unfold lookup LookupIs; push []; nx
  split
  · rfl
  · nx; split <;> rfl
def CallsIs (n : String) (f : O) (a : List O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := if W.same f (nop W) = true then k W.none s else Go h (W.call n (f :: a)) s k
theorem calls_is {n : String} {f : O} {a : List O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (calls W n f a s) k h ↔ CallsIs W n f a s k h := by unfold calls CallsIs; push []
/-- The times, the extended attributes, the permission bits and, where there are any, the flags, in this order, all after one `stat` of the source. Links are not followed if that is asked for and both are links;
then only functions that support it are called. A NotImplementedError of `chmod` and an OSError with EOPNOTSUPP of `chflags` are dropped. -/
def CopystatIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (src, dst, follow) := a
  let rest (f : O) (s : U) : Prop := Go h (W.truth f) s fun b s =>
    let times (st : O) (s : U) : Prop := Go h (W.attr "st_mode" st) s fun m s => Go h (W.call "stat.S_IMODE(_)" [m]) s fun mode s => LookupIs W b "utime" s (fun u s =>
      Go h (W.attr "st_atime_ns" st) s fun x s => Go h (W.attr "st_mtime_ns" st) s fun y s => CallsIs W "_(_, ns=_, follow_symlinks=_)" u [dst, W.tup [x, y], f] s (fun _ s =>
      Go h (W.call "_copyxattr(_, _, follow_symlinks=_)" [src, dst, f]) s fun _ s =>
      let flags (s : U) : Prop := Go h (W.test "hasattr(_, 'st_flags')" [st]) s fun t s => if t = true then
          let h := Exc W "OSError" (fun e s => Go h (W.attr "errno" e) s fun n s => if isIn W n [95] = true then k () s else Go h (W.attr "errno" e) s fun n s => if isIn W n [95] = true then k () s else h e s) h
          LookupIs W b "chflags" s (fun c s => Go h (W.attr "st_flags" st) s fun g s => CallsIs W "_(_, _, follow_symlinks=_)" c [dst, g, f] s (fun _ s => k () s) h) h
        else k () s
      let h := Exc W "NotImplementedError" (fun _ s => flags s) h
      LookupIs W b "chmod" s (fun c s => CallsIs W "_(_, _, follow_symlinks=_)" c [dst, mode, f] s (fun _ s => flags s) h) h) h) h
    Go h (W.test "isinstance(_, os.DirEntry)" [src]) s fun e s => if e = true then Go h (W.call "_.stat(follow_symlinks=_)" [src, f]) s times
      else LookupIs W b "stat" s (fun g s => CallsIs W "_(_, follow_symlinks=_)" g [src, f] s times h) h
  let f := follow.getD (W.bool true)
  Go h (W.call "sys.audit(_, _, _)" [W.str (cs "shutil.copystat"), src, dst]) s fun _ s => Go h (W.truth f) s fun b s => if b = true then rest f s else
  Asks W h "_islink(_)" [src] s fun b s => if b = true then Asks W h "os.path.islink(_)" [dst] s fun b s => rest (W.bool (!b)) s else rest (W.bool true) s
theorem copystat_only : Only (fun a s R => CopystatIs W a s (Ret R) (Err R)) fun a => copystat W a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold CopystatIs copystat isEntry; push [lookup_is, calls_is]

/-- For a directory the name of the source in it -/
def InsideIs (src dst : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Asks W h "os.path.isdir(_)" [dst] s fun b s => if b = true then Go h (W.call "os.path.basename(_)" [src]) s fun n s => Go h (W.call "os.path.join(_, _)" [dst, n]) s k else k dst s
theorem inside_is {a b : O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (inside W a b s) k h ↔ InsideIs W a b s k h := by unfold inside InsideIs; push []
/-- `copyfile`, then the step for the mode, or for all of `stat`, with the same target, which is given back -/
def BothIs (second : String) (src f dst : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "copyfile(_, _, follow_symlinks=_)" [src, dst, f]) s fun _ s => Go h (W.call second [src, dst, f]) s fun _ s => k dst s
def CopyIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  InsideIs W a.1 a.2.1 s (fun dst s => BothIs W "copymode(_, _, follow_symlinks=_)" a.1 (a.2.2.getD (W.bool true)) dst s k h) h
theorem copy_only : Only (fun a s R => CopyIs W a s (Ret R) (Err R)) fun a => copy W a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold CopyIs copy BothIs; push [inside_is]
/-- `CopyFile2` with the flags, where `_winapi` has it. The old code does it instead if that raises OSError for a link that is not followed without the privilege, or for access that is denied. -/
def File2Is (src dst f : O) (s : U) (k : Bool → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "os.fsdecode(_)" [src]) s fun a s => Go h (W.call "os.fsdecode(_)" [dst]) s fun b s => Go h (W.call "_winapi.COPY_FILE_ALLOW_DECRYPTED_DESTINATION" []) s fun g s =>
  let go (g : O) (s : U) : Prop :=
    let h := Exc W "OSError" (fun e s => Go h (W.attr "winerror" e) s fun x s => Go h (W.call "_winapi.ERROR_PRIVILEGE_NOT_HELD" []) s fun c s => Go h (W.test "_ == _" [x, c]) s fun t s =>
      let denied (s : U) : Prop := Go h (W.attr "winerror" e) s fun x s => Go h (W.call "_winapi.ERROR_ACCESS_DENIED" []) s fun c s => Go h (W.test "_ == _" [x, c]) s fun t s => if t = true then k false s else h e s
      if t = true then Go h (W.truth f) s fun t s => if t = false then k false s else denied s else denied s) h
    Go h (W.call "_winapi.CopyFile2(_, _, _)" [a, b, g]) s fun _ s => k true s
  Go h (W.truth f) s fun t s => if t = true then go g s else Go h (W.call "_winapi.COPY_FILE_COPY_SYMLINK" []) s fun l s => Go h (W.call "_ |= _" [g, l]) s go
theorem file2_is {a b f : O} {s : U} {k : Bool → U → Prop} {h : O → U → Prop} : Tries (copyFile2 W a b f s) k h ↔ File2Is W a b f s k h := by
  unfold copyFile2 File2Is; push [Bool.false_eq_true, ite_false, Bool.not_eq_true']
def Copy2Is (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let f := a.2.2.getD (W.bool true)
  InsideIs W a.1 a.2.1 s (fun dst s => let old (s : U) : Prop := BothIs W "copystat(_, _, follow_symlinks=_)" a.1 f dst s k h
    Go h (W.test "hasattr(_winapi, 'CopyFile2')" []) s fun b s => if b = true then File2Is W a.1 dst f s (fun b s => if b = true then k dst s else old s) h else old s) h
theorem copy2_only : Only (fun a s R => Copy2Is W a s (Ret R) (Err R)) fun a => copy2 W a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold Copy2Is copy2 BothIs; push [inside_is, file2_is, Bool.false_eq_true, ite_false]

/-- The set of the names that `fnmatch.filter` gives for one of the patterns; `path` is not looked at. -/
def IgnoredIs (a : List O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Each (fun l p s k => Go h (W.call "fnmatch.filter(_, _)" [a.2.2, p]) s fun r s => Go h (W.items r) s fun r s => k (l ++ r) s) a.1 [] s fun l s => Go h (W.call "set(_)" [W.lst l]) s k
theorem ignored_only : Only (fun a s R => IgnoredIs W a s (Ret R) (Err R)) fun a => ignored W a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold IgnoredIs ignored; push []
  each []
/-- A function, and nothing is done yet -/
def PatternsIs (a : List O) (s : U) (k : O → U → Prop) (_ : O → U → Prop) : Prop := k (W.clo "_ignore_patterns" [W.tup a]) s
theorem patterns_only : Only (fun a s R => PatternsIs W a s (Ret R) (Err R)) (ignorePatterns W) := by
  intro a s R; rw [run_iff]; unfold PatternsIs ignorePatterns; push []
end
end PyLean.TextLibs.Sh
