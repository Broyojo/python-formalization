import PyLean.TextLibs.Sh.Arch

/-! What the functions of Lib/shutil.py:967-1663 do: every step in its order, after a value (`k`) and after an exception (`h`). Each statement holds for only one function. -/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O α : Type} (W : World U O)

/-- None for None, where the module is missing and for a name that is not known (KeyError); else the third field of what is found, unless that is None -/
def IdIs (imp fn : String) (name : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  if W.isNone name = true then k W.none s else Go (Exc W "ImportError" (fun _ s => k W.none s) h) (W.call imp []) s fun _ s =>
  let found (r : O) (s : U) : Prop := if W.isNone r = false then Go h (W.call "_[_]" [r, W.int 2]) s k else k W.none s
  Go (Exc W "KeyError" (fun _ s => found W.none s) h) (W.call fn [name]) s found
theorem getId_is {i f : String} {n : O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (getId W i f n s) k h ↔ IdIs W i f n s k h := by
  unfold getId IdIs; push [Bool.true_eq_false, ite_false, ite_true]
theorem getGid_only : Only (fun a s R => IdIs W "from grp import getgrnam" "getgrnam(_)" a s (Ret R) (Err R)) (getGid W) := by intro a s R; rw [run_iff]; unfold getGid; rw [getId_is]
theorem getUid_only : Only (fun a s R => IdIs W "from pwd import getpwnam" "getpwnam(_)" a s (Ret R) (Err R)) (getUid W) := by intro a s R; rw [run_iff]; unfold getUid; rw [getId_is]

/-- A line for the logger, if there is one -/
def LogIs (n : String) (logger : O) (a : List O) (s : U) (k : U → Prop) (h : O → U → Prop) : Prop := if W.isNone logger = false then Do W h n (logger :: a) s k else k s
theorem info_is {n : String} {g : O} {a : List O} {s : U} {k : Unit → U → Prop} {h : O → U → Prop} : Tries (info W n g a s) k h ↔ LogIs W n g a s (k ()) h := by unfold info LogIs; push []
/-- The directory of the archive is made if it has a name and is not there; in a dry run this is only logged. -/
def DirIs (dir logger dry : O) (s : U) (k : U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.truth dir) s fun b s => if b = true then Asks W h "os.path.exists(_)" [dir] s fun b s => if b = true then k s else
    LogIs W "_.info(_, _)" logger [W.str (cs "creating %s"), dir] s (fun s => Go h (W.truth dry) s fun b s => if b = true then k s else Do W h "os.makedirs(_)" [dir] s k) h
  else k s
theorem dir_is {a b c : O} {s : U} {k : Unit → U → Prop} {h : O → U → Prop} : Tries (makeDir W a b c s) k h ↔ DirIs W a b c s (k ()) h := by
  unfold makeDir DirIs; push [info_is, Bool.false_eq_true, ite_false, Bool.not_eq_true', Bool.not_eq_false']; nx; split
  · nx; nx; rename_i b _; cases b <;> rfl
  · rfl
/-- The compression: none for None; each name only where its module is there; else ValueError with the text of the name -/
def ModeIs (compress : O) (s : U) (k : T → U → Prop) (h : O → U → Prop) : Prop :=
  let one (flag name mode : String) (next : U → Prop) (s : U) : Prop := Go h (W.test flag []) s fun b s => if b = true then Go h (W.test "_ == _" [compress, W.str (cs name)]) s fun b s => if b = true then k (cs mode) s else next s else next s
  if W.isNone compress = true then k [] s else
  one "_ZLIB_SUPPORTED" "gzip" "gz" (one "_BZ2_SUPPORTED" "bzip2" "bz2" (one "_LZMA_SUPPORTED" "xz" "xz" (one "_ZSTD_SUPPORTED" "zst" "zst" fun s =>
    Go h (W.text compress) s fun t s => Fail W h "ValueError" (cs "bad value for 'compress', or compression format not supported : " ++ t) s))) s
theorem mode_is {c : O} {s : U} {k : T → U → Prop} {h : O → U → Prop} : Tries (tarMode W c s) k h ↔ ModeIs W c s k h := by unfold tarMode ModeIs isFormat; push [Bool.false_eq_true, ite_false]
/-- `gid` and `gname`, then `uid` and `uname`, each pair only for a number that is not None; the same object is given back. -/
def OwnerIs (a : O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (gid, group, owner, uid, t) := a
  let user (s : U) : Prop := if W.isNone uid = false then Go h (W.setattr "uid" t uid) s fun _ s => Go h (W.setattr "uname" t owner) s fun _ s => k t s else k t s
  if W.isNone gid = false then Go h (W.setattr "gid" t gid) s fun _ s => Go h (W.setattr "gname" t group) s fun _ s => user s else user s
theorem owner_only : Only (fun a s R => OwnerIs W a s (Ret R) (Err R)) fun a => setOwner W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  intro ⟨a, b, c, d, e⟩ s R; rw [run_iff]; unfold OwnerIs setOwner; push []
/-- `base_name.tar` with the extension of the compression. Its directory is made; then, but not in a dry run, the tar file is opened, the tree added (from `root_dir`, if there is one, under the name `base_dir`) with the
filter that sets the owner, and the file closed in any case. With a root the name is given back absolute. -/
def TarballIs (a : O × O × O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (base, dir, compress, dry, owner, group, logger, root) := a
  ModeIs W compress s (fun mode s => Do W h "import tarfile" [] s fun s => Go h (W.truth compress) s fun b s =>
  Go h (W.call "_ + _" [base, W.str (cs ".tar")]) s fun x s => Go h (W.call "_ + _" [x, W.str (if b = true then cs "." ++ mode else [])]) s fun name s => Go h (W.call "os.path.dirname(_)" [name]) s fun d s =>
  DirIs W d logger dry s (fun s => LogIs W "_.info(_)" logger [W.str (cs "Creating tar archive")] s (fun s =>
  Go h (W.call "_get_uid(_)" [owner]) s fun uid s => Go h (W.call "_get_gid(_)" [group]) s fun gid s =>
  let done (s : U) : Prop := if W.isNone root = false then Go h (W.call "os.path.abspath(_)" [name]) s k else k name s
  Go h (W.truth dry) s fun b s => if b = true then done s else
    Go h (W.call "tarfile.open(_, _)" [name, W.str (cs "w|" ++ mode)]) s fun tar s =>
    let add (top : O) (s : U) : Prop := Go (fun e s => Do W h "_.close()" [tar] s fun s => h e s) (W.call "_.add(_, _, filter=_)" [tar, top, dir, W.clo "_set_uid_gid" [gid, group, owner, uid]]) s fun _ s => Do W h "_.close()" [tar] s done
    if W.isNone root = false then Go h (W.call "os.path.join(_, _)" [root, dir]) s add else add dir s) h) h) h
theorem tarball_only : Only (fun a s R => TarballIs W a s (Ret R) (Err R)) fun a => makeTarball W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2 := by
  intro ⟨a, b, c, d, e, f, g, i⟩ s R; rw [run_iff]; unfold TarballIs makeTarball; push [mode_is, dir_is, info_is]

def AddStep (zf logger p arc : O) (s : U) (k : U → Prop) (h : O → U → Prop) : Prop := Do W h "_.write(_, _)" [zf, p, arc] s fun s => LogIs W "_.info(_, _)" logger [W.str (cs "adding '%s'"), p] s k h
theorem add_is {z l p a : O} {s : U} {k : Unit → U → Prop} {h : O → U → Prop} : Tries (zipAdd W z l p a s) k h ↔ AddStep W z l p a s (k ()) h := by unfold zipAdd AddStep; push [info_is]
/-- The directories in their order, then the files, those that are regular; each under its path in the archive -/
def NamesIn (zf logger path dirs files arc : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "os.path.normpath(_)" [arc]) s fun arc s => Go h (W.call "sorted(_)" [dirs]) s fun l s => Go h (W.items l) s fun l s =>
  Each (fun (_ : Unit) name s k => Go h (W.call "os.path.join(_, _)" [path, name]) s fun p s => Go h (W.call "os.path.join(_, _)" [arc, name]) s fun a s => AddStep W zf logger p a s (k ()) h) l () s fun _ s =>
  Go h (W.items files) s fun l s => Each (fun (_ : Unit) name s k => Go h (W.call "os.path.join(_, _)" [path, name]) s fun p s => Go h (W.call "os.path.normpath(_)" [p]) s fun p s =>
    Asks W h "os.path.isfile(_)" [p] s fun b s => if b = true then Go h (W.call "os.path.join(_, _)" [arc, name]) s fun a s => AddStep W zf logger p a s (k ()) h else k () s) l () s k
theorem namesIn_is {z l p d f a : O} {s : U} {k : Unit → U → Prop} {h : O → U → Prop} : Tries (zipNames W z l p d f a s) k h ↔ NamesIn W z l p d f a s k h := by
  symm; unfold NamesIn zipNames; push []; nx; nx; nx
  refine each_step (fun _ _ _ _ => by push [add_is]) fun _ _ => ?_
  nx; each [add_is]
/-- A directory of the walk, with its path from `root_dir` -/
def ZipStep (zf logger root : O) (h : O → U → Prop) (_ : Unit) (x : O) (s : U) (k : Unit → U → Prop) : Prop := Go h (W.triple x) s fun x s =>
  let go (arc : O) (s : U) : Prop := NamesIn W zf logger x.1 x.2.1 x.2.2 arc s k h
  if W.isNone root = false then Go h (W.call "os.path.relpath(_, _)" [x.1, root]) s go else go x.1 s
theorem zipDir_is {z l r : O} {h : O → U → Prop} (u : Unit) (x : O) (s : U) (k : Unit → U → Prop) : ZipStep W z l r h u x s k ↔ Tries (zipDir W z l r u x s) k h := by
  unfold ZipStep zipDir; push [namesIn_is]
/-- `base_name.zip`; its directory is made; then, but not in a dry run, the zip file is opened, deflated, gets the tree itself, if its name is not `.`, and all of the walk, and is closed in any case. -/
def ZipfileIs (n : Nat) (a : O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (base, dir, dry, logger, root) := a
  Do W h "import zipfile" [] s fun s => Go h (W.call "_ + _" [base, W.str (cs ".zip")]) s fun name s => Go h (W.call "os.path.dirname(_)" [base]) s fun d s => DirIs W d logger dry s (fun s =>
  LogIs W "_.info(_, _, _)" logger [W.str (cs "creating '%s' and adding '%s' to it"), name, dir] s (fun s =>
  let done (s : U) : Prop := if W.isNone root = false then Go h (W.call "os.path.abspath(_)" [name]) s k else k name s
  Go h (W.truth dry) s fun b s => if b = true then done s else
  Go h (W.call "zipfile.ZipFile(_, _, compression=_)" [name, W.str (cs "w"), W.glob "zipfile.ZIP_DEFLATED"]) s fun m s => Within W h m s (fun (_ : Unit) s => done s) fun zf s k h =>
  Go h (W.call "os.path.normpath(_)" [dir]) s fun arc s =>
  let go (top : O) (s : U) : Prop := Go h (W.call "os.path.normpath(_)" [top]) s fun top s => Go h (W.call "os.curdir" []) s fun c s => Go h (W.test "_ != _" [arc, c]) s fun b s =>
    let walk (s : U) : Prop := Go h (W.call "os.walk(_)" [top]) s fun it s => For W h (ZipStep W zf logger root h) it n () s k
    if b = true then AddStep W zf logger top arc s walk h else walk s
  if W.isNone root = false then Go h (W.call "os.path.join(_, _)" [root, dir]) s go else go dir s) h) h
theorem zipfile_only (n : Nat) : Only (fun a s R => ZipfileIs W n a s (Ret R) (Err R)) fun a => makeZipfile W n a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  intro ⟨a, b, c, d, e⟩ s R; rw [run_iff]; unfold ZipfileIs makeZipfile
  have F (z : O) (h : O → U → Prop) (it : O) (s : U) (k : Unit → U → Prop) := for_iff (W := W) (h := h) (fun u x s k => zipDir_is W (z := z) (l := d) (r := e) u x s k) it n () s k
  push [dir_is, info_is, add_is, ← F]

/-- For each format its name and the fields of its entry, in the order of the names -/
def FormatsIs (key : O → T) (table : String) (fields : List Int) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call (table ++ ".items()") []) s fun l s => Go h (W.items l) s fun l s =>
  Each (fun l x s k => Go h (W.pair x) s fun x s => Each (fun f i s k => Go h (W.call "_[_]" [x.2, W.int i]) s fun v s => k (f ++ [v]) s) fields [] s fun f s => k (l ++ [(x.1, W.tup (x.1 :: f))]) s) l [] s fun l s =>
  k (W.lst ((sortBy key l).map (·.2))) s
theorem formats_is {key : O → T} {t : String} {f : List Int} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (formats W key t f s) k h ↔ FormatsIs W key t f s k h := by
  unfold formats FormatsIs; push []; nx; nx; symm
  refine each_iff (fun l x s k => ?_) _ _ _ _
  push []; nx
  exact each_iff (fun f i s k => by push []) _ _ _ _
theorem archiveFormats_only (key : O → T) : Only (fun _ s R => FormatsIs W key "_ARCHIVE_FORMATS" [2] s (Ret R) (Err R)) fun (_ : Unit) => getArchiveFormats W key := by intro a s R; rw [run_iff]; unfold getArchiveFormats; rw [formats_is]
theorem unpackFormats_only (key : O → T) : Only (fun _ s R => FormatsIs W key "_UNPACK_FORMATS" [0, 3] s (Ret R) (Err R)) fun (_ : Unit) => getUnpackFormats W key := by intro a s R; rw [run_iff]; unfold getUnpackFormats; rw [formats_is]
/-- TypeError if the function cannot be called, if the extra arguments are no tuple or list, or if one of them is no tuple or list of two; else the entry (function, extra arguments, description) -/
def RegisterIs (a : O × O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (name, function, extra, description) := a
  let extra := if W.isNone extra = true then W.lst [] else extra
  Asks W h "callable(_)" [function] s fun b s => if b = false then Go h (W.text function) s fun t s => Fail W h "TypeError" (cs "The " ++ t ++ cs " object is not callable") s else
  Go h (W.test "isinstance(_, (tuple, list))" [extra]) s fun b s => if b = false then Fail W h "TypeError" (cs "extra_args needs to be a sequence") s else
  Go h (W.items extra) s fun l s => Each (fun (_ : Unit) e s k => let no (s : U) : Prop := Fail W h "TypeError" (cs "extra_args elements are : (arg_name, value)") s
    Go h (W.test "isinstance(_, (tuple, list))" [e]) s fun b s => if b = true then Go h (W.num "len(_)" [e]) s fun n s => if n ≠ 2 then no s else k () s else no s) l () s fun _ s =>
  Do W h "_ARCHIVE_FORMATS[_] = _" [name, W.tup [function, extra, description.getD (W.str [])]] s (k ())
theorem register_only : Only (fun a s R => RegisterIs W a s (Ret R) (Err R)) fun a => registerArchive W a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro ⟨a, b, c, d⟩ s R; rw [run_iff]; unfold RegisterIs registerArchive; push []; nx; nx; split
  · rfl
  · nx; split
    · rfl
    · nx; each [decide_eq_true_eq, ite_true]
/-- One step, None after it -/
def OneIs (n : String) (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Do W h n [a] s (k ())
theorem unregister_only : Only (fun a s R => OneIs W "del _ARCHIVE_FORMATS[_]" a s (Ret R) (Err R)) (unregisterArchive W) := by intro a s R; rw [run_iff]; unfold OneIs unregisterArchive; push []
theorem unregisterUnpack_only : Only (fun a s R => OneIs W "del _UNPACK_FORMATS[_]" a s (Ret R) (Err R)) (unregisterUnpack W) := by intro a s R; rw [run_iff]; unfold OneIs unregisterUnpack; push []
/-- The keyword arguments with those of a list of pairs: a new name at the end, one that is there with the new value -/
def KwIs (d : List (O × O)) (l : O) (s : U) (k : List (O × O) → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.items l) s fun l s => Each (fun d x s k => Go h (W.pair x) s fun x s => k (setKw W d x.1 x.2) s) l d s k
theorem kw_is {d : List (O × O)} {l : O} {s : U} {k : List (O × O) → U → Prop} {h : O → U → Prop} : Tries (addKw W d l s) k h ↔ KwIs W d l s k h := by unfold addKw KwIs; push []; nx; symm; each []
/-- ValueError for a format that is not known. The function of the format is called with the name, the directory (`.` for None) and the arguments, those of the format last. A root must be a directory, or NotADirectoryError;
it goes to a function that supports it as `root_dir`, else the archive gets an absolute name and the working directory is changed to the root, but not in a dry run, and in any case changed back after the call. -/
def ArchiveIs (a : O × O × O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (base, format, root, dir, dry, owner, group, logger) := a
  Do W h "sys.audit(_, _, _, _, _)" [W.str (cs "shutil.make_archive"), base, format, root, dir] s fun s =>
  Go (Exc W "KeyError" (fun _ s => Go h (W.text format) s fun t s => Fail W h "ValueError" (cs "unknown archive format '" ++ t ++ cs "'") s) h) (W.call "_ARCHIVE_FORMATS[_]" [format]) s fun fmt s =>
  Go h (W.call "_[_]" [fmt, W.int 0]) s fun func s => Go h (W.call "_[_]" [fmt, W.int 1]) s fun l s =>
  KwIs W [(W.str (cs "dry_run"), dry), (W.str (cs "logger"), logger), (W.str (cs "owner"), owner), (W.str (cs "group"), group)] l s (fun kw s => Go h (W.call "os.fspath(_)" [base]) s fun base s =>
  let rest (dir : O) (s : U) : Prop := Go h (W.call "getattr(_, 'supports_root_dir', False)" [func]) s fun here s =>
    if W.isNone root = true then Go h (W.callKw func [base, dir] kw) s k else
    Go h (W.call "os.fspath(_)" [root]) s fun root s => Go h (W.call "os.stat(_)" [root]) s fun st s => Go h (W.attr "st_mode" st) s fun m s => Asks W h "stat.S_ISDIR(_)" [m] s fun b s =>
    if b = false then h (W.exc "NotADirectoryError" [W.int 20, W.str (cs "Not a directory"), root]) s else
    Go h (W.truth here) s fun b s => if b = true then Go h (W.callKw func [base, dir] (setKw W kw (W.str (cs "root_dir")) root)) s k else
    Go h (W.call "os.getcwd()" []) s fun cwd s => LogIs W "_.debug(_, _)" logger [W.str (cs "changing into '%s'"), root] s (fun s => Go h (W.call "os.path.abspath(_)" [base]) s fun base s =>
    let back (k : U → Prop) (s : U) : Prop := if W.isNone cwd = false then LogIs W "_.debug(_, _)" logger [W.str (cs "changing back to '%s'"), cwd] s (fun s => Do W h "os.chdir(_)" [cwd] s k) h else k s
    let run (s : U) : Prop := Go (fun e s => back (h e) s) (W.callKw func [base, dir] kw) s fun r s => back (k r) s
    Go h (W.truth dry) s fun b s => if b = true then run s else Do W h "os.chdir(_)" [root] s run) h
  if W.isNone dir = true then Go h (W.call "os.curdir" []) s rest else Go h (W.call "os.fspath(_)" [dir]) s rest) h
theorem archive_only : Only (fun a s R => ArchiveIs W a s (Ret R) (Err R)) fun a => makeArchive W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2 := by
  intro ⟨a, b, c, d, e, f, g, i⟩ s R; rw [run_iff]; unfold ArchiveIs makeArchive; push [kw_is, info_is, W.isNone_none, Bool.true_eq_false, ite_false]

/-- RegistryError for an extension that is registered already, with the format that has it (the last one); TypeError if the function cannot be called. The extra arguments are not looked at. -/
def CheckIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "_UNPACK_FORMATS.items()" []) s fun l s => Go h (W.items l) s fun l s =>
  Each (fun d x s k => Go h (W.pair x) s fun x s => Go h (W.call "_[_]" [x.2, W.int 0]) s fun l s => Go h (W.items l) s fun l s => k (l.foldl (fun d e => (e, x.1) :: d) d) s) l [] s fun known s =>
  Go h (W.items a.1) s fun l s => Each (fun (_ : Unit) e s k => match known.find? (W.same e ·.1) with
    | some x => Go h (W.text e) s fun a s => Go h (W.text x.2) s fun b s => Fail W h "RegistryError" (a ++ cs " is already registered for \"" ++ b ++ cs "\"") s
    | none => k () s) l () s fun _ s =>
  Asks W h "callable(_)" [a.2] s fun b s => if b = false then Fail W h "TypeError" (cs "The registered function must be a callable") s else k () s
theorem check_only : Only (fun a s R => CheckIs W a s (Ret R) (Err R)) fun a => checkUnpack W a.1 a.2 := by
  intro ⟨a, b⟩ s R; rw [run_iff]; unfold CheckIs checkUnpack; push []; nx; nx
  refine each_step (fun _ _ _ _ => by push []) fun _ _ => ?_
  nx
  refine each_step (fun _ e s k => ?_) fun _ _ => Iff.rfl
  generalize List.find? _ _ = r; cases r <;> push []
/-- After the check the entry (extensions, function, extra arguments, description) -/
def RegisterUnpackIs (a : O × O × O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (name, ext, function, extra, description) := a
  let extra := if W.isNone extra = true then W.lst [] else extra
  Do W h "_check_unpack_options(_, _, _)" [ext, function, extra] s fun s => Do W h "_UNPACK_FORMATS[_] = _" [name, W.tup [ext, function, extra, description.getD (W.str [])]] s (k ())
theorem registerUnpack_only : Only (fun a s R => RegisterUnpackIs W a s (Ret R) (Err R)) fun a => registerUnpack W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  intro ⟨a, b, c, d, e⟩ s R; rw [run_iff]; unfold RegisterUnpackIs registerUnpack; push []
/-- The directory of the path is made if it is none. -/
def EnsureIs (p : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "os.path.dirname(_)" [p]) s fun d s => Asks W h "os.path.isdir(_)" [d] s fun b s => if b = true then k () s else Do W h "os.makedirs(_)" [d] s (k ())
theorem ensure_only : Only (fun a s R => EnsureIs W a s (Ret R) (Err R)) (ensureDirectory W) := by intro a s R; rw [run_iff]; unfold EnsureIs ensureDirectory; push []
/-- ReadError for what is no zip file; else it is opened, told to ignore invalid names, unpacked, and closed in any case. -/
def UnzipIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Do W h "import zipfile" [] s fun s => Asks W h "zipfile.is_zipfile(_)" [a.1] s fun b s => if b = false then Go h (W.text a.1) s fun t s => Fail W h "ReadError" (t ++ cs " is not a zip file") s else
  Go h (W.call "zipfile.ZipFile(_)" [a.1]) s fun m s => Within W h m s k fun z s k h => Go h (W.setattr "_ignore_invalid_names" z (W.bool true)) s fun _ s => Do W h "_.extractall(_)" [z, a.2] s (k ())
theorem unzip_only : Only (fun a s R => UnzipIs W a s (Ret R) (Err R)) fun a => unpackZip W a.1 a.2 := by intro a s R; rw [run_iff]; unfold UnzipIs unpackZip; push []
/-- ReadError if `tarfile.open` raises TarError; else all is unpacked with the filter, None too, and the file is closed in any case. -/
def UntarIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Do W h "import tarfile" [] s fun s => Go (Exc W "tarfile.TarError" (fun _ s => Go h (W.text a.1) s fun t s => Fail W h "ReadError" (t ++ cs " is not a compressed or uncompressed tar file") s) h) (W.call "tarfile.open(_)" [a.1]) s fun tar s =>
  Go (fun e s => Do W h "_.close()" [tar] s (h e)) (W.call "_.extractall(_, filter=_)" [tar, a.2.1, a.2.2]) s fun _ s => Do W h "_.close()" [tar] s (k ())
theorem untar_only : Only (fun a s R => UntarIs W a s (Ret R) (Err R)) fun a => unpackTar W a.1 a.2.1 a.2.2 := by intro a s R; rw [run_iff]; unfold UntarIs unpackTar; push []
/-- The first format, in the order of the registry, with an extension that the name ends with, or None; nothing is asked after it. -/
def FindIs (file : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "_UNPACK_FORMATS.items()" []) s fun l s => Go h (W.items l) s fun l s =>
  Seek (fun (_ : Unit) x s k => Go h (W.pair x) s fun x s => Go h (W.call "_[_]" [x.2, W.int 0]) s fun l s => Go h (W.items l) s fun l s =>
    Seek (fun (_ : Unit) e s k => Asks W h "_.endswith(_)" [file, e] s fun b s => if b = true then k (.inr ()) s else k (.inl ()) s) l () s fun r s => match r with | some _ => k (.inr x.1) s | none => k (.inl ()) s) l () s fun r s =>
  k (r.getD W.none) s
theorem find_only : Only (fun a s R => FindIs W a s (Ret R) (Err R)) (findFormat W) := by
  intro a s R; rw [run_iff]; unfold FindIs findFormat; push []; nx; nx
  refine seek_iff (fun _ x s k => ?_) _ _ _ _
  push []; nx; nx; nx
  refine seek_step (fun _ _ _ _ => by push []) fun r _ => ?_
  cases r <;> push []
/-- The working directory for None. ValueError for a format that is not known; without a format ReadError if none is found for the name. The function of the format is called with the file, the directory and the arguments
of the format, with `filter` if it is not None. -/
def UnpackIs (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (file, dir, format, filter) := a
  let go (dir : O) (s : U) : Prop := Go h (W.call "os.fspath(_)" [dir]) s fun dir s => Go h (W.call "os.fspath(_)" [file]) s fun file s =>
    if W.isNone format = false then
      Go (Exc W "KeyError" (fun _ s => Go h (W.text format) s fun t s => Fail W h "ValueError" (cs "Unknown unpack format '" ++ t ++ cs "'") s) h) (W.call "_UNPACK_FORMATS[_]" [format]) s fun fmt s =>
      Go h (W.call "_[_]" [fmt, W.int 1]) s fun func s => Go h (W.call "_[_]" [fmt, W.int 2]) s fun l s => KwIs W [] l s (fun kw s =>
      Go h (W.callKw func [file, dir] (kw ++ if W.isNone filter = true then [] else [(W.str (cs "filter"), filter)])) s fun _ s => k () s) h
    else Go h (W.call "_find_unpack_format(_)" [file]) s fun format s => if W.isNone format = true then Go h (W.text file) s fun t s => Fail W h "ReadError" (cs "Unknown archive format '" ++ t ++ cs "'") s else
      Go h (W.call "_UNPACK_FORMATS[_]" [format]) s fun fmt s => Go h (W.call "_[_]" [fmt, W.int 1]) s fun func s =>
      Go h (W.call "_UNPACK_FORMATS[_]" [format]) s fun fmt s => Go h (W.call "_[_]" [fmt, W.int 2]) s fun l s => KwIs W [] l s (fun kw s =>
      Go h (W.callKw func [file, dir] (if W.isNone filter = true then kw else setKw W kw (W.str (cs "filter")) filter)) s fun _ s => k () s) h
  Do W h "sys.audit(_, _, _, _)" [W.str (cs "shutil.unpack_archive"), file, dir, format] s fun s => if W.isNone dir = true then Go h (W.call "os.getcwd()" []) s go else go dir s
theorem unpack_only : Only (fun a s R => UnpackIs W a s (Ret R) (Err R)) fun a => unpackArchive W a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro ⟨a, b, c, d⟩ s R; rw [run_iff]; unfold UnpackIs unpackArchive; push [kw_is]

/-- The blocks that others can use, all blocks, and all but the free ones, each times the size of a block -/
def UsageIs (p : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "os.statvfs(_)" [p]) s fun st s => let f (n : String) (s : U) (k : Int → U → Prop) : Prop := Go h (W.num ("_." ++ n) [st]) s k
  f "f_bavail" s fun a s => f "f_frsize" s fun x s => f "f_blocks" s fun b s => f "f_frsize" s fun y s => f "f_blocks" s fun c s => f "f_bfree" s fun d s => f "f_frsize" s fun z s =>
  Go h (W.call "_ntuple_diskusage(_, _, _)" [W.int (b * y), W.int ((c - d) * z), W.int (a * x)]) s k
theorem usage_only : Only (fun a s R => UsageIs W a s (Ret R) (Err R)) (diskUsage W) := by intro a s R; rw [run_iff]; unfold UsageIs diskUsage; push []; rfl
/-- ValueError without a user and a group. None is -1. A user that is a str, and a group that is no int, is looked up; LookupError with its repr if there is none. -/
def ChownIs (a : O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (path, user, group, fd, follow) := a
  let last (u g : O) (s : U) : Prop := Do W h "os.chown(_, _, _, dir_fd=_, follow_symlinks=_)" [path, u, g, fd, follow] s (k ())
  let grp (u : O) (s : U) : Prop := if W.isNone group = true then last u (W.int (-1)) s else Go h (W.test "isinstance(_, int)" [group]) s fun b s => if b = true then last u group s else
    Go h (W.call "_get_gid(_)" [group]) s fun g s => if W.isNone g = true then Go h (W.repr group) s fun t s => Fail W h "LookupError" (cs "no such group: " ++ t) s else last u g s
  Do W h "sys.audit(_, _, _, _)" [W.str (cs "shutil.chown"), path, user, group] s fun s => if W.isNone user = true ∧ W.isNone group = true then Fail W h "ValueError" (cs "user and/or group must be set") s else
  if W.isNone user = true then grp (W.int (-1)) s else Go h (W.test "isinstance(_, str)" [user]) s fun b s => if b = true then
    Go h (W.call "_get_uid(_)" [user]) s fun u s => if W.isNone u = true then Go h (W.repr user) s fun t s => Fail W h "LookupError" (cs "no such user: " ++ t) s else grp u s
  else grp user s
theorem chown_only : Only (fun a s R => ChownIs W a s (Ret R) (Err R)) fun a => chown W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by intro ⟨a, b, c, d, e⟩ s R; rw [run_iff]; unfold ChownIs chown; push []
/-- The int of a variable of the environment; 0 if it is missing or no int -/
def EnvIs (name : String) (s : U) (k : Int → U → Prop) (h : O → U → Prop) : Prop := let h := ExcAny W ["KeyError", "ValueError"] (fun _ s => k 0 s) h
  Go h (W.call "os.environ[_]" [W.str (cs name)]) s fun v s => Go h (W.num "int(_)" [v]) s k
/-- COLUMNS and LINES if both are over 0. Else the size of the terminal of `sys.__stdout__` is asked for, or the fallback if that fails, for each that is not; a zero of it is the field of the fallback. -/
def TerminalIs (fallback : Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let fallback := fallback.getD (W.tup [W.int 80, W.int 24])
  EnvIs W "COLUMNS" s (fun c s => EnvIs W "LINES" s (fun l s =>
    let last (c l : O) (s : U) : Prop := Go h (W.call "os.terminal_size(_)" [W.tup [c, l]]) s k
    let pick (n : Int) (size : O) (f : String) (i : Int) (s : U) (k : O → U → Prop) : Prop :=
      if n ≤ 0 then Go h (W.attr f size) s fun x s => Go h (W.truth x) s fun b s => if b = true then k x s else Go h (W.call "_[_]" [fallback, W.int i]) s k else k (W.int n) s
    let sized (size : O) (s : U) : Prop := pick c size "columns" 0 s fun c s => pick l size "lines" 1 s fun l s => last c l s
    if c ≤ 0 ∨ l ≤ 0 then
      let h := ExcAny W ["AttributeError", "ValueError", "OSError"] (fun _ s => Go h (W.call "os.terminal_size(_)" [fallback]) s sized) h
      Go h (W.call "sys.__stdout__" []) s fun f s => Go h (W.call "_.fileno()" [f]) s fun n s => Go h (W.call "os.get_terminal_size(_)" [n]) s sized
    else last (W.int c) (W.int l) s) h) h
theorem terminal_only : Only (fun a s R => TerminalIs W a s (Ret R) (Err R)) (getTerminalSize W) := by intro a s R; rw [run_iff]; unfold TerminalIs getTerminalSize EnvIs envInt orElse; push []
/-- The path exists, then the access, then that it is no directory: the first of the first two that is false, else a bool -/
def AccessIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "os.path.exists(_)" [a.1]) s fun x s => Go h (W.truth x) s fun b s => if b = false then k x s else Go h (W.call "os.access(_, _)" [a.1, a.2]) s fun x s => Go h (W.truth x) s fun b s => if b = false then k x s else
  Asks W h "os.path.isdir(_)" [a.1] s fun b s => k (W.bool (!b)) s
theorem access_only : Only (fun a s R => AccessIs W a s (Ret R) (Err R)) fun a => accessCheck W a.1 a.2 := by intro a s R; rw [run_iff]; unfold AccessIs accessCheck; push []
/-- True without X_OK in the mode, else what Windows says for the decoded command -/
def CurdirIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Asks W h "_ & _" [a.2, W.glob "os.X_OK"] s fun b s => if b = false then k (W.bool true) s else Go h (W.call "os.fsdecode(_)" [a.1]) s fun c s => Go h (W.call "_winapi.NeedCurrentDirectoryForExePath(_)" [c]) s k
theorem curdir_only : Only (fun a s R => CurdirIs W a s (Ret R) (Err R)) fun a => needsCurdir W a.1 a.2 := by intro a s R; rw [run_iff]; unfold CurdirIs needsCurdir; push []

/-- Only the directory of a command that has one. Else the path that is given, or PATH, or CS_PATH, or `os.defpath`; None for an empty one; it is cut at `os.pathsep`, as bytes for a command of bytes. On Windows the current
directory is put before it if that is wanted. -/
def DirsIs (bytes : Bool) (dir cmd mode path : O) (s : U) (k : Option (List O) → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.truth dir) s fun b s => if b = true then k (some [dir]) s else
  let cut (l : O) (s : U) : Prop := Go h (W.items l) s fun l s => Go h (W.test "sys.platform == 'win32'" []) s fun b s => if b = true then Asks W h "_win_path_needs_curdir(_, _)" [cmd, mode] s fun b s =>
      if b = true then Go h (W.call "os.curdir" []) s fun c s => if bytes = true then Go h (W.call "os.fsencode(_)" [c]) s fun c s => k (some (c :: l)) s else k (some (c :: l)) s else k (some l) s
    else k (some l) s
  let go (path : O) (s : U) : Prop := Go h (W.truth path) s fun b s => if b = false then k none s else
    if bytes = true then Go h (W.call "os.fsencode(_)" [path]) s fun p s => Go h (W.call "os.pathsep" []) s fun c s => Go h (W.call "os.fsencode(_)" [c]) s fun c s => Go h (W.call "_.split(_)" [p, c]) s cut
    else Go h (W.call "os.fsdecode(_)" [path]) s fun p s => Go h (W.call "os.pathsep" []) s fun c s => Go h (W.call "_.split(_)" [p, c]) s cut
  if W.isNone path = false then go path s else Go h (W.call "os.environ.get(_, _)" [W.str (cs "PATH"), W.none]) s fun p s => if W.isNone p = false then go p s else
  Go (ExcAny W ["AttributeError", "ValueError"] (fun _ s => Go h (W.call "os.defpath" []) s go) h) (W.call "os.confstr(_)" [W.str (cs "CS_PATH")]) s go
theorem dirs_is {b : Bool} {d c m p : O} {s : U} {k : Option (List O) → U → Prop} {h : O → U → Prop} : Tries (dirsOf W b d c m p s) k h ↔ DirsIs W b d c m p s k h := by
  unfold dirsOf DirsIs; cases b <;> push [Bool.false_eq_true, ite_false, ite_true]
/-- The extensions of a PATHEXT that are not empty, without the points at their ends, as bytes for a command of bytes -/
def ExtsIs (bytes : Bool) (src : O) (s : U) (k : List O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "os.pathsep" []) s fun c s => Go h (W.call "_.split(_)" [src, c]) s fun l s => Go h (W.items l) s fun l s =>
  Each (fun l e s k => Go h (W.truth e) s fun b s => if b = true then Go h (W.call "_.rstrip(_)" [e, W.str (cs ".")]) s fun e s => k (l ++ [e]) s else k l s) l [] s fun l s =>
  if bytes = true then Each (fun l e s k => Go h (W.call "os.fsencode(_)" [e]) s fun e s => k (l ++ [e]) s) l [] s k else k l s
theorem exts_is {b : Bool} {c : O} {s : U} {k : List O → U → Prop} {h : O → U → Prop} : Tries (extsOf W b c s) k h ↔ ExtsIs W b c s k h := by
  symm; unfold ExtsIs extsOf; push []; nx; nx; nx
  refine each_step (fun _ _ _ _ => by push []) fun _ _ => ?_
  split
  · each []
  · rfl
/-- The command with each extension; before them the command itself if the mode has no X_OK or the command ends with one of them, both in upper case -/
def WithIs (cmd mode : O) (l : List O) (s : U) (k : List O → U → Prop) (h : O → U → Prop) : Prop :=
  Each (fun l e s k => Go h (W.call "_ + _" [cmd, e]) s fun e s => k (l ++ [e]) s) l [] s fun files s => Go h (W.call "_.upper()" [cmd]) s fun norm s =>
  Asks W h "_ & _" [mode, W.glob "os.X_OK"] s fun b s => if b = false then k (cmd :: files) s else
  Seek (fun (_ : Unit) e s k => Go h (W.call "_.upper()" [e]) s fun e s => Asks W h "_.endswith(_)" [norm, e] s fun b s => if b = true then k (.inr ()) s else k (.inl ()) s) l () s fun r s =>
  match r with | some () => k (cmd :: files) s | none => k files s
theorem with_is {c m : O} {l : List O} {s : U} {k : List O → U → Prop} {h : O → U → Prop} : Tries (withExts W c m l s) k h ↔ WithIs W c m l s k h := by
  symm; unfold WithIs withExts; push []
  refine each_step (fun _ _ _ _ => by push []) fun _ _ => ?_
  nx; nx; nx; split
  · rfl
  · refine seek_step (fun _ _ _ _ => by push []) fun r _ => ?_
    cases r <;> push []
/-- The command itself; on Windows with the extensions of PATHEXT, or of the default for an empty one -/
def FilesIs (bytes : Bool) (cmd mode : O) (s : U) (k : List O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.test "sys.platform == 'win32'" []) s fun b s => if b = false then k [cmd] s else
  let go (src : O) (s : U) : Prop := ExtsIs W bytes src s (fun l s => WithIs W cmd mode l s k h) h
  Go h (W.call "os.getenv(_)" [W.str (cs "PATHEXT")]) s fun src s => Go h (W.truth src) s fun b s => if b = true then go src s else Go h (W.call "_WIN_DEFAULT_PATHEXT" []) s go
theorem files_is {b : Bool} {c m : O} {s : U} {k : List O → U → Prop} {h : O → U → Prop} : Tries (filesOf W b c m s) k h ↔ FilesIs W b c m s k h := by
  unfold filesOf FilesIs; push [exts_is, with_is]
/-- A directory whose normal case is among those seen is passed over. Else each name is joined to it, in order, and the first path that passes `_access_check` is the end. -/
def SearchStep (mode : O) (files : List O) (h : O → U → Prop) (seen : List O) (dir : O) (s : U) (k : List O ⊕ O → U → Prop) : Prop :=
  Go h (W.call "os.path.normcase(_)" [dir]) s fun norm s => if seen.any (W.same norm) = true then k (.inl seen) s else
  Seek (fun (_ : Unit) f s k => Go h (W.call "os.path.join(_, _)" [dir, f]) s fun name s => Asks W h "_access_check(_, _)" [name, mode] s fun b s => if b = true then k (.inr name) s else k (.inl ()) s) files () s fun r s =>
  match r with | some name => k (.inr name) s | none => k (.inl (norm :: seen)) s
theorem search_is {m : O} {f : List O} {h : O → U → Prop} (l : List O) (d : O) (s : U) (k : List O ⊕ O → U → Prop) : SearchStep W m f h l d s k ↔ Tries (search W m f l d s) k h := by
  unfold SearchStep search; push []; nx; split
  · rfl
  · refine seek_step (fun _ _ _ _ => by push []) fun r _ => ?_
    cases r <;> push []
/-- The directories and the names as above; the first that is found, or None -/
def WhichIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (cmd, mode, path) := a
  Go h (W.test "isinstance(_, bytes)" [cmd]) s fun b s => Go h (W.call "os.path.split(_)" [cmd]) s fun x s => Go h (W.pair x) s fun x s => DirsIs W b x.1 x.2 mode path s (fun d s => match d with
    | none => k W.none s
    | some dirs => FilesIs W b x.2 mode s (fun files s => Seek (SearchStep W mode files h) dirs [] s fun r s => k (r.getD W.none) s) h) h
theorem which_only : Only (fun a s R => WhichIs W a s (Ret R) (Err R)) fun a => which W a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold WhichIs which; push [← dirs_is]; nx; nx; nx; nx; split
  · push []
  · push [← files_is]; nx; exact seek_iff (fun l d s k => search_is W l d s k) _ _ _ _
/-- `ExecError` warns, to be removed in 3.16, and is RuntimeError; any other name is an AttributeError with its repr. -/
def GetattrIs (name : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.test "_ == _" [name, W.str (cs "ExecError")]) s fun b s => if b = true then Do W h "import warnings" [] s fun s => Go h (W.call "warnings._DEPRECATED_MSG" []) s fun m s => Go h (W.text m) s fun m s =>
    Do W h "warnings._deprecated(_, _, remove=_)" [W.str (cs "shutil.ExecError"), W.str (m ++ cs "; it isn't raised by any shutil function."), W.tup [W.int 3, W.int 16]] s (k (W.glob "RuntimeError"))
  else Go h (W.repr name) s fun t s => Fail W h "AttributeError" (cs "module 'shutil' has no attribute " ++ t) s
theorem getattr_only : Only (fun a s R => GetattrIs W a s (Ret R) (Err R)) (moduleGetattr W) := by intro a s R; rw [run_iff]; unfold GetattrIs moduleGetattr; push []
end
end PyLean.TextLibs.Sh
