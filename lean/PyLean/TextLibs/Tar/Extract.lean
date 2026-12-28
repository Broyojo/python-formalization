import PyLean.TextLibs.Tar.Write
import PyLean.TextLibs.ReApi

/-!
What is taken out of an archive (Lib/tarfile.py:2467-2927), and `main` (:3150-3246).
-/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Zm (leT Decl)

/-- A filter: one of the three of tarfile, or any other object `G` -/
inductive Flt (G : Type) where
  | trusted
  | tar
  | data
  | given (g : G)
  deriving DecidableEq
/-- The argument `filter`: None; a str; another object that can be called; one that cannot, with its repr, and the exception of a lookup with it in a dictionary, if its hash raises -/
inductive FArg (G : Type) where
  | none_
  | text (n : T)
  | call (g : G)
  | other (repr : T) (lookup : Option PyExc)
  deriving DecidableEq
/-- What `self.extraction_filter` gives: None, a str, or another object -/
inductive XArg (G : Type) where
  | none_
  | text (n : T)
  | obj (g : G)
  deriving DecidableEq
/-- What extraction needs of the outside. `call` is a filter that was given; it may do anything to the archive too. `osInfo` is of an OSError `str(e.strerror)`, and the repr of its filename unless that is None; `reprE` is `repr` of an exception. `grnam` is `grp.getgrnam(_)[2]`, `pwnam` is `pwd.getpwnam(_)[2]`. The flags are `hasattr(os, _)`; `nt` is `os.name == "nt"`. `buffered` is `io.BufferedReader.__init__`. -/
structure ExW (U F E G : Type) extends AddW U F E where
  call : G → Mem → T → AM U F (Option Mem)
  osInfo : PyExc → T × Option T
  reprE : PyExc → T
  isStream : F → Bool
  buffered : Fif F T → M U Unit
  exists_ : T → M U Bool
  lexists : T → M U Bool
  isdirP : T → M U Bool
  realpath : T → M U T
  makedirs : T → M U Unit
  mkdir : T → Option Int → M U Unit
  unlink : T → M U Unit
  symlink : T → T → M U Unit
  link : T → T → M U Unit
  mkfifo : T → M U Unit
  mknod : T → Int → Int → M U Unit
  makedev : Int → Int → M U Int
  truncate : F → M U Unit
  geteuid : M U Int
  grnam : T → M U Int
  pwnam : T → M U Int
  lchown : T → Int → Int → M U Unit
  chown : T → Int → Int → M U Unit
  chmod : T → Int → M U Unit
  utime : T → Num → M U Unit
  nt : Bool
  hasMkfifo : Bool
  hasMknod : Bool
  hasMakedev : Bool
  hasGeteuid : Bool
  hasLchown : Bool
  hasUtime : Bool

def exErr (m : String) : PyExc := .named "ExtractError" m
def filterErrs : List String := ["FilterError", "AbsolutePathError", "OutsideDestinationError", "SpecialFileError", "AbsoluteLinkError", "LinkOutsideDestinationError", "LinkFallbackError"]
/-- `isinstance(e, FilterError)`, `isinstance(e, ExtractError)` -/
def isFilterE (e : PyExc) : Bool := decide (e.className ∈ filterErrs)
def isExtractE (e : PyExc) : Bool := decide (e.className = "ExtractError")
/-- SUPPORTED_TYPES (:112-116) -/
def supported : List B := [[48], [0], [49], [50], [53], [54], [55], [51], [52], [76], [75], [83]]

section
variable {U F E G : Type} (W : ExW U F E G)
/-- `_get_filter_function(filter)` (:2467-2483); `xf` is `self.extraction_filter`. It uses nothing else of the archive. -/
def getFilter (xf : XArg G) (a : FArg G) : Py (Flt G) := match a with
  | .none_ => match xf with
    | .none_ => .ok .data
    | .text _ => .error (.typeError "String names are not supported for TarFile.extraction_filter. Use a function such as tarfile.data_filter directly.")
    | .obj g => .ok (.given g)
  | .call g => .ok (.given g)
  | .text n => if n = cs "fully_trusted" then .ok .trusted else if n = cs "tar" then .ok .tar else if n = cs "data" then .ok .data else .error (notFound (UnicodeObj.unicodeRepr n))
  | .other r none => .error (notFound r)
  | .other r (some e) => .error (if e.className = "KeyError" then notFound r else e)
where notFound (r : T) : PyExc := .valueError (Zf.str (cs "filter " ++ r ++ cs " not found"))
/-- `filter_function(member, path)`: one of tarfile gives the member itself, or a copy, which is a new object. -/
def runFilter (f : Flt G) (m : Mem) (path : T) : AM U F (Option Mem) := match f with
  | .trusted => return some m
  | .given g => W.call g m path
  | .tar => named (tarFilter W.paths m.ti path)
  | .data => named (dataFilter W.paths m.ti path)
where named (x : M U (Bool × TI Nat)) : AM U F (Option Mem) := do
  let (same, t) ← low x
  if same = true then return some m else return some (← copyOf t)
/-- `_handle_nonfatal_error(e)` (:2629-2634) while `e` is handled -/
def nonfatal (e : PyExc) : AM U F Unit := do
  if (← self_).errorlevel > 1 then raise e else dbg W.toFileW 1 (cs "tarfile: " ++ cs e.message)
/-- `_handle_fatal_error(e)` (:2636-2646) while `e` is handled -/
def fatal (e : PyExc) : AM U F Unit := do
  if (← self_).errorlevel > 0 then raise e
  else if W.isA "OSError" e = true then
    match (W.osInfo e).2 with
    | none => dbg W.toFileW 1 (cs "tarfile: " ++ (W.osInfo e).1)
    | some n => dbg W.toFileW 1 (cs "tarfile: " ++ (W.osInfo e).1 ++ [32] ++ n)
  else dbg W.toFileW 1 (cs "tarfile: " ++ cs e.className ++ [32] ++ cs e.message)
/-- `_log_no_directory_fixup(member, reason)` (:2554-2556) -/
def noFixup (name reason : T) : AM U F Unit := dbg W.toFileW 2 (cs "tarfile: Not fixing up directory " ++ UnicodeObj.unicodeRepr name ++ cs " (" ++ reason ++ cs ")")

/-! ### The methods that make files -/

/-- `with bltn_open(target, "wb") as f: body f` -/
def withNew (target : T) (body : F → AM U F Unit) : AM U F Unit := do
  let f ← low (W.openF target (cs "wb"))
  finallyX (body f) (low (W.close f))
/-- `makedir` (:2736-2749) -/
def makedir (t : TI Nat) (target : T) : AM U F Unit :=
  catch_ (W.isA "FileExistsError") (low (W.mkdir target (if t.mode = none then none else some 0o700))) fun e => do
    if (← low (W.isdirP target)) = false then raise e
/-- `makefile` (:2751-2765) -/
def makefile (t : TI Nat) (target : T) : AM U F Unit := do
  let s ← self_
  low (W.seek s.fileobj t.offsetData)
  withNew W target fun f =>
    let copy := fun (n : Int) => low (copyfileobj (pair W.toFileW s.fileobj f) readErr (some n) s.copybufsize)
    match t.sparse with
    | some l => do
      eachIn (fun (p : Int × Int) _ => do low (W.seek f p.1); copy p.2) l ()
      low (W.seek f t.size)
      low (W.truncate f)
    | none => copy t.size
/-- `makeunknown` (:2767-2773) -/
def makeunknown (t : TI Nat) (target : T) : AM U F Unit := do
  makefile W t target
  dbg W.toFileW 1 (cs "tarfile: Unknown file type " ++ PyLean.TextLibs.Re.bytesRepr t.type ++ cs ", extracted as regular file.")
/-- `makefifo` (:2775-2781) -/
def makefifo (target : T) : M U Unit := if W.hasMkfifo = true then W.mkfifo target else raise (exErr "fifo not supported by system")
/-- `makedev` (:2783-2799) -/
def makedevice (t : TI Nat) (target : T) : M U Unit :=
  if W.hasMknod = false ∨ W.hasMakedev = false then raise (exErr "special devices not supported by system") else do
  let mode := t.mode.getD 0o600
  let mode := if isblk t = true then Zf.orI mode 0o060000 else Zf.orI mode 0o020000
  W.mknod target mode (← W.makedev t.devmajor t.devminor)
/-- The id of a name, if there is one: `try: ... except KeyError: pass` -/
def idOf (has : Bool) (ask : T → M U Int) (name : Option T) (old : Option Int) : M U (Option Int) := match name with
  | some (c :: r) => if has = true then catch_ (W.isA "KeyError") (do return some (← ask (c :: r))) fun _ => return old else return old
  | _ => return old
/-- `chown` (:2872-2904) -/
def chown (t : TI Nat) (target : T) (numeric : Bool) : M U Unit := do
  let root ← if W.hasGeteuid = true then (do return decide ((← W.geteuid) = 0)) else pure false
  if root = true then do
    let g ← if numeric = false then idOf W W.hasGrp W.grnam t.gname t.gid else pure t.gid
    let u ← if numeric = false then idOf W W.hasPwd W.pwnam t.uname t.uid else pure t.uid
    catch_ (fun e => W.isA "OSError" e || W.isA "OverflowError" e) (if issym t = true ∧ W.hasLchown = true then W.lchown target (u.getD (-1)) (g.getD (-1)) else W.chown target (u.getD (-1)) (g.getD (-1))) fun _ => raise (exErr "could not change owner")
  else pure ()
/-- `chmod` (:2906-2914) -/
def chmod (t : TI Nat) (target : T) : M U Unit := match t.mode with
  | none => return ()
  | some m => catch_ (W.isA "OSError") (W.chmod target m) fun _ => raise (exErr "could not change mode")
/-- `utime` (:2916-2927) -/
def utime (t : TI Nat) (target : T) : M U Unit :=
  if t.mtime = .none then return () else if W.hasUtime = false then return () else catch_ (W.isA "OSError") (W.utime target t.mtime) fun _ => raise (exErr "could not change modification time")

/-! ### Links, and one member -/

/-- `except symlink_exception` -/
def linkE (e : PyExc) : Bool := W.isA "AttributeError" e || W.isA "NotImplementedError" e || W.isA "OSError" e
/-- The first `try` of `makelink_with_filter` (:2814-2840): true if the link is made -/
def tryLink (t : TI Nat) (target : T) : M U Bool :=
  if issym t = true then do
    if (← W.lexists target) = true then W.unlink target
    W.symlink (if W.nt = true then t.linkname.map fun c => if c = 47 then W.paths.sep else c else t.linkname) target
    return true
  else match t.linkTarget with
    | none => raise (.named "AttributeError" "'TarInfo' object has no attribute '_link_target'")
    | some l => do
      if (← W.exists_ l) = true then do
        if (← W.lexists target) = true then W.unlink target
        W.link (← W.realpath l) target
        return true
      else return false
/-- :2851-2870: the member that the link means, instead of the link -/
def fallback (again : Mem → AM U F Unit) (t : TI Nat) (m : Mem) (filter : Option (Flt G)) (root : Option T) : AM U F Unit := match filter with
  | none => again m
  | some f => match root with
    | none => raise (exErr "makelink_with_filter: if filter_function is not None, extraction_root must also not be None")
    | some root => do
      let x ← catch_ (fun e => isFilterE e || W.isA "OSError" e || isExtractE e) (do
        let c ← copyOf { m.ti with name := t.name }
        match ← runFilter W f c root with
        | none => return none
        | some _ => runFilter W f m root) fun _ => raise (fexc (fallbackErr t t.name m.ti.name))
      match x with
      | none => return ()
      | some m => again m
/-- `makelink_with_filter` (:2804-2870); `again` is `_extract_member(filtered, targetpath, filter_function=..., extraction_root=...)`. -/
def makelinkWith (n : Nat) (again : Mem → AM U F Unit) (m0 : Mem) (target : T) (filter : Option (Flt G)) (root : Option T) : AM U F Unit := do
  let r : Bool × Bool ← catch_ (linkE W) (do return (← low (tryLink W m0.ti target), false)) fun _ => return (false, true)
  if r.1 = true then return () else do
    let m ← catch_ (W.isA "KeyError") (linkTarget W.toWalkW n m0) fun e => raise (if r.2 = true then exErr "unable to resolve link inside archive" else e)
    fallback W again m0.ti m filter root
/-- :2696-2700 -/
def makeUpper (target : T) : M U Unit := do
  let upper ← W.paths.dirname target
  if upper ≠ [] then do
    if (← W.exists_ upper) = false then W.makedirs upper
/-- :2707-2723 -/
def makeOne (n : Nat) (again : Mem → AM U F Unit) (m0 : Mem) (target : T) (filter : Option (Flt G)) (root : Option T) : AM U F Unit :=
  let t := m0.ti
  if isreg t = true then makefile W t target
  else if isdir t = true then makedir W t target
  else if isfifo t = true then low (makefifo W target)
  else if ischr t = true ∨ isblk t = true then low (makedevice W t target)
  else if islnk t = true ∨ issym t = true then makelinkWith W n again m0 target filter root
  else if t.type ∉ supported then makeunknown W t target
  else makefile W t target
/-- :2725-2729 -/
def setAll (t : TI Nat) (target : T) (numeric : Bool) : M U Unit := do
  chown W t target numeric
  if issym t = false then do
    chmod W t target
    utime W t target
/-- The `_extract_member` of one member (:2680-2729); `again` are the calls inside it. -/
def memberOnce (n : Nat) (again : Mem → T → Option (Flt G) → Option T → AM U F Unit) (m0 : Mem) (target : T) (setAttrs numeric : Bool) (filter : Option (Flt G)) (root : Option T) : AM U F Unit := do
  let t := m0.ti
  let target := (rstrip [47] target).map fun c => if c = 47 then W.paths.sep else c
  low (makeUpper W target)
  dbg W.toFileW 1 (if islnk t = true ∨ issym t = true then t.name ++ cs " -> " ++ t.linkname else t.name)
  makeOne W n (fun m => again m target filter root) m0 target filter root
  if setAttrs = true then low (setAll W t target numeric)
/-- `_extract_member`, at most so many links deep -/
def extractMember (n : Nat) : Nat → Mem → T → Bool → Bool → Option (Flt G) → Option T → AM U F Unit
  | 0 => fun _ _ _ _ _ _ => raise .modelFuel
  | k + 1 => memberOnce W n fun m target filter root => extractMember n k m target true false filter root
/-- `makelink` (:2801-2802) -/
def makelink (n k : Nat) (t : Mem) (target : T) : AM U F Unit := makelinkWith W n (fun m => extractMember W n k m target true false none none) t target none none
/-- A name is looked up; a member is taken as it is. -/
def memberOf (n : Nat) (member : T ⊕ Mem) : AM U F Mem := match member with | .inl name => getmember W.toWalkW n name | .inr m => pure m
/-- :2592-2598 -/
def tryFilter (f : Flt G) (m : Mem) (path : T) : AM U F (Option Mem) := tryX (runFilter W f m path) fun e =>
  if (W.isA "OSError" e || W.isA "UnicodeEncodeError" e || isFilterE e) = true then some (do fatal W e; return none)
  else if isExtractE e = true then some (do nonfatal W e; return none) else none
/-- `_get_extract_tarinfo(member, filter_function, path)` (:2579-2607), `none` for the pair of None -/
def getExtract (n : Nat) (member : T ⊕ Mem) (f : Flt G) (path : T) : AM U F (Option (Mem × Mem)) := do
  let m ← memberOf W n member
  match ← tryFilter W f m path with
  | none => do
    dbg W.toFileW 2 (cs "tarfile: Excluded " ++ UnicodeObj.unicodeRepr m.ti.name)
    return none
  | some r =>
    if islnk r.ti = true then do
      let r ← copyOf r.ti
      let l ← low (W.paths.join path [r.ti.linkname])
      return some (⟨r.id, { r.ti with linkTarget := some l }⟩, m)
    else return some (r, m)
/-- `_extract_one(tarinfo, path, set_attrs, numeric_owner, filter_function)` (:2609-2627) -/
def extractOne (n k : Nat) (t : Mem) (path : T) (setAttrs numeric : Bool) (f : Option (Flt G)) : AM U F Unit := do
  check (some (cs "r"))
  tryX (do extractMember W n k t (← low (W.paths.join path [t.ti.name])) setAttrs numeric f (some path)) fun e =>
    if (W.isA "OSError" e || W.isA "UnicodeEncodeError" e) = true then some (fatal W e) else if isExtractE e = true then some (nonfatal W e) else none
/-- `extract(member, path, set_attrs, numeric_owner=numeric, filter=a)` (:2558-2577) -/
def extract (n k : Nat) (xf : XArg G) (member : T ⊕ Mem) (path : T) (setAttrs numeric : Bool) (a : FArg G) : AM U F Unit := do
  let f ← lift (getFilter xf a)
  match ← getExtract W n member f path with
  | none => return ()
  | some (t, _) => extractOne W n k t path setAttrs numeric (some f)
/-- :2537-2550: the directory, as the filter gives it -/
def fixDir (t : TI Nat) (path : T) (numeric : Bool) : AM U F Unit := do
  let p ← low (W.paths.join path [t.name])
  match ← catch_ (W.isA "FileNotFoundError") (do return some (← low (W.lstat p))) fun _ => return none with
  | none => noFixup W t.name (cs "missing")
  | some st =>
    if fileType st.mode ≠ 4 then noFixup W t.name (cs "not a directory") else do
      low (chown W t p numeric)
      low (utime W t p)
      low (chmod W t p)
/-- A directory after all members (:2524-2552) -/
def fixup (f : Flt G) (path : T) (numeric : Bool) (d : Mem) : AM U F Unit :=
  catch_ isExtractE (do
    match ← catch_ (fun e => isFilterE e || W.isA "OSError" e || isExtractE e) (do return Sum.inl (← runFilter W f d path)) fun e => return Sum.inr (W.reprE e) with
    | .inr reason => noFixup W d.ti.name reason
    | .inl none => noFixup W d.ti.name (cs "excluded by filter")
    | .inl (some t) => fixDir W t.ti path numeric) (nonfatal W)
/-- `directories.sort(key=lambda a: a.name, reverse=True)`: the last name first; those with the same name stay in their order. -/
def insertD (x : Mem) : List Mem → List Mem
  | [] => [x]
  | y :: r => if leT y.ti.name x.ti.name = true then x :: y :: r else y :: insertD x r
def sortD (l : List Mem) : List Mem := l.foldr insertD []
/-- One pass of the first loop of `extractall` (:2502-2517) -/
def extractPass (n k : Nat) (f : Flt G) (path : T) (numeric : Bool) (m : T ⊕ Mem) (dirs : List Mem) : AM U F (List Mem) := do
  match ← getExtract W n m f path with
  | none => return dirs
  | some (t, m) => do
    extractOne W n k t path (!isdir t.ti) numeric (some f)
    return if isdir t.ti = true then dirs ++ [m] else dirs
/-- `extractall(path, members, numeric_owner=numeric, filter=a)` (:2485-2552) -/
def extractall (n k : Nat) (xf : XArg G) (path : T) (members : Option (List (T ⊕ Mem))) (numeric : Bool) (a : FArg G) : AM U F Unit := do
  let f ← lift (getFilter xf a)
  let dirs ← eachOf W.toWalkW n .inr members (extractPass W n k f path numeric) []
  eachIn (fun d _ => fixup W f path numeric d) (sortD dirs) ()
/-- `extractfile(member)` (:2648-2678): `none` is None; else the member whose data the new file object reads. The class is ExFileObject; `n` is a bound for the links. -/
def extractfile (n : Nat) : Nat → T ⊕ Mem → AM U F (Option Mem)
  | 0, _ => raise .modelFuel
  | k + 1, member => do
    check (some (cs "r"))
    let m ← memberOf W n member
    let s ← self_
    if isreg m.ti = true ∨ m.ti.type ∉ supported then do
      low (exInit W.buffered s.fileobj m.ti.offsetData m.ti.size m.ti.name m.ti.sparse)
      return some m
    else if islnk m.ti = true ∨ issym m.ti = true then
      if W.isStream s.fileobj = true then raise (.named "StreamError" "cannot extract (sym)link as file object")
      else do extractfile n k (.inr (← linkTarget W.toWalkW n m))
    else return none
end

/-! ### `main` -/

/-- What `parser.parse_args()` gives -/
structure Args' where
  verbose : Bool := false
  filter : Option T := none
  list : Option T := none
  extract : Option (List T) := none
  create : Option (List T) := none
  test : Option T := none
  deriving DecidableEq
/-- What `main` needs: argparse with the description and the declared options, `parser.exit` (which prints the text), `parser.format_help`, `print` to stdout and stderr; `splitext(_)[1]`; and of this module `is_tarfile`, `TarFile.open` (also under the name `open`), and the methods of the archive `H` that it gives. `leave` is `__exit__`, with whether there is no exception; `members` is the repr of the list. -/
structure MainW (U H : Type) where
  parse : T → List Decl → M U Args'
  bye : Int → T → M U Unit
  help : M U T
  say : T → M U Unit
  sayErr : T → M U Unit
  ext : T → M U T
  isTar : T → M U Bool
  opened : T → T → M U H
  /-- `__enter__` gives an object, to which the name of `as` is bound; `__exit__` is that of the first one -/
  enter : H → M U H
  leave : H → Bool → M U Unit
  members : H → M U T
  list : H → Bool → M U Unit
  extractall : H → T → Option T → M U Unit
  add : H → T → M U Unit
/-- The calls of `add_argument`; `choices=_NAMED_FILTERS` of --filter is in its metavar here. -/
def tarDecls : List Decl := [
  ⟨[cs "-v", cs "--verbose"], none, [], cs "Verbose output", false⟩,
  ⟨[cs "--filter"], none, [cs "<filtername>", cs "fully_trusted", cs "tar", cs "data"], cs "Filter for extraction", false⟩,
  ⟨[cs "-l", cs "--list"], none, [cs "<tarfile>"], cs "Show listing of a tarfile", true⟩,
  ⟨[cs "-e", cs "--extract"], some (cs "+"), [cs "<tarfile>", cs "<output_dir>"], cs "Extract tarfile into target dir", true⟩,
  ⟨[cs "-c", cs "--create"], some (cs "+"), [cs "<name>", cs "<file>"], cs "Create tarfile from sources", true⟩,
  ⟨[cs "-t", cs "--test"], none, [cs "<tarfile>"], cs "Test if a tarfile is valid", true⟩]
def tarDescription : T := cs "A simple command-line interface for tarfile module."
section
variable {U H : Type} (V : MainW U H)
/-- `parser.exit(status, message)` -/
def quit (status : Int) (t : T) : M U Unit := do V.bye status t; raise (.named "SystemExit" (toString status))
def withTar (name mode : T) (body : H → M U Unit) : M U Unit := do
  let h ← V.opened name mode
  let x ← V.enter h
  match ← tryX (do body x; return none) fun e => some (return some e) with
  | none => V.leave h true
  | some e => do V.leave h false; raise e
def isNot (src : T) : T := UnicodeObj.unicodeRepr src ++ cs " is not a tar archive.\n"
/-- The keys and values of `compressions` (:3222-3237) -/
def compressions : List (T × T) := [(cs ".gz", cs "gz"), (cs ".tgz", cs "gz"), (cs ".xz", cs "xz"), (cs ".txz", cs "xz"), (cs ".bz2", cs "bz2"), (cs ".tbz", cs "bz2"), (cs ".tbz2", cs "bz2"), (cs ".tb2", cs "bz2"), (cs ".zst", cs "zst"), (cs ".tzst", cs "zst")]
/-- :3238 -/
def modeOf (ext : T) : T := match get compressions ext with | some c => cs "w:" ++ c | none => cs "w"
def addAll (h : H) : List T → M U Unit
  | [] => return ()
  | f :: l => do V.add h f; addAll h l
/-- :3206-3217 for a source and a directory -/
def unpack (verbose : Bool) (filter : Option T) (src dir : T) : M U Unit := do
  if (← V.isTar src) = true then do
    withTar V src (cs "r:*") fun h => V.extractall h dir filter
    if verbose = true then V.say (if dir = cs "." then UnicodeObj.unicodeRepr src ++ cs " file is extracted." else UnicodeObj.unicodeRepr src ++ cs " file is extracted into " ++ UnicodeObj.unicodeRepr dir ++ cs " directory.")
  else quit V 1 (isNot src)
/-- `main()` (:3150-3246) -/
def main : M U Unit := do
  let a ← V.parse tarDescription tarDecls
  if (a.filter.getD []) ≠ [] ∧ a.extract = none then quit V 1 (cs "--filter is only valid for extraction\n")
  match a.test, a.list, a.extract, a.create with
  | some src, _, _, _ => do
    if (← V.isTar src) = true then do
      withTar V src (cs "r") fun h => do
        let _ ← V.members h
        V.sayErr (← V.members h)
      if a.verbose = true then V.say (UnicodeObj.unicodeRepr src ++ cs " is a tar archive.")
    else quit V 1 (isNot src)
  | none, some src, _, _ => do
    if (← V.isTar src) = true then withTar V src (cs "r:*") fun h => V.list h a.verbose
    else quit V 1 (isNot src)
  | none, none, some l, _ => match l with
    | [src] => unpack V a.verbose a.filter src (cs ".")
    | [src, dir] => unpack V a.verbose a.filter src dir
    | _ => do quit V 1 (← V.help)
  | none, none, none, some l => match l with
    | [] => raise (.indexError "pop from empty list")
    | name :: files => do
      let mode := modeOf (← V.ext name)
      withTar V name mode fun h => addAll V h files
      if a.verbose = true then V.say (UnicodeObj.unicodeRepr name ++ cs " file created.")
  | none, none, none, none => return ()
end
end PyLean.TextLibs.Taf
