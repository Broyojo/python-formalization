import PyLean.TextLibs.Sh.Base

/-! Bodies of Lib/shutil.py:967-1663, CPython 3.15.2: archives, owners, the terminal and `which` -/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- `_get_gid(name)`, :967-983, and `_get_uid(name)`, :985-1001 -/
def getId (imp fn : String) (name : O) : M U O O := do
  if W.isNone name = true then return W.none else
  if (← tryX (do do_ W imp []; return true) (on W "ImportError" fun _ => return false)) = false then return W.none else
  let r ← tryX (W.call fn [name]) (on W "KeyError" fun _ => return W.none)
  if W.isNone r = false then W.call "_[_]" [r, W.int 2] else return W.none
def getGid (name : O) : M U O O := getId W "from grp import getgrnam" "getgrnam(_)" name
def getUid (name : O) : M U O O := getId W "from pwd import getpwnam" "getpwnam(_)" name

/-- `logger.info(a, ...)` if there is a logger -/
def info (call : String) (logger : O) (a : List O) : M U O Unit := if W.isNone logger = false then do_ W call (logger :: a) else return ()
/-- `if dir and not os.path.exists(dir)`: it is made. -/
def makeDir (dir logger dry : O) : M U O Unit := do
  if (← (do if (← W.truth dir) = true then return !(← asks W "os.path.exists(_)" [dir]) else return false)) = true then
    info W "_.info(_, _)" logger [W.str (cs "creating %s"), dir]
    if (← W.truth dry) = true then return () else do_ W "os.makedirs(_)" [dir]
  else return ()
/-- `_X_SUPPORTED and compress == name` -/
def isFormat (compress : O) (flag name : String) : M U O Bool := do if (← W.test flag []) = true then W.test "_ == _" [compress, W.str (cs name)] else return false
/-- The compression of `tarfile` for a name, :1019-1031 -/
def tarMode (compress : O) : M U O T := do
  if W.isNone compress = true then return [] else
  if (← isFormat W compress "_ZLIB_SUPPORTED" "gzip") = true then return cs "gz" else
  if (← isFormat W compress "_BZ2_SUPPORTED" "bzip2") = true then return cs "bz2" else
  if (← isFormat W compress "_LZMA_SUPPORTED" "xz") = true then return cs "xz" else
  if (← isFormat W compress "_ZSTD_SUPPORTED" "zst") = true then return cs "zst" else
  fail W "ValueError" (cs "bad value for 'compress', or compression format not supported : " ++ (← W.text compress))
/-- The filter that `_make_tarball` makes, :1052-1059 -/
def setOwner (gid group owner uid tarinfo : O) : M U O O := do
  if W.isNone gid = false then
    W.setattr "gid" tarinfo gid
    W.setattr "gname" tarinfo group
  if W.isNone uid = false then
    W.setattr "uid" tarinfo uid
    W.setattr "uname" tarinfo owner
  return tarinfo
/-- `_make_tarball(base_name, base_dir, compress, verbose, dry_run, owner, group, logger, root_dir)`, :1003-1073 -/
def makeTarball (base dir compress dry owner group logger root : O) : M U O O := do
  let mode ← tarMode W compress
  do_ W "import tarfile" []
  let ext := if (← W.truth compress) = true then cs "." ++ mode else []
  let name ← W.call "_ + _" [← W.call "_ + _" [base, W.str (cs ".tar")], W.str ext]
  makeDir W (← W.call "os.path.dirname(_)" [name]) logger dry
  info W "_.info(_)" logger [W.str (cs "Creating tar archive")]
  let uid ← W.call "_get_uid(_)" [owner]
  let gid ← W.call "_get_gid(_)" [group]
  if (← W.truth dry) = true then pure () else
    let tar ← W.call "tarfile.open(_, _)" [name, W.str (cs "w|" ++ mode)]
    let top ← (do if W.isNone root = false then W.call "os.path.join(_, _)" [root, dir] else return dir)
    finallyX (do_ W "_.add(_, _, filter=_)" [tar, top, dir, W.clo "_set_uid_gid" [gid, group, owner, uid]]) (do_ W "_.close()" [tar])
  if W.isNone root = false then W.call "os.path.abspath(_)" [name] else return name

/-- `zf.write(path, arcname)` and the line of the log -/
def zipAdd (zf logger path arc : O) : M U O Unit := do
  do_ W "_.write(_, _)" [zf, path, arc]
  info W "_.info(_, _)" logger [W.str (cs "adding '%s'"), path]
/-- A directory of the walk, :1108-1126 -/
def zipNames (zf logger path dirs files arc : O) : M U O Unit := do
  let arc ← W.call "os.path.normpath(_)" [arc]
  eachX (fun (_ : Unit) name => do
    let p ← W.call "os.path.join(_, _)" [path, name]
    zipAdd W zf logger p (← W.call "os.path.join(_, _)" [arc, name])) (← W.items (← W.call "sorted(_)" [dirs])) ()
  eachX (fun (_ : Unit) name => do
    let p ← W.call "os.path.normpath(_)" [← W.call "os.path.join(_, _)" [path, name]]
    if (← asks W "os.path.isfile(_)" [p]) = true then zipAdd W zf logger p (← W.call "os.path.join(_, _)" [arc, name]) else return ()) (← W.items files) ()
def zipDir (zf logger root : O) (_ : Unit) (x : O) : M U O Unit := do
  let (path, dirs, files) ← W.triple x
  zipNames W zf logger path dirs files (← (do if W.isNone root = false then W.call "os.path.relpath(_, _)" [path, root] else return path))
/-- `_make_zipfile(base_name, base_dir, verbose, dry_run, logger, owner, group, root_dir)`, :1075-1130 -/
def makeZipfile (n : Nat) (base dir dry logger root : O) : M U O O := do
  do_ W "import zipfile" []
  let name ← W.call "_ + _" [base, W.str (cs ".zip")]
  makeDir W (← W.call "os.path.dirname(_)" [base]) logger dry
  info W "_.info(_, _, _)" logger [W.str (cs "creating '%s' and adding '%s' to it"), name, dir]
  if (← W.truth dry) = true then pure () else
    withX W (← W.call "zipfile.ZipFile(_, _, compression=_)" [name, W.str (cs "w"), W.glob "zipfile.ZIP_DEFLATED"]) fun zf => do
      let arc ← W.call "os.path.normpath(_)" [dir]
      let top ← (do if W.isNone root = false then W.call "os.path.join(_, _)" [root, dir] else return dir)
      let top ← W.call "os.path.normpath(_)" [top]
      if (← W.test "_ != _" [arc, ← W.call "os.curdir" []]) = true then zipAdd W zf logger top arc else pure ()
      forX W (zipDir W zf logger root) (← W.call "os.walk(_)" [top]) n ()
  if W.isNone root = false then W.call "os.path.abspath(_)" [name] else return name

/-- A list of tuples in the order of their names, which are different texts; `key` gives the text -/
def insertBy (key : O → T) (x : O × O) : List (O × O) → List (O × O)
  | [] => [x]
  | y :: r => if key x.1 < key y.1 then x :: y :: r else y :: insertBy key x r
def sortBy (key : O → T) (l : List (O × O)) : List (O × O) := l.foldl (fun r x => insertBy key x r) []
/-- `[(name, registry[2]) ...]`, sorted, :1161-1169, and `[(name, info[0], info[3]) ...]`, :1262-1271 -/
def formats (key : O → T) (table : String) (fields : List Int) : M U O O := do
  let l ← eachX (fun l x => do
    let (name, info) ← W.pair x
    let f ← eachX (fun f i => do return f ++ [← W.call "_[_]" [info, W.int i]]) fields []
    return l ++ [(name, W.tup (name :: f))]) (← W.items (← W.call (table ++ ".items()") [])) []
  return W.lst ((sortBy key l).map (·.2))
def getArchiveFormats (key : O → T) : M U O O := formats W key "_ARCHIVE_FORMATS" [2]
def getUnpackFormats (key : O → T) : M U O O := formats W key "_UNPACK_FORMATS" [0, 3]
/-- `register_archive_format(name, function, extra_args, description)`, :1171-1190 -/
def registerArchive (name function extra : O) (description : Option O) : M U O Unit := do
  let extra := if W.isNone extra = true then W.lst [] else extra
  if (← asks W "callable(_)" [function]) = false then fail W "TypeError" (cs "The " ++ (← W.text function) ++ cs " object is not callable") else
  if (← W.test "isinstance(_, (tuple, list))" [extra]) = false then fail W "TypeError" (cs "extra_args needs to be a sequence") else
  eachX (fun (_ : Unit) e => do
    if (← (do if (← W.test "isinstance(_, (tuple, list))" [e]) = true then return decide ((← W.num "len(_)" [e]) ≠ 2) else return true)) = true then fail W "TypeError" (cs "extra_args elements are : (arg_name, value)") else return ()) (← W.items extra) ()
  do_ W "_ARCHIVE_FORMATS[_] = _" [name, W.tup [function, extra, description.getD (W.str [])]]
def unregisterArchive (name : O) : M U O Unit := do_ W "del _ARCHIVE_FORMATS[_]" [name]
/-- `d[key] = value` for a dict with texts as keys -/
def setKw (d : List (O × O)) (k v : O) : List (O × O) := if d.any (W.same k ·.1) = true then d.map fun x => if W.same k x.1 = true then (x.1, v) else x else d ++ [(k, v)]
/-- `d[name] = value` for each pair of a list -/
def addKw (d : List (O × O)) (l : O) : M U O (List (O × O)) := do eachX (fun d x => do let (k, v) ← W.pair x; return setKw W d k v) (← W.items l) d
/-- `make_archive(base_name, format, root_dir, base_dir, verbose, dry_run, owner, group, logger)`, :1195-1259 -/
def makeArchive (base format root dir dry owner group logger : O) : M U O O := do
  do_ W "sys.audit(_, _, _, _, _)" [W.str (cs "shutil.make_archive"), base, format, root, dir]
  let fmt ← tryX (W.call "_ARCHIVE_FORMATS[_]" [format]) (on W "KeyError" fun _ => do fail W "ValueError" (cs "unknown archive format '" ++ (← W.text format) ++ cs "'"))
  let func ← W.call "_[_]" [fmt, W.int 0]
  let kw ← addKw W [(W.str (cs "dry_run"), dry), (W.str (cs "logger"), logger), (W.str (cs "owner"), owner), (W.str (cs "group"), group)] (← W.call "_[_]" [fmt, W.int 1])
  let base ← W.call "os.fspath(_)" [base]
  let dir ← (do if W.isNone dir = true then W.call "os.curdir" [] else W.call "os.fspath(_)" [dir])
  let here ← W.call "getattr(_, 'supports_root_dir', False)" [func]
  let go (base : O) (kw : List (O × O)) (cwd : O) : M U O O :=
    finallyX (W.callKw func [base, dir] kw) (do
      if W.isNone cwd = false then
        info W "_.debug(_, _)" logger [W.str (cs "changing back to '%s'"), cwd]
        do_ W "os.chdir(_)" [cwd]
      else return ())
  if W.isNone root = true then go base kw W.none else
  let root ← W.call "os.fspath(_)" [root]
  let mode ← W.attr "st_mode" (← W.call "os.stat(_)" [root])
  if (← asks W "stat.S_ISDIR(_)" [mode]) = false then raise (W.exc "NotADirectoryError" [W.int 20, W.str (cs "Not a directory"), root]) else
  if (← W.truth here) = true then go base (setKw W kw (W.str (cs "root_dir")) root) W.none else
  let cwd ← W.call "os.getcwd()" []
  info W "_.debug(_, _)" logger [W.str (cs "changing into '%s'"), root]
  let base ← W.call "os.path.abspath(_)" [base]
  if (← W.truth dry) = true then pure () else do_ W "os.chdir(_)" [root]
  go base kw cwd

/-- `_check_unpack_options(extensions, function, extra_args)`, :1273-1288; the extensions that are known, with their formats, the last one first -/
def checkUnpack (extensions function : O) : M U O Unit := do
  let known ← eachX (fun d x => do
    let (name, info) ← W.pair x
    return (← W.items (← W.call "_[_]" [info, W.int 0])).foldl (fun d e => (e, name) :: d) d) (← W.items (← W.call "_UNPACK_FORMATS.items()" [])) []
  eachX (fun (_ : Unit) e => match known.find? (W.same e ·.1) with
    | some x => do
      let a ← W.text e
      fail W "RegistryError" (a ++ cs " is already registered for \"" ++ (← W.text x.2) ++ cs "\"")
    | none => return ()) (← W.items extensions) ()
  if (← asks W "callable(_)" [function]) = false then fail W "TypeError" (cs "The registered function must be a callable") else return ()
/-- `register_unpack_format(name, extensions, function, extra_args, description)`, :1291-1311 -/
def registerUnpack (name extensions function extra : O) (description : Option O) : M U O Unit := do
  let extra := if W.isNone extra = true then W.lst [] else extra
  do_ W "_check_unpack_options(_, _, _)" [extensions, function, extra]
  do_ W "_UNPACK_FORMATS[_] = _" [name, W.tup [extensions, function, extra, description.getD (W.str [])]]
def unregisterUnpack (name : O) : M U O Unit := do_ W "del _UNPACK_FORMATS[_]" [name]
/-- `_ensure_directory(path)`, :1317-1321 -/
def ensureDirectory (path : O) : M U O Unit := do
  let d ← W.call "os.path.dirname(_)" [path]
  if (← asks W "os.path.isdir(_)" [d]) = true then return () else do_ W "os.makedirs(_)" [d]
/-- `_unpack_zipfile(filename, extract_dir)`, :1323-1333 -/
def unpackZip (file dir : O) : M U O Unit := do
  do_ W "import zipfile" []
  if (← asks W "zipfile.is_zipfile(_)" [file]) = false then fail W "ReadError" ((← W.text file) ++ cs " is not a zip file") else
  withX W (← W.call "zipfile.ZipFile(_)" [file]) fun zip => do
    W.setattr "_ignore_invalid_names" zip (W.bool true)
    do_ W "_.extractall(_)" [zip, dir]
/-- `_unpack_tarfile(filename, extract_dir, filter=filter)`, :1335-1347 -/
def unpackTar (file dir filter : O) : M U O Unit := do
  do_ W "import tarfile" []
  let tar ← tryX (W.call "tarfile.open(_)" [file]) (on W "tarfile.TarError" fun _ => do fail W "ReadError" ((← W.text file) ++ cs " is not a compressed or uncompressed tar file"))
  finallyX (do_ W "_.extractall(_, filter=_)" [tar, dir, filter]) (do_ W "_.close()" [tar])
/-- `_find_unpack_format(filename)`, :1375-1380 -/
def findFormat (file : O) : M U O O := do
  let r ← seekX (fun (_ : Unit) x => do
    let (name, info) ← W.pair x
    match ← seekX (fun (_ : Unit) e => do if (← asks W "_.endswith(_)" [file, e]) = true then return .inr () else return .inl ()) (← W.items (← W.call "_[_]" [info, W.int 0])) () with
    | some _ => return .inr name
    | none => return .inl ()) (← W.items (← W.call "_UNPACK_FORMATS.items()" [])) ()
  return r.getD W.none
/-- `unpack_archive(filename, extract_dir, format, filter=filter)`, :1382-1428 -/
def unpackArchive (file dir format filter : O) : M U O Unit := do
  do_ W "sys.audit(_, _, _, _)" [W.str (cs "shutil.unpack_archive"), file, dir, format]
  let dir ← (do if W.isNone dir = true then W.call "os.getcwd()" [] else return dir)
  let dir ← W.call "os.fspath(_)" [dir]
  let file ← W.call "os.fspath(_)" [file]
  let key := W.str (cs "filter")
  if W.isNone format = false then
    let fmt ← tryX (W.call "_UNPACK_FORMATS[_]" [format]) (on W "KeyError" fun _ => do fail W "ValueError" (cs "Unknown unpack format '" ++ (← W.text format) ++ cs "'"))
    let func ← W.call "_[_]" [fmt, W.int 1]
    let kw ← addKw W [] (← W.call "_[_]" [fmt, W.int 2])
    let _ ← W.callKw func [file, dir] (kw ++ if W.isNone filter = true then [] else [(key, filter)])
  else
    let format ← W.call "_find_unpack_format(_)" [file]
    if W.isNone format = true then fail W "ReadError" (cs "Unknown archive format '" ++ (← W.text file) ++ cs "'") else
    let func ← W.call "_[_]" [← W.call "_UNPACK_FORMATS[_]" [format], W.int 1]
    let kw ← addKw W [] (← W.call "_[_]" [← W.call "_UNPACK_FORMATS[_]" [format], W.int 2])
    let _ ← W.callKw func [file, dir] (if W.isNone filter = true then kw else setKw W kw key filter)

/-- `disk_usage(path)`, :1439-1449 -/
def diskUsage (path : O) : M U O O := do
  let st ← W.call "os.statvfs(_)" [path]
  let a ← W.num "_.f_bavail" [st]
  let free := a * (← W.num "_.f_frsize" [st])
  let b ← W.num "_.f_blocks" [st]
  let total := b * (← W.num "_.f_frsize" [st])
  let b ← W.num "_.f_blocks" [st]
  let c ← W.num "_.f_bfree" [st]
  let used := (b - c) * (← W.num "_.f_frsize" [st])
  W.call "_ntuple_diskusage(_, _, _)" [W.int total, W.int used, W.int free]
/-- `chown(path, user, group, dir_fd=fd, follow_symlinks=follow)`, :1467-1505 -/
def chown (path user group fd follow : O) : M U O Unit := do
  do_ W "sys.audit(_, _, _, _)" [W.str (cs "shutil.chown"), path, user, group]
  if W.isNone user = true ∧ W.isNone group = true then fail W "ValueError" (cs "user and/or group must be set") else
  let u ← (do
    if W.isNone user = true then return W.int (-1) else
    if (← W.test "isinstance(_, str)" [user]) = true then
      let u ← W.call "_get_uid(_)" [user]
      if W.isNone u = true then fail W "LookupError" (cs "no such user: " ++ (← W.repr user)) else return u
    else return user)
  let g ← (do
    if W.isNone group = true then return W.int (-1) else
    if (← W.test "isinstance(_, int)" [group]) = true then return group else
      let g ← W.call "_get_gid(_)" [group]
      if W.isNone g = true then fail W "LookupError" (cs "no such group: " ++ (← W.repr group)) else return g)
  do_ W "os.chown(_, _, _, dir_fd=_, follow_symlinks=_)" [path, u, g, fd, follow]
/-- `int(os.environ[name])`, or 0 -/
def envInt (name : String) : M U O Int := tryX (do W.num "int(_)" [← W.call "os.environ[_]" [W.str (cs name)]]) (onAny W ["KeyError", "ValueError"] fun _ => return 0)
/-- `size.columns or fallback[0]` -/
def orElse (size : O) (field : String) (fallback : O) (i : Int) : M U O O := do let x ← W.attr field size; if (← W.truth x) = true then return x else W.call "_[_]" [fallback, W.int i]
/-- `get_terminal_size(fallback)`, :1507-1550 -/
def getTerminalSize (fallback : Option O) : M U O O := do
  let fallback := fallback.getD (W.tup [W.int 80, W.int 24])
  let c ← envInt W "COLUMNS"
  let l ← envInt W "LINES"
  if c ≤ 0 ∨ l ≤ 0 then
    let size ← tryX (do W.call "os.get_terminal_size(_)" [← W.call "_.fileno()" [← W.call "sys.__stdout__" []]]) (onAny W ["AttributeError", "ValueError", "OSError"] fun _ => W.call "os.terminal_size(_)" [fallback])
    let c ← (do if c ≤ 0 then orElse W size "columns" fallback 0 else return W.int c)
    let l ← (do if l ≤ 0 then orElse W size "lines" fallback 1 else return W.int l)
    W.call "os.terminal_size(_)" [W.tup [c, l]]
  else W.call "os.terminal_size(_)" [W.tup [W.int c, W.int l]]
/-- `_access_check(fn, mode)`, :1556-1558: the value of the `and` -/
def accessCheck (fn mode : O) : M U O O := do
  let a ← W.call "os.path.exists(_)" [fn]
  if (← W.truth a) = false then return a else
  let a ← W.call "os.access(_, _)" [fn, mode]
  if (← W.truth a) = false then return a else
  return W.bool (!(← asks W "os.path.isdir(_)" [fn]))
/-- `_win_path_needs_curdir(cmd, mode)`, :1561-1568 -/
def needsCurdir (cmd mode : O) : M U O O := do
  if (← W.truth (← W.call "_ & _" [mode, W.glob "os.X_OK"])) = false then return W.bool true else W.call "_winapi.NeedCurrentDirectoryForExePath(_)" [← W.call "os.fsdecode(_)" [cmd]]
/-- The directories to search, :1587-1617, None for no path -/
def dirsOf (bytes : Bool) (dir cmd mode path : O) : M U O (Option (List O)) := do
  if (← W.truth dir) = true then return some [dir] else
  let path ← (do
    if W.isNone path = false then return path else
    let p ← W.call "os.environ.get(_, _)" [W.str (cs "PATH"), W.none]
    if W.isNone p = false then return p else tryX (W.call "os.confstr(_)" [W.str (cs "CS_PATH")]) (onAny W ["AttributeError", "ValueError"] fun _ => W.call "os.defpath" []))
  if (← W.truth path) = false then return none else
  let l ← (do
    if bytes = true then
      let p ← W.call "os.fsencode(_)" [path]
      W.call "_.split(_)" [p, ← W.call "os.fsencode(_)" [← W.call "os.pathsep" []]]
    else
      let p ← W.call "os.fsdecode(_)" [path]
      W.call "_.split(_)" [p, ← W.call "os.pathsep" []])
  let l ← W.items l
  if (← (do if (← W.test "sys.platform == 'win32'" []) = true then asks W "_win_path_needs_curdir(_, _)" [cmd, mode] else return false)) = true then
    let c ← W.call "os.curdir" []
    let c ← (do if bytes = true then W.call "os.fsencode(_)" [c] else return c)
    return some (c :: l)
  else return some l
/-- The names to look for, :1619-1640: on Windows with each extension of PATHEXT -/
def extsOf (bytes : Bool) (src : O) : M U O (List O) := do
  let l ← W.items (← W.call "_.split(_)" [src, ← W.call "os.pathsep" []])
  let l ← eachX (fun l e => do if (← W.truth e) = true then return l ++ [← W.call "_.rstrip(_)" [e, W.str (cs ".")]] else return l) l []
  if bytes = true then eachX (fun l e => do return l ++ [← W.call "os.fsencode(_)" [e]]) l [] else return l
def withExts (cmd mode : O) (l : List O) : M U O (List O) := do
  let files ← eachX (fun l e => do return l ++ [← W.call "_ + _" [cmd, e]]) l []
  let norm ← W.call "_.upper()" [cmd]
  if (← W.truth (← W.call "_ & _" [mode, W.glob "os.X_OK"])) = false then return cmd :: files else
  match ← seekX (fun (_ : Unit) e => do if (← asks W "_.endswith(_)" [norm, ← W.call "_.upper()" [e]]) = true then return .inr () else return .inl ()) l () with
  | some () => return cmd :: files
  | none => return files
def filesOf (bytes : Bool) (cmd mode : O) : M U O (List O) := do
  if (← W.test "sys.platform == 'win32'" []) = false then return [cmd] else
  let src ← W.call "os.getenv(_)" [W.str (cs "PATHEXT")]
  let src ← (do if (← W.truth src) = true then return src else W.call "_WIN_DEFAULT_PATHEXT" [])
  withExts W cmd mode (← extsOf W bytes src)
/-- The loop over the directories, :1642-1650: a directory whose normal case was there before is passed over. -/
def search (mode : O) (files : List O) (seen : List O) (dir : O) : M U O (List O ⊕ O) := do
  let norm ← W.call "os.path.normcase(_)" [dir]
  if seen.any (W.same norm) = true then return .inl seen else
  match ← seekX (fun (_ : Unit) f => do
    let name ← W.call "os.path.join(_, _)" [dir, f]
    if (← asks W "_access_check(_, _)" [name, mode]) = true then return .inr name else return .inl ()) files () with
  | some name => return .inr name
  | none => return .inl (norm :: seen)
/-- `which(cmd, mode, path)`, :1571-1651 -/
def which (cmd mode path : O) : M U O O := do
  let bytes ← W.test "isinstance(_, bytes)" [cmd]
  let (dir, cmd) ← W.pair (← W.call "os.path.split(_)" [cmd])
  match ← dirsOf W bytes dir cmd mode path with
  | none => return W.none
  | some dirs =>
    let files ← filesOf W bytes cmd mode
    return (← seekX (search W mode files) dirs []).getD W.none
/-- The module `__getattr__(name)`, :1653-1663 -/
def moduleGetattr (name : O) : M U O O := do
  if (← W.test "_ == _" [name, W.str (cs "ExecError")]) = true then
    do_ W "import warnings" []
    let m ← W.text (← W.call "warnings._DEPRECATED_MSG" [])
    do_ W "warnings._deprecated(_, _, remove=_)" [W.str (cs "shutil.ExecError"), W.str (m ++ cs "; it isn't raised by any shutil function."), W.tup [W.int 3, W.int 16]]
    return W.glob "RuntimeError"
  else fail W "AttributeError" (cs "module 'shutil' has no attribute " ++ (← W.repr name))
end
end PyLean.TextLibs.Sh
