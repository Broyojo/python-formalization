import PyLean.TextLibs.Pl.Info

/-! Lib/pathlib/__init__.py:820-1508, `Path`, `PosixPath` and `WindowsPath`: the bodies -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Pl

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- Lib/pathlib/__init__.py:831-834 -/
def pathNew : O → M U O O := fun cls => do
  if W.same cls (W.glob "Path") = true then
    if (← W.test "os.name == 'nt'" []) = true then W.call "object.__new__(_)" [W.glob "WindowsPath"] else W.call "object.__new__(_)" [W.glob "PosixPath"]
  else W.call "object.__new__(_)" [cls]
/-- Lib/pathlib/__init__.py:837-846 -/
def info : O → M U O O := fun self => cached W "_info" (do W.call "_Info(_)" [← W.call "str(_)" [self]]) self
/-- Lib/pathlib/__init__.py:848-853 -/
def stat : O × Option O → M U O O := fun (self, follow) => W.call "os.stat(_, follow_symlinks=_)" [self, follow.getD (W.bool true)]
/-- The function `fn` of the outside, called with the path: Lib/pathlib/__init__.py:855-860, 896-900, 902-906, 908-912 -/
def lstat : O → M U O O := fun self => W.call "os.lstat(_)" [self]
def isMount : O → M U O O := fun self => W.call "os.path.ismount(_)" [self]
def isSymlink : O → M U O O := fun self => W.call "os.path.islink(_)" [self]
def isJunction : O → M U O O := fun self => W.call "os.path.isjunction(_)" [self]
/-- Lib/pathlib/__init__.py:862-871 -/
def pathExists : O × Option O → M U O O := fun (self, follow) => do
  if (← W.truth (follow.getD (W.bool true))) = true then W.call "os.path.exists(_)" [self] else W.call "os.path.lexists(_)" [self]
/-- `try: return test(<stat>.st_mode)`, with OSError and ValueError as False -/
def modeOf (test : String) (st : M U O O) : M U O O := tryX (do W.call test [← W.attr "st_mode" (← st)]) (onAny W statErrors fun _ => return W.bool false)
/-- Lib/pathlib/__init__.py:873-882, 884-894 -/
def pathKind (fn test : String) : O × Option O → M U O O := fun (self, follow) => do
  if (← W.truth (follow.getD (W.bool true))) = true then W.call fn [self] else modeOf W test (W.call "_.stat(follow_symlinks=_)" [self, follow.getD (W.bool true)])
/-- Lib/pathlib/__init__.py:914-921, 923-930, 932-939, 941-948 -/
def device (test : String) : O → M U O O := fun self => modeOf W test (W.call "_.stat()" [self])
/-- Lib/pathlib/__init__.py:950-960 -/
def samefile : O × O → M U O O := fun (self, other) => do
  let st ← W.call "_.stat()" [self]
  let o ← tryX (W.call "_.stat()" [other]) (on W "AttributeError" fun _ => do W.call "_.stat()" [← W.call "_.with_segments(_)" [self, other]])
  let a ← W.attr "st_ino" st
  let r ← W.call "_ == _" [a, ← W.attr "st_ino" o]
  if (← W.truth r) = false then return r else
  let a ← W.attr "st_dev" st
  W.call "_ == _" [a, ← W.attr "st_dev" o]
/-- Lib/pathlib/__init__.py:962-970 -/
def pathOpen : O × Option O × Option O × Option O × Option O × Option O → M U O O := fun (self, mode, buffering, encoding, errors, newline) => do
  let mode := mode.getD (W.s "r")
  let encoding := encoding.getD W.none
  let encoding ← if (← W.test "_ in _" [W.s "b", mode]) = false then W.call "io.text_encoding(_)" [encoding] else pure encoding
  W.call "io.open(_, _, _, _, _, _)" [self, mode, buffering.getD (W.int (-1)), encoding, errors.getD W.none, newline.getD W.none]
/-- Lib/pathlib/__init__.py:972-977 -/
def readBytes : O → M U O O := fun self => do withX W (← W.call "_.open(mode=_, buffering=_)" [self, W.s "rb", W.int 0]) fun f => W.call "_.read()" [f]
/-- Lib/pathlib/__init__.py:979-987 -/
def readText : O × Option O × Option O × Option O → M U O O := fun (self, encoding, errors, newline) => do
  let e ← W.call "io.text_encoding(_)" [encoding.getD W.none]
  withX W (← W.call "_.open(mode=_, encoding=_, errors=_, newline=_)" [self, W.s "r", e, errors.getD W.none, newline.getD W.none]) fun f => W.call "_.read()" [f]
/-- Lib/pathlib/__init__.py:989-996 -/
def writeBytes : O × O → M U O O := fun (self, data) => do
  let v ← W.call "memoryview(_)" [data]
  withX W (← W.call "_.open(mode=_)" [self, W.s "wb"]) fun f => W.call "_.write(_)" [f, v]
/-- Lib/pathlib/__init__.py:998-1009 -/
def writeText : O × O × Option O × Option O × Option O → M U O O := fun (self, data, encoding, errors, newline) => do
  let e ← W.call "io.text_encoding(_)" [encoding.getD W.none]
  if (← W.test "isinstance(_, str)" [data]) = false then fail W "TypeError" (cs "data must be str, not " ++ (← W.text (← W.attr "__name__" (← W.attr "__class__" data)))) else
  withX W (← W.call "_.open(mode=_, encoding=_, errors=_, newline=_)" [self, W.s "w", e, errors.getD W.none, newline.getD W.none]) fun f => W.call "_.write(_)" [f, data]
/-- `yield v`: the consumer of the generator is outside; it can also throw an exception in. -/
def yield (v : O) : M U O Unit := do_ W "yield" [v]
/-- Lib/pathlib/__init__.py:1014-1020 -/
def filterSlash (n : Nat) : O × O → M U O Unit := fun (self, paths) => do
  let sep ← W.attr "sep" (← W.attr "parser" self)
  let len ← W.num "len(_)" [← W.attr "anchor" self]
  forX W (fun (_ : Unit) p => do
    let cut ← if (← W.num "len(_)" [p]) > len then do W.test "_ == _" [← W.call "_[_]" [p, W.int (-1)], sep] else pure false
    yield W (← if cut = true then W.call "_[:_]" [p, W.int (-1)] else pure p)) paths n ()
/-- Lib/pathlib/__init__.py:1022-1026 -/
def fromEntry : O × O × O → M U O O := fun (self, entry, t) => do
  let path ← W.call "_.with_segments(_)" [self, t]
  W.setattr "_str" path t
  W.setattr "_info" path (← W.call "_Info(_, _)" [← W.attr "path" entry, entry])
  return path
/-- Lib/pathlib/__init__.py:1028-1040 -/
def iterdir : O → M U O O := fun self => do
  let root ← W.call "str(_)" [self]
  let l ← withX W (← W.call "os.scandir(_)" [root]) fun it => W.call "list(_)" [it]
  if (← W.test "_ == _" [root, W.s "."]) = true then return W.clo "entries by name" [self, l] else return W.clo "entries by path" [self, l]
/-- Lib/pathlib/__init__.py:1038, 1040: the two generators -/
def entries (field : String) (n : Nat) : O × O → M U O Unit := fun (self, it) =>
  forX W (fun (_ : Unit) e => do yield W (← W.call "_._from_dir_entry(_, _)" [self, e, ← W.attr field e])) it n ()
/-- Lib/pathlib/__init__.py:1042-1070 -/
def glob : O × O × Option O × Option O → M U O O := fun (self, pattern, case_, links) => do
  do_ W "sys.audit(_, _, _)" [W.s "pathlib.Path.glob", self, pattern]
  let c ← if W.isNone (case_.getD W.none) = true then do pure (W.bool (W.same (← W.attr "parser" self) (W.glob "posixpath")), W.bool false) else pure (case_.getD W.none, W.bool true)
  let parts ← W.call "_._parse_pattern(_)" [self, pattern]
  let rec_ ← if (← W.truth (links.getD (W.bool false))) = true then pure (W.bool true) else pure (W.glob "_no_recurse_symlinks")
  let g ← W.call "_StringGlobber(_, _, _, _)" [← W.attr "sep" (← W.attr "parser" self), c.1, c.2, rec_]
  let select ← W.call "_.selector(_)" [g, ← W.call "_[::-1]" [parts]]
  let root ← W.call "str(_)" [self]
  let paths ← W.call "_(_)" [select, ← W.call "_.join(_, _)" [← W.attr "parser" self, root, W.s ""]]
  let paths ← if (← W.test "_ == _" [root, W.s "."]) = true then do W.call "map(_, _)" [← W.attr "_remove_leading_dot" self, paths] else pure paths
  let paths ← if (← W.test "_ == _" [← W.call "_[_]" [parts, W.int (-1)], W.s ""]) = true then do W.call "map(_, _)" [← W.attr "_remove_trailing_slash" self, paths]
    else do if (← W.test "_ == _" [← W.call "_[_]" [parts, W.int (-1)], W.s "**"]) = true then W.call "_._filter_trailing_slash(_)" [self, paths] else pure paths
  W.call "map(_, _)" [← W.attr "_from_parsed_string" self, paths]
/-- Lib/pathlib/__init__.py:1072-1079 -/
def rglob : O × O × Option O × Option O → M U O O := fun (self, pattern, case_, links) => do
  do_ W "sys.audit(_, _, _)" [W.s "pathlib.Path.rglob", self, pattern]
  let p ← W.call "_.join(_, _)" [← W.attr "parser" self, W.s "**", pattern]
  W.call "_.glob(_, case_sensitive=_, recurse_symlinks=_)" [self, p, case_.getD W.none, links.getD (W.bool false)]
/-- Lib/pathlib/__init__.py:1081-1091 -/
def walk (n : Nat) : O × Option O × Option O × Option O → M U O Unit := fun (self, top, onError, follow) => do
  let onError := onError.getD W.none
  let follow := follow.getD (W.bool false)
  do_ W "sys.audit(_, _, _, _)" [W.s "pathlib.Path.walk", self, onError, follow]
  let root ← W.call "str(_)" [self]
  let follow ← if (← W.truth follow) = false then pure (W.glob "os._walk_symlinks_as_files") else pure follow
  let it ← W.call "os.walk(_, _, _, _)" [root, top.getD (W.bool true), onError, follow]
  forX W (fun (_ : Unit) x => do
    let x ← W.triple x
    let p ← if (← W.test "_ == _" [root, W.s "."]) = true then W.call "_[_:]" [x.1, W.int 2] else pure x.1
    yield W (W.tup [← W.call "_._from_parsed_string(_)" [self, p], x.2.1, x.2.2])) it n ()
/-- Lib/pathlib/__init__.py:1093-1121 -/
def absolute : O → M U O O := fun self => do
  if (← asks W "_.is_absolute()" [self]) = true then return self else
  if (← W.truth (← W.attr "root" self)) = true then
    let drive ← W.call "_[_]" [← W.call "os.path.splitroot(_)" [← W.call "os.getcwd()" []], W.int 0]
    let root ← W.attr "root" self
    W.call "_._from_parsed_parts(_, _, _)" [self, drive, root, ← W.attr "_tail" self]
  else
    let cwd ← if (← W.truth (← W.attr "drive" self)) = true then do W.call "os.path.abspath(_)" [← W.attr "drive" self] else W.call "os.getcwd()" []
    if (← W.truth (← W.attr "_tail" self)) = false then W.call "_._from_parsed_string(_)" [self, cwd] else
    let r ← W.triple (← W.call "os.path.splitroot(_)" [cwd])
    if (← W.truth r.2.2) = false then W.call "_._from_parsed_parts(_, _, _)" [self, r.1, r.2.1, ← W.attr "_tail" self] else
    let l ← W.items (← W.call "_.split(_)" [r.2.2, ← W.attr "sep" (← W.attr "parser" self)])
    let t ← W.items (← W.attr "_tail" self)
    W.call "_._from_parsed_parts(_, _, _)" [self, r.1, r.2.1, W.lst (l ++ t)]
/-- Lib/pathlib/__init__.py:1124-1129 -/
def cwd : O → M U O O := fun cls => do
  let d ← W.call "os.getcwd()" []
  let path ← W.call "_(_)" [cls, d]
  W.setattr "_str" path d
  return path
/-- Lib/pathlib/__init__.py:1131-1137 -/
def resolve : O × Option O → M U O O := fun (self, strict) => do W.call "_.with_segments(_)" [self, ← W.call "os.path.realpath(_, strict=_)" [self, strict.getD (W.bool false)]]
/-- Lib/pathlib/__init__.py:1140-1145, 1155-1160 -/
def ownerOf (id fn name : String) : O × Option O → M U O O := fun (self, follow) => do
  W.attr name (← W.call fn [← W.attr id (← W.call "_.stat(follow_symlinks=_)" [self, follow.getD (W.bool true)])])
/-- Lib/pathlib/__init__.py:1147-1152, 1162-1167, 1176-1181, 1416-1422, 1433-1440: the function where the system does not have it. The other arguments are not named here, since they are not looked at. -/
def unsupported (fn : String) : O → M U O O := fun self => do
  fail W "UnsupportedOperation" ((← W.text (← W.attr "__name__" (← W.call "type(_)" [self]))) ++ cs fn ++ cs " is unsupported on this system")
/-- Lib/pathlib/__init__.py:1170-1174 -/
def readlink : O → M U O O := fun self => do W.call "_.with_segments(_)" [self, ← W.call "os.readlink(_)" [self]]
/-- Lib/pathlib/__init__.py:1183-1203 -/
def touch : O × Option O × Option O → M U O Unit := fun (self, mode, ok) => do
  let ok := ok.getD (W.bool true)
  let done ← if (← W.truth ok) = true then tryX (do do_ W "os.utime(_, _)" [self, W.none]; return true) (on W "OSError" fun _ => return false) else pure false
  if done = true then return () else
  let flags ← if (← W.truth ok) = false then pure "os.O_CREAT | os.O_WRONLY | os.O_EXCL" else pure "os.O_CREAT | os.O_WRONLY"
  do_ W "os.close(_)" [← W.call "os.open(_, _, _)" [self, W.glob flags, mode.getD (W.int 438)]]
/-- Lib/pathlib/__init__.py:1211-1219 -/
def mkdirMissing (self mode parents ok pmode e : O) : M U O Unit := do
  let stop ← if (← W.truth parents) = false then pure true else do W.test "_ == _" [← W.attr "parent" self, self]
  if stop = true then raise e else
  let p ← W.attr "parent" self
  let _ ← if W.isNone pmode = false then W.call "_.mkdir(mode=_, parents=_, exist_ok=_, parent_mode=_)" [p, pmode, W.bool true, W.bool true, pmode] else W.call "_.mkdir(parents=_, exist_ok=_)" [p, W.bool true, W.bool true]
  do_ W "_.mkdir(_, parents=_, exist_ok=_)" [self, mode, W.bool false, ok]
/-- Lib/pathlib/__init__.py:1205-1224 -/
def mkdir : O × Option O × Option O × Option O × Option O → M U O Unit := fun (self, mode, parents, ok, pmode) => do
  let mode := mode.getD (W.int 511)
  let ok := ok.getD (W.bool false)
  tryX (do_ W "os.mkdir(_, _)" [self, mode]) (on2 W "FileNotFoundError" (mkdirMissing W self mode (parents.getD (W.bool false)) ok (pmode.getD W.none)) "OSError" fun e => do
    let stop ← if (← W.truth ok) = false then pure true else pure (!(← asks W "_.is_dir()" [self]))
    if stop = true then raise e else return ())
/-- Lib/pathlib/__init__.py:1226-1230 -/
def chmod : O × O × Option O → M U O Unit := fun (self, mode, follow) => do_ W "os.chmod(_, _, follow_symlinks=_)" [self, mode, follow.getD (W.bool true)]
/-- Lib/pathlib/__init__.py:1232-1237 -/
def lchmod : O × O → M U O Unit := fun (self, mode) => do_ W "_.chmod(_, follow_symlinks=_)" [self, mode, W.bool false]
/-- Lib/pathlib/__init__.py:1239-1248 -/
def unlink : O × Option O → M U O Unit := fun (self, missing) => tryX (do_ W "os.unlink(_)" [self]) (on W "FileNotFoundError" fun e => do
  if (← W.truth (missing.getD (W.bool false))) = false then raise e else return ())
/-- Lib/pathlib/__init__.py:1250-1254 -/
def rmdir : O → M U O Unit := fun self => do_ W "os.rmdir(_)" [self]
/-- Lib/pathlib/__init__.py:1256-1265 -/
def delete : O → M U O Unit := fun self => do
  let link ← if (← asks W "_.is_symlink()" [self]) = true then pure true else asks W "_.is_junction()" [self]
  if link = true then do_ W "_.unlink()" [self] else
  if (← asks W "_.is_dir()" [self]) = true then do_ W "shutil.rmtree(_)" [self] else do_ W "_.unlink()" [self]
/-- Lib/pathlib/__init__.py:1267-1280, 1282-1295 -/
def renameBy (fn : String) : O × O → M U O O := fun (self, target) => do
  do_ W fn [self, target]
  asPath W self target
/-- The text of a call with keywords -/
def kwCall (n : String) (kw : List (String × O)) : String := kw.foldl (fun t x => t ++ ", " ++ x.1 ++ "=_") n ++ ")"
/-- Lib/pathlib/__init__.py:1297-1305 -/
def copy : O × O × List (String × O) → M U O O := fun (self, target, kw) => do
  let target ← asPath W self target
  do_ W "ensure_distinct_paths(_, _)" [self, target]
  do_ W (kwCall "_._copy_from(_" kw) (target :: self :: kw.map (·.2))
  W.call "_.joinpath()" [target]
/-- Lib/pathlib/__init__.py:1311-1317, 1399-1405: the target in the directory -/
def inDir (self dir : O) : M U O O := do
  let name ← W.attr "name" self
  if (← W.truth name) = false then fail W "ValueError" ((← W.repr self) ++ cs " has an empty name") else
  if (← W.test "hasattr(_, 'with_segments')" [dir]) = true then W.call "_ / _" [dir, name] else W.call "_.with_segments(_, _)" [self, dir, name]
/-- Lib/pathlib/__init__.py:1307-1318 -/
def copyInto : O × O × List (String × O) → M U O O := fun (self, dir, kw) => do
  let target ← inDir W self dir
  W.call (kwCall "_.copy(_" kw) (self :: target :: kw.map (·.2))
/-- Lib/pathlib/__init__.py:1320-1335 -/
def copyFrom (n : Nat) : O × O × Option O × Option O → M U O Unit := fun (self, source, follow, meta_) => do
  let follow := follow.getD (W.bool true)
  let meta_ := meta_.getD (W.bool false)
  let link ← if (← W.truth follow) = false then do asks W "_.is_symlink()" [← W.attr "info" source] else pure false
  if link = true then do_ W "_._copy_from_symlink(_, _)" [self, source, meta_] else
  if (← asks W "_.is_dir()" [← W.attr "info" source]) = true then
    let it ← W.call "_.iterdir()" [source]
    do_ W "os.mkdir(_)" [self]
    forX W (fun (_ : Unit) c => do
      let p ← W.call "_.joinpath(_)" [self, ← W.attr "name" c]
      do_ W "_._copy_from(_, _, _)" [p, c, follow, meta_]) it n ()
    if (← W.truth meta_) = true then do_ W "_copy_info(_, _)" [← W.attr "info" source, self] else return ()
  else do_ W "_._copy_from_file(_, _)" [self, source, meta_]
/-- Lib/pathlib/__init__.py:1337-1343 -/
def copyFromFile : O × O × Option O → M U O Unit := fun (self, source, meta_) => do
  do_ W "ensure_different_files(_, _)" [source, self]
  withX W (← W.call "vfsopen(_, _)" [source, W.s "rb"]) fun f => do withX W (← W.call "open(_, _)" [self, W.s "wb"]) fun g => do_ W "copyfileobj(_, _)" [f, g]
  if (← W.truth (meta_.getD (W.bool false))) = true then do_ W "_copy_info(_, _)" [← W.attr "info" source, self] else return ()
/-- Lib/pathlib/__init__.py:1348-1356 -/
def copyFromFileNt : O × O × Option O → M U O Unit := fun (self, source, meta_) => do
  match ← tryX (do return some (← W.call "os.fspath(_)" [source])) (on W "TypeError" fun _ => return none) with
  | some source => do_ W "copyfile2(_, _)" [source, ← W.call "str(_)" [self]]
  | none => do_ W "_._copy_from_file_fallback(_, _)" [self, source, meta_.getD (W.bool false)]
/-- Lib/pathlib/__init__.py:1362-1365, and 1367-1370 without the last argument of `os.symlink` -/
def copyFromLink (nt : Bool) : O × O × Option O → M U O Unit := fun (self, source, meta_) => do
  let t ← W.call "vfspath(_)" [← W.call "_.readlink()" [source]]
  let _ ← if nt = true then do W.call "os.symlink(_, _, _)" [t, self, ← W.call "_.is_dir()" [← W.attr "info" source]] else W.call "os.symlink(_, _)" [t, self]
  if (← W.truth (meta_.getD (W.bool false))) = true then do_ W "_copy_info(_, _, follow_symlinks=_)" [← W.attr "info" source, self, W.bool false] else return ()
/-- Lib/pathlib/__init__.py:1391-1393 -/
def moveSlow (self target : O) : M U O O := do
  let t ← W.call "_.copy(_, follow_symlinks=_, preserve_metadata=_)" [self, target, W.bool false, W.bool true]
  do_ W "_._delete()" [self]
  return t
/-- Lib/pathlib/__init__.py:1372-1393 -/
def move : O × O → M U O O := fun (self, target) => do
  match ← tryX (do return some (← W.call "_.with_segments(_)" [self, target])) (on W "TypeError" fun _ => return none) with
  | some target =>
    do_ W "ensure_different_files(_, _)" [self, target]
    let done ← tryX (do do_ W "os.replace(_, _)" [self, target]; return true) (on W "OSError" fun e => do if (← errnoIn W [18] e) = false then raise e else return false)
    if done = true then W.call "_.joinpath()" [target] else moveSlow W self target
  | none => moveSlow W self target
/-- Lib/pathlib/__init__.py:1395-1406 -/
def moveInto : O × O → M U O O := fun (self, dir) => do W.call "_.move(_)" [self, ← inDir W self dir]
/-- Lib/pathlib/__init__.py:1409-1414 -/
def symlinkTo : O × O × Option O → M U O Unit := fun (self, target, isDir) => do_ W "os.symlink(_, _, _)" [target, self, isDir.getD (W.bool false)]
/-- Lib/pathlib/__init__.py:1425-1431 -/
def hardlinkTo : O × O → M U O Unit := fun (self, target) => do_ W "os.link(_, _)" [target, self]
/-- Lib/pathlib/__init__.py:1446-1447, the condition -/
def hasHome (self : O) : M U O Bool := do
  if (← W.truth (← W.attr "drive" self)) = true then return false else
  if (← W.truth (← W.attr "root" self)) = true then return false else
  if (← W.truth (← W.attr "_tail" self)) = false then return false else
  W.test "_ == _" [← W.call "_[:_]" [← W.call "_[_]" [← W.attr "_tail" self, W.int 0], W.int 1], W.s "~"]
/-- Lib/pathlib/__init__.py:1442-1454 -/
def expanduser : O → M U O O := fun self => do
  if (← hasHome W self) = false then return self else
  let home ← W.call "os.path.expanduser(_)" [← W.call "_[_]" [← W.attr "_tail" self, W.int 0]]
  if (← W.test "_ == _" [← W.call "_[:_]" [home, W.int 1], W.s "~"]) = true then fail W "RuntimeError" (cs "Could not determine home directory.") else
  let r ← W.triple (← W.call "_._parse_path(_)" [self, home])
  W.call "_._from_parsed_parts(_, _, _)" [self, r.1, r.2.1, ← W.call "_ + _" [r.2.2, ← W.call "_[_:]" [← W.attr "_tail" self, W.int 1]]]
/-- Lib/pathlib/__init__.py:1457-1463 -/
def home : O → M U O O := fun cls => do
  let d ← W.call "os.path.expanduser(_)" [W.s "~"]
  if (← W.test "_ == _" [d, W.s "~"]) = true then fail W "RuntimeError" (cs "Could not determine home directory.") else W.call "_(_)" [cls, d]
/-- Lib/pathlib/__init__.py:1465-1470 -/
def asUri : O → M U O O := fun self => do
  if (← asks W "_.is_absolute()" [self]) = false then fail W "ValueError" (cs "relative paths can't be expressed as file URIs") else
  do_ W "from urllib.request import pathname2url" []
  W.call "pathname2url(_, add_scheme=_)" [← W.call "str(_)" [self], W.bool true]
/-- Lib/pathlib/__init__.py:1473-1483 -/
def fromUri : O × O → M U O O := fun (cls, uri) => do
  do_ W "from urllib.error import URLError" []
  do_ W "from urllib.request import url2pathname" []
  let path ← tryX (do W.call "_(_)" [cls, ← W.call "url2pathname(_, require_scheme=_)" [uri, W.bool true]]) (on W "URLError" fun e => do raise (W.exc "ValueError" [← W.attr "reason" e]))
  if (← asks W "_.is_absolute()" [path]) = false then fail W "ValueError" (cs "URI is not absolute: " ++ (← W.repr uri)) else return path
/-- Lib/pathlib/__init__.py:1494-1496, 1506-1508 -/
def wrongSystem : O → M U O O := fun cls => do
  fail W "UnsupportedOperation" (cs "cannot instantiate " ++ (← W.repr (← W.attr "__name__" cls)) ++ cs " on your system")
end
end PyLean.TextLibs.Pl
