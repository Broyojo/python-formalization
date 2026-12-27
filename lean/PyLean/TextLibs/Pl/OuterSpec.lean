import PyLean.TextLibs.Pl.Outer

/-! What `Path`, `PosixPath` and `WindowsPath` of Lib/pathlib/__init__.py:820-1508 do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Pl

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries cs tries_congr)

section
variable {U O α : Type} (W : World U O)

/-- A new object of the class; for Path itself of WindowsPath where `os.name` is 'nt', else of PosixPath. The other arguments are not looked at. -/
def PathNewIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  if W.same a (W.glob "Path") = true then after nt := W.test "os.name == 'nt'" []; Go h (W.call "object.__new__(_)" [W.glob (if nt = true then "WindowsPath" else "PosixPath")]) s k
  else Go h (W.call "object.__new__(_)" [a]) s k
theorem pathNew_only : Only (fun a s R => PathNewIs W a s (Ret R) (Err R)) (pathNew W) := by
  same_steps PathNewIs pathNew []; split
  · nx; split <;> rfl
  · rfl
/-- Kept in `_info`: a new `_Info` of `str()` of the path -/
def InfoIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := CachedIs W "_info" (fun s k => after t := W.call "str(_)" [a]; Go h (W.call "_Info(_)" [t]) s k) a s k h
theorem info_only : Only (fun a s R => InfoIs W a s (Ret R) (Err R)) (info W) := by
  intro a s R; rw [run_iff]; unfold InfoIs info; symm; apply cached_is; intro s k; push []
/-- One call of this function of the outside with the path, and what it gives or raises -/
def CallIs (fn : String) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call fn [a]) s k
theorem lstat_only : Only (fun a s R => CallIs W "os.lstat(_)" a s (Ret R) (Err R)) (lstat W) := by same_steps CallIs lstat []
theorem isMount_only : Only (fun a s R => CallIs W "os.path.ismount(_)" a s (Ret R) (Err R)) (isMount W) := by same_steps CallIs isMount []
theorem isSymlink_only : Only (fun a s R => CallIs W "os.path.islink(_)" a s (Ret R) (Err R)) (isSymlink W) := by same_steps CallIs isSymlink []
theorem isJunction_only : Only (fun a s R => CallIs W "os.path.isjunction(_)" a s (Ret R) (Err R)) (isJunction W) := by same_steps CallIs isJunction []
/-- `os.stat` of the path with `follow_symlinks` as it is given, or True -/
def StatIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "os.stat(_, follow_symlinks=_)" [a.1, a.2.getD (W.bool true)]) s k
theorem stat_only : Only (fun a s R => StatIs W a s (Ret R) (Err R)) (stat W) := by same_steps StatIs stat []
/-- `os.path.exists` of the path, or `os.path.lexists` if links are not followed -/
def PathExistsIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.truth (a.2.getD (W.bool true)); Go h (W.call (if b = true then "os.path.exists(_)" else "os.path.lexists(_)") [a.1]) s k
theorem pathExists_only : Only (fun a s R => PathExistsIs W a s (Ret R) (Err R)) (pathExists W) := by same_steps PathExistsIs pathExists []; nx; split <;> rfl
/-- The test of the mode of what the call gives; an OSError or a ValueError of one of these steps is False. -/
def ModeOfIs (test call : String) (args : List O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let h := ExcAny W statErrors (fun _ s => gives (W.bool false)) h
  after st := W.call call args; after m := W.attr "st_mode" st; Go h (W.call test [m]) s k
theorem modeOf_is {t n : String} {a : List O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (modeOf W t (W.call n a) s) k h ↔ ModeOfIs W t n a s k h := by unfold modeOf ModeOfIs; push []
/-- The function of `os.path`; if links are not followed, the test of the mode of `stat(follow_symlinks=...)`, where an OSError or ValueError is False -/
def PathKindIs (fn test : String) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.truth (a.2.getD (W.bool true)); if b = true then Go h (W.call fn [a.1]) s k else ModeOfIs W test "_.stat(follow_symlinks=_)" [a.1, a.2.getD (W.bool true)] s k h
theorem pathKind_only (fn test : String) : Only (fun a s R => PathKindIs W fn test a s (Ret R) (Err R)) (pathKind W fn test) := by same_steps PathKindIs pathKind [modeOf_is]
/-- The test of the mode of `stat()`, where an OSError or ValueError is False -/
def DeviceIs (test : String) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := ModeOfIs W test "_.stat()" [a] s k h
theorem device_only (test : String) : Only (fun a s R => DeviceIs W test a s (Ret R) (Err R)) (device W test) := by same_steps DeviceIs device [modeOf_is]
/-- The path is asked for its `stat()` first, then the other one; one without such a method (AttributeError) is made a path by `with_segments`. The comparison of the inodes; if that is true, that of the devices. -/
def SamefileIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after st := W.call "_.stat()" [a.1];
  let compare (o : O) (s : U) : Prop := after x := W.attr "st_ino" st; after y := W.attr "st_ino" o; after r := W.call "_ == _" [x, y]; after b := W.truth r; if b = false then gives r else
    after x := W.attr "st_dev" st; after y := W.attr "st_dev" o; Go h (W.call "_ == _" [x, y]) s k
  after o := W.call "_.stat()" [a.2] except "AttributeError" as _e => (after p := W.call "_.with_segments(_)" [a.1, a.2]; after o := W.call "_.stat()" [p]; compare o s); compare o s
theorem samefile_only : Only (fun a s R => SamefileIs W a s (Ret R) (Err R)) (samefile W) := by same_steps SamefileIs samefile []
/-- `io.open` with all six arguments; without a 'b' in the mode the encoding is first what `io.text_encoding` makes of it. The default is mode 'r', buffering -1 and None. -/
def PathOpenIs (a : O × Option O × Option O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, mode, buffering, encoding, errors, newline) := a
  let go (e : O) (s : U) : Prop := Go h (W.call "io.open(_, _, _, _, _, _)" [self, mode.getD (W.s "r"), buffering.getD (W.int (-1)), e, errors.getD W.none, newline.getD W.none]) s k
  after b := W.test "_ in _" [W.s "b", mode.getD (W.s "r")]; if b = true then go (encoding.getD W.none) s else after e := W.call "io.text_encoding(_)" [encoding.getD W.none]; go e s
theorem pathOpen_only : Only (fun a s R => PathOpenIs W a s (Ret R) (Err R)) (pathOpen W) := by
  same_steps PathOpenIs pathOpen []; nx; rename_i b _; cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false]
/-- The file is entered, used once, and closed in any case; the outcome is that of the use, or an exception of the closing. -/
def UseIs (f : O) (use : String) (args : List O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Within W h f s k fun g s k h => Go h (W.call use (g :: args)) s k
/-- The whole contents, from a file opened with mode 'rb' and no buffer -/
def ReadBytesIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after f := W.call "_.open(mode=_, buffering=_)" [a, W.s "rb", W.int 0]; UseIs W f "_.read()" [] s k h
theorem readBytes_only : Only (fun a s R => ReadBytesIs W a s (Ret R) (Err R)) (readBytes W) := by same_steps ReadBytesIs readBytes [UseIs]
/-- The whole contents, from a file opened with mode 'r', the encoding that `io.text_encoding` makes, and errors and newline as they are given -/
def ReadTextIs (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, encoding, errors, newline) := a
  after e := W.call "io.text_encoding(_)" [encoding.getD W.none]; after f := W.call "_.open(mode=_, encoding=_, errors=_, newline=_)" [self, W.s "r", e, errors.getD W.none, newline.getD W.none]; UseIs W f "_.read()" [] s k h
theorem readText_only : Only (fun a s R => ReadTextIs W a s (Ret R) (Err R)) (readText W) := by same_steps ReadTextIs readText [UseIs]
/-- What `write` gives for a memoryview of the data, which is made before the file is opened with mode 'wb' -/
def WriteBytesIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after v := W.call "memoryview(_)" [a.2]; after f := W.call "_.open(mode=_)" [a.1, W.s "wb"]; UseIs W f "_.write(_)" [v] s k h
theorem writeBytes_only : Only (fun a s R => WriteBytesIs W a s (Ret R) (Err R)) (writeBytes W) := by same_steps WriteBytesIs writeBytes [UseIs]
/-- What `write` gives for the data; TypeError for data that are no str, before the file is opened with mode 'w', the encoding that `io.text_encoding` makes, and errors and newline as they are given -/
def WriteTextIs (a : O × O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, data, encoding, errors, newline) := a
  after e := W.call "io.text_encoding(_)" [encoding.getD W.none];
  after b := W.test "isinstance(_, str)" [data]; if b = false then after c := W.attr "__class__" data; after n := W.attr "__name__" c; after n := W.text n; raises "TypeError" (cs "data must be str, not " ++ n) else
  after f := W.call "_.open(mode=_, encoding=_, errors=_, newline=_)" [self, W.s "w", e, errors.getD W.none, newline.getD W.none]; UseIs W f "_.write(_)" [data] s k h
theorem writeText_only : Only (fun a s R => WriteTextIs W a s (Ret R) (Err R)) (writeText W) := by same_steps WriteTextIs writeText [UseIs]
/-- Each text that comes from `paths`, one after the other, is given to the consumer: without its last character if it is longer than the anchor and that character is the separator, else as it is. -/
def FilterSlashIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.attr "parser" a.1; after sep := W.attr "sep" p; after x := W.attr "anchor" a.1; after len := W.num "len(_)" [x];
  For W h (fun (_ : Unit) p s k => let whole (s : U) : Prop := Do W h "yield" [p] s (k ())
    after n := W.num "len(_)" [p]; if n > len then after c := W.call "_[_]" [p, W.int (-1)]; after b := W.test "_ == _" [c, sep]; if b = true then after p := W.call "_[:_]" [p, W.int (-1)]; Do W h "yield" [p] s (k ()) else whole s
    else whole s) a.2 n () s k
theorem filterSlash_only (n : Nat) : Only (fun a s R => FilterSlashIs W n a s (Ret R) (Err R)) (filterSlash W n) := by
  same_steps FilterSlashIs filterSlash []; nx; nx; nx; nx; apply for_iff; intro _ _ _ _; push [yield, ite_false, Bool.false_eq_true]
/-- `with_segments` of the text, with `_str` set to the text and `_info` to a new `_Info` of the path of the entry and the entry -/
def FromEntryIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, entry, t) := a
  after p := W.call "_.with_segments(_)" [self, t]; then! W.setattr "_str" p t; after q := W.attr "path" entry; after i := W.call "_Info(_, _)" [q, entry]; then! W.setattr "_info" p i; gives p
theorem fromEntry_only : Only (fun a s R => FromEntryIs W a s (Ret R) (Err R)) (fromEntry W) := by same_steps FromEntryIs fromEntry []
/-- The directory is read at once, and closed in any case. The result is a generator over the list of entries, by `name` if `str()` of the path is '.', else by `path`; no path is made yet. -/
def IterdirIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after root := W.call "str(_)" [a]; after m := W.call "os.scandir(_)" [root];
  Within W h m s (fun l s => after b := W.test "_ == _" [root, W.s "."]; gives (W.clo (if b = true then "entries by name" else "entries by path") [a, l])) fun it s k h => Go h (W.call "list(_)" [it]) s k
theorem iterdir_only : Only (fun a s R => IterdirIs W a s (Ret R) (Err R)) (iterdir W) := by
  same_steps IterdirIs iterdir []; nx; nx; nx; refine tries_congr (fun _ _ => ?_) fun _ _ => Iff.rfl; nx; nx; split <;> rfl
/-- For each entry, when it is asked for, `_from_dir_entry` of it and this field of it -/
def EntriesIs (field : String) (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  For W h (fun (_ : Unit) e s k => after t := W.attr field e; after p := W.call "_._from_dir_entry(_, _)" [a.1, e, t]; Do W h "yield" [p] s (k ())) a.2 n () s k
theorem entries_only (field : String) (n : Nat) : Only (fun a s R => EntriesIs W field n a s (Ret R) (Err R)) (entries W field n) := by
  same_steps EntriesIs entries []; apply for_iff; intro _ _ _ _; push [yield]
/-- The audit event; the pattern is parsed; a `_StringGlobber` selects by its parts, from the last one on, at the text of the path joined with ''. The case matters if that is asked for, and then all is read by scandir; for None it
matters if the parser is posixpath. `**` goes through links only if that is asked for. The results are lazy: for the path '.' the first two characters are taken away; for a pattern with a slash at the end the last one,
and for one that ends with `**` a slash at the end; each is made a path. -/
def GlobIs (a : O × O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, pattern, c, links) := a
  let mapped (n : String) (l : O) (s : U) (k : O → U → Prop) : Prop := after f := W.attr n self; Go h (W.call "map(_, _)" [f, l]) s k
  let paths (parts l : O) (s : U) : Prop :=
    after x := W.call "_[_]" [parts, W.int (-1)]; after b := W.test "_ == _" [x, W.s ""]; if b = true then mapped "_remove_trailing_slash" l s fun l s => mapped "_from_parsed_string" l s k else
    after x := W.call "_[_]" [parts, W.int (-1)]; after b := W.test "_ == _" [x, W.s "**"]; if b = true then after l := W.call "_._filter_trailing_slash(_)" [self, l]; mapped "_from_parsed_string" l s k else mapped "_from_parsed_string" l s k
  let select (c pedantic : O) (s : U) : Prop :=
    after parts := W.call "_._parse_pattern(_)" [self, pattern]; after b := W.truth (links.getD (W.bool false)); after p := W.attr "parser" self; after sep := W.attr "sep" p;
    after g := W.call "_StringGlobber(_, _, _, _)" [sep, c, pedantic, if b = true then W.bool true else W.glob "_no_recurse_symlinks"];
    after r := W.call "_[::-1]" [parts]; after select := W.call "_.selector(_)" [g, r]; after root := W.call "str(_)" [self]; after p := W.attr "parser" self; after x := W.call "_.join(_, _)" [p, root, W.s ""];
    after l := W.call "_(_)" [select, x]; after b := W.test "_ == _" [root, W.s "."]; if b = true then mapped "_remove_leading_dot" l s (paths parts) else paths parts l s
  then! W.call "sys.audit(_, _, _)" [W.s "pathlib.Path.glob", self, pattern];
  if W.isNone (c.getD W.none) = true then after p := W.attr "parser" self; select (W.bool (W.same p (W.glob "posixpath"))) (W.bool false) s else select (c.getD W.none) (W.bool true) s
theorem glob_only : Only (fun a s R => GlobIs W a s (Ret R) (Err R)) (glob W) := by
  same_steps GlobIs glob []; nx; split
  · nx; nx; nx; split <;> rfl
  · nx; nx; split <;> rfl
/-- The audit event, then `glob` of `**` and the pattern, joined by the parser, with both options -/
def RglobIs (a : O × O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, pattern, c, links) := a
  then! W.call "sys.audit(_, _, _)" [W.s "pathlib.Path.rglob", self, pattern]; after p := W.attr "parser" self; after x := W.call "_.join(_, _)" [p, W.s "**", pattern];
  Go h (W.call "_.glob(_, case_sensitive=_, recurse_symlinks=_)" [self, x, c.getD W.none, links.getD (W.bool false)]) s k
theorem rglob_only : Only (fun a s R => RglobIs W a s (Ret R) (Err R)) (rglob W) := by same_steps RglobIs rglob []
/-- The audit event, then `os.walk` of the text of the path, which counts links as files if links are not followed. For each of its results the directory as a path (for the path '.' without the first two characters of its text)
and the same two lists are given to the consumer, before `os.walk` goes on. -/
def WalkIs (n : Nat) (a : O × Option O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, top, onError, follow) := a
  let follow := follow.getD (W.bool false)
  then! W.call "sys.audit(_, _, _, _)" [W.s "pathlib.Path.walk", self, onError.getD W.none, follow]; after root := W.call "str(_)" [self]; after b := W.truth follow;
  after it := W.call "os.walk(_, _, _, _)" [root, top.getD (W.bool true), onError.getD W.none, if b = true then follow else W.glob "os._walk_symlinks_as_files"];
  For W h (fun (_ : Unit) x s k => after x := W.triple x;
    let give (t : O) (s : U) : Prop := after p := W.call "_._from_parsed_string(_)" [self, t]; Do W h "yield" [W.tup [p, x.2.1, x.2.2]] s (k ())
    after b := W.test "_ == _" [root, W.s "."]; if b = true then after t := W.call "_[_:]" [x.1, W.int 2]; give t s else give x.1 s) it n () s k
theorem walk_only (n : Nat) : Only (fun a s R => WalkIs W n a s (Ret R) (Err R)) (walk W n) := by
  same_steps WalkIs walk []; nx; nx; nx
  rename_i b _; cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false] <;> (nx; apply for_iff; intro _ _ _ _; push [yield])
/-- An absolute path itself. With a root (on Windows), the path with the drive of the working directory. Else the working directory, of the drive of the path if it has one, with the names of the path after its own; for a path
without names the text of that directory is kept as it is. -/
def AbsoluteIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let make (d r t : O) (s : U) : Prop := Go h (W.call "_._from_parsed_parts(_, _, _)" [a, d, r, t]) s k
  ask b := "_.is_absolute()" [a]; if b = true then gives a else
  after r := W.attr "root" a; after b := W.truth r; if b = true then after c := W.call "os.getcwd()" []; after x := W.call "os.path.splitroot(_)" [c]; after d := W.call "_[_]" [x, W.int 0]; after r := W.attr "root" a; after t := W.attr "_tail" a; make d r t s else
  let go (c : O) (s : U) : Prop :=
    after t := W.attr "_tail" a; after b := W.truth t; if b = false then Go h (W.call "_._from_parsed_string(_)" [a, c]) s k else
    after x := W.call "os.path.splitroot(_)" [c]; after x := W.triple x; after b := W.truth x.2.2; if b = false then after t := W.attr "_tail" a; make x.1 x.2.1 t s else
    after p := W.attr "parser" a; after sep := W.attr "sep" p; after l := W.call "_.split(_)" [x.2.2, sep]; after l := W.items l; after t := W.attr "_tail" a; after t := W.items t; make x.1 x.2.1 (W.lst (l ++ t)) s
  after d := W.attr "drive" a; after b := W.truth d; if b = true then after d := W.attr "drive" a; after c := W.call "os.path.abspath(_)" [d]; go c s else after c := W.call "os.getcwd()" []; go c s
theorem absolute_only : Only (fun a s R => AbsoluteIs W a s (Ret R) (Err R)) (absolute W) := by same_steps AbsoluteIs absolute []
/-- The class, called with the working directory; the text of that is kept in `_str`. -/
def CwdIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after d := W.call "os.getcwd()" []; after p := W.call "_(_)" [a, d]; then! W.setattr "_str" p d; gives p
theorem cwd_only : Only (fun a s R => CwdIs W a s (Ret R) (Err R)) (cwd W) := by same_steps CwdIs cwd []
/-- `with_segments` of `os.path.realpath` of the path, strict only if that is asked for -/
def ResolveIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after t := W.call "os.path.realpath(_, strict=_)" [a.1, a.2.getD (W.bool false)]; Go h (W.call "_.with_segments(_)" [a.1, t]) s k
theorem resolve_only : Only (fun a s R => ResolveIs W a s (Ret R) (Err R)) (resolve W) := by same_steps ResolveIs resolve []
/-- The number in this field of `stat(follow_symlinks=...)`, looked up in the database; the name in the record -/
def OwnerOfIs (id fn name : String) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after st := W.call "_.stat(follow_symlinks=_)" [a.1, a.2.getD (W.bool true)]; after i := W.attr id st; after r := W.call fn [i]; Go h (W.attr name r) s k
theorem ownerOf_only (id fn name : String) : Only (fun a s R => OwnerOfIs W id fn name a s (Ret R) (Err R)) (ownerOf W id fn name) := by same_steps OwnerOfIs ownerOf []
/-- UnsupportedOperation: the name of the type of the path, the name of the method, and that it is unsupported on this system. No other argument is looked at. -/
def UnsupportedIs (fn : String) (a : O) (s : U) (_ : O → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.call "type(_)" [a]; after n := W.attr "__name__" c; after n := W.text n; raises "UnsupportedOperation" (n ++ cs fn ++ cs " is unsupported on this system")
theorem unsupported_only (fn : String) : Only (fun a s R => UnsupportedIs W fn a s (Ret R) (Err R)) (unsupported W fn) := by same_steps UnsupportedIs unsupported []
/-- `with_segments` of the text of the link -/
def ReadlinkIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after t := W.call "os.readlink(_)" [a]; Go h (W.call "_.with_segments(_)" [a, t]) s k
theorem readlink_only : Only (fun a s R => ReadlinkIs W a s (Ret R) (Err R)) (readlink W) := by same_steps ReadlinkIs readlink []
/-- With `exist_ok` the times of the file are set to now, and that is all unless it raises OSError. Then the file is opened for writing and made, without `exist_ok` only if it is new (O_EXCL), and closed. The mode is 0o666 if
none is given. -/
def TouchIs (a : O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, mode, ok) := a
  let ok := ok.getD (W.bool true)
  let make (s : U) : Prop := after b := W.truth ok; after fd := W.call "os.open(_, _, _)" [self, W.glob (if b = true then "os.O_CREAT | os.O_WRONLY" else "os.O_CREAT | os.O_WRONLY | os.O_EXCL"), mode.getD (W.int 438)]; Do W h "os.close(_)" [fd] s (k ())
  after b := W.truth ok; if b = true then Go (Exc W "OSError" (fun _ s => make s) h) (W.call "os.utime(_, _)" [self, W.none]) s fun _ s => gives () else make s
theorem touch_only : Only (fun a s R => TouchIs W a s (Ret R) (Err R)) (touch W) := by
  have E (self mode : O) (h : O → U → Prop) (k : Unit → U → Prop) (b : Bool) (s : U) : Tries (W.call "os.open(_, _, _)" [self, W.glob (if b = true then "os.O_CREAT | os.O_WRONLY" else "os.O_CREAT | os.O_WRONLY | os.O_EXCL"), mode] s) (fun fd s => Tries (W.call "os.close(_)" [fd] s) (fun _ s => k () s) h) h ↔
      if b = false then Tries (W.call "os.open(_, _, _)" [self, W.glob "os.O_CREAT | os.O_WRONLY | os.O_EXCL", mode] s) (fun fd s => Tries (W.call "os.close(_)" [fd] s) (fun _ s => k () s) h) h
      else Tries (W.call "os.open(_, _, _)" [self, W.glob "os.O_CREAT | os.O_WRONLY", mode] s) (fun fd s => Tries (W.call "os.close(_)" [fd] s) (fun _ s => k () s) h) h := by cases b <;> rfl
  same_steps TouchIs touch [E]
/-- `os.mkdir`. FileNotFoundError: it goes on without `parents`, and for a path that is its own parent; else the parent is made with `parents` and `exist_ok` true, with the mode for parents if there is one, and then the path
with the same mode and `exist_ok`, without `parents`. Any other OSError goes on, but for `exist_ok` and a path that is a directory. The mode is 0o777 if none is given. -/
def MkdirIs (a : O × Option O × Option O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, mode, parents, ok, pmode) := a
  let mode := mode.getD (W.int 511)
  let ok := ok.getD (W.bool false)
  let pmode := pmode.getD W.none
  let again (s : U) : Prop := Do W h "_.mkdir(_, parents=_, exist_ok=_)" [self, mode, W.bool false, ok] s (k ())
  let missing (e : O) (s : U) : Prop :=
    after b := W.truth (parents.getD (W.bool false)); if b = false then h e s else
    after p := W.attr "parent" self; after b := W.test "_ == _" [p, self]; if b = true then h e s else
    after p := W.attr "parent" self;
    if W.isNone pmode = false then Do W h "_.mkdir(mode=_, parents=_, exist_ok=_, parent_mode=_)" [p, pmode, W.bool true, W.bool true, pmode] s again else Do W h "_.mkdir(parents=_, exist_ok=_)" [p, W.bool true, W.bool true] s again
  let other (e : O) (s : U) : Prop := after b := W.truth ok; if b = false then h e s else ask b := "_.is_dir()" [self]; if b = true then gives () else h e s
  Go (Exc W "FileNotFoundError" missing (Exc W "OSError" other h)) (W.call "os.mkdir(_, _)" [self, mode]) s fun _ s => gives ()
theorem mkdir_only : Only (fun a s R => MkdirIs W a s (Ret R) (Err R)) (mkdir W) := by
  same_steps MkdirIs mkdir [mkdirMissing]; refine tries_congr (fun _ _ => Iff.rfl) fun _ _ => ?_
  split
  · rfl
  · split
    · nx; split
      · rfl
      · nx; nx; rename_i b _; cases b <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
    · rfl
/-- `os.chmod` of the path and the mode, with `follow_symlinks` as it is given, or True -/
def ChmodIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Do W h "os.chmod(_, _, follow_symlinks=_)" [a.1, a.2.1, a.2.2.getD (W.bool true)] s (k ())
theorem chmod_only : Only (fun a s R => ChmodIs W a s (Ret R) (Err R)) (chmod W) := by same_steps ChmodIs chmod []
/-- `chmod` of the path with `follow_symlinks=False` -/
def LchmodIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Do W h "_.chmod(_, follow_symlinks=_)" [a.1, a.2, W.bool false] s (k ())
theorem lchmod_only : Only (fun a s R => LchmodIs W a s (Ret R) (Err R)) (lchmod W) := by same_steps LchmodIs lchmod []
/-- `os.unlink`; with `missing_ok` a FileNotFoundError is passed over, any other exception goes on. -/
def UnlinkIs (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Go (Exc W "FileNotFoundError" (fun e s => after b := W.truth (a.2.getD (W.bool false)); if b = true then gives () else h e s) h) (W.call "os.unlink(_)" [a.1]) s fun _ s => gives ()
theorem unlink_only : Only (fun a s R => UnlinkIs W a s (Ret R) (Err R)) (unlink W) := by
  same_steps UnlinkIs unlink []; refine tries_congr (fun _ _ => Iff.rfl) fun _ _ => ?_; split
  · nx; rename_i b _; cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false]
  · rfl
/-- `os.rmdir` of the path -/
def RmdirIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Do W h "os.rmdir(_)" [a] s (k ())
theorem rmdir_only : Only (fun a s R => RmdirIs W a s (Ret R) (Err R)) (rmdir W) := by same_steps RmdirIs rmdir []
/-- A link or junction is unlinked; a directory goes to `shutil.rmtree`; all else is unlinked. -/
def DeleteIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let one (s : U) : Prop := Do W h "_.unlink()" [a] s (k ())
  ask b := "_.is_symlink()" [a]; if b = true then one s else ask b := "_.is_junction()" [a]; if b = true then one s else ask b := "_.is_dir()" [a]; if b = true then Do W h "shutil.rmtree(_)" [a] s (k ()) else one s
theorem delete_only : Only (fun a s R => DeleteIs W a s (Ret R) (Err R)) (delete W) := by same_steps DeleteIs delete []
/-- The call of the system with both paths; then the target, as a path of the type of this one if it has no `with_segments` -/
def RenameIs (fn : String) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := then! W.call fn [a.1, a.2]; AsPathIs W a.1 a.2 s k h
theorem rename_only (fn : String) : Only (fun a s R => RenameIs W fn a s (Ret R) (Err R)) (renameBy W fn) := by same_steps RenameIs renameBy [asPath_is]
/-- The target, made a path if it is none, must be distinct from the path; then its `_copy_from` with the path and all keywords, and `joinpath()` of the target is the result. -/
def CopyIs (a : O × O × List (String × O)) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  AsPathIs W a.1 a.2.1 s (fun t s => then! W.call "ensure_distinct_paths(_, _)" [a.1, t]; then! W.call (kwCall "_._copy_from(_" a.2.2) (t :: a.1 :: a.2.2.map (·.2)); Go h (W.call "_.joinpath()" [t]) s k) h
theorem copy_only : Only (fun a s R => CopyIs W a s (Ret R) (Err R)) (copy W) := by same_steps CopyIs copy [asPath_is]
/-- The name of the path in the directory: by `/` if that has `with_segments`, else by `with_segments` of the path with both; ValueError if the path has no name -/
def InDirIs (self dir : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after n := W.attr "name" self; after b := W.truth n; if b = false then after r := W.repr self; raises "ValueError" (r ++ cs " has an empty name") else
  after b := W.test "hasattr(_, 'with_segments')" [dir]; if b = true then Go h (W.call "_ / _" [dir, n]) s k else Go h (W.call "_.with_segments(_, _)" [self, dir, n]) s k
theorem inDir_is {a b : O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (inDir W a b s) k h ↔ InDirIs W a b s k h := by unfold inDir InDirIs; push []
/-- `copy` of the path to its name in the directory, with all keywords -/
def CopyIntoIs (a : O × O × List (String × O)) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  InDirIs W a.1 a.2.1 s (fun t s => Go h (W.call (kwCall "_.copy(_" a.2.2) (a.1 :: t :: a.2.2.map (·.2))) s k) h
theorem copyInto_only : Only (fun a s R => CopyIntoIs W a s (Ret R) (Err R)) (copyInto W) := by same_steps CopyIntoIs copyInto [inDir_is]
/-- A link that is not followed is made again. For a directory its children are asked for, then the target is made, then each child is copied to its name in the target with the same options, and then the metadata, if that is asked
for. All else is copied as a file. -/
def CopyFromIs (n : Nat) (a : O × O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, source, follow, keep) := a
  let follow := follow.getD (W.bool true)
  let keep := keep.getD (W.bool false)
  let rest (s : U) : Prop := after i := W.attr "info" source; ask b := "_.is_dir()" [i];
    if b = false then Do W h "_._copy_from_file(_, _)" [self, source, keep] s (k ()) else
    after it := W.call "_.iterdir()" [source]; then! W.call "os.mkdir(_)" [self];
    For W h (fun (_ : Unit) c s k => after n := W.attr "name" c; after p := W.call "_.joinpath(_)" [self, n]; Do W h "_._copy_from(_, _, _)" [p, c, follow, keep] s (k ())) it n () s fun _ s =>
    after b := W.truth keep; if b = true then after i := W.attr "info" source; Do W h "_copy_info(_, _)" [i, self] s (k ()) else gives ()
  after b := W.truth follow; if b = true then rest s else after i := W.attr "info" source; ask b := "_.is_symlink()" [i]; if b = true then Do W h "_._copy_from_symlink(_, _)" [self, source, keep] s (k ()) else rest s
theorem copyFrom_only (n : Nat) : Only (fun a s R => CopyFromIs W n a s (Ret R) (Err R)) (copyFrom W n) := by
  have F (self f m : O) (h : O → U → Prop) (it : O) (s : U) (k : Unit → U → Prop) := for_iff (W := W) (h := h)
    (step := fun (_ : Unit) c s k => after n := W.attr "name" c; after p := W.call "_.joinpath(_)" [self, n]; Do W h "_._copy_from(_, _, _)" [p, c, f, m] s (k ()))
    (body := fun _ c => do
      let p ← W.call "_.joinpath(_)" [self, ← W.attr "name" c]
      do_ W "_._copy_from(_, _, _)" [p, c, f, m]) (fun _ _ _ _ => by push []) it n () s k
  have G (b : Bool) (p q : Prop) : (if b = false then p else q) ↔ if b = true then q else p := by cases b <;> rfl
  intro ⟨a, b, c, d⟩ s R; rw [run_iff]; unfold CopyFromIs copyFrom
  simp only [tries_bind, tries_ite, tries_pure, ← F]; push [G, ite_false, Bool.false_eq_true]
/-- Both must be different files; the source is opened by `vfsopen`, then the target for writing, the data copied, and both closed in any case, the target first; then the metadata, if that is asked for. -/
def CopyFromFileIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, source, keep) := a
  then! W.call "ensure_different_files(_, _)" [source, self]; after f := W.call "vfsopen(_, _)" [source, W.s "rb"];
  Within W h f s (fun (_ : Unit) s => after b := W.truth (keep.getD (W.bool false)); if b = true then after i := W.attr "info" source; Do W h "_copy_info(_, _)" [i, self] s (k ()) else gives ()) fun f s k h =>
    after g := W.call "open(_, _)" [self, W.s "wb"]; Within W h g s k fun g s k h => Do W h "copyfileobj(_, _)" [f, g] s (k ())
theorem copyFromFile_only : Only (fun a s R => CopyFromFileIs W a s (Ret R) (Err R)) (copyFromFile W) := by same_steps CopyFromFileIs copyFromFile []
/-- `copyfile2` of what `os.fspath` gives for the source and of the text of the path; where that raises TypeError the general function with the same arguments -/
def CopyFromFileNtIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, source, keep) := a
  after p := W.call "os.fspath(_)" [source] except "TypeError" as _e => Do W h "_._copy_from_file_fallback(_, _)" [self, source, keep.getD (W.bool false)] s (k ());
  after t := W.call "str(_)" [self]; Do W h "copyfile2(_, _)" [p, t] s (k ())
theorem copyFromFileNt_only : Only (fun a s R => CopyFromFileNtIs W a s (Ret R) (Err R)) (copyFromFileNt W) := by same_steps CopyFromFileNtIs copyFromFileNt []
/-- A link with the text of the source is made at the path, on Windows told whether the source is a directory; then the metadata of the link itself, if that is asked for. -/
def CopyFromLinkIs (nt : Bool) (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, source, keep) := a
  let rest (s : U) : Prop := after b := W.truth (keep.getD (W.bool false)); if b = true then after i := W.attr "info" source; Do W h "_copy_info(_, _, follow_symlinks=_)" [i, self, W.bool false] s (k ()) else gives ()
  after l := W.call "_.readlink()" [source]; after t := W.call "vfspath(_)" [l];
  match nt with
  | true => after i := W.attr "info" source; after d := W.call "_.is_dir()" [i]; Do W h "os.symlink(_, _, _)" [t, self, d] s rest
  | false => Do W h "os.symlink(_, _)" [t, self] s rest
theorem copyFromLink_only (nt : Bool) : Only (fun a s R => CopyFromLinkIs W nt a s (Ret R) (Err R)) (copyFromLink W nt) := by cases nt <;> same_steps CopyFromLinkIs copyFromLink []
/-- `os.replace` to the target, made a path by `with_segments`, after a check that both are different files; `joinpath()` of the target is the result. If `with_segments` raises TypeError, or `os.replace` an OSError with EXDEV,
the path is copied with its links and metadata, then deleted, and the result is that of the copy. -/
def MoveIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let slow (t : O) (s : U) : Prop := after r := W.call "_.copy(_, follow_symlinks=_, preserve_metadata=_)" [a.1, t, W.bool false, W.bool true]; then! W.call "_._delete()" [a.1]; gives r
  after t := W.call "_.with_segments(_)" [a.1, a.2] except "TypeError" as _e => slow a.2 s;
  then! W.call "ensure_different_files(_, _)" [a.1, t]; Go (ErrnoIs W [18] (fun _ s => slow t s) h) (W.call "os.replace(_, _)" [a.1, t]) s fun _ s => Go h (W.call "_.joinpath()" [t]) s k
theorem move_only : Only (fun a s R => MoveIs W a s (Ret R) (Err R)) (move W) := by
  have M (self t : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Tries (moveSlow W self t s) k h ↔
      Tries (W.call "_.copy(_, follow_symlinks=_, preserve_metadata=_)" [self, t, W.bool false, W.bool true] s) (fun r s => Tries (W.call "_._delete()" [self] s) (fun _ s => k r s) h) h := by unfold moveSlow; push []
  intro ⟨a, b⟩ s R; rw [run_iff]; unfold MoveIs move
  push [M, ErrnoIs, errnoIn]; refine tries_congr (fun _ _ => ?_) fun _ _ => Iff.rfl
  nx; refine tries_congr (fun _ _ => by simp only [ite_true]) fun _ _ => ?_
  split
  · nx; split
    · rename_i x; simp only [x, Bool.true_eq_false, Bool.false_eq_true, ite_false, tries_pure]
    · rename_i x; rw [Bool.not_eq_true] at x; simp only [x, ite_true]
  · rfl
/-- `move` of the path to its name in the directory -/
def MoveIntoIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := InDirIs W a.1 a.2 s (fun t s => Go h (W.call "_.move(_)" [a.1, t]) s k) h
theorem moveInto_only : Only (fun a s R => MoveIntoIs W a s (Ret R) (Err R)) (moveInto W) := by same_steps MoveIntoIs moveInto [inDir_is]
/-- `os.symlink` with the target first, then the path, and whether the target is a directory (False if that is not given) -/
def SymlinkToIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Do W h "os.symlink(_, _, _)" [a.2.1, a.1, a.2.2.getD (W.bool false)] s (k ())
theorem symlinkTo_only : Only (fun a s R => SymlinkToIs W a s (Ret R) (Err R)) (symlinkTo W) := by same_steps SymlinkToIs symlinkTo []
/-- `os.link` with the target first, then the path -/
def HardlinkToIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Do W h "os.link(_, _)" [a.2, a.1] s (k ())
theorem hardlinkTo_only : Only (fun a s R => HardlinkToIs W a s (Ret R) (Err R)) (hardlinkTo W) := by same_steps HardlinkToIs hardlinkTo []
/-- The path itself if it has a drive, a root or no names, or its first name does not start with '~'. Else `os.path.expanduser` of the first name; RuntimeError if that still starts with '~'; else the path of its parts, with the
other names after its tail. -/
def ExpanduserIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.attr "drive" a; after b := W.truth d; if b = true then gives a else after r := W.attr "root" a; after b := W.truth r; if b = true then gives a else after t := W.attr "_tail" a; after b := W.truth t; if b = false then gives a else
  after t := W.attr "_tail" a; after n := W.call "_[_]" [t, W.int 0]; after c := W.call "_[:_]" [n, W.int 1]; after b := W.test "_ == _" [c, W.s "~"]; if b = false then gives a else
  after t := W.attr "_tail" a; after n := W.call "_[_]" [t, W.int 0]; after d := W.call "os.path.expanduser(_)" [n]; after c := W.call "_[:_]" [d, W.int 1]; after b := W.test "_ == _" [c, W.s "~"];
  if b = true then raises "RuntimeError" (cs "Could not determine home directory.") else
  after r := W.call "_._parse_path(_)" [a, d]; after r := W.triple r; after t := W.attr "_tail" a; after t := W.call "_[_:]" [t, W.int 1]; after t := W.call "_ + _" [r.2.2, t]; Go h (W.call "_._from_parsed_parts(_, _, _)" [a, r.1, r.2.1, t]) s k
theorem expanduser_only : Only (fun a s R => ExpanduserIs W a s (Ret R) (Err R)) (expanduser W) := by same_steps ExpanduserIs expanduser [hasHome]
/-- The class, called with `os.path.expanduser('~')`; RuntimeError if that is '~' -/
def HomeIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.call "os.path.expanduser(_)" [W.s "~"]; after b := W.test "_ == _" [d, W.s "~"]; if b = true then raises "RuntimeError" (cs "Could not determine home directory.") else Go h (W.call "_(_)" [a, d]) s k
theorem home_only : Only (fun a s R => HomeIs W a s (Ret R) (Err R)) (home W) := by same_steps HomeIs home []
/-- `pathname2url` of `str()` of the path, with the scheme; ValueError for a path that is not absolute -/
def AsUriIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ask b := "_.is_absolute()" [a]; if b = false then raises "ValueError" (cs "relative paths can't be expressed as file URIs") else
  then! W.call "from urllib.request import pathname2url" []; after t := W.call "str(_)" [a]; Go h (W.call "pathname2url(_, add_scheme=_)" [t, W.bool true]) s k
theorem asUri_only : Only (fun a s R => AsUriIs W a s (Ret R) (Err R)) (asUri W) := by same_steps AsUriIs asUri []
/-- The class, called with `url2pathname` of the URI, which must have the scheme. A URLError of either is ValueError with its reason; ValueError too if the path is not absolute. -/
def FromUriIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let bad : O → U → Prop := Exc W "URLError" (fun e s => after r := W.attr "reason" e; h (W.exc "ValueError" [r]) s) h
  then! W.call "from urllib.error import URLError" []; then! W.call "from urllib.request import url2pathname" [];
  Go bad (W.call "url2pathname(_, require_scheme=_)" [a.2, W.bool true]) s fun t s => Go bad (W.call "_(_)" [a.1, t]) s fun p s =>
  ask b := "_.is_absolute()" [p]; if b = false then after r := W.repr a.2; raises "ValueError" (cs "URI is not absolute: " ++ r) else gives p
theorem fromUri_only : Only (fun a s R => FromUriIs W a s (Ret R) (Err R)) (fromUri W) := by same_steps FromUriIs fromUri []
/-- UnsupportedOperation with the name of the class. No other argument is looked at. -/
def WrongSystemIs (a : O) (s : U) (_ : O → U → Prop) (h : O → U → Prop) : Prop := after n := W.attr "__name__" a; after n := W.repr n; raises "UnsupportedOperation" (cs "cannot instantiate " ++ n ++ cs " on your system")
theorem wrongSystem_only : Only (fun a s R => WrongSystemIs W a s (Ret R) (Err R)) (wrongSystem W) := by same_steps WrongSystemIs wrongSystem []
end
end PyLean.TextLibs.Pl
