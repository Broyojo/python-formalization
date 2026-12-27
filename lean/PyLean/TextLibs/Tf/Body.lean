import PyLean.TextLibs.Sh.Base

/-!
# Lib/tempfile.py

The bodies of the file in the world of Sh/Base.lean: everything outside of a function, the globals of the module too, is a step that is named by its source text and gives any object or raises any object.
Line numbers are those of Lib/tempfile.py of 3.15.2.
-/

namespace PyLean.TextLibs.Tf

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_ok tries_error tries_congr cs)

section
variable {U O α : Type} {s : U} {k : α → U → Prop} {h : O → U → Prop}
/-- `except:` -/
def onAll (g : O → M U O α) (e : O) : Option (M U O α) := some (g e)
theorem tries_onAll {m : M U O α} {g : O → M U O α} : Tries (tryX m (onAll g) s) k h ↔ Tries (m s) k fun e s => Tries (g e s) k h := by
  unfold tryX onAll; rcases m s with ⟨e | a, s1⟩
  · rw [tries_error]
  · dsimp only; rw [tries_ok, tries_ok]
/-- Three `except` clauses -/
def on3 (W : World U O) (c : String) (g : O → M U O α) (c' : String) (g' : O → M U O α) (d : String) (i : O → M U O α) (e : O) : Option (M U O α) := if W.isExc c e = true then some (g e) else on2 W c' g' d i e
theorem tries_on3 {W : World U O} {c c' d : String} {g g' i : O → M U O α} {m : M U O α} : Tries (tryX m (on3 W c g c' g' d i) s) k h ↔
    Tries (m s) k fun e s => if W.isExc c e = true then Tries (g e s) k h else if W.isExc c' e = true then Tries (g' e s) k h else if W.isExc d e = true then Tries (i e s) k h else h e s := by
  unfold tryX on3 on2 on
  rcases m s with ⟨e | a, s1⟩
  · rw [tries_error]; dsimp only; by_cases x : W.isExc c e = true
    · rw [ite_eq_left x, ite_eq_left x]
    · rw [ite_eq_right x, ite_eq_right x]; by_cases x : W.isExc c' e = true
      · rw [ite_eq_left x, ite_eq_left x]
      · rw [ite_eq_right x, ite_eq_right x]; by_cases x : W.isExc d e = true
        · rw [ite_eq_left x, ite_eq_left x]
        · rw [ite_eq_right x, ite_eq_right x]; exact tries_error _ _ _ _
  · dsimp only; rw [tries_ok, tries_ok]
end
macro "pusht" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| pushV [tries_onAll, tries_on3, Bool.false_eq_true, ite_false, ite_true, $l,*])

section
variable {U O : Type} (W : World U O)

/-! ### Names and directories -/

/-- `_exists(fn)`, :78-84 -/
def exists_ (fn : O) : M U O O := tryX (do do_ W "_os.lstat(_)" [fn]; return W.bool true) (on W "OSError" fun _ => return W.bool false)
/-- `_infer_return_type(*args)`, :87-113; the type so far: None, str (false) or bytes (true) -/
def mixed : T := cs "Can't mix bytes and non-bytes in path components."
def inferArg (ty : Option Bool) (arg : O) : M U O (Option Bool) := do
  if W.isNone arg = true then return ty else
  let arg ← (do if (← W.test "isinstance(_, _os.PathLike)" [arg]) = true then W.call "_os.fspath(_)" [arg] else return arg)
  if (← W.test "isinstance(_, bytes)" [arg]) = true then if ty = some false then fail W "TypeError" mixed else return some true
  else if ty = some true then fail W "TypeError" mixed else return some false
def infer (args : List O) : M U O O := do
  match ← eachX (inferArg W) args none with
  | some b => return W.glob (if b = true then "bytes" else "str")
  | none =>
    if W.isNone (← W.call "tempdir" []) = true then return W.glob "str" else
    if (← W.test "isinstance(_, str)" [← W.call "tempdir" []]) = true then return W.glob "str" else return W.glob "bytes"
/-- `_sanitize_params(prefix, suffix, dir)`, :116-131 -/
def sanitize (pre suf dir : O) : M U O O := do
  let t ← W.call "_infer_return_type(_, _, _)" [pre, suf, dir]
  let suf ← (do if W.isNone suf = true then W.call "_()" [t] else return suf)
  let pre ← (do if W.isNone pre = true then if W.same t (W.glob "str") = true then W.call "template" [] else W.call "_os.fsencode(_)" [← W.call "template" []] else return pre)
  let dir ← (do if W.isNone dir = true then if W.same t (W.glob "str") = true then W.call "gettempdir()" [] else W.call "gettempdirb()" [] else return dir)
  return W.tup [pre, suf, dir, t]
/-- `_RandomNameSequence.rng`, :145-150 -/
def rng (self : O) : M U O O := do
  let pid ← W.call "_os.getpid()" []
  if (← W.test "_ != _" [pid, ← W.call "getattr(_, '_rng_pid', None)" [self]]) = true then
    W.setattr "_rng" self (← W.call "_Random()" [])
    W.setattr "_rng_pid" self pid
    W.attr "_rng" self
  else W.attr "_rng" self
/-- `_RandomNameSequence.__iter__`, :152-153 -/
def seqIter (self : O) : M U O O := return self
/-- `_RandomNameSequence.__next__`, :155-156; `key` is the text of a str -/
def seqNext (key : O → T) (self : O) : M U O O := do
  let r ← W.attr "rng" self
  let l ← W.items (← W.call "_.choices(_, k=_)" [r, ← W.attr "characters" self, W.int 8])
  return W.str (l.flatMap key)
/-- `_candidate_tempdir_list()`, :158-183 -/
def envDir (l : List O) (n : String) : M U O (List O) := do let d ← W.call "_os.getenv(_)" [W.str (cs n)]; if (← W.truth d) = true then return l ++ [d] else return l
def candidates : M U O O := do
  let l ← eachX (envDir W) ["TMPDIR", "TEMP", "TMP"] []
  let l ← (do
    if (← W.test "_os.name == 'nt'" []) = true then
      let a ← W.call "_os.path.expanduser(_)" [W.str (cs "~\\AppData\\Local\\Temp")]
      let b ← W.call "_os.path.expandvars(_)" [W.str (cs "%SYSTEMROOT%\\Temp")]
      return l ++ [a, b, W.str (cs "c:\\temp"), W.str (cs "c:\\tmp"), W.str (cs "\\temp"), W.str (cs "\\tmp")]
    else return l ++ [W.str (cs "/tmp"), W.str (cs "/var/tmp"), W.str (cs "/usr/tmp")])
  let d ← tryX (W.call "_os.getcwd()" []) (onAny W ["AttributeError", "OSError"] fun _ => W.call "_os.curdir" [])
  return W.lst (l ++ [d])
/-- `_os.name == 'nt' and _os.path.isdir(dir)` -/
def ntDir (dir : O) : M U O Bool := do if (← W.test "_os.name == 'nt'" []) = true then asks W "_os.path.isdir(_)" [dir] else return false
/-- `_get_default_tempdir(dirlist)`, :185-225: one name in a directory; the end of the loop over the names with the directory, or without one -/
def tryName (namer dir : O) (_ : Unit) (_ : Nat) : M U O (Unit ⊕ Option O) := do
  let file ← W.call "_os.path.join(_, _)" [dir, ← W.call "next(_)" [namer]]
  tryX (do
      let fd ← W.call "_os.open(_, _, _)" [file, ← W.call "_bin_openflags" [], W.int 384]
      finallyX (finallyX (do_ W "_os.write(_, _)" [fd, W.glob "b'blat'"]) (do_ W "_os.close(_)" [fd])) (do_ W "_os.unlink(_)" [file])
      return .inr (some dir))
    (on3 W "FileExistsError" (fun _ => return .inl ()) "PermissionError" (fun _ => do if (← ntDir W dir) = true then return .inl () else return .inr none) "OSError" fun _ => return .inr none)
def tryDir (n : Nat) (namer : O) (_ : Unit) (dir : O) : M U O (Unit ⊕ O) := do
  let dir ← (do if (← W.test "_ != _" [dir, ← W.call "_os.curdir" []]) = true then W.call "_os.path.abspath(_)" [dir] else return dir)
  match ← seekX (tryName W namer dir) (List.range n) () with
  | some (some d) => return .inr d
  | _ => return .inl ()
def defaultDir (n : Nat) (dirlist : O) : M U O O := do
  let namer ← W.call "_RandomNameSequence()" []
  let dirlist ← (do if W.isNone dirlist = true then W.call "_candidate_tempdir_list()" [] else return dirlist)
  match ← seekX (tryDir W n namer) (← W.items dirlist) () with
  | some d => return d
  | none => raise (W.exc "FileNotFoundError" [W.glob "_errno.ENOENT", W.str (cs "No usable temporary directory found in " ++ (← W.text dirlist))])
/-- `global g; if g is None: with the lock, if it is None still: g = make()`; then `g` -/
def once (g make : String) : M U O O := do
  if W.isNone (← W.call g []) = true then
    do_ W "_once_lock.acquire()" []
    finallyX (do if W.isNone (← W.call g []) = true then do_ W (g ++ " = _") [← W.call make []] else return ()) (do_ W "_once_lock.release()" [])
    W.call g []
  else W.call g []
/-- `_get_candidate_names()`, :229-240, and `_gettempdir()`, :352-362 -/
def candidateNames : M U O O := once W "_name_sequence" "_RandomNameSequence()"
def gettempdir_ : M U O O := once W "tempdir" "_get_default_tempdir()"
/-- The names for a type, :247-249 and :426-428 -/
def namesFor (t : O) : M U O O := do let l ← W.call "_get_candidate_names()" []; if W.same t (W.glob "bytes") = true then W.call "map(_, _)" [W.glob "_os.fsencode", l] else return l
/-- `pre + name + suf` with the next name -/
def nextFile (names dir pre suf : O) : M U O O := do let n ← W.call "next(_)" [names]; W.call "_os.path.join(_, _)" [dir, ← W.call "_ + _" [← W.call "_ + _" [pre, n], suf]]
/-- A pass: a name that is there, and on Windows a PermissionError in a directory, but not in the last pass, leads to the next one. -/
def attempt (n : Nat) (dir : O) (i : Nat) (m : M U O O) : M U O (Unit ⊕ O) := tryX (do return .inr (← m)) (on2 W "FileExistsError" (fun _ => return .inl ()) "PermissionError" fun e => do
  if (← ntDir W dir) = true then if i + 1 < n then return .inl () else raise e else raise e)
/-- The value of the first pass that has one -/
def orNone (text : String) (r : Option O) : M U O O := match r with | some x => return x | none => raise (W.exc "FileExistsError" [W.glob "_errno.EEXIST", W.str (cs text)])
/-- `_mkstemp_inner(dir, pre, suf, flags, output_type)`, :243-268 -/
def stempPass (n : Nat) (names dir pre suf flags : O) (_ : Unit) (i : Nat) : M U O (Unit ⊕ O) := do
  let file ← nextFile W names dir pre suf
  do_ W "_sys.audit(_, _)" [W.str (cs "tempfile.mkstemp"), file]
  attempt W n dir i (do return W.tup [← W.call "_os.open(_, _, _)" [file, flags, W.int 384], file])
def mkstempInner (n : Nat) (dir pre suf flags t : O) : M U O O := do
  let dir ← W.call "_os.path.abspath(_)" [dir]
  let names ← namesFor W t
  orNone W "No usable temporary file name found" (← seekX (stempPass W n names dir pre suf flags) (List.range n) ())
/-- `gettempprefix()`, :342-344; `gettempprefixb()`, :346-348; `gettempdir()`, :364-366; `gettempdirb()`, :368-370 -/
def coded (f g : String) : M U O O := do W.call f [← W.call g []]
/-- `a, b, c, d = x` -/
def four (x : O) : M U O (O × O × O × O) := do
  match ← W.items x with
  | [a, b, c, d] => return (a, b, c, d)
  | l => fail W "ValueError" (cs (if l.length < 4 then "not enough values to unpack (expected 4, got " else "too many values to unpack (expected 4, got ") ++ cs (toString l.length) ++ cs ")")
/-- `mkstemp(suffix, prefix, dir, text)`, :372-408 -/
def mkstemp (suf pre dir text : O) : M U O O := do
  let (pre, suf, dir, t) ← four W (← W.call "_sanitize_params(_, _, _)" [pre, suf, dir])
  let flags ← (do if (← W.truth text) = true then W.call "_text_openflags" [] else W.call "_bin_openflags" [])
  W.call "_mkstemp_inner(_, _, _, _, _)" [dir, pre, suf, flags, t]
/-- `mkdtemp(suffix, prefix, dir)`, :411-453. The `abspath` at the end is outside of the `try`. -/
def dtempPass (n : Nat) (names dir pre suf : O) (_ : Unit) (i : Nat) : M U O (Unit ⊕ O) := do
  let file ← nextFile W names dir pre suf
  do_ W "_sys.audit(_, _)" [W.str (cs "tempfile.mkdtemp"), file]
  match ← attempt W n dir i (do do_ W "_os.mkdir(_, _)" [file, W.int 448]; return file) with
  | .inl _ => return .inl ()
  | .inr f => return .inr (← W.call "_os.path.abspath(_)" [f])
def mkdtemp (n : Nat) (suf pre dir : O) : M U O O := do
  let (pre, suf, dir, t) ← four W (← W.call "_sanitize_params(_, _, _)" [pre, suf, dir])
  let names ← namesFor W t
  orNone W "No usable temporary directory name found" (← seekX (dtempPass W n names dir pre suf) (List.range n) ())
/-- `mktemp(suffix, prefix, dir)`, :455-484 -/
def tempPass (names dir pre suf : O) (_ : Unit) (_ : Nat) : M U O (Unit ⊕ O) := do
  let file ← nextFile W names dir pre suf
  if (← asks W "_exists(_)" [file]) = true then return .inl () else return .inr file
def mktemp (n : Nat) (suf pre dir : O) : M U O O := do
  let dir ← (do if W.isNone dir = true then W.call "gettempdir()" [] else return dir)
  let names ← W.call "_get_candidate_names()" []
  orNone W "No usable temporary filename found" (← seekX (tempPass W names dir pre suf) (List.range n) ())

/-! ### Flags and modes -/

/-- `_dont_follow_symlinks(func, path, *args)`, :270-275 -/
def dontFollow (func path : O) (args : List O) : M U O Unit := do
  if (← W.test "_ in _os.supports_follow_symlinks" [func]) = true then let _ ← W.callKw func (path :: args) [(W.str (cs "follow_symlinks"), W.bool false)]
  else if (← asks W "_os.path.islink(_)" [path]) = true then return () else let _ ← W.callKw func (path :: args) []
/-- `_resetflags(path)`, :277-283 -/
def resetflags (path : O) : M U O Unit := do
  match ← tryX (do return some (← W.call "_os.chflags" [])) (on W "AttributeError" fun _ => return none) with
  | none => return ()
  | some f => do_ W "_dont_follow_symlinks(_, _, _)" [f, path, W.int 0]
/-- `_resetperms(path)`, :285-287 -/
def resetperms (path : O) : M U O Unit := do
  do_ W "_resetflags(_)" [path]
  do_ W "_dont_follow_symlinks(_, _, _)" [W.glob "_os.chmod", path, W.int 448]
/-- `_resetperms_fd(dir_fd, path)`, :296-302 -/
def resetpermsFd (fd path : O) : M U O Unit := do
  if W.isNone fd = true then do_ W "_resetperms(_)" [path] else
  do_ W "_resetflags(_)" [path]
  do_ W "_os.chmod(_, _)" [fd, W.int 448]
/-- `_resetperms_at(name, dir_fd, path)`, :309-337 -/
def chmodOpen (name fd : O) : M U O Bool := do
  if W.isNone (← W.call "_nofollow_mode" []) = true then return false else
  match ← tryX (do return some (← W.call "_os.open(_, _, dir_fd=_)" [name, ← W.call "_nofollow_mode" [], fd])) (on W "OSError" fun _ => return none) with
  | none => return false
  | some f => finallyX (do_ W "_os.chmod(_, _)" [f, W.int 448]) (do_ W "_os.close(_)" [f]); return true
def resetpermsAt (name fd path : O) : M U O Unit := do
  if W.isNone fd = true then do_ W "_resetperms(_)" [path] else
  do_ W "_resetflags(_)" [path]
  if (← W.test "_ in _os.supports_follow_symlinks" [W.glob "_os.chmod"]) = true then do_ W "_os.chmod(_, _, dir_fd=_, follow_symlinks=_)" [name, W.int 448, fd, W.bool false]
  else if (← chmodOpen W name fd) = true then return () else
    if (← asks W "_stat.S_ISLNK(_)" [← W.attr "st_mode" (← W.call "_os.lstat(_, dir_fd=_)" [name, fd])]) = true then return ()
    else do_ W "_os.chmod(_, _, dir_fd=_)" [name, W.int 448, fd]

/-! ### The closer and the wrapper -/

/-- `_TemporaryFileCloser.__init__`, :495-507 -/
def closerInit (self file name delete onClose message : O) : M U O Unit := do
  W.setattr "file" self file; W.setattr "name" self name; W.setattr "delete" self delete; W.setattr "delete_on_close" self onClose; W.setattr "warn_message" self message
/-- `_TemporaryFileCloser.cleanup`, :509-523 -/
def closerUnlink (self windows unlink : O) : M U O Unit := do
  if (← W.truth (← W.attr "delete" self)) = true then
    if (← (do if (← W.truth windows) = true then W.truth (← W.attr "delete_on_close" self) else return false)) = true then return ()
    else tryX (do do_ W "_(_)" [unlink, ← W.attr "name" self]) (on W "FileNotFoundError" fun _ => return ())
  else return ()
def closerCleanup (self windows unlink : O) : M U O Unit := do
  if (← W.truth (← W.attr "cleanup_called" self)) = true then return () else
  W.setattr "cleanup_called" self (W.bool true)
  finallyX (do
      if (← W.truth (← W.attr "close_called" self)) = true then return () else
      W.setattr "close_called" self (W.bool true)
      do_ W "_.close()" [← W.attr "file" self]) (closerUnlink W self windows unlink)
/-- `_TemporaryFileCloser.close`, :525-532 -/
def closerClose (self : O) : M U O Unit := do
  if (← W.truth (← W.attr "close_called" self)) = true then return () else
  W.setattr "close_called" self (W.bool true)
  finallyX (do do_ W "_.close()" [← W.attr "file" self]) (do
    if (← W.truth (← W.attr "delete" self)) = true then if (← W.truth (← W.attr "delete_on_close" self)) = true then do_ W "_.cleanup()" [self] else return () else return ())
/-- `_TemporaryFileCloser.__del__`, :534-538 -/
def closerDel (self : O) : M U O Unit := do
  let c ← W.attr "close_called" self
  do_ W "_.cleanup()" [self]
  if (← W.truth c) = true then return () else do_ W "_warnings.warn(_, _)" [← W.attr "warn_message" self, W.glob "ResourceWarning"]
/-- `_TemporaryFileWrapper.__init__`, :549-558 -/
def wrapInit (self file name delete onClose : O) : M U O Unit := do
  W.setattr "file" self file; W.setattr "name" self name
  W.setattr "_closer" self (← W.call "_TemporaryFileCloser(_, _, _, _, warn_message=_)" [file, name, delete, onClose, W.str (cs "Implicitly cleaning up " ++ (← W.repr self))])
/-- `self.__dict__['file']` -/
def fileOf (self : O) : M U O O := do W.call "_[_]" [← W.attr "__dict__" self, W.str (cs "file")]
/-- `_TemporaryFileWrapper.__repr__`, :560-562 -/
def wrapRepr (self : O) : M U O O := do
  let f ← fileOf W self
  let c ← W.text (← W.attr "__name__" (← W.call "type(_)" [self]))
  return W.str (cs "<" ++ c ++ cs " file=" ++ (← W.repr f) ++ cs ">")
/-- `_TemporaryFileWrapper.__getattr__`, :564-581, and the function that it makes, :573-574 -/
def wrapGetattr (self name : O) : M U O O := do
  let a ← W.call "getattr(_, _)" [← fileOf W self, name]
  let a ← (do
    if (← W.test "hasattr(_, '__call__')" [a]) = true then
      let f ← W.call "_(_)" [← W.call "_functools.wraps(_)" [a], W.clo "func_wrapper" [a]]
      W.setattr "_closer" f (← W.attr "_closer" self)
      return f
    else return a)
  if (← W.test "isinstance(_, int)" [a]) = true then return a else
  do_ W "setattr(_, _, _)" [self, name, a]
  return a
def funcWrapper (func : O) (args : List O) (kw : List (O × O)) : M U O O := W.callKw func args kw
/-- `_TemporaryFileWrapper.__enter__`, :585-587; `__exit__`, :591-594; `close`, :596-600 -/
def wrapEnter (self : O) : M U O O := do do_ W "_.__enter__()" [← W.attr "file" self]; return self
def wrapExit (self exc value tb : O) : M U O O := do
  let r ← W.call "_.__exit__(_, _, _)" [← W.attr "file" self, exc, value, tb]
  do_ W "_.cleanup()" [← W.attr "_closer" self]
  return r
def wrapClose (self : O) : M U O Unit := do do_ W "_.close()" [← W.attr "_closer" self]
/-- `_TemporaryFileWrapper.__iter__`, :603-610: what a `next` of the generator does, with the iterator of the file from the second on; the line and the iterator, or the end -/
def wrapIter (self : O) (it : Option O) : M U O (Option (O × O)) := do
  let it ← (do match it with | some it => return it | none => W.call "iter(_)" [← W.attr "file" self])
  match ← W.next it with
  | some line => return some (line, it)
  | none => return none

/-! ### Files -/

structure Args (O : Type) where
  mode : O
  buffering : O
  encoding : O
  newline : O
  suf : O
  pre : O
  dir : O
  errors : O
variable (p : Args O)
/-- `"b" not in mode`, then the encoding for a text file -/
def textEncoding : M U O O := do if (← W.test "_ in _" [W.str (cs "b"), p.mode]) = true then return p.encoding else W.call "_io.text_encoding(_)" [p.encoding]
/-- `_io.open(..., opener=opener)`: it calls the opener once, or not at all if it raises before that; then it gives a file or raises. The function here keeps one variable, of the type `C`, that the opener sets. -/
def ioOpen {C : Type} (W : World U O) (dir enc : O) (p : Args O) (opener : M (U × C) O O) : M (U × C) O O := do
  if (← (W.with C).test "_io.open(_, _, buffering=_, newline=_, encoding=_, errors=_, opener=_)" [dir, p.mode, p.buffering, p.newline, enc, p.errors]) = true then
    (W.with C).call "_io.open goes on" [← opener]
  else (W.with C).call "_io.open goes on" [W.none]
/-- `raw = getattr(file, 'buffer', file); raw = getattr(raw, 'raw', raw); raw.name = name` -/
def setName {U : Type} (W : World U O) (file name : O) : M U O Unit := do
  let raw ← W.call "getattr(_, 'buffer', _)" [file, file]
  let raw ← W.call "getattr(_, 'raw', _)" [raw, raw]
  W.setattr "name" raw name
/-- `_os.name == 'nt' and delete and delete_on_close` -/
def ntDelete {U : Type} (W : World U O) (delete onClose : O) : M U O Bool := do
  if (← W.test "_os.name == 'nt'" []) = true then if (← W.truth delete) = true then W.truth onClose else return false else return false
/-- `fd, name = x` after `_mkstemp_inner` -/
def inner {U : Type} (W : World U O) (dir pre suf flags t : O) : M U O (O × O) := do W.pair (← W.call "_mkstemp_inner(_, _, _, _, _)" [dir, pre, suf, flags, t])
/-- `NamedTemporaryFile(...)`, :612-672, from the opener on, :651-672 -/
def namedOpen (delete onClose dir pre suf flags t enc : O) : M U O O :=
  within W.none (tryX (do
      let file ← ioOpen W dir enc p (do let (fd, name) ← inner (W.with O) dir pre suf flags t; setC name; return fd)
      tryX (do
          setName (W.with O) file (← getC)
          (W.with O).call "_TemporaryFileWrapper(_, _, _, _)" [file, ← getC, delete, onClose])
        (onAll fun e => do do_ (W.with O) "_.close()" [file]; raise e))
    (onAll fun e => do
      if W.isNone (← getC) = true then raise e else
      if (← ntDelete (W.with O) delete onClose) = true then raise e else
      do_ (W.with O) "_os.unlink(_)" [← getC]
      raise e)) fun _ => return ()
/-- `NamedTemporaryFile(...)`, :612-672 -/
def named (delete onClose : O) : M U O O := do
  let (pre, suf, dir, t) ← four W (← W.call "_sanitize_params(_, _, _)" [p.pre, p.suf, p.dir])
  let flags ← W.call "_bin_openflags" []
  let flags ← (do if (← ntDelete W delete onClose) = true then W.call "_ |= _" [flags, ← W.call "_os.O_TEMPORARY" []] else return flags)
  let enc ← textEncoding W p
  namedOpen W p delete onClose dir pre suf flags t enc
/-- `TemporaryFile(...)`, :685-758, on systems where an open file can be unlinked -/
def openTmp (dir flags : O) : M (U × O) O O := do
  let V := W.with O
  let a ← V.call "_ | _" [flags, ← V.call "_os.O_TMPFILE" []]
  let b ← V.call "~_" [← V.call "_os.O_CREAT" []]
  let a ← V.call "_ & _" [a, b]
  let b ← V.call "~_" [← V.call "_os.O_EXCL" []]
  let fd ← V.call "_os.open(_, _, _)" [dir, ← V.call "_ & _" [a, b], W.int 384]
  setC fd
  return fd
def openUnlinked (dir pre suf flags t : O) : M (U × O) O O := do
  let V := W.with O
  let (fd, name) ← inner V dir pre suf flags t
  setC fd
  tryX (do_ V "_os.unlink(_)" [name]) (onAll fun e => do do_ V "_os.close(_)" [fd]; raise e)
  return fd
def fileWith (dir enc : O) (opener : M (U × O) O O) : M U O O := within W.none (do
  let file ← ioOpen W dir enc p opener
  setName (W.with O) file (← getC)
  return file) fun _ => return ()
def temporaryFile : M U O O := do
  let enc ← textEncoding W p
  let (pre, suf, dir, t) ← four W (← W.call "_sanitize_params(_, _, _)" [p.pre, p.suf, p.dir])
  let flags ← W.call "_bin_openflags" []
  let first ← (do
    if (← W.truth (← W.call "_O_TMPFILE_WORKS" [])) = true then
      tryX (do return some (← fileWith W p dir enc (openTmp W dir flags)))
        (on2 W "IsADirectoryError" (fun _ => do do_ W "_O_TMPFILE_WORKS = False" []; return none) "OSError" fun _ => return none)
    else return none)
  match first with
  | some f => return f
  | none => fileWith W p dir enc (openUnlinked W dir pre suf flags t)

/-! ### SpooledTemporaryFile -/

/-- `SpooledTemporaryFile.__init__`, :767-782 -/
def spoolInit (self size : O) : M U O Unit := do
  let enc ← (do
    if (← W.test "_ in _" [W.str (cs "b"), p.mode]) = true then
      W.setattr "_file" self (← W.call "_io.BytesIO()" [])
      return p.encoding
    else
      let enc ← W.call "_io.text_encoding(_)" [p.encoding]
      W.setattr "_file" self (← W.call "_io.TextIOWrapper(_, encoding=_, errors=_, newline=_)" [← W.call "_io.BytesIO()" [], enc, p.errors, p.newline])
      return enc)
  W.setattr "_max_size" self size
  W.setattr "_rolled" self (W.bool false)
  W.setattr "_TemporaryFileArgs" self (W.clo "{'mode': _, 'buffering': _, 'suffix': _, 'prefix': _, 'encoding': _, 'newline': _, 'dir': _, 'errors': _}" [p.mode, p.buffering, p.suf, p.pre, enc, p.newline, p.dir, p.errors])
/-- `SpooledTemporaryFile._check`, :786-790 -/
def spoolCheck (self file : O) : M U O Unit := do
  if (← W.truth (← W.attr "_rolled" self)) = true then return () else
  let m ← W.attr "_max_size" self
  if (← W.truth m) = true then if (← W.test "_ > _" [← W.call "_.tell()" [file], m]) = true then do_ W "_.rollover()" [self] else return () else return ()
/-- `SpooledTemporaryFile.rollover`, :792-805 -/
def rollover (self : O) : M U O Unit := do
  if (← W.truth (← W.attr "_rolled" self)) = true then return () else
  let file ← W.attr "_file" self
  let new ← W.call "TemporaryFile(**_)" [← W.attr "_TemporaryFileArgs" self]
  W.setattr "_file" self new
  do_ W "del _._TemporaryFileArgs" [self]
  let pos ← W.call "_.tell()" [file]
  if (← W.test "hasattr(_, 'buffer')" [new]) = true then
    let b ← W.attr "buffer" new
    do_ W "_.write(_)" [b, ← W.call "_.getvalue()" [← W.call "_.detach()" [file]]]
    do_ W "_.seek(_, _)" [new, pos, W.int 0]
    W.setattr "_rolled" self (W.bool true)
  else
    do_ W "_.write(_)" [new, ← W.call "_.getvalue()" [file]]
    do_ W "_.seek(_, _)" [new, pos, W.int 0]
    W.setattr "_rolled" self (W.bool true)
/-- `__enter__`, :813-816; `__del__`, :825-833 -/
def spoolEnter (self : O) : M U O O := do
  if (← W.truth (← W.attr "closed" (← W.attr "_file" self))) = true then fail W "ValueError" (cs "Cannot enter context with closed file") else return self
def spoolDel (self : O) : M U O Unit := do
  if (← W.truth (← W.attr "closed" self)) = true then return () else
  do_ W "_warnings.warn(_, _, stacklevel=_, source=_)" [W.str (cs "Unclosed file " ++ (← W.repr self)), W.glob "ResourceWarning", W.int 2, self]
  do_ W "_.close()" [self]
/-- A method that is one call of the file, with the arguments, and gives its value: `__iter__`, `isatty`, `readable`, `read`, `read1`, `readinto`, `readinto1`, `readline`, `readlines`, `seekable`, `seek`, `tell`, `writable`, `detach`, :822-823, 857-858, 878-906, 916-917, 935-936 -/
def passOn (n : String) (self : O) (args : List O) : M U O O := do W.call n ((← W.attr "_file" self) :: args)
/-- One that gives None: `__exit__`, `close`, `flush`, :818-819, 835-836, 854-855 -/
def passNone (n : String) (self : O) (_ : List O) : M U O Unit := do do_ W n [← W.attr "_file" self]
/-- An attribute of the file: `closed`, `encoding`, `errors`, `newlines`, :839-848, 875-876 -/
def fileAttr (n : String) (self : O) : M U O O := do W.attr n (← W.attr "_file" self)
/-- `fileno`, :850-852 -/
def spoolFileno (self : O) : M U O O := do do_ W "_.rollover()" [self]; W.call "_.fileno()" [← W.attr "_file" self]
/-- `mode`, :861-865; `name`, :868-872 -/
def spoolMode (self : O) : M U O O := tryX (fileAttr W "mode" self) (on W "AttributeError" fun _ => do W.call "_[_]" [← W.attr "_TemporaryFileArgs" self, W.str (cs "mode")])
def spoolName (self : O) : M U O O := tryX (fileAttr W "name" self) (on W "AttributeError" fun _ => return W.none)
/-- `truncate`, :908-914; `write`, :919-923 -/
def spoolTruncate (self size : O) : M U O O := do
  if W.isNone size = true then W.call "_.truncate()" [← W.attr "_file" self] else
  if (← W.test "_ > _" [size, ← W.attr "_max_size" self]) = true then do_ W "_.rollover()" [self]; W.call "_.truncate(_)" [← W.attr "_file" self, size]
  else W.call "_.truncate(_)" [← W.attr "_file" self, size]
def spoolWrite (self x : O) : M U O O := do
  let file ← W.attr "_file" self
  let r ← W.call "_.write(_)" [file, x]
  do_ W "_._check(_)" [self, file]
  return r
/-- `writelines`, :925-933 -/
def linePass (self it it' : O) (_ : Unit) : M U O (Unit ⊕ O) := do
  match ← W.next it' with
  | none => return .inr W.none
  | some line =>
    do_ W "_.write(_)" [self, line]
    if (← W.truth (← W.attr "_rolled" self)) = true then return .inr (← W.call "_.writelines(_)" [← W.attr "_file" self, it]) else return .inl ()
def spoolWritelines (n : Nat) (self lines : O) : M U O O := do
  if (← (do if (← W.test "_ == _" [← W.attr "_max_size" self, W.int 0]) = true then return true else W.truth (← W.attr "_rolled" self))) = true then W.call "_.writelines(_)" [← W.attr "_file" self, lines] else
  let it ← W.call "iter(_)" [lines]
  let it' ← W.call "iter(_)" [it]
  whileX W (linePass W self it it') n ()

/-! ### TemporaryDirectory -/

/-- `TemporaryDirectory.__init__`, :959-967 -/
def dirInit (self suf pre dir ignore delete : O) : M U O Unit := do
  W.setattr "name" self (← W.call "mkdtemp(_, _, _)" [suf, pre, dir])
  W.setattr "_ignore_cleanup_errors" self ignore
  W.setattr "_delete" self delete
  let c ← W.attr "_cleanup" self
  let n ← W.attr "name" self
  let m ← W.repr self
  let i ← W.attr "_ignore_cleanup_errors" self
  W.setattr "_finalizer" self (← W.call "_weakref.finalize(_, _, _, warn_message=_, ignore_errors=_, delete=_)" [self, c, n, W.str (cs "Implicitly cleaning up " ++ m), i, ← W.attr "_delete" self])
/-- What the nested `onexc` takes from `_rmtree` -/
structure Clean (O : Type) where
  cls : O
  name : O
  ignore : O
  repeated : O
  full : O
/-- `if ignore_errors: return`, else the exception that is being handled again -/
def orAgain (ignore : O) (again : M U O Unit) : M U O Unit := do if (← W.truth ignore) = true then return () else again
/-- `cls._rmtree(base, ignore_errors=ignore_errors, repeated=(path == name), dir_fd=dir_fd, fullname=fullpath)` -/
def rmAgain (c : Clean O) (base path fd full : O) : M U O Unit := do
  do_ W "_._rmtree(_, ignore_errors=_, repeated=_, dir_fd=_, fullname=_)" [c.cls, base, c.ignore, W.bool (← W.test "_ == _" [path, c.name]), fd, full]
/-- The inner `try`, :1001-1022 -/
def unlinkDir (c : Clean O) (base path fd full : O) : M U O Unit := tryX (do_ W "_os.unlink(_, dir_fd=_)" [base, fd]) (on2 W "IsADirectoryError" (fun _ => rmAgain W c base path fd full) "PermissionError" fun e => do
  if (← (do if (← asks W "_os.path.isdir(_)" [full]) = true then asks W "_os.path.isjunction(_)" [full] else return true)) = true then orAgain W c.ignore (raise e)
  else rmAgain W c base path fd full)
/-- The nested `onexc(func, path, exc, direntry, dir_fd)`, :975-1033 -/
def onexc (c : Clean O) (path exc entry fd : O) : M U O Unit := do
  let cur ← W.call "sys.exception()" []
  let again : M U O Unit := if W.isNone cur = true then fail W "RuntimeError" (cs "No active exception to reraise") else raise cur
  if (← W.test "isinstance(_, (PermissionError, IsADirectoryError))" [exc]) = true then
    if (← (do if (← W.truth c.repeated) = true then W.test "_ == _" [path, c.name] else return false)) = true then orAgain W c.ignore again else
    let n ← W.num "len(_)" [c.name]
    let full ← W.call "_ + _" [c.full, ← W.call "_[_:]" [path, W.int n]]
    let (base, fd) ← (do
      if (← (do if W.isNone fd = true then return true else return !(← W.test "_rmtree_use_dir_fd" []))) = true then return (path, W.none) else
      if W.isNone entry = true then return (path, fd) else return (← W.attr "name" entry, fd))
    tryX (do
        if (← W.test "_ != _" [path, c.name]) = true then do_ W "_resetperms_fd(_, _)" [fd, ← W.call "_os.path.dirname(_)" [full]] else pure ()
        do_ W "_resetperms_at(_, _, _)" [base, fd, full]
        unlinkDir W c base path fd full)
      (on2 W "FileNotFoundError" (fun _ => return ()) "OSError" fun e => orAgain W c.ignore (raise e))
  else if (← W.test "isinstance(_, FileNotFoundError)" [exc]) = true then return () else orAgain W c.ignore again
/-- `TemporaryDirectory._rmtree`, :970-1035 -/
def dirRmtree (cls name ignore repeated fd full : O) : M U O Unit := do
  let full := if W.isNone full = true then name else full
  do_ W "_shutil.rmtree(_, onexc=_, dir_fd=_, _onexc_kwargs=_)" [name, W.clo "onexc" [cls, full, ignore, name, repeated], fd, W.bool true]
/-- `_cleanup`, :1038-1041; `__repr__`, :1043-1044; `__enter__`, :1046-1047; `__exit__`, :1049-1051; `cleanup`, :1053-1055 -/
def dirCleanup_ (cls name message ignore delete : O) : M U O Unit := do
  if (← W.truth delete) = true then
    do_ W "_._rmtree(_, ignore_errors=_)" [cls, name, ignore]
    do_ W "_warnings.warn(_, _)" [message, W.glob "ResourceWarning"]
  else return ()
def dirRepr (self : O) : M U O O := do
  let c ← W.attr "__name__" (← W.attr "__class__" self)
  let n ← W.attr "name" self
  return W.str (cs "<" ++ (← W.text c) ++ cs " " ++ (← W.repr n) ++ cs ">")
def dirEnter (self : O) : M U O O := W.attr "name" self
def dirExit (self : O) (_ _ _ : O) : M U O Unit := do if (← W.truth (← W.attr "_delete" self)) = true then do_ W "_.cleanup()" [self] else return ()
def dirCleanup (self : O) : M U O Unit := do
  if (← (do if (← asks W "_.detach()" [← W.attr "_finalizer" self]) = true then return true else asks W "_os.path.exists(_)" [← W.attr "name" self])) = true then
    let n ← W.attr "name" self
    do_ W "_._rmtree(_, ignore_errors=_)" [self, n, ← W.attr "_ignore_cleanup_errors" self]
  else return ()
end
end PyLean.TextLibs.Tf
