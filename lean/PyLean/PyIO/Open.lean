import PyLean.PyIO.Cookie

/-!
`_pyio.open`, `Lib/_pyio.py:74-273`: argument validation, the raw mode passed to
`FileIO`, the buffer size and class, the text layer, and the clean-up on failure.

`FileIO`, `_isatty_open_only()`, `_blksize`, the three buffered constructors,
`TextIOWrapper`, `close()` and `warnings.warn` are scripted (`OpenEnv`): each answers
or raises as the test chooses, so every failure path of the body is reachable. `open`
keeps no state of its own, so a callback that calls `open` again starts a fresh call that
cannot disturb this one: re-entry needs no model here. The difftest swaps these names in
`_pyio`'s namespace for recording stand-ins.
-/

namespace PyLean.PyIO

open PyLean

/-- What `os.fspath(obj)` meets: `obj.__fspath__()` answering a `str`, a `bytes`, an
object of another class, or raising. -/
inductive FsRet where
  | str (s : String)
  | bytes (b : List Nat)
  | bad (cls : String)
  | raise (c m : String)
  deriving Repr, DecidableEq, Inhabited

/-- The `file` argument. -/
inductive FileArg where
  /-- An `int` (a `bool` included). -/
  | int (v : Int)
  | str (s : String)
  | bytes (b : List Nat)
  /-- An object with `__fspath__`. -/
  | path (r : FsRet)
  /-- An object of class `cls` without `__fspath__`. -/
  | other (cls : String)
  deriving Repr, DecidableEq, Inhabited

/-- An argument that must be `None` or a `str`. -/
inductive OStr where
  | none
  | str (s : String)
  /-- An object of another class. -/
  | other
  deriving Repr, DecidableEq, Inhabited

structure OpenArgs where
  file : FileArg
  /-- `mode`: `none` when it is not a `str`. -/
  mode : Option String
  /-- `buffering`: `none` when it is not an `int` (a `bool` is one). -/
  buffering : Option Int
  encoding : OStr
  errors : OStr
  /-- `newline`: `none` for `None`, else the object (`open` only tests `is not None` and
  passes it on). -/
  newline : Option String
  /-- `closefd` and `opener`: objects `open` passes to `FileIO` unread, named by tokens. -/
  closefd : String := "True"
  opener : String := "None"
  deriving Repr, DecidableEq, Inhabited

/-- The callbacks `open` makes, scripted. -/
structure OpenEnv where
  /-- `sys.flags.utf8_mode`, `sys.flags.warn_default_encoding`. -/
  utf8 : Bool
  warnFlag : Bool
  /-- What `warnings.warn(message, category, stacklevel)` does for those arguments:
  return, or raise (a filter set to `error`, which may match on the message, the category
  or the module of the frame `stacklevel` blames). -/
  warn : String → String → Int → Py Unit
  /-- `FileIO(file, rawmode, closefd, opener=opener)`. -/
  rawInit : Py Unit
  /-- `raw._isatty_open_only()`, truthiness of its answer. -/
  isatty : Py Bool
  /-- `raw._blksize`. -/
  blksize : Int
  /-- The buffered class's constructor. -/
  bufInit : Py Unit
  /-- `TextIOWrapper(buffer, encoding, errors, newline, line_buffering)`. -/
  textInit : Py Unit
  /-- `text.mode = mode`. -/
  setMode : Py Unit
  /-- `result.close()` in the `except:` clause. -/
  close : Py Unit
  deriving Inhabited

/-- The message of the warning of :228-232 (the two literals joined). -/
def binLBMsg : String :=
  "line buffering (buffering=1) isn't supported in binary mode, the default buffer size will be used"

/-- The message of the warning of :287-289. -/
def openCodeMsg : String := "_pyio.open_code() may not be using hooks"

/-- A call `open` made, in order. -/
inductive OEv where
  | fspath
  /-- `warnings.warn(msg, cat, stacklevel)`, with its three arguments. -/
  | warn (msg cat : String) (stacklevel : Int)
  | fileio (file : FileArg) (rawmode : String) (closefd opener : String)
  | isatty
  | buffer (cls : String) (size : Int)
  | text (encoding : String) (errors : OStr) (newline : Option String) (lineBuffering : Bool)
  | setMode
  /-- `result.close()` on the object `open` made last: `FileIO`, a buffered class or
  `TextIOWrapper`. -/
  | close (what : String)
  deriving Repr, DecidableEq, Inhabited

/-- A call of the argument checks: `__fspath__()` or `warnings.warn`. -/
inductive VEv where
  | fspath
  | warn (msg cat : String) (stacklevel : Int)
  deriving Repr, DecidableEq, Inhabited

def VEv.toO : VEv → OEv
  | .fspath => .fspath
  | .warn m c s => .warn m c s

/-- A call of the `try:` body, after `FileIO` returned. -/
inductive BEv where
  | isatty
  | buffer (cls : String) (size : Int)
  | text (encoding : String) (errors : OStr) (newline : Option String) (lineBuffering : Bool)
  | setMode
  | warn (msg cat : String) (stacklevel : Int)
  deriving Repr, DecidableEq, Inhabited

def BEv.toO : BEv → OEv
  | .isatty => .isatty
  | .buffer c n => .buffer c n
  | .text e er n l => .text e er n l
  | .setMode => .setMode
  | .warn m c s => .warn m c s

/-- What `open` returns: the raw `FileIO`, or the object of that class. -/
inductive OResult where
  | raw
  | buffered (cls : String) (size : Int)
  | text (cls : String) (size : Int) (lineBuffering : Bool) (encoding : String)
  deriving Repr, DecidableEq, Inhabited

def ioDefaultBufferSize : Int := 128 * 1024

/-- `repr` of a `str` as `%r` formats it, for the printable ASCII strings without a
quote or a backslash (`'` around them); `none` for any other. -/
def simpleRepr (m : String) : Option String :=
  if m.toList.all (fun c => 32 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c ≠ '\'' ∧ c ≠ '\\')
  then some ("'" ++ m ++ "'") else none

def invalidMode (m : String) : PyExc :=
  match simpleRepr m with
  | some r => .valueError s!"invalid mode: {r}"
  | none => .valueError "~invalid mode"

/-- `os.fspath(file)` for a non-`int` `file` (`Modules/posixmodule.c` `PyOS_FSPath`):
`str`/`bytes` come back, `__fspath__` is called once, anything else is refused. -/
def fspath : FileArg → List VEv × Py FileArg
  | .str s => ([], .ok (.str s))
  | .bytes b => ([], .ok (.bytes b))
  | .int v => ([], .ok (.int v))
  | .other _ => ([], .error (.typeError "~expected str, bytes or os.PathLike object"))
  | .path r =>
    ([.fspath], match r with
      | .str s => .ok (.str s)
      | .bytes b => .ok (.bytes b)
      | .bad _ => .error (.typeError "~expected __fspath__() to return str or bytes")
      | .raise c m => .error (.named c m))

/-- `if not isinstance(file, int): file = os.fspath(file)` (:194-195). -/
def openFile (a : OpenArgs) : List VEv × Py FileArg :=
  match a.file with
  | .int v => ([], .ok (.int v))
  | other => fspath other

/-- The checks of :194-227 and the warning of :228-232, before any file is opened. The
answer is the file as `os.fspath` gave it, the raw mode (:233-239) and the flags
`(binary, creating, reading, writing, appending, updating)`. -/
def openValidate (env : OpenEnv) (a : OpenArgs) :
    List VEv × Py (FileArg × String × Bool × Bool × Bool × Bool × Bool × Bool) :=
  -- :194-195 `if not isinstance(file, int): file = os.fspath(file)`
  let (log, f) := openFile a
  match f with
  | .error e => (log, .error e)
  | .ok f =>
  -- :196-197 (after fspath the file is a str, bytes or int)
  match f with
  | .path _ | .other _ => (log, .error (.typeError "~invalid file"))
  | _ =>
  -- :198-205
  match a.mode with
  | none => (log, .error (.typeError "~invalid mode"))
  | some mode =>
  match a.buffering with
  | none => (log, .error (.typeError "~invalid buffering"))
  | some buffering =>
  if a.encoding = OStr.other then (log, .error (.typeError "~invalid encoding")) else
  if a.errors = OStr.other then (log, .error (.typeError "~invalid errors")) else
  -- :206-208 `modes = set(mode)`: `modes - set("axrwb+t")` non-empty, or
  -- `len(mode) > len(modes)` (a repeated character)
  let cs := mode.toList
  if cs.any (fun c => !['a', 'x', 'r', 'w', 'b', '+', 't'].contains c) || !(decide cs.Nodup) then
    (log, .error (invalidMode mode)) else
  let creating := cs.contains 'x'
  let reading := cs.contains 'r'
  let writing := cs.contains 'w'
  let appending := cs.contains 'a'
  let updating := cs.contains '+'
  let text := cs.contains 't'
  let binary := cs.contains 'b'
  -- :216-227
  if text && binary then (log, .error (.valueError "can't have text and binary mode at once")) else
  if creating.toNat + reading.toNat + writing.toNat + appending.toNat > 1 then
    (log, .error (.valueError "can't have read/write/append mode at once")) else
  if !(creating || reading || writing || appending) then
    (log, .error (.valueError "must have exactly one of read/write/append mode")) else
  if binary && a.encoding ≠ OStr.none then
    (log, .error (.valueError "binary mode doesn't take an encoding argument")) else
  if binary && a.errors ≠ OStr.none then
    (log, .error (.valueError "binary mode doesn't take an errors argument")) else
  if binary && a.newline.isSome then
    (log, .error (.valueError "binary mode doesn't take a newline argument")) else
  -- :228-232 `warnings.warn("line buffering ...", RuntimeWarning, 2)`, whose exception
  -- propagates when warnings are errors
  let (log, w) : List VEv × Py Unit :=
    if binary && buffering == 1 then
      (log ++ [VEv.warn binLBMsg "RuntimeWarning" 2], env.warn binLBMsg "RuntimeWarning" 2)
    else (log, .ok ())
  match w with
  | .error e => (log, .error e)
  | .ok () =>
  let rawmode := (if creating then "x" else "") ++ (if reading then "r" else "") ++
    (if writing then "w" else "") ++ (if appending then "a" else "") ++ (if updating then "+" else "")
  (log, .ok (f, rawmode, binary, creating, reading, writing, appending, updating))

/-- The `try:` body of :241-272, after `FileIO` returned: `(log, made, outcome)`, where
`made` names the object `result` holds (what the `except:` closes). -/
def openBody (env : OpenEnv) (a : OpenArgs) (mode : String) (buffering : Int)
    (binary creating writing appending updating reading : Bool) :
    List BEv × String × Py OResult :=
  -- :242-245 `if buffering == 1 or buffering < 0 and raw._isatty_open_only():`
  let (log, tty) : List BEv × Py Bool :=
    if buffering == 1 then ([], .ok true)
    else if buffering < 0 then ([.isatty], env.isatty)
    else ([], .ok false)
  match tty with
  | .error e => (log, "FileIO", .error e)
  | .ok tty =>
  let (buffering, lineBuffering) := if tty then (-1, true) else (buffering, false)
  -- :246-247
  let buffering := if buffering < 0 then max (min env.blksize (8192 * 1024)) ioDefaultBufferSize
    else buffering
  -- :248-249
  if buffering < 0 then (log, "FileIO", .error (.valueError "invalid buffering size")) else
  -- :250-253
  if buffering = 0 then
    if binary then (log, "FileIO", .ok .raw)
    else (log, "FileIO", .error (.valueError "can't have unbuffered text I/O"))
  else
  -- :254-261
  let cls? : Option String :=
    if updating then some "BufferedRandom"
    else if creating || writing || appending then some "BufferedWriter"
    else if reading then some "BufferedReader" else none
  match cls? with
  | none => (log, "FileIO", .error (.valueError "~unknown mode"))
  | some cls =>
  let log := log ++ [.buffer cls buffering]
  match env.bufInit with
  | .error e => (log, "FileIO", .error e)
  | .ok () =>
  -- :262-264 `result = buffer`
  if binary then (log, cls, .ok (.buffered cls buffering)) else
  -- :265 `encoding = text_encoding(encoding)`: the default `stacklevel=2` (:41), so its
  -- warning (:60-63) passes `stacklevel + 1 = 3`
  let encAtom : Atom := match a.encoding with
    | .str s => .str (s.toList.map Char.toNat)
    | _ => .none
  let (encR, ws) := textEncoding encAtom 2 env.utf8 env.warnFlag env.warn
  let log := log ++ ws.map (fun w => BEv.warn w.1 w.2.1 w.2.2)
  match encR with
  | .error e => (log, cls, .error e)
  | .ok enc =>
  let encS : String := match enc with
    | .str s => String.ofList (s.map Char.ofNat)
    | _ => ""
  -- :266
  let log := log ++ [.text encS a.errors a.newline lineBuffering]
  match env.textInit with
  | .error e => (log, cls, .error e)
  | .ok () =>
  -- :267-269 `text.mode = mode`
  let log := log ++ [.setMode]
  match env.setMode with
  | .error e => (log, "TextIOWrapper", .error e)
  | .ok () => (log, "TextIOWrapper", .ok (.text cls buffering lineBuffering encS))

/-- `_pyio.open(file, mode, buffering, encoding, errors, newline, closefd, opener)`,
_pyio.py:74-273: the calls it made, and its answer. -/
def pyOpen (env : OpenEnv) (a : OpenArgs) : List OEv × Py OResult :=
  match openValidate env a with
  | (log, .error e) => (log.map VEv.toO, .error e)
  | (log, .ok (f, rawmode, binary, creating, reading, writing, appending, updating)) =>
  let log := log.map VEv.toO
  -- :233-240 `raw = FileIO(...)`, outside the `try`
  let log := log ++ [.fileio f rawmode a.closefd a.opener]
  match env.rawInit with
  | .error e => (log, .error e)
  | .ok () =>
  let (log2, made, r) := openBody env a (a.mode.getD "") (a.buffering.getD 0) binary creating writing
    appending updating reading
  let log := log ++ log2.map BEv.toO
  match r with
  | .ok v => (log, .ok v)
  | .error e =>
    -- :270-272 `except: result.close(); raise`: an exception from close replaces `e`
    let log := log ++ [.close made]
    match env.close with
    | .error e' => (log, .error e')
    | .ok () => (log, .error e)

/-- The arguments of `open(path, "rb")`: the defaults of :75-76 otherwise. -/
def codeOpenArgs (path : FileArg) : OpenArgs where
  file := path
  mode := some "rb"
  buffering := some (-1)
  encoding := .none
  errors := .none
  newline := none
  closefd := "True"
  opener := "None"

/-- `_open_code_with_warning(path)`, _pyio.py:276-290: `warnings.warn("_pyio.open_code()
may not be using hooks", RuntimeWarning, 2)`, then `open(path, "rb")` with every other
argument at its default (:75-76). -/
def openCode (env : OpenEnv) (path : FileArg) : List OEv × Py OResult :=
  -- :287-289
  let log : List OEv := [.warn openCodeMsg "RuntimeWarning" 2]
  match env.warn openCodeMsg "RuntimeWarning" 2 with
  | .error e => (log, .error e)
  | .ok () =>
  -- :290 `return open(path, "rb")`
  let (log2, r) := pyOpen env (codeOpenArgs path)
  (log ++ log2, r)

end PyLean.PyIO
