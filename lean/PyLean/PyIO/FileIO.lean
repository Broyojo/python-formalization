import PyLean.PyIO.Open
import PyLean.UnicodeObj.Repr

/-!
`_pyio.FileIO` (`Lib/_pyio.py:1501-1902`) over a scripted `os`.

Every `os` function the class calls (`os.open`, `os.close`, `os.fstat`, `os.lseek`,
`os.read`, `os.readinto`, `os.write`, `os.ftruncate`, `os.isatty`) is a field of `Env`
that answers or raises any exception, and every call is logged with its arguments. The
Python callbacks `__init__` makes (the `opener` and `warnings.warn`), and the one
`_dealloc_warn` makes, may run arbitrary code: each answers a new `self` (any attribute
changed: re-entry) together with its result or exception.

Scope (stated): an exact `FileIO` (a subclass that overrides `closed`, `flush`, `tell`
or `readall` runs other code); a POSIX build as on the pod (`_setmode` is `None`,
`O_BINARY` and `O_NOINHERIT` absent, `O_CLOEXEC` present, so `os.set_inheritable` is
never called; Linux flag values); the `repr` of the `file` object, of `closefd` and of
`_dealloc_warn`'s `source` is the given string (a raising `__repr__` is out of scope).
-/

namespace PyLean.PyIO.FIO

open PyLean

/-- Where an exception's class sits among the classes the bodies catch:
`BlockingIOError`, another `OSError` (each with its `errno`, `none` for `None`), or a
class outside `OSError`. -/
inductive EKind where
  | blocking (errno : Option Int)
  | os (errno : Option Int)
  | other
  deriving Repr, DecidableEq, Inhabited

/-- An exception: its class name, its `str()`, and its place in the hierarchy. -/
structure OErr where
  cls : String
  msg : String
  kind : EKind
  deriving Repr, DecidableEq, Inhabited

abbrev R (α : Type) := Except OErr α

/-- `isinstance(e, OSError)`. -/
def OErr.isOS (e : OErr) : Bool := match e.kind with
  | .other => false
  | _ => true

/-- `isinstance(e, BlockingIOError)`. -/
def OErr.isBlocking (e : OErr) : Bool := match e.kind with
  | .blocking _ => true
  | _ => false

/-- `e.errno` of an `OSError`. -/
def OErr.errno (e : OErr) : Option Int := match e.kind with
  | .blocking n | .os n => n
  | .other => none

def vErr (m : String) : OErr := ⟨"ValueError", m, .other⟩
def tErr (m : String) : OErr := ⟨"TypeError", m, .other⟩
/-- `io.UnsupportedOperation` derives from `OSError` and `ValueError`; its `errno` is
`None`. -/
def unsupErr (m : String) : OErr := ⟨"UnsupportedOperation", m, .os none⟩
def attrErr (m : String) : OErr := ⟨"AttributeError", m, .other⟩

/-- `IOBase._checkClosed` (:473-478) with `msg=None`. -/
def closedErr : OErr := vErr "I/O operation on closed file."

/-- An object `FileIO` keeps without reading it (`closefd`): its `repr` and truth value. -/
structure Obj where
  repr : String
  truthy : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A user value passed on to `os` untouched: an `int`, or another object named by its
`repr`. -/
inductive Arg where
  | int (v : Int)
  | obj (repr : String)
  deriving Repr, DecidableEq, Inhabited

/-- The fields of `os.fstat(fd)` the class reads: `S_ISDIR`/`S_ISCHR` of `st_mode`,
`st_size`, and `getattr(st, 'st_blksize', 0)`. -/
structure Stat where
  isDir : Bool
  isChr : Bool
  size : Int
  blksize : Int
  deriving Repr, DecidableEq, Inhabited

/-- The attributes of a `FileIO`, with the class defaults of :1502-1509. `stat` is
`_stat_atopen`: `none` while the attribute was never set (it has no class default),
`some none` for `None`. `name` is `none` while unset. `closed` is `IOBase.__closed`. -/
structure FS where
  fd : Int := -1
  created : Bool := false
  readable : Bool := false
  writable : Bool := false
  appending : Bool := false
  seekable : Option Bool := none
  truncate : Bool := false
  closefd : Obj := ⟨"True", true⟩
  stat : Option (Option Stat) := none
  name : Option Arg := none
  closed : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The caller's buffer of `FileIO.readinto(buffer)`: its identity (`id()`) and its
contents. A fresh `bytearray` has another identity. -/
structure Buf where
  id : Nat
  data : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- A call the body made, with its arguments. `readinto` logs the length of the
`memoryview` it passes; `write` logs the object `b` by its `repr`. `osopen` and `opener`
log the `file` object they are passed (after `__init__`'s conversions). -/
inductive Ev where
  | close (fd : Int)
  | osopen (file : Arg) (flags : Nat) (perm : Nat)
  | opener (file : Arg) (flags : Nat)
  | fstat (fd : Int)
  | lseek (fd : Int) (pos whence : Arg)
  | read (fd : Int) (n : Arg)
  | readinto (fd : Int) (len : Int)
  /-- `os.readinto(fd, buffer)` with the caller's buffer (`FileIO.readinto`), by identity and
  with its contents at the call. -/
  | readintoB (fd : Int) (buf : Buf)
  | write (fd : Int) (b : String)
  | ftruncate (fd : Int) (size : Arg)
  | isatty (fd : Int)
  | warn (msg cat : String) (stacklevel : Int)
  /-- `warnings.warn(msg, cat, stacklevel=..., source=self)`. -/
  | warnSelf (msg cat : String) (stacklevel : Int)
  deriving Repr, DecidableEq, Inhabited

/-- What `opener(file, flags)` answers when it returns: an `int` (a `bool` is one) or
another object. -/
inductive OpAns where
  | int (v : Int)
  | other
  deriving Repr, DecidableEq, Inhabited

/-- The scripted `os` and the Python callbacks. -/
structure Env where
  close : Int → R Unit
  /-- `os.open(file, flags, 0o666)`, given the `file` object and the flags. -/
  osopen : Arg → Nat → R Int
  /-- `opener(file, flags)`: any code, so it answers a new `self` and its result. -/
  opener : Arg → Nat → FS → FS × R OpAns
  fstat : Int → R Stat
  lseek : Int → Arg → Arg → R Int
  read : Int → Arg → R (List Nat)
  /-- `os.readinto(fd, buffer)` for `FileIO.readinto`, given the buffer object: the
  buffer's contents afterwards and the count it answers or its exception. -/
  readinto : Int → Buf → List Nat × R Int
  write : Int → String → R Int
  ftruncate : Int → Arg → R Unit
  isatty : Int → R Bool
  /-- `warnings.warn(msg, cat, stacklevel)`: any code (a `showwarning` hook, a filter
  raising), so it answers a new `self` and returns or raises. -/
  warn : String → String → Int → FS → FS × R Unit
  deriving Inhabited

/-- Linux values of the `os.O_*` flags. -/
def oRDONLY : Nat := 0
def oWRONLY : Nat := 1
def oRDWR : Nat := 2
def oCREAT : Nat := 64
def oEXCL : Nat := 128
def oTRUNC : Nat := 512
def oAPPEND : Nat := 1024
def oCLOEXEC : Nat := 524288

/-- `errno.ESPIPE`, `errno.EISDIR` on Linux. -/
def eSPIPE : Int := 29
def eISDIR : Int := 21

/-- The `file` argument of `__init__`. -/
inductive FArg where
  | float
  /-- An `int`; `isBool` for `True`/`False`. -/
  | int (v : Int) (isBool : Bool)
  /-- Any other object (a `str`, `bytes`, a path-like), by its `repr`. -/
  | obj (repr : String)
  deriving Repr, DecidableEq, Inhabited

/-- The `mode` argument: a `str`, or another object by its `str()`. -/
inductive ModeArg where
  | str (s : String)
  | other (s : String)
  deriving Repr, DecidableEq, Inhabited

def Arg.repr : Arg → String
  | .int v => toString v
  | .obj r => r

/-! ## `__init__` (:1511-1641) -/

/-- :1595-1607: the descriptor for a name (`os.open` or the opener, which may change the
object), `none` for a descriptor passed in: the object, the calls, the result. -/
def initOpen (env : Env) (s : FS) (file : Arg) (fd : Int) (flags : Nat) (closefd : Obj)
    (opener : Bool) : FS × List Ev × R (Option Int) :=
    if fd < 0 then
      if !closefd.truthy then (s, [], .error (vErr "Cannot use closefd=False with file name"))
      else if !opener then
        -- :1599 `fd = os.open(file, flags, 0o666)`
        match env.osopen file flags with
        | .error e => (s, [.osopen file flags 0o666], .error e)
        | .ok v => (s, [.osopen file flags 0o666], .ok (some v))
      else
        -- :1601 `fd = opener(file, flags)`
        match env.opener file flags s with
        | (s, .error e) => (s, [.opener file flags], .error e)
        | (s, .ok .other) => (s, [.opener file flags], .error (tErr "expected integer from opener"))
        | (s, .ok (.int v)) =>
          if v < 0 then (s, [.opener file flags], .error (vErr s!"opener returned {v}"))
          else (s, [.opener file flags], .ok (some v))
    else (s, [], .ok none)

/-- :1611-1635, after the descriptor `fd` is known (`owned` is `owned_fd`): the object,
the calls, `owned_fd`, and the descriptor or the exception. -/
def initAfter (env : Env) (s : FS) (file : Arg) (fd : Int) (log : List Ev) (owned : Option Int)
    (closefd : Obj) : FS × List Ev × Option Int × R Int :=
  -- :1608-1609 `os.set_inheritable` is skipped: `noinherit_flag` is `O_CLOEXEC`, non-zero
  -- :1611 `self._closefd = closefd`
  let s := { s with closefd := closefd }
  -- :1612 `self._stat_atopen = os.fstat(fd)`
  let log := log ++ [.fstat fd]
  match env.fstat fd with
  | .error e => (s, log, owned, .error e)
  | .ok st =>
  let s := { s with stat := some (some st) }
  -- :1613-1620
  if st.isDir then
    (s, log, owned, .error ⟨"IsADirectoryError", s!"[Errno 21] Is a directory: {file.repr}",
      .os (some eISDIR)⟩) else
  -- :1622-1624 `_setmode` is `None`
  -- :1626 `self.name = file`
  let s := { s with name := some file }
  -- :1627-1635
  if s.appending then
    let log := log ++ [.lseek fd (.int 0) (.int 2)]
    match env.lseek fd (.int 0) (.int 2) with
    | .error e =>
      -- `except OSError as e: if e.errno != errno.ESPIPE: raise`; another class propagates
      if !e.isOS then (s, log, owned, .error e)
      else if e.errno != some eSPIPE then (s, log, owned, .error e)
      else (s, log, owned, .ok fd)
    | .ok _ => (s, log, owned, .ok fd)
  else (s, log, owned, .ok fd)

/-- The `try:` body of :1593-1635, from `owned_fd = None`: the new `self`, the calls,
`owned_fd` when it ends, and the `fd` or the exception. -/
def initTry (env : Env) (s : FS) (file : Arg) (fd : Int) (flags : Nat) (closefd : Obj)
    (opener : Bool) : FS × List Ev × Option Int × R Int :=
  match initOpen env s file fd flags closefd opener with
  | (s, log, .error e) => (s, log, none, .error e)
  | (s, log, .ok owned) => initAfter env s file (owned.getD fd) log owned closefd

/-- The mode checks of :1552-1558 and the attributes and flags of :1560-1591: the
updated object and the `os.open` flags, or the exception (raised before any attribute
is set). -/
def initMode (s : FS) (mode : ModeArg) : R (FS × Nat) :=
  -- :1552-1558
  match mode with
  | .other m => .error (tErr s!"invalid mode: {m}")
  | .str m =>
  let cs := m.toList
  if !cs.all (fun c => ['x', 'r', 'w', 'a', 'b', '+'].contains c) then
    .error (vErr s!"invalid mode: {m}") else
  if (cs.filter (fun c => ['r', 'w', 'a', 'x'].contains c)).length != 1 || (cs.filter (· == '+')).length > 1 then
    .error (vErr "Must have exactly one of create/read/write/append mode and at most one plus") else
  -- :1560-1574 (each branch only sets attributes to True)
  let sf : Option (FS × Nat) :=
    if cs.contains 'x' then some ({ s with created := true, writable := true }, oEXCL ||| oCREAT)
    else if cs.contains 'r' then some ({ s with readable := true }, 0)
    else if cs.contains 'w' then some ({ s with writable := true, truncate := true }, oCREAT ||| oTRUNC)
    else if cs.contains 'a' then some ({ s with writable := true, appending := true }, oAPPEND ||| oCREAT)
    else none
  match sf with
  | none =>
    -- unreachable after :1556: `flags` would be unbound at :1581
    .error ⟨"UnboundLocalError",
      "cannot access local variable 'flags' where it is not associated with a value", .other⟩
  | some (s, flags) =>
  -- :1576-1578
  let s := if cs.contains '+' then { s with readable := true, writable := true } else s
  -- :1580-1585 (the readable/writable attributes, which a re-`__init__` may have kept)
  let flags := flags ||| (if s.readable && s.writable then oRDWR
    else if s.readable then oRDONLY else oWRONLY)
  -- :1587-1591 `O_BINARY` absent; `noinherit_flag = O_CLOEXEC`
  .ok (s, flags ||| oCLOEXEC)

/-- `__init__` from :1538 on (after the descriptor it held was closed), with the object
`s` and the calls `log` so far. -/
def initArgs (env : Env) (s : FS) (log : List Ev) (file : FArg) (mode : ModeArg) (closefd : Obj)
    (opener : Bool) : FS × List Ev × R Unit :=
  -- :1538-1550
  let pre : FS × List Ev × R (Arg × Int) :=
    match file with
    | .float => (s, log, .error (tErr "integer argument expected, got float"))
    | .int v isBool =>
      let (s, log, w) : FS × List Ev × R Unit :=
        if isBool then
          let (s, w) := env.warn "bool is used as a file descriptor" "RuntimeWarning" 2 s
          (s, log ++ [.warn "bool is used as a file descriptor" "RuntimeWarning" 2], w)
        else (s, log, .ok ())
      match w with
      | .error e => (s, log, .error e)
      | .ok () =>
        if v < 0 then (s, log, .error (vErr "negative file descriptor"))
        else (s, log, .ok (.int v, v))
    | .obj r => (s, log, .ok (.obj r, -1))
  match pre with
  | (s, log, .error e) => (s, log, .error e)
  | (s, log, .ok (fileV, fd)) =>
  -- :1552-1591
  match initMode s mode with
  | .error e => (s, log, .error e)
  | .ok (s, flags) =>
  -- :1593-1641
  match initTry env s fileV fd flags closefd opener with
  | (s, log2, owned, .error e) =>
    -- :1636-1640 `except: self._stat_atopen = None; os.close(owned_fd); raise`
    let s := { s with stat := some none }
    match owned with
    | none => (s, log ++ log2, .error e)
    | some o =>
      match env.close o with
      | .error e' => (s, log ++ log2 ++ [.close o], .error e')
      | .ok () => (s, log ++ log2 ++ [.close o], .error e)
  | (s, log2, _, .ok fd) =>
    -- :1641
    ({ s with fd := fd }, log ++ log2, .ok ())

/-- `FileIO.__init__(self, file, mode, closefd, opener)`, _pyio.py:1511-1641, from the
state `s` (a fresh object has the class defaults; `__init__` may be called again). -/
def init (env : Env) (s : FS) (file : FArg) (mode : ModeArg) (closefd : Obj) (opener : Bool) :
    FS × List Ev × R Unit :=
  -- :1529-1536 an open fd is closed first; `self._fd = -1` runs even if close raises
  let (s, log, r) : FS × List Ev × R Unit :=
    if s.fd ≥ 0 then
      let s1 := { s with stat := some none }
      if s1.closefd.truthy then ({ s1 with fd := -1 }, [.close s.fd], env.close s.fd)
      else ({ s1 with fd := -1 }, [], .ok ())
    else (s, [], .ok ())
  match r with
  | .error e => (s, log, .error e)
  | .ok () =>
  initArgs env s log file mode closefd opener

/-! ## The methods -/

/-- `self._checkClosed()` (:473-478) for an exact `FileIO`: `closed` is `__closed`. -/
def checkClosed (s : FS) : R Unit :=
  if s.closed then .error closedErr else .ok ()

/-- `_checkReadable` (:1677-1679). -/
def checkReadable (s : FS) : R Unit :=
  if !s.readable then .error (unsupErr "File not open for reading") else .ok ()

/-- `_checkWritable` (:1681-1683; `msg` is ignored). -/
def checkWritable (s : FS) : R Unit :=
  if !s.writable then .error (unsupErr "File not open for writing") else .ok ()

/-- A `str` of code points as a Lean `String` (the `repr` of a `str` holds no surrogate). -/
def strOf (s : UnicodeObj.Str) : String := String.ofList (s.map Char.ofNat)

/-- `__getstate__` (:1649-1650), for the class whose `__name__` is `cls`:
`f"cannot pickle {self.__class__.__name__!r} object"`, the name through `str.__repr__`
(`UnicodeObj.unicodeRepr`, Objects/unicodeobject.c:12707-12795). -/
def getstate (cls : UnicodeObj.Str) : R Unit :=
  .error (tErr ("cannot pickle " ++ strOf (UnicodeObj.unicodeRepr cls) ++ " object"))

/-- The `mode` property (:1881-1902). -/
def modeOf (s : FS) : String :=
  if s.created then (if s.readable then "xb+" else "xb")
  else if s.appending then (if s.readable then "ab+" else "ab")
  else if s.readable then
    (if s.writable then (if s.truncate then "wb+" else "rb+") else "rb")
  else "wb"

/-- `_dealloc_warn(source)` (:1643-1647): the new `self`, the calls, the outcome. -/
def deallocWarn (env : Env) (s : FS) (source : String) : FS × List Ev × R Unit :=
  if decide ((0 : Int) ≤ s.fd) && s.closefd.truthy && !s.closed then
    let m := s!"unclosed file {source}"
    let (s', r) := env.warn m "ResourceWarning" 2 s
    (s', [.warnSelf m "ResourceWarning" 2], r)
  else (s, [], .ok ())

/-- `__repr__` (:1652-1664) for the class `module.qualname`. -/
def repr (s : FS) (clsName : String) : String :=
  if s.closed then s!"<{clsName} [closed]>" else
  match s.name with
  | none => s!"<{clsName} fd={s.fd} mode='{modeOf s}' closefd={s.closefd.repr}>"
  | some n => s!"<{clsName} name={n.repr} mode='{modeOf s}' closefd={s.closefd.repr}>"

def statMissing : OErr := attrErr "'FileIO' object has no attribute '_stat_atopen'"

/-- The `_blksize` property (:1667-1675). -/
def blksize (s : FS) : R Int :=
  match s.stat with
  | none => .error statMissing
  | some none => .ok ioDefaultBufferSize
  | some (some st) => if st.blksize = 0 then .ok ioDefaultBufferSize else .ok st.blksize

/-- What `read`, `readinto` and `write` answer: the `os` result or `None`. -/
inductive Out (α : Type) where
  | val (v : α)
  | none
  deriving Repr, DecidableEq, Inhabited

/-- `try: return f() except BlockingIOError: return None`. -/
def catchBlocking {α : Type} : R α → R (Out α)
  | .ok v => .ok (.val v)
  | .error e => if e.isBlocking then .ok .none else .error e

/-- `readinto(buffer)` (:1753-1760): the caller's buffer afterwards, the calls, the
answer. -/
def readinto (env : Env) (s : FS) (buffer : Buf) : Buf × List Ev × R (Out Int) :=
  match checkClosed s with
  | .error e => (buffer, [], .error e)
  | .ok () =>
  match checkReadable s with
  | .error e => (buffer, [], .error e)
  | .ok () =>
    -- :1757-1760 `try: return os.readinto(self._fd, buffer) except BlockingIOError: return None`
    let (d, r) := env.readinto s.fd buffer
    ({ buffer with data := d }, [.readintoB s.fd buffer], catchBlocking r)

/-- `write(b)` (:1762-1774), `b` by its `repr`. -/
def write (env : Env) (s : FS) (b : String) : List Ev × R (Out Int) :=
  match checkClosed s with
  | .error e => ([], .error e)
  | .ok () =>
  match checkWritable s with
  | .error e => ([], .error e)
  | .ok () => ([.write s.fd b], catchBlocking (env.write s.fd b))

/-- The `pos` argument of `seek`. -/
inductive PosArg where
  | float
  | arg (a : Arg)
  deriving Repr, DecidableEq, Inhabited

/-- `seek(pos, whence)` (:1776-1791). -/
def seek (env : Env) (s : FS) (pos : PosArg) (whence : Arg) : List Ev × R Int :=
  match pos with
  | .float => ([], .error (tErr "an integer is required"))
  | .arg p =>
  match checkClosed s with
  | .error e => ([], .error e)
  | .ok () => ([.lseek s.fd p whence], env.lseek s.fd p whence)

/-- `tell()` (:1793-1798). -/
def tell (env : Env) (s : FS) : List Ev × R Int :=
  match checkClosed s with
  | .error e => ([], .error e)
  | .ok () => ([.lseek s.fd (.int 0) (.int 1)], env.lseek s.fd (.int 0) (.int 1))

/-- `truncate(size)` (:1800-1812), `size` `none` for `None`: the new `self`, the calls, and
`size` (the one `tell()` gave for `None`). -/
def truncate (env : Env) (s : FS) (size : Option Arg) : FS × List Ev × R Arg :=
  match checkClosed s with
  | .error e => (s, [], .error e)
  | .ok () =>
  match checkWritable s with
  | .error e => (s, [], .error e)
  | .ok () =>
  let (log, sz) : List Ev × R Arg := match size with
    | some a => ([], .ok a)
    | none => match tell env s with
      | (l, .ok p) => (l, .ok (.int p))
      | (l, .error e) => (l, .error e)
  match sz with
  | .error e => (s, log, .error e)
  | .ok a =>
  let log := log ++ [.ftruncate s.fd a]
  match env.ftruncate s.fd a with
  | .error e => (s, log, .error e)
  | .ok () => ({ s with stat := some none }, log, .ok a)

/-- `close()` (:1814-1826), then `RawIOBase`'s `IOBase.close` (:390-398), whose
`self.flush()` is `IOBase.flush` (:380-386): its `_checkClosed` passes, the object not
being closed yet. -/
def close (env : Env) (s : FS) : FS × List Ev × R Unit :=
  if s.closed then (s, [], .ok ()) else
  let s := { s with stat := some none }
  let (log, r) : List Ev × R Unit :=
    if s.closefd.truthy && decide ((0 : Int) ≤ s.fd) then ([.close s.fd], env.close s.fd) else ([], .ok ())
  -- `finally: super().close()`: flush passes, `__closed = True`
  ({ s with closed := true }, log, r)

/-- `seekable()` (:1828-1838): the answer is cached in `_seekable`. -/
def seekable (env : Env) (s : FS) : FS × List Ev × R Bool :=
  match checkClosed s with
  | .error e => (s, [], .error e)
  | .ok () =>
  match s.seekable with
  | some b => (s, [], .ok b)
  | none =>
    match tell env s with
    | (l, .error e) =>
      if e.isOS then ({ s with seekable := some false }, l, .ok false) else (s, l, .error e)
    | (l, .ok _) => ({ s with seekable := some true }, l, .ok true)

/-- `readable()` (:1840-1843). -/
def readable (s : FS) : R Bool := (checkClosed s).map (fun _ => s.readable)
/-- `writable()` (:1845-1848). -/
def writable (s : FS) : R Bool := (checkClosed s).map (fun _ => s.writable)
/-- `fileno()` (:1850-1853). -/
def fileno (s : FS) : R Int := (checkClosed s).map (fun _ => s.fd)

/-- `isatty()` (:1855-1858). -/
def isatty (env : Env) (s : FS) : List Ev × R Bool :=
  match checkClosed s with
  | .error e => ([], .error e)
  | .ok () => ([.isatty s.fd], env.isatty s.fd)

/-- `_isatty_open_only()` (:1860-1873): no closed check. -/
def isattyOpenOnly (env : Env) (s : FS) : List Ev × R Bool :=
  match s.stat with
  | none => ([], .error statMissing)
  | some (some st) => if !st.isChr then ([], .ok false) else ([.isatty s.fd], env.isatty s.fd)
  | some none => ([.isatty s.fd], env.isatty s.fd)

/-! ## `readall` (:1707-1751) and `read` (:1685-1705) -/

/-- The `while n := os.readinto(fd, memoryview(result)[bytes_read:])` loop of
:1740-1743, `ans` the successive answers of `os.readinto` (the bytes it stores: at most the
view's length; an exhausted script answers `0`, end of file), from the bytes read `acc`
and `len(result)`: the calls, the bytes read and `len(result)` when the loop stopped, and
the exception that stopped it, if any. -/
def readLoop (fd : Int) : List (R (List Nat)) → List Nat → Int →
    List Ev × List Nat × Int × Option OErr
  | [], acc, len => ([.readinto fd (len - acc.length)], acc, len, none)
  | a :: rest, acc, len =>
    let ev := Ev.readinto fd (len - acc.length)
    match a with
    | .error e => ([ev], acc, len, some e)
    | .ok d =>
      let d := d.take (len - acc.length).toNat
      if d.length = 0 then ([ev], acc, len, none) else
      -- :1741 `bytes_read += n`
      let acc := acc ++ d
      -- :1742-1743 `if bytes_read >= len(result): result.resize(_new_buffersize(bytes_read))`
      let len := if acc.length ≥ len then newBuffersize acc.length else len
      let (l, r) := readLoop fd rest acc len
      (ev :: l, r)

/-- The buffer size of `readall` (:1720-1735), from `_stat_atopen` (`none` for `None`):
the `os.lseek` call it makes and the size, or the exception. -/
def allocSize (env : Env) (fd : Int) (st : Option Stat) : List Ev × R Int :=
  match st with
  | some st =>
    if st.size ≤ 0 then ([], .ok ioDefaultBufferSize) else
    if st.size > 65536 then
      -- `try: pos = os.lseek(...) ... except OSError: pass`
      match env.lseek fd (.int 0) (.int 1) with
      | .ok pos => ([.lseek fd (.int 0) (.int 1)],
          .ok (if st.size ≥ pos then st.size - pos + 1 else st.size + 1))
      | .error e => ([.lseek fd (.int 0) (.int 1)], if e.isOS then .ok (st.size + 1) else .error e)
    else ([], .ok (st.size + 1))
  | none => ([], .ok ioDefaultBufferSize)

/-- `readall()` (:1707-1751), `ans` the answers of `os.readinto`. -/
def readall (env : Env) (s : FS) (ans : List (R (List Nat))) : List Ev × R (Out (List Nat)) :=
  match checkClosed s with
  | .error e => ([], .error e)
  | .ok () =>
  match checkReadable s with
  | .error e => ([], .error e)
  | .ok () =>
  match s.stat with
  | none => ([], .error statMissing)
  | some st =>
  match allocSize env s.fd st with
  | (log, .error e) => (log, .error e)
  | (log, .ok bufsize) =>
  -- :1737-1743
  let (l2, acc, len, stop) := readLoop s.fd ans [] bufsize
  let log := log ++ l2
  -- :1744-1746 `except BlockingIOError: if not bytes_read: return None`
  let r : R Unit := match stop with
    | none => .ok ()
    | some e => if e.isBlocking then .ok () else .error e
  match r with
  | .error e => (log, .error e)
  | .ok () =>
  if stop.isSome && acc.length = 0 then (log, .ok .none) else
  -- :1748-1749
  if len - acc.length < 1 then (log, .error ⟨"AssertionError",
    "os.readinto buffer size 0 will result in erroneous EOF / returns 0", .other⟩) else
  -- :1750-1751 `result.resize(bytes_read); return result.take_bytes()`
  (log, .ok (.val acc))


/-- The `size` argument of `read`: `None`, an `int`, or another object whose `size < 0`
answers or raises. -/
inductive SizeArg where
  | none
  | int (n : Int)
  | obj (repr : String) (lt0 : R Bool)
  deriving Inhabited

/-- `read(size)` (:1685-1705). -/
def read (env : Env) (s : FS) (size : SizeArg) (ans : List (R (List Nat))) :
    List Ev × R (Out (List Nat)) :=
  match checkClosed s with
  | .error e => ([], .error e)
  | .ok () =>
  match checkReadable s with
  | .error e => ([], .error e)
  | .ok () =>
  let neg : R (Option Arg) := match size with
    | .none => .ok none
    | .int n => .ok (if n < 0 then none else some (.int n))
    | .obj r lt => lt.map (fun b => if b then none else some (.obj r))
  match neg with
  | .error e => ([], .error e)
  | .ok none => readall env s ans
  | .ok (some a) => ([.read s.fd a], catchBlocking (env.read s.fd a))

end PyLean.PyIO.FIO
