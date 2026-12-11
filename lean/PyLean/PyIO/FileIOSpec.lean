import PyLean.PyIO.FileIO

/-!
End-to-end characterisations of `_pyio.FileIO`'s methods (`PyIO/FileIO.lean`), each for
every state, every argument and every behaviour of the scripted `os` and callbacks: the
exact answer or exception, every call with its arguments, and the attributes afterwards.
-/

namespace PyLean.PyIO.FIO

open PyLean

set_option linter.unusedSimpArgs false

/-! ## The guards -/

/-- `_checkReadable()` and `_checkWritable()` (:1677-1683), for every state: they raise
`UnsupportedOperation` (an `OSError` and a `ValueError`, with `errno` `None`) with
'File not open for reading' / 'File not open for writing' exactly when the attribute is
false, and return `None` otherwise; neither looks at `closed`. -/
def CheckRWSpec : Prop := ∀ s : FS,
  checkReadable s = (if s.readable then .ok () else
    .error ⟨"UnsupportedOperation", "File not open for reading", .os none⟩) ∧
  checkWritable s = (if s.writable then .ok () else
    .error ⟨"UnsupportedOperation", "File not open for writing", .os none⟩)

theorem checkRWSpec_proven : CheckRWSpec := by
  intro s
  constructor <;> simp only [checkReadable, checkWritable, unsupErr] <;> split <;> simp_all

/-- `readable()`, `writable()` and `fileno()` (:1840-1853), for every state: on a closed
file `ValueError('I/O operation on closed file.')`, otherwise `_readable`, `_writable`,
`_fd` as they are; none changes the object. -/
def InquirySpec : Prop := ∀ s : FS,
  let c : R Unit := if s.closed then .error ⟨"ValueError", "I/O operation on closed file.", .other⟩
    else .ok ()
  readable s = c.map (fun _ => s.readable) ∧ writable s = c.map (fun _ => s.writable) ∧
  fileno s = c.map (fun _ => s.fd)

theorem inquirySpec_proven : InquirySpec := by
  intro s
  exact ⟨rfl, rfl, rfl⟩

/-- `__getstate__()` (:1649-1650), for every class name: `TypeError("cannot pickle
'<name>' object")` (the name through `!r`, here an identifier). -/
def GetstateSpec : Prop := ∀ cls : String,
  getstate cls = .error ⟨"TypeError", "cannot pickle '" ++ cls ++ "' object", .other⟩

theorem getstateSpec_proven : GetstateSpec := by
  intro cls
  simp only [getstate, tErr]
  rfl

/-- The `mode` property (:1881-1902), for every combination of the attributes: `'xb'`
when created, `'ab'` when appending, `'wb'` when only writable, `'rb'` when only
readable, and with `+` when also readable; a readable and writable non-appending,
non-created file is `'wb+'` when it truncated and `'rb+'` otherwise. -/
def ModeSpec : Prop := ∀ s : FS,
  modeOf s =
    (if s.created then "xb" else if s.appending then "ab"
     else if s.readable ∧ ¬ s.writable then "rb"
     else if ¬ s.readable then "wb"
     else if s.truncate then "wb" else "rb") ++
    (if s.readable ∧ (s.created ∨ s.appending ∨ s.writable) then "+" else "")

theorem modeSpec_proven : ModeSpec := by
  intro s
  unfold modeOf
  cases s.created <;> cases s.appending <;> cases s.readable <;> cases s.writable <;>
    cases s.truncate <;> rfl

/-- `_blksize` (:1667-1675), for every state: `AttributeError` when `_stat_atopen` was
never set, `DEFAULT_BUFFER_SIZE` (131072) when it is `None` or its `st_blksize` is 0, and
`st_blksize` otherwise (whatever its sign). -/
def BlksizeSpec : Prop := ∀ s : FS,
  blksize s = match s.stat with
    | none => .error ⟨"AttributeError", "'FileIO' object has no attribute '_stat_atopen'", .other⟩
    | some none => .ok 131072
    | some (some st) => .ok (if st.blksize = 0 then 131072 else st.blksize)

theorem blksizeSpec_proven : BlksizeSpec := by
  intro s
  unfold blksize statMissing attrErr ioDefaultBufferSize
  rcases s.stat with _ | _ | st
  · rfl
  · rfl
  · simp only []; split <;> rfl

/-- `_isatty_open_only()` (:1860-1873), for every state and `os.isatty`: no closed check;
`AttributeError` when `_stat_atopen` was never set; `False` with no call when the stat
taken at open is not a character device; otherwise exactly one `os.isatty(fd)`, whose
answer or exception is the result. -/
def IsattyOpenOnlySpec : Prop := ∀ (env : Env) (s : FS),
  isattyOpenOnly env s = match s.stat with
    | none => ([], .error ⟨"AttributeError", "'FileIO' object has no attribute '_stat_atopen'", .other⟩)
    | some (some st) => if st.isChr then ([.isatty s.fd], env.isatty s.fd) else ([], .ok false)
    | some none => ([.isatty s.fd], env.isatty s.fd)

theorem isattyOpenOnlySpec_proven : IsattyOpenOnlySpec := by
  intro env s
  unfold isattyOpenOnly statMissing attrErr
  rcases s.stat with _ | _ | st
  · rfl
  · rfl
  · simp only []; cases st.isChr <;> rfl

/-- `isatty()` (:1855-1858), for every state and `os.isatty`: closed raises the closed
`ValueError` with no call; otherwise one `os.isatty(fd)`, its answer or exception. -/
def IsattySpec : Prop := ∀ (env : Env) (s : FS),
  isatty env s = if s.closed then ([], .error ⟨"ValueError", "I/O operation on closed file.", .other⟩)
    else ([.isatty s.fd], env.isatty s.fd)

theorem isattySpec_proven : IsattySpec := by
  intro env s
  unfold isatty checkClosed closedErr vErr
  cases s.closed <;> rfl

/-- `tell()` (:1793-1798), for every state and `os.lseek`: closed raises the closed
`ValueError` with no call; otherwise one `os.lseek(fd, 0, SEEK_CUR)`, its answer or
exception (an `OSError` for a pipe propagates). -/
def TellSpec : Prop := ∀ (env : Env) (s : FS),
  tell env s = if s.closed then ([], .error ⟨"ValueError", "I/O operation on closed file.", .other⟩)
    else ([.lseek s.fd (.int 0) (.int 1)], env.lseek s.fd (.int 0) (.int 1))

theorem tellSpec_proven : TellSpec := by
  intro env s
  unfold tell checkClosed closedErr vErr
  cases s.closed <;> rfl

/-- `seek(pos, whence)` (:1776-1791), for every state, position, whence and `os.lseek`:
a `float` position raises `TypeError('an integer is required')` first, even on a closed
file; then closed raises the closed `ValueError`; otherwise one `os.lseek(fd, pos,
whence)` with both arguments as given (any object: `os` validates them), whose answer
or exception is the result. -/
def SeekSpec : Prop := ∀ (env : Env) (s : FS) (pos : PosArg) (whence : Arg),
  seek env s pos whence = match pos with
    | .float => ([], .error ⟨"TypeError", "an integer is required", .other⟩)
    | .arg p => if s.closed then ([], .error ⟨"ValueError", "I/O operation on closed file.", .other⟩)
        else ([.lseek s.fd p whence], env.lseek s.fd p whence)

theorem seekSpec_proven : SeekSpec := by
  intro env s pos whence
  unfold seek checkClosed closedErr vErr tErr
  cases pos <;> simp only [] <;> cases s.closed <;> rfl

/-- What `except BlockingIOError: return None` makes of an `os` answer. -/
def noneOnBlocking {α : Type} (r : R α) : R (Out α) :=
  match r with
  | .ok v => .ok (.val v)
  | .error e => match e.kind with
    | .blocking _ => .ok .none
    | _ => .error e

/-- `readinto(buffer)` (:1753-1760) and `write(b)` (:1762-1774), for every state and
`os` answer: closed raises the closed `ValueError`, then a file not open for reading
(writing) raises `UnsupportedOperation('File not open for reading')` (`writing`), with
no call; otherwise one `os.readinto(fd, buffer)` (`os.write(fd, b)`), whose count is
answered, a `BlockingIOError` (any `errno`) becomes `None`, and any other exception
propagates unchanged. -/
def ReadintoWriteSpec : Prop := ∀ (env : Env) (s : FS) (b : String),
  let closedE : OErr := ⟨"ValueError", "I/O operation on closed file.", .other⟩
  readinto env s = (if s.closed then ([], .error closedE)
    else if ¬ s.readable then ([], .error ⟨"UnsupportedOperation", "File not open for reading", .os none⟩)
    else ([.readintoB s.fd], noneOnBlocking (env.readinto s.fd))) ∧
  write env s b = (if s.closed then ([], .error closedE)
    else if ¬ s.writable then ([], .error ⟨"UnsupportedOperation", "File not open for writing", .os none⟩)
    else ([.write s.fd b], noneOnBlocking (env.write s.fd b)))

theorem catchBlocking_eq {α : Type} (r : R α) : catchBlocking r = noneOnBlocking r := by
  cases r with
  | ok v => rfl
  | error e => rcases e with ⟨c, m, k⟩; cases k <;> rfl

theorem readintoWriteSpec_proven : ReadintoWriteSpec := by
  intro env s b
  simp only [readinto, write, checkClosed, checkReadable, checkWritable, closedErr, vErr, unsupErr,
    catchBlocking_eq]
  constructor <;> cases s.closed <;> cases s.readable <;> cases s.writable <;> rfl

/-- `truncate(size)` (:1800-1812), for every state, size and `os` answers: closed raises
the closed `ValueError`, then a file not open for writing `UnsupportedOperation('File
not open for writing')`, with no call; `size=None` takes `tell()` (one `os.lseek(fd, 0,
SEEK_CUR)`, whose exception propagates); then one `os.ftruncate(fd, size)`: its exception
propagates with the object unchanged; otherwise `_stat_atopen` becomes `None` (no other
attribute changes) and the size (the object given, or the position) is answered. -/
def TruncateSpec : Prop := ∀ (env : Env) (s : FS) (size : Option Arg),
  truncate env s size =
    if s.closed then (s, [], .error ⟨"ValueError", "I/O operation on closed file.", .other⟩)
    else if ¬ s.writable then
      (s, [], .error ⟨"UnsupportedOperation", "File not open for writing", .os none⟩)
    else
      let pre : List Ev × R Arg := match size with
        | some a => ([], .ok a)
        | none => ([.lseek s.fd (.int 0) (.int 1)], (env.lseek s.fd (.int 0) (.int 1)).map .int)
      match pre with
      | (l, .error e) => (s, l, .error e)
      | (l, .ok a) =>
        match env.ftruncate s.fd a with
        | .error e => (s, l ++ [.ftruncate s.fd a], .error e)
        | .ok () => ({ s with stat := some none }, l ++ [.ftruncate s.fd a], .ok a)

theorem truncateSpec_proven : TruncateSpec := by
  intro env s size
  unfold truncate checkClosed checkWritable closedErr vErr unsupErr
  cases hc : s.closed
  · cases hw : s.writable
    · rfl
    · simp only [Bool.false_eq_true, ite_false, Bool.not_true, ite_true, not_true_eq_false]
      cases size with
      | some a => cases env.ftruncate s.fd a <;> rfl
      | none =>
        simp only [tell, checkClosed, hc, Bool.false_eq_true, ite_false]
        cases h : env.lseek s.fd (.int 0) (.int 1) with
        | error e => rfl
        | ok p => cases env.ftruncate s.fd (.int p) <;> rfl
  · rfl

/-- `close()` (:1814-1826, then `IOBase.close`, :390-398), for every state and
`os.close`: a closed file is left alone with no call; otherwise `_stat_atopen` becomes
`None`, `os.close(fd)` is called once exactly when `closefd` is truthy and `fd >= 0`,
and the object is closed in every case (the `finally`), even when `os.close` raised,
whose exception then propagates; `_fd` is kept. -/
def CloseSpec : Prop := ∀ (env : Env) (s : FS),
  close env s =
    if s.closed then (s, [], .ok ())
    else
      let s' := { s with stat := some none, closed := true }
      if s.closefd.truthy ∧ 0 ≤ s.fd then (s', [.close s.fd], env.close s.fd)
      else (s', [], .ok ())

theorem closeSpec_proven : CloseSpec := by
  intro env s
  unfold close
  cases s.closed
  · simp only [Bool.false_eq_true, ite_false]
    by_cases h : s.closefd.truthy = true ∧ 0 ≤ s.fd
    · have : (s.closefd.truthy && decide ((0 : Int) ≤ s.fd)) = true := by simp [h.1, h.2]
      simp [h.1, h.2]
    · have : (s.closefd.truthy && decide ((0 : Int) ≤ s.fd)) = false := by
        cases hc : s.closefd.truthy <;> simp_all
      simp only [this, Bool.false_eq_true, ite_false, h]
  · rfl

/-- `seekable()` (:1828-1838), for every state and `os.lseek`: closed raises the closed
`ValueError` with no call; a cached `_seekable` is answered with no call; otherwise
`tell()` runs one `os.lseek(fd, 0, SEEK_CUR)`: success caches and answers `True`, an
`OSError` (any subclass, `BlockingIOError` included) caches and answers `False`, and any
other exception propagates with nothing cached. -/
def SeekableSpec : Prop := ∀ (env : Env) (s : FS),
  seekable env s =
    if s.closed then (s, [], .error ⟨"ValueError", "I/O operation on closed file.", .other⟩)
    else match s.seekable with
      | some b => (s, [], .ok b)
      | none =>
        let l : List Ev := [.lseek s.fd (.int 0) (.int 1)]
        match env.lseek s.fd (.int 0) (.int 1) with
        | .ok _ => ({ s with seekable := some true }, l, .ok true)
        | .error e => match e.kind with
          | .other => (s, l, .error e)
          | _ => ({ s with seekable := some false }, l, .ok false)

theorem seekableSpec_proven : SeekableSpec := by
  intro env s
  unfold seekable checkClosed closedErr vErr
  cases hc : s.closed
  · simp only [Bool.false_eq_true, ite_false]
    cases s.seekable with
    | some b => rfl
    | none =>
      simp only [tell, checkClosed, hc, Bool.false_eq_true, ite_false]
      cases h : env.lseek s.fd (.int 0) (.int 1) with
      | ok p => rfl
      | error e => rcases e with ⟨c, m, k⟩; cases k <;> rfl
  · rfl

/-- `_dealloc_warn(source)` (:1643-1647), for every state, source and `warnings.warn`:
exactly when `fd >= 0`, `closefd` is truthy and the file is not closed, one
`warnings.warn("unclosed file <repr(source)>", ResourceWarning, stacklevel=2,
source=self)`, whose changes to the object (re-entry) are kept and whose exception
propagates; otherwise no call and nothing changes. -/
def DeallocWarnSpec : Prop := ∀ (env : Env) (s : FS) (source : String),
  deallocWarn env s source =
    if 0 ≤ s.fd ∧ s.closefd.truthy ∧ ¬ s.closed then
      let r := env.warn ("unclosed file " ++ source) "ResourceWarning" 2 s
      (r.1, [.warnSelf ("unclosed file " ++ source) "ResourceWarning" 2], r.2)
    else (s, [], .ok ())

theorem deallocWarnSpec_proven : DeallocWarnSpec := by
  intro env s source
  unfold deallocWarn
  have hm : s!"unclosed file {source}" = "unclosed file " ++ source := rfl
  by_cases h : 0 ≤ s.fd ∧ s.closefd.truthy = true ∧ ¬ s.closed = true
  · have : (decide ((0 : Int) ≤ s.fd) && s.closefd.truthy && !s.closed) = true := by
      simp [h.1, h.2.1, h.2.2]
    simp only [this, ite_true, h, hm]
    rfl
  · have : (decide ((0 : Int) ≤ s.fd) && s.closefd.truthy && !s.closed) = false := by
      cases hc : s.closed <;> cases ht : s.closefd.truthy <;> by_cases hf : (0 : Int) ≤ s.fd <;>
        simp_all
    simp only [this, Bool.false_eq_true, ite_false, h]

/-- `__repr__()` (:1652-1664), for every state and class name: `<cls [closed]>` when
closed; else `<cls name=R mode='M' closefd=C>` with `R` the `repr` of `name` when the
attribute is set, and `<cls fd=N mode='M' closefd=C>` with the descriptor when it is
not (the `AttributeError` is caught); `M` is the `mode` property and `C` the `repr` of
`closefd` as given. -/
def ReprSpec : Prop := ∀ (s : FS) (cls : String),
  repr s cls =
    if s.closed then "<" ++ cls ++ " [closed]>"
    else "<" ++ cls ++ (match s.name with
        | none => " fd=" ++ toString s.fd
        | some n => " name=" ++ n.repr) ++
      " mode='" ++ modeOf s ++ "' closefd=" ++ s.closefd.repr ++ ">"

theorem reprSpec_proven : ReprSpec := by
  intro s cls
  unfold repr
  cases s.closed
  · simp only [Bool.false_eq_true, ite_false]
    cases s.name <;> simp [String.append_assoc] <;> rfl
  · rfl

end PyLean.PyIO.FIO
