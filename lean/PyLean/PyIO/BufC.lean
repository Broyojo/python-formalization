import PyLean.PyIO.BufRaw
import PyLean.PyIO.IOBaseClose
import PyLean.UnicodeObj.Repr

/-!
`Modules/_io/bufferedio.c`: `BufferedReader`, `BufferedWriter`, `BufferedRandom`
over the scripted, re-entrant `Raw`, CPython 3.15.2.

`BufS` holds the fields of `buffered` (bufferedio.c:223-265); positions are
`Py_off_t`. Every call on the raw stream is a Python callback that can raise,
answer anything, or re-enter the buffered object: `BM` carries the handler `CH`
that runs a re-entered operation, so the lock (`ENTER_BUFFERED`, :329-338, and
`_enter_buffered_busy`, :294-327), the checks done before it is taken, and the
fields re-read after each callback are all part of the model.

* `self->raw == NULL` (after `detach`, until `__init__` stores a raw again) is
  `rawNull`, and `detached` is the flag of the same name; a method call or attribute
  read on it dereferences `Py_TYPE(NULL)`, which is `crashErr` (the process dies).
* `self->buffer == NULL` after `close` is `!hasBuf`.
* Uninitialized memory (the `PyMem_Malloc`ed buffer, an unfilled
  `PyBytesWriter`) holds `uninit`.
* The interpreter is not finalizing and the raw is not exactly `FileIO`, so
  `_enter_buffered_busy` only raises and `fast_closed_checks` is 0.
-/

namespace PyLean.PyIO

open PyLean

/-- A pending signal's Python handler, which `PyErr_CheckSignals()` runs
(`_PyErr_CheckSignalsTstate`, Modules/signalmodule.c). The handler is arbitrary Python code; what
it can do to this object is call one of its operations (`op`, run by the handler of re-entered
operations, the same one a raw callback's hook uses: with the lock held, a locking method meets
`_enter_buffered_busy`), catch that operation's exception (`catches`) or let it through, and then
raise `exc` (the exception with the MRO of its class) or return. -/
structure SigH where
  op : Option BfOp := none
  catches : Bool := false
  exc : Option (PyExc × List String) := none
  deriving Repr, DecidableEq, Inhabited

structure BufS where
  raw : Raw
  ok : Bool
  detached : Bool
  /-- `self->raw == NULL`. -/
  rawNull : Bool
  readable : Bool
  writable : Bool
  /-- `self->owner` is this thread: the lock is held. -/
  locked : Bool
  absPos : Int
  /-- `self->buffer != NULL`. -/
  hasBuf : Bool
  buffer : List Nat
  pos : Int
  rawPos : Int
  readEnd : Int
  writePos : Int
  writeEnd : Int
  /-- `buffer_size`, a `Py_ssize_t`: a refused `__init__` stores any value (:1605). -/
  size : Int
  /-- The last exception a raw `write`, `seek` or `tell`, or a signal handler run by
  `PyErr_CheckSignals`, raised, with the MRO of its class, for
  `PyErr_GivenExceptionMatches(exc, PyExc_BlockingIOError)`. -/
  rawExc : Option (PyExc × List String)
  /-- The process died. -/
  crashed : Bool
  /-- Which lock `self->lock` is: `_buffered_init` frees it and allocates a new one. -/
  lockGen : Nat
  /-- Which allocation `self->buffer` is: `_buffered_init` frees it (:846-847). A view
  handed to the raw stream before that points into freed memory. -/
  bufGen : Nat
  /-- `buffer_mask`: `buffer_size - 1` when the size was a power of two at the last
  successful `_buffered_init`, else 0 (:861-868). -/
  mask : Nat
  /-- With `crashed`: the process did not die but blocks forever. -/
  blocked : Bool
  /-- With `crashed`: undefined behaviour (a `memcpy` of a negative length cast to
  `size_t`): the process may die at once or run on with a corrupted heap. -/
  corrupt : Bool
  /-- The allocator, an oracle: `PyMem_Malloc(n)` succeeds exactly when `n < allocLimit`.
  A property of the machine, not of CPython: statements quantify over it, and the
  difftest runs with `testAllocLimit`. -/
  allocLimit : Nat
  /-- `Py_ReprEnter(self)` has been entered and not left: a `buffered_repr` of this object is
  formatting its name (`%R`, bufferedio.c:1557-1562). Per thread; the model has one thread. -/
  inRepr : Bool := false
  /-- `self->finalizing`, the writable member `_finalizing` (bufferedio.c:2578, :2637, :2754):
  `buffered_dealloc` sets it (:429), `iobase_finalize` sets it through the attribute
  (Modules/_io/iobase.c:319-321), and so can any caller. -/
  finalizing : Bool := false
  /-- An oracle for `PyErr_CheckSignals()`: the Python handler of a signal pending when the C
  code next checks (none: no signal pending). The difftest harness sets none; statements
  quantify over it. -/
  signal : Option SigH := none
  deriving Repr, DecidableEq, Inhabited

/-- A byte of memory nobody wrote. -/
def uninit : Nat := 256

/-- The handler for a re-entered operation. -/
abbrev CH := BfOp → SM BufS Val

/-- A C method body: state and exceptions, plus the handler for re-entry. -/
def BM (α : Type) := CH → BufS → BufS × Py α

instance : Monad BM where
  pure a := fun _ s => (s, .ok a)
  bind m f := fun R s =>
    match m R s with
    | (s', .ok a) => f a R s'
    | (s', .error e) => (s', .error e)

namespace BC2

def get : BM BufS := fun _ s => (s, .ok s)
def put (s : BufS) : BM Unit := fun _ _ => (s, .ok ())
def mod (f : BufS → BufS) : BM Unit := fun _ s => (f s, .ok ())
def thr {α : Type} (e : PyExc) : BM α := fun _ s => (s, .error e)
/-- Run `m` and hand its outcome to the caller even when it raised, as the C code
does with `PyErr_GetRaisedException`. A crash is not an exception: nothing after it runs. -/
def attempt {α : Type} (m : BM α) : BM (Py α) := fun R s =>
  let (s', r) := m R s
  if s'.crashed then (s', match r with | .ok _ => .error crashErr | .error e => .error e)
  else (s', .ok r)
def ofPy {α : Type} (r : Py α) : BM α := fun _ s => (s, r)

def className (s : BufS) : String :=
  if !s.readable then "BufferedWriter" else if !s.writable then "BufferedReader" else "BufferedRandom"

def validRead (s : BufS) : Bool := s.readable && s.readEnd != -1
def validWrite (s : BufS) : Bool := s.writable && s.writeEnd != -1

/-- `READAHEAD`, bufferedio.c:397-399. -/
def readahead (s : BufS) : Int := if s.readable && validRead s then s.readEnd - s.pos else 0

/-- `RAW_OFFSET`, bufferedio.c:401-403. -/
def rawOffset (s : BufS) : Int :=
  if (validRead s || validWrite s) && decide (s.rawPos ≥ 0) then s.rawPos - s.pos else 0

/-- `ADJUST_POSITION`, bufferedio.c:390-395. -/
def adjust (s : BufS) (n : Int) : BufS :=
  let s := { s with pos := n }
  if validRead s && decide (s.readEnd < s.pos) then { s with readEnd := s.pos } else s

def initErr (s : BufS) : PyExc :=
  .valueError (if s.detached then "raw stream has been detached" else "I/O operation on uninitialized object")

/-- `CHECK_INITIALIZED`, bufferedio.c:340-350 (and `_INT`, :352-362). -/
def checkInit : BM Unit := do
  let s ← get
  if !s.ok then thr (initErr s)

/-- `buffered_repr` (:1540-1572) of our objects: the raw has no `name`, and a
detached object's `name` raises the `ValueError` that is cleared. -/
def reprC (s : BufS) : String := s!"<_io.{className s}>"

/-- `LEAVE_BUFFERED`, bufferedio.c:334-338. -/
def leave : BM Unit := mod fun s => { s with locked := false }

/-- The process died. -/
def crash {α : Type} : BM α := do
  mod fun s => { s with crashed := true }
  thr crashErr

/-- Undefined behaviour: no outcome after this can be predicted. -/
def corruptC {α : Type} : BM α := do
  mod fun s => { s with crashed := true, corrupt := true }
  thr crashErr

/-- The process loops forever: nothing after this runs either. -/
def hangC {α : Type} : BM α := do
  mod fun s => { s with crashed := true, blocked := true }
  thr hangErr

/-- The start of a callback into the raw stream: the harness raw logs the call
and may first re-enter the buffered object (through the handler). -/
def callback (c : RCall) : BM Unit := fun R s =>
  let (r, h) := s.raw.enter c
  let s := { s with raw := r }
  match h with
  | none => (s, .ok ())
  | some op =>
    -- the re-entered operation's own raw exceptions are handled inside it (the harness
    -- catches what it raises): they are not what this call raises
    let saved := s.rawExc
    let (s, v) := R op s
    let s := { s with raw := s.raw.note v, rawExc := saved }
    if s.crashed then (s, .error crashErr) else (s, .ok ())

/-- A method call or attribute read on `self->raw` through `PyObject_CallMethod*`
or `PyObject_GetAttr`: with `self->raw == NULL` (`detach`) these read
`Py_TYPE(NULL)`. -/
def onRaw {α : Type} (c : RCall) (f : Raw → Raw × α) : BM α := do
  let s ← get
  if s.rawNull then crash
  callback c
  let s ← get
  let (r, a) := f s.raw
  put { s with raw := r }
  pure a

/-- A call on the raw object a caller already holds (not read from `self->raw`). -/
def onRawObj {α : Type} (c : RCall) (f : Raw → Raw × α) : BM α := do
  callback c
  let s ← get
  let (r, a) := f s.raw
  put { s with raw := r }
  pure a

/-- `PyObject_CallMethodObjArgs(self->raw, ...)`: it checks for `NULL`
(Objects/call.c:941-943, `null_error`). -/
def onRawObjArgs {α : Type} (c : RCall) (f : Raw → Raw × α) : BM α := do
  let s ← get
  if s.rawNull then thr (.named "SystemError" "null argument to internal routine")
  onRaw c f

/-- `raw.readable()`, `raw.writable()` or `raw.seekable()` through
`PyObject_CallMethodNoArgs(self->raw, ...)`: a callback whose answer is any object. -/
def inquiry (c : RCall) (flag : Raw → Bool) : BM QAns := do
  let r ← onRaw c (fun r => r.inquire (flag r))
  ofPy r

/-- The same call on the `raw` argument of a constructor (not `self->raw`). -/
def inquiryObj (c : RCall) (flag : Raw → Bool) : BM QAns := do
  let r ← onRawObj c (fun r => r.inquire (flag r))
  ofPy r

/-- `_PyIOBase_check_seekable`/`_readable`/`_writable(state, raw, Py_True)`,
Modules/_io/iobase.c:413-428, :446-461, :479-494: the answer must be `True` itself
(`res != Py_True` refuses `1`). -/
def checkInq (a : QAns) (msg : String) : BM Unit :=
  if a = .bool true then pure () else thr (unsupportedOp msg)

/-- `PyObject_IsTrue(o)` on an object the raw stream returned: its `__bool__` is the raw's
user code (`Raw.truth`), which may raise. -/
def truthC (o : CObj) : BM Bool := do
  let r ← (do
    let s ← get
    let (r, a) := s.raw.truth o
    put { s with raw := r }
    pure a : BM (Py Bool))
  ofPy r

/-- `buffered_closed`, bufferedio.c:521-532: `CHECK_INITIALIZED_INT` (:525), `res =
PyObject_GetAttr(self->raw, "closed")` whose failure is -1 (:526-528), then
`PyObject_IsTrue(res)` (:529), whose failure is -1 too. -/
def bufferedClosed : BM Bool := do
  checkInit
  let r ← onRaw .closed Raw.closedAttr
  let o ← ofPy r
  truthC o

/-- `IS_CLOSED`, bufferedio.c:364-368. -/
def isClosed : BM Bool := do
  let s ← get
  if !s.hasBuf then pure true else bufferedClosed

/-- `CHECK_CLOSED`, bufferedio.c:370-382: `READAHEAD` is read after `IS_CLOSED`. -/
def checkClosed (msg : String) : BM Unit := do
  let c ← isClosed
  let s ← get
  if c && decide (readahead s = 0) then thr (.valueError msg)

/-- `_bufferedreader_reset_buf`, bufferedio.c:1578-1581. -/
def resetRead : BM Unit := mod fun s => { s with readEnd := -1 }
/-- `_bufferedwriter_reset_buf`, bufferedio.c:1925-1929. -/
def resetWrite : BM Unit := mod fun s => { s with writePos := 0, writeEnd := -1 }

/-- A `Py_off_t` (`long long`, 64 bits on LP64) result of `+`/`-`, in two's complement:
CPython is compiled with `-fno-strict-overflow` by default (configure.ac:2563-2565, the flag
found at :2305-2321), so signed overflow wraps instead of being undefined. -/
def offWrap (x : Int) : Int := (x + 2 ^ 63) % 2 ^ 64 - 2 ^ 63

/-- `PyNumber_AsOff_t(res, PyExc_ValueError)` on LP64. -/
def asOff (v : Int) : BM Int :=
  if InSsize v then pure v
  else thr (.valueError "cannot fit 'int' into an offset-sized integer")

/-- The tail of `_buffered_raw_tell`/`_buffered_raw_seek`, bufferedio.c:791-801, :824-834. -/
def checkPos : IRes → BM Int
  | .wrong => thr strIndexErr
  | .int n => do
    let n ← asOff n
    if n < 0 then thr (osError s!"Raw stream returned invalid position {n}")
    mod fun s => { s with absPos := n }
    pure n

/-- `_buffered_raw_tell`, bufferedio.c:783-802. -/
def rawTell : BM Int := do
  let r ← onRaw .tell Raw.tell
  match r with
  | .error e => do
    -- the exception, with its MRO, for `_buffered_check_blocking_error`
    mod fun s => { s with rawExc := some (e, s.raw.excMro) }
    thr e
  | .ok v => checkPos v

/-- `_buffered_raw_seek`, bufferedio.c:804-835. -/
def rawSeek (t w : Int) : BM Int := do
  let r ← onRawObjArgs (.seek t w) (fun r => r.seek t w)
  match r with
  | .error e => do
    mod fun s => { s with rawExc := some (e, s.raw.excMro) }
    thr e
  | .ok v => checkPos v

/-- `_PyIO_trap_eintr`, bufferedio.c:878-901: the exception is an instance of
`OSError` (`PyErr_ExceptionMatches`, :881, which follows its class's MRO) whose `errno`
is `EINTR` (4 on Linux, :887-895). The class name plays no part:
`InterruptedError('x')` has no `errno`, and `FileExistsError(EINTR, 'x')` or a user
subclass of `OSError` with that `errno` is retried. -/
def trapEintr (eno : Option Nat) (mro : List String) : Bool := mro.contains "OSError" && eno == some 4

/-- Where a raw callback reads or writes: `self->buffer + off`, which is `NULL + off`
(`some off`) when a re-entered `__init__` freed the buffer (:846-847) and failed to
allocate one (:848-851), or a valid pointer (`none`). -/
def bufPtr (s : BufS) (off : Int) : Option Int :=
  if s.hasBuf then none else some off

/-- An assumption about the platform, not a fact about CPython: addresses below this
are never mapped, so an access there faults (SIGSEGV) for certain. It holds when
`vm.mmap_min_addr` is at least 4096, the Linux kernel's default (distributions raise it:
65536 on Debian and Ubuntu x86-64, 32768 on some ARM ones), for an unprivileged process
with nothing mapped there. An access at or above it, through `NULL + off`, is undefined
behaviour: it may land in a mapping and read or corrupt it. -/
def unmappedBelow : Int := 4096

/-- An access of `n` bytes at `NULL + off` (`ptr = some off`): a fault below
`unmappedBelow`, undefined behaviour above it. `bufCopy` and the raw callbacks' stores
and reads through a view all go through this split. -/
def nullAccess (ptr : Option Int) (n : Int) : BM Unit :=
  match ptr with
  | some off => if n > 0 then (if off < unmappedBelow then crash else corruptC) else pure ()
  | none => pure ()

/-- The raw stream stored bytes through a view of `self->buffer` made when the buffer
was allocation `gen`, which a re-entered `__init__` has freed since: a write into freed
memory, undefined behaviour. -/
def staleStore (gen : Option Nat) (d : List Nat) : BM Unit := fun _ s =>
  if (gen.any (· != s.bufGen)) && !d.isEmpty then ({ s with crashed := true, corrupt := true }, .error crashErr)
  else (s, .ok ())

/-- The raw stream is about to read (the harness copies the view first) a view of an
allocation that has been freed since: what it reads cannot be predicted. -/
def staleRead (gen : Option Nat) : BM Unit := fun _ s =>
  if gen.any (· != s.bufGen) then ({ s with crashed := true, corrupt := true }, .error crashErr)
  else (s, .ok ())

/-- `PyMemoryView_FromBuffer` on a `NULL` start, Objects/memoryobject.c. -/
def nullView : PyExc := .valueError "PyMemoryView_FromBuffer(): info->buf must not be NULL"

/-- `_bufferedreader_raw_read`, bufferedio.c:1622-1670: the count (`-2` for `None`)
and the bytes `readinto` stored (fewer than the count when it lied). -/
def rawRead (ptr : Option Int) (gen : Option Nat) (len : Int) : Nat → BM (Int × List Nat)
  | 0 => thr .modelFuel
  | fuel + 1 => do
    if ptr = some 0 then thr nullView
    -- a view of negative length (`buffer_size - start < 0` after a refused
    -- `__init__`): `len(b)` in the raw's `readinto` gets a negative `mp_length` with
    -- no exception set, a `SystemError` (whose text depends on the call site), before
    -- the harness raw logs the call; but the call itself (:1640) first reads
    -- `Py_TYPE(self->raw)`, which dies when a re-entrant `detach` left it `NULL`
    if len < 0 then do
      let s ← get
      if s.rawNull then crash
      thr (.named "SystemError" "~NULL without an exception")
    let res ← onRaw (.readinto len) (fun r => r.readinto len.toNat)
    match res with
    | .exc e eno mro => if trapEintr eno mro then rawRead ptr gen len fuel else thr e
    | .none => pure ((-2 : Int), ([] : List Nat))
    | .data d =>
      -- storing through `NULL + off`, or through a view of freed memory
      nullAccess ptr d.length
      staleStore gen d
      if d.length > 0 then mod fun s => if s.absPos ≠ -1 then { s with absPos := s.absPos + d.length } else s
      pure ((d.length : Int), d)
    | .count n => pure ((n : Int), ([] : List Nat))
    | .wrong => thr (osError "raw readinto() failed")
    | .bad v =>
      if !InSsize v then thr (osError "raw readinto() failed")
      else if v < 0 ∨ v > len then
        thr (osError s!"raw readinto() returned invalid length {v} (should have been between 0 and {len})")
      else
        if v > 0 then mod fun s => if s.absPos ≠ -1 then { s with absPos := s.absPos + v } else s
        pure (v, [])

/-- The first `n` bytes of a region that `readinto` stored `d` into, `fill`
standing for the bytes it left alone. -/
def pad (n : Int) (d : List Nat) (fill : Nat) : List Nat := d ++ List.replicate (n.toNat - d.length) fill

def fuelOf (s : BufS) : Nat :=
  s.raw.rs.length + s.raw.ws.length + s.raw.hooks.length + s.raw.data.length + s.raw.growth + 4

/-- `_bufferedreader_fill_buffer`, bufferedio.c:1672-1687. -/
def fillBuffer : BM Int := do
  let s ← get
  let start : Int := if validRead s then s.readEnd else 0
  let (n, d) ← rawRead (bufPtr s start) (some s.bufGen) (s.size - start) (fuelOf s)
  if n ≤ 0 then pure n else
  mod fun s => { s with buffer := writeAt s.buffer start.toNat d, readEnd := start + n, rawPos := start + n }
  pure n

/-- `_bufferedwriter_raw_write`, bufferedio.c:1976-2021. -/
def rawWrite (ptr : Option Int) (gen : Option Nat) (b : List Nat) : Nat → BM Int
  | 0 => thr .modelFuel
  | fuel + 1 => do
    if ptr = some 0 then thr nullView
    staleRead gen
    let res ← onRaw (.write b) (fun r => r.write b)
    -- `raw.write` reads the view first (the harness copies it), at `NULL + off`
    nullAccess ptr b.length
    match res with
    | .exc e eno mro =>
      if trapEintr eno mro then rawWrite ptr gen b fuel else do
        mod fun s => { s with rawExc := some (e, mro) }
        thr e
    | .none => pure (-2)
    | .count n =>
      if n > 0 then mod fun s => if s.absPos ≠ -1 then { s with absPos := s.absPos + n } else s
      pure n
    | .data _ => pure 0
    | .wrong =>
      -- :2010-2017: a failed conversion leaves `n == -1`, and `n < 0` replaces its error
      thr (osError s!"raw write() returned invalid length -1 (should have been between 0 and {b.length})")
    | .bad v =>
      let n : Int := if InSsize v then v else -1
      if n < 0 ∨ n > b.length then
        thr (osError s!"raw write() returned invalid length {n} (should have been between 0 and {b.length})")
      else
        if n > 0 then mod fun s => if s.absPos ≠ -1 then { s with absPos := s.absPos + n } else s
        pure n

/-- An argument object of an `OSError` constructor call: what the `"isn"` format of
`PyObject_CallFunction` builds (`i`: a C `int` as `int`, `s`: a C string decoded as `str`,
`n`: a `Py_ssize_t` as `int`), plus `bool` and `None`. -/
inductive OArg where
  | int (i : Int)
  | bool (b : Bool)
  | str (s : String)
  | none
  deriving Repr, DecidableEq, Inhabited

/-- `PyNumber_Check(o)`, Objects/abstract.c:913-919: `int` and `bool` have `nb_index`; `str`
and `None` have no number slots. -/
def OArg.isNumber : OArg → Bool
  | .int _ | .bool _ => true
  | _ => false

/-- The Python-visible fields of a `PyOSErrorObject` (Include/cpython/pyerrors.h:59-69):
the type, `args`, `errno` (`myerrno`), `strerror`, `filename`, `filename2`, and `written`
(`characters_written`, -1 when unset). A `NULL` member reads as `None`. -/
structure OSErrObj where
  tp : String
  args : List OArg
  myerrno : OArg
  strerror : OArg
  filename : OArg
  filename2 : OArg
  written : Int
  deriving Repr, DecidableEq, Inhabited

/-- `PyNumber_AsSsize_t(o, PyExc_ValueError)` of a number argument. -/
def oargAsSsize : OArg → Py Int
  | .int v => if InSsize v then .ok v else .error (.valueError "cannot fit 'int' into an index-sized integer")
  | .bool b => .ok (if b then 1 else 0)
  | _ => .error (.typeError "an integer is required")

/-- `OSError_new(type, args, NULL)` (Objects/exceptions.c:2204-2269) for a `type` whose
`tp_init` is `OSError_init` and whose `tp_new` is `OSError_new` (`oserror_use_init` false,
:2183-2201), which is `BlockingIOError` (`MiddlingExtendsException`, :2502-2503), followed by
`OSError_init`, which then does nothing (:2281-2283):

* `oserror_parse_args` (:2067-2121): with 2 to 5 arguments, `errno`, `strerror`, `filename`,
  `winerror`, `filename2` are unpacked (:2088-2092); otherwise none is;
* the `errnomap` lookup (:2228-2237) runs only for `type == PyExc_OSError` itself (`tp =
  "OSError"`), mapping an int `errno` to its subclass (`errnomap`);
* `tp_alloc` (:2240-2242: its `MemoryError` is not modelled, there is no object allocator);
  `written = -1` (:2246);
* `oserror_init` (:2124-2176): a `filename` that is not `None` is, for an object of exactly
  `BlockingIOError` with a number there, converted by `PyNumber_AsSsize_t(filename,
  PyExc_ValueError)` into `written` (:2137-2144), whose failure is the constructor's;
  otherwise it is stored as `filename` (with `filename2` when given and not `None`) and
  `args` is cut to its first two items (:2146-2162); `errno`, `strerror` and `args` are
  stored (:2165-2172). -/
def oserrorNew (errnomap : Int → Option String) (tp : String) (args : List OArg) : Py OSErrObj :=
  -- :2088-2092
  let (eno, se, fn, fn2) : OArg × OArg × OArg × OArg :=
    if 2 ≤ args.length ∧ args.length ≤ 5 then
      (args.getD 0 .none, args.getD 1 .none, args.getD 2 .none, args.getD 4 .none)
    else (.none, .none, .none, .none)
  -- :2228-2237
  let tp := match tp, eno with
    | "OSError", .int e => (errnomap e).getD tp
    | _, _ => tp
  -- :2240-2246
  let o : OSErrObj := { tp, args, myerrno := .none, strerror := .none, filename := .none,
                        filename2 := .none, written := -1 }
  -- `oserror_init`, :2136-2164
  let r : Py OSErrObj :=
    if fn ≠ .none then
      if tp = "BlockingIOError" ∧ fn.isNumber then
        match oargAsSsize fn with
        | .error e => .error e
        | .ok w => .ok { o with written := w }
      else
        let o := { o with filename := fn }
        let o := if fn2 ≠ .none then { o with filename2 := fn2 } else o
        .ok (if 2 ≤ args.length ∧ args.length ≤ 5 then { o with args := args.take 2 } else o)
    else .ok o
  -- :2165-2172
  match r with
  | .error e => .error e
  | .ok o => .ok { o with myerrno := eno, strerror := se }

/-- The `errnomap` of Linux x86-64 (Objects/exceptions.c:4554-4579, `ADD_ERRNO`): only the
`OSError(errno, ...)` constructor consults it (:2228-2237). -/
def linuxErrnomap (e : Int) : Option String :=
  if e = 11 ∨ e = 114 ∨ e = 115 then some "BlockingIOError"
  else if e = 32 ∨ e = 108 then some "BrokenPipeError"
  else if e = 10 then some "ChildProcessError"
  else if e = 103 then some "ConnectionAbortedError"
  else if e = 111 then some "ConnectionRefusedError"
  else if e = 104 then some "ConnectionResetError"
  else if e = 17 then some "FileExistsError"
  else if e = 2 then some "FileNotFoundError"
  else if e = 21 then some "IsADirectoryError"
  else if e = 20 then some "NotADirectoryError"
  else if e = 4 then some "InterruptedError"
  else if e = 13 ∨ e = 1 then some "PermissionError"
  else if e = 3 then some "ProcessLookupError"
  else if e = 110 then some "TimeoutError"
  else none

/-- `_set_BlockingIOError(msg, written)`, bufferedio.c:755-765: `PyErr_Clear()` (:759; the
exception it clears was being raised, not handled, so it is no `__context__` of the new one),
then `PyObject_CallFunction(PyExc_BlockingIOError, "isn", errno, msg, written)` (:760-761),
whose result, when it is not `NULL`, is raised with `PyErr_SetObject(PyExc_BlockingIOError,
err)` (:762-763) as it is (an instance of that class); when it is `NULL` the constructor's own
exception stays raised. `eno` is the C thread's `errno` at that moment (any C `int`). -/
def setBlockingIOError (eno : Int) (msg : String) (written : Int) : Py OSErrObj :=
  oserrorNew linuxErrnomap "BlockingIOError" [.int eno, .str msg, .int written]

/-- `OSError.characters_written`, `OSError_written_get` (Objects/exceptions.c:2433-2442):
`AttributeError('characters_written')` while `written == -1`. -/
def OSErrObj.charactersWritten (o : OSErrObj) : Py Int :=
  if o.written = -1 then .error (.named "AttributeError" "characters_written") else .ok o.written

/-- How the difftest's `norm` prints a C `BlockingIOError`: the token `errno` (the model
does not track the thread's `errno`), `strerror`, `characters_written` (or `unset`). -/
def OSErrObj.render (o : OSErrObj) : PyExc :=
  let se := match o.strerror with | .str t => t | _ => "None"
  let cw := match o.charactersWritten with | .ok w => toString w | .error _ => "unset"
  .named o.tp s!"errno|{se}|{cw}"

/-- The message every caller of `_set_BlockingIOError` passes (bufferedio.c:2048-2049,
:2164-2165, :2201-2202). -/
def blockingMsg : String := "write could not complete without blocking"

/-- The exception `_set_BlockingIOError(blockingMsg, written)` leaves raised, as the difftest
prints it: the rendering does not depend on `errno` (`setBlockingCSpec` proves it for every
`errno`), so the model builds it with `errno` 0. -/
def blocking (written : Int) : PyExc :=
  match setBlockingIOError 0 blockingMsg written with
  | .ok o => o.render
  | .error e => e

/-- The end of a signal handler `h` (`SigH.exc`): it raises its exception, whose MRO the C
code's `PyErr_GivenExceptionMatches` then sees, or returns. -/
def sigEnd (h : SigH) (s : BufS) : BufS × Py Unit :=
  match h.exc with
  | some (e, mro) => ({ s with rawExc := some (e, mro) }, .error e)
  | none => (s, .ok ())

/-- `PyErr_CheckSignals()` (Modules/signalmodule.c): the pending signal's handler (the oracle
`BufS.signal`, consumed) runs: it may re-enter this object with `op` through the handler of
re-entered operations, the lock still held by the caller (a locking method is refused by
`_enter_buffered_busy`); that operation's exception propagates out of the handler unless the
handler catches it (the state as the operation left it, its raw exception's MRO included); a
re-entered operation that killed the process ends everything; then the handler raises its own
exception or returns. A handler's exception makes `PyErr_CheckSignals` return -1. -/
def checkSignals : BM Unit := fun R s =>
  match s.signal with
  | none => (s, .ok ())
  | some h =>
    let s := { s with signal := none }
    match h.op with
    | none => sigEnd h s
    | some op =>
      let saved := s.rawExc
      match R op s with
      | (s', .error e) =>
        if s'.crashed then (s', .error crashErr)
        else if h.catches then sigEnd h { s' with rawExc := saved } else (s', .error e)
      | (s', .ok _) =>
        if s'.crashed then (s', .error crashErr) else sigEnd h { s' with rawExc := saved }

/-- The loop of `_bufferedwriter_flush_unlocked`, bufferedio.c:2039-2059. -/
def flushLoop : Nat → BM Unit
  | 0 => thr .modelFuel
  | fuel + 1 => do
    let s ← get
    if s.writePos < s.writeEnd then
      let n ← rawWrite (bufPtr s s.writePos) (some s.bufGen)
        (slice s.buffer s.writePos.toNat (s.writeEnd - s.writePos).toNat) (fuelOf s)
      if n = -2 then thr (blocking 0)
      mod fun s => { s with writePos := s.writePos + n, rawPos := s.writePos + n }
      -- `PyErr_CheckSignals()` (:2057-2058): a pending signal's handler may raise
      checkSignals
      flushLoop fuel

/-- `_bufferedwriter_flush_unlocked`, bufferedio.c:2023-2077. -/
def flushUnlocked : BM Unit := do
  let s ← get
  if !validWrite s || s.writePos == s.writeEnd then
    resetWrite
  else
    let rewind := rawOffset s + (s.pos - s.writePos)
    if rewind ≠ 0 then
      let _ ← rawSeek (-rewind) 1
      mod fun s => { s with rawPos := s.rawPos - rewind }
    -- a zero-length write repeats until the script runs out: the raw is called again
    let s ← get
    flushLoop (fuelOf s + (s.writeEnd - s.writePos).toNat)
    resetWrite

/-- `buffered_flush_and_rewind_unlocked`, bufferedio.c:907-927. -/
def flushRewind : BM Unit := do
  flushUnlocked
  let s ← get
  if s.readable then
    let r ← attempt (rawSeek (-rawOffset s) 1)
    resetRead
    match r with
    | .error e => thr e
    | .ok _ => pure ()

/-- `isinstance(e, cls)` for an exception `e` that was just raised: its own class is `cls`, or
it is of the class whose MRO the raw recorded with its last raise (`Raw.excMro`) and that
MRO holds `cls` (`PyErr_ExceptionMatches`, which follows the MRO). -/
def excIs (s : BufS) (e : PyExc) (cls : String) : Bool :=
  e.className == cls || (s.raw.excMro.head? == some e.className && s.raw.excMro.contains cls)

/-- `'Raw' object has no attribute 'a'`, the lookup failure of an attribute the harness raw
does not have. -/
def rawNoAttr (a : String) : PyExc := .named "AttributeError" s!"'Raw' object has no attribute '{a}'"

/-- `PyObject_GetAttr(self->raw, a)` (or the method lookup of `PyObject_CallMethodNoArgs`) of a
scripted attribute of the raw (`k`: 0 `name`, 1 `mode`, 2 `fileno`): `self->raw == NULL` dies;
while the script lasts the read is a logged callback (which may re-enter the buffered object)
answering the script's next step, re-read after the callback; a spent script is `dflt`
(`AttributeError` for `name`/`mode`, `RawIOBase.fileno`'s `UnsupportedOperation` for
`fileno`), with no callback. -/
def rawAttr (k : Nat) (dflt : PyExc) : BM AStep := do
  let s ← get
  if s.rawNull then crash
  if (s.raw.attrS k).isEmpty then thr dflt
  callback (if k = 0 then .name else if k = 1 then .mode else .fileno)
  let s ← get
  match s.raw.attrS k with
  | [] => thr dflt
  | a :: t =>
    let r := (s.raw.setAttrS k t).astep a
    mod fun s => { s with raw := r.1 }
    ofPy r.2

/-- An attribute's answer as the difftest renders a returned value: the object itself, and an
object whose `__repr__` re-enters `repr(buffered)` as the str `'<SelfRepr>'`. -/
def astepVal : AStep → Val
  | .obj a => .atom a
  | .reprSelf => .str ("<SelfRepr>".toList.map Char.toNat)
  | .raise _ _ _ => .none

/-- `_io__Buffered_name_get_impl`, bufferedio.c:681-686: `CHECK_INITIALIZED` (:684), then
`PyObject_GetAttr(self->raw, "name")` returned as it is (:685). -/
def nameGet : BM AStep := do
  checkInit
  rawAttr 0 (rawNoAttr "name")

/-- `PyBytes_Repr(b, 1)`, Objects/bytesobject.c (3.15.2): single quotes unless the bytes hold
`'` and no `"`; `\\`, the quote, `\t`, `\n`, `\r` escaped, other bytes below 32 or from 127 as
`\xhh`. -/
def bytesReprPy (b : List Nat) : List Nat :=
  let q : Nat := if b.contains 39 && !b.contains 34 then 34 else 39
  let hex (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n
  let one (c : Nat) : List Nat :=
    if c == q || c == 92 then [92, c]
    else if c == 9 then [92, 116]
    else if c == 10 then [92, 110]
    else if c == 13 then [92, 114]
    else if c < 32 || c ≥ 127 then [92, 120, hex (c / 16), hex (c % 16)]
    else [c]
  98 :: q :: b.flatMap one ++ [q]

def nats (t : String) : List Nat := t.toList.map Char.toNat

/-- `repr(a)` of a harness object (`%R`): `None`, `True`/`False`, an int in decimal, a str by
`unicode_repr`, bytes by `PyBytes_Repr`. -/
def reprAtom : Atom → List Nat
  | .none => nats "None"
  | .bool b => nats (if b then "True" else "False")
  | .int i => nats (toString i)
  | .str t => UnicodeObj.unicodeRepr t
  | .bytes b => bytesReprPy b

/-- `buffered_repr`, bufferedio.c:1541-1572, with `fmt` the `%R` of the name object
(:1560-1561):

* `PyObject_GetOptionalAttr(self, "name")` (:1546) runs the `name` getter (`nameGet`): an
  `AttributeError` (any subclass) means no name; otherwise a failure that is an instance of
  `ValueError` is cleared (:1547-1551: the detached or uninitialized object), any other
  propagates;
* no name: `<{tp_name}>` (:1553-1554);
* a name: `Py_ReprEnter(self)` (:1557) finds `self` being repr'd already on this thread
  (`BufS.inRepr`, set by an enclosing `buffered_repr` of this object, also one reached through
  a re-entered method's `%R`) and raises `RuntimeError('reentrant call inside
  {tp_name}.__repr__')` (:1564-1567); otherwise it marks `self`, formats
  `<{tp_name} name={repr(name)}>`, whose `repr` may fail, and `Py_ReprLeave` (:1562) unmarks it
  either way. -/
def reprBody (fmt : AStep → BM (List Nat)) : BM (List Nat) := do
  let r ← attempt nameGet
  let s ← get
  let tp := nats s!"_io.{className s}"
  let name : Option AStep ← match r with
    | .ok a => pure (some a)
    | .error e =>
      if excIs s e "AttributeError" then pure none
      else if excIs s e "ValueError" then pure none
      else thr e
  match name with
  | none => pure (nats "<" ++ tp ++ nats ">")
  | some a =>
    -- `Py_ReprEnter` (:1557): this object's repr is already formatting on this thread
    if s.inRepr then thr (.named "RuntimeError" s!"reentrant call inside _io.{className s}.__repr__")
    else do
      mod fun s => { s with inRepr := true }
      let t ← attempt (fmt a)
      -- `Py_ReprLeave` (:1562), whether the format succeeded or not
      mod fun s => { s with inRepr := false }
      let t ← ofPy t
      pure (nats "<" ++ tp ++ nats " name=" ++ t ++ nats ">")

/-- `repr(self)` (`buffered_repr`, :1541-1572): the name object's `%R` is its `repr`; one whose
`__repr__` returns `repr(self)` runs `buffered_repr` again inside the first, which reads `name`
again and meets `Py_ReprEnter`. -/
def reprM : BM (List Nat) := reprBody (fun a => match a with
  | .obj x => pure (reprAtom x)
  | .reprSelf => reprBody (fun _ => pure [])
  | .raise _ _ _ => pure [])

/-- `ENTER_BUFFERED`, bufferedio.c:329-332, with `_enter_buffered_busy` (:294-327): the lock
held by this thread is a re-entrant call, refused with `PyErr_Format(PyExc_RuntimeError,
"reentrant call inside %R", self)` (:299-303), whose `%R` is `repr(self)` (`reprM`: it reads
`self.name`, a callback when the raw has a scripted `name`); a failing `repr` propagates
instead (the format fails). -/
def enter : BM Unit := do
  let s ← get
  if s.locked then
    let r ← reprM
    thr (.named "RuntimeError" ("reentrant call inside " ++ String.ofList (r.map Char.ofNat)))
  put { s with locked := true }

/-- Run `m` with the lock held: `ENTER_BUFFERED` ... `LEAVE_BUFFERED` on every path. -/
def locked {α : Type} (m : BM α) : BM α := do
  enter
  let s ← get
  let g := s.lockGen
  let r ← attempt m
  -- `LEAVE_BUFFERED` releases `self->lock`; if `__init__` replaced it meanwhile
  -- (:853-860), nobody holds the new one: `PyMutex_Unlock` aborts the process
  let s ← get
  if s.lockGen ≠ g then crash
  leave
  ofPy r

/-- `_io__Buffered_flush_impl`, bufferedio.c:934-949. -/
def flush : BM Val := do
  checkInit
  checkClosed "flush of closed file"
  locked flushRewind
  pure .none

/-- `_io__Buffered_simple_flush_impl`, bufferedio.c:512-518: `BufferedReader.flush`
forwards to the raw stream, with no closed check of its own and no rewind, and
returns whatever `raw.flush()` returns. -/
def simpleFlush : BM Val := do
  checkInit
  let r ← onRaw .flush Raw.flush
  ofPy r

/-- `_PyFile_Flush(self)`, Objects/fileobject.c:539-548: the `flush` of the type
(bufferedio.c:2553 for a reader, :2626 and :2734 for the others). -/
def flushMethod : BM Val := do
  let s ← get
  if s.writable then flush else simpleFlush

/-- A `memcpy`/`memmove`/`memchr` or scan of `n` bytes at `self->buffer + off`, when the
buffer is `NULL` (a re-entered `__init__` freed it, :846-847, then failed at :848-851):
an access below `unmappedBelow` faults; one above it is undefined behaviour. -/
def bufCopy (off n : Int) : BM Unit := do
  let s ← get
  nullAccess (bufPtr s off) n

/-- `PyBytes_FromStringAndSize(self->buffer + off, n)`. With the buffer `NULL` and `off = 0`
the pointer is `NULL`, which asks for a new `bytes` of `n` uninitialized bytes
(Objects/bytesobject.c:132-145; the one-byte cache is skipped for `NULL`): nothing is read. Any other pointer into the freed buffer is
read as `bufCopy` says. -/
def bufBytes (off n : Int) : BM (List Nat) := do
  let s ← get
  if n > 0 ∧ !s.hasBuf then
    if off = 0 then pure (List.replicate n.toNat uninit)
    else if off < unmappedBelow then crash else corruptC
  else pure (slice s.buffer off.toNat n.toNat)

/-- `_bufferedreader_read_fast`, bufferedio.c:1779-1795. -/
def readFast (n : Int) : BM (Option (List Nat)) := do
  let s ← get
  if n ≤ readahead s then
    let d ← bufBytes s.pos n
    mod fun s => { s with pos := s.pos + n }
    pure (some d)
  else pure none

/-- `MINUS_LAST_BLOCK`, bufferedio.c:408-411: `size & ~buffer_mask` (for `size >= 0`,
`size - size % (buffer_mask + 1)`), or `buffer_size * (size / buffer_size)`. -/
def minusLastBlock (s : BufS) (n : Int) : BM Int :=
  if s.mask ≠ 0 then pure (n - n % (s.mask + 1))
  -- `buffer_size` is 0 after a re-entered `__init__(raw, 0)` (:1605 stores it before
  -- `_buffered_init` refuses it, :841). Division by zero is undefined behaviour in C;
  -- `crash` is what x86-64 does (`idiv` traps: SIGFPE, measured on the pod), an
  -- assumption about the platform: AArch64's `sdiv` gives 0 and does not trap
  else if s.size = 0 then crash
  -- C division truncates; `buffer_size` may be negative after a refused `__init__`
  else pure (s.size * Int.tdiv n s.size)

/-- The first loop of `_bufferedreader_read_generic`, bufferedio.c:1831-1850:
`some out` is an early return. -/
def genericBlocks : Nat → Int → List Nat → BM (Int × List Nat × Option Val)
  | 0, _, _ => thr .modelFuel
  | fuel + 1, remaining, out => do
    if remaining > 0 then
      let s ← get
      let r ← minusLastBlock s remaining
      if r = 0 then pure (remaining, out, (none : Option Val)) else
      let (n, d) ← rawRead none none r (fuelOf s)
      if n = 0 ∨ n = -2 then
        if n = 0 ∨ out.length > 0 then pure (remaining, out, some (Val.bytes out))
        else pure (remaining, out, some Val.none)
      else genericBlocks fuel (remaining - n) (out ++ pad n d uninit)
    else pure (remaining, out, (none : Option Val))

/-- The second loop of `_bufferedreader_read_generic`, bufferedio.c:1858-1884. -/
def genericFill : Nat → Int → List Nat → BM Val
  | 0, _, _ => thr .modelFuel
  | fuel + 1, remaining, out => do
    let s ← get
    if remaining > 0 ∧ s.readEnd < s.size then
      let r ← fillBuffer
      if r = 0 ∨ r = -2 then
        if r = 0 ∨ out.length > 0 then pure (.bytes out) else pure .none
      else
        let s ← get
        let k := min r remaining
        bufCopy s.pos k
        mod fun s => { s with pos := s.pos + k }
        let out := out ++ slice s.buffer s.pos.toNat k.toNat
        let remaining := remaining - k
        if remaining = 0 then pure (.bytes out) else genericFill fuel remaining out
    else
      -- `PyBytesWriter_Finish(writer)` (:1886): all `n` bytes, the unfilled ones
      -- included (only after a re-entered `__init__` shrank `buffer_size`)
      pure (.bytes (out ++ List.replicate remaining.toNat uninit))

/-- `PyBytesWriter_Create(n)`, Objects/bytesobject.c:3802-3842: a negative size is
refused (:3804-3807; `read1(-1)` passes `buffer_size`, negative after a refused
re-entered `__init__`), then a `bytes` of `n` bytes, or the exception of `allocBytes`. -/
def newWriter (n : Int) : BM Unit :=
  if n < 0 then thr (.valueError "size must be >= 0") else ofPy (allocBytes n)

/-- `_bufferedreader_read_generic`, bufferedio.c:1800-1891. -/
def readGeneric (n : Int) : BM Val := do
  let s ← get
  let cur := readahead s
  if n ≤ cur then
    let r ← readFast n
    pure (.bytes (r.getD []))
  else
    newWriter n
    bufCopy s.pos cur
    let out0 : List Nat := if cur > 0 then slice s.buffer s.pos.toNat cur.toNat else []
    let rem0 : Int := if cur > 0 then n - cur else n
    if cur > 0 then mod fun s => { s with pos := s.pos + cur }
    let s ← get
    if s.writable then flushRewind
    resetRead
    let s ← get
    let (remaining, out, early) ← genericBlocks (fuelOf s + rem0.toNat) rem0 out0
    match early with
    | some v => pure v
    | none =>
      mod fun s => { s with pos := 0, rawPos := 0, readEnd := 0 }
      let s ← get
      genericFill (fuelOf s + remaining.toNat) remaining out

/-- `_io__RawIOBase_read_impl`, Modules/_io/iobase.c:922-961, on the raw (`n >= 0`):
the bytearray it reads into starts uninitialized. A failure comes back as a value with
the `errno` of the exception (`none` for the `ValueError`/`TypeError` it raises itself). -/
def rawBaseRead (n : Nat) : BM (Except (PyExc × Option Nat × List String) (Option (List Nat))) := do
  let res ← onRawObj (.readinto n) (fun r => r.readinto n)
  match res with
  | .exc e eno mro => pure (.error (e, eno, mro))
  | .none => pure (.ok none)
  | .data d => pure (.ok (some d))
  | .count _ => pure (.ok (some []))
  | .wrong => pure (.error (strIndexErr, none, []))
  | .bad v =>
    if !InSsize v then pure (.error (.valueError "cannot fit 'int' into an index-sized integer", none, []))
    else if v < 0 ∨ v > n then pure (.error (.valueError s!"readinto returned {v} outside buffer size {n}", none, []))
    else pure (.ok (some (List.replicate v.toNat uninit)))

/-- `_io__RawIOBase_readall_impl`, Modules/_io/iobase.c:970-1020, on the raw. -/
def rawReadall : Nat → List Nat → Bool → BM Val
  | 0, _, _ => thr .modelFuel
  | fuel + 1, acc, any => do
    let r ← rawBaseRead 131072
    match r with
    | .error (e, eno, mro) => if trapEintr eno mro then rawReadall fuel acc any else thr e
    | .ok none => if !any then pure .none else pure (.bytes acc)
    | .ok (some d) => if d = [] then pure (.bytes acc) else rawReadall fuel (acc ++ d) true

/-- The loop of `_bufferedreader_read_all` for a raw stream with no `readall`
(bufferedio.c:1740-1769): `PyObject_CallMethodNoArgs(self->raw, "read")` (:1748, which reads
`self->raw` again each time), whose failure propagates (:1749-1750); an answer that is neither
`None` nor `bytes` raises `TypeError('read() should return bytes')` (:1751-1754); `None` or
`b''` ends the loop (:1755-1765): with `current_size` still 0 that object itself is the result,
otherwise the chunks joined; other bytes are appended (:1741-1745), counted in `current_size`
(:1766) and added to `abs_pos` when it is set (:1767-1768). `cur` is `current_size` and `acc`
the chunks joined so far (the buffered prefix first). -/
def readAllLoop : Nat → Int → List Nat → BM Val
  | 0, _, _ => thr .modelFuel
  | fuel + 1, cur, acc => do
    let r ← onRaw .read Raw.raStep
    let a ← ofPy r
    match a with
    | .obj .none => if cur = 0 then pure .none else pure (.bytes acc)
    | .obj (.bytes []) => if cur = 0 then pure (.bytes []) else pure (.bytes acc)
    | .obj (.bytes b) => do
      mod fun s => if s.absPos ≠ -1 then { s with absPos := s.absPos + b.length } else s
      readAllLoop fuel (cur + b.length) (acc ++ b)
    | _ => thr (.typeError "read() should return bytes")

/-- `if (current_size) data = PyBytes_FromStringAndSize(self->buffer + self->pos,
current_size)` (bufferedio.c:1697-1701). -/
def prefixBytes (pos cur : Int) : BM (List Nat) := if cur ≠ 0 then bufBytes pos cur else pure []

/-- `_bufferedreader_read_all`, bufferedio.c:1689-1777:

* `current_size = READAHEAD` (:1696); when it is not 0 the buffered bytes are copied out and
  `pos` advances past them (:1697-1703);
* a writable object's `buffered_flush_and_rewind_unlocked` (:1705-1710), whose failure
  propagates; the read buffer is dropped (:1711);
* `PyObject_GetOptionalAttr(self->raw, "readall")` (:1713-1715, `Py_TYPE(NULL)` when a
  re-entrant `detach` left `self->raw` `NULL`): when the raw has `readall` it is called once
  (:1716-1720): its failure propagates; an answer that is neither `None` nor `bytes` raises
  `TypeError('readall() should return bytes')` (:1721-1724); with nothing buffered the answer
  itself is the result (`None` or bytes, :1725-1726), otherwise the buffered bytes followed by
  the answer's bytes (`None` adds nothing, :1727-1732). `abs_pos` is not touched on this path.
  The raw's inherited `readall` is `RawIOBase.readall` (`rawReadall`), a custom one answers
  its script (`Raw.raStep`);
* a lookup that fails (`PyObject_GetOptionalAttr` returning -1, :1713-1715: a `readall` getter
  raising anything but `AttributeError`) propagates its exception before any call; a getter
  raising `AttributeError` counts as no `readall`;
* with no `readall`, the `raw.read()` loop `readAllLoop` (:1736-1769). -/
def readAll : BM Val := do
  let s ← get
  let cur := readahead s
  let data ← prefixBytes s.pos cur
  mod fun s => { s with pos := s.pos + cur }
  if s.writable then flushRewind
  resetRead
  -- `PyObject_GetOptionalAttr(self->raw, &_Py_ID(readall), ...)`
  let s ← get
  if s.rawNull then crash
  match s.raw.ra with
  | .inherit =>
    let tmp ← rawReadall (fuelOf s) [] false
    if cur = 0 then pure tmp
    else pure (.bytes (data ++ tmp.bytesOf))
  | .custom _ =>
    -- `_PyObject_CallNoArgs(readall)` on the bound method looked up above
    let r ← onRawObj .readall Raw.raStep
    let a ← ofPy r
    let tmp : Val ← match a with
      | .obj .none => pure .none
      | .obj (.bytes b) => pure (.bytes b)
      | _ => thr (.typeError "readall() should return bytes")
    if cur = 0 then pure tmp
    else pure (.bytes (data ++ tmp.bytesOf))
  | .absent _ => readAllLoop (fuelOf s + s.raw.ra.len) cur data
  | .raises c m mro =>
    -- the getter of `readall` runs (Python code: a logged callback that may re-enter) and
    -- raises; `PyObject_GetOptionalAttr` clears an `AttributeError` and reports no attribute
    -- (Objects/object.c:1434-1435, :1450-1457: the harness raw defines `__getattr__`), so the `raw.read()` loop runs; any other
    -- exception makes it return -1 and goes to `cleanup` (:1713-1715): it propagates
    let e ← onRawObj .readallGet (fun r => ({ r with excMro := mro }, PyExc.named c m))
    if mro.contains "AttributeError" then readAllLoop (fuelOf s) cur data
    else thr e

/-- `_io__Buffered_read_impl`, bufferedio.c:991-1024. -/
def read (n : Int) : BM Val := do
  checkInit
  if n < -1 then thr (.valueError "read length must be non-negative or -1")
  checkClosed "read of closed file"
  if n = -1 then locked readAll
  else
    let r ← readFast n
    match r with
    | some d => pure (.bytes d)
    | none => locked (readGeneric n)

/-- `_io__Buffered_read1_impl`, bufferedio.c:1033-1092. -/
def read1 (n : Int) : BM Val := do
  checkInit
  let s ← get
  let n : Int := if n < 0 then s.size else n
  checkClosed "read of closed file"
  if n = 0 then pure (.bytes []) else
  let s ← get
  let have' := readahead s
  if have' > 0 then
    let r ← readFast (min have' n)
    pure (.bytes (r.getD []))
  else
    locked do
      let s ← get
      if s.writable then flushRewind
      resetRead
      newWriter n
      let (r, d) ← rawRead none none n (fuelOf s)
      pure (.bytes (if r = -2 then [] else pad r d uninit))

/-- The loop of `_buffered_readinto_generic`, bufferedio.c:1128-1168, from `remaining` and
`written` (the C counters, :1097, :1128-1130) and the bytes of the caller's buffer so far:
`(written, bytes)` at the end, or `none` for the `None` result (:1156-1161). Each pass: with
`remaining > buffer_size` (:1133-1136) `_bufferedreader_raw_read` straight into the caller's
buffer; else, unless `readinto1` already has data (:1140), `_bufferedreader_fill_buffer` and,
when it read `n > 0`, `min(n, remaining)` bytes copied out, `pos` advanced, `continue`, which
runs `written += n, remaining -= n` (:1141-1149, :1130); else `n = 0` (:1151-1152). Then `0`, or
`-2` with data already written, breaks (:1154-1155); `-2` alone is `None` (:1156-1161), and a
failure (`-1`, an exception set) propagates; `readinto1` stops after one raw read (:1164-1167). Bytes of the caller's buffer that
`readinto` left alone stay `0xff` (the harness fills it). -/
def readintoLoop (one : Bool) : Nat → Int → Int → List Nat → BM (Option (Int × List Nat))
  | 0, _, _, _ => thr .modelFuel
  | fuel + 1, remaining, written, out => do
    if remaining > 0 then
      let s ← get
      if remaining > s.size then
        let (n, d) ← rawRead none none remaining (fuelOf s)
        if n = 0 ∨ (n = -2 ∧ written > 0) then pure (some (written, out))
        else if n = -2 then pure none
        else if one then pure (some (written + n, out ++ pad n d 255))
        else readintoLoop one fuel (remaining - n) (written + n) (out ++ pad n d 255)
      else if !(one && decide (written ≠ 0)) then
        let n ← fillBuffer
        if n > 0 then
          let s ← get
          let k := min n remaining
          bufCopy s.pos k
          mod fun s => { s with pos := s.pos + k }
          readintoLoop one fuel (remaining - k) (written + k) (out ++ slice s.buffer s.pos.toNat k.toNat)
        else if n = 0 ∨ (n = -2 ∧ written > 0) then pure (some (written, out))
        else if n = -2 then pure none
        else pure (some (written, out))
      else pure (some (written, out))
    else pure (some (written, out))

/-- The result `[count, buffer]` of a `readinto` of `len` bytes `0xff`. -/
def readintoFin (len : Nat) (out : List Nat) (c : Atom) : Val :=
  .list [c, .bytes (out ++ List.replicate (len - out.length) 255)]

/-- The locked part of `_buffered_readinto_generic` (:1118-1169), after `written = w0` bytes
`out` were copied from the buffer. -/
def readintoLocked (len : Nat) (one : Bool) (w0 : Int) (out : List Nat) : BM Val := do
  let s ← get
  if s.writable then flushRewind
  resetRead
  mod fun s => { s with pos := 0 }
  let s ← get
  let r ← readintoLoop one (fuelOf s + len) (len - w0) w0 out
  match r with
  | some (w, o) => pure (readintoFin len o (.int w))
  | none => pure (readintoFin len out .none)

/-- `_buffered_readinto_generic`, bufferedio.c:1094-1174, with a buffer of `len`
bytes `0xff`; the result is `[count, buffer]`. `CHECK_INITIALIZED` (:1100), `CHECK_CLOSED`
(:1101); with `READAHEAD = n > 0` (:1103-1104): `n >= len` copies `len` bytes and returns `len`
with no lock and no call (:1105-1108), else the `n` bytes are copied and counted as written
(:1110-1112), all before the lock is taken (:1115-1116); then a writable object's
`buffered_flush_and_rewind_unlocked` (:1118-1123), the read buffer dropped and `pos = 0`
(:1125-1126), the loop `readintoLoop`, and `PyLong_FromSsize_t(written)` or `None`
(:1158, :1169); the lock is released on every path (:1171-1173). -/
def readinto (len : Nat) (one : Bool) : BM Val := do
  checkInit
  checkClosed "readinto of closed file"
  let s ← get
  let n := readahead s
  if n > 0 ∧ n ≥ len then
    bufCopy s.pos len
    mod fun s => { s with pos := s.pos + len }
    pure (readintoFin len (slice s.buffer s.pos.toNat len) (.int len))
  else
    bufCopy s.pos n
    let w0 : Int := if n > 0 then n else 0
    let out := if n > 0 then slice s.buffer s.pos.toNat n.toNat else []
    if n > 0 then mod fun s => { s with pos := s.pos + n }
    locked (readintoLocked len one w0 out)

/-- The type name `_PyArg_BadArgument` prints (Python/getargs.c: `None` for `None`, else
`Py_TYPE(arg)->tp_name`). -/
def badArgName : Atom → String
  | .none => "None"
  | .int _ => "int"
  | .bool _ => "bool"
  | .bytes _ => "bytes"
  | .str _ => "str"

/-- The clinic wrappers of `readinto`/`readinto1` (Modules/_io/clinic/bufferedio.c.h:740-760,
:774-794 for `_io._Buffered`, :25-45, :59-79 for `_io._BufferedIOBase` that the writer
inherits): `PyObject_GetBuffer(arg, &buffer, PyBUF_WRITABLE)` fails for every object here
(`bytes` is read-only, the others export no buffer), and `_PyArg_BadArgument` raises
`TypeError('<name>() argument must be read-write bytes-like object, not <type>')` before the
body runs: no `CHECK_INITIALIZED`, no call, no change. -/
def readintoArgErr (a : Atom) (one : Bool) : BM Val :=
  thr (.typeError s!"{if one then "readinto1" else "readinto"}() argument must be read-write bytes-like object, not {badArgName a}")

/-- The loop of `_buffered_readline`, bufferedio.c:1263-1298: the read buffer dropped (:1264),
`_bufferedreader_fill_buffer` (:1265; `-1` is a failure, which propagates, :1266-1267; `0` or
`-2` ends the loop, :1268-1269, and the chunks so far are joined, :1300-1304), at most `limit`
bytes of what it read (:1270-1271) scanned for a newline: found, the line through it is the last
chunk and `pos` is after it (:1272-1282); else the bytes are a chunk, and `n == limit` ends the
loop with `pos = n` (:1284-1290), else `limit` shrinks by `n` (:1291-1297). -/
def readlineLoop : Nat → Int → List Nat → BM (List Nat)
  | 0, _, _ => thr .modelFuel
  | fuel + 1, limit, acc => do
    resetRead
    let n ← fillBuffer
    if n ≤ 0 then pure acc else
    let n := if limit ≥ 0 ∧ n > limit then limit else n
    bufCopy 0 n
    let s ← get
    let seg := slice s.buffer 0 n.toNat
    match findIdx? seg 10 with
    | some i =>
      mod fun s => { s with pos := i + 1 }
      pure (acc ++ seg.take (i + 1))
    | none =>
      if n = limit then
        mod fun s => { s with pos := n }
        pure (acc ++ seg)
      else
        readlineLoop fuel (if limit ≥ 0 then limit - n else limit) (acc ++ seg)

/-- The locked part of `_buffered_readline` (bufferedio.c:1240-1306), after the unlocked scan
of the `n` buffered bytes `seg` found no newline: the `n > 0` bytes become the first chunk,
`pos` advances and `limit` shrinks by `n` (:1243-1255), a writable object's
`buffered_flush_and_rewind_unlocked` (:1256-1261, failure propagates), then the loop. -/
def readlineLocked (n limit : Int) (seg : List Nat) : BM (List Nat) := do
  let acc := if n > 0 then seg else []
  let limit := if n > 0 ∧ limit ≥ 0 then limit - n else limit
  if n > 0 then mod fun s => { s with pos := s.pos + n }
  let s ← get
  if s.writable then flushRewind
  let s ← get
  readlineLoop (fuelOf s) limit acc

/-- `_buffered_readline`, bufferedio.c:1205-1311: `CHECK_CLOSED` (:1213); the buffered bytes,
at most `limit` of them when `limit >= 0` (:1218-1220), are scanned before the lock is taken:
a newline returns the line through it (:1221-1228), `n == limit` returns the `n` bytes
(:1229-1234), else the locked part (`ENTER_BUFFERED`, :1236-1237; `LEAVE_BUFFERED`, :1307). -/
def readlineRaw (limit : Int) : BM (List Nat) := do
  checkClosed "readline of closed file"
  let s ← get
  let n := readahead s
  let n := if limit ≥ 0 ∧ n > limit then limit else n
  bufCopy s.pos n
  let seg := slice s.buffer s.pos.toNat n.toNat
  match findIdx? seg 10 with
  | some i =>
    mod fun s => { s with pos := s.pos + i + 1 }
    pure (seg.take (i + 1))
  | none =>
    if n = limit then
      mod fun s => { s with pos := s.pos + n }
      pure seg
    else
      locked (readlineLocked n limit seg)

/-- `_bufferedreader_peek_unlocked`, bufferedio.c:1893-1918. -/
def peekUnlocked : BM Val := do
  let s ← get
  let h := readahead s
  if h > 0 then do let d ← bufBytes s.pos h; pure (.bytes d) else
  resetRead
  let r ← fillBuffer
  let r := if r = -2 then 0 else r
  mod fun s => { s with pos := 0 }
  let d ← bufBytes 0 r
  pure (.bytes d)

/-- `_io__Buffered_peek_impl`, bufferedio.c:959-982. -/
def peek : BM Val := do
  checkInit
  checkClosed "peek of closed file"
  locked do
    let s ← get
    if s.writable then flushRewind
    peekUnlocked

/-- `_io__Buffered_tell_impl`, bufferedio.c:1335-1351: no lock; `CHECK_INITIALIZED`
(:1340), `_buffered_raw_tell` (:1341-1343), `pos -= RAW_OFFSET(self)` in `Py_off_t`, which
wraps (`offWrap`, :1344), then the GH-95782 clamp (:1346-1348). -/
def tell : BM Val := do
  checkInit
  let p ← rawTell
  let s ← get
  let p := offWrap (p - rawOffset s)
  pure (.int (if p < 0 then 0 else p))

/-- `_PyIOBase_check_seekable(state, raw, Py_True)`, Modules/_io/iobase.c:413-428. -/
def checkRawSeekable : BM Unit := do
  let a ← inquiry .seekable Raw.canSeek
  checkInq a "File or stream is not seekable."

/-- `type(a).__name__` of a harness object. -/
def atomTypeName : Atom → String
  | .none => "NoneType"
  | .int _ => "int"
  | .bool _ => "bool"
  | .bytes _ => "bytes"
  | .str _ => "str"

/-- `PyNumber_AsOff_t(targetobj, PyExc_ValueError)` (Modules/_io/_iomodule.c:525-563) of any
object: `_PyNumber_Index` (:529) refuses an object with no `__index__` (`None`, `bytes`,
`str`: `TypeError("'<type>' object cannot be interpreted as an integer")`), a `bool` is its
int, and an int outside `Py_off_t` fails `PyLong_AsOff_t` with `OverflowError`, replaced by
`ValueError("cannot fit 'int' into an offset-sized integer")` (:539-557, `asOff`). -/
def asOffObj : Atom → BM Int
  | .int v => asOff v
  | .bool b => pure (if b then 1 else 0)
  | a => thr (.typeError s!"'{atomTypeName a}' object cannot be interpreted as an integer")

/-- The `whence` check of `_io__Buffered_seek_impl` (bufferedio.c:1373-1384), with Linux's
`SEEK_DATA` 3 and `SEEK_HOLE` 4. -/
def whenceBad (whence : Int) : Bool := (whence < 0 || whence > 2) && whence != 4 && whence != 3

/-- The unlocked in-buffer path of `_io__Buffered_seek_impl` (bufferedio.c:1401-1427): for
`whence` 0 or 1 on a readable object, `current = RAW_TELL(self)` (:1409, `abs_pos`, which is
only ever set to a value `>= 0` (:800, :833) and incremented, so the raw is not asked),
`avail = READAHEAD(self)` (:1410); with `avail > 0` the offset into the buffer (:1413-1416) is
computed in `Py_off_t`, which wraps (`offWrap`: CPython builds with `-fno-strict-overflow`);
when `-pos <= offset <= avail` (:1417) `pos += offset` (:1418, in range by that check) and the
new position `current - avail + offset` (in `Py_off_t`) is returned, clamped at 0 (GH-95782,
:1420-1424). `none`: the locked path follows. -/
def seekFast (target whence : Int) : BM (Option Int) := do
  let s ← get
  if (whence = 0 ∨ whence = 1) ∧ s.readable then do
    let current ← if s.absPos ≠ -1 then pure s.absPos else rawTell
    let s ← get
    let avail := readahead s
    if avail > 0 then
      let offset := if whence = 0 then offWrap (target - offWrap (current - rawOffset s)) else target
      if offset ≥ -s.pos ∧ offset ≤ avail then
        mod fun s => { s with pos := s.pos + offset }
        let r := offWrap (offWrap (current - avail) + offset)
        pure (some (if r < 0 then 0 else r))
      else pure none
    else pure none
  else pure none

/-- The locked path of `_io__Buffered_seek_impl` (bufferedio.c:1432-1449): a writer's
`_bufferedwriter_flush_unlocked` (:1433-1438, whose failure propagates), `target -=
RAW_OFFSET(self)` for `whence` 1 in `Py_off_t` (:1441-1442, `offWrap`), `_buffered_raw_seek`
(:1443-1445), `raw_pos = -1` (:1446) and, on a readable object, the read buffer dropped
(:1447-1449). -/
def seekSlow (target whence : Int) : BM Val := do
  let s ← get
  if s.writable then flushUnlocked
  let s ← get
  let target := if whence = 1 then offWrap (target - rawOffset s) else target
  let n ← rawSeek target whence
  mod fun s => { s with rawPos := -1 }
  let s ← get
  if s.readable then resetRead
  pure (.int n)

/-- `_io__Buffered_seek_impl`, bufferedio.c:1361-1454, after the clinic converter of `whence`
(`int`): `CHECK_INITIALIZED` (:1368), the `whence` check (:1373-1384, `whenceBad`),
`CHECK_CLOSED` (:1386), `_PyIOBase_check_seekable(state, self->raw, Py_True)` (:1388-1391),
`PyNumber_AsOff_t(targetobj)` (:1393-1395, `asOffObj`), the unlocked in-buffer path
(`seekFast`), else `ENTER_BUFFERED` (:1429-1430) and the locked path (`seekSlow`) with
`LEAVE_BUFFERED` (:1451-1453). -/
def seek (targetobj : Atom) (whence : Int) : BM Val := do
  checkInit
  if whenceBad whence then
    thr (.valueError s!"whence value {whence} unsupported")
  checkClosed "seek of closed file"
  checkRawSeekable
  let target ← asOffObj targetobj
  let fast ← seekFast target whence
  match fast with
  | some v => pure (.int v)
  | none => locked (seekSlow target whence)

/-- The call of `_io__Buffered_truncate_impl` after the flush (bufferedio.c:1485-1490):
`PyObject_CallMethodOneArg(self->raw, "truncate", pos)` (:1485-1487), whose failure propagates
and whose answer is the result; then `_buffered_raw_tell` (:1488-1490) to reset the cached
position, whose failure is cleared (`PyErr_Clear`). -/
def truncateRaw (p : Option Int) : BM Val := do
  let res ← onRaw (.truncate p) (fun r => r.truncate p)
  match res with
  | .error e => thr e
  | .ok v =>
    let _ ← attempt rawTell
    pure (.int v)

/-- The part of `_io__Buffered_truncate_impl` under the lock (bufferedio.c:1479-1490):
`buffered_flush_and_rewind_unlocked` (:1479-1483), whose failure propagates, then
`truncateRaw`. -/
def truncateLocked (p : Option Int) : BM Val := do
  flushRewind
  truncateRaw p

/-- `_io__Buffered_truncate_impl`, bufferedio.c:1464-1495: `CHECK_INITIALIZED` (:1470),
`CHECK_CLOSED` (:1471), a type that is not writable (`BufferedReader`) refused with
`bufferediobase_unsupported(state, "truncate")` (:1472-1475, `UnsupportedOperation('truncate')`),
`ENTER_BUFFERED` (:1476-1477), `truncateLocked`, `LEAVE_BUFFERED` (:1492-1494). The `pos` object is
passed to the raw stream as it is (the harness passes `None` or an int). -/
def truncate (p : Option Int) : BM Val := do
  checkInit
  checkClosed "truncate of closed file"
  let s ← get
  if !s.writable then thr (unsupportedOp "truncate")
  locked (truncateLocked p)

/-- `_io__Buffered__dealloc_warn_impl`, bufferedio.c:486-498: when `self->ok` and
`self->raw` (:489), `raw._dealloc_warn(source)` (:491), passing `source` on as it is, whose answer is dropped (:492-493)
and whose failure, the lookup's `AttributeError` included, is cleared (:494-495); `None`
(:497). The lookup of a raw with no `_dealloc_warn` fails with no callback; a call is logged
(and may re-enter). -/
def deallocWarn (src : Option Atom) : BM Val := do
  let s ← get
  if s.ok && !s.rawNull then
    match s.raw.dwarn with
    | none => pure .none
    | some _ =>
      callback (.deallocWarn src)
      let s ← get
      match s.raw.dwarn with
      | some (a :: t) =>
        -- the answer, or the exception (cleared), of the call
        mod fun s' => { s' with raw := (({ s.raw with dwarn := some t } : Raw).astep a).1 }
        pure .none
      | _ => pure .none
  else pure .none

/-- The result of `close()` from the flush's outcome `fl` and `raw.close()`'s `res`
(bufferedio.c:591, :598-601, :608): a flush failure is chained by `_PyErr_ChainExceptions1`
(the `__context__` of `raw.close()`'s exception when that raised too, else raised itself, and
`res` dropped); otherwise `res`, the object `raw.close()` returned, or its exception. -/
def closeChain (fl : Py Val) (res : Py Atom) : KRes :=
  match fl, res with
  | .error e1, .error e2 => .error { e := e2, ctx := some e1 }
  | .error e1, .ok _ => .error { e := e1 }
  | .ok _, .error e2 => .error { e := e2 }
  | .ok _, .ok v => .ok (.atom v)

/-- The part of `close()` after the flush, under the lock again (bufferedio.c:591-604):
`raw.close()`, the buffer freed, `read_end = pos = 0`, and `closeChain`. -/
def closeTail (fl : Py Val) : BM KRes := do
  let res ← onRaw .close Raw.closeV
  mod fun s => { s with hasBuf := false }
  mod fun s => { s with readEnd := 0, pos := 0 }
  pure (closeChain fl res)

/-- The part of `close()` under the lock before the flush (bufferedio.c:565-579): `IS_CLOSED`
(gh-138720), and when it says open and `self->finalizing` is set,
`_io__Buffered__dealloc_warn_impl(self, self)` (:573-579), whose failure is cleared (it has none:
the impl clears its own and returns `None`). -/
def closeHead : BM (Py Bool) := do
  let c ← attempt isClosed
  match c with
  | .ok false =>
    let s ← get
    if s.finalizing then
      let _ ← deallocWarn none
      pure c
    else pure c
  | _ => pure c

/-- `_io__Buffered_close_impl`, bufferedio.c:554-609 (3.15.2), with the `__context__` of
what it raises (`KExc`, one level). `self->finalizing` is the writable member `_finalizing`
(:2578, :2637, :2754): `buffered_dealloc` sets it (:429), `iobase_finalize` sets it through the
attribute before calling `close()` (Modules/_io/iobase.c:319-321), and so can any caller; when
it is set the `_dealloc_warn` branch (:573-579) runs under the lock (`closeHead`).

* `CHECK_INITIALIZED` (:560), then `ENTER_BUFFERED` (:561-563): a re-entrant call is refused;
* `IS_CLOSED` (:565, gh-138720: no buffer, else `buffered_closed`): an error, or closed, goes
  to `end` (:566-571), which releases the lock and returns the error or `None`; open and
  finalizing: `_dealloc_warn(self)` (:573-579);
* the lock is dropped around `_PyFile_Flush(self)` (:581-582: `self.flush()`, the type's
  `flush`), then taken again (:583-585); a flush failure is taken out (:586-589);
* `res = raw.close()` (:591), whatever the flush did; the buffer is freed (:593-596);
* a flush failure is put back with `_PyErr_ChainExceptions1` (:598-601): it becomes the
  `__context__` of `raw.close()`'s exception when that raised too, else it is raised itself,
  and `res` is dropped; otherwise `res`, the object `raw.close()` returned, or its exception;
* `read_end = 0`, `pos = 0` (:603-604), then `end` (:606-609): `LEAVE_BUFFERED` (:607) and
  `return res` (:608).

The scripted callees raise fresh exceptions, and the flush failure is no longer being raised
when `raw.close()` runs (taken out at :588), so `raw.close()`'s exception has no `__context__`
of its own. -/
def closeK : BM KRes := do
  checkInit
  let c ← locked closeHead
  match c with
  | .error e => thr e
  | .ok true => pure (.ok .none)
  | .ok false =>
    let fl ← attempt flushMethod
    locked (closeTail fl)

/-- `close()` as a method call: `closeK` with the `__context__` left out. -/
def close : BM Val := do
  let r ← closeK
  match r with
  | .ok v => pure v
  | .error k => thr k.e

/-- `_io__Buffered_detach_impl`, bufferedio.c:616-630. -/
def detach : BM Val := do
  checkInit
  let _ ← flushMethod
  let s ← get
  -- a `flush` that detached re-entrantly leaves `self->raw == NULL`: `detach`
  -- returns NULL with no exception set, which the call machinery reports as a
  -- `SystemError` whose text depends on whether the call site was specialized
  -- (`_Py_CheckFunctionResult` or the eval loop's "error return without exception set")
  if s.rawNull then thr (.named "SystemError" "~NULL without an exception")
  mod fun s => { s with detached := true, rawNull := true, ok := false }
  -- `return raw` (bufferedio.c:629): the raw object (`.bool true`, the harness's `is raw` test)
  pure (.bool true)

/-- The write loop of `_io_BufferedWriter_write_impl`, bufferedio.c:2184-2215:
`(written, remaining)`. -/
def writeLoop (b : List Nat) : Nat → Int → Int → BM (Int × Int)
  | 0, _, _ => thr .modelFuel
  | fuel + 1, written, remaining => do
    let s ← get
    if remaining ≥ s.size then
      -- `buffer_size` 0 or less (a refused re-entered `__init__`) with nothing left: the raw
      -- stream is asked for `b''` forever once its scripts and hooks are spent
      if remaining = 0 ∧ s.size ≤ 0 ∧ s.raw.ws = [] ∧ s.raw.closed = false ∧ s.rawNull = false ∧
          s.raw.hooks.all (·.1 ≤ s.raw.tick) then hangC
      let n ← rawWrite none none (b.drop written.toNat) (fuelOf s)
      -- `self->buffer_size` is read again after the call (a re-entered `__init__`)
      let s ← get
      if n = -2 then
        if remaining > s.size then
          -- `memcpy(self->buffer, ..., self->buffer_size)` (:2195-2196): a negative
          -- `buffer_size` (a refused `__init__`) is a huge `size_t`
          if s.size < 0 then corruptC
          bufCopy 0 s.size
          mod fun s => { s with buffer := writeAt s.buffer 0 ((b.drop written.toNat).take s.size.toNat), rawPos := 0 }
          mod fun s => adjust s s.size
          mod fun s => { s with writeEnd := s.size }
          let s ← get
          thr (blocking (written + s.size))
        else pure (written, remaining)
      else do
        -- `PyErr_CheckSignals()` (:2213-2214)
        checkSignals
        writeLoop b fuel (written + n) (remaining - n)
    else pure (written, remaining)

/-- `_buffered_check_blocking_error` (bufferedio.c:769-781): whether the exception being raised
is an instance of `BlockingIOError`, by its class's MRO (`PyErr_GivenExceptionMatches`): its
own class, or the class whose MRO the raw recorded with the raise (a subclass from
`raw.write`). It changes nothing: the exception stays raised. -/
def checkBlocking (e : PyExc) : BM Bool := do
  let s ← get
  pure (e.className == "BlockingIOError" ||
    (match s.rawExc with
     | some (e', mro) => e' == e && mro.contains "BlockingIOError"
     | none => false))

/-- The write path after `_bufferedwriter_flush_unlocked` failed with `e`, bufferedio.c:2131-2165:
`_buffered_check_blocking_error` (:2132-2134): anything but a `BlockingIOError` propagates;
otherwise the read buffer is dropped (:2135-2136), the unwritten bytes are shifted to the start
(:2138-2145), and `b` is buffered whole (`PyErr_Clear`, :2148-2155) or as far as `avail` goes,
raising a new `BlockingIOError(errno, msg, avail)` (`_set_BlockingIOError`, :2157-2166). -/
def afterFlushErr (b : List Nat) (e : PyExc) : BM Val := do
  let len : Int := b.length
  let isBlocking ← checkBlocking e
  if !isBlocking then thr e else
  let s ← get
  if s.readable then resetRead
  let s ← get
  bufCopy 0 (s.writeEnd - s.writePos)
  let moved := slice s.buffer s.writePos.toNat (s.writeEnd - s.writePos).toNat
  mod fun t => { t with buffer := writeAt t.buffer 0 moved }
  mod fun t => { t with writeEnd := s.writeEnd - s.writePos, rawPos := s.rawPos - s.writePos }
  mod fun t => { t with pos := s.pos - s.writePos, writePos := 0 }
  let s ← get
  let avail := s.size - s.writeEnd
  if len ≤ avail then
    bufCopy s.writeEnd len
    mod fun s => { s with buffer := writeAt s.buffer s.writeEnd.toNat b }
    mod fun s => { s with writeEnd := s.writeEnd + len, pos := s.pos + len }
    pure (.int len)
  else
    -- `avail` is negative when a re-entered `__init__` shrank `buffer_size`: the
    -- `memcpy` of :2158 gets a huge `size_t` length
    if avail < 0 then corruptC
    bufCopy s.writeEnd avail
    mod fun s => { s with buffer := writeAt s.buffer s.writeEnd.toNat (b.take avail.toNat) }
    mod fun s => { s with writeEnd := s.writeEnd + avail, pos := s.pos + avail }
    thr (blocking avail)

/-- The body of `_io_BufferedWriter_write_impl` under the lock, bufferedio.c:2100-2228. -/
def writeLocked (b : List Nat) : BM Val := do
  let c ← isClosed
  if c then thr (.valueError "write to closed file")
  let s ← get
  if !validRead s && !validWrite s then mod fun s => { s with pos := 0, rawPos := 0 }
  let s ← get
  let avail := s.size - s.pos
  let len : Int := b.length
  if len ≤ avail ∧ len < s.size then
    bufCopy s.pos len
    mod fun s => { s with buffer := writeAt s.buffer s.pos.toNat b }
    if !validWrite s || decide (s.writePos > s.pos) then mod fun s => { s with writePos := s.pos }
    mod fun s => adjust s (s.pos + len)
    mod fun s => if s.pos > s.writeEnd then { s with writeEnd := s.pos } else s
    pure (.int len)
  else
    -- `rawExc` records only a raw exception raised by this flush, so that
    -- `_buffered_check_blocking_error` sees the class of the exception object being raised
    mod fun s => { s with rawExc := none }
    let r ← attempt flushUnlocked
    match r with
    | .error e => afterFlushErr b e
    | .ok () =>
      let s ← get
      let offset := rawOffset s
      if offset ≠ 0 then
        let _ ← rawSeek (-offset) 1
        mod fun s => { s with rawPos := s.rawPos - offset }
      let s ← get
      let (written, remaining) ← writeLoop b (fuelOf s + b.length) 0 len
      let s ← get
      if s.readable then resetRead
      if remaining > 0 then
        bufCopy 0 remaining
        mod fun s => { s with buffer := writeAt s.buffer 0 (b.drop written.toNat) }
      mod fun s => { s with writePos := 0, writeEnd := remaining }
      mod fun s => adjust s remaining
      mod fun s => { s with rawPos := 0 }
      pure (.int (written + (if remaining > 0 then remaining else 0)))

/-- `_io_BufferedWriter_write_impl`, bufferedio.c:2086-2234. -/
def write (b : List Nat) : BM Val := do
  checkInit
  locked (writeLocked b)

/-- `_io_BufferedReader___init___impl` (:1591-1620), `_io_BufferedWriter___init___impl`
(:1943-1974) and `_io_BufferedRandom___init___impl` (:2484-2520) with `_buffered_init`
(:837-872), on the object as it is: a new one (`tp_alloc`'s zeros) or one that is
already in use, since `__init__` is an ordinary method. The raw stream is the one
the object already has (the harness passes it again).

* `ok` and `detached` are cleared first, so a failed check leaves the object
  uninitialized.
* `_buffered_init` frees an existing buffer (:846-847) and lock (:853-854) and makes
  new ones with `owner = 0` (:855-860), whatever method is running: a method that
  holds the lock goes on with the freed buffer and unlocks the new lock (`locked`).
* Nothing sets `abs_pos` before `_buffered_raw_tell` (:800, :833 only), so if that
  call fails it keeps its value (0 on a new object), which `RAW_TELL` (:405-406) trusts.
* Only the fields each constructor resets are reset: a reader keeps `pos`. -/
def init (kind : Nat) (size : Int) : BM Unit := do
  mod fun s => { s with ok := false, detached := false }
  if kind = 2 then
    let a ← inquiryObj .seekable Raw.canSeek
    checkInq a "File or stream is not seekable."
  if kind = 0 ∨ kind = 2 then
    let a ← inquiryObj .readable Raw.canRead
    checkInq a "File or stream is not readable."
  if kind = 1 ∨ kind = 2 then
    let a ← inquiryObj .writable Raw.canWrite
    checkInq a "File or stream is not writable."
  -- `Py_XSETREF(self->raw, Py_NewRef(raw))`: attached again even if a check's
  -- callback detached it (`detached` stays as that left it)
  mod fun s => { s with rawNull := false, size := size }
  -- `_buffered_init`
  if size ≤ 0 then thr (.valueError "buffer size must be strictly positive")
  mod fun s => { s with hasBuf := false, bufGen := s.bufGen + 1 }
  -- `PyMem_Malloc(self->buffer_size)`, :848-851
  let s ← get
  if size ≥ s.allocLimit then thr memoryError
  mod fun s => { s with hasBuf := true, buffer := List.replicate size.toNat uninit }
  mod fun s => { s with lockGen := s.lockGen + 1, locked := false }
  mod fun s => { s with mask := if size.toNat &&& (size.toNat - 1) = 0 then size.toNat - 1 else 0 }
  let _ ← attempt rawTell
  if kind = 0 then mod fun s => { s with readEnd := -1 }
  else if kind = 1 then mod fun s => { s with writePos := 0, writeEnd := -1, pos := 0 }
  else mod fun s => { s with readEnd := -1, writePos := 0, writeEnd := -1, pos := 0 }
  mod fun s => { s with ok := true }

/-- The kind of the object's type. -/
def kindOf (s : BufS) : Nat := if !s.readable then 1 else if !s.writable then 0 else 2

end BC2

end PyLean.PyIO
