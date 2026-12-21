import PyLean.PyIO.BufC
import PyLean.PyIO.BufPy
import PyLean.PyIO.BytesIO

/-! The operations on a buffered object and their dispatch in both twins, with
re-entry: a hook in the raw runs an operation through `stepC`/`stepP` at one
less fuel. -/

namespace PyLean.PyIO

open PyLean

def BP2.className (s : BufP) : String :=
  if s.kind = 0 then "BufferedReader" else if s.kind = 1 then "BufferedWriter" else "BufferedRandom"

def noRawAttr (a : String) : PyExc := .named "AttributeError" s!"'Raw' object has no attribute '{a}'"

namespace BC2

def wrapArg {α : Type} (a : Py α) (f : α → BM Val) : BM Val :=
  match a with
  | .error e => thr e
  | .ok v => f v

/-- `bufferediobase_unsupported`, bufferedio.c:113-118. -/
def bufferediobaseUnsupported (msg : String) : BM Val := thr (unsupportedOp msg)

/-- `_bufferediobase_readinto_generic` (bufferedio.c:50-83) of a `BufferedWriter`,
through `_io__BufferedIOBase_readinto_impl`/`readinto1_impl` (:92-111): it calls
`self.read(len)` or `self.read1(len)`, which a writer inherits from
`_BufferedIOBase` (:165-195), so the call raises before any type or length check. -/
def bufferediobaseReadinto (len : Nat) (one : Bool) : BM Val := do
  let _ ← wrapArg (argCInt len) (fun _ => bufferediobaseUnsupported (if one then "read1" else "read"))
  pure (Val.int 0)

/-- `type(x).__name__` of a harness object. -/
def atomType : Atom → String
  | .none => "NoneType"
  | .int _ => "int"
  | .bool _ => "bool"
  | .bytes _ => "bytes"
  | .str _ => "str"

/-- `next()`. `BufferedReader` and `BufferedRandom` have
`buffered_iternext` (bufferedio.c:2598, :2774; the body :1498-1538): `CHECK_INITIALIZED`
(:1504), then `_buffered_readline(self, -1)` (:1508-1515); an empty line ends the iteration
(:1531-1535): `NULL` with no exception, `StopIteration`. `BufferedWriter` has no `tp_iternext`
of its own and inherits `iobase_iternext` (Modules/_io/iobase.c:689-703), with no
`CHECK_INITIALIZED`: `self.readline()` is `_IOBase.readline` (iobase.c:569-677), which finds no
`peek` (:577) and calls `self.read(1)`, `_io__BufferedIOBase_read_impl`'s
`UnsupportedOperation('read')` (bufferedio.c:166-172), which propagates.

A subclass of `BufferedReader`/`BufferedRandom` is not the exact type (:1508-1509), so
`buffered_iternext` calls `self.readline()` by method lookup (:1516-1518): an override's answer
that is not `bytes` raises `OSError("readline() should have returned a bytes object, not
'<type>'")` (:1519-1525); its exception propagates (:1528-1529); bytes go on as above (:1531-1537). The
harness's subclass overrides `readline` from a script (`Raw.rlS`); without one (or once it is
spent) the inherited `readline` is `_io__Buffered_readline_impl`, the same as the fast path. -/
def iternext : BM Val := do
  let s ← get
  if !s.readable then thr (unsupportedOp "read")
  checkInit
  let s ← get
  if s.raw.rlS = [] then
    -- the exact type (:1508-1515), or a subclass whose `readline` is the inherited
    -- `_io__Buffered_readline_impl` (:1321-1326), which does the same
    let l ← readlineRaw (-1)
    if l = [] then thr .stopIteration else pure (Val.bytes l)
  else
    -- a subclass: `PyObject_CallMethodNoArgs(self, "readline")` (:1517-1518), Python code
    callback .readlineSelf
    let s ← get
    match s.raw.rlS with
    | [] =>
      -- spent while the callback ran: the inherited `readline`
      let l ← readlineRaw (-1)
      if l = [] then thr .stopIteration else pure (Val.bytes l)
    | a :: t =>
      let r := ({ s.raw with rlS := t } : Raw).astep a
      mod fun s => { s with raw := r.1 }
      let v ← ofPy r.2
      match v with
      | .obj (.bytes []) => thr .stopIteration
      | .obj (.bytes l) => pure (Val.bytes l)
      -- :1519-1525
      | .obj x => thr (osError s!"readline() should have returned a bytes object, not '{atomType x}'")
      -- a `__repr__`-re-entering object is not bytes either
      | .reprSelf => thr (osError "readline() should have returned a bytes object, not 'SelfRepr'")
      | .raise _ _ _ => thr (osError "readline() should have returned a bytes object, not 'SelfRepr'")

/-- `_io__Buffered_mode_get_impl`, bufferedio.c:695-700: `CHECK_INITIALIZED` (:698), then
`PyObject_GetAttr(self->raw, "mode")` returned as it is (:699). -/
def modeGet : BM Val := do
  checkInit
  let a ← rawAttr 1 (rawNoAttr "mode")
  pure (astepVal a)

/-- `_io__Buffered_fileno_impl`, bufferedio.c:710-715: `CHECK_INITIALIZED` (:713), then
`PyObject_CallMethodNoArgs(self->raw, "fileno")` returned as it is (:714); a harness raw with
no scripted `fileno` runs `RawIOBase.fileno` (`iobase_unsupported`, Modules/_io/iobase.c). -/
def filenoC : BM Val := do
  checkInit
  let a ← rawAttr 2 (unsupportedOp "fileno")
  pure (astepVal a)

/-- `_io__Buffered_isatty_impl`, bufferedio.c:723-728: `CHECK_INITIALIZED` (:726), then
`PyObject_CallMethodNoArgs(self->raw, "isatty")` returned as it is (:727): any object the raw
answers, not converted to `bool`. -/
def isattyC : BM Val := do
  checkInit
  let r ← onRaw .isatty Raw.isattyObj
  let a ← ofPy r
  pure (astepVal a)

/-- `_io__Buffered___sizeof___impl`, bufferedio.c:454-462: `_PyObject_SIZE(Py_TYPE(self))`
(`basic`, the type's `tp_basicsize`) plus `(size_t)self->buffer_size` when `self->buffer` is
set (:458-460), in `size_t` (64 bits, so modulo `2**64`: `buffer_size` is negative after a
refused `__init__`, which stores it before refusing, :1605, and keeps the old buffer), then
`PyLong_FromSize_t` (:461). No `CHECK_INITIALIZED`. -/
def sizeofC (basic : Nat) : BM Val := do
  let s ← get
  let res : Int := (basic + (if s.hasBuf then s.size % 2 ^ 64 else 0)) % 2 ^ 64
  pure (.int res)

/-- The methods and properties of the three types (bufferedio.c:2550-2749). -/
def stepOp (op : BfOp) : BM Val := do
  let s ← get
  match op with
  | .read n =>
    -- a writer inherits `_io__BufferedIOBase_read_impl`, bufferedio.c:165-172, whose
    -- unused `int` argument is still converted (clinic/bufferedio.c.h:162-165)
    if !s.readable then
      match n with
      | none => thr (.typeError "'NoneType' object cannot be interpreted as an integer")
      | some v => wrapArg (argCInt v) (fun _ => bufferediobaseUnsupported "read")
    else
    wrapArg (optSsize (-1) n) read
  | .read1 n =>
    -- a writer inherits `_io__BufferedIOBase_read1_impl`, bufferedio.c:188-195
    -- (clinic/bufferedio.c.h:217-220)
    if !s.readable then wrapArg (argCInt n) (fun _ => bufferediobaseUnsupported "read1") else
    wrapArg (argSsize n) read1
  | .peek n =>
    if !s.readable then
      thr (.named "AttributeError" "'_io.BufferedWriter' object has no attribute 'peek'") else
    wrapArg (argSsize n) (fun _ => peek)
  -- a writer inherits `_io__BufferedIOBase_readinto_impl` (:92-97, :106-111), whose
  -- `_bufferediobase_readinto_generic` (:50-83) calls `self.read`/`self.read1`
  | .readinto n => if !s.readable then bufferediobaseReadinto n false else readinto n false
  | .readinto1 n => if !s.readable then bufferediobaseReadinto n true else readinto n true
  | .readline n =>
    -- a writer inherits `_io__IOBase_readline_impl` (Modules/_io/iobase.c:568-677):
    -- with no `peek`, it calls `self.read(1)` unless the limit is 0
    if !s.readable then wrapArg (optSsize (-1) n) (fun l =>
      if l = 0 then pure (Val.bytes []) else bufferediobaseUnsupported "read") else
    -- `_io__Buffered_readline_impl`, bufferedio.c:1320-1326
    wrapArg (optSsize (-1) n) (fun l => do
      checkInit
      let r ← readlineRaw l
      pure (Val.bytes r))
  | .next => iternext
  | .write b =>
    if !s.writable then thr (unsupportedOp "write") else
    write b
  | .seek p w => wrapArg (argCInt w) (seek (.int p))
  | .tell => tell
  | .truncate n => truncate n
  | .flush => flushMethod
  | .close => do
    let r ← closeK
    match r with
    | .ok v => pure v
    | .error k =>
      -- the harness notes the `__context__` of what `close()` raised
      if let some c := k.ctx then mod fun s => { s with raw := { s.raw with log := s.raw.log ++ [.ctx c.className c.message] } }
      thr k.e
  | .detach => do
    detach
  | .closed => do
    -- `_io__Buffered_closed_get_impl`, bufferedio.c:541-546: `CHECK_INITIALIZED` (:544),
    -- then `PyObject_GetAttr(self->raw, "closed")` returned as it is (:545)
    checkInit
    let r ← onRaw .closed Raw.closedAttr
    let o ← ofPy r
    pure o.toVal
  -- bufferedio.c:652-670 forwards to the raw, but only the types that list the
  -- method do: a reader has no `writable` and a writer no `readable`, so those
  -- are `_IOBase`'s False. The harness raw answers from flags init checked.
  | .readable =>
    if !s.readable then pure (Val.bool false) else do
    checkInit; let a ← inquiry .readable Raw.canRead; pure a.val
  | .writable =>
    if !s.writable then pure (Val.bool false) else do
    checkInit; let a ← inquiry .writable Raw.canWrite; pure a.val
  | .seekable => do checkInit; let a ← inquiry .seekable Raw.canSeek; pure a.val
  | .isatty => isattyC
  | .fileno => filenoC
  | .name => do let a ← nameGet; pure (astepVal a)
  | .mode => modeGet
  | .repr => do let t ← reprM; pure (Val.str t)
  | .sizeof basic => sizeofC basic
  | .deallocWarn src => deallocWarn src
  | .setFinalizing b => do mod fun s => { s with finalizing := b }; pure .none
  | .readintoObj a one => readintoArgErr a one
  | .getstate => thr (.typeError s!"cannot pickle '{className s}' instances")
  -- `buffer_size: Py_ssize_t` (clinic/bufferedio.c.h)
  | .reinit n => wrapArg (argSsize n) (fun n => do init (kindOf s) n; pure .none)

end BC2

/-- An operation of the C object with `fuel` levels of re-entry. -/
def stepC : Nat → BfOp → SM BufS Val
  | 0 => fun _ s => (s, .error .modelFuel)
  | fuel + 1 => fun op s => BC2.stepOp op (stepC fuel) s

namespace BP2

/-- `IOBase.__next__` over `self.readline()`, _pyio.py:559-563: the buffered `readline` of a
reader or random; a writer's is `IOBase.readline` (:513-553), which has no `peek` and calls
`self.read(1)`: `BufferedIOBase.read`'s `UnsupportedOperation`. -/
def next : PM Val := do
  let s ← get
  if s.kind = 1 then thr (unsupportedOp "BufferedWriter.read() not supported")
  let l ← readlineRaw none
  if l = [] then thr .stopIteration else pure (Val.bytes l)

/-- `self.raw.<a>` of a scripted attribute (`k`: 0 `name`, 1 `mode`, 2 `fileno`), as
`BC2.rawAttr`: `self.raw` is `None` after `detach` (`AttributeError`). -/
def rawAttr (k : Nat) (attr : String) (dflt : PyExc) : PM AStep := do
  let s ← get
  if s.detached then thr (noneAttr attr)
  if (s.raw.attrS k).isEmpty then thr dflt
  callback (if k = 0 then .name else if k = 1 then .mode else .fileno)
  let s ← get
  match s.raw.attrS k with
  | [] => thr dflt
  | a :: t =>
    let (r, x) := (s.raw.setAttrS k t).astep a
    put { s with raw := r }
    ofPy x

/-- `_BufferedIOMixin.__repr__`, _pyio.py:853-861: `self.name` (`self.raw.name`, :842-844);
an exception that is an instance of `AttributeError` gives `<_pyio.Cls>`, any other
propagates (a `ValueError` too); a name gives `<_pyio.Cls name={name!r}>`, and a name whose
`__repr__` returns `repr(self)` runs this again, with no guard (one more level per script
step: `fuel`). -/
def reprP : Nat → PM (List Nat)
  | 0 => thr .modelFuel
  | fuel + 1 => do
    let r ← attempt (rawAttr 0 "name" (BC2.rawNoAttr "name"))
    let s ← get
    let tp := BC2.nats s!"_pyio.{className s}"
    match r with
    | .error e =>
      if excIsInst s.raw.excMro e "AttributeError" then pure (BC2.nats "<" ++ tp ++ BC2.nats ">")
      else thr e
    | .ok a =>
      let t ← match a with
        | .obj x => pure (BC2.reprAtom x)
        | .reprSelf => reprP fuel
        | .raise _ _ _ => pure []
      pure (BC2.nats "<" ++ tp ++ BC2.nats " name=" ++ t ++ BC2.nats ">")

def stepOp (op : BfOp) : PM Val := do
  let s ← get
  match op with
  -- `BufferedIOBase.read`/`write` raise through `_unsupported` where the kind has
  -- no override, and only `BufferedReader` defines `peek`
  | .read n =>
    if s.kind = 1 then thr (unsupportedOp "BufferedWriter.read() not supported") else
    read n
  | .read1 n =>
    if s.kind = 1 then thr (unsupportedOp "BufferedWriter.read1() not supported") else
    read1 n
  | .peek n =>
    if s.kind = 1 then
      thr (.named "AttributeError" "'BufferedWriter' object has no attribute 'peek'") else
    peek n
  -- a writer inherits `BufferedIOBase.readinto(1)` (:702-740), which calls
  -- `self.read`/`self.read1`, and `IOBase.readline` (:513-553), which has no `peek`
  -- and calls `self.read(1)` unless `size` is 0
  | .readinto n =>
    if s.kind = 1 then thr (unsupportedOp "BufferedWriter.read() not supported") else readinto n false
  | .readinto1 n =>
    if s.kind = 1 then thr (unsupportedOp "BufferedWriter.read1() not supported") else readinto n true
  | .readline n =>
    if s.kind = 1 then
      if n = some 0 then pure (Val.bytes []) else thr (unsupportedOp "BufferedWriter.read() not supported")
    else do let r ← readlineRaw n; pure (Val.bytes r)
  | .next => next
  | .write b =>
    if s.kind = 0 then thr (unsupportedOp "BufferedReader.write() not supported") else
    write b
  | .seek p w => seek p w
  | .tell => tell
  | .truncate n => truncate n
  | .flush => flush
  | .close => close
  | .detach => detach
  | .closed => do let o ← closedObj; pure o.toVal
  -- `BufferedWriter` has no `readable`, `BufferedReader` no `writable`: IOBase's False
  | .readable =>
    if s.kind = 1 then pure (Val.bool false) else do
    let a ← inquiry "readable" .readable Raw.canRead; pure a.val
  | .writable =>
    -- a reader: IOBase's `False`, or its class's override (`BufP.wsub`)
    if s.kind = 0 then do let a ← selfWritable; pure a.val else do
    let a ← inquiry "writable" .writable Raw.canWrite; pure a.val
  | .seekable => do let a ← inquiry "seekable" .seekable Raw.canSeek; pure a.val
  -- `_BufferedIOMixin.isatty`/`fileno`/`name`/`mode`, _pyio.py:842-848, :869-873
  | .isatty => do
    let r ← onRaw "isatty" .isatty Raw.isattyObj
    let a ← ofPy r
    pure (BC2.astepVal a)
  | .fileno => do
    let a ← rawAttr 2 "fileno" (unsupportedOp "Raw.fileno() not supported")
    pure (BC2.astepVal a)
  | .name => do let a ← rawAttr 0 "name" (noRawAttr "name"); pure (BC2.astepVal a)
  | .mode => do let a ← rawAttr 1 "mode" (noRawAttr "mode"); pure (BC2.astepVal a)
  | .repr => do let t ← reprP (s.raw.nameS.length + 1); pure (Val.str t)
  -- `object.__sizeof__`: the type's basic size
  | .sizeof basic => pure (.int basic)
  -- `_BufferedIOMixin._dealloc_warn`, _pyio.py:863-865
  | .deallocWarn src =>
    if s.detached then pure .none else
    match s.raw.dwarn with
    | none => pure .none
    | some _ => do
      callback (.deallocWarn src)
      let s ← get
      match s.raw.dwarn with
      | some (a :: t) =>
        let (r, x) := ({ s.raw with dwarn := some t } : Raw).astep a
        put { s with raw := r }
        let _ ← ofPy x
        pure .none
      | _ => pure .none
  -- an attribute like any other on a `_pyio` object: nothing reads it
  | .setFinalizing _ => pure .none
  | .readintoObj a one => readintoObj a one
  | .getstate => thr (.typeError s!"cannot pickle '{className s}' object")
  | .reinit n => do init s.kind n; pure .none

end BP2

/-- An operation of the Python object with `fuel` levels of re-entry. -/
def stepP : Nat → BfOp → SM BufP Val
  | 0 => fun _ s => (s, .error .modelFuel)
  | fuel + 1 => fun op s => BP2.stepOp op (stepP fuel) s

/-! ## A whole test case -/

/-- How a case ends: the results so far, or a crash or hang that stopped it. -/
inductive Outcome (σ : Type) where
  | done (s : σ) (rs : List (Py Val))
  | crashed
  | hung
  /-- Undefined behaviour: the process may die or go on corrupted. `rs` are the
  results of the operations that finished before it (none if it was in `__init__`,
  `init := true`); nothing after it is claimed. -/
  | ub (init : Bool) (rs : List (Py Val))
  /-- The constructor raised `e`, leaving `s` (whose raw has logged the calls made). -/
  | initErr (s : σ) (e : PyExc)

/-- Run the operations in turn, stopping when the process dies or hangs; either way
with the results of the operations that finished. -/
def runSeq {σ : Type} (step : BfOp → SM σ Val) (stop : σ → Bool) :
    σ → List BfOp → Except (σ × List (Py Val)) (σ × List (Py Val))
  | s, [] => .ok (s, [])
  | s, o :: os =>
    let (s', r) := step o s
    if stop s' then .error (s', []) else
    match runSeq step stop s' os with
    | .error (t, rs) => .error (t, r :: rs)
    | .ok (s'', rs) => .ok (s'', r :: rs)

def reFuel (r : Raw) : Nat := r.hooks.length + 2

/-- `io.Buffered*(raw, size)` then the operations, on a machine whose allocator grants
requests below `alloc` (`BufS.allocLimit`). -/
def runCAlloc (alloc : Nat) (kind : Nat) (raw : Raw) (size : Int) (ops : List BfOp) : Outcome BufS :=
  -- `tp_alloc`'s zeros; `readable`/`writable` stand for the type
  let s0 : BufS :=
    { (default : BufS) with raw := raw, readable := kind ≠ 1, writable := kind ≠ 0, allocLimit := alloc }
  -- the `buffer_size: Py_ssize_t` converter (clinic/bufferedio.c.h) runs before the
  -- body: an int out of range raises `OverflowError` before any call on the raw
  match argSsize size with
  | .error e => .initErr s0 e
  | .ok _ =>
  match BC2.init kind size (stepC (reFuel raw)) s0 with
  | (s, .error e) =>
    if s.crashed then (if s.blocked then .hung else if s.corrupt then .ub true [] else .crashed) else .initErr s e
  | (s, .ok _) =>
    match runSeq (stepC (reFuel raw + 1)) (·.crashed) s ops with
    | .error (t, rs) => if t.blocked then .hung else if t.corrupt then .ub false rs else .crashed
    | .ok (s, rs) => .done s rs

/-- `io.Buffered*(raw, size)` then the operations, with the difftest's allocator
(`testAllocLimit`). -/
def runC (kind : Nat) (raw : Raw) (size : Int) (ops : List BfOp) : Outcome BufS :=
  runCAlloc testAllocLimit kind raw size ops

/-- `_pyio.Buffered*(raw, size)` then the operations. -/
def runP (kind : Nat) (raw : Raw) (size : Int) (ops : List BfOp) (wsub : Option QStep := none) :
    Outcome BufP :=
  -- the harness arms the hooks once the constructor has returned, and counts from there
  match BP2.init kind size (stepP 0) { (default : BufP) with raw := { raw with hooks := [] }, kind := kind, wsub := wsub } with
  | (s, .error e) => .initErr s e
  | (s, .ok _) =>
    let s := { s with raw := { s.raw with hooks := raw.hooks, tick := 0 } }
    match runSeq (stepP (reFuel raw + 1)) (·.hung) s ops with
    | .error _ => .hung
    | .ok (s, rs) => .done s rs

end PyLean.PyIO
