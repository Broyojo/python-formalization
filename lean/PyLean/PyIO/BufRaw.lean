import PyLean.PyIO.Basic

/-!
A raw stream with scripted behaviour for the buffered classes: a subclass of
`RawIOBase` holding contents and a position. It is a fallible, re-entrant Python
object:

* `readinto`, `write`, `seek`, `tell` follow scripts that force short counts,
  `None` (would block), arbitrary int answers (out of range, or in range without
  touching the buffer), a `str` answer, and exceptions;
* the `closed` attribute is a property with its own script (honest, a lie, an
  exception, any other object, or an object whose `__bool__` raises);
* `hooks` re-enter the buffered object: at the start of the raw callback number
  `n` (counting `readinto`, `write`, `seek`, `tell`, `truncate`, `flush`,
  `close`, `isatty` and reads of `closed`) the raw calls the buffered object's
  operation `op` and logs its outcome, then goes on with its own behaviour.

With exhausted scripts the stream behaves like a file. Both twins share this
model; the buffered layer (`BufC.lean`, `BufPy.lean`) performs the logging and
the re-entry, since only it can run an operation of the buffered object.
-/

namespace PyLean.PyIO

open PyLean

/-- A state-and-exception computation: the shape of a C or Python method body. -/
def SM (σ α : Type) := σ → σ × Py α

instance {σ : Type} : Monad (SM σ) where
  pure a := fun s => (s, .ok a)
  bind m f := fun s =>
    match m s with
    | (s', .ok a) => f a s'
    | (s', .error e) => (s', .error e)

namespace SM
variable {σ α : Type}
def thr (e : PyExc) : SM σ α := fun s => (s, .error e)
def get : SM σ σ := fun s => (s, .ok s)
def put (s : σ) : SM σ Unit := fun _ => (s, .ok ())
def mod (f : σ → σ) : SM σ Unit := fun s => (f s, .ok ())
/-- Run `m`, handing its outcome to the caller even when it raised. -/
def attempt (m : SM σ α) : SM σ (Py α) := fun s => let (s', r) := m s; (s', .ok r)
end SM

/-- The operations on a buffered object (both twins). -/
inductive BfOp where
  | read (n : Option Int) | read1 (n : Int) | peek (n : Int)
  | readinto (n : Nat) | readinto1 (n : Nat)
  | readline (n : Option Int) | next
  | write (b : List Nat)
  | seek (p w : Int) | tell | truncate (n : Option Int)
  | flush | close | detach | closed
  | readable | writable | seekable | isatty | fileno | name | mode | getstate
  /-- `obj.__init__(raw, size)` again, with the same raw stream. -/
  | reinit (size : Int)
  /-- `repr(obj)`. -/
  | repr
  /-- `obj.__sizeof__()`; `basic` is `type(obj).__basicsize__`, a parameter of the build. -/
  | sizeof (basic : Nat)
  /-- `obj._dealloc_warn(source)`: `none` passes `obj` itself, `some a` another object. -/
  | deallocWarn (src : Option Atom)
  /-- `obj._finalizing = b`, the writable member (bufferedio.c:2578, :2637, :2754). -/
  | setFinalizing (b : Bool)
  /-- `obj.readinto(a)` (`one`: `readinto1`) with an object other than a `bytearray`:
  `None`, an int, a bool, a str or a (read-only) `bytes`. -/
  | readintoObj (a : Atom) (one : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- One answer of `readinto` or `write`. -/
inductive RStep where
  /-- Behave honestly, moving at most `k` bytes. -/
  | short (k : Nat)
  /-- Return `None` (would block). -/
  | block
  /-- Return the int `v` without touching the buffer. -/
  | bad (v : Int)
  /-- Return the `str` `'x'`. -/
  | wrong
  /-- Raise `c(m)`, or `c(errno, m)` when `eno` is set (then `str(e)` is `[Errno eno] m`).
  `mro` names the classes of `type(e).__mro__`: the class carries its place in the
  hierarchy, so a statement over every `mro` holds for every class hierarchy. -/
  | raise (c m : String) (eno : Option Nat) (mro : List String)
  deriving Repr, DecidableEq, Inhabited

/-- One answer of `readable()`, `writable()` or `seekable()`. -/
inductive QStep where
  /-- The raw's own flag, as a `bool`. -/
  | ok
  /-- The `int` `v` (truthy unless 0, never `is True`). -/
  | int (v : Int)
  | raise (c m : String)
  deriving Repr, DecidableEq, Inhabited

/-- What an inquiry answers. -/
inductive QAns where
  | bool (b : Bool)
  | int (v : Int)
  deriving Repr, DecidableEq, Inhabited

def QAns.truthy : QAns → Bool
  | .bool b => b
  | .int v => v != 0

def QAns.val : QAns → Val
  | .bool b => .bool b
  | .int v => .int v

/-- One answer of `seek` or `tell`. -/
inductive SStep where
  | ok
  | bad (v : Int)
  | wrong
  /-- Raise `c(m)`; `mro` names the classes of `type(e).__mro__`. -/
  | raise (c m : String) (mro : List String)
  deriving Repr, DecidableEq, Inhabited

/-- One read of the `closed` property. -/
inductive CStep where
  /-- The raw's own flag. -/
  | ok
  | lie (b : Bool)
  /-- Raise `c(m)`; `mro` names the classes of `type(e).__mro__` (empty: a builtin class
  whose name is its only class of interest). -/
  | raise (c m : String) (mro : List String)
  /-- The property returns the object `v` (an int, `None`, bytes, a str: not a `bool`). -/
  | obj (v : Val)
  /-- The property returns an object whose `__bool__` raises `c(m)`; `mro` names the classes
  of that exception's `type(e).__mro__`. -/
  | badBool (c m : String) (mro : List String)
  deriving Repr, DecidableEq, Inhabited

/-- The object a read of the `closed` property returns: a harness value, or an object whose
`__bool__` raises. -/
inductive CObj where
  | val (v : Val)
  | badBool (c m : String) (mro : List String)
  deriving Repr, DecidableEq, Inhabited

/-- The object as the difftest renders a returned value: a harness value as itself; an object
whose `__bool__` raises (no harness value) as the str `'<BadBool>'`, which the generator never
scripts as a value of its own. -/
def CObj.toVal : CObj → Val
  | .val v => v
  | .badBool _ _ _ => .str ("<BadBool>".toList.map Char.toNat)

/-- One answer of a scripted attribute read or method call of the raw (`name`, `mode`,
`fileno()`, `isatty()`, `_dealloc_warn(source)`). -/
inductive AStep where
  /-- The object `a`, returned as it is. -/
  | obj (a : Atom)
  /-- Raise `c(m)`; `mro` names the classes of `type(e).__mro__`. -/
  | raise (c m : String) (mro : List String)
  /-- An object whose `__repr__` returns `repr(buffered)`, the buffered object that owns
  this raw (re-entering its `__repr__`); as a returned value the difftest renders it
  `'<SelfRepr>'`. -/
  | reprSelf
  deriving Repr, DecidableEq, Inhabited

/-- An entry of the raw's call log. `re r` is the outcome of a re-entered call. -/
inductive RCall where
  | readinto (n : Int)
  | write (b : List Nat)
  | seek (p w : Int)
  | tell
  | truncate (p : Option Int)
  | flush
  | close
  | closed
  | isatty
  | readable
  | writable
  | seekable
  | re (r : Py Val)
  /-- A read of the `name` attribute, while its script lasts (`Raw.nameS`). -/
  | name
  /-- A read of the `mode` attribute, while its script lasts. -/
  | mode
  /-- A call of `fileno()`, while its script lasts. -/
  | fileno
  /-- A call of `_dealloc_warn(source)` (the raw has that method: `Raw.dwarn`), with its
  argument: `none` the buffered object itself, `some a` another object. -/
  | deallocWarn (src : Option Atom)
  /-- A call of the `readline()` a subclass of the buffered type overrides (`Raw.rlS`). -/
  | readlineSelf
  /-- A call of the raw's own `readall()` (`RAll.custom`). -/
  | readall
  /-- A call `raw.read()` with no argument on a raw that has no `readall` (`RAll.absent`). -/
  | read
  /-- A read of the raw's `readall` attribute whose getter is Python code that raises
  (`RAll.raises`). -/
  | readallGet
  /-- Not a call: the harness notes the `__context__` (class and message) of the exception
  a buffered `close()` raised, right after it raised. -/
  | ctx (c m : String)
  deriving Repr, DecidableEq, Inhabited

/-- How the raw stream provides `readall`, which `BufferedReader.read()` (all) looks up:
`inherit`, `RawIOBase.readall` of its base class (reading through `readinto`); `custom l`, a
`readall()` of its own answering the script `l` (any object or an exception; `b''` once
spent), each call logged; `absent l`, no `readall` attribute at all (`AttributeError` on
lookup), and a `read()` with no argument answering `l` the same way, each call logged (a
`read(n)` with `n >= 0` is still `RawIOBase.read`); `raises c m mro`, a `readall` attribute
whose getter (a property: Python code, a logged callback `RCall.readallGet` that may re-enter)
raises `c(m)`, `mro` the classes of its type: an `AttributeError` there means no `readall`
(`PyObject_GetOptionalAttr`, `hasattr`), and then `read()` with no argument answers `b''`. -/
inductive RAll where
  | inherit
  | custom (l : List AStep)
  | absent (l : List AStep)
  | raises (c m : String) (mro : List String)
  deriving Repr, DecidableEq, Inhabited

/-- The length of the script of `RAll`, for loop fuel. -/
def RAll.len : RAll → Nat
  | .inherit | .raises _ _ _ => 0
  | .custom l | .absent l => l.length

structure Raw where
  data : List Nat
  pos : Nat
  rs : List RStep
  ws : List RStep
  ss : List SStep
  /-- The MRO of the class of the exception the last `seek`, `tell` or `closed` raised (its
  own: scripted, or the harness raw's `ValueError`/`OSError`). -/
  excMro : List String
  cs : List CStep
  /-- Answers of `readable()`, `writable()`, `seekable()`, in call order. -/
  qs : List QStep
  /-- What `flush()` returns (`None` when absent). -/
  flushRet : Option Int
  /-- What a successful `truncate(p)` returns: this `int` when set, the new size when
  absent. A buffered object returns whatever its raw answered, so the answer is
  scripted apart from the position. -/
  truncRet : Option Int := none
  canRead : Bool
  canWrite : Bool
  canSeek : Bool
  closed : Bool
  /-- `close()` raises this once, before closing. -/
  closeFail : Option (String × String)
  /-- `(n, op)`: callback number `n` first re-enters the buffered object with `op`. -/
  hooks : List (Nat × BfOp)
  /-- Callbacks so far. -/
  tick : Nat
  log : List RCall
  /-- What a successful `close()` returns. -/
  closeRet : Atom := .none
  /-- Answers of reads of `name`: while the script lasts each read is a logged callback
  (a property); once it is spent the raw has no `name` (`AttributeError`, no callback). -/
  nameS : List AStep := []
  /-- The same for `mode`. -/
  modeS : List AStep := []
  /-- Answers of `fileno()` calls; once spent, `RawIOBase.fileno` of the raw's base class
  (`UnsupportedOperation`), not logged. -/
  filenoS : List AStep := []
  /-- Answers of `isatty()` calls (each logged); once spent, the harness raw's own `isatty`
  (closed: `ValueError`, else `False`). -/
  isattyS : List AStep := []
  /-- `none`: the raw has no `_dealloc_warn` (`AttributeError`, no callback); `some l`: it
  has one, whose calls are logged and answered by `l` (`None` once spent). -/
  dwarn : Option (List AStep) := none
  /-- Not the raw's: the buffered object's type is a subclass that overrides `readline()`,
  answering from this script while it lasts (a logged callback each, `RCall.readlineSelf`), then
  the inherited one (`super().readline(size)`). Empty: the exact type, or a subclass that does
  not override it, which behave alike. Kept here with the other scripts of the harness. -/
  rlS : List AStep := []
  /-- How the raw provides `readall` (`RAll`). -/
  ra : RAll := .inherit
  deriving Repr, DecidableEq, Inhabited

/-- What `readinto` or `write` answers. -/
inductive RRes where
  /-- `readinto` stored these bytes and returned their count. -/
  | data (b : List Nat)
  /-- `write` returned this count. -/
  | count (n : Nat)
  | none
  /-- An int answer that did not move any byte. -/
  | bad (v : Int)
  /-- The `str` `'x'`. -/
  | wrong
  /-- An exception, its `errno` (`None` when it has none) and the names of its MRO. -/
  | exc (e : PyExc) (eno : Option Nat) (mro : List String)
  deriving Repr, DecidableEq, Inhabited

/-- `str(c(errno, m))` is `[Errno errno] m`; `str(c(m))` is `m`. -/
def errMsg (m : String) : Option Nat → String
  | some n => s!"[Errno {n}] {m}"
  | none => m

/-- What `seek` or `tell` answers. -/
inductive IRes where
  | int (v : Int)
  | wrong
  deriving Repr, DecidableEq, Inhabited

def rawClosedErr : PyExc := .valueError "raw closed"
def valueErrorMro : List String := ["ValueError", "Exception", "BaseException", "object"]
def osErrorMro : List String := ["OSError", "Exception", "BaseException", "object"]
def closedFileErr : PyExc := .valueError "I/O operation on closed file."
/-- `'x' < 0` in Python. -/
def strLtErr (op : String) : PyExc := .typeError s!"'{op}' not supported between instances of 'str' and 'int'"
/-- `PyNumber_AsSsize_t`/`PyNumber_AsOff_t` on `'x'`. -/
def strIndexErr : PyExc := .typeError "'str' object cannot be interpreted as an integer"

namespace Raw

/-- How far a re-entered operation can grow the raw's contents (a bound): `truncate(p)`
pads to `p`, `write(b)` adds `len(b)` at a position a `seek` may have moved (capped
where the harness raw refuses, `2 ** 24`). -/
def _root_.PyLean.PyIO.BfOp.growth : BfOp → Nat
  | .truncate p => (p.getD 0).toNat
  | .write b => b.length
  | .seek p _ => min p.natAbs (2 ^ 24)
  | _ => 0

/-- A bound on the bytes the raw can come to hold beyond `data`, for loop fuel: its
position (a `truncate()` pads to it), the contents again per hook (a relative seek),
and every hook's own growth. -/
def growth (r : Raw) : Nat :=
  r.pos + r.hooks.length * r.data.length + (r.hooks.map (·.2.growth)).sum

/-- The start of a callback: log `c`, count it, and find the hook it fires. -/
def enter (r : Raw) (c : RCall) : Raw × Option BfOp :=
  let t := r.tick + 1
  ({ r with tick := t, log := r.log ++ [c] }, (r.hooks.find? (·.1 = t)).map (·.2))

def note (r : Raw) (v : Py Val) : Raw := { r with log := r.log ++ [RCall.re v] }

/-- `readinto(b)` with `len(b) = len`. -/
def readinto (r : Raw) (len : Nat) : Raw × RRes :=
  if r.closed then (r, .exc rawClosedErr none valueErrorMro) else
  let take (r : Raw) (k : Nat) : Raw × RRes :=
    let d := (r.data.drop r.pos).take (min k len)
    ({ r with pos := r.pos + d.length }, .data d)
  match r.rs with
  | [] => take r len
  | .short k :: t => take { r with rs := t } k
  | .block :: t => ({ r with rs := t }, .none)
  | .bad v :: t => ({ r with rs := t }, .bad v)
  | .wrong :: t => ({ r with rs := t }, .wrong)
  | .raise c m e mro :: t => ({ r with rs := t }, .exc (.named c (errMsg m e)) e mro)

/-- `write(b)`. -/
def write (r : Raw) (b : List Nat) : Raw × RRes :=
  if r.closed then (r, .exc rawClosedErr none valueErrorMro) else
  let put (r : Raw) (k : Nat) : Raw × RRes :=
    let d := b.take k
    -- as the harness raw: a zero-length write does not pad up to a position past the end
    ({ r with data := if d = [] then r.data else writeAt r.data r.pos d, pos := r.pos + d.length },
     .count d.length)
  match r.ws with
  | [] => put r b.length
  | .short k :: t => put { r with ws := t } k
  | .block :: t => ({ r with ws := t }, .none)
  | .bad v :: t => ({ r with ws := t }, .bad v)
  | .wrong :: t => ({ r with ws := t }, .wrong)
  | .raise c m e mro :: t => ({ r with ws := t }, .exc (.named c (errMsg m e)) e mro)

def popS (r : Raw) : Raw × SStep :=
  match r.ss with
  | [] => (r, .ok)
  | s :: t => ({ r with ss := t }, s)

/-- `seek(p, w)`. -/
def seek (r : Raw) (p w : Int) : Raw × Py IRes :=
  -- every exception carries the MRO of its own class in `excMro`
  if r.closed then ({ r with excMro := valueErrorMro }, .error rawClosedErr) else
  let (r, st) := r.popS
  match st with
  | .raise c m mro => ({ r with excMro := mro }, .error (.named c m))
  | .bad v => (r, .ok (.int v))
  | .wrong => (r, .ok .wrong)
  | .ok =>
    if !r.canSeek then ({ r with excMro := osErrorMro }, .error (osError "unseekable")) else
    let n : Int :=
      if w = 0 then p else if w = 1 then r.pos + p else if w = 2 then r.data.length + p else -1
    if n < 0 then ({ r with excMro := valueErrorMro }, .error (.valueError "bad seek")) else
    ({ r with pos := n.toNat }, .ok (.int n))

/-- `tell()`. -/
def tell (r : Raw) : Raw × Py IRes :=
  if r.closed then ({ r with excMro := valueErrorMro }, .error rawClosedErr) else
  let (r, st) := r.popS
  match st with
  | .raise c m mro => ({ r with excMro := mro }, .error (.named c m))
  | .bad v => (r, .ok (.int v))
  | .wrong => (r, .ok .wrong)
  | .ok =>
    if !r.canSeek then ({ r with excMro := osErrorMro }, .error (osError "unseekable"))
    else (r, .ok (.int r.pos))

/-- `truncate(p)` (`None` is the current position). -/
def truncate (r : Raw) (p : Option Int) : Raw × Py Int :=
  if r.closed then (r, .error rawClosedErr) else
  let n : Int := p.getD r.pos
  if n < 0 then (r, .error (.valueError "bad truncate")) else
  -- the bound of the harness raw: never build the zeros of a huge scripted position
  if n > 2 ^ 24 then (r, .error (.overflowError "too big")) else
  let d := (r.data ++ List.replicate (n.toNat - r.data.length) 0).take n.toNat
  ({ r with data := d }, .ok (r.truncRet.getD n))

/-- `flush()`: what it returns is scripted. -/
def flush (r : Raw) : Raw × Py Val :=
  if r.closed then (r, .error closedFileErr) else
  (r, .ok (match r.flushRet with | some v => .int v | none => .none))

/-- `readable()`, `writable()` or `seekable()`, whose flag is `flag`. -/
def inquire (r : Raw) (flag : Bool) : Raw × Py QAns :=
  match r.qs with
  | [] => (r, .ok (.bool flag))
  | .ok :: t => ({ r with qs := t }, .ok (.bool flag))
  | .int v :: t => ({ r with qs := t }, .ok (.int v))
  | .raise c m :: t => ({ r with qs := t }, .error (.named c m))

/-- `close()`. -/
def close (r : Raw) : Raw × Py Unit :=
  match r.closeFail with
  | some (c, m) => ({ r with closeFail := none }, .error (.named c m))
  | none => ({ r with closed := true }, .ok ())

/-- `isatty()`: the harness raw's own method, which answers `bool`. -/
def isatty (r : Raw) : Raw × Py Bool :=
  if r.closed then (r, .error closedFileErr) else (r, .ok false)

/-- The object an `AStep` answers, or its exception (the exception's MRO recorded in
`excMro`, as for every exception the raw's user code raises). -/
def astep (r : Raw) : AStep → Raw × Py AStep
  | .raise c m mro => ({ r with excMro := mro }, .error (.named c m))
  | a => (r, .ok a)

/-- `isatty()` with its script: a scripted answer is any object (or exception); once the
script is spent, the harness raw's own `isatty` (`Raw.isatty`). -/
def isattyObj (r : Raw) : Raw × Py AStep :=
  match r.isattyS with
  | a :: t => astep { r with isattyS := t } a
  | [] => match r.isatty with
    | (r, .ok b) => (r, .ok (.obj (.bool b)))
    | (r, .error e) => (r, .error e)

/-- The script of the attribute `k`: 0 `name`, 1 `mode`, 2 `fileno`. -/
def attrS (r : Raw) (k : Nat) : List AStep :=
  if k = 0 then r.nameS else if k = 1 then r.modeS else r.filenoS

/-- The raw with the script of attribute `k` replaced by `t`. -/
def setAttrS (r : Raw) (k : Nat) (t : List AStep) : Raw :=
  if k = 0 then { r with nameS := t } else if k = 1 then { r with modeS := t } else { r with filenoS := t }

/-- `close()` with what it returns: `None`, or the scripted `closeRet`. -/
def closeV (r : Raw) : Raw × Py Atom :=
  match r.close with
  | (r', .ok ()) => (r', .ok r.closeRet)
  | (r', .error e) => (r', .error e)

/-- A call of the raw's own `readall()` (`RAll.custom`) or of its `read()` (`RAll.absent`):
the script's next answer (an exception's MRO recorded in `excMro`), `b''` once it is spent
(and for a raw that has neither). -/
def raStep (r : Raw) : Raw × Py AStep :=
  match r.ra with
  | .custom (a :: t) => astep { r with ra := .custom t } a
  | .absent (a :: t) => astep { r with ra := .absent t } a
  | _ => (r, .ok (.obj (.bytes [])))

/-- A read of the `closed` property: the object it returns, as it is. -/
def closedAttr (r : Raw) : Raw × Py CObj :=
  match r.cs with
  | [] => (r, .ok (.val (.bool r.closed)))
  | .ok :: t => ({ r with cs := t }, .ok (.val (.bool r.closed)))
  | .lie b :: t => ({ r with cs := t }, .ok (.val (.bool b)))
  -- the exception carries the MRO of its own class in `excMro`, as `seek`/`tell` do
  | .raise c m mro :: t => ({ r with cs := t, excMro := mro }, .error (.named c m))
  | .obj v :: t => ({ r with cs := t }, .ok (.val v))
  | .badBool c m mro :: t => ({ r with cs := t }, .ok (.badBool c m mro))

/-- `PyObject_IsTrue(o)` (Objects/object.c) / Python's `if o:` on what `closed` returned:
`None` is false, an int or a bool its value, bytes and str (and a list) true when non-empty;
an object whose `__bool__` raises raises, its class's MRO recorded in `excMro` as for every
exception the raw's user code raises. -/
def truth (r : Raw) : CObj → Raw × Py Bool
  | .val (.atom .none) => (r, .ok false)
  | .val (.atom (.int i)) => (r, .ok (i != 0))
  | .val (.atom (.bool b)) => (r, .ok b)
  | .val (.atom (.bytes b)) => (r, .ok !b.isEmpty)
  | .val (.atom (.str t)) => (r, .ok !t.isEmpty)
  | .val (.list l) => (r, .ok !l.isEmpty)
  | .badBool c m mro => ({ r with excMro := mro }, .error (.named c m))

/-- `if raw.closed:`: a read of the property (`closedAttr`), whose exception propagates, then
the truth of the object it returned (`truth`). -/
def closedTruth (r : Raw) : Raw × Py Bool :=
  match r.closedAttr with
  | (r, .error e) => (r, .error e)
  | (r, .ok o) => r.truth o

end Raw

/-- The allocator of the difftest's machine, for the buffered models: a request of
`2 ** 47` bytes or more fails for certain, since an x86-64 Linux process has a 47-bit
user address space, part of it already mapped (on the pod, 3.15.2 refuses `2 ** 47`
and grants about `1.02e14`). Requests below it are granted; the generator makes none
between that point and `2 ** 47`. Statements about the constructors quantify over the
allocator instead (`BufS.allocLimit`, `runCAlloc`). -/
def testAllocLimit : Nat := memLimit

/-- Outcome of the whole test case: the process died, or hung. -/
def crashErr : PyExc := .named "SIGSEGV" ""
def hangErr : PyExc := .named "Deadlock" ""
/-- Outcome of the whole test case: C undefined behaviour. Not `crashErr`: the
process may die or go on with corrupted memory, so no result is claimed. -/
def ubErr : PyExc := .named "UndefinedBehaviour" ""

end PyLean.PyIO
