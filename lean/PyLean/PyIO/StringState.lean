import PyLean.PyIO.StringExtra

/-!
The C `io.StringIO` with its representation (`Modules/_io/stringio.c`, CPython 3.15.2):
the accumulating (`PyUnicodeWriter`) and realized (`Py_UCS4` buffer) states, the
buffer capacity, the `ok` (initialized) flag, and allocation failure.

`PyIO/StringC.lean` models the same object with the representation collapsed to a
list of code points. Here the representation is explicit, so that the two state
changes `realize` (stringio.c:155-185) and `make_intermediate` (:133-152) can be
proved invisible where they succeed, and shown visible where they fail.

* The buffer is a function from index to cell: `none` is a cell the C code never
  wrote (or one beyond the allocation). A read that touches such a cell is
  `undefinedRead`: the C code reads indeterminate or unallocated memory.
  This is coarser than C in one respect: a line search that stops before the first
  unknown cell is still `undefinedRead`. Unknown cells only occur after a failed
  `realize` or `make_intermediate` (and after `close`), so the coarseness only
  affects states that are already corrupt.
* Allocation is an oracle `A : Req → Bool` (`true`: the request fails with
  `MemoryError`). The model asks it at `resize_buffer`'s `PyMem_Realloc`
  (:115), `stringio_new`'s allocations (:656, :663), `__init__`'s `readnl`
  and decoder (:735, :753) and writer (:781), the `PyUnicodeWriter` calls
  of the state machine, and the result `str` of `PyUnicode_FromKindAndData`.
  Whether a writer call allocates, and how much, depends on its overallocation and
  kind; the model passes the call and its length and lets the oracle decide.
  Allocations inside the newline decoder and `str.replace` (:198-208) are not
  given to the oracle (a scope limit).
-/

namespace PyLean.PyIO

open PyLean

namespace SX

/-- An allocation request. -/
inductive Req where
  /-- `PyMem_Malloc`/`PyMem_Realloc` of the `Py_UCS4` buffer, in bytes. -/
  | buf (bytes : Nat)
  /-- A small object: the instance itself (`tp_alloc`), `readnl`, the decoder. -/
  | obj
  /-- `PyUnicodeWriter_Create(0)`. -/
  | wCreate
  /-- A `PyUnicodeWriter` write of `n` code points. -/
  | wWrite (n : Nat)
  /-- `PyUnicodeWriter_Finish` of a writer holding `n` code points. -/
  | wFinish (n : Nat)
  /-- A new `str` of `n` code points (`PyUnicode_FromKindAndData`). -/
  | str (n : Nat)
  deriving Repr, DecidableEq

/-- `true`: the allocation fails. -/
abbrev Alloc := Req → Bool

/-- The allocator that never fails. -/
def noFail : Alloc := fun _ => false

/-- `self->state`: 0 from `tp_alloc`, `STATE_REALIZED` (1), `STATE_ACCUMULATING` (2),
stringio.c:11-12. -/
inductive Mode where
  | zero
  | realized
  | accum
  deriving Repr, DecidableEq

/-- The newline configuration: `readnl`, `readuniversal`, `readtranslate`, `writenl`
(:38-42) and the embedded decoder (present iff `hasDecoder`; its `translate` flag and
`seennl`). -/
structure Cfg where
  readnl : Option (List Nat)
  readuniversal : Bool
  readtranslate : Bool
  writenl : Option (List Nat)
  hasDecoder : Bool
  translate : Bool
  seennl : NlKinds
  deriving Repr, DecidableEq

def noKinds : NlKinds := ⟨false, false, false⟩

/-- All zero, as `tp_alloc` leaves them (:656, :660-661). -/
def Cfg.zero : Cfg := ⟨none, false, false, none, false, false, noKinds⟩

/-- The configuration as the `SCState` that `SC.findLineEnding` reads. -/
def Cfg.sc (c : Cfg) : SCState :=
  { buf := [], pos := 0, closed := false, readnl := c.readnl, readuniversal := c.readuniversal,
    readtranslate := c.readtranslate, writenl := c.writenl, hasDecoder := c.hasDecoder,
    translate := c.translate, seennl := c.seennl }

/-- The `stringio` struct (:20-47). `exact`: the object's type is `io.StringIO` itself,
not a subclass (`stringio_iternext`, :419). -/
structure St where
  exact : Bool
  ok : Bool
  closed : Bool
  mode : Mode
  /-- `self->writer`: `none` is NULL. -/
  writer : Option (List Nat)
  buf : Nat → Option Nat
  /-- `buf_size`. -/
  cap : Nat
  /-- `string_size`. -/
  size : Nat
  pos : Nat
  cfg : Cfg

def uninitErr : PyExc := .valueError "I/O operation on uninitialized object"
/-- A read of memory the stream never wrote, or of memory beyond its allocation. -/
def undefinedRead : PyExc := .named "UndefinedBehavior" "~read of memory the stream never wrote"
/-- `PyUnicodeWriter_Finish(NULL)` dereferences its argument. -/
def nullWriter : PyExc := SC.segv
def bufTooLarge : PyExc := .overflowError "new buffer size too large"

/-- `SIZE_MAX / sizeof(Py_UCS4)` (:113). -/
def sizeMaxDiv4 : Nat := (2 ^ 64 - 1) / 4

/-! ## Conversion of an integer to `double` (round to nearest, ties to even) -/

/-- The number of low bits dropped when `n` is rounded to a 53-bit significand: the
least `s` with `n < 2 ^ (53 + s)` (searched up to 70, enough for `9 * 2 ^ 64`). -/
def dropBits (n : Nat) : Nat := go 0 70
where
  go (s : Nat) : Nat → Nat
    | 0 => s
    | f + 1 => if n < 2 ^ (53 + s) then s else go (s + 1) f

/-- `(double)n` for an unsigned integer `n`, as an integer. -/
def rne53 (n : Nat) : Nat :=
  let s := dropBits n
  if s = 0 then n else
  let q := n / 2 ^ s
  let r := n % 2 ^ s
  let h := 2 ^ (s - 1)
  (if r > h ∨ (r = h ∧ q % 2 = 1) then q + 1 else q) * 2 ^ s

/-- `size <= alloc * 1.125` (:104), with both operands converted to `double`:
`alloc * 1.125 = fl(9 * fl(alloc)) / 8` exactly. -/
def moderate (size alloc : Nat) : Bool := 8 * rne53 size ≤ rne53 (9 * rne53 alloc)

/-! ## The buffer -/

/-- `PyMem_Realloc(self->buf, alloc * sizeof(Py_UCS4))` after the overflow test,
stringio.c:113-122: cells beyond the new allocation are gone. -/
def realloc (A : Alloc) (x : St) (alloc : Nat) : St × Py Unit :=
  if alloc > sizeMaxDiv4 then (x, .error bufTooLarge)
  else if A (.buf (alloc * 4)) then (x, .error memoryError)
  else ({ x with cap := alloc, buf := fun i => if i < alloc then x.buf i else none }, .ok ())

/-- `resize_buffer`, stringio.c:81-130. -/
def resizeBuffer (A : Alloc) (x : St) (size : Nat) : St × Py Unit :=
  let alloc := x.cap
  -- :91-95
  let size := size + 1
  if (size : Int) > ssizeMax then (x, .error bufTooLarge)
  -- :97-100
  else if size < alloc / 2 then realloc A x (size + 1)
  -- :101-104
  else if size < alloc then (x, .ok ())
  -- :105-108
  else if moderate size alloc then realloc A x (size + (size >>> 3) + (if size < 9 then 3 else 6))
  -- :109-112
  else realloc A x (size + 1)

/-- The cells `[a, a + n)`, or `none` if one is unknown. -/
def cells (x : St) (a : Nat) : Nat → Option (List Nat)
  | 0 => some []
  | n + 1 =>
    match x.buf a, cells x (a + 1) n with
    | some c, some l => some (c :: l)
    | _, _ => none

/-- `PyUnicode_FromKindAndData(PyUnicode_4BYTE_KIND, buf + a, n)`: the empty string
for `n = 0`; otherwise the characters are read (for the maximum) before the new string
is allocated. -/
def fromCells (A : Alloc) (x : St) (a n : Nat) : Py Val :=
  if n = 0 then .ok (.str []) else
  match cells x a n with
  | none => .error undefinedRead
  | some l => if A (.str n) then .error memoryError else .ok (.str l)

/-! ## The state machine -/

/-- `make_intermediate`, stringio.c:133-152: the writer's text, and a new writer
holding a copy. On failure the object is left in `STATE_REALIZED` with the buffer
never filled. -/
def makeIntermediate (A : Alloc) (x : St) : St × Py Val :=
  match x.writer with
  | none => (x, .error nullWriter)
  | some w =>
    -- :135-139
    let x := { x with writer := none, mode := .realized }
    if w.length ≠ 0 ∧ A (.wFinish w.length) then (x, .error memoryError) else
    -- :141-145
    if A .wCreate then (x, .error memoryError) else
    let x := { x with writer := some [] }
    -- :146-149
    if w.length ≠ 0 ∧ A (.wWrite w.length) then (x, .error memoryError) else
    -- :150-151
    ({ x with writer := some w, mode := .accum }, .ok (.str w))

/-- `realize`, stringio.c:155-185: move the writer's text into the buffer. The state
is set to `STATE_REALIZED` (:163) before anything can fail. -/
def realize (A : Alloc) (x : St) : St × Py Unit :=
  -- :160-161
  if x.mode = .realized then (x, .ok ()) else
  -- :163 (after the assert of :162)
  let x := { x with mode := .realized }
  match x.writer with
  | none => (x, .error nullWriter)
  | some w =>
    -- :165-168
    let x := { x with writer := none }
    if w.length ≠ 0 ∧ A (.wFinish w.length) then (x, .error memoryError) else
    -- :173-177
    let len := w.length
    match resizeBuffer A x len with
    | (x, .error e) => (x, .error e)
    | (x, .ok ()) =>
      -- :178-181: `PyUnicode_AsUCS4(intermediate, self->buf, len, 0)`
      ({ x with buf := fun i => if i < len then w[i]? else x.buf i }, .ok ())

/-! ## Writing -/

/-- The embedded `IncrementalNewlineDecoder` (always `final`, :198-203) and the
`writenl` replacement (:204-208), as in `SC.writeStr`. -/
def decode (c : Cfg) (obj : List Nat) : Cfg × List Nat :=
  let (c, d) :=
    if c.hasDecoder then
      ({ c with seennl := c.seennl.union (nlKinds obj) }, if c.translate then translateNl obj else obj)
    else (c, obj)
  (c, match c.writenl with
    | some nl => replaceLf nl d
    | none => d)

/-- After a successful write (:265-269). -/
def advance (x : St) (len : Nat) : St :=
  { x with pos := x.pos + len, size := max x.size (x.pos + len) }

/-- The realized part of `write_str`, :238-263: grow the buffer, pad an overseek with
NULs, copy. -/
def writeRealized (A : Alloc) (x : St) (d : List Nat) : St × Py Unit :=
  let len := d.length
  match (if x.pos + len > x.size then resizeBuffer A x (x.pos + len) else (x, .ok ())) with
  | (x, .error e) => (x, .error e)
  | (x, .ok ()) =>
    let x := if x.pos > x.size then
      { x with buf := fun i => if x.size ≤ i ∧ i < x.pos then some 0 else x.buf i } else x
    let x := { x with buf := fun i => if x.pos ≤ i ∧ i < x.pos + len then d[i - x.pos]? else x.buf i }
    (advance x len, .ok ())

/-- `write_str`, stringio.c:190-277. -/
def writeStr (A : Alloc) (x : St) (obj : List Nat) : St × Py Unit :=
  let (cfg, d) := decode x.cfg obj
  let x := { x with cfg := cfg }
  let len := d.length
  -- :220-224
  if (x.pos : Int) > ssizeMax - len then (x, .error (.overflowError "new position too large")) else
  -- :226-236
  if x.mode = .accum then
    if x.size = x.pos then
      match x.writer with
      | none => (x, .error nullWriter)
      | some w =>
        if len ≠ 0 ∧ A (.wWrite len) then (x, .error memoryError)
        else (advance { x with writer := some (w ++ d) } len, .ok ())
    else
      match realize A x with
      | (x, .error e) => (x, .error e)
      | (x, .ok ()) => writeRealized A x d
  else writeRealized A x d

/-! ## `__new__` and `__init__` -/

/-- `stringio_new`, stringio.c:651-670: `tp_alloc` zeroes every field, then the buffer
is `PyMem_Malloc(0)`. -/
def new (A : Alloc) (exact : Bool) : Py St :=
  if A .obj then .error memoryError else
  if A (.buf 0) then .error memoryError else
  .ok { exact := exact, ok := false, closed := false, mode := .zero, writer := none,
        buf := fun _ => none, cap := 0, size := 0, pos := 0, cfg := Cfg.zero }

/-- The `newline` argument as the C string the checks read (:693-706): `none` for
`None`; `PyUnicode_AsUTF8` fails on a lone surrogate. -/
def newlineCStr (newline : Option (List Nat)) : Py (Option (List Nat)) :=
  match newline with
  | none => .ok none
  | some nl => if nl.any isSurrogate then .error unicodeEncodeError
    else .ok (some ((utf8Enc nl).takeWhile (· ≠ 0)))

/-- The test of :708-715. -/
def badNewline (cstr : Option (List Nat)) : Bool :=
  match cstr with
  | none => false
  | some c => !(c = [] ∨ c = [10] ∨ c = [13] ∨ c = [13, 10])

/-- `_io_StringIO___init___impl`, stringio.c:684-792, for a `str` or `None` value. -/
def init (A : Alloc) (x : St) (value newline : Option (List Nat)) : St × Py Val :=
  match newlineCStr newline with
  | .error e => (x, .error e)
  | .ok cstr =>
  if badNewline cstr then (x, .error (illegalNewline (newline.getD []))) else
  -- :723-729
  let x := { x with ok := false, writer := none,
                    cfg := { x.cfg with readnl := none, writenl := none, hasDecoder := false } }
  -- :734-738
  if cstr.isSome ∧ A .obj then (x, .error memoryError) else
  let ru : Bool := match cstr with
    | none => true
    | some c => c = []
  let rt : Bool := cstr.isNone
  -- :739-749
  let x := { x with cfg := { x.cfg with readnl := cstr, readuniversal := ru, readtranslate := rt,
                                        writenl := match cstr with
                                          | some (13 :: _) => cstr
                                          | _ => none } }
  -- :751-758
  if ru ∧ A .obj then (x, .error memoryError) else
  let x := if ru then { x with cfg := { x.cfg with hasDecoder := true, translate := rt, seennl := noKinds } }
    else x
  -- :762
  let x := { x with size := 0 }
  let value := value.getD []
  let r : St × Py Unit :=
    match resizeBuffer A x 0 with
    | (x, .error e) => (x, .error e)
    | (x, .ok ()) =>
      if value.length > 0 then
        -- :770-775 (the resize of :770 and :779 is done once above)
        writeStr A { x with mode := .realized, pos := 0 } value
      else
        -- :779-785
        if A .wCreate then (x, .error memoryError)
        else ({ x with writer := some [], mode := .accum }, .ok ())
  match r with
  | (x, .error e) => (x, .error e)
  -- :787-790
  | (x, .ok ()) => ({ x with pos := 0, closed := false, ok := true }, .ok .none)

/-! ## The `size` argument of `readline` as an arbitrary object -/

/-- One action of the `__index__` of a `readline` size argument on the stream being
read (the harness's class `Idx`, difftest/pyio_sstate_diff.py). `__index__` runs each
action inside `try`/`except Exception`, so an action that raises is skipped, and its
effect on the stream (if any) stays. -/
inductive HOp where
  | init (value newline : Option (List Nat))
  | read (size : Option Int)
  | write (s : List Nat)
  /-- `seek(pos, 0)`. -/
  | seek (pos : Int)
  | close
  deriving Repr, DecidableEq

/-- What `__index__` does after its actions. -/
inductive IRet where
  /-- `return v` for an exact `int` `v`. -/
  | val (v : Int)
  /-- `raise ValueError('boom')`. -/
  | raise
  /-- `return o` for an `o` that is not an `int`; `typeName` is `%T` of `o`. -/
  | nonInt (typeName : String)
  deriving Repr, DecidableEq

/-- The argument of `readline`: an arbitrary object, as far as the converter can tell
them apart. Scope limit: an `__index__` returning a strict `int` subclass (which emits a
`DeprecationWarning`, Objects/abstract.c:1439-1447) is not modelled. -/
inductive SArg where
  /-- `None`, or no argument (stringio.c.h:118, :123-125). -/
  | none
  /-- An `int` or a `bool`. -/
  | int (v : Int)
  /-- An object of type `typeName` with no `__index__` (`float`, `str`, ...). -/
  | noIndex (typeName : String)
  /-- An instance of `Idx`: `__index__` runs `hook` on the stream, then `ret`. -/
  | index (hook : List HOp) (ret : IRet)
  deriving Repr, DecidableEq

/-- `_Py_convert_optional_to_ssize_t`, Python/modsupport.c:15-35, which
`_io_StringIO_readline` (clinic/stringio.c.h:115-136) calls at :126 before it enters
`_io_StringIO_readline_impl`. `σ` is the stream; `hk` runs an `__index__` hook on it.
Returns the stream after the conversion and the converted size. -/
def convSize {σ : Type} (hk : σ → List HOp → σ) (x : σ) : SArg → σ × Py Int
  -- modsupport.c:18-20: `size` keeps its default -1 (stringio.c.h:118)
  | .none => (x, .ok (-1))
  -- modsupport.c:21-25: `PyNumber_AsSsize_t(obj, PyExc_OverflowError)`
  -- (Objects/abstract.c:1468-1515); `_PyNumber_Index` returns an `int` itself
  -- (:1416-1418), and an out-of-range one is OverflowError naming `int` (:1488-1510)
  | .int v => (x, optSsize (-1) (some v))
  -- modsupport.c:27-32
  | .noIndex t => (x, .error (.typeError s!"argument should be integer or None, not '{t}'"))
  | .index hook r =>
    -- abstract.c:1426: `nb_index` runs the user's `__index__`, which acts on the stream
    let x := hk x hook
    match r with
    -- abstract.c:1428-1430 returns NULL, :1473-1474 returns -1, modsupport.c:23-24
    | .raise => (x, .error boomErr)
    -- abstract.c:1432-1437
    | .nonInt t => (x, .error (.typeError s!"{indexTypeName}.__index__() must return an int, not {t}"))
    -- abstract.c:1477-1479 in range; :1488-1509 OverflowError naming the type of the argument
    | .val v => (x, if InSsize v then .ok v
      else .error (.overflowError s!"cannot fit '{indexTypeName}' into an index-sized integer"))

/-! ## The methods -/

/-- An operation on an object made by `StringIO.__new__(cls)`. -/
inductive XOp where
  | init (value newline : Option (List Nat))
  | read (size : Option Int)
  | readline (size : SArg)
  | write (s : List Nat)
  | seek (pos whence : Int)
  | tell
  | truncate (size : Option Int)
  | getvalue
  | close
  | next
  | closed
  | lineBuffering
  | newlines
  deriving Repr, DecidableEq

/-- `_stringio_readline`, stringio.c:359-385. The NUL sentinel is written at
`buf[pos + limit]` (:372-374, restored at :378), so that cell must be inside the allocation. -/
def readlineRaw (A : Alloc) (x : St) (limit : Int) : St × Py Val :=
  -- :365-366
  if x.pos ≥ x.size then (x, .ok (.str [])) else
  -- :368-370
  let avail := x.size - x.pos
  let limit : Nat := if limit < 0 ∨ limit > avail then avail else limit.toNat
  if x.pos + limit ≥ x.cap then (x, .error undefinedRead) else
  match cells x x.pos limit with
  | none => (x, .error undefinedRead)
  | some seg =>
    -- :375-384
    let len := (SC.findLineEnding x.cfg.sc seg).getD limit
    ({ x with pos := x.pos + len },
     if len = 0 then .ok (.str []) else if A (.str len) then .error memoryError else .ok (.str (seg.take len)))

/-- `_io_StringIO_readline` (clinic/stringio.c.h:115-136): the conversion of `size`
(:126, `convSize`, where `__index__` may act on the stream through `hk`), then
`_io_StringIO_readline_impl`, stringio.c:399-407, on the stream as the conversion left
it: `CHECK_INITIALIZED` (:402), `CHECK_CLOSED` (:403), `ENSURE_REALIZED` (:404),
`_stringio_readline` (:406). -/
def readline (hk : St → List HOp → St) (A : Alloc) (x : St) (size : SArg) : St × Py Val :=
  match convSize hk x size with
  | (x, .error e) => (x, .error e)
  | (x, .ok size) =>
    if !x.ok then (x, .error uninitErr) else
    if x.closed then (x, .error SC.closedErr) else
    match realize A x with
    | (x, .error e) => (x, .error e)
    | (x, .ok ()) => readlineRaw A x size

/-- `_io_StringIO_close_impl`, stringio.c:594-607. No `CHECK_INITIALIZED`. -/
def close (A : Alloc) (x : St) : St × Py Val :=
  let x := { x with closed := true }
  match resizeBuffer A x 0 with
  | (x, .error e) => (x, .error e)
  | (x, .ok ()) =>
    ({ x with writer := none,
              cfg := { x.cfg with readnl := none, writenl := none, hasDecoder := false } }, .ok .none)

/-- One operation; `hk` runs the `__index__` hook of a `readline` argument. -/
def stepWith (hk : St → List HOp → St) (A : Alloc) (x : St) : XOp → St × Py Val
  | .init v nl => init A x v nl
  | .read size =>
    -- stringio.c:327-355
    match optSsize (-1) size with
    | .error e => (x, .error e)
    | .ok size =>
      if !x.ok then (x, .error uninitErr) else
      if x.closed then (x, .error SC.closedErr) else
      let n : Int := (x.size : Int) - x.pos
      let size : Int := if size < 0 ∨ size > n then (if n < 0 then 0 else n) else size
      if x.mode = .accum ∧ x.pos = 0 ∧ size = n then
        let (x, r) := makeIntermediate A x
        ({ x with pos := x.size }, r)
      else
      match realize A x with
      | (x, .error e) => (x, .error e)
      | (x, .ok ()) => ({ x with pos := x.pos + size.toNat }, fromCells A x x.pos size.toNat)
  | .readline size => readline hk A x size
  | .write obj =>
    -- stringio.c:561-579
    if !x.ok then (x, .error uninitErr) else
    if x.closed then (x, .error SC.closedErr) else
    if obj.length > 0 then
      match writeStr A x obj with
      | (x, .error e) => (x, .error e)
      | (x, .ok ()) => (x, .ok (.int obj.length))
    else (x, .ok (.int 0))
  | .seek pos whence =>
    -- stringio.c:511-546
    match argSsize pos with
    | .error e => (x, .error e)
    | .ok pos =>
    match argCInt whence with
    | .error e => (x, .error e)
    | .ok whence =>
    if !x.ok then (x, .error uninitErr) else
    if x.closed then (x, .error SC.closedErr) else
    if whence ≠ 0 ∧ whence ≠ 1 ∧ whence ≠ 2 then
      (x, .error (.valueError s!"Invalid whence ({whence}, should be 0, 1 or 2)")) else
    if pos < 0 ∧ whence = 0 then (x, .error (.valueError s!"Negative seek position {pos}")) else
    if whence ≠ 0 ∧ pos ≠ 0 then (x, .error (osError "Can't do nonzero cur-relative seeks")) else
    let p : Nat := if whence = 1 then x.pos else if whence = 2 then x.size else pos.toNat
    ({ x with pos := p }, .ok (.int p))
  | .tell =>
    -- stringio.c:306-312
    if !x.ok then (x, .error uninitErr) else
    if x.closed then (x, .error SC.closedErr) else (x, .ok (.int x.pos))
  | .truncate pos =>
    -- stringio.c:461-491
    if !x.ok then (x, .error uninitErr) else
    if x.closed then (x, .error SC.closedErr) else
    let r : Py Int := match pos with
      | none => .ok x.pos
      | some v => asLong v
    match r with
    | .error e => (x, .error e)
    | .ok size =>
      if size < 0 then (x, .error (.valueError s!"negative pos value {size}")) else
      if size < x.size then
        match realize A x with
        | (x, .error e) => (x, .error e)
        | (x, .ok ()) =>
          match resizeBuffer A x size.toNat with
          | (x, .error e) => (x, .error e)
          | (x, .ok ()) => ({ x with size := size.toNat }, .ok (.int size))
      else (x, .ok (.int size))
  | .getvalue =>
    -- stringio.c:287-296
    if !x.ok then (x, .error uninitErr) else
    if x.closed then (x, .error SC.closedErr) else
    if x.mode = .accum then makeIntermediate A x
    else (x, fromCells A x 0 x.size)
  | .close => close A x
  | .next =>
    -- stringio_iternext, stringio.c:410-445
    if !x.ok then (x, .error uninitErr) else
    if x.closed then (x, .error SC.closedErr) else
    match realize A x with
    | (x, .error e) => (x, .error e)
    | (x, .ok ()) =>
      let (x, r) := if x.exact then readlineRaw A x (-1) else readline hk A x .none
      match r with
      | .error e => (x, .error e)
      | .ok v => if v.strOf = [] then (x, .error .stopIteration) else (x, .ok v)
  | .closed =>
    -- stringio.c:1008-1013
    if !x.ok then (x, .error uninitErr) else (x, .ok (.bool x.closed))
  | .lineBuffering =>
    -- stringio.c:1022-1028
    if !x.ok then (x, .error uninitErr) else
    if x.closed then (x, .error SC.closedErr) else (x, .ok (.bool false))
  | .newlines =>
    -- stringio.c:1037-1046
    if !x.ok then (x, .error uninitErr) else
    if x.closed then (x, .error SC.closedErr) else
    if x.cfg.hasDecoder then (x, .ok (newlinesVal x.cfg.seennl)) else (x, .ok .none)

/-- A hook action as an operation. -/
def HOp.toX : HOp → XOp
  | .init v nl => .init v nl
  | .read n => .read n
  | .write s => .write s
  | .seek p => .seek p 0
  | .close => .close

/-- `__index__`'s actions, each result (value or exception) discarded. No action is a
`readline`, so the hook argument of `stepWith` is never used here. -/
def runHook (A : Alloc) : St → List HOp → St
  | x, [] => x
  | x, h :: t => runHook A (stepWith (fun x _ => x) A x h.toX).1 t

def step (A : Alloc) (x : St) (o : XOp) : St × Py Val := stepWith (runHook A) A x o

def runOps (A : Alloc) : St → List XOp → List (Py Val)
  | _, [] => []
  | x, o :: os => let (x', r) := step A x o; r :: runOps A x' os

/-- `cls.__new__(cls)` (`exact`: `cls` is `io.StringIO`), then the operations. -/
def run (A : Alloc) (exact : Bool) (ops : List XOp) : Py (List (Py Val)) :=
  match new A exact with
  | .error e => .error e
  | .ok x => .ok (runOps A x ops)

end SX

/-! ## The list specification

A `StringIO` is its text (a list of code points), a position, the `ok` and `closed`
flags and the newline configuration; no writer, no buffer, no capacity. The order
of the argument conversions and of the `ok`/`closed` checks is the C order. -/

namespace SL

open SX

structure L where
  exact : Bool
  ok : Bool
  closed : Bool
  text : List Nat
  pos : Nat
  cfg : Cfg

def L.new (exact : Bool) : L := ⟨exact, false, false, [], 0, Cfg.zero⟩

/-- The length of the newline at the head of `l`, if one starts there. -/
def termLen (c : Cfg) (l : List Nat) : Option Nat :=
  if c.readtranslate then (if l.head? = some 10 then some 1 else none)
  else if c.readuniversal then
    match l with
    | 13 :: 10 :: _ => some 2
    | 13 :: _ => some 1
    | 10 :: _ => some 1
    | _ => none
  else
    let nl := c.readnl.getD []
    if nl.isPrefixOf l then some nl.length else none

/-- The length of the first line of `l`, its newline included (all of `l` if it has
none). -/
def lineLen (c : Cfg) : List Nat → Nat
  | [] => 0
  | l@(_ :: r) =>
    match termLen c l with
    | some k => k
    | none => lineLen c r + 1

/-- `resize_buffer`'s overflow test for a request of `n` characters, when the
allocation is small. -/
def bigOverflow (n : Nat) : Prop := (n + 1 : Int) > ssizeMax ∨ n + 2 > sizeMaxDiv4

instance (n : Nat) : Decidable (bigOverflow n) := inferInstanceAs (Decidable (_ ∨ _))

def errNoText (a : L) (e : PyExc) : L × Py Val := (a, .error e)

/-- The configuration `__init__` builds from the C string of `newline`. -/
def initCfg (c : Cfg) (cstr : Option (List Nat)) : Cfg :=
  let ru : Bool := match cstr with
    | none => true
    | some c => c = []
  let rt : Bool := cstr.isNone
  let c := { c with readnl := cstr, readuniversal := ru, readtranslate := rt,
                    writenl := match cstr with
                      | some (13 :: _) => cstr
                      | _ => none,
                    hasDecoder := false }
  if ru then { c with hasDecoder := true, translate := rt, seennl := noKinds } else c

def readlineL (a : L) (limit : Int) : L × Py Val :=
  if a.pos ≥ a.text.length then (a, .ok (.str [])) else
  let avail := a.text.length - a.pos
  let limit : Nat := if limit < 0 ∨ limit > avail then avail else limit.toNat
  let seg := slice a.text a.pos limit
  let k := lineLen a.cfg seg
  ({ a with pos := a.pos + k }, .ok (.str (seg.take k)))

/-- The `readline` argument: `None` is -1; an `int` must fit in `Py_ssize_t`
(OverflowError naming `int`); an object with no `__index__` is a TypeError naming its
type; `Idx.__index__` first acts on the stream (`hk`), then its exception, a non-`int`
result (TypeError) or its value (OverflowError naming `Idx` outside `Py_ssize_t`). -/
def sizeArg (hk : L → List HOp → L) (a : L) (s : SArg) : L × Py Int :=
  match s with
  | .none => (a, .ok (-1))
  | .int v => (a, if ssizeMin ≤ v ∧ v ≤ ssizeMax then .ok v
      else .error (.overflowError "cannot fit 'int' into an index-sized integer"))
  | .noIndex t => (a, .error (.typeError ("argument should be integer or None, not '" ++ t ++ "'")))
  | .index hook .raise => (hk a hook, .error (.valueError "boom"))
  | .index hook (.nonInt t) =>
    (hk a hook, .error (.typeError ("Idx.__index__() must return an int, not " ++ t)))
  | .index hook (.val v) => (hk a hook, if ssizeMin ≤ v ∧ v ≤ ssizeMax then .ok v
      else .error (.overflowError "cannot fit 'Idx' into an index-sized integer"))

def stepWith (hk : L → List HOp → L) (a : L) : XOp → L × Py Val
  | .init v nl =>
    match newlineCStr nl with
    | .error e => (a, .error e)
    | .ok cstr =>
    if badNewline cstr then (a, .error (illegalNewline (nl.getD []))) else
    let cfg := initCfg { a.cfg with readnl := none, writenl := none, hasDecoder := false } cstr
    let value := v.getD []
    if value.length > 0 then
      let (cfg, d) := decode cfg value
      if (d.length : Int) > ssizeMax ∨ bigOverflow d.length then
        ({ a with ok := false, text := [], pos := 0, cfg := cfg },
         .error (if (d.length : Int) > ssizeMax then .overflowError "new position too large" else bufTooLarge))
      else ({ a with ok := true, closed := false, text := d, pos := 0, cfg := cfg }, .ok .none)
    else ({ a with ok := true, closed := false, text := [], pos := 0, cfg := cfg }, .ok .none)
  | .read size =>
    match optSsize (-1) size with
    | .error e => (a, .error e)
    | .ok size =>
      if !a.ok then (a, .error uninitErr) else
      if a.closed then (a, .error SC.closedErr) else
      let n : Int := (a.text.length : Int) - a.pos
      let size : Int := if size < 0 ∨ size > n then (if n < 0 then 0 else n) else size
      ({ a with pos := a.pos + size.toNat }, .ok (.str (slice a.text a.pos size.toNat)))
  | .readline size =>
    match sizeArg hk a size with
    | (a, .error e) => (a, .error e)
    | (a, .ok size) =>
      if !a.ok then (a, .error uninitErr) else
      if a.closed then (a, .error SC.closedErr) else readlineL a size
  | .write obj =>
    if !a.ok then (a, .error uninitErr) else
    if a.closed then (a, .error SC.closedErr) else
    if obj.length > 0 then
      let (cfg, d) := decode a.cfg obj
      let a := { a with cfg := cfg }
      if (a.pos : Int) > ssizeMax - d.length then (a, .error (.overflowError "new position too large")) else
      if a.pos + d.length > a.text.length ∧ bigOverflow (a.pos + d.length) then (a, .error bufTooLarge) else
      ({ a with text := writeAt a.text a.pos d, pos := a.pos + d.length }, .ok (.int obj.length))
    else (a, .ok (.int 0))
  | .seek pos whence =>
    match argSsize pos with
    | .error e => (a, .error e)
    | .ok pos =>
    match argCInt whence with
    | .error e => (a, .error e)
    | .ok whence =>
    if !a.ok then (a, .error uninitErr) else
    if a.closed then (a, .error SC.closedErr) else
    if whence ≠ 0 ∧ whence ≠ 1 ∧ whence ≠ 2 then
      (a, .error (.valueError s!"Invalid whence ({whence}, should be 0, 1 or 2)")) else
    if pos < 0 ∧ whence = 0 then (a, .error (.valueError s!"Negative seek position {pos}")) else
    if whence ≠ 0 ∧ pos ≠ 0 then (a, .error (osError "Can't do nonzero cur-relative seeks")) else
    let p : Nat := if whence = 1 then a.pos else if whence = 2 then a.text.length else pos.toNat
    ({ a with pos := p }, .ok (.int p))
  | .tell =>
    if !a.ok then (a, .error uninitErr) else
    if a.closed then (a, .error SC.closedErr) else (a, .ok (.int a.pos))
  | .truncate pos =>
    if !a.ok then (a, .error uninitErr) else
    if a.closed then (a, .error SC.closedErr) else
    let r : Py Int := match pos with
      | none => .ok a.pos
      | some v => asLong v
    match r with
    | .error e => (a, .error e)
    | .ok size =>
      if size < 0 then (a, .error (.valueError s!"negative pos value {size}")) else
      ({ a with text := a.text.take size.toNat }, .ok (.int size))
  | .getvalue =>
    if !a.ok then (a, .error uninitErr) else
    if a.closed then (a, .error SC.closedErr) else (a, .ok (.str a.text))
  | .close =>
    ({ a with closed := true, text := [],
              cfg := { a.cfg with readnl := none, writenl := none, hasDecoder := false } }, .ok .none)
  | .next =>
    if !a.ok then (a, .error uninitErr) else
    if a.closed then (a, .error SC.closedErr) else
    let (a, r) := readlineL a (-1)
    match r with
    | .error e => (a, .error e)
    | .ok v => if v.strOf = [] then (a, .error .stopIteration) else (a, .ok v)
  | .closed => if !a.ok then (a, .error uninitErr) else (a, .ok (.bool a.closed))
  | .lineBuffering =>
    if !a.ok then (a, .error uninitErr) else
    if a.closed then (a, .error SC.closedErr) else (a, .ok (.bool false))
  | .newlines =>
    if !a.ok then (a, .error uninitErr) else
    if a.closed then (a, .error SC.closedErr) else
    if a.cfg.hasDecoder then (a, .ok (newlinesVal a.cfg.seennl)) else (a, .ok .none)

def runHookL : L → List HOp → L
  | a, [] => a
  | a, h :: t => runHookL (stepWith (fun a _ => a) a h.toX).1 t

def step (a : L) (o : XOp) : L × Py Val := stepWith runHookL a o

def runOps : L → List XOp → List (Py Val)
  | _, [] => []
  | a, o :: os => let (a', r) := step a o; r :: runOps a' os

/-- One step, without its `__index__` hook, stays below `2 ^ 53` code points: the
text, and the text plus what a write adds after newline translation. -/
def Small0 (a : L) (o : XOp) : Prop :=
  a.text.length < 2 ^ 53 ∧ ∀ s, o = .write s → a.text.length + (decode a.cfg s).2.length < 2 ^ 53

/-- Every action of a hook, and the state it leaves, stays below `2 ^ 53` code points. -/
def HookFits : L → List HOp → Prop
  | a, [] => a.text.length < 2 ^ 53
  | a, h :: t => Small0 a h.toX ∧ HookFits (stepWith (fun a _ => a) a h.toX).1 t

/-- One step stays below `2 ^ 53` code points, its `__index__` hook included. -/
def Small (a : L) (o : XOp) : Prop :=
  Small0 a o ∧ ∀ hook r, o = .readline (.index hook r) → HookFits a hook

/-- Every step of the run is `Small`. -/
def Fits : L → List XOp → Prop
  | _, [] => True
  | a, o :: os => Small a o ∧ Fits (step a o).1 os

end SL

end PyLean.PyIO
