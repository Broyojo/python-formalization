import PyLean.PyIO.RWPair
import PyLean.PyIO.BufRaw
import PyLean.PyIO.IOBaseClose

/-!
`io.BufferedRWPair`, the C twin (`Modules/_io/bufferedio.c:2274-2465`, 3.15.2), over the
scripted objects of `PyIO/RWPair.lean`: `__init__` with the constructors it calls,
`_forward_call` and its nine forwarders, `close`, `isatty` and the `closed` getter, each
stated exactly, and against `_pyio.BufferedRWPair` (`pyPair`, `pyPairInit`).

In C the pair's `reader` and `writer` are struct fields, not attributes: `NULL` until
`__init__` stores them, and `__init__` sets them to `NULL` again when a constructor fails.
The constructors are the real `io.BufferedReader`/`io.BufferedWriter`, whose `__init__`
calls the raw stream: `cConstruct` follows `_io_BufferedReader___init___impl`
(:1592-1620) / `_io_BufferedWriter___init___impl` (:1944-1974) with `_buffered_init`
(:838-872) as far as the raw sees them (the full body is `BC2.init`, `PyIO/BufC.lean`).
-/

namespace PyLean.PyIO

open PyLean

set_option linter.unusedSimpArgs false

/-- `io.BufferedReader(raw, size)` (`rd = true`) or `io.BufferedWriter(raw, size)`, as the
raw stream sees it: `_PyIOBase_check_readable(raw)` / `_writable` (Modules/_io/iobase.c:446-461,
:479-494: the answer must be the object `True`, an exception propagates), then
`_buffered_init`: a size `<= 0` raises `ValueError('buffer size must be strictly positive')`
(:840-844), `PyMem_Malloc(size)` fails with `MemoryError` from `alloc` bytes on (:848-851),
and `_buffered_raw_tell` calls `raw.tell()`, whose failure is cleared (:869-870). Then the new
object, `obj made`. -/
def Pair.cConstruct (alloc : Nat) (p : Pair) (raw : Ref) (rd : Bool) (size : Int) : Pair × Py Ref :=
  let (p, a) := p.call raw (if rd then "readable" else "writable") []
  match a with
  | .raise c m => (p, .error (.named c m))
  | .val v =>
  if v ≠ .bool true then
    (p, .error (unsupportedOp (if rd then "File or stream is not readable." else "File or stream is not writable.")))
  else if size ≤ 0 then (p, .error (.valueError "buffer size must be strictly positive"))
  else if size ≥ alloc then (p, .error memoryError)
  else
    let (p, _) := p.call raw "tell" []
    ({ p with made := p.made + 1 }, .ok (.obj p.made))

theorem Ref.rawW_beq_rawR : (Ref.rawW == Ref.rawR) = false := by decide
theorem Ref.rawR_beq_rawW : (Ref.rawR == Ref.rawW) = false := by decide
theorem Ref.rawR_beq_rawR : (Ref.rawR == Ref.rawR) = true := by decide
theorem Ref.rawW_beq_rawW : (Ref.rawW == Ref.rawW) = true := by decide

/-- The finalization of the `BufferedReader` that `__init__` made, when `Py_CLEAR(self->reader)`
(bufferedio.c:2296) drops its only reference: `buffered_dealloc` (:425-446) sets `finalizing`
and runs `iobase_finalize` (Modules/_io/iobase.c:296-333), which reads `reader.closed`
(`_io__Buffered_closed_get_impl`, :541-546, so `raw.closed`), and unless that raises or is
truthy calls `reader.close()` (`_io__Buffered_close_impl`, :554-609): `IS_CLOSED` reads
`raw.closed` again (:565-571, a raise or a truthy answer ends it), `_dealloc_warn` (:573-579,
:486-498) calls `raw._dealloc_warn(self)` and clears its error, `_PyFile_Flush` (:582) calls the
reader's `flush`, `_io__Buffered_simple_flush_impl` (:513-518), so `raw.flush()`, then
`raw.close()` (:591). Every exception is reported as
unraisable and dropped, so only the calls are visible. Scope: the raw objects are the harness's,
which have no `_dealloc_warn` attribute (the lookup's `AttributeError` is cleared, no call). -/
def Pair.finalizeReader (p : Pair) : Pair :=
  let (p, a) := p.call .rawR "closed" []
  match a with
  | .raise _ _ => p
  | .val v => if v.truthy then p else
  let (p, b) := p.call .rawR "closed" []
  match b with
  | .raise _ _ => p
  | .val v => if v.truthy then p else
  let (p, _) := p.call .rawR "flush" []
  (p.call .rawR "close" []).1

/-- The calls `Pair.finalizeReader` makes, given the raw reader's remaining answers. -/
def finCalls (s : List PAns) : List (Ref × String × List Arg) :=
  match s.headD (.val .none) with
  | .raise _ _ => [(.rawR, "closed", [])]
  | .val v => if v.truthy then [(.rawR, "closed", [])] else
    match s.tail.headD (.val .none) with
    | .raise _ _ => [(.rawR, "closed", []), (.rawR, "closed", [])]
    | .val v => if v.truthy then [(.rawR, "closed", []), (.rawR, "closed", [])] else
      [(.rawR, "closed", []), (.rawR, "closed", []), (.rawR, "flush", []), (.rawR, "close", [])]

theorem Pair.finalizeReader_spec (p : Pair) :
    p.finalizeReader.log = p.log ++ finCalls (p.script .rawR) ∧ p.finalizeReader.reader = p.reader ∧
    p.finalizeReader.writer = p.writer ∧ p.finalizeReader.made = p.made := by
  rcases p with ⟨ans, log, rd, wr, made⟩
  simp only [Pair.finalizeReader, Pair.call, Pair.script, List.lookup, Ref.rawR_beq_rawR,
    Option.getD_some, finCalls]
  generalize (List.lookup Ref.rawR ans).getD [] = s
  cases h1 : s.headD (.val .none) with
  | raise c m => simp
  | val v =>
    by_cases hv : v.truthy
    · simp [hv]
    · cases h2 : s.tail.headD (.val .none) with
      | raise c m => simp [hv, h2, List.lookup, Ref.rawR_beq_rawR]
      | val w => by_cases hw : w.truthy <;> simp [hv, hw, h2, List.lookup, Ref.rawR_beq_rawR]

/-- `_io_BufferedRWPair___init___impl` (bufferedio.c:2274-2301) after the clinic converter
of `buffer_size` (`Py_ssize_t`). -/
def cPairInit (alloc : Nat) (p : Pair) (size : Int) : Pair × Py Val :=
  match argSsize size with
  | .error e => (p, .error e)
  | .ok size =>
  -- :2279-2281
  let (p, a) := p.call .rawR "readable" []
  match a with
  | .raise c m => (p, .error (.named c m))
  | .val v =>
  if v ≠ .bool true then (p, .error (unsupportedOp "File or stream is not readable.")) else
  -- :2282-2284
  let (p, a) := p.call .rawW "writable" []
  match a with
  | .raise c m => (p, .error (.named c m))
  | .val v =>
  if v ≠ .bool true then (p, .error (unsupportedOp "File or stream is not writable.")) else
  -- :2286-2290: `self->reader` is assigned the result, `NULL` on failure
  let (p, r) := p.cConstruct alloc .rawR true size
  match r with
  | .error e => ({ p with reader := none }, .error e)
  | .ok o =>
  let p := { p with reader := some o }
  -- :2292-2298: on failure `self->writer` is `NULL` and `Py_CLEAR(self->reader)` drops the
  -- new reader's only reference, which finalizes it
  let (p, w) := p.cConstruct alloc .rawW false size
  match w with
  | .error e => ({ p.finalizeReader with reader := none, writer := none }, .error e)
  | .ok o => ({ p with writer := some o }, .ok .none)

/-! ## The C methods, exactly -/

/-- `_forward_call` (bufferedio.c:2337-2355) and the forwarders `bufferedrwpair_read`
(:2358-2362), `peek` (:2365-2369), `read1` (:2372-2376), `readinto` (:2379-2383),
`readinto1` (:2386-2390), `write` (:2393-2397), `flush` (:2400-2404), `readable`
(:2407-2411), `writable` (:2414-2418), for every pair and arguments: with the side `NULL`,
`ValueError('I/O operation on uninitialized object')` and no call; otherwise exactly one
call on the reader (`read`, `peek`, `read1`, `readinto`, `readinto1`, `readable`) or the
writer (`write`, `flush`, `writable`), with the arguments as given (`read(None)` passes
`None`; a buffer is passed as the same object), whose answer is returned or whose exception
propagates unchanged.

Wrong functions that fail: forwarding `read` to the writer, converting `None` to `-1`,
calling the method on a `NULL` side's replacement, swallowing the callee's exception. -/
def CPairForward : Prop := ∀ (p : Pair) (o : POp) (rd : Bool) (m : String) (args : List Arg),
  (o, rd, m, args) ∈
    [(.readable, true, "readable", []), (.writable, false, "writable", []), (.flush, false, "flush", [])] ∨
  (∃ n, o = .read n ∧ rd = true ∧ m = "read" ∧ args = [.v (match n with | some n => .int n | none => .none)]) ∨
  (∃ b : Nat, o = .readinto b ∧ rd = true ∧ m = "readinto" ∧ args = [.buf b]) ∨
  (∃ b : Nat, o = .readinto1 b ∧ rd = true ∧ m = "readinto1" ∧ args = [.buf b]) ∨
  (∃ n : Int, o = .peek n ∧ rd = true ∧ m = "peek" ∧ args = [.v (.int n)]) ∨
  (∃ n : Int, o = .read1 n ∧ rd = true ∧ m = "read1" ∧ args = [.v (.int n)]) ∨
  (∃ b, o = .write b ∧ rd = false ∧ m = "write" ∧ args = [.v (.bytes b)]) →
  cPair p o =
    match (if rd then p.reader else p.writer) with
    | none => (p, .error (.valueError "I/O operation on uninitialized object"))
    | some t =>
      ({ p with log := p.log ++ [(t, m, args)], ans := (t, (p.script t).tail) :: p.ans },
       ((p.script t).headD (.val .none)).py)

theorem cPairForward_proven : CPairForward := by
  have key : ∀ (p : Pair) (rd : Bool) (m : String) (args : List Arg),
      p.cfwd rd m args =
      match (if rd then p.reader else p.writer) with
      | none => (p, .error (.valueError "I/O operation on uninitialized object"))
      | some t =>
        ({ p with log := p.log ++ [(t, m, args)], ans := (t, (p.script t).tail) :: p.ans },
         ((p.script t).headD (.val .none)).py) := by
    intro p rd m args
    cases rd <;> cases hr : p.reader <;> cases hw : p.writer <;> simp [Pair.cfwd, Pair.side, hr, hw, Pair.call]
  intro p o rd m args h
  rcases h with h | ⟨n, rfl, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl, rfl⟩ |
    ⟨n, rfl, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> exact key _ _ _ _
  all_goals exact key _ _ _ _

/-- `bufferedrwpair_close` (bufferedio.c:2421-2438), with the `__context__` of what it raises
(`KExc`, one level): `ret = _forward_call(self->writer, close)` (:2425); on failure its
exception is taken out (`PyErr_GetRaisedException`, :2427), else the answer dropped (:2430);
then `ret = _forward_call(self->reader, close)` (:2432); if the writer failed,
`_PyErr_ChainExceptions1(exc)` (:2434) makes the writer's exception the `__context__` of the
reader's when the reader raised too (`PyException_SetContext`), or raises the writer's as it
is when the reader did not, and `Py_CLEAR(ret)` (:2435) drops the reader's answer; otherwise
the reader's answer or exception is returned (:2437). The scripted callees raise fresh
exceptions with no `__context__` of their own, and the writer's is no longer being raised
when the reader is called (taken out at :2427), so the reader's has none either unless
:2434 sets it. -/
def cPairCloseK (p : Pair) : Pair × Except KExc Val :=
  let (p1, a) := p.cfwd false "close" []
  let (p2, b) := p1.cfwd true "close" []
  (p2, match a, b with
    | .error ea, .error eb => .error { e := eb, ctx := some ea }
    | .error ea, .ok _ => .error { e := ea }
    | .ok _, .error eb => .error { e := eb }
    | .ok _, .ok v => .ok v)

/-- `bufferedrwpair_close` (bufferedio.c:2421-2438), `bufferedrwpair_isatty` (:2441-2453) and
`bufferedrwpair_closed_get` (:2456-2465), for every pair and every answer:

1. `close()` always calls `writer.close()` and then `reader.close()` (each through
   `_forward_call`, so a `NULL` side is its `ValueError` and the other is still closed); when
   both raise, the reader's exception propagates with the writer's as its `__context__`
   (`_PyErr_ChainExceptions1`, :2434); when only one raises, its exception propagates with no
   `__context__`; otherwise the reader's answer is returned (not `None`). `cPair`'s `close`,
   which the other statements use, is this with the context dropped;
2. `isatty()` asks the writer first and returns its answer unless it is the object `False`
   (an exception, `True`, `0` or `None` are returned as they are), and only then the reader;
3. the `closed` getter refuses a `NULL` writer with `RuntimeError('the BufferedRWPair object
   is being garbage-collected')`, else reads the writer's `closed` once and returns it as is.

Wrong functions that fail: closing only the writer when it raised (1, the log), letting the
writer's exception win (1), discarding the writer's exception when the reader raised too (1,
`ctx = some ea`), chaining the reader's under the writer's (1), returning `None` from close
(1, a reader answering 1), testing
the writer's answer for truth (2, `0` must be returned), the uninitialized `ValueError` for
a `NULL` writer in `closed` (3). -/
def CPairCloseIsattyClosed : Prop := ∀ p : Pair,
  (let (p1, a) := p.cfwd false "close" []
   let (p2, b) := p1.cfwd true "close" []
   cPairCloseK p = (p2, match a, b with
     | .error ea, .error eb => .error { e := eb, ctx := some ea }
     | .error ea, .ok _ => .error { e := ea, ctx := none }
     | .ok _, .error eb => .error { e := eb, ctx := none }
     | .ok _, .ok v => .ok v)) ∧
  (cPair p .close = ((cPairCloseK p).1, match (cPairCloseK p).2 with
     | .error k => .error k.e
     | .ok v => .ok v)) ∧
  (∀ r w, p.reader = some r → p.writer = some w →
    (cPair p .close).1.log = p.log ++ [(w, "close", []), (r, "close", [])]) ∧
  (let (p1, a) := p.cfwd false "isatty" []
   cPair p .isatty = if a = .ok (.bool false) then p1.cfwd true "isatty" [] else (p1, a)) ∧
  (p.writer = none →
    cPair p .closed = (p, .error (.named "RuntimeError" "the BufferedRWPair object is being garbage-collected"))) ∧
  (∀ w, p.writer = some w →
    cPair p .closed = ((p.call w "closed" []).1, (p.call w "closed" []).2.py))

theorem cPairCloseIsattyClosed_proven : CPairCloseIsattyClosed := by
  intro p
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [cPair, cPairCloseK]
    generalize p.cfwd false "close" [] = q1
    rcases q1 with ⟨p1, a⟩
    generalize p1.cfwd true "close" [] = q2
    rcases q2 with ⟨p2, b⟩
    rcases a with ea | va <;> rcases b with eb | vb <;> rfl
  · intro r w hr hw
    simp [cPair, Pair.cfwd, Pair.side, hw, hr, Pair.call]
  · simp only [cPair]
    generalize p.cfwd false "isatty" [] = q
    rcases q with ⟨p1, a⟩
    rcases a with e | v
    · simp
    · rcases v with (_ | _ | ⟨_ | _⟩ | _ | _) | _ <;> simp [Val.bool]
  · intro hw
    simp [cPair, hw]
  · intro w hw
    simp [cPair, hw]

/-- What the C constructor does, from the answers its calls get: `a1` of
`reader.readable()`, `b1` of `writer.writable()`, `a2` of the reader's second `readable()`
(inside `BufferedReader.__init__`) and `b2` of the writer's second `writable()`; the sizes are
checked inside each constructor. The number of calls made (the constructors' `tell()` calls
included) and the result. -/
def cInitOutcome (alloc : Nat) (size : Int) (a1 b1 a2 b2 : PAns) : Nat × Py Val :=
  match a1 with
  | .raise c m => (1, .error (.named c m))
  | .val v =>
  if v ≠ .bool true then (1, .error (unsupportedOp "File or stream is not readable.")) else
  match b1 with
  | .raise c m => (2, .error (.named c m))
  | .val v =>
  if v ≠ .bool true then (2, .error (unsupportedOp "File or stream is not writable.")) else
  match a2 with
  | .raise c m => (3, .error (.named c m))
  | .val v =>
  if v ≠ .bool true then (3, .error (unsupportedOp "File or stream is not readable.")) else
  if size ≤ 0 then (3, .error (.valueError "buffer size must be strictly positive")) else
  if size ≥ alloc then (3, .error memoryError) else
  match b2 with
  | .raise c m => (5, .error (.named c m))
  | .val v =>
  if v ≠ .bool true then (5, .error (unsupportedOp "File or stream is not writable.")) else
  (6, .ok .none)

/-- `_io_BufferedRWPair___init___impl` (bufferedio.c:2274-2301), for every pair, size and
answers: a `buffer_size` outside `Py_ssize_t` raises the converter's `OverflowError` with no
call; otherwise the calls `reader.readable()`, `writer.writable()`, then
`BufferedReader(reader, size)` (`reader.readable()` again, the size checks, `reader.tell()`)
and `BufferedWriter(writer, size)` (`writer.writable()`, `writer.tell()`) are made in that order
up to the first failure: an exception propagates, an inquiry answer other than the object
`True` (a truthy `1` included) raises `UnsupportedOperation('File or stream is not readable.')`
(or `writable`), a size `<= 0` `ValueError('buffer size must be strictly positive')`, an
allocation failure `MemoryError`. The result is `None` when all succeed. When
`BufferedWriter(...)` fails, dropping the new reader finalizes it: the calls `finCalls` makes on
the raw reader (`closed`, and unless that raised or was truthy `closed`, `flush`, `close`),
answered by the raw reader's script after its first three answers; their exceptions are
unraisable and change nothing else. `self->reader` is the
new reader after success, `NULL` when `BufferedReader(...)` or `BufferedWriter(...)` failed, and
unchanged when an earlier check failed; `self->writer` is the new writer after success, `NULL`
when `BufferedWriter(...)` failed, otherwise unchanged.

Wrong functions that fail: a truthiness test of `readable()` (`1` must be refused), keeping the
reader when the writer's constructor fails, keeping the old reader when the reader's
constructor fails, the `_pyio` `OSError('"reader" argument must be readable.')`. -/
def CPairInit : Prop := ∀ (alloc : Nat) (p : Pair) (size : Int),
  let dflt : PAns := .val .none
  let sR := p.script .rawR
  let sW := p.script .rawW
  let o := cInitOutcome alloc size (sR.headD dflt) (sW.headD dflt) ((sR.drop 1).headD dflt)
    ((sW.drop 1).headD dflt)
  let calls : List (Ref × String × List Arg) := [(.rawR, "readable", []), (.rawW, "writable", []),
    (.rawR, "readable", []), (.rawR, "tell", []), (.rawW, "writable", []), (.rawW, "tell", [])]
  let q := (cPairInit alloc p size).1
  (¬InSsize size → cPairInit alloc p size = (p, .error (.overflowError "Python int too large to convert to C ssize_t"))) ∧
  (InSsize size →
    (cPairInit alloc p size).2 = o.2 ∧
    q.log = p.log ++ calls.take o.1 ++ (if o.1 = 5 then finCalls sR.tail.tail.tail else []) ∧
    q.reader = (if o.1 ≤ 2 then p.reader else if o.2.toBool then some (.obj p.made) else none) ∧
    q.writer = (if o.1 = 5 then none else if o.2.toBool then some (.obj (p.made + 1)) else p.writer) ∧
    q.made = p.made + (if o.1 ≥ 5 then 1 else 0) + (if o.2.toBool then 1 else 0))

theorem cPairInit_proven : CPairInit := by
  intro alloc p size
  refine ⟨fun h => by simp [cPairInit, argSsize, h], fun hs => ?_⟩
  rcases p with ⟨ans, log, rd, wr, made⟩
  have e2 : (Ref.rawW == Ref.rawR) = false := by decide
  have e3 : (Ref.rawR == Ref.rawW) = false := by decide
  have e4 : (Ref.rawR == Ref.rawR) = true := by decide
  have e5 : (Ref.rawW == Ref.rawW) = true := by decide
  simp only [cPairInit, argSsize, hs, ite_true, Pair.cConstruct, Pair.call, Pair.script, List.lookup,
    Ref.rawW_beq_rawR, Ref.rawR_beq_rawW, Ref.rawR_beq_rawR, Ref.rawW_beq_rawW, Option.getD_some, List.drop_one, Bool.true_eq_false, ite_false, Bool.false_eq_true]
  generalize (List.lookup Ref.rawR ans).getD [] = sR
  generalize (List.lookup Ref.rawW ans).getD [] = sW
  cases hA1 : sR.headD (.val .none) with
  | raise c m => simp [cInitOutcome, Except.toBool, Ref.rawW_beq_rawR, Ref.rawR_beq_rawW, Ref.rawR_beq_rawR, Ref.rawW_beq_rawW, hA1]
  | val v1 =>
    by_cases h1 : v1 = .bool true
    · subst h1
      cases hB1 : sW.headD (.val .none) with
      | raise c m => simp [cInitOutcome, Except.toBool, Ref.rawW_beq_rawR, Ref.rawR_beq_rawW, Ref.rawR_beq_rawR, Ref.rawW_beq_rawW, hA1, hB1]
      | val w1 =>
        by_cases h2 : w1 = .bool true
        · subst h2
          cases hA2 : sR.tail.headD (.val .none) with
          | raise c m => simp_all [cInitOutcome, Except.toBool, Ref.rawW_beq_rawR, Ref.rawR_beq_rawW, Ref.rawR_beq_rawR, Ref.rawW_beq_rawW, hA1, hB1, hA2, List.lookup]
          | val v2 =>
            by_cases h3 : v2 = .bool true
            · subst h3
              by_cases h4 : size ≤ 0
              · simp only [cInitOutcome, h4, ite_true]
                simp_all [cInitOutcome, Except.toBool, Ref.rawW_beq_rawR, Ref.rawR_beq_rawW, Ref.rawR_beq_rawR, Ref.rawW_beq_rawW, hA1, hB1, hA2, h4, List.lookup]
              · by_cases h5 : size ≥ (alloc : Int)
                · simp only [cInitOutcome, h4, h5, ite_true, ite_false]
                  simp_all [cInitOutcome, Except.toBool, Ref.rawW_beq_rawR, Ref.rawR_beq_rawW, Ref.rawR_beq_rawR, Ref.rawW_beq_rawW, hA1, hB1, hA2, h4, h5, List.lookup]
                · simp only [cInitOutcome, h4, h5, ite_false, Ref.rawW_beq_rawR, Ref.rawR_beq_rawW, Ref.rawR_beq_rawR, Ref.rawW_beq_rawW, List.lookup, Option.getD_some]
                  have hF := fun q : Pair => (Pair.finalizeReader_spec q)
                  simp only [Pair.script, List.lookup, Ref.rawR_beq_rawR, Ref.rawW_beq_rawR, Option.getD_some] at hF
                  cases hB2 : sW.tail.headD (.val .none) with
                  | raise c m =>
                    simp_all (config := {decide := true}) [cInitOutcome, Except.toBool, Ref.rawW_beq_rawR, Ref.rawR_beq_rawW, Ref.rawR_beq_rawR, Ref.rawW_beq_rawW, hA1, hB1, hA2, hB2, h4, h5, List.lookup]
                  | val w2 =>
                    by_cases h6 : w2 = .bool true
                    · subst h6
                      simp_all (config := {decide := true}) [cInitOutcome, Except.toBool, Ref.rawW_beq_rawR, Ref.rawR_beq_rawW, Ref.rawR_beq_rawR, Ref.rawW_beq_rawW, hA1, hB1, hA2, hB2, h4, h5, List.lookup]
                    · simp_all (config := {decide := true}) [cInitOutcome, Except.toBool, Ref.rawW_beq_rawR, Ref.rawR_beq_rawW, Ref.rawR_beq_rawR, Ref.rawW_beq_rawW, hA1, hB1, hA2, hB2, h4, h5, h6, List.lookup]
            · simp_all [cInitOutcome, Except.toBool, Ref.rawW_beq_rawR, Ref.rawR_beq_rawW, Ref.rawR_beq_rawR, Ref.rawW_beq_rawW, hA1, hB1, hA2, h3, List.lookup]
        · simp [cInitOutcome, Except.toBool, Ref.rawW_beq_rawR, Ref.rawR_beq_rawW, Ref.rawR_beq_rawR, Ref.rawW_beq_rawW, hA1, hB1, h2]
    · simp [cInitOutcome, Except.toBool, Ref.rawW_beq_rawR, Ref.rawR_beq_rawW, Ref.rawR_beq_rawR, Ref.rawW_beq_rawW, hA1, h1]

/-! ## Against `_pyio.BufferedRWPair` -/

/-- The forwarders of the twins agree, narrowed to where they can: with both sides set, every
forwarder other than `read(None)`, and `closed`, give the same state and answer in C and
`_pyio`; `read(None)` makes the same call on the same object, answered alike, except that C
passes `None` where `_pyio` passes `-1`; with the side unset both raise with nothing changed
(C `ValueError('I/O operation on uninitialized object')`, `RuntimeError` for `closed`;
`_pyio` the `AttributeError` of the missing attribute). `close()` makes the same calls in both
and raises the same exception, but on success C returns what `reader.close()` returned and
`_pyio` `None`. (`isatty` is refuted in `pyio-bufferedrwpair-isatty-twins`, `__init__` in
`pyio-bufferedrwpair-init-twins`.) -/
def RWPairTwinsNarrow : Prop := ∀ (p : Pair) (r w : Ref), p.reader = some r → p.writer = some w →
  (∀ o : POp, o ∈ [POp.readable, .writable, .flush, .closed] ∨ (∃ n : Int, o = .read (some n)) ∨
    (∃ b, o = .readinto b) ∨ (∃ b, o = .readinto1 b) ∨ (∃ n, o = .peek n) ∨ (∃ n, o = .read1 n) ∨
    (∃ b, o = .write b) → cPair p o = pyPair p o) ∧
  (cPair p (.read none)).2 = (pyPair p (.read none)).2 ∧
  (cPair p (.read none)).1 = { (pyPair p (.read none)).1 with log := p.log ++ [(r, "read", [.v .none])] } ∧
  (cPair p .close).1 = (pyPair p .close).1 ∧
  (∀ e, (cPair p .close).2 = .error e ↔ (pyPair p .close).2 = .error e) ∧
  ((pyPair p .close).2.toBool → (pyPair p .close).2 = .ok .none)

theorem rwPairTwinsNarrow_proven : RWPairTwinsNarrow := by
  intro p r w hr hw
  have h1 : (p.call w "close" []).1.reader = some r := by rw [Pair.call_reader]; exact hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o ho
    rcases ho with ho | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;>
        simp [cPair, pyPair, Pair.cfwd, Pair.fwd, Pair.side, hr, hw]
    all_goals simp [cPair, pyPair, Pair.cfwd, Pair.fwd, Pair.side, hr, hw]
  · simp [cPair, pyPair, Pair.cfwd, Pair.fwd, Pair.side, hr, Pair.call]
  · simp [cPair, pyPair, Pair.cfwd, Pair.fwd, Pair.side, hr, Pair.call]
  · simp [cPair, pyPair, Pair.cfwd, Pair.fwd, Pair.side, hw, h1]
  · intro e
    simp only [cPair, pyPair, Pair.cfwd, Pair.fwd, Pair.side, hw, h1, Bool.false_eq_true, ite_false, ite_true]
    generalize ((p.call w "close" []).1.call r "close" []).2.py = b
    generalize (p.call w "close" []).2.py = a
    rcases b with eb | vb <;> rcases a with ea | va <;> simp
  · simp only [pyPair]
    generalize (p.fwd false "close" []) = q1
    rcases q1 with ⟨p1, a⟩
    generalize (p1.fwd true "close" []) = q2
    rcases q2 with ⟨p2, b⟩
    rcases b with eb | vb <;> rcases a with ea | va <;> simp [Except.toBool]

/-- `_pyio.BufferedReader(raw, size)` (`rd = true`, Lib/_pyio.py:1049-1060) or
`_pyio.BufferedWriter(raw, size)` (:1247-1256), as the raw stream sees it: `if not
raw.readable():` (resp. `writable()`, :1052-1053, :1248-1249) raises `OSError('"raw" argument
must be readable.')` (or `writable`) on a falsy answer, its exception propagating;
`_BufferedIOMixin.__init__` stores `raw` (:774-775, no call); `buffer_size <= 0` raises
`ValueError("invalid buffer size")` (:1056-1057, :1252-1253); the rest (`_reset_read_buf`, a
`bytearray()`, a `Lock()`) makes no call. Then the new object, `obj made`. Scope: the
finalization of an object whose `__init__` raised after storing `raw` (the size check) runs
only once the exception is freed, after the constructor's caller has seen it, and is not
modelled. -/
def Pair.pyConstruct (p : Pair) (raw : Ref) (rd : Bool) (size : Int) : Pair × Py Ref :=
  let (p, a) := p.call raw (if rd then "readable" else "writable") []
  match a with
  | .raise c m => (p, .error (.named c m))
  | .val v =>
  if !v.truthy then
    (p, .error (osError (if rd then "\"raw\" argument must be readable." else "\"raw\" argument must be writable.")))
  else if size ≤ 0 then (p, .error (.valueError "invalid buffer size"))
  else ({ p with made := p.made + 1 }, .ok (.obj p.made))

/-- `_pyio.BufferedRWPair.__init__(reader, writer, buffer_size)` (Lib/_pyio.py:1359-1371)
with the real `_pyio` constructors (`Pair.pyConstruct`), where `pyPairInit` takes any
constructor call (the difftest's stand-ins, `rwpair_init`). -/
def pyPairInitReal (p : Pair) (size : Int) : Pair × Py Val :=
  -- :1364-1365
  let (p, a) := p.call .rawR "readable" []
  match a with
  | .raise c m => (p, .error (.named c m))
  | .val v =>
  if !v.truthy then (p, .error (osError "\"reader\" argument must be readable.")) else
  -- :1367-1368
  let (p, a) := p.call .rawW "writable" []
  match a with
  | .raise c m => (p, .error (.named c m))
  | .val v =>
  if !v.truthy then (p, .error (osError "\"writer\" argument must be writable.")) else
  -- :1370 `self.reader = BufferedReader(reader, buffer_size)`
  let (p, r) := p.pyConstruct .rawR true size
  match r with
  | .error e => (p, .error e)
  | .ok o =>
  let p := { p with reader := some o }
  -- :1371 `self.writer = BufferedWriter(writer, buffer_size)`
  let (p, w) := p.pyConstruct .rawW false size
  match w with
  | .error e => (p, .error e)
  | .ok o => ({ p with writer := some o }, .ok .none)

/-- The constructors of the twins accept the same objects: for every pair (every answer of
the raw reader's and writer's methods) and size, `io.BufferedRWPair.__init__` succeeds exactly
when `_pyio.BufferedRWPair.__init__` (with `_pyio`'s own `BufferedReader`/`BufferedWriter`)
does. Refuted: C accepts only the object `True` from `readable()`/`writable()`
(`_PyIOBase_check_readable`, Modules/_io/iobase.c:452, called at bufferedio.c:2279 and again
inside `BufferedReader.__init__`, :1600), `_pyio` any truthy answer (Lib/_pyio.py:1364, and
:1052 in its `BufferedReader`). -/
def RWPairInitTwins : Prop := ∀ (p : Pair) (size : Int),
  (cPairInit testAllocLimit p size).2.toBool = (pyPairInitReal p size).2.toBool

/-- The counterexample: a raw reader whose `readable()` answers `1` every time it is asked
(twice in each twin: once by the pair, once by the reader's constructor), a raw writer whose
`writable()` answers `True` every time, buffer size 8. -/
def oneReaderPair : Pair :=
  ⟨[(.rawR, [PAns.val (Val.int 1), PAns.val (Val.int 1)]),
    (.rawW, [PAns.val (Val.bool true), PAns.val (Val.bool true)])], [], none, none, 0⟩

/-- C refuses it at the pair's own check, `_pyio` accepts it after both constructors ran. -/
theorem oneReaderPair_outcomes :
    cPairInit testAllocLimit oneReaderPair 8 =
      ({ oneReaderPair with log := [(.rawR, "readable", [])],
                            ans := [(.rawR, [PAns.val (Val.int 1)])] ++ oneReaderPair.ans },
       .error (unsupportedOp "File or stream is not readable.")) ∧
    (pyPairInitReal oneReaderPair 8).2 = .ok .none ∧
    (pyPairInitReal oneReaderPair 8).1.log =
      [(.rawR, "readable", []), (.rawW, "writable", []), (.rawR, "readable", []), (.rawW, "writable", [])] := by
  exact ⟨rfl, rfl, rfl⟩

theorem rwPairInitTwins_refuted : ¬RWPairInitTwins := by
  intro h
  exact absurd (h oneReaderPair 8) (by decide +kernel)

end PyLean.PyIO
