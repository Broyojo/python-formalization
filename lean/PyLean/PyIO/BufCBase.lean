import PyLean.PyIO.Base
import PyLean.PyIO.BufOps
import PyLean.PyIO.BufChecks

/-!
`_io._BufferedIOBase` (`Modules/_io/bufferedio.c:51-220`, 3.15.2): `readinto`/`readinto1`
over `_bufferediobase_readinto_generic`, and the stubs `detach`, `read`, `read1`, `write`
through `bufferediobase_unsupported`, against `_pyio.BufferedIOBase` (`Lib/_pyio.py:676-760`).

The object is a user subclass whose `read`/`read1` answer from a script (`UObj`,
`PyIO/Base.lean`): bytes of any length, `None`, an int, or an exception. `BC.step` is the
C body, `BP.step` the `_pyio` one. The stubs' clinic converters are those of the
`BufferedWriter` model (`BC2.stepOp`), which inherits `read`/`read1` from
`_BufferedIOBase` (clinic/bufferedio.c.h:162-165, :217-220).
-/

namespace PyLean.PyIO

open PyLean

set_option linter.unusedSimpArgs false

/-- The scripted answer of the next `read`/`read1` call and the rest of the script. -/
def nextRead (u : UObj) : Ret × List Ret :=
  match u.reads with
  | [] => (.bytes [], [])
  | r :: rs => (r, rs)

/-- `_bufferediobase_readinto_generic` (bufferedio.c:51-83) through
`_io__BufferedIOBase_readinto_impl` (:93-97, `readinto1 = 0`) and `readinto1_impl`
(:107-111, `readinto1 = 1`), with `b` a bytearray of `n` bytes `0xff`:

1. exactly one call `self.read(n)` (resp. `self.read1(n)`), through the object's own
   method (an override), logged with `n = buffer->len`; its exception propagates; an
   answer that is not `bytes` (`None`, an int) raises `TypeError('read() should return
   bytes')`; bytes longer than `n` raise `ValueError('read() returned too much data: <n>
   bytes requested, <len> returned')` with `b` untouched; otherwise they are copied to the
   front of `b`, the rest of `b` untouched, and their length is returned. The result is
   `[count, contents of b]`.
2. Twin (`_pyio.BufferedIOBase._readinto`, :716-740): for every object, size and flag
   both make the same call and leave the same object; they return the same result when
   the call raises or answers bytes that fit; otherwise both raise, with an exception of
   the same class (`TypeError` for `None` or an int, `ValueError` for bytes too long)
   whose message differs.

Wrong functions that fail: calling `read` for `readinto1` (1, the logged call); copying
the first `n` bytes of a longer answer (1, must raise); returning `n` instead of the
length (1); accepting `None` as 0 (1, 2: `_pyio` raises too). -/
def CBReadintoSpec : Prop := ∀ (u : UObj) (n : Nat) (one : Bool),
  let op : UOp := if one then .bReadinto1 n else .bReadinto n
  let u' := { u with log := u.log ++ [if one then Call.read1 n else Call.read n], reads := (nextRead u).2 }
  BC.step u op =
    (u', match (nextRead u).1 with
      | .raise c m => .error (excOf c m)
      | .bytes d =>
        if d.length ≤ n then .ok (.list [.int d.length, .bytes (d ++ List.replicate (n - d.length) 255)])
        else .error (.valueError s!"read() returned too much data: {n} bytes requested, {d.length} returned")
      | .none => .error (.typeError "read() should return bytes")
      | .int _ => .error (.typeError "read() should return bytes")) ∧
  (BC.step u op).1 = (BP.step u op).1 ∧
  ((∃ c m, (nextRead u).1 = .raise c m) ∨ (∃ d, (nextRead u).1 = .bytes d ∧ d.length ≤ n) →
    (BC.step u op).2 = (BP.step u op).2) ∧
  (∀ e, (BC.step u op).2 = .error e → ∃ e', (BP.step u op).2 = .error e' ∧ e'.className = e.className) ∧
  (∀ e, (BP.step u op).2 = .error e → ∃ e', (BC.step u op).2 = .error e' ∧ e'.className = e.className)

theorem cBReadintoSpec_proven : CBReadintoSpec := by
  intro u n one
  cases one <;> rcases hr : u.reads with _ | ⟨r, rs⟩ <;>
    simp only [nextRead, hr, BC.step, BP.step, BC.bReadinto, BP.bReadinto, UObj.callRead, UObj.callRead1,
      Bool.false_eq_true, ↓reduceIte] <;>
    first
    | (simp; done)
    | (cases r <;> simp [excOf, PyExc.className] <;> (try split) <;> simp_all [PyExc.className] <;> omega)

/-- The stubs: `_io__BufferedIOBase_detach_impl` (bufferedio.c:133-138), `read_impl`
(:166-172), `read1_impl` (:189-195) and `write_impl` (:214-220), each
`bufferediobase_unsupported(state, name)` (:114-118):

1. for every object they raise `UnsupportedOperation(name)` (`read`, `read1`, `write`,
   `detach`) and change nothing; `_pyio`'s (:676-700, :742-760) raise the same class with
   the message `'<class name>.<name>() not supported'` and change nothing either;
2. the unused `size` of `read`/`read1` still goes through its clinic converter first
   (`PyLong_AsInt`, clinic/bufferedio.c.h:162-165, :217-220): on a `BufferedWriter`, which
   inherits both, `read(None)` raises `TypeError("'NoneType' object cannot be interpreted as
   an integer")`, an int outside C `int` raises `OverflowError('Python int too large to
   convert to C int')`, and any other int the stub's `UnsupportedOperation`; nothing
   touches the stream.

Wrong functions that fail: raising `NotImplementedError` (1); the `_pyio` message (1);
skipping the converter (2: `read(2**31)` must overflow); refusing `read(-5)` (2). -/
def CBStubsSpec : Prop :=
  (∀ u : UObj, ∀ p ∈ [(UOp.bRead, "read"), (UOp.bRead1, "read1"), (UOp.bWrite, "write"), (UOp.bDetach, "detach")],
    BC.step u p.1 = (u, .error (unsupportedOp p.2)) ∧
    BP.step u p.1 = (u, .error (unsupportedOp s!"{u.name}.{p.2}() not supported"))) ∧
  (∀ (R : CH) (s : BufS) (v : Int), s.readable = false →
    BC2.stepOp (.read1 v) R s =
      (s, .error (if InCInt v then unsupportedOp "read1" else .overflowError "Python int too large to convert to C int")) ∧
    BC2.stepOp (.read (some v)) R s =
      (s, .error (if InCInt v then unsupportedOp "read" else .overflowError "Python int too large to convert to C int")) ∧
    BC2.stepOp (.read none) R s =
      (s, .error (.typeError "'NoneType' object cannot be interpreted as an integer")))

theorem cBStubsSpec_proven : CBStubsSpec := by
  constructor
  · intro u p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp [BC.step, BP.step, BP.unsupported, pyUnsupported, unsupportedOp, unsup, String.append_assoc]
  · intro R s v hr
    refine ⟨?_, ?_, ?_⟩ <;>
      by_cases h : InCInt v <;>
      simp [BC2.stepOp, BC2.wrapArg, argCInt, BC2.bufferediobaseUnsupported, BC2.bind_def, BC2.get,
        BC2.thr, hr, h]

end PyLean.PyIO
