import PyLean.PyIO.StringStateSim

/-!
Properties of `io.StringIO`'s two representations (`PyIO/StringState.lean`):
the accumulating `PyUnicodeWriter` and the realized `Py_UCS4` buffer.
-/

namespace PyLean.PyIO

open PyLean

namespace SX

open SL

/-- **The representation is invisible.** For every class (`io.StringIO` itself or a
subclass) and every sequence of `__init__`, `read`, `readline`, `write`, `seek`, `tell`,
`truncate`, `getvalue`, `close`, `__next__`, `closed`, `line_buffering` and `newlines`
on an object made by `__new__`, the C object returns what the list specification `SL`
returns: a list of code points with a position, where `readline` cuts at
`SL.lineLen` and `close` drops the text, with no buffer, capacity or writer.
The `readline` argument is any object (`SArg`): `None`, an `int`, an object with no
`__index__`, or one whose `__index__` first runs `__init__`, `read`, `write`, `seek` or
`close` on the same stream and then returns an `int`, raises or returns a non-`int`;
`SL.sizeArg` converts it (hook first) before the `ok`/`closed` checks.

Hypotheses: no allocation fails (`noFail`; the failing case is
`NoUndefinedRead`), and every step, each `__index__` action included, stays below
`2 ^ 53` code points (`SL.Fits`, `SL.HookFits`):
`resize_buffer` compares in `double` (stringio.c:105), exact only below that bound,
and such a buffer needs 32 PiB. -/
def StateInvisible : Prop :=
  ∀ exact ops, SL.Fits (SL.L.new exact) ops →
    run noFail exact ops = .ok (SL.runOps (SL.L.new exact) ops)

theorem stateInvisible_proven : StateInvisible := by
  intro exact ops hf
  obtain ⟨x, hx, hc⟩ := new_coh exact
  unfold run
  rw [hx]
  exact congrArg Except.ok (runOps_sim ops x _ hc hf)

/-- The `readline` argument is converted (clinic/stringio.c.h:126) before
`CHECK_INITIALIZED`/`CHECK_CLOSED` (stringio.c:402-403), and `__index__`'s effects on
the stream are seen by the body. Each conjunct is a run on CPython 3.15.2
(`StringIO(...)` is `__new__` then `__init__`) that rejects one wrong function:
1. a closed stream and `readline(2.5)`: the converter's TypeError, not the closed-file
   ValueError (rejects checking `closed` before converting);
2. an uninitialized object whose `__index__` calls `__init__('hi\nx')`: the new line
   (rejects `CHECK_INITIALIZED` before converting);
3. `__index__` seeks to 2, then raises: `ValueError('boom')` propagates, and the seek
   stays (rejects swallowing the error, and undoing the hook);
4. `__index__` writes `'ZZ\n'` over `'a\nb\n'` at 0: the line read is `'\n'` from the
   new text at the new position (rejects ignoring the mutation);
5. `__index__` closes the stream: the closed-file ValueError (rejects checking before
   converting);
6. `__index__` returns a `str`: `_PyNumber_Index`'s TypeError naming `Idx` and `str`;
   and an `__index__` result of `2 ** 63`: OverflowError naming `Idx` (rejects clamping,
   and the `'int'` message). -/
theorem readline_size_witnesses :
    run noFail true [.init (some [97, 10]) none, .close, .readline (.noIndex "float")] =
      .ok [.ok .none, .ok .none, .error (.typeError "argument should be integer or None, not 'float'")] ∧
    run noFail true [.readline (.index [.init (some [104, 105, 10, 120]) none] (.val (-1)))] =
      .ok [.ok (.str [104, 105, 10])] ∧
    run noFail true [.init (some [97, 10, 98, 10]) none, .readline (.index [.seek 2] .raise),
      .readline .none] = .ok [.ok .none, .error (.valueError "boom"), .ok (.str [98, 10])] ∧
    run noFail true [.init (some [97, 10, 98, 10]) none,
      .readline (.index [.write [90, 90, 10]] (.val (-1)))] = .ok [.ok .none, .ok (.str [10])] ∧
    run noFail true [.init (some [97, 10, 98, 10]) none, .readline (.index [.close] (.val (-1)))] =
      .ok [.ok .none, .error (.valueError "I/O operation on closed file")] ∧
    run noFail true [.init (some [97, 10]) none, .readline (.index [] (.nonInt "str")),
      .readline (.index [] (.val (2 ^ 63)))] =
      .ok [.ok .none, .error (.typeError "Idx.__index__() must return an int, not str"),
        .error (.overflowError "cannot fit 'Idx' into an index-sized integer")] := by
  decide +kernel

/-- **No read of unwritten memory.** For every allocation outcome, no operation
reads buffer cells the object never wrote (`undefinedRead`) or dereferences a NULL
writer (`nullWriter`): after a `MemoryError`, the object still holds its text or
refuses. -/
def NoUndefinedRead : Prop :=
  ∀ (A : Alloc) exact ops rs, run A exact ops = .ok rs →
    ∀ r ∈ rs, r ≠ .error undefinedRead ∧ r ≠ .error nullWriter

/-- Only buffers above 40 bytes fail. -/
def failBuf : Alloc := fun r => match r with
  | .buf b => decide (b > 40)
  | _ => false

/-- `realize` (stringio.c:155-185) sets `STATE_REALIZED` (:163) before
`PyUnicodeWriter_Finish` (:165) and `resize_buffer` (:174); when `resize_buffer` fails
it returns -1 (:176) with `string_size` still 10 and the buffer never filled. The next
`readline` finds the state realized (:160) and scans 10 cells of it. -/
theorem realize_overread :
    run failBuf true [.init none (some [10]), .write [97, 98, 99, 100, 101, 102, 103, 104, 105, 106],
      .seek 0 0, .readline .none, .readline .none] =
    .ok [.ok .none, .ok (.int 10), .ok (.int 0), .error memoryError, .error undefinedRead] := by
  decide +kernel

theorem noUndefinedRead_refuted : ¬ NoUndefinedRead := by
  intro h
  have := h failBuf true _ _ realize_overread (.error undefinedRead) (by simp)
  exact this.1 rfl

/-- Only writer appends of 5 or more code points fail. -/
def failW : Alloc := fun r => match r with
  | .wWrite n => decide (n ≥ 5)
  | _ => false

/-- `make_intermediate` (stringio.c:133-152) is `getvalue` while accumulating: it
finishes the writer and sets `STATE_REALIZED` (:135-137), and when the append to the
new writer fails (:146-148) it returns NULL in that state, with `string_size` 5 and the
buffer never filled. The next `getvalue` copies 5 cells of it (:294-295). -/
theorem intermediate_overread :
    run failW true [.init none (some [10]), .write [97, 98], .write [99, 100, 101], .getvalue, .getvalue] =
    .ok [.ok .none, .ok (.int 2), .ok (.int 3), .error memoryError, .error undefinedRead] := by
  decide +kernel

theorem noUndefinedRead_refuted' : ¬ NoUndefinedRead := by
  intro h
  have := h failW true _ _ intermediate_overread (.error undefinedRead) (by simp)
  exact this.1 rfl

end SX

end PyLean.PyIO
