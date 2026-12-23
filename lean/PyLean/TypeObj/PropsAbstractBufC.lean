import PyLean.TypeObj.AbstractBufC
import PyLean.TypeObj.PropsAbstractBuf

/-!
Properties of the `Py_buffer` C API and the sequence slice functions of `Objects/abstract.c`
(`AbstractBufC.lean`).

Every statement quantifies over the slot functions of the type (fallible, stateful), the flags
as any C `int`, and the `Py_buffer` fields. The hypotheses are the documented preconditions of
the buffer protocol (`Doc/c-api/buffer.rst`): `strides`, `suboffsets` and `indices` have `ndim`
entries.
-/

namespace PyLean.TypeObj.BufC

open PyLean

/-! ## `PyBuffer_FillInfo` -/

theorem hasFlags_strides_nd (f : Int) (h : hasFlags f bufSTRIDES = true) : hasFlags f bufND = true := by
  unfold hasFlags bufSTRIDES bufND at *
  have h' : (f % 2 ^ 32).toNat &&& 0x0018 = 0x0018 := by simpa using h
  have : (f % 2 ^ 32).toNat &&& 0x0008 = ((f % 2 ^ 32).toNat &&& 0x0018) &&& 0x0008 := by
    rw [Nat.and_assoc, show (0x0018 : Nat) &&& 0x0008 = 0x0008 by decide]
  rw [this, h']
  decide

/-- The view `PyBuffer_FillInfo` writes, `Objects/abstract.c:796-812`. -/
def filled (obj : Option Nat) (buf len readonly flags : Int) : View :=
  { obj := obj, buf := buf, len := len, readonly := readonly, itemsize := 1,
    format := if hasFlags flags bufFORMAT then some [66] else none, ndim := 1,
    shape := if hasFlags flags bufND then .lenField else .null,
    strides := if hasFlags flags bufSTRIDES then .itemsizeField else .null,
    suboffsets := .null, internal := none }

/-- **`PyBuffer_FillInfo`, every outcome.** A `NULL` view is the `BufferError` whatever the
flags; `PyBUF_READ` and `PyBUF_WRITE` (exactly those values) are the `SystemError` of
`PyErr_BadInternalCall`; a request with the `PyBUF_WRITABLE` bit and `readonly` exactly `1` is
the `BufferError` `Object is not writable.` (so `readonly = 2` is granted a writable view);
otherwise the view holds `obj`, `buf`, `len`, `readonly`, `itemsize = 1`, `ndim = 1`, the format
`"B"` iff `PyBUF_FORMAT`, `shape = &view->len` iff `PyBUF_ND`, `strides = &view->itemsize` iff
`PyBUF_STRIDES`, and no suboffsets. The view so filled is contiguous in every order (its `shape`
and `strides` describe `len` bytes in one dimension).
`Objects/abstract.c:774-814`. -/
def FillInfoExact : Prop :=
  ∀ (v0 : View) (obj : Option Nat) (buf len ro flags : Int),
    fillInfo none obj buf len ro flags =
      .error (bufferError "PyBuffer_FillInfo: view==NULL argument is obsolete") ∧
    ((flags = bufREAD ∨ flags = bufWRITE) →
      fillInfo (some v0) obj buf len ro flags = .error (badInternalCall 785)) ∧
    (flags ≠ bufREAD → flags ≠ bufWRITE → flags ≠ 0 → hasFlags flags bufWRITABLE = true →
      ro = 1 → fillInfo (some v0) obj buf len ro flags = .error (bufferError "Object is not writable.")) ∧
    ((flags = 0 ∨ (flags ≠ bufREAD ∧ flags ≠ bufWRITE ∧
        ¬(hasFlags flags bufWRITABLE = true ∧ ro = 1))) →
      fillInfo (some v0) obj buf len ro flags = .ok (filled obj buf len ro flags) ∧
      isContiguous (filled obj buf len ro flags).toBufView 'C' = true ∧
      isContiguous (filled obj buf len ro flags).toBufView 'F' = true ∧
      isContiguous (filled obj buf len ro flags).toBufView 'A' = true)

theorem filled_contig (obj : Option Nat) (buf len ro flags : Int) :
    isContiguous (filled obj buf len ro flags).toBufView 'C' = true ∧
    isContiguous (filled obj buf len ro flags).toBufView 'F' = true ∧
    isContiguous (filled obj buf len ro flags).toBufView 'A' = true := by
  have hC : isCContiguous (filled obj buf len ro flags).toBufView = true := by
    unfold isCContiguous
    by_cases hs : hasFlags flags bufSTRIDES = true
    · have hn := hasFlags_strides_nd flags hs
      simp [filled, View.toBufView, View.read, hs, hn, stridesMatch]
    · simp [filled, View.toBufView, View.read, hs]
  have hF : isFortranContiguous (filled obj buf len ro flags).toBufView = true := by
    unfold isFortranContiguous
    by_cases hs : hasFlags flags bufSTRIDES = true
    · have hn := hasFlags_strides_nd flags hs
      simp [filled, View.toBufView, View.read, hs, hn, stridesMatch]
    · simp [filled, View.toBufView, View.read, hs]
  have hsub : (filled obj buf len ro flags).toBufView.hasSuboffsets = false := by
    simp [filled, View.toBufView]
  refine ⟨?_, ?_, ?_⟩ <;> simp [isContiguous, hsub, hC, hF]

theorem fillInfoExact_proven : FillInfoExact := by
  intro v0 obj buf len ro flags
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rintro (h | h) <;> subst h <;> simp [fillInfo, bufREAD, bufWRITE, bufSIMPLE]
  · intro h1 h2 h0 hw hr
    simp [fillInfo, bufSIMPLE, h0, h1, h2, hw, hr]
  · intro h
    refine ⟨?_, filled_contig obj buf len ro flags⟩
    rcases h with h | ⟨h1, h2, h3⟩
    · subst h; simp [fillInfo, filled, bufSIMPLE]
    · by_cases h0 : flags = 0
      · subst h0; simp [fillInfo, filled, bufSIMPLE]
      · have h3' : ¬(hasFlags flags bufWRITABLE = true ∧ ro = 1) := h3
        by_cases hw : hasFlags flags bufWRITABLE = true
        · have hr : ro ≠ 1 := fun hr => h3' ⟨hw, hr⟩
          simp [fillInfo, filled, bufSIMPLE, h0, h1, h2, hw, hr]
        · simp [fillInfo, filled, bufSIMPLE, h0, h1, h2, hw]

/-! ## `PyObject_GetBuffer` -/

/-- **`PyObject_GetBuffer`, every outcome**, for any type's buffer slots and state:
`PyBUF_READ` and `PyBUF_WRITE` are the `SystemError` before the type is looked at (a `str`
asked with `PyBUF_READ` gets the `SystemError`, not the `TypeError`); any other flags, `0`
included, go to `bf_getbuffer` unchanged, whose result and state are the answer; a type without
it is the `TypeError` naming `tp_name` cut at 100 bytes of UTF-8 (`cutUtf8`), with no state
change. `Objects/abstract.c:439-458`. -/
def GetBufferExact : Prop :=
  ∀ (σ : Type) (t : BufSlots σ) (flags : Int) (s : σ),
    ((flags = bufREAD ∨ flags = bufWRITE) → getBuffer t flags s = (.error (badInternalCall 443), s)) ∧
    (flags ≠ bufREAD → flags ≠ bufWRITE →
      getBuffer t flags s =
        match t.getbuffer with
        | none => (.error (.typeError
            ("a bytes-like object is required, not '" ++ String.ofList (cutUtf8 100 t.tpName.toList)
              ++ "'")), s)
        | some f => f flags s)

theorem getBufferExact_proven : GetBufferExact := by
  intro σ t flags s
  refine ⟨?_, ?_⟩
  · rintro (h | h) <;> subst h <;> simp [getBuffer, bufREAD, bufWRITE, bufSIMPLE]
  · intro h1 h2
    unfold getBuffer
    by_cases h0 : flags = 0
    · subst h0
      cases hg : t.getbuffer <;> simp [getBuffer.dispatch, bufSIMPLE, trunc, hg]
    · cases hg : t.getbuffer <;> simp [getBuffer.dispatch, bufSIMPLE, h0, h1, h2, hg, trunc]

/-- **`bytes` and `bytearray` through `PyObject_GetBuffer`**: a `bytes` refuses any request
with the `PyBUF_WRITABLE` bit (the `BufferError` of `PyBuffer_FillInfo` with `readonly = 1`) and
otherwise gives a read-only view of its own data with no state change; a `bytearray` grants every
request but `PyBUF_READ`/`PyBUF_WRITE`, gives a writable view (`readonly = 0`) of its data and
counts one export, and releasing that view with `PyBuffer_Release` restores the count. -/
def BytesBufferProtocol : Prop :=
  ∀ (σ : Type) (id data size flags : Int) (s : σ), flags ≠ bufREAD → flags ≠ bufWRITE →
    (flags ≠ 0 → hasFlags flags bufWRITABLE = true →
      getBuffer ⟨"bytes", some (bytesGetbuffer id data size)⟩ flags s =
        (.error (bufferError "Object is not writable."), s)) ∧
    ((flags = 0 ∨ hasFlags flags bufWRITABLE = false) →
      getBuffer ⟨"bytes", some (bytesGetbuffer id data size)⟩ flags s =
        (.ok (filled (some id.toNat) data size 1 flags), s)) ∧
    ∀ e : Int,
      getBuffer ⟨"bytearray", some (bytearrayGetbuffer id data size)⟩ flags e =
        (.ok (filled (some id.toNat) data size 0 flags), e + 1) ∧
      (bufferRelease (fun o => if o = id.toNat then some bytearrayReleasebuffer else none)
        (filled (some id.toNat) data size 0 flags) (e + 1)).2 = e

theorem bytesBufferProtocol_proven : BytesBufferProtocol := by
  intro σ id data size flags s h1 h2
  have hne : flags ≠ 0 ∨ flags = 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro h0 hw
    simp [getBuffer, getBuffer.dispatch, bytesGetbuffer, fillInfo, bufSIMPLE, h0, h1, h2, hw]
  · intro h
    rcases h with h | h
    · subst h; simp [getBuffer, getBuffer.dispatch, bytesGetbuffer, fillInfo, filled, bufSIMPLE]
    · by_cases h0 : flags = 0
      · subst h0; simp [getBuffer, getBuffer.dispatch, bytesGetbuffer, fillInfo, filled, bufSIMPLE]
      · simp [getBuffer, getBuffer.dispatch, bytesGetbuffer, fillInfo, filled, bufSIMPLE, h0, h1,
          h2, h]
  · intro e
    have hf : fillInfo (some default) (some id.toNat) data size 0 flags =
        .ok (filled (some id.toNat) data size 0 flags) := by
      by_cases h0 : flags = 0
      · subst h0; simp [fillInfo, filled, bufSIMPLE]
      · simp [fillInfo, filled, bufSIMPLE, h0, h1, h2]
    refine ⟨?_, ?_⟩
    · by_cases h0 : flags = 0
      · subst h0
        simp [getBuffer, getBuffer.dispatch, bytearrayGetbuffer, bufSIMPLE, hf]
      · simp [getBuffer, getBuffer.dispatch, bytearrayGetbuffer, bufSIMPLE, h0, h1, h2, hf]
    · simp [bufferRelease, filled, bytearrayReleasebuffer]

/-! ## `PyBuffer_Release` and the interpreter variants -/

/-- **`PyBuffer_Release`, every outcome**: a view with `obj == NULL` is left as it is and nothing
runs; otherwise the type's `bf_releasebuffer`, if any, runs once on the view as it was (with
`obj` still set), and the view comes back with `obj` cleared and every other field unchanged.
Hence releasing a released view does nothing: a second `PyBuffer_Release` cannot run the slot
again. `Objects/abstract.c:817-829`. -/
def BufferReleaseCExact : Prop :=
  ∀ (σ : Type) (relOf : Nat → Option (View → σ → σ)) (v : View) (s : σ),
    (v.obj = none → bufferRelease relOf v s = (v, s)) ∧
    (∀ o, v.obj = some o →
      bufferRelease relOf v s =
        ({ v with obj := none }, match relOf o with | some rel => rel v s | none => s)) ∧
    bufferRelease relOf (bufferRelease relOf v s).1 (bufferRelease relOf v s).2 =
      bufferRelease relOf v s

theorem bufferReleaseCExact_proven : BufferReleaseCExact := by
  intro σ relOf v s
  refine ⟨fun h => by simp [bufferRelease, h], fun o h => by unfold bufferRelease; rw [h]; rfl, ?_⟩
  cases h : v.obj with
  | none => simp [bufferRelease, h]
  | some o => simp [bufferRelease, h]

/-- **`_PyBuffer_ReleaseInInterpreter` and `_PyBuffer_ReleaseInInterpreterAndRawFree`**: when
`interp` is the calling interpreter, `_buffer_release_call` runs at once (`PyBuffer_Release`,
then `0`), and the `AndRawFree` variant frees the view after; for any other interpreter the
release is handed to that interpreter's pending calls (with `_Py_PENDING_RAWFREE` for the
second), nothing runs now, and the result is `0` even when the queue was full and the call was
dropped. `Objects/abstract.c:832-850`; `Python/crossinterp.c:261-284`. -/
def ReleaseInInterpreterExact : Prop :=
  ∀ (σ : Type) (cur interp : Nat) (full : Bool) (relOf : Nat → Option (View → σ → σ))
    (v : View) (s : σ),
    (interp = cur →
      releaseInInterpreter cur interp full relOf v s =
        (0, .ran (bufferRelease relOf v s).1 (bufferRelease relOf v s).2 false) ∧
      releaseInInterpreterAndRawFree cur interp full relOf v s =
        (0, .ran (bufferRelease relOf v s).1 (bufferRelease relOf v s).2 true)) ∧
    (interp ≠ cur →
      releaseInInterpreter cur interp full relOf v s = (0, .queued interp false full) ∧
      releaseInInterpreterAndRawFree cur interp full relOf v s = (0, .queued interp true full))

theorem releaseInInterpreterExact_proven : ReleaseInInterpreterExact := by
  intro σ cur interp full relOf v s
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h
    simp [releaseInInterpreter, releaseInInterpreterAndRawFree, bufferReleaseCall]
  · simp [releaseInInterpreter, releaseInInterpreterAndRawFree, h]

/-! ## `PyObject_AsWriteBuffer` -/

/-- **`PyObject_AsWriteBuffer`, every outcome**: a `NULL` object or out-pointer is `null_error`
before anything runs; a type without `bf_getbuffer` is the `TypeError` `expected a writable
bytes-like object`; `bf_getbuffer` is asked for `PyBUF_WRITABLE` (`1`), and any exception it
raises is replaced by that `TypeError`, its state kept; a filled view gives `(view.buf,
view.len)` and is released (the exporter's `bf_releasebuffer` runs). -/
def AsWriteBufferExact : Prop :=
  ∀ (σ : Type) (pending : Option PyExc) (t : Option (BufSlots σ)) (outs : Bool)
    (relOf : Nat → Option (View → σ → σ)) (s : σ),
    ((t = none ∨ outs = false) → asWriteBuffer pending t outs relOf s = (.error (nullErrorP pending), s)) ∧
    (∀ tt, t = some tt → outs = true →
      asWriteBuffer pending t outs relOf s =
        match tt.getbuffer with
        | none => (.error (.typeError "expected a writable bytes-like object"), s)
        | some f =>
          match f 1 s with
          | (.error _, s1) => (.error (.typeError "expected a writable bytes-like object"), s1)
          | (.ok v, s1) => (.ok (v.buf, v.len), (bufferRelease relOf v s1).2))

theorem asWriteBufferExact_proven : AsWriteBufferExact := by
  intro σ pending t outs relOf s
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · subst h; rfl
    · subst h; cases t <;> rfl
  · intro tt ht ho
    subst ht ho
    simp only [asWriteBuffer, Bool.not_true, Bool.false_eq_true, ite_false, bufWRITABLE]
    cases tt.getbuffer with
    | none => rfl
    | some f =>
      simp only
      cases f 1 s with
      | mk r s1 => cases r <;> rfl

/-- **`PyObject_AsWriteBuffer` of `bytes` and `bytearray`**: a `bytes` is refused with the
`TypeError` (the `BufferError` of its exporter replaced); a `bytearray` gives its data pointer and
size, and its export count is the same afterwards (the export taken by `bf_getbuffer` is
released). -/
def AsWriteBufferBytes : Prop :=
  ∀ (id data size : Int) (e : Int),
    asWriteBuffer none (some ⟨"bytes", some (bytesGetbuffer id data size)⟩) true
        (fun _ => none) e =
      (.error (.typeError "expected a writable bytes-like object"), e) ∧
    asWriteBuffer none (some ⟨"bytearray", some (bytearrayGetbuffer id data size)⟩) true
        (fun o => if o = id.toNat then some bytearrayReleasebuffer else none) e =
      (.ok (data, size), e)

theorem asWriteBufferBytes_proven : AsWriteBufferBytes := by
  intro id data size e
  refine ⟨?_, ?_⟩
  · simp [asWriteBuffer, bytesGetbuffer, fillInfo, bufSIMPLE, bufREAD, bufWRITE, bufWRITABLE,
      hasFlags]
  · simp [asWriteBuffer, bytearrayGetbuffer, fillInfo, bufSIMPLE, bufREAD, bufWRITE, bufWRITABLE,
      bufferRelease, bytearrayReleasebuffer]

/-! ## `PyBuffer_GetPointer` -/

/-- The reference algorithm of `Doc/c-api/buffer.rst` (`get_item_pointer`, the PIL-style
suboffsets section), transcribed with an index loop: for `i` in `0 .. ndim-1`, `pointer +=
strides[i] * indices[i]`, and if `suboffsets` is not `NULL` and `suboffsets[i] >= 0`,
`pointer = *((char**)pointer) + suboffsets[i]`. -/
def docItemPointer (mem : Int → Int) (ndim : Nat) (buf : Int) (strides : List Int)
    (subs : Option (List Int)) (indices : List Int) : Int :=
  (List.range ndim).foldl (fun p i =>
    let p := p + strides.getD i 0 * indices.getD i 0
    match subs with
    | some so => if so.getD i 0 ≥ 0 then mem p + so.getD i 0 else p
    | none => p) buf

theorem getPointerGo_doc (mem : Int → Int) : ∀ (st idx : List Int) (subs : Option (List Int))
    (p : Int), idx.length = st.length → (∀ so, subs = some so → so.length = st.length) →
    getPointerGo mem st subs idx p = docItemPointer mem st.length p st subs idx
  | [], _, _, p, _, _ => by simp [getPointerGo, docItemPointer]
  | s :: ss, [], _, _, h, _ => by simp at h
  | s :: ss, i :: is, subs, p, h, hs => by
    have hl : is.length = ss.length := by simpa using h
    unfold docItemPointer
    rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    cases subs with
    | none =>
      simp only [getPointerGo]
      rw [getPointerGo_doc mem ss is none _ hl (by simp)]
      simp [docItemPointer]
    | some so =>
      cases so with
      | nil => have := hs [] rfl; simp at this
      | cons o os =>
        have hos : os.length = ss.length := by have := hs _ rfl; simpa using this
        simp only [getPointerGo]
        rw [getPointerGo_doc mem ss is (some os) _ hl (by intro so h; cases h; exact hos)]
        simp [docItemPointer]

/-- The closed form without indirection: `buf + Σ strides[i] * indices[i]`. -/
def linSum : List Int → List Int → Int
  | s :: ss, i :: is => s * i + linSum ss is
  | _, _ => 0

theorem getPointerGo_none (mem : Int → Int) : ∀ (st idx : List Int) (p : Int),
    getPointerGo mem st none idx p = p + linSum st idx
  | [], _, p => by simp [getPointerGo, linSum]
  | _ :: _, [], p => by simp [getPointerGo, linSum]
  | s :: ss, i :: is, p => by
    simp only [getPointerGo, linSum]
    rw [getPointerGo_none mem ss is]
    omega

theorem getPointerGo_neg (mem : Int → Int) : ∀ (st idx so : List Int) (p : Int),
    (∀ x ∈ so, x < 0) → getPointerGo mem st (some so) idx p = getPointerGo mem st none idx p
  | [], _, _, p, _ => by simp [getPointerGo]
  | _ :: _, [], _, p, _ => by simp [getPointerGo]
  | s :: ss, i :: is, [], p, _ => by
    simp only [getPointerGo]
    exact getPointerGo_neg mem ss is [] _ (by simp)
  | s :: ss, i :: is, o :: os, p, h => by
    have ho : ¬ o ≥ 0 := by have := h o (by simp); omega
    simp only [getPointerGo, ho, ite_false]
    exact getPointerGo_neg mem ss is os _ (fun x hx => h x (by simp [hx]))

/-- **`PyBuffer_GetPointer` is the documented PIL-style walk.** For a view whose `strides` (and
`suboffsets`, when not `NULL`) and `indices` have `ndim` entries, the pointer is the documented
`get_item_pointer` of `Doc/c-api/buffer.rst`, for every memory: a dimension adds `strides[i] *
indices[i]` and then dereferences and adds `suboffsets[i]` exactly when `suboffsets[i] >= 0`
(`0` included). With no suboffsets, or only negative ones, nothing is dereferenced and the
pointer is `buf + Σ strides[i] * indices[i]`, which is `buf` plus the offset of the
suboffset-free model (`Buffer.lean`, `getPointer`). `Objects/abstract.c:544-556`. -/
def GetPointerExact : Prop :=
  ∀ (mem : Int → Int) (v : View) (st idx : List Int),
    v.read v.strides = some st → st.length = v.ndim.toNat → idx.length = v.ndim.toNat →
    (∀ so, v.read v.suboffsets = some so → so.length = v.ndim.toNat) →
      getPointerC mem v idx = docItemPointer mem v.ndim.toNat v.buf st (v.read v.suboffsets) idx ∧
      ((v.suboffsets = .null ∨ ∃ so, v.read v.suboffsets = some so ∧ ∀ x ∈ so, x < 0) →
        getPointerC mem v idx = v.buf + linSum st idx ∧
        getPointerC mem v idx = v.buf + getPointer v.toBufView idx)

theorem getPointerFrom_linSum : ∀ (st idx : List Int), idx.length = st.length →
    getPointerFrom 0 st idx = linSum st idx
  | [], _, _ => by simp [getPointerFrom, linSum]
  | _ :: _, [], h => by simp at h
  | s :: ss, i :: is, h => by
    simp only [getPointerFrom, linSum]
    rw [getPointerFrom_linSum ss is (by simpa using h)]

theorem getPointerExact_proven : GetPointerExact := by
  intro mem v st idx hst hl hi hso
  have htake : st.take v.ndim.toNat = st := by rw [← hl]; exact List.take_length
  have hso' : ∀ so, (v.read v.suboffsets).map (·.take v.ndim.toNat) = some so →
      so.length = st.length := by
    intro so h
    cases hs : v.read v.suboffsets with
    | none => simp [hs] at h
    | some so0 =>
      simp [hs] at h
      subst h
      have := hso so0 hs
      simp [this, hl]
  have hmap : (v.read v.suboffsets).map (·.take v.ndim.toNat) = v.read v.suboffsets := by
    cases hs : v.read v.suboffsets with
    | none => rfl
    | some so0 =>
      have := hso so0 hs
      simp [← this]
  have hmain : getPointerC mem v idx = getPointerGo mem st (v.read v.suboffsets) idx v.buf := by
    simp [getPointerC, hst, htake, hmap]
  refine ⟨?_, ?_⟩
  · rw [hmain, getPointerGo_doc mem st idx _ v.buf (by omega)
      (by intro so h; rw [← hmap] at h; exact hso' so h), hl]
  · intro hneg
    have hlin : getPointerC mem v idx = v.buf + linSum st idx := by
      rw [hmain]
      rcases hneg with h | ⟨so, hs, hall⟩
      · have : v.read v.suboffsets = none := by simp [h, View.read]
        rw [this, getPointerGo_none]
      · rw [hs, getPointerGo_neg mem st idx so _ hall, getPointerGo_none]
    refine ⟨hlin, ?_⟩
    rw [hlin]
    simp [getPointer, View.toBufView, hst, htake]
    rw [getPointerFrom_linSum st idx (by omega)]

/-! ## `PyBuffer_FromContiguous` -/

/-- The `Py_buffer` invariants of `Doc/c-api/buffer.rst` that `PyBuffer_FromContiguous` reads,
all type invariants of a view an exporter filled in:
* `0 ≤ ndim`: "the number of dimensions" (buffer.rst:159-161);
* `0 ≤ len`: "`product(shape) * itemsize`", the length of the memory block or of its contiguous
  copy (buffer.rst:117-122);
* `0 < itemsize`: "Item size in bytes of a single element" (buffer.rst:133-136), by which
  `verify_structure`, the doc's validity check, divides (`offset % itemsize`, buffer.rst:388-399);
* `shape`, `strides` and `suboffsets`, when not `NULL`, are arrays "of length `ndim`"
  (buffer.rst:167-170, :180-184, :192-194);
* `strides` not `NULL` implies `shape` not `NULL`: no request type of the table gives strides
  without shape (buffer.rst:289-299). -/
def FromContViewInv (v : View) : Prop :=
  0 ≤ v.ndim ∧ 0 ≤ v.len ∧ 0 < v.itemsize ∧
  (∀ xs, v.read v.shape = some xs → xs.length = v.ndim.toNat) ∧
  (∀ xs, v.read v.strides = some xs → xs.length = v.ndim.toNat) ∧
  (∀ xs, v.read v.suboffsets = some xs → xs.length = v.ndim.toNat) ∧
  (v.strides ≠ .null → v.shape ≠ .null)

/-- The inputs on which `PyBuffer_IsContiguous` reads `view->shape` through `NULL` under the
documented invariants: no suboffsets, order `'F'`, `len != 0`, `strides` and `shape` `NULL`,
`ndim >= 2` (`_IsFortranContiguous`, `Objects/abstract.c:469-481`). `FromContViewInv` admits
it: buffer.rst gives `shape` `NULL` to the `PyBUF_SIMPLE` request (:289-299, :147-149) without
saying what `ndim` is then. -/
def FShapeNull (v : View) (order : Char) : Prop :=
  v.suboffsets = .null ∧ order = 'F' ∧ v.len ≠ 0 ∧ v.strides = .null ∧ 2 ≤ v.ndim ∧
    v.shape = .null

instance (v : View) (order : Char) : Decidable (FShapeNull v order) := by
  unfold FShapeNull; infer_instance

/-- Under the documented invariants, `PyBuffer_IsContiguous` reads through `NULL` exactly on
`FShapeNull`: the `_IsCContiguous` read needs `strides` set and `shape` `NULL`, which
`FromContViewInv` excludes, and for `'A'` a `NULL` `strides` makes `_IsCContiguous` return `1`
first. -/
theorem isContiguousUB_inv (v : View) (order : Char) (hv : FromContViewInv v) :
    isContiguousUB v order =
      if FShapeNull v order then some "view->shape[0] through NULL" else none := by
  obtain ⟨_, _, _, _, _, _, hss⟩ := hv
  have hc : cContigUB v = none := by
    unfold cContigUB
    by_cases h0 : v.len = 0
    · simp [h0]
    · by_cases hs : v.strides = .null
      · simp [h0, hs]
      · have := hss hs
        simp [h0, hs, this]
  unfold isContiguousUB FShapeNull
  by_cases hsub : v.suboffsets = .null
  · by_cases hC : order = 'C'
    · subst hC; simp [hsub, hc]
    · by_cases hF : order = 'F'
      · subst hF
        unfold fContigUB
        by_cases h0 : v.len = 0
        · simp [hsub, h0]
        · by_cases hs : v.strides = .null
          · by_cases hn : v.ndim ≤ 1
            · have : ¬ (2 ≤ v.ndim) := by omega
              simp [hsub, h0, hs, hn, this]
            · have : 2 ≤ v.ndim := by omega
              by_cases hsh : v.shape = .null
              · simp [hsub, h0, hs, hn, this, hsh]
              · simp [hsub, h0, hs, hn, this, hsh]
          · have := hss hs
            simp [hsub, h0, hs, this]
      · by_cases hA : order = 'A'
        · subst hA
          have hF' : ¬ ('A' = 'F') := by decide
          simp only [hsub, hc, ne_eq, not_true_eq_false, if_false, hF', false_and, and_false,
            if_true]
          unfold fContigUB
          by_cases h0 : v.len = 0
          · simp [h0]
          · by_cases hs : v.strides = .null
            · simp [isCContiguous, View.toBufView, View.read, hs, h0]
            · have := hss hs
              simp [h0, hs, this]
        · simp [hsub, hC, hF, hA]
  · simp [hsub]

/-- **`PyBuffer_FromContiguous`, every branch.** `len` is first cut to `view->len`. Then
`PyBuffer_IsContiguous(view, order)`: on `FShapeNull` (order `'F'`, `shape` and `strides` `NULL`,
`ndim >= 2`, `len != 0`) `_IsFortranContiguous` reads `view->shape[0]` through `NULL`
(`Objects/abstract.c:479-481`), the undefined-behaviour outcome. Otherwise a view contiguous in
`order` (never one with suboffsets) gets one `memcpy` of `len` bytes at `buf`. Otherwise, the
index array failing to allocate is the `MemoryError`, and the element loop runs `len / itemsize`
times (C division) from the zero index, with the Fortran odometer exactly for `'F'` and the C
odometer for every other `order` (`'A'` and invalid orders included); each step copies
`itemsize` bytes from the current source offset to `PyBuffer_GetPointer` of the current index, on
the memory as the earlier copies left it, and only then steps the index and the source, so the
`k`-th copy takes source offset `k * itemsize`. `Objects/abstract.c:627-677`.

Hypotheses, and nothing else:
* `FromContViewInv v`: the documented `Py_buffer` type invariants (see there);
* `0 ≤ len` and `len ≤ src.length`: documented precondition, "Copy contiguous *len* bytes from
  *buf*" (buffer.rst:507), so `buf` holds `len` bytes.

`order` is not restricted (buffer.rst:508-509 lists `'C'`, `'F'`, `'A'`), since every `order`
is defined in C.

The outcome is `fromContiguousC`, which stops at the undefined behaviour C reaches. Under
these hypotheses two are left, both conjuncts here (`.ub`): the `NULL` `shape` read of
`PyBuffer_IsContiguous` on `FShapeNull` (the `_IsCContiguous` read needs `strides` without
`shape`, which the invariants exclude), and the `NULL` `strides` read: a view with `strides`
`NULL` is C-contiguous by buffer.rst:372-373, so it reaches the element loop only for `'F'` (or
an invalid order, or with suboffsets) with two dimensions above 1, and there the first
`PyBuffer_GetPointer` reads `view->strides[0]` through `NULL` (`Objects/abstract.c:669`,
`:550`). `FromContiguousNoCrash` is refuted by the second. -/
def FromContiguousExact : Prop :=
  ∀ (oom : Bool) (v : View) (src : List Nat) (len : Int) (order : Char) (m : Mem),
    FromContViewInv v → 0 ≤ len → len ≤ src.length →
    let len' := if len > v.len then v.len else len
    (FShapeNull v order →
      fromContiguousC oom v src len order m = .ub "view->shape[0] through NULL") ∧
    (isContiguous v.toBufView order = true → ¬ FShapeNull v order →
      fromContiguousC oom v src len order m = .ret (.ok (memcpy m v.buf (src.take len'.toNat)))) ∧
    (isContiguous v.toBufView order = false → oom = true →
      fromContiguousC oom v src len order m = .ret (.error (.named "MemoryError" ""))) ∧
    (isContiguous v.toBufView order = false → oom = false →
      (v.strides ≠ .null ∨ v.ndim = 0 ∨ len'.tdiv v.itemsize = 0) →
      fromContiguousC oom v src len order m =
        .ret (.ok (fromContLoop v src (if order = 'F' then addOneF else addOneC)
          (len'.tdiv v.itemsize).toNat (List.replicate v.ndim.toNat 0) 0 m))) ∧
    (isContiguous v.toBufView order = false → oom = false →
      v.strides = .null → v.ndim ≠ 0 → 0 < len'.tdiv v.itemsize →
      fromContiguousC oom v src len order m = .ub "view->strides[0] through NULL") ∧
    -- The loop: no copy after the last item; otherwise copy at the current index first, then
    -- step the index with the odometer over `shape` and the source by `itemsize`.
    (∀ addone idx off, fromContLoop v src addone 0 idx off m = m) ∧
    (∀ addone n idx off,
      fromContLoop v src addone (n + 1) idx off m =
        fromContLoop v src addone n
          (addone idx (((v.read v.shape).getD []).take v.ndim.toNat)) (off + v.itemsize.toNat)
          (memcpy m (getPointerC (readPtr m) v idx) ((src.drop off).take v.itemsize.toNat)))

/-- On `FShapeNull` the model's `isContiguous` (which reads a `NULL` `shape` as no entries) is
`true`, so a non-contiguous answer excludes it. -/
theorem not_fShapeNull_of_noncontig (v : View) (order : Char)
    (h : isContiguous v.toBufView order = false) : ¬ FShapeNull v order := by
  rintro ⟨hsub, hF, h0, hs, hn, hsh⟩
  subst hF
  have : ¬ (v.ndim.toNat ≤ 1) := by omega
  simp [isContiguous, isFortranContiguous, View.toBufView, View.read, hsub, hs, hsh, h0,
    this] at h

theorem fromContiguousExact_proven : FromContiguousExact := by
  intro oom v src len order m hv _ _
  have hub := isContiguousUB_inv v order hv
  obtain ⟨hnd, _, hit, _, _, _, hss⟩ := hv
  have hit0 : v.itemsize ≠ 0 := by omega
  have hnone : ¬ FShapeNull v order → isContiguousUB v order = none := fun hn => by
    rw [hub, if_neg hn]
  refine ⟨fun hn => by simp [fromContiguousC, hub, hn],
    fun h hn => by simp [fromContiguousC, fromContiguous, hnone hn, h],
    fun h ho => by
      simp [fromContiguousC, fromContiguous, hnone (not_fShapeNull_of_noncontig v order h), h,
        ho],
    fun h ho hc => ?_, fun h ho hs hn he => ?_, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · have hu := hnone (not_fShapeNull_of_noncontig v order h)
    have hsh : v.strides ≠ .null → v.shape ≠ .null := hss
    have hpos : ¬ (0 < (if len > v.len then v.len else len).tdiv v.itemsize ∧ 0 < v.ndim ∧
        v.strides = .null) := by
      rintro ⟨h1, h2, h3⟩
      rcases hc with hc | hc | hc
      · exact hc h3
      · omega
      · omega
    have hpos2 : ¬ (0 < (if len > v.len then v.len else len).tdiv v.itemsize ∧ 0 < v.ndim ∧
        v.shape = .null) := by
      rintro ⟨h1, h2, h3⟩
      rcases hc with hc | hc | hc
      · exact hsh hc h3
      · omega
      · omega
    by_cases hF : order = 'F'
    · subst hF
      simp only [fromContiguousC, hu, h, ho, hit0, if_false, Bool.false_eq_true]
      rw [if_neg hpos, if_neg hpos2]
      simp [fromContiguous, h]
    · simp only [fromContiguousC, hu, h, ho, hit0, if_false, Bool.false_eq_true]
      rw [if_neg hpos, if_neg hpos2]
      simp [fromContiguous, h, hF]
  · have hu := hnone (not_fShapeNull_of_noncontig v order h)
    have hp : 0 < (if len > v.len then v.len else len).tdiv v.itemsize ∧ 0 < v.ndim ∧
        v.strides = .null := ⟨he, by omega, hs⟩
    simp only [fromContiguousC, hu, h, ho, hit0, if_false, Bool.false_eq_true]
    rw [if_pos hp]

/-- **`PyBuffer_FromContiguous` returns for every documented input** (refuted). For every view
with the documented invariants (`FromContViewInv`), every `len` the caller contract allows
(`0 ≤ len ≤` the bytes of `buf`, buffer.rst:507), every documented `order` (`'C'`, `'F'`,
`'A'`, buffer.rst:508-509) and either allocation outcome, the call returns (`0`, or `-1` with
an exception) rather than reaching undefined behaviour. Refuted by a 2x2 `PyBUF_ND`-shaped view
(`strides` `NULL`, buffer.rst:289-299 and :372-373) with `order = 'F'`: not Fortran-contiguous,
so the element loop's first `PyBuffer_GetPointer` reads `view->strides[0]` through `NULL`
(`Objects/abstract.c:669`, `:550`); SIGSEGV on 3.15.2. A second witness is a view with `shape`
and `strides` both `NULL` and `ndim = 2` (`FShapeNull`, which the invariants admit; the docs give
`shape` `NULL` to `PyBUF_SIMPLE`, buffer.rst:289-299, without fixing `ndim`) with `order = 'F'`:
`PyBuffer_IsContiguous` already reads `view->shape[0]` through `NULL` in `_IsFortranContiguous`
(`Objects/abstract.c:479-481`), before the copy (`fromContiguousNoCrash_refuted_shape`). -/
def FromContiguousNoCrash : Prop :=
  ∀ (oom : Bool) (v : View) (src : List Nat) (len : Int) (order : Char) (m : Mem),
    FromContViewInv v → 0 ≤ len → len ≤ src.length → order ∈ ['C', 'F', 'A'] →
    ∃ r, fromContiguousC oom v src len order m = .ret r

theorem fromContiguousNoCrash_refuted : ¬ FromContiguousNoCrash := by
  intro h
  have hv : FromContViewInv { len := 4, itemsize := 1, ndim := 2, shape := .arr [2, 2] } := by
    refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, fun h => absurd rfl h⟩
    · intro xs h; simp [View.read] at h; subst h; rfl
    · intro xs h; simp [View.read] at h
    · intro xs h; simp [View.read] at h
  obtain ⟨r, hr⟩ := h false { len := 4, itemsize := 1, ndim := 2, shape := .arr [2, 2] }
    [1, 2, 3, 4] 4 'F' (fun _ => 0) hv (by decide) (by decide) (by decide)
  have : fromContiguousC false { len := 4, itemsize := 1, ndim := 2, shape := .arr [2, 2] }
      [1, 2, 3, 4] 4 'F' (fun _ => 0) = .ub "view->strides[0] through NULL" := by
    simp [fromContiguousC, isContiguousUB, fContigUB, isContiguous, isFortranContiguous,
      View.toBufView, View.read]
  rw [this] at hr
  cases hr

/-- The `NULL` `shape` witness of `¬ FromContiguousNoCrash`: `len = 2`, `itemsize = 1`, `ndim =
2`, `shape`, `strides` and `suboffsets` `NULL`, order `'F'`; the outcome is the read of
`view->shape[0]` in `_IsFortranContiguous` (`Objects/abstract.c:479-481`). -/
theorem fromContiguousNoCrash_refuted_shape : ¬ FromContiguousNoCrash := by
  intro h
  have hv : FromContViewInv { len := 2, itemsize := 1, ndim := 2 } := by
    refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, fun h => absurd rfl h⟩
    · intro xs h; simp [View.read] at h
    · intro xs h; simp [View.read] at h
    · intro xs h; simp [View.read] at h
  obtain ⟨r, hr⟩ := h false { len := 2, itemsize := 1, ndim := 2 }
    [1, 2] 2 'F' (fun _ => 0) hv (by decide) (by decide) (by decide)
  have : fromContiguousC false { len := 2, itemsize := 1, ndim := 2 }
      [1, 2] 2 'F' (fun _ => 0) = .ub "view->shape[0] through NULL" := by
    simp [fromContiguousC, isContiguousUB, fContigUB]
  rw [this] at hr
  cases hr

/-- The loop's indices: the zero index, stepped by the odometer `k` times. -/
def odoIter (addone : List Int → List Int → List Int) (shape : List Int) : Nat → List Int → List Int
  | 0, idx => idx
  | k + 1, idx => odoIter addone shape k (addone idx shape)

theorem odoIterF_val (shape : List Int) : ∀ (k : Nat) (idx : List Int), InRange idx shape →
    InRange (odoIter addOneF shape k idx) shape ∧
    odoValF (odoIter addOneF shape k idx) shape = (odoValF idx shape + k) % prodL shape
  | 0, idx, h => by
    obtain ⟨b1, b2, _⟩ := inRange_bounds idx shape h
    simp [odoIter, Int.emod_eq_of_lt b1 b2, h]
  | k + 1, idx, h => by
    obtain ⟨h1, h2⟩ := addOneFExact_proven idx shape h
    obtain ⟨r1, r2⟩ := odoIterF_val shape k _ h1
    refine ⟨r1, ?_⟩
    simp only [odoIter]
    rw [r2, h2, Int.emod_add_emod]
    congr 1
    omega

theorem odoIterC_val (shape : List Int) : ∀ (k : Nat) (idx : List Int), InRange idx shape →
    InRange (odoIter addOneC shape k idx) shape ∧
    odoValC (odoIter addOneC shape k idx) shape = (odoValC idx shape + k) % prodL shape
  | 0, idx, h => by
    obtain ⟨b1, b2, _⟩ := inRange_bounds _ _ (inRange_reverse idx shape h)
    simp only [prodL_reverse] at b1 b2
    simp [odoIter, odoValC, Int.emod_eq_of_lt b1 b2, h]
  | k + 1, idx, h => by
    obtain ⟨h1, h2⟩ := addOneCExact_proven idx shape h
    obtain ⟨r1, r2⟩ := odoIterC_val shape k _ h1
    refine ⟨r1, ?_⟩
    simp only [odoIter]
    rw [r2, h2, Int.emod_add_emod]
    congr 1
    omega

theorem odoValF_zero : ∀ shape : List Int, odoValF (List.replicate shape.length 0) shape = 0
  | [] => rfl
  | _ :: ss => by simp [List.replicate_succ, odoValF, odoValF_zero ss]

theorem inRange_zero : ∀ shape : List Int, (∀ d ∈ shape, 0 < d) →
    InRange (List.replicate shape.length 0) shape
  | [], _ => trivial
  | d :: ss, h => by
    simp only [List.length_cons, List.replicate_succ, InRange]
    exact ⟨Int.le_refl _, h d (by simp), inRange_zero ss (fun x hx => h x (by simp [hx]))⟩

/-- **The element loop visits the elements in the requested order.** For a shape whose
dimensions are all positive, the index of the `k`-th copy of the loop (`odoIter`, from the zero
index) is the element whose Fortran-order rank is `k` (modulo the element count) with the
Fortran odometer, and whose C-order rank is `k` with the C odometer: the `k`-th item of the source
goes to the `k`-th element of the view in that order. With `FromContiguousExact`, `'F'` fills in
Fortran order and every other order in C order. -/
def FromContiguousOrder : Prop :=
  ∀ (shape : List Int) (k : Nat), (∀ d ∈ shape, 0 < d) →
    InRange (odoIter addOneF shape k (List.replicate shape.length 0)) shape ∧
    odoValF (odoIter addOneF shape k (List.replicate shape.length 0)) shape = k % prodL shape ∧
    InRange (odoIter addOneC shape k (List.replicate shape.length 0)) shape ∧
    odoValC (odoIter addOneC shape k (List.replicate shape.length 0)) shape = k % prodL shape

theorem fromContiguousOrder_proven : FromContiguousOrder := by
  intro shape k hpos
  have hz := inRange_zero shape hpos
  obtain ⟨f1, f2⟩ := odoIterF_val shape k _ hz
  obtain ⟨c1, c2⟩ := odoIterC_val shape k _ hz
  have hzc : odoValC (List.replicate shape.length 0) shape = 0 := by
    have := odoValF_zero shape.reverse
    simpa [odoValC, List.reverse_replicate] using this
  refine ⟨f1, ?_, c1, ?_⟩
  · rw [f2, odoValF_zero]; simp
  · rw [c2, hzc]; simp

/-! ## `PyBuffer_SizeFromFormat` -/

/-- **`PyBuffer_SizeFromFormat`, every outcome**, for any outcome of the import of
`struct.calcsize` and any callable found: the import or attribute error first; then
`PyUnicode_FromString(format)` (strict UTF-8, its `UnicodeDecodeError`); then the call, whose
exception propagates; then `PyLong_AsSsize_t` of its result (the `TypeError` for a non-int, the
`OverflowError` outside `Py_ssize_t`), whose value is returned as it is, a negative one
included. With the real `struct.calcsize` the result is `struct.calcsize` of the decoded string,
never negative: an error is an exception. `Objects/abstract.c:592-624`. -/
def SizeFromFormatExact : Prop :=
  ∀ (imp : Py (String → Py CalcRes)) (format : List Nat),
    sizeFromFormat imp format =
      (match imp with
       | .error e => .error e
       | .ok f =>
         match decodeUtf8 format with
         | .error e => .error e
         | .ok s =>
           match f s with
           | .error e => .error e
           | .ok (.other) => .error (.typeError "an integer is required")
           | .ok (.int i) =>
             if i < -(2 ^ 63) ∨ i > 2 ^ 63 - 1 then
               .error (.overflowError "Python int too large to convert to C ssize_t")
             else .ok i) ∧
    (∀ n, sizeFromFormat (.ok realCalcsize) format = .ok n →
      0 ≤ n ∧ ∃ s o, decodeUtf8 format = .ok s ∧
        PyLean.TextLibs.Struct.cacheStruct (.str (s.toList.map Char.toNat)) = .ok o ∧
        n = o.sSize)

theorem sizeFromFormatExact_proven : SizeFromFormatExact := by
  intro imp format
  refine ⟨?_, ?_⟩
  · cases imp with
    | error e => rfl
    | ok f =>
      simp only [sizeFromFormat]
      cases decodeUtf8 format with
      | error e => rfl
      | ok s =>
        simp only
        cases f s with
        | error e => rfl
        | ok r => cases r <;> rfl
  · intro n h
    simp only [sizeFromFormat] at h
    cases hd : decodeUtf8 format with
    | error e => simp [hd] at h
    | ok s =>
      simp only [hd, realCalcsize] at h
      cases hc : PyLean.TextLibs.Struct.cacheStruct (.str (s.toList.map Char.toNat)) with
      | error e => simp [hc] at h
      | ok o =>
        simp only [hc, longAsSsize] at h
        split at h
        · simp at h
        · simp only [Except.ok.injEq] at h
          subst h
          exact ⟨by omega, s, o, rfl, hc, rfl⟩

/-! ## `PySequence_GetSlice`, `SetSlice`, `DelSlice` -/

/-- **`PySequence_GetSlice(s, i1, i2)` is `mp_subscript(s, slice(i1, i2, None))`**, every
outcome, for any type and state: a `NULL` `s` is `null_error`; a type with `mp_subscript` gets
the slice of the raw indices (no adjustment by the length: `i1 = -1` stays `-1`) with step
`None`, unless building it runs out of memory; a type without is the `TypeError` `'%.200s'
object is unsliceable`, with no call. This is the documented equivalence with `o[i1:i2]` for
the types that have `mp_subscript`. `Objects/abstract.c:1871-1890`. -/
def GetSliceExact : Prop :=
  ∀ (σ α : Type) (pending : Option PyExc) (s : Option (MpSlots σ α)) (oom : Bool) (i1 i2 : Int)
    (st : σ),
    getSlice pending s oom i1 i2 st =
      match s with
      | none => (.error (nullErrorP pending), st)
      | some t =>
        match t.subscript with
        | some f =>
          if oom then (.error (.named "MemoryError" ""), st)
          else f ⟨some i1, some i2, none⟩ st
        | none => (.error (.typeError
            ("'" ++ String.ofList (cutUtf8 200 t.tpName.toList) ++ "' object is unsliceable")), st)

theorem getSliceExact_proven : GetSliceExact := by
  intro σ α pending s oom i1 i2 st
  cases s with
  | none => rfl
  | some t =>
    simp only [getSlice]
    cases t.subscript with
    | none => simp [trunc]
    | some f => cases oom <;> simp [sliceFromIndices]

/-- **`PySequence_SetSlice` and `PySequence_DelSlice` are `mp_ass_subscript(s, slice(i1, i2,
None), o)`**, every outcome: `NULL` `s` is `null_error`; a type with `mp_ass_subscript` gets the
raw-index slice with step `None` and `o` as it is, so `SetSlice` with a `NULL` `o` deletes,
and `DelSlice` passes `NULL`; a type without is the `TypeError` `'%.200s' object doesn't support
slice assignment` (resp. `slice deletion`), with no call.
`Objects/abstract.c:1959-1979, :1982-2002`. -/
def AssSliceExact : Prop :=
  ∀ (σ α : Type) (pending : Option PyExc) (s : Option (MpSlots σ α)) (oom : Bool) (i1 i2 : Int)
    (o : Option α) (st : σ),
    (setSlice pending s oom i1 i2 o st =
      match s with
      | none => (.error (nullErrorP pending), st)
      | some t =>
        match t.assSubscript with
        | some f =>
          if oom then (.error (.named "MemoryError" ""), st)
          else f ⟨some i1, some i2, none⟩ o st
        | none => (.error (.typeError ("'" ++ String.ofList (cutUtf8 200 t.tpName.toList) ++
            "' object doesn't support slice assignment")), st)) ∧
    (delSlice pending s oom i1 i2 st =
      match s with
      | none => (.error (nullErrorP pending), st)
      | some t =>
        match t.assSubscript with
        | some f =>
          if oom then (.error (.named "MemoryError" ""), st)
          else f ⟨some i1, some i2, none⟩ none st
        | none => (.error (.typeError ("'" ++ String.ofList (cutUtf8 200 t.tpName.toList) ++
            "' object doesn't support slice deletion")), st)) ∧
    (setSlice pending s oom i1 i2 none st = delSlice pending s oom i1 i2 st ∨
      (∃ t, s = some t ∧ t.assSubscript = none))

theorem assSliceExact_proven : AssSliceExact := by
  intro σ α pending s oom i1 i2 o st
  refine ⟨?_, ?_, ?_⟩
  · cases s with
    | none => rfl
    | some t =>
      simp only [setSlice, assSlice]
      cases t.assSubscript with
      | none => simp [trunc, String.append_assoc]
      | some f => cases oom <;> simp [sliceFromIndices]
  · cases s with
    | none => rfl
    | some t =>
      simp only [delSlice, assSlice]
      cases t.assSubscript with
      | none => simp [trunc, String.append_assoc]
      | some f => cases oom <;> simp [sliceFromIndices]
  · cases s with
    | none => left; rfl
    | some t =>
      cases h : t.assSubscript with
      | none => right; exact ⟨t, rfl, h⟩
      | some f => left; simp [setSlice, delSlice, assSlice, h]

end PyLean.TypeObj.BufC
