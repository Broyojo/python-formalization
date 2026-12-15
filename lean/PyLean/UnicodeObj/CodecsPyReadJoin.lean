import PyLean.UnicodeObj.CodecsPyReadProps

/-! `bytes.join` and `bytearray.join` over the list `self.linebuffer` (Lib/codecs.py:486, and
`self._empty_charbuffer.join(lines[1:])` at :596), as `STRINGLIB(bytes_join_lock_held)`
(Objects/stringlib/join.h:7-154) runs them: every item's buffer is taken first (the pre-pass,
:52-103), the bytes are copied through those buffers (:110-140), and the buffers are released on
every path (:146-150). -/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

/-- **`bytes`/`bytearray` `join` over a list: the whole function.** For every world, buffer hook
and state:
* one item (join.h:54-81): an exact `bytes` is taken as it is, nothing runs, no export (:55-60); a
  `bytearray` object at `p` gives a view of its whole current storage and its export count goes up
  (`bytearray_getbuffer_lock_held`, Objects/bytearrayobject.c:69-86); a user object runs its buffer
  request (`RX.buffer`, any code, in the current state): immutable bytes are taken as they are, a
  view of a `bytearray` object exports that object, and no buffer or an exception becomes
  `TypeError("sequence item i: expected a bytes-like object, T found")` (the type name cut to 80
  UTF-8 bytes) in the state the request left; a `str`, `int`, `None`, exact tuple, `True` or `False`
  raises that `TypeError` with the state unchanged;
* the pre-pass (join.h:52-103), with `sz ≤ PY_SSIZE_T_MAX` the size so far: an empty rest stops with the
  buffers taken; otherwise the item is taken, a failure stops with the buffers taken before it;
  then a total over `PY_SSIZE_T_MAX` (the item, then from the second item on the separator)
  stops with `OverflowError("join() result is too long")`, that item's buffer counted for the
  release; else the next item;
* the copy reads each view's bytes from the object as it is after the whole pre-pass (`memcpy`
  through the pointer, join.h:120-139): `len` bytes from `off`;
* the release (join.h:148-150) gives back one export per view, on success and on failure;
* `bjoin`: the pre-pass from item 0, then the release, with the joined bytes (the separator read at
  the copy) on success and the pre-pass's error on failure;
* `sep.join(arg)` for a `bytes` separator, a `bytearray` value and a `bytearray` object: `arg` is
  evaluated first, `None` raises "can only join an iterable", a list is `bjoin` with the
  separator's length; a `bytearray` object separator is exported for the whole call
  (Objects/bytearrayobject.c:2635-2637), its length read when it starts and its bytes at the copy,
  and the answer is a new `bytearray`. -/
def BytesJoinSpec : Prop :=
  ∀ (σ : Type) (X : RX (RS σ)) (s : RS σ),
    (∀ i p x, s.1.heap[p]? = some x →
      bjItem X i (.obj p "bytearray") s = (baInc p s, .ok (.view p 0 x.data.length))) ∧
    (∀ i b, bjItem X i (.bytes b) s = (s, .ok (.val b))) ∧
    (∀ i b, bjItem X i (.bytearray b) s = (s, .ok (.val b))) ∧
    (∀ i q tp, tp ≠ "bytearray" → (intOf (.obj q tp)).isNone →
      bjItem X i (.obj q tp) s = match X.buffer (.obj q tp) s with
        | (s1, .ok (some (.bytes b))) => (s1, .ok (.val b))
        | (s1, .ok (some (.view a off len))) => (baInc a s1, .ok (.view a off len))
        | (s1, .ok none) => (s1, .error (joinItemErr i (.obj q tp)))
        | (s1, .error _) => (s1, .error (joinItemErr i (.obj q tp)))) ∧
    (∀ i (t : Str), bjItem X i (.str t) s = (s, .error (joinItemErr i (.str t)))) ∧
    (∀ i n, bjItem X i (.int n) s = (s, .error (joinItemErr i (.int n)))) ∧
    (∀ i, bjItem X i .none s = (s, .error (joinItemErr i .none))) ∧
    (∀ i k xs, bjItem X i (.tuple k xs true) s = (s, .error (joinItemErr i (.tuple k xs true)))) ∧
    (∀ i, bjItem X i vTrue s = (s, .error (joinItemErr i vTrue))) ∧
    (∀ i, bjItem X i vFalse s = (s, .error (joinItemErr i vFalse))) ∧
    (∀ i v, joinItemErr i v = .typeError ("sequence item " ++ toString i ++
      ": expected a bytes-like object, " ++ String.ofList (cutUtf8 80 v.tpName.toList) ++ " found")) ∧
    (joinTooLong = .named "OverflowError" "join() result is too long") ∧
    (ssizeMaxJ = 2 ^ 63 - 1) ∧
    (∀ seplen i sz acc, bjPre X seplen i sz acc [] s = (s, (acc, none))) ∧
    (∀ seplen i sz acc v rest, sz ≤ ssizeMaxJ → bjPre X seplen i sz acc (v :: rest) s =
      match bjItem X i v s with
      | (s1, .error e) => (s1, (acc, some e))
      | (s1, .ok j) =>
        if ssizeMaxJ < sz + j.len then (s1, (acc ++ [j], some joinTooLong))
        else if i ≠ 0 ∧ ssizeMaxJ < sz + j.len + seplen then (s1, (acc ++ [j], some joinTooLong))
        else bjPre X seplen (i + 1) (if i = 0 then sz + j.len else sz + j.len + seplen)
          (acc ++ [j]) rest s1) ∧
    (∀ (b : RB) x, jbRead b (.val x) = x) ∧
    (∀ (b : RB) a off len, jbRead b (.view a off len) = ((baData b a).drop off).take len) ∧
    (∀ (b : RB) bufs, bjCopy bufs b = bufs.map (jbRead b)) ∧
    (bjRel [] s = s) ∧
    (∀ x js, bjRel (.val x :: js) s = bjRel js s) ∧
    (∀ a off len js, bjRel (.view a off len :: js) s = bjRel js (baDec a s)) ∧
    (∀ seplen sepAt items, bjoin X seplen sepAt items s =
      match bjPre X seplen 0 0 [] items s with
      | (s1, (bufs, some e)) => (bjRel bufs s1, .error e)
      | (s1, (bufs, none)) => (bjRel bufs s1, .ok ((sepAt s1.1).intercalate (bufs.map (jbRead s1.1))))) ∧
    (∀ (t : Bytes) (arg : PyS (RS σ) (Option (List Val))), joinR X (.bytes t) arg s =
      Step arg s fun s1 a => match a with
        | some items => match bjoin X t.length (fun _ => t) items s1 with
          | (s2, .ok r) => (s2, .ok (.bytes r))
          | (s2, .error e) => (s2, .error e)
        | none => (s1, .error (.typeError "can only join an iterable"))) ∧
    (∀ (t : Bytes) (arg : PyS (RS σ) (Option (List Val))), joinR X (.bytearray t) arg s =
      Step arg s fun s1 a => match a with
        | some items => match bjoin X t.length (fun _ => t) items s1 with
          | (s2, .ok r) => newBA r s2
          | (s2, .error e) => (s2, .error e)
        | none => (s1, .error (.typeError "can only join an iterable"))) ∧
    (∀ p x (arg : PyS (RS σ) (Option (List Val))), s.1.heap[p]? = some x →
      joinR X (.obj p "bytearray") arg s =
      Step arg s fun s1 a => match a with
        | some items =>
          match bjoin X (baData s1.1 p).length (fun b => (baData b p).take (baData s1.1 p).length)
            items (baInc p s1) with
          | (s2, .ok r) => newBA r (baDec p s2)
          | (s2, .error e) => (baDec p s2, .error e)
        | none => (s1, .error (.typeError "can only join an iterable")))

theorem subLt_iff {M sz l : Nat} (h : sz ≤ M) : M - sz < l ↔ M < sz + l := by omega

theorem bytesJoinSpec_proven : BytesJoinSpec := by
  intro σ X s
  refine ⟨fun i p x hx => ?_, fun _ _ => rfl, fun _ _ => rfl, fun i q tp htp hio => ?_,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => ?_, fun _ => ?_,
    fun _ _ => rfl, rfl, rfl, fun _ _ _ _ => rfl, fun seplen i sz acc v rest hsz => ?_,
    fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
    fun seplen sepAt items => ?_, fun t arg => ?_, fun t arg => ?_, fun p x arg hx => ?_⟩
  · simp only [bjItem, baAt_obj s.1 p x hx]
  · have hb : baAt s.1 (.obj q tp) = none := by simp [baAt, htp]
    simp only [Option.isNone_iff_eq_none] at hio
    simp only [bjItem, hb, hio, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bufTry]
    rcases X.buffer (.obj q tp) s with ⟨s1, e | (_ | (b | ⟨a, off, len⟩))⟩ <;> rfl
  · simp [bjItem, baAt, vTrue, intOf]
  · simp [bjItem, baAt, vFalse, intOf]
  · simp only [bjPre]
    rcases bjItem X i v s with ⟨s1, e | j⟩
    · rfl
    · simp only
      by_cases h1 : ssizeMaxJ < sz + j.len
      · have h1' : ssizeMaxJ - sz < j.len := (subLt_iff hsz).2 h1
        simp only [h1', h1, ↓reduceIte]
      · have h1' : ¬ ssizeMaxJ - sz < j.len := fun h => h1 ((subLt_iff hsz).1 h)
        have e2 := subLt_iff (l := seplen) (Nat.le_of_not_lt h1)
        simp only [h1', h1, ↓reduceIte, e2]
  · rfl
  · simp only [joinR, baAt, Step]
    rcases arg s with ⟨s1, e | (_ | items)⟩
    · rfl
    · rfl
    · simp only
      rcases bjoin X t.length (fun _ => t) items s1 with ⟨s2, e | r⟩ <;> rfl
  · simp only [joinR, baAt, Step]
    rcases arg s with ⟨s1, e | (_ | items)⟩
    · rfl
    · rfl
    · simp only
      rcases bjoin X t.length (fun _ => t) items s1 with ⟨s2, e | r⟩ <;> rfl
  · simp only [joinR, baAt_obj s.1 p x hx, Step]
    rcases arg s with ⟨s1, e | (_ | items)⟩
    · rfl
    · rfl
    · exact rfl

/-- **The copy reads through the live view.** For every world, buffer hook and state, a
`bytearray` object `obj` at `p` holding `x`, and a user object `m` (not a `bytearray`, not
`True`/`False`) whose buffer request, run in the state where `obj` is already exported, changes the
heap to a state where `obj` holds `y` of the same length (an in-place change such as `obj[0] = c`,
which an exported `bytearray` allows) and answers immutable bytes `b`: `b''.join([obj, m])` is
`y ++ b`, the bytes `obj` holds at the copy, not the `x` it held when its buffer was taken; the
export taken for `obj` is given back. When the request answers no buffer or raises (a resize of the
exported `obj` raises `BufferError` there), the join raises "sequence item 1: expected a bytes-like
object, T found" and the export is given back too. The sizes fit in `Py_ssize_t` (a type
invariant of objects in memory). -/
def JoinLiveViewSpec : Prop :=
  ∀ (σ : Type) (X : RX (RS σ)) (s : RS σ) (p : Nat) (x : BA) (q : Nat) (tp : String),
    s.1.heap[p]? = some x → tp ≠ "bytearray" → (intOf (.obj q tp)).isNone →
    (∀ (s1 : RS σ) (y : BA) (b : Bytes),
      X.buffer (.obj q tp) (baInc p s) = (s1, .ok (some (.bytes b))) →
      s1.1.heap[p]? = some y → y.data.length = x.data.length →
      x.data.length + b.length ≤ ssizeMaxJ →
      joinR X (.bytes []) (PyS.pure' (some [.obj p "bytearray", .obj q tp])) s =
        (baDec p s1, .ok (.bytes (y.data ++ b)))) ∧
    (∀ (s1 : RS σ),
      ((∃ e, X.buffer (.obj q tp) (baInc p s) = (s1, .error e)) ∨
        X.buffer (.obj q tp) (baInc p s) = (s1, .ok none)) →
      x.data.length ≤ ssizeMaxJ →
      joinR X (.bytes []) (PyS.pure' (some [.obj p "bytearray", .obj q tp])) s =
        (baDec p s1, .error (.typeError ("sequence item 1: expected a bytes-like object, " ++
          String.ofList (cutUtf8 80 tp.toList) ++ " found"))))

theorem joinLiveViewSpec_proven : JoinLiveViewSpec := by
  intro σ X s p x q tp hx htp hio
  have hit0 : bjItem X 0 (.obj p "bytearray") s = (baInc p s, .ok (.view p 0 x.data.length)) := by
    simp only [bjItem, baAt_obj s.1 p x hx]
  have hbq : ∀ (s' : RS σ), baAt s'.1 (.obj q tp) = none := by intro s'; simp [baAt, htp]
  simp only [Option.isNone_iff_eq_none] at hio
  refine ⟨fun s1 y b hbuf hy hlen hfit => ?_, fun s1 hbuf hfit => ?_⟩
  · have hit1 : bjItem X 1 (.obj q tp) (baInc p s) = (s1, .ok (.val b)) := by
      simp only [bjItem, hbq, hio, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bufTry, hbuf]
    have c1' : ¬ (ssizeMaxJ < x.data.length) := by generalize ssizeMaxJ = M at *; omega
    have c2' : ¬ (ssizeMaxJ - x.data.length < b.length) := by generalize ssizeMaxJ = M at *; omega
    have hd : baData s1.1 p = y.data := by simp only [baData, hy, Option.map_some, Option.getD_some]
    have ht : y.data.take x.data.length = y.data := by rw [← hlen, List.take_length]
    simp only [joinR, baAt, PyS.pure', bjoin, bjPre, hit0, hit1, JB.len, c1', c2',
      ↓reduceIte, ne_eq, not_true_eq_false, false_and, Nat.one_ne_zero, not_false_eq_true, true_and,
      Nat.zero_add, Nat.sub_zero, List.nil_append, List.cons_append, bjRel, bjCopy, List.length_nil]
    simp [List.intercalate, jbRead, hd, ht]
  · have hit1 : bjItem X 1 (.obj q tp) (baInc p s) = (s1, .error (joinItemErr 1 (.obj q tp))) := by
      have hb' : bufTry X (.obj q tp) (baInc p s) = (s1, .ok none) := by
        rcases hbuf with ⟨e, he⟩ | he <;> simp only [bufTry, he]
      simp only [bjItem, hbq, hio, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hb']
    have c1' : ¬ (ssizeMaxJ < x.data.length) := by generalize ssizeMaxJ = M at *; omega
    simp only [joinR, baAt, PyS.pure', bjoin, bjPre, hit0, hit1, JB.len, c1', Nat.sub_zero, ↓reduceIte, ne_eq,
      not_true_eq_false, false_and, List.nil_append, bjRel, List.foldl_cons, List.foldl_nil,
      joinItemErr, Val.tpName]
    rfl

end PyLean.UnicodeObj.CodecsPy
