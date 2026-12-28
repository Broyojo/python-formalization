import PyLean.PyIO.BufSpec4

/-!
Statements about single bodies of `Lib/_pyio.py` (CPython 3.15.2) that other specifications only
name: the loops of `BufferedReader._read_unlocked` (:1119-1125), `BufferedReader._readinto`
(:1191-1219) and `BufferedWriter._flush_unlocked` (:1303-1315), `_BufferedIOMixin.seek` (:779-783),
`BufferedWriter.truncate` (:1289-1294) and `BufferedRandom.seek` (:1430-1445). Each `XSpec'` takes
the function as an argument, and wrong functions, written by hand, are proven not to satisfy it.
-/

namespace PyLean.PyIO

open PyLean

/-! ## `BufferedReader._readinto` -/

/-- What one answer of `self.raw.readinto(buf[written:])` (:1206-1209) does to the count: the
exception it raised, nothing (`None`, 0: the end), or `v` more with the bytes that are now in the
buffer. A raw that answers an int without storing anything leaves the buffer's own bytes (`0xff`
in the model's buffer) there; a `str` is the `TypeError` of `+=`. -/
def intoAnswer : RRes → Py (Option (Int × List Nat))
  | .exc e _ _ => .error e
  | .none => .ok none
  | .count _ => .ok none
  | .data d => .ok (if d = [] then none else some (d.length, d))
  | .wrong => .error (.typeError "unsupported operand type(s) for +=: 'int' and 'str'")
  | .bad v => .ok (if v = 0 then none else some (v, []))

/-- One pass of `while written < len(buf)` (:1191-1219) for a buffer of `len` bytes that holds `buf`, `written` so
far, of either sign, with `t` the unread buffered bytes. A place in the buffer is found as slicing finds it
(`BP2.sliceAt`): a negative `written` counts from its end:
* `written >= len(buf)`: the loop ends;
* `avail = min(len(t), len(buf))` is not 0 and not the length of the slice `buf[written:written+avail]`:
  `ValueError` of the memoryview assignment, nothing consumed (possible because `avail` is bounded by the whole
  buffer, and because a negative `written` with `written + avail >= 0` makes an empty slice);
* otherwise the first `avail` bytes of `t` are stored there and consumed; a full buffer ends the loop;
* `len(buf) - written` more than `buffer_size`: one `self.raw.readinto(buf[written:])`, whose exception
  propagates and whose `None` or 0 ends the loop; its count is added, a negative one too;
* else, unless `read1` has something already, `_peek_unlocked(1)`: its exception propagates, `b''`
  ends the loop;
* `read1` with something stored ends the loop; else the next pass.

And the commonest case: a non-empty buffer that the unread bytes can fill gets exactly the first
`len` of them, they are consumed, and the raw stream is not asked. -/
def ReadintoLoopSpec
    (loop : Nat → Bool → Nat → Int → List Nat → PM (Int × List Nat)) : Prop :=
  (∀ (len : Nat) (one : Bool) (fuel : Nat) (w : Int) (out : List Nat) (R : PH) (s : BufP),
    let a := min (BP2.tail s).length len
    let w1 := w + a
    let out1 := BP2.storeAt out (BP2.sliceAt len w) ((BP2.tail s).take a)
    let s1 : BufP := { s with readPos := s.readPos + a }
    loop len one (fuel + 1) w out R s =
      if ¬ w < len then (s, .ok (w, out)) else
      if a > 0 ∧ BP2.sliceAt len (w + a) - BP2.sliceAt len w ≠ a then
        (s, .error (.valueError
          "memoryview assignment: lvalue and rvalue have different structures")) else
      if a > 0 ∧ w1 = len then (s1, .ok (w1, out1)) else
      if (len : Int) - w1 > s.size then
        match BP2.onRaw "readinto" (.readinto ((len - BP2.sliceAt len w1 : Nat) : Int))
            (fun r => r.readinto (len - BP2.sliceAt len w1)) R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok r) =>
          match intoAnswer r with
          | .error e => (s2, .error e)
          | .ok none => (s2, .ok (w1, out1))
          | .ok (some (n, d)) =>
            if one = true ∧ w1 + n ≠ 0 then (s2, .ok (w1 + n, BP2.storeAt out1 (BP2.sliceAt len w1) d))
            else loop len one fuel (w1 + n) (BP2.storeAt out1 (BP2.sliceAt len w1) d) R s2
      else if one = true ∧ w1 ≠ 0 then (s1, .ok (w1, out1))
      else match BP2.peekUnlocked 1 R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok p) => if p = [] then (s2, .ok (w1, out1)) else loop len one fuel w1 out1 R s2) ∧
  (∀ (len : Nat) (one : Bool) (fuel : Nat) (buf : List Nat) (R : PH) (s : BufP), buf.length = len → 0 < len →
      len ≤ (BP2.tail s).length →
    loop len one (fuel + 1) 0 buf R s =
      ({ s with readPos := s.readPos + len }, .ok ((len : Int), (BP2.tail s).take len)))

theorem storeAt_nil (buf : List Nat) (i : Nat) : BP2.storeAt buf i [] = buf := by simp [BP2.storeAt]

/-- The part of a pass after the copy out of the internal buffer. -/
theorem into_rest (len : Nat) (one : Bool) (fuel : Nat) (w : Int) (out : List Nat) (R : PH) (s : BufP) :
    (if (len : Int) - w > s.size then do
        let res ← BP2.onRaw "readinto" (.readinto ((len - BP2.sliceAt len w : Nat) : Int))
          (fun r => r.readinto (len - BP2.sliceAt len w))
        match res with
        | .exc e _ _ => BP2.thr e
        | .none | .count 0 | .data [] => pure (w, out)
        | .count _ => pure (w, out)
        | .wrong => BP2.thr (.typeError "unsupported operand type(s) for +=: 'int' and 'str'")
        | .bad v =>
          if v = 0 then pure (w, out) else
          if one ∧ w + v ≠ 0 then pure (w + v, out) else BP2.readintoLoop len one fuel (w + v) out
        | .data d =>
          if one ∧ w + d.length ≠ 0 then pure (w + d.length, BP2.storeAt out (BP2.sliceAt len w) d)
          else BP2.readintoLoop len one fuel (w + d.length) (BP2.storeAt out (BP2.sliceAt len w) d)
      else
        if !(one && decide (w ≠ 0)) then do
          let p ← BP2.peekUnlocked 1
          if p = [] then pure (w, out)
          else if one ∧ w ≠ 0 then pure (w, out)
          else BP2.readintoLoop len one fuel w out
        else if one ∧ w ≠ 0 then pure (w, out)
        else BP2.readintoLoop len one fuel w out : PM (Int × List Nat)) R s =
      if (len : Int) - w > s.size then
        match BP2.onRaw "readinto" (.readinto ((len - BP2.sliceAt len w : Nat) : Int))
            (fun r => r.readinto (len - BP2.sliceAt len w)) R s with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok r) =>
          match intoAnswer r with
          | .error e => (s2, .error e)
          | .ok none => (s2, .ok (w, out))
          | .ok (some (n, d)) =>
            if one = true ∧ w + n ≠ 0 then (s2, .ok (w + n, BP2.storeAt out (BP2.sliceAt len w) d))
            else BP2.readintoLoop len one fuel (w + n) (BP2.storeAt out (BP2.sliceAt len w) d) R s2
      else if one = true ∧ w ≠ 0 then (s, .ok (w, out))
      else match BP2.peekUnlocked 1 R s with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok p) =>
          if p = [] then (s2, .ok (w, out)) else BP2.readintoLoop len one fuel w out R s2 := by
  by_cases hz : (len : Int) - w > s.size
  · rw [ite_eq_left hz, ite_eq_left hz, BP2.bind_def]
    rcases BP2.onRaw "readinto" (.readinto ((len - BP2.sliceAt len w : Nat) : Int))
      (fun r => r.readinto (len - BP2.sliceAt len w)) R s with ⟨s2, e | r⟩
    · rfl
    · cases r with
      | exc e a b => rfl
      | none => rfl
      | wrong => rfl
      | count n => cases n <;> rfl
      | data d =>
        cases d with
        | nil => rfl
        | cons x d =>
          simp only [intoAnswer, reduceCtorEq, ite_false]
          split <;> rfl
      | bad v =>
        by_cases hv : v = 0
        · subst hv; rfl
        · simp only [intoAnswer, hv, ite_false]
          rw [storeAt_nil]
          split <;> rfl
  · rw [ite_eq_right hz, ite_eq_right hz]
    by_cases ho : one = true ∧ w ≠ 0
    · have : (!(one && decide (w ≠ 0))) = false := by simp [ho.1, ho.2]
      rw [this, ite_eq_left ho]
      simp only [Bool.false_eq_true, ite_false, ite_eq_left ho]
      rfl
    · have : (!(one && decide (w ≠ 0))) = true := by
        cases one <;> simp_all
      rw [this]
      simp only [ite_true, ite_eq_right ho, BP2.bind_def]
      rcases BP2.peekUnlocked 1 R s with ⟨s2, e | p⟩
      · rfl
      · dsimp only
        split <;> rfl

theorem readintoLoopSpec_step (len : Nat) (one : Bool) (fuel : Nat) (w : Int) (out : List Nat)
    (R : PH) (s : BufP) :
    let a := min (BP2.tail s).length len
    let w1 := w + a
    let out1 := BP2.storeAt out (BP2.sliceAt len w) ((BP2.tail s).take a)
    let s1 : BufP := { s with readPos := s.readPos + a }
    BP2.readintoLoop len one (fuel + 1) w out R s =
      if ¬ w < len then (s, .ok (w, out)) else
      if a > 0 ∧ BP2.sliceAt len (w + a) - BP2.sliceAt len w ≠ a then
        (s, .error (.valueError
          "memoryview assignment: lvalue and rvalue have different structures")) else
      if a > 0 ∧ w1 = len then (s1, .ok (w1, out1)) else
      if (len : Int) - w1 > s.size then
        match BP2.onRaw "readinto" (.readinto ((len - BP2.sliceAt len w1 : Nat) : Int))
            (fun r => r.readinto (len - BP2.sliceAt len w1)) R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok r) =>
          match intoAnswer r with
          | .error e => (s2, .error e)
          | .ok none => (s2, .ok (w1, out1))
          | .ok (some (n, d)) =>
            if one = true ∧ w1 + n ≠ 0 then (s2, .ok (w1 + n, BP2.storeAt out1 (BP2.sliceAt len w1) d))
            else BP2.readintoLoop len one fuel (w1 + n) (BP2.storeAt out1 (BP2.sliceAt len w1) d) R s2
      else if one = true ∧ w1 ≠ 0 then (s1, .ok (w1, out1))
      else match BP2.peekUnlocked 1 R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok p) =>
          if p = [] then (s2, .ok (w1, out1)) else BP2.readintoLoop len one fuel w1 out1 R s2 := by
  intro a w1 out1 s1
  by_cases hw : w < len
  · rw [ite_eq_right (by simpa using hw)]
    by_cases ha : a > 0 ∧ BP2.sliceAt len (w + a) - BP2.sliceAt len w ≠ a
    · rw [ite_eq_left ha]
      have ha' : min (BP2.tail s).length len > 0 ∧ BP2.sliceAt len (w + (min (BP2.tail s).length len : Nat)) - BP2.sliceAt len w ≠ min (BP2.tail s).length len := ha
      have h0 := ha'.1
      have h1 := ha'.2
      simp only [BP2.readintoLoop, hw, ite_true, BP2.bind_def, BP2.get, h0, h1, ne_eq, not_false_eq_true, and_self, BP2.thr]
    · rw [ite_eq_right ha]
      have ha' : ¬ (min (BP2.tail s).length len > 0 ∧ BP2.sliceAt len (w + (min (BP2.tail s).length len : Nat)) - BP2.sliceAt len w ≠ min (BP2.tail s).length len) := ha
      by_cases h0 : min (BP2.tail s).length len > 0
      · have h0' : a > 0 := h0
        have h1 : BP2.sliceAt len (w + (min (BP2.tail s).length len : Nat)) - BP2.sliceAt len w = min (BP2.tail s).length len :=
          Classical.not_not.1 fun h => ha' ⟨h0, h⟩
        simp only [BP2.readintoLoop, hw, ite_true, BP2.bind_def, BP2.get, h1, ne_eq, not_true_eq_false, and_false, ite_false,
          h0, BP2.mod, h0', true_and]
        by_cases hq : w + ((min (BP2.tail s).length len : Nat) : Int) = len
        · have hq' : w1 = len := hq
          rw [ite_eq_left hq, ite_eq_left hq']; rfl
        · have hq' : ¬ w1 = len := hq
          rw [ite_eq_right hq, ite_eq_right hq']
          simp only [BP2.bind_def, BP2.get]
          exact into_rest len one fuel w1 out1 R s1
      · have h0' : ¬ a > 0 := h0
        have e0 : a = 0 := by simp only [a]; omega
        have e1 : w1 = w := by simp only [w1, e0]; omega
        have e2 : out1 = out := by simp only [out1, e0, List.take_zero, storeAt_nil]
        have e3 : s1 = s := by simp [s1, e0]
        rw [e1, e2, e3]
        simp only [BP2.readintoLoop, hw, ite_true, BP2.bind_def, BP2.get, ha', ite_false,
          h0, h0', false_and]
        exact into_rest len one fuel w out R s
  · rw [ite_eq_left hw, BP2.readintoLoop, ite_eq_right hw]; rfl

/-- The property of the mirrored loop. -/
def ReadintoLoopWhole : Prop := ReadintoLoopSpec BP2.readintoLoop

theorem readintoLoopSpec_proven : ReadintoLoopWhole := by
  refine ⟨readintoLoopSpec_step, fun len one fuel buf R s hb h0 h => ?_⟩
  have ha : min (BP2.tail s).length len = len := by omega
  have := readintoLoopSpec_step len one fuel 0 buf R s
  simp only [ha] at this
  have hs : BP2.sliceAt len 0 = 0 := by simp [BP2.sliceAt]
  have hs1 : BP2.sliceAt len (0 + (len : Int)) = len := by
    unfold BP2.sliceAt; rw [if_neg (by omega)]; omega
  rw [this, ite_eq_right (by omega), ite_eq_right (by rw [hs, hs1]; simp), ite_eq_left ⟨h0, by omega⟩]
  have : ((BP2.tail s).take len).length = len := by simp; omega
  simp [hs, BP2.storeAt, hb, List.drop_eq_nil_of_le, Nat.min_eq_left h]

/-! ## `BufferedRandom.seek` -/

/-- `BufferedRandom.seek(pos, whence)` (:1430-1445), for every position, `whence`, state and raw
stream: a `whence` outside `valid_seek_flags` is `ValueError('invalid whence value')` with no call;
`self.flush()` (`BufFlushSpec`), its exception propagating; when there are bytes in the read buffer
(read or unread), under the read lock one `self.raw.seek(self._read_pos - len(self._read_buf), 1)`,
whose exception propagates with the lock released and the read buffer kept, and whose answer is not
looked at; then one `self.raw.seek(pos, whence)`, whose exception propagates with the read buffer
kept; then the read buffer is emptied under the lock; only then the answer is compared with 0: a
`str` is the `TypeError`, a negative int `OSError('seek() returned invalid position')`, and any
other int is returned. A lock that is already held hangs the thread. -/
def RandomSeekSpec (seek : Int → Int → PM Val) : Prop :=
  ∀ (p w : Int) (R : PH) (s : BufP), s.kind = 2 →
    let tail := fun (s : BufP) => (match BP2.rawSeekRaw p w R s with
      | (s3, .error e) => (s3, .error e)
      | (s3, .ok a) =>
        if s3.rl then ({ s3 with hung := true }, .error hangErr) else
        let s4 : BufP := { s3 with readBuf := [], readPos := 0 }
        match a with
        | .wrong => (s4, .error (strLtErr "<"))
        | .int r => if r < 0 then (s4, .error (osError "seek() returned invalid position"))
          else (s4, .ok (.int r)) : BufP × Py Val)
    (w ≠ 0 → w ≠ 1 → w ≠ 2 → w ≠ 3 → w ≠ 4 → seek p w R s =
      (s, .error (.valueError "invalid whence value"))) ∧
    (w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 → seek p w R s =
      match BP2.flush R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok _) =>
        if s1.readBuf = [] then tail s1 else
        if s1.rl then ({ s1 with hung := true }, .error hangErr) else
        match BP2.rawSeekRaw ((s1.readPos : Int) - s1.readBuf.length) 1 R { s1 with rl := true } with
        | (s2, .error e) => ({ s2 with rl := false }, .error e)
        | (s2, .ok _) => tail { s2 with rl := false })

/-- The property of the mirrored method. -/
def RandomSeekWhole : Prop := RandomSeekSpec BP2.seek

theorem randomSeekSpec_proven : RandomSeekWhole := by
  intro p w R s hk tail
  have ht : ∀ s : BufP, (do
      let r ← BP2.rawSeekRaw p w
      BP2.withLock false BP2.resetRead
      match r with
      | .wrong => BP2.thr (strLtErr "<")
      | .int r =>
        if r < 0 then BP2.thr (osError "seek() returned invalid position")
        pure (.int r) : PM Val) R s = tail s := by
    intro s
    simp only [BP2.bind_def, tail, withLock_r]
    rcases BP2.rawSeekRaw p w R s with ⟨s3, e | a⟩
    · rfl
    · by_cases hr : s3.rl = true
      · simp only [hr, ite_true]
      · have hr' : s3.rl = false := by simpa using hr
        simp only [hr, ite_false, BP2.resetRead, BP2.mod]
        cases a with
        | wrong => simp [BP2.thr, hr']
        | int r => by_cases h0 : r < 0 <;> simp [h0, BP2.thr, BP2.bind_def, BP2.pure_def, hr']
  refine ⟨fun h0 h1 h2 h3 h4 => ?_, fun hw => ?_⟩
  · have : BP2.validWhence w = false := by simp [BP2.validWhence, h0, h1, h2, h3, h4]
    simp [BP2.seek, this, BP2.bind_def, BP2.thr]
  · have hv : BP2.validWhence w = true := by
      rcases hw with h | h | h | h | h <;> subst h <;> rfl
    have k0 : ¬ s.kind = 0 := by omega
    have k1 : ¬ s.kind = 1 := by omega
    simp only [BP2.seek, hv, Bool.not_true, Bool.false_eq_true, ite_false, BP2.bind_def, BP2.pure_def,
      BP2.get, k0, k1]
    rcases BP2.flush R s with ⟨s1, e | v⟩
    · rfl
    · by_cases hb : s1.readBuf = []
      · simp only [hb, ne_eq, not_true_eq_false, ite_false, ite_true, BP2.pure_def]
        exact ht s1
      · simp only [hb, ne_eq, not_false_eq_true, ite_false, ite_true, BP2.bind_def, withLock_r]
        by_cases hr : s1.rl = true
        · rw [ite_eq_left hr, ite_eq_left hr]
        · rw [ite_eq_right hr, ite_eq_right hr]
          simp only [BP2.get]
          rcases BP2.rawSeekRaw ((s1.readPos : Int) - s1.readBuf.length) 1 R _ with ⟨s2, e | v⟩
          · rfl
          · exact ht _

end PyLean.PyIO
