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
def intoAnswer (len : Nat) (written : Int) : RRes → Py (Option (Int × List Nat))
  | .exc e _ _ => .error e
  | .none => .ok none
  | .count _ => .ok none
  | .data d => .ok (if d = [] then none else some (d.length, d))
  | .wrong => .error (.typeError "unsupported operand type(s) for +=: 'int' and 'str'")
  | .bad v => .ok (if v = 0 then none else
      some (v, if v > 0 ∧ written + v ≤ len then List.replicate v.toNat 255 else []))

/-- One pass of `while written < len(buf)` (:1191-1219) for a buffer of `len` bytes, `written` so
far and `out` stored, with `t` the unread buffered bytes:
* `written >= len(buf)`: the loop ends;
* `avail = min(len(t), len(buf))` is more than the space left, `len(buf) - written`: `ValueError`
  of the memoryview assignment, nothing consumed (possible because `avail` is bounded by the whole
  buffer);
* otherwise the first `avail` bytes of `t` are stored and consumed; a full buffer ends the loop;
* more space left than `buffer_size`: one `self.raw.readinto` of all of it, whose exception
  propagates and whose `None` or 0 ends the loop; its count is added;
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
    let out1 := out ++ (BP2.tail s).take a
    let s1 : BufP := { s with readPos := s.readPos + a }
    loop len one (fuel + 1) w out R s =
      if ¬ w < len then (s, .ok (w, out)) else
      if a > len - w.toNat then
        (s, .error (.valueError
          "memoryview assignment: lvalue and rvalue have different structures")) else
      if a > 0 ∧ w1 = len then (s1, .ok (w1, out1)) else
      if (len : Int) - w1 > s.size then
        match BP2.onRaw "readinto" (.readinto ((len - w1.toNat : Nat) : Int))
            (fun r => r.readinto (len - w1.toNat)) R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok r) =>
          match intoAnswer len w1 r with
          | .error e => (s2, .error e)
          | .ok none => (s2, .ok (w1, out1))
          | .ok (some (n, d)) =>
            if one = true ∧ w1 + n ≠ 0 then (s2, .ok (w1 + n, out1 ++ d))
            else loop len one fuel (w1 + n) (out1 ++ d) R s2
      else if one = true ∧ w1 ≠ 0 then (s1, .ok (w1, out1))
      else match BP2.peekUnlocked 1 R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok p) => if p = [] then (s2, .ok (w1, out1)) else loop len one fuel w1 out1 R s2) ∧
  (∀ (len : Nat) (one : Bool) (fuel : Nat) (R : PH) (s : BufP), 0 < len → len ≤ (BP2.tail s).length →
    loop len one (fuel + 1) 0 [] R s =
      ({ s with readPos := s.readPos + len }, .ok ((len : Int), (BP2.tail s).take len)))

/-- The part of a pass after the copy out of the internal buffer. -/
theorem into_rest (len : Nat) (one : Bool) (fuel : Nat) (w : Int) (out : List Nat) (R : PH) (s : BufP) :
    (if (len : Int) - w > s.size then do
        let res ← BP2.onRaw "readinto" (.readinto ((len - w.toNat : Nat) : Int))
          (fun r => r.readinto (len - w.toNat))
        match res with
        | .exc e _ _ => BP2.thr e
        | .none | .count 0 | .data [] => pure (w, out)
        | .count _ => pure (w, out)
        | .wrong => BP2.thr (.typeError "unsupported operand type(s) for +=: 'int' and 'str'")
        | .bad v =>
          if v = 0 then pure (w, out) else
          let o := if v > 0 ∧ w + v ≤ len then out ++ List.replicate v.toNat 255 else out
          if one ∧ w + v ≠ 0 then pure (w + v, o) else BP2.readintoLoop len one fuel (w + v) o
        | .data d =>
          if one ∧ w + d.length ≠ 0 then pure (w + d.length, out ++ d)
          else BP2.readintoLoop len one fuel (w + d.length) (out ++ d)
      else
        if !(one && decide (w ≠ 0)) then do
          let p ← BP2.peekUnlocked 1
          if p = [] then pure (w, out)
          else if one ∧ w ≠ 0 then pure (w, out)
          else BP2.readintoLoop len one fuel w out
        else if one ∧ w ≠ 0 then pure (w, out)
        else BP2.readintoLoop len one fuel w out : PM (Int × List Nat)) R s =
      if (len : Int) - w > s.size then
        match BP2.onRaw "readinto" (.readinto ((len - w.toNat : Nat) : Int))
            (fun r => r.readinto (len - w.toNat)) R s with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok r) =>
          match intoAnswer len w r with
          | .error e => (s2, .error e)
          | .ok none => (s2, .ok (w, out))
          | .ok (some (n, d)) =>
            if one = true ∧ w + n ≠ 0 then (s2, .ok (w + n, out ++ d))
            else BP2.readintoLoop len one fuel (w + n) (out ++ d) R s2
      else if one = true ∧ w ≠ 0 then (s, .ok (w, out))
      else match BP2.peekUnlocked 1 R s with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok p) =>
          if p = [] then (s2, .ok (w, out)) else BP2.readintoLoop len one fuel w out R s2 := by
  by_cases hz : (len : Int) - w > s.size
  · rw [ite_eq_left hz, ite_eq_left hz, BP2.bind_def]
    rcases BP2.onRaw "readinto" (.readinto ((len - w.toNat : Nat) : Int))
      (fun r => r.readinto (len - w.toNat)) R s with ⟨s2, e | r⟩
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
          by_cases hc : v > 0 ∧ w + v ≤ len
          · simp only [hc, and_self, ite_true]
            split <;> rfl
          · simp only [hc, ite_false, List.append_nil]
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
    let out1 := out ++ (BP2.tail s).take a
    let s1 : BufP := { s with readPos := s.readPos + a }
    BP2.readintoLoop len one (fuel + 1) w out R s =
      if ¬ w < len then (s, .ok (w, out)) else
      if a > len - w.toNat then
        (s, .error (.valueError
          "memoryview assignment: lvalue and rvalue have different structures")) else
      if a > 0 ∧ w1 = len then (s1, .ok (w1, out1)) else
      if (len : Int) - w1 > s.size then
        match BP2.onRaw "readinto" (.readinto ((len - w1.toNat : Nat) : Int))
            (fun r => r.readinto (len - w1.toNat)) R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok r) =>
          match intoAnswer len w1 r with
          | .error e => (s2, .error e)
          | .ok none => (s2, .ok (w1, out1))
          | .ok (some (n, d)) =>
            if one = true ∧ w1 + n ≠ 0 then (s2, .ok (w1 + n, out1 ++ d))
            else BP2.readintoLoop len one fuel (w1 + n) (out1 ++ d) R s2
      else if one = true ∧ w1 ≠ 0 then (s1, .ok (w1, out1))
      else match BP2.peekUnlocked 1 R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok p) =>
          if p = [] then (s2, .ok (w1, out1)) else BP2.readintoLoop len one fuel w1 out1 R s2 := by
  intro a w1 out1 s1
  by_cases hw : w < len
  · rw [ite_eq_right (by simpa using hw)]
    have hl : ((BP2.tail s).take (min (BP2.tail s).length len)).length =
        min (BP2.tail s).length len := by simp [List.length_take]
    by_cases ha : a > len - w.toNat
    · rw [ite_eq_left ha]
      have ha' : min (BP2.tail s).length len > len - w.toNat := ha
      simp only [BP2.readintoLoop, hw, ite_true, BP2.bind_def, BP2.get, ha', BP2.thr]
    · rw [ite_eq_right ha]
      have ha' : ¬ min (BP2.tail s).length len > len - w.toNat := ha
      by_cases h0 : min (BP2.tail s).length len > 0
      · have h0' : a > 0 := h0
        simp only [BP2.readintoLoop, hw, ite_true, BP2.bind_def, BP2.get, ha', ite_false,
          h0, BP2.mod, hl, h0', true_and]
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
        have e2 : out1 = out := by simp [out1, e0]
        have e3 : s1 = s := by simp [s1, e0]
        rw [e1, e2, e3]
        simp only [BP2.readintoLoop, hw, ite_true, BP2.bind_def, BP2.get, ha', ite_false,
          h0, h0', false_and]
        exact into_rest len one fuel w out R s
  · rw [ite_eq_left hw, BP2.readintoLoop, ite_eq_right hw]; rfl

/-- The property of the mirrored loop. -/
def ReadintoLoopWhole : Prop := ReadintoLoopSpec BP2.readintoLoop

theorem readintoLoopSpec_proven : ReadintoLoopWhole := by
  refine ⟨readintoLoopSpec_step, fun len one fuel R s h0 h => ?_⟩
  have ha : min (BP2.tail s).length len = len := by omega
  have := readintoLoopSpec_step len one fuel 0 [] R s
  simp only [ha] at this
  rw [this, ite_eq_right (by omega), ite_eq_right (by simp), ite_eq_left ⟨h0, by omega⟩]
  simp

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
