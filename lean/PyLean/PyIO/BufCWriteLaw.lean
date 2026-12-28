import PyLean.PyIO.BufCWrite

/-! `_io_BufferedWriter_write_impl` (Modules/_io/bufferedio.c:2087-2234): its steps in order for every
state, raw stream and handler, and the law about the bytes for a quiet writer (PyIO/BufCWrite.lean). -/

namespace PyLean.PyIO

open PyLean

namespace BC2

/-- An initialized writer, no method of it running, whose raw stream is open and quiet. -/
structure ReadyW (m : Int) (s : BufS) : Prop where
  ok : s.ok = true
  free : s.locked = false
  cs : s.raw.cs = []
  opened : s.raw.closed = false
  quiet : QuietW m s
  sound : SoundW s

/-- A fresh buffer starts at 0 (:2112-2115). -/
def startPos (s : BufS) : BufS :=
  if validRead s = false ∧ validWrite s = false then { s with pos := 0, rawPos := 0 } else s

/-- The argument put into the buffer at `pos` (:2117-2128). -/
def buffered (s : BufS) (b : List Nat) : BufS :=
  let t := { s with buffer := writeAt s.buffer s.pos.toNat b, writePos := if validWrite s = false ∨ s.writePos > s.pos then s.pos else s.writePos }
  let u := adjust t (s.pos + b.length)
  { u with writeEnd := if u.pos > u.writeEnd then u.pos else u.writeEnd }

/-- What is left of the argument put at the start of the emptied buffer (:2216-2226). -/
def keepRest (s : BufS) (b : List Nat) (written remaining : Int) : BufS :=
  let t := { s with readEnd := if s.readable then -1 else s.readEnd, buffer := if remaining > 0 then writeAt s.buffer 0 (b.drop written.toNat) else s.buffer,
                    writePos := 0, writeEnd := remaining }
  { adjust t remaining with rawPos := 0 }

/-- After the flush: the raw is moved to where the object is (:2175-2181), then the loop, then the rest. -/
def writeOut (b : List Nat) (R : CH) (s : BufS) : BufS × Py Val :=
  let after := fun s => match writeLoop b (fuelOf s + b.length) 0 b.length R s with
    | (t, .error e) => (t, .error e)
    | (t, .ok (written, remaining)) =>
      (keepRest t b written remaining, .ok (.int (written + (if remaining > 0 then remaining else 0))))
  if rawOffset s = 0 then after s
  else match rawSeek (-rawOffset s) 1 R s with
    | (t, .error e) => (t, .error e)
    | (t, .ok _) => after { t with rawPos := t.rawPos - rawOffset s }

/-- One pass of the loop `f` of `write` (:2184-2215), for a positive buffer size. -/
def WriteLoopOf (f : List Nat → Nat → Int → Int → BM (Int × Int)) : Prop :=
  ∀ (b : List Nat) (fuel : Nat) (w rem : Int) (R : CH) (s : BufS), 0 < s.size →
    -- what fits in the buffer is left for it
    (rem < s.size → f b (fuel + 1) w rem R s = (s, .ok (w, rem))) ∧
    (s.size ≤ rem →
      let c := rawWrite none none (b.drop w.toNat) (fuelOf s) R s
      (∀ t e, c = (t, .error e) → f b (fuel + 1) w rem R s = (t, .error e)) ∧
      -- `None`: with more than a buffer left it is filled, and the count of all bytes taken or kept is raised
      (∀ t, c = (t, .ok (-2)) → t.hasBuf = true → 0 < t.size → t.size < rem →
        f b (fuel + 1) w rem R s =
          ({ adjust { t with buffer := writeAt t.buffer 0 ((b.drop w.toNat).take t.size.toNat), rawPos := 0 } t.size with writeEnd := t.size },
            .error (blocking (w + t.size)))) ∧
      (∀ t, c = (t, .ok (-2)) → rem ≤ t.size → f b (fuel + 1) w rem R s = (t, .ok (w, rem))) ∧
      -- a count: signals are looked at, and the loop goes on after the bytes taken
      (∀ t n, c = (t, .ok n) → n ≠ -2 →
        (∀ u e, checkSignals R t = (u, .error e) → f b (fuel + 1) w rem R s = (u, .error e)) ∧
        (∀ u, checkSignals R t = (u, .ok ()) → f b (fuel + 1) w rem R s = f b fuel (w + n) (rem - n) R u)))

def WriteOf (f body : List Nat → BM Val) : Prop :=
  -- initialized, then the lock, and `closed` is read under it
  (∀ (b : List Nat) (R : CH) (s : BufS), s.ok = false → f b R s = (s, .error (initErr s))) ∧
  (∀ (b : List Nat) (R : CH) (s : BufS), s.ok = true → f b R s = locked (body b) R s) ∧
  (∀ (b : List Nat) (R : CH) (s t : BufS) (e : PyExc), isClosed R s = (t, .error e) → body b R s = (t, .error e)) ∧
  (∀ (b : List Nat) (R : CH) (s t : BufS), isClosed R s = (t, .ok true) →
    body b R s = (t, .error (.valueError "write to closed file"))) ∧
  (∀ (b : List Nat) (R : CH) (s t : BufS), isClosed R s = (t, .ok false) → t.hasBuf = true →
    let u := startPos t
    -- it fits and does not fill the buffer: no call of the raw stream
    ((b.length : Int) ≤ u.size - u.pos ∧ (b.length : Int) < u.size → body b R s = (buffered u b, .ok (.int b.length))) ∧
    -- else the buffer is written first; a failure of that is looked at (`BlockedWriteCSpec`)
    (¬ ((b.length : Int) ≤ u.size - u.pos ∧ (b.length : Int) < u.size) →
      (∀ v e, flushUnlocked R { u with rawExc := none } = (v, .error e) → v.crashed = false →
        body b R s = afterFlushErr b e R v) ∧
      (∀ v, flushUnlocked R { u with rawExc := none } = (v, .ok ()) → v.crashed = false → v.hasBuf = true →
        (∀ w x, writeOut b R v = (w, x) → w.hasBuf = true → body b R s = (w, x))))) ∧
  -- a quiet writer: no byte is lost or doubled, and the outcome counts the bytes taken over
  (∀ (m : Int) (b : List Nat) (R : CH) (s : BufS), ReadyW m s → (b.length : Int) ≤ m →
    ∃ t w, ∃ k : Nat, ReadyW m t ∧ k ≤ b.length ∧ Put (s.raw.enter .closed).1 t.raw w ∧ w ++ pend t = pend s ++ b.take k ∧
      ((f b R s = (t, .ok (.int b.length)) ∧ k = b.length) ∨
       (f b R s = (t, .error (blocking k)) ∧ k < b.length ∧ (pend t).length = s.size) ∨
       (∃ e, f b R s = (t, .error e) ∧ WriteErr s.raw e ∧ (k = 0 ∨ pend t = []))))

theorem pend_len {m : Int} {s : BufS} (q : QuietW m s) (so : SoundW s) (h : s.writeEnd ≠ -1) :
    (pend s).length = (s.writeEnd - s.writePos).toNat := by
  have := q.len
  rcases so with h' | ⟨h0, h1, h2, _, _⟩
  · exact absurd h' h
  · unfold pend; rw [if_neg h]; simp [slice]; omega

theorem writeLoop_spec : WriteLoopOf writeLoop := by
  intro b fuel w rem R s hs
  refine ⟨fun h => ?_, fun h => ⟨fun t e hc => ?_, fun t hc hb ht hr => ?_, fun t hc hr => ?_, fun t n hc hn => ⟨fun u e hu => ?_, fun u hu => ?_⟩⟩⟩
  all_goals (conv => lhs; unfold writeLoop)
  all_goals simp only [bind_def, get_apply]
  · rw [if_neg (by omega)]; rfl
  all_goals (
    rw [if_pos h]
    have hh : ¬ (rem = 0 ∧ s.size ≤ 0 ∧ s.raw.ws = [] ∧ s.raw.closed = false ∧ s.rawNull = false ∧ s.raw.hooks.all (·.1 ≤ s.raw.tick) = true) := by omega
    simp only [if_neg hh, bind_def, hc, get_apply, pure_apply])
  · rw [if_pos trivial, if_pos (by omega)]
    exact keepFull (b.drop w.toNat) w R t hb ht
  · rw [if_pos trivial, if_neg (by omega)]; rfl
  · rw [if_neg hn]; simp only [bind_def, hu]
  · rw [if_neg hn]; simp only [bind_def, hu]

/-- `write` under the lock, from the test whether the argument fits. -/
def writeFrom (b : List Nat) : BM Val := do
  let s ← get
  let avail := s.size - s.pos
  let len : Int := b.length
  if len ≤ avail ∧ len < s.size then
    bufCopy s.pos len
    mod fun s => { s with buffer := writeAt s.buffer s.pos.toNat b }
    if !validWrite s || decide (s.writePos > s.pos) then mod fun s => { s with writePos := s.pos }
    mod fun s => adjust s (s.pos + len)
    mod fun s => if s.pos > s.writeEnd then { s with writeEnd := s.pos } else s
    pure (.int len)
  else
    mod fun s => { s with rawExc := none }
    let r ← attempt flushUnlocked
    match r with
    | .error e => afterFlushErr b e
    | .ok () =>
      let s ← get
      let offset := rawOffset s
      if offset ≠ 0 then
        let _ ← rawSeek (-offset) 1
        mod fun s => { s with rawPos := s.rawPos - offset }
      let s ← get
      let (written, remaining) ← writeLoop b (fuelOf s + b.length) 0 len
      let s ← get
      if s.readable then resetRead
      if remaining > 0 then
        bufCopy 0 remaining
        mod fun s => { s with buffer := writeAt s.buffer 0 (b.drop written.toNat) }
      mod fun s => { s with writePos := 0, writeEnd := remaining }
      mod fun s => adjust s remaining
      mod fun s => { s with rawPos := 0 }
      pure (.int (written + (if remaining > 0 then remaining else 0)))

theorem writeLocked_from (b : List Nat) (R : CH) (s t : BufS) (h : isClosed R s = (t, .ok false)) :
    writeLocked b R s = writeFrom b R (startPos t) := by
  unfold writeLocked
  rw [bind_of_ok h]
  simp only [Bool.false_eq_true, if_false]
  rw [bind_of_ok (get_apply R t)]
  unfold startPos
  by_cases hc : validRead t = false ∧ validWrite t = false
  · rw [if_pos hc, if_pos (by simp [hc])]; rfl
  · rw [if_neg hc, if_neg (by revert hc; cases validRead t <;> cases validWrite t <;> simp)]; rfl

theorem writeFrom_fits (b : List Nat) (R : CH) (u : BufS) (hb : u.hasBuf = true)
    (h : (b.length : Int) ≤ u.size - u.pos ∧ (b.length : Int) < u.size) :
    writeFrom b R u = (buffered u b, .ok (.int b.length)) := by
  unfold writeFrom
  rw [bind_of_ok (get_apply R u), if_pos h, bind_of_ok (bufCopy_ok _ _ R u hb)]
  unfold buffered
  by_cases hc : validWrite u = false ∨ u.writePos > u.pos
  · rw [if_pos hc]
    have hc' : (!validWrite u || decide (u.writePos > u.pos)) = true := by
      rcases hc with hc | hc <;> simp [hc]
    simp only [hc', if_true, bind_def, mod, pure_apply]
    split <;> rfl
  · rw [if_neg hc]
    have hc' : (!validWrite u || decide (u.writePos > u.pos)) = false := by
      revert hc; cases validWrite u <;> simp
    simp only [hc', Bool.false_eq_true, if_false, bind_def, mod, pure_apply]
    split <;> rfl

theorem writeFrom_flushErr (b : List Nat) (R : CH) (u v : BufS) (e : PyExc)
    (h : ¬ ((b.length : Int) ≤ u.size - u.pos ∧ (b.length : Int) < u.size))
    (hf : flushUnlocked R { u with rawExc := none } = (v, .error e)) (hc : v.crashed = false) :
    writeFrom b R u = afterFlushErr b e R v := by
  unfold writeFrom
  rw [bind_of_ok (get_apply R u), if_neg h]
  have ha : attempt flushUnlocked R { u with rawExc := none } = (v, .ok (.error e)) := by
    unfold attempt; rw [hf]; simp [hc]
  simp only [bind_def, mod]
  rw [ha]

theorem adjust_hasBuf (s : BufS) (n : Int) : (adjust s n).hasBuf = s.hasBuf := by unfold adjust; dsimp only; split <;> rfl

/-- What runs after the loop. -/
theorem rest_run (b : List Nat) (written remaining : Int) (R : CH) (t : BufS) (hb : t.hasBuf = true) :
    (do let s ← get
        if s.readable then resetRead
        if remaining > 0 then
          bufCopy 0 remaining
          mod fun s => { s with buffer := writeAt s.buffer 0 (b.drop written.toNat) }
        mod fun s => { s with writePos := 0, writeEnd := remaining }
        mod fun s => adjust s remaining
        mod fun s => { s with rawPos := 0 }
        pure (.int (written + (if remaining > 0 then remaining else 0))) : BM Val) R t =
      (keepRest t b written remaining, .ok (.int (written + (if remaining > 0 then remaining else 0)))) := by
  have hc : ∀ (t : BufS), t.hasBuf = true → bufCopy 0 remaining R t = (t, .ok ()) := fun t h => bufCopy_ok _ _ R t h
  unfold keepRest
  rw [bind_of_ok (get_apply R t)]
  rcases hr : t.readable <;> by_cases hz : remaining > 0
  · simp only [hz, if_true, if_false, bind_def, mod, pure_apply, Bool.false_eq_true]
    rw [hc _ (by exact hb)]
    first | rfl | (simp only [hr, if_true, if_false, Bool.false_eq_true]; rfl) | (simp only [hr, if_true, if_false, Bool.false_eq_true])
  · simp only [hz, if_false, bind_def, mod, pure_apply, Bool.false_eq_true]
    first | rfl | (simp only [hr, if_true, if_false, Bool.false_eq_true]; rfl) | (simp only [hr, if_true, if_false, Bool.false_eq_true])
  · simp only [hz, if_true, bind_def, resetRead, mod, pure_apply]
    rw [hc _ (by exact hb)]
    first | rfl | (simp only [hr, if_true, if_false, Bool.false_eq_true]; rfl) | (simp only [hr, if_true, if_false, Bool.false_eq_true])
  · simp only [hz, if_true, if_false, bind_def, resetRead, mod, pure_apply]
    first | rfl | (simp only [hr, if_true, if_false, Bool.false_eq_true]; rfl) | (simp only [hr, if_true, if_false, Bool.false_eq_true])

theorem writeFrom_out (b : List Nat) (R : CH) (u v w : BufS) (x : Py Val)
    (h : ¬ ((b.length : Int) ≤ u.size - u.pos ∧ (b.length : Int) < u.size))
    (hf : flushUnlocked R { u with rawExc := none } = (v, .ok ())) (hc : v.crashed = false)
    (hx : writeOut b R v = (w, x)) (hw : w.hasBuf = true) : writeFrom b R u = (w, x) := by
  have after : ∀ v1 : BufS, (match writeLoop b (fuelOf v1 + b.length) 0 b.length R v1 with
      | (t, .error e) => (t, .error e)
      | (t, .ok (written, remaining)) =>
        (keepRest t b written remaining, .ok (.int (written + (if remaining > 0 then remaining else 0))))) = (w, x) →
      (do let s ← get
          let (written, remaining) ← writeLoop b (fuelOf s + b.length) 0 b.length
          let s ← get
          if s.readable then resetRead
          if remaining > 0 then
            bufCopy 0 remaining
            mod fun s => { s with buffer := writeAt s.buffer 0 (b.drop written.toNat) }
          mod fun s => { s with writePos := 0, writeEnd := remaining }
          mod fun s => adjust s remaining
          mod fun s => { s with rawPos := 0 }
          pure (.int (written + (if remaining > 0 then remaining else 0))) : BM Val) R v1 = (w, x) := by
    intro v1 h1
    rw [bind_of_ok (get_apply R v1)]
    rcases hl : writeLoop b (fuelOf v1 + b.length) 0 b.length R v1 with ⟨t, e | ⟨written, remaining⟩⟩
    · rw [hl] at h1; rw [bind_err hl]; exact h1
    · rw [hl] at h1; rw [bind_of_ok hl]
      have hb : t.hasBuf = true := by
        injection h1 with h1 _
        have : (keepRest t b written remaining).hasBuf = t.hasBuf := by
          unfold keepRest; exact adjust_hasBuf _ _
        rw [← this, h1]; exact hw
      exact (rest_run b written remaining R t hb).trans h1
  unfold writeFrom
  rw [bind_of_ok (get_apply R u), if_neg h]
  have ha : attempt flushUnlocked R { u with rawExc := none } = (v, .ok (.ok ())) := by
    unfold attempt; rw [hf]; simp [hc]
  rw [bind_of_ok (rfl : mod (fun s => { s with rawExc := none }) R u = ({ u with rawExc := none }, .ok ())), bind_of_ok ha]
  dsimp only
  rw [bind_of_ok (get_apply R v)]
  unfold writeOut at hx
  by_cases ho : rawOffset v = 0
  · rw [if_pos ho] at hx
    rw [if_neg (by simp [ho])]
    exact after v hx
  · rw [if_neg ho] at hx
    rw [if_pos ho]
    rcases hs : rawSeek (-rawOffset v) 1 R v with ⟨t, e | p⟩
    · rw [hs] at hx; rw [bind_err hs]; exact hx
    · rw [hs] at hx; rw [bind_of_ok hs]
      rw [bind_of_ok (rfl : mod (fun s => { s with rawPos := s.rawPos - rawOffset v }) R t = ({ t with rawPos := t.rawPos - rawOffset v }, .ok ()))]
      exact after _ hx

/-- After a failed flush either the bytes are shifted and `b` is taken in as far as it goes, or the
exception goes out. -/
theorem afterFlush_two (b : List Nat) (e : PyExc) (R : CH) (s : BufS) (hb : s.hasBuf = true) :
    (afterFlushErr b e R s = blockedOut b s) ∨ (e.className ≠ "BlockingIOError" ∧ afterFlushErr b e R s = (s, .error e)) := by
  obtain ⟨h1, h2, h3, -, -⟩ := blockedWriteCSpec_proven
  rcases hr : s.rawExc with _ | ⟨e', mro⟩
  · by_cases hc : e.className = "BlockingIOError"
    · exact .inl ((h1 R s b e hr).1 hc hb)
    · exact .inr ⟨hc, (h1 R s b e hr).2 hc⟩
  · by_cases he : e' = e
    · subst he
      by_cases hc : mro.contains "BlockingIOError" ∨ e'.className = "BlockingIOError"
      · exact .inl ((h2 R s b e' mro hr).1 hc hb)
      · have h4 : mro.contains "BlockingIOError" = false := by
          cases h : mro.contains "BlockingIOError"
          · rfl
          · exact absurd (.inl h) hc
        exact .inr ⟨fun h => hc (.inr h), (h2 R s b e' mro hr).2 h4 (fun h => hc (.inr h))⟩
    · by_cases hc : e.className = "BlockingIOError"
      · exact .inl ((h3 R s b e e' mro hr he).1 hc hb)
      · exact .inr ⟨hc, (h3 R s b e e' mro hr he).2 hc⟩

/-- Bytes put right after a piece of the buffer continue it. -/
theorem slice_put (x d : List Nat) (a n k : Nat) (h : a + n ≤ x.length) (hk : k ≤ d.length) :
    slice (writeAt x (a + n) d) a (n + k) = slice x a n ++ d.take k := by
  rw [← slice_append, slice_writeAt x d (a + n) k h hk]
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [slice, List.getElem?_take, List.getElem?_drop, writeAt_get]
  by_cases hi : i < n
  · have h1 : a + i < a + n := by omega
    have h2 : a + i < x.length := by omega
    simp only [hi, h1, h2, if_true]
  · simp only [hi, if_false]

/-- Only these fields of a writer differ after `write`. -/
def FrameW (s t : BufS) : Prop :=
  t = { s with raw := t.raw, absPos := t.absPos, buffer := t.buffer, pos := t.pos, rawPos := t.rawPos,
               writePos := t.writePos, writeEnd := t.writeEnd, readEnd := t.readEnd, rawExc := t.rawExc }

theorem QuietW.frame {m : Int} {s t : BufS} {w : List Nat} (q : QuietW m s) (f : FrameW s t) (p : Put s.raw t.raw w)
    (hl : t.buffer.length = s.buffer.length) : QuietW m t := by
  unfold FrameW at f
  constructor <;> (try (rw [f]; first | exact q.readable | exact q.max | exact q.writable | exact q.raw | exact q.buf | exact q.size | exact q.signal | exact q.crashed))
  · exact p.hooks
  · rw [hl]; rw [f]; exact q.len
  · exact fun x hx => q.honest x (p.ws x hx)

/-- The law under the lock, from the test whether the argument fits. -/
theorem writeFrom_quiet (m : Int) (b : List Nat) (R : CH) (u : BufS) (q : QuietW m u) (hm : (b.length : Int) ≤ m)
    (so : u.writeEnd = -1 ∧ u.pos = 0 ∧ u.rawPos = 0 ∨
      u.writeEnd ≠ -1 ∧ 0 ≤ u.writePos ∧ u.writePos ≤ u.writeEnd ∧ u.writeEnd ≤ u.size ∧ u.pos = u.writeEnd ∧ u.rawPos = u.writePos) :
    ∃ t w, ∃ k : Nat, FrameW u t ∧ t.buffer.length = u.buffer.length ∧ SoundW t ∧ k ≤ b.length ∧ Put u.raw t.raw w ∧
      w ++ pend t = pend u ++ b.take k ∧
      ((writeFrom b R u = (t, .ok (.int b.length)) ∧ k = b.length) ∨
       (writeFrom b R u = (t, .error (blocking k)) ∧ k < b.length ∧ (pend t).length = u.size) ∨
       (∃ e, writeFrom b R u = (t, .error e) ∧ WriteErr u.raw e ∧ (k = 0 ∨ pend t = []))) := by
  have hbl := q.len
  have hsz := q.size
  have wl : ∀ (p : Nat) (d : List Nat), (p + d.length : Int) ≤ u.size → (writeAt u.buffer p d).length = u.buffer.length := by
    intro p d h; rw [writeAt_length]; omega
  by_cases hfit : (b.length : Int) ≤ u.size - u.pos ∧ (b.length : Int) < u.size
  · have hrun := writeFrom_fits b R u q.buf hfit
    have hbu : buffered u b = { u with
          buffer := writeAt u.buffer u.pos.toNat b, pos := u.pos + b.length,
          writePos := if u.writeEnd = -1 then u.pos else u.writePos,
          writeEnd := if u.writeEnd = -1 then u.pos + b.length else u.writeEnd + b.length } := by
      unfold buffered
      dsimp only
      rw [adjust_w _ _ (by exact q.readable)]
      rcases so with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
      · have hv : validWrite u = false := by simp [validWrite, h1]
        have : (u.pos + b.length > u.writeEnd) := by omega
        simp only [hv, true_or, if_true, h1]
        rw [if_pos (by omega)]
      · have hv : validWrite u = true := by simp [validWrite, q.writable, h1]
        have hn : ¬ (u.writePos > u.pos) := by omega
        simp only [hv, Bool.true_eq_false, false_or, hn, if_false, h1]
        have : (if u.pos + (b.length : Int) > u.writeEnd then u.pos + (b.length : Int) else u.writeEnd) = u.writeEnd + b.length := by
          split <;> omega
        rw [this]
    rw [hbu] at hrun
    refine ⟨_, [], b.length, ?_, ?_, ?_, Nat.le_refl _, ?_, ?_, .inl ⟨hrun, rfl⟩⟩
    · rfl
    · exact wl _ _ (by rcases so with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ <;> omega)
    · rcases so with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
      · refine .inr ?_
        simp only [h1, eq_self, if_true, h2, h3]; exact ⟨by omega, by omega, by omega, trivial, trivial⟩
      · refine .inr ?_
        simp only [if_neg h1]; omega
    · exact .refl q.hooks
    · rw [List.nil_append, List.take_length]
      rcases so with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
      · have e1 : pend u = [] := by simp [pend, h1]
        rw [e1, List.nil_append]
        unfold pend
        simp only [h1, if_true, h2]
        rw [if_neg (by omega)]
        have := slice_writeAt u.buffer b 0 b.length (by omega) (Nat.le_refl _)
        rw [List.take_length] at this
        have e2 : (0 + (b.length : Int) - 0).toNat = b.length := by omega
        rw [e2]; exact this
      · unfold pend
        simp only [if_neg h1]
        rw [if_neg (by omega)]
        have := slice_put u.buffer b u.writePos.toNat (u.writeEnd - u.writePos).toNat b.length (by omega) (Nat.le_refl _)
        rw [List.take_length] at this
        have e2 : u.pos.toNat = u.writePos.toNat + (u.writeEnd - u.writePos).toNat := by omega
        have e3 : (u.writeEnd + (b.length : Int) - u.writePos).toNat = (u.writeEnd - u.writePos).toNat + b.length := by omega
        rw [e2, e3]; exact this
  · have q1 : QuietW m { u with rawExc := none } :=
      ⟨q.readable, q.writable, q.raw, q.hooks, q.buf, q.size, q.max, q.len, q.honest, q.signal, q.crashed⟩
    have s1 : SoundW { u with rawExc := none } := by
      rcases so with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
      · exact .inl h1
      · exact .inr ⟨h2, h3, h4, h5, h6⟩
    have hpu : pend { u with rawExc := none } = pend u := rfl
    rcases flush_quiet m R _ q1 s1 with ⟨r, a, p, hf, hp⟩ | ⟨r, a, x, e, k, hne, hf, hp, hk, he⟩
    · -- the buffer went out; now the argument itself
      rw [hpu] at hp
      let v : BufS := { { u with rawExc := none } with raw := r, absPos := a, rawPos := p, writePos := 0, writeEnd := -1 }
      have qv : QuietW m v :=
        ⟨q.readable, q.writable, q.raw, hp.hooks, q.buf, q.size, q.max, q.len, fun x hx => q.honest x (hp.ws x hx), q.signal, q.crashed⟩
      have hoff : rawOffset v = 0 := by
        have h1 : validRead v = false := by show (u.readable && _) = false; rw [q.readable]; rfl
        have h2 : validWrite v = false := by show (u.writable && _) = false; simp [v]
        unfold rawOffset; rw [h1, h2]; simp
      have hwo : ∀ t x, writeLoop b (fuelOf v + b.length) 0 b.length R v = (t, x) → writeOut b R v = (match x with
          | .error e => (t, .error e)
          | .ok (written, remaining) => (keepRest t b written remaining, .ok (.int (written + (if remaining > 0 then remaining else 0))))) := by
        intro t x h
        unfold writeOut
        simp only [hoff, if_true]
        rw [h]; rcases x with e | ⟨c, d⟩ <;> rfl
      obtain ⟨r2, a2, x2, k, hk, hp2, h⟩ := writeLoop_quiet m R b hm (fuelOf v + b.length) v 0 b.length qv (by omega) (by omega)
        (by have := fuel_ws v; omega)
      rw [List.drop_zero] at hp2
      have hput := hp.trans hp2
      simp only [Int.natCast_zero, Nat.zero_add] at h
      rcases h with ⟨h, h6⟩ | ⟨h6, h7, h⟩ | ⟨e, h, h6⟩
      · have h8 := hwo _ _ h
        dsimp only at h8
        have hsv : v.size = u.size := rfl
        have hkr : keepRest { v with raw := r2, absPos := a2 } b k (b.length - k) =
            { v with raw := r2, absPos := a2, buffer := if (b.length : Int) - k > 0 then writeAt u.buffer 0 (b.drop k) else u.buffer,
                     writePos := 0, writeEnd := b.length - k, pos := b.length - k, rawPos := 0 } := by
          have : v.readable = false := q.readable
          unfold keepRest
          dsimp only
          rw [adjust_w _ _ (by exact q.readable)]
          simp only [this, Bool.false_eq_true, if_false, Int.toNat_natCast]
          rfl
        rw [hkr] at h8
        have hrun := writeFrom_out b R u v _ _ hfit hf q.crashed h8 q.buf
        have hdl : (b.drop k).length = b.length - k := by simp
        have hlen : (if (b.length : Int) - k > 0 then writeAt u.buffer 0 (b.drop k) else u.buffer).length = u.buffer.length := by
          split
          · exact wl 0 _ (by omega)
          · rfl
        have hval : (k : Int) + (if (b.length : Int) - k > 0 then (b.length : Int) - k else 0) = b.length := by split <;> omega
        rw [hval] at hrun
        refine ⟨_, pend u ++ b.take k, b.length, ?_, ?_, .inr ?_, Nat.le_refl _, ?_, ?_, .inl ⟨hrun, rfl⟩⟩
        · rfl
        · exact hlen
        · dsimp only; omega
        · exact hput
        · rw [List.append_assoc, List.take_length]
          congr 1
          have hpe : pend { v with raw := r2, absPos := a2, buffer := if (b.length : Int) - k > 0 then writeAt u.buffer 0 (b.drop k) else u.buffer, writePos := 0, writeEnd := b.length - k, pos := b.length - k, rawPos := 0 } = b.drop k := by
            unfold pend
            dsimp only
            rw [if_neg (by omega)]
            by_cases hz : (b.length : Int) - k > 0
            · rw [if_pos hz]
              have := slice_writeAt u.buffer (b.drop k) 0 (b.drop k).length (by omega) (Nat.le_refl _)
              rw [List.take_length] at this
              have e2 : ((b.length : Int) - k - 0).toNat = (b.drop k).length := by omega
              rw [e2]; exact this
            · have e2 : ((b.length : Int) - k - 0).toNat = 0 := by omega
              rw [e2]; simp only [slice, List.take_zero]
              exact (List.drop_eq_nil_of_le (by omega)).symm
          rw [hpe, List.take_append_drop]
      · have h8 := hwo _ _ h
        have hrun := writeFrom_out b R u v _ _ hfit hf q.crashed h8 q.buf
        have hsv : v.size = u.size := rfl
        have hdl : ((b.drop k).take u.size.toNat).length = u.size.toNat := by simp; omega
        have hpe : pend { v with raw := r2, absPos := a2, buffer := writeAt v.buffer 0 ((b.drop k).take v.size.toNat), rawPos := 0, pos := v.size, writeEnd := v.size } = (b.drop k).take u.size.toNat := by
          unfold pend
          dsimp only
          rw [if_neg (by omega)]
          have := slice_writeAt u.buffer ((b.drop k).take u.size.toNat) 0 _ (by omega) (Nat.le_refl _)
          rw [List.take_length, hdl] at this
          have e2 : (v.size - 0).toNat = u.size.toNat := by omega
          show slice (writeAt u.buffer 0 ((b.drop k).take u.size.toNat)) 0 (v.size - 0).toNat = _
          rw [e2]; exact this
        have e9 : ((k + u.size.toNat : Nat) : Int) = k + v.size := by omega
        refine ⟨_, pend u ++ b.take k, k + u.size.toNat, ?_, ?_, .inr ?_, by omega, ?_, ?_, .inr (.inl ⟨hrun.trans (congrArg (fun z => (_, Except.error (blocking z))) e9.symm), by omega, ?_⟩)⟩
        · rfl
        · exact wl 0 _ (by have : v.size.toNat = u.size.toNat := rfl; rw [this, hdl]; omega)
        · show 0 ≤ (0 : Int) ∧ (0 : Int) ≤ u.size ∧ u.size ≤ u.size ∧ u.size = u.size ∧ (0 : Int) = 0
          omega
        · exact hput
        · rw [hpe, List.append_assoc]; congr 1
          rw [← List.take_add]
        · rw [hpe, hdl]; omega
      · have h8 := hwo _ _ h
        have hrun := writeFrom_out b R u v _ _ hfit hf q.crashed h8 q.buf
        have hpe : pend { v with raw := r2, absPos := a2, rawExc := x2 } = [] := by simp [pend, v]
        exact ⟨{ v with raw := r2, absPos := a2, rawExc := x2 }, _, k, rfl, rfl, .inl rfl, by omega, hput, by rw [hpe, List.append_nil],
          .inr (.inr ⟨e, hrun, h6.mono hp, .inr hpe⟩)⟩
    · -- the flush failed after `k` bytes
      dsimp only at hne hp hk he hf
      rcases so with ⟨h1, -, -⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
      · exact absurd h1 hne
      have hrun := writeFrom_flushErr b R u _ e hfit hf q.crashed
      have hcat : slice u.buffer u.writePos.toNat k ++ slice u.buffer (u.writePos + k).toNat (u.writeEnd - (u.writePos + k)).toNat = pend u := by
        unfold pend; rw [if_neg h1]
        rw [show (u.writePos + (k : Int)).toNat = u.writePos.toNat + k by omega, slice_append]
        congr 1; omega
      rcases afterFlush_two b e R { u with raw := r, absPos := a, rawExc := x, writePos := u.writePos + k, rawPos := u.writePos + k } q.buf with hb | ⟨hc, hb⟩
      · rw [hb] at hrun
        -- the rest of the old bytes goes to the start
        let left := slice u.buffer (u.writePos + k).toNat (u.writeEnd - (u.writePos + k)).toNat
        have hll : left.length = (u.writeEnd - (u.writePos + k)).toNat := by simp [left, slice]; omega
        have hbuf : (writeAt u.buffer 0 left).length = u.buffer.length := wl 0 _ (by omega)
        have hl0 : slice (writeAt u.buffer 0 left) 0 left.length = left := by
          have := slice_writeAt u.buffer left 0 left.length (by omega) (Nat.le_refl _)
          rwa [List.take_length] at this
        have hsh : shiftedState { u with raw := r, absPos := a, rawExc := x, writePos := u.writePos + k, rawPos := u.writePos + k } =
            { u with raw := r, absPos := a, rawExc := x, buffer := writeAt u.buffer 0 left, writeEnd := left.length, rawPos := 0, pos := left.length, writePos := 0 } := by
          unfold shiftedState
          have hr : u.readable = false := q.readable
          simp only [hr, Bool.false_eq_true, if_false]
          have e1 : u.writeEnd - (u.writePos + k) = left.length := by omega
          have e2 : u.writePos + (k : Int) - (u.writePos + k) = 0 := by omega
          have e3 : u.pos - (u.writePos + k) = left.length := by omega
          rw [e1, e2, e3]
          have e4 : slice u.buffer (u.writePos + k).toNat (left.length : Int).toNat = left := by
            rw [Int.toNat_natCast, hll]
          rw [e4]
        have put_rest : ∀ j : Nat, j ≤ b.length → (left.length + j : Int) ≤ u.size →
            slice (writeAt (writeAt u.buffer 0 left) left.length (b.take j)) 0 (left.length + j) = left ++ b.take j := by
          intro j hj hj2
          have := slice_put (writeAt u.buffer 0 left) (b.take j) 0 left.length j (by omega) (by simp; omega)
          rw [Nat.zero_add] at this
          rw [this, hl0, List.take_take, Nat.min_self]
        have wl2 : ∀ j : Nat, (left.length + j : Int) ≤ u.size → (writeAt (writeAt u.buffer 0 left) left.length (b.take j)).length = u.buffer.length := by
          intro j h; rw [writeAt_length, hbuf]; have : (b.take j).length ≤ j := by simp; omega
          omega
        unfold blockedOut at hrun
        rw [hsh] at hrun
        simp only at hrun
        by_cases hfa : (b.length : Int) ≤ u.size - left.length
        · rw [if_pos hfa] at hrun
          refine ⟨_, slice u.buffer u.writePos.toNat k, b.length, ?_, ?_, .inr ?_, Nat.le_refl _, ?_, ?_, .inl ⟨hrun, rfl⟩⟩
          · rfl
          · have := wl2 b.length (by omega)
            rw [List.take_length] at this; exact this
          · dsimp only; omega
          · exact hp
          · have := put_rest b.length (Nat.le_refl _) (by omega)
            rw [List.take_length] at this ⊢
            unfold pend at hcat ⊢
            dsimp only
            rw [if_neg (by omega)]
            have e1 : ((left.length : Int) + b.length - 0).toNat = left.length + b.length := by omega
            rw [e1, Int.toNat_natCast]
            show _ ++ slice (writeAt (writeAt u.buffer 0 left) left.length b) 0 _ = _
            rw [this, ← List.append_assoc]
            rw [show slice u.buffer u.writePos.toNat k ++ left = _ from hcat]
        · have h0 : 0 ≤ u.size - (left.length : Int) := by omega
          rw [if_neg hfa, if_pos h0] at hrun
          have hj : (u.size - (left.length : Int)).toNat ≤ b.length := by omega
          have hpe : slice (writeAt (writeAt u.buffer 0 left) left.length (b.take (u.size - (left.length : Int)).toNat)) 0 (left.length + (u.size - (left.length : Int)).toNat) = _ :=
            put_rest _ hj (by omega)
          have hpe2 : pend { u with raw := r, absPos := a, rawExc := x, buffer := writeAt (writeAt u.buffer 0 left) (left.length : Int).toNat (b.take (u.size - (left.length : Int)).toNat), writeEnd := left.length + (u.size - left.length), rawPos := 0, pos := left.length + (u.size - left.length), writePos := 0 } = left ++ b.take (u.size - (left.length : Int)).toNat := by
            unfold pend
            dsimp only
            rw [if_neg (by omega)]
            have e1 : ((left.length : Int) + (u.size - left.length) - 0).toNat = left.length + (u.size - (left.length : Int)).toNat := by omega
            rw [e1, Int.toNat_natCast]
            exact hpe
          have e9 : (((u.size - (left.length : Int)).toNat : Nat) : Int) = u.size - left.length := by omega
          refine ⟨_, slice u.buffer u.writePos.toNat k, (u.size - (left.length : Int)).toNat, ?_, ?_, .inr ?_, hj, ?_, ?_, .inr (.inl ⟨hrun.trans (congrArg (fun z => (_, Except.error (blocking z))) e9.symm), by omega, ?_⟩)⟩
          · rfl
          · exact wl2 _ (by omega)
          · dsimp only; omega
          · exact hp
          · refine (congrArg _ hpe2).trans ?_
            rw [← List.append_assoc]
            rw [show slice u.buffer u.writePos.toNat k ++ left = _ from hcat]
          · refine (congrArg (fun l : List Nat => (l.length : Int)) hpe2).trans ?_
            simp; omega
      · rw [hb] at hrun
        have hwe : WriteErr u.raw e := by
          rcases he with ⟨rfl, -⟩ | he
          · exact absurd rfl hc
          · exact he
        refine ⟨_, slice u.buffer u.writePos.toNat k, 0, ?_, ?_, .inr ?_, Nat.zero_le _, ?_, ?_, .inr (.inr ⟨e, hrun, hwe, .inl rfl⟩)⟩
        · rfl
        · rfl
        · dsimp only; omega
        · exact hp
        · rw [List.take_zero, List.append_nil, ← hcat]
          unfold pend
          dsimp only
          rw [if_neg h1]

theorem write_spec : WriteOf write writeLocked := by
  have A : ∀ (b : List Nat) (R : CH) (s : BufS), s.ok = true → write b R s = locked (writeLocked b) R s := by
    intro b R s h
    unfold write
    have : checkInit R s = (s, .ok ()) := by simp [checkInit, bind_def, get_apply, pure_apply, h]
    rw [bind_of_ok this]
  refine ⟨?_, A, ?_, ?_, ?_, ?_⟩
  · intro b R s h; simp [write, bind_def, checkInit, get, thr, h]
  · intro b R s t e h; unfold writeLocked; rw [bind_err h]
  · intro b R s t h; unfold writeLocked; rw [bind_of_ok h]; rfl
  · intro b R s t h hb u
    have hu : u.hasBuf = true := by show (startPos t).hasBuf = true; unfold startPos; split <;> exact hb
    rw [writeLocked_from b R s t h]
    refine ⟨fun hf => writeFrom_fits b R u hu hf, fun hf => ⟨fun v e hv hc => writeFrom_flushErr b R u v e hf hv hc,
      fun v hv hc _ w x hx hw => writeFrom_out b R u v w x hf hv hc hx hw⟩⟩
  · intro m b R s y hm
    have q := y.quiet
    let s1 : BufS := { s with locked := true }
    have hcl : isClosed R s1 = ({ s1 with raw := (s.raw.enter .closed).1 }, .ok false) := by
      rw [isClosed_plain R s1 y.ok q.buf q.raw q.hooks y.cs]
      exact congrArg (fun x => (_, Except.ok x)) y.opened
    let u : BufS := startPos { s1 with raw := (s.raw.enter .closed).1 }
    have hrun : writeLocked b R s1 = writeFrom b R u := writeLocked_from b R s1 _ hcl
    have hu : u = { s with locked := true, raw := (s.raw.enter .closed).1, pos := u.pos, rawPos := u.rawPos } := by
      show startPos _ = _
      simp only [u, startPos]; split <;> rfl
    have hur : u.raw = (s.raw.enter .closed).1 := by rw [hu]
    have hub : u.buffer = s.buffer := by rw [hu]
    have qu : QuietW m u := by
      constructor <;> (try (rw [hu]; first | exact q.readable | exact q.max | exact q.writable | exact q.raw | exact q.buf | exact q.size | exact q.signal | exact q.crashed | exact q.len | exact q.hooks))
      rw [hur]; exact q.honest
    have hvr : validRead { s1 with raw := (s.raw.enter .closed).1 } = false := by simp [validRead, s1, q.readable]
    have so : u.writeEnd = -1 ∧ u.pos = 0 ∧ u.rawPos = 0 ∨
        u.writeEnd ≠ -1 ∧ 0 ≤ u.writePos ∧ u.writePos ≤ u.writeEnd ∧ u.writeEnd ≤ u.size ∧ u.pos = u.writeEnd ∧ u.rawPos = u.writePos := by
      by_cases he : s.writeEnd = -1
      · have hv : validWrite { s1 with raw := (s.raw.enter .closed).1 } = false := by simp [validWrite, s1, he]
        have : u = { s1 with raw := (s.raw.enter .closed).1, pos := 0, rawPos := 0 } := by
          show startPos _ = _
          unfold startPos; rw [if_pos ⟨hvr, hv⟩]
        rw [this]; exact .inl ⟨he, rfl, rfl⟩
      · have hv : validWrite { s1 with raw := (s.raw.enter .closed).1 } = true := by simp [validWrite, s1, he, q.writable]
        have : u = { s1 with raw := (s.raw.enter .closed).1 } := by
          show startPos _ = _
          unfold startPos; rw [if_neg (by rw [hv]; simp)]
        rw [this]
        rcases y.sound with h | h
        · exact absurd h he
        · exact .inr ⟨he, h⟩
    have hpu : pend u = pend s := by rw [hu]; rfl
    obtain ⟨t, w, k, hf, hl, st, hk, hp, hc, h⟩ := writeFrom_quiet m b R u qu hm so
    have qt := qu.frame hf hp hl
    have hf' : t = { s with locked := true, raw := t.raw, absPos := t.absPos, buffer := t.buffer, pos := t.pos, rawPos := t.rawPos, writePos := t.writePos, writeEnd := t.writeEnd, readEnd := t.readEnd, rawExc := t.rawExc } := by
      have := hf; unfold FrameW at this; rw [hu] at this; exact this
    have hen : Put s.raw (s.raw.enter .closed).1 [] := ⟨rfl, rfl, q.hooks, rfl, rfl, fun _ h => h, Nat.le_refl _⟩
    rw [hur] at hp
    have run : ∀ x, writeFrom b R u = (t, x) → write b R s = ({ t with locked := false }, x) := by
      intro x hx
      rw [A b R s y.ok]
      exact locked_free _ R s t x y.free (hrun.trans hx) qt.crashed (by rw [hf'])
    refine ⟨{ t with locked := false }, w, k, ⟨?_, rfl, hp.cs.trans y.cs, hp.closed.trans y.opened, ?_, st⟩, hk, hp, by rw [← hpu]; exact hc, ?_⟩
    · show t.ok = true; rw [hf']; exact y.ok
    · exact ⟨qt.readable, qt.writable, qt.raw, qt.hooks, qt.buf, qt.size, qt.max, qt.len, qt.honest, qt.signal, qt.crashed⟩
    · have husz : u.size = s.size := by rw [hu]
      rcases h with ⟨h, h1⟩ | ⟨h, h1, h2⟩ | ⟨e, h, h1, h2⟩
      · exact .inl ⟨run _ h, h1⟩
      · exact .inr (.inl ⟨run _ h, h1, by rw [← husz]; exact h2⟩)
      · refine .inr (.inr ⟨e, run _ h, ?_, h2⟩)
        rw [hur] at h1; exact h1.mono hen

end BC2

end PyLean.PyIO
