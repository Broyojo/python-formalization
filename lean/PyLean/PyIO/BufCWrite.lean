import PyLean.PyIO.BufCReadMeth
import PyLean.PyIO.BufCFlush

/-!
`BufferedWriter.write` (Modules/_io/bufferedio.c:2087-2234) as a law about bytes.

`QuietW` is a `BufferedWriter` whose raw stream takes any part of what it is given, none of it, answers
`None`, an object that is no count, or raises. What the raw stream took in a call is `Put`; the bytes
still in the buffer are `pend`. The law: taken bytes followed by the buffered ones are the bytes that were
buffered followed by the first `k` of the argument, and the outcome says what `k` is.
-/

namespace PyLean.PyIO

open PyLean

theorem writeAt_writeAt (x a b : List Nat) (p : Nat) :
    writeAt (writeAt x p a) (p + a.length) b = writeAt x p (a ++ b) := by
  apply List.ext_getElem?
  intro i
  simp only [writeAt_get, writeAt_length, List.length_append]
  by_cases h1 : i < p
  · have h2 : i < p + a.length := by omega
    simp only [h1, h2, if_true]
    by_cases h3 : i < x.length
    · have : i < max x.length (p + a.length) := by omega
      simp [h3, this]
    · by_cases h4 : i < max x.length (p + a.length)
      · simp [h3, h4]
      · omega
  · by_cases h2 : i < p + a.length
    · have h3 : i < max x.length (p + a.length) := by omega
      have h4 : i < p + (a.length + b.length) := by omega
      simp only [h1, h2, h3, h4, if_true, if_false]
      rw [List.getElem?_append_left (by omega)]
    · simp only [h1, h2, if_false]
      by_cases h4 : i < p + a.length + b.length
      · have h5 : i < p + (a.length + b.length) := by omega
        simp only [h4, h5, if_true]
        rw [List.getElem?_append_right (by omega)]; congr 1; omega
      · have h5 : ¬ i < p + (a.length + b.length) := by omega
        simp only [h4, h5, if_false]

namespace BC2

/-- What a raw stream may answer to a `write` of at most `m` bytes: it takes at most `k` of them, `None`,
an exception, an object that is no int, or an int that is no possible count. -/
abbrev HonestW := Honest

structure QuietW (m : Int) (s : BufS) : Prop where
  readable : s.readable = false
  writable : s.writable = true
  raw : s.rawNull = false
  hooks : s.raw.hooks = []
  buf : s.hasBuf = true
  size : 0 < s.size
  max : s.size ≤ m
  len : (s.buffer.length : Int) = s.size
  honest : ∀ x ∈ s.raw.ws, HonestW m x
  signal : s.signal = none
  crashed : s.crashed = false

/-- The raw stream took the bytes `w` at its position. -/
structure Put (r r' : Raw) (w : List Nat) : Prop where
  data : r'.data = if w = [] then r.data else writeAt r.data r.pos w
  pos : r'.pos = r.pos + w.length
  hooks : r'.hooks = []
  closed : r'.closed = r.closed
  cs : r'.cs = r.cs
  ws : ∀ x ∈ r'.ws, x ∈ r.ws
  len : r'.ws.length ≤ r.ws.length

theorem Put.refl {r : Raw} (h : r.hooks = []) : Put r r [] := ⟨rfl, rfl, h, rfl, rfl, fun _ h => h, Nat.le_refl _⟩

theorem Put.trans {a b c : Raw} {v w : List Nat} (h : Put a b v) (g : Put b c w) : Put a c (v ++ w) := by
  refine ⟨?_, by rw [g.pos, h.pos, List.length_append, Nat.add_assoc], g.hooks, g.closed.trans h.closed, g.cs.trans h.cs,
    fun x hx => h.ws x (g.ws x hx), Nat.le_trans g.len h.len⟩
  rw [g.data, h.data, h.pos]
  by_cases hv : v = [] <;> by_cases hw : w = [] <;> simp [hv, hw, writeAt_writeAt]

/-- An exception of the raw stream's own that is not retried, or the `OSError` for an answer that is no count. -/
def WriteErr (r : Raw) (e : PyExc) : Prop :=
  (r.closed = true ∧ e = rawClosedErr) ∨
  (∃ c m eno mro, RStep.raise c m eno mro ∈ r.ws ∧ trapEintr eno mro = false ∧ e = .named c (errMsg m eno)) ∨
  (∃ (v : Int) (len : Nat), (.wrong ∈ r.ws ∨ ∃ x, .bad x ∈ r.ws) ∧
    e = osError s!"raw write() returned invalid length {v} (should have been between 0 and {len})")

theorem WriteErr.mono {r r' : Raw} {w : List Nat} {e : PyExc} (k : Put r r' w) (h : WriteErr r' e) : WriteErr r e := by
  rcases h with ⟨h, he⟩ | ⟨c, m, eno, mro, h, h'⟩ | ⟨v, len, h | ⟨x, h⟩, he⟩
  · exact .inl ⟨k.closed ▸ h, he⟩
  · exact .inr (.inl ⟨c, m, eno, mro, k.ws _ h, h'⟩)
  · exact .inr (.inr ⟨v, len, .inl (k.ws _ h), he⟩)
  · exact .inr (.inr ⟨v, len, .inr ⟨x, k.ws _ h⟩, he⟩)

/-- One raw write of the bytes `b`. -/
theorem rawWrite_quiet (m : Int) (gen : Option Nat) (b : List Nat) (hm : (b.length : Int) ≤ m) (R : CH) :
    ∀ (fuel : Nat) (s : BufS), s.rawNull = false → s.raw.hooks = [] → (∀ x ∈ s.raw.ws, HonestW m x) →
    (gen = none ∨ gen = some s.bufGen) → s.raw.ws.length < fuel →
    ∃ r a, (rawWrite none gen b fuel R s = ({ s with raw := r, absPos := a }, .ok (-2)) ∧ Put s.raw r [] ∧ .block ∈ s.raw.ws) ∨
      (∃ k : Nat, rawWrite none gen b fuel R s = ({ s with raw := r, absPos := a }, .ok (k : Int)) ∧ k ≤ b.length ∧
        Put s.raw r (b.take k) ∧ (k = 0 → b = [] ∨ r.ws.length < s.raw.ws.length)) ∨
      (∃ e x, rawWrite none gen b fuel R s = ({ s with raw := r, absPos := a, rawExc := x }, .error e) ∧ Put s.raw r [] ∧
        WriteErr s.raw e) := by
  intro fuel
  induction fuel with
  | zero => intro s _ _ _ _ h; omega
  | succ fuel ih =>
    intro s hn hh ho hg hf
    have key := onRaw_nohook (.write b) (fun r => r.write b) R s hn hh
    let r0 := (s.raw.enter (.write b)).1
    have r0h : r0.hooks = [] := hh
    have hsr : staleRead gen R s = (s, .ok ()) := by
      unfold staleRead; rcases hg with rfl | rfl <;> simp
    have hnn : ((none : Option Int) = some 0) = False := by simp
    unfold rawWrite
    simp only [hnn, if_false, bind_def, pure_apply, hsr, key, nullAccess_none]
    have put0 : ∀ t : List RStep, (∀ x ∈ t, x ∈ s.raw.ws) → t.length ≤ s.raw.ws.length → Put s.raw { r0 with ws := t } [] :=
      fun t h1 h2 => ⟨rfl, rfl, hh, rfl, rfl, h1, h2⟩
    have take : ∀ (t : List RStep) (k : Nat), (∀ x ∈ t, x ∈ s.raw.ws) → t.length ≤ s.raw.ws.length →
        Put s.raw { r0 with ws := t, data := (if b.take k = [] then r0.data else writeAt r0.data r0.pos (b.take k)), pos := r0.pos + (b.take k).length } (b.take k) :=
      fun t k h1 h2 => ⟨rfl, rfl, hh, rfl, rfl, h1, h2⟩
    have store : ∀ (r1 : Raw) (n : Nat), ∃ a,
        (do
          if n > 0 then mod fun s => if s.absPos ≠ -1 then { s with absPos := s.absPos + n } else s
          pure (n : Int) : BM Int) R { s with raw := r1 } = ({ s with raw := r1, absPos := a }, .ok (n : Int)) := by
      intro r1 n
      by_cases hd : n > 0
      · simp only [hd, if_true, mod, bind_def]
        by_cases ha : s.absPos ≠ -1
        · exact ⟨s.absPos + n, by simp [ha, pure_apply]⟩
        · exact ⟨s.absPos, by simp [ha, pure_apply]⟩
      · exact ⟨s.absPos, by simp [hd, pure_apply]⟩
    by_cases hc : s.raw.closed = true
    · have hr : (s.raw.enter (.write b)).1.write b = (r0, .exc rawClosedErr none valueErrorMro) := by
        show r0.write _ = _
        unfold Raw.write; simp [show r0.closed = true from hc]
      refine ⟨r0, s.absPos, .inr (.inr ⟨rawClosedErr, some (rawClosedErr, valueErrorMro), ?_, ⟨rfl, rfl, hh, rfl, rfl, fun _ h => h, Nat.le_refl _⟩, .inl ⟨hc, rfl⟩⟩)⟩
      simp only [hr]
      rfl
    · have hc' : r0.closed = false := by show s.raw.closed = false; simpa using hc
      rcases hws : s.raw.ws with _ | ⟨x, t⟩
      · have hr : (s.raw.enter (.write b)).1.write b =
            ({ r0 with ws := [], data := (if b.take b.length = [] then r0.data else writeAt r0.data r0.pos (b.take b.length)), pos := r0.pos + (b.take b.length).length }, .count (b.take b.length).length) := by
          show r0.write _ = _
          unfold Raw.write
          have h0 : r0.ws = [] := hws
          simp only [hc', h0]; simp [← h0]
        obtain ⟨a, ha⟩ := store { r0 with ws := [], data := (if b.take b.length = [] then r0.data else writeAt r0.data r0.pos (b.take b.length)), pos := r0.pos + (b.take b.length).length } (b.take b.length).length
        refine ⟨{ r0 with ws := [], data := (if b.take b.length = [] then r0.data else writeAt r0.data r0.pos (b.take b.length)), pos := r0.pos + (b.take b.length).length }, a, .inr (.inl ⟨(b.take b.length).length, ?_, by simp, ?_, fun h => .inl ?_⟩)⟩
        · simp only [hr]; exact ha
        · have := take [] b.length (by simp) (by simp)
          simpa using this
        · simpa using h
      · have hws0 : r0.ws = x :: t := hws
        have hsub : ∀ y ∈ t, y ∈ s.raw.ws := fun y hy => by rw [hws]; exact List.mem_cons_of_mem _ hy
        have hlt : t.length < s.raw.ws.length := by rw [hws]; simp
        have hx : x ∈ s.raw.ws := by rw [hws]; simp
        rw [← hws]
        cases x with
        | short k =>
          have hr : (s.raw.enter (.write b)).1.write b =
              ({ r0 with ws := t, data := (if b.take k = [] then r0.data else writeAt r0.data r0.pos (b.take k)), pos := r0.pos + (b.take k).length }, .count (b.take k).length) := by
            show r0.write _ = _
            unfold Raw.write; simp only [hc', hws0]; simp
          obtain ⟨a, ha⟩ := store { r0 with ws := t, data := (if b.take k = [] then r0.data else writeAt r0.data r0.pos (b.take k)), pos := r0.pos + (b.take k).length } (b.take k).length
          refine ⟨{ r0 with ws := t, data := (if b.take k = [] then r0.data else writeAt r0.data r0.pos (b.take k)), pos := r0.pos + (b.take k).length }, a, .inr (.inl ⟨(b.take k).length, ?_, by simp; omega, ?_, fun _ => .inr hlt⟩)⟩
          · simp only [hr]; exact ha
          · have h1 : b.take (b.take k).length = b.take k := by
              rw [List.take_eq_take_iff]; simp only [List.length_take]; omega
            rw [h1]; exact take t k hsub (by omega)
        | block =>
          have hr : (s.raw.enter (.write b)).1.write b = ({ r0 with ws := t }, .none) := by
            show r0.write _ = _
            unfold Raw.write; simp only [hc', hws0]; simp
          refine ⟨{ r0 with ws := t }, s.absPos, .inl ⟨?_, put0 t hsub (by omega), hx⟩⟩
          simp only [hr]; rfl
        | bad v =>
          have hr : (s.raw.enter (.write b)).1.write b = ({ r0 with ws := t }, .bad v) := by
            show r0.write _ = _
            unfold Raw.write; simp only [hc', hws0]; simp
          have hv : (if InSsize v then v else -1) < 0 ∨ (if InSsize v then v else -1) > (b.length : Int) := by
            have := ho _ hx
            simp only [HonestW, Honest] at this
            split <;> omega
          refine ⟨{ r0 with ws := t }, s.absPos, .inr (.inr ⟨_, s.rawExc, ?_, put0 t hsub (by omega), .inr (.inr ⟨if InSsize v then v else -1, b.length, .inr ⟨v, hx⟩, rfl⟩)⟩)⟩
          simp only [hr]
          rw [if_pos hv]; rfl
        | wrong =>
          have hr : (s.raw.enter (.write b)).1.write b = ({ r0 with ws := t }, .wrong) := by
            show r0.write _ = _
            unfold Raw.write; simp only [hc', hws0]; simp
          refine ⟨{ r0 with ws := t }, s.absPos, .inr (.inr ⟨_, s.rawExc, ?_, put0 t hsub (by omega), .inr (.inr ⟨-1, b.length, .inl hx, rfl⟩)⟩)⟩
          simp only [hr]; rfl
        | raise c msg eno mro =>
          have hr : (s.raw.enter (.write b)).1.write b = ({ r0 with ws := t }, .exc (.named c (errMsg msg eno)) eno mro) := by
            show r0.write _ = _
            unfold Raw.write; simp only [hc', hws0]; simp
          have hp := put0 t hsub (by omega)
          by_cases htr : trapEintr eno mro = true
          · obtain ⟨r, a, h⟩ := ih { s with raw := { r0 with ws := t } } hn hh (fun y hy => ho y (hsub y hy)) hg
              (by show t.length < fuel; omega)
            refine ⟨r, a, ?_⟩
            simp only [hr, htr, if_true]
            rcases h with ⟨h, h1, h2⟩ | ⟨k, h, h1, h2, h3⟩ | ⟨e, x, h, h1, h2⟩
            · exact .inl ⟨h, hp.trans h1, hsub _ h2⟩
            · refine .inr (.inl ⟨k, h, h1, by simpa using hp.trans h2, fun hk => (h3 hk).imp id fun (h : _ < t.length) => by omega⟩)
            · exact .inr (.inr ⟨e, x, h, hp.trans h1, h2.mono hp⟩)
          · refine ⟨{ r0 with ws := t }, s.absPos, .inr (.inr ⟨_, some (.named c (errMsg msg eno), mro), ?_, hp, .inr (.inl ⟨c, msg, eno, mro, hx, by simpa using htr, rfl⟩)⟩)⟩
            simp only [hr, htr]; rfl

/-- The bytes that are in the buffer and not yet written. -/
def pend (s : BufS) : List Nat :=
  if s.writeEnd = -1 then [] else slice s.buffer s.writePos.toNat (s.writeEnd - s.writePos).toNat

/-- The positions of a writer between two calls. -/
def SoundW (s : BufS) : Prop :=
  s.writeEnd = -1 ∨ (0 ≤ s.writePos ∧ s.writePos ≤ s.writeEnd ∧ s.writeEnd ≤ s.size ∧ s.pos = s.writeEnd ∧ s.rawPos = s.writePos)

theorem fuel_ws (s : BufS) : s.raw.ws.length < fuelOf s := by unfold fuelOf; omega

theorem same_pos {s : BufS} (h : s.rawPos = s.writePos) : { s with writePos := s.writePos, rawPos := s.writePos } = s := by
  cases s; simp_all

/-- The flush loop: the raw stream gets the buffered bytes in order, and what it did not take stays. -/
theorem flushLoop_quiet (m : Int) (R : CH) : ∀ (fuel : Nat) (s : BufS), QuietW m s → 0 ≤ s.writePos → s.writePos ≤ s.writeEnd →
    s.writeEnd ≤ s.size → s.rawPos = s.writePos → s.raw.ws.length + (s.writeEnd - s.writePos).toNat < fuel →
    ∃ r a x, ∃ k : Nat, Put s.raw r (slice s.buffer s.writePos.toNat k) ∧ s.writePos + k ≤ s.writeEnd ∧
      ((flushLoop fuel R s = ({ s with raw := r, absPos := a, rawExc := x, writePos := s.writePos + k, rawPos := s.writePos + k }, .ok ()) ∧
          s.writePos + k = s.writeEnd ∧ x = s.rawExc) ∨
       (∃ e, flushLoop fuel R s = ({ s with raw := r, absPos := a, rawExc := x, writePos := s.writePos + k, rawPos := s.writePos + k }, .error e) ∧
          (e = blocking 0 ∧ .block ∈ s.raw.ws ∨ WriteErr s.raw e))) := by
  intro fuel
  induction fuel with
  | zero => intro s _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro s q h0 h1 h2 hrp hf
    have hbl := q.len
    have hsn : slice s.buffer s.writePos.toNat 0 = [] := by simp [slice]
    unfold flushLoop
    simp only [bind_def, get_apply]
    by_cases hlt : s.writePos < s.writeEnd
    · rw [if_pos hlt]
      have hbp : bufPtr s s.writePos = none := by simp [bufPtr, q.buf]
      have hbl' : (slice s.buffer s.writePos.toNat (s.writeEnd - s.writePos).toNat).length = (s.writeEnd - s.writePos).toNat := by
        simp [slice]; omega
      obtain ⟨r, a, h⟩ := rawWrite_quiet m (some s.bufGen) (slice s.buffer s.writePos.toNat (s.writeEnd - s.writePos).toNat)
        (by have := q.max; omega) R (fuelOf s) s q.raw q.hooks q.honest (.inr rfl) (fuel_ws s)
      simp only [bind_def, hbp]
      rcases h with ⟨h, hp, hb⟩ | ⟨k, h, hk, hp, hk0⟩ | ⟨e, x, h, hp, he⟩
      · refine ⟨r, a, s.rawExc, 0, by rw [hsn]; exact hp, by omega, .inr ⟨blocking 0, ?_, .inl ⟨rfl, hb⟩⟩⟩
        rw [h]
        show (({ s with raw := r, absPos := a } : BufS), (Except.error (blocking 0) : Py Unit)) = _
        rw [Int.natCast_zero, Int.add_zero]
        have : ({ s with raw := r, absPos := a } : BufS) = { s with raw := r, absPos := a, rawExc := s.rawExc, writePos := s.writePos, rawPos := s.rawPos } := rfl
        rw [this, hrp]
      · rw [h]
        have hne : ¬ ((k : Int) = -2) := by omega
        have hsig : checkSignals R { s with raw := r, absPos := a, writePos := s.writePos + k, rawPos := s.writePos + k } =
            ({ s with raw := r, absPos := a, writePos := s.writePos + k, rawPos := s.writePos + k }, .ok ()) := by
          unfold checkSignals; simp only [q.signal]
        simp only [hne, if_false, bind_def, mod, pure_apply]
        rw [hsig]
        dsimp only
        have ht : (slice s.buffer s.writePos.toNat (s.writeEnd - s.writePos).toNat).take k = slice s.buffer s.writePos.toNat k := by
          simp only [slice, List.take_take]; congr 1; omega
        rw [ht] at hp
        have hle : r.ws.length ≤ s.raw.ws.length := hp.len
        have hstep : r.ws.length + (s.writeEnd - (s.writePos + k)).toNat < fuel := by
          by_cases hz : k = 0
          · rcases hk0 hz with h3 | h3
            · rw [h3] at hbl'; simp at hbl'; omega
            · omega
          · omega
        have q2 : QuietW m { s with raw := r, absPos := a, writePos := s.writePos + k, rawPos := s.writePos + k } :=
          ⟨q.readable, q.writable, q.raw, hp.hooks, q.buf, q.size, q.max, q.len, fun x hx => q.honest x (hp.ws x hx), q.signal, q.crashed⟩
        obtain ⟨r2, a2, x2, k2, hp2, hk2, h2⟩ := ih _ q2 (by dsimp only; omega) (by dsimp only; omega) h2 rfl hstep
        dsimp only at hp2 hk2 h2
        have hcat : slice s.buffer s.writePos.toNat k ++ slice s.buffer (s.writePos + k).toNat k2 = slice s.buffer s.writePos.toNat (k + k2) := by
          rw [show (s.writePos + (k : Int)).toNat = s.writePos.toNat + k by omega]; exact slice_append _ _ _ _
        have hadd : s.writePos + ((k + k2 : Nat) : Int) = s.writePos + k + k2 := by omega
        refine ⟨r2, a2, x2, k + k2, by rw [← hcat]; exact hp.trans hp2, by omega, ?_⟩
        rw [hadd]
        rcases h2 with ⟨h3, h4, h5⟩ | ⟨e, h3, h4⟩
        · exact .inl ⟨h3, h4, h5⟩
        · exact .inr ⟨e, h3, h4.imp (fun h => ⟨h.1, hp.ws _ h.2⟩) (WriteErr.mono hp)⟩
      · refine ⟨r, a, x, 0, by rw [hsn]; exact hp, by omega, .inr ⟨e, ?_, .inr he⟩⟩
        rw [h, Int.natCast_zero, Int.add_zero]
        have : ({ s with raw := r, absPos := a, rawExc := x } : BufS) = { s with raw := r, absPos := a, rawExc := x, writePos := s.writePos, rawPos := s.rawPos } := rfl
        rw [this, hrp]
    · rw [if_neg hlt]
      refine ⟨s.raw, s.absPos, s.rawExc, 0, by rw [hsn]; exact .refl q.hooks, by omega, .inl ⟨?_, by omega, rfl⟩⟩
      rw [Int.natCast_zero, Int.add_zero]
      exact congrArg (fun x => (x, _)) (same_pos hrp).symm

/-- `_bufferedwriter_flush_unlocked` of a quiet writer. -/
theorem flush_quiet (m : Int) (R : CH) (s : BufS) (q : QuietW m s) (so : SoundW s) :
    (∃ r a p, flushUnlocked R s = ({ s with raw := r, absPos := a, rawPos := p, writePos := 0, writeEnd := -1 }, .ok ()) ∧
        Put s.raw r (pend s)) ∨
    (∃ r a x e, ∃ k : Nat, s.writeEnd ≠ -1 ∧
        flushUnlocked R s = ({ s with raw := r, absPos := a, rawExc := x, writePos := s.writePos + k, rawPos := s.writePos + k }, .error e) ∧
        Put s.raw r (slice s.buffer s.writePos.toNat k) ∧ s.writePos + k ≤ s.writeEnd ∧
        (e = blocking 0 ∧ .block ∈ s.raw.ws ∨ WriteErr s.raw e)) := by
  rw [flushUnlocked_eq]
  rcases so with h | ⟨h0, h1, h2, h3, h4⟩
  · refine .inl ⟨s.raw, s.absPos, s.rawPos, ?_, by simp only [pend, h, if_true]; exact .refl q.hooks⟩
    simp [validWrite, h]
  · by_cases he : s.writePos = s.writeEnd
    · refine .inl ⟨s.raw, s.absPos, s.rawPos, ?_, ?_⟩
      · simp [he]
      · have : pend s = [] := by unfold pend; split <;> simp [he, slice]
        rw [this]; exact .refl q.hooks
    · have hne : s.writeEnd ≠ -1 := by omega
      have hv : validWrite s = true := by simp [validWrite, q.writable, hne]
      have hcond : (!validWrite s || s.writePos == s.writeEnd) = false := by simp [hv, he]
      have hoff : rawOffset s + (s.pos - s.writePos) = 0 := by
        unfold rawOffset
        have : ((validRead s || validWrite s) && decide (s.rawPos ≥ 0)) = true := by simp [hv]; omega
        rw [if_pos this]; omega
      simp only [hcond, Bool.false_eq_true, if_false, hoff, ne_eq, not_true_eq_false]
      obtain ⟨r, a, x, k, hp, hk, h⟩ := flushLoop_quiet m R (fuelOf s + (s.writeEnd - s.writePos).toNat) s q h0 h1 h2 h4
        (by have := fuel_ws s; omega)
      rcases h with ⟨h, h5, rfl⟩ | ⟨e, h, h5⟩
      · refine .inl ⟨r, a, s.writePos + k, by rw [h], ?_⟩
        have : k = (s.writeEnd - s.writePos).toNat := by omega
        unfold pend; rw [if_neg hne, ← this]; exact hp
      · exact .inr ⟨r, a, x, e, k, hne, by rw [h], hp, hk, h5⟩

theorem bufCopy_ok (off n : Int) (R : CH) (s : BufS) (h : s.hasBuf = true) : bufCopy off n R s = (s, .ok ()) := by
  simp [bufCopy, bind_def, get_apply, bufPtr, h, nullAccess_none]

theorem adjust_size (s : BufS) (n : Int) : (adjust s n).size = s.size := by unfold adjust; dsimp only; split <;> rfl

theorem adjust_w (s : BufS) (n : Int) (h : s.readable = false) : adjust s n = { s with pos := n } := by
  have : validRead { s with pos := n } = false := by simp [validRead, h]
  unfold adjust; simp only [this, Bool.false_and, Bool.false_eq_true, if_false]

/-- The full buffer that a raw stream which would block leaves (:2193-2206). -/
theorem keepFull (x : List Nat) (w : Int) (R : CH) (t : BufS) (hb : t.hasBuf = true) (hs : 0 < t.size) :
    (do if t.size < 0 then corruptC
        bufCopy 0 t.size
        mod fun s => { s with buffer := writeAt s.buffer 0 (x.take s.size.toNat), rawPos := 0 }
        mod fun s => adjust s s.size
        mod fun s => { s with writeEnd := s.size }
        let s ← get
        thr (blocking (w + s.size)) : BM (Int × Int)) R t =
      ({ adjust { t with buffer := writeAt t.buffer 0 (x.take t.size.toNat), rawPos := 0 } t.size with writeEnd := t.size }, .error (blocking (w + t.size))) := by
  have hns : ¬ t.size < 0 := by omega
  simp only [if_neg hns]
  rw [bind_of_ok (bufCopy_ok _ _ R t hb)]
  simp only [bind_def, mod, get_apply, thr, adjust_size]

/-- The loop that writes the argument itself. -/
theorem writeLoop_quiet (m : Int) (R : CH) (b : List Nat) (hm : (b.length : Int) ≤ m) : ∀ (fuel : Nat) (s : BufS) (w : Nat) (rem : Int),
    QuietW m s → (w : Int) + rem = b.length → 0 ≤ rem → s.raw.ws.length + rem.toNat < fuel →
    ∃ r a x, ∃ k : Nat, (k : Int) ≤ rem ∧ Put s.raw r ((b.drop w).take k) ∧
      ((writeLoop b fuel w rem R s = ({ s with raw := r, absPos := a }, .ok (((w + k : Nat) : Int), rem - k)) ∧
          (rem - k < s.size ∨ rem - k = s.size ∧ .block ∈ s.raw.ws)) ∨
       (s.size < rem - k ∧ .block ∈ s.raw.ws ∧
          writeLoop b fuel w rem R s = ({ s with raw := r, absPos := a, buffer := writeAt s.buffer 0 ((b.drop (w + k)).take s.size.toNat), rawPos := 0, pos := s.size, writeEnd := s.size },
            .error (blocking (((w + k : Nat) : Int) + s.size)))) ∨
       (∃ e, writeLoop b fuel w rem R s = ({ s with raw := r, absPos := a, rawExc := x }, .error e) ∧ WriteErr s.raw e)) := by
  intro fuel
  induction fuel with
  | zero => intro s w rem _ _ _ h; omega
  | succ fuel ih =>
    intro s w rem q hw h0 hf
    have hs := q.size
    unfold writeLoop
    simp only [bind_def, get_apply]
    by_cases hge : rem ≥ s.size
    · have hhang : ¬ (rem = 0 ∧ s.size ≤ 0 ∧ s.raw.ws = [] ∧ s.raw.closed = false ∧ s.rawNull = false ∧ s.raw.hooks.all (·.1 ≤ s.raw.tick) = true) := by
        intro h; omega
      rw [if_pos hge]
      simp only [bind_def, if_neg hhang, pure_apply, Int.toNat_natCast]
      have hdl : (b.drop w).length = rem.toNat := by simp; omega
      obtain ⟨r, a, h⟩ := rawWrite_quiet m none (b.drop w) (by omega) R (fuelOf s) s q.raw q.hooks q.honest (.inl rfl) (fuel_ws s)
      rcases h with ⟨h, hp, hb⟩ | ⟨k, h, hk, hp, hk0⟩ | ⟨e, x, h, hp, he⟩
      · refine ⟨r, a, s.rawExc, 0, by omega, by simpa using hp, ?_⟩
        rw [h]
        simp only [get_apply, if_true]
        by_cases hgt : rem > s.size
        · refine .inr (.inl ⟨by omega, hb, ?_⟩)
          rw [if_pos hgt]
          refine (keepFull (b.drop w) w R { s with raw := r, absPos := a } q.buf hs).trans ?_
          rw [adjust_w _ _ (by exact q.readable), Nat.add_zero]
        · have : rem = s.size := by omega
          refine .inl ⟨?_, .inr ⟨by omega, hb⟩⟩
          rw [if_neg hgt]; simp [pure_apply]
      · rw [h]
        dsimp only
        have hne : ¬ ((k : Int) = -2) := by omega
        simp only [get_apply, if_neg hne]
        have hsig : checkSignals R { s with raw := r, absPos := a } = ({ s with raw := r, absPos := a }, .ok ()) := by
          unfold checkSignals; simp only [q.signal]
        simp only [bind_def, hsig]
        have q2 : QuietW m { s with raw := r, absPos := a } :=
          ⟨q.readable, q.writable, q.raw, hp.hooks, q.buf, q.size, q.max, q.len, fun x hx => q.honest x (hp.ws x hx), q.signal, q.crashed⟩
        have hle := hp.len
        have hstep : r.ws.length + (rem - k).toNat < fuel := by
          by_cases hz : k = 0
          · rcases hk0 hz with h3 | h3
            · rw [h3] at hdl; simp at hdl; omega
            · omega
          · omega
        obtain ⟨r2, a2, x2, k2, hk2, hp2, h2⟩ := ih _ (w + k) (rem - k) q2 (by omega) (by omega) hstep
        have hcat : (b.drop w).take k ++ (b.drop (w + k)).take k2 = (b.drop w).take (k + k2) := by
          rw [← List.drop_drop, List.take_add]
        have e1 : ((w + k : Nat) : Int) = (w : Int) + k := by omega
        have e2 : w + k + k2 = w + (k + k2) := by omega
        have e3 : rem - (k : Int) - k2 = rem - ((k + k2 : Nat) : Int) := by omega
        rw [e1, e2, e3] at h2
        refine ⟨r2, a2, x2, k + k2, by omega, by rw [← hcat]; exact hp.trans hp2, ?_⟩
        rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩ | ⟨e, h3, h4⟩
        · exact .inl ⟨h3, h4.imp id fun ⟨x, y⟩ => ⟨x, hp.ws _ y⟩⟩
        · exact .inr (.inl ⟨h3, hp.ws _ h4, h5⟩)
        · exact .inr (.inr ⟨e, h3, h4.mono hp⟩)
      · exact ⟨r, a, x, 0, by omega, by simpa using hp, .inr (.inr ⟨e, by rw [h], he⟩)⟩
    · rw [if_neg hge]
      exact ⟨s.raw, s.absPos, s.rawExc, 0, by omega, by simpa using Put.refl q.hooks, .inl ⟨by simp [pure_apply], .inl (by omega)⟩⟩

end BC2

end PyLean.PyIO
