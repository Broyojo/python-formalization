import PyLean.PyIO.BufCReadOps

/-! `peek`, `read`, `read1` and `detach` of Modules/_io/bufferedio.c: the order of the checks for every
state and raw stream, and which bytes of the stream they give from a quiet raw. -/

namespace PyLean.PyIO

open PyLean

namespace BC2

/-! ### The checks before every read, and the lock -/

/-- `CHECK_INITIALIZED`, then `CHECK_CLOSED(msg)`, then `k` on the state that leaves. -/
def Checked (msg : String) (f : BM Val) (k : CH → BufS → BufS × Py Val) : Prop :=
  ∀ (R : CH) (s : BufS),
    (s.ok = false → f R s = (s, .error (initErr s))) ∧
    (s.ok = true → ∀ t e, checkClosed msg R s = (t, .error e) → f R s = (t, .error e)) ∧
    (s.ok = true → ∀ t, checkClosed msg R s = (t, .ok ()) → f R s = k R t)

theorem checked_of (msg : String) (g : BM Val) : Checked msg (do checkInit; checkClosed msg; g) (fun R t => g R t) := by
  intro R s
  refine ⟨fun h => ?_, fun h t e hc => ?_, fun h t hc => ?_⟩
  · simp [bind_def, checkInit, get, thr, h]
  · simp only [bind_def, checkInit, get_apply, h, Bool.not_true, Bool.false_eq_true, if_false, pure_apply, hc]
  · simp only [bind_def, checkInit, get_apply, h, Bool.not_true, Bool.false_eq_true, if_false, pure_apply, hc]

theorem isClosed_plain (R : CH) (s : BufS) (hok : s.ok = true) (hb : s.hasBuf = true)
    (hn : s.rawNull = false) (hh : s.raw.hooks = []) (hc : s.raw.cs = []) :
    isClosed R s = ({ s with raw := (s.raw.enter .closed).1 }, .ok s.raw.closed) := by
  have h1 := onRaw_nohook .closed Raw.closedAttr R s hn hh
  have h2 : Raw.closedAttr (s.raw.enter .closed).1 = ((s.raw.enter .closed).1, .ok (.val (.bool s.raw.closed))) := by
    unfold Raw.closedAttr
    have : (s.raw.enter .closed).1.cs = [] := hc
    simp only [this]; rfl
  rw [h2] at h1
  unfold isClosed bufferedClosed truthC checkInit
  simp only [bind_def, get_apply, hb, hok, h1, Bool.not_true, Bool.false_eq_true, if_false, pure_apply, ofPy, put]
  rfl

/-- `CHECK_CLOSED` of a raw whose `closed` is an ordinary attribute: it is read once, and a closed
raw is an error only when nothing is read ahead. -/
theorem checkClosed_plain (msg : String) (R : CH) (s : BufS) (hok : s.ok = true) (hb : s.hasBuf = true)
    (hn : s.rawNull = false) (hh : s.raw.hooks = []) (hc : s.raw.cs = []) :
    checkClosed msg R s = ({ s with raw := (s.raw.enter .closed).1 },
      if s.raw.closed = true ∧ readahead s = 0 then .error (.valueError msg) else .ok ()) := by
  unfold checkClosed
  rw [bind_of_ok (isClosed_plain R s hok hb hn hh hc), bind_of_ok (get_apply R _)]
  have h3 : readahead { s with raw := (s.raw.enter .closed).1 } = readahead s := rfl
  rw [h3]
  rcases s.raw.closed <;> by_cases hz : readahead s = 0 <;> simp [hz, thr, pure_apply]

/-- Under a free lock a body runs with the lock held, and the lock is free afterwards. -/
theorem locked_free {α : Type} (m : BM α) (R : CH) (s t : BufS) (r : Py α) (hl : s.locked = false)
    (h : m R { s with locked := true } = (t, r)) (hc : t.crashed = false) (hg : t.lockGen = s.lockGen) :
    locked m R s = ({ t with locked := false }, r) := by
  unfold locked
  rw [bind_of_ok (enter_free R s hl), bind_of_ok (get_apply R _)]
  dsimp only
  have ha : attempt m R { s with locked := true } = (t, .ok r) := by
    unfold attempt; rw [h]; simp [hc]
  rw [bind_of_ok ha, bind_of_ok (get_apply R _)]
  simp only [hg, ne_eq, not_true_eq_false, if_false, bind_def, leave, mod, ofPy]

/-! ### `_bufferedreader_peek_unlocked` -/

def PeekUnlockedOf (f : BM Val) : Prop :=
  -- what is read ahead, untouched
  (∀ (R : CH) (s : BufS), s.hasBuf = true → 0 < readahead s → f R s = (s, .ok (.bytes (aheadBytes s)))) ∧
  -- else one refill from the start of the buffer, whose failure goes out
  (∀ (R : CH) (s t : BufS) (e : PyExc), readahead s ≤ 0 → fillBuffer R { s with readEnd := -1 } = (t, .error e) →
    f R s = (t, .error e)) ∧
  -- what it read, `b''` for `None`; the position is the start of the buffer
  (∀ (R : CH) (s t : BufS) (n : Int), readahead s ≤ 0 → t.hasBuf = true →
    fillBuffer R { s with readEnd := -1 } = (t, .ok n) →
    f R s = ({ t with pos := 0 }, .ok (.bytes (slice t.buffer 0 n.toNat)))) ∧
  -- the bytes are those of the stream where the caller is, and the caller stays there
  (∀ (m : Int) (R : CH) (s : BufS), Quiet m s → Sound s →
    ∃ t, Kept s t ∧ Sound t ∧ here t = here s ∧
      ((∃ d, f R s = (t, .ok (.bytes d)) ∧ d = slice s.raw.data (here s) d.length ∧ ahead t = d.length ∧
          (d = [] → Dry s.raw (here s))) ∨
       (∃ e, f R s = (t, .error e) ∧ RawErr s.raw e)))

theorem ahead_sound {s : BufS} (hr : s.readable = true) (so : Sound s) :
    0 ≤ readahead s ∧ ahead s ≤ s.raw.pos ∧ aheadBytes s = slice s.raw.data (here s) (ahead s) := by
  rcases so with h | ⟨h0, h1, h2, h3, h4⟩
  · have : readahead s = 0 := by simp [readahead, validRead, h]
    simp [aheadBytes, ahead, this, slice]
  · have : readahead s = s.readEnd - s.pos := by
      have : validRead s = true := by simp [validRead, hr]; omega
      simp [readahead, this, hr]
    refine ⟨by omega, by unfold ahead; rw [this]; exact h3, ?_⟩
    unfold aheadBytes here ahead; rw [this]; exact h4

theorem ahead_len {m : Int} {s : BufS} (q : Quiet m s) (so : Sound s) : (aheadBytes s).length = ahead s := by
  have hl := q.len
  rcases so with h | ⟨h0, h1, h2, h3, h4⟩
  · have : readahead s = 0 := by simp [readahead, validRead, h]
    simp [aheadBytes, ahead, this, slice]
  · have : readahead s = s.readEnd - s.pos := by
      have : validRead s = true := by simp [validRead, q.readable]; omega
      simp [readahead, this, q.readable]
    simp only [aheadBytes, ahead, this, slice, List.length_take, List.length_drop]; omega

theorem peekUnlocked_spec : PeekUnlockedOf peekUnlocked := by
  have A : ∀ (R : CH) (s : BufS), s.hasBuf = true → 0 < readahead s →
      peekUnlocked R s = (s, .ok (.bytes (aheadBytes s))) := by
    intro R s hb h
    simp [peekUnlocked, bufBytes, bind_def, get_apply, pure_apply, h, hb, aheadBytes, ahead]
  have B : ∀ (R : CH) (s t : BufS) (e : PyExc), readahead s ≤ 0 → fillBuffer R { s with readEnd := -1 } = (t, .error e) →
      peekUnlocked R s = (t, .error e) := by
    intro R s t e h hf
    unfold peekUnlocked
    simp only [bind_def, get_apply, if_neg (Int.not_lt.2 h), resetRead, mod, hf]
  have C : ∀ (R : CH) (s t : BufS) (n : Int), readahead s ≤ 0 → t.hasBuf = true →
      fillBuffer R { s with readEnd := -1 } = (t, .ok n) →
      peekUnlocked R s = ({ t with pos := 0 }, .ok (.bytes (slice t.buffer 0 n.toNat))) := by
    intro R s t n h hb hf
    unfold peekUnlocked
    simp only [bind_def, get_apply, if_neg (Int.not_lt.2 h), resetRead, mod, hf, bufBytes, hb]
    by_cases hn : n = -2
    · subst hn; simp [pure_apply, slice]
    · simp [pure_apply, hn]
  refine ⟨A, B, C, ?_⟩
  intro m R s q so
  obtain ⟨a0, a1, a2⟩ := ahead_sound q.readable so
  by_cases h : 0 < readahead s
  · have hl := ahead_len q so
    refine ⟨s, ⟨rfl, .refl q.hooks, rfl⟩, so, rfl, .inl ⟨aheadBytes s, A R s q.buf h, by rw [hl]; exact a2, hl.symm, ?_⟩⟩
    intro h0; rw [h0] at hl; simp [ahead] at hl; omega
  · have hz : readahead s = 0 := by omega
    have ha : ahead s = 0 := by unfold ahead; omega
    have hhere : here s = s.raw.pos := by simp [here, ha]
    have k0 : Kept s { s with readEnd := -1 } := ⟨rfl, .refl q.hooks, rfl⟩
    have hst : fillStart { s with readEnd := -1 } = 0 := by simp [fillStart, validRead]
    have hs := q.size
    obtain ⟨r, a, hk, hh⟩ := fill_spec.2 m R _ (k0.quiet q) (by rw [hst]; exact Int.le_refl _) (by rw [hst]; exact Int.le_of_lt hs)
    have none_case : ∀ (n : Int), n.toNat = 0 → fillBuffer R { s with readEnd := -1 } = ({ s with readEnd := -1, raw := r, absPos := a }, .ok n) →
        r.pos = s.raw.pos → Dry s.raw s.raw.pos →
        ∃ t, Kept s t ∧ Sound t ∧ here t = here s ∧
          ((∃ d, peekUnlocked R s = (t, .ok (.bytes d)) ∧ d = slice s.raw.data (here s) d.length ∧ ahead t = d.length ∧
              (d = [] → Dry s.raw (here s))) ∨ (∃ e, peekUnlocked R s = (t, .error e) ∧ RawErr s.raw e)) := by
      intro n hn hf hp hd
      refine ⟨{ s with readEnd := -1, raw := r, absPos := a, pos := 0 }, ⟨rfl, hk, rfl⟩, .inl rfl, ?_, .inl ⟨[], ?_, by simp [slice], ?_, fun _ => by rw [hhere]; exact hd⟩⟩
      · rw [hhere, ← hp]; simp [here, ahead, readahead, validRead]
      · rw [C R s _ n (by omega) (by exact q.buf) hf, hn]; simp [slice]
      · simp [ahead, readahead, validRead]
    rcases hh with ⟨hf, hp, hb⟩ | ⟨hf, hp, hd⟩ | ⟨d, hd0, hf, hl, hd, hp⟩ | ⟨e, hf, hp, he⟩
    · exact none_case (-2) rfl hf hp (.inl hb)
    · refine none_case 0 rfl hf hp (hd.resolve_left ?_)
      rw [hst]; exact fun h => by dsimp only at h; omega
    · rw [hst] at hf hl
      have hlen : 0 < d.length := List.length_pos_iff.2 hd0
      have hbl := q.len
      have hsl := slice_writeAt s.buffer d 0 d.length (by omega) (Nat.le_refl _)
      rw [List.take_length] at hsl
      have hv : validRead { s with readEnd := 0 + d.length, raw := r, absPos := a, buffer := writeAt s.buffer (0 : Int).toNat d, rawPos := 0 + d.length, pos := 0 } = true := by
        simp only [validRead, q.readable, Bool.true_and, bne_iff_ne]; omega
      refine ⟨{ s with readEnd := 0 + d.length, raw := r, absPos := a, buffer := writeAt s.buffer (0 : Int).toNat d, rawPos := 0 + d.length, pos := 0 },
        ⟨rfl, hk, ?_⟩, .inr ⟨Int.le_refl _, by dsimp only; omega, hl, by dsimp only; dsimp only at hp; omega, ?_⟩, ?_, .inl ⟨d, ?_, by rw [hhere]; exact hd, ?_, fun h => absurd h hd0⟩⟩
      · simp only [writeAt_length]; dsimp only at hl; omega
      · have e1 : (0 + (d.length : Int) - 0).toNat = d.length := by omega
        dsimp only at hp hd ⊢
        rw [e1, hp, hk.data, Nat.add_sub_cancel, ← hd]; exact hsl
      · have e1 : (0 + (d.length : Int) - 0).toNat = d.length := by omega
        rw [hhere]
        simp only [here, ahead, readahead]; rw [hv]
        simp only [q.readable, Bool.and_self, if_true, e1]; dsimp only at hp; omega
      · rw [C R s _ _ (by omega) (by exact q.buf) hf]
        exact congrArg (fun x => (_, Except.ok (Val.bytes x))) hsl
      · simp only [ahead, readahead]; rw [hv]
        simp only [q.readable, Bool.and_self, if_true]; omega
    · refine ⟨{ s with readEnd := -1, raw := r, absPos := a }, ⟨rfl, hk, rfl⟩, .inl rfl, ?_, .inr ⟨e, B R s _ e (by omega) hf, he⟩⟩
      rw [hhere, ← hp]; simp [here, ahead, readahead, validRead]

/-! ### `read`, `read1`, `peek` -/

/-- An initialized reader, no method of it running, whose raw is quiet. -/
structure Ready (m : Int) (s : BufS) : Prop where
  ok : s.ok = true
  free : s.locked = false
  ro : s.writable = false
  cs : s.raw.cs = []
  quiet : Quiet m s
  sound : Sound s

/-- What a read of at most `n` bytes that gave `v` did: the bytes are those of the stream where the
caller was, and the caller is after them; `None` only when nothing was read and the raw said
`None`. -/
def Gave (s t : BufS) (v : Val) (n : Int) : Prop :=
  (∃ d, v = .bytes d ∧ d = slice s.raw.data (here s) d.length ∧ here t = here s + d.length ∧ (d.length : Int) ≤ n) ∨
  (v = .none ∧ here t = here s ∧ ahead s = 0 ∧ .block ∈ s.raw.rs)

def readRest (n : Int) (R : CH) (t : BufS) : BufS × Py Val :=
  if n = -1 then locked readAll R t
  else if n ≤ readahead t then readGeneric n R t
  else locked (readGeneric n) R t

def ReadOf (f : Int → BM Val) : Prop :=
  -- the order: initialized, the argument, closed, then the bytes read ahead without the lock
  (∀ (n : Int) (R : CH) (s : BufS), s.ok = false → f n R s = (s, .error (initErr s))) ∧
  (∀ (n : Int) (R : CH) (s : BufS), s.ok = true → n < -1 →
    f n R s = (s, .error (.valueError "read length must be non-negative or -1"))) ∧
  (∀ (n : Int), -1 ≤ n → Checked "read of closed file" (f n) (fun R t => readRest n R t)) ∧
  -- a closed raw with nothing read ahead
  (∀ (m n : Int) (R : CH) (s : BufS), Ready m s → -1 ≤ n → s.raw.closed = true → ahead s = 0 →
    ∃ r, RawKept s.raw r ∧ f n R s = ({ s with raw := r }, .error (.valueError "read of closed file"))) ∧
  -- `read(n)` of a quiet reader
  (∀ (m n : Int) (R : CH) (s : BufS), Ready m s → 0 ≤ n → n ≤ m → (allocBytes n = .ok () ∨ n ≤ ahead s) →
    (s.raw.closed = false ∨ 0 < ahead s) →
    ∃ t, Kept s t ∧ Ready m t ∧
      ((∃ v, f n R s = (t, .ok v) ∧ Gave s t v n ∧
          ((v.bytesOf.length : Int) < n → Dry s.raw (here s + v.bytesOf.length))) ∨
       (∃ e, f n R s = (t, .error e) ∧ RawErr s.raw e)))

theorem readGeneric_fast (n : Int) (R : CH) (s : BufS) (h : n ≤ readahead s) :
    readGeneric n R s = (match readFast n R s with
      | (t, .ok (some d)) => (t, .ok (.bytes d)) | (t, .ok none) => (t, .ok (.bytes [])) | (t, .error e) => (t, .error e)) := by
  unfold readGeneric
  simp only [bind_def, get_apply, if_pos h]
  rcases readFast n R s with ⟨t, e | _ | d⟩ <;> rfl

theorem readFast_some (n : Int) (R : CH) (s : BufS) (h : n ≤ readahead s) (t : BufS) : readFast n R s ≠ (t, .ok none) := by
  unfold readFast bufBytes
  simp only [bind_def, get_apply, if_pos h]
  split <;> (try split) <;> (try split) <;> simp [bind_def, mod, thr, pure_apply, crash, corruptC]

def readRestM (n : Int) : BM Val := fun R t => readRest n R t

theorem read_rest (n : Int) (h : -1 ≤ n) : read n = (do checkInit; checkClosed "read of closed file"; readRestM n) := by
  funext R s
  unfold read
  simp only [bind_def, if_neg (show ¬ n < -1 by omega), pure_apply]
  rcases checkInit R s with ⟨s1, e | u⟩
  · rfl
  · simp only [bind_def]
    rcases checkClosed "read of closed file" R s1 with ⟨s2, e | u⟩
    · rfl
    · dsimp only
      unfold readRestM readRest
      by_cases h1 : n = -1
      · simp only [h1, if_true]
      · simp only [h1, if_false, bind_def]
        by_cases h2 : n ≤ readahead s2
        · rw [if_pos h2, readGeneric_fast n R s2 h2]
          rcases hf : readFast n R s2 with ⟨t, e | _ | d⟩
          · rfl
          · exact absurd hf (readFast_some n R s2 h2 t)
          · rfl
        · rw [if_neg h2, readFast_no n R s2 h2]

theorem Kept.lift {s t : BufS} {r : Raw} {l : Bool} (hr : RawKept s.raw r)
    (k : Kept { s with raw := r, locked := l } t) : Kept s { t with locked := s.locked } := by
  refine ⟨?_, hr.trans k.raw, k.len⟩
  have := k.frame
  unfold Frame at *
  rw [this]

theorem Ready.kept {m : Int} {s t : BufS} (h : Ready m s) (k : Kept s t) (so : Sound t) : Ready m t := by
  have f := k.frame
  unfold Frame at f
  exact ⟨by rw [f]; exact h.ok, by rw [f]; exact h.free, by rw [f]; exact h.ro, k.raw.cs.trans h.cs, k.quiet h.quiet, so⟩

theorem enter_kept {r : Raw} (h : r.hooks = []) (c : RCall) : RawKept r (r.enter c).1 :=
  ⟨rfl, h, rfl, rfl, fun _ h => h, Nat.le_refl _⟩

/-- A locked body that keeps the frame. -/
theorem locked_kept {α : Type} (f : BM α) (R : CH) (s t : BufS) (r : Py α) (hl : s.locked = false) (hc : s.crashed = false)
    (k : Kept { s with locked := true } t) (h : f R { s with locked := true } = (t, r)) :
    locked f R s = ({ t with locked := false }, r) := by
  have fr := k.frame
  unfold Frame at fr
  exact locked_free f R s t r hl h (by rw [fr]; exact hc) (by rw [fr])

theorem read_spec : ReadOf read := by
  have A : ∀ (n : Int) (R : CH) (s : BufS), s.ok = false → read n R s = (s, .error (initErr s)) := by
    intro n R s h; simp [read, bind_def, checkInit, get, thr, h]
  have C : ∀ (n : Int), -1 ≤ n → Checked "read of closed file" (read n) (fun R t => readRest n R t) := by
    intro n h; rw [read_rest n h]; exact checked_of _ (readRestM n)
  refine ⟨A, ?_, C, ?_, ?_⟩
  · intro n R s h hn
    simp [read, bind_def, checkInit, get, thr, h, hn, pure_apply]
  · intro m n R s y hn hc ha
    have hz : readahead s = 0 := by
      have := (ahead_sound y.quiet.readable y.sound).1; unfold ahead at ha; omega
    have h := checkClosed_plain "read of closed file" R s y.ok y.quiet.buf y.quiet.raw y.quiet.hooks y.cs
    rw [if_pos ⟨hc, hz⟩] at h
    exact ⟨_, enter_kept y.quiet.hooks _, (C n hn R s).2.1 y.ok _ _ h⟩
  · intro m n R s y h0 hm hal hcl
    have h := checkClosed_plain "read of closed file" R s y.ok y.quiet.buf y.quiet.raw y.quiet.hooks y.cs
    have hne : ¬ (s.raw.closed = true ∧ readahead s = 0) := by
      rintro ⟨h1, h2⟩; rcases hcl with h | h
      · rw [h] at h1; cases h1
      · unfold ahead at h; omega
    rw [if_neg hne] at h
    have hf : read n R s = readRest n R { s with raw := (s.raw.enter .closed).1 } := (C n (by omega) R s).2.2 y.ok _ h
    rw [hf]
    obtain ⟨a0, a1, a2⟩ := ahead_sound y.quiet.readable y.sound
    have hah : (ahead s : Int) = readahead s := by unfold ahead; omega
    have hrk := enter_kept y.quiet.hooks .closed
    unfold readRest
    rw [if_neg (show ¬ n = -1 by omega)]
    have hra : readahead { s with raw := (s.raw.enter .closed).1 } = readahead s := rfl
    rw [hra]
    by_cases hle : n ≤ readahead s
    · -- from the bytes read ahead
      rw [if_pos hle, generic_spec.1 n R _ (by exact y.quiet.buf) (by exact hle)]
      have k : Kept s { s with raw := (s.raw.enter .closed).1, pos := s.pos + n } := ⟨rfl, hrk, rfl⟩
      have hs : Sound { s with raw := (s.raw.enter .closed).1, pos := s.pos + n } ∧
          (ahead { s with raw := (s.raw.enter .closed).1, pos := s.pos + n } = ahead s - n.toNat) := by
        rcases y.sound with e | ⟨e0, e1, e2, e3, e4⟩
        · have hz : readahead s = 0 := by simp [readahead, validRead, e]
          refine ⟨.inl e, ?_⟩
          simp [ahead, readahead, validRead, e]
        · by_cases hv : s.readEnd = -1
          · have hz : readahead s = 0 := by simp [readahead, validRead, hv]
            refine ⟨.inl hv, ?_⟩
            simp [ahead, readahead, validRead, hv]
          · have hv1 : validRead s = true := by simp [validRead, y.quiet.readable, hv]
            have hr1 : readahead s = s.readEnd - s.pos := by simp [readahead, hv1, y.quiet.readable]
            have hr2 : readahead { s with raw := (s.raw.enter .closed).1, pos := s.pos + n } = s.readEnd - (s.pos + n) := by
              have : validRead { s with raw := (s.raw.enter .closed).1, pos := s.pos + n } = true := hv1
              simp only [readahead]; rw [this]; simp [y.quiet.readable]
            refine ⟨.inr ⟨by dsimp only; omega, by dsimp only; omega, e2, ?_, ?_⟩, by unfold ahead; rw [hr1, hr2]; omega⟩
            · show (s.readEnd - (s.pos + n)).toNat ≤ s.raw.pos; omega
            · show slice s.buffer (s.pos + n).toNat (s.readEnd - (s.pos + n)).toNat =
                slice s.raw.data (s.raw.pos - (s.readEnd - (s.pos + n)).toNat) (s.readEnd - (s.pos + n)).toNat
              have e5 := congrArg (slice · n.toNat (s.readEnd - (s.pos + n)).toNat) e4
              rw [slice_slice _ _ _ _ _ (by omega), slice_slice _ _ _ _ _ (by omega)] at e5
              have i1 : (s.pos + n).toNat = s.pos.toNat + n.toNat := by omega
              have i2 : s.raw.pos - (s.readEnd - (s.pos + n)).toNat = s.raw.pos - (s.readEnd - s.pos).toNat + n.toNat := by omega
              rw [i1, i2]; exact e5
      have hb : slice s.buffer s.pos.toNat n.toNat = slice s.raw.data (here s) n.toNat := by
        have := congrArg (List.take n.toNat) a2
        have hn : n.toNat ≤ ahead s := by omega
        simpa [aheadBytes, slice, List.take_take, Nat.min_eq_left hn] using this
      have hl : (slice s.buffer s.pos.toNat n.toNat).length = n.toNat := by
        have h1 := congrArg (List.take n.toNat) (rfl : aheadBytes s = _)
        have h2 := ahead_len y.quiet y.sound
        have h3 : slice s.buffer s.pos.toNat n.toNat = (aheadBytes s).take n.toNat := by
          simp only [aheadBytes, slice, List.take_take]; congr 1; omega
        rw [h3, List.length_take, h2]; omega
      refine ⟨_, k, y.kept k hs.1, .inl ⟨_, rfl, .inl ⟨_, rfl, by rw [hl]; exact hb, ?_, by rw [hl]; omega⟩, ?_⟩⟩
      · rw [hl]; unfold here; rw [hs.2]
        show s.raw.pos - _ = _; omega
      · intro hx
        have : (Val.bytesOf (.bytes (slice s.buffer s.pos.toNat n.toNat))).length = n.toNat := hl
        dsimp only at hx; omega
    · -- under the lock
      rw [if_neg hle]
      have hal' : allocBytes n = .ok () := hal.resolve_right (by omega)
      let u : BufS := { s with raw := (s.raw.enter .closed).1, locked := true }
      have hut : Kept s { passed u with locked := s.locked } := ⟨rfl, hrk, rfl⟩
      have hq : Quiet m (passed u) := by
        have := hut.quiet y.quiet
        exact ⟨this.readable, this.raw, this.hooks, this.buf, this.size, this.max, this.len, this.mask, this.honest, this.crashed⟩
      obtain ⟨w, kw, sw, hh⟩ := generic_spec.2.2.2 m n R u (passed u) y.quiet.buf a0 (by show readahead s < n; omega) hm hal'
        (.inr ⟨y.ro, rfl⟩) hq
      have kw' : Kept u w := by
        refine ⟨?_, kw.raw, kw.len⟩
        have := kw.frame; unfold Frame at *; rw [this]; rfl
      have run : ∀ r, readGeneric n R u = (w, r) →
          locked (readGeneric n) R { s with raw := (s.raw.enter .closed).1 } = ({ w with locked := false }, r) :=
        fun r hr => locked_kept _ R _ w r y.free y.quiet.crashed kw' hr
      have kf : Kept s { w with locked := false } := by
        have := Kept.lift (s := s) (l := true) hrk kw'; rwa [y.free] at this
      have hw : here { w with locked := false } = here w := rfl
      have hap : aheadBytes u = slice s.raw.data (here s) (ahead s) := a2
      refine ⟨_, kf, y.kept kf sw, ?_⟩
      have hpos : here s + ahead s = s.raw.pos := by unfold here; omega
      rcases hh with ⟨d, v, e0, e1, e2, e3, e4, e5⟩ | ⟨e, e0, he⟩
      · change d = slice s.raw.data s.raw.pos d.length at e1
        change here w = s.raw.pos + d.length at e2
        change (ahead s : Int) + d.length ≤ n at e3
        have hau : (aheadBytes u).length = ahead s := (ahead_len y.quiet y.sound : (aheadBytes s).length = ahead s)
        have hall : aheadBytes u ++ d = slice s.raw.data (here s) (aheadBytes u ++ d).length := by
          rw [List.length_append, hau, ← slice_append, hpos, ← hap, ← e1]
        have hlen : (aheadBytes u ++ d).length = ahead s + d.length := by
          rw [List.length_append, hau]
        refine .inl ⟨v, run _ e0, ?_, ?_⟩
        · rcases e5 with rfl | ⟨rfl, e6, e7⟩
          · exact .inl ⟨_, rfl, hall, by rw [hw, e2, hlen]; omega, by rw [hlen]; omega⟩
          · have h0 : ahead s + d.length = 0 := by rw [← hlen, e6]; rfl
            exact .inr ⟨rfl, by rw [hw, e2]; omega, by omega, hrk.rs _ e7⟩
        · rcases e5 with rfl | ⟨rfl, e6, e7⟩
          · intro hx
            have hx : ((aheadBytes u ++ d).length : Int) < n := hx
            have := (e4 (by show (ahead s : Int) + d.length < n; rw [hlen] at hx; omega)).mono hrk
            have hg : here s + (aheadBytes u ++ d).length = s.raw.pos + d.length := by omega
            show Dry s.raw (here s + (aheadBytes u ++ d).length)
            rw [hg]; exact this
          · exact fun _ => .inl (hrk.rs _ e7)
      · exact .inr ⟨e, run _ e0, he.mono hrk⟩

/-- The first step of every read of a ready reader: `raw.closed` is read, and only the log of the
raw stream changes. -/
theorem ready_checked {m : Int} {s : BufS} (y : Ready m s) (msg : String) (R : CH)
    (hcl : s.raw.closed = false ∨ 0 < ahead s) :
    checkClosed msg R s = ({ s with raw := (s.raw.enter .closed).1 }, .ok ()) := by
  have h := checkClosed_plain msg R s y.ok y.quiet.buf y.quiet.raw y.quiet.hooks y.cs
  rw [if_neg] at h
  · exact h
  · rintro ⟨h1, h2⟩; rcases hcl with h | h
    · rw [h] at h1; cases h1
    · unfold ahead at h; omega

theorem Quiet.lock {m : Int} {s : BufS} (q : Quiet m s) (r : Raw) (k : RawKept s.raw r) (l : Bool) :
    Quiet m { s with raw := r, locked := l } :=
  ⟨q.readable, q.raw, k.hooks, q.buf, q.size, q.max, q.len, q.mask, fun x hx => q.honest x (k.rs x hx), q.crashed⟩

theorem Sound.lock {s : BufS} (so : Sound s) (r : Raw) (k : RawKept s.raw r) (hp : r.pos = s.raw.pos) (l : Bool) :
    Sound { s with raw := r, locked := l } := by
  rcases so with h | ⟨h0, h1, h2, h3, h4⟩
  · exact .inl h
  · exact .inr ⟨h0, h1, h2, by rw [hp]; exact h3, by rw [hp, k.data]; exact h4⟩

/-! ### `peek` -/

/-- The body of `peek` under the lock. -/
def peekBody : BM Val := do
  let s ← get
  if s.writable then flushRewind
  peekUnlocked

def PeekOf (f body : BM Val) : Prop :=
  Checked "peek of closed file" f (fun R t => locked body R t) ∧
  -- under the lock: a writable object is flushed first, and a failure of that goes out
  (∀ (R : CH) (s t : BufS) (e : PyExc), s.writable = true → flushRewind R s = (t, .error e) → body R s = (t, .error e)) ∧
  (∀ (R : CH) (s t : BufS), s.writable = true → flushRewind R s = (t, .ok ()) → body R s = peekUnlocked R t) ∧
  (∀ (R : CH) (s : BufS), s.writable = false → body R s = peekUnlocked R s) ∧
  -- a closed raw with nothing read ahead
  (∀ (m : Int) (R : CH) (s : BufS), Ready m s → s.raw.closed = true → ahead s = 0 →
    ∃ r, RawKept s.raw r ∧ f R s = ({ s with raw := r }, .error (.valueError "peek of closed file"))) ∧
  -- a quiet reader: the bytes at the caller's place, which does not move
  (∀ (m : Int) (R : CH) (s : BufS), Ready m s → (s.raw.closed = false ∨ 0 < ahead s) →
    ∃ t, Kept s t ∧ Ready m t ∧ here t = here s ∧
      ((∃ d, f R s = (t, .ok (.bytes d)) ∧ d = slice s.raw.data (here s) d.length ∧ ahead t = d.length ∧
          (0 < ahead s → d.length = ahead s) ∧ (d = [] → Dry s.raw (here s))) ∨
       (∃ e, f R s = (t, .error e) ∧ RawErr s.raw e)))

theorem peek_spec : PeekOf peek peekBody := by
  have C : Checked "peek of closed file" peek (fun R t => locked peekBody R t) := checked_of _ (locked peekBody)
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · intro R s t e hw hf; unfold peekBody; simp only [bind_def, get_apply, hw, if_true, hf]
  · intro R s t hw hf; unfold peekBody; simp only [bind_def, get_apply, hw, if_true, hf]
  · intro R s hw; unfold peekBody; simp only [bind_def, get_apply, hw, Bool.false_eq_true, if_false]
  · intro m R s y hc ha
    have hz : readahead s = 0 := by
      have := (ahead_sound y.quiet.readable y.sound).1; unfold ahead at ha; omega
    have h := checkClosed_plain "peek of closed file" R s y.ok y.quiet.buf y.quiet.raw y.quiet.hooks y.cs
    rw [if_pos ⟨hc, hz⟩] at h
    exact ⟨_, enter_kept y.quiet.hooks _, (C R s).2.1 y.ok _ _ h⟩
  · intro m R s y hcl
    have hf : peek R s = locked peekBody R { s with raw := (s.raw.enter .closed).1 } :=
      (C R s).2.2 y.ok _ (ready_checked y _ R hcl)
    have hrk := enter_kept y.quiet.hooks .closed
    let u : BufS := { s with raw := (s.raw.enter .closed).1, locked := true }
    have qu : Quiet m u := y.quiet.lock _ hrk true
    have su : Sound u := y.sound.lock _ hrk rfl true
    have hb : peekBody R u = peekUnlocked R u := by
      unfold peekBody; simp only [bind_def, get_apply]
      rw [if_neg (by show ¬ s.writable = true; rw [y.ro]; simp)]
    obtain ⟨w, kw, sw, hw, hh⟩ := peekUnlocked_spec.2.2.2 m R u qu su
    have kf : Kept s { w with locked := false } := by
      have := Kept.lift (s := s) (l := true) hrk kw; rwa [y.free] at this
    have run : ∀ r, peekUnlocked R u = (w, r) → peek R s = ({ w with locked := false }, r) := fun r hr => by
      rw [hf]; exact locked_kept _ R _ w r y.free y.quiet.crashed kw (hb.trans hr)
    refine ⟨_, kf, y.kept kf sw, hw, ?_⟩
    rcases hh with ⟨d, e0, e1, e2, e3⟩ | ⟨e, e0, he⟩
    · refine .inl ⟨d, run _ e0, e1, e2, fun hp => ?_, fun h => (e3 h).mono hrk⟩
      have a0 := (ahead_sound y.quiet.readable y.sound).1
      have h2 := peekUnlocked_spec.1 R u y.quiet.buf (by show 0 < readahead s; unfold ahead at hp; omega)
      rw [h2] at e0
      injection e0 with _ e0; injection e0 with e0; injection e0 with e0; injection e0 with e0
      rw [← e0]
      exact (ahead_len y.quiet y.sound : (aheadBytes s).length = ahead s)
    · exact .inr ⟨e, run _ e0, he.mono hrk⟩

/-! ### `read1` -/

/-- The body of `read1` under the lock: one raw read. -/
def read1Body (n : Int) : BM Val := do
  let s ← get
  if s.writable then flushRewind
  resetRead
  newWriter n
  let (r, d) ← rawRead none none n (fuelOf s)
  pure (.bytes (if r = -2 then [] else pad r d uninit))

/-- After the checks, with `n` not negative. -/
def read1Rest (n : Int) (R : CH) (t : BufS) : BufS × Py Val :=
  if n = 0 then (t, .ok (.bytes []))
  else if 0 < readahead t then readGeneric (min (readahead t) n) R t
  else locked (read1Body n) R t

def Read1Of (f body : Int → BM Val) : Prop :=
  -- a negative argument is the buffer size, taken before `closed` is looked at
  (∀ (n : Int) (R : CH) (s : BufS), s.ok = false → f n R s = (s, .error (initErr s))) ∧
  (∀ (n : Int) (R : CH) (s t : BufS) (e : PyExc), s.ok = true → checkClosed "read of closed file" R s = (t, .error e) →
    f n R s = (t, .error e)) ∧
  (∀ (n : Int) (R : CH) (s t : BufS), s.ok = true → checkClosed "read of closed file" R s = (t, .ok ()) →
    let k := if n < 0 then s.size else n
    f n R s = if k = 0 then (t, .ok (.bytes []))
      else if 0 < readahead t then readGeneric (min (readahead t) k) R t
      else locked (body k) R t) ∧
  -- under the lock: the flush of a writable object, room for `n` bytes, one raw read
  (∀ (n : Int) (R : CH) (s t : BufS) (e : PyExc), s.writable = true → flushRewind R s = (t, .error e) →
    body n R s = (t, .error e)) ∧
  (∀ (n : Int) (R : CH) (s t : BufS),
    (s.writable = true ∧ flushRewind R s = (t, .ok ()) ∨ s.writable = false ∧ t = s) →
    let u : BufS := { t with readEnd := -1 }
    (∀ e, 0 ≤ n → allocBytes n = .error e → body n R s = (u, .error e)) ∧
    (n < 0 → body n R s = (u, .error (.valueError "size must be >= 0"))) ∧
    (0 ≤ n → allocBytes n = .ok () → ∀ fuel, fuel = fuelOf s →
      (∀ w e, rawRead none none n fuel R u = (w, .error e) → body n R s = (w, .error e)) ∧
      (∀ w d, rawRead none none n fuel R u = (w, .ok (-2, d)) → body n R s = (w, .ok (.bytes []))) ∧
      (∀ w d, rawRead none none n fuel R u = (w, .ok ((d.length : Int), d)) → body n R s = (w, .ok (.bytes d))))) ∧
  -- a quiet reader: what is read ahead, or one raw read; the caller is after the bytes
  (∀ (m n : Int) (R : CH) (s : BufS), Ready m s → (s.raw.closed = false ∨ 0 < ahead s) → n ≤ m →
    let k := if n < 0 then s.size else n
    allocBytes k = .ok () →
    ∃ t, Kept s t ∧ Ready m t ∧
      ((∃ d, f n R s = (t, .ok (.bytes d)) ∧ d = slice s.raw.data (here s) d.length ∧ here t = here s + d.length ∧
          (d.length : Int) ≤ k ∧ (0 < ahead s → (d.length : Int) = min (ahead s : Int) k) ∧
          (d = [] → k = 0 ∨ Dry s.raw (here s))) ∨
       (∃ e, f n R s = (t, .error e) ∧ RawErr s.raw e)))

theorem read1_after (n : Int) (R : CH) (s t : BufS) (hok : s.ok = true)
    (hc : checkClosed "read of closed file" R s = (t, .ok ())) :
    read1 n R s = read1Rest (if n < 0 then s.size else n) R t := by
  unfold read1
  simp only [bind_def, checkInit, get_apply, hok, Bool.not_true, Bool.false_eq_true, if_false, pure_apply, hc]
  generalize (if n < 0 then s.size else n) = k
  unfold read1Rest
  by_cases h0 : k = 0
  · simp only [h0, if_true, pure_apply]
  · simp only [h0, if_false, bind_def, get_apply]
    by_cases h1 : 0 < readahead t
    · rw [if_pos h1, if_pos h1, readGeneric_fast _ R t (by omega)]
      simp only [bind_def]
      rcases readFast (min (readahead t) k) R t with ⟨w, e | _ | d⟩ <;> rfl
    · rw [if_neg h1, if_neg h1]; rfl

theorem read1Body_run (n : Int) (R : CH) (s t : BufS)
    (h : s.writable = true ∧ flushRewind R s = (t, .ok ()) ∨ s.writable = false ∧ t = s) :
    read1Body n R s = (do newWriter n
                          let (r, d) ← rawRead none none n (fuelOf s)
                          pure (Val.bytes (if r = -2 then [] else pad r d uninit)) : BM Val) R { t with readEnd := -1 } := by
  unfold read1Body
  rcases h with ⟨hw, h⟩ | ⟨hw, rfl⟩
  · simp only [bind_def, get_apply, hw, if_true, h, resetRead, mod]
  · simp only [bind_def, get_apply, hw, Bool.false_eq_true, if_false, resetRead, mod]

theorem read1Body_spec (n : Int) (R : CH) (s t : BufS)
    (h : s.writable = true ∧ flushRewind R s = (t, .ok ()) ∨ s.writable = false ∧ t = s) :
    let u : BufS := { t with readEnd := -1 }
    (∀ e, 0 ≤ n → allocBytes n = .error e → read1Body n R s = (u, .error e)) ∧
    (n < 0 → read1Body n R s = (u, .error (.valueError "size must be >= 0"))) ∧
    (0 ≤ n → allocBytes n = .ok () → ∀ fuel, fuel = fuelOf s →
      (∀ w e, rawRead none none n fuel R u = (w, .error e) → read1Body n R s = (w, .error e)) ∧
      (∀ w d, rawRead none none n fuel R u = (w, .ok (-2, d)) → read1Body n R s = (w, .ok (.bytes []))) ∧
      (∀ w d, rawRead none none n fuel R u = (w, .ok ((d.length : Int), d)) → read1Body n R s = (w, .ok (.bytes d)))) := by
  intro u
  rw [read1Body_run n R s t h]
  simp only [bind_def]
  refine ⟨fun e h0 ha => ?_, fun h0 => ?_, fun h0 ha fuel hfu => ⟨fun w e hr => ?_, fun w d hr => ?_, fun w d hr => ?_⟩⟩
  · have : newWriter n R u = (u, .error e) := by unfold newWriter; rw [if_neg (by omega), ha]; rfl
    rw [this]
  · have : newWriter n R u = (u, .error (.valueError "size must be >= 0")) := by unfold newWriter; rw [if_pos h0]; rfl
    rw [this]
  · subst hfu; rw [newWriter_ok n h0 ha]; dsimp only; rw [hr]
  · subst hfu; rw [newWriter_ok n h0 ha]; dsimp only; rw [hr]; rfl
  · subst hfu; rw [newWriter_ok n h0 ha]; dsimp only; rw [hr]
    have : ¬ ((d.length : Int) = -2) := by omega
    simp only [this, if_false, pad_self, pure_apply]

theorem read1_spec : Read1Of read1 read1Body := by
  refine ⟨?_, ?_, fun n R s t h hc => read1_after n R s t h hc, ?_, fun n R s t h => read1Body_spec n R s t h, ?_⟩
  · intro n R s h; simp [read1, bind_def, checkInit, get, thr, h]
  · intro n R s t e h hc
    simp [read1, bind_def, checkInit, get, pure_apply, h, hc]
  · intro n R s t e hw hf; unfold read1Body; simp only [bind_def, get_apply, hw, if_true, hf]
  · intro m n R s y hcl hm k hal
    have hk0 : 0 ≤ k := by have := y.quiet.size; show 0 ≤ (if n < 0 then s.size else n); split <;> omega
    have hkm : k ≤ m := by have := y.quiet.max; show (if n < 0 then s.size else n) ≤ m; split <;> omega
    have hrk := enter_kept y.quiet.hooks .closed
    have hf : read1 n R s = read1Rest k R { s with raw := (s.raw.enter .closed).1 } :=
      read1_after n R s _ y.ok (ready_checked y _ R hcl)
    obtain ⟨a0, a1, a2⟩ := ahead_sound y.quiet.readable y.sound
    have hah : (ahead s : Int) = readahead s := by unfold ahead; omega
    have k1 : Kept s { s with raw := (s.raw.enter .closed).1 } := ⟨rfl, hrk, rfl⟩
    have s1 : Sound { s with raw := (s.raw.enter .closed).1 } := y.sound.lock _ hrk rfl s.locked
    rw [hf]; unfold read1Rest
    by_cases h0 : k = 0
    · rw [if_pos h0]
      refine ⟨_, k1, y.kept k1 s1, .inl ⟨[], rfl, by simp [slice], rfl, by simp [hk0], fun _ => ?_, fun _ => .inl h0⟩⟩
      simp [h0]; omega
    · rw [if_neg h0]
      by_cases h1 : 0 < readahead s
      · -- the same as `read(min(ahead, k))`
        have hra : readahead { s with raw := (s.raw.enter .closed).1 } = readahead s := rfl
        rw [hra, if_pos h1]
        have hle : min (readahead s) k ≤ readahead s := by omega
        have hrd : read (min (readahead s) k) R s = readGeneric (min (readahead s) k) R { s with raw := (s.raw.enter .closed).1 } := by
          have h2 : read (min (readahead s) k) R s = readRest (min (readahead s) k) R { s with raw := (s.raw.enter .closed).1 } :=
            (read_spec.2.2.1 _ (by omega) R s).2.2 y.ok _ (ready_checked y _ R hcl)
          rw [h2]; unfold readRest; rw [if_neg (by omega), hra, if_pos hle]
        have hv := generic_spec.1 (min (readahead s) k) R { s with raw := (s.raw.enter .closed).1 } (by exact y.quiet.buf) (by exact hle)
        obtain ⟨t, kt, yt, h3⟩ := read_spec.2.2.2.2 m (min (readahead s) k) R s y (by omega) (by omega) (.inr (by omega)) hcl
        rw [hrd] at h3
        rw [hv] at h3 ⊢
        have hl : (slice s.buffer s.pos.toNat (min (readahead s) k).toNat).length = (min (readahead s) k).toNat := by
          have h2 := ahead_len y.quiet y.sound
          have h3 : slice s.buffer s.pos.toNat (min (readahead s) k).toNat = (aheadBytes s).take (min (readahead s) k).toNat := by
            simp only [aheadBytes, slice, List.take_take]; congr 1; omega
          rw [h3, List.length_take, h2]; omega
        rcases h3 with ⟨v, e0, g, -⟩ | ⟨e, e0, -⟩
        · injection e0 with e0 e1; injection e1 with e1; subst e0; subst e1
          rcases g with ⟨d, g0, g1, g2, g3⟩ | ⟨g, -⟩
          · injection g0 with g0; injection g0 with g0; subst g0
            refine ⟨_, kt, yt, .inl ⟨_, rfl, g1, g2, by omega, fun _ => ?_, fun hd => ?_⟩⟩
            · dsimp only at hl ⊢; rw [hl]; omega
            · dsimp only at hl hd; rw [hd] at hl; simp at hl; omega
          · cases g
        · injection e0 with e0 e1; cases e1
      · have hra : ¬ 0 < readahead { s with raw := (s.raw.enter .closed).1 } := h1
        rw [if_neg hra]
        have ha0 : ahead s = 0 := by omega
        have hhere : here s = s.raw.pos := by simp [here, ha0]
        let u : BufS := { s with raw := (s.raw.enter .closed).1, locked := true }
        have hb := (read1Body_spec k R u u (.inr ⟨y.ro, rfl⟩)).2.2 hk0 hal _ rfl
        obtain ⟨r, a, hr, h⟩ := rawRead_quiet m none k hkm R (fuelOf u) { u with readEnd := -1 } y.quiet.raw y.quiet.hooks
          y.quiet.honest hk0 (.inl rfl) (fuel_rs u)
        have ku : Kept u { u with readEnd := -1, raw := r, absPos := a } := ⟨rfl, hr, rfl⟩
        have kf : Kept s { s with raw := r, absPos := a, readEnd := -1 } := ⟨rfl, hrk.trans hr, rfl⟩
        have run : ∀ x, read1Body k R u = ({ u with readEnd := -1, raw := r, absPos := a }, x) →
            locked (read1Body k) R { s with raw := (s.raw.enter .closed).1 } = ({ s with raw := r, absPos := a, readEnd := -1 }, x) := by
          intro x hx
          have h5 := locked_kept _ R { s with raw := (s.raw.enter .closed).1 } _ x y.free y.quiet.crashed ku hx
          rw [h5]
          have := y.free
          show (({ u with readEnd := -1, raw := r, absPos := a, locked := false } : BufS), x) = _
          rw [show (false : Bool) = s.locked from this.symm]
        have hht : here { s with raw := r, absPos := a, readEnd := -1 } = r.pos := by simp [here, ahead, readahead, validRead]
        refine ⟨_, kf, y.kept kf (.inl rfl), ?_⟩
        rcases h with ⟨h, hp, hbl⟩ | ⟨d, h, h2, h3, h4, h5⟩ | ⟨e, h, hp, he⟩
        · refine .inl ⟨[], run _ (hb.2.1 _ _ h), by simp [slice], ?_, by simpa using hk0, fun h => absurd h (by omega), fun _ => .inr (.inl (hrk.rs _ hbl))⟩
          rw [hht, hhere]; exact hp
        · refine .inl ⟨d, run _ (hb.2.2 _ _ h), by rw [hhere]; exact h3, ?_, h2, fun h => absurd h (by omega), fun hd => ?_⟩
          · rw [hht, hhere]; exact h4
          · rw [hhere]; exact (h5 hd).imp id (Dry.mono hrk)
        · exact .inr ⟨e, run _ (hb.1 _ _ h), he.mono hrk⟩

/-! ### `detach` -/

/-- `_io__Buffered_detach_impl` (bufferedio.c:617-630) for objects of any type `ρ`: `raw s` is the
object that `self->raw` points to in the state `s`. -/
def detachOf {ρ : Type} (raw : BufS → ρ) : BM ρ := do
  checkInit
  let _ ← flushMethod
  let s ← get
  if s.rawNull then thr (.named "SystemError" "~NULL without an exception")
  let r := raw s
  mod fun s => { s with detached := true, rawNull := true, ok := false }
  pure r

def DetachOf (f : ∀ {ρ : Type}, (BufS → ρ) → BM ρ) : Prop :=
  ∀ {ρ : Type} (raw : BufS → ρ) (R : CH) (s : BufS),
    -- twice, or before `__init__`: the `ValueError`, nothing done
    (s.ok = false → f raw R s = (s, .error (initErr s))) ∧
    -- the flush comes first; when it fails the stream stays attached
    (s.ok = true → ∀ t e, flushMethod R s = (t, .error e) → f raw R s = (t, .error e)) ∧
    -- else the raw object of that moment, and an object without a stream
    (s.ok = true → ∀ t v, flushMethod R s = (t, .ok v) → t.rawNull = false →
      f raw R s = ({ t with detached := true, rawNull := true, ok := false }, .ok (raw t))) ∧
    -- the flush detached the object itself: `NULL` without an exception
    (s.ok = true → ∀ t v, flushMethod R s = (t, .ok v) → t.rawNull = true →
      f raw R s = (t, .error (.named "SystemError" "~NULL without an exception")))

theorem detach_spec : DetachOf detachOf := by
  intro ρ raw R s
  refine ⟨fun h => ?_, fun h t e hf => ?_, fun h t v hf hn => ?_, fun h t v hf hn => ?_⟩ <;> unfold detachOf checkInit
  · simp [bind_def, get, thr, h]
  · simp [bind_def, get_apply, pure_apply, h, hf]
  · simp only [bind_def, get_apply, h, Bool.not_true, Bool.false_eq_true, if_false, pure_apply, hf, hn, mod]
  · simp only [bind_def, get_apply, h, Bool.not_true, Bool.false_eq_true, if_false, if_true, pure_apply, hf, hn, thr]

/-- The method that the difftest runs answers whether the object is the raw stream. -/
theorem detach_is : detach = detachOf (fun _ => Val.bool true) := rfl

end BC2

end PyLean.PyIO
