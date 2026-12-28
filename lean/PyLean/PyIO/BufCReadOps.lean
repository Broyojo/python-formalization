import PyLean.PyIO.BufCGeneric
import PyLean.PyIO.BufLock

/-! The read functions of Modules/_io/bufferedio.c: what each does in order for every state, raw
stream and re-entering handler, and which bytes of the stream come back from a quiet raw
(`Quiet`, `Sound`, `here`, `Dry`: PyIO/BufCRead.lean). -/

namespace PyLean.PyIO

open PyLean

namespace BC2

/-! ### `_bufferedreader_fill_buffer` -/

/-- Where a refill starts: after the bytes already in the buffer, if it is valid. -/
def fillStart (s : BufS) : Int := if validRead s then s.readEnd else 0

def FillOf (f : BM Int) : Prop :=
  (∀ (R : CH) (s : BufS),
    let c := rawRead (bufPtr s (fillStart s)) (some s.bufGen) (s.size - fillStart s) (fuelOf s) R s
    (∀ t e, c = (t, .error e) → f R s = (t, .error e)) ∧
    (∀ t n d, c = (t, .ok (n, d)) → n ≤ 0 → f R s = (t, .ok n)) ∧
    (∀ t n d, c = (t, .ok (n, d)) → 0 < n →
      f R s = ({ t with buffer := writeAt t.buffer (fillStart s).toNat d, readEnd := fillStart s + n, rawPos := fillStart s + n }, .ok n))) ∧
  (∀ (m : Int) (R : CH) (s : BufS), Quiet m s → 0 ≤ fillStart s → fillStart s ≤ s.size →
    ∃ r a, RawKept s.raw r ∧
      ((f R s = ({ s with raw := r, absPos := a }, .ok (-2)) ∧ r.pos = s.raw.pos ∧ .block ∈ s.raw.rs) ∨
       (f R s = ({ s with raw := r, absPos := a }, .ok 0) ∧ r.pos = s.raw.pos ∧
          (fillStart s = s.size ∨ Dry s.raw s.raw.pos)) ∨
       (∃ d, d ≠ [] ∧ f R s = ({ s with raw := r, absPos := a, buffer := writeAt s.buffer (fillStart s).toNat d, readEnd := fillStart s + d.length, rawPos := fillStart s + d.length }, .ok (d.length : Int)) ∧
          fillStart s + d.length ≤ s.size ∧ d = slice s.raw.data s.raw.pos d.length ∧ r.pos = s.raw.pos + d.length) ∨
       (∃ e, f R s = ({ s with raw := r, absPos := a }, .error e) ∧ r.pos = s.raw.pos ∧ RawErr s.raw e)))

theorem fill_spec : FillOf fillBuffer := by
  refine ⟨fun R s => ⟨?_, ?_, ?_⟩, fun m R s q h0 h1 => fill_quiet m R s q _ rfl h0 h1⟩
  · intro t e h
    unfold fillBuffer
    simp only [bind_def, get_apply]
    change rawRead (bufPtr s (if validRead s then s.readEnd else 0)) _ (s.size - (if validRead s then s.readEnd else 0)) _ R s = _ at h
    rw [h]
  · intro t n d h hn
    unfold fillBuffer
    simp only [bind_def, get_apply]
    change rawRead (bufPtr s (if validRead s then s.readEnd else 0)) _ (s.size - (if validRead s then s.readEnd else 0)) _ R s = _ at h
    rw [h]; simp only [hn, if_true]; rfl
  · intro t n d h hn
    have hn : ¬ n ≤ 0 := by omega
    unfold fillBuffer
    simp only [bind_def, get_apply]
    change rawRead (bufPtr s (if validRead s then s.readEnd else 0)) _ (s.size - (if validRead s then s.readEnd else 0)) _ R s = _ at h
    rw [h]; simp only [hn, if_false]; rfl

/-! ### `_bufferedreader_read_generic` -/

/-- The bytes read ahead, copied out. -/
def aheadBytes (s : BufS) : List Nat := slice s.buffer s.pos.toNat (ahead s)

/-- The state when they were copied: `pos` after them. -/
def passed (s : BufS) : BufS := { s with pos := s.pos + ahead s }

def GenericOf (f : Int → BM Val) : Prop :=
  -- enough is read ahead: no call, `pos` after the bytes
  (∀ (n : Int) (R : CH) (s : BufS), s.hasBuf = true → n ≤ readahead s →
    f n R s = ({ s with pos := s.pos + n }, .ok (.bytes (slice s.buffer s.pos.toNat n.toNat)))) ∧
  -- no room for `n` bytes: nothing happens but the exception
  (∀ (n : Int) (R : CH) (s : BufS) (e : PyExc), readahead s < n → 0 ≤ n → allocBytes n = .error e →
    f n R s = (s, .error e)) ∧
  -- a writable object is flushed first, after the bytes read ahead were taken
  (∀ (n : Int) (R : CH) (s t : BufS) (e : PyExc), s.hasBuf = true → 0 ≤ readahead s → readahead s < n →
    allocBytes n = .ok () → s.writable = true → flushRewind R (passed s) = (t, .error e) →
    f n R s = (t, .error e)) ∧
  -- then the stream: whole blocks and refills give the bytes at the raw's position
  (∀ (m n : Int) (R : CH) (s t : BufS), s.hasBuf = true → 0 ≤ readahead s → readahead s < n → n ≤ m →
    allocBytes n = .ok () →
    (s.writable = true ∧ flushRewind R (passed s) = (t, .ok ()) ∨ s.writable = false ∧ t = passed s) →
    Quiet m t →
    ∃ w, Kept t w ∧ Sound w ∧
      ((∃ d v, f n R s = (w, .ok v) ∧ d = slice t.raw.data t.raw.pos d.length ∧ here w = t.raw.pos + d.length ∧
          ahead s + d.length ≤ n ∧ (ahead s + d.length < n → Dry t.raw (t.raw.pos + d.length)) ∧
          (v = .bytes (aheadBytes s ++ d) ∨ (v = .none ∧ aheadBytes s ++ d = [] ∧ .block ∈ t.raw.rs))) ∨
       (∃ e, f n R s = (w, .error e) ∧ RawErr t.raw e)))

theorem readFast_yes (n : Int) (R : CH) (s : BufS) (hb : s.hasBuf = true) (h : n ≤ readahead s) :
    readFast n R s = ({ s with pos := s.pos + n }, .ok (some (slice s.buffer s.pos.toNat n.toNat))) := by
  simp [readFast, bufBytes, bind_def, get, mod, pure_apply, h, hb]

theorem readFast_no (n : Int) (R : CH) (s : BufS) (h : ¬ n ≤ readahead s) : readFast n R s = (s, .ok none) := by
  simp [readFast, bind_def, get, pure_apply, h]

theorem newWriter_ok (n : Int) (h0 : 0 ≤ n) (h : allocBytes n = .ok ()) (R : CH) (s : BufS) :
    newWriter n R s = (s, .ok ()) := by
  unfold newWriter; rw [if_neg (by omega), h]; rfl

/-- What runs after the flush. -/
def genericTail (rem : Int) (out : List Nat) : BM Val := do
  resetRead
  let s ← get
  let (remaining, out, early) ← genericBlocks (fuelOf s + rem.toNat) rem out
  match early with
  | some v => pure v
  | none =>
    mod fun s => { s with pos := 0, rawPos := 0, readEnd := 0 }
    let s ← get
    genericFill (fuelOf s + remaining.toNat) remaining out

theorem kept_reset {t : BufS} (h : t.raw.hooks = []) (p q e : Int) (r : Raw) (a : Int) (k : RawKept t.raw r) :
    Kept t { t with raw := r, absPos := a, pos := p, rawPos := q, readEnd := e } := ⟨rfl, k, rfl⟩

theorem tail_quiet (m rem : Int) (out : List Nat) (R : CH) (t : BufS) (q : Quiet m t) (h0 : 0 ≤ rem) (hm : rem ≤ m) :
    ∃ w, Kept t w ∧ Sound w ∧
      ((∃ d v, genericTail rem out R t = (w, .ok v) ∧ d = slice t.raw.data t.raw.pos d.length ∧
          here w = t.raw.pos + d.length ∧ (d.length : Int) ≤ rem ∧
          ((d.length : Int) < rem → Dry t.raw (t.raw.pos + d.length)) ∧
          (v = .bytes (out ++ d) ∨ (v = .none ∧ out ++ d = [] ∧ .block ∈ t.raw.rs))) ∨
       (∃ e, genericTail rem out R t = (w, .error e) ∧ RawErr t.raw e)) := by
  have k0 : Kept t { t with readEnd := -1 } := ⟨rfl, .refl q.hooks, rfl⟩
  have q0 := k0.quiet q
  obtain ⟨r, a, hk, h⟩ := blocks_quiet m R (fuelOf { t with readEnd := -1 } + rem.toNat) _ rem out q0 h0 hm
    (by unfold fuelOf; omega)
  have hrun : ∀ (s' : BufS) (a : Int × List Nat × Option Val),
      genericBlocks (fuelOf { t with readEnd := -1 } + rem.toNat) rem out R { t with readEnd := -1 } = (s', .ok a) →
      genericTail rem out R t = (match a.2.2 with
          | some v => (s', .ok v)
          | none => genericFill (fuelOf { s' with pos := 0, rawPos := 0, readEnd := 0 } + a.1.toNat) a.1 a.2.1 R
              { s' with pos := 0, rawPos := 0, readEnd := 0 }) := by
    intro s' a ha
    unfold genericTail
    simp only [bind_def, get_apply, resetRead, mod]
    rw [ha]
    obtain ⟨x, y, z⟩ := a
    cases z <;> rfl
  have k1 : Kept t { t with readEnd := -1, raw := r, absPos := a } := ⟨rfl, hk, rfl⟩
  have hhere : here { t with readEnd := -1, raw := r, absPos := a } = r.pos := by
    simp [here, ahead, readahead, validRead]
  rcases h with ⟨d, rem', early, h, e1, e2, e3, e4, e5⟩ | ⟨e, h, he⟩
  · rw [hrun _ _ h]
    rcases e5 with ⟨rfl, e5⟩ | ⟨e5, e6, e7⟩
    · have k2 : Kept t { t with raw := r, absPos := a, pos := 0, rawPos := 0, readEnd := 0 } := ⟨rfl, hk, rfl⟩
      obtain ⟨w, k3, so, h2⟩ := fillLoop_quiet m R (fuelOf { t with raw := r, absPos := a, pos := 0, rawPos := 0, readEnd := 0 } + rem'.toNat) _ rem' (out ++ d) (k2.quiet q)
        e4 (by unfold fuelOf; omega) (Int.le_refl _) rfl (by dsimp only at e5 ⊢; omega)
      refine ⟨w, k2.trans k3, so, ?_⟩
      rcases h2 with ⟨d2, v, h2, f1, f2, f3, f4, f5⟩ | ⟨e, h2, he⟩
      · dsimp only at f1 f2 f4 f5 e1 e2
        rw [hk.data, e2] at f1
        refine .inl ⟨d ++ d2, v, h2, ?_, by rw [f2, e2]; simp; omega, by simp; omega, ?_, ?_⟩
        · rw [List.length_append, ← slice_append, ← e1, ← f1]
        · intro hx
          have := (f4 (by simp at hx; omega)).mono hk
          rw [e2, Nat.add_assoc] at this; simpa using this
        · rw [← List.append_assoc]
          exact f5.imp id fun ⟨x, y, _, z⟩ => ⟨x, y, hk.rs _ z⟩
      · exact .inr ⟨e, h2, he.mono hk⟩
    · refine ⟨_, k1, .inl rfl, .inl ⟨d, early.getD .none, ?_, e1, by rw [hhere]; exact e2, by omega, fun _ => e6, ?_⟩⟩
      · rcases e7 with rfl | ⟨rfl, -, -⟩ <;> rfl
      · rcases e7 with rfl | ⟨rfl, x, y⟩
        · exact .inl rfl
        · exact .inr ⟨rfl, x, y⟩
  · refine ⟨_, k1, .inl rfl, .inr ⟨e, ?_, he⟩⟩
    unfold genericTail
    simp only [bind_def, get_apply, resetRead, mod]
    rw [h]

theorem generic_run (n : Int) (R : CH) (s : BufS) (hb : s.hasBuf = true) (h0 : 0 ≤ readahead s) (hn : readahead s < n)
    (ha : allocBytes n = .ok ()) :
    readGeneric n R s =
      (do if s.writable then flushRewind
          genericTail (n - ahead s) (aheadBytes s)) R (passed s) := by
  unfold readGeneric genericTail
  simp only [bind_def, get_apply, if_neg (Int.not_le.2 hn), newWriter_ok n (by omega) ha]
  have hbp : bufPtr s s.pos = none := by simp [bufPtr, hb]
  simp only [bufCopy, bind_def, get_apply, hbp, nullAccess_none]
  by_cases hc : readahead s > 0
  · have hah : (ahead s : Int) = readahead s := by unfold ahead; omega
    have hnat : ((readahead s).toNat : Int) = readahead s := by omega
    simp only [hc, if_true, mod, aheadBytes, passed, ahead, hnat, bind_def, get_apply]
    rcases hw : s.writable <;> rfl
  · have hz : readahead s = 0 := by omega
    have hah : ahead s = 0 := by unfold ahead; omega
    have hp : passed s = s := by simp [passed, hah]
    simp only [hc, if_false, pure_apply, aheadBytes, hah, hp, slice, List.take_zero, Int.sub_zero, Int.natCast_zero, bind_def, get_apply]
    rcases hw : s.writable <;> rfl

theorem generic_spec : GenericOf readGeneric := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n R s hb h
    unfold readGeneric
    simp only [bind_def, get_apply, if_pos h, readFast_yes n R s hb h]; rfl
  · intro n R s e h h0 ha
    unfold readGeneric
    simp only [bind_def, get_apply, if_neg (Int.not_le.2 h)]
    have : newWriter n R s = (s, .error e) := by unfold newWriter; rw [if_neg (by omega), ha]; rfl
    rw [this]
  · intro n R s t e hb h0 h ha hw hf
    rw [generic_run n R s hb h0 h ha]
    simp only [hw, if_true, bind_def, hf]
  · intro m n R s t hb h0 h hm ha hf q
    have hah : (ahead s : Int) = readahead s := by unfold ahead; omega
    have hrun : readGeneric n R s = genericTail (n - ahead s) (aheadBytes s) R t := by
      rw [generic_run n R s hb h0 h ha]
      rcases hf with ⟨hw, hf⟩ | ⟨hw, rfl⟩
      · simp only [hw, if_true, bind_def, hf]
      · simp only [hw, Bool.false_eq_true, if_false]
    rw [hrun]
    obtain ⟨w, k, so, h2⟩ := tail_quiet m (n - ahead s) (aheadBytes s) R t q (by omega) (by omega)
    refine ⟨w, k, so, h2.imp ?_ id⟩
    rintro ⟨d, v, e0, e1, e2, e3, e4, e5⟩
    exact ⟨d, v, e0, e1, e2, by omega, fun hx => e4 (by omega), e5⟩

end BC2

end PyLean.PyIO
