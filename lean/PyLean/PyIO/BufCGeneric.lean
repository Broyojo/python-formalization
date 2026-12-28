import PyLean.PyIO.BufCRead

/-! The loops of `_bufferedreader_read_generic` and `_bufferedreader_fill_buffer` over a quiet
reader (`Quiet`, PyIO/BufCRead.lean). -/

namespace PyLean.PyIO

open PyLean

theorem slice_append (x : List Nat) (a m n : Nat) : slice x a m ++ slice x (a + m) n = slice x a (m + n) := by
  simp only [slice, ← List.drop_drop, List.take_add]

theorem slice_slice (x : List Nat) (a n j k : Nat) (h : j + k ≤ n) : slice (slice x a n) j k = slice x (a + j) k := by
  simp only [slice, List.drop_take, List.take_take, List.drop_drop]
  congr 1; omega

theorem slice_writeAt (b d : List Nat) (p k : Nat) (hp : p ≤ b.length) (hk : k ≤ d.length) :
    slice (writeAt b p d) p k = d.take k := by
  have hl : ((b ++ List.replicate (p - b.length) 0).take p).length = p := by simp; omega
  unfold slice writeAt
  rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append,
    List.take_append_of_le_length hk]

theorem slice_self (x : List Nat) (a n : Nat) (d : List Nat) (h : d = slice x a n) : d = slice x a d.length := by
  subst h; simp only [slice, List.length_take, List.length_drop]
  rw [List.take_eq_take_iff]; simp

namespace BC2

/-- Every step leaves these as they are. -/
structure Kept (s t : BufS) : Prop where
  frame : Frame s t
  raw : RawKept s.raw t.raw
  len : t.buffer.length = s.buffer.length

theorem Kept.quiet {m : Int} {s t : BufS} (q : Quiet m s) (k : Kept s t) : Quiet m t := by
  have f := k.frame
  unfold Frame at f
  constructor <;> (try (rw [f]; first | exact q.readable | exact q.max | exact q.raw | exact q.buf | exact q.size | exact q.crashed | exact q.mask))
  · exact k.raw.hooks
  · rw [k.len]; rw [f]; exact q.len
  · exact fun x hx => q.honest x (k.raw.rs x hx)

theorem Kept.trans {s t u : BufS} (h : Kept s t) (g : Kept t u) : Kept s u := by
  refine ⟨?_, h.raw.trans g.raw, g.len.trans h.len⟩
  have a := h.frame; have b := g.frame
  unfold Frame at *
  rw [b, a]

theorem fuel_rs (s : BufS) : s.raw.rs.length < fuelOf s := by unfold fuelOf; omega

/-- `_bufferedreader_fill_buffer` of a quiet reader: one raw read into the room after `start`. -/
theorem fill_quiet (m : Int) (R : CH) (s : BufS) (q : Quiet m s) (st : Int)
    (hst : st = if validRead s then s.readEnd else 0) (h0 : 0 ≤ st) (h1 : st ≤ s.size) :
    ∃ r a, RawKept s.raw r ∧
      ((fillBuffer R s = ({ s with raw := r, absPos := a }, .ok (-2)) ∧ r.pos = s.raw.pos ∧ .block ∈ s.raw.rs) ∨
       (fillBuffer R s = ({ s with raw := r, absPos := a }, .ok 0) ∧ r.pos = s.raw.pos ∧
          (st = s.size ∨ Dry s.raw s.raw.pos)) ∨
       (∃ d, d ≠ [] ∧ fillBuffer R s = ({ s with raw := r, absPos := a, buffer := writeAt s.buffer st.toNat d, readEnd := st + d.length, rawPos := st + d.length }, .ok (d.length : Int)) ∧
          st + d.length ≤ s.size ∧ d = slice s.raw.data s.raw.pos d.length ∧ r.pos = s.raw.pos + d.length) ∨
       (∃ e, fillBuffer R s = ({ s with raw := r, absPos := a }, .error e) ∧ r.pos = s.raw.pos ∧ RawErr s.raw e)) := by
  obtain ⟨r, a, hk, h⟩ := rawRead_quiet m (some s.bufGen) (s.size - st) (by have := q.max; omega) R (fuelOf s) s q.raw q.hooks q.honest
    (by omega) (.inr rfl) (fuel_rs s)
  have hp : bufPtr s st = none := by simp [bufPtr, q.buf]
  refine ⟨r, a, hk, ?_⟩
  unfold fillBuffer
  simp only [bind_def, get_apply, ← hst, hp]
  rcases h with ⟨h, hpos, hb⟩ | ⟨d, h, hl, hd, hpos, hdry⟩ | ⟨e, h, hpos, he⟩
  · exact .inl ⟨by rw [h]; rfl, hpos, hb⟩
  · by_cases hz : d = []
    · subst hz
      refine .inr (.inl ⟨by rw [h]; rfl, by simpa using hpos, (hdry rfl).imp (by omega) id⟩)
    · have hlen : 0 < d.length := List.length_pos_iff.2 hz
      have hn : ¬ ((d.length : Int) ≤ 0) := by omega
      refine .inr (.inr (.inl ⟨d, hz, ?_, by omega, hd, hpos⟩))
      rw [h]; simp only [hn, if_false, bind_def, mod, pure_apply]
  · exact .inr (.inr (.inr ⟨e, by rw [h], hpos, he⟩))

theorem block_facts (m : Int) (s : BufS) (q : Quiet m s) (n : Int) (hn : 0 ≤ n) (R : CH) :
    ∃ r, minusLastBlock s n R s = (s, .ok r) ∧ 0 ≤ r ∧ r ≤ n ∧ (r = 0 → n < s.size) := by
  have hs := q.size
  unfold minusLastBlock
  rcases q.mask with h | h
  · rw [if_neg (by simp [h]), if_neg (by omega)]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · exact Int.mul_nonneg (by omega) (Int.tdiv_nonneg hn (by omega))
    · rw [Int.tdiv_eq_ediv_of_nonneg hn]; exact Int.mul_ediv_self_le (by omega)
    · intro h0
      rw [Int.tdiv_eq_ediv_of_nonneg hn] at h0
      have h1 := Int.emod_add_mul_ediv n s.size
      have h2 := Int.emod_lt_of_pos n hs
      omega
  · by_cases hm : s.mask = 0
    · -- a block of one byte
      rw [if_neg (by simp [hm]), if_neg (by omega)]
      have h1 : s.size = 1 := by omega
      exact ⟨_, rfl, by simp [h1]; exact hn, by simp [h1], by simp [h1]; omega⟩
    · rw [if_pos hm]
      have h2 := Int.emod_lt_of_pos n (b := (s.mask : Int) + 1) (by omega)
      have h3 := Int.emod_nonneg n (b := (s.mask : Int) + 1) (by omega)
      have h4 := Int.emod_add_mul_ediv n ((s.mask : Int) + 1)
      have h5 : 0 ≤ ((s.mask : Int) + 1) * (n / ((s.mask : Int) + 1)) :=
        Int.mul_nonneg (by omega) (Int.ediv_nonneg hn (by omega))
      exact ⟨_, rfl, by omega, by omega, by omega⟩

theorem pad_self (d : List Nat) (f : Nat) : pad (d.length : Int) d f = d := by simp [pad]

theorem blocks_quiet (m : Int) (R : CH) : ∀ (fuel : Nat) (s : BufS) (rem : Int) (out : List Nat),
    Quiet m s → 0 ≤ rem → rem ≤ m → rem.toNat < fuel →
    ∃ r a, RawKept s.raw r ∧
      ((∃ d rem' early, genericBlocks fuel rem out R s = ({ s with raw := r, absPos := a }, .ok (rem', out ++ d, early)) ∧
          d = slice s.raw.data s.raw.pos d.length ∧ r.pos = s.raw.pos + d.length ∧ (d.length : Int) + rem' = rem ∧ 0 ≤ rem' ∧
          ((early = none ∧ rem' < s.size) ∨
           (0 < rem' ∧ Dry s.raw (s.raw.pos + d.length) ∧
             (early = some (.bytes (out ++ d)) ∨ (early = some .none ∧ out ++ d = [] ∧ .block ∈ s.raw.rs))))) ∨
       (∃ e, genericBlocks fuel rem out R s = ({ s with raw := r, absPos := a }, .error e) ∧ RawErr s.raw e)) := by
  intro fuel
  induction fuel with
  | zero => intro s rem out _ _ _ h; omega
  | succ fuel ih =>
    intro s rem out q h0 hrm hf
    have hs := q.size
    unfold genericBlocks
    by_cases hr : rem > 0
    · obtain ⟨r0, hm, hm0, hmn, hmz⟩ := block_facts m s q rem h0 R
      simp only [hr, if_true, bind_def, get_apply, hm]
      by_cases hz : r0 = 0
      · refine ⟨s.raw, s.absPos, .refl q.hooks, .inl ⟨[], rem, none, ?_, by simp [slice], by simp, by simp, h0,
          .inl ⟨rfl, hmz hz⟩⟩⟩
        simp [hz, pure_apply]
      · simp only [hz, if_false, bind_def]
        obtain ⟨r, a, hk, h⟩ := rawRead_quiet m none r0 (by omega) R (fuelOf s) s q.raw q.hooks q.honest hm0 (.inl rfl) (fuel_rs s)
        rcases h with ⟨h, hpos, hb⟩ | ⟨d, h, hl, hd, hpos, hdry⟩ | ⟨e, h, hpos, he⟩
        · refine ⟨r, a, hk, .inl ⟨[], rem, if out.length > 0 then some (.bytes out) else some .none, ?_,
            by simp [slice], by simpa using hpos, by simp, h0, .inr ⟨hr, .inl hb, ?_⟩⟩⟩
          · rw [h]; simp only [List.append_nil]
            by_cases ho : out.length > 0
            · simp [ho, pure_apply]
            · simp [ho, pure_apply]
          · by_cases ho : out.length > 0
            · simp [ho]
            · have : out = [] := List.length_eq_zero_iff.1 (by omega)
              simp [this, hb]
        · rw [h]
          by_cases hd0 : d = []
          · subst hd0
            refine ⟨r, a, hk, .inl ⟨[], rem, some (.bytes out), ?_, by simp [slice], by simpa using hpos, by simp, h0,
              .inr ⟨hr, ?_, .inl (by simp)⟩⟩⟩
            · simp [pure_apply]
            · rcases hdry rfl with h | h
              · exact absurd h hz
              · simpa using h
          · have hlen : 0 < d.length := List.length_pos_iff.2 hd0
            have hc : ¬ ((d.length : Int) = 0 ∨ (d.length : Int) = -2) := by omega
            simp only [hc, if_false, pad_self]
            have hk' : Kept s { s with raw := r, absPos := a } := ⟨rfl, hk, rfl⟩
            obtain ⟨r2, a2, hk2, h2⟩ := ih { s with raw := r, absPos := a } (rem - d.length) (out ++ d) (hk'.quiet q)
              (by omega) (by omega) (by omega)
            refine ⟨r2, a2, hk.trans hk2, ?_⟩
            rcases h2 with ⟨d2, rem', early, h2, e1, e2, e3, e4, e5⟩ | ⟨e, h2, he⟩
            · dsimp only at e1 e2 e5
              rw [hk.data, hpos] at e1
              refine .inl ⟨d ++ d2, rem', early, by rw [h2, List.append_assoc], ?_, by rw [e2, hpos]; simp; omega, by simp; omega, e4, ?_⟩
              · rw [List.length_append, ← slice_append, ← hd, ← e1]
              · refine e5.imp id fun ⟨h6, h7, h8⟩ => ⟨h6, ?_, ?_⟩
                · have := h7.mono hk; rw [hpos, Nat.add_assoc] at this; simpa using this
                · rw [← List.append_assoc]
                  exact h8.imp id fun ⟨x, y, z⟩ => ⟨x, y, hk.rs _ z⟩
            · exact .inr ⟨e, h2, he.mono hk⟩
        · exact ⟨r, a, hk, .inr ⟨e, by rw [h], he⟩⟩
    · refine ⟨s.raw, s.absPos, .refl q.hooks, .inl ⟨[], rem, none, ?_, by simp [slice], by simp, by simp, h0, .inl ⟨rfl, by omega⟩⟩⟩
      simp [hr, pure_apply]

theorem fillLoop_quiet (m : Int) (R : CH) : ∀ (fuel : Nat) (s : BufS) (rem : Int) (out : List Nat),
    Quiet m s → 0 ≤ rem → rem.toNat < fuel → 0 ≤ s.pos → s.readEnd = s.pos → rem + s.pos ≤ s.size →
    ∃ t, Kept s t ∧ Sound t ∧
      ((∃ d v, genericFill fuel rem out R s = (t, .ok v) ∧
          d = slice s.raw.data s.raw.pos d.length ∧ here t = s.raw.pos + d.length ∧ (d.length : Int) ≤ rem ∧
          ((d.length : Int) < rem → Dry s.raw (s.raw.pos + d.length)) ∧
          (v = .bytes (out ++ d) ∨ (v = .none ∧ out ++ d = [] ∧ 0 < rem ∧ .block ∈ s.raw.rs))) ∨
       (∃ e, genericFill fuel rem out R s = (t, .error e) ∧ RawErr s.raw e)) := by
  intro fuel
  induction fuel with
  | zero => intro s rem out _ _ h; omega
  | succ fuel ih =>
    intro s rem out q h0 hf hp he hsz
    have hs := q.size
    have hv : validRead s = true := by simp [validRead, q.readable]; omega
    have hempty : ∀ (r : Raw) (a : Int), RawKept s.raw r → r.pos = s.raw.pos →
        Kept s { s with raw := r, absPos := a } ∧ Sound { s with raw := r, absPos := a } ∧
        here { s with raw := r, absPos := a } = s.raw.pos := by
      intro r a hk hpos
      refine ⟨⟨rfl, hk, rfl⟩, .inr ⟨hp, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩, ?_⟩
      · have : (s.readEnd - s.pos).toNat = 0 := by omega
        simp [this, slice]
      · have hv' : validRead { s with raw := r, absPos := a } = true := hv
        simp [here, ahead, readahead, hv', q.readable, he, hpos]
    unfold genericFill
    by_cases hr : rem > 0
    · have hc : rem > 0 ∧ s.readEnd < s.size := by omega
      simp only [bind_def, get_apply]
      rw [if_pos hc]
      simp only [bind_def]
      obtain ⟨r, a, hk, h⟩ := fill_quiet m R s q s.readEnd (by simp [hv]) (by omega) (by omega)
      rcases h with ⟨h, hpos, hb⟩ | ⟨h, hpos, hdry⟩ | ⟨d, hd0, h, hl, hd, hpos⟩ | ⟨e, h, hpos, he'⟩
      · obtain ⟨k1, k2, k3⟩ := hempty r a hk hpos
        refine ⟨_, k1, k2, .inl ⟨[], if out.length > 0 then .bytes out else .none, ?_, by simp [slice], by simpa using k3,
          by simpa using h0, fun _ => .inl hb, ?_⟩⟩
        · rw [h]; by_cases ho : out.length > 0 <;> simp [ho, pure_apply]
        · by_cases ho : out.length > 0
          · simp [ho]
          · have : out = [] := List.length_eq_zero_iff.1 (by omega)
            simp [this, hb, hr]
      · obtain ⟨k1, k2, k3⟩ := hempty r a hk hpos
        refine ⟨_, k1, k2, .inl ⟨[], .bytes out, ?_, by simp [slice], by simpa using k3,
          by simpa using h0, fun _ => ?_, .inl (by simp)⟩⟩
        · rw [h]; simp [pure_apply]
        · rcases hdry with hd | hd
          · omega
          · simpa using hd
      · have hlen : 0 < d.length := List.length_pos_iff.2 hd0
        have hbl := q.len
        have hsl := slice_writeAt s.buffer d s.readEnd.toNat
        have hwl : (writeAt s.buffer s.readEnd.toNat d).length = s.buffer.length := by
          simp [writeAt]; omega
        rw [h]
        have hc2 : ¬ ((d.length : Int) = 0 ∨ (d.length : Int) = -2) := by omega
        simp only [hc2, if_false, bufCopy, bind_def, get_apply]
        have hbp : bufPtr { s with raw := r, absPos := a, buffer := writeAt s.buffer s.readEnd.toNat d, readEnd := s.readEnd + d.length, rawPos := s.readEnd + d.length } s.pos = none := by simp [bufPtr, q.buf]
        simp only [hbp, nullAccess_none, mod]
        by_cases hm : (d.length : Int) < rem
        · -- the whole answer is taken and the loop goes on
          have hmin : min (d.length : Int) rem = d.length := by omega
          have hrem : ¬ (rem - (d.length : Int) = 0) := by omega
          simp only [hmin, hrem, if_false]
          have hsd : slice (writeAt s.buffer s.readEnd.toNat d) s.pos.toNat (d.length : Int).toNat = d := by
            rw [← he, hsl _ (by omega) (by omega)]; simp
          simp only [hsd]
          have hk' : Kept s { s with raw := r, absPos := a, buffer := writeAt s.buffer s.readEnd.toNat d, readEnd := s.readEnd + d.length, rawPos := s.readEnd + d.length, pos := s.pos + d.length } :=
            ⟨rfl, hk, hwl⟩
          obtain ⟨t, k2, so, h2⟩ := ih _ (rem - d.length) (out ++ d) (hk'.quiet q) (by omega) (by omega)
            (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
          refine ⟨t, hk'.trans k2, so, ?_⟩
          rcases h2 with ⟨d2, v, h2, e1, e2, e3, e4, e5⟩ | ⟨e, h2, he'⟩
          · dsimp only at e1 e2 e4 e5
            rw [hk.data, hpos] at e1
            refine .inl ⟨d ++ d2, v, h2, ?_, by rw [e2, hpos]; simp; omega, by simp; omega, ?_, ?_⟩
            · rw [List.length_append, ← slice_append, ← hd, ← e1]
            · intro hx
              have := (e4 (by simp at hx; omega)).mono hk
              rw [hpos, Nat.add_assoc] at this; simpa using this
            · rw [← List.append_assoc]
              exact e5.imp id fun ⟨x, y, _, z⟩ => ⟨x, y, hr, hk.rs _ z⟩
          · exact .inr ⟨e, h2, he'.mono hk⟩
        · -- the answer is enough: what is left of it stays read ahead
          have hmin : min (d.length : Int) rem = rem := by omega
          simp only [hmin, Int.sub_self, if_true, pure_apply]
          have hsd : slice (writeAt s.buffer s.readEnd.toNat d) s.pos.toNat rem.toNat = d.take rem.toNat := by
            rw [← he, hsl _ (by omega) (by omega)]
          have hv2 : validRead { s with raw := r, absPos := a, buffer := writeAt s.buffer s.readEnd.toNat d, readEnd := s.readEnd + d.length, rawPos := s.readEnd + d.length, pos := s.pos + rem } = true := by
            simp [validRead, q.readable]; omega
          have hal : (s.readEnd + d.length - (s.pos + rem)).toNat = d.length - rem.toNat := by omega
          have htake : d.take rem.toNat = slice s.raw.data s.raw.pos (d.take rem.toNat).length := by
            have h1 : (d.take rem.toNat).length = rem.toNat := by simp; omega
            rw [h1]
            have h2 : d.take rem.toNat = slice d 0 rem.toNat := by simp [slice]
            rw [h2, congrArg (slice · 0 rem.toNat) hd, slice_slice _ _ _ _ _ (by omega), Nat.add_zero]
          have htl : (d.take rem.toNat).length = rem.toNat := by simp; omega
          refine ⟨{ s with raw := r, absPos := a, buffer := writeAt s.buffer s.readEnd.toNat d, readEnd := s.readEnd + d.length, rawPos := s.readEnd + d.length, pos := s.pos + rem }, ⟨rfl, hk, hwl⟩, .inr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩,
            .inl ⟨d.take rem.toNat, _, rfl, htake, ?_, by omega, by omega, .inl (by rw [hsd])⟩⟩
          · dsimp only; rw [hal, hpos]; omega
          · dsimp only
            rw [hal, hpos, hk.data]
            have e1 : (s.pos + rem).toNat = s.readEnd.toNat + rem.toNat := by omega
            have e2 : slice (writeAt s.buffer s.readEnd.toNat d) (s.readEnd.toNat + rem.toNat) (d.length - rem.toNat) =
                slice (slice (writeAt s.buffer s.readEnd.toNat d) s.readEnd.toNat d.length) rem.toNat (d.length - rem.toNat) :=
              (slice_slice _ _ _ _ _ (by omega)).symm
            rw [e1, e2, hsl _ (by omega) (Nat.le_refl _), List.take_length]
            rw [congrArg (slice · rem.toNat (d.length - rem.toNat)) hd, slice_slice _ _ _ _ _ (by omega)]
            congr 1; omega
          · simp only [here, ahead, readahead]; rw [hv2]; simp only [q.readable, Bool.and_self, if_true, hal, hpos, htl]; omega
      · obtain ⟨k1, k2, k3⟩ := hempty r a hk hpos
        exact ⟨_, k1, k2, .inr ⟨e, by rw [h], he'⟩⟩
    · have hz : rem = 0 := by omega
      obtain ⟨k1, k2, k3⟩ := hempty s.raw s.absPos (.refl q.hooks) rfl
      refine ⟨s, k1, k2, .inl ⟨[], .bytes out, ?_, by simp [slice], by simpa using k3, by simp [hz], by simp [hz], .inl (by simp)⟩⟩
      simp [bind_def, get_apply, pure_apply, hz]

end BC2

end PyLean.PyIO
