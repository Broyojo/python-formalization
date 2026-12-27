import PyLean.TextLibs.Wv.Back

/-! Every sequence of calls of `Wave_read` over the file of `wavBytes`, and the round trip. -/

namespace PyLean.TextLibs.Wv

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

inductive RCall
  | setpos (p : Int)
  | rewind
  | read (n : Int)
  | tell
inductive Out
  | bytes (b : B)
  | int (i : Int)
  | unit
  deriving DecidableEq
/-- The calls -/
def rcall (can : Bool) : RCall → M (Rd × Mem) Out
  | .setpos p => do setpos p; return .unit
  | .rewind => do rewind; return .unit
  | .read n => do return .bytes (← readframes false (mem can).toIn n)
  | .tell => do return .int (← readTell)
/-- What they give for the audio `d` with `fs` bytes in a frame. The state is a place in the audio, in bytes, and the number that `tell` gives. -/
def ideal (d : B) (fs : Nat) : RCall → Nat × Int → Except PyExc Out × Nat × Int
  | .setpos p, s => if 0 ≤ p ∧ p ≤ (d.length / fs : Nat) then (.ok .unit, p.toNat * fs, p) else (.error (werr "position not in range"), s)
  | .rewind, _ => (.ok .unit, 0, 0)
  | .read n, (t, q) => let b := if n < 0 then d.drop t else (d.drop t).take (n.toNat * fs); (.ok (.bytes b), t + b.length, q + (b.length / fs : Nat))
  | .tell, (t, q) => (.ok (.int q), t, q)
/-- The outcomes of calls one after the other -/
def outs {σ : Type} (f : RCall → σ → Except PyExc Out × σ) : List RCall → σ → List (Except PyExc Out)
  | [], _ => []
  | x :: l, s => (f x s).1 :: outs f l (f x s).2

section
variable (can : Bool) (f c r k : Nat) (d pre post : B)
/-- The state after `t'` bytes of the chunk -/
def at_ (t' : Nat) (q : Int) (sk : Bool) : Rd × Mem := rd can (pre ++ wavBytes f c r k d ++ post) (pre.length + 8) f c r k d.length t' q sk
def dc (t' : Nat) : Chunk := { name := cs "data", size := d.length, sizeRead := t', offset := some (audioAt f : Int) }
def rf (t : Nat) : Chunk × Mem := rs can (pre ++ wavBytes f c r k d ++ post) (pre.length + 8) (audioAt f + d.length + d.length % 2) (audioAt f + t)
/-- `t` bytes of the audio are read; at the end of an odd number of them, the padding may be read too. -/
def Same (t t' : Nat) : Prop := t ≤ d.length ∧ (t' = t ∨ t = d.length ∧ d.length % 2 = 1 ∧ t' = t + 1)
theorem dread (g : Good f c r k) (n : Int) (hn : n ≠ 0) (t t' : Nat) (h : Same d t t') : ∃ t'', Same d (t + (if n < 0 then d.drop t else (d.drop t).take (n.toNat * (c * k))).length) t'' ∧
    chunkRead (Chunk.asIn (mem can).toIn) (n * (c * k : Nat)) (dc f d t', rf can f c r k d pre post t') = (.ok (if n < 0 then d.drop t else (d.drop t).take (n.toNat * (c * k))), dc f d t'', rf can f c r k d pre post t'') := by
  obtain ⟨h1, h2⟩ := h
  have hfs := Nat.pos_of_ne_zero g.pos
  generalize hF : c * k = fs at *
  have hS : (audioAt f + d.length + d.length % 2) % 2 = 0 := by unfold audioAt; split <;> omega
  have hH : (pre ++ headBytes f c r k (d.length / fs) d.length).length = pre.length + 8 + audioAt f := by rw [List.length_append, head_length]; unfold audioAt; split <;> omega
  have hD : pre ++ wavBytes f c r k d ++ post = pre ++ headBytes f c r k (d.length / fs) d.length ++ d ++ (if d.length % 2 = 1 then [0] else []) ++ post := by unfold wavBytes; rw [hF]; simp only [List.append_assoc]
  by_cases ht : t = d.length
  · have hd : d.drop t = [] := by rw [ht]; exact List.drop_length
    refine ⟨t', ?_, ?_⟩
    · simp only [hd, List.take_nil, ite_self, List.length_nil, Nat.add_zero]; exact ⟨h1, h2⟩
    · simp only [hd, List.take_nil, ite_self]
      exact cread_end rfl (by simp only [dc]; omega) _
  have ht' : t' = t := by omega
  subst ht'
  have rd : ∀ m, 0 < m → t' + m ≤ d.length → chunkRead (mem can).toIn m (rf can f c r k d pre post t') = (.ok ((d.drop t').take m), rf can f c r k d pre post (t' + m)) := by
    intro m hm hle
    have := rs_read can (pre ++ headBytes f c r k (d.length / fs) d.length ++ d.take t') ((d.drop t').take m) (d.drop (t' + m) ++ ((if d.length % 2 = 1 then [0] else []) ++ post)) (pre ++ wavBytes f c r k d ++ post) (pre.length + 8) (audioAt f + d.length + d.length % 2) (audioAt f + t') m
      (by rw [hD]; conv => lhs; rw [show d = d.take t' ++ ((d.drop t').take m ++ d.drop (t' + m)) by rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]]
          simp only [List.append_assoc, List.length_append, List.length_take, List.length_drop]
          rw [show min t' d.length + (min m (d.length - t') + (d.length - (t' + m))) = d.length by omega]) (by rw [List.length_append, hH, List.length_take]; omega) (by rw [List.length_take, List.length_drop]; omega) hS hm (by omega)
    unfold rf; rw [this, Nat.add_assoc (audioAt f) t' m]
  have hw : (n * (fs : Nat) : Int) < 0 ↔ n < 0 := by
    constructor
    · intro h; by_cases hh : n < 0
      · exact hh
      · exact absurd (Int.mul_nonneg (show 0 ≤ n by omega) (show (0 : Int) ≤ (fs : Nat) by omega)) (by omega)
    · intro h; exact Int.mul_neg_of_neg_of_pos h (by omega)
  by_cases all : n < 0 ∨ d.length - t' ≤ n.toNat * fs
  · -- all that is left
    have hb : (if n < 0 then d.drop t' else (d.drop t').take (n.toNat * fs)) = d.drop t' := by
      split
      · rfl
      · exact List.take_of_length_le (by rw [List.length_drop]; omega)
    have hm : (n * (fs : Nat) : Int) < 0 ∨ ((d.length - t' : Nat) : Int) ≤ n * (fs : Nat) := by
      by_cases h : n < 0
      · exact .inl (hw.2 h)
      · right
        have h3 : ((n.toNat * fs : Nat) : Int) = n * (fs : Nat) := by rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega)]
        omega
    have r1 := rd (d.length - t') (by omega) (by omega)
    rw [List.take_of_length_le (by rw [List.length_drop]; omega), show t' + (d.length - t') = d.length by omega] at r1
    rw [hb, List.length_drop, show t' + (d.length - t') = d.length by omega]
    by_cases ho : d.length % 2 = 1
    · refine ⟨d.length + 1, ⟨by omega, .inr ⟨rfl, ho, rfl⟩⟩, ?_⟩
      have r2 := rs_read can (pre ++ headBytes f c r k (d.length / fs) d.length ++ d) [0] post (pre ++ wavBytes f c r k d ++ post) (pre.length + 8) (audioAt f + d.length + d.length % 2) (audioAt f + d.length) 1
        (by rw [hD, if_pos ho]) (by rw [List.length_append, hH]; omega) rfl hS (by decide) (by omega)
      rw [cread_odd (F := Chunk.asIn (mem can).toIn) (c := dc f d t') (n := d.length - t') (t := t') (y := 0) rfl rfl rfl (by omega) (by rw [List.length_drop]) (by simp only [dc]; omega) (by simp only [dc]; omega) hm r1 r2]
      rw [show t' + (d.length - t') + 1 = d.length + 1 by omega]; rfl
    · refine ⟨d.length, ⟨by omega, .inl rfl⟩, ?_⟩
      rw [cread_clip (n := d.length - t') rfl (by simp only [dc]; omega) (by omega) hm]
      rw [cread (F := Chunk.asIn (mem can).toIn) (t := t') rfl rfl (by omega) (by rw [List.length_drop]) (by simp only [dc]; omega) (by simp only [dc]; omega) r1]
      rw [show t' + (d.length - t') = d.length by omega]; rfl
  · have hn0 : 0 < n := by omega
    have hlt : n.toNat * fs < d.length - t' := by omega
    have hpos : 0 < n.toNat * fs := Nat.mul_pos (by omega) hfs
    have hl : ((d.drop t').take (n.toNat * fs)).length = n.toNat * fs := by rw [List.length_take, List.length_drop]; omega
    rw [if_neg (by omega), hl]
    refine ⟨t' + n.toNat * fs, ⟨by omega, .inl rfl⟩, ?_⟩
    rw [show n * ((fs : Nat) : Int) = ((n.toNat * fs : Nat) : Int) by rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega)]]
    rw [cread (F := Chunk.asIn (mem can).toIn) (t := t') rfl rfl hpos hl (by simp only [dc]; omega) (by simp only [dc]; omega) (rd _ hpos (by omega))]
    rfl
theorem at_size (t' : Nat) (q : Int) (sk : Bool) : (at_ can f c r k d pre post t' q sk).1.framesize = ((c * k : Nat) : Int) := by simp [at_, rd, Rd.framesize, fmtOf]
/-- `readframes` without a seek -/
theorem body_run (g : Good f c r k) (n : Int) (t t' : Nat) (q : Int) (h : Same d t t') (r0 : Rd) (h0 : r0.framesize = ((c * k : Nat) : Int)) :
    let b := if n < 0 then d.drop t else (d.drop t).take (n.toNat * (c * k))
    ∃ t'', Same d (t + b.length) t'' ∧ readframes.body false (mem can).toIn n r0 (at_ can f c r k d pre post t' q false) = (.ok b, at_ can f c r k d pre post t'' (q + (b.length / (c * k) : Nat)) false) := by
  intro b
  by_cases hn : n = 0
  · subst hn
    have hb : b = [] := by simp [b]
    refine ⟨t', by rw [hb]; exact h, ?_⟩
    rw [hb]; unfold readframes.body; rw [if_pos rfl]; simp [pure_run]
  obtain ⟨t'', h1, h2⟩ := dread can f c r k d pre post g n hn t t' h
  refine ⟨t'', h1, ?_⟩
  have hd : onData (chunkRead (Chunk.asIn (mem can).toIn) (n * r0.framesize)) (at_ can f c r k d pre post t' q false) = (.ok b, at_ can f c r k d pre post t'' q false) := by
    rw [h0]; unfold onData
    rw [show ((at_ can f c r k d pre post t' q false).1.data, (at_ can f c r k d pre post t' q false).1.riff, (at_ can f c r k d pre post t' q false).2) = (dc f d t', rf can f c r k d pre post t') from rfl, h2]
    rfl
  unfold readframes.body
  rw [if_neg hn, bind_run, hd]; dsimp only
  rw [if_neg (by simp)]
  rw [bind_run, pure_run]; dsimp only
  rw [if_neg (by rw [h0]; exact_mod_cast g.pos), bind_run]
  rw [h0, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  rfl
/-- What is known of the object: it is at the place, or it will seek to it. -/
def Rel (s : Rd × Mem) (i : Nat × Int) : Prop := ∃ t', (∃ sk, s = at_ can f c r k d pre post t' i.2 sk ∧ (sk = false → Same d i.1 t') ∧ (sk = true → can = true ∧ i.1 = i.2.toNat * (c * k) ∧ 0 ≤ i.2 ∧ i.1 ≤ d.length))
theorem step_run (g : Good f c r k) (x : RCall) (hx : can = true ∨ (∃ n, x = .read n) ∨ x = .tell) (s : Rd × Mem) (i : Nat × Int) (h : Rel can f c r k d pre post s i) :
    (rcall can x s).1 = (ideal d (c * k) x i).1 ∧ Rel can f c r k d pre post (rcall can x s).2 (ideal d (c * k) x i).2 := by
  obtain ⟨t, q⟩ := i
  obtain ⟨t', sk, rfl, h1, h2⟩ := h
  dsimp only at h1 h2 ⊢
  cases x with
  | tell => exact ⟨rfl, t', sk, rfl, h1, h2⟩
  | rewind =>
    have hc : can = true := by rcases hx with h | ⟨_, h⟩ | h <;> first | exact h | cases h
    exact ⟨rfl, t', true, rfl, fun h => (by cases h), fun _ => ⟨hc, by simp [ideal], by simp [ideal], by simp [ideal]⟩⟩
  | setpos p =>
    have hc : can = true := by rcases hx with h | ⟨_, h⟩ | h <;> first | exact h | cases h
    unfold rcall ideal setpos
    simp only [bind_run, self_run]
    rw [show (at_ can f c r k d pre post t' q sk).1.nframes = ((d.length / (c * k) : Nat) : Int) from rfl]
    by_cases hp : 0 ≤ p ∧ p ≤ (d.length / (c * k) : Nat)
    · rw [if_neg (show ¬(p < 0 ∨ p > (d.length / (c * k) : Nat)) by omega), if_pos hp]
      refine ⟨rfl, t', true, rfl, fun h => (by cases h), fun _ => ⟨hc, rfl, hp.1, ?_⟩⟩
      exact Nat.le_trans (Nat.mul_le_mul_right _ (show p.toNat ≤ d.length / (c * k) by omega)) (Nat.div_mul_le_self _ _)
    · rw [if_pos (show p < 0 ∨ p > (d.length / (c * k) : Nat) by omega), if_neg hp]
      exact ⟨rfl, t', sk, rfl, h1, h2⟩
  | read n =>
    unfold rcall ideal
    dsimp only
    generalize hb : (if n < 0 then d.drop t else (d.drop t).take (n.toNat * (c * k))) = b
    suffices hh : ∃ t'', Same d (t + b.length) t'' ∧ readframes false (mem can).toIn n (at_ can f c r k d pre post t' q sk) = (.ok b, at_ can f c r k d pre post t'' (q + (b.length / (c * k) : Nat)) false) by
      obtain ⟨t'', a1, a2⟩ := hh
      rw [bind_run, a2]
      exact ⟨rfl, t'', false, rfl, fun _ => a1, fun h => (by cases h)⟩
    cases sk with
    | false =>
      have last := body_run can f c r k d pre post g n t t' q (h1 rfl) _ (at_size can f c r k d pre post t' q false)
      simp only [hb] at last
      exact last
    | true =>
      obtain ⟨hc, ht, hq, hle⟩ := h2 rfl
      subst hc
      have sk1 : ∀ (u u' : Nat), u' ≤ d.length → onData (chunkSeek (Chunk.asIn (mem true).toIn) u' 0) (at_ true f c r k d pre post u q true) = (.ok (), at_ true f c r k d pre post u' q true) := by
        intro u u' hu
        have : chunkSeek (Chunk.asIn (mem true).toIn) u' 0 (dc f d u, rf true f c r k d pre post u) = (.ok (), dc f d u', rf true f c r k d pre post u') := by
          refine ((chunkSeek_only _ (u', 0) _ _).1 ?_).symm
          unfold SeekSteps
          refine ⟨fun h => by simp [dc] at h, fun st hst to hto => ?_⟩
          simp only [dc, Option.some.injEq] at hst; subst hst
          simp only [if_neg (show ¬((0 : Int) = 1) by decide), if_neg (show ¬((0 : Int) = 2) by decide), Int.add_zero] at hto
          subst hto
          rw [if_pos ⟨by omega, by simp only [dc]; omega⟩]
          refine (sub_ok (v := rf true f c r k d pre post u') (a := ()) ?_).2 rfl
          exact rs_seek _ _ _ _ _ _ 0 (by simp) (by omega)
        unfold onData
        rw [show ((at_ true f c r k d pre post u q true).1.data, (at_ true f c r k d pre post u q true).1.riff, (at_ true f c r k d pre post u q true).2) = (dc f d u, rf true f c r k d pre post u) from rfl, this]
        rfl
      have hpos : (at_ true f c r k d pre post t' q true).1.soundpos * (at_ true f c r k d pre post t' q true).1.framesize = (t : Int) := by
        rw [at_size, ht, Int.natCast_mul (q.toNat), Int.toNat_of_nonneg hq]; rfl
      have fin : readframes.fin false (mem true).toIn n (at_ true f c r k d pre post t' q true).1 (at_ true f c r k d pre post t q true) = readframes.body false (mem true).toIn n (at_ true f c r k d pre post t' q true).1 (at_ true f c r k d pre post t q false) := rfl
      have last := body_run true f c r k d pre post g n t t q ⟨hle, .inl rfl⟩ (at_ true f c r k d pre post t' q true).1 (at_size true f c r k d pre post t' q true)
      simp only [hb] at last
      have z := sk1 t' 0 (by omega)
      have z : onData (chunkSeek (Chunk.asIn (mem true).toIn) 0 0) (at_ true f c r k d pre post t' q true) = (.ok (), at_ true f c r k d pre post 0 q true) := z
      have go : readframes false (mem true).toIn n (at_ true f c r k d pre post t' q true) = (do
          onData (chunkSeek (Chunk.asIn (mem true).toIn) 0 0)
          if (at_ true f c r k d pre post t' q true).1.soundpos * (at_ true f c r k d pre post t' q true).1.framesize ≠ 0 then do
            onData (chunkSeek (Chunk.asIn (mem true).toIn) ((at_ true f c r k d pre post t' q true).1.soundpos * (at_ true f c r k d pre post t' q true).1.framesize) 0)
            readframes.fin false (mem true).toIn n (at_ true f c r k d pre post t' q true).1
          else readframes.fin false (mem true).toIn n (at_ true f c r k d pre post t' q true).1 : M (Rd × Mem) B) (at_ true f c r k d pre post t' q true) := rfl
      rw [go, bind_run, z, hpos]; dsimp only
      by_cases h0 : t = 0
      · subst h0; rw [if_neg (by simp), fin]; exact last
      · rw [if_pos (by omega), bind_run, sk1 0 t hle]; dsimp only
        rw [fin]; exact last
theorem outs_run (g : Good f c r k) : ∀ (l : List RCall) (_ : can = true ∨ ∀ x ∈ l, (∃ n, x = .read n) ∨ x = .tell) (s : Rd × Mem) (i : Nat × Int), Rel can f c r k d pre post s i → outs (rcall can) l s = outs (ideal d (c * k)) l i
  | [], _, _, _, _ => rfl
  | x :: l, hl, s, i, h => by
    obtain ⟨h1, h2⟩ := step_run can f c r k d pre post g x (hl.imp id fun h => h x (by simp)) s i h
    have ih := outs_run g l (hl.imp id fun h y hy => h y (by simp [hy])) _ _ h2
    show (rcall can x s).1 :: outs (rcall can) l (rcall can x s).2 = _
    rw [h1, ih]; rfl
end

/-- `Wave_read` over a file that has `wavBytes` at its place, whatever is before and behind it: the parameters are those of the header, and every sequence of `setpos`, `rewind`, `readframes` and `tell` gives what
the audio says; for a file that cannot seek, every sequence of `readframes` and `tell`. -/
def ReadLaw : Prop := ∀ (can : Bool) (f c r k : Nat) (d pre post : B) (n : Nat), Good f c r k → Fits f d.length → 3 ≤ n → ∃ s : Rd × Mem,
  readNew n (mem can) false ⟨pre ++ wavBytes f c r k d ++ post, pre.length⟩ = (.ok s.1, s.2) ∧ getparams s = (.ok ⟨c, k, r, (d.length / (c * k) : Nat), cs "NONE", cs "not compressed"⟩, s) ∧ getformat s = (.ok (f : Int), s) ∧
  ∀ l : List RCall, can = true ∨ (∀ x ∈ l, (∃ m, x = .read m) ∨ x = .tell) → outs (rcall can) l s = outs (ideal d (c * k)) l (0, 0)
theorem read_law : ReadLaw := by
  intro can f c r k d pre post n g hf hn
  refine ⟨at_ can f c r k d pre post 0 0 false, ?_, ?_, rfl, fun l hl => ?_⟩
  · have h := init_run can g d pre post hf n hn
    unfold readNew orClose
    simp only [Bool.false_eq_true, if_false]
    exact try_ok (by rw [bind_run, h]; rfl)
  · simp [getparams, bind_run, pure_run, getnchannels, getsampwidth, getframerate, getnframes, getcomptype, getcompname, self_run, at_, rd, fmtOf]
  · exact outs_run can f c r k d pre post g l hl _ _ ⟨0, false, rfl, fun _ => ⟨by simp, .inl rfl⟩, fun h => (by cases h)⟩
/-- What `Wave_write` writes is read back, with the same parameters and frames. -/
def RoundTrip : Prop := ∀ (cw cr : Bool) (f c r k n0 : Nat) (name : T) (pre : B) (l : List (Bool × B)) (n : Nat), Good f c r k → Fits f (audio l).length → Fits f (firstSize n0 (c * k) l) → 3 ≤ n →
  (cw = true ∨ ((∀ x ∈ l, x.1 = false) ∨ l.length = 1) ∧ firstSize n0 (c * k) l = (audio l).length) → ∃ (m : Mem) (s : Rd × Mem), session cw (par f c r k n0 name) l (atEnd pre) = (.ok (), m) ∧
    readNew n (mem cr) false ⟨m.data, pre.length⟩ = (.ok s.1, s.2) ∧ getparams s = (.ok ⟨c, k, r, ((audio l).length / (c * k) : Nat), cs "NONE", cs "not compressed"⟩, s) ∧ getformat s = (.ok (f : Int), s) ∧
    rcall cr (.read ((audio l).length / (c * k) : Nat)) s = (.ok (.bytes ((audio l).take ((audio l).length / (c * k) * (c * k)))), (rcall cr (.read ((audio l).length / (c * k) : Nat)) s).2)
theorem round_trip : RoundTrip := by
  intro cw cr f c r k n0 name pre l n g hf h0 hn hc
  obtain ⟨s, h1, h2, h3, h4⟩ := read_law cr f c r k (audio l) pre [] n g hf hn
  rw [List.append_nil] at h1
  refine ⟨_, s, (write_law cw f c r k n0 name pre l g hf h0).1 hc, h1, h2, h3, ?_⟩
  have := h4 [.read ((audio l).length / (c * k) : Nat)] (.inr (by simp))
  simp only [outs, ideal, List.cons.injEq, and_true, List.drop_zero] at this
  refine Prod.ext (this.trans ?_) rfl
  rw [if_neg (Int.not_lt.2 (Int.natCast_nonneg _))]; rfl
end PyLean.TextLibs.Wv
