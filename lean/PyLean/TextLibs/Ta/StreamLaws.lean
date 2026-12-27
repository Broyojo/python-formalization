import PyLean.TextLibs.Ta.StreamSpec
import PyLean.TextLibs.Ta.FileLaws

/-!
A `_Stream` without compression, on a file in memory: whatever the size of a block and however few bytes a `read` of the file gives, the stream reads as the bytes of the file; and what is written comes out in the same order, in blocks of the size.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Gz (slice sliceFrom clip)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff)

/-- A file: the bytes that are still to be read, how few bytes each `read` to come gives, and the blocks that were written -/
structure Dev where
  rest : B := []
  short : List Nat := []
  log : List B := []
  deriving DecidableEq
/-- `read(n)`: at most `n` bytes, and at least one unless there are none; `short` says how many. A `write` takes all. Nothing else can be used. -/
def devW (fuel : Nat) : StW Dev Unit Unit Unit where
  read _ n := fun s => let k := min (match s.short with | k :: _ => k + 1 | [] => n.toNat) n.toNat; (.ok (s.rest.take k), { s with rest := s.rest.drop k, short := s.short.tail })
  close _ := pure ()
  openF _ _ := raise .modelFuel
  write _ b := fun s => (.ok (), { s with log := s.log ++ [b] })
  fspath _ := raise .modelFuel
  imp _ := raise .modelFuel
  make _ _ := raise .modelFuel
  decompress _ _ _ := raise .modelFuel
  tail _ := raise .modelFuel
  needs _ := raise .modelFuel
  compress _ _ := raise .modelFuel
  flush _ := raise .modelFuel
  crc32 _ _ := 0
  isA _ _ := false
  time := raise .modelFuel
  fuel := fuel
def tarArgs (mode : T) (z : Nat) : StArgs Unit Unit := { name := none, mode, comptype := cs "tar", fileobj := some (), bufsize := z, level := none, preset := none, mtime := .none }

/-! ### Reading -/

inductive SOp | read (n : Nat) | seek (p : Int) | tell
  deriving DecidableEq
/-- The file `c` in memory, at `p`: `seek` goes forward to the place or to the end, and refuses to go back. -/
def Fwd (c : B) (p : Nat) : SOp → Got × Nat
  | .read n => (.bytes ((c.drop p).take n), min (p + n) (max p c.length))
  | .seek q => if q < p then (.exc (.named "StreamError" "seeking backwards is not allowed"), p) else (.num (min q.toNat (max p c.length) : Nat), min q.toNat (max p c.length))
  | .tell => (.num p, p)
abbrev DS := Stm Unit Unit Unit × Dev
def sgot {α : Type} (f : α → Got) (r : Except PyExc α × DS) : Got × DS := match r with | (.ok a, s) => (f a, s) | (.error e, s) => (.exc e, s)
def sstep (W : StW Dev Unit Unit Unit) (s : DS) : SOp → Got × DS
  | .read n => sgot .bytes (stRead W (some n) s)
  | .seek p => sgot .num (stSeek W p s)
  | .tell => sgot .num (stTell s)
def srun {S : Type} (f : S → SOp → Got × S) : S → List SOp → List Got
  | _, [] => []
  | s, o :: r => (f s o).1 :: srun f (f s o).2 r
/-- For all bytes, every size of a block from 1 on, all numbers of bytes that the reads of the file give (at least one before the end), and every list of `read` (0 or more bytes), `seek` and `tell`: the results are those of the bytes in memory. The loops need at most as many passes as there are bytes, and one. -/
def StreamReadLaw (init : StW Dev Unit Unit Unit → StArgs Unit Unit → SM Dev Unit Unit Unit Unit) (step : StW Dev Unit Unit Unit → DS → SOp → Got × DS) : Prop := ∀ (c : B) (short : List Nat) (z fuel : Nat) (ops : List SOp), 0 < z → c.length < fuel →
  ∃ s, init (devW fuel) (tarArgs (cs "r") z) ({}, { rest := c, short }) = (.ok (), s) ∧ srun (step (devW fuel)) s ops = srun (Fwd c) 0 ops
def base (mode : T) (z : Nat) (b : B) (p : Nat) : Stm Unit Unit Unit := { ext := some true, name := some [], mode := some mode, comptype := some (cs "tar"), fileobj := some (.file ()), bufsize := some z, buf := some b, pos := some p, closed := some false }
theorem init_dev (fuel : Nat) (mode : T) (z : Nat) (d : Dev) : stInit (devW fuel) (tarArgs mode z) ({}, d) = (.ok (), (base mode z [] 0, d)) := by
  have e1 : ¬(cs "tar" = cs "*") := by decide
  have e2 : ¬(cs "tar" = cs "gz") := by decide
  have e3 : ¬(cs "tar" = cs "bz2") := by decide
  have e4 : ¬(cs "tar" = cs "xz") := by decide
  have e5 : ¬(cs "tar" = cs "zst") := by decide
  symm; rw [run_iff, ← stInit_iff]; simp only [InitIs, tarArgs, NamedIs, TryIs, e1, e2, e3, e4, e5, if_true, if_false]; rfl
theorem clip_nat (n k : Nat) : clip n (k : Int) = min k n := by unfold clip; rw [if_neg (by omega)]; rfl
theorem slice_nat (b : B) (n : Nat) : slice b 0 (n : Int) = b.take n := by
  unfold slice; rw [clip_nat, show (0 : Int) = ((0 : Nat) : Int) from rfl, clip_nat, Nat.zero_min, List.drop_zero]
  rcases Nat.le_total n b.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.take_length, List.take_of_length_le h]
theorem from_nat (b : B) (n : Nat) : sliceFrom b (n : Int) = b.drop n := by
  unfold sliceFrom; rw [clip_nat]
  rcases Nat.le_total n b.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.drop_length, List.drop_of_length_le h]
def rawPass (W : StW Dev Unit Unit Unit) (size : Int) (t : B) : SM Dev Unit Unit Unit (B ⊕ B) := do
  if (t.length : Int) < size then do
      let b ← fread W (← aSize)
      if b = [] then return .inr t else return .inl (t ++ b)
    else return .inr t
theorem raw_loop (fuel : Nat) (mode : T) (z : Nat) (hz : 0 < z) (b0 : B) (p n : Nat) : ∀ (f : Nat) (t : B) (d : Dev), d.rest.length < f →
    ∃ t' d', loopM (rawPass (devW fuel) n) f t (base mode z b0 p, d) = (.ok t', (base mode z b0 p, d')) ∧ t' ++ d'.rest = t ++ d.rest ∧ (n ≤ t'.length ∨ d'.rest = []) ∧ d'.rest.length ≤ d.rest.length
  | 0, _, _, h => by omega
  | f + 1, t, d, h => by
    unfold loopM; rw [bind_run]
    by_cases hn : (t.length : Int) < n
    · have e : rawPass (devW fuel) n t (base mode z b0 p, d) = (let k := min (match d.short with | k :: _ => k + 1 | [] => z) z; (.ok (if d.rest.take k = [] then .inr t else .inl (t ++ d.rest.take k)), (base mode z b0 p, { d with rest := d.rest.drop k, short := d.short.tail }))) := by
        unfold rawPass; rw [if_pos hn]
        have : (fread (devW fuel) (z : Int) : SM Dev Unit Unit Unit B) (base mode z b0 p, d) = (let k := min (match d.short with | k :: _ => k + 1 | [] => z) z; (.ok (d.rest.take k), (base mode z b0 p, { d with rest := d.rest.drop k, short := d.short.tail }))) := rfl
        rw [bind_run, show (aSize : SM Dev Unit Unit Unit Int) (base mode z b0 p, d) = (.ok (z : Int), (base mode z b0 p, d)) from rfl]
        dsimp only; rw [bind_run, this]; dsimp only; split <;> split <;> rfl
      rw [e]
      have hk : 0 < min (match d.short with | k :: _ => k + 1 | [] => z) z := by cases d.short <;> dsimp only <;> omega
      generalize min (match d.short with | k :: _ => k + 1 | [] => z) z = k at hk
      dsimp only
      by_cases h0 : d.rest.take k = []
      · have hr : d.rest = [] := by cases hd : d.rest with
          | nil => rfl
          | cons a l => rw [hd] at h0; cases k with
            | zero => omega
            | succ k => simp at h0
        rw [if_pos h0]; exact ⟨t, _, rfl, by simp [hr], .inr (by simp [hr]), by simp⟩
      · rw [if_neg h0]; dsimp only
        have hr : 0 < d.rest.length := by cases hd : d.rest with
          | nil => rw [hd] at h0; simp at h0
          | cons a l => simp
        obtain ⟨t', d', h1, h2, h3, h4⟩ := raw_loop fuel mode z hz b0 p n f (t ++ d.rest.take k) { d with rest := d.rest.drop k, short := d.short.tail } (by simp; omega)
        exact ⟨t', d', h1, by rw [h2]; simp, h3, by simp at h4; omega⟩
    · have e : rawPass (devW fuel) n t (base mode z b0 p, d) = (.ok (.inr t), (base mode z b0 p, d)) := by unfold rawPass; rw [if_neg hn]; rfl
      rw [e]; exact ⟨t, d, rfl, rfl, .inl (by omega), Nat.le_refl _⟩
/-- One `read` at a place where `r` is still to come, some of it in `buf` -/
theorem read_dev (fuel z : Nat) (mode : T) (hz : 0 < z) (b : B) (p n : Nat) (d : Dev) (hf : d.rest.length < fuel) :
    ∃ b' d', stRead (devW fuel) (some (n : Int)) (base mode z b p, d) = (.ok ((b ++ d.rest).take n), (base mode z b' (p + min n (b ++ d.rest).length), d')) ∧ b' ++ d'.rest = (b ++ d.rest).drop n ∧ d'.rest.length ≤ d.rest.length := by
  obtain ⟨t, d', h1, h2, h3, h4⟩ := raw_loop fuel mode z hz b p n fuel b d hf
  have ht : t.take n = (b ++ d.rest).take n := by
    rw [← h2]; rcases h3 with h | h
    · rw [List.take_append_of_le_length h]
    · rw [h, List.append_nil]
  have hd : t.drop n ++ d'.rest = (b ++ d.rest).drop n := by
    rw [← h2]; rcases h3 with h | h
    · rw [List.drop_append_of_le_length h]
    · rw [h, List.append_nil, List.append_nil]
  refine ⟨t.drop n, d', ?_, hd, h4⟩
  have e : readRaw (devW fuel) (n : Int) (base mode z b p, d) = (.ok (t.take n), (base mode z (t.drop n) p, d')) := by
    unfold readRaw; rw [bind_run, show (aBuf : SM Dev Unit Unit Unit B) (base mode z b p, d) = (.ok b, (base mode z b p, d)) from rfl]
    dsimp only; rw [bind_run]
    have : loopM (rawPass (devW fuel) n) (devW fuel).fuel b (base mode z b p, d) = _ := h1
    unfold rawPass at this; rw [this]; dsimp only
    rw [bind_run, ← slice_nat, ← from_nat]; rfl
  have e2 : readIn (devW fuel) (n : Int) (base mode z b p, d) = (.ok (t.take n), (base mode z (t.drop n) p, d')) := by
    unfold readIn; rw [bind_run, show (aType : SM Dev Unit Unit Unit T) (base mode z b p, d) = (.ok (cs "tar"), (base mode z b p, d)) from rfl]
    dsimp only; rw [if_pos rfl]; exact e
  unfold stRead; dsimp only; rw [bind_run, e2]; dsimp only
  have : ((p : Int) + ((t.take n).length : Nat)) = ((p + min n (b ++ d.rest).length : Nat) : Int) := by rw [ht, List.length_take]; omega
  show (Except.ok (t.take n), ({ base mode z (t.drop n) p with pos := some ((p : Int) + ((t.take n).length : Nat)) }, d')) = _
  rw [this, ht]; rfl
/-- The stream stands at `p` of `c`. -/
def At (c : B) (fuel z : Nat) (p : Nat) (s : DS) : Prop := ∃ b d, s = (base (cs "r") z b p, d) ∧ b ++ d.rest = c.drop p ∧ d.rest.length < fuel ∧ p ≤ c.length
theorem at_read {c : B} {fuel z p : Nat} {s : DS} (hz : 0 < z) (h : At c fuel z p s) (n : Nat) :
    ∃ s', stRead (devW fuel) (some (n : Int)) s = (.ok ((c.drop p).take n), s') ∧ At c fuel z (min (p + n) c.length) s' := by
  obtain ⟨b, d, rfl, h1, h2, h3⟩ := h
  obtain ⟨b', d', e1, e2, e3⟩ := read_dev fuel z (cs "r") hz b p n d h2
  rw [h1] at e1 e2
  have : p + min n (c.drop p).length = min (p + n) c.length := by rw [List.length_drop]; omega
  rw [this] at e1
  refine ⟨_, e1, b', d', rfl, ?_, by omega, by omega⟩
  rw [e2, List.drop_drop]
  rcases Nat.le_total (p + n) c.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.drop_of_length_le h, List.drop_length]
theorem at_skip {c : B} {fuel z : Nat} (hz : 0 < z) : ∀ (m : Nat) {p : Nat} {s : DS}, At c fuel z p s → ∃ s', seekGo (devW fuel) m s = (.ok (), s') ∧ At c fuel z (min (p + m * z) c.length) s'
  | 0, p, s, h => ⟨s, rfl, by have : p ≤ c.length := by obtain ⟨_, _, _, _, _, h⟩ := h; exact h
                              rw [Nat.zero_mul, Nat.add_zero, Nat.min_eq_left this]; exact h⟩
  | m + 1, p, s, h => by
    obtain ⟨s1, e1, h1⟩ := at_read hz h z
    have hs : (aSize : SM Dev Unit Unit Unit Int) s = (.ok (z : Int), s) := by obtain ⟨b, d, rfl, _⟩ := h; rfl
    have hp : p ≤ c.length := by obtain ⟨_, _, _, _, _, h⟩ := h; exact h
    unfold seekGo; rw [bind_run, hs]; dsimp only; rw [bind_run, e1]; dsimp only
    have hm : (m + 1) * z = z + m * z := by rw [Nat.succ_mul, Nat.add_comm]
    by_cases h0 : (c.drop p).take z = []
    · rw [if_pos h0]
      have : c.length = p := by
        have := congrArg List.length h0; rw [List.length_take, List.length_drop, List.length_nil] at this; omega
      refine ⟨s1, rfl, ?_⟩
      rw [show min (p + (m + 1) * z) c.length = min (p + z) c.length by omega]; exact h1
    · rw [if_neg h0]
      obtain ⟨s2, e2, h2⟩ := at_skip hz m h1
      exact ⟨s2, e2, by rw [show min (p + (m + 1) * z) c.length = min (min (p + z) c.length + m * z) c.length by omega]; exact h2⟩
theorem at_seek {c : B} {fuel z p : Nat} {s : DS} (hz : 0 < z) (h : At c fuel z p s) (q : Nat) (hq : p ≤ q) :
    ∃ s', stSeek (devW fuel) (q : Int) s = (.ok ((min q c.length : Nat) : Int), s') ∧ At c fuel z (min q c.length) s' := by
  have hp : (aPos : SM Dev Unit Unit Unit Int) s = (.ok (p : Int), s) := by obtain ⟨b, d, rfl, _⟩ := h; rfl
  have hs : (aSize : SM Dev Unit Unit Unit Int) s = (.ok (z : Int), s) := by obtain ⟨b, d, rfl, _⟩ := h; rfl
  have hl : p ≤ c.length := by obtain ⟨_, _, _, _, _, h⟩ := h; exact h
  have d1 : (((q : Int) - p).fdiv z).toNat = (q - p) / z := by rw [show (q : Int) - p = ((q - p : Nat) : Int) by omega, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; rfl
  have d2 : ((q : Int) - p).fmod z = (((q - p) % z : Nat) : Int) := by rw [show (q : Int) - p = ((q - p : Nat) : Int) by omega, Int.fmod_eq_emod_of_nonneg _ (by omega)]; rfl
  obtain ⟨s1, e1, h1⟩ := at_skip hz ((q - p) / z) h
  obtain ⟨s2, e2, h2⟩ := at_read hz h1 ((q - p) % z)
  have dm := Nat.div_add_mod (q - p) z
  rw [Nat.mul_comm] at dm
  have e : min (min (p + (q - p) / z * z) c.length + (q - p) % z) c.length = min q c.length := by omega
  rw [e] at h2
  refine ⟨s2, ?_, h2⟩
  symm; rw [run_iff, ← stSeek_iff]; unfold SeekIs'
  have pos : s.1.pos = some (p : Int) := by obtain ⟨b, d, rfl, _⟩ := h; rfl
  have pos2 : s2.1.pos = some ((min q c.length : Nat) : Int) := by obtain ⟨b, d, rfl, _⟩ := h2; rfl
  have siz : s.1.bufsize = some (z : Int) := by obtain ⟨b, d, rfl, _⟩ := h; rfl
  rw [pos]; simp only [Has]; rw [if_neg (by omega), siz]; dsimp only; rw [if_neg (by omega), d1, d2]
  let R : Except PyExc Int × DS := (.ok ((min q c.length : Nat) : Int), s2)
  refine (skip_iff (devW fuel) (Err R) ((q - p) / z) s fun _ s => ReadIs' (devW fuel) (Err R) (some (((q - p) % z : Nat) : Int)) s fun _ s => Has (Err R) "pos" s.1.pos s fun p => Ret R p s).2 ?_
  rw [e1, tries_ok, stRead_iff, e2, tries_ok, pos2]; rfl
theorem stream_read_law : StreamReadLaw stInit sstep := by
  intro c short z fuel ops hz hf
  refine ⟨_, init_dev fuel (cs "r") z _, ?_⟩
  have key : ∀ (ops : List SOp) (p : Nat) (s : DS), At c fuel z p s → srun (sstep (devW fuel)) s ops = srun (Fwd c) p ops := by
    intro ops; induction ops with
    | nil => intros; rfl
    | cons o r ih =>
      intro p s h
      have hl : p ≤ c.length := by obtain ⟨_, _, _, _, _, h⟩ := h; exact h
      have hm : max p c.length = c.length := by omega
      have go : ∀ (x : Got) (p' : Nat) (s' : DS), sstep (devW fuel) s o = (x, s') → Fwd c p o = (x, p') → At c fuel z p' s' → srun (sstep (devW fuel)) s (o :: r) = srun (Fwd c) p (o :: r) := by
        intro x p' s' h1 h2 h3; unfold srun; rw [h1, h2, ih p' s' h3]
      cases o with
      | read n =>
        obtain ⟨s', e, h'⟩ := at_read hz h n
        exact go _ _ s' (by show sgot _ (stRead _ _ s) = _; rw [e]; rfl) (by simp only [Fwd, hm]) h'
      | tell => obtain ⟨b, d, rfl, h2⟩ := h; exact go (.num p) p _ rfl rfl ⟨b, d, rfl, h2⟩
      | seek q =>
        by_cases hq : q < p
        · refine go (.exc (.named "StreamError" "seeking backwards is not allowed")) p s ?_ (by simp only [Fwd, hq, if_true]) h
          have : stSeek (devW fuel) q s = (.error (.named "StreamError" "seeking backwards is not allowed"), s) := by
            obtain ⟨b, d, rfl, _⟩ := h
            symm; rw [run_iff, ← stSeek_iff]; unfold SeekIs'; simp only [base, Has]; rw [if_pos hq]; rfl
          show sgot _ (stSeek _ _ s) = _; rw [this]; rfl
        · obtain ⟨n, rfl⟩ : ∃ n : Nat, q = n := ⟨q.toNat, by omega⟩
          obtain ⟨s', e, h'⟩ := at_seek hz h n (by omega)
          exact go (.num ((min n c.length : Nat) : Int)) _ s' (by show sgot _ (stSeek _ _ s) = _; rw [e]; rfl) (by simp only [Fwd, hq, if_false, hm, Int.toNat_natCast]) h'
  exact key ops 0 _ ⟨[], _, rfl, rfl, hf, Nat.zero_le _⟩

/-! ### Writing -/

/-- Everything that is written, and `close`: the file has got the bytes in their order; each block but the last has the size, and the last is not empty and not longer. -/
def StreamWriteLaw (init : StW Dev Unit Unit Unit → StArgs Unit Unit → SM Dev Unit Unit Unit Unit) (write : StW Dev Unit Unit Unit → B → SM Dev Unit Unit Unit Unit) (close : StW Dev Unit Unit Unit → SM Dev Unit Unit Unit Unit) : Prop :=
  ∀ (l : List B) (z fuel : Nat), 0 < z → l.flatten.length < fuel → ∃ s full last, (do init (devW fuel) (tarArgs (cs "w") z); (l.forM (write (devW fuel))); close (devW fuel) : SM Dev Unit Unit Unit Unit) ({}, {}) = (.ok (), s) ∧
    s.2.log = full ++ last ∧ (full ++ last).flatten = l.flatten ∧ (∀ b ∈ full, b.length = z) ∧ (l.flatten = [] ∧ full ++ last = [] ∨ ∃ b, last = [b] ∧ 0 < b.length ∧ b.length ≤ z) ∧ s.1.pos = some (l.flatten.length : Int)
def rawOut (W : StW Dev Unit Unit Unit) (_ : Unit) : SM Dev Unit Unit Unit (Unit ⊕ Unit) := do
  let b ← aBuf
  let n ← aSize
  if (b.length : Int) > n then do
    fwrite W (slice b 0 n)
    set_ fun x => { x with buf := some (sliceFrom b n) }
    return .inl ()
  else return .inr ()
theorem out_loop (fuel z : Nat) (hz : 0 < z) (p : Nat) : ∀ (f : Nat) (b : B) (d : Dev), b.length < f →
    ∃ b' full, loopM (rawOut (devW fuel)) f () (base (cs "w") z b p, d) = (.ok (), (base (cs "w") z b' p, { d with log := d.log ++ full })) ∧ full.flatten ++ b' = b ∧ (∀ x ∈ full, x.length = z) ∧ b'.length ≤ z ∧ (b ≠ [] → b' ≠ [])
  | 0, _, _, h => by omega
  | f + 1, b, d, h => by
    unfold loopM; rw [bind_run]
    by_cases hb : z < b.length
    · obtain ⟨b', full, h1, h2, h3, h4, h5⟩ := out_loop fuel z hz p f (b.drop z) { d with log := d.log ++ [b.take z] } (by simp; omega)
      refine ⟨b', b.take z :: full, ?_, by rw [List.flatten_cons, List.append_assoc, h2, List.take_append_drop], ?_, h4, fun _ => h5 (by intro h; have := congrArg List.length h; simp at this; omega)⟩
      · have e : rawOut (devW fuel) () (base (cs "w") z b p, d) = (.ok (.inl ()), (base (cs "w") z (b.drop z) p, { d with log := d.log ++ [b.take z] })) := by
          unfold rawOut; rw [bind_run, show (aBuf : SM Dev Unit Unit Unit B) (base (cs "w") z b p, d) = (.ok b, (base (cs "w") z b p, d)) from rfl]; dsimp only
          rw [bind_run, show (aSize : SM Dev Unit Unit Unit Int) (base (cs "w") z b p, d) = (.ok (z : Int), (base (cs "w") z b p, d)) from rfl]; dsimp only
          rw [if_pos (by omega), slice_nat, from_nat]; rfl
        rw [e]; dsimp only; rw [h1]; simp
      · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
        · rw [List.length_take]; omega
        · exact h3 x hx
    · refine ⟨b, [], ?_, by simp, by simp, by omega, id⟩
      have e : rawOut (devW fuel) () (base (cs "w") z b p, d) = (.ok (.inr ()), (base (cs "w") z b p, d)) := by
        unfold rawOut; rw [bind_run, show (aBuf : SM Dev Unit Unit Unit B) (base (cs "w") z b p, d) = (.ok b, (base (cs "w") z b p, d)) from rfl]; dsimp only
        rw [bind_run, show (aSize : SM Dev Unit Unit Unit Int) (base (cs "w") z b p, d) = (.ok (z : Int), (base (cs "w") z b p, d)) from rfl]; dsimp only
        rw [if_neg (by omega)]; rfl
      rw [e]; dsimp only; rw [pure_run, List.append_nil]
theorem write_dev (fuel z : Nat) (hz : 0 < z) (p : Nat) (b x : B) (d : Dev) (hf : (b ++ x).length < fuel) :
    ∃ b' full, stWrite (devW fuel) x (base (cs "w") z b p, d) = (.ok (), (base (cs "w") z b' (p + x.length), { d with log := d.log ++ full })) ∧ full.flatten ++ b' = b ++ x ∧ (∀ x ∈ full, x.length = z) ∧ b'.length ≤ z ∧ (b ++ x ≠ [] → b' ≠ []) := by
  obtain ⟨b', full, h1, h2⟩ := out_loop fuel z hz (p + x.length) fuel (b ++ x) d hf
  refine ⟨b', full, ?_, h2⟩
  have e : writeRaw (devW fuel) x (base (cs "w") z b (p + x.length), d) = (.ok (), (base (cs "w") z b' (p + x.length), { d with log := d.log ++ full })) := h1
  symm; rw [run_iff, ← stWrite_iff]; unfold WriteIs; simp only [base, Has]
  have e0 : ¬(cs "tar" = cs "gz") := by decide
  rw [if_neg e0, if_pos trivial, writeRaw_iff]
  rw [show (p : Int) + (x.length : Nat) = ((p + x.length : Nat) : Int) by omega]
  exact run_iff.1 e.symm
theorem writes_dev (fuel z : Nat) (hz : 0 < z) : ∀ (l : List B) (p : Nat) (b : B) (d : Dev), (b ++ l.flatten).length < fuel → b.length ≤ z →
    ∃ b' full, l.forM (stWrite (devW fuel)) (base (cs "w") z b p, d) = (.ok (), (base (cs "w") z b' (p + l.flatten.length), { d with log := d.log ++ full })) ∧ full.flatten ++ b' = b ++ l.flatten ∧ (∀ x ∈ full, x.length = z) ∧ b'.length ≤ z ∧ (b ++ l.flatten ≠ [] → b' ≠ [])
  | [], p, b, d, _, hb => ⟨b, [], by simp [pure_run], by simp, by simp, hb, by simp⟩
  | x :: l, p, b, d, hf, hb => by
    rw [List.flatten_cons, ← List.append_assoc] at hf
    obtain ⟨b1, f1, a1, a2, a3, a4, a5⟩ := write_dev fuel z hz p b x d (by simp at hf ⊢; omega)
    have hlen : (b1 ++ l.flatten).length < fuel := by have := congrArg List.length a2; simp at hf this ⊢; omega
    obtain ⟨b2, f2, c1, c2, c3, c4, c5⟩ := writes_dev fuel z hz l (p + x.length) b1 { d with log := d.log ++ f1 } hlen a4
    refine ⟨b2, f1 ++ f2, ?_, ?_, ?_, c4, fun h => c5 ?_⟩
    · show (stWrite (devW fuel) x >>= fun _ => l.forM (stWrite (devW fuel))) _ = _
      rw [bind_run, a1]; dsimp only; rw [c1]; simp [Nat.add_assoc]
    · rw [List.flatten_append, List.append_assoc, c2, ← List.append_assoc, a2]; simp
    · intro y hy; rcases List.mem_append.1 hy with h | h
      · exact a3 y h
      · exact c3 y h
    · intro h0; have h1 := List.append_eq_nil_iff.1 h0
      have : b ++ x = [] := by
        apply Classical.byContradiction; intro hn; exact a5 hn h1.1
      apply h; rw [List.flatten_cons, ← List.append_assoc, this, h1.2]; rfl
theorem stream_write_law : StreamWriteLaw stInit stWrite stClose := by
  intro l z fuel hz hf
  obtain ⟨b, full, h1, h2, h3, h4, h5⟩ := writes_dev fuel z hz l 0 [] {} (by simpa using hf) (by simp)
  have hc : stClose (devW fuel) (base (cs "w") z b (0 + l.flatten.length), { log := full }) = (.ok (), ({ base (cs "w") z [] (0 + l.flatten.length) with closed := some true }, { log := full ++ if b = [] then [] else [b] })) := by
    symm; rw [run_iff, ← stClose_iff]; simp only [CloseIs, RestIs, LastIs, base, Has, if_true, Bool.false_eq_true, if_false]
    have e : ¬(cs "tar" = cs "gz") := by decide
    by_cases hb : b = []
    · subst hb; simp [Ret]
    · simp only [hb, if_false, FWriteIs, Has, Out, devW, tries_ok, e, if_true]; rfl
  refine ⟨({ base (cs "w") z [] (0 + l.flatten.length) with closed := some true }, { log := full ++ if b = [] then [] else [b] }), full, if b = [] then [] else [b], ?_, rfl, ?_, h3, ?_, by simp only [base, Nat.zero_add]⟩
  · rw [bind_run, init_dev]; dsimp only; rw [bind_run, h1]; dsimp only; rw [List.nil_append]; exact hc
  · simp only [List.nil_append] at h2; rw [← h2, List.flatten_append]; congr 1; split
    · rename_i h; simp [h]
    · simp
  · by_cases hb : b = []
    · left
      have : l.flatten = [] := by apply Classical.byContradiction; intro h; exact h5 (by simpa using h) hb
      rw [this, hb] at h2; simp at h2
      refine ⟨this, ?_⟩
      rw [if_pos hb, List.append_nil]
      cases full with
      | nil => rfl
      | cons x r => have := h2 x List.mem_cons_self; have := h3 x List.mem_cons_self; simp_all
    · right; rw [if_neg hb]; exact ⟨b, rfl, List.length_pos_iff.2 hb, h4⟩
end PyLean.TextLibs.Ta
