import PyLean.CoreLibs.HttpMod.ChunkLaws

/-! What each method that reads takes from a chunked body, and that any order of calls gives the body. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

section
variable {ω U α β : Type} {W : World ω U} {u : U} {rest : ω → Bytes}

/-- What a call for `amt` bytes takes from `d`: None and a negative number take all. -/
def takeN (amt : Option Int) (d : Bytes) : Bytes := match amt with | none => d | some a => if a < 0 then d else d.take a.toNat
def dropN (amt : Option Int) (d : Bytes) : Bytes := match amt with | none => [] | some a => if a < 0 then [] else d.drop a.toNat
theorem takeN_dropN (amt : Option Int) (d : Bytes) : takeN amt d ++ dropN amt d = d := by unfold takeN dropN; cases amt with | none => simp | some a => dsimp only; split <;> simp
theorem ev_part (part : M ω U Bytes) {m : M ω U α} {s s1 : RS ω U} {a : α} (h : m s = (.ok a, s1)) : orPart W part m s = (.ok a, s1) := ev_try h
/-- The conditions on the world that the laws need: lines of two bytes are allowed, and `_safe_read` asks for something. In CPython the numbers are 65536 and 1048576. -/
def Sane (W : World ω U) : Prop := 2 ≤ W.maxLine ∧ 0 < W.minBuf

theorem chunks_ev (S : Stream W u rest) (hs : Sane W) (after : Bytes) : ∀ (n : Nat) (value : Bytes) (amt : Option Nat) (s : RS ω U) (d : Bytes), s.r.chunked = some true → s.r.method ≠ some (cs "HEAD") → s.r.fp = some u → (rest s.ext).length < W.fuel → (rest s.ext).length < n → Inside W rest s d after →
    ∃ s', chunksLoop W n value (amt.map Int.ofNat) s = (.ok (value ++ (match amt with | none => d | some a => d.take a)), s') ∧ On W u rest s' (match amt with | none => [] | some a => d.drop a) after ∧ s'.buf = s.buf ∧ (amt = none → s'.r.fp = none)
  | 0, _, _, _, _, _, _, _, _, hn, _ => by omega
  | n + 1, value, amt, s, d, h1, h2, hu, hf, hn, hi => by
    unfold chunksLoop
    rcases left_ev S hs.1 hs.2 hu hf hi with ⟨c, x, w, d', e, e1, hc, hw, hl, hx, he, rfl⟩ | ⟨rfl, e, e1, hw⟩
    · rw [ev_bind (ev_part _ e1)]; dsimp only
      have hc' : 0 < c.length := List.length_pos_iff.2 hc
      -- the rest of this chunk, and the next ones
      have all (amt' : Option Nat) (ha : amt = none ∧ amt' = none ∨ ∃ a, amt = some (a + c.length) ∧ amt' = some a) :
          ∃ s', (do let d ← orPart W (pure value) (safeRead W c.length); setR fun r => { r with chunkLeft := some 0 }; chunksLoop W n (value ++ d) ((amt.map Int.ofNat).map (· - (c.length : Int))) : M ω U Bytes) { s with r := { s.r with chunkLeft := some (c.length : Int) }, ext := e } =
            (.ok (value ++ (match amt with | none => c ++ d' | some a => (c ++ d').take a)), s') ∧ On W u rest s' (match amt with | none => [] | some a => (c ++ d').drop a) after ∧ s'.buf = s.buf ∧ (amt = none → s'.r.fp = none) := by
        obtain ⟨e2, g1, g2⟩ := safe_ev S hs.2 (s := { s with r := { s.r with chunkLeft := some (c.length : Int) }, ext := e }) (c := c) (w := x ++ w) (n := c.length) hu rfl (by rw [hw] at hl; simp at hl; omega) hw
        rw [ev_bind (ev_part _ g1)]
        have l2 : (rest e2).length < (rest e).length := by rw [g2, hw]; simp; omega
        obtain ⟨s', g3, g4, g5, g6⟩ := chunks_ev S hs after n (value ++ c) amt' { s with r := { s.r with chunkLeft := some 0 }, ext := e2 } d' h1 h2 hu (by show (rest e2).length < _; omega) (by show (rest e2).length < _; omega) (.inr ⟨[], x, w, d', rfl, by simpa using g2, hx, he, rfl⟩)
        have ea : (amt.map Int.ofNat).map (· - (c.length : Int)) = amt'.map Int.ofNat := by
          rcases ha with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
          · rfl
          · simp only [Option.map_some, Option.some.injEq]; show ((a + c.length : Nat) : Int) - _ = (a : Int); omega
        rw [ea]
        refine ⟨s', g3.trans ?_, ?_, g5, fun x => g6 (by rcases ha with ⟨_, y⟩ | ⟨a, y, _⟩; exact y; rw [x] at y; simp at y)⟩
        · rcases ha with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
          · simp
          · dsimp only; rw [List.append_assoc, Nat.add_comm, List.take_length_add_append]
        · rcases ha with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
          · exact g4
          · dsimp only; rw [Nat.add_comm, List.drop_length_add_append]; exact g4
      cases amt with
      | none => rw [if_neg (by simp)]; exact all none (.inl ⟨rfl, rfl⟩)
      | some a =>
        by_cases ha : a ≤ c.length
        · rw [if_pos ⟨(a : Int), rfl, by omega⟩]
          obtain ⟨e2, g1, g2⟩ := safe_ev S hs.2 (s := { s with r := { s.r with chunkLeft := some (c.length : Int) }, ext := e }) (c := c.take a) (w := c.drop a ++ (x ++ w)) (n := Int.ofNat a) hu (by show (a : Int) = _; rw [List.length_take]; omega) (by rw [hw] at hl; simp at hl; rw [List.length_take]; omega)
            (by show rest e = _; rw [hw, ← List.append_assoc (c.take a), List.take_append_drop])
          dsimp only [Option.map, Option.getD]
          show ∃ s', (_ >>= _ : M ω U Bytes) _ = _ ∧ _
          rw [ev_bind (ev_part _ g1)]
          refine ⟨{ s with r := { s.r with chunkLeft := some ((c.length : Int) - a) }, ext := e2 }, ?_, ⟨h1, h2, .inl ⟨hu, ?_, .inr ⟨c.drop a, x, w, d', ?_, g2, hx, he, ?_⟩⟩⟩, rfl, by simp⟩
          · dsimp only; rw [List.take_append_of_le_length ha]; rfl
          · show (rest e2).length < _; rw [g2]; rw [hw] at hl; simp at hl ⊢; omega
          · rw [List.length_drop]; show some _ = some _; congr 1; omega
          · rw [List.drop_append_of_le_length ha]
        · rw [if_neg (by rintro ⟨b, hb, h⟩; simp at hb; subst hb; exact ha (by simpa using h))]
          exact all (some (a - c.length)) (.inr ⟨a - c.length, by simp; omega, rfl⟩)
    · rw [ev_bind (ev_part _ e1)]
      refine ⟨{ s with r := { s.r with chunkLeft := none, fp := none }, ext := e }, ?_, ⟨h1, h2, .inr ⟨rfl, ?_, hw⟩⟩, rfl, fun _ => rfl⟩
      · cases amt <;> simp [pure_run]
      · cases amt <;> simp

/-- `read(amt)` takes exactly what is asked for. -/
theorem read_law (S : Stream W u rest) (hs : Sane W) {s : RS ω U} {d after : Bytes} (h : On W u rest s d after) (amt : Option Int) :
    ∃ s', readR W amt s = (.ok (takeN amt d), s') ∧ On W u rest s' (dropN amt d) after ∧ s'.buf = s.buf ∧ (amt = none → s'.r.fp = none) := by
  obtain ⟨h1, h2, ⟨hu, hf, hi⟩ | ⟨hu, rfl, hr⟩⟩ := h
  · obtain ⟨s', g1, g2, g3, g6⟩ := chunks_ev S hs after W.fuel [] (match amt with | none => none | some a => if a < 0 then none else some a.toNat) s d h1 h2 hu hf hf hi
    refine ⟨s', ?_, ?_, g3, fun x => g6 (by rw [x])⟩
    · have hh : isHead s.r = false := by unfold isHead; simpa using h2
      unfold readR; rw [bind_run]; dsimp only [getH]
      rw [if_neg (by simp [hu]), if_neg (by simp [hh]), if_pos (by simp [h1])]
      unfold readChunked known; rw [bind_run, bind_run]; dsimp only [getH]; rw [if_neg (by simp [h1]), pure_run]; dsimp only
      have e1 : (amt.filter fun a => decide (0 ≤ a)) = (match amt with | none => none | some a => if a < 0 then none else some a.toNat).map Int.ofNat := by
        cases amt with
        | none => rfl
        | some a =>
          by_cases x : a < 0
          · simp [x, Option.filter]
          · simp [x, Option.filter]; omega
      rw [e1, g1]; unfold takeN
      cases amt with
      | none => rfl
      | some a => dsimp only; split <;> simp_all <;> (intro; omega)
    · unfold dropN; cases amt with
      | none => exact g2
      | some a => dsimp only at g2 ⊢; split <;> simp_all
  · refine ⟨s, ?_, ⟨h1, h2, .inr ⟨hu, ?_, hr⟩⟩, rfl, fun _ => hu⟩
    · unfold readR; rw [bind_run]; dsimp only [getH]; rw [if_pos hu, pure_run]; unfold takeN; cases amt <;> simp
    · unfold dropN; cases amt <;> simp
/-- `read1(n)` takes some bytes, at most `n` if that is not negative; none only for 0 or at the end of the body. -/
theorem read1_law (S : Stream W u rest) (hs : Sane W) {s : RS ω U} {d after : Bytes} (h : On W u rest s d after) (n : Int) :
    ∃ p d' s', read1R W n s = (.ok p, s') ∧ d = p ++ d' ∧ On W u rest s' d' after ∧ (0 ≤ n → (p.length : Int) ≤ n) ∧ (p = [] → n = 0 ∨ d = []) ∧ s'.buf = s.buf := by
  obtain ⟨h1, h2, ⟨hu, hf, hi⟩ | ⟨hu, rfl, hr⟩⟩ := h
  · have hh : isHead s.r = false := by unfold isHead; simpa using h2
    have e0 : read1R W n s = read1Chunked W n s := by unfold read1R; rw [bind_run]; dsimp only [getH]; rw [if_neg (by simp [hu, hh]), if_pos h1]
    rw [e0]; unfold read1Chunked
    rcases left_ev S hs.1 hs.2 hu hf hi with ⟨c, x, w, d', e, e1, hc, hw, hl, hx, he, rfl⟩ | ⟨rfl, e, e1, hw⟩
    · rw [ev_bind e1]; dsimp only
      have hc' : 0 < c.length := List.length_pos_iff.2 hc
      by_cases h0 : n = 0
      · rw [if_pos h0]
        exact ⟨[], c ++ d', _, rfl, rfl, ⟨h1, h2, .inl ⟨hu, by show (rest e).length < _; omega, .inr ⟨c, x, w, d', rfl, hw, hx, he, rfl⟩⟩⟩, by simp, fun _ => .inl h0, rfl⟩
      · rw [if_neg h0]
        obtain ⟨k, hk, hk1, hk2, hk3⟩ : ∃ k : Nat, (if 0 ≤ n ∧ n ≤ (c.length : Int) then n else (c.length : Int)) = k ∧ 0 < k ∧ k ≤ c.length ∧ (0 ≤ n → (k : Int) ≤ n) := by
          by_cases g : 0 ≤ n ∧ n ≤ (c.length : Int)
          · exact ⟨n.toNat, by rw [if_pos g]; omega, by omega, by omega, by omega⟩
          · exact ⟨c.length, by rw [if_neg g], hc', Nat.le_refl _, by omega⟩
        rw [hk]
        obtain ⟨p, e2, g1, g2, g3, g4⟩ := S.read1 k e
        rw [ev_bind (ev_fp (s := { s with r := { s.r with chunkLeft := some (c.length : Int) }, ext := e }) hu g1)]
        have hp : p ≠ [] := fun g => by
          rcases g4 g with g | g
          · omega
          · rw [hw] at g; simp [hc] at g
        have hpc : p = c.take p.length := by
          have := congrArg (List.take p.length) (g3.symm.trans hw)
          rw [List.take_left, List.take_append_of_le_length (by omega)] at this; exact this
        have hr2 : rest e2 = c.drop p.length ++ (x ++ w) := by
          have := congrArg (List.drop p.length) (g3.symm.trans hw)
          rw [List.drop_left, List.drop_append_of_le_length (by omega)] at this; exact this
        refine ⟨p, c.drop p.length ++ d', { s with r := { s.r with chunkLeft := some ((c.length : Int) - p.length) }, ext := e2 }, ?_, ?_, ⟨h1, h2, .inl ⟨hu, ?_, .inr ⟨c.drop p.length, x, w, d', ?_, hr2, hx, he, rfl⟩⟩⟩, by omega, fun g => absurd g hp, rfl⟩
        · show (_ >>= _ : M ω U Bytes) _ = _
          rw [bind_run]; dsimp only [setR, setH]; rw [if_neg hp]; rfl
        · conv => lhs; rw [← List.take_append_drop p.length c, ← hpc]
          simp
        · show (rest e2).length < _; have := congrArg List.length g3; simp at this; omega
        · rw [List.length_drop]; show some _ = some _; congr 1; omega
    · rw [ev_bind e1]
      exact ⟨[], [], _, rfl, rfl, ⟨h1, h2, .inr ⟨rfl, rfl, hw⟩⟩, by simp, fun _ => .inr rfl, rfl⟩
  · refine ⟨[], [], s, ?_, rfl, ⟨h1, h2, .inr ⟨hu, rfl, hr⟩⟩, by simp, fun _ => .inr rfl, rfl⟩
    unfold read1R; rw [bind_run]; dsimp only [getH]; rw [if_pos (.inl hu)]; rfl
/-- `peek(n)` takes nothing, and shows some bytes that come next; none only at the end. -/
theorem peek_law (S : Stream W u rest) (hs : Sane W) {s : RS ω U} {d after : Bytes} (h : On W u rest s d after) (n : Int) :
    ∃ p q s', peekR W n s = (.ok p, s') ∧ d = p ++ q ∧ On W u rest s' d after ∧ (p = [] → d = []) ∧ s'.buf = s.buf := by
  obtain ⟨h1, h2, ⟨hu, hf, hi⟩ | ⟨hu, rfl, hr⟩⟩ := h
  · have hh : isHead s.r = false := by unfold isHead; simpa using h2
    have e0 : peekR W n s = peekChunked W s := by unfold peekR; rw [bind_run]; dsimp only [getH]; rw [if_neg (by simp [hu, hh]), if_pos h1]
    rw [e0]; unfold peekChunked
    rcases left_ev S hs.1 hs.2 hu hf hi with ⟨c, x, w, d', e, e1, hc, hw, hl, hx, he, rfl⟩ | ⟨rfl, e, e1, hw⟩
    · rw [ev_bind (ev_try e1)]; dsimp only
      obtain ⟨p, q, e2, g1, g2, g3, g4⟩ := S.peek c.length e
      rw [ev_bind (ev_fp (s := { s with r := { s.r with chunkLeft := some (c.length : Int) }, ext := e }) hu g1)]
      have hp : p ≠ [] := fun g => by have := g4 g; rw [hw] at this; simp [hc] at this
      have hpc : p.take c.length = c.take p.length := by
        have := congrArg (List.take (min p.length c.length)) (g3.symm.trans hw)
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at this
        have a1 : p.take (min p.length c.length) = p.take c.length := by
          rcases Nat.le_total p.length c.length with g | g
          · rw [Nat.min_eq_left g, List.take_length, List.take_of_length_le g]
          · rw [Nat.min_eq_right g]
        have a2 : c.take (min p.length c.length) = c.take p.length := by
          rcases Nat.le_total p.length c.length with g | g
          · rw [Nat.min_eq_left g]
          · rw [Nat.min_eq_right g, List.take_length, List.take_of_length_le g]
        rw [a1, a2] at this; exact this
      refine ⟨c.take p.length, c.drop p.length ++ d', { s with r := { s.r with chunkLeft := some (c.length : Int) }, ext := e2 }, ?_, by rw [← List.append_assoc, List.take_append_drop], ⟨h1, h2, .inl ⟨hu, by show (rest e2).length < _; rw [g2]; omega, .inr ⟨c, x, w, d', rfl, by show rest e2 = _; rw [g2]; exact hw, hx, he, rfl⟩⟩⟩, ?_, rfl⟩
      · rw [pure_run, ← hpc]; unfold upTo; rw [if_pos (by omega)]; simp
      · intro g; have := congrArg List.length g; simp only [List.length_take, List.length_nil] at this
        have a1 : 0 < c.length := List.length_pos_iff.2 hc
        have a2 : 0 < p.length := List.length_pos_iff.2 hp
        omega
    · rw [ev_bind (ev_try e1)]
      exact ⟨[], [], _, rfl, rfl, ⟨h1, h2, .inr ⟨rfl, rfl, hw⟩⟩, fun _ => rfl, rfl⟩
  · refine ⟨[], [], s, ?_, rfl, ⟨h1, h2, .inr ⟨hu, rfl, hr⟩⟩, fun _ => rfl, rfl⟩
    unfold peekR; rw [bind_run]; dsimp only [getH]; rw [if_pos (.inl hu)]; rfl
end

end PyLean.CoreLibs.HttpMod
