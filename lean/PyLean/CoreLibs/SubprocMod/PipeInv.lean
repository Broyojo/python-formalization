import PyLean.CoreLibs.SubprocMod.PipeWorld

/-! What stays true while the child goes on -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SubprocMod

/-- What the child will still write to an output whose end is open or not -/
def futO : Bool → List Act → Bytes
  | _, [] => []
  | c, .out d :: r => (if c = true then d else []) ++ futO c r
  | _, .closeOut :: r => futO false r
  | c, _ :: r => futO c r
def futE : Bool → List Act → Bytes
  | _, [] => []
  | c, .err d :: r => (if c = true then d else []) ++ futE c r
  | _, .closeErr :: r => futE false r
  | c, _ :: r => futE c r
theorem futO_false : ∀ l, futO false l = []
  | [] => rfl
  | a :: r => by cases a <;> simp [futO, futO_false r]
theorem futE_false : ∀ l, futE false l = []
  | [] => rfl
  | a :: r => by cases a <;> simp [futE, futE_false r]
theorem fut_endO {s : Sys} (h : s.endO = true) : futO s.cO s.child = [] := by
  simp only [Sys.endO, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
  rcases h with h | h
  · rw [h, futO_false]
  · rw [h]; cases s.cO <;> rfl
theorem fut_endE {s : Sys} (h : s.endE = true) : futE s.cE s.child = [] := by
  simp only [Sys.endE, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
  rcases h with h | h
  · rw [h, futE_false]
  · rw [h]; cases s.cE <;> rfl

/-- `o`, `e`: what was read, what is in the pipe and what the child will write are together all that it writes. `g`: what the child has read and what is in the pipe are the input up to the offset. An output that is not registered has nothing more to give. -/
structure Inv (view allO allE : Bytes) (s : Sys) (off : Nat) : Prop where
  o : s.bufO ++ (s.out ++ futO s.cO s.child) = allO
  e : s.bufE ++ (s.err ++ futE s.cE s.child) = allE
  g : s.got ++ s.inp = view.take off
  le : off ≤ view.length
  op : s.regI = s.inOpen
  ro : s.regO = false → s.out = [] ∧ s.endO = true
  re : s.regE = false → s.err = [] ∧ s.endE = true

section
variable (cap pipeBuf : Nat)
/-- `s'` is `s` after some actions of the child. -/
structure Later (s s' : Sys) : Prop where
  o : s'.out ++ futO s'.cO s'.child = s.out ++ futO s.cO s.child
  e : s'.err ++ futE s'.cE s'.child = s.err ++ futE s.cE s.child
  g : s'.got ++ s'.inp = s.got ++ s.inp
  il : s'.inp.length ≤ s.inp.length
  bO : s'.bufO = s.bufO
  bE : s'.bufE = s.bufE
  rI : s'.regI = s.regI
  rO : s'.regO = s.regO
  rE : s'.regE = s.regE
  io : s'.inOpen = s.inOpen
  nI : s.endI = true → s'.endI = true
  nO : s.endO = true → s'.endO = true ∧ s'.out = s.out
  nE : s.endE = true → s'.endE = true ∧ s'.err = s.err
  mO : s.out ≠ [] → s'.out ≠ []
  mE : s.err ≠ [] → s'.err ≠ []
theorem Later.refl (s : Sys) : Later s s := ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, id, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩, id, id⟩
theorem Later.trans {a b c : Sys} (x : Later a b) (y : Later b c) : Later a c :=
  ⟨y.o.trans x.o, y.e.trans x.e, y.g.trans x.g, Nat.le_trans y.il x.il, y.bO.trans x.bO, y.bE.trans x.bE, y.rI.trans x.rI, y.rO.trans x.rO, y.rE.trans x.rE, y.io.trans x.io, fun h => y.nI (x.nI h),
    fun h => ⟨(y.nO (x.nO h).1).1, (y.nO (x.nO h).1).2.trans (x.nO h).2⟩, fun h => ⟨(y.nE (x.nE h).1).1, (y.nE (x.nE h).1).2.trans (x.nE h).2⟩, fun h => y.mO (x.mO h), fun h => y.mE (x.mE h)⟩
theorem act_later {s s' : Sys} (h : s.act cap = some s') : Later s s' ∧ cost s'.child < cost s.child := by
  obtain ⟨inp, inOpen, out, err, child, got, cI, cO, cE, bufO, bufE, regI, regO, regE, ticks, clock, last⟩ := s
  unfold Sys.act at h
  cases child with
  | nil => cases h
  | cons a r =>
    cases a with
    | read k =>
      dsimp only at h
      split at h
      · cases h; exact ⟨⟨by simp [futO], by simp [futE], rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Sys.endI] <;> exact Or.inl, by simp [Sys.endO] <;> exact Or.inl, by simp [Sys.endE] <;> exact Or.inl, id, id⟩, by simp [cost]⟩
      · split at h
        · cases h
        · cases h; exact ⟨⟨by simp [futO], by simp [futE], by simp, by simp, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Sys.endI] <;> exact Or.inl, by simp [Sys.endO] <;> exact Or.inl, by simp [Sys.endE] <;> exact Or.inl, id, id⟩, by simp [cost]⟩
    | out d =>
      dsimp only at h
      split at h
      · rename_i c
        cases h; refine ⟨⟨?_, by simp [futE], rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Sys.endI] <;> exact Or.inl, by simp [Sys.endO] <;> exact Or.inl, by simp [Sys.endE] <;> exact Or.inl, id, id⟩, by simp [cost] <;> omega⟩
        rcases c with c | c <;> simp [futO, c]
      · rename_i c
        rw [not_or] at c
        have cO' : cO = true := by cases cO <;> simp_all
        subst cO'
        split at h
        · cases h
        · rename_i f
          cases h
          have : d.length ≠ 0 := by simpa using c.2
          refine ⟨⟨by simp [futO]; rw [← List.append_assoc, List.take_append_drop], by simp [futE], rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Sys.endI], by simp [Sys.endO], by simp [Sys.endE], ?_, id⟩, ?_⟩
          · intro h e; exact h (List.append_eq_nil_iff.mp e).1
          · simp [cost]; omega
    | err d =>
      dsimp only at h
      split at h
      · rename_i c
        cases h; refine ⟨⟨by simp [futO], ?_, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Sys.endI] <;> exact Or.inl, by simp [Sys.endO] <;> exact Or.inl, by simp [Sys.endE] <;> exact Or.inl, id, id⟩, by simp [cost] <;> omega⟩
        rcases c with c | c <;> simp [futE, c]
      · rename_i c
        rw [not_or] at c
        have cE' : cE = true := by cases cE <;> simp_all
        subst cE'
        split at h
        · cases h
        · rename_i f
          cases h
          have : d.length ≠ 0 := by simpa using c.2
          refine ⟨⟨by simp [futO], by simp [futE]; rw [← List.append_assoc, List.take_append_drop], rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Sys.endI], by simp [Sys.endO], by simp [Sys.endE], id, ?_⟩, ?_⟩
          · intro h e; exact h (List.append_eq_nil_iff.mp e).1
          · simp [cost]; omega
    | closeIn => cases h; exact ⟨⟨by simp [futO], by simp [futE], rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Sys.endI], by simp [Sys.endO] <;> exact Or.inl, by simp [Sys.endE] <;> exact Or.inl, id, id⟩, by simp [cost]⟩
    | closeOut => cases h; exact ⟨⟨by simp [futO], by simp [futE], rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Sys.endI] <;> exact Or.inl, by simp [Sys.endO], by simp [Sys.endE] <;> exact Or.inl, id, id⟩, by simp [cost]⟩
    | closeErr => cases h; exact ⟨⟨by simp [futO], by simp [futE], rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Sys.endI] <;> exact Or.inl, by simp [Sys.endO] <;> exact Or.inl, by simp [Sys.endE], id, id⟩, by simp [cost]⟩
theorem run_later : ∀ (j : Nat) (s : Sys), Later s (Sys.run cap j s)
  | 0, s => .refl s
  | j + 1, s => by
    unfold Sys.run
    cases h : s.act cap with
    | none => exact .refl s
    | some s' => exact (act_later cap h).1.trans (run_later j s')
theorem tick_later (s : Sys) : Later s (s.tick cap) := by
  have : Later s { s with ticks := s.ticks.tail } := ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, id, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩, id, id⟩
  exact this.trans (run_later cap _ _)
theorem settle_later : ∀ (j : Nat) (s : Sys), Later s (Sys.settle cap pipeBuf j s)
  | 0, s => .refl s
  | j + 1, s => by
    unfold Sys.settle
    split
    · exact .refl s
    · cases h : s.act cap with
      | none => exact .refl s
      | some s' => exact (act_later cap h).1.trans (settle_later j s')
theorem act_clock {s s' : Sys} (h : s.act cap = some s') : s'.clock = s.clock ∧ s'.last = s.last := by
  unfold Sys.act at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩)
theorem run_clock : ∀ (j : Nat) (s : Sys), (Sys.run cap j s).clock = s.clock ∧ (Sys.run cap j s).last = s.last
  | 0, s => ⟨rfl, rfl⟩
  | j + 1, s => by
    unfold Sys.run
    cases h : s.act cap with
    | none => exact ⟨rfl, rfl⟩
    | some s' => have a := act_clock cap h; have b := run_clock j s'; exact ⟨b.1.trans a.1, b.2.trans a.2⟩
theorem tick_clock (s : Sys) : (s.tick cap).clock = s.clock ∧ (s.tick cap).last = s.last := run_clock cap _ _
theorem now_later (s : Sys) : Later s s.now.2 := ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, id, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩, id, id⟩
variable {view allO allE : Bytes}
theorem Inv.later {s s' : Sys} {off : Nat} (I : Inv view allO allE s off) (L : Later s s') : Inv view allO allE s' off where
  o := by rw [L.bO, L.o]; exact I.o
  e := by rw [L.bE, L.e]; exact I.e
  g := by rw [L.g]; exact I.g
  le := I.le
  op := by rw [L.rI, L.io]; exact I.op
  ro h := by have := I.ro (L.rO ▸ h); exact ⟨(L.nO this.2).2.trans this.1, (L.nO this.2).1⟩
  re h := by have := I.re (L.rE ▸ h); exact ⟨(L.nE this.2).2.trans this.1, (L.nE this.2).1⟩
theorem Later.readyI {s s' : Sys} (L : Later s s') (h : s.readyI cap pipeBuf = true) : s'.readyI cap pipeBuf = true := by
  simp only [Sys.readyI, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨L.rI.trans h.1, h.2.imp L.nI fun h => by have := L.il; omega⟩
theorem Later.readyO {s s' : Sys} (L : Later s s') (h : s.readyO = true) : s'.readyO = true := by
  simp only [Sys.readyO, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h ⊢
  exact ⟨L.rO.trans h.1, h.2.imp L.mO fun h => (L.nO h).1⟩
theorem Later.readyE {s s' : Sys} (L : Later s s') (h : s.readyE = true) : s'.readyE = true := by
  simp only [Sys.readyE, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h ⊢
  exact ⟨L.rE.trans h.1, h.2.imp L.mE fun h => (L.nE h).1⟩
/-- A child that cannot go on waits for the parent: something that is registered is ready. This is where a deadlock would be. -/
theorem stuck_ready {s : Sys} {off : Nat} (I : Inv view allO allE s off) (h0 : 0 < cap) (hp : pipeBuf ≤ cap) (h : s.act cap = none) (r : (s.regI || s.regO || s.regE) = true) : s.any cap pipeBuf = true := by
  have key : s.child = [] ∨ (∃ k r, s.child = .read k :: r ∧ s.inp = [] ∧ s.inOpen = true) ∨ s.readyO = true ∨ s.readyE = true := by
    unfold Sys.act at h
    split at h
    · exact Or.inl ‹_›
    · rename_i k r hc
      split at h
      · cases h
      · split at h
        · rename_i c; exact Or.inr (Or.inl ⟨k, r, hc, c.1, c.2⟩)
        · cases h
    · rename_i d r hc
      split at h
      · cases h
      · split at h
        · rename_i c1 c2
          have ne : s.out ≠ [] := by intro e; rw [e] at c2; simp at c2; omega
          have rg : s.regO = true := Bool.of_not_eq_false fun e => ne (I.ro e).1
          exact Or.inr (Or.inr (Or.inl (by simp [Sys.readyO, rg, ne])))
        · cases h
    · rename_i d r hc
      split at h
      · cases h
      · split at h
        · rename_i c1 c2
          have ne : s.err ≠ [] := by intro e; rw [e] at c2; simp at c2; omega
          have rg : s.regE = true := Bool.of_not_eq_false fun e => ne (I.re e).1
          exact Or.inr (Or.inr (Or.inr (by simp [Sys.readyE, rg, ne])))
        · cases h
    all_goals cases h
  simp only [Bool.or_eq_true] at r
  simp only [Sys.any, Bool.or_eq_true]
  rcases key with hc | ⟨k, l, hc, h1, h2⟩ | h1 | h1
  · rcases r with (r | r) | r
    · exact Or.inl (Or.inl (by simp [Sys.readyI, r, Sys.endI, hc]))
    · exact Or.inl (Or.inr (by simp [Sys.readyO, r, Sys.endO, hc]))
    · exact Or.inr (by simp [Sys.readyE, r, Sys.endE, hc])
  · exact Or.inl (Or.inl (by simp [Sys.readyI, I.op, h2, h1, hp]))
  · exact Or.inl (Or.inr h1)
  · exact Or.inr h1
theorem settle_ready (h0 : 0 < cap) (hp : pipeBuf ≤ cap) {off : Nat} : ∀ (j : Nat) (s : Sys), Inv view allO allE s off → (s.regI || s.regO || s.regE) = true → cost s.child < j → (Sys.settle cap pipeBuf j s).any cap pipeBuf = true
  | 0, s, _, _, h => absurd h (Nat.not_lt_zero _)
  | j + 1, s, I, r, h => by
    unfold Sys.settle
    split
    · assumption
    · cases e : s.act cap with
      | none => exact stuck_ready cap pipeBuf I h0 hp e r
      | some s' =>
        have L := act_later cap e
        exact settle_ready h0 hp j s' (I.later L.1) (by rw [L.1.rI, L.1.rO, L.1.rE]; exact r) (by have := L.2; omega)
end
end PyLean.CoreLibs.SubprocMod
