import PyLean.CoreLibs.DisMod.Pure
import PyLean.Bytecode.Opcode

/-! Statements on opcodes, and wrong functions for Ops.lean and Pure.lean. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod PyLean.Bytecode

/-! ### Opcodes -/

/-- A list index that Python takes: from the front, or, if it is negative, from the end. -/
def At (op : Int) (n : Nat) : Prop := n < 267 ∧ (op = n ∨ op = (n : Int) - 267)
/-- The outcome for an opcode that is no index of the table. -/
def NoOp {α : Type} (op : Int) (r : R α) : Prop := (∀ n, ¬ At op n) → r = .error ("IndexError", if -2 ^ 63 ≤ op ∧ op < 2 ^ 63 then "list index out of range" else "cannot fit 'int' into an index-sized integer")
theorem place_at (op : Int) (n : Nat) (h : At op n) : place op = .ok n := by
  have hl : Tab.allNames.length = 267 := by decide +kernel
  unfold place pyIdx; rw [hl]
  obtain ⟨h1, h2⟩ := h
  rw [ite_eq_right (by omega)]
  rcases h2 with rfl | rfl
  · rw [ite_eq_left (by omega)]; simp [h1]
  · rw [ite_eq_right (by omega), ite_eq_left (by simp <;> omega)]
    have : ((n : Int) - 267 + ((List.range 267).length : Int)).toNat = n := by simp
    rw [this]; simp [h1]
theorem place_none (op : Int) (h : ∀ n, ¬ At op n) : place op = .error ("IndexError", if -2 ^ 63 ≤ op ∧ op < 2 ^ 63 then "list index out of range" else "cannot fit 'int' into an index-sized integer") := by
  have hl : Tab.allNames.length = 267 := by decide +kernel
  unfold place pyIdx; rw [hl]
  by_cases h1 : op < -2 ^ 63 ∨ 2 ^ 63 ≤ op
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
  · rw [ite_eq_right h1, ite_eq_left (show -2 ^ 63 ≤ op ∧ op < 2 ^ 63 by omega)]
    have h2 : ¬ (0 ≤ op ∧ op < 267) := fun h2 => h op.toNat ⟨by omega, .inl (by omega)⟩
    have h3 : ¬ (0 ≤ op + 267 ∧ op < 0) := fun h3 => h (op + 267).toNat ⟨by omega, .inr (by omega)⟩
    have h4 : (if 0 ≤ op then (List.range 267)[op.toNat]? else if 0 ≤ op + (List.range 267).length then (List.range 267)[(op + (List.range 267).length).toNat]? else none) = none := by
      rw [List.length_range]
      by_cases h5 : 0 ≤ op
      · rw [ite_eq_left h5]; simp; omega
      · rw [ite_eq_right h5, ite_eq_right (by omega)]
    rw [h4]; rfl
theorem place_or (op : Int) : (∃ n, At op n) ∨ ∀ n, ¬ At op n := by
  by_cases h : ∃ n, At op n
  · exact .inl h
  · exact .inr fun n hn => h ⟨n, hn⟩
theorem at_one {op : Int} {n m : Nat} (h : At op n) (h' : At op m) : n = m := by obtain ⟨a, b⟩ := h; obtain ⟨c, d⟩ := h'; omega
/-- The opcode that `deoptmap` has for the name of this one; or, without an entry, the number as it was given. -/
def DeoptIs (op : Int) (r : R Int) : Prop := NoOp op r ∧ ∀ n, At op n → (∀ b, (n, b) ∈ Tab.deoptmap → r = .ok b) ∧ ((∀ b, (n, b) ∉ Tab.deoptmap) → r = .ok op)
theorem lookup_none {β : Type} (k : Nat) : ∀ l : List (Nat × β), l.lookup k = none → ∀ b, (k, b) ∉ l
  | [], _, _ => by simp
  | (a, c) :: l, h, b => by
    rw [List.lookup_cons] at h
    by_cases e : k = a
    · subst e; simp at h
    · have : (k == a) = false := by simpa using e
      rw [this] at h; simp only [List.mem_cons, Prod.mk.injEq, not_or]; exact ⟨fun h => e h.1, lookup_none k l h b⟩
theorem deopt_keys : ∀ p ∈ Tab.deoptmap, ∀ q ∈ Tab.deoptmap, p.1 = q.1 → p.2 = q.2 := by decide +kernel
theorem deoptE : OnlyP DeoptIs deoptop := by
  intro op r
  have key : ∀ r, DeoptIs op r → r = deoptop op := by
    rintro r ⟨h0, h1⟩
    unfold deoptop
    rcases place_or op with ⟨n, h⟩ | h
    · rw [place_at op n h]; obtain ⟨h2, h3⟩ := h1 n h
      show r = .ok _
      cases hl : Tab.deoptmap.lookup n with
      | none => exact h3 (lookup_none _ _ hl)
      | some b => exact h2 b (lookup_mem _ _ _ hl)
    · rw [place_none op h]; exact h0 h
  refine ⟨key r, ?_⟩
  rintro rfl
  unfold deoptop
  refine ⟨fun h => by rw [place_none op h]; rfl, fun n h => ?_⟩
  rw [place_at op n h]
  refine ⟨fun b hb => ?_, fun hb => ?_⟩
  · show Except.ok _ = _
    cases hl : Tab.deoptmap.lookup n with
    | none => exact absurd hb (lookup_none _ _ hl b)
    | some c => rw [show c = b from deopt_keys _ (lookup_mem _ _ _ hl) _ hb rfl]
  · show Except.ok _ = _
    cases hl : Tab.deoptmap.lookup n with
    | none => rfl
    | some c => exact absurd (lookup_mem _ _ _ hl) (hb c)
/-- The size for the opcode of this name, or 0. -/
def CacheIs (name : PStr) (r : Nat) : Prop := (∀ p ∈ Tab.cacheEntries, nameOf p.1 = name → r = p.2) ∧ ((∀ p ∈ Tab.cacheEntries, nameOf p.1 ≠ name) → r = 0)
theorem cache_keys : ∀ p ∈ Tab.cacheEntries, ∀ q ∈ Tab.cacheEntries, nameOf p.1 = nameOf q.1 → p.2 = q.2 := by decide +kernel
theorem cacheE : OnlyP CacheIs cacheSize := by
  intro name r
  unfold cacheSize
  cases h : Tab.cacheEntries.find? (fun p => nameOf p.1 = name) with
  | none =>
    have h1 : ∀ p ∈ Tab.cacheEntries, nameOf p.1 ≠ name := fun p hp => by simpa using List.find?_eq_none.1 h p hp
    exact ⟨fun h2 => h2.2 h1, fun e => ⟨fun p hp hn => absurd hn (h1 p hp), fun _ => e⟩⟩
  | some q =>
    have h1 := List.mem_of_find?_eq_some h
    have h2 : nameOf q.1 = name := by simpa using List.find?_some h
    exact ⟨fun h3 => h3.1 q h1 h2, fun e => ⟨fun p hp hn => by rw [e]; exact cache_keys q h1 p hp (h2.trans hn.symm), fun h3 => absurd h2 (h3 q h1)⟩⟩
theorem cacheN_name : ∀ op < 267, cacheN op = cacheSize (nameOf op) := by decide +kernel
/-- Whether the name is one of three. -/
def BackIs (op : Int) (r : R Bool) : Prop := NoOp op r ∧ ∀ n, At op n → r = .ok (decide (n = 66 ∨ n = 74 ∨ n = 75))
theorem back_names : ∀ n < 267, decide (nameOf n ∈ [cs "JUMP_BACKWARD", cs "JUMP_BACKWARD_NO_INTERRUPT", cs "END_ASYNC_FOR"]) = decide (n = 66 ∨ n = 74 ∨ n = 75) := by decide +kernel
theorem backE : OnlyP BackIs backward := by
  intro op r
  unfold BackIs backward
  rcases place_or op with ⟨n, h⟩ | h
  · rw [place_at op n h]
    show _ ↔ r = .ok _
    rw [back_names n h.1]
    exact ⟨fun h1 => h1.2 n h, fun e => ⟨fun h1 => absurd h (h1 n), fun m hm => by rw [at_one hm h]; exact e⟩⟩
  · rw [place_none op h]
    exact ⟨fun h1 => h1.1 h, fun e => ⟨fun _ => e, fun n hn => absurd hn (h n)⟩⟩
/-- What a jump with the base `b` gives: the argument counts code units, backwards for three opcodes, from the end of the caches of the instruction. Without an argument it is a TypeError. -/
def jumpOf (b : Nat) (a : Option Int) (o : Int) : R (Option Int) := match a with
  | none => .error ("TypeError", if b = 66 ∨ b = 74 ∨ b = 75 then "bad operand type for unary -: 'NoneType'" else "unsupported operand type(s) for *: 'NoneType' and 'int'")
  | some a => .ok (some (o + 2 + 2 * cacheN b + 2 * if b = 66 ∨ b = 74 ∨ b = 75 then -a else a))
/-- The base is that of `_deoptop`. None if it is no relative jump; there are no absolute jumps in the table. -/
def TargetIs (i : Int × Option Int × Int) (r : R (Option Int)) : Prop := NoOp i.1 r ∧ ∀ d, DeoptIs i.1 (.ok d) →
  (∀ b ∈ Tab.hasjrel, d = (b : Int) → r = jumpOf b i.2.1 i.2.2) ∧ ((∀ b ∈ Tab.hasjrel, d ≠ (b : Int)) → r = .ok none)
theorem jrel_dop : ∀ n < 267, dop n < 267 := by decide +kernel
theorem jrel_lt : ∀ b ∈ Tab.hasjrel, b < 267 := by decide +kernel
theorem dop_some {n b : Nat} (h : Tab.deoptmap.lookup n = some b) : dop n = b := by unfold dop; rw [h]; rfl
theorem dop_none {n : Nat} (h : Tab.deoptmap.lookup n = none) : dop n = n := by unfold dop; rw [h]; rfl
theorem deoptop_at (op d : Int) (h : deoptop op = .ok d) : ∃ m, At d m := by
  rcases place_or op with ⟨n, hn⟩ | hn
  · unfold deoptop at h; rw [place_at op n hn] at h
    have h : Except.ok _ = Except.ok d := h
    have h := Except.ok.inj h
    cases hl : Tab.deoptmap.lookup n with
    | none => rw [hl] at h; exact ⟨n, h ▸ hn⟩
    | some b => rw [hl] at h; have := jrel_dop n hn.1; rw [dop_some hl] at this; exact ⟨b, this, .inl h.symm⟩
  · unfold deoptop at h; rw [place_none op hn] at h; cases h
theorem jump_yes (op : Int) (b : Nat) (hd : deoptop op = .ok (b : Int)) (hb : b ∈ Tab.hasjrel) (a : Option Int) (o : Int) : jumpTarget op a o = jumpOf b a o := by
  have h1 := jrel_lt b hb
  have hk : backward (b : Int) = .ok (decide (b = 66 ∨ b = 74 ∨ b = 75)) := (((backE _ _).2 rfl).2 b ⟨h1, .inl rfl⟩)
  unfold jumpTarget; rw [hd]
  show (do let c ← place (b : Int); _) = _
  rw [place_at (b : Int) b ⟨h1, .inl rfl⟩]
  show (if (b : Int) ∈ Tab.hasjrel.map Int.ofNat then _ else _) = _
  rw [ite_eq_left (show (b : Int) ∈ Tab.hasjrel.map Int.ofNat from List.mem_map.2 ⟨b, hb, rfl⟩), hk]
  unfold jumpOf
  cases a with
  | none => show (if decide _ = true then _ else _) = _; by_cases h3 : b = 66 ∨ b = 74 ∨ b = 75 <;> simp [h3]
  | some a => show Except.ok _ = _; by_cases h3 : b = 66 ∨ b = 74 ∨ b = 75 <;> simp [h3] <;> omega
theorem jump_no (op d : Int) (hd : deoptop op = .ok d) (hb : ∀ b ∈ Tab.hasjrel, d ≠ (b : Int)) (a : Option Int) (o : Int) : jumpTarget op a o = .ok none := by
  obtain ⟨m, hm⟩ := deoptop_at op d hd
  unfold jumpTarget; rw [hd]
  show (do let c ← place d; _) = _
  rw [place_at d m hm]
  show (if d ∈ Tab.hasjrel.map Int.ofNat then _ else _) = _
  rw [ite_eq_right (fun h => by obtain ⟨b, h1, h2⟩ := List.mem_map.1 h; exact hb b h1 h2.symm), ite_eq_right (by simp [Tab.hasjabs])]; rfl
theorem targetE : OnlyP TargetIs fun i => jumpTarget i.1 i.2.1 i.2.2 := by
  rintro ⟨op, a, o⟩ r
  unfold TargetIs; dsimp only
  cases hd : deoptop op with
  | error e =>
    have hn : ∀ n, ¬ At op n := fun n hn => by unfold deoptop at hd; rw [place_at op n hn] at hd; cases hd
    have hj : jumpTarget op a o = .error e := by unfold jumpTarget; rw [hd]; rfl
    have he : (Except.error e : R (Option Int)) = .error ("IndexError", if -2 ^ 63 ≤ op ∧ op < 2 ^ 63 then "list index out of range" else "cannot fit 'int' into an index-sized integer") := by
      unfold deoptop at hd; rw [place_none op hn] at hd; exact congrArg _ (Except.error.inj hd).symm
    rw [hj, he]
    refine ⟨fun h => h.1 hn, fun h => ⟨fun _ => h, fun d h1 => ?_⟩⟩
    have := (deoptE _ _).1 h1; rw [hd] at this; cases this
  | ok d =>
    have hD := (deoptE op _).2 hd.symm
    have hn : ∃ n, At op n := (place_or op).elim id fun h => by unfold deoptop at hd; rw [place_none op h] at hd; cases hd
    have hu : ∀ d', DeoptIs op (.ok d') → d' = d := fun d' h => by have := (deoptE _ _).1 h; rw [hd] at this; exact Except.ok.inj this
    by_cases hb : ∃ b ∈ Tab.hasjrel, d = (b : Int)
    · obtain ⟨b, h1, rfl⟩ := hb
      rw [jump_yes op b hd h1]
      refine ⟨fun h => (h.2 _ hD).1 b h1 rfl, fun e => ⟨fun h => absurd hn.choose_spec (h _), fun d' h => ?_⟩⟩
      rw [hu d' h]
      exact ⟨fun c _ h3 => by rw [e, Int.ofNat.inj h3], fun h3 => absurd rfl (h3 b h1)⟩
    · have hb : ∀ b ∈ Tab.hasjrel, d ≠ (b : Int) := fun b h1 h2 => hb ⟨b, h1, h2⟩
      rw [jump_no op d hd hb]
      refine ⟨fun h => (h.2 _ hD).2 hb, fun e => ⟨fun h => absurd hn.choose_spec (h _), fun d' h => ?_⟩⟩
      rw [hu d' h]
      exact ⟨fun c h2 h3 => absurd h3 (hb c h2), fun _ => e⟩
theorem target_eq (n : Nat) (hn : n < 267) (a o : Int) : jumpTarget n (some a) o = .ok (target n a o) := by
  have hd : deoptop n = .ok (dop n : Int) := by
    unfold deoptop; rw [place_at n n ⟨hn, .inl rfl⟩]; show Except.ok _ = _
    cases h : Tab.deoptmap.lookup n with
    | none => rw [dop_none h]
    | some b => rw [dop_some h]
  have e : (dop n ∈ [Tab.JUMP_BACKWARD, Tab.JUMP_BACKWARD_NO_INTERRUPT, Tab.END_ASYNC_FOR]) ↔ (dop n = 66 ∨ dop n = 74 ∨ dop n = 75) := by
    simp [Tab.JUMP_BACKWARD, Tab.JUMP_BACKWARD_NO_INTERRUPT, Tab.END_ASYNC_FOR]; omega
  unfold target; simp only [e]
  by_cases h : dop n ∈ Tab.hasjrel
  · rw [jump_yes n _ hd h, ite_eq_left h]; unfold jumpOf; dsimp only; congr 2; split <;> omega
  · rw [jump_no n _ hd (fun b hb h1 => h (Int.ofNat.inj h1 ▸ hb)), ite_eq_right h]

/-! ### The tables of C -/

def instrumented (o : Op) : Bool := (cs "INSTRUMENTED").isPrefixOf (nameOf o.toNat)
def allOps : List Op := (List.range 256).filterMap Op.ofNat?
/-- `opcode` and the tables of the interpreter (Bytecode/Opcode.lean) agree on every opcode that is not INSTRUMENTED_*: the base, the caches behind the base, whether it has an argument. On whether it is a relative jump they agree on all. -/
def TablesLaw : Prop := (∀ o ∈ allOps, instrumented o = false → dop o.toNat = o.deopt.toNat ∧ cacheN (dop o.toNat) = o.deopt.caches ∧ (dop o.toNat ∈ Tab.hasarg ↔ o.deopt.hasArg = true)) ∧ (∀ o ∈ allOps, (dop o.toNat ∈ Tab.hasjrel ↔ o.deopt.hasJump = true)) ∧ allOps.length = 234
theorem tablesLaw_proven : TablesLaw := by unfold TablesLaw; decide +kernel
/-- For the INSTRUMENTED_* opcodes, whose base the tables do not have, no caches are counted, though the caches of the original instruction still follow. -/
theorem instrumented_none : ∀ o ∈ allOps, instrumented o = true → dop o.toNat = o.toNat ∧ cacheN o.toNat = 0 := by decide +kernel
end PyLean.CoreLibs.DisMod
