import PyLean.CoreLibs.Cvar.Laws

/-! Each function of Python/context.c gives what its law says. -/

namespace PyLean.CoreLibs.Cvar

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt

section
variable {O E S α β : Type} {W : World O E S} {s : S} {y : Res E S β}
theorem step_iff {f : S → S} {k : Unit → L E S β} : Gives (step f >>= k) s y ↔ Gives (k ()) (f s) y := gives_of_run (r := (.ok (), f s)) fun _ => rfl
theorem make_iff {f : S → α × S} {k : α → L E S β} : Gives (make f >>= k) s y ↔ Gives (k (f s).1) (f s).2 y := gives_of_run (r := (.ok (f s).1, (f s).2)) fun _ => rfl
theorem withS_bind {f : S → L E S α} {k : α → L E S β} : Gives (withS f >>= k) s y ↔ Gives (f s >>= k) s y := gives_congr fun _ _ => rfl
theorem never_bind {k : α → L E S β} : NotReached s y ↔ Gives (never >>= k) s y := (gives_of_run (r := (.error (.new "NOT REACHED" ""), s)) fun _ => rfl).symm
theorem bind_last {m : L E S β} : Gives (m >>= pure) s y ↔ Gives m s y := by
  rw [gives_bind]; constructor
  · rintro ⟨⟨e | a, s'⟩, a1, a2⟩
    · rw [show y = _ from a2]; exact a1
    · rw [gives_pure.2 a2]; exact a1
  · intro h; exact ⟨y, h, by
      rcases y with ⟨e | a, s'⟩
      · rfl
      · exact gives_pure.1 rfl⟩
theorem bool_iff {c : Bool} {A B : Prop} {p q : L E S β} (h1 : A ↔ Gives p s y) (h2 : B ↔ Gives q s y) : ((c = true → A) ∧ (c = false → B)) ↔ Gives (if c = true then p else q) s y := by
  cases c
  · rw [ite_eq_right (by decide)]; exact ⟨fun g => h2.1 (g.2 rfl), fun g => ⟨nofun, fun _ => h2.2 g⟩⟩
  · rw [ite_eq_left rfl]; exact ⟨fun g => h1.1 (g.1 rfl), fun g => ⟨fun _ => h1.2 g, nofun⟩⟩
theorem eq_iff' {s1 : S} {A : S → Prop} {B : Prop} (h : A s1 ↔ B) : (∀ s, s = s1 → A s) ↔ B := ⟨fun g => h.1 (g _ rfl), fun g _ e => by rw [e]; exact h.2 g⟩
theorem pair_iff {r : α × S} {A : α → S → Prop} {B : Prop} (h : A r.1 r.2 ↔ B) : (∀ a s, r = (a, s) → A a s) ↔ B := ⟨fun g => h.1 (g _ _ rfl), fun g a s e => by subst e; exact h.2 g⟩
theorem check_iff {b : O → S → Bool} {o msg} {k : Unit → L E S β} {K : Prop} (h : K ↔ Gives (k ()) s y) : CheckAt b o msg s y K ↔ Gives (tcheck b o msg >>= k) s y := by
  unfold CheckAt tcheck; refine Iff.trans ?_ withS_bind.symm; rw [ite_bind]
  exact bool_iff (h.trans pure_bind_iff.symm) fail_bind
theorem repr_iff {o cls a b} {f : String → String} (h : ∀ r, f r = a ++ r ++ b) : ReprError W o cls a b s y ↔ Gives (op (W.repr o) >>= fun r => fail cls (f r)) s y :=
  ask_iff fun r s => by rw [h]; exact gives_fail
theorem repr_bind {o cls a b} {f : String → String} {k : α → L E S β} (h : ∀ r, f r = a ++ r ++ b) : ReprError W o cls a b s y ↔ Gives ((op (W.repr o) >>= fun r => fail cls (f r)) >>= k) s y := by
  refine Iff.trans ?_ bind_bind.symm; exact ask_iff fun r s => by rw [h]; exact fail_bind
theorem vars_iff {c} {k : O → L E S β} {K : O → Prop} (h : ∀ v, K v ↔ Gives (k v) s y) : VarsAt W c s y K ↔ Gives (getVars_ W c >>= k) s y := by
  unfold VarsAt getVars_; refine Iff.trans ?_ withS_bind.symm
  cases (W.ctx c s).vars with
  | none => exact ⟨fun g => never_bind.1 (g.1 rfl), fun g => ⟨fun _ => never_bind.2 g, nofun⟩⟩
  | some v => exact ⟨fun g => pure_bind_iff.2 ((h v).1 (g.2 v rfl)), fun g => ⟨nofun, fun _ e => by cases e; exact (h v).2 (pure_bind_iff.1 g)⟩⟩
theorem opt_bind {o : Option α} {A : Prop} {B : α → Prop} {p : L E S Unit} {q : α → L E S Unit} {k : Unit → L E S β} (h1 : A ↔ Gives (p >>= k) s y) (h2 : ∀ a, B a ↔ Gives (q a >>= k) s y) :
    Opt o A B ↔ Gives ((match o with | some a => q a | none => p) >>= k) s y := by
  cases o with
  | none => exact ⟨fun g => h1.1 (g.1 rfl), fun g => ⟨fun _ => h1.2 g, nofun⟩⟩
  | some v => exact ⟨fun g => (h2 v).1 (g.2 v rfl), fun g => ⟨nofun, fun _ e => by cases e; exact (h2 v).2 g⟩⟩
theorem setVars_iff {c v} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : SetVarsAt W c v s K ↔ Gives (setVars_ W c v >>= k) s y := by
  unfold SetVarsAt setVars_; refine Iff.trans ?_ withS_bind.symm; dsimp only
  refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm
  exact opt_bind ((h _).trans pure_bind_iff.symm) fun o => (h _).trans step_iff.symm
theorem new_iff {v} {k : O → L E S β} {K : O → S → Prop} (h : ∀ c s, K c s ↔ Gives (k c) s y) : NewAt W v s K ↔ Gives (newFromVars_ W v >>= k) s y := by
  unfold NewAt newFromVars_ alloc_
  refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ make_iff.symm
  refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm; refine Iff.trans ?_ pure_bind_iff.symm
  exact pair_iff (h _ _)
theorem empty_iff {k : O → L E S β} {K : O → S → Prop} (h : ∀ c s, K c s ↔ Gives (k c) s y) : NewAt W W.H.empty s K ↔ Gives (newEmpty_ W >>= k) s y := by
  refine (new_iff h).trans (gives_congr fun _ _ => rfl)
theorem cur_iff {k : O → L E S β} {K : O → S → Prop} (h : ∀ c s, K c s ↔ Gives (k c) s y) : CurAt W s K ↔ Gives (current_ W >>= k) s y := by
  unfold CurAt current_; refine Iff.trans ?_ withS_bind.symm
  cases (W.ts s).context with
  | none =>
    refine (⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ : _ ↔ NewAt W W.H.empty s _).trans ?_
    refine Iff.trans ?_ bind_bind.symm
    refine empty_iff fun c s => ?_
    refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm; exact (h _ _).trans pure_bind_iff.symm
  | some c => exact ⟨fun g => pure_bind_iff.2 ((h c s).1 (g.2 c rfl)), fun g => ⟨nofun, fun _ e => by cases e; exact (h c s).2 (pure_bind_iff.1 g)⟩⟩
theorem copyOf_iff {c} {k : O → L E S β} {K : O → S → Prop} (h : ∀ c s, K c s ↔ Gives (k c) s y) : (VarsAt W c s y fun v => NewAt W v s K) ↔ Gives (copyOf_ W c >>= k) s y := by
  unfold copyOf_; refine Iff.trans ?_ bind_bind.symm; exact vars_iff fun v => new_iff h
theorem name_iff {event : Nat} {name : String} (h : (event = 1 → name = "Py_CONTEXT_SWITCHED") ∧ (event ≠ 1 → name = "?")) : eventName_ event = name := by
  unfold eventName_; by_cases c : event = 1
  · rw [ite_eq_left c, h.1 c]
  · rw [ite_eq_right c, h.2 c]
theorem warn_text {n : String} : s!"Exception ignored in {n} watcher callback for %R" = "Exception ignored in " ++ n ++ " watcher callback for %R" := rfl
theorem loop_bits {event name x} (hn : eventName_ event = name) {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : ∀ (n bits i : Nat) (s : S),
    NotifyAt W event name x ((List.range' i n).filter fun j => bits.testBit (j - i)) s K ↔ Gives (notifyLoop W event x n bits i >>= k) s y
  | 0, _, _, _ => (h _).trans pure_bind_iff.symm
  | n + 1, bits, i, s => by
    have tail : (List.range' (i + 1) n).filter (fun j => bits.testBit (j - i)) = (List.range' (i + 1) n).filter fun j => (bits / 2).testBit (j - (i + 1)) := by
      refine List.filter_congr fun j m => ?_
      have := (List.mem_range'_1.1 m).1
      rw [show j - i = (j - (i + 1)) + 1 by omega, Nat.testBit_succ]
    have ih := loop_bits (x := x) hn h n (bits / 2) (i + 1)
    unfold notifyLoop
    rw [List.range'_succ, List.filter_cons, Nat.sub_self, tail]
    by_cases b0 : bits = 0
    · rw [ite_eq_left b0]; subst b0
      rw [ite_eq_right (by simp), List.filter_eq_nil_iff.2 (by simp)]
      exact (h _).trans pure_bind_iff.symm
    · rw [ite_eq_right b0]
      by_cases b1 : bits % 2 = 1
      · rw [ite_eq_left (by rw [Nat.testBit_zero]; simpa using b1), ite_eq_left b1]
        refine Iff.trans ?_ withS_bind.symm
        unfold NotifyAt
        cases W.watcher i s with
        | none => exact ⟨fun g => (ih s).1 (g.1 rfl), fun g => ⟨fun _ => (ih s).2 g, nofun⟩⟩
        | some cb =>
          refine (⟨fun g => g.2 cb rfl, fun g => ⟨nofun, fun _ e => by cases e; exact g⟩⟩ : _ ↔ Try _ _ _).trans ?_
          refine Iff.trans ?_ bind_bind.symm
          refine try_iff (fun e s => ?_) fun _ s => ih s
          dsimp only; rw [hn, warn_text]
          refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm; exact ih _
      · rw [ite_eq_right (by rw [Nat.testBit_zero]; simpa using b1), ite_eq_right b1]; exact ih s
theorem notify_iff {event name x} (hn : eventName_ event = name) {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) :
    NotifyAt W event name (x.getD W.H.none) (numbers (W.bits s)) s K ↔ Gives (notify_ W event x >>= k) s y := by
  unfold notify_; refine Iff.trans ?_ withS_bind.symm
  have := loop_bits (W := W) (y := y) (x := x.getD W.H.none) hn h 8 (W.bits s) 0 s
  rw [← List.range_eq_range'] at this; exact this
theorem switch_iff {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : SwitchAt W s K ↔ Gives (switched_ W >>= k) s y := by
  unfold SwitchAt switched_; refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm
  refine eq_iff' ?_
  refine Iff.trans ?_ withS_bind.symm
  exact notify_iff rfl h
theorem enter_iff {o} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : EnterAt W o s y K ↔ Gives (enter_ W o >>= k) s y := by
  unfold EnterAt enter_; refine Iff.trans ?_ bind_bind.symm
  refine check_iff ?_
  refine Iff.trans ?_ withS_bind.symm; dsimp only
  refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm
  refine eq_iff' ?_
  rw [ite_bind]; refine bool_iff (repr_bind fun _ => rfl) ?_
  refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm
  refine eq_iff' ?_
  refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm
  exact switch_iff h
theorem key_iff {o} {k : Unit → L E S β} {K : Prop} (h : K ↔ Gives (k ()) s y) : KeyAt W o s y K ↔ Gives (checkKey_ W o >>= k) s y := by
  unfold KeyAt checkKey_; refine Iff.trans ?_ withS_bind.symm; rw [ite_bind]
  exact bool_iff (h.trans pure_bind_iff.symm) (repr_bind fun r => by show _ = "a ContextVar key was expected, got " ++ r ++ ""; rw [String.append_empty]; rfl)
theorem clear_iff {o : Option O} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : ClearAt W o s K ↔ Gives ((match o with | some p => step (W.drop p) | none => return ()) >>= k) s y :=
  opt_bind ((h _).trans pure_bind_iff.symm) fun _ => (h _).trans step_iff.symm
theorem clears_iff {c} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : ClearsAt W c s K ↔ Gives (ctxClear_ W c >>= k) s y := by
  unfold ClearsAt ctxClear_; refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ withS_bind.symm; dsimp only
  refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm
  refine clear_iff fun s => ?_
  refine Iff.trans ?_ withS_bind.symm
  refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm
  exact clear_iff h
theorem iter_ok {kind c} {y : Res E S O} : Iter W kind c s y ↔ Gives (ctxIter_ W kind c) s y := vars_iff fun _ => newIter_ok
theorem hash_ibit {h : Int} {i : Nat} (l : i < 64) : (BitVec.ofInt 64 h).getLsbD i = ibit h i := by
  unfold ibit
  rw [BitVec.getLsbD, BitVec.toNat_ofInt, Nat.testBit_eq_decide_div_mod_eq]
  refine decide_eq_decide.2 ?_
  have p : (0 : Int) < 2 ^ i := Int.pow_pos (by decide)
  have e : (2 : Int) ^ 64 = 2 ^ i * (2 ^ (63 - i) * 2) := by rw [← Int.pow_succ, ← Int.pow_add]; congr 1; omega
  have d : h / 2 ^ i = h % 2 ^ 64 / 2 ^ i + 2 ^ (63 - i) * (h / 2 ^ 64) * 2 := by
    have q := Int.emod_add_mul_ediv h (2 ^ 64)
    have : h % 2 ^ 64 + 2 ^ 64 * (h / 2 ^ 64) = h % 2 ^ 64 + 2 ^ i * (2 ^ (63 - i) * (h / 2 ^ 64) * 2) := by
      congr 1; generalize h / 2 ^ 64 = z; rw [e, Int.mul_assoc, Int.mul_assoc, Int.mul_comm 2 z, ← Int.mul_assoc (2 ^ (63 - i))]
    rw [← Int.add_mul_ediv_left _ _ (Int.ne_of_gt p), ← this, q]
  have nn : 0 ≤ h % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  rw [d, Int.add_mul_emod_self_right]
  have c : (((h % 2 ^ 64).toNat / 2 ^ i % 2 : Nat) : Int) = h % 2 ^ 64 / 2 ^ i % 2 := by
    rw [Int.natCast_emod, Int.natCast_ediv, Int.toNat_of_nonneg nn, Int.natCast_pow]; rfl
  constructor
  · intro g; rw [← c]; exact congrArg Int.ofNat g
  · intro g; rw [← c] at g; exact Int.ofNat.inj g
theorem hashVar_iff {a name} {k : Int → L E S β} {K : Int → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : HashVarAt W a name s y K ↔ Gives (varHash_ W a name >>= k) s y := by
  unfold HashVarAt varHash_; refine Iff.trans ?_ bind_bind.symm
  refine ask_iff fun x s => ?_
  refine Iff.trans ?_ pure_bind_iff.symm; rw [← h]
  generalize e : BitVec.ofInt 64 (W.hashPtr a) ^^^ BitVec.ofInt 64 x = z
  have zb : ∀ i, i < 64 → z.getLsbD i = (ibit (W.hashPtr a) i ^^ ibit x i) := fun i l => by
    rw [← e, BitVec.getLsbD_xor, hash_ibit l, hash_ibit l]
  have lo : -2 ^ 63 ≤ z.toInt := BitVec.le_toInt z
  have hi : z.toInt < 2 ^ 63 := BitVec.toInt_lt
  have back : ∀ i, i < 64 → ibit z.toInt i = z.getLsbD i := fun i l => by rw [← hash_ibit l, BitVec.ofInt_toInt]
  have ones : z.toInt = -1 ↔ ∀ i, i < 64 → z.getLsbD i = true := by
    constructor
    · intro q i l
      have : z = BitVec.ofInt 64 (-1) := by rw [← q, BitVec.ofInt_toInt]
      rw [this, show BitVec.ofInt 64 (-1) = BitVec.allOnes 64 by decide, BitVec.getLsbD_allOnes]; exact decide_eq_true l
    · intro q
      have : z = BitVec.allOnes 64 := BitVec.eq_of_getLsbD_eq fun i l => by rw [q i l, BitVec.getLsbD_allOnes]; exact (decide_eq_true l).symm
      rw [this]; decide
  constructor
  · intro g
    by_cases c : z.toInt = -1
    · rw [ite_eq_left c]; refine g _ (by decide) (by decide) (by decide) (.inr ⟨rfl, fun i l => ?_⟩)
      have := ones.1 c i l; rw [zb i l] at this; simpa using this
    · rw [ite_eq_right c]; exact g _ lo hi c (.inl fun i l => by rw [back i l, zb i l])
  · intro g r l1 l2 n q
    rcases q with q | ⟨rfl, q⟩
    · have : r = z.toInt := by
        have : BitVec.ofInt 64 r = z := BitVec.eq_of_getLsbD_eq fun i l => by rw [hash_ibit l, q i l, zb i l]
        rw [← this, BitVec.toInt_ofInt]; symm; apply Int.bmod_eq_of_le <;> omega
      rw [this] at n ⊢; rw [ite_eq_right n] at g; exact g
    · have : z.toInt = -1 := ones.2 fun i l => by rw [zb i l]; have := q i l; revert this; cases ibit (W.hashPtr a) i <;> cases ibit x i <;> simp
      rw [ite_eq_left this] at g; exact g
theorem newVar_iff {name d} {y : Res E S O} : NewVarAt W name d s y ↔ Gives (newVar_ W name d) s y := by
  unfold NewVarAt newVar_; refine check_iff ?_; refine Iff.trans ?_ make_iff.symm
  refine pair_iff ?_; exact hashVar_iff fun _ _ => make_last
end
section
variable {O E S β : Type} [DecidableEq O] {W : World O E S} {s : S} {y : Res E S β}
theorem exit_iff {o} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : ExitAt W o s y K ↔ Gives (exit_ W o >>= k) s y := by
  unfold ExitAt exit_; refine Iff.trans ?_ bind_bind.symm
  refine check_iff ?_
  refine Iff.trans ?_ withS_bind.symm; rw [ite_bind]
  refine Iff.trans ?_ (if_iff (A := ReprError W o "RuntimeError" "cannot exit context: " " has not been entered" s y) (repr_bind fun _ => rfl)
    (B := ((W.ts s).context ≠ some o → y = (.error (.new "RuntimeError" "cannot exit context: thread state references a different context object"), s)) ∧
    ((W.ts s).context = some o → ∀ s1 s2, s1 = W.putTs { W.ts s with context := (W.ctx o s).prev } s → s2 = W.putCtx o { W.ctx o s1 with prev := none } s1 → SwitchAt W (W.putCtx o { W.ctx o s2 with entered := false } s2) K)) ?_)
  · cases (W.ctx o s).entered <;> simp
  · rw [ite_bind]
    refine Iff.trans (and_congr Iff.rfl (by rw [Classical.not_not])) (if_iff (c := (W.ts s).context ≠ some o) fail_bind ?_)
    refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm
    refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm
    refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm
    refine Iff.trans ?_ (switch_iff h)
    exact ⟨fun g => g _ _ rfl rfl, fun g _ _ e1 e2 => by subst e1 e2; exact g⟩
theorem set_iff {v x} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : SetAt W v x s y K ↔ Gives (setVar_ W v x >>= k) s y := by
  unfold SetAt setVar_; refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm
  refine Iff.trans ?_ bind_bind.symm; refine cur_iff fun c s => ?_
  refine Iff.trans ?_ bind_bind.symm; refine vars_iff fun vars => ?_
  refine Iff.trans ?_ bind_bind.symm; refine behind_iff (fun _ => assocX_ok) fun new s => ?_
  refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm
  exact setVars_iff h
omit [DecidableEq O] in
theorem raise_bind {c o} {k : Unit → L E S β} : y = (.error (.out (W.H.setObject c o s).1), (W.H.setObject c o s).2) ↔ Gives (raiseObj W.H c o >>= k) s y := (gives_of_run (r := (.error (.out (W.H.setObject c o s).1), (W.H.setObject c o s).2)) fun _ => rfl).symm
theorem del_iff {v} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : DelAt W v s y K ↔ Gives (delVar_ W v >>= k) s y := by
  unfold DelAt delVar_; refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm
  refine Iff.trans ?_ bind_bind.symm; refine cur_iff fun c s => ?_
  refine Iff.trans ?_ bind_bind.symm; refine vars_iff fun vars => ?_
  refine Iff.trans ?_ bind_bind.symm; refine behind_iff (fun _ => withoutX_ok) fun new s => ?_
  rw [ite_bind]; exact if_iff raise_bind (setVars_iff h)
theorem reset_iff {v t} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : ResetAt W v t s y K ↔ Gives (varReset_ W v t >>= k) s y := by
  unfold ResetAt varReset_; refine Iff.trans ?_ bind_bind.symm; refine check_iff ?_
  refine Iff.trans ?_ bind_bind.symm; refine check_iff ?_
  refine Iff.trans ?_ withS_bind.symm; rw [ite_bind]; refine bool_iff (repr_bind fun r => by show _ = "" ++ r ++ _; rw [String.empty_append]; rfl) ?_
  rw [ite_bind]; refine Iff.trans (and_congr Iff.rfl (by rw [Classical.not_not])) (if_iff (c := v ≠ (W.tok t s).var) (repr_bind fun r => by show _ = "" ++ r ++ _; rw [String.empty_append]; rfl) ?_)
  refine Iff.trans ?_ bind_bind.symm; refine cur_iff fun c s => ?_
  refine Iff.trans ?_ withS_bind.symm
  rw [ite_bind]; refine Iff.trans (and_congr Iff.rfl (by rw [Classical.not_not])) (if_iff (c := c ≠ (W.tok t s).ctx) (repr_bind fun r => by show _ = "" ++ r ++ _; rw [String.empty_append]; rfl) ?_)
  refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm
  refine eq_iff' ?_
  refine Iff.trans ?_ withS_bind.symm
  cases (W.tok t _).old with
  | none => exact ⟨fun g => (del_iff h).1 (g.1 rfl), fun g => ⟨fun _ => (del_iff h).2 g, nofun⟩⟩
  | some x => exact ⟨fun g => (set_iff h).1 (g.2 x rfl), fun g => ⟨nofun, fun _ e => by cases e; exact (set_iff h).2 g⟩⟩
theorem setTok_ok {v x} {y : Res E S O} : SetTokAt W v x s y ↔ Gives (varSet_ W v x) s y := by
  unfold SetTokAt varSet_; refine check_iff ?_; refine cur_iff fun c s => ?_; refine vars_iff fun vars => ?_
  refine behind_iff (fun _ => findX_ok) fun old s => ?_
  refine Iff.trans ?_ make_iff.symm; refine pair_iff ?_
  exact set_iff fun _ => gives_pure
/-- The answer without a value -/
def dflOf (d x : Option O) : Option O := match d with | some d => some d | none => x
theorem get_iff {v d} {k : Option O → L E S β} {K : Option O → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : GetAt W v d s y K ↔ Gives (varGet_ W v d >>= k) s y := by
  have nf : ∀ s, Opt d (K (W.var v s).dflt s) (fun d => K (some d) s) ↔ Gives (k (dflOf d (W.var v s).dflt)) s y := fun s => by
    cases d with
    | none => exact ⟨fun g => (h _ _).1 (g.1 rfl), fun g => ⟨fun _ => (h _ _).2 g, nofun⟩⟩
    | some d => exact ⟨fun g => (h _ _).1 (g.2 d rfl), fun g => ⟨nofun, fun _ e => by cases e; exact (h _ _).2 g⟩⟩
  unfold GetAt varGet_; refine Iff.trans ?_ bind_bind.symm; refine check_iff ?_
  refine Iff.trans ?_ withS_bind.symm; dsimp only
  cases (W.ts s).context with
  | none => exact ⟨fun g => pure_bind_iff.2 ((nf s).1 (g.1 rfl)), fun g => ⟨fun _ => (nf s).2 (pure_bind_iff.1 g), nofun⟩⟩
  | some c =>
    refine (⟨fun g => g.2 c rfl, fun g => ⟨nofun, fun _ e => by cases e; exact g⟩⟩ : _ ↔ _ ∨ _).trans ?_
    dsimp only; rw [ite_bind]
    have miss : (VarsAt W c s y fun vars => Behind (FindX W.H vars v s) y fun r s =>
        Opt r (Opt d (K (W.var v s).dflt s) fun d => K (some d) s) fun x => K (some x) (W.putVar v { W.var v s with cached := some x, tsid := (W.ts s).id, tsver := (W.ts s).ver } s)) ↔
        Gives ((do
          let vars ← getVars_ W c
          match ← find_ W.H vars v with
          | some x => do step fun s => W.putVar v { W.var v s with cached := some x, tsid := (W.ts s).id, tsver := (W.ts s).ver } s; return some x
          | none => withS fun s => return dflOf d (W.var v s).dflt) >>= k) s y := by
      refine Iff.trans ?_ bind_bind.symm; refine vars_iff fun vars => ?_
      refine Iff.trans ?_ bind_bind.symm; refine behind_iff (fun _ => findX_ok) fun r s => ?_
      cases r with
      | none => exact ⟨fun g => withS_bind.2 (pure_bind_iff.2 ((nf s).1 (g.1 rfl))), fun g => ⟨fun _ => (nf s).2 (pure_bind_iff.1 (withS_bind.1 g)), nofun⟩⟩
      | some x =>
        refine (⟨fun g => g.2 x rfl, fun g => ⟨nofun, fun _ e => by cases e; exact g⟩⟩ : _ ↔ K (some x) _).trans ?_
        refine Iff.trans ?_ bind_bind.symm; refine Iff.trans ?_ step_iff.symm; exact (h _ _).trans pure_bind_iff.symm
    by_cases c1 : (W.var v s).cached ≠ none ∧ (W.var v s).tsid = (W.ts s).id ∧ (W.var v s).tsver = (W.ts s).ver
    · rw [ite_eq_left c1]; refine Iff.trans ?_ pure_bind_iff.symm; rw [← h]
      obtain ⟨n, a, b⟩ := c1
      cases e : (W.var v s).cached with
      | none => exact absurd e n
      | some x => exact ⟨fun g => by
          rcases g with ⟨_, e', _, _, g⟩ | ⟨g, _⟩
          · cases e'; exact g
          · exact absurd ⟨nofun, a, b⟩ g, fun g => .inl ⟨x, rfl, a, b, g⟩⟩
    · rw [ite_eq_right c1]
      exact ⟨fun g => by
        rcases g with ⟨x, e, a, b, _⟩ | ⟨_, g⟩
        · exact absurd ⟨by rw [e]; nofun, a, b⟩ c1
        · exact miss.1 g, fun g => .inr ⟨c1, miss.2 g⟩⟩
end

theorem text01 {name : String} {n : Nat} (g : 1 < n) : argText name n 0 1 = s!"{name} expected at most 1 argument, got {n}" := by
  have h : " expected at most 1 argument, got " = " expected " ++ ("at most " ++ ("1" ++ (" argument" ++ ("" ++ ", got ")))) := by decide
  have h2 : Nat.repr 1 = "1" := by decide
  simp [argText, toStr, h, h2, String.append_assoc]
theorem opt_ok {O E S β : Type} {r : Option O} {A : Prop} {B : O → Prop} {p : L E S β} {q : O → L E S β} {s y} (h1 : A ↔ Gives p s y) (h2 : ∀ a, B a ↔ Gives (q a) s y) : Opt r A B ↔ Gives (match r with | none => p | some x => q x) s y := opt_iff h1 h2
theorem clear_bit {b i j : Nat} (h : i < 8) : (b &&& (255 - 1 <<< i)).testBit j = (b.testBit j && decide (j < 8 ∧ j ≠ i)) := by
  rw [Nat.testBit_and]; congr 1
  by_cases l : j < 8
  · have : ∀ i, i < 8 → ∀ j, j < 8 → (255 - 1 <<< i).testBit j = decide (j < 8 ∧ j ≠ i) := by decide
    exact this i h j l
  · rw [decide_eq_false (fun x => l x.1)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt l))))
theorem add_go {O E S : Type} {W : World O E S} {cb : O} {s : S} {y : Res E S Nat} : ∀ (n i : Nat), (∀ j, j < i → W.watcher j s ≠ none) →
    (((∀ k, k < i + n → W.watcher k s = none → (∀ j, j < k → W.watcher j s ≠ none) → ∀ s1, s1 = W.putWatcher k (some cb) s → y = (.ok k, W.putBits (W.bits s1 ||| 2 ^ k) s1)) ∧
    ((∀ j, j < i + n → W.watcher j s ≠ none) → y = (.error (.new "RuntimeError" "no more context watcher IDs available"), s))) ↔ Gives (addWatcher_.go W cb s (List.range' i n)) s y)
  | 0, i, h => by
    refine Iff.trans ?_ gives_fail
    exact ⟨fun g => g.2 h, fun g => ⟨fun k l e => absurd e (h k l), fun _ => g⟩⟩
  | n + 1, i, h => by
    rw [List.range'_succ]; unfold addWatcher_.go
    cases e : W.watcher i s with
    | none =>
      refine Iff.trans ?_ step_iff.symm; refine Iff.trans ?_ step_iff.symm; refine Iff.trans ?_ gives_pure
      rw [Nat.one_shiftLeft]
      refine ⟨fun g => g.1 i (by omega) e h _ rfl, fun g => ⟨fun k l e' f s1 e1 => ?_, fun f => absurd e (f i (by omega))⟩⟩
      have : k = i := by
        rcases Nat.lt_trichotomy k i with c | c | c
        · exact absurd e' (h k c)
        · exact c
        · exact absurd e (f i c)
      subst this e1; exact g
    | some x =>
      have := add_go (W := W) (cb := cb) (y := y) n (i + 1) fun j l => by
        rcases Nat.lt_or_ge j i with c | c
        · exact h j c
        · rw [show j = i by omega, e]; nofun
      rw [show i + (n + 1) = i + 1 + n by omega]; exact this
theorem law : Law fns where
  getVars _ _ _ _ := (vars_iff fun _ => gives_pure).trans bind_last
  curVars _ _ _ _ := (vars_iff fun _ => gives_pure).trans bind_last
  setVars _ _ _ _ _ := (setVars_iff fun _ => gives_pure).trans bind_last
  newHamt _ _ _ := gives_pure
  new _ _ _ := (empty_iff fun _ _ => gives_pure).trans bind_last
  copy _ _ _ _ := check_iff ((copyOf_iff fun _ _ => gives_pure).trans bind_last)
  copyCurrent _ _ _ := cur_iff fun _ _ => (copyOf_iff fun _ _ => gives_pure).trans bind_last
  eventName := ⟨rfl, fun _ h => ite_eq_right h⟩
  notify _ _ _ _ _ _ h := (notify_iff (name_iff h) fun _ => gives_pure).trans bind_last
  addWatcher W cb s y := by
    have := add_go (W := W) (cb := cb) (s := s) (y := y) 8 0 (by intro j l; omega)
    rw [Nat.zero_add] at this
    exact this
  clearWatcher W id s y := by
    show _ ↔ Gives (clearWatcher_ W id) s y
    unfold clearWatcher_; refine Iff.trans ?_ withS_iff.symm
    by_cases c : id < 0 ∨ id ≥ 8
    · rw [ite_eq_left c]; refine Iff.trans ?_ gives_fail
      exact ⟨fun g => g.1 (by omega), fun g => ⟨fun _ => g, fun i e l => by omega⟩⟩
    · rw [ite_eq_right c]
      obtain ⟨i, rfl⟩ : ∃ i : Nat, id = i := ⟨id.toNat, by omega⟩
      have l : i < 8 := by omega
      rw [Int.toNat_natCast]
      refine (⟨fun g => g.2 i rfl l, fun g => ⟨fun n => absurd n (by omega), fun j e _ => by cases Int.ofNat.inj e; exact g⟩⟩ : _ ↔ (W.watcher i s = none → _) ∧ ∀ cb, W.watcher i s = some cb → _).trans ?_
      cases W.watcher i s with
      | none => refine Iff.trans ?_ gives_fail; exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
      | some cb =>
        refine Iff.trans ?_ step_iff.symm; refine Iff.trans ?_ make_last
        refine ⟨fun g => g.2 cb rfl _ _ rfl fun j => clear_bit l, fun g => ⟨nofun, fun _ _ s1 b e h => ?_⟩⟩
        have : b = W.bits s1 &&& (255 - 1 <<< i) := Nat.eq_of_testBit_eq fun j => by rw [h, clear_bit l]
        rw [this, e]; exact g
  switched _ _ _ := (switch_iff fun _ => gives_pure).trans bind_last
  enterTs _ _ _ _ := (enter_iff fun _ => gives_pure).trans bind_last
  enter _ _ _ _ := (enter_iff fun _ => gives_pure).trans bind_last
  exitTs _ _ _ _ := (exit_iff fun _ => gives_pure).trans bind_last
  exit _ _ _ _ := (exit_iff fun _ => gives_pure).trans bind_last
  varNew _ _ _ _ _ := ask_iff fun _ _ => newVar_iff
  varGet _ _ _ _ _ := (get_iff fun _ _ => gives_pure).trans bind_last
  varSet _ _ _ _ _ := setTok_ok
  varReset _ _ _ _ _ := (reset_iff fun _ => gives_pure).trans bind_last
  alloc _ _ _ := make_last
  newEmpty _ _ _ := (empty_iff fun _ _ => gives_pure).trans bind_last
  newFromVars _ _ _ _ := (new_iff fun _ _ => gives_pure).trans bind_last
  current _ _ _ := (cur_iff fun _ _ => gives_pure).trans bind_last
  checkKey _ _ _ _ := (key_iff gives_pure).trans bind_last
  ctxNew W a k s y := by
    show _ ↔ Gives (ctxNew_ W a k) s y
    unfold ctxNew_
    cases a <;> cases k
    · rw [ite_eq_right (by simp)]; refine Iff.trans ?_ ((empty_iff fun _ _ => gives_pure).trans bind_last); exact ⟨fun g => g.1 rfl rfl, fun g => ⟨fun _ _ => g, fun n => by simp at n⟩⟩
    all_goals rw [ite_eq_left (by simp)]; refine Iff.trans ?_ gives_fail; exact ⟨fun g => g.2 (by simp), fun g => ⟨fun a b => by simp at a b, fun _ => g⟩⟩
  ctxClear _ _ _ _ := (clears_iff fun _ => gives_pure).trans bind_last
  ctxDealloc W c s y := by
    show _ ↔ Gives (ctxDealloc_ W c) s y
    unfold ctxDealloc_; refine Iff.trans ?_ withS_bind.symm; rw [ite_bind]
    have fr : ∀ s, y = (.ok (), W.H.free c s) ↔ Gives (step (W.H.free c)) s y := fun s => make_last (f := fun s => ((), W.H.free c s))
    refine bool_iff ?_ ?_
    · refine Iff.trans ?_ step_iff.symm; exact clears_iff fr
    · refine Iff.trans ?_ pure_bind_iff.symm; exact clears_iff fr
  ctxIter _ _ _ _ := iter_ok
  ctxCompare W v w c s y := by
    show _ ↔ Gives (ctxCompare_ W v w c) s y
    unfold ctxCompare_; refine Iff.trans ?_ withS_iff.symm
    have key : (¬W.isCtx v s = true ∨ ¬W.isCtx w s = true ∨ (c ≠ .eq ∧ c ≠ .ne)) ↔ ¬(W.isCtx v s = true ∧ W.isCtx w s = true ∧ (c = .eq ∨ c = .ne)) := by
      by_cases a : W.isCtx v s = true <;> by_cases b : W.isCtx w s = true <;> simp [a, b, not_or]
    by_cases z : W.isCtx v s = true ∧ W.isCtx w s = true ∧ (c = .eq ∨ c = .ne)
    · rw [ite_eq_right (fun n => key.1 n z)]
      refine (⟨fun g => g.1 z, fun g => ⟨fun _ => g, fun n => absurd z n⟩⟩ : _ ↔ VarsAt W v s y _).trans ?_
      refine vars_iff fun a => vars_iff fun b => behind_iff (fun _ => Iff.rfl) fun r s => ?_
      rcases z.2.2 with e | e <;> subst e
      · exact ⟨fun g => gives_pure.1 (g.1 rfl), fun g => ⟨fun _ => gives_pure.2 g, nofun⟩⟩
      · exact ⟨fun g => gives_pure.1 (g.2 rfl), fun g => ⟨nofun, fun _ => gives_pure.2 g⟩⟩
    · rw [ite_eq_left (key.2 z)]; exact ⟨fun g => gives_pure.1 (g.2 z), fun g => ⟨fun n => absurd n z, fun _ => gives_pure.2 g⟩⟩
  ctxLen W c s y := vars_iff fun v => (gives_pure : _ ↔ Gives (pure (W.H.tree v s).2) s y)
  ctxItem _ _ _ _ _ := key_iff (vars_iff fun _ => behind_iff (fun _ => findX_ok) fun _ _ => opt_ok raise_last fun _ => gives_pure)
  ctxHas _ _ _ _ _ := key_iff (vars_iff fun _ => behind_iff (fun _ => findX_ok) fun r _ => by
    cases r with
    | none => exact ⟨fun g => gives_pure.1 (g.1 rfl), fun g => ⟨fun _ => gives_pure.2 g, nofun⟩⟩
    | some v => exact ⟨fun g => gives_pure.1 (g.2 _ rfl), fun g => ⟨nofun, fun _ _ => gives_pure.2 g⟩⟩)
  ctxGet W c a s y := by
    show _ ↔ Gives (ctxGet_ W c a) s y
    unfold ctxGet_
    match a with
    | [] =>
      refine Iff.trans ?_ (check_bad (by simp))
      rw [show ([] : List _).length = 0 from rfl, text12]
      exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun, nofun, fun n => absurd n (by simp)⟩⟩
    | [k] =>
      refine Iff.trans ?_ (check_ok (by simp)).symm
      refine (⟨fun g => g.2.1 _ rfl, fun g => ⟨nofun, fun _ e => by cases e; exact g, nofun, fun n => absurd n (by simp)⟩⟩ : _ ↔ KeyAt W k s y _).trans ?_
      exact key_iff (vars_iff fun _ => behind_iff (fun _ => findX_ok) fun _ _ => opt_ok gives_pure fun _ => gives_pure)
    | [k, d] =>
      refine Iff.trans ?_ (check_ok (by simp)).symm
      refine (⟨fun g => g.2.2.1 _ _ rfl, fun g => ⟨nofun, nofun, fun _ _ e => by cases e; exact g, fun n => absurd n (by simp)⟩⟩ : _ ↔ KeyAt W k s y _).trans ?_
      exact key_iff (vars_iff fun _ => behind_iff (fun _ => findX_ok) fun _ _ => opt_ok gives_pure fun _ => gives_pure)
    | a :: b :: c :: l =>
      have q : 2 < (a :: b :: c :: l).length := by simp
      refine Iff.trans ?_ (check_bad (.inr q))
      rw [text12' q]
      exact ⟨fun g => g.2.2.2 q, fun g => ⟨nofun, nofun, nofun, fun _ => g⟩⟩
  ctxItems _ _ _ _ := iter_ok
  ctxKeys _ _ _ _ := iter_ok
  ctxValues _ _ _ _ := iter_ok
  ctxCopy _ _ _ _ := (copyOf_iff fun _ _ => gives_pure).trans bind_last
  run W c a kw s y := by
    show _ ↔ Gives (run_ W c a kw) s y
    unfold run_
    cases a with
    | nil => exact ⟨fun g => gives_fail.1 (g.1 rfl), fun g => ⟨fun _ => gives_fail.2 g, nofun⟩⟩
    | cons f rest =>
      refine (⟨fun g => g.2 _ _ rfl, fun g => ⟨nofun, fun _ _ e => by cases e; exact g⟩⟩ : _ ↔ EnterAt W c s y _).trans ?_
      exact enter_iff fun s => try_iff (fun e s => exit_iff fun s => gives_throw) fun x s => exit_iff fun s => gives_pure
  setVar _ _ _ _ _ := (set_iff fun _ => gives_pure).trans bind_last
  delVar _ _ _ _ := (del_iff fun _ => gives_pure).trans bind_last
  varHash _ _ _ _ _ := (hashVar_iff fun _ _ => gives_pure).trans bind_last
  newVar _ _ _ _ _ := newVar_iff
  varTpNew W a kw s y := by
    show _ ↔ Gives (varTpNew_ W a kw) s y
    unfold varTpNew_ parseVar_
    rw [ite_bind]
    by_cases c : a.length + kw.length > 2
    · rw [ite_eq_left c]; refine Iff.trans ?_ fail_bind
      cases a with
      | nil =>
        have c : 2 < kw.length := by simpa using c
        rw [ite_eq_left (by rfl), List.length_nil, Nat.zero_add]
        exact ⟨fun g => g.2.1 c rfl, fun g => ⟨fun _ n => absurd rfl n, fun _ _ => g, fun n => by omega, nofun, nofun, nofun, nofun⟩⟩
      | cons x a =>
        rw [ite_eq_right (by simp)]
        refine ⟨fun g => g.1 c nofun, fun g => ⟨fun _ _ => g, nofun, nofun, fun _ _ e k => ?_, fun _ e k => ?_, fun _ _ e k => ?_, fun _ _ _ e k => ?_⟩⟩ <;> rw [e, k] at c <;> simp at c
    · rw [ite_eq_right c]
      match a, c with
      | [], c =>
        have c : ¬2 < kw.length := by simpa using c
        refine Iff.trans ?_ fail_bind
        exact ⟨fun g => g.2.2.1 (by omega) rfl, fun g => ⟨fun _ n => absurd rfl n, fun n => absurd n c, fun _ _ => g, nofun, nofun, nofun, nofun⟩⟩
      | [n], c =>
        match kw, c with
        | [], _ =>
          refine Iff.trans ?_ pure_bind_iff.symm; refine Iff.trans ?_ newVar_iff
          exact ⟨fun g => g.2.2.2.2.1 n rfl rfl, fun g => ⟨fun n => by simp at n, nofun, nofun, nofun, fun _ e _ => by cases e; exact g, nofun, nofun⟩⟩
        | [(k, d)], _ =>
          dsimp only; rw [ite_bind]
          by_cases e : k = "default"
          · rw [ite_eq_left e]; subst e
            refine Iff.trans ?_ pure_bind_iff.symm; refine Iff.trans ?_ newVar_iff
            exact ⟨fun g => g.2.2.2.2.2.1 n d rfl rfl, fun g => ⟨fun n => by simp at n, nofun, nofun, nofun, nofun, fun _ _ e k => by cases e; cases k; exact g, fun _ _ _ _ k n => by cases k; exact absurd rfl n⟩⟩
          · rw [ite_eq_right e]; refine Iff.trans ?_ fail_bind
            refine (⟨fun g => g.2.2.2.2.2.2 n k d rfl rfl e, fun g => ⟨fun n => by simp at n, nofun, nofun, nofun, nofun, fun _ _ _ k => by cases k; exact absurd rfl e, fun _ _ _ _ k n => by cases k; exact g⟩⟩ : _ ↔ Opt (W.suggest ["default"] k) _ _).trans ?_
            cases W.suggest ["default"] k with
            | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
            | some g' => exact ⟨fun g => g.2 _ rfl, fun g => ⟨nofun, fun _ e => by cases e; exact g⟩⟩
        | _ :: _ :: _, c => exact absurd (show 1 + (_ + 1 + 1) > 2 by omega) c
      | n :: m :: l, c =>
        have : l = [] ∧ kw = [] := by
          simp only [List.length_cons] at c
          exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
        obtain ⟨rfl, rfl⟩ := this
        have e : s!"ContextVar() takes at most 1 positional argument ({[n, m].length} given)" = "ContextVar() takes at most 1 positional argument (2 given)" := by
          rw [show [n, m].length = 2 from rfl]; decide
        refine Iff.trans ?_ fail_bind
        exact ⟨fun g => (g.2.2.2.1 _ _ rfl rfl).trans (by rw [e]), fun g => ⟨fun n => by simp at n, nofun, nofun, fun _ _ _ _ => g.trans (by rw [e]), nofun, nofun, nofun⟩⟩
  varTpHash W v s y := by
    show _ ↔ Gives (varTpHash_ W v) s y
    exact (gives_pure : _ ↔ Gives (pure (W.var v s).hash) s y)
  varRepr W v s y := by
    show _ ↔ Gives (varRepr_ W v) s y
    unfold varRepr_; refine Iff.trans ?_ withS_iff.symm
    refine ask_iff fun n s => ?_
    refine Iff.trans ?_ withS_iff.symm
    cases (W.var v s).dflt with
    | none => exact ⟨fun g => gives_pure.1 (g.1 rfl), fun g => ⟨fun _ => gives_pure.2 g, nofun⟩⟩
    | some d =>
      refine (⟨fun g => g.2 _ rfl, fun g => ⟨nofun, fun _ e => by cases e; exact g⟩⟩ : _ ↔ Ask (W.repr d s) y _).trans ?_
      exact ask_iff fun r s => gives_pure
  pyGet W v a s y := by
    show _ ↔ Gives (pyGet_ W v a) s y
    unfold pyGet_
    by_cases c : 1 < a.length
    · refine Iff.trans ?_ (check_bad (.inr c)); rw [text01 c]
      exact ⟨fun g => g.2 c, fun g => ⟨fun n => by omega, fun _ => g⟩⟩
    · refine Iff.trans ?_ (check_ok (by omega)).symm
      refine (⟨fun g => g.1 (by omega), fun g => ⟨fun _ => g, fun n => absurd n c⟩⟩ : _ ↔ GetAt W v a[0]? s y _).trans ?_
      rw [← List.head?_eq_getElem?]
      exact get_iff fun _ _ => opt_ok raise_last fun _ => gives_pure
  pySet _ _ _ _ _ := setTok_ok
  pyReset W v t s y := by
    show _ ↔ Gives (pyReset_ W v t) s y
    unfold pyReset_; refine Iff.trans ?_ withS_iff.symm
    refine Iff.trans ?_ (if_iff (c := ¬W.isTok t s = true) (repr_iff (a := "expected an instance of Token, got ") (b := "") fun r => by rw [String.append_empty]; rfl) (reset_iff fun _ => gives_pure))
    cases W.isTok t s <;> simp
  tokNew _ _ _ _ _ _ := gives_fail
  tokRepr W t s y := by
    show _ ↔ Gives (tokRepr_ W t) s y
    unfold tokRepr_; refine Iff.trans ?_ withS_iff.symm
    refine ask_iff fun r s' => ?_
    cases (W.tok t s).used
    · exact ⟨fun g => gives_pure.1 (g.2 rfl), fun g => ⟨nofun, fun _ => gives_pure.2 g⟩⟩
    · exact ⟨fun g => gives_pure.1 (g.1 rfl), fun g => ⟨fun _ => gives_pure.2 g, nofun⟩⟩
  tokVar W t s y := by
    show _ ↔ Gives (tokVar_ W t) s y
    exact (gives_pure : _ ↔ Gives (pure (W.tok t s).var) s y)
  tokOld W t s y := by
    show _ ↔ Gives (tokOld_ W t) s y
    unfold tokOld_; refine Iff.trans ?_ withS_iff.symm; exact opt_ok gives_pure fun _ => gives_pure
  tokEnter _ _ _ _ := gives_pure
  tokExit W t a b c s y := by
    show _ ↔ Gives (tokExit_ W t a b c) s y
    unfold tokExit_; refine Iff.trans ?_ withS_iff.symm; exact reset_iff fun _ => gives_pure
  newTok _ _ _ _ _ _ := make_last
  missingRepr _ _ _ _ := gives_pure
  getMissing _ _ _ := gives_pure
  init _ _ _ := try_iff (fun _ _ => gives_pure) fun _ _ => gives_pure
end PyLean.CoreLibs.Cvar
