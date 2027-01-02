import PyLean.CoreLibs.Sgt.Laws

/-! The timers, the sets of signals and the functions that send a signal or wait for one follow their laws. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.Sgt
open PyLean.Binary64 (F64)
variable {S : Type}

theorem obj_eq (W : World S) (c : Call) (s : S) : W.obj c s = gives W c s := rfl
theorem act_eq (W : World S) (c : Call) (s : S) : W.act c s = does W [c] s := rfl
theorem handled_eq (W : World S) (s : S) : (if (W.ask .checkSignals s).1.r ≠ 0 then ((0 : Obj), (W.ask .checkSignals s).2) else (1, (W.ask .checkSignals s).2)) = Handled W s := by
  unfold Handled; by_cases h : (W.ask .checkSignals s).1.r = 0 <;> simp [h]
theorem time_eq (W : World S) (o : Obj) (s : S) : timeval W o s = Time W o s := by
  obtain ⟨ask⟩ := W
  unfold timeval Time
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rw [if_neg (by omega)]
      · rw [if_pos (by omega)]
theorem old_eq (W : World S) (c : Call) (s : S) : (if (W.ask c s).1.r ≠ 0 then ((0 : Obj), W.act (.fromErrno true none) (W.ask c s).2) else retval W (W.ask c s).1 (W.ask c s).2) = Old W c s := by
  unfold Old
  by_cases h : (W.ask c s).1.r = 0
  · simp only [h, ne_eq, not_true_eq_false, if_false, if_true]; rfl
  · simp only [h, ne_eq, not_false_eq_true, if_false, if_true]; rfl
theorem pre_eq (p : List Char) (t : List Char) : p.isPrefixOf t = (t.take p.length == p) := by
  rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, beq_iff_eq, List.prefix_iff_eq_take]
  exact eq_comm
theorem strstr_eq (p t : List Char) : strstr p t = (List.range (t.length + 1)).any fun i => (t.drop i).take p.length == p := by
  induction t with
  | nil => unfold strstr; rw [pre_eq]; simp
  | cons c t h =>
    unfold strstr
    rw [pre_eq, h, List.length_cons, List.range_succ_eq_map (n := t.length + 1), List.any_cons, List.any_map]
    rfl
theorem clear_eq (f : Nat) (h : f < 4294967296) : f &&& (2 ^ 32 - 1 - 2 ^ 28) = 536870912 * (f / 536870912) + 0 + f % 268435456 := by
  rw [Nat.add_zero, show (2 ^ 32 - 1 - 2 ^ 28 : Nat) = 2 ^ 29 * 7 + (2 ^ 28 - 1) by decide, show (536870912 : Nat) = 2 ^ 29 from rfl, show (268435456 : Nat) = 2 ^ 28 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (by decide), Nat.testBit_two_pow_mul_add _ (by omega)]
  by_cases a : i < 29
  · rw [if_pos a, if_pos a, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Bool.and_comm]
  · rw [if_neg a, if_neg a, Nat.testBit_div_two_pow, show i - 29 + 29 = i by omega]
    by_cases b : i < 32
    · have : Nat.testBit 7 (i - 29) = true := by
        have : i = 29 ∨ i = 30 ∨ i = 31 := by omega
        rcases this with e | e | e <;> subst e <;> decide
      rw [this, Bool.and_true]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show f < 2 ^ 32 from h) (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 32 ≤ i by omega)))]; rfl
theorem set_eq (f : Nat) : f ||| 2 ^ 28 = 536870912 * (f / 536870912) + 268435456 + f % 268435456 := by
  rw [show (536870912 : Nat) = 2 ^ 29 from rfl, show (268435456 : Nat) = 2 ^ 28 from rfl, Nat.add_assoc]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow]
  by_cases a : i < 29
  · rw [if_pos a]
    have := Nat.testBit_two_pow_mul_add 1 (show f % 2 ^ 28 < 2 ^ 28 by omega) i
    rw [Nat.mul_one] at this
    rw [this]
    by_cases b : i < 28
    · rw [if_pos b, Nat.testBit_mod_two_pow]; simp [b]; omega
    · have : i = 28 := by omega
      subst this; simp
  · rw [if_neg a, Nat.testBit_div_two_pow, show i - 29 + 29 = i by omega]; simp; omega
theorem restart_eq (f : Nat) (flag : Int) (h : f < 4294967296) : restart f flag = 536870912 * (f / 536870912) + (if flag = 0 then 268435456 else 0) + f % 268435456 := by
  unfold restart
  by_cases e : flag = 0
  · rw [if_neg (by simp [e]), if_pos e, set_eq]
  · rw [if_pos e, if_neg e, clear_eq f h]
theorem add_bad (W : World S) (v : Obj) (l : List Nat) (s : S) : l.foldl (addOne W v) (false, s) = (false, s) := by
  induction l with
  | nil => rfl
  | cons a l h => rw [List.foldl_cons, show addOne W v (false, s) a = (false, s) from rfl]; exact h
theorem members_eq (W : World S) (k : Nat) (v : Obj) (l : List Nat) (s : S) : members W k v (l.map (· + 1)) s =
    (let r := (l.filter k.testBit).foldl (addOne W v) (true, s); (if r.1 then v else 0, r.2)) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l h =>
    rw [List.map_cons]
    unfold members
    rw [Nat.add_sub_cancel, List.filter_cons]
    by_cases b : k.testBit i = true
    · rw [if_neg (by simp [b]), if_pos b, List.foldl_cons]
      dsimp only [obj_eq]
      have e : addOne W v (true, s) i = (let o := gives W (.long (i + 1 : Nat)) s
        let a := W.ask (.setAdd v o.1) o.2
        if o.1 = 0 then (false, does W [.decref v] o.2) else if a.1.r = -1 then (false, does W [.decref o.1, .decref v] a.2) else (true, does W [.decref o.1] a.2)) := rfl
      rw [e]
      dsimp only
      split
      · rw [add_bad]; rfl
      · split
        · rw [add_bad]; rfl
        · exact h _
    · rw [if_pos b, if_neg b]; exact h s
theorem setOf_eq (W : World S) (k : Nat) (s : S) : setOf W k s = SetOf W k s := by
  unfold setOf SetOf
  dsimp only [obj_eq]
  split
  · rfl
  · exact members_eq ..

theorem law : Law (fns : Fns S) where
  state _ _ _ := rfl
  time := time_eq
  double _ _ := rfl
  retval _ _ _ := rfl
  defaultInt _ _ := rfl
  alarm _ _ _ := rfl
  pause W s := handled_eq W _
  raiseSignal W n s := by
    show raiseSignal W n s = _
    unfold raiseSignal
    dsimp only
    by_cases h : (W.ask (.raiseSig n) (W.act .detach s)).1.r = 0
    · rw [if_neg (by simp [h])]; exact (handled_eq W _).trans (if_pos h).symm
    · rw [if_pos h]; exact (if_neg h).symm
  strsignal W n s := by
    show strsignal W n s = _
    unfold strsignal
    dsimp only
    by_cases h : 1 ≤ n ∧ n ≤ 64
    · rw [if_neg (by omega), if_pos h]
      cases t : (W.ask (.strsignal n) s).1.text with
      | none => simp; rfl
      | some t => simp only [Option.getD_some, reduceCtorEq, false_or]; rw [strstr_eq]; rfl
    · rw [if_pos (by omega), if_neg h]; rfl
  siginterrupt W n flag s := by
    show siginterrupt W n flag s = _
    obtain ⟨ask⟩ := W
    unfold siginterrupt
    dsimp only
    rw [show (2 ^ 32 : Nat) = 4294967296 from rfl, restart_eq _ _ (Nat.mod_lt _ (by decide))]
    by_cases h : 1 ≤ n ∧ n ≤ 64
    · rw [if_neg (by omega), if_pos h]
      generalize (if flag = 0 then 268435456 else 0) = k
      split
      · rw [if_neg (by omega)]; rfl
      · rw [if_pos (by omega)]; rfl
    · rw [if_pos (by omega), if_neg h]; rfl
  setitimer W m w o i s := by
    show setitimer W m w o i s = _
    unfold setitimer
    simp only [time_eq, old_eq]
    rfl
  getitimer W m w s := old_eq W _ _
  setOf := setOf_eq
  sigmask W h k s := by
    show sigmask W h k s = _
    obtain ⟨ask⟩ := W
    unfold sigmask
    simp only [setOf_eq]
    split
    · rfl
    · split
      · rfl
      · rename_i e; rw [if_pos (Decidable.not_not.1 e)]
  sigpending W s := by
    show sigpending W s = _
    obtain ⟨ask⟩ := W
    unfold sigpending
    simp only [setOf_eq]
    split
    · rfl
    · rename_i e; rw [if_pos (Decidable.not_not.1 e)]
  sigwait W k s := by
    show sigwait W k s = _
    unfold sigwait
    dsimp only
    split
    · rename_i e; exact (if_neg e).symm
    · rename_i e; exact (if_pos (Decidable.not_not.1 e)).symm
  valid W s := by
    show validSignals W s = _
    obtain ⟨ask⟩ := W
    unfold validSignals
    simp only [setOf_eq]
    split
    · rfl
    · split
      · rfl
      · rename_i e; rw [if_pos (Decidable.not_not.1 e)]
  kill W t n s := by
    show pthreadKill W t n s = _
    unfold pthreadKill
    dsimp only
    split
    · rfl
    · by_cases h : (W.ask (.kill t n) (W.ask (.audit t n) s).2).1.r = 0
      · rw [if_neg (by simp [h]), if_pos h]; exact handled_eq W _
      · rw [if_pos h, if_neg h]; rfl

end PyLean.CoreLibs.Sgt
