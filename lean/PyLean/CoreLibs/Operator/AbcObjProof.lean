import PyLean.CoreLibs.Operator.AbcObjSpec

/-!
The mirrors of `AbcObj.lean` satisfy the statements of `AbcObjSpec.lean` (`x_is`), and nothing else does (`x_unique`). For
a helper there are two lemmas: `x_step`, a body that starts with the helper satisfies `XThen`, and `x_det`, two outcomes
that satisfy the same `XThen` are equal when the rests make them equal.
-/

namespace PyLean.CoreLibs.Operator.AbcObj

open PyLean PyLean.CoreLibs.Functools.Eff

section
variable {σ α β γ : Type}

theorem bind_assoc' (m : AM σ α) (f : α → AM σ β) (g : β → AM σ γ) : (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s; simp only [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl
theorem pure_bind' (a : α) (f : α → AM σ β) : (pure a : AM σ α) >>= f = f a := rfl
theorem raise_bind (e : PyExc) (f : α → AM σ β) : (raise e : AM σ α) >>= f = raise e := rfl
theorem bind_pure' (m : AM σ α) : m >>= pure = m := by
  funext s; simp only [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl
theorem look_bind (g : St σ → α) (f : α → AM σ β) (s : St σ) : (look g >>= f) s = f (g s) s := rfl
theorem change_bind (g : St σ → St σ) (f : Unit → AM σ β) (s : St σ) : (change g >>= f) s = f () (g s) := rfl
theorem pure_out (a : α) (s : St σ) : (pure a : AM σ α) s = (.ok a, s) := rfl
theorem raise_out (e : PyExc) (s : St σ) : (raise e : AM σ α) s = (.error e, s) := rfl

theorem then_step {m : AM σ α} {f : α → AM σ β} {s : St σ} {R : Py β × St σ} {k : α → St σ → Prop} (hR : R = (m >>= f) s)
    (h : ∀ a s', R = f a s' → k a s') : Then (m s) R k := then_run hR fun a s' _ hR => h a s' hR

theorem then_eq {r : Py α × St σ} {R R' : Py β × St σ} {k k' : α → St σ → Prop} (h : Then r R k) (h' : Then r R' k')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := then_det h h' fun a s _ h h' => hk a s h h'

/-! ### Helpers -/

theorem opt_step {W : AWorld σ} {o name : Ref} {f : Option Ref → AM σ β} {s : St σ} {R : Py β × St σ}
    {k : Option Ref → St σ → Prop} (hR : R = (getOpt W o name >>= f) s) (h : ∀ v s', R = f v s' → k v s') :
    OptThen W o name R s k := by
  refine ⟨fun v s1 hv => h _ _ ?_, fun e s1 he => ⟨fun hc => h _ _ ?_, fun hc => ?_⟩⟩
  · rw [hR, bind_run, getOpt, hv]
  · rw [hR, bind_run, getOpt, he]; simp only [hc, ite_true]
  · rw [hR, bind_run, getOpt, he]; simp only [hc, Bool.false_eq_true, ite_false]

theorem opt_det {W : AWorld σ} {o name : Ref} {s : St σ} {R R' : Py β × St σ} {k k' : Option Ref → St σ → Prop}
    (h : OptThen W o name R s k) (h' : OptThen W o name R' s k') (hk : ∀ v s, k v s → k' v s → R = R') : R = R' := by
  rcases hm : W.getattr o name s with ⟨e | v, s1⟩
  · cases hc : W.isAttrErr e
    · exact ((h.2 e s1 hm).2 hc).trans ((h'.2 e s1 hm).2 hc).symm
    · exact hk _ _ ((h.2 e s1 hm).1 hc) ((h'.2 e s1 hm).1 hc)
  · exact hk _ _ (h.1 v s1 hm) (h'.1 v s1 hm)

theorem method_step {W : AWorld σ} {o : Ref} {name : String} {args : List Ref} {f : Ref → AM σ β} {s : St σ}
    {R : Py β × St σ} {k : Ref → St σ → Prop} (hR : R = (callMethod W o name args >>= f) s)
    (h : ∀ v s', R = f v s' → k v s') : MethodThen W o name args R s k := by
  simp only [callMethod, bind_assoc'] at hR
  exact then_step hR fun _ _ hR => then_step hR h

theorem method_det {W : AWorld σ} {o : Ref} {name : String} {args : List Ref} {s : St σ} {R R' : Py β × St σ}
    {k k' : Ref → St σ → Prop} (h : MethodThen W o name args R s k) (h' : MethodThen W o name args R' s k')
    (hk : ∀ v s, k v s → k' v s → R = R') : R = R' := then_eq h h' fun _ _ h h' => then_eq h h' hk

theorem abstract_step {W : AWorld σ} {v : Ref} {f : Bool → AM σ β} {s : St σ} {R : Py β × St σ} {k : Bool → St σ → Prop}
    (hR : R = (isAbstract W v >>= f) s) (h : ∀ v s', R = f v s' → k v s') : AbstractThen W v R s k := by
  simp only [isAbstract, bind_assoc'] at hR
  refine opt_step hR fun a s hR => ⟨fun ha => ?_, fun o ha => ?_⟩ <;> subst ha
  · exact h _ _ hR
  · exact then_step hR h

theorem abstract_det {W : AWorld σ} {v : Ref} {s : St σ} {R R' : Py β × St σ} {k k' : Bool → St σ → Prop}
    (h : AbstractThen W v R s k) (h' : AbstractThen W v R' s k') (hk : ∀ v s, k v s → k' v s → R = R') : R = R' := by
  refine opt_det h h' fun a s h h' => ?_
  rcases a with _ | o
  · exact hk _ _ (h.1 rfl) (h'.1 rfl)
  · exact then_eq (h.2 o rfl) (h'.2 o rfl) hk

theorem addIf_step {W : AWorld σ} {b : Bool} {set o : Ref} {f : Unit → AM σ β} {s : St σ} {R : Py β × St σ} {k : St σ → Prop}
    (hR : R = (addIf W b set o >>= f) s) (h : ∀ s', R = f () s' → k s') :
    AddIfThen W b set o R s k := by
  refine ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
  · exact then_step hR fun _ _ hR => h _ hR
  · exact h _ hR

theorem addIf_det {W : AWorld σ} {b : Bool} {set o : Ref} {s : St σ} {R R' : Py β × St σ} {k k' : St σ → Prop}
    (h : AddIfThen W b set o R s k) (h' : AddIfThen W b set o R' s k') (hk : ∀ s, k s → k' s → R = R') : R = R' := by
  cases b
  · exact hk _ (h.2 rfl) (h'.2 rfl)
  · exact then_eq (h.1 rfl) (h'.1 rfl) fun _ => hk

theorem impl_step {W : AWorld σ} {self : Ref} {f : Ref → AM σ β} {s : St σ} {R : Py β × St σ} {k : Ref → St σ → Prop}
    (hR : R = (getImpl W self >>= f) s) (h : ∀ v s', R = f v s' → k v s') : ImplThen W self R s k := by
  simp only [getImpl, bind_assoc'] at hR
  refine then_step hR fun impl s hR => ⟨fun hc => h _ _ ?_, fun hc => ?_⟩
  · rw [hR, bind_run]; simp only [needData, hc, ite_true]
  · rw [hR, bind_run]; simp only [needData, hc, Bool.false_eq_true, ite_false]

theorem impl_det {W : AWorld σ} {self : Ref} {s : St σ} {R R' : Py β × St σ} {k k' : Ref → St σ → Prop}
    (h : ImplThen W self R s k) (h' : ImplThen W self R' s k') (hk : ∀ v s, k v s → k' v s → R = R') : R = R' := by
  refine then_eq h h' fun impl s h h' => ?_
  cases hc : (s.2.data.lookup impl).isSome
  · exact (h.2 hc).trans (h'.2 hc).symm
  · exact hk _ _ (h.1 hc) (h'.1 hc)

theorem inSet_step {W : AWorld σ} {impl : Ref} {kind : Slot} {o : Ref} {f : Bool → AM σ β} {s : St σ} {R : Py β × St σ}
    {k : Bool → St σ → Prop} (hR : R = (inWeakSet W impl kind o >>= f) s) (h : ∀ v s', R = f v s' → k v s') :
    InSetThen W impl kind o R s k := by
  refine ⟨fun hm => h _ _ ?_, fun hm => ⟨fun s1 hw => ?_, fun e s1 hw => ⟨fun hc => h _ _ ?_, fun hc => ?_⟩⟩⟩
  · rw [hR, bind_run]; simp only [inWeakSet, hm, ite_true]
  · refine then_step (f := f) ?_ h
    rw [hR, bind_run, bind_run]; simp only [inWeakSet, hm, ite_false, hw]
  · rw [hR, bind_run]; simp only [inWeakSet, hm, ite_false, hw, hc, ite_true]
  · rw [hR, bind_run]; simp only [inWeakSet, hm, ite_false, hw, hc, Bool.false_eq_true]

theorem inSet_det {W : AWorld σ} {impl : Ref} {kind : Slot} {o : Ref} {s : St σ} {R R' : Py β × St σ}
    {k k' : Bool → St σ → Prop} (h : InSetThen W impl kind o R s k) (h' : InSetThen W impl kind o R' s k')
    (hk : ∀ v s, k v s → k' v s → R = R') : R = R' := by
  by_cases hm : s.2.members impl kind = []
  · exact hk _ _ (h.1 hm) (h'.1 hm)
  replace h := h.2 hm
  replace h' := h'.2 hm
  rcases hw : W.weakref o s with ⟨e | ⟨⟩, s1⟩
  · cases hc : W.isTypeErr e
    · exact ((h.2 e s1 hw).2 hc).trans ((h'.2 e s1 hw).2 hc).symm
    · exact hk _ _ ((h.2 e s1 hw).1 hc) ((h'.2 e s1 hw).1 hc)
  · exact then_eq (h.1 s1 hw) (h'.1 s1 hw) hk

theorem put_step {W : AWorld σ} {impl : Ref} {kind : Slot} {o : Ref} {f : Unit → AM σ β} {s : St σ} {R : Py β × St σ}
    {k : St σ → Prop} (hR : R = (addToWeakSet W impl kind o >>= f) s) (h : ∀ s', R = f () s' → k s') :
    PutThen W impl kind o R s k := by
  rw [bind_run] at hR
  simp only [addToWeakSet] at hR
  refine ⟨fun e s1 hw => ?_, fun _ s1 hw => ⟨fun e s2 hh => ?_, fun b s2 hh => ⟨fun hb => h _ ?_, fun hb => h _ ?_⟩⟩⟩
  · rw [hR, hw]
  · rw [hR, hw]; simp only [hh]
  · subst hb; rw [hR, hw]; simp only [hh]
  · subst hb; rw [hR, hw]; simp only [hh]

theorem put_det {W : AWorld σ} {impl : Ref} {kind : Slot} {o : Ref} {s : St σ} {R R' : Py β × St σ} {k k' : St σ → Prop}
    (h : PutThen W impl kind o R s k) (h' : PutThen W impl kind o R' s k') (hk : ∀ s, k s → k' s → R = R') : R = R' := by
  refine then_eq h h' fun _ s h h' => then_eq h h' fun b s h h' => ?_
  cases b
  · exact hk _ (h.2 rfl) (h'.2 rfl)
  · exact hk _ (h.1 rfl) (h'.1 rfl)

/-! ### `ABCMeta.__new__` -/

theorem own_step {W : AWorld σ} {abstracts : Ref} {f : Unit → AM σ β} {R : Py β × St σ} {k : St σ → Prop}
    (h : ∀ s', R = f () s' → k s') : ∀ (items : List Ref) (s : St σ), R = (ownLoop W abstracts items >>= f) s →
    OwnThen W abstracts R items s k
  | [], s, hR => h s hR
  | item :: items, s, hR => by
    simp only [ownLoop, bind_assoc'] at hR
    refine then_step hR fun it s hR => ⟨fun hl => ?_, fun key value hi => ?_⟩
    · rcases it with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
      · exact hR
      · exact hR
      · exact absurd rfl hl
      · exact hR
    · subst hi
      simp only [bind_assoc'] at hR
      exact abstract_step hR fun b s hR => addIf_step hR fun s hR => own_step h items s hR

theorem own_det {W : AWorld σ} {abstracts : Ref} {R R' : Py β × St σ} {k k' : St σ → Prop}
    (hk : ∀ s, k s → k' s → R = R') : ∀ (items : List Ref) (s : St σ), OwnThen W abstracts R items s k →
    OwnThen W abstracts R' items s k' → R = R'
  | [], s, h, h' => hk s h h'
  | item :: items, s, h, h' => by
    refine then_eq h h' fun it s h h' => ?_
    by_cases hl : it.length = 2
    · obtain ⟨a, b, rfl⟩ : ∃ a b, it = [a, b] := by
        rcases it with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
        · exact nomatch hl
        · exact nomatch hl
        · exact ⟨a, b, rfl⟩
        · simp at hl
      exact abstract_det (h.2 a b rfl) (h'.2 a b rfl) fun b s h h' => addIf_det h h' fun s h h' => own_det hk items s h h'
    · exact (h.1 hl).trans (h'.1 hl).symm

theorem names_step {W : AWorld σ} {self abstracts it : Ref} {f : Unit → AM σ β} {R : Py β × St σ} {k : St σ → Prop}
    (h : ∀ s', R = f () s' → k s') : ∀ (n : Nat) (s : St σ), R = (namesLoop W self abstracts it n >>= f) s →
    NamesThen W self abstracts it R n s k
  | 0, s, hR => hR
  | n + 1, s, hR => by
    simp only [namesLoop, bind_assoc'] at hR
    refine then_step hR fun key s hR => ⟨fun hc => ?_, fun name hc => ?_⟩ <;> subst hc
    · exact h s hR
    · simp only [bind_assoc'] at hR
      refine opt_step hR fun v s hR => ⟨fun hc => ?_, fun value hc => ?_⟩ <;> subst hc
      · exact names_step h n s hR
      · simp only [bind_assoc'] at hR
        exact abstract_step hR fun b s hR => addIf_step hR fun s hR => names_step h n s hR

theorem names_det {W : AWorld σ} {self abstracts it : Ref} {R R' : Py β × St σ} {k k' : St σ → Prop}
    (hk : ∀ s, k s → k' s → R = R') : ∀ (n : Nat) (s : St σ), NamesThen W self abstracts it R n s k →
    NamesThen W self abstracts it R' n s k' → R = R'
  | 0, s, h, h' => h.trans h'.symm
  | n + 1, s, h, h' => by
    refine then_eq h h' fun key s h h' => ?_
    rcases key with _ | name
    · exact hk s (h.1 rfl) (h'.1 rfl)
    · refine opt_det (h.2 name rfl) (h'.2 name rfl) fun v s h h' => ?_
      rcases v with _ | value
      · exact names_det hk n s (h.1 rfl) (h'.1 rfl)
      · exact abstract_det (h.2 value rfl) (h'.2 value rfl) fun b s h h' =>
          addIf_det h h' fun s h h' => names_det hk n s h h'

theorem bases_step {W : AWorld σ} {fuel : Nat} {self abstracts : Ref} {f : Unit → AM σ β} {R : Py β × St σ} {k : St σ → Prop}
    (h : ∀ s', R = f () s' → k s') : ∀ (l : List Ref) (s : St σ), R = (basesLoop W fuel self abstracts l >>= f) s →
    BasesThen W fuel self abstracts R l s k
  | [], s, hR => h s hR
  | base :: l, s, hR => by
    simp only [basesLoop, bind_assoc'] at hR
    refine opt_step hR fun v s hR => ⟨fun hc => ?_, fun names hc => ?_⟩ <;> subst hc
    · exact bases_step h l s hR
    · simp only [bind_assoc'] at hR
      exact then_step hR fun it s hR => names_step (fun s hR => bases_step h l s hR) fuel s hR

theorem bases_det {W : AWorld σ} {fuel : Nat} {self abstracts : Ref} {R R' : Py β × St σ} {k k' : St σ → Prop}
    (hk : ∀ s, k s → k' s → R = R') : ∀ (l : List Ref) (s : St σ), BasesThen W fuel self abstracts R l s k →
    BasesThen W fuel self abstracts R' l s k' → R = R'
  | [], s, h, h' => hk s h h'
  | base :: l, s, h, h' => by
    refine opt_det h h' fun v s h h' => ?_
    rcases v with _ | names
    · exact bases_det hk l s (h.1 rfl) (h'.1 rfl)
    · exact then_eq (h.2 names rfl) (h'.2 names rfl) fun it s h h' =>
        names_det (fun s h h' => bases_det hk l s h h') fuel s h h'

theorem compute_step {W : AWorld σ} {fuel : Nat} {self : Ref} {f : Unit → AM σ β} {s : St σ} {R : Py β × St σ}
    {k : St σ → Prop} (hR : R = (computeAbstract W fuel self >>= f) s) (h : ∀ s', R = f () s' → k s') :
    ComputeThen W fuel self R s k := by
  simp only [computeAbstract, bind_assoc'] at hR
  refine then_step hR fun abstracts s hR => then_step hR fun ns s hR => then_step hR fun items s hR =>
    own_step (fun s hR => then_step hR fun bases s hR => ⟨fun hc => ?_, fun l hc => ?_⟩) items s hR
  · rw [hc] at hR; exact hR
  · rw [hc] at hR
    simp only [bind_assoc'] at hR
    exact bases_step (fun s hR => then_step hR fun _ s hR => h s hR) l s hR

theorem compute_det {W : AWorld σ} {fuel : Nat} {self : Ref} {s : St σ} {R R' : Py β × St σ} {k k' : St σ → Prop}
    (h : ComputeThen W fuel self R s k) (h' : ComputeThen W fuel self R' s k') (hk : ∀ s, k s → k' s → R = R') : R = R' := by
  refine then_eq h h' fun abstracts s h h' => then_eq h h' fun ns s h h' => then_eq h h' fun items s h h' =>
    own_det (fun s h h' => then_eq h h' fun bases s h h' => ?_) items s h h'
  rcases hc : W.tupleItems bases with _ | l
  · exact (h.1 hc).trans (h'.1 hc).symm
  · exact bases_det (fun s h h' => then_eq h h' fun _ s => hk s) l s (h.2 l hc) (h'.2 l hc)

theorem collBits_both (v : Int) : collBits v = flagSeq + flagMap ↔ v / 32 % 2 = 1 ∧ v / 64 % 2 = 1 := by
  unfold collBits flagSeq flagMap
  split <;> split <;> simp_all

theorem tpflags_step {W : AWorld σ} {self : Ref} {f : Unit → AM σ β} {s : St σ} {R : Py β × St σ} {k : St σ → Prop}
    (hR : R = (takeTpflags W self >>= f) s) (h : ∀ s', R = f () s' → k s') : TpflagsThen W self R s k := by
  rw [bind_run] at hR
  simp only [takeTpflags] at hR
  rcases hp : W.popTpflags self s with ⟨o, s1⟩
  simp only [TpflagsThen, hp]
  rw [hp] at hR
  refine ⟨fun ho => ?_, fun g ho => ⟨fun hi => ?_, fun v hi => ⟨fun hv => ?_, fun hv => ⟨fun hb => ?_, fun hb => ?_⟩⟩⟩⟩ <;>
    subst ho
  · exact h _ hR
  · simp only [hi] at hR; exact h _ hR
  · have : v < -(2 ^ 63) ∨ 2 ^ 63 ≤ v := by omega
    simp only [hi, this, ite_true] at hR; exact hR
  · have : ¬ (v < -(2 ^ 63) ∨ 2 ^ 63 ≤ v) := by omega
    simp only [hi, this, ite_false, (collBits_both v).2 hb, ite_true] at hR; exact hR
  · have : ¬ (v < -(2 ^ 63) ∨ 2 ^ 63 ≤ v) := by omega
    simp only [hi, this, ite_false, mt (collBits_both v).1 hb] at hR; exact h _ hR

theorem tpflags_det {W : AWorld σ} {self : Ref} {s : St σ} {R R' : Py β × St σ} {k k' : St σ → Prop}
    (h : TpflagsThen W self R s k) (h' : TpflagsThen W self R' s k') (hk : ∀ s, k s → k' s → R = R') : R = R' := by
  rcases ho : (W.popTpflags self s).1 with _ | g
  · exact hk _ (h.1 ho) (h'.1 ho)
  replace h := h.2 g ho
  replace h' := h'.2 g ho
  rcases hi : W.exactInt g with _ | v
  · exact hk _ (h.1 hi) (h'.1 hi)
  replace h := h.2 v hi
  replace h' := h'.2 v hi
  by_cases hv : -(2 ^ 63) ≤ v ∧ v < 2 ^ 63
  · by_cases hb : v / 32 % 2 = 1 ∧ v / 64 % 2 = 1
    · exact ((h.2 hv).1 hb).trans ((h'.2 hv).1 hb).symm
    · exact hk _ ((h.2 hv).2 hb) ((h'.2 hv).2 hb)
  · exact (h.1 hv).trans (h'.1 hv).symm

theorem init_step {W : AWorld σ} {fuel : Nat} {self : Ref} {f : Unit → AM σ β} {s : St σ} {R : Py β × St σ} {k : St σ → Prop}
    (hR : R = (abcInit W fuel self >>= f) s) (h : ∀ s', R = f () s' → k s') : InitThen W fuel self R s k := by
  simp only [abcInit, bind_assoc'] at hR
  refine compute_step hR fun s hR => ?_
  rw [bind_run] at hR
  simp only [newAbcData] at hR
  refine then_step hR fun _ s hR => ⟨fun ht => tpflags_step (f := f) ?_ h, fun ht => h _ ?_⟩
  · rw [hR, bind_run, bind_run]; simp only [ifType, ht, ite_true]
  · rw [hR, bind_run]; simp only [ifType, ht, Bool.false_eq_true, ite_false]

theorem init_det {W : AWorld σ} {fuel : Nat} {self : Ref} {s : St σ} {R R' : Py β × St σ} {k k' : St σ → Prop}
    (h : InitThen W fuel self R s k) (h' : InitThen W fuel self R' s k') (hk : ∀ s, k s → k' s → R = R') : R = R' := by
  refine compute_det h h' fun s h h' => then_eq h h' fun _ s h h' => ?_
  cases ht : W.isType self s
  · exact hk _ (h.2 ht) (h'.2 ht)
  · exact tpflags_det (h.1 ht) (h'.1 ht) hk

theorem init_is : InitIs @cInit := by
  intro σ W fuel self s
  exact init_step (f := fun _ => pure W.none) rfl fun _ h => h

theorem init_unique {F : ∀ {σ : Type}, AWorld σ → Nat → Ref → AM σ Ref} (h : InitIs F) (W : AWorld σ) (fuel : Nat)
    (self : Ref) (s : St σ) : F W fuel self s = cInit W fuel self s :=
  init_det (h σ W fuel self s) (init_is σ W fuel self s) fun _ a b => a.trans b.symm

theorem new_is : NewIs @metaNew := by
  intro σ W A mcls name bases ns kw s
  exact then_step rfl fun _ _ hR => then_step hR fun _ _ hR => hR

theorem new_unique {F : ∀ {σ : Type}, AWorld σ → AbcFns σ → Ref → Ref → Ref → Ref → List (String × Ref) → AM σ Ref}
    (h : NewIs F) (W : AWorld σ) (A : AbcFns σ) (mcls name bases ns : Ref) (kw : List (String × Ref)) (s : St σ) :
    F W A mcls name bases ns kw s = metaNew W A mcls name bases ns kw s :=
  then_eq (h σ W A mcls name bases ns kw s) (new_is σ W A mcls name bases ns kw s) fun _ _ h h' =>
    then_eq h h' fun _ _ a b => a.trans b.symm

/-! ### `ABCMeta.register` -/

theorem copyFlags_step {W : AWorld σ} {fuel : Nat} {self subclass : Ref} {f : Unit → AM σ β} {s : St σ} {R : Py β × St σ}
    {k : St σ → Prop} (hR : R = (copyFlags W fuel self subclass >>= f) s) (h : ∀ s', R = f () s' → k s') :
    CopyFlagsThen W fuel self subclass R s k := by
  rw [bind_run] at hR
  simp only [copyFlags] at hR
  refine ⟨fun hc => h _ ?_, fun h1 h2 => ⟨fun hf => ?_, fun l hf => h _ ?_⟩⟩
  · have : ¬ (W.isType self s = true ∧ s.2.flagsOf self ≠ 0) := by
      rintro ⟨a, b⟩; rcases hc with hc | hc
      · rw [a] at hc; exact nomatch hc
      · exact b hc
    rw [hR, ite_eq_right this]
  · rw [hR, ite_eq_left ⟨h1, h2⟩, hf]
  · rw [hR, ite_eq_left ⟨h1, h2⟩, hf]

theorem copyFlags_det {W : AWorld σ} {fuel : Nat} {self subclass : Ref} {s : St σ} {R R' : Py β × St σ} {k k' : St σ → Prop}
    (h : CopyFlagsThen W fuel self subclass R s k) (h' : CopyFlagsThen W fuel self subclass R' s k')
    (hk : ∀ s, k s → k' s → R = R') : R = R' := by
  by_cases hc : W.isType self s = false ∨ s.2.flagsOf self = 0
  · exact hk _ (h.1 hc) (h'.1 hc)
  simp only [not_or, Bool.not_eq_false] at hc
  replace h := h.2 hc.1 hc.2
  replace h' := h'.2 hc.1 hc.2
  rcases hf : spreadFlags W.immutable (fun c => W.children c s) (s.2.flagsOf self) fuel subclass s.2.flags with _ | l
  · exact (h.1 hf).trans (h'.1 hf).symm
  · exact hk _ (h.2 l hf) (h'.2 l hf)

theorem register_is : RegisterIs @abcRegister := by
  intro σ W fuel self subclass s
  dsimp only
  generalize hR : abcRegister W fuel self subclass s = R
  replace hR := hR.symm
  simp only [abcRegister] at hR
  rw [look_bind] at hR
  refine ⟨fun ht => ?_, fun ht => ?_⟩ <;> rw [ht] at hR
  · exact hR
  simp only [Bool.true_eq_false, ite_false] at hR
  refine then_step hR fun b s hR => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
  · exact hR
  simp only [Bool.false_eq_true, ite_false] at hR
  refine then_step hR fun b s hR => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
  · exact hR
  simp only [Bool.false_eq_true, ite_false] at hR
  exact impl_step hR fun impl s hR => put_step hR fun s hR => copyFlags_step hR fun s hR => hR

theorem register_unique {F : ∀ {σ : Type}, AWorld σ → Nat → Ref → Ref → AM σ Ref} (h : RegisterIs F) (W : AWorld σ)
    (fuel : Nat) (self subclass : Ref) (s : St σ) : F W fuel self subclass s = abcRegister W fuel self subclass s := by
  have h := h σ W fuel self subclass s
  have h' := register_is σ W fuel self subclass s
  cases ht : W.isType subclass s
  · exact (h.1 ht).trans (h'.1 ht).symm
  refine then_eq (h.2 ht) (h'.2 ht) fun b s h h' => ?_
  cases b
  · refine then_eq (h.2 rfl) (h'.2 rfl) fun b s h h' => ?_
    cases b
    · exact impl_det (h.2 rfl) (h'.2 rfl) fun impl s h h' => put_det h h' fun s h h' => copyFlags_det h h' fun s h h' =>
        h.trans h'.symm
    · exact (h.1 rfl).trans (h'.1 rfl).symm
  · exact (h.1 rfl).trans (h'.1 rfl).symm

/-! ### `ABCMeta.__instancecheck__` -/

theorem method_last {W : AWorld σ} {o : Ref} {name : String} {args : List Ref} {s : St σ} {R : Py Ref × St σ}
    (hR : R = callMethod W o name args s) : MethodThen W o name args R s fun r s => R = (.ok r, s) :=
  method_step (f := pure) (by rw [bind_pure']; exact hR) fun _ _ h => h

theorem instancecheck_is : InstancecheckIs @abcInstancecheck := by
  intro σ W self inst s
  dsimp only
  generalize hR : abcInstancecheck W self inst s = R
  replace hR := hR.symm
  simp only [abcInstancecheck] at hR
  refine impl_step hR fun impl s hR => opt_step hR fun c s hR => ?_
  rw [look_bind] at hR
  refine inSet_step hR fun b s hR => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
  · exact hR
  simp only [Bool.false_eq_true, ite_false] at hR
  rw [look_bind] at hR
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · simp only [ht, ite_true] at hR
    rw [look_bind] at hR
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · simp only [hv, decide_false, Bool.false_eq_true, ite_false, pure_bind'] at hR
      exact method_last hR
    · simp only [hv, decide_true, ite_true] at hR
      refine inSet_step hR fun b s hR => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
      · exact hR
      · exact method_last hR
  · simp only [ht, ite_false] at hR
    refine method_step hR fun r s hR => then_step hR fun b s hR => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
    · exact hR
    · exact method_last hR

theorem instancecheck_unique {F : ∀ {σ : Type}, AWorld σ → Ref → Ref → AM σ Ref} (h : InstancecheckIs F) (W : AWorld σ)
    (self inst : Ref) (s : St σ) : F W self inst s = abcInstancecheck W self inst s := by
  refine impl_det (h σ W self inst s) (instancecheck_is σ W self inst s) fun impl s h h' => opt_det h h' fun c s1 h h' =>
    inSet_det h h' fun b s h h' => ?_
  cases b
  · replace h := h.2 rfl
    replace h' := h'.2 rfl
    have last : ∀ {c : Ref} {s : St σ} {R R' : Py Ref × St σ},
        MethodThen W self "__subclasscheck__" [c] R s (fun r s => R = (.ok r, s)) →
        MethodThen W self "__subclasscheck__" [c] R' s (fun r s => R' = (.ok r, s)) → R = R' :=
      fun h h' => method_det h h' fun _ _ a b => a.trans b.symm
    by_cases ht : W.typeOf inst s = c.getD (W.typeOf inst s1)
    · replace h := h.1 ht
      replace h' := h'.1 ht
      by_cases hv : (s.2.dataOf impl).version = s.2.counter
      · refine inSet_det (h.2 hv) (h'.2 hv) fun b s h h' => ?_
        cases b
        · exact last (h.2 rfl) (h'.2 rfl)
        · exact (h.1 rfl).trans (h'.1 rfl).symm
      · exact last (h.1 hv) (h'.1 hv)
    · refine method_det (h.2 ht) (h'.2 ht) fun r s h h' => then_eq h h' fun b s h h' => ?_
      cases b
      · exact last (h.2 rfl) (h'.2 rfl)
      · exact (h.1 rfl).trans (h'.1 rfl).symm
  · exact (h.1 rfl).trans (h'.1 rfl).symm

/-! ### `ABCMeta.__subclasscheck__` -/

theorem registry_step {W : AWorld σ} {impl subclass : Ref} {f : Bool → AM σ β} {R : Py β × St σ} {k : Bool → St σ → Prop}
    (h : ∀ b s', R = f b s' → k b s') : ∀ (l : List Ref) (s : St σ), R = (registryLoop W impl subclass l >>= f) s →
    RegistryThen W impl subclass R l s k
  | [], s, hR => h _ s hR
  | c :: l, s, hR => by
    simp only [registryLoop, bind_assoc'] at hR
    rw [look_bind] at hR
    refine ⟨fun ha => ?_, fun ha => ?_⟩ <;> rw [ha] at hR
    · exact registry_step h l s hR
    simp only [ite_true, bind_assoc'] at hR
    refine then_step hR fun b s hR => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
    · simp only [ite_true, bind_assoc'] at hR
      exact put_step hR fun s hR => h _ s hR
    · exact registry_step h l s hR

theorem registry_det {W : AWorld σ} {impl subclass : Ref} {R R' : Py β × St σ} {k k' : Bool → St σ → Prop}
    (hk : ∀ b s, k b s → k' b s → R = R') : ∀ (l : List Ref) (s : St σ), RegistryThen W impl subclass R l s k →
    RegistryThen W impl subclass R' l s k' → R = R'
  | [], s, h, h' => hk _ s h h'
  | c :: l, s, h, h' => by
    cases ha : W.alive c s
    · exact registry_det hk l s (h.1 ha) (h'.1 ha)
    refine then_eq (h.2 ha) (h'.2 ha) fun b s h h' => ?_
    cases b
    · exact registry_det hk l s (h.2 rfl) (h'.2 rfl)
    · exact put_det (h.1 rfl) (h'.1 rfl) fun s => hk _ s

theorem subclasses_step {W : AWorld σ} {impl subclass l : Ref} {f : Bool → AM σ β} {R : Py β × St σ}
    {k : Bool → St σ → Prop} (h : ∀ b s', R = f b s' → k b s') : ∀ (n i : Nat) (s : St σ),
    R = (subclassesLoop W impl subclass l n i >>= f) s → SubclassesThen W impl subclass l R n i s k
  | 0, _, s, hR => hR
  | n + 1, i, s, hR => by
    simp only [subclassesLoop, bind_assoc'] at hR
    rw [look_bind] at hR
    refine ⟨fun hc => ?_, fun c hc => ?_⟩ <;> rw [hc] at hR
    · exact h _ s hR
    simp only [bind_assoc'] at hR
    refine then_step hR fun b s hR => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
    · simp only [ite_true, bind_assoc'] at hR
      exact put_step hR fun s hR => h _ s hR
    · exact subclasses_step h n (i + 1) s hR

theorem subclasses_det {W : AWorld σ} {impl subclass l : Ref} {R R' : Py β × St σ} {k k' : Bool → St σ → Prop}
    (hk : ∀ b s, k b s → k' b s → R = R') : ∀ (n i : Nat) (s : St σ), SubclassesThen W impl subclass l R n i s k →
    SubclassesThen W impl subclass l R' n i s k' → R = R'
  | 0, _, s, h, h' => h.trans h'.symm
  | n + 1, i, s, h, h' => by
    rcases hc : W.listItem l i s with _ | c
    · exact hk _ s (h.1 hc) (h'.1 hc)
    refine then_eq (h.2 c hc) (h'.2 c hc) fun b s h h' => ?_
    cases b
    · exact subclasses_det hk n (i + 1) s (h.2 rfl) (h'.2 rfl)
    · exact put_det (h.1 rfl) (h'.1 rfl) fun s => hk _ s

theorem hook_step {W : AWorld σ} {fuel : Nat} {impl self subclass : Ref} {s : St σ} {R : Py Bool × St σ}
    (hR : R = afterCaches W fuel impl self subclass s) : HookThen W fuel impl self subclass R s := by
  simp only [afterCaches] at hR
  refine method_step hR fun ok s hR => ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩
  · simp only [h1, ite_true] at hR
    exact put_step hR fun _ hR => hR
  · simp only [h1, ite_false, h2, ite_true] at hR
    rw [ite_eq_right (by rw [← h2]; exact h1)] at hR
    exact put_step hR fun _ hR => hR
  · simp only [h1, h2, h3, ite_false, ne_eq, not_false_eq_true, ite_true] at hR
    exact hR
  · simp only [h1, h2, h3, ite_false, ne_eq, not_true_eq_false] at hR
    rw [ite_eq_right (by rw [← h3]; exact h1), ite_eq_right (by rw [← h3]; exact h2), look_bind] at hR
    refine ⟨fun hb => ?_, fun hb => ?_⟩ <;> rw [hb] at hR
    · exact put_step hR fun _ hR => hR
    simp only [Bool.false_eq_true, ite_false, checkRegistry, bind_assoc'] at hR
    refine inSet_step hR fun b s hR => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
    · exact hR
    simp only [Bool.false_eq_true, ite_false, bind_assoc'] at hR
    rw [look_bind] at hR
    refine registry_step (fun b s hR => ⟨fun hb => ?_, fun hb => ?_⟩) _ s hR <;> subst hb
    · exact hR
    simp only [Bool.false_eq_true, ite_false] at hR
    refine method_step hR fun l s hR => ⟨fun hl => ?_, fun hl => ?_⟩
    · simp only [hl, ite_true] at hR; exact hR
    simp only [hl, Bool.true_eq_false, ite_false] at hR
    refine subclasses_step (fun b s hR => ⟨fun hb => ?_, fun hb => ?_⟩) _ _ s hR <;> subst hb
    · exact hR
    · exact put_step hR fun _ hR => hR

theorem hook_det {W : AWorld σ} {fuel : Nat} {impl self subclass : Ref} {s : St σ} {R R' : Py Bool × St σ}
    (h : HookThen W fuel impl self subclass R s) (h' : HookThen W fuel impl self subclass R' s) : R = R' := by
  have put : ∀ {kind : Slot} {b : Bool} {s : St σ}, PutThen W impl kind subclass R s (fun s => R = (.ok b, s)) →
      PutThen W impl kind subclass R' s (fun s => R' = (.ok b, s)) → R = R' :=
    fun h h' => put_det h h' fun _ a b => a.trans b.symm
  refine method_det h h' fun ok s h h' => ?_
  by_cases h1 : ok = W.bool true
  · exact put (h.1 h1) (h'.1 h1)
  by_cases h2 : ok = W.bool false
  · exact put (h.2.1 h1 h2) (h'.2.1 h1 h2)
  by_cases h3 : ok = W.notImplemented
  · replace h := h.2.2.2 h1 h2 h3
    replace h' := h'.2.2.2 h1 h2 h3
    cases hb : W.isSubtype subclass self s
    · refine inSet_det (h.2 hb) (h'.2 hb) fun b s h h' => ?_
      cases b
      · refine registry_det (fun b s h h' => ?_) _ s (h.2 rfl) (h'.2 rfl)
        cases b
        · refine method_det (h.2 rfl) (h'.2 rfl) fun l s h h' => ?_
          cases hl : W.isList l
          · exact (h.1 hl).trans (h'.1 hl).symm
          · refine subclasses_det (fun b s h h' => ?_) _ _ s (h.2 hl) (h'.2 hl)
            cases b
            · exact put (h.2 rfl) (h'.2 rfl)
            · exact (h.1 rfl).trans (h'.1 rfl).symm
        · exact (h.1 rfl).trans (h'.1 rfl).symm
      · exact (h.1 rfl).trans (h'.1 rfl).symm
    · exact put (h.1 hb) (h'.1 hb)
  · exact (h.2.2.1 h1 h2 h3).trans (h'.2.2.1 h1 h2 h3).symm

theorem subclasscheck_is : SubclasscheckIs @abcSubclasscheck := by
  intro σ W fuel self subclass s
  dsimp only
  generalize hR : abcSubclasscheck W fuel self subclass s = R
  replace hR := hR.symm
  simp only [abcSubclasscheck] at hR
  rw [look_bind] at hR
  refine ⟨fun ht => ?_, fun ht => ?_⟩ <;> rw [ht] at hR
  · exact hR
  simp only [Bool.true_eq_false, ite_false] at hR
  refine impl_step hR fun impl s hR => inSet_step hR fun b s hR => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
  · exact hR
  simp only [Bool.false_eq_true, ite_false] at hR
  rw [look_bind] at hR
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · simp only [hv, decide_true, ite_true] at hR
    rw [change_bind] at hR
    exact hook_step hR
  · simp only [hv, decide_false, Bool.false_eq_true, ite_false] at hR
    refine inSet_step hR fun b s hR => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
    · exact hR
    · exact hook_step hR

theorem subclasscheck_unique {F : ∀ {σ : Type}, AWorld σ → Nat → Ref → Ref → AM σ Bool} (h : SubclasscheckIs F)
    (W : AWorld σ) (fuel : Nat) (self subclass : Ref) (s : St σ) :
    F W fuel self subclass s = abcSubclasscheck W fuel self subclass s := by
  have h := h σ W fuel self subclass s
  have h' := subclasscheck_is σ W fuel self subclass s
  cases ht : W.isType subclass s
  · exact (h.1 ht).trans (h'.1 ht).symm
  refine impl_det (h.2 ht) (h'.2 ht) fun impl s h h' => inSet_det h h' fun b s h h' => ?_
  cases b
  · replace h := h.2 rfl
    replace h' := h'.2 rfl
    by_cases hv : (s.2.dataOf impl).version < s.2.counter
    · exact hook_det (h.1 hv) (h'.1 hv)
    · refine inSet_det (h.2 hv) (h'.2 hv) fun b s h h' => ?_
      cases b
      · exact hook_det (h.2 rfl) (h'.2 rfl)
      · exact (h.1 rfl).trans (h'.1 rfl).symm
  · exact (h.1 rfl).trans (h'.1 rfl).symm

/-! ### `ABCMeta._dump_registry` -/

theorem print_step {W : AWorld σ} {file : Ref} {text : List Piece} {f : Unit → AM σ β} {s : St σ} {R : Py β × St σ}
    {k : St σ → Prop} (hR : R = (printTo W file text >>= f) s) (h : ∀ s', R = f () s' → k s') :
    PrintThen W file text R s k := by
  simp only [printTo, bind_assoc'] at hR
  exact then_step hR fun _ s hR => h s hR

theorem line_step {W : AWorld σ} {file : Ref} {label : String} {x : Ref} {f : Unit → AM σ β} {s : St σ} {R : Py β × St σ}
    {k : St σ → Prop} (hR : R = (printRepr W file label x >>= f) s) (h : ∀ s', R = f () s' → k s') :
    LineThen W file label x R s k := by
  simp only [printRepr, bind_assoc'] at hR
  exact then_step hR fun _ _ hR => then_step hR fun _ _ hR => print_step hR h

theorem line_det {W : AWorld σ} {file : Ref} {label : String} {x : Ref} {s : St σ} {R R' : Py β × St σ} {k k' : St σ → Prop}
    (h : LineThen W file label x R s k) (h' : LineThen W file label x R' s k') (hk : ∀ s, k s → k' s → R = R') : R = R' :=
  then_eq h h' fun _ _ h h' => then_eq h h' fun _ _ h h' => then_eq h h' fun _ => hk

theorem dump_is : DumpIs @dumpRegistry := by
  intro σ W A cls file s
  exact then_step rfl fun _ _ hR => then_step hR fun _ _ hR => then_step hR fun _ _ hR => then_step hR fun _ _ hR =>
    print_step hR fun _ hR => then_step hR fun _ _ hR => then_step hR fun _ _ hR => print_step hR fun _ hR =>
    then_step hR fun _ _ hR => then_step hR fun _ _ hR => line_step hR fun _ hR => line_step hR fun _ hR =>
    line_step hR fun _ hR => line_step hR fun _ hR => hR

theorem dump_unique {F : ∀ {σ : Type}, AWorld σ → AbcFns σ → Ref → Ref → AM σ Ref} (h : DumpIs F) (W : AWorld σ)
    (A : AbcFns σ) (cls file : Ref) (s : St σ) : F W A cls file s = dumpRegistry W A cls file s :=
  then_eq (h σ W A cls file s) (dump_is σ W A cls file s) fun _ _ h h' => then_eq h h' fun _ _ h h' =>
    then_eq h h' fun _ _ h h' => then_eq h h' fun _ _ h h' => then_eq h h' fun _ _ h h' => then_eq h h' fun _ _ h h' =>
    then_eq h h' fun _ _ h h' => then_eq h h' fun _ _ h h' => then_eq h h' fun _ _ h h' => then_eq h h' fun _ _ h h' =>
    line_det h h' fun _ h h' => line_det h h' fun _ h h' => line_det h h' fun _ h h' => line_det h h' fun _ a b =>
    a.trans b.symm

theorem getDump_is : GetDumpIs @cGetDump := by
  intro σ W self s
  exact impl_step rfl fun _ _ h => h

theorem getDump_unique {F : ∀ {σ : Type}, AWorld σ → Ref → AM σ Ref} (h : GetDumpIs F) (W : AWorld σ) (self : Ref)
    (s : St σ) : F W self s = cGetDump W self s :=
  impl_det (h σ W self s) (getDump_is σ W self s) fun _ _ a b => a.trans b.symm

/-! ### `update_abstractmethods` -/

theorem updNames_step {W : AWorld σ} {cls abstracts it : Ref} {f : Unit → AM σ β} {R : Py β × St σ} {k : St σ → Prop}
    (h : ∀ s', R = f () s' → k s') : ∀ (n : Nat) (s : St σ), R = (updNames W cls abstracts it n >>= f) s →
    UpdNamesThen W cls abstracts it R n s k
  | 0, s, hR => hR
  | n + 1, s, hR => by
    simp only [updNames, bind_assoc'] at hR
    refine then_step hR fun key s hR => ⟨fun hc => ?_, fun name hc => ?_⟩ <;> subst hc
    · exact h s hR
    · simp only [bind_assoc'] at hR
      exact opt_step hR fun v s hR => abstract_step hR fun b s hR => addIf_step hR fun s hR => updNames_step h n s hR

theorem updNames_det {W : AWorld σ} {cls abstracts it : Ref} {R R' : Py β × St σ} {k k' : St σ → Prop}
    (hk : ∀ s, k s → k' s → R = R') : ∀ (n : Nat) (s : St σ), UpdNamesThen W cls abstracts it R n s k →
    UpdNamesThen W cls abstracts it R' n s k' → R = R'
  | 0, s, h, h' => h.trans h'.symm
  | n + 1, s, h, h' => by
    refine then_eq h h' fun key s h h' => ?_
    rcases key with _ | name
    · exact hk s (h.1 rfl) (h'.1 rfl)
    · exact opt_det (h.2 name rfl) (h'.2 name rfl) fun v s h h' => abstract_det h h' fun b s h h' => addIf_det h h'
        fun s h h' => updNames_det hk n s h h'

theorem updBases_step {W : AWorld σ} {fuel : Nat} {cls abstracts it : Ref} {f : Unit → AM σ β} {R : Py β × St σ}
    {k : St σ → Prop} (h : ∀ s', R = f () s' → k s') : ∀ (n : Nat) (s : St σ),
    R = (updBases W fuel cls abstracts it n >>= f) s → UpdBasesThen W fuel cls abstracts it R n s k
  | 0, s, hR => hR
  | n + 1, s, hR => by
    simp only [updBases, bind_assoc'] at hR
    refine then_step hR fun base s hR => ⟨fun hc => ?_, fun scls hc => ?_⟩ <;> subst hc
    · exact h s hR
    · simp only [bind_assoc'] at hR
      refine opt_step hR fun v s hR => ⟨fun hc => ?_, fun names hc => ?_⟩ <;> subst hc
      · exact updBases_step h n s hR
      · simp only [bind_assoc'] at hR
        exact then_step hR fun it s hR => updNames_step (fun s hR => updBases_step h n s hR) fuel s hR

theorem updBases_det {W : AWorld σ} {fuel : Nat} {cls abstracts it : Ref} {R R' : Py β × St σ} {k k' : St σ → Prop}
    (hk : ∀ s, k s → k' s → R = R') : ∀ (n : Nat) (s : St σ), UpdBasesThen W fuel cls abstracts it R n s k →
    UpdBasesThen W fuel cls abstracts it R' n s k' → R = R'
  | 0, s, h, h' => h.trans h'.symm
  | n + 1, s, h, h' => by
    refine then_eq h h' fun base s h h' => ?_
    rcases base with _ | scls
    · exact hk s (h.1 rfl) (h'.1 rfl)
    · refine opt_det (h.2 scls rfl) (h'.2 scls rfl) fun v s h h' => ?_
      rcases v with _ | names
      · exact updBases_det hk n s (h.1 rfl) (h'.1 rfl)
      · exact then_eq (h.2 names rfl) (h'.2 names rfl) fun it s h h' =>
          updNames_det (fun s h h' => updBases_det hk n s h h') fuel s h h'

theorem updOwn_step {W : AWorld σ} {abstracts it : Ref} {f : Unit → AM σ β} {R : Py β × St σ} {k : St σ → Prop}
    (h : ∀ s', R = f () s' → k s') : ∀ (n : Nat) (s : St σ), R = (updOwn W abstracts it n >>= f) s →
    UpdOwnThen W abstracts it R n s k
  | 0, s, hR => hR
  | n + 1, s, hR => by
    simp only [updOwn, bind_assoc'] at hR
    refine then_step hR fun item s hR => ⟨fun hc => ?_, fun i hc => ?_⟩ <;> subst hc
    · exact h s hR
    · simp only [bind_assoc'] at hR
      exact then_step hR fun p s hR => abstract_step hR fun b s hR => addIf_step hR fun s hR => updOwn_step h n s hR

theorem updOwn_det {W : AWorld σ} {abstracts it : Ref} {R R' : Py β × St σ} {k k' : St σ → Prop}
    (hk : ∀ s, k s → k' s → R = R') : ∀ (n : Nat) (s : St σ), UpdOwnThen W abstracts it R n s k →
    UpdOwnThen W abstracts it R' n s k' → R = R'
  | 0, s, h, h' => h.trans h'.symm
  | n + 1, s, h, h' => by
    refine then_eq h h' fun item s h h' => ?_
    rcases item with _ | i
    · exact hk s (h.1 rfl) (h'.1 rfl)
    · exact then_eq (h.2 i rfl) (h'.2 i rfl) fun p s h h' => abstract_det h h' fun b s h h' => addIf_det h h'
        fun s h h' => updOwn_det hk n s h h'

theorem update_is : UpdateIs @updateAbstractmethods := by
  intro σ W fuel cls s
  dsimp only
  generalize hR : updateAbstractmethods W fuel cls s = R
  replace hR := hR.symm
  simp only [updateAbstractmethods] at hR
  refine opt_step hR fun old s hR => ⟨fun hc => ?_, fun hc => ?_⟩
  · subst hc; exact hR
  obtain ⟨o, rfl⟩ := Option.ne_none_iff_exists'.1 hc
  exact then_step hR fun _ _ hR => then_step hR fun _ _ hR => then_step hR fun _ _ hR =>
    updBases_step (fun _ hR => then_step hR fun _ _ hR => method_step hR fun _ _ hR => then_step hR fun _ _ hR =>
      updOwn_step (fun _ hR => then_step hR fun _ _ hR => then_step hR fun _ _ hR => hR) _ _ hR) _ _ hR

theorem update_unique {F : ∀ {σ : Type}, AWorld σ → Nat → Ref → AM σ Ref} (h : UpdateIs F) (W : AWorld σ) (fuel : Nat)
    (cls : Ref) (s : St σ) : F W fuel cls s = updateAbstractmethods W fuel cls s := by
  refine opt_det (h σ W fuel cls s) (update_is σ W fuel cls s) fun old s h h' => ?_
  by_cases hc : old = none
  · exact (h.1 hc).trans (h'.1 hc).symm
  · exact then_eq (h.2 hc) (h'.2 hc) fun _ _ h h' => then_eq h h' fun _ _ h h' => then_eq h h' fun _ _ h h' =>
      updBases_det (fun _ h h' => then_eq h h' fun _ _ h h' => method_det h h' fun _ _ h h' => then_eq h h' fun _ _ h h' =>
        updOwn_det (fun _ h h' => then_eq h h' fun _ _ h h' => then_eq h h' fun _ _ a b => a.trans b.symm) _ _ h h')
        _ _ h h'

end

end PyLean.CoreLibs.Operator.AbcObj
