import PyLean.Ipaddress.CollapseMerge
import PyLean.Ipaddress.ListSortProps

/-!
`_collapse_addresses_internal` (Lib/ipaddress.py:252-298) and `collapse_addresses` (:301-352) end to
end on objects of one version without scope ids: both yield the canonical cover of the union of
their arguments, and that cover is unique (`canonCover_unique`).
-/

namespace PyLean.Ipaddress

open PyLean SubnetsAux

/-! ## `_collapse_addresses_internal` -/

/-- What `CollapseCover` says of the networks `out` yielded for the integers `U`: valid, unscoped,
of width `bits`, ascending and disjoint, covering exactly `U`, none whose parent block is wholly
covered. -/
def CanonOut (bits : Nat) (out : List Net) (U : Nat → Prop) : Prop :=
  (∀ n ∈ out, n.bits = bits ∧ n.Valid ∧ n.scope = none) ∧
  out.Pairwise (fun m n => m.addr + 2 ^ (bits - m.prefixlen) ≤ n.addr) ∧
  (∀ a, (∃ n ∈ out, covOp (.net n) a) ↔ U a) ∧
  (∀ n ∈ out, 0 < n.prefixlen →
    ¬ ∀ a, covOp (.net ⟨bits, n.addr / 2 ^ (bits - n.prefixlen + 1) * 2 ^ (bits - n.prefixlen + 1),
      n.prefixlen - 1, none⟩) a → ∃ m ∈ out, covOp (.net m) a)

theorem pairwise_pair {α : Type} {R : α → α → Prop} :
    ∀ (l : List α), l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b ∨ R b a := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x xs ih =>
    intro hp a ha b hb hab
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact Or.inl (hp.1 b hb')
    · exact Or.inr (hp.1 a ha')
    · exact ih hp.2 a ha' b hb' hab

/-- The maximality clause, from the dyadic argument (`no_small_cover`). -/
theorem maximal_of (bits : Nat) (out : List Net) (hg : ∀ n ∈ out, NGood bits n)
    (hsib : ∀ m ∈ out, ∀ m' ∈ out, clKey m = clKey m' → m = m')
    (hbef : out.Pairwise Before) (n : Net) (hn : n ∈ out) (hp : 0 < n.prefixlen) :
    ¬ ∀ a, covOp (.net ⟨bits, n.addr / 2 ^ (bits - n.prefixlen + 1) * 2 ^ (bits - n.prefixlen + 1),
      n.prefixlen - 1, none⟩) a → ∃ m ∈ out, covOp (.net m) a := by
  intro hcov
  obtain ⟨hnb, hnv, -⟩ := hg n hn
  have hpk : pk n = bits - n.prefixlen := by unfold pk; rw [hnb]
  generalize hk : bits - n.prefixlen = k at hcov hpk
  have hk1 : bits - (n.prefixlen - 1) = k + 1 := by have := hnv.1; rw [hnb] at this; omega
  generalize hb : n.addr / 2 ^ (k + 1) * 2 ^ (k + 1) = b at hcov
  have hbm : b % 2 ^ (k + 1) = 0 := by rw [← hb]; exact pos_pow_mod _ _
  obtain ⟨hle, hlt⟩ := align_down n.addr (k + 1)
  rw [hb] at hle hlt
  have hnm : n.addr % 2 ^ k = 0 := by rw [← hpk]; exact hnv.2.2
  have hin := (aligned_contains hbm hnm (Nat.le_succ k) hle hlt (Nat.le_refl _)
    (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))).2
  apply no_small_cover out hsib (fun m hm => (hg m hm).2.1) bits (fun m hm => (hg m hm).1) (k + 1) b hbm
  · intro a h1 h2
    have := hcov a (by
      show b ≤ a ∧ a < b + 2 ^ (bits - (n.prefixlen - 1))
      rw [hk1]; exact ⟨h1, h2⟩)
    exact this
  · intro m hm ⟨a, ⟨hm1, hm2⟩, h1, h2⟩
    rcases Nat.lt_or_ge (pk m) (k + 1) with h | h
    · exact h
    · exfalso
      change a < m.addr + 2 ^ pk m at hm2
      have hmm : m.addr % 2 ^ pk m = 0 := (hg m hm).2.1.2.2
      obtain ⟨c1, c2⟩ := aligned_contains hmm hbm h hm1 hm2 h1 h2
      have hne : m ≠ n := by intro e; subst e; omega
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      rcases pairwise_pair out hbef m hm n hn hne with e | e
      · unfold Before at e; omega
      · unfold Before at e; rw [hpk] at e; omega

/-- `_collapse_addresses_internal(nets)` drained, for valid networks of width `bits` without scope
ids, given in any order with any repetitions: it yields the canonical cover of their union. -/
theorem internal_cover (bits : Nat) (hbv : IsVersion bits) (nets : List Net)
    (hn : ∀ n ∈ nets, NGood bits n) :
    ∃ out, collapseInternal (.iter (nets.map .net) none) = (out, none) ∧
      CanonOut bits out (fun a => ∃ n ∈ nets, covOp (.net n) a) := by
  have hst : ∀ o ∈ (nets.map Operand.net).reverse, ∃ n, o = .net n ∧ NGood bits n := by
    intro o ho
    rw [List.mem_reverse, List.mem_map] at ho
    obtain ⟨n, hn', rfl⟩ := ho
    exact ⟨n, rfl, hn n hn'⟩
  obtain ⟨d, hd, hdinv, hdcov⟩ := mergeLoop_ok bits hbv (2 * (nets.map Operand.net).length + 1)
    (nets.map Operand.net).reverse [] hst ⟨by simp, by simp⟩ (by simp)
  simp only [collapseInternal, hd]
  have hvs : ∀ v ∈ d.map (·.2), NGood bits v := by
    intro v hv; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv; exact (hdinv.1 e he).1
  have hkeys : ∀ e ∈ d, ∀ e' ∈ d, clKey e.2 = clKey e'.2 → e = e' := by
    intro e he e' he' hk
    apply nodup_map_inj (·.1) d hdinv.2 e he e' he'
    show e.1 = e'.1
    rw [(hdinv.1 e he).2, (hdinv.1 e' he').2, hk]
  have hnd : (d.map (·.2)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    have hp := hdinv.2
    unfold List.Nodup at hp
    rw [List.pairwise_map] at hp
    exact hp.imp_of_mem fun {a b} ha hb h e => h (congrArg Prod.fst (hkeys a ha b hb (by rw [e])))
  rw [listSort_eq netLtPy netLt (NGood bits) (fun a b ha hb => netLtPy_good bits hbv a b ha hb)
    (netLt_strict bits) (netLt_irrefl bits) _ hvs hnd]
  refine ⟨_, rfl, ?_⟩
  have hL : ∀ x ∈ isortB netLt (d.map (·.2)), NGood bits x := fun x hx =>
    hvs x ((mem_isortB _ _ _).mp hx)
  have hp := isortB_pairwise netLt (NGood bits) (netLt_strict bits) _ hvs hnd
  obtain ⟨s1, s2, s3⟩ := skipLoop_none bits _ hL hp
  generalize skipLoop none (isortB netLt (d.map (·.2))) = out at s1 s2 s3
  have hout : ∀ n ∈ out, NGood bits n := fun n h => hL n (s1 n h)
  have hsib : ∀ m ∈ out, ∀ m' ∈ out, clKey m = clKey m' → m = m' := by
    intro m hm m' hm' hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((mem_isortB _ _ _).mp (s1 m hm))
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp ((mem_isortB _ _ _).mp (s1 m' hm'))
    rw [hkeys e he e' he' hk]
  refine ⟨fun n h => hout n h, ?_, fun a => ?_, fun n h hp => maximal_of bits out hout hsib s3 n h hp⟩
  · exact s3.imp_of_mem fun {m n} hm _ h => by
      unfold Before pk at h; rw [(hout m hm).1] at h; exact h
  · change (∃ n ∈ out, n.covers a) ↔ ∃ n ∈ nets, n.covers a
    rw [← s2]
    constructor
    · rintro ⟨x, hx, hc⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((mem_isortB _ _ _).mp hx)
      rcases (hdcov a).mp ⟨e, he, hc⟩ with ⟨n, hn', hc'⟩ | ⟨e, he, -⟩
      · obtain ⟨m, hm, e⟩ := List.mem_map.mp (List.mem_reverse.mp hn')
        cases e; exact ⟨_, hm, hc'⟩
      · simp at he
    · rintro ⟨n, hn', hc⟩
      obtain ⟨e, he, hc'⟩ := (hdcov a).mpr (Or.inl ⟨n, by simp [hn'], hc⟩)
      exact ⟨e.2, (mem_isortB _ _ _).mpr (List.mem_map.mpr ⟨e, he, rfl⟩), hc'⟩

/-! ## The front of `collapse_addresses` -/

/-- The integers `ips` and `nets` cover. -/
def SplitCov (ips : List Operand) (nets : List Net) (a : Nat) : Prop :=
  (∃ o ∈ ips, o.ip = a) ∨ ∃ n ∈ nets, n.covers a

/-- An argument `collapse_addresses` takes here: an address, interface or network of width `bits`
without a scope id, as the constructors build it. -/
def ItemOk (bits : Nat) (o : Operand) : Prop :=
  OpWf o ∧ o.isOther = false ∧ o.bits = bits ∧ opScope o = none

theorem splitStep_ok (bits : Nat) (ips : List Operand) (nets : List Net) (x : Operand)
    (hips : ∀ o ∈ ips, AGood bits o) (hnets : ∀ n ∈ nets, NGood bits n) (hx : ItemOk bits x) :
    ∃ ips' nets', splitStep (ips, nets) x = .ok (ips', nets') ∧ (∀ o ∈ ips', AGood bits o) ∧
      (∀ n ∈ nets', NGood bits n) ∧
      ∀ a, SplitCov ips' nets' a ↔ SplitCov ips nets a ∨ covOp x a := by
  obtain ⟨hw, hno, hb, hs⟩ := hx
  cases x with
  | other t => simp at hno
  | addr b ip sc =>
    simp only [Operand.bits] at hb; subst hb
    refine ⟨ips ++ [.addr b ip sc], nets, ?_, ?_, hnets, ?_⟩
    · simp only [splitStep]
      cases h : ips.getLast? with
      | none => rfl
      | some l =>
        rcases AGood_cases _ l (hips l (List.mem_of_getLast? h)) with ⟨y, rfl, -⟩ | ⟨y, py, rfl, -, -⟩ <;>
          simp [bind, Except.bind, pure, Except.pure]
    · intro o ho; rcases List.mem_append.mp ho with h | h
      · exact hips o h
      · simp at h; subst h; exact ⟨hw, rfl, rfl, hs⟩
    · intro a; simp only [SplitCov, List.mem_append, List.mem_singleton, covOp]
      constructor
      · rintro (⟨o, ho | rfl, h⟩ | h)
        · exact Or.inl (Or.inl ⟨o, ho, h⟩)
        · exact Or.inr h.symm
        · exact Or.inl (Or.inr h)
      · rintro ((⟨o, ho, h⟩ | h) | h)
        · exact Or.inl ⟨o, Or.inl ho, h⟩
        · exact Or.inr h
        · exact Or.inl ⟨_, Or.inr rfl, h.symm⟩
  | iface b ip sc p =>
    simp only [Operand.bits] at hb; subst hb
    refine ⟨ips ++ [.iface b ip sc p], nets, ?_, ?_, hnets, ?_⟩
    · simp only [splitStep]
      cases h : ips.getLast? with
      | none => rfl
      | some l =>
        rcases AGood_cases _ l (hips l (List.mem_of_getLast? h)) with ⟨y, rfl, -⟩ | ⟨y, py, rfl, -, -⟩ <;>
          simp [bind, Except.bind, pure, Except.pure]
    · intro o ho; rcases List.mem_append.mp ho with h | h
      · exact hips o h
      · simp at h; subst h; exact ⟨hw, rfl, rfl, hs⟩
    · intro a; simp only [SplitCov, List.mem_append, List.mem_singleton, covOp]
      constructor
      · rintro (⟨o, ho | rfl, h⟩ | h)
        · exact Or.inl (Or.inl ⟨o, ho, h⟩)
        · exact Or.inr h.symm
        · exact Or.inl (Or.inr h)
      · rintro ((⟨o, ho, h⟩ | h) | h)
        · exact Or.inl ⟨o, Or.inl ho, h⟩
        · exact Or.inr h
        · exact Or.inl ⟨_, Or.inr rfl, h.symm⟩
  | net n =>
    simp only [Operand.bits] at hb
    simp only [opScope] at hs
    have hng : NGood bits n := ⟨hb, hw.2.1, hs⟩
    by_cases hfull : n.prefixlen = n.bits
    · refine ⟨ips ++ [.addr n.bits n.addr n.scope], nets, ?_, ?_, hnets, ?_⟩
      · simp only [splitStep, hfull, ↓reduceIte]
        cases h : ips.getLast? with
        | none => rfl
        | some l =>
          rcases AGood_cases _ l (hips l (List.mem_of_getLast? h)) with ⟨y, rfl, -⟩ | ⟨y, py, rfl, -, -⟩ <;>
            simp [bind, Except.bind, pure, Except.pure, hb]
      · intro o ho; rcases List.mem_append.mp ho with h | h
        · exact hips o h
        · simp at h; subst h
          exact ⟨⟨hw.1, hw.2.1.2.1, hw.2.2⟩, rfl, hb, hs⟩
      · intro a
        have hc : n.covers a ↔ n.addr = a := by
          unfold Net.covers; rw [hfull, Nat.sub_self, Nat.pow_zero]; omega
        simp only [SplitCov, List.mem_append, List.mem_singleton]
        change _ ↔ _ ∨ n.covers a
        rw [hc]
        constructor
        · rintro (⟨o, ho | rfl, h⟩ | h)
          · exact Or.inl (Or.inl ⟨o, ho, h⟩)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
        · rintro ((⟨o, ho, h⟩ | h) | h)
          · exact Or.inl ⟨o, Or.inl ho, h⟩
          · exact Or.inr h
          · exact Or.inl ⟨_, Or.inr rfl, h⟩
    · refine ⟨ips, nets ++ [n], ?_, hips, ?_, ?_⟩
      · simp only [splitStep, hfull, ↓reduceIte]
        cases h : nets.getLast? with
        | none => rfl
        | some l =>
          have hl := (hnets l (List.mem_of_getLast? h)).1
          dsimp only
          rw [hl, hb]
          simp
      · intro m hm; rcases List.mem_append.mp hm with h | h
        · exact hnets m h
        · simp at h; subst h; exact hng
      · intro a; simp only [SplitCov, List.mem_append, List.mem_singleton]
        change _ ↔ _ ∨ n.covers a
        constructor
        · rintro (h | ⟨m, hm | rfl, h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr ⟨m, hm, h⟩)
          · exact Or.inr h
        · rintro ((h | ⟨m, hm, h⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨m, Or.inl hm, h⟩
          · exact Or.inr ⟨n, Or.inr rfl, h⟩

theorem split_fold (bits : Nat) :
    ∀ (items ips : List Operand) (nets : List Net), (∀ o ∈ items, ItemOk bits o) →
      (∀ o ∈ ips, AGood bits o) → (∀ n ∈ nets, NGood bits n) →
      ∃ ips' nets', items.foldlM splitStep (ips, nets) = .ok (ips', nets') ∧
        (∀ o ∈ ips', AGood bits o) ∧ (∀ n ∈ nets', NGood bits n) ∧
        ∀ a, SplitCov ips' nets' a ↔ SplitCov ips nets a ∨ ∃ o ∈ items, covOp o a := by
  intro items
  induction items with
  | nil => intro ips nets _ hi hn; exact ⟨ips, nets, rfl, hi, hn, fun a => by simp⟩
  | cons x xs ih =>
    intro ips nets hit hi hn
    obtain ⟨i1, n1, h1, hi1, hn1, hc1⟩ := splitStep_ok bits ips nets x hi hn (hit x (by simp))
    obtain ⟨i2, n2, h2, hi2, hn2, hc2⟩ := ih i1 n1 (fun o ho => hit o (by simp [ho])) hi1 hn1
    refine ⟨i2, n2, ?_, hi2, hn2, fun a => ?_⟩
    · simp only [List.foldlM_cons, h1, bind, Except.bind]; exact h2
    · rw [hc2, hc1]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

/-! ## Runs and their summaries -/

/-- Consecutive `_ip`s. -/
def Consec : List Operand → Prop
  | a :: b :: t => b.ip = a.ip + 1 ∧ Consec (b :: t)
  | _ => True

theorem runs_flatten : ∀ l : List Operand, (runs l).flatten = l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold runs
    split
    · rename_i b bs hr
      rw [hr] at ih
      split
      · simp only [List.flatten_cons, List.cons_append]; rw [← ih]; rfl
      · simp only [List.flatten_cons, List.cons_append, List.nil_append]; rw [← ih]; rfl
    · rename_i hr
      rw [hr] at ih
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [← ih]; rfl

theorem runs_consec : ∀ l : List Operand, ∀ r ∈ runs l, ∃ x t, r = x :: t ∧ Consec (x :: t) := by
  intro l
  induction l with
  | nil => intro r hr; simp [runs] at hr
  | cons x xs ih =>
    intro r hr
    unfold runs at hr
    split at hr
    · rename_i b bs hrb
      have hb := ih b (by rw [hrb]; simp)
      split at hr
      · rename_i hip
        rcases List.mem_cons.mp hr with rfl | hr
        · obtain ⟨y, t, rfl, hc⟩ := hb
          exact ⟨x, y :: t, rfl, ⟨hip, hc⟩⟩
        · exact ih r (by rw [hrb]; simp [hr])
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨x, [], rfl, trivial⟩
        · exact ih r (by rw [hrb]; exact hr)
    · simp at hr; subst hr; exact ⟨x, [], rfl, trivial⟩

theorem getLastD_lastOf (d : Operand) : ∀ (x : Operand) (t : List Operand),
    (x :: t).getLastD d = lastOf x t := by
  intro x t
  induction t generalizing x with
  | nil => rfl
  | cons y t ih =>
    rw [List.getLastD_cons, List.getLastD_cons]
    have := ih y
    rw [List.getLastD_cons] at this
    exact this

theorem lastOf_mem : ∀ (x : Operand) (t : List Operand), (t = [] ∧ lastOf x t = x) ∨ lastOf x t ∈ t := by
  intro x t
  induction t generalizing x with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons y t ih =>
    right
    rcases ih y with ⟨rfl, h⟩ | h
    · simp [lastOf, h]
    · simp [lastOf, h]

theorem consec_range : ∀ (x : Operand) (t : List Operand), Consec (x :: t) →
    (lastOf x t).ip = x.ip + t.length ∧
      ∀ a, (∃ o ∈ x :: t, o.ip = a) ↔ x.ip ≤ a ∧ a ≤ x.ip + t.length := by
  intro x t
  induction t generalizing x with
  | nil => intro _; simp [lastOf]; intro a; omega
  | cons y t ih =>
    intro ⟨hy, hc⟩
    obtain ⟨h1, h2⟩ := ih y hc
    refine ⟨by simp only [lastOf, List.length_cons]; omega, fun a => ?_⟩
    have h2a := h2 a
    simp only [List.length_cons]
    constructor
    · rintro ⟨o, ho, rfl⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · omega
      · have := h2a.mp ⟨o, ho, rfl⟩; omega
    · intro ⟨ha1, ha2⟩
      rcases Nat.eq_or_lt_of_le ha1 with e | e
      · exact ⟨x, by simp, e⟩
      · obtain ⟨o, ho, h⟩ := h2a.mpr ⟨by omega, by omega⟩
        exact ⟨o, by simp [ho], h⟩

theorem notSumGt (bits : Nat) (a b : Operand) (ha : AGood bits a) (hb : AGood bits b)
    (h : a = b ∨ opLt a b = true) : ¬ SumGt a b := by
  rcases AGood_cases bits a ha with ⟨x, rfl, -⟩ | ⟨x, px, rfl, -, -⟩ <;>
    rcases AGood_cases bits b hb with ⟨y, rfl, -⟩ | ⟨y, py, rfl, -, -⟩
  · simp only [SumGt]
    rcases h with h | h
    · cases h; simp
    · simp only [opLt, rk, lex4, decide_eq_true_eq] at h; simp; omega
  · simp [SumGt]
  · rcases h with h | h
    · cases h
    · simp [opLt, rk, lex4] at h
  · simp only [SumGt, ifaceNet_none, implies_true, and_true, Classical.not_not]
    rcases h with h | h
    · cases h; simp
    · simp only [opLt, rk, lex4, ifaceNet_none, decide_eq_true_eq] at h; omega

theorem greedy_cover (bits last : Nat) :
    ∀ (nets : List Net) (lo : Nat), Greedy bits last nets lo →
      (∀ n ∈ nets, n.bits = bits ∧ n.scope = none) ∧
      ∀ a, (∃ n ∈ nets, n.covers a) ↔ lo ≤ a ∧ a ≤ last := by
  intro nets
  induction nets with
  | nil => intro lo h; simp only [Greedy] at h; refine ⟨by simp, fun a => ?_⟩; simp; omega
  | cons n ns ih =>
    rintro lo ⟨hb, ha, -, -, hle, -, hs, hg⟩
    obtain ⟨h1, h2⟩ := ih (lo + n.size) hg
    refine ⟨fun m hm => ?_, fun a => ?_⟩
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨hb, hs⟩
      · exact h1 m hm
    · have h2a := h2 a
      have hsz : n.size = 2 ^ (n.bits - n.prefixlen) := rfl
      have hpos : 0 < n.size := Nat.two_pow_pos _
      constructor
      · rintro ⟨m, hm, hc⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · unfold Net.covers at hc; omega
        · have := h2a.mp ⟨m, hm, hc⟩; omega
      · intro ⟨h3, h4⟩
        rcases Nat.lt_or_ge a (lo + n.size) with e | e
        · exact ⟨n, by simp, by unfold Net.covers; omega⟩
        · obtain ⟨m, hm, hc⟩ := h2a.mpr ⟨e, h4⟩
          exact ⟨m, by simp [hm], hc⟩

theorem extend_ok (bits : Nat) :
    ∀ pairs : List (Operand × Operand),
      (∀ p ∈ pairs, ∃ ns, summarizeGen p.1 p.2 = (ns, none) ∧ (∀ n ∈ ns, NGood bits n) ∧
        ∀ a, (∃ n ∈ ns, n.covers a) ↔ p.1.ip ≤ a ∧ a ≤ p.2.ip) →
      ∃ out, extendRanges pairs none = .ok out ∧ (∀ n ∈ out, NGood bits n) ∧
        ∀ a, (∃ n ∈ out, n.covers a) ↔ ∃ p ∈ pairs, p.1.ip ≤ a ∧ a ≤ p.2.ip := by
  intro pairs
  induction pairs with
  | nil => intro _; exact ⟨[], rfl, by simp, by simp⟩
  | cons p ps ih =>
    intro h
    obtain ⟨ns, hns, hg, hc⟩ := h p (by simp)
    obtain ⟨out, ho, hgo, hco⟩ := ih (fun q hq => h q (by simp [hq]))
    refine ⟨ns ++ out, ?_, ?_, fun a => ?_⟩
    · obtain ⟨f, l⟩ := p
      simp only [extendRanges]
      simp only at hns
      rw [hns]
      simp [ho, bind, Except.bind, pure, Except.pure]
    · intro n hn; rcases List.mem_append.mp hn with h | h
      · exact hg n h
      · exact hgo n h
    · simp only [List.mem_append, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ⟨n, hn | hn, hcn⟩
        · exact Or.inl ((hc a).mp ⟨n, hn, hcn⟩)
        · exact Or.inr ((hco a).mp ⟨n, hn, hcn⟩)
      · rintro (h | h)
        · obtain ⟨n, hn, hcn⟩ := (hc a).mpr h; exact ⟨n, Or.inl hn, hcn⟩
        · obtain ⟨n, hn, hcn⟩ := (hco a).mpr h; exact ⟨n, Or.inr hn, hcn⟩

theorem isAL_eq (o : Operand) : isAL o = isAddrLike o := by cases o <;> rfl

theorem runs_cov (L : List Operand) (a : Nat) :
    (∃ p ∈ (runs L).map pairOf, p.1.ip ≤ a ∧ a ≤ p.2.ip) ↔ ∃ o ∈ L, o.ip = a := by
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨y, t, rfl, hc⟩ := runs_consec L r hr
    obtain ⟨hlast, hrange⟩ := consec_range y t hc
    simp only [pairOf, List.headD_cons, getLastD_lastOf] at h1 h2
    obtain ⟨o, ho, e⟩ := (hrange a).mpr ⟨h1, by omega⟩
    refine ⟨o, ?_, e⟩
    have : o ∈ (runs L).flatten := List.mem_flatten.mpr ⟨_, hr, ho⟩
    rwa [runs_flatten] at this
  · rintro ⟨o, ho, e⟩
    have ho' : o ∈ (runs L).flatten := by rw [runs_flatten]; exact ho
    obtain ⟨r, hr, hor⟩ := List.mem_flatten.mp ho'
    obtain ⟨y, t, rfl, hc⟩ := runs_consec L r hr
    obtain ⟨hlast, hrange⟩ := consec_range y t hc
    have := (hrange a).mp ⟨o, hor, e⟩
    refine ⟨pairOf (y :: t), List.mem_map.mpr ⟨_, hr, rfl⟩, ?_⟩
    simp only [pairOf, List.headD_cons, getLastD_lastOf]
    omega

theorem good_of_al : ∀ l : List Operand, (∀ o ∈ l, isAL o = true) → Good l := by
  intro l
  induction l with
  | nil => intro _; trivial
  | cons a t ih =>
    intro h
    cases t with
    | nil => trivial
    | cons b t =>
      exact ⟨h a (by simp), h b (by simp), ih (fun o ho => h o (by simp [ho]))⟩

/-- The address part of `collapse_addresses` (:345-350) on sorted, distinct unscoped addresses and
interfaces: the summaries of the runs cover exactly their `_ip`s. -/
theorem addrs_ok (bits : Nat) (hbv : IsVersion bits) (L : List Operand) (hL : ∀ o ∈ L, AGood bits o)
    (hp : L.Pairwise (fun a b => opLt a b = true)) :
    ∃ addrs, (if L.isEmpty then (pure [] : Py (List Net)) else
        extendRanges (findAddressRange (.iter L none)).1 (findAddressRange (.iter L none)).2) =
        .ok addrs ∧ (∀ n ∈ addrs, NGood bits n) ∧
      ∀ a, (∃ n ∈ addrs, n.covers a) ↔ ∃ o ∈ L, o.ip = a := by
  cases L with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons x rest =>
    have hgood := good_of_al (x :: rest) (fun o ho => (hL o ho).2.1)
    have hf := findRangeSpec_proven.2.2.1 x rest none hgood
    simp only [↓reduceIte] at hf
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hf]
    obtain ⟨out, ho, hg, hc⟩ := extend_ok bits ((runs (x :: rest)).map pairOf) (by
    intro p hp'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨y, t, rfl, hc⟩ := runs_consec _ r hr
    have hsub : List.Sublist (y :: t) (x :: rest) := by
      have := List.sublist_flatten_of_mem hr; rwa [runs_flatten] at this
    have hyL : y ∈ x :: rest := hsub.subset (by simp)
    have hpw : (y :: t).Pairwise (fun a b => opLt a b = true) := hp.sublist hsub
    simp only [pairOf, List.headD_cons]
    rw [getLastD_lastOf]
    obtain ⟨hlast, hrange⟩ := consec_range y t hc
    have hlL : lastOf y t ∈ x :: rest := by
      rcases lastOf_mem y t with ⟨-, h⟩ | h
      · rw [h]; exact hyL
      · exact hsub.subset (by simp [h])
    have hy := hL y hyL
    have hl := hL _ hlL
    have hng : ¬ SumGt y (lastOf y t) := by
      apply notSumGt bits y _ hy hl
      rcases lastOf_mem y t with ⟨-, h⟩ | h
      · exact Or.inl h.symm
      · exact Or.inr (List.rel_of_pairwise_cons hpw h)
    have hvy : versionOf y.bits = versionOf (lastOf y t).bits := by rw [hy.2.2.1, hl.2.2.1]
    obtain ⟨nets, hn, hval, hgr⟩ := (summarizeGenSpec_proven y (lastOf y t) hy.1 hl.1).2.2.2.1
      (by rw [← isAL_eq]; exact hy.2.1) (by rw [← isAL_eq]; exact hl.2.1) hvy hng (by omega)
    rw [hy.2.2.1] at hgr
    obtain ⟨hgb, hgc⟩ := greedy_cover bits _ nets _ hgr
    refine ⟨nets, hn, fun n hn' => ⟨(hgb n hn').1, hval n hn', (hgb n hn').2⟩, fun a => ?_⟩
    rw [hgc a, hlast])
    exact ⟨out, ho, hg, fun a => by rw [hc a]; exact runs_cov _ a⟩

/-! ## `collapse_addresses` -/

theorem collapseCover_proven : CollapseCover := by
  intro bits items hbv hitems
  obtain ⟨ips, nets, hfold, hips, hnets, hcov⟩ := split_fold bits items [] [] hitems (by simp) (by simp)
  obtain ⟨s, hs, hsn, hsm⟩ := dedupPy_eq (AGood bits) (fun a b ha hb => pyEq_good bits hbv a b ha hb)
    ips [] hips (by simp) List.nodup_nil
  have hsg : ∀ o ∈ s, AGood bits o := fun o ho => by
    have := (hsm o).mp ho; simp at this; exact hips o this
  have hsort := sortPy_eq pyLt opLt (AGood bits) (fun a b ha hb => pyLt_good bits hbv a b ha hb) s hsg
  have hLg : ∀ o ∈ isortB opLt s, AGood bits o := fun o ho => hsg o ((mem_isortB _ _ _).mp ho)
  have hLp := isortB_pairwise opLt (AGood bits) (opLt_strict bits) s hsg hsn
  obtain ⟨addrs, haddrs, hag, hac⟩ := addrs_ok bits hbv _ hLg hLp
  have hall : ∀ n ∈ addrs ++ nets, NGood bits n := by
    intro n hn; rcases List.mem_append.mp hn with h | h
    · exact hag n h
    · exact hnets n h
  obtain ⟨out, hout, hcan⟩ := internal_cover bits hbv (addrs ++ nets) hall
  refine ⟨out, ?_, hcan.1, hcan.2.1, fun a => ?_, hcan.2.2.2⟩
  · simp only [collapseAddresses, hfold, bind, Except.bind, hs, hsort]
    simp only [pure, Except.pure] at haddrs ⊢
    by_cases he : (isortB opLt s).isEmpty = true
    · simp only [he, ↓reduceIte, Except.ok.injEq] at haddrs ⊢
      subst haddrs
      rw [hout]
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at haddrs ⊢
      rw [haddrs]
      simp only [hout]
  · rw [hcan.2.2.1 a]
    change (∃ n ∈ addrs ++ nets, n.covers a) ↔ _
    have hc := hcov a
    simp only [SplitCov, List.not_mem_nil, false_and, exists_false, or_false, false_or] at hc
    rw [← hc]
    simp only [List.mem_append, SplitCov]
    constructor
    · rintro ⟨n, hn | hn, h⟩
      · obtain ⟨o, ho, e⟩ := (hac a).mp ⟨n, hn, h⟩
        have := (hsm o).mp ((mem_isortB _ _ _).mp ho)
        simp at this
        exact Or.inl ⟨o, this, e⟩
      · exact Or.inr ⟨n, hn, h⟩
    · rintro (⟨o, ho, e⟩ | ⟨n, hn, h⟩)
      · obtain ⟨n, hn, h⟩ := (hac a).mpr ⟨o, (mem_isortB _ _ _).mpr ((hsm o).mpr (by simp [ho])), e⟩
        exact ⟨n, Or.inl hn, h⟩
      · exact ⟨n, Or.inr hn, h⟩

/-! ## The canonical cover is unique -/

/-- A network strictly inside another one: its parent block is inside it too. -/
theorem parent_inside (bits : Nat) (m m2 : Net) (hm : NGood bits m) (hm2 : NGood bits m2)
    (hin : m2.covers m.addr) (hlt : pk m < pk m2) (a : Nat)
    (ha : covOp (.net ⟨bits, m.addr / 2 ^ (bits - m.prefixlen + 1) * 2 ^ (bits - m.prefixlen + 1),
      m.prefixlen - 1, none⟩) a) : m2.covers a := by
  have hpk : pk m = bits - m.prefixlen := by unfold pk; rw [hm.1]
  have hpk2 : pk m2 = bits - m2.prefixlen := by unfold pk; rw [hm2.1]
  have hp : 0 < m.prefixlen := by have := hm2.2.1.1; rw [hm2.1] at this; omega
  have hk1 : bits - (m.prefixlen - 1) = pk m + 1 := by have := hm.2.1.1; rw [hm.1] at this; omega
  rw [← hpk] at ha
  change _ ≤ a ∧ a < _ + 2 ^ (bits - (m.prefixlen - 1)) at ha
  rw [hk1] at ha
  dsimp only at ha
  obtain ⟨hle, hlt'⟩ := align_down m.addr (pk m + 1)
  have hm2m : m2.addr % 2 ^ pk m2 = 0 := hm2.2.1.2.2
  obtain ⟨h1, h2⟩ := hin
  change m.addr < m2.addr + 2 ^ pk m2 at h2
  obtain ⟨c1, c2⟩ := aligned_contains hm2m (pos_pow_mod m.addr (pk m + 1)) hlt h1 h2 hle hlt'
  unfold Net.covers
  change m2.addr ≤ a ∧ a < m2.addr + 2 ^ pk m2
  omega

theorem eq_of_mem_sorted : ∀ (l1 l2 : List Net), l1.Pairwise (fun m n => m.addr < n.addr) →
    l2.Pairwise (fun m n => m.addr < n.addr) → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 _ _ h; cases l2 with
    | nil => rfl
    | cons y ys => exact absurd ((h y).mpr (by simp)) (by simp)
  | cons x xs ih =>
    intro l2 h1 h2 h
    cases l2 with
    | nil => exact absurd ((h x).mp (by simp)) (by simp)
    | cons y ys =>
      rw [List.pairwise_cons] at h1 h2
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).mp (by simp)) with e | hx
        · exact e
        · rcases List.mem_cons.mp ((h y).mpr (by simp)) with e | hy
          · exact e.symm
          · have := h1.1 y hy; have := h2.1 x hx; omega
      subst hxy
      rw [ih ys h1.2 h2.2 (fun z => ?_)]
      have hz := h z
      simp only [List.mem_cons] at hz
      constructor
      · intro hzx
        rcases hz.mp (Or.inr hzx) with e | e
        · subst e; have := h1.1 z hzx; omega
        · exact e
      · intro hzy
        rcases hz.mpr (Or.inr hzy) with e | e
        · subst e; have := h2.1 z hzy; omega
        · exact e

/-- `CanonOut` pins the list: two lists that satisfy it for the same integers are equal. So any
function whose result satisfies `CanonOut` for every input is the function the mirror computes. -/
theorem canonOut_unique (bits : Nat) (o1 o2 : List Net) (U : Nat → Prop)
    (h1 : CanonOut bits o1 U) (h2 : CanonOut bits o2 U) : o1 = o2 := by
  have hg1 : ∀ n ∈ o1, NGood bits n := fun n hn => ⟨(h1.1 n hn).1, (h1.1 n hn).2.1, (h1.1 n hn).2.2⟩
  have hg2 : ∀ n ∈ o2, NGood bits n := fun n hn => ⟨(h2.1 n hn).1, (h2.1 n hn).2.1, (h2.1 n hn).2.2⟩
  -- each member of one list is a member of the other
  have sub : ∀ (oa ob : List Net), CanonOut bits oa U → CanonOut bits ob U →
      (∀ n ∈ oa, NGood bits n) → (∀ n ∈ ob, NGood bits n) → ∀ m ∈ oa, m ∈ ob := by
    intro oa ob ha hb hga hgb m hm
    have hself : m.covers m.addr := ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩
    obtain ⟨m2, hm2, hc⟩ := (hb.2.2.1 m.addr).mpr ((ha.2.2.1 m.addr).mp ⟨m, hm, hself⟩)
    have gm := hga m hm
    have gm2 := hgb m2 hm2
    rcases Nat.lt_trichotomy (pk m) (pk m2) with hlt | heq | hgt
    · exfalso
      have hp : 0 < m.prefixlen := by
        have := gm2.2.1.1; rw [gm2.1] at this; unfold pk at hlt; rw [gm.1, gm2.1] at hlt; omega
      apply ha.2.2.2 m hm hp
      intro a hpa
      exact (ha.2.2.1 a).mpr ((hb.2.2.1 a).mp ⟨m2, hm2, parent_inside bits m m2 gm gm2 hc hlt a hpa⟩)
    · have hmm : m.addr % 2 ^ pk m = 0 := gm.2.1.2.2
      have hmm2 : m2.addr % 2 ^ pk m = 0 := by rw [heq]; exact gm2.2.1.2.2
      have hc2 : m.addr < m2.addr + 2 ^ pk m := by rw [heq]; exact hc.2
      have hadr := aligned_same hmm2 hmm hc.1 hc2 (Nat.le_refl _)
        (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
      have hpl : m.prefixlen = m2.prefixlen := by
        unfold pk at heq; have := gm.2.1.1; have := gm2.2.1.1; rw [gm.1, gm2.1] at *; omega
      have : m = m2 := net_ext (by rw [gm.1, gm2.1]) hadr.symm hpl (by rw [gm.2.2, gm2.2.2])
      rw [this]; exact hm2
    · exfalso
      have hin : m.covers m2.addr := by
        have hmm : m.addr % 2 ^ pk m = 0 := gm.2.1.2.2
        have hm2m : m2.addr % 2 ^ pk m2 = 0 := gm2.2.1.2.2
        obtain ⟨c1, c2⟩ := aligned_contains hmm hm2m (Nat.le_of_lt hgt) hself.1 hself.2 hc.1 hc.2
        exact ⟨c1, by change m2.addr < m.addr + 2 ^ pk m; have := Nat.two_pow_pos (pk m2); omega⟩
      have hp : 0 < m2.prefixlen := by
        have := gm.2.1.1; rw [gm.1] at this; unfold pk at hgt; rw [gm.1, gm2.1] at hgt; omega
      apply hb.2.2.2 m2 hm2 hp
      intro a hpa
      exact (hb.2.2.1 a).mpr ((ha.2.2.1 a).mp ⟨m, hm, parent_inside bits m2 m gm2 gm hin hgt a hpa⟩)
  have hs1 : o1.Pairwise (fun m n => m.addr < n.addr) := h1.2.1.imp fun h =>
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) h
  have hs2 : o2.Pairwise (fun m n => m.addr < n.addr) := h2.2.1.imp fun h =>
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) h
  exact eq_of_mem_sorted o1 o2 hs1 hs2 fun x =>
    ⟨sub o1 o2 h1 h2 hg1 hg2 x, sub o2 o1 h2 h1 hg2 hg1 x⟩

/-! ## `_collapse_addresses_internal`, the property -/

/-- `_collapse_addresses_internal(addresses)` (ipaddress.py:252-298, docstring :253-275: "Loops
through the addresses, collapsing concurrent netblocks"), drained, for valid networks of one version
without scope ids, in any order and with any repetitions (smoke-tested on 3.15.2, 60000 cases with
shuffled, repeated networks, against an independent computation of the maximal aligned blocks): the
generator ends without an exception and yields the canonical cover of their union (`CanonOut`:
valid unscoped networks, ascending and disjoint, covering exactly the integers the arguments cover,
none whose parent block is wholly covered), and that list is the only one with these properties. -/
def CollapseInternalCover : Prop :=
  ∀ (bits : Nat) (nets : List Net), IsVersion bits →
    (∀ n ∈ nets, n.bits = bits ∧ n.Valid ∧ n.scope = none) →
    ∃ out, collapseInternal (.iter (nets.map .net) none) = (out, none) ∧
      CanonOut bits out (fun a => ∃ n ∈ nets, covOp (.net n) a) ∧
      ∀ out', CanonOut bits out' (fun a => ∃ n ∈ nets, covOp (.net n) a) → out' = out

theorem collapseInternalCover_proven : CollapseInternalCover := by
  intro bits nets hbv hn
  obtain ⟨out, h1, h2⟩ := internal_cover bits hbv nets fun n h => ⟨(hn n h).1, (hn n h).2.1, (hn n h).2.2⟩
  exact ⟨out, h1, h2, fun o h => canonOut_unique bits o out _ h h2⟩

/-- `CollapseCover`'s conclusion pins `collapse_addresses`'s result: it is `CanonOut` for the union
of the arguments, which admits one list (`canonOut_unique`). -/
theorem collapseCover_unique (bits : Nat) (items : List Operand) (o1 o2 : List Net)
    (h1 : CanonOut bits o1 (fun a => ∃ o ∈ items, covOp o a))
    (h2 : CanonOut bits o2 (fun a => ∃ o ∈ items, covOp o a)) : o1 = o2 :=
  canonOut_unique bits o1 o2 _ h1 h2

end PyLean.Ipaddress
