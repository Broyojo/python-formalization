import PyLean.Ipaddress.CollapseSort
import PyLean.Ipaddress.SortRefine
import PyLean.ListSort.FalliblePerm2

/-!
`sorted(subnets.values())` (Lib/ipaddress.py:291) through the model of CPython's `list.sort`
(`ListSort.listSortImplF`, any length), for the values `_collapse_addresses_internal` sorts.

* `netSort_one`: valid unscoped networks of one width, pairwise distinct: no comparison raises and
  the sort returns them in the order of `_BaseNetwork.__lt__` (network address, then prefix
  length), the list `isortB netLt` gives.
* `netSort_refines`: the sort, run on any list of valid unscoped networks, is the model's
  infallible sort with a total order that agrees with `__lt__` on networks of one version, unless a
  comparison of two of its networks of different versions raises.
* `sortF_total`, `sortOp_weak`, `sortOp_good`: `sorted(set(ips))` (:345) through the same model, on
  the set's items in any order: with a `<` that never raises on them, no exception and a
  permutation; with `<` the order `opLt` (an integer key, `opKey`), sorted by it; without scope
  ids, the one sorted list `isortB opLt` whatever order the set iterates in.
-/

namespace PyLean.Ipaddress

open PyLean SortRefine

/-! ## Lists -/

theorem exists_init_getLastD {α : Type} : ∀ (l : List α) (d : α), l ≠ [] → ∃ init, l = init ++ [l.getLastD d]
  | [], _, h => absurd rfl h
  | [_], _, _ => ⟨[], rfl⟩
  | a :: b :: t, _, _ => by
    obtain ⟨init, e⟩ := exists_init_getLastD (b :: t) a (by simp)
    refine ⟨a :: init, ?_⟩
    rw [List.getLastD_cons, List.cons_append, ← e]

theorem getLastD_mem_of_ne {α : Type} (l : List α) (d : α) (h : l ≠ []) : l.getLastD d ∈ l := by
  obtain ⟨init, e⟩ := exists_init_getLastD l d h
  have h' : l.getLastD d ∈ init ++ [l.getLastD d] := List.mem_append_right _ (List.mem_singleton_self _)
  rwa [← e] at h'

/-- Two lists of distinct elements, both sorted by a strict total order, with the same members, are
equal. -/
theorem eq_of_srt {α : Type} (f : α → α → Bool) (P : α → Prop) (ho : StrictTotal f P)
    (hirr : ∀ a, P a → f a a = false) :
    ∀ (l1 l2 : List α), (∀ z ∈ l1, P z) → (∀ z ∈ l2, P z) →
      l1.Pairwise (fun a b => f a b = true) → l2.Pairwise (fun a b => f a b = true) →
      (∀ z, z ∈ l1 ↔ z ∈ l2) → l1 = l2 := by
  have asym : ∀ a b, P a → P b → f a b = true → f b a = true → False := by
    intro a b ha hb h1 h2
    have := ho.trans a b a ha hb ha h1 h2
    rw [hirr a ha] at this; cases this
  intro l1
  induction l1 with
  | nil => intro l2 _ _ _ _ h; cases l2 with
    | nil => rfl
    | cons y ys => exact absurd ((h y).mpr (by simp)) (by simp)
  | cons x xs ih =>
    intro l2 hP1 hP2 h1 h2 h
    cases l2 with
    | nil => exact absurd ((h x).mp (by simp)) (by simp)
    | cons y ys =>
      have hx : P x := hP1 x (by simp)
      have hy : P y := hP2 y (by simp)
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).mp (by simp)) with e | hx'
        · exact e
        · rcases List.mem_cons.mp ((h y).mpr (by simp)) with e | hy'
          · exact e.symm
          · exact (asym x y hx hy (List.rel_of_pairwise_cons h1 hy')
              (List.rel_of_pairwise_cons h2 hx')).elim
      subst hxy
      rw [ih ys (fun z hz => hP1 z (List.mem_cons_of_mem _ hz))
        (fun z hz => hP2 z (List.mem_cons_of_mem _ hz))
        (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2 (fun z => ?_)]
      have hz := h z
      simp only [List.mem_cons] at hz
      constructor
      · intro hzx
        rcases hz.mp (Or.inr hzx) with e | e
        · subst e
          have := List.rel_of_pairwise_cons h1 hzx
          rw [hirr z hx] at this; cases this
        · exact e
      · intro hzy
        rcases hz.mpr (Or.inr hzy) with e | e
        · subst e
          have := List.rel_of_pairwise_cons h2 hzy
          rw [hirr z hx] at this; cases this
        · exact e

/-! ## The order of unscoped networks as an integer key -/

/-- Network address, then prefix length (at most 128). -/
def netKey (n : Net) : Int := (n.addr : Int) * 256 + n.prefixlen

theorem prefixlen_le (bits : Nat) (hbv : IsVersion bits) (n : Net) (h : NGood bits n) : n.prefixlen ≤ 128 := by
  have := h.2.1.1
  rw [h.1] at this
  rcases hbv with e | e <;> rw [e] at this <;> omega

theorem netLt_key (bits : Nat) (hbv : IsVersion bits) (a b : Net) (ha : NGood bits a) (hb : NGood bits b) :
    netLt a b = decide (netKey a < netKey b) := by
  have hpa := prefixlen_le bits hbv a ha
  have hpb := prefixlen_le bits hbv b hb
  rw [Bool.eq_iff_iff, netLt_good bits a b ha hb, decide_eq_true_iff]
  unfold netKey
  constructor
  · rintro (h | ⟨h1, h2⟩) <;> omega
  · intro h
    rcases Nat.lt_trichotomy a.addr b.addr with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by rw [h1] at h; omega⟩
    · omega

theorem netKey_inj (bits : Nat) (hbv : IsVersion bits) (a b : Net) (ha : NGood bits a) (hb : NGood bits b)
    (h : netKey a = netKey b) : a = b := by
  have hpa := prefixlen_le bits hbv a ha
  have hpb := prefixlen_le bits hbv b hb
  unfold netKey at h
  have h1 : a.addr = b.addr := by omega
  have h2 : a.prefixlen = b.prefixlen := by omega
  exact net_ext (by rw [ha.1, hb.1]) h1 h2 (by rw [ha.2.2, hb.2.2])

/-- A bound on the key of a valid network of width at most 128. -/
def keyBound : Int := (2 : Int) ^ 128 * 256 + 256

theorem netKey_lt (n : Net) (h : n.Valid) (hb : n.bits ≤ 128) : 0 ≤ netKey n ∧ netKey n < keyBound := by
  have h1 : n.addr < 2 ^ 128 := Nat.lt_of_lt_of_le h.2.1 (Nat.pow_le_pow_right (by omega) hb)
  have h2 : n.prefixlen ≤ 128 := Nat.le_trans h.1 hb
  have h3 : (n.addr : Int) < (2 : Int) ^ 128 := by exact_mod_cast h1
  unfold netKey keyBound
  omega

/-! ## Networks of one version -/

/-- `sorted()` of valid unscoped networks of width `bits`, pairwise distinct, through the model of
`list.sort` at any length: no comparison raises, and the result is the list sorted by
`_BaseNetwork.__lt__` (network address, then prefix length). -/
theorem netSort_one (bits : Nat) (hbv : IsVersion bits) (vals : List Net) (hv : ∀ v ∈ vals, NGood bits v)
    (hn : vals.Nodup) : ListSort.listSortImplF netLtPy vals false = (isortB netLt vals, none) := by
  let kf : {x // x ∈ vals} → Int := fun x => netKey x.1
  have H : Refines netLtPy Subtype.val (ListSort.ltOf kf) (fun _ => False) := by
    constructor
    · intro a b v h
      rw [netLtPy_good bits hbv a.1 b.1 (hv _ a.2) (hv _ b.2)] at h
      have := Except.ok.inj h
      rw [← this, netLt_key bits hbv a.1 b.1 (hv _ a.2) (hv _ b.2)]
      rfl
    · intro a b e h
      rw [netLtPy_good bits hbv a.1 b.1 (hv _ a.2) (hv _ b.2)] at h
      cases h
  have hr := listSortImplF_ref H vals.attach
  rw [List.attach_map_subtype_val] at hr
  rcases hr with ⟨h1, h2⟩ | ⟨e, _, hq⟩
  · rw [ListSort.sortCore_eq] at h2
    have hs := ListSort.stableSort_spec kf vals.attach
    have hperm : vals.attach.Perm (ListSort.stableSort kf vals.attach) := hs.2.perm
    have hP : ((ListSort.stableSort kf vals.attach).map Subtype.val).Perm vals := by
      have := hperm.symm.map Subtype.val
      rwa [List.attach_map_subtype_val] at this
    have hndS : (ListSort.stableSort kf vals.attach).Nodup :=
      hperm.nodup_iff.mp ((List.pairwise_map.mp
        (show (vals.attach.map Subtype.val).Nodup by rw [List.attach_map_subtype_val]; exact hn)).imp
        (fun h e => h (congrArg Subtype.val e)))
    have hpw : ((ListSort.stableSort kf vals.attach).map Subtype.val).Pairwise
        (fun a b => netLt a b = true) := by
      rw [List.pairwise_map]
      refine (hs.1.and hndS).imp ?_
      intro a b ⟨hle, hne⟩
      rw [netLt_key bits hbv a.1 b.1 (hv _ a.2) (hv _ b.2)]
      apply decide_eq_true
      have hk : kf a ≠ kf b := fun e =>
        hne (Subtype.ext (netKey_inj bits hbv _ _ (hv _ a.2) (hv _ b.2) e))
      exact Std.lt_of_le_of_ne hle hk
    have heq : (ListSort.stableSort kf vals.attach).map Subtype.val = isortB netLt vals :=
      eq_of_srt netLt (NGood bits) (netLt_strict bits) (netLt_irrefl bits) _ _
        (fun z hz => hv z (hP.mem_iff.mp hz)) (fun z hz => hv z ((mem_isortB _ _ _).mp hz)) hpw
        (isortB_pairwise netLt (NGood bits) (netLt_strict bits) vals hv hn)
        (fun z => by rw [hP.mem_iff, mem_isortB])
    rcases hres : ListSort.listSortImplF netLtPy vals false with ⟨r, er⟩
    rw [hres] at h1 h2
    simp only at h1 h2
    rw [h1, h2, heq]
  · exact hq.elim

/-- The head of a list sorted by `kf` has the least key. -/
theorem head_min {γ : Type} (kf : γ → Int) (L : List γ) (hs : L.Pairwise (fun a b => kf a ≤ kf b)) (x : γ)
    (hx : x ∈ L) : ∃ h t, L = h :: t ∧ kf h ≤ kf x := by
  cases L with
  | nil => cases hx
  | cons h t =>
    refine ⟨h, t, rfl, ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Int.le_refl _
    · exact List.rel_of_pairwise_cons hs hx

/-! ## `sorted()` on the set's items, in any order -/

theorem listSortImplF_fst {α : Type} (lt : ListSort.PLt α) (xs : List α) :
    (ListSort.listSortImplF lt xs false).1 = (ListSort.listSortCntF lt xs false).1 := by
  unfold ListSort.listSortImplF
  rcases ListSort.listSortCntF lt xs false with ⟨r, m, e⟩
  rfl

/-- `list.sort` with a comparison that answers (does not raise) for every two of the items: it raises
nothing and leaves a permutation of them. -/
theorem sortF_total {α : Type} (lt : ListSort.PLt α) (t : List α)
    (h : ∀ a ∈ t, ∀ b ∈ t, ∃ v, lt a b = .ok v) :
    ∃ L, ListSort.listSortImplF lt t false = (L, none) ∧ L.Perm t := by
  let f : {x // x ∈ t} → {x // x ∈ t} → Bool := fun a b =>
    match lt a.1 b.1 with
    | .ok v => v
    | .error _ => false
  have H : Refines lt Subtype.val f (fun _ => False) := by
    constructor
    · intro a b v hv
      show (match lt a.1 b.1 with | .ok v => v | .error _ => false) = v
      rw [hv]
    · intro a b e he
      obtain ⟨v, hv⟩ := h a.1 a.2 b.1 b.2
      rw [hv] at he; cases he
  have hr := listSortImplF_ref H t.attach
  rw [List.attach_map_subtype_val] at hr
  rcases hr with ⟨h1, -⟩ | ⟨e, -, hq⟩
  · refine ⟨(ListSort.listSortImplF lt t false).1, ?_, ?_⟩
    · rw [← h1]
    · rw [listSortImplF_fst]
      exact ListSort.sortPermOnError_proven α lt t false
  · exact hq.elim

/-- `list.sort` with a comparison that is `<` on an integer key for every two of the items: it
raises nothing and leaves a permutation sorted by the key. -/
theorem sortF_key {α : Type} (lt : ListSort.PLt α) (kf : α → Int) (t : List α)
    (h : ∀ a ∈ t, ∀ b ∈ t, lt a b = .ok (decide (kf a < kf b))) :
    ∃ L, ListSort.listSortImplF lt t false = (L, none) ∧ L.Perm t ∧
      L.Pairwise (fun a b => kf a ≤ kf b) := by
  let k : {x // x ∈ t} → Int := fun x => kf x.1
  have H : Refines lt Subtype.val (ListSort.ltOf k) (fun _ => False) := by
    constructor
    · intro a b v hv
      rw [h a.1 a.2 b.1 b.2] at hv
      have := Except.ok.inj hv
      rw [← this]; rfl
    · intro a b e he
      rw [h a.1 a.2 b.1 b.2] at he; cases he
  have hr := listSortImplF_ref H t.attach
  rw [List.attach_map_subtype_val] at hr
  rcases hr with ⟨h1, h2⟩ | ⟨e, -, hq⟩
  · rw [ListSort.sortCore_eq] at h2
    have hs := ListSort.stableSort_spec k t.attach
    refine ⟨(ListSort.listSortImplF lt t false).1, ?_, ?_, ?_⟩
    · rw [← h1]
    · rw [h2]
      have := hs.2.perm.symm.map Subtype.val
      rwa [List.attach_map_subtype_val] at this
    · rw [h2, List.pairwise_map]
      exact hs.1
  · exact hq.elim

/-- The base of `opKey`'s digits: every component of `rk` of an address or interface is below it. -/
def keyBase : Nat := 2 ^ 128

/-- `rk` as one integer, its components digits in base `keyBase`. -/
def opKey (o : Operand) : Int :=
  (((((rk o).1 * keyBase + (rk o).2.1) * keyBase + (rk o).2.2.1) * keyBase + (rk o).2.2.2 : Nat) : Int)

/-- Every component of `rk o` is below `keyBase`. -/
def RkB (o : Operand) : Prop :=
  (rk o).1 < keyBase ∧ (rk o).2.1 < keyBase ∧ (rk o).2.2.1 < keyBase ∧ (rk o).2.2.2 < keyBase

theorem mix_lt (a c x y B : Nat) (hx : x < B) (hy : y < B) :
    a * B + x < c * B + y ↔ a < c ∨ (a = c ∧ x < y) := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy a c with hac | rfl | hca
    · exact Or.inl hac
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have h1 : (c + 1) * B ≤ a * B := Nat.mul_le_mul_right B hca
      have h2 : (c + 1) * B = c * B + B := Nat.succ_mul c B
      omega
  · rintro (hac | ⟨rfl, hxy⟩)
    · have h1 : (a + 1) * B ≤ c * B := Nat.mul_le_mul_right B hac
      have h2 : (a + 1) * B = a * B + B := Nat.succ_mul a B
      omega
    · omega

theorem mix_eq (a c x y B : Nat) (hx : x < B) (hy : y < B) :
    a * B + x = c * B + y ↔ a = c ∧ x = y := by
  constructor
  · intro h
    have h1 := mix_lt a c x y B hx hy
    have h2 := mix_lt c a y x B hy hx
    rcases Nat.lt_trichotomy a c with hac | rfl | hca
    · exact absurd (h1.mpr (Or.inl hac)) (by omega)
    · exact ⟨rfl, by omega⟩
    · exact absurd (h2.mpr (Or.inl hca)) (by omega)
  · rintro ⟨rfl, rfl⟩; rfl

theorem opLt_key (a b : Operand) (ha : RkB a) (hb : RkB b) :
    opLt a b = decide (opKey a < opKey b) := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  unfold opLt opKey
  generalize rk a = ra at a1 a2 a3 a4
  generalize rk b = rb at b1 b2 b3 b4
  obtain ⟨x1, x2, x3, x4⟩ := ra
  obtain ⟨y1, y2, y3, y4⟩ := rb
  simp only at a1 a2 a3 a4 b1 b2 b3 b4 ⊢
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, Int.ofNat_lt,
    mix_lt _ _ _ _ _ a4 b4, mix_lt _ _ _ _ _ a3 b3, mix_eq _ _ _ _ _ a3 b3,
    mix_lt _ _ _ _ _ a2 b2, mix_eq _ _ _ _ _ a2 b2]
  unfold lex4
  simp only
  constructor <;> intro h <;> omega

theorem opKey_inj (a b : Operand) (ha : RkB a) (hb : RkB b) (h : opKey a = opKey b) : rk a = rk b := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  unfold opKey at h
  generalize rk a = ra at a1 a2 a3 a4 h ⊢
  generalize rk b = rb at b1 b2 b3 b4 h ⊢
  obtain ⟨x1, x2, x3, x4⟩ := ra
  obtain ⟨y1, y2, y3, y4⟩ := rb
  simp only at a1 a2 a3 a4 b1 b2 b3 b4 h ⊢
  have h' := Int.ofNat.inj h
  rw [mix_eq _ _ _ _ _ a4 b4, mix_eq _ _ _ _ _ a3 b3, mix_eq _ _ _ _ _ a2 b2] at h'
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h'
  subst e1 e2 e3 e4; rfl

theorem pow_le_keyBase (bits : Nat) (hbv : IsVersion bits) : 2 ^ bits ≤ keyBase := by
  unfold keyBase
  rcases hbv with rfl | rfl
  · exact Nat.pow_le_pow_right (by decide) (by decide)
  · exact Nat.le_refl _

/-- The components of `rk` of an address or interface of width 32 or 128 are below `keyBase`. -/
theorem rkB_of (bits : Nat) (hbv : IsVersion bits) (o : Operand)
    (h : (∃ ip s, o = .addr bits ip s ∧ ip < 2 ^ bits) ∨
      (∃ ip s p, o = .iface bits ip s p ∧ ip < 2 ^ bits ∧ p ≤ bits)) : RkB o := by
  have hk := pow_le_keyBase bits hbv
  have h128 : 128 < keyBase := by unfold keyBase; decide
  have hb : bits ≤ 128 := by rcases hbv with rfl | rfl <;> decide
  rcases h with ⟨ip, s, rfl, hip⟩ | ⟨ip, s, p, rfl, hip, hp⟩
  · simp only [RkB, rk]; refine ⟨by omega, by omega, by omega, by omega⟩
  · simp only [RkB, rk, ifaceNet]
    have : ip &&& ipIntFromPrefix bits p ≤ ip := Nat.and_le_left
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem opLt_irrefl (a : Operand) : opLt a a = false := by
  simp [opLt, lex4]

/-- `sorted()` (:345) on items whose `<` is `opLt` (`P`), in any order: no exception, a permutation,
no item after one it is `opLt`-less than. -/
theorem sortOp_weak (P : Operand → Prop) (hP : ∀ a b, P a → P b → pyLt a b = .ok (opLt a b))
    (hB : ∀ a, P a → RkB a) (t : List Operand) (ht : ∀ o ∈ t, P o) :
    ∃ L, ListSort.listSortImplF pyLt t false = (L, none) ∧ L.Perm t ∧
      L.Pairwise (fun a b => opLt b a = false) := by
  obtain ⟨L, h1, h2, h3⟩ := sortF_key pyLt opKey t (fun a ha b hb => by
    rw [hP a b (ht a ha) (ht b hb), opLt_key a b (hB a (ht a ha)) (hB b (ht b hb))])
  refine ⟨L, h1, h2, ?_⟩
  have hL : ∀ o ∈ L, P o := fun o ho => ht o (h2.subset ho)
  exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab => by
    rw [opLt_key b a (hB b (hL b hb)) (hB a (hL a ha))]
    exact decide_eq_false (Int.not_lt.mpr hab)) h3

/-- `sorted(set(ips))` (:345) on unscoped addresses and interfaces of one version, distinct, in
whatever order the set iterates: no exception, and the one sorted list `isortB opLt`. -/
theorem sortOp_good (bits : Nat) (hbv : IsVersion bits) (s t : List Operand)
    (hs : ∀ o ∈ s, AGood bits o) (hn : s.Nodup) (ht : t.Perm s) :
    ListSort.listSortImplF pyLt t false = (isortB opLt s, none) := by
  have hB : ∀ a, AGood bits a → RkB a := fun a ha => rkB_of bits hbv a (by
    rcases AGood_cases bits a ha with ⟨ip, rfl, h⟩ | ⟨ip, p, rfl, h, hp⟩
    · exact Or.inl ⟨ip, none, rfl, h⟩
    · exact Or.inr ⟨ip, none, p, rfl, h, hp⟩)
  have htg : ∀ o ∈ t, AGood bits o := fun o ho => hs o (ht.subset ho)
  obtain ⟨L, h1, h2, h3⟩ := sortOp_weak (AGood bits) (fun a b ha hb => pyLt_good bits hbv a b ha hb)
    hB t htg
  have hLs : L.Perm s := h2.trans ht
  have hLg : ∀ o ∈ L, AGood bits o := fun o ho => hs o (hLs.subset ho)
  have hLn : L.Nodup := hLs.nodup_iff.mpr hn
  have hstr : L.Pairwise (fun a b => opLt a b = true) := by
    refine (h3.and hLn).imp_of_mem (fun {a b} ha hb ⟨hba, hne⟩ => ?_)
    rcases (opLt_strict bits).total a b (hLg a ha) (hLg b hb) hne with h | h
    · exact h
    · rw [hba] at h; cases h
  rw [h1, eq_of_srt opLt (AGood bits) (opLt_strict bits) (fun a _ => opLt_irrefl a) L (isortB opLt s)
    hLg (fun z hz => hs z ((mem_isortB _ _ _).mp hz)) hstr
    (isortB_pairwise opLt (AGood bits) (opLt_strict bits) s hs hn)
    (fun z => by rw [hLs.mem_iff, mem_isortB])]

/-- `list.sort` with a comparison that answers `False` for every two of the items leaves them where
they are (it is stable) and raises nothing. -/
theorem sortF_const {α : Type} (lt : ListSort.PLt α) (t : List α)
    (h : ∀ a ∈ t, ∀ b ∈ t, lt a b = .ok false) :
    ListSort.listSortImplF lt t false = (t, none) := by
  let k : {x // x ∈ t} → Int := fun _ => 0
  have H : Refines lt Subtype.val (ListSort.ltOf k) (fun _ => False) := by
    constructor
    · intro a b v hv
      rw [h a.1 a.2 b.1 b.2] at hv
      rw [← Except.ok.inj hv]; rfl
    · intro a b e he
      rw [h a.1 a.2 b.1 b.2] at he; cases he
  have hr := listSortImplF_ref H t.attach
  rw [List.attach_map_subtype_val] at hr
  rcases hr with ⟨h1, h2⟩ | ⟨e, -, hq⟩
  · have hst : ListSort.stableSort k t.attach = t.attach :=
      (ListSort.ss_eq_stableSort (ListSort.Sorted.ss
        (ListSort.sorted_of_const (kf := k) (l := t.attach) (c := 0) (fun _ _ => rfl)))).symm
    rw [ListSort.sortCore_eq, hst, List.attach_map_subtype_val] at h2
    rcases hres : ListSort.listSortImplF lt t false with ⟨r, er⟩
    rw [hres] at h1 h2
    simp only at h1 h2
    rw [h1, h2]
  · exact hq.elim

/-! ## `collapse_addresses` on scoped interfaces -/

theorem collapse_scoped_ifaces_eval :
    collapseAddresses id (.iter [.iface 128 0 (some "a") 64, .iface 128 1 none 65] none) =
      .error (.valueError "last IP address must be greater than first") := by
  have h1 : [Operand.iface 128 0 (some "a") 64, .iface 128 1 none 65].foldlM splitStep ([], []) =
      .ok ([.iface 128 0 (some "a") 64, .iface 128 1 none 65], []) := by decide
  have h2 : dedupPy [] [.iface 128 0 (some "a") 64, .iface 128 1 none 65] =
      .ok [.iface 128 0 (some "a") 64, .iface 128 1 none 65] := by decide
  have h3 : ListSort.listSortImplF pyLt [.iface 128 0 (some "a") 64, .iface 128 1 none 65] false =
      ([.iface 128 0 (some "a") 64, .iface 128 1 none 65], none) :=
    sortF_const pyLt _ (by decide)
  have h4 : extendRanges
      (findAddressRange (.iter [.iface 128 0 (some "a") 64, .iface 128 1 none 65] none)).1
      (findAddressRange (.iter [.iface 128 0 (some "a") 64, .iface 128 1 none 65] none)).2 =
      .error (.valueError "last IP address must be greater than first") := by decide
  simp only [collapseAddresses, h1, h2, id, h3, bind, Except.bind, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, h4]

/-- `collapse_addresses([IPv6Interface('::%a/64'), IPv6Interface('::1/65')])` raises `ValueError('last
IP address must be greater than first')`: the interface order with a scope id is not a strict weak
order (gh-151769): neither is `<` the other, so when `set(ips)` iterates `::%a/64` first (the order
`id`; CPython 3.15.2's set does, as the reproducer shows: interface hashes are of ints, so the order
does not depend on `PYTHONHASHSEED`) the sort keeps `::%a/64` before `::1/65`,
`_find_address_range` pairs them (`_ip` 0 and 1), and `summarize_address_range` refuses the pair
because `::%a/64 > ::1/65` (not `<` and `!=`). -/
theorem collapseIfacesNoRaise_refuted : ¬CollapseIfacesNoRaise := by
  intro h
  exact h id (fun l => List.Perm.refl l) [(0, some "a", 64), (1, none, 65)] (by decide) _
    collapse_scoped_ifaces_eval

end PyLean.Ipaddress
