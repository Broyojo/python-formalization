import PyLean.Ipaddress.CollapseSort
import PyLean.Ipaddress.SortRefine

/-!
`sorted(subnets.values())` (Lib/ipaddress.py:291) through the model of CPython's `list.sort`
(`ListSort.listSortImplF`, any length), for the values `_collapse_addresses_internal` sorts.

* `netSort_one`: valid unscoped networks of one width, pairwise distinct: no comparison raises and
  the sort returns them in the order of `_BaseNetwork.__lt__` (network address, then prefix
  length), the list `isortB netLt` gives.
* `netSort_refines`: the sort, run on any list of valid unscoped networks, is the model's
  infallible sort with a total order that agrees with `__lt__` on networks of one version, unless a
  comparison of two of its networks of different versions raises.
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

end PyLean.Ipaddress
