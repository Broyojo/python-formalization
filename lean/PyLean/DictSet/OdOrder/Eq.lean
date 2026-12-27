import PyLean.DictSet.OdOrder.Iter

/-!
`==` and `!=` of an `OrderedDict` with another one, where the order counts, and with a `dict`, where it does not
(Objects/odictobject.c:1504-1545, CPython 3.15.2), in the world of World.lean.
-/

namespace PyLean.DictSet.OdObj.Order

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {κ : Type} [DecidableEq κ] {C : Cfg κ}

/-- The two have as many pairs, and for each pair of `l` one of `m` has an equal key and an equal value: they are equal as dicts. -/
def eqItems (C : Cfg κ) (l m : List (Ob κ × Ob κ)) : Bool :=
  decide (l.length = m.length) && l.all fun p => m.any fun q => C.e q.1 p.1 && sameV C p.2 q.2

/-- The keys at the same places are equal. -/
def eqOrder (C : Cfg κ) (l m : List (Ob κ × Ob κ)) : Bool :=
  decide (l.length = m.length) && (l.zip m).all fun p => C.e p.1.1 p.2.1

theorem dictEq_ok (F : Fine C) {s : S κ} {j : Nat} {m : List (Ob κ × Ob κ)} (E : Ents C (s.obj j).d.ents) (hm : m.Perm (live (s.obj j).d.ents)) :
    ∀ L : Entries κ, (∀ x, some x ∈ L → x.2.1 = C.h x.1) →
      dictEq C j L s = (.ok ((live L).all fun p => m.any fun q => C.e q.1 p.1 && sameV C p.2 q.2), s)
  | [], _ => rfl
  | none :: L, h => dictEq_ok F E hm L fun x hx => h x (List.mem_cons_of_mem _ hx)
  | some (k, hh, x) :: L, h => by
    have ih := dictEq_ok F E hm L fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hk : hh = C.h k := h (k, hh, x) List.mem_cons_self
    subst hk
    have hdis : Distinct C m := by
      refine (hm.pairwise_iff ?_).2 (live_distinct E)
      intro a b hab
      cases he : C.e b.1 a.1 with
      | false => rfl
      | true => rw [F.symm _ _ he] at hab; cases hab
    have hl : live (some (k, C.h k, x) :: L) = (k, x) :: live L := rfl
    rw [hl, List.all_cons]
    by_cases hc : ∀ p ∈ m, C.e p.1 k = false
    · have L1 := look_miss F E (miss_of hm hc)
      have : (m.any fun q => C.e q.1 k && sameV C x q.2) = false := by
        rw [List.any_eq_false]; intro q hq; simp [hc q hq]
      simp only [dictEq, bind_run, L1, pure_run, this, Bool.false_and]
    · obtain ⟨⟨p, w⟩, hp, he⟩ : ∃ p ∈ m, C.e p.1 k = true := by
        apply Classical.byContradiction
        intro hn
        refine hc fun p hp => ?_
        cases h : C.e p.1 k with
        | false => rfl
        | true => exact absurd ⟨p, hp, h⟩ hn
      obtain ⟨n, h', hn⟩ := hit_of F hm (k := k) hp
      have L1 := look_hit F E hn he
      have hv : valD j n s = some w := by simp [valD, hn]
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hp
      have O := others F hdis he
      have : ((a ++ (p, w) :: b).any fun q => C.e q.1 k && sameV C x q.2) = sameV C x w := by
        have z (t : List (Ob κ × Ob κ)) (ht : ∀ q ∈ t, C.e q.1 k = false) : (t.any fun q => C.e q.1 k && sameV C x q.2) = false := by
          rw [List.any_eq_false]; intro q hq; simp [ht q hq]
        rw [List.any_append, List.any_cons, z a fun q hq => O q (by simp [hq]), z b fun q hq => O q (by simp [hq])]
        simp [he]
      simp only [dictEq, bind_run, L1, read, hv, this, ite_run]
      cases sameV C x w <;> simp [ih, pure_run]

/-- What an od and a dict have in common. -/
theorem compare_ok (F : Fine C) {s : S κ} {i j : Nat} {l m : List (Ob κ × Ob κ)} (D : Od C s i l) (E : Ents C (s.obj j).d.ents) (hm : m.Perm (live (s.obj j).d.ents))
    (ne : Bool) : (world C).dictCompare (.od i) (.od j) ne s = (.ok (.bool (eqItems C l m != ne)), s) := by
  obtain ⟨ns, P, _, hl⟩ := D.nodes
  have h1 := dictEq_ok F E hm (s.obj i).d.ents fun x hx => by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx; exact P.ents.hash n x hn
  have u1 : usedD (s.obj i).d.ents = l.length := by rw [used_live, hl.length_eq]
  have u2 : usedD (s.obj j).d.ents = m.length := by rw [used_live, hm.length_eq]
  show (do let r ← if usedD (s.obj i).d.ents = usedD (s.obj j).d.ents then dictEq C j (s.obj i).d.ents else pure false
           return .bool (r != ne) : M κ (Ob κ)) s = _
  rw [u1, u2, ← hl.all_eq] at *
  by_cases h : l.length = m.length
  · simp only [h, ite_true, bind_run, h1, pure_run, eqItems, decide_true, Bool.true_and]
  · simp only [h, ite_false, bind_run, pure_run, eqItems, decide_false, Bool.false_and]

theorem keys_ok (F : Fine C) {s : S κ} {i j fuel : Nat} {l m} (D : Od C s i l) (D' : Od C s j m) (hn : l.length < fuel) :
    keysEqualP ((world C).od (.od i)).od ((world C).od (.od j)).od (world C).eqBool fuel s = (.ok (eqOrder C l m), s) := by
  obtain ⟨ns, P, h1, _⟩ := D.nodes
  obtain ⟨ns', P', h2, _⟩ := D'.nodes
  have := keysEqualLaw_proven (S κ) (Ob κ) Nat Nat (fun s => (s.obj i).f) (fun s => (s.obj j).f) (fun a b => decide (a = b) || C.e a b) ns ns' s fuel
    P.lists P'.lists (len_lt h1 hn)
  refine this.trans ?_
  have n1 : ns.length = l.length := by simpa using congrArg List.length h1
  have n2 : ns'.length = m.length := by simpa using congrArg List.length h2
  have e : (fun p : Nat × Nat => (decide ((s.obj i).f.key p.1 = (s.obj j).f.key p.2) || C.e ((s.obj i).f.key p.1) ((s.obj j).f.key p.2))) =
      fun p => (fun q : Ob κ × Ob κ => C.e q.1 q.2) (Prod.map (s.obj i).f.key (s.obj j).f.key p) := by
    funext p
    by_cases h : (s.obj i).f.key p.1 = (s.obj j).f.key p.2
    · simp [h, F.refl]
    · simp [h]
  have z : (ns.zip ns').all (fun p => (fun q : Ob κ × Ob κ => C.e q.1 q.2) (Prod.map (s.obj i).f.key (s.obj j).f.key p)) =
      (l.zip m).all (fun p => C.e p.1.1 p.2.1) := by
    have a1 := List.all_map (l := ns.zip ns') (f := Prod.map (s.obj i).f.key (s.obj j).f.key) (p := fun q : Ob κ × Ob κ => C.e q.1 q.2)
    have a2 := List.all_map (l := l.zip m) (f := Prod.map (fun p : Ob κ × Ob κ => p.1) (fun p : Ob κ × Ob κ => p.1)) (p := fun q : Ob κ × Ob κ => C.e q.1 q.2)
    rw [← List.zip_map, h1, h2] at a1
    rw [← List.zip_map] at a2
    exact a1.symm.trans a2
  rw [n1, n2, e, z]; rfl

omit [DecidableEq κ] in
theorem order_perm (F : Fine C) {l m : List (Ob κ × Ob κ)} (h : l.Perm m) (hd : Distinct C m) : eqOrder C l m = true ↔ l = m := by
  constructor
  · intro ho
    simp only [eqOrder, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ho
    refine List.ext_getElem ho.1 fun n h1 h2 => ?_
    have hz : (l[n], m[n]) ∈ l.zip m := by
      have hlt : n < (l.zip m).length := by rw [List.length_zip]; omega
      have := List.getElem_mem hlt
      rwa [List.getElem_zip] at this
    have he := ho.2 _ hz
    obtain ⟨n', h3, h4⟩ := List.mem_iff_getElem.1 (h.mem_iff.1 (List.getElem_mem h1))
    have := List.pairwise_iff_getElem.1 hd
    rcases Nat.lt_trichotomy n n' with hl | rfl | hl
    · have := this n n' h2 h3 hl
      rw [h4, F.symm _ _ he] at this; cases this
    · exact h4.symm
    · have := this n' n h3 h2 hl
      rw [h4, he] at this; cases this
  · rintro rfl
    simp only [eqOrder, decide_true, Bool.true_and, List.all_eq_true]
    intro p hp
    have : ∀ (l : List (Ob κ × Ob κ)) p, p ∈ l.zip l → p.1 = p.2 := by
      intro l; induction l with
      | nil => simp
      | cons x l ih => intro p hp; simp at hp; rcases hp with rfl | hp; · rfl
                       exact ih p hp
    rw [this l p hp]; exact F.refl _

theorem items_perm (F : Fine C) {l m : List (Ob κ × Ob κ)} (h : l.Perm m) : eqItems C l m = true := by
  simp only [eqItems, h.length_eq, decide_true, Bool.true_and, List.all_eq_true, List.any_eq_true]
  intro p hp
  exact ⟨p, h.mem_iff.1 hp, by simp [F.refl, sameV]⟩

/-- For every od in step with the pairs `l`:

- With another od, in step with the pairs `m` (or itself): `==` is true exactly if they are equal as dicts (as many pairs, and for each
  key an equal one with an equal value) and the keys at the same places are equal; `!=` is the opposite. If the two have the same
  pairs, in any order, `==` is true exactly if the order is the same.
- With a `dict` of the items `m`: the same without the second condition. If the dict has the same pairs, `==` is true whatever the order.

Nothing changes. -/
def EqOrder : Prop :=
  ∀ (κ : Type) [DecidableEq κ] (C : Cfg κ) (s : S κ) (i j : Nat) (l m : List (Ob κ × Ob κ)) (fuel : Nat),
    Fine C → Od C s i l → l.length < fuel →
    let cmp (op : CmpOp) := richcompareP (world C) fuel (.od i) (.od j) op s
    (Od C s j m →
      cmp .eq = (.ok (.bool (eqItems C l m && eqOrder C l m)), s) ∧ cmp .ne = (.ok (.bool !(eqItems C l m && eqOrder C l m)), s) ∧
      (l.Perm m → cmp .eq = (.ok (.bool (decide (l = m))), s))) ∧
    (Dct C s j m →
      cmp .eq = (.ok (.bool (eqItems C l m)), s) ∧ cmp .ne = (.ok (.bool !(eqItems C l m)), s) ∧
      (l.Perm m → cmp .eq = (.ok (.bool true), s)))

theorem eqOrder_proven : EqOrder := by
  intro κ _ C s i j l m fuel F D hn cmp
  have c1 (op) : cmp op = cmpP (world C) fuel (.od i) (.od j) op s := rfl
  have q1 : (world C).isOd (.od i) s = true := D.isOd
  have q2 : (world C).isAnyDict (.od j) s = true := rfl
  have q3 : (world C).bool = Ob.bool := rfl
  refine ⟨fun D' => ?_, fun D' => ?_⟩
  · have q4 : (world C).isOd (.od j) s = true := D'.isOd
    obtain ⟨ns, P, _, hm⟩ := D'.nodes
    have A := compare_ok F D P.ents hm
    have B := keys_ok F D D' hn
    have E1 : cmp .eq = (.ok (.bool (eqItems C l m && eqOrder C l m)), s) := by
      have A := A false
      cases h : eqItems C l m <;> rw [h] at A <;> rw [c1] <;>
        simp [cmpP, bind_run, read, q1, q2, q3, q4, A, B, pure_run]
    have E2 : cmp .ne = (.ok (.bool !(eqItems C l m && eqOrder C l m)), s) := by
      have A := A true
      cases h : eqItems C l m <;> rw [h] at A <;> rw [c1] <;>
        simp [cmpP, bind_run, read, q1, q2, q3, q4, A, B, pure_run]
    refine ⟨E1, E2, fun hp => ?_⟩
    rw [E1, items_perm F hp, Bool.true_and]
    have := order_perm F hp (D'.distinct F)
    by_cases h : l = m
    · rw [this.2 h]; simp [h]
    · rw [Bool.eq_false_iff.2 fun h' => h (this.1 h')]; simp [h]
  · have q4 : (world C).isOd (.od j) s = false := D'.isOd
    have A := compare_ok F D D'.ents (by rw [D'.items]) (m := m)
    have E1 : cmp .eq = (.ok (.bool (eqItems C l m)), s) := by
      rw [c1]; simp [cmpP, bind_run, read, q1, q2, q4, A false, pure_run]
    have E2 : cmp .ne = (.ok (.bool !(eqItems C l m)), s) := by
      rw [c1]; simp [cmpP, bind_run, read, q1, q2, q4, A true, pure_run]
    exact ⟨E1, E2, fun hp => by rw [E1, items_perm F hp]⟩

end
end PyLean.DictSet.OdObj.Order
