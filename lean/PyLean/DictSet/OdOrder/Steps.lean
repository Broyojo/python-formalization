import PyLean.DictSet.OdOrder.Core

/-!
An item set, an item popped and a key moved, on an od of World.lean that is in step.
-/

namespace PyLean.DictSet.OdObj.Order

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {κ : Type} [DecidableEq κ] {C : Cfg κ}

/-! ### Which entry has a key -/

/-- The pair with the key is in the list exactly if an entry has it. -/
theorem hit_of (F : Fine C) {l : Entries κ} {m : List (Ob κ × Ob κ)} (hp : m.Perm (live l)) {k : Ob κ} {p : Ob κ × Ob κ} (h : p ∈ m) :
    ∃ (j : Nat) (hh : Int), l[j]? = some (some (p.1, hh, p.2)) := mem_live.1 (hp.mem_iff.1 h)

omit [DecidableEq κ] in
theorem miss_of {l : Entries κ} {m : List (Ob κ × Ob κ)} (hp : m.Perm (live l)) {k : Ob κ} (h : ∀ p ∈ m, C.e p.1 k = false)
    (j : Nat) (x) (hx : l[j]? = some (some x)) : C.e x.1 k = false :=
  h (x.1, x.2.2) (hp.mem_iff.2 (mem_live.2 ⟨j, x.2.1, hx⟩))

omit [DecidableEq κ] in
theorem perm_mid {a b a' b' : List (Ob κ × Ob κ)} {x : Ob κ × Ob κ} (h : (a ++ x :: b).Perm (a' ++ x :: b')) : (a ++ b).Perm (a' ++ b') :=
  (List.perm_cons x).1 ((List.perm_middle.symm.trans h).trans List.perm_middle)
omit [DecidableEq κ] in
theorem perm_mid' {a b a' b' : List (Ob κ × Ob κ)} (x : Ob κ × Ob κ) (h : (a ++ b).Perm (a' ++ b')) : (a ++ x :: b).Perm (a' ++ x :: b') :=
  (List.perm_middle.trans (h.cons x)).trans List.perm_middle.symm

/-! ### `dict[k] = v` -/

/-- The dict of an od gets an item; the od has its nodes still. -/
theorem dictSet_ok (F : Fine C) {s : S κ} {i : Nat} {ns : List Nat} {l} (P : Pre C (s.obj i) s.nodes s.kids ns) (hl : l.Perm (live (s.obj i).d.ents))
    (hns : ns.map (s.obj i).f.key = l.map (·.1)) (k v : Ob κ) :
    ∃ d kb, dictSetD C i k v (C.h k) s = (.ok (), After s i { s.obj i with d := d } s.nodes kb) ∧ s.kids ≤ kb ∧
      Pre C { s.obj i with d := d } s.nodes kb ns ∧ (put C l k v).Perm (live d.ents) ∧
      ∃ (j : Nat) (x : _), d.ents[j]? = some (some x) ∧ C.e x.1 k = true ∧ ((∀ p ∈ l, C.e p.1 k = false) → x.1 = k) := by
  have hdis : Distinct C l := by
    refine (hl.pairwise_iff ?_).2 (live_distinct P.ents)
    intro a b hab
    cases he : C.e b.1 a.1 with
    | false => rfl
    | true => rw [F.symm _ _ he] at hab; cases hab
  by_cases hk : ∀ p ∈ l, C.e p.1 k = false
  · -- a new key
    have M := miss_of hl hk
    have L := look_miss F P.ents M
    have new {T : Entries κ} (hT : ∀ (j : Nat) x, T[j]? = some (some x) → C.e x.1 k = false) (E : Ents C T) :
        Ents C (T ++ [some (k, C.h k, v)]) := by
      refine ⟨fun j x hj => ?_, fun a b x y ha hb he => ?_⟩
      · rw [List.getElem?_append] at hj
        split at hj
        · exact E.hash j x hj
        · rw [List.getElem?_singleton] at hj; split at hj <;> simp at hj; subst hj; rfl
      · rw [List.getElem?_append] at ha hb
        split at ha <;> split at hb
        · exact E.uniq a b x y ha hb he
        · rw [List.getElem?_singleton] at hb; split at hb <;> simp at hb; subst hb
          rw [hT a x ha] at he; cases he
        · rw [List.getElem?_singleton] at ha; split at ha <;> simp at ha; subst ha
          have := hT b y hb
          rw [F.symm _ _ he] at this; cases this
        · rw [List.getElem?_singleton] at ha hb; split at ha <;> split at hb <;> simp at ha hb; omega
    have keep {T : Entries κ} (h : ∀ n ∈ ns, ∃ (j : Nat) (x : _), T[j]? = some (some x) ∧ x.1 = (s.obj i).f.key n) :
        ∀ n ∈ ns, ∃ (j : Nat) (x : _), (T ++ [some (k, C.h k, v)])[j]? = some (some x) ∧ x.1 = (s.obj i).f.key n := by
      intro n hn
      obtain ⟨j, x, h1, h2⟩ := h n hn
      exact ⟨j, x, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1, h1], h2⟩
    have hperm : (put C l k v).Perm (live (s.obj i).d.ents ++ [(k, v)]) := by rw [put_new hk]; exact hl.append_right _
    cases hg : C.grow (s.obj i).d with
    | none =>
      refine ⟨{ (s.obj i).d with ents := (s.obj i).d.ents ++ [some (k, C.h k, v)] }, s.kids, ?_, Nat.le_refl _, ?_, ?_, ?_⟩
      · simp only [dictSetD, bind_run, L, read, hg, change, withEnts, mod_eq]
      · refine ⟨P.lists, P.hash, keep P.ent, P.inj, new M P.ents, fun hf j n => ?_, P.nlt, P.sent, P.kid⟩
        rw [P.tab hf j n]
        refine and_congr_right fun hn => ⟨fun ⟨x, h1, h2⟩ => ⟨x, ?_, h2⟩, fun ⟨x, h1, h2⟩ => ⟨x, ?_, h2⟩⟩
        · show ((s.obj i).d.ents ++ [some (k, C.h k, v)])[j]? = _
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1, h1]
        · simp only at h1
          rw [List.getElem?_append] at h1
          split at h1
          · exact h1
          · rw [List.getElem?_singleton] at h1; split at h1 <;> simp at h1
            subst h1
            obtain ⟨j', x', h3, h4⟩ := P.ent n hn
            have := M j' x' h3
            rw [h4, ← h2, F.refl] at this; cases this
      · simpa [live_append, live] using hperm
      · exact ⟨(s.obj i).d.ents.length, (k, C.h k, v), by simp, F.refl _, fun _ => rfl⟩
    | some z =>
      refine ⟨⟨(s.obj i).d.ents.filter (·.isSome) ++ [some (k, C.h k, v)], s.kids, z⟩, s.kids + 1, ?_, Nat.le_succ _, ?_, ?_, ?_⟩
      · simp only [dictSetD, bind_run, L, read, hg, change, mod_eq]; rfl
      · have sub (j : Nat) (x) (h : ((s.obj i).d.ents.filter (·.isSome))[j]? = some (some x)) : ∃ j' : Nat, (s.obj i).d.ents[j']? = some (some x) :=
          List.mem_iff_getElem?.1 (List.mem_filter.1 (List.mem_of_getElem? h)).1
        have E : Ents C ((s.obj i).d.ents.filter (·.isSome)) := by
          refine ⟨fun j x hj => ?_, ?_⟩
          · obtain ⟨j', h⟩ := sub j x hj; exact P.ents.hash j' x h
          · have hp : ((s.obj i).d.ents.filter (·.isSome)).Pairwise fun a b => ∀ x y, a = some x → b = some y → C.e x.1 y.1 = false := by
              refine List.Pairwise.filter _ (List.pairwise_iff_getElem.2 fun a b ha hb hab x y hx hy => ?_)
              cases he : C.e x.1 y.1 with
              | false => rfl
              | true =>
                have := P.ents.uniq a b x y (by rw [List.getElem?_eq_getElem ha, hx]) (by rw [List.getElem?_eq_getElem hb, hy]) he
                omega
            rw [List.pairwise_iff_getElem] at hp
            intro a b x y ha hb he
            obtain ⟨ha1, ha2⟩ := List.getElem?_eq_some_iff.1 ha
            obtain ⟨hb1, hb2⟩ := List.getElem?_eq_some_iff.1 hb
            rcases Nat.lt_trichotomy a b with h | h | h
            · rw [hp a b ha1 hb1 h x y ha2 hb2] at he; cases he
            · exact h
            · have := hp b a hb1 ha1 h y x hb2 ha2
              rw [F.symm _ _ he] at this; cases this
        refine ⟨P.lists, P.hash, keep fun n hn => ?_, P.inj, new (fun j x hj => ?_) E, fun hf => ?_, P.nlt,
          fun q hq => Nat.lt_succ_of_lt (P.sent q hq), Nat.lt_succ_self _⟩
        · obtain ⟨j, x, h1, h2⟩ := P.ent n hn
          obtain ⟨j', h⟩ := List.mem_iff_getElem?.1 (List.mem_filter.2 ⟨List.mem_of_getElem? h1, rfl⟩ : some x ∈ (s.obj i).d.ents.filter (·.isSome))
          exact ⟨j', x, h, h2⟩
        · obtain ⟨j', h⟩ := sub j x hj; exact M j' x h
        · exact absurd (P.sent _ hf.1) (Nat.lt_irrefl _)
      · show (put C l k v).Perm (live ((s.obj i).d.ents.filter (·.isSome) ++ [some (k, C.h k, v)]))
        rw [live_append, live_filter]; exact hperm
      · exact ⟨((s.obj i).d.ents.filter (·.isSome)).length, (k, C.h k, v), by simp, F.refl _, fun _ => rfl⟩
  · -- a key that is there
    obtain ⟨⟨p, w⟩, hp, he⟩ : ∃ p ∈ l, C.e p.1 k = true := by
      apply Classical.byContradiction
      intro hc
      refine hk fun p hp => ?_
      cases h : C.e p.1 k with
      | false => rfl
      | true => exact absurd ⟨p, hp, h⟩ hc
    obtain ⟨j, hh, hj⟩ := hit_of F hl (k := k) hp
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hp
    have L := look_hit F P.ents hj he
    obtain ⟨a', b', h1, h2, _⟩ := live_at (v := v) hj
    have get (n : Nat) (x) : ((s.obj i).d.ents.modify j fun x => x.map fun (k, h, _) => (k, h, v))[n]? = some (some x) ↔
        (n = j ∧ x = (p, hh, v)) ∨ (n ≠ j ∧ (s.obj i).d.ents[n]? = some (some x)) := by
      rw [List.getElem?_modify]
      by_cases hn : j = n
      · subst hn; simp [hj, eq_comm]
      · simp [hn, Ne.symm hn]
    have same (n : Nat) (q : Ob κ) : (∃ x, ((s.obj i).d.ents.modify j fun x => x.map fun (k, h, _) => (k, h, v))[n]? = some (some x) ∧ x.1 = q) ↔
        ∃ x, (s.obj i).d.ents[n]? = some (some x) ∧ x.1 = q := by
      simp only [get]
      by_cases hn : n = j
      · subst hn; simp [hj]
      · simp [hn]
    refine ⟨{ (s.obj i).d with ents := (s.obj i).d.ents.modify j fun x => x.map fun (k, h, _) => (k, h, v) }, s.kids, ?_, Nat.le_refl _, ?_, ?_, ?_⟩
    · simp only [dictSetD, bind_run, L, change, withEnts, mod_eq]
    · refine ⟨P.lists, P.hash, fun n hn => ?_, P.inj, ⟨fun n x hn => ?_, fun m n x y hm hn hxy => ?_⟩, fun hf m n => ?_, P.nlt, P.sent, P.kid⟩
      · obtain ⟨j', x, h3⟩ := P.ent n hn
        exact ⟨j', (same j' _).2 ⟨x, h3⟩⟩
      · rcases (get n x).1 hn with ⟨rfl, rfl⟩ | ⟨_, hn⟩
        · have := P.ents.hash _ _ hj
          exact this
        · exact P.ents.hash _ _ hn
      · obtain ⟨x', hx, ex⟩ := (same m x.1).1 ⟨x, hm, rfl⟩
        obtain ⟨y', hy, ey⟩ := (same n y.1).1 ⟨y, hn, rfl⟩
        exact P.ents.uniq m n x' y' hx hy (by rw [ex, ey]; exact hxy)
      · rw [P.tab hf m n]
        exact and_congr_right fun _ => (same m _).symm
    · rw [put_old F hdis he, h2]
      rw [h1] at hl
      exact perm_mid' _ (perm_mid hl)
    · exact ⟨j, (p, hh, v), (get _ _).2 (.inl ⟨rfl, rfl⟩), he, fun h => absurd he (by rw [h _ hp]; simp)⟩

/-! ### The node of a new key -/

/-- A list of nodes in the place of another one with the same nodes. -/
theorem pre_list {o : ObjS κ} {ub kb : Nat} {ns ns' : List Nat} (P : Pre C o ub kb ns) {f : OdF (Ob κ) Nat Nat} (L : Lists f ns')
    (hm : ∀ n, n ∈ ns' ↔ n ∈ ns) (h1 : f.key = o.f.key) (h2 : f.hash = o.f.hash) (h3 : f.fast = o.f.fast) (h4 : f.fastSize = o.f.fastSize)
    (h5 : f.sentinel = o.f.sentinel) : Pre C { o with f := f } ub kb ns' := by
  refine ⟨L, fun n hn => ?_, fun n hn => ?_, fun n hn m hm' => ?_, P.ents, fun hf j n => ?_, fun n hn => P.nlt n ((hm n).1 hn), ?_, P.kid⟩
  · rw [h1, h2]; exact P.hash n ((hm n).1 hn)
  · rw [h1]; exact P.ent n ((hm n).1 hn)
  · rw [h1]; exact P.inj n ((hm n).1 hn) m ((hm m).1 hm')
  · have := P.tab ⟨h5 ▸ hf.1, h4 ▸ hf.2⟩ j n
    rw [h3, h1, this, hm]
  · rw [h5]; exact P.sent

theorem pre_new (F : Fine C) {o : ObjS κ} {ub kb : Nat} {ns : List Nat} (P : Pre C o ub kb ns) (hf : Fresh o) {j : Nat} {x : Ob κ × Int × Ob κ}
    (hj : o.d.ents[j]? = some (some x)) (hn : ∀ n ∈ ns, o.f.key n ≠ x.1) :
    let f := { o.f with key := upd o.f.key ub x.1, hash := upd o.f.hash ub (C.h x.1) }
    Pre C { o with f := { addTail ub f with fast := upd f.fast j (some ub) } } (ub + 1) kb (ns ++ [ub]) := by
  intro f
  have hub : ub ∉ ns := fun h => Nat.lt_irrefl _ (P.nlt ub h)
  have L : Lists f ns := lists_congr (f := o.f) rfl rfl rfl rfl P.lists
  obtain ⟨L', R⟩ := addTail_is _ _ _ f ns ub L hub
  have hne {n : Nat} (h : n ∈ ns) : n ≠ ub := fun e => hub (e ▸ h)
  have k1 {n : Nat} (h : n ∈ ns) : (addTail ub f).key n = o.f.key n := by rw [R.key]; simp [f, hne h]
  have k2 : (addTail ub f).key ub = x.1 := by rw [R.key]; simp [f]
  refine ⟨lists_congr (f := addTail ub f) rfl rfl rfl rfl L', fun n h => ?_, fun n h => ?_, fun n h m h' => ?_, P.ents, fun _ a n => ?_, fun n h => ?_, ?_, P.kid⟩
  · show (addTail ub f).hash n = C.h ((addTail ub f).key n)
    rcases List.mem_append.1 h with h | h
    · rw [k1 h, R.hash]; simp only [f, upd_ne _ _ (hne h)]; exact P.hash n h
    · rw [List.mem_singleton] at h; subst h; rw [k2, R.hash]; simp [f]
  · show ∃ (j : Nat) (y : _), o.d.ents[j]? = some (some y) ∧ y.1 = (addTail ub f).key n
    rcases List.mem_append.1 h with h | h
    · rw [k1 h]; exact P.ent n h
    · rw [List.mem_singleton] at h; subst h; rw [k2]; exact ⟨j, x, hj, rfl⟩
  · show (addTail ub f).key n = (addTail ub f).key m → n = m
    rcases List.mem_append.1 h with h | h <;> rcases List.mem_append.1 h' with h' | h'
    · rw [k1 h, k1 h']; exact P.inj n h m h'
    · rw [List.mem_singleton] at h'; rw [h', k1 h, k2]; exact fun e => absurd e (hn n h)
    · rw [List.mem_singleton] at h; rw [h, k1 h', k2]; exact fun e => absurd e.symm (hn m h')
    · rw [List.mem_singleton] at h h'; rw [h, h']; exact fun _ => rfl
  · show upd o.f.fast j (some ub) a = some n ↔ n ∈ ns ++ [ub] ∧ ∃ y, o.d.ents[a]? = some (some y) ∧ y.1 = (addTail ub f).key n
    by_cases ha : a = j
    · subst ha
      simp only [upd_same, Option.some.injEq, hj, exists_eq_left']
      constructor
      · rintro rfl; exact ⟨by simp, k2.symm⟩
      · rintro ⟨h, e⟩
        rcases List.mem_append.1 h with h | h
        · rw [k1 h] at e; exact absurd e.symm (hn n h)
        · exact (List.mem_singleton.1 h).symm
    · rw [upd_ne _ _ ha, P.tab hf a n]
      constructor
      · rintro ⟨h, y, h1, h2⟩; exact ⟨by simp [h], y, h1, by rw [k1 h, h2]⟩
      · rintro ⟨h, y, h1, h2⟩
        rcases List.mem_append.1 h with h | h
        · exact ⟨h, y, h1, by rw [← k1 h, h2]⟩
        · rw [List.mem_singleton] at h; subst h
          rw [k2] at h2
          exact absurd (P.ents.uniq a j y x h1 hj (by rw [h2]; exact F.refl _)) ha
  · rcases List.mem_append.1 h with h | h
    · exact Nat.lt_succ_of_lt (P.nlt n h)
    · rw [List.mem_singleton] at h; subst h; exact Nat.lt_succ_self _
  · show ∀ q, (addTail ub f).sentinel = some q → q < kb
    rw [R.sentinel]; exact P.sent

/-- `_odict_add_new_node` for a key that has an entry: nothing but the table changes if it has a node; else a new node at the end. -/
theorem addNew_ok (F : Fine C) {s : S κ} {i slot fuel : Nat} {ns : List Nat} (P : Pre C (s.obj i) s.nodes s.kids ns) (hn : ns.length < fuel)
    {j : Nat} {x : Ob κ × Int × Ob κ} (hj : (s.obj i).d.ents[j]? = some (some x)) {k : Ob κ} (hk : C.e x.1 k = true)
    (hnew : (∀ n ∈ ns, (s.obj i).f.key n ≠ x.1) → x.1 = k) :
    ∃ o nb, addNewP (odW C i slot).toNodeW fuel k (C.h k) s = (.ok (), After s i o nb s.kids) ∧ s.nodes ≤ nb ∧ o.d = (s.obj i).d ∧
      o.isOd = (s.obj i).isOd ∧
      (((∃ n ∈ ns, (s.obj i).f.key n = x.1) ∧ nb = s.nodes ∧ Retab (s.obj i) o ∧ Pre C o nb s.kids ns) ∨
       ((∀ n ∈ ns, (s.obj i).f.key n ≠ x.1) ∧ Pre C o nb s.kids (ns ++ [s.nodes]) ∧
        (ns ++ [s.nodes]).map o.f.key = ns.map (s.obj i).f.key ++ [k])) := by
  obtain ⟨o', ⟨t, z, q, rfl⟩, P', hf, G⟩ := refresh (slot := slot) F P hn k (C.h k)
  rw [raw_hit (j := j) (x := x) F (by rw [after_same]; exact P'.ents) (by rw [after_same]; exact hj) hk] at G
  have T := P'.tab hf j
  have q1 (s : S κ) : (odW C i slot).toNodeW.od s = (s.obj i).f := rfl
  by_cases he : ∃ n ∈ ns, (s.obj i).f.key n = x.1
  · obtain ⟨n, h1, h2⟩ := he
    have ht : t j = some n := (T n).2 ⟨h1, x, hj, h2.symm⟩
    refine ⟨{ s.obj i with f := { (s.obj i).f with fast := t, fastSize := z, sentinel := q } }, s.nodes, ?_, Nat.le_refl _, rfl, rfl, .inl ⟨⟨n, h1, h2⟩, rfl, ⟨t, z, q, rfl⟩, P'⟩⟩
    simp only [addNewP, bind_run, G, read, q1, after_same, ht, Option.isSome_some, ite_true, pure_run]
  · have hne : ∀ n ∈ ns, (s.obj i).f.key n ≠ x.1 := fun n h1 h2 => he ⟨n, h1, h2⟩
    have hxk := hnew hne
    have ht : t j = none := by
      cases h : t j with
      | none => rfl
      | some n =>
        obtain ⟨h1, y, h2, h3⟩ := (T n).1 h
        rw [show (_ : ObjS κ).d.ents[j]? = some (some x) from hj] at h2
        simp only [Option.some.injEq] at h2; subst h2
        exact absurd h3.symm (hne n h1)
    have N := pre_new F P' hf (j := j) hj hne
    rw [hxk] at N
    refine ⟨_, s.nodes + 1, ?_, Nat.le_succ _, ?_, ?_, .inr ⟨hne, N, ?_⟩⟩
    · have q2 (s : S κ) : (odW C i slot).toNodeW.newNode s = (.ok s.nodes, { s with nodes := s.nodes + 1 }) := rfl
      have q3 (f) (s : S κ) : (odW C i slot).toNodeW.setOd f s = modObj i (fun o => { o with f := f }) s := rfl
      simp only [addNewP, bind_run, G, read, q1, after_same, ht, Option.isSome_none, Bool.false_eq_true, ite_false, q2, change, modOd, q3,
        mod_same, mod_mod, addTail_fast]
      simp only [modObj, After, upd_upd, upd_same]
    · rfl
    · rfl
    · have hub : s.nodes ∉ ns := fun h => Nat.lt_irrefl _ (P.nlt _ h)
      have key : (addTail s.nodes { (s.obj i).f with fast := t, fastSize := z, sentinel := q, key := upd (s.obj i).f.key s.nodes k, hash := upd (s.obj i).f.hash s.nodes (C.h k) }).key =
          upd (s.obj i).f.key s.nodes k := by simp only [addTail]; split <;> rfl
      simp only [key, List.map_append, List.map_cons, List.map_nil, upd_same]
      congr 1
      exact List.map_congr_left fun n hn => upd_ne _ _ fun e => hub (e ▸ hn)

/-! ### `od[k] = v` -/

theorem nodes_le {s : S κ} {i : Nat} {l} (D : Od C s i l) : l.length ≤ s.nodes := by
  obtain ⟨ns, P, hns, _⟩ := D.nodes
  have := List.Nodup.length_le_of_subset P.lists.nodup (l₂ := List.range s.nodes) fun n hn => List.mem_range.2 (P.nlt n hn)
  have h := congrArg List.length hns
  simp only [List.length_map, List.length_range] at this h
  omega

omit [DecidableEq κ] in
theorem len_lt {f : Nat → Ob κ} {ns : List Nat} {l : List (Ob κ × Ob κ)} {fuel : Nat} (h : ns.map f = l.map (·.1)) (hn : l.length < fuel) :
    ns.length < fuel := by
  have := congrArg List.length h
  simp only [List.length_map] at this
  omega

/-- `_PyODict_SetItem_KnownHash_LockHeld` on an od that is in step. For a key that is there `od_state` stays. -/
theorem setKnown_ok (F : Fine C) {s : S κ} {i slot fuel : Nat} {l} (D : Od C s i l) (hn : l.length < fuel) (k v : Ob κ) :
    ∃ o nb kb, setKnownP (odW C i slot) fuel k v (C.h k) s = (.ok (), After s i o nb kb) ∧ s.nodes ≤ nb ∧ s.kids ≤ kb ∧
      Od C (After s i o nb kb) i (put C l k v) ∧ ((∃ p ∈ l, C.e p.1 k = true) → o.f.state = (s.obj i).f.state) := by
  obtain ⟨ns, P, hns, hl⟩ := D.nodes
  obtain ⟨d, kb, h1, h2, P1, h4, j, x, hj, hx, hxk⟩ := dictSet_ok F P hl hns k v
  let s1 := After s i { s.obj i with d := d } s.nodes kb
  have e1 : s1.obj i = { s.obj i with d := d } := after_same ..
  have hkeys (k' : Ob κ) : (∃ n ∈ ns, (s.obj i).f.key n = k') ↔ ∃ p ∈ l, p.1 = k' := by
    rw [← List.mem_map, hns, List.mem_map]
  have hdis := D.distinct F
  have nokey (h : ∀ n ∈ ns, (s.obj i).f.key n ≠ x.1) : ∀ p ∈ l, C.e p.1 k = false := by
    intro p hp
    cases he : C.e p.1 k with
    | false => rfl
    | true =>
      obtain ⟨n, hn, hk⟩ := (hkeys p.1).2 ⟨p, hp, rfl⟩
      obtain ⟨j', y, hy, hyk⟩ := P1.ent n hn
      have hyk' : y.1 = p.1 := hyk.trans hk
      have := P1.ents.uniq j' j y x hy hj (by rw [hyk']; exact F.trans _ _ _ he (F.symm _ _ hx))
      subst this
      rw [hy] at hj; simp only [Option.some.injEq] at hj; subst hj
      exact absurd (hk.trans hyk'.symm) (h n hn)
  have PP : Pre C (s1.obj i) s1.nodes s1.kids ns := by rw [e1]; exact P1
  obtain ⟨o, nb, A, hnb, hd, ho, B⟩ := addNew_ok (slot := slot) (k := k) F PP (len_lt hns hn) (by rw [e1]; exact hj) hx
    (by rw [e1]; exact fun h => hxk (nokey h))
  refine ⟨o, nb, kb, ?_, hnb, h2, ?_, ?_⟩
  · have q (s : S κ) : (odW C i slot).dictSet k v (C.h k) s = dictSetD C i k v (C.h k) s := rfl
    simp only [setKnownP, bind_run, q, h1, addOrUndo]
    rw [A]; simp [s1]
  · rw [e1] at hd ho B
    refine ⟨by simpa using D.lt, by rw [after_same, ho]; exact D.isOd, ?_⟩
    rw [after_same]
    rcases B with ⟨⟨n, b1, b2⟩, b3, ⟨t, z, q, rfl⟩, b5⟩ | ⟨b1, b2, b3⟩
    · refine ⟨ns, b5, ?_, h4⟩
      obtain ⟨p, hp, hpx⟩ := (hkeys _).1 ⟨n, b1, b2⟩
      show ns.map (s.obj i).f.key = _
      rw [hns]
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hp
      rw [put_old F (p := p.1) (w := p.2) hdis (by rw [hpx]; exact hx)]
      simp
    · refine ⟨ns ++ [s.nodes], b2, ?_, by rw [hd]; exact h4⟩
      have hno := nokey b1
      rw [put_new hno]
      have b3 : (ns ++ [s.nodes]).map o.f.key = ns.map (s.obj i).f.key ++ [k] := b3
      rw [b3, hns]; simp
  · rintro ⟨p, hp, he⟩
    rw [e1] at B
    rcases B with ⟨_, _, ⟨t, z, q, rfl⟩, _⟩ | ⟨b1, _⟩
    · rfl
    · rw [nokey b1 p hp] at he; cases he

end
end PyLean.DictSet.OdObj.Order
