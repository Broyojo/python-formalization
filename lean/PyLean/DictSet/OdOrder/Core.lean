import PyLean.DictSet.OdOrder.World

/-!
What the programs of Objects/odictobject.c do to an od of World.lean whose list, table and dict are in step: lookups, the table that is
made again, a new item, an item that goes.
-/

namespace PyLean.DictSet.OdObj.Order

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {κ : Type} [DecidableEq κ] {C : Cfg κ}

/-! ### Entries -/

/-- The hashes are those of the keys, and no two entries have equal keys. -/
structure Ents (C : Cfg κ) (l : Entries κ) : Prop where
  hash : ∀ (j : Nat) x, l[j]? = some (some x) → x.2.1 = C.h x.1
  uniq : ∀ (i j : Nat) x y, l[i]? = some (some x) → l[j]? = some (some y) → C.e x.1 y.1 = true → i = j

omit [DecidableEq κ] in
theorem plain (F : Fine C) : Plain (keysE C) C.e C.h :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, F.refl, F.symm, F.trans, F.agree⟩

theorem look_hit (F : Fine C) {s : S κ} {i j : Nat} {x} (E : Ents C (s.obj i).d.ents) (hx : (s.obj i).d.ents[j]? = some (some x)) {k : Ob κ}
    (hk : C.e x.1 k = true) : look C i k (C.h k) s = (.ok (some j), s) := by
  simp only [look, scan_plain (plain F) _ k s E.hash]
  have hi : isKey C.e (s.obj i).d.ents k j = true := by simp only [isKey, hx, Option.join_some, hk]
  cases hj : (C.probe (s.obj i).d.ents (C.h k)).find? (isKey C.e (s.obj i).d.ents k) with
  | none =>
    have hm := F.reach _ j x hx
    rw [E.hash j x hx, F.agree _ _ hk] at hm
    exact absurd hi (List.find?_eq_none.1 hj j hm)
  | some n =>
    have hy := List.find?_some hj
    simp only [isKey] at hy
    cases hc : (s.obj i).d.ents[n]?.join with
    | none => rw [hc] at hy; cases hy
    | some y =>
      rw [hc] at hy
      rw [E.uniq n j y x (Option.join_eq_some_iff.1 hc) hx (F.trans _ _ _ hy (F.symm _ _ hk))]

theorem look_miss (F : Fine C) {s : S κ} {i : Nat} (E : Ents C (s.obj i).d.ents) {k : Ob κ}
    (hk : ∀ (j : Nat) x, (s.obj i).d.ents[j]? = some (some x) → C.e x.1 k = false) : look C i k (C.h k) s = (.ok none, s) := by
  simp only [look, scan_plain (plain F) _ k s E.hash]
  have hf : (C.probe (s.obj i).d.ents (C.h k)).find? (isKey C.e (s.obj i).d.ents k) = none := by
    refine List.find?_eq_none.2 fun j _ => ?_
    simp only [isKey]
    cases hc : (s.obj i).d.ents[j]?.join with
    | none => simp
    | some y => simp [hk j y (Option.join_eq_some_iff.1 hc)]
  rw [hf]

/-! ### An od before and after its table is made again -/

/-- `T` has the nodes of `ns`, each at the index of the entry with its key, and nothing else. -/
def TabOf (f : OdF (Ob κ) Nat Nat) (ns : List Nat) (l : Entries κ) (T : Nat → Option Nat) : Prop :=
  ∀ j n, T j = some n ↔ n ∈ ns ∧ ∃ x, l[j]? = some (some x) ∧ x.1 = f.key n

/-- The table was made for the keys object that the dict has now. -/
def Fresh (o : ObjS κ) : Prop := o.f.sentinel = some o.d.kid ∧ o.f.fastSize = 2 ^ o.d.log2

/-- The nodes `ns` of the od `i`: each has an entry; the dict can have more. `ub` and `kb` bound the addresses of nodes and of keys
objects. -/
structure Pre (C : Cfg κ) (o : ObjS κ) (ub kb : Nat) (ns : List Nat) : Prop where
  lists : Lists o.f ns
  hash : ∀ n ∈ ns, o.f.hash n = C.h (o.f.key n)
  ent : ∀ n ∈ ns, ∃ (j : Nat) (x : _), o.d.ents[j]? = some (some x) ∧ x.1 = o.f.key n
  inj : ∀ n ∈ ns, ∀ m ∈ ns, o.f.key n = o.f.key m → n = m
  ents : Ents C o.d.ents
  tab : Fresh o → TabOf o.f ns o.d.ents o.f.fast
  nlt : ∀ n ∈ ns, n < ub
  sent : ∀ k, o.f.sentinel = some k → k < kb
  kid : o.d.kid < kb

/-- `o'` is `o` with another table. -/
def Retab (o o' : ObjS κ) : Prop :=
  ∃ t z q, o' = { o with f := { o.f with fast := t, fastSize := z, sentinel := q } }

theorem Retab.refl (o : ObjS κ) : Retab o o := ⟨_, _, _, rfl⟩

omit [DecidableEq κ] in
theorem lists_congr {f f' : OdF (Ob κ) Nat Nat} {ns : List Nat} (h1 : f'.first = f.first) (h2 : f'.last = f.last) (h3 : f'.next = f.next)
    (h4 : f'.prev = f.prev) (L : Lists f ns) : Lists f' ns :=
  ⟨h1 ▸ L.first, h2 ▸ L.last, seg_congr (fun _ _ => by rw [h3]) (fun _ _ => by rw [h4]) L.seg, L.nodup⟩

@[simp] theorem mod_same (i : Nat) (g : ObjS κ → ObjS κ) (s : S κ) : (modObj i g s).obj i = g (s.obj i) := by simp [modObj]
@[simp] theorem mod_ne {i j : Nat} (g : ObjS κ → ObjS κ) (s : S κ) (h : j ≠ i) : (modObj i g s).obj j = s.obj j := by simp [modObj, h]
@[simp] theorem mod_mod (i : Nat) (g g' : ObjS κ → ObjS κ) (s : S κ) : modObj i g (modObj i g' s) = modObj i (fun o => g (g' o)) s := by
  simp only [modObj, upd_same]
  congr 1
  funext x; simp only [upd]; split <;> simp_all

/-- The state after the od `i` became `o`, and with these next free addresses. -/
def After (s : S κ) (i : Nat) (o : ObjS κ) (nb kb : Nat) : S κ := { s with obj := upd s.obj i o, nodes := nb, kids := kb }
@[simp] theorem after_same (s : S κ) (i : Nat) (o : ObjS κ) (nb kb : Nat) : (After s i o nb kb).obj i = o := by simp [After]
@[simp] theorem after_ne (s : S κ) {i j : Nat} (o : ObjS κ) (nb kb : Nat) (h : j ≠ i) : (After s i o nb kb).obj j = s.obj j := by simp [After, h]
@[simp] theorem after_nodes (s : S κ) (i : Nat) (o : ObjS κ) (nb kb : Nat) : (After s i o nb kb).nodes = nb := rfl
@[simp] theorem after_kids (s : S κ) (i : Nat) (o : ObjS κ) (nb kb : Nat) : (After s i o nb kb).kids = kb := rfl
@[simp] theorem after_objs (s : S κ) (i : Nat) (o : ObjS κ) (nb kb : Nat) : (After s i o nb kb).objs = s.objs := rfl
@[simp] theorem after_its (s : S κ) (i : Nat) (o : ObjS κ) (nb kb : Nat) : (After s i o nb kb).its = s.its := rfl
theorem upd_upd {β : Type} (f : Nat → β) (i : Nat) (a b : β) : upd (upd f i a) i b = upd f i b := by
  funext x; simp only [upd]; split <;> rfl
@[simp] theorem after_after (s : S κ) (i : Nat) (o o' : ObjS κ) (nb kb nb' kb' : Nat) :
    After (After s i o nb kb) i o' nb' kb' = After s i o' nb' kb' := by simp only [After, upd_upd]
theorem mod_eq (i : Nat) (g : ObjS κ → ObjS κ) (s : S κ) : modObj i g s = After s i (g (s.obj i)) s.nodes s.kids := rfl
theorem after_self (i : Nat) (s : S κ) : After s i (s.obj i) s.nodes s.kids = s := by
  have : upd s.obj i (s.obj i) = s.obj := by funext x; simp only [upd]; split <;> simp_all
  simp only [After, this]

variable (C) in
theorem memW (i slot : Nat) : Mem (odW C i slot).toNodeW where
  get od s := by simp [odW]
  set od od' s := by simp [odW]

/-! ### The table is made again -/

theorem raw_hit (F : Fine C) {s : S κ} {i j slot : Nat} {x} (E : Ents C (s.obj i).d.ents) (hx : (s.obj i).d.ents[j]? = some (some x)) {k : Ob κ}
    (hk : C.e x.1 k = true) : indexRawP (odW C i slot).ow k (C.h k) s = (.ok j, s) := by
  have : (odW C i slot).ow.lookup k (C.h k) s = (.ok (some j), s) := look_hit F E hx hk
  simp only [indexRawP, bind_run, read, this, pure_run]

theorem raw_miss (F : Fine C) {s : S κ} {i slot : Nat} (E : Ents C (s.obj i).d.ents) {k : Ob κ}
    (hk : ∀ (j : Nat) x, (s.obj i).d.ents[j]? = some (some x) → C.e x.1 k = false) :
    indexRawP (odW C i slot).ow k (C.h k) s = (.ok (s.obj i).d.ents.length, s) := by
  have : (odW C i slot).ow.lookup k (C.h k) s = (.ok none, s) := look_miss F E hk
  simp only [indexRawP, bind_run, read, this]; rfl

theorem fill (F : Fine C) {s : S κ} {i slot ub kb : Nat} {ns : List Nat} (P : Pre C (s.obj i) ub kb ns) :
    ∀ (t a : List Nat) (T : Nat → Option Nat) (n : Nat) (p : Option Nat), ns = a ++ t → Seg (s.obj i).f p t none →
      TabOf (s.obj i).f a (s.obj i).d.ents T → t.length < n →
      ∃ T', whileX (fillPass (odW C i slot).toNodeW) n (t.head?, T) s = (.ok T', s) ∧ TabOf (s.obj i).f ns (s.obj i).d.ents T'
  | t, a, T, 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | [], a, T, n + 1, p, h, _, hT, _ => ⟨T, rfl, by simpa [h] using hT⟩
  | m :: t, a, T, n + 1, p, h, hs, hT, hn => by
    have hm : m ∈ ns := by simp [h]
    obtain ⟨j, x, h1, h2⟩ := P.ent m hm
    have R := raw_hit (slot := slot) F P.ents h1 (k := (s.obj i).f.key m) (by rw [h2]; exact F.refl _)
    have hnx : (s.obj i).f.next m = t.head? := by simpa using hs.2.1
    have hT' : TabOf (s.obj i).f (a ++ [m]) (s.obj i).d.ents (upd T j (some m)) := by
      intro j' n'
      by_cases hj : j' = j
      · subst hj
        simp only [upd_same, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨by simp, x, h1, h2⟩
        · rintro ⟨hn', y, hy, hk⟩
          rw [h1] at hy; simp only [Option.some.injEq] at hy; subst hy
          exact P.inj m hm n' (by rw [h]; simp at hn' ⊢; grind) (by rw [← h2, hk])
      · rw [upd_ne _ _ hj, hT j' n']
        constructor
        · rintro ⟨h3, h4⟩; exact ⟨by simp [h3], h4⟩
        · rintro ⟨h3, y, h4, h5⟩
          rcases List.mem_append.1 h3 with h3 | h3
          · exact ⟨h3, y, h4, h5⟩
          · rw [List.mem_singleton] at h3; subst h3
            exact absurd (P.ents.uniq j' j y x h4 h1 (by rw [h5, h2]; exact F.refl _)) hj
    obtain ⟨T', h3, h4⟩ := fill F P t (a ++ [m]) _ n (some m) (by simp [h]) hs.2.2 hT' (by simpa using hn)
    refine ⟨T', ?_, h4⟩
    have hh := P.hash m hm
    have q1 : ((odW C i slot).toNodeW.od s) = (s.obj i).f := rfl
    simp only [whileX, List.head?_cons, bind_run, fillPass, read, q1, hh, R, pure_run, hnx]
    exact h3

theorem pre_retab {o : ObjS κ} {ub kb : Nat} {ns : List Nat} (P : Pre C o ub kb ns) {t : Nat → Option Nat} {z : Nat} {q : Option Nat}
    (hq : ∀ k, q = some k → k < kb) (ht : Fresh { o with f := { o.f with fast := t, fastSize := z, sentinel := q } } → TabOf o.f ns o.d.ents t) :
    Pre C { o with f := { o.f with fast := t, fastSize := z, sentinel := q } } ub kb ns :=
  ⟨lists_congr (f := o.f) rfl rfl rfl rfl P.lists, P.hash, P.ent, P.inj, P.ents, ht, P.nlt, hq, P.kid⟩

/-- `_odict_resize`, if it is needed: the table is that of the entries, and nothing else changes. -/
theorem refresh (F : Fine C) {s : S κ} {i slot ub kb fuel : Nat} {ns : List Nat} (P : Pre C (s.obj i) ub kb ns) (hn : ns.length < fuel)
    (k : Ob κ) (h : Int) : ∃ o', Retab (s.obj i) o' ∧ Pre C o' ub kb ns ∧ Fresh o' ∧
      getIndexP (odW C i slot).toNodeW fuel k h s = indexRawP (odW C i slot).ow k h (After s i o' s.nodes s.kids) := by
  have q1 : ((odW C i slot).toNodeW.od s) = (s.obj i).f := rfl
  have q2 : (odW C i slot).ow.keys s = (s.obj i).d.kid := rfl
  have q3 : (odW C i slot).log2 (s.obj i).d.kid s = (s.obj i).d.log2 := rfl
  by_cases hf : Fresh (s.obj i)
  · refine ⟨s.obj i, .refl _, P, hf, ?_⟩
    simp only [getIndexP, bind_run, read, q1, q2, q3, hf.1, hf.2, ne_eq, not_true_eq_false, decide_false, Bool.or_self,
      Bool.false_eq_true, ite_false, after_self]
  · obtain ⟨T, h1, h2⟩ := fill (slot := slot) F P ns [] (fun _ => none) fuel none rfl P.lists.seg (by intro j n; simp) hn
    refine ⟨{ s.obj i with f := { (s.obj i).f with fast := T, fastSize := 2 ^ (s.obj i).d.log2, sentinel := some (s.obj i).d.kid } },
      ⟨_, _, _, rfl⟩, pre_retab P (by simpa using P.kid) (fun _ => h2), ⟨rfl, rfl⟩, ?_⟩
    have hs : (decide ((s.obj i).f.sentinel ≠ some (s.obj i).d.kid) || decide ((s.obj i).f.fastSize ≠ 2 ^ (s.obj i).d.log2)) = true := by
      by_cases a : (s.obj i).f.sentinel = some (s.obj i).d.kid
      · have : ¬(s.obj i).f.fastSize = 2 ^ (s.obj i).d.log2 := fun b => hf ⟨a, b⟩
        simp [this]
      · simp [a]
    have q4 (n : Nat) (s : S κ) : (odW C i slot).newTable n s = (.ok (), s) := rfl
    simp only [getIndexP, bind_run, read, q1, q2, q3, hs, ite_true, resizeP, q4, P.lists.first, h1, change, modOd]
    rfl

/-! ### The pairs -/

omit [DecidableEq κ] in
theorem mem_live {l : Entries κ} {p : Ob κ × Ob κ} : p ∈ live l ↔ ∃ (j : Nat) (h : Int), l[j]? = some (some (p.1, h, p.2)) := by
  simp only [live, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨x, hx, ⟨a, h, b⟩, rfl, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
    exact ⟨j, h, hj⟩
  · rintro ⟨j, h, hj⟩
    exact ⟨_, List.mem_of_getElem? hj, _, rfl, rfl⟩

omit [DecidableEq κ] in
theorem live_append (a b : Entries κ) : live (a ++ b) = live a ++ live b := by simp [live]

omit [DecidableEq κ] in
/-- One entry gets another value, or goes. -/
theorem live_at {v : Ob κ} : ∀ {l : Entries κ} {j : Nat} {p w : Ob κ} {h : Int}, l[j]? = some (some (p, h, w)) →
    ∃ a b, live l = a ++ (p, w) :: b ∧ live (l.modify j fun x => x.map fun (k, h, _) => (k, h, v)) = a ++ (p, v) :: b ∧
      live (l.set j none) = a ++ b
  | [], j, _, _, _, hj => by simp at hj
  | x :: l, 0, p, w, h, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
    exact ⟨[], live l, by simp [live], by simp [live], by simp [live]⟩
  | x :: l, j + 1, p, w, h, hj => by
    obtain ⟨a, b, h1, h2, h3⟩ := live_at (v := v) (l := l) (j := j) (by simpa using hj)
    refine ⟨live [x] ++ a, b, ?_, ?_, ?_⟩
    · rw [show x :: l = [x] ++ l from rfl, live_append, h1]; simp
    · rw [List.modify_succ_cons, show ∀ t, x :: t = [x] ++ t from fun _ => rfl, live_append, h2]; simp
    · rw [List.set_cons_succ, show ∀ t, x :: t = [x] ++ t from fun _ => rfl, live_append, h3]; simp

omit [DecidableEq κ] in
theorem live_filter (l : Entries κ) : live (l.filter (·.isSome)) = live l := by
  simp only [live, List.filterMap_filter]
  congr 1; funext x; cases x <;> rfl

/-- The od `i` is an exact `OrderedDict` whose list, table and dict are in step, and `l` are its pairs in order. The table is that of
the entries if it was made for the present keys object; if the dict has a new one, the next lookup makes a new table. An empty od is
so (`new_ok`), and every operation of Laws.lean keeps it; a method of `dict` called on the od does not. -/
structure Od (C : Cfg κ) (s : S κ) (i : Nat) (l : List (Ob κ × Ob κ)) : Prop where
  lt : i < s.objs
  isOd : (s.obj i).isOd = true
  nodes : ∃ ns, Pre C (s.obj i) s.nodes s.kids ns ∧ ns.map (s.obj i).f.key = l.map (·.1) ∧ l.Perm (live (s.obj i).d.ents)

/-- The keys are different. -/
def Distinct (C : Cfg κ) (l : List (Ob κ × Ob κ)) : Prop := l.Pairwise fun a b => C.e a.1 b.1 = false

theorem live_distinct {l : Entries κ} (E : Ents C l) : Distinct C (live l) := by
  refine List.pairwise_filterMap.2 (List.pairwise_iff_getElem.2 fun i j hi hj hl b hb b' hb' => ?_)
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hb'
  cases he : C.e x.1 y.1 with
  | false => rfl
  | true =>
    have := E.uniq i j x y (by rw [List.getElem?_eq_getElem hi, hx]) (by rw [List.getElem?_eq_getElem hj, hy]) he
    omega

theorem Od.distinct (F : Fine C) {s : S κ} {i : Nat} {l} (D : Od C s i l) : Distinct C l := by
  obtain ⟨ns, P, _, h⟩ := D.nodes
  refine (h.pairwise_iff ?_).2 (live_distinct P.ents)
  intro a b hab
  cases he : C.e b.1 a.1 with
  | false => rfl
  | true => rw [F.symm _ _ he] at hab; cases hab

/-- `l` with the value `v` for the key `k`: in the place of the pair whose key is equal to `k`, with the key object that is there, or
else at the end. -/
def put (C : Cfg κ) (l : List (Ob κ × Ob κ)) (k v : Ob κ) : List (Ob κ × Ob κ) :=
  if l.any fun p => C.e p.1 k then l.map fun p => if C.e p.1 k then (p.1, v) else p else l ++ [(k, v)]

theorem put_new {l : List (Ob κ × Ob κ)} {k v : Ob κ} (h : ∀ p ∈ l, C.e p.1 k = false) : put C l k v = l ++ [(k, v)] := by
  have : (l.any fun p => C.e p.1 k) = false := by
    rw [List.any_eq_false]; intro p hp; rw [h p hp]; simp
  simp [put, this]

theorem others (F : Fine C) {a b : List (Ob κ × Ob κ)} {p w k : Ob κ} (h : Distinct C (a ++ (p, w) :: b)) (hk : C.e p k = true) :
    ∀ q ∈ a ++ b, C.e q.1 k = false := by
  intro q hq
  cases he : C.e q.1 k with
  | false => rfl
  | true =>
    have h1 := List.pairwise_append.1 h
    have h2 := List.pairwise_cons.1 h1.2.1
    rcases List.mem_append.1 hq with hq | hq
    · have := h1.2.2 q hq (p, w) (by simp)
      rw [F.trans _ _ _ he (F.symm _ _ hk)] at this; cases this
    · have := h2.1 q hq
      rw [F.trans _ _ _ hk (F.symm _ _ he)] at this; cases this

theorem put_old (F : Fine C) {a b : List (Ob κ × Ob κ)} {p w k v : Ob κ} (h : Distinct C (a ++ (p, w) :: b)) (hk : C.e p k = true) :
    put C (a ++ (p, w) :: b) k v = a ++ (p, v) :: b := by
  have O := others F h hk
  have m (l : List (Ob κ × Ob κ)) (hl : ∀ q ∈ l, C.e q.1 k = false) : (l.map fun p => if C.e p.1 k then (p.1, v) else p) = l := by
    refine (List.map_congr_left fun q hq => ?_).trans (List.map_id l)
    simp [hl q hq]
  simp [put, hk, m a fun q hq => O q (by simp [hq]), m b fun q hq => O q (by simp [hq])]

end
end PyLean.DictSet.OdObj.Order
