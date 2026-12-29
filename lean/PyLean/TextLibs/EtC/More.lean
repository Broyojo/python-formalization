import PyLean.TextLibs.EtC.IterLaw
import PyLean.TextLibs.EtC.ParserWrong

/-! What several calls together do: the document order of `iter()`, a deep copy with its helper, a name of expat that comes again, and the factories of the module after they are set -/

namespace PyLean.TextLibs.EtC
open PyLean
variable {ω : Type}

/-- The elements of trees one after the other, in document order: an element, all that is under it, and then what is behind it. There is a list only if the trees are finite. -/
inductive Pre (K : Obj → List Obj) : List Obj → List Obj → Prop
  | nil : Pre K [] []
  | cons {x behind a b} : Pre K (K x) a → Pre K behind b → Pre K (x :: behind) (x :: (a ++ b))
/-- Calls of `next(it)` one after the other give the elements of the list, and then no more. No element is changed. -/
def Lists (f : Obj → Nat → M ω (Option Obj)) (it : Obj) : List Obj → S ω → Prop
  | [], s => ∃ s', s'.el = s.el ∧ Ends (fun n => f it n s) (.ok none, s')
  | x :: l, s => ∃ s', s'.el = s.el ∧ Ends (fun n => f it n s) (.ok (some x), s') ∧ Lists f it l s'
/-- `iter(tag)` of a tree that nobody changes gives its elements in document order, the root first; with a tag, those for which `e.tag == tag` is true (`p`), if `==` neither raises nor changes anything. -/
def OrderLaw (f : IO ω → Obj → Nat → M ω (Option Obj)) : Prop := ∀ E it s x l size sought, ∀ p : Obj → Bool, Pre (kids s) [x] l → s.iter it = ⟨[], size, some x, sought, false⟩ →
  (sought = E.none → ∀ e, p e = true) → (sought ≠ E.none → ∀ e s', s'.el = s.el → E.eq (s.get e).tag sought s' = (.ok (p e), s')) → Lists (f E) it (l.filter p) s

/-- What is left to do for a stack of parents -/
inductive Rem (K : Obj → List Obj) : List (Obj × Nat) → List Obj → Prop
  | nil : Rem K [] []
  | cons {p k rest a b} : Pre K ((K p).drop k) a → Rem K rest b → Rem K ((p, k) :: rest) (a ++ b)
def WLists (E : IO ω) (it : Obj) : List Obj → S ω → Prop
  | [], s => ∃ s', s'.el = s.el ∧ Walk E it s (.ok none, s')
  | x :: l, s => ∃ s', s'.el = s.el ∧ Walk E it s (.ok (some x), s') ∧ WLists E it l s'
theorem wlists_goes {E : IO ω} {it : Obj} {s s' : S ω} (he : s'.el = s.el) (h : Turn E it s (.ok none, s')) : ∀ {l}, WLists E it l s' → WLists E it l s
  | [], ⟨t, e, w⟩ => ⟨t, e.trans he, .goes h w⟩
  | _ :: _, ⟨t, e, w, r⟩ => ⟨t, e.trans he, .goes h w, r⟩
theorem wlists_law {f : IO ω → Obj → Nat → M ω (Option Obj)} (hf : NextLaw f) {E : IO ω} {it : Obj} : ∀ (l : List Obj) (s : S ω), WLists E it l s → Lists (f E) it l s
  | [], s, ⟨t, e, w⟩ => ⟨t, e, hf E it s _ w⟩
  | _ :: l, s, ⟨t, e, w, r⟩ => ⟨t, e, hf E it s _ w, wlists_law hf l t r⟩
theorem kids_el {s s' : S ω} (h : s'.el = s.el) : kids s' = kids s := by funext x; simp only [kids, S.get, h]
theorem get_el {s s' : S ω} (h : s'.el = s.el) (x : Obj) : s'.get x = s.get x := by simp only [S.get, h]
theorem size_of (i' : Iter) (m : Nat) : ∃ n, (i'.stack.length < m → n = m) ∧ (m ≤ i'.stack.length → n = 2 * m) := by
  by_cases c : i'.stack.length < m
  · exact ⟨_, fun _ => rfl, fun h => absurd c (Nat.not_lt.2 h)⟩
  · exact ⟨_, fun h => absurd h c, fun _ => rfl⟩
section
variable {E : IO ω} {it sought : Obj} {p : Obj → Bool} {K : Obj → List Obj} {el : Obj → Option Elem} {tag : Obj → Obj}
/-- The walk goes on from an element that comes now, if it does for what is left after it. -/
theorem order_step (h1 : sought = E.none → ∀ e, p e = true) {s : S ω} {e : Obj} {i' : Iter} (h2 : sought ≠ E.none → ∀ s', s'.el = s.el → E.eq (s.get e).tag sought s' = (.ok (p e), s')) {l : List Obj} (hc : Comes (s.iter it) s e i') (hi : i'.sought = sought ∧ i'.gettext = false)
    (H : ∀ n, WLists E it (l.filter p) (s.putIter it { i' with stack := (e, 0) :: i'.stack, size := n })) : WLists E it ((e :: l).filter p) s := by
  obtain ⟨n, a, b⟩ := size_of i' (s.iter it).size
  have H := H n
  by_cases c : p e = true
  · rw [List.filter_cons_of_pos c]
    refine ⟨s.putIter it { i' with stack := (e, 0) :: i'.stack, size := n }, rfl, .gives (.inl ⟨e, i', n, hc, a, b, fun _ => ⟨fun _ => rfl, fun g => ?_⟩, fun g => by simp [hi.2] at g⟩), H⟩
    have g : i'.sought ≠ E.none := g
    rw [hi.1] at g
    simp only [Then, get_putIter, hi.1, h2 g (s.putIter it _) rfl, c, true_implies]
    exact ⟨trivial, nofun⟩
  · rw [List.filter_cons_of_neg c]
    have g : sought ≠ E.none := fun g => c (h1 g e)
    refine wlists_goes (s := s) (s' := s.putIter it { i' with stack := (e, 0) :: i'.stack, size := n }) rfl (.inl ⟨e, i', n, hc, a, b, fun _ => ⟨fun q => absurd (hi.1 ▸ q) g, fun _ => ?_⟩, fun g => by simp [hi.2] at g⟩) H
    simp only [Then, get_putIter, hi.1, h2 g (s.putIter it _) rfl]
    exact ⟨fun q => absurd q c, fun _ => trivial⟩
theorem order_walk (h1 : sought = E.none → ∀ e, p e = true) (s0 : S ω) (h2 : sought ≠ E.none → ∀ e s', s'.el = s0.el → E.eq (s0.get e).tag sought s' = (.ok (p e), s')) :
    ∀ (m : Nat) (st : List (Obj × Nat)) (l : List Obj) (s : S ω), 2 * l.length + st.length ≤ m → Rem (kids s0) st l → s.el = s0.el → (s.iter it).stack = st → (s.iter it).root = none → (s.iter it).sought = sought → (s.iter it).gettext = false → WLists E it (l.filter p) s := by
  intro m
  induction m with
  | zero =>
    intro st l s hm hr _ hs hroot _ _
    obtain rfl : st = [] := List.length_eq_zero_iff.1 (by omega)
    cases hr; exact ⟨s, rfl, .over hs hroot⟩
  | succ m ih =>
    intro st l s hm hr hel hs hroot hso hg
    cases hr with
    | nil => exact ⟨s, rfl, .over hs hroot⟩
    | @cons q k rest a b ha hb =>
      have hk : kids s = kids s0 := kids_el hel
      cases hd : (kids s0 q).drop k with
      | nil =>
        rw [hd] at ha; cases ha
        have none_ : (kids s q)[k]? = none := by rw [hk, List.getElem?_eq_none_iff]; exact List.drop_eq_nil_iff.1 hd
        refine wlists_goes (s := s) (s' := s.putIter it { s.iter it with stack := rest }) rfl (.inr ⟨q, k, rest, hs, none_, fun _ => rfl, fun g => by simp [hg] at g⟩) ?_
        refine ih rest _ _ ?_ hb hel (by rw [iter_put]) (by rw [iter_put]; exact hroot) (by rw [iter_put]; exact hso) (by rw [iter_put]; exact hg)
        simp only [List.nil_append, List.length_cons] at hm ⊢; omega
      | cons e behind =>
        rw [hd] at ha
        cases ha with
        | @cons _ _ a1 a2 g1 g2 =>
          have some_ : (kids s q)[k]? = some e := by rw [hk, ← List.head?_drop, hd]; rfl
          have next_ : (kids s0 q).drop (k + 1) = behind := by rw [← List.tail_drop, hd]; rfl
          refine order_step h1 (fun g s' h => by rw [get_el hel]; exact h2 g e s' (h.trans hel)) (l := (a1 ++ a2) ++ b) (.inr ⟨q, k, rest, hs, some_, rfl⟩) ⟨hso, hg⟩ fun n => ?_
          rw [List.append_assoc]
          refine ih ((e, 0) :: (q, k + 1) :: rest) _ _ ?_ (.cons (by rw [List.drop_zero]; exact g1) (.cons (by rw [next_]; exact g2) hb)) hel (by rw [iter_put]) (by rw [iter_put]; exact hroot) (by rw [iter_put]; exact hso) (by rw [iter_put]; exact hg)
          simp only [List.length_cons, List.length_append, List.cons_append] at hm ⊢; omega
end
theorem order_of {f : IO ω → Obj → Nat → M ω (Option Obj)} (hf : NextLaw f) : OrderLaw f := by
  intro E it s x l size sought p hp hi h1 h2
  refine wlists_law hf _ _ ?_
  cases hp with
  | @cons _ _ a b g1 g2 =>
    cases g2
    refine order_step h1 (fun g => h2 g x) (i' := { s.iter it with root := none }) (.inl ⟨by rw [hi], by rw [hi], rfl⟩) (by rw [hi]; exact ⟨rfl, rfl⟩) fun n => ?_
    exact order_walk h1 s h2 _ [(x, 0)] _ _ (Nat.le_refl _) (.cons (by rw [List.drop_zero]; exact g1) .nil) rfl (by rw [iter_put, hi]) (by rw [iter_put]) (by rw [iter_put, hi]) (by rw [iter_put, hi])
theorem order_law : OrderLaw (ω := ω) next := order_of next_law

/-- A deep copy as a whole. `helper` is any function that does what `deepcopy` does (its law has one solution): `__deepcopy__` uses it with itself, for the children on the next level, as its own argument `whole`. For each finite run. -/
def DeepcopyAllLaw (g : IO ω → List Nat → Obj → Obj → M ω Obj) : Prop := ∀ helper, DeepcopyOfLaw (ω := ω) helper → ∀ E deeper self memo s z,
  (Then (E.enter " in Element.__deepcopy__") s z fun _ s => ∃ y, DeepBody E (helper E (g E deeper)) self memo s y ∧ z = (y.1, E.leave y.2)) → Ends (fun n => g E (n :: deeper) self memo s) z
theorem helper_unique {f g : IO ω → (Obj → Obj → M ω Obj) → Obj → Obj → M ω Obj} (hf : DeepcopyOfLaw f) (hg : DeepcopyOfLaw g) : f = g := by
  funext E whole x memo s
  have a := hf E whole x memo s
  have b := hg E whole x memo s
  simp only at a b
  by_cases c : x = E.none ∨ E.isStrExact x = true
  · rw [a.1 c, b.1 c]
  · have c1 : x ≠ E.none := fun h => c (.inl h)
    have c2 : E.isStrExact x = false := by simpa using fun h => c (.inr h)
    have a := a.2 c1 c2
    have b := b.2 c1 c2
    have gen : (∀ k, E.deepcopy = some k → f E whole x memo s = E.call k [x, memo] s) ∧ (E.deepcopy = none → f E whole x memo s = (.error (.py (.named "RuntimeError" "deepcopy helper not found")), s)) →
        (∀ k, E.deepcopy = some k → g E whole x memo s = E.call k [x, memo] s) ∧ (E.deepcopy = none → g E whole x memo s = (.error (.py (.named "RuntimeError" "deepcopy helper not found")), s)) → f E whole x memo s = g E whole x memo s := by
      intro a b
      cases h : E.deepcopy with
      | none => rw [a.2 h, b.2 h]
      | some k => rw [a.1 k h, b.1 k h]
    cases u : E.unique x s with
    | false => exact gen (a.1 u) (b.1 u)
    | true =>
      have a := a.2 u
      have b := b.2 u
      cases d : E.isDictExact x with
      | true =>
        by_cases e : ∀ kv ∈ E.dictAt x s.w, E.isStrExact kv.1 = true ∧ E.isStrExact kv.2 = true
        · rw [(a.1 d).1 e, (b.1 d).1 e]
        · have e : ∃ kv ∈ E.dictAt x s.w, E.isStrExact kv.1 = false ∨ E.isStrExact kv.2 = false := by
            refine Classical.byContradiction fun g => e fun kv m => ⟨?_, ?_⟩
            · cases q : E.isStrExact kv.1 with | true => rfl | false => exact absurd ⟨kv, m, .inl q⟩ g
            · cases q : E.isStrExact kv.2 with | true => rfl | false => exact absurd ⟨kv, m, .inr q⟩ g
          exact gen ((a.1 d).2 e) ((b.1 d).2 e)
      | false =>
        cases e : isElemExact E x s with
        | true => rw [(a.2 d).1 e, (b.2 d).1 e]
        | false => exact gen ((a.2 d).2 e) ((b.2 d).2 e)
theorem deepcopyAll_law : DeepcopyAllLaw (ω := ω) deepcopyAll := by
  intro helper h E deeper self memo s z hz
  rw [helper_unique h deepcopyOf_law] at hz
  exact deepcopy_law E _ self memo s z hz

/-- `names` and `setNames` read and write one dict. A name that was made is found again: the same object, and nothing is decoded or kept, however often it comes, while the dict still has it. -/
def SameNameLaw (f : XIO ω → List Nat → M ω Obj) : Prop := ∀ E, (∀ l w, E.names (E.setNames l w) = l) → ∀ name v s s', f E name s = (.ok v, s') →
  ∀ t, (E.names t.w).lookup name = (E.names s'.w).lookup name → f E name t = (.ok v, t)
theorem sameName_of {f : XIO ω → List Nat → M ω Obj} (hf : UniversalLaw f) : SameNameLaw f := by
  intro E hn name v s s' h t ht
  have a := hf E name s
  refine (hf E name t).1 v (ht.trans ?_)
  cases c : (E.names s.w).lookup name with
  | some u =>
    have := h.symm.trans (a.1 u c)
    simp only [Prod.mk.injEq, Except.ok.injEq] at this
    rw [this.2, c, this.1]
  | none =>
    have a := a.2 c (if 125 ∈ name then 123 :: name else name) (fun h => if_pos h) (fun h => if_neg h)
    rw [h] at a
    simp only [Then] at a
    split at a
    · simp only [Prod.mk.injEq, Except.ok.injEq] at a
      rw [a.2, a.1]; simp only [hn, List.lookup_cons, beq_self_eq_true]
    · simp at a
theorem sameName_law : SameNameLaw (ω := ω) universal := sameName_of universal_law

/-- The two fields of the module are read and written by `factories`, `setCommentFactory` and `setPiFactory`, and a new tuple does not touch them. After `_set_factories(comment, pi)` they are the two objects, NULL for None; after an exception they are as they were, also if only the second argument was wrong. -/
def FactoriesLaw (f : BIO ω → Obj → Obj → M ω Obj) : Prop := ∀ E, (∀ c w, E.factories (E.setCommentFactory c w) = (c, (E.factories w).2)) → (∀ p w, E.factories (E.setPiFactory p w) = ((E.factories w).1, p)) →
  (∀ l s, E.factories (E.newTuple l s).2.w = E.factories s.w) → ∀ comment pi s,
  (∀ t s', f E comment pi s = (.ok t, s') → ∀ c p, (comment = E.none → c = none) → (comment ≠ E.none → c = some comment) → (pi = E.none → p = none) → (pi ≠ E.none → p = some pi) → E.factories s'.w = (c, p)) ∧
  ∀ e s', f E comment pi s = (.error e, s') → E.factories s'.w = E.factories s.w
theorem factories_of {f : BIO ω → Obj → Obj → M ω Obj} (hf : SetFactoriesLaw f) : FactoriesLaw f := by
  intro E h1 h2 h3 comment pi s
  have a := hf E comment pi s
  simp only at a
  by_cases b1 : E.isCallable comment = false ∧ comment ≠ E.none
  · have a := a.1 b1
    refine ⟨fun t s' h => ?_, fun e s' h => ?_⟩ <;> rw [a] at h
    · simp at h
    · simp only [Prod.mk.injEq] at h; rw [← h.2]
  by_cases b2 : E.isCallable pi = false ∧ pi ≠ E.none
  · have a := a.2.1 b1 b2
    refine ⟨fun t s' h => ?_, fun e s' h => ?_⟩ <;> rw [a] at h
    · simp at h
    · simp only [Prod.mk.injEq] at h; rw [← h.2]
  have a := a.2.2 b1 b2
  have k := h3 [(E.factories s.w).1.getD E.none, (E.factories s.w).2.getD E.none] s
  simp only [Then] at a
  refine ⟨fun t s' h => ?_, fun e s' h => ?_⟩ <;> rw [h] at a <;> split at a
  · rename_i u s1 _
    intro c p g1 g2 g3 g4
    simp only [Prod.mk.injEq, Except.ok.injEq] at a
    rw [a.2]; simp only [h2, h1]
    refine Prod.ext ?_ ?_
    · by_cases q : comment = E.none <;> simp [q, g1, g2]
    · by_cases q : pi = E.none <;> simp [q, g3, g4]
  · simp at a
  · simp at a
  · rename_i heq
    rw [heq] at k
    simp only [Prod.mk.injEq] at a; rw [a.2]; exact k
theorem factories_law : FactoriesLaw (ω := ω) setFactories := factories_of setFactories_law

/-! Wrong functions -/
/-- `s0` where 11 has the children 12 and 10, and 12 has the child 13 -/
def sT : S W := { s0 with
  el := fun x => if x = 11 then some { e11 with extra := some ⟨none, [12, 10], 4, true⟩ } else if x = 12 then some { e12 with extra := some ⟨none, [13], 4, true⟩ } else if x = 13 then some { e13 with extra := none } else s0.el x
  it := fun x => if x = 90 then some ⟨[], 8, some 11, 0, false⟩ else none }
/-- The parents wait in a queue: level by level. -/
def queueNext (it : Obj) : Nat → M W (Option Obj)
  | 0 => err fuelOut
  | n + 1 => do
    let i ← now fun s => s.iter it
    match i.stack, i.root with
    | [], none => return none
    | [], some r => do updIter it fun _ => { i with root := none, stack := [(r, 0)] }; return some r
    | (e, k) :: rest, _ => do
      match ← now (childAt e k) with
      | none => do updIter it fun _ => { i with stack := rest }; queueNext it n
      | some c => do updIter it fun _ => { i with stack := (e, k + 1) :: rest ++ [(c, 0)] }; return some c
/-- Level by level; without the root; without what is under a child -/
def wOr1 : IO W → Obj → Nat → M W (Option Obj) := fun _ it _ => queueNext it 12
def wOr2 : IO W → Obj → Nat → M W (Option Obj) := wNx { skipRoot := true }
def wOr3 : IO W → Obj → Nat → M W (Option Obj) := fun _ it _ => slipNext {} it 12 >>= fun x => do updIter it fun i => { i with stack := i.stack.drop (i.stack.length - 1) }; return x
/-- The answers of so many calls -/
def firsts (f : M W (Option Obj)) : Nat → S W → List (Except Exc (Option Obj))
  | 0, _ => []
  | n + 1, s => (f s).1 :: firsts f n (f s).2
theorem lists_firsts {f : Obj → Nat → M W (Option Obj)} (c : ∀ n, f 90 n = f 90 0) : ∀ (l : List Obj) (s : S W), Lists f 90 l s → firsts (f 90 0) (l.length + 1) s = l.map (.ok ∘ some) ++ [.ok none]
  | [], s, ⟨_, _, h⟩ => by have := ends_const (f := fun n => f 90 n s) (fun n => by rw [c n]) h; simp [firsts, this]
  | x :: l, s, ⟨t, _, h, r⟩ => by
    have := ends_const (f := fun n => f 90 n s) (fun n => by rw [c n]) h
    have ih := lists_firsts c l t r
    simp only [firsts, this, List.length_cons, List.map_cons, List.cons_append, Function.comp_apply]
    rw [← ih]; rfl
theorem order_at {f : IO W → Obj → Nat → M W (Option Obj)} (h : OrderLaw f) (c : ∀ n, f EW 90 n = f EW 90 0) : firsts (f EW 90 0) 5 sT = [.ok (some 11), .ok (some 12), .ok (some 13), .ok (some 10), .ok none] := by
  have p : Pre (kids sT) [11] [11, 12, 13, 10] := .cons (a := [12, 13, 10]) (b := []) (.cons (a := [13]) (b := [10]) (.cons (a := []) (b := []) .nil .nil) (.cons (a := []) (b := []) .nil .nil)) .nil
  exact lists_firsts c _ _ (h EW 90 sT 11 _ 8 0 (fun _ => true) p rfl (fun _ _ => rfl) (fun g => absurd rfl g))
theorem wOr1_no : ¬OrderLaw wOr1 := fun h => absurd (order_at h fun _ => rfl) (by decide +kernel)
theorem wOr2_no : ¬OrderLaw wOr2 := fun h => absurd (order_at h fun _ => rfl) (by decide +kernel)
theorem wOr3_no : ¬OrderLaw wOr3 := fun h => absurd (order_at h fun _ => rfl) (by decide +kernel)

abbrev Da := IO W → List Nat → Obj → Obj → M W Obj
/-- Children always go to `copy.deepcopy`; the depth of the children is not counted; the children get a memo of their own; the child itself is taken -/
def wDa1 : Da := fun E l => match l with | [] => fun _ _ => err fuelOut | _ :: _ => deepcopyImpl E (fun x m => if x = E.none ∨ E.isStrExact x = true then pure x else E.call 90 [x, m]) 9
def wDa2 : Da := fun E l => match l with | [] => fun _ _ => err fuelOut | _ :: d => deepcopyImpl E (deepcopyOf E fun x m => deepcopyBody E (deepcopyOf E (deepcopyAll E d.tail)) 9 x m) 9
def wDa3 : Da := fun E l => match l with | [] => fun _ _ => err fuelOut | _ :: d => deepcopyImpl E (fun x _ => deepcopyOf E (deepcopyAll E d) x 7) 9
def wDa4 : Da := fun E l => match l with | [] => fun _ _ => err fuelOut | _ :: _ => deepcopyImpl E (fun x _ => pure x) 9
/-- `s0` where 12 has the child 10, which nobody else holds, and nothing else -/
def sD : S W := { s0 with el := fun x => if x = 12 then some ⟨2, 40, t0, t0, some ⟨none, [10], 4, true⟩⟩ else s0.el x }
macro "da_no " f:term : tactic => `(tactic| (
  intro h
  obtain ⟨m, hm⟩ := h deepcopyOf deepcopyOf_law EW [9, 9] 12 5 sD (deepcopyImpl EW (deepcopyOf EW ($f EW [9, 9])) 9 12 5 sD) ⟨deepcopyBody EW (deepcopyOf EW ($f EW [9, 9])) 9 12 5 { sD with w := [11] },
    ⟨fun _ => ⟨fun h => (nomatch h), fun _ => ⟨_, .same rfl rfl rfl (.inr rfl) (.stop rfl), fun e h => (nomatch h), fun l hl => by cases hl; rfl⟩⟩, fun d hd => (nomatch hd)⟩, rfl⟩
  exact no ((show $f EW [0, 9, 9] 12 5 sD = $f EW [m, 9, 9] 12 5 sD from rfl).trans (hm m (Nat.le_refl _)))))
theorem wDa1_no : ¬DeepcopyAllLaw wDa1 := by da_no wDa1
theorem wDa2_no : ¬DeepcopyAllLaw wDa2 := by da_no wDa2
theorem wDa3_no : ¬DeepcopyAllLaw wDa3 := by da_no wDa3
theorem wDa4_no : ¬DeepcopyAllLaw wDa4 := by da_no wDa4

/-- `PWo` whose names are those of the parser 0, so that they are read and written as one dict -/
def XN : XIO (PW W) := { PWo.toXIO with
  names := fun w => ((w.ps 0).getD noXP).names.getD []
  setNames := fun l w => { w with ps := fun x => if x = 0 then some { noXP with names := some l } else w.ps x } }
abbrev Sn := XIO (PW W) → List Nat → M (PW W) Obj
/-- Nothing is kept; what is kept is under the name with the `{`; each second one is decoded again -/
def wSn1 : Sn := fun E n => E.decode (if n.contains 125 = true then 123 :: n else n)
def wSn2 : Sn := fun E n => do
  let k := if n.contains 125 = true then 123 :: n else n
  match (← now fun s => E.names s.w).lookup n with
  | some v => return v
  | none => do let v ← E.decode k; modify fun s => { s with w := E.setNames ((k, v) :: E.names s.w) s.w }; return v
def wSn3 : Sn := fun E n => do let _ ← E.decode n; universal E n
theorem same_at {f : Sn} (h : SameNameLaw f) (n : List Nat) {v s'} (e : f XN n (sP p0) = (.ok v, s')) : (f XN n s').1 = .ok v ∧ (f XN n s').2.w.w = s'.w.w := by
  have := h XN (fun _ _ => rfl) n v (sP p0) s' e s' rfl
  rw [this]; exact ⟨rfl, rfl⟩
theorem wSn1_no : ¬SameNameLaw wSn1 := fun h => absurd (same_at h [98] rfl).1 (by decide +kernel)
theorem wSn2_no : ¬SameNameLaw wSn2 := fun h => absurd (same_at h [98, 125] rfl).1 (by decide +kernel)
theorem wSn3_no : ¬SameNameLaw wSn3 := fun h => absurd (same_at h [98] rfl).2 (by decide +kernel)

/-- `BW` with two fields that are read and written -/
def BF : BIO W := { BW with
  newTuple := fun _ s => (.ok s.next, { s with next := s.next + 1 })
  factories := fun w => (if w.getD 0 0 = 0 then none else some (w.getD 0 0 - 1), if w.getD 1 0 = 0 then none else some (w.getD 1 0 - 1))
  setCommentFactory := fun c w => [match c with | none => 0 | some x => x + 1, w.getD 1 0]
  setPiFactory := fun c w => [w.getD 0 0, match c with | none => 0 | some x => x + 1] }
abbrev Sf := BIO W → Obj → Obj → M W Obj
/-- The two turned round; the first is set before the second is checked; None leaves the old one -/
def wSf1 : Sf := fun E c p => setFactories E p c
def wSf2 : Sf := fun E c p => do
  if E.isCallable c = true ∨ c = E.none then modify fun s => { s with w := E.setCommentFactory (if c = E.none then none else some c) s.w }
  setFactories E c p
def wSf3 : Sf := fun E c p => do
  let old ← now fun s => E.factories s.w
  let t ← setFactories E c p
  if c = E.none then modify fun s => { s with w := E.setCommentFactory old.1 s.w }
  return t
macro "fac_at " h:term:max c:term:max p:term:max : term => `($h BF (fun c w => by cases c <;> simp [BF]) (fun c w => by cases c <;> simp [BF]) (fun _ _ => rfl) $c $p { s0 with w := [93, 93] })
theorem wSf1_no : ¬FactoriesLaw wSf1 := fun h => absurd ((fac_at h 90 91).1 _ _ rfl (some 90) (some 91) (by decide) (fun _ => rfl) (by decide) (fun _ => rfl)) (by decide +kernel)
theorem wSf2_no : ¬FactoriesLaw wSf2 := fun h => absurd ((fac_at h 90 50).2 _ _ rfl) (by decide +kernel)
theorem wSf3_no : ¬FactoriesLaw wSf3 := fun h => absurd ((fac_at h 0 91).1 _ _ rfl none (some 91) (fun _ => rfl) (fun h => absurd rfl h) (by decide) (fun _ => rfl)) (by decide +kernel)
end PyLean.TextLibs.EtC
