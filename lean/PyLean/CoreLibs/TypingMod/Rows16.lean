import PyLean.CoreLibs.TypingMod.Rows15

/-! What the registry names for Lib/typing.py, sixteenth part: `overload`, NewType, the type parameters in a scope, and the old name of Union. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

/-! ### Dicts -/

variable {β : Type}
theorem lookup_none (d : Dict β) (k : PStr) : d.lookup k = none ↔ ¬ d.any (·.1 = k) = true := by
  induction d with
  | nil => simp
  | cons p d ih =>
    obtain ⟨a, b⟩ := p; rw [List.lookup_cons]
    by_cases h : k = a
    · subst h; simp
    · have : (k == a) = false := by simpa using h
      rw [this]; simp only [ih]; have h' : ¬ a = k := fun e => h e.symm; simp [h']
theorem lookup_app (d e : Dict β) (k : PStr) : (d ++ e).lookup k = (d.lookup k).or (e.lookup k) := by
  induction d with
  | nil => rfl
  | cons p d ih => rw [List.cons_append, List.lookup_cons, List.lookup_cons, ih]; cases k == p.1 <;> rfl
theorem lookup_dset (d : Dict β) (k : PStr) (v : β) (k' : PStr) : (dset d k v).lookup k' = if k = k' then some v else d.lookup k' := by
  unfold dset
  by_cases h : d.any (·.1 = k) = true
  · rw [if_pos h]
    induction d with
    | nil => simp at h
    | cons p d ih =>
      obtain ⟨a, b⟩ := p; rw [List.map_cons]; dsimp only
      by_cases ha : a = k
      · subst ha; rw [if_pos rfl, List.lookup_cons, List.lookup_cons]
        by_cases hk : a = k'
        · subst hk; simp
        · have h1 : (k' == a) = false := by simpa using fun e => hk e.symm
          rw [h1, if_neg hk]; dsimp only
          by_cases h2 : d.any (·.1 = a) = true
          · rw [ih h2, if_neg hk]
          · have : d.map (fun p => if p.1 = a then (a, v) else p) = d := by
              rw [List.map_congr_left (g := id) fun p hp => ?_]; · simp
              have : p.1 ≠ a := fun e => h2 (List.any_eq_true.2 ⟨p, hp, by simpa using e⟩)
              rw [if_neg this]; rfl
            rw [this]
      · rw [if_neg ha, List.lookup_cons, List.lookup_cons]
        have h2 : d.any (·.1 = k) = true := by simpa [ha] using h
        by_cases hk : k' = a
        · subst hk; simp; intro e; exact absurd e.symm ha
        · have h1 : (k' == a) = false := by simpa using hk
          rw [h1]; exact ih h2
  · rw [if_neg h, lookup_app]
    by_cases hk : k = k'
    · subst hk; rw [(lookup_none d k).2 h, if_pos rfl]; simp
    · have h1 : (k' == k) = false := by simpa using fun e => hk e.symm
      rw [if_neg hk, List.lookup_cons, h1]; cases d.lookup k' <;> rfl
theorem lookup_dpop (d : Dict β) (k k' : PStr) : (dpop d k).lookup k' = if k = k' then none else d.lookup k' := by
  unfold dpop
  induction d with
  | nil => simp
  | cons p d ih =>
    obtain ⟨a, b⟩ := p; rw [List.filter_cons]
    by_cases ha : a = k
    · subst ha; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]; rw [ih, List.lookup_cons]
      by_cases hk : a = k'
      · rw [if_pos hk, if_pos hk]
      · have h1 : (k' == a) = false := by simpa using fun e => hk e.symm
        rw [h1]
    · simp only [ne_eq, ha, not_false_eq_true, decide_true, if_true]; rw [List.lookup_cons, List.lookup_cons, ih]
      by_cases hk : k = k'
      · subst hk; have h1 : (k == a) = false := by simpa using fun e => ha e.symm
        rw [h1, if_pos rfl]
      · rw [if_neg hk, if_neg hk]
theorem has_iff (d : Dict β) (k : PStr) : d.any (·.1 = k) = true ↔ d.lookup k ≠ none := by rw [ne_eq, lookup_none]; simp
theorem has_dset (d : Dict β) (k : PStr) (v : β) (k' : PStr) : (dset d k v).any (·.1 = k') = true ↔ k = k' ∨ d.any (·.1 = k') = true := by
  rw [has_iff, has_iff, lookup_dset]; by_cases h : k = k' <;> simp [h]

/-! ### `overload` -/

/-- What the registry has for a module and a qualified name. -/
def look (g : Reg) (m q : PStr) : Option Lines := (g.lookup m).bind (·.lookup q)
/-- `l` is the dict `old` after `old[n] = v`. -/
def Added (old : Lines) (n v : Nat) (l : Lines) : Prop := ((∀ p ∈ old, p.1 ≠ n) → l = old ++ [(n, v)]) ∧ ((∃ p ∈ old, p.1 = n) → l.length = old.length ∧ ∀ i : Nat, l[i]? = old[i]?.map fun (p : Nat × Nat) => (p.1, if p.1 = n then v else p.2))
theorem addedE (old : Lines) (n v : Nat) (l : Lines) : Added old n v l ↔ l = lset old n v := by
  unfold Added lset
  have h0 : old.any (·.1 = n) = true ↔ ∃ p ∈ old, p.1 = n := by simp
  have h1 : (∀ p ∈ old, p.1 ≠ n) ↔ ¬ ∃ p ∈ old, p.1 = n := ⟨fun h ⟨p, hp, e⟩ => h p hp e, fun h p hp e => h ⟨p, hp, e⟩⟩
  rw [h1]; by_cases h : ∃ p ∈ old, p.1 = n
  · rw [if_pos (h0.2 h)]; simp only [h, not_true_eq_false, false_implies, true_implies, true_and]
    have hm : ∀ i : Nat, (old.map fun p => if p.1 = n then (n, v) else p)[i]? = old[i]?.map fun (p : Nat × Nat) => (p.1, if p.1 = n then v else p.2) := fun i => by
      rw [List.getElem?_map]; congr 1; funext p; by_cases e : p.1 = n <;> simp [e]
    constructor
    · intro k; apply List.ext_getElem?; intro i; rw [k.2 i, hm]
    · rintro rfl; exact ⟨by simp, hm⟩
  · rw [if_neg fun k => h (h0.1 k)]; simp only [h, not_false_eq_true, true_implies, false_implies, and_true]
/-- What `get_overloads` will find for the module `m` and the name `q` after `overload(f)`: what was there, for another module or name, or if `f` lacks `__module__` or `__qualname__`; else the dict of the lines with `f` at its first line, in the place of an earlier function with this line. Without a `__code__` the dict is there and unchanged. -/
def StepIs (i : Reg × Fn × PStr × PStr) (r : Option Lines) : Prop :=
  (¬ (i.2.1.module = some i.2.2.1 ∧ i.2.1.qual = some i.2.2.2) → r = look i.1 i.2.2.1 i.2.2.2) ∧
  (i.2.1.module = some i.2.2.1 → i.2.1.qual = some i.2.2.2 → ∃ l, r = some l ∧ ∀ old, (look i.1 i.2.2.1 i.2.2.2 = none → old = []) → (∀ o, look i.1 i.2.2.1 i.2.2.2 = some o → old = o) → (i.2.1.line = none → l = old) ∧ ∀ n, i.2.1.line = some n → Added old n i.2.1.id l)
def stepF (i : Reg × Fn × PStr × PStr) : Option Lines := look (overloadF i.1 i.2.1) i.2.2.1 i.2.2.2
theorem look_set (g : Reg) (m : PStr) (d : Dict Lines) (m' q' : PStr) : look (dset g m d) m' q' = if m = m' then d.lookup q' else look g m' q' := by
  unfold look; rw [lookup_dset]; by_cases h : m = m' <;> simp [h]
theorem look_getD (g : Reg) (m q : PStr) : ((g.lookup m).getD []).lookup q = look g m q := by unfold look; cases g.lookup m <;> rfl
theorem stepE : OnlyP StepIs stepF := by
  rintro ⟨g, ⟨id, fm, fq, fl⟩, m, q⟩ r; unfold StepIs stepF overloadF; dsimp only
  cases fm with
  | none => simp
  | some fm => cases fq with
    | none =>
      simp only [reduceCtorEq, and_false, not_false_eq_true, true_implies, false_implies, implies_true, and_true]
      rw [look_set]; by_cases h : fm = m
      · subst h; rw [if_pos rfl, look_getD]
      · rw [if_neg h]
    | some fq =>
      have key : ∀ l : Lines, look (dset g fm (dset ((g.lookup fm).getD []) fq l)) m q = if fm = m ∧ fq = q then some l else look g m q := fun l => by
        rw [look_set, lookup_dset, look_getD]; by_cases h : fm = m
        · subst h; by_cases h2 : fq = q <;> simp [h2]
        · simp [h]
      have old : ∀ o : Lines, ((look g m q = none → o = []) ∧ (∀ x, look g m q = some x → o = x)) ↔ o = (look g m q).getD [] := fun o => by cases look g m q <;> simp
      simp only [Option.some.injEq]
      by_cases h : fm = m ∧ fq = q
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, not_true_eq_false, false_implies, true_implies, true_and]
        rw [look_getD]
        cases fl with
        | none =>
          rw [key, if_pos ⟨rfl, rfl⟩]
          refine ⟨fun ⟨l, h1, h2⟩ => ?_, fun h => ⟨_, h, fun o a b => ⟨fun _ => ((old o).1 ⟨a, b⟩).symm, fun _ e => (by cases e)⟩⟩⟩
          have := (old _).2 rfl; rw [h1, (h2 _ this.1 this.2).1 rfl]
        | some n =>
          dsimp only; rw [key, if_pos ⟨rfl, rfl⟩]
          refine ⟨fun ⟨l, h1, h2⟩ => ?_, fun h => ⟨_, h, fun o a b => ⟨fun e => (by cases e), fun n' e => (by cases e; rw [(old o).1 ⟨a, b⟩]; exact (addedE _ _ _ _).2 rfl)⟩⟩⟩
          have := (old _).2 rfl; rw [h1, (addedE _ _ _ _).1 ((h2 _ this.1 this.2).2 n rfl)]
      · have h' : ∀ l : Lines, look (dset g fm (dset ((g.lookup fm).getD []) fq l)) m q = look g m q := fun l => by rw [key, if_neg h]
        have h2 : (fm = m → fq = q → ∃ l, r = some l ∧ ∀ old, (look g m q = none → old = []) → (∀ o, look g m q = some o → old = o) → (fl = none → l = old) ∧ ∀ n, fl = some n → Added old n id l) := fun a b => absurd ⟨a, b⟩ h
        cases fl with
        | none => rw [h']; exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, h2⟩⟩
        | some n => dsimp only; rw [h']; exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, h2⟩⟩
/-- `get_overloads(f)`: an AttributeError without `__module__`; no functions for a module that is not in the registry; an AttributeError without `__qualname__` for one that is; else the functions of the name in the order of the dict, or none. -/
def GetOvIs (i : Reg × Fn) (r : R (List Nat)) : Prop :=
  (i.2.module = none → r = .error ("AttributeError", cs "~")) ∧ ∀ m, i.2.module = some m → (¬ i.1.any (·.1 = m) = true → r = .ok []) ∧
    (i.1.any (·.1 = m) = true → (i.2.qual = none → r = .error ("AttributeError", cs "~")) ∧ ∀ q, i.2.qual = some q → (look i.1 m q = none → r = .ok []) ∧ ∀ l, look i.1 m q = some l → r = .ok (l.map (·.2)))
theorem getOvE : OnlyP GetOvIs (fun i => getOverloads i.1 i.2) := by
  rintro ⟨g, ⟨id, fm, fq, fl⟩⟩ r; unfold GetOvIs getOverloads; dsimp only
  cases fm with
  | none => simp
  | some m =>
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
    rw [has_iff, ne_eq, Classical.not_not]; unfold look
    cases h : g.lookup m with
    | none => simp [pure, Except.pure]
    | some d => cases fq with
      | none => simp
      | some q => simp only [Option.bind_some, reduceCtorEq, not_false_eq_true, true_implies, false_implies, true_and, Option.some.injEq, forall_eq']; cases d.lookup q <;> simp [pure, Except.pure]
/-- The modules that are in the registry after `overload(f)`: also the one of `f`, even if there is an AttributeError for the rest. -/
def HasMod : Prop := ∀ g f m, (overloadF g f).any (·.1 = m) = true ↔ f.module = some m ∨ g.any (·.1 = m) = true
theorem hasMod : HasMod := by
  rintro g ⟨id, fm, fq, fl⟩ m; unfold overloadF; dsimp only
  cases fm with
  | none => simp
  | some fm => cases fq with
    | none => dsimp only; rw [has_dset]; simp
    | some fq => cases fl <;> (dsimp only; rw [has_dset]; simp)
def fnI (id : Nat) (l : Nat) : Fn := ⟨id, some (cs "m"), some (cs "q"), some l⟩
def regI : Reg := overloadF (overloadF [] (fnI 1 5)) (fnI 2 7)
/-- Wrong `overload`: only the last function is kept; a second one with the same line is added at the end; the name alone counts, without the module. Wrong `get_overloads`: an error for a module without overloads; the lines in place of the functions; the last first. -/
theorem ovWrong : (let S := StepIs;
      ¬ OnlyP S (fun i => stepF ([], i.2)) ∧ ¬ OnlyP S (fun i => match i.2.1.line, look i.1 i.2.2.1 i.2.2.2 with | some n, some l => some (l ++ [(n, i.2.1.id)]) | _, _ => stepF i) ∧ ¬ OnlyP S (fun i => stepF (i.1, { i.2.1 with module := some i.2.2.1 }, i.2.2))) ∧
    (let S := GetOvIs; let f := fun (i : Reg × Fn) => getOverloads i.1 i.2;
      ¬ OnlyP S (fun i => if i.1 = [] then .error ("KeyError", []) else f i) ∧ ¬ OnlyP S (fun i => match i.2.module, i.2.qual with | some m, some q => .ok (((look i.1 m q).getD []).map (·.1)) | _, _ => f i) ∧ ¬ OnlyP S (fun i => do pure (← f i).reverse)) ∧ ¬ (∀ g, clearOverloads g = g) :=
  ⟨⟨notOnlyP stepE (regI, fnI 3 9, cs "m", cs "q") (by decide +kernel), notOnlyP stepE (regI, fnI 3 5, cs "m", cs "q") (by decide +kernel), notOnlyP stepE (regI, { fnI 3 9 with module := some [] }, cs "m", cs "q") (by decide +kernel)⟩,
    ⟨notOnlyP getOvE ([], fnI 0 0) (by decide +kernel), notOnlyP getOvE (regI, fnI 0 0) (by decide +kernel), notOnlyP getOvE (regI, fnI 0 0) (by decide +kernel)⟩, fun h => absurd (h regI) (by decide +kernel)⟩
/-- `clear_overloads()` leaves an empty registry, so that `get_overloads` finds nothing for each function with a `__module__`. -/
def OverloadRow : Prop := (OnlyP StepIs stepF ∧ HasMod ∧ OnlyP GetOvIs (fun i => getOverloads i.1 i.2) ∧ (∀ g, clearOverloads g = []) ∧ ∀ g f m, f.module = some m → getOverloads (clearOverloads g) f = .ok []) ∧ (type_of% ovWrong)
theorem overloadRow_proven : OverloadRow := ⟨⟨stepE, hasMod, getOvE, fun _ => rfl, fun g f m h => by unfold getOverloads; rw [h]; rfl⟩, ovWrong⟩

/-! ### NewType -/

abbrev NtIn := PStr × PStr × PStr × Ob
/-- `NewType(name, tp)`: the qualified name is the name; `__name__` is the part after its last dot; `__supertype__` is `tp`; the module is that of the caller, or the one of the class for a call from typing itself. -/
def NtIs (i : NtIn) (n : NT) : Prop := n.qual = i.2.2.1 ∧ n.super = i.2.2.2 ∧ (46 ∉ i.2.2.1 → n.name = i.2.2.1) ∧ (∀ u w, i.2.2.1 = u ++ 46 :: w → 46 ∉ w → n.name = w) ∧ (i.2.1 ≠ cs "typing" → n.module = i.2.1) ∧ (i.2.1 = cs "typing" → n.module = i.1)
theorem last_part (u w : PStr) (h : 46 ∉ w) : ((u ++ 46 :: w).reverse.takeWhile (· ≠ 46)).reverse = w := by
  have : (u ++ 46 :: w).reverse = w.reverse ++ 46 :: u.reverse := by simp
  rw [this, List.takeWhile_append_of_pos fun a ha => by simp; rintro rfl; exact h (by simpa using ha)]; simp
theorem split_last : ∀ l : PStr, 46 ∈ l → ∃ u w, l = u ++ 46 :: w ∧ 46 ∉ w
  | [], h => by cases h
  | a :: l, h => by
    by_cases h' : 46 ∈ l
    · obtain ⟨u, w, rfl, h2⟩ := split_last l h'; exact ⟨a :: u, w, rfl, h2⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨[], l, rfl, h'⟩
      · exact absurd h h'
theorem ntE : OnlyP NtIs (fun i => ntInit i.1 i.2.1 i.2.2.1 i.2.2.2) := by
  rintro ⟨own, cl, s, tp⟩ ⟨q, n, sp, m⟩; unfold NtIs ntInit; dsimp only
  rw [NT.mk.injEq]
  have hm : ((cl ≠ cs "typing" → m = cl) ∧ (cl = cs "typing" → m = own)) ↔ m = if cl ≠ cs "typing" then cl else own := by by_cases h : cl = cs "typing" <;> simp [h]
  have hn : ((46 ∉ s → n = s) ∧ ∀ u w, s = u ++ 46 :: w → 46 ∉ w → n = w) ↔ n = if s.contains 46 = true then (s.reverse.takeWhile (· ≠ 46)).reverse else s := by
    by_cases h : 46 ∈ s
    · rw [if_pos (by simpa using h)]; obtain ⟨u, w, rfl, h2⟩ := split_last s h
      rw [last_part u w h2]
      refine ⟨fun k => k.2 u w rfl h2, fun k => ⟨fun h' => absurd h h', fun u' w' e h3 => ?_⟩⟩
      rw [k, ← last_part u w h2, e, last_part u' w' h3]
    · rw [if_neg (by simpa using h)]; exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, fun u w e _ => absurd (by rw [e]; simp) h⟩⟩
  rw [← hm, ← hn]; exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, ⟨c, d⟩, b, e, f⟩, fun ⟨a, ⟨c, d⟩, b, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
def ntI : NT := ntInit (cs "typing") (cs "m") (cs "a.b") intT
/-- `repr` is the module, a dot and the qualified name; `__reduce__` gives the qualified name; a class with the object as a base is a TypeError with the name of this class twice, once by repr, and the `__name__` of the object. -/
def NewTypeRow : Prop := (OnlyP NtIs (fun i => ntInit i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ (∀ n, ntRepr n = n.module ++ cs "." ++ n.qual) ∧ (∀ n, ntReduce n = n.qual) ∧
    ∀ n s q, ntSubclass n s q = .error ("TypeError", cs "Cannot subclass an instance of NewType. Perhaps you were looking for: `" ++ s ++ cs " = NewType(" ++ q ++ cs ", " ++ n.name ++ cs ")`")) ∧
  (let S := NtIs; let f := fun (i : NtIn) => ntInit i.1 i.2.1 i.2.2.1 i.2.2.2;
    ¬ OnlyP S (fun i => { f i with name := i.2.2.1 }) ∧ ¬ OnlyP S (fun i => { f i with module := i.2.1 }) ∧ ¬ OnlyP S (fun i => { f i with name := (i.2.2.1.dropWhile (· ≠ 46)).drop 1 }) ∧ ¬ OnlyP S (fun i => { f i with qual := (f i).name })) ∧
  ¬ (∀ n, ntRepr n = n.module ++ cs "." ++ n.name) ∧ ¬ (∀ n : NT, ntReduce n = n.name) ∧ ¬ (∀ n s q, ntSubclass n s q = ntSubclass { n with name := n.qual } s q) ∧ ¬ (∀ n s q, ntSubclass n s q = ntSubclass n s s) ∧ ¬ (∀ n s q, ntSubclass n s q = .ok .none)
theorem newTypeRow_proven : NewTypeRow := ⟨⟨ntE, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, ⟨notOnlyP ntE (cs "typing", cs "m", cs "a.b", intT) (by decide +kernel), notOnlyP ntE (cs "x", cs "typing", cs "a.b", intT) (by decide +kernel), notOnlyP ntE (cs "typing", cs "m", cs "a.b.c", intT) (by decide +kernel), notOnlyP ntE (cs "typing", cs "m", cs "a.b", intT) (by decide +kernel)⟩,
  fun h => absurd (h ntI) (by decide +kernel), fun h => absurd (h ntI) (by decide +kernel), fun h => absurd (h ntI [] []) (by decide +kernel), fun h => absurd (h ntI [97] []) (by decide +kernel), fun h => absurd (h ntI [] []) (by decide +kernel)⟩

/-! ### `_add_type_params_to_scope` -/

/-- The value of the name `n` in the new globals and in the new locals. Not in a class: the last type parameter with this name, and nothing in the locals. In a class: the same for a name that is not in the globals, but the first one with this name; a name that is in the globals keeps both values. A name of no type parameter keeps both. -/
def ScopeIs (i : Bool × List (PStr × Ob) × Dict Ob × Dict Ob × PStr) (r : Option Ob × Option Ob) : Prop :=
  ((∀ p ∈ i.2.1, p.1 ≠ i.2.2.2.2) ∨ (i.1 = true ∧ i.2.2.1.lookup i.2.2.2.2 ≠ none) → r = (i.2.2.1.lookup i.2.2.2.2, i.2.2.2.1.lookup i.2.2.2.2)) ∧
  ∀ u p w, i.2.1 = u ++ (i.2.2.2.2, p) :: w → (i.1 = false → (∀ x ∈ w, x.1 ≠ i.2.2.2.2) → r = (some p, none)) ∧ (i.1 = true → i.2.2.1.lookup i.2.2.2.2 = none → (∀ x ∈ u, x.1 ≠ i.2.2.2.2) → r = (some p, none))
def scopeF (i : Bool × List (PStr × Ob) × Dict Ob × Dict Ob × PStr) : Option Ob × Option Ob := ((addParams i.1 i.2.1 (i.2.2.1, i.2.2.2.1)).1.lookup i.2.2.2.2, (addParams i.1 i.2.1 (i.2.2.1, i.2.2.2.1)).2.lookup i.2.2.2.2)
/-- The step for one parameter, seen from a name. -/
theorem scope_step (c : Bool) (m : PStr) (p : Ob) (l : List (PStr × Ob)) (g d : Dict Ob) (n : PStr) : ∃ g' d', scopeF (c, (m, p) :: l, g, d, n) = scopeF (c, l, g', d', n) ∧
    (g'.lookup n, d'.lookup n) = if m = n ∧ (c = false ∨ g.lookup n = none) then (some p, none) else (g.lookup n, d.lookup n) := by
  refine ⟨(if ¬ c = true ∨ ¬ g.any (·.1 = m) = true then (dset g m p, dpop d m) else (g, d)).1, (if ¬ c = true ∨ ¬ g.any (·.1 = m) = true then (dset g m p, dpop d m) else (g, d)).2, rfl, ?_⟩
  have hc : (¬ c = true ∨ ¬ g.any (·.1 = m) = true) ↔ (c = false ∨ g.lookup m = none) := by rw [lookup_none]; simp
  by_cases h : ¬ c = true ∨ ¬ g.any (·.1 = m) = true
  · rw [if_pos h]; dsimp only; rw [lookup_dset, lookup_dpop]
    by_cases e : m = n
    · subst e; rw [if_pos rfl, if_pos rfl, if_pos ⟨rfl, hc.1 h⟩]
    · rw [if_neg e, if_neg e, if_neg fun k => e k.1]
  · rw [if_neg h]; dsimp only; rw [if_neg]; rintro ⟨rfl, k⟩; exact h (hc.2 k)
theorem scope_keep (c : Bool) (n : PStr) : ∀ (l : List (PStr × Ob)) (g d : Dict Ob), ((∀ p ∈ l, p.1 ≠ n) ∨ (c = true ∧ g.lookup n ≠ none)) → scopeF (c, l, g, d, n) = (g.lookup n, d.lookup n)
  | [], _, _, _ => rfl
  | (m, p) :: l, g, d, h => by
    obtain ⟨g', d', e, h2⟩ := scope_step c m p l g d n
    have hn : ¬ (m = n ∧ (c = false ∨ g.lookup n = none)) := by
      rintro ⟨rfl, k⟩; rcases h with h | ⟨h, h'⟩
      · exact h _ (.head _) rfl
      · rcases k with k | k
        · rw [h] at k; cases k
        · exact h' k
    rw [if_neg hn] at h2; injection h2 with h3 h4
    rw [e, scope_keep c n l g' d' (h.imp (fun h x hx => h x (.tail _ hx)) fun h => ⟨h.1, by rw [h3]; exact h.2⟩), h3, h4]
theorem scope_last (n : PStr) (p : Ob) (w : List (PStr × Ob)) (hw : ∀ x ∈ w, x.1 ≠ n) : ∀ (u : List (PStr × Ob)) (g d : Dict Ob), scopeF (false, u ++ (n, p) :: w, g, d, n) = (some p, none)
  | [], g, d => by
    obtain ⟨g', d', e, h2⟩ := scope_step false n p w g d n
    rw [List.nil_append, e, scope_keep false n w g' d' (.inl hw), h2, if_pos ⟨rfl, .inl rfl⟩]
  | (m, q) :: u, g, d => by obtain ⟨g', d', e, _⟩ := scope_step false m q (u ++ (n, p) :: w) g d n; rw [List.cons_append, e]; exact scope_last n p w hw u g' d'
theorem scope_first (n : PStr) (p : Ob) (w : List (PStr × Ob)) : ∀ (u : List (PStr × Ob)) (g d : Dict Ob), (∀ x ∈ u, x.1 ≠ n) → g.lookup n = none → scopeF (true, u ++ (n, p) :: w, g, d, n) = (some p, none)
  | [], g, d, _, hg => by
    obtain ⟨g', d', e, h2⟩ := scope_step true n p w g d n
    rw [if_pos ⟨rfl, .inr hg⟩] at h2; injection h2 with h3 h4
    rw [List.nil_append, e, scope_keep true n w g' d' (.inr ⟨rfl, by rw [h3]; simp⟩), h3, h4]
  | (m, q) :: u, g, d, hu, hg => by
    obtain ⟨g', d', e, h2⟩ := scope_step true m q (u ++ (n, p) :: w) g d n
    rw [if_neg fun k => hu _ (.head _) k.1] at h2; injection h2 with h3 h4
    rw [List.cons_append, e]; exact scope_first n p w u g' d' (fun x hx => hu x (.tail _ hx)) (by rw [h3]; exact hg)
theorem split_first (n : PStr) : ∀ l : List (PStr × Ob), ¬ (∀ p ∈ l, p.1 ≠ n) → ∃ u p w, l = u ++ (n, p) :: w ∧ ∀ x ∈ u, x.1 ≠ n
  | [], h => absurd (fun _ h => by cases h) h
  | (m, q) :: l, h => by
    by_cases e : m = n
    · subst e; exact ⟨[], q, l, rfl, fun _ h => by cases h⟩
    · obtain ⟨u, p, w, rfl, h2⟩ := split_first n l fun k => h fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact e
        · exact k x hx
      exact ⟨(m, q) :: u, p, w, rfl, fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact e
        · exact h2 x hx⟩
theorem split_last' (n : PStr) : ∀ l : List (PStr × Ob), ¬ (∀ p ∈ l, p.1 ≠ n) → ∃ u p w, l = u ++ (n, p) :: w ∧ ∀ x ∈ w, x.1 ≠ n
  | [], h => absurd (fun _ h => by cases h) h
  | (m, q) :: l, h => by
    by_cases k : ∀ p ∈ l, p.1 ≠ n
    · by_cases e : m = n
      · subst e; exact ⟨[], q, l, rfl, k⟩
      · exact absurd (fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact e
          · exact k x hx) h
    · obtain ⟨u, p, w, rfl, h2⟩ := split_last' n l k; exact ⟨(m, q) :: u, p, w, rfl, h2⟩
theorem scopeE : OnlyP ScopeIs scopeF := by
  rintro ⟨c, l, g, d, n⟩ r; unfold ScopeIs; dsimp only
  constructor
  · intro h
    by_cases h1 : (∀ p ∈ l, p.1 ≠ n) ∨ (c = true ∧ g.lookup n ≠ none)
    · rw [h.1 h1, scope_keep c n l g d h1]
    · have h2 : ¬ ∀ p ∈ l, p.1 ≠ n := fun k => h1 (.inl k)
      cases c with
      | false => obtain ⟨u, p, w, rfl, h3⟩ := split_last' n l h2; rw [(h.2 u p w rfl).1 rfl h3, scope_last n p w h3 u g d]
      | true =>
        have hg : g.lookup n = none := Classical.byContradiction fun k => h1 (.inr ⟨rfl, k⟩)
        obtain ⟨u, p, w, rfl, h3⟩ := split_first n l h2; rw [(h.2 u p w rfl).2 rfl hg h3, scope_first n p w u g d h3 hg]
  · rintro rfl
    refine ⟨fun h => scope_keep c n l g d h, fun u p w e => ⟨fun hc hw => ?_, fun hc hg hu => ?_⟩⟩
    · subst hc; subst e; exact scope_last n p w hw u g d
    · subst hc; subst e; exact scope_first n p w u g d hu hg
/-- Wrong: a class as a function; a function as a class; the locals keep the name. -/
def ScopeRow : Prop := OnlyP ScopeIs scopeF ∧ (let S := ScopeIs;
    ¬ OnlyP S (fun i => scopeF (false, i.2)) ∧ ¬ OnlyP S (fun i => scopeF (true, i.2)) ∧ ¬ OnlyP S (fun i => ((scopeF i).1, i.2.2.2.1.lookup i.2.2.2.2)))
theorem scopeRow_proven : ScopeRow := ⟨scopeE, notOnlyP scopeE (true, [(cs "T", intT)], [(cs "T", strT)], [], cs "T") (by decide +kernel), notOnlyP scopeE (false, [(cs "T", intT)], [(cs "T", strT)], [], cs "T") (by decide +kernel), notOnlyP scopeE (false, [(cs "T", intT)], [], [(cs "T", strT)], cs "T") (by decide +kernel)⟩

/-! ### `_UnionGenericAlias` -/

/-- Each of the four first warns, as `warnings._deprecated("_UnionGenericAlias", remove=(3, 17))`, whose exception passes; then isinstance and issubclass with Union, true for the class itself and Union and NotImplemented for all else, and `Union[parameters]`. The hash is that of Union and does not warn. -/
def UgaRow : Prop :=
  (∀ w f x (r : R Bool), (After (w (cs "_UnionGenericAlias") (3, 17)) r fun _ => r = f x) ↔ r = ugaInst w f x) ∧ (∀ w f x (r : R Bool), (After (w (cs "_UnionGenericAlias") (3, 17)) r fun _ => r = f x) ↔ r = ugaSub w f x) ∧
  (∀ w a b (r : R (Option Bool)), (After (w (cs "_UnionGenericAlias") (3, 17)) r fun _ => (a = true ∨ b = true → r = .ok (some true)) ∧ (¬ (a = true ∨ b = true) → r = .ok none)) ↔ r = ugaEq w a b) ∧ (∀ h, ugaHash h = h) ∧
  (∀ w f x (r : R Ob), (After (w (cs "_UnionGenericAlias") (3, 17)) r fun _ => r = f x) ↔ r = ugaNew w f x) ∧
  (let w : Warn := fun _ _ => .error ("DeprecationWarning", []); let v : Warn := fun _ _ => .ok (); let f := fun (x : Ob) => (.ok (decide (x = intT)) : R Bool);
    ¬ (∀ w x, ugaInst w f x = f x) ∧ ¬ (∀ x, ugaInst v f x = .ok true) ∧ ¬ (∀ x, ugaInst w f x = f x) ∧ ¬ (∀ w x, ugaSub w f x = f x) ∧ ¬ (∀ x, ugaSub v f x = .ok false) ∧ ¬ (∀ x, ugaSub v f x = .ok true) ∧
    ¬ (∀ w a b, ugaEq w a b = .ok (if a || b then some true else none)) ∧ ¬ (∀ a b, ugaEq v a b = .ok (some (a || b))) ∧ ¬ (∀ a b, ugaEq v a b = .ok (if a then some true else none)) ∧ ¬ (∀ h, ugaHash h = .ok 0) ∧
    ¬ (∀ w x, ugaNew w .ok x = .ok x) ∧ ¬ (∀ g x, ugaNew v g x = .ok x) ∧ ¬ (∀ g x, ugaNew v g x = g (.tup [x])))
theorem ugaRow_proven : UgaRow :=
  ⟨fun _ _ _ _ => after_iff _ _ _, fun _ _ _ _ => after_iff _ _ _, fun _ a b _ => (after_congr fun _ => iteE ..).trans ((after_iff _ _ _).trans (by unfold ugaEq ugaWarn; cases a <;> cases b <;> rfl)), fun _ => rfl, fun _ _ _ _ => after_iff _ _ _,
    fun h => absurd (h (fun _ _ => .error ("", [])) intT) (by decide +kernel), fun h => absurd (h strT) (by decide +kernel), fun h => absurd (h intT) (by decide +kernel), fun h => absurd (h (fun _ _ => .error ("", [])) intT) (by decide +kernel), fun h => absurd (h intT) (by decide +kernel), fun h => absurd (h strT) (by decide +kernel),
    fun h => absurd (h (fun _ _ => .error ("", [])) true true) (by decide +kernel), fun h => absurd (h false false) (by decide +kernel), fun h => absurd (h false true) (by decide +kernel), fun h => absurd (h (.ok 1)) (by decide +kernel),
    fun h => absurd (h (fun _ _ => .error ("", [])) intT) (by decide +kernel), fun h => absurd (h (fun _ => .ok strT) intT) (by decide +kernel), fun h => absurd (h .ok intT) (by decide +kernel)⟩
end PyLean.CoreLibs.TypingMod
