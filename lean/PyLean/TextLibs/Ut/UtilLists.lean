import PyLean.TextLibs.Ut.Util

/-! Lib/unittest/util.py: the functions that compare two lists (:66-130, 138-187), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _dedupe_sorted (:66-72) -/
def dedupeFrom : List V → List V → M (List V)
  | acc, [] => return acc
  | acc, x :: l => match acc.getLast? with
    | none => dedupeFrom (acc ++ [x]) l
    | some z => do if (← truthM (← neM z x)) = true then dedupeFrom (acc ++ [x]) l else dedupeFrom acc l
def dedupe (v : V) : M (List V) := do dedupeFrom [] (← iterM v)
/-- The members of the second list go behind acc one after the other, but not one for which `last != member` is false. -/
def DedupeFrom {β : Type} (w : World) (y : R β) : List V → List V → (List V → S → Prop) → S → Prop
  | acc, [], K, s => K acc s
  | acc, x :: l, K, s => (acc = [] → DedupeFrom w y (acc ++ [x]) l K s) ∧ ∀ i z, acc = i ++ [z] → NotSame z x w s y fun r s => Truth r w s y fun b s => (b = true → DedupeFrom w y (acc ++ [x]) l K s) ∧ (¬b = true → DedupeFrom w y acc l K s)
theorem dedupeFrom_iff {β : Type} {w} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l acc s}, DedupeFrom w y acc l K s ↔ y = Then (dedupeFrom acc l w s) k
  | [], _, _ => h _ _
  | x :: l, acc, s => by
    unfold DedupeFrom dedupeFrom
    rw [last_cases (l := acc) (B := fun _ z => NotSame z x w s y fun r s => Truth r w s y fun b s => (b = true → DedupeFrom w y (acc ++ [x]) l K s) ∧ (¬b = true → DedupeFrom w y acc l K s))]
    cases acc.getLast? with
    | none => exact dedupeFrom_iff h
    | some z => simp only [bind_run, then_then, ite_run, then_ite]; exact notSame_iff fun _ _ => truth_iff fun _ _ => if_iff (dedupeFrom_iff h) (dedupeFrom_iff h)
def Dedupe {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := Iter v w s y fun l s => DedupeFrom w y [] l K s
theorem dedupe_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Dedupe v w s y K ↔ y = Then (dedupe v w s) k := by
  unfold Dedupe dedupe; rw [bind_run, then_then]; exact iter_iff fun _ _ => dedupeFrom_iff h
def dedupeU (v : V) : M V := do newM 0 (V.list (← dedupe v))
def DedupeAt (v : V) (w : World) (s : S) (y : R V) : Prop := Dedupe v w s y fun l s => y = (.ok (newV s 0 (V.list l)), s)
theorem dedupeU_iff {v w s y} : DedupeAt v w s y ↔ y = dedupeU v w s := by unfold dedupeU; rw [bind_run]; exact dedupe_iff fun _ _ => Iff.rfl

/-! ### sorted_list_difference (:74-112) -/
/-- What has an index: the characters of a text, the members of a tuple or a list -/
def seqU (v : V) : Option (List V) := match v with | .str t => some (t.map fun c => .str [c]) | v => match inner v with | .dict _ => none | l => l.members
def noItemX (v : V) : X := typeX (cs "'" ++ (typeName v ++ cs "' object is not subscriptable"))
/-- `v[i]`, 0 <= i -/
def itemU (v : V) (i : Nat) : M V := match seqU v with
  | some l => match l[i]? with | some x => return x | none => raise rangeX
  | none => if plain v = true then raise (noItemX v) else call "[]" [v, .int i]
def ItemU {β : Type} (v : V) (i : Nat) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (∀ l, seqU v = some l → (∀ a x r, l = a ++ x :: r → a.length = i → K x s) ∧ (l.length ≤ i → y = (.error rangeX, s))) ∧ (seqU v = none → (plain v = true → y = (.error (noItemX v), s)) ∧ (¬plain v = true → On (w.ask "[]" [v, .int i] s) y K))
theorem itemU_iff {β : Type} {v i w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ItemU v i w s y K ↔ y = Then (itemU v i w s) k := by
  have o : ((plain v = true → y = (.error (noItemX v), s)) ∧ (¬plain v = true → On (w.ask "[]" [v, .int i] s) y K)) ↔ y = Then ((if plain v = true then raise (noItemX v) else call "[]" [v, .int i] : M V) w s) k := by rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
  unfold ItemU itemU; cases seqU v with
  | none => exact ⟨fun l => o.1 (l.2 rfl), fun l => ⟨fun _ q => (by cases q), fun _ => o.2 l⟩⟩
  | some l =>
    dsimp only
    cases e : l[i]? with
    | some x =>
      obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.1 e
      refine ⟨fun k => (h _ _).1 ((k.1 l rfl).1 (l.take i) x (l.drop (i + 1)) (by rw [← hx, List.getElem_cons_drop, List.take_append_drop]) (by rw [List.length_take]; omega)), fun k => ⟨fun l' q => ?_, fun q => by cases q⟩⟩
      cases q
      refine ⟨fun a z r q1 q2 => ?_, fun q => by omega⟩
      subst q1; subst q2; simp at e; subst e; exact (h _ _).2 k
    | none =>
      have hi := List.getElem?_eq_none_iff.1 e
      refine ⟨fun k => (k.1 l rfl).2 hi, fun k => ⟨fun l' q => ?_, fun q => by cases q⟩⟩
      cases q
      exact ⟨fun a z r q1 q2 => (by subst q1; simp at hi; omega), fun _ => k⟩
def sliceV (i : Nat) : V := V.list [cls "slice", .int i, .none, .none]
/-- `v[i:]`, 0 <= i -/
def sliceU (v : V) (i : Nat) : M V := match seqU v with
  | some l => return V.list (l.drop i)
  | none => if plain v = true then raise (noItemX v) else call "[]" [v, sliceV i]
/-- The rest is what l has behind i members; nothing when it has not so many. -/
def SliceU {β : Type} (v : V) (i : Nat) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (∀ l, seqU v = some l → (∀ a r, l = a ++ r → a.length = i → K (V.list r) s) ∧ (l.length < i → K .nil s)) ∧ (seqU v = none → (plain v = true → y = (.error (noItemX v), s)) ∧ (¬plain v = true → On (w.ask "[]" [v, sliceV i] s) y K))
theorem sliceU_iff {β : Type} {v i w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : SliceU v i w s y K ↔ y = Then (sliceU v i w s) k := by
  have o : ((plain v = true → y = (.error (noItemX v), s)) ∧ (¬plain v = true → On (w.ask "[]" [v, sliceV i] s) y K)) ↔ y = Then ((if plain v = true then raise (noItemX v) else call "[]" [v, sliceV i] : M V) w s) k := by rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
  unfold SliceU sliceU; cases seqU v with
  | none => exact ⟨fun l => o.1 (l.2 rfl), fun l => ⟨fun _ q => (by cases q), fun _ => o.2 l⟩⟩
  | some l =>
    refine ⟨fun k' => (h _ _).1 ?_, fun k => ⟨fun l' q => ?_, fun q => by cases q⟩⟩
    · by_cases q : l.length < i
      · rw [List.drop_eq_nil_of_le (by omega)]; exact (k'.1 l rfl).2 q
      · exact (k'.1 l rfl).1 _ _ (List.take_append_drop i l).symm (by rw [List.length_take]; omega)
    · cases q
      dsimp only at k
      exact ⟨fun a r q1 q2 => (by subst q1; subst q2; exact (h _ _).2 (by rw [List.drop_left] at k; exact k)), fun q => (h _ _).2 (by rw [List.drop_eq_nil_of_le (by omega)] at k; exact k)⟩
/-- `v[i] == e` as a condition -/
def stillEq (v : V) (i : Nat) (e : V) : M Bool := do truthM (← eqM (← itemU v i) e)
def StillEq (v : V) (i : Nat) (e : V) (w : World) (s : S) (x : R Bool) : Prop := ItemU v i w s x fun c s => Compared c e w s x fun r s => Truth r w s x fun b s => x = (.ok b, s)
theorem stillEq_iff {v i e w s x} : StillEq v i e w s x ↔ x = stillEq v i e w s := by
  unfold StillEq stillEq; rw [bind_run]; refine itemU_iff fun _ _ => ?_; rw [bind_run]; refine compared_iff fun _ _ => ?_; rw [truth_iff fun _ _ => Iff.rfl, then_pure]
/-- Where the function is: at the head of the loop; behind an e that only `expected` has; behind an a that only `actual` has; behind an e that is in both; and behind the a of these, with the exception that the while loop of e raised, if it did -/
inductive Ph | top | left (e : V) | right (a : V) | both (e a : V) | rest (a : V) (p : Option X)
  deriving DecidableEq
/-- The place, i, j, missing and unexpected -/
abbrev Sd := Ph × Nat × Nat × List V × List V
/-- What the two items are: e < a, e > a or neither -/
def heads (x z : V) (i j : Nat) : M (V × V × Option Bool) := do
  let e ← itemU x i
  let a ← itemU z j
  if (← truthM (← cmpM "<" e a)) = true then return (e, a, some true)
  else if (← truthM (← cmpM ">" e a)) = true then return (e, a, some false) else return (e, a, none)
def Heads (x z : V) (i j : Nat) (w : World) (s : S) (r : R (V × V × Option Bool)) : Prop := ItemU x i w s r fun e s => ItemU z j w s r fun a s => Cmp "<" e a w s r fun c s => Truth c w s r fun b s =>
  (b = true → r = (.ok (e, a, some true), s)) ∧ (¬b = true → Cmp ">" e a w s r fun c s => Truth c w s r fun b s => (b = true → r = (.ok (e, a, some false), s)) ∧ (¬b = true → r = (.ok (e, a, none), s)))
theorem heads_iff {x z i j w s r} : Heads x z i j w s r ↔ r = heads x z i j w s := by
  unfold Heads heads; simp only [bind_run, ite_run, pure_run]
  exact itemU_iff fun _ _ => itemU_iff fun _ _ => cmp_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (cmp_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl)
/-- The handler (:109-112): what is left of the two lists comes behind the others. -/
def finish (x z : V) (i j : Nat) (m u : List V) : M (Sd ⊕ V) := do
  let a ← dedupe (← sliceU x i)
  let b ← dedupe (← sliceU z j)
  let a ← newM 0 (V.list (m ++ a))
  let b ← newM 1 (V.list (u ++ b))
  return .inr (V.list [a, b])
def Finish (x z : V) (i j : Nat) (m u : List V) (w : World) (s : S) (y : R (Sd ⊕ V)) : Prop := SliceU x i w s y fun v s => Dedupe v w s y fun a s => SliceU z j w s y fun v s => Dedupe v w s y fun b s => y = (.ok (.inr (V.list [newV s 0 (V.list (m ++ a)), newV s 1 (V.list (u ++ b))])), s)
theorem finish_iff {x z i j m u w s y} : Finish x z i j m u w s y ↔ y = finish x z i j m u w s := by
  unfold Finish finish; simp only [bind_run, then_then, newM_run, then_ok, pure_run]
  exact sliceU_iff fun _ _ => dedupe_iff fun _ _ => sliceU_iff fun _ _ => dedupe_iff fun _ _ => Iff.rfl
/-- `try: m finally: ...`: the exception, whatever it is, is kept. -/
def kept {α : Type} (m : M α) : M (X ⊕ α) := fun w s => match m w s with | (.error e, s) => (.ok (.inl e), s) | (.ok a, s) => (.ok (.inr a), s)
theorem kept_iff {α β : Type} {m : M α} {w s} {y : R β} {H : X → S → Prop} {K : α → S → Prop} {k : X ⊕ α → S → R β} (h1 : ∀ e s, H e s ↔ y = k (.inl e) s) (h : ∀ a s, K a s ↔ y = k (.inr a) s) :
    ((∀ e s', m w s = (.error e, s') → H e s') ∧ ∀ a s', m w s = (.ok a, s') → K a s') ↔ y = Then (kept m w s) k := by
  unfold kept; rcases m w s with ⟨e | a, s'⟩
  · exact ⟨fun l => (h1 _ _).1 (l.1 _ _ rfl), fun l => ⟨fun _ _ q => (by cases q; exact (h1 _ _).2 l), fun _ _ q => by cases q⟩⟩
  · exact ⟨fun l => (h _ _).1 (l.2 _ _ rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (h _ _).2 l⟩⟩
def sortedStep (x z : V) : Sd → M (Sd ⊕ V)
  | (.top, i, j, m, u) => do match ← tryE (heads x z i j) ["IndexError"] with
    | .inl _ => finish x z i j m u
    | .inr (e, a, o) => return .inl (match o with | some true => (.left e, i + 1, j, m ++ [e], u) | some false => (.right a, i, j + 1, m, u ++ [a]) | none => (.both e a, i + 1, j, m, u))
  | (.left e, i, j, m, u) => do match ← tryE (stillEq x i e) ["IndexError"] with
    | .inl _ => finish x z i j m u
    | .inr b => if b = true then return .inl (.left e, i + 1, j, m, u) else return .inl (.top, i, j, m, u)
  | (.right a, i, j, m, u) => do match ← tryE (stillEq z j a) ["IndexError"] with
    | .inl _ => finish x z i j m u
    | .inr b => if b = true then return .inl (.right a, i, j + 1, m, u) else return .inl (.top, i, j, m, u)
  | (.both e a, i, j, m, u) => do match ← kept (stillEq x i e) with
    | .inl p => return .inl (.rest a (some p), i, j + 1, m, u)
    | .inr b => if b = true then return .inl (.both e a, i + 1, j, m, u) else return .inl (.rest a none, i, j + 1, m, u)
  | (.rest a p, i, j, m, u) => do match ← tryE (stillEq z j a) ["IndexError"] with
    | .inl _ => finish x z i j m u
    | .inr b => if b = true then return .inl (.rest a p, i, j + 1, m, u) else match p with
      | none => return .inl (.top, i, j, m, u)
      | some e => if e.is "IndexError" = true then finish x z i j m u else raise e
/-- One turn. Any IndexError, also one that an object raises, ends the loop; the exception of the while loop of e waits until that of a has run, and is lost if this one raises. -/
def SortedStepAt (x z : V) (w : World) (c : Sd) (s : S) (y : R (Sd ⊕ V)) : Prop :=
  let i := c.2.1; let j := c.2.2.1; let m := c.2.2.2.1; let u := c.2.2.2.2
  let End : X → S → Prop := fun _ s => Finish x z i j m u w s y
  (c.1 = .top → ∀ r, Heads x z i j w s r → Or r ["IndexError"] y End fun h s => (h.2.2 = some true → y = (.ok (.inl (.left h.1, i + 1, j, m ++ [h.1], u)), s)) ∧ (h.2.2 = some false → y = (.ok (.inl (.right h.2.1, i, j + 1, m, u ++ [h.2.1])), s)) ∧ (h.2.2 = none → y = (.ok (.inl (.both h.1 h.2.1, i + 1, j, m, u)), s))) ∧
  (∀ e, c.1 = .left e → ∀ r, StillEq x i e w s r → Or r ["IndexError"] y End fun b s => (b = true → y = (.ok (.inl (.left e, i + 1, j, m, u)), s)) ∧ (¬b = true → y = (.ok (.inl (.top, i, j, m, u)), s))) ∧
  (∀ a, c.1 = .right a → ∀ r, StillEq z j a w s r → Or r ["IndexError"] y End fun b s => (b = true → y = (.ok (.inl (.right a, i, j + 1, m, u)), s)) ∧ (¬b = true → y = (.ok (.inl (.top, i, j, m, u)), s))) ∧
  (∀ e a, c.1 = .both e a → ∀ r, StillEq x i e w s r → (∀ p s, r = (.error p, s) → y = (.ok (.inl (.rest a (some p), i, j + 1, m, u)), s)) ∧ ∀ b s, r = (.ok b, s) → (b = true → y = (.ok (.inl (.both e a, i + 1, j, m, u)), s)) ∧ (¬b = true → y = (.ok (.inl (.rest a none, i, j + 1, m, u)), s))) ∧
  ∀ a p, c.1 = .rest a p → ∀ r, StillEq z j a w s r → Or r ["IndexError"] y End fun b s => (b = true → y = (.ok (.inl (.rest a p, i, j + 1, m, u)), s)) ∧ (¬b = true → (p = none → y = (.ok (.inl (.top, i, j, m, u)), s)) ∧ ∀ e, p = some e → (e.is "IndexError" = true → End e s) ∧ (¬e.is "IndexError" = true → y = (.error e, s)))
theorem sortedStep_iff {x z} : ∀ w c s y, SortedStepAt x z w c s y ↔ y = sortedStep x z c w s := by
  rintro w ⟨h, i, j, m, u⟩ s y
  unfold SortedStepAt; dsimp only
  cases h with
  | top =>
    simp only [forall_const, reduceCtorEq, false_implies, implies_true, and_true]
    unfold sortedStep; dsimp only; rw [bind_run, tryE_run]
    refine (one_iff fun _ => heads_iff).trans (or_iff (fun _ _ => finish_iff) fun h s => ?_)
    obtain ⟨e, a, _ | _ | _⟩ := h <;> simp [pure_run]
  | left e =>
    simp only [Ph.left.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, and_true, true_and]
    unfold sortedStep; dsimp only; rw [bind_run, tryE_run]
    exact (one_iff fun _ => stillEq_iff).trans (or_iff (fun _ _ => finish_iff) fun b s => by dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
  | right e =>
    simp only [Ph.right.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, and_true, true_and]
    unfold sortedStep; dsimp only; rw [bind_run, tryE_run]
    exact (one_iff fun _ => stillEq_iff).trans (or_iff (fun _ _ => finish_iff) fun b s => by dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
  | both e a =>
    simp only [Ph.both.injEq, and_imp, forall_eq', forall_apply_eq_imp_iff, reduceCtorEq, false_implies, implies_true, and_true, true_and]
    unfold sortedStep; dsimp only; rw [bind_run]
    exact (one_iff fun _ => stillEq_iff).trans (kept_iff (fun _ _ => Iff.rfl) fun b s => by dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
  | rest a p =>
    simp only [Ph.rest.injEq, and_imp, forall_eq', forall_apply_eq_imp_iff, reduceCtorEq, false_implies, implies_true, true_and]
    unfold sortedStep; dsimp only; rw [bind_run, tryE_run]
    refine (one_iff fun _ => stillEq_iff).trans (or_iff (fun _ _ => finish_iff) fun b s => ?_)
    dsimp only; rw [ite_run]; refine if_iff Iff.rfl ?_
    cases p with
    | none => simp [pure_run]
    | some e => simp only [reduceCtorEq, false_implies, Option.some.injEq, forall_eq', true_and]; rw [ite_run]; exact if_iff finish_iff Iff.rfl
def sortedFrom : Sd := (.top, 0, 0, [], [])

/-! ### unorderable_list_difference (:115-130) -/
/-- `l.remove(x)`: the members are compared from the left, member == x, but x itself without a question. -/
def removeM (x : V) : List V → List V → M (Option (List V))
  | _, [] => return none
  | a, c :: r => if c = x then return some (a ++ r) else do if (← truthM (← eqM c x)) = true then return some (a ++ r) else removeM x (a ++ [c]) r
def Remove {β : Type} (x : V) (w : World) (y : R β) : List V → List V → (Option (List V) → S → Prop) → S → Prop
  | _, [], K, s => K none s
  | a, c :: r, K, s => (c = x → K (some (a ++ r)) s) ∧ (¬c = x → Compared c x w s y fun v s => Truth v w s y fun b s => (b = true → K (some (a ++ r)) s) ∧ (¬b = true → Remove x w y (a ++ [c]) r K s))
theorem remove_iff {β : Type} {x w} {y : R β} {K} {k : Option (List V) → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {r a s}, Remove x w y a r K s ↔ y = Then (removeM x a r w s) k
  | [], _, _ => h _ _
  | c :: r, a, s => by
    unfold Remove removeM; simp only [bind_run, then_then, ite_run, then_ite]
    exact if_iff (h _ _) (compared_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (remove_iff h))
/-- The members of a list; none for what is no list -/
def listOf (v : V) : Option (List V) := match v with | .dict (.dict _) | .dict (.cons (.int _) (.cons (.int _) (.cons _ .nil))) => (inner v).members | _ => none
/-- `while v: x = v.pop()` for the list or object under the name n: none when it is false -/
def popM (n : String) : M (Option V) := do
  let v ← heldM n (unboundX n)
  match listOf v with
  | some l => match l.getLast? with
    | none => return none
    | some x => do setIn n (V.list l.dropLast); return some x
  | none => do if (← truthM v) = true then do let x ← callV (← readK v "pop"); return some x else return none
def Pop {β : Type} (n : String) (w : World) (s : S) (y : R β) (K : Option V → S → Prop) : Prop := Held s n (unboundX n) y fun v =>
  (∀ l, listOf v = some l → (l = [] → K none s) ∧ ∀ i x, l = i ++ [x] → K (some x) (s.putIn (cs n) (V.list i))) ∧
  (listOf v = none → Truth v w s y fun b s => (b = true → ReadK v "pop" w s y fun f s => Called f [] [] w s y fun x s => K (some x) s) ∧ (¬b = true → K none s))
theorem opt_iff {α : Type} {o : Option α} {A : α → Prop} {B : Prop} : ((∀ a, o = some a → A a) ∧ (o = none → B)) ↔ (match o with | some a => A a | none => B) := by
  cases o with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some a => exact ⟨fun l => l.1 a rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
theorem pop_iff {β : Type} {n w s} {y : R β} {K} {k : Option V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Pop n w s y K ↔ y = Then (popM n w s) k := by
  unfold Pop popM; rw [bind_run, then_then]
  refine held_iff fun v => ?_
  rw [opt_iff]
  cases listOf v with
  | some l =>
    dsimp only; rw [last_cases (l := l) (B := fun i x => K (some x) (s.putIn (cs n) (V.list i)))]
    cases l.getLast? <;> exact h _ _
  | none =>
    simp only [bind_run, then_then, ite_run, then_ite]
    exact truth_iff fun _ _ => if_iff (readK_iff fun _ _ => called_iff fun _ _ => h _ _) (h _ _)
def notInX : X := valueX (cs "list.remove(x): x not in list")
/-- `v.remove(x)` for the list or object under the name m -/
def removeIn (m : String) (x : V) : M V := do
  let v ← heldM m (unboundX m)
  match listOf v with
  | some l => do match ← removeM x [] l with
    | some r => do setIn m (V.list r); return .none
    | none => raise notInX
  | none => do callV (← readK v "remove") [x]
def RemoveIn (m : String) (x : V) (w : World) (s : S) (y : R V) : Prop := Held s m (unboundX m) y fun v =>
  (∀ l, listOf v = some l → Remove x w y [] l (fun r s => (∀ r', r = some r' → y = (.ok .none, s.putIn (cs m) (V.list r'))) ∧ (r = none → y = (.error notInX, s))) s) ∧
  (listOf v = none → ReadK v "remove" w s y fun f s => Called f [x] [] w s y fun r s => y = (.ok r, s))
theorem removeIn_iff {m x w s y} : RemoveIn m x w s y ↔ y = removeIn m x w s := by
  unfold RemoveIn removeIn; rw [bind_run]
  refine held_iff fun v => ?_
  rw [opt_iff]
  cases listOf v with
  | some l => dsimp only; rw [bind_run]; refine remove_iff fun r s => ?_; rw [opt_iff]; cases r <;> exact Iff.rfl
  | none => dsimp only; rw [bind_run]; refine readK_iff fun _ _ => ?_; rw [called_iff fun _ _ => Iff.rfl, then_pure]
/-- One turn (:122-128); n and m are the places of the two lists of the caller, which may be one place. -/
def unorderStep (n m : String) (miss : List V) : M (List V ⊕ V) := do
  match ← popM n with
  | none => do let a ← newM 0 (V.list miss); let b ← heldM m (unboundX m); return .inr (V.list [a, b])
  | some x => do match ← tryE (removeIn m x) ["ValueError"] with | .inl _ => return .inl (miss ++ [x]) | .inr _ => return .inl miss
/-- The last member of the first list is taken off, and the first member of the second list that is it or is equal to it; a member for which there is none, or for which a ValueError came, is missing. At the end the second list itself is the second answer. -/
def UnorderStepAt (n m : String) (w : World) (miss : List V) (s : S) (y : R (List V ⊕ V)) : Prop := Pop n w s y fun o s =>
  (∀ x, o = some x → ∀ r, RemoveIn m x w s r → Or r ["ValueError"] y (fun _ s => y = (.ok (.inl (miss ++ [x])), s)) fun _ s => y = (.ok (.inl miss), s)) ∧
  (o = none → Held s m (unboundX m) y fun b => y = (.ok (.inr (V.list [newV s 0 (V.list miss), b])), s))
theorem unorderStep_iff {n m} : ∀ w c s y, UnorderStepAt n m w c s y ↔ y = unorderStep n m c w s := by
  intro w c s y
  unfold UnorderStepAt unorderStep; rw [bind_run]; refine pop_iff fun o s => ?_
  rw [opt_iff]; cases o with
  | some x => dsimp only; rw [bind_run, tryE_run]; exact (one_iff fun _ => removeIn_iff).trans (or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl)
  | none => simp only [bind_run, newM_run, then_ok]; exact held_iff fun _ => Iff.rfl

/-! ### _count_diff_all_purpose (:138-171) -/
/-- A place of a list of which a member may have been replaced by NULL: none -/
abbrev Cell := Option V
/-- `c == e`: NULL is an object whose own == knows no other, so that e is asked. -/
def cellEq (nul : V) (c : Cell) (e : V) : M V := match c with | some v => eqM v e | none => if plain e = true then return .bool false else call "==" [nul, e]
def CellEq {β : Type} (nul : V) (c : Cell) (e : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ v, c = some v → Compared v e w s y K) ∧ (c = none → (plain e = true → K (.bool false) s) ∧ (¬plain e = true → On (w.ask "==" [nul, e] s) y K))
theorem cellEq_iff {β : Type} {n c e w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : CellEq n c e w s y K ↔ y = Then (cellEq n c e w s) k := by
  unfold CellEq cellEq; rw [opt_iff]; cases c with
  | some v => exact compared_iff h
  | none => dsimp only; rw [ite_run, then_ite]; exact if_iff (h _ _) (on_iff h)
/-- Each place whose value is equal to e gets NULL; how many there were -/
def mark (nul e : V) : List Cell → M (List Cell × Nat)
  | [] => return ([], 0)
  | c :: l => do
    if (← truthM (← cellEq nul c e)) = true then do let (l, n) ← mark nul e l; return (none :: l, n + 1)
    else do let (l, n) ← mark nul e l; return (c :: l, n)
def Mark {β : Type} (nul e : V) (w : World) (y : R β) : List Cell → (List Cell → Nat → S → Prop) → S → Prop
  | [], K, s => K [] 0 s
  | c :: l, K, s => CellEq nul c e w s y fun r s => Truth r w s y fun b s => (b = true → Mark nul e w y l (fun l n s => K (none :: l) (n + 1) s) s) ∧ (¬b = true → Mark nul e w y l (fun l n s => K (c :: l) n s) s)
theorem mark_iff {β : Type} {nul e w} {y : R β} : ∀ {l K} {k : List Cell × Nat → S → R β} {s}, (∀ l n s, K l n s ↔ y = k (l, n) s) → (Mark nul e w y l K s ↔ y = Then (mark nul e l w s) k)
  | [], _, _, _, h => h _ _ _
  | c :: l, _, _, _, h => by
    unfold Mark mark; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
    exact cellEq_iff fun _ _ => truth_iff fun _ _ => if_iff (mark_iff fun _ _ _ => h _ _ _) (mark_iff fun _ _ _ => h _ _ _)
def mismatch (m n : Nat) (e : V) : V := V.list [.int m, .int n, e]
/-- The loop over s (:145-159), from a place on; the count is of places that are left. -/
def pass1 (nul : V) : Nat → List Cell → List Cell → List V → M (List Cell × List V)
  | 0, _, t, r => return (t, r)
  | k + 1, s, t, r => match s with
    | [] => return (t, r)
    | none :: s => pass1 nul k s t r
    | some e :: s => do
      let (s, m) ← mark nul e (some e :: s)
      let (t, n) ← mark nul e t
      if m ≠ n then pass1 nul k s.tail t (r ++ [mismatch m n e]) else pass1 nul k s.tail t r
/-- The loop over t (:161-170) -/
def pass2 (nul : V) : Nat → List Cell → List V → M (List V)
  | 0, _, r => return r
  | k + 1, t, r => match t with
    | [] => return r
    | none :: t => pass2 nul k t r
    | some e :: t => do let (t, n) ← mark nul e (some e :: t); pass2 nul k t.tail (r ++ [mismatch 0 n e])
/-- A member that is still there is counted in both lists, and all that are equal to it are out; two counts that are not the same are told. -/
def Pass1 {β : Type} (nul : V) (w : World) (y : R β) (K : List Cell → List V → S → Prop) : Nat → List Cell → List Cell → List V → S → Prop
  | 0, _, t, r, st => K t r st
  | k + 1, s, t, r, st => (s = [] → K t r st) ∧ (∀ l, s = none :: l → Pass1 nul w y K k l t r st) ∧ ∀ e l, s = some e :: l →
    Mark nul e w y s (fun s m st => Mark nul e w y t (fun t n st => (m ≠ n → Pass1 nul w y K k s.tail t (r ++ [mismatch m n e]) st) ∧ (¬m ≠ n → Pass1 nul w y K k s.tail t r st)) st) st
/-- What is left in the second list was not in the first. -/
def Pass2 {β : Type} (nul : V) (w : World) (y : R β) (K : List V → S → Prop) : Nat → List Cell → List V → S → Prop
  | 0, _, r, st => K r st
  | k + 1, t, r, st => (t = [] → K r st) ∧ (∀ l, t = none :: l → Pass2 nul w y K k l r st) ∧ ∀ e l, t = some e :: l → Mark nul e w y t (fun t n st => Pass2 nul w y K k t.tail (r ++ [mismatch 0 n e]) st) st
theorem cells_iff {l : List Cell} {A : Prop} {B : List Cell → Prop} {C : V → List Cell → Prop} : ((l = [] → A) ∧ (∀ r, l = none :: r → B r) ∧ ∀ e r, l = some e :: r → C e r) ↔ (match l with | [] => A | none :: r => B r | some e :: r => C e r) := by
  rcases l with _ | ⟨_ | e, r⟩ <;> simp
theorem pass1_iff {β : Type} {nul w} {y : R β} {K} {k : List Cell × List V → S → R β} (h : ∀ t r s, K t r s ↔ y = k (t, r) s) : ∀ {n s t r st}, Pass1 nul w y K n s t r st ↔ y = Then (pass1 nul n s t r w st) k
  | 0, _, _, _, _ => h _ _ _
  | n + 1, s, t, r, st => by
    unfold Pass1; rw [cells_iff]; unfold pass1
    rcases s with _ | ⟨_ | e, s⟩
    · exact h _ _ _
    · exact pass1_iff h
    · dsimp only; simp only [bind_run, then_then, ite_run, then_ite]
      exact mark_iff fun _ _ _ => mark_iff fun _ _ _ => if_iff (pass1_iff h) (pass1_iff h)
theorem pass2_iff {β : Type} {nul w} {y : R β} {K} {k : List V → S → R β} (h : ∀ r s, K r s ↔ y = k r s) : ∀ {n t r st}, Pass2 nul w y K n t r st ↔ y = Then (pass2 nul n t r w st) k
  | 0, _, _, _ => h _ _
  | n + 1, t, r, st => by
    unfold Pass2; rw [cells_iff]; unfold pass2
    rcases t with _ | ⟨_ | e, t⟩
    · exact h _ _
    · exact pass2_iff h
    · dsimp only; simp only [bind_run, then_then]; exact mark_iff fun _ _ _ => pass2_iff h
def countAll (a b : V) : M V := do
  let s ← iterM a
  let t ← iterM b
  let nul ← newM 0 (cls "object")
  let (t', r) ← pass1 nul s.length (s.map some) (t.map some) []
  let r ← pass2 nul t.length t' r
  newM 1 (V.list r)
def CountAllAt (a b : V) (w : World) (s : S) (y : R V) : Prop := Iter a w s y fun l s => Iter b w s y fun m s => Pass1 (newV s 0 (cls "object")) w y (fun t r s' => Pass2 (newV s 0 (cls "object")) w y (fun r s => y = (.ok (newV s 1 (V.list r)), s)) m.length t r s') l.length (l.map some) (m.map some) [] s
theorem countAll_iff {a b w s y} : CountAllAt a b w s y ↔ y = countAll a b w s := by
  unfold CountAllAt countAll; simp only [bind_run, newM_run, then_ok]
  exact iter_iff fun _ _ => iter_iff fun _ _ => pass1_iff fun _ _ _ => pass2_iff fun _ _ => Iff.rfl

/-! ### _count_diff_hashable (:173-187) -/
/-- `for k, v in l` -/
def pairOf (v : V) : M (V × V) := match v with | .cons a (.cons b .nil) => return (a, b) | _ => raise badShape
def PairOf {β : Type} (v : V) (s : S) (y : R β) (K : V → V → Prop) : Prop := (∀ a b, v = V.list [a, b] → K a b) ∧ ((∀ a b, v ≠ V.list [a, b]) → y = (.error badShape, s))
theorem pairOf_iff {β : Type} {v s w} {y : R β} {K} {k : V × V → S → R β} (h : ∀ a b, K a b ↔ y = k (a, b) s) : PairOf v s y K ↔ y = Then (pairOf v w s) k := by
  unfold PairOf pairOf; split
  · next a b => exact ⟨fun l => (h _ _).1 (l.1 _ _ rfl), fun l => ⟨fun _ _ q => (by cases q; exact (h _ _).2 l), fun q => absurd rfl (q a b)⟩⟩
  · next e => exact ⟨fun l => l.2 e, fun l => ⟨fun a b q => absurd q (e a b), fun _ => l⟩⟩
def triV (m n e : V) : V := V.list [m, n, e]
def hash1 (t : V) : List V → List V → M (List V)
  | [], r => return r
  | p :: l, r => do
    let (e, m) ← pairOf p
    let n ← callV (← readP t "get") [e, .int 0]
    if (← truthM (← neM m n)) = true then hash1 t l (r ++ [triV m n e]) else hash1 t l r
def hash2 (s : V) : List V → List V → M (List V)
  | [], r => return r
  | p :: l, r => do
    let (e, n) ← pairOf p
    if (← inM e s) = true then hash2 s l r else hash2 s l (r ++ [triV (.int 0) n e])
def Hash1 {β : Type} (t : V) (w : World) (y : R β) (K : List V → S → Prop) : List V → List V → S → Prop
  | [], r, s => K r s
  | p :: l, r, s => PairOf p s y fun e m => ReadP t "get" w s y fun f s => Called f [e, .int 0] [] w s y fun n s => NotSame m n w s y fun d s => Truth d w s y fun b s => (b = true → Hash1 t w y K l (r ++ [triV m n e]) s) ∧ (¬b = true → Hash1 t w y K l r s)
def Hash2 {β : Type} (c : V) (w : World) (y : R β) (K : List V → S → Prop) : List V → List V → S → Prop
  | [], r, s => K r s
  | p :: l, r, s => PairOf p s y fun e n => InAt e c w s y fun b s => (b = true → Hash2 c w y K l r s) ∧ (¬b = true → Hash2 c w y K l (r ++ [triV (.int 0) n e]) s)
theorem hash1_iff {β : Type} {t w} {y : R β} {K} {k : List V → S → R β} (h : ∀ r s, K r s ↔ y = k r s) : ∀ {l r s}, Hash1 t w y K l r s ↔ y = Then (hash1 t l r w s) k
  | [], _, _ => h _ _
  | p :: l, r, s => by
    unfold Hash1 hash1; simp only [bind_run, then_then, ite_run, then_ite]
    exact pairOf_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => notSame_iff fun _ _ => truth_iff fun _ _ => if_iff (hash1_iff h) (hash1_iff h)
theorem hash2_iff {β : Type} {c w} {y : R β} {K} {k : List V → S → R β} (h : ∀ r s, K r s ↔ y = k r s) : ∀ {l r s}, Hash2 c w y K l r s ↔ y = Then (hash2 c l r w s) k
  | [], _, _ => h _ _
  | p :: l, r, s => by
    unfold Hash2 hash2; simp only [bind_run, then_then, ite_run, then_ite]
    exact pairOf_iff fun _ _ => in_iff fun _ _ => if_iff (hash2_iff h) (hash2_iff h)
def countHash (a b : V) : M V := do
  let s ← call "Counter" [a]
  let t ← call "Counter" [b]
  let l ← iterM (← callV (← readP s "items"))
  let r ← hash1 t l []
  let l ← iterM (← callV (← readP t "items"))
  let r ← hash2 s l r
  newM 0 (V.list r)
/-- The pairs of an object: its items() -/
def ItemsOf {β : Type} (c : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := ReadP c "items" w s y fun f s => Called f [] [] w s y fun v s => Iter v w s y K
def CountHashAt (a b : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Counter" [a] s) y fun c s => On (w.ask "Counter" [b] s) y fun d s => ItemsOf c w s y fun l s => Hash1 d w y (fun r s => ItemsOf d w s y fun l s => Hash2 c w y (fun r s => y = (.ok (newV s 0 (V.list r)), s)) l r s) l [] s
theorem countHash_iff {a b w s y} : CountHashAt a b w s y ↔ y = countHash a b w s := by
  unfold CountHashAt countHash ItemsOf; simp only [bind_run, then_then]
  exact on_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => iter_iff fun _ _ => hash1_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => iter_iff fun _ _ => hash2_iff fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut
