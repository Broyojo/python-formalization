import PyLean.CoreLibs.Gal.Proofs

/-! What an alias does for a program: the fields of a new one, the type variables in their order and each once, `list[T, int][str]`, `==` and hash(), `*alias`. -/

namespace PyLean.CoreLibs.Gal

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Wkr (opt_none opt_some)

variable {O E S : Type}

/-- The objects that are there in the state s are there in t, and what the functions read of them is the same. -/
def Later (W : World O E S) (old : O → S → Prop) (s t : S) : Prop := ∀ x, old x s → old x t ∧ W.isType x t = W.isType x s ∧ W.isTuple x t = W.isTuple x s ∧ W.isList x t = W.isList x s ∧ W.items x t = W.items x s ∧ W.isAlias x t = W.isAlias x s ∧ W.alias x t = W.alias x s
theorem Later.refl {W : World O E S} {old} {s : S} : Later W old s s := fun _ h => ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Later.trans {W : World O E S} {old} {s t u : S} (h : Later W old s t) (g : Later W old t u) : Later W old s u := fun x o => by
  obtain ⟨a, b, c, d, e, f, i⟩ := h x o; obtain ⟨a', b', c', d', e', f', i'⟩ := g x a
  exact ⟨a', b'.trans b, c'.trans c, d'.trans d, e'.trans e, f'.trans f, i'.trans i⟩
/-- A new tuple, alias or iterator has the contents that it was made with and leaves the others as they are; written parameters and an iterator that is used are read again. -/
structure Heap (W : World O E S) (old : O → S → Prop) : Prop where
  tuple : ∀ l s t s1, W.newTuple l s = (t, s1) → Later W old s s1 ∧ old t s1 ∧ W.isTuple t s1 = true ∧ W.items t s1 = l
  alias : ∀ k g s a s1, W.newAlias k g s = (a, s1) → Later W old s s1 ∧ old a s1 ∧ W.isAlias a s1 = true ∧ W.alias a s1 = g
  params : ∀ a p s, old a s → W.isAlias a s = true → W.alias a (W.putParams a p s) = { W.alias a s with params := some p }
  iter : ∀ a s i s1, W.newIter a s = (i, s1) → Later W old s s1 ∧ W.iter i s1 = some a
  used : ∀ i a s, W.iter i s = some a → W.iter i (W.putIter i none s) = none ∧ Later W old s (W.putIter i none s)
  stays : ∀ k g s i, W.iter i s = none → W.iter i (W.newAlias k g s).2 = none ∧ ∀ l, W.iter i (W.newTuple l s).2 = none

theorem mk {α : Type} {r : α × S} : Made r fun p s => ((.ok r.1, r.2) : Res E S α) = (.ok p, s) := by rintro _ _ rfl; rfl
theorem mk2 {α : Type} {r : α × S} {P : α → S → Prop} (h : P r.1 r.2) : Made r P := by rintro _ _ rfl; exact h

/-! ### The type variables -/
section
variable [DecidableEq O]
theorem fresh_append : ∀ (l m acc : List O), fresh acc (l ++ m) = fresh (fresh acc l) m
  | [], _, _ => rfl
  | x :: l, m, acc => by show fresh acc (x :: (l ++ m)) = _; show (if x ∈ acc then fresh acc (l ++ m) else fresh (acc ++ [x]) (l ++ m)) = fresh (if x ∈ acc then fresh acc l else fresh (acc ++ [x]) l) m; split <;> exact fresh_append l m _
theorem fresh_mem : ∀ {l acc : List O} {x : O}, x ∈ fresh acc l ↔ x ∈ acc ∨ x ∈ l
  | [], _, _ => by simp [fresh]
  | y :: l, acc, x => by
    unfold fresh; by_cases h : y ∈ acc
    · rw [ite_eq_left h, fresh_mem, List.mem_cons]; exact ⟨fun g => g.imp id .inr, fun g => g.elim .inl fun g => g.elim (fun e => .inl (e ▸ h)) .inr⟩
    · rw [ite_eq_right h, fresh_mem, List.mem_append, List.mem_singleton, List.mem_cons]; exact or_assoc
theorem fresh_nodup : ∀ {l acc : List O}, acc.Nodup → (fresh acc l).Nodup
  | [], _, h => h
  | y :: l, acc, h => by
    unfold fresh; by_cases g : y ∈ acc
    · rw [ite_eq_left g]; exact fresh_nodup h
    · rw [ite_eq_right g]; refine fresh_nodup (List.nodup_append.2 ⟨h, by simp, fun a m b n => ?_⟩); rw [List.mem_singleton.1 n]; exact fun e => g (e ▸ m)
theorem fresh_twice : ∀ (l b acc : List O), fresh acc (fresh b l) = fresh (fresh acc b) l
  | [], _, _ => rfl
  | x :: l, b, acc => by
    show fresh acc (if x ∈ b then fresh b l else fresh (b ++ [x]) l) = if x ∈ fresh acc b then fresh (fresh acc b) l else fresh (fresh acc b ++ [x]) l
    by_cases h : x ∈ b
    · rw [ite_eq_left h, ite_eq_left (fresh_mem.2 (.inr h))]; exact fresh_twice l b acc
    · rw [ite_eq_right h, fresh_twice l _ acc, fresh_append]
      show fresh (if x ∈ fresh acc b then fresh acc b else fresh acc b ++ [x]) l = _
      split <;> rfl
/-- P holds for each x of l with the list beside it. -/
def Each (P : O → List O → Prop) : List O → List (List O) → Prop
  | [], [] => True
  | x :: l, v :: r => P x v ∧ Each P l r
  | _, _ => False
/-- The type variables of an argument, with repetitions, in the order in which they are read: a class has none, a type variable is one, another object has those of its `__parameters__`; in a tuple or a list, up to n of them in one another, those of the items. The questions for these attributes change nothing. -/
def Vars (W : World O E S) (old : O → S → Prop) (s0 : S) : Nat → O → List O → Prop
  | 0, _, _ => False
  | n + 1, x, v => old x s0 ∧ ((W.isType x s0 = true ∧ v = []) ∨ (W.isType x s0 = false ∧ ((∀ s, Later W old s0 s → W.hasAttr x "__typing_subst__" s = (.ok true, s)) ∧ v = [x] ∨ (∀ s, Later W old s0 s → W.hasAttr x "__typing_subst__" s = (.ok false, s)) ∧
      ((∃ p, old p s0 ∧ W.isTuple p s0 = true ∧ (∀ s, Later W old s0 s → W.getOpt x "__parameters__" s = (.ok (some p), s)) ∧ v = W.items p s0) ∨ (∀ s, Later W old s0 s → W.getOpt x "__parameters__" s = (.ok none, s)) ∧
        ((W.isTuple x s0 = false ∧ W.isList x s0 = false ∧ v = []) ∨ ((W.isTuple x s0 = true ∨ W.isList x s0 = true) ∧ (W.isList x s0 = true → ∀ s, Later W old s0 s → W.seq x s = (.ok (W.items x s0), s)) ∧ ∃ r, Each (Vars W old s0 n) (W.items x s0) r ∧ v = r.flatten))))))
variable {W : World O E S} {old : O → S → Prop}
theorem find_run (H : Heap W old) {s0 : S} {n : Nat} {R : O → S → Res E S O → Prop}
    (ih : ∀ x r s, Later W old s0 s → old x s0 → (W.isTuple x s0 = true ∨ W.isList x s0 = true) → (W.isList x s0 = true → ∀ s, Later W old s0 s → W.seq x s = (.ok (W.items x s0), s)) → Each (Vars W old s0 n) (W.items x s0) r → ∃ t s1, R x s (.ok t, s1) ∧ Later W old s s1 ∧ W.isTuple t s1 = true ∧ W.items t s1 = fresh [] r.flatten) :
    ∀ (l : List O) (r : List (List O)) (acc : List O) (s : S), Later W old s0 s → Each (Vars W old s0 (n + 1)) l r → ∃ s1, Later W old s s1 ∧ ∀ {β : Type} (y : Res E S β) K, K (fresh acc r.flatten) s1 → FindAt W R l acc s y K
  | [], [], acc, s, _, _ => ⟨s, .refl, fun _ _ h => h⟩
  | [], _ :: _, _, _, _, e => e.elim
  | _ :: _, [], _, _, _, e => e.elim
  | x :: l, v :: r, acc, s, h, ⟨⟨o, c⟩, e⟩ => by
    have hx := h x o
    have go : ∀ s1, Later W old s s1 → ∃ s2, Later W old s s2 ∧ ∀ {β : Type} (y : Res E S β) K, K (fresh acc (v :: r).flatten) s2 → FindAt W R l (fresh acc v) s1 y K := fun s1 h1 => by
      obtain ⟨s2, h2, g⟩ := find_run H ih l r (fresh acc v) s1 (h.trans h1) e
      exact ⟨s2, h1.trans h2, fun y K k => g y K (by rw [← fresh_append]; exact k)⟩
    rcases c with ⟨t, rfl⟩ | ⟨t, c⟩
    · obtain ⟨s2, h2, g⟩ := go s .refl
      exact ⟨s2, h2, fun y K k => ⟨fun _ => g y K k, fun f => by rw [hx.2.1, t] at f; cases f⟩⟩
    · have nt : ¬W.isType x s = true := by rw [hx.2.1, t]; decide
      rcases c with ⟨a, rfl⟩ | ⟨a, c⟩
      · obtain ⟨s2, h2, g⟩ := go s .refl
        exact ⟨s2, h2, fun y K k => ⟨fun f => absurd f nt, fun _ => by rw [a s h]; exact ⟨fun _ => g y K k, nofun⟩⟩⟩
      · rcases c with ⟨p, op', tp, b, rfl⟩ | ⟨b, c⟩
        · have hp := h p op'
          obtain ⟨s2, h2, g⟩ := go s .refl
          refine ⟨s2, h2, fun y K k => ⟨fun f => absurd f nt, fun _ => ?_⟩⟩
          rw [a s h]; refine ⟨nofun, fun _ => ?_⟩; rw [b s h]
          refine ⟨fun f => (nomatch f.1), fun _ => (opt_some rfl).2 ⟨fun _ => ?_, fun f => ?_⟩⟩
          · rw [hp.2.2.2.2.1]; exact g y K k
          · rw [hp.2.2.1, tp] at f; cases f
        · rcases c with ⟨ct, cl, rfl⟩ | ⟨c, sq, q, eq, rfl⟩
          · obtain ⟨s2, h2, g⟩ := go s .refl
            refine ⟨s2, h2, fun y K k => ⟨fun f => absurd f nt, fun _ => ?_⟩⟩
            rw [a s h]; refine ⟨nofun, fun _ => ?_⟩; rw [b s h]
            refine ⟨fun f => ?_, fun _ => (opt_none rfl).2 (g y K k)⟩
            rw [hx.2.2.1, hx.2.2.2.1, ct, cl] at f; rcases f.2 with f | f <;> cases f
          · obtain ⟨t', s1, g1, h1, tt, it⟩ := ih x q s h o c sq eq
            obtain ⟨s2, h2, g⟩ := go s1 h1
            refine ⟨s2, h2, fun y K k => ⟨fun f => absurd f nt, fun _ => ?_⟩⟩
            rw [a s h]; refine ⟨nofun, fun _ => ?_⟩; rw [b s h]
            refine ⟨fun _ => ⟨_, g1, fun _ => ?_, fun f => by rw [tt] at f; cases f⟩, fun f => absurd ⟨rfl, by rw [hx.2.2.1, hx.2.2.2.1]; exact c⟩ f⟩
            rw [it, fresh_twice]; exact g y K k
/-- _Py_make_parameters() of a tuple or a list whose items have the type variables r: a new tuple of them, each once, where it stands first -/
theorem make_run (H : Heap W old) {s0 : S} : ∀ (n d : Nat), (∀ k s, k < d + (n + 1) → W.enter k s = (.ok (), s)) → ∀ (x : O) (r : List (List O)) (s : S), Later W old s0 s → old x s0 → (W.isList x s0 = true → ∀ s, Later W old s0 s → W.seq x s = (.ok (W.items x s0), s)) →
    Each (Vars W old s0 n) (W.items x s0) r → ∃ t s1, Lv (MakeAt W) (n + 1) (d, x) s (.ok t, s1) ∧ Later W old s s1 ∧ W.isTuple t s1 = true ∧ W.items t s1 = fresh [] r.flatten := by
  intro n; induction n with
  | zero =>
    intro d en x r s h o sq e
    have key : ∃ s1, Later W old s s1 ∧ ∀ {β : Type} (y : Res E S β) K, K (fresh [] r.flatten) s1 → FindAt W (fun t => Lv (MakeAt W) 0 (d + 1, t)) (W.items x s0) [] s y K := by
      cases hl : W.items x s0 with
      | nil => rw [hl] at e; cases r with
        | nil => exact ⟨s, .refl, fun _ _ k => k⟩
        | cons _ _ => exact e.elim
      | cons _ _ => rw [hl] at e; cases r with
        | nil => exact e.elim
        | cons _ _ => exact e.1.elim
    obtain ⟨s1, h1, g⟩ := key
    obtain ⟨h2, _, t2, i2⟩ := H.tuple (fresh [] r.flatten) s1 _ _ rfl
    refine ⟨_, _, ?_, h1.trans h2, t2, i2⟩
    show Ask (W.enter d s) _ _
    rw [en d s (by omega)]
    exact ⟨fun l => by rw [(h x o).2.2.2.1] at l; rw [sq l s h]; exact g _ _ mk, fun _ => by rw [(h x o).2.2.2.2.1]; exact g _ _ mk⟩
  | succ n ih =>
    intro d en x r s h o sq e
    obtain ⟨s1, h1, g⟩ := find_run H (R := fun t => Lv (MakeAt W) (n + 1) (d + 1, t)) (fun x r s h o _ sq e => ih (d + 1) (fun k s l => en k s (by omega)) x r s h o sq e) (W.items x s0) r [] s h e
    obtain ⟨h2, _, t2, i2⟩ := H.tuple (fresh [] r.flatten) s1 _ _ rfl
    refine ⟨_, _, ?_, h1.trans h2, t2, i2⟩
    show Ask (W.enter d s) _ _
    rw [en d s (by omega)]
    exact ⟨fun l => by rw [(h x o).2.2.2.1] at l; rw [sq l s h]; exact g _ _ mk, fun _ => by rw [(h x o).2.2.2.2.1]; exact g _ _ mk⟩

/-! ### Values for the type variables -/
/-- An argument that is given and that is no `*tuple[...]`: a class, or an object without `__typing_unpacked_tuple_args__` or with None there -/
def Whole (W : World O E S) (old : O → S → Prop) (s0 : S) (v : O) : Prop := old v s0 ∧ (W.isType v s0 = true ∨ W.isType v s0 = false ∧ ¬(W.isAlias v s0 = true ∧ (W.alias v s0).starred = true ∧ (W.alias v s0).origin = W.tupleType) ∧
  ∀ s, Later W old s0 s → W.getOpt v "__typing_unpacked_tuple_args__" s = (.ok none, s) ∨ W.getOpt v "__typing_unpacked_tuple_args__" s = (.ok (some W.none), s))
/-- The parameter has no `__typing_prepare_subst__`, or it leaves a tuple of so many arguments as it is. -/
def Leaves (W : World O E S) (old : O → S → Prop) (s0 : S) (self : O) (vs : List O) (p : O) : Prop := ∀ s, Later W old s0 s → W.getOpt p "__typing_prepare_subst__" s = (.ok none, s) ∨ W.getOpt p "__typing_prepare_subst__" s = (.ok (some W.none), s) ∨
  ∃ f, f ≠ W.none ∧ W.getOpt p "__typing_prepare_subst__" s = (.ok (some f), s) ∧ ∀ t, W.isTuple t s = true → W.items t s = vs → W.call f [self, t] s = (.ok t, s)
/-- What the argument x becomes: a class stays; a parameter, whose value is v, becomes what its `__typing_subst__` makes of v; an object without type variables stays. -/
def Becomes (W : World O E S) (old : O → S → Prop) (s0 : S) (ps vs : List O) (x r : O) : Prop := old x s0 ∧ (W.isType x s0 = true ∧ r = x ∨ W.isType x s0 = false ∧ W.isTuple x s0 = false ∧ W.isList x s0 = false ∧ (∀ s, Later W old s0 s → W.getOpt x "__typing_is_unpacked_typevartuple__" s = (.ok none, s)) ∧
  ((∃ f v, (∀ s, Later W old s0 s → W.getOpt x "__typing_subst__" s = (.ok (some f), s) ∧ W.call f [v] s = (.ok r, s)) ∧ bound ps vs x = some v) ∨ (∀ s, Later W old s0 s → W.getOpt x "__typing_subst__" s = (.ok none, s) ∧ W.getOpt x "__parameters__" s = (.ok none, s)) ∧ r = x))
def Both (P : O → O → Prop) : List O → List O → Prop
  | [], [] => True
  | x :: l, v :: r => P x v ∧ Both P l r
  | _, _ => False
theorem flat_run {s0 s : S} (h : Later W old s0 s) {β : Type} {y : Res E S β} {K : List O → S → Prop} : ∀ (l acc : List O), (∀ v ∈ l, Whole W old s0 v) → K (acc ++ l) s → FlatAt W l acc s y K
  | [], acc, _, k => by rw [List.append_nil] at k; exact k
  | v :: l, acc, w, k => by
    have ih : FlatAt W l (acc ++ [v]) s y K := flat_run h l _ (fun v m => w v (List.mem_cons_of_mem _ m)) (by rw [List.append_assoc]; exact k)
    obtain ⟨o, c⟩ := w v List.mem_cons_self
    obtain ⟨_, a, _, _, _, b, d⟩ := h v o
    refine ⟨fun _ => ih, fun f => ⟨fun g => ?_, fun _ => ?_⟩⟩ <;> rcases c with c | ⟨c, n, g'⟩
    · rw [a, c] at f; cases f
    · rw [b, d] at g; exact absurd g n
    · rw [a, c] at f; cases f
    · rcases g' s h with g | g <;> rw [g]
      · exact (opt_none rfl).2 ((opt_none rfl).2 ih)
      · exact (opt_some rfl).2 ⟨fun _ => (opt_none rfl).2 ih, fun n => absurd rfl n⟩
theorem prep_run {s0 s : S} (h : Later W old s0 s) {self i : O} {vs : List O} (t : W.isTuple i s = true) (e : W.items i s = vs) {β : Type} {y : Res E S β} {K : O → S → Prop} (k : K i s) : ∀ l : List O, (∀ p ∈ l, Leaves W old s0 self vs p) → PrepAt W self l i s y K
  | [], _ => k
  | p :: l, w => by
    have ih : PrepAt W self l i s y K := prep_run h t e k l fun p m => w p (List.mem_cons_of_mem _ m)
    show Ask _ _ _
    rcases w p List.mem_cons_self s h with g | g | ⟨f, n, g, c⟩ <;> rw [g]
    · exact (opt_none rfl).2 ih
    · exact (opt_some rfl).2 ⟨fun _ => ih, fun n => absurd rfl n⟩
    · exact (opt_some rfl).2 ⟨fun z => absurd z n, fun _ => ⟨fun _ => by rw [c i t e]; exact ih, fun f => by rw [t] at f; cases f⟩⟩
theorem repl_run {s0 s : S} (h : Later W old s0 s) {R : O → S → Res E S O → Prop} {ps vs : List O} {β : Type} {y : Res E S β} {K : List O → S → Prop} : ∀ (l r acc : List O), Both (Becomes W old s0 ps vs) l r → K (acc ++ r) s → ReplAt W R ps vs l acc s y K
  | [], [], acc, _, k => by rw [List.append_nil] at k; exact k
  | [], _ :: _, _, e, _ => e.elim
  | _ :: _, [], _, e, _ => e.elim
  | x :: l, r :: q, acc, ⟨⟨o, c⟩, e⟩, k => by
    have ih : ReplAt W R ps vs l (acc ++ [r]) s y K := repl_run h l q _ e (by rw [List.append_assoc]; exact k)
    obtain ⟨_, a, b, d, _⟩ := h x o
    rcases c with ⟨c, rfl⟩ | ⟨c, ct, cl, u, c'⟩
    · exact ⟨fun _ => ih, fun f => by rw [a, c] at f; cases f⟩
    · refine ⟨fun f => by rw [a, c] at f; (cases f), fun _ => ⟨fun f => by rw [b, d, ct, cl] at f; (rcases f with f | f <;> cases f), fun _ => ⟨fun f => by rw [a, c] at f; (cases f), fun _ => ?_⟩⟩⟩
      rw [u s h]; refine (opt_none rfl).2 ?_
      show Ask _ _ _
      rcases c' with ⟨f, v, g, bd⟩ | ⟨g, rfl⟩
      · rw [(g s h).1]; refine (opt_some rfl).2 ((opt_some bd).2 ?_); rw [(g s h).2]; exact ⟨fun _ => ih, nofun⟩
      · rw [(g s h).1]; refine (opt_none rfl).2 ?_; show Ask _ _ _; rw [(g s h).2]; exact (opt_none rfl).2 ⟨fun _ => ih, nofun⟩
/-- What was given, as a list: a tuple is the arguments, anything else is the only one. -/
def given (W : World O E S) (i : O) (s : S) : List O := if W.isTuple i s = true then W.items i s else [i]
theorem given_tup {i : O} {s : S} (h : W.isTuple i s = true) : given W i s = W.items i s := ite_eq_left h
theorem given_run {i : O} {s : S} {P : List O → Prop} (h : P (given W i s)) : GivenAt W i s P := given_eq.2 h
/-- The arguments args of an alias, with the values given in i for its parameters ps: a new tuple of what each one becomes -/
theorem subs_run (H : Heap W old) {s : S} {self args p i : O} {r : List O} (oa : old args s) (op' : old p s) (al : W.isList args s = false) (ne : W.items p s ≠ []) (len : (given W i s).length = (W.items p s).length) (wh : ∀ v ∈ given W i s, Whole W old s v) (lv : ∀ q ∈ W.items p s, Leaves W old s self (given W i s) q)
    (bc : Both (Becomes W old s (W.items p s) (given W i s)) (W.items args s) r) : ∃ t s1, Rec (SubsAt W self p) (args, i) s (.ok t, s1) ∧ Later W old s s1 ∧ old t s1 ∧ W.isTuple t s1 = true ∧ W.items t s1 = r := by
  obtain ⟨h1, _, t1, i1⟩ := H.tuple (given W i s) s _ _ rfl
  obtain ⟨h2, o2, t2, i2⟩ := H.tuple r _ _ _ (rfl : W.newTuple r (W.newTuple (given W i s) s).2 = (_, _))
  refine ⟨_, _, ⟨1, fun f => absurd f ne, fun _ => ?_⟩, h1.trans h2, o2, t2, i2⟩
  refine given_run (P := fun l => FlatAt W l [] s _ _) (flat_run .refl _ _ wh fun a u e => ?_)
  have e : W.newTuple (given W i s) s = (a, u) := by rw [← e]; rfl
  have ea : a = (W.newTuple (given W i s) s).1 := by rw [e]
  have eu : u = (W.newTuple (given W i s) s).2 := by rw [e]
  subst ea eu
  refine prep_run h1 t1 i1 (given_run ?_) _ lv
  have g : given W (W.newTuple (given W i s) s).1 (W.newTuple (given W i s) s).2 = given W i s := (given_tup t1).trans i1
  rw [g]
  refine ⟨fun f => absurd f (by omega), fun f => absurd f (by omega), fun _ => ⟨fun f => ?_, fun _ => ?_⟩⟩
  · rw [(h1 args oa).2.2.2.1, al] at f; cases f
  · rw [(h1 args oa).2.2.2.2.1]; exact repl_run h1 _ _ _ bc fun a b e => by rw [List.nil_append] at e; exact mk a b e
/-- Another number of arguments than parameters is a TypeError with the repr() of the alias and both numbers. -/
theorem count_run (H : Heap W old) {s : S} {self args p i : O} {txt : String} (ne : W.items p s ≠ []) (len : (given W i s).length ≠ (W.items p s).length) (wh : ∀ v ∈ given W i s, Whole W old s v) (lv : ∀ q ∈ W.items p s, Leaves W old s self (given W i s) q)
    (rp : ∀ s1, Later W old s s1 → W.repr self s1 = (.ok txt, s1)) : ∃ s1, Rec (SubsAt W self p) (args, i) s (.error (.new "TypeError" s!"Too {if (W.items p s).length < (given W i s).length then "many" else "few"} arguments for {txt}; actual {(given W i s).length}, expected {(W.items p s).length}"), s1) := by
  obtain ⟨h1, _, t1, i1⟩ := H.tuple (given W i s) s _ _ rfl
  refine ⟨(W.newTuple (given W i s) s).2, 1, fun f => absurd f ne, fun _ => ?_⟩
  refine given_run (P := fun l => FlatAt W l [] s _ _) (flat_run .refl _ _ wh fun a u e => ?_)
  have e : W.newTuple (given W i s) s = (a, u) := by rw [← e]; rfl
  have ea : a = (W.newTuple (given W i s) s).1 := by rw [e]
  have eu : u = (W.newTuple (given W i s) s).2 := by rw [e]
  subst ea eu
  refine prep_run h1 t1 i1 (given_run ?_) _ lv
  have g : given W (W.newTuple (given W i s) s).1 (W.newTuple (given W i s) s).2 = given W i s := (given_tup t1).trans i1
  rw [g, rp _ h1]
  exact ⟨fun f => by rw [ite_eq_left f]; rfl, fun f => by rw [ite_eq_right (by omega)]; rfl, fun f => absurd f len⟩
end

/-! ### All together -/
/-- In the states N hash() and `==` of the objects of K have fixed answers: h x is the hash, q x y whether they are equal. `==` changes nothing; hash() can change the state, for example keep the hash of a tuple, within N. -/
structure Calm (W : World O E S) (N : S → Prop) (K : O → Prop) (h : O → Int) (q : O → O → Bool) : Prop where
  hash : ∀ x s, N s → K x → ∃ t, W.hash x s = (.ok (h x), t) ∧ N t
  eq : ∀ x y s, N s → K x → K y → W.eq x y s = (.ok (q x y), s) ∧ W.richEq x y s = (.ok (W.ofBool (q x y)), s)
  refl : ∀ x, q x x = true
  same : ∀ x y, q x y = true → h x = h y
  bool : W.ofBool true ≠ W.ofBool false
structure Deep (F : Fns) : Prop where
  /-- GenericAlias(o, a): the origin, the tuple a itself, or a new tuple of a, no star, and no parameters yet -/
  new : ∀ {O E S : Type} (W : World O E S) old, Heap W old → ∀ t o a s, ∃ x b s1, Gives (F.new W t [o, a] []) s (.ok x, s1) ∧ W.isAlias x s1 = true ∧ Later W old s s1 ∧ (W.alias x s1).origin = o ∧ (W.alias x s1).args = b ∧ (W.alias x s1).starred = false ∧ (W.alias x s1).params = none ∧
    (W.isTuple a s = true → b = a) ∧ (W.isTuple a s = false → ∃ s2, W.newTuple [a] s = (b, s2) ∧ W.items b s2 = [a])
  /-- a.__parameters__: the type variables of the arguments, each once, where it stands first; the same object the next time -/
  parameters : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) old, Heap W old → ∀ a s n r, old a s → W.isAlias a s = true → (W.alias a s).params = none → old (W.alias a s).args s → W.isList (W.alias a s).args s = false → (∀ k s, k < n + 1 → W.enter k s = (.ok (), s)) →
    Each (Vars W old s n) (W.items (W.alias a s).args s) r → ∃ t s1, Later W old s s1 ∧ W.isTuple t s1 = true ∧ W.items t s1 = fresh [] r.flatten ∧ (fresh [] r.flatten).Nodup ∧ (∀ x, x ∈ fresh [] r.flatten ↔ x ∈ r.flatten) ∧
      Gives (F.parameters W a) s (.ok t, W.putParams a t s1) ∧ Gives (F.parameters W a) (W.putParams a t s1) (.ok t, W.putParams a t s1)
  /-- a[i] with as many values as parameters: a new alias with the same origin and star, and with what each argument becomes -/
  getitem : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) old, Heap W old → ∀ a i p s r, (W.alias a s).params = some p → old a s → old p s → old (W.alias a s).args s → W.isList (W.alias a s).args s = false → W.items p s ≠ [] → (∀ v ∈ given W i s, Whole W old s v) → (∀ q ∈ W.items p s, Leaves W old s a (given W i s) q) →
    ((given W i s).length = (W.items p s).length → Both (Becomes W old s (W.items p s) (given W i s)) (W.items (W.alias a s).args s) r → ∃ x s1, Gives (F.getitem W a i) s (.ok x, s1) ∧ W.isAlias x s1 = true ∧ (W.alias x s1).origin = (W.alias a s).origin ∧ (W.alias x s1).starred = (W.alias a s).starred ∧ W.items (W.alias x s1).args s1 = r) ∧
    ((given W i s).length ≠ (W.items p s).length → ∀ txt, (∀ s1, Later W old s s1 → W.repr a s1 = (.ok txt, s1)) → ∃ s1, Gives (F.getitem W a i) s (.error (.new "TypeError" s!"Too {if (W.items p s).length < (given W i s).length then "many" else "few"} arguments for {txt}; actual {(given W i s).length}, expected {(W.items p s).length}"), s1))
  /-- Two aliases are equal when both have a star or none, and origins and arguments are equal; `!=` is the opposite, and equal ones have one hash. -/
  equal : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) N K h q, Calm W N K h q → ∀ a b x z, (∀ s, N s → W.isAlias b s = true ∧ W.alias a s = x ∧ W.alias b s = z) → K x.origin → K z.origin → K x.args → K z.args →
    let e := x.starred == z.starred && q x.origin z.origin && q x.args z.args
    (∀ s, N s → Gives (F.compare W a b .eq) s (.ok (W.ofBool e), s) ∧ Gives (F.compare W a b .ne) s (.ok (W.ofBool !e), s)) ∧ (e = true → ∃ v, ∀ s, N s → (∃ t, Gives (F.hash W a) s (.ok v, t)) ∧ ∃ t, Gives (F.hash W b) s (.ok v, t))
  /-- iter(a) gives one new alias like a, with a star, and then StopIteration. -/
  star : ∀ {O E S : Type} (W : World O E S) old, Heap W old → ∀ a s, old a s → old (W.alias a s).args s → W.isTuple (W.alias a s).args s = true → ∃ i s1 x s2, Gives (F.iter W a) s (.ok i, s1) ∧ Gives (F.iternext W i) s1 (.ok x, s2) ∧ W.isAlias x s2 = true ∧ (W.alias x s2).origin = (W.alias a s).origin ∧ (W.alias x s2).args = (W.alias a s).args ∧ (W.alias x s2).starred = true ∧
    ∃ s3, Gives (F.iternext W i) s2 (.error (.new "StopIteration" ""), s3)

theorem deep : Deep fns where
  new W old H t o a s := by
    cases h : W.isTuple a s
    · obtain ⟨h1, _, _, i1⟩ := H.tuple [a] s _ _ rfl
      obtain ⟨h2, _, a2, g2⟩ := H.alias t ⟨o, (W.newTuple [a] s).1, none, false, W.hasVector o (W.newTuple [a] s).2⟩ (W.newTuple [a] s).2 _ _ rfl
      refine ⟨_, (W.newTuple [a] s).1, _, (law.new W t [o, a] [] s _).1 ⟨fun f => absurd rfl f, fun _ => ⟨fun f => absurd rfl f, fun o' b' e => ?_⟩⟩, a2, h1.trans h2, by rw [g2], by rw [g2], by rw [g2], by rw [g2], nofun, fun _ => ⟨_, rfl, i1⟩⟩
      cases e; exact ⟨fun f => by rw [h] at f; (cases f), fun _ => mk2 mk⟩
    · obtain ⟨h2, _, a2, g2⟩ := H.alias t ⟨o, a, none, false, W.hasVector o s⟩ s _ _ rfl
      refine ⟨_, a, _, (law.new W t [o, a] [] s _).1 ⟨fun f => absurd rfl f, fun _ => ⟨fun f => absurd rfl f, fun o' b' e => ?_⟩⟩, a2, h2, by rw [g2], by rw [g2], by rw [g2], by rw [g2], fun _ => rfl, nofun⟩
      cases e; exact ⟨fun _ => mk, fun f => by rw [h] at f; cases f⟩
  parameters W old H a s n r oa ia np og al en ea := by
    obtain ⟨t, s1, g, h1, t1, i1⟩ := make_run H n 0 (fun k s l => en k s (by omega)) _ r s .refl og (fun f => by rw [al] at f; cases f) ea
    refine ⟨t, s1, h1, t1, i1, fresh_nodup List.nodup_nil, fun x => fresh_mem.trans ⟨fun g => g.resolve_left nofun, .inr⟩, (law.parameters W a s _).1 ((opt_none np).2 ⟨_, ⟨_, g⟩, rfl⟩), (law.parameters W a _ _).1 ((opt_some ?_).2 rfl)⟩
    rw [H.params a t s1 (h1 a oa).1 ((h1 a oa).2.2.2.2.2.1.trans ia)]
  getitem W old H a i p s r hp oa op' og al ne wh lv := by
    refine ⟨fun len bc => ?_, fun len txt rp => ?_⟩
    · obtain ⟨t, s1, g, h1, o1, t1, i1⟩ := subs_run H og op' al ne len wh lv bc
      obtain ⟨h2, _, a2, g2⟩ := H.alias W.aliasType { (⟨(W.alias a s).origin, t, none, false, W.hasVector (W.alias a s).origin s1⟩ : Ga _) with starred := (W.alias a s).starred } s1 _ _ rfl
      have ea := (h1 a oa).2.2.2.2.2.2
      refine ⟨_, _, (law.getitem W a i s _).1 ((opt_some hp).2 ⟨_, g, ?_⟩), a2, by rw [g2], by rw [g2], ?_⟩
      · refine ⟨fun _ => ?_, fun f => by rw [t1] at f; cases f⟩
        rw [ea]; exact mk
      · rw [g2]; exact (h2 t o1).2.2.2.2.1.trans i1
    · obtain ⟨s1, g⟩ := count_run (args := (W.alias a s).args) H ne len wh lv rp
      exact ⟨s1, (law.getitem W a i s _).1 ((opt_some hp).2 ⟨_, g, rfl⟩)⟩
  equal W N K h q C a b x z f ka kb ga gb := by
    dsimp only
    have eqa : ∀ {s : _} {β : Type} {y : Res _ _ β} {k : _ → _ → Prop}, N s → k (W.ofBool (x.starred == z.starred && q x.origin z.origin && q x.args z.args)) s → EqAt W a b s y k := fun {s β y k} n g => by
      unfold EqAt; rw [(f s n).2.1, (f s n).2.2]
      by_cases e : x.starred = z.starred
      · refine ⟨fun f => absurd e f, fun _ => ?_⟩
        have fin : ∀ r, r = q x.origin z.origin → ((r = false → k (W.ofBool false) s) ∧ (r = true → Ask (W.richEq (W.alias a s).args (W.alias b s).args s) y k)) := by
          rintro r rfl; rw [(f s n).2.1, (f s n).2.2, (C.eq _ _ s n ga gb).2]; rw [e] at g
          cases hq : q x.origin z.origin <;> rw [hq] at g
          · exact ⟨fun _ => by simpa using g, nofun⟩
          · exact ⟨nofun, fun _ => by show k _ _; simpa using g⟩
        exact ⟨fun f => fin true (by rw [f, C.refl]), fun f => by rw [(C.eq _ _ s n ka kb).1]; exact fin _ rfl⟩
      · refine ⟨fun _ => ?_, fun f => absurd f e⟩
        have : (x.starred == z.starred) = false := by simpa using e
        rw [this] at g; exact g
    refine ⟨fun s n => ⟨(law.compare W a b .eq s _).1 ⟨fun g => absurd ⟨(f s n).1, .inl rfl⟩ g, fun _ _ => eqa n rfl, fun _ => nofun⟩, (law.compare W a b .ne s _).1 ⟨fun g => absurd ⟨(f s n).1, .inr rfl⟩ g, fun _ => nofun, fun _ _ => eqa n ?_⟩⟩, fun e => ?_⟩
    · cases x.starred == z.starred && q x.origin z.origin && q x.args z.args
      · exact ⟨fun f => absurd f.symm C.bool, fun _ => rfl⟩
      · exact ⟨fun _ => rfl, fun f => absurd rfl f⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true] at e
      refine ⟨(BitVec.ofInt 64 (h x.origin) ^^^ BitVec.ofInt 64 (h x.args)).toInt, fun s n => ⟨?_, ?_⟩⟩
      · obtain ⟨t, h1, n1⟩ := C.hash _ s n ka
        obtain ⟨u, h2, _⟩ := C.hash _ t n1 ga
        refine ⟨u, (law.hash W a s _).1 ?_⟩
        rw [(f s n).2.1, h1]; show Ask (W.hash (W.alias a t).args t) _ _; rw [(f t n1).2.1, h2]; rfl
      · obtain ⟨t, h1, n1⟩ := C.hash _ s n kb
        obtain ⟨u, h2, _⟩ := C.hash _ t n1 gb
        refine ⟨u, (law.hash W b s _).1 ?_⟩
        rw [(f s n).2.2, h1]; show Ask (W.hash (W.alias b t).args t) _ _; rw [(f t n1).2.2, h2, C.same _ _ e.1.2, C.same _ _ e.2]; rfl
  star W old H a s oa og ta := by
    obtain ⟨h1, i1⟩ := H.iter a s _ _ rfl
    obtain ⟨u1, h2⟩ := H.used _ _ _ i1
    have h3 := h1.trans h2
    obtain ⟨h4, _, a4, g4⟩ := H.alias W.aliasType { (⟨(W.alias a s).origin, (W.alias a s).args, none, false, W.hasVector (W.alias a s).origin (W.putIter (W.newIter a s).1 none (W.newIter a s).2)⟩ : Ga _) with starred := true } (W.putIter (W.newIter a s).1 none (W.newIter a s).2) _ _ rfl
    refine ⟨_, _, _, _, (law.iter W a s _).1 mk, (law.iternext W _ _ _).1 ((opt_some i1).2 ?_), a4, by rw [g4], by rw [g4], by rw [g4], _, (law.iternext W _ _ _).1 ((opt_none (H.stays _ _ _ _ u1).1).2 rfl)⟩
    rintro _ rfl
    rw [(h3 a oa).2.2.2.2.2.2]
    exact ⟨fun _ => mk, fun f => by rw [(h3 _ og).2.2.1, ta] at f; cases f⟩
end PyLean.CoreLibs.Gal
