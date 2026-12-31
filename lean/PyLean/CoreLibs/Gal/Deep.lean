import PyLean.CoreLibs.Gal.Fuel

/-! What an alias does for a program: the fields of a new one, the type variables in their order and each once, `list[T, int][str]`, `==` and hash(), `*alias`. -/

namespace PyLean.CoreLibs.Gal

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Wkr (opt_none opt_some)

variable {O E S : Type}

/-- x is there in t as in s: what the functions read of it is the same. Only the parameters of an alias can have been made: a tuple of pv x, its type variables. -/
structure Kept (W : World O E S) (there : O → S → Prop) (pv : O → List O) (x : O) (s t : S) : Prop where
  old : there x t
  type : W.isType x t = W.isType x s
  tuple : W.isTuple x t = W.isTuple x s
  list : W.isList x t = W.isList x s
  items : W.items x t = W.items x s
  alias : W.isAlias x t = W.isAlias x s
  origin : (W.alias x t).origin = (W.alias x s).origin
  args : (W.alias x t).args = (W.alias x s).args
  starred : (W.alias x t).starred = (W.alias x s).starred
  params : (W.alias x t).params = (W.alias x s).params ∨ ∃ p, (W.alias x t).params = some p ∧ there p t ∧ W.isTuple p t = true ∧ W.items p t = pv x
/-- All objects that are there in the state s are there in t as before. -/
def Later (W : World O E S) (old : O → S → Prop) (pv : O → List O) (s t : S) : Prop := ∀ x, old x s → Kept W old pv x s t
theorem Later.refl {W : World O E S} {old pv} {s : S} : Later W old pv s s := fun _ h => ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
theorem Later.trans {W : World O E S} {old pv} {s t u : S} (h : Later W old pv s t) (g : Later W old pv t u) : Later W old pv s u := fun x o => by
  have a := h x o; have b := g x a.old
  refine ⟨b.old, b.type.trans a.type, b.tuple.trans a.tuple, b.list.trans a.list, b.items.trans a.items, b.alias.trans a.alias, b.origin.trans a.origin, b.args.trans a.args, b.starred.trans a.starred, ?_⟩
  rcases b.params with f | f
  · rcases a.params with e | ⟨p, e, o', c, d⟩
    · exact .inl (f.trans e)
    · have k := g p o'; exact .inr ⟨p, f.trans e, k.old, k.tuple.trans c, k.items.trans d⟩
  · exact .inr f
/-- A new tuple, list, alias or iterator has the contents that it was made with and leaves the others as they are; so does writing the parameters of an alias. An iterator that is used is empty. -/
structure Heap (W : World O E S) (old : O → S → Prop) (pv : O → List O) : Prop where
  tuple : ∀ l s t s1, W.newTuple l s = (t, s1) → Later W old pv s s1 ∧ old t s1 ∧ W.isTuple t s1 = true ∧ W.items t s1 = l
  list : ∀ l s t s1, W.newList l s = (t, s1) → Later W old pv s s1 ∧ old t s1 ∧ W.isTuple t s1 = false ∧ W.isList t s1 = true ∧ W.items t s1 = l
  alias : ∀ k g s a s1, W.newAlias k g s = (a, s1) → Later W old pv s s1 ∧ old a s1 ∧ W.isAlias a s1 = true ∧ W.alias a s1 = g
  params : ∀ a p s, old a s → W.isAlias a s = true → old p s → W.isTuple p s = true → W.items p s = pv a → W.alias a (W.putParams a p s) = { W.alias a s with params := some p } ∧ Later W old pv s (W.putParams a p s)
  iter : ∀ a s i s1, W.newIter a s = (i, s1) → Later W old pv s s1 ∧ W.iter i s1 = some a
  used : ∀ i a s, W.iter i s = some a → W.iter i (W.putIter i none s) = none ∧ Later W old pv s (W.putIter i none s)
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
/-- P holds for each x of l with what stands beside it. -/
def Each {β : Type} (P : O → β → Prop) : List O → List β → Prop
  | [], [] => True
  | x :: l, v :: r => P x v ∧ Each P l r
  | _, _ => False
/-- The type variables of an argument, with repetitions, in the order in which they are read: a class has none, a type variable is one, another object has those of its `__parameters__`, for which it is asked in any later state and which can be made then; in a tuple or a list, up to n of them in one another, those of the items. The other questions for attributes change nothing. -/
def Vars (W : World O E S) (old : O → S → Prop) (pv : O → List O) (s0 : S) : Nat → O → List O → Prop
  | 0, _, _ => False
  | n + 1, x, v => old x s0 ∧ ((W.isType x s0 = true ∧ v = []) ∨ (W.isType x s0 = false ∧ ((∀ s, Later W old pv s0 s → W.hasAttr x "__typing_subst__" s = (.ok true, s)) ∧ v = [x] ∨ (∀ s, Later W old pv s0 s → W.hasAttr x "__typing_subst__" s = (.ok false, s)) ∧
      ((∀ s, Later W old pv s0 s → ∃ p s1, W.getOpt x "__parameters__" s = (.ok (some p), s1) ∧ Later W old pv s s1 ∧ W.isTuple p s1 = true ∧ W.items p s1 = v) ∨ (∀ s, Later W old pv s0 s → W.getOpt x "__parameters__" s = (.ok none, s)) ∧
        ((W.isTuple x s0 = false ∧ W.isList x s0 = false ∧ v = []) ∨ ((W.isTuple x s0 = true ∨ W.isList x s0 = true) ∧ (W.isList x s0 = true → ∀ s, Later W old pv s0 s → W.seq x s = (.ok (W.items x s0), s)) ∧ ∃ r, Each (Vars W old pv s0 n) (W.items x s0) r ∧ v = r.flatten))))))
theorem Each.imp {β : Type} {P Q : O → β → Prop} (h : ∀ x v, P x v → Q x v) : ∀ {l : List O} {r : List β}, Each P l r → Each Q l r
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨a, b⟩ => ⟨h _ _ a, b.imp h⟩
variable {W : World O E S} {old : O → S → Prop} {pv : O → List O}
theorem Vars.later {s t : S} (h : Later W old pv s t) : ∀ {n : Nat} {x : O} {v : List O}, Vars W old pv s n x v → Vars W old pv t n x v
  | 0, _, _, w => w
  | n + 1, x, v, ⟨o, w⟩ => by
    have k := h x o
    unfold Vars; rw [k.type, k.tuple, k.list, k.items]
    exact ⟨k.old, w.imp id fun ⟨a, w⟩ => ⟨a, w.imp (fun ⟨b, c⟩ => ⟨fun u g => b u (h.trans g), c⟩) fun ⟨b, w⟩ => ⟨fun u g => b u (h.trans g), w.imp (fun b u g => b u (h.trans g)) fun ⟨b, w⟩ => ⟨fun u g => b u (h.trans g), w.imp id fun ⟨b, c, r, e, f⟩ => ⟨b, fun l u g => c l u (h.trans g), r, e.imp fun _ _ w => w.later h, f⟩⟩⟩⟩⟩
theorem find_run (H : Heap W old pv) {s0 : S} {n : Nat} {R : O → S → Res E S O → Prop}
    (ih : ∀ x r s, Later W old pv s0 s → old x s0 → (W.isTuple x s0 = true ∨ W.isList x s0 = true) → (W.isList x s0 = true → ∀ s, Later W old pv s0 s → W.seq x s = (.ok (W.items x s0), s)) → Each (Vars W old pv s0 n) (W.items x s0) r → ∃ t s1, R x s (.ok t, s1) ∧ Later W old pv s s1 ∧ old t s1 ∧ W.isTuple t s1 = true ∧ W.items t s1 = fresh [] r.flatten) :
    ∀ (l : List O) (r : List (List O)) (acc : List O) (s : S), Later W old pv s0 s → Each (Vars W old pv s0 (n + 1)) l r → ∃ s1, Later W old pv s s1 ∧ ∀ {β : Type} (y : Res E S β) K, K (fresh acc r.flatten) s1 → FindAt W R l acc s y K
  | [], [], acc, s, _, _ => ⟨s, .refl, fun _ _ h => h⟩
  | [], _ :: _, _, _, _, e => e.elim
  | _ :: _, [], _, _, _, e => e.elim
  | x :: l, v :: r, acc, s, h, ⟨⟨o, c⟩, e⟩ => by
    have hx := h x o
    have go : ∀ s1, Later W old pv s s1 → ∃ s2, Later W old pv s s2 ∧ ∀ {β : Type} (y : Res E S β) K, K (fresh acc (v :: r).flatten) s2 → FindAt W R l (fresh acc v) s1 y K := fun s1 h1 => by
      obtain ⟨s2, h2, g⟩ := find_run H ih l r (fresh acc v) s1 (h.trans h1) e
      exact ⟨s2, h1.trans h2, fun y K k => g y K (by rw [← fresh_append]; exact k)⟩
    rcases c with ⟨t, rfl⟩ | ⟨t, c⟩
    · obtain ⟨s2, h2, g⟩ := go s .refl
      exact ⟨s2, h2, fun y K k => ⟨fun _ => g y K k, fun f => by rw [hx.type, t] at f; cases f⟩⟩
    · have nt : ¬W.isType x s = true := by rw [hx.type, t]; decide
      rcases c with ⟨a, rfl⟩ | ⟨a, c⟩
      · obtain ⟨s2, h2, g⟩ := go s .refl
        exact ⟨s2, h2, fun y K k => ⟨fun f => absurd f nt, fun _ => by rw [a s h]; exact ⟨fun _ => g y K k, nofun⟩⟩⟩
      · rcases c with b | ⟨b, c⟩
        · obtain ⟨p, s', e', h1, tp, ip⟩ := b s h
          obtain ⟨s2, h2, g⟩ := go s' h1
          refine ⟨s2, h2, fun y K k => ⟨fun f => absurd f nt, fun _ => ?_⟩⟩
          rw [a s h]; refine ⟨nofun, fun _ => ?_⟩; rw [e']
          refine ⟨fun f => (nomatch f.1), fun _ => (opt_some rfl).2 ⟨fun _ => ?_, fun f => ?_⟩⟩
          · rw [ip]; exact g y K k
          · rw [tp] at f; cases f
        · rcases c with ⟨ct, cl, rfl⟩ | ⟨c, sq, q, eq, rfl⟩
          · obtain ⟨s2, h2, g⟩ := go s .refl
            refine ⟨s2, h2, fun y K k => ⟨fun f => absurd f nt, fun _ => ?_⟩⟩
            rw [a s h]; refine ⟨nofun, fun _ => ?_⟩; rw [b s h]
            refine ⟨fun f => ?_, fun _ => (opt_none rfl).2 (g y K k)⟩
            rw [hx.tuple, hx.list, ct, cl] at f; rcases f.2 with f | f <;> cases f
          · obtain ⟨t', s1, g1, h1, _, tt, it⟩ := ih x q s h o c sq eq
            obtain ⟨s2, h2, g⟩ := go s1 h1
            refine ⟨s2, h2, fun y K k => ⟨fun f => absurd f nt, fun _ => ?_⟩⟩
            rw [a s h]; refine ⟨nofun, fun _ => ?_⟩; rw [b s h]
            refine ⟨fun _ => ⟨_, g1, fun _ => ?_, fun f => by rw [tt] at f; cases f⟩, fun f => absurd ⟨rfl, by rw [hx.tuple, hx.list]; exact c⟩ f⟩
            rw [it, fresh_twice]; exact g y K k
/-- _Py_make_parameters() of a tuple or a list whose items have the type variables r: a new tuple of them, each once, where it stands first -/
theorem make_run (H : Heap W old pv) {s0 : S} : ∀ (n d : Nat), (∀ k s, k < d + (n + 1) → W.enter k s = (.ok (), s)) → ∀ (x : O) (r : List (List O)) (s : S), Later W old pv s0 s → old x s0 → (W.isList x s0 = true → ∀ s, Later W old pv s0 s → W.seq x s = (.ok (W.items x s0), s)) →
    Each (Vars W old pv s0 n) (W.items x s0) r → ∃ t s1, Lv (MakeAt W) (n + 1) (d, x) s (.ok t, s1) ∧ Later W old pv s s1 ∧ old t s1 ∧ W.isTuple t s1 = true ∧ W.items t s1 = fresh [] r.flatten := by
  intro n; induction n with
  | zero =>
    intro d en x r s h o sq e
    have key : ∃ s1, Later W old pv s s1 ∧ ∀ {β : Type} (y : Res E S β) K, K (fresh [] r.flatten) s1 → FindAt W (fun t => Lv (MakeAt W) 0 (d + 1, t)) (W.items x s0) [] s y K := by
      cases hl : W.items x s0 with
      | nil => rw [hl] at e; cases r with
        | nil => exact ⟨s, .refl, fun _ _ k => k⟩
        | cons _ _ => exact e.elim
      | cons _ _ => rw [hl] at e; cases r with
        | nil => exact e.elim
        | cons _ _ => exact e.1.elim
    obtain ⟨s1, h1, g⟩ := key
    obtain ⟨h2, o2, t2, i2⟩ := H.tuple (fresh [] r.flatten) s1 _ _ rfl
    refine ⟨_, _, ?_, h1.trans h2, o2, t2, i2⟩
    show Ask (W.enter d s) _ _
    rw [en d s (by omega)]
    exact ⟨fun l => by rw [(h x o).list] at l; rw [sq l s h]; exact g _ _ mk, fun _ => by rw [(h x o).items]; exact g _ _ mk⟩
  | succ n ih =>
    intro d en x r s h o sq e
    obtain ⟨s1, h1, g⟩ := find_run H (R := fun t => Lv (MakeAt W) (n + 1) (d + 1, t)) (fun x r s h o _ sq e => ih (d + 1) (fun k s l => en k s (by omega)) x r s h o sq e) (W.items x s0) r [] s h e
    obtain ⟨h2, o2, t2, i2⟩ := H.tuple (fresh [] r.flatten) s1 _ _ rfl
    refine ⟨_, _, ?_, h1.trans h2, o2, t2, i2⟩
    show Ask (W.enter d s) _ _
    rw [en d s (by omega)]
    exact ⟨fun l => by rw [(h x o).list] at l; rw [sq l s h]; exact g _ _ mk, fun _ => by rw [(h x o).items]; exact g _ _ mk⟩

/-! ### Values for the type variables -/
/-- As many objects as descriptions; each is as it is described in the state s and in all later ones. -/
def Fit (W : World O E S) (old : O → S → Prop) (pv : O → List O) (s : S) : List (O → S → Prop) → List O → Prop
  | [], [] => True
  | P :: q, r :: l => (∀ t, Later W old pv s t → P r t) ∧ Fit W old pv s q l
  | _, _ => False
/-- This very object -/
def This (v : O) : O → S → Prop := fun r _ => r = v
/-- A tuple, or a list, of objects that are described -/
def Box (W : World O E S) (old : O → S → Prop) (pv : O → List O) (tup : Bool) (q : List (O → S → Prop)) : O → S → Prop := fun r s => W.isTuple r s = tup ∧ (tup = false → W.isList r s = true) ∧ Fit W old pv s q (W.items r s)
/-- What a given argument counts for: a class for itself; `*tuple[...]`, or another object whose `__typing_unpacked_tuple_args__` is a tuple, for the items of this tuple, unless it ends with `...`; anything else for itself. -/
def Splits (W : World O E S) (s : S) (v : O) (l : List O) : Prop := W.isType v s = true ∧ l = [v] ∨ W.isType v s = false ∧ ∃ r : Option O,
  (W.isAlias v s = true ∧ (W.alias v s).starred = true ∧ (W.alias v s).origin = W.tupleType → r = some (W.alias v s).args) ∧
  (¬(W.isAlias v s = true ∧ (W.alias v s).starred = true ∧ (W.alias v s).origin = W.tupleType) → W.getOpt v "__typing_unpacked_tuple_args__" s = (.ok r, s) ∧ r ≠ some W.none ∨ W.getOpt v "__typing_unpacked_tuple_args__" s = (.ok (some W.none), s) ∧ r = none) ∧
  ((∃ p, r = some p ∧ W.isTuple p s = true ∧ (W.items p s).getLast? ≠ some W.ellipsis ∧ W.seq p s = (.ok l, s)) ∨ (∀ p, r = some p → ¬(W.isTuple p s = true ∧ (W.items p s).getLast? ≠ some W.ellipsis)) ∧ l = [v])
/-- The parameter p makes of a tuple of arguments V one of the arguments V': the same without a `__typing_prepare_subst__`, else the answer of this. -/
def Step (W : World O E S) (old : O → S → Prop) (pv : O → List O) (s0 : S) (self p : O) (V V' : List (O → S → Prop)) : Prop := ∀ s, Later W old pv s0 s →
  (W.getOpt p "__typing_prepare_subst__" s = (.ok none, s) ∨ W.getOpt p "__typing_prepare_subst__" s = (.ok (some W.none), s)) ∧ V' = V ∨
  ∃ f, f ≠ W.none ∧ W.getOpt p "__typing_prepare_subst__" s = (.ok (some f), s) ∧ ∀ t, old t s → W.isTuple t s = true → Fit W old pv s V (W.items t s) →
    ∃ r s1, W.call f [self, t] s = (.ok r, s1) ∧ Later W old pv s s1 ∧ old r s1 ∧ W.isTuple r s1 = true ∧ Fit W old pv s1 V' (W.items r s1)
def Steps (W : World O E S) (old : O → S → Prop) (pv : O → List O) (s0 : S) (self : O) : List O → List (O → S → Prop) → List (O → S → Prop) → Prop
  | [], V, V' => V' = V
  | p :: ps, V, V' => ∃ U, Step W old pv s0 self p V U ∧ Steps W old pv s0 self ps U V'
/-- The arguments V are the values V' of the parameters ps, one for each: what each counts for, and then what each parameter makes of all of them. -/
def Values (W : World O E S) (old : O → S → Prop) (pv : O → List O) (s0 : S) (self : O) (ps : List O) (V V' : List (O → S → Prop)) : Prop :=
  ∃ U, (∀ s, Later W old pv s0 s → ∀ vs, Fit W old pv s V vs → ∃ ls, Each (Splits W s) vs ls ∧ Fit W old pv s U ls.flatten) ∧ Steps W old pv s0 self ps U V'
/-- What x, no class, tuple or list, gives for the values vs of the parameters ps, begun in s: the answer of its `__typing_subst__` to its value; itself without type variables; else the answer of x[values of its own type variables]. -/
def Gets (W : World O E S) (ps vs : List O) (x : O) (s : S) (r : O) (s' : S) : Prop :=
  (∃ f v s1, W.getOpt x "__typing_subst__" s = (.ok (some f), s1) ∧ bound ps vs x = some v ∧ W.call f [v] s1 = (.ok r, s')) ∨
  (∃ s1, W.getOpt x "__typing_subst__" s = (.ok none, s1) ∧ (W.getOpt x "__parameters__" s1 = (.ok none, s') ∧ r = x ∨ (∃ p, W.getOpt x "__parameters__" s1 = (.ok (some p), s') ∧ W.items p s' = [] ∧ r = x) ∨
    ∃ p s2 t s3, W.getOpt x "__parameters__" s1 = (.ok (some p), s2) ∧ W.isTuple p s2 = true ∧ W.items p s2 ≠ [] ∧ W.newTuple (picked W ps vs s2 (W.items p s2)) s2 = (t, s3) ∧ W.getItem x t s3 = (.ok r, s')))
/-- What the argument x becomes with the values V of the parameters ps, as a list of descriptions: a class stays; a tuple or a list, up to n of them in one another, is a new one of what its items become, with the values that V are as arguments; another object is what Gets says, but all items of this tuple for one with a true `__typing_is_unpacked_typevartuple__`. -/
def Becomes (W : World O E S) (old : O → S → Prop) (pv : O → List O) (s0 : S) (self : O) (ps : List O) : Nat → List (O → S → Prop) → O → List (O → S → Prop) → Prop
  | 0, _, _, _ => False
  | n + 1, V, x, q => old x s0 ∧ (W.isType x s0 = true ∧ q = [This x] ∨ W.isType x s0 = false ∧
      ((W.isTuple x s0 = true ∨ W.isList x s0 = true) ∧ (W.isList x s0 = true → ∀ s, Later W old pv s0 s → W.seq x s = (.ok (W.items x s0), s)) ∧
          (∃ V' qs, Values W old pv s0 self ps V V' ∧ V'.length = ps.length ∧ Each (Becomes W old pv s0 self ps n V') (W.items x s0) qs ∧ q = [Box W old pv (W.isTuple x s0) qs.flatten]) ∨
        W.isTuple x s0 = false ∧ W.isList x s0 = false ∧ ∃ u : Bool, ∀ s, Later W old pv s0 s → ∀ vs, Fit W old pv s V vs →
          (W.getOpt x "__typing_is_unpacked_typevartuple__" s = (.ok none, s) ∧ u = false ∨ ∃ b, W.getOpt x "__typing_is_unpacked_typevartuple__" s = (.ok (some b), s) ∧ W.isTrue b s = (.ok u, s)) ∧
          ∃ r s1, Gets W ps vs x s r s1 ∧ Later W old pv s s1 ∧ (u = false → Fit W old pv s1 q [r]) ∧ (u = true → W.isTuple r s1 = true ∧ Fit W old pv s1 q (W.items r s1))))
theorem Fit.later {s t : S} (h : Later W old pv s t) : ∀ {q : List (O → S → Prop)} {l : List O}, Fit W old pv s q l → Fit W old pv t q l
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨a, b⟩ => ⟨fun u g => a u (h.trans g), b.later h⟩
theorem Fit.app {s : S} : ∀ {q : List (O → S → Prop)} {l : List O} {q' : List (O → S → Prop)} {l' : List O}, Fit W old pv s q l → Fit W old pv s q' l' → Fit W old pv s (q ++ q') (l ++ l')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨a, b⟩, h => ⟨a, b.app h⟩
theorem Fit.len {s : S} : ∀ {q : List (O → S → Prop)} {l : List O}, Fit W old pv s q l → l.length = q.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, b⟩ => congrArg (· + 1) b.len
theorem Fit.this {s : S} : ∀ l : List O, Fit W old pv s (l.map This) l
  | [] => trivial
  | _ :: l => ⟨fun _ _ => rfl, Fit.this l⟩
theorem Steps.later {s t : S} (h : Later W old pv s t) {self : O} : ∀ {ps : List O} {V V'}, Steps W old pv s self ps V V' → Steps W old pv t self ps V V'
  | [], _, _, w => w
  | _ :: _, _, _, ⟨U, a, b⟩ => ⟨U, fun u g => a u (h.trans g), b.later h⟩
theorem Values.later {s t : S} (h : Later W old pv s t) {self : O} {ps : List O} {V V'} : Values W old pv s self ps V V' → Values W old pv t self ps V V' := fun ⟨U, a, b⟩ => ⟨U, fun u g => a u (h.trans g), b.later h⟩
theorem Becomes.later {s t : S} (h : Later W old pv s t) {self : O} {ps : List O} : ∀ {n : Nat} {V x q}, Becomes W old pv s self ps n V x q → Becomes W old pv t self ps n V x q
  | 0, _, _, _, w => w
  | n + 1, V, x, q, ⟨o, w⟩ => by
    have k := h x o
    unfold Becomes; rw [k.type, k.tuple, k.list, k.items]
    exact ⟨k.old, w.imp id fun ⟨nt, w⟩ => ⟨nt, w.imp (fun ⟨g, sq, V', qs, v, l, e, eq⟩ => ⟨g, fun l u k => sq l u (h.trans k), V', qs, v.later h, l, e.imp fun _ _ w => w.later h, eq⟩) fun ⟨g, g', b, w⟩ => ⟨g, g', b, fun u k => w u (h.trans k)⟩⟩⟩
theorem flat_run {s : S} {β : Type} {y : Res E S β} {K : List O → S → Prop} : ∀ (l : List O) (ls : List (List O)) (acc : List O), Each (Splits W s) l ls → K (acc ++ ls.flatten) s → FlatAt W l acc s y K
  | [], [], acc, _, k => by rw [show acc ++ ([] : List (List O)).flatten = acc from List.append_nil _] at k; exact k
  | v :: l, m :: ls, acc, ⟨w, e⟩, k => by
    have ih : FlatAt W l (acc ++ m) s y K := flat_run l ls _ e (by rw [List.append_assoc]; exact k)
    rcases w with ⟨c, rfl⟩ | ⟨c, r, a, b, d⟩
    · exact ⟨fun _ => ih, fun f => by rw [c] at f; cases f⟩
    · refine ⟨fun f => by rw [c] at f; (cases f), fun _ => ?_⟩
      have fin : Opt r (FlatAt W l (acc ++ [v]) s y K) fun r => (W.isTuple r s = true ∧ (W.items r s).getLast? ≠ some W.ellipsis → Ask (W.seq r s) y fun m s => FlatAt W l (acc ++ m) s y K) ∧ (¬(W.isTuple r s = true ∧ (W.items r s).getLast? ≠ some W.ellipsis) → FlatAt W l (acc ++ [v]) s y K) := by
        rcases d with ⟨p, rfl, t, n, q⟩ | ⟨n, rfl⟩
        · exact (opt_some rfl).2 ⟨fun _ => by rw [q]; exact ih, fun f => absurd ⟨t, n⟩ f⟩
        · cases r with
          | none => exact (opt_none rfl).2 ih
          | some p => exact (opt_some rfl).2 ⟨fun f => absurd f (n p rfl), fun _ => ih⟩
      refine ⟨fun g => ?_, fun g => ?_⟩
      · rw [a g] at fin; exact fin
      · rcases b g with ⟨e, n⟩ | ⟨e, z⟩ <;> rw [e]
        · cases r with
          | none => exact (opt_none rfl).2 fin
          | some p => exact (opt_some rfl).2 ⟨fun f => absurd (congrArg some f) n, fun _ => fin⟩
        · rw [z] at fin; exact (opt_some rfl).2 ⟨fun _ => fin, fun n => absurd rfl n⟩
theorem prep_run {s0 : S} {self : O} : ∀ (ps : List O) (V V' : List (O → S → Prop)) (i : O) (s : S), Later W old pv s0 s → old i s → W.isTuple i s = true → Fit W old pv s V (W.items i s) → Steps W old pv s0 self ps V V' →
    ∃ i' s', Later W old pv s s' ∧ old i' s' ∧ W.isTuple i' s' = true ∧ Fit W old pv s' V' (W.items i' s') ∧ ∀ {β : Type} (y : Res E S β) K, K i' s' → PrepAt W self ps i s y K
  | [], V, _, i, s, _, o, t, f, rfl => ⟨i, s, .refl, o, t, f, fun _ _ k => k⟩
  | p :: ps, V, V', i, s, h, o, t, f, ⟨U, a, b⟩ => by
    rcases a s h with ⟨g, rfl⟩ | ⟨g, n, e, c⟩
    · obtain ⟨i', s', h', o', t', f', k⟩ := prep_run ps _ V' i s h o t f b
      refine ⟨i', s', h', o', t', f', fun y K q => ?_⟩
      show Ask _ _ _
      rcases g with g | g <;> rw [g]
      · exact (opt_none rfl).2 (k y K q)
      · exact (opt_some rfl).2 ⟨fun _ => k y K q, fun n => absurd rfl n⟩
    · obtain ⟨r, s1, e1, h1, o1, t1, f1⟩ := c i o t f
      obtain ⟨i', s', h', o', t', f', k⟩ := prep_run ps U V' r s1 (h.trans h1) o1 t1 f1 b
      refine ⟨i', s', h1.trans h', o', t', f', fun y K q => ?_⟩
      show Ask _ _ _
      rw [e]; exact (opt_some rfl).2 ⟨fun z => absurd z n, fun _ => ⟨fun _ => by rw [e1]; exact k y K q, fun f => by rw [t] at f; cases f⟩⟩
theorem gets_run {ps vs : List O} {x r : O} {s s' : S} (g : Gets W ps vs x s r s') {β : Type} {y : Res E S β} {K : O → S → Prop} (k : K r s') : ValueAt W ps vs x s y K := by
  show Ask _ _ _
  rcases g with ⟨f, v, s1, a, b, c⟩ | ⟨s1, a, c⟩
  · rw [a]; refine (opt_some rfl).2 ((opt_some b).2 ?_); rw [c]; exact k
  · rw [a]; refine (opt_none rfl).2 ?_; show Ask _ _ _
    rcases c with ⟨c, rfl⟩ | ⟨p, c, e, rfl⟩ | ⟨p, s2, t, s3, c, tp, ne, mk', gi⟩
    · rw [c]; exact (opt_none rfl).2 k
    · rw [c]; exact (opt_some rfl).2 ⟨fun f => absurd e f.2, fun _ => k⟩
    · rw [c]; refine (opt_some rfl).2 ⟨fun _ t' s' e => ?_, fun f => absurd ⟨tp, ne⟩ f⟩
      rw [mk'] at e; cases e; rw [gi]; exact k
theorem repl_run (H : Heap W old pv) {self : O} {ps : List O} {s0 : S} {n : Nat} {R : O → S → Res E S O → Prop} {V : List (O → S → Prop)} {vs : List O}
    (ih : ∀ m, n = m + 1 → ∀ x V' qs s, Later W old pv s0 s → Fit W old pv s V vs → old x s0 → (W.isList x s0 = true → ∀ s, Later W old pv s0 s → W.seq x s = (.ok (W.items x s0), s)) → Values W old pv s0 self ps V V' → V'.length = ps.length →
      Each (Becomes W old pv s0 self ps m V') (W.items x s0) qs → ∃ t s1, R x s (.ok t, s1) ∧ Later W old pv s s1 ∧ old t s1 ∧ W.isTuple t s1 = true ∧ Fit W old pv s1 qs.flatten (W.items t s1)) :
    ∀ (l : List O) (qs : List (List (O → S → Prop))) (acc : List O) (s : S), Later W old pv s0 s → Fit W old pv s V vs → Each (Becomes W old pv s0 self ps n V) l qs → ∃ rs s1, Later W old pv s s1 ∧ Fit W old pv s1 qs.flatten rs ∧ ∀ {β : Type} (y : Res E S β) K, K (acc ++ rs) s1 → ReplAt W R ps vs l acc s y K
  | [], [], acc, s, _, _, _ => ⟨[], s, .refl, trivial, fun _ _ k => by rw [List.append_nil] at k; exact k⟩
  | x :: l, q :: qs, acc, s, h, fv, ⟨b, e⟩ => by
    have go : ∀ rs s1, Later W old pv s s1 → Fit W old pv s1 q rs → ∃ rs' s2, Later W old pv s s2 ∧ Fit W old pv s2 (q :: qs).flatten rs' ∧ ∀ {β : Type} (y : Res E S β) K, K (acc ++ rs') s2 → ReplAt W R ps vs l (acc ++ rs) s1 y K := fun rs s1 h1 f => by
      obtain ⟨rs', s2, h2, f2, g⟩ := repl_run H ih l qs (acc ++ rs) s1 (h.trans h1) (fv.later h1) e
      exact ⟨rs ++ rs', s2, h1.trans h2, (f.later h2).app f2, fun y K k => g y K (by rw [List.append_assoc]; exact k)⟩
    match n, b, ih with
    | m + 1, ⟨o, c⟩, ih =>
      have kx := h x o
      rcases c with ⟨c, rfl⟩ | ⟨c, d⟩
      · obtain ⟨rs', s2, h2, f2, g⟩ := go [x] s .refl ⟨fun _ _ => rfl, trivial⟩
        exact ⟨rs', s2, h2, f2, fun y K k => ⟨fun _ => g y K k, fun f => by rw [kx.type, c] at f; cases f⟩⟩
      · have nt : ¬W.isType x s = true := by rw [kx.type, c]; decide
        rcases d with ⟨ct, sq, V', qs', va, len, e', rfl⟩ | ⟨ct, cl, u, d⟩
        · obtain ⟨t, s1, r1, h1, o1, t1, f1⟩ := ih m rfl x V' qs' s h fv o sq va len e'
          have kx1 := h1 x kx.old
          have ct' : W.isTuple x s = true ∨ W.isList x s = true := by rw [kx.tuple, kx.list]; exact ct
          cases tx : W.isTuple x s0
          · obtain ⟨h2, o2, n2, l2, i2⟩ := H.list (W.items t s1) s1 _ _ rfl
            obtain ⟨rs', s3, h3, f3, g⟩ := go [(W.newList (W.items t s1) s1).1] _ (h1.trans h2) ⟨fun u k => by rw [tx]; exact ⟨(k _ o2).tuple.trans n2, fun _ => (k _ o2).list.trans l2, by rw [(k _ o2).items, i2]; exact f1.later (h2.trans k)⟩, trivial⟩
            rw [tx] at f3
            refine ⟨rs', s3, h3, f3, fun y K k => ⟨fun f => absurd f nt, fun _ => ⟨fun _ => ⟨_, r1, fun f => ?_, fun _ => mk2 (g y K k)⟩, fun f => absurd ct' f⟩⟩⟩
            rw [kx1.tuple, kx.tuple, tx] at f; cases f
          · obtain ⟨rs', s3, h3, f3, g⟩ := go [t] _ h1 ⟨fun u k => by rw [tx]; exact ⟨(k _ o1).tuple.trans t1, nofun, by rw [(k _ o1).items]; exact f1.later k⟩, trivial⟩
            rw [tx] at f3
            refine ⟨rs', s3, h3, f3, fun y K k => ⟨fun f => absurd f nt, fun _ => ⟨fun _ => ⟨_, r1, fun _ => g y K k, fun f => ?_⟩, fun f => absurd ct' f⟩⟩⟩
            rw [kx1.tuple, kx.tuple, tx] at f; cases f
        · obtain ⟨fl, r, s1, gt, h1, f0, f1⟩ := d s h vs fv
          have key : ∃ rs' s2, Later W old pv s s2 ∧ Fit W old pv s2 (q :: qs).flatten rs' ∧ ∀ {β : Type} (y : Res E S β) K, K (acc ++ rs') s2 → ((u = false → ReplAt W R ps vs l (acc ++ [r]) s1 y K) ∧ (u = true →
              (W.isTuple r s1 = false → y = (.error (.new "TypeError" s!"expected __typing_subst__ of {W.tname x s1} objects to return a tuple, not {W.tname r s1}"), s1)) ∧ (W.isTuple r s1 = true → ReplAt W R ps vs l (acc ++ W.items r s1) s1 y K))) := by
            cases u
            · obtain ⟨rs', s2, h2, f2, g⟩ := go [r] s1 h1 (f0 rfl)
              exact ⟨rs', s2, h2, f2, fun y K k => ⟨fun _ => g y K k, nofun⟩⟩
            · obtain ⟨t1, f1⟩ := f1 rfl
              obtain ⟨rs', s2, h2, f2, g⟩ := go _ s1 h1 f1
              exact ⟨rs', s2, h2, f2, fun y K k => ⟨nofun, fun _ => ⟨fun f => by rw [t1] at f; (cases f), fun _ => g y K k⟩⟩⟩
          obtain ⟨rs', s2, h2, f2, g⟩ := key
          refine ⟨rs', s2, h2, f2, fun y K k => ⟨fun f => absurd f nt, fun _ => ⟨fun f => by rw [kx.tuple, kx.list, ct, cl] at f; (rcases f with f | f <;> cases f), fun _ => ⟨fun f => absurd f nt, fun _ => ?_⟩⟩⟩⟩
          rcases fl with ⟨fl, rfl⟩ | ⟨b, fl, tr⟩ <;> rw [fl]
          · exact (opt_none rfl).2 (gets_run gt (g y K k))
          · refine (opt_some rfl).2 ?_; rw [tr]; exact gets_run gt (g y K k)
/-- What was given, as a list: a tuple is the arguments, anything else is the only one. -/
def given (W : World O E S) (i : O) (s : S) : List O := if W.isTuple i s = true then W.items i s else [i]
theorem given_tup {i : O} {s : S} (h : W.isTuple i s = true) : given W i s = W.items i s := ite_eq_left h
theorem given_run {i : O} {s : S} {P : List O → Prop} (h : P (given W i s)) : GivenAt W i s P := given_eq.2 h
/-- The first part: the values of the parameters, from what is given in i -/
theorem values_run (H : Heap W old pv) {s0 s : S} (h : Later W old pv s0 s) {self i : O} {ps : List O} {V V' : List (O → S → Prop)} (f : Fit W old pv s V (given W i s)) (va : Values W old pv s0 self ps V V') :
    ∃ i' s', Later W old pv s s' ∧ old i' s' ∧ W.isTuple i' s' = true ∧ Fit W old pv s' V' (W.items i' s') ∧ ∀ {β : Type} (y : Res E S β) (K : List O → O → S → Prop), K (W.items i' s') i' s' → UnpackAt W i s y fun i s => PrepAt W self ps i s y fun i s => GivenAt W i s fun vs => K vs i s := by
  obtain ⟨U, a, b⟩ := va
  obtain ⟨ls, sp, f1⟩ := a s h _ f
  obtain ⟨h1, o1, t1, i1⟩ := H.tuple ls.flatten s _ _ rfl
  obtain ⟨i', s', h', o', t', f', k⟩ := prep_run ps U V' _ _ (h.trans h1) o1 t1 (by rw [i1]; exact f1.later h1) b
  refine ⟨i', s', h1.trans h', o', t', f', fun y K q => given_run (P := fun l => FlatAt W l [] s _ _) (flat_run _ ls [] sp (mk2 (k y _ (given_run ?_))))⟩
  rw [given_tup t']; exact q
/-- The arguments args of an alias, with the values given in i for its parameters: a new tuple of what each one becomes -/
theorem subs_run (H : Heap W old pv) {self p : O} (n : Nat) (args i : O) (s : S) (V V' : List (O → S → Prop)) (qs : List (List (O → S → Prop))) (op' : old p s) (ne : W.items p s ≠ []) (oa : old args s) (sq : W.isList args s = true → ∀ t, Later W old pv s t → W.seq args t = (.ok (W.items args s), t))
    (f : Fit W old pv s V (given W i s)) (va : Values W old pv s self (W.items p s) V V') (len : V'.length = (W.items p s).length) (bc : Each (Becomes W old pv s self (W.items p s) n V') (W.items args s) qs) :
    ∃ t s1, Lv (SubsAt W self p) (n + 1) (args, i) s (.ok t, s1) ∧ Later W old pv s s1 ∧ old t s1 ∧ W.isTuple t s1 = true ∧ Fit W old pv s1 qs.flatten (W.items t s1) := by
  obtain ⟨i', s', h1, o1, t1, f1, k⟩ := values_run H .refl f va
  have hl := f1.len
  have ka := h1 args oa; have kp := h1 p op'
  obtain ⟨rs, s2, h2, f2, g⟩ := repl_run H (self := self) (ps := W.items p s') (n := n) (V := V') (R := fun x => Lv (SubsAt W self p) n (x, i')) (vs := W.items i' s') (fun m e x V2 qs s2 h2 fv ox sq2 va2 len2 bc2 => by
    subst e
    have kp2 := h2 p kp.old; have kx := h2 x ox; have ki := h2 i' o1
    rw [← kp2.items] at va2 len2 bc2; rw [← kx.items] at bc2
    exact subs_run H m x i' s2 V' V2 qs kp2.old (by rw [kp2.items, kp.items]; exact ne) kx.old (fun l t h => by rw [kx.items]; exact sq2 (by rw [← kx.list]; exact l) t (h2.trans h)) (by rw [given_tup (ki.tuple.trans t1), ki.items]; exact fv) (va2.later h2) len2 (bc2.imp fun _ _ w => w.later h2))
    (W.items args s') qs [] s' .refl f1 (by rw [ka.items, kp.items]; exact bc.imp fun _ _ w => w.later h1)
  obtain ⟨h3, o3, t3, i3⟩ := H.tuple rs s2 _ _ rfl
  refine ⟨_, _, ⟨fun e => absurd e ne, fun _ => ?_⟩, h1.trans (h2.trans h3), o3, t3, by rw [i3]; exact f2.later h3⟩
  rw [kp.items] at g
  refine k _ (fun vs i s => _) ⟨fun f => absurd f (by omega), fun f => absurd f (by omega), fun _ => ⟨fun l => ?_, fun _ => g _ _ mk⟩⟩
  rw [ka.list] at l; rw [sq l _ h1]; rw [ka.items] at g; exact g _ _ mk
termination_by n
/-- Another number of values than parameters is a TypeError with the repr() of the alias and both numbers. -/
theorem count_run (H : Heap W old pv) {s : S} {self args p i : O} {txt : String} {V V' : List (O → S → Prop)} (ne : W.items p s ≠ []) (f : Fit W old pv s V (given W i s)) (va : Values W old pv s self (W.items p s) V V') (len : V'.length ≠ (W.items p s).length)
    (rp : ∀ s1, Later W old pv s s1 → W.repr self s1 = (.ok txt, s1)) : ∃ s1, Rec (SubsAt W self p) (args, i) s (.error (.new "TypeError" s!"Too {if (W.items p s).length < V'.length then "many" else "few"} arguments for {txt}; actual {V'.length}, expected {(W.items p s).length}"), s1) := by
  obtain ⟨i', s', h1, o1, t1, f1, k⟩ := values_run H .refl f va
  have hl := f1.len
  refine ⟨s', 1, fun f => absurd f ne, fun _ => k _ (fun vs i s => _) ?_⟩
  rw [rp _ h1, hl]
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
/-- An alias with this origin and star and a tuple of arguments that are described so -/
def Alias (W : World O E S) (old : O → S → Prop) (pv : O → List O) (o : O) (star : Bool) (q : List (O → S → Prop)) (x : O) (s : S) : Prop := old x s ∧ W.isAlias x s = true ∧ (W.alias x s).origin = o ∧ (W.alias x s).starred = star ∧
  old (W.alias x s).args s ∧ W.isTuple (W.alias x s).args s = true ∧ Fit W old pv s q (W.items (W.alias x s).args s)
/-- The parameters of a are made, a tuple of pv a, or they are not made yet and pv a are the type variables of the arguments, each once, where it stands first; tuples and lists stand up to n in one another there. -/
def Ready [DecidableEq O] (W : World O E S) (old : O → S → Prop) (pv : O → List O) (n : Nat) (a : O) (s : S) : Prop := (∃ p, (W.alias a s).params = some p ∧ old p s ∧ W.isTuple p s = true ∧ W.items p s = pv a) ∨
  W.isAlias a s = true ∧ (W.alias a s).params = none ∧ old (W.alias a s).args s ∧ (W.isList (W.alias a s).args s = true → ∀ t, Later W old pv s t → W.seq (W.alias a s).args t = (.ok (W.items (W.alias a s).args s), t)) ∧ (∀ k s, k < n + 1 → W.enter k s = (.ok (), s)) ∧
    ∃ r, Each (Vars W old pv s n) (W.items (W.alias a s).args s) r ∧ pv a = fresh [] r.flatten
theorem params_run [DecidableEq O] {W : World O E S} {old : O → S → Prop} {pv : O → List O} (H : Heap W old pv) (n : Nat) (a : O) (s : S) (oa : old a s) (rd : Ready W old pv n a s) : ∃ p s1, Later W old pv s s1 ∧ old p s1 ∧ W.isTuple p s1 = true ∧ W.items p s1 = pv a ∧ (W.alias a s1).params = some p ∧
    (∀ {β : Type} (y : Res E S β) K, K p s1 → ParamsAt W a s y K) ∧ ∀ N, n < N → (paramsHeld_ W a).run N s = some (.ok p, s1) := by
  rcases rd with ⟨p, e, o, t, i⟩ | ⟨ia, np, og, sq, en, r, ea, e⟩
  · refine ⟨p, s, .refl, o, t, i, e, fun y K k => (opt_some e).2 k, fun N _ => ?_⟩
    unfold paramsHeld_ withS; dsimp only; rw [e]; rfl
  · obtain ⟨t, s1, g, h1, o1, t1, i1⟩ := make_run H n 0 (fun k s l => en k s (by omega)) _ r s .refl og (fun l t h => sq l t h) ea
    have ka := h1 a oa
    obtain ⟨e2, h2⟩ := H.params a t s1 ka.old (ka.alias.trans ia) o1 t1 (i1.trans e.symm)
    have kt := h2 t o1
    refine ⟨t, _, h1.trans h2, kt.old, kt.tuple.trans t1, kt.items.trans (i1.trans e.symm), by rw [e2], fun y K k => (opt_none np).2 ⟨_, ⟨_, g⟩, k⟩, fun N l => ?_⟩
    have g' : (makeParams_ W 0 (W.alias a s).args).run N s = some (.ok t, s1) := lv_run makeBody_iff make_flat g l
    unfold paramsHeld_ withS; dsimp only; rw [np]
    show bindR ((makeParams_ W 0 (W.alias a s).args).run N s) _ = _; rw [g']; rfl
theorem Alias.later [DecidableEq O] {W : World O E S} {old : O → S → Prop} {pv : O → List O} {o star q x} {s t : S} (h : Later W old pv s t) (a : Alias W old pv o star q x s) : Alias W old pv o star q x t := by
  obtain ⟨a, b, c, d, e, f, g⟩ := a
  have k := h x a; have l := h _ e
  exact ⟨k.old, k.alias.trans b, k.origin.trans c, k.starred.trans d, by rw [k.args]; exact l.old, by rw [k.args]; exact l.tuple.trans f, by rw [k.args, l.items]; exact g.later h⟩
theorem Ready.later [DecidableEq O] {W : World O E S} {old : O → S → Prop} {pv : O → List O} {n : Nat} {a : O} {s t : S} (h : Later W old pv s t) (oa : old a s) (r : Ready W old pv n a s) : Ready W old pv n a t := by
  have k := h a oa
  rcases r with ⟨p, e, o, c, i⟩ | ⟨ia, np, og, sq, en, r, ea, e⟩
  · rcases k.params with f | f
    · have l := h p o; exact .inl ⟨p, f.trans e, l.old, l.tuple.trans c, l.items.trans i⟩
    · exact .inl f
  · rcases k.params with f | f
    · have l := h _ og
      refine .inr ⟨k.alias.trans ia, f.trans np, by rw [k.args]; exact l.old, ?_, en, r, ?_, e⟩
      · rw [k.args, l.list, l.items]; exact fun c u g => sq c u (h.trans g)
      · rw [k.args, l.items]; exact ea.imp fun _ _ w => w.later h
    · exact .inl f
theorem Fit.take {W : World O E S} {old : O → S → Prop} {pv : O → List O} {s : S} : ∀ (n : Nat) {q : List (O → S → Prop)} {l : List O}, Fit W old pv s q l → Fit W old pv s (q.take n) (l.take n)
  | 0, _, _, _ => trivial
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, ⟨a, b⟩ => ⟨a, Fit.take n b⟩
theorem Fit.drop {W : World O E S} {old : O → S → Prop} {pv : O → List O} {s : S} : ∀ (n : Nat) {q : List (O → S → Prop)} {l : List O}, Fit W old pv s q l → Fit W old pv s (q.drop n) (l.drop n)
  | 0, _, _, f => f
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, ⟨_, b⟩ => Fit.drop n b
/-- The value of a parameter is as it is described. -/
theorem Fit.bound [DecidableEq O] {W : World O E S} {old : O → S → Prop} {pv : O → List O} {s : S} {x : O} {Q} : ∀ {ps : List O} {V : List (O → S → Prop)} {vs : List O}, Fit W old pv s V vs → Gal.bound ps V x = some Q → ∃ v, Gal.bound ps vs x = some v ∧ v ∈ vs ∧ ∀ t, Later W old pv s t → Q v t
  | [], _, _, _, e => by simp [Gal.bound] at e
  | _ :: _, [], [], _, e => by simp [Gal.bound] at e
  | p :: ps, P :: V, v :: vs, ⟨a, b⟩, e => by
    unfold Gal.bound at e ⊢
    by_cases c : p = x
    · rw [ite_eq_left c] at e ⊢; cases e; exact ⟨v, rfl, List.mem_cons_self, a⟩
    · rw [ite_eq_right c] at e ⊢; obtain ⟨v, a, b, c⟩ := b.bound e; exact ⟨v, a, List.mem_cons_of_mem _ b, c⟩
/-- The good case of a[i], with the number of steps -/
theorem getitem_run [DecidableEq O] {W : World O E S} {old : O → S → Prop} {pv : O → List O} (H : Heap W old pv) (n m : Nat) (a i : O) (s : S) (oa : old a s) (oi : old i s) (rd : Ready W old pv n a s) (og : old (W.alias a s).args s) (sq : W.isList (W.alias a s).args s = true → ∀ t, Later W old pv s t → W.seq (W.alias a s).args t = (.ok (W.items (W.alias a s).args s), t))
    (ne : pv a ≠ []) {V V' : List (O → S → Prop)} (fi : Fit W old pv s V (given W i s)) (va : Values W old pv s a (pv a) V V') (len : V'.length = (pv a).length) {qs} (bc : Each (Becomes W old pv s a (pv a) m V') (W.items (W.alias a s).args s) qs) :
    ∃ x s1, (∀ N, n < N → m < N → (getitem_ W a i).run N s = some (.ok x, s1)) ∧ Later W old pv s s1 ∧ Alias W old pv (W.alias a s).origin (W.alias a s).starred qs.flatten x s1 ∧ (W.alias x s1).params = none := by
  obtain ⟨p, s1, h1, o1, t1, i1, p1, _, k⟩ := params_run H n a s oa rd
  have ka := h1 a oa; have ki := h1 i oi; have kg := h1 _ og
  have gi : given W i s1 = given W i s := by unfold given; rw [ki.tuple, ki.items]
  rw [← i1] at va bc len
  obtain ⟨t, s2, g, h2, o2, t2, f2⟩ := subs_run H (self := a) (p := p) m (W.alias a s).args i s1 _ V' qs o1 (by rw [i1]; exact ne) kg.old (fun l t h => by rw [kg.items]; exact sq (by rw [← kg.list]; exact l) t (h1.trans h)) (by rw [gi]; exact fi.later h1) (va.later h1) len (by rw [kg.items]; exact bc.imp fun _ _ w => w.later h1)
  obtain ⟨h3, o3, a3, g3⟩ := H.alias W.aliasType { (⟨(W.alias a s).origin, t, none, false, W.hasVector (W.alias a s).origin s2⟩ : Ga _) with starred := (W.alias a s).starred } s2 _ _ rfl
  have ka2 := h2 a ka.old
  refine ⟨_, _, fun N l l' => ?_, h1.trans (h2.trans h3), ⟨o3, a3, by rw [g3], by rw [g3], ?_⟩, by rw [g3]⟩
  · have g' : (subs_ W a (W.alias a s1).args p i).run N s1 = some (.ok t, s2) := by rw [ka.args]; exact lv_run subsBody_iff subs_flat g l'
    show bindR ((paramsHeld_ W a).run N s) _ = _; rw [k N l]
    show bindR ((subs_ W a (W.alias a s1).args p i).run N s1) _ = _; rw [g']
    show (genericStar_ W (W.alias a s2).origin t (W.alias a s2).starred).run N s2 = _
    rw [ka2.origin, ka2.starred, ka.origin, ka.starred]
    unfold genericStar_ setup_ withS; show bindR (bindR ((if W.isTuple t s2 = false then _ else _ : L E S O).run N s2) _) _ = _
    rw [ite_eq_right (by rw [t2]; decide)]; rfl
  · rw [g3]; have k3 := h3 t o2; exact ⟨k3.old, k3.tuple.trans t2, by rw [k3.items]; exact f2.later h3⟩
structure Deep (F : Fns) : Prop where
  /-- GenericAlias(o, a): the origin, the tuple a itself, or a new tuple of a, no star, and no parameters yet -/
  new : ∀ {O E S : Type} (W : World O E S) old pv, Heap W old pv → ∀ t o a s, ∃ x b s1, Gives (F.new W t [o, a] []) s (.ok x, s1) ∧ W.isAlias x s1 = true ∧ Later W old pv s s1 ∧ (W.alias x s1).origin = o ∧ (W.alias x s1).args = b ∧ (W.alias x s1).starred = false ∧ (W.alias x s1).params = none ∧
    (W.isTuple a s = true → b = a) ∧ (W.isTuple a s = false → ∃ s2, W.newTuple [a] s = (b, s2) ∧ W.items b s2 = [a])
  /-- a.__parameters__: the type variables pv a of the arguments, each once, where it stands first; made once, and the same object the next time -/
  parameters : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) old pv, Heap W old pv → ∀ a s n, old a s → Ready W old pv n a s → ∃ t s1, Gives (F.parameters W a) s (.ok t, s1) ∧ Later W old pv s s1 ∧ old t s1 ∧ W.isTuple t s1 = true ∧ W.items t s1 = pv a ∧ (W.alias a s1).params = some t ∧ Gives (F.parameters W a) s1 (.ok t, s1)
  /-- What the type variables are: each once -/
  once : ∀ {O : Type} [DecidableEq O] (l : List O), (fresh [] l).Nodup ∧ ∀ x, x ∈ fresh [] l ↔ x ∈ l
  /-- a[i]: with as many values as type variables a new alias with the same origin and star, whose arguments are what each argument becomes, begun with parameters that are made or not; with another number, and without type variables, a TypeError -/
  getitem : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) old pv, Heap W old pv → ∀ a i s n, old a s → old i s → Ready W old pv n a s → old (W.alias a s).args s → (W.isList (W.alias a s).args s = true → ∀ t, Later W old pv s t → W.seq (W.alias a s).args t = (.ok (W.items (W.alias a s).args s), t)) →
    (pv a ≠ [] → ∀ V, Values W old pv s a (pv a) ((given W i s).map This) V →
      (V.length = (pv a).length → ∀ m qs, Each (Becomes W old pv s a (pv a) m V) (W.items (W.alias a s).args s) qs → ∃ x s1, Gives (F.getitem W a i) s (.ok x, s1) ∧ Later W old pv s s1 ∧ Alias W old pv (W.alias a s).origin (W.alias a s).starred qs.flatten x s1 ∧ (W.alias x s1).params = none) ∧
      (V.length ≠ (pv a).length → ∀ txt, (∀ s1, Later W old pv s s1 → W.repr a s1 = (.ok txt, s1)) → ∃ s1, Gives (F.getitem W a i) s (.error (.new "TypeError" s!"Too {if (pv a).length < V.length then "many" else "few"} arguments for {txt}; actual {V.length}, expected {(pv a).length}"), s1))) ∧
    (pv a = [] → ∀ txt, (∀ s1, Later W old pv s s1 → W.repr a s1 = (.ok txt, s1)) → ∃ s1, Gives (F.getitem W a i) s (.error (.new "TypeError" s!"{txt} is not a generic class"), s1))
  /-- Two aliases are equal when both have a star or none, and origins and arguments are equal; `!=` is the opposite, and equal ones have one hash. -/
  equal : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) N K h q, Calm W N K h q → ∀ a b x z, (∀ s, N s → W.isAlias b s = true ∧ W.alias a s = x ∧ W.alias b s = z) → K x.origin → K z.origin → K x.args → K z.args →
    let e := x.starred == z.starred && q x.origin z.origin && q x.args z.args
    (∀ s, N s → Gives (F.compare W a b .eq) s (.ok (W.ofBool e), s) ∧ Gives (F.compare W a b .ne) s (.ok (W.ofBool !e), s)) ∧ (e = true → ∃ v, ∀ s, N s → (∃ t, Gives (F.hash W a) s (.ok v, t)) ∧ ∃ t, Gives (F.hash W b) s (.ok v, t))
  /-- iter(a) gives one new alias like a, with a star, and then StopIteration. -/
  star : ∀ {O E S : Type} (W : World O E S) old pv, Heap W old pv → ∀ a s, old a s → old (W.alias a s).args s → W.isTuple (W.alias a s).args s = true → ∃ i s1 x s2, Gives (F.iter W a) s (.ok i, s1) ∧ Gives (F.iternext W i) s1 (.ok x, s2) ∧ W.isAlias x s2 = true ∧ (W.alias x s2).origin = (W.alias a s).origin ∧ (W.alias x s2).args = (W.alias a s).args ∧ (W.alias x s2).starred = true ∧
    ∃ s3, Gives (F.iternext W i) s2 (.error (.new "StopIteration" ""), s3)

theorem deep : Deep fns where
  new W old pv H t o a s := by
    cases h : W.isTuple a s
    · obtain ⟨h1, _, _, i1⟩ := H.tuple [a] s _ _ rfl
      obtain ⟨h2, _, a2, g2⟩ := H.alias t ⟨o, (W.newTuple [a] s).1, none, false, W.hasVector o (W.newTuple [a] s).2⟩ (W.newTuple [a] s).2 _ _ rfl
      refine ⟨_, (W.newTuple [a] s).1, _, (law.new W t [o, a] [] s _).1 ⟨fun f => absurd rfl f, fun _ => ⟨fun f => absurd rfl f, fun o' b' e => ?_⟩⟩, a2, h1.trans h2, by rw [g2], by rw [g2], by rw [g2], by rw [g2], nofun, fun _ => ⟨_, rfl, i1⟩⟩
      cases e; exact ⟨fun f => by rw [h] at f; (cases f), fun _ => mk2 mk⟩
    · obtain ⟨h2, _, a2, g2⟩ := H.alias t ⟨o, a, none, false, W.hasVector o s⟩ s _ _ rfl
      refine ⟨_, a, _, (law.new W t [o, a] [] s _).1 ⟨fun f => absurd rfl f, fun _ => ⟨fun f => absurd rfl f, fun o' b' e => ?_⟩⟩, a2, h2, by rw [g2], by rw [g2], by rw [g2], by rw [g2], fun _ => rfl, nofun⟩
      cases e; exact ⟨fun _ => mk, fun f => by rw [h] at f; cases f⟩
  parameters W old pv H a s n oa rd := by
    obtain ⟨t, s1, h1, o1, t1, i1, p1, k, _⟩ := params_run H n a s oa rd
    exact ⟨t, s1, (law.parameters W a s _).1 (k _ _ rfl), h1, o1, t1, i1, p1, (law.parameters W a s1 _).1 ((opt_some p1).2 rfl)⟩
  once l := ⟨fresh_nodup List.nodup_nil, fun _ => fresh_mem.trans ⟨fun g => g.resolve_left nofun, .inr⟩⟩
  getitem W old pv H a i s n oa oi rd og sq := by
    obtain ⟨p, s1, h1, o1, t1, i1, p1, k, _⟩ := params_run H n a s oa rd
    have ka := h1 a oa; have ki := h1 i oi; have kg := h1 _ og
    have gi : given W i s1 = given W i s := by unfold given; rw [ki.tuple, ki.items]
    refine ⟨fun ne V va => ?_, fun e txt rp => ?_⟩
    · rw [← i1] at va
      have fi : Fit W old pv s1 ((given W i s).map This) (given W i s1) := by rw [gi]; exact Fit.this _
      refine ⟨fun len m qs bc => ?_, fun len txt rp => ?_⟩
      · obtain ⟨x, s2, g, h2, al⟩ := getitem_run H n m a i s oa oi rd og sq ne (Fit.this _) (by rw [← i1]; exact va) len bc
        exact ⟨x, s2, ⟨_, g (max n m + 1) (by omega) (by omega)⟩, h2, al⟩
      · rw [← i1] at len
        obtain ⟨s2, g⟩ := count_run (args := (W.alias a s1).args) H (self := a) (by rw [i1]; exact ne) fi (va.later h1) len fun s2 h2 => rp s2 (h1.trans h2)
        rw [i1] at g
        exact ⟨s2, (law.getitem W a i s _).1 (k _ _ ⟨_, g, rfl⟩)⟩
    · have g : Rec (SubsAt W a p) ((W.alias a s1).args, i) s1 (.error (.new "TypeError" s!"{txt} is not a generic class"), s1) := ⟨1, fun _ => by rw [rp s1 h1]; rfl, fun n => absurd (i1.trans e) n⟩
      exact ⟨s1, (law.getitem W a i s _).1 (k _ _ ⟨_, g, rfl⟩)⟩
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
  star W old pv H a s oa og ta := by
    obtain ⟨h1, i1⟩ := H.iter a s _ _ rfl
    obtain ⟨u1, h2⟩ := H.used _ _ _ i1
    have h3 := h1.trans h2
    obtain ⟨h4, _, a4, g4⟩ := H.alias W.aliasType { (⟨(W.alias a s).origin, (W.alias a s).args, none, false, W.hasVector (W.alias a s).origin (W.putIter (W.newIter a s).1 none (W.newIter a s).2)⟩ : Ga _) with starred := true } (W.putIter (W.newIter a s).1 none (W.newIter a s).2) _ _ rfl
    refine ⟨_, _, _, _, (law.iter W a s _).1 mk, (law.iternext W _ _ _).1 ((opt_some i1).2 ?_), a4, by rw [g4], by rw [g4], by rw [g4], _, (law.iternext W _ _ _).1 ((opt_none (H.stays _ _ _ _ u1).1).2 rfl)⟩
    rintro _ rfl
    rw [(h3 a oa).origin, (h3 a oa).args]
    exact ⟨fun _ => mk, fun f => by rw [(h3 _ og).tuple, ta] at f; cases f⟩
end PyLean.CoreLibs.Gal
