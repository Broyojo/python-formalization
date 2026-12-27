import PyLean.CoreLibs.Reprlib.Spec

/-! What the documentation of reprlib promises, for the functions of `Model.lean`. -/

namespace PyLean.CoreLibs.Reprlib

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run pure_run raise_run)

/-! ### Containers -/

section
variable {σ O It M : Type} (W : World σ O It M)

/-- The iterator gives the items `xs`, then StopIteration; what else happens does not matter. -/
def Gives (it : It) : List O → σ → Prop
  | [], s => ∃ s', W.next it s = (.ok none, s')
  | x :: xs, s => ∃ s', W.next it s = (.ok (some x), s') ∧ Gives it xs s'

theorem each_gives {it : It} {g : O → Str} {level : Int} (hg : ∀ e s, W.repr1 e level s = (.ok (g e), s)) :
    ∀ (n : Nat) (xs : List O) (s : σ), Gives W it xs s → ∃ s', each W (fun e => W.repr1 e level) it n s = (.ok ((xs.take n).map g), s')
  | 0, xs, s, _ => ⟨s, by simp [each, pure_run]⟩
  | n + 1, [], s, h => by
    obtain ⟨s', h⟩ := h
    exact ⟨s', by rw [each, bind_run, h]; rfl⟩
  | n + 1, x :: xs, s, h => by
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨s', h3⟩ := each_gives hg n xs s1 h2
    refine ⟨s', ?_⟩
    rw [each, bind_run, h1]
    dsimp only
    rw [bind_run, hg]
    dsimp only
    rw [bind_run, h3]
    rfl
end

/-- What the limits mean. `x` has the length of its items `xs`, its iterator gives them, `g` is the text of an item one level down, the limit `m`
is one that `islice` takes, and there is no indent. At level 0 a container that is not empty is its brackets around the fill value; else there
are the texts of the first `m` items in order, then the fill value if there are more, `, ` between them; and a tuple of one item has its comma. -/
def ContainerLaw : Prop := ∀ (σ O It M : Type) (W : World σ O It M) (x : O) (xs : List O) (level m : Int) (left right trail f : Str) (g : O → Str) (s : σ),
  (∀ s, W.fill s = f) → (∀ s, W.indent s = .none) → (∀ e s, W.repr1 e (level - 1) s = (.ok (g e), s)) → 0 ≤ m → m < 2 ^ 63 →
  (∃ s1, W.len x s = (.ok (xs.length : Int), s1) ∧ ∃ it s2, W.iter x s1 = (.ok it, s2) ∧ Gives W it xs s2) →
  ∃ s', iterableM W x level left right m trail s = (.ok (
    if level ≤ 0 ∧ xs ≠ [] then left ++ f ++ right
    else left ++ join (str ", ") ((xs.take m.toNat).map g ++ if m < xs.length then [f] else []) ++ (if xs.length = 1 then trail else []) ++ right), s')

theorem containerLaw_proven : ContainerLaw := by
  intro σ O It M W x xs level m left right trail f g s hf hi hg m0 m1 ⟨s1, h1, it, s2, h2, h3⟩
  rw [iterableM, bind_run, h1]
  dsimp only
  have e0 : ((xs.length : Int) ≠ 0) ↔ xs ≠ [] := by rw [ne_eq, ne_eq, ← List.length_eq_zero_iff]; omega
  by_cases h : level ≤ 0 ∧ xs ≠ []
  · rw [ite_eq_left ⟨h.1, e0.2 h.2⟩, ite_eq_left h, bind_run, get_run, hf]
    exact ⟨s1, rfl⟩
  rw [ite_eq_right (fun h' => h ⟨h'.1, e0.1 h'.2⟩), ite_eq_right h]
  have e1 : islice W x m = W.iter x := by unfold islice; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨s3, h4⟩ := each_gives W hg m.toNat xs s2 h3
  rw [e1, bind_run, h2]
  dsimp only
  rw [bind_run, h4]
  dsimp only
  rw [bind_run, get_run, hf]
  dsimp only
  have e2 : (if (xs.length : Int) > m then (xs.take m.toNat).map g ++ [f] else (xs.take m.toNat).map g) =
      (xs.take m.toNat).map g ++ if m < xs.length then [f] else [] := by
    by_cases c : m < xs.length
    · rw [ite_eq_left c, ite_eq_left c]
    · rw [ite_eq_right c, ite_eq_right c, List.append_nil]
  rw [e2]
  generalize (xs.take m.toNat).map g ++ (if m < xs.length then [f] else []) = l
  have e3 : joinM W l level s3 = (.ok (join (str ", ") l), s3) := by rw [joinM, bind_run, get_run, hi]; rfl
  rw [bind_run, e3]
  dsimp only
  rw [bind_run, get_run, hi]
  refine ⟨s3, ?_⟩
  dsimp only
  rw [pure_run]
  by_cases c : xs.length = 1
  · rw [ite_eq_left c]
    by_cases t : trail = [] <;> simp [c, t]
  · rw [ite_eq_right c, ite_eq_right (by omega)]; simp

/-! ### Indents -/

/-- With an indent, each piece is on a line of its own, `level` counting down from `maxlevel`: the text is a newline, then for each piece `k`
indents, the piece, a comma and a newline, then `k - 1` indents, on which the closing bracket comes. `k` is `maxlevel - level + 1`. -/
def IndentLaw : Prop := ∀ (σ O It M : Type) (W : World σ O It M) (pieces : List Str) (level : Int) (s : σ) (ind : Str),
  (W.indent s = .str ind ∨ ∃ n : Nat, W.indent s = .int n ∧ ind = List.replicate n 32) → pieces ≠ [] → level ≤ W.lim .level s →
  ∀ k : Nat, (k : Int) = W.lim .level s - level → joinM W pieces level s = (.ok (str "\n" ++
    (pieces.map fun p => (List.replicate (k + 1) ind).flatten ++ p ++ str ",\n").flatten ++ (List.replicate k ind).flatten), s)

theorem regroup (I : Str) : ∀ l : List Str, (l.map fun p => 44 :: 10 :: I ++ p).flatten ++ [44, 10] = 44 :: 10 :: (l.map fun p => I ++ p ++ [44, 10]).flatten
  | [] => rfl
  | p :: l => by
    have := regroup I l
    simp only [List.append_assoc, List.cons_append] at this
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, this, List.cons_append, List.nil_append]

theorem flatten_comm (ind : Str) : ∀ k, (List.replicate (k + 1) ind).flatten = (List.replicate k ind).flatten ++ ind
  | 0 => by simp
  | k + 1 => by
    have h := flatten_comm ind k
    simp only [List.replicate_succ, List.flatten_cons] at h ⊢
    rw [List.append_assoc, ← h]

theorem joinWith_lines (ind : Str) (pieces : List Str) (level m : Int) (k : Nat) (hk : (k : Int) = m - level) : joinWith ind pieces level m =
    str "\n" ++ (pieces.map fun p => (List.replicate (k + 1) ind).flatten ++ p ++ str ",\n").flatten ++ (List.replicate k ind).flatten := by
  symm
  apply (joinWith_iff ind pieces level m _).1
  unfold IndentedIs
  dsimp only
  rw [show (m - level + 1).toNat = k + 1 by omega, show str "\n" = [10] by decide +kernel, show str ",\n" = [44, 10] by decide +kernel]
  have r := regroup (List.replicate (k + 1) ind).flatten pieces
  generalize hw : (pieces.map fun p => 44 :: 10 :: (List.replicate (k + 1) ind).flatten ++ p).flatten = w at r ⊢
  have e : w ++ 44 :: 10 :: (List.replicate (k + 1) ind).flatten =
      (44 :: 10 :: (pieces.map fun p => (List.replicate (k + 1) ind).flatten ++ p ++ [44, 10]).flatten) ++ (List.replicate k ind).flatten ++ ind := by
    rw [← r, flatten_comm ind k]; simp
  rw [e, List.length_append, Nat.add_sub_cancel, List.take_left' rfl]
  simp

theorem indentLaw_proven : IndentLaw := by
  intro σ O It M W pieces level s ind h hp hl k hk
  rw [← joinWith_lines ind pieces level _ k hk, joinM, bind_run, get_run]
  dsimp only
  rcases h with h | ⟨n, h, rfl⟩
  · rw [h]
    dsimp only
    rw [ite_eq_right hp, bind_run, get_run]
    rfl
  · rw [h]
    dsimp only
    rw [ite_eq_right hp, bind_run, get_run]
    dsimp only
    rw [ite_eq_right (by omega)]
    rfl

/-! ### Limits on characters -/

theorem since_length (s : Str) (j : Int) (hj : 0 ≤ j) : ((since s (s.length - j)).length : Int) ≤ j := by
  unfold since
  rw [List.length_drop]
  split <;> omega
theorem cut_length (s fill : Str) (m : Int) : ((cut s fill m).length : Int) ≤ max (m - 3) 0 + fill.length := by
  have h1 : 0 ≤ leftPart m := by unfold leftPart; omega
  have h2 : 0 ≤ rightPart m := by unfold rightPart; omega
  have h3 : leftPart m + rightPart m = max (m - 3) 0 := by unfold rightPart leftPart; omega
  have a := since_length s (rightPart m) h2
  have b : ((upto s (leftPart m)).length : Int) ≤ leftPart m := by unfold upto; rw [List.length_take, ite_eq_right (by omega)]; omega
  unfold cut
  rw [List.length_append, List.length_append]
  omega

/-- "The maximum number of characters": with a fill value of at most three characters, as the default is, the text that `repr_str`, `repr_int`
(but for an int of too many digits) and `repr_instance` (but for a `repr` that raises) give has no more characters than the limit, or three if
the limit is below three; and what is short enough is given whole. -/
def LengthLaw : Prop := ∀ (σ O It M : Type) (W : World σ O It M) (level : Int) (s s' : σ) (t : Str), (∀ s, (W.fill s).length ≤ 3) →
  (∀ x, strM W x level s = (.ok t, s') → (t.length : Int) ≤ max (W.lim .string s) 3 ∧
    ((x.length : Int) ≤ W.lim .string s → ((W.reprStr x).length : Int) ≤ W.lim .string s → t = W.reprStr x)) ∧
  (∀ x i, (W.maxDigits s = 0 ∨ (dec x.natAbs).length ≤ W.maxDigits s) → intM W x i level s = (.ok t, s') →
    (t.length : Int) ≤ max (W.lim .long s) 3 ∧ (((dec x).length : Int) ≤ W.lim .long s → t = dec x)) ∧
  (∀ x u, W.repr x s = (.ok u, s') → instanceM W x level s = (.ok t, s') →
    (t.length : Int) ≤ max (W.lim .other s') 3 ∧ ((u.length : Int) ≤ W.lim .other s' → t = u))

theorem cutOr_length {t u fill : Str} {m : Int} (hf : fill.length ≤ 3) (h : t = if (u.length : Int) > m then cut u fill m else u) :
    (t.length : Int) ≤ max m 3 ∧ ((u.length : Int) ≤ m → t = u) := by
  subst h
  by_cases c : (u.length : Int) > m
  · rw [ite_eq_left c]
    have := cut_length u fill m
    exact ⟨by omega, fun h => by omega⟩
  · rw [ite_eq_right c]
    exact ⟨by omega, fun _ => rfl⟩

theorem lengthLaw_proven : LengthLaw := by
  intro σ O It M W level s s' t hf
  refine ⟨fun x h => ?_, fun x i hx h => ?_, fun x u hu h => ?_⟩
  · rw [strM, bind_run, get_run] at h
    dsimp only at h
    by_cases c : ((W.reprStr (upto x (W.lim .string s))).length : Int) > W.lim .string s
    · rw [ite_eq_left c, bind_run, get_run] at h
      have h := Except.ok.inj (congrArg Prod.fst h)
      subst h
      have := cut_length (W.reprStr (upto x (leftPart (W.lim .string s)) ++ since x (x.length - rightPart (W.lim .string s)))) (W.fill s) (W.lim .string s)
      have := hf s
      refine ⟨by omega, fun h1 h2 => ?_⟩
      have : upto x (W.lim .string s) = x := by unfold upto; rw [ite_eq_right (by omega), List.take_of_length_le (by omega)]
      rw [this] at c; omega
    · rw [ite_eq_right c] at h
      have h := Except.ok.inj (congrArg Prod.fst h)
      subst h
      refine ⟨by omega, fun h1 _ => ?_⟩
      have : upto x (W.lim .string s) = x := by unfold upto; rw [ite_eq_right (by omega), List.take_of_length_le (by omega)]
      rw [this]
  · rw [intM, bind_run, get_run] at h
    dsimp only at h
    rw [ite_eq_right (by omega), bind_run, get_run] at h
    dsimp only at h
    rw [bind_run, get_run] at h
    exact cutOr_length (hf s) (Except.ok.inj (congrArg Prod.fst h)).symm
  · rw [instanceM, hu] at h
    dsimp only at h
    rw [bind_run, get_run] at h
    dsimp only at h
    rw [bind_run, get_run] at h
    exact cutOr_length (hf s') (Except.ok.inj (congrArg Prod.fst h)).symm

/-! ### `recursive_repr` -/

/-- `m` leaves the set of keys as it was, whether it returns or raises. -/
def Fair {σ α : Type} (m : EM (σ × Keys) α) : Prop := ∀ s k, k ∈ (m s).2.2 ↔ k ∈ s.2

/-- The guard. While the user function runs for an object in a thread, a call of the wrapper for the same object in that thread gives the fill
value, runs nothing and changes nothing. So a repr that calls itself on the same object, and makes `h r` of the result `r`, gives `h fill`. A
call for another object or in another thread does run the user function. And a wrapper around a function that leaves the keys alone, as every
function does that reaches them only through wrappers, leaves them alone too, also after an exception. -/
def GuardLaw : Prop := ∀ (σ O α : Type) (ident : σ → Nat) (id : O → Nat) (fill : α) (user : O → EM (σ × Keys) α) (self : O) (s : σ × Keys),
  let w := wrapper ident id fill user
  let inside : σ × Keys := (s.1, (id self, ident s.1) :: s.2)
  w self inside = (.ok fill, inside) ∧
  (∀ h : α → α, (id self, ident s.1) ∉ s.2 → user self inside = (w self >>= fun r => pure (h r)) inside → (w self s).1 = .ok (h fill)) ∧
  (∀ other, (id other, ident s.1) ∉ s.2 → id other ≠ id self →
    (w other inside).1 = (user other (s.1, (id other, ident s.1) :: inside.2)).1) ∧
  (∀ t : σ, ident t ≠ ident s.1 → (id self, ident t) ∉ s.2 →
    (w self (t, inside.2)).1 = (user self (t, (id self, ident t) :: inside.2)).1) ∧
  ((∀ o, Fair (user o)) → ∀ o, Fair (w o))

theorem guardLaw_proven : GuardLaw := by
  intro σ O α ident id fill user self s w inside
  have g : w self inside = (.ok fill, inside) := by
    show wrapper ident id fill user self inside = _
    unfold wrapper
    exact ite_eq_left (by simp [inside])
  have run : ∀ (o : O) (s : σ × Keys), (id o, ident s.1) ∉ s.2 → (w o s).1 = (user o (s.1, (id o, ident s.1) :: s.2)).1 := by
    intro o s h
    show (wrapper ident id fill user o s).1 = _
    unfold wrapper
    dsimp only
    rw [ite_eq_right h]
  refine ⟨g, fun h hs hu => ?_, fun other h1 h2 => ?_, fun t h1 h2 => ?_, fun hf o s k => ?_⟩
  · rw [run self s hs]
    show (user self inside).1 = _
    rw [hu, bind_run, g]; rfl
  · exact run other inside (by simp [inside, h1, h2])
  · exact run self (t, inside.2) (by simp [inside, h1, h2])
  · show k ∈ (wrapper ident id fill user o s).2.2 ↔ _
    unfold wrapper
    dsimp only
    by_cases h : (id o, ident s.1) ∈ s.2
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      have := hf o (s.1, (id o, ident s.1) :: s.2) k
      simp only [List.mem_filter, this, List.mem_cons, ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 h2
        · exact h1
      · intro h1
        exact ⟨.inr h1, fun e => h (e ▸ h1)⟩

end PyLean.CoreLibs.Reprlib
