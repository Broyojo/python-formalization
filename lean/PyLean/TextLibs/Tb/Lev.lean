import PyLean.TextLibs.Tb.World

/-!
`_substitution_cost` and `_levenshtein_distance` of Lib/traceback.py, and what the second is: the least cost of turning one text into the other, as long
as that is not over `max_cost`.
-/

namespace PyLean.TextLibs.Tb

/-- `_MAX_STRING_SIZE`, `_MOVE_COST`, `_CASE_COST`, `sys.maxsize`; :1729-1731 -/
def maxString : Nat := 40
def moveCost : Nat := 2
def caseCost : Nat := 1
def maxsize : Nat := 9223372036854775807

section
-- `str.lower` of a character, a text.
variable (lower : Nat → T)

/-- `_substitution_cost(ch_a, ch_b)`, :1790-1795 -/
def subCost (x y : Nat) : Nat := if x = y then 0 else if lower x = lower y then caseCost else moveCost

/-- `while a[pre:] and b[pre:] and a[pre] == b[pre]: pre += 1`, then `a[pre:]` and `b[pre:]`, :2011-2015 -/
def trimPre : T → T → T × T
  | x :: a, y :: b => if x = y then trimPre a b else (x :: a, y :: b)
  | a, b => (a, b)
/-- The same from the ends, :2016-2020 -/
def trimPost (a b : T) : T × T := let p := trimPre a.reverse b.reverse; (p.1.reverse, p.2.reverse)
/-- `for index in range(len(a)):`, :2045-2057, over the characters of `a` with their items of `row`; the variables `distance`, `result`, `minimum`, and
the new row. -/
def rowGo (c : Nat) : T → List Nat → Nat → Nat → Nat → Nat × Nat × List Nat
  | x :: a, old :: row, distance, result, minimum =>
    let substitute := distance + subCost lower c x
    let insertDelete := min result old + moveCost
    let result := min insertDelete substitute
    let r := rowGo c a row old result (if result < minimum then result else minimum)
    (r.1, r.2.1, result :: r.2.2)
  | _, _, _, result, minimum => (result, minimum, [])
/-- `for bindex in range(len(b)):`, :2041-2060 -/
def rows (a : T) (maxCost : Int) : T → Nat → List Nat → Nat → Int
  | [], _, _, result => result
  | c :: b, bindex, row, _ =>
    let r := rowGo lower c a row (bindex * moveCost) (bindex * moveCost) maxsize
    if (r.2.1 : Int) > maxCost then maxCost + 1 else rows a maxCost b (bindex + 1) r.2.2 r.1
/-- `_levenshtein_distance(a, b, max_cost)`, :2003-2061 -/
def levenshtein (a b : T) (maxCost : Int) : Int :=
  if a = b then 0
  else
    let p := trimPre a b
    let p := trimPost p.1 p.2
    let (a, b) := p
    if a = [] ∨ b = [] then (moveCost * (a.length + b.length) : Nat)
    else if a.length > maxString ∨ b.length > maxString then maxCost + 1
    else
      let (a, b) := if b.length < a.length then (b, a) else (a, b)
      if (((b.length - a.length) * moveCost : Nat) : Int) > maxCost then maxCost + 1
      else rows lower a maxCost b 0 ((List.range a.length).map fun i => moveCost * (i + 1)) 0

/-! ### The distance -/

/-- `b` can be made from `a` at this cost: a character is put in, taken out, or replaced. -/
inductive Edit : T → T → Nat → Prop
  | nil : Edit [] [] 0
  | sub (x y : Nat) {a b : T} {n : Nat} : Edit a b n → Edit (x :: a) (y :: b) (n + subCost lower y x)
  | del (x : Nat) {a b : T} {n : Nat} : Edit a b n → Edit (x :: a) b (n + moveCost)
  | ins (y : Nat) {a b : T} {n : Nat} : Edit a b n → Edit a (y :: b) (n + moveCost)
/-- The least cost. -/
def Dist (a b : T) (d : Nat) : Prop := Edit lower a b d ∧ ∀ n, Edit lower a b n → d ≤ n

theorem subCost_comm (x y : Nat) : subCost lower x y = subCost lower y x := by unfold subCost; simp only [eq_comm]
theorem subCost_le (x y : Nat) : subCost lower x y ≤ moveCost := by unfold subCost caseCost moveCost; split; · omega
                                                                    split <;> omega
theorem subCost_self (x : Nat) : subCost lower x x = 0 := by simp [subCost]

theorem Edit.append {a b : T} {n : Nat} (h : Edit lower a b n) : ∀ {a' b' : T} {m : Nat}, Edit lower a' b' m → Edit lower (a ++ a') (b ++ b') (m + n) := by
  induction h with
  | nil => intro a' b' m h; exact h
  | sub x y _ ih => intro a' b' m h; rw [← Nat.add_assoc]; exact .sub x y (ih h)
  | del x _ ih => intro a' b' m h; rw [← Nat.add_assoc]; exact .del x (ih h)
  | ins x _ ih => intro a' b' m h; rw [← Nat.add_assoc]; exact .ins x (ih h)
theorem Edit.reverse {a b : T} {n : Nat} (h : Edit lower a b n) : Edit lower a.reverse b.reverse n := by
  have h1 : ∀ x y, Edit lower [x] [y] (subCost lower y x) := fun x y => by have := Edit.sub (lower := lower) x y .nil; rwa [Nat.zero_add] at this
  have h2 : ∀ x, Edit lower [x] [] moveCost := fun x => by have := Edit.del (lower := lower) x .nil; rwa [Nat.zero_add] at this
  have h3 : ∀ x, Edit lower [] [x] moveCost := fun x => by have := Edit.ins (lower := lower) x .nil; rwa [Nat.zero_add] at this
  induction h with
  | nil => exact .nil
  | @sub x y a b n _ ih => rw [List.reverse_cons, List.reverse_cons, Nat.add_comm]; exact ih.append lower (h1 x y)
  | @del x a b n _ ih => rw [List.reverse_cons, Nat.add_comm]; have := ih.append lower (h2 x); rwa [List.append_nil] at this
  | @ins x a b n _ ih => rw [List.reverse_cons, Nat.add_comm]; have := ih.append lower (h3 x); rwa [List.append_nil] at this
theorem Edit.symm {a b : T} {n : Nat} (h : Edit lower a b n) : Edit lower b a n := by
  induction h with
  | nil => exact .nil
  | sub x y _ ih => rw [subCost_comm]; exact .sub y x ih
  | del x _ ih => exact .ins x ih
  | ins x _ ih => exact .del x ih
theorem Dist.reverse {a b : T} {d : Nat} (h : Dist lower a.reverse b.reverse d) : Dist lower a b d := by
  refine ⟨?_, fun n hn => h.2 n (hn.reverse lower)⟩
  have := h.1.reverse lower; simpa using this
theorem Dist.symm {a b : T} {d : Nat} (h : Dist lower a b d) : Dist lower b a d := ⟨h.1.symm lower, fun n hn => h.2 n (hn.symm lower)⟩

/-- The least cost, computed. -/
def E : T → T → Nat
  | [], b => moveCost * b.length
  | a, [] => moveCost * a.length
  | x :: a, y :: b => min (min (E (x :: a) b) (E a (y :: b)) + moveCost) (E a b + subCost lower y x)
termination_by a b => a.length + b.length

theorem E_nil (b : T) : E lower [] b = moveCost * b.length := by rw [E]
theorem E_nil' (a : T) : E lower a [] = moveCost * a.length := by cases a <;> simp [E]
theorem E_cons (x y : Nat) (a b : T) : E lower (x :: a) (y :: b) = min (min (E lower (x :: a) b) (E lower a (y :: b)) + moveCost) (E lower a b + subCost lower y x) := by rw [E]
theorem E_edit : ∀ a b, Edit lower a b (E lower a b)
  | [], [] => by rw [E_nil]; exact .nil
  | [], y :: b => by have := Edit.ins (lower := lower) y (E_edit [] b); rw [E_nil] at *; rw [List.length_cons, Nat.mul_add, Nat.mul_one]; exact this
  | x :: a, [] => by have := Edit.del (lower := lower) x (E_edit a []); rw [E_nil'] at *; rw [List.length_cons, Nat.mul_add, Nat.mul_one]; exact this
  | x :: a, y :: b => by
    have h1 := Edit.ins (lower := lower) y (E_edit (x :: a) b)
    have h2 := Edit.del (lower := lower) x (E_edit a (y :: b))
    have h3 := Edit.sub (lower := lower) x y (E_edit a b)
    rw [E_cons]
    rcases Nat.le_total (min (E lower (x :: a) b) (E lower a (y :: b)) + moveCost) (E lower a b + subCost lower y x) with h | h
    · rw [Nat.min_eq_left h]
      rcases Nat.le_total (E lower (x :: a) b) (E lower a (y :: b)) with h' | h'
      · rw [Nat.min_eq_left h']; exact h1
      · rw [Nat.min_eq_right h']; exact h2
    · rw [Nat.min_eq_right h]; exact h3
termination_by a b => a.length + b.length
theorem E_del (x : Nat) (a b : T) : E lower (x :: a) b ≤ E lower a b + moveCost := by
  cases b with
  | nil => simp only [E_nil', List.length_cons]; unfold moveCost; omega
  | cons y b => rw [E_cons]; omega
theorem E_ins (y : Nat) (a b : T) : E lower a (y :: b) ≤ E lower a b + moveCost := by
  cases a with
  | nil => simp only [E_nil, List.length_cons]; unfold moveCost; omega
  | cons x a => rw [E_cons]; omega
theorem E_le {a b : T} {n : Nat} (h : Edit lower a b n) : E lower a b ≤ n := by
  induction h with
  | nil => simp [E_nil]
  | @sub x y a b n _ ih => rw [E_cons]; omega
  | @del x a b n _ ih => have := E_del lower x a b; omega
  | @ins y a b n _ ih => have := E_ins lower y a b; omega
theorem E_dist (a b : T) : Dist lower a b (E lower a b) := ⟨E_edit lower a b, fun _ h => E_le lower h⟩
theorem Dist.unique {a b : T} {d d' : Nat} (h : Dist lower a b d) (h' : Dist lower a b d') : d = d' := Nat.le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)
theorem E_reverse (a b : T) : E lower a.reverse b.reverse = E lower a b := (E_dist lower _ _).reverse.unique lower (E_dist lower a b)
theorem E_symm (a b : T) : E lower a b = E lower b a := (E_dist lower a b).symm.unique lower (E_dist lower b a)

theorem E_up (x : Nat) (a : T) : ∀ b, E lower a b ≤ E lower (x :: a) b + moveCost
  | [] => by simp only [E_nil', List.length_cons]; unfold moveCost; omega
  | y :: b => by
    have h1 := E_ins lower y a b
    have h2 := E_up x a b
    have h3 : E lower a (y :: b) ≤ E lower a (y :: b) + moveCost := Nat.le_add_right _ _
    rw [E_cons]; omega
theorem E_up' (y : Nat) (a b : T) : E lower a b ≤ E lower a (y :: b) + moveCost := by rw [E_symm, E_symm lower a]; exact E_up lower y b a
theorem E_same (x : Nat) (a b : T) : E lower (x :: a) (x :: b) = E lower a b := by
  have h1 := E_up lower x a b
  have h2 := E_up' lower x a b
  rw [E_cons, subCost_self]; omega
theorem E_len : ∀ a b, moveCost * b.length ≤ E lower a b + moveCost * a.length
  | [], b => by rw [E_nil]; exact Nat.le_add_right _ _
  | x :: a, b => by have h1 := E_len a b; have h2 := E_up lower x a b; simp only [List.length_cons]; unfold moveCost at *; omega

/-! ### Cutting the ends off -/

theorem trimPre_E : ∀ a b, E lower (trimPre a b).1 (trimPre a b).2 = E lower a b
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by
    rw [trimPre]; split
    · rename_i h; subst h; rw [E_same]; exact trimPre_E a b
    · rfl
theorem trimPost_E (a b : T) : E lower (trimPost a b).1 (trimPost a b).2 = E lower a b := by
  unfold trimPost; dsimp only; rw [E_reverse, trimPre_E, E_reverse]
theorem trimPre_split : ∀ a b, ∃ p, a = p ++ (trimPre a b).1 ∧ b = p ++ (trimPre a b).2 ∧ ((trimPre a b).1 = [] ∨ (trimPre a b).2 = [] ∨ (trimPre a b).1.head? ≠ (trimPre a b).2.head?)
  | [], b => ⟨[], rfl, rfl, .inl rfl⟩
  | _ :: _, [] => ⟨[], rfl, rfl, .inr (.inl rfl)⟩
  | x :: a, y :: b => by
    rw [trimPre]; split
    · rename_i h; subst h; obtain ⟨p, h1, h2, h3⟩ := trimPre_split a b; exact ⟨x :: p, by rw [List.cons_append, ← h1], by rw [List.cons_append, ← h2], h3⟩
    · rename_i h; exact ⟨[], rfl, rfl, .inr (.inr (by simpa using h))⟩

/-! ### The rows -/

/-- `f` of each beginning of `a` but the empty one, turned round, after `pa`. -/
def prefs (f : T → Nat) : T → T → List Nat
  | _, [] => []
  | pa, x :: a => f (x :: pa) :: prefs f (x :: pa) a

theorem rowGo_spec (c : Nat) (pb : T) (hb : (moveCost * (pb.length + 1)) < maxsize) : ∀ (a pa : T) (res mn : Nat),
    (res = E lower pa (c :: pb) ∨ (pa = [] ∧ res = E lower pa pb)) →
    let r := rowGo lower c a (prefs (fun p => E lower p pb) pa a) (E lower pa pb) res mn
    (a ≠ [] → r.1 = E lower (a.reverse ++ pa) (c :: pb)) ∧ r.2.2 = prefs (fun p => E lower p (c :: pb)) pa a ∧ r.2.1 ≤ mn ∧
      (∀ m ∈ prefs (fun p => E lower p (c :: pb)) pa a, r.2.1 ≤ m) ∧ (r.2.1 = mn ∨ r.2.1 ∈ prefs (fun p => E lower p (c :: pb)) pa a) := by
  intro a
  induction a with
  | nil => intro pa res mn _; refine ⟨fun h => absurd rfl h, rfl, Nat.le_refl _, ?_, .inl rfl⟩; intro m h; cases h
  | cons x a ih =>
    intro pa res mn hr
    have hv : min (min res (E lower (x :: pa) pb) + moveCost) (E lower pa pb + subCost lower c x) = E lower (x :: pa) (c :: pb) := by
      have h1 := subCost_le lower c x
      rw [E_cons]
      rcases hr with h | ⟨h, h'⟩
      · rw [h]; omega
      · subst h; rw [h']; simp only [E_nil, List.length_cons]; unfold moveCost at *; omega
    dsimp only [prefs, rowGo]
    rw [hv]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (x :: pa) (E lower (x :: pa) (c :: pb)) (if E lower (x :: pa) (c :: pb) < mn then E lower (x :: pa) (c :: pb) else mn) (.inl rfl)
    refine ⟨fun _ => ?_, by rw [h2], Nat.le_trans h3 (by split <;> omega), fun m hm => ?_, ?_⟩
    · cases a with
      | nil => rfl
      | cons y a => rw [h1 (by simp)]; simp
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact Nat.le_trans h3 (by split <;> omega)
      · exact h4 m hm
    · rcases h5 with h5 | h5
      · rw [h5]; split
        · exact .inr (List.mem_cons_self ..)
        · exact .inl rfl
      · exact .inr (List.mem_cons_of_mem _ h5)

theorem prefs_mem (f : T → Nat) : ∀ (a pa q : T), q ≠ [] → q <+: a → f (q.reverse ++ pa) ∈ prefs f pa a
  | [], pa, q, h, h' => absurd (List.prefix_nil.1 h') h
  | x :: a, pa, [], h, _ => absurd rfl h
  | x :: a, pa, y :: q, _, h' => by
    obtain ⟨rfl, h''⟩ := List.cons_prefix_cons.1 h'
    cases q with
    | nil => exact List.mem_cons_self ..
    | cons z q => have := prefs_mem f a (y :: pa) (z :: q) (by simp) h''; simp only [prefs]; refine List.mem_cons_of_mem _ ?_; simpa using this

/-- If every item of a row is over `m`, so is every item of the next. -/
theorem big_step (m : Int) (c : Nat) (pb : T) (hp : pb ≠ []) : ∀ pa : T, (∀ q, q ≠ [] → q <:+ pa → m < E lower q pb) → pa ≠ [] → m < E lower pa (c :: pb)
  | [], _, h => absurd rfl h
  | x :: pa, h, _ => by
    have h1 := h (x :: pa) (by simp) (List.suffix_refl _)
    have h3 : m < E lower pa pb := by
      cases pa with
      | nil =>
        cases pb with
        | nil => exact absurd rfl hp
        | cons d pb => have := subCost_le lower d x; rw [E_cons] at h1; simp only [E_nil, List.length_cons] at *; unfold moveCost at *; omega
      | cons y pa => exact h (y :: pa) (by simp) (List.suffix_cons _ _)
    have h2 : m < E lower pa (c :: pb) + moveCost := by
      have := E_up' lower c pa pb; omega
    rw [E_cons]; omega
theorem big_all (m : Int) (pa : T) (hp : pa ≠ []) : ∀ (b pb : T), pb ≠ [] → (∀ q, q ≠ [] → q <:+ pa → m < E lower q pb) → m < E lower pa (b.reverse ++ pb)
  | [], pb, _, h => h pa hp (List.suffix_refl _)
  | c :: b, pb, h1, h => by
    have := big_all m pa hp b (c :: pb) (by simp) fun q hq hs => big_step lower m c pb h1 q (fun q' h2 h3 => h q' h2 (h3.trans hs)) hq
    simpa using this

theorem rows_spec (a : T) (ha : a ≠ []) (m : Int) : ∀ (b pb : T) (res : Nat), moveCost * (pb.length + b.length) < maxsize → (b = [] → res = E lower a.reverse pb) →
    let r := rows lower a m b pb.length (prefs (fun p => E lower p pb) [] a) res
    ((E lower a.reverse (b.reverse ++ pb) : Int) ≤ m → r = E lower a.reverse (b.reverse ++ pb)) ∧
      (m < E lower a.reverse (b.reverse ++ pb) → m < r)
  | [], pb, res, _, h => by rw [h rfl]; exact ⟨fun _ => rfl, fun h => h⟩
  | c :: b, pb, res, hl, _ => by
    simp only [List.length_cons] at hl
    have hd : pb.length * moveCost = E lower [] pb := by rw [E_nil, Nat.mul_comm]
    have hs := rowGo_spec lower c pb (by unfold moveCost at *; omega) a [] (pb.length * moveCost) maxsize (.inr ⟨rfl, hd⟩)
    dsimp only at hs ⊢
    rw [rows]
    rw [← hd] at hs
    generalize rowGo lower c a (prefs (fun p => E lower p pb) [] a) (pb.length * moveCost) (pb.length * moveCost) maxsize = r at hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs
    have he : (c :: b).reverse ++ pb = b.reverse ++ (c :: pb) := by simp
    rw [he]
    split
    · rename_i hm
      have := big_all lower m a.reverse (by simpa using ha) b (c :: pb) (by simp) fun q hq hs => by
        have := h4 _ (prefs_mem (fun p => E lower p (c :: pb)) a [] q.reverse (by simpa using hq) (by rw [← List.reverse_suffix]; simpa using hs))
        simp only [List.reverse_reverse, List.append_nil] at this; omega
      exact ⟨fun h => by omega, fun _ => by omega⟩
    · have := rows_spec a ha m b (c :: pb) r.1 (by simp only [List.length_cons]; unfold moveCost at *; omega) fun hb => by rw [h1 ha, List.append_nil]
      rw [h2]; exact this

theorem prefs_first (a : T) : ∀ pa : T, prefs (fun p => E lower p []) pa a = (List.range a.length).map fun i => moveCost * (pa.length + i + 1) := by
  induction a with
  | nil => intro pa; rfl
  | cons x a ih =>
    intro pa
    rw [prefs, ih]
    simp only [E_nil', List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]; congr 1; omega

/-- For two texts cut to `a'` and `b'`: the least cost of `a` and `b` if that is at most `max_cost`; something over `max_cost` if it is over it; but
`max_cost + 1`, whatever the distance is, if both `a'` and `b'` have characters and one of them has more than 40. -/
def LevSpec (f : (Nat → T) → T → T → Int → Int) : Prop := ∀ (lower : Nat → T) (a b : T) (m : Int), ∃ p a' b' q d, a = p ++ a' ++ q ∧ b = p ++ b' ++ q ∧
  (a' = [] ∨ b' = [] ∨ (a'.head? ≠ b'.head? ∧ a'.getLast? ≠ b'.getLast?)) ∧ Dist lower a b d ∧
  if a' ≠ [] ∧ b' ≠ [] ∧ (40 < a'.length ∨ 40 < b'.length) then f lower a b m = m + 1
  else ((d : Int) ≤ m → f lower a b m = d) ∧ (m < d → m < f lower a b m)
end

/-- Nothing for the same character, 1 for another case of it, 2 for any other. -/
def SubSpec (f : (Nat → T) → Nat → Nat → Nat) : Prop := ∀ lower x y, (x = y → f lower x y = 0) ∧ (x ≠ y → lower x = lower y → f lower x y = 1) ∧ (lower x ≠ lower y → f lower x y = 2)
theorem subSpec : SubSpec subCost := fun lower x y => ⟨fun h => by simp [subCost, h], fun h h' => by simp [subCost, h, h', caseCost], fun h => by
  have : x ≠ y := fun e => h (by rw [e])
  simp [subCost, this, h, moveCost]⟩
def LevLaw : Prop := SubSpec subCost ∧ LevSpec levenshtein

theorem trimPost_split (a b : T) : ∃ q, a = (trimPost a b).1 ++ q ∧ b = (trimPost a b).2 ++ q ∧
    ((trimPost a b).1 = [] ∨ (trimPost a b).2 = [] ∨ (trimPost a b).1.getLast? ≠ (trimPost a b).2.getLast?) := by
  obtain ⟨p, h1, h2, h3⟩ := trimPre_split a.reverse b.reverse
  refine ⟨p.reverse, ?_, ?_, ?_⟩
  · have := congrArg List.reverse h1; simpa [trimPost] using this
  · have := congrArg List.reverse h2; simpa [trimPost] using this
  · unfold trimPost; dsimp only
    rcases h3 with h | h | h
    · exact .inl (by rw [h]; rfl)
    · exact .inr (.inl (by rw [h]; rfl))
    · exact .inr (.inr (by rwa [List.getLast?_reverse, List.getLast?_reverse]))
theorem head_append {a : T} (h : a ≠ []) (q : T) : (a ++ q).head? = a.head? := by cases a with | nil => exact absurd rfl h | cons => rfl

theorem levSpec : LevSpec levenshtein := by
  intro lower a b m
  obtain ⟨p, h1, h2, h3⟩ := trimPre_split a b
  obtain ⟨q, h4, h5, h6⟩ := trimPost_split (trimPre a b).1 (trimPre a b).2
  have he : E lower (trimPost (trimPre a b).1 (trimPre a b).2).1 (trimPost (trimPre a b).1 (trimPre a b).2).2 = E lower a b := by rw [trimPost_E, trimPre_E]
  refine ⟨p, (trimPost (trimPre a b).1 (trimPre a b).2).1, (trimPost (trimPre a b).1 (trimPre a b).2).2, q, E lower a b, ?_, ?_, ?_, E_dist lower a b, ?_⟩
  · rw [List.append_assoc, ← h4]; exact h1
  · rw [List.append_assoc, ← h5]; exact h2
  · generalize trimPost (trimPre a b).1 (trimPre a b).2 = r at *
    by_cases ha : r.1 = []; · exact .inl ha
    by_cases hb : r.2 = []; · exact .inr (.inl hb)
    refine .inr (.inr ⟨?_, ?_⟩)
    · rcases h3 with h | h | h
      · rw [h] at h4; simp at h4; exact absurd h4.1 ha
      · rw [h] at h5; simp at h5; exact absurd h5.1 hb
      · rwa [h4, h5, head_append ha, head_append hb] at h
    · rcases h6 with h | h | h
      · exact absurd h ha
      · exact absurd h hb
      · exact h
  · unfold levenshtein
    by_cases hab : a = b
    · subst hab
      have h0 : E lower a a = 0 := Nat.le_antisymm (E_le lower (by
        have : ∀ a : T, Edit lower a a 0 := fun a => by
          induction a with
          | nil => exact .nil
          | cons x a ih => have := Edit.sub (lower := lower) x x ih; rwa [subCost_self] at this
        exact this a)) (Nat.zero_le _)
      have ht : trimPre a a = ([], []) := by clear h1 h2 h3 h4 h5 h6 he h0; induction a with
        | nil => rfl
        | cons x a ih => rw [trimPre, if_pos rfl]; exact ih
      simp only [ht, h0, if_true]
      have : trimPost [] [] = ([], []) := rfl
      simp only [this, ne_eq, not_true, false_and, if_false]
      exact ⟨fun _ => rfl, fun h => h⟩
    · simp only [hab, if_false]
      generalize trimPost (trimPre a b).1 (trimPre a b).2 = r at *
      obtain ⟨a', b'⟩ := r
      dsimp only at he ⊢
      rw [← he]
      by_cases hn : a' = [] ∨ b' = []
      · have hx : E lower a' b' = moveCost * (a'.length + b'.length) := by
          rcases hn with rfl | rfl
          · rw [E_nil]; simp
          · rw [E_nil']; simp
        have : ¬(a' ≠ [] ∧ b' ≠ [] ∧ (40 < a'.length ∨ 40 < b'.length)) := fun ⟨h1, h2, _⟩ => hn.elim h1 h2
        simp only [hn, this, if_true, if_false, hx]
        exact ⟨fun _ => trivial, fun h => h⟩
      · simp only [hn, if_false]
        rw [not_or] at hn
        by_cases hl : 40 < a'.length ∨ 40 < b'.length
        · have hl' : a'.length > maxString ∨ b'.length > maxString := hl
          simp only [hl, hl', hn.1, hn.2, ne_eq, not_false_iff, true_and, if_true]
        · have hl' : ¬(a'.length > maxString ∨ b'.length > maxString) := hl
          simp only [hl, hl', and_false, if_false]
          have key : ∀ a b : T, a ≠ [] → b ≠ [] → a.length ≤ 40 → b.length ≤ 40 → 
              let r := if (((b.length - a.length) * moveCost : Nat) : Int) > m then m + 1 else rows lower a m b 0 ((List.range a.length).map fun i => moveCost * (i + 1)) 0
              ((E lower a b : Int) ≤ m → r = E lower a b) ∧ (m < E lower a b → m < r) := by
            intro a b ha hb h1 h2
            dsimp only
            split
            · rename_i h
              have := E_len lower a b
              have hh : (b.length - a.length) * moveCost ≤ E lower a b := by unfold moveCost at *; omega
              exact ⟨fun h => by omega, fun _ => by omega⟩
            · have := rows_spec lower a ha m b [] 0 (by unfold moveCost maxsize; simp only [List.length_nil]; omega) fun h => ?_
              · rw [prefs_first] at this
                simpa [E_reverse] using this
              · exact absurd h hb
          rw [not_or] at hl
          split
          · have := key b' a' hn.2 hn.1 (by omega) (by omega); rwa [E_symm] at this
          · exact key a' b' hn.1 hn.2 (by omega) (by omega)

theorem levLaw_proven : LevLaw := ⟨subSpec, levSpec⟩

/-! ### Functions that are wrong -/
/-- That it is the distance for all texts: one of 42 characters is refused although the distance is small. -/
def LevAlways : Prop := ∀ (lower : Nat → T) (a b : T) (m : Int) (d : Nat), Dist lower a b d → (d : Int) ≤ m → levenshtein lower a b m = d
theorem levAlways_refuted : ¬LevAlways := by
  intro h
  let a : T := 1 :: List.replicate 40 0 ++ [1]
  let b : T := 2 :: List.replicate 40 0 ++ [2]
  have := h (fun c => [c]) a b 4 (E (fun c => [c]) a b) (E_dist _ _ _)
  have h1 : E (fun c => [c]) a b ≤ 4 := by
    refine E_le _ (n := 4) ?_
    have hr : ∀ n, Edit (fun c => [c]) (List.replicate n 0 ++ [1]) (List.replicate n 0 ++ [2]) 2 := by
      intro n; induction n with
      | zero => exact .sub 1 2 .nil
      | succ n ih => exact .sub 0 0 ih
    exact .sub 1 2 (hr 40)
  have h2 := this (by omega)
  have h3 : levenshtein (fun c => [c]) a b 4 = 5 := by decide +kernel
  omega

/-- No limit for the case; the ends of the matrix exchanged; no difference between the cases. -/
theorem sub_wrong : ¬SubSpec (fun _ x y => if x = y then 0 else 2) ∧ ¬SubSpec (fun l x y => if l x = l y then 0 else 2) ∧ ¬SubSpec (fun l x y => if x = y then 0 else if l x = l y then 2 else 1) :=
  ⟨fun h => absurd ((h (fun _ => []) 1 2).2.1 (by decide) rfl) (by decide), fun h => absurd ((h (fun _ => []) 1 2).2.1 (by decide) rfl) (by decide), fun h => absurd ((h (fun _ => []) 1 2).2.1 (by decide) rfl) (by decide)⟩
/-- What `LevSpec` says for two texts with one character each, which differ: 2, or something over `m`. -/
theorem lev_one {f : (Nat → T) → T → T → Int → Int} (h : LevSpec f) (m : Int) : (2 ≤ m → f (fun c => [c]) [1] [2] m = 2) ∧ (m < 2 → m < f (fun c => [c]) [1] [2] m) := by
  obtain ⟨p, a', b', q, d, h1, h2, _, h4, h5⟩ := h (fun c => [c]) [1] [2] m
  have hd : d = 2 := (h4.unique _ (E_dist _ [1] [2])).trans (by decide +kernel)
  have l1 : a'.length ≤ 1 := by have := congrArg List.length h1; simp at this; omega
  have l2 : b'.length ≤ 1 := by have := congrArg List.length h2; simp at this; omega
  rw [if_neg (by rintro ⟨_, _, h⟩; omega)] at h5
  subst hd; exact h5
/-- Always over the limit; the number of edits and not their cost; never over the limit. -/
theorem lev_wrong : ¬LevSpec (fun _ _ _ m => m + 1) ∧ ¬LevSpec (fun l a b m => levenshtein l a b m / 2) ∧ ¬LevSpec (fun l a b m => min m (levenshtein l a b m)) :=
  ⟨fun h => absurd ((lev_one h 2).1 (by decide)) (by decide), fun h => absurd ((lev_one h 2).1 (by decide)) (by decide +kernel), fun h => absurd ((lev_one h 1).2 (by decide)) (by decide +kernel)⟩
end PyLean.TextLibs.Tb
