import PyLean.TextLibs.Pun.Model

/-! Lib/encodings/punycode.py: what each function gives for every argument, in terms that do not follow its loops where there are such terms. -/

namespace PyLean.TextLibs.Pun

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- At says what the answer is, and p gives it. -/
def Law {α β : Type} (At : α → β → Prop) (p : α → β) : Prop := ∀ a r, At a r ↔ r = p a
theorem wrong {α β : Type} {At : α → β → Prop} {p q : α → β} (h : Law At p) (a : α) (d : q a ≠ p a) : ¬Law At q := fun k => d ((h a _).1 ((k a _).2 rfl))

/-! ### segregate -/
/-- base: the ASCII characters in their order; extended: the other ones, each once, in the order of their numbers -/
def SegregateAt (s : T) (r : List Nat × List Nat) : Prop := r.1 = s.filter (· < 128) ∧ r.2.Pairwise (· < ·) ∧ ∀ c, c ∈ r.2 ↔ c ∈ s ∧ 128 ≤ c
theorem mem_ins {x c : Nat} : ∀ {l : List Nat}, c ∈ ins x l ↔ c = x ∨ c ∈ l
  | [] => by simp [ins]
  | y :: l => by unfold ins; split <;> simp [mem_ins (l := l)]; grind
theorem ins_sorted {x : Nat} : ∀ {l : List Nat}, l.Pairwise (· < ·) → x ∉ l → (ins x l).Pairwise (· < ·)
  | [], _, _ => by simp [ins]
  | y :: l, h, n => by
    unfold ins; rw [List.pairwise_cons] at h; split
    · rw [List.pairwise_cons, List.pairwise_cons]; exact ⟨fun c m => by rcases List.mem_cons.1 m with rfl | m <;> grind, h⟩
    · rw [List.pairwise_cons]; exact ⟨fun c m => by rcases mem_ins.1 m with rfl | m <;> grind, ins_sorted h.2 (by grind)⟩
theorem sorted_all : ∀ {l : List Nat}, l.Nodup → (l.foldr ins []).Pairwise (· < ·) ∧ ∀ c, c ∈ l.foldr ins [] ↔ c ∈ l
  | [], _ => by simp
  | x :: l, h => by
    rw [List.nodup_cons] at h; have k := sorted_all h.2
    exact ⟨ins_sorted k.1 (by rw [k.2]; exact h.1), fun c => by rw [List.foldr_cons, mem_ins, k.2, List.mem_cons]⟩
theorem sorted_one : ∀ {l m : List Nat}, l.Pairwise (· < ·) → m.Pairwise (· < ·) → (∀ c, c ∈ l ↔ c ∈ m) → l = m
  | [], [], _, _, _ => rfl
  | [], y :: m, _, _, h => absurd ((h y).2 (by simp)) (by simp)
  | x :: l, [], _, _, h => absurd ((h x).1 (by simp)) (by simp)
  | x :: l, y :: m, a, b, h => by
    rw [List.pairwise_cons] at a b
    have e : x = y := by have h1 := h x; have h2 := h y; grind
    subst e; rw [sorted_one a.2 b.2 fun c => by have h1 := h c; grind]
theorem segregateL_eq : ∀ (s : T) (b e : List Nat), e.Nodup → ∃ e', segregateL s (b, e) = (b ++ s.filter (· < 128), e') ∧ e'.Nodup ∧ ∀ c, c ∈ e' ↔ c ∈ e ∨ c ∈ s ∧ 128 ≤ c
  | [], b, e, h => ⟨e, by simp [segregateL], h, by simp⟩
  | c :: s, b, e, h => by
    unfold segregateL; by_cases q : c < 128
    · obtain ⟨e', g, n, m⟩ := segregateL_eq s (b ++ [c]) e h
      exact ⟨e', by simp [q, g], n, fun d => by rw [m]; grind⟩
    · obtain ⟨e', g, n, m⟩ := segregateL_eq s b (if c ∈ e then e else e ++ [c]) (by split; exact h; rw [List.nodup_append]; grind)
      exact ⟨e', by simp [q, g], n, fun d => by rw [m]; grind⟩
theorem segregate_at (s : T) : SegregateAt s (segregate s) := by
  obtain ⟨e, g, n, m⟩ := segregateL_eq s [] [] (by simp)
  unfold SegregateAt segregate; rw [g]; have k := sorted_all n
  exact ⟨by simp, k.1, fun c => by simp only []; rw [k.2, m]; simp⟩
theorem segregate_law : Law SegregateAt segregate := fun s r => ⟨fun h => by
  have k := segregate_at s; exact Prod.ext (h.1.trans k.1.symm) (sorted_one h.2.1 k.2.1 fun c => by rw [h.2.2, k.2.2]), fun h => h ▸ segregate_at s⟩

/-! ### selective_len and selective_find -/
def SelectiveLenAt (a : T × Int) (n : Int) : Prop := n = a.1.countP fun (c : Nat) => (c : Int) < a.2
theorem selLenL_eq (m : Int) : ∀ (s : T) (n : Int), selLenL m s n = n + s.countP fun (c : Nat) => (c : Int) < m
  | [], n => by simp [selLenL]
  | c :: s, n => by unfold selLenL; rw [selLenL_eq m s, List.countP_cons]; by_cases h : (c : Int) < m <;> simp [h] <;> omega
theorem selectiveLen_law : Law SelectiveLenAt fun a => selectiveLen a.1 a.2 := fun a n => by unfold SelectiveLenAt selectiveLen; simp [selLenL_eq]
/-- a: str, char, index, pos. The characters behind pos are l. Without a char in l the answer is (-1, -1). With u before the first one, index has grown by the number of characters of u that are less than char, and by 1. -/
def SelectiveFindAt (a : T × Nat × Int × Int) (r : Res (Int × Int)) : Prop :=
  (ahead a.1 (a.2.2.2 + 1) = none → r = .error (.exc "IndexError" (cs "string index out of range"))) ∧
  ∀ l, ahead a.1 (a.2.2.2 + 1) = some l → (a.2.1 ∉ l → r = .ok (-1, -1)) ∧ ∀ u v, l = u ++ a.2.1 :: v → a.2.1 ∉ u → r = .ok (a.2.2.1 + u.countP (· < a.2.1) + 1, a.2.2.2 + u.length + 1)
theorem findL_none {c : Nat} : ∀ {l : List Nat} {i p : Int}, c ∉ l → findL c l i p = (-1, -1)
  | [], _, _, _ => rfl
  | x :: l, i, p, h => by unfold findL; rw [if_neg (by grind)]; split <;> exact findL_none (by grind)
theorem findL_some {c : Nat} {v : List Nat} : ∀ {u : List Nat} {i p : Int}, c ∉ u → findL c (u ++ c :: v) i p = (i + u.countP (· < c) + 1, p + u.length + 1)
  | [], i, p, _ => by simp [findL]
  | x :: u, i, p, h => by
    rw [List.cons_append]; unfold findL; rw [if_neg (by grind)]
    split <;> rw [findL_some (by grind)] <;> simp_all [List.countP_cons] <;> omega
theorem selectiveFind_law : Law SelectiveFindAt fun a => selectiveFind a.1 a.2.1 a.2.2.1 a.2.2.2 := fun ⟨s, c, i, p⟩ r => by
  unfold SelectiveFindAt selectiveFind; dsimp only
  cases h : ahead s (p + 1) with
  | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun l e => (nomatch e)⟩⟩
  | some l =>
    dsimp only; constructor
    · intro g; have g := g.2 l rfl
      by_cases m : c ∈ l
      · obtain ⟨u, v, e, n⟩ := List.eq_append_cons_of_mem m; rw [g.2 u v e n, e, findL_some n]
      · rw [g.1 m, findL_none m]
    · intro g; refine ⟨fun e => (nomatch e), fun l' e => ?_⟩; cases e
      exact ⟨fun n => by rw [g, findL_none n], fun u v e n => by rw [g, e, findL_some n]⟩
/-- For a pos that selective_find() gave, or -1, the characters behind pos are those of str. -/
theorem ahead_of {s : List Nat} {p : Int} (h : -1 ≤ p) (k : p < s.length ∨ p = -1) : ahead s (p + 1) = some (s.drop (p + 1).toNat) := by
  unfold ahead; rw [if_pos (by omega), if_pos (by omega)]

/-! ### insertion_unsort -/
/-- For each c in a text, how many characters up to c stand before it; n of them were before the text. -/
def places (c : Nat) : List Nat → Int → List Int
  | [], _ => []
  | x :: l, n => if x = c then n :: places c l (n + 1) else if x < c then places c l (n + 1) else places c l n
/-- How many numbers lie between each one and the one before it -/
def gaps : Int → List Int → List Int
  | _, [] => []
  | o, q :: l => (q - o - 1) :: gaps q l
/-- d is added to the first one. -/
def more (d : Int) : List Int → List Int
  | [] => []
  | x :: l => (d + x) :: l
/-- The deltas of the characters of l, where old is the one before them and o the place of its last one -/
def deltasOf (s : T) : List Nat → Nat → Int → List Int
  | [], _, _ => []
  | c :: l, old, o => more (((s.countP (· < c) : Nat) + 1) * (c - old)) (gaps o (places c s 0)) ++ deltasOf s l c ((places c s 0).getLastD o)
def InsertionUnsortAt (a : T × List Nat) (r : Res (List Int)) : Prop := r = .ok (deltasOf a.1 a.2 128 (-1))
theorem places_cons (c x : Nat) (l : List Nat) (n : Int) : places c (x :: l) n = if x = c then n :: places c l (n + 1) else if x < c then places c l (n + 1) else places c l n := rfl
theorem find_places {c : Nat} : ∀ {l : List Nat} {i p : Int}, -1 ≤ i → (places c l (i + 1) = [] ∧ findL c l i p = (-1, -1)) ∨
    ∃ u v j, l = u ++ v ∧ 0 < u.length ∧ 0 ≤ j ∧ places c l (i + 1) = j :: places c v (j + 1) ∧ findL c l i p = (j, p + u.length)
  | [], _, _, _ => .inl ⟨rfl, rfl⟩
  | x :: l, i, p, h => by
    rw [places_cons]; unfold findL
    by_cases e : x = c
    · rw [if_pos e, if_pos e]; exact .inr ⟨[x], l, i + 1, rfl, by simp, by omega, rfl, by simp⟩
    · rw [if_neg e, if_neg e]; split
      · rcases find_places (c := c) (l := l) (i := i + 1) (p := p + 1) (by omega) with k | ⟨u, v, j, k, _, a, b, d⟩
        · exact .inl k
        · exact .inr ⟨x :: u, v, j, by simp [k], by simp, a, b, by rw [d]; simp; omega⟩
      · rcases find_places (c := c) (l := l) (i := i) (p := p + 1) h with k | ⟨u, v, j, k, _, a, b, d⟩
        · exact .inl k
        · exact .inr ⟨x :: u, v, j, by simp [k], by simp, a, b, by rw [d]; simp; omega⟩
theorem more_zero (l : List Int) : more 0 l = l := by cases l <;> simp [more]
theorem unsortC_eq {c : Nat} : ∀ {n : Nat} {u l : List Nat} {i d o : Int} {r : List Int}, l.length < n → -1 ≤ i →
    unsortC (u ++ l) c n i (u.length - 1) d r o = .ok (r ++ more d (gaps o (places c l (i + 1))), (places c l (i + 1)).getLastD o)
  | 0, _, _, _, _, _, _, h, _ => by omega
  | n + 1, u, l, i, d, o, r, h, k => by
    unfold unsortC selectiveFind
    rw [ahead_of (by omega) (by simp; omega)]
    have e : ((u.length : Int) - 1 + 1).toNat = u.length := by omega
    rw [e, List.drop_left]; dsimp only
    rcases find_places (c := c) (l := l) (i := i) (p := u.length - 1) k with ⟨a, b⟩ | ⟨u', v, j, a, b, f, g, q⟩
    · rw [a, b]; simp [more, gaps]
    · rw [q, g]; dsimp only; rw [if_neg (by omega)]
      have z : (u.length : Int) - 1 + u'.length = ((u ++ u').length : Nat) - 1 := by simp; omega
      rw [a, ← List.append_assoc, z, unsortC_eq (by have := congrArg List.length a; simp at this; omega) (by omega), more_zero]
      simp only [gaps, more, List.append_assoc, List.cons_append, List.nil_append]
      cases w : places c v (j + 1) with
      | nil => simp; omega
      | cons y m => simp [List.getLastD, List.getLast?_cons]; omega
theorem unsortL_eq {s : T} : ∀ {l : List Nat} {old : Nat} {r : List Int} {o : Int}, unsortL s l old r o = .ok (r ++ deltasOf s l old o)
  | [], _, _, _ => by simp [unsortL, deltasOf]
  | c :: l, old, r, o => by
    unfold unsortL deltasOf
    have h := unsortC_eq (c := c) (n := s.length + 1) (u := []) (l := s) (i := -1) (d := (selectiveLen s c + 1) * (c - old)) (o := o) (r := r) (by omega) (by omega)
    simp only [List.nil_append, List.length_nil] at h
    rw [show ((0 : Nat) : Int) - 1 = -1 from rfl] at h
    rw [h]; dsimp only; rw [unsortL_eq]; simp [selectiveLen, selLenL_eq]
theorem insertionUnsort_law : Law InsertionUnsortAt fun a => insertionUnsort a.1 a.2 := fun a r => by
  have h := unsortL_eq (s := a.1) (l := a.2) (old := 128) (r := []) (o := -1)
  unfold InsertionUnsortAt insertionUnsort; dsimp only; exact Iff.of_eq (by rw [show ((0x80 : Int)) = ((128 : Nat) : Int) from rfl, h]; simp)

/-! ### T, adapt and the numbers of variable length -/
def TAt (a : Int × Int) (r : Int) : Prop := r = max 1 (min 26 (36 * (a.1 + 1) - a.2))
theorem tee_law : Law TAt fun a => tee a.1 a.2 := fun a r => by
  have : tee a.1 a.2 = max 1 (min 26 (36 * (a.1 + 1) - a.2)) := by unfold tee; dsimp only; split <;> (try split) <;> omega
  unfold TAt; dsimp only; rw [this]
theorem tee_range (j b : Int) : 1 ≤ tee j b ∧ tee j b ≤ 26 := by unfold tee; dsimp only; split <;> (try split) <;> omega
/-- k is the first number for which x / 35 ** k, rounded down, is at most 455. -/
def Rounds (x : Int) (k : Nat) : Prop := x / 35 ^ k ≤ 455 ∧ ∀ m, m < k → 455 < x / 35 ^ m
/-- a: delta, first, numchars. x is delta // 700 or delta // 2 and its numchars-th part more. -/
def AdaptAt (a : Int × Bool × Int) (r : Res Int) : Prop :=
  let d := if a.2.1 then a.1 / 700 else a.1 / 2
  (a.2.2 = 0 → r = .error divZero) ∧ (a.2.2 ≠ 0 → ∀ k, Rounds (d + d.fdiv a.2.2) k → let q := (d + d.fdiv a.2.2) / 35 ^ k; (q = -38 → r = .error divZero) ∧ (q ≠ -38 → r = .ok (36 * k + (36 * q).fdiv (q + 38))))
theorem adaptL_eq : ∀ {n : Nat} {x k : Int}, x.toNat ≤ n → ∃ m, Rounds x m ∧ adaptL n x k = (x / 35 ^ m, k + 36 * m)
  | 0, x, k, h => ⟨0, ⟨by simp; omega, by simp⟩, by simp [adaptL]⟩
  | n + 1, x, k, h => by
    unfold adaptL; split
    · obtain ⟨m, ⟨a, b⟩, c⟩ := adaptL_eq (n := n) (x := x / 35) (k := k + 36) (by omega)
      have e : ∀ m : Nat, x / 35 ^ (m + 1) = x / 35 / 35 ^ m := fun m => by rw [Int.pow_succ', Int.ediv_ediv_of_nonneg (by omega)]
      refine ⟨m + 1, ⟨by rw [e]; exact a, fun i hi => ?_⟩, by rw [c, e]; congr 1; omega⟩
      cases i with
      | zero => simpa using ‹x > 455›
      | succ i => rw [e]; exact b i (by omega)
    · exact ⟨0, ⟨by simp; omega, by simp⟩, by simp⟩
theorem rounds_one {x : Int} {k m : Nat} (a : Rounds x k) (b : Rounds x m) : k = m := by
  rcases Nat.lt_trichotomy k m with h | h | h
  · have := b.2 k h; have := a.1; omega
  · exact h
  · have := a.2 m h; have := b.1; omega
theorem adapt_law : Law AdaptAt fun a => adapt a.1 a.2.1 a.2.2 := fun ⟨d, f, n⟩ r => by
  unfold AdaptAt adapt floordiv; dsimp only
  generalize (if f = true then d / 700 else d / 2) = d
  by_cases h : n = 0
  · subst h; exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun e => absurd rfl e⟩⟩
  · simp only [if_neg h, bind, Except.bind]
    obtain ⟨m, a, b⟩ := adaptL_eq (k := 0) (Nat.le_refl (d + d.fdiv n).toNat)
    rw [b]; dsimp only
    have key : ∀ k, Rounds (d + d.fdiv n) k → k = m := fun k h => rounds_one h a
    by_cases z : (d + d.fdiv n) / 35 ^ m = -38
    · rw [if_pos (by omega)]
      exact ⟨fun g => (g.2 h m a).1 z, fun g => ⟨fun e => absurd e h, fun _ k j => by cases key k j; exact ⟨fun _ => g, fun e => absurd z e⟩⟩⟩
    · rw [if_neg (by omega)]
      have e : ∀ x : Int, (pure (0 + 36 * (m : Int) + x) : Res Int) = .ok (36 * m + x) := fun x => by rw [Int.zero_add]; rfl
      dsimp only; rw [e]
      exact ⟨fun g => (g.2 h m a).2 z, fun g => ⟨fun e => absurd e h, fun _ k j => by cases key k j; exact ⟨fun e => absurd e z, fun _ => g⟩⟩⟩

instance {α : Type} [DecidableEq α] : DecidableEq (Res α)
  | .ok a, .ok b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (by cases e; rfl)
  | .error a, .error b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (by cases e; rfl)
  | .ok _, .error _ => isFalse fun e => nomatch e
  | .error _, .ok _ => isFalse fun e => nomatch e
/-- digits[i] for an index that is in the range of the digits -/
def dig (i : Int) : Nat := digits.getD i.toNat 0
theorem digitAt_eq {i : Int} (h : 0 ≤ i) (k : i < 36) : digitAt i = .ok (dig i) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  have : ∀ n : Nat, n < 36 → digitAt n = .ok (dig n) := by decide
  exact this n (by omega)
/-- The digits of a number: each but the last one is at least its threshold T(j, bias), and the last one is less. -/
def Ends (b : Int) : Int → List Int → Prop
  | _, [] => False
  | j, [d] => 0 ≤ d ∧ d < tee j b
  | j, d :: l => tee j b ≤ d ∧ d < 36 ∧ Ends b (j + 1) l
/-- The number that the digits stand for: a digit weighs 36 - T(j, bias) times more than the one before it. -/
def val (b : Int) : Int → List Int → Int
  | _, [] => 0
  | j, d :: l => d + (36 - tee j b) * val b (j + 1) l
/-- a: N and bias. -/
def GenerateIntegerAt (a : Int × Int) (r : Res (List Nat)) : Prop :=
  (a.1 < 0 → r = match digitAt a.1 with | .ok d => .ok [d] | .error e => .error e) ∧ (0 ≤ a.1 → ∃ ds, Ends a.2 0 ds ∧ val a.2 0 ds = a.1 ∧ r = .ok (ds.map dig))
theorem ends_cons {b j d : Int} {l : List Int} (h : l ≠ []) : Ends b j (d :: l) ↔ tee j b ≤ d ∧ d < 36 ∧ Ends b (j + 1) l := by
  cases l with | nil => exact absurd rfl h | cons x l => exact Iff.rfl
theorem ends_ne {b j : Int} {l : List Int} (h : Ends b j l) : l ≠ [] := by rintro rfl; exact h
theorem val_nonneg {b : Int} : ∀ {l : List Int} {j : Int}, Ends b j l → 0 ≤ val b j l
  | [d], j, h => by simpa [val] using h.1
  | d :: e :: l, j, h => by
    have k := val_nonneg h.2.2; have t := tee_range j b; have := h.1
    unfold val; have := Int.mul_nonneg (show 0 ≤ 36 - tee j b by omega) k; omega
theorem ends_one {b : Int} : ∀ {l m : List Int} {j : Int}, Ends b j l → Ends b j m → val b j l = val b j m → l = m
  | [], _, _, h, _, _ => h.elim
  | _, [], _, _, h, _ => h.elim
  | [d], [e], j, _, _, v => by simpa [val] using v
  | [d], e :: f :: m, j, h, k, v => by
    have n := Int.mul_nonneg (show 0 ≤ 36 - tee j b by have := tee_range j b; omega) (val_nonneg k.2.2)
    have := h.2; have := k.1; rw [val, val, val] at v; omega
  | e :: f :: m, [d], j, k, h, v => by
    have n := Int.mul_nonneg (show 0 ≤ 36 - tee j b by have := tee_range j b; omega) (val_nonneg k.2.2)
    have := h.2; have := k.1; rw [val] at v; conv at v => rhs; rw [val, val]
    omega
  | d :: d' :: l, e :: e' :: m, j, h, k, v => by
    rw [val] at v; conv at v => rhs; rw [val]
    have t := tee_range j b
    have q : ∀ x y : Int, tee j b ≤ x → x < 36 → (x - tee j b + (36 - tee j b) * y) % (36 - tee j b) = x - tee j b ∧ (x - tee j b + (36 - tee j b) * y) / (36 - tee j b) = y := fun x y a c =>
      ⟨by rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega), by rw [Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]; omega⟩
    have a := q d (val b (j + 1) (d' :: l)) h.1 h.2.1
    have c := q e (val b (j + 1) (e' :: m)) k.1 k.2.1
    have z : d - tee j b + (36 - tee j b) * val b (j + 1) (d' :: l) = e - tee j b + (36 - tee j b) * val b (j + 1) (e' :: m) := by omega
    rw [z] at a
    rw [show d = e by omega, ends_one h.2.2 k.2.2 (a.2.symm.trans c.2)]
theorem genL_eq {b : Int} : ∀ {n : Nat} {v j : Int} {r : List Nat}, 0 ≤ v → v < n → ∃ ds, Ends b j ds ∧ val b j ds = v ∧ genL b n v j r = .ok (r ++ ds.map dig)
  | 0, v, _, _, h, k => by omega
  | n + 1, v, j, r, h, k => by
    unfold genL; dsimp only; have t := tee_range j b
    split
    · exact ⟨[v], ⟨h, by assumption⟩, by simp [val], by rw [digitAt_eq h (by omega)]; rfl⟩
    · have m0 := Int.emod_nonneg (v - tee j b) (show 36 - tee j b ≠ 0 by omega)
      have m1 := Int.emod_lt_of_pos (v - tee j b) (show 0 < 36 - tee j b by omega)
      have q0 : 0 ≤ (v - tee j b) / (36 - tee j b) := Int.ediv_nonneg (by omega) (by omega)
      have q1 : (v - tee j b) / (36 - tee j b) ≤ v - tee j b := Int.ediv_le_self _ (by omega)
      have e := Int.emod_add_mul_ediv (v - tee j b) (36 - tee j b)
      rw [digitAt_eq (by omega) (by omega)]; dsimp only
      obtain ⟨ds, a, c, f⟩ := genL_eq (b := b) (n := n) (v := (v - tee j b) / (36 - tee j b)) (j := j + 1) (r := r ++ [dig (tee j b + (v - tee j b) % (36 - tee j b))]) q0 (by omega)
      exact ⟨(tee j b + (v - tee j b) % (36 - tee j b)) :: ds, (ends_cons (ends_ne a)).2 ⟨by omega, by omega, a⟩, by rw [val, c]; omega, by rw [f]; simp⟩
theorem generateInteger_law : Law GenerateIntegerAt fun a => generateInteger a.1 a.2 := fun ⟨v, b⟩ r => by
  unfold GenerateIntegerAt generateInteger; dsimp only
  by_cases h : v < 0
  · have e : genL b (v.toNat + 1) v 0 [] = match digitAt v with | .ok d => .ok [d] | .error e => .error e := by
      unfold genL; dsimp only; rw [if_pos (by have := tee_range 0 b; omega)]; cases digitAt v <;> rfl
    rw [e]; exact ⟨fun g => g.1 h, fun g => ⟨fun _ => g, fun k => by omega⟩⟩
  · obtain ⟨ds, a, c, f⟩ := genL_eq (b := b) (n := v.toNat + 1) (v := v) (j := 0) (r := []) (by omega) (by omega)
    rw [f]; exact ⟨fun g => by obtain ⟨m, x, y, z⟩ := g.2 (by omega); rw [z, ends_one x a (y.trans c.symm)]; rfl, fun g => ⟨fun k => absurd k h, fun _ => ⟨ds, a, c, g⟩⟩⟩

/-! ### generate_integers and punycode_encode -/
/-- The deltas from the i-th one on, where bias is the one for the next number: each number is written with its bias, and adapt() gives the next bias from it, whether it is the first delta, and len + i + 1. The first exception ends it. -/
inductive Written (len : Int) : Nat → Int → List Int → Res (List Nat) → Prop
  | nil {i : Nat} {b} : Written len i b [] (.ok [])
  | badInt {i : Nat} {b d l e} : generateInteger d b = .error e → Written len i b (d :: l) (.error e)
  | badBias {i : Nat} {b d l s e} : generateInteger d b = .ok s → adapt d (i == 0) (len + i + 1) = .error e → Written len i b (d :: l) (.error e)
  | fail {i : Nat} {b d l s b' e} : generateInteger d b = .ok s → adapt d (i == 0) (len + i + 1) = .ok b' → Written len (i + 1) b' l (.error e) → Written len i b (d :: l) (.error e)
  | next {i : Nat} {b d l s b' t} : generateInteger d b = .ok s → adapt d (i == 0) (len + i + 1) = .ok b' → Written len (i + 1) b' l (.ok t) → Written len i b (d :: l) (.ok (s ++ t))
/-- a: baselen and deltas; the first bias is 72. -/
def GenerateIntegersAt (a : Int × List Int) (r : Res (List Nat)) : Prop := Written a.1 0 72 a.2 r
theorem written_eq {len : Int} {i b l x} (h : Written len i b l x) : ∀ r, intsL len l i b r = match x with | .ok t => .ok (r ++ t) | .error e => .error e := by
  induction h with
  | nil => intro r; simp [intsL]
  | badInt g => intro r; simp [intsL, g, bind, Except.bind]
  | badBias g a => intro r; simp [intsL, g, a, bind, Except.bind]
  | fail g a _ k => intro r; simp [intsL, g, a, bind, Except.bind, k]
  | next g a _ k => intro r; simp [intsL, g, a, bind, Except.bind, k]
theorem written_one {len : Int} {i b l r s} (h : Written len i b l r) (k : Written len i b l s) : r = s := by
  have e := (written_eq h []).symm.trans (written_eq k []); cases r <;> cases s <;> simp_all
theorem intsL_at {len : Int} : ∀ {l : List Int} {i b r}, ∃ x, Written len i b l x ∧ intsL len l i b r = match x with | .ok t => .ok (r ++ t) | .error e => .error e
  | [], i, b, r => ⟨_, .nil, by simp [intsL]⟩
  | d :: l, i, b, r => by
    unfold intsL; cases g : generateInteger d b with
    | error e => exact ⟨_, .badInt g, rfl⟩
    | ok s => cases a : adapt d (i == 0) (len + i + 1) with
      | error e => exact ⟨_, .badBias g a, by simp [bind, Except.bind, a]⟩
      | ok b' =>
        obtain ⟨x, h, k⟩ := intsL_at (len := len) (l := l) (i := i + 1) (b := b') (r := r ++ s)
        cases x with
        | error e => exact ⟨_, .fail g a h, by simp [bind, Except.bind, a, k]⟩
        | ok t => exact ⟨_, .next g a h, by simp [bind, Except.bind, a, k]⟩
theorem generateIntegers_law : Law GenerateIntegersAt fun a => generateIntegers a.1 a.2 := fun ⟨len, l⟩ r => by
  obtain ⟨x, h, k⟩ := intsL_at (len := len) (l := l) (i := 0) (b := 72) (r := [])
  have e : generateIntegers len l = x := by unfold generateIntegers; rw [k]; cases x <;> simp
  unfold GenerateIntegersAt; dsimp only; rw [e]; exact ⟨fun g => written_one g h, fun g => g ▸ h⟩

/-- No delta is negative. -/
theorem gaps_nonneg {c : Nat} : ∀ {l : List Nat} {n o : Int}, o < n → ∀ x ∈ gaps o (places c l n), 0 ≤ x
  | [], _, _, _, x, m => by simp [places, gaps] at m
  | y :: l, n, o, h, x, m => by
    rw [places_cons] at m; split at m
    · rw [gaps] at m; rcases List.mem_cons.1 m with rfl | m
      · omega
      · exact gaps_nonneg (by omega) x m
    · split at m
      · exact gaps_nonneg (by omega) x m
      · exact gaps_nonneg h x m
theorem places_last {c : Nat} : ∀ {l : List Nat} {n o : Int}, o < n → (places c l n).getLastD o < n + l.countP (· ≤ c) ∧ o ≤ (places c l n).getLastD o
  | [], n, o, h => by simp [places]; omega
  | y :: l, n, o, h => by
    rw [places_cons, List.countP_cons]; split
    · have k := places_last (c := c) (l := l) (n := n + 1) (o := n) (by omega)
      rw [List.getLastD_cons]; simp_all; omega
    · split
      · have k := places_last (c := c) (l := l) (n := n + 1) (o := o) (by omega)
        have : y ≤ c := by omega
        rw [if_pos (by simpa using this)]; omega
      · have k := places_last (c := c) (l := l) (n := n) (o := o) h
        have : ¬ y ≤ c := by omega
        rw [if_neg (by simpa using this)]; omega
/-- The gap to the first place is never less than -#(characters less than c) - 1, which the jump to c makes good. -/
theorem more_nonneg {d o n : Int} {c : Nat} : ∀ {l : List Nat}, 0 ≤ d → o < n + d → ∀ x ∈ more d (gaps o (places c l n)), 0 ≤ x := by
  intro l; induction l generalizing n with
  | nil => intro _ _ x m; simp [places, gaps, more] at m
  | cons y l ih =>
    intro hd h x m; rw [places_cons] at m; split at m
    · rw [gaps, more] at m; rcases List.mem_cons.1 m with rfl | m
      · omega
      · exact gaps_nonneg (by omega) x m
    · split at m
      · exact ih hd (by omega) x m
      · exact ih hd h x m
theorem deltas_nonneg {s : T} : ∀ {l : List Nat} {old : Nat} {o : Int}, l.Pairwise (· < ·) → (∀ c ∈ l, old ≤ c) → (o = -1 ∨ (∀ c ∈ l, old < c)) → o < s.countP (· ≤ old) → -1 ≤ o → (o = -1 ∨ o < s.countP (· ≤ old)) → ∀ x ∈ deltasOf s l old o, 0 ≤ x
  | [], _, _, _, _, _, _, _, _, x, m => by simp [deltasOf] at m
  | c :: l, old, o, p, h, j, k, q, _, x, m => by
    rw [List.pairwise_cons] at p
    rw [deltasOf] at m; rcases List.mem_append.1 m with m | m
    · have hc := h c (by simp)
      have hd : (0 : Int) ≤ ((s.countP (· < c) : Nat) + 1) * (c - old) := Int.mul_nonneg (by omega) (by omega)
      refine more_nonneg hd ?_ x m
      rcases j with rfl | j
      · omega
      · have hj := j c (by simp)
        have mono : s.countP (· ≤ old) ≤ s.countP (· < c) := List.countP_mono_left fun y _ e => by simp at *; omega
        have : ((s.countP (· < c) : Nat) + 1 : Int) * 1 ≤ ((s.countP (· < c) : Nat) + 1) * (c - old) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    · have g := places_last (c := c) (l := s) (n := 0) (o := -1) (by omega)
      have g' : (places c s 0).getLastD o < s.countP (· ≤ c) ∧ -1 ≤ (places c s 0).getLastD o := by
        cases w : places c s 0 with
        | nil =>
          have mono : s.countP (· ≤ old) ≤ s.countP (· ≤ c) := List.countP_mono_left fun y _ e => by have := h c (by simp); simp at *; omega
          simp; omega
        | cons a b => rw [w] at g; simp only [List.getLastD_cons] at g ⊢; omega
      exact deltas_nonneg p.2 (fun d m => Nat.le_of_lt (p.1 d m)) (.inr p.1) g'.1 g'.2 (.inr g'.1) x m
/-- Numbers that are not negative are written without an exception. -/
theorem adapt_fine {d n : Int} {f : Bool} (h : 0 ≤ d) (k : 0 < n) : ∃ b, adapt d f n = .ok b := by
  obtain ⟨m, a⟩ : ∃ m, Rounds ((if f then d / 700 else d / 2) + (if f then d / 700 else d / 2).fdiv n) m := (adaptL_eq (k := 0) (Nat.le_refl _)).imp fun _ h => h.1
  have l := ((adapt_law (d, f, n) _).2 rfl).2 (by show n ≠ 0; omega) m a
  refine ⟨_, l.2 ?_⟩
  have e : 0 ≤ (if f then d / 700 else d / 2) := by split <;> omega
  have q : 0 ≤ (if f then d / 700 else d / 2).fdiv n := Int.fdiv_nonneg e (by omega)
  have := Int.ediv_nonneg (show 0 ≤ (if f then d / 700 else d / 2) + (if f then d / 700 else d / 2).fdiv n by omega) (show (0 : Int) ≤ 35 ^ m from Int.le_of_lt (Int.pow_pos (by omega)))
  dsimp only; omega
theorem ints_fine {len : Int} (hl : 0 ≤ len) : ∀ {l : List Int} {i b}, (∀ d ∈ l, 0 ≤ d) → ∃ t, Written len i b l (.ok t)
  | [], _, _, _ => ⟨_, .nil⟩
  | d :: l, i, b, h => by
    have hd := h d (by simp)
    obtain ⟨ds, _, _, g⟩ := ((generateInteger_law (d, b) _).2 rfl).2 hd
    obtain ⟨b', a⟩ := adapt_fine (f := i == 0) hd (show 0 < len + i + 1 by omega)
    obtain ⟨t, k⟩ := ints_fine hl (l := l) (i := i + 1) (b := b') fun d m => h d (by simp [m])
    exact ⟨_, .next g a k⟩
/-- punycode_encode() of a text, which raises nothing: base is its ASCII characters, e their other ones, and ds the deltas of these. -/
def EncodesText (t : T) (r : Res (List Nat)) : Prop := ∃ b e ds z, SegregateAt t (b, e) ∧ InsertionUnsortAt (t, e) (.ok ds) ∧ GenerateIntegersAt (b.length, ds) (.ok z) ∧ r = .ok (if b = [] then z else b ++ [45] ++ z)
theorem encodeT_law : Law EncodesText encodeT := fun t r => by
  have h := segregate_at t
  have u : insertionUnsort t (segregate t).2 = .ok (deltasOf t (segregate t).2 128 (-1)) := ((insertionUnsort_law (t, _) _).2 rfl)
  have pos := deltas_nonneg (s := t) (o := -1) h.2.1 (fun c m => ((h.2.2 c).1 m).2) (.inl rfl) (by omega) (by omega) (.inl rfl)
  obtain ⟨z, w⟩ := ints_fine (len := ((segregate t).1.length : Nat)) (by omega) (i := 0) (b := 72) pos
  have g : generateIntegers (segregate t).1.length (deltasOf t (segregate t).2 128 (-1)) = .ok z := ((generateIntegers_law (_, _) _).1 w).symm
  have e : encodeT t = .ok (if (segregate t).1 = [] then z else (segregate t).1 ++ [45] ++ z) := by
    unfold encodeT; dsimp only; rw [u]; dsimp only [bind, Except.bind]; rw [g]; dsimp only; split <;> rfl
  rw [e]; refine ⟨?_, fun g' => ⟨_, _, _, _, h, rfl, w, g'⟩⟩
  rintro ⟨b, e, ds, z', a, c, d, f⟩
  have q := (segregate_law t _).1 a
  have qb : b = (segregate t).1 := congrArg Prod.fst q
  have qe : e = (segregate t).2 := congrArg Prod.snd q
  subst qb qe
  have : ds = deltasOf t (segregate t).2 128 (-1) := by unfold InsertionUnsortAt at c; cases c; rfl
  subst this; have := written_one d w; cases this; exact f
theorem nothing : encodeT [] = .ok [] := by decide
/-- punycode_encode(): bytes and a memoryview that are not empty, and what is no iterable, are a TypeError. -/
def EncodeAt (i : In) (r : Res (List Nat)) : Prop := match i with
  | .str t => EncodesText t r
  | .bytes [] => r = .ok []
  | .bytes (_ :: _) => r = .error (.exc "TypeError" (cs "ord() expected string of length 1, but int found"))
  | .view none => r = .error released
  | .view (some (_, 0)) => r = .ok []
  | .view (some (_, _ + 1)) => r = .error (.exc "TypeError" (cs "ord() expected string of length 1, but int found"))
  | .mmap none => r = .error (.exc "ValueError" (cs "mmap closed or invalid"))
  | .mmap (some (b, _)) => ((∀ c ∈ b, c < 128) → EncodesText b r) ∧ ((∃ c ∈ b, 128 ≤ c) → r = .error (.exc "TypeError" (cs "'<' not supported between instances of 'int' and 'bytes'")))
  | .array _ 0 => r = .ok []
  | .array _ (_ + 1) => r = .error (.exc "TypeError" (cs "ord() expected string of length 1, but int found"))
  | .other k => r = .error (.exc "TypeError" (cs "'" ++ cut 200 k ++ cs "' object is not iterable"))
theorem punycodeEncode_law : Law EncodeAt punycodeEncode := fun i r => by
  unfold EncodeAt punycodeEncode; split
  · exact encodeT_law _ r
  · exact Iff.of_eq (congrArg _ nothing.symm)
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.of_eq (congrArg _ nothing.symm)
  · exact Iff.rfl
  · exact Iff.rfl
  · rename_i b _; dsimp only; by_cases h : ∀ c ∈ b, c < 128
    · rw [if_pos h, ← encodeT_law b r]; exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, fun ⟨c, m, g⟩ => by have := h c m; omega⟩⟩
    · have g : ∃ c ∈ b, 128 ≤ c := by simpa using h
      rw [if_neg h]; exact ⟨fun k => k.2 g, fun k => ⟨fun n => absurd n h, fun _ => k⟩⟩
  · exact Iff.of_eq (congrArg _ nothing.symm)
  · exact Iff.rfl
  · exact Iff.rfl

/-! ### decode_generalized_number -/
/-- Every character of u is a digit that is at least its threshold, the first one that of j, so that the number goes on behind it. -/
def Goes (b : Int) : Int → List Nat → Prop
  | _, [] => True
  | j, c :: l => ∃ d, digitOf c = some d ∧ tee j b ≤ d ∧ Goes b (j + 1) l
def digitVals (u : List Nat) : List Int := u.map fun c => (digitOf c).getD 0
/-- a: extended, extpos, bias, errors. What stands from extpos on is u ++ v, where the number goes on behind each character of u. At the end, or at a character that is no digit, strict raises and another errors gives the next place and None. A digit below its threshold ends the number. -/
def DecodeNumberAt (a : List Nat × Int × Int × T) (r : Res (Int × Option Int)) : Prop :=
  ∀ u v, (ahead a.1 a.2.1).getD [] = u ++ v → Goes a.2.2.1 0 u →
    let p := a.2.1 + u.length
    (v = [] → r = if a.2.2.2 = cs "strict" then .error (raiseD (cs "punycode") a.1 p (p + 1) (cs "incomplete punycode string") false) else .ok (p + 1, none)) ∧
    ∀ c v', v = c :: v' →
      (digitOf c = none → r = if a.2.2.2 = cs "strict" then .error (raiseD (cs "punycode") a.1 p (p + 1) (cs "Invalid extended code point '" ++ cs (toString c) ++ cs "'") false) else .ok (p + 1, none)) ∧
      ∀ d, digitOf c = some d → d < tee u.length a.2.2.1 → r = .ok (p + 1, some (val a.2.2.1 0 (digitVals (u ++ [c]))))
/-- There is always such a u and v. -/
theorem goes_split (b : Int) : ∀ (l : List Nat) (j : Int), ∃ u v, l = u ++ v ∧ Goes b j u ∧ (v = [] ∨ ∃ c v', v = c :: v' ∧ (digitOf c = none ∨ ∃ d, digitOf c = some d ∧ d < tee (j + u.length) b))
  | [], _ => ⟨[], [], rfl, trivial, .inl rfl⟩
  | c :: l, j => by
    cases h : digitOf c with
    | none => exact ⟨[], c :: l, rfl, trivial, .inr ⟨c, l, rfl, .inl h⟩⟩
    | some d =>
      by_cases k : d < tee j b
      · exact ⟨[], c :: l, rfl, trivial, .inr ⟨c, l, rfl, .inr ⟨d, h, by simpa using k⟩⟩⟩
      · obtain ⟨u, v, e, g, q⟩ := goes_split b l (j + 1)
        refine ⟨c :: u, v, by rw [e]; rfl, ⟨d, h, by omega, g⟩, ?_⟩
        rcases q with q | ⟨c', v', q, w⟩
        · exact .inl q
        · refine .inr ⟨c', v', q, w.imp id fun ⟨d, x, y⟩ => ⟨d, x, ?_⟩⟩
          rw [List.length_cons, show j + ((u.length + 1 : Nat) : Int) = j + 1 + u.length by omega]; exact y
theorem numberL_goes {ext : List Nat} {b : Int} {errors : T} {v : List Nat} : ∀ {u : List Nat} {p r w j : Int}, Goes b j u →
    ∃ r' w', numberL ext b errors (u ++ v) p r w j = numberL ext b errors v (p + u.length) r' w' (j + u.length) ∧ ∀ c, r + w * val b j (digitVals (u ++ [c])) = r' + w' * (digitOf c).getD 0
  | [], p, r, w, j, _ => ⟨r, w, by simp, fun c => by simp [digitVals, val]⟩
  | c :: u, p, r, w, j, ⟨d, h, k, g⟩ => by
    obtain ⟨r', w', e, q⟩ := numberL_goes (ext := ext) (errors := errors) (v := v) (u := u) (p := p + 1) (r := r + d * w) (w := w * (36 - tee j b)) (j := j + 1) g
    refine ⟨r', w', ?_, fun x => ?_⟩
    · rw [List.cons_append]; conv => lhs; unfold numberL
      rw [h]; dsimp only; rw [if_neg (by omega), e, List.length_cons]; congr 1 <;> omega
    · rw [← q, List.cons_append]; simp only [digitVals, List.map_cons, h, Option.getD_some, val]
      rw [Int.mul_add, Int.mul_assoc, Int.mul_comm d w, Int.add_assoc]
theorem decodeNumber_law : Law DecodeNumberAt fun a => decodeNumber a.1 a.2.1 a.2.2.1 a.2.2.2 := fun ⟨ext, p, b, errors⟩ r => by
  have key : DecodeNumberAt (ext, p, b, errors) (decodeNumber ext p b errors) := fun u v h g => by
    dsimp only at h g ⊢; unfold decodeNumber; rw [h]
    obtain ⟨r', w', e, q⟩ := numberL_goes (ext := ext) (errors := errors) (v := v) (p := p) (r := 0) (w := 1) g
    rw [e]; refine ⟨fun n => by subst n; rfl, fun c v' n => ?_⟩; subst n
    refine ⟨fun n => by unfold numberL; rw [n]; simp only [Int.add_sub_cancel]; rfl, fun d n l => ?_⟩
    unfold numberL; rw [n]; dsimp only; rw [if_pos (by simpa using l)]
    have := q c; rw [n, Option.getD_some] at this
    rw [show val b 0 (digitVals (u ++ [c])) = r' + d * w' by rw [Int.mul_comm d]; omega]
  refine ⟨fun h => ?_, fun h => h ▸ key⟩
  obtain ⟨u, v, e, g, q⟩ := goes_split b ((ahead ext p).getD []) 0
  have a := h u v e g; have c := key u v e g; dsimp only at a c
  show r = decodeNumber ext p b errors
  rcases q with rfl | ⟨x, v', rfl, n | ⟨d, n, l⟩⟩
  · rw [a.1 rfl, c.1 rfl]
  · rw [(a.2 x v' rfl).1 n, (c.2 x v' rfl).1 n]
  · rw [Int.zero_add] at l; rw [(a.2 x v' rfl).2 d n l, (c.2 x v' rfl).2 d n l]

/-! ### insertion_sort and punycode_decode -/
/-- base with the character c at the place k -/
def putAt (base : T) (k : Nat) (c : Nat) : T := base.take k ++ [c] ++ base.drop k
/-- The characters that extended still gives from p on, where base, char, pos and bias are what the loop has. Each number moves (char, pos) on by 1 more than itself, where len(base) + 1 places go to one char. -/
inductive Sorted (ext : List Nat) (errors : T) : T → Int → Int → Int → Int → Res T → Prop
  | done {base : T} {char pos bias p : Int} : ¬p < ext.length → Sorted ext errors base char pos bias p (.ok base)
  | badNumber {base : T} {char pos bias p : Int} {e : Ex} : p < ext.length → decodeNumber ext p bias errors = .error e → Sorted ext errors base char pos bias p (.error e)
  | lost {base : T} {char pos bias p q : Int} : p < ext.length → decodeNumber ext p bias errors = .ok (q, none) → Sorted ext errors base char pos bias p (.ok base)
  | tooBig {base : T} {char pos bias p q d : Int} : p < ext.length → decodeNumber ext p bias errors = .ok (q, some d) → errors = cs "strict" → 0x10FFFF < char + (pos + (d + 1)) / (base.length + 1) →
      Sorted ext errors base char pos bias p (.error (raiseD (cs "punycode") ext (pos + (d + 1) - 1) (pos + (d + 1)) (cs "Invalid character U+" ++ hexN (char + (pos + (d + 1)) / (base.length + 1)).toNat) false))
  | put {base : T} {char pos bias p q d char' bias' : Int} {r : Res T} : p < ext.length → decodeNumber ext p bias errors = .ok (q, some d) →
      (char + (pos + (d + 1)) / (base.length + 1) ≤ 0x10FFFF ∧ char' = char + (pos + (d + 1)) / (base.length + 1) ∨ 0x10FFFF < char + (pos + (d + 1)) / (base.length + 1) ∧ errors ≠ cs "strict" ∧ char' = 63) →
      adapt d (p == 0) (base.length + 1) = .ok bias' → Sorted ext errors (putAt base ((pos + (d + 1)) % (base.length + 1)).toNat char'.toNat) char' ((pos + (d + 1)) % (base.length + 1)) bias' q r → Sorted ext errors base char pos bias p r
/-- a: base, extended, errors; the loop begins with char 0x80, pos -1, bias 72 and extpos 0. -/
def InsertionSortAt (a : T × List Nat × T) (r : Res T) : Prop := Sorted a.2.1 a.2.2 a.1 0x80 (-1) 72 0 r
theorem digitOf_range {c : Nat} {d : Int} (h : digitOf c = some d) : 0 ≤ d ∧ d < 36 := by
  unfold digitOf at h; split at h
  · cases h; omega
  · split at h
    · cases h; omega
    · cases h
theorem goes_val {b : Int} {c : Nat} {d : Int} (h : digitOf c = some d) : ∀ {u : List Nat} {j : Int}, Goes b j u → 0 ≤ val b j (digitVals (u ++ [c]))
  | [], j, _ => by simp [digitVals, val, h]; exact (digitOf_range h).1
  | x :: u, j, ⟨e, k, l, g⟩ => by
    have i := goes_val h g; have t := tee_range j b
    rw [List.cons_append]; simp only [digitVals, List.map_cons, k, Option.getD_some, val]
    have := Int.mul_nonneg (show 0 ≤ 36 - tee j b by omega) i; unfold digitVals at this; omega
/-- A number that was read is not negative, and its end is behind its begin and not behind the end of extended. -/
theorem number_ok {ext : List Nat} {p b : Int} {errors : T} {q : Int} {d : Int} (hp : 0 ≤ p) (h : decodeNumber ext p b errors = .ok (q, some d)) : 0 ≤ d ∧ p < q ∧ q ≤ ext.length := by
  have key := (decodeNumber_law (ext, p, b, errors) _).2 rfl
  obtain ⟨u, v, e, g, k⟩ := goes_split b ((ahead ext p).getD []) 0
  have c := key u v e g; dsimp only at c; rw [h] at c
  have len : ∀ x v', v = x :: v' → p + u.length + 1 ≤ ext.length := fun x v' n => by
    unfold ahead at e; rw [if_pos hp] at e; split at e
    · have := congrArg List.length e; subst n; simp at this; omega
    · subst n; have := congrArg List.length e; simp at this
  rcases k with rfl | ⟨x, v', n, m | ⟨d', m, l⟩⟩
  · have := c.1 rfl; split at this <;> simp at this
  · have := (c.2 x v' n).1 m; split at this <;> simp at this
  · rw [Int.zero_add] at l; have a := (c.2 x v' n).2 d' m l; injection a with a; injection a with a1 a2; injection a2 with a2
    have := len x v' n; have := goes_val m g; omega
theorem putAt_length {base : T} {k c : Nat} : (putAt base k c).length = base.length + 1 := by unfold putAt; simp; omega
theorem sortL_at {ext : List Nat} {errors : T} : ∀ {n : Nat} {base : T} {char pos bias p : Int}, 0 ≤ p → ext.length < n + p → Sorted ext errors base char pos bias p (sortL ext errors n base char pos bias p)
  | 0, base, _, _, _, p, _, h => .done (by omega)
  | n + 1, base, char, pos, bias, p, hp, h => by
    unfold sortL; by_cases k : p < ext.length
    · rw [if_pos k]; cases e : decodeNumber ext p bias errors with
      | error x => exact .badNumber k e
      | ok x =>
        obtain ⟨q, _ | d⟩ := x
        · exact .lost k e
        · have g := number_ok hp e; dsimp only; split
          · rename_i z; exact .tooBig k e z.2 z.1
          · rename_i z
            have len : ∀ c : Nat, (List.take ((pos + (d + 1)) % (base.length + 1)).toNat base ++ [c] ++ List.drop ((pos + (d + 1)) % (base.length + 1)).toNat base).length = base.length + 1 := fun c => putAt_length
            rw [len, Int.natCast_add, show ((1 : Nat) : Int) = 1 from rfl]
            obtain ⟨b', a⟩ := adapt_fine (f := p == 0) g.1 (show (0 : Int) < (base.length : Int) + 1 by omega)
            rw [a]; dsimp only
            refine .put (char' := if 0x10FFFF < char + (pos + (d + 1)) / (base.length + 1) then 63 else char + (pos + (d + 1)) / (base.length + 1)) k e ?_ a (sortL_at (by omega) (by omega))
            by_cases w : 0x10FFFF < char + (pos + (d + 1)) / (base.length + 1)
            · exact .inr ⟨w, fun s => z ⟨w, s⟩, if_pos w⟩
            · exact .inl ⟨by omega, if_neg w⟩
    · rw [if_neg k]; exact .done k
theorem sorted_det {ext : List Nat} {errors : T} {base char pos bias p r} (h : Sorted ext errors base char pos bias p r) : ∀ s, Sorted ext errors base char pos bias p s → r = s := by
  induction h with
  | done k => intro s g; cases g <;> first | rfl | omega
  | badNumber k e => intro s g; cases g <;> first | omega | (simp_all; done)
  | lost k e => intro s g; cases g <;> first | omega | (simp_all; done)
  | tooBig k e f w => intro s g; cases g <;> first | omega | (simp_all; done) | (simp_all; omega)
  | put k e w a _ ih =>
    intro s g; cases g with
    | done k' => omega
    | badNumber _ e' => simp_all
    | lost _ e' => simp_all
    | tooBig _ e' f w' => rw [e] at e'; injection e' with e'; injection e' with e1 e2; injection e2 with e2; subst e2; rcases w with w | w; omega; exact absurd f w.2.1
    | put _ e' w' a' g =>
      rw [e] at e'; injection e' with e'; injection e' with e1 e2; injection e2 with e2; subst e1 e2
      rw [a] at a'; injection a' with a'; subst a'
      have : _ = _ := (show _ = _ from by rcases w with ⟨w, x⟩ | ⟨w, _, x⟩ <;> rcases w' with ⟨w', y⟩ | ⟨w', _, y⟩ <;> first | exact x.trans y.symm | omega)
      subst this; exact ih s g
theorem insertionSort_law : Law InsertionSortAt fun a => insertionSort a.1 a.2.1 a.2.2 := fun ⟨base, ext, errors⟩ r =>
  have k := sortL_at (ext := ext) (errors := errors) (n := ext.length + 1) (base := base) (char := 0x80) (pos := -1) (bias := 72) (p := 0) (by omega) (by omega)
  ⟨fun h => sorted_det h _ k, fun h => h ▸ k⟩

/-- The answer of insertion_sort() after the handler of :205-210: the places of a UnicodeDecodeError are moved by offset, its object is the whole input b, and it is raised from None. -/
def moved (b : List Nat) (offset : Int) (x : Res T) : Res T := match x with
  | .error (.dec _ _ i j r _) => .error (raiseD (cs "punycode") b (offset + i) (offset + j) r true)
  | x => x
/-- The text of the part before the last '-', where a byte above 127 is U+FFFD for replace, and nothing for ignore -/
def baseText (errors : T) (u : List Nat) : T := u.flatMap fun c => if c < 128 then [c] else if errors = cs "replace" then [0xFFFD] else []
/-- a: the bytes and errors, which is strict, replace or ignore. Without a '-' all of the bytes are extended. Else u stands before the last '-' and v behind it: strict raises for the first byte of u above 127, and x is what stands before this. -/
def DecodeBytesAt (a : List Nat × T) (r : Res T) : Prop :=
  (45 ∉ a.1 → ∃ z, InsertionSortAt ([], upperB a.1, a.2) z ∧ r = moved a.1 0 z) ∧
  ∀ u v, a.1 = u ++ 45 :: v → 45 ∉ v →
    (a.2 = cs "strict" → ∀ x c y, u = x ++ c :: y → (∀ d ∈ x, d < 128) → 128 ≤ c → r = .error (raiseD (cs "ascii") a.1 x.length (x.length + 1) (cs "ordinal not in range(128)") true)) ∧
    ((a.2 = cs "strict" → ∀ c ∈ u, c < 128) → ∃ z, InsertionSortAt (baseText a.2 u, upperB v, a.2) z ∧ r = moved a.1 (u.length + 1) z)
theorem idx_none : ∀ {l : List Nat}, 45 ∉ l → l.idxOf? 45 = none := fun h => by simpa [List.idxOf?_eq_none_iff] using h
theorem rfind_none {b : List Nat} (h : 45 ∉ b) : rfind b = -1 := by unfold rfind; rw [idx_none (by simpa using h)]
theorem idx_some : ∀ {v w : List Nat}, 45 ∉ v → (v ++ 45 :: w).idxOf? 45 = some v.length
  | [], w, _ => by simp [List.idxOf?, List.findIdx?_cons]
  | x :: v, w, h => by
    have k := idx_some (v := v) (w := w) (by grind)
    unfold List.idxOf? at k ⊢; rw [List.cons_append, List.findIdx?_cons, if_neg (by simp; grind), k]; rfl
theorem rfind_some {u v : List Nat} (h : 45 ∉ v) : rfind (u ++ 45 :: v) = u.length := by
  unfold rfind; rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append, idx_some (by simpa using h)]; simp; omega
theorem last_split : ∀ {b : List Nat}, 45 ∈ b → ∃ u v, b = u ++ 45 :: v ∧ 45 ∉ v
  | x :: b, h => by
    by_cases k : 45 ∈ b
    · obtain ⟨u, v, e, n⟩ := last_split k; exact ⟨x :: u, v, by rw [e]; rfl, n⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨[], b, rfl, k⟩
      · exact absurd h k
theorem asciiL_fine {whole : List Nat} {errors : T} : ∀ {u : List Nat} {i : Int} {r : T}, (errors = cs "strict" → ∀ c ∈ u, c < 128) → asciiL whole errors u i r = .ok (r ++ baseText errors u)
  | [], i, r, _ => by simp [asciiL, baseText]
  | c :: u, i, r, h => by
    have k := fun r i => asciiL_fine (whole := whole) (errors := errors) (u := u) (i := i) (r := r) fun e c m => h e c (by simp [m])
    unfold asciiL; split
    · rename_i q; rw [k]; simp [baseText, q]
    · rename_i q; rw [if_neg fun e => q (h e c (by simp)), k]; split <;> rename_i w <;> simp [baseText, q, w]
theorem asciiL_bad {whole : List Nat} {c : Nat} {y : List Nat} (h : 128 ≤ c) : ∀ {x : List Nat} {i : Int} {r : T}, (∀ d ∈ x, d < 128) → asciiL whole (cs "strict") (x ++ c :: y) i r = .error (raiseD (cs "ascii") whole (i + x.length) (i + x.length + 1) asciiR true)
  | [], i, r, _ => by rw [List.nil_append]; unfold asciiL; rw [if_neg (by omega), if_pos rfl]; simp
  | d :: x, i, r, k => by
    rw [List.cons_append]; unfold asciiL; rw [if_pos (k d (by simp)), asciiL_bad h fun d m => k d (by simp [m]), List.length_cons]
    congr 2 <;> omega
theorem first_bad : ∀ {u : List Nat}, (¬∀ c ∈ u, c < 128) → ∃ x c y, u = x ++ c :: y ∧ (∀ d ∈ x, d < 128) ∧ 128 ≤ c
  | [], h => absurd (by simp) h
  | c :: u, h => by
    by_cases k : c < 128
    · obtain ⟨x, d, y, e, a, b⟩ := first_bad (u := u) fun g => h (by simpa using ⟨k, g⟩)
      exact ⟨c :: x, d, y, by rw [e]; rfl, by simpa using ⟨k, a⟩, b⟩
    · exact ⟨[], c, u, rfl, by simp, by omega⟩
theorem decodeB_at (b : List Nat) (errors : T) : DecodeBytesAt (b, errors) (decodeB b errors) := by
  constructor
  · intro h; refine ⟨_, (insertionSort_law ([], upperB b, errors) _).2 rfl, ?_⟩
    dsimp only at h ⊢; unfold decodeB halves; dsimp only; rw [rfind_none h, if_pos rfl]; dsimp only; unfold moved; rfl
  · intro u v e h; dsimp only at e ⊢
    have p : rfind b = u.length := by rw [e]; exact rfind_some h
    have t : b.take (u.length : Int).toNat = u := by rw [e]; simp
    have d : b.drop ((u.length : Int) + 1).toNat = v := by rw [e, show ((u.length : Int) + 1).toNat = u.length + 1 by omega]; simp
    constructor
    · intro s x c y k a q
      unfold decodeB halves; dsimp only; rw [p, if_neg (by omega), t, k, s, asciiL_bad q a, Int.zero_add]; rfl
    · intro s; refine ⟨_, (insertionSort_law (baseText errors u, upperB v, errors) _).2 rfl, ?_⟩
      unfold decodeB halves; dsimp only; rw [p, if_neg (by omega), t, asciiL_fine s, d, List.nil_append]; dsimp only; unfold moved puny; rfl
theorem decodeB_law : Law DecodeBytesAt fun a => decodeB a.1 a.2 := fun ⟨b, errors⟩ r => by
  have key := decodeB_at b errors; refine ⟨fun h => ?_, fun h => h ▸ key⟩
  show r = decodeB b errors
  by_cases m : 45 ∈ b
  · obtain ⟨u, v, e, n⟩ := last_split m
    have a := h.2 u v e n; have c := key.2 u v e n; dsimp only at a c
    by_cases q : errors = cs "strict" → ∀ c ∈ u, c < 128
    · obtain ⟨z, i, j⟩ := a.2 q; obtain ⟨z', i', j'⟩ := c.2 q
      rw [j, j', (insertionSort_law _ _).1 i, (insertionSort_law _ _).1 i']
    · have s : errors = cs "strict" := Classical.byContradiction fun g => q fun e => absurd e g
      obtain ⟨x, d, y, f, g, k⟩ := first_bad (u := u) fun g => q fun _ => g
      rw [a.1 s x d y f g k, c.1 s x d y f g k]
  · obtain ⟨z, i, j⟩ := h.1 m; obtain ⟨z', i', j'⟩ := key.1 m
    rw [j, j', (insertionSort_law _ _).1 i, (insertionSort_law _ _).1 i']
/-- text.encode("ascii"): t itself, or a UnicodeEncodeError for the first run of characters above 127, where x stands before it and z behind it -/
def ToAsciiAt (t : T) (r : Res (List Nat)) : Prop :=
  ((∀ c ∈ t, c < 128) → r = .ok t) ∧ ∀ x y z, t = x ++ y ++ z → (∀ c ∈ x, c < 128) → y ≠ [] → (∀ c ∈ y, 128 ≤ c) → (∀ c, z.head? = some c → c < 128) → r = .error (.enc (cs "ascii") t x.length (x.length + y.length) (cs "ordinal not in range(128)"))
theorem take_all {p : Nat → Bool} : ∀ {x l : List Nat}, (∀ c ∈ x, p c = true) → (∀ c, l.head? = some c → p c = false) → (x ++ l).takeWhile p = x
  | [], [], _, _ => rfl
  | [], c :: l, _, h => by simp [List.takeWhile, h c rfl]
  | c :: x, l, k, h => by rw [List.cons_append, List.takeWhile_cons, if_pos (k c (by simp)), take_all (fun d m => k d (by simp [m])) h]
theorem toAscii_at (t : T) : ToAsciiAt t (toAscii t) := by
  constructor
  · intro h; unfold toAscii; dsimp only
    have := take_all (p := (· < 128)) (x := t) (l := []) (by simpa using h) (by simp)
    rw [List.append_nil] at this; rw [this]; simp
  · intro x y z e a n b c; unfold toAscii; dsimp only
    obtain ⟨d, y', rfl⟩ := List.exists_cons_of_ne_nil n
    have k : t.takeWhile (· < 128) = x := by rw [e, List.append_assoc]; exact take_all (by simpa using a) (by simpa using b d (by simp))
    rw [k]; have q : t.drop x.length = d :: y' ++ z := by rw [e, List.append_assoc]; simp
    rw [q, if_neg (by simp)]
    have w : (d :: y' ++ z).takeWhile (128 ≤ ·) = d :: y' := take_all (by simpa using b) (fun e h => by have := c e h; simp; omega)
    rw [w]; rfl
theorem while_split (p : Nat → Bool) : ∀ l : List Nat, ∃ x y, l = x ++ y ∧ (∀ c ∈ x, p c = true) ∧ ∀ c, y.head? = some c → p c = false
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | c :: l => by
    by_cases k : p c = true
    · obtain ⟨x, y, e, a, b⟩ := while_split p l; exact ⟨c :: x, y, by rw [e]; rfl, by simpa using ⟨k, a⟩, b⟩
    · exact ⟨[], c :: l, rfl, by simp, by simpa using k⟩
theorem toAscii_law : Law ToAsciiAt toAscii := fun t r => by
  have key := toAscii_at t; refine ⟨fun h => ?_, fun h => h ▸ key⟩
  obtain ⟨x, l, e, a, b⟩ := while_split (· < 128) t
  cases l with
  | nil => have g : ∀ c ∈ t, c < 128 := by rw [e]; simpa using a
           rw [h.1 g, key.1 g]
  | cons d l =>
    obtain ⟨y, z, f, c, g⟩ := while_split (128 ≤ ·) (d :: l)
    have n : y ≠ [] := by
      rintro rfl; rw [List.nil_append] at f; have := g d (by rw [← f]; rfl); have := b d rfl; simp at *; omega
    have w := fun r (h : ToAsciiAt t r) => h.2 x y z (by rw [e, f, List.append_assoc]) (by simpa using a) n (by simpa using c) (fun c h => by have := g c h; simp at this; omega)
    rw [w _ h, w _ key]
theorem rfind_lacks (b : List Nat) : rfind b = -1 ↔ 45 ∉ b := by
  unfold rfind; cases h : b.reverse.idxOf? 45 with
  | none => simpa using h
  | some k =>
    have m : 45 ∈ b := by
      by_cases g : 45 ∈ b; exact g
      have : b.reverse.idxOf? 45 = none := by simpa using g
      rw [this] at h; cases h
    have l : k < b.length := by simpa using (List.idxOf?_eq_some_iff.1 h).1
    simp only [m, not_true_eq_false, iff_false]; omega
theorem mapRfind_lacks (b : List Nat) (p : Nat) : mapRfind b p = -1 ↔ 45 ∉ b.drop p := by
  rw [← rfind_lacks]; unfold mapRfind; split
  · simp [*]
  · rename_i h
    have g : -1 ≤ rfind (b.drop p) := by
      unfold rfind; split
      · rename_i k h; have l : k < (b.drop p).length := by simpa using (List.idxOf?_eq_some_iff.1 h).1
        omega
      · omega
    constructor <;> intro n <;> omega
/-- What the rfind() of an mmap finds is the last '-' of all. -/
theorem mapRfind_eq {b : List Nat} {p : Nat} (h : mapRfind b p ≠ -1) : mapRfind b p = rfind b := by
  have g : rfind (b.drop p) ≠ -1 := fun n => h (by unfold mapRfind; rw [if_pos n])
  unfold mapRfind; rw [if_neg g]
  have e : b.reverse.idxOf? 45 = ((b.drop p).reverse.idxOf? 45).or (((b.take p).reverse.idxOf? 45).map (· + (b.drop p).reverse.length)) := by
    conv => lhs; rw [← List.take_append_drop p b, List.reverse_append]
    exact List.findIdx?_append
  unfold rfind at g ⊢; rw [e]
  cases q : (b.drop p).reverse.idxOf? 45 with
  | none => rw [q] at g; exact absurd rfl g
  | some k =>
    have l : k < (b.drop p).length := by simpa using (List.idxOf?_eq_some_iff.1 q).1
    simp only [Option.some_or, List.length_drop] at l ⊢; omega
/-- a: text and errors, which is strict, replace or ignore. A text is encoded to ASCII, a memoryview is made bytes; an mmap has an rfind(), which begins at the position p of the map, and slices that are bytes, but no upper(), which is asked of it when there is no '-' at p or behind it; what has no rfind() is an AttributeError. -/
def DecodeAt (a : In × T) (r : Res T) : Prop := match a.1 with
  | .str t => ∃ x, ToAsciiAt t x ∧ match x with | .ok b => DecodeBytesAt (b, a.2) r | .error e => r = .error e
  | .bytes b => DecodeBytesAt (b, a.2) r
  | .view none => r = .error released
  | .view (some (b, _)) => DecodeBytesAt (b, a.2) r
  | .mmap none => r = .error (.exc "ValueError" (cs "mmap closed or invalid"))
  | .mmap (some (b, p)) => (45 ∉ b.drop p → r = .error (.exc "AttributeError" (cs "'mmap.mmap' object has no attribute 'upper'"))) ∧ (45 ∈ b.drop p → DecodeBytesAt (b, a.2) r)
  | .array _ _ => r = .error (.exc "AttributeError" (cs "'array.array' object has no attribute 'rfind'"))
  | .other k => r = .error (.exc "AttributeError" (cs "'" ++ cut 100 k ++ cs "' object has no attribute 'rfind'"))
theorem punycodeDecode_law : Law DecodeAt fun a => punycodeDecode a.1 a.2 := fun ⟨i, errors⟩ r => by
  cases i with
  | str t =>
    unfold DecodeAt punycodeDecode; dsimp only
    have k : (∃ x, ToAsciiAt t x ∧ match x with | .ok b => DecodeBytesAt (b, errors) r | .error e => r = .error e) ↔ match toAscii t with | .ok b => DecodeBytesAt (b, errors) r | .error e => r = .error e :=
      ⟨fun ⟨x, h, g⟩ => (toAscii_law t x).1 h ▸ g, fun g => ⟨_, (toAscii_law t _).2 rfl, g⟩⟩
    rw [k]; cases toAscii t with
    | ok b => exact decodeB_law (b, errors) r
    | error e => exact Iff.rfl
  | bytes b => exact decodeB_law (b, errors) r
  | view v => cases v with
    | none => exact Iff.rfl
    | some v => exact decodeB_law (v.1, errors) r
  | mmap v => cases v with
    | none => exact Iff.rfl
    | some v =>
      obtain ⟨b, p⟩ := v; unfold DecodeAt punycodeDecode; dsimp only; by_cases h : 45 ∈ b.drop p
      · rw [if_neg (fun n => (mapRfind_lacks b p).1 n h)]; exact ⟨fun k => (decodeB_law (b, errors) r).1 (k.2 h), fun k => ⟨fun n => absurd h n, fun _ => (decodeB_law (b, errors) r).2 k⟩⟩
      · rw [if_pos ((mapRfind_lacks b p).2 h)]; exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, fun n => absurd n h⟩⟩
  | array b n => exact Iff.rfl
  | other k => exact Iff.rfl

/-! ### The classes -/
/-- (the answer of punycode_encode(input), len(input)); an exception of it goes on. -/
def CodecEncodeAt (i : In) (r : Res (List Nat × Nat)) : Prop := ∃ x, EncodeAt i x ∧ r = match x with | .ok b => .ok (b, i.len) | .error e => .error e
theorem codecEncode_law : Law CodecEncodeAt codecEncode := fun i r => by
  have e : codecEncode i = match punycodeEncode i with | .ok b => .ok (b, i.len) | .error e => .error e := by unfold codecEncode; cases punycodeEncode i <;> rfl
  rw [e]; exact ⟨fun ⟨x, h, g⟩ => (punycodeEncode_law i x).1 h ▸ g, fun g => ⟨_, (punycodeEncode_law i _).2 rfl, g⟩⟩
def IsHandler (t : T) : Prop := t = cs "strict" ∨ t = cs "replace" ∨ t = cs "ignore"
/-- errors is one of the three texts, and A says what comes then; else `raise UnicodeError(f"Unsupported error handling: {errors}")`. -/
def Checked {α : Type} (errors : Er) (r : Res α) (A : T → Prop) : Prop := match errors with
  | .str t => (IsHandler t → A t) ∧ (¬IsHandler t → r = .error (.exc "UnicodeError" (cs "Unsupported error handling: " ++ t)))
  | .other t => r = .error (.exc "UnicodeError" (cs "Unsupported error handling: " ++ t))
theorem checked_iff {α : Type} {errors : Er} {r : Res α} {A : T → Prop} {k : T → Res α} (h : ∀ t, A t ↔ r = k t) : Checked errors r A ↔ r = (do let e ← checked errors; k e) := by
  cases errors with
  | other t => exact Iff.rfl
  | str t =>
    unfold Checked checked; dsimp only
    have q : IsHandler t ↔ t ∈ handlers := by simp [IsHandler, handlers]
    by_cases m : t ∈ handlers
    · rw [if_pos m]; exact ⟨fun g => (h t).1 (g.1 (q.2 m)), fun g => ⟨fun _ => (h t).2 g, fun n => absurd (q.2 m) n⟩⟩
    · rw [if_neg m]; exact ⟨fun g => g.2 fun n => m (q.1 n), fun g => ⟨fun n => absurd (q.1 n) m, fun _ => g⟩⟩
/-- a: input, and errors when it is given; else it is 'strict'. -/
def CodecDecodeAt (a : In × Option Er) (r : Res (T × Nat)) : Prop :=
  Checked (match a.2 with | some e => e | none => .str (cs "strict")) r fun t => ∃ x, DecodeAt (a.1, t) x ∧ r = match x with | .ok s => .ok (s, a.1.len) | .error e => .error e
theorem codecDecode_law : Law CodecDecodeAt fun a => codecDecode a.1 a.2 := fun ⟨i, o⟩ r => by
  have e : (match o with | some e => e | none => .str (cs "strict")) = o.getD (.str (cs "strict")) := by cases o <;> rfl
  unfold CodecDecodeAt codecDecode; dsimp only; rw [e]
  refine checked_iff fun t => ?_
  have e : (do let r ← punycodeDecode i t; return (r, i.len) : Res (T × Nat)) = match punycodeDecode i t with | .ok s => .ok (s, i.len) | .error e => .error e := by cases punycodeDecode i t <;> rfl
  rw [e]; exact ⟨fun ⟨x, h, g⟩ => by have h := (punycodeDecode_law (i, t) x).1 h; dsimp only at h; rw [← h]; exact g, fun g => ⟨_, (punycodeDecode_law (i, t) _).2 rfl, g⟩⟩
/-- a: the state of self, input, and final when it is given; the answer and the state behind it. -/
def IncEncodeAt {σ : Type} (a : σ × In × Option In) (r : Res (List Nat) × σ) : Prop := EncodeAt a.2.1 r.1 ∧ r.2 = a.1
theorem incEncode_law {σ : Type} : Law (IncEncodeAt (σ := σ)) fun a => incEncode a.1 a.2.1 a.2.2 := fun a r => by
  unfold IncEncodeAt incEncode; rw [punycodeEncode_law]; exact ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩
/-- a: self.errors, input, and final when it is given; the answer and self.errors behind it. -/
def IncDecodeAt (a : Er × In × Option In) (r : Res T × Er) : Prop := Checked a.1 r.1 (fun t => DecodeAt (a.2.1, t) r.1) ∧ r.2 = a.1
theorem incDecode_law : Law IncDecodeAt fun a => incDecode a.1 a.2.1 a.2.2 := fun a r => by
  unfold IncDecodeAt incDecode; rw [checked_iff fun t => punycodeDecode_law (a.2.1, t) r.1]; exact ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

end PyLean.TextLibs.Pun
