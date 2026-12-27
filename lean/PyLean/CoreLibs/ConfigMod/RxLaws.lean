import PyLean.CoreLibs.ConfigMod.Rx

/-! What the regular expressions of Lib/configparser.py match, said without an expression. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section
variable {A : Type} (s : Pos) (k : Pos → Option A)
theorem eps_m : Rx.eps.m s k = k s := rfl
theorem seq_m (a b : Rx) : (Rx.seq a b).m s k = a.m s fun s => b.m s k := rfl
theorem alt_m (a b : Rx) : (Rx.alt a b).m s k = (a.m s k).or (b.m s k) := rfl
theorem grp_m (n : String) (r : Rx) : (Rx.grp n r).m s k = r.m s fun s' => k { s' with caps := (n, s.rest.take (s'.pos - s.pos)) :: s'.caps } := rfl
theorem bol_m : Rx.bol.m s k = if s.pos = 0 then k s else none := rfl
theorem eol_m : Rx.eol.m s k = if s.rest = [] ∨ s.rest = [10] then k s else none := rfl
end

/-- `n` characters on. -/
def adv (s : Pos) (n : Nat) : Pos := { s with pos := s.pos + n, rest := s.rest.drop n }
theorem adv_zero (s : Pos) : adv s 0 = s := by simp [adv]
theorem adv_adv (s : Pos) (n m : Nat) : adv (adv s n) m = adv s (n + m) := by simp [adv, Nat.add_assoc]
/-- The first success, from `n` down to 0. -/
def downFrom {A : Type} (f : Nat → Option A) : Nat → Option A
  | 0 => f 0
  | n + 1 => (f (n + 1)).or (downFrom f n)
theorem downFrom_low {A : Type} (f : Nat → Option A) : ∀ n, downFrom f (n + 1) = (downFrom (fun i => f (i + 1)) n).or (f 0)
  | 0 => rfl
  | n + 1 => by
    have := downFrom_low f n
    rw [downFrom, this, downFrom, Option.or_assoc]
theorem downFrom_top {A : Type} (f : Nat → Option A) (n : Nat) (r : A) (h : f n = some r) : downFrom f n = some r := by
  cases n with
  | zero => exact h
  | succ n => simp [downFrom, h]
theorem downFrom_none {A : Type} (f : Nat → Option A) : ∀ n, (∀ i, i ≤ n → f i = none) → downFrom f n = none
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by rw [downFrom, h (n + 1) (Nat.le_refl _), downFrom_none f n fun i hi => h i (by omega)]; rfl
/-- The largest number with a success decides. -/
theorem downFrom_at {A : Type} (f : Nat → Option A) (i : Nat) (r : A) (hi : f i = some r) : ∀ n, i ≤ n → (∀ j, i < j → j ≤ n → f j = none) → downFrom f n = some r
  | 0, h, _ => by obtain rfl : i = 0 := by omega
                  exact hi
  | n + 1, h, g => by
    by_cases e : i = n + 1
    · subst e; exact downFrom_top f _ r hi
    · rw [downFrom, g (n + 1) (by omega) (Nat.le_refl _), Option.none_or]
      exact downFrom_at f i r hi n (by omega) fun j h1 h2 => g j h1 (by omega)
theorem downFrom_some {A : Type} (f : Nat → Option A) : ∀ n r, downFrom f n = some r → ∃ i, i ≤ n ∧ f i = some r ∧ ∀ j, i < j → j ≤ n → f j = none
  | 0, r, h => ⟨0, Nat.le_refl 0, h, fun j h1 h2 => by omega⟩
  | n + 1, r, h => by
    rw [downFrom] at h
    cases g : f (n + 1) with
    | some a => rw [g] at h; exact ⟨n + 1, Nat.le_refl _, by rw [g]; exact h, fun j h1 h2 => by omega⟩
    | none =>
      rw [g, Option.none_or] at h
      obtain ⟨i, h1, h2, h3⟩ := downFrom_some f n r h
      refine ⟨i, by omega, h2, fun j h4 h5 => ?_⟩
      by_cases e : j = n + 1
      · subst e; exact g
      · exact h3 j h4 (by omega)

/-- A matcher that takes one character if `q` holds of the rest. -/
def Step (r : Rx) (q : PStr → Bool) : Prop := q [] = false ∧ ∀ {A : Type} (s : Pos) (k : Pos → Option A), r.m s k = if q s.rest then k (adv s 1) else none
/-- How many steps are possible. -/
def runLen (q : PStr → Bool) : PStr → Nat
  | [] => 0
  | c :: r => if q (c :: r) then runLen q r + 1 else 0
theorem runLen_le (q : PStr → Bool) : ∀ s, runLen q s ≤ s.length
  | [] => Nat.le_refl _
  | c :: r => by have := runLen_le q r; unfold runLen; split <;> simp <;> omega
theorem runLen_at (q : PStr → Bool) : ∀ (s : PStr) (i : Nat), i < runLen q s → q (s.drop i) = true
  | [], i, h => by simp [runLen] at h
  | c :: r, i, h => by
    unfold runLen at h
    split at h
    · cases i with
      | zero => simpa
      | succ i => exact runLen_at q r i (by omega)
    · omega
theorem runLen_end (q : PStr → Bool) (h0 : q [] = false) : ∀ s : PStr, q (s.drop (runLen q s)) = false
  | [] => by simp [runLen, h0]
  | c :: r => by
    unfold runLen
    by_cases h : q (c :: r) = true
    · simp only [h, ite_true, List.drop_succ_cons]; exact runLen_end q h0 r
    · simp only [h]; simpa using h
theorem step_sat (p : Nat → Bool) : Step (.sat p) (fun s => match s with | c :: _ => p c | [] => false) := by
  refine ⟨rfl, fun s k => ?_⟩
  obtain ⟨pos, rest, caps⟩ := s
  cases rest <;> simp [Rx.m, adv]
theorem runLen_sat (p : Nat → Bool) : ∀ s, runLen (fun s => match s with | c :: _ => p c | [] => false) s = (s.takeWhile p).length
  | [] => rfl
  | c :: r => by unfold runLen; by_cases h : p c <;> simp [h, runLen_sat p r]
theorem star_step {r : Rx} {q : PStr → Bool} (h : Step r q) {A : Type} (k : Pos → Option A) : ∀ (n : Nat) (s : Pos), s.rest.length ≤ n →
    starM r.m n s k = downFrom (fun i => k (adv s i)) (runLen q s.rest)
  | 0, s, hn => by
    have : s.rest = [] := List.length_eq_zero_iff.1 (by omega)
    simp [starM, this, runLen, downFrom, adv_zero]
  | n + 1, s, hn => by
    unfold starM
    rw [h.2]
    obtain ⟨pos, rest, caps⟩ := s
    cases rest with
    | nil => simp [h.1, runLen, downFrom, adv_zero]
    | cons c t =>
      by_cases g : q (c :: t) = true
      · simp only [g, ite_true, adv, Nat.add_eq_left, Nat.succ_ne_self, ite_false, runLen, List.drop_succ_cons, List.drop_zero, show (1 : Nat) ≠ 0 by decide]
        rw [downFrom_low, star_step h k n _ (by simpa using hn)]
        congr 1
        · congr 1; funext i; simp [adv, Nat.add_assoc, Nat.add_comm 1 i]
      · simp [g, runLen, downFrom, adv_zero]
theorem star_m {r : Rx} {q : PStr → Bool} (h : Step r q) {A : Type} (s : Pos) (k : Pos → Option A) :
    (Rx.star r).m s k = downFrom (fun i => k (adv s i)) (runLen q s.rest) := by
  rw [Rx.m]; exact star_step h k _ _ (by omega)
theorem star_sat (p : Nat → Bool) {A : Type} (s : Pos) (k : Pos → Option A) :
    (Rx.star (.sat p)).m s k = downFrom (fun i => k (adv s i)) (s.rest.takeWhile p).length := by
  rw [star_m (step_sat p), runLen_sat]
theorem lit_m {A : Type} : ∀ (d : PStr) (s : Pos) (k : Pos → Option A), (lit d).m s k = if d.isPrefixOf s.rest then k (adv s d.length) else none
  | [], s, k => by simp [lit, Rx.m, adv_zero]
  | c :: d, s, k => by
    obtain ⟨pos, rest, caps⟩ := s
    cases rest with
    | nil => simp [lit, Rx.m, chr]
    | cons x t =>
      rw [lit, seq_m]
      simp only [chr, Rx.m, lit_m d, List.isPrefixOf]
      by_cases h : x = c
      · subst h; simp [adv, Nat.add_assoc, Nat.add_comm 1]
      · have : ¬ c = x := fun e => h e.symm
        simp [h, this]
theorem chr_m {A : Type} (c : Nat) (s : Pos) (k : Pos → Option A) : (chr c).m s k = if s.rest.head? = some c then k (adv s 1) else none := by
  obtain ⟨pos, rest, caps⟩ := s
  cases rest <;> simp [chr, Rx.m, adv]
theorem oneOf_m {A : Type} (s : Pos) (k : Pos → Option A) : ∀ rs : List Rx, rs ≠ [] → (oneOf rs).m s k = rs.findSome? fun r => r.m s k
  | [], h => absurd rfl h
  | [r], _ => by simp [oneOf]
  | r :: r' :: rs, _ => by
    simp only [oneOf, Rx.m]
    rw [oneOf_m s k (r' :: rs) (by simp), List.findSome?_cons (a := r)]
    cases r.m s k <;> rfl

/-! ### `SECTCRE`: the text between the `[` at the beginning and the last `]` before a newline -/

theorem takeWhile_ne (c : Nat) (s : PStr) : (s.takeWhile fun x => x != c) ++ s.dropWhile (fun x => x != c) = s := List.takeWhile_append_dropWhile
/-- `s` is `[`, `h`, `]` and anything, `h` is not empty and has no newline, and no longer `h` is possible. -/
def IsHeader (s h : PStr) : Prop := h ≠ [] ∧ 10 ∉ h ∧ (∃ r, s = 91 :: h ++ 93 :: r) ∧ ∀ h' r', s = 91 :: h' ++ 93 :: r' → 10 ∉ h' → h'.length ≤ h.length
theorem take_noNl (s : PStr) (i : Nat) (h : i ≤ (s.takeWhile fun c => c != 10).length) : 10 ∉ s.take i := by
  intro hm
  have : s.take i = (s.takeWhile fun c => c != 10).take i := by
    conv => lhs; rw [← takeWhile_ne 10 s]
    rw [List.take_append_of_le_length h]
  rw [this] at hm
  have := List.all_takeWhile (p := fun c : Nat => c != 10) (l := s)
  rw [List.all_eq_true] at this
  simpa using this 10 (List.mem_of_mem_take hm)
theorem len_noNl (h t : PStr) (n : 10 ∉ h) : h.length ≤ ((h ++ t).takeWhile fun c => c != 10).length := by
  rw [List.takeWhile_append_of_pos (by intro a ha; simp; rintro rfl; exact n ha)]; simp
theorem sect_m (s : PStr) : sectMatch s = match s with
    | 91 :: c :: t => if c = 10 then none else
        downFrom (fun i => if (t.drop i).head? = some 93 then some (c :: t.take i) else none) (t.takeWhile fun c => c != 10).length
    | _ => none := by
  have hs : ∀ s, sectMatch s = (sectRx.m ⟨0, s, []⟩ fun p => some p.caps).bind fun g => g.lookup "header" := fun _ => rfl
  rw [hs]
  unfold sectRx
  have hd : ∀ (s : Pos) (k : Pos → Option (List (String × PStr))), dot.m s k = match s.rest with | c :: _ => if c = 10 then none else k (adv s 1) | [] => none := by
    intro s k
    obtain ⟨pos, rest, caps⟩ := s
    cases rest with
    | nil => rfl
    | cons c t => by_cases h : c = 10 <;> simp [dot, Rx.m, adv, h]
  simp only [seq_m, grp_m, plus, chr_m, hd, star_sat, show Rx.star dot = Rx.star (.sat fun c => c != 10) from rfl]
  match s with
  | [] => rfl
  | [x] => by_cases h : x = 91 <;> simp [h, adv]
  | x :: c :: t =>
    by_cases h : x = 91
    · subst h
      by_cases g : c = 10
      · simp [g, adv]
      · simp only [List.head?_cons, ite_true, adv, List.drop_succ_cons, List.drop_zero, g, bne_iff_ne, ne_eq, not_false_eq_true, ite_false]
        generalize (t.takeWhile fun c => c != 10).length = n
        induction n with
        | zero => by_cases e : t.head? = some 93 <;> simp [downFrom, List.lookup, e]
        | succ n ih =>
          simp only [downFrom]
          by_cases e : (t.drop (n + 1)).head? = some 93
          · simp [e, List.lookup, show 1 + 1 + (n + 1) - 1 = n + 1 + 1 by omega]
          · simp only [e, ite_false, Option.none_or]; exact ih
    · simp [h]
theorem sect_law (s h : PStr) : sectMatch s = some h ↔ IsHeader s h := by
  rw [sect_m]
  constructor
  · intro e
    match s, e with
    | 91 :: c :: t, e =>
      by_cases g : c = 10
      · simp [g] at e
      · simp only [g, ite_false] at e
        obtain ⟨i, h1, h2, h3⟩ := downFrom_some _ _ _ e
        by_cases b : (t.drop i).head? = some 93
        · rw [if_pos b] at h2; cases h2
          obtain ⟨r, hr⟩ : ∃ r, t.drop i = 93 :: r := by
            cases hd : t.drop i with
            | nil => rw [hd] at b; cases b
            | cons a r => rw [hd] at b; cases b; exact ⟨r, rfl⟩
          have hi : i ≤ t.length := Nat.le_trans h1 (List.takeWhile_prefix _).length_le
          refine ⟨by simp, ?_, ⟨r, ?_⟩, fun h' r' e' n' => ?_⟩
          · simp only [List.mem_cons, not_or]; exact ⟨fun h => g h.symm, take_noNl t i h1⟩
          · rw [← hr]; simp
          · cases h' with
            | nil => simp
            | cons a h' =>
              simp only [List.cons_append, List.cons.injEq, true_and] at e'
              obtain ⟨rfl, rfl⟩ := e'
              simp only [List.length_cons, List.length_take, Nat.min_eq_left hi, Nat.add_le_add_iff_right]
              by_cases q : h'.length ≤ i
              · exact q
              · have := h3 h'.length (by omega) (len_noNl h' _ (fun m => n' (by simp [m])))
                simp at this
        · rw [if_neg b] at h2; cases h2
  · rintro ⟨h1, h2, ⟨r, rfl⟩, h4⟩
    cases h with
    | nil => exact absurd rfl h1
    | cons c h =>
      have g : c ≠ 10 := fun e => h2 (by simp [e])
      have h2' : 10 ∉ h := fun m => h2 (by simp [m])
      simp only [List.cons_append, g, ite_false]
      refine downFrom_at _ h.length _ (by simp) _ (len_noNl h _ h2') fun j h5 h6 => ?_
      by_cases b : ((h ++ 93 :: r).drop j).head? = some 93
      · exfalso
        obtain ⟨r', hr⟩ : ∃ r', (h ++ 93 :: r).drop j = 93 :: r' := by
          cases hd : (h ++ 93 :: r).drop j with
          | nil => rw [hd] at b; cases b
          | cons a r => rw [hd] at b; cases b; exact ⟨r, rfl⟩
        have hj : j ≤ (h ++ 93 :: r).length := Nat.le_trans h6 (List.takeWhile_prefix _).length_le
        have := h4 (c :: (h ++ 93 :: r).take j) r' (by rw [← hr]; simp) (by simp only [List.mem_cons, not_or]; exact ⟨fun e => g e.symm, take_noNl _ j h6⟩)
        simp only [List.length_cons, List.length_take, Nat.min_eq_left hj] at this
        omega
      · rw [if_neg b]
end PyLean.CoreLibs.ConfigMod
