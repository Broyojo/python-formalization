import PyLean.TextLibs.Lc.Body

/-! What the functions of Lib/locale.py on texts do, said without their loops: the intervals, the groups, the padding, the directives of a format, the parts of a text. -/

namespace PyLean.TextLibs.Lc

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

/-! ### `_grouping_intervals` -/

/-- The outcome of the call number `k`, from 0, of `next()` for a generator with the step `next`: an interval, none at the end, or an exception. -/
def out (next : Gen → Py (Option (Int × Gen))) : Nat → Gen → Py (Option Int)
  | k, g => match next g with
    | .error e => .error e
    | .ok none => .ok none
    | .ok (some (i, g)) => match k with
      | 0 => .ok (some i)
      | k + 1 => out next k g
/-- The items before the first 0 or `CHAR_MAX` come as they are. Then nothing comes at `CHAR_MAX` and at the end of the list; at a 0 the last interval comes again without end, and ValueError if there
is none. -/
def IntervalsSpec (max : Int) (next : Gen → Py (Option (Int × Gen))) : Prop := ∀ (pre rest : List Int) (k : Nat), (∀ i ∈ pre, i ≠ 0 ∧ i ≠ max) →
  let o := out next k (.run (pre ++ rest) none)
  (k < pre.length → o = .ok pre[k]?) ∧ (k = pre.length → rest = [] ∨ rest.head? = some max → o = .ok none) ∧
  (pre.length ≤ k → rest.head? = some 0 → o = match pre.getLast? with | some l => .ok (some l) | none => .error (.valueError "invalid grouping"))
theorem out_same (max l : Int) : ∀ k, out (Gen.next max) k (.same l) = .ok (some l)
  | 0 => rfl
  | k + 1 => by unfold out; exact out_same max l k
theorem intervals_go (max : Int) (hm : max ≠ 0) : ∀ (pre rest : List Int) (last : Option Int) (k : Nat), (∀ i ∈ pre, i ≠ 0 ∧ i ≠ max) →
    let o := out (Gen.next max) k (.run (pre ++ rest) last)
    (k < pre.length → o = .ok pre[k]?) ∧ (k = pre.length → rest = [] ∨ rest.head? = some max → o = .ok none) ∧
    (pre.length ≤ k → rest.head? = some 0 → o = match pre.getLast?.or last with | some l => .ok (some l) | none => .error (.valueError "invalid grouping"))
  | [], rest, last, k, _ => by
    refine ⟨fun h => by simp at h, fun hk h => ?_, fun _ h => ?_⟩
    · rcases h with rfl | h
      · subst hk; rfl
      · cases rest with
        | nil => cases h
        | cons a r => cases h; subst hk; simp [out, Gen.next]
    · cases rest with
      | nil => cases h
      | cons a r =>
        cases h
        cases last with
        | none => cases k <;> simp [out, Gen.next, Ne.symm hm]
        | some l => cases k with
          | zero => simp [out, Gen.next, Ne.symm hm]
          | succ k => unfold out; simp [Gen.next, Ne.symm hm, out_same]
  | i :: pre, rest, last, k, h => by
    have hi := h i (by simp)
    have ih := intervals_go max hm pre rest (some i)
    have e : Gen.next max (.run (i :: pre ++ rest) last) = .ok (some (i, .run (pre ++ rest) (some i))) := by simp [Gen.next, hi.1, hi.2]
    cases k with
    | zero => refine ⟨fun _ => ?_, fun h => by simp at h, fun h => by simp at h⟩; unfold out; rw [e]; rfl
    | succ k =>
      have e2 : out (Gen.next max) (k + 1) (.run (i :: pre ++ rest) last) = out (Gen.next max) k (.run (pre ++ rest) (some i)) := by rw [out, e]
      obtain ⟨h1, h2, h3⟩ := ih k fun j hj => h j (by simp [hj])
      dsimp only at h1 h2 h3 ⊢
      rw [e2]
      refine ⟨fun hk => by rw [h1 (by simpa using hk)]; simp, fun hk => h2 (by simpa using hk), fun hk hr => ?_⟩
      rw [h3 (by simpa using hk) hr]
      cases pre with
      | nil => rfl
      | cons a p =>
        obtain ⟨l, hl⟩ : ∃ l, (a :: p).getLast? = some l := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
        simp only [List.getLast?_cons_cons, hl, Option.some_or]
theorem intervals_proven (max : Int) (hm : max ≠ 0) : IntervalsSpec max (Gen.next max) := fun pre rest k h => by
  have := intervals_go max hm pre rest none k h
  simpa using this

/-! ### `_strip_padding` -/

def sp (n : Nat) : T := List.replicate n 32
/-- Every text is only spaces, or something with other ends between spaces. Of a text of spaces, `amount` go, and IndexError comes if there are fewer; else as many as `amount` go from the front, and
what is then left of `amount` from the end; a negative amount takes all. -/
def StripSpec (f : T → Int → Py T) : Prop := (∀ s, f s 0 = .ok s) ∧ (∀ (n : Nat) (a : Int), a ≠ 0 → f (sp n) a = if 0 < a ∧ a ≤ n then .ok (sp (n - a.toNat)) else .error noIndex) ∧
  ∀ (l r : Nat) (m : T) (a : Int), m ≠ [] → m.head? ≠ some 32 → m.getLast? ≠ some 32 → a ≠ 0 →
    f (sp l ++ m ++ sp r) a = .ok (if a < 0 then m else sp (l - a.toNat) ++ m ++ sp (r - (a.toNat - l)))
theorem spaces_zero (s : T) : spaces s 0 = .ok (0, 0) := by cases s <;> simp [spaces]
theorem spaces_all : ∀ (n : Nat) (a : Int), a ≠ 0 → spaces (sp n) a = if 0 < a ∧ a ≤ n then .ok (a.toNat, 0) else .error noIndex
  | 0, a, h => by simp only [sp, List.replicate_zero, spaces, if_neg h]; rw [if_neg (by omega)]
  | n + 1, a, h => by
    have : sp (n + 1) = 32 :: sp n := rfl
    rw [this, spaces, if_neg h]; simp only [if_true]
    by_cases h1 : a = 1
    · subst h1; rw [show (1 : Int) - 1 = 0 from rfl, spaces_zero, if_pos (by omega)]; rfl
    · rw [spaces_all n (a - 1) (by omega)]
      by_cases h2 : 0 < a ∧ a ≤ ((n + 1 : Nat) : Int)
      · rw [if_pos h2, if_pos (by omega)]; show Except.ok _ = _; congr 2; omega
      · rw [if_neg h2, if_neg (by omega)]; rfl
theorem spaces_some : ∀ (l : Nat) (m : T) (a : Int), m ≠ [] → m.head? ≠ some 32 → spaces (sp l ++ m) a = .ok (if a < 0 then l else min l a.toNat, if a < 0 then a - l else ((a.toNat - l : Nat) : Int))
  | 0, m, a, hm, hh => by
    cases m with
    | nil => exact absurd rfl hm
    | cons c r =>
      have : c ≠ 32 := fun h => hh (by rw [h]; rfl)
      by_cases h : a = 0
      · subst h; simp [sp, spaces]
      · simp only [sp, List.replicate_zero, List.nil_append, spaces, if_neg h, if_neg this]; congr 2
        · split <;> simp
        · split <;> omega
  | l + 1, m, a, hm, hh => by
    have : sp (l + 1) ++ m = 32 :: (sp l ++ m) := rfl
    by_cases h : a = 0
    · subst h; rw [spaces_zero]; simp
    · rw [this, spaces, if_neg h]; simp only [if_true]
      rw [spaces_some l m (a - 1) hm hh]; show Except.ok _ = _
      congr 2
      · by_cases h1 : a < 0
        · rw [if_pos (by omega), if_pos h1]
        · rw [if_neg (by omega), if_neg h1]; omega
      · by_cases h1 : a < 0
        · rw [if_pos (by omega), if_pos h1]; push_cast; omega
        · rw [if_neg (by omega), if_neg h1]; congr 1; omega
theorem sp_length (n : Nat) : (sp n).length = n := List.length_replicate ..
theorem sp_reverse (n : Nat) : (sp n).reverse = sp n := List.reverse_replicate ..
theorem sp_drop (n k : Nat) : (sp n).drop k = sp (n - k) := List.drop_replicate ..
theorem sp_take (n k : Nat) : (sp n).take k = sp (min k n) := List.take_replicate ..
theorem strip_eq {s : T} {a a' b : Int} {l r : Nat} (h : spaces s a = .ok (l, a')) (h' : spaces s.reverse a' = .ok (r, b)) : stripPadding s a = .ok ((s.take (s.length - r)).drop l) := by
  unfold stripPadding; rw [h]; show (do let (r, _) ← spaces s.reverse a'; _) = _; rw [h']; rfl
theorem head_app {m t : T} (h : m ≠ []) (hh : m.head? ≠ some 32) : (m ++ t).head? ≠ some 32 := by
  cases m with
  | nil => exact absurd rfl h
  | cons c r => exact hh
theorem strip_proven : StripSpec stripPadding := by
  refine ⟨fun s => ?_, fun n a h => ?_, fun l r m a hm hh hl ha => ?_⟩
  · rw [strip_eq (spaces_zero s) (spaces_zero _)]; simp
  · by_cases h1 : 0 < a ∧ a ≤ n
    · rw [if_pos h1, strip_eq (by rw [spaces_all n a h, if_pos h1]) (spaces_zero _)]; simp [sp_drop]
    · rw [if_neg h1]; unfold stripPadding; rw [spaces_all n a h, if_neg h1]; rfl
  · have h1 := spaces_some l (m ++ sp r) a (by simp [hm]) (head_app hm hh)
    have h2 := spaces_some r (m.reverse ++ sp l) (if a < 0 then a - l else ((a.toNat - l : Nat) : Int)) (by simp [hm]) (head_app (by simpa using hm) (by rw [List.head?_reverse]; exact hl))
    have e : (sp l ++ m ++ sp r).reverse = sp r ++ (m.reverse ++ sp l) := by simp [sp_reverse]
    rw [← List.append_assoc] at h1
    rw [strip_eq h1 (by rw [e]; exact h2)]
    congr 1
    by_cases h3 : a < 0
    · rw [if_pos h3, if_pos h3, if_pos h3, if_pos (by omega)]
      rw [show (sp l ++ m ++ sp r).length - r = (sp l ++ m).length by simp [sp_length]; omega, List.take_left, List.drop_left' (sp_length l)]
    · simp only [if_neg h3]
      rw [if_neg (by omega), List.append_assoc, List.drop_take]
      have : (sp l ++ (m ++ sp r)).drop (min l a.toNat) = sp (l - a.toNat) ++ (m ++ sp r) := by
        rw [List.drop_append_of_le_length (by rw [sp_length]; omega), sp_drop]; congr 2; omega
      rw [this]
      have hl : (sp l ++ (m ++ sp r)).length - min r ((a.toNat - l : Nat) : Int).toNat - min l a.toNat = (sp (l - a.toNat) ++ m).length + (r - (a.toNat - l)) := by simp only [List.length_append, sp_length]; omega
      rw [hl, ← List.append_assoc (sp (l - a.toNat)) m, List.take_length_add_append, sp_take]
      congr 2; omega

/-! ### The parts of a text -/

/-- `split` gives the only list of texts without `c` that `c` joins to `s`. -/
def SplitSpec (f : Nat → T → List T) : Prop := ∀ c s l, f c s = l ↔ join [c] l = s ∧ l ≠ [] ∧ ∀ p ∈ l, c ∉ p
theorem split_ne (c : Nat) : ∀ s, split c s ≠ []
  | [] => by simp [split]
  | x :: r => by unfold split; split; · simp
                 · split <;> simp
theorem split_free (c : Nat) : ∀ (p : T), c ∉ p → split c p = [p]
  | [], _ => rfl
  | x :: r, h => by
    have hx : x ≠ c := fun h' => h (by simp [h'])
    rw [split, if_neg hx, split_free c r fun h' => h (by simp [h'])]
theorem split_app (c : Nat) (s : T) : ∀ (p : T), c ∉ p → split c (p ++ c :: s) = p :: split c s
  | [], _ => by simp [split]
  | x :: r, h => by
    have hx : x ≠ c := fun h' => h (by simp [h'])
    rw [List.cons_append, split, if_neg hx, split_app c s r fun h' => h (by simp [h'])]
theorem split_join (c : Nat) : ∀ l : List T, l ≠ [] → (∀ p ∈ l, c ∉ p) → split c (join [c] l) = l
  | [], h, _ => absurd rfl h
  | [p], _, h => split_free c p (h p (by simp))
  | p :: q :: r, _, h => by
    rw [join, List.append_assoc, List.singleton_append, split_app c _ p (h p (by simp)), split_join c (q :: r) (by simp) fun p hp => h p (by simp [hp])]
    simp
theorem split_ok (c : Nat) : ∀ s, join [c] (split c s) = s ∧ ∀ p ∈ split c s, c ∉ p
  | [] => by simp [split, join]
  | x :: r => by
    obtain ⟨h1, h2⟩ := split_ok c r
    have hn := split_ne c r
    rw [split]
    by_cases hx : x = c
    · rw [if_pos hx]
      cases hs : split c r with
      | nil => exact absurd hs hn
      | cons a l => rw [hs] at h1 h2; refine ⟨by rw [join, h1, hx]; rfl; simp, ?_⟩; intro p hp; rcases List.mem_cons.1 hp with rfl | hp; · simp
                    · exact h2 p hp
    · rw [if_neg hx]
      cases hs : split c r with
      | nil => exact absurd hs hn
      | cons a l =>
        rw [hs] at h1 h2
        refine ⟨?_, ?_⟩
        · cases l with
          | nil => simp only [join] at h1 ⊢; rw [h1]
          | cons b l => simp only [join] at h1 ⊢; rw [← h1]; simp
        · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · simp only [List.mem_cons, not_or]; exact ⟨fun h => hx h.symm, h2 a (by simp)⟩
          · exact h2 p (by simp [hp])
theorem split_proven : SplitSpec split := fun c s l => ⟨fun h => by subst h; exact ⟨(split_ok c s).1, split_ne c s, (split_ok c s).2⟩, fun ⟨h1, h2, h3⟩ => by rw [← h1]; exact split_join c l h2 h3⟩
/-- `cut` gives what is before and behind the first `c`. -/
theorem cut_some {c : Nat} {s a b : T} : cut c s = some (a, b) ↔ s = a ++ c :: b ∧ c ∉ a := by
  have key : ∀ (a b : T), c ∉ a → (a ++ c :: b).takeWhile (· ≠ c) = a ∧ (a ++ c :: b).dropWhile (· ≠ c) = c :: b := by
    intro a b h
    induction a with
    | nil => simp
    | cons x a ih =>
      have hx : x ≠ c := fun h' => h (by simp [h'])
      have := ih fun h' => h (by simp [h'])
      simp [hx, this.1, this.2] at *
      exact this
  constructor
  · intro h
    unfold cut at h
    split at h
    · rename_i hm
      obtain ⟨p, q, rfl, hp⟩ := List.eq_append_cons_of_mem hm
      obtain ⟨k1, k2⟩ := key p q hp
      rw [k1, k2] at h; cases h; exact ⟨rfl, hp⟩
    · cases h
  · rintro ⟨rfl, h⟩
    unfold cut; rw [if_pos (by simp), (key a b h).1, (key a b h).2]; rfl
theorem cut_none {c : Nat} {s : T} : cut c s = none ↔ c ∉ s := by unfold cut; split <;> simp [*]
end PyLean.TextLibs.Lc
