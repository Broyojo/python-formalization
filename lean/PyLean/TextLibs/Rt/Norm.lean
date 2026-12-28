import PyLean.TextLibs.PathModel
import PyLean.TextLibs.Zm.Put
import PyLean.TextLibs.Mb.Maildir

/-!
What `posixpath.normpath` gives, told by another algorithm than that of Lib/posixpath.py:345-371: the parts are read once from the right, with the number of `..` that wait for a part to take away.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Path PyLean.CoreLibs.Cli
open PyLean.TextLibs.Zm (splitAt joinWith)
open PyLean.TextLibs.Tb (T)

def dots : T := [46, 46]
/-- A part of a path that names something: not empty, not `.` and not `..` -/
def Plain (c : T) : Prop := c ≠ [] ∧ c ≠ [46] ∧ c ≠ dots
instance (c : T) : Decidable (Plain c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
/-- The parts from the right: how many `..` are left over, and the parts that stay -/
def fromRight : List T → Nat × List T
  | [] => (0, [])
  | c :: r => let (k, l) := fromRight r
    if c = [] ∨ c = [46] then (k, l) else if c = dots then (k + 1, l) else match k with
      | 0 => (0, c :: l)
      | k + 1 => (k, l)
/-- What stands before the parts: `//` for exactly two slashes, `/` for one or for three and more, else nothing -/
def rootOf (p : T) : T := (splitrootP p).2.1
def restOf (p : T) : T := (splitrootP p).2.2
/-- The parts of the normal path: below a root a `..` that is left over goes away -/
def normParts (p : T) : List T := (if rootOf p = [] then List.replicate (fromRight (splitAt 47 (restOf p))).1 dots else []) ++ (fromRight (splitAt 47 (restOf p))).2
/-- The root and the parts, or `.` for nothing -/
def norm (p : T) : T := let q := rootOf p ++ joinWith 47 (normParts p); if q = [] then [46] else q

theorem go_split (c : Nat) : ∀ (l a : List Nat), List.splitOnPPrepend (· == c) l a = match splitAt c l with | p :: r => (a.reverse ++ p) :: r | [] => [a.reverse]
  | [], a => by simp [splitAt]
  | x :: l, a => by
    unfold splitAt
    by_cases h : x = c
    · subst h; rw [List.splitOnPPrepend]; simp only [beq_self_eq_true, if_true]; show (a.reverse) :: List.splitOnPPrepend (· == x) l [] = _; rw [go_split]
      rcases hs : splitAt x l with _ | ⟨p, r⟩
      · cases l <;> simp [splitAt] at hs <;> split at hs <;> (try simp at hs) <;> split at hs <;> simp at hs
      · simp
    · rw [List.splitOnPPrepend]; simp only [beq_iff_eq, h, if_false]; rw [go_split]
      rcases hs : splitAt c l with _ | ⟨p, r⟩ <;> simp
theorem split_ne (c : Nat) (l : T) : splitAt c l ≠ [] := by
  cases l with
  | nil => simp [splitAt]
  | cons x l => unfold splitAt; split <;> (try split) <;> simp
theorem split_eq (c : Nat) (l : T) : l.splitOn c = splitAt c l := by
  unfold List.splitOn List.splitOnP; rw [go_split]
  rcases hs : splitAt c l with _ | ⟨p, r⟩
  · exact absurd hs (split_ne c l)
  · simp
theorem join_eq (c : Nat) : ∀ l : List T, List.intercalate [c] l = joinWith c l
  | [] => rfl
  | [p] => by simp [List.intercalate, List.intersperse, joinWith]
  | p :: q :: l => by
    have := join_eq c (q :: l)
    simp only [List.intercalate, List.intersperse, List.flatten_cons, joinWith] at this ⊢
    rw [← this]; simp

/-- One pass of the loop of `normpath` -/
def step (root : T) (acc : List T) (c : T) : List T :=
  if c.isEmpty || c == [46] then acc
  else if c != [46, 46] || (root.isEmpty && acc.isEmpty) || (!acc.isEmpty && acc.getLast? == some [46, 46]) then acc ++ [c]
  else if !acc.isEmpty then acc.dropLast
  else acc
theorem fold_right (root : T) : ∀ (r : List T) (j : Nat) (l : List T), (∀ c ∈ l, Plain c) → (root ≠ [] → j = 0) →
    r.foldl (step root) (List.replicate j dots ++ l) =
      (if root = [] then List.replicate (j + ((fromRight r).1 - l.length)) dots else []) ++ l.take (l.length - (fromRight r).1) ++ (fromRight r).2
  | [], j, l, _, h => by
    by_cases hr : root = []
    · simp [fromRight, hr]
    · simp [fromRight, hr, h hr]
  | c :: r, j, l, hl, h => by
    rw [List.foldl_cons]
    by_cases h1 : c = [] ∨ c = [46]
    · have e : step root (List.replicate j dots ++ l) c = List.replicate j dots ++ l := by unfold step; rcases h1 with rfl | rfl <;> simp
      rw [e, fold_right root r j l hl h]; simp only [fromRight, h1, if_true]
    have h1' := h1; rw [not_or] at h1'
    by_cases h2 : c = dots
    · subst h2
      rcases List.eq_nil_or_concat l with rfl | ⟨l, x, rfl⟩
      · by_cases hr : root = []
        · have e : step root (List.replicate j dots ++ []) dots = List.replicate (j + 1) dots ++ [] := by
            unfold step; rw [List.replicate_succ']; cases j with
            | zero => simp [hr, dots]
            | succ j => rw [List.replicate_succ']; simp [dots]
          rw [e, fold_right root r (j + 1) [] hl fun hn => absurd hr hn]
          simp only [fromRight, h1, if_false, if_true, hr, List.length_nil, Nat.sub_zero, Nat.add_assoc, Nat.add_comm 1, List.take_nil]
        · have e : step root (List.replicate j dots ++ []) dots = List.replicate j dots ++ [] := by rw [h hr]; simp [step, dots, hr]
          rw [e, fold_right root r j [] hl h]
          simp only [fromRight, h1, if_false, if_true, hr]; simp
      · have hx := hl x (by simp)
        have e : step root (List.replicate j dots ++ l.concat x) dots = List.replicate j dots ++ l := by
          have h3 : ¬x = [46, 46] := hx.2.2
          unfold step; simp [dots, h3, ← List.append_assoc]
        rw [e, fold_right root r j l (fun c m => hl c (by simp [m])) h]
        simp only [fromRight, h1, if_false, if_true, List.concat_eq_append, List.length_append, List.length_cons, List.length_nil]
        rw [show l.length + (0 + 1) - ((fromRight r).1 + 1) = l.length - (fromRight r).1 by omega, show (fromRight r).1 + 1 - (l.length + (0 + 1)) = (fromRight r).1 - l.length by omega,
          List.take_append_of_le_length (by omega)]
    · have hc : Plain c := ⟨h1'.1, h1'.2, h2⟩
      have e : step root (List.replicate j dots ++ l) c = List.replicate j dots ++ (l ++ [c]) := by
        have h3 : ¬c = [46, 46] := h2
        unfold step; simp [h1'.1, h1'.2, h3]
      rw [e, fold_right root r j (l ++ [c]) (fun x m => by rcases List.mem_append.1 m with m | m; exact hl x m; simp at m; exact m ▸ hc) h]
      simp only [fromRight, h1, h2, if_false, List.length_append, List.length_cons, List.length_nil]
      rcases hk : fromRight r with ⟨_ | k, q⟩
      · dsimp only; rw [List.take_of_length_le (by simp)]; simp
      · dsimp only
        rw [show l.length + (0 + 1) - (k + 1) = l.length - k by omega, show k + 1 - (l.length + (0 + 1)) = k - l.length by omega, List.take_append_of_le_length (by omega)]
/-- `normpath` is what the parts from the right give, for every text. -/
theorem norm_is (p : T) : normpathPy p = norm p := by
  unfold normpathPy norm
  by_cases h : p = []
  · subst h; decide
  · have h' : p.isEmpty = false := by simpa using h
    simp only [h', Bool.false_eq_true, if_false]
    have e := fold_right (rootOf p) (splitAt 47 (restOf p)) 0 [] (by simp) (fun _ => rfl)
    simp only [List.replicate_zero, List.append_nil, List.length_nil, Nat.zero_add, Nat.sub_zero, List.take_nil, List.nil_append] at e
    have e2 : rootOf p ++ List.intercalate [47] (((restOf p).splitOn 47).foldl (step (rootOf p)) []) = rootOf p ++ joinWith 47 (normParts p) := by rw [split_eq, e, join_eq]; rfl
    show (if (rootOf p ++ List.intercalate [47] (((restOf p).splitOn 47).foldl (step (rootOf p)) [])).isEmpty = true then [46] else rootOf p ++ List.intercalate [47] (((restOf p).splitOn 47).foldl (step (rootOf p)) [])) = _
    rw [e2]
    simp only [List.isEmpty_iff]

/-! ### The parts of the result -/

theorem right_plain : ∀ r : List T, ∀ c ∈ (fromRight r).2, Plain c ∧ c ∈ r
  | [], c, m => by simp [fromRight] at m
  | x :: r, c, m => by
    have ih := right_plain r
    unfold fromRight at m
    rcases hk : fromRight r with ⟨_ | k, q⟩ <;> rw [hk] at m ih <;> dsimp only at m ih <;> (repeat' split at m) <;> rename_i h1 <;> (try exact ⟨(ih c m).1, List.mem_cons_of_mem _ (ih c m).2⟩)
    rename_i h0
    rcases List.mem_cons.1 m with rfl | m
    · rw [not_or] at h0; exact ⟨⟨h0.1, h0.2, h1⟩, List.mem_cons_self⟩
    · exact ⟨(ih c m).1, List.mem_cons_of_mem _ (ih c m).2⟩
/-- Without a part `..` the parts that name something all stay, and nothing else. -/
theorem right_flat : ∀ r : List T, dots ∉ r → fromRight r = (0, r.filter fun c => decide (Plain c))
  | [], _ => rfl
  | x :: r, h => by
    have h1 : x ≠ dots := fun e => h (e ▸ List.mem_cons_self)
    unfold fromRight; rw [right_flat r fun m => h (List.mem_cons_of_mem _ m)]
    by_cases h2 : x = [] ∨ x = [46]
    · have : ¬Plain x := fun p => h2.elim p.1 p.2.1
      simp [h2, this]
    · have : Plain x := by rw [not_or] at h2; exact ⟨h2.1, h2.2, h1⟩
      simp [h2, h1, this]
/-- What stands on the right without `..` stays behind what is left of the rest. -/
theorem right_app : ∀ (a b : List T), dots ∉ b → fromRight (a ++ b) = ((fromRight a).1, (fromRight a).2 ++ b.filter fun c => decide (Plain c))
  | [], b, h => by simp [right_flat b h, fromRight]
  | x :: a, b, h => by
    rw [List.cons_append]; unfold fromRight; rw [right_app a b h]
    rcases fromRight a with ⟨_ | k, q⟩ <;> dsimp only <;> (repeat' split) <;> simp

theorem split_parts (c : Nat) : ∀ (l : T), ∀ p ∈ splitAt c l, c ∉ p
  | [], p, m => by simp [splitAt] at m; simp [m]
  | x :: l, p, m => by
    have ih := split_parts c l
    unfold splitAt at m; split at m
    · rcases List.mem_cons.1 m with rfl | m; simp; exact ih p m
    · rename_i hx; split at m
      · rename_i q r e; rw [e] at ih
        rcases List.mem_cons.1 m with rfl | m
        · intro h; rcases List.mem_cons.1 h with h | h; exact hx h.symm; exact ih q List.mem_cons_self h
        · exact ih p (List.mem_cons_of_mem _ m)
      · simp at m; subst m; intro h; simp at h; exact hx h.symm
theorem split_app (c : Nat) : ∀ (a b : T), splitAt c (a ++ c :: b) = splitAt c a ++ splitAt c b
  | [], b => by simp [splitAt]
  | x :: a, b => by
    rw [List.cons_append, splitAt, split_app c a b, splitAt]
    split
    · rfl
    · rcases hs : splitAt c a with _ | ⟨p, r⟩
      · exact absurd hs (split_ne c a)
      · rfl
/-- A text without the separator is one part. -/
theorem split_one (c : Nat) : ∀ {p : T}, c ∉ p → splitAt c p = [p]
  | [], _ => rfl
  | x :: p, h => by
    have h1 : x ≠ c := fun e => h (e ▸ List.mem_cons_self)
    unfold splitAt; rw [split_one c fun m => h (List.mem_cons_of_mem _ m), if_neg h1]
theorem split_join (c : Nat) : ∀ {l : List T}, l ≠ [] → (∀ p ∈ l, c ∉ p) → splitAt c (joinWith c l) = l
  | [], h, _ => absurd rfl h
  | [p], _, h => split_one c (h p (by simp))
  | p :: q :: l, _, h => by
    unfold joinWith; rw [split_app, split_one c (h p (by simp)), split_join c (by simp) fun x m => h x (List.mem_cons_of_mem _ m)]; rfl
end PyLean.TextLibs.Rt
