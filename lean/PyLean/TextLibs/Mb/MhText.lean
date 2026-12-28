import PyLean.TextLibs.Mb.Mh
import PyLean.TextLibs.Mb.MaildirSpec

/-! What the texts and lists of `MH` are: the numbers in a directory, a line of `.mh_sequences` as it is read and as it is written, the new sequences of a message, the new numbers of `pack`. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb.Mh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Mb.Md (pj parts)

/-! ### Sorted lists -/

theorem insKey_perm (i : Int) : ∀ l, (insKey i l).Perm (i :: l)
  | [] => List.Perm.refl _
  | j :: l => by unfold insKey; split; exact List.Perm.refl _; exact ((insKey_perm i l).cons j).trans (List.Perm.swap i j l)
theorem insKey_up (i : Int) : ∀ l : List Int, l.Pairwise (· ≤ ·) → (insKey i l).Pairwise (· ≤ ·)
  | [], _ => by simp [insKey]
  | j :: l, h => by
    unfold insKey; rw [List.pairwise_cons] at h
    split
    · rename_i c; exact List.pairwise_cons.2 ⟨fun x m => by rcases List.mem_cons.1 m with m | m; exact m ▸ c; exact Int.le_trans c (h.1 x m), List.pairwise_cons.2 h⟩
    · rename_i c; exact List.pairwise_cons.2 ⟨fun x m => by rcases List.mem_cons.1 ((insKey_perm i l).mem_iff.1 m) with m | m; subst m; omega; exact h.1 x m, insKey_up i l h.2⟩
theorem sortI_perm : ∀ l, (sortI l).Perm l
  | [] => List.Perm.refl _
  | i :: l => (insKey_perm i (sortI l)).trans ((sortI_perm l).cons i)
theorem sortI_up : ∀ l, (sortI l).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | i :: l => insKey_up i _ (sortI_up l)
/-- A sorted row with the same numbers is the same. -/
theorem sorted_one : ∀ {a b : List Int}, a.Pairwise (· ≤ ·) → b.Pairwise (· ≤ ·) → a.Perm b → a = b
  | [], b, _, _, p => (List.nil_perm.1 p).symm ▸ rfl
  | x :: a, [], _, _, p => absurd p.length_eq (by simp)
  | x :: a, y :: b, h, g, p => by
    have hx := List.pairwise_cons.1 h; have gx := List.pairwise_cons.1 g
    have e : x = y := by
      have m : x ∈ y :: b := p.mem_iff.1 List.mem_cons_self
      have n : y ∈ x :: a := p.mem_iff.2 List.mem_cons_self
      rcases List.mem_cons.1 m with m | m; exact m
      rcases List.mem_cons.1 n with n | n; exact n.symm
      have := hx.1 y n; have := gx.1 x m; omega
    subst e; rw [sorted_one hx.2 gx.2 (List.perm_cons x |>.1 p)]
theorem eraseDups_nodup : ∀ (n : Nat) (l : List Int), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | n + 1, x :: r, h => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨fun c => ?_, eraseDups_nodup n _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h))⟩
    have := (List.mem_filter.1 (List.mem_eraseDups.1 c)).2; simp at this
theorem sortS_mem {l : List Int} {k : Int} : k ∈ sortS l ↔ k ∈ l := (sortI_perm _).mem_iff.trans List.mem_eraseDups
theorem sortS_up (l : List Int) : (sortS l).Pairwise (· < ·) := by
  have a := sortI_up l.eraseDups
  have b : (sortS l).Nodup := (sortI_perm _).nodup_iff.2 (eraseDups_nodup _ l (Nat.le_refl _))
  refine (List.Pairwise.and a b).imp fun h => ?_
  have := h.1; have := h.2; omega
/-- A strictly sorted row is given by its members. -/
theorem strict_one : ∀ {a b : List Int}, a.Pairwise (· < ·) → b.Pairwise (· < ·) → (∀ k, k ∈ a ↔ k ∈ b) → a = b := by
  intro a b h g m
  refine sorted_one (h.imp Int.le_of_lt) (g.imp Int.le_of_lt) ((List.perm_ext_iff_of_nodup (h.imp fun h e => by omega) (g.imp fun h e => by omega)).2 m)

/-! ### The names that are numbers -/

theorem ints_eq : ∀ l : List T, ints l = match (l.filter fun e => isdig e).find? fun e => (int_ e).isNone with | some e => .error (badInt e) | none => .ok ((l.filter fun e => isdig e).filterMap int_)
  | [] => rfl
  | e :: l => by
    unfold ints; by_cases c : isdig e = true
    · rw [ite_eq_left c, List.filter_cons_of_pos (by simpa using c)]
      cases i : int_ e with
      | none => dsimp only; rw [List.find?_cons_of_pos (by simp [i])]
      | some k => dsimp only; rw [ints_eq l, List.find?_cons_of_neg (by simp [i]), List.filterMap_cons_some i]; split <;> rfl
    · rw [ite_eq_right c, List.filter_cons_of_neg (by simpa using c)]; exact ints_eq l

/-! ### A line of .mh_sequences that is read -/

/-- A part of a line stands for the numbers from `a` to `b`: it is a number, or two ints with a `-` between them. -/
def Part (w : T) (a b : Int) : Prop := (isdig w = true ∧ int_ w = some a ∧ b = a) ∨ (isdig w = false ∧ ∃ x y, w = x ++ 45 :: y ∧ 45 ∉ x ∧ 45 ∉ y ∧ int_ x = some a ∧ int_ y = some b)
/-- The line is `<name>:<parts>` with one colon; the parts, between white space, are all good, and `l` are, sorted and each once, the messages among their numbers. -/
def Line (all : List Int) (line : T) (name : T) (l : List Int) : Prop := ∃ rest, line = name ++ 58 :: rest ∧ 58 ∉ name ∧ 58 ∉ rest ∧ (∀ w ∈ wds rest, ∃ a b, Part w a b) ∧
  l.Pairwise (· < ·) ∧ ∀ k, k ∈ l ↔ k ∈ all ∧ ∃ w ∈ wds rest, ∃ a b, Part w a b ∧ a ≤ k ∧ k ≤ b
theorem parts_no (c : Nat) : ∀ t : T, c ∉ t → parts c t = [t]
  | [], _ => rfl
  | x :: t, h => by simp at h; unfold parts; rw [ite_eq_right (Ne.symm h.1), parts_no c t h.2]
theorem parts_app (c : Nat) (r : T) : ∀ t : T, c ∉ t → parts c (t ++ c :: r) = t :: parts c r
  | [], _ => by show parts c (c :: r) = _; rw [parts, ite_eq_left rfl]
  | x :: t, h => by simp at h; show parts c (x :: (t ++ c :: r)) = _; rw [parts, ite_eq_right (Ne.symm h.1), parts_app c r t h.2]
theorem parts_two {c : Nat} : ∀ {t a b : T}, parts c t = [a, b] ↔ t = a ++ c :: b ∧ c ∉ a ∧ c ∉ b := by
  have one : ∀ {t a : T}, parts c t = [a] → t = a ∧ c ∉ a := by
    intro t; induction t with
    | nil => intro a h; simp [parts] at h; subst h; simp
    | cons x t ih =>
      intro a h; rw [parts] at h; split at h
      · simp at h; exact absurd h.2 (Md.parts_ne c t)
      · rename_i n; cases e : parts c t with
        | nil => exact absurd e (Md.parts_ne c t)
        | cons y l => rw [e] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, q⟩ := ih e; exact ⟨rfl, by simp [Ne.symm n, q]⟩
  intro t; induction t with
  | nil => intro a b; simp [parts]
  | cons x t ih =>
    intro a b; constructor
    · intro h; rw [parts] at h; split at h
      · rename_i n; subst n; injection h with h1 h2; subst h1; obtain ⟨rfl, q⟩ := one h2; exact ⟨rfl, by simp, q⟩
      · rename_i n; cases e : parts c t with
        | nil => exact absurd e (Md.parts_ne c t)
        | cons y l => rw [e] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, q, q'⟩ := ih.1 e; exact ⟨rfl, by simp [Ne.symm n, q], q'⟩
    · rintro ⟨h, p, q⟩; rw [h, parts_app c b a p, parts_no c b q]
theorem range_mem {a b k : Int} : k ∈ range a b ↔ a ≤ k ∧ k < b := by
  unfold range; rw [List.mem_map]; constructor
  · rintro ⟨i, m, rfl⟩; have := List.mem_range.1 m; omega
  · intro h; exact ⟨(k - a).toNat, List.mem_range.2 (by omega), by omega⟩
theorem spec_iff (w : T) : (∀ l, spec w = some l → ∃ a b, Part w a b ∧ ∀ k, k ∈ l ↔ a ≤ k ∧ k ≤ b) ∧ (spec w = none → ¬∃ a b, Part w a b) := by
  unfold spec Part
  cases d : isdig w with
  | true =>
    cases i : int_ w with
    | none => simp
    | some a => refine ⟨fun l h => ?_, by simp⟩; simp at h; subst h; exact ⟨a, a, .inl ⟨rfl, rfl, rfl⟩, fun k => by simp; omega⟩
  | false =>
    rw [ite_eq_right (by decide)]
    have key : ∀ a b, (∃ x y, w = x ++ 45 :: y ∧ 45 ∉ x ∧ 45 ∉ y ∧ int_ x = some a ∧ int_ y = some b) ↔ ∃ x y, parts 45 w = [x, y] ∧ int_ x = some a ∧ int_ y = some b := by
      intro a b; constructor
      · rintro ⟨x, y, p, q, r, s, t⟩; exact ⟨x, y, parts_two.2 ⟨p, q, r⟩, s, t⟩
      · rintro ⟨x, y, p, s, t⟩; obtain ⟨p, q, r⟩ := parts_two.1 p; exact ⟨x, y, p, q, r, s, t⟩
    simp only [Bool.false_eq_true, false_and, true_and, false_or, key]
    split
    · rename_i x y e
      cases i : int_ x with
      | none => refine ⟨by simp, fun _ => ?_⟩; rintro ⟨a, b, x', y', p, q, r⟩; rw [e] at p; injection p with p _; subst p; rw [i] at q; simp at q
      | some a => cases j : int_ y with
        | none => refine ⟨by simp, fun _ => ?_⟩; rintro ⟨a, b, x', y', p, q, r⟩; rw [e] at p; injection p with _ p; injection p with p _; subst p; rw [j] at r; simp at r
        | some b => refine ⟨fun l h => ?_, by simp⟩; simp at h; subst h; exact ⟨a, b, ⟨x, y, e, i, j⟩, fun k => range_mem.trans (by omega)⟩
    · rename_i n; refine ⟨by simp, fun _ => ?_⟩; rintro ⟨a, b, x, y, p, _⟩; exact n x y p
theorem part_one {w : T} {a b a' b' : Int} (h : Part w a b) (g : Part w a' b') : a = a' ∧ b = b' := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, x, y, h2, h3, h4, h5, h6⟩ <;> rcases g with ⟨g1, g2, g3⟩ | ⟨g1, x', y', g2, g3, g4, g5, g6⟩
  · rw [h2] at g2; injection g2 with g2; omega
  · rw [h1] at g1; simp at g1
  · rw [h1] at g1; simp at g1
  · have e := (parts_two.2 ⟨h2, h3, h4⟩).symm.trans (parts_two.2 ⟨g2, g3, g4⟩)
    injection e with e1 e2; injection e2 with e2 _; subst e1 e2; rw [h5] at g5; rw [h6] at g6; injection g5 with g5; injection g6 with g6; exact ⟨g5, g6⟩
theorem specs_iff : ∀ ws : List T, (∀ l, specs ws = some l → (∀ w ∈ ws, ∃ a b, Part w a b) ∧ ∀ k, k ∈ l ↔ ∃ w ∈ ws, ∃ a b, Part w a b ∧ a ≤ k ∧ k ≤ b) ∧ (specs ws = none → ¬∀ w ∈ ws, ∃ a b, Part w a b)
  | [] => ⟨fun l h => by simp [specs] at h; subst h; simp, by simp [specs]⟩
  | w :: ws => by
    obtain ⟨p, q⟩ := spec_iff w; obtain ⟨p', q'⟩ := specs_iff ws
    unfold specs
    cases e : spec w with
    | none => exact ⟨by simp, fun _ h => q e (h w List.mem_cons_self)⟩
    | some l => cases e' : specs ws with
      | none => exact ⟨by simp, fun _ h => q' e' fun w m => h w (List.mem_cons_of_mem _ m)⟩
      | some l' =>
        refine ⟨fun r h => ?_, by simp⟩
        simp at h; subst h; obtain ⟨a, b, x, y⟩ := p l e; obtain ⟨x', y'⟩ := p' l' e'
        refine ⟨fun v m => by rcases List.mem_cons.1 m with rfl | m; exact ⟨a, b, x⟩; exact x' v m, fun k => ?_⟩
        rw [List.mem_append, y, y']; constructor
        · rintro (h | ⟨v, m, h⟩); exact ⟨w, List.mem_cons_self, a, b, x, h⟩; exact ⟨v, List.mem_cons_of_mem _ m, h⟩
        · rintro ⟨v, m, c, d, h, g⟩; rcases List.mem_cons.1 m with rfl | m
          · obtain ⟨rfl, rfl⟩ := part_one x h; exact .inl g
          · exact .inr ⟨v, m, c, d, h, g⟩
theorem parse_iff (all : List Int) (line name : T) (l : List Int) : parse all line = some (name, l) ↔ Line all line name l := by
  unfold parse Line; constructor
  · intro h; split at h
    · rename_i n c e
      obtain ⟨e, n1, n2⟩ := parts_two.1 e
      cases s : specs (wds c) with
      | none => rw [s] at h; simp at h
      | some r =>
        rw [s] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨p, q⟩ := (specs_iff _).1 r s
        exact ⟨c, e, n1, n2, p, (sortS_up r).filter _, fun k => by simp only [List.mem_filter, sortS_mem, q, decide_eq_true_eq]; exact And.comm⟩
    · simp at h
  · rintro ⟨c, e, n1, n2, p, u, q⟩
    rw [parts_two.2 ⟨e, n1, n2⟩]; dsimp only
    cases s : specs (wds c) with
    | none => exact absurd p ((specs_iff _).2 s)
    | some r =>
      simp; exact strict_one ((sortS_up r).filter _) u fun k => by simp only [List.mem_filter, sortS_mem, ((specs_iff _).1 r s).2, decide_eq_true_eq, q]; exact And.comm
theorem gone_put (name : T) (l : List Int) : ∀ d : Sq, ((d.map fun p => if p.1 = name then (name, l) else p).filter fun p => p.1 ≠ name) = d.filter fun p => p.1 ≠ name
  | [] => rfl
  | p :: d => by
    rw [List.map_cons]; by_cases c : p.1 = name
    · rw [ite_eq_left c, List.filter_cons_of_neg (by simp), List.filter_cons_of_neg (by simp [c]), gone_put name l d]
    · rw [ite_eq_right c, List.filter_cons_of_pos (by simp [c]), List.filter_cons_of_pos (by simp [c]), gone_put name l d]
/-- A sequence without a message takes the name away; else the name leads to it, at its old place if it has one. -/
theorem enter_eq (d : Sq) (name : T) (l : List Int) : enter d name l = if l = [] then d.filter fun p => p.1 ≠ name else putS d name l := by
  unfold enter; by_cases c : l = []
  · subst c; rw [ite_eq_left (show ([] : List Int).length = 0 from rfl), ite_eq_left rfl]; unfold putS; split
    · exact gone_put _ _ _
    · rw [List.filter_append]; simp
  · rw [ite_eq_right (by simpa using c), ite_eq_right c]

/-! ### A line that is written -/

/-- The rows of numbers that follow each other, as first and last -/
def runs : List Int → List (Int × Int)
  | [] => []
  | k :: l => match runs l with | (a, b) :: r => if a = k + 1 then (k, b) :: r else (k, k) :: (a, b) :: r | [] => [(k, k)]
/-- What is written for these rows: ` 3` for one number, ` 3-7` for more, and the line end. The last number of a row, `o`, is written together with what is behind it. -/
def pieces : Option Int → List (Int × Int) → List T
  | o, [] => [(match o with | some p => str p | none => []) ++ [10]]
  | o, (a, b) :: r => ((match o with | some p => str p | none => []) ++ cs " " ++ str a) :: if a = b then pieces none r else cs "-" :: pieces (some b) r
theorem runs_head (k : Int) (l : List Int) : ∃ b r, runs (k :: l) = (k, b) :: r ∧ k ≤ b := by
  induction l generalizing k with
  | nil => exact ⟨k, [], rfl, Int.le_refl _⟩
  | cons j l ih =>
    obtain ⟨b, r, e, h⟩ := ih j
    rw [runs, e]; dsimp only; split; exact ⟨b, r, rfl, by omega⟩; exact ⟨k, _, rfl, Int.le_refl _⟩
/-- Each row goes up, there is a gap between two of them, and their numbers are those of the list. -/
theorem runs_ok : ∀ l : List Int, l.Pairwise (· < ·) → (∀ p ∈ runs l, p.1 ≤ p.2) ∧ (runs l).Pairwise (fun p q => p.2 + 1 < q.1) ∧ ∀ k, k ∈ l ↔ ∃ p ∈ runs l, p.1 ≤ k ∧ k ≤ p.2
  | [], _ => by simp [runs]
  | k :: l, h => by
    obtain ⟨hk, hl⟩ := List.pairwise_cons.1 h
    obtain ⟨a, b, c⟩ := runs_ok l hl
    rw [runs]
    cases e : runs l with
    | nil => rw [e] at c; simp at c ⊢; intro x; constructor; rintro (h | h); omega; exact absurd h (c x); intro h; exact .inl (by omega)
    | cons p r =>
      obtain ⟨x, y⟩ := p; rw [e] at a b c
      have xy := a (x, y) List.mem_cons_self
      obtain ⟨b1, b2⟩ := List.pairwise_cons.1 b
      have kx : k < x := hk x ((c x).2 ⟨(x, y), List.mem_cons_self, Int.le_refl _, xy⟩)
      dsimp only at xy b1 ⊢; split
      · rename_i q; refine ⟨fun p m => ?_, List.pairwise_cons.2 ⟨b1, b2⟩, fun z => ?_⟩
        · rcases List.mem_cons.1 m with rfl | m; dsimp only; omega; exact a p (List.mem_cons_of_mem _ m)
        · rw [List.mem_cons, c]; constructor
          · rintro (rfl | ⟨p, m, g⟩); exact ⟨_, List.mem_cons_self, by dsimp only; omega⟩
            rcases List.mem_cons.1 m with rfl | m; exact ⟨_, List.mem_cons_self, by dsimp only at g ⊢; omega⟩; exact ⟨p, List.mem_cons_of_mem _ m, g⟩
          · rintro ⟨p, m, g⟩; rcases List.mem_cons.1 m with rfl | m
            · by_cases z = k; left; assumption; right; exact ⟨_, List.mem_cons_self, by dsimp only at g ⊢; omega⟩
            · exact .inr ⟨p, List.mem_cons_of_mem _ m, g⟩
      · rename_i q; refine ⟨fun p m => ?_, List.pairwise_cons.2 ⟨fun p m => ?_, b⟩, fun z => ?_⟩
        · rcases List.mem_cons.1 m with rfl | m; exact Int.le_refl _; exact a p m
        · dsimp only; rcases List.mem_cons.1 m with rfl | m; dsimp only; omega; have := b1 p m; omega
        · rw [List.mem_cons, c]; constructor
          · rintro (rfl | ⟨p, m, g⟩); exact ⟨_, List.mem_cons_self, Int.le_refl _, Int.le_refl _⟩; exact ⟨p, List.mem_cons_of_mem _ m, g⟩
          · rintro ⟨p, m, g⟩; rcases List.mem_cons.1 m with rfl | m; left; dsimp only at g; omega; exact .inr ⟨p, m, g⟩

/-! ### The sequences of a message, and the new numbers -/

theorem dups_filter {α : Type} [BEq α] [LawfulBEq α] (q : α → Bool) : ∀ (n : Nat) (l : List α), l.length ≤ n → (l.filter q).eraseDups = l.eraseDups.filter q
  | _, [], _ => by simp
  | n + 1, x :: l, h => by
    have ih := dups_filter q n (l.filter fun b => !b == x) (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h))
    rw [List.eraseDups_cons]
    by_cases c : q x = true
    · rw [List.filter_cons_of_pos c, List.eraseDups_cons, List.filter_cons_of_pos c, ← ih, List.filter_filter, List.filter_filter]
      congr 3; funext y; exact Bool.and_comm _ _
    · rw [List.filter_cons_of_neg c, List.filter_cons_of_neg c, ← ih, List.filter_filter]
      congr 1; refine List.filter_congr fun y _ => ?_
      by_cases e : y = x; subst e; simp [c]; simp [e]
/-- The key is added to each sequence that the message has, and taken away, once, from the others; the sequences that are new have only this key. -/
theorem merged_eq (pending : List T) (key : Int) (d : Sq) : merged pending key d =
    d.map (fun p => (p.1, if p.1 ∈ pending then p.2 ++ [key] else p.2.erase key)) ++ (pending.eraseDups.filter fun s => s ∉ d.map (·.1)).map fun s => (s, [key]) := by
  have e : (d.map fun p => if p.1 ∈ pending then (p.1, p.2 ++ [key]) else if key ∈ p.2 then (p.1, p.2.erase key) else p) = d.map fun p => (p.1, if p.1 ∈ pending then p.2 ++ [key] else p.2.erase key) := by
    refine List.map_congr_left fun p _ => ?_
    split; rfl; split; rfl; rename_i c; rw [List.erase_of_not_mem c]
  have g : ∀ (n : Nat) (l : List T) (x : Sq), l.length ≤ n → l.foldl (fun d s => if d.any (fun p => p.1 = s) = true then d else putS d s [key]) x = x ++ (l.eraseDups.filter fun s => s ∉ x.map (·.1)).map fun s => (s, [key]) := by
    intro n; induction n with
    | zero => intro l x h; rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)]; simp
    | succ n ih =>
      intro l x h; cases l with
      | nil => simp
      | cons s l =>
        have q : (x.any fun p => decide (p.1 = s)) = decide (s ∈ x.map (·.1)) := by rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map]
        have r : ∀ y : Sq, s ∈ y.map (·.1) → ((l.filter fun b => !b == s).eraseDups.filter fun s => s ∉ y.map (·.1)) = l.eraseDups.filter fun s => s ∉ y.map (·.1) := by
          intro y hy; rw [dups_filter _ _ l (Nat.le_refl _), List.filter_filter]; refine List.filter_congr fun t _ => ?_
          by_cases c : t = s; subst c; simp [hy]; simp [c]
        rw [List.foldl_cons, List.eraseDups_cons]
        by_cases c : s ∈ x.map (·.1)
        · rw [ite_eq_left (by rw [q]; simpa using c), ih l x (Nat.le_of_succ_le_succ h), List.filter_cons_of_neg (by simpa using c), r x c]
        · rw [ite_eq_right (by rw [q]; simpa using c), ih l _ (Nat.le_of_succ_le_succ h), List.filter_cons_of_pos (by simpa using c)]
          have pe : putS x s [key] = x ++ [(s, [key])] := by unfold putS; rw [ite_eq_right (by rw [q]; simpa using c)]
          rw [pe, ← r _ (by simp), List.append_assoc]; congr 1
          rw [List.map_cons, List.singleton_append]; congr 2
          refine List.filter_congr fun t m => ?_
          have : t ≠ s := by have := (List.mem_filter.1 (List.mem_eraseDups.1 m)).2; simpa using this
          simp [this]
  unfold merged; dsimp only; rw [e, g _ pending _ (Nat.le_refl _)]; congr 3; funext s
  rw [List.map_map]; rfl
end PyLean.TextLibs.Mb.Mh
