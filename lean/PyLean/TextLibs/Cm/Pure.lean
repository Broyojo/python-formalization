import PyLean.TextLibs.Cm.Body

/-! What the functions of Lib/cmd.py do on texts and lists of texts: blanks at the ends, sorted names, and the columns of `columnize`. -/

namespace PyLean.TextLibs.Cm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

theorem dropWhile_split {α : Type} (p : α → Bool) : ∀ s : List α, ∃ l, s = l ++ s.dropWhile p ∧ (∀ c ∈ l, p c = true) ∧ ∀ c, (s.dropWhile p).head? = some c → p c = false
  | [] => ⟨[], rfl, by simp, by simp⟩
  | x :: s => by
    by_cases h : p x = true
    · obtain ⟨l, h1, h2, h3⟩ := dropWhile_split p s
      rw [List.dropWhile_cons_of_pos h]
      exact ⟨x :: l, by rw [List.cons_append, ← h1], by simpa using ⟨h, h2⟩, h3⟩
    · rw [List.dropWhile_cons_of_neg h]
      exact ⟨[], rfl, by simp, by simpa using h⟩
theorem split_dropWhile {α : Type} (p : α → Bool) (m : List α) (h : ∀ c, m.head? = some c → p c = false) : ∀ l : List α, (∀ c ∈ l, p c = true) → (l ++ m).dropWhile p = m
  | [], _ => by cases m with
    | nil => rfl
    | cons c m => rw [List.nil_append, List.dropWhile_cons_of_neg (by simp [h c rfl])]
  | c :: l, hl => by rw [List.cons_append, List.dropWhile_cons_of_pos (hl c (by simp)), split_dropWhile p m h l fun x hx => hl x (by simp [hx])]
/-- `s` without the line ends `\r` and `\n` behind it -/
def Chomp (s m : T) : Prop := ∃ r, s = m ++ r ∧ (∀ c ∈ r, c = 10 ∨ c = 13) ∧ ∀ c, m.getLast? = some c → ¬(c = 10 ∨ c = 13)
theorem chomp_iff (s m : T) : chomp s = m ↔ Chomp s m := by
  constructor
  · rintro rfl
    obtain ⟨l, h1, h2, h3⟩ := dropWhile_split (fun c => decide (c = 10 ∨ c = 13)) s.reverse
    refine ⟨l.reverse, ?_, fun c hc => by simpa using h2 c (by simpa using hc), fun c hc => ?_⟩
    · have := congrArg List.reverse h1; rw [List.reverse_reverse, List.reverse_append] at this; exact this
    · unfold chomp at hc; rw [List.getLast?_reverse] at hc; simpa using h3 c hc
  · rintro ⟨r, rfl, h2, h3⟩
    unfold chomp; rw [List.reverse_append, split_dropWhile _ m.reverse (fun c hc => by rw [List.head?_reverse] at hc; simpa using h3 c hc) _ (fun c hc => by simpa using h2 c (by simpa using hc)), List.reverse_reverse]
/-- `s` without the blanks around it -/
def Strip (s m : T) : Prop := ∃ l r, s = l ++ m ++ r ∧ (∀ c ∈ l, UnicodeObj.isSpace c = true) ∧ (∀ c ∈ r, UnicodeObj.isSpace c = true) ∧ (∀ c, m.head? = some c → UnicodeObj.isSpace c = false) ∧ ∀ c, m.getLast? = some c → UnicodeObj.isSpace c = false
theorem strip_iff (s m : T) : strip s = m ↔ Strip s m := by
  constructor
  · rintro rfl
    obtain ⟨l, h1, h2, h3⟩ := dropWhile_split UnicodeObj.isSpace s
    obtain ⟨r, g1, g2, g3⟩ := dropWhile_split UnicodeObj.isSpace (lstrip s).reverse
    have g : lstrip s = strip s ++ r.reverse := by have := congrArg List.reverse g1; rw [List.reverse_reverse, List.reverse_append] at this; exact this
    refine ⟨l, r.reverse, ?_, h2, fun c hc => g2 c (by simpa using hc), fun c hc => ?_, fun c hc => ?_⟩
    · rw [List.append_assoc, ← g]; exact h1
    · refine h3 c ?_
      show (lstrip s).head? = some c
      rw [g, List.head?_append, hc]; rfl
    · unfold strip at hc; rw [List.getLast?_reverse] at hc; exact g3 c hc
  · rintro ⟨l, r, rfl, h1, h2, h3, h4⟩
    by_cases hm : m = []
    · subst hm
      have : lstrip (l ++ [] ++ r) = [] := by
        unfold lstrip; have := split_dropWhile UnicodeObj.isSpace [] (by simp) (l ++ r) (fun c hc => by rcases List.mem_append.1 hc with h | h; exact h1 c h; exact h2 c h); simpa using this
      unfold strip; rw [this]; rfl
    · have e : lstrip (l ++ m ++ r) = m ++ r := by
        unfold lstrip; rw [List.append_assoc]; refine split_dropWhile _ _ (fun c hc => h3 c ?_) l h1
        rw [List.head?_append] at hc; cases m with
        | nil => exact absurd rfl hm
        | cons x m => exact hc
      unfold strip; rw [e, List.reverse_append]; unfold lstrip
      rw [split_dropWhile _ m.reverse (fun c hc => by rw [List.head?_reverse] at hc; exact h4 c hc) _ (fun c hc => h2 c (by simpa using hc)), List.reverse_reverse]
/-- `lstrip` -/
def LStrip (s m : T) : Prop := ∃ l, s = l ++ m ∧ (∀ c ∈ l, UnicodeObj.isSpace c = true) ∧ ∀ c, m.head? = some c → UnicodeObj.isSpace c = false
theorem lstrip_iff (s m : T) : lstrip s = m ↔ LStrip s m := by
  constructor
  · rintro rfl; exact dropWhile_split _ s
  · rintro ⟨l, rfl, h1, h2⟩; exact split_dropWhile _ _ h2 l h1
/-- `l` is `a` with only characters of `id`, and `b`, which does not start with one -/
def Cut (id l a b : T) : Prop := l = a ++ b ∧ (∀ c ∈ a, c ∈ id) ∧ ∀ c, b.head? = some c → c ∉ id
theorem cut_iff (id : T) : ∀ l a b : T, (l.take (scan id l) = a ∧ l.drop (scan id l) = b) ↔ Cut id l a b
  | [], a, b => by
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by simp [scan], by simp [scan]⟩
    · rintro ⟨h, _, _⟩; obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm; exact ⟨rfl, rfl⟩
  | c :: l, a, b => by
    unfold scan
    by_cases h : c ∈ id
    · rw [if_pos h, List.take_succ_cons, List.drop_succ_cons]
      constructor
      · rintro ⟨rfl, rfl⟩
        obtain ⟨h1, h2, h3⟩ := (cut_iff id l _ _).1 ⟨rfl, rfl⟩
        exact ⟨by rw [List.cons_append, ← h1], by simpa using ⟨h, h2⟩, h3⟩
      · rintro ⟨h1, h2, h3⟩
        cases a with
        | nil => simp only [List.nil_append] at h1; subst h1; exact absurd h (h3 c rfl)
        | cons x a =>
          rw [List.cons_append] at h1; cases h1
          obtain ⟨g1, g2⟩ := (cut_iff id (a ++ b) a b).2 ⟨rfl, fun x hx => h2 x (by simp [hx]), h3⟩
          exact ⟨by rw [g1], g2⟩
    · rw [if_neg h, List.take_zero, List.drop_zero]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by simp, by simpa using h⟩
      · rintro ⟨h1, h2, h3⟩
        cases a with
        | nil => exact ⟨rfl, h1⟩
        | cons x a => rw [List.cons_append] at h1; cases h1; exact absurd (h2 c (by simp)) h
/-- For a relation that says what `f x` is -/
theorem the {α : Type} {P Q : α → Prop} {a : α} (h : ∀ m, a = m ↔ P m) : (∀ m, P m → Q m) ↔ Q a := ⟨fun g => g a ((h a).1 rfl), fun g m hm => by rw [← (h m).2 hm]; exact g⟩

/-! ### Sorted lists -/

/-- In the order of texts, each once -/
def Asc (l : List T) : Prop := l.Pairwise (· < ·)
theorem asc_unique : ∀ a b : List T, Asc a → Asc b → (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => by have := (h y).2 (by simp); cases this
  | x :: a, [], _, _, h => by have := (h x).1 (by simp); cases this
  | x :: a, y :: b, ha, hb, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 ha
    obtain ⟨g1, g2⟩ := List.pairwise_cons.1 hb
    have e : x = y := by
      rcases List.mem_cons.1 ((h x).1 (by simp)) with e | e
      · exact e
      · rcases List.mem_cons.1 ((h y).2 (by simp)) with e' | e'
        · exact e'.symm
        · exact absurd (List.lt_trans (h1 y e') (g1 x e)) (List.lt_irrefl _)
    subst e
    rw [asc_unique a b h2 g2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
    · rcases List.mem_cons.1 ((h z).1 (by simp [hz])) with e | e
      · subst e; exact absurd (h1 z hz) (List.lt_irrefl _)
      · exact e
    · rcases List.mem_cons.1 ((h z).2 (by simp [hz])) with e | e
      · subst e; exact absurd (g1 z hz) (List.lt_irrefl _)
      · exact e
theorem insert_perm (a : T) : ∀ l, (insert a l).Perm (a :: l)
  | [] => .refl _
  | b :: r => by
    unfold insert; split
    · exact .refl _
    · exact ((insert_perm a r).cons b).trans (.swap a b r)
theorem sorted_perm : ∀ l, (sorted l).Perm l
  | [] => .refl _
  | a :: r => (insert_perm a _).trans ((sorted_perm r).cons a)
theorem mem_sorted (l : List T) (x : T) : x ∈ sorted l ↔ x ∈ l := (sorted_perm l).mem_iff
theorem insert_le (a : T) : ∀ l : List T, l.Pairwise (· ≤ ·) → (insert a l).Pairwise (· ≤ ·)
  | [], _ => by simp [insert]
  | b :: r, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    unfold insert; split
    · rename_i hab
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, h⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hab
      · exact List.le_trans hab (h1 x hx)
    · rename_i hab
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, insert_le a r h2⟩
      rcases List.mem_cons.1 ((insert_perm a r).mem_iff.1 hx) with rfl | hx
      · exact (List.le_total x b).resolve_left hab
      · exact h1 x hx
theorem sorted_le : ∀ l : List T, (sorted l).Pairwise (· ≤ ·)
  | [] => .nil
  | a :: r => insert_le a _ (sorted_le r)
theorem lt_of_le_ne {a b : T} (h : a ≤ b) (h' : a ≠ b) : a < b := by
  rcases Classical.em (a < b) with g | g
  · exact g
  · exact absurd (List.le_antisymm h (List.not_lt.1 g)) h'
theorem sorted_asc (l : List T) (h : l.Nodup) : Asc (sorted l) := by
  have h1 : (sorted l).Nodup := (sorted_perm l).nodup_iff.2 h
  exact ((sorted_le l).and h1).imp fun h => lt_of_le_ne h.1 h.2
theorem mem_dedup (x : T) : ∀ l, x ∈ dedup l ↔ x ∈ l
  | [] => Iff.rfl
  | a :: r => by
    unfold dedup; split
    · rename_i h; rw [mem_dedup x r]; constructor
      · intro h; simp [h]
      · intro h'; rcases List.mem_cons.1 h' with rfl | h'
        · exact h
        · exact h'
    · rw [List.mem_cons, List.mem_cons, mem_dedup x r]
theorem dedup_nodup : ∀ l : List T, (dedup l).Nodup
  | [] => List.nodup_nil
  | a :: r => by
    unfold dedup; split
    · exact dedup_nodup r
    · rename_i h; exact List.nodup_cons.2 ⟨fun h' => h ((mem_dedup a r).1 h'), dedup_nodup r⟩
/-- `sorted(set(l))` -/
theorem set_iff (l d : List T) : sorted (dedup l) = d ↔ Asc d ∧ ∀ x, x ∈ d ↔ x ∈ l := by
  have h1 := sorted_asc _ (dedup_nodup l)
  have h2 : ∀ x, x ∈ sorted (dedup l) ↔ x ∈ l := fun x => (mem_sorted _ x).trans (mem_dedup x l)
  constructor
  · rintro rfl; exact ⟨h1, h2⟩
  · rintro ⟨h3, h4⟩; exact asc_unique _ _ h1 h3 fun x => (h2 x).trans (h4 x).symm

/-! ### Columns -/

def maxLen (l : List T) : Nat := l.foldr (fun x m => max x.length m) 0
/-- With `r` rows, the length of the longest item of each column; the items go down the columns -/
def widths (l : List T) (r : Nat) : List Nat := (List.range ((l.length + r - 1) / r)).map fun c => maxLen ((l.drop (r * c)).take r)
/-- The width of all columns with two spaces between them -/
def total (ws : List Nat) : Int := (ws.map fun w : Nat => (w : Int) + 2).sum - 2
/-- The line of a row: the items of it without the empty ones at the end, each made as long as its column, and two spaces between -/
def Line (l : List T) (r : Nat) (n : Nat) (ws : List Nat) (i : Nat) (line : T) : Prop :=
  ∃ t e, (List.range n).map (fun c => (l[i + r * c]?).getD []) = t ++ e ∧ (∀ x ∈ e, x = []) ∧ t.getLast? ≠ some [] ∧ line = joinT (cs "  ") (pad t ws)
/-- The lines for at least two items: the smallest number of rows, less than the items, with which they are not wider than `width`; else each item on its own line as it is. -/
def Layout (l : List T) (width : Int) (ls : List T) : Prop :=
  (∃ r, 0 < r ∧ r < l.length ∧ total (widths l r) ≤ width ∧ (∀ r', 0 < r' → r' < r → ¬total (widths l r') ≤ width) ∧ ls.length = r ∧ ∀ i line, ls[i]? = some line → Line l r (widths l r).length (widths l r) i line) ∨
  (∀ r', 0 < r' → r' < l.length → ¬total (widths l r') ≤ width) ∧ ls = l
theorem colWidth_eq (l : List T) : ∀ (k i w : Nat), colWidth l i k w = max w (maxLen ((l.drop i).take k))
  | 0, i, w => by simp [colWidth, maxLen]
  | k + 1, i, w => by
    unfold colWidth
    cases h : l[i]? with
    | none => rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 h)]; simp [maxLen]
    | some x =>
      dsimp only
      obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.1 h
      rw [colWidth_eq l k (i + 1), List.drop_eq_getElem_cons hi, hx, List.take_succ_cons]
      simp only [maxLen, List.foldr_cons]; omega
theorem sum_nonneg : ∀ ws : List Nat, 0 ≤ (ws.map fun w : Nat => (w : Int) + 2).sum
  | [] => by simp
  | w :: ws => by have := sum_nonneg ws; simp only [List.map_cons, List.sum_cons]; omega
theorem cols_eq (l : List T) (width : Int) (r : Nat) : ∀ (k col : Nat) (tot : Int), let ws := (List.range' col k).map fun c => maxLen ((l.drop (r * c)).take r)
    ((cols l width r k col tot).2 ≤ width ↔ tot + (ws.map fun w : Nat => (w : Int) + 2).sum ≤ width) ∧ (tot + (ws.map fun w : Nat => (w : Int) + 2).sum ≤ width → (cols l width r k col tot).1 = ws)
  | 0, col, tot => by simp [cols]
  | k + 1, col, tot => by
    intro ws
    have hws : ws = maxLen ((l.drop (r * col)).take r) :: (List.range' (col + 1) k).map fun c => maxLen ((l.drop (r * c)).take r) := by simp only [ws, List.range'_succ, List.map_cons]
    have hw : colWidth l (r * col) r 0 = maxLen ((l.drop (r * col)).take r) := by rw [colWidth_eq]; simp
    rw [hws]; unfold cols; dsimp only; rw [hw]; simp only [List.map_cons, List.sum_cons]
    generalize maxLen ((l.drop (r * col)).take r) = w
    have hp := sum_nonneg ((List.range' (col + 1) k).map fun c => maxLen ((l.drop (r * c)).take r))
    by_cases h : tot + (w : Int) + 2 > width
    · rw [if_pos h]; dsimp only; exact ⟨⟨fun h' => by omega, fun h' => by omega⟩, fun h' => by omega⟩
    · rw [if_neg h]; dsimp only
      obtain ⟨h1, h2⟩ := cols_eq l width r k (col + 1) (tot + w + 2)
      exact ⟨h1.trans (by constructor <;> intro h <;> omega), fun h' => by rw [h2 (by omega)]⟩
theorem cols_all (l : List T) (width : Int) (r : Nat) : ((cols l width r ((l.length + r - 1) / r) 0 (-2)).2 ≤ width ↔ total (widths l r) ≤ width) ∧
    (total (widths l r) ≤ width → (cols l width r ((l.length + r - 1) / r) 0 (-2)).1 = widths l r) := by
  have := cols_eq l width r ((l.length + r - 1) / r) 0 (-2)
  dsimp only at this; rw [← List.range_eq_range'] at this
  unfold total; exact ⟨this.1.trans (by unfold widths; constructor <;> intro h <;> omega), fun h => this.2 (by unfold widths at h; omega)⟩
theorem pick_eq (l : List T) (width : Int) : ∀ (k r : Nat), 0 < r → k + r = l.length → (∃ m, r ≤ m ∧ m < l.length ∧ total (widths l m) ≤ width ∧ (∀ r', r ≤ r' → r' < m → ¬total (widths l r') ≤ width) ∧
    pick l width k r = (m, (l.length + m - 1) / m, widths l m)) ∨ (∀ r', r ≤ r' → r' < l.length → ¬total (widths l r') ≤ width) ∧ pick l width k r = (l.length, 1, [0])
  | 0, r, h, hk => .inr ⟨fun r' h1 h2 => by omega, rfl⟩
  | k + 1, r, h, hk => by
    obtain ⟨c1, c2⟩ := cols_all l width r
    unfold pick; dsimp only
    by_cases hf : total (widths l r) ≤ width
    · rw [if_pos (c1.2 hf), c2 hf]; exact .inl ⟨r, Nat.le_refl _, by omega, hf, fun r' h1 h2 => by omega, rfl⟩
    · rw [if_neg fun h => hf (c1.1 h)]
      have hs : ∀ (m r' : Nat), (∀ r', r + 1 ≤ r' → r' < m → ¬total (widths l r') ≤ width) → r ≤ r' → r' < m → ¬total (widths l r') ≤ width := fun m r' h' h1 h2 => by
        by_cases e : r' = r
        · subst e; exact hf
        · exact h' r' (by omega) h2
      rcases pick_eq l width k (r + 1) (by omega) (by omega) with ⟨m, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
      · exact .inl ⟨m, by omega, h2, h3, fun r' => hs m r' h4, h5⟩
      · exact .inr ⟨fun r' => hs _ r' h1, h2⟩
theorem line_iff (l : List T) (r n : Nat) (ws : List Nat) (i : Nat) (line : T) : row l r n ws i = line ↔ Line l r n ws i line := by
  unfold row Line; dsimp only
  generalize (List.range n).map (fun c => (l[i + r * c]?).getD []) = x
  constructor
  · rintro rfl
    obtain ⟨e, h1, h2, h3⟩ := dropWhile_split (fun t : T => decide (t = [])) x.reverse
    refine ⟨(x.reverse.dropWhile fun t => decide (t = [])).reverse, e.reverse, ?_, fun y hy => by simpa using h2 y (by simpa using hy), fun h => ?_, rfl⟩
    · have := congrArg List.reverse h1; rw [List.reverse_reverse, List.reverse_append] at this; exact this
    · rw [List.getLast?_reverse] at h; have := h3 _ h; simp at this
  · rintro ⟨t, e, rfl, h2, h3, rfl⟩
    rw [List.reverse_append, split_dropWhile _ t.reverse (fun c hc => by rw [List.head?_reverse] at hc; simp; rintro rfl; exact h3 hc) _ (fun c hc => by simpa using h2 c (by simpa using hc)), List.reverse_reverse]
theorem row_one (l : List T) (i : Nat) (h : i < l.length) : row l l.length 1 [0] i = l[i] := by
  unfold row; simp only [List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, Nat.add_zero, List.getElem?_eq_getElem h, Option.getD_some]
  by_cases e : l[i] = []
  · simp [e, pad, joinT]
  · simp [e, pad, joinT, ljust]
theorem ext_lines {r : Nat} {f : Nat → T} {ls : List T} (h1 : ls.length = r) (h2 : ∀ i line, ls[i]? = some line → f i = line) : (List.range r).map f = ls := by
  apply List.ext_getElem
  · simp [h1]
  · intro i h h'; simpa using h2 i _ (List.getElem?_eq_getElem h')
theorem layout_iff (l : List T) (width : Int) (hl : 2 ≤ l.length) (ls : List T) : layout l width = ls ↔ Layout l width ls := by
  have hn : ∀ r, (widths l r).length = (l.length + r - 1) / r := fun r => by simp [widths]
  unfold layout Layout
  rcases pick_eq l width (l.length - 1) 1 (by omega) (by omega) with ⟨m, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  · rw [h5]; dsimp only; rw [← hn m]
    constructor
    · rintro rfl
      refine .inl ⟨m, h1, h2, h3, h4, by simp, fun i line h => (line_iff ..).1 ?_⟩
      obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.1 h; simpa using h
    · rintro (⟨r, g1, g2, g3, g4, g5, g6⟩ | ⟨g1, _⟩)
      · have : r = m := by
          rcases Nat.lt_trichotomy r m with h | h | h
          · exact absurd g3 (h4 r g1 h)
          · exact h
          · exact absurd h3 (g4 m h1 h)
        subst this; exact ext_lines g5 fun i line h => (line_iff ..).2 (g6 i line h)
      · exact absurd h3 (g1 m h1 h2)
  · rw [h2]; dsimp only
    have e : (List.range l.length).map (row l l.length 1 [0]) = l := ext_lines rfl fun i line h => by obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.1 h; rw [row_one l i hi, h]
    rw [e]
    constructor
    · rintro rfl; exact .inr ⟨h1, rfl⟩
    · rintro (⟨r, g1, g2, g3, _⟩ | ⟨_, rfl⟩)
      · exact absurd g3 (h1 r g1 g2)
      · rfl

/-! ### No line is too long -/

theorem pad_len : ∀ (t : List T) (ws : List Nat), t.length ≤ ws.length → (∀ (i : Nat) (x : T) (w : Nat), t[i]? = some x → ws[i]? = some w → x.length ≤ w) → ((joinT (cs "  ") (pad t ws)).length : Int) ≤ max 0 (total ws)
  | [], ws, _, _ => by unfold pad; simp only [joinT, List.length_nil]; omega
  | [x], [], h, _ => by simp at h
  | [x], w :: ws, _, hw => by
    have := hw 0 x w rfl rfl
    have := sum_nonneg ws
    simp only [pad, joinT, ljust, List.length_append, List.length_replicate, total, List.map_cons, List.sum_cons]; omega
  | x :: y :: t, [], h, _ => by simp at h
  | x :: y :: t, [w], h, _ => by simp at h
  | x :: y :: t, w :: w' :: ws, h, hw => by
    have h1 := hw 0 x w rfl rfl
    have ih := pad_len (y :: t) (w' :: ws) (by simpa using h) fun i a b ha hb => hw (i + 1) a b (by simpa using ha) (by simpa using hb)
    have := sum_nonneg ws
    have e : joinT (cs "  ") (pad (x :: y :: t) (w :: w' :: ws)) = ljust x w ++ cs "  " ++ joinT (cs "  ") (pad (y :: t) (w' :: ws)) := by simp only [pad, joinT]
    have l2 : (cs "  ").length = 2 := rfl
    rw [e]; simp only [ljust, List.length_append, List.length_replicate, l2, total, List.map_cons, List.sum_cons] at ih ⊢; omega
theorem le_maxLen : ∀ (l : List T) (x : T), x ∈ l → x.length ≤ maxLen l
  | [], _, h => by cases h
  | y :: l, x, h => by
    simp only [maxLen, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_maxLen l x h; simp only [maxLen] at this; omega
/-- Every line that `columnize` writes for two or more items is not longer than the width, or is one of the items, alone. -/
def WidthLaw : Prop := ∀ (l : List T) (width : Int), 2 ≤ l.length → ∀ line ∈ layout l width, (line.length : Int) ≤ max 0 width ∨ line ∈ l
theorem width_law : WidthLaw := by
  intro l width hl line h
  rcases (layout_iff l width hl _).1 rfl with ⟨r, h1, h2, h3, _, h5, h6⟩ | ⟨_, h1⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    obtain ⟨t, e, g1, g2, g3, rfl⟩ := h6 i line hi
    have hir : i < r := by rw [← h5]; exact (List.getElem?_eq_some_iff.1 hi).1
    refine .inl (Int.le_trans (pad_len t _ ?_ ?_) (by omega))
    · have := congrArg List.length g1; simp only [List.length_map, List.length_range, List.length_append] at this; omega
    · intro c x w hx hw
      have hc : c < t.length := (List.getElem?_eq_some_iff.1 hx).1
      have e1 : ((List.range (widths l r).length).map fun c => (l[i + r * c]?).getD [])[c]? = some x := by rw [g1, List.getElem?_append_left hc]; exact hx
      have hcw : c < (widths l r).length := (List.getElem?_eq_some_iff.1 hw).1
      rw [List.getElem?_map, List.getElem?_range hcw] at e1
      have e2 := hw
      unfold widths at e2 hcw
      rw [List.length_map, List.length_range] at hcw
      rw [List.getElem?_map, List.getElem?_range hcw] at e2
      simp only [Option.map_some, Option.some.injEq] at e1 e2
      subst e1 e2
      cases hg : l[i + r * c]? with
      | none => simp
      | some y =>
        refine le_maxLen _ y (List.mem_iff_getElem?.2 ⟨i, ?_⟩)
        rw [List.getElem?_take_of_lt hir, List.getElem?_drop, Nat.add_comm]; exact hg
  · rw [h1] at h; exact .inr h
end PyLean.TextLibs.Cm
