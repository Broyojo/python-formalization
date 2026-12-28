import PyLean.TextLibs.Em.HdrEnc

/-! What `Header.encode` gives, as relations, and the proof that the body gives it -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Em.Enc

open PyLean PyLean.TextLibs.Em PyLean.TextLibs.Em.Dec
open PyLean.UnicodeObj (isSpace isLinebreak)

/-! ### What it says -/
/-- Neighbours with the same charset are one chunk, with a blank between their texts and the first of their charsets -/
inductive Norm : List Chunk → List Chunk → Prop
  | nil : Norm [] []
  | run (s : Str) (c : Cset) (ds l R : List Chunk) : (∀ x ∈ ds, x.2.name = c.name) → (∀ x, l.head? = some x → x.2.name ≠ c.name) → Norm l R → Norm ((s, c) :: ds ++ l) ((spaced (s :: ds.map (·.1)), c) :: R)
/-- What is done to the lines: a blank that can be left out, the end of the line, or a text with the white space in front of it -/
inductive Op | trans | nl | feed (w t : Str) (c : Cset)
/-- Between two chunks stands a blank if both are encoded, or if one is and the text of the other has no white space, parenthesis or backslash on that side -/
def Gap (p q : Chunk) : Prop := (p.2.name ≠ ascii ∧ q.2.name ≠ ascii) ∨ (p.2.name ≠ ascii ∧ q.2.name = ascii ∧ begins q.1 = false) ∨ (p.2.name = ascii ∧ q.2.name ≠ ascii ∧ ends p.1 = false)
/-- A later line of a chunk: its white space is kept in us-ascii, and is the continuation white space and a blank where the text is encoded -/
inductive Later (k : Conf) (c : Cset) : List Str → List Op → Prop
  | nil : Later k c [] []
  | plain (w t : Str) (ls : List Str) (os : List Op) : c.henc = none → (∀ x ∈ w, isSpace x = true) → (∀ x, t.head? = some x → isSpace x = false) → Later k c ls os → Later k c ((w ++ t) :: ls) (.nl :: .feed w t c :: os)
  | enc (w t : Str) (ls : List Str) (os : List Op) : c.henc ≠ none → (∀ x ∈ w, isSpace x = true) → (∀ x, t.head? = some x → isSpace x = false) → Later k c ls os → Later k c ((w ++ t) :: ls) (.nl :: .feed k.ws (32 :: t) c :: os)
inductive OfChunk (k : Conf) : Chunk → List Op → Prop
  | empty (t c) : linesT t = [] → OfChunk k (t, c) [.feed [] [] c]
  | one (t c l) : linesT t = [l] → OfChunk k (t, c) [.feed [] l c]
  | many (t c l ls os) : linesT t = l :: ls → ls ≠ [] → Later k c ls os → OfChunk k (t, c) (.feed [] l c :: (os ++ [.nl]))
inductive OfAll (k : Conf) : List Chunk → List Op → Prop
  | nil : OfAll k [] []
  | last (q os) : OfChunk k q os → OfAll k [q] (os ++ [.trans])
  | gap (p q r a os) : OfChunk k p a → Gap p q → OfAll k (q :: r) os → OfAll k (p :: q :: r) (a ++ .trans :: os)
  | close (p q r a os) : OfChunk k p a → ¬ Gap p q → OfAll k (q :: r) os → OfAll k (p :: q :: r) (a ++ os)
/-- A text as runs of blanks and tabs, each with the text up to the next one; only the first may have no blank, only the last no text -/
inductive Pieces : Str → List (Str × Str) → Prop
  | nil : Pieces [] []
  | cons (w p r : Str) (l : List (Str × Str)) : (∀ x ∈ w, isF x = true) → (∀ x ∈ p, isF x = false) → w ++ p ≠ [] → (r = [] ∨ p ≠ [] ∧ ∃ x, r.head? = some x ∧ isF x = true) → Pieces r l → Pieces (w ++ p ++ r) ((w, p) :: l)
/-- The line can be split in front of part i for the character ch: ch is white space and the part begins with it, or the text of the part before ends with it -/
def Point (cur : List (Str × Str)) (ch i : Nat) : Prop := 1 ≤ i ∧ i < cur.length ∧ ((isSpace ch = true ∧ ∃ p t, cur[i]? = some (ch :: p, t)) ∨ ∃ w p, cur[i - 1]? = some (w, p ++ [ch]))
/-- The best place: the first of the split characters that has one, and its last one -/
def Best (cur : List (Str × Str)) (splits : Str) (i : Nat) : Prop := ∃ a ch b, splits = a ++ ch :: b ∧ (∀ c ∈ a, ∀ j, ¬ Point cur c j) ∧ Point cur ch i ∧ ∀ j, i < j → ¬ Point cur ch j
/-- A part is put on the line -/
inductive Put (k : Conf) (s : Fmt) (w t : Str) : Fmt → Prop
  | fits : ((s.push w t).len : Int) ≤ k.maxlen → Put k s w t (s.push w t)
  | cut (i : Nat) : k.maxlen < ((s.push w t).len : Int) → Best (s.push w t).cur k.splits i → Put k s w t ⟨s.lines ++ [curT ((s.push w t).cur.take i)], (s.push w t).cur.drop i, 0⟩
  | long : k.maxlen < ((s.push w t).len : Int) → (∀ c ∈ k.splits, ∀ j, ¬ Point (s.push w t).cur c j) → s.init = 0 → Put k s w t (s.push w t)
  | below : k.maxlen < ((s.push w t).len : Int) → (∀ c ∈ k.splits, ∀ j, ¬ Point (s.push w t).cur c j) → s.init ≠ 0 → Put k s w t (s.newline.push (if w = [] then [32] else w) t)
inductive Puts (k : Conf) : Fmt → List (Str × Str) → Fmt → Prop
  | nil (s) : Puts k s [] s
  | cons (s w t s' l s'') : Put k s w t s' → Puts k s' l s'' → Puts k s ((w, t) :: l) s''
/-- With a on line j already, p is the longest start of the rest that the line takes, character by character, and r what is left -/
def Takes (size : Str → Nat) (room : Nat → Int) (j : Nat) (a p r : Str) : Prop := (∀ x y, p = x ++ y → x ≠ [] → (size (a ++ x) : Int) ≤ room j) ∧ ∀ c, r.head? = some c → room j < (size (a ++ p ++ [c]) : Int)
/-- The texts of the lines: each line but the first has at least one character -/
inductive Parts (size : Str → Nat) (room : Nat → Int) : Nat → Str → Str → List Str → Prop
  | last (j a p) : Takes size room j a p [] → Parts size room j a p [a ++ p]
  | more (j a p c r l) : Takes size room j a p (c :: r) → Parts size room (j + 1) [c] r l → Parts size room j a (p ++ c :: r) ((a ++ p) :: l)
/-- The encoded words of a text go on the lines: the first one, if it has any text or is the only one, behind what is there; each other one on a line of its own, and the last one stays the current line -/
inductive Words (k : Conf) (s : Fmt) (w t : Str) (c : Cset) (mk : Str → Str) : List Str → Fmt → Prop
  | only (a s') : Put k s w (mk a) s' → Words k s w t c mk [a] s'
  | rest (a mids z s') : a ≠ [] → Put k s w (mk a) s' → Words k s w t c mk (a :: (mids ++ [z])) ⟨s'.newline.lines ++ mids.map fun x => k.ws ++ mk x, [(k.ws, mk z)], 0⟩
  | below (mids z) : Words k s w t c mk ([] :: (mids ++ [z])) ⟨s.newline.lines ++ mids.map fun x => k.ws ++ mk x, [(k.ws, mk z)], 0⟩
inductive Run (k : Conf) : Fmt → List Op → Except PyExc Fmt → Prop
  | nil (s) : Run k s [] (.ok s)
  | trans (s os r) : Run k (s.push [32] []) os r → Run k s (.trans :: os) r
  | nl (s os r) : Run k s.newline os r → Run k s (.nl :: os) r
  | plain (s w t c l s' os r) : c.henc = none → Pieces (w ++ t) l → Puts k s l s' → Run k s' os r → Run k s (.feed w t c :: os) r
  | bad (s w t c os e) : c.henc ≠ none → c.bad t = some e → Run k s (.feed w t c :: os) (.error e)
  | enc (s w t c l s' os r) : c.henc ≠ none → c.bad t = none → Parts (fun x => hLen (useQ c (c.enc t)) (c.encOut x)) (roomOf k s c) 0 [] t l →
      Words k s w t c (fun x => word (useQ c (c.enc t)) c.codec (c.enc x)) l s' → Run k s' os r → Run k s (.feed w t c :: os) r
/-- A line feed, then characters that are no blank or tab, at least one, and a colon -/
def Embedded (v : Str) : Prop := ∃ a b c, v = a ++ 10 :: (b ++ 58 :: c) ∧ b ≠ [] ∧ ∀ x ∈ b, isF x = false
inductive Reads (a : Args) : Res → Prop
  | ok cs os s : Norm a.chunks cs → OfAll (confOf a) cs os → Run (confOf a) ⟨[], [], a.headerlen⟩ os (.ok s) → ¬ Embedded (joinT a.linesep s.newline.lines) → Reads a (cs, .ok (joinT a.linesep s.newline.lines))
  | embedded cs os s : Norm a.chunks cs → OfAll (confOf a) cs os → Run (confOf a) ⟨[], [], a.headerlen⟩ os (.ok s) → Embedded (joinT a.linesep s.newline.lines) → Reads a (cs, .error (.embedded (joinT a.linesep s.newline.lines)))
  | codec cs os e : Norm a.chunks cs → OfAll (confOf a) cs os → Run (confOf a) ⟨[], [], a.headerlen⟩ os (.error e) → Reads a (cs, .error (.codec e))
/-- Each Header has one reading, and f gives it -/
def EncodeLaw (f : Args → Res) : Prop := ∀ a, (∃ R, Reads a R) ∧ ∀ R, Reads a R → f a = R

/-! ### The proof -/
theorem norm_go : ∀ (ds : List Chunk) (c : Cset) (part : List Str) (l : List Chunk), (∀ x ∈ ds, x.2.name = c.name) → (∀ x, l.head? = some x → x.2.name ≠ c.name) → normGo part c (ds ++ l) = (spaced (part ++ ds.map (·.1)), c) :: normalize l
  | [], c, part, l, _, h => by
    cases l with
    | nil => simp [normGo, normalize]
    | cons q l => obtain ⟨s, c'⟩ := q; simp [normGo, normalize, h _ rfl]
  | (s, c') :: ds, c, part, l, h1, h => by
    have := h1 _ (.head _)
    rw [List.cons_append, normGo, if_pos this, norm_go ds c _ l (fun x hx => h1 x (.tail _ hx)) h]; simp
theorem norm_ok {l R} (h : Norm l R) : normalize l = R := by
  induction h with
  | nil => rfl
  | run s c ds l R h1 h2 _ ih => rw [List.cons_append, normalize, norm_go ds c [s] l h1 h2, ih]; rfl
theorem norm_ex : ∀ (n : Nat) (l : List Chunk), l.length ≤ n → ∃ R, Norm l R
  | _, [], _ => ⟨_, .nil⟩
  | n + 1, (s, c) :: l, h => by
    have : ∃ ds r, l = ds ++ r ∧ (∀ x ∈ ds, x.2.name = c.name) ∧ ∀ x, r.head? = some x → x.2.name ≠ c.name := by
      clear h; induction l with
      | nil => exact ⟨[], [], rfl, by simp, by simp⟩
      | cons q l ih =>
        by_cases e : q.2.name = c.name
        · obtain ⟨ds, r, rfl, h1, h2⟩ := ih
          exact ⟨q :: ds, r, rfl, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact e; exact h1 x hx, h2⟩
        · exact ⟨[], q :: l, rfl, by simp, fun x hx => by cases hx; exact e⟩
    obtain ⟨ds, r, rfl, h1, h2⟩ := this
    obtain ⟨R, hR⟩ := norm_ex n r (by simp at h; omega)
    exact ⟨_, .run s c ds r R h1 h2 hR⟩

theorem tw {p : Nat → Bool} {w r : Str} (h : ∀ x ∈ w, p x = true) (h2 : ∀ x, r.head? = some x → p x = false) : (w ++ r).takeWhile p = w := by
  rw [List.takeWhile_append_of_pos h]
  cases r with
  | nil => simp
  | cons x r => rw [List.takeWhile_cons, if_neg (by simp [h2 x rfl])]; simp
theorem dw {p : Nat → Bool} {w r : Str} (h : ∀ x ∈ w, p x = true) (h2 : ∀ x, r.head? = some x → p x = false) : (w ++ r).dropWhile p = r := by
  rw [List.dropWhile_append_of_pos h]
  cases r with
  | nil => rfl
  | cons x r => rw [List.dropWhile_cons, if_neg (by simp [h2 x rfl])]
theorem pieces_ok {t l} (h : Pieces t l) : ∀ n, t.length < n → pieces n t = l := by
  induction h with
  | nil => intro n h; cases n <;> simp [pieces]
  | cons w p r l h1 h2 h3 h4 _ ih =>
    intro n h
    cases n with
    | zero => omega
    | succ n =>
      have hp : ∀ x, (p ++ r).head? = some x → isF x = false := by
        intro x hx; cases p with
        | nil => rcases h4 with rfl | h4
                 · simp at hx
                 · exact absurd rfl h4.1
        | cons y p => simp at hx; exact hx ▸ h2 y (.head _)
      have hr : ∀ x, r.head? = some x → (!isF x) = false := by
        intro x hx; rcases h4 with rfl | ⟨_, y, hy, h5⟩
        · simp at hx
        · rw [hy] at hx; cases hx; simp [h5]
      have e1 : (w ++ p ++ r).takeWhile isF = w := by rw [List.append_assoc]; exact tw h1 hp
      have e2 : (p ++ r).takeWhile (!isF ·) = p := tw (fun x hx => by simp [h2 x hx]) hr
      rw [pieces, if_neg (by intro e; exact h3 (List.append_eq_nil_iff.1 e).1)]
      simp only [e1]
      rw [show (w ++ p ++ r).drop w.length = p ++ r by rw [List.append_assoc, List.drop_left]]
      simp only [e2, List.drop_left]
      have : 0 < (w ++ p).length := List.length_pos_iff.2 h3
      rw [ih n (by simp at h this ⊢; omega)]
theorem spl (p : Nat → Bool) : ∀ t : Str, ∃ w r, t = w ++ r ∧ (∀ x ∈ w, p x = true) ∧ ∀ x, r.head? = some x → p x = false
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | c :: t => by
    by_cases h : p c = true
    · obtain ⟨w, r, rfl, h1, h2⟩ := spl p t
      exact ⟨c :: w, r, rfl, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact h; exact h1 x hx, h2⟩
    · exact ⟨[], c :: t, rfl, by simp, fun x hx => by cases hx; simpa using h⟩
theorem pieces_ex : ∀ (n : Nat) (t : Str), t.length ≤ n → ∃ l, Pieces t l
  | _, [], _ => ⟨_, .nil⟩
  | n + 1, c :: t, h => by
    obtain ⟨w, u, e, h1, h2⟩ := spl isF (c :: t)
    obtain ⟨p, r, rfl, h3, h4⟩ := spl (!isF ·) u
    have ne : w ++ p ≠ [] := by
      intro e2; obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e2
      simp only [List.nil_append] at e h2; subst e
      have a := h2 c rfl; have b := h4 c rfl; simp [a] at b
    have : 0 < (w ++ p).length := List.length_pos_iff.2 ne
    obtain ⟨l, hl⟩ := pieces_ex n r (by have := congrArg List.length e; simp at this h; simp at *; omega)
    rw [e, ← List.append_assoc]
    refine ⟨_, .cons w p r l h1 (fun x hx => by simpa using h3 x hx) ne ?_ hl⟩
    cases r with
    | nil => exact .inl rfl
    | cons x r =>
      have a := h4 x rfl
      refine .inr ⟨?_, x, rfl, by simpa using a⟩
      rintro rfl; have b := h2 x rfl; simp [b] at a

theorem point_iff {cur : List (Str × Str)} {ch i : Nat} : Point cur ch i ↔ 1 ≤ i ∧ i < cur.length ∧ isPoint cur ch i = true := by
  unfold Point isPoint
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [Bool.or_eq_true, Bool.and_eq_true]
  have g : ∀ j, j < cur.length → cur[j]? = some (cur.getD j ([], [])) := by intro j h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rw [g i h2, g (i - 1) (by omega)]
  refine or_congr (and_congr_right fun _ => ?_) ?_
  · generalize cur.getD i ([], []) = q; obtain ⟨w, t⟩ := q
    cases w with
    | nil => simp
    | cons x w => simp
  · generalize cur.getD (i - 1) ([], []) = q; obtain ⟨w, t⟩ := q
    simp only [Option.some.injEq, Prod.mk.injEq, beq_iff_eq, List.getLast?_eq_some_iff]
    constructor
    · rintro ⟨_, p, _, rfl⟩; exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨w, p, rfl, rfl⟩
theorem last_some {cur : List (Str × Str)} {ch : Nat} : ∀ {n i}, lastPoint cur ch n = some i → 1 ≤ i ∧ i ≤ n ∧ isPoint cur ch i = true ∧ ∀ j, i < j → j ≤ n → isPoint cur ch j = false
  | 0, i, h => by cases h
  | n + 1, i, h => by
    rw [lastPoint] at h; split at h
    · next q => cases h; exact ⟨by omega, by omega, q, fun j a b => by omega⟩
    · next q => obtain ⟨a, b, c, d⟩ := last_some h
                exact ⟨a, by omega, c, fun j x y => by by_cases e : j = n + 1; subst e; simpa using q; exact d j x (by omega)⟩
theorem last_none {cur : List (Str × Str)} {ch : Nat} : ∀ {n}, lastPoint cur ch n = none → ∀ j, 1 ≤ j → j ≤ n → isPoint cur ch j = false
  | 0, _, j, a, b => by omega
  | n + 1, h, j, a, b => by
    rw [lastPoint] at h; split at h
    · cases h
    · next q => by_cases e : j = n + 1; subst e; simpa using q; exact last_none h j a (by omega)
theorem split_some {cur : List (Str × Str)} : ∀ {sp i}, splitAt? cur sp = some i → Best cur sp i
  | [], _, h => by cases h
  | c :: r, i, h => by
    rw [splitAt?] at h; split at h
    · next j q => cases h; obtain ⟨a, b, d, e⟩ := last_some q
                  exact ⟨[], c, r, rfl, by simp, point_iff.2 ⟨a, by omega, d⟩, fun j hj hp => by obtain ⟨x, y, z⟩ := point_iff.1 hp; rw [e j hj (by omega)] at z; cases z⟩
    · next q => obtain ⟨a, ch, b, rfl, h1, h2⟩ := split_some h
                exact ⟨c :: a, ch, b, rfl, fun x hx j hp => by
                  rcases List.mem_cons.1 hx with rfl | hx
                  · obtain ⟨x, y, z⟩ := point_iff.1 hp; rw [last_none q j x (by omega)] at z; cases z
                  · exact h1 x hx j hp, h2⟩
theorem split_none {cur : List (Str × Str)} : ∀ {sp}, splitAt? cur sp = none → ∀ c ∈ sp, ∀ j, ¬ Point cur c j
  | [], _, c, hc, _ => by cases hc
  | c :: r, h, x, hx, j => by
    rw [splitAt?] at h; split at h
    · cases h
    · next q => intro hp; rcases List.mem_cons.1 hx with rfl | hx
                · obtain ⟨x, y, z⟩ := point_iff.1 hp; rw [last_none q j x (by omega)] at z; cases z
                · exact split_none h x hx j hp
theorem best_unique {cur sp i j} (h : Best cur sp i) (h' : Best cur sp j) : i = j := by
  obtain ⟨a, c, b, e, h1, h2, h3⟩ := h
  obtain ⟨a', c', b', e', h1', h2', h3'⟩ := h'
  have : a = a' ∧ c = c' := by
    rw [e] at e'; clear e
    induction a generalizing a' with
    | nil => cases a' with
      | nil => simp at e'; exact ⟨rfl, e'.1⟩
      | cons x a' => simp at e'; exact absurd h2 (h1' c (by rw [e'.1]; exact .head _) i)
    | cons x a ih => cases a' with
      | nil => simp at e'; exact absurd h2' (h1 c' (by rw [← e'.1]; exact .head _) j)
      | cons y a' => simp at e'; have := ih (fun c hc => h1 c (.tail _ hc)) a' e'.2 (fun c hc => h1' c (.tail _ hc)); exact ⟨by rw [e'.1, this.1], this.2⟩
  obtain ⟨rfl, rfl⟩ := this
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd h2' (h3 j h)
  · exact h
  · exact absurd h2 (h3' i h)
theorem put_append (k s w t) : Put k s w t (append k s w t) := by
  unfold append; dsimp only
  split
  · next h => split
              · next i q => exact .cut i h (split_some q)
              · next q => split
                          · next z => exact .below h (split_none q) (by omega)
                          · next z => exact .long h (split_none q) (by omega)
  · next h => exact .fits (by omega)
theorem put_ok {k s w t s'} (h : Put k s w t s') : append k s w t = s' := by
  have g := put_append k s w t
  generalize append k s w t = u at g
  have no : ∀ {cur sp i}, Best cur sp i → (∀ c ∈ sp, ∀ j, ¬ Point cur c j) → False := by
    rintro cur sp i ⟨a, c, b, rfl, _, h, _⟩ n; exact n c (by simp) i h
  cases h <;> cases g <;> first | rfl | omega | contradiction | (exfalso; exact no ‹_› ‹_›) | skip
  next i _ h1 j _ h2 => rw [best_unique h1 h2]
theorem puts_ok {k s l s'} (h : Puts k s l s') : l.foldl (fun s q => append k s q.1 q.2) s = s' := by
  induction h with
  | nil => rfl
  | cons s w t s' l s'' h _ ih => rw [List.foldl_cons, put_ok h, ih]
theorem puts_ex (k) : ∀ (l) (s), ∃ s', Puts k s l s'
  | [], s => ⟨_, .nil s⟩
  | (w, t) :: l, s => by obtain ⟨s', h⟩ := puts_ex k l (append k s w t); exact ⟨_, .cons _ _ _ _ _ _ (put_append k s w t) h⟩

theorem takes_step {size room j a c p r} (h : Takes size room j a (c :: p) r) : (size (a ++ [c]) : Int) ≤ room j ∧ Takes size room j (a ++ [c]) p r :=
  ⟨h.1 [c] p rfl (by simp), fun x y e n => by have := h.1 (c :: x) y (by rw [e]; rfl) (by simp); simpa using this, fun d hd => by have := h.2 d hd; simpa using this⟩
theorem parts_ok {size room j a t l} (h : Parts size room j a t l) : fill size room j a t = l := by
  have run : ∀ (p : Str) (a r : Str) (j : Nat), Takes size room j a p r → fill size room j a (p ++ r) = fill size room j (a ++ p) r := by
    intro p; induction p with
    | nil => intro a r j _; simp
    | cons c p ih => intro a r j h; obtain ⟨h1, h2⟩ := takes_step h; rw [List.cons_append, fill, if_neg (by omega), ih _ _ _ h2]; simp
  induction h with
  | last j a p h => have := run p a [] j h; rw [List.append_nil] at this; rw [this]; rfl
  | more j a p c r l h _ ih => rw [run p a _ j h, fill, if_pos (h.2 c rfl), ih]
theorem parts_ex (size room) : ∀ (t : Str) (j : Nat) (a : Str), ∃ l, Parts size room j a t l
  | [], j, a => ⟨_, .last j a [] ⟨fun x y e n => absurd (List.append_eq_nil_iff.1 e.symm).1 n, by simp⟩⟩
  | c :: t, j, a => by
    by_cases h : (size (a ++ [c]) : Int) ≤ room j
    · obtain ⟨l, hl⟩ := parts_ex size room t j (a ++ [c])
      have ext : ∀ {p r}, Takes size room j (a ++ [c]) p r → Takes size room j a (c :: p) r := by
        intro p r h2
        refine ⟨fun x y e n => ?_, fun d hd => by have := h2.2 d hd; simpa using this⟩
        cases x with
        | nil => exact absurd rfl n
        | cons z x =>
          simp only [List.cons_append, List.cons.injEq] at e; obtain ⟨rfl, e⟩ := e
          by_cases hx : x = []
          · subst hx; exact h
          · have := h2.1 x y e hx; simpa using this
      cases hl with
      | last _ _ _ h2 => exact ⟨_, .last j a (c :: t) (ext h2)⟩
      | more _ _ p d r l h2 h3 => exact ⟨_, .more j a (c :: p) d r l (ext h2) h3⟩
    · obtain ⟨l, hl⟩ := parts_ex size room t (j + 1) [c]
      exact ⟨_, .more j a [] c t l ⟨fun x y e n => absurd (List.append_eq_nil_iff.1 e.symm).1 n, fun d hd => by cases hd; simpa using h⟩ hl⟩
theorem parts_ne {size room j a t l} (h : Parts size room j a t l) : l ≠ [] := by cases h <;> simp
theorem newline_flat (s : Fmt) : s.newline.cur = [] ∧ s.newline.init = 0 := by
  unfold Fmt.newline; dsimp only; repeat' split
  all_goals exact ⟨rfl, rfl⟩
theorem push_newline (s : Fmt) (w t : Str) : s.newline.push w t = ⟨s.newline.lines, [(w, t)], 0⟩ := by unfold Fmt.push; rw [(newline_flat s).1, (newline_flat s).2]; rfl
def feedW (k : Conf) (s : Fmt) (w : Str) (l : List (Option Str)) : Fmt := match l with
  | [] => s
  | first :: rest =>
    let s := match first with | some x => append k s w x | none => s
    match rest.getLast? with
    | none => s
    | some last => let s := s.newline.push k.ws (last.getD [])
                   { s with lines := s.lines ++ rest.dropLast.map fun x => k.ws ++ x.getD [] }
theorem words_ok {k s w t c mk l s'} (h : Words k s w t c mk l s') : feedW k s w (wordsOf mk l) = s' := by
  cases h with
  | only a _ h => cases a <;> simp [feedW, wordsOf, put_ok h]
  | rest a mids z s' ha h =>
    obtain ⟨x, a, rfl⟩ : ∃ x b, a = x :: b := by cases a with
      | nil => exact absurd rfl ha
      | cons x a => exact ⟨x, a, rfl⟩
    simp [feedW, wordsOf, put_ok h, push_newline, List.map_append, Function.comp_def]
  | below mids z =>
    obtain ⟨x, r, e⟩ : ∃ x r, mids ++ [z] = x :: r := by cases mids <;> simp
    have : ∀ L : List Str, L = mids ++ [z] → feedW k s w (none :: L.map fun x => some (mk x)) = ⟨s.newline.lines ++ mids.map fun x => k.ws ++ mk x, [(k.ws, mk z)], 0⟩ := by
      rintro _ rfl; simp [feedW, push_newline, List.map_append, Function.comp_def]
    have w : wordsOf mk ([] :: (mids ++ [z])) = none :: (mids ++ [z]).map fun x => some (mk x) := by rw [e]; rfl
    rw [w]; exact this _ rfl
theorem words_ex (k s w t c mk) {l : List Str} (h : l ≠ []) : ∃ s', Words k s w t c mk l s' := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l =>
    rcases List.eq_nil_or_concat l with rfl | ⟨m, z, rfl⟩
    · exact ⟨_, .only a _ (put_append k s w (mk a))⟩
    · rw [List.concat_eq_append]; by_cases ha : a = []
      · subst ha; exact ⟨_, .below m z⟩
      · exact ⟨_, .rest a m z _ ha (put_append k s w (mk a))⟩

def runF (k : Conf) : Fmt → List Op → Except PyExc Fmt
  | s, [] => .ok s
  | s, .trans :: os => runF k (s.push [32] []) os
  | s, .nl :: os => runF k s.newline os
  | s, .feed w t c :: os => feed k s w t c >>= fun s => runF k s os
theorem feed_enc {k s w t c} (h : c.henc ≠ none) (b : c.bad t = none) : feed k s w t c = .ok (feedW k s w (encodeLines k s c t)) := by
  unfold feed; rw [if_neg h, b]; rfl
theorem run_ok {k s os r} (h : Run k s os r) : runF k s os = r := by
  induction h with
  | nil => rfl
  | trans _ _ _ _ ih => exact ih
  | nl _ _ _ _ ih => exact ih
  | plain s w t c l s' os r h1 h2 h3 _ ih =>
    have : feed k s w t c = .ok s' := by unfold feed; rw [if_pos h1, asciiSplit, pieces_ok h2 _ (Nat.lt_succ_self _), puts_ok h3]
    rw [runF, this]; exact ih
  | bad s w t c os e h1 h2 => rw [runF]; unfold feed; rw [if_neg h1, h2]; rfl
  | enc s w t c l s' os r h1 h2 h3 h4 _ ih =>
    have : feed k s w t c = .ok s' := by
      rw [feed_enc h1 h2]; unfold encodeLines; dsimp only; rw [parts_ok h3]; exact congrArg _ (words_ok h4)
    rw [runF, this]; exact ih
theorem run_ex (k) : ∀ (os) (s), ∃ r, Run k s os r
  | [], s => ⟨_, .nil s⟩
  | .trans :: os, s => by obtain ⟨r, h⟩ := run_ex k os (s.push [32] []); exact ⟨r, .trans _ _ _ h⟩
  | .nl :: os, s => by obtain ⟨r, h⟩ := run_ex k os s.newline; exact ⟨r, .nl _ _ _ h⟩
  | .feed w t c :: os, s => by
    by_cases h : c.henc = none
    · obtain ⟨l, hl⟩ := pieces_ex _ (w ++ t) (Nat.le_refl _)
      obtain ⟨s', hs⟩ := puts_ex k l s
      obtain ⟨r, hr⟩ := run_ex k os s'; exact ⟨r, .plain _ _ _ _ _ _ _ _ h hl hs hr⟩
    · cases b : c.bad t with
      | some e => exact ⟨_, .bad _ _ _ _ _ _ h b⟩
      | none =>
        obtain ⟨l, hl⟩ := parts_ex (fun x => hLen (useQ c (c.enc t)) (c.encOut x)) (roomOf k s c) t 0 []
        obtain ⟨s', hs⟩ := words_ex k s w t c (fun x => word (useQ c (c.enc t)) c.codec (c.enc x)) (parts_ne hl)
        obtain ⟨r, hr⟩ := run_ex k os s'; exact ⟨r, .enc _ _ _ _ _ _ _ _ h b hl hs hr⟩
theorem runF_append (k) : ∀ (a b) (s), runF k s (a ++ b) = runF k s a >>= fun s => runF k s b
  | [], b, s => rfl
  | .trans :: a, b, s => runF_append k a b _
  | .nl :: a, b, s => runF_append k a b _
  | .feed w t c :: a, b, s => by
    rw [List.cons_append, runF, runF]
    cases feed k s w t c with
    | error e => rfl
    | ok s => exact runF_append k a b s
theorem later_ok {k c ls os} (h : Later k c ls os) : ∀ s, ls.foldlM (laterLine k c) s = runF k s os := by
  have st : ∀ {w t : Str}, (∀ x ∈ w, isSpace x = true) → (∀ x, t.head? = some x → isSpace x = false) → Email.lstrip (w ++ t) = t := fun h1 h2 => dw h1 h2
  induction h with
  | nil => intro s; rfl
  | plain w t ls os h1 h2 h3 _ ih =>
    intro s
    have : laterLine k c s (w ++ t) = feed k s.newline w t c := by unfold laterLine; dsimp only; rw [if_neg (by simp [h1]), st h2 h3]; simp
    rw [List.foldlM_cons, this, runF, runF]; exact congrArg _ (funext ih)
  | enc w t ls os h1 h2 h3 _ ih =>
    intro s
    have : laterLine k c s (w ++ t) = feed k s.newline k.ws (32 :: t) c := by unfold laterLine; dsimp only; rw [if_pos (by simpa [Option.isSome_iff_ne_none] using h1), st h2 h3]
    rw [List.foldlM_cons, this, runF, runF]; exact congrArg _ (funext ih)
theorem later_ex (k c) : ∀ ls, ∃ os, Later k c ls os
  | [] => ⟨_, .nil⟩
  | l :: ls => by
    obtain ⟨os, h⟩ := later_ex k c ls
    obtain ⟨w, t, rfl, h1, h2⟩ := spl isSpace l
    by_cases e : c.henc = none
    · exact ⟨_, .plain w t ls os e h1 h2 h⟩
    · exact ⟨_, .enc w t ls os e h1 h2 h⟩
def body (k : Conf) (s : Fmt) (q : Chunk) : Except PyExc Fmt := do
  let ls := linesT q.1
  let s ← feed k s [] (ls.headD []) q.2
  let s ← ls.tail.foldlM (laterLine k q.2) s
  return if ls.length > 1 then s.newline else s
theorem bind_pure' {α : Type} (x : Except PyExc α) : (x >>= fun s => Except.ok s) = x := by cases x <;> rfl
theorem chunk_ok {k q os} (h : OfChunk k q os) (s) : body k s q = runF k s os := by
  cases h with
  | empty t c h => simp only [body, h]; rfl
  | one t c l h => simp only [body, h]; rfl
  | many t c l ls os h h1 h2 =>
    have : (l :: ls).length > 1 := by cases ls with
      | nil => exact absurd rfl h1
      | cons => simp
    simp only [body, h, List.headD_cons, List.tail_cons, if_pos this, runF]
    refine congrArg _ (funext fun s => ?_)
    rw [runF_append, later_ok h2]; rfl
theorem chunk_ex (k q) : ∃ os, OfChunk k q os := by
  obtain ⟨t, c⟩ := q
  match h : linesT t with
  | [] => exact ⟨_, .empty t c h⟩
  | [l] => exact ⟨_, .one t c l h⟩
  | l :: x :: ls => obtain ⟨os, ho⟩ := later_ex k c (x :: ls); exact ⟨_, .many t c l _ os h (by simp) ho⟩
theorem step_none (k s q) : chunkStep k none s q = body k s q := rfl
instance (p q : Chunk) : Decidable (Gap p q) := by unfold Gap; infer_instance
theorem step_some (k s p q) : chunkStep k (some (p.2.name, ends p.1)) s q = body k (if Gap p q then s.push [32] [] else s) q := by
  refine congrArg (body k · q) ?_
  dsimp only
  unfold Gap
  rcases Bool.eq_false_or_eq_true (begins q.1) with h3 | h3 <;> rcases Bool.eq_false_or_eq_true (ends p.1) with h4 | h4 <;>
    by_cases h1 : p.2.name = ascii <;> by_cases h2 : q.2.name = ascii <;> simp [h1, h2, h3, h4]
theorem all_ok {k cs os} (h : OfAll k cs os) : ∀ s, (chunkLoop k none s cs >>= fun s => Except.ok (if cs = [] then s else s.push [32] [])) = runF k s os := by
  have rest : ∀ {cs os}, OfAll k cs os → ∀ last s, (∀ q r, cs = q :: r → chunkStep k last s q = body k s q) → (chunkLoop k last s cs >>= fun s => Except.ok (if cs = [] then s else s.push [32] [])) = runF k s os := by
    intro cs os h
    induction h with
    | nil => intro last s _; rfl
    | last q os h => intro last s e; rw [chunkLoop, e q [] rfl, chunk_ok h, runF_append]; cases runF k s os <;> rfl
    | gap p q r a os h g h2 ih =>
      intro last s e
      rw [chunkLoop, e p _ rfl, chunk_ok h, runF_append]
      cases runF k s a with
      | error e => rfl
      | ok s =>
        have := ih none (s.push [32] []) fun q r _ => rfl
        show (chunkLoop k (some (p.2.name, ends p.1)) s (q :: r) >>= _) = runF k (s.push [32] []) os
        rw [← this, chunkLoop, chunkLoop, step_some, if_pos g, step_none]; simp
    | close p q r a os h g h2 ih =>
      intro last s e
      rw [chunkLoop, e p _ rfl, chunk_ok h, runF_append]
      cases runF k s a with
      | error e => rfl
      | ok s =>
        have := ih none s fun q r _ => rfl
        show (chunkLoop k (some (p.2.name, ends p.1)) s (q :: r) >>= _) = runF k s os
        rw [← this, chunkLoop, chunkLoop, step_some, if_neg g, step_none]; simp
  exact fun s => rest h none s fun q r _ => rfl
theorem all_ex (k) : ∀ cs, ∃ os, OfAll k cs os
  | [] => ⟨_, .nil⟩
  | [q] => by obtain ⟨a, h⟩ := chunk_ex k q; exact ⟨_, .last q a h⟩
  | p :: q :: r => by
    obtain ⟨a, h⟩ := chunk_ex k p
    obtain ⟨os, h2⟩ := all_ex k (q :: r)
    by_cases g : Gap p q
    · exact ⟨_, .gap p q r a os h g h2⟩
    · exact ⟨_, .close p q r a os h g h2⟩
theorem emb_cons (c : Nat) (t : Str) : embedded (c :: t) = ((c == 10 && nameAt t) || embedded t) := rfl
theorem embedded_iff : ∀ v, embedded v = true ↔ Embedded v
  | [] => by simp only [embedded, Bool.false_eq_true, false_iff]; rintro ⟨a, b, c, h, _⟩; simp at h
  | x :: t => by
    rw [emb_cons, Bool.or_eq_true, embedded_iff t]
    have head : (x == 10 && nameAt t) = true ↔ ∃ b c, x :: t = 10 :: (b ++ 58 :: c) ∧ b ≠ [] ∧ ∀ y ∈ b, isF y = false := by
      constructor
      · intro h
        cases t with
        | nil => simp [nameAt] at h
        | cons d u =>
          simp only [nameAt, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_iff_mem] at h
          obtain ⟨rfl, h1, h2⟩ := h
          obtain ⟨b, c, e⟩ := List.append_of_mem h2
          have pre : ∀ y ∈ u.takeWhile (!isF ·), isF y = false := by
            have : ∀ l : Str, ∀ y ∈ l.takeWhile (!isF ·), isF y = false := by
              intro l; induction l with
              | nil => simp
              | cons z l ih => intro y hy; rw [List.takeWhile_cons] at hy; split at hy
                               · next hz => rcases List.mem_cons.1 hy with rfl | hy; simpa using hz; exact ih y hy
                               · cases hy
            exact this u
          refine ⟨d :: b, c ++ u.dropWhile (!isF ·), ?_, by simp, ?_⟩
          · conv => lhs; rw [← List.takeWhile_append_dropWhile (p := (!isF ·)) (l := u), e]
            simp
          · intro y hy; rcases List.mem_cons.1 hy with rfl | hy
            · exact h1
            · exact pre y (by rw [e]; simp [hy])
      · rintro ⟨b, c, h, h1, h2⟩
        cases b with
        | nil => exact absurd rfl h1
        | cons d b =>
          simp only [List.cons_append, List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          simp only [nameAt, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem]
          refine ⟨h2 d (.head _), ?_⟩
          rw [List.takeWhile_append_of_pos fun y hy => by simp [h2 y (.tail _ hy)], List.takeWhile_cons, if_pos (by decide)]; simp
    rw [head]
    constructor
    · rintro (⟨b, c, h, h1, h2⟩ | ⟨a, b, c, rfl, h⟩)
      · exact ⟨[], b, c, h, h1, h2⟩
      · exact ⟨x :: a, b, c, rfl, h⟩
    · rintro ⟨a, b, c, h, h1⟩
      cases a with
      | nil => exact .inl ⟨b, c, h, h1⟩
      | cons y a => simp only [List.cons_append, List.cons.injEq] at h; exact .inr ⟨a, b, c, h.2, h1⟩
theorem encodeLaw_proven : EncodeLaw headerEncode := by
  intro a
  have run : ∀ {cs os}, Norm a.chunks cs → OfAll (confOf a) cs os → headerEncode a = (cs, match runF (confOf a) ⟨[], [], a.headerlen⟩ os with
      | .error e => .error (.codec e)
      | .ok s => if embedded (joinT a.linesep s.newline.lines) = true then .error (.embedded (joinT a.linesep s.newline.lines)) else .ok (joinT a.linesep s.newline.lines)) := by
    intro cs os h1 h2
    unfold headerEncode; dsimp only; rw [norm_ok h1, ← all_ok h2]
    cases chunkLoop (confOf a) none ⟨[], [], a.headerlen⟩ cs <;> rfl
  constructor
  · obtain ⟨cs, h1⟩ := norm_ex _ a.chunks (Nat.le_refl _)
    obtain ⟨os, h2⟩ := all_ex (confOf a) cs
    obtain ⟨r, h3⟩ := run_ex (confOf a) os ⟨[], [], a.headerlen⟩
    cases r with
    | error e => exact ⟨_, .codec cs os e h1 h2 h3⟩
    | ok s =>
      by_cases e : Embedded (joinT a.linesep s.newline.lines)
      · exact ⟨_, .embedded cs os s h1 h2 h3 e⟩
      · exact ⟨_, .ok cs os s h1 h2 h3 e⟩
  · intro R h
    cases h with
    | ok cs os s h1 h2 h3 h4 => rw [run h1 h2, run_ok h3]; dsimp only; rw [if_neg (by rw [embedded_iff]; exact h4)]
    | embedded cs os s h1 h2 h3 h4 => rw [run h1 h2, run_ok h3]; dsimp only; rw [if_pos ((embedded_iff _).2 h4)]
    | codec cs os e h1 h2 h3 => rw [run h1 h2, run_ok h3]
end PyLean.TextLibs.Em.Enc
