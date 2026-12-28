import PyLean.TextLibs.BinasciiSpecQp
import PyLean.TextLibs.BinasciiSpecHex

/-!
What `binascii.b2a_qp` gives for every byte string and all flags, CPython 3.15.2: the hard lines of the text, the way
each byte is written, and the soft line breaks.
-/

set_option linter.deprecated false

namespace PyLean.TextLibs.Binascii

open PyLean

/-- `=XX` with upper-case digits. -/
def qpEscape (c : Nat) : List Nat := [61, upperHex.getD (c / 16) 0, upperHex.getD (c % 16) 0]

/-- Whether byte `c` is written as `=XX`. `first` says that it begins a line of the text, `next` is the byte after it. -/
def QpQuoted (o : QpOpts) (first : Bool) (c : Nat) (next : Option Nat) : Prop :=
  126 < c ∨ c = 61 ∨ (c < 32 ∧ c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 13) ∨
  -- `_` is what a space becomes in a header
  (c = 95 ∧ o.header) ∨
  -- blanks: on demand, and at the very end of the data
  ((c = 9 ∨ c = 32) ∧ (o.quotetabs ∨ next = none)) ∨
  -- line ends, when the data is no text
  ((c = 10 ∨ c = 13) ∧ ¬ o.istext) ∨
  -- a dot that is alone on its line, which would end an SMTP message
  (c = 46 ∧ first ∧ (next = none ∨ next = some 10 ∨ next = some 13 ∨ next = some 0))

instance (o f c n) : Decidable (QpQuoted o f c n) := by unfold QpQuoted; infer_instance

/-- A byte as it is written: its text, the columns it counts for, and whether it may pass column 75 (a literal byte
before a `\n` or the end of the data needs no room for a `=` after it). -/
structure QpItem where
  text : List Nat
  width : Nat
  stays : Bool
  deriving Repr, DecidableEq

/-- The bytes of one line as they are written. `fin` is the byte after the line, if any; `prot` says that the line has a
line end, before which a blank is written as `=20` or `=09` (it still counts for one column). -/
def qpItems (o : QpOpts) (fin : Option Nat) (prot : Bool) : Bool → List Nat → List QpItem
  | _, [] => []
  | first, c :: r =>
    let next := r.head?.or fin
    (if QpQuoted o first c next then ⟨qpEscape c, 3, false⟩
     else if prot ∧ r = [] ∧ (c = 9 ∨ c = 32 ∧ ¬ o.header) then ⟨qpEscape c, 1, next = some 10⟩
     else ⟨[if o.header ∧ c = 32 then 95 else c], 1, next = none ∨ next = some 10⟩) :: qpItems o fin prot false r

/-- An item goes on a row that has `col` columns already. -/
def QpItem.room (col : Nat) (it : QpItem) : Prop := col + it.width < 76 ∨ it.stays = true

instance (c it) : Decidable (QpItem.room c it) := by unfold QpItem.room; infer_instance

def QpRow : Nat → List QpItem → Prop
  | _, [] => True
  | col, it :: r => it.room col ∧ QpRow (col + it.width) r

def qpWidth (s : List QpItem) : Nat := (s.map QpItem.width).sum

/-- Rows that are full: every item has room on its row, and the first one of the next row had none on the row before. -/
def QpRows : List (List QpItem) → Prop
  | [] => True
  | s :: rs => s ≠ [] ∧ QpRow 0 s ∧ (∀ t ∈ rs.head?, ∀ it ∈ t.head?, ¬ it.room (qpWidth s)) ∧ QpRows rs

/-- The rows with a soft line break between them. -/
def qpRender (crlf : Bool) (rows : List (List QpItem)) : List Nat :=
  List.intercalate (if crlf then [61, 13, 10] else [61, 10]) (rows.map fun s => s.flatMap QpItem.text)

/-- A line of the text with its line end, and a division of what is written for it into rows. -/
structure QpLine where
  body : List Nat
  cr : Bool
  rows : List (List QpItem)

def QpLine.src (l : QpLine) : List Nat := l.body ++ (if l.cr then [13, 10] else [10])

def QpLine.Ok (o : QpOpts) (l : QpLine) : Prop :=
  10 ∉ l.body ∧ (l.cr = false → l.body.getLast? ≠ some 13) ∧ QpRows l.rows ∧
  l.rows.flatten = qpItems o (some (if l.cr then 13 else 10)) true true l.body

/-- The first `\n` of the data has a `\r` before it. -/
def FirstEndCr (d : List Nat) : Prop := ∃ j r, d = j ++ 13 :: 10 :: r ∧ 10 ∉ j

/-- What `b2a_qp(data, quotetabs, istext, header)` does with any arguments. -/
def QpEncodeLaw (f : Data → Py Bool → Py Bool → Py Bool → Py (List Nat)) : Prop :=
  -- text: every line is written by itself, and every line end like the first one
  (∀ q h crlf (ls : List QpLine) (last : List Nat) (rows : List (List QpItem)), (∀ l ∈ ls, l.Ok ⟨q, true, h⟩) → 10 ∉ last → QpRows rows →
    rows.flatten = qpItems ⟨q, true, h⟩ none false true last →
    (crlf = true ↔ FirstEndCr (ls.flatMap QpLine.src ++ last)) → (∀ c ∈ ls.flatMap QpLine.src ++ last, c < 256) →
    f (.bytes (ls.flatMap QpLine.src ++ last)) (.ok q) (.ok true) (.ok h) =
      .ok (ls.flatMap (fun l => qpRender crlf l.rows ++ (if crlf then [13, 10] else [10])) ++ qpRender crlf rows)) ∧
  -- every text has such lines and rows
  (∀ q h d, ∃ (ls : List QpLine) (last : List Nat) (rows : List (List QpItem)), (∀ l ∈ ls, l.Ok ⟨q, true, h⟩) ∧
    10 ∉ last ∧ QpRows rows ∧ rows.flatten = qpItems ⟨q, true, h⟩ none false true last ∧
    d = ls.flatMap QpLine.src ++ last) ∧
  -- other data is one line
  (∀ q h crlf d (rows : List (List QpItem)), QpRows rows → rows.flatten = qpItems ⟨q, false, h⟩ none false true d →
    (crlf = true ↔ FirstEndCr d) → (∀ c ∈ d, c < 256) →
    f (.bytes d) (.ok q) (.ok false) (.ok h) = .ok (qpRender crlf rows)) ∧
  (∀ q h d, ∃ rows : List (List QpItem), QpRows rows ∧ rows.flatten = qpItems ⟨q, false, h⟩ none false true d) ∧
  -- refusals, in the order of the arguments
  (∀ s q t h, f (.str s) q t h = .error (.typeError "a bytes-like object is required, not 'str'")) ∧
  (∀ x q t h, f (.notBuffer x) q t h = .error (.typeError s!"a bytes-like object is required, not '{cut100 x}'")) ∧
  (∀ x e q t h, f (.raises x e) q t h = .error e) ∧
  (∀ d e t h, f (.bytes d) (.error e) t h = .error e) ∧
  (∀ d q e h, f (.bytes d) (.ok q) (.error e) h = .error e) ∧
  (∀ d q t e, f (.bytes d) (.ok q) (.ok t) (.error e) = .error e)

/-! ### Rows exist -/

theorem qpItems_width (o fin prot) : ∀ (l : List Nat) (first : Bool), ∀ it ∈ qpItems o fin prot first l,
    1 ≤ it.width ∧ it.width ≤ 3 := by
  intro l
  induction l with
  | nil => intro _ it h; simp [qpItems] at h
  | cons c r ih =>
    intro first it h
    rw [qpItems] at h
    rcases List.mem_cons.1 h with rfl | h
    · split
      · simp
      · split <;> simp
    · exact ih false it h

theorem qpFill : ∀ (its : List QpItem) (col : Nat), (∀ it ∈ its, 1 ≤ it.width ∧ it.width ≤ 3) →
    ∃ s rs, its = s ++ List.flatten rs ∧ QpRow col s ∧
      (∀ t ∈ rs.head?, ∀ it ∈ t.head?, ¬ it.room (col + qpWidth s)) ∧ QpRows rs := by
  intro its
  induction its with
  | nil => intro col _; exact ⟨[], [], rfl, trivial, by simp, trivial⟩
  | cons it r ih =>
    intro col hw
    have hw' := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    by_cases h : it.room col
    · obtain ⟨s, rs, rfl, h1, h2, h3⟩ := ih (col + it.width) hw'
      refine ⟨it :: s, rs, rfl, ⟨h, h1⟩, ?_, h3⟩
      simpa [qpWidth, Nat.add_assoc] using h2
    · obtain ⟨s, rs, rfl, h1, h2, h3⟩ := ih it.width hw'
      have h0 : it.room 0 := Or.inl (by have := (hw it List.mem_cons_self).2; omega)
      refine ⟨[], (it :: s) :: rs, rfl, trivial, by simpa [qpWidth] using h, by simp, ⟨h0, by simpa using h1⟩, ?_, h3⟩
      simpa [qpWidth] using h2

theorem qpRows_exist (its : List QpItem) (hw : ∀ it ∈ its, 1 ≤ it.width ∧ it.width ≤ 3) :
    ∃ rows, QpRows rows ∧ List.flatten rows = its := by
  obtain ⟨s, rs, rfl, h1, h2, h3⟩ := qpFill its 0 hw
  cases s with
  | nil =>
    cases rs with
    | nil => exact ⟨[], trivial, rfl⟩
    | cons t rs => exact ⟨t :: rs, h3, by simp⟩
  | cons it s => exact ⟨(it :: s) :: rs, ⟨by simp, h1, by simpa using h2, h3⟩, by simp⟩

theorem qpLines_exist (o : QpOpts) : ∀ (n : Nat) (d : List Nat), d.length ≤ n →
    ∃ (ls : List QpLine) (last : List Nat), (∀ l ∈ ls, l.Ok o) ∧ 10 ∉ last ∧ d = ls.flatMap QpLine.src ++ last := by
  intro n
  induction n with
  | zero => intro d h; exact ⟨[], [], by simp, by simp, by rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)]; rfl⟩
  | succ n ih =>
    intro d hd
    rcases splitLf d with h | ⟨j, r, rfl, h⟩
    · exact ⟨[], d, by simp, h, rfl⟩
    · obtain ⟨ls, last, h1, h2, rfl⟩ := ih r (by simp at hd; omega)
      by_cases hj : j.getLast? = some 13
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' ++ [13] := by
          have := List.getLast?_eq_some_iff.1 hj
          exact this
        obtain ⟨rows, hr, he⟩ := qpRows_exist (qpItems o (some 13) true true j') (qpItems_width _ _ _ _ _)
        refine ⟨⟨j', true, rows⟩ :: ls, last, ?_, h2, by simp [QpLine.src]⟩
        intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · exact ⟨fun hc => h (by simp [hc]), by simp, hr, he⟩
        · exact h1 l hl
      · obtain ⟨rows, hr, he⟩ := qpRows_exist (qpItems o (some 10) true true j) (qpItems_width _ _ _ _ _)
        refine ⟨⟨j, false, rows⟩ :: ls, last, ?_, h2, by simp [QpLine.src]⟩
        intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · exact ⟨h, fun _ => hj, hr, he⟩
        · exact h1 l hl

/-! ### The loop writes them -/

/-- Items one after the other, with a soft break before one that has no room; and the column after them. -/
def qpPlace (soft : List Nat) : Nat → List QpItem → List Nat × Nat
  | col, [] => ([], col)
  | col, it :: r =>
    if it.room col then
      let p := qpPlace soft (col + it.width) r
      (it.text ++ p.1, p.2)
    else
      let p := qpPlace soft it.width r
      (soft ++ it.text ++ p.1, p.2)

theorem qpPlace_rows (crlf : Bool) : ∀ (rs : List (List QpItem)) (s : List QpItem) (col : Nat), QpRow col s →
    (∀ t ∈ rs.head?, ∀ it ∈ t.head?, ¬ it.room (col + qpWidth s)) → QpRows rs →
    (qpPlace (qpSoft crlf) col (s ++ List.flatten rs)).1 =
      s.flatMap QpItem.text ++ (if rs = [] then [] else qpSoft crlf ++ qpRender crlf rs) := by
  intro rs
  induction rs with
  | nil =>
    intro s
    induction s with
    | nil => intro col _ _ _; simp [qpPlace]
    | cons it s ih =>
      intro col h _ _
      have := ih (col + it.width) h.2 (by simp) trivial
      simp only [List.flatten_nil, List.append_nil, if_true] at this ⊢
      rw [qpPlace, if_pos h.1]
      simp [this]
  | cons t rs ihr =>
    intro s
    induction s with
    | nil =>
      intro col _ h2 h3
      obtain ⟨hne, hr, hh, hrs⟩ := h3
      cases t with
      | nil => exact absurd rfl hne
      | cons it t =>
        have hno := h2 (it :: t) (by simp) it (by simp)
        have := ihr t it.width (by simpa using hr.2) (by simpa [qpWidth] using hh) hrs
        simp only [qpWidth, List.map_nil, List.sum_nil, Nat.add_zero] at hno
        simp only [List.flatten_cons, List.nil_append, List.cons_append, qpPlace, if_neg hno, this, List.flatMap_nil]
        cases rs with
        | nil => simp [qpRender, List.intercalate]
        | cons u rs => cases crlf <;> simp [qpRender, List.intercalate, qpSoft, List.intersperse]
    | cons it s ih =>
      intro col h h2 h3
      have := ih (col + it.width) h.2 (by simpa [qpWidth, Nat.add_assoc] using h2) h3
      rw [List.cons_append, qpPlace, if_pos h.1]
      simp only [this, List.flatMap_cons, List.append_assoc]

theorem qpPlace_render (crlf : Bool) (rows : List (List QpItem)) (h : QpRows rows) :
    (qpPlace (qpSoft crlf) 0 (List.flatten rows)).1 = qpRender crlf rows := by
  cases rows with
  | nil => rfl
  | cons s rs =>
    obtain ⟨hne, hr, hh, hrs⟩ := h
    rw [List.flatten_cons, qpPlace_rows crlf rs s 0 hr (by simpa using hh) hrs]
    cases rs with
    | nil => simp [qpRender, List.intercalate]
    | cons u rs => cases crlf <;> simp [qpRender, List.intercalate, qpSoft, List.intersperse]

theorem qpMust_iff (o : QpOpts) (col c : Nat) (next : Option Nat) :
    qpMustEncode o col c next = true ↔ QpQuoted o (col == 0) c next := by
  obtain ⟨q, t, h⟩ := o
  rcases next with _ | n <;> cases q <;> cases t <;> cases h <;> simp [qpMustEncode, QpQuoted] <;> omega

theorem toHex_eq (c : Nat) (h : c < 256) : 61 :: toHex c = qpEscape c := by
  have key : ∀ v < 16, (if v < 10 then 48 + v else 55 + v) = upperHex.getD v 0 := by decide
  have h1 : c / 16 % 16 = c / 16 := Nat.mod_eq_of_lt (by omega)
  simp only [toHex, qpEscape, h1, key _ (show c / 16 < 16 by omega), key _ (show c % 16 < 16 by omega)]

/-- The loop over the bytes of one line. `T` is what follows the line. -/
theorem qpLoop_line (o : QpOpts) (crlf : Bool) (T : List Nat) (fin : Option Nat) (hT : T.head? = fin) :
    ∀ (body : List Nat) (k col : Nat) (out : List Nat), (∀ c ∈ body, c < 256) →
    (o.istext = true → 10 ∉ body ∧ (fin = some 10 → body.getLast? ≠ some 13)) →
    ∃ col', b2aQpLoop o crlf (k + body.length) (body ++ T) col out =
      b2aQpLoop o crlf k T col' ((qpPlace (qpSoft crlf) col (qpItems o fin false (col == 0) body)).1.reverse ++ out) := by
  intro body
  induction body with
  | nil => intro k col out _ _; exact ⟨col, by simp [qpItems, qpPlace]⟩
  | cons c r ih =>
    intro k col out hb hl
    have hb' : ∀ x ∈ r, x < 256 := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    have hl' : o.istext = true → 10 ∉ r ∧ (fin = some 10 → r.getLast? ≠ some 13) := by
      intro ht
      obtain ⟨h1, h2⟩ := hl ht
      refine ⟨fun h => h1 (List.mem_cons_of_mem _ h), fun hf hx => h2 hf ?_⟩
      cases r with
      | nil => simp at hx
      | cons y r => simpa [List.getLast?_cons_cons] using hx
    have hnext : (r ++ T).head? = r.head?.or fin := by rw [List.head?_append, hT]
    have hlen : k + (c :: r).length = (k + r.length) + 1 := by simp; omega
    rw [hlen, List.cons_append, b2aQpLoop, hnext]
    rw [qpItems]
    simp only []
    generalize hn : r.head?.or fin = next
    by_cases hq : qpMustEncode o col c next = true
    · have hQ := (qpMust_iff o col c next).1 hq
      have he := toHex_eq c (hb c List.mem_cons_self)
      rw [if_pos hq, if_pos hQ, qpPlace]
      by_cases hc : col + 3 ≥ MAXLINESIZE
      · have hr : ¬ QpItem.room col ⟨qpEscape c, 3, false⟩ := by
          rintro (h | h)
          · have h1 : col + 3 < 76 := h
            have h2 : col + 3 ≥ 76 := hc
            omega
          · cases h
        obtain ⟨col', e⟩ := ih k 3 ((toHex c).reverse ++ [61] ++ ((qpSoft crlf).reverse ++ out)) hb' hl'
        refine ⟨col', ?_⟩
        simp only [if_pos hc, if_neg hr, Nat.zero_add]
        rw [e, ← he]
        simp [show ((3 : Nat) == 0) = false from rfl]
      · have hr : QpItem.room col ⟨qpEscape c, 3, false⟩ := by
          refine Or.inl ?_
          have h2 : ¬ col + 3 ≥ 76 := hc
          show col + 3 < 76
          omega
        obtain ⟨col', e⟩ := ih k (col + 3) ((toHex c).reverse ++ [61] ++ out) hb' hl'
        refine ⟨col', ?_⟩
        simp only [if_neg hc, if_pos hr]
        rw [e, ← he]
        simp [show (col + 3 == 0) = false from by simp]
    · have hQ : ¬ QpQuoted o (col == 0) c next := fun h => hq ((qpMust_iff o col c next).2 h)
      rw [if_neg hq, if_neg hQ]
      have hend : ¬ (o.istext && (c == 10 || (c == 13 && next == some 10))) = true := by
        intro h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        obtain ⟨ht, h⟩ := h
        obtain ⟨h1, h2⟩ := hl ht
        rcases h with h | ⟨h, h'⟩
        · exact h1 (by simp [h])
        · rw [h'] at hn
          cases r with
          | nil => exact h2 (by simpa using hn) (by simp [h])
          | cons y r => simp at hn; exact h1 (by simp [hn])
      rw [if_neg hend]
      simp only [Bool.false_eq_true, false_and, if_false]
      rw [qpPlace]
      by_cases hc : (next != none && next != some 10 && decide (col + 1 ≥ MAXLINESIZE)) = true
      · have hr : ¬ QpItem.room col ⟨[if o.header = true ∧ c = 32 then 95 else c], 1,
            decide (next = none ∨ next = some 10)⟩ := by
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, MAXLINESIZE] at hc
          simp only [QpItem.room, decide_eq_true_eq]; rintro (h | h | h)
          · have h1 : col + 1 < 76 := h
            have h2 : col + 1 ≥ 76 := of_decide_eq_true hc.2
            omega
          · exact hc.1.1 h
          · exact hc.1.2 h
        obtain ⟨col', e⟩ := ih k 1 ((if o.header && c == 32 then 95 else c) :: ((qpSoft crlf).reverse ++ out)) hb' hl'
        refine ⟨col', ?_⟩
        simp only [if_pos hc, if_neg hr, Nat.zero_add]
        rw [e]
        simp [show ((1 : Nat) == 0) = false from rfl]
      · have hr : QpItem.room col ⟨[if o.header = true ∧ c = 32 then 95 else c], 1,
            decide (next = none ∨ next = some 10)⟩ := by
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, MAXLINESIZE] at hc
          simp only [QpItem.room, decide_eq_true_eq]
          by_cases h1 : next = none
          · exact Or.inr (Or.inl h1)
          by_cases h2 : next = some 10
          · exact Or.inr (Or.inr h2)
          · left; have : ¬ col + 1 ≥ 76 := fun h => hc ⟨⟨h1, h2⟩, decide_eq_true h⟩
            omega
        obtain ⟨col', e⟩ := ih k (col + 1) ((if o.header && c == 32 then 95 else c) :: out) hb' hl'
        refine ⟨col', ?_⟩
        simp only [if_neg hc, if_pos hr]
        rw [e]
        simp [show (col + 1 == 0) = false from by simp]

theorem qpPlace_one (soft : List Nat) (col : Nat) (it : QpItem) :
    (qpPlace soft col [it]).1 = (if it.room col then [] else soft) ++ it.text := by
  rw [qpPlace]; split <;> simp [qpPlace]

theorem qpPlace_protect_cons (soft : List Nat) (it : QpItem) (r1 r2 : List QpItem)
    (h : ∀ col out, qpProtect ((qpPlace soft col r1).1.reverse ++ out) = (qpPlace soft col r2).1.reverse ++ out)
    (col : Nat) (out : List Nat) :
    qpProtect ((qpPlace soft col (it :: r1)).1.reverse ++ out) = (qpPlace soft col (it :: r2)).1.reverse ++ out := by
  rw [qpPlace, qpPlace]
  split
  · simpa using h (col + it.width) (it.text.reverse ++ out)
  · simpa using h it.width (it.text.reverse ++ (soft.reverse ++ out))

/-- `qpProtect` turns the last blank of a line into `=20` or `=09`. -/
theorem qpProtect_line (o : QpOpts) (soft : List Nat) (f : Nat) : ∀ (body : List Nat) (first : Bool) (col : Nat) (out : List Nat),
    body ≠ [] → (∀ c ∈ body, c < 256) →
    qpProtect ((qpPlace soft col (qpItems o (some f) false first body)).1.reverse ++ out) =
      (qpPlace soft col (qpItems o (some f) true first body)).1.reverse ++ out := by
  intro body
  induction body with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons c r ih =>
    intro first col out _ hb
    have hc := hb c List.mem_cons_self
    cases r with
    | cons y r =>
      rw [qpItems, qpItems]
      simp only [Bool.false_eq_true, false_and, reduceCtorEq, and_false, if_false]
      exact qpPlace_protect_cons soft _ _ _
        (fun col out => ih false col out (by simp) (fun x hx => hb x (List.mem_cons_of_mem _ hx))) col out
    | nil =>
      have hdig : ∀ v < 16, (upperHex.getD v 0 == 32 || upperHex.getD v 0 == 9) = false := by decide
      have hd := hdig (c % 16) (by omega)
      have one : ∀ (x : Nat) (t : List Nat), (x == 32 || x == 9) = false → qpProtect (x :: t) = x :: t := by
        intro x t h; simp only [qpProtect, h]; rfl
      simp only [qpItems, List.head?_nil, Option.or, Bool.false_eq_true, false_and, if_false, true_and]
      by_cases hQ : QpQuoted o first c (some f)
      · simp only [if_pos hQ, qpPlace_one, qpEscape, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append]
        exact one _ _ hd
      · simp only [if_neg hQ]
        by_cases hp : c = 9 ∨ c = 32 ∧ ¬ o.header = true
        · have h1 : ¬ (o.header = true ∧ c = 32) := by
            rcases hp with h | h
            · omega
            · exact fun hx => h.2 hx.1
          have h2 : (c == 32 || c == 9) = true := by rcases hp with h | h <;> simp [h]
          have he := toHex_eq c hc
          simp only [if_pos hp, if_neg h1, qpPlace_one, QpItem.room, ← he, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons_append, qpProtect, h2, if_true, reduceCtorEq, false_or, List.append_assoc]
          rfl
        · simp only [if_neg hp, qpPlace_one, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append]
          apply one
          split
          · rfl
          · rename_i h; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨fun h' => (not_or.1 hp).2 ⟨h', fun hh => h ⟨hh, h'⟩⟩, fun h' => hp (Or.inl h')⟩

theorem qpCrlf_iff (d : List Nat) : qpCrlf d = true ↔ FirstEndCr d := by
  rcases splitLf d with h | ⟨j, r, rfl, h⟩
  · have hn : d.findIdx? (· == 10) = none := by
      rw [List.findIdx?_eq_none_iff]; intro x hx; simp; rintro rfl; exact h hx
    simp only [qpCrlf, hn, Bool.false_eq_true, false_iff]
    rintro ⟨j, r, rfl, _⟩; exact h (by simp)
  · have hn : (j ++ 10 :: r).findIdx? (· == 10) = some j.length := by
      rw [List.findIdx?_append]
      have : j.findIdx? (· == 10) = none := by
        rw [List.findIdx?_eq_none_iff]; intro x hx; simp; rintro rfl; exact h hx
      rw [this, List.findIdx?_cons]
      simp
    have huniq : FirstEndCr (j ++ 10 :: r) ↔ ∃ j', j = j' ++ [13] := by
      constructor
      · rintro ⟨j', r', e, h'⟩
        refine ⟨j', ?_⟩
        have e' : j ++ 10 :: r = (j' ++ [13]) ++ 10 :: r' := by simpa using e
        have h2 : 10 ∉ j' ++ [13] := by simp [h']
        have a := congrArg (List.takeWhile (· != 10)) e'
        have t1 : ∀ l : List Nat, 10 ∉ l → ∀ t, List.takeWhile (· != 10) (l ++ 10 :: t) = l := by
          intro l hl t
          induction l with
          | nil => rfl
          | cons x l ihl =>
            simp only [List.mem_cons, not_or] at hl
            rw [List.cons_append, List.takeWhile_cons_of_pos (by simp; exact Ne.symm hl.1), ihl hl.2]
        rwa [t1 j h, t1 _ h2] at a
      · rintro ⟨j', rfl⟩
        exact ⟨j', r, by simp, fun hc => h (by simp [hc])⟩
    rw [huniq]
    simp only [qpCrlf, hn]
    rcases List.eq_nil_or_concat j with rfl | ⟨j', x, rfl⟩
    · simp
    · simp [List.getElem?_append]

theorem qpLoop_lines (o : QpOpts) (ho : o.istext = true) (crlf : Bool) (last : List Nat) (rows) (hlast : 10 ∉ last)
    (hr : QpRows rows) (he : rows.flatten = qpItems o none false true last) (hlb : ∀ c ∈ last, c < 256) :
    ∀ (ls : List QpLine) (k : Nat) (out : List Nat), (∀ l ∈ ls, l.Ok o) → (∀ c ∈ ls.flatMap QpLine.src, c < 256) →
    qpProtect out = out → (ls.flatMap QpLine.src ++ last).length < k →
    b2aQpLoop o crlf k (ls.flatMap QpLine.src ++ last) 0 out =
      (ls.flatMap (fun l => qpRender crlf l.rows ++ qpEol crlf) ++ qpRender crlf rows).reverse ++ out := by
  intro ls
  induction ls with
  | nil =>
    intro k out _ _ _ hk
    simp only [List.flatMap_nil, List.nil_append] at hk ⊢
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + last.length := ⟨k - last.length - 1, by omega⟩
    obtain ⟨col', e⟩ := qpLoop_line o crlf [] none rfl last (m + 1) 0 out hlb (fun _ => ⟨hlast, by simp⟩)
    rw [List.append_nil] at e
    rw [e, show ((0 : Nat) == 0) = true from rfl, ← he, qpPlace_render crlf rows hr]
    rfl
  | cons l ls ih =>
    intro k out hok hb hp hk
    obtain ⟨h1, h2, h3, h4⟩ := hok l List.mem_cons_self
    rw [List.flatMap_cons] at hb hk ⊢
    have hbl : ∀ c ∈ l.body, c < 256 := fun c hc => hb c (by simp [QpLine.src, hc])
    have hsrc : l.src = l.body ++ (if l.cr then [13, 10] else [10]) := rfl
    generalize hR : ls.flatMap QpLine.src ++ last = R at ih hk ⊢
    rw [List.append_assoc, hR] at hk ⊢
    have hlen : (l.src).length ≥ l.body.length + 1 := by rw [hsrc]; split <;> simp
    rw [List.length_append] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + l.body.length := ⟨k - l.body.length - 1, by omega⟩
    have hT : ((if l.cr then [13, 10] else [10]) ++ R).head? = some (if l.cr then 13 else 10) := by split <;> rfl
    obtain ⟨col', e⟩ := qpLoop_line o crlf ((if l.cr then [13, 10] else [10]) ++ R) _ hT l.body (m + 1) 0 out hbl
      (fun _ => ⟨h1, fun hf => h2 (by cases hc : l.cr <;> simp [hc] at hf ⊢)⟩)
    rw [hsrc, List.append_assoc, e, show ((0 : Nat) == 0) = true from rfl]
    have hprot : qpProtect ((qpPlace (qpSoft crlf) 0 (qpItems o (some (if l.cr then 13 else 10)) false true l.body)).1.reverse ++ out) =
        (qpRender crlf l.rows).reverse ++ out := by
      rw [← qpPlace_render crlf l.rows h3, h4]
      by_cases hne : l.body = []
      · simp only [hne, qpItems, qpPlace, List.reverse_nil, List.nil_append]; exact hp
      · exact qpProtect_line o _ _ l.body true 0 out hne hbl
    have hstep : ∀ col out', b2aQpLoop o crlf (m + 1) ((if l.cr then [13, 10] else [10]) ++ R) col out' =
        b2aQpLoop o crlf m R 0 ((qpEol crlf).reverse ++ qpProtect out') := by
      intro col out'
      cases l.cr <;> simp [b2aQpLoop, qpMustEncode, ho]
    rw [hstep, hprot, ih m _ (fun x hx => hok x (List.mem_cons_of_mem _ hx)) (fun c hc => hb c (List.mem_append_right _ hc))
      (by cases crlf <;> rfl) (by omega)]
    simp

theorem qpEncode_proven : QpEncodeLaw b2aQpA := by
  refine ⟨?_, ?_, ?_, ?_, fun s q t h => rfl, fun x q t h => rfl, fun x e q t h => rfl, fun d e t h => rfl,
    fun d q e h => rfl, fun d q t e => rfl⟩
  · intro q h crlf ls last rows hok hlast hr he hc hb
    have hcr : qpCrlf (ls.flatMap QpLine.src ++ last) = crlf := by
      rw [Bool.eq_iff_iff, qpCrlf_iff, hc]
    show Except.ok _ = _
    rw [b2aQp, hcr, qpLoop_lines ⟨q, true, h⟩ rfl crlf last rows hlast hr he (fun c hx => hb c (List.mem_append_right _ hx))
      ls _ [] hok (fun c hx => hb c (List.mem_append_left _ hx)) rfl (Nat.lt_succ_self _)]
    simp [qpEol]
  · intro q h d
    obtain ⟨ls, last, h1, h2, h3⟩ := qpLines_exist ⟨q, true, h⟩ _ d (Nat.le_refl _)
    obtain ⟨rows, hr, he⟩ := qpRows_exist (qpItems ⟨q, true, h⟩ none false true last) (qpItems_width _ _ _ _ _)
    exact ⟨ls, last, rows, h1, h2, hr, he, h3⟩
  · intro q h crlf d rows hr he hc hb
    have hcr : qpCrlf d = crlf := by rw [Bool.eq_iff_iff, qpCrlf_iff, hc]
    show Except.ok _ = _
    obtain ⟨col', e⟩ := qpLoop_line ⟨q, false, h⟩ crlf [] none rfl d 1 0 [] hb (by simp)
    rw [List.append_nil, Nat.add_comm] at e
    rw [b2aQp, hcr, e, show ((0 : Nat) == 0) = true from rfl, ← he, qpPlace_render crlf rows hr]
    simp [b2aQpLoop]
  · intro q h d
    exact qpRows_exist _ (qpItems_width _ _ _ _ _)

end PyLean.TextLibs.Binascii
