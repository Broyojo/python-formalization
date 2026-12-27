import PyLean.TextLibs.Pp.PrintersSpec
import PyLean.UnicodeObj.Ctype

/-! `_pprint_str`, Lib/pprint.py:426-479, CPython 3.15.2, for an object that is exactly a `str`, and laws of how it cuts the text. -/

namespace PyLean.TextLibs.Pp

open PyLean PyLean.CoreLibs.Cli
open PyLean.UnicodeObj (isSpace isLinebreak)

/-- `o.splitlines(True)`, with `cur` the line so far. -/
def linesGo : T → T → List T
  | cur, [] => if cur = [] then [] else [cur]
  | cur, 13 :: 10 :: r => (cur ++ [13, 10]) :: linesGo [] r
  | cur, c :: r => if isLinebreak c = true then (cur ++ [c]) :: linesGo [] r else linesGo (cur ++ [c]) r
/-- `re.findall(r'\S*\s*', line)` without the empty string at its end. -/
def words : Nat → T → List T
  | 0, _ => []
  | n + 1, t => if t = [] then [] else
    let a := t.takeWhile fun c => !isSpace c
    let r := t.dropWhile fun c => !isSpace c
    (a ++ r.takeWhile isSpace) :: words n (r.dropWhile isSpace)
/-- The loop over the parts of a line, :454-468: `lastLine` for `i == len(lines) - 1`; `w` is `max_width`. -/
def partsGo (rep : T → T) (w al : Int) (lastLine : Bool) : T → List T → List T
  | cur, [] => if cur = [] then [] else [cur]
  | cur, p :: r =>
    let w2 := if r = [] ∧ lastLine = true then w - al else w
    if (rep (cur ++ p)).length > w2 then (if cur = [] then [] else [cur]) ++ partsGo rep w al lastLine p r
    else partsGo rep w al lastLine (cur ++ p) r
/-- The loop over the lines, :439-468: the texts whose `repr`s are `chunks`. -/
def piecesGo (rep : T → T) (w al : Int) : List T → List T
  | [] => []
  | l :: r =>
    let w1 := if r = [] then w - al else w
    (if (rep l).length ≤ w1 then [l] else partsGo rep w al (decide (r = [])) [] (words (l.length + 1) l)) ++ piecesGo rep w al r
def strPieces (rep : T → T) (w al : Int) (t : T) : List T := piecesGo rep w al (linesGo [] t)

section
variable {U O : Type} (W : World2 U O) (S : Meths2 U O) (rep : T → T)
/-- The loop at :474-477 -/
def strWrite (st : O) (i : Int) : Bool → List T → M U O Unit
  | _, [] => return
  | first, x :: r => do
    if first = false then wr W st ([10] ++ spaces i)
    wr W st (rep x)
    strWrite st i false r
/-- `_pprint_str`; `rep` is `repr` of a `str` -/
def strP (o : T) (p : Pos O) : M U O Unit := do
  if o = [] then wr W p.st (rep o)
  else
    let i ← if p.level = 1 then deeper p.indent 1 else pure p.indent
    let al := if p.level = 1 then p.allowance + 1 else p.allowance
    let l := strPieces rep ((← get (·.width)) - i) al o
    if l.length = 1 then wr W p.st (rep ((linesGo [] o).getLast?.getD []))
    else
      if p.level = 1 then wrStart W S p.st [40] i
      strWrite W rep p.st i true l
      if p.level = 1 then closeParen W S p.st i

/-- The `repr`s of the pieces, each but the first in a new line with `i` spaces. -/
def Written (st : O) (i : Int) : List T → PS U O → Res U O Unit → (PS U O → Prop) → Prop
  | [], s, _, k => k s
  | [x], s, R, k => Wr W st (rep x) s R k
  | x :: y :: r, s, R, k => Wr W st (rep x) s R fun s => Wr W st (cs "\n" ++ spaces i) s R fun s => Written st i (y :: r) s R k
/-- An empty text and one that is not cut are their `repr`. Else the pieces stand under each other; at the outermost level in parentheses, a level
deeper if `expand`, else one column, with room for the `)`. -/
def StrSteps (x : T × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  let one (s : PS U O) : Prop := Wr W p.st (rep o) s R fun s => Ret R () s
  if o = [] then one s
  else if p.level = 1 then
    let i := if s.expand = true then p.indent + s.indentPer else p.indent + 1
    let l := strPieces rep (s.width - i) (p.allowance + 1) o
    if l.length = 1 then one s else Start W S p.st (cs "(") i s R fun s => Written W rep p.st i l s R fun s => Close W S p.st i s R
  else
    let l := strPieces rep (s.width - p.indent) p.allowance o
    if l.length = 1 then one s else Written W rep p.st p.indent l s R fun s => Ret R () s
end

/-! ### The lines and the words -/

theorem linesGo_flatten : ∀ (cur t : T), (linesGo cur t).flatten = cur ++ t := by
  intro cur t
  fun_induction linesGo cur t <;> simp_all
theorem linesGo_ne : ∀ (cur t : T), ∀ l ∈ linesGo cur t, l ≠ [] := by
  intro cur t
  fun_induction linesGo cur t <;> simp_all
theorem break_space (c : Nat) (h : isLinebreak c = true) : isSpace c = true := by
  have key : ∀ c ∈ UnicodeObj.Tables.linebreak, isSpace c = true := by decide +kernel
  exact key c (by simpa [isLinebreak] using h)

/-- Of a text the last character is white space. -/
def EndsSp (t : T) : Prop := ∃ a c, t = a ++ [c] ∧ isSpace c = true
/-- And it ends a line. -/
def EndsLine (t : T) : Prop := ∃ a c, t = a ++ [c] ∧ isLinebreak c = true
/-- Characters that are not white space, and then white space. -/
def Word (t : T) : Prop := ∃ a b, t = a ++ b ∧ (∀ c ∈ a, isSpace c = false) ∧ ∀ c ∈ b, isSpace c = true

theorem lines_end : ∀ (cur t : T), ∀ x y : List T, ∀ l, linesGo cur t = x ++ l :: y → y ≠ [] → EndsLine l := by
  intro cur t
  fun_induction linesGo cur t with
  | case1 => intro x y l h; cases x <;> simp at h
  | case2 => intro x y l h hy; rcases x with _ | ⟨a, x⟩ <;> simp at h; exact absurd h.2 hy
  | case3 cur r ih =>
    intro x y l h hy
    rcases x with _ | ⟨a, x⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨cur ++ [13], 10, by rw [← h.1]; simp, by decide +kernel⟩
    · simp only [List.cons_append, List.cons.injEq] at h; exact ih x y l h.2 hy
  | case4 cur c r _ hb ih =>
    intro x y l h hy
    rcases x with _ | ⟨a, x⟩
    · simp only [List.nil_append, List.cons.injEq] at h; exact ⟨cur, c, h.1.symm, hb⟩
    · simp only [List.cons_append, List.cons.injEq] at h; exact ih x y l h.2 hy
  | case5 cur c r _ hb ih => exact ih

/-- A list of words, each but the last with white space at its end. -/
def Words : List T → Prop
  | [] => True
  | [w] => Word w ∧ w ≠ []
  | w :: r => Word w ∧ EndsSp w ∧ Words r
theorem EndsSp.ne {t : T} (h : EndsSp t) : t ≠ [] := by obtain ⟨a, c, rfl, _⟩ := h; simp
theorem Words.tail {p : T} {r : List T} (h : Words (p :: r)) : Words r ∧ Word p ∧ p ≠ [] ∧ (r ≠ [] → EndsSp p) := by
  cases r with
  | nil => exact ⟨trivial, h.1, h.2, fun h => absurd rfl h⟩
  | cons x y => exact ⟨h.2.2, h.1, h.2.1.ne, fun _ => h.2.1⟩

theorem mem_takeWhile {p : Nat → Bool} : ∀ {t : T} {c}, c ∈ t.takeWhile p → p c = true
  | a :: r, c, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rename_i h1; rcases List.mem_cons.1 h with rfl | h
      · exact h1
      · exact mem_takeWhile h
    · cases h

theorem words_ok : ∀ (n : Nat) (t : T), t.length < n → (words n t).flatten = t ∧ Words (words n t)
  | 0, _, h => by omega
  | n + 1, t, h => by
    rw [words]
    by_cases ht : t = []
    · simp [ht, Words]
    · rw [if_neg ht]
      dsimp only
      have e1 := List.takeWhile_append_dropWhile (p := fun c => !isSpace c) (l := t)
      generalize ha : t.takeWhile (fun c => !isSpace c) = a at *
      generalize hr : t.dropWhile (fun c => !isSpace c) = r at *
      have e2 := List.takeWhile_append_dropWhile (p := isSpace) (l := r)
      generalize hb : r.takeWhile isSpace = b at *
      generalize hq : r.dropWhile isSpace = q at *
      have hw : Word (a ++ b) := ⟨a, b, rfl, fun c hc => by have := mem_takeWhile (ha ▸ hc); simpa using this, fun c hc => mem_takeWhile (hb ▸ hc)⟩
      have hne : a ++ b ≠ [] := by
        intro e
        obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 e
        subst h1 h2
        simp only [List.nil_append] at e1 e2
        subst e1 e2
        cases q with
        | nil => exact ht rfl
        | cons c q =>
          rw [List.takeWhile_cons] at ha hb
          cases hc : isSpace c <;> simp [hc] at ha hb
      have hl : q.length < n := by
        have : (a ++ b).length ≠ 0 := fun e => hne (List.length_eq_zero_iff.1 e)
        have : t.length = (a ++ b).length + q.length := by rw [← e1, ← e2]; simp; omega
        omega
      obtain ⟨h1, h2⟩ := words_ok n q hl
      refine ⟨by rw [List.flatten_cons, h1, List.append_assoc, e2, e1], ?_⟩
      cases hws : words n q with
      | nil => exact ⟨hw, hne⟩
      | cons x y =>
        rw [hws] at h2
        refine ⟨hw, ?_, h2⟩
        have hq' : q ≠ [] := by intro e; subst e; cases n <;> simp [words] at hws
        have hr' : r ≠ [] := by intro e; rw [e] at hq; exact hq' hq.symm
        have hb' : b ≠ [] := by
          cases r with
          | nil => exact absurd rfl hr'
          | cons c r =>
            have hc : isSpace c = true := by
              cases hx : isSpace c with
              | true => rfl
              | false =>
                have := List.head_dropWhile_not (p := fun c => !isSpace c) (l := t) (by rw [hr]; exact nofun)
                simp only [hr, List.head_cons, hx] at this; cases this
            rw [List.takeWhile_cons, hc] at hb; rw [← hb]; exact nofun
        refine ⟨a ++ b.dropLast, b.getLast hb', by rw [List.append_assoc, List.dropLast_concat_getLast], mem_takeWhile (p := isSpace) (t := r) (by rw [hb]; exact List.getLast_mem hb')⟩

/-! ### The pieces -/

/-- Two pieces in a row are cut behind white space, and either there a line ends, or the first with the word behind it is too long for `w`. -/
def Tight (rep : T → T) (w : Int) : List T → Prop
  | p :: q :: r => EndsSp p ∧ (EndsLine p ∨ ∃ u v, q = u ++ v ∧ u ≠ [] ∧ Word u ∧ w < (rep (p ++ u)).length) ∧ Tight rep w (q :: r)
  | _ => True
section
variable {rep : T → T} {w al : Int} {e : Bool}

theorem partsGo_flatten : ∀ (ps : List T) (cur : T), (partsGo rep w al e cur ps).flatten = cur ++ ps.flatten
  | [], cur => by rw [partsGo]; split <;> simp_all
  | p :: r, cur => by
    rw [partsGo]
    generalize (if r = [] ∧ e = true then w - al else w) = w2
    split
    · rw [List.flatten_append, partsGo_flatten r]; split <;> simp_all
    · rw [partsGo_flatten r]; simp

theorem partsGo_head : ∀ (ps : List T) (cur : T), cur ≠ [] → ∃ x tl, partsGo rep w al e cur ps = (cur ++ x) :: tl
  | [], cur, h => ⟨[], [], by rw [partsGo, if_neg h]; simp⟩
  | p :: r, cur, h => by
    rw [partsGo]
    generalize (if r = [] ∧ e = true then w - al else w) = w2
    split
    · exact ⟨[], _, by simp [h]; rfl⟩
    · obtain ⟨x, tl, e⟩ := partsGo_head r (cur ++ p) (by simp [h])
      exact ⟨p ++ x, tl, by rw [e]; simp⟩

/-- A piece is one word or fits; the last of the last line also with the allowance. -/
theorem partsGo_fits (ha : 0 ≤ al) : ∀ (ps : List T) (cur : T), Words ps → (Word cur ∨ ((rep cur).length : Int) ≤ w) →
    (∀ x ∈ partsGo rep w al e cur ps, x ≠ [] ∧ (Word x ∨ ((rep x).length : Int) ≤ w)) ∧
    (ps ≠ [] → e = true → ∀ x, (partsGo rep w al e cur ps).getLast? = some x → Word x ∨ ((rep x).length : Int) ≤ w - al)
  | [], cur, _, h => ⟨fun x hx => by rw [partsGo] at hx; split at hx <;> simp_all, fun h => absurd rfl h⟩
  | p :: r, cur, hp, hc => by
    obtain ⟨h1, h2, h3, _⟩ := hp.tail
    rw [partsGo]
    have hle : (if r = [] ∧ e = true then w - al else w) ≤ w := by split <;> omega
    have hlast : r = [] → e = true → (if r = [] ∧ e = true then w - al else w) = w - al := fun a b => if_pos ⟨a, b⟩
    generalize (if r = [] ∧ e = true then w - al else w) = w2 at *
    split
    · obtain ⟨i1, i2⟩ := partsGo_fits ha r p h1 (.inl h2)
      refine ⟨fun x hx => ?_, fun _ he x hx => ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · split at hx <;> simp_all
        · exact i1 x hx
      · obtain ⟨y, tl, e1⟩ := partsGo_head (rep := rep) (w := w) (al := al) (e := e) r p h3
        have hx : (partsGo rep w al e p r).getLast? = some x := by rw [List.getLast?_append, e1] at hx; rw [e1]; simpa using hx
        by_cases hr : r = []
        · subst hr; rw [partsGo, if_neg h3] at hx; simp at hx; subst hx; exact .inl h2
        · exact i2 hr he x hx
    · obtain ⟨i1, i2⟩ := partsGo_fits ha r (cur ++ p) h1 (.inr (by omega))
      refine ⟨i1, fun _ he x hx => ?_⟩
      by_cases hr : r = []
      · have := hlast hr he
        subst hr; rw [partsGo, if_neg (by simp [h3])] at hx; simp at hx; subst hx; right; omega
      · exact i2 hr he x hx

theorem EndsSp.append {a b : T} (h : EndsSp b) : EndsSp (a ++ b) := by obtain ⟨x, c, rfl, h⟩ := h; exact ⟨a ++ x, c, by simp, h⟩
theorem partsGo_tight (ha : 0 ≤ al) : ∀ (ps : List T) (cur : T), Words ps → (ps ≠ [] → cur = [] ∨ EndsSp cur) → Tight rep (w - al) (partsGo rep w al e cur ps)
  | [], cur, _, _ => by rw [partsGo]; split <;> trivial
  | p :: r, cur, hp, hc => by
    obtain ⟨h1, h2, h3, h4⟩ := hp.tail
    rw [partsGo]
    have hge : w - al ≤ (if r = [] ∧ e = true then w - al else w) := by split <;> omega
    generalize (if r = [] ∧ e = true then w - al else w) = w2 at *
    split
    · have ih := partsGo_tight ha r p h1 fun h => .inr (h4 h)
      split
      · exact ih
      · rename_i hb hcur
        obtain ⟨x, tl, e1⟩ := partsGo_head (rep := rep) (w := w) (al := al) (e := e) r p h3
        rw [e1] at ih ⊢
        exact ⟨(hc nofun).resolve_left hcur, .inr ⟨p, x, rfl, h3, h2, by omega⟩, ih⟩
    · exact partsGo_tight ha r _ h1 fun h => .inr (h4 h).append

/-- Joined behind a piece that ends a line. -/
theorem tight_append : ∀ (a b : List T), Tight rep w a → Tight rep w b → (b ≠ [] → ∀ x, a.getLast? = some x → EndsLine x) → Tight rep w (a ++ b)
  | [], b, _, hb, _ => hb
  | [x], [], _, _, _ => trivial
  | [x], y :: r, _, hb, h => by
    obtain ⟨a, c, e, hc⟩ := h nofun x rfl
    exact ⟨⟨a, c, e, break_space c hc⟩, .inl ⟨a, c, e, hc⟩, hb⟩
  | x :: y :: r, b, ha, hb, h => ⟨ha.1, ha.2.1, tight_append (y :: r) b ha.2.2 hb fun hn z hz => h hn z (by simpa using hz)⟩

/-- What is cut from a line ends as the line does. -/
theorem last_of_flatten : ∀ {l : List T} {x : T}, l.getLast? = some x → x ≠ [] → EndsLine l.flatten → EndsLine x := by
  intro l x h hx ⟨a, c, e, hc⟩
  have hl : l = l.dropLast ++ [x] := by
    have hn : l ≠ [] := by intro e; simp [e] at h
    have := List.dropLast_concat_getLast hn
    rw [List.getLast?_eq_some_getLast hn] at h; cases h; exact this.symm
  rw [hl, List.flatten_append] at e
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at e
  have hx' := List.dropLast_concat_getLast hx
  rw [← hx', ← List.append_assoc] at e
  have := List.append_inj_right' e rfl
  simp only [List.cons.injEq, and_true] at this
  exact ⟨x.dropLast, c, by rw [← this]; exact hx'.symm, hc⟩

theorem piecesGo_ok (ha : 0 ≤ al) : ∀ (ls : List T), (∀ l ∈ ls, l ≠ []) → (∀ x y l, ls = x ++ l :: y → y ≠ [] → EndsLine l) →
    (piecesGo rep w al ls).flatten = ls.flatten ∧ (∀ x ∈ piecesGo rep w al ls, x ≠ [] ∧ (Word x ∨ ((rep x).length : Int) ≤ w)) ∧
    Tight rep (w - al) (piecesGo rep w al ls) ∧ ∀ x, (piecesGo rep w al ls).getLast? = some x → Word x ∨ ((rep x).length : Int) ≤ w - al
  | [], _, _ => ⟨rfl, nofun, trivial, nofun⟩
  | l :: r, hn, he => by
    obtain ⟨i1, i2, i3, i4⟩ := piecesGo_ok ha r (fun x h => hn x (List.mem_cons_of_mem _ h)) fun x y k h => he (l :: x) y k (by rw [h]; rfl)
    have hl := hn l List.mem_cons_self
    obtain ⟨w1, w2⟩ := words_ok (l.length + 1) l (Nat.lt_succ_self _)
    have hwne : words (l.length + 1) l ≠ [] := fun e => by rw [e] at w1; exact hl w1.symm
    -- the pieces of this line
    have key : ∃ A : List T, (if ((rep l).length : Int) ≤ (if r = [] then w - al else w) then [l] else partsGo rep w al (decide (r = [])) [] (words (l.length + 1) l)) = A ∧
        A.flatten = l ∧ (∀ x ∈ A, x ≠ [] ∧ (Word x ∨ ((rep x).length : Int) ≤ w)) ∧ Tight rep (w - al) A ∧ (r = [] → ∀ x, A.getLast? = some x → Word x ∨ ((rep x).length : Int) ≤ w - al) := by
      refine ⟨_, rfl, ?_⟩
      by_cases hf : ((rep l).length : Int) ≤ (if r = [] then w - al else w)
      · rw [if_pos hf]
        have hf' : ((rep l).length : Int) ≤ w := by split at hf <;> omega
        refine ⟨by simp, fun x hx => ?_, trivial, fun hr x hx => ?_⟩
        · simp at hx; subst hx; exact ⟨hl, .inr hf'⟩
        · rw [if_pos hr] at hf; simp at hx; subst hx; exact .inr hf
      · rw [if_neg hf]
        obtain ⟨f1, f2⟩ := partsGo_fits (rep := rep) (w := w) (e := decide (r = [])) ha _ [] w2 (.inl ⟨[], [], rfl, nofun, nofun⟩)
        exact ⟨by rw [partsGo_flatten, w1]; rfl, f1, partsGo_tight ha _ _ w2 fun _ => .inl rfl, fun hr => f2 hwne (by simpa using hr)⟩
    obtain ⟨A, eA, a1, a2, a3, a4⟩ := key
    have e : piecesGo rep w al (l :: r) = A ++ piecesGo rep w al r := by rw [piecesGo, ← eA]
    have hA : A ≠ [] := fun e => by rw [e] at a1; exact hl a1.symm
    rw [e]
    refine ⟨by rw [List.flatten_append, a1, i1]; rfl, fun x hx => (List.mem_append.1 hx).elim (a2 x) (i2 x), tight_append _ _ a3 i3 fun hb x hx => ?_, fun x hx => ?_⟩
    · have hr : r ≠ [] := fun e => by rw [e] at hb; exact hb rfl
      exact last_of_flatten hx (a2 x (List.mem_of_getLast? hx)).1 (by rw [a1]; exact he [] r l rfl hr)
    · by_cases hr : r = []
      · subst hr; rw [piecesGo, List.append_nil] at hx; exact a4 rfl x hx
      · have hb : piecesGo rep w al r ≠ [] := fun e => by
          rw [e] at i1
          cases r with
          | nil => exact hr rfl
          | cons y r =>
            have := hn y (by simp)
            simp only [List.flatten_nil, List.flatten_cons] at i1
            exact this (List.append_eq_nil_iff.1 i1.symm).1
        rw [List.getLast?_append] at hx
        cases h : (piecesGo rep w al r).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.1 h) hb
        | some y => rw [h] at hx; cases hx; exact i4 x h
end

/-- For every function in the place of `repr`, every text, `width` and `allowance >= 0`: the pieces are not empty and together are the text; each is one
word with the white space behind it, or fits `width`, and the last also `width - allowance`; and where two meet there is white space, and a line
ends or the first and the next word are too long for `width - allowance`. -/
def StrLaw : Prop := ∀ (rep : T → T) (t : T) (width allowance : Int), 0 ≤ allowance →
  (strPieces rep width allowance t).flatten = t ∧ (∀ x ∈ strPieces rep width allowance t, x ≠ [] ∧ (Word x ∨ ((rep x).length : Int) ≤ width)) ∧
  Tight rep (width - allowance) (strPieces rep width allowance t) ∧
  ∀ x, (strPieces rep width allowance t).getLast? = some x → Word x ∨ ((rep x).length : Int) ≤ width - allowance
theorem strLaw_proven : StrLaw := fun rep t w al ha => by
  have := piecesGo_ok (rep := rep) (w := w) ha (linesGo [] t) (linesGo_ne [] t) (lines_end [] t)
  rw [linesGo_flatten] at this
  exact this

section
variable {U O : Type} (W : World2 U O) (S : Meths2 U O) (rep : T → T)
set_option allowUnsafeReducibility true in
attribute [local reducible] XM

theorem line_one {w al w1 : Int} {e : Bool} {l : T} (hl : l ≠ []) :
    1 ≤ (if ((rep l).length : Int) ≤ w1 then [l] else partsGo rep w al e [] (words (l.length + 1) l)).length := by
  split
  · simp
  · have h1 := partsGo_flatten (rep := rep) (w := w) (al := al) (e := e) (words (l.length + 1) l) []
    rw [(words_ok _ l (Nat.lt_succ_self _)).1] at h1
    cases h : partsGo rep w al e [] (words (l.length + 1) l) with
    | nil => rw [h] at h1; exact absurd h1.symm hl
    | cons _ _ => simp
/-- Only one piece: the text has one line. -/
theorem one_line {w al : Int} {t : T} (h : (strPieces rep w al t).length = 1) : (linesGo [] t).getLast?.getD [] = t := by
  have hf := linesGo_flatten [] t
  have hn := linesGo_ne [] t
  unfold strPieces at h
  cases hl : linesGo [] t with
  | nil => rw [hl] at h; cases h
  | cons a r =>
    rw [hl] at h hf hn
    cases r with
    | nil => simpa using hf
    | cons b r =>
      rw [piecesGo, piecesGo, List.length_append, List.length_append] at h
      have h1 := line_one rep (w := w) (al := al) (w1 := if b :: r = [] then w - al else w) (e := decide (b :: r = [])) (hn a (by simp))
      have h2 := line_one rep (w := w) (al := al) (w1 := if r = [] then w - al else w) (e := decide (r = [])) (hn b (by simp))
      exact absurd h (by omega)

theorem written_iff (st : O) (i : Int) (R : Res U O Unit) (k : PS U O → Prop) : ∀ (l : List T) (s : PS U O),
    Then (strWrite W rep st i true l s) R (fun _ s => k s) ↔ Written W rep st i l s R k
  | [], s => by steps [strWrite, Written]
  | [x], s => by steps [strWrite, Written, wr, Wr, Bool.true_eq_false, if_false]
  | x :: y :: r, s => by
    rw [Written]
    rw [strWrite]
    steps [wr, Wr, Bool.true_eq_false, if_false]
    refine then_congr fun _ s => ?_
    rw [strWrite]
    steps [wr, if_true]
    refine then_congr fun _ s => ?_
    have := written_iff st i R k (y :: r) s
    rw [strWrite] at this
    simpa only [then_bind, then_ite, then_pure, wr, Bool.true_eq_false, if_false] using this

theorem strP_only : Only (StrSteps W S rep) (fun x => strP W S rep x.1 x.2) := by
  rintro ⟨o, p⟩ s R
  rw [← then_last]
  steps [strP, StrSteps]
  by_cases h0 : o = []
  · rw [if_pos h0, if_pos h0]; steps [wr, Wr]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : p.level = 1
    · simp only [h1, if_true]
      steps [deeper_iff, Deeper]
      generalize (if s.expand = true then p.indent + s.indentPer else p.indent + 1) = i
      by_cases h : (strPieces rep (s.width - i) (p.allowance + 1) o).length = 1
      · rw [if_pos h, if_pos h, one_line rep h]; steps [wr, Wr]
      · rw [if_neg h, if_neg h]
        steps [wrStart, wr, Start, Wr]
        refine then_congr fun _ s => then_congr fun _ s => ?_
        rw [← written_iff]; steps [closeParen, wrEnd, wr, Close, End, Wr]; exact Iff.rfl
    · simp only [h1, if_false]
      steps []
      by_cases h : (strPieces rep (s.width - p.indent) p.allowance o).length = 1
      · rw [if_pos h, if_pos h, one_line rep h]; steps [wr, Wr]
      · rw [if_neg h, if_neg h, ← written_iff]
end

end PyLean.TextLibs.Pp
