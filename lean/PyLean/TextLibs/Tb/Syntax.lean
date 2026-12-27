import PyLean.TextLibs.Tb.Width

/-!
`TracebackException._format_syntax_error`, Lib/traceback.py:1521-1616: the lines for a SyntaxError, and under which columns the carets are. The text of the source line is a
list of code points; a file name and a message are arbitrary objects, whose truth and whose text can raise.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

/-- An object of which only the truth and `format(x, '')` matter. -/
structure Val where
  truth : Py Bool
  text : Py T
inductive TextV
  | str (t : T)
  /-- None, or anything else that is no str. -/
  | other
inductive OffV
  | none
  | int (n : Int)
  | other
/-- The attributes of the `TracebackException` that the method reads. `lineno` and `end_lineno` are the texts that `__init__` stores, or None. -/
structure SynErr where
  filename : Option Val
  lineno : Option T
  endLineno : Option T
  text : TextV
  offset : OffV
  endOffset : OffV
  msg : Val
structure Theme where
  filename : T
  lineNo : T
  reset : T
  type : T
  message : T
  highlight : T
/-- The state of the generator: the attributes, and what it has given so far. -/
abbrev Gen := XM PyExc (SynErr × List T)
def give (t : T) : Gen Unit := fun s => (.ok (), s.1, s.2 ++ [t])
def self_ : Gen SynErr := fun s => (.ok s.1, s)
def py {α : Type} (x : Py α) : Gen α := fun s => (x, s)
def rep (n : Int) (c : Nat) : T := List.replicate n.toNat c
def stripEnd (p : Nat → Bool) (t : T) : T := (t.reverse.dropWhile p).reverse
/-- `text.rstrip('\n')`, and that without spaces, newlines and form feeds at the start. -/
def rtext (t : T) : T := stripEnd (· == 10) t
def ltext (t : T) : T := (rtext t).dropWhile fun c => c == 32 || c == 10 || c == 12
def line4 (t : T) : T := cs "    " ++ t ++ [10]

/-- `with suppress(Exception): self._find_keyword_typos()`: the method is a parameter, which changes the attributes, and may raise. -/
def suppressed (typos : SynErr → Option PyExc × SynErr) : Gen Unit := fun s =>
  match typos s.1 with
  | (some e, s') => if e.className = "KeyboardInterrupt" ∨ e.className = "SystemExit" ∨ e.className = "GeneratorExit" then (.error e, s', s.2) else (.ok (), s', s.2)
  | (none, s') => (.ok (), s', s.2)
/-- :1555-1575 -/
def ends (e : SynErr) (t : T) (o : Int) : Int × Int :=
  let stop : Int := if e.lineno = e.endLineno then (match e.endOffset with | .int n => if n ≠ 0 then n else o | _ => o) else (rtext t).length + 1
  let start : Int := if t ≠ [] ∧ o > t.length then (rtext t).length + 1 else o
  let stop : Int := if t ≠ [] ∧ stop > t.length then (rtext t).length + 1 else stop
  (start, if start ≥ stop ∨ stop < 0 then start + 1 else stop)
/-- :1577-1604 -/
def caretLines (u : Uni) (th : Theme) (color : Bool) (t : T) (p : Int × Int) : Gen Unit := do
  let l := ltext t
  let spaces : Int := (rtext t).length - l.length
  let colno := p.1 - 1 - spaces
  let endColno := p.2 - 1 - spaces
  if colno ≥ 0 then
    let dp := displayWidth u l (some colno)
    let high := (l.take endColno.toNat).drop colno.toNat
    let count := if high ≠ [] then displayWidth u high none else endColno - colno
    if color = true then
      give (line4 (l.take colno.toNat ++ th.highlight ++ high ++ th.reset ++ l.drop endColno.toNat))
      give (line4 (rep dp 32 ++ th.highlight ++ rep count 94 ++ th.reset))
    else
      give (line4 l)
      give (line4 (rep dp 32 ++ [] ++ rep count 94 ++ []))
  else give (line4 l)
/-- :1529-1540 -/
def placeOf (th : Theme) (e : SynErr) : Gen T := match e.lineno with
  | some n => do
    let name ← match e.filename with
      | some f => do
        let b ← py f.truth
        if b = true then py f.text else pure (cs "<string>")
      | none => pure (cs "<string>")
    give (cs "  File " ++ th.filename ++ cs "\"" ++ name ++ cs "\"" ++ th.reset ++ cs ", line " ++ th.lineNo ++ n ++ th.reset ++ [10])
    pure []
  | none => match e.filename with
    | some f => do
      let name ← py f.text
      pure (cs " (" ++ name ++ cs ")")
    | none => pure []
/-- :1549-1604 -/
def shownOf (u : Uni) (th : Theme) (color : Bool) (e : SynErr) : Gen Unit := match e.text with
  | .other => raise (.named "AttributeError" "~text")
  | .str t => match e.offset with
    | .none => give (line4 (ltext t))
    | .int o => caretLines u th color t (ends e t o)
    | .other => pure ()
/-- :1542-1604 -/
def sourceOf (u : Uni) (th : Theme) (color : Bool) (typos : SynErr → Option PyExc × SynErr) (e : SynErr) : Gen Unit := match e.text with
  | .other => pure ()
  | .str _ => do
    suppressed typos
    let e ← self_
    shownOf u th color e
/-- :1605-1609, and the text of the message in the last line -/
def detailOf (m : Val) : Py T := match m.truth with
  | .ok true => m.text
  | .ok false => .ok (cs "<no detail available>")
  | .error x => if x.className = "TypeError" then m.text else .error x
/-- `_format_syntax_error(stype, colorize=...)`, with the theme already there -/
def formatSyntax (u : Uni) (th : Theme) (color : Bool) (typos : SynErr → Option PyExc × SynErr) (stype : T) : Gen Unit := do
  let e ← self_
  let suffix ← placeOf th e
  sourceOf u th color typos e
  let e ← self_
  let m ← py (detailOf e.msg)
  give (th.type ++ stype ++ th.reset ++ cs ": " ++ th.message ++ m ++ th.reset ++ suffix ++ [10])

/-! ### What it gives -/

/-- `t`, unless raising. -/
abbrev Outcome := Except PyExc Unit × SynErr × List T

/-- The columns of the text, from 1, that are marked: from `a` to before `b`. The end is `end_offset` if the error ends on the line where it starts, and the end of the line if not. An
end that is missing, no int, 0, or not after the start is one after the start, and a column behind the text is the one after its last character. -/
inductive Marks (e : SynErr) (t : T) (o : Int) : Int → Int → Prop
  | mk (stop a b c : Int) :
      (e.lineno ≠ e.endLineno → stop = (rtext t).length + 1) →
      (e.lineno = e.endLineno → ∀ n, e.endOffset = .int n → n ≠ 0 → stop = n) →
      (e.lineno = e.endLineno → (∀ n, e.endOffset = .int n → n = 0) → stop = o) →
      ((t ≠ [] ∧ (t.length : Int) < o) → a = (rtext t).length + 1) → (¬(t ≠ [] ∧ (t.length : Int) < o) → a = o) →
      ((t ≠ [] ∧ (t.length : Int) < stop) → c = (rtext t).length + 1) → (¬(t ≠ [] ∧ (t.length : Int) < stop) → c = stop) →
      ((a < c ∧ 0 ≤ c) → b = c) → (¬(a < c ∧ 0 ≤ c) → b = a + 1) → Marks e t o a b
/-- The lines for the source text: none without a text, or if the offset is neither None nor an int. The text is shown without the white space at its start; the carets are under
the marked columns, as wide as the characters above them, unless the marks start in that white space. -/
inductive Source (u : Uni) (th : Theme) (color : Bool) (e : SynErr) : List T → Prop
  | noText : e.text = .other → Source u th color e []
  | noOffset (t : T) : e.text = .str t → e.offset = .none → Source u th color e [line4 (ltext t)]
  | odd (t : T) : e.text = .str t → e.offset = .other → Source u th color e []
  | early (t : T) (o a b : Int) : e.text = .str t → e.offset = .int o → Marks e t o a b → a ≤ (rtext t).length - (ltext t).length → Source u th color e [line4 (ltext t)]
  | carets (t : T) (o a b : Int) (pre mid post : T) (blank : Nat) (n : Int) : e.text = .str t → e.offset = .int o → Marks e t o a b → rtext t = List.take blank (rtext t) ++ ltext t →
      (blank : Int) + (ltext t).length = (rtext t).length → (blank : Int) < a →
      ltext t = pre ++ mid ++ post → pre = (ltext t).take (a - 1 - blank).toNat → pre ++ mid = (ltext t).take (b - 1 - blank).toNat →
      (mid = [] → n = b - a) → (mid ≠ [] → n = displayWidth u mid none) →
      Source u th color e (if color = true then
          [line4 (pre ++ th.highlight ++ mid ++ th.reset ++ post), line4 (rep (displayWidth u pre none) 32 ++ th.highlight ++ rep n 94 ++ th.reset)]
        else [line4 (ltext t), line4 (rep (displayWidth u pre none) 32 ++ rep n 94)])

theorem ends_marks (e : SynErr) (t : T) (o : Int) : Marks e t o (ends e t o).1 (ends e t o).2 := by
  unfold ends; dsimp only
  refine .mk (if e.lineno = e.endLineno then (match e.endOffset with | .int n => if n ≠ 0 then n else o | _ => o) else (rtext t).length + 1) _ _
    (if t ≠ [] ∧ (if e.lineno = e.endLineno then (match e.endOffset with | .int n => if n ≠ 0 then n else o | _ => o) else ((rtext t).length : Int) + 1) > t.length then ((rtext t).length : Int) + 1
      else (if e.lineno = e.endLineno then (match e.endOffset with | .int n => if n ≠ 0 then n else o | _ => o) else ((rtext t).length : Int) + 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h; rw [if_neg h]
  · intro h n hn h0; simp only [h, hn, if_true]; rw [if_pos h0]
  · intro h hn; rw [if_pos h]
    cases he : e.endOffset with
    | int n => dsimp only; rw [if_neg (fun h => h (hn n he))]
    | none => rfl
    | other => rfl
  · intro h; exact if_pos h
  · intro h; exact if_neg h
  · intro h; exact if_pos h
  · intro h; exact if_neg h
  · intro h; exact if_neg (by omega)
  · intro h; exact if_pos (by omega)
/-- The marks are what they are. -/
theorem marks_one {e : SynErr} {t : T} {o a b a' b' : Int} (h : Marks e t o a b) (h' : Marks e t o a' b') : a = a' ∧ b = b' := by
  obtain ⟨s, _, _, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨s', _, _, c', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h'
  have hs : s = s' := by
    by_cases hl : e.lineno = e.endLineno
    · cases he : e.endOffset with
      | int n =>
        by_cases h0 : n = 0
        · rw [h3 hl (fun m hm => by rw [he] at hm; cases hm; exact h0), g3 hl (fun m hm => by rw [he] at hm; cases hm; exact h0)]
        · rw [h2 hl n he h0, g2 hl n he h0]
      | none => rw [h3 hl (fun m hm => by rw [he] at hm; cases hm), g3 hl (fun m hm => by rw [he] at hm; cases hm)]
      | other => rw [h3 hl (fun m hm => by rw [he] at hm; cases hm), g3 hl (fun m hm => by rw [he] at hm; cases hm)]
    · rw [h1 hl, g1 hl]
  subst hs
  have ha : a = a' := by
    by_cases h : t ≠ [] ∧ (t.length : Int) < o
    · rw [h4 h, g4 h]
    · rw [h5 h, g5 h]
  subst ha
  have hc : c = c' := by
    by_cases h : t ≠ [] ∧ (t.length : Int) < s
    · rw [h6 h, g6 h]
    · rw [h7 h, g7 h]
  subst hc
  refine ⟨rfl, ?_⟩
  by_cases h : a < c ∧ 0 ≤ c
  · rw [h8 h, g8 h]
  · rw [h9 h, g9 h]

theorem ltext_split (t : T) : ∃ w, rtext t = w ++ ltext t := by
  unfold ltext; exact ⟨(rtext t).takeWhile _, List.takeWhile_append_dropWhile.symm⟩
/-- The lines are what they are. -/
theorem source_one {u : Uni} {th : Theme} {color : Bool} {e : SynErr} {l l' : List T} (h : Source u th color e l) (h' : Source u th color e l') : l = l' := by
  cases h with
  | noText h1 => cases h' with
    | noText _ => rfl
    | noOffset t g1 g2 => rw [h1] at g1; cases g1
    | odd t g1 g2 => rfl
    | early t o a b g1 => rw [h1] at g1; cases g1
    | carets t o a b p m q k n g1 => rw [h1] at g1; cases g1
  | noOffset t h1 h2 => cases h' with
    | noText g1 => rw [h1] at g1; cases g1
    | noOffset t g1 g2 => rw [h1] at g1; cases g1; rfl
    | odd t g1 g2 => rw [h2] at g2; cases g2
    | early t o a b g1 g2 => rw [h2] at g2; cases g2
    | carets t o a b p m q k n g1 g2 => rw [h2] at g2; cases g2
  | odd t h1 h2 => cases h' with
    | noText g1 => rfl
    | noOffset t g1 g2 => rw [h2] at g2; cases g2
    | odd t g1 g2 => rfl
    | early t o a b g1 g2 => rw [h2] at g2; cases g2
    | carets t o a b p m q k n g1 g2 => rw [h2] at g2; cases g2
  | early t o a b h1 h2 h3 h4 => cases h' with
    | noText g1 => rw [h1] at g1; cases g1
    | noOffset t g1 g2 => rw [h2] at g2; cases g2
    | odd t g1 g2 => rw [h2] at g2; cases g2
    | early t o a b g1 g2 => rw [h1] at g1; cases g1; rfl
    | carets t o a b p m q k n g1 g2 g3 g4 g5 g6 => rw [h1] at g1; cases g1; rw [h2] at g2; cases g2; obtain ⟨rfl, rfl⟩ := marks_one h3 g3; omega
  | carets t o a b p m q k n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => cases h' with
    | noText g1 => rw [h1] at g1; cases g1
    | noOffset t g1 g2 => rw [h2] at g2; cases g2
    | odd t g1 g2 => rw [h2] at g2; cases g2
    | early t o a b g1 g2 g3 g4 => rw [h1] at g1; cases g1; rw [h2] at g2; cases g2; obtain ⟨rfl, rfl⟩ := marks_one h3 g3; omega
    | carets t o a b p' m' q' k' n' g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 =>
      rw [h1] at g1; cases g1; rw [h2] at g2; cases g2; obtain ⟨rfl, rfl⟩ := marks_one h3 g3
      obtain rfl : k = k' := by omega
      obtain rfl : p = p' := by rw [h8, g8]
      obtain rfl : m = m' := List.append_cancel_left (h9.trans g9.symm)
      obtain rfl : q = q' := List.append_cancel_left (h7.symm.trans g7)
      obtain rfl : n = n' := by
        by_cases hm : m = []
        · rw [h10 hm, g10 hm]
        · rw [h11 hm, g11 hm]
      rfl

/-- The name of the file: `<string>` if there is none or it is false. -/
inductive Named : Option Val → Py T → Prop
  | none : Named none (.ok (cs "<string>"))
  | false_ (f : Val) : f.truth = .ok false → Named (some f) (.ok (cs "<string>"))
  | true_ (f : Val) : f.truth = .ok true → Named (some f) f.text
  | bad (f : Val) (x : PyExc) : f.truth = .error x → Named (some f) (.error x)
/-- The first line and what comes after the message: the line with file and number if there is a number, else the file behind the message if there is one. -/
inductive Place (th : Theme) (e : SynErr) : Py (List T × T) → Prop
  | line (n name : T) : e.lineno = some n → Named e.filename (.ok name) →
      Place th e (.ok ([cs "  File " ++ th.filename ++ cs "\"" ++ name ++ cs "\"" ++ th.reset ++ cs ", line " ++ th.lineNo ++ n ++ th.reset ++ [10]], []))
  | lineBad (n : T) (x : PyExc) : e.lineno = some n → Named e.filename (.error x) → Place th e (.error x)
  | file (f : Val) (name : T) : e.lineno = none → e.filename = some f → f.text = .ok name → Place th e (.ok ([], cs " (" ++ name ++ cs ")"))
  | fileBad (f : Val) (x : PyExc) : e.lineno = none → e.filename = some f → f.text = .error x → Place th e (.error x)
  | nothing : e.lineno = none → e.filename = none → Place th e (.ok ([], []))
/-- The message: `<no detail available>` for one that is false; one whose truth raises TypeError is taken. -/
inductive Detail (m : Val) : Py T → Prop
  | true_ : m.truth = .ok true → Detail m m.text
  | false_ : m.truth = .ok false → Detail m (.ok (cs "<no detail available>"))
  | typeError (x : PyExc) : m.truth = .error x → x.className = "TypeError" → Detail m m.text
  | bad (x : PyExc) : m.truth = .error x → x.className ≠ "TypeError" → Detail m (.error x)
/-- The end: the last line, unless the message raises. -/
def final (th : Theme) (stype : T) (e : SynErr) (out : List T) (suffix : T) : Py T → Outcome
  | .ok m => (.ok (), e, out ++ [th.type ++ stype ++ th.reset ++ cs ": " ++ th.message ++ m ++ th.reset ++ suffix ++ [10]])
  | .error x => (.error x, e, out)
/-- An exception that `except Exception` does not take. -/
def Quits (x : PyExc) : Prop := x.className = "KeyboardInterrupt" ∨ x.className = "SystemExit" ∨ x.className = "GeneratorExit"
/-- All that the generator gives, the attributes it leaves, and the exception that ends it. The search for a keyword is made if the text is a str, and what it changes is what the
rest uses. -/
inductive Does (u : Uni) (th : Theme) (color : Bool) (typos : SynErr → Option PyExc × SynErr) (stype : T) (e : SynErr) (out : List T) : Outcome → Prop
  | place (x : PyExc) : Place th e (.error x) → Does u th color typos stype e out (.error x, e, out)
  | noText (l : List T) (sfx : T) (m : Py T) : Place th e (.ok (l, sfx)) → e.text = .other → Detail e.msg m → Does u th color typos stype e out (final th stype e (out ++ l) sfx m)
  | quits (l : List T) (sfx t : T) (x : PyExc) (e' : SynErr) : Place th e (.ok (l, sfx)) → e.text = .str t → typos e = (some x, e') → Quits x →
      Does u th color typos stype e out (.error x, e', out ++ l)
  | gone (l : List T) (sfx t : T) (x : Option PyExc) (e' : SynErr) : Place th e (.ok (l, sfx)) → e.text = .str t → typos e = (x, e') → (∀ y, x = some y → ¬Quits y) → e'.text = .other →
      Does u th color typos stype e out (.error (.named "AttributeError" "~text"), e', out ++ l)
  | text (l : List T) (sfx t t' : T) (x : Option PyExc) (e' : SynErr) (lines : List T) (m : Py T) : Place th e (.ok (l, sfx)) → e.text = .str t → typos e = (x, e') →
      (∀ y, x = some y → ¬Quits y) → e'.text = .str t' → Source u th color e' lines → Detail e'.msg m → Does u th color typos stype e out (final th stype e' (out ++ l ++ lines) sfx m)

theorem named_one {f : Option Val} {a b : Py T} (h : Named f a) (h' : Named f b) : a = b := by
  cases h <;> cases h' <;> simp_all
theorem place_one {th : Theme} {e : SynErr} {a b : Py (List T × T)} (h : Place th e a) (h' : Place th e b) : a = b := by
  cases h <;> cases h' <;> grind [named_one]
theorem detail_one {v : Val} {a b : Py T} (h : Detail v a) (h' : Detail v b) : a = b := by
  cases h <;> cases h' <;> simp_all
theorem does_one {u : Uni} {th : Theme} {color : Bool} {typos : SynErr → Option PyExc × SynErr} {stype : T} {e : SynErr} {out : List T} {a b : Outcome}
    (h : Does u th color typos stype e out a) (h' : Does u th color typos stype e out b) : a = b := by
  cases h <;> cases h' <;> grind [place_one, detail_one, source_one]

def SyntaxSpec (f : Uni → Theme → Bool → (SynErr → Option PyExc × SynErr) → T → Gen Unit) : Prop :=
  ∀ u th color typos stype e out R, Does u th color typos stype e out R ↔ R = f u th color typos stype (e, out)

theorem caretLines_run (u : Uni) (th : Theme) (color : Bool) (e : SynErr) (t : T) (o : Int) (out : List T) (h1 : e.text = .str t) (h2 : e.offset = .int o) :
    ∃ lines, caretLines u th color t (ends e t o) (e, out) = (.ok (), e, out ++ lines) ∧ Source u th color e lines := by
  have hm := ends_marks e t o
  generalize ends e t o = p at hm
  obtain ⟨a, b⟩ := p
  dsimp only at hm
  obtain ⟨w, hw⟩ := ltext_split t
  have hl : (rtext t).length = w.length + (ltext t).length := by rw [hw, List.length_append]
  unfold caretLines; dsimp only
  by_cases h : a - 1 - (((rtext t).length : Int) - (ltext t).length) ≥ 0
  · have hb : a < b := by
      cases hm with
      | mk stop _ _ c _ _ _ _ _ _ _ g8 g9 => by_cases g : a < c ∧ 0 ≤ c
                                             · rw [g8 g]; exact g.1
                                             · rw [g9 g]; omega
    have hs : ((rtext t).length : Int) - (ltext t).length = w.length := by omega
    rw [if_pos h]
    simp only [hs] at h ⊢
    generalize hL : ltext t = L at *
    have hn : b - 1 - w.length - (a - 1 - w.length) = b - a := by omega
    have hA : (a - 1 - (w.length : Int)).toNat ≤ (b - 1 - (w.length : Int)).toNat := by omega
    have hd : displayWidth u L (some (a - 1 - w.length)) = displayWidth u (L.take (a - 1 - (w.length : Int)).toNat) none := by
      unfold displayWidth before; dsimp only; rw [if_pos (by omega)]
    rw [hd, hn]
    generalize hx : (a - 1 - (w.length : Int)).toNat = A at *
    generalize hy : (b - 1 - (w.length : Int)).toNat = B at *
    have h3 : L.take A ++ (L.take B).drop A = L.take B := by
      have := List.take_append_drop A (L.take B)
      rwa [List.take_take, Nat.min_eq_left hA] at this
    have hc := Source.carets (u := u) (th := th) (color := color) (e := e) t o a b (L.take A) ((L.take B).drop A) (L.drop B) w.length
      (if (L.take B).drop A ≠ [] then displayWidth u ((L.take B).drop A) none else b - a) h1 h2 hm (by rw [hL, hw, List.take_left']; rfl) (by rw [hL]; omega) (by omega)
      (by rw [hL, h3, List.take_append_drop]) (by rw [hL, hx]) (by rw [h3, hL, hy]) (fun h => by rw [if_neg (fun h' => h' h)]) (fun h => by rw [if_pos h])
    refine ⟨_, ?_, hc⟩
    cases color <;> simp [give, bind_run, hL]
  · refine ⟨[line4 (ltext t)], by rw [if_neg h]; rfl, .early t o a b h1 h2 hm (by omega)⟩
theorem place_run (th : Theme) (e : SynErr) (out : List T) : ∃ r, Place th e r ∧ placeOf th e (e, out) = match r with | .ok (l, sfx) => (.ok sfx, e, out ++ l) | .error x => (.error x, e, out) := by
  unfold placeOf
  cases hl : e.lineno with
  | some n =>
    cases hf : e.filename with
    | none => exact ⟨_, .line n _ hl (hf ▸ .none), rfl⟩
    | some f =>
      dsimp only
      cases ht : f.truth with
      | error x => exact ⟨_, .lineBad n x hl (hf ▸ .bad f x ht), by simp [bind_run, py]⟩
      | ok b => cases b with
        | false => exact ⟨_, .line n (cs "<string>") hl (by rw [hf]; exact .false_ f ht), by simp [bind_run, py, give, pure_run]⟩
        | true => cases hx : f.text with
          | ok name => exact ⟨_, .line n name hl (hf ▸ hx ▸ .true_ f ht), by simp [bind_run, py, give, pure_run]⟩
          | error x => exact ⟨_, .lineBad n x hl (hf ▸ hx ▸ .true_ f ht), by simp [bind_run, py]⟩
  | none =>
    cases hf : e.filename with
    | none => exact ⟨_, .nothing hl hf, by simp [pure_run]⟩
    | some f => cases hx : f.text with
      | ok name => exact ⟨_, .file f name hl hf hx, by simp [bind_run, py, pure_run, hx]⟩
      | error x => exact ⟨_, .fileBad f x hl hf hx, by simp [bind_run, py, hx]⟩
theorem detail_run (m : Val) : Detail m (detailOf m) := by
  unfold detailOf
  cases h : m.truth with
  | ok b => cases b with
    | true => exact .true_ h
    | false => exact .false_ h
  | error x =>
    dsimp only
    split
    · next h' => exact .typeError x h h'
    · next h' => exact .bad x h h'
theorem final_run (th : Theme) (stype sfx : T) (e : SynErr) (out : List T) (m : Py T) :
    (do let m ← py m; give (th.type ++ stype ++ th.reset ++ cs ": " ++ th.message ++ m ++ th.reset ++ sfx ++ [10]) : Gen Unit) (e, out) = final th stype e out sfx m := by
  cases m <;> rfl
theorem syntax_does (u : Uni) (th : Theme) (color : Bool) (typos : SynErr → Option PyExc × SynErr) (stype : T) (e : SynErr) (out : List T) :
    Does u th color typos stype e out (formatSyntax u th color typos stype (e, out)) := by
  obtain ⟨r, hp, hr⟩ := place_run th e out
  have self : ∀ s : SynErr × List T, self_ s = (.ok s.1, s) := fun _ => rfl
  unfold formatSyntax
  simp only [bind_run, self, hr]
  cases r with
  | error x => exact .place x hp
  | ok p =>
    obtain ⟨l, sfx⟩ := p
    dsimp only
    unfold sourceOf
    cases ht : e.text with
    | other =>
      have := final_run th stype sfx e (out ++ l) (detailOf e.msg)
      simp only [bind_run] at this
      simp only [pure_run, this]
      exact .noText l sfx _ hp ht (detail_run _)
    | str t =>
      dsimp only
      simp only [bind_run, suppressed]
      rcases hy : typos e with ⟨x, e'⟩
      have rest : (∀ y, x = some y → ¬Quits y) → Does u th color typos stype e out (match shownOf u th color e' (e', out ++ l) with
          | (.error x, s) => (.error x, s)
          | (.ok _, s) => final th stype s.1 s.2 sfx (detailOf s.1.msg)) := fun hq => by
        unfold shownOf
        cases ht' : e'.text with
        | other => exact .gone l sfx t x e' hp ht hy hq ht'
        | str t' =>
          dsimp only
          cases ho : e'.offset with
          | none => exact .text l sfx t t' x e' _ _ hp ht hy hq ht' (.noOffset t' ht' ho) (detail_run _)
          | other =>
            have := Does.text (stype := stype) (out := out) l sfx t t' x e' _ _ hp ht hy hq ht' (.odd (u := u) (th := th) (color := color) t' ht' ho) (detail_run _)
            rw [List.append_nil] at this; exact this
          | int o =>
            obtain ⟨lines, h1, h2⟩ := caretLines_run u th color e' t' o (out ++ l) ht' ho
            dsimp only; rw [h1]
            exact .text l sfx t t' x e' _ _ hp ht hy hq ht' h2 (detail_run _)
      have fin := fun s : SynErr × List T => final_run th stype sfx s.1 s.2 (detailOf s.1.msg)
      simp only [bind_run] at fin
      simp only [fin]
      cases x with
      | none => simp only [self]; have r := rest (fun _ h => by cases h); revert r; rcases shownOf u th color e' (e', out ++ l) with ⟨_ | _, _⟩ <;> exact id
      | some x =>
        by_cases h : Quits x
        · unfold Quits at h; simp only [if_pos h]; exact .quits l sfx t x e' hp ht hy h
        · have h' := h; unfold Quits at h'; simp only [if_neg h', self]; have r := rest (fun y hy => by cases hy; exact h); revert r; rcases shownOf u th color e' (e', out ++ l) with ⟨_ | _, _⟩ <;> exact id
theorem syntaxSpec_proven : SyntaxSpec formatSyntax := fun u th color typos stype e out _ =>
  ⟨fun h => does_one h (syntax_does u th color typos stype e out), fun h => h ▸ syntax_does u th color typos stype e out⟩

/-! ### Wrong functions -/

theorem syntax_wrong {f : Uni → Theme → Bool → (SynErr → Option PyExc × SynErr) → T → Gen Unit} (u : Uni) (color : Bool) (typos : SynErr → Option PyExc × SynErr) (e : SynErr)
    (h : (f u ⟨[], [], [1], [], [], [2]⟩ color typos (cs "E") (e, [])).2.2 ≠ (formatSyntax u ⟨[], [], [1], [], [], [2]⟩ color typos (cs "E") (e, [])).2.2) : ¬SyntaxSpec f := fun hf =>
  h (congrArg (·.2.2) ((hf _ _ _ _ _ _ _ _).1 ((syntaxSpec_proven _ _ _ _ _ _ _ _).2 rfl)).symm)
def val (t : T) : Val := { truth := .ok !t.isEmpty, text := .ok t }
/-- `  xy一z` with the marks from 4 to 6: under `y一`. -/
def e0 : SynErr := { filename := some (val [102]), lineno := some [49], endLineno := some [49], text := .str [32, 32, 120, 121, 0x4e00, 122, 10], offset := .int 4, endOffset := .int 6, msg := val [109] }
def keep : SynErr → Option PyExc × SynErr := fun e => (none, e)
/-- One caret for each character; the white space at the start still counted; only one caret; the text given with its white space; a keyword found but not used; no last line; the carets not in
color. -/
theorem formatSyntax_wrong : ¬SyntaxSpec (fun u => formatSyntax { u with width := fun _ => "N" }) ∧
    ¬SyntaxSpec (fun u th c y st s => formatSyntax u th c y st ({ s.1 with offset := match s.1.offset with | .int n => .int (n + 1) | o => o }, s.2)) ∧
    ¬SyntaxSpec (fun u th c y st s => formatSyntax u th c y st ({ s.1 with endOffset := .none }, s.2)) ∧
    ¬SyntaxSpec (fun u th c y st s => formatSyntax u th c y st ({ s.1 with text := .other }, s.2)) ∧ ¬SyntaxSpec (fun u th c _ st => formatSyntax u th c keep st) ∧
    ¬SyntaxSpec (fun u th c y _ => formatSyntax u th c y []) ∧ ¬SyntaxSpec (fun u th _ => formatSyntax u th false) :=
  ⟨syntax_wrong u0 false keep e0 (by decide +kernel), syntax_wrong u0 false keep e0 (by decide +kernel), syntax_wrong u0 false keep e0 (by decide +kernel), syntax_wrong u0 false keep e0 (by decide +kernel),
    syntax_wrong u0 false (fun e => (none, { e with msg := val [110] })) e0 (by decide +kernel), syntax_wrong u0 false keep e0 (by decide +kernel), syntax_wrong u0 true keep e0 (by decide +kernel)⟩
end PyLean.TextLibs.Tb
