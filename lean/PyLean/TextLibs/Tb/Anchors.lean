import PyLean.TextLibs.Tb.Width
import PyLean.StrSearch.Model

/-!
`_extract_caret_anchors_from_line_segment`, Lib/traceback.py:859-1003, and `StackSummary._should_show_carets`, :759-790: which part of an expression gets the other carets, and
whether there are carets. What `ast.parse` gives is a parameter: a list of statements, of which only what the functions read is kept.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli PyLean.UnicodeObj

/-- `lineno`, `col_offset`, `end_lineno`, `end_col_offset` -/
structure Span where
  line : Int
  col : Int
  endLine : Int
  endCol : Int
/-- An expression statement by the kind of its expression, with the places of the parts that are used. -/
inductive ExprK
  | binop (left right : Span)
  | subscript (value : Span)
  /-- `named`: the function is a name. -/
  | call (func : Span) (named : Bool)
  | other
inductive Stmt
  | expr (e : ExprK) (at_ : Span)
  /-- `return e` with the place of `e` -/
  | ret (e : ExprK) (at_ : Span)
  /-- `targets = e`; for each target, whether it is a name -/
  | assign (targets : List Bool) (e : ExprK) (at_ : Span)
  | other
abbrev Parse := T → Py (List Stmt)
def isA (c : String) (e : PyExc) : Bool := e.className ∈ (if c = "SyntaxError" then ["SyntaxError", "IndentationError", "TabError"] else ["ImportError", "ModuleNotFoundError"])
/-- `l[i]` -/
def getI {α : Type} (l : List α) (i : Int) : Py α :=
  let j := if i < 0 then i + l.length else i
  if j < 0 then .error (.indexError "list index out of range") else match l[j.toNat]? with | some x => .ok x | none => .error (.indexError "list index out of range")
/-- `l[i:]` -/
def after {α : Type} (l : List α) (i : Int) : List α := l.drop (if i < 0 then l.length - (-i).toNat else i.toNat)
def lines (t : T) : List T := StrSearch.splitlines isLinebreak false t
def join (l : List T) : T := (l.intersperse [10]).flatten

/-! ### Bodies -/

/-- `next_valid_char`, :902-910 -/
def nextValid (ls : List T) : Nat → Int → Nat → Py (Int × Nat)
  | 0, _, _ => .error .modelFuel
  | n + 1, k, c =>
    if k < ls.length then do
      let l ← getI ls k
      if c ≥ l.length then nextValid ls n (k + 1) 0 else return (k, c)
    else .error (.assertionError "")
/-- `increment_until`, :925-935; `increment` and `nextline` are its calls of `next_valid_char`. -/
def incUntil (ls : List T) (stop : Nat → Bool) : Nat → Int → Nat → Py (Int × Nat)
  | 0, _, _ => .error .modelFuel
  | n + 1, k, c => do
    let l ← getI ls k
    match l[c]? with
    | none => .error (.indexError "string index out of range")
    | some ch =>
      if ch = 92 ∨ ch = 35 then let p ← nextValid ls (n + 1) (k + 1) 0; incUntil ls stop n p.1 p.2
      else if stop ch = false then let p ← nextValid ls (n + 1) k (c + 1); incUntil ls stop n p.1 p.2
      else return (k, c)
/-- More passes than there are characters and lines. -/
def enough (ls : List T) : Nat := (ls.map (·.length + 1)).sum + 2
/-- `normalize(lineno, offset)`, :898-900 -/
def normal (ls : List T) (k offset : Int) : Py Nat := do byteOffset (← getI ls k) (some offset)
/-- `setup_positions(expr)`, and that with `force_valid=False`, :937-946 -/
def setupPos (ls : List T) (e : Span) (force : Bool) : Py (Int × Nat) := do
  let c ← normal ls (e.endLine - 2) e.endCol
  if force = true then nextValid ls (enough ls) (e.endLine - 2) c else return (e.endLine - 2, c)
structure Anchors where
  leftLine : Int
  leftCol : Int
  rightLine : Int
  rightCol : Int
  deriving DecidableEq
/-- The branches for a subscript and for a call -/
def brackets (ls : List T) (inner whole : Span) (open_ : Nat) : Py (Option Anchors) := do
  let p ← setupPos ls inner true
  let p ← incUntil ls (· == open_) (enough ls) p.1 p.2
  let q ← setupPos ls whole false
  return some ⟨p.1, p.2, q.1, q.2⟩
/-- `_extract_caret_anchors_from_line_segment(segment)`, :859-1003; `primary_char` and `secondary_char` are always the defaults. -/
def extractAnchors (parse : Parse) (seg : T) : Py (Option Anchors) :=
  match parse (cs "(\n" ++ seg ++ cs "\n)") with
  | .error e => if isA "SyntaxError" e = true then .ok none else .error e
  | .ok [s] =>
    let ls := lines seg
    match s with
    | .expr (.binop l r) _ => do
      let p ← setupPos ls l true
      let p ← incUntil ls (fun c => !isSpace c && c != 41) (enough ls) p.1 p.2
      let right := p.2 + 1
      let line ← getI ls p.1
      if right < line.length then
        let apart ← if r.line - 2 > p.1 then pure true else do pure (decide (right < (← normal ls (r.line - 2) r.col)))
        let c := line.getD right 0
        if apart = true ∧ isSpace c = false ∧ c ≠ 92 ∧ c ≠ 35 then return some ⟨p.1, p.2, p.1, right + 1⟩ else return some ⟨p.1, p.2, p.1, right⟩
      else return some ⟨p.1, p.2, p.1, right⟩
    | .expr (.subscript v) w => brackets ls v w 91
    | .expr (.call f _) w => brackets ls f w 40
    | _ => .ok none
  | .ok _ => .ok none

/-- The `match` at :774-783: the place of the call of a `return f(...)` or `x = f(...)`. -/
def callOf : Stmt → Option Span
  | .ret (.call _ true) w => some w
  | .assign [true] (.call _ _) w => some w
  | _ => none
/-- `_should_show_carets(start_offset, end_offset, all_lines, anchors)`, :759-790 -/
def shouldShow (parse : Parse) (start stop : Int) (all : List T) (anchors : Option Anchors) : Py Bool :=
  let full (w : Span) : Bool := w.line = 1 ∧ w.endLine = all.length ∧ w.col = start ∧ w.endCol = stop
  let rest : Py Bool :=
    if anchors.isSome = true then .ok true
    else do
      let first ← getI all 0
      if (before first start).any (fun c => !isSpace c) = true then return true
      else return (after (← getI all (-1)) stop).any fun c => !isSpace c
  match parse (join all) with
  | .error e => if isA "SyntaxError" e = true ∨ isA "ImportError" e = true then rest else .error e
  | .ok [] => .ok false
  | .ok (s :: _) =>
    if (callOf s).any full = true then .ok false else rest

/-! ### Statements -/

/-- The first place in reading order, from column `c` of line `k` on, of a character for which `stop` holds; what follows a backslash or `#` in its line is not looked at. The list has
the lines from `k` on. -/
def firstIn (stop : Nat → Bool) : Nat → Nat → List T → Option (Nat × Nat)
  | _, _, [] => none
  | k, c, l :: r => match ((l.drop c).takeWhile fun x => x != 92 && x != 35).findIdx? stop with
    | some j => some (k, c + j)
    | none => firstIn stop (k + 1) 0 r
def firstFrom (stop : Nat → Bool) (ls : List T) (k c : Nat) : Option (Nat × Nat) := firstIn stop k c (ls.drop k)

theorem getI_nat {α : Type} (l : List α) (k : Nat) (h : k < l.length) : getI l k = .ok l[k] := by
  unfold getI
  have : ¬ ((k : Int) < 0) := by omega
  simp [this, h]
/-- What is left from the place `(k, c)` on. -/
def rest_ (ls : List T) (k c : Nat) : Nat := ((ls.getD k []).drop c).length + ((ls.drop (k + 1)).map (·.length + 1)).sum
theorem sum_len : ∀ l : List T, l.length ≤ (l.map (·.length + 1)).sum
  | [] => Nat.le_refl 0
  | x :: r => by have := sum_len r; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
theorem rest_next (ls : List T) (k c : Nat) (h : k < ls.length) : rest_ ls (k + 1) 0 < rest_ ls k c + 1 ∧ (rest_ ls (k + 1) 0 < rest_ ls k c ∨ rest_ ls (k + 1) 0 = 0) := by
  unfold rest_
  by_cases h1 : k + 1 < ls.length
  · have e : ls.drop (k + 1) = ls[k + 1] :: ls.drop (k + 1 + 1) := List.drop_eq_getElem_cons h1
    have g : ls.getD (k + 1) [] = ls[k + 1] := by simp [List.getD, h1]
    rw [e, g]; simp only [List.map_cons, List.sum_cons, List.drop_zero]; omega
  · have e1 : ls.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
    have e2 : ls.drop (k + 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [e1, e2]; simp [List.getD, h1]
theorem first_skip (stop : Nat → Bool) (ls : List T) (k c : Nat) (h : k < ls.length) (hc : ls[k].length ≤ c) : firstFrom stop ls k c = firstFrom stop ls (k + 1) 0 := by
  unfold firstFrom
  rw [List.drop_eq_getElem_cons h]
  simp [firstIn, List.drop_eq_nil_of_le hc]
theorem nextValid_spec (stop : Nat → Bool) (ls : List T) : ∀ (n k c : Nat), 0 < n → ls.length < n + k →
    (nextValid ls n k c = .error (.assertionError "") ∧ firstFrom stop ls k c = none) ∨
    ∃ k' c' : Nat, nextValid ls n k c = .ok ((k' : Int), c') ∧ (∃ h : k' < ls.length, c' < ls[k'].length) ∧ firstFrom stop ls k' c' = firstFrom stop ls k c ∧ rest_ ls k' c' ≤ rest_ ls k c
  | 0, _, _, h0, _ => absurd h0 (Nat.lt_irrefl 0)
  | n + 1, k, c, _, h => by
    by_cases hk : k < ls.length
    · have hk' : ((k : Int) < ls.length) := by omega
      by_cases hc : c ≥ ls[k].length
      · have e : nextValid ls (n + 1) k c = nextValid ls n ((k + 1 : Nat) : Int) 0 := by
          simp only [nextValid, hk', if_true, getI_nat ls k hk, bind, Except.bind, hc, Int.natCast_add, Int.natCast_one]
        rw [e, first_skip stop ls k c hk hc]
        rcases nextValid_spec stop ls n (k + 1) 0 (by omega) (by omega) with h1 | ⟨k', c', h1, h2, h3, h4⟩
        · exact .inl h1
        · refine .inr ⟨k', c', h1, h2, h3, ?_⟩
          have := (rest_next ls k c hk).1
          omega
      · refine .inr ⟨k, c, ?_, ⟨hk, by omega⟩, rfl, Nat.le_refl _⟩
        simp only [nextValid, hk', if_true, getI_nat ls k hk, bind, Except.bind, hc, if_false, pure, Except.pure]
    · have hk' : ¬ ((k : Int) < ls.length) := by omega
      refine .inl ⟨by simp only [nextValid, hk', if_false], ?_⟩
      unfold firstFrom; rw [List.drop_eq_nil_of_le (by omega)]; rfl
def found (r : Option (Nat × Nat)) : Py (Int × Nat) := match r with | some (k, c) => .ok ((k : Int), c) | none => .error (.assertionError "")
theorem incUntil_spec (stop : Nat → Bool) (ls : List T) : ∀ (n k c : Nat) (h : k < ls.length), c < ls[k].length → rest_ ls k c < n → incUntil ls stop n k c = found (firstFrom stop ls k c)
  | 0, _, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, k, c, h, hc, hn => by
    have hl : ls.length ≤ k + rest_ ls k c := by
      have := sum_len (ls.drop (k + 1))
      have g : ls.getD k [] = ls[k] := by simp [List.getD, h]
      unfold rest_; rw [g]; simp only [List.length_drop] at this ⊢; omega
    have hd : ls[k].drop c = ls[k][c] :: ls[k].drop (c + 1) := List.drop_eq_getElem_cons hc
    have hr : rest_ ls k (c + 1) + 1 = rest_ ls k c := by unfold rest_; simp [List.getD, h]; omega
    have hf : firstFrom stop ls k c = if ls[k][c] = 92 ∨ ls[k][c] = 35 then firstFrom stop ls (k + 1) 0 else if stop ls[k][c] = true then some (k, c) else firstFrom stop ls k (c + 1) := by
      unfold firstFrom
      rw [List.drop_eq_getElem_cons h]
      simp only [firstIn]; rw [hd]
      by_cases h1 : ls[k][c] = 92 ∨ ls[k][c] = 35
      · have : (ls[k][c] != 92 && ls[k][c] != 35) = false := by rcases h1 with h1 | h1 <;> simp [h1]
        rw [if_pos h1, List.takeWhile_cons, this]; rfl
      · have : (ls[k][c] != 92 && ls[k][c] != 35) = true := by simpa [not_or] using h1
        rw [if_neg h1, List.takeWhile_cons, this]
        simp only [if_true, List.findIdx?_cons]
        by_cases h2 : stop ls[k][c] = true
        · simp [h2]
        · simp only [h2, Bool.false_eq_true, if_false]
          cases List.findIdx? stop _ <;> simp <;> omega
    have step : ∀ (k' c' : Nat), ls.length < n + 1 + k' → rest_ ls k' c' < n → (nextValid ls (n + 1) k' c' >>= fun p => incUntil ls stop n p.1 p.2) = found (firstFrom stop ls k' c') := by
      intro k' c' h1 h2
      rcases nextValid_spec stop ls (n + 1) k' c' (by omega) h1 with ⟨e, e'⟩ | ⟨a, b, e, ⟨ha, hb⟩, e', hle⟩
      · rw [e, e']; rfl
      · rw [e, ← e']; exact incUntil_spec stop ls n a b ha hb (by omega)
    have hn1 := rest_next ls k c h
    unfold incUntil
    simp only [getI_nat ls k h, bind, Except.bind, List.getElem?_eq_getElem hc]
    rw [hf]
    by_cases h1 : ls[k][c] = 92 ∨ ls[k][c] = 35
    · simp only [h1, if_true]
      have := step (k + 1) 0 (by omega) (by omega)
      simpa only [bind, Except.bind, Int.natCast_add, Int.natCast_one] using this
    · simp only [h1, if_false]
      by_cases h2 : stop ls[k][c] = true
      · simp [h2, found, pure, Except.pure]
      · simp only [h2, Bool.false_eq_true, if_false, if_true]
        exact step k (c + 1) (by omega) (by omega)

theorem enough_ok (ls : List T) (k c : Nat) (h : k < ls.length) : ls.length < enough ls + k ∧ rest_ ls k c < enough ls := by
  have h1 := sum_len ls
  have h2 : (ls.map (·.length + 1)).sum = ((ls.take k).map (·.length + 1)).sum + (ls[k].length + 1 + ((ls.drop (k + 1)).map (·.length + 1)).sum) := by
    conv => lhs; rw [← List.take_append_drop k ls, List.drop_eq_getElem_cons h]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  have g : ls.getD k [] = ls[k] := by simp [List.getD, h]
  unfold enough rest_; rw [g]; simp only [List.length_drop]; omega
/-- From the end of a part on, the first place of a character for which `stop` holds. -/
def endFind (stop : Nat → Bool) (ls : List T) (e : Span) : Py (Int × Nat) := do
  let c ← normal ls (e.endLine - 2) e.endCol
  found (firstFrom stop ls (e.endLine - 2).toNat c)
theorem endFind_eq (stop : Nat → Bool) (ls : List T) (e : Span) (he : 2 ≤ e.endLine) :
    (setupPos ls e true >>= fun p => incUntil ls stop (enough ls) p.1 p.2) = endFind stop ls e := by
  unfold setupPos endFind
  obtain ⟨k, hk⟩ : ∃ k : Nat, e.endLine - 2 = k := ⟨(e.endLine - 2).toNat, by omega⟩
  rw [hk]
  cases hn : normal ls (k : Int) e.endCol with
  | error x => rfl
  | ok c =>
    have h : k < ls.length := by
      refine Classical.byContradiction fun h => ?_
      have : ls[k]? = none := List.getElem?_eq_none (by omega)
      have h0 : ¬ ((k : Int) < 0) := by omega
      simp [normal, getI, h0, this, bind, Except.bind] at hn
    simp only [bind, Except.bind, if_true, Int.toNat_natCast]
    rcases nextValid_spec stop ls (enough ls) k c (by unfold enough; omega) (enough_ok ls k c h).1 with ⟨e1, e2⟩ | ⟨a, b, e1, ⟨ha, hb⟩, e2, _⟩
    · rw [e1, e2]; rfl
    · rw [e1, ← e2]; exact incUntil_spec stop ls _ a b ha hb (enough_ok ls a b ha).2

/-- The anchors: for a binary operator, the first character after the left operand that is no space and no `)`, outside comments and backslashes, and the next one too if it is in
the same line, before the right operand, and no space, backslash or `#`; for a subscript or call, from the bracket that opens it to the end of the expression. Lines count from 0, columns
are characters. Nothing for other source; an exception of `ast.parse` that is no SyntaxError goes out. -/
def AnchorSpec (parse : Parse) (seg : T) (r : Py (Option Anchors)) : Prop :=
  let ls := lines seg
  let pair (inner whole : Span) (open_ : Nat) : Py (Option Anchors) := do
    let p ← endFind (· == open_) ls inner
    return some ⟨p.1, p.2, whole.endLine - 2, ← normal ls (whole.endLine - 2) whole.endCol⟩
  match parse (cs "(\n" ++ seg ++ cs "\n)") with
  | .error e => r = if isA "SyntaxError" e = true then .ok none else .error e
  | .ok [.expr (.binop l r') _] => r = do
      let p ← endFind (fun c => !isSpace c && c != 41) ls l
      let line ← getI ls p.1
      let two ← if p.2 + 1 < line.length then (do
          let near ← if r'.line - 2 > p.1 then pure true else do pure (decide (p.2 + 1 < (← normal ls (r'.line - 2) r'.col)))
          pure (near && (!isSpace (line.getD (p.2 + 1) 0) && (line.getD (p.2 + 1) 0 != 92 && line.getD (p.2 + 1) 0 != 35)))) else pure false
      return some ⟨p.1, p.2, p.1, p.2 + if two = true then 2 else 1⟩
  | .ok [.expr (.subscript v) w] => r = pair v w 91
  | .ok [.expr (.call f _) w] => r = pair f w 40
  | .ok _ => r = .ok none
/-- The line numbers of `ast` are at least 2 here, since the segment begins in the second line of what is parsed. -/
def Placed (parse : Parse) : Prop := ∀ t l, parse t = .ok l → ∀ s ∈ l, match s with
  | .expr (.binop l _) _ => 2 ≤ l.endLine | .expr (.subscript v) _ => 2 ≤ v.endLine | .expr (.call f _) _ => 2 ≤ f.endLine | _ => True
def AnchorsExact : Prop := ∀ parse seg, Placed parse → ∀ r, AnchorSpec parse seg r ↔ r = extractAnchors parse seg
theorem anchors_proven : AnchorsExact := by
  intro parse seg hp r
  unfold AnchorSpec extractAnchors
  have hq := hp (cs "(\n" ++ seg ++ cs "\n)")
  have pull : ∀ {α β γ : Type} (x : Py α) (f : α → Py β) (g : β → Py γ), (x >>= fun a => f a >>= g) = ((x >>= f) >>= g) := fun x f g => by cases x <;> rfl
  have hb : ∀ v w o, 2 ≤ v.endLine → brackets (lines seg) v w o = (endFind (· == o) (lines seg) v >>= fun p => normal (lines seg) (w.endLine - 2) w.endCol >>= fun q =>
      pure (some ⟨p.1, p.2, w.endLine - 2, q⟩)) := fun v w o h => by
    unfold brackets
    rw [pull, endFind_eq _ _ _ h]
    cases endFind (· == o) (lines seg) v with
    | error x => rfl
    | ok p => simp only [setupPos, bind, Except.bind]; cases normal (lines seg) (w.endLine - 2) w.endCol <;> rfl
  cases h : parse (cs "(\n" ++ seg ++ cs "\n)") with
  | error e => exact Iff.rfl
  | ok l =>
    have hq := hq l h
    match l, hq with
    | [], _ => exact Iff.rfl
    | s :: _ :: _, _ => rcases s with ⟨_ | _ | _ | _, _⟩ | _ | _ | _ <;> exact Iff.rfl
    | [.ret _ _], _ => exact Iff.rfl
    | [.assign _ _ _], _ => exact Iff.rfl
    | [.other], _ => exact Iff.rfl
    | [.expr .other _], _ => exact Iff.rfl
    | [.expr (.subscript v) w], hq => simp only [hb v w 91 (hq _ List.mem_cons_self)]
    | [.expr (.call f _) w], hq => simp only [hb f w 40 (hq _ List.mem_cons_self)]
    | [.expr (.binop a b) w], hq =>
      have := endFind_eq (fun c => !isSpace c && c != 41) (lines seg) a (hq _ List.mem_cons_self)
      refine iff_of_eq (congrArg (r = ·) ?_)
      dsimp only
      rw [pull, this]
      cases endFind (fun c => !isSpace c && c != 41) (lines seg) a with
      | error x => rfl
      | ok p =>
        simp only [bind, Except.bind]
        cases getI (lines seg) p.1 with
        | error x => rfl
        | ok line =>
          dsimp only
          generalize line.getD (p.2 + 1) 0 = ch
          by_cases h1 : p.2 + 1 < line.length
          · simp only [h1, if_true]
            by_cases h2 : b.line - 2 > p.1
            · simp only [h2, if_true, pure, Except.pure, true_and, Bool.true_and]
              cases isSpace ch <;> by_cases h3 : ch = 92 <;> by_cases h4 : ch = 35 <;> simp [h3, h4, Int.add_assoc]
            · simp only [h2, if_false, pure, Except.pure]
              cases normal (lines seg) (b.line - 2) b.col with
              | error x => rfl
              | ok m =>
                dsimp only
                by_cases h5 : p.2 + 1 < m <;> cases isSpace ch <;> by_cases h3 : ch = 92 <;> by_cases h4 : ch = 35 <;> simp [h3, h4, h5, Int.add_assoc]
          · simp [h1, pure, Except.pure]

/-- Whether the source is a `return f(...)` or `x = f(...)` with a name for `f` or `x`, whose call is all that the offsets span. -/
def WholeCall (l : List Stmt) (start stop : Int) (n : Nat) : Prop := ∃ s r w e, l = s :: r ∧ (s = .ret e w ∧ (∃ f, e = .call f true) ∨ s = .assign [true] e w ∧ ∃ f b, e = .call f b) ∧
  w = ⟨1, start, n, stop⟩
/-- No carets if the source has no statement or is such a call. Otherwise, also if it does not parse, there are carets exactly if there are anchors or something but white space stands
before the start in the first line or after the end in the last. -/
def ShowSpec (parse : Parse) (start stop : Int) (all : List T) (anchors : Option Anchors) (r : Py Bool) : Prop :=
  let more : Prop := anchors.isSome = true ∨ (∃ c ∈ before (all.headD []) start, isSpace c = false) ∨ ∃ c ∈ after (all.getLastD []) stop, isSpace c = false
  match parse (join all) with
  | .error e => if isA "SyntaxError" e = true ∨ isA "ImportError" e = true then ∃ b, r = .ok b ∧ (b = true ↔ more) else r = .error e
  | .ok l => ∃ b, r = .ok b ∧ (b = true ↔ l ≠ [] ∧ ¬WholeCall l start stop all.length ∧ more)
def ShowExact : Prop := ∀ parse start stop all anchors, all ≠ [] → ∀ r, ShowSpec parse start stop all anchors r ↔ r = shouldShow parse start stop all anchors
theorem call_whole (s : Stmt) (l : List Stmt) (start stop : Int) (n : Nat) :
    (callOf s).any (fun w => decide (w.line = 1 ∧ w.endLine = (n : Int) ∧ w.col = start ∧ w.endCol = stop)) = true ↔ WholeCall (s :: l) start stop n := by
  constructor
  · intro h
    unfold callOf at h
    split at h
    · rename_i f w; simp only [Option.any_some, decide_eq_true_eq] at h
      exact ⟨_, l, w, _, rfl, .inl ⟨rfl, f, rfl⟩, by cases w; simp_all⟩
    · rename_i f b w; simp only [Option.any_some, decide_eq_true_eq] at h
      exact ⟨_, l, w, _, rfl, .inr ⟨rfl, f, b, rfl⟩, by cases w; simp_all⟩
    · cases h
  · rintro ⟨s', r', w, e, h1, h2, rfl⟩
    cases h1
    rcases h2 with ⟨rfl, f, rfl⟩ | ⟨rfl, f, b, rfl⟩ <;> simp [callOf]
theorem show_proven : ShowExact := by
  intro parse start stop all anchors hne r
  have h0 : getI all 0 = .ok (all.headD []) := by
    obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hne; rfl
  have h1 : getI all (-1) = .ok (all.getLastD []) := by
    have hl : 0 < all.length := List.length_pos_iff.2 hne
    have e1 : ¬ (-1 + (all.length : Int) < 0) := by omega
    have e2 : (-1 + (all.length : Int)).toNat = all.length - 1 := by omega
    have e3 : (-1 : Int) < 0 := by omega
    unfold getI
    simp only [e3, if_true, e1, if_false, e2]
    rw [List.getElem?_eq_getElem (by omega), List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rfl
  let more : Prop := anchors.isSome = true ∨ (∃ c ∈ before (all.headD []) start, isSpace c = false) ∨ ∃ c ∈ after (all.getLastD []) stop, isSpace c = false
  have hr : ∃ b, (if anchors.isSome = true then .ok true
    else do
      let first ← getI all 0
      if (before first start).any (fun c => !isSpace c) = true then return true
      else return (after (← getI all (-1)) stop).any fun c => !isSpace c : Py Bool) = .ok b ∧ (b = true ↔ more) := by
    simp only [h0, h1, bind, Except.bind, pure, Except.pure]
    by_cases ha : anchors.isSome = true
    · exact ⟨true, by simp [ha], by simp [more, ha]⟩
    · by_cases hb : (before (all.headD []) start).any (fun c => !isSpace c) = true
      · refine ⟨true, by simp only [ha, hb, if_false, if_true, Bool.false_eq_true], ?_⟩
        simp only [List.any_eq_true, Bool.not_eq_true'] at hb
        exact ⟨fun _ => .inr (.inl hb), fun _ => rfl⟩
      · refine ⟨_, by simp only [ha, hb, if_false, Bool.false_eq_true]; rfl, ?_⟩
        simp only [List.any_eq_true, Bool.not_eq_true'] at hb ⊢
        simp only [more, ha, hb, false_or, Bool.false_eq_true]
  obtain ⟨b, hb, hm⟩ := hr
  have uniq : ∀ {p : Prop} {b : Bool}, (b = true ↔ p) → ((∃ b', r = .ok b' ∧ (b' = true ↔ p)) ↔ r = .ok b) := fun {p b} h =>
    ⟨fun ⟨b', h1, h2⟩ => by rw [h1]; exact congrArg _ (Bool.eq_iff_iff.2 (h2.trans h.symm)), fun h' => ⟨b, h', h⟩⟩
  unfold ShowSpec shouldShow
  dsimp only
  rw [hb]
  cases parse (join all) with
  | error e =>
    dsimp only; split
    · exact uniq hm
    · exact Iff.rfl
  | ok l => cases l with
    | nil => exact uniq (b := false) (by simp)
    | cons s l =>
      dsimp only
      rw [← call_whole s l start stop all.length]
      by_cases hw : (callOf s).any (fun w => decide (w.line = 1 ∧ w.endLine = (all.length : Int) ∧ w.col = start ∧ w.endCol = stop)) = true
      · rw [if_pos hw]; exact uniq (b := false) ⟨(fun h => by cases h), fun h => absurd hw h.2.1⟩
      · rw [if_neg hw]; exact uniq (hm.trans ⟨fun h => ⟨by simp, hw, h⟩, fun h => h.2.2⟩)

/-! ### Other functions -/

def sp (a b c d : Int) : Span := ⟨a, b, c, d⟩
/-- `a+b`, `a # +`, newline, `* b`, and `f(x)` -/
def pB : Parse := fun _ => .ok [.expr (.binop (sp 2 0 2 1) (sp 2 3 2 4)) (sp 2 0 2 4)]
def pC : Parse := fun _ => .ok [.expr (.binop (sp 2 0 2 1) (sp 3 2 3 3)) (sp 2 0 3 3)]
def pF : Parse := fun _ => .ok [.expr (.call (sp 2 0 2 1) true) (sp 2 0 2 4)]
/-- Never anchors; one character always; comments not left out; to the bracket only. -/
theorem anchors_wrong : ¬(∀ p s, AnchorSpec p s (.ok none)) ∧ ¬(∀ p s, AnchorSpec p s ((extractAnchors p s).map (Option.map fun a => { a with rightCol := a.leftCol + 1 }))) ∧
    ¬(∀ p s, AnchorSpec p s (.ok (some ⟨0, 4, 0, 5⟩))) ∧ ¬(∀ p s, AnchorSpec p s ((extractAnchors p s).map (Option.map fun a => { a with rightCol := a.rightCol - 1 }))) := by
  have key : ∀ p s, Placed p → ∀ r, r ≠ extractAnchors p s → ¬AnchorSpec p s r := fun p s hp r hr h => hr ((anchors_proven p s hp r).1 h)
  have hB : Placed pB := fun t l h s hs => by cases h; cases hs with | head => exact by decide | tail _ h => cases h
  have hC : Placed pC := fun t l h s hs => by cases h; cases hs with | head => exact by decide | tail _ h => cases h
  have hF : Placed pF := fun t l h s hs => by cases h; cases hs with | head => exact by decide | tail _ h => cases h
  exact ⟨fun h => key pB (cs "a**b") hB _ (by decide +kernel) (h _ _), fun h => key pB (cs "a**b") hB _ (by decide +kernel) (h _ _),
    fun h => key pC (cs "a # +\n* b") hC _ (by decide +kernel) (h _ _), fun h => key pF (cs "f(x)") hF _ (by decide +kernel) (h _ _)⟩
def pR : Parse := fun _ => .ok [.ret (.call (sp 1 7 1 8) true) (sp 1 7 1 11)]
/-- Always; only if there are anchors; also for a whole call. -/
theorem show_wrong : ¬(∀ p a b l n, l ≠ [] → ShowSpec p a b l n (.ok true)) ∧ ¬(∀ p a b l n, l ≠ [] → ShowSpec p a b l n (.ok n.isSome)) ∧
    ¬(∀ p a b l n, l ≠ [] → ShowSpec p a b l n (shouldShow (fun _ => .ok [.other]) a b l n)) := by
  have key : ∀ p a b l n, l ≠ [] → ∀ r, r ≠ shouldShow p a b l n → ¬ShowSpec p a b l n r := fun p a b l n hl r hr h => hr ((show_proven p a b l n hl r).1 h)
  exact ⟨fun h => key pR 7 11 [cs "return f(x)"] none (by decide) _ (by decide +kernel) (h _ _ _ _ _ (by decide)),
    fun h => key pB 2 3 [cs "a**b"] none (by decide) _ (by decide +kernel) (h _ _ _ _ _ (by decide)),
    fun h => key pR 7 11 [cs "return f(x)"] none (by decide) _ (by decide +kernel) (h _ _ _ _ _ (by decide))⟩
end PyLean.TextLibs.Tb
