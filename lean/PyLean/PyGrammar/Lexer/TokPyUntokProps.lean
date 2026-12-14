import PyLean.PyGrammar.Lexer.TokPyUntok
import PyLean.PyGrammar.Lexer.TokPyProps

/-!
Whole-body properties of `Untokenizer` and `untokenize`, `Lib/tokenize.py:166-345`, over every
input in the scope of `TokPyUntok`.
-/

namespace PyLean.PyGrammar.Lexer.TokPy

open PyLean PyLean.PyGrammar

/-! ## `escape_brackets`, `Lib/tokenize.py:203-224` -/

/-- After the input `r` (newest character first), a `{` opens a named escape `\N{`: the last
character is `N` and the run of backslashes just before it has odd length. -/
def namedOpen : List Nat → Bool
  | 78 :: q => (q.takeWhile (· == 92)).length % 2 == 1
  | _ => false

/-- After the input `r` (newest first), looking back: a `\N{` opener is met before any `}`. -/
def inNamed : List Nat → Bool
  | [] => false
  | 125 :: _ => false
  | 123 :: r => namedOpen r || inNamed r
  | _ :: r => inNamed r

/-- What the character `c` becomes after the input `r` (newest first): a `{` is doubled unless
it opens `\N{`; a `}` is doubled unless it closes one; anything else is kept. -/
def escPiece (r : List Nat) (c : Nat) : List Nat :=
  if c = 123 then (if namedOpen r then [123] else [123, 123])
  else if c = 125 then (if inNamed r then [125] else [125, 125])
  else [c]

/-- The declarative result: each character in turn, by the input before it. -/
def escSpec : List Nat → List Nat → List Nat
  | _, [] => []
  | r, c :: rest => escPiece r c ++ escSpec (c :: r) rest

/-- `escape_brackets(token)`, `Lib/tokenize.py:203-224`, for every `str`: every `{` and `}` is
doubled, except the braces of a named escape `\N{...}`: a `{` right after an `N` that follows an
odd run of backslashes stays single, and so does the first `}` after it. The source decides this
on the characters it has already written (doubled braces included); the statement decides it on
the input, so the two readings agree. -/
def EscapeBracketsSpec : Prop :=
  ∀ token : List Nat, escapeBrackets token [] false = escSpec [] token

/-- The reversed output for the reversed input `r`. -/
def escOutRev : List Nat → List Nat
  | [] => []
  | c :: r => (escPiece r c).reverse ++ escOutRev r

theorem escPiece_rev_head (r : List Nat) (c : Nat) :
    ∃ t, (escPiece r c).reverse = (if c = 123 then 123 else if c = 125 then 125 else c) :: t := by
  unfold escPiece
  by_cases h1 : c = 123
  · subst h1; by_cases h : namedOpen r = true <;> simp [h]
  · by_cases h2 : c = 125
    · subst h2; by_cases h : inNamed r = true <;> simp [h]
    · simp [h1, h2]

theorem escOutRev_takeWhile (r : List Nat) :
    ((escOutRev r).takeWhile (· == 92)).length = (r.takeWhile (· == 92)).length := by
  induction r with
  | nil => rfl
  | cons c r ih =>
    obtain ⟨t, ht⟩ := escPiece_rev_head r c
    show (List.takeWhile _ ((escPiece r c).reverse ++ escOutRev r)).length = _
    rw [ht]
    by_cases h : c = 92
    · subst h
      have : (escPiece r 92).reverse = [92] := by simp [escPiece]
      rw [ht] at this
      obtain ⟨_, rfl⟩ := List.cons.inj this
      simp [List.takeWhile_cons, ih]
    · have hne : (if c = 123 then 123 else if c = 125 then 125 else c) ≠ 92 := by
        by_cases h1 : c = 123 <;> by_cases h2 : c = 125 <;> simp [h1, h2] <;> omega
      generalize (if c = 123 then 123 else if c = 125 then 125 else c) = x at hne
      simp [List.takeWhile_cons, h, hne]

theorem escOutRev_head (r : List Nat) : (escOutRev r).head? = some 78 ↔ r.head? = some 78 := by
  cases r with
  | nil => simp [escOutRev]
  | cons c r =>
    obtain ⟨t, ht⟩ := escPiece_rev_head r c
    show ((escPiece r c).reverse ++ escOutRev r).head? = _ ↔ _
    rw [ht]
    simp only [List.cons_append, List.head?_cons, Option.some.injEq]
    by_cases h1 : c = 123 <;> by_cases h2 : c = 125 <;> simp [h1, h2]

theorem escapeBrackets_inv (rest : List Nat) :
    ∀ r consume, consume = inNamed r →
      escapeBrackets rest (escOutRev r) consume = (escOutRev r).reverse ++ escSpec r rest := by
  induction rest with
  | nil => intro r consume _; simp [escapeBrackets, escSpec]
  | cons c rest ih =>
    intro r consume hc
    by_cases h5 : c = 125
    · subst h5
      have e1 : escapeBrackets (125 :: rest) (escOutRev r) consume =
          escapeBrackets rest (125 :: (if consume then escOutRev r else 125 :: escOutRev r)) false := by
        cases consume <;> simp [escapeBrackets]
      have e2 : 125 :: (if consume then escOutRev r else 125 :: escOutRev r) = escOutRev (125 :: r) := by
        subst hc; cases h : inNamed r <;> simp [escOutRev, escPiece, h]
      rw [e1, e2, ih (125 :: r) false rfl]
      simp [escSpec, escOutRev]
    · by_cases h3 : c = 123
      · subst h3
        have hcond : ((((escOutRev r).drop 1).takeWhile (· == 92)).length % 2 == 0 ||
            (escOutRev r).head? != some 78) = !namedOpen r := by
          cases r with
          | nil => simp [escOutRev, namedOpen]
          | cons d q =>
            by_cases hd : d = 78
            · subst hd
              have : escOutRev (78 :: q) = 78 :: escOutRev q := by simp [escOutRev, escPiece]
              rw [this]
              simp only [List.drop_succ_cons, List.drop_zero, List.head?_cons, bne_self_eq_false,
                Bool.or_false, namedOpen, escOutRev_takeWhile]
              generalize (q.takeWhile (· == 92)).length = m
              rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
            · have : ¬ (escOutRev (d :: q)).head? = some 78 := by
                rw [escOutRev_head]; simpa using hd
              have hn : namedOpen (d :: q) = false := by
                unfold namedOpen; split
                · simp_all
                · rfl
              simp [this, hn]
        have e1 : escapeBrackets (123 :: rest) (escOutRev r) consume =
            if ((((escOutRev r).drop 1).takeWhile (· == 92)).length % 2 == 0 ||
                (escOutRev r).head? != some 78) = true then
              escapeBrackets rest (123 :: 123 :: escOutRev r) consume
            else escapeBrackets rest (123 :: escOutRev r) true := by
          simp [escapeBrackets]
        rw [e1, hcond]
        cases hn : namedOpen r with
        | false =>
          have e2 : 123 :: 123 :: escOutRev r = escOutRev (123 :: r) := by
            simp [escOutRev, escPiece, hn]
          simp only [Bool.not_false, if_true]
          rw [e2, ih (123 :: r) consume (by simp [inNamed, hn, hc])]
          simp [escSpec, escOutRev, escPiece, hn]
        | true =>
          have e2 : 123 :: escOutRev r = escOutRev (123 :: r) := by
            simp [escOutRev, escPiece, hn]
          simp only [Bool.not_true]
          rw [e2, ih (123 :: r) true (by simp [inNamed, hn])]
          simp [escSpec, escOutRev, escPiece, hn]
      · have e1 : escapeBrackets (c :: rest) (escOutRev r) consume =
            escapeBrackets rest (c :: escOutRev r) consume := by
          simp [escapeBrackets, h5, h3]
        have e2 : c :: escOutRev r = escOutRev (c :: r) := by simp [escOutRev, escPiece, h5, h3]
        have hi : inNamed (c :: r) = inNamed r := by
          conv => lhs; unfold inNamed
          split <;> simp_all
        rw [e1, e2, ih (c :: r) consume (by rw [hi]; exact hc)]
        simp [escSpec, escOutRev, escPiece, h5, h3]

theorem escapeBracketsSpec_proven : EscapeBracketsSpec := by
  intro token
  have := escapeBrackets_inv token [] false rfl
  simpa [escOutRev] using this

/-! ## `add_backslash_continuation` and `add_whitespace`, `Lib/tokenize.py:176-201` -/

/-- `str.isspace` of one character (`isSpaceCp`), and the characters `rstrip('\\\r\n')` removes. -/
def bsCrLf (c : Nat) : Bool := c == 92 || c == 13 || c == 10

/-- `add_backslash_continuation(start)` and `add_whitespace(start)`, `Lib/tokenize.py:176-201`,
for every object state and every `(row, col)` of `int`s. With `prev_line = q ++ t` where `t` is the
trailing run of `\`, `\r` and `\n` (what `rstrip('\\\r\n')` removes) and `q = u ++ w` where `w`
is the trailing whitespace (`str.isspace`) of `q`, and `nl` the line end of `prev_line` (`\r\n`
if it ends with one, else `\n`):
* `add_backslash_continuation` does nothing on the same row; otherwise it appends `w` reversed
  (the source joins `reversed(line)`) followed by `row - prev_row` copies of `\` plus `nl` (none
  when the offset is negative), and sets `prev_col` to 0;
* `add_whitespace` raises `ValueError("start (row,col) precedes previous end (prev_row,prev_col)")`
  when `start` is before the previous end, and otherwise appends `col - prev_col` spaces when that
  is not 0, after the continuation (so counted from column 0 on a later row; a negative offset
  appends an empty string). -/
def AddWhitespaceSpec : Prop :=
  ∀ (s : UState) (row col : Int),
    (row = s.prevRow → addBackslash s row = s) ∧
    (∀ q t u w nl, row ≠ s.prevRow → s.prevLine = q ++ t → (∀ c ∈ t, bsCrLf c = true) →
      (∀ c, q.getLast? = some c → bsCrLf c = false) → q = u ++ w → (∀ c ∈ w, isSpaceCp c = true) →
      (∀ c, u.getLast? = some c → isSpaceCp c = false) →
      ((nl = [13, 10] ∧ ∃ p, s.prevLine = p ++ [13, 10]) ∨
        (nl = [10] ∧ ¬ ∃ p, s.prevLine = p ++ [13, 10])) →
      addBackslash s row =
        { s with tokens := s.tokens ++ [w.reverse ++ (List.replicate (row - s.prevRow).toNat
            (92 :: nl)).flatten], prevCol := 0 }) ∧
    ((row < s.prevRow ∨ (row = s.prevRow ∧ col < s.prevCol)) →
      addWs s (row, col) = .error (excOf "ValueError" ("start (" ++ toString row ++ "," ++
        toString col ++ ") precedes previous end (" ++ toString s.prevRow ++ "," ++
        toString s.prevCol ++ ")"))) ∧
    (row = s.prevRow → s.prevCol ≤ col → addWs s (row, col) =
      .ok (if col = s.prevCol then s
           else { s with tokens := s.tokens ++ [List.replicate (col - s.prevCol).toNat 32] })) ∧
    (s.prevRow < row → addWs s (row, col) =
      .ok (if col = 0 then addBackslash s row
           else { addBackslash s row with
                  tokens := (addBackslash s row).tokens ++ [List.replicate col.toNat 32] }))

theorem dropWhile_all_append {p : Nat → Bool} (a b : List Nat) (ha : ∀ c ∈ a, p c = true) :
    (a ++ b).dropWhile p = b.dropWhile p := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.dropWhile_cons, ha x (by simp), if_true]
    exact ih (fun c hc => ha c (by simp [hc]))

theorem dropWhile_head_false {p : Nat → Bool} (b : List Nat)
    (h : ∀ c, b.head? = some c → p c = false) : b.dropWhile p = b := by
  cases b with
  | nil => rfl
  | cons x xs => simp [List.dropWhile_cons, h x rfl]

theorem takeWhile_all_append {p : Nat → Bool} (a b : List Nat) (ha : ∀ c ∈ a, p c = true)
    (hb : ∀ c, b.head? = some c → p c = false) : (a ++ b).takeWhile p = a := by
  induction a with
  | nil => cases b with
    | nil => rfl
    | cons x xs => simp [List.takeWhile_cons, hb x rfl]
  | cons x xs ih =>
    simp only [List.cons_append, List.takeWhile_cons, ha x (by simp), if_true]
    rw [ih (fun c hc => ha c (by simp [hc]))]

theorem replicate_flatten_single (n : Nat) (c : Nat) : (List.replicate n [c]).flatten = List.replicate n c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem endsWith_crlf (l : List Nat) : endsWith l [13, 10] = true ↔ ∃ p, l = p ++ [13, 10] := by
  unfold endsWith
  rw [show ([13, 10] : List Nat).reverse = [10, 13] from rfl, isPrefixOf_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t.reverse, ?_⟩
    have := congrArg List.reverse ht
    simpa using this
  · rintro ⟨p, rfl⟩
    exact ⟨p.reverse, by simp⟩

theorem addWhitespaceSpec_proven : AddWhitespaceSpec := by
  intro s row col
  refine ⟨fun h => ?_, fun q t u w nl hr hl ht hq hu hw hu' hnl => ?_, fun h => ?_, fun h hc => ?_,
    fun h => ?_⟩
  · simp [addBackslash, h]
  · have h0 : ¬ row - s.prevRow = 0 := by omega
    have hline : rstripBs s.prevLine = q := by
      unfold rstripBs
      rw [hl, List.reverse_append, dropWhile_all_append (p := fun c => c == 92 || c == 13 || c == 10)
          _ _ (fun c hc => ht c (by simpa using hc)),
        dropWhile_head_false (p := fun c => c == 92 || c == 13 || c == 10) _
          (fun c hc => by rw [List.head?_reverse] at hc; exact hq c hc),
        List.reverse_reverse]
    have hws : (rstripBs s.prevLine).reverse.takeWhile isSpaceCp = w.reverse := by
      rw [hline, hu, List.reverse_append,
        takeWhile_all_append _ _ (fun c hc => hw c (by simpa using hc))
          (fun c hc => by rw [List.head?_reverse] at hc; exact hu' c hc)]
    have hn : (if endsWith s.prevLine [13, 10] = true then ([13, 10] : List Nat) else [10]) = nl := by
      rcases hnl with ⟨rfl, he⟩ | ⟨rfl, he⟩
      · rw [if_pos ((endsWith_crlf _).2 he)]
      · rw [if_neg (fun h => he ((endsWith_crlf _).1 h))]
    simp only [addBackslash, h0, if_false, UState.push, strMul]
    rw [hws, hn]
  · have : row < s.prevRow ∨ (row = s.prevRow ∧ col < s.prevCol) := h
    simp only [addWs, this, if_true]
    rfl
  · subst h
    have hn : ¬ (s.prevRow < s.prevRow ∨ (s.prevRow = s.prevRow ∧ col < s.prevCol)) := by omega
    simp only [addWs, hn, if_false, addBackslash, Int.sub_self, if_true, UState.push, strMul,
      replicate_flatten_single]
    by_cases hc' : col = s.prevCol
    · simp [hc']
    · have : col - s.prevCol ≠ 0 := by omega
      simp [this, hc', hc]
  · have hn : ¬ (row < s.prevRow ∨ (row = s.prevRow ∧ col < s.prevCol)) := by omega
    have h0 : ¬ row - s.prevRow = 0 := by omega
    have hp : (addBackslash s row).prevCol = 0 := by simp [addBackslash, h0, UState.push]
    simp only [addWs, hn, if_false, hp, Int.sub_zero, UState.push, strMul, replicate_flatten_single]
    by_cases hc' : col = 0
    · simp [hc']
    · simp [hc']

end PyLean.PyGrammar.Lexer.TokPy
