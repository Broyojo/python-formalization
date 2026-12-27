import PyLean.PyGrammar.Support.Peg

/-! What the functions of `Parser/pegen.c` that set up the parser and take tokens do, for every state of it. -/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (E_OK E_EOF E_DECODE)

/-! ### `_PyPegen_interactive_exit` -/

/-- The result is `NULL`; where the caller wants an error code it becomes `E_EOF`, which is 11, whatever it was. -/
def ExitIs (f : Option Int → Option Nat × Option Int) : Prop := ∀ e,
  (f e).1 = none ∧ ((f e).2.isSome ↔ e.isSome) ∧ ∀ c, (f e).2 = some c → c = 11

def ExitLaw : Prop :=
  ExitIs interactiveExit ∧ (∀ g, ExitIs g → g = interactiveExit) ∧ ¬ ExitIs (fun e => (none, e)) ∧ ¬ ExitIs (fun _ => (none, some 11)) ∧
  ¬ ExitIs (fun e => (none, e.map fun _ => 16)) ∧ ¬ ExitIs (fun e => (some 0, (interactiveExit e).2))

theorem exit_is : ExitIs interactiveExit := by
  intro e
  cases e with
  | none => exact ⟨rfl, Iff.rfl, fun c h => by cases h⟩
  | some x => exact ⟨rfl, by simp [interactiveExit], fun c h => (Option.some.inj h).symm⟩

theorem exitLaw_proven : ExitLaw := by
  refine ⟨exit_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext e
    obtain ⟨a1, a2, a3⟩ := h e
    obtain ⟨b1, b2, b3⟩ := exit_is e
    refine Prod.ext (by rw [a1, b1]) ?_
    cases h1 : (g e).2 with
    | none => cases h2 : (interactiveExit e).2 with
      | none => rfl
      | some c => rw [h1] at a2; rw [h2] at b2; have := b2.1 rfl; exact absurd (a2.2 this) (by simp)
    | some c => cases h2 : (interactiveExit e).2 with
      | none => rw [h1] at a2; rw [h2] at b2; have := a2.1 rfl; exact absurd (b2.2 this) (by simp)
      | some d => rw [a3 c h1, b3 d h2]
  · exact absurd ((h (some 0)).2.2 0 rfl) (by decide)
  · exact absurd ((h none).2.1.1 rfl) (by decide)
  · exact absurd ((h (some 0)).2.2 16 rfl) (by decide)
  · exact absurd (h none).1 (by simp)

/-! ### `compute_parser_flags` -/

/-- Each of the five flags of the compiler gives its flag of the parser, and nothing else has an effect; `NULL` gives none. -/
def FlagsIs (f : Option Nat → Nat) : Prop :=
  f none = 0 ∧ ∀ cf i, (f (some cf)).testBit i =
    ((i = 1 && cf.testBit 9) || (i = 4 && cf.testBit 11) || (i = 5 && cf.testBit 22) || (i = 6 && cf.testBit 12) || (i = 8 && cf.testBit 14))

theorem and_pow (x k : Nat) : (x &&& 2 ^ k ≠ 0) ↔ x.testBit k = true := by
  constructor
  · intro h
    refine Decidable.byContradiction fun hn => h (Nat.eq_of_testBit_eq fun i => ?_)
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases e : k = i
    · subst e; exact .inl (by simpa using hn)
    · exact .inr e
  · intro h e
    have := congrArg (fun y => y.testBit k) e
    simp [Nat.testBit_and, Nat.testBit_two_pow, h] at this

theorem flags_is : FlagsIs computeParserFlags := by
  refine ⟨rfl, fun cf i => ?_⟩
  have h9 := and_pow cf 9
  have h11 := and_pow cf 11
  have h22 := and_pow cf 22
  have h12 := and_pow cf 12
  have h14 := and_pow cf 14
  simp only [show (2 : Nat) ^ 9 = 0x200 from rfl, show (2 : Nat) ^ 11 = 0x800 from rfl, show (2 : Nat) ^ 22 = 0x400000 from rfl,
    show (2 : Nat) ^ 12 = 0x1000 from rfl, show (2 : Nat) ^ 14 = 0x4000 from rfl] at h9 h11 h22 h12 h14
  simp only [computeParserFlags, h9, h11, h22, h12, h14]
  have bits : ∀ a b c d e : Bool,
      ((if e = true then ((if d = true then (if c = true then (if b = true then (if a = true then 0 ||| 0x2 else 0) ||| 0x10 else
        (if a = true then 0 ||| 0x2 else 0)) ||| 0x20 else (if b = true then (if a = true then 0 ||| 0x2 else 0) ||| 0x10 else
        (if a = true then 0 ||| 0x2 else 0))) ||| 0x40 else (if c = true then (if b = true then (if a = true then 0 ||| 0x2 else 0) ||| 0x10 else
        (if a = true then 0 ||| 0x2 else 0)) ||| 0x20 else (if b = true then (if a = true then 0 ||| 0x2 else 0) ||| 0x10 else
        (if a = true then 0 ||| 0x2 else 0)))) ||| 0x100) else (if d = true then (if c = true then (if b = true then (if a = true then 0 ||| 0x2 else 0) ||| 0x10 else
        (if a = true then 0 ||| 0x2 else 0)) ||| 0x20 else (if b = true then (if a = true then 0 ||| 0x2 else 0) ||| 0x10 else
        (if a = true then 0 ||| 0x2 else 0))) ||| 0x40 else (if c = true then (if b = true then (if a = true then 0 ||| 0x2 else 0) ||| 0x10 else
        (if a = true then 0 ||| 0x2 else 0)) ||| 0x20 else (if b = true then (if a = true then 0 ||| 0x2 else 0) ||| 0x10 else
        (if a = true then 0 ||| 0x2 else 0))))) : Nat).testBit i =
      ((i = 1 && a) || (i = 4 && b) || (i = 5 && c) || (i = 6 && d) || (i = 8 && e)) := by
    intro a b c d e
    by_cases hi : i < 9
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert a b c d e <;> decide
    · have hz : ∀ x, x < 512 → Nat.testBit x i = false := fun x hx =>
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right Nat.two_pos (by omega : 9 ≤ i)))
      have hr : ((decide (i = 1) && a) || (decide (i = 4) && b) || (decide (i = 5) && c) || (decide (i = 6) && d) || (decide (i = 8) && e)) = false := by
        have h1 : i ≠ 1 := by omega
        have h2 : i ≠ 4 := by omega
        have h3 : i ≠ 5 := by omega
        have h4 : i ≠ 6 := by omega
        have h5 : i ≠ 8 := by omega
        simp [h1, h2, h3, h4, h5]
      rw [hr]
      refine hz _ ?_
      clear hr hz hi
      revert a b c d e; decide
  exact bits _ _ _ _ _

def FlagsLaw : Prop :=
  FlagsIs computeParserFlags ∧ (∀ g, FlagsIs g → g = computeParserFlags) ∧ ¬ FlagsIs (fun c => c.getD 0) ∧
  ¬ FlagsIs (fun c => computeParserFlags (c.map (· &&& 0xBFFF))) ∧ ¬ FlagsIs (fun c => computeParserFlags (c.map (· ||| 0x200)))

theorem flagsLaw_proven : FlagsLaw := by
  refine ⟨flags_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext c
    cases c with
    | none => rw [h.1]; rfl
    | some cf => exact Nat.eq_of_testBit_eq fun i => by rw [h.2, flags_is.2]
  · exact absurd (h.2 1 0) (by decide)
  · exact absurd (h.2 0x4000 8) (by decide)
  · exact absurd (h.2 0 1) (by decide)

/-! ### `_PyPegen_Parser_New` -/

abbrev NewP := Nat → Parser → PTok → Int → Nat → Int → Bool → Except PTok Parser

/-- What a new parser is, whatever the memory held: no token is read, one is allocated and is all zero; no keyword table yet; the
arguments; the tokenizer, told whether type comments matter; and zero in all the rest. If one of the four allocations fails the result is
`NULL` and `MemoryError`; the tokenizer has been told if the first did not fail. -/
def NewPIs (f : NewP) : Prop := ∀ room g tok rule flags fv errcode,
  (4 ≤ room → f room g tok rule flags fv errcode = .ok
    { tok := { tok with typeComments := flags.testBit 6 }, tokens := [{}], size := 1, nKeywordLists := -1, startRule := rule,
      hasErrcode := errcode, flags := flags, featureVersion := fv, typeIgnoreSize := 10 }) ∧
  (room = 0 → f room g tok rule flags fv errcode = .error { tok with err := some (mkExn "MemoryError" "") }) ∧
  (0 < room → room < 4 → f room g tok rule flags fv errcode = .error
    { tok with typeComments := flags.testBit 6, err := some (mkExn "MemoryError" "") })

theorem type_flag (flags : Nat) : decide (flags &&& 0x40 > 0) = flags.testBit 6 := by
  have := and_pow flags 6
  rw [Bool.eq_iff_iff, ← this, decide_eq_true_eq]; exact Nat.pos_iff_ne_zero

theorem newP_is : NewPIs parserNew := by
  intro room g tok rule flags fv errcode
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · have h1 : ¬ room < 1 := by omega
    have h2 : ¬ room < 2 := by omega
    have h3 : ¬ room < 3 := by omega
    have h4 : ¬ room < 4 := by omega
    simp only [parserNew, h1, h2, h3, h4, ite_false, type_flag]
  · subst h; rfl
  · have h1 : ¬ room < 1 := by omega
    simp only [parserNew, h1, ite_false, type_flag]
    by_cases h2 : room < 2
    · simp only [h2, ite_true]
    · by_cases h3 : room < 3
      · simp only [h2, h3, ite_true, ite_false]
      · simp only [h2, h3, h', ite_true, ite_false]

/-- Wrong: a field that is not set keeps what the memory held. -/
def newKeeps : NewP := fun room g tok rule flags fv errcode =>
  (parserNew room g tok rule flags fv errcode).map fun p => { p with callInvalid := g.callInvalid }
/-- Wrong: type comments always. -/
def newTypes : NewP := fun room g tok rule flags fv errcode =>
  (parserNew room g tok rule flags fv errcode).map fun p => { p with tok := { p.tok with typeComments := true } }
/-- Wrong: `NULL` without an exception. -/
def newQuiet : NewP := fun room g tok rule flags fv errcode => if room = 0 then .error tok else parserNew room g tok rule flags fv errcode
/-- Wrong: the array of tokens starts empty. -/
def newEmpty : NewP := fun room g tok rule flags fv errcode =>
  (parserNew room g tok rule flags fv errcode).map fun p => { p with tokens := [], size := 0 }

def NewPLaw : Prop :=
  NewPIs parserNew ∧ (∀ g, NewPIs g → g = parserNew) ∧ ¬ NewPIs newKeeps ∧ ¬ NewPIs newTypes ∧ ¬ NewPIs newQuiet ∧ ¬ NewPIs newEmpty

theorem newPLaw_proven : NewPLaw := by
  refine ⟨newP_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext room m tok rule flags fv errcode
    have a := h room m tok rule flags fv errcode
    have b := newP_is room m tok rule flags fv errcode
    by_cases h4 : 4 ≤ room
    · rw [a.1 h4, b.1 h4]
    · by_cases h0 : room = 0
      · rw [a.2.1 h0, b.2.1 h0]
      · rw [a.2.2 (by omega) (by omega), b.2.2 (by omega) (by omega)]
  · have h := (h 4 { callInvalid := 1 } {} 0 0 0 false).1 (by decide)
    exact absurd (congrArg Parser.callInvalid (Except.ok.inj h)) (by decide)
  · have h := (h 4 {} {} 0 0 0 false).1 (by decide)
    exact absurd (congrArg (fun p => p.tok.typeComments) (Except.ok.inj h)) (by decide)
  · have h := (h 0 {} {} 0 0 0 false).2.1 rfl
    exact absurd (congrArg (fun p => p.err) (Except.error.inj h)) (by decide)
  · have h := (h 4 {} {} 0 0 0 false).1 (by decide)
    exact absurd (congrArg Parser.size (Except.ok.inj h)) (by decide)

/-! ### `reset_parser_state_for_error_pass` -/

/-- The tokens that were read stay, without their memos; the parser is at the first of them; the location of the last statement is
forgotten; `invalid_` rules are on; a prompt gives no more lines. All else is as it was, the exception included. -/
def ResetIs (f : Parser → Parser) : Prop := ∀ p : Parser,
  (f p).tokens.length = p.tokens.length ∧
  (∀ (i : Nat) (t : PToken), p.tokens[i]? = some t → (f p).tokens[i]? = some (if (i : Int) < p.fill then { t with memo := [] } else t)) ∧
  { f p with tokens := [] } =
    { p with tokens := [], mark := 0, last := (0, 0, 0, 0), callInvalid := 1, tok := { p.tok with iunderflow := 1 } }

theorem clear_spec : ∀ (n : Nat) (l : List PToken), (resetForErrorPass.clear n l).length = l.length ∧
    ∀ i t, l[i]? = some t → (resetForErrorPass.clear n l)[i]? = some (if i < n then { t with memo := [] } else t)
  | 0, l => ⟨rfl, fun i t h => by simpa [resetForErrorPass.clear] using h⟩
  | n + 1, [] => ⟨rfl, fun i t h => by simp at h⟩
  | n + 1, x :: l => by
    obtain ⟨h1, h2⟩ := clear_spec n l
    refine ⟨by simp [resetForErrorPass.clear, h1], fun i t h => ?_⟩
    cases i with
    | zero => obtain rfl : x = t := by simpa using h
              simp [resetForErrorPass.clear]
    | succ i =>
      have := h2 i t (by simpa using h)
      simpa [resetForErrorPass.clear] using this

theorem reset_is : ResetIs resetForErrorPass := by
  intro p
  obtain ⟨h1, h2⟩ := clear_spec p.fill.toNat p.tokens
  refine ⟨h1, fun i t h => ?_, rfl⟩
  have : (i : Int) < p.fill ↔ i < p.fill.toNat := by omega
  simp only [this]; exact h2 i t h

def ResetLaw : Prop :=
  ResetIs resetForErrorPass ∧ (∀ g, ResetIs g → g = resetForErrorPass) ∧ ¬ ResetIs (fun p => { resetForErrorPass p with tokens := p.tokens }) ∧
  ¬ ResetIs (fun p => { resetForErrorPass p with callInvalid := 0 }) ∧ ¬ ResetIs (fun p => { resetForErrorPass p with fill := 0 }) ∧
  ¬ ResetIs (fun p => { resetForErrorPass p with tok := p.tok })

theorem resetLaw_proven : ResetLaw := by
  refine ⟨reset_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext p
    obtain ⟨a1, a2, a3⟩ := h p
    obtain ⟨b1, b2, b3⟩ := reset_is p
    have ht : (g p).tokens = (resetForErrorPass p).tokens := by
      refine List.ext_getElem? fun i => ?_
      cases hi : p.tokens[i]? with
      | some t => rw [a2 i t hi, b2 i t hi]
      | none =>
        have hl := List.getElem?_eq_none_iff.1 hi
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    have h3 := a3.trans b3.symm
    generalize g p = x at *
    generalize resetForErrorPass p = y at *
    cases x; cases y
    simp only [Parser.mk.injEq] at h3 ht ⊢
    simp_all
  · have := (h { tokens := [{ memo := [1] }], fill := 1 }).2.1 0 { memo := [1] } rfl
    exact absurd this (by decide)
  · exact absurd (congrArg Parser.callInvalid (h {}).2.2) (by decide)
  · exact absurd (congrArg Parser.fill (h { fill := 1 }).2.2) (by decide)
  · exact absurd (congrArg (fun p => p.tok.iunderflow) (h {}).2.2) (by decide)

/-! ### `_is_end_of_source` -/

/-- The tokenizer stopped because the text ended: `E_EOF` 11, `E_EOFS` 23 (in a triple-quoted string) or `E_EOLS` 24 (in a string). -/
def EndIs (f : Parser → Bool) : Prop := ∀ p, f p = true ↔ p.tok.done ∈ [11, 23, 24]

def EndLaw : Prop :=
  EndIs isEndOfSource ∧ (∀ g, EndIs g → g = isEndOfSource) ∧ ¬ EndIs (fun p => decide (p.tok.done = 11)) ∧
  ¬ EndIs (fun p => decide (p.tok.done ≠ 10)) ∧ ¬ EndIs (fun p => isEndOfSource p || p.tok.done = 16)

theorem end_is : EndIs isEndOfSource := by intro p; simp [isEndOfSource, or_assoc]

theorem endLaw_proven : EndLaw := by
  refine ⟨end_is, fun g h => funext fun p => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [Bool.eq_iff_iff, h p, end_is p]
  · exact absurd ((h { tok := { done := 23 } }).2 (by decide)) (by decide)
  · exact absurd ((h { tok := { done := 17 } }).1 (by decide)) (by decide)
  · exact absurd ((h { tok := { done := 16 } }).1 (by decide)) (by decide)

/-! ### `_Pypegen_stack_overflow` -/

/-- The exception becomes `MemoryError` with this text, whatever was set, and the parser stops: nothing else changes. -/
def OverflowIs (f : Parser → Parser) : Prop := ∀ p,
  (f p).errorIndicator = 1 ∧
  (f p).tok.err = some ⟨["MemoryError", "Exception", "BaseException", "object"], "Parser stack overflowed - Python source too complex to parse", none⟩ ∧
  ∀ e i, { f p with errorIndicator := i, tok := { (f p).tok with err := e } } = { p with errorIndicator := i, tok := { p.tok with err := e } }

theorem overflow_is : OverflowIs stackOverflow := fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩

def OverflowLaw : Prop :=
  OverflowIs stackOverflow ∧ (∀ g, OverflowIs g → g = stackOverflow) ∧ ¬ OverflowIs (fun p => if p.err.isSome then { p with errorIndicator := 1 } else stackOverflow p) ∧
  ¬ OverflowIs (fun p => p.setErr (stackOverflow p).err) ∧ ¬ OverflowIs (fun p => { stackOverflow p with level := 0 })

theorem overflowLaw_proven : OverflowLaw := by
  refine ⟨overflow_is, fun g h => funext fun p => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h p
    have := a3 (g p).tok.err (g p).errorIndicator
    rw [show ({ g p with errorIndicator := (g p).errorIndicator, tok := { (g p).tok with err := (g p).tok.err } } : Parser) = g p from rfl] at this
    rw [this, a1, a2]; rfl
  · exact absurd (h { tok := { err := some (mkExn "KeyError" "") } }).2.1 (by decide)
  · exact absurd (h {}).1 (by decide)
  · exact absurd (congrArg Parser.level ((h { level := 1 }).2.2 none 0)) (by decide)

/-! ### `_get_keyword_or_name_type` -/

/-- What the generated table is: the list at `n` holds words of `n` bytes, without NUL and with a type of their own. -/
def TableOk (table : List (Option Keywords)) : Prop :=
  ∀ (n : Nat) (ks : Keywords), table[n]? = some (some ks) → ∀ k ∈ ks, k.1.length = n ∧ 0 ∉ k.1

/-- All its words. -/
def words (table : List (Option Keywords)) : Keywords := table.flatMap fun ks => ks.getD []

abbrev KeyFn := List (Option Keywords) → Int → NewToken → Int

/-- `_get_keyword_or_name_type`: the token is the name `t.text`, of `end_col_offset - col_offset` bytes, at least one and no NUL, and the
table has `n_keyword_lists` lists. The result is the type of the reserved word that the name is, else `NAME`, which is 1. -/
def KeyIs (f : KeyFn) : Prop := ∀ (table : List (Option Keywords)) (t : NewToken), TableOk table → t.endCol - t.col = (t.text.length : Int) → 0 ∉ t.text → t.text ≠ [] →
  f table table.length t = ((words table).lookup t.text).getD 1

theorem strncmp_iff : ∀ (a b : List Nat), a.length = b.length → 0 ∉ a → 0 ∉ b → (strncmpEq a b b.length = true ↔ a = b)
  | [], [], _, _, _ => by simp [strncmpEq]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: a, y :: b, h, ha, hb => by
    have ih := strncmp_iff a b (by simpa using h) (fun k => ha (by simp [k])) (fun k => hb (by simp [k]))
    have hx : x ≠ 0 := fun k => ha (by simp [k])
    simp [strncmpEq, hx, ih]

theorem lookup_skip (n : Nat) (w : List Nat) (hw : w.length ≠ n) (ks : Keywords) (h : ∀ k ∈ ks, k.1.length = n) : ks.lookup w = none := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨a, b⟩ := k
    have : (w == a) = false := by
      refine Bool.eq_false_iff.2 fun e => hw ?_
      rw [eq_of_beq e]; exact h (a, b) (by simp)
    rw [List.lookup_cons, this]; exact ih fun k hk => h k (by simp [hk])

theorem lookup_append' (w : List Nat) : ∀ (a b : Keywords), (a ++ b).lookup w = (a.lookup w).or (b.lookup w)
  | [], b => by simp
  | (x, y) :: a, b => by
    rw [List.cons_append, List.lookup_cons, List.lookup_cons]
    cases h : (w == x) with
    | true => rfl
    | false => exact lookup_append' w a b

theorem words_lookup (w : List Nat) : ∀ (table : List (Option Keywords)) (m : Nat),
    (∀ n ks, table[n]? = some (some ks) → ∀ k ∈ ks, k.1.length = m + n) → m ≤ w.length →
    (words table).lookup w = ((table.getD (w.length - m) none).getD []).lookup w
  | [], m, _, _ => by simp [words]
  | ks :: table, m, h, hm => by
    rw [words, List.flatMap_cons, lookup_append']
    have ih := words_lookup w table (m + 1) (fun n ks hk k hk' => by have := h (n + 1) ks (by simpa using hk) k hk'; omega)
    by_cases e : w.length = m
    · have hs : (words table).lookup w = none := by
        have : ∀ (table : List (Option Keywords)) (m : Nat), (∀ n ks, table[n]? = some (some ks) → ∀ k ∈ ks, k.1.length = m + n) → w.length < m →
            (words table).lookup w = none := by
          intro table
          induction table with
          | nil => intro m _ _; rfl
          | cons ks table ih' =>
            intro m h hm
            rw [words, List.flatMap_cons, lookup_append', lookup_skip m w (by omega) _ (fun k hk => by
              cases ks with
              | none => simp at hk
              | some ks => exact h 0 ks rfl k hk)]
            exact ih' (m + 1) (fun n ks hk k hk' => by have := h (n + 1) ks (by simpa using hk) k hk'; omega) (by omega)
        exact this table (m + 1) (fun n ks hk k hk' => by have := h (n + 1) ks (by simpa using hk) k hk'; omega) (by omega)
      rw [show List.flatMap (fun ks => ks.getD []) table = words table from rfl, hs, e]
      simp
    · rw [lookup_skip m w e _ (fun k hk => by
        cases ks with
        | none => simp at hk
        | some ks => exact h 0 ks rfl k hk)]
      rw [show List.flatMap (fun ks => ks.getD []) table = words table from rfl, ih (by omega)]
      rw [show w.length - m = (w.length - (m + 1)) + 1 by omega]
      simp

theorem go_lookup (t : NewToken) (n : Int) (hn : n = t.text.length) (h0 : 0 ∉ t.text) : ∀ ks : Keywords,
    (∀ k ∈ ks, k.1.length = t.text.length ∧ 0 ∉ k.1) → keywordOrName.go t n ks = (ks.lookup t.text).getD 1
  | [], _ => rfl
  | (a, b) :: ks, h => by
    have ih := go_lookup t n hn h0 ks fun k hk => h k (by simp [hk])
    obtain ⟨h1, h2⟩ := h (a, b) (by simp)
    have hs := strncmp_iff a t.text h1 h2 h0
    rw [keywordOrName.go, hn, Int.toNat_natCast, List.lookup_cons]
    by_cases e : a = t.text
    · rw [ite_eq_left (hs.2 e), e, beq_self_eq_true]; rfl
    · rw [ite_eq_right (fun k => e (hs.1 k)), show (t.text == a) = false from Bool.eq_false_iff.2 fun k => e (eq_of_beq k).symm, ← hn]
      exact ih

theorem key_is : KeyIs keywordOrName := by
  intro table t ht hl h0 hne
  have hw := words_lookup t.text table 0 (fun n ks h k hk => by rw [(ht n ks h k hk).1, Nat.zero_add]) (Nat.zero_le _)
  rw [hw, keywordOrName]
  simp only [hl, Int.toNat_natCast, Nat.sub_zero]
  by_cases hn : (t.text.length : Int) ≥ table.length
  · have : table.length ≤ t.text.length := by omega
    simp [hn, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]
  · rw [ite_eq_right hn]
    cases hk : table.getD t.text.length none with
    | none => rfl
    | some ks =>
      have hi : table[t.text.length]? = some (some ks) := by
        rw [List.getD_eq_getElem?_getD] at hk
        cases hj : table[t.text.length]? with
        | none => rw [hj] at hk; cases hk
        | some x => rw [hj] at hk; exact congrArg some hk
      cases ks with
      | nil => rfl
      | cons k ks => exact go_lookup t _ rfl h0 _ fun x hx => ht _ _ hi x hx

def ofS (s : String) : List Nat := s.toList.map Char.toNat
def nameTok (s : String) : NewToken := ⟨0, 1, 0, 1, (ofS s).length, ofS s, none⟩

/-- Wrong: a name that starts like a reserved word is it. -/
def keyPrefix : KeyFn := fun table n t => keywordOrName table n { t with endCol := t.col + 2 }
/-- Wrong: the last list is not searched. -/
def keyLast : KeyFn := fun table n t => keywordOrName table (n - 1) t
/-- Wrong: only the first word of a list. -/
def keyFirst : KeyFn := fun table n t => keywordOrName (table.map fun o => o.map (·.take 1)) n t

/-- The reserved words, in the order of `keyword.kwlist`. -/
def kwlist : List String := ["False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue", "def", "del",
  "elif", "else", "except", "finally", "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal", "not", "or", "pass",
  "raise", "return", "try", "while", "with", "yield"]

def KeyLaw : Prop :=
  KeyIs keywordOrName ∧ (∀ g, KeyIs g → ∀ (table : List (Option Keywords)) (t : NewToken), TableOk table → t.endCol - t.col = (t.text.length : Int) → 0 ∉ t.text → t.text ≠ [] →
    g table table.length t = keywordOrName table table.length t) ∧
  (TableOk reserved ∧ (words reserved).length = 35 ∧ ∀ w ∈ kwlist, 1 < ((words reserved).lookup (ofS w)).getD 1) ∧
  ¬ KeyIs keyPrefix ∧ ¬ KeyIs keyLast ∧ ¬ KeyIs keyFirst

theorem reserved_ok : TableOk reserved := by
  have : ∀ n, n < reserved.length → ∀ ks, reserved[n]? = some (some ks) → ∀ k ∈ ks, k.1.length = n ∧ 0 ∉ k.1 := by
    intro n hn ks h
    have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by simp [reserved] at hn; omega
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> obtain rfl := Option.some.inj (Option.some.inj h) <;> decide
  intro n ks h
  exact this n (by
    refine Decidable.byContradiction fun k => ?_
    rw [List.getElem?_eq_none (by omega)] at h; cases h) ks h

theorem keyLaw_proven : KeyLaw := by
  refine ⟨key_is, fun g h table t a b c d => by rw [h table t a b c d, key_is table t a b c d], ⟨reserved_ok, by decide, by decide⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h reserved (nameTok "iff") reserved_ok (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (h reserved (nameTok "continue") reserved_ok (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (h reserved (nameTok "as") reserved_ok (by decide) (by decide) (by decide)) (by decide)

/-! ### `initialize_token` -/

abbrev InitFn := List (Option Keywords) → Fill → Fill → Parser → NewToken → Int → Int × Parser

/-- `initialize_token` of the token at `p.fill`, with the type `type` from the tokenizer. The token takes all of the new one, a name the
type of the reserved word that it is, and columns of the first line of the source count from where the source starts. Its memos stay (there
are none in a new token). `fill` goes up. An error token then raises, for `E_DECODE` by `_Pypegen_raise_decode_error`, else by
`_Pypegen_tokenizer_error`, with `fill` counting the token already; any other gives 0. -/
def InitTokenIs (f : InitFn) : Prop := ∀ table decodeErr tokErr p n type,
  let shift : Int := if p.tok.lineno = p.startingLineno then p.startingCol else 0
  let new : PToken := ⟨if type = 1 then keywordOrName table p.nKeywordLists n else type, some n.text, n.level, n.lineno, shift + n.col,
    n.endLineno, shift + n.endCol, (p.token p.fill).memo, n.metadata⟩
  let q := { p with tokens := p.tokens.set p.fill.toNat new, fill := p.fill + 1 }
  (type ≠ 67 → f table decodeErr tokErr p n type = (0, q)) ∧
  (type = 67 → p.tok.done = 22 → f table decodeErr tokErr p n type = decodeErr q) ∧
  (type = 67 → p.tok.done ≠ 22 → f table decodeErr tokErr p n type = tokErr q)

theorem initToken_is : InitTokenIs initializeToken := by
  intro table decodeErr tokErr p n type shift new q
  have hE : ERRORTOKEN = 67 := by decide
  have hD : E_DECODE = 22 := rfl
  have key : initializeToken table decodeErr tokErr p n type =
      if type = 67 && p.tok.done = 22 then decodeErr q else if type = 67 then tokErr q else (0, q) := by
    simp only [initializeToken, hE, hD, q, new, shift]
    by_cases h : p.tok.lineno = p.startingLineno <;> cases hm : n.metadata <;> simp [h]
  exact ⟨fun h => by rw [key]; simp [h], fun h h' => by rw [key]; simp [h, h'], fun h h' => by rw [key]; simp [h, h']⟩

/-- Wrong: the shift on every line. -/
def initShift : InitFn := fun table d e p n type => initializeToken table d e { p with startingLineno := p.tok.lineno } n type
/-- Wrong: a reserved word is a name. -/
def initName : InitFn := fun table d e p n type => initializeToken (table.map fun _ => none) d e p n type
/-- Wrong: every error of the tokenizer is one of decoding. -/
def initDecode : InitFn := fun table d _ p n type => initializeToken table d d p n type
/-- Wrong: the metadata is lost. -/
def initMeta : InitFn := fun table d e p n type => initializeToken table d e p { n with metadata := none } type

def InitTokenLaw : Prop :=
  InitTokenIs initializeToken ∧ (∀ g, InitTokenIs g → g = initializeToken) ∧ ¬ InitTokenIs initShift ∧ ¬ InitTokenIs initName ∧
  ¬ InitTokenIs initDecode ∧ ¬ InitTokenIs initMeta

def one : Parser := { tokens := [{}], nKeywordLists := 9 }
def stop (n : Int) : Fill := fun p => (n, p)

theorem initTokenLaw_proven : InitTokenLaw := by
  refine ⟨initToken_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext table d e p n type
    have a := h table d e p n type
    have b := initToken_is table d e p n type
    by_cases h1 : type = 67
    · by_cases h2 : p.tok.done = 22
      · rw [a.2.1 h1 h2, b.2.1 h1 h2]
      · rw [a.2.2 h1 h2, b.2.2 h1 h2]
    · rw [a.1 h1, b.1 h1]
  · have h := (h reserved (stop 1) (stop 2) { one with startingCol := 4, startingLineno := 1 } (nameTok "if") 2).1 (by decide)
    exact absurd (congrArg (fun r => (r.2.token 0).col) h) (by decide)
  · have h := (h reserved (stop 1) (stop 2) one (nameTok "if") 1).1 (by decide)
    exact absurd (congrArg (fun r => (r.2.token 0).type) h) (by decide)
  · have h := (h reserved (stop 1) (stop 2) one (nameTok "if") 67).2.2 rfl (by decide)
    exact absurd (congrArg (fun r => r.1) h) (by decide)
  · have h := (h reserved (stop 1) (stop 2) one { nameTok "if" with metadata := some 1 } 1).1 (by decide)
    exact absurd (congrArg (fun r => (r.2.token 0).metadata) h) (by decide)

/-! ### `_PyPegen_string_token` -/

/-- `_PyPegen_expect_token(p, type)`. The next token is read if there is none; if that fails, the parser stops. A token of this type is
taken, another is left. -/
def ExpectIs (type : Int) (f : Fill → Parser → Option Int × Parser) : Prop := ∀ fill p,
  let have' := fun q : Parser =>
    ((q.token q.mark).type = type → f fill p = (some q.mark, { q with mark := q.mark + 1 })) ∧
    ((q.token q.mark).type ≠ type → f fill p = (none, q))
  (p.mark ≠ p.fill → have' p) ∧
  (p.mark = p.fill → ∀ rc q, fill p = (rc, q) →
    (rc < 0 → f fill p = (none, { q with errorIndicator := 1 })) ∧ (0 ≤ rc → have' q))

theorem expect_is (type : Int) : ExpectIs type (fun fill p => expectToken fill p type) := by
  intro fill p
  refine ⟨fun h => ⟨fun h' => ?_, fun h' => ?_⟩, fun h rc q hq => ⟨fun h' => ?_, fun h0 => ⟨fun h' => ?_, fun h' => ?_⟩⟩⟩
  · simp [expectToken, h, h']
  · simp [expectToken, h, h']
  · simp [expectToken, h, hq, h']
  · have : ¬ rc < 0 := by omega
    simp [expectToken, h, hq, this, h']
  · have : ¬ rc < 0 := by omega
    simp [expectToken, h, hq, this, h']

theorem expect_unique (type : Int) (g h : Fill → Parser → Option Int × Parser) (hg : ExpectIs type g) (hh : ExpectIs type h) : g = h := by
  funext fill p
  have a := hg fill p
  have b := hh fill p
  by_cases hm : p.mark = p.fill
  · have a := a.2 hm _ _ rfl
    have b := b.2 hm _ _ rfl
    by_cases h0 : (fill p).1 < 0
    · rw [a.1 h0, b.1 h0]
    · have a := a.2 (by omega)
      have b := b.2 (by omega)
      by_cases ht : ((fill p).2.token (fill p).2.mark).type = type
      · rw [a.1 ht, b.1 ht]
      · rw [a.2 ht, b.2 ht]
  · have a := a.1 hm
    have b := b.1 hm
    by_cases ht : (p.token p.mark).type = type
    · rw [a.1 ht, b.1 ht]
    · rw [a.2 ht, b.2 ht]

/-- `STRING` is 3. -/
def StringTokenLaw : Prop :=
  ExpectIs 3 stringToken ∧ (∀ g, ExpectIs 3 g → g = stringToken) ∧ ¬ ExpectIs 3 (fun fill p => expectToken fill p 1) ∧
  ¬ ExpectIs 3 (fun fill p => ((stringToken fill p).1, { (stringToken fill p).2 with mark := p.mark })) ∧
  ¬ ExpectIs 3 (fun fill p => ((stringToken fill p).1, { (stringToken fill p).2 with errorIndicator := p.errorIndicator }))

theorem stringTokenLaw_proven : StringTokenLaw := by
  refine ⟨expect_is 3, fun g h => expect_unique 3 _ _ h (expect_is 3), fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h := ((h (stop 0) { tokens := [{ type := 3 }], fill := 1 }).1 (by decide)).1 rfl
    exact absurd (congrArg (fun r => r.1) h) (by decide)
  · have h := ((h (stop 0) { tokens := [{ type := 3 }], fill := 1 }).1 (by decide)).1 rfl
    exact absurd (congrArg (fun r => r.2.mark) h) (by decide)
  · have h := ((h (stop (-1)) {}).2 rfl _ _ rfl).1 (by decide)
    exact absurd (congrArg (fun r => r.2.errorIndicator) h) (by decide)

/-! ### `_PyPegen_expect_forced_result` -/

abbrev ForcedFn := Raise → Parser → Option Nat → String → Option Nat × Parser

/-- After an error the result is `NULL` and nothing happens, even if there is a result; else a result is passed on, and for none
`SyntaxError("expected (<text>)")` is raised once, with the result `NULL`. -/
def ForcedIs (f : ForcedFn) : Prop := ∀ raise p r text,
  (p.errorIndicator = 1 → f raise p r text = (none, p)) ∧
  (p.errorIndicator ≠ 1 → (∀ x, r = some x → f raise p r text = (some x, p)) ∧
    (r = none → f raise p r text = (none, raise p ("expected (" ++ text ++ ")"))))

theorem forced_is : ForcedIs expectForcedResult := by
  intro raise p r text
  refine ⟨fun h => by simp [expectForcedResult, h], fun h => ⟨fun x hx => by simp [expectForcedResult, h, hx], fun hx => by simp [expectForcedResult, h, hx]⟩⟩

def ForcedLaw : Prop :=
  ForcedIs expectForcedResult ∧ (∀ g, ForcedIs g → g = expectForcedResult) ∧
  ¬ ForcedIs (fun raise p r text => expectForcedResult raise { p with errorIndicator := 0 } r text) ∧
  ¬ ForcedIs (fun raise p r text => (r, (expectForcedResult raise p r text).2)) ∧
  ¬ ForcedIs (fun raise p r text => expectForcedResult (fun p _ => raise p text) p r text)

theorem forcedLaw_proven : ForcedLaw := by
  let raise : Raise := fun p m => p.setErr (some (mkExn "SyntaxError" m))
  refine ⟨forced_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext raise p r text
    have a := h raise p r text
    have b := forced_is raise p r text
    by_cases h1 : p.errorIndicator = 1
    · rw [a.1 h1, b.1 h1]
    · cases r with
      | none => rw [(a.2 h1).2 rfl, (b.2 h1).2 rfl]
      | some x => rw [(a.2 h1).1 x rfl, (b.2 h1).1 x rfl]
  · exact absurd (congrArg (fun r => r.1) ((h raise { errorIndicator := 1 } (some 0) "").1 rfl)) (by decide)
  · exact absurd (congrArg (fun r => r.1) ((h raise { errorIndicator := 1 } (some 0) "").1 rfl)) (by decide)
  · exact absurd (congrArg (fun r => r.2.err) (((h raise {} none "a").2 (by decide)).2 rfl)) (by decide)

/-! ### `bad_single_statement` -/

/-- Nothing is left but blanks (space, tab, newline, form feed) and comments: before every other byte there is a `#` on its line. -/
def OnlyBlank (s : List Nat) : Prop :=
  ∀ a c b, s = a ++ c :: b → c ∉ [32, 9, 10, 12] → ∃ a1 a2, a ++ [c] = a1 ++ 35 :: a2 ∧ 10 ∉ a2

/-- `bad_single_statement`: is there more in the buffer, from `cur` to the NUL, than blanks and comments? -/
def SingleIs (f : Parser → Bool) : Prop := ∀ p, f p = true ↔ ¬ OnlyBlank (cstr (p.tok.from p.tok.cur))

theorem badSingle_iff : ∀ s : List Nat, (badSingle false s = false ↔ OnlyBlank s) ∧
    (badSingle true s = false ↔ ∀ a b, s = a ++ 10 :: b → 10 ∉ a → OnlyBlank b)
  | [] => ⟨⟨fun _ a c b h => by simp at h, fun _ => rfl⟩, ⟨fun _ a b h => by simp at h, fun _ => rfl⟩⟩
  | c :: s => by
    obtain ⟨h1, h2⟩ := badSingle_iff s
    have hcm : badSingle true (c :: s) = false ↔ ∀ a b, c :: s = a ++ 10 :: b → 10 ∉ a → OnlyBlank b := by
      by_cases hc : c = 10
      · subst hc
        rw [show badSingle true (10 :: s) = badSingle false s from rfl, h1]
        constructor
        · intro h a b e hn
          cases a with
          | nil => rw [← (List.cons.inj e).2]; exact h
          | cons x a => exact absurd (List.cons.inj e).1 (fun k => hn (by simp [k]))
        · intro h; exact h [] s rfl (by simp)
      · rw [show badSingle true (c :: s) = badSingle true s by simp [badSingle, hc], h2]
        constructor
        · intro h a b e hn
          cases a with
          | nil => exact absurd (List.cons.inj e).1 hc
          | cons x a => exact h a b (List.cons.inj e).2 fun k => hn (by simp [k])
        · intro h a b e hn
          exact h (c :: a) b (by rw [e]; rfl) (by simp [hn, Ne.symm hc])
    refine ⟨?_, hcm⟩
    by_cases hb : c ∈ [32, 9, 10, 12]
    · have : badSingle false (c :: s) = badSingle false s := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> rfl
      rw [this, h1]
      constructor
      · intro h a x b e hx
        cases a with
        | nil => obtain ⟨rfl, _⟩ := List.cons.inj e; exact absurd hb hx
        | cons y a =>
          obtain ⟨a1, a2, e1, e2⟩ := h a x b (List.cons.inj e).2 hx
          exact ⟨y :: a1, a2, by simp [e1], e2⟩
      · intro h a x b e hx
        obtain ⟨a1, a2, e1, e2⟩ := h (c :: a) x b (by rw [e]; rfl) hx
        cases a1 with
        | nil => obtain ⟨rfl, _⟩ := List.cons.inj e1; exact absurd hb (by decide)
        | cons y a1 => exact ⟨a1, a2, (List.cons.inj e1).2, e2⟩
    · by_cases h35 : c = 35
      · subst h35
        rw [show badSingle false (35 :: s) = badSingle true s from rfl, h2]
        constructor
        · intro h a x b e hx
          by_cases h10 : 10 ∈ a
          · obtain ⟨u, v, rfl, hu⟩ := List.append_of_mem' h10
            cases u with
            | nil => exact absurd (List.cons.inj e).1 (by decide)
            | cons y u =>
              have e' : s = u ++ 10 :: (v ++ x :: b) := by simpa using (List.cons.inj e).2
              obtain ⟨a1, a2, e1, e2⟩ := h u _ e' (fun k => hu (by simp [k])) v x b rfl hx
              exact ⟨y :: u ++ 10 :: a1, a2, by simp [e1], e2⟩
          · cases a with
            | nil => obtain ⟨rfl, _⟩ := List.cons.inj e; exact ⟨[], [], rfl, by simp⟩
            | cons y a =>
              obtain ⟨rfl, _⟩ := List.cons.inj e
              refine ⟨[], a ++ [x], rfl, ?_⟩
              simp only [List.mem_append, List.mem_singleton, not_or]
              exact ⟨fun k => h10 (by simp [k]), fun k => hx (by simp [← k])⟩
        · intro h a b e hn u x v e' hx
          obtain ⟨a1, a2, e1, e2⟩ := h (35 :: a ++ 10 :: u) x v (by rw [e, e']; simp) hx
          have : ∃ w, u ++ [x] = w ++ 35 :: a2 := by
            have e1 : (35 :: a) ++ 10 :: (u ++ [x]) = a1 ++ 35 :: a2 := by simpa using e1
            rcases List.append_eq_append_iff.1 e1 with ⟨w, p1, p2⟩ | ⟨w, p1, p2⟩
            · cases w with
              | nil => exact absurd (List.cons.inj p2).1 (by decide)
              | cons y w => exact ⟨w, (List.cons.inj p2).2⟩
            · cases w with
              | nil => exact absurd (List.cons.inj p2).1 (by decide)
              | cons y w =>
                have := (List.cons.inj p2).2
                exact absurd (by rw [this]; simp) e2
          obtain ⟨w, hw⟩ := this
          exact ⟨w, a2, hw, e2⟩
      · have hb' : badSingle false (c :: s) = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
          simp [badSingle, hb, h35]
        rw [hb']
        constructor
        · intro h; cases h
        · intro h
          obtain ⟨a1, a2, e1, e2⟩ := h [] c s rfl hb
          cases a1 with
          | nil => exact absurd (List.cons.inj e1).1 h35
          | cons y a1 => simp at e1
where
  List.append_of_mem' {l : List Nat} (h : 10 ∈ l) : ∃ u v, l = u ++ 10 :: v ∧ 10 ∉ u := by
    induction l with
    | nil => simp at h
    | cons x l ih =>
      by_cases e : x = 10
      · exact ⟨[], l, by rw [e]; rfl, by simp⟩
      · obtain ⟨u, v, h1, h2⟩ := ih (by simpa [Ne.symm e] using h)
        exact ⟨x :: u, v, by rw [h1]; rfl, by simp [h2, Ne.symm e]⟩

theorem single_is : SingleIs badSingleStatement := by
  intro p
  rw [badSingleStatement, ← (badSingle_iff _).1]
  cases badSingle false (cstr (p.tok.from p.tok.cur)) <;> simp

def rest (s : List Nat) : Parser := { tok := { mem := s } }

def SingleLaw : Prop :=
  SingleIs badSingleStatement ∧ (∀ g, SingleIs g → g = badSingleStatement) ∧
  ¬ SingleIs (fun p => (cstr (p.tok.from p.tok.cur)).any fun c => c ∉ [32, 9, 10, 12]) ∧
  ¬ SingleIs (fun p => badSingle false ((cstr (p.tok.from p.tok.cur)).takeWhile (· ≠ 35))) ∧
  ¬ SingleIs (fun p => badSingle false (cstr (p.tok.from p.tok.cur) |>.filter (· ≠ 13)))

theorem singleLaw_proven : SingleLaw := by
  refine ⟨single_is, fun g h => funext fun p => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [Bool.eq_iff_iff, h p, single_is p]
  · have := (h (rest [35, 97])).1 (by decide)
    rw [← single_is] at this; exact absurd this (by decide)
  · have := (h (rest [35, 10, 97])).2 (by rw [← single_is]; decide)
    exact absurd this (by decide)
  · have := (h (rest [13])).2 (by rw [← single_is]; decide)
    exact absurd this (by decide)

/-! ### `_PyPegen_run_parser_from_string` -/

abbrev RunFn := Make → Make → Nat → Parser → (Parser → Option Nat × Option Exn) → Int → Option (List Nat) → Option (Nat × Int) →
  Option (List Nat) → Option Nat × Option Exn

/-- `_PyPegen_run_parser_from_string`. The tokenizer is that of UTF-8 text with `PyCF_IGNORE_COOKIE` (bit 11), else that of a string of
bytes; it adds a last newline only for a file (rule 257). If it fails, its exception goes through `_PyTokenizer_raise_init_error` with the
file name, or is `MemoryError` if there is none. Else the parser of `_PyPegen_Parser_New` runs on it once and gives the result, with the
file name and the module, `barry_as_bdfl` from bit 22, the rule, the flags, no place for an error code, and the version of the grammar that
`cf_feature_version` says if bit 10 (`PyCF_ONLY_AST`) is set, else 15. Without memory for the parser it does not run. -/
def RunIs (f : RunFn) : Prop := ∀ utf8 string room g run rule file cf module,
  let bit := fun i => cf.any fun c => c.1.testBit i
  let made := (if bit 11 then utf8 else string) (decide (rule = 257))
  (∀ e, made = .error (some e) → f utf8 string room g run rule file cf module = (none, some (raiseInitError file e))) ∧
  (made = .error none → f utf8 string room g run rule file cf module = (none, some (mkExn "MemoryError" ""))) ∧
  ∀ tok, made = .ok tok →
    (room < 4 → f utf8 string room g run rule file cf module = (none, some (mkExn "MemoryError" ""))) ∧
    (4 ≤ room → f utf8 string room g run rule file cf module = run
      { tok := { tok with filename := file, module := module, barry := if bit 22 then 32 else 0, typeComments := bit 12 }
        tokens := [{}], size := 1, nKeywordLists := -1, startRule := rule, flags := computeParserFlags (cf.map (·.1))
        featureVersion := if bit 10 then (cf.map (·.2)).getD 0 else 15, typeIgnoreSize := 10 })

theorem barry_eq (cf : Option (Nat × Int)) : computeParserFlags (cf.map (·.1)) &&& 0x20 = if (cf.any fun c => c.1.testBit 22) = true then 32 else 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  cases cf with
  | none => simp [computeParserFlags]
  | some c =>
    rw [Nat.testBit_and, show (0x20 : Nat) = 2 ^ 5 from rfl, Nat.testBit_two_pow, Option.map_some, flags_is.2]
    by_cases h : (5 : Nat) = i
    · subst h
      cases hb : c.1.testBit 22 <;> simp [hb] <;> decide
    · cases hb : c.1.testBit 22 with
      | false => simp [h, hb]
      | true => simp only [h, decide_false, Bool.and_false, Option.any_some, hb, ite_true]
                exact ((Nat.testBit_two_pow (n := 5) (m := i)).trans (by simp [h])).symm

theorem types_eq (cf : Option (Nat × Int)) : (computeParserFlags (cf.map (·.1))).testBit 6 = cf.any fun c => c.1.testBit 12 := by
  cases cf with
  | none => decide
  | some c => rw [Option.map_some, flags_is.2]; simp

theorem run_is : RunIs runParserFromString := by
  intro utf8 string room g run rule file cf module bit made
  have hbit : ∀ i, (cf.any fun c => decide (c.1 &&& 2 ^ i ≠ 0)) = bit i := by
    intro i
    cases cf with
    | none => rfl
    | some c => simp only [Option.any_some, bit, and_pow, Bool.decide_eq_true]
  have h11 := hbit 11
  rw [show (2 : Nat) ^ 11 = 0x800 from rfl] at h11
  have hfv : versionOf cf = if bit 10 then (cf.map (·.2)).getD 0 else 15 := by
    cases cf with
    | none => rfl
    | some c =>
      have := and_pow c.1 10
      simp only [show (2 : Nat) ^ 10 = 0x400 from rfl] at this
      simp only [versionOf, this, bit, Option.any_some, Option.map_some, Option.getD_some]
  have key : runParserFromString utf8 string room g run rule file cf module = match made with
      | .error (some e) => (none, some (raiseInitError file e))
      | .error none => (none, some (mkExn "MemoryError" ""))
      | .ok tok => match parserNew room g { tok with barry := computeParserFlags (cf.map (·.1)) &&& 0x20, filename := file, module := module } rule
            (computeParserFlags (cf.map (·.1))) (if bit 10 then (cf.map (·.2)).getD 0 else 15) false with
        | .error t => (none, t.err)
        | .ok p => run p := by
    simp only [runParserFromString, h11, hfv, made]
    cases bit 11 <;> rfl
  refine ⟨fun e h => by rw [key, h], fun h => by rw [key, h], fun tok h => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · rw [key, h]
    have b := newP_is room g { tok with barry := computeParserFlags (cf.map (·.1)) &&& 0x20, filename := file, module := module } rule
      (computeParserFlags (cf.map (·.1))) (if bit 10 then (cf.map (·.2)).getD 0 else 15) false
    by_cases h0 : room = 0
    · simp only [b.2.1 h0]
    · simp only [b.2.2 (by omega) hr]
  · rw [key, h]
    have b := (newP_is room g { tok with barry := computeParserFlags (cf.map (·.1)) &&& 0x20, filename := file, module := module } rule
      (computeParserFlags (cf.map (·.1))) (if bit 10 then (cf.map (·.2)).getD 0 else 15) false).1 hr
    dsimp only
    rw [b]
    simp only [barry_eq, types_eq]
    rfl

/-- Wrong: the version of the grammar holds without `PyCF_ONLY_AST` too. -/
def runVersion : RunFn := fun a b room g run rule file cf m => runParserFromString a b room g run rule file (cf.map fun c => (c.1 ||| 0x400, c.2)) m
/-- Wrong: the cookie counts always. -/
def runCookie : RunFn := fun _ b room g run rule file cf m => runParserFromString b b room g run rule file cf m
/-- Wrong: an exception of the tokenizer comes out as it is. -/
def runRaw : RunFn := fun a b room g run rule file cf m =>
  runParserFromString a b room g run rule none cf m
/-- Wrong: the module is not passed on. -/
def runModule : RunFn := fun a b room g run rule file cf _ => runParserFromString a b room g run rule file cf none

def RunLaw : Prop :=
  RunIs runParserFromString ∧ (∀ g, RunIs g → g = runParserFromString) ∧ ¬ RunIs runVersion ∧ ¬ RunIs runCookie ∧ ¬ RunIs runRaw ∧
  ¬ RunIs runModule

theorem runLaw_proven : RunLaw := by
  let ok : Make := fun _ => .ok {}
  let bad (c : String) : Make := fun _ => .error (some (mkExn c ""))
  refine ⟨run_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext utf8 string room m run rule file cf module
    have a := h utf8 string room m run rule file cf module
    have b := run_is utf8 string room m run rule file cf module
    cases hm : (if (cf.any fun c => c.1.testBit 11) = true then utf8 else string) (decide (rule = 257)) with
    | error e =>
      cases e with
      | none => rw [a.2.1 hm, b.2.1 hm]
      | some e => rw [a.1 e hm, b.1 e hm]
    | ok tok =>
      by_cases hr : room < 4
      · rw [(a.2.2 tok hm).1 hr, (b.2.2 tok hm).1 hr]
      · rw [(a.2.2 tok hm).2 (by omega), (b.2.2 tok hm).2 (by omega)]
  · have h := ((h ok ok 4 {} (fun p => (some p.featureVersion.toNat, none)) 257 none (some (0, 3)) none).2.2 {} rfl).2 (by decide)
    exact absurd (congrArg (fun r => r.1) h) (by decide)
  · have h := (h (bad "A") (bad "B") 4 {} (fun _ => (none, none)) 257 none (some (0x800, 3)) none).1 (mkExn "A" "") rfl
    exact absurd h (by decide)
  · have h := (h (bad "ValueError") (bad "ValueError") 4 {} (fun _ => (none, none)) 257 (some [97]) none none).1 (mkExn "ValueError" "") rfl
    exact absurd h (by decide)
  · have h := ((h ok ok 4 {} (fun p => (p.tok.module.map List.length, none)) 257 none none (some [97])).2.2 {} rfl).2 (by decide)
    exact absurd (congrArg (fun r => r.1) h) (by decide)

end PyLean.PyGrammar.Support
