import PyLean.CoreLibs.GettextMod.Fail
import PyLean.CoreLibs.GettextMod.Lex
import PyLean.CoreLibs.GettextMod.Eval
import PyLean.CoreLibs.GettextMod.Rows

/-! The rows of the plural expressions: `_tokenize`, `_error`, `_parse` and `c2py`. -/

namespace PyLean.CoreLibs.GettextMod

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise)
open Tape (Val St view world)

/-- `\w` for ASCII only. -/
def asciiWord (c : Nat) : Bool := isDigit c || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95
theorem asciiWord_word : Word asciiWord := fun _ _ => rfl

/-! ### `_tokenize` -/

def IsTok (f : (Nat → Bool) → Str → List Tok) : Prop := ∀ word, Word word → ∀ s t, Lex word s t ↔ t = f word s
/-- The wrong ways: a newline is a space; an invalid token is the end; no `\b` after a number; `>` and `=` apart. -/
def tokNewline (word : Nat → Bool) (s : Str) : List Tok := tokenize word (s.map fun c => if c = 10 then 32 else c)
def tokEnd (word : Nat → Bool) (s : Str) : List Tok := (tokenize word s).map fun | .bad _ => .eof | t => t
def tokGlued (word : Nat → Bool) (s : Str) : List Tok :=
  if s.takeWhile isDigit ≠ [] then .num (s.takeWhile isDigit) :: tokenize word (s.dropWhile isDigit) else tokenize word s
def tokSplit (word : Nat → Bool) (s : Str) : List Tok := if s.take 1 = cs ">" then .op .gt :: tokenize word (s.drop 1) else tokenize word s
def TokenizeRow : Prop := IsTok tokenize ∧ ¬ IsTok tokNewline ∧ ¬ IsTok tokEnd ∧ ¬ IsTok tokGlued ∧ ¬ IsTok tokSplit
theorem not_tok {f : (Nat → Bool) → Str → List Tok} (s : Str) (h : f asciiWord s ≠ tokenize asciiWord s) : ¬ IsTok f := fun hf =>
  h ((lex_iff asciiWord_word s _).1 ((hf _ asciiWord_word s _).2 rfl))
theorem tokenizeRow_proven : TokenizeRow :=
  ⟨fun _ hw => lex_iff hw, not_tok (cs "n\nn") (by decide +kernel), not_tok (cs "n $") (by decide +kernel), not_tok (cs "1a") (by decide +kernel),
    not_tok (cs ">=") (by decide +kernel)⟩

/-! ### `_error` -/

def ErrorIs (value : Str) (e : PyExc) : Prop :=
  (value = [] → e = .valueError "unexpected end of plural form") ∧ (value ≠ [] → e = .valueError ("unexpected token in plural form: " ++ ofStr value))
def ErrorRow : Prop :=
  let Is (f : Str → PyExc) : Prop := ∀ v e, ErrorIs v e ↔ e = f v
  Is tokenError ∧ ¬ Is (fun v => .valueError ("unexpected token in plural form: " ++ ofStr v)) ∧ ¬ Is (fun _ => .valueError "unexpected end of plural form") ∧
  ¬ Is invalidErr
theorem errorRow_proven : ErrorRow := by
  have h : ∀ v e, ErrorIs v e ↔ e = tokenError v := by
    intro v e; unfold ErrorIs tokenError; by_cases c : v = [] <;> simp [c]
  exact ⟨h, fun g => absurd ((h [] _).1 ((g [] _).2 rfl)) (by decide +kernel), fun g => absurd ((h [110] _).1 ((g [110] _).2 rfl)) (by decide +kernel),
    fun g => absurd ((h [110] _).1 ((g [110] _).2 rfl)) (by decide +kernel)⟩

/-! ### `_parse` -/

/-- `_parse` with one thing wrong: 1 a comparison before a comparison gets no brackets; 2 operators group to the right; 3 `not` gets no brackets;
4 a condition after `?` gets none; 5 brackets are not checked. -/
def loopV (v : Nat) (rec : Int → List Tok → Py Out) (priority : Int) : Nat → Str → Nat → Tok → List Tok → Py (Str × Nat × Tok × List Tok)
  | 0, _, _, _, _ => .error .modelFuel
  | n + 1, r, j, .op o, l =>
    if (o.level : Int) < priority then .ok (r, j, .op o, l)
    else do
      let r := if v ≠ 1 ∧ (o.level = 3 ∨ o.level = 4) ∧ (j = 3 ∨ j = 4) then paren r else r
      let (right, t, l) ← rec (if v = 2 then o.level else o.level + 1) l
      loopV v rec priority n (r ++ cs " " ++ o.py ++ cs " " ++ right) o.level t l
  | _ + 1, r, j, t, l => .ok (r, j, t, l)
def parseV (v : Nat) : Nat → Int → List Tok → Py Out
  | 0, _, _ => .error recursionErr
  | n + 1, priority, l => do
    let (r, t, l) ← bangs [] l
    let (r, l) ← match t with
      | .lp => do
        let (s, t, l) ← parseV v n (-1) l
        if v = 5 ∨ t = .rp then .ok (r ++ paren s, l) else .error unbalancedErr
      | .n => .ok (r ++ t.text, l)
      | .num d => .ok (r ++ dec (value d), l)
      | t => .error (tokenError t.text)
    let r := if v ≠ 3 ∧ r.take 4 = cs "not " then paren r else r
    let (t, l) ← next l
    let (r, j, t, l) ← loopV v (parseV v n) priority (l.length + 1) r 100 t l
    let r := if j = priority ∧ priority = 4 then paren r else r
    if t = .quest ∧ priority ≤ 0 then do
      let (a, t, l) ← parseV v n 0 l
      if t ≠ .colon then .error (tokenError t.text) else do
        let (b, t, l) ← parseV v n (-1) l
        let r := a ++ cs " if " ++ r ++ cs " else " ++ b
        .ok (if v ≠ 4 ∧ priority = 0 then paren r else r, t, l)
    else .ok (r, t, l)

/-- For every priority that is passed and all tokens that `_tokenize` can give: with `n` nested calls allowed the outcome is that of `ParseIs`, or
RecursionError; it is that of `ParseIs` if `n` is above the number of tokens; and there is no other. The text of an expression is Python for the
same expression. -/
def IsParse (f : Nat → Int → List Tok → Py Out) : Prop :=
  ∀ n p l, Prio p → Ended l → (f n p l = .error recursionErr ∨ ParseIs p l (f n p l)) ∧ (l.length < n → ∀ r, ParseIs p l r ↔ r = f n p l)
def ParseRow : Prop :=
  IsParse parse ∧ (∀ l t e, Gram l t e → Reads 0 e.text e) ∧ ∀ v, v ∈ [1, 2, 3, 4, 5] → ¬ IsParse (parseV v)
theorem isParse : IsParse parse := fun n _ _ hp hl => ⟨parse_outcome n hp hl, fun h => parse_iff hp hl h⟩
theorem ended_lex {word : Nat → Bool} {s : Str} {t : List Tok} (h : Lex word s t) : Ended t := by
  induction h with
  | done => exact .inl rfl
  | space _ _ ih => exact ih
  | num _ _ _ _ ih => exact ended_append (ts := [_]) ih
  | n _ _ ih => exact ended_append (ts := [_]) ih
  | symbol _ _ _ ih => exact ended_append (ts := [_]) ih
  | word => exact .inr ⟨_, rfl⟩
  | char => exact .inr ⟨_, rfl⟩
theorem ended_tokenize {word : Nat → Bool} (hw : Word word) (s : Str) : Ended (tokenize word s) := ended_lex ((lex_iff hw s _).2 rfl)
theorem not_parse {f : Nat → Int → List Tok → Py Out} (s : Str) (h : f 20 (-1) (tokenize asciiWord s) ≠ parse 20 (-1) (tokenize asciiWord s))
    (hn : (tokenize asciiWord s).length < 20) : ¬ IsParse f := fun hf => by
  have he := ended_tokenize asciiWord_word s
  exact h (((isParse _ _ _ (.inl rfl) he).2 hn _).1 (((hf 20 _ _ (.inl rfl) he).2 hn _).2 rfl))
theorem parseRow_proven : ParseRow := by
  refine ⟨isParse, fun l t e h => (reads_text h).1.le (Nat.zero_le _) (pyLev_le (gram_lev h).2), fun v hv => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact not_parse (cs "n<2<3") (by decide +kernel) (by decide +kernel)
  · exact not_parse (cs "n<2<3") (by decide +kernel) (by decide +kernel)
  · exact not_parse (cs "!n+1") (by decide +kernel) (by decide +kernel)
  · exact not_parse (cs "n?n?1:2:3") (by decide +kernel) (by decide +kernel)
  · exact not_parse (cs "(n:") (by decide +kernel) (by decide +kernel)

/-! ### `c2py` -/

/-- What `func` gives for a compiled expression `e`: `n`, if it is no int, is what `_as_int` makes of it; then the value of `e`; then `int()`. -/
def func {σ V : Type} (W : World σ V) (N : Num σ V) (isInt : V → Bool) (toInt : V → EM σ V) (e : Ex) (n : V) : EM σ V := do
  let n ← if isInt n then pure n else asInt W 1 n
  let v ← e.py N n
  toInt v
def FuncIs {σ V : Type} (W : World σ V) (N : Num σ V) (isInt : V → Bool) (toInt : V → EM σ V) (e : Ex) (n : V) (s : σ) (r : Py V × σ) : Prop :=
  let body (n : V) (s : σ) : Prop := Then (e.py N n s) r fun v s => r = toInt v s
  (isInt n = true → body n s) ∧ (isInt n = false → ∃ m, AsIntIs W 1 n s m ∧ Then m r body)
theorem func_iff {σ V : Type} (W : World σ V) (N : Num σ V) (isInt : V → Bool) (toInt : V → EM σ V) (e : Ex) (n : V) (s : σ) (r : Py V × σ) :
    FuncIs W N isInt toInt e n s r ↔ r = func W N isInt toInt e n s := by
  haveI : DecidableEq V := fun _ _ => Classical.propDecidable _
  unfold FuncIs
  simp only [asInt_iff, exists_eq_left]
  have b : ∀ n s, (Then (e.py N n s) r fun v s => r = toInt v s) ↔ r = (e.py N n >>= toInt) s := fun n s => then_iff fun _ _ => Iff.rfl
  unfold func
  cases c : isInt n
  · simp only [Bool.false_eq_true, false_implies, true_implies, true_and, if_false]
    exact then_iff (m := asInt W 1 n) (f := fun n => e.py N n >>= toInt) fun _ _ => b _ _
  · simp only [Bool.true_eq_false, false_implies, true_implies, and_true, if_true]
    exact b _ _

/-- The outcome of `c2py(plural)`; `compile` is the exception of `exec` for a text, and `n` the number of nested calls that is allowed. -/
def C2pyIs (word : Nat → Bool) (n : Nat) (compile : Str → Option PyExc) (plural : Str) (r : Py Str) : Prop :=
  (1000 < plural.length → r = .error (.valueError "plural form expression is too long")) ∧
  (plural.length ≤ 1000 → ∃ l, Lex word plural l ∧
    (-- the parser needs more calls than there are
     (n ≤ l.length ∧ parse n (-1) l = .error recursionErr ∧ r = .error tooComplex) ∨
     (parse n (-1) l ≠ .error recursionErr ∧
      ((∃ ts e, l = ts ++ [.eof] ∧ Gram 0 ts e ∧ Reads 0 e.text e ∧
          (tooDeep 0 e.text = true → r = .error tooComplex) ∧
          (tooDeep 0 e.text = false → (compile e.text = none → r = .ok e.text) ∧ ∀ x, compile e.text = some x →
            r = .error (if x.className = "RecursionError" then tooComplex else x))) ∨
       -- a token after an expression that cannot go on with it
       (∃ ts e x rest, l = ts ++ x :: rest ∧ Gram 0 ts e ∧ x ≠ .eof ∧ ¬ continues x ∧ (∀ v, x ≠ .bad v) ∧ r = .error (refused x)) ∨
       (∃ ts x rest e, l = ts ++ x :: rest ∧ Stuck 0 ts x e ∧ r = .error e)))))

theorem refused_class (t : Tok) : (refused t).className ≠ "RecursionError" := by cases t <;> (simp only [refused]; try split) <;> exact (by decide +kernel : "ValueError" ≠ "RecursionError")
theorem stuck_class {l : Nat} {t : List Tok} {x : Tok} {e : PyExc} (h : Stuck l t x e) : e.className ≠ "RecursionError" := by
  induction h with
  | operand | invalid | colon => exact refused_class _
  | close => exact (by decide : "ValueError" ≠ "RecursionError")
  | _ => assumption
theorem lex_eof {word : Nat → Bool} {s : Str} {l : List Tok} (h : Lex word s l) : ∀ {ts rest}, l = ts ++ .eof :: rest → rest = [] := by
  have cons : ∀ {k : Tok} {t : List Tok}, k ≠ .eof → (∀ {ts rest}, t = ts ++ .eof :: rest → rest = []) → ∀ {ts rest}, k :: t = ts ++ .eof :: rest → rest = [] := by
    intro k t hk ih ts rest e
    cases ts with
    | nil => cases e; exact absurd rfl hk
    | cons _ ts => exact ih (List.cons.inj e).2
  have none : ∀ {k : Tok}, k ≠ .eof → ∀ {ts rest}, [k] = ts ++ .eof :: rest → rest = [] := fun hk => cons hk fun {ts rest} e => by cases ts <;> cases e
  induction h with
  | done =>
    intro ts rest e
    cases ts with
    | nil => cases e; rfl
    | cons _ ts => have := (List.cons.inj e).2; cases ts <;> cases this
  | space _ _ ih => exact ih
  | num _ _ _ _ ih => exact cons (k := .num _) nofun ih
  | n _ _ ih => exact cons (k := .n) nofun ih
  | symbol h _ _ ih => exact cons ((by decide +kernel : ∀ p ∈ symbols, p.2 ≠ .eof) _ h) ih
  | word => exact none (k := .bad _) nofun
  | char => exact none (k := .bad _) nofun

/-- `c2py` after the length is checked. -/
def rest (n : Nat) (compile : Str → Option PyExc) (l : List Tok) : Py Str := do
  let (r, t, _) ← parse n (-1) l
  if t.text ≠ [] then .error (tokenError t.text)
  else if tooDeep 0 r then .error tooComplex
  else match compile r with
    | some e => .error e
    | none => .ok r
def caught (r : Py Str) : Py Str := match r with
  | .error e => if e.className = "RecursionError" then .error tooComplex else .error e
  | .ok r => .ok r
theorem c2py_eq (word : Nat → Bool) (n : Nat) (compile : Str → Option PyExc) (s : Str) :
    c2py word n compile s = if s.length > 1000 then .error tooLong else caught (rest n compile (tokenize word s)) := rfl

theorem text_nil {t : Tok} (h : ∀ v, t ≠ .bad v) (hd : ∀ d, t = .num d → d ≠ []) : t.text = [] ↔ t = .eof := by
  cases t with
  | num d => exact ⟨fun h' => absurd h' (hd d rfl), nofun⟩
  | op o => cases o <;> exact ⟨nofun, nofun⟩
  | bad v => exact absurd rfl (h v)
  | eof => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _ => exact ⟨nofun, nofun⟩
theorem lex_num {word : Nat → Bool} {s : Str} {l : List Tok} (h : Lex word s l) : ∀ d, .num d ∈ l → d ≠ [] := by
  induction h with
  | done => intro d h; simp at h
  | space _ _ ih => exact ih
  | num h0 _ _ _ ih => intro d h; rcases List.mem_cons.1 h with h | h; · cases h; exact h0
                       · exact ih d h
  | n _ _ ih => intro d h; rcases List.mem_cons.1 h with h | h; · cases h
                · exact ih d h
  | symbol hk _ _ ih =>
    intro d h; rcases List.mem_cons.1 h with h | h
    · have := (by decide +kernel : ∀ p ∈ symbols, (match p.2 with | .num _ => false | _ => true) = true) _ hk
      rw [← h] at this; cases this
    · exact ih d h
  | word => intro d h; simp at h
  | char => intro d h; simp at h


/-- What `C2pyIs` says of the tokens. -/
def RestIs (n : Nat) (compile : Str → Option PyExc) (l : List Tok) (r : Py Str) : Prop :=
  (n ≤ l.length ∧ parse n (-1) l = .error recursionErr ∧ r = .error tooComplex) ∨
     (parse n (-1) l ≠ .error recursionErr ∧
      ((∃ ts e, l = ts ++ [.eof] ∧ Gram 0 ts e ∧ Reads 0 e.text e ∧
          (tooDeep 0 e.text = true → r = .error tooComplex) ∧
          (tooDeep 0 e.text = false → (compile e.text = none → r = .ok e.text) ∧ ∀ x, compile e.text = some x →
            r = .error (if x.className = "RecursionError" then tooComplex else x))) ∨
       (∃ ts e x rest, l = ts ++ x :: rest ∧ Gram 0 ts e ∧ x ≠ .eof ∧ ¬ continues x ∧ (∀ v, x ≠ .bad v) ∧ r = .error (refused x)) ∨
       (∃ ts x rest e, l = ts ++ x :: rest ∧ Stuck 0 ts x e ∧ r = .error e)))

theorem textAt_top (e : Ex) : e.textAt (-1) = e.text := by unfold Ex.textAt wrapAt; exact ite_eq_right (by omega)
theorem rest_ok {n : Nat} {compile : Str → Option PyExc} {l ts : List Tok} {e : Ex} {x : Tok} {rs : List Tok} (h : parse n (-1) l = .ok (e.textAt (-1), x, rs)) :
    caught (rest n compile l) = if x.text ≠ [] then caught (.error (tokenError x.text)) else if tooDeep 0 e.text then .error tooComplex else
      match compile e.text with | some e => caught (.error e) | none => .ok e.text := by
  rw [textAt_top] at h
  unfold rest
  rw [h]
  show caught (if x.text ≠ [] then _ else if tooDeep 0 e.text = true then _ else _) = _
  by_cases c : x.text ≠ []
  · rw [ite_eq_left c, ite_eq_left c]
  · rw [ite_eq_right c, ite_eq_right c]
    by_cases d : tooDeep 0 e.text = true
    · rw [ite_eq_left d, ite_eq_left d]; exact ite_eq_right (by decide +kernel)
    · rw [ite_eq_right d, ite_eq_right d]
      cases compile e.text <;> rfl

theorem rest_unique {word : Nat → Bool} {s : Str} {n : Nat} {compile : Str → Option PyExc} {l : List Tok} (hl : Lex word s l) {r : Py Str}
    (h : RestIs n compile l r) : r = caught (rest n compile l) := by
  have he := ended_lex hl
  have big : ∀ out, ParseIs (-1) l out → parse n (-1) l ≠ .error recursionErr → parse n (-1) l = out := fun out h1 h2 => by
    have own := (parse_outcome n (p := -1) (.inl rfl) he).resolve_left h2
    exact ((parse_iff (.inl rfl) he (Nat.lt_succ_self _) _).1 own).trans ((parse_iff (.inl rfl) he (Nat.lt_succ_self _) _).1 h1).symm
  rcases h with ⟨_, h1, h2⟩ | ⟨h0, ⟨ts, e, rfl, h1, _, h3, h4⟩ | ⟨ts, e, x, rs, rfl, h1, h2, h3, h4, rfl⟩ | ⟨ts, x, rs, e, rfl, h1, rfl⟩⟩
  · rw [h2]; unfold rest; rw [h1]; exact (ite_eq_left (by decide +kernel)).symm
  · have p := big _ (.inl ⟨ts, e, .eof, [], rfl, h1, ⟨nofun, nofun, nofun⟩, rfl⟩) h0
    rw [rest_ok (ts := ts) p, ite_eq_right (by decide)]
    by_cases d : tooDeep 0 e.text = true
    · rw [ite_eq_left d]; exact h3 d
    · rw [ite_eq_right d]
      have h4 := h4 (by simpa using d)
      rcases c : compile e.text with _ | x
      · exact h4.1 c
      · rw [h4.2 x c]; unfold caught; dsimp only; split <;> rfl
  · have p := big _ (.inl ⟨ts, e, x, rs, rfl, h1, ⟨h4, fun o c => absurd (c ▸ trivial) h3, fun c => absurd (c ▸ trivial) h3⟩, rfl⟩) h0
    have t : x.text ≠ [] := fun c => h2 ((text_nil h4 fun d hd => lex_num hl d (by simp [hd])).1 c)
    rw [rest_ok (ts := ts) p, ite_eq_left t, tokenError_eq h4]
    exact (ite_eq_right (refused_class x)).symm
  · have p := big _ (.inr ⟨ts, x, rs, e, rfl, h1, rfl⟩) h0
    unfold rest; rw [p]
    exact (ite_eq_right (stuck_class h1)).symm
theorem rest_holds {word : Nat → Bool} {s : Str} {n : Nat} {compile : Str → Option PyExc} {l : List Tok} (hl : Lex word s l) :
    RestIs n compile l (caught (rest n compile l)) := by
  have he := ended_lex hl
  by_cases h0 : parse n (-1) l = .error recursionErr
  · refine .inl ⟨Nat.le_of_not_lt fun h => parse_budget n (-1) l (.inl rfl) he h h0, h0, ?_⟩
    unfold rest; rw [h0]; exact ite_eq_left (by decide +kernel)
  refine .inr ⟨h0, ?_⟩
  rcases (parse_outcome n (p := -1) (.inl rfl) he).resolve_left h0 with ⟨ts, e, x, rs, e1, h1, h2, h3⟩ | ⟨ts, x, rs, e, e1, h1, h2⟩
  · have hx : ¬ continues x := by
      cases x <;> try exact id
      · rename_i o; intro _; have := h2.2.1 o rfl; have := o.level_pos; omega
      · intro _; have := h2.2.2 rfl; omega
    rw [rest_ok (ts := ts) h3]
    by_cases c : x = .eof
    · subst c
      cases lex_eof hl e1
      refine .inl ⟨ts, e, e1, h1, (reads_text h1).1.le (Nat.zero_le _) (pyLev_le (gram_lev h1).2), fun d => ?_, fun d => ⟨fun c => ?_, fun y c => ?_⟩⟩
      · rw [ite_eq_right (by decide), ite_eq_left d]
      · rw [ite_eq_right (by decide), ite_eq_right (by simp [d]), c]
      · rw [ite_eq_right (by decide), ite_eq_right (by simp [d]), c]
        unfold caught; dsimp only; split <;> rfl
    · have t : x.text ≠ [] := fun d => c ((text_nil h2.1 fun d hd => lex_num hl d (by simp [e1, hd])).1 d)
      refine .inr (.inl ⟨ts, e, x, rs, e1, h1, c, hx, h2.1, ?_⟩)
      rw [ite_eq_left t, tokenError_eq h2.1]
      exact ite_eq_right (refused_class x)
  · refine .inr (.inr ⟨ts, x, rs, e, e1, h1, ?_⟩)
    unfold rest; rw [h2]
    exact ite_eq_right (stuck_class h1)

theorem c2py_iff {word : Nat → Bool} (hw : Word word) (n : Nat) (compile : Str → Option PyExc) (s : Str) (r : Py Str) :
    C2pyIs word n compile s r ↔ r = c2py word n compile s := by
  have e : C2pyIs word n compile s r ↔ (1000 < s.length → r = .error tooLong) ∧ (s.length ≤ 1000 → ∃ l, Lex word s l ∧ RestIs n compile l r) := Iff.rfl
  rw [e, c2py_eq]
  by_cases c : s.length > 1000
  · rw [ite_eq_left c]; exact ⟨fun h => h.1 c, fun h => ⟨fun _ => h, fun h => by omega⟩⟩
  · rw [ite_eq_right c]
    have own := (lex_iff hw s _).2 rfl
    constructor
    · intro h
      obtain ⟨l, h1, h2⟩ := h.2 (by omega)
      cases (lex_iff hw s l).1 h1
      exact rest_unique h1 h2
    · rintro rfl
      exact ⟨fun h => absurd h c, fun _ => ⟨_, own, rest_holds own⟩⟩

def IsC2py (f : (Nat → Bool) → Nat → (Str → Option PyExc) → Str → Py Str) : Prop :=
  ∀ word, Word word → ∀ n compile s r, C2pyIs word n compile s r ↔ r = f word n compile s
/-- Wrong ways: the RecursionError passes; what comes after the expression is ignored; any depth; any length. -/
def c2pyRaw (word : Nat → Bool) (n : Nat) (compile : Str → Option PyExc) (s : Str) : Py Str := if s.length > 1000 then .error tooLong else rest n compile (tokenize word s)
def c2pyTail (word : Nat → Bool) (n : Nat) (compile : Str → Option PyExc) (s : Str) : Py Str :=
  if s.length > 1000 then .error tooLong else caught (match parse n (-1) (tokenize word s) with
    | .error e => .error e
    | .ok (r, _, _) => if tooDeep 0 r then .error tooComplex else match compile r with | some e => .error e | none => .ok r)
def c2pyDeep (word : Nat → Bool) (n : Nat) (compile : Str → Option PyExc) (s : Str) : Py Str :=
  if s.length > 1000 then .error tooLong else caught (match parse n (-1) (tokenize word s) with
    | .error e => .error e
    | .ok (r, t, _) => if t.text ≠ [] then .error (tokenError t.text) else match compile r with | some e => .error e | none => .ok r)
def c2pyLong (word : Nat → Bool) (n : Nat) (compile : Str → Option PyExc) (s : Str) : Py Str := caught (rest n compile (tokenize word s))
theorem not_c2py {f : (Nat → Bool) → Nat → (Str → Option PyExc) → Str → Py Str} (n : Nat) (s : Str)
    (h : f asciiWord n (fun _ => none) s ≠ c2py asciiWord n (fun _ => none) s) : ¬ IsC2py f := fun hf =>
  h ((c2py_iff asciiWord_word n _ s _).1 ((hf _ asciiWord_word n _ s _).2 rfl))

/-- The function that `c2py` returns, run on the scripted objects. -/
def flip : Op → Option Op
  | .eq => some .eq | .ne => some .ne | .lt => some .gt | .gt => some .lt | .le => some .ge | .ge => some .le | _ => none
def tapeNum : Num St Val where
  int n := Val.int n
  bool b := Val.int (if b then 1 else 0)
  truth | .int n => n ≠ 0 | .obj k => k % 2 = 1 | .str s => s ≠ "" | .none => false
  binop o a b := match a, b with
    | .int m, .int n => match intOp o m n with | .ok k => pure (.int k) | .error e => raise e
    | .obj _, b => Tape.op s!"{a.show} {ofStr o.text} {b.show}"
    -- Python asks the second operand with the comparison turned round
    | a, b => match flip o with
      | some f => Tape.op s!"{b.show} {ofStr f.text} {a.show}"
      | none => Tape.op s!"{a.show} {ofStr o.text} {b.show}"
def tapeInt : Val → Bool | .int _ => true | _ => false
def toInt (v : Val) : EM St Val := match v with
  | .int n => pure (.int n)
  | .obj k => do match ← Tape.op s!"int S{k}" with | .int n => pure (.int n) | _ => raise (.typeError "~")
  | _ => raise (.typeError "~")
def IsFunc (f : {σ V : Type} → World σ V → Num σ V → (V → Bool) → (V → EM σ V) → Ex → V → EM σ V) : Prop :=
  ∀ (σ V : Type) (W : World σ V) (N : Num σ V) isInt toInt e n s r, FuncIs W N isInt toInt e n s r ↔ r = f W N isInt toInt e n s
def funcRaw {σ V : Type} (_ : World σ V) (N : Num σ V) (_ : V → Bool) (toInt : V → EM σ V) (e : Ex) (n : V) : EM σ V := do let v ← e.py N n; toInt v
def funcNoInt {σ V : Type} (W : World σ V) (N : Num σ V) (isInt : V → Bool) (_ : V → EM σ V) (e : Ex) (n : V) : EM σ V := do
  let n ← if isInt n then pure n else asInt W 1 n
  e.py N n
def funcLate {σ V : Type} (W : World σ V) (N : Num σ V) (isInt : V → Bool) (toInt : V → EM σ V) (e : Ex) (n : V) : EM σ V := do
  let n ← if isInt n then pure n else asInt2 W 1 n
  let v ← e.py N n
  toInt v
theorem not_func {f : {σ V : Type} → World σ V → Num σ V → (V → Bool) → (V → EM σ V) → Ex → V → EM σ V} (e : Ex) (n : Val) (t : List (Except Nat Val))
    (h : view (f world tapeNum tapeInt toInt e n { tape := t }) ≠ view (func world tapeNum tapeInt toInt e n { tape := t })) : ¬ IsFunc f := fun hf =>
  h (congrArg view ((func_iff world tapeNum tapeInt toInt e n _ _).1 ((hf _ _ world tapeNum tapeInt toInt e n { tape := t } _).2 rfl)))

def C2pyRow : Prop :=
  (IsC2py c2py ∧ ¬ IsC2py c2pyRaw ∧ ¬ IsC2py c2pyTail ∧ ¬ IsC2py c2pyDeep ∧ ¬ IsC2py c2pyLong) ∧
  (IsFunc func ∧ ¬ IsFunc funcRaw ∧ ¬ IsFunc funcNoInt ∧ ¬ IsFunc funcLate)
theorem c2pyRow_proven : C2pyRow :=
  ⟨⟨fun _ hw => c2py_iff hw, not_c2py 1 (cs "(n)") (by decide +kernel), not_c2py 9 (cs "n n") (by decide +kernel),
    not_c2py 40 (List.replicate 21 40 ++ cs "n" ++ List.replicate 21 41) (by decide +kernel), not_c2py 3 (List.replicate 1001 32 ++ cs "n") (by decide +kernel)⟩,
   ⟨fun _ _ W N i t e n s r => func_iff W N i t e n s r, not_func .n (.obj 1) [] (by decide +kernel), not_func .n (.obj 1) [] (by decide +kernel),
    not_func .n .none [] (by decide +kernel)⟩⟩

end PyLean.CoreLibs.GettextMod
