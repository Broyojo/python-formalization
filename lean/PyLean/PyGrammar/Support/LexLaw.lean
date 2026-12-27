import PyLean.PyGrammar.Support.TokLaw

/-!
What `contains_null_bytes`, `tok_backup`, `lookahead`, `verify_end_of_number`, `tok_decimal_tail` and `tok_continuation_line` do, for
every state and every `tok->underflow`, and functions that differ from them.

`Reads U s w s'` says that successive calls of `tok_nextc` from `s` give the characters `w` (`EOF` included) and end in `s'`; it covers
line ends, the end of the input and errors while reading. `Line s w` is the ordinary case, where the bytes `w` are already in the buffer.
-/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (E_OK E_EOF E_ERROR E_LINECONT isIdChar isDigit EOF)

def Reads (U : Underflow) : Tok → List Int → Tok → Prop
  | s, [], s' => s' = s
  | s, c :: w, s' => (nextc U s).1 = c ∧ Reads U (nextc U s).2 w s'

/-- `cur` and `col_offset`, `n` bytes further. -/
def adv (s : Tok) (n : Nat) : Tok := { s with cur := s.cur + n, col := s.col + n }

/-- The bytes `w` come next in the buffer, and the column stays an `int`. -/
def Line (s : Tok) (w : List Nat) : Prop :=
  s.cur + w.length ≤ s.inp ∧ 0 ≤ s.col ∧ s.col + w.length ≤ 2147483647 ∧ ∀ i, (h : i < w.length) → s.at (s.cur + i) = w[i]

theorem adv_adv (s : Tok) (a b : Nat) : adv (adv s a) b = adv s (a + b) := by
  simp only [adv]; congr 1 <;> omega

theorem line_cons (U : Underflow) {s : Tok} {c : Nat} {w : List Nat} (h : Line s (c :: w)) :
    nextc U s = ((c : Int), adv s 1) ∧ Line (adv s 1) w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [List.length_cons] at h1 h3 h4
  have hc : s.at s.cur = c := h4 0 (by omega)
  refine ⟨?_, ⟨by simp only [adv]; omega, by simp only [adv]; omega, by simp only [adv]; omega, fun i hi => ?_⟩⟩
  · have : ¬ (s.col % 4294967296 ≥ 2147483647) := by omega
    rw [nextc, ite_eq_left (by omega), nextFast, ite_eq_right this, hc]; rfl
  · have := h4 (i + 1) (by omega)
    simpa [adv, Tok.at, Nat.add_comm, Nat.add_left_comm] using this

theorem line_reads (U : Underflow) : ∀ {w : List Nat} {s : Tok}, Line s w → Reads U s (w.map Int.ofNat) (adv s w.length)
  | [], s, _ => by simp [Reads, adv]
  | c :: w, s, h => by
    have ⟨a, b⟩ := line_cons U h
    simp only [List.map_cons, Reads, a]
    refine ⟨rfl, ?_⟩
    have := line_reads U b
    rwa [adv_adv, Nat.add_comm] at this

theorem at_lt (s : Tok) (i : Nat) : s.at i < 256 := Nat.mod_lt _ (by decide)

theorem backup_adv {s : Tok} {c : Nat} {w : List Nat} (hb : s.buf ≤ s.cur) (h : Line s (c :: w)) : backup (adv s 1) c = .ok s := by
  have hc : s.at s.cur = c := h.2.2.2 0 (by simp)
  have hl := at_lt s s.cur
  have h1 : ((c : Nat) : Int) ≠ EOF := by simp only [EOF]; omega
  have h2 : ({ adv s 1 with cur := (adv s 1).cur - 1 } : Tok).at (adv s 1).cur.pred = c := by simpa [adv, Tok.at] using hc
  rw [backup, ite_eq_left h1, ite_eq_right (by simp only [adv]; omega)]
  simp only [adv, Nat.add_sub_cancel]
  have h3 : (({ s with cur := s.cur, col := s.col + ((1 : Nat) : Int) } : Tok).at s.cur : Int) = (c : Int) % 256 := by
    have : ({ s with cur := s.cur, col := s.col + ((1 : Nat) : Int) } : Tok).at s.cur = c := hc
    rw [this]; omega
  rw [ite_eq_right (by simpa using h3)]
  congr 1
  cases s; simp

theorem line_app {s : Tok} : ∀ {a b : List Nat}, Line s (a ++ b) → Line s a := by
  intro a b h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [List.length_append] at h1 h3 h4
  refine ⟨by omega, h2, by omega, fun i hi => ?_⟩
  rw [h4 i (by omega), List.getElem_append_left hi]

/-! ### `contains_null_bytes` -/

def NullIs (f : Tok → Nat → Nat → Bool) : Prop := ∀ s str size, f s str size = true ↔ ∃ i, i < size ∧ s.at (str + i) = 0

theorem memchr_is (s : Tok) (c : Nat) : ∀ n p, (memchr s p c n).isSome = true ↔ ∃ i, i < n ∧ s.at (p + i) = c
  | 0, p => by simp [memchr]
  | n + 1, p => by
    rw [memchr]
    by_cases h : s.at p = c
    · simp only [h, ite_true, Option.isSome_some, true_iff]; exact ⟨0, by omega, h⟩
    · rw [ite_eq_right h, memchr_is s c n]
      constructor
      · rintro ⟨i, hi, e⟩; exact ⟨i + 1, by omega, by rw [← e]; congr 1; omega⟩
      · rintro ⟨i, hi, e⟩
        cases i with
        | zero => exact absurd e h
        | succ i => exact ⟨i, by omega, by rw [← e]; congr 1; omega⟩

def exNull : Tok := { mem := [97, 0, 98] }

def NullLaw : Prop :=
  NullIs containsNull ∧ (∀ g, NullIs g → g = containsNull) ∧
  ¬ NullIs (fun s p n => containsNull s p (n - 1)) ∧ ¬ NullIs (fun s p n => containsNull s p (n + 1)) ∧
  ¬ NullIs (fun s p _ => s.at p = 0) ∧ ¬ NullIs (fun s p n => containsNull s (p + 1) n)

theorem nullLaw_proven : NullLaw := by
  have h0 : NullIs containsNull := fun s p n => memchr_is s 0 n p
  refine ⟨h0, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext s p n; exact Bool.eq_iff_iff.2 ((h s p n).trans (h0 s p n).symm)
  · exact absurd ((h exNull 0 2).2 ⟨1, by decide, by decide⟩) (by decide)
  · obtain ⟨i, hi, e⟩ := (h exNull 0 1).1 (by decide)
    obtain rfl : i = 0 := by omega
    exact absurd e (by decide)
  · exact absurd ((h exNull 0 2).2 ⟨1, by decide, by decide⟩) (by decide)
  · exact absurd ((h exNull 1 1).2 ⟨0, by decide, by decide⟩) (by decide)

/-! ### `tok_backup` -/

/-- `EOF` is not given back. Otherwise the process ends if there is nothing before `cur` or if the byte there is another one; else `cur`
and `col_offset` go back by one, `inp`, `lineno` and all else staying. So it undoes a `tok_nextc` that stays on the line. -/
def BackupIs (f : Tok → Int → R Tok) : Prop :=
  (∀ s, f s (-1) = .ok s) ∧
  (∀ s c, c ≠ -1 → s.cur ≤ s.buf → f s c = .error "tokenizer beginning of buffer") ∧
  (∀ s c, c ≠ -1 → s.buf < s.cur → (s.at (s.cur - 1) : Int) ≠ c % 256 → f s c = .error "tok_backup: wrong character") ∧
  (∀ s c, c ≠ -1 → s.buf < s.cur → (s.at (s.cur - 1) : Int) = c % 256 → f s c = .ok { s with cur := s.cur - 1, col := s.col - 1 }) ∧
  ∀ U s c w, s.buf ≤ s.cur → Line s (c :: w) → f (nextc U s).2 (nextc U s).1 = .ok s

def backupNoCol (s : Tok) (c : Int) : R Tok := (backup s c).map fun t => { t with col := s.col }
def backupNoCheck (s : Tok) (c : Int) : R Tok := .ok (if c = -1 then s else { s with cur := s.cur - 1, col := s.col - 1 })
def backupEof (s : Tok) (_ : Int) : R Tok := .ok { s with cur := s.cur - 1, col := s.col - 1 }

def BackupLaw : Prop :=
  BackupIs backup ∧ (∀ g, BackupIs g → g = backup) ∧ ¬ BackupIs backupNoCol ∧ ¬ BackupIs backupNoCheck ∧ ¬ BackupIs backupEof

theorem backup_is : BackupIs backup := by
  refine ⟨fun s => by simp [backup, EOF], fun s c hc h => by simp [backup, EOF, hc, h], fun s c hc h e => ?_, fun s c hc h e => ?_,
    fun U s c w hb h => ?_⟩
  · have e : ((({ s with cur := s.cur - 1 } : Tok).at (s.cur - 1) : Nat) : Int) ≠ c % 256 := e
    simp only [backup, EOF]
    rw [ite_eq_left hc, ite_eq_right (by omega), ite_eq_left e]
  · have e : ¬ ((({ s with cur := s.cur - 1 } : Tok).at (s.cur - 1) : Nat) : Int) ≠ c % 256 := fun k => k e
    simp only [backup, EOF]
    rw [ite_eq_left hc, ite_eq_right (by omega), ite_eq_right e]
  · rw [(line_cons U h).1]; exact backup_adv hb h

def okTok : R Tok → Option (Nat × Int)
  | .ok s => some (s.cur, s.col)
  | .error _ => none

theorem backupLaw_proven : BackupLaw := by
  refine ⟨backup_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext s c
    by_cases hc : c = -1
    · subst hc; rw [h.1, backup_is.1]
    · by_cases hb : s.cur ≤ s.buf
      · rw [h.2.1 s c hc hb, backup_is.2.1 s c hc hb]
      · by_cases e : (s.at (s.cur - 1) : Int) = c % 256
        · rw [h.2.2.2.1 s c hc (by omega) e, backup_is.2.2.2.1 s c hc (by omega) e]
        · rw [h.2.2.1 s c hc (by omega) e, backup_is.2.2.1 s c hc (by omega) e]
  · exact absurd (congrArg okTok (h.2.2.2.1 exLine 97 (by decide) (by decide) (by decide))) (by decide)
  · exact absurd (congrArg okTok (h.2.2.1 exLine 98 (by decide) (by decide) (by decide))) (by decide)
  · exact absurd (congrArg okTok (h.1 exLine)) (by decide)

/-! ### `lookahead` -/

abbrev LookFn := Underflow → Tok → List Nat → R (Bool × Tok)

/-- What the end of the loop does with the character `r` read last, after `seen`: all are given back, last first. -/
def giveBack (r : Int × Tok) (seen : List Nat) (res : Bool) : R (Bool × Tok) :=
  backup r.2 r.1 >>= fun s => unread s seen >>= fun s => .ok (res, s)

/-- `lookahead(tok, test)`. The characters are read while they agree with `test`; the answer is 1 when all of `test` came and the
character after it cannot be part of an identifier; everything read is given back, also after an `EOF`. In the line (second part): the
answer tells whether the text goes on with `test` and then no identifier character, and the state is the same as before. -/
def LookIs (f : LookFn) : Prop :=
  (∀ U s test k s1, k ≤ test.length → Reads U s ((test.take k).map Int.ofNat) s1 →
    (∀ t : Nat, test[k]? = some t → (nextc U s1).1 ≠ (t : Int)) →
    f U s test = giveBack (nextc U s1) (test.take k).reverse (decide (k = test.length) && !isIdChar (nextc U s1).1)) ∧
  ∀ U s test rest, s.buf ≤ s.cur → Line s rest → test.length < rest.length →
    f U s test = .ok (test.isPrefixOf rest && !isIdChar (rest.getD test.length 0 : Nat), s)

theorem look_general (U : Underflow) : ∀ (test : List Nat) (s : Tok) (seen : List Nat) (k : Nat) (s1 : Tok), k ≤ test.length →
    Reads U s ((test.take k).map Int.ofNat) s1 → (∀ t : Nat, test[k]? = some t → (nextc U s1).1 ≠ (t : Int)) →
    lookLoop U s test seen = giveBack (nextc U s1) ((test.take k).reverse ++ seen) (decide (k = test.length) && !isIdChar (nextc U s1).1)
  | [], s, seen, k, s1, hk, hr, _ => by
    obtain rfl : k = 0 := by simpa using hk
    obtain rfl : s1 = s := hr
    simp [lookLoop, giveBack]
  | t :: ts, s, seen, 0, s1, _, hr, hn => by
    obtain rfl : s1 = s := hr
    have := hn t rfl
    rw [lookLoop]
    simp [this, giveBack]
  | t :: ts, s, seen, k + 1, s1, hk, hr, hn => by
    simp only [List.take_succ_cons, List.map_cons, Reads] at hr
    rw [lookLoop]
    have h1 : (nextc U s).1 = (t : Int) := hr.1
    simp only [h1, ite_true]
    rw [look_general U ts _ (t :: seen) k s1 (by simpa using hk) hr.2 (fun x hx => hn x (by simpa using hx))]
    simp

theorem look_line (U : Underflow) (s0 : Tok) : ∀ (test rest : List Nat) (s : Tok) (seen : List Nat), unread s seen = .ok s0 →
    s.buf ≤ s.cur → Line s rest → test.length < rest.length →
    lookLoop U s test seen = .ok (test.isPrefixOf rest && !isIdChar (rest.getD test.length 0 : Nat), s0)
  | _, [], _, _, _, _, _, h => by simp at h
  | [], c :: rest, s, seen, hu, hb, hl, _ => by
    simp only [lookLoop, (line_cons U hl).1, backup_adv hb hl]
    show (unread s seen >>= _) = _
    rw [hu]; simp [bind, Except.bind]
  | t :: ts, c :: rest, s, seen, hu, hb, hl, h => by
    rw [lookLoop, (line_cons U hl).1]
    by_cases e : c = t
    · subst e
      simp only [ite_true]
      have hu' : unread (adv s 1) (c :: seen) = .ok s0 := by
        rw [unread, backup_adv hb hl]; exact hu
      rw [look_line U s0 ts rest _ _ hu' (by simp only [adv]; omega) (line_cons U hl).2 (by simpa using h)]
      simp
    · have e' : ¬ ((c : Int) = (t : Int)) := by omega
      simp only [e', ite_false, backup_adv hb hl]
      show (unread s seen >>= _) = _
      rw [hu]
      simp [bind, Except.bind, Ne.symm e]

theorem look_is : LookIs lookahead :=
  ⟨fun U s test k s1 hk hr hn => by have := look_general U test s [] k s1 hk hr hn; simpa [lookahead] using this,
    fun U s test rest hb hl h => look_line U s test rest s [] rfl hb hl h⟩

theorem look_stops (U : Underflow) : ∀ (test : List Nat) (s : Tok), ∃ k s1, k ≤ test.length ∧ Reads U s ((test.take k).map Int.ofNat) s1 ∧
    ∀ t : Nat, test[k]? = some t → (nextc U s1).1 ≠ (t : Int)
  | [], s => ⟨0, s, Nat.le_refl _, rfl, by simp⟩
  | t :: ts, s => by
    by_cases h : (nextc U s).1 = (t : Int)
    · obtain ⟨k, s1, h1, h2, h3⟩ := look_stops U ts (nextc U s).2
      exact ⟨k + 1, s1, by simpa using h1, ⟨h, h2⟩, by simpa using h3⟩
    · exact ⟨0, s, Nat.zero_le _, rfl, by simpa using h⟩

/-- Wrong: a longer word counts. -/
def lookPrefix : LookFn := fun U s test => (lookahead U s test).map fun r =>
  (r.1 || test.isPrefixOf (s.bytes s.cur test.length), r.2)
/-- Wrong: what was read is not given back. -/
def lookEat : LookFn := fun U s test => (lookahead U s test).map fun r => (r.1, if r.1 then adv r.2 test.length else r.2)
/-- Wrong: only the first character is compared. -/
def lookOne : LookFn := fun U s test => lookahead U s (test.take 1)

def noMore : Underflow := fun s => (false, { s with done := E_EOF })
def exAnd (w : List Nat) : Tok := { mem := 97 :: w, cur := 1, inp := w.length + 1, col := 1 }
theorem exAnd_line {w : List Nat} (h : w.length < 1000) (hb : ∀ x ∈ w, x < 256) : Line (exAnd w) w := by
  refine ⟨by simp [exAnd]; omega, by simp [exAnd], by simp [exAnd]; omega, fun i hi => ?_⟩
  have := hb _ (List.getElem_mem hi)
  have e : 1 + i = i + 1 := by omega
  simp [exAnd, Tok.at, e, hi]; omega

def okLook : R (Bool × Tok) → Option (Bool × Nat)
  | .ok r => some (r.1, r.2.cur)
  | .error _ => none

def LookLaw : Prop :=
  LookIs lookahead ∧ (∀ g, LookIs g → g = lookahead) ∧ ¬ LookIs lookPrefix ∧ ¬ LookIs lookEat ∧ ¬ LookIs lookOne

theorem lookLaw_proven : LookLaw := by
  refine ⟨look_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext U s test
    obtain ⟨k, s1, h1, h2, h3⟩ := look_stops U test s
    rw [h.1 U s test k s1 h1 h2 h3, look_is.1 U s test k s1 h1 h2 h3]
  · exact absurd (congrArg okLook (h.2 noMore (exAnd [110, 100, 120, 10]) [110, 100] _ (by decide) (exAnd_line (by decide) (by decide))
      (by decide))) (by decide)
  · exact absurd (congrArg okLook (h.2 noMore (exAnd [110, 100, 32, 10]) [110, 100] _ (by decide) (exAnd_line (by decide) (by decide))
      (by decide))) (by decide)
  · exact absurd (congrArg okLook (h.2 noMore (exAnd [110, 32, 100, 10]) [110, 100] _ (by decide) (exAnd_line (by decide) (by decide))
      (by decide))) (by decide)

/-! ### `verify_end_of_number` -/

abbrev VerifyFn := Underflow → Filter → Tok → Int → String → R (Bool × Tok)

/-- What follows the first letter of `and`, `else`, `for`, `or` and `not`. -/
def tailOf (c : Int) : Option (List Nat) :=
  if c = 97 then some [110, 100] else if c = 101 then some [108, 115, 101] else if c = 102 then some [111, 114]
  else if c = 111 then some [114] else if c = 110 then some [111, 116] else none

/-- Does the letter `c` with the text `rest` after it start one of these keywords, as a whole word, or `if`, `in` or `is`, which are
taken without looking at the character after them? -/
def keywordAt (c : Int) (rest : List Nat) : Bool :=
  if c = 105 then [102, 110, 115].contains (rest.headD 0)
  else match tailOf c with
    | some t => t.isPrefixOf rest && !isIdChar (rest.getD t.length 0 : Nat)
    | none => false

/-- The state with the character `c` before `cur` given back. -/
def back1 (s : Tok) : Tok := { s with cur := s.cur - 1, col := s.col - 1 }

/-- `verify_end_of_number(tok, c, kind)`. First part, every case: with `tok_extra_tokens` nothing is checked; the keyword is looked for by
`lookahead` (or by one character after `i`); found, `c` is given back, `SyntaxWarning: invalid <kind> literal` is given, and `c` is read
again unless the warning raised; not found, an ASCII identifier character `c` is given back and is a `SyntaxError` there; anything else
is fine. Second part, when the text after `c` is in the buffer: which of these it is, from the text alone, and the exact state. -/
def VerifyIs (f : VerifyFn) : Prop :=
  (∀ U W s c kind, s.extra = true → f U W s c kind = .ok (true, s)) ∧
  (∀ U W s c kind, s.extra = false → f U W s c kind =
    (match tailOf c with
      | some t => lookahead U s t
      | none => if c = 105 then (backup (nextc U s).2 (nextc U s).1).map fun t => ([102, 110, 115].contains (nextc U s).1, t)
          else .ok (false, s)) >>= fun p =>
    if p.1 then backup p.2 c >>= fun t =>
      let w := parserWarn W t "SyntaxWarning" (litMsg kind)
      if w.1 = 0 then .ok (true, (nextc U w.2).2) else .ok (false, w.2)
    else if c < 128 ∧ isIdChar c = true then backup p.2 c >>= fun t => .ok (false, (syntaxerror t (litMsg kind)).2)
    else .ok (true, p.2)) ∧
  ∀ U W s (c : Nat) kind rest, s.extra = false → s.buf < s.cur → s.at (s.cur - 1) = c → Line s rest → 0 < s.col →
    ((tailOf c).getD []).length < rest.length →
    let w := parserWarn W (back1 s) "SyntaxWarning" (litMsg kind)
    f U W s c kind =
      if keywordAt c rest then (if w.1 = 0 then .ok (true, { s with warns := w.2.warns }) else .ok (false, w.2))
      else if c < 128 ∧ isIdChar c = true then .ok (false, (syntaxerror (back1 s) (litMsg kind)).2)
      else .ok (true, s)

theorem contains3 (x : Int) : [102, 110, 115].contains x = (decide (x = 102) || decide (x = 110) || decide (x = 115)) := by
  by_cases h1 : x = 102 <;> by_cases h2 : x = 110 <;> by_cases h3 : x = 115 <;> simp_all

theorem contains3N (x : Nat) : [102, 110, 115].contains x = (decide (x = 102) || decide (x = 110) || decide (x = 115)) := by
  by_cases h1 : x = 102 <;> by_cases h2 : x = 110 <;> by_cases h3 : x = 115 <;> simp_all

theorem verify_general (U : Underflow) (W : Filter) (s : Tok) (c : Int) (kind : String) (hx : s.extra = false) :
    verifyEnd U W s c kind =
    (match tailOf c with
      | some t => lookahead U s t
      | none => if c = 105 then (backup (nextc U s).2 (nextc U s).1).map fun t => ([102, 110, 115].contains (nextc U s).1, t)
          else .ok (false, s)) >>= fun p =>
    if p.1 then backup p.2 c >>= fun t =>
      let w := parserWarn W t "SyntaxWarning" (litMsg kind)
      if w.1 = 0 then .ok (true, (nextc U w.2).2) else .ok (false, w.2)
    else if c < 128 ∧ isIdChar c = true then backup p.2 c >>= fun t => .ok (false, (syntaxerror t (litMsg kind)).2)
    else .ok (true, p.2) := by
  rw [verifyEnd, ite_eq_right (by simp [hx])]
  congr 1
  · unfold tailOf
    by_cases h1 : c = 97; · simp [h1]
    by_cases h2 : c = 101; · simp [h2]
    by_cases h3 : c = 102; · simp [h3]
    by_cases h4 : c = 105
    · subst h4
      simp only [show ¬ ((105 : Int) = 97) by decide, show ¬ ((105 : Int) = 101) by decide, show ¬ ((105 : Int) = 102) by decide,
        show ¬ ((105 : Int) = 111) by decide, show ¬ ((105 : Int) = 110) by decide, ite_false, ite_true]
      cases backup (nextc U s).2 (nextc U s).1 <;>
        simp only [contains3, bind, Except.bind, Except.map]
    by_cases h5 : c = 111; · simp [h5]
    by_cases h6 : c = 110; · simp [h6]
    simp [h1, h2, h3, h4, h5, h6]
  · funext p
    by_cases hp : p.1 = true
    · simp only [hp, ite_true]
      congr 1; funext t
      by_cases hw : (parserWarn W t "SyntaxWarning" (litMsg kind)).1 = 0 <;> simp [hw]
    · simp [hp]

theorem parserWarn_ok {W : Filter} {s : Tok} {cat msg : String} (h : (parserWarn W s cat msg).1 = 0) :
    (parserWarn W s cat msg).2 = { s with warns := (parserWarn W s cat msg).2.warns } := by
  have p := parserWarn_is W s cat msg
  by_cases hr : s.reportWarnings = true
  · cases hw : W s.warns (warnOf s cat msg) with
    | none => rw [(p.2 hr).1 hw]
    | some e =>
      exfalso
      have p := (p.2 hr).2 e hw
      by_cases hc : e.isA cat = true
      · by_cases hd : s.done = E_ERROR
        · rw [p.2.2 hc hd] at h; simp at h
        · rw [p.2.1 hc hd] at h; simp at h
      · rw [p.1 (by simpa using hc)] at h; simp at h
  · rw [p.1 (by simpa using hr)]

theorem backup_back1 {s : Tok} {c : Nat} (hb : s.buf < s.cur) (hc : s.at (s.cur - 1) = c) : backup s c = .ok (back1 s) := by
  have hl := at_lt s (s.cur - 1)
  exact backup_is.2.2.2.1 s c (by omega) hb (by rw [hc]; omega)

theorem reread (U : Underflow) {s : Tok} {c : Nat} (hb : s.buf < s.cur) (hc : s.at (s.cur - 1) = c) (h0 : 0 < s.col)
    (h1 : s.col ≤ 2147483647) (hi : s.cur ≤ s.inp) (ws : List Warn) :
    (nextc U { back1 s with warns := ws }).2 = { s with warns := ws } := by
  have e1 : ¬ ((s.col - 1) % 4294967296 ≥ 2147483647) := by omega
  have e2 : s.cur - 1 ≠ s.inp := by omega
  simp only [nextc, back1, e2, ne_eq, not_false_eq_true, ite_true, nextFast, e1, ite_false]
  have a : s.col - 1 + 1 = s.col := by omega
  have b : s.cur - 1 + 1 = s.cur := by omega
  rw [a, b]

theorem verify_is : VerifyIs verifyEnd := by
  refine ⟨fun U W s c kind h => by simp [verifyEnd, h], fun U W s c kind h => verify_general U W s c kind h, ?_⟩
  intro U W s c kind rest hx hb hc hl h0 ht w
  rw [verify_general U W s c kind hx]
  have hfirst : (match tailOf (c : Int) with
      | some t => lookahead U s t
      | none => if (c : Int) = 105 then (backup (nextc U s).2 (nextc U s).1).map fun t => ([102, 110, 115].contains (nextc U s).1, t)
          else .ok (false, s)) = .ok (keywordAt c rest, s) := by
    unfold keywordAt
    cases h : tailOf (c : Int) with
    | some t =>
      have h5 : ¬ ((c : Int) = 105) := by intro e; rw [e] at h; simp [tailOf] at h
      rw [h] at ht
      simp only [h5, ite_false]
      exact look_is.2 U s t rest (by omega) hl ht
    | none =>
      by_cases h5 : (c : Int) = 105
      · simp only [h5, ite_true]
        cases rest with
        | nil => simp at ht
        | cons d rest =>
          rw [(line_cons U hl).1, backup_adv (by omega) hl]
          have e1 : decide ((d : Int) = 102) = decide (d = 102) := decide_eq_decide.2 (by omega)
          have e2 : decide ((d : Int) = 110) = decide (d = 110) := decide_eq_decide.2 (by omega)
          have e3 : decide ((d : Int) = 115) = decide (d = 115) := decide_eq_decide.2 (by omega)
          simp only [Except.map, List.headD_cons, contains3, contains3N, e1, e2, e3]
      · simp [h5]
  rw [hfirst]
  show (if keywordAt c rest then _ else _) = _
  by_cases hk : keywordAt c rest = true
  · simp only [hk, ite_true, backup_back1 hb hc]
    show (if (parserWarn W (back1 s) "SyntaxWarning" (litMsg kind)).1 = 0 then _ else _) = _
    by_cases hw : (parserWarn W (back1 s) "SyntaxWarning" (litMsg kind)).1 = 0
    · simp only [hw, ite_true, w]
      rw [parserWarn_ok hw, reread U hb hc h0 (by have := hl.2.2.1; omega) (by have := hl.1; omega)]
    · simp only [hw, ite_false, w]
  · simp only [hk, backup_back1 hb hc]
    by_cases hi : (c : Int) < 128 ∧ isIdChar c = true
    · have : c < 128 ∧ isIdChar c = true := ⟨by omega, hi.2⟩
      simp only [hi, this]; rfl
    · have : ¬ (c < 128 ∧ isIdChar c = true) := fun h => hi ⟨by omega, h.2⟩
      simp only [hi, this]; rfl

/-- Wrong: no keyword is allowed after a number. -/
def verifyStrict : VerifyFn := fun _ _ s c kind =>
  if s.extra then .ok (true, s) else if c < 128 && isIdChar c then backup s c >>= fun t => .ok (false, (syntaxerror t (litMsg kind)).2)
  else .ok (true, s)
/-- Wrong: a keyword passes without a warning. -/
def verifySilent : VerifyFn := fun U _ s c kind => verifyEnd U (fun _ _ => none) { s with reportWarnings := false } c kind
/-- Wrong: `if`, `in` and `is` have to be whole words too. -/
def verifyWord : VerifyFn := fun U W s c kind =>
  if c = 105 && isIdChar (s.at (s.cur + 1)) then verifyStrict U W s c kind else verifyEnd U W s c kind
/-- Wrong: `c` is not read again after the warning. -/
def verifyLag : VerifyFn := fun U W s c kind => (verifyEnd U W s c kind).map fun r =>
  (r.1, if r.1 && r.2.warns.length ≠ s.warns.length then back1 r.2 else r.2)

def exIn (w : List Nat) : Tok := { mem := 49 :: 105 :: w, cur := 2, inp := w.length + 2, col := 2 }
def okVerify : R (Bool × Tok) → Option (Bool × Nat × Nat)
  | .ok r => some (r.1, r.2.cur, r.2.warns.length)
  | .error _ => none

theorem exIn_line {w : List Nat} (h : w.length < 1000) (hb : ∀ x ∈ w, x < 256) : Line (exIn w) w := by
  refine ⟨by simp [exIn]; omega, by simp [exIn], by simp [exIn]; omega, fun i hi => ?_⟩
  have := hb _ (List.getElem_mem hi)
  have e : 2 + i = i + 1 + 1 := by omega
  simp [exIn, Tok.at, e, hi]; omega

def VerifyLaw : Prop :=
  VerifyIs verifyEnd ∧ (∀ g, VerifyIs g → g = verifyEnd) ∧ ¬ VerifyIs verifyStrict ∧ ¬ VerifyIs verifySilent ∧ ¬ VerifyIs verifyWord ∧
  ¬ VerifyIs verifyLag

theorem verifyLaw_proven : VerifyLaw := by
  refine ⟨verify_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext U W s c kind
    by_cases hx : s.extra = true
    · rw [h.1 U W s c kind hx, verify_is.1 U W s c kind hx]
    · have hx : s.extra = false := by simpa using hx
      rw [h.2.1 U W s c kind hx, verify_general U W s c kind hx]
  all_goals
    have h := h.2.2 noMore (fun _ _ => none) (exIn [110, 120, 10]) 105 "decimal" _ rfl (by decide) (by decide)
      (exIn_line (by decide) (by decide)) (by decide) (by decide)
    exact absurd (congrArg okVerify h) (by decide)

/-! ### `tok_decimal_tail` -/

/-- Digits and underscores, in which every underscore is followed by a digit; `under` says that an underscore came just before. -/
def tailGo : Bool → List Int → Bool
  | under, [] => !under
  | under, c :: w => if isDigit c then tailGo false w else c = 95 && !under && tailGo true w

/-- What may be read on after a digit. -/
def tailOk (w : List Int) : Bool := tailGo false w

abbrev TailFn := Underflow → Nat → Tok → Option (R (Int × Tok))

/-- `tok_decimal_tail`, where `f U n s` looks at the first `n` rounds. The digits and single underscores `w` are read, however many lines
of input that takes, and then `x`. If `x` is neither a digit nor an underscore, it is the result, already read. If it comes after one
more underscore, it is given back, the result is 0 and `SyntaxError: invalid decimal literal` is set right after the underscore. There
is no other way to end: as long as digits come, the loop goes on. -/
def TailIs (f : TailFn) : Prop :=
  (∀ U n s w x s', Reads U s (w ++ [x]) s' → tailOk w = true → isDigit x = false → x ≠ 95 → w.length < n → f U n s = some (.ok (x, s'))) ∧
  (∀ U n s w x s', Reads U s (w ++ [95, x]) s' → tailOk w = true → isDigit x = false → w.length < n →
    f U n s = some (backup s' x >>= fun t => .ok (0, (syntaxerror t "invalid decimal literal").2))) ∧
  ∀ U n s r, f U n s = some r → ∃ w x s', tailOk w = true ∧ isDigit x = false ∧
    ((x ≠ 95 ∧ Reads U s (w ++ [x]) s') ∨ Reads U s (w ++ [95, x]) s')

theorem reads_app (U : Underflow) : ∀ (a b : List Int) (s s' : Tok), Reads U s (a ++ b) s' ↔ ∃ t, Reads U s a t ∧ Reads U t b s'
  | [], b, s, s' => by simp [Reads]
  | c :: a, b, s, s' => by simp only [List.cons_append, Reads, reads_app U a b]; grind

theorem digitRun_some (U : Underflow) : ∀ (n : Nat) (s : Tok) (r : Int × Tok), digitRun U n s = some r →
    ∃ w, w.all isDigit = true ∧ isDigit r.1 = false ∧ Reads U s (w ++ [r.1]) r.2
  | 0, _, _, h => by simp [digitRun] at h
  | n + 1, s, r, h => by
    simp only [digitRun] at h
    by_cases hd : isDigit (nextc U s).1 = true
    · simp only [hd, ite_true] at h
      obtain ⟨w, h1, h2, h3⟩ := digitRun_some U n _ r h
      exact ⟨(nextc U s).1 :: w, by simp [hd, h1], h2, ⟨rfl, h3⟩⟩
    · simp only [hd] at h
      obtain rfl : nextc U s = r := by simpa using h
      exact ⟨[], rfl, by simpa using hd, ⟨rfl, rfl⟩⟩

theorem digitRun_reads (U : Underflow) : ∀ (w : List Int) (n : Nat) (s : Tok) (x : Int) (t : Tok), w.all isDigit = true →
    isDigit x = false → Reads U s (w ++ [x]) t → w.length < n → digitRun U n s = some (x, t)
  | _, 0, _, _, _, _, _, _, h => by omega
  | [], n + 1, s, x, t, _, hx, hr, _ => by
    obtain ⟨h1, h2⟩ := hr
    obtain rfl : t = (nextc U s).2 := h2
    simp only [digitRun, h1, hx]
    simp [← h1]
  | c :: w, n + 1, s, x, t, hw, hx, hr, h => by
    obtain ⟨h1, h2⟩ := hr
    simp only [List.all_cons, Bool.and_eq_true] at hw
    simp only [digitRun, h1, hw.1, ite_true]
    exact digitRun_reads U w n _ x t hw.2 hx h2 (by simpa using h)

theorem not_digit_95 : isDigit 95 = false := by decide

theorem digit_ne {c : Int} (h : isDigit c = true) : c ≠ 95 := by rintro rfl; exact absurd h (by decide)

theorem tailOk_digits : ∀ (a b : List Int), a.all isDigit = true → tailOk (a ++ b) = tailOk b
  | [], _, _ => rfl
  | c :: a, b, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := tailOk_digits a b h.2
    simpa [tailOk, tailGo, h.1] using this

theorem tailOk_under (d : Int) (b : List Int) (h : isDigit d = true) : tailOk (95 :: d :: b) = tailOk b := by
  simp [tailOk, tailGo, h, not_digit_95]

/-- A good text is digits, or digits, an underscore, a digit and a good text. -/
theorem tailOk_split : ∀ w : List Int, tailOk w = true → w.all isDigit = true ∨
    ∃ a d b, w = a ++ 95 :: d :: b ∧ a.all isDigit = true ∧ isDigit d = true ∧ tailOk b = true
  | [], _ => .inl rfl
  | c :: w, h => by
    by_cases hc : isDigit c = true
    · have h' : tailOk w = true := by simpa [tailOk, tailGo, hc] using h
      rcases tailOk_split w h' with h1 | ⟨a, d, b, rfl, h2, h3, h4⟩
      · exact .inl (by simp only [List.all_cons, hc, h1, Bool.and_self])
      · exact .inr ⟨c :: a, d, b, rfl, by simp only [List.all_cons, hc, h2, Bool.and_self], h3, h4⟩
    · simp only [tailOk, tailGo, hc, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
      cases w with
      | nil => simp [tailGo] at h
      | cons d b =>
        by_cases hd : isDigit d = true
        · refine .inr ⟨[], d, b, by rw [h.1.1]; rfl, rfl, hd, by simpa [tailOk, tailGo, hd] using h.2⟩
        · simp [tailGo, hd] at h

theorem tail_step (U : Underflow) (n : Nat) (s : Tok) (a : List Int) (y : Int) (t : Tok) (ha : a.all isDigit = true)
    (hr : Reads U s (a ++ [95, y]) t) (hn : a.length < n + 1) : decimalTail U (n + 1) s =
      if isDigit y then decimalTail U n t
      else some (backup t y >>= fun t => .ok (0, (syntaxerror t "invalid decimal literal").2)) := by
  obtain ⟨m, h1, h2, h3, h4⟩ := (reads_app U a [95, y] s t).1 hr
  obtain rfl : t = _ := h4
  have hd := digitRun_reads U a (n + 1) s 95 (nextc U m).2 ha not_digit_95 ((reads_app U a [95] s _).2 ⟨m, h1, h2, rfl⟩) hn
  simp only [decimalTail, hd, h3]
  by_cases hy : isDigit y = true <;> simp [hy]

theorem tail_is : TailIs decimalTail := by
  refine ⟨?_, ?_, ?_⟩
  · intro U n
    induction n with
    | zero => intro s w x s' _ _ _ _ h; omega
    | succ n ih =>
      intro s w x s' hr hw hx hx95 hn
      rcases tailOk_split w hw with hd | ⟨a, d, b, rfl, h2, h3, h4⟩
      · simp only [decimalTail, digitRun_reads U w (n + 1) s x s' hd hx hr hn, hx95, ne_eq, not_false_eq_true, ite_true]
      · have e : a ++ 95 :: d :: b ++ [x] = (a ++ [95, d]) ++ (b ++ [x]) := by simp
        rw [e, reads_app] at hr
        obtain ⟨t, r1, r2⟩ := hr
        simp only [List.length_append, List.length_cons] at hn
        rw [tail_step U n s a d t h2 r1 (by omega), ite_eq_left h3]
        exact ih t b x s' r2 h4 hx hx95 (by omega)
  · intro U n
    induction n with
    | zero => intro s w x s' _ _ _ h; omega
    | succ n ih =>
      intro s w x s' hr hw hx hn
      rcases tailOk_split w hw with hd | ⟨a, d, b, rfl, h2, h3, h4⟩
      · rw [tail_step U n s w x s' hd hr hn, ite_eq_right (by simp [hx])]
      · have e : a ++ 95 :: d :: b ++ [95, x] = (a ++ [95, d]) ++ (b ++ [95, x]) := by simp
        rw [e, reads_app] at hr
        obtain ⟨t, r1, r2⟩ := hr
        simp only [List.length_append, List.length_cons] at hn
        rw [tail_step U n s a d t h2 r1 (by omega), ite_eq_left h3]
        exact ih t b x s' r2 h4 hx (by omega)
  · intro U n
    induction n with
    | zero => intro s r h; simp [decimalTail] at h
    | succ n ih =>
      intro s r h
      rw [decimalTail] at h
      cases hq : digitRun U (n + 1) s with
      | none => rw [hq] at h; simp at h
      | some q =>
        rw [hq] at h
        obtain ⟨w, h1, h2, h3⟩ := digitRun_some U _ s q hq
        have hw : tailOk w = true := by have := tailOk_digits w [] h1; rwa [List.append_nil] at this
        by_cases h95 : q.1 = 95
        · by_cases hd : isDigit (nextc U q.2).1 = true
          · simp only [h95, hd] at h
            obtain ⟨w', x, s', a1, a2, a3⟩ := ih _ r (by simpa using h)
            have hr : Reads U s (w ++ [95, (nextc U q.2).1]) (nextc U q.2).2 := by
              obtain ⟨m, r1, r2, r3⟩ := (reads_app U _ _ _ _).1 h3
              have r3 : q.2 = (nextc U m).2 := r3
              exact (reads_app U _ _ _ _).2 ⟨m, r1, r2.trans h95, by rw [r3], by rw [r3]; rfl⟩
            refine ⟨w ++ 95 :: (nextc U q.2).1 :: w', x, s', ?_, a2, ?_⟩
            · rw [tailOk_digits _ _ h1, tailOk_under _ _ hd, a1]
            · rcases a3 with ⟨b1, b2⟩ | b2
              · refine .inl ⟨b1, ?_⟩
                have e : w ++ 95 :: (nextc U q.2).1 :: w' ++ [x] = (w ++ [95, (nextc U q.2).1]) ++ (w' ++ [x]) := by simp
                rw [e]; exact (reads_app U _ _ _ _).2 ⟨_, hr, b2⟩
              · refine .inr ?_
                have e : w ++ 95 :: (nextc U q.2).1 :: w' ++ [95, x] = (w ++ [95, (nextc U q.2).1]) ++ (w' ++ [95, x]) := by simp
                rw [e]; exact (reads_app U _ _ _ _).2 ⟨_, hr, b2⟩
          · refine ⟨w, (nextc U q.2).1, (nextc U q.2).2, hw, by simpa using hd, .inr ?_⟩
            obtain ⟨m, r1, r2, r3⟩ := (reads_app U _ _ _ _).1 h3
            have r3 : q.2 = (nextc U m).2 := r3
            exact (reads_app U _ _ _ _).2 ⟨m, r1, r2.trans h95, by rw [r3], by rw [r3]; rfl⟩
        · exact ⟨w, q.1, q.2, hw, h2, .inl ⟨h95, h3⟩⟩

/-- Wrong: underscores are skipped wherever they are. -/
def tailLoose : TailFn := fun U n s => match n with
  | 0 => none
  | n + 1 => let r := nextc U s; if isDigit r.1 || r.1 = 95 then tailLoose U n r.2 else some (.ok r)
/-- Wrong: the last character is given back. -/
def tailBack : TailFn := fun U n s => (decimalTail U n s).map fun r => r >>= fun r =>
  if r.1 = 0 then .ok r else (backup r.2 r.1).map fun t => (r.1, t)
/-- Wrong: the error is set after the character that is not a digit. -/
def tailLate : TailFn := fun U n s => (decimalTail U n s).map fun r => r.map fun r => if r.1 = 0 then (0, adv r.2 1) else r

def okTail : Option (R (Int × Tok)) → Option (Int × Nat)
  | some (.ok r) => some (r.1, r.2.cur)
  | _ => none

def TailLaw : Prop :=
  TailIs decimalTail ∧ (∀ g, TailIs g → ∀ U s, ∃ N, ∀ n ≥ N, g U n s = decimalTail U n s) ∧
  ¬ TailIs tailLoose ∧ ¬ TailIs tailBack ∧ ¬ TailIs tailLate

theorem tailLaw_proven : TailLaw := by
  refine ⟨tail_is, fun g h U s => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases hs : ∃ w x s', tailOk w = true ∧ isDigit x = false ∧ ((x ≠ 95 ∧ Reads U s (w ++ [x]) s') ∨ Reads U s (w ++ [95, x]) s')
    · obtain ⟨w, x, s', h1, h2, h3 | h3⟩ := hs
      · exact ⟨w.length + 1, fun n hn => by rw [h.1 U n s w x s' h3.2 h1 h2 h3.1 hn, tail_is.1 U n s w x s' h3.2 h1 h2 h3.1 hn]⟩
      · exact ⟨w.length + 1, fun n hn => by rw [h.2.1 U n s w x s' h3 h1 h2 hn, tail_is.2.1 U n s w x s' h3 h1 h2 hn]⟩
    · refine ⟨0, fun n _ => ?_⟩
      have key : ∀ k, TailIs k → k U n s = none := fun k hk => by
        cases e : k U n s with
        | none => rfl
        | some r => exact absurd (hk.2.2 U n s r e) hs
      rw [key g h, key _ tail_is]
  · have r := line_reads noMore (s := exAnd [95, 32]) (exAnd_line (by decide) (by decide))
    exact absurd (congrArg okTail (h.2.1 noMore 5 _ [] 32 _ r rfl (by decide) (by decide))) (by decide)
  · have r := line_reads noMore (s := exAnd [32]) (exAnd_line (by decide) (by decide))
    exact absurd (congrArg okTail (h.1 noMore 5 _ [] 32 _ r rfl (by decide) (by decide) (by decide))) (by decide)
  · have r := line_reads noMore (s := exAnd [95, 32]) (exAnd_line (by decide) (by decide))
    exact absurd (congrArg okTail (h.2.1 noMore 5 _ [] 32 _ r rfl (by decide) (by decide))) (by decide)

/-! ### `tok_continuation_line` -/

abbrev ContFn := Underflow → Tok → R (Int × Tok)

/-- `tok_continuation_line`, after a backslash. `s1` is the state after a possible carriage return. No newline there: -1 and
`E_LINECONT`, the character read. A newline and then nothing: -1 and `E_EOF`, at the end of the buffer. Else the first character of the
next line is the result, and the state is the one after reading it with that character given back. Last part, for a newline that ends the
buffer and an underflow that adds a line: the result is the first byte of the new line and `cur` stands on it, in column 0. -/
def ContIs (f : ContFn) : Prop :=
  (∀ U s s1, (((nextc U s).1 = 13 ∧ s1 = (nextc U s).2) ∨ ((nextc U s).1 ≠ 13 ∧ s1 = s)) →
    ((nextc U s1).1 ≠ 10 → f U s = .ok (-1, { (nextc U s1).2 with done := E_LINECONT })) ∧
    ∀ r, r = nextc U (nextc U s1).2 → (nextc U s1).1 = 10 →
      (r.1 = -1 → f U s = .ok (-1, { r.2 with done := E_EOF, cur := r.2.inp })) ∧
      (r.1 ≠ -1 → f U s = (backup r.2 r.1).map fun t => (r.1, t))) ∧
  ∀ U s t, Line s [10] → s.cur + 1 = s.inp → s.done = E_OK → U (adv s 1) = (true, t) → t.buf ≤ t.cur → t.cur < t.inp → t.col = 0 →
    (∀ i, t.cur ≤ i → i < t.inp → t.at i ≠ 0) → f U s = .ok ((t.at t.cur : Int), { t with lineStart := t.cur })

theorem cont_is : ContIs continuationLine := by
  have key : ∀ U s s1, (((nextc U s).1 = 13 ∧ s1 = (nextc U s).2) ∨ ((nextc U s).1 ≠ 13 ∧ s1 = s)) →
      (if (nextc U s).1 = 13 then nextc U (nextc U s).2 else nextc U s) = nextc U s1 := by
    rintro U s s1 (⟨h, rfl⟩ | ⟨h, rfl⟩) <;> simp [h]
  have p1 : ∀ U s s1, (((nextc U s).1 = 13 ∧ s1 = (nextc U s).2) ∨ ((nextc U s).1 ≠ 13 ∧ s1 = s)) →
    ((nextc U s1).1 ≠ 10 → continuationLine U s = .ok (-1, { (nextc U s1).2 with done := E_LINECONT })) ∧
    ∀ r, r = nextc U (nextc U s1).2 → (nextc U s1).1 = 10 →
      (r.1 = -1 → continuationLine U s = .ok (-1, { r.2 with done := E_EOF, cur := r.2.inp })) ∧
      (r.1 ≠ -1 → continuationLine U s = (backup r.2 r.1).map fun t => (r.1, t)) := by
    intro U s s1 h
    refine ⟨fun h1 => ?_, ?_⟩
    · simp only [continuationLine, key U s s1 h, h1, ne_eq, not_false_eq_true, ite_true]
    · rintro r rfl h1
      refine ⟨fun h2 => ?_, fun h2 => ?_⟩
      · simp [continuationLine, key U s s1 h, h1, h2, EOF]
      · simp only [continuationLine, key U s s1 h, h1, h2, EOF, ne_eq, not_true_eq_false, ite_false]
        cases backup (nextc U (nextc U s1).2).2 (nextc U (nextc U s1).2).1 <;> rfl
  refine ⟨p1, ?_⟩
  intro U s t hl hi hd hu hb hc hcol hn
  have h1 : nextc U s = (((10 : Nat) : Int), adv s 1) := (line_cons U hl).1
  have h13 : (nextc U s).1 ≠ 13 := by rw [h1]; simp
  have h2 : nextc U (adv s 1) = ((t.at t.cur : Int), adv { t with lineStart := t.cur } 1) := by
    have e1 : ¬ (adv s 1).cur ≠ (adv s 1).inp := by simp [adv, hi]
    have e2 : ¬ (adv s 1).done ≠ E_OK := by simp [adv, hd]
    have e3 : ¬ containsNull { t with lineStart := t.cur } t.cur (t.inp - t.cur) = true := by
      intro h
      obtain ⟨i, a, b⟩ := (nullLaw_proven.1 _ _ _).1 h
      exact hn (t.cur + i) (by omega) (by omega) b
    have e4 : ¬ (t.col % 4294967296 ≥ 2147483647) := by rw [hcol]; decide
    rw [nextc, ite_eq_right e1, ite_eq_right e2]
    simp only [hu, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ite_eq_right e3]
    simp only [nextFast]
    rw [ite_eq_right e4]; rfl
  have q := ((p1 U s s (.inr ⟨h13, rfl⟩)).2 _ rfl (by rw [h1]; rfl)).2
  rw [h1] at q
  simp only at q
  rw [h2] at q
  rw [q (by simp only; omega)]
  have := backup_back1 (s := adv { t with lineStart := t.cur } 1) (c := t.at t.cur) (by simp only [adv]; omega)
    (by simp [adv, Tok.at])
  simp only at this ⊢
  rw [this]
  simp only [Except.map, back1, adv]
  congr 2
  cases t; simp

/-- Wrong: the end of the input is a stray character. -/
def contEof : ContFn := fun U s => (continuationLine U s).map fun r => (r.1, if r.2.done = E_EOF then { r.2 with done := E_LINECONT } else r.2)
/-- Wrong: a carriage return is a stray character. -/
def contCr : ContFn := fun U s =>
  if (nextc U s).1 = 13 then .ok (-1, { (nextc U s).2 with done := E_LINECONT }) else continuationLine U s
/-- Wrong: the first character of the next line is lost. -/
def contEat : ContFn := fun U s => (continuationLine U s).map fun r => (r.1, if r.1 = -1 then r.2 else adv r.2 1)

def oneLine : Underflow := fun s => (true, { s with mem := [92, 13, 10, 98, 10], inp := 5, col := 0, lineno := s.lineno + 1 })
def okCont : R (Int × Tok) → Option (Int × Nat × Nat)
  | .ok r => some (r.1, r.2.cur, r.2.done)
  | .error _ => none

def ContLaw : Prop :=
  ContIs continuationLine ∧ (∀ g, ContIs g → g = continuationLine) ∧ ¬ ContIs contEof ∧ ¬ ContIs contCr ∧ ¬ ContIs contEat

theorem contLaw_proven : ContLaw := by
  refine ⟨cont_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext U s
    have : ∃ s1, (((nextc U s).1 = 13 ∧ s1 = (nextc U s).2) ∨ ((nextc U s).1 ≠ 13 ∧ s1 = s)) := by
      by_cases h : (nextc U s).1 = 13
      · exact ⟨_, .inl ⟨h, rfl⟩⟩
      · exact ⟨_, .inr ⟨h, rfl⟩⟩
    obtain ⟨s1, hs⟩ := this
    have a := h.1 U s s1 hs
    have b := cont_is.1 U s s1 hs
    by_cases h1 : (nextc U s1).1 = 10
    · by_cases h2 : (nextc U (nextc U s1).2).1 = -1
      · rw [(a.2 _ rfl h1).1 h2, (b.2 _ rfl h1).1 h2]
      · rw [(a.2 _ rfl h1).2 h2, (b.2 _ rfl h1).2 h2]
    · rw [a.1 h1, b.1 h1]
  · have h := ((h.1 noMore (exAnd [10]) (exAnd [10]) (.inr ⟨by decide, rfl⟩)).2 _ rfl (by decide)).1 (by decide)
    exact absurd (congrArg okCont h) (by decide)
  · have h := ((h.1 oneLine { mem := [92, 13, 10], cur := 1, inp := 3, col := 1 } _ (.inl ⟨by decide, rfl⟩)).2 _ rfl (by decide)).2 (by decide)
    exact absurd (congrArg okCont h) (by decide)
  · have h := ((h.1 oneLine { mem := [92, 13, 10], cur := 1, inp := 3, col := 1 } _ (.inl ⟨by decide, rfl⟩)).2 _ rfl (by decide)).2 (by decide)
    exact absurd (congrArg okCont h) (by decide)

end PyLean.PyGrammar.Support
