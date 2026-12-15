import PyLean.TextLibs.ShlexModel

/-! `read_token`, `Lib/shlex.py:131-275`: the read of `nextchar`, the newline count and the
`debug >= 3` trace (`StepSpec`), the dispatch on the state, every branch with its debug print
(`DispSpec`), and the end with its `debug > 1` print (`FinishSpec`). Every clause gives the lexer's
state as well as the result, on the error paths too. -/

namespace PyLean.TextLibs.Shlex
open PyLean

/-- The token `read_token` returns, `Lib/shlex.py:266-269`: `None` for an empty unquoted token in
POSIX mode. -/
def outTok (c : Cfg) (q : Bool) (t : List Nat) : Option (List Nat) :=
  if c.posix = true ∧ q = false ∧ t = [] then none else some t

/-- `break`: the end of `read_token` (`FinishSpec`). -/
def brk (c : Cfg) (q : Bool) (l : Lx) : Lx × Py (Option (List Nat)) := finish c l q

/-- `if self.token or (self.posix and quoted): break` else `continue`. -/
def brkOr (c : Cfg) (A : Bool → Nat → Lx → Lx × Py (Option (List Nat))) (q : Bool) (e : Nat) (l : Lx) :
    Lx × Py (Option (List Nat)) :=
  if (!l.token.isEmpty || (c.posix && q)) = true then brk c q l else A q e l

/-- `if <test of self.debug>: print(line)`: the test's error is raised with the lexer as it is; a
true test appends `line` to what was printed. -/
def DbgSpec : Prop :=
  ∀ (t : Py Bool) (line : List Nat) (l : Lx) (k : Lx → Lx × Py (Option (List Nat))),
    dbg t line l k = match t with
      | .error e => (l, .error e)
      | .ok true => k { l with out := l.out ++ [line] }
      | .ok false => k l

theorem dbgSpec_proven : DbgSpec := by
  intro t line l k
  rcases t with e | b
  · rfl
  · cases b <;> rfl

/-- The end of `read_token`, `Lib/shlex.py:266-275`: `self.token` becomes `''` first; then
`self.debug > 1` is tested (its error raised with the token already cleared), and when true
`shlex: raw token=` and the `repr` of the token is printed, or `shlex: raw token=EOF` for an empty
one (`None` or `''`); the token is returned, `None` for an empty unquoted token in POSIX mode. -/
def FinishSpec : Prop :=
  ∀ (c : Cfg) (l : Lx) (q : Bool),
    finish c l q = match c.debug.gt 1 with
      | .error e => ({ l with token := [] }, .error e)
      | .ok false => ({ l with token := [] }, .ok (outTok c q l.token))
      | .ok true =>
        ({ l with token := [], out := l.out ++ [if l.token = [] then toCps "shlex: raw token=EOF"
            else toCps "shlex: raw token=" ++ UnicodeObj.unicodeRepr l.token] }, .ok (outTok c q l.token))

theorem finishSpec_proven : FinishSpec := by
  intro c l q
  unfold finish
  rcases h : c.debug.gt 1 with e | b
  · rfl
  · cases b
    · simp only
      cases hp : c.posix <;> cases q <;> cases l.token <;> simp [outTok, hp]
    · simp only [Lx.print]
      cases hp : c.posix <;> cases q <;> rcases ht : l.token with _ | ⟨x, xs⟩ <;> simp [outTok, rawLine, hp]

/-- One turn of the `while True` of `read_token` once `nextchar` is read (`Lib/shlex.py:139-143`):
a newline adds one to `lineno`; then `self.debug >= 3` is tested (its error raised with the lexer
as it is), and when true `shlex: in state %r I see character: %r` of the state (`None` or the
character) and `nextchar` (`''` at end of file) is printed; then the dispatch (`DispSpec`). -/
def StepSpec : Prop :=
  ∀ (c : Cfg) (A : Bool → Nat → Lx → Lx × Py (Option (List Nat))) (q : Bool) (e : Nat) (l0 : Lx)
    (n : Option Nat),
    let l := if n = some 10 then { l0 with lineno := l0.lineno + 1 } else l0
    step c A q e l0 n = match c.debug.ge 3 with
      | .error err => (l, .error err)
      | .ok true => disp c A q e n { l with out := l.out ++
          [toCps "shlex: in state " ++ (match l.state with | none => toCps "None" | some s => UnicodeObj.unicodeRepr [s]) ++
            toCps " I see character: " ++ UnicodeObj.unicodeRepr (match n with | none => [] | some x => [x])] }
      | .ok false => disp c A q e n l

theorem stepSpec_proven : StepSpec := by
  intro c A q e l0 n
  have hl0 : (if (n == some 10) = true then { l0 with lineno := l0.lineno + 1 } else l0) =
      (if n = some 10 then { l0 with lineno := l0.lineno + 1 } else l0) := by
    by_cases h : n = some 10 <;> simp [h]
  simp only [step, hl0]
  clear hl0
  generalize (if n = some 10 then { l0 with lineno := l0.lineno + 1 } else l0) = l
  rcases h : c.debug.ge 3 with err | b
  · rfl
  · cases b
    · rfl
    · have ht : traceLine l.state n = toCps "shlex: in state " ++
          (match l.state with | none => toCps "None" | some s => UnicodeObj.unicodeRepr [s]) ++
          toCps " I see character: " ++ UnicodeObj.unicodeRepr (match n with | none => [] | some x => [x]) := by
        unfold traceLine
        cases l.state <;> cases n <;> rfl
      simp only [dbg, Lx.print, ht]

/-- The dispatch of `read_token` (`Lib/shlex.py:144-265`), every branch in the source's order, for
any continuation `A` (the next turn, given `quoted`, `escapedstate` and the lexer). A `break` is
`brk` (`FinishSpec`); `brkOr` is the `if self.token or (self.posix and quoted)` test. Each debug
print is `dbg` (`DbgSpec`) with its exact text and threshold. EOF in a quote or after an escape
raises `ValueError` with the source's messages and the lexer as it is (the partial token, the
state, the line); `readline()`'s error is raised before `lineno` changes. -/
def DispSpec : Prop :=
  ∀ (c : Cfg) (A : Bool → Nat → Lx → Lx × Py (Option (List Nat))) (q : Bool) (e : Nat)
    (n : Option Nat) (l : Lx),
    (l.state = none → disp c A q e n l = brk c q { l with token := [] }) ∧
    (l.state = some 32 →
      (n = none → disp c A q e n l = brk c q { l with state := none }) ∧
      ∀ x, n = some x →
        (x ∈ c.whitespace → disp c A q e n l =
          dbg (c.debug.ge 2) (toCps "shlex: I see whitespace in whitespace state") l (fun l => brkOr c A q e l)) ∧
        (x ∉ c.whitespace → x ∈ c.commenters →
          disp c A q e n l = match l.src.readline with
            | .error err => (l, .error err)
            | .ok s => A q e { l with src := s, lineno := l.lineno + 1 }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → c.posix = true → x ∈ c.escape →
          disp c A q e n l = A q 97 { l with state := some x }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → ¬(c.posix = true ∧ x ∈ c.escape) → x ∈ c.wordchars →
          disp c A q e n l = A q e { l with token := [x], state := some 97 }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → ¬(c.posix = true ∧ x ∈ c.escape) → x ∉ c.wordchars →
          x ∈ c.punct → disp c A q e n l = A q e { l with token := [x], state := some 99 }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → ¬(c.posix = true ∧ x ∈ c.escape) → x ∉ c.wordchars →
          x ∉ c.punct → x ∈ c.quotes →
          disp c A q e n l = A q e { l with token := if c.posix then l.token else [x], state := some x }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → ¬(c.posix = true ∧ x ∈ c.escape) → x ∉ c.wordchars →
          x ∉ c.punct → x ∉ c.quotes →
          disp c A q e n l = if c.whitespaceSplit then A q e { l with token := [x], state := some 97 }
            else brk c q { l with token := [x] })) ∧
    (∀ st, l.state = some st → st ≠ 32 → st ∈ c.quotes →
      (n = none → disp c A q e n l = dbg (c.debug.ge 2) (toCps "shlex: I see EOF in quotes state") l
        (fun l => (l, .error (.valueError "No closing quotation")))) ∧
      ∀ x, n = some x →
        (x = st → c.posix = false →
          disp c A q e n l = brk c true { l with token := l.token ++ [x], state := some 32 }) ∧
        (x = st → c.posix = true → disp c A q e n l = A true e { l with state := some 97 }) ∧
        (x ≠ st → c.posix = true → x ∈ c.escape → st ∈ c.escapedquotes →
          disp c A q e n l = A true st { l with state := some x }) ∧
        (x ≠ st → ¬(c.posix = true ∧ x ∈ c.escape ∧ st ∈ c.escapedquotes) →
          disp c A q e n l = A true e { l with token := l.token ++ [x] })) ∧
    (∀ st, l.state = some st → st ≠ 32 → st ∉ c.quotes → st ∈ c.escape →
      (n = none → disp c A q e n l = dbg (c.debug.ge 2) (toCps "shlex: I see EOF in escape state") l
        (fun l => (l, .error (.valueError "No escaped character")))) ∧
      ∀ x, n = some x →
        disp c A q e n l = A q e { l with
          token := (if e ∈ c.quotes ∧ x ≠ st ∧ x ≠ e then l.token ++ [st] else l.token) ++ [x],
          state := some e }) ∧
    (∀ st, l.state = some st → st ≠ 32 → st ∉ c.quotes → st ∉ c.escape → (st = 97 ∨ st = 99) →
      (n = none → disp c A q e n l = brk c q { l with state := none }) ∧
      ∀ x, n = some x →
        (x ∈ c.whitespace → disp c A q e n l =
          dbg (c.debug.ge 2) (toCps "shlex: I see whitespace in word state") l
            (fun l => brkOr c A q e { l with state := some 32 })) ∧
        (x ∉ c.whitespace → x ∈ c.commenters →
          disp c A q e n l = match l.src.readline with
            | .error err => (l, .error err)
            | .ok s => if c.posix then brkOr c A q e { l with src := s, lineno := l.lineno + 1, state := some 32 }
                else A q e { l with src := s, lineno := l.lineno + 1 }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → st = 99 →
          disp c A q e n l = if x ∈ c.punct then A q e { l with token := l.token ++ [x] }
            else brk c q { l with chars := l.chars ++ [x], state := some 32 }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → st = 97 → c.posix = true → x ∈ c.quotes →
          disp c A q e n l = A q e { l with state := some x }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → st = 97 → ¬(c.posix = true ∧ x ∈ c.quotes) →
          c.posix = true → x ∈ c.escape → disp c A q e n l = A q 97 { l with state := some x }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → st = 97 → ¬(c.posix = true ∧ x ∈ c.quotes) →
          ¬(c.posix = true ∧ x ∈ c.escape) →
          disp c A q e n l =
            if x ∈ c.wordchars ∨ x ∈ c.quotes ∨ (c.whitespaceSplit = true ∧ x ∉ c.punct) then
              A q e { l with token := l.token ++ [x] }
            else dbg (c.debug.ge 2) (toCps "shlex: I see punctuation in word state")
              (if c.punct ≠ [] then { l with chars := l.chars ++ [x] } else { l with pushback := [x] :: l.pushback })
              (fun l => brkOr c A q e { l with state := some 32 }))) ∧
    (∀ st, l.state = some st → st ≠ 32 → st ∉ c.quotes → st ∉ c.escape → st ≠ 97 → st ≠ 99 →
      disp c A q e n l = A q e l)

theorem dispSpec_proven : DispSpec := by
  intro c A q e n l
  refine ⟨fun hs => ?_, fun hs => ⟨fun hn => ?_, fun x hx => ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 h4 => ?_,
    fun h1 h2 h3 h4 => ?_, fun h1 h2 h3 h4 h5 => ?_, fun h1 h2 h3 h4 h5 h6 => ?_, fun h1 h2 h3 h4 h5 h6 => ?_⟩⟩,
    fun st hs h32 hq => ⟨fun hn => ?_, fun x hx => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 h4 => ?_,
      fun h1 h2 => ?_⟩⟩,
    fun st hs h32 hq he => ⟨fun hn => ?_, fun x hx => ?_⟩,
    fun st hs h32 hq he hw => ⟨fun hn => ?_, fun x hx => ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_,
      fun h1 h2 h3 h4 h5 => ?_, fun h1 h2 h3 h4 h5 h6 => ?_, fun h1 h2 h3 h4 h5 => ?_⟩⟩,
    fun st hs h32 hq he h97 h99 => ?_⟩
  all_goals unfold disp
  all_goals first
    | (simp_all [brk, brkOr, and_assoc, or_assoc]; done)
    | (cases l.src.readline <;> by_cases hp : c.posix = true <;> simp_all [brk, brkOr, and_assoc, or_assoc]; done)
    | (by_cases hp : c.posix = true <;> simp_all [brk, brkOr, and_assoc, or_assoc]; done)
    | (by_cases hp : c.posix = true <;> by_cases hpc : c.punct = [] <;>
        simp_all [brk, brkOr, and_assoc, or_assoc])

/-- `read_token`, `Lib/shlex.py:131-275`: from the top of its loop, with punctuation characters and
a pushed-back character, `nextchar` is the most recent one (`_pushback_chars.pop()`), and no read
happens; otherwise `instream.read(1)` runs, its error is raised with the lexer unchanged, and `''`
is EOF. Then one turn (`StepSpec`, `DispSpec`) runs with the next turn as its continuation;
`FinishSpec` gives what a `break` returns and prints, and `DbgSpec` what a debug test does. -/
def ReadTokenSpec : Prop :=
  DbgSpec ∧ FinishSpec ∧ StepSpec ∧ DispSpec ∧
  ∀ (c : Cfg) (f : Nat) (q : Bool) (e : Nat) (l : Lx),
    (c.punct ≠ [] → ∀ xs x, l.chars = xs ++ [x] →
      readToken c (f + 1) q e l = step c (readToken c f) q e { l with chars := xs } (some x)) ∧
    ((c.punct = [] ∨ l.chars = []) →
      (∀ err, l.src.read1 = .error err → readToken c (f + 1) q e l = (l, .error err)) ∧
      (∀ s n, l.src.read1 = .ok (s, n) → readToken c (f + 1) q e l = step c (readToken c f) q e { l with src := s } n))

theorem readTokenSpec_proven : ReadTokenSpec := by
  refine ⟨dbgSpec_proven, finishSpec_proven, stepSpec_proven, dispSpec_proven,
    fun c f q e l => ⟨fun hp xs x hc => ?_, fun h => ⟨fun err he => ?_, fun s n he => ?_⟩⟩⟩
  · have h1 : (!c.punct.isEmpty && !l.chars.isEmpty) = true := by
      cases hpc : c.punct <;> simp_all
    rw [readToken, if_pos h1, hc]
    simp
  · have h1 : ¬ ((!c.punct.isEmpty && !l.chars.isEmpty) = true) := by
      rcases h with h | h <;> simp [h]
    rw [readToken, if_neg h1, he]
  · have h1 : ¬ ((!c.punct.isEmpty && !l.chars.isEmpty) = true) := by
      rcases h with h | h <;> simp [h]
    rw [readToken, if_neg h1, he]

end PyLean.TextLibs.Shlex
