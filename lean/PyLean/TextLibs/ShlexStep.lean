import PyLean.TextLibs.ShlexModel

/-! `read_token`, `Lib/shlex.py:131-275`: one turn of its loop, every branch (`StepSpec`), and the
read of `nextchar` (`ReadTokenSpec`). -/

namespace PyLean.TextLibs.Shlex
open PyLean

/-- The token `read_token` returns, `Lib/shlex.py:266-269`: `None` for an empty unquoted token in
POSIX mode. -/
def outTok (c : Cfg) (q : Bool) (t : List Nat) : Option (List Nat) :=
  if c.posix = true ∧ q = false ∧ t = [] then none else some t

/-- `break`: the token is returned and `self.token` is `''` (`finish_eq`). -/
def brk (c : Cfg) (q : Bool) (l : Lx) : Py (Lx × Option (List Nat)) := .ok (finish c l q)

/-- `if self.token or (self.posix and quoted): break` else `continue`. -/
def brkOr (c : Cfg) (A : Bool → Nat → Lx → Py (Lx × Option (List Nat))) (q : Bool) (e : Nat) (l : Lx) :
    Py (Lx × Option (List Nat)) :=
  if (!l.token.isEmpty || (c.posix && q)) = true then brk c q l else A q e l

theorem finish_eq (c : Cfg) (q : Bool) (l : Lx) : finish c l q = ({ l with token := [] }, outTok c q l.token) := by
  simp only [finish, outTok]
  congr 1
  cases c.posix <;> cases q <;> cases l.token <;> simp

/-- One turn of the `while True` of `read_token` (`Lib/shlex.py:139-265`), every branch in the
source's order, for any continuation `A` (the next turn, given `quoted`, `escapedstate` and the
lexer). `l` is the lexer after `lineno += 1` for a newline (`:139-140`). A `break` is `brk`: the
token is returned, `None` for an empty unquoted token in POSIX mode (`finish_eq`), and `self.token`
becomes `''`; `brkOr` is the `if self.token or (self.posix and quoted)` test. EOF in a quote or after
an escape raises `ValueError` with the source's messages; `readline()`'s error is raised. -/
def StepSpec : Prop :=
  ∀ (c : Cfg) (A : Bool → Nat → Lx → Py (Lx × Option (List Nat))) (q : Bool) (e : Nat) (l0 : Lx)
    (n : Option Nat) (l : Lx), l = (if n = some 10 then { l0 with lineno := l0.lineno + 1 } else l0) →
    (l.state = none → step c A q e l0 n = .ok ({ l with token := [] }, outTok c q [])) ∧
    (l.state = some 32 →
      (n = none → step c A q e l0 n = brk c q { l with state := none }) ∧
      ∀ x, n = some x →
        (x ∈ c.whitespace → step c A q e l0 n = brkOr c A q e l) ∧
        (x ∉ c.whitespace → x ∈ c.commenters →
          step c A q e l0 n = match l.src.readline with
            | .error err => .error err
            | .ok s => A q e { l with src := s, lineno := l.lineno + 1 }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → c.posix = true → x ∈ c.escape →
          step c A q e l0 n = A q 97 { l with state := some x }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → ¬(c.posix = true ∧ x ∈ c.escape) → x ∈ c.wordchars →
          step c A q e l0 n = A q e { l with token := [x], state := some 97 }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → ¬(c.posix = true ∧ x ∈ c.escape) → x ∉ c.wordchars →
          x ∈ c.punct → step c A q e l0 n = A q e { l with token := [x], state := some 99 }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → ¬(c.posix = true ∧ x ∈ c.escape) → x ∉ c.wordchars →
          x ∉ c.punct → x ∈ c.quotes →
          step c A q e l0 n = A q e { l with token := if c.posix then l.token else [x], state := some x }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → ¬(c.posix = true ∧ x ∈ c.escape) → x ∉ c.wordchars →
          x ∉ c.punct → x ∉ c.quotes →
          step c A q e l0 n = if c.whitespaceSplit then A q e { l with token := [x], state := some 97 }
            else brk c q { l with token := [x] })) ∧
    (∀ st, l.state = some st → st ≠ 32 → st ∈ c.quotes →
      (n = none → step c A q e l0 n = .error (.valueError "No closing quotation")) ∧
      ∀ x, n = some x →
        (x = st → c.posix = false →
          step c A q e l0 n = .ok ({ l with token := [], state := some 32 }, some (l.token ++ [x]))) ∧
        (x = st → c.posix = true → step c A q e l0 n = A true e { l with state := some 97 }) ∧
        (x ≠ st → c.posix = true → x ∈ c.escape → st ∈ c.escapedquotes →
          step c A q e l0 n = A true st { l with state := some x }) ∧
        (x ≠ st → ¬(c.posix = true ∧ x ∈ c.escape ∧ st ∈ c.escapedquotes) →
          step c A q e l0 n = A true e { l with token := l.token ++ [x] })) ∧
    (∀ st, l.state = some st → st ≠ 32 → st ∉ c.quotes → st ∈ c.escape →
      (n = none → step c A q e l0 n = .error (.valueError "No escaped character")) ∧
      ∀ x, n = some x →
        step c A q e l0 n = A q e { l with
          token := (if e ∈ c.quotes ∧ x ≠ st ∧ x ≠ e then l.token ++ [st] else l.token) ++ [x],
          state := some e }) ∧
    (∀ st, l.state = some st → st ≠ 32 → st ∉ c.quotes → st ∉ c.escape → (st = 97 ∨ st = 99) →
      (n = none → step c A q e l0 n = brk c q { l with state := none }) ∧
      ∀ x, n = some x →
        (x ∈ c.whitespace → step c A q e l0 n = brkOr c A q e { l with state := some 32 }) ∧
        (x ∉ c.whitespace → x ∈ c.commenters →
          step c A q e l0 n = match l.src.readline with
            | .error err => .error err
            | .ok s => if c.posix then brkOr c A q e { l with src := s, lineno := l.lineno + 1, state := some 32 }
                else A q e { l with src := s, lineno := l.lineno + 1 }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → st = 99 →
          step c A q e l0 n = if x ∈ c.punct then A q e { l with token := l.token ++ [x] }
            else brk c q { l with chars := l.chars ++ [x], state := some 32 }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → st = 97 → c.posix = true → x ∈ c.quotes →
          step c A q e l0 n = A q e { l with state := some x }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → st = 97 → ¬(c.posix = true ∧ x ∈ c.quotes) →
          c.posix = true → x ∈ c.escape → step c A q e l0 n = A q 97 { l with state := some x }) ∧
        (x ∉ c.whitespace → x ∉ c.commenters → st = 97 → ¬(c.posix = true ∧ x ∈ c.quotes) →
          ¬(c.posix = true ∧ x ∈ c.escape) →
          step c A q e l0 n =
            if x ∈ c.wordchars ∨ x ∈ c.quotes ∨ (c.whitespaceSplit = true ∧ x ∉ c.punct) then
              A q e { l with token := l.token ++ [x] }
            else if c.punct ≠ [] then brkOr c A q e { l with chars := l.chars ++ [x], state := some 32 }
            else brkOr c A q e { l with pushback := [x] :: l.pushback, state := some 32 })) ∧
    (∀ st, l.state = some st → st ≠ 32 → st ∉ c.quotes → st ∉ c.escape → st ≠ 97 → st ≠ 99 →
      step c A q e l0 n = A q e l)

theorem stepSpec_proven : StepSpec := by
  intro c A q e l0 n l hl
  have hl0 : (if (n == some 10) = true then { l0 with lineno := l0.lineno + 1 } else l0) = l := by
    subst hl
    by_cases h : n = some 10 <;> simp [h]
  refine ⟨fun hs => ?_, fun hs => ⟨fun hn => ?_, fun x hx => ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 h4 => ?_,
    fun h1 h2 h3 h4 => ?_, fun h1 h2 h3 h4 h5 => ?_, fun h1 h2 h3 h4 h5 h6 => ?_, fun h1 h2 h3 h4 h5 h6 => ?_⟩⟩,
    fun st hs h32 hq => ⟨fun hn => ?_, fun x hx => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 h4 => ?_,
      fun h1 h2 => ?_⟩⟩,
    fun st hs h32 hq he => ⟨fun hn => ?_, fun x hx => ?_⟩,
    fun st hs h32 hq he hw => ⟨fun hn => ?_, fun x hx => ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_,
      fun h1 h2 h3 h4 h5 => ?_, fun h1 h2 h3 h4 h5 h6 => ?_, fun h1 h2 h3 h4 h5 => ?_⟩⟩,
    fun st hs h32 hq he h97 h99 => ?_⟩
  all_goals unfold step
  all_goals simp only [hl0]
  all_goals clear hl0 hl
  all_goals first
    | (simp_all [brk, brkOr, finish_eq, outTok, and_assoc, or_assoc]; done)
    | (cases l.src.readline <;> by_cases hp : c.posix = true <;> simp_all [brk, brkOr, finish_eq, outTok, and_assoc, or_assoc]; done)
    | (by_cases hp : c.posix = true <;> simp_all [brk, brkOr, finish_eq, outTok, and_assoc, or_assoc]; done)
    | (by_cases hp : c.posix = true <;> by_cases hpc : c.punct = [] <;>
        simp_all [brk, brkOr, finish_eq, outTok, and_assoc, or_assoc])

/-- `read_token` from the top of its loop: with punctuation characters and a pushed-back character,
`nextchar` is the most recent one (`_pushback_chars.pop()`), and no read happens; otherwise
`instream.read(1)` runs, its error is raised, and `''` is EOF. Then one turn (`StepSpec`) runs with
the next turn as its continuation; `finish_eq` gives what a `break` returns. -/
def ReadTokenSpec : Prop :=
  StepSpec ∧
  (∀ (c : Cfg) (q : Bool) (l : Lx), finish c l q = ({ l with token := [] }, outTok c q l.token)) ∧
  ∀ (c : Cfg) (f : Nat) (q : Bool) (e : Nat) (l : Lx),
    (c.punct ≠ [] → ∀ xs x, l.chars = xs ++ [x] →
      readToken c (f + 1) q e l = step c (readToken c f) q e { l with chars := xs } (some x)) ∧
    ((c.punct = [] ∨ l.chars = []) →
      (∀ err, l.src.read1 = .error err → readToken c (f + 1) q e l = .error err) ∧
      (∀ s n, l.src.read1 = .ok (s, n) → readToken c (f + 1) q e l = step c (readToken c f) q e { l with src := s } n))

theorem readTokenSpec_proven : ReadTokenSpec := by
  refine ⟨stepSpec_proven, finish_eq, fun c f q e l => ⟨fun hp xs x hc => ?_, fun h => ⟨fun err he => ?_, fun s n he => ?_⟩⟩⟩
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
