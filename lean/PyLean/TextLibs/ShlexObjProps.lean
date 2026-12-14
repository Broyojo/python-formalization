import PyLean.TextLibs.ShlexProps
import PyLean.TextLibs.PathPxSplit

/-! Whole-body properties of the `shlex` object: `__init__`, `push_token`, `push_source`,
`pop_source`, `get_token`, `sourcehook`, `error_leader`, `__next__`, `split` and `_print_tokens`. -/

namespace PyLean.TextLibs.Shlex

open PyLean PyLean.TextLibs.Path

set_option linter.unusedSimpArgs false

/-! ### `__init__` -/

/-- The ASCII word characters, `Lib/shlex.py:35-36`. -/
def asciiWord (x : Nat) : Prop := (97 ≤ x ∧ x ≤ 122) ∨ (65 ≤ x ∧ x ≤ 90) ∨ (48 ≤ x ∧ x ≤ 57) ∨ x = 95

/-- The Latin-1 letters POSIX mode adds, `Lib/shlex.py:38-39`: `À` to `ÿ` but `×` and `÷`. -/
def latinWord (x : Nat) : Prop := 192 ≤ x ∧ x ≤ 255 ∧ x ≠ 215 ∧ x ≠ 247

instance : DecidablePred asciiWord := fun x => by unfold asciiWord; infer_instance
instance : DecidablePred latinWord := fun x => by unfold latinWord; infer_instance

theorem wordchars_lt (posix : Bool) : ∀ x ∈ wordcharsOf posix, x < 256 := by
  cases posix <;> decide +kernel

theorem wordchars_small (posix : Bool) : ∀ x, x < 256 →
    (x ∈ wordcharsOf posix ↔ asciiWord x ∨ (posix = true ∧ latinWord x)) := by
  cases posix
  · have h : ∀ x, x < 256 → (x ∈ wordcharsOf false ↔ asciiWord x ∨ (false = true ∧ latinWord x)) := by
      decide +kernel
    exact h
  · have h : ∀ x, x < 256 → (x ∈ wordcharsOf true ↔ asciiWord x ∨ (true = true ∧ latinWord x)) := by
      decide +kernel
    exact h

theorem mem_wordchars (posix : Bool) (x : Nat) :
    x ∈ wordcharsOf posix ↔ asciiWord x ∨ (posix = true ∧ latinWord x) := by
  by_cases hx : x < 256
  · exact wordchars_small posix x hx
  · constructor
    · intro h
      exact absurd (wordchars_lt posix x h) hx
    · intro h
      exfalso
      rcases h with h | ⟨_, h⟩
      · unfold asciiWord at h
        omega
      · unfold latinWord at h
        omega

/-- `shlex(instream, infile, posix, punctuation_chars)` sets every attribute: `instream` is a
`StringIO` of a `str`, the stream itself, or `sys.stdin` (and then `infile` is `None`); `eof` is
`None` in POSIX mode and `''` otherwise; the punctuation characters are the string, `'();<>|&'`
for `True`, or none for a false value; and a character is a word character exactly when it is
an ASCII letter, digit or `_`, a Latin-1 letter in POSIX mode, or one of `~-./*?=` when there
are punctuation characters, and is not itself a punctuation character. -/
def ShlexInitSpec : Prop :=
  ∀ (stdin : Src) (inst : InArg) (infile : Inf) (posix : Bool) (pc : PArg),
    let o := init stdin inst infile posix pc
    let P : List Nat := match pc with
      | .str s => s
      | .bool true => [40, 41, 59, 60, 62, 124, 38]
      | _ => []
    (match inst with
      | .none => o.l.src = stdin ∧ o.infile = .none
      | .str s => o.l.src = { data := s } ∧ o.infile = infile
      | .stream s => o.l.src = s ∧ o.infile = infile) ∧
    o.eof = (if posix then none else some []) ∧
    o.c.posix = posix ∧ o.c.commenters = [35] ∧ o.c.whitespace = [32, 9, 13, 10] ∧
    o.c.whitespaceSplit = false ∧ o.c.quotes = [39, 34] ∧ o.c.escape = [92] ∧
    o.c.escapedquotes = [34] ∧ o.c.punct = P ∧
    (∀ x, x ∈ o.c.wordchars ↔
      (asciiWord x ∨ (posix = true ∧ latinWord x) ∨ (P ≠ [] ∧ x ∈ [126, 45, 46, 47, 42, 63, 61])) ∧ x ∉ P) ∧
    o.l.state = some 32 ∧ o.l.token = [] ∧ o.l.lineno = 1 ∧ o.l.pushback = [] ∧ o.l.chars = [] ∧
    o.filestack = [] ∧ o.source = none

theorem punct_true : punctOf (.bool true) = [40, 41, 59, 60, 62, 124, 38] := by decide

theorem mem_defaults_word (posix : Bool) (P : List Nat) (x : Nat) :
    x ∈ (defaults posix P).wordchars ↔
      (asciiWord x ∨ (posix = true ∧ latinWord x) ∨ (P ≠ [] ∧ x ∈ [126, 45, 46, 47, 42, 63, 61])) ∧ x ∉ P := by
  unfold defaults
  by_cases hP : P = []
  · subst hP
    simp [mem_wordchars]
  · have hE : P.isEmpty = false := by simpa using hP
    have hx : toCps "~-./*?=" = [126, 45, 46, 47, 42, 63, 61] := by decide
    have hc : ∀ y, ((!P.contains y) = true) ↔ y ∉ P := by intro y; simp
    simp only [hE, Bool.false_eq_true, if_false, List.mem_filter, List.mem_append, mem_wordchars, hx, hc]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨h1.elim .inl (fun h => .inr (.inl h)), h2⟩
      · exact ⟨.inr (.inr ⟨hP, h1⟩), h2⟩
    · rintro ⟨h1 | h1 | ⟨_, h1⟩, h2⟩
      · exact ⟨.inl (.inl h1), h2⟩
      · exact ⟨.inl (.inr h1), h2⟩
      · exact ⟨.inr h1, h2⟩

theorem shlexInitSpec_proven : ShlexInitSpec := by
  intro stdin inst infile posix pc
  have hP : punctOf pc = (match pc with
      | .str s => s
      | .bool true => [40, 41, 59, 60, 62, 124, 38]
      | _ => []) := by
    cases pc with
    | none => rfl
    | bool b => cases b <;> rfl
    | str s => rfl
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun x => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases inst <;> exact ⟨rfl, rfl⟩
  · exact hP
  · have h := mem_defaults_word posix (punctOf pc) x
    rw [hP] at h
    exact h

/-! ### `push_token` -/

/-- `push_token(tok)` puts `tok` at the front of the pushback stack and changes nothing else:
the next `get_token` returns `tok` and leaves the lexer exactly as it was before the push, so
tokens come back last in, first out, ahead of any already pushed. -/
def PushTokenSpec : Prop :=
  ∀ (H : Hook) (n : Nat) (o : Obj) (t : List Nat),
    (pushToken o t).l.pushback = t :: o.l.pushback ∧
    getTok H (n + 1) (pushToken o t) = .ok (o, some t)

theorem pushTokenSpec_proven : PushTokenSpec := by
  intro H n o t
  refine ⟨rfl, ?_⟩
  rw [pushToken, getTok]

/-! ### `push_source` and `pop_source` -/

/-- `push_source(newstream, newfile)` stacks the current `(infile, instream, lineno)` at the front
of `filestack`, reads `newstream` (a `StringIO` of a `str`) as file `newfile` from line 1, and
keeps the state, the token, the pushback and every setting. When the new stream closes cleanly,
`pop_source` then restores the lexer, with its state `' '`. -/
def PushSourceSpec : Prop :=
  ∀ (o : Obj) (ns : StreamArg) (nf : Inf),
    let o' := pushSource o ns nf
    o'.filestack = (o.infile, o.l.src, o.l.lineno) :: o.filestack ∧
    o'.infile = nf ∧
    o'.l.src = (match ns with | .str s => { data := s } | .stream s => s) ∧
    o'.l.lineno = 1 ∧
    o'.l.state = o.l.state ∧ o'.l.token = o.l.token ∧ o'.l.pushback = o.l.pushback ∧
    o'.l.chars = o.l.chars ∧ o'.c = o.c ∧ o'.eof = o.eof ∧ o'.source = o.source ∧
    (o'.l.src.closeErr = none → popSource o' = .ok { o with l := { o.l with state := some 32 } })

theorem pushSourceSpec_proven : PushSourceSpec := by
  intro o ns nf
  refine ⟨rfl, rfl, by cases ns <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => ?_⟩
  simp only [popSource] at h ⊢
  rw [h]
  rfl

/-- `pop_source()` closes the current stream first, and its error is raised; then an empty stack
raises `IndexError`; otherwise the file, stream and line number on top of the stack come back,
the state is `' '`, and nothing else changes. -/
def PopSourceSpec : Prop :=
  ∀ o : Obj,
    (∀ e, o.l.src.closeErr = some e → popSource o = .error e) ∧
    (o.l.src.closeErr = none → o.filestack = [] →
      popSource o = .error (.indexError "pop from an empty deque")) ∧
    (∀ inf s n r, o.l.src.closeErr = none → o.filestack = (inf, s, n) :: r →
      ∃ o', popSource o = .ok o' ∧ o'.infile = inf ∧ o'.l.src = s ∧ o'.l.lineno = n ∧
        o'.filestack = r ∧ o'.l.state = some 32 ∧ o'.l.token = o.l.token ∧
        o'.l.pushback = o.l.pushback ∧ o'.l.chars = o.l.chars ∧ o'.c = o.c ∧ o'.eof = o.eof ∧
        o'.source = o.source)

theorem popSourceSpec_proven : PopSourceSpec := by
  intro o
  refine ⟨fun e h => by simp [popSource, h], fun h1 h2 => by simp [popSource, h1, h2],
    fun inf s n r h1 h2 => ?_⟩
  refine ⟨{ o with infile := inf, filestack := r, l := { o.l with src := s, lineno := n, state := some 32 } },
    by simp only [popSource, h1, h2], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### `get_token` -/

/-- The lexer of the witness: non-POSIX, reading `x source inc y`, with `source = 'source'` and a
`sourcehook` that opens `inc` as the text `p q`. -/
def incObj : Obj :=
  { init {data := []} (.str (toCps "x source inc y")) .none false (.bool false) with source := some (toCps "source") }

def incHook : Hook := fun o t =>
  if t == some (toCps "inc") then .ok (o, some (.str (toCps "inc"), .str (toCps "p q"))) else .ok (o, none)

/-- `get_token()`, every branch: a pushed-back token is returned first, with no read and no
inclusion; otherwise `read_token` runs from a fresh `quoted = False`, `escapedstate = ' '` and its
error is raised. While the token equals `source` (only when `source` is set), the next raw token
goes to `self.sourcehook`, a true result `(newfile, newstream)` is pushed with `push_source`, and
`get_token` runs again. While the token equals `eof`, an empty stack returns `eof`, and otherwise
`pop_source` runs (its error is raised) and `get_token` runs again. Any other token is returned.
The witness reads an included file in the middle of the text and goes back to the outer one at its
end, as `shlex.shlex` does on 3.15.2. -/
def GetTokenSpec : Prop :=
  (∀ n o, readTokO n o = match readToken o.c n false 32 o.l with
    | .error e => .error e
    | .ok (l, t) => .ok ({ o with l }, t)) ∧
  (∀ (H : Hook) (n : Nat),
    (∀ o t r, o.l.pushback = t :: r →
      getTok H (n + 1) o = .ok ({ o with l := { o.l with pushback := r } }, some t)) ∧
    (∀ o, o.l.pushback = [] →
      (∀ e, readTokO n o = .error e → getTok H (n + 1) o = .error e) ∧
      (∀ o1 raw, readTokO n o = .ok (o1, raw) → o1.source = none →
        getTok H (n + 1) o = eofLoop H n o1 raw) ∧
      (∀ o1 raw, readTokO n o = .ok (o1, raw) → o1.source ≠ none →
        (∀ e, srcLoop H n o1 raw = .error e → getTok H (n + 1) o = .error e) ∧
        (∀ o2 raw2, srcLoop H n o1 raw = .ok (o2, raw2) → getTok H (n + 1) o = eofLoop H n o2 raw2))) ∧
    (∀ o raw, raw ≠ o.source → srcLoop H n o raw = .ok (o, raw)) ∧
    (∀ o raw, raw = o.source →
      srcLoop H (n + 1) o raw =
        match readTokO n o with
        | .error e => .error e
        | .ok (o1, tok) =>
          match H o1 tok with
          | .error e => .error e
          | .ok (o2, none) =>
            match getTok H n o2 with
            | .error e => .error e
            | .ok (o3, raw3) => srcLoop H n o3 raw3
          | .ok (o2, some (nf, ns)) =>
            match getTok H n (pushSource o2 ns nf) with
            | .error e => .error e
            | .ok (o3, raw3) => srcLoop H n o3 raw3) ∧
    (∀ o raw, raw ≠ o.eof → eofLoop H n o raw = .ok (o, raw)) ∧
    (∀ o raw, raw = o.eof → o.filestack = [] → eofLoop H (n + 1) o raw = .ok (o, o.eof)) ∧
    (∀ o raw x r, raw = o.eof → o.filestack = x :: r →
      eofLoop H (n + 1) o raw =
        match popSource o with
        | .error e => .error e
        | .ok o1 =>
          match getTok H n o1 with
          | .error e => .error e
          | .ok (o2, raw2) => eofLoop H n o2 raw2)) ∧
  listAll incHook 40 10 incObj = .ok [some (toCps "x"), some (toCps "p"), some (toCps "q"), some (toCps "y")]

theorem srcLoop_ne (H : Hook) (n : Nat) (o : Obj) (raw : Option (List Nat)) (h : raw ≠ o.source) :
    srcLoop H n o raw = .ok (o, raw) := by
  have hb : (raw == o.source) = false := by simpa using h
  cases n <;> simp [srcLoop, hb]

theorem eofLoop_ne (H : Hook) (n : Nat) (o : Obj) (raw : Option (List Nat)) (h : raw ≠ o.eof) :
    eofLoop H n o raw = .ok (o, raw) := by
  have hb : (raw == o.eof) = false := by simpa using h
  cases n <;> simp [eofLoop, hb]

theorem getTokenSpec_proven : GetTokenSpec := by
  refine ⟨fun n o => rfl, fun H n => ⟨fun o t r h => ?_, fun o h => ⟨fun e he => ?_, fun o1 raw hr hs => ?_,
    fun o1 raw hr hs => ⟨fun e he => ?_, fun o2 raw2 he => ?_⟩⟩,
    fun o raw h => srcLoop_ne H n o raw h, fun o raw h => ?_, fun o raw h => eofLoop_ne H n o raw h,
    fun o raw h1 h2 => ?_, fun o raw x r h1 h2 => ?_⟩, by decide +kernel⟩
  · rw [getTok, h]
  · rw [getTok, h]
    simp only
    rw [he]
  · rw [getTok, h]
    simp only
    rw [hr]
    simp [hs]
  · rw [getTok, h]
    simp only
    rw [hr]
    have : o1.source.isSome = true := by cases h' : o1.source <;> simp_all
    simp only [this, if_true, he]
  · rw [getTok, h]
    simp only
    rw [hr]
    have : o1.source.isSome = true := by cases h' : o1.source <;> simp_all
    simp only [this, if_true, he]
  · have hb : (raw == o.source) = true := by simp [h]
    rw [srcLoop]
    simp only [hb, if_true]
    cases readTokO n o with
    | error e => rfl
    | ok p =>
      obtain ⟨o1, tok⟩ := p
      simp only
      cases H o1 tok with
      | error e => rfl
      | ok q =>
        obtain ⟨o2, spec⟩ := q
        cases spec with
        | none => rfl
        | some x => obtain ⟨nf, ns⟩ := x; rfl
  · have hb : (raw == o.eof) = true := by simp [h1]
    rw [eofLoop]
    simp [hb, h2]
  · have hb : (raw == o.eof) = true := by simp [h1]
    rw [eofLoop]
    simp only [hb, if_true, h2]
    rfl

/-! ### `sourcehook` -/

/-- `sourcehook(newfile)`: `None` and `''` raise as `newfile[0]` does; a leading `"` drops the
first and last characters; a relative name (not starting with `/`) is joined to the directory of
a `str` `infile` the way `posixpath.join(posixpath.dirname(infile), newfile)` does (the reviewed
`dirname` and `join` laws are part of the statement); then `open` gets that name, its error is
raised, and the hook returns the name and the opened stream, leaving the lexer alone. -/
def SourcehookSpec : Prop :=
  PxIsabsSpec ∧ PxDirnameSpec ∧ JoinLaw ∧
  ∀ (opn : List Nat → Py Src) (o : Obj),
    sourcehook opn o none = .error (.typeError "'NoneType' object is not subscriptable") ∧
    sourcehook opn o (some []) = .error (.indexError "string index out of range") ∧
    ∀ (c : Nat) (r : List Nat),
      let nf := if c = 34 then r.dropLast else c :: r
      let res (P : List Nat) : Py (Obj × Option (Inf × StreamArg)) :=
        match opn P with
        | .error e => .error e
        | .ok s => .ok (o, some (.str P, .stream s))
      ((∀ inf, o.infile ≠ .str inf) → sourcehook opn o (some (c :: r)) = res nf) ∧
      (∀ inf, o.infile = .str inf → nf.head? = some 47 → sourcehook opn o (some (c :: r)) = res nf) ∧
      (∀ inf D, o.infile = .str inf → nf.head? ≠ some 47 → dirnameP (.val ⟨false, inf⟩) = .ok ⟨false, D⟩ →
        sourcehook opn o (some (c :: r)) =
          res (if D.isEmpty then nf else if D.getLast? = some 47 then D ++ nf else D ++ [47] ++ nf))

theorem nf_eq (c : Nat) (r : List Nat) :
    (if (c == 34) = true then ((c :: r).drop 1).dropLast else c :: r) =
      (if c = 34 then r.dropLast else c :: r) := by
  by_cases h : c = 34 <;> simp [h]

theorem sourcehookSpec_proven : SourcehookSpec := by
  refine ⟨pxIsabsSpec_proven, pxDirnameSpec_proven, joinLaw_proven, fun opn o => ⟨rfl, rfl, fun c r => ?_⟩⟩
  intro nf res
  have hnf : (if (c == 34) = true then ((c :: r).drop 1).dropLast else c :: r) = nf := nf_eq c r
  refine ⟨fun hi => ?_, fun inf hi hh => ?_, fun inf D hi hh hd => ?_⟩
  · simp only [sourcehook, hnf]
    cases h : o.infile with
    | str inf => exact absurd h (hi inf)
    | none =>
      simp only [bind, Except.bind, pure, Except.pure, res]
      cases opn nf <;> rfl
    | obj x =>
      simp only [bind, Except.bind, pure, Except.pure, res]
      cases opn nf <;> rfl
  · simp only [sourcehook, hnf, hi]
    have ha : isabsP (.val ⟨false, nf⟩) = .ok true := by
      rw [(pxIsabsSpec_proven (.val ⟨false, nf⟩)).2 ⟨false, nf⟩ rfl]
      simp [hh]
    simp only [bind, Except.bind, ha, pure, Except.pure, res]
    cases opn nf <;> rfl
  · simp only [sourcehook, hnf, hi]
    have ha : isabsP (.val ⟨false, nf⟩) = .ok false := by
      rw [(pxIsabsSpec_proven (.val ⟨false, nf⟩)).2 ⟨false, nf⟩ rfl]
      simp [hh]
    have hj := joinLaw_proven D nf false
    have hh' : ¬ ((nf.head? == some 47) = true) := by simpa using hh
    simp only [bind, Except.bind, ha, hd, Bool.not_false, if_true, pure, Except.pure]
    rw [hj]
    by_cases hD : D.isEmpty = true
    · simp only [hD, hh', or_true, if_true, res]
      cases opn nf <;> rfl
    · by_cases hl : D.getLast? = some 47
      · have hl' : (D.getLast? == some 47) = true := by simp [hl]
        simp only [hD, hh', or_false, if_false, Bool.false_eq_true, hl', if_true, res, if_pos hl]
        cases opn (D ++ nf) <;> rfl
      · have hl' : (D.getLast? == some 47) = false := by simpa using hl
        simp only [hD, hh', or_false, if_false, Bool.false_eq_true, hl', res, if_neg hl]
        cases opn (D ++ [47] ++ nf) <;> rfl

/-! ### `__next__` and `split` -/

/-- `__next__`: the error of `get_token` is raised; a token equal to `eof` (`None` in POSIX mode,
`''` otherwise, or whatever the user set) is `StopIteration`; any other token is returned. -/
def ShlexNextSpec : Prop :=
  ∀ (H : Hook) (n : Nat) (o : Obj),
    (∀ e, getTok H n o = .error e → nextTok H n o = .error e) ∧
    (∀ o' t, getTok H n o = .ok (o', t) →
      nextTok H n o = if t = o'.eof then .error .stopIteration else .ok (o', t))

theorem shlexNextSpec_proven : ShlexNextSpec := by
  intro H n o
  refine ⟨fun e h => by simp [nextTok, h], fun o' t h => ?_⟩
  simp only [nextTok, h]
  by_cases ht : t = o'.eof <;> simp [ht]

/-- `split(s, comments, posix)`: `None` raises `ValueError`; otherwise it is `list()` of a lexer
built by `shlex(s, posix=posix)` (a `str` read through a `StringIO`, a stream as it is) with
`whitespace_split` on and no comment characters unless `comments`. -/
def ShlexSplitSpec : Prop :=
  ShlexInitSpec ∧
  ∀ (cm px : Bool),
    split none cm px = .error (.valueError "s argument must not be None") ∧
    ∀ a, split (some a) cm px =
      listAll (fun o _ => .ok (o, none)) (splitFuel a * 2 + 8) (splitFuel a + 2)
        (let o := init {data := []} (match a with | .str x => .str x | .stream x => .stream x) .none px (.bool false)
         { o with c := { o.c with whitespaceSplit := true, commenters := if cm then [35] else [] } })

theorem shlexSplitSpec_proven : ShlexSplitSpec := by
  refine ⟨shlexInitSpec_proven, fun cm px => ⟨rfl, fun a => ?_⟩⟩
  cases cm <;> rfl

/-! ### `error_leader` -/

/-- `"\"%s\", line %d: "` of a file name and a line number's digits. -/
def leader (s d : List Nat) : List Nat := [34] ++ s ++ toCps "\", line " ++ d ++ toCps ": "

/-- `str(v)` of an `int`, by the reviewed `long_to_decimal_string`. -/
def decD (lim : Nat) (v : Int) : Py (List Nat) :=
  (LongObj.longToDecimalString lim (LongObj.Long.ofInt v)).map (·.map Char.toNat)

/-- `error_leader(infile, lineno)`: `None` for either means the lexer's own `infile` or `lineno`
(an explicit `''` or `0` is kept). The file name is formatted first with `%s` (`None` prints as
`None`, a `str` as itself, another object by its `str()`, whose error is raised), then the line
with `%d`: an `int` by `str(int)` (the reviewed `StrIntExact`, so the 4300-digit limit's
`ValueError`), an object `int()` accepts by its result, a `TypeError` of `int()` and an object
`%d` rejects as `TypeError: format argument 2: %d requires a real number, not T`, and another error
of `int()` as itself. -/
def ErrorLeaderSpec : Prop :=
  LongObj.StrIntExact ∧
  ∀ (lim : Nat) (o : Obj),
    (∀ ln, errorLeader lim o .none ln = errorLeader lim o o.infile ln) ∧
    (∀ inf, errorLeader lim o inf .none = errorLeader lim o inf (.int o.l.lineno)) ∧
    (o.infile = .none → ∀ v, errorLeader lim o .none (.int v) = (decD lim v).map (leader (toCps "None"))) ∧
    (∀ (s : List Nat) (v : Int), errorLeader lim o (.str s) (.int v) = (decD lim v).map (leader s)) ∧
    (∀ (e : PyExc) (ln : LArg), errorLeader lim o (.obj (.error e)) ln = .error e) ∧
    (∀ (s : List Nat) (v : Int), errorLeader lim o (.obj (.ok s)) (.int v) = (decD lim v).map (leader s)) ∧
    (∀ (s : List Nat) (tn : String) (v : Int),
      errorLeader lim o (.str s) (.num tn (.ok v)) = (decD lim v).map (leader s)) ∧
    (∀ (s : List Nat) (tn m : String),
      errorLeader lim o (.str s) (.num tn (.error (.typeError m))) =
        .error (.typeError s!"format argument 2: %d requires a real number, not {tn}")) ∧
    (∀ (s : List Nat) (tn : String) (e : PyExc), (∀ m, e ≠ .typeError m) →
      errorLeader lim o (.str s) (.num tn (.error e)) = .error e) ∧
    (∀ (s : List Nat) (tn : String),
      errorLeader lim o (.str s) (.other tn) =
        .error (.typeError s!"format argument 2: %d requires a real number, not {tn}"))

theorem errorLeaderSpec_proven : ErrorLeaderSpec := by
  refine ⟨LongObj.strIntExact_proven, fun lim o => ⟨fun ln => ?_, fun inf => ?_, fun h v => ?_,
    fun s v => ?_, fun e ln => ?_, fun s v => ?_, fun s tn v => ?_, fun s tn m => ?_,
    fun s tn e he => ?_, fun s tn => ?_⟩⟩
  · cases ln <;> cases h : o.infile <;> simp [errorLeader, h]
  · cases inf <;> rfl
  · simp only [errorLeader, h, fmtS, fmtD, decD, bind, Except.bind, pure, Except.pure]
    cases LongObj.longToDecimalString lim (LongObj.Long.ofInt v) <;> rfl
  · simp only [errorLeader, fmtS, fmtD, decD, bind, Except.bind, pure, Except.pure]
    cases LongObj.longToDecimalString lim (LongObj.Long.ofInt v) <;> rfl
  · cases ln <;> rfl
  · simp only [errorLeader, fmtS, fmtD, decD, bind, Except.bind, pure, Except.pure]
    cases LongObj.longToDecimalString lim (LongObj.Long.ofInt v) <;> rfl
  · simp only [errorLeader, fmtS, fmtD, decD, bind, Except.bind, pure, Except.pure]
    cases LongObj.longToDecimalString lim (LongObj.Long.ofInt v) <;> rfl
  · rfl
  · cases e <;> first | rfl | exact absurd rfl (he _)
  · rfl

/-! ### `_print_tokens` -/

/-- `_print_tokens(lexer)`: the error of `get_token` ends it with nothing more printed; `None` or
`''` ends it; any other token prints `Token: ` and its `repr` and goes on. The witness: in POSIX
mode the empty token of `a '' b` is false, so only `Token: 'a'` is printed. -/
def PrintTokensSpec : Prop :=
  (∀ (H : Hook) (n k : Nat) (o : Obj),
    (∀ e, getTok H n o = .error e → printTokens H n (k + 1) o = ([], .error e)) ∧
    (∀ o', getTok H n o = .ok (o', none) → printTokens H n (k + 1) o = ([], .ok o')) ∧
    (∀ o', getTok H n o = .ok (o', some []) → printTokens H n (k + 1) o = ([], .ok o')) ∧
    (∀ o' c cs, getTok H n o = .ok (o', some (c :: cs)) →
      printTokens H n (k + 1) o =
        ((toCps "Token: " ++ UnicodeObj.unicodeRepr (c :: cs)) :: (printTokens H n k o').1,
          (printTokens H n k o').2))) ∧
  (printTokens (fun o _ => .ok (o, none)) 30 5
    (init {data := []} (.str (toCps "a '' b")) .none true (.bool false))).1 = [toCps "Token: 'a'"]

theorem printTokensSpec_proven : PrintTokensSpec := by
  refine ⟨fun H n k o => ⟨fun e h => ?_, fun o' h => ?_, fun o' h => ?_, fun o' c cs h => ?_⟩, by decide +kernel⟩
  · rw [printTokens, h]
  · rw [printTokens, h]
  · rw [printTokens, h]
  · rw [printTokens, h]

end PyLean.TextLibs.Shlex
