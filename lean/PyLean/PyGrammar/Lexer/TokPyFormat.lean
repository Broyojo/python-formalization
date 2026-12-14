import PyLean.PyGrammar.Lexer.TokPyRepr

/-!
`_format_tokens(tokens, *, color=False, exact=False)`, `Lib/tokenize.py:535-556` (new in 3.15), a
generator, by what its `k`-th `next()` does.

Scope, stated: `_colorize.get_theme` is a parameter (`GetTheme`: what it returns or raises for
`force_no_color`); the theme's `syntax` and `tokenize` attributes are objects whose attribute
reads return a `str` or raise, the same each time (the `_colorize` themes are frozen dataclasses
of `str`); the tokens are `TokenInfo`s with the field types `tokenize` makes (`FTok`); the
iterable is any iterable (`iter()` raising, or finitely many items then `StopIteration` or an
exception, as in `TokPyUntok`). `send`, `throw` and `close` are out of scope.
-/

namespace PyLean.PyGrammar.Lexer.TokPy

open PyLean PyLean.PyGrammar

/-- An object's attribute reads, by name: a `str` or an exception. -/
abbrev Attrs := String → Except Exn (List Nat)

/-- A theme object: what reading `theme.syntax` and `theme.tokenize` does. -/
structure FTheme where
  syn : Except Exn Attrs
  tok : Except Exn Attrs

/-- `_colorize.get_theme(force_no_color=b)`. -/
abbrev GetTheme := Bool → Except Exn FTheme

/-- A `TokenInfo(type, string, start, end, line)`; `line` is not read. -/
structure FTok where
  type : Int
  string : List Nat
  start : Int × Int
  stop : Int × Int

/-- `KeyError(k)` of an `int` key. -/
def keyErrOf (k : Int) : Exn :=
  { mro := ["KeyError", "LookupError", "Exception", "BaseException"], msg := toString k }

/-- `str(i)` of an `int`. -/
def intS (i : Int) : List Nat := lit (toString i)

/-- `format(s, '<15')` of a `str`: `s` padded with spaces to 15 characters. -/
def ljust15 (s : List Nat) : List Nat := s ++ List.replicate (15 - s.length) 32

/-- One iteration of the loop, `Lib/tokenize.py:541-556`, with `s = theme.syntax`, `t =
theme.tokenize` and `token_colors`. The f-strings evaluate left to right, so the reads of
`t.position` and `t.delimiter` come first; `token_colors.get(token.type, s.reset)` reads
`s.reset` before the lookup; `tok_name[...]` may raise `KeyError`; `s.reset` is read again in the
`yield`. -/
def fmtLine (s t : Attrs) (colors : List (Nat × List Nat)) (exact : Bool) (tk : FTok) :
    Except Exn (List Nat) := do
  let p1 ← t "position"
  let d1 ← t "delimiter"
  let p2 ← t "position"
  let d2 ← t "delimiter"
  let p3 ← t "position"
  let d3 ← t "delimiter"
  let p4 ← t "position"
  let d4 ← t "delimiter"
  let tokenRange := p1 ++ intS tk.start.1 ++ d1 ++ lit "," ++ p2 ++ intS tk.start.2 ++ d2 ++
    lit "-" ++ p3 ++ intS tk.stop.1 ++ d3 ++ lit "," ++ p4 ++ intS tk.stop.2 ++ d4 ++ lit ":"
  let reset ← s "reset"
  let tokenColor := match (if tk.type < 0 then none else colors.lookup tk.type.toNat) with
    | some c => c
    | none => reset
  let tokenName ← tokNameGet (if exact then exactType tk.type (strOf tk.string) else tk.type)
  let visibleRange := intS tk.start.1 ++ lit "," ++ intS tk.start.2 ++ lit "-" ++
    intS tk.stop.1 ++ lit "," ++ intS tk.stop.2 ++ lit ":"
  let reset2 ← s "reset"
  return tokenRange ++ strMul [32] (20 - (visibleRange.length : Int)) ++ tokenColor ++
    ljust15 (lit tokenName) ++ reset2 ++ ljust15 (UnicodeObj.unicodeRepr tk.string)

/-- What one `next()` of `_format_tokens` does. -/
inductive FOut where
  | yield (line : List Nat)
  | stop
  | raise (e : Exn)
  deriving Repr, DecidableEq, Inhabited

/-- The generator's frame: not started, in the loop, or finished. -/
inductive FState where
  | init
  | loop (items : List FTok) (fin : Option Exn) (s t : Attrs) (colors : List (Nat × List Nat))
  | done

/-- The next item of the loop. -/
def fPull (exact : Bool) (items : List FTok) (fin : Option Exn) (s t : Attrs)
    (colors : List (Nat × List Nat)) : FState × FOut :=
  match items with
  | [] => (.done, match fin with | none => .stop | some e => .raise e)
  | tk :: rest =>
    match fmtLine s t colors exact tk with
    | .ok l => (.loop rest fin s t colors, .yield l)
    | .error e => (.done, .raise e)

/-- One `next()` of `_format_tokens(tokens, color=color, exact=exact)`, `Lib/tokenize.py:535-556`:
the first runs the body from the top (`get_theme`, the two attribute reads, `_get_token_colors`,
`iter(tokens)`). -/
def fStep (G : GetTheme) (color exact : Bool) (toks : Except Exn (List FTok × Option Exn)) :
    FState → FState × FOut
  | .init =>
    match G (!color) with
    | .error e => (.done, .raise e)
    | .ok th =>
      match th.syn with
      | .error e => (.done, .raise e)
      | .ok s =>
        match th.tok with
        | .error e => (.done, .raise e)
        | .ok t =>
          match getTokenColors s t with
          | .error e => (.done, .raise e)
          | .ok colors =>
            match toks with
            | .error e => (.done, .raise e)
            | .ok (items, fin) => fPull exact items fin s t colors
  | .loop items fin s t colors => fPull exact items fin s t colors
  | .done => (.done, .stop)

/-- Drive the generator: what the `k`-th `next()` (from 0) does. -/
def fNth (step : FState → FState × FOut) (st : FState) : Nat → FOut
  | 0 => (step st).2
  | k + 1 => fNth step (step st).1 k

/-- `_format_tokens(...)`, by its `next()`s. -/
def formatTokens (G : GetTheme) (color exact : Bool) (toks : Except Exn (List FTok × Option Exn)) :
    Nat → FOut :=
  fNth (fStep G color exact toks) .init

/-- One line of `_format_tokens`, `Lib/tokenize.py:541-556`, for every token, theme and color
table: the first failing read among `t.position`, `t.delimiter`, `s.reset` (in that order) raises;
then `tok_name` of the exact type (`ExactTypeSpec`) or the type raises `KeyError` when the number
has no name (`TokenInfoReprSpec`); otherwise the line is the colored range
`P r D , P c D - P r' D , P c' D :`, then spaces up to column 20 of the uncolored range `r,c-r',c':`
(none if it is longer), the token's color (`s.reset` for a type without one), the name padded to
15, `s.reset`, and `repr(string)` padded to 15. -/
def FmtLineSpec : Prop :=
  ∀ (s t : Attrs) (colors : List (Nat × List Nat)) (exact : Bool) (tk : FTok),
    (∀ e, t "position" = .error e → fmtLine s t colors exact tk = .error e) ∧
    (∀ P e, t "position" = .ok P → t "delimiter" = .error e → fmtLine s t colors exact tk = .error e) ∧
    (∀ P D e, t "position" = .ok P → t "delimiter" = .ok D → s "reset" = .error e →
      fmtLine s t colors exact tk = .error e) ∧
    (∀ P D R, t "position" = .ok P → t "delimiter" = .ok D → s "reset" = .ok R →
      ((∀ n, ((if exact then exactType tk.type (strOf tk.string) else tk.type), n) ∉ tokNameTable) →
        fmtLine s t colors exact tk = .error (keyErrOf
          (if exact then exactType tk.type (strOf tk.string) else tk.type))) ∧
      (∀ n C, ((if exact then exactType tk.type (strOf tk.string) else tk.type), n) ∈ tokNameTable →
        ((0 ≤ tk.type ∧ colors.lookup tk.type.toNat = some C) ∨
          ((tk.type < 0 ∨ colors.lookup tk.type.toNat = none) ∧ C = R)) →
        fmtLine s t colors exact tk = .ok (
          P ++ lit (toString tk.start.1) ++ D ++ lit "," ++ P ++ lit (toString tk.start.2) ++ D ++
          lit "-" ++ P ++ lit (toString tk.stop.1) ++ D ++ lit "," ++ P ++ lit (toString tk.stop.2) ++
          D ++ lit ":" ++
          List.replicate (20 - (lit (toString tk.start.1) ++ lit "," ++ lit (toString tk.start.2) ++
            lit "-" ++ lit (toString tk.stop.1) ++ lit "," ++ lit (toString tk.stop.2) ++
            lit ":").length) 32 ++ C ++
          lit n ++ List.replicate (15 - (lit n).length) 32 ++ R ++
          UnicodeObj.unicodeRepr tk.string ++
            List.replicate (15 - (UnicodeObj.unicodeRepr tk.string).length) 32)))

theorem flatten_replicate_single (k a : Nat) : (List.replicate k [a]).flatten = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem strMul_space (n : Nat) : strMul [32] (20 - (n : Int)) = List.replicate (20 - n) 32 := by
  unfold strMul
  rw [flatten_replicate_single]
  congr 1
  omega

theorem fmtLineSpec_proven : FmtLineSpec := by
  intro s t colors exact tk
  refine ⟨fun e h => ?_, fun P e hp h => ?_, fun P D e hp hd h => ?_, fun P D R hp hd hr => ⟨fun hn => ?_,
    fun n C hn hc => ?_⟩⟩
  · simp [fmtLine, h, bind, Except.bind]
  · simp [fmtLine, hp, h, bind, Except.bind]
  · simp [fmtLine, hp, hd, h, bind, Except.bind]
  · have hl : tokNameTable.lookup (if exact then exactType tk.type (strOf tk.string) else tk.type) = none := by
      cases h : tokNameTable.lookup (if exact then exactType tk.type (strOf tk.string) else tk.type) with
      | none => rfl
      | some m => exact absurd (mem_of_lookup _ _ _ h) (hn m)
    simp only [fmtLine, hp, hd, hr, bind, Except.bind, tokNameGet, hl, keyErrOf]
  · have hl := lookup_of_mem _ _ n hn tokNameTable_nodup
    have hcol : (match (if tk.type < 0 then none else colors.lookup tk.type.toNat) with
        | some c => c | none => R) = C := by
      rcases hc with ⟨h0, h1⟩ | ⟨h0 | h0, rfl⟩
      · have : ¬ tk.type < 0 := by omega
        simp [this, h1]
      · simp [h0]
      · by_cases h2 : tk.type < 0 <;> simp [h2, h0]
    simp only [fmtLine, hp, hd, hr, bind, Except.bind, tokNameGet, hl, pure, Except.pure, hcol,
      intS, ljust15, strMul_space, List.append_assoc]

/-- `_format_tokens(tokens, color=color, exact=exact)`, `Lib/tokenize.py:535-556`, for every theme,
iterable and flags, by its `next()`s (`FmtLineSpec` for each line): nothing runs at the call; the
first `next()` calls `get_theme(force_no_color=not color)`, reads `theme.syntax` and
`theme.tokenize`, runs `_get_token_colors` (`TokenColorsSpec`) and `iter(tokens)`, and the first of
these to raise is raised by it, after which the generator is finished; otherwise the `k`-th
`next()` yields the line of the `k`-th token while the lines before it were made, the first
token whose line raises makes that `next()` raise and ends the generator, and after the last
token the iterator's end (`StopIteration`, or its exception) ends it. -/
def FormatTokensSpec : Prop :=
  FmtLineSpec ∧
  ∀ (G : GetTheme) (color exact : Bool) (toks : Except Exn (List FTok × Option Exn)),
    let F := formatTokens G color exact toks
    (∀ e, G (!color) = .error e → F 0 = .raise e ∧ ∀ k, F (k + 1) = .stop) ∧
    ∀ th, G (!color) = .ok th →
    (∀ e, th.syn = .error e → F 0 = .raise e ∧ ∀ k, F (k + 1) = .stop) ∧
    ∀ s, th.syn = .ok s →
    (∀ e, th.tok = .error e → F 0 = .raise e ∧ ∀ k, F (k + 1) = .stop) ∧
    ∀ t, th.tok = .ok t →
    (∀ e, getTokenColors s t = .error e → F 0 = .raise e ∧ ∀ k, F (k + 1) = .stop) ∧
    ∀ colors, getTokenColors s t = .ok colors →
    (∀ e, toks = .error e → F 0 = .raise e ∧ ∀ k, F (k + 1) = .stop) ∧
    ∀ items fin, toks = .ok (items, fin) →
      (∀ k l, (∀ i < k, ∃ tk l', items[i]? = some tk ∧ fmtLine s t colors exact tk = .ok l') →
        (∃ tk, items[k]? = some tk ∧ fmtLine s t colors exact tk = .ok l) → F k = .yield l) ∧
      (∀ k e, (∀ i < k, ∃ tk l', items[i]? = some tk ∧ fmtLine s t colors exact tk = .ok l') →
        (∃ tk, items[k]? = some tk ∧ fmtLine s t colors exact tk = .error e) →
        F k = .raise e ∧ ∀ j, k < j → F j = .stop) ∧
      ((∀ i < items.length, ∃ tk l', items[i]? = some tk ∧ fmtLine s t colors exact tk = .ok l') →
        F items.length = (match fin with | none => .stop | some e => .raise e) ∧
        ∀ j, items.length < j → F j = .stop)

theorem fNth_done (step : FState → FState × FOut) (h : step .done = (.done, .stop)) :
    ∀ k, fNth step .done k = .stop := by
  intro k; induction k with
  | zero => simp [fNth, h]
  | succ k ih => simp [fNth, h, ih]

theorem fLoop (G : GetTheme) (color exact : Bool) (toks : Except Exn (List FTok × Option Exn))
    (fin : Option Exn) (s t : Attrs) (colors : List (Nat × List Nat)) :
    ∀ items : List FTok,
      (∀ k l, (∀ i < k, ∃ tk l', items[i]? = some tk ∧ fmtLine s t colors exact tk = .ok l') →
        (∃ tk, items[k]? = some tk ∧ fmtLine s t colors exact tk = .ok l) →
        fNth (fStep G color exact toks) (.loop items fin s t colors) k = .yield l) ∧
      (∀ k e, (∀ i < k, ∃ tk l', items[i]? = some tk ∧ fmtLine s t colors exact tk = .ok l') →
        (∃ tk, items[k]? = some tk ∧ fmtLine s t colors exact tk = .error e) →
        fNth (fStep G color exact toks) (.loop items fin s t colors) k = .raise e ∧
        ∀ j, k < j → fNth (fStep G color exact toks) (.loop items fin s t colors) j = .stop) ∧
      ((∀ i < items.length, ∃ tk l', items[i]? = some tk ∧ fmtLine s t colors exact tk = .ok l') →
        fNth (fStep G color exact toks) (.loop items fin s t colors) items.length =
          (match fin with | none => .stop | some e => .raise e) ∧
        ∀ j, items.length < j → fNth (fStep G color exact toks) (.loop items fin s t colors) j = .stop) := by
  have hd := fNth_done (fStep G color exact toks) rfl
  intro items
  induction items with
  | nil =>
    refine ⟨fun k l _ ⟨tk, h, _⟩ => by simp at h, fun k e _ ⟨tk, h, _⟩ => by simp at h, fun _ => ?_⟩
    refine ⟨by simp [fNth, fStep, fPull], fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by simp at hj; omega⟩
    show fNth _ (fStep G color exact toks _).1 j = _
    exact hd j
  | cons tk rest ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have step_ok : ∀ l, fmtLine s t colors exact tk = .ok l →
        fStep G color exact toks (.loop (tk :: rest) fin s t colors) = (.loop rest fin s t colors, .yield l) := by
      intro l h; simp [fStep, fPull, h]
    have shift : ∀ k, (∀ i < k + 1, ∃ tk' l', (tk :: rest)[i]? = some tk' ∧ fmtLine s t colors exact tk' = .ok l') →
        ∃ l0, fmtLine s t colors exact tk = .ok l0 ∧
          ∀ i < k, ∃ tk' l', rest[i]? = some tk' ∧ fmtLine s t colors exact tk' = .ok l' := by
      intro k h
      obtain ⟨tk0, l0, h0, h1⟩ := h 0 (by omega)
      simp at h0; subst h0
      exact ⟨l0, h1, fun i hi => by simpa using h (i + 1) (by omega)⟩
    refine ⟨fun k l hp hk => ?_, fun k e hp hk => ?_, fun hp => ?_⟩
    · cases k with
      | zero =>
        obtain ⟨tk', h0, h1⟩ := hk; simp at h0; subst h0
        simp [fNth, step_ok l h1]
      | succ k =>
        obtain ⟨l0, h0, hp'⟩ := shift k hp
        show fNth _ (fStep G color exact toks _).1 k = _
        rw [step_ok l0 h0]
        exact ih1 k l hp' (by simpa using hk)
    · cases k with
      | zero =>
        obtain ⟨tk', h0, h1⟩ := hk; simp at h0; subst h0
        have hs : fStep G color exact toks (.loop (tk :: rest) fin s t colors) = (.done, .raise e) := by
          simp [fStep, fPull, h1]
        refine ⟨by simp [fNth, hs], fun j hj => ?_⟩
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        show fNth _ (fStep G color exact toks _).1 j = _
        rw [hs]; exact hd j
      | succ k =>
        obtain ⟨l0, h0, hp'⟩ := shift k hp
        obtain ⟨r1, r2⟩ := ih2 k e hp' (by simpa using hk)
        refine ⟨?_, fun j hj => ?_⟩
        · show fNth _ (fStep G color exact toks _).1 k = _
          rw [step_ok l0 h0]; exact r1
        · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          show fNth _ (fStep G color exact toks _).1 j = _
          rw [step_ok l0 h0]; exact r2 j (by omega)
    · obtain ⟨l0, h0, hp'⟩ := shift rest.length (by simpa using hp)
      obtain ⟨r1, r2⟩ := ih3 hp'
      refine ⟨?_, fun j hj => ?_⟩
      · show fNth _ (fStep G color exact toks _).1 rest.length = _
        rw [step_ok l0 h0]; exact r1
      · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by simp at hj; omega⟩
        show fNth _ (fStep G color exact toks _).1 j = _
        rw [step_ok l0 h0]; exact r2 j (by simp at hj; omega)

/-- The theme of the witnesses: `get_theme(force_no_color=True)` has `s.reset = '<r>'`, the other
`'<R>'`; `t.position = '['`, `t.delimiter = ']'`. -/
def wAttrs (reset : String) (pos : Except Exn (List Nat)) : Attrs := fun n =>
  if n = "comment" then .ok (lit "<c>") else if n = "string" then .ok (lit "<s>")
  else if n = "reset" then .ok (lit reset) else if n = "number" then .ok (lit "<n>")
  else if n = "op" then .ok (lit "<o>") else if n = "soft_keyword" then .ok (lit "<k>")
  else if n = "whitespace" then .ok (lit "<w>") else if n = "error" then .ok (lit "<e>")
  else if n = "position" then pos else if n = "delimiter" then .ok (lit "]")
  else .error (excOf "AttributeError" n)

def wTheme (pos : Except Exn (List Nat)) : GetTheme := fun b =>
  .ok { syn := .ok (wAttrs (if b then "<r>" else "<R>") pos),
        tok := .ok (wAttrs (if b then "<r>" else "<R>") pos) }

def wFmt (pos : Except Exn (List Nat)) (color exact : Bool) (items : List FTok) : List FOut :=
  (List.range (items.length + 2)).map (formatTokens (wTheme pos) color exact (.ok (items, none)))

/-- `_format_tokens` on CPython 3.15.2, the mutation witnesses `f1`-`f5`. -/
theorem format_examples :
    wFmt (.ok (lit "[")) true false [⟨1, lit "x", (1, 0), (1, 1)⟩] =
      [.yield (lit "[1],[0]-[1],[1]:            <R>NAME           <R>'x'            "), .stop, .stop] ∧
    wFmt (.ok (lit "[")) false false [⟨55, lit "+", (1, 0), (1, 1)⟩, ⟨14, lit "+", (1, 2), (1, 3)⟩] =
      [.yield (lit "[1],[0]-[1],[1]:            <o>OP             <r>'+'            "),
       .yield (lit "[1],[2]-[1],[3]:            <r>PLUS           <r>'+'            "), .stop, .stop] ∧
    wFmt (.ok (lit "[")) false true [⟨55, lit "**=", (12, 100), (12, 103)⟩] =
      [.yield (lit "[12],[100]-[12],[103]:      <o>DOUBLESTAREQUAL<r>'**='          "), .stop, .stop] ∧
    wFmt (.ok (lit "[")) false false [⟨3, lit "'a'", (1, 0), (1, 3)⟩, ⟨70, [], (0, 0), (0, 0)⟩] =
      [.yield (lit "[1],[0]-[1],[3]:            <s>STRING         <r>\"'a'\"          "),
       .raise (keyErrOf 70), .stop, .stop] ∧
    wFmt (.error (excOf "ValueError" "p")) false false [⟨2, lit "1", (1, 0), (1, 1)⟩] =
      [.raise (excOf "ValueError" "p"), .stop, .stop] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem formatTokensSpec_proven : FormatTokensSpec := by
  refine ⟨fmtLineSpec_proven, fun G color exact toks => ?_⟩
  have hd := fNth_done (fStep G color exact toks) rfl
  have fails : ∀ e, fStep G color exact toks .init = (.done, .raise e) →
      formatTokens G color exact toks 0 = .raise e ∧ ∀ k, formatTokens G color exact toks (k + 1) = .stop :=
    fun e h => ⟨by simp [formatTokens, fNth, h], fun k => by
      show fNth _ (fStep G color exact toks .init).1 k = _; rw [h]; exact hd k⟩
  refine ⟨fun e h => fails e (by simp [fStep, h]), fun th hth => ⟨fun e h => fails e (by simp [fStep, hth, h]),
    fun s hs => ⟨fun e h => fails e (by simp [fStep, hth, hs, h]), fun t ht => ⟨fun e h => fails e
      (by simp [fStep, hth, hs, ht, h]), fun colors hc => ⟨fun e h => fails e
        (by simp [fStep, hth, hs, ht, hc, h]), fun items fin hi => ?_⟩⟩⟩⟩⟩
  have hinit : fStep G color exact toks .init = fStep G color exact toks (.loop items fin s t colors) := by
    simp [fStep, hth, hs, ht, hc, hi]
  have hF : ∀ k, formatTokens G color exact toks k =
      fNth (fStep G color exact toks) (.loop items fin s t colors) k := by
    intro k; cases k with
    | zero => show (fStep _ _ _ _ .init).2 = _; rw [hinit]; rfl
    | succ k => show fNth _ (fStep _ _ _ _ .init).1 k = _; rw [hinit]; rfl
  obtain ⟨l1, l2, l3⟩ := fLoop G color exact toks fin s t colors items
  refine ⟨fun k l hp hk => by rw [hF]; exact l1 k l hp hk, fun k e hp hk => ?_, fun hp => ?_⟩
  · obtain ⟨r1, r2⟩ := l2 k e hp hk
    exact ⟨by rw [hF]; exact r1, fun j hj => by rw [hF]; exact r2 j hj⟩
  · obtain ⟨r1, r2⟩ := l3 hp
    exact ⟨by rw [hF]; exact r1, fun j hj => by rw [hF]; exact r2 j hj⟩

end PyLean.PyGrammar.Lexer.TokPy
