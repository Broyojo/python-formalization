import PyLean.UnicodeObj.FormatPercentParse

/-!
Whole-body properties of `unicode_format_arg` (Objects/unicode_format.c:975-1027) and
`PyUnicode_Format` (:1031-1114), against references written apart from the model.

* `docDir`: one directive is what `dirSyn`/`dirEval` (FormatPercentParse) read, then the conversion
  of `unicode_format_arg_format` at the position of the conversion character, then the write: what
  the conversion wrote itself goes through the writer check for exactly its characters, the rest
  through `unicode_format_arg_output`; then the check of :1015-1020. `%%` is one character.
* `docPercentFormat`: the format is first cut into pieces (`tokenize`): runs of literal text, `%%`, and
  directives, where each directive ends is `dirSyn`'s, from the text alone. The pieces are then
  run in order, each literal run through one writer check for its length. The arguments are a
  tuple when `PyTuple_Check` holds (a subclass too, :1053-1056; the setup :1053-1060), and a
  mapping when `PyMapping_Check` holds for something that is neither a tuple nor a str (:1062): a
  `dict` (whether or not a format uses a key), a `dict` subclass, a list, bytes, a class with
  `__getitem__`, but not a `str` or `str` subclass; `docCtx` writes this classification out by
  constructor, apart from the model's `FArgs.dictOf`/`FArgs.self`. At the end an argument left over
  raises `not all arguments converted` (:1094-1101), unless the arguments are a mapping.
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

/-! ## `unicode_format_arg` -/

/-- One directive, the text `t` after its `%`, at writer position `pos`, in a format of `fmtlen`
characters: its output and the context after it. -/
def docDir (fmtlen pos : Nat) (t : List Nat) (ctx : FCtx) : Py (Str × FCtx) := do
  let (a, ctx1) ← dirEval ctx (fmtlen - t.length - 1) (dirSyn t).1
  let (o, ctx') ← formatArgFormat ctx1 a (fmtlen - (dirSyn t).2.length - 1)
  let out ← match o with
    | .direct s => if prepareFails pos s.length then .error writerNoMemory else .ok s
    | .viaOutput s sign => formatArgOutputW pos a sign s
  if ctx'.dict.isSome && ctx'.argidx < ctx'.arglen then
    .error (.typeError "not all arguments converted during string formatting")
  else .ok (out, ctx')

/-- What follows a `%`: `%%` writes `%`, anything else is a directive. -/
def docArg (fmtlen pos : Nat) (t : List Nat) (ctx : FCtx) : Py (Str × List Nat × FCtx) :=
  if t.headD 0 = 37 then
    if prepareFails pos 1 then .error writerNoMemory else .ok ([37], t.tail, ctx)
  else (fun r : Str × FCtx => (r.1, (dirSyn t).2, r.2)) <$> docDir fmtlen pos t ctx

/-- `unicode_format_arg` for every format length, writer position, text after the `%` and context. -/
def PercentArgSpec : Prop :=
  ∀ (fmtlen pos : Nat) (t : List Nat) (ctx : FCtx), formatArg fmtlen pos t ctx = docArg fmtlen pos t ctx

theorem formatArg_dir (fmtlen pos : Nat) (t : List Nat) (ctx : FCtx) (hb : (t.headD 0 == 37) = false) :
    formatArg fmtlen pos t ctx = (fun r : Str × FCtx => (r.1, (dirSyn t).2, r.2)) <$> docDir fmtlen pos t ctx := by
  unfold formatArg
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  have hs := percentArgParseSpec_proven ctx (fmtlen - t.length - 1) t
  rw [hs]
  unfold docDir
  cases hd : dirEval ctx (fmtlen - t.length - 1) (dirSyn t).1 with
  | error e => simp [bind, Except.bind, Functor.map, Except.map]
  | ok r =>
    obtain ⟨a, ctx1⟩ := r
    simp only [Functor.map, Except.map, bind, Except.bind]
    cases hf : formatArgFormat ctx1 a (fmtlen - (dirSyn t).2.length - 1) with
    | error e => rfl
    | ok r2 =>
      obtain ⟨o, ctx'⟩ := r2
      simp only
      cases o with
      | direct s =>
        simp only [writeDirect]
        cases prepareFails pos s.length <;>
          by_cases hc : (ctx'.dict.isSome = true ∧ ctx'.argidx < ctx'.arglen) <;>
          simp [checkDictArgs, hc, pure, Except.pure]
      | viaOutput s sign =>
        cases hw : formatArgOutputW pos a sign s <;>
          by_cases hc : (ctx'.dict.isSome = true ∧ ctx'.argidx < ctx'.arglen) <;>
          simp [checkDictArgs, hc, hw, pure, Except.pure]

theorem percentArgSpec_proven : PercentArgSpec := by
  intro fmtlen pos t ctx
  cases t with
  | nil =>
    rw [docArg, if_neg]
    · exact formatArg_dir _ _ _ _ rfl
    · decide
  | cons c r =>
    by_cases hc : c = 37
    · subst hc
      rw [docArg, if_pos (show (37 :: r).headD 0 = 37 from rfl)]
      simp only [formatArg, List.headD, BEq.rfl, ↓reduceIte, writeDirect, bind, Except.bind, pure,
        Except.pure, List.tail_cons]
      cases prepareFails pos 1 <;> rfl
    · rw [docArg, if_neg (by simpa using hc)]
      exact formatArg_dir _ _ _ _ (by simp [hc])

/-! ## `PyUnicode_Format` -/

/-- A piece of a format: a run of text with no `%`, `%%`, or a directive given by the text after
its `%`. -/
inductive Piece where
  | lit (s : Str)
  | pct
  | dir (t : List Nat)
  deriving Repr, DecidableEq

theorem keySyn_len (t : List Nat) : (keySyn t).2.length ≤ t.length := by
  cases t with
  | nil => simp [keySyn]
  | cons c t =>
    by_cases hc : c = 40
    · simp only [keySyn, hc, ↓reduceIte]
      cases hk : docKey t with
      | none => simp
      | some ka =>
        obtain ⟨k, a⟩ := ka
        have := docKey_len t k a hk
        simp; omega
    · simp [keySyn, hc]

theorem numSyn_len (t : List Nat) : (numSyn t).2.length ≤ t.length := by
  cases t with
  | nil => simp [numSyn]
  | cons c t =>
    by_cases h42 : c = 42
    · simp [numSyn, h42]
    · by_cases hd : isAsciiDigit c = true
      · simp only [numSyn, h42, hd, ↓reduceIte, List.length_cons]
        have := (List.dropWhile_suffix (p := isAsciiDigit) (l := c :: t)).length_le
        simpa using this
      · simp [numSyn, h42, hd]

theorem precSyn_len (t : List Nat) : (precSyn t).2.length ≤ t.length := by
  cases t with
  | nil => simp [precSyn]
  | cons c u =>
    by_cases h46 : c = 46
    · have := numSyn_len u; simp [precSyn, h46]; omega
    · simp [precSyn, h46]

theorem modSkip_len (t : List Nat) : (modSkip t).length ≤ t.length := by
  cases t with
  | nil => simp [modSkip]
  | cons c u =>
    by_cases hm : c = 104 ∨ c = 108 ∨ c = 76
    · simp only [modSkip, hm, ↓reduceIte, List.length_cons]; omega
    · simp only [modSkip, hm, ↓reduceIte]; exact Nat.le_refl _

theorem convSyn_len (t : List Nat) : (convSyn t).2.length ≤ t.length := by
  cases t <;> simp [convSyn]

theorem dirSyn_len (t : List Nat) : (dirSyn t).2.length ≤ t.length := by
  have h1 := keySyn_len t
  rcases hk : keySyn t with ⟨key, r1⟩
  have h2 : (r1.dropWhile isFlagCh).length ≤ r1.length := (List.dropWhile_suffix _).length_le
  have h3 := numSyn_len (r1.dropWhile isFlagCh)
  rcases hn : numSyn (r1.dropWhile isFlagCh) with ⟨w, r3⟩
  have h4 := precSyn_len r3
  rcases hp : precSyn r3 with ⟨pr, r4⟩
  have h5 := modSkip_len r4
  have h6 := convSyn_len (modSkip r4)
  rcases hc : convSyn (modSkip r4) with ⟨cv, r⟩
  simp only [dirSyn, hk, hn, hp, hc]
  rw [hk] at h1; rw [hn] at h3; rw [hp] at h4; rw [hc] at h6
  simp only at h1 h3 h4 h6
  omega

/-- The pieces of a format, in order. -/
def tokenize : List Nat → List Piece
  | [] => []
  | c :: t =>
    if c = 37 then
      if t.headD 0 = 37 then .pct :: tokenize t.tail
      else .dir t :: tokenize (dirSyn t).2
    else .lit ((c :: t).takeWhile (· != 37)) :: tokenize ((c :: t).dropWhile (· != 37))
termination_by l => l.length
decreasing_by
  · simp only [List.length_tail, List.length_cons]; omega
  · have := dirSyn_len t; simp only [List.length_cons]; omega
  · have hc : (c != 37) = true := by simp; assumption
    rw [List.dropWhile_cons_of_pos (p := fun x => x != 37) hc]
    have := (List.dropWhile_suffix (p := (· != 37)) (l := t)).length_le
    simp only [List.length_cons]; omega

/-- The pieces run in order from writer contents `out`. -/
def docRun (fmtlen : Nat) : List Piece → FCtx → Str → Py (Str × FCtx)
  | [], ctx, out => .ok (out, ctx)
  | .lit s :: ps, ctx, out =>
    if prepareFails out.length s.length then .error writerNoMemory else docRun fmtlen ps ctx (out ++ s)
  | .pct :: ps, ctx, out =>
    if prepareFails out.length 1 then .error writerNoMemory else docRun fmtlen ps ctx (out ++ [37])
  | .dir t :: ps, ctx, out => do
    let (o, ctx') ← docDir fmtlen out.length t ctx
    docRun fmtlen ps ctx' (out ++ o)

/-- `PyUnicode_Check` of an object of the universe: a `str` or an instance of a `str` subclass. -/
def docIsStr : FObj → Bool
  | .str _ => true
  | .obj c => match c.base with
    | .str _ => true
    | _ => false
  | _ => false

/-- A `dict` as one object, by its `repr` (which raises for an `int` over the digit limit). -/
def docDictObj (items : List (Str × FObj)) : FObj :=
  match dictRepr items with
  | .ok s => .mapping s none
  | .error e => .mapping [] (some e)

/-- The context the arguments give: a tuple, a subclass included, hands out its items; anything
else is one argument (`arglen` -1, `argidx` -2), which is also the mapping when its type has
`__getitem__` and it is not a `str`: every `dict`, used with keys or not, and every
`FArgs.mapping` whose object is not a `str`. Any other lone object (an `int`, `float`, `None`, a
class without `__getitem__`) is not a mapping. -/
def docCtx (args : FArgs) : FCtx :=
  match args with
  | .tuple items => { cur := .tuple items, arglen := items.length, argidx := 0, dict := none }
  | .tupleSub n items =>
    { cur := .tuple items, arglen := items.length, argidx := 0, dict := none, argsType := some n }
  | .dict items =>
    { cur := .single (docDictObj items), arglen := -1, argidx := -2,
      dict := some { items := items.map fun kv => (kv.1, .ok kv.2), missing := none } }
  | .mapping o m =>
    { cur := .single o, arglen := -1, argidx := -2, dict := if docIsStr o then none else some m }
  | .single o => { cur := .single o, arglen := -1, argidx := -2, dict := none }

/-- The end: an argument left over, from arguments that are not a mapping, is refused, a lone
argument counting as one. -/
def docFinal (r : Str × FCtx) : Py Str :=
  if r.2.dict.isNone && r.2.argidx < r.2.arglen then
    let (req, got) : Int × Int := if r.2.arglen < 0 then (0, 1) else (r.2.argidx, r.2.arglen)
    .error (.typeError
      s!"not all arguments converted during string formatting (required {req}, got {got})")
  else .ok r.1

/-- `str % args`. -/
def docPercentFormat (fmt : Str) (args : FArgs) : Py Str :=
  docRun fmt.length (tokenize fmt) (docCtx args) [] >>= docFinal

/-- `PyUnicode_Format` for every format and every arguments. The one hypothesis is the encoding's
type invariant (`FArgs.noLoneDict`, see `FArgs`): a `dict` given as the arguments is `.dict`. -/
def PercentFormatSpec : Prop :=
  ∀ (fmt : Str) (args : FArgs) (h : args.noLoneDict = true),
    pyUnicodeFormat fmt args h = docPercentFormat fmt args

theorem formatLoop_eq (fmtlen : Nat) : ∀ (fuel : Nat) (s : List Nat) (ctx : FCtx) (out : Str),
    s.length < fuel → formatLoop fmtlen fuel s ctx out = docRun fmtlen (tokenize s) ctx out := by
  intro fuel
  induction fuel with
  | zero => intro s ctx out h; omega
  | succ f ih =>
    intro s ctx out hf
    cases s with
    | nil => simp [formatLoop, tokenize, docRun]
    | cons c t =>
      simp only [List.length_cons] at hf
      by_cases h37 : c = 37
      · subst h37
        have hfl : formatLoop fmtlen (f + 1) (37 :: t) ctx out =
            (do let (o, rest, ctx') ← formatArg fmtlen out.length t ctx
                formatLoop fmtlen f rest ctx' (out ++ o)) := by
          simp [formatLoop]
        rw [hfl, percentArgSpec_proven, tokenize]
        unfold docArg
        by_cases hp : t.headD 0 = 37
        · simp only [hp, ↓reduceIte, docRun]
          cases prepareFails out.length 1
          · simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
            exact ih _ _ _ (by simp; omega)
          · rfl
        · simp only [hp, ↓reduceIte, docRun]
          cases hd : docDir fmtlen out.length t ctx with
          | error e => rfl
          | ok r =>
            obtain ⟨o, ctx'⟩ := r
            simp only [Functor.map, Except.map, bind, Except.bind]
            exact ih _ _ _ (by have := dirSyn_len t; omega)
      · have hb : (c != 37) = true := by simp [h37]
        have hfl : formatLoop fmtlen (f + 1) (c :: t) ctx out =
            if prepareFails out.length ((c :: t).takeWhile (· != 37)).length then .error writerNoMemory
            else formatLoop fmtlen f ((c :: t).dropWhile (· != 37)) ctx
              (out ++ (c :: t).takeWhile (· != 37)) := by
          simp only [formatLoop, hb, ↓reduceIte, bind, Except.bind, pure] <;> rfl
        rw [hfl, tokenize]
        simp only [h37, ↓reduceIte, docRun]
        split
        · rfl
        · apply ih
          rw [List.dropWhile_cons_of_pos (p := fun x => x != 37) hb]
          have := (List.dropWhile_suffix (p := (· != 37)) (l := t)).length_le
          omega

theorem docIsStr_eq (o : FObj) : docIsStr o = o.asUnicode.isSome := by
  cases o with
  | obj c => cases hb : c.base <;> simp [docIsStr, FObj.asUnicode, hb]
  | _ => rfl

theorem percentFormatSpec_proven : PercentFormatSpec := by
  intro fmt args _
  have hl : ∀ ctx, formatLoop fmt.length (fmt.length + 1) fmt ctx [] =
      docRun fmt.length (tokenize fmt) ctx [] := fun ctx => formatLoop_eq _ _ _ _ _ (by omega)
  cases args <;> simp only [pyUnicodeFormat, docPercentFormat, docCtx, hl, FArgs.self, FArgs.dictOf,
    docDictObj, docIsStr_eq] <;>
  · congr 1
    funext r
    obtain ⟨out, ctx⟩ := r
    by_cases h1 : ctx.argidx < ctx.arglen <;> cases h2 : ctx.dict <;>
      by_cases h3 : ctx.arglen < 0 <;> simp [h1, h2, h3, notConvertedMsg, docFinal]

/-! ## Wrong functions the properties reject

`unicode_format_arg`, each refuted against the model on one input whose value is the one 3.15.2
gives (`formatArg_cpython`, each run on 3.15.2):

```
'a%%b' % () -> 'a%b'
'ab%' % () -> ValueError: stray % at position 2
'%5!' % (1,) -> ValueError: stray % at position 0 or unexpected format character '!' at position 2
'%s %s' % (1, 2) -> '1 2'
'%s' % {} -> '{}'
```
-/

/-- No `%%` case: the `%` after a `%` is read as a conversion character. -/
def wrongArg1 (fmtlen pos : Nat) (t : List Nat) (ctx : FCtx) : Py (Str × List Nat × FCtx) :=
  (fun r : Str × FCtx => (r.1, (dirSyn t).2, r.2)) <$> docDir fmtlen pos t ctx

/-- The position of the `%` counted one too far (the index of the character after it). -/
def wrongArg2 (fmtlen pos : Nat) (t : List Nat) (ctx : FCtx) : Py (Str × List Nat × FCtx) :=
  formatArg (fmtlen + 1) pos t ctx

/-- The conversion character is reported at the position of the `%`. -/
def wrongArg3 (fmtlen pos : Nat) (t : List Nat) (ctx : FCtx) : Py (Str × List Nat × FCtx) :=
  if t.headD 0 = 37 then formatArg fmtlen pos t ctx
  else do
    let start := fmtlen - t.length - 1
    let (a, ctx1) ← dirEval ctx start (dirSyn t).1
    let (o, ctx') ← formatArgFormat ctx1 a start
    let out ← match o with
      | .direct s => writeDirect pos s
      | .viaOutput s sign => formatArgOutputW pos a sign s
    checkDictArgs ctx'
    return (out, (dirSyn t).2, ctx')

/-- The context is not handed on: the next directive takes the same argument again. -/
def wrongArg4 (fmtlen pos : Nat) (t : List Nat) (ctx : FCtx) : Py (Str × List Nat × FCtx) :=
  (fun r : Str × List Nat × FCtx => (r.1, r.2.1, ctx)) <$> formatArg fmtlen pos t ctx

/-- The mapping check of :1015-1020 with `<=`: a `dict` given as the one argument, once `%s` has
taken it, raises `not all arguments converted`. -/
def wrongArg5 (fmtlen pos : Nat) (t : List Nat) (ctx : FCtx) : Py (Str × List Nat × FCtx) :=
  if t.headD 0 = 37 then formatArg fmtlen pos t ctx
  else do
    let (a, ctx1) ← dirEval ctx (fmtlen - t.length - 1) (dirSyn t).1
    let (o, ctx') ← formatArgFormat ctx1 a (fmtlen - (dirSyn t).2.length - 1)
    let out ← match o with
      | .direct s => writeDirect pos s
      | .viaOutput s sign => formatArgOutputW pos a sign s
    if ctx'.dict.isSome && ctx'.argidx ≤ ctx'.arglen then
      .error (.typeError "not all arguments converted during string formatting")
    else return (out, (dirSyn t).2, ctx')

theorem formatArg_cpython :
    pyUnicodeFormat (lit "a%%b") (.tuple []) = .ok (lit "a%b") ∧
    pyUnicodeFormat (lit "ab%") (.tuple []) = .error (.valueError "stray % at position 2") ∧
    pyUnicodeFormat (lit "%5!") (.tuple [.int 1]) = .error (.valueError
      "stray % at position 0 or unexpected format character '!' at position 2") ∧
    pyUnicodeFormat (lit "%s %s") (.tuple [.int 1, .int 2]) = .ok (lit "1 2") ∧
    pyUnicodeFormat (lit "%s") (.dict []) = .ok (lit "{}") := by
  decide +kernel

theorem wrongArg_rejected :
    wrongArg1 4 1 (lit "%b") (tupleCtx [] 0 none) ≠ formatArg 4 1 (lit "%b") (tupleCtx [] 0 none) ∧
    wrongArg2 3 2 [] (tupleCtx [] 0 none) ≠ formatArg 3 2 [] (tupleCtx [] 0 none) ∧
    wrongArg3 3 0 (lit "5!") (tupleCtx [.int 1] 0 none) ≠
      formatArg 3 0 (lit "5!") (tupleCtx [.int 1] 0 none) ∧
    wrongArg4 5 0 (lit "s %s") (tupleCtx [.int 1, .int 2] 0 none) ≠
      formatArg 5 0 (lit "s %s") (tupleCtx [.int 1, .int 2] 0 none) ∧
    wrongArg5 2 0 (lit "s") (dictCtx []) ≠ formatArg 2 0 (lit "s") (dictCtx []) := by
  decide +kernel

/-! `PyUnicode_Format`, each refuted on one input whose value is the one 3.15.2 gives
(`format_cpython`, each run on 3.15.2; `T` is a `tuple` subclass whose `__getitem__` returns
`'overridden'`):

```
'' % 5 -> TypeError: not all arguments converted during string formatting (required 0, got 1)
'' % {'a': 1} -> ''
'%(a)s' % 'abc' -> TypeError: format requires a mapping, not str
'%s %s' % T((1, 2)) -> '1 2'
'' % {} -> ''
```

and, each also run on 3.15.2 (`format_dict_cpython`; `D` a `dict` subclass, `M` a class with
`__getitem__` returning `'M' + key` and `keys`):

```
'%s' % {} -> '{}'          'x' % {} -> 'x'          '%(a)s' % {'a': 1} -> '1'
'%s' % ({},) -> '{}'       '' % () -> ''            '' % [] -> ''          '%s' % [] -> '[]'
'%(a)s' % D(a=2) -> '2'    '' % D() -> ''           '%(a)s' % M() -> 'Ma'  '' % M() -> ''
'%(a)s' % {} -> KeyError: 'a'
'%d' % {} -> TypeError: format argument: %d requires a real number, not dict
'%(a)s' % {'a': {}} -> '{}'
'%d' % ({},) -> TypeError: format argument 1: %d requires a real number, not dict
```
-/

/-- The final message names `argidx` and `arglen` as they are, for a lone argument too. -/
def wrongFormat1 (fmt : Str) (args : FArgs) : Py Str := do
  let (out, ctx) ← docRun fmt.length (tokenize fmt) (docCtx args) []
  if ctx.dict.isNone && ctx.argidx < ctx.arglen then
    .error (.typeError (notConvertedMsg ctx.argidx ctx.arglen))
  else .ok out

/-- A mapping is not exempt from the final check. -/
def wrongFormat2 (fmt : Str) (args : FArgs) : Py Str := do
  let (out, ctx) ← docRun fmt.length (tokenize fmt) (docCtx args) []
  if ctx.argidx < ctx.arglen then
    .error (.typeError (notConvertedMsg (if ctx.arglen < 0 then 0 else ctx.argidx)
      (if ctx.arglen < 0 then 1 else ctx.arglen)))
  else .ok out

/-- A str with `__getitem__` is taken as a mapping (`PyMapping_Check` alone). -/
def wrongFormat3 (fmt : Str) (args : FArgs) : Py Str :=
  let ctx := match args with
    | .mapping o m => { cur := .single o, arglen := -1, argidx := -2, dict := some m }
    | a => docCtx a
  docRun fmt.length (tokenize fmt) ctx [] >>= docFinal

/-- Only an exact tuple hands out items (`PyTuple_CheckExact`). -/
def wrongFormat4 (fmt : Str) (args : FArgs) : Py Str :=
  let ctx := match args with
    | .tupleSub _ _ => { cur := .single .none, arglen := -1, argidx := -2, dict := none }
    | a => docCtx a
  docRun fmt.length (tokenize fmt) ctx [] >>= docFinal

/-- A `dict` given as the one argument is not a mapping (only an object with `__getitem__` other
than a `dict` is): `'' % {}` raises. -/
def wrongFormat5 (fmt : Str) (args : FArgs) : Py Str :=
  let ctx := match args with
    | .dict items => { docCtx (.dict items) with dict := none }
    | a => docCtx a
  docRun fmt.length (tokenize fmt) ctx [] >>= docFinal

def abcMap : FMap := { items := [] }

/-- `[]`, `D(...)` and `M()` as objects, by their `repr`. -/
def listObj : FObj := .obj { name := "list", repr := some (.ok (.str (lit "[]"))) }
def dSubObj (shown : String) : FObj := .obj { name := "D", repr := some (.ok (.str (lit shown))) }
def mObj : FObj := .obj { name := "M", repr := some (.ok (.str (lit "<M>"))) }
def listMap : FMap :=
  { items := [], missing := some (.typeError "list indices must be integers or slices, not str") }

theorem format_dict_cpython :
    pyUnicodeFormat (lit "%s") (.dict []) = .ok (lit "{}") ∧
    pyUnicodeFormat (lit "x") (.dict []) = .ok (lit "x") ∧
    pyUnicodeFormat (lit "%(a)s") (.dict [(lit "a", .int 1)]) = .ok (lit "1") ∧
    pyUnicodeFormat (lit "%s") (.tuple [.mapping (lit "{}") none]) = .ok (lit "{}") ∧
    pyUnicodeFormat [] (.tuple []) = .ok [] ∧
    pyUnicodeFormat [] (.mapping listObj listMap) = .ok [] ∧
    pyUnicodeFormat (lit "%s") (.mapping listObj listMap) = .ok (lit "[]") ∧
    pyUnicodeFormat (lit "%(a)s") (.mapping (dSubObj "{'a': 2}") { items := [(lit "a", .ok (.int 2))] }) =
      .ok (lit "2") ∧
    pyUnicodeFormat [] (.mapping (dSubObj "{}") { items := [] }) = .ok [] ∧
    pyUnicodeFormat (lit "%(a)s") (.mapping mObj { items := [(lit "a", .ok (.str (lit "Ma")))] }) =
      .ok (lit "Ma") ∧
    pyUnicodeFormat [] (.mapping mObj { items := [(lit "a", .ok (.str (lit "Ma")))] }) = .ok [] ∧
    pyUnicodeFormat (lit "%(a)s") (.dict []) = .error (.keyError "'a'") ∧
    pyUnicodeFormat (lit "%d") (.dict []) =
      .error (.typeError "format argument: %d requires a real number, not dict") ∧
    pyUnicodeFormat (lit "%(a)s") (.dict [(lit "a", .mapping (lit "{}") none)]) = .ok (lit "{}") ∧
    pyUnicodeFormat (lit "%d") (.tuple [.mapping (lit "{}") none]) =
      .error (.typeError "format argument 1: %d requires a real number, not dict") := by
  decide +kernel

theorem format_cpython :
    pyUnicodeFormat [] (.single (.int 5)) = .error (.typeError
      "not all arguments converted during string formatting (required 0, got 1)") ∧
    pyUnicodeFormat [] (.dict [(lit "a", .int 1)]) = .ok [] ∧
    pyUnicodeFormat (lit "%(a)s") (.mapping (.str (lit "abc")) abcMap) =
      .error (.typeError "format requires a mapping, not str") ∧
    pyUnicodeFormat (lit "%s %s") (.tupleSub "T" [.int 1, .int 2]) = .ok (lit "1 2") ∧
    pyUnicodeFormat [] (.dict []) = .ok [] := by
  decide +kernel

theorem wrongFormat_rejected :
    wrongFormat1 [] (.single (.int 5)) ≠ pyUnicodeFormat [] (.single (.int 5)) ∧
    wrongFormat2 [] (.dict [(lit "a", .int 1)]) ≠ pyUnicodeFormat [] (.dict [(lit "a", .int 1)]) ∧
    wrongFormat3 (lit "%(a)s") (.mapping (.str (lit "abc")) abcMap) ≠
      pyUnicodeFormat (lit "%(a)s") (.mapping (.str (lit "abc")) abcMap) ∧
    wrongFormat4 (lit "%s %s") (.tupleSub "T" [.int 1, .int 2]) ≠
      pyUnicodeFormat (lit "%s %s") (.tupleSub "T" [.int 1, .int 2]) ∧
    wrongFormat5 [] (.dict []) ≠ pyUnicodeFormat [] (.dict []) := by
  decide +kernel

end PyLean.UnicodeObj
