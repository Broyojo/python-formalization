import PyLean.UnicodeObj.FormatPercentArg

/-!
Whole-body property of `unicode_format_arg_parse` (Objects/unicode_format.c:464-671), against a
reference written apart from the model, in two steps:

* `dirSyn` cuts the text after `%` into the parts of a directive from the text alone: the key, up to
  the first `)` at which the parentheses opened since the `(` after `%` are balanced (`docKey`, a
  search over prefixes, not a counter); the run of flag characters; `*` or a run of digits; `.`
  followed by `*`, a run of digits or nothing; one `h`, `l` or `L`; the conversion character. So
  where a directive ends never depends on the arguments.
* `dirEval` gives the parts their meaning in that order: the mapping lookup, each flag set if it
  occurs, a width or precision written in digits is the number they write and is refused when it
  passes `PY_SSIZE_T_MAX` or `INT_MAX` (one comparison on the whole number, where the C checks
  before each digit), a `*` takes the next argument, which must be an `int` that fits a
  `Py_ssize_t` other than `PY_SSIZE_T_MIN` (the width, its size with `-` set when negative) or a C
  `int` (the precision, 0 when negative); and a format ending before the conversion character is
  `stray %`.

The model's loops run on fuel; the lemmas below show the fuel `formatArgParse` gives (one more
than the characters left) is enough, so the reference has no fuel at all.
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

/-! ## The reference -/

/-- A flag character: `-`, `+`, space, `#`, `0`. -/
def isFlagCh (c : Nat) : Bool := c == 45 || c == 43 || c == 32 || c == 35 || c == 48

/-- The flags a run of flag characters sets: each one that occurs, whatever the order. -/
def flagsOf (fl : List Nat) : FFlags :=
  { ljust := fl.contains 45, sign := fl.contains 43, blank := fl.contains 32,
    alt := fl.contains 35, zero := fl.contains 48 }

/-- The number a run of ASCII digits writes. -/
def runVal (ds : List Nat) : Int := ds.foldl (fun (a : Int) (c : Nat) => a * 10 + ((c : Int) - 48)) 0

/-- How many parentheses are open after `l`, counting the `(` after `%`. -/
def keyDepth (l : List Nat) : Int := 1 + (l.count 40 : Int) - (l.count 41 : Int)

/-- The key of `%(key)` in the text `r` after the `(`: the text before the first character at which
no parenthesis is left open, and what follows that character; `none` if there is none. -/
def docKey (r : List Nat) : Option (List Nat × List Nat) :=
  ((List.range r.length).find? fun k => keyDepth (r.take (k + 1)) == 0).map
    fun k => (r.take k, r.drop (k + 1))

/-- The key part of a directive. -/
inductive KSyn where
  | none
  /-- `(` with no closing `)`: the rest of the format is taken. -/
  | incomplete
  | key (k : List Nat)
  deriving Repr, DecidableEq

/-- A width or a precision as written. -/
inductive NSyn where
  | none
  | star
  | num (ds : List Nat)
  deriving Repr, DecidableEq

/-- The parts of a directive. `prec` is `none` without `.`; `conv` is `none` when the format ends
first. -/
structure DSyn where
  key : KSyn := .none
  flags : List Nat := []
  width : NSyn := .none
  prec : Option NSyn := Option.none
  conv : Option Nat := Option.none
  deriving Repr, DecidableEq

def keySyn : List Nat → KSyn × List Nat
  | [] => (.none, [])
  | c :: t =>
    if c = 40 then
      match docKey t with
      | Option.none => (.incomplete, [])
      | some (k, a) => (.key k, a)
    else (.none, c :: t)

def numSyn : List Nat → NSyn × List Nat
  | [] => (.none, [])
  | c :: t =>
    if c = 42 then (.star, t)
    else if isAsciiDigit c = true then
      (.num ((c :: t).takeWhile isAsciiDigit), (c :: t).dropWhile isAsciiDigit)
    else (.none, c :: t)

def precSyn : List Nat → Option NSyn × List Nat
  | [] => (Option.none, [])
  | c :: t => if c = 46 then (some (numSyn t).1, (numSyn t).2) else (Option.none, c :: t)

def modSkip : List Nat → List Nat
  | [] => []
  | c :: t => if c = 104 ∨ c = 108 ∨ c = 76 then t else c :: t

def convSyn : List Nat → Option Nat × List Nat
  | [] => (Option.none, [])
  | c :: t => (some c, t)

/-- The directive at the start of `t` (the text after `%`), and the text after it. -/
def dirSyn (t : List Nat) : DSyn × List Nat :=
  let (key, r1) := keySyn t
  let r2 := r1.dropWhile isFlagCh
  let (w, r3) := numSyn r2
  let (pr, r4) := precSyn r3
  let (cv, r) := convSyn (modSkip r4)
  ({ key := key, flags := r1.takeWhile isFlagCh, width := w, prec := pr, conv := cv }, r)

/-- An error about the argument just taken, with no key: `format argument N: ...` names its
index, or no index for a lone argument. -/
def argErr (mk : String → PyExc) (ctx : FCtx) (msg : String) : PyExc :=
  if ctx.argidx ≥ 0 then mk s!"format argument {ctx.argidx}: {msg}" else mk s!"format argument: {msg}"

/-- `format requires a mapping, not T`, naming the type of the arguments. -/
def mappingErr (ctx : FCtx) : PyExc :=
  .typeError s!"format requires a mapping, not {ctx.argsType.getD ctx.cur.typeName}"

def evalKey (ctx : FCtx) (start : Nat) : KSyn → Py (Option Str × FCtx)
  | .none =>
    if ctx.arglen < -1 then
      .error (.valueError s!"format requires a parenthesised mapping key at position {start}")
    else .ok (Option.none, ctx)
  | .incomplete =>
    match ctx.dict with
    | Option.none => .error (mappingErr ctx)
    | some _ => .error (.valueError s!"stray % or incomplete format key at position {start}")
  | .key k =>
    match ctx.dict with
    | Option.none => .error (mappingErr ctx)
    | some m =>
      (fun v => (some k, { ctx with cur := .single v, arglen := -3, argidx := -4 })) <$> m.getItem k

/-- The value of a `*`: the next argument, not a lone one, an `int` (or `bool`, or `int`
subclass). -/
def starArg (ctx : FCtx) : Py (Int × FCtx) := do
  let (v, ctx) ← getNextArg false ctx
  match v.asLong with
  | Option.none => .error (argErr .typeError ctx s!"* requires int, not {v.typeName}")
  | some l => .ok (l, ctx)

def evalWidth (ctx : FCtx) (start : Nat) (keyed : Bool) (fl : FFlags) :
    NSyn → Py (Int × FFlags × FCtx)
  | .none => .ok (-1, fl, ctx)
  | .num ds =>
    if runVal ds > ssizeMax then .error (.valueError s!"width too big at position {start}")
    else .ok (runVal ds, fl, ctx)
  | .star =>
    if keyed then .error (starKeyError start) else do
      let (l, ctx) ← starArg ctx
      if l ≤ ssizeMin ∨ ssizeMax < l then .error (argErr .overflowError ctx "too big for width")
      else .ok ((l.natAbs : Int), { fl with ljust := fl.ljust || decide (l < 0) }, ctx)

def evalPrec (ctx : FCtx) (start : Nat) (keyed : Bool) : Option NSyn → Py (Int × FCtx)
  | Option.none => .ok (-1, ctx)
  | some .none => .ok (0, ctx)
  | some (.num ds) =>
    if runVal ds > 2 ^ 31 - 1 then .error (.valueError s!"precision too big at position {start}")
    else .ok (runVal ds, ctx)
  | some .star =>
    if keyed then .error (starKeyError start) else do
      let (l, ctx) ← starArg ctx
      if l < -(2 ^ 31) ∨ 2 ^ 31 - 1 < l then
        .error (argErr .overflowError ctx "too big for precision")
      else .ok (max 0 l, ctx)

/-- The meaning of the directive `d` for `%` at `start`, from context `ctx`. -/
def dirEval (ctx : FCtx) (start : Nat) (d : DSyn) : Py (FArg × FCtx) := do
  let (key, ctx) ← evalKey ctx start d.key
  let (w, fl, ctx) ← evalWidth ctx start key.isSome (flagsOf d.flags) d.width
  let (pr, ctx) ← evalPrec ctx start key.isSome d.prec
  match d.conv with
  | Option.none => .error (.valueError s!"stray % at position {start}")
  | some c => .ok ({ ch := c, flags := fl, width := w, prec := pr, fmtstart := start, key := key }, ctx)

/-- `unicode_format_arg_parse`, for every context, position and format text: the directive ends
where `dirSyn` says, and its parts mean what `dirEval` says, the errors included, in order. The
state on entry is the one `unicode_format_arg` makes: `arg->ch` the character after `%` (:981; `NUL`
past the end), then no flags, width and precision -1, `fmtstart` the position of the `%` and no key
(:989-994). -/
def PercentArgParseSpec : Prop :=
  ∀ (ctx : FCtx) (start : Nat) (rest : List Nat),
    formatArgParse { arg := { ch := rest.headD 0, fmtstart := start }, rest := rest,
                     exhausted := false, ctx := ctx } =
      (fun r : FArg × FCtx =>
        ({ arg := r.1, rest := (dirSyn rest).2, exhausted := false, ctx := r.2 } : FParse)) <$>
        dirEval ctx start (dirSyn rest).1

/-! ## The reference, stage by stage -/

/-- From the conversion character on. -/
def specC (start : Nat) (key : Option Str) (fl : FFlags) (w pr : Int) (ctx : FCtx) (r5 : List Nat) :
    Py (FArg × FCtx × List Nat) :=
  match convSyn r5 with
  | (Option.none, _) => .error (.valueError s!"stray % at position {start}")
  | (some c, r) =>
    .ok ({ ch := c, flags := fl, width := w, prec := pr, fmtstart := start, key := key }, ctx, r)

/-- From the precision on. -/
def specP (ctx : FCtx) (start : Nat) (key : Option Str) (fl : FFlags) (w : Int) (r3 : List Nat) :
    Py (FArg × FCtx × List Nat) := do
  let (pr, ctx) ← evalPrec ctx start key.isSome (precSyn r3).1
  specC start key fl w pr ctx (modSkip (precSyn r3).2)

/-- From the width on. -/
def specW (ctx : FCtx) (start : Nat) (key : Option Str) (fl : FFlags) (r2 : List Nat) :
    Py (FArg × FCtx × List Nat) := do
  let (w, fl, ctx) ← evalWidth ctx start key.isSome fl (numSyn r2).1
  specP ctx start key fl w (numSyn r2).2

def toP (r : FArg × FCtx × List Nat) : FParse := ⟨r.1, r.2.2, false, r.2.1⟩

theorem spec_staged (ctx : FCtx) (start : Nat) (rest : List Nat) :
    (fun r : FArg × FCtx =>
        ({ arg := r.1, rest := (dirSyn rest).2, exhausted := false, ctx := r.2 } : FParse)) <$>
        dirEval ctx start (dirSyn rest).1 =
      (do
        let (key, ctx) ← evalKey ctx start (keySyn rest).1
        toP <$> specW ctx start key (flagsOf ((keySyn rest).2.takeWhile isFlagCh))
          ((keySyn rest).2.dropWhile isFlagCh)) := by
  simp only [dirSyn, dirEval, specW, specP, specC]
  cases evalKey ctx start (keySyn rest).1 with
  | error e => rfl
  | ok kc =>
    obtain ⟨key, c1⟩ := kc
    simp only [bind, Except.bind]
    cases evalWidth c1 start key.isSome
        (flagsOf ((keySyn rest).2.takeWhile isFlagCh)) (numSyn ((keySyn rest).2.dropWhile isFlagCh)).1 with
    | error e => rfl
    | ok wc =>
      obtain ⟨w, fl, c2⟩ := wc
      simp only
      cases evalPrec c2 start key.isSome
          (precSyn (numSyn ((keySyn rest).2.dropWhile isFlagCh)).2).1 with
      | error e => rfl
      | ok pc =>
        obtain ⟨pr, c3⟩ := pc
        simp only
        cases convSyn (modSkip (precSyn (numSyn ((keySyn rest).2.dropWhile isFlagCh)).2).2) with
        | mk cv r =>
          cases cv <;> rfl

/-! ## The model, stage by stage -/

/-- The state after the format ended (`[]`, with `arg->ch` what was read last) or with `c` read and
`t` to come. -/
def atState (a : FArg) (ctx : FCtx) (chx : Nat) : List Nat → FParse
  | [] => ⟨{ a with ch := chx }, [], true, ctx⟩
  | c :: t => ⟨{ a with ch := c }, t, false, ctx⟩

/-- The flags of `fl` and of the run `cs`. -/
def flagsOr (fl : FFlags) (cs : List Nat) : FFlags :=
  { ljust := fl.ljust || cs.contains 45, sign := fl.sign || cs.contains 43,
    blank := fl.blank || cs.contains 32, alt := fl.alt || cs.contains 35,
    zero := fl.zero || cs.contains 48 }

theorem flagsLoop_eq (fuel : Nat) (l : List Nat) (a : FArg) (ctx : FCtx) (hf : l.length < fuel) :
    ∃ chx, ((l = [] ∧ chx = a.ch) ∨ isFlagCh chx = true) ∧
      parseFlagsLoop fuel ⟨a, l, false, ctx⟩ =
        atState { a with flags := flagsOr a.flags (l.takeWhile isFlagCh) } ctx chx
          (l.dropWhile isFlagCh) := by
  induction l generalizing fuel a with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    refine ⟨a.ch, .inl ⟨rfl, rfl⟩, ?_⟩
    simp [parseFlagsLoop, FParse.next, atState, flagsOr]
  | cons c t ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.length_cons] at hf
    by_cases hc : isFlagCh c = true
    · have hcases : c = 45 ∨ c = 43 ∨ c = 32 ∨ c = 35 ∨ c = 48 := by
        simp [isFlagCh] at hc; omega
      have key : ∀ g : FFlags, parseFlagsLoop (f + 1) ⟨a, c :: t, false, ctx⟩ =
          parseFlagsLoop f ⟨{ a with ch := c, flags := g }, t, false, ctx⟩ →
          flagsOr g (t.takeWhile isFlagCh) = flagsOr a.flags ((c :: t).takeWhile isFlagCh) →
          ∃ chx, ((c :: t = [] ∧ chx = a.ch) ∨ isFlagCh chx = true) ∧
            parseFlagsLoop (f + 1) ⟨a, c :: t, false, ctx⟩ =
              atState { a with flags := flagsOr a.flags ((c :: t).takeWhile isFlagCh) } ctx chx
                ((c :: t).dropWhile isFlagCh) := by
        intro g hstep hfl
        obtain ⟨chx, hch, heq⟩ := ih f { a with ch := c, flags := g } (by omega)
        refine ⟨chx, ?_, ?_⟩
        · rcases hch with h | h
          · exact .inr (by simp at h; rw [h.2]; exact hc)
          · exact .inr h
        · rw [hstep, heq]
          simp only [List.dropWhile_cons, hc, if_true, hfl]
          cases t.dropWhile isFlagCh <;> rfl
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact key { a.flags with ljust := true } (by simp [parseFlagsLoop, FParse.next])
          (by simp [flagsOr, List.takeWhile_cons, isFlagCh])
      · exact key { a.flags with sign := true } (by simp [parseFlagsLoop, FParse.next])
          (by simp [flagsOr, List.takeWhile_cons, isFlagCh])
      · exact key { a.flags with blank := true } (by simp [parseFlagsLoop, FParse.next])
          (by simp [flagsOr, List.takeWhile_cons, isFlagCh])
      · exact key { a.flags with alt := true } (by simp [parseFlagsLoop, FParse.next])
          (by simp [flagsOr, List.takeWhile_cons, isFlagCh])
      · exact key { a.flags with zero := true } (by simp [parseFlagsLoop, FParse.next])
          (by simp [flagsOr, List.takeWhile_cons, isFlagCh])
    · refine ⟨45, .inr rfl, ?_⟩
      have hc' : isFlagCh c = false := by simpa using hc
      have h45 : (c == 45) = false := by simp [isFlagCh] at hc'; simp; omega
      have h43 : (c == 43) = false := by simp [isFlagCh] at hc'; simp; omega
      have h32 : (c == 32) = false := by simp [isFlagCh] at hc'; simp; omega
      have h35 : (c == 35) = false := by simp [isFlagCh] at hc'; simp; omega
      have h48 : (c == 48) = false := by simp [isFlagCh] at hc'; simp; omega
      simp [parseFlagsLoop, FParse.next, atState, List.takeWhile_cons, List.dropWhile_cons, hc', h45,
        h43, h32, h35, h48, flagsOr]

/-- The value of the digits after the first, from the first. -/
def digitsFrom (v : Int) (l : List Nat) : Int :=
  (l.takeWhile isAsciiDigit).foldl (fun (a : Int) (c : Nat) => a * 10 + ((c : Int) - 48)) v

theorem digitsFrom_ge (l : List Nat) (v : Int) (hv : 0 ≤ v) : v ≤ digitsFrom v l := by
  induction l generalizing v with
  | nil => simp [digitsFrom]
  | cons c t ih =>
    by_cases hc : isAsciiDigit c = true
    · have h48 : 48 ≤ c := by simp [isAsciiDigit] at hc; omega
      have := ih (v * 10 + ((c : Int) - 48)) (by omega)
      simp only [digitsFrom, List.takeWhile_cons, hc, if_true, List.foldl_cons] at this ⊢
      omega
    · have hc' : isAsciiDigit c = false := by simpa using hc
      simp [digitsFrom, List.takeWhile_cons, hc']

theorem digitsLoop_eq (limit : Int) (msg : String) (hl : 9 ≤ limit) (l : List Nat) (fuel : Nat)
    (v : Int) (a : FArg) (ctx : FCtx) (hf : l.length < fuel) (hv0 : 0 ≤ v) (hv : v ≤ limit) :
    ∃ chx, digitsLoop limit msg fuel v ⟨a, l, false, ctx⟩ =
      if digitsFrom v l > limit then .error (.valueError msg)
      else .ok (digitsFrom v l, atState a ctx chx (l.dropWhile isAsciiDigit)) := by
  induction l generalizing fuel v a with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    refine ⟨a.ch, ?_⟩
    have : ¬ (v > limit) := by omega
    simp [digitsLoop, FParse.next, atState, digitsFrom, this]
  | cons c t ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.length_cons] at hf
    by_cases hc : isAsciiDigit c = true
    · have hc1 : 48 ≤ c ∧ c ≤ 57 := by simp [isAsciiDigit] at hc; omega
      by_cases hbig : v > (limit - ((c : Int) - 48)) / 10
      · refine ⟨a.ch, ?_⟩
        have hge := digitsFrom_ge t (v * 10 + ((c : Int) - 48)) (by omega)
        have hgt : digitsFrom v (c :: t) > limit := by
          have : digitsFrom v (c :: t) = digitsFrom (v * 10 + ((c : Int) - 48)) t := by
            simp [digitsFrom, List.takeWhile_cons, hc]
          rw [this]; omega
        simp only [digitsLoop, FParse.next, hc, Bool.not_true, Bool.false_eq_true, if_false, hbig,
          if_true, hgt]
      · obtain ⟨chx, h⟩ := ih f (v * 10 + ((c : Int) - 48)) { a with ch := c } (by omega)
          (by omega) (by omega)
        refine ⟨chx, ?_⟩
        have hd : digitsFrom v (c :: t) = digitsFrom (v * 10 + ((c : Int) - 48)) t := by
          simp [digitsFrom, List.takeWhile_cons, hc]
        have hdw : (c :: t).dropWhile isAsciiDigit = t.dropWhile isAsciiDigit := by
          simp [List.dropWhile_cons, hc]
        simp only [digitsLoop, FParse.next, hc, Bool.not_true, Bool.false_eq_true, if_false, hbig]
        rw [h, hd, hdw]
        cases t.dropWhile isAsciiDigit <;> rfl
    · refine ⟨a.ch, ?_⟩
      have hc' : isAsciiDigit c = false := by simpa using hc
      have : ¬ (v > limit) := by omega
      simp [digitsLoop, FParse.next, atState, digitsFrom, List.takeWhile_cons, List.dropWhile_cons,
        hc', this]

theorem formatErr_noKey (mk : String → PyExc) (ctx : FCtx) (a : FArg) (msg : String)
    (h : a.key = Option.none) : formatErr mk ctx a msg = argErr mk ctx msg := by
  simp [formatErr, argErr, h]

theorem runVal_cons (c : Nat) (t : List Nat) (hc : isAsciiDigit c = true) :
    runVal ((c :: t).takeWhile isAsciiDigit) = digitsFrom ((c : Int) - 48) t := by
  simp [runVal, digitsFrom, List.takeWhile_cons, hc]

theorem next_at (a : FArg) (l : List Nat) (ctx : FCtx) :
    (⟨a, l, false, ctx⟩ : FParse).next = atState a ctx a.ch l := by
  cases l <;> rfl

theorem atState_cons (a : FArg) (ctx : FCtx) (chx c : Nat) (t : List Nat) :
    atState a ctx chx (c :: t) = ⟨{ a with ch := c }, t, false, ctx⟩ := rfl

theorem atState_nil (a : FArg) (ctx : FCtx) (chx : Nat) :
    atState a ctx chx [] = ⟨{ a with ch := chx }, [], true, ctx⟩ := rfl

theorem at_setPrec (a : FArg) (ctx : FCtx) (chx : Nat) (l : List Nat) (v : Int) :
    ({ atState a ctx chx l with arg := { (atState a ctx chx l).arg with prec := v } } : FParse) =
      atState { a with prec := v } ctx chx l := by
  cases l <;> rfl

theorem at_setWidth (a : FArg) (ctx : FCtx) (chx : Nat) (l : List Nat) (v : Int) :
    ({ atState a ctx chx l with arg := { (atState a ctx chx l).arg with width := v } } : FParse) =
      atState { a with width := v } ctx chx l := by
  cases l <;> rfl

/-- The end, :654-668. -/
theorem parseEnd_eq (ch : Nat) (fl : FFlags) (w pr : Int) (fs : Nat) (key : Option Str)
    (rest : List Nat) (ex : Bool) (ctx : FCtx) :
    parseEnd fs ⟨⟨ch, fl, w, pr, false, fs, key⟩, rest, ex, ctx⟩ =
      if ex then .error (.valueError s!"stray % at position {fs}")
      else toP <$> specC fs key fl w pr ctx (modSkip (ch :: rest)) := by
  cases ex with
  | true => simp [parseEnd]
  | false =>
    by_cases hm : ch = 104 ∨ ch = 108 ∨ ch = 76
    · have hb : (ch == 104 || ch == 108 || ch == 76) = true := by simp; omega
      cases rest with
      | nil => simp [parseEnd, hb, FParse.next, modSkip, hm, specC, convSyn, Functor.map, Except.map]
      | cons c t =>
        simp [parseEnd, hb, FParse.next, modSkip, hm, specC, convSyn, toP, Functor.map,
          Except.map]
    · have hb : (ch == 104 || ch == 108 || ch == 76) = false := by simp; omega
      simp [parseEnd, hb, modSkip, hm, specC, convSyn, toP, Functor.map, Except.map]

/-- Once the format has ended, the precision and the end give `stray %`. -/
theorem precTail_exhausted (fuel ch : Nat) (fl : FFlags) (w pr : Int) (fs : Nat)
    (key : Option Str) (ctx : FCtx) :
    (parsePrecArg fuel ⟨⟨ch, fl, w, pr, false, fs, key⟩, [], true, ctx⟩ >>= fun p => parseEnd fs p) =
      .error (.valueError s!"stray % at position {fs}") := by
  by_cases h46 : ch = 46
  · subst h46
    simp [parsePrecArg, FParse.next, parseEnd, isAsciiDigit, bind, Except.bind]
  · have hb : (ch != 46) = true := by simp [h46]
    simp [parsePrecArg, hb, parseEnd, bind, Except.bind]

/-- Once the format has ended (and not on a `*`), the width, the precision and the end give
`stray %`. -/
theorem widthTail_exhausted (fuel ch : Nat) (fl : FFlags) (w pr : Int) (fs : Nat)
    (key : Option Str) (ctx : FCtx) (h42 : ch ≠ 42) :
    (parseWidthArg fuel ⟨⟨ch, fl, w, pr, false, fs, key⟩, [], true, ctx⟩ >>= fun p =>
        parsePrecArg fuel p >>= fun p => parseEnd fs p) =
      .error (.valueError s!"stray % at position {fs}") := by
  have hb : (ch == 42) = false := by simp [h42]
  by_cases hd : isAsciiDigit ch = true
  · have hdl : digitsLoop ssizeMax s!"width too big at position {fs}" fuel ((ch : Int) - 48)
        ⟨⟨ch, fl, w, pr, false, fs, key⟩, [], true, ctx⟩ =
        .ok (((ch : Int) - 48), ⟨⟨ch, fl, w, pr, false, fs, key⟩, [], true, ctx⟩) := by
      cases fuel with
      | zero => simp [digitsLoop]
      | succ f => simp [digitsLoop, FParse.next]
    simp only [parseWidthArg, hb, Bool.false_eq_true, ↓reduceIte, hd, hdl, bind, Except.bind]
    exact precTail_exhausted fuel ch fl _ pr fs key ctx
  · have hd' : isAsciiDigit ch = false := by simpa using hd
    simp only [parseWidthArg, hb, Bool.false_eq_true, ↓reduceIte, hd', bind, Except.bind]
    exact precTail_exhausted fuel ch fl w pr fs key ctx

theorem getNextArg_ctx (b : Bool) (ctx : FCtx) (v : FObj) (ctx' : FCtx)
    (h : getNextArg b ctx = .ok (v, ctx')) : ctx'.arglen = ctx.arglen ∧ ctx'.dict = ctx.dict := by
  unfold getNextArg at h
  split at h
  · split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩
    · split at h <;> simp only [Except.ok.injEq, Prod.mk.injEq] at h <;> (rw [← h.2]; exact ⟨rfl, rfl⟩)
  · cases h

theorem parseEnd_at (ch : Nat) (fl : FFlags) (w pr : Int) (fs : Nat) (key : Option Str)
    (ctx : FCtx) (chx : Nat) (l : List Nat) :
    parseEnd fs (atState ⟨ch, fl, w, pr, false, fs, key⟩ ctx chx l) =
      toP <$> specC fs key fl w pr ctx (modSkip l) := by
  cases l with
  | nil =>
    simp only [atState]
    rw [parseEnd_eq]
    simp [modSkip, specC, convSyn, Functor.map, Except.map]
  | cons c t =>
    simp only [atState]
    rw [parseEnd_eq]
    rfl

theorem dropWhile_length_le (p : Nat → Bool) (l : List Nat) : (l.dropWhile p).length ≤ l.length :=
  (List.dropWhile_suffix p).length_le

theorem noKey_of (key : Option Str) (ctx : FCtx) (hk : key.isSome = true ↔ ctx.arglen < -1)
    (hk' : ¬ ctx.arglen < -1) : key = Option.none := by
  cases key with
  | none => rfl
  | some _ => exact absurd (hk.mp rfl) hk'

/-- The precision and the end, :600-668, from a state that has read `ch`, with `rest` to come. -/
theorem precTail_eq (fuel ch : Nat) (fl : FFlags) (w : Int) (fs : Nat) (key : Option Str)
    (rest : List Nat) (ctx : FCtx) (hf : rest.length < fuel)
    (hk : key.isSome = true ↔ ctx.arglen < -1) :
    (parsePrecArg fuel ⟨⟨ch, fl, w, -1, false, fs, key⟩, rest, false, ctx⟩ >>= fun p =>
        parseEnd fs p) =
      toP <$> specP ctx fs key fl w (ch :: rest) := by
  by_cases h46 : ch = 46
  · subst h46
    cases rest with
    | nil =>
      simp [parsePrecArg, FParse.next, parseEnd, specP, precSyn, numSyn, evalPrec, specC, modSkip,
        convSyn, isAsciiDigit, bind, Except.bind, Functor.map, Except.map]
    | cons c t =>
      simp only [List.length_cons] at hf
      by_cases h42 : c = 42
      · subst h42
        have hsp : specP ctx fs key fl w (46 :: 42 :: t) =
            (evalPrec ctx fs key.isSome (some .star) >>= fun r =>
              specC fs key fl w r.1 r.2 (modSkip t)) := by
          simp [specP, precSyn, numSyn] <;> rfl
        rw [hsp]
        simp only [parsePrecArg, next_at, atState_cons, atState_nil, Nat.reduceBNe, Nat.reduceBEq, Bool.false_eq_true,
          ↓reduceIte, evalPrec]
        by_cases hk' : ctx.arglen < -1
        · have hks : key.isSome = true := hk.mpr hk'
          simp [hk', hks, bind, Except.bind, Functor.map, Except.map]
        · have hkey := noKey_of key ctx hk hk'
          subst hkey
          simp only [hk', ↓reduceIte, Option.isSome_none, Bool.false_eq_true, starArg]
          cases hg : getNextArg false ctx with
          | error e => simp [bind, Except.bind, Functor.map, Except.map]
          | ok vc =>
            obtain ⟨v, ctx'⟩ := vc
            simp only [bind, Except.bind]
            cases hl : v.asLong with
            | none => simp [formatErr, argErr, Functor.map, Except.map]
            | some l =>
              simp only
              by_cases hr : l < -(2 ^ 31) ∨ 2 ^ 31 - 1 < l
              · have hr2 : l < -(2 ^ 31) ∨ l > 2 ^ 31 - 1 := hr
                have hr3 : l < -2147483648 ∨ 2147483647 < l := by omega
                simp [hr, hr2, hr3, formatErr, argErr, Functor.map, Except.map]
              · have hr2 : ¬ (l < -(2 ^ 31) ∨ l > 2 ^ 31 - 1) := hr
                have hm : (if l < 0 then 0 else l) = max 0 l := by
                  by_cases h0 : l < 0
                  · simp [h0]; omega
                  · simp [h0]; omega
                simp only [hr, hr2, ↓reduceIte, hm, next_at]
                rw [parseEnd_at]
      · by_cases hd : isAsciiDigit c = true
        · have hc1 : 48 ≤ c ∧ c ≤ 57 := by simp [isAsciiDigit] at hd; omega
          have hb42 : (c == 42) = false := by simp [h42]
          obtain ⟨chx, hdl⟩ := digitsLoop_eq (2 ^ 31 - 1) s!"precision too big at position {fs}"
            (by omega) t fuel ((c : Int) - 48) ⟨c, fl, w, 0, false, fs, key⟩ ctx (by omega) (by omega)
            (by omega)
          have hns : numSyn (c :: t) =
              (.num ((c :: t).takeWhile isAsciiDigit), t.dropWhile isAsciiDigit) := by
            simp [numSyn, h42, hd, List.dropWhile_cons]
          have hsp : specP ctx fs key fl w (46 :: c :: t) =
              (evalPrec ctx fs key.isSome (some (.num ((c :: t).takeWhile isAsciiDigit))) >>= fun r =>
                specC fs key fl w r.1 r.2 (modSkip (t.dropWhile isAsciiDigit))) := by
            simp [specP, precSyn, hns] <;> rfl
          rw [hsp]
          simp only [parsePrecArg, next_at, atState_cons, atState_nil, Nat.reduceBNe, Nat.reduceBEq, Bool.false_eq_true,
            ↓reduceIte, hb42, hd, hdl, evalPrec, runVal_cons c t hd]
          by_cases hbig : digitsFrom ((c : Int) - 48) t > 2 ^ 31 - 1
          · have hbig' : 2147483647 < digitsFrom ((c : Int) - 48) t := by omega
            simp [hbig, hbig', bind, Except.bind, Functor.map, Except.map]
          · simp only [hbig, ↓reduceIte, bind, Except.bind, pure, Except.pure, at_setPrec]
            rw [parseEnd_at]
        · have hb42 : (c == 42) = false := by simp [h42]
          have hd' : isAsciiDigit c = false := by simpa using hd
          have hns : numSyn (c :: t) = (.none, c :: t) := by simp [numSyn, h42, hd']
          have hsp : specP ctx fs key fl w (46 :: c :: t) =
              specC fs key fl w 0 ctx (modSkip (c :: t)) := by
            simp [specP, precSyn, hns, evalPrec, bind, Except.bind]
          rw [hsp]
          simp only [parsePrecArg, next_at, atState_cons, atState_nil, Nat.reduceBNe, Nat.reduceBEq, Bool.false_eq_true,
            ↓reduceIte, hb42, hd', bind, Except.bind]
          rw [parseEnd_eq]
          rfl
  · have hb : (ch != 46) = true := by simp [h46]
    have hsp : specP ctx fs key fl w (ch :: rest) = specC fs key fl w (-1) ctx (modSkip (ch :: rest)) := by
      simp [specP, precSyn, h46, evalPrec, bind, Except.bind]
    rw [hsp]
    simp only [parsePrecArg, hb, ↓reduceIte, bind, Except.bind]
    rw [parseEnd_eq]
    rfl

theorem precTail_at (fuel ch : Nat) (fl : FFlags) (w : Int) (fs : Nat) (key : Option Str)
    (ctx : FCtx) (chx : Nat) (l : List Nat) (hf : l.length < fuel)
    (hk : key.isSome = true ↔ ctx.arglen < -1) :
    (parsePrecArg fuel (atState ⟨ch, fl, w, -1, false, fs, key⟩ ctx chx l) >>= fun p =>
        parseEnd fs p) =
      toP <$> specP ctx fs key fl w l := by
  cases l with
  | nil =>
    simp only [atState]
    rw [precTail_exhausted]
    simp [specP, precSyn, evalPrec, specC, modSkip, convSyn, bind, Except.bind, Functor.map,
      Except.map]
  | cons c t =>
    simp only [atState]
    exact precTail_eq fuel c fl w fs key t ctx (by simp at hf; omega) hk

/-- The width, the precision and the end, :543-668, from a state that has read `ch`. -/
theorem widthTail_eq (fuel ch : Nat) (fl : FFlags) (fs : Nat) (key : Option Str)
    (rest : List Nat) (ctx : FCtx) (hf : rest.length < fuel)
    (hk : key.isSome = true ↔ ctx.arglen < -1) :
    (parseWidthArg fuel ⟨⟨ch, fl, -1, -1, false, fs, key⟩, rest, false, ctx⟩ >>= fun p =>
        parsePrecArg fuel p >>= fun p => parseEnd fs p) =
      toP <$> specW ctx fs key fl (ch :: rest) := by
  by_cases h42 : ch = 42
  · subst h42
    have hsw : specW ctx fs key fl (42 :: rest) =
        (evalWidth ctx fs key.isSome fl .star >>= fun r => specP r.2.2 fs key r.2.1 r.1 rest) := by
      simp [specW, numSyn] <;> rfl
    rw [hsw]
    simp only [parseWidthArg, Nat.reduceBEq, ↓reduceIte, evalWidth]
    by_cases hk' : ctx.arglen < -1
    · have hks : key.isSome = true := hk.mpr hk'
      simp [hk', hks, bind, Except.bind, Functor.map, Except.map]
    · have hkey := noKey_of key ctx hk hk'
      subst hkey
      simp only [hk', ↓reduceIte, Option.isSome_none, Bool.false_eq_true, starArg]
      cases hg : getNextArg false ctx with
      | error e => simp [bind, Except.bind, Functor.map, Except.map]
      | ok vc =>
        obtain ⟨v, ctx'⟩ := vc
        simp only [bind, Except.bind]
        cases hl : v.asLong with
        | none => simp [formatErr, argErr, Functor.map, Except.map]
        | some l =>
          simp only
          by_cases h1 : l < ssizeMin ∨ l > ssizeMax
          · have h1' : l ≤ ssizeMin ∨ ssizeMax < l := by omega
            simp [h1, h1', formatErr, argErr, Functor.map, Except.map]
          · by_cases h2 : l = ssizeMin
            · have h1' : l ≤ ssizeMin ∨ ssizeMax < l := by omega
              simp [h1, h2, formatErr, argErr, Functor.map, Except.map]
            · have h1' : ¬ (l ≤ ssizeMin ∨ ssizeMax < l) := by omega
              have hwf : ((if l < 0 then (-l, { fl with ljust := true }) else (l, fl)) : Int × FFlags) =
                  ((l.natAbs : Int), { fl with ljust := fl.ljust || decide (l < 0) }) := by
                by_cases h0 : l < 0
                · simp only [h0, ↓reduceIte, decide_true, Bool.or_true]
                  congr 1; omega
                · simp only [h0, ↓reduceIte, decide_false, Bool.or_false]
                  congr 1; omega
              have hc' := (getNextArg_ctx _ _ _ _ hg).1
              simp only [h1, h2, h1', ↓reduceIte, hwf, next_at]
              exact precTail_at fuel 42 _ _ fs Option.none ctx' 42 rest hf (by simp [hc', hk'])
  · by_cases hd : isAsciiDigit ch = true
    · have hb42 : (ch == 42) = false := by simp [h42]
      have hc1 : 48 ≤ ch ∧ ch ≤ 57 := by simp [isAsciiDigit] at hd; omega
      obtain ⟨chx, hdl⟩ := digitsLoop_eq ssizeMax s!"width too big at position {fs}"
        (by unfold ssizeMax; omega) rest fuel ((ch : Int) - 48) ⟨ch, fl, -1, -1, false, fs, key⟩ ctx hf
        (by omega) (by unfold ssizeMax; omega)
      have hns : numSyn (ch :: rest) =
          (.num ((ch :: rest).takeWhile isAsciiDigit), rest.dropWhile isAsciiDigit) := by
        simp [numSyn, h42, hd, List.dropWhile_cons]
      have hsw : specW ctx fs key fl (ch :: rest) =
          (evalWidth ctx fs key.isSome fl (.num ((ch :: rest).takeWhile isAsciiDigit)) >>= fun r =>
            specP r.2.2 fs key r.2.1 r.1 (rest.dropWhile isAsciiDigit)) := by
        simp [specW, hns] <;> rfl
      rw [hsw]
      simp only [parseWidthArg, hb42, Bool.false_eq_true, ↓reduceIte, hd, hdl, evalWidth,
        runVal_cons ch rest hd]
      by_cases hbig : digitsFrom ((ch : Int) - 48) rest > ssizeMax
      · simp [hbig, bind, Except.bind, Functor.map, Except.map]
      · simp only [hbig, ↓reduceIte, bind, Except.bind, pure, Except.pure, at_setWidth]
        exact precTail_at fuel _ fl _ fs key ctx chx _
          (Nat.lt_of_le_of_lt (dropWhile_length_le _ _) hf) hk
    · have hb42 : (ch == 42) = false := by simp [h42]
      have hd' : isAsciiDigit ch = false := by simpa using hd
      have hns : numSyn (ch :: rest) = (.none, ch :: rest) := by simp [numSyn, h42, hd']
      have hsw : specW ctx fs key fl (ch :: rest) = specP ctx fs key fl (-1) (ch :: rest) := by
        simp [specW, hns, evalWidth, bind, Except.bind]
      rw [hsw]
      simp only [parseWidthArg, hb42, Bool.false_eq_true, ↓reduceIte, hd', bind, Except.bind]
      exact precTail_eq fuel ch fl (-1) fs key rest ctx hf hk

/-- From the flags on, :528-668. -/
theorem body_eq (fuel ch : Nat) (fs : Nat) (key : Option Str) (r1 : List Nat) (ctx : FCtx)
    (h42 : r1 = [] → ch ≠ 42) (hf : r1.length < fuel)
    (hk : key.isSome = true ↔ ctx.arglen < -1) :
    (parseWidthArg fuel (parseFlagsLoop fuel ⟨⟨ch, {}, -1, -1, false, fs, key⟩, r1, false, ctx⟩) >>=
        fun p => parsePrecArg fuel p >>= fun p => parseEnd fs p) =
      toP <$> specW ctx fs key (flagsOf (r1.takeWhile isFlagCh)) (r1.dropWhile isFlagCh) := by
  obtain ⟨chx, hch, heq⟩ := flagsLoop_eq fuel r1 ⟨ch, {}, -1, -1, false, fs, key⟩ ctx hf
  rw [heq]
  have hfo : flagsOr {} (r1.takeWhile isFlagCh) = flagsOf (r1.takeWhile isFlagCh) := by
    simp [flagsOr, flagsOf]
  simp only [hfo]
  have hlen := dropWhile_length_le isFlagCh r1
  generalize hd : r1.dropWhile isFlagCh = d at hlen ⊢
  cases d with
  | nil =>
    have hc42 : chx ≠ 42 := by
      rcases hch with ⟨h1, h2⟩ | h
      · rw [h2]; exact h42 h1
      · intro h0; rw [h0] at h; exact absurd h (by decide)
    simp only [atState]
    rw [widthTail_exhausted fuel chx _ _ _ fs key ctx hc42]
    simp [specW, numSyn, evalWidth, specP, precSyn, evalPrec, specC, modSkip, convSyn, bind,
      Except.bind, Functor.map, Except.map]
  | cons c t =>
    simp only [atState]
    exact widthTail_eq fuel c _ fs key t ctx (by simp at hlen; omega) hk

def dep (pc : Int) (l : List Nat) : Int := pc + (l.count 40 : Int) - (l.count 41 : Int)

theorem dep_cons (pc : Int) (c : Nat) (l : List Nat) :
    dep pc (c :: l) = dep (pc + ((if c = 40 then 1 else 0) - (if c = 41 then 1 else 0))) l := by
  simp only [dep, List.count_cons, beq_iff_eq]
  by_cases h40 : c = 40 <;> by_cases h41 : c = 41 <;> simp [h40, h41] <;> omega

theorem find_range_succ (p : Nat → Bool) (n : Nat) :
    (List.range (n + 1)).find? p =
      if p 0 = true then some 0 else ((List.range n).find? (fun k => p (k + 1))).map Nat.succ := by
  rw [List.range_succ_eq_map, List.find?_cons, List.find?_map]
  cases h : p 0 <;> simp [h] <;> rfl

theorem scanKey_eq (l : List Nat) : ∀ (fuel pc : Nat) (acc : List Nat), 1 ≤ pc → l.length < fuel →
    scanKey fuel pc acc l = ((List.range l.length).find? fun k => dep pc (l.take (k + 1)) == 0).map
      fun k => (acc.reverse ++ l.take k, l.drop (k + 1)) := by
  induction l with
  | nil => intro fuel pc acc _ _; cases fuel <;> simp [scanKey]
  | cons c t ih =>
    intro fuel pc acc hpc hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.length_cons] at hf
    rw [List.length_cons, find_range_succ]
    have hsc : scanKey (f + 1) pc acc (c :: t) =
        if (if c == 41 then pc - 1 else if c == 40 then pc + 1 else pc) = 0 then some (acc.reverse, t)
        else scanKey f (if c == 41 then pc - 1 else if c == 40 then pc + 1 else pc) (c :: acc) t := rfl
    rw [hsc]
    have hd : ∀ l : List Nat, dep (pc : Int) (c :: l) =
        dep (((if c == 41 then pc - 1 else if c == 40 then pc + 1 else pc : Nat)) : Int) l := by
      intro l
      rw [dep_cons]
      congr 1
      by_cases h41 : c = 41
      · subst h41; simp; omega
      · by_cases h40 : c = 40
        · subst h40; simp
        · simp [h41, h40]
    have hp0 : dep (pc : Int) ((c :: t).take (0 + 1)) =
        (((if c == 41 then pc - 1 else if c == 40 then pc + 1 else pc : Nat)) : Int) := by
      rw [Nat.zero_add, List.take_succ_cons, List.take_zero, hd]; simp [dep]
    have hpk : ∀ k, dep (pc : Int) ((c :: t).take (k + 1 + 1)) =
        dep (((if c == 41 then pc - 1 else if c == 40 then pc + 1 else pc : Nat)) : Int) (t.take (k + 1)) := by
      intro k; rw [List.take_succ_cons, hd]
    simp only [hp0, hpk]
    generalize (if c == 41 then pc - 1 else if c == 40 then pc + 1 else pc) = q
    by_cases hz : q = 0
    · subst hz; simp
    · have hq1 : 1 ≤ q := by omega
      rw [if_neg hz, ih f q (c :: acc) hq1 (by omega)]
      have : ((q : Int) == 0) = false := by simp; omega
      simp only [this, Bool.false_eq_true, ↓reduceIte, Option.map_map]
      congr 1
      funext k
      simp

theorem docKey_eq (t : List Nat) (fuel : Nat) (hf : t.length < fuel) :
    scanKey fuel 1 [] t = docKey t := by
  rw [scanKey_eq t fuel 1 [] (Nat.le_refl 1) hf]
  simp [docKey, keyDepth, dep]

theorem docKey_len (t k a : List Nat) (h : docKey t = some (k, a)) : a.length ≤ t.length := by
  simp only [docKey, Option.map_eq_some_iff] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [Prod.mk.injEq] at hi
  rw [← hi.2]; simp

theorem percentArgParseSpec_proven : PercentArgParseSpec := by
  intro ctx start rest
  rw [spec_staged]
  simp only [formatArgParse]
  cases rest with
  | nil =>
    have hk : ¬ ((0 : Nat) == 40) = true := by decide
    simp only [parseKey, List.headD_nil, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, keySyn,
      evalKey]
    by_cases hl : ctx.arglen < -1
    · simp [hl, bind, Except.bind]
    · simp only [hl, ↓reduceIte, bind, Except.bind]
      have hb := body_eq (([] : List Nat).length + 1) 0 start Option.none [] ctx (fun _ => by decide) (by simp)
        (by simp [hl])
      simp only [bind, Except.bind] at hb
      exact hb
  | cons c t =>
    by_cases h40 : c = 40
    · subst h40
      have hb : ((40 : Nat) == 40) = true := rfl
      simp only [parseKey, List.headD_cons, Nat.reduceBEq, ↓reduceIte, keySyn, List.tail_cons]
      rw [docKey_eq t _ (by simp only [List.length_cons]; omega)]
      cases hd : ctx.dict with
      | none =>
        cases docKey t with
        | none => simp [evalKey, hd, mappingErr, bind, Except.bind]
        | some ka => obtain ⟨k, a⟩ := ka; simp [evalKey, hd, mappingErr, bind, Except.bind]
      | some m =>
        cases hdk : docKey t with
        | none => simp [evalKey, hd, bind, Except.bind]
        | some ka =>
          obtain ⟨k, a⟩ := ka
          simp only [evalKey, hd]
          cases hg : m.getItem k with
          | error e => simp [bind, Except.bind, Functor.map, Except.map]
          | ok v =>
            simp only [bind, Except.bind, Functor.map, Except.map]
            have hal := docKey_len t k a hdk
            have hb := body_eq ((40 :: t).length + 1) 41 start (some k) a
              { ctx with cur := .single v, arglen := -3, argidx := -4 } (fun _ => by decide)
              (by simp only [List.length_cons]; omega) (by simp)
            simp only [bind, Except.bind, hd, Functor.map, Except.map] at hb
            exact hb
    · have hb : (c == 40) = false := by simp [h40]
      simp only [parseKey, List.headD_cons, hb, Bool.false_eq_true, ↓reduceIte, keySyn, h40,
        evalKey]
      by_cases hl : ctx.arglen < -1
      · simp [hl, bind, Except.bind]
      · simp only [hl, ↓reduceIte, bind, Except.bind]
        have hb := body_eq ((c :: t).length + 1) c start Option.none (c :: t) ctx
          (fun h => by simp at h) (by simp) (by simp [hl])
        simp only [bind, Except.bind] at hb
        exact hb

/-! ## Wrong parsers the property rejects

Each is a plausible misreading of :464-671. `percentArgParseSpec_proven` equates the model with the
reference, so each is refuted below against the model on one directive, whose value under the model
is the one 3.15.2 gives (`argParse_cpython`, each run on 3.15.2 through `%`):

```
'%(a(b)c)s' % {'a(b)c': 'v'} -> 'v'
'%.2147483648s' % ('a',) -> ValueError: precision too big at position 0
'%05d' % (3,) -> '00003'          '%ld' % (5,) -> '5'          '%.*s' % (-1, 'ab') -> ''
'%(a)s' % {'a': 1} -> '1'
```
-/

/-- The stages of `formatArgParse` with the key, precision and end stages replaceable. -/
def parseWith (key : Nat → Nat → FParse → Py FParse) (prec : Nat → FParse → Py FParse)
    (fin : Nat → FParse → Py FParse) (p : FParse) : Py FParse := do
  let fuel := p.rest.length + 1
  let start := p.arg.fmtstart
  let p ← key fuel start p
  let p := parseFlagsLoop fuel p
  let p ← parseWidthArg fuel p
  let p ← prec fuel p
  fin start p

/-- The key ends at the first `)`, nested parentheses not counted. -/
def wrongArgParse1 : FParse → Py FParse :=
  parseWith (fun fuel start p =>
    if p.arg.ch == 40 then
      match p.ctx.dict with
      | none => parseKey fuel start p
      | some m =>
        let r := p.rest.tail
        if r.contains 41 then do
          let key := r.takeWhile (· != 41)
          let v ← m.getItem key
          .ok ({ p with rest := (r.dropWhile (· != 41)).tail,
                        arg := { p.arg with key := some key, ch := 41 },
                        ctx := { p.ctx with cur := .single v, arglen := -3, argidx := -4 } } : FParse)
        else .error (.valueError s!"stray % or incomplete format key at position {start}")
    else parseKey fuel start p) parsePrecArg parseEnd

/-- The precision is bounded by `PY_SSIZE_T_MAX`, as the width is, not by `INT_MAX`. -/
def wrongArgParse2 : FParse → Py FParse :=
  parseWith parseKey (fun fuel p =>
    if p.arg.ch == 46 then
      let q := ({ p with arg := { p.arg with prec := 0 } } : FParse).next
      if isAsciiDigit q.arg.ch then do
        let (v, p') ← digitsLoop ssizeMax s!"precision too big at position {q.arg.fmtstart}" fuel
          ((q.arg.ch : Int) - 48) q
        .ok { p' with arg := { p'.arg with prec := v } }
      else parsePrecArg fuel p
    else parsePrecArg fuel p) parseEnd

/-- `0` is not a flag. -/
def wrongArgParse3 (p : FParse) : Py FParse :=
  (fun q : FParse => { q with arg := { q.arg with flags := { q.arg.flags with zero := false } } }) <$>
    formatArgParse p

/-- The length modifier `h`, `l`, `L` is not skipped. -/
def wrongArgParse4 : FParse → Py FParse :=
  parseWith parseKey parsePrecArg fun start p =>
    if p.exhausted then .error (.valueError s!"stray % at position {start}") else .ok p

/-- A negative `*` precision is refused like one too big. -/
def wrongArgParse5 : FParse → Py FParse :=
  parseWith parseKey (fun fuel p => do
    let q ← parsePrecArg fuel p
    if p.arg.ch == 46 && q.ctx != p.ctx && q.arg.prec == 0 then
      .error (formatErr .overflowError q.ctx q.arg "too big for precision")
    else .ok q) parseEnd

/-- A `dict` given as the one argument is not taken as the mapping: a key is refused with
`format requires a mapping` unless `ctx->args` is not a lone object (the mapping test made on
`ctx->args` instead of `ctx->dict`). -/
def wrongArgParse6 (p : FParse) : Py FParse :=
  if p.arg.ch == 40 then
    match p.ctx.cur with
    | .single _ => .error (mappingErr p.ctx)
    | _ => formatArgParse p
  else formatArgParse p

/-- The entry state `unicode_format_arg` gives the parser for the text `t` after a `%` at 0. -/
def parseAt (t : List Nat) (ctx : FCtx) : FParse :=
  { arg := { ch := t.headD 0, fmtstart := 0 }, rest := t, exhausted := false, ctx := ctx }

/-- The context `PyUnicode_Format` makes for a `dict`. -/
def dictCtx (items : List (Str × FObj)) : FCtx :=
  { cur := (FArgs.dict items).self, arglen := -1, argidx := -2, dict := (FArgs.dict items).dictOf }

theorem argParse_cpython :
    pyUnicodeFormat (lit "%(a(b)c)s") (.dict [(lit "a(b)c", .str (lit "v"))]) = .ok (lit "v") ∧
    pyUnicodeFormat (lit "%.2147483648s") (.tuple [.str (lit "a")]) =
      .error (.valueError "precision too big at position 0") ∧
    pyUnicodeFormat (lit "%05d") (.tuple [.int 3]) = .ok (lit "00003") ∧
    pyUnicodeFormat (lit "%ld") (.tuple [.int 5]) = .ok (lit "5") ∧
    pyUnicodeFormat (lit "%.*s") (.tuple [.int (-1), .str (lit "ab")]) = .ok [] ∧
    pyUnicodeFormat (lit "%(a)s") (.dict [(lit "a", .int 1)]) = .ok (lit "1") := by
  decide +kernel

theorem wrongArgParse_rejected :
    wrongArgParse1 (parseAt (lit "(a(b)c)s") (dictCtx [(lit "a(b)c", .str (lit "v"))])) ≠
      formatArgParse (parseAt (lit "(a(b)c)s") (dictCtx [(lit "a(b)c", .str (lit "v"))])) ∧
    wrongArgParse2 (parseAt (lit ".2147483648s") (tupleCtx [.str (lit "a")] 0 none)) ≠
      formatArgParse (parseAt (lit ".2147483648s") (tupleCtx [.str (lit "a")] 0 none)) ∧
    wrongArgParse3 (parseAt (lit "05d") (tupleCtx [.int 3] 0 none)) ≠
      formatArgParse (parseAt (lit "05d") (tupleCtx [.int 3] 0 none)) ∧
    wrongArgParse4 (parseAt (lit "ld") (tupleCtx [.int 5] 0 none)) ≠
      formatArgParse (parseAt (lit "ld") (tupleCtx [.int 5] 0 none)) ∧
    wrongArgParse5 (parseAt (lit ".*s") (tupleCtx [.int (-1), .str (lit "ab")] 0 none)) ≠
      formatArgParse (parseAt (lit ".*s") (tupleCtx [.int (-1), .str (lit "ab")] 0 none)) ∧
    wrongArgParse6 (parseAt (lit "(a)s") (dictCtx [(lit "a", .int 1)])) ≠
      formatArgParse (parseAt (lit "(a)s") (dictCtx [(lit "a", .int 1)])) := by
  decide +kernel

end PyLean.UnicodeObj
