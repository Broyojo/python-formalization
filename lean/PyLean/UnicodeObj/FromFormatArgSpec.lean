import PyLean.UnicodeObj.FromFormatSpec
import PyLean.UnicodeObj.ObjectFromFormatTwin

/-!
The whole body of `unicode_fromformat_arg`, Objects/unicodeobject.c:2698-3113 (CPython 3.15.2), against
a specification written from Doc/c-api/unicode.rst: a conversion specifier is `%`, flags (`-`, `0`,
and `#`, which only `%T` and `%N` read), a minimum width (digits or `*`, an `int` whose sign gives `-`),
a precision (`.` with digits or `*`; a bare `.` is no precision), a length modifier (`l ll z t j`),
then the conversion. The arguments are typed (`VArg`, see ObjectFromFormat.lean); an argument of
another type than `va_arg` asks for is undefined behaviour, which both sides give as `vaError`.
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

/-! ## The specification -/

def isFlagC (c : Nat) : Bool := c == 45 || c == 48 || c == 35

/-- One decimal digit more. -/
def stepD (a : Int) (c : Nat) : Int := a * 10 + ((c : Int) - 48)

/-- A run of decimal digits as a width or a precision: its value, or `ValueError(msg)` when it is
above `PY_SSIZE_T_MAX`. Leading zeros count for nothing. -/
def digitsSpec (msg : String) (ds : List Nat) : Py Int :=
  if ds.foldl stepD 0 > ssizeMax then .error (.valueError msg) else .ok (ds.foldl stepD 0)

/-- The width: `*` takes an `int`, whose absolute value is the width and whose sign is the `-`
flag; digits are the width; else there is none (-1). -/
def widthSpec (s : FSpec) (f : List Nat) (args : List VArg) : Py (FSpec × List Nat × List VArg) :=
  if f.head? = some 42 then do
    let (v, a) ← popC .int args
    pure ({ s with ljust := s.ljust || decide (v < 0), width := (v.natAbs : Int) }, f.tail, a)
  else
    let ds := f.takeWhile isDigitC
    if ds.isEmpty then pure (s, f, args)
    else do
      let v ← digitsSpec "width too big" ds
      pure ({ s with width := v }, f.dropWhile isDigitC, args)

/-- The precision: `.*` takes an `int`, a negative one giving -2 (not "omitted"); `.` with digits
is the precision; a `.` alone, or nothing, leaves none (-1). -/
def precSpec (s : FSpec) (f : List Nat) (args : List VArg) : Py (FSpec × List Nat × List VArg) :=
  if f.head? = some 46 then
    let t := f.tail
    if t.head? = some 42 then do
      let (v, a) ← popC .int args
      pure ({ s with precision := if v < 0 then -2 else v }, t.tail, a)
    else
      let ds := t.takeWhile isDigitC
      if ds.isEmpty then pure (s, t, args)
      else do
        let v ← digitsSpec "precision too big" ds
        pure ({ s with precision := v }, t.dropWhile isDigitC, args)
  else pure (s, f, args)

/-- Everything before the conversion character, from the character after `%`: the flags are the
run of `-`, `0` and `#` (any order, repeated), then the width, the precision and the length. -/
def specParse (f0 : List Nat) (args : List VArg) : Py (FSpec × List Nat × List VArg) := do
  let fl := f0.takeWhile isFlagC
  let s0 : FSpec := { ljust := decide (45 ∈ fl), zero := decide (48 ∈ fl), alt := decide (35 ∈ fl) }
  let (s1, f2, a1) ← widthSpec s0 (f0.dropWhile isFlagC) args
  let (s2, f3, a2) ← precSpec s1 f2 a1
  let (sizemod, f4) := parseSizemod f3
  pure ({ s2 with sizemod }, f4, a2)

def isIntConv (c : Nat) : Prop := c = 100 ∨ c = 105 ∨ c = 111 ∨ c = 117 ∨ c = 120 ∨ c = 88

instance (c : Nat) : Decidable (isIntConv c) := by unfold isIntConv; infer_instance

/-- What the documentation allows: the integer conversions take every length modifier, width and
precision; `%c` and `%p` none of them; `%s` and `%V` no length but `l`; the others no length. -/
def allowedSpec (s : FSpec) (c : Nat) : Bool :=
  if isIntConv c then true
  else if c = 99 ∨ c = 112 then s.sizemod = 0 ∧ s.width < 0 ∧ s.precision < 0
  else if c = 115 ∨ c = 86 then s.sizemod = 0 ∨ s.sizemod = F_LONG
  else s.sizemod = 0

/-- What `sprintf` prints for the argument, read as the type of the length modifier: the sign and
the digits of the signed value for `d`/`i`, of the unsigned value (two's complement wrap, as for a
negative `ptrdiff_t` under `%tu`) for `o u x X`, `X` in capitals. -/
def sprintSpec (c sizemod : Nat) (v : Int) : Bool × Str :=
  let bits := sizeBits sizemod
  if c = 100 ∨ c = 105 then (decide (wrapS bits v < 0), digitsOf 10 (wrapS bits v).natAbs)
  else
    let u := wrapU bits v
    (false, if c = 111 then digitsOf 8 u else if c = 117 then digitsOf 10 u
      else if c = 120 then digitsOf 16 u
      else (digitsOf 16 u).map fun c => if 97 ≤ c ∧ c ≤ 102 then c - 32 else c)

/-- An integer laid out as the documentation says: `precision` is the minimum number of digits,
made up with zeros in front; the width adds `fill` characters, spaces after the text with `-` and
before it otherwise; with `0` and no `-` the fill is zeros between the sign and the digits instead,
even with a precision (the second note: "Unlike to C printf the 0 flag has effect even when a
precision is given for integer conversions"). -/
def intSpec (neg : Bool) (ds : Str) (width precision : Int) (zero lj : Bool) : Str :=
  let zeros := (precision - ds.length).toNat
  let len : Int := (if neg then 1 else 0) + zeros + ds.length
  let fill := (width - len).toNat
  let sign : Str := if neg then [45] else []
  if zero && !lj then sign ++ List.replicate (fill + zeros) 48 ++ ds
  else if lj then sign ++ List.replicate zeros 48 ++ ds ++ List.replicate fill 32
  else List.replicate fill 32 ++ sign ++ List.replicate zeros 48 ++ ds

/-- `%p` on the pod (glibc): `printf("%p")` prints `0x` and lower-case hex digits, and `(nil)` for
NULL, to which :2930-2939 adds `0x`. Other C libraries print NULL differently; a scope limit. -/
def ptrSpec (v : Nat) : Str := if v = 0 then lit "0x(nil)" else lit "0x" ++ digitsOf 16 v

/-- The conversion `c`, its argument(s) taken in order. -/
def convSpec (p : List Nat) (s : FSpec) (c : Nat) (args : List VArg) : Py (Str × List VArg) :=
  if c = 99 then
    match popC .int args with
    | .ok (v, t) =>
      let o := wrapS 32 v
      if o < 0 ∨ o > maxUnicode then .error (.overflowError "character argument not in range(0x110000)")
      else .ok ([o.toNat], t)
    | .error e => .error e
  else if isIntConv c then
    match popC (intTy c s.sizemod) args with
    | .ok (v, t) =>
      .ok (intSpec (sprintSpec c s.sizemod v).1 (sprintSpec c s.sizemod v).2 s.width s.precision
        s.zero s.ljust, t)
    | .error e => .error e
  else if c = 112 then
    match args with
    | .ptr v :: t => .ok (ptrSpec v, t)
    | _ => vaError
  else if c = 115 then
    if s.sizemod != 0 then
      match args with
      | .wstr x :: t => (wcSpec x s.width s.precision s.ljust).map (·, t)
      | _ => vaError
    else
      match args with
      | .cstr b :: t => (utf8Spec b s.width s.precision s.ljust).map (·, t)
      | _ => vaError
  else if c = 85 then
    match args with
    | .obj (.str x) :: t => (writeStrSpec x s.width s.precision s.ljust).map (·, t)
    | _ => vaError
  else if c = 86 then
    match args with
    | o :: alt :: t =>
      match o, alt with
      | .obj (.str x), _ => (writeStrSpec x s.width s.precision s.ljust).map (·, t)
      | .nullObj, .wstr x =>
        if s.sizemod != 0 then (wcSpec x s.width s.precision s.ljust).map (·, t) else vaError
      | .nullObj, .cstr b =>
        if s.sizemod = 0 then (utf8Spec b s.width s.precision s.ljust).map (·, t) else vaError
      | _, _ => vaError
    | _ => vaError
  else if c = 83 ∨ c = 82 ∨ c = 65 then
    match args with
    | .obj o :: t => do
      let text ← if c = 83 then strG reprFuel o
        else if c = 82 then reprG reprFuel o else asciiG reprFuel o
      (writeStrSpec text s.width s.precision s.ljust).map (·, t)
    | _ => vaError
  else if c = 84 then
    match args with
    | .obj o :: t => (writeStrSpec (lit o.tpName) s.width s.precision s.ljust).map (·, t)
    | .inst n :: t => do
      let name ← typeFullName (typeSep s.alt) n
      (writeStrSpec name s.width s.precision s.ljust).map (·, t)
    | .type _ :: t => (writeStrSpec (lit "type") s.width s.precision s.ljust).map (·, t)
    | _ => vaError
  else if c = 78 then
    match args with
    | .type n :: t => do
      let name ← typeFullName (typeSep s.alt) n
      (writeStrSpec name s.width s.precision s.ljust).map (·, t)
    | .obj _ :: _ => .error (.typeError "%N argument must be a type")
    | .inst _ :: _ => .error (.typeError "%N argument must be a type")
    | _ => vaError
  else .error (invalidFormat p)

/-- A conversion specification, from the character after `%`: `%%` is a `%`; else the parse, then
`SystemError('invalid format string: <the format from the %>')` for what `allowedSpec` refuses (an
unknown conversion, or the NUL of a format that ends early, included), else the conversion. Returns
the text, the format after the conversion character, and the arguments left. -/
def argSpec (f0 : List Nat) (args : List VArg) : Py (Str × List Nat × List VArg) :=
  if ffChar f0 = 37 then .ok ([37], f0.tail, args)
  else do
    let (s, f, a) ← specParse f0 args
    if allowedSpec s (ffChar f) then do
      let (t, a') ← convSpec (37 :: f0) s (ffChar f) a
      .ok (t, f.tail, a')
    else .error (invalidFormat (37 :: f0))

/-- A run against a specification, with something else carried along. -/
def WritesA {β : Type} (w : UWriter) : Py (UWriter × β) → Py (Str × β) → Prop
  | .ok (w', b), .ok (t, b') => w'.text = w.text ++ t ∧ WInv w' ∧ b = b'
  | .error e, .error e' => e = e'
  | _, _ => False

/-! ## The parser -/

theorem ffParseFlags_eq (s : FSpec) (f : List Nat) :
    ffParseFlags s f =
      ({ s with ljust := s.ljust || decide (45 ∈ f.takeWhile isFlagC),
                zero := s.zero || decide (48 ∈ f.takeWhile isFlagC),
                alt := s.alt || decide (35 ∈ f.takeWhile isFlagC) }, f.dropWhile isFlagC) := by
  induction f generalizing s with
  | nil => simp [ffParseFlags]
  | cons c t ih =>
    simp only [ffParseFlags]
    by_cases h1 : c = 45
    · subst h1
      rw [ih]
      simp [isFlagC]
    · rw [if_neg h1]
      by_cases h2 : c = 48
      · subst h2
        rw [ih]
        simp [isFlagC]
      · rw [if_neg h2]
        by_cases h3 : c = 35
        · subst h3
          rw [ih]
          simp [isFlagC]
        · rw [if_neg h3]
          have hf : isFlagC c = false := by simp [isFlagC, h1, h2, h3]
          simp [List.takeWhile_cons, List.dropWhile_cons, hf]

theorem ffSsizeMax_val : ssizeMax = 9223372036854775807 := by decide

theorem isDigit_range {c : Nat} (h : isDigitC c = true) : 48 ≤ c ∧ c ≤ 57 := by
  simpa [isDigitC] using h

theorem ffTakeWhile_all {p : Nat → Bool} : ∀ (l : List Nat), ∀ x ∈ l.takeWhile p, p x = true := by
  intro l
  induction l with
  | nil => simp
  | cons c t ih =>
    intro x hx
    by_cases h : p c = true
    · simp only [List.takeWhile_cons, h, if_true, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h
      · exact ih x hx
    · simp [List.takeWhile_cons, h] at hx

theorem foldl_stepD_ge : ∀ (ds : List Nat) (a : Int), 0 ≤ a → (∀ c ∈ ds, isDigitC c = true) →
    a ≤ ds.foldl stepD a := by
  intro ds
  induction ds with
  | nil => intro a _ _; simp
  | cons c t ih =>
    intro a ha hd
    have hc := isDigit_range (hd c List.mem_cons_self)
    have h1 : a ≤ stepD a c := by unfold stepD; omega
    have := ih (stepD a c) (by omega) (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    simp only [List.foldl_cons]
    omega

theorem ffDigitLoop_eq (msg : String) : ∀ (t : List Nat) (v : Int), 0 ≤ v → v ≤ ssizeMax →
    digitLoop msg v t =
      if (t.takeWhile isDigitC).foldl stepD v > ssizeMax then .error (.valueError msg)
      else .ok ((t.takeWhile isDigitC).foldl stepD v, t.dropWhile isDigitC) := by
  intro t
  induction t with
  | nil => intro v _ hv; simp [digitLoop]; omega
  | cons c t ih =>
    intro v h0 hv
    simp only [digitLoop]
    by_cases hd : isDigitC c = true
    · have hc := isDigit_range hd
      rw [if_pos hd]
      simp only [List.takeWhile_cons, hd, List.dropWhile_cons, if_true, List.foldl_cons]
      have hge := foldl_stepD_ge (t.takeWhile isDigitC) (stepD v c) (by unfold stepD; omega)
        (fun x hx => ffTakeWhile_all _ x hx)
      rw [ffSsizeMax_val] at hv ⊢
      (try unfold stepD at hge)
      (try unfold stepD)
      by_cases ho : v > (9223372036854775807 - ((c : Int) - 48)) / 10
      · rw [if_pos ho, if_pos (by omega)]
      · rw [if_neg ho]
        have := ih (v * 10 + ((c : Int) - 48)) (by omega) (by rw [ffSsizeMax_val]; omega)
        rw [ffSsizeMax_val] at this
        exact this
    · have hd' : isDigitC c = false := by simpa using hd
      rw [if_neg hd]
      simp [List.takeWhile_cons, hd', List.dropWhile_cons]
      omega

theorem popInt_eq : popInt = popC .int := rfl

theorem digits_case (msg : String) {c : Nat} (hd : isDigitC c = true) (t : List Nat) (s : FSpec)
    (g : Int → FSpec) (args : List VArg) :
    (do let (v, t') ← digitLoop msg ((c : Int) - 48) t; Except.ok (g v, t', args) :
        Py (FSpec × List Nat × List VArg)) =
      (if ((c :: t).takeWhile isDigitC).isEmpty then pure (s, c :: t, args)
       else do
        let v ← digitsSpec msg ((c :: t).takeWhile isDigitC)
        pure (g v, (c :: t).dropWhile isDigitC, args)) := by
  have hc := isDigit_range hd
  rw [ffDigitLoop_eq _ _ _ (by omega) (by rw [ffSsizeMax_val]; omega)]
  have e : stepD 0 c = (c : Int) - 48 := by unfold stepD; omega
  simp only [List.takeWhile_cons, hd, if_true, List.isEmpty_cons, Bool.false_eq_true, if_false,
    List.dropWhile_cons, digitsSpec, List.foldl_cons, e]
  by_cases hX : List.foldl stepD ((c : Int) - 48) (List.takeWhile isDigitC t) > ssizeMax
  · simp [hX, bind, Except.bind]
  · simp [hX, bind, Except.bind, pure, Except.pure]

theorem nondigit_case {c : Nat} (hd : isDigitC c = false) (t : List Nat) (s : FSpec)
    (args : List VArg) (k : Int → Py (FSpec × List Nat × List VArg)) :
    (Except.ok (s, c :: t, args) : Py (FSpec × List Nat × List VArg)) =
      (if ((c :: t).takeWhile isDigitC).isEmpty then pure (s, c :: t, args)
       else (digitsSpec "" ((c :: t).takeWhile isDigitC)) >>= k) := by
  simp [List.takeWhile_cons, hd, pure, Except.pure]

theorem ffParseWidth_eq (s : FSpec) (f : List Nat) (args : List VArg) :
    ffParseWidth s f args = widthSpec s f args := by
  unfold widthSpec
  rcases f with _ | ⟨c, t⟩
  · rfl
  · by_cases h42 : c = 42
    · subst h42
      simp only [ffParseWidth, popInt_eq, List.head?_cons, if_true, List.tail_cons]
      cases popC .int args with
      | error e => rfl
      | ok r =>
        obtain ⟨v, a⟩ := r
        by_cases hv : v < 0
        · simp [hv, bind, Except.bind, pure, Except.pure]
          omega
        · simp [hv, bind, Except.bind, pure, Except.pure]
          omega
    · have hh : ¬ (c :: t).head? = some 42 := by simp [h42]
      rw [if_neg hh]
      by_cases hd : isDigitC c = true
      · simp only [ffParseWidth, h42, hd, if_true]
        exact digits_case _ hd t s (fun v => { s with width := v }) args
      · have hd' : isDigitC c = false := by simpa using hd
        simp [ffParseWidth, h42, hd', List.takeWhile_cons, pure, Except.pure]

theorem ffParsePrecision_eq (s : FSpec) (f : List Nat) (args : List VArg) :
    ffParsePrecision s f args = precSpec s f args := by
  unfold precSpec
  rcases f with _ | ⟨c, t⟩
  · rfl
  · by_cases h46 : c = 46
    · subst h46
      simp only [List.head?_cons, if_true, List.tail_cons]
      rcases t with _ | ⟨d, u⟩
      · simp [ffParsePrecision, pure, Except.pure]
      · by_cases h42 : d = 42
        · subst h42
          simp only [ffParsePrecision, popInt_eq, List.head?_cons, if_true, List.tail_cons]
          rfl
        · simp only [List.head?_cons, Option.some.injEq, h42, ↓reduceIte]
          by_cases hd : isDigitC d = true
          · simp only [ffParsePrecision, h42, hd, if_true]
            exact digits_case _ hd u s (fun v => { s with precision := v }) args
          · have hd' : isDigitC d = false := by simpa using hd
            simp [ffParsePrecision, h42, hd', List.takeWhile_cons, pure, Except.pure]
    · have hh : ¬ (c :: t).head? = some 46 := by simp [h46]
      rw [if_neg hh]
      simp [ffParsePrecision, h46, pure, Except.pure]

theorem parseSpec_eq (f0 : List Nat) (args : List VArg) : parseSpec f0 args = specParse f0 args := by
  unfold parseSpec specParse
  rw [ffParseFlags_eq]
  simp only [Bool.false_or]
  rw [ffParseWidth_eq]
  cases widthSpec _ (f0.dropWhile isFlagC) args with
  | error e => rfl
  | ok r =>
    obtain ⟨s1, f2, a1⟩ := r
    simp only [bind, Except.bind]
    rw [ffParsePrecision_eq]
    rfl

theorem ffBad_eq (s : FSpec) (c : Nat) : ffBad s c = !allowedSpec s c := by
  unfold ffBad allowedSpec isIntConv
  by_cases h1 : c = 100 ∨ c = 105 ∨ c = 111 ∨ c = 117 ∨ c = 120 ∨ c = 88
  · simp [h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : c = 99 ∨ c = 112
    · rw [if_pos h2, if_pos h2]
      by_cases a1 : s.sizemod = 0 <;> by_cases a2 : 0 ≤ s.width <;> by_cases a3 : 0 ≤ s.precision
      all_goals
        first
        | (have b2 : ¬ s.width < 0 := by omega
           first
           | (have b3 : ¬ s.precision < 0 := by omega
              simp [a1, a2, a3, b2, b3])
           | (have b3 : s.precision < 0 := by omega
              simp [a1, a2, a3, b2, b3]))
        | (have b2 : s.width < 0 := by omega
           first
           | (have b3 : ¬ s.precision < 0 := by omega
              simp [a1, a2, a3, b2, b3])
           | (have b3 : s.precision < 0 := by omega
              simp [a1, a2, a3, b2, b3]))
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : c = 115 ∨ c = 86
      · rw [if_pos h3, if_pos h3]
        by_cases a : s.sizemod = 0 <;> by_cases b : s.sizemod = 1 <;> simp [a, b, F_LONG]
      · rw [if_neg h3, if_neg h3]
        by_cases a : s.sizemod = 0 <;> simp [a]

/-! ## The integer layout -/

theorem sprintInt_eq {c : Nat} (hc : isIntConv c) (sm : Nat) (v : Int) :
    sprintInt c sm v =
      (if (sprintSpec c sm v).1 then [45] else []) ++ (sprintSpec c sm v).2 := by
  unfold sprintInt sprintSpec isIntConv at *
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem sprintSpec_digits (c sm : Nat) (v : Int) :
    (∀ x ∈ (sprintSpec c sm v).2, 48 ≤ x) ∧ (sprintSpec c sm v).2 ≠ [] := by
  have g1 : ∀ b n, (∀ x ∈ digitsOf b n, 48 ≤ x) ∧ digitsOf b n ≠ [] :=
    fun b n => ⟨digitsOf_ge b n, (digitsOf_spec b n).1⟩
  have g2 : ∀ n, (∀ x ∈ (digitsOf 16 n).map (fun c => if 97 ≤ c ∧ c ≤ 102 then c - 32 else c), 48 ≤ x) ∧
      (digitsOf 16 n).map (fun c => if 97 ≤ c ∧ c ≤ 102 then c - 32 else c) ≠ [] := by
    intro n
    refine ⟨?_, by simpa using (digitsOf_spec 16 n).1⟩
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := digitsOf_ge 16 n y hy
    split <;> omega
  unfold sprintSpec
  dsimp only
  split
  · exact g1 _ _
  · split
    · exact g1 _ _
    · split
      · exact g1 _ _
      · split
        · exact g1 _ _
        · exact g2 _

theorem shape_zero (sign ds : Str) (x : Nat) :
    sign ++ List.replicate x 48 ++ ds = nf sign ds 0 x 0 := by simp [nf]

theorem shape_left (sign ds : Str) (x y : Nat) :
    sign ++ List.replicate y 48 ++ ds ++ List.replicate x 32 = nf sign ds 0 y x := by simp [nf]

theorem shape_right (sign ds : Str) (x y : Nat) :
    List.replicate x 32 ++ sign ++ List.replicate y 48 ++ ds = nf sign ds x y 0 := by simp [nf]

theorem intLayout_eq {c : Nat} (hc : isIntConv c) (sm : Nat) (v : Int) (width prec : Int) (z l : Bool) :
    intLayout (sprintInt c sm v) width prec z l =
      intSpec (sprintSpec c sm v).1 (sprintSpec c sm v).2 width prec z l := by
  rw [sprintInt_eq hc]
  obtain ⟨hd, hne⟩ := sprintSpec_digits c sm v
  rw [intLayout_nf hd hne]
  generalize (sprintSpec c sm v).1 = sg
  unfold intSpec
  dsimp only
  cases z <;> cases l <;>
    simp only [Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] <;>
    (first | rw [shape_left] | rw [shape_right] | rw [shape_zero]) <;>
    apply nf_congr <;>
    cases sg <;> (try simp only [↓reduceIte, Bool.false_eq_true]) <;> omega

theorem pointerText_eq (v : Nat) : pointerText v = ptrSpec v := by
  unfold pointerText ptrSpec
  by_cases h : v = 0
  · subst h
    decide
  · simp [h, lit]


/-! ## The conversions -/

theorem writesA_err {β : Type} (w : UWriter) (e : PyExc) :
    WritesA (β := β) w (.error e) (.error e) := rfl

theorem writesA_lift {w : UWriter} {r : Py UWriter} {x : Py Str} (h : Writes w r x) {β : Type} (t : β) :
    WritesA w (do return (← r, t)) (x.map (·, t)) := by
  cases r with
  | ok w' =>
    cases x with
    | ok u => exact ⟨h.1, h.2, rfl⟩
    | error e => exact absurd h id
  | error e =>
    cases x with
    | ok u => exact absurd h id
    | error e' => exact h

theorem writesA_bind {w : UWriter} (hI : WInv w) (x : Py Str) {β : Type} (t : β) (wd pr : Int) (lj : Bool) :
    WritesA w (do let text ← x; return (← fmtWriteStr w text wd pr lj, t))
      (do let text ← x; (writeStrSpec text wd pr lj).map (·, t)) := by
  cases x with
  | error e => rfl
  | ok v => exact writesA_lift (writeStrExact_proven w v wd pr lj hI) t

theorem switch_writes {w : UWriter} (hI : WInv w) (p : List Nat) (s : FSpec) (c : Nat)
    (args : List VArg) : WritesA w (fromFormatSwitch w p s c args) (convSpec p s c args) := by
  have hc := hI.capValue
  unfold fromFormatSwitch convSpec
  by_cases h1 : c = 99
  · simp only [if_pos h1, popInt_eq]
    cases popC .int args with
    | error e => exact writesA_err _ _
    | ok r =>
      obtain ⟨v, t⟩ := r
      dsimp only
      split
      · exact writesA_err _ _
      · exact ⟨rfl, by rw [write_char_eq hc]; exact hI.expect _, rfl⟩
  rw [if_neg h1, if_neg h1]
  by_cases h2 : isIntConv c
  · rw [if_pos (show c = 100 ∨ c = 105 ∨ c = 111 ∨ c = 117 ∨ c = 120 ∨ c = 88 from h2), if_pos h2]
    cases popC (intTy c s.sizemod) args with
    | error e => exact writesA_err _ _
    | ok r =>
      obtain ⟨v, t⟩ := r
      refine ⟨?_, ?_, rfl⟩
      · rw [writeAscii_text, intLayout_eq h2]
      · rw [writeAscii_eq hc (intLayout_ascii (sprintInt_ascii _ _ _) _ _ _ _)]
        exact hI.expect _
  rw [if_neg (show ¬(c = 100 ∨ c = 105 ∨ c = 111 ∨ c = 117 ∨ c = 120 ∨ c = 88) from h2), if_neg h2]
  by_cases h3 : c = 112
  · rw [if_pos h3, if_pos h3]
    rcases args with _ | ⟨a, t⟩
    · exact writesA_err _ _
    · cases a
      case ptr v =>
        refine ⟨?_, ?_, rfl⟩
        · rw [writeAscii_text, pointerText_eq]
        · rw [writeAscii_eq hc (pointerText_ascii _)]
          exact hI.expect _
      all_goals exact writesA_err _ _
  rw [if_neg h3, if_neg h3]
  by_cases h4 : c = 115
  · rw [if_pos h4, if_pos h4]
    split
    · rcases args with _ | ⟨a, t⟩
      · exact writesA_err _ _
      · cases a
        case wstr x => exact writesA_lift (writeWcstrExact_proven w x _ _ _ hI) t
        all_goals exact writesA_err _ _
    · rcases args with _ | ⟨a, t⟩
      · exact writesA_err _ _
      · cases a
        case cstr b => exact writesA_lift (writeUtf8Exact_proven w b _ _ _ hI) t
        all_goals exact writesA_err _ _
  rw [if_neg h4, if_neg h4]
  by_cases h5 : c = 85
  · rw [if_pos h5, if_pos h5]
    rcases args with _ | ⟨a, t⟩
    · exact writesA_err _ _
    · cases a
      case obj o =>
        cases o
        case str x => exact writesA_lift (writeStrExact_proven w x _ _ _ hI) t
        all_goals exact writesA_err _ _
      all_goals exact writesA_err _ _
  rw [if_neg h5, if_neg h5]
  by_cases h6 : c = 86
  · rw [if_pos h6, if_pos h6]
    rcases args with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact writesA_err _ _
    · exact writesA_err _ _
    · cases a
      case obj o =>
        cases o
        case str x => exact writesA_lift (writeStrExact_proven w x _ _ _ hI) t
        all_goals exact writesA_err _ _
      case nullObj =>
        cases b
        case wstr x =>
          dsimp only
          split
          · exact writesA_lift (writeWcstrExact_proven w x _ _ _ hI) t
          · exact writesA_err _ _
        case cstr x =>
          dsimp only
          split
          · exact writesA_lift (writeUtf8Exact_proven w x _ _ _ hI) t
          · exact writesA_err _ _
        all_goals exact writesA_err _ _
      all_goals exact writesA_err _ _
  rw [if_neg h6, if_neg h6]
  by_cases h7 : c = 83 ∨ c = 82 ∨ c = 65
  · rw [if_pos h7, if_pos h7]
    rcases args with _ | ⟨a, t⟩
    · exact writesA_err _ _
    · cases a
      case obj o =>
        dsimp only
        by_cases e83 : c = 83
        · simp only [e83, ↓reduceIte]
          exact writesA_bind hI _ t _ _ _
        · by_cases e82 : c = 82
          · simp only [e82, ↓reduceIte]
            exact writesA_bind hI _ t _ _ _
          · simp only [e83, e82, ↓reduceIte]
            exact writesA_bind hI _ t _ _ _
      all_goals exact writesA_err _ _
  rw [if_neg h7, if_neg h7]
  by_cases h8 : c = 84
  · rw [if_pos h8, if_pos h8]
    rcases args with _ | ⟨a, t⟩
    · exact writesA_err _ _
    · cases a
      case obj o => exact writesA_lift (writeStrExact_proven w _ _ _ _ hI) t
      case inst n => exact writesA_bind hI _ t _ _ _
      case type n => exact writesA_lift (writeStrExact_proven w _ _ _ _ hI) t
      all_goals exact writesA_err _ _
  rw [if_neg h8, if_neg h8]
  by_cases h9 : c = 78
  · rw [if_pos h9, if_pos h9]
    rcases args with _ | ⟨a, t⟩
    · exact writesA_err _ _
    · cases a
      case type n => exact writesA_bind hI _ t _ _ _
      all_goals exact writesA_err _ _
  rw [if_neg h9, if_neg h9]
  exact writesA_err _ _

/-! ## `unicode_fromformat_arg` -/

/-- `unicode_fromformat_arg` (called at a `%`, unicodeobject.c:3140-3141) appends `argSpec`, for
every writer, format and typed argument list: the same text, the same rest of the format, the same
arguments left, the same exception. -/
def FromFormatArgExact : Prop :=
  ∀ (w : UWriter) (f0 : List Nat) (args : List VArg), WInv w →
    WritesA w (fromFormatArg w (37 :: f0) args) (argSpec f0 args)

theorem fromFormatArgExact_proven : FromFormatArgExact := by
  intro w f0 args hI
  have hc := hI.capValue
  simp only [fromFormatArg, argSpec]
  split
  · exact ⟨rfl, by rw [write_char_eq hc]; exact hI.expect _, rfl⟩
  · rw [parseSpec_eq]
    cases specParse f0 args with
    | error e => exact writesA_err _ _
    | ok r =>
      obtain ⟨s, f, a⟩ := r
      simp only [bind, Except.bind, fromFormatConv, ffBad_eq]
      cases allowedSpec s (ffChar f) with
      | false => exact writesA_err _ _
      | true =>
        have hsw := switch_writes hI (37 :: f0) s (ffChar f) a
        simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
        revert hsw
        cases fromFormatSwitch w (37 :: f0) s (ffChar f) a with
        | error e =>
          cases convSpec (37 :: f0) s (ffChar f) a with
          | error e' => intro h; exact h
          | ok _ => intro h; exact absurd h id
        | ok r1 =>
          obtain ⟨w', a1⟩ := r1
          cases convSpec (37 :: f0) s (ffChar f) a with
          | error e' => intro h; exact absurd h id
          | ok r2 =>
            obtain ⟨t, a2⟩ := r2
            intro h
            exact ⟨h.1, h.2.1, by rw [h.2.2]⟩

theorem writesA_unique {β : Type} {w : UWriter} {r : Py (UWriter × β)} {x y : Py (Str × β)}
    (h : WritesA w r x) (h' : WritesA w r y) : x = y := by
  rcases r with e | ⟨w', b⟩
  · rcases x with e1 | ⟨t1, b1⟩ <;> rcases y with e2 | ⟨t2, b2⟩
    · simp only [WritesA] at h h'; rw [← h, ← h']
    all_goals first | exact absurd h id | exact absurd h' id
  · rcases x with e1 | ⟨t1, b1⟩ <;> rcases y with e2 | ⟨t2, b2⟩
    · exact absurd h id
    · exact absurd h id
    · exact absurd h' id
    · obtain ⟨h1, -, h3⟩ := h
      obtain ⟨h1', -, h3'⟩ := h'
      have := h1.symm.trans h1'
      rw [List.append_cancel_left this, ← h3, ← h3']

def ArgBy (spec : List Nat → List VArg → Py (Str × List Nat × List VArg)) : Prop :=
  ∀ (w : UWriter) (f0 : List Nat) (args : List VArg), WInv w →
    WritesA w (fromFormatArg w (37 :: f0) args) (spec f0 args)

/-- The text and the rest of the format, to compare results. -/
def argOut (r : Py (Str × List Nat × List VArg)) : Py (Str × List Nat) := r.map fun x => (x.1, x.2.1)

theorem argBy_out {spec : List Nat → List VArg → Py (Str × List Nat × List VArg)} (h : ArgBy spec)
    (f0 : List Nat) (args : List VArg) : argOut (spec f0 args) = argOut (argSpec f0 args) :=
  congrArg argOut (writesA_unique (h {} f0 args winv_empty)
    (fromFormatArgExact_proven {} f0 args winv_empty))

/-- The flags with every `0` taken out. -/
def zeroless (f0 : List Nat) : List Nat := (f0.takeWhile isFlagC).filter (· != 48) ++ f0.dropWhile isFlagC

/-- Wrong: C's rule, the `0` flag ignored when a precision is given. Witness `%05.3d` of 7,
`'00007'` on 3.15.2. -/
def waZeroPrec (f0 : List Nat) (args : List VArg) : Py (Str × List Nat × List VArg) :=
  if 46 ∈ f0.dropWhile isFlagC then argSpec (zeroless f0) args else argSpec f0 args
/-- Wrong: before 3.12, an unknown conversion copied the rest of the format. Witness `%y`,
`SystemError` on 3.15.2. -/
def waUnknownLiteral (f0 : List Nat) (args : List VArg) : Py (Str × List Nat × List VArg) :=
  match argSpec f0 args with
  | .error (.named "SystemError" _) => .ok (37 :: f0, [], args)
  | r => r
/-- Wrong: `+` taken as a flag (and ignored). Witness `%+d` of 1, `SystemError` on 3.15.2. -/
def waPlusFlag (f0 : List Nat) (args : List VArg) : Py (Str × List Nat × List VArg) :=
  if f0.head? = some 43 then argSpec f0.tail args else argSpec f0 args
/-- Wrong: C's rule, a negative `*` precision taken as omitted. Witness `%.*s` of -1 and `'abc'`,
`''` on 3.15.2. -/
def waNegStarOmitted (f0 : List Nat) (args : List VArg) : Py (Str × List Nat × List VArg) :=
  match f0, args with
  | 46 :: 42 :: t, .int .int v :: rest => if v < 0 then argSpec t rest else argSpec f0 args
  | _, _ => argSpec f0 args
/-- Wrong: more than 19 digits of precision rejected, as if they could not fit. Witness
`%.00000000000000000000001d` of 5, `'5'` on 3.15.2. -/
def waDigits19 (f0 : List Nat) (args : List VArg) : Py (Str × List Nat × List VArg) :=
  match f0 with
  | 46 :: t => if (t.takeWhile isDigitC).length > 19 then .error (.valueError "precision too big")
    else argSpec f0 args
  | _ => argSpec f0 args

theorem fromFormatArg_rejects : ¬ArgBy waZeroPrec ∧ ¬ArgBy waUnknownLiteral ∧ ¬ArgBy waPlusFlag ∧
    ¬ArgBy waNegStarOmitted ∧ ¬ArgBy waDigits19 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (argBy_out h [48, 53, 46, 51, 100] [.int .int 7]) (by decide +kernel)
  · exact absurd (argBy_out h [121] []) (by decide +kernel)
  · exact absurd (argBy_out h [43, 100] [.int .int 1]) (by decide +kernel)
  · exact absurd (argBy_out h [46, 42, 115] [.int .int (-1), .cstr [97, 98, 99]]) (by decide +kernel)
  · exact absurd (argBy_out h (46 :: List.replicate 22 48 ++ [49, 100]) [.int .int 5]) (by decide +kernel)

end PyLean.UnicodeObj
