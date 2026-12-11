import PyLean.Decimal.Format
import PyLean.Decimal.Ops

/-!
What `_pydecimal.Decimal.__format__` returns (Lib/_pydecimal.py:3825-3909) and its helpers
`_parse_format_specifier` (:6261-6342), `_format_align` (:6344-6369), `_group_lengths`
(:6371-6392), `_insert_thousands_sep` (:6394-6429), `_format_sign` (:6431-6439) and
`_format_number` (:6441-6481), plus `Decimal._round` (:2710-2731).

Every Python `str` here is a list of code points (`List Nat`), so a lone surrogate (a fill
character may be one) is representable.

Scope, stated:
* `_localeconv` is a `Lconv`: the dict `locale.localeconv()` returns, or the one passed to
  `__format__`, with `str` values for `thousands_sep` and `decimal_point` and a list of `int`
  for `grouping`. A passed dict missing a key (`KeyError`) or holding other types is out of
  scope. It is read only for type `n` (:6327-6335).
* `_locale.CHAR_MAX` is C's `CHAR_MAX`: 127 where `char` is signed (x86-64, the build pod),
  255 on aarch64 Linux. `charMax` is a parameter of `groupLengths`.
* The context is the two attributes `__format__` reads: `capitals` (only for a finite value and
  no type) and `rounding`; `context=None` means `getcontext()`, whose attributes these are.
* Memory exhaustion (`'0' * n` for an exponent near `10**18`) is not modelled.
-/

namespace PyLean.Decimal

open PyLean

/-- `localeconv()`'s three entries that `_parse_format_specifier` reads (:6332-6334). -/
structure Lconv where
  thousandsSep : List Nat
  grouping : List Int
  decimalPoint : List Nat
  deriving Repr, DecidableEq

/-- The groups of a successful match of `_parse_format_specifier_regex` (:6231-6249): each
named group's text, `none` when it did not participate. -/
structure SpecMatch where
  fill : Option Nat
  align : Option Nat
  sign : Option Nat
  noNeg0 : Bool
  alt : Bool
  zeropad : Bool
  width : Option (List Nat)
  thousands : Option Nat
  prec : Option (List Nat)
  fracSep : Option Nat
  type : Option Nat
  deriving Repr, DecidableEq

def isSignCp (c : Nat) : Bool := c == cp '-' || c == cp '+' || c == cp ' '
def isSepCp (c : Nat) : Bool := c == cp ',' || c == cp '_'
def isTypeCp (c : Nat) : Bool := "eEfFgGn%".toList.any (fun t => cp t == c)

/-- An optional single-character group: `(?P<g>[class])?`. -/
def optCp (p : Nat → Bool) : List Nat → Option Nat × List Nat
  | c :: r => if p c then (some c, r) else (none, c :: r)
  | [] => (none, [])

/-- `(?:(?P<fill>.)?(?P<align>[<>=^]))?` (:6232-6235, `.` matches any character under
`re.DOTALL`). -/
def matchFillAlign : List Nat → (Option Nat × Option Nat) × List Nat
  | f :: a :: r =>
    if isAlignCp a then ((some f, some a), r)
    else if isAlignCp f then ((none, some f), a :: r) else ((none, none), f :: a :: r)
  | [a] => if isAlignCp a then ((none, some a), []) else ((none, none), [a])
  | [] => ((none, none), [])

/-- `(?P<g>\d+)?`: the run of `Nd` characters, `none` when empty. -/
def matchDigits (s : List Nat) : Option (List Nat) × List Nat :=
  let ds := s.takeWhile isDigitCp
  (if ds = [] then none else some ds, s.dropWhile isDigitCp)

/-- `(?:\.(?=[\d,_])(?P<precision>\d+)?(?P<frac_separators>[,_])?)?` (:6242-6246). -/
def matchPrec : List Nat → (Option (List Nat) × Option Nat) × List Nat
  | d :: c :: r =>
    if d == cp '.' && (isDigitCp c || isSepCp c) then
      let (p, r') := matchDigits (c :: r)
      let (fs, r'') := optCp isSepCp r'
      ((p, fs), r'')
    else ((none, none), d :: c :: r)
  | s => ((none, none), s)

/-- `_parse_format_specifier_regex.match(spec)` (:6231-6249). Each piece is matched greedily;
no backtracking is needed because no piece can begin with a character that the piece before
it could have consumed (see `matchSpec_render`). -/
def matchSpec (s : List Nat) : Option SpecMatch :=
  let ((fill, align), s) := matchFillAlign s
  let (sign, s) := optCp isSignCp s
  let (z, s) := optCp (· == cp 'z') s
  let (alt, s) := optCp (· == cp '#') s
  let (zp, s) := optCp (· == cp '0') s
  let (width, s) := matchDigits s
  let (th, s) := optCp isSepCp s
  let ((prec, fsep), s) := matchPrec s
  let (ty, s) := optCp isTypeCp s
  if s = [] then
    some ⟨fill, align, sign, z.isSome, alt.isSome, zp.isSome, width, th, prec, fsep, ty⟩
  else none

/-- `int(s)` for a run of `Nd` characters: the value. -/
def cpDigitsValue (ds : List Nat) : Nat :=
  ds.foldl (fun acc c => acc * 10 + (match ndZeros.find? (fun z => z ≤ c ∧ c ≤ z + 9) with
    | some z => c - z | none => 0)) 0

/-- A `str` as a Lean `String`. -/
def cpsString (s : List Nat) : String := String.ofList (s.map Char.ofNat)

/-- `msg + format_spec`. A Lean `String` cannot hold a lone surrogate, so a spec containing
one gives the message unrendered (`~`). -/
def specMsg (pre : String) (s : List Nat) : String :=
  if s.any isSurrogate then "~" ++ pre else pre ++ cpsString s

/-- The dict `_parse_format_specifier` returns (:6283-6342), `alt` read for truth. -/
structure FSpec where
  fill : Nat
  align : Nat
  sign : Nat
  noNeg0 : Bool
  alt : Bool
  zeropad : Bool
  minimumwidth : Nat
  thousandsSep : List Nat
  grouping : List Int
  decimalPoint : List Nat
  precision : Option Nat
  fracSep : List Nat
  type : Option Nat
  deriving Repr, DecidableEq

def invalidSpecMsg := "Invalid format specifier: "
def fillConflictMsg := "Fill character conflicts with '0' in format specifier: "
def alignConflictMsg := "Alignment conflicts with '0' in format specifier: "
def nSepConflictMsg := "Explicit thousands separator conflicts with 'n' type in format specifier: "

/-- `_parse_format_specifier(format_spec, _localeconv)`, :6261-6342. -/
def parseSpec (spec : List Nat) (lc : Lconv) : Py FSpec := do
  -- :6279-6281
  let some m := matchSpec spec | throw (.valueError (specMsg invalidSpecMsg spec))
  -- :6292-6299
  if m.zeropad then
    if m.fill.isSome then throw (.valueError (specMsg fillConflictMsg spec))
    if m.align.isSome then throw (.valueError (specMsg alignConflictMsg spec))
  -- :6300-6308
  let fill := m.fill.getD (cp ' ')
  let align := m.align.getD (cp '>')
  let sign := m.sign.getD (cp '-')
  -- :6310-6312, `int()` applying the 4300-digit limit
  let wd := m.width.getD [cp '0']
  intLimit wd.length
  let width := cpDigitsValue wd
  let prec ← match m.prec with
    | none => pure none
    | some ds => do intLimit ds.length; pure (some (cpDigitsValue ds))
  -- :6316-6318
  let prec := if prec = some 0 ∧ (m.type = none ∨ m.type = some (cp 'g') ∨
      m.type = some (cp 'G') ∨ m.type = some (cp 'n')) then some 1 else prec
  let fsep := match m.fracSep with | some c => [c] | none => []
  -- :6322-6337
  if m.type = some (cp 'n') then
    if m.thousands.isSome then throw (.valueError (specMsg nSepConflictMsg spec))
    return ⟨fill, align, sign, m.noNeg0, m.alt, m.zeropad, width, lc.thousandsSep, lc.grouping,
      lc.decimalPoint, prec, fsep, some (cp 'g')⟩
  else
    let th := match m.thousands with | some c => [c] | none => []
    return ⟨fill, align, sign, m.noNeg0, m.alt, m.zeropad, width, th, [3, 0], [cp '.'], prec,
      fsep, m.type⟩

/-- `_format_align(sign, body, spec)`, :6344-6369. `fill*(n)` is empty for `n ≤ 0`, which
truncated subtraction gives. -/
def formatAlign (sign body : List Nat) (spec : FSpec) : Py (List Nat) :=
  let padding := List.replicate (spec.minimumwidth - sign.length - body.length) spec.fill
  if spec.align = cp '<' then .ok (sign ++ body ++ padding)
  else if spec.align = cp '>' then .ok (padding ++ sign ++ body)
  else if spec.align = cp '=' then .ok (sign ++ padding ++ body)
  else if spec.align = cp '^' then
    let half := padding.length / 2
    .ok (padding.take half ++ sign ++ body ++ padding.drop half)
  else .error (.valueError "Unrecognised alignment field")

/-- The iterable `_group_lengths` returns: the listed lengths, then (for the `[..., 0]` form)
the repeated one. -/
structure GroupIter where
  pre : List Int
  rep : Option Int
  deriving Repr, DecidableEq

/-- `_group_lengths(grouping)`, :6371-6392, with `_locale.CHAR_MAX = charMax`. -/
def groupLengths (charMax : Int) (g : List Int) : Py GroupIter :=
  if g = [] then .ok ⟨[], none⟩
  else if g.getLast? = some 0 ∧ g.length ≥ 2 then .ok ⟨g.dropLast, g[g.length - 2]?⟩
  else if g.getLast? = some charMax then .ok ⟨g.dropLast, none⟩
  else .error (.valueError "unrecognised format for grouping")

/-- The next element of the iterable and what is left of it. -/
def GroupIter.next : GroupIter → Option (Int × GroupIter)
  | ⟨l :: r, rep⟩ => some (l, ⟨r, rep⟩)
  | ⟨[], some l⟩ => some (l, ⟨[], some l⟩)
  | ⟨[], none⟩ => none

def zeroCp : Nat := cp '0'

/-- `'0'*(l - len(digits)) + digits[-l:]` for `l ≥ 1`. -/
def padGroup (digits : List Nat) (l : Nat) : List Nat :=
  List.replicate (l - digits.length) zeroCp ++ digits.drop (digits.length - l)

/-- The `for ... else` loop of `_insert_thousands_sep`, :6416-6428; `groups` in append order. -/
def itsLoop (sep : List Nat) : Nat → GroupIter → List Nat → Int → List (List Nat) →
    Py (List (List Nat))
  | 0, _, _, _, _ => .error .modelFuel
  | fuel + 1, it, digits, mw, groups =>
    match it.next with
    | none =>
      -- else clause, :6426-6428
      let l := max (max (digits.length : Int) mw) 1
      .ok (groups ++ [padGroup digits l.toNat])
    | some (l, it') =>
      if l ≤ 0 then .error (.valueError "group length should be positive")
      else
        let l := min (max (max (digits.length : Int) mw) 1) l
        let groups := groups ++ [padGroup digits l.toNat]
        let digits := digits.take (digits.length - l.toNat)
        let mw := mw - l
        if digits = [] ∧ mw ≤ 0 then .ok groups
        else itsLoop sep fuel it' digits (mw - sep.length) groups

/-- Fuel for `itsLoop`: every pass that does not stop shortens `digits` or lowers a positive
`min_width` (`itsLoop_fuel_ok`). -/
def itsFuel (digits : List Nat) (mw : Int) : Nat := digits.length + mw.toNat + 1

/-- `_insert_thousands_sep(digits, spec, min_width)`, :6394-6429. -/
def insertThousandsSep (charMax : Int) (digits : List Nat) (spec : FSpec) (mw : Int) :
    Py (List Nat) := do
  let it ← groupLengths charMax spec.grouping
  let groups ← itsLoop spec.thousandsSep (itsFuel digits mw) it digits mw []
  return spec.thousandsSep.intercalate groups.reverse

/-- `_format_sign(is_negative, spec)`, :6431-6439. -/
def formatSign (neg : Bool) (spec : FSpec) : List Nat :=
  if neg then [cp '-']
  else if spec.sign = cp ' ' ∨ spec.sign = cp '+' then [spec.sign]
  else []

/-- `t in 'chars'` for a type that is a one-character `str` or `None`: `None` raises. -/
def typeIn (t : Option Nat) (chars : String) : Py Bool :=
  match t with
  | some c => .ok (chars.toList.any (fun x => cp x == c))
  | none => .error (.typeError "'in <string>' requires string as left operand, not NoneType")

/-- `frac_sep.join(fracpart[pos:pos + 3] for pos in range(0, len(fracpart), 3))`. -/
def chunks3 : List Nat → List (List Nat)
  | a :: b :: c :: d :: r => [a, b, c] :: chunks3 (d :: r)
  | s => if s = [] then [] else [s]

/-- `"{0}{1:+}".format(echar, exp)`: `str()` of the int under the 4300-digit limit. -/
def fmtExp (echar : Nat) (exp : Int) : Py (List Nat) := do
  strLimit exp.natAbs
  return echar :: (fmtSigned exp).map Char.toNat

/-- `exp != 0 or spec['type'] in 'eE'` (:6469): `or` short-circuits, so the `in` (which raises
for a type of None) runs only when `exp == 0`. -/
def expOrE (exp : Int) (t : Option Nat) : Py Bool :=
  if exp ≠ 0 then .ok true else typeIn t "eE"

/-- `_format_number(is_negative, intpart, fracpart, exp, spec)`, :6441-6481. -/
def formatNumber (charMax : Int) (neg : Bool) (intpart fracpart : List Nat) (exp : Int)
    (spec : FSpec) : Py (List Nat) := do
  let sign := formatSign neg spec
  let fracpart := if fracpart ≠ [] ∧ spec.fracSep ≠ [] then
      spec.fracSep.intercalate (chunks3 fracpart) else fracpart
  let fracpart := if fracpart ≠ [] ∨ spec.alt then spec.decimalPoint ++ fracpart else fracpart
  let hasExp ← expOrE exp spec.type
  let fracpart ← if hasExp then do
      let echar ← match spec.type with
        | some t =>
          if t = cp 'E' ∨ t = cp 'G' then pure (cp 'E')
          else if t = cp 'e' ∨ t = cp 'g' then pure (cp 'e')
          else throw (.keyError (cpsString [cp '\'', t, cp '\'']))
        | none => throw (.keyError "None")
      pure (fracpart ++ (← fmtExp echar exp))
    else pure fracpart
  let fracpart := if spec.type = some (cp '%') then fracpart ++ [cp '%'] else fracpart
  let mw : Int := if spec.zeropad then
      (spec.minimumwidth : Int) - fracpart.length - sign.length else 0
  let intpart ← insertThousandsSep charMax intpart spec mw
  formatAlign sign (intpart ++ fracpart) spec

/-- `Decimal._round(places, rounding)`, :2710-2731. -/
def roundSig (d : Dec) (places : Int) (m : Rounding) : Py Dec :=
  if places ≤ 0 then .error (.valueError "argument should be at least 1 in _round")
  else match d with
    | .fin _ co _ =>
      if co = 0 then .ok d
      else do
        let ans ← rescale d (d.adjusted + 1 - places) m
        if ans.adjusted ≠ d.adjusted then rescale ans (ans.adjusted + 1 - places) m
        else return ans
    | _ => .ok d

def decCoeff : Dec → Nat
  | .fin _ c _ => c
  | _ => 0

def decExp : Dec → Int
  | .fin _ _ e => e
  | _ => 0

/-- `self._int`: the digits of the coefficient, as code points. -/
def intDigits (c : Nat) : List Nat := (Nat.toDigits 10 c).map Char.toNat

/-- The digit split of :3888-3900: `(intpart, fracpart)`. -/
def splitDigits (ds : List Nat) (dotplace : Int) : List Nat × List Nat :=
  if dotplace < 0 then ([zeroCp], List.replicate (-dotplace).toNat zeroCp ++ ds)
  else if dotplace > ds.length then (ds ++ List.replicate (dotplace - ds.length).toNat zeroCp, [])
  else
    let ip := ds.take dotplace.toNat
    (if ip = [] then [zeroCp] else ip, ds.drop dotplace.toNat)

/-- `Decimal.__format__(specifier, context, _localeconv)`, :3825-3909, for the context's
`capitals` and `rounding`. -/
def pyFormatOut (charMax : Int) (d : Dec) (specifier : List Nat) (caps : Bool) (rnd : Rounding)
    (lc : Lconv) : Py (List Nat) := do
  let spec ← parseSpec specifier lc
  match d with
  | .fin neg co e =>
    -- :3852-3854
    let ty := spec.type.getD (if caps then cp 'G' else cp 'g')
    let spec := { spec with type := some ty }
    -- :3857-3858
    let self : Dec := if ty = cp '%' then .fin neg co (e + 2) else .fin neg co e
    -- :3861-3869
    let precision := spec.precision
    let self ← match precision with
      | none => pure self
      | some p =>
        if ty = cp 'e' ∨ ty = cp 'E' then roundSig self (p + 1) rnd
        else if ty = cp 'f' ∨ ty = cp 'F' ∨ ty = cp '%' then rescale self (-p) rnd
        else if (ty = cp 'g' ∨ ty = cp 'G') ∧ numDigits co > p then roundSig self p rnd
        else pure self
    -- :3872-3873
    let fF := ty = cp 'f' ∨ ty = cp 'F' ∨ ty = cp '%'
    let self ← if isZero self ∧ decExp self > 0 ∧ fF then rescale self 0 rnd else pure self
    -- :3874-3877
    let adjSign := if isZero self ∧ spec.noNeg0 ∧ self.neg then false else self.neg
    -- :3880-3893
    let ds := intDigits (decCoeff self)
    let leftdigits : Int := decExp self + ds.length
    let dotplace ← if ty = cp 'e' ∨ ty = cp 'E' then
        pure (if isZero self ∧ precision.isSome then 1 - (precision.getD 0 : Int) else 1)
      else if fF then pure leftdigits
      else if ty = cp 'g' ∨ ty = cp 'G' then
        pure (if decExp self ≤ 0 ∧ leftdigits > -6 then leftdigits else 1)
      else throw (.named "UnboundLocalError" "~")
    let (intpart, fracpart) := splitDigits ds dotplace
    formatNumber charMax adjSign intpart fracpart (leftdigits - dotplace) spec
  | _ =>
    -- :3845-3850
    let sign := formatSign d.neg spec
    let body := (toSci (copyAbs d)).map Char.toNat
    let body := if spec.type = some (cp '%') then body ++ [cp '%'] else body
    formatAlign sign body spec

end PyLean.Decimal
