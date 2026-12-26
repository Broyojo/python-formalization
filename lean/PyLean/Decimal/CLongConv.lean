import PyLean.Decimal.CNewProps
import PyLean.Decimal.Props
import PyLean.Decimal.RatioExact
import PyLean.Decimal.CRich

/-!
Conversions between `int` and the C `Decimal` (Modules/_decimal/_decimal.c, CPython 3.15.2):
`dec_from_long` (:2488-2529), `dec_as_long` (:3894-3976), `__trunc__` (:5994-6002), `__floor__`
(:5808-5816), `__ceil__` (:5737-5745), `__round__` (:4254-4295) and `as_integer_ratio` (:3991-4090).

The two routes of each conversion are kept apart: one machine word (`int64_t`), or the int's own array
of 30-bit digits with the sign beside it (`PyLongLayout` of a 64-bit build).

libmpdec is taken as a specification here, not mirrored: `mpd_qimport_u32` gives the number its digits
denote and then `mpd_qfinalize`; `mpd_qexport_u32` gives the base-2**30 digits of an integral decimal;
`mpd_qround_to_int` drops the fraction by the context's rounding mode and reports no condition
(libmpdec/mpdecimal.c:7300-7350); `mpd_qfinalize` and `mpd_qquantize` are parameters. Outside the model:
memory (`MPD_Malloc_error`, `PyErr_NoMemory`; an exponent near `MAX_EMAX` asks for more than exists) and
`mpd_qimport_u32`'s refusal of an array too long for `mpd_ssize_t`.
-/

namespace PyLean.Decimal

open PyLean

/-! ## Python ints as digit arrays -/

/-- `ob_digit` of an int of magnitude `n`: base 2**30, least significant first (`digits_order == -1`). -/
def longLimbs (n : Nat) : List Nat :=
  if h : n < 2 ^ 30 then [n] else n % 2 ^ 30 :: longLimbs (n / 2 ^ 30)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- The number a digit array denotes. -/
def limbsValue : List Nat → Nat
  | [] => 0
  | d :: ds => d + 2 ^ 30 * limbsValue ds

theorem limbsValue_longLimbs (n : Nat) : limbsValue (longLimbs n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold longLimbs
    split
    · simp [limbsValue]
    · rename_i h
      simp only [limbsValue]
      rw [ih _ (Nat.div_lt_self (by omega) (by decide))]
      omega

theorem longLimbs_lt (n : Nat) : ∀ d ∈ longLimbs n, d < 2 ^ 30 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold longLimbs
    split
    · rename_i h; simpa using h
    · rename_i h
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.mod_lt _ (by decide)
      · exact ih _ (Nat.div_lt_self (by omega) (by decide)) d hd

/-- `PyLongExport`: `value` when `digits` is `NULL`, else `(negative, digits)`. -/
structure LongExport where
  value : Int
  digits : Option (Bool × List Nat)

/-- `PyLong_Export` of an int, Objects/longobject.c:6883-6922: `PyLong_AsLongAndOverflow`, and the digit
array only when that overflows. -/
def pyLongExport (n : Int) : LongExport :=
  if -(2 ^ 63) ≤ n ∧ n ≤ 2 ^ 63 - 1 then ⟨n, none⟩
  else ⟨0, some (decide (n < 0), longLimbs n.natAbs)⟩

/-! ## `dec_from_long` -/

/-- `mpd_qset_i64`, which is `mpd_qset_ssize` on a 64-bit build (libmpdec/mpdecimal.c:1103-1125,
:1268-1272): the magnitude as an unsigned word, `INT64_MIN` apart because `-a` overflows for it, then
`mpd_qfinalize`. -/
def mpdQsetI64 (fin : MpdOp1) (c : CContext) (a : Int) : Dec × Status :=
  let (sign, u) : Bool × Int :=
    if a < 0 then
      (true, if a = -(2 ^ 63) then (2 ^ 63 - 1) + -(-(2 ^ 63) + (2 ^ 63 - 1)) else -a)
    else (false, a)
  fin c (.fin sign u.toNat 0)

/-- `mpd_qimport_u32` of base-2**30 digits (a specification, see the head of the file). -/
def mpdQimportU32 (fin : MpdOp1) (c : CContext) (digits : List Nat) (sign : Bool) : Dec × Status :=
  fin c (.fin sign (limbsValue digits) 0)

/-- `dec_from_long`, _decimal.c:2488-2529. -/
def decFromLong (fin : MpdOp1) (c : CContext) (v : Int) : Dec × Status :=
  let e := pyLongExport v
  match e.digits with
  | some (negative, digits) => mpdQimportU32 fin c digits negative
  | none => mpdQsetI64 fin c e.value

/-- `mpd_qfinalize` under `mpd_maxcontext` on an integer: exact within the limits of the format, else
the NaN with `Invalid_operation` that `PyDecType_FromLongExact` makes of an inexact result (:2577-2582). -/
def finMax : MpdOp1 := fun _ d => if decide (InCLimits d) then (d, []) else (nanPos, [.invalidOperation])

/-- `dec_from_long` (_decimal.c:2488-2529), for every int, context and `mpd_qfinalize`.

* The int is handed over exactly, sign and magnitude, exponent 0, and then finalized once under the
  given context: no 64-bit cut, no digit limit, `-2**63` not turned positive.
* An int in `int64_t` takes `mpd_qset_i64`; any other takes `mpd_qimport_u32` with its base-2**30 digits
  (each below 2**30, denoting the magnitude) and the sign beside them.
* `PyDecType_FromLong` (`Context.create_decimal(int)`, operands) is this under the current context, and
  `PyDecType_FromLongExact` (`Decimal(int)`) this under `mpd_maxcontext`, so `Decimal(n)` is `n` for every
  int of at most `MAX_PREC` digits.

Wrong functions that fail: losing the sign of a big int, `abs` before the split, reading the digits most
significant first, base 2**32, `-a` for `INT64_MIN` in `int64_t`, no finalize on one of the two routes. -/
def DecFromLongExact : Prop :=
  (∀ (fin : MpdOp1) (c : CContext) (n : Int),
    decFromLong fin c n = fin c (.fin (decide (n < 0)) n.natAbs 0)) ∧
  (∀ n : Int, -(2 ^ 63) ≤ n → n ≤ 2 ^ 63 - 1 → pyLongExport n = ⟨n, none⟩) ∧
  (∀ n : Int, (n < -(2 ^ 63) ∨ 2 ^ 63 - 1 < n) → ∃ ds, pyLongExport n = ⟨0, some (decide (n < 0), ds)⟩ ∧
    limbsValue ds = n.natAbs ∧ ∀ d ∈ ds, d < 2 ^ 30) ∧
  (∀ (fin : MpdOp1) (c : CContext) (n : Int),
    cFromLong fin c (.int n) = addStatusR c (decFromLong fin c n).2 (decFromLong fin c n).1) ∧
  (∀ (c m : CContext) (n : Int), cFromLongExact c (.int n) =
    addStatusR c (andBits (decFromLong finMax m n).2 mpdErrors) (decFromLong finMax m n).1) ∧
  (∀ (m : CContext) (n : Int), (numDigits n.natAbs : Int) ≤ 999999999999999999 →
    decFromLong finMax m n = (.fin (decide (n < 0)) n.natAbs 0, []))

theorem decFromLong_eq (fin : MpdOp1) (c : CContext) (n : Int) :
    decFromLong fin c n = fin c (.fin (decide (n < 0)) n.natAbs 0) := by
  simp only [decFromLong, pyLongExport]
  by_cases h : -(2 ^ 63) ≤ n ∧ n ≤ 2 ^ 63 - 1
  · rw [if_pos h]
    simp only [mpdQsetI64]
    by_cases h0 : n < 0
    · by_cases h1 : n = -(2 ^ 63)
      · subst h1; rfl
      · have : (-n).toNat = n.natAbs := by omega
        simp only [h0, h1, ↓reduceIte, this, decide_true]
    · have : n.toNat = n.natAbs := by omega
      simp [h0, this]
  · rw [if_neg h]
    simp [mpdQimportU32, limbsValue_longLimbs]

theorem decFromLongExact_proven : DecFromLongExact := by
  refine ⟨decFromLong_eq, fun n h1 h2 => by simp only [pyLongExport]; rw [if_pos ⟨h1, h2⟩],
    fun n h => ⟨longLimbs n.natAbs, by simp only [pyLongExport]; rw [if_neg (by omega)],
      limbsValue_longLimbs _, longLimbs_lt _⟩, fun fin c n => ?_, fun c m n => ?_, fun m n h => ?_⟩
  · simp only [decFromLong_eq, cFromLong, decFromLongC]
  · simp only [decFromLong_eq, cFromLongExact, finMax]
  · have hl := inCLimits_int (decide (n < 0)) n.natAbs h
    rw [decFromLong_eq]
    simp [finMax, hl]

/-! ## `dec_as_long` -/

/-- `mpd_qround_to_int` of a finite value (a specification: `roundSpec`, Round.lean): a copy for an
exponent `>= 0`, a zero for a zero, else the coefficient without its fraction, rounded by the context's mode, exponent 0.
It reports no condition; `Inexact` and `Rounded` belong to `mpd_qround_to_intx`. -/
def mpdRoundToInt : MpdOp1 := fun c d =>
  match d with
  | .fin neg co e =>
    if e ≥ 0 then (d, [])
    else if co = 0 then (.fin neg 0 0, [])
    else (.fin neg (roundSpec c.round neg (co / 10 ^ e.natAbs) (co % 10 ^ e.natAbs) (10 ^ e.natAbs)) 0, [])
  | _ => (d, [])

/-- `mpd_qget_i64` on a 64-bit build, libmpdec/mpdecimal.c:1339-1440, for an integral value with exponent
`>= 0`: the magnitude if it fits an unsigned word, then the signed range, `INT64_MIN` apart; `none` is
`MPD_Invalid_operation` in the status. -/
def mpdQgetI64 : Dec → Option Int
  | .fin neg co e =>
    if co = 0 then some 0
    else if (numDigits co : Int) + e > 20 then none
    else
      let u := co * 10 ^ e.toNat
      if u ≥ 2 ^ 64 then none
      else if u ≤ 2 ^ 63 - 1 then some (if neg then -(u : Int) else u)
      else if neg ∧ u = 2 ^ 63 then some (-(2 ^ 63))
      else none
  | _ => none

/-- `mpd_qexport_u32` of an integral value with exponent `>= 0` (a specification). -/
def mpdQexportU32 : Dec → List Nat
  | .fin _ co e => longLimbs (co * 10 ^ e.toNat)
  | _ => []

/-- `PyLongWriter_Create(negative, n, &digits)`, `memcpy`, `PyLongWriter_Finish`. -/
def longWriter (negative : Bool) (digits : List Nat) : Int :=
  if negative then -(limbsValue digits : Int) else limbsValue digits

/-- `dec_as_long`, _decimal.c:3894-3976: the special values; `mpd_qround_to_int` under a copy of the
context with the rounding replaced; `dec_addstatus` of its status; `mpd_qget_i64` into a status that is
then dropped; when that failed the digits and the sign. -/
def decAsLong (c : CContext) (d : Dec) (round : Rounding) : CContext × Py Int :=
  match d with
  | .nan _ _ _ => (c, .error (.valueError "cannot convert NaN to integer"))
  | .inf _ => (c, .error (.overflowError "cannot convert Infinity to integer"))
  | .fin neg co e =>
    let workctx := { c with round := round }
    let (x, status) := mpdRoundToInt workctx (.fin neg co e)
    match addStatusR c status () with
    | (c, .error e) => (c, .error e)
    | (c, .ok ()) =>
      match mpdQgetI64 x with
      | some val => (c, .ok val)
      | none =>
        let negative := match x with
          | .fin n _ _ => n
          | _ => false
        (c, .ok (longWriter negative (mpdQexportU32 x)))

/-- The context is the same: every field, and the same condition bits. -/
def SameCtx (c c' : CContext) : Prop :=
  c'.prec = c.prec ∧ c'.emax = c.emax ∧ c'.emin = c.emin ∧ c'.traps = c.traps ∧ c'.round = c.round ∧
  c'.clamp = c.clamp ∧ c'.capitals = c.capitals ∧ ∀ x, x ∈ c'.status ↔ x ∈ c.status

theorem sameCtx_nil (c : CContext) : SameCtx c { c with status := orBits c.status [] } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x => by simp [mem_or]⟩

theorem sameCtx_refl (c : CContext) : SameCtx c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Iff.rfl⟩

/-- `dec_as_long` (_decimal.c:3894-3976), for every context, value and rounding mode.

* A NaN, quiet or signaling, is `ValueError('cannot convert NaN to integer')` and an infinity of either
  sign `OverflowError('cannot convert Infinity to integer')`, whatever the mode.
* A finite `±c·10^e` always gives an int: `±c·10^e` for `e >= 0`, else `±` the magnitude `roundSpec`
  prescribes for `mode`; no precision, no 4300-digit limit (`_pydecimal` has it), and a negative value
  that rounds to zero gives 0. The one-word route and the digit route give the same int.
* The context's own rounding mode and precision do not matter, and the context is unchanged: no
  `Inexact` or `Rounded`, even when they are trapped.

Wrong functions that fail: the context's rounding mode instead of `mode`, rounding to `prec`, setting
`Inexact`, a sign lost past 64 bits, `2**63` read as `-2**63`, the two special errors exchanged. -/
def DecAsLongExact : Prop :=
  (∀ (c : CContext) (neg s : Bool) (p : Nat) (m : Rounding),
    decAsLong c (.nan neg s p) m = (c, .error (.valueError "cannot convert NaN to integer"))) ∧
  (∀ (c : CContext) (neg : Bool) (m : Rounding),
    decAsLong c (.inf neg) m = (c, .error (.overflowError "cannot convert Infinity to integer"))) ∧
  (∀ (c : CContext) (neg : Bool) (co : Nat) (e : Int) (m : Rounding),
    let k := 10 ^ e.natAbs
    let mag := if e ≥ 0 then co * 10 ^ e.toNat else roundSpec m neg (co / k) (co % k) k
    (decAsLong c (.fin neg co e) m).2 = .ok (if neg then -(mag : Int) else mag) ∧
    SameCtx c (decAsLong c (.fin neg co e) m).1) ∧
  (∀ (c c' : CContext) (d : Dec) (m : Rounding), (decAsLong c d m).2 = (decAsLong c' d m).2)

theorem getI64_spec (neg : Bool) (co : Nat) (e : Int) (he : 0 ≤ e) (v : Int)
    (h : mpdQgetI64 (.fin neg co e) = some v) : v = if neg then -((co * 10 ^ e.toNat : Nat) : Int) else (co * 10 ^ e.toNat : Nat) := by
  simp only [mpdQgetI64] at h
  split at h
  · rename_i h0; subst h0; simp only [Option.some.injEq] at h; subst h; cases neg <;> simp
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · simp only [Option.some.injEq] at h; exact h.symm
  split at h
  · rename_i h1
    simp only [Option.some.injEq] at h
    rw [h1.2, if_pos h1.1, ← h]; rfl
  · cases h

theorem decAsLong_fin (c : CContext) (neg : Bool) (co : Nat) (e : Int) (m : Rounding) :
    decAsLong c (.fin neg co e) m = ({ c with status := orBits c.status [] },
      .ok (if neg then -(((if e ≥ 0 then co * 10 ^ e.toNat else
        roundSpec m neg (co / 10 ^ e.natAbs) (co % 10 ^ e.natAbs) (10 ^ e.natAbs)) : Nat) : Int) else
        ((if e ≥ 0 then co * 10 ^ e.toNat else
        roundSpec m neg (co / 10 ^ e.natAbs) (co % 10 ^ e.natAbs) (10 ^ e.natAbs)) : Nat))) := by
  have key : ∀ (n : Bool) (a : Nat) (f : Int), 0 ≤ f →
      (match mpdQgetI64 (.fin n a f) with
        | some val => val
        | none => longWriter n (mpdQexportU32 (.fin n a f))) =
      if n then -((a * 10 ^ f.toNat : Nat) : Int) else (a * 10 ^ f.toNat : Nat) := by
    intro n a f hf
    cases h : mpdQgetI64 (.fin n a f) with
    | some v => exact getI64_spec n a f hf v h
    | none => simp only [longWriter, mpdQexportU32, limbsValue_longLimbs]
  by_cases he : e ≥ 0
  · have k := key neg co e he
    simp only [decAsLong, mpdRoundToInt, he, ↓reduceIte, addStatusR_nil]
    cases h : mpdQgetI64 (.fin neg co e) with
    | some v => rw [h] at k; simp only at k ⊢; rw [k]
    | none => rw [h] at k; simp only at k ⊢; rw [k]
  · by_cases h0 : co = 0
    · subst h0
      have hz : roundSpec m neg 0 0 (10 ^ e.natAbs) = 0 := by cases m <;> simp [roundSpec]
      simp only [decAsLong, mpdRoundToInt, he, ↓reduceIte, addStatusR_nil, mpdQgetI64, Nat.zero_div, Nat.zero_mod, hz]
      cases neg <;> rfl
    have k := key neg (roundSpec m neg (co / 10 ^ e.natAbs) (co % 10 ^ e.natAbs) (10 ^ e.natAbs)) 0 (Int.le_refl 0)
    simp only [Int.toNat_zero, Nat.pow_zero, Nat.mul_one] at k
    simp only [decAsLong, mpdRoundToInt, he, h0, ↓reduceIte, addStatusR_nil]
    cases h : mpdQgetI64 (.fin neg (roundSpec m neg (co / 10 ^ e.natAbs) (co % 10 ^ e.natAbs) (10 ^ e.natAbs)) 0) with
    | some v => rw [h] at k; simp only at k ⊢; rw [k]
    | none => rw [h] at k; simp only at k ⊢; rw [k]

theorem decAsLongExact_proven : DecAsLongExact := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun c neg co e m => ?_, fun c c' d m => ?_⟩
  · rw [decAsLong_fin]
    exact ⟨rfl, sameCtx_nil c⟩
  · cases d with
    | fin neg co e => rw [decAsLong_fin, decAsLong_fin]
    | _ => rfl

/-- `dec_as_long` is `cToInt` (Arith.lean). -/
theorem decAsLong_eq (c : CContext) (d : Dec) (m : Rounding) : (decAsLong c d m).2 = cToInt m d := by
  cases d with
  | fin neg co e => rw [decAsLong_fin, intConversionsC_proven m neg co e]
  | _ => rfl

/-! ## `__trunc__`, `__floor__`, `__ceil__`, `__round__` -/

/-- `_decimal_Decimal___trunc___impl`, _decimal.c:5994-6002; `cur` is the current context. -/
def cDecTrunc (cur : CContext) (self : Dec) : CContext × Py Int := decAsLong cur self .down

/-- `_decimal_Decimal___floor___impl`, _decimal.c:5808-5816. -/
def cDecFloor (cur : CContext) (self : Dec) : CContext × Py Int := decAsLong cur self .floor

/-- `_decimal_Decimal___ceil___impl`, _decimal.c:5737-5745. -/
def cDecCeil (cur : CContext) (self : Dec) : CContext × Py Int := decAsLong cur self .ceiling

/-- `_decimal_Decimal___round___impl`, _decimal.c:4254-4295; `ndigits = none` when the argument is
absent (`None` passed is an object that is not an int). `mpd_qquantize` is a parameter. -/
def cDecRound (mpdQuantize : MpdOp2) (cur : CContext) (self : Dec) (ndigits : Option CtxArg) :
    CContext × Py (Dec ⊕ Int) :=
  match ndigits with
  | some a =>
    match intValue a with
    | none => (cur, .error (.typeError "optional arg must be an integer"))
    | some n =>
      match pyLongAsSsizeT n with
      | .error e => (cur, .error e)
      | .ok y =>
        let q : Dec := .fin false 1 (if y = mpdSsizeMin then mpdSsizeMax else -y)
        let (r, status) := mpdQuantize cur self q
        addStatusR cur status (.inl r)
  | none =>
    match decAsLong cur self .halfEven with
    | (c, .ok i) => (c, .ok (.inr i))
    | (c, .error e) => (c, .error e)

/-- What a method that rounds to an int does with a special value: the two errors of `dec_as_long`, the
context as it was. -/
def RefusesSpecial (f : CContext → Dec → CContext × Py Int) : Prop :=
  (∀ c neg s p, f c (.nan neg s p) = (c, .error (.valueError "cannot convert NaN to integer"))) ∧
  (∀ c neg, f c (.inf neg) = (c, .error (.overflowError "cannot convert Infinity to integer")))

/-- For every finite value `v·10^e` (`v` the signed coefficient) `f` returns an int and leaves the
context as it was; the int is `v·10^e` when `e >= 0`, and satisfies `P v (10^-e) r` otherwise. -/
def RoundsWith (f : CContext → Dec → CContext × Py Int) (P : Int → Int → Int → Prop) : Prop :=
  ∀ (c : CContext) (neg : Bool) (co : Nat) (e : Int), ∃ r, (f c (.fin neg co e)).2 = .ok r ∧
    SameCtx c (f c (.fin neg co e)).1 ∧
    (0 ≤ e → r = (if neg then -(co : Int) else co) * 10 ^ e.toNat) ∧
    (e < 0 → P (if neg then -(co : Int) else co) (10 ^ e.natAbs) r)

/-- `math.trunc(d)`, `math.floor(d)`, `math.ceil(d)` of a C `Decimal`, for every context and value, each
fixed by the int it returns for `d = v / 10**k`: with `K = 10**k`,

* floor: the `r` with `r·K <= v < (r+1)·K` (`MPD_ROUND_FLOOR`);
* ceil: the `r` with `(r-1)·K < v <= r·K` (`MPD_ROUND_CEILING`);
* trunc: floor for `v >= 0`, ceil for `v <= 0` (`MPD_ROUND_DOWN`), the same as `int(d)`
  (`nm_dec_as_long`).

NaN is `ValueError('cannot convert NaN to integer')`, an infinity `OverflowError('cannot convert Infinity
to integer')`; the context (its rounding mode, precision, traps) has no influence and no flag is set.
`_pydecimal` says `'cannot round a NaN'` and `'cannot round an infinity'` for floor and ceil, and raises the
int/str-limit `ValueError` past 4300 digits.

Wrong functions that fail: any other mode for any of the three (floor and trunc differ at -1.5, ceil and
trunc at 1.5), the context's mode, a result only for exponent 0, raising for a big value. -/
def FloorCeilTruncExact : Prop :=
  RefusesSpecial cDecTrunc ∧ RefusesSpecial cDecFloor ∧ RefusesSpecial cDecCeil ∧
  RoundsWith cDecFloor (fun v K r => r * K ≤ v ∧ v < (r + 1) * K) ∧
  RoundsWith cDecCeil (fun v K r => (r - 1) * K < v ∧ v ≤ r * K) ∧
  RoundsWith cDecTrunc (fun v K r => (0 ≤ v → r * K ≤ v ∧ v < (r + 1) * K) ∧ (v ≤ 0 → (r - 1) * K < v ∧ v ≤ r * K)) ∧
  (∀ c d, (cDecTrunc c d).2 = cNmDecAsLong c d)

/-- `v·10^e` for `e >= 0`, and the shape of the fraction otherwise. -/
theorem roundsWith_of (m : Rounding) (P : Int → Int → Int → Prop)
    (h : ∀ (neg : Bool) (q r K : Nat), r < K →
      P (if neg then -((q * K + r : Nat) : Int) else (q * K + r : Nat)) K
        (if neg then -((roundSpec m neg q r K : Nat) : Int) else (roundSpec m neg q r K : Nat))) :
    RoundsWith (fun c d => decAsLong c d m) P := by
  intro c neg co e
  simp only [decAsLong_fin]
  refine ⟨_, rfl, sameCtx_nil c, fun he => ?_, fun he => ?_⟩
  · simp only [ge_iff_le, he, ↓reduceIte]
    cases neg <;> simp [Int.neg_mul]
  · have hK : 0 < 10 ^ e.natAbs := Nat.pow_pos (by decide)
    have := h neg (co / 10 ^ e.natAbs) (co % 10 ^ e.natAbs) (10 ^ e.natAbs) (Nat.mod_lt _ hK)
    rw [Nat.mul_comm, Nat.div_add_mod] at this
    simp only [ge_iff_le, show ¬ 0 ≤ e by omega, ↓reduceIte]
    simpa using this

theorem floorCeilTruncExact_proven : FloorCeilTruncExact := by
  refine ⟨⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩, roundsWith_of .floor _ ?_, roundsWith_of .ceiling _ ?_,
    roundsWith_of .down _ ?_, fun c d => decAsLong_eq c d .down⟩ <;>
  · intro neg q r K hr
    have e1 : ((q * K + r : Nat) : Int) = (q : Int) * K + r := by simp
    have e2 : ((q : Int) + 1) * K = q * K + K := by rw [Int.add_mul, Int.one_mul]
    have e3 : (-(q : Int)) * K = -(q * K) := Int.neg_mul _ _
    have e4 : (-((q : Int) + 1)) * K = -(q * K + K) := by rw [Int.neg_mul, e2]
    have e5 : ((q : Int) - 1) * K = q * K - K := by rw [Int.sub_mul, Int.one_mul]
    have e6 : ((q : Int) + 1 - 1) = q := by omega
    have e7 : (-(q : Int) + 1) * K = -(q * K) + K := by rw [Int.add_mul, Int.one_mul, e3]
    have e8 : (-(q : Int) - 1) * K = -(q * K) - K := by rw [Int.sub_mul, Int.one_mul, e3]
    have e9 : (-((q : Int) + 1) + 1) = -q := by omega
    generalize (q : Int) * K = Q at *
    rw [e1]
    cases neg <;> by_cases h0 : r = 0 <;>
      simp only [roundSpec, h0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, 
        or_true, or_false, Int.natCast_add, Int.natCast_one, e2, e3, e4, e5, e6, e7, e8, e9] <;>
      omega

/-- `round(d)` and `d.__round__(n)` of a C `Decimal`, for every context, value and argument.

Without an argument, the nearest int, a tie going to the even one (`ROUND_HALF_EVEN`, whatever the
context's mode): `2·|v - r·K| <= K`, and `r` even when equal; the errors of `dec_as_long` for NaN and
infinity; the context untouched. (`round(d, None)` never reaches this with `None`: the builtin drops it.)

With an argument: one that is not an int (`None`, a float, an object with `__index__`) is `TypeError('optional
arg must be an integer')` and an int past `ssize_t` `OverflowError('Python int too large to convert to C
ssize_t')`, for every value, NaN included; otherwise `mpd_qquantize(self, 1E-n)` under the current context,
for every such function, a bool counting as 0 or 1 and `n = -2**63` taking exponent `2**63 - 1` (`-n`
overflows): its value is returned as a `Decimal`, its conditions are merged into the context's flags, and a
trapped one is raised (`addStatusR`, pinned by `decimal-c-addstatus-exact`).
`_pydecimal` says `'Second argument to round should be integral'` and has no `OverflowError`.

Wrong functions that fail: half up, floor, the context's mode for `round(d)`, `1E+n`, dropping the status,
half even forced on the two-argument form, accepting `None`, an int result for `round(d, 0)`. -/
def RoundMethodExact : Prop :=
  (∀ (qz : MpdOp2) (c : CContext) (neg s : Bool) (p : Nat),
    cDecRound qz c (.nan neg s p) none = (c, .error (.valueError "cannot convert NaN to integer")) ∧
    cDecRound qz c (.inf neg) none = (c, .error (.overflowError "cannot convert Infinity to integer"))) ∧
  (∀ (qz : MpdOp2) (c : CContext) (neg : Bool) (co : Nat) (e : Int), ∃ r : Int,
    (cDecRound qz c (.fin neg co e) none).2 = .ok (.inr r) ∧ SameCtx c (cDecRound qz c (.fin neg co e) none).1 ∧
    (0 ≤ e → r = (if neg then -(co : Int) else co) * 10 ^ e.toNat) ∧
    (e < 0 → 2 * ((if neg then -(co : Int) else co) - r * 10 ^ e.natAbs).natAbs ≤ 10 ^ e.natAbs ∧
      (2 * ((if neg then -(co : Int) else co) - r * 10 ^ e.natAbs).natAbs = 10 ^ e.natAbs → r % 2 = 0))) ∧
  (∀ (qz : MpdOp2) (c : CContext) (d : Dec) (a : CtxArg), intValue a = none →
    cDecRound qz c d (some a) = (c, .error (.typeError "optional arg must be an integer"))) ∧
  (∀ (qz : MpdOp2) (c : CContext) (d : Dec) (a : CtxArg) (n : Int), intValue a = some n →
    (n < -(2 ^ 63) ∨ 2 ^ 63 - 1 < n) →
    cDecRound qz c d (some a) = (c, .error (.overflowError "Python int too large to convert to C ssize_t"))) ∧
  (∀ (qz : MpdOp2) (c : CContext) (d : Dec) (a : CtxArg) (n : Int), intValue a = some n →
    -(2 ^ 63) < n → n ≤ 2 ^ 63 - 1 →
    cDecRound qz c d (some a) = addStatusR c (qz c d (.fin false 1 (-n))).2 (.inl (qz c d (.fin false 1 (-n))).1)) ∧
  (∀ (qz : MpdOp2) (c : CContext) (d : Dec) (a : CtxArg), intValue a = some (-(2 ^ 63)) →
    cDecRound qz c d (some a) =
      addStatusR c (qz c d (.fin false 1 (2 ^ 63 - 1))).2 (.inl (qz c d (.fin false 1 (2 ^ 63 - 1))).1))

theorem halfEven_near (neg : Bool) (q r K : Nat) (hr : r < K) :
    2 * ((if neg then -((q * K + r : Nat) : Int) else (q * K + r : Nat)) -
      (if neg then -((roundSpec .halfEven neg q r K : Nat) : Int) else (roundSpec .halfEven neg q r K : Nat)) * (K : Int)).natAbs ≤ K ∧
    (2 * ((if neg then -((q * K + r : Nat) : Int) else (q * K + r : Nat)) -
      (if neg then -((roundSpec .halfEven neg q r K : Nat) : Int) else (roundSpec .halfEven neg q r K : Nat)) * (K : Int)).natAbs = K →
      (if neg then -((roundSpec .halfEven neg q r K : Nat) : Int) else (roundSpec .halfEven neg q r K : Nat)) % 2 = 0) := by
  have e1 : ((q * K + r : Nat) : Int) = (q : Int) * K + r := by simp
  have e2 : ((q + 1 : Nat) : Int) * K = q * K + K := by rw [Int.natCast_add, Int.add_mul]; simp
  have e3 : (-(q : Int)) * K = -(q * K) := Int.neg_mul _ _
  have e4 : (-((q + 1 : Nat) : Int)) * K = -(q * K + K) := by rw [Int.neg_mul, e2]
  rw [e1]
  simp only [roundSpec]
  by_cases h : 2 * r > K ∨ 2 * r = K ∧ q % 2 = 1
  · simp only [h, ↓reduceIte]
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, e2, e4] <;> generalize (q : Int) * K = Q at * <;> omega
  · simp only [h, ↓reduceIte]
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, e3] <;> generalize (q : Int) * K = Q at * <;> omega

theorem roundMethodExact_proven : RoundMethodExact := by
  refine ⟨fun _ _ _ _ _ => ⟨rfl, rfl⟩, fun qz c neg co e => ?_, fun qz c d a h => ?_, fun qz c d a n h hn => ?_,
    fun qz c d a n h h1 h2 => ?_, fun qz c d a h => ?_⟩
  · obtain ⟨r, h1, h2, h3, h4⟩ := roundsWith_of .halfEven
      (fun v K r => 2 * (v - r * K).natAbs ≤ K.natAbs ∧ (2 * (v - r * K).natAbs = K.natAbs → r % 2 = 0))
      (fun neg q r K hr => by simpa using halfEven_near neg q r K hr) c neg co e
    refine ⟨r, ?_, ?_, h3, fun he => ?_⟩
    · simp only [cDecRound]; simp only [decAsLong_fin, Except.ok.injEq] at h1 ⊢; rw [h1]
    · simp only [cDecRound]; simp only [decAsLong_fin] at h2 ⊢; exact h2
    · have := h4 he
      have hK : ((10 : Int) ^ e.natAbs).natAbs = 10 ^ e.natAbs := by rw [Int.natAbs_pow]; rfl
      simp only [hK] at this
      exact this
  · simp [cDecRound, h]
  · have hr : n < mpdSsizeMin ∨ n > mpdSsizeMax := by simp only [mpdSsizeMin, mpdSsizeMax]; omega
    simp only [cDecRound, h, pyLongAsSsizeT, if_pos hr]
  · have hr : ¬ (n < mpdSsizeMin ∨ n > mpdSsizeMax) := by simp only [mpdSsizeMin, mpdSsizeMax]; omega
    have hm : ¬ n = mpdSsizeMin := by simp only [mpdSsizeMin]; omega
    simp only [cDecRound, h, pyLongAsSsizeT, if_neg hr, if_neg hm]
  · simp only [cDecRound, h]
    rfl

/-! ## `as_integer_ratio` -/

/-- `_decimal_Decimal_as_integer_ratio_impl`, _decimal.c:3991-4090: a copy with exponent 0 (a zero counts
as exponent 0) through `dec_as_long`, `10 ** |exp|` by `int.__pow__`, then the product and 1, or both
divided by `_PyLong_GCD` with `int.__floordiv__`. `cur` is the current context, which `dec_as_long` gets. -/
def cDecRatio (cur : CContext) (self : Dec) : CContext × Py (Int × Int) :=
  match self with
  | .nan _ _ _ => (cur, .error (.valueError "cannot convert NaN to integer ratio"))
  | .inf _ => (cur, .error (.overflowError "cannot convert Infinity to integer ratio"))
  | .fin neg co e =>
    let exp := if co = 0 then 0 else e
    match decAsLong cur (.fin neg co 0) .floor with
    | (c, .error e) => (c, .error e)
    | (c, .ok numerator) =>
      let exponent : Int := 10 ^ (if exp < 0 then -exp else exp).toNat
      if exp ≥ 0 then (c, .ok (numerator * exponent, 1))
      else
        let tmp : Int := Int.gcd numerator exponent
        (c, .ok (numerator.fdiv tmp, exponent.fdiv tmp))

/-- `Decimal.as_integer_ratio()` of the C module, for every context and value.

* A NaN, quiet or signaling, is `ValueError('cannot convert NaN to integer ratio')`, an infinity
  `OverflowError('cannot convert Infinity to integer ratio')`.
* Every finite `±c·10^e` returns a pair `(n, d)`: `d > 0`, no common factor, `n/d` the exact value; these
  three clauses admit one pair only.
* A zero of any sign and exponent is `(0, 1)`: its exponent, `10**18` say, is not used.
* The context is only passed on: it has no influence and no flag is set.
* Past 4300 digits `_pydecimal` raises the int/str-limit `ValueError` where C returns; up to there the
  two agree.

Wrong functions that fail: always raising, no gcd, a negative denominator, rounding to the context's
precision, `(0, 10**k)` for `Decimal('0E-k')`, the texts of `int(d)`. -/
def CRatioExact : Prop :=
  (∀ (c : CContext) (neg s : Bool) (p : Nat),
    cDecRatio c (.nan neg s p) = (c, .error (.valueError "cannot convert NaN to integer ratio")) ∧
    cDecRatio c (.inf neg) = (c, .error (.overflowError "cannot convert Infinity to integer ratio"))) ∧
  (∀ (c : CContext) (neg : Bool) (co : Nat) (e : Int), ∃ n d : Int,
    (cDecRatio c (.fin neg co e)).2 = .ok (n, d) ∧ SameCtx c (cDecRatio c (.fin neg co e)).1 ∧
    0 < d ∧ Int.gcd n d = 1 ∧
    n * 10 ^ (-e).toNat = (if neg then -(co : Int) else co) * 10 ^ e.toNat * d) ∧
  (∀ (c : CContext) (neg : Bool) (e : Int), (cDecRatio c (.fin neg 0 e)).2 = .ok (0, 1)) ∧
  (∀ (c : CContext) (neg : Bool) (co : Nat) (e : Int), numDigits co ≤ maxStrDigits →
    pyRatio (.fin neg co e) = (cDecRatio c (.fin neg co e)).2) ∧
  (∀ (neg : Bool) (co : Nat) (e : Int), maxStrDigits < numDigits co → ∃ msg,
    pyRatio (.fin neg co e) = .error (.valueError msg))

theorem cDecRatio_eq (c : CContext) (neg : Bool) (co : Nat) (e : Int) :
    cDecRatio c (.fin neg co e) = ({ c with status := orBits c.status [] }, cRatio (.fin neg co e)) := by
  by_cases h0 : co = 0
  · subst h0
    rw [cRatio_zero]
    simp only [cDecRatio, decAsLong_fin]
    cases neg <;> simp
  · simp only [cDecRatio, decAsLong_fin, h0, ↓reduceIte, ge_iff_le, Int.le_refl, Int.toNat_zero, Nat.pow_zero,
      Nat.mul_one, cRatio]
    by_cases he : 0 ≤ e
    · simp only [he, ↓reduceIte, show ¬ e < 0 by omega]
      cases neg <;> simp [Int.neg_mul]
    · have hk : (-e).toNat = e.natAbs := by omega
      have hp : ((10 : Int) ^ e.natAbs) = ((10 ^ e.natAbs : Nat) : Int) := by simp
      simp only [he, ↓reduceIte, show e < 0 by omega, hk, hp]
      have hg : ∀ s : Bool, Int.gcd (if s then -(co : Int) else co) ((10 ^ e.natAbs : Nat) : Int) = Nat.gcd co (10 ^ e.natAbs) := by
        intro s; cases s <;> simp [Int.gcd]
      rw [hg]
      obtain ⟨u, hu⟩ := Nat.gcd_dvd_left co (10 ^ e.natAbs)
      have hgp : 0 < Nat.gcd co (10 ^ e.natAbs) := Nat.gcd_pos_of_pos_left _ (by omega)
      have hn : (if neg then -(co : Int) else co).fdiv (Nat.gcd co (10 ^ e.natAbs)) =
          if neg then -((co / Nat.gcd co (10 ^ e.natAbs) : Nat) : Int) else (co / Nat.gcd co (10 ^ e.natAbs) : Nat) := by
        generalize Nat.gcd co (10 ^ e.natAbs) = g at *
        subst hu
        rw [Nat.mul_div_cancel_left _ hgp]
        have hg0 : (g : Int) ≠ 0 := by omega
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_mul]
          rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.mul_ediv_cancel_left _ hg0]
        · simp only [↓reduceIte, Int.natCast_mul]
          rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), ← Int.mul_neg, Int.mul_ediv_cancel_left _ hg0]
      rw [hn, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
      simp

theorem cRatioExact_proven : CRatioExact := by
  refine ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun c neg co e => ?_, fun c neg e => ?_, fun c neg co e h => ?_,
    fun neg co e h => ⟨_, ratioExactPy_proven.2.1 neg co e ?_ h⟩⟩
  · rw [cDecRatio_eq]
    obtain ⟨n, d, h⟩ : ∃ n d, cRatio (.fin neg co e) = .ok (n, d) := ⟨_, _, rfl⟩
    exact ⟨n, d, h, sameCtx_nil c, ratioCorrectC_proven neg co e n d h⟩
  · rw [cDecRatio_eq, cRatio_zero]
  · rw [cDecRatio_eq, pyRatio_eq_c neg co e h]
  · intro h0
    subst h0
    exact absurd h (by decide)

end PyLean.Decimal
