import PyLean.UnicodeObj.FormatPercent
import PyLean.UnicodeObj.IntFormatDoc

/-!
Whole-body properties of `unicode_format_getnextarg`, `_PyUnicode_FormatLong`, `mainformatlong`
and `formatchar` (Objects/unicode_format.c), each against a specification written apart from the
model: the digits come from `Nat.toDigits`, the integer value from `operator.index` / `int()`.
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

/-! ## `unicode_format_getnextarg` -/

/-- The context `PyUnicode_Format` starts from for a tuple, after `i` items were taken. -/
def tupleCtx (items : List FObj) (i : Nat) (d : Option FMap) : FCtx :=
  { cur := .tuple items, arglen := items.length, argidx := i, dict := d }

/-- `getnextarg` hands out the items of a tuple in order and then raises `TypeError` naming how many
there were, whether the caller is a conversion or a `*`; a lone argument (`arglen = -1`, or the value
of a `%(key)`, `arglen = -3`) is handed out once, to a conversion only, and a `*` or a second
conversion get `TypeError` naming one argument. These are all the states `PyUnicode_Format` and
`unicode_format_arg_parse` create (unicode_format.c:515-516, :1053-1060). -/
def PercentNextArgSpec : Prop :=
  (∀ (items : List FObj) (i : Nat) (d : Option FMap) (b : Bool), i ≤ items.length →
    getNextArg b (tupleCtx items i d) =
      match items[i]? with
      | some v => .ok (v, tupleCtx items (i + 1) d)
      | none => .error (.typeError
          s!"not enough arguments for format string (got {(items.length : Int)})")) ∧
  (∀ (o : FObj) (len : Int) (d : Option FMap) (b : Bool), len = -1 ∨ len = -3 →
    getNextArg b { cur := .single o, arglen := len, argidx := len - 1, dict := d } =
      (if b then .ok (o, { cur := .single o, arglen := len, argidx := len, dict := d })
       else .error (.typeError "not enough arguments for format string (got 1)")) ∧
    getNextArg b { cur := .single o, arglen := len, argidx := len, dict := d } =
      .error (.typeError "not enough arguments for format string (got 1)"))

theorem percentNextArgSpec_proven : PercentNextArgSpec := by
  refine ⟨?_, ?_⟩
  · intro items i d b hi
    by_cases h : i < items.length
    · have h1 : (i : Int) < items.length := by omega
      have h2 : ¬ ((items.length : Int) < 0) := by omega
      have hg : items[i]? = some (items[i]'h) := List.getElem?_eq_getElem h
      simp only [getNextArg, tupleCtx, h1, true_and, h2, if_false, hg]
      have h3 : (0 : Int) ≤ items.length := by omega
      simp only [h3, or_true, if_true, Int.toNat_natCast, List.getD_eq_getElem?_getD, hg,
        Option.getD_some]
      rfl
    · have hi' : i = items.length := by omega
      subst hi'
      have h1 : ¬ ((items.length : Int) < items.length) := by omega
      have h2 : ¬ ((items.length : Int) < 0) := by omega
      simp [getNextArg, tupleCtx, h2]
  · intro o len d b hl
    refine ⟨?_, ?_⟩
    · cases b <;> rcases hl with rfl | rfl <;> simp [getNextArg, FArgs.obj] <;> rfl
    · rcases hl with rfl | rfl <;> simp [getNextArg] <;> rfl

/-! ## `_PyUnicode_FormatLong` -/

/-- The integer conversions `d i u o x X`. -/
def IntConv (t : Nat) : Prop := t = 100 ∨ t = 105 ∨ t = 117 ∨ t = 111 ∨ t = 120 ∨ t = 88

/-- The base of a conversion. -/
def convBase (t : Nat) : Nat := if t = 111 then 8 else if t = 120 ∨ t = 88 then 16 else 10

/-- The digits of `n` in the conversion's base, from `Nat.toDigits`, upper case for `X`. -/
def docLongDigits (t n : Nat) : Str :=
  (Nat.toDigits (convBase t) n).map fun ch => if t = 88 then ch.toUpper.toNat else ch.toNat

/-- The `#` marker: `0o`, `0x`, `0X`; none in base 10. -/
def docLongMarker (t : Nat) (alt : Bool) : Str :=
  if alt = false then [] else if t = 111 then lit "0o" else if t = 120 then lit "0x"
  else if t = 88 then lit "0X" else []

/-- What a `%d %i %u %o %x %X` conversion promises for `v` (Doc/library/stdtypes.rst,
printf-style formatting): a `-` for a negative value, the marker with `#`, zeros up to `prec`
digits, the digits. Refused: a precision past `INT_MAX - 3`, a decimal over the int/str digit limit,
and a text of `PyNumber_ToBase` (sign, `0o`/`0x`, digits) longer than a C `int`. -/
def docFormatLong (v : Int) (alt : Bool) (prec : Int) (t : Nat) : Py Str :=
  let ds := docLongDigits t v.natAbs
  let sign : Str := if v < 0 then [45] else []
  if prec > 2 ^ 31 - 4 then .error (.overflowError "precision too large")
  else if convBase t = 10 ∧ 4300 < ds.length then .error (.valueError intLimitMessage)
  else if 2 ^ 31 - 1 < sign.length + (if convBase t = 10 then 0 else 2) + ds.length then
    .error (.valueError "string too large in _PyUnicode_FormatLong")
  else .ok (sign ++ docLongMarker t alt ++ List.replicate (prec - ds.length).toNat 48 ++ ds)

/-- `_PyUnicode_FormatLong` gives exactly `docFormatLong`, for every int, `#` or not, precision and
integer conversion. -/
def PercentFormatLongSpec : Prop :=
  ∀ (v : Int) (alt : Bool) (prec : Int) (t : Nat), IntConv t →
    formatLongStr v alt prec t = docFormatLong v alt prec t

/-- The hex fix-up of `_PyUnicode_FormatLong`, unicode_format.c:296-303. -/
def hexUp (c : Nat) : Nat := if 97 ≤ c ∧ c ≤ 120 then c - 32 else c

theorem hexUp_digit (d : Nat) (h : d < 16) :
    hexUp (Nat.digitChar d).toNat = (Nat.digitChar d).toUpper.toNat := by
  revert d; decide

theorem hexUp_toDigits (n : Nat) :
    ((Nat.toDigits 16 n).map Char.toNat).map hexUp = (Nat.toDigits 16 n).map (fun c => c.toUpper.toNat) := by
  have hm := toDigitsCore_mem 16 (by omega) (n + 1) n [] (by simp)
  simp only [List.map_map]
  apply List.map_congr_left
  intro c hc
  obtain ⟨d, hd, rfl⟩ := hm c hc
  exact hexUp_digit d hd

theorem hexUp_toDigits' (n : Nat) :
    (Nat.toDigits 16 n).map ((fun c => if 97 ≤ c ∧ c ≤ 120 then c - 32 else c) ∘ Char.toNat) =
      (Nat.toDigits 16 n).map (fun ch => ch.toUpper.toNat) := by
  rw [← hexUp_toDigits n, List.map_map]
  rfl

theorem toDigits_no45 (b n : Nat) (hb : 0 < b) (hb16 : b ≤ 16) :
    ∀ c ∈ (Nat.toDigits b n).map Char.toNat, c ≠ 45 := by
  rw [← digitsOf_eq b n hb hb16]
  exact (digitsOf_spec b n).2

theorem toDigits_cons (b n : Nat) (hb : 0 < b) (hb16 : b ≤ 16) :
    ∃ c r, Nat.toDigits b n = c :: r ∧ c.toNat ≠ 45 := by
  have hne := toDigits_ne b n
  have h45 := toDigits_no45 b n hb hb16
  cases h : Nat.toDigits b n with
  | nil => exact absurd h hne
  | cons c r =>
    rw [h] at h45
    exact ⟨c, r, rfl, h45 c.toNat (by simp)⟩

theorem percentFormatLongSpec_proven : PercentFormatLongSpec := by
  intro v alt prec t ht
  by_cases hp : prec > 2 ^ 31 - 1 - 3
  · have hp' : prec > 2 ^ 31 - 4 := by omega
    simp only [formatLongStr, docFormatLong, hp, hp', if_true]
  · have hp' : ¬ prec > 2 ^ 31 - 4 := by omega
    have hp2 : ¬ (2147483644 < prec) := by omega
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [formatLongStr, docFormatLong, docLongDigits, convBase, hp, hp', if_false,
        longFormat, bind, Except.bind]
      simp only [Nat.reduceBEq, Nat.reduceEqDiff, ite_true, ite_false, Bool.false_eq_true,
        Bool.or_self, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, reduceIte,
        Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        bne_self_eq_false, or_self, or_false, false_or, Nat.reduceBNe]
      rw [digitsOf_eq _ _ (by decide) (by decide)]
    all_goals
      first
      | (obtain ⟨c, r, hL, hc⟩ := toDigits_cons 10 v.natAbs (by decide) (by decide); rw [hL])
      | (obtain ⟨c, r, hL, hc⟩ := toDigits_cons 8 v.natAbs (by decide) (by decide); rw [hL])
      | (obtain ⟨c, r, hL, hc⟩ := toDigits_cons 16 v.natAbs (by decide) (by decide); rw [hL])
    all_goals by_cases hv : v < 0 <;> cases alt <;> simp [hv, hc, docLongMarker, lit]
    all_goals
      by_cases hlim : 4300 < r.length + 1 <;> (try simp only [hlim, if_true, if_false, intLimitMessage])
    all_goals
      repeat' split
    all_goals (try simp_all) <;> (try omega)
    all_goals
      have hu := hexUp_toDigits' v.natAbs
      rw [hL] at hu
      simp only [List.map_cons, Function.comp_apply, List.cons.injEq] at hu
      obtain ⟨hu1, hu2⟩ := hu
      rw [hu1, hu2]
      try (have e : prec.toNat - (r.length + 1) = (prec - ((r.length : Int) + 1)).toNat := by omega
           rw [e])
      try (have e : (prec - ((r.length : Int) + 1)).toNat = 0 := by omega
           rw [e]; rfl)


/-! ## `mainformatlong` -/

/-- `PyLong_CheckExact`. -/
def FObj.isExactInt : FObj → Bool
  | .int _ => true
  | _ => false

/-- The integer `%d %i %u` take (`int(v)`, `PyNumber_Long`) and `%o %x %X` take
(`operator.index(v)`, `_PyNumber_Index`); an `int` or an instance of an `int` subclass is taken as
it is. -/
def pctIntValue (t : Nat) (v : FObj) : Py Int :=
  match v.asLong with
  | some i => .ok i
  | none => if t = 111 ∨ t = 120 ∨ t = 88 then v.numberIndex else v.numberLong

/-- The text of an integer with no precision: the sign, the marker with `#`, the digits, under the
digit limit. -/
def docFastLong (v : Int) (alt : Bool) (t : Nat) : Py Str :=
  let ds := docLongDigits t v.natAbs
  if convBase t = 10 ∧ 4300 < ds.length then .error (.valueError intLimitMessage)
  else .ok ((if v < 0 then [45] else []) ++ docLongMarker t alt ++ ds)

/-- `%c requires an integer` / `%c requires a real number`, unicode_format.c:396-411. -/
def pctWrongType (ctx : FCtx) (arg : FArg) (v : FObj) : PyExc :=
  if arg.ch = 111 ∨ arg.ch = 120 ∨ arg.ch = 88 then
    formatErr .typeError ctx arg s!"%{Char.ofNat arg.ch} requires an integer, not {v.typeName}"
  else formatErr .typeError ctx arg s!"%{Char.ofNat arg.ch} requires a real number, not {v.typeName}"

/-- An integer conversion of any object: one `PyNumber_Check` refuses, or whose `int()` /
`operator.index()` raises `TypeError`, gets the conversion's own `TypeError`; any other exception of
those callbacks passes through; otherwise the text is `docFormatLong` of the value, handed to the
output step marked as a number, except for an exact `int` with no width, precision, `+` or space and
not `%X`, written at once as `docFastLong` (the fast path, which has no C `int` limit). -/
def PercentIntConvSpec : Prop :=
  ∀ (ctx : FCtx) (v : FObj) (arg : FArg), IntConv arg.ch →
    mainFormatLong ctx v arg =
      if v.isNumber = false then .error (pctWrongType ctx arg v)
      else
        match pctIntValue arg.ch v with
        | .error e => .error (if isTypeErr e then pctWrongType ctx arg v else e)
        | .ok i =>
          if v.isExactInt = true ∧ arg.width = -1 ∧ arg.prec = -1 ∧ arg.flags.sign = false ∧
              arg.flags.blank = false ∧ arg.ch ≠ 88 then
            FOut.direct <$> docFastLong i arg.flags.alt arg.ch
          else (fun s => FOut.viaOutput s true) <$> docFormatLong i arg.flags.alt arg.prec arg.ch

theorem longFormat_fast (i : Int) (alt : Bool) (t : Nat) (ht : t = 100 ∨ t = 105 ∨ t = 117 ∨ t = 111 ∨ t = 120) :
    longFormat i (if t == 111 then 8 else if t == 120 then 16 else 10) alt = docFastLong i alt t := by
  rcases ht with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [longFormat, docFastLong, docLongDigits, convBase]
    simp only [Nat.reduceBEq, Nat.reduceEqDiff, ite_true, ite_false, Bool.false_eq_true,
      Bool.or_self, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, reduceIte,
      Bool.false_and, Bool.true_and, or_self, or_false, false_or]
    rw [digitsOf_eq _ _ (by decide) (by decide)]
  all_goals cases alt <;> simp [docLongMarker, lit, intLimitMessage]

theorem main_tail (v : FObj) (arg : FArg) (i : Int) (e : Bool) (he : e = v.isExactInt)
    (ht : IntConv arg.ch) :
    (if (e && arg.width == -1 && arg.prec == -1 && !arg.flags.sign &&
          !arg.flags.blank && arg.ch != 88) = true then
      Except.bind (longFormat i (if (arg.ch == 111) = true then 8 else if (arg.ch == 120) = true then 16 else 10)
          arg.flags.alt) (fun s => pure (FOut.direct s))
    else
      Except.bind (formatLongStr i arg.flags.alt arg.prec arg.ch) (fun s => pure (FOut.viaOutput s true))) =
    (if v.isExactInt = true ∧ arg.width = -1 ∧ arg.prec = -1 ∧ arg.flags.sign = false ∧
        arg.flags.blank = false ∧ arg.ch ≠ 88 then
      FOut.direct <$> docFastLong i arg.flags.alt arg.ch
    else (fun s => FOut.viaOutput s true) <$> docFormatLong i arg.flags.alt arg.prec arg.ch) := by
  subst he
  have hiff : (v.isExactInt && arg.width == -1 && arg.prec == -1 && !arg.flags.sign &&
          !arg.flags.blank && arg.ch != 88) = true ↔ (v.isExactInt = true ∧ arg.width = -1 ∧
        arg.prec = -1 ∧ arg.flags.sign = false ∧ arg.flags.blank = false ∧ arg.ch ≠ 88) := by
    simp [and_assoc]
  by_cases hf : v.isExactInt = true ∧ arg.width = -1 ∧ arg.prec = -1 ∧ arg.flags.sign = false ∧
      arg.flags.blank = false ∧ arg.ch ≠ 88
  · rw [if_pos (hiff.2 hf), if_pos hf]
    have ht' : arg.ch = 100 ∨ arg.ch = 105 ∨ arg.ch = 117 ∨ arg.ch = 111 ∨ arg.ch = 120 := by
      have := hf.2.2.2.2.2
      unfold IntConv at ht
      omega
    rw [longFormat_fast i arg.flags.alt arg.ch ht']
    cases docFastLong i arg.flags.alt arg.ch <;> rfl
  · rw [if_neg (fun h => hf (hiff.1 h)), if_neg hf, percentFormatLongSpec_proven _ _ _ _ ht]
    cases docFormatLong i arg.flags.alt arg.prec arg.ch <;> rfl

theorem percentIntConvSpec_proven : PercentIntConvSpec := by
  intro ctx v arg ht
  have hox : (arg.ch == 111 || arg.ch == 120 || arg.ch == 88) = decide (arg.ch = 111 ∨ arg.ch = 120 ∨ arg.ch = 88) := by
    by_cases h1 : arg.ch = 111 <;> by_cases h2 : arg.ch = 120 <;> by_cases h3 : arg.ch = 88 <;> simp [h1, h2, h3]
  have hw : (if arg.ch = 111 ∨ arg.ch = 120 ∨ arg.ch = 88 then
      formatErr .typeError ctx arg s!"%{Char.ofNat arg.ch} requires an integer, not {v.typeName}"
    else formatErr .typeError ctx arg s!"%{Char.ofNat arg.ch} requires a real number, not {v.typeName}") =
      pctWrongType ctx arg v := rfl
  unfold mainFormatLong
  simp only [hox, decide_eq_true_eq, hw]
  cases hn : v.isNumber
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, bind]
    have hpv : pctIntValue arg.ch v = (match v.asLong with
        | some i => .ok i
        | none => if arg.ch = 111 ∨ arg.ch = 120 ∨ arg.ch = 88 then v.numberIndex else v.numberLong) := rfl
    rw [hpv]
    cases hl : v.asLong with
    | some i =>
      simp only [Bool.true_eq_false, ite_false, hl]
      exact main_tail v arg i _ (by cases v <;> rfl) ht
    | none =>
      simp only [Bool.true_eq_false, ite_false]
      generalize (if arg.ch = 111 ∨ arg.ch = 120 ∨ arg.ch = 88 then v.numberIndex else v.numberLong) = r
      cases r with
      | error e => cases h : isTypeErr e <;> simp [h] <;> rfl
      | ok i => exact main_tail v arg i _ (by cases v <;> rfl) ht

/-! ## `formatchar` -/

/-- `%c` of any object: a `str` (or subclass) of length one gives its character, any other length a
`TypeError` naming it, checked before anything else; any other object goes through
`operator.index`, a `TypeError` of which becomes `%c`'s own and any other exception passes
through, and the value must be a code point, `0 ≤ x ≤ 0x10FFFF`, else `OverflowError` (also for a
value outside a C `long`). -/
def PercentCharSpec : Prop :=
  ∀ (ctx : FCtx) (arg : FArg) (v : FObj),
    formatChar ctx arg v =
      match v.asUnicode with
      | some s =>
        if s.length = 1 then .ok (s.headD 0)
        else .error (formatErr .typeError ctx arg
          s!"%c requires an integer or a unicode character, not a string of length {s.length}")
      | none =>
        match v.numberIndex with
        | .ok x =>
          if 0 ≤ x ∧ x ≤ 0x10FFFF then .ok x.toNat
          else .error (formatErr .overflowError ctx arg "%c argument not in range(0x110000)")
        | .error e =>
          .error (if isTypeErr e then formatErr .typeError ctx arg
              s!"%c requires an integer or a unicode character, not {v.typeName}" else e)

theorem percentCharSpec_proven : PercentCharSpec := by
  intro ctx arg v
  unfold formatChar
  cases hu : v.asUnicode with
  | some s =>
    simp only
    match s with
    | [] => simp
    | [c] => simp
    | _ :: _ :: _ => simp
  | none =>
    simp only
    cases hi : v.numberIndex with
    | ok x =>
      dsimp only
      have hm : ((maxUnicode : Nat) : Int) = 1114111 := rfl
      by_cases h : 0 ≤ x ∧ x ≤ 1114111
      · have h' : ¬(x < 0 ∨ x > ((maxUnicode : Nat) : Int)) := by omega
        rw [if_pos h, if_neg h']
      · have h' : x < 0 ∨ x > ((maxUnicode : Nat) : Int) := by omega
        rw [if_neg h, if_pos h']
    | error e =>
      cases he : isTypeErr e <;> simp [he]

end PyLean.UnicodeObj
