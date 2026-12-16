import PyLean.UnicodeObj.FormatPercentOut

/-!
Wrong functions each whole-body property of Objects/unicode_format.c rejects. Each is a plausible
misreading of the C code; each is refuted on one input whose value under the model (and so under
the property) is what CPython 3.15.2 gives, checked with `python3` on the pod:

```
'%s %s' % (1,)   -> TypeError: not enough arguments for format string (got 1)
'%s %s' % 5      -> TypeError: not enough arguments for format string (got 1)
'%s %s' % (1, 2) -> '1 2'
'%*d' % 5        -> TypeError: not enough arguments for format string (got 1)
'%.3d' % -5      -> '-005'          '%#.3X' % 255 -> '0X0FF'
'%#o' % 0        -> '0o0'           '%#.4x' % -255 -> '-0x00ff'
'%x' % 3.5       -> TypeError: format argument: %x requires an integer, not float
'%d' % D()       -> TypeError: format argument: %d requires a real number, not D   (__int__ -> 'x')
'%d' % nan       -> ValueError: cannot convert float NaN to integer
'%+d' % 5        -> '+5'
'%c' % 0x110000  -> OverflowError: format argument: %c argument not in range(0x110000)
'%c' % 65.0      -> TypeError: format argument: %c requires an integer or a unicode character, not float
'%c' % S('ab')   -> TypeError: ... not a string of length 2       (S(str) with __index__ -> 65)
'%c' % I()       -> TypeError: ... not I                          (__index__ -> 'x')
'%05d' % -3 -> '-0003'   '%-05d' % 3 -> '3    '   '%5.0c' % 'a' -> '    a'   '%#06x' % 255 -> '0x00ff'
'%140737488355328d' % 1 -> MemoryError
```
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

/-- The context after the lone argument `v` was taken. -/
def oneCtx (v : FObj) : FCtx := { cur := .single v, arglen := -1, argidx := -1, dict := none }

/-! ## `unicode_format_getnextarg` -/

/-- Off by one: hands out `None` once the tuple is used up. -/
def wrongNextArg1 (allowone : Bool) (ctx : FCtx) : Py (FObj × FCtx) :=
  if ctx.argidx ≤ ctx.arglen ∧ (allowone = true ∨ ctx.arglen ≥ 0) then
    match ctx.cur with
    | .tuple items => .ok (items.getD ctx.argidx.toNat .none, { ctx with argidx := ctx.argidx + 1 })
    | _ => .ok (ctx.cur.obj, { ctx with argidx := ctx.argidx + 1 })
  else getNextArg allowone ctx

/-- Lets a `*` take a lone argument. -/
def wrongNextArg2 (_allowone : Bool) (ctx : FCtx) : Py (FObj × FCtx) := getNextArg true ctx

/-- Names the argument index, not the count, in the message. -/
def wrongNextArg3 (allowone : Bool) (ctx : FCtx) : Py (FObj × FCtx) :=
  match getNextArg allowone ctx with
  | .error _ => .error (.typeError s!"not enough arguments for format string (got {ctx.argidx})")
  | r => r

/-- Takes the items from the end. -/
def wrongNextArg4 (allowone : Bool) (ctx : FCtx) : Py (FObj × FCtx) :=
  match ctx.cur, getNextArg allowone ctx with
  | .tuple items, .ok (_, c) => .ok (items.reverse.getD ctx.argidx.toNat .none, c)
  | _, r => r

private def exhausted1 : Py (FObj × FCtx) :=
  .error (.typeError "not enough arguments for format string (got 1)")

theorem nextArg_cpython :
    getNextArg true (tupleCtx [.int 1] 1 none) = exhausted1 ∧
    getNextArg true { cur := .single (.int 5), arglen := -1, argidx := 0, dict := none } = exhausted1 ∧
    getNextArg false { cur := .single (.int 5), arglen := -1, argidx := -2, dict := none } = exhausted1 ∧
    getNextArg true (tupleCtx [.int 1, .int 2] 0 none) = .ok (.int 1, tupleCtx [.int 1, .int 2] 1 none) := by
  decide +kernel

theorem wrongNextArg_rejected :
    wrongNextArg1 true (tupleCtx [.int 1] 1 none) ≠ exhausted1 ∧
    wrongNextArg2 false { cur := .single (.int 5), arglen := -1, argidx := -2, dict := none } ≠ exhausted1 ∧
    wrongNextArg3 true { cur := .single (.int 5), arglen := -1, argidx := 0, dict := none } ≠ exhausted1 ∧
    wrongNextArg4 true (tupleCtx [.int 1, .int 2] 0 none) ≠
      .ok (.int 1, tupleCtx [.int 1, .int 2] 1 none) := by
  decide +kernel

/-! ## `_PyUnicode_FormatLong` -/

/-- Counts the sign in the precision. -/
def wrongFormatLong1 (v : Int) (alt : Bool) (prec : Int) (t : Nat) : Py Str :=
  formatLongStr v alt (if v < 0 then prec - 1 else prec) t

/-- Writes `0x` for `%#X`. -/
def wrongFormatLong2 (v : Int) (alt : Bool) (prec : Int) (t : Nat) : Py Str :=
  (fun s => s.map (fun c => if c = 88 then 120 else c)) <$> formatLongStr v alt prec t

/-- C's `%#o`: a bare `0` marker. -/
def wrongFormatLong3 (v : Int) (alt : Bool) (prec : Int) (t : Nat) : Py Str :=
  if alt ∧ t = 111 then
    (fun s => (if v < 0 then [45] else []) ++ [48] ++ docLongDigits 111 v.natAbs) <$>
      formatLongStr v alt prec t
  else formatLongStr v alt prec t

/-- Puts the precision's zeros before the marker. -/
def wrongFormatLong4 (v : Int) (alt : Bool) (prec : Int) (t : Nat) : Py Str :=
  (fun _ =>
    let ds := docLongDigits t v.natAbs
    (if v < 0 then [45] else []) ++ List.replicate (prec.toNat - ds.length) 48 ++
      docLongMarker t alt ++ ds) <$> formatLongStr v alt prec t

theorem formatLong_cpython :
    formatLongStr (-5) false 3 100 = .ok (lit "-005") ∧
    formatLongStr 255 true 3 88 = .ok (lit "0X0FF") ∧
    formatLongStr 0 true (-1) 111 = .ok (lit "0o0") ∧
    formatLongStr (-255) true 4 120 = .ok (lit "-0x00ff") := by
  decide +kernel

theorem wrongFormatLong_rejected :
    wrongFormatLong1 (-5) false 3 100 ≠ .ok (lit "-005") ∧
    wrongFormatLong2 255 true 3 88 ≠ .ok (lit "0X0FF") ∧
    wrongFormatLong3 0 true (-1) 111 ≠ .ok (lit "0o0") ∧
    wrongFormatLong4 (-255) true 4 120 ≠ .ok (lit "-0x00ff") := by
  decide +kernel

/-! ## `mainformatlong` -/

def f3_5 : F64 := F64.ofBits 0x400C000000000000
def f65 : F64 := F64.ofBits 0x4050400000000000

/-- A class whose `__int__` returns `'x'`. -/
def badIntObj : FObj := .obj { name := "D", int := some (.ok (.str (lit "x"))) }

/-- `int()` for every conversion, as `%d` does. -/
def wrongMainLong1 (ctx : FCtx) (v : FObj) (arg : FArg) : Py FOut :=
  mainFormatLong ctx v { arg with ch := if arg.ch = 120 then 100 else arg.ch } >>=
    fun r => if arg.ch = 120 then
      (match v.numberLong with
       | .ok i => FOut.direct <$> longFormat i 16 arg.flags.alt
       | .error _ => .ok r)
    else .ok r

/-- Lets the callback's own `TypeError` through. -/
def wrongMainLong2 (ctx : FCtx) (v : FObj) (arg : FArg) : Py FOut :=
  match v.asLong, v.numberLong with
  | none, .error e => .error e
  | _, _ => mainFormatLong ctx v arg

/-- Turns every failure of the conversion into the conversion's `TypeError`. -/
def wrongMainLong3 (ctx : FCtx) (v : FObj) (arg : FArg) : Py FOut :=
  match mainFormatLong ctx v arg with
  | .error _ => .error (pctWrongType ctx arg v)
  | r => r

/-- Takes the fast path for any exact `int` with no width or precision, `+` or not. -/
def wrongMainLong4 (ctx : FCtx) (v : FObj) (arg : FArg) : Py FOut :=
  mainFormatLong ctx v { arg with flags := { arg.flags with sign := false } }

theorem mainLong_cpython :
    mainFormatLong (oneCtx (.float f3_5)) (.float f3_5) { ch := 120 } =
      .error (.typeError "format argument: %x requires an integer, not float") ∧
    mainFormatLong (oneCtx badIntObj) badIntObj { ch := 100 } =
      .error (.typeError "format argument: %d requires a real number, not D") ∧
    mainFormatLong (oneCtx (.float F64.qnan)) (.float F64.qnan) { ch := 100 } =
      .error (.valueError "cannot convert float NaN to integer") ∧
    mainFormatLong (oneCtx (.int 5)) (.int 5) { ch := 100, flags := { sign := true } } =
      .ok (.viaOutput (lit "5") true) ∧
    formatArgOutput { ch := 100, flags := { sign := true } } true (lit "5") = lit "+5" := by
  decide +kernel

theorem wrongMainLong_rejected :
    wrongMainLong1 (oneCtx (.float f3_5)) (.float f3_5) { ch := 120 } ≠
      .error (.typeError "format argument: %x requires an integer, not float") ∧
    wrongMainLong2 (oneCtx badIntObj) badIntObj { ch := 100 } ≠
      .error (.typeError "format argument: %d requires a real number, not D") ∧
    wrongMainLong3 (oneCtx (.float F64.qnan)) (.float F64.qnan) { ch := 100 } ≠
      .error (.valueError "cannot convert float NaN to integer") ∧
    wrongMainLong4 (oneCtx (.int 5)) (.int 5) { ch := 100, flags := { sign := true } } ≠
      .ok (.viaOutput (lit "5") true) := by
  decide +kernel

/-! ## `formatchar` -/

/-- A `str` subclass with `__index__` returning 65. -/
def strIdxObj : FObj := .obj { name := "S", base := .str (lit "ab"), index := some (.ok (.int 65)) }
/-- A class whose `__index__` returns `'x'`. -/
def badIdxObj : FObj := .obj { name := "I", index := some (.ok (.str (lit "x"))) }

/-- No upper bound on the code point. -/
def wrongChar1 (ctx : FCtx) (arg : FArg) (v : FObj) : Py Nat :=
  match v.asUnicode, v.numberIndex with
  | none, .ok x => if x < 0 then formatChar ctx arg v else .ok x.toNat
  | _, _ => formatChar ctx arg v

/-- `int()` instead of `operator.index()`. -/
def wrongChar2 (ctx : FCtx) (arg : FArg) (v : FObj) : Py Nat :=
  match v.asUnicode, v.numberLong with
  | none, .ok x => formatChar ctx arg (.int x)
  | _, _ => formatChar ctx arg v

/-- `__index__` before the `str` check. -/
def wrongChar3 (ctx : FCtx) (arg : FArg) (v : FObj) : Py Nat :=
  match v.numberIndex with
  | .ok x => formatChar ctx arg (.int x)
  | .error _ => formatChar ctx arg v

/-- Lets `__index__`'s own `TypeError` through. -/
def wrongChar4 (ctx : FCtx) (arg : FArg) (v : FObj) : Py Nat :=
  match v.asUnicode, v.numberIndex with
  | none, .error e => .error e
  | _, _ => formatChar ctx arg v

theorem char_cpython :
    formatChar (oneCtx (.int 0x110000)) { ch := 99 } (.int 0x110000) =
      .error (.overflowError "format argument: %c argument not in range(0x110000)") ∧
    formatChar (oneCtx (.float f65)) { ch := 99 } (.float f65) =
      .error (.typeError "format argument: %c requires an integer or a unicode character, not float") ∧
    formatChar (oneCtx strIdxObj) { ch := 99 } strIdxObj =
      .error (.typeError
        "format argument: %c requires an integer or a unicode character, not a string of length 2") ∧
    formatChar (oneCtx badIdxObj) { ch := 99 } badIdxObj =
      .error (.typeError "format argument: %c requires an integer or a unicode character, not I") := by
  decide +kernel

theorem wrongChar_rejected :
    wrongChar1 (oneCtx (.int 0x110000)) { ch := 99 } (.int 0x110000) ≠
      .error (.overflowError "format argument: %c argument not in range(0x110000)") ∧
    wrongChar2 (oneCtx (.float f65)) { ch := 99 } (.float f65) ≠
      .error (.typeError "format argument: %c requires an integer or a unicode character, not float") ∧
    wrongChar3 (oneCtx strIdxObj) { ch := 99 } strIdxObj ≠
      .error (.typeError
        "format argument: %c requires an integer or a unicode character, not a string of length 2") ∧
    wrongChar4 (oneCtx badIdxObj) { ch := 99 } badIdxObj ≠
      .error (.typeError "format argument: %c requires an integer or a unicode character, not I") := by
  decide +kernel

/-! ## `unicode_format_arg_output` -/

/-- Zeros before the sign. -/
def wrongOut1 (pos : Nat) (arg : FArg) (sign0 : Bool) (s : Str) : Py Str :=
  if arg.flags.zero ∧ sign0 then
    .ok (List.replicate (arg.width.toNat - s.length) 48 ++ s)
  else formatArgOutputW pos arg sign0 s

/-- Pads with the fill character on the right for `-`. -/
def wrongOut2 (pos : Nat) (arg : FArg) (sign0 : Bool) (s : Str) : Py Str :=
  if arg.flags.ljust ∧ arg.flags.zero ∧ sign0 then
    .ok (s ++ List.replicate (arg.width.toNat - s.length) 48)
  else formatArgOutputW pos arg sign0 s

/-- Truncates every conversion to the precision. -/
def wrongOut3 (pos : Nat) (arg : FArg) (sign0 : Bool) (s : Str) : Py Str :=
  formatArgOutputW pos (if 0 ≤ arg.prec then { arg with ch := 115 } else arg) sign0 s

/-- Writes the `#` marker after the zeros. -/
def wrongOut4 (pos : Nat) (arg : FArg) (sign0 : Bool) (s : Str) : Py Str :=
  formatArgOutputW pos { arg with flags := { arg.flags with alt := false } } sign0 s

/-- Never asks the writer. -/
def wrongOut5 (_pos : Nat) (arg : FArg) (sign0 : Bool) (s : Str) : Py Str :=
  .ok (formatArgOutput arg sign0 s)

theorem out_cpython :
    formatArgOutputW 0 { ch := 100, flags := { zero := true }, width := 5 } true (lit "-3") =
      .ok (lit "-0003") ∧
    formatArgOutputW 0 { ch := 100, flags := { ljust := true, zero := true }, width := 5 } true (lit "3") =
      .ok (lit "3    ") ∧
    formatArgOutputW 0 { ch := 99, width := 5, prec := 0 } false (lit "a") = .ok (lit "    a") ∧
    formatArgOutputW 0 { ch := 120, flags := { alt := true, zero := true }, width := 6 } true
      (lit "0xff") = .ok (lit "0x00ff") ∧
    prepareFails 0 (2 ^ 47) = true := by
  decide +kernel

theorem wrongOut_rejected :
    wrongOut1 0 { ch := 100, flags := { zero := true }, width := 5 } true (lit "-3") ≠
      .ok (lit "-0003") ∧
    wrongOut2 0 { ch := 100, flags := { ljust := true, zero := true }, width := 5 } true (lit "3") ≠
      .ok (lit "3    ") ∧
    wrongOut3 0 { ch := 99, width := 5, prec := 0 } false (lit "a") ≠ .ok (lit "    a") ∧
    wrongOut4 0 { ch := 120, flags := { alt := true, zero := true }, width := 6 } true
      (lit "0xff") ≠ .ok (lit "0x00ff") := by
  decide +kernel

/-- `'%140737488355328d' % 1` raises `MemoryError`: the property's writer check, which `wrongOut5`
does not make. -/
theorem out_memory :
    formatArgOutputW 0 { ch := 100, width := 2 ^ 47 } true (lit "1") = .error writerNoMemory ∧
    wrongOut5 0 { ch := 100, width := 2 ^ 47 } true (lit "1") ≠ .error writerNoMemory := by
  refine ⟨?_, ?_⟩
  · rw [percentOutputSpec_proven 0 _ true _ (by decide) (by decide) (by decide)
      (by intro h; simp [docHasAlt] at h)]
    have : prepareFails 0 (docOutput { ch := 100, width := 2 ^ 47 } true (lit "1")).length = true := by
      have hl := docOutput_length { ch := 100, width := 2 ^ 47 } true (lit "1") [] (lit "1") (by decide)
      unfold prepareFails
      simp only [List.length_nil, Nat.zero_add] at hl
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      right; rw [hl]; decide
    rw [if_pos this]
  · unfold wrongOut5; intro h; cases h

end PyLean.UnicodeObj
