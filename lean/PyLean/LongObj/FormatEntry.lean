import PyLean.LongObj.StrLimit
import PyLean.LongObj.NativeBytes

/-!
The C entry points that turn an `int` into text, `Objects/longobject.c` (CPython 3.15.2):
`_PyLong_Format` (:2503-2514), `_PyLong_FormatWriter` (:2517-2527) and
`_PyLong_FormatBytesWriter` (:2530-2547), with the parts of
`long_to_decimal_string_internal` (:2096-2318) and `long_format_binary` (:2335-2500)
that depend on the output target.

Both workers start with `if (a == NULL || !PyLong_Check(a)) { PyErr_BadInternalCall(); ... }`
(:2113-2116 and :2349-2352), so a bad argument names a different line in each base.
They then compute the characters (the existing mirrors `longToDecimalWith` /
`decCore` and `longFormatBinary`, every check in C order) and prepare the target for
exactly that many characters: `PyUnicode_New` for `_PyLong_Format`,
`_PyUnicodeWriter_Prepare` for a writer, `PyBytesWriter_GrowAndUpdatePointer` for a bytes
writer (:2218-2239, :2397-2412). That preparation is the oracle `prep`, whose failure
(MemoryError, or OverflowError for a writer past `PY_SSIZE_T_MAX`) is returned as is. The
digit loops write into the prepared buffer and are pure, so computing the characters
before calling `prep` changes no outcome; `decCore`'s own final length check is the
`assert(p == ...)` and is proven never to fire.

On the `_pylong` path (`size_a > 1000`, :2137-2145) `pylong_int_to_decimal_string`
(:2026-2088) returns the `str` itself when there is no writer (no preparation, :2077-2079),
and otherwise prepares the writer or bytes writer for its length (:2047-2050, :2058-2063).
A bytes writer receives each character cast to `char` (:2066-2069).
-/

namespace PyLean.LongObj

open PyLean PyLean.MathInt

/-- The object argument of the C entry points: `NULL`, an object that is not an int
(`PyLong_Check` false), or an int (exact, subclass or `bool`) of value `v`. An int object
holds the canonical digits of its value (type invariant). -/
inductive FmtArg where
  | null
  | other (tp : String)
  | int (v : Int)
  deriving DecidableEq, Repr

/-- The three targets of the workers: a new `str`, a `_PyUnicodeWriter`, a `PyBytesWriter`. -/
inductive FmtTarget where
  | str
  | writer
  | bytes
  deriving DecidableEq, Repr

/-- `if (a == NULL || !PyLong_Check(a)) { PyErr_BadInternalCall(); return -1; }` at `line`. -/
def fmtArgLong (line : Nat) : FmtArg → Py Long
  | .null => .error (badInternalCall line)
  | .other _ => .error (badInternalCall line)
  | .int v => .ok (.ofInt v)

/-- `long_to_decimal_string_internal(aa, p_output, writer, bytes_writer, bytes_str)`,
longobject.c:2096-2318, writing to target `t`. `pyl` is the `_pylong` call of
`pylong_int_to_decimal_string` (:2033-2046), `prep n` the target's preparation for `n`
characters. Order: argument check (:2113-2116), the pre-check (:2125-2135), the switch to
`_pylong` (:2137-2146) which prepares only a writer or bytes writer (:2047-2079), or
`decCore` (scratch `long_alloc`, digit loop, exact `strlen`, the exact limit check
:2207-2217) followed by the preparation of :2218-2239. -/
def decInternalT (pyl : Long → Py (List Char)) (prep : Nat → Py Unit) (lim : Nat)
    (t : FmtTarget) (a : FmtArg) : Py (List Char) :=
  fmtArgLong 2114 a >>= fun x =>
  decPreCheck lim x.ds.length >>= fun _ =>
  if x.ds.length > 1000 then
    pyl x >>= fun s =>
    (if t = .str then pure () else prep s.length) >>= fun _ =>
    pure s
  else
    decCore lim x >>= fun s =>
    prep s.length >>= fun _ =>
    pure s

/-- `long_format_binary(aa, base, alternate, p_output, writer, bytes_writer, bytes_str)`,
longobject.c:2335-2500: the argument check (:2349-2352), then `longFormatBinary` (the
size check :2376-2380, `sz` :2381-2388, the prefix :2389-2392 and the digit loop), with
the target prepared for `sz` characters (:2394-2412) whatever the target. -/
def binInternalT (prep : Nat → Py Unit) (a : FmtArg) (base : Nat) (alternate : Bool) :
    Py (List Char) :=
  fmtArgLong 2350 a >>= fun x =>
  longFormatBinary x base alternate >>= fun s =>
  prep s.length >>= fun _ =>
  pure s

/-- The dispatch shared by the three entry points: `if (base == 10)` the decimal worker,
else the binary one (:2507-2510, :2521-2526, :2537-2542). -/
def fmtWorker (pyl : Long → Py (List Char)) (prep : Nat → Py Unit) (lim : Nat)
    (t : FmtTarget) (a : FmtArg) (base : Nat) (alternate : Bool) : Py (List Char) :=
  if base = 10 then decInternalT pyl prep lim t a else binInternalT prep a base alternate

/-- `_PyLong_Format(obj, base)`, longobject.c:2503-2514: base 10 to
`long_to_decimal_string_internal`, any other base to `long_format_binary` with
`alternate = 1` (:2510); `err == -1` returns `NULL` (the error), else the new `str`. -/
def pyLongFormatR (pyl : Long → Py (List Char)) (prep : Nat → Py Unit) (lim : Nat)
    (a : FmtArg) (base : Nat) : Py (List Char) :=
  fmtWorker pyl prep lim .str a base true >>= fun s => pure s

/-- `_PyLong_FormatWriter(writer, obj, base, alternate)`, longobject.c:2517-2527: base 10
ignores `alternate`. `buf` is the writer's text before the call; on success `writer->pos`
has advanced past the new characters (:2307-2308, :2491-2492), on failure it is unchanged. -/
def pyLongFormatWriterR (pyl : Long → Py (List Char)) (prep : Nat → Py Unit) (lim : Nat)
    (buf : List Char) (a : FmtArg) (base : Nat) (alternate : Bool) : Py (List Char) :=
  fmtWorker pyl prep lim .writer a base alternate >>= fun s => pure (buf ++ s)

/-- The bytes a bytes writer receives for characters `s`: each one cast to `char`. -/
def fmtBytes (s : List Char) : List Nat := s.map (fun c => c.toNat % 256)

/-- `_PyLong_FormatBytesWriter(writer, str, obj, base, alternate)`, longobject.c:2530-2547:
`str2 = str` (:2536), the dispatch, `NULL` on failure (:2543-2544), else `str2` (:2546),
advanced past the new bytes (:2309-2310, :2493-2494). `buf` is the bytes before `str`; the
result is the bytes up to the returned pointer and that pointer as an offset. -/
def pyLongFormatBytesWriterR (pyl : Long → Py (List Char)) (prep : Nat → Py Unit) (lim : Nat)
    (buf : List Nat) (a : FmtArg) (base : Nat) (alternate : Bool) : Py (List Nat × Nat) :=
  fmtWorker pyl prep lim .bytes a base alternate >>= fun s =>
  pure (buf ++ fmtBytes s, buf.length + s.length)

/-! ## Closed forms -/

/-- The real `_pylong.int_to_decimal_string` as `long_to_decimal_string` calls it. -/
def pylReal (lim : Nat) : Long → Py (List Char) :=
  pylongIntToDecimalString (.ok ()) (pylongCallStr (fun n => longStrF 2 lim (Long.ofInt n)))

/-- `str(v)` under limit `lim`, longToDecimalString_eq. -/
def strSpec (lim : Nat) (v : Int) : Py (List Char) :=
  if sizeOf' v ≤ 1000 then
    if lim > 0 ∧ numDigits v > lim then .error (.valueError (limitToStrMsg lim))
    else .ok (decStr v)
  else
    if lim > 0 ∧ lim / 90 ≤ (sizeOf' v - 11) / 10 then
      .error (.valueError (limitToStrMsg lim))
    else .ok (decStr v)

/-- The text `long_format_binary` writes for `v`: the sign, the prefix, the digits. -/
def binSpec (v : Int) (base : Nat) (alt : Bool) : List Char :=
  (if v < 0 then ['-'] else []) ++
    (if alt then ['0', if base = 16 then 'x' else if base = 8 then 'o' else 'b'] else []) ++
    Nat.toDigits base v.natAbs

theorem longToDecimalWith_real (lim : Nat) (x : Long) :
    longToDecimalWith (pylReal lim) lim x = longToDecimalString lim x := rfl

theorem fmtArgLong_int (line : Nat) (v : Int) : fmtArgLong line (.int v) = .ok (.ofInt v) := rfl

theorem decInternalT_int (pyl : Long → Py (List Char)) (prep : Nat → Py Unit) (lim : Nat)
    (t : FmtTarget) (v : Int) :
    decInternalT pyl prep lim t (.int v) =
      (longToDecimalWith pyl lim (.ofInt v) >>= fun s =>
        (if sizeOf' v > 1000 ∧ t = .str then pure () else prep s.length) >>= fun _ => pure s) := by
  unfold decInternalT longToDecimalWith
  simp only [fmtArgLong_int, bindOk, length_ofInt]
  cases decPreCheck lim (sizeOf' v) with
  | error e => rfl
  | ok u =>
    simp only [bindOk]
    by_cases hs : sizeOf' v > 1000
    · simp only [if_pos hs, true_and]
      cases pyl (Long.ofInt v) with
      | error e => rfl
      | ok s => simp [bindOk, hs]
    · simp only [if_neg hs, false_and, if_false]
      cases decCore lim (Long.ofInt v) with
      | error e => rfl
      | ok s => simp [bindOk, hs]

theorem toInt_ofInt_neg (v : Int) : (Long.ofInt v).neg = decide (v < 0) := rfl

theorem binInternalT_int (prep : Nat → Py Unit) (v : Int) {base : Nat}
    (hb : base = 2 ∨ base = 8 ∨ base = 16) (alt : Bool) :
    binInternalT prep (.int v) base alt =
      if sizeOf' v > maxLongDigits then .error (.overflowError "int too large to format")
      else (prep (binSpec v base alt).length >>= fun _ => pure (binSpec v base alt)) := by
  unfold binInternalT
  simp only [fmtArgLong_int, bindOk]
  by_cases hsz : sizeOf' v > maxLongDigits
  · rw [if_pos hsz]
    have hne : (Long.ofInt v).ds.length ≠ 0 := by
      rw [length_ofInt]; have : 0 < maxLongDigits := by decide
      omega
    have hgt : (Long.ofInt v).ds.length > (ssizeMax - 3) / 30 := by
      rw [length_ofInt]; have : (ssizeMax - 3) / 30 = maxLongDigits := by decide
      omega
    unfold longFormatBinary
    simp only [if_neg hne, if_pos hgt]
    rfl
  · rw [if_neg hsz]
    have hs : (Long.ofInt v).ds.length ≤ maxLongDigits := by rw [length_ofInt]; omega
    have hn : Normal (Long.ofInt v).ds := normal_digitsOf _
    have hz : (Long.ofInt v).neg = true → (Long.ofInt v).ds ≠ [] := by
      intro h h0
      rw [toInt_ofInt_neg] at h
      have : v.natAbs = 0 := by
        have := congrArg val h0
        rw [val_ofInt] at this
        simpa using this
      have : v = 0 := Int.natAbs_eq_zero.1 this
      subst this
      simp at h
    rw [longFormatBinary_spec _ base alt hb (digitsOf_digits _) hn hz hs, val_ofInt,
      toInt_ofInt_neg]
    simp only [bindOk, binSpec, decide_eq_true_eq]

/-- The decimal worker with the real `_pylong`, on target `t`. -/
theorem decInternalT_real (prep : Nat → Py Unit) {lim : Nat} (hlim : ValidLimit lim)
    (t : FmtTarget) (v : Int) :
    decInternalT (pylReal lim) prep lim t (.int v) =
      (strSpec lim v >>= fun s =>
        (if sizeOf' v > 1000 ∧ t = .str then pure () else prep s.length) >>= fun _ => pure s) := by
  rw [decInternalT_int, longToDecimalWith_real, longToDecimalString_eq hlim]
  rfl

/-- What the worker for `base` writes for argument `a`, target `t`, alternate `alt`. -/
def fmtSpec (prep : Nat → Py Unit) (lim : Nat) (t : FmtTarget) (a : FmtArg) (base : Nat)
    (alt : Bool) : Py (List Char) :=
  match a with
  | .int v =>
    if base = 10 then
      strSpec lim v >>= fun s =>
        (if sizeOf' v > 1000 ∧ t = .str then pure () else prep s.length) >>= fun _ => pure s
    else if sizeOf' v > maxLongDigits then .error (.overflowError "int too large to format")
    else prep (binSpec v base alt).length >>= fun _ => pure (binSpec v base alt)
  | _ => .error (badInternalCall (if base = 10 then 2114 else 2350))

theorem worker_eq (prep : Nat → Py Unit) {lim : Nat} (hlim : ValidLimit lim) (t : FmtTarget)
    (a : FmtArg) {base : Nat} (hb : base = 2 ∨ base = 8 ∨ base = 10 ∨ base = 16) (alt : Bool) :
    fmtWorker (pylReal lim) prep lim t a base alt = fmtSpec prep lim t a base alt := by
  unfold fmtWorker
  by_cases h10 : base = 10
  · rw [if_pos h10]
    cases a with
    | null => simp only [fmtSpec, h10, if_true]; rfl
    | other tp => simp only [fmtSpec, h10, if_true]; rfl
    | int v => rw [decInternalT_real prep hlim t v]; simp only [fmtSpec, h10, if_true]
  · rw [if_neg h10]
    have hb' : base = 2 ∨ base = 8 ∨ base = 16 := by omega
    cases a with
    | null => simp only [fmtSpec, h10, if_false]; rfl
    | other tp => simp only [fmtSpec, h10, if_false]; rfl
    | int v => rw [binInternalT_int prep v hb' alt]; simp only [fmtSpec, h10, if_false]

/-- `_PyLong_Format(obj, base)` for every argument, every base the callers pass (2, 8, 10,
16: the documented precondition, `Py_UNREACHABLE()` otherwise at :2368), every limit
`sys.set_int_max_str_digits` accepts (`ValidLimit`, an interpreter-state invariant) and every
outcome of `PyUnicode_New`: `NULL` or a non-int is the SystemError of the worker's own line
(2114 in base 10, 2350 otherwise); base 10 is `str(v)` with its digit limit (`strSpec`,
also pinned by `longobj-str-exact`), with the new string allocated only on the C path; the
other bases are the sign, `0b`/`0o`/`0x` and the digits, or OverflowError past
`(PY_SSIZE_T_MAX - 3) / PyLong_SHIFT` digits, after `PyUnicode_New(sz)`. -/
def PyLongFormatExact : Prop :=
  ∀ (prep : Nat → Py Unit) (lim : Nat) (a : FmtArg) (base : Nat), ValidLimit lim →
    (base = 2 ∨ base = 8 ∨ base = 10 ∨ base = 16) →
    pyLongFormatR (pylReal lim) prep lim a base = fmtSpec prep lim .str a base true

theorem pyLongFormatExact_proven : PyLongFormatExact := by
  intro prep lim a base hlim hb
  unfold pyLongFormatR
  rw [worker_eq prep hlim .str a hb true]
  cases fmtSpec prep lim .str a base true <;> rfl

/-- `_PyLong_FormatWriter(writer, obj, base, alternate)`: the same characters appended to
the writer's text, `alternate` honoured only outside base 10, the writer always prepared
(also on the `_pylong` path), and the writer's text unchanged on every failure. With a
preparation that succeeds it agrees with `_PyLong_Format` whenever `alternate` is set or
the base is 10. -/
def PyLongFormatWriterExact : Prop :=
  (∀ (prep : Nat → Py Unit) (lim : Nat) (buf : List Char) (a : FmtArg) (base : Nat)
      (alt : Bool), ValidLimit lim → (base = 2 ∨ base = 8 ∨ base = 10 ∨ base = 16) →
    pyLongFormatWriterR (pylReal lim) prep lim buf a base alt =
      (fmtSpec prep lim .writer a base alt >>= fun s => pure (buf ++ s))) ∧
  ∀ (prep : Nat → Py Unit) (lim : Nat) (buf : List Char) (a : FmtArg) (base : Nat)
      (alt : Bool), ValidLimit lim → (base = 2 ∨ base = 8 ∨ base = 10 ∨ base = 16) →
    (∀ n, prep n = .ok ()) → (alt = true ∨ base = 10) →
    pyLongFormatWriterR (pylReal lim) prep lim buf a base alt =
      (pyLongFormatR (pylReal lim) prep lim a base >>= fun s => pure (buf ++ s))

theorem fmtSpec_alt (prep : Nat → Py Unit) (lim : Nat) (t : FmtTarget) (a : FmtArg)
    (alt : Bool) : fmtSpec prep lim t a 10 alt = fmtSpec prep lim t a 10 true := by
  cases a <;> rfl

theorem fmtSpec_target (prep : Nat → Py Unit) (hp : ∀ n, prep n = .ok ()) (lim : Nat)
    (t t' : FmtTarget) (a : FmtArg) (base : Nat) (alt : Bool) :
    fmtSpec prep lim t a base alt = fmtSpec prep lim t' a base alt := by
  cases a with
  | int v =>
    simp only [fmtSpec]
    by_cases h : base = 10
    · simp only [if_pos h]
      cases strSpec lim v with
      | error e => rfl
      | ok s =>
        simp only [bindOk]
        rw [show (if sizeOf' v > 1000 ∧ t = .str then pure () else prep s.length) = (.ok () : Py Unit) by
              split <;> simp [hp, pureOk],
            show (if sizeOf' v > 1000 ∧ t' = .str then pure () else prep s.length) = (.ok () : Py Unit) by
              split <;> simp [hp, pureOk]]
    · simp only [if_neg h]
  | _ => rfl

theorem pyLongFormatWriterExact_proven : PyLongFormatWriterExact := by
  refine ⟨fun prep lim buf a base alt hlim hb => ?_, fun prep lim buf a base alt hlim hb hp ha => ?_⟩
  · unfold pyLongFormatWriterR
    rw [worker_eq prep hlim .writer a hb alt]
  · unfold pyLongFormatWriterR
    rw [worker_eq prep hlim .writer a hb alt, pyLongFormatExact_proven prep lim a base hlim hb,
      fmtSpec_target prep hp lim .writer .str]
    rcases ha with ha | ha
    · subst ha; rfl
    · subst ha; rw [fmtSpec_alt]

/-- `_PyLong_FormatBytesWriter(writer, str, obj, base, alternate)`: the same characters,
each cast to `char`, written at `str`, and the returned pointer just past them; `NULL` (the
error) on every failure. With a preparation that succeeds the bytes are those of the
`_PyLong_FormatWriter` text for the same arguments. -/
def PyLongFormatBytesWriterExact : Prop :=
  (∀ (prep : Nat → Py Unit) (lim : Nat) (buf : List Nat) (a : FmtArg) (base : Nat)
      (alt : Bool), ValidLimit lim → (base = 2 ∨ base = 8 ∨ base = 10 ∨ base = 16) →
    pyLongFormatBytesWriterR (pylReal lim) prep lim buf a base alt =
      (fmtSpec prep lim .bytes a base alt >>= fun s =>
        pure (buf ++ fmtBytes s, buf.length + s.length))) ∧
  ∀ (prep : Nat → Py Unit) (lim : Nat) (a : FmtArg) (base : Nat) (alt : Bool),
    ValidLimit lim → (base = 2 ∨ base = 8 ∨ base = 10 ∨ base = 16) → (∀ n, prep n = .ok ()) →
    pyLongFormatBytesWriterR (pylReal lim) prep lim [] a base alt =
      (pyLongFormatWriterR (pylReal lim) prep lim [] a base alt >>= fun s =>
        pure (fmtBytes s, s.length))

theorem pyLongFormatBytesWriterExact_proven : PyLongFormatBytesWriterExact := by
  refine ⟨fun prep lim buf a base alt hlim hb => ?_, fun prep lim a base alt hlim hb hp => ?_⟩
  · unfold pyLongFormatBytesWriterR
    rw [worker_eq prep hlim .bytes a hb alt]
  · unfold pyLongFormatBytesWriterR pyLongFormatWriterR
    rw [worker_eq prep hlim .bytes a hb alt, worker_eq prep hlim .writer a hb alt,
      fmtSpec_target prep hp lim .bytes .writer]
    cases fmtSpec prep lim .writer a base alt with
    | error e => rfl
    | ok s => simp [bindOk, pureOk]

end PyLean.LongObj
