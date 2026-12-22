import PyLean.UnicodeObj.FromFormatArgSpec

/-!
The whole bodies of `unicode_from_format`, `PyUnicode_FromFormatV` and `PyUnicode_FromFormat`,
Objects/unicodeobject.c:3115-3192 (CPython 3.15.2), against the documented reading: the format is a
NUL-terminated ASCII string ("must correspond exactly to the format characters in the format
ASCII-encoded string"); every character but `%` is copied, every `%` starts a conversion specifier
(`argSpec`, FromFormatArgSpec.lean); the result is a `str` of the canonical kind of its characters.
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

theorem argSpec_suffix {t f' : List Nat} {args a' : List VArg} {s : Str}
    (h : argSpec t args = .ok (s, f', a')) : f' <:+ t := by
  have hw := fromFormatArgExact_proven {} t args winv_empty
  rw [h] at hw
  cases hm : fromFormatArg {} (37 :: t) args with
  | error e => rw [hm] at hw; exact absurd hw id
  | ok r =>
    obtain ⟨w', f'', a''⟩ := r
    rw [hm] at hw
    obtain ⟨-, -, he⟩ := hw
    have := (arg_inv winv_empty hm).2
    simp only [Prod.mk.injEq] at he
    rw [← he.1]
    exact this

/-- The text of a format (up to its NUL): a `%` starts a conversion specification, any other
character is itself. The first specification that fails ends it, with the text before it. -/
def fmtSpec (f : List Nat) (args : List VArg) : Str × Py Unit :=
  match f with
  | [] => ([], .ok ())
  | c :: t =>
    if c = 37 then
      match h : argSpec t args with
      | .error e => ([], .error e)
      | .ok (s, f', a') =>
        have : f'.length < (c :: t).length := by
          have := (argSpec_suffix h).length_le
          simp only [List.length_cons]
          omega
        let r := fmtSpec f' a'
        (s ++ r.1, r.2)
    else
      let r := fmtSpec t args
      (c :: r.1, r.2)
termination_by f.length

/-- `ValueError` for a non-ASCII byte of the format, unicodeobject.c:3128-3136, `0x%02x`. -/
def nonAsciiError (b : Nat) : PyExc :=
  .valueError ("PyUnicode_FromFormatV() expects an ASCII-encoded format string, " ++
    s!"got a non-ASCII byte: 0x{toLeanString (hexDigits 2 b)}")

/-- What `unicode_from_format` writes: the format is read up to its NUL; the first byte above 127
before it is `nonAsciiError`, before anything is written or any argument read; else `fmtSpec`. -/
def fromFormatSpec (format : Bytes) (args : List VArg) : Str × Py Unit :=
  match (cstrOf format).find? (· > 127) with
  | some b => ([], .error (nonAsciiError b))
  | none => fmtSpec (cstrOf format) args

/-- A run of the loop against a specification: the text appended, the writer's invariant, and the
same outcome. On failure the writer keeps what the directives before the failing one wrote, which
`PyUnicodeWriter_Format` relies on. -/
def LoopWrites (w : UWriter) (r : UWriter × Py Unit) (x : Str × Py Unit) : Prop :=
  r.1.text = w.text ++ x.1 ∧ WInv r.1 ∧ r.2 = x.2

theorem fmtSpec_nil (args : List VArg) : fmtSpec [] args = ([], .ok ()) := by
  rw [fmtSpec]

theorem fmtSpec_lit {c : Nat} (hc : c ≠ 37) (t : List Nat) (args : List VArg) :
    fmtSpec (c :: t) args = (c :: (fmtSpec t args).1, (fmtSpec t args).2) := by
  rw [fmtSpec]
  simp [hc]

theorem fmtSpec_pct (t : List Nat) (args : List VArg) :
    fmtSpec (37 :: t) args =
      match argSpec t args with
      | .error e => ([], .error e)
      | .ok (s, f', a') => (s ++ (fmtSpec f' a').1, (fmtSpec f' a').2) := by
  rw [fmtSpec]
  simp only [↓reduceIte]
  split <;> simp_all

theorem fmtSpec_chunk (args : List VArg) : ∀ (chunk rest : List Nat), (∀ c ∈ chunk, c ≠ 37) →
    fmtSpec (chunk ++ rest) args = (chunk ++ (fmtSpec rest args).1, (fmtSpec rest args).2) := by
  intro chunk
  induction chunk with
  | nil => intro rest _; simp
  | cons c t ih =>
    intro rest h
    rw [List.cons_append, fmtSpec_lit (h c List.mem_cons_self), ih rest (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

theorem ffDrop_takeWhile (p : Nat → Bool) : ∀ (l : List Nat), l.drop (l.takeWhile p).length = l.dropWhile p := by
  intro l
  induction l with
  | nil => rfl
  | cons c t ih =>
    by_cases h : p c = true
    · simp [List.takeWhile_cons, List.dropWhile_cons, h, ih]
    · simp [List.takeWhile_cons, List.dropWhile_cons, h]

theorem loop_writes : ∀ (fuel : Nat) (f : List Nat) (args : List VArg) (w : UWriter), WInv w →
    (∀ c ∈ f, c < 128) → f.length < fuel →
    LoopWrites w (fromFormatLoop fuel f args w) (fmtSpec f args) := by
  intro fuel
  induction fuel with
  | zero => intro f _ _ _ _ h; omega
  | succ fuel ih =>
    intro f args w hI hf hl
    cases f with
    | nil => rw [fmtSpec_nil]; exact ⟨by simp [fromFormatLoop], by simpa [fromFormatLoop] using hI, rfl⟩
    | cons c t =>
      by_cases hc : c = 37
      · subst hc
        simp only [fromFormatLoop, ↓reduceIte]
        rw [fmtSpec_pct]
        have hA := fromFormatArgExact_proven w t args hI
        revert hA
        cases hm : fromFormatArg w (37 :: t) args with
        | error e =>
          cases argSpec t args with
          | error e' => intro h; exact ⟨by simp, hI, by simp only [WritesA] at h; rw [h]⟩
          | ok _ => intro h; exact absurd h id
        | ok r =>
          obtain ⟨w', f', a'⟩ := r
          cases hs : argSpec t args with
          | error e' => intro h; exact absurd h id
          | ok r' =>
            obtain ⟨s, f'', a''⟩ := r'
            intro h
            obtain ⟨h1, h2, h3⟩ := h
            simp only [Prod.mk.injEq] at h3
            obtain ⟨rfl, rfl⟩ := h3
            have hsuf := (arg_inv hI hm).2
            have hlen := hsuf.length_le
            have := ih f' a' w' h2 (fun x hx => hf x (List.mem_cons_of_mem _ (hsuf.subset hx)))
              (by simp only [List.length_cons] at hl; omega)
            obtain ⟨k1, k2, k3⟩ := this
            exact ⟨by rw [k1, h1, List.append_assoc], k2, k3⟩
      · simp only [fromFormatLoop, hc, ↓reduceIte]
        have hne : (c :: t).takeWhile (· != 37) ≠ [] := by simp [List.takeWhile_cons, hc]
        have hlen : 0 < ((c :: t).takeWhile (· != 37)).length := List.length_pos_iff.2 hne
        have hsplit : c :: t = (c :: t).takeWhile (· != 37) ++ (c :: t).drop ((c :: t).takeWhile (· != 37)).length := by
          rw [ffDrop_takeWhile, List.takeWhile_append_dropWhile]
        have hnp : ∀ x ∈ (c :: t).takeWhile (· != 37), x ≠ 37 := by
          intro x hx
          have := ffTakeWhile_all (p := (· != 37)) (c :: t) x hx
          simpa using this
        have has : ∀ x ∈ (c :: t).takeWhile (· != 37), x < 128 :=
          fun x hx => hf x ((List.takeWhile_sublist _).subset hx)
        conv => rhs; rw [hsplit]
        rw [fmtSpec_chunk args _ _ hnp]
        have hdl : ((c :: t).drop ((c :: t).takeWhile (· != 37)).length).length < fuel := by
          have := congrArg List.length hsplit
          simp only [List.length_append] at this
          simp only [List.length_cons] at hl this
          omega
        have hI' : WInv (writeAsciiText w ((c :: t).takeWhile (· != 37))) := by
          rw [writeAscii_eq hI.capValue has]
          exact hI.expect _
        obtain ⟨k1, k2, k3⟩ := ih _ args _ hI' (fun x hx => hf x (List.mem_of_mem_drop hx)) hdl
        refine ⟨?_, k2, k3⟩
        rw [k1, writeAscii_text, List.append_assoc]

/-- `unicode_from_format` writes `fromFormatSpec`, for every writer, format and typed argument
list: the NUL ends the format, a non-ASCII byte before it is refused first, the loop ends (the fuel
of the model, `f.length + 1`, never runs out), literal text is copied, and a failure keeps the text
of the directives before it. -/
def UnicodeFromFormatExact : Prop :=
  ∀ (w : UWriter) (format : Bytes) (args : List VArg), WInv w →
    LoopWrites w (unicodeFromFormat w format args) (fromFormatSpec format args)

theorem unicodeFromFormatExact_proven : UnicodeFromFormatExact := by
  intro w format args hI
  unfold unicodeFromFormat fromFormatSpec
  dsimp only
  cases hfd : (cstrOf format).find? (· > 127) with
  | some b => exact ⟨by simp, hI, rfl⟩
  | none =>
    have hall : ∀ c ∈ cstrOf format, c < 128 := by
      intro c hc
      have := List.find?_eq_none.1 hfd c hc
      simp only [decide_eq_true_eq] at this
      omega
    exact loop_writes _ _ args w hI hall (by omega)

theorem loopWrites_unique {w : UWriter} {r : UWriter × Py Unit} {x y : Str × Py Unit}
    (h : LoopWrites w r x) (h' : LoopWrites w r y) : x = y := by
  obtain ⟨h1, -, h3⟩ := h
  obtain ⟨h1', -, h3'⟩ := h'
  have e := List.append_cancel_left (h1.symm.trans h1')
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only at e h3 h3'
  rw [e, ← h3, h3']

def FromFormatBy (spec : Bytes → List VArg → Str × Py Unit) : Prop :=
  ∀ (w : UWriter) (format : Bytes) (args : List VArg), WInv w →
    LoopWrites w (unicodeFromFormat w format args) (spec format args)

/-- What the model writes from an empty writer, to compare. -/
def modelOut (format : Bytes) (args : List VArg) : Str × Py Unit :=
  let r := unicodeFromFormat {} format args
  (r.1.text, r.2)

theorem fromFormatBy_out {spec : Bytes → List VArg → Str × Py Unit} (h : FromFormatBy spec)
    (format : Bytes) (args : List VArg) : spec format args = modelOut format args := by
  obtain ⟨h1, -, h3⟩ := h {} format args winv_empty
  simp only [modelOut, h1, h3]
  rfl

/-- Wrong: the whole buffer checked for ASCII, past the NUL. Witness `b'a\x00\xe9'`, `'a'` on
3.15.2. -/
def wfCheckAll (format : Bytes) (args : List VArg) : Str × Py Unit :=
  match format.find? (· > 127) with
  | some b => ([], .error (nonAsciiError b))
  | none => modelOut format args
/-- Wrong: the last non-ASCII byte named. Witness `b'\xe9\xff'`, `0xe9` on 3.15.2. -/
def wfLastByte (format : Bytes) (args : List VArg) : Str × Py Unit :=
  match ((cstrOf format).reverse).find? (· > 127) with
  | some b => ([], .error (nonAsciiError b))
  | none => modelOut format args
/-- Wrong: the specifiers run first and the ASCII check after them. Witness `b'%y\xe9'`, the
non-ASCII `ValueError` on 3.15.2. -/
def wfLateCheck (format : Bytes) (args : List VArg) : Str × Py Unit :=
  match modelOut ((cstrOf format).filter (· ≤ 127)) args with
  | (t, .error e) => (t, .error e)
  | r => match (cstrOf format).find? (· > 127) with
    | some b => ([], .error (nonAsciiError b))
    | none => r
/-- Wrong: a `%` at the end of the format copied (as before 3.12). Witness `b'abc%'`, `SystemError`
on 3.15.2. -/
def wfTrailingPct (format : Bytes) (args : List VArg) : Str × Py Unit :=
  let f := cstrOf format
  if f.getLast? = some 37 ∧ (f.dropLast.filter (· = 37)).length % 2 = 0 then
    let r := modelOut f.dropLast args
    (r.1 ++ [37], r.2)
  else modelOut format args

theorem unicodeFromFormat_rejects : ¬FromFormatBy wfCheckAll ∧ ¬FromFormatBy wfLastByte ∧
    ¬FromFormatBy wfLateCheck ∧ ¬FromFormatBy wfTrailingPct := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (fromFormatBy_out h [97, 0, 0xe9] []) (by decide +kernel)
  · exact absurd (fromFormatBy_out h [0xe9, 0xff] []) (by decide +kernel)
  · exact absurd (fromFormatBy_out h [37, 121, 0xe9] []) (by decide +kernel)
  · exact absurd (fromFormatBy_out h [97, 98, 99, 37] []) (by decide +kernel)

/-! ## `PyUnicode_FromFormatV` and `PyUnicode_FromFormat` -/

/-- The documented result: the text of `fromFormatSpec` as a `str` of its canonical kind, or the
exception (NULL) with nothing of the text. -/
def resultSpec (format : Bytes) (args : List VArg) : Py (Str × Kind) :=
  match fromFormatSpec format args with
  | (t, .ok ()) => .ok (t, canonicalKind t)
  | (_, .error e) => .error e

/-- `PyUnicode_FromFormatV` returns `resultSpec`, for every format and typed argument list. -/
def FromFormatVExact : Prop :=
  ∀ (format : Bytes) (args : List VArg), pyUnicodeFromFormatV format args = resultSpec format args

theorem fromFormatVExact_proven : FromFormatVExact := by
  intro format args
  obtain ⟨h1, h2, h3⟩ := unicodeFromFormatExact_proven {} format args winv_empty
  unfold pyUnicodeFromFormatV resultSpec
  revert h1 h2 h3
  cases unicodeFromFormat {} format args with
  | mk w r =>
    cases fromFormatSpec format args with
    | mk t r' =>
      intro h1 h2 h3
      simp only at h1 h2 h3
      subst h3
      cases r with
      | error e => rfl
      | ok u =>
        simp only [h2.finish, h1, List.nil_append]

/-- `PyUnicode_FromFormat` returns `resultSpec` too: its `va_list` is the argument list. -/
def FromFormatExact : Prop :=
  ∀ (format : Bytes) (args : List VArg), pyUnicodeFromFormat format args = resultSpec format args

theorem fromFormatExact_proven : FromFormatExact := by
  intro format args
  unfold pyUnicodeFromFormat
  exact fromFormatVExact_proven format args

/-- Wrong: the kind of the widest string argument, not of the text. Witness `x%.1U` of `'a€'`, an
ASCII `str` on 3.15.2. -/
def wvWidestArg (format : Bytes) (args : List VArg) : Py (Str × Kind) :=
  let m := args.foldl (fun m a => match a with | .obj (.str x) => max m (maxCharOf x) | _ => m) 0
  (pyUnicodeFromFormatV format args).map fun r => (r.1, kindOfMax (max (maxCharOf r.1) m))
/-- Wrong: the text before a failure returned. Witness `ab%yc`, `SystemError` on 3.15.2. -/
def wvPartial (format : Bytes) (args : List VArg) : Py (Str × Kind) :=
  let r := modelOut format args
  .ok (r.1, canonicalKind r.1)
/-- Wrong: the ASCII kind lost, Latin-1 for every narrow text. Witness `''`, ASCII on 3.15.2. -/
def wvNoAscii (format : Bytes) (args : List VArg) : Py (Str × Kind) :=
  (pyUnicodeFromFormatV format args).map fun r =>
    (r.1, if r.2 = .ascii then .ucs1 else r.2)
/-- Wrong: the arguments read from the end. Witness `%*.*d` of 5, 3, 7, `'  007'` on 3.15.2. -/
def wvReversed (format : Bytes) (args : List VArg) : Py (Str × Kind) :=
  pyUnicodeFromFormatV format args.reverse

theorem fromFormatV_rejects :
    ¬(∀ f a, pyUnicodeFromFormatV f a = wvWidestArg f a) ∧
    ¬(∀ f a, pyUnicodeFromFormatV f a = wvPartial f a) ∧
    ¬(∀ f a, pyUnicodeFromFormatV f a = wvNoAscii f a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h [120, 37, 46, 49, 85] [.obj (.str [97, 0x20ac])]) (by decide +kernel)
  · exact absurd (h [97, 98, 37, 121, 99] []) (by decide +kernel)
  · exact absurd (h [] []) (by decide +kernel)

theorem fromFormat_rejects :
    ¬(∀ f a, pyUnicodeFromFormat f a = wvReversed f a) ∧
    ¬(∀ f a, pyUnicodeFromFormat f a = wvPartial f a) ∧
    ¬(∀ f a, pyUnicodeFromFormat f a = wvWidestArg f a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h [37, 42, 46, 42, 100] [.int .int 5, .int .int 3, .int .int 7]) (by decide +kernel)
  · exact absurd (h [97, 98, 37, 121, 99] []) (by decide +kernel)
  · exact absurd (h [120, 37, 46, 49, 85] [.obj (.str [97, 0x20ac])]) (by decide +kernel)

end PyLean.UnicodeObj
