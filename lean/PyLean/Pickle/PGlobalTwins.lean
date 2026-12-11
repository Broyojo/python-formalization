import PyLean.Pickle.PGlobalProps

/-!
`save_global` (`Lib/pickle.py:1164-1227`) against its C twin `save_global`
(`Modules/_pickle.c:3937-4152`, 3.15.2) on two steps the twins write differently: choosing the
name, and turning an extension code into an opcode. Layered as in `Accel`: the broad agreement
is refuted, the narrowed one proven, so the excluded cases are on record.
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-! ## The name -/

/-- The Python name step (:1167-1170), with the `'.__' in name` test's `TypeError` for `None`. -/
def pyGlobalName (G : GEnv) (o : Nat) (name : Option (Nat × List Nat)) : PM (Nat × List Nat) := fun s =>
  let r0 : EStateM.Result PErr PS (Option (Nat × List Nat)) :=
    match name with
    | some n => .ok (some n) s
    | none =>
      match G.ga o "__qualname__" s with
      | .ok (some n) s1 => .ok (some n) s1
      | .ok none s1 => G.ga o "__name__" s1
      | .error e s1 => if G.isAttr e.exc then G.ga o "__name__" (dropErr e s1) else .error e s1
  match r0 with
  | .error e s1 => .error e s1
  | .ok none s1 => .error ⟨.typeError "argument of type 'NoneType' is not a container or iterable", [], []⟩ s1
  | .ok (some n) s1 => .ok n s1

/-- The C name step (`Modules/_pickle.c:3947-3960`): `PyObject_GetOptionalAttr(obj,
"__qualname__")` falls back to `obj.__name__` only when the attribute is missing (an
`AttributeError`), not when it is `None`; `get_dotted_path` (`PyUnicode_Split`, :2000-2003)
then refuses `None` with `TypeError('must be str, not NoneType')`. -/
def cGlobalName (G : GEnv) (o : Nat) (name : Option (Nat × List Nat)) : PM (Nat × List Nat) := fun s =>
  let r0 : EStateM.Result PErr PS (Option (Nat × List Nat)) :=
    match name with
    | some n => .ok (some n) s
    | none =>
      match G.ga o "__qualname__" s with
      | .ok v s1 => .ok v s1
      | .error e s1 => if G.isAttr e.exc then G.ga o "__name__" (dropErr e s1) else .error e s1
  match r0 with
  | .error e s1 => .error e s1
  | .ok none s1 => .error ⟨.typeError "must be str, not NoneType", [], []⟩ s1
  | .ok (some n) s1 => .ok n s1

/-- `G1` with object `13`, whose `__qualname__` is `None` and `__name__` `'C'` (a class whose
metaclass answers `None` for `__qualname__`). -/
def G2 : GEnv := { G1 svLog with
  ga := fun o a s =>
    if o = 13 then (if a = "__qualname__" then .ok none s else .ok (some (35, cs "C")) s)
    else (G1 svLog).ga o a s }

/-- The twins choose the same name or raise alike, for every object and environment. -/
def GlobalNameTwins : Prop :=
  ∀ (G : GEnv) (o : Nat) (name : Option (Nat × List Nat)) (s : PS), cGlobalName G o name s = pyGlobalName G o name s

/-- Refuted on 3.15.2 by a class whose metaclass answers `None` for `__qualname__`:
`pickle.dumps(C, 2)` raises `TypeError('must be str, not NoneType')`, `pickle._dumps(C, 2)` falls
back to `__name__` and writes `c__main__\nC\nq\x00`. -/
theorem globalNameTwins_refuted : ¬ GlobalNameTwins := by
  intro h
  have := congrArg rExc (h G2 13 none {})
  revert this
  decide +kernel

/-- Narrowed: when a name is given, or neither `__qualname__` nor `__name__` of the object
answers `None` (missing, a `str`, or raising), the twins agree. (A `None` `__name__` after a
missing `__qualname__` is a `TypeError` in both, with different texts.) -/
def GlobalNameTwinsNarrow : Prop :=
  ∀ (G : GEnv) (o : Nat) (name : Option (Nat × List Nat)) (s : PS),
    (name = none → ∀ (a : String) (t t' : PS), G.ga o a t ≠ .ok none t') →
    cGlobalName G o name s = pyGlobalName G o name s

theorem globalNameTwinsNarrow_proven : GlobalNameTwinsNarrow := by
  intro G o name s h
  cases name with
  | some n => rfl
  | none =>
    have h' := h rfl
    unfold cGlobalName pyGlobalName
    cases hq : G.ga o "__qualname__" s with
    | ok v s1 =>
      cases v with
      | none => exact absurd hq (h' _ _ s1)
      | some n => rfl
    | error e s1 =>
      simp only
      by_cases ha : G.isAttr e.exc = true
      · simp only [ha, if_true]
        cases hn : G.ga o "__name__" (dropErr e s1) with
        | ok v s2 =>
          cases v with
          | none => exact absurd hn (h' _ _ s2)
          | some n => rfl
        | error e2 s2 => rfl
      · simp only [ha]
        rfl

/-! ## Extension codes -/

/-- The C extension-code step (`Modules/_pickle.c:4001-4033`): `PyLong_AsLong` (an int past a C
`long` raises `OverflowError`); `code <= 0 || code > 0x7fffffff` raises
`RuntimeError('extension code %ld is out of range')`; then `EXT1`/`EXT2`/`EXT4` little-endian. -/
def cExtWrite (fw : FileW) (code : Int) : PM Unit := fun s =>
  if code < -9223372036854775808 ∨ code > 9223372036854775807 then
    .error ⟨.overflowError "Python int too large to convert to C long", [], []⟩ s
  else if code ≤ 0 ∨ code > 2147483647 then
    .error ⟨.named "RuntimeError" s!"extension code {code} is out of range", [], []⟩ s
  else if code ≤ 0xff then fWrite fw [oEXT1, code.toNat.toUInt8] s
  else if code ≤ 0xffff then fWrite fw (oEXT2 :: leBytes code.toNat 2) s
  else fWrite fw (oEXT4 :: leBytes code.toNat 4) s

/-- The twins write the same opcode, or raise alike, for every registered code. -/
def ExtCodeTwins : Prop := ∀ (fw : FileW) (code : Int) (s : PS), cExtWrite fw code s = extWrite fw code s

/-- Refuted on 3.15.2: a code of `-1` (or `2**31`) placed in `copyreg._extension_registry` is
`RuntimeError('extension code -1 is out of range')` in C and `struct.error("'B' format requires
0 <= number <= 255")` in Python. -/
theorem extCodeTwins_refuted : ¬ ExtCodeTwins := by
  intro h
  have := congrArg rExc (h logFw (-1) {})
  revert this
  decide +kernel

/-- Narrowed: for the codes `copyreg.add_extension` accepts (1 to `0x7fffffff`) and for 0 the
twins agree exactly (same bytes, same `RuntimeError`). -/
def ExtCodeTwinsNarrow : Prop :=
  ∀ (fw : FileW) (code : Int) (s : PS), 0 ≤ code → code ≤ 2147483647 → cExtWrite fw code s = extWrite fw code s

theorem extCodeTwinsNarrow_proven : ExtCodeTwinsNarrow := by
  intro fw code s h0 h1
  unfold cExtWrite extWrite
  have a : ¬ (code < -9223372036854775808 ∨ code > 9223372036854775807) := by omega
  rw [if_neg a]
  by_cases hz : code = 0
  · subst hz; rfl
  · have b : ¬ (code ≤ 0 ∨ code > 2147483647) := by omega
    have c : ¬ code < 0 := by omega
    have d : ¬ code > 2147483647 := by omega
    rw [if_neg b]
    by_cases e1 : code ≤ 255
    · simp [e1, c, hz]
    · simp [e1, d]

end PyLean.Pickle.P
