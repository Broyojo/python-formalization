import PyLean.TextLibs.StructFloat
import PyLean.TextLibs.StructFail
import PyLean.TextLibs.StructClose

/-!
Routines of Modules/_struct.c (CPython 3.15.2) stated one by one: the native `f` and the complex
codes as the values of their parts, native `P` for every object, and the items of the `iter_unpack`
iterator.
-/

namespace PyLean.TextLibs.Struct.Mend

open PyLean PyLean.TextLibs PyLean.TextLibs.Struct

/-! ## Unpacking `f`, `F`, `D` -/

/-- The double (its bits) with the value of the single `y` (its bits): sign `s`, exponent field `E`,
fraction `F`. A normal single moves its exponent by 896 and its fraction up 29 bits; a subnormal one,
`F * 2^-149` with top bit `k`, becomes the normal double; an infinity or a NaN keeps sign and
fraction. -/
def widen (y : Nat) : Nat :=
  let s := y / 2 ^ 31; let E := y / 2 ^ 23 % 256; let F := y % 2 ^ 23
  if E = 255 then s * 2 ^ 63 + 2047 * 2 ^ 52 + F * 2 ^ 29
  else if E ≠ 0 then s * 2 ^ 63 + (E + 896) * 2 ^ 52 + F * 2 ^ 29
  else if F = 0 then s * 2 ^ 63
  else s * 2 ^ 63 + (F.log2 + 874) * 2 ^ 52 + (F - 2 ^ F.log2) * 2 ^ (52 - F.log2)

/-- A signalling NaN: all exponent bits, a fraction that is not 0 and has its top bit clear. -/
def signalling (y : Nat) : Prop := y / 2 ^ 23 % 256 = 255 ∧ y % 2 ^ 23 ≠ 0 ∧ y % 2 ^ 23 < 2 ^ 22

instance (y : Nat) : Decidable (signalling y) := by unfold signalling; infer_instance

/-- The C cast `(double)x` on x86-64: the same value, a signalling NaN made quiet. -/
def widenQuiet (y : Nat) : Nat := if signalling y then widen y + 2 ^ 51 else widen y

/-- What `e->unpack` of this routine gives on the bytes `p`; the code, size and alignment of the
entry are those of the table, and the complex routines do not read them. -/
def un (f : UFn) (sz : Nat) : List Nat → Py SV := runUnpack ⟨[], sz, 0, f, .none⟩

/-- A complex from the bytes of its real part and, after them, those of its imaginary part. -/
def TwoParts (u : List Nat → Py SV) (n : Nat) (val : List Nat → Nat) : Prop :=
  ∀ re im rest : List Nat, re.length = n → im.length = n → (∀ b ∈ re ++ im, b < 256) →
    u (re ++ im ++ rest) = .ok (.cplx (val re) (val im))

/-- One line for each routine. -/
def UnpackPartsOf (nuF nuFC nuDC buFC buDC luFC luDC : List Nat → Py SV) : Prop :=
  (∀ p rest : List Nat, p.length = 4 → (∀ b ∈ p, b < 256) →
    nuF (p ++ rest) = .ok (.float (widenQuiet (leVal p)))) ∧
  TwoParts nuFC 4 (fun b => widenQuiet (leVal b)) ∧
  TwoParts nuDC 8 leVal ∧
  TwoParts buFC 4 (fun b => widen (beVal b)) ∧
  TwoParts buDC 8 beVal ∧
  TwoParts luFC 4 (fun b => widen (leVal b)) ∧
  TwoParts luDC 8 leVal

def UnpackParts : Prop :=
  UnpackPartsOf (un .nuFloat 4) (un .nuFloatComplex 8) (un .nuDoubleComplex 16)
    (un .buFloatComplex 8) (un .buDoubleComplex 16) (un .luFloatComplex 8) (un .luDoubleComplex 16)

theorem split_single (y : Nat) :
    y = y / 2 ^ 31 * 2 ^ 31 + y / 2 ^ 23 % 256 * 2 ^ 23 + y % 2 ^ 23 := by
  simp only [Nat.reducePow]; omega

theorem sub_split {F : Nat} (h : F ≠ 0) (hF : F < 2 ^ 23) :
    F.log2 < 23 ∧ F - 2 ^ F.log2 < 2 ^ F.log2 ∧ 2 ^ F.log2 + (F - 2 ^ F.log2) = F := by
  have h1 := Nat.log2_self_le h
  have h2 : F < 2 ^ (F.log2 + 1) := Nat.lt_log2_self
  have h3 : F.log2 < 23 := (Nat.log2_lt h).2 hF
  rw [Nat.pow_succ] at h2
  exact ⟨h3, by omega, by omega⟩

theorem unpack4_widen (y : Nat) (hy : y < 2 ^ 32) : pyFloatUnpack4Bits y = widen y := by
  have hs : y / 2 ^ 31 < 2 := by simp only [Nat.reducePow] at *; omega
  have hE : y / 2 ^ 23 % 256 < 256 := Nat.mod_lt _ (by decide)
  have hF : y % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have he := split_single y
  unfold widen
  generalize y / 2 ^ 31 = s at *
  generalize y / 2 ^ 23 % 256 = E at *
  generalize y % 2 ^ 23 = F at *
  dsimp only
  subst he
  by_cases h1 : E = 255
  · rw [if_pos h1, h1, float_top s F hs hF]
  · rw [if_neg h1]
    by_cases h2 : E = 0
    · rw [if_neg (by simp [h2])]
      subst h2
      by_cases h3 : F = 0
      · subst h3; simp only [if_true, Nat.zero_mul, Nat.add_zero]; exact float_zero s hs
      · rw [if_neg h3]
        obtain ⟨a, b, c⟩ := sub_split h3 hF
        have := float_sub s F.log2 (F - 2 ^ F.log2) hs a b
        rw [c] at this
        simpa using this
    · rw [if_pos h2, float_normal s E F hs (by omega) (by omega) hF]

theorem cast_widen (y : Nat) (hy : y < 2 ^ 32) : castFloatToDouble y = widenQuiet y := by
  have hu := unpack4_widen y hy
  have hs : y / 2 ^ 31 < 2 := by simp only [Nat.reducePow] at *; omega
  have hf := f32_fields (y / 2 ^ 31) (y / 2 ^ 23 % 256) (y % 2 ^ 23) hs (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide))
  rw [← split_single y] at hf
  obtain ⟨h1, h2, h3⟩ := hf
  have hb : y &&& 2 ^ 22 = 0 ↔ y % 2 ^ 23 < 2 ^ 22 := by
    rw [and_two_pow_zero]
    simp only [Nat.reducePow]
    omega
  have hn : f32.isNaN y = true ↔ y / 2 ^ 23 % 256 = 255 ∧ y % 2 ^ 23 ≠ 0 := by
    simp [Fmt.isNaN, f32_expMax, h2, h3]
  unfold widenQuiet
  rw [← hu]
  unfold pyFloatUnpack4Bits
  by_cases h : signalling y
  · rw [if_pos h]
    have hc : f32.isNaN y = true ∧ y &&& 2 ^ 22 = 0 := ⟨hn.2 ⟨h.1, h.2.1⟩, hb.2 h.2.2⟩
    dsimp only
    rw [if_pos hc]
    have : 2 ^ 51 ≤ castFloatToDouble y := by
      unfold castFloatToDouble
      dsimp only
      rw [if_pos hc.1]
      exact Nat.le_trans Nat.left_le_or (Nat.le_add_left _ _)
    omega
  · rw [if_neg h]
    have hc : ¬ (f32.isNaN y = true ∧ y &&& 2 ^ 22 = 0) := fun hc =>
      h ⟨(hn.1 hc.1).1, (hn.1 hc.1).2, hb.1 hc.2⟩
    dsimp only
    rw [if_neg hc]

theorem leVal_bound : ∀ p : List Nat, (∀ b ∈ p, b < 256) → leVal p < 256 ^ p.length
  | [], _ => by simp [leVal]
  | b :: bs, h => by
    have h1 := h b (by simp)
    have h2 := leVal_bound bs fun c hc => h c (by simp [hc])
    simp only [leVal, List.length_cons, Nat.pow_succ]
    omega

theorem leVal4 (p : List Nat) (hl : p.length = 4) (h : ∀ b ∈ p, b < 256) : leVal p < 2 ^ 32 := by
  have := leVal_bound p h
  rw [hl] at this
  simpa using this

theorem beVal4 (p : List Nat) (hl : p.length = 4) (h : ∀ b ∈ p, b < 256) : beVal p < 2 ^ 32 := by
  have := leVal4 p.reverse (by simpa using hl) fun b hb => h b (List.mem_reverse.1 hb)
  rwa [leVal_eq_beVal_reverse, List.reverse_reverse] at this

theorem parts_take (n : Nat) (re im rest : List Nat) (h1 : re.length = n) (h2 : im.length = n) :
    (re ++ im ++ rest).take n = re ∧ ((re ++ im ++ rest).drop n).take n = im := by
  subst h1
  constructor
  · simp [List.append_assoc]
  · rw [List.append_assoc, List.drop_left, ← h2, List.take_left]

theorem unpackParts_proven : UnpackParts := by
  refine ⟨fun p rest hl hb => ?_, fun re im rest h1 h2 hb => ?_, fun re im rest h1 h2 hb => ?_,
    fun re im rest h1 h2 hb => ?_, fun re im rest h1 h2 hb => ?_, fun re im rest h1 h2 hb => ?_,
    fun re im rest h1 h2 hb => ?_⟩
  · have : (p ++ rest).take 4 = p := by rw [← hl, List.take_left]
    simp only [un, runUnpack, this, cast_widen _ (leVal4 p hl hb)]
  all_goals
    obtain ⟨e1, e2⟩ := parts_take _ re im rest h1 h2
    have b1 : ∀ b ∈ re, b < 256 := fun b h => hb b (by simp [h])
    have b2 : ∀ b ∈ im, b < 256 := fun b h => hb b (by simp [h])
    simp only [un, runUnpack, List.drop_zero, e1, e2]
  · rw [cast_widen _ (leVal4 re h1 b1), cast_widen _ (leVal4 im h2 b2)]
  · rw [unpack4_widen _ (beVal4 re h1 b1), unpack4_widen _ (beVal4 im h2 b2)]
  · rw [unpack4_widen _ (leVal4 re h1 b1), unpack4_widen _ (leVal4 im h2 b2)]

/-- `1.5` as a single, little-endian; a signalling NaN; `1.0` and `2.0` as doubles. -/
def b15 : List Nat := [0, 0, 0xc0, 0x3f]
def bSnan : List Nat := [1, 0, 0x80, 0x7f]
def b1 : List Nat := [0, 0, 0, 0, 0, 0, 0xf0, 0x3f]
def b2 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0x40]

/-- `f` always `0.0` (the review's). -/
theorem fZero_wrong (a b c d e f) : ¬ UnpackPartsOf (fun _ => .ok (.float 0)) a b c d e f :=
  fun h => absurd (h.1 b15 [] rfl (by decide)) (by decide +kernel)
/-- `f` that keeps a signalling NaN, as the standard routine does. -/
theorem fKeeps_wrong (a b c d e f) : ¬ UnpackPartsOf (un .luFloat 4) a b c d e f :=
  fun h => absurd (h.1 bSnan [] rfl (by decide)) (by decide +kernel)
/-- `F` always `0j` (the review's). -/
theorem fcZero_wrong (a b c d e f) : ¬ UnpackPartsOf a (fun _ => .ok (.cplx 0 0)) b c d e f :=
  fun h => absurd (h.2.1 b15 b15 [] rfl rfl (by decide)) (by decide +kernel)
/-- The imaginary part before the real one, in both byte orders (the review's). -/
theorem swapped_wrong (a b c d e) : ¬ UnpackPartsOf a b c d
    (fun p => un .buDoubleComplex 16 ((p.drop 8).take 8 ++ p.take 8)) e
    (fun p => un .luDoubleComplex 16 ((p.drop 8).take 8 ++ p.take 8)) :=
  fun h => absurd (h.2.2.2.2.1 b1.reverse b2.reverse [] rfl rfl (by decide)) (by decide +kernel)
/-- The real part twice. -/
theorem realTwice_wrong (a b c d e f) : ¬ UnpackPartsOf a b
    (fun p => un .nuDoubleComplex 16 (p.take 8 ++ p.take 8)) c d e f :=
  fun h => absurd (h.2.2.1 b1 b2 [] rfl rfl (by decide)) (by decide +kernel)
/-- `>F` read in little-endian order. -/
theorem order_wrong (a b c d e f) : ¬ UnpackPartsOf a b c (un .luFloatComplex 8) d e f :=
  fun h => absurd (h.2.2.2.1 b15 b15 [] rfl rfl (by decide)) (by decide +kernel)
/-- The native `F` in the little-endian entry: it makes a signalling NaN quiet. -/
theorem native_wrong (a b c d e f) : ¬ UnpackPartsOf a b c d e (un .nuFloatComplex 8) f :=
  fun h => absurd (h.2.2.2.2.2.1 bSnan b15 [] rfl rfl (by decide)) (by decide +kernel)

/-! ## Packing `F`, `D` -/

/-- What `PyComplex_AsCComplex(v)` gives (`none`: it raises), for each kind of object: a `complex` is
itself; an object with `__complex__` is what that returns, and its exception counts; anything else
is `PyFloat_AsDouble(v)` with imaginary part `0.0`. -/
def Parts : SV → Option (Nat × Nat)
  | .cplx re im => some (re, im)
  | .obj o => match o.cplx with
    | some (.ok z) => some z
    | some (.error _) => none
    | none => (asDouble (.obj o)).map fun x => (x, 0)
  | v => (asDouble v).map fun x => (x, 0)

/-- What `e->pack` of this routine writes for `v`. -/
def pk (f : PFn) (sz : Nat) : SV → Py (List Nat) := runPack ⟨[], sz, 0, .none, f⟩

/-- The bytes of the real part and then those of the imaginary one, each as `one`, the routine of the
real code, writes the float; the first part that raises ends it. An object that is no complex gives
`struct.error`. -/
def PackTwo (p : SV → Py (List Nat)) (one : SV → Py (List Nat)) : Prop :=
  ∀ v, (Parts v = none → p v = .error (structErr "required argument is not a complex")) ∧
    ∀ re im, Parts v = some (re, im) →
      (∀ e, one (.float re) = .error e → p v = .error e) ∧
      (∀ a, one (.float re) = .ok a →
        (∀ e, one (.float im) = .error e → p v = .error e) ∧
        (∀ b, one (.float im) = .ok b → p v = .ok (a ++ b)))

/-- One line for each routine; the parts of a `D` are the 8 bytes of the double. -/
def PackPartsOf (npDC bpFC bpDC lpFC lpDC : SV → Py (List Nat)) : Prop :=
  PackTwo npDC (fun v => match v with | .float x => .ok (leBytes 8 x) | _ => .error notFloat) ∧
  PackTwo bpFC (pk .bpFloat 4) ∧
  PackTwo bpDC (fun v => match v with | .float x => .ok (leBytes 8 x).reverse | _ => .error notFloat) ∧
  PackTwo lpFC (pk .lpFloat 4) ∧
  PackTwo lpDC (fun v => match v with | .float x => .ok (leBytes 8 x) | _ => .error notFloat)

def PackParts : Prop :=
  PackPartsOf (pk .npDoubleComplex 16) (pk .bpFloatComplex 8) (pk .bpDoubleComplex 16)
    (pk .lpFloatComplex 8) (pk .lpDoubleComplex 16)

theorem parts_eq (v : SV) : asCComplex v = Parts v := by
  cases v with
  | obj o =>
    obtain ⟨i, f, c, t, r⟩ := o
    cases c with
    | none => rfl
    | some r => cases r <;> rfl
  | _ => rfl

theorem packParts_proven : PackParts := by
  refine ⟨fun v => ⟨fun h => ?_, fun re im h => ?_⟩, fun v => ⟨fun h => ?_, fun re im h => ?_⟩,
    fun v => ⟨fun h => ?_, fun re im h => ?_⟩, fun v => ⟨fun h => ?_, fun re im h => ?_⟩,
    fun v => ⟨fun h => ?_, fun re im h => ?_⟩⟩
  all_goals
    rw [← parts_eq] at h
    simp only [pk, runPack, packFCStd, packDCStd, packFloatStd, asDouble, h, notComplex]
  case refine_4 | refine_8 =>
    cases pyFloatPack4Bits re <;> cases pyFloatPack4Bits im <;>
      simp [bind, Except.bind, pure, Except.pure]
  all_goals simp [ordered]

/-- `1+2j`. -/
def c12 : SV := .cplx 0x3ff0000000000000 0x4000000000000000

/-- The imaginary part first, in both byte orders (the review's). -/
theorem packSwapped_wrong (a b c) : ¬ PackPartsOf a b
    (fun v => (pk .bpDoubleComplex 16 v).map fun p => p.drop 8 ++ p.take 8) c
    (fun v => (pk .lpDoubleComplex 16 v).map fun p => p.drop 8 ++ p.take 8) :=
  fun h => absurd ((((h.2.2.1 c12).2 _ _ rfl).2 _ rfl).2 _ rfl) (by decide +kernel)
/-- All the bytes reversed, which exchanges the parts. -/
theorem allReversed_wrong (a b c d) : ¬ PackPartsOf a b
    (fun v => (pk .lpDoubleComplex 16 v).map List.reverse) c d :=
  fun h => absurd ((((h.2.2.1 c12).2 _ _ rfl).2 _ rfl).2 _ rfl) (by decide +kernel)
/-- Zero bytes for every complex (`0j`, the review's). -/
theorem packZero_wrong (a b c d) : ¬ PackPartsOf (fun _ => .ok (List.replicate 16 0)) a b c d :=
  fun h => absurd ((((h.1 c12).2 _ _ rfl).2 _ rfl).2 _ rfl) (by decide +kernel)
/-- The exception of `__complex__` let through. -/
theorem packLets_wrong (a b c d) : ¬ PackPartsOf
    (fun v => match v with
      | .obj ⟨_, _, some (.error e), _, _⟩ => .error e
      | v => pk .npDoubleComplex 16 v) a b c d :=
  fun h => absurd ((h.1 (.obj { cplx := some (.error (.keyError "k")) })).1 rfl) (by decide)
/-- An imaginary part too large for a single dropped instead of `OverflowError`. -/
theorem packNoOvf_wrong (a b c d) : ¬ PackPartsOf a b c
    (fun v => match Parts v with
      | some (re, _) => pk .lpFloatComplex 8 (.cplx re 0) | none => .error notComplex) d := by
  intro h
  have := ((h.2.2.2.1 (.cplx 0 0x7fe0000000000000)).2 _ _ rfl).2 [0, 0, 0, 0] (by decide +kernel)
  exact absurd (this.1 (.overflowError "float too large to pack with f format") (by decide +kernel))
    (by decide +kernel)

/-! ## `P` -/

/-- `np_void_p` for every object: an int, or the int that `__index__` returns, from `-2**63` to
`2**64 - 1` as 8 bytes, a negative one modulo `2**64`; `OverflowError` below and above, with two
texts; the exception of `__index__`; `struct.error` for an object without it. -/
def PackPOf (p : SV → Py (List Nat)) : Prop :=
  ∀ v : SV,
    (∀ n : Int, getPylong v = .ok n →
      (0 ≤ n → n < 2 ^ 64 → p v = .ok (leBytes 8 n.toNat)) ∧
      (-(2 ^ 63) ≤ n → n < 0 → p v = .ok (leBytes 8 (n + 2 ^ 64).toNat)) ∧
      (2 ^ 64 ≤ n → p v = .error (.overflowError "Python int too large to convert to C unsigned long")) ∧
      (n < -(2 ^ 63) → p v = .error (.overflowError "Python int too large to convert to C long"))) ∧
    (∀ e, getPylong v = .error e → p v = .error e)

/-- `get_pylong` (:112-134), which the first and last clause read, by kind of object. -/
def IndexOfV : Prop :=
  (∀ n, getPylong (.int n) = .ok n ∧ getPylong (.index n) = .ok n) ∧
  (∀ o r, o.index = some r → getPylong (.obj o) = r) ∧
  (∀ o, o.index = none → getPylong (.obj o) = .error (structErr "required argument is not an integer")) ∧
  (∀ x, getPylong (.float x) = .error (structErr "required argument is not an integer")) ∧
  (∀ b, getPylong (.bytes b) = .error (structErr "required argument is not an integer")) ∧
  (∀ t, getPylong (.other t) = .error (structErr "required argument is not an integer"))

def PackP : Prop := PackPOf (pk .npVoidP 8) ∧ IndexOfV

theorem packP_proven : PackP := by
  refine ⟨fun v => ⟨fun n h => ⟨fun a b => ?_, fun a b => ?_, fun a => ?_, fun a => ?_⟩, fun e h => ?_⟩, ?_⟩
  · have h1 : ¬ n < 0 := by omega
    have h2 : ¬ (n < 0 ∨ n > ulongMax) := by unfold ulongMax; omega
    have h3 : n % 2 ^ (8 * 8) = n := Int.emod_eq_of_lt a (by simpa using b)
    simp only [pk, runPack, h, bind, Except.bind, if_neg h1, asC, if_neg h2, pure, Except.pure, twos, h3]
  · have h2 : ¬ (n < longMin ∨ n > longMax) := by unfold longMin longMax; omega
    have h3 : n % 2 ^ (8 * 8) = n + 2 ^ 64 := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    simp only [pk, runPack, h, bind, Except.bind, if_pos b, asC, if_neg h2, pure, Except.pure, twos, h3]
  · have h1 : ¬ n < 0 := by omega
    have h2 : n < 0 ∨ n > ulongMax := by unfold ulongMax; omega
    simp only [pk, runPack, h, bind, Except.bind, if_neg h1, asC, if_pos h2]
  · have h1 : n < 0 := by omega
    have h2 : n < longMin ∨ n > longMax := by unfold longMin; omega
    simp only [pk, runPack, h, bind, Except.bind, if_pos h1, asC, if_pos h2]
  · simp only [pk, runPack, h, bind, Except.bind]
  · refine ⟨fun n => ⟨rfl, rfl⟩, fun o r h => ?_, fun o h => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ <;>
      obtain ⟨i, f, c, t, q⟩ := o <;> simp only at h <;> subst h <;> rfl

/-- The low 64 bits of any int (the review's). -/
theorem low64_wrong : ¬ PackPOf (fun v => (getPylong v).map (twos 8)) :=
  fun h => absurd (((h (.int (2 ^ 64))).1 _ rfl).2.2.1 (by decide)) (by decide +kernel)
/-- No negative ints, as for `N`. -/
theorem noNegative_wrong : ¬ PackPOf (fun v => match getPylong v with
    | .ok n => if n < 0 then .error (.overflowError "Python int too large to convert to C unsigned long")
      else pk .npVoidP 8 v
    | .error e => .error e) :=
  fun h => absurd (((h (.int (-1))).1 _ rfl).2.1 (by decide) (by decide)) (by decide +kernel)
/-- `struct.error` for whatever `__index__` raises. -/
theorem indexError_wrong : ¬ PackPOf (fun v => match getPylong v with
    | .ok _ => pk .npVoidP 8 v
    | .error _ => .error (structErr "required argument is not an integer")) :=
  fun h => absurd ((h (.obj { index := some (.error (.keyError "k")) })).2 _ rfl) (by decide)
/-- `struct.error` outside the range, as for `Q`. -/
theorem rangeIsError_wrong : ¬ PackPOf (fun v => match pk .npVoidP 8 v with
    | .error (.overflowError _) => .error (structErr "int too large to convert") | r => r) :=
  fun h => absurd (((h (.int (2 ^ 64))).1 _ rfl).2.2.1 (by decide)) (by decide +kernel)

/-! ## The items of `iter_unpack` -/

/-- The iterator after `k` calls of `next`. -/
def after (next : SObj → UIter → UIter × Py (Option (List SV))) (s : SObj) (buf : List Nat) : Nat → UIter
  | 0 => { buf }
  | k + 1 => (next s (after next s buf k)).1

/-- `next(it)` for the iterator `s.iter_unpack(buf)`, call by call: call `k`, from 0, below
`len(buf) / size` gives what `s.unpack_from(buf, k * size)` gives and moves the index by `size`; every
later call is `StopIteration`, and the first of them lets the `Struct` and the buffer go. -/
def IterItemsOf (next : SObj → UIter → UIter × Py (Option (List SV))) : Prop :=
  ∀ (s : SObj) (buf : List Nat), 0 < s.sSize → buf.length % s.sSize = 0 → buf.length < 2 ^ 63 →
    ∀ k, (k < buf.length / s.sSize →
        after next s buf k = { live := true, buf, index := k * s.sSize } ∧
        (next s (after next s buf k)).2 = (structUnpackFrom s buf ((k * s.sSize : Nat) : Int)).map some) ∧
      (buf.length / s.sSize ≤ k → (next s (after next s buf k)).2 = .ok none ∧
        (after next s buf (k + 1)).live = false)

def IterItems : Prop := IterItemsOf iterNextU

theorem unpackFrom_at (s : SObj) (buf : List Nat) (i : Nat) (h : i + s.sSize ≤ buf.length)
    (hl : buf.length < 2 ^ 63) :
    structUnpackFrom s buf (i : Int) = sUnpackInternal s (buf.drop i) := by
  have h1 : ¬ ((i : Int) < longMin ∨ (i : Int) > longMax) := by unfold longMin longMax; omega
  have h2 : ¬ ((i : Int) < 0) := by omega
  have h3 : ¬ ((buf.length : Int) - i < s.sSize) := by omega
  simp only [structUnpackFrom, ssizeArg, if_neg h1, bind, Except.bind, if_neg h2, pure, Except.pure,
    if_neg h3, Int.toNat_natCast]

theorem iterItems_proven : IterItems := by
  intro s buf hs hm hl
  have hd : buf.length = buf.length / s.sSize * s.sSize := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)).symm
  generalize hN : buf.length / s.sSize = N at hd
  have fit : ∀ k, k < N → k * s.sSize + s.sSize ≤ buf.length := by
    intro k hk
    have := Nat.mul_le_mul_right s.sSize (show k + 1 ≤ N from hk)
    rw [Nat.succ_mul] at this
    omega
  have step : ∀ k, k ≤ N → after iterNextU s buf k = { live := true, buf, index := k * s.sSize } := by
    intro k
    induction k with
    | zero => intro _; simp [after]
    | succ k ih =>
      intro hk
      have hf := fit k hk
      have g1 : ¬ k * s.sSize ≥ buf.length := by omega
      have g2 : ¬ k * s.sSize + s.sSize > buf.length := by omega
      simp only [after, ih (by omega), iterNextU, Bool.not_true, Bool.false_eq_true, if_false, if_neg g1,
        if_neg g2]
      split <;> simp [Nat.succ_mul]
  have dead : ∀ j, (iterNextU s (after iterNextU s buf (N + j))).2 = .ok none ∧
      (after iterNextU s buf (N + j + 1)).live = false := by
    intro j
    induction j with
    | zero =>
      have g : N * s.sSize ≥ buf.length := by omega
      simp [after, step N (Nat.le_refl _), iterNextU, g]
    | succ j ih =>
      have h2 := ih.2
      have e : N + (j + 1) = N + j + 1 := by omega
      rw [e]
      constructor
      · simp [iterNextU, h2]
      · show (iterNextU s (after iterNextU s buf (N + j + 1))).1.live = false
        simp [iterNextU, h2]
  intro k
  refine ⟨fun hk => ⟨step k (by omega), ?_⟩, fun hk => ?_⟩
  · have hf := fit k hk
    have g1 : ¬ k * s.sSize ≥ buf.length := by omega
    have g2 : ¬ k * s.sSize + s.sSize > buf.length := by omega
    rw [step k (by omega), unpackFrom_at s buf _ hf hl]
    simp only [iterNextU, Bool.not_true, Bool.false_eq_true, if_false, if_neg g1, if_neg g2]
    cases sUnpackInternal s (List.drop (k * s.sSize) buf) <;> rfl
  · have := dead (k - N)
    rwa [show N + (k - N) = k by omega] at this

/-- `Struct('B')`. -/
def sB : SObj := match prepareS ['B'.toNat] with | .ok s => s | .error _ => default

/-- Always the first item (the right number of tuples, the review's). -/
theorem sameItem_wrong : ¬ IterItemsOf (fun s it =>
    match iterNextU s it with
    | (it', .ok (some _)) => (it', (sUnpackInternal s it.buf).map some)
    | r => r) :=
  fun h => absurd ((h sB [1, 2] (by decide +kernel) (by decide +kernel) (by decide) 1).1 (by decide +kernel)).2
    (by decide +kernel)
/-- From the end to the start. -/
theorem backwards_wrong : ¬ IterItemsOf (fun s it =>
    match iterNextU s it with
    | (it', .ok (some _)) =>
      (it', (sUnpackInternal s (it.buf.drop (it.buf.length - it.index - s.sSize))).map some)
    | r => r) :=
  fun h => absurd ((h sB [1, 2] (by decide +kernel) (by decide +kernel) (by decide) 0).1 (by decide +kernel)).2
    (by decide +kernel)
/-- One item short. -/
theorem short_wrong : ¬ IterItemsOf (fun s it =>
    if it.index + s.sSize ≥ it.buf.length then ({ it with live := false }, .ok none) else iterNextU s it) :=
  fun h => absurd ((h sB [1, 2] (by decide +kernel) (by decide +kernel) (by decide) 1).1 (by decide +kernel)).2
    (by decide +kernel)
/-- Starts again after the end. -/
theorem restarts_wrong : ¬ IterItemsOf (fun s it =>
    if it.index ≥ it.buf.length then ({ it with index := 0 }, .ok none) else iterNextU s it) :=
  fun h => absurd ((h sB [1, 2] (by decide +kernel) (by decide +kernel) (by decide) 2).2 (by decide +kernel)).2
    (by decide +kernel)

end PyLean.TextLibs.Struct.Mend
