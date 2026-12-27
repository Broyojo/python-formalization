import PyLean.CoreLibs.UuidMod.Obj

/-! The class `UUID`: what the constructor accepts and gives, the state, the comparisons and the properties. -/

namespace PyLean.CoreLibs.UuidMod

open PyLean PyLean.CoreLibs.Cli

/-! ### Version and variant -/

/-- The fields of RFC 9562, section 4: 48 bits, the version, 12 bits, the variant, 62 bits. -/
def rfc : List Nat := [48, 4, 12, 2, 62]
/-- `v` with the version `n` and the variant of the RFC, all other bits as they were. -/
def stamp (v n : Nat) : Nat := pk rfc [bits v 80 48, n, bits v 64 12, 2, bits v 0 62]
theorem split_rfc (v : Nat) (h : v < 2 ^ 128) : v = pk rfc [bits v 80 48, bits v 76 4, bits v 64 12, bits v 62 2, bits v 0 62] := by
  simp only [pk, rfc, List.sum_cons, List.sum_nil, bits]; omega
theorem pow_shift (n k : Nat) : n <<< k = n * 2 ^ k := Nat.shiftLeft_eq n k
theorem clear_pk : clearFlags = pk rfc [0, 15, 0, 3, 0] := by decide
theorem variant_pk : 0x8000000000000000 = pk rfc [0, 0, 0, 2, 0] := by decide
theorem version_pk (n : Nat) : n <<< 76 = pk rfc [0, n, 0, 0, 0] := by simp [pow_shift, pk, rfc]
theorem fits_rfc (v : Nat) (n m : Nat) (hn : n < 2 ^ 4) (hm : m < 2 ^ 2) : Fits rfc [bits v 80 48, n, bits v 64 12, m, bits v 0 62] :=
  ⟨bits_lt _ _ _, hn, bits_lt _ _ _, hm, bits_lt _ _ _, trivial⟩
theorem fits5 {a b c d e : Nat} (h1 : a < 2 ^ 48) (h2 : b < 2 ^ 4) (h3 : c < 2 ^ 12) (h4 : d < 2 ^ 2) (h5 : e < 2 ^ 62) : Fits rfc [a, b, c, d, e] :=
  ⟨h1, h2, h3, h4, h5, trivial⟩
theorem cleared (v : Nat) (h : v < 2 ^ 128) : andNot v clearFlags = pk rfc [bits v 80 48, 0, bits v 64 12, 0, bits v 0 62] := by
  have e := split_rfc v h
  have := pk_andNot rfc [bits v 80 48, bits v 76 4, bits v 64 12, bits v 62 2, bits v 0 62] [0, 15, 0, 3, 0]
    (fits_rfc v _ _ (bits_lt _ _ _) (bits_lt _ _ _)) (fits5 (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [← e, ← clear_pk] at this
  rw [this]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, andNot_zero, andNot_ones 4 _ (bits_lt _ _ _), show (15 : Nat) = 2 ^ 4 - 1 from rfl,
    show (3 : Nat) = 2 ^ 2 - 1 from rfl, andNot_ones 2 _ (bits_lt _ _ _)]
theorem stamp_eq (v n : Nat) (h : v < 2 ^ 128) (hn : n < 2 ^ 4) : (andNot v clearFlags ||| 0x8000000000000000) ||| (n <<< 76) = stamp v n := by
  rw [cleared v h, variant_pk, version_pk]
  rw [pk_or rfc _ _ (fits_rfc v 0 0 (by decide) (by decide)) (fits5 (by decide) (by decide) (by decide) (by decide) (by decide))]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or]
  rw [pk_or rfc _ _ (fits_rfc v 0 2 (by decide) (by decide)) (fits5 (by decide) hn (by decide) (by decide) (by decide))]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or, stamp]
theorem flags_eq (v n : Nat) (h : v < 2 ^ 128) (hn : n < 2 ^ 4) : andNot v clearFlags ||| flags n = stamp v n := by
  rw [← stamp_eq v n h hn, flags, Nat.or_assoc, Nat.or_comm (n <<< 76), show (0x8000 <<< 48 : Nat) = 0x8000000000000000 from rfl]
theorem stamp_lt (v n : Nat) (hn : n < 2 ^ 4) : stamp v n < 2 ^ 128 := pk_lt rfc _ (fits_rfc v n 2 hn (by decide))
theorem intMax_eq : (intMax : Int) = 2 ^ 128 - 1 := by decide

/-! ### The constructor -/

def fieldChecks : List (Nat × String) := [(32, "field 1 out of range (need a 32-bit value)"), (16, "field 2 out of range (need a 16-bit value)"),
  (16, "field 3 out of range (need a 16-bit value)"), (8, "field 4 out of range (need an 8-bit value)"), (8, "field 5 out of range (need an 8-bit value)"),
  (48, "field 6 out of range (need a 48-bit value)")]
/-- What `UUID(...)` does, for any arguments. `f` is the function. -/
structure IsInit (f : Args → Py UUID) : Prop where
  /-- Not exactly one of the five arguments. -/
  count : ∀ a, a.given ≠ 1 → f a = .error (.typeError msgCount)
  /-- An int: the range is checked before the version; a version replaces six bits. -/
  int : ∀ (v : Int) (n : Option Int) (s : Safe), f { int := some v, version := n, safe := s } =
    if v < 0 ∨ v ≥ 2 ^ 128 then .error (.valueError msgRange) else match n with
      | none => .ok ⟨v, s⟩
      | some n => if n < 1 ∨ n > 8 then .error (.valueError "illegal version number") else .ok ⟨stamp v.toNat n.toNat, s⟩
  /-- A str: without `urn:`, then without `uuid:`, then without the braces at its ends, then without dashes it has 32 characters, and is what `int(_, 16)` takes;
  the rest is as for the int. -/
  hex : ∀ (h : PStr) (n : Option Int) (s : Safe), f { hex := some h, version := n, safe := s } =
    if (cleanHex h).length = 32 then hexInt (cleanHex h) >>= fun v => f { int := some v, version := n, safe := s }
    else .error (.valueError "badly formed hexadecimal UUID string")
  bytes : ∀ (b : Bytes) (n : Option Int) (s : Safe), f { bytes := some (.bytes b), version := n, safe := s } =
    if b.length = 16 then f { int := some (fromBytes b), version := n, safe := s } else .error (.valueError "bytes is not a 16-char string")
  bytesLe : ∀ (b : Bytes) (n : Option Int) (s : Safe), f { bytesLe := some (.bytes b), version := n, safe := s } =
    if b.length = 16 then f { int := some (fromBytes (swapLe b)), version := n, safe := s } else .error (.valueError "bytes_le is not a 16-char string")
  /-- Another object than bytes: its `len()`, and if that is 16 its repr in an AssertionError. -/
  other : ∀ (l : Py Nat) (r : Py String) (n : Option Int) (s : Safe),
    f { bytes := some (.other l r), version := n, safe := s } =
      (l >>= fun l => if l = 16 then r >>= fun r => .error (.assertionError r) else .error (.valueError "bytes is not a 16-char string")) ∧
    f { bytesLe := some (.other l r), version := n, safe := s } =
      l >>= fun l => if l = 16 then r >>= fun r => .error (.assertionError r) else .error (.valueError "bytes_le is not a 16-char string")
  /-- Six ints: the first one that does not fit is named; else they are the fields of the int. -/
  fields : ∀ (l : List Int) (n : Option Int) (s : Safe), f { fields := some l, version := n, safe := s } =
    if l.length = 6 then match (l.zip fieldChecks).find? fun p => p.1 < 0 ∨ p.1 ≥ 2 ^ p.2.1 with
      | some p => .error (.valueError p.2.2)
      | none => f { int := some (pk [32, 16, 16, 8, 8, 48] (l.map Int.toNat)), version := n, safe := s }
    else .error (.valueError "fields is not a 6-tuple")

theorem init_int (v : Int) (n : Option Int) (s : Safe) : init { int := some v, version := n, safe := s } =
    if v < 0 ∨ v ≥ 2 ^ 128 then .error (.valueError msgRange) else match n with
      | none => .ok ⟨v, s⟩
      | some n => if n < 1 ∨ n > 8 then .error (.valueError "illegal version number") else .ok ⟨stamp v.toNat n.toNat, s⟩ := by
  have hm := intMax_eq
  simp only [init, Args.given, Option.isSome, argInt, bind, Except.bind]
  rw [if_neg (by simp)]
  by_cases h : 0 ≤ v ∧ v ≤ intMax
  · rw [if_neg (by simpa using h), if_neg (by omega)]
    cases n with
    | none => rfl
    | some n =>
      dsimp only
      by_cases g : 1 ≤ n ∧ n ≤ 8
      · rw [if_neg (by simpa using g), if_neg (by omega), stamp_eq _ _ (by omega) (by omega)]; rfl
      · rw [if_pos g, if_pos (by omega)]
  · rw [if_pos h, if_pos (by omega)]
/-- Every other argument is an int, or an exception. -/
theorem init_one (a : Args) (h : a.given = 1) : init a = argInt a >>= fun v => init { int := some v, version := a.version, safe := a.safe } := by
  unfold init
  rw [if_neg (by simpa using h)]
  congr 1
theorem fields_int (a b c d e f : Int) : fieldsInt [a, b, c, d, e, f] =
    match ([a, b, c, d, e, f].zip fieldChecks).find? fun p => p.1 < 0 ∨ p.1 ≥ 2 ^ p.2.1 with
      | some p => .error (.valueError p.2.2)
      | none => .ok (pk [32, 16, 16, 8, 8, 48] ([a, b, c, d, e, f].map Int.toNat)) := by
  have key : ∀ (v : Int) (w : Nat) (msg : String), inWidth v w msg = if v < 0 ∨ v ≥ 2 ^ w then .error (.valueError msg) else .ok () := by
    intro v w msg
    unfold inWidth
    by_cases h : v < 0 ∨ v ≥ 2 ^ w
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  simp only [fieldsInt, key, fieldChecks, List.zip_cons_cons, List.zip_nil_left, List.find?_cons, List.find?_nil]
  by_cases h1 : a < 0 ∨ a ≥ 2 ^ 32
  · simp only [h1, decide_true, decide_false, ite_true, ite_false, bind, Except.bind]
  by_cases h2 : b < 0 ∨ b ≥ 2 ^ 16
  · simp only [h1, h2, decide_true, decide_false, ite_true, ite_false, bind, Except.bind]
  by_cases h3 : c < 0 ∨ c ≥ 2 ^ 16
  · simp only [h1, h2, h3, decide_true, decide_false, ite_true, ite_false, bind, Except.bind]
  by_cases h4 : d < 0 ∨ d ≥ 2 ^ 8
  · simp only [h1, h2, h3, h4, decide_true, decide_false, ite_true, ite_false, bind, Except.bind]
  by_cases h5 : e < 0 ∨ e ≥ 2 ^ 8
  · simp only [h1, h2, h3, h4, h5, decide_true, decide_false, ite_true, ite_false, bind, Except.bind]
  by_cases h6 : f < 0 ∨ f ≥ 2 ^ 48
  · simp only [h1, h2, h3, h4, h5, h6, decide_true, decide_false, ite_true, ite_false, bind, Except.bind]
  simp only [h1, h2, h3, h4, h5, h6, decide_false, ite_false, bind, Except.bind, pure, Except.pure]
  congr 2
  let W := [32, 16, 16, 8, 8, 48]
  have w1 : a.toNat <<< 96 = pk W [a.toNat, 0, 0, 0, 0, 0] := by simp [pow_shift, pk, W]
  have w2 : b.toNat <<< 80 = pk W [0, b.toNat, 0, 0, 0, 0] := by simp [pow_shift, pk, W]
  have w3 : c.toNat <<< 64 = pk W [0, 0, c.toNat, 0, 0, 0] := by simp [pow_shift, pk, W]
  have w4 : ((d.toNat <<< 8) ||| e.toNat) <<< 48 = pk W [0, 0, 0, d.toNat, e.toNat, 0] := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega)]; simp only [pow_shift, pk, W, List.sum_cons, List.sum_nil]; omega
  have w5 : f.toNat = pk W [0, 0, 0, 0, 0, f.toNat] := by simp [pk, W]
  rw [w1, w2, w3, w4]
  conv => lhs; rw [w5]
  have F : ∀ a b c d e f : Nat, a < 2 ^ 32 → b < 2 ^ 16 → c < 2 ^ 16 → d < 2 ^ 8 → e < 2 ^ 8 → f < 2 ^ 48 → Fits W [a, b, c, d, e, f] :=
    fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => ⟨h1, h2, h3, h4, h5, h6, trivial⟩
  rw [pk_or W _ _ (F _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (F _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or]
  rw [pk_or W _ _ (F _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (F _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or]
  rw [pk_or W _ _ (F _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (F _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or]
  rw [pk_or W _ _ (F _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (F _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or, List.map_cons, List.map_nil]
  rfl
theorem init_is : IsInit init where
  count a h := by unfold init; rw [if_pos h]
  int := init_int
  hex h n s := by
    rw [init_one _ rfl]
    simp only [argInt]
    by_cases g : (cleanHex h).length = 32
    · rw [if_neg (by simpa using g), if_pos g]
    · rw [if_pos g, if_neg g]; rfl
  bytes b n s := by
    rw [init_one _ rfl]
    simp only [argInt, BArg.len, BArg.get, bind, Except.bind]
    by_cases g : b.length = 16
    · rw [if_neg (by simpa using g), if_pos g]; rfl
    · rw [if_pos g, if_neg g]
  bytesLe b n s := by
    rw [init_one _ rfl]
    simp only [argInt, BArg.len, BArg.get, bind, Except.bind]
    by_cases g : b.length = 16
    · rw [if_neg (by simpa using g), if_pos g]; rfl
    · rw [if_pos g, if_neg g]
  other l r n s := by
    constructor <;> rw [init_one _ rfl] <;> simp only [argInt, BArg.len, BArg.get, bind, Except.bind] <;> cases l with
    | error e => rfl
    | ok l =>
      dsimp only
      by_cases g : l = 16
      · rw [if_neg (by simpa using g), if_pos g]; cases r <;> rfl
      · rw [if_pos g, if_neg g]
  fields l n s := by
    rw [init_one _ rfl]
    simp only [argInt]
    by_cases g : l.length = 6
    · match l, g with
      | [a, b, c, d, e, f], g =>
        rw [if_pos g, fields_int]
        split <;> rfl
    · rw [if_neg g]
      have : fieldsInt l = .error (.valueError "fields is not a 6-tuple") := by
        unfold fieldsInt
        split
        · exact absurd rfl g
        · rfl
      rw [this]; rfl
theorem init_unique (f : Args → Py UUID) (h : IsInit f) : ∀ a, f a = init a := by
  have hi : ∀ v n s, f { int := some v, version := n, safe := s } = init { int := some v, version := n, safe := s } := fun v n s => by
    rw [h.int, init_int]
  intro a
  by_cases g : a.given = 1
  · obtain ⟨hex, bytes, bytesLe, fields, int, n, s⟩ := a
    cases hex <;> cases bytes <;> cases bytesLe <;> cases fields <;> cases int <;> first
      | (exfalso; revert g; simp [Args.given]; done)
      | exact hi _ _ _
      | (rw [h.fields, init_is.fields]; simp only [hi]; done)
      | (rename_i b; cases b with
          | bytes b => first | (rw [h.bytes, init_is.bytes]; simp only [hi]; done) | (rw [h.bytesLe, init_is.bytesLe]; simp only [hi]; done)
          | other l r => first | (rw [(h.other l r n s).1, (init_is.other l r n s).1]; done) | (rw [(h.other l r n s).2, (init_is.other l r n s).2]; done))
      | (rw [h.hex, init_is.hex]; simp only [hi]; done)
  · rw [h.count a g, init_is.count a g]
def InitRow : Prop := IsInit init ∧ ∀ f, IsInit f → ∀ a, f a = init a
theorem initRow_proven : InitRow := ⟨init_is, init_unique⟩

/-- `_from_int`: as `UUID(int=v)`, but a value out of range is an AssertionError with its repr. -/
def FromIntRow : Prop := ∀ v : Int, (0 ≤ v ∧ v < 2 ^ 128 → fromInt v = .ok ⟨v, .unknown⟩ ∧ fromInt v = init { int := some v }) ∧
  (¬ (0 ≤ v ∧ v < 2 ^ 128) → fromInt v = .error (.assertionError (toString v)))
theorem fromIntRow_proven : FromIntRow := by
  have hm := intMax_eq
  refine fun v => ⟨fun h => ?_, fun h => ?_⟩
  · have : fromInt v = .ok ⟨v, .unknown⟩ := by unfold fromInt; rw [if_pos (by omega)]
    refine ⟨this, ?_⟩
    rw [this, init_int, if_neg (by omega)]
  · unfold fromInt; rw [if_neg (by omega)]
theorem fromInt_nat (v : Nat) (h : v < 2 ^ 128) : fromInt v = .ok ⟨v, .unknown⟩ := ((fromIntRow_proven v).1 (by omega)).1

/-! ### State, comparisons, hash -/

/-- `is_safe` is in the dict only if it is not unknown. The dict of a UUID gives its slots back; a missing int is a KeyError and changes nothing; a value
that is none of 0, -1 and None is a ValueError, after the int has been set; a missing one is `unknown`. -/
def StateRow : Prop :=
  (∀ (n : Int) (s : Safe), getState ⟨n, s⟩ = ⟨some n, match s with | .safe => some (some 0) | .notSafe => some (some (-1)) | .unknown => none⟩) ∧
  (∀ (u : UUID) o, setState (getState u) o = (.ok (), (some u.int, some u.safe))) ∧
  (∀ s o, setState ⟨none, s⟩ o = (.error (.keyError "'int'"), o)) ∧
  (∀ n o, setState ⟨some n, none⟩ o = (.ok (), (some n, some .unknown))) ∧
  ∀ n v (o : Option Int × Option Safe), (∀ s : Safe, v = s.value → setState ⟨some n, some v⟩ o = (.ok (), (some n, some s))) ∧
    ((∀ s : Safe, v ≠ s.value) → setState ⟨some n, some v⟩ o = (.error (.valueError (showOpt v ++ " is not a valid SafeUUID")), (some n, o.2)))
theorem stateRow_proven : StateRow := by
  refine ⟨fun n s => by cases s <;> rfl, ?_, fun s o => rfl, fun n o => rfl, fun n v o => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨n, s⟩ o; cases s <;> rfl
  · rintro s rfl; cases s <;> rfl
  · have h1 := h .safe; have h2 := h .notSafe; have h3 := h .unknown
    simp only [Safe.value] at h1 h2 h3
    simp only [setState, Safe.of, if_neg h1, if_neg h2, if_neg h3]
/-- Against another UUID each comparison is that of the ints, and against anything else NotImplemented. `is_safe` has no part in it. -/
def CompareRow : Prop := ∀ (a b : Int) (s t : Safe),
  (eq ⟨a, s⟩ (some ⟨b, t⟩) = some true ↔ a = b) ∧ (lt ⟨a, s⟩ (some ⟨b, t⟩) = some true ↔ a < b) ∧ (gt ⟨a, s⟩ (some ⟨b, t⟩) = some true ↔ b < a) ∧
  (le ⟨a, s⟩ (some ⟨b, t⟩) = some true ↔ a ≤ b) ∧ (ge ⟨a, s⟩ (some ⟨b, t⟩) = some true ↔ b ≤ a) ∧
  (∀ f ∈ [eq, lt, gt, le, ge], f ⟨a, s⟩ (some ⟨b, t⟩) ≠ none ∧ f ⟨a, s⟩ none = none) ∧
  toInt ⟨a, s⟩ = a ∧ hash ⟨a, s⟩ = intHash a ∧ (eq ⟨a, s⟩ (some ⟨b, t⟩) = some true → hash ⟨a, s⟩ = hash ⟨b, t⟩) ∧
  (0 ≤ a → hash ⟨a, s⟩ = a % (2 ^ 61 - 1)) ∧ ∀ name, setAttr ⟨a, s⟩ name = .error (.typeError "UUID objects are immutable")
theorem compareRow_proven : CompareRow := by
  intro a b s t
  refine ⟨by simp [eq, cmp], by simp [lt, cmp], by simp [gt, cmp], by simp [le, cmp], by simp [ge, cmp], ?_, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [eq, lt, gt, le, ge, cmp]
  · intro h; simp only [eq, cmp, Option.some.injEq, decide_eq_true_eq] at h; subst h; rfl
  · intro h
    obtain ⟨n, rfl⟩ : ∃ n : Nat, a = n := ⟨a.toNat, by omega⟩
    show intHash n = _
    unfold intHash
    dsimp only
    cases n with
    | zero => decide
    | succ n =>
      rw [show ((n + 1 : Nat) : Int).sign = 1 from rfl, Int.one_mul, Int.natAbs_natCast]
      rw [if_neg (by omega)]; omega

/-! ### Properties -/

theorem shift_div (x : Int) (k : Nat) : x >>> k = x / 2 ^ k := by rw [Int.shiftRight_eq_div_pow]; simp
/-- `n` bits from the bit `lo` on, for any int. -/
def ibits (x : Int) (lo n : Nat) : Int := x / 2 ^ lo % 2 ^ n
theorem band_bits (x : Int) (lo n : Nat) : (band (x >>> lo) (2 ^ n - 1) : Int) = ibits x lo n := by rw [band_ones, shift_div]; rfl
/-- The six integer fields are the bits 96 up, 80-95, 64-79, 56-63, 48-55 and 0-47 of the int, for any int; `clock_seq` is the bits 48-61; `fields` is the tuple. -/
def FieldsRow : Prop := ∀ (x : Int) (s : Safe), let u : UUID := ⟨x, s⟩
  timeLow u = x / 2 ^ 96 ∧ timeMid u = ibits x 80 16 ∧ timeHiVersion u = ibits x 64 16 ∧ clockSeqHiVariant u = ibits x 56 8 ∧ clockSeqLow u = ibits x 48 8 ∧
  node u = ibits x 0 48 ∧ clockSeq u = ibits x 48 14 ∧ fields u = [x / 2 ^ 96, ibits x 80 16, ibits x 64 16, ibits x 56 8, ibits x 48 8, ibits x 0 48]
theorem fieldsRow_proven : FieldsRow := by
  intro x s
  have h1 : timeLow ⟨x, s⟩ = x / 2 ^ 96 := shift_div x 96
  have h2 : timeMid ⟨x, s⟩ = ibits x 80 16 := band_bits x 80 16
  have h3 : timeHiVersion ⟨x, s⟩ = ibits x 64 16 := band_bits x 64 16
  have h4 : clockSeqHiVariant ⟨x, s⟩ = ibits x 56 8 := band_bits x 56 8
  have h5 : clockSeqLow ⟨x, s⟩ = ibits x 48 8 := band_bits x 48 8
  have h6 : node ⟨x, s⟩ = ibits x 0 48 := by
    show (band x (2 ^ 48 - 1) : Int) = _
    rw [band_ones]; simp [ibits]
  have h7 : clockSeq ⟨x, s⟩ = ibits x 48 14 := by
    unfold clockSeq
    rw [h5, h4]
    have a := band_ones (ibits x 56 8) 6
    generalize hA : band (ibits x 56 8) (2 ^ 6 - 1) = A at a
    show ((A <<< 8 ||| (ibits x 48 8).toNat : Nat) : Int) = _
    have hb : (ibits x 48 8).toNat < 2 ^ 8 := by unfold ibits; omega
    rw [← Nat.shiftLeft_add_eq_or_of_lt hb, pow_shift]
    unfold ibits at a ⊢
    omega
  exact ⟨h1, h2, h3, h4, h5, h6, h7, by unfold fields; rw [h1, h2, h3, h4, h5, h6]⟩

/-- The variant is told by the bits 63, 62 and 61 of the int, up to the first zero; the version is the bits 76-79, for the variant of the RFC only. -/
def VariantRow : Prop := ∀ (x : Int) (s : Safe), let u : UUID := ⟨x, s⟩
  (variant u = .ncs ↔ ibits x 63 1 = 0) ∧ (variant u = .rfc ↔ ibits x 62 2 = 2) ∧ (variant u = .microsoft ↔ ibits x 61 3 = 6) ∧ (variant u = .future ↔ ibits x 61 3 = 7) ∧
  (ibits x 62 2 = 2 → version u = some (ibits x 76 4)) ∧ (ibits x 62 2 ≠ 2 → version u = none)
theorem variantRow_proven : VariantRow := by
  intro x s
  have b1 : band x (0x8000 <<< 48) = 0 ↔ x / 2 ^ 63 % 2 = 0 := band_bit x 63
  have b2 : band x (0x4000 <<< 48) = 0 ↔ x / 2 ^ 62 % 2 = 0 := band_bit x 62
  have b3 : band x (0x2000 <<< 48) = 0 ↔ x / 2 ^ 61 % 2 = 0 := band_bit x 61
  have key : (variant ⟨x, s⟩ = .ncs ↔ ibits x 63 1 = 0) ∧ (variant ⟨x, s⟩ = .rfc ↔ ibits x 62 2 = 2) ∧ (variant ⟨x, s⟩ = .microsoft ↔ ibits x 61 3 = 6) ∧
      (variant ⟨x, s⟩ = .future ↔ ibits x 61 3 = 7) := by
    unfold variant ibits
    simp only [b1, b2, b3]
    split
    · simp; omega
    · split
      · simp; omega
      · split <;> simp <;> omega
  have hv : (band (x >>> 76) 0xf : Int) = ibits x 76 4 := band_bits x 76 4
  refine ⟨key.1, key.2.1, key.2.2.1, key.2.2.2, fun h => ?_, fun h => ?_⟩
  · unfold version; rw [if_pos (key.2.1.2 h), hv]
  · unfold version; rw [if_neg (fun e => h (key.2.1.1 e))]
/-- `time`: for version 6 the first 48 bits and the 12 after the version, in this order; for version 7 the first 48 bits; for all others, whatever the variant is, the
12 bits after the version, then the bits 80-95, then the first 32. -/
def TimeRow : Prop := ∀ (x : Int) (s : Safe), let u : UUID := ⟨x, s⟩
  (version u = some 6 → time u = x / 2 ^ 80 * 2 ^ 12 + ibits x 64 12) ∧ (version u = some 7 → time u = x / 2 ^ 80) ∧
  (0 ≤ x → x < 2 ^ 128 → version u ≠ some 6 → version u ≠ some 7 → time u = ibits x 64 12 * 2 ^ 48 + ibits x 80 16 * 2 ^ 32 + ibits x 96 32)
theorem bor_low (x : Int) (k m : Nat) (h : m < 2 ^ k) : bor (x * 2 ^ k) m = x * 2 ^ k + m := by
  have hp := Nat.two_pow_pos k
  cases x with
  | ofNat a =>
    have : (Int.ofNat a * 2 ^ k : Int) = Int.ofNat (a * 2 ^ k) := by simp
    rw [this]; simp only [bor]
    rw [← pow_shift, ← Nat.shiftLeft_add_eq_or_of_lt h]; simp
  | negSucc n =>
    obtain ⟨q, hq⟩ : ∃ q, 2 ^ k = q + 1 := ⟨2 ^ k - 1, by omega⟩
    have e : (Int.negSucc n * 2 ^ k : Int) = Int.negSucc (n * 2 ^ k + (2 ^ k - 1)) := by
      have h2 : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by simp
      rw [Int.negSucc_eq, Int.negSucc_eq, ← h2, Int.neg_mul, Int.add_mul]
      have : ((n * 2 ^ k + (2 ^ k - 1) : Nat) : Int) = (n : Int) * (2 ^ k : Nat) + (2 ^ k : Nat) - 1 := by
        rw [Int.natCast_add, Int.natCast_mul]; omega
      rw [this]; omega
    rw [e]; simp only [bor]
    have : andNot (n * 2 ^ k + (2 ^ k - 1)) (0 * 2 ^ k + m) = n * 2 ^ k + (2 ^ k - 1 - m) := by
      rw [andNot_split _ _ _ _ _ (by omega) h, andNot_zero]
      congr 1
      unfold andNot
      rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, show 2 ^ k - 1 - m = 2 ^ k - (m + 1) by omega, Nat.testBit_two_pow_sub_succ h]
      by_cases g : i < k
      · simp [g]
      · have : m.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [g, this]
    rw [Nat.zero_mul, Nat.zero_add] at this
    rw [this, Int.negSucc_eq, Int.negSucc_eq]
    have := Int.natCast_add (n * 2 ^ k) (2 ^ k - 1)
    omega
theorem timeRow_proven : TimeRow := by
  intro x s
  obtain ⟨_, hm, _⟩ := fieldsRow_proven x s
  have h12 : (band (x >>> 64) 0x0fff : Int) = ibits x 64 12 := band_bits x 64 12
  refine ⟨fun h => ?_, fun h => ?_, fun h0 h1 h6 h7 => ?_⟩
  · unfold time; rw [if_pos h, hm]
    dsimp only
    generalize band (x >>> 64) 0x0fff = L at h12
    have hL : L < 2 ^ 12 := by unfold ibits at h12; omega
    have hM : (ibits x 80 16).toNat < 2 ^ 16 := by unfold ibits; omega
    have a : (x >>> 96) <<< 28 = (x / 2 ^ 96 * 2 ^ 12) * 2 ^ 16 := by rw [shift_div, Int.shiftLeft_eq]; simp; omega
    have b : (x >>> 96) <<< 28 = x / 2 ^ 96 * 2 ^ 28 := by rw [shift_div, Int.shiftLeft_eq]
    rw [b, bor_low _ 28 _ (by rw [pow_shift]; omega), pow_shift]
    have c : (x / 2 ^ 96 * 2 ^ 28 + ((ibits x 80 16).toNat * 2 ^ 12 : Nat) : Int) = (x / 2 ^ 96 * 2 ^ 16 + ibits x 80 16) * 2 ^ 12 := by unfold ibits; omega
    rw [c, bor_low _ 12 L hL, h12]
    unfold ibits; omega
  · unfold time; rw [if_neg (by rw [h]; decide), if_pos h]; exact shift_div x 80
  · unfold time; rw [if_neg h6, if_neg h7, hm]
    dsimp only
    generalize band (x >>> 64) 0x0fff = L at h12
    have hM : (ibits x 80 16).toNat < 2 ^ 16 := by unfold ibits; omega
    obtain ⟨n, rfl⟩ : ∃ n : Nat, x = n := ⟨x.toNat, by omega⟩
    have hlo : ((n : Int) >>> 96) = ((n / 2 ^ 96 : Nat) : Int) := by rw [shift_div]; simp
    rw [hlo]
    show ((n / 2 ^ 96 ||| (L <<< 48 ||| (ibits n 80 16).toNat <<< 32) : Nat) : Int) = _
    have p1 : (ibits n 80 16).toNat <<< 32 < 2 ^ 48 := by rw [pow_shift]; omega
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt p1]
    have e : L <<< 48 + (ibits n 80 16).toNat <<< 32 = (L * 2 ^ 16 + (ibits n 80 16).toNat) <<< 32 := by simp only [pow_shift]; omega
    rw [e, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), pow_shift, ← h12]
    unfold ibits; omega
end PyLean.CoreLibs.UuidMod
