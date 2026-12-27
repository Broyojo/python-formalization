import PyLean.CoreLibs.UuidMod.Gen

/-! The outcome of every generator, with the layouts of RFC 9562 written as fields of bits. -/

namespace PyLean.CoreLibs.UuidMod

open PyLean PyLean.CoreLibs.Cli

section
variable {ω α : Type} (W : World ω)

/-- The bits as a number. -/
def nbits (x : Int) (lo w : Nat) : Nat := (ibits x lo w).toNat
theorem nbits_lt (x : Int) (lo w : Nat) : nbits x lo w < 2 ^ w := by
  have hp : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  have hq := Nat.two_pow_pos w
  have := Int.emod_lt_of_pos (x / 2 ^ lo) (show (0 : Int) < 2 ^ w by omega)
  have := Int.emod_nonneg (x / 2 ^ lo) (show (2 ^ w : Int) ≠ 0 by omega)
  unfold nbits ibits; omega
theorem nbits_cast (x : Int) (lo w : Nat) : ((nbits x lo w : Nat) : Int) = ibits x lo w := by
  have hp : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  have hq := Nat.two_pow_pos w
  have := Int.emod_nonneg (x / 2 ^ lo) (show (2 ^ w : Int) ≠ 0 by omega)
  unfold nbits ibits; omega
theorem band_nbits (x : Int) (lo w : Nat) : band (x >>> lo) (2 ^ w - 1) = nbits x lo w := by
  have := band_bits x lo w
  rw [← nbits_cast] at this; omega
theorem band_nbits0 (x : Int) (w : Nat) : band x (2 ^ w - 1) = nbits x 0 w := by
  have h1 := band_ones x w
  have h2 := nbits_cast x 0 w
  have : ibits x 0 w = x % 2 ^ w := by simp [ibits]
  omega

/-! ### The layouts -/

/-- RFC 9562, 5.1: time_low, time_mid, ver, time_high, var, clock_seq, node. -/
def layout1 (t c n : Int) : Nat := pk [32, 16, 4, 12, 2, 14, 48] [nbits t 0 32, nbits t 32 16, 1, nbits t 48 12, 2, nbits c 0 14, nbits n 0 48]
/-- 5.6: time_high and time_mid, ver, time_low, var, clock_seq, node. -/
def layout6 (t c n : Int) : Nat := pk [48, 4, 12, 2, 14, 48] [nbits t 12 48, 6, nbits t 0 12, 2, nbits c 0 14, nbits n 0 48]
/-- 5.7, with the counter of 42 bits of method 1 in 6.2: unix_ts_ms, ver, the counter's upper 12 bits, var, its lower 30 bits, random. -/
def layout7 (ms c r : Int) : Nat := pk [48, 4, 12, 2, 30, 32] [nbits ms 0 48, 7, nbits c 30 12, 2, nbits c 0 30, nbits r 0 32]
/-- 5.8: custom_a, ver, custom_b, var, custom_c. -/
def layout8 (a b c : Int) : Nat := pk rfc [nbits a 0 48, 8, nbits b 0 12, 2, nbits c 0 62]

theorem code6 (t c n : Int) : ((((band (t >>> 12) 0xffffffffffff <<< 80) ||| (band t 0x0fff <<< 64)) ||| (band c 0x3fff <<< 48)) ||| band n 0xffffffffffff) ||| flags 6 = layout6 t c n := by
  rw [show (0xffffffffffff : Nat) = 2 ^ 48 - 1 from rfl, show (0x0fff : Nat) = 2 ^ 12 - 1 from rfl, show (0x3fff : Nat) = 2 ^ 14 - 1 from rfl, band_nbits, band_nbits0, band_nbits0, band_nbits0]
  let L := [48, 4, 12, 2, 14, 48]
  have h1 := nbits_lt t 12 48; have h2 := nbits_lt t 0 12; have h3 := nbits_lt c 0 14; have h4 := nbits_lt n 0 48
  unfold layout6
  generalize nbits t 12 48 = a at *; generalize nbits t 0 12 = b at *; generalize nbits c 0 14 = d at *; generalize nbits n 0 48 = e at *
  have F : ∀ a b c d e f : Nat, a < 2 ^ 48 → b < 2 ^ 4 → c < 2 ^ 12 → d < 2 ^ 2 → e < 2 ^ 14 → f < 2 ^ 48 → Fits L [a, b, c, d, e, f] :=
    fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => ⟨h1, h2, h3, h4, h5, h6, trivial⟩
  have z : ∀ k, 0 < 2 ^ k := Nat.two_pow_pos
  rw [show a <<< 80 = pk L [a, 0, 0, 0, 0, 0] by simp [pow_shift, pk, L], show b <<< 64 = pk L [0, 0, b, 0, 0, 0] by simp [pow_shift, pk, L],
    show d <<< 48 = pk L [0, 0, 0, 0, d, 0] by simp [pow_shift, pk, L], show flags 6 = pk L [0, 6, 0, 2, 0, 0] by decide]
  conv => lhs; rw [show e = pk L [0, 0, 0, 0, 0, e] by simp [pk, L]]
  rw [pk_or L _ _ (F _ _ _ _ _ _ h1 (z _) (z _) (z _) (z _) (z _)) (F _ _ _ _ _ _ (z _) (z _) h2 (z _) (z _) (z _))]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or]
  rw [pk_or L _ _ (F _ _ _ _ _ _ h1 (z _) h2 (z _) (z _) (z _)) (F _ _ _ _ _ _ (z _) (z _) (z _) (z _) h3 (z _))]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or]
  rw [pk_or L _ _ (F _ _ _ _ _ _ h1 (z _) h2 (z _) h3 (z _)) (F _ _ _ _ _ _ (z _) (z _) (z _) (z _) (z _) h4)]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or]
  rw [pk_or L _ _ (F _ _ _ _ _ _ h1 (z _) h2 (z _) h3 h4) (F _ _ _ _ _ _ (z _) (by decide) (z _) (by decide) (z _) (z _))]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or, L]
theorem code7 (t c r : Int) : (((band t 0xffffffffffff <<< 80) ||| (band (c >>> 30) 0x0fff <<< 64)) ||| (band c 0x3fffffff <<< 32)) ||| band r 0xffffffff ||| flags 7 = layout7 t c r := by
  rw [show (0xffffffffffff : Nat) = 2 ^ 48 - 1 from rfl, show (0x0fff : Nat) = 2 ^ 12 - 1 from rfl, show (0x3fffffff : Nat) = 2 ^ 30 - 1 from rfl,
    show (0xffffffff : Nat) = 2 ^ 32 - 1 from rfl, band_nbits, band_nbits0, band_nbits0, band_nbits0]
  let L := [48, 4, 12, 2, 30, 32]
  have h1 := nbits_lt t 0 48; have h2 := nbits_lt c 30 12; have h3 := nbits_lt c 0 30; have h4 := nbits_lt r 0 32
  unfold layout7
  generalize nbits t 0 48 = a at *; generalize nbits c 30 12 = b at *; generalize nbits c 0 30 = d at *; generalize nbits r 0 32 = e at *
  have F : ∀ a b c d e f : Nat, a < 2 ^ 48 → b < 2 ^ 4 → c < 2 ^ 12 → d < 2 ^ 2 → e < 2 ^ 30 → f < 2 ^ 32 → Fits L [a, b, c, d, e, f] :=
    fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => ⟨h1, h2, h3, h4, h5, h6, trivial⟩
  have z : ∀ k, 0 < 2 ^ k := Nat.two_pow_pos
  rw [show a <<< 80 = pk L [a, 0, 0, 0, 0, 0] by simp [pow_shift, pk, L], show b <<< 64 = pk L [0, 0, b, 0, 0, 0] by simp [pow_shift, pk, L],
    show d <<< 32 = pk L [0, 0, 0, 0, d, 0] by simp [pow_shift, pk, L], show flags 7 = pk L [0, 7, 0, 2, 0, 0] by decide]
  conv => lhs; rw [show e = pk L [0, 0, 0, 0, 0, e] by simp [pk, L]]
  rw [pk_or L _ _ (F _ _ _ _ _ _ h1 (z _) (z _) (z _) (z _) (z _)) (F _ _ _ _ _ _ (z _) (z _) h2 (z _) (z _) (z _))]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or]
  rw [pk_or L _ _ (F _ _ _ _ _ _ h1 (z _) h2 (z _) (z _) (z _)) (F _ _ _ _ _ _ (z _) (z _) (z _) (z _) h3 (z _))]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or]
  rw [pk_or L _ _ (F _ _ _ _ _ _ h1 (z _) h2 (z _) h3 (z _)) (F _ _ _ _ _ _ (z _) (z _) (z _) (z _) (z _) h4)]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or]
  rw [pk_or L _ _ (F _ _ _ _ _ _ h1 (z _) h2 (z _) h3 h4) (F _ _ _ _ _ _ (z _) (by decide) (z _) (by decide) (z _) (z _))]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or, L]
theorem code8 (a b c : Int) : ((band a 0xffffffffffff <<< 80) ||| (band b 0xfff <<< 64)) ||| band c 0x3fffffffffffffff ||| flags 8 = layout8 a b c := by
  rw [show (0xffffffffffff : Nat) = 2 ^ 48 - 1 from rfl, show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, show (0x3fffffffffffffff : Nat) = 2 ^ 62 - 1 from rfl,
    band_nbits0, band_nbits0, band_nbits0]
  have h1 := nbits_lt a 0 48; have h2 := nbits_lt b 0 12; have h3 := nbits_lt c 0 62
  unfold layout8
  generalize nbits a 0 48 = a at *; generalize nbits b 0 12 = b at *; generalize nbits c 0 62 = e at *
  have z : ∀ k, 0 < 2 ^ k := Nat.two_pow_pos
  rw [show a <<< 80 = pk rfc [a, 0, 0, 0, 0] by simp [pow_shift, pk, rfc], show b <<< 64 = pk rfc [0, 0, b, 0, 0] by simp [pow_shift, pk, rfc],
    show flags 8 = pk rfc [0, 8, 0, 2, 0] by decide]
  conv => lhs; rw [show e = pk rfc [0, 0, 0, 0, e] by simp [pk, rfc]]
  rw [pk_or rfc _ _ (fits5 h1 (z _) (z _) (z _) (z _)) (fits5 (z _) (z _) h2 (z _) (z _))]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or]
  rw [pk_or rfc _ _ (fits5 h1 (z _) h2 (z _) (z _)) (fits5 (z _) (z _) (z _) (z _) h3)]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or]
  rw [pk_or rfc _ _ (fits5 h1 (z _) h2 (z _) h3) (fits5 (z _) (by decide) (z _) (by decide) (z _))]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero, Nat.zero_or]
theorem layout6_lt (t c n : Int) : layout6 t c n < 2 ^ 128 :=
  pk_lt [48, 4, 12, 2, 14, 48] _ ⟨nbits_lt _ _ _, by decide, nbits_lt _ _ _, by decide, nbits_lt _ _ _, nbits_lt _ _ _, trivial⟩
theorem layout7_lt (t c n : Int) : layout7 t c n < 2 ^ 128 :=
  pk_lt [48, 4, 12, 2, 30, 32] _ ⟨nbits_lt _ _ _, by decide, nbits_lt _ _ _, by decide, nbits_lt _ _ _, nbits_lt _ _ _, trivial⟩
theorem layout8_lt (a b c : Int) : layout8 a b c < 2 ^ 128 := pk_lt rfc _ (fits5 (nbits_lt _ _ _) (by decide) (nbits_lt _ _ _) (by decide) (nbits_lt _ _ _))
/-- What `UUID(fields=..., version=1)` makes of the fields of uuid1. -/
theorem code1 (t c n : Int) : init { fields := some [(band t 0xffffffff : Nat), (band (t >>> 32) 0xffff : Nat), (band (t >>> 48) 0x0fff : Nat), (band (c >>> 8) 0x3f : Nat), (band c 0xff : Nat), n], version := some 1 } =
    if 0 ≤ n ∧ n < 2 ^ 48 then .ok ⟨layout1 t c n, .unknown⟩ else .error (.valueError "field 6 out of range (need a 48-bit value)") := by
  rw [show (0xffffffff : Nat) = 2 ^ 32 - 1 from rfl, show (0xffff : Nat) = 2 ^ 16 - 1 from rfl, show (0x0fff : Nat) = 2 ^ 12 - 1 from rfl,
    show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, show (0xff : Nat) = 2 ^ 8 - 1 from rfl, band_nbits, band_nbits, band_nbits, band_nbits0, band_nbits0, init_is.fields, if_pos (by simp)]
  have h1 := nbits_lt t 0 32; have h2 := nbits_lt t 32 16; have h3 := nbits_lt t 48 12; have h4 := nbits_lt c 8 6; have h5 := nbits_lt c 0 8
  have hc : nbits c 0 14 = nbits c 8 6 * 2 ^ 8 + nbits c 0 8 := by
    have a := nbits_cast c 0 14; have b := nbits_cast c 8 6; have d := nbits_cast c 0 8
    unfold ibits at a b d; omega
  unfold layout1
  rw [hc]
  generalize nbits t 0 32 = a at *; generalize nbits t 32 16 = b at *; generalize nbits t 48 12 = d at *; generalize nbits c 8 6 = e at *; generalize nbits c 0 8 = f at *
  simp only [fieldChecks, List.zip_cons_cons, List.zip_nil_left, List.find?_cons, List.find?_nil]
  rw [decide_eq_false (by omega : ¬ ((a : Int) < 0 ∨ (a : Int) ≥ 2 ^ 32)), decide_eq_false (by omega : ¬ ((b : Int) < 0 ∨ (b : Int) ≥ 2 ^ 16)),
    decide_eq_false (by omega : ¬ ((d : Int) < 0 ∨ (d : Int) ≥ 2 ^ 16)), decide_eq_false (by omega : ¬ ((e : Int) < 0 ∨ (e : Int) ≥ 2 ^ 8)),
    decide_eq_false (by omega : ¬ ((f : Int) < 0 ∨ (f : Int) ≥ 2 ^ 8))]
  dsimp only
  by_cases h : 0 ≤ n ∧ n < 2 ^ 48
  · rw [decide_eq_false (by omega : ¬ (n < 0 ∨ n ≥ 2 ^ 48)), if_pos h]
    dsimp only
    obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
    have hm : nbits m 0 48 = m := by have := nbits_cast m 0 48; unfold ibits at this; omega
    rw [hm]
    simp only [List.map_cons, List.map_nil, Int.toNat_natCast]
    have hl : pk [32, 16, 16, 8, 8, 48] [a, b, d, e, f, m] < 2 ^ 128 := pk_lt [32, 16, 16, 8, 8, 48] _ ⟨h1, h2, by omega, by omega, h5, by omega, trivial⟩
    rw [init_int, if_neg (by omega)]
    dsimp only
    rw [if_neg (by decide)]
    have e1 : stamp (pk [32, 16, 16, 8, 8, 48] [a, b, d, e, f, m]) 1 = pk [32, 16, 4, 12, 2, 14, 48] [a, b, 1, d, 2, e * 2 ^ 8 + f, m] := by
      simp only [stamp, bits, pk, rfc, List.sum_cons, List.sum_nil] at hl ⊢
      omega
    rw [Int.toNat_natCast, show Int.toNat 1 = 1 from rfl, e1]
  · rw [decide_eq_true (by omega : n < 0 ∨ n ≥ 2 ^ 48), if_neg h]

/-! ### The outcomes -/

theorem lift_then (r : Py α) (s : St ω) {β : Type} (R : Out PyExc (St ω) β) (k : α → St ω → Prop) : Then (lift r s) R k ↔ Then ((r, s) : Out PyExc (St ω) α) R k := Iff.rfl
theorem lift_int (v : Nat) (h : v < 2 ^ 128) (s : St ω) (R : Out PyExc (St ω) UUID) :
    Then (lift (fromInt (v : Int)) s) R (fun a s => R = (.ok a, s)) ↔ R = (.ok ⟨v, .unknown⟩, s) := by
  rw [lift_then, fromInt_nat v h, then_ok]
theorem hash_lt (b : Bytes) (h : b.length = 16) : fromBytes b < 2 ^ 128 := by have := fromBytes_lt b; rw [h] at this; omega

/-- uuid4: 16 random bytes with the version 4 and the variant. -/
def Uuid4Is (s : St ω) (R : Out PyExc (St ω) UUID) : Prop :=
  Then (W.urandom 16 s) R fun b s => R = (.ok ⟨stamp (fromBytes b.1) 4, .unknown⟩, s)
theorem uuid4_iff (s : St ω) (R : Out PyExc (St ω) UUID) : Uuid4Is W s R ↔ R = uuid4 W s := by
  rw [← then_last]
  unfold Uuid4Is uuid4
  rw [then_bind]
  refine then_congr fun b s => ?_
  rw [flags_eq _ _ (hash_lt _ b.2) (by decide), lift_int _ (stamp_lt _ _ (by decide))]
/-- uuid3 and uuid5: the name is encoded first; then the 16 bytes of the namespace and the name are hashed; the first 16 bytes of the digest get the version and the variant. -/
def HashIs {n : Nat} (hash : Bytes → M ω (BytesN n)) (ver : Nat) (ns : UUID) (name : Name) (s : St ω) (R : Out PyExc (St ω) UUID) : Prop :=
  Then (nameBytes W name s) R fun name s => (∀ e, bytes ns = .error e → R = (.error e, s)) ∧
    ∀ b, bytes ns = .ok b → Then (hash (b ++ name) s) R fun h s => R = (.ok ⟨stamp (fromBytes (h.1.take 16)) ver, .unknown⟩, s)
theorem uuid3_iff (ns : UUID) (name : Name) (s : St ω) (R : Out PyExc (St ω) UUID) : HashIs W W.md5 3 ns name s R ↔ R = uuid3 W ns name s := by
  rw [← then_last]
  unfold HashIs uuid3
  rw [then_bind]
  refine then_congr fun name s => ?_
  rw [then_bind, lift_then]
  cases bytes ns with
  | error e => simp [then_error]
  | ok b =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq', then_ok, then_bind]
    refine then_congr fun h s => ?_
    rw [flags_eq _ _ (hash_lt _ h.2) (by decide), lift_int _ (stamp_lt _ _ (by decide)), List.take_of_length_le (by rw [h.2]; decide)]
theorem uuid5_iff (ns : UUID) (name : Name) (s : St ω) (R : Out PyExc (St ω) UUID) : HashIs W W.sha1 5 ns name s R ↔ R = uuid5 W ns name s := by
  rw [← then_last]
  unfold HashIs uuid5
  rw [then_bind]
  refine then_congr fun name s => ?_
  rw [then_bind, lift_then]
  cases bytes ns with
  | error e => simp [then_error]
  | ok b =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq', then_ok, then_bind]
    refine then_congr fun h s => ?_
    rw [flags_eq _ _ (hash_lt _ (by rw [List.length_take, h.2]; decide)) (by decide), lift_int _ (stamp_lt _ _ (by decide))]
/-- A value that is given, or the outcome of the call. -/
def OrIs (o : Option Int) (m : M ω Int) (s : St ω) (R : Out PyExc (St ω) α) (k : Int → St ω → Prop) : Prop :=
  (∀ v, o = some v → k v s) ∧ (o = none → Then (m s) R k)
theorem or_iff (o : Option Int) (m : M ω Int) (s : St ω) (R : Out PyExc (St ω) α) (k : Int → St ω → Prop) : OrIs o m s R k ↔ Then (getOr o m s) R k := by
  cases o <;> simp [OrIs, getOr, then_pure]
/-- uuid8: missing blocks are random; each is cut to its width. -/
def Uuid8Is (a b c : Option Int) (s : St ω) (R : Out PyExc (St ω) UUID) : Prop :=
  OrIs a (W.getrandbits 48) s R fun a s => OrIs b (W.getrandbits 12) s R fun b s => OrIs c (W.getrandbits 62) s R fun c s => R = (.ok ⟨layout8 a b c, .unknown⟩, s)
theorem uuid8_iff (a b c : Option Int) (s : St ω) (R : Out PyExc (St ω) UUID) : Uuid8Is W a b c s R ↔ R = uuid8 W a b c s := by
  rw [← then_last]
  unfold Uuid8Is uuid8
  simp only [or_iff, then_bind]
  refine then_congr fun a s => then_congr fun b s => then_congr fun c s => ?_
  rw [code8, lift_int _ (layout8_lt a b c)]

/-- The count of 100 ns since 1582-10-15, or one more than the last one if it is not greater. -/
def stampAfter (last : Option Int) (ns : Int) : Int := match last with
  | none => ns / 100 + epoch
  | some l => max (ns / 100 + epoch) (l + 1)
theorem stamp_step (last : Option Int) (ns : Int) : (match last with | some l => if ns / 100 + epoch ≤ l then l + 1 else ns / 100 + epoch | none => ns / 100 + epoch) = stampAfter last ns := by
  cases last with
  | none => rfl
  | some l => dsimp only [stampAfter]; split <;> omega
theorem tick1_run (ns : Int) (s : St ω) : tick1 ns s = (.ok (stampAfter s.last1 ns), { s with last1 := some (stampAfter s.last1 ns) }) := by
  rw [← stamp_step]; rfl
theorem tick6_run (ns : Int) (s : St ω) : tick6 ns s = (.ok (stampAfter s.last6 ns), { s with last6 := some (stampAfter s.last6 ns) }) := by
  rw [← stamp_step]; rfl
/-- uuid6: the clock, then the clock sequence, then the node; the timestamp is stored before the last two are asked for, and stays if they raise. -/
def Uuid6Is (nd c : Option Int) (s : St ω) (R : Out PyExc (St ω) UUID) : Prop :=
  Then (W.timeNs s) R fun ns s => let t := stampAfter s.last6 ns
    OrIs c (W.getrandbits 14) { s with last6 := some t } R fun c s => OrIs nd (getnode W) s R fun n s => R = (.ok ⟨layout6 t c n, .unknown⟩, s)
theorem uuid6_iff (nd c : Option Int) (s : St ω) (R : Out PyExc (St ω) UUID) : Uuid6Is W nd c s R ↔ R = uuid6 W nd c s := by
  rw [← then_last]
  unfold Uuid6Is uuid6
  rw [then_bind]
  refine then_congr fun ns s => ?_
  dsimp only
  rw [then_bind, tick6_run, then_ok]
  simp only [or_iff, then_bind]
  refine then_congr fun c s => then_congr fun n s => ?_
  rw [code6, lift_int _ (layout6_lt _ c n)]
/-- uuid1: with neither argument and with `_generate_time_safe`, the UUID of its 16 bytes and with its word on safety; an int that SafeUUID does not know is `unknown`. Else as uuid6,
in the layout of version 1; a node that does not fit into 48 bits is a ValueError. -/
def Uuid1Is (nd c : Option Int) (s : St ω) (R : Out PyExc (St ω) UUID) : Prop :=
  (∀ f, W.timeSafe = some f → nd = none → c = none → Then (f s) R fun r s =>
    (r.1.length = 16 → R = (.ok ⟨fromBytes r.1, if r.2 = some 0 then .safe else if r.2 = some (-1) then .notSafe else .unknown⟩, s)) ∧
    (r.1.length ≠ 16 → R = (.error (.valueError "bytes is not a 16-char string"), s))) ∧
  (W.timeSafe = none ∨ nd ≠ none ∨ c ≠ none → Then (W.timeNs s) R fun ns s => let t := stampAfter s.last1 ns
    OrIs c (W.getrandbits 14) { s with last1 := some t } R fun c s => OrIs nd (getnode W) s R fun n s =>
      (0 ≤ n ∧ n < 2 ^ 48 → R = (.ok ⟨layout1 t c n, .unknown⟩, s)) ∧
      (¬ (0 ≤ n ∧ n < 2 ^ 48) → R = (.error (.valueError "field 6 out of range (need a 48-bit value)"), s)))
theorem uuid1_iff (nd c : Option Int) (s : St ω) (R : Out PyExc (St ω) UUID) : Uuid1Is W nd c s R ↔ R = uuid1 W nd c s := by
  have key : (Then (W.timeNs s) R fun ns s => let t := stampAfter s.last1 ns
      OrIs c (W.getrandbits 14) { s with last1 := some t } R fun c s => OrIs nd (getnode W) s R fun n s =>
        (0 ≤ n ∧ n < 2 ^ 48 → R = (.ok ⟨layout1 t c n, .unknown⟩, s)) ∧
        (¬ (0 ≤ n ∧ n < 2 ^ 48) → R = (.error (.valueError "field 6 out of range (need a 48-bit value)"), s))) ↔
      Then ((do
        let ns ← W.timeNs
        let t ← tick1 ns
        let c ← getOr c (W.getrandbits 14)
        let low := band t 0xffffffff
        let mid := band (t >>> 32) 0xffff
        let hi := band (t >>> 48) 0x0fff
        let cl := band c 0xff
        let chv := band (c >>> 8) 0x3f
        let n ← getOr nd (getnode W)
        lift (init { fields := some [low, mid, hi, chv, cl, n], version := some 1 }) : M ω UUID) s) R fun a s => R = (.ok a, s) := by
    rw [then_bind]
    refine then_congr fun ns s => ?_
    dsimp only
    rw [then_bind, tick1_run, then_ok]
    simp only [or_iff, then_bind]
    refine then_congr fun c s => then_congr fun n s => ?_
    rw [lift_then, code1]
    by_cases h : 0 ≤ n ∧ n < 2 ^ 48
    · rw [if_pos h, then_ok]; simp only [h, true_implies, and_self, not_true_eq_false, false_implies, and_true]
    · rw [if_neg h, then_error]; simp only [h, false_implies, true_and, not_false_eq_true, true_implies]
  rw [← then_last]
  unfold Uuid1Is uuid1
  rw [key]
  cases hf : W.timeSafe with
  | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_or, true_implies]
  | some f =>
    cases nd with
    | some n => simp only [reduceCtorEq, false_implies, implies_true, true_and, ne_eq, not_false_eq_true, true_or, or_true, true_implies]
    | none =>
      cases c with
      | some c => simp only [reduceCtorEq, false_implies, implies_true, true_and, ne_eq, not_false_eq_true, or_true, true_implies]
      | none =>
        simp only [Option.some.injEq, forall_eq', true_implies, reduceCtorEq, ne_eq, not_true_eq_false, or_self, false_implies, and_true, then_bind]
        refine then_congr fun r s => ?_
        rw [lift_then, init_is.bytes]
        by_cases h : r.1.length = 16
        · rw [if_pos h, init_int, if_neg (show ¬ ((fromBytes r.1 : Int) < 0 ∨ (fromBytes r.1 : Int) ≥ 2 ^ 128) by have := hash_lt r.1 h; omega), then_ok]
          simp only [h, true_implies, not_true_eq_false, false_implies, and_true]
          have : (match Safe.of r.2 with | .ok s => s | .error _ => .unknown) = (if r.2 = some 0 then Safe.safe else if r.2 = some (-1) then .notSafe else .unknown) := by
            generalize r.2 = v
            unfold Safe.of
            by_cases h1 : v = some 0
            · simp only [h1, ite_true]
            · by_cases h2 : v = some (-1)
              · simp only [h2]; rfl
              · by_cases h3 : v = none
                · simp only [h3]; rfl
                · simp only [h1, h2, h3, ite_false]
          rw [← this]; rfl
        · rw [if_neg h, then_error]; simp only [h, false_implies, true_and, not_false_eq_true, true_implies]

/-! ### uuid7 -/

/-- Ten random bytes: 41 bits for the counter, whose bit 41 is then 0, and 32 for the tail. -/
def CounterIs (s : St ω) (R : Out PyExc (St ω) α) (k : Nat → Nat → St ω → Prop) : Prop :=
  Then (W.urandom 10 s) R fun b s => k (bits (fromBytes b.1) 32 41) (bits (fromBytes b.1) 0 32) s
theorem counter_iff (s : St ω) (R : Out PyExc (St ω) α) (k : Nat → Nat → St ω → Prop) : CounterIs W s R k ↔ Then (counterAndTail W s) R fun p s => k p.1 p.2 s := by
  unfold CounterIs counterAndTail
  simp only [then_bind, then_pure]
  refine then_congr fun b s => ?_
  rw [show (0x1ffffffffff : Nat) = 2 ^ 41 - 1 from rfl, show (0xffffffff : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  simp only [bits, Nat.pow_zero, Nat.div_one]
/-- uuid7. A millisecond that is later than the last one, or the first one, gets a new counter. In the same one the counter grows by one; if the clock has gone back, the
millisecond is the last one plus one, and the counter grows too. A counter that would need 43 bits makes it one millisecond more, with a new counter. The variables are set at the end only:
an exception of the clock or of `urandom` leaves them. -/
def Uuid7Is (s : St ω) (R : Out PyExc (St ω) UUID) : Prop :=
  let done (ms c r : Int) (s : St ω) : Prop := R = (.ok ⟨layout7 ms c r, .unknown⟩, { s with last7 := some ms, counter7 := c })
  Then (W.timeNs s) R fun ns s => let ms := ns / 1000000
    ((s.last7 = none ∨ ∃ l, s.last7 = some l ∧ l < ms) → CounterIs W s R fun c r s => done ms c r s) ∧
    ∀ l, s.last7 = some l → ms ≤ l → let ms := if ms = l then l else l + 1
      (s.counter7 + 1 < 2 ^ 42 → Then (W.urandom 4 s) R fun b s1 => done ms (s.counter7 + 1) (fromBytes b.1) s1) ∧
      (s.counter7 + 1 ≥ 2 ^ 42 → CounterIs W s R fun c r s => done (ms + 1) c r s)
theorem uuid7_iff (s : St ω) (R : Out PyExc (St ω) UUID) : Uuid7Is W s R ↔ R = uuid7 W s := by
  have fin : ∀ (ms c r : Int) (s : St ω), R = (.ok ⟨layout7 ms c r, .unknown⟩, { s with last7 := some ms, counter7 := c }) ↔
      Then ((lift (fromInt ((((((band ms 0xffffffffffff <<< 80) ||| (band (c >>> 30) 0x0fff <<< 64)) ||| (band c 0x3fffffff <<< 32)) ||| band r 0xffffffff ||| flags 7 : Nat) : Int))) >>= fun u =>
        (set7 ms c >>= fun _ => (pure u : M ω UUID))) s) R fun a s => R = (.ok a, s) := by
    intro ms c r s
    rw [then_bind, code7, lift_then, fromInt_nat _ (layout7_lt ms c r), then_ok, then_bind, show set7 ms c s = (.ok (), { s with last7 := some ms, counter7 := c }) from rfl, then_ok, then_pure]
  have nx : ∀ (ms : Int) (s : St ω) (k : Int × Int × Int → St ω → Prop), Then (next7 W ms s) R k ↔ Then (counterAndTail W s) R fun p s => k (ms, (p.1 : Int), (p.2 : Int)) s := by
    intro ms s k; unfold next7; simp only [then_bind, then_pure]
  rw [← then_last]
  unfold Uuid7Is uuid7
  simp only [counter_iff]
  rw [then_bind]
  refine then_congr fun ns s => ?_
  rw [then_bind]
  cases hl : s.last7 with
  | none =>
    simp only [true_or, true_implies, reduceCtorEq, false_implies, implies_true, and_true]
    rw [show choose7 W (ns / 1000000) s = next7 W (ns / 1000000) s by unfold choose7; rw [hl], nx]
    exact then_congr fun p s => fin _ _ _ _
  | some l =>
    simp only [reduceCtorEq, Option.some.injEq, false_or, exists_eq_left', forall_eq']
    by_cases h : ns / 1000000 > l
    · simp only [show l < ns / 1000000 from h, true_implies, show ¬ ns / 1000000 ≤ l by omega, false_implies, and_true]
      rw [show choose7 W (ns / 1000000) s = next7 W (ns / 1000000) s by unfold choose7; rw [hl]; exact if_pos h, nx]
      exact then_congr fun p s => fin _ _ _ _
    · simp only [show ¬ l < ns / 1000000 from h, false_implies, true_and, show ns / 1000000 ≤ l by omega, true_implies]
      have e : (if ns / 1000000 < l then l + 1 else ns / 1000000) = if ns / 1000000 = l then l else l + 1 := by split <;> split <;> omega
      rw [show choose7 W (ns / 1000000) s = same7 W (ns / 1000000) l s by unfold choose7; rw [hl]; exact if_neg h]
      unfold same7
      dsimp only
      rw [e]
      by_cases g : s.counter7 + 1 > 0x3ffffffffff
      · rw [if_pos g, nx]
        simp only [show ¬ s.counter7 + 1 < 2 ^ 42 by omega, false_implies, true_and, show s.counter7 + 1 ≥ 2 ^ 42 by omega, true_implies]
        exact then_congr fun p s => fin _ _ _ _
      · rw [if_neg g, then_bind]
        simp only [show s.counter7 + 1 < 2 ^ 42 by omega, true_implies, show ¬ s.counter7 + 1 ≥ 2 ^ 42 by omega, false_implies, and_true]
        refine then_congr fun p s => ?_
        rw [then_pure]; exact fin _ _ _ _
end
end PyLean.CoreLibs.UuidMod
