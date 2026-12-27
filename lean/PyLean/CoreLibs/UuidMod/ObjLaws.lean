import PyLean.CoreLibs.UuidMod.ObjRows
import PyLean.Ipaddress.ReprText

/-! The text and the bytes of a UUID, and that the constructor takes them back. -/

namespace PyLean.CoreLibs.UuidMod

open PyLean PyLean.CoreLibs.Cli

/-- What the texts and the bytes are, for the 16 bytes `b0 ... bf` of the int; there is nothing else for an int out of range than an OverflowError. -/
def TextRow : Prop :=
  (∀ (x : Int) (s : Safe), let u : UUID := ⟨x, s⟩
    let all (e : PyExc) : Prop := bytes u = .error e ∧ bytesLe u = .error e ∧ hex u = .error e ∧ str u = .error e ∧ urn u = .error e ∧ ∀ c, repr c u = .error e
    (x < 0 → all (.overflowError "can't convert negative int to unsigned")) ∧ (x ≥ 2 ^ 128 → all (.overflowError "int too big to convert"))) ∧
  (∀ x : Int, 0 ≤ x → x < 2 ^ 128 → ∃ b : Bytes, b.length = 16 ∧ x = fromBytes b) ∧
  ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ba bb bc bd be bf : UInt8) (s : Safe),
    let u : UUID := ⟨fromBytes [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, ba, bb, bc, bd, be, bf], s⟩
    let t := hexText [b0, b1, b2, b3] ++ [45] ++ hexText [b4, b5] ++ [45] ++ hexText [b6, b7] ++ [45] ++ hexText [b8, b9] ++ [45] ++ hexText [ba, bb, bc, bd, be, bf]
    bytes u = .ok [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, ba, bb, bc, bd, be, bf] ∧
    bytesLe u = .ok [b3, b2, b1, b0, b5, b4, b7, b6, b8, b9, ba, bb, bc, bd, be, bf] ∧
    hex u = .ok (hexText [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, ba, bb, bc, bd, be, bf]) ∧
    str u = .ok t ∧ urn u = .ok (cs "urn:uuid:" ++ t) ∧ ∀ c, repr c u = .ok (c ++ cs "('" ++ t ++ cs "')")

theorem bytes_ok (b : Bytes) (h : b.length = 16) (s : Safe) : bytes ⟨fromBytes b, s⟩ = .ok b := by
  have h1 := fromBytes_lt b
  rw [h] at h1
  have h2 := be_fromBytes b
  rw [h] at h2
  unfold bytes toBytes16
  simp only [Int.toNat_natCast]
  rw [if_neg (by omega), if_neg (by omega), h2]
theorem bytes_ex (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 128) : ∃ b : Bytes, b.length = 16 ∧ x = fromBytes b :=
  ⟨beBytes 16 x.toNat, beBytes_length _ _, by rw [fromBytes_be 16 _ (by omega)]; omega⟩
theorem hexDigit_facts : ∀ n, n < 16 → LongObj.digitValue (hexDigit n) = n ∧ hexDigit n < 127 ∧ hexDigit n ≠ 95 ∧ hexDigit n ≠ 45 ∧ hexDigit n ≠ 117 ∧ hexDigit n ≠ 123 ∧ hexDigit n ≠ 125 ∧
    32 ≤ hexDigit n ∧ hexDigit n ≠ 39 ∧ hexDigit n ≠ 34 ∧ hexDigit n ≠ 92 ∧ hexDigit n ≠ 127 := by decide
theorem mem_hexText {b : Bytes} {c : Nat} (h : c ∈ hexText b) : ∃ n, n < 16 ∧ c = hexDigit n := by
  unfold hexText at h
  obtain ⟨a, _, h⟩ := List.mem_flatMap.1 h
  have := a.toNat_lt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_, by omega, rfl⟩
  · exact ⟨_, by omega, rfl⟩
theorem hexText_length (b : Bytes) : (hexText b).length = 2 * b.length := by
  induction b with
  | nil => rfl
  | cons a b ih => simp only [hexText, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
theorem textRow_proven : TextRow := by
  refine ⟨fun x s => ⟨fun h => ?_, fun h => ?_⟩, fun x h0 h1 => bytes_ex x h0 h1, ?_⟩
  · have hb : bytes ⟨x, s⟩ = .error (.overflowError "can't convert negative int to unsigned") := by unfold bytes toBytes16; rw [if_pos h]
    refine ⟨hb, ?_, ?_, ?_, ?_, fun c => ?_⟩ <;> simp only [bytesLe, repr, urn, str, hex, hb, bind, Except.bind]
  · have hb : bytes ⟨x, s⟩ = .error (.overflowError "int too big to convert") := by
      unfold bytes toBytes16; dsimp only; rw [if_neg (by omega), if_pos (by omega)]
    refine ⟨hb, ?_, ?_, ?_, ?_, fun c => ?_⟩ <;> simp only [bytesLe, repr, urn, str, hex, hb, bind, Except.bind]
  · intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ba bb bc bd be bf s
    have hb := bytes_ok [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, ba, bb, bc, bd, be, bf] rfl s
    have hs : str ⟨fromBytes [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, ba, bb, bc, bd, be, bf], s⟩ = .ok (hexText [b0, b1, b2, b3] ++ [45] ++ hexText [b4, b5] ++ [45] ++
        hexText [b6, b7] ++ [45] ++ hexText [b8, b9] ++ [45] ++ hexText [ba, bb, bc, bd, be, bf]) := by
      simp only [str, hex, hb, bind, Except.bind, pure, Except.pure]; rfl
    refine ⟨hb, ?_, ?_, hs, ?_, fun c => ?_⟩
    · simp only [bytesLe, hb, bind, Except.bind, pure, Except.pure]; rfl
    · simp only [hex, hb, bind, Except.bind, pure, Except.pure]
    · simp only [urn, hs, bind, Except.bind, pure, Except.pure]
    · simp only [repr, hs, bind, Except.bind, pure, Except.pure]
      rw [Ipaddress.unicodeRepr_plain]
      · simp [show cs "(" = [40] by decide, show cs ")" = [41] by decide, show cs "('" = [40, 39] by decide, show cs "')" = [39, 41] by decide]
      · intro ch hch
        have : ch = 45 ∨ ∃ n, n < 16 ∧ ch = hexDigit n := by
          simp only [List.mem_append, List.mem_singleton] at hch
          rcases hch with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;> first | exact .inl h | exact .inr (mem_hexText h)
        rcases this with rfl | ⟨n, hn, rfl⟩
        · exact ⟨by decide, by decide, by decide, by decide⟩
        · obtain ⟨_, h1, _, _, _, _, _, h2, h3, h4, h5, h6⟩ := hexDigit_facts n hn
          exact ⟨by omega, by omega, by omega, by omega⟩

/-! ### What the constructor takes -/

/-- A str is taken exactly if 32 characters are left of it without `urn:`, `uuid:`, the braces at its ends and the dashes, and these are, once every other decimal digit is replaced
by its ASCII one and every other space by a space, white space, a sign, `0x` and hexadecimal digits with single underscores between them, all but the digits optional, and the
value is not negative. The UUID has this value. Another number of characters is one ValueError, 32 that are no such literal are the one of `int()`, and a negative number is that of
the range. -/
def HexLaw : Prop := ∀ (h : PStr) (s : Safe), let c := cleanHex h
  let num (v : Int) : Prop := ∃ neg body, LongObj.IsLit 16 (LongObj.transformDecimalAndSpace c) neg 16 body ∧ v = LongObj.litValue neg 16 body
  (c.length ≠ 32 → init { hex := some h, safe := s } = .error (.valueError "badly formed hexadecimal UUID string")) ∧
  (c.length = 32 → (∀ v, ¬ num v) → init { hex := some h, safe := s } = .error (.valueError (msgLiteral c))) ∧
  (∀ v, c.length = 32 → num v → v < 0 → init { hex := some h, safe := s } = .error (.valueError msgRange)) ∧
  ∀ v, init { hex := some h, safe := s } = .ok ⟨v, s⟩ ↔ c.length = 32 ∧ 0 ≤ v ∧ v < 2 ^ 128 ∧ num v
def HexTaken : Prop := ∀ (h : PStr) (v : Int) (s : Safe), init { hex := some h, safe := s } = .ok ⟨v, s⟩ ↔
  (cleanHex h).length = 32 ∧ 0 ≤ v ∧ v < 2 ^ 128 ∧
    ∃ neg body, LongObj.IsLit 16 (LongObj.transformDecimalAndSpace (cleanHex h)) neg 16 body ∧ v = LongObj.litValue neg 16 body
theorem hexInt_iff (h : PStr) (hl : h.length = 32) (v : Int) : hexInt h = .ok v ↔ ∃ neg body, LongObj.IsLit 16 (LongObj.transformDecimalAndSpace h) neg 16 body ∧ v = LongObj.litValue neg 16 body := by
  obtain ⟨g1, g2⟩ := LongObj.intStrGrammar_proven 4300 16 h (by decide) (by omega)
  have lim : ∀ n, ¬ LongObj.limitHit 4300 n 16 := fun n h => h.1 (by decide)
  constructor
  · intro e
    unfold hexInt at e
    cases e1 : LongObj.intOfStr 4300 h 16 with
    | error e2 => rw [e1] at e; simp at e
    | ok l =>
      rw [e1] at e
      obtain ⟨neg, rb, body, hb, rfl⟩ := g2 l e1
      have : rb = 16 := by obtain ⟨_, _, _, _, _, _, _, _, hf, _⟩ := hb; cases hf <;> first | rfl | contradiction
      subst this
      refine ⟨neg, body, hb, ?_⟩
      simp only [Except.ok.injEq, LongObj.Long.toInt_ofInt] at e; exact e.symm
  · rintro ⟨neg, body, hb, rfl⟩
    unfold hexInt
    rw [show ((16 : Int)) = ((16 : Nat) : Int) from rfl, g1 neg 16 body hb, if_neg (lim _)]
    simp only [LongObj.Long.toInt_ofInt]
theorem hexTaken : HexTaken := by
  intro h v s
  rw [init_is.hex]
  by_cases hl : (cleanHex h).length = 32
  · rw [if_pos hl]
    constructor
    · intro e
      cases e1 : hexInt (cleanHex h) with
      | error e2 => rw [e1] at e; simp [bind, Except.bind] at e
      | ok w =>
        rw [e1] at e
        simp only [bind, Except.bind, init_int] at e
        split at e
        · simp at e
        · simp only [Except.ok.injEq, UUID.mk.injEq, and_true] at e; subst e
          exact ⟨hl, by omega, by omega, (hexInt_iff _ hl _).1 e1⟩
    · rintro ⟨_, h0, h1, h2⟩
      rw [(hexInt_iff _ hl v).2 h2]
      simp only [bind, Except.bind, init_int]
      rw [if_neg (by omega)]
  · rw [if_neg hl]; simp [hl]
theorem hexLaw_proven : HexLaw := by
  intro h s
  refine ⟨fun hl => ?_, fun hl hn => ?_, fun v hl hv h0 => ?_, fun v => hexTaken h v s⟩
  · rw [init_is.hex, if_neg hl]
  · rw [init_is.hex, if_pos hl]
    have : hexInt (cleanHex h) = .error (.valueError (msgLiteral (cleanHex h))) := by
      cases e : hexInt (cleanHex h) with
      | ok v => exact absurd ((hexInt_iff _ hl v).1 e) (hn v)
      | error x => unfold hexInt at e; split at e; simp at e; exact e.symm
    rw [this]; rfl
  · rw [init_is.hex, if_pos hl, (hexInt_iff _ hl v).2 hv]
    simp only [bind, Except.bind, init_int]
    rw [if_pos (.inl h0)]

/-! ### Round trips -/

theorem digitsHv : ∀ (b : Bytes) (a : Nat), LongObj.hv 16 a (hexText b) = a * 256 ^ b.length + fromBytes b
  | [], a => by simp [hexText, LongObj.hv, fromBytes]
  | c :: b, a => by
    have hc := c.toNat_lt
    obtain ⟨d1, _, u1, _⟩ := hexDigit_facts (c.toNat / 16) (by omega)
    obtain ⟨d2, _, u2, _⟩ := hexDigit_facts (c.toNat % 16) (by omega)
    have : hexText (c :: b) = hexDigit (c.toNat / 16) :: hexDigit (c.toNat % 16) :: hexText b := by simp [hexText]
    rw [this, LongObj.hv_cons, LongObj.hv_cons, if_neg (show ¬ hexDigit (c.toNat / 16) = LongObj.uscore from u1), if_neg (show ¬ hexDigit (c.toNat % 16) = LongObj.uscore from u2),
      d1, d2, digitsHv b, show c :: b = [c] ++ b from rfl, fromBytes_append]
    have h1 : fromBytes [c] = c.toNat := by simp [fromBytes]
    have h2 : (a * 16 + c.toNat / 16) * 16 + c.toNat % 16 = a * 256 + c.toNat := by omega
    rw [h1, h2]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.pow_one, Nat.add_assoc, Nat.zero_add]
theorem hexInt_text (b : Bytes) (h : b.length = 16) : hexInt (hexText b) = .ok (fromBytes b) := by
  have hl : (hexText b).length = 32 := by rw [hexText_length, h]
  have ht : LongObj.transformDecimalAndSpace (hexText b) = hexText b := by
    unfold LongObj.transformDecimalAndSpace
    rw [if_pos (List.all_eq_true.2 fun c hc => by obtain ⟨n, hn, rfl⟩ := mem_hexText hc; have := (hexDigit_facts n hn).2.1; simp; omega)]
  rw [hexInt_iff _ hl]
  refine ⟨false, hexText b, ?_, ?_⟩
  · rw [ht]
    refine ⟨[], [], [], [], by simp, by simp [LongObj.Spaces], by simp [LongObj.Spaces], .inl ⟨rfl, rfl⟩, .plain (by decide), ?_⟩
    refine LongObj.digitPart_of_all _ (fun e => by rw [e] at hl; simp at hl) fun c hc => ?_
    obtain ⟨n, hn, rfl⟩ := mem_hexText hc
    rw [(hexDigit_facts n hn).1]; exact hn
  · simp only [LongObj.litValue, Bool.false_eq_true, ite_false]
    rw [digitsHv]; simp
theorem remove_absent (p0 : Nat) (p : PStr) : ∀ s : PStr, p0 ∉ s → remove (p0 :: p) s = s
  | [], _ => rfl
  | c :: s, h => by
    simp only [List.mem_cons, not_or] at h
    have ih := remove_absent p0 p s h.2
    unfold remove at ih ⊢
    rw [removeGo, if_neg (by simp [List.isPrefixOf, h.1]), ih]
theorem remove_one (x : Nat) : ∀ s : PStr, remove [x] s = s.filter (· ≠ x)
  | [] => rfl
  | c :: s => by
    have ih := remove_one x s
    unfold remove at ih ⊢
    by_cases h : c = x
    · subst h; rw [removeGo, if_pos (by simp [List.isPrefixOf])]; simpa using ih
    · rw [removeGo, if_neg (by simp [List.isPrefixOf]; exact fun e => h e.symm), ih]; simp [h]
theorem strip_none (s : PStr) (h : ∀ c ∈ s, c ≠ 123 ∧ c ≠ 125) : stripBraces s = s := by
  have key : ∀ l : PStr, (∀ c ∈ l, c ≠ 123 ∧ c ≠ 125) → l.dropWhile (fun c => c = 123 || c = 125) = l := by
    intro l hl
    cases l with
    | nil => rfl
    | cons c l => have := hl c (by simp); rw [List.dropWhile_cons, if_neg (by simp [this.1, this.2])]
  unfold stripBraces
  simp only [key s h, key s.reverse (by simpa using h), List.reverse_reverse]
theorem strip_braces (s : PStr) (h : ∀ c ∈ s, c ≠ 123 ∧ c ≠ 125) (hs : s ≠ []) : stripBraces (123 :: s ++ [125]) = s := by
  have key : ∀ l : PStr, l ≠ [] → (∀ c ∈ l.head?, c ≠ 123 ∧ c ≠ 125) → ∀ r, (l ++ r).dropWhile (fun c => c = 123 || c = 125) = l ++ r := by
    intro l hl hh r
    cases l with
    | nil => exact absurd rfl hl
    | cons c l => have := hh c (by simp); rw [List.cons_append, List.dropWhile_cons, if_neg (by simp [this.1, this.2])]
  unfold stripBraces
  have h1 : (123 :: s ++ [125]).dropWhile (fun c => c = 123 || c = 125) = s ++ [125] := by
    rw [List.cons_append, List.dropWhile_cons, if_pos (by simp), key s hs fun c hc => h c (List.mem_of_mem_head? hc)]
  simp only [h1, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  have h2 := key s.reverse (by simpa using hs) (fun c hc => h c (by simpa using List.mem_of_mem_head? hc)) []
  rw [List.append_nil] at h2
  rw [List.dropWhile_cons, if_pos (by simp), h2, List.reverse_reverse]
/-- The digits of a UUID, with dashes or without. -/
theorem clean_digits (t : PStr) (h : ∀ c ∈ t, c = 45 ∨ ∃ n, n < 16 ∧ c = hexDigit n) (ht : t ≠ []) :
    cleanHex t = t.filter (· ≠ 45) ∧ cleanHex (cs "urn:uuid:" ++ t) = t.filter (· ≠ 45) ∧ cleanHex (123 :: t ++ [125]) = t.filter (· ≠ 45) := by
  have hf : ∀ c ∈ t, c ≠ 117 ∧ c ≠ 123 ∧ c ≠ 125 := by
    intro c hc
    rcases h c hc with rfl | ⟨n, hn, rfl⟩
    · decide
    · have := hexDigit_facts n hn; exact ⟨this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.1⟩
  have hu : 117 ∉ t := fun h => (hf _ h).1 rfl
  have e1 : cs "urn:" = 117 :: [114, 110, 58] := by decide
  have e2 : cs "uuid:" = 117 :: [117, 105, 100, 58] := by decide
  have e3 : cs "-" = [45] := by decide
  have a1 : remove (cs "urn:") (cs "urn:uuid:" ++ t) = cs "uuid:" ++ t := by
    have := remove_absent 117 [114, 110, 58] t hu
    unfold remove at this
    rw [e1, e2, show cs "urn:uuid:" = [117, 114, 110, 58, 117, 117, 105, 100, 58] by decide]
    simp [remove, removeGo, List.isPrefixOf, this]
  have a2 : remove (cs "uuid:") (cs "uuid:" ++ t) = t := by
    have := remove_absent 117 [117, 105, 100, 58] t hu
    unfold remove at this
    rw [e2]
    simp [remove, removeGo, List.isPrefixOf, this]
  refine ⟨?_, ?_, ?_⟩ <;> unfold cleanHex
  · rw [e1, remove_absent _ _ _ hu, e2, remove_absent _ _ _ hu, strip_none t fun c hc => (hf c hc).2, e3, remove_one]
  · rw [a1, a2, strip_none t fun c hc => (hf c hc).2, e3, remove_one]
  · have hu2 : 117 ∉ (123 :: t ++ [125]) := by simp [hu]
    rw [e1, remove_absent _ _ _ hu2, e2, remove_absent _ _ _ hu2, strip_braces t (fun c hc => (hf c hc).2) ht, e3, remove_one]
theorem filter_hex (b : Bytes) : (hexText b).filter (· ≠ 45) = hexText b := by
  rw [List.filter_eq_self]
  intro c hc
  obtain ⟨n, hn, rfl⟩ := mem_hexText hc
  simpa using (hexDigit_facts n hn).2.2.2.1
theorem ibits_nat (n lo w : Nat) : ibits n lo w = (bits n lo w : Nat) := by simp [ibits, bits]
theorem fields_num (n : Nat) (h : n < 2 ^ 128) : (([(n : Int) / 2 ^ 96, ibits n 80 16, ibits n 64 16, ibits n 56 8, ibits n 48 8, ibits n 0 48] : List Int).zip fieldChecks).find?
      (fun p => p.1 < 0 ∨ p.1 ≥ 2 ^ p.2.1) = none ∧
    pk [32, 16, 16, 8, 8, 48] (([(n : Int) / 2 ^ 96, ibits n 80 16, ibits n 64 16, ibits n 56 8, ibits n 48 8, ibits n 0 48] : List Int).map Int.toNat) = n := by
  have e : (n : Int) / 2 ^ 96 = ((n / 2 ^ 96 : Nat) : Int) := by simp
  rw [e]
  simp only [ibits_nat]
  constructor
  · rw [List.find?_eq_none]
    intro p hp
    simp only [fieldChecks, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> simp only [decide_eq_true_eq]
    · omega
    · have := bits_lt n 80 16; omega
    · have := bits_lt n 64 16; omega
    · have := bits_lt n 56 8; omega
    · have := bits_lt n 48 8; omega
    · have := bits_lt n 0 48; omega
  · simp only [List.map_cons, List.map_nil, Int.toNat_natCast, pk, List.sum_cons, List.sum_nil, bits]; omega
/-- `UUID(str(u)) == u`, and the same for `u.hex`, `u.urn`, `'{' + str(u) + '}'`, `bytes=u.bytes`, `bytes_le=u.bytes_le`, `fields=u.fields` and `int=u.int`,
for every UUID. -/
def RoundTrip : Prop := ∀ (x : Int) (s : Safe), 0 ≤ x → x < 2 ^ 128 → let u : UUID := ⟨x, s⟩
  ∃ t h r b l, str u = .ok t ∧ hex u = .ok h ∧ urn u = .ok r ∧ bytes u = .ok b ∧ bytesLe u = .ok l ∧
    init { hex := some t, safe := s } = .ok u ∧ init { hex := some h, safe := s } = .ok u ∧ init { hex := some r, safe := s } = .ok u ∧
    init { hex := some (123 :: t ++ [125]), safe := s } = .ok u ∧ init { bytes := some (.bytes b), safe := s } = .ok u ∧
    init { bytesLe := some (.bytes l), safe := s } = .ok u ∧ init { fields := some (fields u), safe := s } = .ok u ∧ init { int := some (toInt u), safe := s } = .ok u
theorem roundTrip_proven : RoundTrip := by
  intro x s h0 h1
  obtain ⟨b, hl, rfl⟩ := bytes_ex x h0 h1
  have hi : init { int := some (fromBytes b : Int), safe := s } = .ok ⟨fromBytes b, s⟩ := by rw [init_int, if_neg (by omega)]
  have hf := (fieldsRow_proven (fromBytes b) s).2.2.2.2.2.2.2
  have hfi : init { fields := some (fields ⟨fromBytes b, s⟩), safe := s } = .ok ⟨fromBytes b, s⟩ := by
    rw [init_is.fields, hf, if_pos (by simp)]
    obtain ⟨n1, n2⟩ := fields_num (fromBytes b) (by omega)
    rw [n1]; dsimp only; rw [n2]; exact hi
  match b, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, ba, bb, bc, bd, be, bf], hl =>
    obtain ⟨t1, t2, t3, t4, t5, _⟩ := textRow_proven.2.2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ba bb bc bd be bf s
    let B : Bytes := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, ba, bb, bc, bd, be, bf]
    let T : PStr := hexText [b0, b1, b2, b3] ++ [45] ++ hexText [b4, b5] ++ [45] ++ hexText [b6, b7] ++ [45] ++ hexText [b8, b9] ++ [45] ++ hexText [ba, bb, bc, bd, be, bf]
    have hT : T.filter (· ≠ 45) = hexText B := by
      simp only [T, List.filter_append, filter_hex, show ([45] : PStr).filter (· ≠ 45) = [] from rfl, List.append_nil]; rfl
    have hm : ∀ c ∈ T, c = 45 ∨ ∃ n, n < 16 ∧ c = hexDigit n := by
      intro c hc
      simp only [T, List.mem_append, List.mem_singleton] at hc
      rcases hc with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;> first | exact .inl h | exact .inr (mem_hexText h)
    obtain ⟨c1, c2, c3⟩ := clean_digits T hm (by simp [T])
    obtain ⟨c4, _⟩ := clean_digits (hexText B) (fun c hc => .inr (mem_hexText hc)) (by simp [B, hexText])
    rw [hT] at c1 c2 c3; rw [filter_hex] at c4
    have hex32 : (hexText B).length = 32 := by rw [hexText_length]; rfl
    have go : ∀ h : PStr, cleanHex h = hexText B → init { hex := some h, safe := s } = .ok ⟨fromBytes B, s⟩ := by
      intro h e
      rw [init_is.hex, e, if_pos hex32, hexInt_text B rfl]; exact hi
    refine ⟨_, _, _, _, _, t4, t3, t5, t1, t2, go _ c1, go _ c4, go _ c2, go _ c3, ?_, ?_, hfi, hi⟩
    · rw [init_is.bytes, if_pos (by simp)]; exact hi
    · rw [init_is.bytesLe, if_pos (by simp)]; exact hi
end PyLean.CoreLibs.UuidMod
