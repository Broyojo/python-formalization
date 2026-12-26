import PyLean.TextLibs.QuopriSpec

/-!
What the helpers of `Lib/quopri.py` give for real `bytes`, of any length: `encode` and `decode` pass one byte, `unhex` gets
two. They run no code of the user on them, so the state stays, in every world.
-/

namespace PyLean.TextLibs.Quopri.Any

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

open PyLean PyLean.TextLibs.Binascii
open PyLean.CoreLibs.Functools.Eff (EM Ref raise tryE lift bind_run pure_run raise_run ite_run)
open PyLean.TextLibs.Base64 (Val BWorld Hdl whileE now cps txt)

variable {σ α β : Type}

/-! ### Runs -/

theorem truth_bool (W : QWorld σ) (b : Bool) (s : σ) : W.truth (.bool b) s = (.ok b, s) := W.truth_v _ s rfl
theorem truth_bytes (W : QWorld σ) (b : List Nat) (s : σ) : W.truth (.bytes b) s = (.ok (!b.isEmpty), s) := W.truth_v _ s rfl

theorem assertBytes_run (W : QWorld σ) (v : Val) (hv : v.exact = true) (s : σ) :
    assertBytes W v s = (if v.isBytesV then .ok () else .error (.assertionError ""), s) := by
  simp only [assertBytes, bind_run, W.isBytes_v v s hv, ite_run, pure_run, raise_run]
  split <;> rfl

theorem between_run (W : QWorld σ) (b : List Nat) (lo hi : Nat) (s : σ) :
    betweenE W (.bytes b) lo hi s = (.ok (.bool (leB [lo] b && leB b [hi])), s) := by
  simp only [betweenE, bind_run, W.cmp_bytes, truth_bool, ite_run, pure_run, Cmp.run]
  cases leB [lo] b <;> simp

/-! ### `needsquoting` -/

/-- `needsquoting` for a `bytes`. One byte `c`: a space or tab gives `quotetabs`, `_` gives `header`, both the object itself;
any other byte gives a `bool`, true for `=`, for a byte below 32 and for one above 126. Any other length: `b''` and `b' \t'`
are pieces of `b' \t'` and give `quotetabs`; the rest is `True` unless its first byte is from 32 to 125. A
value of another built-in type is an `AssertionError`. -/
def NeedsquotingLaw : Prop :=
  ∀ (σ : Type) (W : QWorld σ) (q h : Val) (s : σ),
    (∀ c, needsquotingE W (.bytes [c]) q h s =
      (.ok (if c = 32 ∨ c = 9 then q else if c = 95 then h else .bool (decide (c = 61 ∨ c < 32 ∨ 126 < c))), s)) ∧
    (∀ b, b.length ≠ 1 → needsquotingE W (.bytes b) q h s =
      (.ok (if b = [] ∨ b = [32, 9] then q else .bool (decide (∀ c, b.head? = some c → c < 32 ∨ 125 < c))), s)) ∧
    (∀ v, v.exact = true → v.isBytesV = false → needsquotingE W v q h s = (.error (.assertionError ""), s))

theorem needs_run (W : QWorld σ) (b : List Nat) (q h : Val) (s : σ) :
    needsquotingE W (.bytes b) q h s = (.ok (if within b [32, 9] then q else if b = [95] then h else
      if b = [61] then .bool true else .bool (!(leB [32] b && leB b [126]))), s) := by
  simp only [needsquotingE, bind_run, assertBytes_run W (.bytes b) rfl, Val.isBytesV, if_true, W.elem_bytes, ite_run, pure_run,
    W.cmp_bytes, truth_bool, Cmp.run, between_run]
  split
  · rfl
  · by_cases h1 : b = [95]
    · simp [h1]
    · by_cases h2 : b = [61]
      · simp [h2]
      · simp [h1, h2]

theorem needsquotingLaw_proven : NeedsquotingLaw := by
  intro σ W q h s
  refine ⟨fun c => ?_, fun b hb => ?_, fun v hv hb => ?_⟩
  · rw [needs_run]
    have e : within [c] [32, 9] = decide (c = 32 ∨ c = 9) := by
      rw [Bool.eq_iff_iff]; simp [within, List.isPrefixOf]
    rw [e]
    by_cases h1 : c = 32 ∨ c = 9
    · simp [h1]
    · by_cases h2 : c = 95
      · simp [h2]
      · by_cases h3 : c = 61
        · simp [h3]
        · simp only [h1, decide_false, Bool.false_eq_true, if_false, List.cons.injEq, and_true, h2, h3, false_or, leB]
          congr 3
          rw [Bool.eq_iff_iff]
          simp
          omega
  · rw [needs_run]
    match b, hb with
    | [], _ => simp [within]
    | [_], h => exact absurd rfl h
    | c :: d :: l, _ =>
      have e : within (c :: d :: l) [32, 9] = decide (c :: d :: l = [32, 9]) := by
        rw [Bool.eq_iff_iff]; cases l <;> simp [within, List.isPrefixOf]
      rw [e]
      by_cases h1 : c :: d :: l = [32, 9]
      · simp [h1]
      · simp only [h1, decide_false, Bool.false_eq_true, if_false, reduceCtorEq, false_or, List.cons.injEq, and_false, leB,
          List.head?_cons, Option.some.injEq, forall_eq']
        congr 3
        rw [Bool.eq_iff_iff]
        simp
        omega
  · simp only [needsquotingE, bind_run, assertBytes_run W v hv, hb, Bool.false_eq_true, if_false]

/-! ### `quote` -/

/-- `quote` for a `bytes`: `=` and the two digits of the byte in `0123456789ABCDEF`; for any other length, and for a value of
another built-in type, an `AssertionError`. -/
def QuoteLaw : Prop :=
  ∀ (σ : Type) (W : QWorld σ) (s : σ),
    (∀ c, c < 256 → quoteE W (.bytes [c]) s =
      (.ok [61, (cps "0123456789ABCDEF").getD (c / 16) 0, (cps "0123456789ABCDEF").getD (c % 16) 0], s)) ∧
    (∀ b, b.length ≠ 1 → quoteE W (.bytes b) s = (.error (.assertionError ""), s)) ∧
    (∀ v, v.exact = true → v.isBytesV = false → quoteE W v s = (.error (.assertionError ""), s))

theorem quoteLaw_proven : QuoteLaw := by
  intro σ W s
  refine ⟨fun c hc => ?_, fun b hb => ?_, fun v hv hb => ?_⟩
  · rw [quote_byte W c hc]
    have key : ∀ d, d < 16 → upperDigit d = (cps "0123456789ABCDEF").getD d 0 := by decide +kernel
    rw [key _ (by omega), key _ (by omega)]
  · have : ¬ ((b.length : Int) = 1) := by omega
    simp only [quoteE, bind_run, assertBytes_run W (.bytes b) rfl, Val.isBytesV, if_true, W.len_bytes, ite_run, this, if_false,
      raise_run]
  · simp only [quoteE, bind_run, assertBytes_run W v hv, hb, Bool.false_eq_true, if_false]

/-! ### `ishex` -/

/-- `ishex` for a `bytes`, always a `bool`. One byte: true for the 22 digits `0-9`, `a-f`, `A-F`, and for nothing else. Any
other length: the comparisons are lexicographic, so it is true when the first byte is a digit other than `9`, `f` and `F`.
A value of another built-in type is an `AssertionError`. -/
def IshexLaw : Prop :=
  ∀ (σ : Type) (W : QWorld σ) (s : σ),
    (∀ c, ishexE W (.bytes [c]) s = (.ok (.bool (decide (c ∈ cps "0123456789abcdefABCDEF"))), s)) ∧
    (∀ b, b.length ≠ 1 → ishexE W (.bytes b) s =
      (.ok (.bool (decide (∃ c, b.head? = some c ∧ c ∈ cps "012345678abcdeABCDE"))), s)) ∧
    (∀ v, v.exact = true → v.isBytesV = false → ishexE W v s = (.error (.assertionError ""), s))

theorem ishex_run (W : QWorld σ) (b : List Nat) (s : σ) :
    ishexE W (.bytes b) s = (.ok (.bool ((leB [48] b && leB b [57]) || (leB [97] b && leB b [102]) || (leB [65] b && leB b [70]))), s) := by
  simp only [ishexE, bind_run, assertBytes_run W (.bytes b) rfl, Val.isBytesV, if_true, between_run, truth_bool, ite_run, pure_run]
  cases (leB [48] b && leB b [57]) <;> cases (leB [97] b && leB b [102]) <;> simp

theorem ishexLaw_proven : IshexLaw := by
  have e1 : cps "0123456789abcdefABCDEF" = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102, 65, 66, 67, 68, 69, 70] := by
    decide +kernel
  have e2 : cps "012345678abcdeABCDE" = [48, 49, 50, 51, 52, 53, 54, 55, 56, 97, 98, 99, 100, 101, 65, 66, 67, 68, 69] := by decide +kernel
  intro σ W s
  refine ⟨fun c => ?_, fun b hb => ?_, fun v hv hb => ?_⟩
  · rw [ishex_run, e1]
    congr 3
    rw [Bool.eq_iff_iff]
    simp [leB]
    omega
  · rw [ishex_run, e2]
    match b, hb with
    | [], _ => simp [leB]
    | [_], h => exact absurd rfl h
    | c :: d :: l, _ =>
      congr 3
      rw [Bool.eq_iff_iff]
      simp [leB]
      omega
  · simp only [ishexE, bind_run, assertBytes_run W v hv, hb, Bool.false_eq_true, if_false]

/-! ### `unhex` -/

theorem hexValue_eq : ∀ c, c < 256 → hexValue c = if 48 ≤ c ∧ c ≤ 57 then some (c - 48) else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
      else if 65 ≤ c ∧ c ≤ 70 then some (c - 55) else none := by decide +kernel

/-- The number with these digits, or the first byte that is no digit. -/
def readHex : List Nat → Nat → Nat ⊕ Nat
  | [], n => .inl n
  | c :: l, n => match hexValue c with
    | some d => readHex l (n * 16 + d)
    | none => .inr c

theorem unhexPass_run (W : QWorld σ) (c : Nat) (hc : c < 256) (l : List Nat) (n : Nat) (s : σ) :
    unhexPass W (.ints (c :: l), n) s = match hexValue c with
      | some d => (.ok (.inl (.ints l, n * 16 + d)), s)
      | none => (.error (.assertionError ("non-hex digit " ++ txt (Path.bytesReprNt [c]))), s) := by
  have h1 : (0 : Int) ≤ c ∧ (c : Int) < 256 := by omega
  simp only [unhexPass, nextE, bind_run, pure_run, toByteE, W.index_int (.int c) c s rfl, h1, and_self, if_true, Int.toNat_natCast,
    digit_eq hc]
  cases hexValue c <;> simp only [pure_run, raise_run]

theorem unhex_loop (W : QWorld σ) : ∀ (l : List Nat) (n f : Nat) (s : σ), (∀ x ∈ l, x < 256) → l.length < f →
    whileE (unhexPass W) f (.ints l, n) s = (match readHex l n with
      | .inl v => .ok v
      | .inr c => .error (.assertionError ("non-hex digit " ++ txt (Path.bytesReprNt [c]))), s)
  | l, n, 0, s, _, hf => by omega
  | [], n, f + 1, s, _, _ => by simp only [whileE, unhexPass, nextE, bind_run, pure_run, readHex]
  | c :: l, n, f + 1, s, hb, hf => by
    simp only [whileE, bind_run, unhexPass_run W c (hb c (by simp)), readHex]
    cases hexValue c with
    | none => rfl
    | some d => exact unhex_loop W l _ f s (fun x hx => hb x (by simp [hx])) (by simp only [List.length_cons] at hf; omega)

theorem unhex_run (W : QWorld σ) (l : List Nat) (f : Nat) (s : σ) (hb : ∀ x ∈ l, x < 256) (hf : l.length < f) :
    unhexE W f (.bytes l) s = (match readHex l 0 with
      | .inl v => .ok v
      | .inr c => .error (.assertionError ("non-hex digit " ++ txt (Path.bytesReprNt [c]))), s) := by
  simp only [unhexE, bind_run, W.iter_bytes, unhex_loop W l 0 f s hb hf]

theorem hexValue_lt {c d : Nat} (h : hexValue c = some d) : d < 16 := by
  unfold hexValue at h
  split at h
  · rename_i e he
    cases h
    exact List.mem_range.1 (List.mem_of_find?_eq_some he)
  · exact List.mem_range.1 (List.mem_of_find?_eq_some h)

theorem readHex_digits : ∀ (l : List Nat) (n v : Nat), readHex l n = .inl v →
    v / 16 ^ l.length = n ∧ ∀ (i c : Nat), l[i]? = some c → hexValue c = some (v / 16 ^ (l.length - 1 - i) % 16)
  | [], n, v, h => by
    simp only [readHex, Sum.inl.injEq] at h
    subst h
    simp
  | c :: l, n, v, h => by
    simp only [readHex] at h
    split at h
    · rename_i d hd
      obtain ⟨h1, h2⟩ := readHex_digits l _ v h
      have hlt := hexValue_lt hd
      refine ⟨?_, fun i x hi => ?_⟩
      · rw [List.length_cons, Nat.pow_succ, ← Nat.div_div_eq_div_mul, h1]; omega
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, h1, hd]
          congr 1; omega
        | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          have := h2 i x hi
          simpa only [List.length_cons, Nat.add_sub_cancel, show l.length - (i + 1) = l.length - 1 - i by omega] using this
    · exact absurd h (by simp)

theorem readHex_inr : ∀ (l : List Nat) (n x : Nat), readHex l n = .inr x →
    ∃ a b, l = a ++ x :: b ∧ (∀ y ∈ a, hexValue y ≠ none) ∧ hexValue x = none
  | [], n, x, h => by simp [readHex] at h
  | c :: l, n, x, h => by
    simp only [readHex] at h
    split at h
    · rename_i d hd
      obtain ⟨a, b, h1, h2, h3⟩ := readHex_inr l _ x h
      exact ⟨c :: a, b, by simp [h1], by simp [hd]; simpa using h2, h3⟩
    · rename_i hd
      simp only [Sum.inr.injEq] at h
      subst h
      exact ⟨[], l, rfl, by simp, hd⟩

theorem readHex_split : ∀ (a b : List Nat) (x n : Nat), (∀ y ∈ a, hexValue y ≠ none) → hexValue x = none →
    readHex (a ++ x :: b) n = .inr x
  | [], b, x, n, _, hx => by simp only [List.nil_append, readHex, hx]
  | c :: a, b, x, n, ha, hx => by
    simp only [List.cons_append, readHex]
    cases hc : hexValue c with
    | none => exact absurd hc (ha c (by simp))
    | some d => exact readHex_split a b x _ (fun y hy => ha y (by simp [hy])) hx

theorem readHex_ok : ∀ (l : List Nat) (n : Nat), (∀ y ∈ l, hexValue y ≠ none) → ∃ v, readHex l n = .inl v
  | [], n, _ => ⟨n, rfl⟩
  | c :: l, n, h => by
    simp only [readHex]
    cases hc : hexValue c with
    | none => exact absurd hc (h c (by simp))
    | some d => exact readHex_ok l _ fun y hy => h y (by simp [hy])

/-- `unhex` for a `bytes` of any length: when all of it is hexadecimal digits, the number `v < 16 ** len(b)` whose digits, first
the most significant, are those of `b`; otherwise an `AssertionError` with the `repr` of the first byte `x` that is no digit.
`hexValue c = d` says that `c` is the digit `d`, in upper or lower case. Nothing else is a result: `fuel` only has to exceed the
length. -/
def UnhexLaw : Prop :=
  (∀ c d, hexValue c = some d ↔ (cps "0123456789ABCDEF")[d]? = some c ∨ (cps "0123456789abcdef")[d]? = some c) ∧
  ∀ (σ : Type) (W : QWorld σ) (b : List Nat) (fuel : Nat) (s : σ), (∀ x ∈ b, x < 256) → b.length < fuel →
    ((∀ x ∈ b, hexValue x ≠ none) → ∃ v, unhexE W fuel (.bytes b) s = (.ok v, s) ∧ v < 16 ^ b.length ∧
      ∀ i c, b[i]? = some c → hexValue c = some (v / 16 ^ (b.length - 1 - i) % 16)) ∧
    (∀ l r x, b = l ++ x :: r → (∀ y ∈ l, hexValue y ≠ none) → hexValue x = none →
      unhexE W fuel (.bytes b) s = (.error (.assertionError ("non-hex digit " ++ txt (Path.bytesReprNt [x]))), s))

theorem unhexLaw_proven : UnhexLaw := by
  refine ⟨fun c d => ?_, fun σ W b fuel s hb hf => ⟨fun h => ?_, fun l r x hs hl hx => ?_⟩⟩
  · have k1 : ∀ d, d < 16 → ∀ c, c < 256 → (hexValue c = some d ↔ (cps "0123456789ABCDEF")[d]? = some c ∨ (cps "0123456789abcdef")[d]? = some c) := by
      decide +kernel
    have k2 : ∀ d, d < 16 → upperDigit d < 256 := by decide
    have k3 : (cps "0123456789ABCDEF").length = 16 ∧ (cps "0123456789abcdef").length = 16 ∧
        (∀ x ∈ cps "0123456789ABCDEF", x < 256) ∧ (∀ x ∈ cps "0123456789abcdef", x < 256) := by decide +kernel
    constructor
    · intro h
      have hd := hexValue_lt h
      have hc : c < 256 := by
        unfold hexValue at h
        split at h
        · rename_i e he
          have := List.find?_some he
          simp only [beq_iff_eq] at this
          cases h
          exact this ▸ k2 _ hd
        · have := List.find?_some h
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
          omega
      exact (k1 d hd c hc).1 h
    · intro h
      have hd : d < 16 := by
        rcases h with h | h
        · have := (List.getElem?_eq_some_iff.1 h).1; omega
        · have := (List.getElem?_eq_some_iff.1 h).1; omega
      have hc : c < 256 := by
        rcases h with h | h
        · exact k3.2.2.1 c (List.mem_of_getElem? h)
        · exact k3.2.2.2 c (List.mem_of_getElem? h)
      exact (k1 d hd c hc).2 h
  · obtain ⟨v, hv⟩ := readHex_ok b 0 h
    obtain ⟨h1, h2⟩ := readHex_digits b 0 v hv
    refine ⟨v, by rw [unhex_run W b fuel s hb hf, hv], ?_, h2⟩
    have hp : 0 < 16 ^ b.length := Nat.pos_of_ne_zero (by simp)
    exact (Nat.div_eq_zero_iff_lt hp).1 h1
  · rw [unhex_run W b fuel s hb hf, hs, readHex_split l r x 0 hl hx]

end PyLean.TextLibs.Quopri.Any
