import PyLean.LongObj.AsByteArray
import PyLean.MathInt.Bytes

/-!
Proof of `AsByteArrayStores`: `asByteArrayW`, the mirror of `_PyLong_AsByteArray`
(`Objects/longobject.c:1108-1254`, CPython 3.15.2) that keeps the bytes stored before each
`goto Overflow` and has the `with_exceptions = 0` mode, against the raising mirror
`MathInt.asByteArray`, whose outcome `MathInt.asByteArray_spec` pins.

The two mirrors run the same loop; `asByteArrayW` differs only in what it returns on the
jump to `Overflow`. So the proof is a simulation: the loops succeed together with the same
state (`loopW_opt`), and on the jump the W loop has stored the low bytes of the value up
to the buffer's end (`loopW_err`).
-/

namespace PyLean.LongObj

open PyLean PyLean.MathInt

/-- The success state of a W run, or `none` for the jump to `Overflow`. -/
def optOf : Except ABState ABState → Option ABState
  | .ok a => some a
  | .error _ => none

theorem storeBytesW_opt (n : Nat) : ∀ fuel st, optOf (storeBytesW n fuel st) = storeBytes n fuel st
  | 0, _ => rfl
  | fuel + 1, st => by
    unfold storeBytesW storeBytes
    by_cases h8 : st.accumbits ≥ 8
    · rw [if_pos h8, if_pos h8]
      by_cases hf : st.out.length ≥ n
      · rw [if_pos hf, if_pos hf]; rfl
      · rw [if_neg hf, if_neg hf]; exact storeBytesW_opt n fuel _
    · rw [if_neg h8, if_neg h8]; rfl

theorem optOf_some {x : Except ABState ABState} {a : ABState} (h : optOf x = some a) : x = .ok a := by
  cases x with
  | ok b => simp only [optOf, Option.some.injEq] at h; rw [h]
  | error _ => simp [optOf] at h

theorem optOf_none {x : Except ABState ABState} (h : optOf x = none) : ∃ s, x = .error s := by
  cases x with
  | ok b => simp [optOf] at h
  | error s => exact ⟨s, rfl⟩

theorem loopW_opt (n : Nat) (twos : Bool) : ∀ ds st,
    optOf (asByteArrayLoopW n twos ds st) = asByteArrayLoop n twos ds st
  | [], _ => rfl
  | d :: ds, st => by
    obtain ⟨⟨e, c'⟩, hp⟩ : ∃ p : Nat × Nat, (if twos then
        (((d ^^^ digitMask) + st.carry) &&& digitMask, ((d ^^^ digitMask) + st.carry) >>> 30)
        else (d, st.carry)) = p := ⟨_, rfl⟩
    simp only [asByteArrayLoopW, asByteArrayLoop, hp]
    generalize hX : storeBytesW n _ _ = x
    rw [← storeBytesW_opt, hX]
    cases x with
    | error s => rfl
    | ok s => exact loopW_opt n twos ds s

/-- Storing bytes up to the jump to `Overflow` leaves the low bytes of `accum` up to the
buffer's end. -/
theorem storeBytesW_err (n : Nat) : ∀ fuel (st s : ABState), st.out.length ≤ n →
    storeBytesW n fuel st = .error s → s.out = st.out ++ lowBytes st.accum (n - st.out.length)
  | 0, _, _, _, h => by simp [storeBytesW] at h
  | fuel + 1, st, s, hn, h => by
    unfold storeBytesW at h
    by_cases h8 : st.accumbits ≥ 8
    · rw [if_pos h8] at h
      by_cases hf : st.out.length ≥ n
      · rw [if_pos hf] at h
        injection h with h
        subst h
        rw [show n - st.out.length = 0 by omega]
        simp [lowBytes]
      · rw [if_neg hf] at h
        have ih := storeBytesW_err n fuel _ s (by simp; omega) h
        rw [ih]
        simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
        obtain ⟨k, hk⟩ : ∃ k, n - st.out.length = k + 1 := ⟨n - st.out.length - 1, by omega⟩
        rw [hk, show n - (st.out.length + 1) = k by omega]
        rfl
    · rw [if_neg h8] at h
      cases h

theorem pow_split_256 {m a : Nat} (h : 8 * m ≤ a) : 2 ^ a = 256 ^ m * 2 ^ (a - 8 * m) := by
  rw [pow256, ← Nat.pow_add]; congr 1; omega

/-- On the jump to `Overflow` from the digit loop, the bytes stored are the low bytes of
the (complemented) value, up to the buffer's end. -/
theorem loopW_err (n : Nat) (twos : Bool) : ∀ (ds : List Nat) (st s : ABState),
    (∀ d ∈ ds, d < 2 ^ 30) → st.carry ≤ 1 → st.accum < 2 ^ st.accumbits → st.accumbits < 8 →
    st.out.length ≤ n → asByteArrayLoopW n twos ds st = .error s →
    s.out = st.out ++ lowBytes (st.accum + 2 ^ st.accumbits * effVal twos ds st.carry)
      (n - st.out.length) := by
  intro ds
  induction ds with
  | nil => intro st s _ _ _ _ _ h; cases h
  | cons d ds ih =>
    intro st s hall hc ha hb hn h
    have hd := hall d (by simp)
    have hrest : ∀ x ∈ ds, x < 2 ^ 30 := fun x hx => hall x (by simp [hx])
    obtain ⟨he, hc'⟩ := effStep_lt twos d st.carry hd hc
    generalize hE : effStep twos d st.carry = E at he hc'
    obtain ⟨e, c'⟩ := E
    simp only at he hc'
    have hstep : (if twos then
        (((d ^^^ digitMask) + st.carry) &&& digitMask, ((d ^^^ digitMask) + st.carry) >>> 30)
        else (d, st.carry)) = (e, c') := by rw [← hE]; rfl
    simp only [asByteArrayLoopW, hstep] at h
    have hor : st.accum ||| (e <<< st.accumbits) = st.accum + e * 2 ^ st.accumbits :=
      or_shift_eq_add _ _ _ ha
    rw [hor] at h
    have hval : effVal twos (d :: ds) st.carry = e + 2 ^ 30 * effVal twos ds c' := by
      simp only [effVal, hE]
    rw [hval]
    have hacc : st.accum + e * 2 ^ st.accumbits < 2 ^ (st.accumbits + 30) := by
      rw [Nat.pow_add, Nat.mul_comm (2 ^ st.accumbits)]
      have : e * 2 ^ st.accumbits + 2 ^ st.accumbits ≤ 2 ^ 30 * 2 ^ st.accumbits := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ he
      omega
    cases ds with
    | nil =>
      simp only [ite_true] at h
      generalize hbl : bitLength (if twos = true then e ^^^ digitMask else e) = bl at h
      generalize hX : storeBytesW n _ _ = x at h
      cases x with
      | ok s1 => cases h
      | error s0 =>
        simp only [Except.error.injEq] at h
        subst h
        have := storeBytesW_err n _ _ s0 (by exact hn) hX
        simp only [effVal, Nat.mul_zero, Nat.add_zero] at this ⊢
        rw [this, Nat.mul_comm e]
    | cons d2 ds2 =>
      simp only [reduceCtorEq, ite_false] at h
      have hsp := storeBytes_spec n (st.accumbits + 30 + 1)
        ⟨st.out, st.accum + e * 2 ^ st.accumbits, st.accumbits + 30, c'⟩ (by simp; omega) hn
      rw [← storeBytesW_opt] at hsp
      simp only at hsp
      generalize hk : (st.accumbits + 30) / 8 = k at hsp
      generalize hab2 : (st.accumbits + 30) % 8 = ab2 at hsp
      have hsplit : st.accumbits + 30 = 8 * k + ab2 := by omega
      generalize hR : effVal twos (d2 :: ds2) c' = R
      generalize hacc' : st.accum + e * 2 ^ st.accumbits = acc at hacc hsp h
      have hpk : 2 ^ (st.accumbits + 30) = 256 ^ k * 2 ^ ab2 := by
        rw [hsplit, Nat.pow_add, Nat.pow_mul]
      have htot : st.accum + 2 ^ st.accumbits * (e + 2 ^ 30 * R) = acc + 256 ^ k * (2 ^ ab2 * R) := by
        rw [← hacc', ← Nat.mul_assoc, ← hpk, Nat.pow_add]
        grind
      rw [htot]
      by_cases hov : st.out.length + k > n
      · rw [if_pos hov] at hsp
        obtain ⟨s0, hs0⟩ := optOf_none hsp
        rw [hs0] at h
        simp only [Except.error.injEq] at h
        subst h
        have := storeBytesW_err n _ _ s0 (by exact hn) hs0
        have h8 : 8 * (n - st.out.length) ≤ ab2 + 8 * k := by omega
        have hm : (acc + 256 ^ k * (2 ^ ab2 * R)) % 256 ^ (n - st.out.length) =
            acc % 256 ^ (n - st.out.length) := by
          generalize hm' : n - st.out.length = m at h8 ⊢
          have e2 : 256 ^ k * 2 ^ ab2 = 2 ^ (8 * k + ab2) := by rw [pow256, ← Nat.pow_add]
          have e3 : 256 ^ m * 2 ^ (ab2 + 8 * k - 8 * m) = 2 ^ (8 * m + (ab2 + 8 * k - 8 * m)) := by
            rw [pow256, ← Nat.pow_add]
          have e4 : 8 * m + (ab2 + 8 * k - 8 * m) = 8 * k + ab2 := by omega
          rw [e4, ← e2] at e3
          have e5 : 256 ^ k * (2 ^ ab2 * R) = 256 ^ m * (2 ^ (ab2 + 8 * k - 8 * m) * R) := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, e3]
          rw [e5, Nat.add_mul_mod_self_left]
        rw [this, lowBytes_mod _ acc _ hm]
      · rw [if_neg hov] at hsp
        have hs1 := optOf_some hsp
        rw [hs1] at h
        simp only at h
        have hlt2 : acc / 256 ^ k < 2 ^ ab2 := by
          apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
          rw [Nat.mul_comm, ← hpk]; exact hacc
        have ih' := ih _ s hrest hc' hlt2 (by show ab2 < 8; omega)
          (by simp [lowBytes_length]; omega) h
        simp only [List.length_append, lowBytes_length, hR] at ih'
        rw [ih']
        have hdiv : (acc + 256 ^ k * (2 ^ ab2 * R)) / 256 ^ k = acc / 256 ^ k + 2 ^ ab2 * R :=
          Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))
        have hmod : (acc + 256 ^ k * (2 ^ ab2 * R)) % 256 ^ k = acc % 256 ^ k := by
          rw [Nat.add_mul_mod_self_left]
        rw [show n - st.out.length = k + (n - (st.out.length + k)) by omega, lowBytes_add,
          lowBytes_mod _ acc k hmod, hdiv, List.append_assoc]

/-- A byte list is the low bytes of its value. -/
theorem lowBytes_bytesVal : ∀ bs : List Nat, AllBytes bs → lowBytes (bytesVal bs) bs.length = bs
  | [], _ => rfl
  | b :: bs, h => by
    have hb := h b (by simp)
    have ih := lowBytes_bytesVal bs (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, lowBytes, bytesVal]
    rw [show (b + 256 * bytesVal bs) / 256 = bytesVal bs by omega, ih]
    congr 1; omega

/-- `asByteArrayW` returns what `asByteArray` returns when that succeeds, and otherwise the
same exception (or none, without `with_exceptions`) with the bytes it stored: none for a
negative value converted unsigned, else the low `n` bytes of the (complemented) value. -/
theorem asByteArrayW_eq (v : Int) (n : Nat) (signed withExc : Bool) :
    asByteArrayW (.ofInt v) n signed withExc =
      match asByteArray v n signed with
      | .ok bs => ⟨.ok (), bs⟩
      | .error e => ⟨.error (if withExc then some e else none),
          if v < 0 ∧ signed = false then [] else
            lowBytes (effVal (decide (v < 0)) (digitsOf v.natAbs)
              (if decide (v < 0) = true then 1 else 0)) n⟩ := by
  have hneg : (Long.ofInt v).neg = decide (v < 0) := rfl
  have hds : (Long.ofInt v).ds = digitsOf v.natAbs := rfl
  unfold asByteArrayW asByteArray
  rw [hneg, hds]
  by_cases hr : v < 0 ∧ signed = false
  · have h1 : (decide (v < 0) = true ∧ ¬signed = true) := by simp [hr.1, hr.2]
    have h2 : (v < 0 ∧ ¬signed = true) := by simp [hr.1, hr.2]
    rw [if_pos h1, if_pos h2]
    simp only [if_pos hr]
  · have h1 : ¬ (decide (v < 0) = true ∧ ¬signed = true) := by
      intro ⟨a, b⟩; exact hr ⟨by simpa using a, by simpa using b⟩
    have h2 : ¬ (v < 0 ∧ ¬signed = true) := by
      intro ⟨a, b⟩; exact hr ⟨a, by simpa using b⟩
    simp only [h1, h2, hr, ite_false]
    obtain ⟨_, hdig, _⟩ := digitsOf_spec v.natAbs
    generalize hc0 : (if decide (v < 0) = true then 1 else 0) = c0
    have hc1 : c0 ≤ 1 := by rw [← hc0]; split <;> omega
    have hopt := loopW_opt n (decide (v < 0)) (digitsOf v.natAbs) ⟨[], 0, 0, c0⟩
    have hspec := asByteArrayLoop_spec n (decide (v < 0)) (digitsOf v.natAbs) ⟨[], 0, 0, c0⟩
      hdig hc1 (by simp) (by simp) (by simp)
    simp only [List.length_nil, Nat.zero_add, Nat.pow_zero, Nat.one_mul, List.nil_append] at hspec
    generalize hEdef : effVal (decide (v < 0)) (digitsOf v.natAbs) c0 = E at hspec ⊢
    generalize effBits (decide (v < 0)) (digitsOf v.natAbs) c0 = L at hspec
    generalize hW : asByteArrayLoopW n (decide (v < 0)) (digitsOf v.natAbs) ⟨[], 0, 0, c0⟩ = w at hopt
    rw [← hopt]
    cases w with
    | error s =>
      have := loopW_err n _ _ _ s hdig hc1 (by simp) (by simp) (by simp) hW
      simp only [List.length_nil, Nat.zero_add, Nat.pow_zero, Nat.one_mul, List.nil_append,
        Nat.sub_zero] at this
      rw [hEdef] at this
      simp only [optOf, this]
    | ok s =>
      rw [← hopt] at hspec
      simp only [optOf] at hspec ⊢
      by_cases hov : L / 8 > n
      · rw [if_pos hov] at hspec; cases hspec
      · rw [if_neg hov] at hspec
        injection hspec with hs
        subst hs
        simp only [lowBytes_length]
        by_cases ha : L % 8 > 0
        · simp only [ha, ite_true]
          by_cases hf : L / 8 ≥ n
          · simp only [hf, ite_true]
            rw [show L / 8 = n by omega]
          · simp only [hf, ite_false]
        · simp only [ha, ite_false]
          by_cases hq : L / 8 = n ∧ signed = true
          · obtain ⟨hq1, hq2⟩ := hq
            simp only [hq1, hq2, and_self, ite_true]
            split <;> simp
          · simp only [hq, ite_false]

/-- `_PyLong_AsByteArray` writes through `p += pincr`: `bytes[0]` upward for little
endian, `bytes[n-1]` downward for big endian (:1141-1148). `init` is the caller's buffer
of `n` bytes; bytes not stored keep their contents. -/
def abWrite (little : Bool) (init stored : List Nat) : List Nat :=
  if little then stored ++ init.drop stored.length
  else init.take (init.length - stored.length) ++ stored.reverse

/-- `_PyLong_AsByteArray(v, bytes, n, little_endian, is_signed, with_exceptions)` on the
caller's buffer `init` (`n = init.length`): the return value and the buffer afterwards. -/
def asByteArrayBuf (v : Long) (init : List Nat) (little signed withExc : Bool) :
    Except (Option PyExc) Unit × List Nat :=
  let r := asByteArrayW v init.length signed withExc
  (r.ret, abWrite little init r.stored)

theorem abWrite_full (little : Bool) {init stored : List Nat} (h : stored.length = init.length) :
    abWrite little init stored = (if little then id else List.reverse) stored := by
  unfold abWrite
  cases little <;> simp [h]

theorem abWrite_nil (little : Bool) (init : List Nat) : abWrite little init [] = init := by
  unfold abWrite
  cases little <;> simp

/-- On the paths that leave `_PyLong_AsByteArray` with a value other than the refusal,
`asByteArray` can only raise "int too big to convert". -/
theorem asByteArray_err (v : Int) (n : Nat) (signed : Bool) (e : PyExc)
    (hs : ¬ (v < 0 ∧ signed = false)) (h : asByteArray v n signed = .error e) :
    e = .overflowError "int too big to convert" := by
  unfold asByteArray at h
  rw [if_neg (by intro ⟨a, b⟩; exact hs ⟨a, by simpa using b⟩)] at h
  simp only at h
  split at h
  · injection h with h; exact h.symm
  · rename_i _ st _
    by_cases ha : st.accumbits > 0
    · rw [if_pos ha] at h
      by_cases hf : st.out.length ≥ n
      · rw [if_pos hf] at h; injection h with h; exact h.symm
      · rw [if_neg hf] at h; cases h
    · rw [if_neg ha] at h
      by_cases hq : st.out.length = n ∧ signed = true
      · rw [if_pos hq] at h
        by_cases hb : decide (n > 0 ∧ st.out.getLastD 0 ≥ 128) = decide (v < 0)
        · rw [if_pos hb] at h; cases h
        · rw [if_neg hb] at h; injection h with h; exact h.symm
      · rw [if_neg hq] at h; cases h

/-- The bytes stored are the low `n` bytes of the two's complement value. -/
theorem asByteArrayW_stored (v : Int) (n : Nat) (signed withExc : Bool) (hs : 0 ≤ v ∨ signed = true) :
    (asByteArrayW (.ofInt v) n signed withExc).stored = lowBytes (v % 2 ^ (8 * n)).toNat n := by
  have hnr : ¬ (v < 0 ∧ signed = false) := by
    intro ⟨a, b⟩; rcases hs with h | h
    · omega
    · rw [b] at h; cases h
  have hP : (0 : Int) < 2 ^ (8 * n) := Int.pow_pos (by decide)
  have hx : (v % 2 ^ (8 * n)).toNat < 256 ^ n := by
    rw [pow256]
    have h1 := Int.emod_lt_of_pos v hP
    have h2 := Int.emod_nonneg v (show (2 : Int) ^ (8 * n) ≠ 0 by omega)
    have : ((2 ^ (8 * n) : Nat) : Int) = 2 ^ (8 * n) := by push_cast; rfl
    omega
  rw [asByteArrayW_eq]
  rcases asByteArray_spec v n signed with ⟨⟨bs, h1, hlen, hall, hval⟩, _⟩ | ⟨⟨e, h1, _⟩, hnf⟩
  · rw [h1]
    simp only
    rw [← lowBytes_bytesVal bs hall, hlen]
    congr 1
    generalize v % 2 ^ (8 * n) = m at hval
    omega
  · rw [h1]
    simp only [hnr, ite_false]
    apply lowBytes_mod
    rw [Nat.mod_eq_of_lt hx, pow256]
    obtain ⟨_, hdig, hdv⟩ := digitsOf_spec v.natAbs
    by_cases hv : 0 ≤ v
    · have hd : decide (v < 0) = false := by simp; omega
      rw [hd]
      simp only [Bool.false_eq_true, ite_false]
      rw [effVal_unsigned, hdv]
      have e1 : ((v.natAbs % 2 ^ (8 * n) : Nat) : Int) = v % 2 ^ (8 * n) := by
        rw [Int.natCast_emod]; push_cast; congr 1; omega
      rw [← e1]; rfl
    · have hd : decide (v < 0) = true := by simp; omega
      rw [hd]
      simp only [ite_true]
      have hs' : signed = true := by rcases hs with h | h; omega; exact h
      subst hs'
      have hV : 1 ≤ v.natAbs := by omega
      obtain ⟨hE, _, _⟩ := twos_facts v.natAbs hV
      have hK := (digitCount_spec v.natAbs).1
      generalize effVal true (digitsOf v.natAbs) 1 = E at hE
      generalize 30 * digitCount v.natAbs = K at hE hK
      have hfit : ¬ (-(2 ^ (8 * n) : Int) ≤ 2 * v ∧ 2 * v < 2 ^ (8 * n)) := by
        simpa [FitsBytes] using hnf
      have h8 : 8 * n ≤ K := by
        refine Classical.byContradiction fun hc => ?_
        have : 2 ^ (K + 1) ≤ 2 ^ (8 * n) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.pow_succ] at this
        have : ((2 ^ (8 * n) : Nat) : Int) ≥ 2 * (v.natAbs : Int) := by exact_mod_cast (by omega)
        push_cast at this
        exact hfit ⟨by omega, by omega⟩
      have hsplit : 2 ^ K = 2 ^ (8 * n) * 2 ^ (K - 8 * n) := by
        rw [← Nat.pow_add]; congr 1; omega
      have e1 : ((E % 2 ^ (8 * n) : Nat) : Int) = v % 2 ^ (8 * n) := by
        rw [Int.natCast_emod]
        have : (E : Int) = v + 2 ^ (8 * n) * (2 ^ (K - 8 * n) : Nat) := by
          have : ((E + v.natAbs : Nat) : Int) = ((2 ^ (8 * n) * 2 ^ (K - 8 * n) : Nat) : Int) := by
            rw [← hsplit, hE]
          push_cast at this ⊢
          omega
        rw [this]
        push_cast
        rw [Int.add_mul_emod_self_left]
      rw [← e1]; rfl

/-- `_PyLong_AsByteArray` on the caller's buffer of `n` bytes, for every int, buffer, byte
order and both values of `is_signed` and `with_exceptions`. When `v >= 0` or the conversion
is signed, all `n` bytes are written with the low bytes of the two's complement value, in
the requested order, whether or not the call succeeds; it returns 0 exactly when `v` fits,
and on failure sets OverflowError("int too big to convert") only with `with_exceptions`.
A negative `v` converted unsigned is refused before any byte is written. -/
def AsByteArrayStores : Prop :=
  ∀ (v : Int) (n : Nat) (init : List Nat) (little signed withExc : Bool), init.length = n →
    ((0 ≤ v ∨ signed = true) →
      (asByteArrayBuf (.ofInt v) init little signed withExc).2 =
        (if little then id else List.reverse) (lowBytes (v % 2 ^ (8 * n)).toNat n) ∧
      (FitsBytes v n signed → (asByteArrayBuf (.ofInt v) init little signed withExc).1 = .ok ()) ∧
      (¬ FitsBytes v n signed → (asByteArrayBuf (.ofInt v) init little signed withExc).1 =
        .error (if withExc then some (.overflowError "int too big to convert") else none))) ∧
    (v < 0 → signed = false → asByteArrayBuf (.ofInt v) init little signed withExc =
      (.error (if withExc then some (.overflowError "can't convert negative int to unsigned")
        else none), init))

theorem asByteArrayStores_proven : AsByteArrayStores := by
  intro v n init little signed withExc hn
  subst hn
  refine ⟨fun hs => ⟨?_, fun hf => ?_, fun hf => ?_⟩, fun hv hs => ?_⟩
  · simp only [asByteArrayBuf]
    rw [asByteArrayW_stored v _ signed withExc hs, abWrite_full _ (lowBytes_length _ _)]
  · have hnr : ¬ (v < 0 ∧ signed = false) := by
      intro ⟨a, b⟩; rcases hs with h | h
      · omega
      · rw [b] at h; cases h
    simp only [asByteArrayBuf]
    rw [asByteArrayW_eq]
    rcases asByteArray_spec v init.length signed with ⟨⟨bs, h1, _⟩, _⟩ | ⟨_, hnf⟩
    · rw [h1]
    · exact absurd hf hnf
  · have hnr : ¬ (v < 0 ∧ signed = false) := by
      intro ⟨a, b⟩; rcases hs with h | h
      · omega
      · rw [b] at h; cases h
    simp only [asByteArrayBuf]
    rw [asByteArrayW_eq]
    rcases asByteArray_spec v init.length signed with ⟨_, hfit⟩ | ⟨⟨e, h1, _⟩, _⟩
    · exact absurd hfit hf
    · rw [h1, asByteArray_err v _ signed e hnr h1]
  · subst hs
    simp only [asByteArrayBuf]
    rw [asByteArrayW_eq]
    have h1 : asByteArray v init.length false =
        .error (.overflowError "can't convert negative int to unsigned") := by
      unfold asByteArray; rw [if_pos ⟨hv, by simp⟩]
    rw [h1]
    simp only [hv, and_self, ite_true, abWrite_nil]

end PyLean.LongObj
