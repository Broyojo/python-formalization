import PyLean.Ipaddress.FactoryBounds

/-!
Properties of construction (`Factory.lean`), CPython 3.15.2 `Lib/ipaddress.py`.
-/

namespace PyLean.Ipaddress

open PyLean

/-! ## Lemmas -/

theorem ipv4Init_str_lt (s : List Char) (ip : Nat) (h : ipv4Init (.str s) = .ok ip) : ip < 2 ^ 32 := by
  simp only [ipv4Init] at h
  split at h
  · cases h
  · exact ipIntFromString4_lt s ip h

theorem ipv6Init_str_lt (s : List Char) (ip : Nat) (sc : Option (List Char))
    (h : ipv6Init (.str s) = .ok (ip, sc)) : ip < 2 ^ 128 := by
  simp only [ipv6Init, ipv6InitStr, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i r _
      obtain ⟨addr, scope⟩ := r
      dsimp only at h
      split at h
      · cases h
      · rename_i n hn
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        exact ipIntFromString6_lt addr n hn

theorem checkInt_lt (bits : Nat) (v : Int) (ip : Nat) (h : checkIntAddress bits v = .ok ip) :
    ip < 2 ^ bits ∧ (ip : Int) = v := by
  unfold checkIntAddress at h
  split at h
  · simp only [bind, Except.bind, fmtIntD] at h; split at h <;> cases h
  · split at h
    · simp only [bind, Except.bind, fmtIntD] at h; split at h <;> cases h
    · cases h
      have hA : allOnes bits + 1 = 2 ^ bits := by
        unfold allOnes; have := Nat.two_pow_pos bits; omega
      omega

theorem checkPacked_ok (bits n : Nat) (b : List Nat) (h : checkPackedAddress bits n b = .ok ()) :
    b.length = n := by
  unfold checkPackedAddress at h
  split at h
  · cases h
  · omega

theorem addrInit_lt (bits : Nat) (hb : bits = 32 ∨ bits = 128) (a : AObj) (ha : a.BytesOk)
    (ip : Nat) (sc : Option (List Char)) (h : addrInit bits a = .ok (ip, sc)) : ip < 2 ^ bits := by
  rcases hb with rfl | rfl
  · cases a with
    | int v =>
      simp only [addrInit, ↓reduceIte, ipv4Init] at h
      cases hc : checkIntAddress 32 v with
      | error e => rw [hc] at h; cases h
      | ok x => rw [hc] at h; cases h; exact (checkInt_lt 32 v ip hc).1
    | bytes b =>
      simp only [addrInit, ↓reduceIte, ipv4Init, bind, Except.bind] at h
      cases hc : checkPackedAddress 32 4 b with
      | error e => rw [hc] at h; cases h
      | ok u =>
        rw [hc] at h; cases h
        have hl := checkPacked_ok 32 4 b hc
        have := fromBytesBig_lt b ha
        rw [hl] at this; simpa using this
    | str s =>
      simp only [addrInit, ↓reduceIte] at h
      cases hc : ipv4Init (.str s) with
      | error e => rw [hc] at h; cases h
      | ok x => rw [hc] at h; cases h; exact ipv4Init_str_lt s ip hc
    | obj r =>
      simp only [addrInit, bind, Except.bind] at h
      cases r with
      | error e => cases h
      | ok s =>
        simp only [addrInitObjStr, ↓reduceIte] at h
        split at h
        · cases h
        · cases hc : ipv4Init (.str s) with
          | error e => rw [hc] at h; cases h
          | ok x => rw [hc] at h; cases h; exact ipv4Init_str_lt s ip hc
  · cases a with
    | int v =>
      simp only [addrInit, show ¬ (128 = 32) by decide, ↓reduceIte, ipv6Init, bind, Except.bind] at h
      cases hc : checkIntAddress 128 v with
      | error e => rw [hc] at h; cases h
      | ok x =>
        rw [hc] at h; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact (checkInt_lt 128 v x hc).1
    | bytes b =>
      simp only [addrInit, show ¬ (128 = 32) by decide, ↓reduceIte, ipv6Init, bind, Except.bind] at h
      cases hc : checkPackedAddress 128 16 b with
      | error e => rw [hc] at h; cases h
      | ok u =>
        rw [hc] at h; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        have hl := checkPacked_ok 128 16 b hc
        have := fromBytesBig_lt b ha
        rw [hl] at this; rw [← h.1]; simpa using this
    | str s =>
      simp only [addrInit, show ¬ (128 = 32) by decide, ↓reduceIte] at h
      exact ipv6Init_str_lt s ip sc h
    | obj r =>
      simp only [addrInit, bind, Except.bind] at h
      cases r with
      | error e => cases h
      | ok s =>
        simp only [addrInitObjStr, show ¬ (128 = 32) by decide, ↓reduceIte] at h
        split at h
        · cases h
        · exact ipv6Init_str_lt s ip sc h

theorem prefixFromPrefixString_le (maxp : Nat) (s : List Char) (p : Nat)
    (h : prefixFromPrefixString maxp s = .ok p) : p ≤ maxp := by
  unfold prefixFromPrefixString reportInvalidNetmask at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h; assumption
      · cases h

theorem prefixFromIpInt_le (bits n p : Nat) (h : prefixFromIpInt bits n = .ok p) : p ≤ bits := by
  unfold prefixFromIpInt at h
  dsimp only at h
  split at h
  · split at h <;> cases h
  · cases h; omega

theorem makeNetmaskStr_le (bits : Nat) (s : List Char) (p : Nat) (h : makeNetmaskStr bits s = .ok p) :
    p ≤ bits := by
  unfold makeNetmaskStr at h
  split at h
  · rename_i hb
    subst hb
    unfold makeNetmask4 at h
    split at h
    · cases h; exact prefixFromPrefixString_le 32 s p (by assumption)
    · unfold prefixFromIpString at h
      split at h
      · unfold reportInvalidNetmask at h; cases h
      · cases h
      · split at h
        · cases h; exact prefixFromIpInt_le 32 _ p (by assumption)
        · split at h
          · cases h; exact prefixFromIpInt_le 32 _ p (by assumption)
          · unfold reportInvalidNetmask at h; cases h
          · cases h
        · cases h
    · cases h
  · exact prefixFromPrefixString_le bits s p h

theorem makeNetmaskBytes_le (bits : Nat) (b : List Nat) (p : Nat) (h : makeNetmaskBytes bits b = .ok p) :
    p ≤ bits := by
  have key : ∀ m, prefixFromPrefixBytes m b = .ok p → p ≤ m := by
    intro m h'
    unfold prefixFromPrefixBytes reportInvalidNetmask at h'
    split at h'
    · cases h'
    · split at h'
      · cases h'
      · dsimp only at h'
        split at h'
        · cases h'; assumption
        · cases h'
  unfold makeNetmaskBytes at h
  split at h
  · rename_i hb; subst hb
    split at h
    · cases h; exact key 32 (by assumption)
    · unfold prefixFromIpBytes4 reportInvalidNetmask at h; split at h <;> cases h
    · cases h
  · exact key bits h

theorem makeNetmaskInt_le (bits : Nat) (v : Int) (p : Nat) (h : makeNetmaskInt bits v = .ok p) :
    p ≤ bits ∧ (p : Int) = v := by
  unfold makeNetmaskInt at h
  split at h
  · cases h; omega
  · unfold reportInvalidNetmask at h; split at h <;> cases h

theorem mask_le (bits : Nat) (c : NetmaskCache) (hc : CacheOk bits c) (m : MaskArg) (p : Nat)
    (h : (makeNetmaskCached bits c m).1 = .ok p) : p ≤ bits := by
  cases m with
  | str s => exact makeNetmaskStr_le bits s p h
  | bytes b => exact makeNetmaskBytes_le bits b p h
  | int v =>
    simp only [makeNetmaskCached] at h
    split at h
    next q hq =>
      simp only [Except.ok.injEq] at h; subst h; exact (makeNetmaskInt_le bits v q (hc v q hq)).1
    next =>
      split at h
      next q hq => simp only [Except.ok.injEq] at h; subst h; exact (makeNetmaskInt_le bits v q hq).1
      next => cases h
  | numEq v ty =>
    simp only [makeNetmaskCached] at h
    split at h
    next q hq =>
      simp only [Except.ok.injEq] at h; subst h; exact (makeNetmaskInt_le bits v q (hc v q hq)).1
    next => cases h
  | other ty => cases h
  | unhashable ty e => cases h

theorem mask_default (bits : Nat) (c : NetmaskCache) (hc : CacheOk bits c) :
    (makeNetmaskCached bits c (.int bits)).1 = .ok bits := by
  simp only [makeNetmaskCached]
  split
  next q hq =>
    have h2 := (makeNetmaskInt_le bits bits q (hc bits q hq)).2
    have : q = bits := by omega
    rw [this]
  next => simp [makeNetmaskInt]

theorem and_full (bits ip : Nat) (h : ip < 2 ^ bits) : ip &&& ipIntFromPrefix bits bits = ip := by
  rw [SubnetsAux.and_ipIntFromPrefix h (Nat.le_refl _)]
  simp

theorem netInit_valid (bits ip p : Nat) (h : ip < 2 ^ bits) (hp : p ≤ bits) :
    (⟨bits, ip &&& ipIntFromPrefix bits p, p, none⟩ : Net).Valid ∧
    (ip &&& ipIntFromPrefix bits p = ip → ip % 2 ^ (bits - p) = 0) := by
  rw [SubnetsAux.and_ipIntFromPrefix h hp]
  have hpos : 0 < 2 ^ (bits - p) := Nat.two_pow_pos _
  refine ⟨⟨hp, ?_, ?_⟩, fun e => ?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) h
  · exact Nat.mul_mod_left _ _
  · rw [← e]; exact Nat.mul_mod_left _ _

end PyLean.Ipaddress
