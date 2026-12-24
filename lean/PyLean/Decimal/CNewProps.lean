import PyLean.Decimal.CNew
import PyLean.Decimal.Scan
import PyLean.Decimal.Digits
import PyLean.Decimal.CMethodsProps

/-!
Properties of `_decimal`'s constructors (CNew.lean).
-/

namespace PyLean.Decimal

open PyLean
open PyLean.Binary64

/-! ## Status words -/

theorem andBits_nil_left (X : Status) : andBits [] X = [] := by simp [andBits]

theorem contains_orBits (a b : Status) (x : Bit) : (orBits a b).contains x = (a.contains x || b.contains x) := by
  simp [orBits, bit_mem]

theorem orBits_nil_idem (a : Status) : orBits (orBits a []) [] = orBits a [] := by
  simp only [orBits]
  apply List.filter_congr
  intro x _
  simp [bit_mem]

theorem orBits_orBits_nil (a b : Status) : orBits (orBits a b) [] = orBits a b := by
  simp only [orBits]
  apply List.filter_congr
  intro x _
  simp [bit_mem]

theorem addStatusR_nil {α : Type} (c : CContext) (r : α) :
    addStatusR c [] r = ({ c with status := orBits c.status [] }, .ok r) := by
  simp [addStatusR, decAddStatus, andBits]

/-- The signal a single condition bit belongs to (`signal_map`, _decimal.c:290-300). -/
def Bit.signal : Bit → Signal
  | .clamped => .clamped
  | .divisionByZero => .divisionByZero
  | .inexact => .inexact
  | .notImplemented => .floatOperation
  | .overflow => .overflow
  | .rounded => .rounded
  | .subnormal => .subnormal
  | .underflow => .underflow
  | _ => .invalidOperation

theorem isEmpty_andBits_single (b : Bit) (X : Status) : (andBits [b] X).isEmpty = !X.contains b := by
  cases h : X.contains b
  · simp only [andBits, Bool.not_false, List.isEmpty_iff, List.filter_eq_nil_iff]
    intro x _
    by_cases e : x = b
    · subst e; simpa using h
    · simp [e]
  · simp only [andBits, Bool.not_true]
    have : b ∈ allBits.filter (fun x => [b].contains x && X.contains x) := by
      simp only [List.mem_filter]; simp [bit_mem]; simpa using h
    cases e : allBits.filter (fun x => [b].contains x && X.contains x) with
    | nil => rw [e] at this; cases this
    | cons _ _ => rfl

theorem andBits_single_right (X : Status) (b : Bit) (h : X.contains b = true) : andBits X [b] = [b] := by
  have hb : b ∈ X := by simpa using h
  cases b <;> simp [andBits, allBits, List.filter_cons, hb]

/-- `dec_addstatus` of one condition bit (not `MPD_Malloc_error`): the bit is merged, and the
signal it belongs to is raised exactly when the bit is trapped. -/
theorem addStatusR_single {α : Type} (c : CContext) (b : Bit) (hb : b ≠ .mallocError) (r : α) :
    addStatusR c [b] r = ({ c with status := orBits c.status [b] },
      if c.traps.contains b then .error (.named b.signal.name "~") else .ok r) := by
  have hm : ([Bit.mallocError].contains b) = false := by cases b <;> simp_all
  have hm' : ([b].contains Bit.mallocError) = false := by cases b <;> simp_all
  unfold addStatusR decAddStatus
  rw [isEmpty_andBits_single, contains_orBits, hm]
  cases h : c.traps.contains b
  · simp
  · rw [andBits_single_right _ _ h]
    simp only [Bool.or_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm']
    cases b <;> first | exact absurd rfl hb | rfl

/-! ## Strings -/

theorem numericAsAsciiG_go_tt : ∀ (acc l : List Char),
    numericAsAsciiG.go true acc l = numericAsAscii.go acc l := by
  intro acc l
  induction l generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [numericAsAsciiG.go, numericAsAscii.go, Bool.true_and, ih]
    cases digitVal c <;> rfl

theorem numericAsAsciiG_tt (s : List Char) : numericAsAsciiG true true s = numericAsAscii s := by
  simp [numericAsAsciiG, numericAsAscii, numericAsAsciiG_go_tt]

theorem mpdSetStringL_max (s : List Char) : mpdSetStringL mpdMaxPrec s = mpdSetString s := rfl

/-- The ASCII spaces and `_`: what `numeric_as_ascii(u, 0, 0)` emits for a space or an underscore,
and what `mpd_qset_string` never accepts. -/
def BadAscii (c : Char) : Prop := c.toNat ∈ [9, 10, 11, 12, 13, 28, 29, 30, 31, 32, 95]

instance (c : Char) : Decidable (BadAscii c) := by unfold BadAscii; infer_instance

theorem bad_ne {c : Char} (hc : BadAscii c) (d : Char) (hd : ¬ BadAscii d) : c ≠ d := by
  intro h; subst h; exact hd hc

theorem bad_not_digit {c : Char} (hc : BadAscii c) : isAsciiDigit c = false := by
  apply not_digit_of_toNat
  simp [BadAscii] at hc; omega

theorem bad_not_mem {c : Char} (hc : BadAscii c) (w : List Char) (hw : ∀ y ∈ w, ¬ BadAscii y) : c ∉ w :=
  fun h => hw c h hc

theorem dropWhile_mem {p : Char → Bool} : ∀ {l : List Char} {x : Char}, x ∈ l → p x = false → x ∈ l.dropWhile p
  | [], _, h, _ => by cases h
  | y :: ys, x, h, hp => by
    simp only [List.dropWhile_cons]
    rcases List.mem_cons.1 h with e | e
    · subst e; simp [hp]
    · split
      · exact dropWhile_mem e hp
      · exact List.mem_cons_of_mem _ e

theorem scanLoop_bad : ∀ (l : List Char) (i : Nat) (st : ScanState), (∃ b ∈ l, BadAscii b) →
    scanLoop i l st = none
  | [], _, _, ⟨_, hb, _⟩ => by cases hb
  | c :: cs, i, st, ⟨b, hb, hbad⟩ => by
    rcases List.mem_cons.1 hb with e | e
    · subst e
      have h1 : (b == '+') = false := beq_false_of_ne (bad_ne hbad '+' (by decide))
      have h2 : (b == '-') = false := beq_false_of_ne (bad_ne hbad '-' (by decide))
      have h3 : (b == '.') = false := beq_false_of_ne (bad_ne hbad '.' (by decide))
      have h4 : (b == 'E') = false := beq_false_of_ne (bad_ne hbad 'E' (by decide))
      have h5 : (b == 'e') = false := beq_false_of_ne (bad_ne hbad 'e' (by decide))
      simp [scanLoop, h1, h2, h3, h4, h5, bad_not_digit hbad]
    · have ih : ∀ i st, scanLoop i cs st = none := fun i st => scanLoop_bad cs i st ⟨b, e, hbad⟩
      unfold scanLoop
      simp only [ih]
      repeat' split
      all_goals rfl

theorem strneq_mem : ∀ (w s r : List Char) (nul : Bool), strneq w s nul = some r →
    ∀ x ∈ s, x ∈ r ∨ x ∈ w ∨ x ∈ w.map Char.toUpper
  | [], s, r, nul, h, x, hx => by
    cases nul
    · simp [strneq] at h; subst h; exact Or.inl hx
    · cases s with
      | nil => cases hx
      | cons _ _ => simp [strneq] at h
  | _ :: _, [], _, _, _, _, hx => by cases hx
  | p :: ps, c :: cs, r, nul, h, x, hx => by
    simp only [strneq] at h
    split at h
    · rename_i hc
      rcases List.mem_cons.1 hx with e | e
      · subst e
        right
        rcases Bool.or_eq_true_iff.1 hc with h' | h'
        · left; simp [beq_iff_eq.1 h']
        · right; simp [beq_iff_eq.1 h']
      · rcases strneq_mem ps cs r nul h x e with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h1))
        · exact Or.inr (Or.inr (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ h1))
    · cases h

theorem strneq_nul_nil : ∀ (w s r : List Char), strneq w s true = some r → r = []
  | [], s, r, h => by
    cases s with
    | nil => simp [strneq] at h; exact h
    | cons _ _ => simp [strneq] at h
  | _ :: _, [], _, h => by cases h
  | p :: ps, c :: cs, r, h => by
    simp only [strneq] at h
    split at h
    · exact strneq_nul_nil ps cs r h
    · cases h

theorem strneq_bad {w s r : List Char} {nul : Bool} (h : strneq w s nul = some r)
    (hw : ∀ y ∈ w ++ w.map Char.toUpper, ¬ BadAscii y) {x : Char} (hx : x ∈ s) (hb : BadAscii x) : x ∈ r := by
  rcases strneq_mem w s r nul h x hx with h1 | h1 | h1
  · exact h1
  · exact absurd hb (hw x (List.mem_append_left _ h1))
  · exact absurd hb (hw x (List.mem_append_right _ h1))

theorem payload_bad (lim : Int) (neg sig : Bool) {r : List Char} {x : Char} (hx : x ∈ r) (hb : BadAscii x) :
    mpdPayloadL lim neg sig r = .syntax := by
  have hne : r ≠ [] := by rintro rfl; cases hx
  have h0 : (x == '0') = false := beq_false_of_ne (bad_ne hb '0' (by decide))
  have hd : x ∈ r.dropWhile (· == '0') := dropWhile_mem hx h0
  have hall : (r.dropWhile (· == '0')).all isAsciiDigit = false := by
    rw [List.all_eq_false]; exact ⟨x, hd, by simp [bad_not_digit hb]⟩
  simp [mpdPayloadL, hne, scanPayload, hall]

theorem mpdBodyL_bad (lim : Int) (neg : Bool) (s : List Char) (h : ∃ x ∈ s, BadAscii x) :
    mpdBodyL lim neg s = .syntax := by
  obtain ⟨x, hx, hb⟩ := h
  unfold mpdBodyL
  split
  · rename_i r hr
    exact payload_bad lim neg false (strneq_bad hr (by decide) hx hb) hb
  · split
    · rename_i r hr
      exact payload_bad lim neg true (strneq_bad hr (by decide) hx hb) hb
    · split
      · rename_i r hr
        have hxr := strneq_bad hr (by decide) hx hb
        have hne : (r = []) = False := by
          apply propext; constructor
          · rintro rfl; cases hxr
          · intro f; cases f
        cases h2 : strneq "inity".toList r true with
        | none => simp [h2, hne]
        | some r2 =>
          have := strneq_bad h2 (by decide) hxr hb
          rw [strneq_nul_nil _ _ _ h2] at this; cases this
      · simp [mpdNumeric, scanLoop_bad s 0 {} ⟨x, hx, hb⟩]

theorem expSign_mem {x : Char} {t : List Char} (hx : x ∈ t) (h1 : x ≠ '+') (h2 : x ≠ '-') :
    x ∈ (expSign t).2 := by
  unfold expSign; split <;> simp_all

theorem mpdSetStringL_bad (lim : Int) (t : List Char) (h : ∃ x ∈ t, BadAscii x) :
    mpdSetStringL lim t = .syntax := by
  obtain ⟨x, hx, hb⟩ := h
  unfold mpdSetStringL
  apply mpdBodyL_bad
  exact ⟨x, expSign_mem hx (bad_ne hb '+' (by decide)) (bad_ne hb '-' (by decide)), hb⟩

theorem mpdSetStringL_nil (lim : Int) : mpdSetStringL lim [] = .syntax := rfl

theorem go_acc : ∀ (u : Bool) (acc l out : List Char), numericAsAsciiG.go u acc l = some out → ∀ y ∈ acc, y ∈ out
  | _, acc, [], out, h, y, hy => by
    simp only [numericAsAsciiG.go, Option.some.injEq] at h; subst h; simpa using hy
  | u, acc, c :: cs, out, h, y, hy => by
    simp only [numericAsAsciiG.go] at h
    split at h
    · exact go_acc u acc cs out h y hy
    · split at h
      · exact go_acc u _ cs out h y (List.mem_cons_of_mem _ hy)
      · split at h
        · exact go_acc u _ cs out h y (List.mem_cons_of_mem _ hy)
        · split at h
          · exact go_acc u _ cs out h y (List.mem_cons_of_mem _ hy)
          · cases h

theorem space_bad {c : Char} (h1 : isSpace c = true) (h2 : c.toNat ≤ 127) : BadAscii c := by
  simp [isSpace] at h1; simp [BadAscii]; omega

theorem go_bad : ∀ (acc l out : List Char), numericAsAsciiG.go false acc l = some out →
    (∃ ch ∈ l, isSpace ch = true ∨ ch = '_') → ∃ b ∈ out, BadAscii b
  | _, [], _, _, ⟨_, hc, _⟩ => by cases hc
  | acc, c :: cs, out, h, ⟨ch, hch, hsp⟩ => by
    rcases List.mem_cons.1 hch with e | e
    · subst e
      simp only [numericAsAsciiG.go, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hasc
        refine ⟨ch, go_acc false _ cs out h ch (by simp), ?_⟩
        rcases hsp with hs | hs
        · exact space_bad hs hasc.2
        · subst hs; decide
      · rename_i hasc
        rcases hsp with hs | hs
        · simp only [hs, ↓reduceIte] at h
          exact ⟨' ', go_acc false _ cs out h ' ' (by simp), by decide⟩
        · subst hs; exact absurd (by decide) hasc
    · simp only [numericAsAsciiG.go, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · exact go_bad _ cs out h ⟨ch, e, hsp⟩
      · split at h
        · exact go_bad _ cs out h ⟨ch, e, hsp⟩
        · split at h
          · exact go_bad _ cs out h ⟨ch, e, hsp⟩
          · cases h

theorem digitVal_nul (c : Char) (h : c.toNat = 0) : digitVal c = none := by
  simp only [digitVal, h]; decide

theorem go_nul : ∀ (u : Bool) (acc l : List Char), (∃ ch ∈ l, ch.toNat = 0) → numericAsAsciiG.go u acc l = none
  | _, _, [], ⟨_, hc, _⟩ => by cases hc
  | u, acc, c :: cs, ⟨ch, hch, h0⟩ => by
    rcases List.mem_cons.1 hch with e | e
    · subst e
      have hu : (ch == '_') = false := beq_false_of_ne (fun h => by rw [h] at h0; cases h0)
      have hs : isSpace ch = false := by simp [isSpace, h0]
      simp [numericAsAsciiG.go, hu, h0, hs, digitVal_nul ch h0]
    · have ih : ∀ acc, numericAsAsciiG.go u acc cs = none := fun acc => go_nul u acc cs ⟨ch, e, h0⟩
      simp only [numericAsAsciiG.go, ih]
      repeat' split
      all_goals rfl

/-- `numeric_as_ascii(u, 0, 0)` followed by `mpd_qset_string`: a string holding any space, an
underscore or a NUL is a conversion error. -/
theorem fromUnicode_syntax (lim : Int) (s : List Char)
    (h : ∃ ch ∈ s, isSpace ch = true ∨ ch = '_' ∨ ch.toNat = 0) :
    mpdSetStringL lim (numericAsAsciiG false false s) = .syntax := by
  unfold numericAsAsciiG
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨ch, hch, hc⟩ := h
  rcases hc with hc | hc | hc
  · cases hg : numericAsAsciiG.go false [] s with
    | none => rfl
    | some out => exact mpdSetStringL_bad lim out (go_bad [] s out hg ⟨ch, hch, Or.inl hc⟩)
  · cases hg : numericAsAsciiG.go false [] s with
    | none => rfl
    | some out => exact mpdSetStringL_bad lim out (go_bad [] s out hg ⟨ch, hch, Or.inr hc⟩)
  · rw [go_nul false [] s ⟨ch, hch, hc⟩]; rfl

/-! ## Integers and floats -/

theorem inCLimits_int (b : Bool) (n : Nat) (h : (numDigits n : Int) ≤ mpdMaxPrec) : InCLimits (.fin b n 0) := by
  simp only [InCLimits]
  refine ⟨h, ?_, ?_⟩ <;> simp only [mpdMaxEmax, mpdMaxPrec, mpdMinEtiny, mpdMinEmin] at * <;> omega

theorem cFromLongExact_ok (c : CContext) (n : Int) (h : (numDigits n.natAbs : Int) ≤ mpdMaxPrec) :
    cFromLongExact c (.int n) = ({ c with status := orBits c.status [] }, .ok (.fin (decide (n < 0)) n.natAbs 0)) := by
  simp [cFromLongExact, inCLimits_int _ _ h, andBits_nil_left, addStatusR_nil]

theorem cFromFloatExact_finite (c : CContext) (f : F64) (hf : f.isFinite = true) :
    cFromFloatExact c (.float f) = ({ c with status := orBits c.status [] }, fromFloat f) := by
  have hy := abs_finite hf
  obtain ⟨n, d, hr, hd, hv, hg⟩ := (asIntegerRatioExact_proven (F64.abs f)).1 hy
  obtain ⟨j, rfl⟩ := ratio_den_pow2 hr
  have hcast : (((2 : Int) ^ j : Int) : Rat) = ((2 ^ j : Nat) : Rat) := by push_cast; rfl
  rw [hcast, abs_toRat_mant hf] at hv
  have hg' : Nat.gcd n.natAbs (2 ^ j) = 1 := by
    rw [Int.natAbs_pow] at hg; exact hg
  obtain ⟨hn0, hj, hsmall⟩ := ratio_small n j f.mant f.lsbExp (F64.mant_lt f) (F64.lsbExp_ge f) (F64.lsbExp_le f hf) hv hg'
  have htn : ((2 : Int) ^ j).toNat = 2 ^ j := by
    have h := Int.toNat_natCast (2 ^ j); push_cast at h; exact h
  have hk : bitLen ((2 : Int) ^ j).toNat - 1 = j := by rw [htn, bitLen_two_pow]; omega
  have hbl : bitLen ((2 : Int) ^ j).toNat = j + 1 := by rw [htn, bitLen_two_pow]
  have hlim : ¬ numDigits (n.toNat * 5 ^ j) > maxStrDigits := by
    have := (numDigits_le_iff (n := n.toNat * 5 ^ j) (k := 4300) (by decide)).2 hsmall
    unfold maxStrDigits; omega
  have hsmall' : n.natAbs < 10 ^ 4300 := by
    have : n.toNat ≤ n.toNat * 5 ^ j := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    omega
  have hnd : (numDigits n.natAbs : Int) ≤ mpdMaxPrec := by
    have := (numDigits_le_iff (n := n.natAbs) (k := 4300) (by decide)).2 hsmall'
    unfold mpdMaxPrec; omega
  have hneg : decide (n < 0) = false := by simp; omega
  have hnat : n.natAbs = n.toNat := by omega
  have hss : pyLongAsSsizeT ((j + 1 : Nat) : Int) = .ok ((j + 1 : Nat) : Int) := by
    unfold pyLongAsSsizeT
    split
    · rename_i h; simp only [mpdSsizeMin, mpdSsizeMax] at h; omega
    · rfl
  simp only [cFromFloatExact, fromFloat, F64.isInf_false_of_finite hf, F64.isNaN_false_of_finite hf, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hr, hbl, hss, cFromLongExact_ok c n hnd, crBind, addStatusR_nil,
    orBits_nil_idem, hneg, hk, strLimit, hlim, bind, Except.bind, pure, Except.pure, mpdMulInt,
    mpdSetSignExp, hnat]
  have e1 : (((j + 1 : Nat) : Int) - 1).toNat = j := by omega
  have hlim' : ¬ maxStrDigits < numDigits (n.toNat * 5 ^ j) := hlim
  simp [hlim']

theorem payloadL_nan_lim {lim : Int} (hl : 1 ≤ lim) {neg sig : Bool} {r : List Char} {n' s' : Bool}
    {p dg : Nat} (h : mpdPayloadL lim neg sig r = .nan n' s' p dg) : (numDigits p : Int) ≤ lim := by
  have h0 : numDigits 0 = 1 := by decide
  unfold mpdPayloadL at h
  split at h
  · cases h; omega
  · split at h
    · cases h
    · rename_i ds hds
      split at h
      · cases h
      · rename_i hlen
        cases h
        simp only [scanPayload] at hds
        split at hds
        · rename_i hall
          cases hds
          have hA : AD (r.dropWhile (· == '0')) := by
            intro c hc
            exact isAsciiDigit_iff.mp (List.all_eq_true.mp hall c hc)
          by_cases hne : r.dropWhile (· == '0') = []
          · rw [hne]; show (numDigits 0 : Int) ≤ lim; omega
          · have hpos : 0 < (r.dropWhile (· == '0')).length := List.length_pos_iff.mpr hne
            have := (numDigits_le_iff (n := digitsValue (r.dropWhile (· == '0'))) hpos).2 (by rw [digitsValue_eq _ hA]; exact digits_lt _ hA)
            omega
        · cases hds

theorem mpdNumeric_not_nan (neg : Bool) (s : List Char) (n' s' : Bool) (p dg : Nat) :
    mpdNumeric neg s ≠ .nan n' s' p dg := by
  unfold mpdNumeric
  repeat' split
  all_goals (try simp)
  all_goals (split <;> (try split) <;> simp)

theorem mpdSetStringL_nan_lim {lim : Int} (hl : 1 ≤ lim) {t : List Char} {n' s' : Bool} {p dg : Nat}
    (h : mpdSetStringL lim t = .nan n' s' p dg) : (numDigits p : Int) ≤ lim := by
  unfold mpdSetStringL at h
  obtain ⟨ng, u⟩ := expSign t
  simp only at h
  unfold mpdBodyL at h
  split at h
  · exact payloadL_nan_lim hl h
  · split at h
    · exact payloadL_nan_lim hl h
    · split at h
      · split at h <;> cases h
      · exact absurd h (mpdNumeric_not_nan _ _ _ _ _ _)

theorem cParse_ws (c : CContext) (s : List Char) :
    (∀ d, cParse s = .ok d → cFromUnicodeExactWS c s = ({ c with status := orBits c.status [] }, .ok d)) ∧
    (∀ e, cParse s = .error e → cFromUnicodeExactWS c s = addStatusR c [.conversionSyntax] nanPos ∨
      cFromUnicodeExactWS c s = addStatusR c [.invalidOperation] nanPos) := by
  have hcs : andBits [Bit.conversionSyntax] mpdErrors = [.conversionSyntax] := by decide
  have hio : andBits [Bit.invalidOperation] mpdErrors = [.invalidOperation] := by decide
  have ho : orBits [] [Bit.invalidOperation] = [.invalidOperation] := by decide
  have hnp : InCLimits nanPos := by decide
  unfold cFromUnicodeExactWS cFromCStringExact cParse
  rw [numericAsAsciiG_tt, mpdSetStringL_max]
  cases hm : mpdSetString (numericAsAscii s) with
  | «syntax» =>
    refine ⟨fun d h => (by cases h), fun e _ => Or.inl ?_⟩
    simp [hcs, hnp]
  | fin neg co dg e =>
    by_cases hl : InCLimits (.fin neg co e)
    · refine ⟨fun d h => ?_, fun e h => (by simp [hl] at h)⟩
      simp [hl] at h; subst h; simp [hl, andBits_nil_left, addStatusR_nil]
    · refine ⟨fun d h => (by simp [hl] at h), fun e' _ => Or.inr ?_⟩
      simp [hl, ho, hio]
  | inf neg =>
    refine ⟨fun d h => ?_, fun e h => (by cases h)⟩
    cases h; simp [InCLimits, andBits_nil_left, addStatusR_nil]
  | nan neg sig p dg =>
    have hp : InCLimits (.nan neg sig p) :=
      mpdSetStringL_nan_lim (lim := mpdMaxPrec) (by decide) (by rw [mpdSetStringL_max]; exact hm)
    refine ⟨fun d h => ?_, fun e h => (by cases h)⟩
    cases h; simp [hp, andBits_nil_left, addStatusR_nil]

/-! ## Floats: the C and Python twins -/

theorem finite_of_not {x : F64} (h1 : x.isNaN = false) (h2 : x.isInf = false) : x.isFinite = true := by
  rw [F64.isFinite_eq]; intro hb
  by_cases hf : x.frac = 0
  · have := (F64.isInf_eq x).2 ⟨hb, hf⟩; rw [h2] at this; cases this
  · have := (F64.isNaN_eq x).2 ⟨hb, hf⟩; rw [h1] at this; cases this

/-- `PyDecType_FromFloatExact` on a float gives `_pydecimal`'s `from_float` result (`fromFloat`,
Convert.lean) and sets no condition: it writes the context only through `dec_addstatus(ctx, 0)`. -/
theorem cFromFloatExact_float (c : CContext) (f : F64) :
    ((cFromFloatExact c (.float f)).1 = c ∨
      (cFromFloatExact c (.float f)).1 = { c with status := orBits c.status [] }) ∧
    (cFromFloatExact c (.float f)).2 = fromFloat f := by
  cases hn : f.isNaN
  · cases hi : f.isInf
    · rw [cFromFloatExact_finite c f (finite_of_not hn hi)]
      exact ⟨Or.inr rfl, rfl⟩
    · have h := (fromFloatArgExact_proven.2.1 f hi)
      simp only [fromFloatArg] at h
      simp [cFromFloatExact, hi, hn, copysign_one_sign, h]
  · have h := (fromFloatArgExact_proven.2.2.1 f hn)
    simp only [fromFloatArg] at h
    simp [cFromFloatExact, hn, h]

theorem floatOp_then {β : Type} (c : CContext) (k : CContext → Unit → CR β) :
    crBind (floatOpStatus c) k =
      if c.traps.contains .notImplemented then
        ({ c with status := orBits c.status [.notImplemented] }, .error (.named "FloatOperation" "~"))
      else k { c with status := orBits c.status [.notImplemented] } () := by
  unfold floatOpStatus
  rw [addStatusR_single c .notImplemented (by decide)]
  cases c.traps.contains .notImplemented <;> rfl

/-! ## `Decimal()` -/

/-- `Decimal(value, context)` (`dec_new_impl`, _decimal.c:3279-3287, over
`PyDecType_FromObjectExact`, :3181-3212, and the exact functions), for every class, current
context, context argument and value.

A `context` other than `None` or a context is `TypeError('optional argument must be a context')`
before the value is looked at, and nothing is written; `None` reads the current context. Then, with
`c` the context: no value is `Decimal('0')`; a `Decimal` is itself for `Decimal(d)` with an exact
`Decimal` (the same object), else a new object of the class with its value; a str is the value
`cParse` gives (the C parse of the stripped, underscore-free text, Parse.lean, which the
`decimal-parse-*` entries relate to `_pydecimal`) with no new flag, or, when that parse fails, the
positive NaN with `ConversionSyntax` or `InvalidOperation` merged, raised as `InvalidOperation`
exactly when that bit is trapped; an int is exact (`±|n|E0`, no int/str limit) whenever it has at
most `MPD_MAX_PREC` digits; a float first merges `FloatOperation` (raised when trapped, before any
conversion) and is then `_pydecimal`'s `from_float` value exactly (`fromFloat`: a NaN of either sign
is the positive NaN); a tuple or list is the exact parse of the text `dectuple_as_str` builds
(`CDectupleExact`); anything else is the `TypeError`. Each new object has the requested class
(`PyDecType_New`). Wrong functions that fail: rounding to the context (`create_decimal`), not
signalling `FloatOperation`, raising `ConversionSyntax` when `InvalidOperation` is not trapped,
copying an exact `Decimal`, a NaN's sign kept, reading the current context's flags when a context
is passed. -/
def CDecNewExact : Prop :=
  (∀ (cls : ClsId) (cur : CContext) (v : CVal),
    cDecNew cls cur v .other = (cur, .error (.typeError "optional argument must be a context")) ∧
    cDecNew cls cur v .none = cDecNew cls cur v (.ctx cur)) ∧
  (∀ (cls : ClsId) (cur c : CContext),
    cDecNew cls cur .absent (.ctx c) = ({ c with status := orBits c.status [] }, .ok (.new cls (.fin false 0 0)))) ∧
  (∀ (cur c : CContext) (d : Dec), cDecNew decimalCls cur (.dec d true) (.ctx c) = (c, .ok .same)) ∧
  (∀ (cls : ClsId) (cur c : CContext) (d : Dec) (ex : Bool), (cls ≠ decimalCls ∨ ex = false) →
    cDecNew cls cur (.dec d ex) (.ctx c) = ({ c with status := orBits c.status [] }, .ok (.new cls d))) ∧
  (∀ (cls : ClsId) (cur c : CContext) (s : List Char) (d : Dec), cParse s = .ok d →
    cDecNew cls cur (.str s) (.ctx c) = ({ c with status := orBits c.status [] }, .ok (.new cls d))) ∧
  (∀ (cls : ClsId) (cur c : CContext) (s : List Char) (e : PyExc), cParse s = .error e →
    (∃ b, (b = Bit.conversionSyntax ∨ b = .invalidOperation) ∧
      cDecNew cls cur (.str s) (.ctx c) = ({ c with status := orBits c.status [b] },
        if c.traps.contains b then .error (.named "InvalidOperation" "~") else .ok (.new cls nanPos)))) ∧
  (∀ (cls : ClsId) (cur c : CContext) (n : Int), (numDigits n.natAbs : Int) ≤ mpdMaxPrec →
    cDecNew cls cur (.int n) (.ctx c) =
      ({ c with status := orBits c.status [] }, .ok (.new cls (.fin (decide (n < 0)) n.natAbs 0)))) ∧
  (∀ (cls : ClsId) (cur c : CContext) (f : F64) (d : Dec), fromFloat f = .ok d →
    cDecNew cls cur (.float f) (.ctx c) =
      ({ c with status := orBits c.status [.notImplemented] },
        if c.traps.contains .notImplemented then .error (.named "FloatOperation" "~") else .ok (.new cls d))) ∧
  (∀ (cls : ClsId) (cur c : CContext) (t : List TItem),
    cDecNew cls cur (.seq t) (.ctx c) = mapNew cls (match dectupleAsStr t with
      | .error e => (c, .error e)
      | .ok s => cFromCStringExact c s)) ∧
  (∀ (cls : ClsId) (cur c : CContext), cDecNew cls cur .other (.ctx c) = (c, .error convNotSupported))

theorem cParse_ws' (c : CContext) (s : List Char) (e : PyExc) (h : cParse s = .error e) :
    ∃ b, (b = Bit.conversionSyntax ∨ b = .invalidOperation) ∧
      cFromUnicodeExactWS c s = addStatusR c [b] nanPos := by
  rcases (cParse_ws c s).2 e h with h1 | h1
  · exact ⟨_, Or.inl rfl, h1⟩
  · exact ⟨_, Or.inr rfl, h1⟩

theorem cDecNewExact_proven : CDecNewExact := by
  refine ⟨fun cls cur v => ⟨rfl, rfl⟩, fun cls cur c => ?_, fun cur c d => rfl, fun cls cur c d ex h => ?_,
    fun cls cur c s d h => ?_, fun cls cur c s e h => ?_, fun cls cur c n h => ?_, fun cls cur c f d h => ?_,
    fun cls cur c t => rfl, fun cls cur c => rfl⟩
  · simp [cDecNew, contextCheckVA, cFromObjectExact, mapNew, cFromSsizeExact, addStatusR_nil, crBind,
      pyDecTypeNew]
  · have hb : (cls == decimalCls && ex) = false := by
      rcases h with h | h
      · simp [h]
      · simp [h]
    simp [cDecNew, contextCheckVA, cFromObjectExact, cFromDecimalExact, hb, addStatusR_nil, pyDecTypeNew]
  · simp [cDecNew, contextCheckVA, cFromObjectExact, mapNew, (cParse_ws c s).1 d h, crBind, pyDecTypeNew]
  · obtain ⟨b, hb, h1⟩ := cParse_ws' c s e h
    refine ⟨b, hb, ?_⟩
    have hm : b ≠ .mallocError := by rcases hb with rfl | rfl <;> decide
    have hs : b.signal.name = "InvalidOperation" := by rcases hb with rfl | rfl <;> rfl
    simp only [cDecNew, contextCheckVA, cFromObjectExact, h1, addStatusR_single c b hm, hs]
    cases c.traps.contains b <;> rfl
  · simp [cDecNew, contextCheckVA, cFromObjectExact, mapNew, cFromLongExact_ok c n h, crBind, pyDecTypeNew]
  · simp only [cDecNew, contextCheckVA, cFromObjectExact, floatOp_then]
    cases ht : c.traps.contains .notImplemented
    · obtain ⟨h1, h2⟩ := cFromFloatExact_float { c with status := orBits c.status [.notImplemented] } f
      rw [h] at h2
      simp only [Bool.false_eq_true, ↓reduceIte, mapNew]
      revert h1 h2
      cases cFromFloatExact { c with status := orBits c.status [.notImplemented] } (.float f) with
      | mk c' r =>
        intro h1 h2
        simp only at h1 h2
        subst h2
        rcases h1 with h1 | h1 <;> subst h1 <;> simp [crBind, pyDecTypeNew] <;> exact orBits_orBits_nil _ _
    · rfl

/-! ## `create_decimal` -/

/-- `Context.create_decimal(num)` (`_decimal_Context_create_decimal_impl`, _decimal.c:3302-3307,
over `PyDec_FromObject`, :3216-3262, and the context-rounding functions), for every rounding
function `fin` (`mpd_qfinalize` under the context), context and argument.

No argument is `0` rounded (`PyDec_FromSsize`); a str holding any space (not even a leading or
trailing one is stripped), an underscore or a NUL is a conversion error: the positive NaN with
`ConversionSyntax` merged, raised as `InvalidOperation` when that bit is trapped (where
`Decimal()` strips and drops underscores); an int is its exact value rounded (`PyDec_FromLong`); a
`Decimal` NaN with more payload digits than `prec - clamp` is the same conversion error, any other
`Decimal` is rounded (`dec_apply`); a float first merges `FloatOperation` (raised when trapped)
and is then `_pydecimal`'s `from_float` value rounded; a tuple or list raises what
`dectuple_as_str` raises (`CDectupleExact`, nothing written) or is its text parsed under the
context (`PyDec_FromSequence`); anything else is the `TypeError`. Wrong
functions that fail: `Decimal()` (no rounding, stripping), stripping whitespace, ignoring
underscores, keeping a long NaN payload, raising `ConversionSyntax` itself, a NaN result for an
int, not signalling `FloatOperation`. -/
def CCreateDecimalExact : Prop :=
  ∀ (fin : MpdOp1) (c : CContext),
    cCreateDecimal fin c .absent = (let (d, st) := fin c (.fin false 0 0); addStatusR c st d) ∧
    (∀ s : List Char, (∃ ch ∈ s, isSpace ch = true ∨ ch = '_' ∨ ch.toNat = 0) →
      cCreateDecimal fin c (.str s) = ({ c with status := orBits c.status [.conversionSyntax] },
        if c.traps.contains .conversionSyntax then .error (.named "InvalidOperation" "~") else .ok nanPos)) ∧
    (∀ n : Int, cCreateDecimal fin c (.int n) =
      (let (d, st) := fin c (.fin (decide (n < 0)) n.natAbs 0); addStatusR c st d)) ∧
    (∀ (d : Dec) (ex : Bool), isNanDec d = true → (mpdDigits d : Int) > c.prec - c.clamp →
      cCreateDecimal fin c (.dec d ex) = ({ c with status := orBits c.status [.conversionSyntax] },
        if c.traps.contains .conversionSyntax then .error (.named "InvalidOperation" "~") else .ok nanPos)) ∧
    (∀ (d : Dec) (ex : Bool), ¬ (isNanDec d = true ∧ (mpdDigits d : Int) > c.prec - c.clamp) →
      cCreateDecimal fin c (.dec d ex) =
        (let c1 := { c with status := orBits c.status [] }; let (r, st) := fin c1 d; addStatusR c1 st r)) ∧
    (∀ (f : F64) (d : Dec), fromFloat f = .ok d →
      if c.traps.contains .notImplemented then
        cCreateDecimal fin c (.float f) =
          ({ c with status := orBits c.status [.notImplemented] }, .error (.named "FloatOperation" "~"))
      else ∃ c1 : CContext, (c1 = { c with status := orBits c.status [.notImplemented] } ∨
          c1 = { c with status := orBits (orBits c.status [.notImplemented]) [] }) ∧
        cCreateDecimal fin c (.float f) = (let (r, st) := fin c1 d; addStatusR c1 st r)) ∧
    (∀ (t : List TItem) (e : PyExc), dectupleAsStr t = .error e → cCreateDecimal fin c (.seq t) = (c, .error e)) ∧
    (∀ (t : List TItem) (s : List Char), dectupleAsStr t = .ok s →
      cCreateDecimal fin c (.seq t) = (let (d, st) := mpdQsetString fin c s; addStatusR c st d)) ∧
    cCreateDecimal fin c .other = (c, .error convNotSupported)

theorem mpdQset_syntax (fin : MpdOp1) (c : CContext) (s : List Char)
    (h : mpdSetStringL (c.prec - c.clamp) s = .syntax) : mpdQsetString fin c s = (nanPos, [.conversionSyntax]) := by
  simp [mpdQsetString, h]

theorem convSyntax_result (c : CContext) :
    addStatusR c [.conversionSyntax] nanPos = ({ c with status := orBits c.status [.conversionSyntax] },
      if c.traps.contains .conversionSyntax then .error (.named "InvalidOperation" "~") else .ok nanPos) :=
  addStatusR_single c .conversionSyntax (by decide) nanPos

theorem cCreateDecimalExact_proven : CCreateDecimalExact := by
  intro fin c
  refine ⟨rfl, fun s hs => ?_, fun n => rfl, fun d ex h1 h2 => ?_, fun d ex h => ?_, fun f d h => ?_,
    fun t e h => by simp [cCreateDecimal, cFromObject, cFromSequence, sequenceAsTuple, h],
    fun t s h => by simp [cCreateDecimal, cFromObject, cFromSequence, sequenceAsTuple, h, cFromCString], rfl⟩
  · simp only [cCreateDecimal, cFromObject, cFromUnicode, cFromCString,
      mpdQset_syntax fin c _ (fromUnicode_syntax _ s hs)]
    exact convSyntax_result c
  · have hc : (isNanDec d && decide ((mpdDigits d : Int) > c.prec - c.clamp)) = true := by simp [h1, h2]
    simp only [cCreateDecimal, cFromObject, hc, ↓reduceIte]
    rw [addStatusR_single c .conversionSyntax (by decide) ()]
    cases c.traps.contains .conversionSyntax <;> rfl
  · have hc : (isNanDec d && decide ((mpdDigits d : Int) > c.prec - c.clamp)) = false := by
      cases h1 : isNanDec d <;> simp_all
    simp only [cCreateDecimal, cFromObject, hc, Bool.false_eq_true, ↓reduceIte, decApplyC, addStatusR_nil, crBind]
  · simp only [cCreateDecimal, cFromObject, floatOp_then]
    cases ht : c.traps.contains .notImplemented
    · simp only [Bool.false_eq_true, ↓reduceIte, cFromFloat]
      obtain ⟨h1, h2⟩ := cFromFloatExact_float { c with status := orBits c.status [.notImplemented] } f
      rw [h] at h2
      revert h1 h2
      cases cFromFloatExact { c with status := orBits c.status [.notImplemented] } (.float f) with
      | mk c' r =>
        intro h1 h2
        simp only at h1 h2
        subst h2
        exact ⟨c', h1, rfl⟩
    · simp

/-! ## `from_float`, `from_number`, `create_decimal_from_float` -/

/-- `Decimal.from_float(f)` (`_decimal_Decimal_from_float_impl`, _decimal.c:3037-3054),
`Decimal.from_number(n)` (`_decimal_Decimal_from_number_impl`, :3105-3122, over
`PyDecType_FromNumberExact`, :3059-3083) and `Context.create_decimal_from_float(f)`
(`_decimal_Context_create_decimal_from_float_impl`, :3140-3148, over `PyDec_FromFloat`, :2717-2736),
for every class, subclass call, context and argument.

`from_float` of a float is `_pydecimal`'s `from_float` value (`fromFloat`), with no condition set,
`FloatOperation` included; an int is exact; anything else is `TypeError('argument must be int or
float')` (`_pydecimal` adds a period: a twin message difference). A subclass gets what calling it on
the exact `Decimal` returns. `from_number` takes a `Decimal` (itself when exact), an int, or a float
(after `FloatOperation`, raised when trapped); a str, a tuple, a list, anything else is the
`TypeError` (where `Decimal()` accepts strs and tuples). `create_decimal_from_float` is the
`from_float` value rounded, with no `FloatOperation`. Wrong functions that fail: signalling
`FloatOperation` in `from_float` or `create_decimal_from_float`, accepting a str in `from_number`,
returning the exact `Decimal` for a subclass, not rounding in `create_decimal_from_float`. -/
def CFromFloatNumberExact : Prop :=
  (∀ (β : Type) (call : NewDec → Py β) (type : ClsId) (cur : CContext) (f : F64) (d : Dec), fromFloat f = .ok d →
    ∃ c1 : CContext, (c1 = cur ∨ c1 = { cur with status := orBits cur.status [] }) ∧
      cDecFromFloat call type cur (.float f) =
        (c1, if type == decimalCls then .ok (.dec (.new decimalCls d)) else ClsOut.sub <$> call (.new decimalCls d))) ∧
  (∀ (β : Type) (call : NewDec → Py β) (type : ClsId) (cur : CContext) (n : Int), (numDigits n.natAbs : Int) ≤ mpdMaxPrec →
    cDecFromFloat call type cur (.int n) = ({ cur with status := orBits cur.status [] },
      if type == decimalCls then .ok (.dec (.new decimalCls (.fin (decide (n < 0)) n.natAbs 0)))
      else ClsOut.sub <$> call (.new decimalCls (.fin (decide (n < 0)) n.natAbs 0)))) ∧
  (∀ (β : Type) (call : NewDec → Py β) (type : ClsId) (cur : CContext) (v : CVal), (∀ n, v ≠ .int n) → (∀ f, v ≠ .float f) →
    cDecFromFloat call type cur v = (cur, .error (.typeError "argument must be int or float"))) ∧
  (∀ (β : Type) (call : NewDec → Py β) (type : ClsId) (cur : CContext) (v : CVal),
    (v = .absent ∨ v = .other ∨ (∃ s, v = .str s) ∨ (∃ t, v = .seq t)) →
    cDecFromNumber call type cur v = (cur, .error convNotSupported)) ∧
  (∀ (β : Type) (call : NewDec → Py β) (type : ClsId) (cur : CContext) (d : Dec),
    cDecFromNumber call type cur (.dec d true) =
      (cur, if type == decimalCls then .ok (.dec .same) else ClsOut.sub <$> call .same) ∧
    cDecFromNumber call type cur (.dec d false) = ({ cur with status := orBits cur.status [] },
      if type == decimalCls then .ok (.dec (.new decimalCls d)) else ClsOut.sub <$> call (.new decimalCls d))) ∧
  (∀ (β : Type) (call : NewDec → Py β) (type : ClsId) (cur : CContext) (f : F64),
    cur.traps.contains .notImplemented = true →
    cDecFromNumber call type cur (.float f) =
      ({ cur with status := orBits cur.status [.notImplemented] }, .error (.named "FloatOperation" "~"))) ∧
  (∀ (fin : MpdOp1) (c : CContext) (f : F64) (d : Dec), fromFloat f = .ok d →
    ∃ c1 : CContext, (c1 = c ∨ c1 = { c with status := orBits c.status [] }) ∧
      cCreateDecimalFromFloat fin c (.float f) = (let (r, st) := fin c1 d; addStatusR c1 st r))

theorem cFromFloatNumberExact_proven : CFromFloatNumberExact := by
  refine ⟨fun β call type cur f d h => ?_, fun β call type cur n h => ?_, fun β call type cur v h1 h2 => ?_,
    fun β call type cur v hv => ?_, fun β call type cur d => ⟨?_, ?_⟩, fun β call type cur f ht => ?_,
    fun fin c f d h => ?_⟩
  · obtain ⟨h1, h2⟩ := cFromFloatExact_float cur f
    rw [h] at h2
    unfold cDecFromFloat
    revert h1 h2
    cases cFromFloatExact cur (.float f) with
    | mk c' r =>
      intro h1 h2
      simp only at h1 h2
      subst h2
      refine ⟨c', h1, ?_⟩
      simp only [crBind, mapNew, pyDecTypeNew]
      split <;> rfl
  · simp [cDecFromFloat, cFromFloatExact, cFromLongExact_ok cur n h, mapNew, crBind, pyDecTypeNew]
    split <;> rfl
  · cases v with
    | int n => exact absurd rfl (h1 n)
    | float f => exact absurd rfl (h2 f)
    | _ => rfl
  · rcases hv with rfl | rfl | ⟨s, rfl⟩ | ⟨t, rfl⟩ <;> rfl
  · simp [cDecFromNumber, cFromNumberExact, cFromDecimalExact, crBind]
    split <;> rfl
  · have hb : (decimalCls == decimalCls && false) = false := by decide
    simp [cDecFromNumber, cFromNumberExact, cFromDecimalExact, addStatusR_nil, crBind, pyDecTypeNew]
    split <;> rfl
  · simp only [cDecFromNumber, cFromNumberExact]
    rw [floatOp_then]
    simp only [ht, ↓reduceIte, crBind]
  · obtain ⟨h1, h2⟩ := cFromFloatExact_float c f
    rw [h] at h2
    unfold cCreateDecimalFromFloat cFromFloat
    revert h1 h2
    cases cFromFloatExact c (.float f) with
    | mk c' r =>
      intro h1 h2
      simp only at h1 h2
      subst h2
      exact ⟨c', h1, rfl⟩

/-! ## Tuples -/

theorem tupleDigits_ok (isInf : Bool) : ∀ ds : List Nat, (∀ k ∈ ds, k ≤ 9) →
    tupleDigits isInf (ds.map (fun k : Nat => PyVal.int (k : Int))) =
      .ok (if isInf then [] else ds.map (fun k => Char.ofNat (48 + k)))
  | [], _ => by cases isInf <;> rfl
  | k :: ks, h => by
    have hk := h k (by simp)
    have ih := tupleDigits_ok isInf ks (fun x hx => h x (by simp [hx]))
    have hl : pyLongAsLong (k : Int) = .ok k := by
      simp only [pyLongAsLong]; rw [if_neg (by omega)]
    have hr : ¬((k : Int) < 0 ∨ (k : Int) > 9) := by omega
    simp only [List.map_cons, tupleDigits, PyVal.asInt?, hl, bind, Except.bind, ih, pure, Except.pure, hr,
      ↓reduceIte]
    cases isInf <;> simp

/-- `dectuple_as_str` (_decimal.c:2779-2925), the text `Decimal()`/`create_decimal` parse from a
tuple or list: every check in order with its exact message, and the text for valid input.

A length other than 3; a sign that is not an int (a tuple, a str, any other object); an int sign
outside the C long (`OverflowError` from `PyLong_AsLong`, before the range check); a sign other
than 0 or 1; a str exponent other than `'F'`, `'n'`, `'N'`; a non-int, non-str exponent; a
coefficient that is not a tuple or list; a digit 10 at the front; each is its `ValueError` (or
`OverflowError`). A valid number `(s, digits, x)` is `+`/`-`, the digits (`0` when there are none),
`E` and `x` in decimal; `(s, digits, 'F')` is `+Inf`/`-Inf`, the digits checked and dropped. Wrong
functions that fail: accepting sign 2, accepting `'f'` (the compare is exact), a period-less
exponent, keeping an infinity's digits, an empty coefficient as the empty string. -/
def CDectupleExact : Prop :=
  (∀ t : List TItem, t.length ≠ 3 → dectupleAsStr t = .error (.valueError "argument must be a sequence of length 3")) ∧
  (∀ a b e : TItem, a.pv.asInt? = none →
    dectupleAsStr [a, b, e] = .error (.valueError "sign must be an integer with the value 0 or 1")) ∧
  (∀ (b e : TItem) (n : Int), (n < -(2 ^ 63) ∨ n > 2 ^ 63 - 1) →
    dectupleAsStr [.val (.int n), b, e] = .error (.overflowError "Python int too large to convert to C long")) ∧
  (∀ (b e : TItem) (n : Int), -(2 ^ 63) ≤ n → n ≤ 2 ^ 63 - 1 → n ≠ 0 → n ≠ 1 →
    dectupleAsStr [.val (.int n), b, e] = .error (.valueError "sign must be an integer with the value 0 or 1")) ∧
  (∀ (sg : Bool) (b : TItem) (s : String), s ≠ "F" → s ≠ "n" → s ≠ "N" →
    dectupleAsStr [.val (.bool sg), b, .val (.str s)] =
      .error (.valueError "string argument in the third position must be 'F', 'n' or 'N'")) ∧
  (∀ (sg : Bool) (b : TItem) (xs : List PyVal),
    dectupleAsStr [.val (.bool sg), b, .seq xs] = .error (.valueError "exponent must be an integer") ∧
    dectupleAsStr [.val (.bool sg), b, .val .other] = .error (.valueError "exponent must be an integer")) ∧
  (∀ (sg : Bool) (v : PyVal) (x : Int), -(2 ^ 63) ≤ x → x ≤ 2 ^ 63 - 1 →
    dectupleAsStr [.val (.bool sg), .val v, .val (.int x)] = .error (.valueError "coefficient must be a tuple of digits")) ∧
  (∀ (sg : Bool) (rest : List PyVal) (x : Int), -(2 ^ 63) ≤ x → x ≤ 2 ^ 63 - 1 →
    dectupleAsStr [.val (.bool sg), .seq (.int 10 :: rest), .val (.int x)] =
      .error (.valueError "coefficient must be a tuple of digits")) ∧
  (∀ (sg : Bool) (ds : List Nat) (x : Int), (∀ k ∈ ds, k ≤ 9) → -(2 ^ 63) ≤ x → x ≤ 2 ^ 63 - 1 →
    dectupleAsStr [.val (.bool sg), .seq (ds.map (fun k : Nat => PyVal.int (k : Int))), .val (.int x)] =
      .ok ((if sg then '-' else '+') :: (if ds = [] then ['0'] else ds.map (fun k => Char.ofNat (48 + k))) ++
        'E' :: (toString x).toList)) ∧
  (∀ (sg : Bool) (ds : List Nat), (∀ k ∈ ds, k ≤ 9) →
    dectupleAsStr [.val (.bool sg), .seq (ds.map (fun k : Nat => PyVal.int (k : Int))), .val (.str "F")] =
      .ok ((if sg then '-' else '+') :: "Inf".toList))

theorem pyLongAsLong_bool (sg : Bool) : pyLongAsLong (if sg then 1 else 0) = .ok (if sg then 1 else 0) := by
  cases sg <;> decide


theorem cDectupleExact_proven : CDectupleExact := by
  have hsg : ∀ sg : Bool, ((if sg then (1 : Int) else 0) ≠ 0 ∧ (if sg then (1 : Int) else 0) ≠ 1) = False := by
    intro sg; cases sg <;> simp
  have hl0 : pyLongAsLong 0 = .ok 0 := by decide
  have hl1 : pyLongAsLong 1 = .ok 1 := by decide
  refine ⟨fun t ht => ?_, fun a b e ha => ?_, fun b e n hn => ?_, fun b e n h1 h2 h3 h4 => ?_,
    fun sg b s h1 h2 h3 => ?_, fun sg b xs => ⟨?_, ?_⟩, fun sg v x h1 h2 => ?_, fun sg rest x h1 h2 => ?_,
    fun sg ds x hd h1 h2 => ?_, fun sg ds hd => ?_⟩
  · simp [dectupleAsStr, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [dectupleAsStr, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · have : pyLongAsLong n = .error (.overflowError "Python int too large to convert to C long") := by
      simp only [pyLongAsLong, hn, ↓reduceIte]
    simp [dectupleAsStr, TItem.pv, PyVal.asInt?, this, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · have : pyLongAsLong n = .ok n := by simp only [pyLongAsLong]; rw [if_neg (by omega)]
    simp [dectupleAsStr, TItem.pv, PyVal.asInt?, this, h3, h4, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [dectupleAsStr, TItem.pv, PyVal.asInt?, pyLongAsLong_bool, hsg, h1, h2, h3, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
      Except.pure]
  · simp [dectupleAsStr, TItem.pv, PyVal.asInt?, pyLongAsLong_bool, hsg, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [dectupleAsStr, TItem.pv, PyVal.asInt?, pyLongAsLong_bool, hsg, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [dectupleAsStr, TItem.pv, PyVal.asInt?, pyLongAsLong_bool, hsg, pyLongAsSsizeT_ok x h1 h2, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, sequenceAsTuple]
  · have h10 : pyLongAsLong 10 = .ok 10 := by decide
    simp [dectupleAsStr, TItem.pv, PyVal.asInt?, pyLongAsLong_bool, hsg, pyLongAsSsizeT_ok x h1 h2, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, sequenceAsTuple, tupleDigits, h10]
  · have ht := tupleDigits_ok false ds hd
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    cases sg <;> cases ds <;>
      simp_all [dectupleAsStr, TItem.pv, PyVal.asInt?, pyLongAsLong_bool, pyLongAsSsizeT_ok x h1 h2, bind,
        Except.bind, throw, throwThe, MonadExceptOf.throw, hl0, hl1, pure, Except.pure, sequenceAsTuple]
  · have ht := tupleDigits_ok true ds hd
    simp only [↓reduceIte] at ht
    cases sg <;>
      simp_all [dectupleAsStr, TItem.pv, PyVal.asInt?, pyLongAsLong_bool, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
        sequenceAsTuple]

/-! ## `imag`, `repr`, `str` -/

/-- `Decimal.imag` (`dec_imag`, _decimal.c:6011-6024, with `_dec_settriple`, :2420-2438) is a new
`Decimal` zero for every value (`Decimal('0')`, positive, exponent 0: what `_pydecimal`'s
`Decimal(0)` holds); `repr(d)` (`dec_repr`, :3611-3627) is `_pydecimal`'s `repr` whenever that
succeeds, and `str(d)` through `unicode_fromascii` (:3574-3586) is `_pydecimal`'s `str` (the
twins differ only where `_pydecimal` raises the int/str limit). Wrong functions that fail:
`imag` returning `self` or `-0`, `repr` with the engineering string, a `unicode_fromascii`
dropping the last character. -/
def CImagReprExact : Prop :=
  (∀ d : Dec, cDecImag d = .new decimalCls (.fin false 0 0)) ∧
  (∀ (d : Dec) (caps : Bool) (s : List Char), pyStr d caps = .ok s →
    cDecStrU caps d = s ∧ cDecRepr caps d = "Decimal('".toList ++ s ++ "')".toList ∧
    pyRepr d caps = .ok (cDecRepr caps d)) ∧
  (∀ (s : List Char) (n : Nat), n ≤ s.length → (unicodeFromAscii s n).length = n ∧
    ∀ i < n, (unicodeFromAscii s n)[i]? = s[i]?)

theorem cImagReprExact_proven : CImagReprExact := by
  refine ⟨fun d => rfl, fun d caps s h => ?_, fun s n hn => ⟨?_, fun i hi => ?_⟩⟩
  · have e := pyStr_toSci d caps s h
    refine ⟨by simp [cDecStrU, unicodeFromAscii, e], by simp [cDecRepr, e], ?_⟩
    simp [pyRepr, h, cDecRepr, e, bind, Except.bind, pure, Except.pure]
  · simp [unicodeFromAscii, hn]
  · simp [unicodeFromAscii, List.getElem?_take, hi]

end PyLean.Decimal
