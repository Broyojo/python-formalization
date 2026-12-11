import PyLean.Ipaddress.Format
import PyLean.Ipaddress.Mask4

/-!
Properties of `_BaseAddress.__format__`, `get_mixed_type_key` and `_BaseNetwork._address_class`.
-/

namespace PyLean.Ipaddress

open PyLean PyLean.UnicodeObj

/-! ## Digits -/

/-- A digit `d < 16` as a code point, lower-case (`0-9a-f`) or upper-case (`0-9A-F`). -/
def digitCp (upper : Bool) (d : Nat) : Nat :=
  if d < 10 then 48 + d else if upper then 55 + d else 87 + d

/-- The `D` lowest base-`b` digits of `v`, most significant first, leading zeros included. -/
def fixedDigits (upper : Bool) (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | D + 1, v => fixedDigits upper b D (v / b) ++ [digitCp upper (v % b)]

/-- A list of `4k` digits in groups of four, separated by `_` (95). -/
def group4 : List Nat → List Nat
  | a :: b :: c :: d :: e :: rest => [a, b, c, d, 95] ++ group4 (e :: rest)
  | l => l

theorem natDigits_acc (b : Nat) : ∀ fuel n (acc : List Nat),
    natDigits b fuel n acc = natDigits b fuel n [] ++ acc := by
  intro fuel
  induction fuel with
  | zero => intro n acc; rfl
  | succ fuel ih =>
    intro n acc
    simp only [natDigits]
    split
    · simp
    · rw [ih, ih (n / b) [hexLower (n % b)]]
      simp

theorem fixedDigits_zero (upper : Bool) (b : Nat) : ∀ D, fixedDigits upper b D 0 = List.replicate D 48 := by
  intro D
  induction D with
  | zero => rfl
  | succ D ih =>
    simp only [fixedDigits, Nat.zero_div, Nat.zero_mod, ih, digitCp]
    simp [List.replicate_succ']

theorem natDigits_pad (b : Nat) (hb : 2 ≤ b) : ∀ D fuel v, v < b ^ D → v < fuel →
    (natDigits b fuel v []).length ≤ D ∧
    List.replicate (D - (natDigits b fuel v []).length) 48 ++ natDigits b fuel v [] =
      fixedDigits false b D v ∨ D = 0 := by
  intro D
  induction D with
  | zero => intro fuel v _ _; exact Or.inr rfl
  | succ D ih =>
    intro fuel v hv hf
    left
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [natDigits]
    have hmod : v % b < b := Nat.mod_lt _ (by omega)
    split
    · rename_i h0
      have hvb : v < b := by
        rcases Nat.lt_or_ge v b with h | h
        · exact h
        · exfalso; have := Nat.div_pos h (by omega); omega
      refine ⟨by simp, ?_⟩
      simp only [fixedDigits, h0, fixedDigits_zero, List.length_singleton]
      rw [show D + 1 - 1 = D by omega]
      simp [digitCp, hexLower]
    · rename_i h0
      have hvb : v / b < b ^ D := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [Nat.pow_succ] at hv; exact hv
      have hlt : v / b < fuel := by
        have hv0 : 0 < v := Nat.pos_of_ne_zero (fun h => h0 (by simp [h]))
        have : v / b < v := Nat.div_lt_self hv0 (by omega)
        omega
      rcases ih fuel (v / b) hvb hlt with ⟨hl, ih'⟩ | hD
      · rw [natDigits_acc]
        refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
        simp only [fixedDigits, List.length_append, List.length_singleton]
        rw [show D + 1 - ((natDigits b fuel (v / b) []).length + 1) =
          D - (natDigits b fuel (v / b) []).length by omega, ← List.append_assoc, ih']
        simp [digitCp, hexLower]
      · subst hD
        have h1 : v / b < 1 := by simpa using hvb
        exact absurd (Nat.lt_one_iff.mp h1) h0

theorem digitsOf_pad (b D v : Nat) (hb : 2 ≤ b) (hD : 1 ≤ D) (hv : v < b ^ D) :
    (digitsOf b v).length ≤ D ∧
    List.replicate (D - (digitsOf b v).length) 48 ++ digitsOf b v = fixedDigits false b D v := by
  rcases natDigits_pad b hb D (v + 1) v hv (by omega) with h | h
  · exact h
  · omega

theorem digitsOf_ne (b v : Nat) : digitsOf b v ≠ [] := by
  unfold digitsOf
  rw [show v + 1 = v + 1 from rfl, natDigits]
  split
  · simp
  · rw [natDigits_acc]; simp

theorem digitsOf_head (b v : Nat) : ∀ c ∈ digitsOf b v, c ≠ 45 := by
  intro c hc
  have key : ∀ fuel n (acc : List Nat), (∀ c ∈ acc, c ≠ 45) → ∀ c ∈ natDigits b fuel n acc, c ≠ 45 := by
    intro fuel
    induction fuel with
    | zero => intro n acc h; exact h
    | succ fuel ih =>
      intro n acc h
      simp only [natDigits]
      have hd : hexLower (n % b) ≠ 45 := by unfold hexLower; split <;> omega
      split
      · intro c hc; simp at hc; rcases hc with rfl | hc; exact hd; exact h c hc
      · exact ih _ _ (by intro c hc; simp at hc; rcases hc with rfl | hc; exact hd; exact h c hc)
  exact key _ _ _ (by simp) c hc

/-! ## Grouping -/

/-- `ds` (least significant digit first) padded with zeros to `n` digits. -/
def padRev (n : Nat) (ds : List Nat) : List Nat := ds ++ List.replicate (n - ds.length) 48

theorem group4_four (l : List Nat) (h : l.length = 4) : group4 l = l := by
  match l, h with
  | [a, b, c, d], _ => rfl

theorem group4_append : ∀ (k : Nat) (A B : List Nat), A.length = 4 * (k + 1) → B.length = 4 →
    group4 (A ++ B) = group4 A ++ [95] ++ B := by
  intro k
  induction k with
  | zero =>
    intro A B hA hB
    match A, B, hA, hB with
    | [a, b, c, d], [e, f, g, h], _, _ => rfl
  | succ k ih =>
    intro A B hA hB
    match A, hA with
    | a :: b :: c :: d :: e :: rest, hA =>
      have hr : (e :: rest).length = 4 * (k + 1) := by simp at hA ⊢; omega
      show [a, b, c, d, 95] ++ group4 ((e :: rest) ++ B) = ([a, b, c, d, 95] ++ group4 (e :: rest)) ++ [95] ++ B
      rw [ih (e :: rest) B hr hB]
      simp

theorem groupNext_four (i prev : Nat) (h : (i = 0 ∧ prev = 0) ∨ (i = 1 ∧ prev = 4)) :
    groupNext [4] i prev = (4, 1, 4) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem groupLoop_step (fuel i prev : Nat) (useSep : Bool) (ds : List Nat) (count : Nat)
    (out : List Nat) (iters : Nat) (hg : groupNext [4] i prev = (4, 1, 4)) (mw : Int) (hmw : 4 ≤ mw) :
    groupLoop [4] [95] (fuel + 1) i prev useSep (ds.length : Int) mw ds.reverse count out iters =
      if ((ds.length - min ds.length 4 : Nat) : Int) ≤ 0 ∧ mw - 4 ≤ 0 then
        .ok (count + (if useSep then 1 else 0) + 4,
          List.replicate (4 - min ds.length 4) 48 ++ (ds.reverse.take (min ds.length 4)).reverse ++
            (if useSep then [95] else []) ++ out, iters + 1)
      else groupLoop [4] [95] fuel 1 4 true ((ds.length - min ds.length 4 : Nat) : Int) (mw - 4 - 1)
        (ds.reverse.drop (min ds.length 4)) (count + (if useSep then 1 else 0) + 4)
        (List.replicate (4 - min ds.length 4) 48 ++ (ds.reverse.take (min ds.length 4)).reverse ++
          (if useSep then [95] else []) ++ out) (iters + 1) := by
  rw [groupLoop, hg]
  have hlen : min (4 : Int) (max (max (ds.length : Int) mw) 1) = 4 := by omega
  have hz : max 0 ((4 : Int) - ds.length) = ((4 - min ds.length 4 : Nat) : Int) := by omega
  have hc : max 0 (min (ds.length : Int) 4) = ((min ds.length 4 : Nat) : Int) := by omega
  have hr : (ds.length : Int) - ((min ds.length 4 : Nat) : Int) = ((ds.length - min ds.length 4 : Nat) : Int) := by omega
  have hk : ∀ c : Nat, c + (4 - min ds.length 4) + min ds.length 4 = c + 4 := fun c => by omega
  have h4 : ((4 : Nat) : Int) = 4 := rfl
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  simp only [show (4 : Nat) > 0 from by decide, ↓reduceIte, h4, h1]
  simp only [hlen, hz, hc,
    Int.toNat_natCast, groupPiece, List.length_singleton, hr, hk, List.append_assoc, h1]

theorem groupLoop_k : ∀ (k fuel i prev : Nat) (useSep : Bool) (ds : List Nat) (count : Nat)
    (out : List Nat) (iters : Nat), groupNext [4] i prev = (4, 1, 4) → ds.length ≤ 4 * (k + 1) →
    k + 1 ≤ fuel →
    ∃ it, groupLoop [4] [95] fuel i prev useSep (ds.length : Int) (5 * (k + 1) - 1 : Nat) ds.reverse
        count out iters =
      .ok (count + (if useSep then 1 else 0) + (5 * (k + 1) - 1),
        group4 (List.replicate (4 * (k + 1) - ds.length) 48 ++ ds) ++
          (if useSep then [95] else []) ++ out, it) := by
  intro k
  induction k with
  | zero =>
    intro fuel i prev useSep ds count out iters hg hl hf
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    refine ⟨iters + 1, ?_⟩
    rw [groupLoop_step fuel i prev useSep ds count out iters hg _ (by omega)]
    have hm : min ds.length 4 = ds.length := by omega
    rw [if_pos (by rw [hm]; omega)]
    rw [hm, List.take_of_length_le (by simp), List.reverse_reverse,
      group4_four _ (by simp; omega)]
  | succ k ih =>
    intro fuel i prev useSep ds count out iters hg hl hf
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [groupLoop_step fuel i prev useSep ds count out iters hg _ (by omega)]
    rw [if_neg (by omega)]
    have hd : ds.reverse.drop (min ds.length 4) = (ds.take (ds.length - min ds.length 4)).reverse :=
      List.drop_reverse
    have ht : (ds.reverse.take (min ds.length 4)).reverse = ds.drop (ds.length - min ds.length 4) := by
      rw [List.take_reverse, List.reverse_reverse]
    rw [hd, ht]
    have hlen' : (ds.take (ds.length - min ds.length 4)).length = ds.length - min ds.length 4 := by
      simp
    have hmw : ((5 * (k + 1 + 1) - 1 : Nat) : Int) - 4 - 1 = ((5 * (k + 1) - 1 : Nat) : Int) := by omega
    rw [hmw]
    obtain ⟨it, h⟩ := ih fuel 1 4 true (ds.take (ds.length - min ds.length 4))
      (count + (if useSep then 1 else 0) + 4)
      (List.replicate (4 - min ds.length 4) 48 ++ ds.drop (ds.length - min ds.length 4) ++
        (if useSep then [95] else []) ++ out) (iters + 1) (groupNext_four 1 4 (Or.inr ⟨rfl, rfl⟩))
      (by rw [hlen']; omega) (by omega)
    rw [hlen'] at h
    refine ⟨it, ?_⟩
    rw [h]
    simp only [Except.ok.injEq, Prod.mk.injEq, if_true]
    refine ⟨by omega, ?_, trivial⟩
    · by_cases h4 : 4 ≤ ds.length
      · have hm : min ds.length 4 = 4 := by omega
        rw [hm]
        have hA : (List.replicate (4 * (k + 1) - (ds.length - 4)) 48 ++ ds.take (ds.length - 4)).length =
            4 * (k + 1) := by simp; omega
        have hB : (ds.drop (ds.length - 4)).length = 4 := by simp; omega
        have e := group4_append k _ _ hA hB
        rw [List.append_assoc, List.take_append_drop] at e
        rw [show 4 * (k + 1 + 1) - ds.length = 4 * (k + 1) - (ds.length - 4) by omega, e]
        simp
      · have hm : min ds.length 4 = ds.length := by omega
        rw [hm]
        simp only [Nat.sub_self, List.take_zero, List.length_nil, Nat.sub_zero, List.append_nil,
          List.drop_zero]
        have hA : (List.replicate (4 * (k + 1)) 48).length = 4 * (k + 1) := by simp
        have hB : (List.replicate (4 - ds.length) 48 ++ ds).length = 4 := by simp; omega
        have e := group4_append k _ _ hA hB
        rw [show 4 * (k + 1 + 1) - ds.length = 4 * (k + 1) + (4 - ds.length) by omega,
          ← List.replicate_append_replicate,
          show List.replicate (4 * (k + 1)) 48 ++ List.replicate (4 - ds.length) 48 ++ ds =
            List.replicate (4 * (k + 1)) 48 ++ (List.replicate (4 - ds.length) 48 ++ ds) from
            List.append_assoc _ _ _, e]
        simp

theorem itg_plain (ds : List Nat) (D : Nat) (hl : ds.length ≤ D) (hD : 1 ≤ D) :
    ∃ it, insertThousandsGrouping ds (D : Int) [127] [] =
      .ok (D, List.replicate (D - ds.length) 48 ++ ds, it) := by
  refine ⟨0, ?_⟩
  unfold insertThousandsGrouping
  rw [show ds.length + (max 0 (D : Int)).toNat + 2 = (ds.length + (max 0 (D : Int)).toNat + 1) + 1 by omega,
    groupLoop]
  have hg : groupNext [127] 0 0 = (0, 0, 0) := rfl
  have hmx : max 0 (D : Int) = (D : Int) := by omega
  have hlen : max (max (ds.length : Int) (D : Int)) 1 = (D : Int) := by omega
  have hz : max 0 ((D : Int) - ds.length) = ((D - ds.length : Nat) : Int) := by omega
  have hc : max 0 (min (ds.length : Int) (D : Int)) = ((ds.length : Nat) : Int) := by omega
  simp only [hg, hmx, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, hlen, hz, hc, Int.toNat_natCast, groupPiece,
    List.take_of_length_le (by simp : ds.reverse.length ≤ ds.length), List.reverse_reverse]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, Except.ok.injEq, Prod.mk.injEq, and_true]
  omega

theorem itg_group (ds : List Nat) (k : Nat) (hl : ds.length ≤ 4 * (k + 1)) :
    ∃ it, insertThousandsGrouping ds ((5 * (k + 1) - 1 : Nat) : Int) [4] [95] =
      .ok (5 * (k + 1) - 1, group4 (List.replicate (4 * (k + 1) - ds.length) 48 ++ ds), it) := by
  unfold insertThousandsGrouping
  have hmx : max 0 (((5 * (k + 1) - 1 : Nat)) : Int) = ((5 * (k + 1) - 1 : Nat) : Int) := by omega
  rw [hmx]
  obtain ⟨it, h⟩ := groupLoop_k k (ds.length + (((5 * (k + 1) - 1 : Nat)) : Int).toNat + 2) 0 0 false ds
    0 [] 0 (groupNext_four 0 0 (Or.inl ⟨rfl, rfl⟩)) hl (by rw [Int.toNat_natCast]; omega)
  refine ⟨it, ?_⟩
  rw [h]
  simp

/-! ## `int.__format__` on the spec `__format__` builds -/

/-- Upper-case the text for the `X` type. -/
def upIf (t : Nat) (s : List Nat) : List Nat := if t = 88 then s.map pyToUpper else s

theorem cnw_eq (np : Nat) (digits : List Nat) (sep : List Nat) (grouping : List Nat) (f : FormatSpec)
    (hs : f.sign = 0) (hfill : f.fillChar = 48) (hal : f.align = 61) (n : Nat) (text : List Nat) (it : Nat)
    (hne : digits ≠ [])
    (hITG : insertThousandsGrouping digits (f.width - (np : Int)) grouping sep = .ok (n, text, it))
    (hn : (n : Int) + np = f.width) :
    calcNumberWidths np 0 digits 0 sep grouping f = .ok (0, none, 0, 0, text) := by
  have hlen : digits.length ≠ 0 := by simpa using hne
  have hw : f.width - ((0 : Nat) + np + (0 : Nat) : Int) = f.width - (np : Int) := by omega
  unfold calcNumberWidths
  simp only [hs, hfill, hal, show ((0 : Nat) == 43) = false from rfl, show ((0 : Nat) == 32) = false from rfl,
    show ((0 : Nat) == 45) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.and_self, hlen]
  rw [show ((0 : Nat) : Int) + (np : Int) + ((0 : Nat) : Int) = (np : Int) by omega, hITG]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [if_neg (by omega)]

theorem longFormat_nat (v base : Nat) (hb : base = 2 ∨ base = 16) :
    longFormat (v : Int) base = .ok ([48, if base = 2 then 98 else 120] ++ digitsOf base v) := by
  rcases hb with rfl | rfl <;> simp [longFormat]

theorem fls_eq (v base : Nat) (hb : base = 2 ∨ base = 16) (f : FormatSpec)
    (hs : f.sign = 0) (hfill : f.fillChar = 48) (hal : f.align = 61) (hty : f.type ≠ 110)
    (n : Nat) (text : List Nat) (it : Nat)
    (hITG : insertThousandsGrouping (digitsOf base v) (f.width - ((if f.alternate then 2 else 0 : Nat) : Int))
      (localeInfo f.thousands).2 (localeInfo f.thousands).1 = .ok (n, text, it))
    (hn : (n : Int) + ((if f.alternate then 2 else 0 : Nat) : Int) = f.width) :
    formatLongSlow (v : Int) f base 2 =
      .ok (fillNumber 0 none (([48, if base = 2 then 98 else 120] ++ digitsOf base v).take
        (if f.alternate then 2 else 0)) 0 text [] 0 48 (f.type == 88)) := by
  unfold formatLongSlow
  rw [longFormat_nat v base hb]
  have h45 : (some (48 : Nat) == some 45) = false := rfl
  have hloc : (if (f.type == 110) = true then LT_CURRENT_LOCALE else f.thousands) = f.thousands := by
    simp [hty]
  dsimp only [bind, Except.bind]
  simp only [List.cons_append, List.nil_append, List.head?_cons, h45, Bool.false_eq_true, ↓reduceIte,
    List.drop_succ_cons, List.drop_zero, hloc]
  rw [cnw_eq _ _ _ _ f hs hfill hal n text it (digitsOf_ne base v) hITG hn, hfill]

theorem fli_core (v : Nat) (a grp : Bool) (t D k : Nat) (fr : Nat)
    (ht : t = 98 ∨ t = 120 ∨ t = 88) (hD : D = 4 * (k + 1))
    (hv : v < (if t = 98 then 2 else 16) ^ D) :
    formatLongInternal (v : Int)
      { fillChar := 48, align := 61, alternate := a,
        width := (((if grp then D + D / 4 - 1 else D) + (if a then 2 else 0) : Nat) : Int),
        thousands := if grp then LT_UNDER_FOUR_LOCALE else LT_NO_LOCALE, fracThousands := fr,
        type := t } true =
      .ok (upIf t ((if a then [48, if t = 98 then 98 else 120] else []) ++
        (if grp then group4 else id) (fixedDigits false (if t = 98 then 2 else 16) D v))) := by
  have hr : 2 ≤ (if t = 98 then 2 else 16) := by split <;> omega
  obtain ⟨hl, hpad⟩ := digitsOf_pad _ D v hr (by omega) hv
  have hne := digitsOf_ne (if t = 98 then 2 else 16) v
  -- the grouped text and its width
  have hITG : ∃ it, insertThousandsGrouping (digitsOf (if t = 98 then 2 else 16) v)
      ((((if grp then D + D / 4 - 1 else D) + (if a then 2 else 0) : Nat) : Int) - ((if a then 2 else 0 : Nat) : Int))
      (localeInfo (if grp then LT_UNDER_FOUR_LOCALE else LT_NO_LOCALE)).2
      (localeInfo (if grp then LT_UNDER_FOUR_LOCALE else LT_NO_LOCALE)).1 =
      .ok (if grp then D + D / 4 - 1 else D,
        (if grp then group4 else id) (fixedDigits false (if t = 98 then 2 else 16) D v), it) := by
    have hw : ((((if grp then D + D / 4 - 1 else D) + (if a then 2 else 0) : Nat) : Int) -
        ((if a then 2 else 0 : Nat) : Int)) = (((if grp then D + D / 4 - 1 else D) : Nat) : Int) := by
      omega
    rw [hw]
    cases grp
    · simp only [Bool.false_eq_true, ↓reduceIte, id]
      rw [← hpad]
      exact itg_plain _ D hl (by omega)
    · simp only [↓reduceIte]
      rw [show D + D / 4 - 1 = 5 * (k + 1) - 1 by omega, ← hpad]
      have := itg_group (digitsOf (if t = 98 then 2 else 16) v) k (by omega)
      rw [show 4 * (k + 1) - (digitsOf (if t = 98 then 2 else 16) v).length =
        D - (digitsOf (if t = 98 then 2 else 16) v).length by omega] at this
      exact this
  obtain ⟨it, hITG⟩ := hITG
  have hb : (if t = 98 then 2 else 16) = 2 ∨ (if t = 98 then 2 else 16) = 16 := by split <;> simp
  have hslow := fls_eq v _ hb
    { fillChar := 48, align := 61, alternate := a,
      width := (((if grp then D + D / 4 - 1 else D) + (if a then 2 else 0) : Nat) : Int),
      thousands := if grp then LT_UNDER_FOUR_LOCALE else LT_NO_LOCALE, fracThousands := fr, type := t }
    rfl rfl rfl (by show t ≠ 110; rcases ht with h | h | h <;> omega) _ _ it hITG (by dsimp only; omega)
  unfold formatLongInternal
  have hw : ((((if grp then D + D / 4 - 1 else D) + (if a then 2 else 0) : Nat) : Int) == -1) = false := by
    simp; omega
  rcases ht with rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [hw, Bool.false_and, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte] at hslow ⊢ <;>
    rw [hslow] <;> cases a <;> simp [fillNumber, upIf]

/-! ## The spec `__format__` passes on -/

/-- The base after resolving `n` (:643-647): `b` for IPv4, `x` for IPv6. -/
def fmtBaseOf (bits : Nat) (c : Char) : Char :=
  if c = 'n' then (if versionOf bits = 4 then 'b' else 'x') else c

/-- The code point of a base character. -/
def baseCp (c : Char) : Nat := c.toNat

/-- Digits shown: one per bit for `b`, one per nibble for `x`/`X`. -/
def digitCount (bits : Nat) (fb : Char) : Nat := if fb = 'b' then bits else bits / 4

/-- The radix of a base character. -/
def radixOf (fb : Char) : Nat := if fb = 'b' then 2 else 16

/-- The width `padlen` of the spec (:649-658). -/
def fmtWidth (bits : Nat) (alt grp : Bool) (c : Char) : Nat :=
  (if grp then digitCount bits (fmtBaseOf bits c) + digitCount bits (fmtBaseOf bits c) / 4 - 1
    else digitCount bits (fmtBaseOf bits c)) + (if alt then 2 else 0)

theorem parse_intSpec (bits : Nat) (alt grp : Bool) (c : Char) (hb : IsVersion bits)
    (hc : isFmtBase c = true) :
    parseFormatSpec "int" ((intSpec bits alt grp c).map Char.toNat) 100 62 =
      .ok { fillChar := 48, align := 61, alternate := alt,
            width := (fmtWidth bits alt grp c : Int),
            thousands := if grp then LT_UNDER_FOUR_LOCALE else LT_NO_LOCALE, fracThousands := 0,
            type := (fmtBaseOf bits c).toNat } := by
  have hc' : c = 'x' ∨ c = 'b' ∨ c = 'n' ∨ c = 'X' := by
    simp only [isFmtBase, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with ((h | h) | h) | h <;> simp [h]
  rcases hb with rfl | rfl <;> rcases hc' with rfl | rfl | rfl | rfl <;> cases alt <;> cases grp <;> rfl

/-- What `format(self, fmt)` gives for a matching `fmt` with groups `alternate`, `grouping` and base
`c` (:640-660), stated without the `int.__format__` machinery: the `max_prefixlen`-wide (binary) or
`max_prefixlen / 4`-wide (hex) zero-padded digits of the address, in groups of four separated by
`_` when `grouping`, after `0b`/`0x` when `alternate`, all upper-cased for `X`. -/
def expectedFmt (bits ip : Nat) (alt grp : Bool) (c : Char) : List Nat :=
  let fb := fmtBaseOf bits c
  let body := fixedDigits false (radixOf fb) (digitCount bits fb) ip
  let body := if grp then group4 body else body
  let s := (if alt then [48, if fb = 'b' then 98 else 120] else []) ++ body
  if fb = 'X' then s.map pyToUpper else s

theorem fla_eq (bits ip : Nat) (alt grp : Bool) (c : Char) (hb : IsVersion bits) (hip : ip < 2 ^ bits)
    (hc : isFmtBase c = true) :
    formatLongAdvanced (ip : Int) "int" ((intSpec bits alt grp c).map Char.toNat) [] =
      .ok (some (expectedFmt bits ip alt grp c)) := by
  have hc' : c = 'x' ∨ c = 'b' ∨ c = 'n' ∨ c = 'X' := by
    simp only [isFmtBase, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with ((h | h) | h) | h <;> simp [h]
  have hfb : fmtBaseOf bits c = 'x' ∨ fmtBaseOf bits c = 'b' ∨ fmtBaseOf bits c = 'X' := by
    unfold fmtBaseOf
    rcases hc' with rfl | rfl | rfl | rfl <;> by_cases h : versionOf bits = 4 <;> simp [h]
  have hne : ((intSpec bits alt grp c).map Char.toNat).isEmpty = false := by
    simp [intSpec]
  have ht : (fmtBaseOf bits c).toNat = 98 ∨ (fmtBaseOf bits c).toNat = 120 ∨ (fmtBaseOf bits c).toNat = 88 := by
    rcases hfb with h | h | h <;> rw [h] <;> decide
  have hrad : (if (fmtBaseOf bits c).toNat = 98 then 2 else 16) = radixOf (fmtBaseOf bits c) := by
    unfold radixOf; rcases hfb with h | h | h <;> rw [h] <;> decide
  have hD : digitCount bits (fmtBaseOf bits c) = 4 * (digitCount bits (fmtBaseOf bits c) / 4 - 1 + 1) := by
    unfold digitCount; rcases hb with rfl | rfl <;> split <;> omega
  have hv : ip < (if (fmtBaseOf bits c).toNat = 98 then 2 else 16) ^ digitCount bits (fmtBaseOf bits c) := by
    rw [hrad]; unfold radixOf digitCount
    rcases hb with rfl | rfl <;> rcases hfb with h | h | h <;> rw [h] <;> simp at hip ⊢ <;> omega
  unfold formatLongAdvanced
  rw [hne, if_neg Bool.false_ne_true, parse_intSpec bits alt grp c hb hc]
  unfold fmtWidth
  dsimp only [bind, Except.bind]
  have htt : ((fmtBaseOf bits c).toNat == 98 || (fmtBaseOf bits c).toNat == 99 ||
      (fmtBaseOf bits c).toNat == 100 || (fmtBaseOf bits c).toNat == 111 ||
      (fmtBaseOf bits c).toNat == 120 || (fmtBaseOf bits c).toNat == 88 ||
      (fmtBaseOf bits c).toNat == 110) = true := by
    rcases ht with h | h | h <;> rw [h] <;> rfl
  rw [if_pos htt, show ("int" == "int") = true from rfl, fli_core ip alt grp _ _ _ 0 ht hD hv, hrad]
  simp only [Functor.map, Except.map, Except.ok.injEq, Option.some.injEq]
  unfold expectedFmt upIf
  generalize fmtBaseOf bits c = fb at hfb ⊢
  rcases hfb with rfl | rfl | rfl <;> cases grp <;> rfl

/-! ## `_BaseAddress.__format__` end to end -/

/-- An address or an interface: the receivers of `_BaseAddress.__format__`. -/
def IsAddrLike : Operand → Prop
  | .addr .. | .iface .. => True
  | _ => False

/-- `format(obj, fmt)` for every address and interface (well formed: `OpWf`, the type invariant of
the constructors) and every format string `fmt` (code points), ipaddress.py:613-660:

1. `fmt == ''` gives `str(self)`;
2. `fmt` ending in `s` gives `format(str(self), fmt)`, `str.__format__` with the whole spec (so `'s'`,
   `'>20s'` pad, `'xs'` raises `str.__format__`'s ValueError);
3. a full match of `(#?)(_?)([xbnX])` gives exactly `expectedFmt`: the `max_prefixlen` binary digits
   (`b`, and `n` for IPv4) or `max_prefixlen / 4` hex digits (`x`, `X`, and `n` for IPv6) of the
   address, zero-padded, in `_`-separated groups of four with `_`, after `0b`/`0x` with `#`,
   upper-cased (prefix included) for `X`;
4. anything else raises `TypeError('unsupported format string passed to IPv4Address.__format__')`
   (with the receiver's class name), from `object.__format__`. -/
def AddrFormatSpec : Prop :=
  ∀ (o : Operand) (fmt : List Nat), IsAddrLike o → OpWf o →
    (fmt = [] → addrFormat o fmt = .ok ((opText o).map Char.toNat)) ∧
    (fmt.getLast? = some 115 →
      addrFormat o fmt = UnicodeObj.formatStrAdvanced ((opText o).map Char.toNat) fmt) ∧
    (∀ al grp c, fmtMatch (fmt.map Char.ofNat) = some (al, grp, c) →
      addrFormat o fmt = .ok (expectedFmt o.bits o.ip al grp c)) ∧
    (fmt ≠ [] → fmt.getLast? ≠ some 115 → fmtMatch (fmt.map Char.ofNat) = none →
      addrFormat o fmt = .error (.typeError s!"unsupported format string passed to {tpNameOf o}.__format__"))

theorem fmtMatch_some (l : List Char) (a g : Bool) (c : Char) (h : fmtMatch l = some (a, g, c)) :
    isFmtBase c = true ∧ l.getLast? = some c := by
  unfold fmtMatch at h
  split at h <;> (try split at h) <;> simp_all

theorem addrFormatSpec_proven : AddrFormatSpec := by
  intro o fmt ho hwf
  have hk : ∃ b ip, IsVersion b ∧ ip < 2 ^ b ∧ o.bits = b ∧ o.ip = ip := by
    cases o with
    | addr b ip sc => exact ⟨b, ip, hwf.1, hwf.2.1, rfl, rfl⟩
    | iface b ip sc p => exact ⟨b, ip, hwf.1, hwf.2.1, rfl, rfl⟩
    | net n => exact absurd ho id
    | other t => exact absurd ho id
  obtain ⟨b, ip, hb, hip, hob, hoi⟩ := hk
  have hstr := opStr_text o hwf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; subst h
    simp [addrFormat, hstr, UnicodeObj.formatStrAdvanced, UnicodeObj.formatStrAdvancedObj]
    rfl
  · intro h
    unfold addrFormat
    rw [if_pos (by simp [h]), hstr]
    rfl
  · intro al grp c hm
    obtain ⟨hc, hl⟩ := fmtMatch_some _ _ _ _ hm
    have hne : fmt ≠ [] := by rintro rfl; simp at hl
    have h115 : fmt.getLast? ≠ some 115 := by
      intro h
      rw [List.getLast?_map, h] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      subst hl
      exact absurd hc (by decide)
    unfold addrFormat
    rw [if_neg (by cases fmt with
      | nil => exact absurd rfl hne
      | cons x xs => simp [h115])]
    rw [hm]
    simp only []
    rw [hob, hoi, fla_eq b ip al grp c hb hip hc]
    rfl
  · intro hne h115 hm
    unfold addrFormat
    rw [if_neg (by cases fmt with
      | nil => exact absurd rfl hne
      | cons x xs => simp [h115]), hm]
    rfl

/-! ## `get_mixed_type_key` -/

/-- `get_mixed_type_key(obj)`, ipaddress.py:355-377 with `_get_address_key` (:607-608) and
`_get_networks_key` (:911-919), for every well-formed operand (`OpWf`, the constructors'
invariant): a network gives `(version, network_address, netmask)`, with version 4 or 6, the network
address carrying the network's scope id and the netmask `p` ones then `max_prefixlen - p` zeros with
no scope id; an address or an interface (`isinstance(obj, _BaseAddress)`) gives `(version, obj)`,
the object itself; anything else `NotImplemented`. -/
def MixedKeySpec : Prop :=
  ∀ o : Operand, OpWf o →
    getMixedTypeKey o = match o with
      | .net n => .tup [.int (if n.bits = 32 then 4 else 6), .addr n.bits n.addr n.scope,
          .addr n.bits ((2 ^ n.prefixlen - 1) <<< (n.bits - n.prefixlen)) none]
      | .addr b _ _ | .iface b _ _ _ => .tup [.int (if b = 32 then 4 else 6), .self]
      | .other _ => .notImplemented

theorem mixedKeySpec_proven : MixedKeySpec := by
  intro o hwf
  have hv : ∀ b, IsVersion b → versionOf b = if b = 32 then 4 else 6 := by
    intro b hb; rcases hb with rfl | rfl <;> rfl
  cases o with
  | addr b ip sc => simp [getMixedTypeKey, getAddressKey, hv b hwf.1]
  | iface b ip sc p => simp [getMixedTypeKey, getAddressKey, hv b hwf.1]
  | net n =>
    simp [getMixedTypeKey, getNetworksKey, hv n.bits hwf.1, Net.netmask,
      ipIntFromPrefix_eq n.bits n.prefixlen hwf.2.1.1]
  | other t => rfl

/-! ## `_BaseNetwork._address_class` -/

/-- `self._address_class` (ipaddress.py:776-782 with the class attributes :1497, :2296):
`IPv4Address` for an `IPv4Network`, `IPv6Address` for an `IPv6Network`, and for any other receiver
that reaches the base property `NotImplementedError` whose message is `str(type(self))`
right-justified to 200 characters then ` has no associated address class`, where `str(type(self))`
is `<class 'module.qualname'>`, or `<class 'tp_name'>` for a builtin class or a non-str
`__module__`. -/
def AddressClassSpec : Prop :=
  addressClassOf .v4 = .ok .v4 ∧ addressClassOf .v6 = .ok .v6 ∧
  ∀ (m : Option String) (q t : String),
    let r : String := match m with
      | some m => if m = "builtins" then "<class '" ++ t ++ "'>" else "<class '" ++ m ++ "." ++ q ++ "'>"
      | none => "<class '" ++ t ++ "'>"
    addressClassOf (.other m q t) =
      .error (.named "NotImplementedError"
        (String.ofList (List.replicate (200 - r.length) ' ') ++ r ++ " has no associated address class"))

theorem addressClassSpec_proven : AddressClassSpec := by
  refine ⟨rfl, rfl, ?_⟩
  intro m q t
  have key : ∀ r : String, (addressClassGetter r.toList).map (fun _ => AddrCls.v4) =
      .error (.named "NotImplementedError"
        (String.ofList (List.replicate (200 - r.length) ' ') ++ r ++ " has no associated address class")) := by
    intro r
    simp only [addressClassGetter, pad200, Except.map, String.length_toList]
    congr 2
    rw [String.ofList_append, String.ofList_toList]
  cases m with
  | none => exact key _
  | some m =>
    by_cases h : m = "builtins"
    · subst h; exact key _
    · simp only [addressClassOf, typeRepr, if_neg h, ne_eq, not_false_eq_true, ↓reduceIte]
      have := key ("<class '" ++ m ++ "." ++ q ++ "'>")
      simpa [String.toList_append, h] using this

end PyLean.Ipaddress
