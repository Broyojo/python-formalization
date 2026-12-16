import PyLean.UnicodeObj.FormatPercentSpec

/-!
Whole-body property of `unicode_format_arg_output` (Objects/unicode_format.c:820-969): the text it
writes is the field layout of printf-style formatting, written apart from the model, and it raises
`MemoryError` exactly when the writer cannot take that text.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- The sign of a converted text, for a number (`sign0`): its own `-` or `+`, else `+` with the `+`
flag, a space with the space flag, or none; and what follows it. A text that is not a number has no
sign. -/
def docSignSplit (fl : FFlags) (sign0 : Bool) (body : Str) : Str × Str :=
  let added : Str := if fl.sign then [43] else if fl.blank then [32] else []
  if sign0 then
    match body with
    | c :: t => if c = 45 ∨ c = 43 then ([c], t) else (added, body)
    | [] => (added, body)
  else ([], body)

/-- `s r a` keep at most `prec` characters. -/
def docBody (arg : FArg) (s : Str) : Str :=
  if (arg.ch = 115 ∨ arg.ch = 114 ∨ arg.ch = 97) ∧ 0 ≤ arg.prec then s.take arg.prec.toNat else s

/-- `#` with `x X o`: the marker stays in front of the padding. -/
def docHasAlt (arg : FArg) : Bool := arg.flags.alt && (arg.ch == 120 || arg.ch == 88 || arg.ch == 111)

/-- The layout of a converted text `s` (Doc/library/stdtypes.rst, printf-style String Formatting):
sign, marker and digits, padded to the width with spaces on the right for `-`, with zeros after the
sign and marker for a number with `0`, else with spaces on the left. -/
def docOutput (arg : FArg) (sign0 : Bool) (s : Str) : Str :=
  let (sg, rest) := docSignSplit arg.flags sign0 (docBody arg s)
  let (pre, core) : Str × Str := if docHasAlt arg then (rest.take 2, rest.drop 2) else ([], rest)
  let pad := (arg.width - ((sg.length + pre.length + core.length : Nat) : Int)).toNat
  if arg.flags.ljust then sg ++ pre ++ core ++ List.replicate pad 32
  else if sign0 ∧ arg.flags.zero then sg ++ pre ++ List.replicate pad 48 ++ core
  else List.replicate pad 32 ++ sg ++ pre ++ core

/-- The assertion of unicode_format.c:926-927 and :953-954: with `#` and `x X o`, the text after the
sign starts with `0` and the conversion character, as `_PyUnicode_FormatLong` and
`_PyLong_FormatWriter` write it. -/
def AltMarked (arg : FArg) (sign0 : Bool) (s : Str) : Prop :=
  docHasAlt arg = true → ∃ t, (docSignSplit arg.flags sign0 (docBody arg s)).2 = 48 :: arg.ch :: t

/-- `unicode_format_arg_output` writes `docOutput`, at any writer position, for every text, flag,
width and precision the parser leaves (`-1` or more), and raises `MemoryError` exactly when the
writer cannot take that many characters. -/
def PercentOutputSpec : Prop :=
  ∀ (pos : Nat) (arg : FArg) (sign0 : Bool) (s : Str), -1 ≤ arg.width → -1 ≤ arg.prec →
    (sign0 = true → ¬(arg.ch = 115 ∨ arg.ch = 114 ∨ arg.ch = 97)) → AltMarked arg sign0 s →
    formatArgOutputW pos arg sign0 s =
      if prepareFails pos (docOutput arg sign0 s).length then .error writerNoMemory
      else .ok (docOutput arg sign0 s)

set_option maxHeartbeats 1000000 in
/-- `formatArgTail` in closed form, once the text after the sign is known to be the marker and the
digits. -/
theorem tail_closed (arg : FArg) (fill : Nat) (sign : Bool) (signchar : Nat) (len : Int)
    (pindex : Nat) (str core : Str) (hfill : fill = 32 ∨ fill = 48)
    (hstr : (str.drop pindex).take len.toNat =
      (if docHasAlt arg then [48, arg.ch] else []) ++ core)
    (hlen : len = ((if docHasAlt arg then 2 else 0) + core.length : Nat)) :
    formatArgTail arg fill sign signchar len pindex str =
      let sgl : Str := if sign then [signchar] else []
      let pre : Str := if docHasAlt arg then [48, arg.ch] else []
      let pad := (arg.width - ((sgl.length + pre.length + core.length : Nat) : Int)).toNat
      if arg.flags.ljust then sgl ++ pre ++ core ++ List.replicate pad 32
      else if fill ≠ 32 then sgl ++ pre ++ List.replicate pad fill ++ core
      else List.replicate pad 32 ++ sgl ++ pre ++ core := by
  have hA : (arg.flags.alt && (arg.ch == 120 || arg.ch == 88 || arg.ch == 111)) = docHasAlt arg := rfl
  unfold formatArgTail
  simp only [hA]
  cases hd : docHasAlt arg
  · simp only [hd, if_false, Bool.false_eq_true, List.nil_append] at hstr hlen ⊢
    have hb : (str.drop pindex).take len.toNat = core := hstr
    rw [hb]
    rcases hfill with rfl | rfl <;> cases sign <;> cases hl : arg.flags.ljust <;>
      simp only [hl, Bool.false_eq_true, if_false, if_true, Bool.true_and, Bool.false_and,
        Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false, bne_self_eq_false,
        List.length_nil, List.length_cons, List.nil_append, List.append_nil, beq_self_eq_true]
    all_goals subst hlen
    all_goals (repeat' split) <;> (try simp_all) <;> (try omega)
  · simp only [hd, if_true] at hstr hlen ⊢
    have hb : (str.drop (pindex + 2)).take (len - 2).toNat = core := by
      have h2 := congrArg (List.drop 2) hstr
      rw [List.drop_take] at h2
      simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero] at h2
      rw [← h2, List.drop_drop]
      congr 2
      omega
    rw [hb]
    rcases hfill with rfl | rfl <;> cases sign <;> cases hl : arg.flags.ljust <;>
      simp only [hl, Bool.false_eq_true, if_false, if_true, Bool.true_and, Bool.false_and,
        Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false, bne_self_eq_false,
        List.length_nil, List.length_cons, List.nil_append, List.append_nil, beq_self_eq_true]
    all_goals subst hlen
    all_goals (repeat' split) <;> (try simp_all) <;> (try omega)

/-- `formatArgTail` writes `docOutput` once the sign it was handed is the documented one. -/
theorem tail_doc (arg : FArg) (sign0 : Bool) (s : Str) (sign : Bool) (signchar : Nat) (len : Int)
    (pindex : Nat) (sg rest : Str)
    (hsplit : docSignSplit arg.flags sign0 (docBody arg s) = (sg, rest))
    (hsg : sg = if sign then [signchar] else [])
    (hstr : (s.drop pindex).take len.toNat = rest) (hlen : len = rest.length)
    (ha : AltMarked arg sign0 s) :
    formatArgTail arg (if (sign0 && arg.flags.zero) = true then 48 else 32) sign signchar len pindex s =
      docOutput arg sign0 s := by
  have hfill : (if (sign0 && arg.flags.zero) = true then 48 else 32) = 32 ∨
      (if (sign0 && arg.flags.zero) = true then 48 else 32) = 48 := by split <;> simp
  have hz : ((if (sign0 && arg.flags.zero) = true then 48 else 32) ≠ 32) ↔
      (sign0 = true ∧ arg.flags.zero = true) := by
    cases sign0 <;> cases arg.flags.zero <;> simp
  unfold docOutput
  rw [hsplit]
  cases hd : docHasAlt arg
  · rw [tail_closed arg _ sign signchar len pindex s rest hfill (by simp [hd, hstr])
      (by simp [hd, hlen])]
    simp only [hd, Bool.false_eq_true, ite_false, List.length_nil, List.append_nil, Nat.add_zero,
      Nat.zero_add, List.nil_append]
    subst hsg
    by_cases hl : arg.flags.ljust = true
    · simp [hl]
    · by_cases h2 : sign0 = true ∧ arg.flags.zero = true
      · rw [if_neg hl, if_neg hl, if_pos (hz.2 h2), if_pos h2]
        obtain ⟨h3, h4⟩ := h2
        subst h3; simp [h4]
      · rw [if_neg hl, if_neg hl, if_neg (fun h => h2 (hz.1 h)), if_neg h2]
  · obtain ⟨t, ht⟩ := ha hd
    rw [hsplit] at ht
    simp only at ht
    subst ht
    rw [tail_closed arg _ sign signchar len pindex s t hfill (by simp [hd, hstr])
      (by simp [hd, hlen]; omega)]
    simp only [hd, ite_true, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, List.length_cons, List.length_nil]
    subst hsg
    by_cases hl : arg.flags.ljust = true
    · simp [hl]
    · by_cases h2 : sign0 = true ∧ arg.flags.zero = true
      · rw [if_neg hl, if_neg hl, if_pos (hz.2 h2), if_pos h2]
        obtain ⟨h3, h4⟩ := h2
        subst h3; simp [h4]
      · rw [if_neg hl, if_neg hl, if_neg (fun h => h2 (hz.1 h)), if_neg h2]

theorem docOutput_length (arg : FArg) (sign0 : Bool) (s : Str) (sg rest : Str)
    (hsplit : docSignSplit arg.flags sign0 (docBody arg s) = (sg, rest)) :
    ((docOutput arg sign0 s).length : Int) =
      if arg.width < ((sg.length + rest.length : Nat) : Int) then ((sg.length + rest.length : Nat) : Int)
      else arg.width := by
  unfold docOutput
  rw [hsplit]
  cases docHasAlt arg <;> dsimp only <;> split <;> (try split) <;>
    simp only [List.length_append, List.length_replicate, List.length_take, List.length_drop,
      List.length_nil, ite_true, Bool.false_eq_true, ite_false] <;> split <;> omega

/-- The slow path: once the sign the C code finds is the documented one, it writes `docOutput` and
asks the writer for its length. -/
theorem slow_case (arg : FArg) (sign0 : Bool) (s : Str) (sign : Bool) (signchar : Nat) (len : Int)
    (pindex : Nat) (sg rest : Str)
    (hsplit : docSignSplit arg.flags sign0 (docBody arg s) = (sg, rest))
    (hsg : sg = if sign then [signchar] else [])
    (hstr : (s.drop pindex).take len.toNat = rest) (hlen : len = rest.length)
    (ha : AltMarked arg sign0 s)
    (hT : formatArgOutput arg sign0 s =
      formatArgTail arg (if (sign0 && arg.flags.zero) = true then 48 else 32) sign signchar len pindex s)
    (hN : outputNeed arg sign0 s =
      (if sign && len == (if arg.width < len then len else arg.width) then
        (if arg.width < len then len else arg.width) + 1
       else if arg.width < len then len else arg.width)) :
    formatArgOutput arg sign0 s = docOutput arg sign0 s ∧
      outputNeed arg sign0 s = ((docOutput arg sign0 s).length : Int) := by
  refine ⟨?_, ?_⟩
  · rw [hT]; exact tail_doc arg sign0 s sign signchar len pindex sg rest hsplit hsg hstr hlen ha
  · rw [hN, docOutput_length arg sign0 s sg rest hsplit]
    subst hsg hlen
    cases sign <;> simp only [List.length_singleton, List.length_nil, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.zero_add] <;> push_cast <;>
      split <;> split <;> (try split) <;> omega

theorem docOutput_nopad (arg : FArg) (sign0 : Bool) (s : Str) (sg rest : Str)
    (hsplit : docSignSplit arg.flags sign0 (docBody arg s) = (sg, rest))
    (hw : arg.width ≤ ((sg.length + rest.length : Nat) : Int)) :
    docOutput arg sign0 s = sg ++ rest := by
  unfold docOutput
  rw [hsplit]
  cases docHasAlt arg <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have h0 : (arg.width - ((sg.length + ([] : Str).length + rest.length : Nat) : Int)).toNat = 0 := by
      simp only [List.length_nil]; omega
    rw [h0]; split <;> (try split) <;> simp
  · have h0 : (arg.width - ((sg.length + (rest.take 2).length + (rest.drop 2).length : Nat) : Int)).toNat = 0 := by
      simp only [List.length_take, List.length_drop]; omega
    rw [h0]; split <;> (try split) <;> simp

theorem docSignSplit_true (fl : FFlags) (b : Str) :
    docSignSplit fl true b =
      if b.headD 0 = 45 ∨ b.headD 0 = 43 then ([b.headD 0], b.tail)
      else (if fl.sign then [43] else if fl.blank then [32] else [], b) := by
  unfold docSignSplit
  cases b with
  | nil => simp
  | cons c t => simp

theorem output_text (arg : FArg) (sign0 : Bool) (s : Str) (hw : -1 ≤ arg.width) (hp : -1 ≤ arg.prec)
    (hs : sign0 = true → ¬(arg.ch = 115 ∨ arg.ch = 114 ∨ arg.ch = 97))
    (ha : AltMarked arg sign0 s) :
    formatArgOutput arg sign0 s = docOutput arg sign0 s ∧
      outputNeed arg sign0 s = ((docOutput arg sign0 s).length : Int) := by
  by_cases hf : (arg.width = -1 ∨ arg.width ≤ (s.length : Int)) ∧ (arg.prec = -1 ∨ arg.prec ≥ (s.length : Int)) ∧
      arg.flags.sign = false ∧ arg.flags.blank = false
  · obtain ⟨hf1, hf2, hf3, hf4⟩ := hf
    have hT : formatArgOutput arg sign0 s = s := by
      unfold formatArgOutput
      rw [if_pos (by simp [hf3, hf4]; omega)]
    have hN : outputNeed arg sign0 s = s.length := by
      unfold outputNeed
      rw [if_pos (by simp [hf3, hf4]; omega)]
    have hb : docBody arg s = s := by
      unfold docBody; split
      · apply List.take_of_length_le; omega
      · rfl
    rcases hsp : docSignSplit arg.flags sign0 (docBody arg s) with ⟨sg, rest⟩
    have hcat : sg ++ rest = s := by
      rw [hb] at hsp
      cases sign0
      · simp [docSignSplit] at hsp; obtain ⟨rfl, rfl⟩ := hsp; rfl
      · rw [docSignSplit_true] at hsp
        split at hsp
        · simp only [Prod.mk.injEq] at hsp; obtain ⟨rfl, rfl⟩ := hsp
          cases s with
          | nil => simp_all
          | cons c t => rfl
        · simp only [hf3, hf4, Prod.mk.injEq] at hsp; obtain ⟨rfl, rfl⟩ := hsp; rfl
    have hlen : sg.length + rest.length = s.length := by rw [← hcat, List.length_append]
    have hD : docOutput arg sign0 s = s := by
      rw [docOutput_nopad arg sign0 s sg rest hsp (by omega), hcat]
    rw [hT, hN, hD]
    exact ⟨rfl, rfl⟩
  · have hT0 : formatArgOutput arg sign0 s =
        (let len : Int := if (arg.ch == 115 || arg.ch == 114 || arg.ch == 97) = true ∧ arg.prec ≥ 0 ∧
            (s.length : Int) > arg.prec then arg.prec else s.length
         let c0 := s.headD 0
         let (sign, signchar, len, pindex) : Bool × Nat × Int × Nat :=
           if sign0 then
             if c0 == 45 || c0 == 43 then (true, c0, len - 1, 1)
             else if arg.flags.sign then (true, 43, len, 0)
             else if arg.flags.blank then (true, 32, len, 0)
             else (false, 0, len, 0)
           else (false, 0, len, 0)
         formatArgTail arg (if (sign0 && arg.flags.zero) = true then 48 else 32) sign signchar len pindex s) := by
      unfold formatArgOutput
      rw [if_neg (by intro h; apply hf; simp at h; omega)]
    have hN0 : outputNeed arg sign0 s =
        (let len : Int := if (arg.ch == 115 || arg.ch == 114 || arg.ch == 97) = true ∧ arg.prec ≥ 0 ∧
            (s.length : Int) > arg.prec then arg.prec else s.length
         let c0 := s.headD 0
         let (sign, len) : Bool × Int :=
           if sign0 then
             if c0 == 45 || c0 == 43 then (true, len - 1)
             else if arg.flags.sign then (true, len)
             else if arg.flags.blank then (true, len)
             else (false, len)
           else (false, len)
         let width : Int := if arg.width < len then len else arg.width
         if sign && len == width then width + 1 else width) := by
      unfold outputNeed
      rw [if_neg (by intro h; apply hf; simp at h; omega)]
    by_cases hcut : (arg.ch = 115 ∨ arg.ch = 114 ∨ arg.ch = 97) ∧ 0 ≤ arg.prec ∧ arg.prec < (s.length : Int)
    · have hs0 : sign0 = false := by
        cases sign0
        · rfl
        · exact absurd hcut.1 (hs rfl)
      subst hs0
      have hc : ((arg.ch == 115 || arg.ch == 114 || arg.ch == 97) = true ∧ arg.prec ≥ 0 ∧
          (s.length : Int) > arg.prec) := by simp; omega
      have hb : docBody arg s = s.take arg.prec.toNat := by
        unfold docBody; rw [if_pos ⟨hcut.1, hcut.2.1⟩]
      refine slow_case arg false s false 0 arg.prec 0 [] (s.take arg.prec.toNat)
        (by rw [hb]; rfl) rfl (by simp) (by simp [List.length_take]; omega) ha ?_ ?_
      · rw [hT0]; simp only [hc, ↓reduceIte]; try rfl
      · rw [hN0]; simp only [hc, ↓reduceIte]; try rfl
    · have hc : ¬((arg.ch == 115 || arg.ch == 114 || arg.ch == 97) = true ∧ arg.prec ≥ 0 ∧
          (s.length : Int) > arg.prec) := by simp; omega
      have hb : docBody arg s = s := by
        unfold docBody; split
        · apply List.take_of_length_le; omega
        · rfl
      cases sign0
      · refine slow_case arg false s false 0 s.length 0 [] s
          (by rw [hb]; rfl) rfl (by simp) rfl ha ?_ ?_
        · rw [hT0]; simp only [hc, ↓reduceIte]; try rfl
        · rw [hN0]; simp only [hc, ↓reduceIte]; try rfl
      · have hsp := docSignSplit_true arg.flags s
        by_cases hpm : s.headD 0 = 45 ∨ s.headD 0 = 43
        · rw [if_pos hpm] at hsp
          have hne : s ≠ [] := by intro h; subst h; simp at hpm
          refine slow_case arg true s true (s.headD 0) (s.length - 1) 1 [s.headD 0] s.tail
            (by rw [hb]; exact hsp) rfl ?_ ?_ ha ?_ ?_
          · cases s with
            | nil => exact absurd rfl hne
            | cons c t => simp
          · cases s with
            | nil => exact absurd rfl hne
            | cons c t => simp
          · have hb2 : (s.headD 0 == 45 || s.headD 0 == 43) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq]; exact hpm
            rw [hT0]; simp only [hc, hb2, ↓reduceIte]; try rfl
          · have hb2 : (s.headD 0 == 45 || s.headD 0 == 43) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq]; exact hpm
            rw [hN0]; simp only [hc, hb2, ↓reduceIte]; try rfl
        · rw [if_neg hpm] at hsp
          have hb2 : (s.headD 0 == 45 || s.headD 0 == 43) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
          cases hsg : arg.flags.sign
          · cases hbl : arg.flags.blank
            · refine slow_case arg true s false 0 s.length 0 [] s
                (by rw [hb, hsp, hsg, hbl]; rfl) rfl (by simp) rfl ha ?_ ?_
              · rw [hT0]; simp only [hc, hb2, hsg, hbl, ↓reduceIte, Bool.false_eq_true]; try rfl
              · rw [hN0]; simp only [hc, hb2, hsg, hbl, ↓reduceIte, Bool.false_eq_true]; try rfl
            · refine slow_case arg true s true 32 s.length 0 [32] s
                (by rw [hb, hsp, hsg, hbl]; rfl) rfl (by simp) rfl ha ?_ ?_
              · rw [hT0]; simp only [hc, hb2, hsg, hbl, ↓reduceIte, Bool.false_eq_true]; try rfl
              · rw [hN0]; simp only [hc, hb2, hsg, hbl, ↓reduceIte, Bool.false_eq_true]; try rfl
          · refine slow_case arg true s true 43 s.length 0 [43] s
              (by rw [hb, hsp, hsg]; rfl) rfl (by simp) rfl ha ?_ ?_
            · rw [hT0]; simp only [hc, hb2, hsg, ↓reduceIte, Bool.false_eq_true]; try rfl
            · rw [hN0]; simp only [hc, hb2, hsg, ↓reduceIte, Bool.false_eq_true]; try rfl

theorem percentOutputSpec_proven : PercentOutputSpec := by
  intro pos arg sign0 s hw hp hs ha
  obtain ⟨h1, h2⟩ := output_text arg sign0 s hw hp hs ha
  unfold formatArgOutputW
  rw [h1, h2]

end PyLean.UnicodeObj
