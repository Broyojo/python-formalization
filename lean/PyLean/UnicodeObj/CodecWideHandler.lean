import PyLean.UnicodeObj.CodecWideEnc

/-!
What `_PyUnicode_EncodeUTF16` (Objects/unicodeobject.c:6331-6494) and `_PyUnicode_EncodeUTF32`
(:6005-6156) do when the error handler does not raise: the handler call at the first surrogate
(:6427-6431, :6089-6093), the refusal of a `bytes` replacement that is not whole code units
(`repsize & 1`, :6436-6443; `repsize & 3`, :6099-6105) and of a `str` replacement that is not
ASCII (:6448-6453, :6110-6115), the replacement written (:6467-6476, :6128-6137), and resuming at
the position the handler returned (:6455-6456, :6116-6117).

Two forms. `*OneCall`: any handler, the standard ones and a user function, at the first surrogate;
the result when the rest from the returned position has no surrogate. `*Std`: a standard handler
that answers each surrogate on its own, over the whole string; with instances for `ignore`,
`replace`, `surrogatepass` and `surrogateescape`.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- The checks on a replacement: `bytes` of whole units, or an ASCII `str`. -/
def repOk (unit : Nat) : EncRep → Bool
  | .bytes b => b.length % unit == 0
  | .str r => r.all (· < 128)

/-- `moreunits` before `pos - newpos`: units of a `bytes` replacement, characters of a `str`. -/
def repUnits (unit : Nat) : EncRep → Nat
  | .bytes b => b.length / unit
  | .str r => r.length

/-- The bytes a replacement adds: `bytes` as they are (`memcpy`), a `str` encoded. -/
def repBytes (cb : Nat → List Nat) : EncRep → Bytes
  | .bytes b => b
  | .str r => r.flatMap cb

theorem encStep_le {H : EH} {nameOf : Nat → Option Str} {enc : String} {code : EncCode}
    {input : Str} {hist hist' : List EncView} {pos newpos : Nat} {rep : EncRep}
    (hp : pos < input.length)
    (hh : encHandlerStep H nameOf enc code "surrogates not allowed" input hist pos (pos + 1) =
      .ok (hist', rep, newpos)) : newpos ≤ input.length := by
  cases H with
  | std h => exact (std_handler_fits (fun _ => []) 1 h nameOf enc code input hist pos hist' rep newpos hp hh).1
  | custom cb => exact (custom_handler_bound hh).1
  | missing n => simp [encHandlerStep] at hh

/-- The buffer arithmetic of one handler call that moves forward. -/
theorem oneCall_arith (unit nsize bomL npre npost nD R p newpos : Nat)
    (hb : bomL + (npre + unit + npost) ≤ unit * nsize) (hD : unit * (newpos - p - 1) + nD ≤ npost)
    (hnp : p + 1 ≤ newpos) :
    bomL + npre + unit * R + nD ≤ unit * nsize + unit * ((R : Int) + p - newpos).toNat := by
  by_cases h : newpos - p ≤ R
  · have ht : ((R : Int) + p - newpos).toNat = R - (newpos - p) := by omega
    have hum : unit * R = unit * (R - (newpos - p)) + unit * (newpos - p - 1) + unit := by
      rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
    rw [ht]; omega
  · have ht : ((R : Int) + p - newpos).toNat = 0 := by omega
    have hle : unit * R ≤ unit * (newpos - p - 1) + unit := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    rw [ht]; omega

theorem repBytes_len (cb : Nat → List Nat) (unit : Nat) (hasc : ∀ c, c < 128 → (cb c).length = unit)
    (rep : EncRep) (h : repOk unit rep = true) :
    (repBytes cb rep).length = unit * repUnits unit rep := by
  cases rep with
  | bytes b =>
    simp only [repOk, beq_iff_eq] at h
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
  | str r =>
    simp only [repOk, List.all_eq_true, decide_eq_true_eq] at h
    have := need_units cb unit r (fun x hx => hasc x (h x hx))
    simpa [need, repBytes, repUnits] using this

/-- The step at a surrogate, as the loop writes it: `next more b` with the replacement. -/
theorem loop_at_sur (cb : Nat → List Nat) (unit : Nat) (H : EH) (nameOf : Nat → Option Str)
    (enc : String) (code : EncCode) (input : Str) (fuel : Nat) (hist : List EncView) (pos : Nat)
    (c : Nat) (cs : List Nat) (w : WBuf) (hc : isSurrogate c = true)
    (hist' : List EncView) (rep : EncRep) (newpos : Nat)
    (hh : encHandlerStep H nameOf enc code "surrogates not allowed" input hist pos (pos + 1) =
      .ok (hist', rep, newpos)) :
    wideBufLoop cb unit H nameOf enc code input (fuel + 1) hist pos (c :: cs) w =
      if repOk unit rep then
        wideBufLoop cb unit H nameOf enc code input fuel hist' newpos (input.drop newpos)
          ((w.grow unit ((repUnits unit rep : Int) + pos - newpos)).put (repBytes cb rep))
      else (w, .error (encodeError enc input pos (pos + 1) "surrogates not allowed")) := by
  simp only [wideBufLoop, hc, Bool.not_true, Bool.false_eq_true, if_false, hh]
  cases rep with
  | bytes b =>
    simp only [repOk, repBytes, repUnits]
    by_cases hm : b.length % unit = 0
    · simp [hm]
    · simp [hm]
  | str r =>
    simp only [repOk, repBytes, repUnits]
    by_cases hm : r.all (· < 128) = true
    · simp [hm]
    · simp [hm]

/-! ## One handler call, any handler -/

theorem drop_after (pre post : List Nat) (c newpos : Nat) (hnp : pre.length + 1 ≤ newpos) :
    (pre ++ c :: post).drop newpos = post.drop (newpos - pre.length - 1) := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
  obtain ⟨k, hk⟩ : ∃ k, newpos - pre.length = k + 1 := ⟨newpos - pre.length - 1, by omega⟩
  rw [hk]
  simp only [List.drop_succ_cons]
  simp

theorem newpos_after (pre post : List Nat) (c newpos : Nat) (hc : isSurrogate c = true)
    (hD : ∀ x ∈ (pre ++ c :: post).drop newpos, isSurrogate x = false) : pre.length + 1 ≤ newpos := by
  by_cases h : pre.length + 1 ≤ newpos
  · exact h
  · exfalso
    have hm : c ∈ (pre ++ c :: post).drop newpos := by
      rw [List.drop_append, show newpos - pre.length = 0 by omega]
      simp
    rw [hD c hm] at hc
    exact Bool.false_ne_true hc

/-- The body with any handler, at the first surrogate. -/
theorem body_oneCall (cb : Nat → List Nat) (unit : Nat) (H : EH) (nameOf : Nat → Option Str)
    (enc : String) (code : EncCode) (s : Str) (fuel nsize : Nat) (bom : Bytes)
    (hc : ∀ c, unit ≤ (cb c).length) (hsur : ∀ c, isSurrogate c = true → (cb c).length = unit)
    (hasc : ∀ c, c < 128 → (cb c).length = unit)
    (pre post : Str) (c : Nat) (he : s = pre ++ c :: post) (hp : ∀ x ∈ pre, isSurrogate x = false)
    (hcs : isSurrogate c = true) (hf : s.length < fuel)
    (hb : bom.length + need cb s ≤ unit * nsize) :
    match encHandlerStep H nameOf enc code "surrogates not allowed" s [] pre.length (pre.length + 1) with
    | .error e => (wideEncBody cb unit H nameOf enc code s fuel nsize bom false).2 = .error e
    | .ok (_, rep, newpos) =>
      (repOk unit rep = false → (wideEncBody cb unit H nameOf enc code s fuel nsize bom false).2 =
        .error (encodeError enc s pre.length (pre.length + 1) "surrogates not allowed")) ∧
      (repOk unit rep = true → (∀ x ∈ s.drop newpos, isSurrogate x = false) →
        (wideEncBody cb unit H nameOf enc code s fuel nsize bom false).2 =
          .ok (bom ++ pre.flatMap cb ++ repBytes cb rep ++ (s.drop newpos).flatMap cb)) := by
  have hl : pre.length < fuel := by rw [he] at hf; simp at hf; omega
  have hne : s.length ≠ 0 := by rw [he]; simp
  have hplt : pre.length < s.length := by rw [he]; simp
  have e := wideBufLoop_clean cb unit H nameOf enc code s pre (c :: post) fuel [] 0
    (({ out := [], size := unit * nsize } : WBuf).put bom) hp hl
  rw [← he] at e
  obtain ⟨k, hk⟩ : ∃ k, fuel - pre.length = k + 1 := ⟨fuel - pre.length - 1, by omega⟩
  rw [hk, Nat.zero_add] at e
  generalize hw1 : putAll cb (({ out := [], size := unit * nsize } : WBuf).put bom) pre = w1 at e
  obtain ⟨hw1o, hw1s⟩ := putAll_out cb pre (({ out := [], size := unit * nsize } : WBuf).put bom)
  rw [hw1] at hw1o hw1s
  simp only [WBuf.put, List.nil_append] at hw1o hw1s
  have hbody : (wideEncBody cb unit H nameOf enc code s fuel nsize bom false) =
      (let r := wideBufLoop cb unit H nameOf enc code s fuel [] 0 s
          (({ out := [], size := unit * nsize } : WBuf).put bom)
       (r.1, wideFinish r.1 r.2)) := by
    unfold wideEncBody
    simp only [Bool.false_eq_true, if_false, if_neg hne]
  rw [hbody, e]
  dsimp only
  cases hh : encHandlerStep H nameOf enc code "surrogates not allowed" s [] pre.length (pre.length + 1) with
  | error x =>
    simp only [wideBufLoop, hcs, Bool.not_true, Bool.false_eq_true, if_false, hh, wideFinish]
  | ok v =>
    obtain ⟨hist', rep, newpos⟩ := v
    dsimp only
    rw [loop_at_sur cb unit H nameOf enc code s k [] pre.length c post w1 hcs hist' rep newpos hh]
    refine ⟨fun hbad => by simp [hbad, wideFinish], fun hok hD => ?_⟩
    rw [if_pos hok]
    have hnp := newpos_after pre post c newpos hcs (he ▸ hD)
    have hnl : newpos ≤ s.length := encStep_le hplt hh
    have hdrop : s.drop newpos = post.drop (newpos - pre.length - 1) := by rw [he]; exact drop_after _ _ _ _ hnp
    have hDl : (s.drop newpos).length < k := by simp; omega
    generalize hR : repUnits unit rep = R
    have hrl := repBytes_len cb unit hasc rep hok
    rw [hR] at hrl
    generalize hw2 : (w1.grow unit ((R : Int) + pre.length - newpos)).put (repBytes cb rep) = w2
    have e2 := wideBufLoop_clean cb unit H nameOf enc code s (s.drop newpos) [] k hist' newpos w2 hD hDl
    rw [List.append_nil] at e2
    rw [e2]
    obtain ⟨j, hj⟩ : ∃ j, k - (s.drop newpos).length = j + 1 := ⟨k - (s.drop newpos).length - 1, by omega⟩
    rw [hj]
    simp only [wideBufLoop, wideFinish]
    obtain ⟨h3o, h3s⟩ := putAll_out cb (s.drop newpos) w2
    have hw2o : w2.out = w1.out ++ repBytes cb rep := by rw [← hw2]; simp [WBuf.put, grow_out]
    have hw2s : w2.size = w1.size + unit * ((R : Int) + pre.length - newpos).toNat := by
      rw [← hw2]; simp [WBuf.put, grow_size]
    simp only [h3o, h3s, hw2o, hw2s, hw1o, hw1s]
    have hneed : need cb s = need cb pre + unit + need cb post := by
      rw [he, need_append, need_cons, hsur c hcs]; omega
    have hdg := need_drop_ge cb unit hc post (newpos - pre.length - 1)
      (by have := congrArg List.length he; simp at this; omega)
    rw [← hdrop] at hdg
    have ar := oneCall_arith unit nsize bom.length (need cb pre) (need cb post) (need cb (s.drop newpos))
      R pre.length newpos (by omega) hdg hnp
    simp only [need] at ar
    rw [if_pos (by simp only [List.length_append, hrl]; omega)]

/-! ## A standard handler at every surrogate -/

/-- A standard handler that answers each surrogate on its own: called at `p` on a surrogate `c`,
it returns a replacement that passes the checks, whose bytes are `g c`, and resumes at `p + 1`. -/
def PerChar (h : ErrHandler) (nameOf : Nat → Option Str) (enc : String) (code : EncCode)
    (unit : Nat) (cb : Nat → List Nat) (g : Nat → Bytes) : Prop :=
  ∀ (inp : Str) (p c : Nat) (t : List Nat), inp.drop p = c :: t → isSurrogate c = true →
    ∃ rep, encodeHandlerCall h nameOf enc code inp p (p + 1) "surrogates not allowed" = .ok (rep, p + 1) ∧
      repOk unit rep = true ∧ repBytes cb rep = g c

theorem loop_std (cb : Nat → List Nat) (unit : Nat) (h : ErrHandler) (nameOf : Nat → Option Str)
    (enc : String) (code : EncCode) (input : Str) (g : Nat → Bytes)
    (hsur : ∀ c, isSurrogate c = true → (cb c).length = unit)
    (hasc : ∀ c, c < 128 → (cb c).length = unit)
    (hg : PerChar h nameOf enc code unit cb g) :
    ∀ (rest : List Nat) (fuel pos : Nat) (w : WBuf), input.drop pos = rest → rest.length < fuel →
      w.out.length + need cb rest ≤ w.size →
      (wideBufLoop cb unit (.std h) nameOf enc code input fuel [] pos rest w).2 = .ok () ∧
      (wideBufLoop cb unit (.std h) nameOf enc code input fuel [] pos rest w).1.out =
        w.out ++ rest.flatMap (fun c => if isSurrogate c then g c else cb c) ∧
      (wideBufLoop cb unit (.std h) nameOf enc code input fuel [] pos rest w).1.out.length ≤
        (wideBufLoop cb unit (.std h) nameOf enc code input fuel [] pos rest w).1.size := by
  intro rest
  induction rest with
  | nil =>
    intro fuel pos w _ hf hl
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [wideBufLoop, List.flatMap_nil, List.append_nil, true_and]
    simp [need] at hl; omega
  | cons c cs ih =>
    intro fuel pos w hd hf hl
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hcs : input.drop (pos + 1) = cs := by
      rw [← List.drop_drop, hd]; rfl
    have hk : cs.length < k := by simp at hf; omega
    rw [need_cons] at hl
    by_cases hs : isSurrogate c = true
    · obtain ⟨rep, hcall, hok, hbytes⟩ := hg input pos c cs hd hs
      have hh : encHandlerStep (.std h) nameOf enc code "surrogates not allowed" input [] pos (pos + 1) =
          .ok ([], rep, pos + 1) := by simp [encHandlerStep, hcall]
      rw [loop_at_sur cb unit (.std h) nameOf enc code input k [] pos c cs w hs [] rep (pos + 1) hh,
        if_pos hok, hcs]
      generalize hR : repUnits unit rep = R
      have hrl := repBytes_len cb unit hasc rep hok
      rw [hR] at hrl
      have hgs := grow_size w unit ((R : Int) + pos - ((pos + 1 : Nat) : Int))
      have hgo := grow_out w unit ((R : Int) + pos - ((pos + 1 : Nat) : Int))
      have hu : unit * R ≤ unit + unit * ((R : Int) + pos - ((pos + 1 : Nat) : Int)).toNat := by
        have : ((R : Int) + pos - ((pos + 1 : Nat) : Int)).toNat = R - 1 := by omega
        rw [this]
        have h2 : unit * R ≤ unit * (R - 1 + 1) := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at h2; omega
      have hcl := hsur c hs
      obtain ⟨i1, i2, i3⟩ := ih k (pos + 1)
        ((w.grow unit ((R : Int) + pos - ((pos + 1 : Nat) : Int))).put (repBytes cb rep)) hcs hk (by
        simp only [WBuf.put, List.length_append, hgo, hgs, hrl]; omega)
      refine ⟨i1, ?_, i3⟩
      rw [i2]
      simp only [WBuf.put, hgo]; simp [hbytes, hs, List.flatMap_cons]
    · have hs' : isSurrogate c = false := by simpa using hs
      simp only [wideBufLoop, hs', Bool.not_false, if_true]
      obtain ⟨i1, i2, i3⟩ := ih k (pos + 1) (w.put (cb c)) hcs hk
        (by simp only [WBuf.put, List.length_append]; omega)
      refine ⟨i1, ?_, i3⟩
      rw [i2]
      simp [WBuf.put, hs', List.flatMap_cons]

theorem body_std (cb : Nat → List Nat) (unit : Nat) (h : ErrHandler) (nameOf : Nat → Option Str)
    (enc : String) (code : EncCode) (s : Str) (fuel nsize : Nat) (bom : Bytes) (oneByte : Bool)
    (g : Nat → Bytes)
    (hsur : ∀ c, isSurrogate c = true → (cb c).length = unit)
    (hasc : ∀ c, c < 128 → (cb c).length = unit)
    (hg : PerChar h nameOf enc code unit cb g)
    (hob : oneByte = true → ∀ c ∈ s, isSurrogate c = false) (hf : s.length < fuel)
    (hb : bom.length + need cb s ≤ unit * nsize) :
    (wideEncBody cb unit (.std h) nameOf enc code s fuel nsize bom oneByte).2 =
      .ok (bom ++ s.flatMap (fun c => if isSurrogate c then g c else cb c)) := by
  unfold wideEncBody
  dsimp only
  by_cases h1 : oneByte = true
  · rw [if_pos h1]
    have := hob h1
    simp only [WBuf.put, List.nil_append]
    congr 2
    exact flatMap_congr' (fun c hc => by simp [this c hc])
  · rw [if_neg h1]
    by_cases h0 : s.length = 0
    · rw [if_pos h0]
      have : s = [] := List.eq_nil_of_length_eq_zero h0
      subst this
      simp only [need, List.flatMap_nil, List.length_nil, Nat.add_zero] at hb
      simp [wideFinish, WBuf.put, hb]
    · rw [if_neg h0]
      obtain ⟨i1, i2, i3⟩ := loop_std cb unit h nameOf enc code s g hsur hasc hg s fuel 0
        (({ out := [], size := unit * nsize } : WBuf).put bom) rfl hf
        (by simp only [WBuf.put, List.nil_append]; omega)
      revert i1 i2 i3
      generalize wideBufLoop cb unit (.std h) nameOf enc code s fuel [] 0 s _ = q
      obtain ⟨w, r⟩ := q
      intro i1 i2 i3
      simp only at i1 i2 i3 ⊢
      rw [i1]
      simp only [wideFinish, i2, WBuf.put, List.nil_append] at i3 ⊢
      rw [if_pos i3]

/-! ## UTF-16 -/

/-- The encoding name and BOM `_PyUnicode_EncodeUTF16` uses, :6396-6408 and :6386-6390. -/
def utf16Name (bo : Int) : String := if bo < 0 then "utf-16-le" else if bo > 0 then "utf-16-be" else "utf-16"
def utf16Bom (bo : Int) : Bytes := if bo = 0 then specUtf16 (decide (bo ≤ 0)) 0xFEFF else []
def utf16TooBig (s : Str) (bo : Int) : Bool :=
  decide ((s.length : Int) > ssizeMax / 2 - (utf16Pairs s : Int) - ((if bo = 0 then 1 else 0 : Nat) : Int))

theorem utf16_flat_spec (le : Bool) (l : List Nat) (hv : ∀ c ∈ l, c ≤ maxUnicode) :
    l.flatMap (utf16Char le) = l.flatMap (specUtf16 le) :=
  flatMap_congr' (fun c hc => utf16Char_spec le c (hv c hc))

theorem repBytes16 (le : Bool) (rep : EncRep) (h : repOk 2 rep = true) :
    repBytes (utf16Char le) rep = repBytes (specUtf16 le) rep := by
  cases rep with
  | bytes b => rfl
  | str r =>
    simp only [repOk, List.all_eq_true, decide_eq_true_eq] at h
    exact utf16_flat_spec le r (fun c hc => by have := h c hc; simp only [maxUnicode]; omega)

theorem utf16_hb (s : Str) (bo : Int) :
    (if bo = 0 then unitBytes (decide (bo ≤ 0)) 0xFEFF else []).length + need (utf16Char (decide (bo ≤ 0))) s ≤
      2 * (s.length + (if canonicalKind s = .ucs4 then utf16Pairs s else 0) + (if bo = 0 then 1 else 0)) := by
  have hpairs : (if canonicalKind s = .ucs4 then utf16Pairs s else 0) = utf16Pairs s := by
    split
    · rfl
    · rename_i hk; exact (pairs_zero_of_kind hk).symm
  rw [hpairs]
  simp only [need, flat_utf16_len]
  by_cases h0 : bo = 0 <;> simp only [h0, if_true, if_false] <;> cases decide (bo ≤ 0) <;> simp [unitBytes] <;> omega

theorem utf16_bom_spec (bo : Int) :
    (if bo = 0 then unitBytes (decide (bo ≤ 0)) 0xFEFF else []) = utf16Bom bo := by
  unfold utf16Bom
  split
  · rw [← utf16Char_spec _ _ (by omega)]; simp [utf16Char]
  · rfl

theorem utf16_c2 (le : Bool) : ∀ c, 2 ≤ (utf16Char le c).length := by
  intro c; rw [utf16Char_len]; split <;> omega

theorem utf16_sur2 (le : Bool) : ∀ c, isSurrogate c = true → (utf16Char le c).length = 2 := by
  intro c hc
  simp only [isSurrogate, Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [utf16Char_len, if_pos (by omega)]

theorem utf16_asc2 (le : Bool) : ∀ c, c < 128 → (utf16Char le c).length = 2 := by
  intro c hc; rw [utf16Char_len, if_pos (by omega)]

/-- `_PyUnicode_EncodeUTF16` with any handler, at the first surrogate: the handler's exception
propagates; a replacement that is odd-length `bytes` or a non-ASCII `str` is refused with
`UnicodeEncodeError` for that surrogate; otherwise the replacement is written and encoding resumes
at the returned position, which gives the BOM, the UTF-16 of the characters before the surrogate,
the replacement (bytes as given, a `str` in UTF-16) and the UTF-16 of the rest from the returned
position, when that rest has no surrogate. -/
def Utf16EncodeOneCall : Prop :=
  ∀ (s : Str) (bo : Int) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) (pre post : Str) (c : Nat),
    Str.Valid s → s.length < fuel → s = pre ++ c :: post → (∀ x ∈ pre, isSurrogate x = false) →
    isSurrogate c = true →
    (utf16TooBig s bo = true → (utf16Encode315 s bo H nameOf fuel).2 = .error wideMemoryError) ∧
    (utf16TooBig s bo = false →
      match encHandlerStep H nameOf (utf16Name bo) (if decide (bo ≤ 0) then .utf16le else .utf16be)
          "surrogates not allowed" s [] pre.length (pre.length + 1) with
      | .error e => (utf16Encode315 s bo H nameOf fuel).2 = .error e
      | .ok (_, rep, newpos) =>
        (repOk 2 rep = false → (utf16Encode315 s bo H nameOf fuel).2 =
          .error (encodeError (utf16Name bo) s pre.length (pre.length + 1) "surrogates not allowed")) ∧
        (repOk 2 rep = true → (∀ x ∈ s.drop newpos, isSurrogate x = false) →
          (utf16Encode315 s bo H nameOf fuel).2 =
            .ok (utf16Bom bo ++ pre.flatMap (specUtf16 (decide (bo ≤ 0))) ++
              repBytes (specUtf16 (decide (bo ≤ 0))) rep ++
              (s.drop newpos).flatMap (specUtf16 (decide (bo ≤ 0))))))

theorem utf16EncodeOneCall_proven : Utf16EncodeOneCall := by
  intro s bo H nameOf fuel pre post c hv hf he hp hc
  have hpairs : (if canonicalKind s = .ucs4 then utf16Pairs s else 0) = utf16Pairs s := by
    split
    · rfl
    · rename_i hk; exact (pairs_zero_of_kind hk).symm
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · unfold utf16Encode315 sizeGuard
    dsimp only
    rw [hpairs]
    unfold utf16TooBig at hb
    simp only [hb, if_true]
  · have hbody : (utf16Encode315 s bo H nameOf fuel).2 =
        (wideEncBody (utf16Char (decide (bo ≤ 0))) 2 H nameOf (utf16Name bo)
          (if decide (bo ≤ 0) then .utf16le else .utf16be) s fuel
          (s.length + (if canonicalKind s = .ucs4 then utf16Pairs s else 0) + (if bo = 0 then 1 else 0))
          (if bo = 0 then unitBytes (decide (bo ≤ 0)) 0xFEFF else []) false).2 := by
      unfold utf16Encode315 sizeGuard
      dsimp only
      unfold utf16TooBig at hb
      rw [hpairs]
      simp only [hb, Bool.false_eq_true, if_false]
      rw [oneByte_false he hc]
      rfl
    rw [hbody]
    have key := body_oneCall (utf16Char (decide (bo ≤ 0))) 2 H nameOf (utf16Name bo)
      (if decide (bo ≤ 0) then .utf16le else .utf16be) s fuel
      (s.length + (if canonicalKind s = .ucs4 then utf16Pairs s else 0) + (if bo = 0 then 1 else 0))
      (if bo = 0 then unitBytes (decide (bo ≤ 0)) 0xFEFF else [])
      (utf16_c2 _) (utf16_sur2 _) (utf16_asc2 _) pre post c he hp hc hf (utf16_hb s bo)
    revert key
    cases encHandlerStep H nameOf (utf16Name bo) (if decide (bo ≤ 0) then .utf16le else .utf16be)
      "surrogates not allowed" s [] pre.length (pre.length + 1) with
    | error e => exact id
    | ok v =>
      obtain ⟨_, rep, newpos⟩ := v
      intro ⟨k1, k2⟩
      refine ⟨k1, fun hok hD => ?_⟩
      rw [k2 hok hD, utf16_bom_spec, repBytes16 _ rep hok,
        utf16_flat_spec _ pre (fun x hx => hv x (by rw [he]; simp [hx])),
        utf16_flat_spec _ (s.drop newpos) (fun x hx => hv x (List.mem_of_mem_drop hx))]

/-- `_PyUnicode_EncodeUTF16` with a standard handler that answers each surrogate on its own
(`PerChar`): the BOM, then each character in UTF-16 and each surrogate replaced by `g c`. -/
def Utf16EncodeStd : Prop :=
  ∀ (s : Str) (bo : Int) (h : ErrHandler) (nameOf : Nat → Option Str) (fuel : Nat) (g : Nat → Bytes),
    Str.Valid s → s.length < fuel →
    PerChar h nameOf (utf16Name bo) (if decide (bo ≤ 0) then .utf16le else .utf16be) 2
      (utf16Char (decide (bo ≤ 0))) g →
    (utf16Encode315 s bo (.std h) nameOf fuel).2 =
      if utf16TooBig s bo then .error wideMemoryError
      else .ok (utf16Bom bo ++ s.flatMap (fun c => if isSurrogate c then g c else specUtf16 (decide (bo ≤ 0)) c))

theorem utf16EncodeStd_proven : Utf16EncodeStd := by
  intro s bo h nameOf fuel g hv hf hg
  have hpairs : (if canonicalKind s = .ucs4 then utf16Pairs s else 0) = utf16Pairs s := by
    split
    · rfl
    · rename_i hk; exact (pairs_zero_of_kind hk).symm
  unfold utf16Encode315 sizeGuard
  dsimp only
  unfold utf16TooBig
  by_cases hb : (s.length : Int) > ssizeMax / 2 - (utf16Pairs s : Int) - ((if bo = 0 then 1 else 0 : Nat) : Int)
  · rw [hpairs]; simp only [hb, decide_true, if_true]
  · rw [hpairs]
    simp only [hb, decide_false, Bool.false_eq_true, if_false]
    have := body_std (utf16Char (decide (bo ≤ 0))) 2 h nameOf (utf16Name bo)
      (if decide (bo ≤ 0) then .utf16le else .utf16be) s fuel
      (s.length + (if canonicalKind s = .ucs4 then utf16Pairs s else 0) + (if bo = 0 then 1 else 0))
      (if bo = 0 then unitBytes (decide (bo ≤ 0)) 0xFEFF else [])
      (canonicalKind s == .ascii || canonicalKind s == .ucs1) g (utf16_sur2 _) (utf16_asc2 _) hg
      (fun h1 c hc => by
        cases hs : isSurrogate c
        · rfl
        · obtain ⟨pre, post, he⟩ := List.append_of_mem hc
          rw [oneByte_false he hs] at h1; exact absurd h1 Bool.false_ne_true)
      hf (utf16_hb s bo)
    rw [hpairs] at this
    unfold utf16Name at this
    rw [this, utf16_bom_spec]
    congr 2
    exact flatMap_congr' (fun c hc => by
      split
      · rfl
      · exact utf16Char_spec _ c (hv c hc))


/-! ## UTF-32 -/

/-- The encoding name and BOM `_PyUnicode_EncodeUTF32` uses, :6057-6067 and :6050-6053. -/
def utf32Name (bo : Int) : String := if bo = -1 then "utf-32-le" else if bo = 1 then "utf-32-be" else "utf-32"
def utf32Bom (bo : Int) : Bytes := if bo = 0 then specUtf32 (decide (bo ≤ 0)) 0xFEFF else []
def utf32TooBig (s : Str) (bo : Int) : Bool :=
  decide ((s.length : Int) > ssizeMax / 4 - ((if bo = 0 then 1 else 0 : Nat) : Int))

theorem utf32_flat_spec (le : Bool) (l : List Nat) : l.flatMap (utf32Char le) = l.flatMap (specUtf32 le) :=
  flatMap_congr' (fun c _ => utf32Char_spec le c)

theorem repBytes32 (le : Bool) (rep : EncRep) :
    repBytes (utf32Char le) rep = repBytes (specUtf32 le) rep := by
  cases rep with
  | bytes b => rfl
  | str r => exact utf32_flat_spec le r

theorem utf32_hb (s : Str) (bo : Int) :
    (if bo = 0 then utf32Char (decide (bo ≤ 0)) 0xFEFF else []).length + need (utf32Char (decide (bo ≤ 0))) s ≤
      4 * (s.length + (if bo = 0 then 1 else 0)) := by
  simp only [need, flat_utf32_len]
  by_cases h0 : bo = 0 <;> simp [h0, utf32Char_len] <;> omega

theorem utf32_bom_spec (bo : Int) :
    (if bo = 0 then utf32Char (decide (bo ≤ 0)) 0xFEFF else []) = utf32Bom bo := by
  unfold utf32Bom
  split
  · rw [utf32Char_spec]
  · rfl

theorem utf32_c4 (le : Bool) : ∀ c, 4 ≤ (utf32Char le c).length := by
  intro c; exact Nat.le_of_eq (utf32Char_len le c).symm
theorem utf32_sur4 (le : Bool) : ∀ c, isSurrogate c = true → (utf32Char le c).length = 4 :=
  fun c _ => utf32Char_len le c
theorem utf32_asc4 (le : Bool) : ∀ c, c < 128 → (utf32Char le c).length = 4 :=
  fun c _ => utf32Char_len le c

/-- `_PyUnicode_EncodeUTF32` with any handler, at the first surrogate; as `Utf16EncodeOneCall`,
with whole units of four bytes. -/
def Utf32EncodeOneCall : Prop :=
  ∀ (s : Str) (bo : Int) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) (pre post : Str) (c : Nat),
    s.length < fuel → s = pre ++ c :: post → (∀ x ∈ pre, isSurrogate x = false) →
    isSurrogate c = true →
    (utf32TooBig s bo = true → (utf32Encode315 s bo H nameOf fuel).2 = .error wideMemoryError) ∧
    (utf32TooBig s bo = false →
      match encHandlerStep H nameOf (utf32Name bo) (if bo = 1 then .utf32be else .utf32le)
          "surrogates not allowed" s [] pre.length (pre.length + 1) with
      | .error e => (utf32Encode315 s bo H nameOf fuel).2 = .error e
      | .ok (_, rep, newpos) =>
        (repOk 4 rep = false → (utf32Encode315 s bo H nameOf fuel).2 =
          .error (encodeError (utf32Name bo) s pre.length (pre.length + 1) "surrogates not allowed")) ∧
        (repOk 4 rep = true → (∀ x ∈ s.drop newpos, isSurrogate x = false) →
          (utf32Encode315 s bo H nameOf fuel).2 =
            .ok (utf32Bom bo ++ pre.flatMap (specUtf32 (decide (bo ≤ 0))) ++
              repBytes (specUtf32 (decide (bo ≤ 0))) rep ++
              (s.drop newpos).flatMap (specUtf32 (decide (bo ≤ 0))))))

theorem utf32EncodeOneCall_proven : Utf32EncodeOneCall := by
  intro s bo H nameOf fuel pre post c hf he hp hc
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · unfold utf32Encode315 sizeGuard
    dsimp only
    unfold utf32TooBig at hb
    simp only [hb, if_true]
  · have hbody : (utf32Encode315 s bo H nameOf fuel).2 =
        (wideEncBody (utf32Char (decide (bo ≤ 0))) 4 H nameOf (utf32Name bo)
          (if bo = 1 then .utf32be else .utf32le) s fuel
          (s.length + (if bo = 0 then 1 else 0))
          (if bo = 0 then utf32Char (decide (bo ≤ 0)) 0xFEFF else []) false).2 := by
      unfold utf32Encode315 sizeGuard
      dsimp only
      unfold utf32TooBig at hb
      simp only [hb, Bool.false_eq_true, if_false]
      rw [oneByte_false he hc]
      rfl
    rw [hbody]
    have key := body_oneCall (utf32Char (decide (bo ≤ 0))) 4 H nameOf (utf32Name bo)
      (if bo = 1 then .utf32be else .utf32le) s fuel
      (s.length + (if bo = 0 then 1 else 0))
      (if bo = 0 then utf32Char (decide (bo ≤ 0)) 0xFEFF else [])
      (utf32_c4 _) (utf32_sur4 _) (utf32_asc4 _) pre post c he hp hc hf (utf32_hb s bo)
    revert key
    cases encHandlerStep H nameOf (utf32Name bo) (if bo = 1 then .utf32be else .utf32le)
      "surrogates not allowed" s [] pre.length (pre.length + 1) with
    | error e => exact id
    | ok v =>
      obtain ⟨_, rep, newpos⟩ := v
      intro ⟨k1, k2⟩
      refine ⟨k1, fun hok hD => ?_⟩
      rw [k2 hok hD, utf32_bom_spec, repBytes32, utf32_flat_spec, utf32_flat_spec]

/-- `_PyUnicode_EncodeUTF32` with a standard handler that answers each surrogate on its own. -/
def Utf32EncodeStd : Prop :=
  ∀ (s : Str) (bo : Int) (h : ErrHandler) (nameOf : Nat → Option Str) (fuel : Nat) (g : Nat → Bytes),
    s.length < fuel →
    PerChar h nameOf (utf32Name bo) (if bo = 1 then .utf32be else .utf32le) 4
      (utf32Char (decide (bo ≤ 0))) g →
    (utf32Encode315 s bo (.std h) nameOf fuel).2 =
      if utf32TooBig s bo then .error wideMemoryError
      else .ok (utf32Bom bo ++ s.flatMap (fun c => if isSurrogate c then g c else specUtf32 (decide (bo ≤ 0)) c))

theorem utf32EncodeStd_proven : Utf32EncodeStd := by
  intro s bo h nameOf fuel g hf hg
  unfold utf32Encode315 sizeGuard
  dsimp only
  unfold utf32TooBig
  by_cases hb : (s.length : Int) > ssizeMax / 4 - ((if bo = 0 then 1 else 0 : Nat) : Int)
  · simp only [hb, decide_true, if_true]
  · simp only [hb, decide_false, Bool.false_eq_true, if_false]
    have := body_std (utf32Char (decide (bo ≤ 0))) 4 h nameOf (utf32Name bo)
      (if bo = 1 then .utf32be else .utf32le) s fuel
      (s.length + (if bo = 0 then 1 else 0))
      (if bo = 0 then utf32Char (decide (bo ≤ 0)) 0xFEFF else [])
      (canonicalKind s == .ascii || canonicalKind s == .ucs1) g (utf32_sur4 _) (utf32_asc4 _) hg
      (fun h1 c hc => by
        cases hs : isSurrogate c
        · rfl
        · obtain ⟨pre, post, he⟩ := List.append_of_mem hc
          rw [oneByte_false he hs] at h1; exact absurd h1 Bool.false_ne_true)
      hf (utf32_hb s bo)
    unfold utf32Name at this
    rw [this, utf32_bom_spec]
    congr 2
    exact flatMap_congr' (fun c _ => by
      split
      · rfl
      · exact utf32Char_spec _ c)

/-! ## The standard handlers -/

theorem perChar_ignore (nameOf : Nat → Option Str) (enc : String) (code : EncCode) (unit : Nat)
    (cb : Nat → List Nat) : PerChar .ignore nameOf enc code unit cb (fun _ => []) := by
  intro inp p c t _ _
  exact ⟨.str [], by simp [encodeHandlerCall], by simp [repOk], by simp [repBytes]⟩

theorem perChar_replace (nameOf : Nat → Option Str) (enc : String) (code : EncCode) (unit : Nat)
    (cb : Nat → List Nat) : PerChar .replace nameOf enc code unit cb (fun _ => cb 63) := by
  intro inp p c t hd _
  exact ⟨.str [63], by simp [encodeHandlerCall, hd], by simp [repOk], by simp [repBytes]⟩

theorem perChar_surrogatepass (nameOf : Nat → Option Str) (enc : String) (code : EncCode) (unit : Nat)
    (cb : Nat → List Nat) (hcode : code ≠ .unknown)
    (hlen : ∀ c, (surrogatePassBytes code c).length % unit = 0) :
    PerChar .surrogatepass nameOf enc code unit cb (surrogatePassBytes code) := by
  intro inp p c t hd hs
  refine ⟨.bytes (surrogatePassBytes code c), ?_, by simp [repOk, hlen], by simp [repBytes]⟩
  have : (code == .unknown) = false := by simpa using hcode
  simp [encodeHandlerCall, hd, hs, this]

/-- The standard handlers with the UTF-16 encoder, for every string and byte order: `ignore` drops
each surrogate, `replace` writes `?` in UTF-16 for it, `surrogatepass` writes the surrogate as one
code unit in the byte order asked for, and `surrogateescape` raises `UnicodeEncodeError` for the
first surrogate (its one-byte replacement is refused by `repsize & 1`, or the handler refuses a
surrogate outside U+DC80..U+DCFF). -/
def Utf16EncodeHandlers : Prop :=
  ∀ (s : Str) (bo : Int) (nameOf : Nat → Option Str) (fuel : Nat), Str.Valid s → s.length < fuel →
    utf16TooBig s bo = false →
    let le := decide (bo ≤ 0)
    let out (g : Nat → Bytes) : Py Bytes :=
      .ok (utf16Bom bo ++ s.flatMap (fun c => if isSurrogate c then g c else specUtf16 le c))
    (utf16Encode315 s bo (.std .ignore) nameOf fuel).2 = out (fun _ => []) ∧
    (utf16Encode315 s bo (.std .replace) nameOf fuel).2 = out (fun _ => specUtf16 le 63) ∧
    (utf16Encode315 s bo (.std .surrogatepass) nameOf fuel).2 = out (specUnitBytes le 2) ∧
    (∀ pre c post, s = pre ++ c :: post → (∀ x ∈ pre, isSurrogate x = false) → isSurrogate c = true →
      (utf16Encode315 s bo (.std .surrogateescape) nameOf fuel).2 =
        .error (encodeError (utf16Name bo) s pre.length (pre.length + 1) "surrogates not allowed"))

theorem utf16EncodeHandlers_proven : Utf16EncodeHandlers := by
  intro s bo nameOf fuel hv hf hb
  dsimp only
  have std := fun h g hg => utf16EncodeStd_proven s bo h nameOf fuel g hv hf hg
  simp only [hb, Bool.false_eq_true, if_false] at std
  refine ⟨std _ _ (perChar_ignore _ _ _ _ _), ?_, ?_, ?_⟩
  · rw [std _ _ (perChar_replace _ _ _ _ _), utf16Char_spec _ _ (by omega)]
  · rw [std _ _ (perChar_surrogatepass _ _ _ _ _ (by cases decide (bo ≤ 0) <;> simp)
      (fun c => by cases decide (bo ≤ 0) <;> simp [surrogatePassBytes]))]
    congr 2
    exact flatMap_congr' (fun c _ => by
      split
      · cases decide (bo ≤ 0) <;> simp [surrogatePassBytes, specUnitBytes, unitLE]
      · rfl)
  · intro pre c post he hp hc
    have := (utf16EncodeOneCall_proven s bo (.std .surrogateescape) nameOf fuel pre post c hv hf he hp hc).2 hb
    have hd : (s.drop pre.length).take (pre.length + 1 - pre.length) = [c] := by
      rw [he]; simp
    by_cases hr : 0xdc80 ≤ c ∧ c ≤ 0xdcff
    · have hstep : encHandlerStep (.std .surrogateescape) nameOf (utf16Name bo)
          (if decide (bo ≤ 0) then .utf16le else .utf16be) "surrogates not allowed" s [] pre.length
          (pre.length + 1) = .ok ([], .bytes [c - 0xdc00], pre.length + 1) := by
        simp only [encHandlerStep, encodeHandlerCall, hd, List.all_cons, List.all_nil, Bool.and_true, List.map_cons, List.map_nil]
        rw [if_pos (by simp [hr.1, hr.2])]
      rw [hstep] at this
      exact this.1 (by simp [repOk])
    · have hstep : encHandlerStep (.std .surrogateescape) nameOf (utf16Name bo)
          (if decide (bo ≤ 0) then .utf16le else .utf16be) "surrogates not allowed" s [] pre.length
          (pre.length + 1) = .error (encodeError (utf16Name bo) s pre.length (pre.length + 1)
            "surrogates not allowed") := by
        have : ¬ ((decide (0xdc80 ≤ c) && decide (c ≤ 0xdcff)) = true) := by simpa using hr
        simp only [encHandlerStep, encodeHandlerCall, hd, List.all_cons, List.all_nil, Bool.and_true]
        rw [if_neg this]
      rw [hstep] at this
      exact this

/-- The same for the UTF-32 encoder: `surrogatepass` writes the surrogate as one four-byte unit, big-endian only for
the byte order 1 (for any other but -1 the handler sees the name utf-32, which is little-endian),
`surrogateescape` raises (`repsize & 3`). -/
def Utf32EncodeHandlers : Prop :=
  ∀ (s : Str) (bo : Int) (nameOf : Nat → Option Str) (fuel : Nat), s.length < fuel →
    utf32TooBig s bo = false →
    let le := decide (bo ≤ 0)
    let out (g : Nat → Bytes) : Py Bytes :=
      .ok (utf32Bom bo ++ s.flatMap (fun c => if isSurrogate c then g c else specUtf32 le c))
    (utf32Encode315 s bo (.std .ignore) nameOf fuel).2 = out (fun _ => []) ∧
    (utf32Encode315 s bo (.std .replace) nameOf fuel).2 = out (fun _ => specUtf32 le 63) ∧
    (utf32Encode315 s bo (.std .surrogatepass) nameOf fuel).2 = out (specUtf32 (decide (bo ≠ 1))) ∧
    (∀ pre c post, s = pre ++ c :: post → (∀ x ∈ pre, isSurrogate x = false) → isSurrogate c = true →
      (utf32Encode315 s bo (.std .surrogateescape) nameOf fuel).2 =
        .error (encodeError (utf32Name bo) s pre.length (pre.length + 1) "surrogates not allowed"))

theorem utf32EncodeHandlers_proven : Utf32EncodeHandlers := by
  intro s bo nameOf fuel hf hb
  dsimp only
  have std := fun h g hg => utf32EncodeStd_proven s bo h nameOf fuel g hf hg
  simp only [hb, Bool.false_eq_true, if_false] at std
  refine ⟨std _ _ (perChar_ignore _ _ _ _ _), ?_, ?_, ?_⟩
  · rw [std _ _ (perChar_replace _ _ _ _ _), utf32Char_spec]
  · rw [std _ _ (perChar_surrogatepass _ _ _ _ _ (by split <;> simp)
      (fun c => by split <;> simp [surrogatePassBytes]))]
    congr 2
    exact flatMap_congr' (fun c _ => by
      split
      · rw [← utf32Char_spec]; by_cases q : bo = 1 <;> simp [q, surrogatePassBytes, utf32Char]
      · rfl)
  · intro pre c post he hp hc
    have := (utf32EncodeOneCall_proven s bo (.std .surrogateescape) nameOf fuel pre post c hf he hp hc).2 hb
    have hd : (s.drop pre.length).take (pre.length + 1 - pre.length) = [c] := by
      rw [he]; simp
    by_cases hr : 0xdc80 ≤ c ∧ c ≤ 0xdcff
    · have hstep : encHandlerStep (.std .surrogateescape) nameOf (utf32Name bo)
          (if bo = 1 then .utf32be else .utf32le) "surrogates not allowed" s [] pre.length
          (pre.length + 1) = .ok ([], .bytes [c - 0xdc00], pre.length + 1) := by
        simp only [encHandlerStep, encodeHandlerCall, hd, List.all_cons, List.all_nil, Bool.and_true, List.map_cons, List.map_nil]
        rw [if_pos (by simp [hr.1, hr.2])]
      rw [hstep] at this
      exact this.1 (by simp [repOk])
    · have hstep : encHandlerStep (.std .surrogateescape) nameOf (utf32Name bo)
          (if bo = 1 then .utf32be else .utf32le) "surrogates not allowed" s [] pre.length
          (pre.length + 1) = .error (encodeError (utf32Name bo) s pre.length (pre.length + 1)
            "surrogates not allowed") := by
        have : ¬ ((decide (0xdc80 ≤ c) && decide (c ≤ 0xdcff)) = true) := by simpa using hr
        simp only [encHandlerStep, encodeHandlerCall, hd, List.all_cons, List.all_nil, Bool.and_true]
        rw [if_neg this]
      rw [hstep] at this
      exact this

end PyLean.UnicodeObj
