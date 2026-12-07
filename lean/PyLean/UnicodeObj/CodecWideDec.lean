import PyLean.UnicodeObj.CodecWideEnc

/-!
What `PyUnicode_DecodeUTF32Stateful` (Objects/unicodeobject.c:5860-6002) and
`PyUnicode_DecodeUTF16Stateful` (:6176-6328) compute, for every byte string, every byte order and
every error handler, against the encoding forms of The Unicode Standard §3.9 (`specUtf32`,
`specUtf16` in CodecWideEnc.lean).

The mirrors are `utf32DecodeX` and `utf16DecodeX` (CodecCallback.lean) over `step32`/`step16`
(CodecWide.lean). Each theorem splits the input after the BOM into the longest prefix that is the
encoding of scalar values and the rest, and says: the decoder writes those characters; if the rest
is empty, or (with `final=False`) only an incomplete character, it stops there and reports that
many bytes consumed; otherwise it calls the error handler once, with `start` at the end of the
prefix, and the `end` and `reason` the rest determines, and goes on from the position the handler
returns. With the strict handler that call raises `UnicodeDecodeError` with those attributes.
-/

namespace PyLean.UnicodeObj

open PyLean

/-! ## Generic: the decoder loop over well-formed input -/

theorem driverX_flat (step : List Nat → DStep) (enc : Nat → List Nat) (H : DH) (e : String)
    (code : EncCode) (atEnd : Option Nat) (input : Bytes) (hist : List DecView) (s : Str)
    (hstep : ∀ c ∈ s, ∀ r, step (enc c ++ r) = .char c (enc c).length) :
    ∀ (fuel pos : Nat) (out rest : List Nat), s.length < fuel →
      decodeDriverX step H e code atEnd fuel input hist pos (s.flatMap enc ++ rest) out =
        decodeDriverX step H e code atEnd (fuel - s.length) input hist
          (pos + (s.flatMap enc).length) rest (out ++ s) := by
  induction s with
  | nil => intro fuel pos out rest _; simp
  | cons c t ih =>
    intro fuel pos out rest hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      simp only [List.flatMap_cons, List.append_assoc]
      simp only [decodeDriverX, hstep c List.mem_cons_self]
      rw [List.drop_left]
      rw [ih (fun x hx => hstep x (List.mem_cons_of_mem _ hx)) fuel _ _ rest (by simp at hf; omega)]
      simp only [List.length_cons, List.length_append, List.append_assoc, List.singleton_append,
        Nat.add_sub_add_right]
      congr 1
      omega

/-! ## UTF-32 -/

/-- Four bytes as one code unit. -/
def val32 (le : Bool) (a b c d : Nat) : Nat :=
  if le then d * 16777216 + c * 65536 + b * 256 + a else a * 16777216 + b * 65536 + c * 256 + d

theorem spec32_val (le : Bool) (a b c d : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256)
    (hd : d < 256) : specUtf32 le (val32 le a b c d) = [a, b, c, d] := by
  cases le <;> simp [specUtf32, specUnitBytes, unitLE, val32] <;> omega

theorem spec32_shape (le : Bool) (c : Nat) (hc : c < 4294967296) :
    ∃ a b x d, specUtf32 le c = [a, b, x, d] ∧ val32 le a b x d = c := by
  cases le
  · refine ⟨_, _, _, _, rfl, ?_⟩
    simp [val32]; omega
  · refine ⟨_, _, _, _, rfl, ?_⟩
    simp [val32]; omega

/-- The longest prefix of four-byte units that are scalar values. -/
def scan32 (le : Bool) : List Nat → Str × List Nat
  | a :: b :: c :: d :: t =>
    if isSurrogate (val32 le a b c d) || decide (0x110000 ≤ val32 le a b c d) then
      ([], a :: b :: c :: d :: t)
    else ((val32 le a b c d) :: (scan32 le t).1, (scan32 le t).2)
  | r => ([], r)

/-- What the rest after the prefix makes the decoder do: nothing more (`none`), or an error with
its reason and length. Unicode §3.9 D90 and the messages of unicodeobject.c:5960-5981. -/
def bad32 (le final : Bool) : List Nat → Option (String × Nat)
  | [] => none
  | a :: b :: c :: d :: _ =>
    let v := val32 le a b c d
    if 0xD800 ≤ v ∧ v ≤ 0xDFFF then some ("code point in surrogate code point range(0xd800, 0xe000)", 4)
    else if 0x110000 ≤ v then some ("code point not in range(0x110000)", 4)
    else none
  | r => if final then some ("truncated data", r.length) else none

theorem scan32_spec (le : Bool) : ∀ (l : List Nat), Bytes.Valid l →
    Scalar (scan32 le l).1 ∧ l = (scan32 le l).1.flatMap (specUtf32 le) ++ (scan32 le l).2 ∧
    ((scan32 le l).2.length < 4 ∨ ∃ a b c d t, (scan32 le l).2 = a :: b :: c :: d :: t ∧
      (isSurrogate (val32 le a b c d) || decide (0x110000 ≤ val32 le a b c d)) = true) := by
  intro l
  induction l using scan32.induct le with
  | case1 a b c d t hbad =>
    intro _
    simp only [scan32, hbad, if_true]
    refine ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx⟩, by simp, Or.inr ⟨a, b, c, d, t, rfl, hbad⟩⟩
  | case2 a b c d t hok ih =>
    intro hv
    have ht : Bytes.Valid t := fun x hx => hv x (by simp [hx])
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih ht
    simp only [scan32, hok, Bool.false_eq_true, if_false]
    have hok' := hok
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hok'
    refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, ?_, h4⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · simp only [maxUnicode]; omega
      · exact h1 x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hok'.1
      · exact h2 x hx
    · simp only [List.flatMap_cons, List.append_assoc]
      rw [spec32_val le a b c d (hv a (by simp)) (hv b (by simp)) (hv c (by simp)) (hv d (by simp))]
      rw [← h3]
      rfl
  | case3 r hr =>
    intro _
    have hshort : r.length < 4 := by
      match r, hr with
      | [], _ => simp
      | [_], _ => simp
      | [_, _], _ => simp
      | [_, _, _], _ => simp
      | _ :: _ :: _ :: _ :: _, h => exact absurd rfl (h _ _ _ _ _)
    have : scan32 le r = ([], r) := by
      match r, hr with
      | [], _ => rfl
      | [_], _ => rfl
      | [_, _], _ => rfl
      | [_, _, _], _ => rfl
      | _ :: _ :: _ :: _ :: _, h => exact absurd rfl (h _ _ _ _ _)
    rw [this]
    exact ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx⟩, by simp, Or.inl hshort⟩

theorem step32_spec (le cons : Bool) (c : Nat) (r : List Nat) (hc : c ≤ maxUnicode)
    (hs : isSurrogate c = false) : step32 le cons (specUtf32 le c ++ r) = .char c 4 := by
  rw [← utf32Char_spec]
  exact step32_char le cons c r hc hs

/-- The BOM check, unicodeobject.c:5884-5898, and the `*byteorder` it writes: with `byteorder` 0,
four bytes `FF FE 00 00` select little-endian and `00 00 FE FF` big-endian, and are skipped;
otherwise nothing is skipped and the byte order stays. `(bom32 bo b).1` is what `*byteorder` holds
afterwards (`codecs.utf_32_ex_decode` returns it). -/
def Bom32Spec : Prop :=
  ∀ (bo : Int) (b : Bytes), Bytes.Valid b →
    bom32 bo b = if bo = 0 ∧ b.take 4 = [0xFF, 0xFE, 0, 0] then (-1, 4)
      else if bo = 0 ∧ b.take 4 = [0, 0, 0xFE, 0xFF] then (1, 4) else (bo, 0)

theorem bom32Spec_proven : Bom32Spec := by
  intro bo b hv
  match b with
  | [] => simp [bom32]
  | [_] => simp [bom32]
  | [_, _] => simp [bom32]
  | [_, _, _] => simp [bom32]
  | a :: c :: d :: e :: t =>
    have ha := hv a (by simp)
    have hc := hv c (by simp)
    have hd := hv d (by simp)
    have he := hv e (by simp)
    simp only [bom32, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
    repeat' split
    all_goals first | rfl | (exfalso; omega)

/-- `PyUnicode_DecodeUTF32Stateful`, for every input, byte order, `final` and handler. See the
module docstring. `q` is the BOM's length, `le` the byte order after it. -/
def Utf32DecodeExact : Prop :=
  ∀ (b : Bytes) (bo : Int) (H : DH) (final : Bool) (fuel : Nat), Bytes.Valid b → b.length < fuel →
    let q := (bom32 bo b).2
    let le := decide ((bom32 bo b).1 ≤ 0)
    let enc := if le then "utf-32-le" else "utf-32-be"
    let code : EncCode := if le then .utf32le else .utf32be
    ∃ s rest, Scalar s ∧ b.drop q = s.flatMap (specUtf32 le) ++ rest ∧
      (∀ c r', rest = specUtf32 le c ++ r' → ¬ (c ≤ maxUnicode ∧ isSurrogate c = false)) ∧
      utf32DecodeX b bo H final fuel =
        match bad32 le final rest with
        | none => .ok (s, b.length - rest.length)
        | some (reason, len) =>
          let p := q + 4 * s.length
          match handlerStep H enc code reason b [] p (p + len) with
          | .error e => .error e
          | .ok (hist', b', rep, newpos) =>
            decodeDriverX (step32 le !final) H enc code none (fuel - s.length - 1) b' hist' newpos
              (b'.drop newpos) (s ++ rep)

theorem bom32_le (bo : Int) (b : Bytes) : (bom32 bo b).2 ≤ b.length := by
  unfold bom32
  split <;> dsimp only <;> (repeat' split) <;> simp

theorem utf32DecodeExact_proven : Utf32DecodeExact := by
  intro b bo H final fuel hv hf
  dsimp only
  generalize hq : (bom32 bo b).2 = q
  generalize hle : decide ((bom32 bo b).1 ≤ 0) = le
  have hql : q ≤ b.length := hq ▸ bom32_le bo b
  have hvd : Bytes.Valid (b.drop q) := fun x hx => hv x (List.mem_of_mem_drop hx)
  obtain ⟨⟨hs1, hs2⟩, hs3, hs4⟩ := scan32_spec le (b.drop q) hvd
  generalize hsc : scan32 le (b.drop q) = sr at hs1 hs2 hs3 hs4
  obtain ⟨s, rest⟩ := sr
  simp only at hs1 hs2 hs3 hs4
  refine ⟨s, rest, ⟨hs1, hs2⟩, hs3, ?_, ?_⟩
  · intro c r' hr ⟨hc1, hc2⟩
    obtain ⟨a, b1, x, d, hsp, hval⟩ := spec32_shape le c (by simp only [maxUnicode] at hc1; omega)
    rw [hsp] at hr
    rcases hs4 with h | ⟨a', b', c', d', t, h, hbad⟩
    · rw [hr] at h; simp only [List.cons_append, List.nil_append, List.length_cons] at h; omega
    · rw [h] at hr
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
      obtain ⟨rfl, rfl, rfl, rfl, _⟩ := hr
      rw [hval] at hbad
      simp only [maxUnicode] at hc1
      simp [hc2] at hbad
      omega
  · have hlen : (s.flatMap (specUtf32 le)).length = 4 * s.length := by
      have := need_units (specUtf32 le) 4 s (fun c _ => by
        rw [← utf32Char_spec]; exact utf32Char_len le c)
      simpa [need] using this
    have hbl : b.length = q + 4 * s.length + rest.length := by
      have := congrArg List.length hs3
      simp only [List.length_drop, List.length_append, hlen] at this
      omega
    have hdrv := driverX_flat (step32 le !final) (specUtf32 le) H
      (if le then "utf-32-le" else "utf-32-be") (if le then .utf32le else .utf32be) none b [] s
      (fun c hc r => by
        rw [step32_spec le _ c r (hs1 c hc) (hs2 c hc)]
        rw [← utf32Char_spec, utf32Char_len])
      fuel q [] rest (by omega)
    rw [← hs3] at hdrv
    unfold utf32DecodeX
    rw [show bom32 bo b = ((bom32 bo b).1, q) by rw [← hq]]
    dsimp only
    rw [hle]
    by_cases he : (b.drop q).isEmpty = true
    · rw [if_pos he]
      have h0 : b.drop q = [] := List.isEmpty_iff.1 he
      rw [h0] at hs3
      have hs0 : s = [] := by
        cases s with
        | nil => rfl
        | cons c t => simp [List.flatMap_cons, specUtf32, specUnitBytes, unitLE] at hs3; cases le <;> simp at hs3
      have hr0 : rest = [] := by subst hs0; simpa using hs3.symm
      subst hs0 hr0
      simp [bad32]
    · rw [if_neg he]
      rw [hdrv]
      simp only [List.nil_append, hlen]
      obtain ⟨k, hk⟩ : ∃ k, fuel - s.length = k + 1 := ⟨fuel - s.length - 1, by omega⟩
      rw [hk]
      rw [Nat.add_sub_cancel]
      -- the step at the rest
      rcases hs4 with hshort | ⟨a, b1, c, d, t, hrt, hbad⟩
      · match rest, hshort, hbl with
        | [], _, hbl =>
          simp only [List.length_nil, Nat.add_zero] at hbl
          simp [decodeDriverX, step32, bad32, stopPos, hbl]
        | [x], _, hbl =>
          simp only [List.length_cons, List.length_nil] at hbl
          cases final <;> simp [decodeDriverX, step32, bad32, stopPos, hbl] <;> rfl
        | [x, y], _, hbl =>
          simp only [List.length_cons, List.length_nil] at hbl
          cases final <;> simp [decodeDriverX, step32, bad32, stopPos, hbl] <;> rfl
        | [x, y, z], _, hbl =>
          simp only [List.length_cons, List.length_nil] at hbl
          cases final <;> simp [decodeDriverX, step32, bad32, stopPos, hbl] <;> rfl
      · subst hrt
        simp only [Bool.or_eq_true, decide_eq_true_eq, isSurrogate, Bool.and_eq_true] at hbad
        by_cases hsur : 0xD800 ≤ val32 le a b1 c d ∧ val32 le a b1 c d ≤ 0xDFFF
        · have hb : bad32 le final (a :: b1 :: c :: d :: t) =
              some ("code point in surrogate code point range(0xd800, 0xe000)", 4) := by
            simp only [bad32]; rw [if_pos hsur]
          rw [hb]
          have hst : step32 le (!final) (a :: b1 :: c :: d :: t) =
              .fail "code point in surrogate code point range(0xd800, 0xe000)" 0 4 := by
            show (if isSurrogate (val32 le a b1 c d) then DStep.fail
              "code point in surrogate code point range(0xd800, 0xe000)" 0 4
              else if val32 le a b1 c d < 0x110000 then .char (val32 le a b1 c d) 4
              else .fail "code point not in range(0x110000)" 0 4) = _
            simp [isSurrogate, hsur]
          simp only [decodeDriverX, hst, Nat.add_zero]
          rfl
        · have hbig : 0x110000 ≤ val32 le a b1 c d := by
            rcases hbad with h | h
            · exact absurd h hsur
            · exact h
          have hb : bad32 le final (a :: b1 :: c :: d :: t) =
              some ("code point not in range(0x110000)", 4) := by
            simp only [bad32]; rw [if_neg hsur, if_pos hbig]
          rw [hb]
          have hst : step32 le (!final) (a :: b1 :: c :: d :: t) =
              .fail "code point not in range(0x110000)" 0 4 := by
            show (if isSurrogate (val32 le a b1 c d) then DStep.fail
              "code point in surrogate code point range(0xd800, 0xe000)" 0 4
              else if val32 le a b1 c d < 0x110000 then .char (val32 le a b1 c d) 4
              else .fail "code point not in range(0x110000)" 0 4) = _
            have : isSurrogate (val32 le a b1 c d) = false := by
              simp only [isSurrogate, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            rw [this, if_neg (by simp), if_neg (by omega)]
          simp only [decodeDriverX, hst, Nat.add_zero]
          rfl


/-! ## The step after the prefix -/

/-- What a stop or error found by the decoder at `rest` does. -/
def badStep : Option (String × Nat) → DStep
  | none => .stop
  | some (r, len) => .fail r 0 len

/-- What the decoder does after the prefix, given `bad`. -/
def afterBad (step : List Nat → DStep) (H : DH) (e : String) (code : EncCode)
    (input : Bytes) (hist : List DecView) (k p : Nat) (out : Str) : Option (String × Nat) → Py (Str × Nat)
  | none => .ok (out, p)
  | some (reason, len) =>
    match handlerStep H e code reason input hist p (p + len) with
    | .error x => .error x
    | .ok (hist', b', rep, newpos) =>
      decodeDriverX step H e code none k b' hist' newpos (b'.drop newpos) (out ++ rep)

theorem driverX_bad (step : List Nat → DStep) (H : DH) (e : String) (code : EncCode)
    (input : Bytes) (hist : List DecView) (k p : Nat) (rest : List Nat) (out : Str)
    (bad : Option (String × Nat)) (hst : step rest = badStep bad) :
    decodeDriverX step H e code none (k + 1) input hist p rest out =
      afterBad step H e code input hist k p out bad := by
  cases bad with
  | none => simp [decodeDriverX, hst, badStep, stopPos, afterBad]
  | some x =>
    obtain ⟨r, len⟩ := x
    simp only [decodeDriverX, hst, badStep, Nat.add_zero]
    rfl

/-! ## UTF-16 -/

/-- The longest prefix of UTF-16 code units, or surrogate pairs, that encode scalar values. -/
def scan16 (le : Bool) : List Nat → Str × List Nat
  | a :: b :: t =>
    if isSurrogate (unit16 le a b) = false then
      (unit16 le a b :: (scan16 le t).1, (scan16 le t).2)
    else
      match t with
      | c :: d :: t' =>
        if isHighSurrogate (unit16 le a b) && isLowSurrogate (unit16 le c d) then
          (joinSurrogates (unit16 le a b) (unit16 le c d) :: (scan16 le t').1, (scan16 le t').2)
        else ([], a :: b :: c :: d :: t')
      | t => ([], a :: b :: t)
  | r => ([], r)

theorem scan16_plain (le : Bool) (a b : Nat) (t : List Nat) (hs : isSurrogate (unit16 le a b) = false) :
    scan16 le (a :: b :: t) = (unit16 le a b :: (scan16 le t).1, (scan16 le t).2) := by
  match t with
  | c :: d :: t' => rw [scan16.eq_1]; simp [hs]
  | [] => rw [scan16.eq_2 _ _ _ _ (by simp)]; simp [hs]
  | [y] => rw [scan16.eq_2 _ _ _ _ (by simp)]; simp [hs]

theorem scan16_sur (le : Bool) (a b c d : Nat) (t : List Nat) (hs : isSurrogate (unit16 le a b) = true) :
    scan16 le (a :: b :: c :: d :: t) =
      if (isHighSurrogate (unit16 le a b) && isLowSurrogate (unit16 le c d)) = true then
        (joinSurrogates (unit16 le a b) (unit16 le c d) :: (scan16 le t).1, (scan16 le t).2)
      else ([], a :: b :: c :: d :: t) := by
  rw [scan16.eq_1]; simp [hs]

theorem scan16_short (le : Bool) (a b : Nat) (t : List Nat) (hs : isSurrogate (unit16 le a b) = true)
    (ht : t.length < 2) : scan16 le (a :: b :: t) = ([], a :: b :: t) := by
  match t, ht with
  | [], _ => rw [scan16.eq_2 _ _ _ _ (by simp)]; simp [hs]
  | [y], _ => rw [scan16.eq_2 _ _ _ _ (by simp)]; simp [hs]

theorem scan16_nil (le : Bool) : scan16 le [] = ([], []) := by simp [scan16]
theorem scan16_one (le : Bool) (x : Nat) : scan16 le [x] = ([], [x]) := by simp [scan16]

/-- The reason and length of the error the rest makes, if any: a lone low surrogate is
"illegal encoding", a high surrogate followed by a unit that is not a low surrogate "illegal UTF-16
surrogate", a high surrogate at the end "unexpected end of data" and a single byte at the end
"truncated data" (the last two only with `final`), unicodeobject.c:6262-6290. -/
def bad16 (le final : Bool) : List Nat → Option (String × Nat)
  | [] => none
  | [_] => if final then some ("truncated data", 1) else none
  | a :: b :: t =>
    if isLowSurrogate (unit16 le a b) then some ("illegal encoding", 2)
    else if isHighSurrogate (unit16 le a b) then
      match t with
      | c :: d :: _ => if isLowSurrogate (unit16 le c d) then none else some ("illegal UTF-16 surrogate", 2)
      | t => if final then some ("unexpected end of data", 2 + t.length) else none
    else none

/-- Where the scan stops: fewer than two bytes, or a surrogate that does not start a pair. -/
def Stop16 (le : Bool) (r : List Nat) : Prop :=
  r.length < 2 ∨ ∃ a b t, r = a :: b :: t ∧ isSurrogate (unit16 le a b) = true ∧
    ¬ (isHighSurrogate (unit16 le a b) = true ∧
      ∃ c d t', t = c :: d :: t' ∧ isLowSurrogate (unit16 le c d) = true)

theorem unit16_lt (le : Bool) (a b : Nat) (ha : a < 256) (hb : b < 256) : unit16 le a b < 65536 := by
  cases le <;> simp [unit16] <;> omega

theorem spec16_bmp (le : Bool) (a b : Nat) (ha : a < 256) (hb : b < 256) :
    specUtf16 le (unit16 le a b) = [a, b] := by
  have := unit16_lt le a b ha hb
  cases le <;> simp only [unit16, Bool.false_eq_true, if_false, if_true] at this ⊢ <;>
    simp [specUtf16, specUnits16, this, specUnitBytes, unitLE] <;> omega

theorem spec16_pair (le : Bool) (a b c d : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256)
    (hd : d < 256) (hh : isHighSurrogate (unit16 le a b) = true)
    (hl : isLowSurrogate (unit16 le c d) = true) :
    specUtf16 le (joinSurrogates (unit16 le a b) (unit16 le c d)) = [a, b, c, d] := by
  simp only [isHighSurrogate, isLowSurrogate, Bool.and_eq_true, decide_eq_true_eq] at hh hl
  have hj : ¬ joinSurrogates (unit16 le a b) (unit16 le c d) < 0x10000 := by
    simp only [joinSurrogates]; omega
  have e1 : 0xD800 + (joinSurrogates (unit16 le a b) (unit16 le c d) - 0x10000) / 0x400 = unit16 le a b := by
    simp only [joinSurrogates]; omega
  have e2 : 0xDC00 + (joinSurrogates (unit16 le a b) (unit16 le c d) - 0x10000) % 0x400 = unit16 le c d := by
    simp only [joinSurrogates]; omega
  simp only [specUtf16, specUnits16, hj, if_false, e1, e2, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [show specUnitBytes le 2 (unit16 le a b) = specUtf16 le (unit16 le a b) by
      simp [specUtf16, specUnits16, unit16_lt le a b ha hb],
    show specUnitBytes le 2 (unit16 le c d) = specUtf16 le (unit16 le c d) by
      simp [specUtf16, specUnits16, unit16_lt le c d hc hd],
    spec16_bmp le a b ha hb, spec16_bmp le c d hc hd]
  rfl

theorem join_scalar (hi lo : Nat) (hh : isHighSurrogate hi = true) (hl : isLowSurrogate lo = true) :
    joinSurrogates hi lo ≤ maxUnicode ∧ isSurrogate (joinSurrogates hi lo) = false := by
  simp only [isHighSurrogate, isLowSurrogate, Bool.and_eq_true, decide_eq_true_eq] at hh hl
  simp only [joinSurrogates, maxUnicode, isSurrogate]
  refine ⟨by omega, ?_⟩
  have : ¬ (0x10000 + hi % 1024 * 1024 + lo % 1024 ≤ 0xDFFF) := by omega
  simp [this]

theorem scan16_spec (le : Bool) : ∀ (n : Nat) (l : List Nat), l.length < n → Bytes.Valid l →
    Scalar (scan16 le l).1 ∧ l = (scan16 le l).1.flatMap (specUtf16 le) ++ (scan16 le l).2 ∧
    Stop16 le (scan16 le l).2 := by
  intro n
  induction n with
  | zero => intro l h; simp at h
  | succ n ih =>
    intro l hn hv
    match l with
    | [] => rw [scan16_nil]; exact ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx⟩, rfl,
        Or.inl (by simp)⟩
    | [x] => rw [scan16_one]; exact ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx⟩, rfl,
        Or.inl (by simp)⟩
    | a :: b :: t =>
      have ha := hv a (by simp)
      have hb := hv b (by simp)
      by_cases hs : isSurrogate (unit16 le a b) = false
      · have ht : Bytes.Valid t := fun x hx => hv x (by simp [hx])
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih t (by simp at hn; omega) ht
        rw [scan16_plain le a b t hs]
        refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, ?_, h4⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · have := unit16_lt le a b ha hb; simp only [maxUnicode]; omega
          · exact h1 x hx
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact hs
          · exact h2 x hx
        · simp only [List.flatMap_cons, List.append_assoc, spec16_bmp le a b ha hb]
          rw [← h3]; rfl
      · have hs' : isSurrogate (unit16 le a b) = true := by simpa using hs
        match t with
        | c :: d :: t' =>
          by_cases hp : (isHighSurrogate (unit16 le a b) && isLowSurrogate (unit16 le c d)) = true
          · have ht : Bytes.Valid t' := fun x hx => hv x (by simp [hx])
            obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih t' (by simp at hn; omega) ht
            simp only [Bool.and_eq_true] at hp
            rw [scan16_sur le a b c d t' hs', if_pos (by simp [hp.1, hp.2])]
            obtain ⟨j1, j2⟩ := join_scalar _ _ hp.1 hp.2
            refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, ?_, h4⟩
            · rcases List.mem_cons.1 hx with rfl | hx
              · exact j1
              · exact h1 x hx
            · rcases List.mem_cons.1 hx with rfl | hx
              · exact j2
              · exact h2 x hx
            · simp only [List.flatMap_cons, List.append_assoc,
                spec16_pair le a b c d ha hb (hv c (by simp)) (hv d (by simp)) hp.1 hp.2]
              rw [← h3]; rfl
          · have hp' : (isHighSurrogate (unit16 le a b) && isLowSurrogate (unit16 le c d)) = false := by
              simpa using hp
            rw [scan16_sur le a b c d t' hs', if_neg (by simp [hp'])]
            refine ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx⟩, by simp, Or.inr
              ⟨a, b, c :: d :: t', rfl, hs', ?_⟩⟩
            rintro ⟨h1, c', d', t'', he, h2⟩
            simp only [List.cons.injEq] at he
            obtain ⟨rfl, rfl, rfl⟩ := he
            simp [h1, h2] at hp'
        | [] =>
          rw [scan16_short le a b [] hs' (by simp)]
          refine ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx⟩, by simp, Or.inr
            ⟨a, b, [], rfl, hs', ?_⟩⟩
          rintro ⟨_, c', d', t'', he, _⟩; simp at he
        | [y] =>
          rw [scan16_short le a b [y] hs' (by simp)]
          refine ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx⟩, by simp, Or.inr
            ⟨a, b, [y], rfl, hs', ?_⟩⟩
          rintro ⟨_, c', d', t'', he, _⟩; simp at he

theorem stop16_step (le final : Bool) (r : List Nat) (h : Stop16 le r) :
    step16 le (!final) r = badStep (bad16 le final r) := by
  rcases h with h | ⟨a, b, t, rfl, hs, hn⟩
  · match r, h with
    | [], _ => rfl
    | [x], _ => cases final <;> rfl
  · simp only [isSurrogate, Bool.and_eq_true, decide_eq_true_eq] at hs
    by_cases hh : isHighSurrogate (unit16 le a b) = true
    · have hl : isLowSurrogate (unit16 le a b) = false := by
        simp only [isHighSurrogate, Bool.and_eq_true, decide_eq_true_eq] at hh
        simp only [isLowSurrogate, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      have hsur : isSurrogate (unit16 le a b) = true := by simp [isSurrogate, hs]
      match t with
      | c :: d :: t' =>
        have hl2 : isLowSurrogate (unit16 le c d) = false := by
          cases h2 : isLowSurrogate (unit16 le c d)
          · rfl
          · exact absurd ⟨hh, c, d, t', rfl, h2⟩ hn
        simp [step16, bad16, hsur, hh, hl, hl2, badStep]
      | [] => cases final <;> simp [step16, bad16, hsur, hh, hl, badStep]
      | [y] => cases final <;> simp [step16, bad16, hsur, hh, hl, badStep]
    · have hl : isLowSurrogate (unit16 le a b) = true := by
        simp only [isHighSurrogate, Bool.and_eq_true, decide_eq_true_eq, not_and] at hh
        simp only [isLowSurrogate, Bool.and_eq_true, decide_eq_true_eq]; omega
      have hsur : isSurrogate (unit16 le a b) = true := by simp [isSurrogate, hs]
      have hh' : isHighSurrogate (unit16 le a b) = false := by simpa using hh
      simp [step16, bad16, hsur, hh', hl, badStep]

theorem spec16_shape (le : Bool) (c : Nat) (hc : c ≤ maxUnicode) (hs : isSurrogate c = false) :
    (∃ a b, a < 256 ∧ b < 256 ∧ specUtf16 le c = [a, b] ∧ unit16 le a b = c) ∨
    (∃ a b x d, specUtf16 le c = [a, b, x, d] ∧ isHighSurrogate (unit16 le a b) = true ∧
      isLowSurrogate (unit16 le x d) = true) := by
  simp only [maxUnicode] at hc
  by_cases h : c < 0x10000
  · left
    cases le
    · refine ⟨c / 256 % 256, c % 256, by omega, by omega, ?_, ?_⟩
      · simp [specUtf16, specUnits16, h, specUnitBytes, unitLE]
      · simp [unit16]; omega
    · refine ⟨c % 256, c / 256 % 256, by omega, by omega, ?_, ?_⟩
      · simp [specUtf16, specUnits16, h, specUnitBytes, unitLE]
      · simp [unit16]; omega
  · right
    have hi : 0xD800 + (c - 0x10000) / 0x400 < 0xDC00 := by omega
    have lo : 0xDC00 + (c - 0x10000) % 0x400 < 0xE000 := by omega
    cases le
    · refine ⟨(0xD800 + (c - 0x10000) / 0x400) / 256 % 256, (0xD800 + (c - 0x10000) / 0x400) % 256,
        (0xDC00 + (c - 0x10000) % 0x400) / 256 % 256, (0xDC00 + (c - 0x10000) % 0x400) % 256,
        by simp [specUtf16, specUnits16, h, specUnitBytes, unitLE], ?_, ?_⟩
      · simp only [unit16, isHighSurrogate, Bool.false_eq_true, if_false, Bool.and_eq_true,
          decide_eq_true_eq]; omega
      · simp only [unit16, isLowSurrogate, Bool.false_eq_true, if_false, Bool.and_eq_true,
          decide_eq_true_eq]; omega
    · refine ⟨(0xD800 + (c - 0x10000) / 0x400) % 256, (0xD800 + (c - 0x10000) / 0x400) / 256 % 256,
        (0xDC00 + (c - 0x10000) % 0x400) % 256, (0xDC00 + (c - 0x10000) % 0x400) / 256 % 256,
        by simp [specUtf16, specUnits16, h, specUnitBytes, unitLE], ?_, ?_⟩
      · simp only [unit16, isHighSurrogate, if_true, Bool.and_eq_true, decide_eq_true_eq]; omega
      · simp only [unit16, isLowSurrogate, if_true, Bool.and_eq_true, decide_eq_true_eq]; omega

theorem stop16_maximal (le : Bool) (r : List Nat) (h : Stop16 le r) :
    ∀ c r', r = specUtf16 le c ++ r' → ¬ (c ≤ maxUnicode ∧ isSurrogate c = false) := by
  intro c r' hr ⟨hc, hs⟩
  rcases spec16_shape le c hc hs with ⟨a, b, _, _, he, hu⟩ | ⟨a, b, x, d, he, hh, hl⟩
  · rw [he] at hr
    rcases h with h | ⟨a', b', t, h, hs', _⟩
    · rw [hr] at h; simp only [List.cons_append, List.nil_append, List.length_cons] at h; omega
    · rw [hr] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, _⟩ := h
      rw [hu, hs] at hs'
      exact Bool.false_ne_true hs'
  · rw [he] at hr
    rcases h with h | ⟨a', b', t, h, _, hn⟩
    · rw [hr] at h; simp only [List.cons_append, List.nil_append, List.length_cons] at h; omega
    · rw [hr] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hn ⟨hh, x, d, r', rfl, hl⟩

theorem step16_spec (le cons : Bool) (c : Nat) (r : List Nat) (hc : c ≤ maxUnicode)
    (hs : isSurrogate c = false) :
    step16 le cons (specUtf16 le c ++ r) = .char c (specUtf16 le c).length := by
  rw [← utf16Char_spec le c hc]
  exact step16_char le cons c r hc hs

theorem bom16_le (bo : Int) (b : Bytes) : (bom16 bo b).2 ≤ b.length := by
  unfold bom16
  split <;> dsimp only <;> (repeat' split) <;> simp

/-- The UTF-16 BOM check, unicodeobject.c:6199-6212: with `byteorder` 0, `FF FE` selects
little-endian and `FE FF` big-endian, and is skipped. `(bom16 bo b).1` is the `*byteorder` the
caller gets back (`codecs.utf_16_ex_decode` returns it). -/
def Bom16Spec : Prop :=
  ∀ (bo : Int) (b : Bytes), Bytes.Valid b →
    bom16 bo b = if bo = 0 ∧ b.take 2 = [0xFF, 0xFE] then (-1, 2)
      else if bo = 0 ∧ b.take 2 = [0xFE, 0xFF] then (1, 2) else (bo, 0)

theorem bom16Spec_proven : Bom16Spec := by
  intro bo b hv
  match b with
  | [] => simp [bom16]
  | [_] => simp [bom16]
  | a :: c :: t =>
    have ha := hv a (by simp)
    have hc := hv c (by simp)
    simp only [bom16, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
    repeat' split
    all_goals first | rfl | (exfalso; omega)

/-- `PyUnicode_DecodeUTF16Stateful`, for every input, byte order, `final` and handler: the longest
prefix after the BOM that is UTF-16 of scalar values is decoded; then the decoder stops, reporting
the bytes consumed, or calls the handler once for the error `bad16` names, and resumes where the
handler says. -/
def Utf16DecodeExact : Prop :=
  ∀ (b : Bytes) (bo : Int) (H : DH) (final : Bool) (fuel : Nat), Bytes.Valid b → b.length < fuel →
    let q := (bom16 bo b).2
    let le := decide ((bom16 bo b).1 ≤ 0)
    let enc := if le then "utf-16-le" else "utf-16-be"
    let code : EncCode := if le then .utf16le else .utf16be
    ∃ s rest, Scalar s ∧ b.drop q = s.flatMap (specUtf16 le) ++ rest ∧
      (∀ c r', rest = specUtf16 le c ++ r' → ¬ (c ≤ maxUnicode ∧ isSurrogate c = false)) ∧
      utf16DecodeX b bo H final fuel =
        match bad16 le final rest with
        | none => .ok (s, b.length - rest.length)
        | some (reason, len) =>
          let p := q + (s.flatMap (specUtf16 le)).length
          match handlerStep H enc code reason b [] p (p + len) with
          | .error e => .error e
          | .ok (hist', b', rep, newpos) =>
            decodeDriverX (step16 le !final) H enc code none (fuel - s.length - 1) b' hist' newpos
              (b'.drop newpos) (s ++ rep)

theorem utf16DecodeExact_proven : Utf16DecodeExact := by
  intro b bo H final fuel hv hf
  dsimp only
  generalize hq : (bom16 bo b).2 = q
  generalize hle : decide ((bom16 bo b).1 ≤ 0) = le
  have hql : q ≤ b.length := hq ▸ bom16_le bo b
  have hvd : Bytes.Valid (b.drop q) := fun x hx => hv x (List.mem_of_mem_drop hx)
  obtain ⟨⟨hs1, hs2⟩, hs3, hs4⟩ := scan16_spec le ((b.drop q).length + 1) (b.drop q) (by omega) hvd
  generalize hsc : scan16 le (b.drop q) = sr at hs1 hs2 hs3 hs4
  obtain ⟨s, rest⟩ := sr
  simp only at hs1 hs2 hs3 hs4
  refine ⟨s, rest, ⟨hs1, hs2⟩, hs3, stop16_maximal le rest hs4, ?_⟩
  have hsl : s.length ≤ (s.flatMap (specUtf16 le)).length := by
    have h2 := flat_utf16_len le s
    rw [flatMap_congr' (fun c hc => utf16Char_spec le c (hs1 c hc))] at h2
    omega
  have hbl : b.length = q + (s.flatMap (specUtf16 le)).length + rest.length := by
    have := congrArg List.length hs3
    simp only [List.length_drop, List.length_append] at this
    omega
  have hdrv := driverX_flat (step16 le !final) (specUtf16 le) H
    (if le then "utf-16-le" else "utf-16-be") (if le then .utf16le else .utf16be) none b [] s
    (fun c hc r => step16_spec le _ c r (hs1 c hc) (hs2 c hc))
    fuel q [] rest (by omega)
  rw [← hs3] at hdrv
  unfold utf16DecodeX
  rw [show bom16 bo b = ((bom16 bo b).1, q) by rw [← hq]]
  dsimp only
  rw [hle]
  by_cases he : (b.drop q).isEmpty = true
  · rw [if_pos he]
    have h0 : b.drop q = [] := List.isEmpty_iff.1 he
    rw [h0] at hs3
    have hs0 : s = [] := by
      cases s with
      | nil => rfl
      | cons c t =>
        have := congrArg List.length hs3
        have h1 := step16_spec le true c [] (hs1 c List.mem_cons_self) (hs2 c List.mem_cons_self)
        cases hsp : specUtf16 le c with
        | nil => rw [hsp] at h1; simp [step16] at h1
        | cons _ _ => simp [List.flatMap_cons, hsp] at this
    have hr0 : rest = [] := by subst hs0; simpa using hs3.symm
    subst hs0 hr0
    simp [bad16]
  · rw [if_neg he, hdrv]
    simp only [List.nil_append]
    obtain ⟨k, hk⟩ : ∃ k, fuel - s.length = k + 1 := ⟨fuel - s.length - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, driverX_bad _ _ _ _ _ _ _ _ _ _ _ (stop16_step le final rest hs4)]
    rw [show b.length - rest.length = q + (s.flatMap (specUtf16 le)).length by omega]
    cases bad16 le final rest with
    | none => rfl
    | some x => obtain ⟨r, l⟩ := x; rfl

end PyLean.UnicodeObj
