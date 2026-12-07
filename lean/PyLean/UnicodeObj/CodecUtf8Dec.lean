import PyLean.UnicodeObj.CodecUtf8Spec

/-!
What `unicode_decode_utf8_impl` (Objects/unicodeobject.c:5187-5306, CPython 3.15.2) computes, for
every byte string, every `final` flag and every error handler, against the UTF-8 encoding form of
The Unicode Standard §3.9 (CodecUtf8Spec.lean: Table 3-6 `specUtf8`, Table 3-7 `table37`, the
maximal subpart `maxSubpart`, and `bad8`).

The mirror is `utf8DecodeLoopX` (CodecCallback.lean) over `utf8Step`, which is
`STRINGLIB(utf8_decode)` (Objects/stringlib/codecs.h:22-252). `utf8DecodeX` runs it from the start
of the input with an empty history, as `unicode_decode_utf8` does after its fast paths
(`DecodeUtf8Spec`, ObjectUtf8Writer.lean, shows those paths give the same result).

`Utf8DecodeExact` splits the input into the longest prefix that is UTF-8 of scalar values and the
rest, and says: the decoder writes those characters; if `bad8` says the rest is nothing to report,
it stops there with that many bytes consumed (with `final=False`, an incomplete sequence at the
end); otherwise it calls the error handler once, whatever the handler is, with `start` at the end
of the prefix and the `end` and `reason` of the switch at unicodeobject.c:5219-5239, and goes on
from the position the handler returns. The three handlers C writes out inline (`ignore`, `replace`,
`surrogateescape`, :5246-5272) are included: the theorem says they do exactly what the registered
handler of the same name returns for that call.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- One call of the error handler at `start..stop`, unicodeobject.c:5274-5287, and the decoding
that goes on from where it says: `unicode_decode_call_errorhandler_writer` returns the replacement
and the new position (and possibly a new object, `input'`), and the loop resumes there. -/
def u8Resume (H : DH) (cons : Bool) (fuel : Nat) (b : Bytes) (hist : List DecView)
    (reason : String) (start stop : Nat) (out : Str) : Py (Str × Nat) :=
  match handlerStep H "utf-8" .utf8 reason b hist start stop with
  | .error e => .error e
  | .ok (hist', input', rep, newpos) =>
    utf8DecodeLoopX H cons fuel input' hist' newpos (input'.drop newpos) (out ++ rep)

/-- The `switch (error_handler)` at unicodeobject.c:5246-5288, for an error at `pos..stopAt` whose
bytes are all at or above 0x80 (`step_err`, `step_stop`): the inline `ignore`, `replace` and
`surrogateescape` give what `handlerStep` gives for them. -/
theorem onErr_inline (H : DH) (cons : Bool) (fuel : Nat) (b : Bytes) (hist : List DecView)
    (pos stopAt : Nat) (rest : List Nat) (out : Str) (reason : String) (hr : rest = b.drop pos)
    (h1 : pos + 1 ≤ stopAt) (h4 : stopAt ≤ pos + 4) (hl : stopAt ≤ b.length)
    (hbig : ∀ x ∈ rest.take (stopAt - pos), 128 ≤ x) :
    (match H with
      | DH.std ErrHandler.ignore =>
        utf8DecodeLoopX H cons fuel b hist stopAt (List.drop (stopAt - pos) rest) (out ++ [])
      | DH.std ErrHandler.replace =>
        utf8DecodeLoopX H cons fuel b hist stopAt (List.drop (stopAt - pos) rest) (out ++ [65533])
      | DH.std ErrHandler.surrogateescape =>
        utf8DecodeLoopX H cons fuel b hist stopAt (List.drop (stopAt - pos) rest)
          (out ++ List.map (fun x => x + 56320) (List.take (stopAt - pos) rest))
      | _ =>
        match handlerStep H "utf-8" EncCode.utf8 reason b hist pos stopAt with
        | Except.error e => Except.error e
        | Except.ok (hist', input', rep, newpos) =>
          utf8DecodeLoopX H cons fuel input' hist' newpos (List.drop newpos input') (out ++ rep)) =
    u8Resume H cons fuel b hist reason pos stopAt out := by
  have hd : List.drop (stopAt - pos) rest = b.drop stopAt := by
    rw [hr, List.drop_drop]; congr 1; omega
  have hlen : (rest.take (stopAt - pos)).length = stopAt - pos := by
    rw [List.length_take, hr, List.length_drop]; omega
  have hs : (List.drop pos b).take (stopAt - pos) = rest.take (stopAt - pos) := by rw [hr]
  have hne : (rest.take (stopAt - pos)).isEmpty = false := by
    cases e : rest.take (stopAt - pos) with
    | nil => rw [e] at hlen; simp at hlen; omega
    | cons _ _ => rfl
  rcases H with h | cb | name
  · cases h
    case ignore => simp only [u8Resume, handlerStep, decodeHandlerCall, hd]
    case replace => simp only [u8Resume, handlerStep, decodeHandlerCall, hd]
    case surrogateescape =>
      simp only [u8Resume, handlerStep, decodeHandlerCall]
      rw [hs, escape_all 4 _ hbig (by omega)]
      simp only [hne, Bool.false_eq_true, if_false, hlen, hd]
      rw [show pos + (stopAt - pos) = stopAt by omega]
    all_goals rfl
  · rfl
  · rfl

/-! ## `bad8` by cases -/

theorem quirk_one {r : List Nat} (hl : r.length = 2) (hh : r.headD 0 = 0xED)
    (hlo : 0xA0 ≤ r.getD 1 0) (hhi : r.getD 1 0 ≤ 0xBF) : maxSubpart r = 1 := by
  match r, hl with
  | [a, x], _ =>
    simp only [List.headD_cons] at hh
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hlo hhi
    apply maxSubpart_one
    · show wfPrefix [a] = true
      rw [wfPrefix1]; omega
    · simp
    · left
      show wfPrefix [a, x] = false
      rw [Bool.eq_false_iff, ne_eq, wfPrefix2']; omega

theorem bad8_stop {r : List Nat} (hms : maxSubpart r = r.length) (hne : r ≠ []) (final : Bool) :
    bad8 final r = if final then some ("unexpected end of data", r.length) else none := by
  have hl : 1 ≤ r.length := by cases r <;> simp_all
  unfold bad8
  rw [if_neg hne, if_neg (by omega),
    if_neg (fun ⟨_, h2, h3, h4, h5⟩ => by have := quirk_one h2 h3 h4 h5; omega),
    if_neg (by omega), hms]

theorem bad8_start {r : List Nat} (hms : maxSubpart r = 0) (hne : r ≠ []) (final : Bool) :
    bad8 final r = some ("invalid start byte", 1) := by
  unfold bad8
  rw [if_neg hne, if_pos hms]

theorem bad8_cont {r : List Nat} {final : Bool} (h1 : 1 ≤ maxSubpart r) (h2 : maxSubpart r < r.length) :
    bad8 final r =
      if (!final) = true ∧ r.length = 2 ∧ r.headD 0 = 0xED ∧ 0xA0 ≤ r.getD 1 0 ∧ r.getD 1 0 ≤ 0xBF
      then none else some ("invalid continuation byte", maxSubpart r) := by
  have hne : r ≠ [] := by intro h; subst h; simp at h2
  unfold bad8
  rw [if_neg hne, if_neg (by omega)]
  split
  · rfl
  · first | rfl | rw [if_pos h2]

/-- The loop from any position, by induction on the input that is left. -/
theorem utf8Loop_exact (H : DH) (cons : Bool) (b : Bytes) (hv : Bytes.Valid b)
    (hist : List DecView) :
    ∀ (fuel pos : Nat) (out : Str), pos ≤ b.length → b.length - pos < fuel →
      ∃ s r, Scalar s ∧ b.drop pos = s.flatMap specUtf8 ++ r ∧ (∀ k, wfSeq (r.take k) = false) ∧
        utf8DecodeLoopX H cons fuel b hist pos (b.drop pos) out =
          match bad8 (!cons) r with
          | none => .ok (out ++ s, b.length - r.length)
          | some (reason, len) =>
            u8Resume H cons (fuel - s.length - 1) b hist reason (b.length - r.length)
              (b.length - r.length + len) (out ++ s) := by
  intro fuel
  induction fuel with
  | zero => intro pos out _ hf; omega
  | succ fuel ih =>
    intro pos out hp hf
    have hvr : Bytes.Valid (b.drop pos) := fun x hx => hv x (List.mem_of_mem_drop hx)
    have hlen : (b.drop pos).length = b.length - pos := List.length_drop ..
    generalize hrest : b.drop pos = rest at hvr hlen
    cases rest with
    | nil =>
      refine ⟨[], [], ⟨fun x hx => by simp at hx, fun x hx => by simp at hx⟩, by simp,
        fun k => by simp [wfSeq, table37], ?_⟩
      simp only [utf8DecodeLoopX, bad8, if_true, List.append_nil, List.length_nil]
      simp only [List.length_nil] at hlen
      congr 2; omega
    | cons b0 tl =>
      have hpl : b.length - (b0 :: tl).length = pos := by rw [hlen]; omega
      have hl1 : 1 ≤ b.length - pos := by rw [← hlen]; simp
      have hsc0 : Scalar ([] : Str) := ⟨fun x hx => by simp at hx, fun x hx => by simp at hx⟩
      cases hst : utf8Step (b0 :: tl) with
      | char c n =>
        obtain ⟨⟨hc1, hc2⟩, htk⟩ := step_char_spec hvr hst
        obtain ⟨n1, n2⟩ := step_char_len hst
        have hdn : b.drop (pos + n) = (b0 :: tl).drop n := by rw [← hrest, List.drop_drop]
        obtain ⟨s, r, hs, hsr, hno, heq⟩ :=
          ih (pos + n) (out ++ [c]) (by rw [← hlen] at hl1; omega) (by omega)
        refine ⟨c :: s, r, ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_, hno, ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact hc1
          · exact hs.1 x hx
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact hc2
          · exact hs.2 x hx
        · rw [List.flatMap_cons, List.append_assoc, ← hsr, hdn, ← htk, List.take_append_drop]
        · simp only [utf8DecodeLoopX, hst]
          rw [← hdn, heq]
          rw [show out ++ [c] ++ s = out ++ c :: s by simp,
            show fuel - s.length - 1 = fuel + 1 - (c :: s).length - 1 by simp]
      | stop =>
        have hms := step_stop_spec hvr (by simp) hst
        obtain ⟨hb0, htl, hbig⟩ := step_stop hst
        refine ⟨[], b0 :: tl, hsc0, by simp,
          step_noseq (fun c n h => by rw [hst] at h; cases h), ?_⟩
        rw [bad8_stop hms (by simp)]
        cases cons
        · simp only [utf8DecodeLoopX, hst, Bool.false_eq_true, if_false, Bool.not_false, if_true]
          refine Eq.trans (onErr_inline H false fuel b hist pos b.length (b0 :: tl) out "unexpected end of data"
            hrest.symm (by omega) (by simp at hlen; omega) (Nat.le_refl _) (by
              rw [List.take_of_length_le (by omega)]
              intro x hx
              rcases List.mem_cons.1 hx with rfl | hx
              · exact hb0
              · exact hbig x hx)) ?_
          simp only [hpl, List.append_nil, List.length_nil, Nat.sub_zero, Nat.add_sub_cancel]
          rw [show pos + (b0 :: tl).length = b.length by rw [hlen]; omega]
        · simp only [utf8DecodeLoopX, hst, if_true, Bool.not_true, Bool.false_eq_true, if_false,
            List.append_nil, hpl]
      | err k =>
        have hns := step_noseq (r := b0 :: tl) (fun c n h => by rw [hst] at h; cases h)
        rcases step_err_spec hvr hst with ⟨rfl, hms⟩ | ⟨hk2, hms, hkl⟩
        · obtain ⟨hb0, _⟩ := step_err hst
          refine ⟨[], b0 :: tl, hsc0, by simp, hns, ?_⟩
          rw [bad8_start hms (by simp)]
          simp only [utf8DecodeLoopX, hst]
          refine Eq.trans (onErr_inline H cons fuel b hist pos (pos + 1) (b0 :: tl) out "invalid start byte"
            hrest.symm (by omega) (by omega) (by omega) (by
              rw [show pos + 1 - pos = 1 by omega]
              intro x hx
              simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hx
              rw [hx]; exact hb0)) ?_
          simp only [hpl, List.append_nil, List.length_nil, Nat.sub_zero, Nat.add_sub_cancel]
        · obtain ⟨_, k4, _, k5⟩ := span_err hst (by omega)
          refine ⟨[], b0 :: tl, hsc0, by simp, hns, ?_⟩
          rw [bad8_cont (by omega) (by omega)]
          rcases k with _ | _ | j
          · omega
          · omega
          · simp only [utf8DecodeLoopX, hst]
            by_cases hq : (!!cons) = true ∧ (b0 :: tl).length = 2 ∧ (b0 :: tl).headD 0 = 0xED ∧
                0xA0 ≤ (b0 :: tl).getD 1 0 ∧ (b0 :: tl).getD 1 0 ≤ 0xBF
            · rw [if_pos hq]
              have hj : j = 0 := by
                have := quirk_one (r := b0 :: tl) hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2
                omega
              subst hj
              obtain ⟨hc, hl2, hh, hlo, hhi⟩ := hq
              simp only [Bool.not_not] at hc
              subst hc
              simp only [List.headD_cons] at hh
              subst hh
              simp only [List.getD_cons_succ, List.getD_eq_getElem?_getD] at hlo hhi
              rw [if_pos]
              · simp at hpl ⊢; omega
              · cases tl with
                | nil => simp at hl2
                | cons x u =>
                  simp at hl2 hlo hhi
                  subst hl2
                  simp [hlo, hhi]
            · rw [if_neg hq]
              rw [if_neg]
              · refine Eq.trans (onErr_inline H cons fuel b hist pos (pos + (j + 1 + 1) - 1) (b0 :: tl) out
                  "invalid continuation byte" hrest.symm (by omega) (by omega)
                  (by rw [← hlen] at hl1; simp only [List.length_cons] at hkl hlen; omega)
                  (by rw [show pos + (j + 1 + 1) - 1 - pos = j + 1 + 1 - 1 by omega]; exact k5)) ?_
                simp only [hpl, List.append_nil, List.length_nil, Nat.sub_zero, Nat.add_sub_cancel]
                rw [hms, show pos + (j + 1 + 1 - 1) = pos + (j + 1 + 1) - 1 by omega]
              · intro hc
                apply hq
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                obtain ⟨⟨⟨⟨⟨_, hc⟩, hb⟩, hl2⟩, hlo⟩, hhi⟩ := hc
                subst hc
                cases tl with
                | nil => simp at hl2
                | cons x u => simp_all

/-- `codecs.utf_8_decode(b, errors, final)` (`unicode_decode_utf8_impl` from the start), for every
input, `final` flag and handler. `s` is the longest prefix that is UTF-8 (Table 3-6) of scalar
values, and no prefix of `rest` is a sequence of Table 3-7. If `bad8` reports nothing, the result
is `s` and the bytes consumed. Otherwise the handler is called once, with the history empty,
`start` at the end of `s`'s bytes, `end` and `reason` from `bad8` (`invalid start byte` for one
byte no row starts with, `invalid continuation byte` over the maximal subpart, `unexpected end of
data` over the incomplete sequence at the end), and the decoder resumes, with `s` written, where
the handler says (`u8Resume`). -/
def Utf8DecodeExact : Prop :=
  ∀ (b : Bytes) (H : DH) (final : Bool) (fuel : Nat), Bytes.Valid b → b.length < fuel →
    ∃ s rest, Scalar s ∧ b = s.flatMap specUtf8 ++ rest ∧ (∀ k, wfSeq (rest.take k) = false) ∧
      utf8DecodeX b H (!final) fuel =
        match bad8 final rest with
        | none => .ok (s, b.length - rest.length)
        | some (reason, len) =>
          u8Resume H (!final) (fuel - s.length - 1) b [] reason (b.length - rest.length)
            (b.length - rest.length + len) s

theorem utf8DecodeExact_proven : Utf8DecodeExact := by
  intro b H final fuel hv hf
  obtain ⟨s, r, hs, hsr, hno, heq⟩ := utf8Loop_exact H (!final) b hv [] fuel 0 [] (Nat.zero_le _)
    (by omega)
  refine ⟨s, r, hs, by simpa using hsr, hno, ?_⟩
  unfold utf8DecodeX
  simp only [List.drop_zero, Bool.not_not, List.nil_append] at heq
  exact heq

/-- With the strict handler the decoder fails exactly at the first error: `UnicodeDecodeError`
naming `utf-8`, the input, `start`, `end` and `reason` that `bad8` gives; and succeeds with the
prefix and the bytes consumed otherwise. -/
def Utf8DecodeStrict : Prop :=
  ∀ (b : Bytes) (final : Bool) (fuel : Nat), Bytes.Valid b → b.length < fuel →
    ∃ s rest, Scalar s ∧ b = s.flatMap specUtf8 ++ rest ∧ (∀ k, wfSeq (rest.take k) = false) ∧
      utf8DecodeX b (.std .strict) (!final) fuel =
        match bad8 final rest with
        | none => .ok (s, b.length - rest.length)
        | some (reason, len) =>
          .error (decodeError "utf-8" b (b.length - rest.length) (b.length - rest.length + len) reason)

theorem utf8DecodeStrict_proven : Utf8DecodeStrict := by
  intro b final fuel hv hf
  obtain ⟨s, r, hs, hsr, hno, heq⟩ := utf8DecodeExact_proven b (.std .strict) final fuel hv hf
  refine ⟨s, r, hs, hsr, hno, ?_⟩
  rw [heq]
  cases bad8 final r with
  | none => rfl
  | some p => obtain ⟨reason, len⟩ := p; rfl


/-- The split of `Utf8DecodeExact` is unique: UTF-8 is prefix-free. -/
theorem utf8_split_unique : ∀ {s s' : Str} {r r' : List Nat}, Scalar s → Scalar s' →
    s.flatMap specUtf8 ++ r = s'.flatMap specUtf8 ++ r' →
    (∀ k, wfSeq (r.take k) = false) → (∀ k, wfSeq (r'.take k) = false) → s = s' ∧ r = r'
  | [], [], r, r', _, _, h, _, _ => by simpa using h
  | [], c :: t, r, r', _, hs', h, hno, _ => by
    exfalso
    have := hno (specUtf8 c).length
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_assoc] at h
    rw [h, List.take_left' rfl, wfSeq_spec c (hs'.1 c (by simp)) (hs'.2 c (by simp))] at this
    cases this
  | c :: t, [], r, r', hs, _, h, _, hno' => by
    exfalso
    have := hno' (specUtf8 c).length
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_assoc] at h
    rw [← h, List.take_left' rfl, wfSeq_spec c (hs.1 c (by simp)) (hs.2 c (by simp))] at this
    cases this
  | c :: t, c' :: t', r, r', hs, hs', h, hno, hno' => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    have h1 := step_specUtf8 c (t.flatMap specUtf8 ++ r) (hs.1 c (by simp)) (hs.2 c (by simp))
    have h2 := step_specUtf8 c' (t'.flatMap specUtf8 ++ r') (hs'.1 c' (by simp)) (hs'.2 c' (by simp))
    rw [h] at h1
    rw [h1] at h2
    obtain ⟨rfl, -⟩ := U8.char.inj h2
    have h' := List.append_cancel_left h
    obtain ⟨e1, e2⟩ := utf8_split_unique (s := t) (s' := t')
      ⟨fun x hx => hs.1 x (by simp [hx]), fun x hx => hs.2 x (by simp [hx])⟩
      ⟨fun x hx => hs'.1 x (by simp [hx]), fun x hx => hs'.2 x (by simp [hx])⟩ h' hno hno'
    exact ⟨by rw [e1], e2⟩

/-! ## The standard handlers -/

theorem wfSeq1 (a : Nat) : wfSeq [a] = true ↔ a ≤ 0x7F := by
  simp only [wfSeq, table37, inRow, List.any_cons, List.any_nil, List.length_cons,
    List.length_nil, beq_iff_eq, Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, Nat.reduceAdd, Nat.reduceEqDiff, false_and, and_false,
    false_or, or_false, true_and]
  omega

theorem maxSubpart_cases (r : List Nat) :
    maxSubpart r = 0 ∨ (1 ≤ maxSubpart r ∧ maxSubpart r ≤ 3 ∧ maxSubpart r ≤ r.length ∧
      wfPrefix (r.take (maxSubpart r)) = true) := by
  unfold maxSubpart
  split
  · rename_i h; exact Or.inr ⟨by omega, by omega, h.1, h.2⟩
  split
  · rename_i h; exact Or.inr ⟨by omega, by omega, h.1, h.2⟩
  split
  · rename_i h; exact Or.inr ⟨by omega, by omega, h.1, h.2⟩
  exact Or.inl rfl

theorem bad8_len {r : List Nat} {final : Bool} {reason : String} {len : Nat}
    (h : bad8 final r = some (reason, len)) :
    r ≠ [] ∧ ((maxSubpart r = 0 ∧ len = 1) ∨ (maxSubpart r ≠ 0 ∧ len = maxSubpart r)) := by
  unfold bad8 at h
  split at h
  · cases h
  rename_i hne
  refine ⟨hne, ?_⟩
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rename_i hm
    exact Or.inl ⟨hm, h.2.symm⟩
  rename_i hm
  split at h
  · cases h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inr ⟨hm, h.2.symm⟩
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inr ⟨hm, h.2.symm⟩
  · cases h

/-- The start of a sequence of Table 3-7 that is not a one-byte sequence has no ASCII byte. -/
theorem wfPrefix_big {l : List Nat} (hw : wfPrefix l = true) (h1 : wfSeq (l.take 1) = false)
    (hl : l.length ≤ 3) : ∀ x ∈ l, 128 ≤ x := by
  match l, hl with
  | [], _ => simp
  | [a], _ =>
    have h1' : wfSeq [a] = false := h1
    rw [Bool.eq_false_iff, ne_eq, wfSeq1] at h1'
    intro x hx; simp at hx; omega
  | [a, b], _ =>
    rw [wfPrefix2'] at hw
    intro x hx; simp at hx; omega
  | [a, b, c], _ =>
    rw [wfPrefix3'] at hw
    intro x hx; simp at hx; omega

/-- What an error covers: one to three bytes that are there, none of them ASCII. -/
theorem bad8_bytes {r : List Nat} {final : Bool} {reason : String} {len : Nat}
    (hno : ∀ k, wfSeq (r.take k) = false) (h : bad8 final r = some (reason, len)) :
    1 ≤ len ∧ len ≤ 3 ∧ len ≤ r.length ∧ ∀ x ∈ r.take len, 128 ≤ x := by
  obtain ⟨hne, hc⟩ := bad8_len h
  match r, hne, hno, hc with
  | a :: t, _, hno, hc =>
    have h1 : wfSeq [a] = false := hno 1
    have h1' := h1
    rw [Bool.eq_false_iff, ne_eq, wfSeq1] at h1'
    rcases hc with ⟨_, rfl⟩ | ⟨hm, rfl⟩
    · refine ⟨Nat.le_refl _, by omega, by simp, ?_⟩
      intro x hx
      simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hx
      omega
    · rcases maxSubpart_cases (a :: t) with h0 | ⟨m1, m3, ml, mw⟩
      · exact absurd h0 hm
      · refine ⟨m1, m3, ml, wfPrefix_big mw ?_ (by rw [List.length_take]; omega)⟩
        rw [List.take_take, Nat.min_eq_left m1]
        exact h1

set_option maxRecDepth 100000 in
theorem land_f0 : ∀ a < 256, (a &&& 0xf0 == 0xe0) = decide (0xE0 ≤ a ∧ a < 0xF0) := by decide
set_option maxRecDepth 100000 in
theorem land_c0 : ∀ a < 256, (a &&& 0xc0 == 0x80) = decide (0x80 ≤ a ∧ a < 0xC0) := by decide

/-- What `surrogatepass` reads (Python/codecs.c:1338-1374 via `surrogatePassRead`) is a surrogate
exactly when the next three bytes are Table 3-6 applied to a surrogate code point, and then it is
that code point. -/
theorem surrogatePass_spec (l : List Nat) (hv : Bytes.Valid l) (hl : 3 ≤ l.length) :
    (isSurrogate (surrogatePassRead .utf8 l) = true ↔
      ∃ c, isSurrogate c = true ∧ l.take 3 = specUtf8 c) ∧
    ∀ c, isSurrogate c = true → l.take 3 = specUtf8 c → surrogatePassRead .utf8 l = c := by
  match l, hl with
  | a :: b :: c :: t, _ =>
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    have hc := hv c (by simp)
    have e1 := land_f0 a ha
    have e2 := land_c0 b hb
    have e3 := land_c0 c hc
    have m1 : a &&& 0x0f = a % 16 := Nat.and_two_pow_sub_one_eq_mod a 4
    have m2 : b &&& 0x3f = b % 64 := Nat.and_two_pow_sub_one_eq_mod b 6
    have m3 : c &&& 0x3f = c % 64 := Nat.and_two_pow_sub_one_eq_mod c 6
    simp only [surrogatePassRead, e1, e2, e3, m1, m2, m3, Nat.shiftLeft_eq, List.take_succ_cons,
      List.take_zero]
    refine ⟨⟨fun h => ?_, fun ⟨d, hd, he⟩ => ?_⟩, fun d hd he => ?_⟩
    · split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [isSurrogate, Bool.and_eq_true, decide_eq_true_eq] at h
        refine ⟨a % 16 * 2 ^ 12 + b % 64 * 2 ^ 6 + c % 64, ?_, ?_⟩
        · simp only [isSurrogate, Bool.and_eq_true, decide_eq_true_eq]; omega
        · simp only [specUtf8, Nat.reducePow]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          simp only [List.cons.injEq, and_true]
          omega
      · simp [isSurrogate] at h
    · simp only [isSurrogate, Bool.and_eq_true, decide_eq_true_eq] at hd
      simp only [specUtf8, Nat.reducePow] at he
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at he
      simp only [List.cons.injEq, and_true] at he
      rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
      simp only [isSurrogate, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · simp only [isSurrogate, Bool.and_eq_true, decide_eq_true_eq] at hd
      simp only [specUtf8, Nat.reducePow] at he
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at he
      simp only [List.cons.injEq, and_true] at he
      rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
      omega

/-- The standard handlers, each through one error: `strict` raises `UnicodeDecodeError` with the
position and reason `bad8` gives; `ignore` drops the bytes of the error, `replace` writes one
U+FFFD for them, `surrogateescape` writes each byte `x` as `U+DC00 + x`, `backslashreplace` writes
`\xhh` for each byte, and all four go on after the error; `surrogatepass` writes the surrogate
when the next three bytes are Table 3-6 applied to a surrogate code point and goes on after them,
and raises the error otherwise; `xmlcharrefreplace` and `namereplace` refuse a decode error with
`TypeError`. The decoding that goes on is the same decoder from that position of the same input,
so applying this theorem again there gives the whole output, by induction on what is left. When
`bad8` reports nothing, every handler gives the prefix and the bytes consumed. -/
def Utf8DecodeStd : Prop :=
  ∀ (b : Bytes) (final : Bool) (fuel : Nat), Bytes.Valid b → b.length < fuel →
    ∃ s rest, Scalar s ∧ b = s.flatMap specUtf8 ++ rest ∧ (∀ k, wfSeq (rest.take k) = false) ∧
      let p := b.length - rest.length
      let dec (h : ErrHandler) := utf8DecodeX b (.std h) (!final) fuel
      let go (h : ErrHandler) (q : Nat) (w : Str) :=
        utf8DecodeLoopX (.std h) (!final) (fuel - s.length - 1) b [] q (b.drop q) (s ++ w)
      match bad8 final rest with
      | none => ∀ h, dec h = .ok (s, p)
      | some (reason, len) =>
        let bad := rest.take len
        let err := decodeError "utf-8" b p (p + len) reason
        dec .strict = .error err ∧
        dec .ignore = go .ignore (p + len) [] ∧
        dec .replace = go .replace (p + len) [0xFFFD] ∧
        dec .surrogateescape = go .surrogateescape (p + len) (bad.map (· + 0xDC00)) ∧
        dec .backslashreplace =
          go .backslashreplace (p + len) (bad.flatMap fun x => [0x5C, 0x78] ++ hexDigits 2 x) ∧
        (∀ c, isSurrogate c = true → rest.take 3 = specUtf8 c →
          dec .surrogatepass = go .surrogatepass (p + 3) [c]) ∧
        ((¬ ∃ c, isSurrogate c = true ∧ rest.take 3 = specUtf8 c) →
          dec .surrogatepass = .error err) ∧
        dec .xmlcharrefreplace = .error (wrongExceptionType "UnicodeDecodeError") ∧
        dec .namereplace = .error (wrongExceptionType "UnicodeDecodeError")

theorem utf8DecodeStd_proven : Utf8DecodeStd := by
  intro b final fuel hv hf
  have E := fun h => utf8DecodeExact_proven b (.std h) final fuel hv hf
  obtain ⟨s, r, hs, hsr, hno, -⟩ := E .strict
  -- the split is the same for every handler: it does not depend on the handler
  have same : ∀ h, utf8DecodeX b (.std h) (!final) fuel =
      match bad8 final r with
      | none => .ok (s, b.length - r.length)
      | some (reason, len) =>
        u8Resume (.std h) (!final) (fuel - s.length - 1) b [] reason (b.length - r.length)
          (b.length - r.length + len) s := by
    intro h
    obtain ⟨s', r', hs', hsr', hno', heq⟩ := E h
    have hu := utf8_split_unique hs hs' (hsr.symm.trans hsr') hno hno'
    obtain ⟨rfl, rfl⟩ := hu
    exact heq
  refine ⟨s, r, hs, hsr, hno, ?_⟩
  dsimp only
  have hp : b.drop (b.length - r.length) = r := by
    conv => lhs; rw [hsr]
    rw [List.length_append, show (s.flatMap specUtf8).length + r.length - r.length =
      (s.flatMap specUtf8).length by omega, List.drop_left]
  cases hb : bad8 final r with
  | none => intro h; rw [same h, hb]
  | some p =>
    obtain ⟨reason, len⟩ := p
    obtain ⟨l1, l3, lr, lbig⟩ := bad8_bytes hno hb
    have hslice : (b.drop (b.length - r.length)).take (b.length - r.length + len - (b.length - r.length)) =
        r.take len := by rw [hp, show b.length - r.length + len - (b.length - r.length) = len by omega]
    have hrl : r.length ≤ b.length := by rw [hsr, List.length_append]; omega
    simp only [same, hb, u8Resume, handlerStep, decodeHandlerCall, hslice]
    refine ⟨?_, ?_, ?_, ?d, ?_, ?f, ?g, ?_, ?_⟩
    case d =>
      rw [escape_all 4 _ lbig (by rw [List.length_take]; omega)]
      have hne : (r.take len).isEmpty = false := by
        cases e : r.take len with
        | nil => have := congrArg List.length e; rw [List.length_take, List.length_nil] at this; omega
        | cons _ _ => rfl
      simp only [hne, Bool.false_eq_true, if_false, List.length_take, Nat.min_eq_left lr]
    case f =>
      intro c hc he
      have hv3 : Bytes.Valid (b.drop (b.length - r.length)) := fun x hx => hv x (List.mem_of_mem_drop hx)
      have h3 : 3 ≤ r.length := by
        have := congrArg List.length he
        simp only [List.length_take] at this
        have : (specUtf8 c).length = 3 := by
          simp only [isSurrogate, Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [specUtf8, Nat.reducePow]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl
        omega
      rw [hp] at hv3
      obtain ⟨_, hval⟩ := surrogatePass_spec r hv3 h3
      have hge : List.length b - (List.length b - List.length r) ≥ EncCode.utf8.bytelength := by
        simp only [EncCode.bytelength]; omega
      simp [hge, hp, hval c hc he, hc]
      rfl
    case g =>
      intro hnot
      have hv3 : Bytes.Valid (b.drop (b.length - r.length)) := fun x hx => hv x (List.mem_of_mem_drop hx)
      rw [hp] at hv3
      by_cases hge : List.length b - (List.length b - List.length r) ≥ EncCode.utf8.bytelength
      · have hiff := (surrogatePass_spec r hv3 (by simp only [EncCode.bytelength] at hge; omega)).1
        have : isSurrogate (surrogatePassRead .utf8 r) = false := by
          cases e : isSurrogate (surrogatePassRead .utf8 r)
          · rfl
          · exact absurd (hiff.1 e) hnot
        simp [hge, hp, this]
      · simp [hge, isSurrogate]
    all_goals first | rfl | trivial

end PyLean.UnicodeObj
