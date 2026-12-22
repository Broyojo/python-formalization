import PyLean.UnicodeObj.CodecUtf8Dec

/-!
`_Py_DecodeUTF8Ex` (Objects/unicodeobject.c:5469-5574) and `_Py_DecodeUTF8_surrogateescape`
(:5578-5594), CPython 3.15.2: the UTF-8 decoder to `wchar_t` that needs no codec machinery.
`_Py_DecodeLocaleEx` (Python/fileutils.c:623-662) calls it with `current_locale` set only under
`_Py_FORCE_UTF8_LOCALE` (Android, VxWorks: :627-630) and otherwise under
`_Py_FORCE_UTF8_FS_ENCODING` (also macOS: :636-638), in UTF-8 mode, or on Windows without the
legacy filesystem encoding (:640-647); Python/initconfig.c:4318 calls it with strict and
Modules/getpath.c:390 through `_Py_DecodeUTF8_surrogateescape`. `_testinternalcapi.DecodeLocaleEx`
(current_locale 0) reaches it under `-X utf8`.

The build has `SIZEOF_WCHAR_T == 4` (Linux, macOS): `ucs4lib_utf8_decode` (`utf8Step`, the same
model of Objects/stringlib/codecs.h:22-252 the UTF-8 codec rows use) never returns a character
above 0xFF, so the surrogate-pair branch for a 2-byte `wchar_t` (:5514-5523) is not compiled and
not modelled. `PyMem_RawMalloc` failure (:5499-5502) is allocator plumbing; the size check before
it (:5495-5497) is modelled.

`ExRes` is the return value with the outputs it sets: `ok w` is 0 with `*wstr = w` (then a NUL)
and `*wlen = len(w)`; `decodeError pos reason` is -2 with `*wlen = pos` and `*reason`;
`noMemory` is -1; `unsupported` is -3.
-/

namespace PyLean.UnicodeObj.Utf8Ex

open PyLean PyLean.UnicodeObj

/-- The `_Py_error_handler` argument: the three the `switch` at :5479-5491 accepts, and any
other value (`_Py_ERROR_UNKNOWN`, `_Py_ERROR_IGNORE`, ...), which it refuses. -/
inductive ExErrors where
  | strict
  | surrogateescape
  | surrogatepass
  | other
  deriving DecidableEq, Repr

inductive ExRes where
  | ok (w : List Nat)
  | noMemory
  | decodeError (pos : Nat) (reason : String)
  | unsupported
  deriving DecidableEq, Repr

/-- `PY_SSIZE_T_MAX` on a 64-bit build. -/
def pySsizeMax : Nat := 2 ^ 63 - 1

/-- The `switch (ch)` that sets `*reason`, :5546-5559. -/
def exReason (ch : Nat) : String :=
  match ch with
  | 0 => "unexpected end of data"
  | 1 => "invalid start byte"
  | _ => "invalid continuation byte"

/-- The `while (s < e)` loop, :5507-5567. `utf8_decode` writes the characters it can
(`.char`, one at a time here) and returns 0 at the end of the input or inside a truncated
sequence (`.stop`) and 1..4 at an error (`.err`). `se`/`sp` are `surrogateescape` and
`surrogatepass`; `pos` is `s - orig_s`. `none` only when the fuel runs out. -/
def exLoop (se sp : Bool) : Nat → Nat → List Nat → List Nat → Option ExRes
  | 0, _, _, _ => none
  | f + 1, pos, rest, out =>
    match utf8Step rest with
    | .char c n => exLoop se sp f (pos + n) (rest.drop n) (out ++ [c])
    | r =>
      let ch := match r with
        | .err k => k
        | _ => 0
      -- :5525-5527
      if ch = 0 ∧ rest = [] then some (.ok out)
      -- :5529-5531
      else if se then exLoop se sp f (pos + 1) (rest.drop 1) (out ++ [0xDC00 + rest.headD 0])
      -- :5533-5543
      else if sp && decide (3 ≤ rest.length) && (rest.getD 0 0 &&& 0xf0 == 0xe0) &&
          (rest.getD 1 0 &&& 0xc0 == 0x80) && (rest.getD 2 0 &&& 0xc0 == 0x80) then
        exLoop se sp f (pos + 3) (rest.drop 3)
          (out ++ [((rest.getD 0 0 &&& 0x0f) <<< 12) + ((rest.getD 1 0 &&& 0x3f) <<< 6) +
            (rest.getD 2 0 &&& 0x3f)])
      -- :5544-5564; success is :5568-5573
      else some (.decodeError pos (exReason ch))

/-- `_Py_DecodeUTF8Ex(s, size, ...)`, :5469-5574. -/
def pyDecodeUtf8Ex (b : Bytes) (errors : ExErrors) : Option ExRes :=
  -- :5479-5491
  let flags : Option (Bool × Bool) := match errors with
    | .strict => some (false, false)
    | .surrogateescape => some (true, false)
    | .surrogatepass => some (false, true)
    | .other => none
  match flags with
  | none => some .unsupported
  | some (se, sp) =>
    -- :5495-5497
    if pySsizeMax / 4 - 1 < b.length then some .noMemory
    else exLoop se sp (b.length + 1) 0 b []

/-- `_Py_DecodeUTF8_surrogateescape(arg, arglen, &wlen)`, :5578-5594: the string (`.inl`, with
`*wlen` its length as set by `_Py_DecodeUTF8Ex`), or NULL with `*wlen = (size_t)res` (`.inr`). -/
def pyDecodeUtf8Surrogateescape (b : Bytes) : Option (List Nat ⊕ Nat) :=
  match pyDecodeUtf8Ex b .surrogateescape with
  | none => none
  | some (.ok w) => some (.inl w)
  | some .noMemory => some (.inr (2 ^ 64 - 1))
  | some (.decodeError _ _) => some (.inr (2 ^ 64 - 2))
  | some .unsupported => some (.inr (2 ^ 64 - 3))

/-! ## Continuation bytes inside an error -/

theorem step_cont_err {b : Nat} {t : List Nat} {k : Nat} (h : utf8Step (b :: t) = .err k) :
    ∀ x ∈ t.take (k - 2), isCont x = true := by
  intro v hv
  match t with
  | [] => simp at hv
  | [x] =>
    simp only [utf8Step, step2] at h
    (repeat' split at h) <;> (try (simp at h; done))
    all_goals (obtain rfl := U8.err.inj h)
    all_goals simp at hv
  | [x, y] =>
    simp only [utf8Step, step2, step3] at h
    (repeat' split at h) <;> (try (simp at h; done))
    all_goals (obtain rfl := U8.err.inj h)
    all_goals simp at hv
    all_goals (try subst hv)
    all_goals simp_all
  | x :: y :: z :: w =>
    simp only [utf8Step, step2, step3, step4] at h
    (repeat' split at h) <;> (try (simp at h; done))
    all_goals (obtain rfl := U8.err.inj h)
    all_goals simp at hv
    all_goals (try subst hv)
    all_goals (try (rcases hv with rfl | rfl))
    all_goals simp_all

theorem step_cont_stop {b : Nat} {t : List Nat} (h : utf8Step (b :: t) = .stop) :
    ∀ x ∈ t, isCont x = true := by
  intro v hv
  match t with
  | [] => simp at hv
  | [x] =>
    simp only [utf8Step, step2] at h
    (repeat' split at h) <;> (try (simp at h; done))
    all_goals simp at hv
    all_goals subst hv
    all_goals simp_all
  | [x, y] =>
    simp only [utf8Step, step2, step3] at h
    (repeat' split at h) <;> (try (simp at h; done))
    all_goals simp at hv
    all_goals (rcases hv with rfl | rfl)
    all_goals simp_all
  | x :: y :: z :: w =>
    simp only [utf8Step, step2, step3, step4] at h
    (repeat' split at h) <;> simp at h

theorem step_of_cont {x : Nat} (t : List Nat) (h : isCont x = true) : utf8Step (x :: t) = .err 1 := by
  simp only [isCont, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [utf8Step]
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]

/-- With `surrogateescape`, a run of continuation bytes is escaped one byte per round. -/
theorem escape_run : ∀ (L f pos : Nat) (rest out : List Nat), (∀ x ∈ rest.take L, isCont x = true) →
    L ≤ rest.length → L ≤ f →
    exLoop true false f pos rest out =
      exLoop true false (f - L) (pos + L) (rest.drop L) (out ++ (rest.take L).map (0xDC00 + ·)) := by
  intro L
  induction L with
  | zero => intros; simp
  | succ L ih =>
    intro f pos rest out hc hl hf
    match rest, f with
    | [], _ => simp at hl
    | x :: t, f + 1 =>
      have hx : isCont x = true := hc x (by simp)
      simp only [exLoop, step_of_cont t hx]
      simp only [Nat.one_ne_zero, false_and, if_false, if_true, List.drop_succ_cons, List.drop_zero,
        List.headD_cons]
      rw [ih f (pos + 1) t (out ++ [0xDC00 + x]) (fun y hy => hc y (by simp [hy]))
        (by simp at hl; omega) (by omega)]
      simp only [List.take_succ_cons, List.map_cons, List.drop_succ_cons, List.append_assoc,
        List.singleton_append]
      rw [show f + 1 - (L + 1) = f - L by omega, show pos + 1 + L = pos + (L + 1) by omega]

/-! ## `surrogateescape` against `bytes.decode('utf-8', 'surrogateescape')` -/

theorem map_dc (l : List Nat) : l.map (· + 0xdc00) = l.map (0xDC00 + ·) := by
  apply List.map_congr_left; intro x _; omega

theorem se_twin (b : Bytes) (hv : Bytes.Valid b) :
    ∀ (fuel pos f : Nat) (out : Str), pos ≤ b.length → b.length - pos < fuel → b.length - pos < f →
      ∃ t, utf8DecodeLoopX (.std .surrogateescape) false fuel b [] pos (b.drop pos) out =
          .ok (out ++ t, b.length) ∧
        exLoop true false f pos (b.drop pos) out = some (.ok (out ++ t)) := by
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro pos f out hp hfu hf
    have hvr : Bytes.Valid (b.drop pos) := fun x hx => hv x (List.mem_of_mem_drop hx)
    have hlen : (b.drop pos).length = b.length - pos := List.length_drop ..
    generalize hrest : b.drop pos = rest at hvr hlen
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    -- resuming after `L` bytes: both loops are at `pos + L` with the same text
    have resume : ∀ (L g : Nat) (w : Str), 1 ≤ L → L ≤ rest.length → b.length - (pos + L) < g →
        ∃ t, utf8DecodeLoopX (.std .surrogateescape) false fuel b [] (pos + L) (rest.drop L) (out ++ w) =
            .ok (out ++ w ++ t, b.length) ∧
          exLoop true false g (pos + L) (rest.drop L) (out ++ w) = some (.ok (out ++ w ++ t)) := by
      intro L g w h1 h2 h3
      have hd : rest.drop L = b.drop (pos + L) := by rw [← hrest, List.drop_drop]
      rw [hd]
      exact ih (pos + L) g (out ++ w) (by omega) (by omega) h3
    cases rest with
    | nil =>
      refine ⟨[], ?_, ?_⟩
      · simp only [utf8DecodeLoopX, List.append_nil]
        simp only [List.length_nil] at hlen
        congr 2; omega
      · simp [exLoop, utf8Step]
    | cons b0 tl =>
      have hl : (b0 :: tl).length = b.length - pos := hlen
      cases hst : utf8Step (b0 :: tl) with
      | char c n =>
        obtain ⟨n1, n2⟩ := step_char_len hst
        obtain ⟨t, e1, e2⟩ := resume n f [c] n1 n2 (by omega)
        refine ⟨c :: t, ?_, ?_⟩
        · simp only [utf8DecodeLoopX, hst]; rw [e1]; simp
        · simp only [exLoop, hst]; rw [e2]; simp
      | stop =>
        have hc := step_cont_stop hst
        have er := escape_run tl.length f (pos + 1) tl (out ++ [0xDC00 + b0])
          (fun x hx => hc x (List.mem_of_mem_take hx)) (Nat.le_refl _) (by simp at hl; omega)
        obtain ⟨t, e1, e2⟩ := resume (tl.length + 1) (f - tl.length) ((b0 :: tl).map (0xDC00 + ·))
          (by omega) (by simp) (by simp at hl ⊢; omega)
        have hbl : b.length = pos + (tl.length + 1) := by simp at hl; omega
        refine ⟨(b0 :: tl).map (0xDC00 + ·) ++ t, ?_, ?_⟩
        · simp only [utf8DecodeLoopX, hst, Bool.false_eq_true, if_false]
          rw [show b.length - pos = tl.length + 1 by omega, List.take_of_length_le (by simp), map_dc]
          conv => lhs; rw [show b.length = pos + (tl.length + 1) from hbl]
          rw [e1]; simp [List.append_assoc]
        · simp only [exLoop, hst]
          simp only [List.cons_ne_nil, and_false, if_false, if_true, List.drop_succ_cons,
            List.drop_zero, List.headD_cons]
          rw [er, List.take_of_length_le (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _)]
          rw [List.drop_of_length_le (by simp)] at e2
          rw [show pos + 1 + tl.length = pos + (tl.length + 1) by omega]
          simp only [List.map_cons, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at e2 ⊢
          rw [e2]
      | err k =>
        have hc := step_cont_err hst
        rcases step_err_spec hvr hst with ⟨rfl, hms⟩ | ⟨hk2, hms, hkl⟩
        · obtain ⟨t, e1, e2⟩ := resume 1 f [0xDC00 + b0] (Nat.le_refl _) (by simp) (show b.length - (pos + 1) < f by simp at hl; omega)
          refine ⟨(0xDC00 + b0) :: t, ?_, ?_⟩
          · simp only [utf8DecodeLoopX, hst]
            simp only [Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero, List.map_cons,
              List.map_nil]
            rw [show b0 + 0xdc00 = 0xDC00 + b0 by omega, e1]; simp
          · simp only [exLoop, hst]
            simp only [Nat.one_ne_zero, false_and, if_false, if_true, List.drop_succ_cons,
              List.drop_zero, List.headD_cons]
            simp only [List.drop_succ_cons, List.drop_zero] at e2
            rw [e2]; simp
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          simp only [Nat.add_sub_cancel] at hc
          simp only [List.length_cons] at hkl
          have er := escape_run j f (pos + 1) tl (out ++ [0xDC00 + b0])
            (fun x hx => hc x hx) (by omega) (by simp at hl; omega)
          obtain ⟨t, e1, e2⟩ := resume (j + 1) (f - j) ((b0 :: tl.take j).map (0xDC00 + ·))
            (by omega) (by simp; omega) (by simp at hl; omega)
          refine ⟨(b0 :: tl.take j).map (0xDC00 + ·) ++ t, ?_, ?_⟩
          · simp only [utf8DecodeLoopX, hst]
            rw [if_neg (by simp)]
            rw [show pos + (j + 2) - 1 - pos = j + 1 by omega, List.take_succ_cons, map_dc,
              show pos + (j + 2) - 1 = pos + (j + 1) by omega, e1]
            simp [List.append_assoc]
          · simp only [exLoop, hst]
            simp only [show j + 2 ≠ 0 by omega, false_and, if_false, if_true, List.drop_succ_cons,
              List.drop_zero, List.headD_cons]
            rw [er, show pos + 1 + j = pos + (j + 1) by omega]
            simp only [List.drop_succ_cons, List.map_cons, List.append_assoc, List.cons_append,
              List.singleton_append, List.nil_append] at e2 ⊢
            rw [e2]

/-! ## `strict` against Table 3-7 -/

theorem strict_exact : ∀ (f pos : Nat) (rest : List Nat) (out : Str), Bytes.Valid rest →
    rest.length < f →
    ∃ s r, Scalar s ∧ rest = s.flatMap specUtf8 ++ r ∧ (∀ k, wfSeq (r.take k) = false) ∧
      exLoop false false f pos rest out =
        some (match bad8 true r with
          | none => .ok (out ++ s)
          | some (reason, _) => .decodeError (pos + rest.length - r.length) reason) := by
  intro f
  induction f with
  | zero => intros; omega
  | succ f ih =>
    intro pos rest out hv hf
    have hsc0 : Scalar ([] : Str) := ⟨fun x hx => by simp at hx, fun x hx => by simp at hx⟩
    cases rest with
    | nil =>
      refine ⟨[], [], hsc0, by simp, fun k => by simp [wfSeq, table37], ?_⟩
      simp [exLoop, utf8Step, bad8]
    | cons b0 tl =>
      cases hst : utf8Step (b0 :: tl) with
      | char c n =>
        obtain ⟨⟨hc1, hc2⟩, htk⟩ := step_char_spec hv hst
        obtain ⟨n1, n2⟩ := step_char_len hst
        obtain ⟨s, r, hs, hsr, hno, heq⟩ := ih (pos + n) ((b0 :: tl).drop n) (out ++ [c])
          (fun x hx => hv x (List.mem_of_mem_drop hx)) (by simp at hf ⊢; omega)
        refine ⟨c :: s, r, ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_, hno, ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact hc1
          · exact hs.1 x hx
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact hc2
          · exact hs.2 x hx
        · rw [List.flatMap_cons, List.append_assoc, ← hsr, ← htk, List.take_append_drop]
        · simp only [exLoop, hst]
          rw [heq]
          cases bad8 true r with
          | none => simp
          | some p =>
            obtain ⟨reason, _⟩ := p
            simp only [List.length_drop, Option.some.injEq, ExRes.decodeError.injEq, and_true]
            omega
      | stop =>
        have hms := step_stop_spec hv (by simp) hst
        refine ⟨[], b0 :: tl, hsc0, by simp, step_noseq (fun c n h => by rw [hst] at h; cases h), ?_⟩
        rw [bad8_stop hms (by simp)]
        simp [exLoop, hst, exReason]
      | err k =>
        have hns := step_noseq (r := b0 :: tl) (fun c n h => by rw [hst] at h; cases h)
        refine ⟨[], b0 :: tl, hsc0, by simp, hns, ?_⟩
        rcases step_err_spec hv hst with ⟨rfl, hms⟩ | ⟨hk2, hms, hkl⟩
        · rw [bad8_start hms (by simp)]
          simp [exLoop, hst, exReason]
        · rw [bad8_cont (by omega) (by omega)]
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          simp [exLoop, hst, exReason]

/-- `_Py_DecodeUTF8Ex` and `_Py_DecodeUTF8_surrogateescape`, for every byte string:
* an error handler other than strict, surrogateescape and surrogatepass returns -3;
* above `PY_SSIZE_T_MAX / sizeof(wchar_t) - 1` bytes it returns -1 (and the wrapper NULL with
  `*wlen = (size_t)-1`);
* strict: `s` is the longest prefix that is UTF-8 (Table 3-6) of scalar values and no prefix of
  the rest is a sequence of Table 3-7; the result is `s` when nothing is left, and otherwise -2
  with `*wlen` the byte offset of the rest and `*reason` what Table 3-7 says there (`bad8` with
  `final`: invalid start byte, invalid continuation byte over the maximal subpart, unexpected end of
  data);
* surrogateescape (and `_Py_DecodeUTF8_surrogateescape`): the result is exactly what
  `bytes.decode('utf-8', 'surrogateescape')` returns, though this loop escapes one byte per round
  where the codec escapes the whole maximal subpart. -/
def PyDecodeUtf8ExSpec : Prop :=
  ∀ b : Bytes, Bytes.Valid b →
    pyDecodeUtf8Ex b .other = some .unsupported ∧
    (pySsizeMax / 4 - 1 < b.length →
      (∀ e, e ≠ .other → pyDecodeUtf8Ex b e = some .noMemory) ∧
      pyDecodeUtf8Surrogateescape b = some (.inr (2 ^ 64 - 1))) ∧
    (b.length ≤ pySsizeMax / 4 - 1 →
      (∃ s rest, Scalar s ∧ b = s.flatMap specUtf8 ++ rest ∧ (∀ k, wfSeq (rest.take k) = false) ∧
        pyDecodeUtf8Ex b .strict = some (match bad8 true rest with
          | none => .ok s
          | some (reason, _) => .decodeError (b.length - rest.length) reason)) ∧
      ∀ fuel, b.length < fuel → ∃ t,
        utf8DecodeX b (.std .surrogateescape) false fuel = .ok (t, b.length) ∧
        pyDecodeUtf8Ex b .surrogateescape = some (.ok t) ∧
        pyDecodeUtf8Surrogateescape b = some (.inl t))

theorem pyDecodeUtf8ExSpec_proven : PyDecodeUtf8ExSpec := by
  intro b hv
  refine ⟨rfl, fun hbig => ⟨fun e he => ?_, ?_⟩, fun hsmall => ⟨?_, fun fuel hfuel => ?_⟩⟩
  · cases e with
    | other => exact absurd rfl he
    | _ => simp [pyDecodeUtf8Ex, hbig]
  · simp [pyDecodeUtf8Surrogateescape, pyDecodeUtf8Ex, hbig]
  · obtain ⟨s, r, hs, hsr, hno, heq⟩ := strict_exact (b.length + 1) 0 b [] hv (by omega)
    refine ⟨s, r, hs, hsr, hno, ?_⟩
    simp only [pyDecodeUtf8Ex, Nat.not_lt.2 hsmall, if_false, heq, Nat.zero_add, List.nil_append]
  · obtain ⟨t, e1, e2⟩ := se_twin b hv fuel 0 (b.length + 1) [] (Nat.zero_le _) (by omega) (by omega)
    simp only [List.drop_zero, List.nil_append] at e1 e2
    refine ⟨t, e1, ?_, ?_⟩
    · simp only [pyDecodeUtf8Ex, Nat.not_lt.2 hsmall, if_false, e2]
    · simp only [pyDecodeUtf8Surrogateescape, pyDecodeUtf8Ex, Nat.not_lt.2 hsmall, if_false, e2]

/-- `_Py_DecodeUTF8Ex` with surrogatepass agrees with `bytes.decode('utf-8', 'surrogatepass')`
wherever it succeeds. Refuted: the three-byte test at :5534-5538 (branch :5534-5543) checks only the bit patterns
`1110xxxx 10xxxxxx 10xxxxxx`, so it also accepts the overlong forms `E0 80..9F xx` that
`utf8_decode` refused, and decodes `E0 81 81` to 'A' and `E0 80 80` to NUL, where the codec's
surrogatepass handler (Python/codecs.c, which checks for a surrogate) raises. -/
def Utf8ExSurrogatepassTwin : Prop :=
  ∀ (b : Bytes) (t : Str), Bytes.Valid b → b.length ≤ pySsizeMax / 4 - 1 →
    pyDecodeUtf8Ex b .surrogatepass = some (.ok t) →
    ∀ fuel, b.length < fuel → utf8DecodeX b (.std .surrogatepass) false fuel = .ok (t, b.length)

theorem utf8ExSurrogatepassTwin_refuted : ¬ Utf8ExSurrogatepassTwin := by
  intro h
  have e := h [0xE0, 0x81, 0x81] [0x41] (by intro x hx; simp at hx; omega) (by decide) (by decide) 4 (by decide)
  have k : (utf8DecodeX [0xE0, 0x81, 0x81] (.std .surrogatepass) false 4).toBool = false := by
    decide
  rw [e] at k
  simp [Except.toBool] at k

end PyLean.UnicodeObj.Utf8Ex
