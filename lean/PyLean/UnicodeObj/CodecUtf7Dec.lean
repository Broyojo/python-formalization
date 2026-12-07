import PyLean.UnicodeObj.CodecUtf7Lemmas

/-!
What `PyUnicode_DecodeUTF7Stateful` (Objects/unicodeobject.c:4625-4819, CPython 3.15.2) computes,
for every byte string, every `final` flag and every error handler, against the RFC 2152 reading
`u7Spec` of CodecUtf7Spec.lean.

The mirror is `utf7LoopX` (CodecCallback.lean) over `u7Step` (CodecUtf7.lean), and `utf7DecodeX`
runs it from the start of the input with an empty history. `u7Run` is the same loop started at any
position `q` of any input with the state of a fresh call (`{}`), which is where the decoder is
after an error handler returns: every error leaves the shift (`inShift = 0`, :4697, or never in
one), and outside a shift the rest of the state is not read before the next `+` sets it
(`loop_irrel`).
-/

namespace PyLean.UnicodeObj

open PyLean

/-- `PyUnicode_DecodeUTF7Stateful`'s `return state` part, unicodeobject.c:4782-4802: with
`consumed` (final = false) and in a shift, the output is cut back to `shiftOutStart` and
`*consumed` is `startinpos`; otherwise the output and the position. -/
def u7Finish (final : Bool) : Py (Str × U7 × Nat) → Py (Str × Nat)
  | .error e => .error e
  | .ok (out, st, pos) =>
    if !final && st.inShift then .ok (out.take st.shiftOutStart, st.startinpos) else .ok (out, pos)

theorem utf7DecodeX_eq (input : Bytes) (H : DH) (final : Bool) (fuel : Nat) :
    utf7DecodeX input H final fuel =
      if input.isEmpty then .ok ([], 0)
      else u7Finish final (utf7LoopX H (!final) input.length fuel input [] 0 input {} []) := by
  unfold utf7DecodeX
  split
  · rfl
  · cases utf7LoopX H (!final) input.length fuel input [] 0 input {} [] with
    | error e => rfl
    | ok r => obtain ⟨out, st, pos⟩ := r; rfl

/-- The decoder's loop from position `q` of `input`, in the state of a fresh call. -/
def u7Run (H : DH) (final : Bool) (size : Nat) (fuel : Nat) (input : Bytes) (hist : List DecView) (q : Nat)
    (out : Str) : Py (Str × Nat) :=
  u7Finish final (utf7LoopX H (!final) size fuel input hist q (input.drop q) {} out)

/-- One call of the error handler, `unicode_decode_call_errorhandler_writer` (:4741-4745 and
:4766-4772), and the decoding that goes on where it says, on the object it leaves. -/
def u7Resume (H : DH) (final : Bool) (size : Nat) (fuel : Nat) (input : Bytes) (hist : List DecView)
    (reason : String) (start stop : Nat) (out : Str) : Py (Str × Nat) :=
  match handlerStep H "utf7" .unknown reason input hist start stop with
  | .error e => .error e
  | .ok (hist', input', rep, newpos) => u7Run H final size fuel input' hist' newpos (out ++ rep)

/-- The result that `u7Spec` predicts: the text and the bytes consumed, or the handler called
at the first error and the decoding that goes on from there. -/
def U7Out (H : DH) (final : Bool) (size : Nat) (fuel : Nat) (input : Bytes) (hist : List DecView) (out : Str) :
    U7Res → Py (Str × Nat)
  | .done o n => .ok (out ++ o, n)
  | .err o s e r =>
    u7Resume H final size fuel input hist r s (if r = "unterminated shift sequence" then size else e) (out ++ o)

theorem U7Out_prepend (H : DH) (final : Bool) (size : Nat) (fuel : Nat) (input : Bytes) (hist : List DecView)
    (out w : Str) (r : U7Res) :
    U7Out H final size fuel input hist out (r.prepend w) = U7Out H final size fuel input hist (out ++ w) r := by
  cases r <;> simp [U7Res.prepend, U7Out, List.append_assoc]

/-! ## Outside a shift -/

theorem stOf_nil (p o : Nat) :
    stOf p o [] = ⟨true, 0, 0, 0, p, o⟩ := rfl

/-- One round outside a shift. -/
theorem step_noshift (st : U7) (h : st.inShift = false) (pos ol ch : Nat) (next : Option Nat) :
    u7Step st pos ol ch next =
      if ch = 43 then
        if next = some 45 then .go [43] 2 { st with startinpos := pos }
        else if next.map isB64 = some false then
          .fail "ill-formed sequence" 2 { st with startinpos := pos }
        else .go [] 1 (stOf pos ol [])
      else if ch ≤ 127 then .go [ch] 1 st
      else .fail "unexpected special character" 1 { st with startinpos := pos } := by
  obtain ⟨i, a, b, c, d, e⟩ := st
  simp only at h
  subst h
  unfold u7Step decodeDirect
  by_cases hc : ch = 43
  · subst hc
    cases next with
    | none => simp [stOf_nil]
    | some n =>
      by_cases hn : n = 45
      · subst hn; simp
      · have hn' : (some n = some 45) = False := by simp [hn]
        cases hb : isB64 n
        · have : isBase64 n = false := by rw [isBase64_eq]; exact hb
          simp [hn, this, hb]
        · have : isBase64 n = true := by rw [isBase64_eq]; exact hb
          simp [hn, this, hb, stOf_nil]
  · simp [hc]

/-- Outside a shift, the rest of the state does not matter. -/
theorem loop_irrel (H : DH) (final : Bool) (size : Nat) : ∀ (fuel : Nat) (input : Bytes) (hist : List DecView)
    (pos : Nat) (rest : List Nat) (st1 st2 : U7) (out : Str),
    st1.inShift = false → st2.inShift = false →
    u7Finish final (utf7LoopX H (!final) size fuel input hist pos rest st1 out) =
      u7Finish final (utf7LoopX H (!final) size fuel input hist pos rest st2 out) := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ f ih =>
    intro input hist pos rest st1 st2 out h1 h2
    cases rest with
    | nil => simp [utf7LoopX, h1, h2, u7Finish]
    | cons ch t =>
      simp only [utf7LoopX]
      rw [step_noshift st1 h1, step_noshift st2 h2]
      by_cases hc : ch = 43
      · simp only [hc, if_true]
        by_cases ha : t.head? = some 45
        · simp only [ha, if_true]; exact ih _ _ _ _ _ _ _ (by simp [h1]) (by simp [h2])
        · simp only [ha, if_false]
          by_cases hb : t.head?.map isB64 = some false
          · simp only [hb, if_true, u7HandlerX]
            cases handlerStep H "utf7" .unknown "ill-formed sequence" input hist pos (pos + 2) with
            | error e => rfl
            | ok r =>
              obtain ⟨hist', input', rep, newpos⟩ := r
              exact ih _ _ _ _ _ _ _ (by simp [h1]) (by simp [h2])
          · simp only [hb, if_false]
      · simp only [hc, if_false]
        by_cases hd : ch ≤ 127
        · simp only [hd, if_true]; exact ih _ _ _ _ _ _ _ h1 h2
        · simp only [hd, if_false, u7HandlerX]
          cases handlerStep H "utf7" .unknown "unexpected special character" input hist pos (pos + 1) with
          | error e => rfl
          | ok r =>
            obtain ⟨hist', input', rep, newpos⟩ := r
            exact ih _ _ _ _ _ _ _ (by simp [h1]) (by simp [h2])

/-! ## Inside a shift -/

/-- A run of base64 characters, one round each. -/
theorem run_go (H : DH) (cons : Bool) (size : Nat) (input : Bytes) (hist : List DecView) (p o : Nat) :
    ∀ (suf pre rest2 : List Nat) (pos fuel : Nat) (out0 : Str), (∀ x ∈ suf, isB64 x = true) →
      utf7LoopX H cons size fuel input hist pos (suf ++ rest2) (stOf p o pre)
          (out0 ++ (pairUp (runUnits pre)).1) =
        utf7LoopX H cons size (fuel - suf.length) input hist (pos + suf.length) rest2
          (stOf p o (pre ++ suf)) (out0 ++ (pairUp (runUnits (pre ++ suf))).1) := by
  intro suf
  induction suf with
  | nil => intros; simp
  | cons x suf ih =>
    intro pre rest2 pos fuel out0 hall
    have hx : isB64 x = true := hall x (by simp)
    obtain ⟨W, hW, hc⟩ := base64_step p o pre x hx
    cases fuel with
    | zero => simp [utf7LoopX]
    | succ f =>
      have hstep : ∀ ol nx, u7Step (stOf p o pre) pos ol x nx = .go W 1 (stOf p o (pre ++ [x])) := by
        intro ol nx
        unfold u7Step
        rw [show (stOf p o pre).inShift = true from rfl, isBase64_eq, hx]
        exact hW
      simp only [List.cons_append, utf7LoopX]
      rw [hstep]
      simp only [List.drop_succ_cons, List.drop_zero, List.append_assoc]
      rw [← hc]
      have := ih (pre ++ [x]) rest2 (pos + 1) f out0 (fun y hy => hall y (by simp [hy]))
      rw [this]
      simp only [List.length_cons, List.append_assoc, List.singleton_append]
      congr 1 <;> omega

/-- After the run, the bits and the pending surrogate are the spec's. -/
theorem stOf_cond (p o : Nat) (run : List Nat) :
    ((stOf p o run).surrogate != 0 || decide ((stOf p o run).base64bits ≥ 6) ||
      (decide ((stOf p o run).base64bits > 0) && (stOf p o run).base64buffer != 0)) =
    ((pairUp (runUnits run)).2.isSome || !runPadOk run) := by
  simp only [stOf, runPadOk]
  cases hp : (pairUp (runUnits run)).2 with
  | none =>
    simp only [Option.getD_none, Option.isSome_none]
    by_cases h6 : runLeft run < 6
    · by_cases h0 : runLeft run = 0
      · simp [h0]
      · have h0' : 0 < runLeft run := by omega
        have h6n : ¬ 6 ≤ runLeft run := by omega
        have e1 : (runLeft run == 0) = false := by simpa using h0
        by_cases hv : runValue run % 2 ^ runLeft run = 0
        · simp [h6, h6n, h0, h0', hv]
        · have e2 : (runValue run % 2 ^ runLeft run == 0) = false := by simpa using hv
          simp only [bne, e1, e2, h6n, decide_false, Bool.false_or, Bool.not_false, Bool.and_self]
          simp [h0', h6]
    · have h6' : 6 ≤ runLeft run := by omega
      simp [h6, h6']
  | some h =>
    have := pend_ne_zero hp
    simp [this]

theorem dropWhile_head {p : Nat → Bool} : ∀ {l : List Nat} {t0 : Nat} {r : List Nat},
    l.dropWhile p = t0 :: r → p t0 = false := by
  intro l
  induction l with
  | nil => intro t0 r h; simp at h
  | cons a l ih =>
    intro t0 r h
    simp only [List.dropWhile] at h
    cases hp : p a
    · simp [hp] at h; rw [← h.1]; exact hp
    · simp [hp] at h; exact ih h

theorem u7_drop_after {b l1 l2 : List Nat} {pos : Nat} (h : l1 ++ l2 = b.drop pos) :
    l2 = b.drop (pos + l1.length) := by
  rw [← List.drop_drop, ← h]; simp

theorem u7_takeWhile_all (p : Nat → Bool) : ∀ (l : List Nat), ∀ x ∈ l.takeWhile p, p x = true := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    simp only [List.takeWhile] at hx
    cases hp : p a
    · simp [hp] at hx
    · simp [hp] at hx
      rcases hx with h | h
      · subst h; exact hp
      · exact ih x h

/-- The leaving round: what `u7Leave` gives after a run, as the spec says it. -/
theorem leave_text (p o : Nat) (run : List Nat) (t0 : Nat) (ht0 : isB64 t0 = false) :
    (if (stOf p o run).surrogate != 0 && decodeDirect t0 then [(stOf p o run).surrogate] else []) =
      (runText run t0).drop (pairUp (runUnits run)).1.length := by
  have h43 : t0 ≠ 43 := by intro h; subst h; simp [isB64, b64Alphabet] at ht0
  unfold runText stOf decodeDirect
  simp only [List.drop_left']
  cases hp : (pairUp (runUnits run)).2 with
  | none => simp
  | some h =>
    have := pend_ne_zero hp
    by_cases ht : t0 ≤ 127 <;> simp [this, ht, h43]

theorem leave_text' (p o : Nat) (run : List Nat) (t0 : Nat) (ht0 : isB64 t0 = false) :
    (pairUp (runUnits run)).1 ++
      (if (stOf p o run).surrogate != 0 && decodeDirect t0 then [(stOf p o run).surrogate] else []) =
      runText run t0 := by
  rw [leave_text p o run t0 ht0]
  unfold runText
  simp

theorem cs_nil : (pairUp (runUnits [])).1 = [] := rfl

theorem leave_pad (p o : Nat) (run : List Nat) (h6 : ¬ (stOf p o run).base64bits ≥ 6) :
    ((stOf p o run).base64bits > 0 ∧ ((stOf p o run).base64buffer != 0) = true) ↔ runPadOk run = false := by
  simp only [stOf] at h6 ⊢
  simp only [runPadOk]
  have h6' : runLeft run < 6 := by omega
  by_cases h0 : runLeft run = 0
  · simp [h0]
  · by_cases hv : runValue run % 2 ^ runLeft run = 0
    · simp [hv, h6']
    · have e1 : (runLeft run == 0) = false := by simpa using h0
      have e2 : (runValue run % 2 ^ runLeft run == 0) = false := by simpa using hv
      simp [bne, e1, e2, h6']; omega

/-- The reasons other than the end of the input, and that one, for `U7Out`'s choice of end. -/
theorem u7rs :
    ("ill-formed sequence" = "unterminated shift sequence") = False ∧
    ("partial character in shift sequence" = "unterminated shift sequence") = False ∧
    ("non-zero padding bits in shift sequence" = "unterminated shift sequence") = False ∧
    ("unexpected special character" = "unterminated shift sequence") = False ∧
    (("unterminated shift sequence" = "unterminated shift sequence") = True) := by
  refine ⟨eq_false (by decide), eq_false (by decide), eq_false (by decide), eq_false (by decide), eq_self _⟩

/-- The decoder from any position outside a shift is `u7Spec` of what is left: the text and the
bytes consumed, or the first error's handler call and what follows it. `k` is the number of rounds
used before that call. -/
theorem u7_main (H : DH) (final : Bool) (size : Nat) (b : Bytes) : ∀ (N pos : Nat) (rest : List Nat) (st : U7)
    (out : Str) (hist : List DecView) (fuel : Nat),
    rest.length ≤ N → rest = b.drop pos → st.inShift = false → 2 * rest.length + 2 ≤ fuel →
    ∃ k, k ≤ 2 * rest.length + 1 ∧
      u7Finish final (utf7LoopX H (!final) size fuel b hist pos rest st out) =
        U7Out H final size (fuel - k) b hist out (u7Spec final pos rest) := by
  intro N
  induction N with
  | zero =>
    intro pos rest st out hist fuel hl hr hs hf
    cases rest with
    | nil =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      refine ⟨0, by omega, ?_⟩
      simp [utf7LoopX, hs, u7Finish, u7Spec, U7Out]
    | cons => simp at hl
  | succ N ih =>
    intro pos rest st out hist fuel hl hr hs hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases rest with
    | nil =>
      refine ⟨0, by omega, ?_⟩
      simp [utf7LoopX, hs, u7Finish, u7Spec, U7Out]
    | cons c t =>
      simp only [List.length_cons] at hl hf
      simp only [utf7LoopX]
      rw [step_noshift st hs, u7Spec]
      by_cases hc : c = 43
      · subst hc
        simp only [if_true]
        by_cases ha : t.head? = some 45
        · -- "+-"
          simp only [ha, if_true]
          obtain ⟨t', rfl⟩ : ∃ t', t = 45 :: t' := by
            cases t with
            | nil => simp at ha
            | cons d t' => simp at ha; exact ⟨t', by rw [ha]⟩
          have hr' : t' = b.drop (pos + 2) := u7_drop_after (l1 := [43, 45]) (by simpa using hr)
          obtain ⟨k, hk, he⟩ := ih (pos + 2) t' { st with startinpos := pos } (out ++ [43]) hist f
            (by simp at hl; omega) hr' (by simp [hs]) (by simp at hf; omega)
          refine ⟨k + 1, by simp; omega, ?_⟩
          simp only [List.drop_succ_cons, List.drop_zero]
          rw [he, U7Out_prepend, show f + 1 - (k + 1) = f - k by omega]
        · simp only [ha, if_false]
          by_cases hb : t.head?.map isB64 = some false
          · -- "ill-formed sequence"
            simp only [hb, if_true, u7HandlerX]
            refine ⟨1, by omega, ?_⟩
            simp only [U7Out, u7Resume, u7rs, ite_true, ite_false, List.append_nil, show f + 1 - 1 = f by omega]
            cases handlerStep H "utf7" .unknown "ill-formed sequence" b hist pos (pos + 2) with
            | error e => rfl
            | ok r =>
              obtain ⟨hist', input', rep, newpos⟩ := r
              simp only [u7Run]
              exact loop_irrel H final size _ _ _ _ _ _ _ _ (by simp [hs]) (by rfl)
          · -- a shift
            simp only [hb, if_false, List.drop_succ_cons, List.drop_zero, List.append_nil]
            have hlen : t.length = (t.takeWhile isB64).length + (t.dropWhile isB64).length := by
              rw [← List.length_append, List.takeWhile_append_dropWhile]
            have hrun := run_go H (!final) size b hist pos out.length (t.takeWhile isB64) [] (t.dropWhile isB64)
              (pos + 1) f out (u7_takeWhile_all _ _)
            rw [List.takeWhile_append_dropWhile, cs_nil, List.append_nil, List.nil_append] at hrun
            rw [hrun]
            have hdrop : t.dropWhile isB64 = b.drop (pos + 1 + (t.takeWhile isB64).length) := by
              have := u7_drop_after (l1 := 43 :: t.takeWhile isB64) (l2 := t.dropWhile isB64) (b := b) (pos := pos)
                (by rw [← hr]; simp [List.takeWhile_append_dropWhile])
              simpa [Nat.add_assoc, Nat.add_comm 1] using this
            generalize hn : (t.takeWhile isB64).length = n at hlen hdrop
            have hb1 : n + 2 ≤ 2 * (43 :: t).length + 1 := by simp only [List.length_cons]; omega
            obtain ⟨g, hg⟩ : ∃ g, f - n = g + 1 := ⟨f - n - 1, by omega⟩
            rw [hg]
            split
            · -- the input ends in the shift
              rename_i heq
              rw [heq] at hlen hdrop ⊢
              have hbl : b.length = pos + 1 + n := by
                have h1 := congrArg List.length hdrop
                have h2 := congrArg List.length hr
                simp at h1 h2 hlen; omega
              cases final with
              | false =>
                refine ⟨n + 2, hb1, ?_⟩
                simp [utf7LoopX, u7Finish, stOf, U7Out]
              | true =>
                simp only [utf7LoopX, Bool.not_true, Bool.not_false, Bool.and_true,
                  show (stOf pos out.length (t.takeWhile isB64)).inShift = true from rfl, if_true]
                rw [stOf_cond]
                refine ⟨n + 2, hb1, ?_⟩
                by_cases hcond : ((pairUp (runUnits (t.takeWhile isB64))).2.isSome || !runPadOk (t.takeWhile isB64)) = true
                · simp only [hcond, if_true, Bool.not_true, Bool.false_eq_true, if_false, U7Out, u7Resume, u7rs, ite_true, ite_false,
                    u7HandlerX, hbl, hn]
                  rw [show f + 1 - (n + 2) = g by omega]
                  simp only [show (stOf pos out.length (t.takeWhile isB64)).startinpos = pos from rfl]
                  cases handlerStep H "utf7" .unknown "unterminated shift sequence" b hist pos size with
                  | error e => rfl
                  | ok r =>
                    obtain ⟨hist', input', rep, newpos⟩ := r
                    simp only [u7Run]
                    exact loop_irrel H true size _ _ _ _ _ _ _ _ (by rfl) (by rfl)
                · simp only [hcond, Bool.false_eq_true, if_false, U7Out, u7Finish, Bool.not_true,
                    Bool.false_and, hn]
            · -- a terminator
              rename_i t0 rest' heq
              rw [heq] at hlen hdrop ⊢
              have ht0 : isB64 t0 = false := dropWhile_head heq
              simp only [utf7LoopX]
              have hst : u7Step (stOf pos out.length (t.takeWhile isB64)) (pos + 1 + n)
                  (out ++ (pairUp (runUnits (t.takeWhile isB64))).1).length t0 rest'.head? =
                  u7Leave (stOf pos out.length (t.takeWhile isB64)) t0 := by
                unfold u7Step
                rw [show (stOf pos out.length (t.takeWhile isB64)).inShift = true from rfl, isBase64_eq, ht0]
                rfl
              rw [hst]
              unfold u7Leave
              by_cases h6 : (stOf pos out.length (t.takeWhile isB64)).base64bits ≥ 6
              · have h6' : 6 ≤ runLeft (t.takeWhile isB64) := h6
                simp only [h6, if_true, h6', U7Out, u7Resume, u7rs, ite_true, ite_false, u7HandlerX, hn]
                refine ⟨n + 2, hb1, ?_⟩
                rw [show f + 1 - (n + 2) = g by omega]
                try rw [show pos + 1 + n + 1 = pos + n + 2 by omega]
                rw [show (stOf pos out.length (t.takeWhile isB64)).startinpos = pos from rfl]
                cases handlerStep H "utf7" .unknown "partial character in shift sequence" b hist pos
                    (pos + n + 2) with
                | error e => rfl
                | ok r =>
                  obtain ⟨hist', input', rep, newpos⟩ := r
                  simp only [u7Run]
                  exact loop_irrel H final size _ _ _ _ _ _ _ _ (by rfl) (by rfl)
              · have h6' : ¬ 6 ≤ runLeft (t.takeWhile isB64) := h6
                simp only [h6, if_false, h6']
                by_cases hp : (stOf pos out.length (t.takeWhile isB64)).base64bits > 0 ∧
                    ((stOf pos out.length (t.takeWhile isB64)).base64buffer != 0) = true
                · have hp' := (leave_pad _ _ _ h6).1 hp
                  simp only [hp, and_self, ite_true, if_true, hp', Bool.not_false, U7Out, u7Resume, u7rs, ite_true, ite_false, u7HandlerX, hn]
                  refine ⟨n + 2, hb1, ?_⟩
                  rw [show f + 1 - (n + 2) = g by omega]
                  try rw [show pos + 1 + n + 1 = pos + n + 2 by omega]
                  rw [show (stOf pos out.length (t.takeWhile isB64)).startinpos = pos from rfl]
                  cases handlerStep H "utf7" .unknown "non-zero padding bits in shift sequence" b hist pos
                      (pos + n + 2) with
                  | error e => rfl
                  | ok r =>
                    obtain ⟨hist', input', rep, newpos⟩ := r
                    simp only [u7Run]
                    exact loop_irrel H final size _ _ _ _ _ _ _ _ (by rfl) (by rfl)
                · have hp' : runPadOk (t.takeWhile isB64) = true := by
                    cases h : runPadOk (t.takeWhile isB64)
                    · exact absurd ((leave_pad _ _ _ h6).2 h) hp
                    · rfl
                  simp only [hp, if_false, hp', Bool.not_true, Bool.false_eq_true]
                  rw [List.append_assoc, leave_text' _ _ _ _ ht0]
                  by_cases h45 : t0 = 45
                  · subst h45
                    simp only [if_true, beq_self_eq_true, List.drop_succ_cons, List.drop_zero]
                    have hr' : rest' = b.drop (pos + n + 2) := by
                      have := u7_drop_after (l1 := [45]) (l2 := rest') (b := b) (pos := pos + 1 + n)
                        (by rw [← hdrop]; rfl)
                      rw [show pos + n + 2 = pos + 1 + n + [45].length by simp; omega]; exact this
                    obtain ⟨k, hk, he⟩ := ih (pos + n + 2) rest' { { stOf pos out.length (t.takeWhile isB64) with inShift := false } with surrogate := 0 } (out ++ runText (t.takeWhile isB64) 45)
                      hist g (by simp only [List.length_cons] at hlen hl hf ⊢; omega) hr' rfl
                      (by simp only [List.length_cons] at hlen hl hf ⊢; omega)
                    refine ⟨n + 2 + k, by simp only [List.length_cons] at hlen hl hf hk ⊢; omega, ?_⟩
                    rw [show pos + 1 + n + 1 = pos + n + 2 by omega, he, U7Out_prepend,
                      show f + 1 - (n + 2 + k) = g - k by omega]
                  · have h45' : (t0 == 45) = false := by simpa using h45
                    simp only [h45, if_false, h45', Bool.false_eq_true, ite_false, List.drop_zero, Nat.add_zero]
                    have hr' : t0 :: rest' = b.drop (pos + n + 1) := by
                      rw [hdrop]; congr 1; omega
                    obtain ⟨k, hk, he⟩ := ih (pos + n + 1) (t0 :: rest') { { stOf pos out.length (t.takeWhile isB64) with inShift := false } with surrogate := 0 } (out ++ runText (t.takeWhile isB64) t0)
                      hist g (by simp only [List.length_cons] at hlen hl hf ⊢; omega) hr' rfl
                      (by simp only [List.length_cons] at hlen hl hf ⊢; omega)
                    refine ⟨n + 2 + k, by simp only [List.length_cons] at hlen hl hf hk ⊢; omega, ?_⟩
                    rw [show pos + 1 + n = pos + n + 1 by omega, he, U7Out_prepend,
                      show f + 1 - (n + 2 + k) = g - k by omega]
      · simp only [hc, if_false]
        by_cases hd : c ≤ 127
        · simp only [hd, if_true, List.drop_succ_cons, List.drop_zero]
          have hr' : t = b.drop (pos + 1) := u7_drop_after (l1 := [c]) (by simpa using hr)
          obtain ⟨k, hk, he⟩ := ih (pos + 1) t st (out ++ [c]) hist f (by omega) hr' hs (by omega)
          refine ⟨k + 1, by simp only [List.length_cons]; omega, ?_⟩
          rw [he, U7Out_prepend, show f + 1 - (k + 1) = f - k by omega]
        · simp only [hd, if_false, u7HandlerX]
          refine ⟨1, by omega, ?_⟩
          simp only [U7Out, u7Resume, u7rs, ite_true, ite_false, List.append_nil, show f + 1 - 1 = f by omega]
          cases handlerStep H "utf7" .unknown "unexpected special character" b hist pos (pos + 1) with
          | error e => rfl
          | ok r =>
            obtain ⟨hist', input', rep, newpos⟩ := r
            simp only [u7Run]
            exact loop_irrel H final size _ _ _ _ _ _ _ _ (by simp [hs]) (by rfl)

end PyLean.UnicodeObj
