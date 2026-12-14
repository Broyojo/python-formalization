import PyLean.PyGrammar.Lexer.TokPyDetect

/-!
The generators of `Lib/tokenize.py`: `_generate_tokens_from_c_tokenizer` (`:627-640`),
`generate_tokens` (`:501-507`) and `tokenize` (`:473-499`), by what their `k`-th `next()` does,
for every `_tokenize.TokenizerIter` (an abstract iterator that may raise at construction or at any
`next()`), every `readline` and every codec registry. `send`, `throw` and `close` are out of scope.
-/

namespace PyLean.PyGrammar.Lexer.TokPy

open PyLean PyLean.PyGrammar

/-- The `except SyntaxError` clause, `Lib/tokenize.py:636-640`: a non-`SyntaxError` passes
unchanged; a strict subclass is re-raised with its context suppressed; an exact `SyntaxError`
becomes `TokenError(_transform_msg(e.msg), (e.lineno, e.offset))` whose context is the
`SyntaxError`, suppressed. -/
theorem translate_cases (e : Exn) :
    (e.isa "SyntaxError" = false → translate e = e) ∧
    (e.isa "SyntaxError" = true → e.cls ≠ "SyntaxError" → translate e = { e with suppress := true }) ∧
    (e.isa "SyntaxError" = true → e.cls = "SyntaxError" →
      translate e = Exn.mk ["TokenError", "Exception", "BaseException"] (transformMsg e.msg)
        e.lineno e.offset (some "SyntaxError") true) := by
  refine ⟨fun h => by simp [translate, h], fun h hc => ?_, fun h hc => ?_⟩
  · have : (e.cls != "SyntaxError") = true := by simpa using hc
    simp [translate, h, this]
  · simp [translate, h, hc, tokenError]

/-- `TokenizerIter`'s `next()` produced a token. -/
def TIOut.isTok : TIOut → Prop
  | .tok _ => True
  | _ => False

theorem nth_done_c (TI : TIter) (src : Readline) (enc : Option (List Nat)) (extra : Bool) :
    ∀ k, nth (cStep TI src enc extra) .done k = .stop := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem nth_loop (TI : TIter) (src : Readline) (enc : Option (List Nat)) (extra : Bool)
    (outs : Nat → TIOut) : ∀ j, (∀ i < j, (outs i).isTok) → ∀ k,
    nth (cStep TI src enc extra) (.loop outs 0) (j + k) =
      nth (cStep TI src enc extra) (.loop outs j) k := by
  intro j
  induction j with
  | zero => intro _ k; simp
  | succ j ih =>
    intro h k
    rw [show j + 1 + k = j + (k + 1) by omega, ih (fun i hi => h i (by omega))]
    have hj := h j (by omega)
    show nth _ (pull outs j).1 k = _
    unfold pull
    cases ho : outs j with
    | tok t => rfl
    | stop => rw [ho] at hj; exact hj.elim
    | raise e => rw [ho] at hj; exact hj.elim

/-- `_generate_tokens_from_c_tokenizer(source, encoding, extra_tokens)`, `Lib/tokenize.py:627-640`,
for every `TokenizerIter`: nothing runs until the first `next()`; if the constructor raises
(outside the `try`, so untranslated), that `next()` raises it and the generator is finished;
otherwise the `k`-th `next()` yields the `k`-th token while the iterator yields; its first
`StopIteration` ends the generator, and its first exception is raised through `translate`
(`translate_cases`), after which every `next()` stops. The encoding is passed only when not
`None`. This is the loop; `CGenSpec` conjoins it with what `translate` does. -/
def CGenRun : Prop :=
  ∀ (TI : TIter) (src : Readline) (enc : Option (List Nat)) (extra : Bool),
    (∀ e, TI src enc extra = .error e →
      cGen TI src enc extra 0 = .raise e ∧ ∀ k, cGen TI src enc extra (k + 1) = .stop) ∧
    ∀ outs, TI src enc extra = .ok outs →
      (∀ k t, (∀ i < k, (outs i).isTok) → outs k = .tok t → cGen TI src enc extra k = .yield t) ∧
      (∀ m, (∀ i < m, (outs i).isTok) → outs m = .stop →
        ∀ k, m ≤ k → cGen TI src enc extra k = .stop) ∧
      (∀ m e, (∀ i < m, (outs i).isTok) → outs m = .raise e →
        cGen TI src enc extra m = .raise (translate e) ∧
        ∀ k, m < k → cGen TI src enc extra k = .stop)

theorem cGen_init_ok (TI : TIter) (src : Readline) (enc : Option (List Nat)) (extra : Bool)
    (outs : Nat → TIOut) (h : TI src enc extra = .ok outs) :
    ∀ k, cGen TI src enc extra k = nth (cStep TI src enc extra) (.loop outs 0) k := by
  have hs : cStep TI src enc extra .init = cStep TI src enc extra (.loop outs 0) := by
    show (match (match enc with | none => TI src none extra | some e => TI src (some e) extra) with
      | .error e => ((.done : CState), GOut.raise e) | .ok outs => pull outs 0) = pull outs 0
    cases enc <;> simp only [h]
  intro k
  cases k with
  | zero => show (cStep _ _ _ _ .init).2 = _; rw [hs]; rfl
  | succ k => show nth _ (cStep _ _ _ _ .init).1 k = _; rw [hs]; rfl

theorem cGenRun_proven : CGenRun := by
  intro TI src enc extra
  have hmade : (match enc with | none => TI src none extra | some e => TI src (some e) extra) =
      TI src enc extra := by cases enc <;> rfl
  refine ⟨fun e h => ?_, fun outs h => ?_⟩
  · have hs : cStep TI src enc extra .init = (.done, .raise e) := by
      show (match (match enc with | none => TI src none extra | some e => TI src (some e) extra) with
        | .error e => ((.done : CState), GOut.raise e) | .ok outs => pull outs 0) = _
      rw [hmade, h]
    refine ⟨by show (cStep _ _ _ _ .init).2 = _; rw [hs], fun k => ?_⟩
    show nth _ (cStep _ _ _ _ .init).1 k = _
    rw [hs]; exact nth_done_c TI src enc extra k
  have hc := cGen_init_ok TI src enc extra outs h
  refine ⟨fun k t hp ht => ?_, fun m hp hs k hk => ?_, fun m e hp he => ?_⟩
  · rw [hc, show k = k + 0 by omega, nth_loop TI src enc extra outs k hp 0]
    show (pull outs k).2 = _
    simp [pull, ht]
  · obtain ⟨j, rfl⟩ : ∃ j, k = m + j := ⟨k - m, by omega⟩
    rw [hc, nth_loop TI src enc extra outs m hp j]
    cases j with
    | zero => show (pull outs m).2 = _; simp [pull, hs]
    | succ j => show nth _ (pull outs m).1 j = _; simp only [pull, hs]; exact nth_done_c _ _ _ _ j
  · refine ⟨?_, fun k hk => ?_⟩
    · rw [hc, show m = m + 0 by omega, nth_loop TI src enc extra outs m hp 0]
      show (pull outs m).2 = _
      simp [pull, he]
    · obtain ⟨j, rfl⟩ : ∃ j, k = m + (j + 1) := ⟨k - m - 1, by omega⟩
      rw [hc, nth_loop TI src enc extra outs m hp (j + 1)]
      show nth _ (pull outs m).1 j = _
      simp only [pull, he]; exact nth_done_c _ _ _ _ j

/-- `_generate_tokens_from_c_tokenizer(source, encoding, extra_tokens)`, `Lib/tokenize.py:627-640`:
the loop of `CGenRun`, where the exception raised is `translate e` for the iterator's exception `e`,
and `translate e` is, in primitive terms, the clause of `:636-640`: a non-`SyntaxError` unchanged;
a strict subclass of `SyntaxError` re-raised with `__suppress_context__` set (`raise e from None`);
an exact `SyntaxError` becomes `TokenError(_transform_msg(e.msg), (e.lineno, e.offset))` (class
`TokenError` of `:163`) with the `SyntaxError` as its suppressed context. -/
def CGenSpec : Prop :=
  (∀ e : Exn,
    (e.isa "SyntaxError" = false → translate e = e) ∧
    (e.isa "SyntaxError" = true → e.cls ≠ "SyntaxError" → translate e = { e with suppress := true }) ∧
    (e.isa "SyntaxError" = true → e.cls = "SyntaxError" →
      translate e = Exn.mk ["TokenError", "Exception", "BaseException"] (transformMsg e.msg)
        e.lineno e.offset (some "SyntaxError") true)) ∧
  CGenRun

theorem cGenSpec_proven : CGenSpec := ⟨translate_cases, cGenRun_proven⟩

/-- `generate_tokens(readline)`, `Lib/tokenize.py:501-507`: `CGenRun` with `readline` itself as
the source, no encoding, and `extra_tokens=True`; nothing runs at the call. -/
def GenerateTokensSpec : Prop :=
  ∀ (TI : TIter) (rl : Readline),
    (∀ e, TI rl none true = .error e →
      generateTokens TI rl 0 = .raise e ∧ ∀ k, generateTokens TI rl (k + 1) = .stop) ∧
    ∀ outs, TI rl none true = .ok outs →
      (∀ k t, (∀ i < k, (outs i).isTok) → outs k = .tok t → generateTokens TI rl k = .yield t) ∧
      (∀ m, (∀ i < m, (outs i).isTok) → outs m = .stop → ∀ k, m ≤ k → generateTokens TI rl k = .stop) ∧
      (∀ m e, (∀ i < m, (outs i).isTok) → outs m = .raise e →
        generateTokens TI rl m = .raise (translate e) ∧ ∀ k, m < k → generateTokens TI rl k = .stop)

theorem generateTokensSpec_proven : GenerateTokensSpec := fun TI rl => cGenRun_proven TI rl none true

/-! ### `chain(consumed, iter(readline, b""))` -/

/-- A `readline` result after which `iter(readline, b"")` goes on: a value other than `b""` /
`bytearray(b"")`, or an exception other than `StopIteration` (which propagates). -/
def Live : Except Exn LVal → Bool
  | .ok (.bytes []) | .ok (.barr []) => false
  | .ok _ => true
  | .error e => !e.isa "StopIteration"

theorem rlGenState_consumed (consumed : List LVal) (rl : Readline) (d : Nat) :
    ∀ i, i ≤ consumed.length → rlGenState consumed rl d i = (d, false) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    simp only [rlGenState, ih (by omega), show i < consumed.length from by omega, if_true]

theorem rlGenState_live (consumed : List LVal) (rl : Readline) (d : Nat) :
    ∀ m, (∀ j < m, Live (rl (d + j)) = true) →
      rlGenState consumed rl d (consumed.length + m) = (d + m, false) := by
  intro m
  induction m with
  | zero => intro _; exact rlGenState_consumed _ _ _ _ (by omega)
  | succ m ih =>
    intro h
    rw [show consumed.length + (m + 1) = (consumed.length + m) + 1 by omega]
    simp only [rlGenState, ih (fun j hj => h j (by omega)),
      show ¬ (consumed.length + m < consumed.length) by omega, if_false, Bool.false_eq_true]
    have hl := h m (by omega)
    revert hl
    cases rl (d + m) with
    | error e =>
      intro hl; simp only [Live, Bool.not_eq_true'] at hl
      simp only [hl]; rw [Nat.add_assoc]
    | ok v =>
      cases v with
      | bytes b => cases b <;> simp [Live, Nat.add_assoc]
      | barr b => cases b <;> simp [Live, Nat.add_assoc]
      | str s => intro _; simp [Nat.add_assoc]
      | other tp t => intro _; simp [Nat.add_assoc]

theorem rlGenState_dead (consumed : List LVal) (rl : Readline) (d m : Nat)
    (h : ∀ j < m, Live (rl (d + j)) = true) (hd : Live (rl (d + m)) = false) :
    ∀ k, (rlGenState consumed rl d (consumed.length + m + 1 + k)).2 = true := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.add_zero, rlGenState, rlGenState_live consumed rl d m h,
      show ¬ (consumed.length + m < consumed.length) by omega, if_false, Bool.false_eq_true]
    revert hd
    cases rl (d + m) with
    | error e => intro hd; simpa [Live] using hd
    | ok v =>
      cases v with
      | bytes b => cases b <;> simp [Live]
      | barr b => cases b <;> simp [Live]
      | str s => simp [Live]
      | other tp t => simp [Live]
  | succ k ih =>
    rw [show consumed.length + m + 1 + (k + 1) = (consumed.length + m + 1 + k) + 1 by omega]
    simp only [rlGenState]
    revert ih
    cases rlGenState consumed rl d (consumed.length + m + 1 + k) with
    | mk a ex =>
      intro ih; simp only at ih; subst ih
      simp only [if_true, show ¬ (consumed.length + m + 1 + k < consumed.length) by omega, if_false]

/-- `rl_gen.__next__` in `tokenize`, `Lib/tokenize.py:493`: the `i`-th call returns the lines
`detect_encoding` consumed, in order, without calling `readline`; then it calls `readline` from its
`d`-th call (after `detect_encoding`'s `d` calls) and returns each result while `readline` returns
something other than `b""`/`bytearray(b"")`; an exception other than `StopIteration` propagates
and the next call calls `readline` again. At the first `b""`, `bytearray(b"")` or `StopIteration`
it raises a fresh `StopIteration`, and so does every later call, without calling `readline`. -/
def RlGenSpec : Prop :=
  ∀ (consumed : List LVal) (rl : Readline) (d : Nat),
    (∀ i v, consumed[i]? = some v → rlGen consumed rl d i = .ok v) ∧
    ∀ m, (∀ j < m, Live (rl (d + j)) = true) →
      (∀ v, rl (d + m) = .ok v → Live (.ok v) = true → rlGen consumed rl d (consumed.length + m) = .ok v) ∧
      (∀ e, rl (d + m) = .error e → e.isa "StopIteration" = false →
        rlGen consumed rl d (consumed.length + m) = .error e) ∧
      (Live (rl (d + m)) = false →
        rlGen consumed rl d (consumed.length + m) = .error stopIter ∧
        ∀ k, rlGen consumed rl d (consumed.length + m + 1 + k) = .error stopIter)

theorem rlGenSpec_proven : RlGenSpec := by
  intro consumed rl d
  have hnone : ∀ k, consumed[consumed.length + k]? = none := fun k => by simp
  refine ⟨fun i v h => by simp [rlGen, h], fun m h => ?_⟩
  have hs := rlGenState_live consumed rl d m h
  have hr : rlGen consumed rl d (consumed.length + m) =
      match rl (d + m) with
      | .ok (.bytes []) | .ok (.barr []) => .error stopIter
      | .ok v => .ok v
      | .error e => if e.isa "StopIteration" then .error stopIter else .error e := by
    simp only [rlGen, hnone, hs, Bool.false_eq_true, if_false]
    rfl
  refine ⟨fun v hv hl => ?_, fun e he hn => ?_, fun hd => ⟨?_, fun k => ?_⟩⟩
  · rw [hr, hv]
    cases v with
    | bytes b => cases b <;> simp_all [Live]
    | barr b => cases b <;> simp_all [Live]
    | str s => rfl
    | other tp t => rfl
  · rw [hr, he]; simp [hn]
  · rw [hr]; revert hd
    cases rl (d + m) with
    | error e => intro hd; simp only [Live, Bool.not_eq_false'] at hd; simp [hd]
    | ok v =>
      cases v with
      | bytes b => cases b <;> simp [Live]
      | barr b => cases b <;> simp [Live]
      | str s => simp [Live]
      | other tp t => simp [Live]
  · have hx := rlGenState_dead consumed rl d m h hd k
    have hn : consumed[consumed.length + m + 1 + k]? = none := by simp; omega
    unfold rlGen
    rw [hn]
    revert hx
    cases rlGenState consumed rl d (consumed.length + m + 1 + k) with
    | mk a ex => intro hx; simp only at hx; simp [hx]

/-! ### `tokenize` -/

theorem cStep_nonyield_done (TI : TIter) (src : Readline) (enc : Option (List Nat)) (extra : Bool)
    (s : CState) : (∀ t, (cStep TI src enc extra s).2 ≠ .yield t) → (cStep TI src enc extra s).1 = .done := by
  have hp : ∀ outs n, (∀ t, (pull outs n).2 ≠ .yield t) → (pull outs n).1 = .done := by
    intro outs n h
    unfold pull at h ⊢
    cases ho : outs n with
    | tok t => rw [ho] at h; exact absurd rfl (h t)
    | stop => rfl
    | raise e => rfl
  intro h
  cases s with
  | init =>
    unfold cStep at h ⊢
    dsimp only at h ⊢
    cases enc with
    | none =>
      cases hT : TI src none extra with
      | error e => simp only [hT]
      | ok outs => simp only [hT] at h ⊢; exact hp _ _ h
    | some en =>
      cases hT : TI src (some en) extra with
      | error e => simp only [hT]
      | ok outs => simp only [hT] at h ⊢; exact hp _ _ h
  | loop outs n => exact hp outs n h
  | done => rfl

theorem nth_tStep_done (TI : TIter) (C : Codecs) (F : FnameOut) (rl : Readline) :
    ∀ k, nth (tStep TI C F rl) .done k = .stop := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem nth_inner (TI : TIter) (C : Codecs) (F : FnameOut) (rl : Readline) (src : Readline)
    (enc : List Nat) : ∀ k s, nth (tStep TI C F rl) (.inner s src enc) k =
      nth (cStep TI src (some enc) true) s k := by
  intro k
  induction k with
  | zero =>
    intro s
    show (tStep TI C F rl (.inner s src enc)).2 = (cStep TI src (some enc) true s).2
    simp only [tStep]
    split <;> simp_all
  | succ k ih =>
    intro s
    show nth _ (tStep TI C F rl (.inner s src enc)).1 k = nth _ (cStep TI src (some enc) true s).1 k
    by_cases hy : ∃ t, (cStep TI src (some enc) true s).2 = .yield t
    · obtain ⟨t, ht⟩ := hy
      simp only [tStep, ht]
      exact ih _
    · have hd := cStep_nonyield_done TI src (some enc) true s (fun t h => hy ⟨t, h⟩)
      have : (tStep TI C F rl (.inner s src enc)).1 = .done := by
        simp only [tStep]
        split
        · rename_i t h; exact absurd ⟨t, h⟩ hy
        · rfl
      rw [this, hd, nth_tStep_done, nth_done_c]

/-- `tokenize(readline)`, `Lib/tokenize.py:473-499`: nothing runs until the first `next()`, which
runs `detect_encoding` (`DetectEncodingSpec`); if it raises, that `next()` raises it and the
generator is finished. Otherwise, with `enc` the encoding (`utf-8-sig` becomes `utf-8`), the
first `next()` yields `TokenInfo(ENCODING, enc, (0, 0), (0, 0), '')`, and the `k+1`-th `next()`
does what the `k`-th `next()` of `_generate_tokens_from_c_tokenizer(rl_gen.__next__, enc,
extra_tokens=True)` does (`CGenSpec`), where `rl_gen` replays the consumed lines and then calls
`readline` from its `d`-th call (`RlGenSpec`). -/
def TokenizeSpec : Prop :=
  ∀ (TI : TIter) (C : Codecs) (F : FnameOut) (rl : Readline),
    (∀ e d, detectEncoding C F rl = (.error e, d) →
      tokenizeGen TI C F rl 0 = .raise e ∧ ∀ k, tokenizeGen TI C F rl (k + 1) = .stop) ∧
    ∀ enc consumed d, detectEncoding C F rl = (.ok (enc, consumed), d) →
      let enc' := if enc = lit "utf-8-sig" then lit "utf-8" else enc
      tokenizeGen TI C F rl 0 = .yield
        { type := 68, str := enc', lineno := 0, col := 0, endLineno := 0, endCol := 0, line := [] } ∧
      ∀ k, tokenizeGen TI C F rl (k + 1) = cGen TI (rlGen consumed rl d) (some enc') true k

theorem tokenizeSpec_proven : TokenizeSpec := by
  intro TI C F rl
  refine ⟨fun e d h => ?_, fun enc consumed d h => ?_⟩
  · have hs : tStep TI C F rl .init = (.done, .raise e) := by simp [tStep, h]
    refine ⟨by show (tStep _ _ _ _ .init).2 = _; rw [hs], fun k => ?_⟩
    show nth _ (tStep _ _ _ _ .init).1 k = _
    rw [hs]; exact nth_tStep_done _ _ _ _ k
  · have he : (if (enc == lit "utf-8-sig") = true then lit "utf-8" else enc) =
        (if enc = lit "utf-8-sig" then lit "utf-8" else enc) := by
      by_cases hq : enc = lit "utf-8-sig" <;> simp [hq]
    have hs : tStep TI C F rl .init =
        (.inner .init (rlGen consumed rl d) (if enc = lit "utf-8-sig" then lit "utf-8" else enc),
          .yield (encodingTok (if enc = lit "utf-8-sig" then lit "utf-8" else enc))) := by
      simp only [tStep, h]; rw [he]
    refine ⟨by show (tStep _ _ _ _ .init).2 = _; rw [hs]; rfl, fun k => ?_⟩
    show nth _ (tStep _ _ _ _ .init).1 k = _
    rw [hs, nth_inner]; rfl

/-! ### Instances run on 3.15.2 (with a fake `TokenizerIter`, as the difftest does) -/

def tk (n : Nat) : TokInfo :=
  { type := 1, str := [], lineno := n, col := 0, endLineno := n, endCol := 0, line := [] }

/-- An iterator yielding two tokens, then raising `SyntaxError("unterminated string literal (detected at line 3)")`
at line 3, offset 5. -/
def ti2 : TIter := fun _ _ _ => .ok fun n =>
  if n < 2 then .tok (tk n)
  else if n = 2 then .raise { synErr "unterminated string literal (detected at line 3)" with
    lineno := some 3, offset := some 5 }
  else .stop

theorem gen_examples :
    generateTokens ti2 (rlOf []) 1 = .yield (tk 1) ∧
    generateTokens ti2 (rlOf []) 2 = .raise (Exn.mk ["TokenError", "Exception", "BaseException"]
      "unterminated string literal (detected at line 3)" (some 3) (some 5) (some "SyntaxError") true) ∧
    generateTokens ti2 (rlOf []) 3 = .stop ∧
    tokenizeGen ti2 regEx (.ok none) (rlOf [.bytes (bomUtf8 ++ bs "x\n")]) 0 =
      .yield (encodingTok (lit "utf-8")) ∧
    tokenizeGen ti2 regEx (.ok none) (rlOf [.bytes (bs "# coding: foo\n")]) 0 =
      .raise { synErr "unknown encoding: foo" with ctx := some "LookupError" } ∧
    tokenizeGen ti2 regEx (.ok none) (rlOf [.bytes (bs "# coding: foo\n")]) 1 = .stop ∧
    rlGen [.bytes (bs "a")] (rlOf [.bytes (bs "a"), .str (lit "b")]) 1 0 = .ok (.bytes (bs "a")) ∧
    rlGen [.bytes (bs "a")] (rlOf [.bytes (bs "a"), .str (lit "b")]) 1 1 = .ok (.str (lit "b")) ∧
    rlGen [.bytes (bs "a")] (rlOf [.bytes (bs "a"), .str (lit "b")]) 1 2 = .error stopIter ∧
    rlGen [] (rlOf [.barr [], .bytes (bs "c")]) 0 1 = .error stopIter ∧
    rlGen [.bytes (bs "x\n")] (rlOf [.bytes (bs "x\n"), .str [], .bytes (bs "y\n")]) 1 1 = .ok (.str []) ∧
    rlGen [.bytes (bs "x\n")] (rlOf [.bytes (bs "x\n"), .str [], .bytes (bs "y\n")]) 1 2 =
      .ok (.bytes (bs "y\n")) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end PyLean.PyGrammar.Lexer.TokPy
