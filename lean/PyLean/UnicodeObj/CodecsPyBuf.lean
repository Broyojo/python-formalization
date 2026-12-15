import PyLean.UnicodeObj.CodecsPyInc

/-! Properties of `BufferedIncrementalEncoder.encode` and `BufferedIncrementalDecoder.decode`
(Lib/codecs.py:239-245, 322-328), and of the builtin operations their bodies use. -/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

/-- A value that `+`, slicing and unpacking handle without a hook: not a user object and not a
tuple. -/
def plainV : Val → Bool
  | .none | .int _ | .str _ | .bytes _ | .bytearray _ => true
  | _ => false

/-- **`+`, `[start:]` and two-target unpacking on builtin values** (the operations of
codecs.py:241-244), with CPython's messages, measured on 3.15.2. `+`: `str + str` and
`bytes + bytes`/`bytearray` concatenate, `int + int` adds; `str` plus any other plain value raises
"can only concatenate str (not "T") to str", `bytes` "can't concat T to bytes", and the remaining
plain pairs "unsupported operand type(s) for +"; a user object or a tuple on either side goes to
`__add__`/`__radd__`. `[start:]` of a `str`/`bytes`/`bytearray`: `None` starts at 0, an int `n`
at `n` (negative from the end, clamped), a user object's `__index__` decides, and any other
plain value or exact tuple raises "slice indices must be integers or have an __index__ method";
`None` and an `int` are "not subscriptable". `a, b = v`: an exact pair gives its items, an exact
tuple of any other length raises "not enough values to unpack (expected 2, got n)" or "too many
values to unpack (expected 2, got n)", `None` and an `int` raise "cannot unpack non-iterable",
a `str` of length two gives its characters. -/
def OpsSpec : Prop :=
  ∀ (σ : Type) (H : Hooks σ) (s : σ),
    (∀ x y, addV H (.str x) (.str y) s = (s, .ok (.str (x ++ y)))) ∧
    (∀ x y, addV H (.bytes x) (.bytes y) s = (s, .ok (.bytes (x ++ y)))) ∧
    (∀ x y, addV H (.bytes x) (.bytearray y) s = (s, .ok (.bytes (x ++ y)))) ∧
    (∀ x y, addV H (.bytearray x) (.bytes y) s = (s, .ok (.bytearray (x ++ y)))) ∧
    (∀ x y, addV H (.int x) (.int y) s = (s, .ok (.int (x + y)))) ∧
    (∀ x b, plainV b = true → (∀ y, b ≠ .str y) →
      addV H (.str x) b s = (s, .error (.typeError s!"can only concatenate str (not \"{b.tpName}\") to str"))) ∧
    (∀ x b, plainV b = true → (∀ y, b ≠ .bytes y) → (∀ y, b ≠ .bytearray y) →
      addV H (.bytes x) b s = (s, .error (.typeError s!"can't concat {b.tpName} to bytes"))) ∧
    (∀ a b, (a = .none ∨ ∃ n, a = .int n) → plainV b = true → (∀ n, b ≠ .int n) →
      addV H a b s = (s, .error (.typeError
        s!"unsupported operand type(s) for +: '{a.tpName}' and '{b.tpName}'"))) ∧
    (∀ a b, (plainV a = false ∨ plainV b = false) → addV H a b = H.add a b) ∧
    (∀ x, sliceFrom H (.str x) .none s = (s, .ok (.str x))) ∧
    (∀ x n, sliceFrom H (.str x) (.int n) s = (s, .ok (.str (x.drop (startOf (some n) x.length))))) ∧
    (∀ x n, sliceFrom H (.bytes x) (.int n) s = (s, .ok (.bytes (x.drop (startOf (some n) x.length))))) ∧
    (∀ x, sliceFrom H (.bytes x) .none s = (s, .ok (.bytes x))) ∧
    (∀ x c, userV c = true → ∀ s' r, H.index c s = (s', r) →
      sliceFrom H (.str x) c s = (s', r.map fun n => .str (x.drop (startOf (some n) x.length)))) ∧
    (∀ x c, (∃ y, c = .str y) ∨ (∃ y, c = .bytes y) ∨ (∃ y, c = .bytearray y) ∨ (∃ i l, c = .tuple i l true) →
      sliceFrom H (.str x) c s = (s, .error (.typeError sliceIdxMsg)) ∧
      sliceFrom H (.bytes x) c s = (s, .error (.typeError sliceIdxMsg))) ∧
    (∀ c, sliceFrom H .none c s = (s, .error (.typeError "'NoneType' object is not subscriptable"))) ∧
    (∀ n c, sliceFrom H (.int n) c s = (s, .error (.typeError "'int' object is not subscriptable"))) ∧
    (∀ i a b, unpack2 H (.tuple i [a, b] true) s = (s, .ok (a, b))) ∧
    (∀ i l, l.length < 2 → unpack2 H (.tuple i l true) s =
      (s, .error (.valueError s!"not enough values to unpack (expected 2, got {l.length})"))) ∧
    (∀ i l, 2 < l.length → unpack2 H (.tuple i l true) s =
      (s, .error (.valueError s!"too many values to unpack (expected 2, got {l.length})"))) ∧
    (unpack2 H .none s = (s, .error (.typeError "cannot unpack non-iterable NoneType object"))) ∧
    (∀ n, unpack2 H (.int n) s = (s, .error (.typeError "cannot unpack non-iterable int object"))) ∧
    (∀ c1 c2, unpack2 H (.str [c1, c2]) s = (s, .ok (.str [c1], .str [c2])))

theorem opsSpec_proven : OpsSpec := by
  intro σ H s
  refine ⟨fun x y => rfl, fun x y => rfl, fun x y => rfl, fun x y => rfl, fun x y => rfl,
    fun x b hp hs => ?_, fun x b hp hb hba => ?_, fun a b ha hp hb => ?_, fun a b hp => ?_,
    fun x => rfl, fun x n => rfl, fun x n => rfl, fun x => rfl, fun x c hc s' r hr => ?_,
    fun x c hc => ?_, fun c => rfl, fun n c => rfl, fun i a b => rfl, fun i l hl => ?_,
    fun i l hl => ?_, rfl, fun n => rfl, fun c1 c2 => rfl⟩
  · cases b <;> simp_all [plainV, addV, userV] <;> rfl
  · cases b <;> simp_all [plainV, addV, userV] <;> rfl
  · rcases ha with rfl | ⟨n, rfl⟩ <;> cases b <;> simp_all [plainV, addV, userV] <;> rfl
  · unfold addV
    cases a with
    | tuple i l ex => cases ex <;> simp [userV]
    | obj => simp [userV]
    | _ =>
      cases b with
      | tuple i l ex => cases ex <;> simp [userV]
      | obj => simp [userV]
      | _ => simp [plainV] at hp
  · cases c with
    | obj i tp =>
      simp only [sliceFrom, sliceIdx, PyS.bind_eq, PyS.bind', userV, ite_true, PyS.pure_eq, PyS.pure', hr]
      cases r <;> rfl
    | tuple i l ex =>
      cases ex
      · simp only [sliceFrom, sliceIdx, PyS.bind_eq, PyS.bind', userV, ite_true, PyS.pure_eq, PyS.pure', hr]
        cases r <;> rfl
      · simp [userV] at hc
    | _ => simp [userV] at hc
  · rcases hc with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨i, l, rfl⟩ <;>
      exact ⟨rfl, rfl⟩
  · match l, hl with
    | [], _ => rfl
    | [_], _ => rfl
  · match l, hl with
    | _ :: _ :: _ :: _, _ => rfl

/-- **BufferedIncrementalEncoder.encode and BufferedIncrementalDecoder.decode keep the
unconsumed input.** For every instance, world, subclass callback (`_buffer_encode` /
`_buffer_decode`, fallible, free to change `self`), input and `final`, the body runs in source
order and stops at the first failure, keeping every effect before it: reading `self.buffer`
(a missing one raises `AttributeError` and nothing else happens), `self.buffer + input` (`OpsSpec`;
its exception propagates and the callback is not called), reading `self.errors`, then the
callback on `(data, self.errors, final)`; its exception propagates with the state it left;
unpacking its result into `(result, consumed)` and `data[consumed:]` raise as `OpsSpec` says,
with nothing stored. Otherwise `self.buffer` becomes `data[consumed:]`, overwriting whatever the
callback stored there, and `result` is returned. In particular for `str` (or `bytes`) buffer and
input, a callback answering `(result, n)` leaves `buffer = (buffer + input)[n:]` and returns
`result`; answering `(result, None)` keeps all of `buffer + input`. -/
def BufCodeSpec : Prop :=
  ∀ (σ : Type) (I : Inst) (H : Hooks (St σ)) (cb : Val → Val → Val → PyS (St σ) Val)
    (input final : Val) (d : Dict) (w : σ),
    let s : St σ := (d, w)
    (instRead d I.clsAttr "buffer" = none →
      bufCode I H cb input final s = (s, .error (attrMissing I.tp "buffer"))) ∧
    (∀ b, instRead d I.clsAttr "buffer" = some b →
      (∀ s1 e, addV H b input s = (s1, .error e) → bufCode I H cb input final s = (s1, .error e)) ∧
      (∀ s1 data, addV H b input s = (s1, .ok data) →
        (instRead s1.1 I.clsAttr "errors" = none →
          bufCode I H cb input final s = (s1, .error (attrMissing I.tp "errors"))) ∧
        (∀ errs, instRead s1.1 I.clsAttr "errors" = some errs →
          (∀ s2 e, cb data errs final s1 = (s2, .error e) → bufCode I H cb input final s = (s2, .error e)) ∧
          (∀ s2 ret, cb data errs final s1 = (s2, .ok ret) →
            (∀ s3 e, unpack2 H ret s2 = (s3, .error e) → bufCode I H cb input final s = (s3, .error e)) ∧
            (∀ s3 result consumed, unpack2 H ret s2 = (s3, .ok (result, consumed)) →
              (∀ s4 e, sliceFrom H data consumed s3 = (s4, .error e) →
                bufCode I H cb input final s = (s4, .error e)) ∧
              (∀ s4 rest, sliceFrom H data consumed s3 = (s4, .ok rest) →
                bufCode I H cb input final s =
                  ((Codecs.dictSet s4.1 "buffer" rest, s4.2), .ok result))))))) ∧
    (∀ b x errs s2 i result n, d.lookup "buffer" = some (.str b) → input = .str x →
      d.lookup "errors" = some errs → cb (.str (b ++ x)) errs final s = (s2, .ok (.tuple i [result, .int n] true)) →
      bufCode I H cb input final s =
        ((Codecs.dictSet s2.1 "buffer" (.str ((b ++ x).drop (startOf (some n) (b ++ x).length))), s2.2), .ok result)) ∧
    (∀ b x errs s2 i result n, d.lookup "buffer" = some (.bytes b) → input = .bytes x →
      d.lookup "errors" = some errs → cb (.bytes (b ++ x)) errs final s = (s2, .ok (.tuple i [result, .int n] true)) →
      bufCode I H cb input final s =
        ((Codecs.dictSet s2.1 "buffer" (.bytes ((b ++ x).drop (startOf (some n) (b ++ x).length))), s2.2), .ok result)) ∧
    (∀ b x errs s2 i result, d.lookup "buffer" = some (.str b) → input = .str x →
      d.lookup "errors" = some errs → cb (.str (b ++ x)) errs final s = (s2, .ok (.tuple i [result, .none] true)) →
      bufCode I H cb input final s = ((Codecs.dictSet s2.1 "buffer" (.str (b ++ x)), s2.2), .ok result))

theorem bufCodeSpec_proven : BufCodeSpec := by
  intro σ I H cb input final d w s
  refine ⟨fun h => ?_, fun b hb => ⟨fun s1 e he => ?_, fun s1 data hd => ⟨fun he => ?_,
    fun errs he => ⟨fun s2 e hc => ?_, fun s2 ret hc => ⟨fun s3 e hu => ?_,
    fun s3 result consumed hu => ⟨fun s4 e hs => ?_, fun s4 rest hs => ?_⟩⟩⟩⟩⟩,
    fun b x errs s2 i result n hb hx he hc => ?_, fun b x errs s2 i result n hb hx he hc => ?_,
    fun b x errs s2 i result hb hx he hc => ?_⟩
  · simp only [bufCode, PyS.bind_eq, PyS.bind', getA_none I "buffer" s h]
  · simp only [bufCode, PyS.bind_eq, PyS.bind', getA_some I "buffer" s b hb, he]
  · simp only [bufCode, PyS.bind_eq, PyS.bind', getA_some I "buffer" s b hb, hd, getA_none I "errors" s1 he]
  · simp only [bufCode, PyS.bind_eq, PyS.bind', getA_some I "buffer" s b hb, hd,
      getA_some I "errors" s1 errs he, hc]
  · simp only [bufCode, PyS.bind_eq, PyS.bind', getA_some I "buffer" s b hb, hd,
      getA_some I "errors" s1 errs he, hc, hu]
  · simp only [bufCode, PyS.bind_eq, PyS.bind', getA_some I "buffer" s b hb, hd,
      getA_some I "errors" s1 errs he, hc, hu, hs]
  · simp only [bufCode, PyS.bind_eq, PyS.bind', getA_some I "buffer" s b hb, hd,
      getA_some I "errors" s1 errs he, hc, hu, hs, setA, PyS.pure_eq, PyS.pure']
  · subst hx
    simp only [bufCode, PyS.bind_eq, PyS.bind', getA_some I "buffer" s _ (instRead_dict _ _ _ _ hb),
      getA_some I "errors" s _ (instRead_dict _ _ _ _ he)]
    simp only [show addV H (.str b) (.str x) s = (s, .ok (.str (b ++ x))) from rfl,
      getA_some I "errors" s _ (instRead_dict _ _ _ _ he), hc]
    rfl
  · subst hx
    simp only [bufCode, PyS.bind_eq, PyS.bind', getA_some I "buffer" s _ (instRead_dict _ _ _ _ hb),
      getA_some I "errors" s _ (instRead_dict _ _ _ _ he)]
    simp only [show addV H (.bytes b) (.bytes x) s = (s, .ok (.bytes (b ++ x))) from rfl,
      getA_some I "errors" s _ (instRead_dict _ _ _ _ he), hc]
    rfl
  · subst hx
    simp only [bufCode, PyS.bind_eq, PyS.bind', getA_some I "buffer" s _ (instRead_dict _ _ _ _ hb),
      getA_some I "errors" s _ (instRead_dict _ _ _ _ he)]
    simp only [show addV H (.str b) (.str x) s = (s, .ok (.str (b ++ x))) from rfl,
      getA_some I "errors" s _ (instRead_dict _ _ _ _ he), hc]
    show ((Codecs.dictSet s2.1 "buffer" (.str ((b ++ x).drop 0)), s2.2), _) = _
    rfl

/-- The registry statement for the buffered coders: the operations and the body. -/
def BufferedCodeSpec : Prop := OpsSpec ∧ BufCodeSpec

theorem bufferedCodeSpec_proven : BufferedCodeSpec := ⟨opsSpec_proven, bufCodeSpec_proven⟩

end PyLean.UnicodeObj.CodecsPy
