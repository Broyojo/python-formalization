import PyLean.UnicodeObj.CodecsPyBuf

/-! Properties of `iterencode` and `iterdecode` (Lib/codecs.py:1043-1077). -/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

/-- The body of `iterencode`/`iterdecode` after the coder exists, run as a plain loop that emits
instead of yielding: `for input in it: output = coder.meth(input); if output: emit(output)`, then
`output = coder.meth(empty, True); if output: emit(output)`. `n` counts the items taken, `out` is
what was emitted, `e` the exception that ended the loop. -/
inductive EmitRun {σ : Type} (K : IterKind) (H : Hooks σ) (coder : Val) :
    Itr → σ → Nat → List Val → Option PyExc → Prop
  | nextErr (it : Itr) (s s1 : σ) (e : PyExc) :
      nextI H it s = (s1, .error e) → EmitRun K H coder it s 0 [] (some e)
  | lastErr (it : Itr) (s s1 s2 : σ) (e : PyExc) :
      nextI H it s = (s1, .ok none) → H.method coder K.meth [K.empty, vTrue] s1 = (s2, .error e) →
      EmitRun K H coder it s 0 [] (some e)
  | lastTruthErr (it : Itr) (s s1 s2 s3 : σ) (o : Val) (e : PyExc) :
      nextI H it s = (s1, .ok none) → H.method coder K.meth [K.empty, vTrue] s1 = (s2, .ok o) →
      truthV H o s2 = (s3, .error e) → EmitRun K H coder it s 0 [] (some e)
  | last (it : Itr) (s s1 s2 s3 : σ) (o : Val) (b : Bool) :
      nextI H it s = (s1, .ok none) → H.method coder K.meth [K.empty, vTrue] s1 = (s2, .ok o) →
      truthV H o s2 = (s3, .ok b) → EmitRun K H coder it s 0 (if b then [o] else []) none
  | itemErr (it it' : Itr) (s s1 s2 : σ) (x : Val) (e : PyExc) :
      nextI H it s = (s1, .ok (some (x, it'))) → H.method coder K.meth [x] s1 = (s2, .error e) →
      EmitRun K H coder it s 0 [] (some e)
  | itemTruthErr (it it' : Itr) (s s1 s2 s3 : σ) (x o : Val) (e : PyExc) :
      nextI H it s = (s1, .ok (some (x, it'))) → H.method coder K.meth [x] s1 = (s2, .ok o) →
      truthV H o s2 = (s3, .error e) → EmitRun K H coder it s 0 [] (some e)
  | item (it it' : Itr) (s s1 s2 s3 : σ) (x o : Val) (b : Bool) (n : Nat) (out : List Val)
      (e : Option PyExc) :
      nextI H it s = (s1, .ok (some (x, it'))) → H.method coder K.meth [x] s1 = (s2, .ok o) →
      truthV H o s2 = (s3, .ok b) → EmitRun K H coder it' s3 n out e →
      EmitRun K H coder it s (n + 1) (if b then o :: out else out) e

/-- What the drain does after one resumption gave `r`. -/
def contDrain {σ : Type} (W : World) (K : IterKind) (H : Hooks σ) (a : IterArgs) (F N : Nat)
    (r : RSt σ × Py (GenState × Option Val)) : List Val × Option PyExc :=
  match r with
  | (_, .error e) => ([], some e)
  | (_, .ok (_, none)) => ([], none)
  | (s', .ok (g', some v)) =>
    let (vs, e) := iterDrain W K H a F N g' s'
    (v :: vs, e)

/-- One resumption of the generator body from `g`. -/
def stepOf {σ : Type} (W : World) (K : IterKind) (H : Hooks σ) (a : IterArgs) (F : Nat) :
    GenState → PyS (RSt σ) (GenState × Option Val)
  | .created => iterStart W K H a F
  | .inLoop coder it => onW (iterLoop K H coder F it)
  | .atLast | .finished => PyS.pure' (.finished, none)

theorem iterNext_eq {σ : Type} (W : World) (K : IterKind) (H : Hooks σ) (a : IterArgs) (F : Nat)
    (g : GenState) (s : RSt σ) :
    iterNext W K H a F g s = match stepOf W K H a F g s with
      | (s', .ok (g', v)) => (s', g', .ok v)
      | (s', .error e) => (s', .finished, .error e) := by
  cases g <;> rfl

theorem iterDrain_succ {σ : Type} (W : World) (K : IterKind) (H : Hooks σ) (a : IterArgs) (F N : Nat)
    (g : GenState) (s : RSt σ) :
    iterDrain W K H a F (N + 1) g s = contDrain W K H a F N (stepOf W K H a F g s) := by
  simp only [iterDrain, iterNext_eq]
  generalize stepOf W K H a F g s = r
  rcases r with ⟨s', e | ⟨g', _ | v⟩⟩ <;> rfl

theorem emitRun_drain {σ : Type} (W : World) (K : IterKind) (H : Hooks σ) (a : IterArgs) (coder : Val)
    (it : Itr) (s : σ) (n : Nat) (out : List Val) (e : Option PyExc)
    (hr : EmitRun K H coder it s n out e) :
    ∀ (f F N : Nat) (reg : Reg), n < f → n < F → out.length ≤ N →
      contDrain W K H a F N (onW (iterLoop K H coder f it) (reg, s)) = (out, e) := by
  induction hr with
  | nextErr it s s1 e h =>
    intro f F N reg hf _ _
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp [onW, iterLoop, PyS.bind', h, contDrain]
  | lastErr it s s1 s2 e h1 h2 =>
    intro f F N reg hf _ _
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp [onW, iterLoop, PyS.bind', h1, h2, contDrain]
  | lastTruthErr it s s1 s2 s3 o e h1 h2 h3 =>
    intro f F N reg hf _ _
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp [onW, iterLoop, PyS.bind', h1, h2, h3, contDrain]
  | last it s s1 s2 s3 o b h1 h2 h3 =>
    intro f F N reg hf _ hN
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    cases b
    · simp [onW, iterLoop, PyS.bind', PyS.pure', h1, h2, h3, contDrain]
    · simp only [ite_true, List.length_singleton] at hN
      obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      simp [onW, iterLoop, PyS.bind', PyS.pure', h1, h2, h3, contDrain, iterDrain_succ, stepOf]
  | itemErr it it' s s1 s2 x e h1 h2 =>
    intro f F N reg hf _ _
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp [onW, iterLoop, PyS.bind', h1, h2, contDrain]
  | itemTruthErr it it' s s1 s2 s3 x o e h1 h2 h3 =>
    intro f F N reg hf _ _
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp [onW, iterLoop, PyS.bind', h1, h2, h3, contDrain]
  | item it it' s s1 s2 s3 x o b n out e h1 h2 h3 _ ih =>
    intro f F N reg hf hF hN
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    cases b
    · have := ih f F N reg (by omega) (by omega) (by simpa using hN)
      simp only [onW, iterLoop, PyS.bind_eq, PyS.bind', h1, h2, h3, Bool.false_eq_true, ite_false] at this ⊢
      exact this
    · simp only [ite_true, List.length_cons] at hN
      obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      have := ih F F N reg (by omega) (by omega) (by omega)
      simp only [onW, iterLoop, PyS.bind_eq, PyS.bind', h1, h2, h3, ite_true, PyS.pure_eq, PyS.pure',
        contDrain, iterDrain_succ, stepOf] at this ⊢
      rw [this]

/-- **iterencode and iterdecode yield the non-empty outputs, lazily.** For every registry, world,
encoding, `errors`, keyword arguments and iterable, for both functions (`encode`/`""` and
`decode`/`b""`): calling the function runs nothing; the first `next` looks the codec up
(`getincrementalencoder`/`getincrementaldecoder`, the reviewed `libGetIncremental`: an unknown
encoding or a `None` attribute raises `LookupError`), calls what it found with `(errors,
**kwargs)`, then `iter(iterator)`; any exception there is raised by that first `next`, after
which the generator is finished (`StopIteration`). Then the values the generator yields, followed
by how it ends, are exactly what the plain loop `EmitRun` emits: each input's output when it is
true, then the output of the final call `coder.meth(empty, True)` when true; an exception from
the iterator, the coder or an output's `__bool__` is raised by the `next` that reaches it, after
the earlier outputs were yielded. With a tuple of inputs and outputs that need no hook, the
values are the true ones among `[f(x) for x in inputs] + [final]`. `F` and `N` bound the items
taken in one resumption and the `next` calls, model artifacts. -/
def IterCodecSpec : Prop :=
  ∀ (σ : Type) (W : World) (H : Hooks σ) (a : IterArgs) (K : IterKind), (K = encKind ∨ K = decKind) →
  ∀ (F N : Nat) (reg : Reg) (s : σ),
    (∀ t, iterNext W K H a F .finished t = (t, .finished, .ok none)) ∧
    (∀ reg' e, libGetIncremental W reg a.encoding K.attr = (reg', .error e) →
      iterNext W K H a F .created (reg, s) = ((reg', s), .finished, .error e)) ∧
    (∀ reg' fac, libGetIncremental W reg a.encoding K.attr = (reg', .ok fac) →
      (∀ s1 e, H.call fac [a.errors] a.kwargs s = (s1, .error e) →
        iterNext W K H a F .created (reg, s) = ((reg', s1), .finished, .error e)) ∧
      (∀ s1 coder, H.call fac [a.errors] a.kwargs s = (s1, .ok coder) →
        (∀ s2 e, iterV H a.iterator s1 = (s2, .error e) →
          iterNext W K H a F .created (reg, s) = ((reg', s2), .finished, .error e)) ∧
        (∀ s2 it n out e, iterV H a.iterator s1 = (s2, .ok it) → EmitRun K H coder it s2 n out e →
          n < F → out.length ≤ N → iterDrain W K H a F (N + 1) .created (reg, s) = (out, e)) ∧
        (∀ i items (f : Val → Val) fin, a.iterator = .tuple i items true →
          (∀ x t, H.method coder K.meth [x] t = (t, .ok (f x))) →
          (∀ t, H.method coder K.meth [K.empty, vTrue] t = (t, .ok fin)) →
          (∀ v ∈ items.map f ++ [fin], (builtinTruth v).isSome) →
          items.length < F → items.length + 1 ≤ N →
          iterDrain W K H a F (N + 1) .created (reg, s) =
            ((items.map f ++ [fin]).filter (fun v => builtinTruth v == some true), none))))

theorem emitRun_pure {σ : Type} (K : IterKind) (H : Hooks σ) (coder : Val) (f : Val → Val) (fin : Val)
    (hm : ∀ x t, H.method coder K.meth [x] t = (t, .ok (f x)))
    (hf : ∀ t, H.method coder K.meth [K.empty, vTrue] t = (t, .ok fin)) :
    ∀ (items : List Val) (s : σ), (∀ v ∈ items.map f ++ [fin], (builtinTruth v).isSome) →
      EmitRun K H coder (.seq items) s items.length
        ((items.map f ++ [fin]).filter (fun v => builtinTruth v == some true)) none := by
  intro items
  induction items with
  | nil =>
    intro s hs
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hs fin (by simp))
    have := EmitRun.last (K := K) (H := H) (coder := coder) (.seq []) s s s s fin t rfl (hf s)
      (truthV_builtin H fin t ht s)
    cases t <;> simpa [ht] using this
  | cons x xs ih =>
    intro s hs
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hs (f x) (by simp))
    have := EmitRun.item (K := K) (H := H) (coder := coder) (.seq (x :: xs)) (.seq xs) s s s s x (f x) t
      xs.length _ none rfl (hm x s) (truthV_builtin H (f x) t ht s)
      (ih s (fun v hv => hs v (by simp at hv ⊢; exact Or.inr hv)))
    cases t <;> simp only [List.map_cons, List.cons_append, List.filter_cons, ht, List.length_cons] at this ⊢ <;>
      simpa using this

theorem iterCodecSpec_proven : IterCodecSpec := by
  intro σ W H a K _ F N reg s
  refine ⟨fun t => rfl, fun reg' e hl => ?_, fun reg' fac hl => ⟨fun s1 e hc => ?_,
    fun s1 coder hc => ⟨fun s2 e hi => ?_, fun s2 it n out e hi hr hn hN => ?_,
    fun i items f fin hit hm hf hb hF hN => ?_⟩⟩⟩
  · simp [iterNext, iterStart, onReg, PyS.bind', hl]
  · simp [iterNext, iterStart, onReg, onW, PyS.bind', hl, hc]
  · simp [iterNext, iterStart, onReg, onW, PyS.bind', hl, hc, hi]
  · rw [iterDrain_succ]
    have := emitRun_drain W K H a coder it s2 n out e hr F F N reg' hn hn hN
    simp only [stepOf, iterStart, onReg, onW, PyS.bind_eq, PyS.bind', hl, hc, hi] at this ⊢
    exact this
  · have hi : iterV H a.iterator s1 = (s1, .ok (.seq items)) := by rw [hit]; rfl
    have hr := emitRun_pure K H coder f fin hm hf items s1 hb
    rw [iterDrain_succ]
    have := emitRun_drain W K H a coder (.seq items) s1 _ _ _ hr F F N reg' hF hF
      (by
        have := List.length_filter_le (fun v => builtinTruth v == some true) (items.map f ++ [fin])
        simp at this ⊢; omega)
    simp only [stepOf, iterStart, onReg, onW, PyS.bind_eq, PyS.bind', hl, hc, hi] at this ⊢
    exact this

end PyLean.UnicodeObj.CodecsPy
