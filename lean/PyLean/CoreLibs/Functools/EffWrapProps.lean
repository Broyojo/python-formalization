import PyLean.CoreLibs.Functools.Eff

/-!
`update_wrapper`, `wraps`, `_warn_python_reduce_kwargs` and `lru_cache` over any world (`Eff.lean`). `XIs f` says
what `f` does on every path; the entry is `XIs` of the mirror, and `EffWrong.lean` refutes it for wrong functions.
-/

namespace PyLean.CoreLibs.Functools.Eff

open PyLean PyLean.CoreLibs.Functools

section
variable {σ β : Type}

/-- The passes of a loop over `xs`, each related by `R`, take the state from the first to the last. -/
def Steps (R : β → σ → σ → Prop) : List β → σ → σ → Prop
  | [], s, s' => s = s'
  | x :: xs, s, s' => ∃ m, R x s m ∧ Steps R xs m s'

theorem forE_steps (R : β → σ → σ → Prop) (body : β → EM σ Unit)
    (h : ∀ x s s', R x s s' → body x s = (.ok (), s')) :
    ∀ (xs : List β) (s s' : σ), Steps R xs s s' → forE body xs s = (.ok (), s')
  | [], s, s', hs => by cases hs; rfl
  | x :: xs, s, s', ⟨m, h1, h2⟩ => by
    simp only [forE, bind_run, h x s m h1]
    exact forE_steps R body h xs m s' h2

theorem forE_fails (R : β → σ → σ → Prop) (body : β → EM σ Unit)
    (h : ∀ x s s', R x s s' → body x s = (.ok (), s')) (a : β) (post : List β) (e : PyExc) (s1 s2 : σ)
    (ha : body a s1 = (.error e, s2)) :
    ∀ (pre : List β) (s : σ), Steps R pre s s1 → forE body (pre ++ a :: post) s = (.error e, s2)
  | [], s, hs => by cases hs; simp only [List.nil_append, forE, bind_run, ha]
  | x :: xs, s, ⟨m, h1, h2⟩ => by
    simp only [List.cons_append, forE, bind_run, h x s m h1]
    exact forE_fails R body h a post e s1 s2 ha xs m h2

/-! ### `update_wrapper` -/

/-- The attribute `a` of `wrapped` is copied: it is read and set on the wrapper, or its read raises an
`AttributeError` and nothing is set. -/
def Copied (W : EWorld σ) (wrapper wrapped : Ref) (a : String) (s s' : σ) : Prop :=
  (∃ v m, W.getattr wrapped a s = (.ok v, m) ∧ W.setattr wrapper a v m = (.ok (), s')) ∨
  (∃ e, W.getattr wrapped a s = (.error e, s') ∧ W.isAttr e = true)

/-- `getattr(wrapper, a).update` is called with `getattr(wrapped, a, {})`, a new empty dict when that is missing. -/
def Updated (W : EWorld σ) (wrapper wrapped : Ref) (a : String) (s s' : σ) : Prop :=
  ∃ t s1 u s2 v s3 r, W.getattr wrapper a s = (.ok t, s1) ∧ W.getattr t "update" s1 = (.ok u, s2) ∧
    ReadsOr W wrapped a (W.new .dict s2).1 v (W.new .dict s2).2 s3 ∧ W.call u [v] [] s3 = (.ok r, s')

theorem assignAttr_ok (W : EWorld σ) (w f : Ref) (a : String) (s s' : σ) (h : Copied W w f a s s') :
    assignAttr W w f a s = (.ok (), s') := by
  rcases h with ⟨v, m, h1, h2⟩ | ⟨e, h1, h2⟩
  · simp only [assignAttr, bind_run, tryE_run, h1, pure_run, h2]
  · simp only [assignAttr, bind_run, tryE_run, h1, h2, if_true, pure_run]

theorem updateAttr_ok (W : EWorld σ) (w f : Ref) (a : String) (s s' : σ) (h : Updated W w f a s s') :
    updateAttr W w f a s = (.ok (), s') := by
  obtain ⟨t, s1, u, s2, v, s3, r, h1, h2, h3, h4⟩ := h
  simp only [updateAttr, bind_run, h1, h2, EWorld.make, tryD_ok W _ _ _ _ _ _ h3, h4, pure_run]

/-- `update_wrapper(wrapper, wrapped, assigned, updated)`, on every path and in every world.

* The names of `assigned` are copied in order, a name `wrapped` lacks being skipped; then for each name of `updated`,
  in order, the wrapper's attribute gets `.update(...)` with `wrapped`'s, or `{}`; then `wrapper.__wrapped__ = wrapped`,
  last, so nothing copied before replaces it; and the result is the wrapper object itself.
* The first operation that raises ends it with that exception, in the state it left: what was set before stays set.
  Only an `AttributeError` of a read of `wrapped` is caught: one of a `setattr`, of the wrapper's own attribute, of its
  `.update` (looked up before `wrapped` is read) or of the call comes out. -/
def UpdateWrapperIs (uw : {σ : Type} → EWorld σ → Ref → Ref → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (w f A U : Ref) (s s1 : σ),
    (∀ (pre post : List String) (a : String), W.names A = pre ++ a :: post → Steps (Copied W w f) pre s s1 →
      (∀ e s2, W.getattr f a s1 = (.error e, s2) → W.isAttr e = false → uw W w f A U s = (.error e, s2)) ∧
      (∀ v s2, W.getattr f a s1 = (.ok v, s2) → Stops (W.setattr w a v s2) (uw W w f A U s))) ∧
    (Steps (Copied W w f) (W.names A) s s1 →
      (∀ (pre post : List String) (a : String) (s2 : σ), W.names U = pre ++ a :: post →
        Steps (Updated W w f) pre s1 s2 →
        Stops (W.getattr w a s2) (uw W w f A U s) ∧
        (∀ t s3, W.getattr w a s2 = (.ok t, s3) →
          Stops (W.getattr t "update" s3) (uw W w f A U s) ∧
          (∀ u s4, W.getattr t "update" s3 = (.ok u, s4) →
            (∀ e s5, W.getattr f a (W.new .dict s4).2 = (.error e, s5) → W.isAttr e = false →
              uw W w f A U s = (.error e, s5)) ∧
            (∀ v s5, ReadsOr W f a (W.new .dict s4).1 v (W.new .dict s4).2 s5 →
              Stops (W.call u [v] [] s5) (uw W w f A U s))))) ∧
      (∀ s2, Steps (Updated W w f) (W.names U) s1 s2 →
        Stops (W.setattr w "__wrapped__" f s2) (uw W w f A U s) ∧
        (∀ s3, W.setattr w "__wrapped__" f s2 = (.ok (), s3) → uw W w f A U s = (.ok w, s3))))

def UpdateWrapperBody : Prop := UpdateWrapperIs (fun {_} W w f A U => updateWrapper W w f A U)

theorem updateWrapperBody_proven : UpdateWrapperBody := by
  intro σ W w f A U s s1
  refine ⟨fun pre post a hA hs => ⟨fun e s2 h he => ?_, fun v s2 h e s3 h2 => ?_⟩, fun hs => ⟨fun pre post a s2 hU hp => ?_,
    fun s2 hp => ⟨fun e s3 h => ?_, fun s3 h => ?_⟩⟩⟩
  · have hb : assignAttr W w f a s1 = (.error e, s2) := by
      simp only [assignAttr, bind_run, tryE_run, h, he, Bool.false_eq_true, if_false]
    simp only [updateWrapper, bind_run, hA, forE_fails _ _ (assignAttr_ok W w f) a post e s1 s2 hb pre s hs]
  · have hb : assignAttr W w f a s1 = (.error e, s3) := by
      simp only [assignAttr, bind_run, tryE_run, h, pure_run, h2]
    simp only [updateWrapper, bind_run, hA, forE_fails _ _ (assignAttr_ok W w f) a post e s1 s3 hb pre s hs]
  · have key : ∀ e s3, updateAttr W w f a s2 = (.error e, s3) → updateWrapper W w f A U s = (.error e, s3) := by
      intro e s3 hb
      simp only [updateWrapper, bind_run, forE_steps _ _ (assignAttr_ok W w f) _ s s1 hs, hU,
        forE_fails _ _ (updateAttr_ok W w f) a post e s2 s3 hb pre s1 hp]
    refine ⟨fun e s3 h => key e s3 ?_, fun t s3 h => ⟨fun e s4 h2 => key e s4 ?_, fun u s4 h2 =>
      ⟨fun e s5 h3 he => key e s5 ?_, fun v s5 h3 e s6 h4 => key e s6 ?_⟩⟩⟩
    · simp only [updateAttr, bind_run, h]
    · simp only [updateAttr, bind_run, h, h2]
    · simp only [updateAttr, bind_run, h, h2, EWorld.make, tryD_err W _ _ _ _ _ _ h3 he]
    · simp only [updateAttr, bind_run, h, h2, EWorld.make, tryD_ok W _ _ _ _ _ _ h3, h4]
  · simp only [updateWrapper, bind_run, forE_steps _ _ (assignAttr_ok W w f) _ s s1 hs,
      forE_steps _ _ (updateAttr_ok W w f) _ s1 s2 hp, h]
  · simp only [updateWrapper, bind_run, forE_steps _ _ (assignAttr_ok W w f) _ s s1 hs,
      forE_steps _ _ (updateAttr_ok W w f) _ s1 s2 hp, h, pure_run]

/-! ### `wraps` -/

/-- `wraps(wrapped, assigned, updated)`, for any objects, `none` being an argument left out, whose default is
`WRAPPER_ASSIGNMENTS` or `WRAPPER_UPDATES`: the six names and `('__dict__',)`.

* `functools.Placeholder` as any of the three is the `TypeError` of `partial`; anything else gives a decorator.
* The decorator applied to one object is `update_wrapper` of it with those three arguments; keyword arguments of that
  call replace them; a second positional argument, which would be `wrapped` again, and a missing first are
  `update_wrapper`'s `TypeError`s, and nothing runs. -/
def WrapsIs (wr : {σ : Type} → EWorld σ → Ref → Option Ref → Option Ref → Py (Fn Ref)) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (f : Ref) (a u : Option Ref),
    let A := a.getD (W.glob "WRAPPER_ASSIGNMENTS")
    let U := u.getD (W.glob "WRAPPER_UPDATES")
    W.names (W.glob "WRAPPER_ASSIGNMENTS") =
      ["__module__", "__name__", "__qualname__", "__doc__", "__annotate__", "__type_params__"] ∧
    W.names (W.glob "WRAPPER_UPDATES") = ["__dict__"] ∧
    (f = W.glob "Placeholder" ∨ A = W.glob "Placeholder" ∨ U = W.glob "Placeholder" →
      wr W f a u = .error (.typeError "Placeholder cannot be passed as a keyword argument")) ∧
    (f ≠ W.glob "Placeholder" → A ≠ W.glob "Placeholder" → U ≠ W.glob "Placeholder" → ∃ p, wr W f a u = .ok p ∧
      (∀ w, decorate W p [w] [] = updateWrapper W w f A U) ∧
      (∀ w x, decorate W p [w] [("wrapped", x)] = updateWrapper W w x A U ∧
        decorate W p [w] [("assigned", x)] = updateWrapper W w f x U ∧
        decorate W p [w] [("updated", x)] = updateWrapper W w f A x ∧
        decorate W p [] [("wrapper", w)] = updateWrapper W w f A U) ∧
      (∀ w x more s, decorate W p (w :: x :: more) [] s =
        (.error (.typeError "update_wrapper() got multiple values for argument 'wrapped'"), s)) ∧
      (∀ s, decorate W p [] [] s =
        (.error (.typeError "update_wrapper() missing 1 required positional argument: 'wrapper'"), s)))

def WrapsBody : Prop := WrapsIs (fun {_} W f a u => wraps W f a u)

theorem wraps_ok (W : EWorld σ) (f : Ref) (a u : Option Ref) (h1 : f ≠ W.glob "Placeholder")
    (h2 : a.getD (W.glob "WRAPPER_ASSIGNMENTS") ≠ W.glob "Placeholder")
    (h3 : u.getD (W.glob "WRAPPER_UPDATES") ≠ W.glob "Placeholder") :
    wraps W f a u = .ok (.pobj none none (.base updateWrapperId) []
      [("wrapped", f), ("assigned", a.getD (W.glob "WRAPPER_ASSIGNMENTS")),
        ("updated", u.getD (W.glob "WRAPPER_UPDATES"))] 0) := by
  simp only [wraps, asArg, h1, h2, h3, if_false]
  rfl

theorem wrapsBody_proven : WrapsBody := by
  intro σ W f a u A U
  refine ⟨W.assigned_names, W.updated_names, ?_, fun h1 h2 h3 => ⟨_, wraps_ok W f a u h1 h2 h3, ?_, ?_, ?_, ?_⟩⟩
  · intro h
    simp only [wraps, asArg]
    by_cases h1 : f = W.glob "Placeholder"
    · simp only [h1, if_true]; rfl
    · by_cases h2 : A = W.glob "Placeholder"
      · simp only [h1, if_false, show a.getD (W.glob "WRAPPER_ASSIGNMENTS") = _ from h2, if_true]; rfl
      · have h3 : U = W.glob "Placeholder" := by
          rcases h with h | h | h
          · exact absurd h h1
          · exact absurd h h2
          · exact h
        simp only [h1, if_false, show ¬(a.getD (W.glob "WRAPPER_ASSIGNMENTS") = _) from h2,
          show u.getD (W.glob "WRAPPER_UPDATES") = _ from h3, if_true]; rfl
  · intro w; rfl
  · intro w x; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro w x more s
    cases more with
    | nil => rfl
    | cons y more => cases more <;> rfl
  · intro s
    have e : bindParams "update_wrapper" ["wrapper", "wrapped", "assigned", "updated"] 2 []
        [("wrapped", f), ("assigned", a.getD (W.glob "WRAPPER_ASSIGNMENTS")), ("updated", u.getD (W.glob "WRAPPER_UPDATES"))] =
        .error (.typeError ("update_wrapper() missing " ++ toString 1 ++ " required positional argument" ++ "" ++ ": " ++
          quoteNames ["wrapper"])) := rfl
    show decorate W (.pobj none none (.base updateWrapperId) [] _ 0) [] [] s = _
    have e' : decorate W (.pobj none none (.base updateWrapperId) []
      [("wrapped", f), ("assigned", a.getD (W.glob "WRAPPER_ASSIGNMENTS")), ("updated", u.getD (W.glob "WRAPPER_UPDATES"))] 0)
        [] [] s = updateWrapperCall W [] [("wrapped", f), ("assigned", a.getD (W.glob "WRAPPER_ASSIGNMENTS")),
          ("updated", u.getD (W.glob "WRAPPER_UPDATES"))] s := rfl
    rw [e']
    simp only [updateWrapperCall, bind_run, lift_run, e]
    exact congrArg (fun m => ((.error (.typeError m) : Py Ref), s)) (by decide +kernel)

/-! ### `_warn_python_reduce_kwargs` -/

/-- `_warn_python_reduce_kwargs(py_reduce)` and the function it returns.

* It makes one new function and returns what `update_wrapper(wrapper, py_reduce)` with the default names returns or
  raises, so the wrapper with `py_reduce`'s `__name__`, `__doc__` and the rest, and `__wrapped__`
  (`UpdateWrapperBody`); on the placeholder `py_reduce` it is `partial`'s `TypeError`, and no function is made.
* A call of the wrapper with `function` or `sequence` among the keywords calls `warnings.warn` once, with the text,
  the class `DeprecationWarning` and `skip_file_prefixes` a tuple of the directory of `functools.py`; an exception of
  that call is the outcome, `py_reduce` not being run. Then, and in every other call at once, the outcome is that of
  `py_reduce` with the arguments as they came. -/
def ReduceWarnIs (outer : {σ : Type} → EWorld σ → Ref → EM σ Ref)
    (inner : {σ : Type} → EWorld σ → String → Ref → List Ref → List (String × Ref) → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (file : String) (r : Ref) (args : List Ref) (kw : List (String × Ref)) (s : σ),
    W.glob "WRAPPER_ASSIGNMENTS" ≠ W.glob "Placeholder" → W.glob "WRAPPER_UPDATES" ≠ W.glob "Placeholder" →
    (r = W.glob "Placeholder" →
      outer W r s = (.error (.typeError "Placeholder cannot be passed as a keyword argument"), s)) ∧
    (r ≠ W.glob "Placeholder" → outer W r s =
      updateWrapper W (W.new (.reduceWrapper r) s).1 r (W.glob "WRAPPER_ASSIGNMENTS") (W.glob "WRAPPER_UPDATES")
        (W.new (.reduceWrapper r) s).2) ∧
    (("function" ∉ kw.map (·.1) ∧ "sequence" ∉ kw.map (·.1)) → inner W file r args kw s = W.call r args kw s) ∧
    (("function" ∈ kw.map (·.1) ∨ "sequence" ∈ kw.map (·.1)) →
      let t := W.new (.strs [String.ofList (dirname file.toList)]) s
      let warned := W.call (W.glob "warnings.warn")
        [W.str ("Calling functools.reduce with keyword arguments \"function\" or \"sequence\" is deprecated in " ++
          "Python 3.14 and will be forbidden in Python 3.16."), W.glob "DeprecationWarning"]
        [("skip_file_prefixes", t.1)] t.2
      Stops warned (inner W file r args kw s) ∧
      (∀ x s1, warned = (.ok x, s1) → inner W file r args kw s = W.call r args kw s1))

def ReduceWarnBody : Prop :=
  ReduceWarnIs (fun {_} W r => warnPythonReduce W r) (fun {_} W file r args kw => reduceWrapper W file r args kw)

theorem reduceKw_text : reduceKwMessage = "Calling functools.reduce with keyword arguments \"function\" or \"sequence\" is deprecated in " ++
          "Python 3.14 and will be forbidden in Python 3.16." := by decide +kernel

theorem reduceWarnBody_proven : ReduceWarnBody := by
  intro σ W file r args kw s hA hU
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (wrapsBody_proven σ W r none none).2.2.1 (Or.inl h)
    simp only [warnPythonReduce, bind_run, lift_run, this]
  · simp only [warnPythonReduce, bind_run, lift_run, wraps_ok W r none none h hA hU, EWorld.make]
    rfl
  · have hn : ¬("function" ∈ kw.map (·.1) ∨ "sequence" ∈ kw.map (·.1)) := fun x => x.elim h.1 h.2
    simp only [reduceWrapper, bind_run, ite_run, if_neg hn, pure_run]
  · intro t warned
    have key : reduceWrapper W file r args kw s = match warned with
        | (.error e, s) => (.error e, s)
        | (.ok _, s) => W.call r args kw s := by
      simp only [reduceWrapper, bind_run, ite_run, if_pos h, pure_run, EWorld.make, reduceKw_text, warned, t]
      generalize W.call _ _ _ _ = q
      rcases q with ⟨_ | _, _⟩ <;> rfl
    refine ⟨fun e s1 h1 => ?_, fun x s1 h1 => ?_⟩
    · show reduceWrapper W file r args kw s = _
      rw [key, h1]
    · show reduceWrapper W file r args kw s = _
      rw [key, h1]

/-! ### `lru_cache` -/

/-- `lru_cache(maxsize=128, typed=False)`, for any objects; `none` is an argument left out.

* `maxsize` an `int` (`isinstance`, whose exception comes out, as do those of `maxsize < 0`, an `int` subclass's own
  `__lt__`, and of its truth test): the result is the decorator, which will use `0` when `maxsize < 0` is true and
  otherwise the object `maxsize` itself, and the object `typed`.
* Otherwise `maxsize` callable and `typed` a `bool`: the function was passed directly, so the result is its cached
  function with `maxsize` 128. Otherwise anything but `None` is the `TypeError`, a callable with a `typed` that is no
  `bool` included, and `None` gives the decorator.
* Making a cached function (`wrap user m t`, for the decorator and the direct form) calls
  `_lru_cache_wrapper(user, m, t, _CacheInfo)`, sets `cache_parameters` on what that gives to a function returning
  `{'maxsize': m, 'typed': t}` with those objects, and is then `update_wrapper(wrapper, user)` with the default names:
  the cached function with the names of `user` and `__wrapped__`, or its exception (`UpdateWrapperBody`). The first
  exception on the way is the outcome. -/
def LruCacheIs (lru : {σ : Type} → EWorld σ → Option Ref → Option Ref → EM σ LruOut)
    (wrap : {σ : Type} → EWorld σ → Ref → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (m? t? : Option Ref) (s : σ),
    let m := m?.getD (W.int 128)
    let t := t?.getD (W.bool false)
    let r := lru W m? t? s
    Stops (W.isinst m .int s) r ∧
    (∀ s1, W.isinst m .int s = (.ok true, s1) →
      Stops (W.cmp .lt m (W.int 0) s1) r ∧
      (∀ c s2, W.cmp .lt m (W.int 0) s1 = (.ok c, s2) →
        Stops (W.truth c s2) r ∧
        (∀ b s3, W.truth c s2 = (.ok b, s3) → r = (.ok (.decorator (if b then W.int 0 else m) t), s3)))) ∧
    (∀ s1, W.isinst m .int s = (.ok false, s1) →
      (W.callable m s1 = false →
        r = (if m = W.none then .ok (.decorator m t)
          else .error (.typeError "Expected first argument to be an integer, a callable, or None"), s1)) ∧
      (W.callable m s1 = true →
        Stops (W.isinst t .bool s1) r ∧
        (∀ s2, W.isinst t .bool s1 = (.ok false, s2) →
          r = (if m = W.none then .ok (.decorator m t)
            else .error (.typeError "Expected first argument to be an integer, a callable, or None"), s2)) ∧
        (∀ s2, W.isinst t .bool s1 = (.ok true, s2) →
          Stops (wrap W m (W.int 128) t s2) r ∧
          (∀ w s3, wrap W m (W.int 128) t s2 = (.ok w, s3) → r = (.ok (.cached w), s3))))) ∧
    (∀ (user m t : Ref),
      let made := W.call (W.glob "_lru_cache_wrapper") [user, m, t, W.glob "_CacheInfo"] [] s
      Stops made (wrap W user m t s) ∧
      (∀ w s1, made = (.ok w, s1) →
        let p := W.new (.params m t) s1
        Stops (W.setattr w "cache_parameters" p.1 p.2) (wrap W user m t s) ∧
        paramsCall (.params m t) = some [("maxsize", m), ("typed", t)] ∧
        (∀ s2, W.setattr w "cache_parameters" p.1 p.2 = (.ok (), s2) →
          wrap W user m t s =
            updateWrapper W w user (W.glob "WRAPPER_ASSIGNMENTS") (W.glob "WRAPPER_UPDATES") s2)))

def LruCacheBody : Prop :=
  LruCacheIs (fun {_} W m t => lruCache W m t) (fun {_} W u m t => lruWrap W u m t)

theorem lruCacheBody_proven : LruCacheBody := by
  intro σ W m? t? s m t r
  have hr : r = lruCache W m? t? s := rfl
  refine ⟨fun e s1 h => ?_, fun s1 h => ⟨fun e s2 h2 => ?_, fun c s2 h2 => ⟨fun e s3 h3 => ?_, fun b s3 h3 => ?_⟩⟩,
    fun s1 h => ⟨fun hc => ?_, fun hc => ⟨fun e s2 h2 => ?_, fun s2 h2 => ?_, fun s2 h2 => ⟨fun e s3 h3 => ?_,
      fun w s3 h3 => ?_⟩⟩⟩, fun user m t => ⟨fun e s1 h => ?_, fun w s1 h => ⟨fun e s2 h2 => ?_, rfl, fun s2 h2 => ?_⟩⟩⟩
  · rw [hr]; simp only [lruCache, bind_run]; rw [h]
  · rw [hr]; simp only [lruCache, bind_run]; rw [h]; simp only [ite_run, if_true, bind_run]; rw [h2]
  · rw [hr]; simp only [lruCache, bind_run]; rw [h]; simp only [ite_run, if_true, bind_run]; rw [h2]; simp only []; rw [h3]
  · rw [hr]; simp only [lruCache, bind_run]; rw [h]; simp only [ite_run, if_true, bind_run]; rw [h2]; simp only []; rw [h3]
    cases b <;> rfl
  · rw [hr]; simp only [lruCache, bind_run]; rw [h]
    simp only [ite_run, Bool.false_eq_true, if_false, bind_run, EWorld.isCallable, show W.callable (m?.getD (W.int 128)) s1 = false from hc,
      pure_run, raise_run]
    by_cases hn : m = W.none
    · rw [if_neg (by simpa using hn), if_pos hn]
    · rw [if_pos (by simpa using hn), if_neg hn]; rfl
  · rw [hr]; simp only [lruCache, bind_run]; rw [h]
    simp only [ite_run, Bool.false_eq_true, if_false, bind_run, EWorld.isCallable, show W.callable (m?.getD (W.int 128)) s1 = true from hc, if_true]
    rw [h2]
  · rw [hr]; simp only [lruCache, bind_run]; rw [h]
    simp only [ite_run, Bool.false_eq_true, if_false, bind_run, EWorld.isCallable, show W.callable (m?.getD (W.int 128)) s1 = true from hc, if_true]
    rw [h2]
    simp only [Bool.false_eq_true, if_false, pure_run, raise_run]
    by_cases hn : m = W.none
    · rw [if_neg (by simpa using hn), if_pos hn]
    · rw [if_pos (by simpa using hn), if_neg hn]; rfl
  · rw [hr]; simp only [lruCache, bind_run]; rw [h]
    simp only [ite_run, Bool.false_eq_true, if_false, bind_run, EWorld.isCallable, show W.callable (m?.getD (W.int 128)) s1 = true from hc, if_true]
    rw [h2]; simp only [if_true]
    rw [show lruWrap W (m?.getD (W.int 128)) (W.int 128) (t?.getD (W.bool false)) s2 = _ from h3]
  · rw [hr]; simp only [lruCache, bind_run]; rw [h]
    simp only [ite_run, Bool.false_eq_true, if_false, bind_run, EWorld.isCallable, show W.callable (m?.getD (W.int 128)) s1 = true from hc, if_true]
    rw [h2]; simp only [if_true]
    rw [show lruWrap W (m?.getD (W.int 128)) (W.int 128) (t?.getD (W.bool false)) s2 = _ from h3]; rfl
  · simp only [lruWrap, bind_run]; rw [h]
  · simp only [lruWrap, bind_run]; rw [h]; simp only [EWorld.make]; rw [h2]
  · simp only [lruWrap, bind_run]; rw [h]; simp only [EWorld.make]; rw [h2]

end

end PyLean.CoreLibs.Functools.Eff
