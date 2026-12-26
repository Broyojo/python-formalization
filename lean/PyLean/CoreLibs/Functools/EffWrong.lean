import PyLean.CoreLibs.Functools.EffTape
import PyLean.CoreLibs.Functools.EffUnique
import PyLean.CoreLibs.Functools.EffRegTape

/-!
Wrong functions that the statements of the `Eff` files reject, most of them ones that an earlier statement let through.
For most rows `EffUnique.lean` shows that nothing but the mirror satisfies the statement, so running the two in the world
of `EffTape.lean` is enough.
-/

namespace PyLean.CoreLibs.Functools.Eff

open PyLean PyLean.CoreLibs.Functools PyLean.CoreLibs.Functools.Eff.Tape

/-- Outcomes 0 are ordinary values, 1 a `ValueError`, 2 an `AttributeError`. -/
def t0 (tape : List Nat) (more : List (String × List String) := []) : TS :=
  ⟨more ++ [("get", ["o2", "!V", "!A"]), ("set", ["ok", "!V", "!A", "!T"]), ("call", ["o3", "!V", "!A"]), ("truth", ["True", "False", "!V"]),
    ("cmp", ["o2", "!V"]), ("repr", ["str:r", "!V"]), ("format", ["str:f", "!V"]), ("iter", ["o5", "!V"]),
    ("next", ["stop", "o2", "!V"]), ("len", ["int:4", "int:3"]), ("item", ["o2", "glob:Placeholder"]), ("binop", ["o2", "!V"]),
    ("__class__", ["o2", "glob:int", "glob:bool", "glob:partial", "glob:partialmethod", "glob:tuple", "glob:staticmethod", "!V"])],
   tape, []⟩

abbrev O (s : String) : Ref := ofLab s

section
variable {σ : Type}

theorem wrongUpdateWrapper :
    -- `__wrapped__` missing; set first; `wrapped` returned; an `AttributeError` of a `setattr` swallowed
    ¬UpdateWrapperIs (fun {_} W w f A U => do
      forE (assignAttr W w f) (W.names A); forE (updateAttr W w f) (W.names U); pure w) ∧
    ¬UpdateWrapperIs (fun {_} W w f A U => do
      W.setattr w "__wrapped__" f; forE (assignAttr W w f) (W.names A); forE (updateAttr W w f) (W.names U); pure w) ∧
    ¬UpdateWrapperIs (fun {_} W w f A U => do let _ ← updateWrapper W w f A U; pure f) ∧
    ¬UpdateWrapperIs (fun {_} W w f A U => do
      forE (fun a => tryE (assignAttr W w f a) W.isAttr (pure ())) (W.names A)
      updateWrapper W w f (W.glob "x") U) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (updateWrapper_unique h tape (O "o2") (O "o3") (O "names:") (O "names:") (t0 [])) (by decide +kernel)
  · exact absurd (updateWrapper_unique h tape (O "o2") (O "o3") (O "names:a") (O "names:") (t0 [])) (by decide +kernel)
  · exact absurd (updateWrapper_unique h tape (O "o2") (O "o3") (O "names:") (O "names:") (t0 [])) (by decide +kernel)
  · exact absurd (updateWrapper_unique h tape (O "o2") (O "o3") (O "names:a") (O "names:") (t0 [0, 2])) (by decide +kernel)

theorem wrongWraps :
    -- another default for `updated`; a Placeholder taken; the keywords of the decorator ignored
    ¬WrapsIs (fun {_} W f a u => wraps W f a (some (u.getD (W.glob "WRAPPER_ASSIGNMENTS")))) ∧
    ¬WrapsIs (fun {_} W f a u => .ok (.pobj none none (.base updateWrapperId) []
      [("wrapped", f), ("assigned", a.getD (W.glob "WRAPPER_ASSIGNMENTS")), ("updated", u.getD (W.glob "WRAPPER_UPDATES"))] 0)) ∧
    ¬WrapsIs (fun {_} W f a u => match wraps W f a u with
      | .ok _ => .ok (.pobj none none (.base updateWrapperId) [] [("wrapped", f)] 0)
      | .error e => .error e) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, h1, h2, _⟩ := (h TS tape (O "o3") (some (O "names:")) none).2.2.2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have e : wraps tape (O "o3") (some (O "names:")) (some (tape.glob "WRAPPER_ASSIGNMENTS")) = .ok p := h1
    rw [wraps_ok _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)] at e
    cases e
    exact absurd (congrFun (h2 (O "o2")) (t0 [])) (by decide +kernel)
  · exact nomatch (h TS tape (tape.glob "Placeholder") none none).2.2.1 (.inl rfl)
  · obtain ⟨p, h1, h2, _⟩ := (h TS tape (O "o3") (some (O "names:")) none).2.2.2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [wraps_ok tape (O "o3") (some (O "names:")) none (by decide +kernel) (by decide +kernel) (by decide +kernel)] at h1
    cases h1
    exact absurd (congrFun (h2 (O "o2")) (t0 [])) (by decide +kernel)

theorem wrongReduceWarn :
    -- the bare wrapper returned; a `UserWarning`; no `skip_file_prefixes`; an exception of `warn` swallowed
    ¬ReduceWarnIs (fun {_} W r => W.make (.reduceWrapper r)) (fun {_} W file r args kw => reduceWrapper W file r args kw) ∧
    ¬ReduceWarnIs (fun {_} W r => warnPythonReduce W r) (fun {_} W _ r args kw => do
      let _ ← W.call (W.glob "warnings.warn") [W.str reduceKwMessage, W.glob "UserWarning"] []
      W.call r args kw) ∧
    ¬ReduceWarnIs (fun {_} W r => warnPythonReduce W r) (fun {_} W file r args kw =>
      tryE (reduceWrapper W file r args kw) (fun _ => true) (W.call r args kw)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (reduceWarn_unique h tape (by decide +kernel) (by decide +kernel) "/a/b" (O "o2") [] [] (t0 [1])).1
      (by decide +kernel)
  · exact absurd (reduceWarn_unique h tape (by decide +kernel) (by decide +kernel) "/a/b" (O "o2") []
      [("function", O "o3")] (t0 [])).2 (by decide +kernel)
  · exact absurd (reduceWarn_unique h tape (by decide +kernel) (by decide +kernel) "/a/b" (O "o2") []
      [("function", O "o3")] (t0 [1])).2 (by decide +kernel)

theorem wrongLruCache :
    -- the default 128 for `None`; a negative `maxsize` kept; `typed` not looked at for a callable; the wrapper without
    -- its names; `cache_parameters` left out
    ¬LruCacheIs (fun {_} W m t => lruCache W (if m = some W.none then none else m) t) (fun {_} W u m t => lruWrap W u m t) ∧
    ¬LruCacheIs (fun {_} W m t => do
      if ← W.isinst (m.getD (W.int 128)) .int then return .decorator (m.getD (W.int 128)) (t.getD (W.bool false))
      else lruCache W m t) (fun {_} W u m t => lruWrap W u m t) ∧
    ¬LruCacheIs (fun {_} W m _ => lruCache W m none) (fun {_} W u m t => lruWrap W u m t) ∧
    ¬LruCacheIs (fun {_} W m t => lruCache W m t) (fun {_} W u m t => do
      let w ← W.call (W.glob "_lru_cache_wrapper") [u, m, t, W.glob "_CacheInfo"] []
      let p ← W.make (.params m t)
      W.setattr w "cache_parameters" p
      pure w) ∧
    ¬LruCacheIs (fun {_} W m t => lruCache W m t) (fun {_} W u m t => do
      let w ← W.call (W.glob "_lru_cache_wrapper") [u, m, t, W.glob "_CacheInfo"] []
      updateWrapper W w u (W.glob "WRAPPER_ASSIGNMENTS") (W.glob "WRAPPER_UPDATES")) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((lruCache_unique h tape).2 (some tape.none) none (t0 [])) (by decide +kernel)
  · exact absurd ((lruCache_unique h tape).2 (some (O "int:-3")) none (t0 [])) (by decide +kernel)
  · exact absurd ((lruCache_unique h tape).2 (some (O "int:3")) (some (O "True")) (t0 [])) (by decide +kernel)
  · exact absurd ((lruCache_unique h tape).1 (O "o2") (O "int:3") (O "True") (t0 [])) (by decide +kernel)
  · exact absurd ((lruCache_unique h tape).1 (O "o2") (O "int:3") (O "True") (t0 [])) (by decide +kernel)

/-- `total_ordering` without the assignment to `__name__`. -/
def noNames (W : EWorld σ) (cls : Ref) : EM σ Ref := do
  let roots ← rootsE W cls ordOps
  match maxRoot roots with
  | none => raise (.valueError noRootMsg)
  | some root => do
    forE (fun p => if p.1 ∈ roots then pure () else W.setattr cls p.1.name (W.glob p.2)) (genTable root)
    pure cls

theorem wrongTotalOrdering :
    -- no `__name__`; an exception of a read swallowed; something else returned; a class without a root accepted
    ¬TotalOrderingIs (fun {_} W cls => noNames W cls) ∧
    ¬TotalOrderingIs (fun {_} W cls => tryE (totalOrderingE W cls) (fun _ => true) (pure cls)) ∧
    ¬TotalOrderingIs (fun {_} W cls => do let _ ← totalOrderingE W cls; pure W.none) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (totalOrdering_unique h tape (O "o2") (t0 [] [("__lt__", ["objattr:__lt__"])])) (by decide +kernel)
  · exact absurd (totalOrdering_unique h tape (O "o2") (t0 [1])) (by decide +kernel)
  · exact absurd (totalOrdering_unique h tape (O "o2") (t0 [])) (by decide +kernel)

theorem wrongCmpToKey :
    -- a truth value instead of the object; the operands swapped; `other` read first; an identity hash
    ¬CmpToKeyIs (fun {_} W m op x y => do let r ← keyCompare W m op x y; pure (W.bool (← W.truth r)))
      (fun {_} W m a k => keyNewE W m a k) (classHash "K" kNamespace) ∧
    ¬CmpToKeyIs (fun {_} W m op x y => keyCompare W m op y x)
      (fun {_} W m a k => keyNewE W m a k) (classHash "K" kNamespace) ∧
    ¬CmpToKeyIs (fun {_} W m op x y => do let _ ← W.getattr y "obj"; keyCompare W m op x y)
      (fun {_} W m a k => keyNewE W m a k) (classHash "K" kNamespace) ∧
    ¬CmpToKeyIs (fun {_} W m op x y => keyCompare W m op x y)
      (fun {_} W m a k => keyNewE W m a k) (fun x => .ok x) ∧
    -- `K(1, 2)` taking the first argument
    ¬CmpToKeyIs (fun {_} W m op x y => keyCompare W m op x y)
      (fun {_} W m a k => keyNewE W m (a.take 1) k) (classHash "K" kNamespace) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (cmpToKey_unique h tape (O "o3") .lt (O "o2") (O "o0") (t0 [])).1 (by decide +kernel)
  · exact absurd (cmpToKey_unique h tape (O "o3") .lt (O "o2") (O "o0") (t0 [])).1 (by decide +kernel)
  · exact absurd (cmpToKey_unique h tape (O "o3") .lt (O "o2") (O "o0") (t0 [])).1 (by decide +kernel)
  · exact absurd (cmpToKey_unique h tape (O "o3") .lt (O "o2") (O "o0") (t0 [])).2 (by decide +kernel)
  · exact absurd (h TS tape (O "o3") (O "o2") (O "o0") (t0 [])).2.2.1.2.2.1 (by decide +kernel)

theorem wrongInitSubclass :
    -- nothing raised; keywords refused in another way; the name read of another object
    ¬InitSubclassIs (fun {_} _ _ _ _ => pure ()) (fun {_} W n _ => W.make (.cls n)) ∧
    ¬InitSubclassIs (fun {_} W c a k => if k.isEmpty then initSubclass W c a k else raise (.typeError "takes no keyword arguments"))
      (fun {_} W n k => subclassPlaceholder W n k) ∧
    ¬InitSubclassIs (fun {_} W c a k => initSubclass W c a k) (fun {_} W n _ => W.make (.cls n)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((initSubclass_unique h tape).1 (O "o2") [] [] (t0 [])) (by decide +kernel)
  · exact absurd ((initSubclass_unique h tape).1 (O "o2") [] [("x", O "o3")] (t0 [])) (by decide +kernel)
  · exact absurd ((initSubclass_unique h tape).2 "S" [] (t0 [])) (by decide +kernel)

theorem wrongSingledispatch :
    -- without `update_wrapper`; an exception of `__name__` swallowed; the implementation returned and not called; the
    -- keywords lost
    ¬SingledispatchIs (fun {_} W f => do let _ ← W.getattr f "__name__"; W.make (.sdFunction "wrapper" f))
      (fun {_} W n d a k => sdWrapperCall W n d a k) ∧
    ¬SingledispatchIs (fun {_} W f => tryE (singledispatchE W f) (fun _ => true) (W.make (.sdFunction "wrapper" f)))
      (fun {_} W n d a k => sdWrapperCall W n d a k) ∧
    ¬SingledispatchIs (fun {_} W f => singledispatchE W f)
      (fun {_} W _ d a _ => do d (← W.getattr (a.headD 0) "__class__")) ∧
    ¬SingledispatchIs (fun {_} W f => singledispatchE W f) (fun {_} W n d a _ => sdWrapperCall W n d a []) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((singledispatch_unique h tape).1 (O "o2") (t0 [])) (by decide +kernel)
  · exact absurd ((singledispatch_unique h tape).1 (O "o2") (t0 [1])) (by decide +kernel)
  · exact absurd ((singledispatch_unique h tape).2 (O "str:f") (fun _ => pure (O "o3")) [O "o2"] [] (t0 [])) (by decide +kernel)
  · exact absurd ((singledispatch_unique h tape).2 (O "str:f") (fun _ => pure (O "o3")) [O "o2"] [("a", O "o2")] (t0 []))
      (by decide +kernel)

/-- A world for `register`: 1 and 2 are ABCs, 3 a class whose `__abstractmethods__` raises a `ValueError`; 10 and 11 are
functions with the first hint 1 and `1 | 2`, 12 one without annotations, 13 one whose hint is no class; 50 is `1 | 2`. -/
def regW : SWorld SDVars := { lazyW with
  toEWorld := { lazyW.toEWorld with
    getattr := fun o a =>
      if a = "__annotate__" ∧ 10 ≤ o ∧ o < 14 then pure (if o = 12 then 99 else 98)
      else if a = "items" then pure (o + 1000) else if a = "__args__" then pure 5000
      else if o = 3 then raise (.valueError "v") else lazyW.getattr o a
    isinst := fun o K => pure (decide ((K = .cls ∧ o < 4) ∨ (K = .unionType ∧ o = 50)))
    call := fun f args _ => pure (match args with | [fn] => 6000 + fn | _ => f + 1000)
    iter := fun o => pure (o + 1000)
    next := fun o => pure (some (o + 1000))
    unpack2 := fun o => pure (85, if o = 10010 then 1 else if o = 10011 then 50 else 60)
    repr := fun o => pure (if o = 85 then "'x'" else "r") }
  seq := fun o => if o = 5000 then pure [1, 2] else lazyW.seq o }

/-- The variables with something in the cache and no token. -/
def regV : SDVars := ⟨[(0, 100)], [(0, 100)], none⟩

/-- The end of `register` with another way to read `__abstractmethods__`, after `first`. -/
def storeV (first : {σ : Type} → SWorld σ → EM σ Unit) (has : {σ : Type} → SWorld σ → Ref → EM σ Bool) (W : SWorld σ)
    (cls func : Ref) : EM σ Ref := do
  if ← W.isinst cls .unionType then
    let args ← attrSeq W cls "__args__"
    W.put (fun v => { v with registry := args.foldl (fun r a => regSet r a func) v.registry })
  else W.put (fun v => { v with registry := regSet v.registry cls func })
  first W
  if ← (do if (← W.get).token = none then has W cls else pure false) then W.takeToken
  W.put (fun v => { v with cache := [] })
  pure func

theorem wrongRegister :
    -- every annotated function refused; one annotated with a union refused
    ¬RegisterIs (fun {_} W c => validE W c) (fun {_} W c f => storeE W c f) (fun {_} W c f => do
      if !(← validE W c) then raise (.typeError "x") else registerE W c f) (fun {_} W c f => registerWithE W c f) ∧
    ¬RegisterIs (fun {_} W c => W.isinst c .cls) (fun {_} W c f => storeE W c f) (fun {_} W c f => registerE W c f)
      (fun {_} W c f => registerWithE W c f) ∧
    -- a text without the `repr`s
    ¬RegisterIs (fun {_} W c => validE W c) (fun {_} W c f => storeE W c f) (fun {_} W c f =>
      tryE (registerE W c f) W.isType (raise (.typeError "Invalid first argument to `register()`")))
      (fun {_} W c f => registerWithE W c f) ∧
    -- `register(cls)` gives `None`, or the class; the function it gives registers under nothing
    ¬RegisterIs (fun {_} W c => validE W c) (fun {_} W c f => storeE W c f) (fun {_} W c f => do
      if (← validE W c) ∧ f = W.none then pure W.none else registerE W c f) (fun {_} W c f => registerWithE W c f) ∧
    ¬RegisterIs (fun {_} W c => validE W c) (fun {_} W c f => storeE W c f) (fun {_} W c f => registerE W c f)
      (fun {_} _ _ f => pure f) ∧
    -- a `StopIteration` of a test of a union's argument let through
    ¬RegisterIs (fun {_} W c => do
      if ← W.isinst c .cls then pure true
      else if ← W.isinst c .unionType then allE (fun a => W.isinst a .cls) (← attrSeq W c "__args__") else pure false)
      (fun {_} W c f => storeE W c f) (fun {_} W c f => registerE W c f) (fun {_} W c f => registerWithE W c f) ∧
    -- an annotated function given with another one accepted
    ¬RegisterIs (fun {_} W c => validE W c) (fun {_} W c f => storeE W c f) (fun {_} W c f => do
      if !(← validE W c) then registerE W c W.none else registerE W c f) (fun {_} W c f => registerWithE W c f) ∧
    -- an exception of `hasattr(cls, '__abstractmethods__')` taken as false; the cache emptied before that read
    ¬RegisterIs (fun {_} W c => validE W c) (fun {_} W c f => storeV (fun {_} _ => pure ())
      (fun {_} W c => tryE (hasattr W.toEWorld c "__abstractmethods__") (fun _ => true) (pure false)) W c f)
      (fun {_} W c f => registerE W c f) (fun {_} W c f => registerWithE W c f) ∧
    ¬RegisterIs (fun {_} W c => validE W c) (fun {_} W c f => storeV (fun {_} W => W.put (fun v => { v with cache := [] }))
      (fun {_} W c => hasattr W.toEWorld c "__abstractmethods__") W c f)
      (fun {_} W c f => registerE W c f) (fun {_} W c f => registerWithE W c f) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (register_unique h regW 10 99 regV).2.2.1 (by decide +kernel)
  · exact absurd (register_unique h regW 50 99 regV).1 (by decide +kernel)
  · exact absurd (register_unique h regW 13 99 regV).2.2.1 (by decide +kernel)
  · exact absurd (register_unique h regW 1 99 regV).2.2.1 (by decide +kernel)
  · exact absurd (register_unique h regW 1 101 regV).2.2.2 (by decide +kernel)
  · exact absurd (register_unique h { regW with
      isinst := fun o K => if o = 1 then raise .stopIteration else regW.isinst o K } 50 101 regV).1 (by decide +kernel)
  · exact absurd (register_unique h regW 10 101 regV).2.2.1 (by decide +kernel)
  · exact absurd (register_unique h regW 3 101 regV).2.1 (by decide +kernel)
  · exact absurd (register_unique h regW 3 101 regV).2.1 (by decide +kernel)

/-- `_find_impl` on a copy of the keys. -/
def findCopy (W : SWorld σ) (n : Nat) (cls : Ref) : EM σ Ref := do
  let bases ← attrSeq W cls "__mro__"
  let types ← filterE (relatedS W cls bases) ((← W.get).registry.map Prod.fst)
  let m ← findLoopS W cls none (← composeRest W n cls bases types)
  pure ((← W.get).implOf m W.none)

/-- `issubclass(3, 1)` registers 2: a new key while the keys are gone through. -/
def sizeW : SWorld SDVars := lazyWorld fun a b => do
  if a = 3 ∧ b = 1 then let _ ← registerE (lazyWorld fun a b => pure (lazyRel a b)) 2 102
  pure (lazyRel a b)

theorem wrongDispatch :
    -- what `_find_impl` found is not stored when `register` ran in it; nothing is ever stored
    ¬DispatchIs (fun {_} W n c => do
      let before := (← W.get).registry
      let i ← dispatchE W n c
      if (← W.get).registry ≠ before then W.put (fun v => { v with cache := [] })
      pure i) (fun {_} W n c => findImplS W n c) ∧
    ¬DispatchIs (fun {_} W n c => do
      let v ← W.get
      let i ← dispatchE W n c
      W.put (fun w => { w with cache := v.cache })
      pure i) (fun {_} W n c => findImplS W n c) ∧
    -- the token not looked at; an exception answered with the default implementation
    ¬DispatchIs (fun {_} W n c => dispatchE { W with abcToken := fun s => (W.vars s).token.getD 0 } n c)
      (fun {_} W n c => findImplS W n c) ∧
    ¬DispatchIs (fun {_} W n c => tryE (dispatchE W n c) (fun _ => true) (do pure ((← W.get).implOf (some 0) W.none)))
      (fun {_} W n c => findImplS W n c) ∧
    -- the keys copied first, so no `RuntimeError`; the implementation the match had at the start
    ¬FindIs (fun {_} W n c => findCopy W n c) (fun {_} W c l => findLoopS W c none l) ∧
    ¬FindIs (fun {_} W n c => do
      let v ← W.get
      let m ← findLoopS W c none (← composeS W n c)
      pure (v.implOf m W.none)) (fun {_} W c l => findLoopS W c none l) ∧
    -- the first match, without a look at the next class
    ¬FindLoopIs (fun {_} W _ l => do let v ← W.get; pure (l.find? v.has)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (dispatch_unique h find_is findLoop_is lazyW 5 3 lazyVars) (by decide +kernel)
  · exact absurd (dispatch_unique h find_is findLoop_is lazyW 5 3 lazyVars) (by decide +kernel)
  · exact absurd (dispatch_unique h find_is findLoop_is lazyW 5 0 ⟨[(0, 100)], [(0, 7)], some 5⟩) (by decide +kernel)
  · exact absurd (dispatch_unique h find_is findLoop_is lazyW 5 90 lazyVars) (by decide +kernel)
  · exact absurd (find_unique h findLoop_is sizeW 5 3 lazyVars) (by decide +kernel)
  · exact absurd (find_unique h findLoop_is (lazyWorld fun a b => do
      if a = 3 ∧ b = 1 then let _ ← registerE (lazyWorld fun a b => pure (lazyRel a b)) 1 102
      pure (lazyRel a b)) 5 3 lazyVars) (by decide +kernel)
  · exact absurd (findLoop_unique h lazyW 3 [3, 1, 2, 0] ⟨[(0, 100), (1, 101), (2, 102)], [], some 0⟩) (by decide +kernel)

theorem wrongDispatchAny :
    -- the default implementation for an object that is no class; an `AttributeError` for all of them; the token not looked at
    ¬DispatchAnyIs (fun {_} W n t d a => match a with
      | .cls c => dispatch W n t d c
      | _ => (.ok (d.registry.head?.map Prod.snd), tokenSync t d)) ∧
    ¬DispatchAnyIs (fun {_} W n t d a => match a with
      | .cls c => dispatch W n t d c
      | .noWeakref tn | .unhashable tn | .plain tn => dispatchAny W n t d (.plain tn)) ∧
    ¬DispatchAnyIs (fun {_} W n _ d a => dispatchAny W n (d.token.getD 0) d a) := by
  let d : Dispatcher Nat := ⟨[(0, 100)], [(0, some 7)], some 5, "f"⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact nomatch ((h Nat world0 5 5 d).1 "int" (.noWeakref "int") (by simp)).1
  · exact absurd ((h Nat world0 5 5 d).1 "int" (.noWeakref "int") (by simp)).1 (by decide +kernel)
  · exact absurd (congrArg Prod.fst ((h Nat world0 5 6 d).2.2.1 0 5 rfl (by decide))) (by decide +kernel)

theorem wrongSdmInit :
    -- everything refused; only callables accepted; a failure of `singledispatch` swallowed
    ¬SdmInitIs (fun {_} _ _ _ => raise (.typeError "x")) ∧
    ¬SdmInitIs (fun {_} W self f => do
      if ← W.isCallable f then sdmInitE W self f
      else raise (.typeError s!"{← W.repr f} is not callable or a descriptor")) ∧
    ¬SdmInitIs (fun {_} W self f => tryE (sdmInitE W self f) (fun _ => true) (W.setattr self "func" f)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (sdmInit_unique h tape (O "o3") (O "o2") (t0 [])) (by decide +kernel)
  · exact absurd (sdmInit_unique h tape (O "o3") (O "o1") (t0 [])) (by decide +kernel)
  · exact absurd (sdmInit_unique h tape (O "o3") (O "o2") (t0 [1])) (by decide +kernel)

theorem wrongSdmRepr :
    -- any exception of a read gives `?`; `__name__` first; the name shown by `repr`
    ¬SdmReprIs (fun {_} W self => tryE (sdmReprE W self) (fun _ => true) (pure "<single dispatch method descriptor ?>")) ∧
    ¬SdmReprIs (fun {_} W self => do
      let name ← nameE W (do W.getattr (← W.getattr self "func") "__name__") (do W.getattr (← W.getattr self "func") "__qualname__")
      pure s!"<single dispatch method descriptor {← W.format name}>") ∧
    ¬SdmReprIs (fun {_} W self => do
      let f ← W.getattr self "func"
      let name ← nameE W (W.getattr f "__qualname__") (W.getattr f "__name__")
      pure s!"<single dispatch method descriptor {← W.format name}>") := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (sdmRepr_unique h tape (O "o2") (t0 [1])) (by decide +kernel)
  · exact absurd (sdmRepr_unique h tape (O "o2") (t0 [])) (by decide +kernel)
  · exact absurd (sdmRepr_unique h tape (O "o2") (t0 [2])) (by decide +kernel)

theorem wrongGetRepr :
    -- any exception of a read gives `?`; always unbound; `repr` of the first `_obj`
    ¬GetReprIs (fun {_} W self => tryE (getReprE W self) (fun _ => true) (pure "<single dispatch method ?>")) ∧
    ¬GetReprIs (fun {_} W self => do
      let name ← nameE W (W.getattr self "__qualname__") (W.getattr self "__name__")
      let _ ← W.getattr self "_obj"
      pure s!"<single dispatch method {← W.format name}>") ∧
    ¬GetReprIs (fun {_} W self => do
      let name ← nameE W (W.getattr self "__qualname__") (W.getattr self "__name__")
      let o ← W.getattr self "_obj"
      let t ← W.format name
      if o = W.none then pure s!"<single dispatch method {t}>"
      else pure s!"<bound single dispatch method {t} of {← W.repr o}>") := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (getRepr_unique h tape (O "o2") (t0 [1])) (by decide +kernel)
  · exact absurd (getRepr_unique h tape (O "o2") (t0 [])) (by decide +kernel)
  · exact absurd (getRepr_unique h tape (O "o2") (t0 [])) (by decide +kernel)

theorem wrongGetGetattr :
    -- a default for a missing attribute; the error with a text; a sixth name
    ¬GetGetattrIs (fun {_} W self n => tryE (getGetattrE W self n) (fun e => W.isAttr e) (pure W.none)) ∧
    ¬GetGetattrIs (fun {_} W self n => if n ∉ lazyNames then raise (.named "AttributeError" n) else getGetattrE W self n) ∧
    ¬GetGetattrIs (fun {_} W self n => do W.getattr (← W.getattr (← W.getattr self "_unbound") "func") n) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (getGetattr_unique h tape (O "o2") "__name__" (t0 [0, 0, 2])) (by decide +kernel)
  · exact absurd (getGetattr_unique h tape (O "o2") "x" (t0 [])) (by decide +kernel)
  · exact absurd (getGetattr_unique h tape (O "o2") "__doc__" (t0 [])) (by decide +kernel)

theorem wrongGetCall :
    -- an exception of `hasattr` taken as "no `__get__`"; an object without `__get__` losing its first argument; the first
    -- argument always passed on; a message without the name
    ¬GetCallIs (fun {_} W self args kw => tryE (getCallE W self args kw) (fun _ => true) (W.call self args kw)) ∧
    ¬GetCallIs (fun {_} W self args kw => match args with
      | [] => getCallE W self [] kw
      | a :: args => do
        let d ← W.getattr self "_dispatch"
        let _ ← W.getattr self "_dispatch_arg_index"
        let c ← W.getattr a "__class__"
        let m ← W.call d [c] []
        if ← hasattr W m "__get__" then callImpl W self m (a :: args) kw else W.call m args kw) ∧
    ¬GetCallIs (fun {_} W self args kw => match args with
      | [] => raise (.typeError "requires at least 1 positional argument")
      | _ => getCallE W self args kw) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (getCall_unique h tape (O "o2") [O "o0"] [] (t0 [0, 0, 0, 0, 1] [("_dispatch_arg_index", ["int:0"])]))
      (by decide +kernel)
  · exact absurd (getCall_unique h tape (O "o2") [O "o0"] [] (t0 [0, 0, 0, 0, 2] [("_dispatch_arg_index", ["int:0"])]))
      (by decide +kernel)
  · exact absurd (getCall_unique h tape (O "o2") [] [] (t0 [])) (by decide +kernel)

/-- A table for `cached_property`: the first outcome of a call is `_NOT_FOUND`. -/
def tc (tape : List Nat) : TS := t0 tape [("call", ["glob:_NOT_FOUND", "o3", "!V"]), ("attrname", ["str:nm", "None", "str:n2"])]

/-- The same where the attribute name can raise or be any object. -/
def td (tape : List Nat) : TS := t0 tape [("attrname", ["str:nm", "None", "str:n2", "!V", "o3"])]

/-- `cached_property.__get__` with other ways to make the two texts: `names` for the reads and the `repr`s. -/
def cachedGetV (names : {σ : Type} → EWorld σ → Ref → Ref → EM σ (String × String)) (W : EWorld σ) (self inst : Ref) :
    EM σ Ref := do
  if inst = W.none then pure self else
  if (← W.getattr self "attrname") = W.none then raise (.typeError noNameMsg) else
  let cache ← tryE (W.getattr inst "__dict__") W.isAttr (do
    let (t, u) ← names W self inst
    raise (.typeError s!"No '__dict__' attribute on {t} instance to cache {u} property."))
  let get ← W.getattr cache "get"
  let val ← W.call get [← W.getattr self "attrname", W.glob "_NOT_FOUND"] []
  if val = W.glob "_NOT_FOUND" then
    let val ← W.call (← W.getattr self "func") [inst] []
    tryE (do W.setitem cache (← W.getattr self "attrname") val) W.isType (do
      let (t, u) ← names W self inst
      raise (.typeError
        s!"The '__dict__' attribute on {t} instance does not support item assignment for caching {u} property."))
    pure val
  else pure val

theorem wrongCachedGet :
    -- `func` run before `attrname` is looked at; a `__dict__` read again after the call; the value not stored; an exception
    -- made while a text is built shown as `?`, or as another `TypeError`; the name read before the type; the
    -- `attrname` of the first read in the text
    ¬CachedGetIs (fun {_} W self inst => do
      let _ ← W.call (← W.getattr self "func") [inst] []
      cachedGetE W self inst) ∧
    ¬CachedGetIs (fun {_} W self inst => do
      let v ← cachedGetE W self inst
      let _ ← W.getattr inst "__dict__"
      pure v) ∧
    ¬CachedGetIs (fun {_} W self inst => if inst = W.none then pure self else do
      if (← W.getattr self "attrname") = W.none then raise (.typeError noNameMsg) else
      let cache ← W.getattr inst "__dict__"
      let get ← W.getattr cache "get"
      let val ← W.call get [← W.getattr self "attrname", W.glob "_NOT_FOUND"] []
      if val = W.glob "_NOT_FOUND" then W.call (← W.getattr self "func") [inst] [] else pure val) ∧
    ¬CachedGetIs (fun {_} W self inst =>
      cachedGetV (fun {_} W self inst => tryE (cpNames W self inst) (fun _ => true) (pure ("?", "?"))) W self inst) ∧
    ¬CachedGetIs (fun {_} W self inst =>
      cachedGetV (fun {_} W self inst => tryE (cpNames W self inst) (fun _ => true) (raise (.typeError "x"))) W self inst) ∧
    ¬CachedGetIs (fun {_} W self inst =>
      cachedGetV (fun {_} W self inst => do
        let u ← W.repr (← W.getattr self "attrname")
        let t ← W.repr (← W.getattr (← W.type inst) "__name__")
        pure (t, u)) W self inst) ∧
    ¬CachedGetIs (fun {_} W self inst =>
      cachedGetV (fun {_} W self inst => do
        let t ← W.repr (← W.getattr (← W.type inst) "__name__")
        let a ← W.getattr self "attrname"
        pure (t, "'" ++ lab a ++ "'")) W self inst) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (cachedGet_unique h tape (O "o2") (O "o3") (tc [1, 1, 1])) (by decide +kernel)
  · exact absurd (cachedGet_unique h tape (O "o2") (O "o3") (tc [0, 0, 0, 0, 1])) (by decide +kernel)
  · exact absurd (cachedGet_unique h tape (O "o2") (O "o3") (tc [0, 0, 0, 0, 0, 0, 1, 0, 1])) (by decide +kernel)
  -- the store is a `TypeError`, and then `attrname` raises a `ValueError` for the text
  · exact absurd (cachedGet_unique h tape (O "o2") (O "o3") (td [0, 2, 3])) (by decide +kernel)
  · exact absurd (cachedGet_unique h tape (O "o2") (O "o3") (td [0, 2, 3])) (by decide +kernel)
  · let W : EWorld TS := { tape with
      getattr := fun o a => if a = "__name__" then raise (.valueError "n") else tape.getattr o a }
    exact absurd (cachedGet_unique h W (O "o2") (O "o3") (td [0, 2, 3])) (by decide +kernel)
  · exact absurd (cachedGet_unique h tape (O "o2") (O "o3") (td [0, 2, 0])) (by decide +kernel)

def tp (tape : List Nat) : TS := t0 tape [("_phcount", ["int:0", "int:1"]), ("args", ["tuple:o2"]), ("keywords", ["dict:a=o2"]),
  ("call", ["tuple:int:0,None", "o3", "!V"])]

theorem wrongPartialNew :
    -- a trailing Placeholder refused for `partial` only; the new keywords alone; a nested `partial` kept as it is
    ¬PartialNewIs (fun {_} W c f a k => if c = W.glob "PMsub" then partialNewE W c f (a.filter (· ≠ W.glob "Placeholder")) k
      else partialNewE W c f a k) ∧
    ¬PartialNewIs (fun {_} W c f a k => partialNewE { W with mergeDicts := fun _ b => pure b } W.none f a k *> partialNewE W c f a k) ∧
    ¬PartialNewIs (fun {_} W c f a k => partialNewE { W with isinst := fun o K => do let _ ← W.isinst o K; pure false } c f a k) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (partialNew_unique h tape (O "glob:PMsub") (O "o2") [O "glob:Placeholder"] [] (tp [])) (by decide +kernel)
  · exact absurd (partialNew_unique h tape (O "glob:Psub") (O "o2") [] [("b", O "o3")] (tp [3])) (by decide +kernel)
  · exact absurd (partialNew_unique h tape (O "glob:Psub") (O "o2") [] [("b", O "o3")] (tp [3])) (by decide +kernel)

theorem wrongPartialStore :
    -- the merger left out
    ¬PartialStoreIs (fun {_} W c f a k p _ => storePartial W c f a k p W.none) := by
  intro h
  have h1 := h TS tape (O "glob:Psub") (O "o2") (O "tuple:") (O "dict:") (O "int:0") (O "o3") (t0 [0, 0, 0, 0, 1])
  have h2 := ((((h1.2 (O "o4") (t0 [0, 0, 0, 0, 1]) (by decide +kernel)).2 () ⟨(t0 []).vals, [0, 0, 0, 1], ["set o4 func o2"]⟩
    (by decide +kernel)).2 () ⟨(t0 []).vals, [0, 0, 1], ["set o4 args tuple:", "set o4 func o2"]⟩ (by decide +kernel)).2 ()
    ⟨(t0 []).vals, [0, 1], ["set o4 keywords dict:", "set o4 args tuple:", "set o4 func o2"]⟩ (by decide +kernel)).2 ()
    ⟨(t0 []).vals, [1], ["set o4 _phcount int:0", "set o4 keywords dict:", "set o4 args tuple:", "set o4 func o2"]⟩ (by decide +kernel)
  exact absurd (h2.1 (.valueError "v") ⟨(t0 []).vals, [], ["set o4 _merger o3", "set o4 _phcount int:0", "set o4 keywords dict:",
    "set o4 args tuple:", "set o4 func o2"]⟩ (by decide +kernel)) (by decide +kernel)

theorem wrongSetstate :
    -- `len` asked once; `__dict__` set before the checks; `func` set twice
    ¬SetstateIs (fun {_} W self st => do
      if (← W.isinst st .tuple) && (← W.len st) ≠ 4 then raise (.typeError "expected 4 items in state, got 3")
      else setstateE W self st) ∧
    ¬SetstateIs (fun {_} W self st => do W.setattr self "__dict__" (← W.make .dict); setstateE W self st) ∧
    ¬SetstateIs (fun {_} W self st => do
      if (← W.isinst st .tuple) then W.setattr self "func" W.none
      setstateE W self st) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (setstate_unique h tape (O "o2") (O "o3") (t0 [5, 1, 0])) (by decide +kernel)
  · exact absurd (setstate_unique h tape (O "o2") (O "None") (t0 [])) (by decide +kernel)
  · exact absurd (setstate_unique h tape (O "o2") (O "tuple:o3,o0,None,None")
      (t0 [5, 1, 0] [("call", ["tuple:int:0,None"])])) (by decide +kernel)

theorem drainsNone (s : TS) (h : s.tape = []) (hv : s.vals.lookup "next" = some ["stop", "o2", "!V"]) (b : Bool)
    (f : Ref → EM TS String) : Drained tape b f (O "o5") [] s { s with log := "next o5" :: s.log } := by
  refine .done ?_
  have h5 : lab (O "o5") = "o5" := by decide +kernel
  show (do note ("next " ++ lab (O "o5")); let x ← pick ["next"]; pure (if x = "stop" then none else some (ofLab x)) : EM TS (Option Ref)) s = _
  rw [h5]
  simp only [bind_run, note, pick, List.findSome?_cons, hv, h, Option.getD_some]
  rfl

theorem wrongPartialRepr :
    -- the arguments read before `func`; a comma after `func` always; an exception of a `repr` shown as `?`
    ¬PartialReprIs (fun {_} W self n => do let _ ← W.getattr self "args"; partialReprE W self n) ∧
    ¬PartialReprIs (fun {_} W self n => do let t ← partialReprE W self n; pure (t ++ ",")) ∧
    ¬PartialReprIs (fun {_} W self n => tryE (partialReprE W self n) (fun e => e ≠ .modelFuel) (pure "?")) := by
  have hT : tape.typeOf (O "o2") (t0 []) = O "type:T2" := by decide +kernel
  have fail : ∀ rep : {σ : Type} → EWorld σ → Ref → Nat → EM σ String, PartialReprIs rep →
      Gives (rep tape (O "o2")) (t0 [1]) (.error (.valueError "v"), ⟨(t0 []).vals, [], ["get o2 func"]⟩) := by
    intro rep h
    exact ((((h TS tape (O "o2") (t0 [1])).2 (O "str:mod") (t0 [1]) (by decide +kernel)).2 (O "str:T2") (t0 [1])
      (by decide +kernel)).1 _ _ (by decide +kernel))
  let L (l : List String) : TS := ⟨(t0 []).vals, [], l⟩
  have fine : ∀ rep : {σ : Type} → EWorld σ → Ref → Nat → EM σ String, PartialReprIs rep →
      Gives (rep tape (O "o2")) (t0 []) (.ok "mod.T2(r)", L ["next o5", "iter o3", "call o2(;)", "get o2 items",
        "get o2 keywords", "next o5", "iter o2", "get o2 args", "repr o2", "get o2 func"]) := by
    intro rep h
    have h1 := (((((((h TS tape (O "o2") (t0 [])).2 (O "str:mod") (t0 []) (by decide +kernel)).2 (O "str:T2") (t0 [])
      (by decide +kernel)).2 (O "o2") (L ["get o2 func"]) (by decide +kernel)).2 "r" (L ["repr o2", "get o2 func"])
      (by decide +kernel)).2 (O "o2") (L ["get o2 args", "repr o2", "get o2 func"]) (by decide +kernel)).2 (O "o5")
      (L ["iter o2", "get o2 args", "repr o2", "get o2 func"]) (by decide +kernel)).2 [] _ (drainsNone _ rfl (by decide +kernel) _ _)
    have h2 := (((((h1.2 (O "o2") (L ["get o2 keywords", "next o5", "iter o2", "get o2 args", "repr o2", "get o2 func"])
      (by decide +kernel)).2 (O "o2") (L ["get o2 items", "get o2 keywords", "next o5", "iter o2", "get o2 args", "repr o2", "get o2 func"])
      (by decide +kernel)).2 (O "o3") (L ["call o2(;)", "get o2 items", "get o2 keywords", "next o5", "iter o2", "get o2 args",
        "repr o2", "get o2 func"]) (by decide +kernel)).2 (O "o5") (L ["iter o3", "call o2(;)", "get o2 items", "get o2 keywords",
        "next o5", "iter o2", "get o2 args", "repr o2", "get o2 func"]) (by decide +kernel)).2 [] _
        (drainsNone _ rfl (by decide +kernel) _ _))
    have h3 := (h2.2 "mod" (L ["next o5", "iter o3", "call o2(;)", "get o2 items", "get o2 keywords",
        "next o5", "iter o2", "get o2 args", "repr o2", "get o2 func"]) (by decide +kernel)).2 "T2" (L ["next o5", "iter o3",
        "call o2(;)", "get o2 items", "get o2 keywords", "next o5", "iter o2", "get o2 args", "repr o2", "get o2 func"]) (by decide +kernel)
    exact h3
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := fail _ h
    have := hn n (Nat.le_refl _)
    refine absurd this ?_
    have e : (tape.getattr (O "o2") "args") (t0 [1]) = (.error (.valueError "v"), ⟨(t0 []).vals, [], ["get o2 args"]⟩) := by
      decide +kernel
    simp only [bind_run, e]
    decide +kernel
  · obtain ⟨n, hn⟩ := fine (fun {_} W self n => do let t ← partialReprE W self n; pure (t ++ ",")) h
    obtain ⟨m, hm⟩ := fine (fun {_} W self n => partialReprE W self n) partialReprBody_proven.1
    have h1 := hn (n + m) (by omega)
    have h2 := hm (n + m) (by omega)
    generalize partialReprE tape (O "o2") (n + m) = body at h1 h2
    simp only [bind_run, h2, pure_run] at h1
    have h3 := congrArg Prod.fst h1
    exact absurd h3 (by simp)
  · obtain ⟨n, hn⟩ := fail (fun {_} W self n => tryE (partialReprE W self n) (fun e => e ≠ .modelFuel) (pure "?")) h
    obtain ⟨m, hm⟩ := fail (fun {_} W self n => partialReprE W self n) partialReprBody_proven.1
    have h1 := hn (n + m) (by omega)
    have h2 := hm (n + m) (by omega)
    generalize partialReprE tape (O "o2") (n + m) = body at h1 h2
    simp only [tryE_run, h2] at h1
    have h3 := congrArg Prod.fst h1
    exact absurd h3 (by simp [pure_run])

/-- An object 1 whose `args` give the item 3 and whose `keywords` give the item 5; `rep3` and `rep4` are the `repr`s of 3 and
of the value 4 of 5. -/
def stopW (rep3 rep4 : EM Unit String) : EWorld Unit := { blank Unit with
  getattr := fun _ a => pure (if a = "args" then 2 else if a = "items" then 6 else 1)
  repr := fun o => if o = 3 then rep3 else if o = 4 then rep4 else pure "r"
  format := fun _ => pure "f"
  call := fun _ _ _ => pure 7
  iter := fun o => pure (o + 10)
  next := fun o => pure (if o = 12 then some 3 else some 5)
  unpack2 := fun _ => pure (1, 4) }

theorem wrongPartialStop :
    -- a `StopIteration` of the `repr` of an argument, or of a keyword's value, let through
    ¬PartialReprIs (fun {_} W self n => do
      let r ← W.repr (← W.getattr self "func")
      let _ ← drainE W false W.repr (← W.iter (← W.getattr self "args")) n
      let _ := r
      partialReprE W self n) ∧
    ¬PartialReprIs (fun {_} W self n => tryE (partialReprE W self n)
      (fun e => e = .named "RuntimeError" "generator raised StopIteration") (raise .stopIteration)) := by
  let stop : EM Unit String := raise .stopIteration
  let W := stopW stop stop
  have key : ∀ rep : {σ : Type} → EWorld σ → Ref → Nat → EM σ String, PartialReprIs rep →
      Gives (rep W 1) () (.error (.named "RuntimeError" "generator raised StopIteration"), ()) := by
    intro rep h
    have h1 := ((((((h Unit W 1 ()).2 1 () rfl).2 1 () rfl).2 1 () rfl).2 "r" () rfl).2 2 () rfl).2 12 () rfl
    have h2 := (((h1.2 [] () (.cut (x := 3) rfl rfl rfl)).2 1 () rfl).2 6 () rfl).2 7 () rfl
    exact (h2.2 17 () rfl).1 .stopIteration () (.item (x := 5) (by simp) rfl rfl)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := key _ h
    have h1 := hn (n + 1) (by omega)
    exact absurd ((congrArg Prod.fst h1).symm.trans (rfl : _ = Except.error PyExc.stopIteration)) (by decide)
  · obtain ⟨n, hn⟩ := key _ h
    have h1 := hn (n + 1) (by omega)
    exact absurd ((congrArg Prod.fst h1).symm.trans (rfl : _ = Except.error PyExc.stopIteration)) (by decide)

/-! ### `_unwrap_partialmethod` -/

/-- 2 is a partial of 3, a partialmethod of 4; `func` of 5, a partial, is 5 itself. -/
def pmW : EWorld TS := { tape with
  getattr := fun o a => if a = "func" then pure (if o = 5 then 5 else o + 1) else raise (.named "AttributeError" "")
  isinst := fun o K => pure (decide ((o = 2 ∧ K = .partialObj) ∨ (o = 3 ∧ K = .partialmethodObj) ∨ (o = 5 ∧ K = .partialObj))) }

theorem pmRound3 : Round pmW 2 (t0 []) 3 (t0 []) :=
  ⟨2, t0 [], 2, t0 [], .stop (by decide +kernel), .stop (by decide +kernel), .go (by decide +kernel : stepFunc pmW .partialObj 2 (t0 []) = (.ok (some 3), t0 [])) (.stop (by decide +kernel))⟩
theorem pmRound4 : Round pmW 3 (t0 []) 4 (t0 []) :=
  ⟨3, t0 [], 4, t0 [], .stop (by decide +kernel), .go (by decide +kernel : stepFunc pmW .partialmethodObj 3 (t0 []) = (.ok (some 4), t0 [])) (.stop (by decide +kernel)), .stop (by decide +kernel)⟩
theorem pmRound : Round pmW 4 (t0 []) 4 (t0 []) :=
  ⟨4, t0 [], 4, t0 [], .stop (by decide +kernel), .stop (by decide +kernel), .stop (by decide +kernel)⟩

theorem wrongUnwrapPm :
    -- the object itself; one round only; an answer for the partial that holds itself; the tested value taken without the
    -- second read; a failing read of `func` ending the loop
    ¬UnwrapPmIs (fun {_} _ _ f => pure f) (fun {_} W f => stepMarked W f) (fun {_} W K f => stepFunc W K f) ∧
    ¬UnwrapPmIs (fun {_} W n f => if f = W.none then pure f else unwrapRound W n f) (fun {_} W f => stepMarked W f)
      (fun {_} W K f => stepFunc W K f) ∧
    ¬UnwrapPmIs (fun {_} W n f => tryE (unwrapPmE W n f) (fun e => e = .modelFuel) (pure f)) (fun {_} W f => stepMarked W f)
      (fun {_} W K f => stepFunc W K f) ∧
    ¬UnwrapPmIs (fun {_} W n f => unwrapPmE W n f) (fun {_} W f => do
      let m ← getattrD W f "__partialmethod__" W.none
      if ← W.isinst m .partialmethodObj then pure (some m) else pure none) (fun {_} W K f => stepFunc W K f) ∧
    ¬UnwrapPmIs (fun {_} W n f => unwrapPmE W n f) (fun {_} W f => stepMarked W f)
      (fun {_} W K f => tryE (stepFunc W K f) (fun _ => true) (pure none)) := by
  have un : Unwraps pmW 2 (t0 []) (.ok 4, t0 []) :=
    .next pmRound3 (by decide) (.next pmRound4 (by decide) (.same pmRound))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := (h TS pmW 2 (t0 [])).2.1 _ (by decide +kernel) un
    exact absurd (hn n (Nat.le_refl _)) (by simp [pure_run])
  · obtain ⟨n, hn⟩ := (h TS pmW 2 (t0 [])).2.1 _ (by decide +kernel) un
    have h1 := hn (n + 2) (by omega)
    have h2 : (if (2 : Ref) = pmW.none then pure 2 else unwrapRound pmW (n + 2) 2 : EM TS Ref) (t0 []) = (.ok 3, t0 []) := by rfl
    exact absurd (h1.symm.trans h2) (by simp)
  · have h1 := (h TS pmW 5 (t0 [])).2.2.2.2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) 0
    exact absurd h1 (by decide +kernel)
  · have h1 := (h TS tape (O "o2") (t0 [0, 4, 1])).2.2.1.1 (O "o2") ⟨(t0 []).vals, [4, 1], ["get o2 __partialmethod__"]⟩
      (.inl (by decide +kernel))
    have h2 := (h1.2 true ⟨(t0 []).vals, [1], ["get o2 __class__", "get o2 __partialmethod__"]⟩ (by decide +kernel)).2 rfl
    exact absurd (h2.1 (.valueError "v") ⟨(t0 []).vals, [], ["get o2 __partialmethod__", "get o2 __class__",
      "get o2 __partialmethod__"]⟩ (by decide +kernel)) (by decide +kernel)
  · have h1 := (h TS tape (O "o2") (t0 [3, 1])).2.2.2.1 .partialObj
    have h2 := (h1.2 true ⟨(t0 []).vals, [1], ["get o2 __class__"]⟩ (by decide +kernel)).2 rfl
    exact absurd (h2.1 (.valueError "v") ⟨(t0 []).vals, [], ["get o2 func", "get o2 __class__"]⟩ (by decide +kernel))
      (by decide +kernel)

/-! ### The linearizations -/

theorem wrongC3Merge :
    -- another valid head than the first; the last one; a failure of the rest lost; repeated heads kept
    ¬C3MergeIs (fun s => mergeAll s.reverse) ∧
    ¬C3MergeIs (fun s => (mergeAll s).map List.reverse) ∧
    ¬C3MergeIs (fun s => match mergeAll s with | .error _ => .ok s.flatten.eraseDups | r => r) ∧
    ¬C3MergeIs (fun s => .ok s.flatten) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (c3Merge_unique h [[1], [2]]) (by decide)
  · exact absurd (c3Merge_unique h [[1], [2]]) (by decide)
  · exact absurd (c3Merge_unique h [[1, 2], [2, 1]]) (by decide)
  · exact absurd (c3Merge_unique h [[1], [1]]) (by decide)

/-- `_c3_mro` with other ABCs for the recursive calls and another list of sequences. -/
def c3MroV (left : List Cls → List Cls → List Cls)
    (seqs : Cls → (e a o : List (List Cls)) → (eb ab ob : List Cls) → List (List Cls)) (W : CWorld σ) :
    Nat → Cls → List Cls → EM σ (List Cls)
  | 0, _, _ => raise .modelFuel
  | n + 1, cls, abcs => do
    let k ← boundaryE W (W.bases cls).length 0 (W.bases cls).reverse
    let ab ← filterE (introducesE W cls) abcs
    let l := left ab abcs
    let e ← mapE (fun b => c3MroV left seqs W n b l) ((W.bases cls).take k)
    let a ← mapE (fun b => c3MroV left seqs W n b l) ab
    let o ← mapE (fun b => c3MroV left seqs W n b l) ((W.bases cls).drop k)
    lift (mergeAll (seqs cls e a o ((W.bases cls).take k) ab ((W.bases cls).drop k)))

/-- `object` 0; 2 has the base 1 and is registered with the ABCs 3 and 4. -/
def abW : CWorld Unit :=
  quiet (fun c => if c = 0 then [] else if c = 2 then [1] else [0])
    (fun c => if c = 0 then [0] else if c = 2 then [2, 1, 3, 4, 0] else [c, 0]) (fun c => decide (c = 3 ∨ c = 4))

theorem abW_picks : Boundary abW (abW.bases 2) 0 () () ∧ Picked (Introduces abW 2) [3, 4] [3, 4] () () := by
  refine ⟨?_, ?_⟩
  · exact .before (bs := []) (b := 1) (s1 := ()) rfl .none
  · exact .yes (s1 := ()) (.inr ⟨(), rfl, rfl⟩) (.yes (s1 := ()) (.inr ⟨(), rfl, rfl⟩) .nil)

theorem wrongC3Mro :
    -- the inserted ABCs last; in the other order; the recursive calls with all of `abcs`; an exception swallowed
    ¬C3MroIs (fun {_} W n c l => c3MroV (fun p l => p.foldl List.erase l)
      (fun c e a o eb ab ob => [[c]] ++ e ++ o ++ a ++ [eb, ob, ab]) W n c l) ∧
    ¬C3MroIs (fun {_} W n c l => c3MroV (fun p l => p.foldl List.erase l)
      (fun c e a o eb ab ob => [[c]] ++ e ++ a.reverse ++ o ++ [eb, ab.reverse, ob]) W n c l) ∧
    ¬C3MroIs (fun {_} W n c l => c3MroV (fun _ l => l)
      (fun c e a o eb ab ob => [[c]] ++ e ++ a ++ o ++ [eb, ab, ob]) W n c l) ∧
    ¬C3MroIs (fun {_} W n c l => tryE (c3MroE W n c l) (fun _ => true) (pure [c])) ∧
    -- a `StopIteration` of `issubclass(b, base)`, for a base `b`, let through
    ¬C3MroIs (fun {_} W n c l => tryE (c3MroE W n c l)
      (fun e => e = .named "RuntimeError" "generator raised StopIteration") (raise .stopIteration)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := (((h Unit abW 3 2 [3, 4] ()).2 0 () abW_picks.1).2 [3, 4] () abW_picks.2).2
    exact absurd ((((h1.2 [] () rfl).2 [[3, 0], [4, 0]] () rfl).2 [[1, 0]] () rfl).symm.trans rfl :
      ((.ok [2, 3, 4, 1, 0], ()) : Py (List Cls) × Unit) = (.ok [2, 1, 3, 4, 0], ())) (by decide)
  · have h1 := (((h Unit abW 3 2 [3, 4] ()).2 0 () abW_picks.1).2 [3, 4] () abW_picks.2).2
    exact absurd ((((h1.2 [] () rfl).2 [[3, 0], [4, 0]] () rfl).2 [[1, 0]] () rfl).symm.trans rfl :
      ((.ok [2, 3, 4, 1, 0], ()) : Py (List Cls) × Unit) = (.ok [2, 4, 3, 1, 0], ())) (by decide)
  · have h1 := (((h Unit abW 3 2 [3, 4] ()).2 0 () abW_picks.1).2 [3, 4] () abW_picks.2).2
    exact absurd ((((h1.2 [] () rfl).2 [[3, 0], [4, 0]] () rfl).2 [[1, 0]] () rfl).symm.trans rfl :
      ((.ok [2, 3, 4, 1, 0], ()) : Py (List Cls) × Unit) = (.error .modelFuel, ())) (by decide)
  · let W : CWorld Unit := { abW with isSub := fun _ _ => raise (.valueError "v") }
    have hb : Boundary W (W.bases 2) 0 () () := .before (bs := []) (b := 1) (s1 := ()) rfl .none
    have h1 := (((h Unit W 3 2 [3] ()).2 0 () hb).1 [] 3 [] [] () rfl .nil).1 (.valueError "v") () rfl
    exact absurd (h1.symm.trans rfl : ((.error (.valueError "v"), ()) : Py (List Cls) × Unit) = (.ok [2], ())) (by decide)
  · let W : CWorld Unit := { abW with isSub := fun a _ => if a = 2 then pure true else raise .stopIteration }
    have hb : Boundary W (W.bases 2) 0 () () := .before (bs := []) (b := 1) (s1 := ()) rfl .none
    have h1 := (((h Unit W 3 2 [3] ()).2 0 () hb).1 [] 3 [] [] () rfl .nil).2 () rfl [] 1 [] () rfl rfl _ () rfl
    exact absurd (h1.symm.trans rfl : ((.error (.named "RuntimeError" "generator raised StopIteration"), ()) :
      Py (List Cls) × Unit) = (.error .stopIteration, ())) (by decide)

/-- 9 is registered with 3, 4 and 5. `6(3)` and `7(4, 5, 3)` are the subclasses of 3 that it is one of, 7 that of 4 and 5. -/
def coW : CWorld Unit := { quiet (fun c => if c = 0 then [] else [0])
    (fun c => if c = 0 then [0] else if c = 7 then [7, 4, 5, 3, 0] else if c = 6 then [6, 3, 0] else [c, 0])
    (fun c => decide (c = 3 ∨ c = 4 ∨ c = 5)) with
  isSub := fun a b => pure (decide (a = b ∨ a = 9 ∨ b = 0))
  subclasses := fun c => pure (if c = 3 then [6, 7] else if c = 4 ∨ c = 5 then [7] else []) }

/-- `_compose_mro` with another step for `found`, and another use of the list. -/
def composeV (ext : List Cls → Cls → List (List Cls) → List Cls) (out : List Cls → List Cls) (W : CWorld σ) (fuel : Nat)
    (cls : Cls) (types : List Cls) : EM σ (List Cls) := do
  let types ← filterE (relatedE W cls) types
  let types := types.filter (fun t => !strictBase W types t)
  let rec go : List Cls → List Cls → EM σ (List Cls)
    | acc, [] => pure acc
    | acc, t :: ts => do go (ext acc t (← foundE W cls types t)) ts
  c3MroE W fuel cls (out (← go [] types))

/-- `extendMro` with a sort that the kernel evaluates. -/
def extendI (acc : List Cls) (typ : Cls) (found : List (List Cls)) : List Cls :=
  let ins (x : List Cls) (l : List (List Cls)) := l.takeWhile (fun y => x.length < y.length) ++ x :: l.dropWhile (fun y => x.length < y.length)
  if found.isEmpty then acc ++ [typ] else (found.foldr ins []).foldl addNew acc

theorem coW_added : AllAdded coW 9 [3, 4, 5] [3, 4, 5] [] [4, 5, 3] () () := by
  have us : ∀ c, c = 6 ∨ c = 7 → Useful coW 9 c true () () := by
    rintro c (rfl | rfl) <;> exact .inr ⟨by decide, rfl⟩
  refine .cons (b := [4, 5, 3]) (s1 := ()) ⟨[6, 7], (), [6, 7], rfl, .yes (us 6 (.inl rfl)) (.yes (us 7 (.inr rfl)) .nil), ?_, ?_⟩
    (.cons (b := [4, 5, 3]) (s1 := ()) ⟨[7], (), [7], rfl, .yes (us 7 (.inr rfl)) .nil, ?_, ?_⟩
    (.cons (b := [4, 5, 3]) (s1 := ()) ⟨[7], (), [7], rfl, .yes (us 7 (.inr rfl)) .nil, ?_, ?_⟩ .nil))
  · intro h; exact absurd h (by decide)
  · refine fun _ => ⟨[[4, 5, 3], [3]], by decide, by decide, fun n => ?_, by decide⟩
    show List.filter _ [[4, 5, 3], [3]] = List.filter _ [[3], [4, 5, 3]]
    by_cases h1 : n = 1
    · subst h1; decide
    by_cases h3 : n = 3
    · subst h3; decide
    · simp [Ne.symm h1, Ne.symm h3]
  · intro h; exact absurd h (by decide)
  · exact fun _ => ⟨[[4, 5, 3]], by decide, by decide, fun n => rfl, by decide⟩
  · intro h; exact absurd h (by decide)
  · exact fun _ => ⟨[[4, 5, 3]], by decide, by decide, fun n => rfl, by decide⟩

theorem coW_related : Picked (Related coW 9) [3, 4, 5] [3, 4, 5] () () := by
  have r : ∀ c, c = 3 ∨ c = 4 ∨ c = 5 → Related coW 9 c true () () := by
    rintro c (rfl | rfl | rfl) <;> exact .inr ⟨by decide, .inr ⟨(), rfl, .inr ⟨(), rfl, rfl⟩⟩⟩
  exact .yes (r 3 (.inl rfl)) (.yes (r 4 (.inr (.inl rfl))) (.yes (r 5 (.inr (.inr rfl))) .nil))

theorem wrongComposeMro :
    -- `found` not sorted; the list reversed; the ABCs not passed on; an exception swallowed
    ¬ComposeMroIs (fun {_} W n c l => composeV (fun acc t f => if f.isEmpty then acc ++ [t] else f.foldl addNew acc) id W n c l) ∧
    ¬ComposeMroIs (fun {_} W n c l => composeV extendI List.reverse W n c l) ∧
    ¬ComposeMroIs (fun {_} W n c l => composeV extendI (fun _ => []) W n c l) ∧
    ¬ComposeMroIs (fun {_} W n c l => tryE (composeMroE W n c l) (fun _ => true) (pure [c])) := by
  have good : ∀ co : {σ : Type} → CWorld σ → Nat → Cls → List Cls → EM σ (List Cls), ComposeMroIs co →
      co coW 4 9 [3, 4, 5] () = (.ok [9, 4, 5, 3, 0], ()) := fun co h =>
    (((h Unit coW 4 9 [3, 4, 5] ()).2 _ () coW_related).2.1 _ () coW_added).trans rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (good _ h) (by decide +kernel)
  · exact absurd (good _ h) (by decide +kernel)
  · exact absurd (good _ h) (by decide +kernel)
  · let W : CWorld Unit := { coW with isSub := fun _ _ => raise (.valueError "v") }
    have h1 := ((((h Unit W 4 9 [3] ()).1 [] 3 [] [] () rfl .nil (by decide)).2 () rfl).2 () rfl) (.valueError "v") () rfl
    exact absurd (h1.symm.trans rfl : ((.error (.valueError "v"), ()) : Py (List Cls) × Unit) = (.ok [9], ())) (by decide)

end

end PyLean.CoreLibs.Functools.Eff
