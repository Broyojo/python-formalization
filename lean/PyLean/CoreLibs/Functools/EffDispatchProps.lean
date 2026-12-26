import PyLean.CoreLibs.Functools.EffClassProps

/-!
`singledispatch` outside `dispatch` and `register`, and `singledispatchmethod`, over any world (`Eff.lean`).
-/

namespace PyLean.CoreLibs.Functools.Eff

open PyLean PyLean.CoreLibs.Functools

section
variable {σ : Type}

/-! ### `singledispatch` -/

/-- What the function `singledispatch(func)` makes at Lib/functools.py:1005-1011: `wrapper`, once `funcname` is read. `d`,
`r` and `w` are the functions `dispatch`, `register` and `wrapper`. -/
def sdFinish (W : EWorld σ) (func d r w : Ref) : EM σ Ref := do
  W.setattr w "register" r
  W.setattr w "dispatch" d
  let p ← W.make (.sdFunction "registry" func)
  W.setattr w "registry" p
  let c ← W.make (.sdFunction "_clear_cache" func)
  W.setattr w "_clear_cache" c
  updateWrapper W w func (W.glob "WRAPPER_ASSIGNMENTS") (W.glob "WRAPPER_UPDATES")

/-- `singledispatch(func)`, and a call of the function it returns.

* It makes the three functions of this `func`, then reads `func.__name__`: an exception other than `AttributeError` is the
  outcome. Then, on the new `wrapper`, it sets `register`, `dispatch`, `registry` (a read-only view of the registry that
  has `func` under `object`) and `_clear_cache`, in that order, and is `update_wrapper(wrapper, func)` with the default
  names, whose failure comes out: so the result is the wrapper with the names of `func` and `__wrapped__`
  (`UpdateWrapperBody`), and an entry of `func.__dict__` named `register` or `dispatch` replaces the one set before.
* A call of the wrapper without a positional argument is a `TypeError` naming the function, `funcname` as an f-string
  formats it. Otherwise `args[0].__class__` is read, `dispatch` of it gives the implementation, and the outcome is that of
  the implementation called with all the arguments, positional and keyword, as they came. The first exception on the
  way, the implementation's own included, is the outcome. -/
def SingledispatchIs (sd : {σ : Type} → EWorld σ → Ref → EM σ Ref)
    (callW : {σ : Type} → EWorld σ → Ref → (Ref → EM σ Ref) → List Ref → List (String × Ref) → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (func : Ref) (s : σ),
    (let d := W.new (.sdFunction "dispatch" func) s
     let r := W.new (.sdFunction "register" func) d.2
     let w := W.new (.sdFunction "wrapper" func) r.2
     (∀ e s1, W.getattr func "__name__" w.2 = (.error e, s1) → W.isAttr e = false → sd W func s = (.error e, s1)) ∧
     (∀ n s1, ReadsOr W func "__name__" (W.str "singledispatch function") n w.2 s1 →
       sd W func s = sdFinish W func d.1 r.1 w.1 s1)) ∧
    (∀ (funcname : Ref) (dispatch : Ref → EM σ Ref) (kw : List (String × Ref)),
      Stops (W.format funcname s) (callW W funcname dispatch [] kw s) ∧
      (∀ t s1, W.format funcname s = (.ok t, s1) → callW W funcname dispatch [] kw s =
        (.error (.typeError (t ++ " requires at least 1 positional argument")), s1)) ∧
      (∀ (a : Ref) (args : List Ref),
        let r := callW W funcname dispatch (a :: args) kw s
        Stops (W.getattr a "__class__" s) r ∧
        (∀ c s1, W.getattr a "__class__" s = (.ok c, s1) →
          Stops (dispatch c s1) r ∧
          (∀ impl s2, dispatch c s1 = (.ok impl, s2) → r = W.call impl (a :: args) kw s2))))

def SingledispatchBody : Prop :=
  SingledispatchIs (fun {_} W f => singledispatchE W f) (fun {_} W n d a k => sdWrapperCall W n d a k)

/-- `update_wrapper` returns its first argument or raises. -/
theorem updateWrapper_self (W : EWorld σ) (w f A U : Ref) (s : σ) :
    ∀ x s1, updateWrapper W w f A U s = (.ok x, s1) → x = w := by
  intro x s1 h
  simp only [updateWrapper, bind_run] at h
  rcases h1 : forE (assignAttr W w f) (W.names A) s with ⟨e | _, s2⟩
  · rw [h1] at h; cases h
  · rw [h1] at h; simp only [] at h
    rcases h2 : forE (updateAttr W w f) (W.names U) s2 with ⟨e | _, s3⟩
    · rw [h2] at h; cases h
    · rw [h2] at h; simp only [] at h
      rcases h3 : W.setattr w "__wrapped__" f s3 with ⟨e | _, s4⟩
      · rw [h3] at h; cases h
      · rw [h3] at h; simp only [pure_run] at h; cases h; rfl

theorem singledispatchBody_proven : SingledispatchBody := by
  intro σ W func s
  refine ⟨⟨fun e s1 h he => ?_, fun n s1 h => ?_⟩, fun fname dispatch kw => ⟨fun e s1 h => ?_, fun t s1 h => ?_, fun a args =>
    ⟨fun e s1 h => ?_, fun c s1 h => ⟨fun e s2 h2 => ?_, fun impl s2 h2 => ?_⟩⟩⟩⟩
  · simp only [singledispatchE, bind_run, EWorld.make, tryD_err W _ _ _ _ _ _ h he]
  · simp only [singledispatchE, sdFinish, bind_run, EWorld.make, tryD_ok W _ _ _ _ _ _ h]
    rcases W.setattr _ "register" _ s1 with ⟨_ | _, s2⟩
    · rfl
    simp only []
    rcases W.setattr _ "dispatch" _ s2 with ⟨_ | _, s3⟩
    · rfl
    simp only []
    rcases W.setattr _ "registry" _ _ with ⟨_ | _, s4⟩
    · rfl
    simp only []
    rcases W.setattr _ "_clear_cache" _ _ with ⟨_ | _, s5⟩
    · rfl
    simp only []
    rcases hu : updateWrapper W _ func _ _ s5 with ⟨_ | x, s6⟩
    · rfl
    · rw [updateWrapper_self W _ _ _ _ _ _ _ hu]; rfl
  · simp only [sdWrapperCall, bind_run]; rw [h]
  · simp only [sdWrapperCall, bind_run]; rw [h]
    exact congrArg (fun m => ((.error (.typeError m) : Py Ref), s1)) (by simp [toString])
  · simp only [sdWrapperCall, bind_run]; rw [h]
  · simp only [sdWrapperCall, bind_run]; rw [h]; simp only []; rw [h2]
  · simp only [sdWrapperCall, bind_run]; rw [h]; simp only []; rw [h2]

/-- What can be passed to `dispatch`: a class, or another object, by what `weakref.ref`, `hash` and `__mro__` make of it;
`tn` is the name of its type. -/
inductive DArg where
  | cls (c : Cls)
  /-- No weak reference to it can be made: an `int`, a `str`, a tuple. -/
  | noWeakref (tn : String)
  /-- It has no hash: a `set`. -/
  | unhashable (tn : String)
  /-- It has both, and no `__mro__`. -/
  | plain (tn : String)
  deriving Repr, DecidableEq

/-- `dispatch(cls)` for any object, Lib/functools.py:914-935. `dispatch_cache[cls]` makes `ref(cls)` and hashes it, and
neither `TypeError` is a `KeyError`; the registry has classes only, so another object gets to `cls.__mro__`, :835. -/
def dispatchAny {ι : Type} (W : World) (fuel abcToken : Nat) (d : Dispatcher ι) : DArg → Py (Option ι) × Dispatcher ι
  | .cls c => dispatch W fuel abcToken d c
  | .noWeakref tn => (.error (.typeError s!"cannot create weak reference to '{tn}' object"), tokenSync abcToken d)
  | .unhashable tn => (.error (.typeError s!"cannot use 'weakref.ReferenceType' as a dict key (unhashable type: '{tn}')"), tokenSync abcToken d)
  | .plain tn => (.error (.named "AttributeError" s!"'{tn}' object has no attribute '__mro__'"), tokenSync abcToken d)

/-- `dispatch(x)` for an `x` that is no class: a `TypeError` when no weak reference to it can be made or it has no hash, else
an `AttributeError`; never an implementation, not the default one either. The registry stays as it is and nothing is
cached; the cache is emptied first when the token of the ABC caches changed, as for a class. For a class it is
`dispatch`, whose cached answer is used only while the token is the one it was made under. -/
def DispatchAnyIs (disp : {ι : Type} → World → Nat → Nat → Dispatcher ι → DArg → Py (Option ι) × Dispatcher ι) : Prop :=
  ∀ (ι : Type) (W : World) (fuel tok : Nat) (d : Dispatcher ι),
    (∀ tn a, a ∈ [DArg.noWeakref tn, .unhashable tn, .plain tn] →
      (disp W fuel tok d a).1 = .error (match a with
        | .noWeakref _ => .typeError ("cannot create weak reference to '" ++ tn ++ "' object")
        | .unhashable _ => .typeError ("cannot use 'weakref.ReferenceType' as a dict key (unhashable type: '" ++ tn ++ "')")
        | _ => .named "AttributeError" ("'" ++ tn ++ "' object has no attribute '__mro__'")) ∧
      (disp W fuel tok d a).2.registry = d.registry ∧
      (disp W fuel tok d a).2.cache = if d.token = none ∨ d.token = some tok then d.cache else []) ∧
    (∀ c, (d.token = none ∨ d.token = some tok) → ∀ i, d.cache.lookup c = some i → disp W fuel tok d (.cls c) = (.ok i, d)) ∧
    (∀ c t, d.token = some t → t ≠ tok →
      disp W fuel tok d (.cls c) = disp W fuel tok { d with cache := [], token := some tok } (.cls c)) ∧
    (∀ c, d.cache.lookup c = none → (d.token = none ∨ d.token = some tok) →
      (∀ i, d.registry.lookup c = some i →
        disp W fuel tok d (.cls c) = (.ok (some i), { d with cache := (c, some i) :: d.cache })) ∧
      (d.registry.lookup c = none →
        (∀ i, findImpl W fuel c d.registry = .ok i →
          disp W fuel tok d (.cls c) = (.ok i, { d with cache := (c, i) :: d.cache })) ∧
        (∀ e, findImpl W fuel c d.registry = .error e → disp W fuel tok d (.cls c) = (.error e, d))))

def DispatchAnyBody : Prop := DispatchAnyIs dispatchAny

theorem sync_same {ι : Type} (tok : Nat) (d : Dispatcher ι) (h : d.token = none ∨ d.token = some tok) : tokenSync tok d = d := by
  rcases h with h | h <;> simp [tokenSync, h]

theorem dispatchAnyBody_proven : DispatchAnyBody := by
  intro ι W fuel tok d
  refine ⟨fun tn a ha => ?_, fun c h i hi => ?_, fun c t h ht => ?_, fun c hc h => ⟨fun i hi => ?_, fun hr => ⟨fun i hi => ?_, fun e he => ?_⟩⟩⟩
  · have reg : (tokenSync tok d).registry = d.registry := by
      unfold tokenSync; split
      · split <;> rfl
      · rfl
    have cache : (tokenSync tok d).cache = if d.token = none ∨ d.token = some tok then d.cache else [] := by
      unfold tokenSync
      rcases ht : d.token with _ | t
      · simp
      · by_cases h : t = tok <;> simp [h]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    all_goals exact ⟨by simp [dispatchAny, toString], reg, cache⟩
  · simp only [dispatchAny, dispatch, sync_same tok d h, dispatchCached, hi]
  · simp only [dispatchAny, dispatch]
    congr 1
    simp [tokenSync, h, ht]
  · simp only [dispatchAny, dispatch, sync_same tok d h, dispatchCached, hc, hi]
  · simp only [dispatchAny, dispatch, sync_same tok d h, dispatchCached, hc, hr, hi]
  · simp only [dispatchAny, dispatch, sync_same tok d h, dispatchCached, hc, hr, he]

/-! ### `singledispatchmethod` -/

/-- `singledispatchmethod(func)`. A callable is accepted at once; anything else needs a `__get__`, so a `classmethod` is
accepted: with it, what follows is the same as for a callable. Without one it is a `TypeError` with `repr(func)` in the text; an
exception of the read other than `AttributeError`, or of `repr`, comes out. Then `self.dispatcher` is set to
`singledispatch(func)`, whose failure, `update_wrapper`'s included, comes out with nothing set, and then `self.func` to
`func` itself. So when those succeed the constructor does. -/
def SdmInitIs (init : {σ : Type} → EWorld σ → Ref → Ref → EM σ Unit) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (self func : Ref) (s : σ),
    let r := init W self func s
    let rest (s : σ) : Prop :=
      Stops (singledispatchE W func s) r ∧
      (∀ d s1, singledispatchE W func s = (.ok d, s1) →
        Stops (W.setattr self "dispatcher" d s1) r ∧
        (∀ s2, W.setattr self "dispatcher" d s1 = (.ok (), s2) →
          Stops (W.setattr self "func" func s2) r ∧
          (∀ s3, W.setattr self "func" func s2 = (.ok (), s3) → r = (.ok (), s3))))
    (W.callable func s = true → rest s) ∧
    (W.callable func s = false →
      (∀ g s1, W.getattr func "__get__" s = (.ok g, s1) → rest s1) ∧
      (∀ e s1, W.getattr func "__get__" s = (.error e, s1) →
        (W.isAttr e = false → r = (.error e, s1)) ∧
        (W.isAttr e = true →
          Stops (W.repr func s1) r ∧
          (∀ t s2, W.repr func s1 = (.ok t, s2) →
            r = (.error (.typeError (t ++ " is not callable or a descriptor")), s2)))))

def SdmInitBody : Prop := SdmInitIs (fun {_} W self func => sdmInitE W self func)

theorem sdmInit_rest (W : EWorld σ) (self func : Ref) (s0 s : σ)
    (h0 : (do if ← W.isCallable func then pure true else hasattr W func "__get__" : EM σ Bool) s0 = (.ok true, s)) :
    let r := sdmInitE W self func s0
    Stops (singledispatchE W func s) r ∧
      (∀ d s1, singledispatchE W func s = (.ok d, s1) →
        Stops (W.setattr self "dispatcher" d s1) r ∧
        (∀ s2, W.setattr self "dispatcher" d s1 = (.ok (), s2) →
          Stops (W.setattr self "func" func s2) r ∧
          (∀ s3, W.setattr self "func" func s2 = (.ok (), s3) → r = (.ok (), s3)))) := by
  intro r
  have hr : r = (do let d ← singledispatchE W func; W.setattr self "dispatcher" d; W.setattr self "func" func : EM σ Unit) s := by
    show sdmInitE W self func s0 = _
    unfold sdmInitE
    rw [bind_run, h0]
    rfl
  rw [hr]
  simp only [bind_run]
  refine ⟨fun e s1 h => by rw [h], fun d s1 h => ⟨fun e s2 h2 => ?_, fun s2 h2 => ⟨fun e s3 h3 => ?_, fun s3 h3 => ?_⟩⟩⟩
  · rw [h]; simp only []; rw [h2]
  · rw [h]; simp only []; rw [h2]; simp only []; rw [h3]
  · rw [h]; simp only []; rw [h2]; simp only []; rw [h3]

theorem sdmInitBody_proven : SdmInitBody := by
  intro σ W self func s
  refine ⟨fun hc => ?_, fun hc => ⟨fun g s1 h => ?_, fun e s1 h => ⟨fun he => ?_, fun he => ⟨fun e' s2 h2 => ?_, fun t s2 h2 => ?_⟩⟩⟩⟩
  · exact sdmInit_rest W self func s s (by simp only [bind_run, EWorld.isCallable, hc, if_true, pure_run])
  · exact sdmInit_rest W self func s s1 (by
      simp only [bind_run, EWorld.isCallable, hc, Bool.false_eq_true, if_false, hasattr_true W _ _ _ _ _ h])
  all_goals
    simp only [sdmInitE, bind_run, EWorld.isCallable, hc, Bool.false_eq_true, if_false, hasattr_err W _ _ _ _ _ h, he, if_true]
  · rw [h2]
  · rw [h2]; exact congrArg (fun m => ((.error (.typeError m) : Py Unit), s2)) (by simp [toString])

/-- `v` is the name both `repr`s use, from two reads `q` and `n`: `q`'s object, on an `AttributeError` of it `n`'s, and on
one of that too the string `'?'`. -/
def IsName (W : EWorld σ) (q n : EM σ Ref) (v : Ref) (s s1 : σ) : Prop :=
  q s = (.ok v, s1) ∨
  ∃ e s2, q s = (.error e, s2) ∧ W.isAttr e = true ∧
    (n s2 = (.ok v, s1) ∨ (v = W.str "?" ∧ ∃ e2, n s2 = (.error e2, s1) ∧ W.isAttr e2 = true))

/-- A read of the name raises `e`, which is no `AttributeError`. -/
def NameFails (W : EWorld σ) (q n : EM σ Ref) (e : PyExc) (s s1 : σ) : Prop :=
  W.isAttr e = false ∧ (q s = (.error e, s1) ∨ ∃ e1 s2, q s = (.error e1, s2) ∧ W.isAttr e1 = true ∧ n s2 = (.error e, s1))

theorem nameE_ok (W : EWorld σ) (q n : EM σ Ref) (v : Ref) (s s1 : σ) (h : IsName W q n v s s1) :
    nameE W q n s = (.ok v, s1) := by
  rcases h with h | ⟨e, s2, h, he, h2 | ⟨rfl, e2, h2, he2⟩⟩
  · simp only [nameE, tryE_run, h]
  · simp only [nameE, tryE_run, h, he, if_true, h2]
  · simp only [nameE, tryE_run, h, he, if_true, h2, he2, pure_run]

theorem nameE_err (W : EWorld σ) (q n : EM σ Ref) (e : PyExc) (s s1 : σ) (h : NameFails W q n e s s1) :
    nameE W q n s = (.error e, s1) := by
  obtain ⟨he, h | ⟨e1, s2, h, he1, h2⟩⟩ := h
  · simp only [nameE, tryE_run, h, he, Bool.false_eq_true, if_false]
  · simp only [nameE, tryE_run, h, he1, if_true, h2, he, Bool.false_eq_true, if_false]

/-- `repr` of a `singledispatchmethod`. The name is the object `self.func.__qualname__`, on an `AttributeError`, one of
`self.func` itself included, `self.func.__name__`, and on another `AttributeError` `'?'`; so an object without `func` shows
`?`. Any other exception of a read is the outcome of `repr`. The name can be any object: the text holds what an f-string
makes of it, by its own `__format__`, whose exception comes out. -/
def SdmReprIs (rep : {σ : Type} → EWorld σ → Ref → EM σ String) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (self : Ref) (s s1 : σ),
    let q : EM σ Ref := do let f ← W.getattr self "func"; W.getattr f "__qualname__"
    let n : EM σ Ref := do let f ← W.getattr self "func"; W.getattr f "__name__"
    (∀ e, NameFails W q n e s s1 → rep W self s = (.error e, s1)) ∧
    (∀ v, IsName W q n v s s1 →
      Stops (W.format v s1) (rep W self s) ∧
      (∀ t s2, W.format v s1 = (.ok t, s2) →
        rep W self s = (.ok ("<single dispatch method descriptor " ++ t ++ ">"), s2)))

def SdmReprBody : Prop := SdmReprIs (fun {_} W self => sdmReprE W self)

theorem sdmReprBody_proven : SdmReprBody := by
  intro σ W self s s1
  refine ⟨fun e h => ?_, fun v h => ⟨fun e s2 h2 => ?_, fun t s2 h2 => ?_⟩⟩
  · simp only [sdmReprE]; rw [bind_run, nameE_err W _ _ e s s1 h]
  · simp only [sdmReprE]; rw [bind_run, nameE_ok W _ _ v s s1 h]; simp only [bind_run]; rw [h2]
  · simp only [sdmReprE]; rw [bind_run, nameE_ok W _ _ v s s1 h]; simp only [bind_run]; rw [h2]
    exact congrArg (fun m => ((.ok m : Py String), s2)) (by simp [toString, String.append_assoc])

/-- `_singledispatchmethod_get.__getattr__(name)`: for the five names, `__name__`, `__qualname__`,
`__isabstractmethod__`, `__annotations__` and `__type_params__`, it is the attribute of `self._unbound.func`, the very
object whatever its type, and every exception on the way comes out, the function's own `AttributeError` for a missing one
too: no default. Any other name is a bare `AttributeError` (no text), and nothing is read. -/
def GetGetattrIs (ga : {σ : Type} → EWorld σ → Ref → String → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (self : Ref) (name : String) (s : σ),
    let r := ga W self name s
    let lazy := ["__name__", "__qualname__", "__isabstractmethod__", "__annotations__", "__type_params__"]
    (name ∉ lazy → r = (.error (.named "AttributeError" ""), s)) ∧
    (name ∈ lazy →
      Stops (W.getattr self "_unbound" s) r ∧
      (∀ u s1, W.getattr self "_unbound" s = (.ok u, s1) →
        Stops (W.getattr u "func" s1) r ∧
        (∀ f s2, W.getattr u "func" s1 = (.ok f, s2) → r = W.getattr f name s2)))

def GetGetattrBody : Prop := GetGetattrIs (fun {_} W self name => getGetattrE W self name)

theorem getGetattrBody_proven : GetGetattrBody := by
  intro σ W self name s
  refine ⟨fun h => ?_, fun h => ⟨fun e s1 h1 => ?_, fun u s1 h1 => ⟨fun e s2 h2 => ?_, fun f s2 h2 => ?_⟩⟩⟩
  · have h' : name ∉ lazyNames := h
    show getGetattrE W self name s = _
    unfold getGetattrE
    rw [if_pos h']; rfl
  all_goals
    have h' : ¬name ∉ lazyNames := not_not_intro h
    show getGetattrE W self name s = _
    unfold getGetattrE
    rw [if_neg h']
    simp only [bind_run]
    rw [h1]
  · simp only []; rw [h2]
  · simp only []; rw [h2]

/-- `repr` of the object `singledispatchmethod` makes on access. The name is the object `self.__qualname__`, else
`self.__name__`, else `'?'`, falling back on `AttributeError` only; another exception comes out. When the object itself
does not have the two, those reads are `__getattr__`'s (`GetGetattrIs`): the function's names. `self._obj` is read next:
`None` gives `<single dispatch method N>`, any other object `<bound single dispatch method N of R>`, `N` being the name
formatted, as any object may be, and `R` the `repr` of `self._obj` read again after that. Exceptions of all of these come
out. -/
def GetReprIs (rep : {σ : Type} → EWorld σ → Ref → EM σ String) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (self : Ref) (s s1 : σ),
    let q := W.getattr self "__qualname__"
    let n := W.getattr self "__name__"
    let r := rep W self s
    (∀ e, NameFails W q n e s s1 → r = (.error e, s1)) ∧
    (∀ v, IsName W q n v s s1 →
      Stops (W.getattr self "_obj" s1) r ∧
      (∀ o s2, W.getattr self "_obj" s1 = (.ok o, s2) →
        Stops (W.format v s2) r ∧
        (∀ t s3, W.format v s2 = (.ok t, s3) →
          (o = W.none → r = (.ok ("<single dispatch method " ++ t ++ ">"), s3)) ∧
          (o ≠ W.none →
            Stops (W.getattr self "_obj" s3) r ∧
            (∀ o' s4, W.getattr self "_obj" s3 = (.ok o', s4) →
              Stops (W.repr o' s4) r ∧
              (∀ x s5, W.repr o' s4 = (.ok x, s5) →
                r = (.ok ("<bound single dispatch method " ++ t ++ " of " ++ x ++ ">"), s5)))))))

def GetReprBody : Prop := GetReprIs (fun {_} W self => getReprE W self)

theorem getReprBody_proven : GetReprBody := by
  intro σ W self s s1
  refine ⟨fun e h => ?_, fun v h => ⟨fun e s2 h2 => ?_, fun o s2 h2 => ⟨fun e s3 h3 => ?_, fun t s3 h3 => ⟨fun ho => ?_,
    fun ho => ⟨fun e s4 h4 => ?_, fun o' s4 h4 => ⟨fun e s5 h5 => ?_, fun x s5 h5 => ?_⟩⟩⟩⟩⟩⟩
  · simp only [getReprE]; rw [bind_run, nameE_err W _ _ e s s1 h]
  all_goals simp only [getReprE]; rw [bind_run, nameE_ok W _ _ v s s1 h]; simp only [bind_run]; rw [h2]
  · by_cases ho : o = W.none
    · simp only [ite_run, bind_run, if_neg (not_not_intro ho)]; rw [h3]
    · simp only [ite_run, bind_run, if_pos ho]; rw [h3]
  · simp only [ite_run, bind_run, if_neg (not_not_intro ho)]; rw [h3]
    exact congrArg (fun m => ((.ok m : Py String), s3)) (by simp [toString, String.append_assoc])
  · simp only [ite_run, bind_run, if_pos ho]; rw [h3]; simp only []; rw [h4]
  · simp only [ite_run, bind_run, if_pos ho]; rw [h3]; simp only []; rw [h4]; simp only []; rw [h5]
  · simp only [ite_run, bind_run, if_pos ho]; rw [h3]; simp only []; rw [h4]; simp only []; rw [h5]
    exact congrArg (fun m => ((.ok m : Py String), s5)) (by simp [toString, String.append_assoc])

/-! ### `_singledispatchmethod_get.__call__` -/

/-- Whether the first argument is dropped: `dflt`, unless `isinstance(m, K)`; then `self._dispatch_arg_index == 1`. -/
def dropTest (W : EWorld σ) (self m : Ref) (K : Kind) (dflt : Bool) : EM σ Bool := do
  if ← W.isinst m K then
    let i ← W.getattr self "_dispatch_arg_index"
    pure (decide (W.intOf i = 1))
  else pure dflt

/-- `_singledispatchmethod_get.__call__(self, *args, **kwargs)`, on every path and in every world.

* Without a positional argument: `self._unbound.func.__name__`, or "singledispatchmethod method" when that is an
  `AttributeError`, formatted, is in the text of the `TypeError`; any other exception on the way comes out.
* Otherwise the dispatch argument is `args[self._dispatch_arg_index]` (`IndexError` when there is none), and
  `self._dispatch` of its `__class__` gives the implementation `m`.
* `m` without `__get__` (an `AttributeError`; another exception comes out) is called with all the arguments, whatever the
  index is.
* `m` with `__get__`: `b = m.__get__(self._obj, self._cls)` is called, with `args[0]` left out exactly when the index is 1
  and `m` is a `staticmethod` or `b` a bound method (`MethodType`), and otherwise with all the arguments; the keywords are
  always passed. So a `partial`, a function or any descriptor goes the same way, through the class and through an
  instance.
* The first exception of any step is the outcome, in the state that step left. -/
def GetCallIs (callG : {σ : Type} → EWorld σ → Ref → List Ref → List (String × Ref) → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (self : Ref) (kw : List (String × Ref)) (s : σ),
    (let r := callG W self [] kw s
     Stops (W.getattr self "_unbound" s) r ∧
     (∀ u s1, W.getattr self "_unbound" s = (.ok u, s1) →
       Stops (W.getattr u "func" s1) r ∧
       (∀ f s2, W.getattr u "func" s1 = (.ok f, s2) →
         (∀ e s3, W.getattr f "__name__" s2 = (.error e, s3) → W.isAttr e = false → r = (.error e, s3)) ∧
         (∀ n s3, ReadsOr W f "__name__" (W.str "singledispatchmethod method") n s2 s3 →
           Stops (W.format n s3) r ∧
           (∀ t s4, W.format n s3 = (.ok t, s4) →
             r = (.error (.typeError (t ++ " requires at least 1 positional argument")), s4)))))) ∧
    (∀ (a : Ref) (args : List Ref),
      let r := callG W self (a :: args) kw s
      Stops (W.getattr self "_dispatch" s) r ∧
      (∀ d s1, W.getattr self "_dispatch" s = (.ok d, s1) →
        Stops (W.getattr self "_dispatch_arg_index" s1) r ∧
        (∀ i s2, W.getattr self "_dispatch_arg_index" s1 = (.ok i, s2) →
          (pyItem (a :: args) (W.intOf i) = none → r = (.error (.indexError "tuple index out of range"), s2)) ∧
          (∀ x, pyItem (a :: args) (W.intOf i) = some x →
            Stops (W.getattr x "__class__" s2) r ∧
            (∀ c s3, W.getattr x "__class__" s2 = (.ok c, s3) →
              Stops (W.call d [c] [] s3) r ∧
              (∀ m s4, W.call d [c] [] s3 = (.ok m, s4) →
                (∀ e s5, W.getattr m "__get__" s4 = (.error e, s5) →
                  r = if W.isAttr e then W.call m (a :: args) kw s5 else (.error e, s5)) ∧
                (∀ g0 s5, W.getattr m "__get__" s4 = (.ok g0, s5) →
                  Stops (dropTest W self m .staticMethod false s5) r ∧
                  (∀ b1 s6, dropTest W self m .staticMethod false s5 = (.ok b1, s6) →
                    Stops (W.getattr m "__get__" s6) r ∧
                    (∀ g s7, W.getattr m "__get__" s6 = (.ok g, s7) →
                      Stops (W.getattr self "_obj" s7) r ∧
                      (∀ o s8, W.getattr self "_obj" s7 = (.ok o, s8) →
                        Stops (W.getattr self "_cls" s8) r ∧
                        (∀ k s9, W.getattr self "_cls" s8 = (.ok k, s9) →
                          Stops (W.call g [o, k] [] s9) r ∧
                          (∀ b s10, W.call g [o, k] [] s9 = (.ok b, s10) →
                            Stops (dropTest W self b .methodObj b1 s10) r ∧
                            (∀ b2 s11, dropTest W self b .methodObj b1 s10 = (.ok b2, s11) →
                              r = W.call b (if b2 then args else a :: args) kw s11)))))))))))))

def GetCallBody : Prop := GetCallIs (fun {_} W self args kw => getCallE W self args kw)

/-- `__call__` once the implementation is known. -/
def callImpl (W : EWorld σ) (self m : Ref) (args : List Ref) (kw : List (String × Ref)) : EM σ Ref := do
  if ← hasattr W m "__get__" then
    let skip ← dropTest W self m .staticMethod false
    let get ← W.getattr m "__get__"
    let obj ← W.getattr self "_obj"
    let cls ← W.getattr self "_cls"
    let b ← W.call get [obj, cls] []
    let skip ← dropTest W self b .methodObj skip
    if skip then W.call b (args.drop 1) kw else W.call b args kw
  else W.call m args kw

theorem getCall_cons (W : EWorld σ) (self a : Ref) (args : List Ref) (kw : List (String × Ref)) :
    getCallE W self (a :: args) kw = (do
      let d ← W.getattr self "_dispatch"
      let i ← W.getattr self "_dispatch_arg_index"
      match pyItem (a :: args) (W.intOf i) with
      | none => raise (.indexError "tuple index out of range")
      | some x => do
        let c ← W.getattr x "__class__"
        let m ← W.call d [c] []
        callImpl W self m (a :: args) kw) := rfl

theorem getCallBody_proven : GetCallBody := by
  intro σ W self kw s
  refine ⟨⟨fun e s1 h => ?_, fun u s1 h => ⟨fun e s2 h2 => ?_, fun f s2 h2 => ⟨fun e s3 h3 he => ?_, fun n s3 h3 =>
    ⟨fun e s4 h4 => ?_, fun t s4 h4 => ?_⟩⟩⟩⟩, fun a args => ?_⟩
  · simp only [getCallE, List.isEmpty_nil, if_true, bind_run]; rw [h]
  · simp only [getCallE, List.isEmpty_nil, if_true, bind_run]; rw [h]; simp only []; rw [h2]
  · simp only [getCallE, List.isEmpty_nil, if_true, bind_run]; rw [h]; simp only []; rw [h2]; simp only []
    rw [tryD_err W _ _ _ _ _ _ h3 he]
  · simp only [getCallE, List.isEmpty_nil, if_true, bind_run]; rw [h]; simp only []; rw [h2]; simp only []
    rw [tryD_ok W _ _ _ _ _ _ h3]; simp only []; rw [h4]
  · simp only [getCallE, List.isEmpty_nil, if_true, bind_run]; rw [h]; simp only []; rw [h2]; simp only []
    rw [tryD_ok W _ _ _ _ _ _ h3]; simp only []; rw [h4]
    exact congrArg (fun m => ((.error (.typeError m) : Py Ref), s4)) (by simp [toString])
  · simp only [getCall_cons, bind_run]
    refine ⟨fun e s1 h => by rw [h], fun d s1 h => ?_⟩
    rw [h]; simp only []
    refine ⟨fun e s2 h => by rw [h], fun i s2 h => ?_⟩
    rw [h]; simp only []
    refine ⟨fun h => by rw [h]; rfl, fun x h => ?_⟩
    rw [h]; simp only [bind_run]
    refine ⟨fun e s3 h => by rw [h], fun c s3 h => ?_⟩
    rw [h]; simp only []
    refine ⟨fun e s4 h => by rw [h], fun m s4 h => ?_⟩
    rw [h]; simp only [callImpl, bind_run]
    refine ⟨fun e s5 h => ?_, fun g0 s5 h => ?_⟩
    · rw [hasattr_err W _ _ _ _ _ h]
      by_cases he : W.isAttr e
      · simp only [he, if_true, Bool.false_eq_true, if_false]
      · simp only [he, Bool.false_eq_true, if_false]
    rw [hasattr_true W _ _ _ _ _ h]; simp only [if_true, bind_run]
    refine ⟨fun e s6 h => by rw [h], fun b1 s6 h => ?_⟩
    rw [h]; simp only []
    refine ⟨fun e s7 h => by rw [h], fun g s7 h => ?_⟩
    rw [h]; simp only []
    refine ⟨fun e s8 h => by rw [h], fun o s8 h => ?_⟩
    rw [h]; simp only []
    refine ⟨fun e s9 h => by rw [h], fun k s9 h => ?_⟩
    rw [h]; simp only []
    refine ⟨fun e s10 h => by rw [h], fun b s10 h => ?_⟩
    rw [h]; simp only []
    refine ⟨fun e s11 h => by rw [h], fun b2 s11 h => ?_⟩
    rw [h]
    cases b2 <;> rfl

end

end PyLean.CoreLibs.Functools.Eff
