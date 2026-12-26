import PyLean.CoreLibs.Functools.EffRegister

/-!
What `register` and `dispatch` of `singledispatch` do on every path and in every world, and that only the mirrors do it.
-/

namespace PyLean.CoreLibs.Functools.Eff

open PyLean PyLean.CoreLibs.Functools

section
variable {σ : Type}

/-! ### `register` -/

/-- `_is_valid_dispatch_type(cls)`: true for a class; for a union, whether its `__args__` are classes, asked in order up to
the first that is not one; false for anything else. The first exception of a test or of the read is the outcome; the
arguments are asked in a generator expression, out of which a `StopIteration` comes as a `RuntimeError` (`genExc`). -/
def ValidIs (valid : {σ : Type} → SWorld σ → Ref → EM σ Bool) : Prop :=
  ∀ (σ : Type) (W : SWorld σ) (cls : Ref) (s : σ),
    let r := valid W cls s
    Then (W.isinst cls .cls s) r fun c s =>
      (c = true → r = (.ok true, s)) ∧
      (c = false → Then (W.isinst cls .unionType s) r fun u s =>
        (u = false → r = (.ok false, s)) ∧
        (u = true → Then (attrSeq W cls "__args__" s) r fun args s =>
          let areClasses := Steps (fun a s s' => W.isinst a .cls s = (.ok true, s'))
          (∀ s1, areClasses args s s1 → r = (.ok true, s1)) ∧
          (∀ pre a post s1, args = pre ++ a :: post → areClasses pre s s1 →
            Then (genRun (W.isinst a .cls s1)) r fun c s => c = false → r = (.ok false, s))))

/-- The end of `register`, for a valid `cls`. `func` is stored under `cls`, or under each argument of the union in order;
other keys keep their place and their implementation. Then, only while `cache_token` is `None`, `cls.__abstractmethods__` is
read: when it is there, the token is the one of that moment; an exception other than `AttributeError` is the outcome, with
`func` in the registry and the dispatch cache as it was, not cleared. Otherwise the cache is emptied and the result is
`func` itself. -/
def StoreIs (store : {σ : Type} → SWorld σ → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : SWorld σ) (cls func : Ref) (s : σ),
    let r := store W cls func s
    let put (keys : List Ref) (s : σ) : σ :=
      W.setVars { W.vars s with registry := keys.foldl (fun reg k => regSet reg k func) (W.vars s).registry } s
    let clear (s : σ) : σ := W.setVars { W.vars s with cache := [] } s
    let finish (s : σ) : Prop :=
      ((W.vars s).token ≠ none → r = (.ok func, clear s)) ∧
      ((W.vars s).token = none →
        (∀ v s1, W.getattr cls "__abstractmethods__" s = (.ok v, s1) →
          r = (.ok func, clear (W.setVars { W.vars s1 with token := some (W.abcToken s1) } s1))) ∧
        (∀ e s1, W.getattr cls "__abstractmethods__" s = (.error e, s1) →
          (W.isAttr e = true → r = (.ok func, clear s1)) ∧ (W.isAttr e = false → r = (.error e, s1))))
    Then (W.isinst cls .unionType s) r fun u s =>
      (u = false → finish (put [cls] s)) ∧
      (u = true → Then (attrSeq W cls "__args__" s) r fun args s => finish (put args s))

/-- `register(cls, func=None)`, on every path and in every world; `func = None` is an argument left out.

* `cls` a class or a union of classes (`ValidIs`): with `func`, it is stored (`StoreIs`); without, the result is a new
  function, and nothing is stored. Calling that function with `f` is `register(cls, f)`.
* Any other `cls` with a `func`, an annotated function too, is a `TypeError` with `repr(cls)`.
* Any other `cls` alone is taken as an annotated function. `cls.__annotate__` missing or `None` is a `TypeError` with
  `repr(cls)`; another exception of the read comes out. Otherwise the first item `(name, c)` of
  `get_type_hints(cls, format=FORWARDREF)` counts, whatever `name` is; without an item it is a `StopIteration`. When `c` is
  a class or a union of classes, `cls` is stored under `c` and is the result: no such function is refused.
* Otherwise a `TypeError` with `repr(name)`, `repr(c)` and one of three endings: for a union, for a forward reference, and
  for anything else.
* The first exception of any step, a `repr` included, is the outcome, in the state that step left. Before `StoreIs` nothing
  but user code changes the registry or the cache. -/
def RegisterIs (valid : {σ : Type} → SWorld σ → Ref → EM σ Bool) (store : {σ : Type} → SWorld σ → Ref → Ref → EM σ Ref)
    (reg : {σ : Type} → SWorld σ → Ref → Ref → EM σ Ref) (deco : {σ : Type} → SWorld σ → Ref → Ref → EM σ Ref) : Prop :=
  ValidIs valid ∧ StoreIs store ∧
  ∀ (σ : Type) (W : SWorld σ) (cls func : Ref) (s : σ),
    let r := reg W cls func s
    deco W cls func s = r ∧
    Then (valid W cls s) r fun ok s =>
      (ok = true → func ≠ W.none → r = store W cls func s) ∧
      (ok = true → func = W.none → r = (.ok (W.new (.registerWith cls) s).1, (W.new (.registerWith cls) s).2)) ∧
      (ok = false → func ≠ W.none → Then (W.repr cls s) r fun c s =>
        r = (.error (.typeError ("Invalid first argument to `register()`. " ++ c ++ " is not a class or union type.")), s)) ∧
      (ok = false → func = W.none →
        (∀ e s1, W.getattr cls "__annotate__" s = (.error e, s1) → W.isAttr e = false → r = (.error e, s1)) ∧
        (∀ ann s1, ReadsOr W.toEWorld cls "__annotate__" W.none ann s s1 →
          (ann = W.none → Then (W.repr cls s1) r fun c s =>
            r = (.error (.typeError ("Invalid first argument to `register()`: " ++ c ++
              ". Use either `@register(some_class)` or plain `@register` on an annotated function.")), s)) ∧
          (ann ≠ W.none →
            Then (W.call (W.glob "get_type_hints") [cls] [("format", W.glob "Format.FORWARDREF")] s1) r fun hints s =>
            Then (W.getattr hints "items" s) r fun items s =>
            Then (W.call items [] [] s) r fun view s =>
            Then (W.iter view s) r fun it s =>
            Then (W.next it s) r fun first s =>
              (first = none → r = (.error .stopIteration, s)) ∧
              (∀ pair, first = some pair → Then (W.unpack2 pair s) r fun hint s =>
                Then (valid W hint.2 s) r fun ok s =>
                  let fails (what : String) (s : σ) : Prop :=
                    Then (W.repr hint.1 s) r fun a s => Then (W.repr hint.2 s) r fun c s =>
                      r = (.error (.typeError ("Invalid annotation for " ++ a ++ ". " ++ c ++ what)), s)
                  (ok = true → r = store W hint.2 cls s) ∧
                  (ok = false → Then (W.isinst hint.2 .unionType s) r fun u s =>
                    (u = true → fails " not all arguments are classes." s) ∧
                    (u = false → Then (W.isinst hint.2 .forwardRef s) r fun f s =>
                      (f = true → fails " is an unresolved forward reference." s) ∧
                      (f = false → fails " is not a class." s)))))))

def RegisterBody : Prop :=
  RegisterIs (fun {_} W c => validE W c) (fun {_} W c f => storeE W c f) (fun {_} W c f => registerE W c f)
    (fun {_} W c f => registerWithE W c f)

/-- A step that is the first of the body. -/
theorem then_bind {α β : Type} (m : EM σ α) (f : α → EM σ β) (s : σ) (k : α → σ → Prop)
    (h : ∀ a s', m s = (.ok a, s') → k a s') : Then (m s) ((m >>= f) s) k :=
  ⟨fun e s' he => by rw [bind_run, he], h⟩

theorem allE_steps {α : Type} (p : α → EM σ Bool) : ∀ (xs : List α) (s s' : σ),
    Steps (fun a s s' => p a s = (.ok true, s')) xs s s' → allE p xs s = (.ok true, s')
  | [], s, s', h => by cases h; rfl
  | x :: xs, s, s', ⟨m, h1, h2⟩ => by
    simp only [allE, bind_run, h1, ite_true]
    exact allE_steps p xs m s' h2

theorem allE_stop {α : Type} (p : α → EM σ Bool) (a : α) (post : List α) (s1 : σ) : ∀ (pre : List α) (s : σ),
    Steps (fun a s s' => p a s = (.ok true, s')) pre s s1 →
    allE p (pre ++ a :: post) s = (do if ← p a then allE p post else pure false : EM σ Bool) s1
  | [], s, h => by cases h; rfl
  | x :: pre, s, ⟨m, h1, h2⟩ => by
    simp only [List.cons_append, allE, bind_run, h1, ite_true]
    exact allE_stop p a post s1 pre m h2

theorem validE_is : ValidIs (fun {_} W c => validE W c) := by
  intro σ W cls s
  refine then_run rfl fun c s1 _ hr => ⟨fun hc => by subst hc; exact hr, fun hc => ?_⟩
  subst hc
  refine then_run hr fun u s2 _ hr => ⟨fun hu => by subst hu; exact hr, fun hu => ?_⟩
  subst hu
  refine then_run hr fun args s3 _ hr => ⟨fun s4 h => hr.trans (inGen_ok (allE_steps _ _ _ _ h)), fun pre a post s4 h1 h2 => ?_⟩
  subst h1
  have hs := congrArg genRun (allE_stop (fun a => W.isinst a .cls) a post s4 pre s3 h2)
  exact then_run ((hr.trans hs).trans (inGen_bind _ _ _)) fun c s5 _ hr hc => by subst hc; exact hr

theorem storeE_is : StoreIs (fun {_} W c f => storeE W c f) := by
  intro σ W cls func s
  have fin : ∀ (r : Py Ref × σ) (s : σ), r = (do
      if ← (do if (← W.get).token = none then hasattr W.toEWorld cls "__abstractmethods__" else pure false) then
        W.takeToken
      W.put (fun v => { v with cache := [] })
      pure func : EM σ Ref) s →
      ((W.vars s).token ≠ none → r = (.ok func, W.setVars { W.vars s with cache := [] } s)) ∧
      ((W.vars s).token = none →
        (∀ v s1, W.getattr cls "__abstractmethods__" s = (.ok v, s1) →
          r = (.ok func, (fun s => W.setVars { W.vars s with cache := [] } s)
            (W.setVars { W.vars s1 with token := some (W.abcToken s1) } s1))) ∧
        (∀ e s1, W.getattr cls "__abstractmethods__" s = (.error e, s1) →
          (W.isAttr e = true → r = (.ok func, W.setVars { W.vars s1 with cache := [] } s1)) ∧
          (W.isAttr e = false → r = (.error e, s1)))) := by
    intro r s hr
    subst hr
    refine ⟨fun h => ?_, fun h => ⟨fun v s1 h1 => ?_, fun e s1 h1 => ⟨fun he => ?_, fun he => ?_⟩⟩⟩
    · simp only [bind_run, SWorld.get, h, ite_false, pure_run, SWorld.put, Bool.false_eq_true]
    · simp only [bind_run, SWorld.get, h, ite_true, hasattr_true _ _ _ _ _ _ h1, SWorld.takeToken, SWorld.put, pure_run]
    · simp only [bind_run, SWorld.get, h, ite_true, hasattr_err _ _ _ _ _ _ h1, he, SWorld.put, pure_run, Bool.false_eq_true,
        ite_false]
    · simp only [bind_run, SWorld.get, h, ite_true, hasattr_err _ _ _ _ _ _ h1, he, Bool.false_eq_true, ite_false]
  refine then_run rfl fun u s1 _ hr => ⟨fun hu => ?_, fun hu => ?_⟩
  · subst hu
    exact fin _ _ hr
  · subst hu
    have hr' : (fun {_} W c f => storeE W c f : {σ : Type} → SWorld σ → Ref → Ref → EM σ Ref) W cls func s =
        (attrSeq W cls "__args__" >>= fun args => (do
          W.put (fun v => { v with registry := args.foldl (fun r a => regSet r a func) v.registry })
          if ← (do if (← W.get).token = none then hasattr W.toEWorld cls "__abstractmethods__" else pure false) then
            W.takeToken
          W.put (fun v => { v with cache := [] })
          pure func : EM σ Ref)) s1 := by
      rw [hr]
      simp only [ite_true, bind_run]
    exact then_run hr' fun args s2 _ hr => fin _ _ hr

theorem badHint_is (W : SWorld σ) (a c : Ref) (what : String) (s : σ) (r : Py Ref × σ) (hr : r = badHint W a c what s) :
    Then (W.repr a s) r fun a s => Then (W.repr c s) r fun c s =>
      r = (.error (.typeError ("Invalid annotation for " ++ a ++ ". " ++ c ++ what)), s) :=
  then_run hr fun a s1 _ hr => then_run hr fun c s2 _ hr => hr.trans
    (congrArg (fun m => ((.error (.typeError m) : Py Ref), s2)) (by simp [toString, String.append_assoc]))

theorem registerE_is (W : SWorld σ) (cls func : Ref) (s : σ) :
    let r := registerE W cls func s
    Then (validE W cls s) r fun ok s =>
      (ok = true → func ≠ W.none → r = storeE W cls func s) ∧
      (ok = true → func = W.none → r = (.ok (W.new (.registerWith cls) s).1, (W.new (.registerWith cls) s).2)) ∧
      (ok = false → func ≠ W.none → Then (W.repr cls s) r fun c s =>
        r = (.error (.typeError ("Invalid first argument to `register()`. " ++ c ++ " is not a class or union type.")), s)) ∧
      (ok = false → func = W.none → r = (do
        let ann ← getattrD W.toEWorld cls "__annotate__" W.none
        if ann = W.none then
          let c ← W.repr cls
          raise (.typeError (s!"Invalid first argument to `register()`: {c}. " ++
            "Use either `@register(some_class)` or plain `@register` on an annotated function."))
        else
          let hint ← firstHint W cls
          if ← validE W hint.2 then storeE W hint.2 cls
          else if ← W.isinst hint.2 .unionType then badHint W hint.1 hint.2 " not all arguments are classes."
          else if ← W.isinst hint.2 .forwardRef then badHint W hint.1 hint.2 " is an unresolved forward reference."
          else badHint W hint.1 hint.2 " is not a class." : EM σ Ref) s) := by
  refine then_run rfl fun ok s1 _ hr => ⟨fun h hf => ?_, fun h hf => ?_, fun h hf => ?_, fun h hf => ?_⟩
  all_goals subst h
  · rw [hr]; simp only [ite_true, if_neg hf]
  · rw [hr]; simp only [ite_true, if_pos hf]; rfl
  · refine then_run (hr.trans (by simp only [Bool.false_eq_true, ite_false, if_pos hf]; rfl)) fun c s2 _ hr => hr.trans
      (congrArg (fun m => ((.error (.typeError m) : Py Ref), s2)) (by simp [toString, String.append_assoc]))
  · rw [hr]; simp only [Bool.false_eq_true, ite_false, if_neg (not_not_intro hf)]

theorem registerBody_proven : RegisterBody := by
  refine ⟨validE_is, storeE_is, fun σ W cls func s => ⟨rfl, ?_⟩⟩
  have h0 := registerE_is W cls func s
  refine ⟨h0.1, fun ok s0 hok => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h0.2 ok s0 hok
  refine ⟨h1, h2, h3, fun ho hf => ⟨fun e s1 h he => ?_, fun ann s1 h => ⟨fun ha => ?_, fun ha => ?_⟩⟩⟩
  · exact (h4 ho hf).trans (by rw [bind_run, tryD_err _ _ _ _ _ _ _ h he])
  · subst ha
    refine then_run ((h4 ho hf).trans (by rw [bind_run, tryD_ok _ _ _ _ _ _ _ h]; simp only [ite_true]; rfl))
      fun c s2 _ hr => hr.trans
      (congrArg (fun m => ((.error (.typeError m) : Py Ref), s2)) (by simp [toString, String.append_assoc]))
  · have hr := (h4 ho hf).trans (by rw [bind_run, tryD_ok _ _ _ _ _ _ _ h])
    simp only [if_neg ha] at hr
    have hr : registerE W cls func s = (W.call (W.glob "get_type_hints") [cls] [("format", W.glob "Format.FORWARDREF")] >>= fun hints =>
        W.getattr hints "items" >>= fun items => W.call items [] [] >>= fun view => W.iter view >>= fun it =>
        W.next it >>= fun first => (match first with | none => raise .stopIteration | some p => W.unpack2 p) >>= fun hint => do
          if ← validE W hint.2 then storeE W hint.2 cls
          else if ← W.isinst hint.2 .unionType then badHint W hint.1 hint.2 " not all arguments are classes."
          else if ← W.isinst hint.2 .forwardRef then badHint W hint.1 hint.2 " is an unresolved forward reference."
          else badHint W hint.1 hint.2 " is not a class.") s1 := by
      refine hr.trans ?_
      simp only [firstHint, bind_run]
      rcases W.call _ _ _ s1 with ⟨_ | hints, s2⟩
      · rfl
      simp only []
      rcases W.getattr hints "items" s2 with ⟨_ | items, s3⟩
      · rfl
      simp only []
      rcases W.call items _ _ s3 with ⟨_ | view, s4⟩
      · rfl
      simp only []
      rcases W.iter view s4 with ⟨_ | it, s5⟩
      · rfl
      simp only []
      rcases W.next it s5 with ⟨_ | _ | p, s6⟩ <;> rfl
    refine then_run hr fun hints s2 _ hr => then_run hr fun items s3 _ hr => then_run hr fun view s4 _ hr =>
      then_run hr fun it s5 _ hr => then_run hr fun first s6 _ hr => ⟨fun hn => by subst hn; exact hr, fun pair hp => ?_⟩
    subst hp
    refine then_run hr fun hint s7 _ hr => then_run hr fun ok s8 _ hr => ⟨fun hk => by subst hk; exact hr, fun hk => ?_⟩
    subst hk
    refine then_run hr fun u s9 _ hr => ⟨fun hu => by subst hu; exact badHint_is W _ _ _ _ _ hr, fun hu => ?_⟩
    subst hu
    refine then_run hr fun f s10 _ hr => ⟨fun hu => by subst hu; exact badHint_is W _ _ _ _ _ hr,
      fun hu => by subst hu; exact badHint_is W _ _ _ _ _ hr⟩

/-- Only the mirrors satisfy `RegisterIs`. -/
theorem register_unique {v : {σ : Type} → SWorld σ → Ref → EM σ Bool} {st reg deco : {σ : Type} → SWorld σ → Ref → Ref → EM σ Ref}
    (hf : RegisterIs v st reg deco) (W : SWorld σ) (cls func : Ref) (s : σ) :
    v W cls s = validE W cls s ∧ st W cls func s = storeE W cls func s ∧ reg W cls func s = registerE W cls func s ∧
      deco W cls func s = registerE W cls func s := by
  have hv : ∀ cls s, v W cls s = validE W cls s := by
    intro cls s
    refine then_det (hf.1 σ W cls s) (validE_is σ W cls s) ?_; intro c s1 _ h h'
    cases c
    case true => exact (h.1 rfl).trans (h'.1 rfl).symm
    refine then_det (h.2 rfl) (h'.2 rfl) ?_; intro u s2 _ h h'
    cases u
    · exact (h.1 rfl).trans (h'.1 rfl).symm
    refine then_det (h.2 rfl) (h'.2 rfl) ?_; intro args s3 _ h h'
    rcases steps_or (fun a s s' => W.isinst a .cls s = (.ok true, s')) args s3 with ⟨s4, h4⟩ | ⟨pre, a, post, s4, h4, h5, h6⟩
    · exact (h.1 s4 h4).trans (h'.1 s4 h4).symm
    · refine then_det (h.2 pre a post s4 h4 h5) (h'.2 pre a post s4 h4 h5) ?_; intro c s5 hc h h'
      cases c
      · exact (h rfl).trans (h' rfl).symm
      · exact absurd ⟨s5, genRun_ok hc⟩ h6
  have hs : ∀ cls func s, st W cls func s = storeE W cls func s := by
    intro cls func s
    have fin : ∀ {r r' : Py Ref × σ} {s : σ},
        (((W.vars s).token ≠ none → r = (.ok func, W.setVars { W.vars s with cache := [] } s)) ∧
        ((W.vars s).token = none →
          (∀ v s1, W.getattr cls "__abstractmethods__" s = (.ok v, s1) →
            r = (.ok func, (fun s => W.setVars { W.vars s with cache := [] } s)
              (W.setVars { W.vars s1 with token := some (W.abcToken s1) } s1))) ∧
          (∀ e s1, W.getattr cls "__abstractmethods__" s = (.error e, s1) →
            (W.isAttr e = true → r = (.ok func, W.setVars { W.vars s1 with cache := [] } s1)) ∧
            (W.isAttr e = false → r = (.error e, s1))))) →
        (((W.vars s).token ≠ none → r' = (.ok func, W.setVars { W.vars s with cache := [] } s)) ∧
        ((W.vars s).token = none →
          (∀ v s1, W.getattr cls "__abstractmethods__" s = (.ok v, s1) →
            r' = (.ok func, (fun s => W.setVars { W.vars s with cache := [] } s)
              (W.setVars { W.vars s1 with token := some (W.abcToken s1) } s1))) ∧
          (∀ e s1, W.getattr cls "__abstractmethods__" s = (.error e, s1) →
            (W.isAttr e = true → r' = (.ok func, W.setVars { W.vars s1 with cache := [] } s1)) ∧
            (W.isAttr e = false → r' = (.error e, s1))))) → r = r' := by
      intro r r' s h h'
      by_cases ht : (W.vars s).token = none
      · rcases ha : W.getattr cls "__abstractmethods__" s with ⟨e | v, s1⟩
        · rcases he : W.isAttr e
          · exact (((h.2 ht).2 e s1 ha).2 he).trans (((h'.2 ht).2 e s1 ha).2 he).symm
          · exact (((h.2 ht).2 e s1 ha).1 he).trans (((h'.2 ht).2 e s1 ha).1 he).symm
        · exact ((h.2 ht).1 v s1 ha).trans ((h'.2 ht).1 v s1 ha).symm
      · exact (h.1 ht).trans (h'.1 ht).symm
    refine then_det (hf.2.1 σ W cls func s) (storeE_is σ W cls func s) ?_; intro u s1 _ h h'
    cases u
    · exact fin (h.1 rfl) (h'.1 rfl)
    · refine then_det (h.2 rfl) (h'.2 rfl) ?_; intro args s2 _ h h'
      exact fin h h'
  have hr : reg W cls func s = registerE W cls func s := by
    have h := (hf.2.2 σ W cls func s).2
    simp only [hv, hs] at h
    refine then_det h (registerBody_proven.2.2 σ W cls func s).2 ?_; intro ok s1 _ h h'
    by_cases hn : func = W.none
    all_goals cases ok
    · replace h := h.2.2.2 rfl hn
      replace h' := h'.2.2.2 rfl hn
      rcases readsOr_cases W.toEWorld cls "__annotate__" W.none s1 with ⟨ann, s2, ha⟩ | ⟨e, s2, ha, he⟩
      · replace h := h.2 ann s2 ha
        replace h' := h'.2 ann s2 ha
        by_cases hann : ann = W.none
        · refine then_det (h.1 hann) (h'.1 hann) ?_; intro c s3 _ h h'
          exact h.trans h'.symm
        refine then_det (h.2 hann) (h'.2 hann) ?_; intro _ _ _ h h'
        refine then_det h h' ?_; intro _ _ _ h h'
        refine then_det h h' ?_; intro _ _ _ h h'
        refine then_det h h' ?_; intro _ _ _ h h'
        refine then_det h h' ?_; intro first _ _ h h'
        rcases first with _ | pair
        · exact (h.1 rfl).trans (h'.1 rfl).symm
        refine then_det (h.2 pair rfl) (h'.2 pair rfl) ?_; intro _ _ _ h h'
        refine then_det h h' ?_; intro ok _ _ h h'
        cases ok
        case true => exact (h.1 rfl).trans (h'.1 rfl).symm
        refine then_det (h.2 rfl) (h'.2 rfl) ?_; intro u _ _ h h'
        cases u
        case true =>
          refine then_det (h.1 rfl) (h'.1 rfl) ?_; intro _ _ _ h h'
          refine then_det h h' ?_; intro _ _ _ h h'
          exact h.trans h'.symm
        refine then_det (h.2 rfl) (h'.2 rfl) ?_; intro f _ _ h h'
        cases f
        · refine then_det (h.2 rfl) (h'.2 rfl) ?_; intro _ _ _ h h'
          refine then_det h h' ?_; intro _ _ _ h h'
          exact h.trans h'.symm
        · refine then_det (h.1 rfl) (h'.1 rfl) ?_; intro _ _ _ h h'
          refine then_det h h' ?_; intro _ _ _ h h'
          exact h.trans h'.symm
      · exact (h.1 e s2 ha he).trans (h'.1 e s2 ha he).symm
    · exact (h.2.1 rfl hn).trans (h'.2.1 rfl hn).symm
    · refine then_det (h.2.2.1 rfl hn) (h'.2.2.1 rfl hn) ?_; intro c s3 _ h h'
      exact h.trans h'.symm
    · exact (h.1 rfl hn).trans (h'.1 rfl hn).symm
  exact ⟨hv cls s, hs cls func s, hr, (hf.2.2 σ W cls func s).1.trans hr⟩

/-- The tests and reads of `register` leave the variables of the function alone: no user code in them calls `register`,
`dispatch` or `_clear_cache` of it. -/
def Keeps (W : SWorld σ) : Prop :=
  (∀ o K s, W.vars (W.isinst o K s).2 = W.vars s) ∧ (∀ o a s, W.vars (W.getattr o a s).2 = W.vars s) ∧
  (∀ o s, W.vars (W.seq o s).2 = W.vars s)

/-- "For functions annotated with types, the decorator will infer the type of the first argument automatically": `@f.register`
on a function `fn` whose first type hint is `c`, a class or a union of classes, gives `fn` back and makes it the
implementation of `c`, or of every class of the union; the other keys keep theirs, and the dispatch cache is empty. The
hypotheses name the steps, for any `fn` and any hint; `Keeps` says that no user code on the way changes the registry. -/
def AnnotatedRegisters : Prop :=
  ∀ (σ : Type) (W : SWorld σ), Keeps W → ∀ (fn ann name c x : Ref) (s s1 s2 s3 s4 s' : σ),
    validE W fn s = (.ok false, s1) → ReadsOr W.toEWorld fn "__annotate__" W.none ann s1 s2 → ann ≠ W.none →
    firstHint W fn s2 = (.ok (name, c), s3) → validE W c s3 = (.ok true, s4) →
    registerE W fn W.none s = (.ok x, s') →
    x = fn ∧ (W.vars s').cache = [] ∧
    ∃ u s5, W.isinst c .unionType s4 = (.ok u, s5) ∧
      let now := fun k => (W.vars s').registry.lookup k
      (u = false → now c = some fn ∧ ∀ k, k ≠ c → now k = (W.vars s4).registry.lookup k) ∧
      (u = true → ∃ args s6, attrSeq W c "__args__" s5 = (.ok args, s6) ∧ (∀ a ∈ args, now a = some fn) ∧
        ∀ k, k ∉ args → now k = (W.vars s4).registry.lookup k)

theorem foldl_regSet_ne (f : Ref) (c : Ref) : ∀ (cs : List Ref) (r : Registry Ref), c ∉ cs →
    (cs.foldl (fun r k => regSet r k f) r).lookup c = r.lookup c
  | [], _, _ => rfl
  | d :: ds, r, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.foldl_cons]
    rw [foldl_regSet_ne f c ds _ h.2, regSet_lookup_ne r c d f h.1]

theorem annotatedRegisters_proven : AnnotatedRegisters := by
  intro σ W ⟨k1, k2, k3⟩ fn ann name c x s s1 s2 s3 s4 s' h1 h2 ha h3 h4 h
  have hr : registerE W fn W.none s = storeE W c fn s4 := by
    simp only [registerE, bind_run, h1, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, tryD_ok _ _ _ _ _ _ _ h2,
      ha, h3, h4, ite_true]
  rw [hr] at h
  have hs := storeE_is σ W c fn s4
  simp only [h] at hs
  rcases hu : W.isinst c .unionType s4 with ⟨e | u, s5⟩
  · exact nomatch congrArg Prod.fst (hs.1 e s5 hu)
  have v5 : W.vars s5 = W.vars s4 := by have := k1 c .unionType s4; rwa [hu] at this
  replace hs := hs.2 u s5 hu
  have fin : ∀ (keys : List Ref) (s : σ), W.vars s = W.vars s4 →
      (let p := W.setVars { W.vars s with registry := keys.foldl (fun reg k => regSet reg k fn) (W.vars s).registry } s
       ((W.vars p).token ≠ none → ((.ok x, s') : Py Ref × σ) = (.ok fn, W.setVars { W.vars p with cache := [] } p)) ∧
       ((W.vars p).token = none →
        (∀ v s1, W.getattr c "__abstractmethods__" p = (.ok v, s1) →
          ((.ok x, s') : Py Ref × σ) = (.ok fn, W.setVars { W.vars (W.setVars { W.vars s1 with token := some (W.abcToken s1) } s1)
            with cache := [] } (W.setVars { W.vars s1 with token := some (W.abcToken s1) } s1))) ∧
        (∀ e s1, W.getattr c "__abstractmethods__" p = (.error e, s1) →
          (W.isAttr e = true → ((.ok x, s') : Py Ref × σ) = (.ok fn, W.setVars { W.vars s1 with cache := [] } s1)) ∧
          (W.isAttr e = false → ((.ok x, s') : Py Ref × σ) = (.error e, s1))))) →
      x = fn ∧ (W.vars s').cache = [] ∧
        (W.vars s').registry = keys.foldl (fun reg k => regSet reg k fn) (W.vars s4).registry := by
    intro keys s hv hs
    rw [← hv]
    generalize hp : W.setVars { W.vars s with registry := keys.foldl (fun reg k => regSet reg k fn) (W.vars s).registry } s = p at hs
    have hp' : (W.vars p).registry = keys.foldl (fun reg k => regSet reg k fn) (W.vars s).registry := by
      rw [← hp, W.vars_set]
    by_cases ht : (W.vars p).token = none
    · rcases hg : W.getattr c "__abstractmethods__" p with ⟨e | v, s1⟩
      all_goals have vk : W.vars s1 = W.vars p := by have := k2 c "__abstractmethods__" p; rwa [hg] at this
      · rcases he : W.isAttr e
        · exact nomatch congrArg Prod.fst (((hs.2 ht).2 e s1 hg).2 he)
        · have := ((hs.2 ht).2 e s1 hg).1 he
          simp only [Prod.mk.injEq, Except.ok.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          simp only [W.vars_set, vk, hp', and_self]
      · have := (hs.2 ht).1 v s1 hg
        simp only [Prod.mk.injEq, Except.ok.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        simp only [W.vars_set, vk, hp', and_self]
    · have := hs.1 ht
      simp only [Prod.mk.injEq, Except.ok.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      simp only [W.vars_set, hp', and_self]
  cases u
  · obtain ⟨h5, h6, h7⟩ := fin [c] s5 v5 (hs.1 rfl)
    refine ⟨h5, h6, false, s5, rfl, fun _ => ⟨?_, fun k hk => ?_⟩, fun h => nomatch h⟩
    · rw [h7]; exact regSet_lookup _ _ _
    · rw [h7]; exact regSet_lookup_ne _ _ _ _ hk
  · replace hs := hs.2 rfl
    rcases hargs : attrSeq W c "__args__" s5 with ⟨e | args, s6⟩
    · exact nomatch congrArg Prod.fst (hs.1 e s6 hargs)
    have v6 : W.vars s6 = W.vars s5 := by
      have a := k2 c "__args__" s5
      simp only [attrSeq, bind_run] at hargs
      rcases hg : W.getattr c "__args__" s5 with ⟨e | t, s7⟩
      · rw [hg] at hargs; cases hargs
      · rw [hg] at hargs a
        have b := k3 t s7
        simp only [] at hargs
        rw [hargs] at b
        exact b.trans a
    obtain ⟨h5, h6, h7⟩ := fin args s6 (v6.trans v5) (hs.2 args s6 hargs)
    refine ⟨h5, h6, true, s5, rfl, fun h => (nomatch h), fun _ => ⟨args, s6, hargs, fun a ha => ?_, fun k hk => ?_⟩⟩
    · rw [h7]; exact foldl_regSet_lookup fn args _ a (.inl ha)
    · rw [h7]; exact foldl_regSet_ne fn k args _ hk

end

end PyLean.CoreLibs.Functools.Eff
