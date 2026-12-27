import PyLean.CoreLibs.AnnotLib.Rows5

/-! What the registry names for Lib/annotationlib.py, sixth part: `call_annotate_function` and `get_annotations`. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)
open PyLean.CoreLibs.TypingMod (iteE viaE)

variable {τ : Type} (W : World τ)

/-! ### `call_annotate_function` -/

/-- The call in the made-up namespace `sd`: this is a new `_StringifierDict`; `_build_closure` makes the cells, with `allow_evaluation` = `allow`; the new function has the code, the defaults and the keyword defaults of `annotate`, this dict as its globals, and these cells; an exception of its construction passes. It is called with VALUE_WITH_FAKE_GLOBALS, and `k` holds of the number of the dict, the dict of the cells, the outcome and the state. -/
def FakeIs {α : Type} (f : Fn) (sd : SD) (owner : Option Nat) (allow : Bool) (s : St × τ) (r : R α × (St × τ)) (k : Nat → Cell → R V → St × τ → Prop) : Prop :=
  let h0 : St := { s.1 with sds := s.1.sds ++ [sd] }
  ∀ c h, ClosureIs ((fun n => W.cell n (h0, s.2)), f, owner, .k (.bool (ownerIsType W owner)), s.1.sds.length, allow, h0) (c, h) → Then (W.mkFunc f.code s.1.sds.length c.1 f.defaults f.kwdefaults (h, s.2)) r fun g s1 => k s.1.sds.length c.2 (W.call g [.k (.int 2)] s1).1 (W.call g [.k (.int 2)] s1).2
theorem fakeC {α : Type} (f : Fn) (sd : SD) (owner : Option Nat) (allow : Bool) (s : St × τ) (r : R α × (St × τ)) (k : Nat → Cell → R V → St × τ → Prop) (g : Nat × Cell × R V → M (St × τ) α) (h : ∀ d c o s', k d c o s' ↔ r = g (d, c, o) s') :
    FakeIs W f sd owner allow s r k ↔ r = (fakeCall W f sd owner allow >>= g) s := by
  unfold FakeIs; dsimp only
  have key : ∀ (P : (Option (List Cl) × Cell) × St → Prop) (i : ClosureIn), (∀ c h, ClosureIs i (c, h) → P (c, h)) ↔ P (buildClosure i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.1 i.2.2.2.2.2.2) := fun P i =>
    ⟨fun k => k _ _ ((closureE i _).2 rfl), fun k c h hc => by rw [(closureE i _).1 hc]; exact k⟩
  rw [key fun p => Then (W.mkFunc f.code s.1.sds.length p.1.1 f.defaults f.kwdefaults (p.2, s.2)) r fun g s1 => k s.1.sds.length p.1.2 (W.call g [.k (.int 2)] s1).1 (W.call g [.k (.int 2)] s1).2]
  dsimp only; generalize hb : buildClosure _ f owner _ s.1.sds.length allow _ = q
  have e : (fakeCall W f sd owner allow >>= g) s = (W.mkFunc f.code s.1.sds.length q.1.1 f.defaults f.kwdefaults >>= fun a => callW W s.1.sds.length q.1.2 a >>= g) (q.2, s.2) := by
    subst hb; unfold fakeCall; simp only [bindA]; rfl
  rw [e]; exact thenC (W.mkFunc f.code s.1.sds.length q.1.1 f.defaults f.kwdefaults) _ _ r _ fun a s' => h _ _ _ _
/-- The values as texts: each by `_stringify_single`. -/
def TextsIs (ann : V) (s : St × τ) (r : R V × (St × τ)) : Prop := Then (W.items ann s) r fun l s' => ∀ f : V → M (St × τ) V, (∀ v s, SingleIs W (v, s) (f v s)) → ValsIs f l s' r fun d s'' => r = (.ok (.dict d), s'')
/-- The last step for the format STRING: an exception of the call passes; for an evaluate function the text of its value, and else a new dict with the texts of the values. -/
def AsTexts (isEval : Bool) (o : R V) (s : St × τ) (r : R V × (St × τ)) : Prop := (∀ e, o = .error e → r = (.error e, s)) ∧ ∀ v, o = .ok v → (isEval = true → SingleIs W (v, s) r) ∧ (¬ isEval = true → TextsIs W v s r)
/-- The format STRING, after `annotate` has refused it. First `annotate(VALUE_WITH_FAKE_GLOBALS)` is called to see if it is supported: if this is a NotImplementedError, the result is `annotations_to_string(annotate(VALUE))`; another Exception, and a value, are dropped; an exception that is no Exception passes. Then the call in an empty made-up namespace, without globals, owner and class, where no cell is kept; so every name is a stringifier. -/
def StringIs (annotate : V) (owner : Option Nat) (isEval : Bool) (s : St × τ) (r : R V × (St × τ)) : Prop :=
  let rest := fun s' => (W.fn annotate = none → r = (.error (W.noAttr annotate (cs "__closure__")), s')) ∧ ∀ f, W.fn annotate = some f → ∀ sd, InitDIs ([], none, none, .k (.bool false), 4) sd → FakeIs W f sd owner false s' r fun _ _ o s1 => AsTexts W isEval o s1 r
  (∀ v, (W.call annotate [.k (.int 2)] s).1 = .ok v → rest (W.call annotate [.k (.int 2)] s).2) ∧
  ∀ e, (W.call annotate [.k (.int 2)] s).1 = .error e → (W.isa e.1 "NotImplementedError" = true → Then (W.call annotate [.k (.int 1)] (W.call annotate [.k (.int 2)] s).2) r fun v s2 => StringsIs W (v, s2) r) ∧
    (¬ W.isa e.1 "NotImplementedError" = true → (W.isa e.1 "Exception" = true → rest (W.call annotate [.k (.int 2)] s).2) ∧ (¬ W.isa e.1 "Exception" = true → r = (.error e, (W.call annotate [.k (.int 2)] s).2)))
/-- `annotations_to_string` for the values of the second try: a ForwardRef is evaluated with the format FORWARDREF, and every other value stays. -/
def EvalIs (v : V) (s : St × τ) (r : R V × (St × τ)) : Prop := (∀ j, v = .st j → (s.1.fr j).isRef = true → r = W.evaluate j 3 s) ∧ ((∀ j, v = .st j → (s.1.fr j).isRef = false) → r = (.ok v, s))
/-- `annotate` as a function, or the exception for the attribute `first`, if it has none. -/
def FnIs {α : Type} (annotate : V) (first : String) (s : St × τ) (r : R α × (St × τ)) (k : Fn → Prop) : Prop := (W.fn annotate = none → r = (.error (W.noAttr annotate (cs first)), s)) ∧ ∀ f, W.fn annotate = some f → k f
/-- The format FORWARDREF, after `annotate` has refused it. The call in a namespace with the builtins and, over them, the globals, for this owner, where the cells that are not empty are kept. If it gives a value, all stringifiers become ForwardRefs, which know the cells, and the value is the result. A NotImplementedError: the result is `annotate(VALUE)`. An exception that is no Exception passes. For any other one the call is made again in an empty namespace, where no cell is kept; its exception passes; the stringifiers become ForwardRefs; and the result, for an evaluate function, or else each value in a new dict, is evaluated if it is a ForwardRef. -/
def ForwardIs (annotate : V) (owner : Option Nat) (isEval : Bool) (s : St × τ) (r : R V × (St × τ)) : Prop := FnIs W annotate "__builtins__" s r fun f =>
  ∀ sd, InitDIs (upd (W.builtins annotate s) (W.globalsOf f.globals s), some f.globals, owner, .k (.bool (ownerIsType W owner)), 3) sd → FakeIs W f sd owner true s r fun d c o s1 =>
    (∀ v, o = .ok v → r = (.ok v, transmogrify d c s1.1, s1.2)) ∧ ∀ e, o = .error e → (W.isa e.1 "NotImplementedError" = true → r = W.call annotate [.k (.int 1)] s1) ∧ (¬ W.isa e.1 "NotImplementedError" = true →
      (¬ W.isa e.1 "Exception" = true → r = (.error e, s1)) ∧ (W.isa e.1 "Exception" = true → ∀ sd, InitDIs ([], some f.globals, owner, .k (.bool (ownerIsType W owner)), 3) sd → FakeIs W f sd owner false s1 r fun d c o s2 =>
        (∀ e, o = .error e → r = (.error e, s2)) ∧ ∀ v, o = .ok v → (isEval = true → EvalIs W v (transmogrify d c s2.1, s2.2) r) ∧
          (¬ isEval = true → Then (W.items v (transmogrify d c s2.1, s2.2)) r fun l s3 => ∀ g : V → M (St × τ) V, (∀ v s, EvalIs W v s (g v s)) → ValsIs g l s3 r fun d s4 => r = (.ok (.dict d), s4))))
/-- `annotate`, `format`, `owner`, `_is_evaluate`, and the state. -/
abbrev CallAnnIn (τ : Type) := V × V × Option Nat × Bool × (St × τ)
/-- `call_annotate_function(annotate, format, owner=, _is_evaluate=)`. The format 2 is a ValueError, and nothing is called. Or else `annotate(format)`: its value is the result; an exception that is no NotImplementedError passes. After a NotImplementedError: STRING and FORWARDREF as above; VALUE is a RuntimeError; and every other format a ValueError with its repr. -/
def CallAnnIs (i : CallAnnIn τ) (r : R V × (St × τ)) : Prop := let (annotate, format, owner, isEval, s) := i
  (fmtIs format 2 = true → r = (.error ("ValueError", cs "The VALUE_WITH_FAKE_GLOBALS format is for internal use only"), s)) ∧ (¬ fmtIs format 2 = true → Try W.isa "NotImplementedError" (W.call annotate [format] s) r (fun v s' => r = (.ok v, s')) fun _ s' =>
    (fmtIs format 4 = true → StringIs W annotate owner isEval s' r) ∧ (¬ fmtIs format 4 = true → (fmtIs format 3 = true → ForwardIs W annotate owner isEval s' r) ∧ (¬ fmtIs format 3 = true →
      (fmtIs format 1 = true → r = (.error ("RuntimeError", cs "annotate function does not support VALUE format"), s')) ∧ (¬ fmtIs format 1 = true → Then (W.repr format s') r fun t s2 => r = (.error ("ValueError", cs "Invalid format: " ++ t), s2)))))
theorem fnC {α : Type} (annotate : V) (first : String) (s : St × τ) (r : R α × (St × τ)) (k : Fn → Prop) (g : Fn → M (St × τ) α) (h : ∀ f, k f ↔ r = g f s) : FnIs W annotate first s r k ↔ r = (fnOf W annotate first >>= g) s := by
  unfold FnIs fnOf; cases hf : W.fn annotate with
  | none => simp; exact Iff.rfl
  | some f => simp [h]; exact Iff.rfl
theorem sdC (i : DictIn) (P : SD → Prop) : (∀ sd, InitDIs i sd → P sd) ↔ P (initD i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) := viaE initDE i P
theorem okC {α β : Type} {σ : Type} (o : R α) (s : σ) (r : R β × σ) (k : α → Prop) (g : α → M σ β) (h : ∀ v, k v ↔ r = g v s) : ((∀ e, o = .error e → r = (.error e, s)) ∧ ∀ v, o = .ok v → k v) ↔ r = (lift o >>= g) s := by
  rcases o with e | v
  · simp; exact Iff.rfl
  · simp [h]; exact Iff.rfl
theorem singleF : (fun f : V → M (St × τ) V => ∀ v s, SingleIs W (v, s) (f v s)) = fun f => f = stringifySingle W := by
  funext f; exact propext ⟨fun h => funext fun v => funext fun s => (singleE W (v, s) _).1 (h v s), fun h => by subst h; exact fun v s => (singleE W (v, s) _).2 rfl⟩
theorem textsC (ann : V) (s) (r) : TextsIs W ann s r ↔ r = (W.items ann >>= fun l => mapVals (stringifySingle W) l >>= fun l => pure (.dict l)) s := by
  unfold TextsIs; refine thenC _ _ s r _ fun l s' => ?_
  have := congrFun (singleF W); simp only [this, forall_eq]; exact valsC _ l (fun l => pure (.dict l)) s' r _ fun _ _ => Iff.rfl
theorem evalC (v : V) (s) (r) : EvalIs W v s r ↔ r = evalRef W v s := by
  unfold EvalIs evalRef; cases v with
  | st j => by_cases h : (s.1.fr j).isRef = true <;> simp [h]
  | _ => simp
theorem evalF : (fun f : V → M (St × τ) V => ∀ v s, EvalIs W v s (f v s)) = fun f => f = evalRef W := by
  funext f; exact propext ⟨fun h => funext fun v => funext fun s => (evalC W v s _).1 (h v s), fun h => by subst h; exact fun v s => (evalC W v s _).2 rfl⟩
/-- The part of `callString` after the first call. -/
def stringRest (annotate : V) (owner : Option Nat) (isEval : Bool) : M (St × τ) V := do
  let f ← fnOf W annotate "__closure__"
  let r ← fakeCall W f (initD [] none none (.k (.bool false)) 4) owner false
  let annos ← lift r.2.2
  if isEval then stringifySingle W annos else do let l ← W.items annos; let l ← mapVals (stringifySingle W) l; pure (.dict l)
theorem stringC (annotate : V) (owner : Option Nat) (isEval : Bool) (s) (r) : StringIs W annotate owner isEval s r ↔ r = callString W annotate owner isEval s := by
  unfold StringIs; dsimp only
  have hr : ∀ s', ((W.fn annotate = none → r = (.error (W.noAttr annotate (cs "__closure__")), s')) ∧ ∀ f, W.fn annotate = some f → ∀ sd, InitDIs ([], none, none, .k (.bool false), 4) sd → FakeIs W f sd owner false s' r fun _ _ o s1 => AsTexts W isEval o s1 r) ↔ r = stringRest W annotate owner isEval s' := fun s' => by
    refine fnC W annotate "__closure__" s' r _ _ fun f => ?_
    rw [sdC ([], none, none, .k (.bool false), 4) fun sd => FakeIs W f sd owner false s' r fun _ _ o s1 => AsTexts W isEval o s1 r]
    refine fakeC W f _ owner false s' r _ _ fun d c o s1 => ?_
    unfold AsTexts; refine okC o s1 r _ (fun annos => if isEval then stringifySingle W annos else W.items annos >>= fun l => mapVals (stringifySingle W) l >>= fun l => pure (.dict l)) fun v => ?_
    rw [iteApp]; exact iteC (singleE W (v, s1) r) (textsC W v s1 r)
  simp only [hr]
  have : callString W annotate owner isEval s = match W.call annotate [fmtV 2] s with
    | (.ok _, s) => stringRest W annotate owner isEval s
    | (.error e, s) => if W.isa e.1 "NotImplementedError" then (W.call annotate [fmtV 1] >>= fun v => toStrings W v) s else if W.isa e.1 "Exception" then stringRest W annotate owner isEval s else (.error e, s) := rfl
  rw [this, show W.call annotate [fmtV 2] s = W.call annotate [.k (.int 2)] s from rfl]
  rcases W.call annotate [.k (.int 2)] s with ⟨e | v, s1⟩
  · simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.error.injEq, forall_eq']
    exact iteC (thenC (W.call annotate [.k (.int 1)]) (fun v => toStrings W v) s1 r _ fun v s2 => stringsE W (v, s2) r) (iteC Iff.rfl Iff.rfl)
  · simp
theorem forwardC (annotate : V) (owner : Option Nat) (isEval : Bool) (s) (r) : ForwardIs W annotate owner isEval s r ↔ r = callForward W annotate owner isEval s := by
  unfold ForwardIs callForward; refine fnC W annotate "__builtins__" s r _ _ fun f => ?_
  rw [sdC (upd (W.builtins annotate s) (W.globalsOf f.globals s), some f.globals, owner, .k (.bool (ownerIsType W owner)), 3) fun sd => FakeIs W f sd owner true s r _]
  show _ ↔ r = (fakeCall W f (initD (upd (W.builtins annotate s) (W.globalsOf f.globals s)) (some f.globals) owner (.k (.bool (ownerIsType W owner))) 3) owner true >>= _) s
  refine fakeC W f _ owner true s r _ _ fun d c o s1 => ?_
  rcases o with e | v
  · simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.error.injEq, forall_eq']
    rw [iteApp, iteApp]; refine iteC Iff.rfl ?_
    rw [and_comm]; refine iteC ?_ Iff.rfl
    rw [sdC ([], some f.globals, owner, .k (.bool (ownerIsType W owner)), 3) fun sd => FakeIs W f sd owner false s1 r _]
    refine fakeC W f _ owner false s1 r _ _ fun d c o s2 => ?_
    refine okC o s2 r _ (fun result => heap (fun h => (.ok (), transmogrify d c h)) >>= fun _ => if isEval then evalRef W result else W.items result >>= fun l => mapVals (evalRef W) l >>= fun l => pure (.dict l)) fun v => ?_
    rw [bind_eq]; unfold heap; dsimp only; rw [iteApp]
    refine iteC (evalC W v _ r) (thenC (W.items v) _ _ r _ fun l s3 => ?_)
    have := congrFun (evalF W); simp only [this, forall_eq]; exact valsC _ l (fun l => pure (.dict l)) s3 r _ fun _ _ => Iff.rfl
  · simp only [reduceCtorEq, false_implies, implies_true, and_true, Except.ok.injEq, forall_eq']; exact Iff.rfl
theorem callAnnE : OnlyP (CallAnnIs W) (fun i => callAnnotate W i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) := by
  rintro ⟨annotate, format, owner, isEval, s⟩ r; unfold CallAnnIs callAnnotate; dsimp only
  refine iteC Iff.rfl (Iff.trans (tryC _ _ _ _ _ _ _ _ (fun _ _ => Iff.rfl) fun e s' => iteC (stringC W annotate owner isEval s' r) (iteC (forwardC W annotate owner isEval s' r) (iteC Iff.rfl (thenC (W.repr format) (fun t => valueErr (cs "Invalid format: " ++ t)) s' r _ fun _ _ => Iff.rfl)))) ?_)
  rcases W.call annotate [format] s with ⟨e | v, s1⟩
  · dsimp only; rw [ite_not]; exact Iff.rfl
  · exact Iff.rfl
/-- `call_evaluate_function(evaluate, format, owner=)` is `call_annotate_function(evaluate, format, owner=owner, _is_evaluate=True)`, for every outside. -/
def EvaluateIs (i : V × V × Option Nat × (St × τ)) (r : R V × (St × τ)) : Prop := CallAnnIs W (i.1, i.2.1, i.2.2.1, true, i.2.2.2) r
theorem evaluateE : OnlyP (EvaluateIs W) (fun i => callEvaluate W i.1 i.2.1 i.2.2.1 i.2.2.2) := fun i r => callAnnE W (i.1, i.2.1, i.2.2.1, true, i.2.2.2) r

/-! ### `get_annotations` -/

/-- `_get_and_call_annotate(obj, format)`: None if `obj.__annotate__` is not there or None. Or else the outcome of `call_annotate_function(annotate, format, owner=obj)`, which has to be a dict; it is given back as it is. -/
def GetCallIs (i : V × V × (St × τ)) (r : R (Option V) × (St × τ)) : Prop := let (obj, format, s) := i
  Then (W.getattr obj (cs "__annotate__") s) r fun a s' => (a = none ∨ a = some (.k .none) → r = (.ok none, s')) ∧ ∀ annotate, a = some annotate → annotate ≠ .k .none →
    ∀ o, CallAnnIs W (annotate, format, ownerOf obj, false, s') o → Then o r fun ann s2 => DictOr W obj ann ".__annotate__ returned a non-dict" s2 r
theorem getCallE : OnlyP (GetCallIs W) (fun i => getCall W i.1 i.2.1 i.2.2) := by
  rintro ⟨obj, format, s⟩ r; unfold GetCallIs getCall; dsimp only
  let t := ".__annotate__ returned a non-dict"
  refine Iff.trans (thenC (W.getattr obj (cs "__annotate__")) (fun a => if a.getD (.k .none) = .k .none then pure none else callAnnotate W (a.getD (.k .none)) format (ownerOf obj) false >>= fun ann => dictOrM W obj ann t) s r _ fun a s' => ?_) ?_
  · rw [iteApp]; refine noneC a r _ (fun v => (callAnnotate W v format (ownerOf obj) false >>= fun ann => dictOrM W obj ann t) s') _ fun v => ?_
    rw [viaE (callAnnE W) (v, format, ownerOf obj, false, s') fun o => Then o r _]
    exact thenC (callAnnotate W v format (ownerOf obj) false) _ s' r _ fun ann s2 => dictOrC W obj ann _ s2 r
  · rw [getOr_eq, bindA]; exact Iff.rfl
/-- The result of a step that gives None or annotations. -/
def Either {α : Type} (o : R (Option V) × (St × τ)) (r : R α × (St × τ)) (none' : St × τ → Prop) (some' : V → St × τ → Prop) : Prop := Then o r fun a s => (a = none → none' s) ∧ ∀ v, a = some v → some' v s
theorem eitherC {α : Type} (m : M (St × τ) (Option V)) (s) (r : R α × (St × τ)) (n : St × τ → Prop) (k : V → St × τ → Prop) (n' : M (St × τ) α) (k' : V → M (St × τ) α) (h : ∀ s, n s ↔ r = n' s) (h' : ∀ v s, k v s ↔ r = k' v s) :
    Either (m s) r n k ↔ r = (m >>= fun a => match a with | none => n' | some v => k' v) s := by
  refine thenC m _ s r _ fun a s' => ?_
  cases a <;> simp [h, h']
/-- The new dict with the items of `ann`. -/
def CopyOf (ann : V) (s : St × τ) : V := .dict ((W.asDict ann s).getD [])
/-- Where the annotations come from. `eval_str` with another format than VALUE is a ValueError, and nothing is asked.
VALUE: `_get_dunder_annotations`, and if this is None, `_get_and_call_annotate`; the evaluation goes on with it (`inr`).
FORWARDREF: a copy of what `_get_dunder_annotations` gives is the result (`inl`); if it is None or raises an Exception, `_get_and_call_annotate`, and if this is None too, `_get_dunder_annotations` once more, now with its exception.
STRING: a copy of what `_get_and_call_annotate` gives is the result; if it is None, `annotations_to_string` of `_get_dunder_annotations`.
VALUE_WITH_FAKE_GLOBALS is a ValueError, and every other format is a ValueError with its repr. -/
def FindIs (i : V × V × Bool × (St × τ)) (r : R (V ⊕ Option V) × (St × τ)) : Prop := let (obj, format, evalStr, s) := i
  let dun := fun s n k => ∀ o, DunderIs W (obj, s) o → Either o r n k; let ann := fun s n k => ∀ o, GetCallIs W (obj, format, s) o → Either o r n k
  let next := fun s => ann s (fun s => dun s (fun s => r = (.ok (.inr none), s)) fun v s => r = (.ok (.inr (some v)), s)) fun v s => r = (.ok (.inr (some v)), s)
  (evalStr = true ∧ ¬ fmtIs format 1 = true → r = (.error ("ValueError", cs "eval_str=True is only supported with format=Format.VALUE"), s)) ∧ (¬ (evalStr = true ∧ ¬ fmtIs format 1 = true) →
    (fmtIs format 1 = true → dun s (fun s => ann s (fun s => r = (.ok (.inr none), s)) fun v s => r = (.ok (.inr (some v)), s)) fun v s => r = (.ok (.inr (some v)), s)) ∧ (¬ fmtIs format 1 = true →
    (fmtIs format 3 = true → ∀ o, DunderIs W (obj, s) o → Try W.isa "Exception" o r (fun a s => (a = none → next s) ∧ ∀ v, a = some v → r = (.ok (.inl (CopyOf W v s)), s)) fun _ s => next s) ∧ (¬ fmtIs format 3 = true →
    (fmtIs format 4 = true → ann s (fun s => dun s (fun s => r = (.ok (.inr none), s)) fun v s => ∀ o, StringsIs W (v, s) o → Then o r fun d s => r = (.ok (.inl d), s)) fun v s => r = (.ok (.inl (CopyOf W v s)), s)) ∧ (¬ fmtIs format 4 = true →
    (fmtIs format 2 = true → r = (.error ("ValueError", cs "The VALUE_WITH_FAKE_GLOBALS format is for internal use only"), s)) ∧ (¬ fmtIs format 2 = true → Then (W.repr format s) r fun t s => r = (.error ("ValueError", cs "Unsupported format " ++ t), s))))))
theorem findE : OnlyP (FindIs W) (fun i => findAnn W i.1 i.2.1 i.2.2.1 i.2.2.2) := by
  rintro ⟨obj, format, evalStr, s⟩ r; unfold FindIs findAnn; dsimp only
  have dun : ∀ s n k, (∀ o, DunderIs W (obj, s) o → Either o r n k) ↔ Either (dunder W obj s) r n k := fun s n k => viaE (dunderE W) (obj, s) fun o => Either o r n k
  have ann : ∀ s n k, (∀ o, GetCallIs W (obj, format, s) o → Either o r n k) ↔ Either (getCall W obj format s) r n k := fun s n k => viaE (getCallE W) (obj, format, s) fun o => Either o r n k
  simp only [dun, ann]
  let next : M (St × τ) (V ⊕ Option V) := getCall W obj format >>= fun a => match a with | some a => pure (.inr (some a)) | none => dunder W obj >>= fun a => pure (.inr a)
  have hn : ∀ s, Either (getCall W obj format s) r (fun s => Either (dunder W obj s) r (fun s => r = (.ok (.inr none), s)) fun v s => r = (.ok (.inr (some v)), s)) (fun v s => r = (.ok (.inr (some v)), s)) ↔ r = next s := fun s => by
    refine (eitherC (getCall W obj format) s r _ _ (dunder W obj >>= fun a => pure (.inr a)) (fun v => pure (.inr (some v))) (fun s => ?_) fun v s => Iff.rfl).trans (Iff.of_eq (congrArg (fun f => r = (getCall W obj format >>= f) s) (by funext a; cases a <;> rfl)))
    exact (eitherC (dunder W obj) s r _ _ (pure (.inr none)) (fun v => pure (.inr (some v))) (fun s => Iff.rfl) fun v s => Iff.rfl).trans (Iff.of_eq (congrArg (fun f => r = (dunder W obj >>= f) s) (by funext a; cases a <;> rfl)))
  refine iteC Iff.rfl (iteC ?_ (iteC ?_ (iteC ?_ (iteC Iff.rfl (thenC (W.repr format) (fun t => valueErr (cs "Unsupported format " ++ t)) s r _ fun _ _ => Iff.rfl)))))
  · refine (eitherC (dunder W obj) s r _ _ (getCall W obj format >>= fun a => pure (.inr a)) (fun v => pure (.inr (some v))) (fun s => ?_) fun v s => Iff.rfl).trans (Iff.of_eq (congrArg (fun f => r = (dunder W obj >>= f) s) (by funext a; cases a <;> rfl)))
    exact (eitherC (getCall W obj format) s r _ _ (pure (.inr none)) (fun v => pure (.inr (some v))) (fun s => Iff.rfl) fun v s => Iff.rfl).trans (Iff.of_eq (congrArg (fun f => r = (getCall W obj format >>= f) s) (by funext a; cases a <;> rfl)))
  · rw [viaE (dunderE W) (obj, s) fun o => Try W.isa "Exception" o r _ _]
    refine (tryC W.isa "Exception" (dunder W obj s) r _ _ (fun a s => match a with | none => next s | some v => (.ok (.inl (CopyOf W v s)), s)) (fun _ s => next s) (fun a s => by cases a <;> simp [hn]) fun _ s => hn s).trans ?_
    rcases dunder W obj s with ⟨e | _ | v, s1⟩ <;> exact Iff.rfl
  · refine (eitherC (getCall W obj format) s r _ _ (dunder W obj >>= fun a => match a with | some a => toStrings W a >>= fun r => pure (.inl r) | none => pure (.inr none)) (fun v => copyD W v >>= fun r => pure (.inl r)) (fun s => ?_) fun v s => Iff.rfl).trans (Iff.of_eq (congrArg (fun f => r = (getCall W obj format >>= f) s) (by funext a; cases a <;> rfl)))
    refine (eitherC (dunder W obj) s r _ _ (pure (.inr none)) (fun a => toStrings W a >>= fun r => pure (.inl r)) (fun s => Iff.rfl) fun v s => ?_).trans (Iff.of_eq (congrArg (fun f => r = (dunder W obj >>= f) s) (by funext a; cases a <;> rfl)))
    rw [viaE (stringsE W) (v, s) fun o => Then o r _]; exact thenC (toStrings W v) _ s r _ fun _ _ => Iff.rfl
end PyLean.CoreLibs.AnnotLib
