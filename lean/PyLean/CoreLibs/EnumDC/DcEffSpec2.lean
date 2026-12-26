import PyLean.CoreLibs.EnumDC.DcEffPath

/-! `_get_type_from_annotation`, `_get_field` and `_AutoDocstring.__get__`, stated as in `DcEffSpec.lean`. -/

namespace PyLean.CoreLibs.EnumDC.Eff

open PyLean PyLean.CoreLibs.Functools.Eff

variable {σ α β : Type}

/-! ### `_get_type_from_annotation` -/

/-- `root = getattr(root, name, None)` for each name, each read from the object of the one before. An object that is `None`,
a missing attribute and any other `Exception` of the read end the walk with `None`; what is no `Exception` goes out. -/
def WalkThen (W : DWorld σ) (r : Py Ref × σ) : List String → Ref → σ → Prop
  | [], root, s => r = (.ok root, s)
  | p :: ps, root, s =>
    (∀ v s1, W.getattr root p s = (.ok v, s1) →
      (v = W.none → r = (.ok W.none, s1)) ∧ (¬v = W.none → WalkThen W r ps v s1)) ∧
    (∀ e s1, W.getattr root p s = (.error e, s1) →
      (W.isAttr e = true ∨ W.isExc e = true → r = (.ok W.none, s1)) ∧
      (¬(W.isAttr e = true ∨ W.isExc e = true) → r = (.error e, s1)))

/-- `_get_type_from_annotation(annotation, cls)`: an annotation that is no `str` is the `TypeError` of the match; one that does
not start with a dotted name (`PathIs`) gives `None` and reads nothing; otherwise `cls.__module__` is read, looked up in
`sys.modules` (`None` when it is not there, whose attributes are then read), and the names are walked from there. -/
def GetTypeIs (f : {σ : Type} → DWorld σ → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (annotation cls : Ref) (s : σ),
    let r := f W annotation cls s
    (∀ e, W.text annotation = .error e → r = (.error e, s)) ∧
    (∀ t, W.text annotation = .ok t →
      ((¬∃ path, PathIs t path) → r = (.ok W.none, s)) ∧
      (∀ path, PathIs t path →
        Then (W.getattr cls "__module__" s) r fun m s => Then (W.modules m s) r fun root s => WalkThen W r path root s))

def GetTypeBody : Prop := GetTypeIs fun {_} W a c => getTypeE W a c

theorem walk_then (W : DWorld σ) (R : Py Ref × σ) : ∀ (ps : List String) (root : Ref) (s : σ), R = walkE W ps root s →
    WalkThen W R ps root s
  | [], _, _, hR => hR
  | p :: ps, root, s, hR => by
    simp only [walkE, bind_run, tryE_run, getD] at hR
    refine ⟨fun v s1 h => ?_, fun e s1 h => ⟨fun he => ?_, fun he => ?_⟩⟩
    · simp only [h, pure_run, ite_run] at hR
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · rw [if_pos hv] at hR; exact hR
      · rw [if_neg hv] at hR; exact walk_then W R ps v s1 hR
    · by_cases ha : W.isAttr e = true
      · simp only [h, ha, if_true, pure_run, ite_run] at hR; exact hR
      · have he : W.isExc e = true := he.resolve_left ha
        simp only [h, ha, he, if_true, Bool.false_eq_true, if_false, pure_run] at hR; exact hR
    · rw [not_or] at he
      simp only [h, he.1, he.2, Bool.false_eq_true, if_false] at hR; exact hR

theorem walk_det (W : DWorld σ) (R R' : Py Ref × σ) : ∀ (ps : List String) (root : Ref) (s : σ), WalkThen W R ps root s →
    WalkThen W R' ps root s → R = R'
  | [], _, _, h, h' => h.trans h'.symm
  | p :: ps, root, s, h, h' => by
    rcases hg : W.getattr root p s with ⟨e | v, s1⟩
    · exact both_det (h.2 e s1 hg) (h'.2 e s1 hg) (fun h h' => h.trans h'.symm) (fun h h' => h.trans h'.symm)
    · exact both_det (h.1 v s1 hg) (h'.1 v s1 hg) (fun h h' => h.trans h'.symm) (fun h h' => walk_det W R R' ps v s1 h h')

theorem getTypeBody_proven : GetTypeBody := by
  intro σ W a c s
  dsimp only
  generalize hR : getTypeE W a c s = R
  replace hR := hR.symm
  simp only [getTypeE, bind_run, lift_run] at hR
  refine ⟨fun e he => ?_, fun t ht => ⟨fun hp => ?_, fun path hp => ?_⟩⟩
  · simp only [he] at hR; exact hR
  · have : pathE t = none := by
      rcases h : pathE t with _ | p
      · rfl
      · exact absurd ⟨p, (pathE_iff t p).1 h⟩ hp
    simp only [ht, this] at hR; exact hR
  · simp only [ht, (pathE_iff t path).2 hp] at hR
    have hR : R = (W.getattr c "__module__" >>= fun m => W.modules m >>= fun root => walkE W path root) s := by
      rw [hR]
    op; op
    exact walk_then W R path a s hR

theorem getType_unique {f : {σ : Type} → DWorld σ → Ref → Ref → EM σ Ref} (hf : GetTypeIs f) {σ : Type} (W : DWorld σ)
    (a c : Ref) (s : σ) : f W a c s = getTypeE W a c s := by
  have h := hf σ W a c s
  have h' := getTypeBody_proven σ W a c s
  dsimp only at h h'
  rcases ht : W.text a with e | t
  · exact (h.1 e ht).trans (h'.1 e ht).symm
  · replace h := h.2 t ht
    replace h' := h'.2 t ht
    by_cases hp : ∃ path, PathIs t path
    · obtain ⟨path, hp⟩ := hp
      replace h := h.2 path hp
      replace h' := h'.2 path hp
      det; det
      exact walk_det W _ _ path _ _ h h'
    · exact (h.1 hp).trans (h'.1 hp).symm

/-! ### `_get_field` -/

/-- The object `f` that `_get_field` works on: `getattr(cls, a_name, MISSING)`, only a missing attribute being `MISSING`; an
instance of `Field` is itself the result, not a copy; a slot descriptor counts as no default; anything else is the
default of a new field from `field(default=...)`. -/
def PickFieldIs (f : {σ : Type} → DWorld σ → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (cls name : Ref) (s : σ),
    let r := f W cls name s
    AttrThen W (W.getattrO cls name) s r fun v s =>
      let default := v.getD (W.glob "MISSING")
      Then (W.isinst default "Field" s) r fun b s =>
        (b = true → r = (.ok default, s)) ∧
        (¬b = true → Then (W.isinst default "MemberDescriptorType" s) r fun m s =>
          (m = true → r = fieldE W [("default", W.glob "MISSING")] s) ∧
          (¬m = true → r = fieldE W [("default", default)] s))

/-- What kind of field it is. For an `aType` that is a `str` the type is what `_get_type_from_annotation(a_type, cls)` gives,
otherwise `aType` itself. `sys.modules.get("typing")` is asked, and only when it is true is `ClassVar` looked for. Then, only
when `f._field_type` is still `_FIELD`, `InitVar` is looked for in this module. -/
def ClassifyIs (f : {σ : Type} → DWorld σ → Ref → Ref → Ref → EM σ Unit) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (fd aType cls : Ref) (s : σ),
    let r := f W fd aType cls s
    let initVar (ann : Ref) (s : σ) : Prop :=
      Then (W.getattr fd "_field_type" s) r fun t s =>
        (t = W.glob "_FIELD" → Then (W.thisModule s) r fun m s => Then (isInitvarE W ann m s) r fun b s =>
          (b = true → r = W.setattr fd "_field_type" (W.glob "_FIELD_INITVAR") s) ∧ (¬b = true → r = (.ok (), s))) ∧
        (¬t = W.glob "_FIELD" → r = (.ok (), s))
    let classVar (ann : Ref) (s : σ) : Prop :=
      Then (W.modules (W.str "typing") s) r fun typing s => Then (W.truth typing s) r fun t s =>
        (t = true → Then (isClassvarE W ann typing s) r fun b s =>
          (b = true → Then (W.setattr fd "_field_type" (W.glob "_FIELD_CLASSVAR") s) r fun _ s => initVar ann s) ∧
          (¬b = true → initVar ann s)) ∧
        (¬t = true → initVar ann s)
    Then (W.isinst aType "str" s) r fun b s =>
      (b = true → Then (getTypeE W aType cls s) r fun ann s => classVar ann s) ∧ (¬b = true → classVar aType s)

/-- `f._field_type in (x, y)`, a comparison by identity or `==` with `x` and then with `y`. -/
def InThen (W : DWorld σ) (fd x y : Ref) (r : Py β × σ) (k : Bool → σ → Prop) (s : σ) : Prop :=
  Then (W.getattr fd "_field_type" s) r fun t s => Then (W.eq x t s) r fun b s =>
    (b = true → k true s) ∧ (¬b = true → Then (W.eq y t s) r fun c s => k c s)

/-- The three validations: a `ClassVar` or `InitVar` with a `default_factory` is a `TypeError`; for a real field or an `InitVar` a
`kw_only` that is `MISSING` becomes the default one, and a `ClassVar` with a `kw_only` is a `TypeError`; the default of a
real field whose class has `None` as `__hash__` is a `ValueError`, naming `type(f.default)`. -/
def ChecksAre (f1 : {σ : Type} → DWorld σ → Ref → EM σ Unit) (f2 : {σ : Type} → DWorld σ → Ref → Ref → EM σ Unit)
    (f3 : {σ : Type} → DWorld σ → Ref → EM σ Unit) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (fd kw : Ref) (s : σ),
    let missing := W.glob "MISSING"
    (∀ r, r = f1 W fd s →
      InThen W fd (W.glob "_FIELD_CLASSVAR") (W.glob "_FIELD_INITVAR") r (fun b s =>
        (b = true → Then (W.getattr fd "default_factory" s) r fun d s =>
          (¬d = missing → Then (W.getattr fd "name" s) r fun x s => Then (W.format x s) r fun n s =>
            r = (.error (.typeError ("field " ++ n ++ " cannot have a default factory")), s)) ∧
          (d = missing → r = (.ok (), s))) ∧
        (¬b = true → r = (.ok (), s))) s) ∧
    (∀ r, r = f2 W fd kw s →
      InThen W fd (W.glob "_FIELD") (W.glob "_FIELD_INITVAR") r (fun b s =>
        (b = true → Then (W.getattr fd "kw_only" s) r fun k s =>
          (k = missing → r = W.setattr fd "kw_only" kw s) ∧ (¬k = missing → r = (.ok (), s))) ∧
        (¬b = true → Then (W.getattr fd "_field_type" s) r fun t s =>
          (¬t = W.glob "_FIELD_CLASSVAR" → r = (.error (.assertionError ""), s)) ∧
          (t = W.glob "_FIELD_CLASSVAR" → Then (W.getattr fd "kw_only" s) r fun k s =>
            (¬k = missing → Then (W.getattr fd "name" s) r fun x s => Then (W.format x s) r fun n s =>
              r = (.error (.typeError ("field " ++ n ++ " is a ClassVar but specifies kw_only")), s)) ∧
            (k = missing → r = (.ok (), s))))) s) ∧
    (∀ r, r = f3 W fd s →
      Then (W.getattr fd "_field_type" s) r fun t s =>
        (t = W.glob "_FIELD" → Then (W.getattr fd "default" s) r fun d s => Then (W.getattr d "__class__" s) r fun c s =>
          Then (W.getattr c "__hash__" s) r fun h s =>
          (h = W.none → Then (W.getattr fd "default" s) r fun d s => Then (W.type d s) r fun t s =>
            Then (W.format t s) r fun a s => Then (W.getattr fd "name" s) r fun x s => Then (W.format x s) r fun n s =>
            r = (.error (.valueError
              ("mutable default " ++ a ++ " for field " ++ n ++ " is not allowed: use default_factory")), s)) ∧
          (¬h = W.none → r = (.ok (), s))) ∧
        (¬t = W.glob "_FIELD" → r = (.ok (), s)))

/-- `_get_field(cls, a_name, a_type, default_kw_only)`: the object, then `f.name = a_name`, `f.type = a_type` and
`f._field_type = _FIELD` on that object, the kind, and the three validations in order, so an earlier fault hides a later
one and the object already has its name, type and kind when one is raised. The result is that same object. -/
def GetFieldIs (f : {σ : Type} → DWorld σ → Ref → Ref → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (cls name aType kw : Ref) (s : σ),
    let r := f W cls name aType kw s
    Then (pickFieldE W cls name s) r fun fd s =>
    Then (W.setattr fd "name" name s) r fun _ s =>
    Then (W.setattr fd "type" aType s) r fun _ s =>
    Then (W.setattr fd "_field_type" (W.glob "_FIELD") s) r fun _ s =>
    Then (classifyE W fd aType cls s) r fun _ s =>
    Then (checkFactoryE W fd s) r fun _ s =>
    Then (checkKwOnlyE W fd kw s) r fun _ s =>
    Then (checkMutableE W fd s) r fun _ s => r = (.ok fd, s)

def GetFieldBody : Prop :=
  PickFieldIs (fun {_} W c n => pickFieldE W c n) ∧ ClassifyIs (fun {_} W f a c => classifyE W f a c) ∧
  ChecksAre (fun {_} W f => checkFactoryE W f) (fun {_} W f k => checkKwOnlyE W f k) (fun {_} W f => checkMutableE W f) ∧
  GetFieldIs (fun {_} W c n a k => getFieldE W c n a k)

theorem pickField_proven : PickFieldIs (fun {_} W c n => pickFieldE W c n) := by
  intro σ W cls name s
  dsimp only
  generalize hR : pickFieldE W cls name s = R
  replace hR := hR.symm
  simp only [pickFieldE, getOD] at hR
  refine attr_tryD hR ?_
  clear hR; intro v s hR
  norm; run

theorem classify_proven : ClassifyIs (fun {_} W f a c => classifyE W f a c) := by
  intro σ W fd aType cls s
  dsimp only
  generalize hR : classifyE W fd aType cls s = R
  replace hR := hR.symm
  simp only [classifyE] at hR
  norm; op; both
  all_goals run

theorem in_then {W : DWorld σ} {fd x y : Ref} {f : Bool → EM σ β} {R : Py β × σ} {k : Bool → σ → Prop} {s : σ}
    (hR : R = (inPairE W fd "_field_type" x y >>= f) s) (h : ∀ b s, R = f b s → k b s) : InThen W fd x y R k s := by
  simp only [inPairE] at hR
  norm; op; op; both
  · exact h _ _ hR
  · op; exact h _ _ hR

theorem in_det {W : DWorld σ} {fd x y : Ref} {R R' : Py β × σ} {k k' : Bool → σ → Prop} {s : σ}
    (h : InThen W fd x y R k s) (h' : InThen W fd x y R' k' s) (hk : ∀ b s, k b s → k' b s → R = R') : R = R' := by
  unfold InThen at h h'
  det; det
  refine both_det h h' ?_ ?_ <;> clear h h' <;> intro h h'
  · exact hk _ _ h h'
  · det; exact hk _ _ h h'

theorem checks_proven : ChecksAre (fun {_} W f => checkFactoryE W f) (fun {_} W f k => checkKwOnlyE W f k)
    (fun {_} W f => checkMutableE W f) := by
  intro σ W fd kw s
  refine ⟨fun R hR => ?_, fun R hR => ?_, fun R hR => ?_⟩ <;> dsimp only at hR ⊢
  · simp only [checkFactoryE, fmtA] at hR
    refine in_then hR ?_
    clear hR; intro b s hR
    norm; run
  · simp only [checkKwOnlyE, fmtA] at hR
    refine in_then hR ?_
    clear hR; intro b s hR
    norm; run
  · simp only [checkMutableE, fmtA] at hR
    norm; run

theorem getFieldBody_proven : GetFieldBody := by
  refine ⟨pickField_proven, classify_proven, checks_proven, ?_⟩
  intro σ W cls name aType kw s
  dsimp only
  generalize hR : getFieldE W cls name aType kw s = R
  replace hR := hR.symm
  simp only [getFieldE] at hR
  run

theorem pickField_unique {f : {σ : Type} → DWorld σ → Ref → Ref → EM σ Ref} (hf : PickFieldIs f) {σ : Type} (W : DWorld σ)
    (c n : Ref) (s : σ) : f W c n s = pickFieldE W c n s := by
  refine attr_det (hf σ W c n s) (pickField_proven σ W c n s) ?_
  intro v s h h'
  dsimp only at h h'
  dets

theorem classify_unique {f : {σ : Type} → DWorld σ → Ref → Ref → Ref → EM σ Unit} (hf : ClassifyIs f) {σ : Type}
    (W : DWorld σ) (fd a c : Ref) (s : σ) : f W fd a c s = classifyE W fd a c s := by
  have h := hf σ W fd a c s
  have h' := classify_proven σ W fd a c s
  dsimp only at h h'
  dets

theorem checks_unique {f1 : {σ : Type} → DWorld σ → Ref → EM σ Unit} {f2 : {σ : Type} → DWorld σ → Ref → Ref → EM σ Unit}
    {f3 : {σ : Type} → DWorld σ → Ref → EM σ Unit} (hf : ChecksAre f1 f2 f3) {σ : Type} (W : DWorld σ) (fd kw : Ref) (s : σ) :
    f1 W fd s = checkFactoryE W fd s ∧ f2 W fd kw s = checkKwOnlyE W fd kw s ∧ f3 W fd s = checkMutableE W fd s := by
  obtain ⟨h1, h2, h3⟩ := hf σ W fd kw s
  obtain ⟨m1, m2, m3⟩ := checks_proven σ W fd kw s
  refine ⟨?_, ?_, ?_⟩
  · refine in_det (h1 _ rfl) (m1 _ rfl) ?_
    intro b s h h'
    dets
  · refine in_det (h2 _ rfl) (m2 _ rfl) ?_
    intro b s h h'
    dets
  · have h := h3 _ rfl
    have h' := m3 _ rfl
    clear h1 h2 h3 m1 m2 m3
    dets

theorem getField_unique {f : {σ : Type} → DWorld σ → Ref → Ref → Ref → Ref → EM σ Ref} (hf : GetFieldIs f) {σ : Type}
    (W : DWorld σ) (c n a k : Ref) (s : σ) : f W c n a k s = getFieldE W c n a k s := by
  have h := hf σ W c n a k s
  have h' := getFieldBody_proven.2.2.2 σ W c n a k s
  dsimp only at h h'
  dets

/-! ### `_AutoDocstring.__get__` -/

/-- `s.replace(" -> None", "")` by its result: the text before the first occurrence, then the same for the text after it; a
text without one is unchanged. -/
inductive ArrowsGone : List Char → List Char → Prop where
  | none (s : List Char) (h : ¬∃ a b, s = a ++ (" -> None".toList ++ b)) : ArrowsGone s s
  | some (a b c : List Char) (h : ¬∃ a' b', a.length > a'.length ∧ a ++ (" -> None".toList ++ b) = a' ++ (" -> None".toList ++ b'))
      (hb : ArrowsGone b c) : ArrowsGone (a ++ (" -> None".toList ++ b)) (a ++ c)

/-- `_AutoDocstring.__get__(self, _obj, cls)`. In the `try`: `import inspect`, the read of `inspect.signature`, one call
`signature(cls, annotation_format=Format.FORWARDREF)`, `str` of the result and `replace(" -> None", "")`. A `TypeError` or
`ValueError` of any of these, subclasses included, makes the signature text empty; any other exception goes out. Then
`cls.__name__` is read, the text is added to it, the sum is stored as `cls.__doc__`, and that same object is the result; an
exception of these three goes out. For a name and a signature that are `str` the stored text is the name followed by the
signature without its ` -> None`s. -/
def AutoDocIs (f : {σ : Type} → DWorld σ → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (cls : Ref) (s : σ),
    let r := f W cls s
    let finish (sig : Ref) (s : σ) : Prop :=
      Then (W.getattr cls "__name__" s) r fun name s =>
        Then (W.add name sig s) r fun doc s => Then (W.setattr cls "__doc__" doc s) r fun _ s => r = (.ok doc, s)
    let caught (e : PyExc) (s : σ) : Prop :=
      (W.isType e = true ∨ W.isValue e = true → finish (W.str "") s) ∧
      (¬(W.isType e = true ∨ W.isValue e = true) → r = (.error e, s))
    let step (m : Py Ref × σ) (k : Ref → σ → Prop) : Prop :=
      (∀ e s1, m = (.error e, s1) → caught e s1) ∧ (∀ a s1, m = (.ok a, s1) → k a s1)
    step (W.importInspect s) fun inspect s => step (W.getattr inspect "signature" s) fun signature s =>
      step (W.call signature [cls] [("annotation_format", W.glob "Format.FORWARDREF")] s) fun sig s =>
      step (W.call (W.glob "str") [sig] [] s) fun text s => step (W.replace text " -> None" "" s) fun text s => finish text s

/-- For a signature text `t` and a class name `n` that are exact `str` objects, the text stored and returned is `n` and `t`
without its ` -> None`s. -/
def DocTextIs (f : {σ : Type} → DWorld σ → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (cls inspect signature sig : Ref) (n t : String) (s s1 s2 s3 s4 s5 s6 : σ),
    W.importInspect s = (.ok inspect, s1) → W.getattr inspect "signature" s1 = (.ok signature, s2) →
    W.call signature [cls] [("annotation_format", W.glob "Format.FORWARDREF")] s2 = (.ok sig, s3) →
    W.call (W.glob "str") [sig] [] s3 = (.ok (W.str t), s4) → W.getattr cls "__name__" s4 = (.ok (W.str n), s5) →
    ∃ u, ArrowsGone t.toList u ∧
      (W.setattr cls "__doc__" (W.str (n ++ String.ofList u)) s5 = (.ok (), s6) →
        f W cls s = (.ok (W.str (n ++ String.ofList u)), s6))

theorem step_det {α : Type} {P : Prop} {m : Py α × σ} {c c' : PyExc → σ → Prop} {k k' : α → σ → Prop}
    (h : (∀ e s1, m = (.error e, s1) → c e s1) ∧ (∀ a s1, m = (.ok a, s1) → k a s1))
    (h' : (∀ e s1, m = (.error e, s1) → c' e s1) ∧ (∀ a s1, m = (.ok a, s1) → k' a s1))
    (h1 : ∀ e s, c e s → c' e s → P) (h2 : ∀ a s, k a s → k' a s → P) : P := by
  rcases hm : m with ⟨e | a, s⟩
  · exact h1 e s (h.1 e s hm) (h'.1 e s hm)
  · exact h2 a s (h.2 a s hm) (h'.2 a s hm)

def AutoDocBody : Prop := AutoDocIs (fun {_} W c => autoDocE W c) ∧ DocTextIs (fun {_} W c => autoDocE W c)

theorem drop_head (c : Char) (r : List Char) (h : ¬∃ b, c :: r = " -> None".toList ++ b) :
    dropArrowNone (c :: r) = c :: dropArrowNone r := by
  rw [dropArrowNone.eq_def]
  split
  · rename_i r' e
    exact absurd ⟨r', e⟩ h
  · rename_i e; cases e; rfl
  · rename_i e; cases e

theorem drop_arrow (b : List Char) : dropArrowNone (" -> None".toList ++ b) = dropArrowNone b := by
  show dropArrowNone (' ' :: '-' :: '>' :: ' ' :: 'N' :: 'o' :: 'n' :: 'e' :: b) = _
  rw [dropArrowNone]

theorem drop_none : ∀ s : List Char, (¬∃ a b, s = a ++ (" -> None".toList ++ b)) → dropArrowNone s = s
  | [], _ => rfl
  | c :: r, h => by
    rw [drop_head c r fun ⟨b, e⟩ => h ⟨[], b, e⟩, drop_none r fun ⟨a, b, e⟩ => h ⟨c :: a, b, by rw [e]; rfl⟩]

theorem drop_first : ∀ (a b : List Char),
    (¬∃ a' b', a.length > a'.length ∧ a ++ (" -> None".toList ++ b) = a' ++ (" -> None".toList ++ b')) →
    dropArrowNone (a ++ (" -> None".toList ++ b)) = a ++ dropArrowNone b
  | [], b, _ => drop_arrow b
  | c :: a, b, h => by
    rw [List.cons_append, drop_head c (a ++ (" -> None".toList ++ b)) fun ⟨b', e⟩ => h ⟨[], b', by simp, e⟩, drop_first a b fun ⟨a', b', h1, e⟩ =>
      h ⟨c :: a', b', by simpa using h1, by simp only [List.cons_append, e]⟩]
    rfl

/-- `ArrowsGone` fixes the text, and `dropArrowNone` finds it. -/
theorem arrows_unique {s u : List Char} (h : ArrowsGone s u) : u = dropArrowNone s := by
  induction h with
  | none s h => exact (drop_none s h).symm
  | some a b c h _ ih => rw [drop_first a b h, ih]

theorem first_arrow : ∀ s : List Char, (¬∃ a b, s = a ++ (" -> None".toList ++ b)) ∨
    ∃ a b, s = a ++ (" -> None".toList ++ b) ∧
      ¬∃ a' b', a.length > a'.length ∧ a ++ (" -> None".toList ++ b) = a' ++ (" -> None".toList ++ b')
  | [] => .inl fun ⟨a, b, e⟩ => by simp at e
  | c :: r => by
    by_cases h : ∃ b, c :: r = " -> None".toList ++ b
    · obtain ⟨b, e⟩ := h
      exact .inr ⟨[], b, e, fun ⟨_, _, h, _⟩ => by simp at h⟩
    · rcases first_arrow r with h1 | ⟨a, b, e, h1⟩
      · refine .inl ?_
        rintro ⟨a, b, e⟩
        rcases a with _ | ⟨d, a⟩
        · exact h ⟨b, e⟩
        · exact h1 ⟨a, b, (List.cons.inj e).2⟩
      · refine .inr ⟨c :: a, b, by rw [e]; rfl, ?_⟩
        rintro ⟨a', b', h2, e2⟩
        rcases a' with _ | ⟨d, a'⟩
        · exact h ⟨b', by rw [e]; exact e2⟩
        · exact h1 ⟨a', b', by simpa using h2, (List.cons.inj e2).2⟩

theorem arrows_exist : ∀ (n : Nat) (s : List Char), s.length ≤ n → ArrowsGone s (dropArrowNone s) := by
  intro n
  induction n with
  | zero =>
    intro s h
    have : s = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    subst this
    exact .none _ fun ⟨a, b, e⟩ => by simp at e
  | succ n ih =>
    intro s h
    rcases first_arrow s with h1 | ⟨a, b, rfl, h1⟩
    · rw [drop_none s h1]; exact .none s h1
    · rw [drop_first a b h1]
      refine .some a b _ h1 (ih b ?_)
      simp only [List.length_append] at h
      have : " -> None".toList.length = 8 := rfl
      omega

theorem try_run {m : EM σ α} {p : PyExc → Bool} {d : α} {T : α → EM σ β} {s : σ} {R : Py β × σ}
    (hR : R = (tryE m p (pure d) >>= T) s) :
    (∀ e s1, m s = (.error e, s1) → (p e = true → R = T d s1) ∧ (¬p e = true → R = (.error e, s1))) ∧
    (∀ a s1, m s = (.ok a, s1) → R = T a s1) := by
  subst hR
  refine ⟨fun e s1 h => ⟨fun hp => ?_, fun hp => ?_⟩, fun a s1 h => ?_⟩
  · simp only [bind_run, tryE_run, h, hp, if_true, pure_run]
  · simp only [bind_run, tryE_run, h, hp, Bool.false_eq_true, if_false]
  · simp only [bind_run, tryE_run, h]

theorem autoDocBody_proven : AutoDocBody := by
  constructor
  · intro σ W cls s
    dsimp only
    generalize hR : autoDocE W cls s = R
    replace hR := hR.symm
    simp only [autoDocE] at hR
    obtain ⟨fe, fo⟩ := try_run hR
    have fin : ∀ (sig : Ref) (s : σ), R = (W.getattr cls "__name__" >>= fun name => W.add name sig >>= fun doc =>
        W.setattr cls "__doc__" doc >>= fun _ => pure doc) s →
        Then (W.getattr cls "__name__" s) R fun name s =>
        Then (W.add name sig s) R fun doc s => Then (W.setattr cls "__doc__" doc s) R fun _ s => R = (.ok doc, s) := by
      clear hR fe fo; intro sig s hR; run
    have caught : ∀ (e : PyExc) (s1 : σ), signatureE W cls s = (.error e, s1) →
        (W.isType e = true ∨ W.isValue e = true →
          Then (W.getattr cls "__name__" s1) R fun name s =>
          Then (W.add name (W.str "") s) R fun doc s => Then (W.setattr cls "__doc__" doc s) R fun _ s => R = (.ok doc, s)) ∧
        (¬(W.isType e = true ∨ W.isValue e = true) → R = (.error e, s1)) := by
      intro e s1 h
      exact ⟨fun hc => fin _ _ ((fe e s1 h).1 (by simpa using hc)), fun hc => (fe e s1 h).2 (by simpa using hc)⟩
    refine ⟨fun e s1 h1 => ?_, fun a1 s1 h1 => ⟨fun e s2 h2 => ?_, fun a2 s2 h2 => ⟨fun e s3 h3 => ?_, fun a3 s3 h3 =>
      ⟨fun e s4 h4 => ?_, fun a4 s4 h4 => ⟨fun e s5 h5 => ?_, fun a5 s5 h5 => ?_⟩⟩⟩⟩⟩
    · exact caught _ _ (by simp only [signatureE, bind_run, h1])
    · exact caught _ _ (by simp only [signatureE, bind_run, h1, h2])
    · exact caught _ _ (by simp only [signatureE, bind_run, h1, h2, h3])
    · exact caught _ _ (by simp only [signatureE, bind_run, h1, h2, h3, h4])
    · exact caught _ _ (by simp only [signatureE, bind_run, h1, h2, h3, h4, h5])
    · exact fin _ _ (fo _ _ (by simp only [signatureE, bind_run, h1, h2, h3, h4, h5]))
  · intro σ W cls inspect signature sig n t s s1 s2 s3 s4 s5 s6 h1 h2 h3 h4 h5
    refine ⟨dropArrowNone t.toList, arrows_exist _ _ (Nat.le_refl _), fun h6 => ?_⟩
    simp only [autoDocE, signatureE, bind_run, tryE_run, h1, h2, h3, h4, W.replace_str, h5, W.add_str, h6, pure_run]

theorem autoDoc_unique {f : {σ : Type} → DWorld σ → Ref → EM σ Ref} (hf : AutoDocIs f) {σ : Type} (W : DWorld σ)
    (c : Ref) (s : σ) : f W c s = autoDocE W c s := by
  have h := hf σ W c s
  have h' := autoDocBody_proven.1 σ W c s
  dsimp only at h h'
  repeat' first
    | exact h.trans h'.symm
    | (refine both_det h h' ?_ ?_ <;> clear h h' <;> intro h h')
    | det
    | (refine step_det h h' ?_ ?_ <;> clear h h' <;> intro a s h h')

end PyLean.CoreLibs.EnumDC.Eff
