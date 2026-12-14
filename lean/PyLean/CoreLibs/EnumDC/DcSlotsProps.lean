import PyLean.CoreLibs.EnumDC.DcSlots
import PyLean.CoreLibs.EnumDC.DcHelpersProps

/-!
Whole-body theorems for `DcSlots.lean`: every outcome, for every state and callback behaviour, in terms of the
callbacks' results, and object identity where the source allocates.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ O : Type}

theorem allocS_apply (mk : σ → O × σ) (s : σ) : allocS mk s = .ok (mk s).1 (mk s).2 := rfl

/-! ### `InitVar.__class_getitem__` -/

/-- A lawful `InitVar` heap: `newIV` allocates and leaves every other object's slot alone; `setSlot s o v` writes `o`'s
slot only and allocates nothing. -/
structure IVHeap.Lawful (H : Heap σ O) (X : IVHeap σ O) : Prop where
  alloc : H.Allocates X.newIV
  newKeeps : ∀ s o, o ≠ (X.newIV s).1 → X.slot (X.newIV s).2 o = X.slot s o
  setGet : ∀ s o v, X.slot (X.setSlot s o v) o = v
  setOther : ∀ s o o' v, o' ≠ o → X.slot (X.setSlot s o v) o' = X.slot s o'
  setLive : ∀ s o v o', H.live (X.setSlot s o v) o' ↔ H.live s o'

/-- `InitVar[t]` (and `Sub[t]`, whatever `cls` is): exactly one new object, which did not exist before (so it is not
any earlier `InitVar[t]`), whose `type` slot is `t`; no other object's slot changes and nothing else is made. -/
def InitVarClassGetitemFresh : Prop :=
  ∀ (H : Heap σ O) (X : IVHeap σ O), X.Lawful H → ∀ (cls t : O) (s : σ),
    initVarClassGetitem X cls t s = .ok (X.newIV s).1 (X.setSlot (X.newIV s).2 (X.newIV s).1 (some t)) ∧
    ¬ H.live s (X.newIV s).1 ∧
    (∀ o, H.live (X.setSlot (X.newIV s).2 (X.newIV s).1 (some t)) o ↔ (H.live s o ∨ o = (X.newIV s).1)) ∧
    X.slot (X.setSlot (X.newIV s).2 (X.newIV s).1 (some t)) (X.newIV s).1 = some t ∧
    ∀ o, o ≠ (X.newIV s).1 → X.slot (X.setSlot (X.newIV s).2 (X.newIV s).1 (some t)) o = X.slot s o

theorem initVarClassGetitemFresh_proven : @InitVarClassGetitemFresh σ O := by
  intro H X hX cls t s
  refine ⟨rfl, (hX.alloc s).1, fun o => ?_, hX.setGet _ _ _, fun o ho => ?_⟩
  · rw [hX.setLive]; exact (hX.alloc s).2 o
  · rw [hX.setOther _ _ _ _ ho, hX.newKeeps _ _ ho]

def InitVarClassGetitemFreshAll : Prop := ∀ (σ O : Type), @InitVarClassGetitemFresh σ O
theorem initVarClassGetitemFreshAll_proven : InitVarClassGetitemFreshAll :=
  fun σ O => @initVarClassGetitemFresh_proven σ O

/-! ### `dataclass` -/

/-- `dataclass(...)`, every outcome: the new `wrap` function over the ten parameters (missing ones at their defaults,
in signature order) is made first; with no `cls`, or `cls` `None`, it is the result; otherwise `_process_class` runs
with `cls` and the ten values in the order `init, repr, eq, order, unsafe_hash, frozen, match_args, kw_only, slots,
weakref_slot`, and its outcome is the result. -/
def DataclassExact : Prop :=
  ∀ (E : DcEnv σ O) (boolO : Bool → O) (newWrap : List O → σ → O × σ) (pc : O → List O → PyS σ O)
    (cls : Option O) (k : DcKw O) (s : σ),
    let args := [k.init.getD (boolO true), k.repr.getD (boolO true), k.eq.getD (boolO true),
      k.order.getD (boolO false), k.unsafeHash.getD (boolO false), k.frozen.getD (boolO false),
      k.matchArgs.getD (boolO true), k.kwOnly.getD (boolO false), k.slots.getD (boolO false),
      k.weakrefSlot.getD (boolO false)]
    dataclassDeco E boolO newWrap pc cls k s =
      match cls with
      | none => .ok (newWrap args s).1 (newWrap args s).2
      | some c => if E.isNone c then .ok (newWrap args s).1 (newWrap args s).2 else pc c args (newWrap args s).2

theorem dataclassExact_proven : @DataclassExact σ O := by
  intro E boolO newWrap pc cls k s
  cases cls with
  | none => rfl
  | some c =>
    simp only [dataclassDeco, DcKw.bound, bind_apply, allocS_apply]
    cases E.isNone c <;> rfl

def DataclassExactAll : Prop := ∀ (σ O : Type), @DataclassExact σ O
theorem dataclassExactAll_proven : DataclassExactAll := fun σ O => @dataclassExact_proven σ O

/-! ### `_update_func_cell_for__class__` -/

/-- `_update_func_cell_for__class__(f, oldcls, newcls)`, every outcome: `None` is `False` at once; the lookups of
`__code__`, `co_freevars`, `index` and the call `index("__class__")` run in order, a `ValueError` from any of them
giving `False` and any other exception going out; then `__closure__[idx]`; reading `cell_contents`, an empty cell's
`ValueError` giving `False`; the cell is rewritten to `newcls` and the answer is `True` exactly when it held `oldcls`. -/
def UpdateFuncCellExact : Prop :=
  ∀ (E : DcEnv σ O) (f oldcls newcls : O) (s : σ),
    updateFuncCell E f oldcls newcls s =
      if E.isNone f then .ok false s else
      match E.getattr f "__code__".toList s with
      | .error e s1 => if E.catches e "ValueError" then .ok false s1 else .error e s1
      | .ok code s1 =>
        match E.getattr code "co_freevars".toList s1 with
        | .error e s2 => if E.catches e "ValueError" then .ok false s2 else .error e s2
        | .ok fv s2 =>
          match E.getattr fv "index".toList s2 with
          | .error e s3 => if E.catches e "ValueError" then .ok false s3 else .error e s3
          | .ok m s3 =>
            match E.call m [E.ofStr "__class__".toList] s3 with
            | .error e s4 => if E.catches e "ValueError" then .ok false s4 else .error e s4
            | .ok idx s4 =>
              match E.getattr f "__closure__".toList s4 with
              | .error e s5 => .error e s5
              | .ok cl s5 =>
                match E.getitem cl idx s5 with
                | .error e s6 => .error e s6
                | .ok cell s6 =>
                  match E.getattr cell "cell_contents".toList s6 with
                  | .error e s7 => if E.catches e "ValueError" then .ok false s7 else .error e s7
                  | .ok contents s7 =>
                    if E.same contents oldcls then
                      match E.setattr cell "cell_contents".toList newcls s7 with
                      | .error e s8 => .error e s8
                      | .ok () s8 => .ok true s8
                    else .ok false s7

theorem map_some_apply {α : Type} (x : PyS σ α) (s : σ) :
    (some <$> x : PyS σ (Option α)) s = match x s with
      | .ok a s1 => .ok (some a) s1
      | .error e s1 => .error e s1 := by
  show EStateM.map some x s = _
  unfold EStateM.map
  cases x s <;> rfl

theorem exceptValue_apply (E : DcEnv σ O) {α : Type} (x : PyS σ α) (s : σ) :
    exceptValue E x s = match x s with
      | .ok a s1 => .ok (some a) s1
      | .error e s1 => if E.catches e "ValueError" then .ok none s1 else .error e s1 := by
  unfold exceptValue
  rw [tryCatch_apply, map_some_apply]
  cases x s with
  | ok a s1 => rfl
  | error e s1 => by_cases h : E.catches e "ValueError" <;> simp [h, pure_apply, throw_apply]

theorem updateFuncCellExact_proven : @UpdateFuncCellExact σ O := by
  intro E f oldcls newcls s
  unfold updateFuncCell
  cases hn : E.isNone f with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_apply, exceptValue_apply, classFreevarIndex]
    cases E.getattr f "__code__".toList s with
    | error e s1 => by_cases h : E.catches e "ValueError" <;> simp [h, pure_apply, throw_apply]
    | ok code s1 =>
      simp only [bind_apply]
      cases E.getattr code "co_freevars".toList s1 with
      | error e s2 => by_cases h : E.catches e "ValueError" <;> simp [h, pure_apply, throw_apply]
      | ok fv s2 =>
        simp only [bind_apply]
        cases E.getattr fv "index".toList s2 with
        | error e s3 => by_cases h : E.catches e "ValueError" <;> simp [h, pure_apply, throw_apply]
        | ok m s3 =>
          simp only
          cases E.call m [E.ofStr "__class__".toList] s3 with
          | error e s4 => by_cases h : E.catches e "ValueError" <;> simp [h, pure_apply, throw_apply]
          | ok idx s4 =>
            simp only [bind_apply]
            cases E.getattr f "__closure__".toList s4 with
            | error e s5 => rfl
            | ok cl s5 =>
              simp only [bind_apply]
              cases E.getitem cl idx s5 with
              | error e s6 => rfl
              | ok cell s6 =>
                simp only [bind_apply, exceptValue_apply]
                cases E.getattr cell "cell_contents".toList s6 with
                | error e s7 => by_cases h : E.catches e "ValueError" <;> simp [h, pure_apply, throw_apply]
                | ok contents s7 =>
                  simp only
                  cases E.same contents oldcls with
                  | false => rfl
                  | true =>
                    simp only [↓reduceIte, bind_apply]
                    cases E.setattr cell "cell_contents".toList newcls s7 <;> rfl

def UpdateFuncCellExactAll : Prop := ∀ (σ O : Type), @UpdateFuncCellExact σ O
theorem updateFuncCellExactAll_proven : UpdateFuncCellExactAll := fun σ O => @updateFuncCellExact_proven σ O

/-! ### `_create_slots` -/

/-- `_create_slots(...)`, every outcome: `weakref_slot` is tested first; then for each name of `field_names`, followed
by `'__weakref__'` when the test was true, `inherited_slots.__contains__` runs, a name it holds being skipped; a kept
name's docstring is `getattr(defined_fields.get(name), 'doc', None)` (only an `AttributeError` defaults); the name goes
into the dict with it (a name met again keeps its first place, with the later value). The dict is the result when any
docstring is not `None`, else the tuple of its keys in order. Exceptions go out at once. -/
def CreateSlotsExact : Prop :=
  ∀ (E : DcEnv σ O) (df : IDict O) (inh : List Char → PyS σ Bool),
    (∀ (fieldNames : List (List Char)) (w : O) (s : σ),
      createSlots E df inh fieldNames w s =
        match truthOf E w s with
        | .error e s1 => .error e s1
        | .ok b s1 =>
          match createSlotsLoop E inh df (fieldNames ++ (if b then ["__weakref__".toList] else [])) false [] s1 with
          | .error e s2 => .error e s2
          | .ok (true, slots) s2 => .ok (.dict slots) s2
          | .ok (false, slots) s2 => .ok (.tuple (slots.map (·.1))) s2) ∧
    (∀ seen slots (s : σ), createSlotsLoop E inh df [] seen slots s = .ok (seen, slots) s) ∧
    (∀ n rest seen slots (s : σ), createSlotsLoop E inh df (n :: rest) seen slots s =
      match inh n s with
      | .error e s1 => .error e s1
      | .ok true s1 => createSlotsLoop E inh df rest seen slots s1
      | .ok false s1 =>
        match E.getattr (((df.find? (·.1 == n)).map (·.2)).getD E.noneO) "doc".toList s1 with
        | .error e s2 =>
          if E.catches e "AttributeError" then
            createSlotsLoop E inh df rest (if E.isNone E.noneO then seen else true)
              (dictPut slots n E.noneO) s2
          else .error e s2
        | .ok d s2 => createSlotsLoop E inh df rest (if E.isNone d then seen else true) (dictPut slots n d) s2)

theorem dcGetattrDflt_apply (E : DcEnv σ O) (o : O) (name : List Char) (s : σ) :
    dcGetattrDflt E o name s = match E.getattr o name s with
      | .ok v s1 => .ok (some v) s1
      | .error e s1 => if E.catches e "AttributeError" then .ok none s1 else .error e s1 := by
  unfold dcGetattrDflt
  rw [tryCatch_apply, map_some_apply]
  cases E.getattr o name s with
  | ok a s1 => rfl
  | error e s1 => by_cases h : E.catches e "AttributeError" <;> simp [h, pure_apply, throw_apply]

theorem createSlotsExact_proven : @CreateSlotsExact σ O := by
  intro E df inh
  refine ⟨fun fieldNames w s => ?_, fun _ _ _ => rfl, fun n rest seen slots s => ?_⟩
  · simp only [createSlots, bind_apply]
    cases truthOf E w s with
    | error e s1 => rfl
    | ok b s1 =>
      simp only
      cases createSlotsLoop E inh df (fieldNames ++ (if b then ["__weakref__".toList] else [])) false [] s1 with
      | error e s2 => rfl
      | ok r s2 => obtain ⟨seen, slots⟩ := r; cases seen <;> rfl
  · simp only [createSlotsLoop, bind_apply]
    cases inh n s with
    | error e s1 => rfl
    | ok b s1 =>
      cases b with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_apply, dcGetattrDflt_apply]
        cases E.getattr (((df.find? (·.1 == n)).map (·.2)).getD E.noneO) "doc".toList s1 with
        | ok d s2 => rfl
        | error e s2 => by_cases h : E.catches e "AttributeError" <;> simp [h, pure_apply, throw_apply]

def CreateSlotsExactAll : Prop := ∀ (σ O : Type), @CreateSlotsExact σ O
theorem createSlotsExactAll_proven : CreateSlotsExactAll := fun σ O => @createSlotsExact_proven σ O

/-! ### `_make_annotate_function` -/

/-- `_make_annotate_function(cls, method_name, annotation_fields, return_type)` and the `__annotate__` it makes, every
outcome. Making it: one new function over the cells `(cls, annotation_fields, return_type)`, which did not exist
before; `__generated_by_dataclasses__` is set to `True`; `cls.__qualname__` is read and formatted, then `method_name`;
the function's `__qualname__` becomes `<qualname>.<method_name>.__annotate__`; exceptions go out at once, the function
then already made. Calling it with `format`: `annotationlib.Format` is read; `format` is compared with `Format.VALUE`,
`Format.FORWARDREF`, `Format.STRING` in turn, each member read just before its comparison, stopping at the first
match; with none, `NotImplementedError(format)`. Otherwise `get_annotations(base, format=format)` runs for each base of
`cls.__mro__`, last first, the dicts merged in that order; the names of `annotation_fields` found there are kept in
order with their merged values; when `return_type` is not `MISSING`, `"return"` is added last: `type_repr(return_type)`
when `format == Format.STRING` (the member read again), else `return_type` itself. -/
def MakeAnnotateExact : Prop :=
  ∀ (E : DcEnv σ O) (A : AnnEnv σ O) (F : FnHeap σ O),
    (∀ (H : Heap σ O) (cls methodName : O) (fields : List (List Char)) (ret : O) (s : σ),
      H.Allocates (F.newFn ⟨cls, fields, ret⟩) →
      ¬ H.live s (F.newFn ⟨cls, fields, ret⟩ s).1 ∧
      makeAnnotateFunction E A F cls methodName fields ret s =
        let f := (F.newFn ⟨cls, fields, ret⟩ s).1
        let s1 := F.fnSet (F.newFn ⟨cls, fields, ret⟩ s).2 f "__generated_by_dataclasses__".toList A.trueO
        match E.getattr cls "__qualname__".toList s1 with
        | .error e s2 => .error e s2
        | .ok q s2 =>
          match fmtS E q s2 with
          | .error e s3 => .error e s3
          | .ok qs s3 =>
            match fmtS E methodName s3 with
            | .error e s4 => .error e s4
            | .ok ms s4 =>
              .ok f (F.fnSet s4 f "__qualname__".toList (E.ofStr (qs ++ ['.'] ++ ms ++ ".__annotate__".toList)))) ∧
    (∀ (missing : O) (c : AnnCells O) (format : O) (s : σ),
      annotateBody E A missing c format s =
        match E.getattr A.annlib "Format".toList s with
        | .error e s1 => .error e s1
        | .ok fc s1 =>
          match formatMatches E A fc format ["VALUE".toList, "FORWARDREF".toList, "STRING".toList] s1 with
          | .error e s2 => .error e s2
          | .ok false s2 => .error (A.argExc "NotImplementedError" format) s2
          | .ok true s2 =>
            match annMroLoop A format (A.mro c.cls).reverse [] s2 with
            | .error e s3 => .error e s3
            | .ok clsAnn s3 =>
              if E.same c.ret missing then .ok (annPick clsAnn c.fields []) s3 else
              match E.getattr fc "STRING".toList s3 with
              | .error e s4 => .error e s4
              | .ok st s4 =>
                match A.eqB format st s4 with
                | .error e s5 => .error e s5
                | .ok true s5 =>
                  match A.typeRepr c.ret s5 with
                  | .error e s6 => .error e s6
                  | .ok r s6 => .ok (dictPut (annPick clsAnn c.fields []) "return".toList r) s6
                | .ok false s5 => .ok (dictPut (annPick clsAnn c.fields []) "return".toList c.ret) s5) ∧
    (∀ (fc format : O) (s : σ), formatMatches E A fc format [] s = .ok false s) ∧
    (∀ (fc format : O) m rest (s : σ), formatMatches E A fc format (m :: rest) s =
      match E.getattr fc m s with
      | .error e s1 => .error e s1
      | .ok v s1 =>
        match A.eqB format v s1 with
        | .error e s2 => .error e s2
        | .ok true s2 => .ok true s2
        | .ok false s2 => formatMatches E A fc format rest s2) ∧
    (∀ (format : O) acc (s : σ), annMroLoop A format [] acc s = .ok acc s) ∧
    (∀ (format b : O) rest acc (s : σ), annMroLoop A format (b :: rest) acc s =
      match A.getAnn b format s with
      | .error e s1 => .error e s1
      | .ok d s1 => annMroLoop A format rest (d.foldl (fun m p => dictPut m p.1 p.2) acc) s1) ∧
    (∀ (clsAnn acc : IDict O), annPick clsAnn [] acc = acc) ∧
    (∀ (clsAnn acc : IDict O) k rest, annPick clsAnn (k :: rest) acc =
      match clsAnn.find? (·.1 == k) with
      | some p => annPick clsAnn rest (dictPut acc k p.2)
      | none => annPick clsAnn rest acc)

theorem makeAnnotateExact_proven : @MakeAnnotateExact σ O := by
  intro E A F
  refine ⟨fun H cls methodName fields ret s hA => ⟨(hA s).1, ?_⟩, fun missing c format s => ?_, fun _ _ _ => rfl,
    fun fc format m rest s => ?_, fun _ _ _ => rfl, fun format b rest acc s => ?_, fun _ _ => rfl,
    fun _ _ _ _ => rfl⟩
  · simp only [makeAnnotateFunction, bind_apply, allocS_apply, modify_apply]
    cases E.getattr cls "__qualname__".toList _ with
    | error e s2 => rfl
    | ok q s2 =>
      simp only [bind_apply]
      cases fmtS E q s2 with
      | error e s3 => rfl
      | ok qs s3 =>
        simp only [bind_apply]
        cases fmtS E methodName s3 <;> rfl
  · simp only [annotateBody, bind_apply]
    cases E.getattr A.annlib "Format".toList s with
    | error e s1 => rfl
    | ok fc s1 =>
      simp only [bind_apply]
      cases formatMatches E A fc format ["VALUE".toList, "FORWARDREF".toList, "STRING".toList] s1 with
      | error e s2 => rfl
      | ok b s2 =>
        cases b with
        | false => rfl
        | true =>
          simp only [↓reduceIte, bind_apply]
          cases annMroLoop A format (A.mro c.cls).reverse [] s2 with
          | error e s3 => rfl
          | ok clsAnn s3 =>
            simp only
            cases E.same c.ret missing with
            | true => rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, bind_apply]
              cases E.getattr fc "STRING".toList s3 with
              | error e s4 => rfl
              | ok st s4 =>
                simp only [bind_apply]
                cases A.eqB format st s4 with
                | error e s5 => rfl
                | ok b5 s5 =>
                  cases b5 with
                  | false => rfl
                  | true => simp only [↓reduceIte, bind_apply]; cases A.typeRepr c.ret s5 <;> rfl
  · simp only [formatMatches, bind_apply]
    cases E.getattr fc m s with
    | error e s1 => rfl
    | ok v s1 =>
      simp only [bind_apply]
      cases A.eqB format v s1 with
      | error e s2 => rfl
      | ok b s2 => cases b <;> rfl
  · simp only [annMroLoop, bind_apply, dcDictUpdate]
    cases A.getAnn b format s <;> rfl

def MakeAnnotateExactAll : Prop := ∀ (σ O : Type), @MakeAnnotateExact σ O
theorem makeAnnotateExactAll_proven : MakeAnnotateExactAll := fun σ O => @makeAnnotateExact_proven σ O

/-! ### A getter that is not a Python function

`_add_slots` (Lib/dataclasses.py:1408-1412) passes each of a property's `fget`, `fset`, `fdel` to
`_update_func_cell_for__class__`. Its comment (:1294-1296) says the only non-function it expects is `None` ("Nothing to
do in that case"); a getter that is any other callable (`operator.attrgetter`, `functools.partial`, a builtin) has no
`__code__`, and the `AttributeError` of :1298 is not caught, so `@dataclass(slots=True)` rejects a class that
`@dataclass` accepts. -/

/-- A callable that is not `None` and has no `__code__` attribute has no cell to fix: `_update_func_cell_for__class__`
answers `False` from the state the failed lookup left. -/
def UpdateFuncCellNonFunction : Prop :=
  ∀ (σ O : Type) (E : DcEnv σ O) (f oldcls newcls : O) (s s1 : σ) (e : PyExc),
    E.isNone f = false → E.getattr f "__code__".toList s = .error e s1 → E.catches e "AttributeError" = true →
    updateFuncCell E f oldcls newcls s = .ok false s1

/-- The `AttributeError` of a lookup on `operator.attrgetter('x')`. -/
def noCodeErr : PyExc := .named "AttributeError" "'operator.attrgetter' object has no attribute '__code__'"

/-- One object, the getter, which is not `None` and has no attributes; nothing else is needed. -/
def noCodeEnv : DcEnv Unit Unit where
  repr := fun _ => throw noCodeErr
  str := fun _ => throw noCodeErr
  truth := fun _ => pure true
  call := fun _ _ => throw noCodeErr
  hash := fun _ => pure 0
  getattr := fun _ _ => throw noCodeErr
  getitem := fun _ _ => throw noCodeErr
  isNone := fun _ => false
  asStr := fun _ => none
  asInt := fun _ => none
  ofStr := fun _ => ()
  tupleItems := fun _ => none
  excParent := fun _ => []
  same := fun _ _ => true
  typeOf := fun _ => ()
  noneO := ()
  fmt := fun _ => throw noCodeErr
  isType := fun _ => pure false
  isStrInst := fun _ => pure false
  getattrO := fun _ _ => throw noCodeErr
  setattr := fun _ _ _ => throw noCodeErr
  objSetattr := fun _ _ _ => throw noCodeErr
  iter := fun _ => throw noCodeErr
  next := fun _ => throw noCodeErr
  iterAll := fun _ => throw noCodeErr
  dictValues := fun _ => none
  neZero := fun _ => pure true
  proxyable := fun _ => false
  tpName := fun _ => "operator.attrgetter".toList
  proxy := fun _ => ()

theorem updateFuncCellNonFunction_refuted : ¬ UpdateFuncCellNonFunction := by
  intro h
  have := h Unit Unit noCodeEnv () () () () () noCodeErr rfl rfl (by decide)
  have h2 : updateFuncCell noCodeEnv () () () () = .error noCodeErr () := by
    rw [updateFuncCellExact_proven]; rfl
  rw [h2] at this
  cases this

end PyLean.CoreLibs.EnumDC
