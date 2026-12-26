import PyLean.CoreLibs.EnumDC.DcEffTape
import PyLean.CoreLibs.EnumDC.DcEffSpec2
import PyLean.CoreLibs.EnumDC.DcEffSpec3

/-!
Wrong functions that the statements about Lib/dataclasses.py reject, at least three for each row, most of them ones that
an earlier statement let through. The uniqueness theorems show that nothing but the mirror satisfies a statement, so running
the two in the world of `DcEffTape.lean` is enough.
-/

namespace PyLean.CoreLibs.EnumDC.Eff.Tape

open PyLean PyLean.CoreLibs.Functools.Eff

/-- Outcome 0 of each operation is an ordinary value, 1 a `ValueError`, 2 an `AttributeError`, 3 a `TypeError`. -/
def t0 (tape : List Nat) (more : List (String × List String) := []) (heap : List HObj := []) : DS :=
  ⟨more ++ [("name", ["str:x", "!V", "!A", "!T"]), ("init", ["True", "!V", "!A", "!T"]),
    ("default", ["glob:MISSING", "!V", "!A", "!T"]), ("default_factory", ["glob:MISSING", "!V", "!A", "!T"]),
    ("_field_type", ["glob:_FIELD", "!V", "!A", "!T"]), ("kw_only", ["glob:MISSING", "!V", "!A", "!T"]),
    ("__name__", ["str:C", "!V", "!A", "!T"]), ("get", ["o2", "!V", "!A", "!T"]), ("set", ["ok", "!V", "!A", "!T"]),
    ("call", ["o3", "!V", "!A", "!T"]), ("truth", ["True", "!V", "False"]), ("eq", ["False", "!V"]), ("iter", ["o5", "!V"]),
    ("next", ["stop", "!V", "o3"]), ("hash", ["ok", "!V"]), ("drain", ["all", "one"]), ("deepcopy", ["int:7", "!V"]),
    ("repr", ["str:r", "!V"]), ("format", ["str:f", "!V"]), ("str", ["str:(x) -> None", "!V"]), ("add", ["str:q", "!V"]),
    ("import", ["o4", "!V", "!A", "!T"]), ("modules", ["o3", "!V"])], tape, [], heap⟩

section
variable {σ : Type}

theorem wrongField :
    -- `repr` and `compare` exchanged; `hash` dropped; no `ValueError`; `kw_only` false by default; a default that is `None`
    -- taken for no default
    ¬FieldIs (fun {_} W kw => fieldE W (kw.map fun p => (if p.1 = "repr" then "compare" else if p.1 = "compare" then "repr"
      else p.1, p.2))) ∧
    ¬FieldIs (fun {_} W kw => fieldE W (kw.filter fun p => p.1 != "hash")) ∧
    ¬FieldIs (fun {_} W kw => tryE (fieldE W kw) (fun _ => true) (fieldE W (kw.filter fun p => p.1 != "default"))) ∧
    ¬FieldIs (fun {_} W kw => fieldE W (kw ++ [("kw_only", W.bool false)])) ∧
    ¬FieldIs (fun {_} W kw => fieldE W (kw.filter fun p => p.2 ≠ W.none)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (field_unique h tape [("repr", L "False")] (t0 [])) (by decide +kernel)
  · exact absurd (field_unique h tape [("hash", L "True")] (t0 [])) (by decide +kernel)
  · exact absurd (field_unique h tape [("default", L "int:1"), ("default_factory", L "o2")] (t0 [])) (by decide +kernel)
  · exact absurd (field_unique h tape [] (t0 [])) (by decide +kernel)
  · exact absurd (field_unique h tape [("default", L "None")] (t0 [])) (by decide +kernel)

theorem wrongFieldInit :
    -- the frozen form never used; `slots` ignored; nothing stored in `globals`; an `InitVar` assigned; `None` for every error
    ¬FieldInitIs (fun {_} W f _ g n sl => fieldInitE W f (W.bool false) g n sl) ∧
    ¬FieldInitIs (fun {_} W f fr g n _ => fieldInitE W f fr g n (W.bool false)) ∧
    ¬FieldInitIs (fun {_} W f fr g n sl => fieldInitE { W with setitem := fun _ _ _ => pure () } f fr g n sl) ∧
    ¬FieldInitIs (fun {_} W f fr g n sl => do
      match ← initValueE W f g sl with
      | .val v => do
        let _ ← W.getattr f "_field_type"
        pure (some (← fieldAssignE W fr (← W.getattr f "name") v n))
      | _ => pure none) ∧
    ¬FieldInitIs (fun {_} W f fr g n sl => tryE (fieldInitE W f fr g n sl) (fun _ => true) (pure none)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (fieldInit_unique h tape (L "o0") (L "True") (L "n0") "self" (L "False") (t0 [] [] [.dict []]))
      (by decide +kernel)
  · exact absurd (fieldInit_unique h tape (L "o0") (L "False") (L "n0") "self" (L "True")
      (t0 [] [("init", ["False"]), ("default", ["int:3"])] [.dict []])) (by decide +kernel)
  · exact absurd (fieldInit_unique h tape (L "o0") (L "False") (L "n0") "self" (L "False")
      (t0 [] [("default_factory", ["o2"])] [.dict []])) (by decide +kernel)
  · exact absurd (fieldInit_unique h tape (L "o0") (L "False") (L "n0") "self" (L "False")
      (t0 [] [("_field_type", ["glob:_FIELD_INITVAR"])] [.dict []])) (by decide +kernel)
  · exact absurd (fieldInit_unique h tape (L "o0") (L "False") (L "n0") "self" (L "False") (t0 [1] [] [.dict []]))
      (by decide +kernel)

theorem wrongInitFn :
    -- `__post_init__` never called; no check of the order; the check after the body lines; the annotated names left out;
    -- keyword-only fields without the `*`; an error hidden
    ¬InitFnIs (fun {_} W fs std kw fr _ n b sl => initFnE W fs std kw fr false n b sl) ∧
    ¬InitFnIs (fun {_} W fs std kw fr p n b sl => do
      let ann ← foldE (initNameE W) fs []
      let locals ← W.make (.dict [("__dataclass_HAS_DEFAULT_FACTORY__", W.glob "_HAS_DEFAULT_FACTORY"),
        ("__dataclass_builtins_object__", W.glob "object")])
      let lines ← foldE (bodyLineE W fr locals n sl) fs []
      let post ← if p then do pure [← postInitE W fs n] else pure []
      addInitE W std kw n b ann locals (lines ++ post)) ∧
    ¬InitFnIs (fun {_} W fs std kw fr p n b sl => do
      let _ ← foldE (initNameE W) fs []
      initFnE W fs std kw fr p n b sl) ∧
    ¬InitFnIs (fun {_} W fs std kw fr p n b sl => initFnE W fs (std ++ kw) [] fr p n b sl) ∧
    ¬InitFnIs (fun {_} W fs std kw fr p n b sl => tryE (initFnE W fs std kw fr p n b sl) (fun _ => true) (pure ())) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (initFn_unique h tape [] [] [] (L "False") true "self" (L "o4") (L "False") (t0 [])) (by decide +kernel)
  · exact absurd (initFn_unique h tape [L "o0"] [L "o0"] [] (L "False") false "self" (L "o4") (L "False") (t0 []))
      (by decide +kernel)
  · exact absurd (initFn_unique h tape [L "o0"] [L "o0"] [] (L "False") false "self" (L "o4") (L "False") (t0 []))
      (by decide +kernel)
  · exact absurd (initFn_unique h tape [] [] [L "o0"] (L "False") false "self" (L "o4") (L "False") (t0 []))
      (by decide +kernel)
  · exact absurd (initFn_unique h tape [L "o0"] [L "o0"] [] (L "False") false "self" (L "o4") (L "False") (t0 [1]))
      (by decide +kernel)

theorem wrongInitPieces :
    -- the first default named, not the latest; a true `init` not asked for; the names of the two fields exchanged
    ¬CheckOrderIs (fun {_} W seen f => do
      let r ← checkOrderE W seen f
      pure (seen.or r)) ∧
    ¬CheckOrderIs (fun {_} W seen f => do if ← noDefaultE W f then pure seen else pure (some f)) ∧
    ¬CheckOrderIs (fun {_} W seen f => tryE (checkOrderE W seen f) (fun e => W.isType e) (raise (.typeError "non-default argument"))) ∧
    -- a parameter: the marker for every default; the name alone; `=None` for a factory
    ¬InitParamIs (fun {_} W f => do
      let _ ← initParamE W f
      pure "x=__dataclass_HAS_DEFAULT_FACTORY__") ∧
    ¬InitParamIs (fun {_} W f => fmtA W f "name") ∧
    ¬InitParamIs (fun {_} W f => do pure ((← initParamE W f) ++ "=None")) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (checkOrder_unique h tape (some (L "o1")) (L "o0") (t0 [] [("default", ["int:3"])])) (by decide +kernel)
  · exact absurd (checkOrder_unique h tape none (L "o0") (t0 [])) (by decide +kernel)
  · exact absurd (checkOrder_unique h tape (some (L "o1")) (L "o0") (t0 [])) (by decide +kernel)
  · exact absurd (initParam_unique h tape (L "o0") (t0 [])) (by decide +kernel)
  · exact absurd (initParam_unique h tape (L "o0") (t0 [] [("default", ["int:3"])])) (by decide +kernel)
  · exact absurd (initParam_unique h tape (L "o0") (t0 [])) (by decide +kernel)

theorem wrongGetType :
    -- always `None`; ASCII words only; the first name only; an error of `__module__` hidden; the class in place of its module
    ¬GetTypeIs (fun {_} W _ _ => pure W.none) ∧
    ¬GetTypeIs (fun {_} W a c => do
      match annotationPath (← lift (W.text a)) with
      | none => pure W.none
      | some path => do walkE W path (← W.modules (← W.getattr c "__module__"))) ∧
    ¬GetTypeIs (fun {_} W a c => do
      match pathE (← lift (W.text a)) with
      | none => pure W.none
      | some path => do walkE W (path.take 1) (← W.modules (← W.getattr c "__module__"))) ∧
    ¬GetTypeIs (fun {_} W a c => tryE (getTypeE W a c) (fun _ => true) (pure W.none)) ∧
    ¬GetTypeIs (fun {_} W a c => do
      match pathE (← lift (W.text a)) with
      | none => pure W.none
      | some path => walkE W path c) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (getType_unique h tape (L "str:x") (L "c2") (t0 [])) (by decide +kernel)
  · exact absurd (getType_unique h tape (L "str:é") (L "c2") (t0 [])) (by decide +kernel)
  · exact absurd (getType_unique h tape (L "str:x . y[int]") (L "c2") (t0 [])) (by decide +kernel)
  · exact absurd (getType_unique h tape (L "str:x") (L "c2") (t0 [2])) (by decide +kernel)
  · exact absurd (getType_unique h tape (L "str:x") (L "c2") (t0 [])) (by decide +kernel)

/-- A `Field` in the class, with this default. -/
def aField (d : String) : HObj :=
  .field [("name", L "None"), ("type", L "None"), ("default", L d), ("default_factory", L "glob:MISSING"),
    ("kw_only", L "glob:MISSING"), ("_field_type", L "None")]

theorem wrongGetField :
    -- a copy in place of the object of the class; the mutable default looked for first; the type stored at the end only; a
    -- mutable default let through; `kw_only` never filled in
    ¬GetFieldIs (fun {_} W c n a k => do
      let f ← getFieldE W c n a k
      fieldE W [("default", ← W.getattr f "default")]) ∧
    ¬GetFieldIs (fun {_} W c n a k => do
      let f ← pickFieldE W c n
      checkMutableE W f
      W.setattr f "name" n
      W.setattr f "type" a
      W.setattr f "_field_type" (W.glob "_FIELD")
      classifyE W f a c
      checkFactoryE W f
      checkKwOnlyE W f k
      pure f) ∧
    ¬GetFieldIs (fun {_} W c n a k => do
      let f ← pickFieldE W c n
      W.setattr f "name" n
      W.setattr f "_field_type" (W.glob "_FIELD")
      classifyE W f a c
      checkFactoryE W f
      checkKwOnlyE W f k
      checkMutableE W f
      W.setattr f "type" a
      pure f) ∧
    ¬GetFieldIs (fun {_} W c n a _ => getFieldE W c n a (W.glob "MISSING")) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (getField_unique h tape (L "c0") (L "str:x") (L "glob:int") (L "False")
      (t0 [] [("x", ["n0"]), ("modules", ["None"])] [aField "int:3"])) (by decide +kernel)
  · exact absurd (getField_unique h tape (L "c0") (L "str:x") (L "glob:int") (L "False")
      (t0 [] [("x", ["n0"]), ("modules", ["None"])] [aField "n1", .list []])) (by decide +kernel)
  · exact absurd (getField_unique h tape (L "c0") (L "str:x") (L "glob:int") (L "False")
      (t0 [] [("x", ["n0"]), ("modules", ["None"])] [aField "n1", .list []])) (by decide +kernel)
  · exact absurd (getField_unique h tape (L "c0") (L "str:x") (L "glob:int") (L "False")
      (t0 [] [("x", ["n0"]), ("modules", ["None"])] [aField "int:3"])) (by decide +kernel)

theorem wrongGetFieldPieces :
    -- any error of the read is `MISSING`; a slot descriptor kept as the default; `ClassVar` looked for without `typing`; an
    -- `InitVar` looked for after a `ClassVar` too
    ¬PickFieldIs (fun {_} W c n => tryE (pickFieldE W c n) (fun _ => true) (fieldE W [])) ∧
    ¬PickFieldIs (fun {_} W c n => do
      let d ← getOD W c n (W.glob "MISSING")
      if ← W.isinst d "Field" then pure d else do
        let _ ← W.isinst d "MemberDescriptorType"
        fieldE W [("default", d)]) ∧
    ¬ClassifyIs (fun {_} W f a c => classifyE { W with truth := fun _ => pure true } f a c) ∧
    ¬ClassifyIs (fun {_} W f a c => do
      classifyE W f a c
      if ← isInitvarE W a (← W.thisModule) then W.setattr f "_field_type" (W.glob "_FIELD_INITVAR") else pure ()) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (pickField_unique h tape (L "c0") (L "str:x") (t0 [] [("x", ["!V"])])) (by decide +kernel)
  · exact absurd (pickField_unique h tape (L "c0") (L "str:x")
      (t0 [] [("x", ["o2"]), ("__class__", ["glob:MemberDescriptorType"])])) (by decide +kernel)
  · exact absurd (classify_unique h tape (L "o0") (L "glob:int") (L "c0") (t0 [] [("truth", ["False"])])) (by decide +kernel)
  · exact absurd (classify_unique h tape (L "o0") (L "glob:InitVar") (L "c0")
      (t0 [] [("ClassVar", ["glob:InitVar"]), ("_field_type", ["glob:_FIELD_CLASSVAR"])])) (by decide +kernel)

theorem wrongAutoDoc :
    -- nothing stored; every exception of the signature caught; `ValueError` not caught; the name left out
    ¬AutoDocIs (fun {_} W c => do
      let sig ← tryE (signatureE W c) (fun e => W.isType e || W.isValue e) (pure (W.str ""))
      W.add (← W.getattr c "__name__") sig) ∧
    ¬AutoDocIs (fun {_} W c => autoDocE { W with isType := fun _ => true } c) ∧
    ¬AutoDocIs (fun {_} W c => autoDocE { W with isValue := fun _ => false } c) ∧
    ¬AutoDocIs (fun {_} W c => do
      let sig ← tryE (signatureE W c) (fun e => W.isType e || W.isValue e) (pure (W.str ""))
      let _ ← W.getattr c "__name__"
      W.setattr c "__doc__" sig
      pure sig) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (autoDoc_unique h tape (L "c0") (t0 [])) (by decide +kernel)
  · exact absurd (autoDoc_unique h tape (L "c0") (t0 [2])) (by decide +kernel)
  · exact absurd (autoDoc_unique h tape (L "c0") (t0 [1])) (by decide +kernel)
  · exact absurd (autoDoc_unique h tape (L "c0") (t0 [])) (by decide +kernel)

/-- `o0` is an instance with one field `o1`, called `x`; `n1` a list, `n2` a dict with a list in it. -/
def inst (more : List (String × List String) := []) : DS :=
  t0 [] (more ++ [("__dataclass_fields__", ["n0"]), ("x", ["n1"])])
    [.dict [(L "str:x", L "o1")], .list [L "int:3"], .dict [(L "str:a", L "n1")], .tuple [L "n1"]]

theorem wrongAsdictInner :
    -- nothing converted; everything deep-copied; the containers rebuilt but their items kept; the factory not given to the
    -- inner calls; the factory never used
    ¬InnerAre (fun {_} _ _ _ d o => if d = 0 then raise .modelFuel else pure o) (fun {_} W n f d o => astupleInnerE W n f d o) ∧
    ¬InnerAre (fun {_} W _ _ d o => if d = 0 then raise .modelFuel else W.call (W.glob "copy.deepcopy") [o] [])
      (fun {_} W n f d o => astupleInnerE W n f d o) ∧
    ¬InnerAre (fun {_} W n f d o => if d = 0 then raise .modelFuel else asdictStep W pure n o f)
      (fun {_} W n f d o => astupleInnerE W n f d o) ∧
    ¬InnerAre (fun {_} W n f d o => match d with
      | 0 => raise .modelFuel
      | d + 1 => asdictStep W (asdictInnerE W n (W.glob "dict") d) n o f) (fun {_} W n f d o => astupleInnerE W n f d o) ∧
    ¬InnerAre (fun {_} W n _ d o => asdictInnerE W n (W.glob "dict") d o) (fun {_} W n f d o => astupleInnerE W n f d o) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrFun (congrFun (inner_unique h tape 9 (L "glob:dict") 5).1 (L "n1")) (inst)) (by decide +kernel)
  · exact absurd (congrFun (congrFun (inner_unique h tape 9 (L "glob:dict") 5).1 (L "n1")) (inst)) (by decide +kernel)
  · exact absurd (congrFun (congrFun (inner_unique h tape 9 (L "glob:dict") 5).1 (L "n2")) (inst)) (by decide +kernel)
  · exact absurd (congrFun (congrFun (inner_unique h tape 9 (L "o3") 5).1 (L "n1"))
      (t0 [] [("__dataclass_fields__", ["n0"])] [.dict [], .list [L "o0"]])) (by decide +kernel)
  · exact absurd (congrFun (congrFun (inner_unique h tape 9 (L "o3") 5).1 (L "o0")) (inst)) (by decide +kernel)

theorem wrongAstupleInner :
    -- nothing converted; the items kept; the factory never used; the function `asdict` uses
    ¬InnerAre (fun {_} W n f d o => asdictInnerE W n f d o) (fun {_} _ _ _ d o => if d = 0 then raise .modelFuel else pure o) ∧
    ¬InnerAre (fun {_} W n f d o => asdictInnerE W n f d o)
      (fun {_} W n f d o => if d = 0 then raise .modelFuel else astupleStep W pure n o f) ∧
    ¬InnerAre (fun {_} W n f d o => asdictInnerE W n f d o) (fun {_} W n _ d o => astupleInnerE W n (W.glob "tuple") d o) ∧
    ¬InnerAre (fun {_} W n f d o => asdictInnerE W n f d o) (fun {_} W n f d o => asdictInnerE W n f d o) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrFun (congrFun (inner_unique h tape 9 (L "glob:tuple") 5).2 (L "n1")) (inst)) (by decide +kernel)
  · exact absurd (congrFun (congrFun (inner_unique h tape 9 (L "glob:tuple") 5).2 (L "n3")) (inst)) (by decide +kernel)
  · exact absurd (congrFun (congrFun (inner_unique h tape 9 (L "o3") 5).2 (L "o0")) (inst)) (by decide +kernel)
  · exact absurd (congrFun (congrFun (inner_unique h tape 9 (L "o3") 5).2 (L "o0")) (inst)) (by decide +kernel)

theorem wrongOuter :
    -- no check; the object asked in place of its type, which lets a dataclass itself through; another default factory
    ¬OuterAre (fun {_} W n d o f => asdictInnerE W n (f.getD (W.glob "dict")) d o) (fun {_} W n d o f => astupleE W n d o f) ∧
    ¬OuterAre (fun {_} W n d o f => do
      if ← hasE W o "__dataclass_fields__" then asdictInnerE W n (f.getD (W.glob "dict")) d o
      else raise (.typeError "asdict() should be called on dataclass instances")) (fun {_} W n d o f => astupleE W n d o f) ∧
    ¬OuterAre (fun {_} W n d o f => asdictE W n d o (some (f.getD (W.glob "list")))) (fun {_} W n d o f => astupleE W n d o f) ∧
    ¬OuterAre (fun {_} W n d o f => asdictE W n d o f) (fun {_} W n d o f => astupleInnerE W n (f.getD (W.glob "tuple")) d o) ∧
    ¬OuterAre (fun {_} W n d o f => asdictE W n d o f) (fun {_} W n d o f => astupleE W n d o (some (f.getD (W.glob "list")))) ∧
    ¬OuterAre (fun {_} W n d o f => asdictE W n d o f)
      (fun {_} W n d o f => guardE W "asdict" o (astupleInnerE W n (f.getD (W.glob "tuple")) d o)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (outer_unique h tape 9 5 (L "int:3") none (t0 [])).1 (by decide +kernel)
  · exact absurd (outer_unique h tape 9 5 (L "o0") none (inst)).1 (by decide +kernel)
  · exact absurd (outer_unique h tape 9 5 (L "o0") none (inst)).1 (by decide +kernel)
  · exact absurd (outer_unique h tape 9 5 (L "int:3") none (t0 [])).2 (by decide +kernel)
  · exact absurd (outer_unique h tape 9 5 (L "o0") none (inst)).2 (by decide +kernel)
  · exact absurd (outer_unique h tape 9 5 (L "int:3") none (t0 [])).2 (by decide +kernel)

theorem wrongReplaceField :
    -- one pass: a field without `init` passed over although it was given; an `InitVar` read from the instance; a `ClassVar` an error
    ¬ReplaceFieldIs (fun {_} W a c f => tryE (replaceFieldE W a c f) (fun e => W.isType e) (pure ())) ∧
    ¬ReplaceFieldIs (fun {_} W a c f => do
      let v ← W.getattrO a (← W.getattr f "name")
      W.setitem c (← W.getattr f "name") v) ∧
    ¬ReplaceFieldIs (fun {_} W a c f => do
      if (← W.getattr f "_field_type") = W.glob "_FIELD_CLASSVAR" then raise (.typeError "ClassVar")
      else replaceFieldE W a c f) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (replaceField_unique h tape (L "o0") (L "n0") (L "o1")
      (t0 [] [("init", ["False"])] [.dict [(L "str:x", L "int:3")]])) (by decide +kernel)
  · exact absurd (replaceField_unique h tape (L "o0") (L "n0") (L "o1") (t0 [] [] [.dict []])) (by decide +kernel)
  · exact absurd (replaceField_unique h tape (L "o0") (L "n0") (L "o1")
      (t0 [] [("_field_type", ["glob:_FIELD_CLASSVAR"])] [.dict []])) (by decide +kernel)

theorem wrongReplaceInner :
    -- `_replace`: the type in place of `self.__class__`; the changes alone; the instance itself
    ¬ReplaceInnerIs (fun {_} W n a c => do
      let _ ← replaceInnerE { W with callMap := fun _ _ => pure 0 } n a c
      W.callMap (← W.type a) c) ∧
    ¬ReplaceInnerIs (fun {_} W _ a c => do W.callMap (← W.getattr a "__class__") c) ∧
    ¬ReplaceInnerIs (fun {_} W n a c => do let _ ← replaceInnerE W n a c; pure a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (replaceInner_unique h tape 9 (L "o0") (L "n2") (inst [("__class__", ["c3"])])) (by decide +kernel)
  · exact absurd (replaceInner_unique h tape 9 (L "o0") (L "n2") (inst)) (by decide +kernel)
  · exact absurd (replaceInner_unique h tape 9 (L "o0") (L "n2") (inst)) (by decide +kernel)

theorem wrongReplace :
    -- `replace`: no check; the object itself in place of what the class gives; the text of `asdict`
    ¬ReplaceIs (fun {_} W n a c => do replaceInnerE W n a (← W.make (.copy c))) ∧
    ¬ReplaceIs (fun {_} W n a c => guardE W "replace" a (do let _ ← replaceInnerE W n a (← W.make (.copy c)); pure a)) ∧
    ¬ReplaceIs (fun {_} W n a c => guardE W "asdict" a (do replaceInnerE W n a (← W.make (.copy c)))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (replace_unique h tape 9 (L "int:3") (L "n2") (inst)) (by decide +kernel)
  · exact absurd (replace_unique h tape 9 (L "o0") (L "n2") (inst)) (by decide +kernel)
  · exact absurd (replace_unique h tape 9 (L "int:3") (L "n2") (inst)) (by decide +kernel)

end

end PyLean.CoreLibs.EnumDC.Eff.Tape
