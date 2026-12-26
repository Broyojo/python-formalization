import PyLean.TypeObj.ObjMethodProps
import PyLean.TypeObj.ObjProtoWrong

/-!
Wrong functions that the specifications of `TypeObj/ObjAttrProps.lean` and
`TypeObj/ObjMethodProps.lean` reject, at least three for each function. Many are the mirror run in
a changed world: the body with one step left out or replaced.
-/

namespace PyLean.TypeObj.ObjProto.Wrong

open PyLean PyLean.TypeObj PyLean.TypeObj.ObjProto

abbrev AW := AWorld (List Nat) Nat

/-- Objects 1 to 9 have type 101 to 109; 50 is an exact `str`, the name `n`, and 51 one of a
subclass. Every type has the generic `tp_getattro`, nothing in it, and no instance dict. The state
is the log of the calls. -/
def a0 : AW where
  toWorld := w0
  strText _ := "n"
  utf8 _ := .ok "n"
  excSetattr s x _ _ := (20 :: s, .ok x)
  getattro _ _ := .generic
  getattr _ _ := none
  typeGetattro s _ _ := (21 :: s, .ok (.obj 60))
  typeGetSup s _ _ := (22 :: s, .ok none)
  moduleGetattro s _ _ := (23 :: s, .ok (.obj 60))
  moduleGetSup s _ _ := (24 :: s, .ok none)
  ready s _ := (s, none)
  lookup s _ _ := (25 :: s, none)
  descrGet _ _ := none
  descrSet _ _ := false
  methodDescr _ _ := false
  inlineValues _ _ := false
  managedDict _ _ := false
  tryInline _ _ _ := none
  materialize s _ := (26 :: s, .ok (.obj 70))
  slotRead _ _ _ := none
  dictGet s _ _ := (27 :: s, .ok none)
  dictoffset _ _ := 0
  basicsize _ _ := 24
  itemsize _ _ := 8
  obSize _ _ := 0
  classmethodT := .obj 108
  staticmethodT := .obj 109
  wrapped _ _ := .obj 61

def attrBoom : Exn Nat := { cls := "MyAttributeError", msg := "boom", attrErr := true }

/-- The type has the descriptor `d`, whose `__get__` answers `r`; `data`: it has a `__set__`. -/
def aDescr (d : Nat) (data : Bool) (r : Except (Exn Nat) R) : AW :=
  { a0 with lookup := fun s _ _ => (25 :: s, some (.obj d)),
            descrGet := fun _ _ => some fun s _ _ t => ((match t with | .obj n => n | _ => 0) :: s, r),
            descrSet := fun _ _ => data }

/-- The instance has a dict, whose lookup answers `r`. -/
def withDict (w : AW) (r : Except (Exn Nat) (Option R)) : AW :=
  { w with managedDict := fun _ _ => true, slotRead := fun _ _ _ => some (.obj 70),
           dictGet := fun s _ _ => (27 :: s, r) }

section
variable {σ α : Type}

/-! ## `_PyObject_GenericGetAttrWithDict` -/

/-- The instance is asked before a data descriptor. -/
def genDictFirst (w : AWorld σ α) (s : σ) (o n : Ref α) (d : Option (Ref α)) (sup : Bool) :
    Res σ α (Option (Ref α)) :=
  genericGetAttrWithDict { w with descrSet := fun _ _ => false } s o n d sup

/-- Every exception is dropped with `suppress`. -/
def genSwallow (w : AWorld σ α) (s : σ) (o n : Ref α) (d : Option (Ref α)) (sup : Bool) :
    Res σ α (Option (Ref α)) :=
  match genericGetAttrWithDict w s o n d sup with
  | (s, .error x) => if sup then (s, .ok none) else (s, .error x)
  | r => r

/-- An `AttributeError` of a descriptor is passed on with `suppress` too. -/
def genNoSuppress (w : AWorld σ α) (s : σ) (o n : Ref α) (d : Option (Ref α)) (sup : Bool) :
    Res σ α (Option (Ref α)) :=
  match genericGetAttrWithDict w s o n d false with
  | (s, .error x) => if sup && x.name.isSome then (s, .ok none) else (s, .error x)
  | r => r

/-- The caller's dict is not used. -/
def genOwnDict (w : AWorld σ α) (s : σ) (o n : Ref α) (_ : Option (Ref α)) (sup : Bool) :
    Res σ α (Option (Ref α)) := genericGetAttrWithDict w s o n none sup

/-- The type of the name is not checked. -/
def genAnyName (w : AWorld σ α) (s : σ) (o n : Ref α) (d : Option (Ref α)) (sup : Bool) :
    Res σ α (Option (Ref α)) :=
  genericGetAttrWithDict { w with isStr := fun _ => true } s o n d sup

/-! ## `PyObject_GetAttr` -/

/-- `None` for a missing attribute. -/
def getNone (w : AWorld σ α) (s : σ) (v n : Ref α) : Res σ α (Option (Ref α)) :=
  match pyObjectGetAttr w s v n with
  | (s, .error x) => if x.attrErr then (s, .ok (some .none)) else (s, .error x)
  | r => r

/-- `name` and `obj` are not set. -/
def getNoContext (w : AWorld σ α) (s : σ) (v n : Ref α) : Res σ α (Option (Ref α)) :=
  match callGetattro w s v n (w.getattro s (w.typeOf s v)) with
  | some r => r
  | none => pyObjectGetAttr w s v n

/-- The generic lookup, whatever `tp_getattro` is. -/
def getGeneric (w : AWorld σ α) (s : σ) (v n : Ref α) : Res σ α (Option (Ref α)) :=
  pyObjectGetAttr { w with getattro := fun _ _ => .generic } s v n

/-- `tp_getattr` is not used. -/
def getNoGetattr (w : AWorld σ α) (s : σ) (v n : Ref α) : Res σ α (Option (Ref α)) :=
  pyObjectGetAttr { w with getattr := fun _ _ => none } s v n

/-! ## `PyObject_GetOptionalAttr` -/

/-- A missing attribute raises. -/
def optRaises (w : AWorld σ α) (s : σ) (v n : Ref α) : Res σ α (Option (Ref α)) :=
  pyObjectGetAttr w s v n

/-- Every exception gives 0. -/
def optSwallow (w : AWorld σ α) (s : σ) (v n : Ref α) : Res σ α (Option (Ref α)) :=
  match pyObjectGetOptionalAttr w s v n with
  | (s, .error _) => (s, .ok none)
  | r => r

/-- Only the exact class `AttributeError` gives 0. -/
def optExact (w : AWorld σ α) (s : σ) (v n : Ref α) : Res σ α (Option (Ref α)) :=
  match w.getattro s (w.typeOf s v) with
  | .other f =>
    match f s v n with
    | (s, .error x) => if x.cls = "AttributeError" then (s, .ok none) else (s, .error x)
    | (s, .ok r) => (s, .ok (some r))
  | _ => pyObjectGetOptionalAttr w s v n

/-! ## `_PyObject_GetDictPtr` -/

/-- The dict of inline values is not made. -/
def ptrNoMake (w : AWorld σ α) (s : σ) (o : Ref α) : σ × Option DictSlot :=
  getDictPtr { w with inlineValues := fun _ _ => false } s o
/-- Failing to make the dict is not noticed. -/
def ptrNoFail (w : AWorld σ α) (s : σ) (o : Ref α) : σ × Option DictSlot :=
  match getDictPtr w s o with
  | (s, none) => (s, some .managed)
  | r => r
/-- `tp_dictoffset` is taken as it is, a negative one too. -/
def ptrRaw (w : AWorld σ α) (s : σ) (o : Ref α) : σ × Option DictSlot :=
  if w.managedDict s (w.typeOf s o) then getDictPtr w s o
  else (s, if w.dictoffset s (w.typeOf s o) = 0 then none else some (.at (w.dictoffset s (w.typeOf s o))))
/-- A negative size is not made positive. -/
def ptrSigned (w : AWorld σ α) (s : σ) (o : Ref α) : σ × Option DictSlot :=
  getDictPtr { w with obSize := fun s o => max 0 (w.obSize s o) } s o

/-! ## `_PyObject_GetMethod`, `_PyObject_GetMethodStackRef` -/

/-- A data descriptor is returned uncalled, with 1. -/
def methUnbound (w : AWorld σ α) (s : σ) (o n : Ref α) : σ × GM α :=
  getMethod { w with methodDescr := fun _ _ => true } s o n
/-- The instance does not shadow a method. -/
def methNoShadow (w : AWorld σ α) (s : σ) (o n : Ref α) : σ × GM α :=
  getMethod { w with managedDict := fun _ _ => false } s o n
/-- `None` for a missing name. -/
def methNone (w : AWorld σ α) (s : σ) (o n : Ref α) : σ × GM α :=
  match getMethod w s o n with
  | (s, { code := 0, method := none, exc := some _ }) => (s, { code := 0, method := some .none })
  | r => r
/-- 0 for a method descriptor too. -/
def methZero (w : AWorld σ α) (s : σ) (o n : Ref α) : σ × GM α :=
  match getMethod w s o n with
  | (s, r) => (s, { r with code := 0 })

section
variable [DecidableEq α]

/-- The return value of the twin: 0 for an error. -/
def srZero (w : AWorld σ α) (s : σ) (o n : Ref α) : σ × GMS α :=
  match getMethodStackRef w s o n with
  | (s, r) => (s, { r with code := max 0 r.code })
/-- `*self` stays when the result is 0. -/
def srKeepsSelf (w : AWorld σ α) (s : σ) (o n : Ref α) : σ × GMS α :=
  match getMethodStackRef w s o n with
  | (s, r) => (s, { r with self := some (r.self.getD o) })
/-- No shortcut for `classmethod`: its `__get__` runs, as in the twin. -/
def srNoShortcut (w : AWorld σ α) (s : σ) (o n : Ref α) : σ × GMS α :=
  getMethodStackRef { w with classmethodT := .none, staticmethodT := .none } s o n
/-- The wrapped callable of a `classmethod` gets the object. -/
def srClassSelf (w : AWorld σ α) (s : σ) (o n : Ref α) : σ × GMS α :=
  match getMethodStackRef w s o n with
  | (s, r) => (s, { r with self := r.self.map fun _ => o })

end
end

/-! ## Refutations -/

/-- Runs one comparison: a wrong function and the mirror on the same arguments. -/
macro "differs" : tactic => `(tactic| (intro this; revert this; decide +kernel))

theorem not_genDictFirst : ¬ GenericGetAttrSpec genDictFirst := fun h => absurd
  (genericGetAttr_unique h (withDict (aDescr 5 true (.ok (.obj 60))) (.ok (some (.obj 62)))) [] (.obj 1) (.obj 50) none false)
  (by differs)
theorem not_genSwallow : ¬ GenericGetAttrSpec genSwallow := fun h => absurd
  (genericGetAttr_unique h (aDescr 5 false (.error boom)) [] (.obj 1) (.obj 50) none true) (by differs)
theorem not_genNoSuppress : ¬ GenericGetAttrSpec genNoSuppress := fun h => absurd
  (genericGetAttr_unique h (aDescr 5 false (.error attrBoom)) [] (.obj 1) (.obj 50) none true) (by differs)
theorem not_genOwnDict : ¬ GenericGetAttrSpec genOwnDict := fun h => absurd
  (genericGetAttr_unique h a0 [] (.obj 1) (.obj 50) (some (.obj 70)) true) (by differs)
theorem not_genAnyName : ¬ GenericGetAttrSpec genAnyName := fun h => absurd
  (genericGetAttr_unique h a0 [] (.obj 1) (.obj 2) none true) (by differs)

theorem not_getNone : ¬ GetAttrSpec getNone := fun h => absurd
  (getAttr_unique h a0 [] (.obj 1) (.obj 50)) (by differs)
theorem not_getNoContext : ¬ GetAttrSpec getNoContext := fun h => absurd
  (getAttr_unique h (aDescr 5 false (.error attrBoom)) [] (.obj 1) (.obj 50)) (by differs)
theorem not_getGeneric : ¬ GetAttrSpec getGeneric := fun h => absurd
  (getAttr_unique h { a0 with getattro := fun _ _ => .type } [] (.obj 1) (.obj 50)) (by differs)
theorem not_getNoGetattr : ¬ GetAttrSpec getNoGetattr := fun h => absurd
  (getAttr_unique h { a0 with getattro := fun _ _ => .null, getattr := fun _ _ => some fun s _ _ => (30 :: s, .ok (.obj 60)) }
    [] (.obj 1) (.obj 50)) (by differs)

theorem not_optRaises : ¬ GetOptionalAttrSpec optRaises := fun h => absurd
  (getOptionalAttr_unique h a0 [] (.obj 1) (.obj 50)) (by differs)
theorem not_optSwallow : ¬ GetOptionalAttrSpec optSwallow := fun h => absurd
  (getOptionalAttr_unique h (aDescr 5 false (.error boom)) [] (.obj 1) (.obj 50)) (by differs)
theorem not_optExact : ¬ GetOptionalAttrSpec optExact := fun h => absurd
  (getOptionalAttr_unique h { a0 with getattro := fun _ _ => .other fun s _ _ => (31 :: s, .error attrBoom) }
    [] (.obj 1) (.obj 50)) (by differs)

/-- Inline values and an empty managed slot; making the dict ends with `r`. -/
def aInline (r : Except (Exn Nat) R) : AW :=
  { a0 with managedDict := fun _ _ => true, inlineValues := fun _ _ => true,
            materialize := fun s _ => (26 :: s, r) }

theorem not_ptrNoMake : ¬ GetDictPtrSpec ptrNoMake := fun h => absurd
  (getDictPtr_unique h (aInline (.ok (.obj 70))) [] (.obj 1)) (by differs)
theorem not_ptrNoFail : ¬ GetDictPtrSpec ptrNoFail := fun h => absurd
  (getDictPtr_unique h (aInline (.error boom)) [] (.obj 1)) (by differs)
theorem not_ptrRaw : ¬ GetDictPtrSpec ptrRaw := fun h => absurd
  (getDictPtr_unique h { a0 with dictoffset := fun _ _ => -8 } [] (.obj 1)) (by differs)
theorem not_ptrSigned : ¬ GetDictPtrSpec ptrSigned := fun h => absurd
  (getDictPtr_unique h { a0 with dictoffset := fun _ _ => -8, obSize := fun _ _ => -3 } [] (.obj 1)) (by differs)

theorem not_methUnbound : ¬ GetMethodSpec methUnbound := fun h => absurd
  (getMethod_unique h (aDescr 5 true (.ok (.obj 60))) [] (.obj 1) (.obj 50)) (by differs)
theorem not_methNoShadow : ¬ GetMethodSpec methNoShadow := fun h => absurd
  (getMethod_unique h { withDict (aDescr 5 false (.ok (.obj 60))) (.ok (some (.obj 62))) with methodDescr := fun _ _ => true }
    [] (.obj 1) (.obj 50)) (by differs)
theorem not_methNone : ¬ GetMethodSpec methNone := fun h => absurd
  (getMethod_unique h a0 [] (.obj 1) (.obj 50)) (by differs)
theorem not_methZero : ¬ GetMethodSpec methZero := fun h => absurd
  (getMethod_unique h { aDescr 5 false (.ok (.obj 60)) with methodDescr := fun _ _ => true }
    [] (.obj 1) (.obj 50)) (by differs)

theorem not_srZero : ¬ GetMethodStackRefSpec srZero := fun h => absurd
  (getMethodStackRef_unique h a0 [] (.obj 1) (.obj 50)) (by differs)
theorem not_srKeepsSelf : ¬ GetMethodStackRefSpec srKeepsSelf := fun h => absurd
  (getMethodStackRef_unique h (aDescr 5 false (.ok (.obj 60))) [] (.obj 1) (.obj 50)) (by differs)
theorem not_srNoShortcut : ¬ GetMethodStackRefSpec srNoShortcut := fun h => absurd
  (getMethodStackRef_unique h (aDescr 8 false (.ok (.obj 60))) [] (.obj 1) (.obj 50)) (by differs)
theorem not_srClassSelf : ¬ GetMethodStackRefSpec srClassSelf := fun h => absurd
  (getMethodStackRef_unique h (aDescr 8 false (.ok (.obj 60))) [] (.obj 1) (.obj 50)) (by differs)

end PyLean.TypeObj.ObjProto.Wrong
