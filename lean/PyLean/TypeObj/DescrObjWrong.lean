import PyLean.TypeObj.DescrObjProps

/-!
Wrong functions that the specifications of `TypeObj/DescrObjProps.lean` reject, at least three for
each function of `Objects/descrobject.c` they cover, each refuted on a concrete object. Several are
the mirror run in a changed world: the body with one step left out or replaced.
-/

namespace PyLean.TypeObj.DescrObj.Wrong

open PyLean PyLean.TypeObj PyLean.TypeObj.ObjProto PyLean.TypeObj.DescrObj

abbrev W := DWorld (List Nat) Nat
abbrev R := Ref Nat

def boom : Exn Nat := { cls := "ValueError", msg := "boom" }

/-- Object `n < 100` has type `100 + n`; type 102 is a subtype of 101. 30 and 31 are descriptors of
type 101 (31 takes its defining class), 32 one whose name is not a `str`; 40 to 42 are
method-wrappers, 43 is an instance of another type that looks like one; 20 to 23 are properties.
The state is the log of the calls. -/
def w0 : W where
  signals s := (s, none)
  stack _ := none
  typeOf _ v := match v with
    | .obj 40 | .obj 41 | .obj 42 => .obj 140
    | .obj 20 => .obj 120
    | .obj n => .obj (100 + n) | v => v
  tpName _ _ := "T"
  typeT _ _ := "m.T"
  addr v := match v with | .obj n => 16 * n | _ => 0
  isStr v := v = .obj 50 || v = .obj 51
  isStrExact v := v = .obj 50
  isSubtype _ a b := a = b || (a = .obj 102 && b = .obj 101) || (a = .obj 121 && b = .obj 120)
  tpRepr _ v := if v = .obj 150 then some fun s _ => (50 :: s, .ok (.obj 50))
    else if v = .obj 151 then some fun s _ => (51 :: s, .error boom) else none
  tpStr _ _ := none
  tpRichcompare _ _ := none
  nbBool _ _ := none
  mpLength _ _ := none
  sqLength _ _ := none
  file := "object.c"
  strText _ := "n"
  strRepr t := "'" ++ t ++ "'"
  isType _ v := v = .obj 101
  wrapperT := .obj 140
  propertyT := .obj 120
  descr v := match v with
    | .obj 31 => ⟨.obj 101, some (.obj 50), ⟨"m", 0x282, 7⟩⟩
    | .obj 32 => ⟨.obj 101, some (.obj 9), ⟨"m", 4, 7⟩⟩
    | _ => ⟨.obj 101, some (.obj 50), ⟨"m", 4, 7⟩⟩
  wrapper v := match v with
    | .obj 40 | .obj 43 => ⟨.obj 30, .obj 1⟩
    | .obj 41 => ⟨.obj 31, .obj 1⟩
    | _ => ⟨.obj 30, .obj 2⟩
  prop s v := match v with
    | .obj 20 => { get := some (.obj 60), set := some (.obj 61), doc := some (.obj 50),
                   name := if s = [] then some (.obj 50) else some (.obj 51), getterDoc := true }
    | .obj 21 => { name := some (.obj 50) }
    | .obj 22 => { name := some (.obj 51), doc := some (.obj 50) }
    | _ => {}
  setPropName s _ n := (if n = some (.obj 51) then 91 else 90) :: s
  call s _ a := (a.length :: s, .ok (.obj 20))
  optName s _ := (8 :: s, .error boom)
  lookupGetattr s := (3 :: s, .ok (some (.obj 70)))
  qualName _ _ := .ok (.str "Q")
  oom _ := none
  pyClass _ _ := .obj 101
  pyHash s _ := (9 :: s, .ok 5)

section
variable {σ α : Type}

/-! ## `descr_check` -/

section
variable [DecidableEq α]

/-- Every object is refused. -/
def checkRefusesAll (w : DWorld σ α) (s : σ) (self obj : Ref α) : Res σ α Unit :=
  descrCheck { w with typeOf := fun s v => if v = obj then .none else w.typeOf s v,
                      isSubtype := fun _ _ _ => false } s self obj

/-- Every object is accepted. -/
def checkAcceptsAll (_ : DWorld σ α) (s : σ) (_ _ : Ref α) : Res σ α Unit := (s, .ok ())

/-- Only the exact type is accepted. -/
def checkExact (w : DWorld σ α) (s : σ) (self obj : Ref α) : Res σ α Unit :=
  descrCheck { w with isSubtype := fun _ _ _ => false } s self obj

/-- `obj.__class__` is asked instead of the real type. -/
def checkClassAttr (w : DWorld σ α) (s : σ) (self obj : Ref α) : Res σ α Unit :=
  descrCheck { w with typeOf := w.pyClass } s self obj

/-- A name that is not a `str` is shown like one. -/
def checkAnyName (w : DWorld σ α) (s : σ) (self obj : Ref α) : Res σ α Unit :=
  descrCheck { w with isStr := fun _ => true } s self obj

/-! ## `method_get`, `wrapperdescr_get` -/

/-- An object is always refused. -/
def getRefuses (w : DWorld σ α) (s : σ) (self : Ref α) (obj _t : Option (Ref α)) : Res σ α (Got α) :=
  match obj with
  | .none => (s, .ok (.ref self))
  | some o =>
    match checkRefusesAll w s self o with
    | (s, .error x) => (s, .error x)
    | (s, .ok ()) => (s, .ok (.ref o))

/-- The descriptor itself, always. -/
def getSelf (_ : DWorld σ α) (s : σ) (self : Ref α) (_ _ : Option (Ref α)) : Res σ α (Got α) :=
  (s, .ok (.ref self))

/-- The object is not checked. -/
def methodUnchecked (w : DWorld σ α) (s : σ) (self : Ref α) (obj t : Option (Ref α)) : Res σ α (Got α) :=
  methodGet { w with isSubtype := fun _ _ _ => true } s self obj t

/-- `type` is not checked. -/
def methodAnyType (w : DWorld σ α) (s : σ) (self : Ref α) (obj t : Option (Ref α)) : Res σ α (Got α) :=
  methodGet { w with isType := fun _ _ => true } s self obj t

/-- `type` has to be given. -/
def methodNeedsType (w : DWorld σ α) (s : σ) (self : Ref α) (obj t : Option (Ref α)) : Res σ α (Got α) :=
  methodGet { w with isType := fun s t => t ≠ .none && w.isType s t } s self obj (some (t.getD .none))

/-- The new method holds `type`, not `d_type`. -/
def methodHoldsType (w : DWorld σ α) (s : σ) (self : Ref α) (obj t : Option (Ref α)) : Res σ α (Got α) :=
  match methodGet w s self obj t with
  | (s, .ok (.builtin ml o m (some _))) => (s, .ok (.builtin ml o m t))
  | r => r

/-- The new method never holds a class. -/
def methodNoClass (w : DWorld σ α) (s : σ) (self : Ref α) (obj t : Option (Ref α)) : Res σ α (Got α) :=
  match methodGet w s self obj t with
  | (s, .ok (.builtin ml o m _)) => (s, .ok (.builtin ml o m .none))
  | r => r

/-- The object is not checked. -/
def wrapperUnchecked (w : DWorld σ α) (s : σ) (self : Ref α) (obj t : Option (Ref α)) : Res σ α (Got α) :=
  wrapperdescrGet { w with isSubtype := fun _ _ _ => true } s self obj t

/-- The new wrapper is bound to the type. -/
def wrapperOnType (w : DWorld σ α) (s : σ) (self : Ref α) (obj t : Option (Ref α)) : Res σ α (Got α) :=
  match wrapperdescrGet w s self obj t with
  | (s, .ok (.wrapper d o)) => (s, .ok (.wrapper d (t.getD o)))
  | r => r

end

/-! ## The two `__reduce__` -/

/-- A lookup of `getattr` that finds nothing or raises is not noticed: a fixed object is used. -/
def reduceFixed (f : Ref α) (w : DWorld σ α) (s : σ) (self : Ref α) : Res σ α (GetattrCall α) :=
  descrReduce { w with lookupGetattr := fun s => (s, .ok (some f)) } s self

/-- Every failure of the lookup is `AttributeError('getattr')`. -/
def missing (w : DWorld σ α) : DWorld σ α :=
  { w with lookupGetattr := fun s => match w.lookupGetattr s with
      | (s, .error _) => (s, .ok .none)
      | r => r }

/-- A missing `getattr` is a `KeyError`. -/
def keyErr (r : Res σ α (GetattrCall α)) : Res σ α (GetattrCall α) :=
  match r with
  | (s, .error x) => (s, .error (if x.cls = "AttributeError" then { cls := "KeyError", msg := "'getattr'" } else x))
  | r => r

/-- The descriptor in the place of the object. -/
def onSelf (self : Ref α) (r : Res σ α (GetattrCall α)) : Res σ α (GetattrCall α) :=
  match r with
  | (s, .ok c) => (s, .ok { c with obj := self })
  | r => r

/-! ## `wrapper_richcompare`, `wrapper_hash` -/

section
variable [DecidableEq α]

/-- An ordering, or another type, is `False`. -/
def cmpFalse (w : DWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  match wrapperRichcompare w s a b op with
  | (s, .ok .notImpl) => (s, .ok (.bool false))
  | r => r

/-- The type of the right side is not checked. -/
def cmpRightUnchecked (w : DWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  wrapperRichcompare { w with typeOf := fun s v => if v = b then w.wrapperT else w.typeOf s v } s a b op

/-- Only the wrapped objects are compared. -/
def cmpSelfOnly (w : DWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  wrapperRichcompare { w with wrapper := fun v => { w.wrapper v with descr := .none } } s a b op

/-- Only the descriptors are compared. -/
def cmpDescrOnly (w : DWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  wrapperRichcompare { w with wrapper := fun v => { w.wrapper v with self := .none } } s a b op

/-- `!=` answers like `==`. -/
def cmpNeEq (w : DWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  wrapperRichcompare w s a b (if op = .ne then .eq else op)

end

def hashConst (_ : DWorld σ α) (s : σ) (_ : Ref α) : Res σ α Int := (s, .ok 0)

/-- The hash of the wrapped object alone. -/
def hashSelfOnly (w : DWorld σ α) (s : σ) (self : Ref α) : Res σ α Int :=
  (s, .ok (hashPointer (w.addr (w.wrapper self).self)).toInt)

/-- The wrapped object's own `__hash__` is called. -/
def hashCalls (w : DWorld σ α) (s : σ) (self : Ref α) : Res σ α Int :=
  w.pyHash s (w.wrapper self).self

/-- -1 is returned as it is. -/
def hashMinusOne (w : DWorld σ α) (s : σ) (self : Ref α) : Res σ α Int :=
  (s, .ok (hashPointer (w.addr (w.wrapper self).self) ^^^ hashPointer (w.addr (w.wrapper self).descr)).toInt)

/-! ## `property_descr_get` -/

section
variable [DecidableEq α]

/-- `None` is an object like any other. -/
def pgetNone (w : DWorld σ α) (s : σ) (self : Ref α) (obj t : Option (Ref α)) : Res σ α (Ref α) :=
  match obj, (w.prop s self).get with
  | some .none, some g => w.call s g [.none]
  | _, _ => propertyDescrGet w s self obj t

/-- With no getter it is the property itself. -/
def pgetSelf (w : DWorld σ α) (s : σ) (self : Ref α) (obj t : Option (Ref α)) : Res σ α (Ref α) :=
  match (w.prop s self).get with
  | .none => (s, .ok self)
  | some _ => propertyDescrGet w s self obj t

/-- The name is never shown. -/
def pgetNoName (w : DWorld σ α) (s : σ) (self : Ref α) (obj t : Option (Ref α)) : Res σ α (Ref α) :=
  propertyDescrGet { w with prop := fun s v => { w.prop s v with name := .none } } s self obj t

/-- An exception of the `repr` of the name gives the text without a name. -/
def pgetSwallow (w : DWorld σ α) (s : σ) (self : Ref α) (obj t : Option (Ref α)) : Res σ α (Ref α) :=
  match propertyDescrGet w s self obj t, (w.prop s self).get with
  | (s, .error _), .none => pgetNoName w s self obj t
  | r, _ => r

/-- An exception of the getter becomes an `AttributeError`. -/
def pgetTranslates (w : DWorld σ α) (s : σ) (self : Ref α) (obj t : Option (Ref α)) : Res σ α (Ref α) :=
  match propertyDescrGet w s self obj t with
  | (s, .error x) => (s, .error { x with cls := "AttributeError" })
  | r => r

/-! ## `property_copy` -/

/-- The old property, whatever is given. -/
def copyOld (_ : DWorld σ α) (s : σ) (old : Ref α) (_ _ _ : Option (Ref α)) : Res σ α (Ref α) :=
  (s, .ok old)

/-- An argument that is `None` clears the accessor. -/
def copyNoneClears (w : DWorld σ α) (s : σ) (old : Ref α) (get set del : Option (Ref α)) : Res σ α (Ref α) :=
  propertyCopy { w with prop := fun s v => let p := w.prop s v
                                           { p with get := if get = some .none then .none else p.get } } s old get set del

/-- The copy is always an exact `property`. -/
def copyExact (w : DWorld σ α) (s : σ) (old : Ref α) (get set del : Option (Ref α)) : Res σ α (Ref α) :=
  propertyCopy { w with call := fun s _ a => w.call s w.propertyT a } s old get set del

/-- The old docstring is always passed on. -/
def copyKeepsDoc (w : DWorld σ α) (s : σ) (old : Ref α) (get set del : Option (Ref α)) : Res σ α (Ref α) :=
  propertyCopy { w with prop := fun s v => { w.prop s v with getterDoc := false } } s old get set del

/-- The name is read before the call. -/
def copyEarlyName (w : DWorld σ α) (s : σ) (old : Ref α) (get set del : Option (Ref α)) : Res σ α (Ref α) :=
  let n := (w.prop s old).name
  propertyCopy { w with setPropName := fun s v _ => w.setPropName s v n } s old get set del

/-- The name is not copied. -/
def copyNoName (w : DWorld σ α) (s : σ) (old : Ref α) (get set del : Option (Ref α)) : Res σ α (Ref α) :=
  propertyCopy { w with setPropName := fun s _ _ => s } s old get set del

/-- The name is stored on a result that is not a property too. -/
def copyNamesAll (w : DWorld σ α) (s : σ) (old : Ref α) (get set del : Option (Ref α)) : Res σ α (Ref α) :=
  propertyCopy { w with isSubtype := fun _ _ _ => true } s old get set del

end
end

/-! ## Refutations -/

theorem not_checkRefusesAll : ¬ DescrCheckSpec @checkRefusesAll := fun h => by
  have := descrCheck_unique h w0 [] (.obj 30) (.obj 1); revert this; decide +kernel
theorem not_checkAcceptsAll : ¬ DescrCheckSpec (fun _ _ _ => checkAcceptsAll) := fun h => by
  have := descrCheck_unique h w0 [] (.obj 30) (.obj 3); revert this; decide +kernel
theorem not_checkExact : ¬ DescrCheckSpec @checkExact := fun h => by
  have := descrCheck_unique h w0 [] (.obj 30) (.obj 2); revert this; decide +kernel
theorem not_checkClassAttr : ¬ DescrCheckSpec @checkClassAttr := fun h => by
  have := descrCheck_unique h w0 [] (.obj 30) (.obj 3); revert this; decide +kernel
theorem not_checkAnyName : ¬ DescrCheckSpec @checkAnyName := fun h => by
  have := descrCheck_unique h w0 [] (.obj 32) (.obj 3); revert this; decide +kernel

theorem not_getRefuses : ¬ MethodGetSpec @getRefuses := fun h => by
  have := methodGet_unique h w0 [] (.obj 30) (some (.obj 1)) none; revert this; decide +kernel
theorem not_getSelf : ¬ MethodGetSpec (fun _ _ _ => getSelf) := fun h => by
  have := methodGet_unique h w0 [] (.obj 30) (some (.obj 1)) none; revert this; decide +kernel
theorem not_methodUnchecked : ¬ MethodGetSpec @methodUnchecked := fun h => by
  have := methodGet_unique h w0 [] (.obj 30) (some (.obj 3)) none; revert this; decide +kernel
theorem not_methodAnyType : ¬ MethodGetSpec @methodAnyType := fun h => by
  have := methodGet_unique h w0 [] (.obj 31) (some (.obj 1)) (some (.obj 3)); revert this; decide +kernel
theorem not_methodNeedsType : ¬ MethodGetSpec @methodNeedsType := fun h => by
  have := methodGet_unique h w0 [] (.obj 31) (some (.obj 1)) none; revert this; decide +kernel
theorem not_methodHoldsType : ¬ MethodGetSpec @methodHoldsType := fun h => by
  have := methodGet_unique h w0 [] (.obj 31) (some (.obj 1)) none; revert this; decide +kernel
theorem not_methodNoClass : ¬ MethodGetSpec @methodNoClass := fun h => by
  have := methodGet_unique h w0 [] (.obj 31) (some (.obj 1)) none; revert this; decide +kernel

theorem not_getRefuses' : ¬ WrapperdescrGetSpec @getRefuses := fun h => by
  have := wrapperdescrGet_unique h w0 [] (.obj 30) (some (.obj 1)) none; revert this; decide +kernel
theorem not_getSelf' : ¬ WrapperdescrGetSpec (fun _ _ _ => getSelf) := fun h => by
  have := wrapperdescrGet_unique h w0 [] (.obj 30) (some (.obj 1)) none; revert this; decide +kernel
theorem not_wrapperUnchecked : ¬ WrapperdescrGetSpec @wrapperUnchecked := fun h => by
  have := wrapperdescrGet_unique h w0 [] (.obj 30) (some (.obj 3)) none; revert this; decide +kernel
theorem not_wrapperOnType : ¬ WrapperdescrGetSpec @wrapperOnType := fun h => by
  have := wrapperdescrGet_unique h w0 [] (.obj 30) (some (.obj 1)) (some (.obj 101)); revert this; decide +kernel

def wLook (r : Except (Exn Nat) (Option R)) : W := { w0 with lookupGetattr := fun s => (3 :: s, r) }

/-- A candidate that always answers with the real `getattr` (here the object `none`). -/
theorem not_reduceFixed : ¬ DescrReduceSpec (fun _ _ => reduceFixed .none) := fun h => by
  have := descrReduce_unique h (wLook (.ok none)) [] (.obj 30); revert this; decide +kernel
theorem not_reduceMissing : ¬ DescrReduceSpec (fun _ _ w s self => descrReduce (missing w) s self) := fun h => by
  have := descrReduce_unique h (wLook (.error boom)) [] (.obj 30); revert this; decide +kernel
theorem not_reduceKeyErr : ¬ DescrReduceSpec (fun _ _ w s self => keyErr (descrReduce w s self)) := fun h => by
  have := descrReduce_unique h (wLook (.ok none)) [] (.obj 30); revert this; decide +kernel
theorem not_reduceOnSelf : ¬ DescrReduceSpec (fun _ _ w s self => onSelf self (descrReduce w s self)) := fun h => by
  have := descrReduce_unique h w0 [] (.obj 30); revert this; decide +kernel

theorem not_wreduceMissing : ¬ WrapperReduceSpec (fun _ _ w s self => wrapperReduce (missing w) s self) := fun h => by
  have := wrapperReduce_unique h (wLook (.error boom)) [] (.obj 40); revert this; decide +kernel
theorem not_wreduceKeyErr : ¬ WrapperReduceSpec (fun _ _ w s self => keyErr (wrapperReduce w s self)) := fun h => by
  have := wrapperReduce_unique h (wLook (.ok none)) [] (.obj 40); revert this; decide +kernel
/-- `(getattr, (d_type, d_name))` of the wrapped descriptor. -/
theorem not_wreduceDescr : ¬ WrapperReduceSpec (fun _ _ w s self => descrReduce w s (w.wrapper self).descr) := fun h => by
  have := wrapperReduce_unique h w0 [] (.obj 40); revert this; decide +kernel

theorem not_cmpFalse : ¬ WrapperCompareSpec @cmpFalse := fun h => by
  have := wrapperCompare_unique h w0 [] (.obj 40) (.obj 40) .lt; revert this; decide +kernel
theorem not_cmpRightUnchecked : ¬ WrapperCompareSpec @cmpRightUnchecked := fun h => by
  have := wrapperCompare_unique h w0 [] (.obj 40) (.obj 43) .eq; revert this; decide +kernel
theorem not_cmpSelfOnly : ¬ WrapperCompareSpec @cmpSelfOnly := fun h => by
  have := wrapperCompare_unique h w0 [] (.obj 40) (.obj 41) .eq; revert this; decide +kernel
theorem not_cmpDescrOnly : ¬ WrapperCompareSpec @cmpDescrOnly := fun h => by
  have := wrapperCompare_unique h w0 [] (.obj 40) (.obj 42) .eq; revert this; decide +kernel
theorem not_cmpNeEq : ¬ WrapperCompareSpec @cmpNeEq := fun h => by
  have := wrapperCompare_unique h w0 [] (.obj 40) (.obj 40) .ne; revert this; decide +kernel

theorem not_hashConst : ¬ WrapperHashSpec @hashConst := fun h => by
  have := wrapperHash_unique h w0 [] (.obj 40); revert this; decide +kernel
theorem not_hashSelfOnly : ¬ WrapperHashSpec @hashSelfOnly := fun h => by
  have := wrapperHash_unique h w0 [] (.obj 40); revert this; decide +kernel
theorem not_hashCalls : ¬ WrapperHashSpec @hashCalls := fun h => by
  have := wrapperHash_unique h w0 [] (.obj 40); revert this; decide +kernel
/-- The two address hashes are 0 and -1 with the last bit cleared or set: their xor is -1. -/
theorem not_hashMinusOne : ¬ WrapperHashSpec @hashMinusOne := fun h => by
  have := wrapperHash_unique h { w0 with addr := fun v => if v = .obj 1 then 16 else 2 ^ 64 - 17 } [] (.obj 40)
  revert this; decide +kernel

theorem not_pgetNone : ¬ PropertyGetSpec @pgetNone := fun h => by
  have := propertyGet_unique h w0 [] (.obj 20) (some .none) none; revert this; decide +kernel
theorem not_pgetSelf : ¬ PropertyGetSpec @pgetSelf := fun h => by
  have := propertyGet_unique h w0 [] (.obj 21) (some (.obj 1)) none; revert this; decide +kernel
theorem not_pgetNoName : ¬ PropertyGetSpec @pgetNoName := fun h => by
  have := propertyGet_unique h w0 [] (.obj 21) (some (.obj 1)) none; revert this; decide +kernel
theorem not_pgetSwallow : ¬ PropertyGetSpec @pgetSwallow := fun h => by
  have := propertyGet_unique h w0 [] (.obj 22) (some (.obj 1)) none; revert this; decide +kernel
theorem not_pgetTranslates : ¬ PropertyGetSpec @pgetTranslates := fun h => by
  have := propertyGet_unique h { w0 with call := fun s _ _ => (s, .error boom) } [] (.obj 20) (some (.obj 1)) none
  revert this; decide +kernel

/-- The class called is logged. -/
def wCall : W := { w0 with call := fun s t a => ((if t = .obj 120 then 1 else 0) :: (if a = [.obj 60, .obj 61, .none, .none] then 1 else 0) :: s, .ok (.obj 3)) }

theorem not_copyOld : ¬ PropertyCopySpec (fun _ _ _ => copyOld) := fun h => by
  have := propertyCopy_unique h w0 [] (.obj 20) (some (.obj 5)) none none; revert this; decide +kernel
theorem not_copyNoneClears : ¬ PropertyCopySpec @copyNoneClears := fun h => by
  have := propertyCopy_unique h wCall [] (.obj 20) (some .none) none none; revert this; decide +kernel
theorem not_copyExact : ¬ PropertyCopySpec @copyExact := fun h => by
  have := propertyCopy_unique h wCall [] (.obj 21) (some (.obj 5)) none none; revert this; decide +kernel
theorem not_copyKeepsDoc : ¬ PropertyCopySpec @copyKeepsDoc := fun h => by
  have := propertyCopy_unique h wCall [] (.obj 20) none none none; revert this; decide +kernel
theorem not_copyEarlyName : ¬ PropertyCopySpec @copyEarlyName := fun h => by
  have := propertyCopy_unique h w0 [] (.obj 20) none none none; revert this; decide +kernel
theorem not_copyNoName : ¬ PropertyCopySpec @copyNoName := fun h => by
  have := propertyCopy_unique h w0 [] (.obj 20) none none none; revert this; decide +kernel
theorem not_copyNamesAll : ¬ PropertyCopySpec @copyNamesAll := fun h => by
  have := propertyCopy_unique h wCall [] (.obj 20) none none none; revert this; decide +kernel

end PyLean.TypeObj.DescrObj.Wrong
