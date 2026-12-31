import PyLean.CoreLibs.Dsc.PropTwin

/-! Functions that a person could write in the place of those of Dsc/Prop.lean, and that the laws refuse -/

namespace PyLean.CoreLibs.Dsc

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Mobj

/-- The fields of the property 1 (exact), of 2 (of a subclass) and of the new one 7, and a log -/
structure PSt where
  one : Fields Nat
  two : Fields Nat
  seven : Fields Nat
  log : List (String × List Nat)
  deriving DecidableEq
def recP (f : String) (l : List Nat) (r : Except Nat α) : Op Nat PSt α := fun s => (if 90 ∈ l then .error 5 else r, { s with log := s.log ++ [(f, l)] })
/-- 0 is None; 7 is an AttributeError, 5 another exception. The function 20 has the attributes `__doc__` 70, `__name__` 71 and `__isabstractmethod__` 72, which is true; 21 has none; 22 has a `__doc__` None and a false `__isabstractmethod__` 73. 75 cannot be stored as `__doc__` of the property 2 (AttributeError), and 76 neither (another exception). A class gives the property 7, but 52 gives 40, which is none. -/
def smallPr : PrEnv Nat Nat PSt where
  none := 0
  ofBool := fun b => if b then 300 else 301
  isAttrErr := (· = 7)
  fields := fun p s => if p = 1 then s.one else if p = 2 then s.two else s.seven
  put := fun p f s => if p = 1 then { s with one := f } else if p = 2 then { s with two := f } else { s with seven := f }
  exact := (· ≠ 2)
  isProperty := fun x _ => x = 1 ∨ x = 2 ∨ x = 7
  typeOf := fun p _ => 50 + p
  qualName := fun x _ => if x = 8 then none else some 60
  repr := fun x => recP "repr" [x] (.ok s!"r{x}")
  optAttr := fun x a => recP a [x] (.ok (if x = 20 then some (if a = "__doc__" then 70 else if a = "__name__" then 71 else 72) else if x = 22 then (if a = "__doc__" then some 0 else if a = "__name__" then none else some 73) else none))
  setAttr := fun p a v => recP a [p, v] (if v = 75 ∨ v = 70 then .error 7 else if v = 76 then .error 5 else .ok ())
  isTrue := fun x => recP "true" [x] (.ok (x = 72))
  call := fun f l => recP "call" (f :: l) (.ok (if f = 52 then 40 else 7))
def pf (g st d doc name : Option Nat) (gd : Bool) : PSt := ⟨⟨g, st, d, doc, name, gd⟩, ⟨g, st, d, doc, name, gd⟩, ⟨none, none, none, none, none, false⟩, []⟩
def full : PSt := pf (some 20) (some 21) (some 22) (some 70) none true
def bare : PSt := pf none none none none none false
def named : PSt := pf none none none (some 74) (some 77) false

macro "refutePr" s:term:max p:ident a:term:max x:term:max b:term:max c:term:max d:term:max e:term:max : tactic => `(tactic| exact fun q => no_law (s := $s) (prLaws _ _ _ smallPr $s $a $x 9 $b $c $d $e).$p 9 (by decide +kernel) (q _ _ _ smallPr $s $a $x 9 $b $c $d $e).$p)
/-- The name of the getter before the stored one -/
theorem prName_wrong1 : ¬PrLaw { prFns with name := fun N p => withS fun s => match (N.fields p s).fget with | some g => op (N.optAttr g "__name__") | none => return (N.fields p s).name } := by refutePr (pf (some 20) none none none (some 77) false) name 1 0 none none none none
/-- The getter is not asked -/
theorem prName_wrong2 : ¬PrLaw { prFns with name := fun N p => withS fun s => return (N.fields p s).name } := by refutePr full name 1 0 none none none none
/-- None goes to the getter -/
theorem prGet_wrong1 : ¬PrLaw { prFns with get := fun N _ p obj => match obj with | none => return p | some x => withS fun s => match (N.fields p s).fget with | none => prMissing_ N p x "getter" | some g => op (N.call g [x]) } := by refutePr full get 1 0 (some 0) none none none
/-- An empty call -/
theorem prGet_wrong2 : ¬PrLaw { prFns with get := fun N _ p obj => prGet_ { N with call := fun f _ => N.call f [] } p obj } := by refutePr full get 1 0 (some 30) none none none
/-- The value of a missing getter is None -/
theorem prGet_wrong3 : ¬PrLaw { prFns with get := fun N _ p obj => withS fun s => if (N.fields p s).fget = none then return N.none else prGet_ N p obj } := by refutePr bare get 1 0 (some 30) none none none
/-- A deletion calls the setter with None -/
theorem prSet_wrong1 : ¬PrLaw { prFns with set := fun N p obj v => prSet_ N p obj (some (v.getD N.none)) } := by refutePr full set 1 30 none none none none
/-- The value is dropped -/
theorem prSet_wrong2 : ¬PrLaw { prFns with set := fun N p obj v => prSet_ { N with call := fun f l => N.call f (l.take 1) } p obj v } := by refutePr full set 1 30 (some 31) none none none
/-- One text for a missing setter and a missing deleter -/
theorem prSet_wrong3 : ¬PrLaw { prFns with set := fun N p obj v => withS fun s => if v = none ∧ (N.fields p s).fdel = none then prMissing_ N p obj "setter" else prSet_ N p obj v } := by refutePr named set 1 30 none none none none
/-- The text never has the name of the property -/
theorem prSet_wrong4 : ¬PrLaw { prFns with set := fun N p obj v => prSet_ { N with fields := fun p s => { N.fields p s with name := none } } p obj v } := by refutePr named set 1 30 (some 31) none none none
/-- A missing setter does nothing -/
theorem prSet_wrong5 : ¬PrLaw { prFns with set := fun N p obj v => withS fun s => match v with | some _ => if (N.fields p s).fset.isNone = true then return () else prSet_ N p obj v | none => prSet_ N p obj v } := by refutePr bare set 1 30 (some 31) none none none
/-- None takes the function away -/
theorem prCopy_wrong1 : ¬PrLaw { prFns with copy := fun N _ p g st d => prCopy_ { N with fields := fun q s => { N.fields q s with fget := if g = some N.none then none else (N.fields q s).fget } } p g st d } := by refutePr full copy 1 0 (some 0) none none none
/-- The old doc stays, although it was the one of the getter -/
theorem prCopy_wrong2 : ¬PrLaw { prFns with copy := fun N _ p g st d => prCopy_ { N with fields := fun q s => { N.fields q s with getterDoc := false } } p g st d } := by refutePr full copy 1 0 (some 21) none none none
/-- The name is not taken over -/
theorem prCopy_wrong3 : ¬PrLaw { prFns with copy := fun N _ p g st d => prCopy_ { N with isProperty := fun _ _ => false } p g st d } := by refutePr named copy 1 0 (some 21) none none none
/-- Each answer of the class is taken for a property -/
theorem prCopy_wrong4 : ¬PrLaw { prFns with copy := fun N _ p g st d => prCopy_ { N with isProperty := fun _ _ => true } p g st d } := by refutePr named copy 2 0 (some 21) none none none
/-- The doc is dropped -/
theorem prGetter_wrong1 : ¬PrLaw { prFns with getter := fun N _ p f => withS fun s => op (N.call (N.typeOf p s) [f, (N.fields p s).fset.getD N.none, (N.fields p s).fdel.getD N.none, N.none]) } := by refutePr named getter 2 21 none none none none
/-- getter() changes the property itself -/
theorem prGetter_wrong2 : ¬PrLaw { prFns with getter := fun N _ p f => make fun s => (p, N.put p { N.fields p s with fget := some f } s) } := by refutePr full getter 1 21 none none none none
theorem prGetter_wrong3 : ¬PrLaw { prFns with getter := prSetter_ } := by refutePr full getter 1 21 none none none none
theorem prSetter_wrong1 : ¬PrLaw { prFns with setter := prGetter_ } := by refutePr full setter 1 20 none none none none
theorem prSetter_wrong2 : ¬PrLaw { prFns with setter := fun N _ p f => make fun s => (p, N.put p { N.fields p s with fset := some f } s) } := by refutePr full setter 1 20 none none none none
/-- The new property has the setter alone -/
theorem prSetter_wrong3 : ¬PrLaw { prFns with setter := fun N _ p f => withS fun s => op (N.call (N.typeOf p s) [N.none, f, N.none, N.none]) } := by refutePr full setter 1 20 none none none none
theorem prDeleter_wrong1 : ¬PrLaw { prFns with deleter := prSetter_ } := by refutePr full deleter 1 20 none none none none
theorem prDeleter_wrong2 : ¬PrLaw { prFns with deleter := fun N _ p f => make fun s => (p, N.put p { N.fields p s with fdel := some f } s) } := by refutePr full deleter 1 20 none none none none
/-- The first argument, the class, is the name -/
theorem prSetName_wrong1 : ¬PrLaw { prFns with setName := fun N p l => prSetName_ N p l.reverse } := by refutePr named setName 1 30 none none none none
/-- A name that is there stays -/
theorem prSetName_wrong2 : ¬PrLaw { prFns with setName := fun N p l => withS fun s => if (N.fields p s).name.isSome = true then return N.none else prSetName_ N p l } := by refutePr named setName 1 30 none none none none
/-- Any number of arguments -/
theorem prSetName_wrong3 : ¬PrLaw { prFns with setName := fun N p l => prSetName_ N p [l.headD N.none, l.getLastD N.none] } := fun q =>
  no_law (s := named) ((prLaws _ _ _ smallPr named 1 0 9 none none none none).setNameN [30] (by decide)) 9 (by decide +kernel) ((q _ _ _ smallPr named 1 0 9 none none none none).setNameN [30] (by decide))
/-- The doc of the getter is not taken -/
theorem prInit_wrong1 : ¬PrLaw { prFns with init := fun N _ p a b c d => prInit_ { N with optAttr := fun _ _ s => (.ok none, s) } p a b c d } := by refutePr bare init 1 0 (some 20) none none none
/-- doc is dropped -/
theorem prInit_wrong2 : ¬PrLaw { prFns with init := fun N _ p a b c _ => prInit_ N p a b c none } := by refutePr bare init 1 0 (some 20) none none (some 74)
/-- None is kept as a function -/
theorem prInit_wrong3 : ¬PrLaw { prFns with init := fun N _ p a b c d => do let _ ← prInit_ N p a b c d; make fun s => ((), N.put p { N.fields p s with fget := a } s) } := by refutePr bare init 1 0 (some 0) none none none
/-- A subclass gets the doc in the field, where `__doc__` of the class hides it -/
theorem prInit_wrong4 : ¬PrLaw { prFns with init := fun N _ p a b c d => prInit_ { N with exact := fun _ => true } p a b c d } := by refutePr bare init 2 0 (some 20) none none (some 74)
/-- Each AttributeError of the store of `__doc__` is forgotten, for the doc of the getter too -/
theorem prInit_wrong5 : ¬PrLaw { prFns with init := fun N _ p a b c d => prInit_ { N with setAttr := fun p k v s => match N.setAttr p k v s with | (.error e, s) => if N.isAttrErr e = true then (.ok (), s) else (.error e, s) | r => r } p a b c d } := by refutePr bare init 2 0 (some 20) none none none
/-- No exception of the store is forgotten -/
theorem prInit_wrong6 : ¬PrLaw { prFns with init := fun N _ p a b c d => prInit_ { N with isAttrErr := fun _ => false } p a b c d } := by refutePr bare init 2 0 none none none (some 75)
/-- A second __init__() keeps the name -/
theorem prInit_wrong7 : ¬PrLaw { prFns with init := fun N _ p a b c d => withS fun s => do let _ ← prInit_ N p a b c d; make fun s' => ((), N.put p { N.fields p s' with name := (N.fields p s).name } s') } := by refutePr named init 1 0 none none none none
/-- A missing name is None -/
theorem prGetName_wrong1 : ¬PrLaw { prFns with getName := fun N p => do let n ← prName_ N p; return n.getD N.none } := by refutePr bare getName 1 0 none none none none
/-- `__name__` of the getter always -/
theorem prGetName_wrong2 : ¬PrLaw { prFns with getName := fun N p => prGetName_ { N with fields := fun p s => { N.fields p s with name := none } } p } := by refutePr named getName 1 0 none none none none
/-- A deletion stores None -/
theorem prPutName_wrong1 : ¬PrLaw { prFns with putName := fun N p v => prPutName_ N p (some (v.getD N.none)) } := by refutePr named putName 1 0 none none none none
/-- The name of the getter is changed -/
theorem prPutName_wrong2 : ¬PrLaw { prFns with putName := fun N p v => withS fun s => op (N.setAttr (attr N (N.fields p s).fget) "__name__" (v.getD N.none)) } := by refutePr full putName 1 0 (some 30) none none none
/-- The getter alone -/
theorem prAbstract_wrong1 : ¬PrLaw { prFns with abstract := fun N p => withS fun s => do let a ← isAbstract_ N (N.fields p s).fget; return N.ofBool a } := by refutePr (pf none (some 21) (some 20) none none false) abstract 1 0 none none none none
/-- The attribute is there, whatever it is -/
theorem prAbstract_wrong2 : ¬PrLaw { prFns with abstract := fun N p => prAbstract_ { N with isTrue := fun _ s => (.ok true, s) } p } := by refutePr (pf (some 22) none none none none false) abstract 1 0 none none none none
/-- All of them have to be abstract, from the deleter -/
theorem prAbstract_wrong3 : ¬PrLaw { prFns with abstract := fun N p => prAbstract_ { N with fields := fun p s => { N.fields p s with fget := (N.fields p s).fdel, fdel := (N.fields p s).fget } } p } := by refutePr full abstract 1 0 none none none none

/-! ### The class Property -/
def smallGet (x : Nat) (a : String) : Op Nat PSt Nat := fun s => match smallPr.optAttr x a s with
  | (.ok (some v), s) => (.ok v, s)
  | (.ok none, s) => (.error 7, s)
  | (.error e, s) => (.error e, s)
theorem small_stores : Stores smallPr where
  read p f s := by by_cases h : p = 1 <;> by_cases g : p = 2 <;> simp [smallPr, h, g]
  over p f g s := by by_cases h : p = 1 <;> by_cases g : p = 2 <;> simp [smallPr, h, g]
theorem small_optional : Optional smallPr smallGet := by
  intro x a s; unfold smallGet; dsimp only [smallPr, recP]
  generalize (if x = 20 then some (if a = "__doc__" then 70 else if a = "__name__" then 71 else 72) else if x = 22 then (if a = "__doc__" then some 0 else if a = "__name__" then none else some 73) else none : Option Nat) = v
  by_cases h : 90 ∈ [x]
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false]; cases v <;> rfl
theorem full_proper : Proper smallPr (smallPr.fields 1 full) := by unfold Proper; decide
/-- The getter is called without the object -/
theorem twin_wrong1 : ¬TwinLaw { prFns with get := fun N _ p obj => prGet_ { N with call := fun f _ => N.call f [] } p obj } := fun q =>
  no_law (s := full) (A := Gives (pyGet smallPr 1 30) full) (fun _ => Iff.rfl) 9 (by decide +kernel) fun y => ((q _ _ _ smallPr smallGet full 1 30 0 0 0 0 small_stores small_optional full_proper).get (by decide) y).symm
/-- The value is dropped -/
theorem twin_wrong2 : ¬TwinLaw { prFns with set := fun N p obj v => prSet_ { N with call := fun f l => N.call f (l.take 1) } p obj v } := fun q =>
  no_law (s := full) (A := Gives (pySet smallPr 1 30 31) full) (fun _ => Iff.rfl) 9 (by decide +kernel) fun y => ((q _ _ _ smallPr smallGet full 1 30 31 0 0 0 small_stores small_optional full_proper).set (by decide) y).symm
/-- A deletion calls the setter with None -/
theorem twin_wrong3 : ¬TwinLaw { prFns with set := fun N p obj v => prSet_ N p obj (some (v.getD N.none)) } := fun q =>
  no_law (s := full) (A := Gives (pyDelete smallPr 1 30) full) (fun _ => Iff.rfl) 9 (by decide +kernel) fun y => ((q _ _ _ smallPr smallGet full 1 30 31 0 0 0 small_stores small_optional full_proper).delete (by decide) y).symm
/-- The doc of the getter is not taken -/
theorem twin_wrong4 : ¬TwinLaw { prFns with init := fun N _ p a b c d => prInit_ { N with optAttr := fun _ _ s => (.ok none, s) } p a b c d } := fun q => by
  have h := ((q _ _ _ smallPr smallGet bare 1 0 20 0 0 0 small_stores small_optional (by unfold Proper; decide)).init (by decide) (by unfold Fresh; decide) _ _ ⟨9, rfl⟩ ⟨9, rfl⟩).1 _ rfl
  obtain ⟨t, h⟩ := h; revert h; cases t <;> decide +kernel
end PyLean.CoreLibs.Dsc
