import PyLean.CoreLibs.Mobj.ObjLaws
import PyLean.CoreLibs.Mobj.AttrWrong

/-! Functions that a person could write in the place of those of Mobj/Obj.lean, and that the laws refuse -/

namespace PyLean.CoreLibs.Mobj

open PyLean.CoreLibs.Blt

set_option maxRecDepth 4000
/-- The outside of `smallMod`, and: 0 is None, 9 the object 1, 5 is no module, the module 2 is of a subclass with the dictionary 20, 4 is one whose dictionary is no dict; in the dictionary 20 only `__name__`, which is no str, and `__annotate__`, 33, are there, and in the dictionary 11 a `__file__`, 72. A call of 33 gives 77, no dict. -/
def smallObj : OEnv Nat Nat Lg := { smallMod with
  id := fun t => if t = "__file__" then 48 else if t = "__annotate__" then 49 else if t = "__annotations__" then 52 else if t = "__dir__" then 53 else if t = "__doc__" then 54 else if t = "__package__" then 55 else if t = "__loader__" then 56 else if t = "__dict__" then 57 else smallMod.id t
  exact := (· ≠ 2)
  getItem := fun d k => rec1 "item" [d, k] (if d = 20 then (if k = 40 then some 5 else if k = 49 then some 33 else none) else if k = 40 then some 71 else if k = 41 then some 60 else if k = 48 ∧ d = 11 then some 72 else if k = 49 ∧ d = 13 then some 30 else if k = 53 ∧ d = 13 then some 30 else if k = 52 ∧ d = 16 then some 78 else none)
  call := fun f l => rec1 "call" (f :: l) (if f = 33 then 77 else 78)
  none := 0
  one := 9
  moduleType := 99
  isModule := (· ≠ 5)
  isDict := fun d => (10 < d ∧ d ≤ 20 ∧ d ≠ 14) ∨ d = 78 ∨ d = 79
  exactStr := (· = 71)
  callable := fun x => x = 30 ∨ x = 33
  fullName := fun _ _ => "int"
  setItem := fun d k v => rec1 "store" [d, k, v] ()
  pop := fun d k => rec1 "pop" [d, k] (d ≠ 13)
  keys := fun d => rec1 "keys" [d] 34
  mkDict := fun s => (79, { s with log := s.log ++ [("new dict", [])] })
  getAttr := fun m k => rec1 "get" [m, k] (if m = 2 then 20 else m + 10)
  setAttr := fun m k v => rec1 "set" [m, k, v] ()
  alloc := fun t s => (7, { s with log := s.log ++ [("alloc", [t])] })
  setName := fun m v s => { s with log := s.log ++ [("name", [m, v])] }
  moduleRepr := fun m => rec1 "repr" [m] 35
  fromC := fun t => rec1 "text" t (if t = [1] then 71 else 72)
  utf8 := fun x => rec1 "utf8" [x] [x] }

macro "refuteObj" p:ident m:term:max d:term:max v:term:max t:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (objLaws _ _ _ smallObj s0 $m $d $v $t).$p 9 (by decide +kernel) (q _ _ _ smallObj s0 $m $d $v $t).$p)
macro "refuteDoc" p:ident m:term:max d:term:max v:term:max c:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) ((objLaws _ _ _ smallObj s0 $m $d $v []).$p $c) 9 (by decide +kernel) ((q _ _ _ smallObj s0 $m $d $v []).$p $c))
/-- doc is dropped -/
theorem initDict_wrong1 : ¬ObjLaws { objFns with initDict := fun N m d v _ => initDict_ N m d v none } := by refuteDoc initDict 1 11 71 6
/-- A doc that is left out is '' and not None -/
theorem initDict_wrong2 : ¬ObjLaws { objFns with initDict := fun N m d v doc => initDict_ N m d v (some (doc.getD (N.id "__doc__"))) } := by refuteObj initDict0 1 11 71 []
/-- The first two entries alone -/
theorem initDict_wrong3 : ¬ObjLaws { objFns with initDict := fun N _ d v doc => do let _ ← op (N.setItem d (N.id "__name__") v); op (N.setItem d (N.id "__doc__") (doc.getD N.none)) } := by refuteObj initDict0 1 11 72 []
theorem init_wrong1 : ¬ObjLaws { objFns with init := fun N m v _ => modInit_ N m v none } := by refuteDoc init 1 11 71 6
/-- The entries go into a new dictionary -/
theorem init_wrong2 : ¬ObjLaws { objFns with init := fun N m v doc => do let d ← make N.mkDict; initDict_ N m d v doc } := by refuteObj init0 1 11 71 []
/-- The name is the doc too -/
theorem init_wrong3 : ¬ObjLaws { objFns with init := fun N m v doc => modInit_ N m v (some (doc.getD v)) } := by refuteObj init0 1 11 71 []
/-- An empty dictionary -/
theorem newObject_wrong : ¬ObjLaws { objFns with newObject := fun N _ => make (N.alloc N.moduleType) } := by refuteObj newObject 1 11 71 []
/-- The module is made before the name is decoded -/
theorem new_wrong : ¬ObjLaws { objFns with new := fun N t => do let m ← make (N.alloc N.moduleType); let v ← op (N.fromC t); let _ ← initDict_ N m (N.dictOf m) v none; return m } := by refuteObj new 1 11 71 [90]
/-- The doc goes into the dictionary, past a descriptor of the class -/
theorem setDoc_wrong : ¬ObjLaws { objFns with setDoc := fun N m t => do let v ← op (N.fromC t); op (N.setItem (N.dictOf m) (N.id "__doc__") v) } := by refuteObj setDoc 1 11 71 [1]
theorem getDict_wrong : ¬ObjLaws { objFns with getDict := fun N m => return N.dictOf m } := by refuteObj getDict 5 11 71 []
/-- A name that is no str is given -/
theorem nameObject_wrong1 : ¬ObjLaws { objFns with nameObject := fun N m => nameObject_ { N with chars := fun x => some ((N.chars x).getD []) } m } := by refuteObj nameObject 10 11 71 []
/-- An object that is no module is nameless -/
theorem nameObject_wrong2 : ¬ObjLaws { objFns with nameObject := fun N m => if N.isModule m = true then nameObject_ N m else fail "SystemError" "nameless module" } := by refuteObj nameObject 5 11 71 []
theorem name_wrong : ¬ObjLaws { objFns with name := fun N m => do let _ ← nameObject_ N m; return [] } := by refuteObj name 1 11 71 []
/-- A missing file is an exception here too -/
theorem fileOrNone_wrong : ¬ObjLaws { objFns with fileOrNone := fun N m => do match ← op (N.getItem (N.dictOf m) (N.id "__file__")) with | some f => return f | none => fail "SystemError" "module filename missing" } := by refuteObj fileOrNone 3 11 71 []
/-- A missing file is None here too -/
theorem fileObject_wrong : ¬ObjLaws { objFns with fileObject := fun N _ m => fileOrNone_ N m } := by refuteObj fileObject 3 11 71 []
/-- A missing file is an empty text -/
theorem file_wrong : ¬ObjLaws { objFns with file := fun N _ m => do let f ← fileOrNone_ N m; if f = N.none then return [] else op (N.utf8 f) } := by refuteObj file 3 11 71 []

macro "refuteAnn" p:ident m:term:max v:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (annLaws _ _ _ smallObj s0 $m $v).$p 9 (by decide +kernel) (q _ _ _ smallObj s0 $m $v).$p)
/-- The name alone -/
theorem modRepr_wrong : ¬AnnLaws { annFns with repr := fun N m => nameObject_ N m } := by refuteAnn repr 1 none
/-- `__dir__` of the dictionary is not called -/
theorem dir_wrong1 : ¬AnnLaws { annFns with dir := fun N m => do let d ← loadDict_ N m; op (N.keys d) } := by refuteAnn dir 3 none
/-- `__dict__` of a subclass is not asked for -/
theorem dir_wrong2 : ¬AnnLaws { annFns with dir := fun N m => dir_ { N with exact := fun _ => true } m } := by refuteAnn dir 2 none
/-- md_dict, whatever the class says -/
theorem loadDict_wrong1 : ¬AnnLaws { annFns with loadDict := fun N m => return N.dictOf m } := by refuteAnn loadDict 2 none
/-- What is no dict is given too -/
theorem loadDict_wrong2 : ¬AnnLaws { annFns with loadDict := fun N m => op (N.getAttr m (N.id "__dict__")) } := by refuteAnn loadDict 4 none
/-- The None is not stored -/
theorem getAnnotate_wrong1 : ¬AnnLaws { annFns with getAnnotate := fun N m => do let d ← loadDict_ N m; let v ← op (N.getItem d (N.id "__annotate__")); return v.getD N.none } := by refuteAnn getAnnotate 1 none
/-- A missing one is an AttributeError -/
theorem getAnnotate_wrong2 : ¬AnnLaws { annFns with getAnnotate := fun N m => do let d ← loadDict_ N m; match ← op (N.getItem d (N.id "__annotate__")) with | some v => return v | none => fail "AttributeError" "__annotate__" } := by refuteAnn getAnnotate 1 none
/-- The annotations that are there stay -/
theorem setAnnotate_wrong1 : ¬AnnLaws { annFns with setAnnotate := fun N _ m v => setAnnotate_ { N with pop := fun _ _ s => (.ok true, s) } m v } := by refuteAnn setAnnotate 1 (some 30)
/-- None takes the annotations away too -/
theorem setAnnotate_wrong2 : ¬AnnLaws { annFns with setAnnotate := fun N _ m v => do let _ ← setAnnotate_ N m v; if v = some N.none then do let d ← loadDict_ N m; let _ ← op (N.pop d (N.id "__annotations__")); return () else return () } := by refuteAnn setAnnotate 1 (some 0)
/-- Every object will do -/
theorem setAnnotate_wrong3 : ¬AnnLaws { annFns with setAnnotate := fun N _ m v => setAnnotate_ { N with callable := fun _ => true } m v } := by refuteAnn setAnnotate 1 (some 6)
/-- What is computed while the module is being initialized is stored -/
theorem getAnnotations_wrong1 : ¬AnnLaws { annFns with getAnnotations := fun N m => getAnnotations_ { N with isTrue := fun v s => (.ok false, (N.isTrue v s).2) } m } := by refuteAnn getAnnotations 1 none
/-- `__annotate__` is not called -/
theorem getAnnotations_wrong2 : ¬AnnLaws { annFns with getAnnotations := fun N m => getAnnotations_ { N with callable := fun _ => false } m } := by refuteAnn getAnnotations 3 none
/-- What `__annotate__` gives may be anything -/
theorem getAnnotations_wrong3 : ¬AnnLaws { annFns with getAnnotations := fun N m => getAnnotations_ { N with isDict := fun _ => true } m } := by refuteAnn getAnnotations 2 none
/-- `__annotate__` gets another argument than 1 -/
theorem getAnnotations_wrong4 : ¬AnnLaws { annFns with getAnnotations := fun N m => getAnnotations_ { N with one := N.none } m } := by refuteAnn getAnnotations 3 none
/-- `__annotate__` stays -/
theorem setAnnotations_wrong1 : ¬AnnLaws { annFns with setAnnotations := fun N m v => do let d ← loadDict_ N m; match v with | some v => op (N.setItem d (N.id "__annotations__") v) | none => do let _ ← op (N.pop d (N.id "__annotations__")); return () } := by refuteAnn setAnnotations 1 (some 6)
/-- The deletion of what is missing is no exception -/
theorem setAnnotations_wrong2 : ¬AnnLaws { annFns with setAnnotations := fun N m v => setAnnotations_ { N with pop := fun d k s => (match N.pop d k s with | (.ok _, s) => (.ok true, s) | r => r) } m v } := by refuteAnn setAnnotations 3 none
/-- A deletion stores None -/
theorem setAnnotations_wrong3 : ¬AnnLaws { annFns with setAnnotations := fun N m v => setAnnotations_ N m (some (v.getD N.none)) } := by refuteAnn setAnnotations 1 none
end PyLean.CoreLibs.Mobj
