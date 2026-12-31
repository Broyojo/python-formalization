import PyLean.CoreLibs.Fnc.Wrap

/-! Functions that a person could write in the place of those of Fnc/Wrap.lean, and that the laws refuse -/

namespace PyLean.CoreLibs.Fnc

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Mobj

/-- The functions of the objects 1 and 7 (7 is the one that is made), what the dict 8 of each object has, and a log -/
structure WSt where
  one : Option Nat
  seven : Option Nat
  dict : List (String × Nat)
  log : List (String × List Nat)
  deriving DecidableEq
def recW (f : String) (l : List Nat) (r : Except Nat α) : Op Nat WSt α := fun s => (if 90 ∈ l then .error 5 else r, { s with log := s.log ++ [(f, l)] })
/-- 0 is None; the exception 7 is an AttributeError, 6 a KeyError, 5 another one. The function 20 has all attributes, with 40 as a value; 21 has none; 22 has them and a false `__isabstractmethod__` 41; 90 raises. -/
def smallW : WrEnv Nat Nat WSt where
  none := 0
  ofBool := fun b => if b then 300 else 301
  isAttrErr := (· = 7)
  isKeyErr := (· = 6)
  func := fun c s => if c = 1 then s.one else s.seven
  setFunc := fun c f s => if c = 1 then { s with one := some f } else { s with seven := some f }
  classmethodT := 50
  staticmethodT := 51
  alloc := fun t s => (7, { s with log := s.log ++ [("alloc", [t])] })
  dictLen := fun k _ => if k = 60 then 0 else 1
  optAttr := fun x a => recW a [x] (.ok (if x = 21 then none else if x = 22 then some 41 else some 40))
  getAttr := fun x a => recW a [x] (if x = 21 then .error 7 else if x = 22 then .ok 41 else .ok 40)
  setAttr := fun w a v => recW a [w, v] (.ok ())
  isTrue := fun x => recW "true" [x] (.ok (x = 40))
  repr := fun x => recW "repr" [x] (.ok s!"r{x}")
  call := fun f l k => recW "call" (f :: l ++ k.toList) (.ok 42)
  callable := (· ≠ 23)
  typeOf := fun x _ => 100 + x
  method := fun f t s => (1000 + f, { s with log := s.log ++ [("method", [f, t])] })
  dict := fun c => recW "dict" [c] (.ok 8)
  dictGet := fun d a s => (.ok (s.dict.lookup a), { s with log := s.log ++ [("get", [d])] })
  dictSet := fun d a v s => if v = 90 then (.error 5, s) else (.ok (), { s with dict := (a, v) :: s.dict, log := s.log ++ [("set", [d, v])] })
  dictDel := fun d a s => if d = 90 then (.error 5, s) else if (s.dict.lookup a).isSome then (.ok (), { s with dict := s.dict.filter (·.1 ≠ a) }) else (.error 6, s)
def w0 (f : Option Nat) : WSt := ⟨f, none, [], []⟩
def w1 (f : Option Nat) : WSt := ⟨f, none, [("__annotations__", 43), ("__annotate__", 44), ("a", 45)], []⟩

/-- s c f type v kwds obj ty args name t -/
macro "refuteW" p:ident s:term:max c:term:max f:term:max v:term:max k:term:max o:term:max ty:term:max a:term:max : tactic =>
  `(tactic| exact fun q => no_law (s := $s) (wrLaws _ _ _ smallW $s $c $f 52 $v $k $o $ty $a "a" "T").$p 9 (by decide +kernel) (q _ _ _ smallW $s $c $f 52 $v $k $o $ty $a "a" "T").$p)
macro "refuteH" p:ident s:term:max c:term:max f:term:max v:term:max k:term:max o:term:max ty:term:max a:term:max : tactic =>
  `(tactic| exact fun q => no_law (s := $s) ((wrLaws _ _ _ smallW $s $c $f 52 $v $k $o $ty $a "a" "T").$p rfl) 9 (by decide +kernel) ((q _ _ _ smallW $s $c $f 52 $v $k $o $ty $a "a" "T").$p rfl))

/-- None is set for a missing attribute -/
theorem copyAttr_wrong1 : ¬WrLaw { wrFns with copyAttr := fun N w x a => do let v ← op (N.optAttr x a); op (N.setAttr w a (v.getD N.none)) } := by refuteW copyAttr (w0 none) 1 21 none none none none []
/-- A missing attribute is an exception -/
theorem copyAttr_wrong2 : ¬WrLaw { wrFns with copyAttr := fun N w x a => do let v ← op (N.getAttr x a); op (N.setAttr w a v) } := by refuteW copyAttr (w0 none) 1 21 none none none none []
/-- The other way round -/
theorem copyAttr_wrong3 : ¬WrLaw { wrFns with copyAttr := fun N w x a => copyAttr_ N x w a } := by refuteW copyAttr (w0 none) 1 20 none none none none []
/-- `__doc__` is forgotten -/
theorem wraps_wrong1 : ¬WrLaw { wrFns with wraps := fun N w x => do let _ ← copyAttr_ N w x "__module__"; let _ ← copyAttr_ N w x "__name__"; copyAttr_ N w x "__qualname__" } := by refuteW wraps (w0 none) 1 20 none none none none []
/-- Another order -/
theorem wraps_wrong2 : ¬WrLaw { wrFns with wraps := fun N w x => do let _ ← copyAttr_ N w x "__name__"; let _ ← copyAttr_ N w x "__module__"; let _ ← copyAttr_ N w x "__qualname__"; copyAttr_ N w x "__doc__" } := by refuteW wraps (w0 none) 1 20 none none none none []
/-- `__wrapped__` too, as functools.update_wrapper() -/
theorem wraps_wrong3 : ¬WrLaw { wrFns with wraps := fun N w x => do let _ ← wraps_ N w x; op (N.setAttr w "__wrapped__" x) } := by refuteW wraps (w0 none) 1 20 none none none none []
/-- The function is asked each time -/
theorem getWrapped_wrong1 : ¬WrLaw { wrFns with getWrapped := fun N f _ a => op (N.getAttr f a) } := by refuteW getWrapped (w1 none) 1 20 none none none none []
/-- Nothing is stored -/
theorem getWrapped_wrong2 : ¬WrLaw { wrFns with getWrapped := fun N f c a => getWrapped_ { N with dictSet := fun _ _ _ s => (.ok (), s) } f c a } := by refuteW getWrapped (w0 none) 1 20 none none none none []
/-- None for a missing attribute -/
theorem getWrapped_wrong3 : ¬WrLaw { wrFns with getWrapped := fun N f c a => getWrapped_ { N with getAttr := fun x a s => match N.optAttr x a s with | (.ok v, s) => (.ok (v.getD N.none), s) | (.error e, s) => (.error e, s) } f c a } := by refuteW getWrapped (w0 none) 1 21 none none none none []
/-- A deletion stores None -/
theorem setWrapped_wrong1 : ¬WrLaw { wrFns with setWrapped := fun N c a v t => setWrapped_ N c a (some (v.getD N.none)) t } := by refuteW setWrapped (w1 none) 1 20 none none none none []
/-- The KeyError comes out -/
theorem setWrapped_wrong2 : ¬WrLaw { wrFns with setWrapped := fun N c a v t => setWrapped_ { N with isKeyErr := fun _ => false } c a v t } := by refuteW setWrapped (w0 none) 1 20 none none none none []
/-- Nothing to delete is no error -/
theorem setWrapped_wrong3 : ¬WrLaw { wrFns with setWrapped := fun N c a v t => setWrapped_ { N with dictDel := fun d a s => (.ok (), (N.dictDel d a s).2) } c a v t } := by refuteW setWrapped (w0 none) 1 20 none none none none []
/-- The attributes are copied again, as before 3.15 -/
def again_ {O E S} (N : WrEnv O E S) (c f : O) : L E S Unit := do let _ ← make fun s => ((), N.setFunc c f s); wraps_ N c f
theorem cmSet_wrong1 : ¬WrLaw { wrFns with cmSet := fun N _ c f => again_ N c f } := by refuteW cmSet (w0 (some 20)) 1 20 none none none none []
theorem smSet_wrong1 : ¬WrLaw { wrFns with smSet := fun N _ c f => again_ N c f } := by refuteW smSet (w0 (some 20)) 1 20 none none none none []
/-- The first function stays -/
theorem cmSet_wrong2 : ¬WrLaw { wrFns with cmSet := fun N _ c f => withS fun s => if (N.func c s).isSome = true then return () else setCallable_ N c f } := by refuteW cmSet (w0 (some 20)) 1 22 none none none none []
theorem smSet_wrong2 : ¬WrLaw { wrFns with smSet := fun N _ c f => withS fun s => if (N.func c s).isSome = true then return () else setCallable_ N c f } := by refuteW smSet (w0 (some 20)) 1 22 none none none none []
/-- No attributes -/
theorem cmSet_wrong3 : ¬WrLaw { wrFns with cmSet := fun N _ c f => make fun s => ((), N.setFunc c f s) } := by refuteW cmSet (w0 none) 1 22 none none none none []
theorem smSet_wrong3 : ¬WrLaw { wrFns with smSet := fun N _ c f => make fun s => ((), N.setFunc c f s) } := by refuteW smSet (w0 none) 1 22 none none none none []
/-- The class of the type and not of the subclass -/
theorem cmNew_wrong1 : ¬WrLaw { wrFns with cmNew := fun N _ _ a k => cmNew_ N N.classmethodT a k } := by refuteW cmNew (w0 none) 1 20 none none none none [20]
theorem smNew_wrong1 : ¬WrLaw { wrFns with smNew := fun N _ _ a k => smNew_ N N.staticmethodT a k } := by refuteW smNew (w0 none) 1 20 none none none none [20]
/-- `__new__` stores nothing, as before 3.15 -/
theorem cmNew_wrong2 : ¬WrLaw { wrFns with cmNew := fun N _ t _ _ => make (N.alloc t) } := by refuteW cmNew (w0 none) 1 20 none none none none [20]
theorem smNew_wrong2 : ¬WrLaw { wrFns with smNew := fun N _ t _ _ => make (N.alloc t) } := by refuteW smNew (w0 none) 1 20 none none none none [20]
/-- Keywords are dropped -/
theorem cmNew_wrong3 : ¬WrLaw { wrFns with cmNew := fun N _ t a _ => cmNew_ N t a none } := by refuteW cmNew (w0 none) 1 20 none (some 61) none none [20]
theorem smNew_wrong3 : ¬WrLaw { wrFns with smNew := fun N _ t a _ => smNew_ N t a none } := by refuteW smNew (w0 none) 1 20 none (some 61) none none [20]
theorem cmInit_wrong1 : ¬WrLaw { wrFns with cmInit := fun N _ t a _ => cmInit_ N t a none } := by refuteW cmInit (w0 none) 1 20 none (some 61) none none [20]
theorem smInit_wrong1 : ¬WrLaw { wrFns with smInit := fun N _ t a _ => smInit_ N t a none } := by refuteW smInit (w0 none) 1 20 none (some 61) none none [20]
/-- An empty dict of keywords is refused -/
theorem cmInit_wrong2 : ¬WrLaw { wrFns with cmInit := fun N _ t a k => cmInit_ { N with dictLen := fun _ _ => 1 } t a k } := by refuteW cmInit (w0 none) 1 20 none (some 60) none none [20]
theorem smInit_wrong2 : ¬WrLaw { wrFns with smInit := fun N _ t a k => smInit_ { N with dictLen := fun _ _ => 1 } t a k } := by refuteW smInit (w0 none) 1 20 none (some 60) none none [20]
/-- More arguments are dropped -/
theorem cmInit_wrong3 : ¬WrLaw { wrFns with cmInit := fun N _ t a k => cmInit_ N t (a.take 1) k } := by refuteW cmInit (w0 none) 1 20 none none none none [20, 21]
theorem smInit_wrong3 : ¬WrLaw { wrFns with smInit := fun N _ t a k => smInit_ N t (a.take 1) k } := by refuteW smInit (w0 none) 1 20 none none none none [20, 21]
/-- A missing argument is None -/
theorem cmInit_wrong4 : ¬WrLaw { wrFns with cmInit := fun N _ t a k => if a = [] then setCallable_ N t N.none else cmInit_ N t a k } := by refuteW cmInit (w0 none) 1 20 none none none none []
theorem smInit_wrong4 : ¬WrLaw { wrFns with smInit := fun N _ t a k => if a = [] then setCallable_ N t N.none else smInit_ N t a k } := by refuteW smInit (w0 none) 1 20 none none none none []
/-- The other type -/
theorem cmMake_wrong1 : ¬WrLaw { wrFns with cmMake := smMake_ } := by refuteW cmMake (w0 none) 1 20 none none none none []
theorem smMake_wrong1 : ¬WrLaw { wrFns with smMake := cmMake_ } := by refuteW smMake (w0 none) 1 20 none none none none []
/-- No attributes -/
theorem cmMake_wrong2 : ¬WrLaw { wrFns with cmMake := fun N _ f => make fun s => let r := N.alloc N.classmethodT s; (r.1, N.setFunc r.1 f r.2) } := by refuteW cmMake (w0 none) 1 20 none none none none []
theorem smMake_wrong2 : ¬WrLaw { wrFns with smMake := fun N _ f => make fun s => let r := N.alloc N.staticmethodT s; (r.1, N.setFunc r.1 f r.2) } := by refuteW smMake (w0 none) 1 20 none none none none []
/-- An exception of the copy is dropped -/
theorem cmMake_wrong3 : ¬WrLaw { wrFns with cmMake := fun N _ f => cmMake_ { N with optAttr := fun x a s => match N.optAttr x a s with | (.ok v, s) => (.ok v, s) | (.error _, s) => (.ok none, s) } f } := by refuteW cmMake (w0 none) 1 90 none none none none []
theorem smMake_wrong3 : ¬WrLaw { wrFns with smMake := fun N _ f => smMake_ { N with optAttr := fun x a s => match N.optAttr x a s with | (.ok v, s) => (.ok v, s) | (.error _, s) => (.ok none, s) } f } := by refuteW smMake (w0 none) 1 90 none none none none []
/-- The value itself -/
def valueOf_ {O E S} (N : WrEnv O E S) (c : O) : L E S O := held N c fun f => do let v ← op (N.optAttr f "__isabstractmethod__"); return v.getD (N.ofBool false)
theorem cmAbstract_wrong1 : ¬WrLaw { wrFns with cmAbstract := valueOf_ } := by refuteH cmAbstract (w0 (some 20)) 1 20 none none none none []
theorem smAbstract_wrong1 : ¬WrLaw { wrFns with smAbstract := valueOf_ } := by refuteH smAbstract (w0 (some 20)) 1 20 none none none none []
/-- Never -/
theorem cmAbstract_wrong2 : ¬WrLaw { wrFns with cmAbstract := fun N _ => return N.ofBool false } := by refuteH cmAbstract (w0 (some 20)) 1 20 none none none none []
theorem smAbstract_wrong2 : ¬WrLaw { wrFns with smAbstract := fun N _ => return N.ofBool false } := by refuteH smAbstract (w0 (some 20)) 1 20 none none none none []
/-- The object itself is asked -/
theorem cmAbstract_wrong3 : ¬WrLaw { wrFns with cmAbstract := fun N c => abstract_ { N with func := fun c _ => some c } c } := by refuteH cmAbstract (w0 (some 20)) 1 20 none none none none []
theorem smAbstract_wrong3 : ¬WrLaw { wrFns with smAbstract := fun N c => abstract_ { N with func := fun c _ => some c } c } := by refuteH smAbstract (w0 (some 20)) 1 20 none none none none []
/-- The annotations of the function, each time -/
theorem cmAnnotations_wrong1 : ¬WrLaw { wrFns with cmAnnotations := pyAnnotations } := by refuteH cmAnnotations (w1 (some 20)) 1 20 none none none none []
theorem smAnnotations_wrong1 : ¬WrLaw { wrFns with smAnnotations := pyAnnotations } := by refuteH smAnnotations (w1 (some 20)) 1 20 none none none none []
/-- The other attribute -/
theorem cmAnnotations_wrong2 : ¬WrLaw { wrFns with cmAnnotations := getAnnotate_ } := by refuteH cmAnnotations (w1 (some 20)) 1 20 none none none none []
theorem smAnnotations_wrong2 : ¬WrLaw { wrFns with smAnnotations := getAnnotate_ } := by refuteH smAnnotations (w1 (some 20)) 1 20 none none none none []
theorem cmAnnotate_wrong1 : ¬WrLaw { wrFns with cmAnnotate := getAnnotations_ } := by refuteH cmAnnotate (w1 (some 20)) 1 20 none none none none []
theorem smAnnotate_wrong1 : ¬WrLaw { wrFns with smAnnotate := getAnnotations_ } := by refuteH smAnnotate (w1 (some 20)) 1 20 none none none none []
/-- The text of the other type; None for a deletion; the attribute of the function is set. -/
theorem cmSetAnnotations_wrong1 : ¬WrLaw { wrFns with cmSetAnnotations := smSetAnnotations_ } := by refuteW cmSetAnnotations (w0 (some 20)) 1 20 none none none none []
theorem smSetAnnotations_wrong1 : ¬WrLaw { wrFns with smSetAnnotations := cmSetAnnotations_ } := by refuteW smSetAnnotations (w0 (some 20)) 1 20 none none none none []
theorem cmSetAnnotate_wrong1 : ¬WrLaw { wrFns with cmSetAnnotate := smSetAnnotate_ } := by refuteW cmSetAnnotate (w0 (some 20)) 1 20 none none none none []
theorem smSetAnnotate_wrong1 : ¬WrLaw { wrFns with smSetAnnotate := cmSetAnnotate_ } := by refuteW smSetAnnotate (w0 (some 20)) 1 20 none none none none []
theorem cmSetAnnotations_wrong2 : ¬WrLaw { wrFns with cmSetAnnotations := fun N c v => cmSetAnnotations_ N c (some (v.getD N.none)) } := by refuteW cmSetAnnotations (w1 (some 20)) 1 20 none none none none []
theorem smSetAnnotations_wrong2 : ¬WrLaw { wrFns with smSetAnnotations := fun N c v => smSetAnnotations_ N c (some (v.getD N.none)) } := by refuteW smSetAnnotations (w1 (some 20)) 1 20 none none none none []
theorem cmSetAnnotate_wrong2 : ¬WrLaw { wrFns with cmSetAnnotate := fun N c v => cmSetAnnotate_ N c (some (v.getD N.none)) } := by refuteW cmSetAnnotate (w1 (some 20)) 1 20 none none none none []
theorem smSetAnnotate_wrong2 : ¬WrLaw { wrFns with smSetAnnotate := fun N c v => smSetAnnotate_ N c (some (v.getD N.none)) } := by refuteW smSetAnnotate (w1 (some 20)) 1 20 none none none none []
theorem cmSetAnnotations_wrong3 : ¬WrLaw { wrFns with cmSetAnnotations := fun N c v => held N c fun f => op (N.setAttr f "__annotations__" (v.getD N.none)) } := by refuteW cmSetAnnotations (w1 (some 20)) 1 20 (some 46) none none none []
theorem smSetAnnotations_wrong3 : ¬WrLaw { wrFns with smSetAnnotations := fun N c v => held N c fun f => op (N.setAttr f "__annotations__" (v.getD N.none)) } := by refuteW smSetAnnotations (w1 (some 20)) 1 20 (some 46) none none none []
theorem cmSetAnnotate_wrong3 : ¬WrLaw { wrFns with cmSetAnnotate := cmSetAnnotations_ } := by refuteW cmSetAnnotate (w1 (some 20)) 1 20 (some 46) none none none []
theorem smSetAnnotate_wrong3 : ¬WrLaw { wrFns with smSetAnnotate := smSetAnnotations_ } := by refuteW smSetAnnotate (w1 (some 20)) 1 20 (some 46) none none none []
/-- The text of the other type; the repr of the object without its function -/
theorem cmRepr_wrong1 : ¬WrLaw { wrFns with cmRepr := smRepr_ } := by refuteH cmRepr (w0 (some 20)) 1 20 none none none none []
theorem smRepr_wrong1 : ¬WrLaw { wrFns with smRepr := cmRepr_ } := by refuteH smRepr (w0 (some 20)) 1 20 none none none none []
theorem cmRepr_wrong2 : ¬WrLaw { wrFns with cmRepr := fun N c => cmRepr_ { N with repr := fun x s => match N.repr x s with | (.ok t, s) => (.ok t, s) | (.error _, s) => (.ok "?", s) } c } := by refuteH cmRepr (w0 (some 90)) 1 90 none none none none []
theorem smRepr_wrong2 : ¬WrLaw { wrFns with smRepr := fun N c => smRepr_ { N with repr := fun x s => match N.repr x s with | (.ok t, s) => (.ok t, s) | (.error _, s) => (.ok "?", s) } c } := by refuteH smRepr (w0 (some 90)) 1 90 none none none none []
/-- A static method that is bound, or that gives itself without an object -/
theorem smGet_wrong1 : ¬WrLaw { wrFns with smGet := fun N c o t => cmGet_ N c o t } := by refuteH smGet (w0 (some 20)) 1 20 none none (some 30) none []
theorem smGet_wrong2 : ¬WrLaw { wrFns with smGet := fun N c o t => if o.isNone = true then return c else smGet_ N c o t } := by refuteH smGet (w0 (some 20)) 1 20 none none none (some 50) []
theorem smGet_wrong3 : ¬WrLaw { wrFns with smGet := fun _ c _ _ => return c } := by refuteH smGet (w0 (some 20)) 1 20 none none (some 30) none []
/-- The keywords or the arguments are dropped, or the object is an argument. -/
theorem smCall_wrong1 : ¬WrLaw { wrFns with smCall := fun N c a _ => smCall_ N c a none } := by refuteH smCall (w0 (some 20)) 1 20 none (some 61) none none [30]
theorem smCall_wrong2 : ¬WrLaw { wrFns with smCall := fun N c _ k => smCall_ N c [] k } := by refuteH smCall (w0 (some 20)) 1 20 none (some 61) none none [30]
theorem smCall_wrong3 : ¬WrLaw { wrFns with smCall := fun N c a k => smCall_ N c (c :: a) k } := by refuteH smCall (w0 (some 20)) 1 20 none (some 61) none none [30]
/-- The object itself -/
theorem cmFunc_wrong1 : ¬WrLaw { wrFns with cmFunc := fun _ c => return c } := by refuteH cmFunc (w0 (some 20)) 1 20 none none none none []
theorem smFunc_wrong1 : ¬WrLaw { wrFns with smFunc := fun _ c => return c } := by refuteH smFunc (w0 (some 20)) 1 20 none none none none []
/-- None -/
theorem cmFunc_wrong2 : ¬WrLaw { wrFns with cmFunc := fun N _ => return N.none } := by refuteH cmFunc (w0 (some 20)) 1 20 none none none none []
theorem smFunc_wrong2 : ¬WrLaw { wrFns with smFunc := fun N _ => return N.none } := by refuteH smFunc (w0 (some 20)) 1 20 none none none none []
/-- A bound method -/
theorem cmFunc_wrong3 : ¬WrLaw { wrFns with cmFunc := fun N c => cmGet_ N c (some c) none } := by refuteH cmFunc (w0 (some 20)) 1 20 none none none none []
theorem smFunc_wrong3 : ¬WrLaw { wrFns with smFunc := fun N c => cmGet_ N c (some c) none } := by refuteH smFunc (w0 (some 20)) 1 20 none none none none []

/-! ### The twins -/
theorem smallW_optional : Optional smallW := fun x a s => by
  simp only [smallW, recW]
  by_cases h : x = 90 <;> by_cases h1 : x = 21 <;> by_cases h2 : x = 22 <;> have h' : (90 = x) = (x = 90) := propext eq_comm <;> simp_all
/-- A static method that is bound -/
theorem wrTwin_wrong1 : ¬WrTwinLaw { wrFns with smGet := fun N c o t => cmGet_ N c o t } := by
  exact fun q => no_law (s := w0 (some 20)) (wrTwinLaws _ _ _ smallW (fun _ _ s => (.ok (), s)) (w0 (some 20)) 1 20 30 50 [] none smallW_optional).smGet 9 (by decide +kernel) (q _ _ _ smallW (fun _ _ s => (.ok (), s)) (w0 (some 20)) 1 20 30 50 [] none smallW_optional).smGet
/-- A second `__init__` copies again. -/
theorem wrTwin_wrong2 : ¬WrTwinLaw { wrFns with smInit := fun N _ c a _ => match a with | f :: _ => again_ N c f | [] => return () } := by
  exact fun q => no_law (s := w0 (some 20)) ((wrTwinLaws _ _ _ smallW (fun _ _ s => (.ok (), s)) (w0 (some 20)) 1 20 30 50 [] none smallW_optional).smAgain rfl) 9 (by decide +kernel) ((q _ _ _ smallW (fun _ _ s => (.ok (), s)) (w0 (some 20)) 1 20 30 50 [] none smallW_optional).smAgain rfl)
/-- The type is dropped. -/
theorem wrTwin_wrong3 : ¬WrTwinLaw { wrFns with cmGet := fun N c o _ => cmGet_ N c o none } := by
  exact fun q => no_law (s := w0 (some 20)) ((wrTwinLaws _ _ _ smallW (fun _ _ s => (.ok (), s)) (w0 (some 20)) 1 20 30 50 [] none smallW_optional).cmGet rfl rfl (.inl (by decide))) 9 (by decide +kernel) ((q _ _ _ smallW (fun _ _ s => (.ok (), s)) (w0 (some 20)) 1 20 30 50 [] none smallW_optional).cmGet rfl rfl (.inl (by decide)))
/-- `__doc__` is not copied. -/
theorem wrTwin_wrong4 : ¬WrTwinLaw { wrFns with smInit := fun N _ c a k => smInit_ { N with optAttr := fun x n s => if n = "__doc__" then (.ok none, s) else N.optAttr x n s } c a k } := by
  intro q
  have h := (q _ _ _ smallW (fun _ _ s => (.ok (), s)) (w0 none) 1 20 30 50 [] none smallW_optional).smInit nofun
  have g := (wrTwinLaws _ _ _ smallW (fun _ _ s => (.ok (), s)) (w0 none) 1 20 30 50 [] none smallW_optional).smInit nofun
  exact no_law (s := w0 none) (p := pyInit smallW (fun _ _ s => (.ok (), s)) 1 20) (q := (smInit_ { smallW with optAttr := fun x n s => if n = "__doc__" then (.ok none, s) else smallW.optAttr x n s } 1 [20] none >>= fun _ => pyRest smallW (fun _ _ s => (.ok (), s)) 1 20)) (fun _ => Iff.rfl) 9 (by decide +kernel) fun y => ((h y).symm.trans gives_bind.symm)
end PyLean.CoreLibs.Fnc
