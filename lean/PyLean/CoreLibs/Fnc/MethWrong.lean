import PyLean.CoreLibs.Fnc.Meth

/-! Functions that a person could write in the place of those of Fnc/Meth.lean, and that the laws refuse -/

namespace PyLean.CoreLibs.Fnc.Mt

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Mobj

def recM (f : String) (l : List Nat) (r : Except Nat α) : Op Nat (List (String × List Nat)) α := fun s => (r, s ++ [(f, l)])
/-- 0 is None; 10 to 29 are str, 30 to 39 functions, 40 to 49 methods, 50 to 59 instancemethods, 60 to 69 types, 80 to 82 attributes of the types; the function 33 raises. -/
def small : MtEnv Nat Nat (List (String × List Nat)) where
  none := 0
  true_ := 1
  false_ := 2
  notImplemented := 3
  str := fun t => if t = "__name__" then 10 else if t = "__qualname__" then 11 else if t = "__doc__" then 12 else if t = "_C__x" then 13 else if t = "_D__x" then 14 else 15
  file := "c.c"
  isAttrErr := fun e => e = 4
  isStr := fun x => 10 ≤ x ∧ x < 30
  strText := fun x => if x = 20 then "__x" else if x = 21 then "f" else s!"s{x}"
  callable := fun x => 30 ≤ x ∧ x < 40 ∨ x = 54
  isMethod := fun x => 40 ≤ x ∧ x < 50
  isInstance := fun x => 50 ≤ x ∧ x < 60
  isType := fun x => 60 ≤ x ∧ x < 70
  imFunc := fun x => if x = 40 then 30 else if x = 43 then 33 else if x = 44 then 34 else 31
  imSelf := fun x => if x = 42 then 60 else 70
  func := fun x => x - 20
  newMethod := fun f o s => (47, s ++ [("method", [f, o])])
  newInstance := fun f s => (57, s ++ [("instancemethod", [f])])
  tuple := fun l s => (92 + s.length, s ++ [("tuple", l)])
  typeOf := fun x _ => if x = 70 then 61 else if x = 60 then 62 else 63
  className := fun x _ => if x = 60 then "C" else if x = 61 then "__D" else "type"
  address := fun x => s!"0x{x}"
  lookup := fun _ n _ => if n = 23 then some 80 else if n = 24 then some 81 else if n = 25 then some 82 else none
  hasGet := fun d _ => d ≠ 81
  get := fun d m t => recM "get" [d, m, t] (if d = 82 then .error 9 else .ok 5)
  getAttr := fun f n => recM "getattr" [f, n] (if f = 33 then .error 7 else .ok (if n = 10 then (if f = 31 then 20 else 21) else if n = 11 then 16 else 6))
  optAttr := fun f n => recM "optattr" [f, n] (if f = 34 then .ok (some (if n = 11 then 5 else 21)) else .ok (some (n + 7)))
  repr := fun x => recM "repr" [x] (.ok s!"r{x}")
  eq := fun a b => recM "eq" [a, b] (if b = 33 then .error 7 else .ok (a = b))
  builtin := fun _ => recM "builtin" [] (.ok 8)
  vectorcall := fun f l kw => recM "vectorcall" (f :: l ++ kw.map (·.2)) (.ok 5)
  call := fun f a k => recM "call" ([f, a] ++ k.toList) (.ok 5)

/-- The object -/
theorem methodFunction_wrong1 : ¬MtLaw { mtFns with methodFunction := fun N m => if N.isMethod m = false then badCall_ N 29 else return N.imSelf m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [] [] .eq).methodFunction 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [] [] .eq).methodFunction
/-- No check -/
theorem methodFunction_wrong2 : ¬MtLaw { mtFns with methodFunction := fun N m => return N.imFunc m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 0 none none [] [] .eq).methodFunction 12 (by decide +kernel) (q _ _ _ small [] 50 0 none none [] [] .eq).methodFunction
/-- The function of an instancemethod too -/
theorem methodFunction_wrong3 : ¬MtLaw { mtFns with methodFunction := fun N m => if N.isInstance m = true then return N.func m else methodFunction_ N m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 0 none none [] [] .eq).methodFunction 12 (by decide +kernel) (q _ _ _ small [] 50 0 none none [] [] .eq).methodFunction
/-- The function -/
theorem methodSelf_wrong1 : ¬MtLaw { mtFns with methodSelf := fun N m => if N.isMethod m = false then badCall_ N 39 else return N.imFunc m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [] [] .eq).methodSelf 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [] [] .eq).methodSelf
/-- No check -/
theorem methodSelf_wrong2 : ¬MtLaw { mtFns with methodSelf := fun N m => return N.imSelf m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 0 none none [] [] .eq).methodSelf 12 (by decide +kernel) (q _ _ _ small [] 50 0 none none [] [] .eq).methodSelf
/-- TypeError for another object -/
theorem methodSelf_wrong3 : ¬MtLaw { mtFns with methodSelf := fun N m => if N.isMethod m = false then fail "TypeError" "bad argument to internal function" else return N.imSelf m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 0 none none [] [] .eq).methodSelf 12 (by decide +kernel) (q _ _ _ small [] 50 0 none none [] [] .eq).methodSelf
/-- The object is dropped -/
theorem methodCall_wrong1 : ¬MtLaw { mtFns with methodCall := fun N m args kw => op (N.vectorcall (N.imFunc m) args kw) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [5] [] .eq).methodCall 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [5] [] .eq).methodCall
/-- The object comes last -/
theorem methodCall_wrong2 : ¬MtLaw { mtFns with methodCall := fun N m args kw => op (N.vectorcall (N.imFunc m) (args ++ [N.imSelf m]) kw) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [5] [] .eq).methodCall 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [5] [] .eq).methodCall
/-- The keywords are dropped -/
theorem methodCall_wrong3 : ¬MtLaw { mtFns with methodCall := fun N m args _ => methodCall_ N m args [] } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [] [("k", 5)] .eq).methodCall 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [] [("k", 5)] .eq).methodCall
/-- NULL is None -/
theorem methodNew_wrong1 : ¬MtLaw { mtFns with methodNew := fun N f o => make (N.newMethod f (o.getD N.none)) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [] [] .eq).methodNew 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [] [] .eq).methodNew
/-- The two exchanged -/
theorem methodNew_wrong2 : ¬MtLaw { mtFns with methodNew := fun N f o => match o with | none => badCall_ N 68 | some o => make (N.newMethod o f) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 30 0 (some 70) none [] [] .eq).methodNew 12 (by decide +kernel) (q _ _ _ small [] 30 0 (some 70) none [] [] .eq).methodNew
/-- None is refused -/
theorem methodNew_wrong3 : ¬MtLaw { mtFns with methodNew := fun N f o => if (o.map N.isType) = some true then badCall_ N 68 else methodNew_ N f o } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 30 0 (some 60) none [] [] .eq).methodNew 12 (by decide +kernel) (q _ _ _ small [] 30 0 (some 60) none [] [] .eq).methodNew
/-- A private name stays -/
theorem reduce_wrong1 : ¬MtLaw { mtFns with reduce := fun N m => reduce_ { N with isStr := fun _ => false } m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 41 0 none none [] [] .eq).reduce 12 (by decide +kernel) (q _ _ _ small [] 41 0 none none [] [] .eq).reduce
/-- The class of the class -/
theorem reduce_wrong2 : ¬MtLaw { mtFns with reduce := fun N m => reduce_ { N with isType := fun _ => false } m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 42 0 none none [] [] .eq).reduce 12 (by decide +kernel) (q _ _ _ small [] 42 0 none none [] [] .eq).reduce
/-- Each name is private -/
theorem reduce_wrong3 : ¬MtLaw { mtFns with reduce := fun N m => do let n ← op (N.getAttr (N.imFunc m) (N.str "__name__")); let g ← op (N.builtin "getattr"); let p ← make (N.tuple [N.imSelf m, N.str ("_C" ++ N.strText n)]); make (N.tuple [g, p]) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [] [] .eq).reduce 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [] [] .eq).reduce
/-- `__qualname__` -/
theorem reduce_wrong4 : ¬MtLaw { mtFns with reduce := fun N m => reduce_ { N with getAttr := fun f _ => N.getAttr f (N.str "__qualname__") } m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [] [] .eq).reduce 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [] [] .eq).reduce
/-- The function for the object -/
theorem reduce_wrong5 : ¬MtLaw { mtFns with reduce := fun N m => reduce_ { N with imSelf := N.imFunc } m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [] [] .eq).reduce 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [] [] .eq).reduce
/-- The underscores of the class stay -/
theorem reduce_wrong6 : ¬MtLaw { mtFns with reduce := fun N m => reduce_ { N with className := fun c s => "x" ++ N.className c s } m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 41 0 none none [] [] .eq).reduce 12 (by decide +kernel) (q _ _ _ small [] 41 0 none none [] [] .eq).reduce
/-- None for an exception -/
theorem methodDoc_wrong1 : ¬MtLaw { mtFns with methodDoc := fun N m => do match ← try_ (N.getAttr (N.imFunc m) (N.str "__doc__")) with | .ok v => return v | .error _ => return N.none } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 43 0 none none [] [] .eq).methodDoc 12 (by decide +kernel) (q _ _ _ small [] 43 0 none none [] [] .eq).methodDoc
/-- The doc of the object -/
theorem methodDoc_wrong2 : ¬MtLaw { mtFns with methodDoc := fun N m => op (N.getAttr (N.imSelf m) (N.str "__doc__")) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [] [] .eq).methodDoc 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [] [] .eq).methodDoc
/-- Only the function is asked -/
theorem methodAttr_wrong1 : ¬MtLaw { mtFns with methodAttr := fun N m n => op (N.getAttr (N.imFunc m) n) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 23 none none [] [] .eq).methodAttr 12 (by decide +kernel) (q _ _ _ small [] 40 23 none none [] [] .eq).methodAttr
/-- The type comes last -/
theorem methodAttr_wrong2 : ¬MtLaw { mtFns with methodAttr := fun N m n => do match ← try_ (N.getAttr (N.imFunc m) n) with | .ok v => return v | .error _ => methodAttr_ N m n } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 24 none none [] [] .eq).methodAttr 12 (by decide +kernel) (q _ _ _ small [] 40 24 none none [] [] .eq).methodAttr
/-- A descriptor is not bound -/
theorem methodAttr_wrong3 : ¬MtLaw { mtFns with methodAttr := fun N m n => methodAttr_ { N with hasGet := fun _ _ => false } m n } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 23 none none [] [] .eq).methodAttr 12 (by decide +kernel) (q _ _ _ small [] 40 23 none none [] [] .eq).methodAttr
/-- The function is not asked -/
theorem methodAttr_wrong4 : ¬MtLaw { mtFns with methodAttr := fun N m n => withS fun s => if (N.lookup (N.typeOf m s) n s).isNone = true then fail "AttributeError" "" else methodAttr_ N m n } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 21 none none [] [] .eq).methodAttr 12 (by decide +kernel) (q _ _ _ small [] 40 21 none none [] [] .eq).methodAttr
/-- Only `__name__` -/
theorem methodRepr_wrong1 : ¬MtLaw { mtFns with methodRepr := fun N m => methodRepr_ { N with optAttr := fun f _ => N.optAttr f (N.str "__name__") } m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [] [] .eq).methodRepr 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [] [] .eq).methodRepr
/-- The `__name__` for a `__qualname__` that is no str -/
theorem methodRepr_wrong2 : ¬MtLaw { mtFns with methodRepr := fun N m => methodRepr_ { N with optAttr := fun f n s => match N.optAttr f n s with | (.ok (some v), s) => (.ok (if N.isStr v = true then some v else none), s) | r => r } m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 44 0 none none [] [] .eq).methodRepr 12 (by decide +kernel) (q _ _ _ small [] 44 0 none none [] [] .eq).methodRepr
/-- The repr() of the function -/
theorem methodRepr_wrong3 : ¬MtLaw { mtFns with methodRepr := fun N m => methodRepr_ { N with imSelf := N.imFunc } m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [] [] .eq).methodRepr 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [] [] .eq).methodRepr
/-- No question mark -/
theorem methodRepr_wrong4 : ¬MtLaw { mtFns with methodRepr := fun N m => methodRepr_ { N with isStr := fun _ => true } m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 44 0 none none [] [] .eq).methodRepr 12 (by decide +kernel) (q _ _ _ small [] 44 0 none none [] [] .eq).methodRepr
/-- Bound to the new object -/
theorem methodGet_wrong1 : ¬MtLaw { mtFns with methodGet := fun N m o _ => match o with | none => return m | some o => make (N.newMethod (N.imFunc m) o) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 (some 70) none [] [] .eq).methodGet 12 (by decide +kernel) (q _ _ _ small [] 40 0 (some 70) none [] [] .eq).methodGet
/-- The function without an object -/
theorem methodGet_wrong2 : ¬MtLaw { mtFns with methodGet := fun N m o _ => match o with | none => return N.imFunc m | some _ => return m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [] [] .eq).methodGet 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [] [] .eq).methodGet
/-- A method of the method -/
theorem methodGet_wrong3 : ¬MtLaw { mtFns with methodGet := fun N m o _ => match o with | none => return m | some o => make (N.newMethod m o) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 (some 70) none [] [] .eq).methodGet 12 (by decide +kernel) (q _ _ _ small [] 40 0 (some 70) none [] [] .eq).methodGet
/-- The function itself -/
theorem instNew_wrong1 : ¬MtLaw { mtFns with instNew := fun _ f => return f } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 30 0 none none [] [] .eq).instNew 12 (by decide +kernel) (q _ _ _ small [] 30 0 none none [] [] .eq).instNew
/-- A method -/
theorem instNew_wrong2 : ¬MtLaw { mtFns with instNew := fun N f => make (N.newMethod f N.none) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 30 0 none none [] [] .eq).instNew 12 (by decide +kernel) (q _ _ _ small [] 30 0 none none [] [] .eq).instNew
/-- Only for what can be called -/
theorem instNew_wrong3 : ¬MtLaw { mtFns with instNew := fun N f => instNewImpl_ N f } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 70 0 none none [] [] .eq).instNew 12 (by decide +kernel) (q _ _ _ small [] 70 0 none none [] [] .eq).instNew
/-- No check -/
theorem instFunction_wrong1 : ¬MtLaw { mtFns with instFunction := fun N m => return N.func m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [] [] .eq).instFunction 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [] [] .eq).instFunction
/-- The one of a method too -/
theorem instFunction_wrong2 : ¬MtLaw { mtFns with instFunction := fun N m => if N.isMethod m = true then return N.imFunc m else instFunction_ N m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [] [] .eq).instFunction 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [] [] .eq).instFunction
/-- The object -/
theorem instFunction_wrong3 : ¬MtLaw { mtFns with instFunction := fun _ m => return m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 0 none none [] [] .eq).instFunction 12 (by decide +kernel) (q _ _ _ small [] 50 0 none none [] [] .eq).instFunction
/-- None for an exception -/
theorem instDoc_wrong1 : ¬MtLaw { mtFns with instDoc := fun N m => do match ← try_ (N.getAttr (N.func m) (N.str "__doc__")) with | .ok v => return v | .error _ => return N.none } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 53 0 none none [] [] .eq).instDoc 12 (by decide +kernel) (q _ _ _ small [] 53 0 none none [] [] .eq).instDoc
/-- `__name__` -/
theorem instDoc_wrong2 : ¬MtLaw { mtFns with instDoc := fun N m => op (N.getAttr (N.func m) (N.str "__name__")) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 0 none none [] [] .eq).instDoc 12 (by decide +kernel) (q _ _ _ small [] 50 0 none none [] [] .eq).instDoc
/-- Only the function is asked -/
theorem instAttr_wrong1 : ¬MtLaw { mtFns with instAttr := fun N m n => op (N.getAttr (N.func m) n) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 23 none none [] [] .eq).instAttr 12 (by decide +kernel) (q _ _ _ small [] 50 23 none none [] [] .eq).instAttr
/-- A descriptor is not bound -/
theorem instAttr_wrong2 : ¬MtLaw { mtFns with instAttr := fun N m n => instAttr_ { N with hasGet := fun _ _ => false } m n } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 23 none none [] [] .eq).instAttr 12 (by decide +kernel) (q _ _ _ small [] 50 23 none none [] [] .eq).instAttr
/-- An exception of a descriptor asks the function -/
theorem instAttr_wrong3 : ¬MtLaw { mtFns with instAttr := fun N m n => do match ← try_ (fun s => ((L.run (instAttr_ N m n) 5 s).elim (.ok N.none, s) fun | (.ok v, s) => (.ok v, s) | (.error (.out e), s) => (.error e, s) | (_, s) => (.ok N.none, s))) with | .ok v => return v | .error _ => op (N.getAttr (N.func m) n) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 25 none none [] [] .eq).instAttr 12 (by decide +kernel) (q _ _ _ small [] 50 25 none none [] [] .eq).instAttr
/-- The keywords are dropped -/
theorem instCall_wrong1 : ¬MtLaw { mtFns with instCall := fun N m a _ => instCall_ N m a none } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 90 (some 91) none [] [] .eq).instCall 12 (by decide +kernel) (q _ _ _ small [] 50 90 (some 91) none [] [] .eq).instCall
/-- The object is an argument -/
theorem instCall_wrong2 : ¬MtLaw { mtFns with instCall := fun N m _ kw => op (N.call (N.func m) m kw) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 90 none none [] [] .eq).instCall 12 (by decide +kernel) (q _ _ _ small [] 50 90 none none [] [] .eq).instCall
/-- The keywords that are left out are an empty dict -/
theorem instCall_wrong3 : ¬MtLaw { mtFns with instCall := fun N m a kw => op (N.call (N.func m) a (some (kw.getD N.none))) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 90 none none [] [] .eq).instCall 12 (by decide +kernel) (q _ _ _ small [] 50 90 none none [] [] .eq).instCall
/-- The instancemethod without an object -/
theorem instGet_wrong1 : ¬MtLaw { mtFns with instGet := fun N m o _ => match o with | none => return m | some o => make (N.newMethod (N.func m) o) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 0 none none [] [] .eq).instGet 12 (by decide +kernel) (q _ _ _ small [] 50 0 none none [] [] .eq).instGet
/-- None leaves it unbound -/
theorem instGet_wrong2 : ¬MtLaw { mtFns with instGet := fun N m o _ => match o with | none => return N.func m | some o => if N.isType o = true then return N.func m else make (N.newMethod (N.func m) o) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 0 (some 60) none [] [] .eq).instGet 12 (by decide +kernel) (q _ _ _ small [] 50 0 (some 60) none [] [] .eq).instGet
/-- Bound to the type -/
theorem instGet_wrong3 : ¬MtLaw { mtFns with instGet := fun N m o t => match o with | none => return N.func m | some o => make (N.newMethod (N.func m) (t.getD o)) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 0 (some 70) (some 60) [] [] .eq).instGet 12 (by decide +kernel) (q _ _ _ small [] 50 0 (some 70) (some 60) [] [] .eq).instGet
/-- The instancemethod is bound, not the function -/
theorem instGet_wrong4 : ¬MtLaw { mtFns with instGet := fun N m o _ => match o with | none => return N.func m | some o => make (N.newMethod m o) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 0 (some 70) none [] [] .eq).instGet 12 (by decide +kernel) (q _ _ _ small [] 50 0 (some 70) none [] [] .eq).instGet
/-- `!=` is `==` -/
theorem instCompare_wrong1 : ¬MtLaw { mtFns with instCompare := fun N a b c => instCompare_ N a b (if c = .ne then .eq else c) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 50 none none [] [] .ne).instCompare 12 (by decide +kernel) (q _ _ _ small [] 50 50 none none [] [] .ne).instCompare
/-- False for another object -/
theorem instCompare_wrong2 : ¬MtLaw { mtFns with instCompare := fun N a b c => if N.isInstance b = false then return N.false_ else instCompare_ N a b c } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 40 none none [] [] .eq).instCompare 12 (by decide +kernel) (q _ _ _ small [] 50 40 none none [] [] .eq).instCompare
/-- `<` of the functions -/
theorem instCompare_wrong3 : ¬MtLaw { mtFns with instCompare := fun N a b c => instCompare_ N a b (if c = .lt then .ne else c) } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 51 none none [] [] .lt).instCompare 12 (by decide +kernel) (q _ _ _ small [] 50 51 none none [] [] .lt).instCompare
/-- An exception is False -/
theorem instCompare_wrong4 : ¬MtLaw { mtFns with instCompare := fun N a b c => instCompare_ { N with eq := fun a b s => match N.eq a b s with | (.error _, s) => (.ok false, s) | r => r } a b c } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 53 none none [] [] .eq).instCompare 12 (by decide +kernel) (q _ _ _ small [] 50 53 none none [] [] .eq).instCompare
/-- `__qualname__` -/
theorem instRepr_wrong1 : ¬MtLaw { mtFns with instRepr := fun N m => instRepr_ { N with optAttr := fun f _ => N.optAttr f (N.str "__qualname__") } m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 0 none none [] [] .eq).instRepr 12 (by decide +kernel) (q _ _ _ small [] 50 0 none none [] [] .eq).instRepr
/-- No address -/
theorem instRepr_wrong2 : ¬MtLaw { mtFns with instRepr := fun N m => instRepr_ { N with address := fun _ => "" } m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 50 0 none none [] [] .eq).instRepr 12 (by decide +kernel) (q _ _ _ small [] 50 0 none none [] [] .eq).instRepr
/-- The first line for another object -/
theorem instRepr_wrong3 : ¬MtLaw { mtFns with instRepr := fun N m => if N.isInstance m = false then badCall_ N 361 else instRepr_ N m } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 40 0 none none [] [] .eq).instRepr 12 (by decide +kernel) (q _ _ _ small [] 40 0 none none [] [] .eq).instRepr
/-- No check -/
theorem instNewImpl_wrong1 : ¬MtLaw { mtFns with instNewImpl := fun N f => instNew_ N f } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 70 0 none none [] [] .eq).instNewImpl 12 (by decide +kernel) (q _ _ _ small [] 70 0 none none [] [] .eq).instNewImpl
/-- The other text -/
theorem instNewImpl_wrong2 : ¬MtLaw { mtFns with instNewImpl := fun N f => if N.callable f = false then fail "TypeError" "argument must be callable" else instNew_ N f } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 70 0 none none [] [] .eq).instNewImpl 12 (by decide +kernel) (q _ _ _ small [] 70 0 none none [] [] .eq).instNewImpl
/-- An instancemethod is given back -/
theorem instNewImpl_wrong3 : ¬MtLaw { mtFns with instNewImpl := fun N f => if N.isInstance f = true then return f else instNewImpl_ N f } := by
  exact fun q => no_law (s := []) (mtLaws _ _ _ small [] 54 0 none none [] [] .eq).instNewImpl 12 (by decide +kernel) (q _ _ _ small [] 54 0 none none [] [] .eq).instNewImpl
/-- The object is dropped -/
theorem twin_wrong1 : ¬TwLaw { twFns with call := fun N m args kw => op (N.vectorcall (N.imFunc m) args kw) } := by
  exact fun q => no_law (s := []) (fun y => (((twLaws _ _ _ small (fun _ _ => 4) [] 40 0 70 none [5] []).call y ).symm)) 12 (by decide +kernel) fun y => (((q _ _ _ small (fun _ _ => 4) [] 40 0 70 none [5] []).call y ).symm)
/-- The instancemethod itself is bound -/
theorem twin_wrong2 : ¬TwLaw { twFns with inst := fun N m o _ => match o with | none => return N.func m | some o => make (N.newMethod m o) } := by
  exact fun q => no_law (s := []) (fun y => (((twLaws _ _ _ small (fun _ _ => 4) [] 50 0 70 none [] []).bind (by decide) y ).symm)) 12 (by decide +kernel) fun y => (((q _ _ _ small (fun _ _ => 4) [] 50 0 70 none [] []).bind (by decide) y ).symm)
/-- None leaves an instancemethod unbound -/
theorem twin_wrong3 : ¬TwLaw { twFns with inst := fun N m _ _ => return N.func m } := by
  exact fun q => no_law (s := []) (fun y => (((twLaws _ _ _ small (fun _ _ => 4) [] 50 0 70 none [] []).bind (by decide) y ).symm)) 12 (by decide +kernel) fun y => (((q _ _ _ small (fun _ _ => 4) [] 50 0 70 none [] []).bind (by decide) y ).symm)
/-- Only the function is asked -/
theorem twin_wrong4 : ¬TwLaw { twFns with attr := fun N m _ => op (N.getAttr (N.imFunc m) (N.str "__name__")) } := by
  exact fun q => no_law (s := []) (fun y => (((twLaws _ _ _ small (fun _ _ => 4) [] 40 0 70 none [] []).same (by decide) (by decide) (by intro d h; cases h) y ).symm)) 12 (by decide +kernel) fun y => (((q _ _ _ small (fun _ _ => 4) [] 40 0 70 none [] []).same (by decide) (by decide) (by intro d h; cases h) y ).symm)
end PyLean.CoreLibs.Fnc.Mt
