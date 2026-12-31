import PyLean.CoreLibs.Dsc.DescrLaws
import PyLean.CoreLibs.Blt.EnvWrong

/-! Functions that a person could write in the place of those of Dsc/Descr.lean, and that the laws refuse -/

namespace PyLean.CoreLibs.Dsc

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Mobj

/-- An outside over numbers that writes every call to the log; 90 as an argument raises, and `frame` false means that calls are nested too deeply. The descriptor d has the class 50 + d; 50 is object. d_name is 40 with the text 'f', but no str for 3 and NULL for 4. The flags of 1 are 0, of 2 all that this file asks for. The objects 10 to 19 are of the class 51, 20 to 29 of 52, a subclass of it, 30 to 39 of 60. The descriptor 5 has d_qualname 80; the class 56 raises for `__qualname__`, 57 has none that is a str. 100 + d is a method-wrapper with d and 11. 70 is an empty dict, 71 one with an entry. -/
def smallDs : DsEnv Nat Nat Lg where
  none := 0
  objectT := 50
  dType := (50 + ·)
  dName := fun d => if d = 3 then some 41 else if d = 4 then none else some 40
  dMethod := fun d => ⟨"f", 7, if d = 2 then 0x200 else 0, some "doc"⟩
  dMember := fun d => ⟨"f", 6, 16, if d = 2 then 2 else 0, if d = 2 then some "doc" else none⟩
  dGetset := fun d => ⟨"f", if d = 2 then none else some 5, if d = 2 then none else some 6, if d = 2 then some "doc" else none, 9⟩
  dBase := fun d => ⟨"g", 8, if d = 2 then 1 else 0, some "doc"⟩
  dWrapped := fun _ => 12
  qual := fun d _ => if d = 5 then some 80 else none
  setQual := fun d q s => { s with log := s.log ++ [("store", d :: q.toList)] }
  wDescr := (· - 100)
  wSelf := fun _ => 11
  chars := fun x => if x = 40 then some "f" else if x = 41 ∨ x = 0 then none else some "T"
  typeOf := fun x _ => if x < 20 then 51 else if x < 30 then 52 else 60
  tpName := fun t _ => s!"C{t}"
  isType := fun t => 50 ≤ t ∧ t < 70
  isSubtype := fun a b _ => a = b ∨ a = 52 ∧ b = 51
  hasSet := fun t _ => t = 51
  isDict := fun x => x = 70 ∨ x = 71
  dictLen := fun x _ => x - 70
  address := (· + 1000)
  newCMethod := fun _ o c => rec1 "method" (o :: c.toList) 81
  audit := fun _ x _ => rec1 "audit" [x] ()
  memberGet := fun x _ => rec1 "get" [x] 82
  memberSet := fun x _ v => rec1 "set" (x :: v.toList) ()
  callGet := fun f x c => rec1 "getter" [f, x, c] 83
  callSet := fun f x v c => rec1 "setter" (f :: x :: c :: v.toList) ()
  functionStr := fun f => rec1 "text" [f] "C.f()"
  enter := fun s => if s.frame then (.ok (), s) else (.error 4, s)
  callVar := fun f x l => rec1 "var" (f :: x :: l) 84
  callVarKw := fun f x l k => rec1 (if k.isNone then "var NULL" else "var dict") (f :: x :: l ++ (k.getD []).map (·.2)) 85
  callFast := fun f x l => rec1 "fast" (f :: x :: l) 86
  callFastKw := fun f x l k => rec1 "fast names" (f :: x :: l ++ (k.getD []).map (·.2)) 87
  callMethod := fun f x c l k => rec1 "class" (f :: x :: c :: l ++ (k.getD []).map (·.2)) 88
  callOne := fun f x a => rec1 "one" (f :: x :: a.toList) 89
  callObj := fun f l k => rec1 "call" (f :: l ++ k.toList) 91
  callWrap := fun f x l w => rec1 "wrap" (f :: x :: w :: l) 92
  callWrapKw := fun f x l w k => rec1 "wrap names" (f :: x :: w :: l ++ k.toList) 93
  internalDoc := fun n d => rec1 (n ++ d.getD "") [] 94
  textSignature := fun n d f => rec1 (n ++ d.getD "") [f] 95
  fromC := fun t => rec1 t [] 96
  intern := fun t => rec1 t [] 40
  getAttr := fun t _ s => if t = 56 then (.error 3, s) else rec1 "qualname" [t] (if t = 57 then 0 else 42) s
  str := fun x => rec1 "str" [x] (if x = 40 then "f" else "T")
  newStr := fun t s => (97, { s with log := s.log ++ [(t, [])] })
  newDescr := fun b t n s => (98, { s with log := s.log ++ [(match b with | .method _ .varargs => "varargs" | .method _ .varargsKw => "varargs names" | .method _ .fast => "fast" | .method _ _ => "other" | .classMethod _ => "class method" | .member _ => "member" | .getset _ => "getset" | .wrapper _ _ => "wrapper", [t, n])] })
  newWrapper := fun d x s => (99, { s with log := s.log ++ [("wrapper", [d, x])] })
theorem s1n : Shown smallDs 1 "f" := .inl ⟨40, rfl, rfl⟩
theorem s2n : Shown smallDs 2 "f" := .inl ⟨40, rfl, rfl⟩
theorem s0n : Shown smallDs 0 "f" := .inl ⟨40, rfl, rfl⟩
theorem s3n : Shown smallDs 3 "?" := .inr ⟨fun _ e => by cases e; rfl, rfl⟩
theorem s4n : Shown smallDs 4 "?" := .inr ⟨nofun, rfl⟩

macro "refuteGet" h:ident p:ident x:term:max o:term:max t:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (getLaws _ _ _ smallDs s0 _ $x _ "k" $o $t $h).$p 9 (by decide +kernel) (q _ _ _ smallDs s0 _ $x _ "k" $o $t $h).$p)
/-- d_name is given whatever it is -/
theorem descrName_wrong1 : ¬GetLaw { getFns with name := fun N d => N.dName d } := fun q => absurd ((q _ _ _ smallDs s0 3 0 "?" "k" none none s3n).name.2 fun _ e => by cases e; rfl) (by decide)
/-- There is never a name -/
theorem descrName_wrong2 : ¬GetLaw { getFns with name := fun _ _ => none } := fun q => absurd ((q _ _ _ smallDs s0 1 0 "f" "k" none none s1n).name.1 40 "f" rfl rfl) (by decide)
/-- The class object is named too -/
theorem descrRepr_wrong1 : ¬GetLaw { getFns with descrRepr := fun N _ d k => withS fun s => return s!"<{k} '{shown N (descrName_ N d)}' of '{N.tpName (N.dType d) s}' objects>" } := by refuteGet s0n descrRepr 0 none none
/-- The class is never named -/
theorem descrRepr_wrong2 : ¬GetLaw { getFns with descrRepr := fun N _ d k => return s!"<{k} '{shown N (descrName_ N d)}'>" } := by refuteGet s1n descrRepr 0 none none
/-- No '?' for a missing name -/
theorem descrRepr_wrong3 : ¬GetLaw { getFns with descrRepr := fun N _ d k => match N.dName d with | none => fail "AttributeError" "__name__" | some _ => descrRepr_ N d k } := by refuteGet s4n descrRepr 0 none none
theorem methodRepr_wrong : ¬GetLaw { getFns with repr1 := fun N _ d => descrRepr_ N d "function" } := by refuteGet s1n repr1 0 none none
theorem memberRepr_wrong : ¬GetLaw { getFns with repr2 := getsetRepr_ } := by refuteGet s1n repr2 0 none none
theorem getsetRepr_wrong : ¬GetLaw { getFns with repr3 := fun N _ d => descrRepr_ N d "getset" } := by refuteGet s1n repr3 0 none none
theorem wrapperdescrRepr_wrong : ¬GetLaw { getFns with repr4 := methodRepr_ } := by refuteGet s1n repr4 0 none none
/-- type is dropped, when there is an object -/
theorem classmethodGet_wrong1 : ¬GetLaw { getFns with classmethodGet := fun N d o t => classmethodGet_ N d o (if o.isSome = true then none else t) } := by refuteGet s1n classmethodGet 0 (some 10) (some 52)
/-- Any class will do -/
theorem classmethodGet_wrong2 : ¬GetLaw { getFns with classmethodGet := fun N d o t => classmethodGet_ { N with isSubtype := fun _ _ _ => true } d o t } := by refuteGet s1n classmethodGet 0 none (some 60)
/-- The method is bound to d_type -/
theorem classmethodGet_wrong3 : ¬GetLaw { getFns with classmethodGet := fun N d o t => classmethodGet_ { N with newCMethod := fun m _ c => N.newCMethod m (N.dType d) c } d o t } := by refuteGet s1n classmethodGet 0 none (some 52)
/-- What is no class is refused with the text for no class at all -/
theorem classmethodGet_wrong4 : ¬GetLaw { getFns with classmethodGet := fun N d o t => classmethodGet_ N d o (t.filter N.isType) } := by refuteGet s1n classmethodGet 0 none (some 5)
/-- Without an object an exception -/
theorem memberGet_wrong1 : ¬GetLaw { getFns with memberGet := fun N d o => match o with | none => fail "TypeError" "__get__(None, None) is invalid" | some _ => memberGet_ N d o } := by refuteGet s1n memberGet 0 none none
/-- No audit -/
theorem memberGet_wrong2 : ¬GetLaw { getFns with memberGet := fun N d o => memberGet_ { N with audit := fun _ _ _ s => (.ok (), s) } d o } := fun q => no_law (s := s0) (getLaws _ _ _ { smallDs with dType := fun _ => 51 } s0 2 0 "f" "k" (some 10) none (.inl ⟨40, rfl, rfl⟩)).memberGet 9 (by decide +kernel) (q _ _ _ { smallDs with dType := fun _ => 51 } s0 2 0 "f" "k" (some 10) none (.inl ⟨40, rfl, rfl⟩)).memberGet
/-- The type of the object is not checked -/
theorem memberGet_wrong3 : ¬GetLaw { getFns with memberGet := fun N d o => match o with | none => return d | some o => op (N.memberGet o (N.dMember d)) } := by refuteGet s1n memberGet 0 (some 30) none
/-- A missing getter gives None -/
theorem getsetGet_wrong1 : ¬GetLaw { getFns with getsetGet := fun N d o => match o with | none => return d | some o => do let _ ← descrCheck_ N d o; match (N.dGetset d).get with | none => return N.none | some g => op (N.callGet g o (N.dGetset d).closure) } := by refuteGet s2n getsetGet 0 (some 20) none
/-- The closure is dropped -/
theorem getsetGet_wrong2 : ¬GetLaw { getFns with getsetGet := fun N d o => getsetGet_ { N with callGet := fun f x _ => N.callGet f x 0 } d o } := by refuteGet s1n getsetGet 0 (some 10) none
theorem getsetGet_wrong3 : ¬GetLaw { getFns with getsetGet := fun N d o => getsetGet_ { N with isSubtype := fun _ _ _ => true } d o } := by refuteGet s1n getsetGet 0 (some 30) none
/-- Subclasses are refused -/
theorem setCheck_wrong1 : ¬GetLaw { getFns with setCheck := fun N d x v => withS fun s => if N.address (N.typeOf x s) = N.address (N.dType d) then return () else setCheck_ { N with isSubtype := fun _ _ _ => false } d x v } := by refuteGet s1n setCheck 20 none none
/-- Everything is accepted -/
theorem setCheck_wrong2 : ¬GetLaw { getFns with setCheck := fun _ _ _ _ => return () } := by refuteGet s1n setCheck 30 none none
/-- The value is what is checked -/
theorem setCheck_wrong3 : ¬GetLaw { getFns with setCheck := fun N d x v => setCheck_ N d (v.getD x) none } := by refuteGet s1n setCheck 10 (some 30) none
/-- A deletion stores None -/
theorem memberSet_wrong1 : ¬GetLaw { getFns with memberSet := fun N d x v => memberSet_ N d x (some (v.getD N.none)) } := by refuteGet s1n memberSet 10 none none
theorem memberSet_wrong2 : ¬GetLaw { getFns with memberSet := fun N d x v => op (N.memberSet x (N.dMember d) v) } := by refuteGet s1n memberSet 30 none none
/-- Nothing can be deleted -/
theorem memberSet_wrong3 : ¬GetLaw { getFns with memberSet := fun N d x v => match v with | none => fail "TypeError" "can't delete attribute" | some _ => memberSet_ N d x v } := by refuteGet s1n memberSet 10 none none
/-- Without a setter nothing is done -/
theorem getsetSet_wrong1 : ¬GetLaw { getFns with getsetSet := fun N d x v => if (N.dGetset d).set.isNone = true then return () else getsetSet_ N d x v } := by refuteGet s2n getsetSet 20 none none
/-- The text of the getter -/
theorem getsetSet_wrong2 : ¬GetLaw { getFns with getsetSet := fun N d x v => do let _ ← setCheck_ N d x v; match (N.dGetset d).set with | some f => op (N.callSet f x v (N.dGetset d).closure) | none => withS fun s => fail "AttributeError" s!"attribute '{shown N (descrName_ N d)}' of '{cut100 (N.tpName (N.dType d) s)}' objects is not readable" } := fun q =>
  no_law (s := s0) (getLaws _ _ _ { smallDs with dType := fun _ => 51 } s0 2 10 "f" "k" none none (.inl ⟨40, rfl, rfl⟩)).getsetSet 9 (by decide +kernel) (q _ _ _ { smallDs with dType := fun _ => 51 } s0 2 10 "f" "k" none none (.inl ⟨40, rfl, rfl⟩)).getsetSet
theorem getsetSet_wrong3 : ¬GetLaw { getFns with getsetSet := fun N d x v => getsetSet_ N d x (some (v.getD N.none)) } := by refuteGet s1n getsetSet 10 none none

/-! ### Calls -/
macro "refuteCall" p:ident d:term:max h:ident s:term:max a:term:max k:term:max w:term:max : tactic => `(tactic| exact fun q => no_law (s := $s) (callLaws _ _ _ smallDs $s $d 11 101 _ $a $k $w $h).$p 9 (by decide +kernel) (q _ _ _ smallDs $s $d 11 101 _ $a $k $w $h).$p)
/-- The keywords are refused before the type -/
theorem checkArgs_wrong1 : ¬CallLaw { callFns with checkArgs := fun N f l k => match l with | [] => checkArgs_ N f l k | _ => if (k.getD []).length ≠ 0 then do let t ← op (N.functionStr f); fail "TypeError" s!"{t} takes no keyword arguments" else checkArgs_ N f l k } := by refuteCall checkArgs 1 s1n s0 [30] (some [(1, 2)]) none
/-- A call without an object is nothing special -/
theorem checkArgs_wrong2 : ¬CallLaw { callFns with checkArgs := fun N f l k => if l.isEmpty = true then return () else checkArgs_ N f l k } := by refuteCall checkArgs 1 s1n s0 [] none none
/-- Keywords are accepted -/
theorem checkArgs_wrong3 : ¬CallLaw { callFns with checkArgs := fun N f l _ => checkArgs_ N f l none } := by refuteCall checkArgs 1 s1n s0 [10] (some [(1, 2)]) none
/-- Calls may be nested as deep as they like -/
theorem enterCall_wrong : ¬CallLaw { callFns with enterCall := fun N f => return (N.dMethod f).meth } := by refuteCall enterCall 1 s1n s1 [] none none
/-- The object is one of the arguments -/
theorem callVarargs_wrong1 : ¬CallLaw { callFns with callVarargs := fun N f l k => callVarargs_ { N with callVar := fun m x r => N.callVar m x (x :: r) } f l k } := by refuteCall callVarargs 1 s1n s0 [10, 5] none none
theorem callVarargs_wrong2 : ¬CallLaw { callFns with callVarargs := fun N f l _ => callVarargs_ N f l none } := by refuteCall callVarargs 1 s1n s0 [10, 5] (some [(1, 2)]) none
/-- The guard against deep calls is left out -/
theorem callVarargs_wrong3 : ¬CallLaw { callFns with callVarargs := fun N f l k => callVarargs_ { N with enter := fun s => (.ok (), s) } f l k } := by refuteCall callVarargs 1 s1n s1 [10, 5] none none
/-- An empty dict for no keywords -/
theorem callVarargsKw_wrong1 : ¬CallLaw { callFns with callVarargsKw := fun N f l k => callVarargsKw_ { N with callVarKw := fun m x r k => N.callVarKw m x r (some (k.getD [])) } f l k } := by refuteCall callVarargsKw 1 s1n s0 [10] none none
theorem callVarargsKw_wrong2 : ¬CallLaw { callFns with callVarargsKw := fun N f l _ => callVarargsKw_ N f l none } := by refuteCall callVarargsKw 1 s1n s0 [10] (some [(1, 2)]) none
/-- The class of the object is given, and not the one of the method -/
theorem callMethodKw_wrong1 : ¬CallLaw { callFns with callMethodKw := fun N f l k => withS fun s => callMethodKw_ { N with callMethod := fun m x _ r k => N.callMethod m x (N.typeOf x s) r k } f l k } := by refuteCall callMethodKw 1 s1n s0 [20] none none
theorem callMethodKw_wrong2 : ¬CallLaw { callFns with callMethodKw := fun N f l _ => callMethodKw_ N f l none } := by refuteCall callMethodKw 1 s1n s0 [10] (some [(1, 2)]) none
theorem callFast_wrong1 : ¬CallLaw { callFns with callFast := fun N f l _ => callFast_ N f l none } := by refuteCall callFast 1 s1n s0 [10] (some [(1, 2)]) none
/-- Only one argument is passed on -/
theorem callFast_wrong2 : ¬CallLaw { callFns with callFast := fun N f l k => callFast_ N f (l.take 2) k } := by refuteCall callFast 1 s1n s0 [10, 5, 6] none none
/-- Keywords are refused -/
theorem callFastKw_wrong1 : ¬CallLaw { callFns with callFastKw := fun N f l k => do let _ ← checkArgs_ N f l k; callFastKw_ N f l k } := by refuteCall callFastKw 1 s1n s0 [10] (some [(1, 2)]) none
theorem callFastKw_wrong2 : ¬CallLaw { callFns with callFastKw := fun N f l _ => callFastKw_ N f l none } := by refuteCall callFastKw 1 s1n s0 [10] (some [(1, 2)]) none
/-- Arguments are dropped -/
theorem callNoargs_wrong1 : ¬CallLaw { callFns with callNoargs := fun N f l k => callNoargs_ N f (l.take 1) k } := by refuteCall callNoargs 1 s1n s0 [10, 5] none none
/-- The object counts as an argument in the text -/
theorem callNoargs_wrong2 : ¬CallLaw { callFns with callNoargs := fun N f l k => callNoargs_ N f (if l.length = 1 then l else l ++ l.take 1) k } := by refuteCall callNoargs 1 s1n s0 [10, 5] none none
/-- None in the place of NULL -/
theorem callNoargs_wrong3 : ¬CallLaw { callFns with callNoargs := fun N f l k => callNoargs_ { N with callOne := fun m x a => N.callOne m x (some (a.getD N.none)) } f l k } := by refuteCall callNoargs 1 s1n s0 [10] none none
/-- A missing argument is None -/
theorem callO_wrong1 : ¬CallLaw { callFns with callO := fun N f l k => callO_ N f (if l.length = 1 then l ++ [N.none] else l) k } := by refuteCall callO 1 s1n s0 [10] none none
/-- More arguments are dropped -/
theorem callO_wrong2 : ¬CallLaw { callFns with callO := fun N f l k => callO_ N f (l.take 2) k } := by refuteCall callO 1 s1n s0 [10, 5, 6] none none
theorem callO_wrong3 : ¬CallLaw { callFns with callO := fun N f l _ => callO_ N f l none } := by refuteCall callO 1 s1n s0 [10, 5] (some [(1, 2)]) none
/-- The class is one of the arguments of the method -/
theorem classmethodCall_wrong1 : ¬CallLaw { callFns with classmethodCall := fun N d l k => match l with | [] => classmethodCall_ N d l k | c :: _ => do let b ← classmethodGet_ N d none (some c); op (N.callObj b l k) } := by refuteCall classmethodCall 1 s1n s0 [52, 5] none none
/-- An object stands for its class -/
theorem classmethodCall_wrong2 : ¬CallLaw { callFns with classmethodCall := fun N d l k => match l with | [] => classmethodCall_ N d l k | c :: r => do let b ← classmethodGet_ N d (some c) none; op (N.callObj b r k) } := by refuteCall classmethodCall 1 s1n s0 [10, 5] none none
theorem classmethodCall_wrong3 : ¬CallLaw { callFns with classmethodCall := fun N d l _ => classmethodCall_ N d l none } := by refuteCall classmethodCall 1 s1n s0 [52, 5] none (some 71)
/-- An empty dict is refused too -/
theorem rawCall_wrong1 : ¬CallLaw { callFns with rawCall := fun N d x l k => rawCall_ { N with dictLen := fun _ _ => 1 } d x l k } := by refuteCall rawCall 1 s1n s0 [5] none (some 70)
/-- Keywords are dropped without a word -/
theorem rawCall_wrong2 : ¬CallLaw { callFns with rawCall := fun N d x l _ => rawCall_ N d x l none } := by refuteCall rawCall 1 s1n s0 [5] none (some 71)
/-- The wrapped function is dropped -/
theorem rawCall_wrong3 : ¬CallLaw { callFns with rawCall := fun N d x l k => rawCall_ { N with dWrapped := fun _ => 0 } d x l k } := by refuteCall rawCall 1 s1n s0 [5] none none
/-- Subclasses are refused, or any object goes -/
theorem wrapperdescrCall_wrong1 : ¬CallLaw { callFns with wrapperdescrCall := fun N d l k => wrapperdescrCall_ { N with isSubtype := fun a b _ => N.address a = N.address b } d l k } := by refuteCall wrapperdescrCall 1 s1n s0 [20, 5] none none
theorem wrapperdescrCall_wrong2 : ¬CallLaw { callFns with wrapperdescrCall := fun N d l k => wrapperdescrCall_ { N with isSubtype := fun _ _ _ => true } d l k } := by refuteCall wrapperdescrCall 1 s1n s0 [30, 5] none none
/-- The text of a call through the method of a C type -/
theorem wrapperdescrCall_wrong3 : ¬CallLaw { callFns with wrapperdescrCall := fun N d l k => do let _ ← checkArgs_ N d l none; wrapperdescrCall_ N d l k } := by refuteCall wrapperdescrCall 1 s1n s0 [30, 5] none none
/-- The first argument is the object again -/
theorem wrapperCall_wrong1 : ¬CallLaw { callFns with wrapperCall := fun N w l k => wrapperdescrCall_ N (N.wDescr w) l k } := by refuteCall wrapperCall 1 s1n s0 [10, 5] none none
theorem wrapperCall_wrong2 : ¬CallLaw { callFns with wrapperCall := fun N w l _ => wrapperCall_ N w l none } := by refuteCall wrapperCall 1 s1n s0 [5] none (some 71)

/-! ### Attributes -/
macro "refuteAttr" p:ident d:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (attrLaws _ _ _ smallDs s0 $d (100 + $d)).$p 9 (by decide +kernel) (q _ _ _ smallDs s0 $d (100 + $d)).$p)
/-- The doc with the signature in it -/
theorem methodDoc_wrong : ¬AttrLaw { attrFns with methodDoc := fun N d => match (N.dMethod d).doc with | none => return N.none | some t => op (N.fromC t) } := by refuteAttr methodDoc 1
/-- The flags are dropped, so that a method without a doc has no signature -/
theorem methodSignature_wrong : ¬AttrLaw { attrFns with methodSignature := fun N d => op (N.textSignature (N.dMethod d).name (N.dMethod d).doc 0) } := by refuteAttr methodSignature 2
/-- No doc is '' -/
theorem memberDoc_wrong1 : ¬AttrLaw { attrFns with memberDoc := fun N d => op (N.fromC ((N.dMember d).doc.getD "")) } := by refuteAttr memberDoc 1
theorem memberDoc_wrong2 : ¬AttrLaw { attrFns with memberDoc := fun N _ => return N.none } := by refuteAttr memberDoc 2
theorem getsetDoc_wrong1 : ¬AttrLaw { attrFns with getsetDoc := fun N d => op (N.fromC ((N.dGetset d).doc.getD "")) } := by refuteAttr getsetDoc 1
theorem getsetDoc_wrong2 : ¬AttrLaw { attrFns with getsetDoc := fun N d => op (N.fromC (N.dGetset d).name) } := by refuteAttr getsetDoc 2
theorem wrapperdescrDoc_wrong : ¬AttrLaw { attrFns with wrapperdescrDoc := methodDoc_ } := by refuteAttr wrapperdescrDoc 1
theorem wrapperdescrSignature_wrong : ¬AttrLaw { attrFns with wrapperdescrSignature := fun N d => op (N.textSignature (N.dBase d).name (N.dBase d).doc (N.dBase d).flags) } := by refuteAttr wrapperdescrSignature 2
/-- The name alone -/
theorem calcQualname_wrong1 : ¬AttrLaw { attrFns with calcQualname := fun N d => match N.dName d with | some n => return n | none => calcQualname_ N d } := by refuteAttr calcQualname 1
/-- tp_name in the place of `__qualname__` -/
theorem calcQualname_wrong2 : ¬AttrLaw { attrFns with calcQualname := fun N d => withS fun s => make (N.newStr s!"{N.tpName (N.dType d) s}.{shown N (descrName_ N d)}") } := by refuteAttr calcQualname 1
/-- A `__qualname__` that is no str is taken all the same -/
theorem calcQualname_wrong3 : ¬AttrLaw { attrFns with calcQualname := fun N d => calcQualname_ { N with chars := fun x => some ((N.chars x).getD "") } d } := by refuteAttr calcQualname 7
/-- A new text each time -/
theorem qualname_wrong1 : ¬AttrLaw { attrFns with qualname := fun N d => qualname_ { N with qual := fun _ _ => none } d } := by refuteAttr qualname 5
/-- Nothing is stored -/
theorem qualname_wrong2 : ¬AttrLaw { attrFns with qualname := calcQualname_ } := by refuteAttr qualname 1
/-- After an exception what is stored stays -/
theorem qualname_wrong3 : ¬AttrLaw { attrFns with qualname := fun N d => qualname_ { N with setQual := fun d q s => if q.isNone = true then s else N.setQual d q s } d } := by refuteAttr qualname 6
/-- A decimal address -/
theorem wrapperRepr_wrong1 : ¬AttrLaw { attrFns with wrapperRepr := fun N w => withS fun s => return s!"<method-wrapper '{(N.dBase (N.wDescr w)).name}' of {N.tpName (N.typeOf (N.wSelf w) s) s} object at {N.address (N.wSelf w)}>" } := by refuteAttr wrapperRepr 1
/-- The class of the descriptor in the place of that of the object -/
theorem wrapperRepr_wrong2 : ¬AttrLaw { attrFns with wrapperRepr := fun N w => wrapperRepr_ { N with typeOf := fun _ _ => N.dType (N.wDescr w) } w } := by refuteAttr wrapperRepr 2
theorem wrapperRepr_wrong3 : ¬AttrLaw { attrFns with wrapperRepr := fun N w => wrapperRepr_ { N with address := fun _ => N.address w } w } := by refuteAttr wrapperRepr 1
/-- The class of the object -/
theorem wrapperObjclass_wrong : ¬AttrLaw { attrFns with wrapperObjclass := fun N w => withS fun s => return N.typeOf (N.wSelf w) s } := by refuteAttr wrapperObjclass 2
/-- d_name -/
theorem wrapperName_wrong : ¬AttrLaw { attrFns with wrapperName := fun N w => match N.dName (N.wDescr w) with | some n => return n | none => return N.none } := by refuteAttr wrapperName 1
/-- The doc of the wrapped object -/
theorem wrapperDoc_wrong : ¬AttrLaw { attrFns with wrapperDoc := fun N w => op (N.getAttr (N.wSelf w) "__doc__") } := by refuteAttr wrapperDoc 1
theorem wrapperSignature_wrong : ¬AttrLaw { attrFns with wrapperSignature := wrapperDoc_ } := by refuteAttr wrapperSignature 1
/-- A new text, which is not stored -/
theorem wrapperQualname_wrong1 : ¬AttrLaw { attrFns with wrapperQualname := fun N w => calcQualname_ N (N.wDescr w) } := by refuteAttr wrapperQualname 1
theorem wrapperQualname_wrong2 : ¬AttrLaw { attrFns with wrapperQualname := wrapperName_ } := by refuteAttr wrapperQualname 5

/-! ### New descriptors -/
macro "refuteNew" p:ident m:term:max b:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (newLaws _ _ _ smallDs s0 51 10 (.member $b) "f" $m $b ⟨"g", none, none, none, 0⟩ ⟨"w", 8, 0, none⟩ 3).$p 9 (by decide +kernel) (q _ _ _ smallDs s0 51 10 (.member $b) "f" $m $b ⟨"g", none, none, none, 0⟩ ⟨"w", 8, 0, none⟩ 3).$p)
/-- The name is not checked for UTF-8: a name of another descriptor is used -/
theorem descrNew_wrong : ¬NewLaw { newFns with descrNew := fun N b t _ => make (N.newDescr b t N.none) } := by refuteNew descrNew ⟨"f", 7, 1, none⟩ ⟨"m", 6, 0, 0, none⟩
/-- Unknown flags are METH_VARARGS -/
theorem newMethod_wrong1 : ¬NewLaw { newFns with newMethod := fun N t m => descrNew_ N (.method m ((convOf (m.flags &&& 0x28F)).getD .varargs)) t m.name } := by refuteNew newMethod ⟨"f", 7, 5, none⟩ ⟨"m", 6, 0, 0, none⟩
/-- All bits count -/
theorem newMethod_wrong2 : ¬NewLaw { newFns with newMethod := fun N t m => match convOf m.flags with | none => fail "SystemError" s!"{m.name}() method: bad call flags" | some c => descrNew_ N (.method m c) t m.name } := by refuteNew newMethod ⟨"f", 7, 0x41, none⟩ ⟨"m", 6, 0, 0, none⟩
/-- METH_KEYWORDS is forgotten -/
theorem newMethod_wrong3 : ¬NewLaw { newFns with newMethod := fun N t m => match convOf (m.flags &&& 0x28D) with | none => fail "SystemError" s!"{m.name}() method: bad call flags" | some c => descrNew_ N (.method m c) t m.name } := by refuteNew newMethod ⟨"f", 7, 3, none⟩ ⟨"m", 6, 0, 0, none⟩
/-- A descriptor for a method of objects -/
theorem newClassMethod_wrong : ¬NewLaw { newFns with newClassMethod := newMethod_ } := by refuteNew newClassMethod ⟨"f", 7, 1, none⟩ ⟨"m", 6, 0, 0, none⟩
/-- A relative offset is accepted -/
theorem newMember_wrong1 : ¬NewLaw { newFns with newMember := fun N t b => descrNew_ N (.member b) t b.name } := by refuteNew newMember ⟨"f", 7, 1, none⟩ ⟨"m", 6, 0, 8, none⟩
/-- Another bit is looked at -/
theorem newMember_wrong2 : ¬NewLaw { newFns with newMember := fun N t b => if b.flags &&& 1 ≠ 0 then fail "SystemError" "PyDescr_NewMember used with Py_RELATIVE_OFFSET" else descrNew_ N (.member b) t b.name } := by refuteNew newMember ⟨"f", 7, 1, none⟩ ⟨"m", 6, 0, 1, none⟩
theorem newGetSet_wrong : ¬NewLaw { newFns with newGetSet := fun N t g => if g.get.isNone = true then fail "SystemError" "no getter" else newGetSet_ N t g } := by refuteNew newGetSet ⟨"f", 7, 1, none⟩ ⟨"m", 6, 0, 0, none⟩
theorem newWrapperDescr_wrong : ¬NewLaw { newFns with newWrapperDescr := fun N t b w => descrNew_ N (.wrapper b w) t "" } := by refuteNew newWrapperDescr ⟨"f", 7, 1, none⟩ ⟨"m", 6, 0, 0, none⟩
/-- The object itself is asked, not its class -/
theorem isData_wrong1 : ¬NewLaw { newFns with isData := fun N x => withS fun s => return N.hasSet x s } := by refuteNew isData ⟨"f", 7, 1, none⟩ ⟨"m", 6, 0, 0, none⟩
theorem isData_wrong2 : ¬NewLaw { newFns with isData := fun _ _ => return false } := by refuteNew isData ⟨"f", 7, 1, none⟩ ⟨"m", 6, 0, 0, none⟩
/-- The two change places -/
theorem wrapperNew_wrong : ¬NewLaw { newFns with wrapperNew := fun N d x => make (N.newWrapper x d) } := by refuteNew wrapperNew ⟨"f", 7, 1, none⟩ ⟨"m", 6, 0, 0, none⟩
end PyLean.CoreLibs.Dsc
