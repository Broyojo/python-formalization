import PyLean.CoreLibs.Mobj.AttrLaws
import PyLean.CoreLibs.Blt.EnvWrong

/-! Functions that a person could write in the place of those of Mobj/Attr.lean, and that the laws refuse -/

namespace PyLean.CoreLibs.Mobj

open PyLean.CoreLibs.Blt

set_option maxRecDepth 4000
/-- An outside over numbers that writes every call to the log. 71 to 76 are texts; the module m has the dictionary m + 10, its `__name__` is 'json', its spec 60 (61 for the module 2) and `__getattr__` 30, but nothing for the module 3. The answer of the generic lookup is an AttributeError (7) for the names 71 and 72, another exception (8) for 73, a lazy import (80) for 74 and 1 for the others. 81 is a lazy import that is being resolved. -/
def smallMod : MEnv Nat Nat Lg where
  id := fun t => if t = "__name__" then 40 else if t = "__spec__" then 41 else if t = "__getattr__" then 42 else if t = "has_location" then 43 else if t = "origin" then 44 else if t = "_initializing" then 45 else if t = "_uninitialized_submodules" then 46 else 47
  chars := fun x => if x = 71 then some [106] else if x = 72 then some [47, 100, 47, 106] else if x = 73 then some ([47, 100, 47, 106, 47] ++ initPy) else if x = 74 then some [47, 0] else if x = 75 then some [47, 101, 47, 106] else none
  isAttrErr := (· = 7)
  dictOf := (· + 10)
  exact := fun _ => true
  generic := fun m a s => let s := (rec1 "generic" [m, a] () s).2; if a = 71 ∨ a = 72 then (.error 7, s) else if a = 73 then (.error 8, s) else (.ok (if a = 74 then 80 else 1), s)
  genericOpt := fun m a s => let s := (rec1 "generic" [m, a] () s).2; if a = 71 ∨ a = 72 then (.ok none, s) else if a = 73 then (.error 8, s) else (.ok (some (if a = 74 then 80 else 1)), s)
  lazySub := fun m a sup => rec1 "sub" [m, a, sup.toNat] (if a = 72 then some 5 else none, false)
  typeLookup := fun _ _ _ => none
  hasGet := fun _ => false
  getItem := fun d k => rec1 "item" [d, k] (if k = 40 then some 71 else if k = 41 then some (if d = 12 then 61 else 60) else if k = 42 then (if d = 13 then none else some 30) else if k = 50 then some 80 else if k = 51 then some 81 else none)
  isLazy := fun x => x = 80 ∨ x = 81
  resolving := fun x _ => x = 81
  reify := fun x a d => rec1 "reify" [x, a, d] 6
  call := fun f l s => (.error 7, (rec1 "call" (f :: l) () s).2)
  optAttr := fun x a => rec1 "attr" [x, a] (if x = 60 then some (if a = 44 then 72 else 1) else if x = 61 then some 2 else if x = 62 ∧ a = 43 then some 1 else if x = 62 then some 9 else none)
  isTrue := fun x => rec1 "true" [x] (x ≠ 2)
  contains := fun l x => rec1 "in" [l, x] (l < x)
  safePath := false
  sysPath0 := some [47, 100]
  cwd := fun _ => some [47, 101]
  sysAttr := fun _ => rec1 "sys" [] (some 9)
  isAnySet := fun _ => true

/-! ### The questions about a spec -/
macro "refuteInit_" x:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => (specLaws _ _ _ smallMod s0).1 $x y) 5 (by decide +kernel) fun y => (q _ _ _ smallMod s0).1 $x y)
/-- A module without a spec is being initialized -/
theorem initializing_wrong1 : ¬SpecLaws { fns with initializing := fun N x => if x.isNone then return true else initializing_ N x } := by refuteInit_ none
/-- The attribute is there, whatever it is -/
theorem initializing_wrong2 : ¬SpecLaws { fns with initializing := fun N x => initializing_ { N with isTrue := fun _ s => (.ok true, s) } x } := by refuteInit_ (some 61)
/-- Another attribute -/
theorem initializing_wrong3 : ¬SpecLaws { fns with initializing := fun N x => initializing_ { N with id := fun _ => N.id "has_location" } x } := by refuteInit_ (some 60)
macro "refuteUninit" x:term:max a:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => (specLaws _ _ _ smallMod s0).2.1 $x $a y) 5 (by decide +kernel) fun y => (q _ _ _ smallMod s0).2.1 $x $a y)
theorem uninitialized_wrong1 : ¬SpecLaws { fns with uninitialized := fun N x a => if x.isNone then return true else uninitialized_ N x a } := by refuteUninit none 71
/-- The truth of the attribute -/
theorem uninitialized_wrong2 : ¬SpecLaws { fns with uninitialized := fun N x a => uninitialized_ { N with contains := fun l _ => N.isTrue l } x a } := by refuteUninit (some 60) 71
/-- The name contains the submodules -/
theorem uninitialized_wrong3 : ¬SpecLaws { fns with uninitialized := fun N x a => uninitialized_ { N with contains := fun l a => N.contains a l } x a } := by refuteUninit (some 60) 71
macro "refuteOrigin" x:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => (specLaws _ _ _ smallMod s0).2.2.1 $x y) 5 (by decide +kernel) fun y => (q _ _ _ smallMod s0).2.2.1 $x y)
/-- `has_location` does not count -/
theorem origin_wrong1 : ¬SpecLaws { fns with fileOrigin := fun N x => op (N.optAttr x (N.id "origin")) } := by refuteOrigin 60
/-- `has_location` is there, whatever it is -/
theorem origin_wrong2 : ¬SpecLaws { fns with fileOrigin := fun N x => fileOrigin_ { N with isTrue := fun _ s => (.ok true, s) } x } := by refuteOrigin 61
/-- An origin that is no str is given -/
theorem origin_wrong3 : ¬SpecLaws { fns with fileOrigin := fun N x => fileOrigin_ { N with chars := fun x => some ((N.chars x).getD []) } x } := by refuteOrigin 62
macro "refuteShadow" N:term:max x:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => (specLaws _ _ _ $N s0).2.2.2 $x y) 5 (by decide +kernel) fun y => (q _ _ _ $N s0).2.2.2 $x y)
/-- -P does not count -/
theorem shadow_wrong1 : ¬SpecLaws { fns with shadowing := fun N x => shadowing_ { N with safePath := false } x } := by refuteShadow { smallMod with safePath := true } (some 72)
/-- The directory of an `__init__.py` is the package itself -/
theorem shadow_wrong2 : ¬SpecLaws { fns with shadowing := fun N x => match x with | none => return false | some o => return (rsep ((N.chars o).getD [])).map (·.1) == N.sysPath0 } := by refuteShadow smallMod (some 73)
/-- An empty first entry of sys.path is no directory -/
theorem shadow_wrong3 : ¬SpecLaws { fns with shadowing := fun N x => shadowing_ { N with cwd := fun _ => none } x } := by refuteShadow { smallMod with sysPath0 := some [] } (some 75)
/-- A null character is one like the others -/
theorem shadow_wrong4 : ¬SpecLaws { fns with shadowing := fun N x => shadowing_ { N with chars := fun x => (N.chars x).map (·.filter (· ≠ 0)) } x } := by refuteShadow smallMod (some 74)

/-! ### The attribute -/
macro "refuteItem" a:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => (getLaws _ _ _ smallMod s0).1 11 $a y) 5 (by decide +kernel) fun y => (q _ _ _ smallMod s0).1 11 $a y)
/-- A lazy import is given as it is -/
theorem item_wrong1 : ¬GetLaws { fns with resolvedItem := fun N d a => op (N.getItem d a) } := by refuteItem 50
/-- One that is being resolved is resolved again -/
theorem item_wrong2 : ¬GetLaws { fns with resolvedItem := fun N d a => resolvedItem_ { N with resolving := fun _ _ => false } d a } := by refuteItem 51
/-- One that is being resolved is given as it is -/
theorem item_wrong3 : ¬GetLaws { fns with resolvedItem := fun N d a => withS fun s => resolvedItem_ { N with isLazy := fun x => N.isLazy x && !N.resolving x s } d a } := by refuteItem 51
macro "refuteGetS" m:term:max a:term:max b:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => (getLaws _ _ _ smallMod s0).2.1 $m $a $b y) 9 (by decide +kernel) fun y => (q _ _ _ smallMod s0).2.1 $m $a $b y)
/-- suppress is dropped -/
theorem getattro_wrong1 : ¬GetLaws { fns with getattro := fun N m a _ => getattro_ N m a false } := by refuteGetS 3 71 true
/-- With suppress every exception is forgotten -/
theorem getattro_wrong2 : ¬GetLaws { fns with getattro := fun N m a b => if b = true then do match ← try_ (N.genericOpt m a) with | .ok (some x) => return some x | _ => return none else getattro_ N m a b } := by refuteGetS 3 73 true
/-- A lazy submodule is not loaded -/
theorem getattro_wrong3 : ¬GetLaws { fns with getattro := fun N m a b => getattro_ { N with lazySub := fun _ _ _ s => (.ok (none, false), s) } m a b } := by refuteGetS 1 72 false
/-- A lazy import is given as it is -/
theorem getattro_wrong4 : ¬GetLaws { fns with getattro := fun N m a b => getattro_ { N with isLazy := fun _ => false } m a b } := by refuteGetS 1 74 false
macro "refuteGet" m:term:max a:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => (getLaws _ _ _ smallMod s0).2.2 $m $a y) 9 (by decide +kernel) fun y => (q _ _ _ smallMod s0).2.2 $m $a y)
/-- `__getattr__` is not called -/
theorem getattr_wrong1 : ¬GetLaws { fns with getattr := fun N m a => do match ← try_ (N.generic m a) with | .ok x => return some x | .error _ => missing_ N (N.dictOf m) a } := by refuteGet 1 71
/-- An AttributeError of `__getattr__` gives the text of a missing name -/
theorem getattr_wrong2 : ¬GetLaws { fns with getattr := fun N m a => do match ← getattro_ N m a true with | some x => return some x | none => missing_ N (N.dictOf m) a } := by refuteGet 1 71
/-- A module of the standard library is hidden without a word -/
theorem getattr_wrong3 : ¬GetLaws { fns with getattr := fun N m a => getattr_ { N with sysAttr := fun _ s => (.ok none, s) } m a } := by refuteGet 3 71
/-- A module that is being initialized is one like the others -/
theorem getattr_wrong4 : ¬GetLaws { fns with getattr := fun N m a => getattr_ { N with isTrue := fun _ s => (.ok false, s) } m a } := by refuteGet 3 71
/-- Every exception of the lookup is an AttributeError -/
theorem getattr_wrong5 : ¬GetLaws { fns with getattr := fun N m a => getattr_ { N with isAttrErr := fun _ => true } m a } := by refuteGet 1 73
end PyLean.CoreLibs.Mobj
