import PyLean.CoreLibs.Imf.Whole

/-! Functions that the laws of Imf refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Imf.Wrong
open PyLean.CoreLibs.Flp (T cs)

deriving instance DecidableEq for St
deriving instance DecidableEq for Info
abbrev O0 := List Int
abbrev S0 := List O0
def tx (t : T) : O0 := (t.length : Int) :: t.map fun c => (c.toNat : Int)
def op (o : Option O0) : O0 := o.getD [-1]
def by_ (d : Option (List Nat)) : O0 := (d.getD []).map fun (n : Nat) => (n : Int)
def code : Call O0 → O0
  | .str t => 10 :: tx t | .newList => [11] | .long n => [12, n] | .format t o => 13 :: tx t ++ op o | .read d n => 14 :: n :: by_ d | .view d n f => 15 :: n :: f :: by_ d | .pack a b c => 16 :: a ++ b ++ c
def codeN : Num O0 → O0
  | .append l o => 20 :: l ++ o | .contains l o => 21 :: l ++ o
def codeE : Eff O0 → O0
  | .importError m n p => 30 :: op m ++ op n ++ op p | .typeError t o => 31 :: tx t ++ op o | .badArgument f a e o => 32 :: tx f ++ tx a ++ tx e ++ o | .release => [33]
/-- The object that is the str of this text -/
def nm (t : T) : O0 := 5 :: t.map fun c => (c.toNat : Int)
def als : List (T × Option T) := [(cs "zi", some (cs "orig")), (cs "os", none), (cs "al", some []), (cs "zi", some (cs "last"))]
/-- The state is what was called; the calls with the number `bad` fail with the exception [99, bad]. None is [0]; a str starts with 5, an object with a buffer with 6, and its bytes follow. The list has the name "os" when it is asked for. -/
def W0 (bad : Int) (isCode : Bool := true) (config : Int := 1) : World O0 S0 where
  nothing := [0]
  true_ := [1]
  false_ := [2]
  call c s := if (code c).head? = some bad then (none, { s with exc := some [99, bad] }) else (some (code c), { s with out := s.out ++ [code c] })
  num c s := if (codeN c).head? = some bad then (-1, { s with exc := some [99, bad] }) else ((if codeN c = 21 :: 11 :: 10 :: tx (cs "os") then 1 else 0), { s with out := s.out ++ [codeN c] })
  eff c s := { s with out := s.out ++ [codeE c] }
  utf8 o s := if o.head? = some 5 then (some (o.tail.map fun i => Char.ofNat i.toNat), s) else (none, { s with exc := some [99, 77] })
  getBuffer o s := (some (o.tail.map Int.toNat), s)
  isBuffer o := o.head? = some 6
  isCode _ := isCode
  equals o t := o = nm t
  config := config
  boot := [⟨cs "zi", some [9], 1, false⟩]
  stdlib := [⟨cs "os", some [9, 1], 2, false⟩, ⟨cs "pk", some [9], -1, false⟩, ⟨cs "al", some [9], 1, false⟩]
  tests := [⟨cs "te", some [9], 1, false⟩]
  custom := some [⟨cs "os", some [8], 1, false⟩, ⟨cs "ex", none, 0, false⟩, ⟨cs "ba", some [0], 1, false⟩, ⟨cs "zi", some [7], 1, false⟩]
  aliases := als
  inittab := [(cs "sys", false), (cs "_io", true)]
def s0 : St O0 S0 := ⟨none, 0, []⟩
def G := W0 0
/-- Ordinary calls: a frozen module, a package of the library, a name that is not there; the code of a frozen module, and of bytes -/
theorem find_use : (findFrozen_ G (nm (cs "zi")) 0 s0).1 = some (16 :: [0] ++ [2] ++ 10 :: tx (cs "orig")) ∧ isFrozen_ G (nm (cs "pk")) s0 = (some [1], s0) ∧ isPackage_ G (nm (cs "pk")) s0 = (some [1], s0) ∧ findFrozen_ G (nm (cs "no")) 0 s0 = (some [0], s0) ∧ isFrozen_ G (nm (cs "no")) s0 = (some [2], s0) := by decide +kernel
theorem object_use : getObject_ G (nm (cs "zi")) [0] s0 = (some [14, 1, 9], { s0 with out := [[14, 1, 9]] }) ∧ getObject_ G (nm (cs "x")) [6, 9] s0 = (some [14, 1, 9], { s0 with out := [[14, 1, 9], [33]] }) ∧ (getObject_ G (nm (cs "x")) [6] s0).1 = none ∧ [33] ∉ (getObject_ G (nm (cs "x")) [6] s0).2.out := by decide +kernel

/-! ### resolve_module_alias(): never an alias, the last entry counts, an alias without an original is none, the name is the original -/
theorem resolve_wrong1 : ¬Law { fns with resolve := fun _ _ a => (false, a) } := fun q => absurd (resolve_det q (cs "zi") als (some (some (cs "zi")))) (by decide +kernel)
theorem resolve_wrong2 : ¬Law { fns with resolve := fun n l => resolve_ n l.reverse } := fun q => absurd (resolve_det q (cs "zi") als (some (some (cs "zi")))) (by decide +kernel)
theorem resolve_wrong3 : ¬Law { fns with resolve := fun n l => resolve_ n (l.filter (·.2.isSome)) } := fun q => absurd (resolve_det q (cs "os") als (some (some (cs "os")))) (by decide +kernel)
theorem resolve_wrong4 : ¬Law { fns with resolve := fun n l a => ((resolve_ n l a).1, a) } := fun q => absurd (resolve_det q (cs "zi") als (some (some (cs "zi")))) (by decide +kernel)

/-! ### use_frozen(): only the configuration, only the override, 0 is on -/
theorem useFrozen_wrong1 : ¬Law { fns with useFrozen := fun W _ => decide (W.config ≠ 0) } := fun q => absurd (useFrozen_det q G { s0 with override := -1 }) (by decide +kernel)
theorem useFrozen_wrong2 : ¬Law { fns with useFrozen := fun _ s => decide (s.override > 0) } := fun q => absurd (useFrozen_det q G s0) (by decide +kernel)
theorem useFrozen_wrong3 : ¬Law { fns with useFrozen := fun _ s => decide (s.override ≥ 0) } := fun q => absurd (useFrozen_det q (W0 0 true 0) s0) (by decide +kernel)

/-! ### list_frozen_module_names(): those that are off too, a custom name twice, no custom names, a failure is not looked at -/
theorem names_wrong1 : ¬Law { fns with names := fun W => names_ { W with config := 1 } } := fun q => absurd (names_det q (W0 0 true 0) s0) (by decide +kernel)
theorem names_wrong2 : ¬Law { fns with names := fun W => names_ { W with boot := W.boot ++ W.stdlib ++ W.tests ++ W.custom.getD [], stdlib := [], tests := [], custom := none } } := fun q => absurd (names_det q G s0) (by decide +kernel)
theorem names_wrong3 : ¬Law { fns with names := fun W => names_ { W with custom := none } } := fun q => absurd (names_det q G s0) (by decide +kernel)
theorem names_wrong4 : ¬Law { fns with names := fun W s => let r := names_ W s; (some (r.1.getD W.nothing), r.2) } := fun q => absurd (names_det q (W0 20) s0) (by decide +kernel)

/-! ### set_frozen_error(): one text for all, the exception of the text stays, no name, an error for FROZEN_OKAY -/
theorem setError_wrong1 : ¬Law { fns with setError := fun W _ => setError_ W .notFound } := fun q => absurd (setError_det q G .excluded (some [5]) s0) (by decide +kernel)
theorem setError_wrong2 : ¬Law { fns with setError := fun W st n s => if (W.call (.format ((text_ st).getD []) n) s).1 = none then (W.call (.format ((text_ st).getD []) n) s).2 else setError_ W st n s } := fun q => absurd (setError_det q (W0 13) .excluded (some [5]) s0) (by decide +kernel)
theorem setError_wrong3 : ¬Law { fns with setError := fun W st _ => setError_ W st none } := fun q => absurd (setError_det q G .excluded (some [5]) s0) (by decide +kernel)
theorem setError_wrong4 : ¬Law { fns with setError := fun W st => setError_ W (if st = .okay then .invalid else st) } := fun q => absurd (setError_det q G .okay (some [5]) s0) (by decide +kernel)

/-! ### look_up_frozen(): custom modules first of all, those of the library before custom ones, those that are off too, no custom ones -/
theorem lookUp_wrong1 : ¬Law { fns with lookUp := fun W => lookUp_ { W with boot := [], custom := some (W.custom.getD [] ++ W.boot) } } := fun q => absurd (lookUp_det q G (cs "zi") s0) (by decide +kernel)
theorem lookUp_wrong2 : ¬Law { fns with lookUp := fun W => lookUp_ { W with custom := none, tests := W.tests ++ W.custom.getD [] } } := fun q => absurd (lookUp_det q G (cs "os") s0) (by decide +kernel)
theorem lookUp_wrong3 : ¬Law { fns with lookUp := fun W => lookUp_ { W with config := 1 } } := fun q => absurd (lookUp_det q (W0 0 true 0) (cs "pk") s0) (by decide +kernel)
theorem lookUp_wrong4 : ¬Law { fns with lookUp := fun W => lookUp_ { W with custom := none } } := fun q => absurd (lookUp_det q G (cs "os") s0) (by decide +kernel)

/-! ### find_frozen(): the exception of the name stays, a negative size is no package, a module without code is not found, the original name is the name, the code is not looked at, None is looked up -/
theorem find_wrong1 : ¬Law { fns with find := fun W n i s => let r := find_ W n i s; (r.1, r.2.1, { r.2.2 with exc := if r.1 = .badName then some W.nothing else r.2.2.exc }) } := fun q => absurd (find_det q G (some [4]) (some {}) s0) (by decide +kernel)
theorem find_wrong2 : ¬Law { fns with find := fun W n i s => let r := find_ W n i s; (r.1, r.2.1.map fun i => { i with isPackage := false }, r.2.2) } := fun q => absurd (find_det q G (some (nm (cs "pk"))) (some {}) s0) (by decide +kernel)
theorem find_wrong3 : ¬Law { fns with find := fun W n i s => let r := find_ W n i s; (if r.1 = .excluded then .notFound else r.1, r.2) } := fun q => absurd (find_det q G (some (nm (cs "ex"))) (some {}) s0) (by decide +kernel)
theorem find_wrong4 : ¬Law { fns with find := fun W => find_ { W with aliases := [] } } := fun q => absurd (find_det q G (some (nm (cs "zi"))) (some {}) s0) (by decide +kernel)
theorem find_wrong5 : ¬Law { fns with find := fun W n i s => let r := find_ W n i s; (if r.1 = .invalid then .okay else r.1, r.2) } := fun q => absurd (find_det q G (some (nm (cs "ba"))) (some {}) s0) (by decide +kernel)
theorem find_wrong6 : ¬Law { fns with find := fun W n i s => if n = some W.nothing then (.notFound, i.map fun _ => {}, s) else find_ W n i s } := fun q => absurd (find_det q G (some [0]) (some {}) s0) (by decide +kernel)

/-! ### unmarshal_frozen_code(): the exception of marshal comes out, each object is code, another text -/
theorem unmarshal_wrong1 : ¬Law { fns with unmarshal := fun W i => W.call (.read i.data i.size) } := fun q => absurd (unmarshal_det q (W0 14) { nameobj := some [5], data := some [9], size := 1 } s0) (by decide +kernel)
theorem unmarshal_wrong2 : ¬Law { fns with unmarshal := fun W => unmarshal_ { W with isCode := fun _ => true } } := fun q => absurd (unmarshal_det q (W0 0 false) { nameobj := some [5], data := some [9], size := 1 } s0) (by decide +kernel)
theorem unmarshal_wrong3 : ¬Law { fns with unmarshal := fun W i s => match unmarshal_ W i s with | (none, s) => (none, setError_ W .invalid i.nameobj s) | r => r } := fun q => absurd (unmarshal_det q (W0 0 false) { nameobj := some [5], data := some [9], size := 1 } s0) (by decide +kernel)

/-! ### is_builtin(): 1 without initfunc too, 0 without it, -1 for a name that is not there -/
theorem isBuiltin_wrong1 : ¬Law { fns with isBuiltin := fun W n l => if isBuiltin_ W n l = 0 then 0 else 1 } := fun q => absurd (isBuiltin_det q G (nm (cs "sys")) G.inittab) (by decide +kernel)
theorem isBuiltin_wrong2 : ¬Law { fns with isBuiltin := fun W n l => if isBuiltin_ W n l = 1 then 1 else 0 } := fun q => absurd (isBuiltin_det q G (nm (cs "sys")) G.inittab) (by decide +kernel)
theorem isBuiltin_wrong3 : ¬Law { fns with isBuiltin := fun W n l => if isBuiltin_ W n l = 1 then 1 else -1 } := fun q => absurd (isBuiltin_det q G (nm (cs "no")) G.inittab) (by decide +kernel)

/-! ### _imp.find_frozen(): None for an excluded module, the data always, an empty original name is a str, each module is a package, the original name is lost -/
theorem findFrozen_wrong1 : ¬Law { fns with findFrozen := fun W n d s => if (find_ W (some n) (some {}) s).1 = .excluded then (some W.nothing, s) else findFrozen_ W n d s } := fun q => absurd (findFrozen_det q G (nm (cs "ex")) 0 s0) (by decide +kernel)
theorem findFrozen_wrong2 : ¬Law { fns with findFrozen := fun W n _ => findFrozen_ W n 1 } := fun q => absurd (findFrozen_det q G (nm (cs "zi")) 0 s0) (by decide +kernel)
theorem findFrozen_wrong3 : ¬Law { fns with findFrozen := fun W n d s => if (got_ (find_ W (some n) (some {}) s)).origname = some [] then (match W.call (.str []) s with | (some o, s) => W.call (.pack W.nothing W.false_ o) s | r => r) else findFrozen_ W n d s } := fun q => absurd (findFrozen_det q G (nm (cs "al")) 0 s0) (by decide +kernel)
theorem findFrozen_wrong4 : ¬Law { fns with findFrozen := fun W => findFrozen_ { W with false_ := W.true_ } } := fun q => absurd (findFrozen_det q G (nm (cs "zi")) 0 s0) (by decide +kernel)
theorem findFrozen_wrong5 : ¬Law { fns with findFrozen := fun W => findFrozen_ { W with aliases := [(cs "zi", none)] } } := fun q => absurd (findFrozen_det q G (nm (cs "zi")) 0 s0) (by decide +kernel)

/-! ### _imp.get_frozen_object(): the buffer is given back without bytes too, it is never given back, another object is as None, no bytes are read all the same, another error for a name that is not there -/
theorem getObject_wrong1 : ¬Law { fns with getObject := fun W n d s => let r := getObject_ W n d s; if W.isBuffer d = true ∧ (W.getBuffer d s).1 = some [] then (r.1, W.eff .release r.2) else r } := fun q => absurd (getObject_det q G (nm (cs "zi")) [6] s0 (by decide)) (by decide +kernel)
theorem getObject_wrong2 : ¬Law { fns with getObject := fun W n d s => if W.isBuffer d = true then (match W.getBuffer d s with | (some b, s) => unmarshal_ W { nameobj := some n, data := some b, size := b.length } s | (none, s) => (none, s)) else getObject_ W n d s } := fun q => absurd (getObject_det q G (nm (cs "zi")) [6, 9] s0 (by decide)) (by decide +kernel)
theorem getObject_wrong3 : ¬Law { fns with getObject := fun W n d => getObject_ W n (if W.isBuffer d = true then d else W.nothing) } := fun q => absurd (getObject_det q G (nm (cs "zi")) [4] s0 (by decide)) (by decide +kernel)
theorem getObject_wrong4 : ¬Law { fns with getObject := fun W n d s => if W.isBuffer d = true then (match W.getBuffer d s with | (some b, s) => let r := unmarshal_ W { nameobj := some n, data := some b, size := b.length } s; (r.1, W.eff .release r.2) | (none, s) => (none, s)) else getObject_ W n d s } := fun q => absurd (getObject_det q G (nm (cs "zi")) [6] s0 (by decide)) (by decide +kernel)
theorem getObject_wrong5 : ¬Law { fns with getObject := fun W n d s => if (find_ W (some n) (some {}) s).1 = .notFound then (none, setError_ W .invalid (some n) s) else getObject_ W n d s } := fun q => absurd (getObject_det q G (nm (cs "no")) [0] s0 (by decide)) (by decide +kernel)

/-! ### _imp.is_frozen_package(): an excluded module is an error, False for a name that is not there, the other way round -/
theorem isPackage_wrong1 : ¬Law { fns with isPackage := fun W n s => if (find_ W (some n) (some {}) s).1 = .excluded then (none, setError_ W .excluded (some n) s) else isPackage_ W n s } := fun q => absurd (isPackage_det q G (nm (cs "ex")) s0) (by decide +kernel)
theorem isPackage_wrong2 : ¬Law { fns with isPackage := fun W n s => if (find_ W (some n) (some {}) s).1 = .notFound then (some W.false_, s) else isPackage_ W n s } := fun q => absurd (isPackage_det q G (nm (cs "no")) s0) (by decide +kernel)
theorem isPackage_wrong3 : ¬Law { fns with isPackage := fun W => isPackage_ { W with true_ := W.false_, false_ := W.true_ } } := fun q => absurd (isPackage_det q G (nm (cs "pk")) s0) (by decide +kernel)

/-! ### _imp.is_builtin(): a bool, 1 for -1, always 0 -/
theorem isBuiltinObj_wrong1 : ¬Law { fns with isBuiltinObj := fun W n s => (some (if isBuiltin_ W n W.inittab = 0 then W.false_ else W.true_), s) } := fun q => absurd (isBuiltinObj_det q G (nm (cs "sys")) s0) (by decide +kernel)
theorem isBuiltinObj_wrong2 : ¬Law { fns with isBuiltinObj := fun W n => W.call (.long (isBuiltin_ W n W.inittab).natAbs) } := fun q => absurd (isBuiltinObj_det q G (nm (cs "sys")) s0) (by decide +kernel)
theorem isBuiltinObj_wrong3 : ¬Law { fns with isBuiltinObj := fun W _ => W.call (.long 0) } := fun q => absurd (isBuiltinObj_det q G (nm (cs "sys")) s0) (by decide +kernel)

/-! ### _imp.is_frozen(): an excluded module is one, an error for a name that is not there, the other way round -/
theorem isFrozen_wrong1 : ¬Law { fns with isFrozen := fun W n s => if (find_ W (some n) (some {}) s).1 = .excluded then (some W.true_, s) else isFrozen_ W n s } := fun q => absurd (isFrozen_det q G (nm (cs "ex")) s0) (by decide +kernel)
theorem isFrozen_wrong2 : ¬Law { fns with isFrozen := fun W n s => if (find_ W (some n) (some {}) s).1 = .notFound then (none, setError_ W .notFound (some n) s) else isFrozen_ W n s } := fun q => absurd (isFrozen_det q G (nm (cs "no")) s0) (by decide +kernel)
theorem isFrozen_wrong3 : ¬Law { fns with isFrozen := fun W => isFrozen_ { W with true_ := W.false_, false_ := W.true_ } } := fun q => absurd (isFrozen_det q G (nm (cs "zi")) s0) (by decide +kernel)

/-! ### _imp._frozen_module_names(): None, without the custom names, an empty list -/
theorem namesObj_wrong1 : ¬Law { fns with namesObj := fun W s => (some W.nothing, s) } := fun q => absurd (namesObj_det q G s0) (by decide +kernel)
theorem namesObj_wrong2 : ¬Law { fns with namesObj := fun W => names_ { W with custom := none } } := fun q => absurd (namesObj_det q G s0) (by decide +kernel)
theorem namesObj_wrong3 : ¬Law { fns with namesObj := fun W => W.call .newList } := fun q => absurd (namesObj_det q G s0) (by decide +kernel)
end PyLean.CoreLibs.Imf.Wrong
