import PyLean.TextLibs.Ut.ThreadingWrong
import PyLean.TextLibs.Ut.NcAttr

/-! The laws of Ut/Nc.lean and Ut/NcAttr.lean (NonCallableMock of Lib/unittest/mock.py), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The arguments of the calls f are other ones. -/
def reArg (f : String) (g : List V → List V) (m : M V) : M V := altered (renamed f fun c => { c with args := g c.args }) m
/-- `x[n] = v` puts v where n is k. -/
def storeAs (k : String) (v : V) (m : M V) : M V := reArg "[]=" (fun l => match l with | [d, n, x] => if n = st k then [d, n, v] else [d, n, x] | l => l) m

/-! ### __new__, __init__ -/
def NcNewL (p : V × NcArgs → M V) : Prop := Obeys (fun a => NcNewAt a.1 a.2) p
def ncNewA (a : V × NcArgs) : M V := ncNew a.1 a.2
theorem ncNew_law : NcNewL ncNewA := obeys fun _ _ _ _ => ncNew_iff
def nnW (sub async : A) : World := ckW [("__name__", .ok (st "C")), ("__doc__", ok), ("__new__", o 6)] [(.obj 6, o 9)] [("issubclass", sub), ("_is_async_obj", async), ("type", o 7), ("_safe_super", o 5)]
theorem ncNew_wrong {p} (a : NcArgs) (w) (d : look clNs (p (me1, a) w ab) ≠ look clNs (ncNewA (me1, a) w ab)) : ¬NcNewL p := not_obeys (f := ncNewA) (fun _ _ _ _ => ncNew_iff) clNs _ w ab d
/-- The spec is not asked: a mock of a coroutine function is no async mock. -/
theorem ncNew_wrong1 : ¬NcNewL (fun a => ncNewA (a.1, { a.2 with spec := none, specSet := none })) := ncNew_wrong { spec := some (.obj 3) } (nnW no yes) (by decide +kernel)
/-- Only spec is looked at, not spec_set. -/
theorem ncNew_wrong2 : ¬NcNewL (fun a => ncNewA (a.1, { a.2 with specSet := none })) := ncNew_wrong { specSet := some (.obj 3) } (nnW no yes) (by decide +kernel)
/-- AsyncMockMixin comes a second time, for a class that has it. -/
theorem ncNew_wrong3 : ¬NcNewL (fun a w s => ncNewA a { w with run := fun c s => if c.fn = cs "issubclass" then (no, s.attrs) else w.run c s } s) := ncNew_wrong { spec := some (.obj 3) } (nnW yes yes) (by decide +kernel)
/-- One class for all: no class of its own is made. -/
theorem ncNew_wrong4 : ¬NcNewL (fun a => altered (renamed "()" fun c => { c with args := [.obj 6, a.1] }) (ncNewA a)) := ncNew_wrong {} (nnW no no) (by decide +kernel)
/-- AsyncMockMixin stands behind the class. -/
theorem ncNew_wrong5 : ¬NcNewL (fun a => reArg "type" (fun l => match l with | [n, .cons x (.cons y .nil), d] => [n, V.list [y, x], d] | l => l) (ncNewA a)) := ncNew_wrong { spec := some (.obj 3) } (nnW no yes) (by decide +kernel)

def NcInitL (p : V × NcArgs → M V) : Prop := Obeys (fun a => NcInitAt a.1 a.2) p
def ncInitA (a : V × NcArgs) : M V := ncInit a.1 a.2
theorem ncInit_law : NcInitL ncInitA := obeys fun _ _ _ _ => ncInit_iff
def niW : World := ckW [("__dict__", o 5), ("_mock_add_spec", o 6), ("configure_mock", o 7), ("__init__", o 8)] [] [("_CallList", o 9), ("_safe_super", o 10)]
theorem ncInit_wrong {p} (a : NcArgs) (d : look clNs (p (me1, a) niW ab) ≠ look clNs (ncInitA (me1, a) niW ab)) : ¬NcInitL p := not_obeys (f := ncInitA) (fun _ _ _ _ => ncInit_iff) clNs _ niW ab d
/-- spec_set is handed on as it is, not as True. -/
theorem ncInit_wrong1 : ¬NcInitL (fun a => altered (renamed "()" fun c => match c.args with | [.obj 6, s, _, i, e] => { c with args := [.obj 6, s, dflt a.2.specSet .none, i, e] } | _ => c) (ncInitA a)) := ncInit_wrong { specSet := some (.obj 3) } (by decide +kernel)
/-- _eat_self is False when it is left out, also for a mock with a parent. -/
theorem ncInit_wrong2 : ¬NcInitL (fun a => ncInitA (a.1, { a.2 with eatSelf := some (dflt a.2.eatSelf (.bool false)) })) := ncInit_wrong { parent := some (.obj 3) } (by decide +kernel)
/-- The parent is not taken as _new_parent. -/
theorem ncInit_wrong3 : ¬NcInitL (fun a => storeAs "_mock_new_parent" (dflt a.2.newParent .none) (ncInitA a)) := ncInit_wrong { parent := some (.obj 3) } (by decide +kernel)
/-- The keyword arguments are dropped. -/
theorem ncInit_wrong4 : ¬NcInitL (fun a => ncInitA (a.1, { a.2 with kw := [] })) := ncInit_wrong { kw := [(cs "a", .int 1)] } (by decide +kernel)
/-- One dict of children for all mocks -/
theorem ncInit_wrong5 : ¬NcInitL (fun a => storeAs "_mock_children" (.dict (V.list [.int 0, .int 0, .dict .nil])) (ncInitA a)) := ncInit_wrong {} (by decide +kernel)
/-- The default of _new_name is None. -/
theorem ncInit_wrong6 : ¬NcInitL (fun a => ncInitA (a.1, { a.2 with newName := some (dflt a.2.newName .none) })) := ncInit_wrong {} (by decide +kernel)
/-- unsafe is not kept. -/
theorem ncInit_wrong7 : ¬NcInitL (fun a => ncInitA (a.1, { a.2 with unsafe_ := none })) := ncInit_wrong { unsafe_ := some (.bool true) } (by decide +kernel)

/-! ### _mock_add_spec, _mock_extend_spec_methods -/
abbrev SpecArgs := (V × V × V) × Option V × Option V
def SpecInL (p : SpecArgs → M V) : Prop := Obeys (fun a => AddSpecInAt a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2) p
def specInA (a : SpecArgs) : M V := addSpecIn a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2
theorem specIn_law : SpecInL specInA := obeys fun _ _ _ _ => addSpecIn_iff
def siW (mock list type sig un : A) : World := ckW [("__dict__", o 5)] [] [("_is_instance_mock", mock), ("_is_list", list), ("isinstance", type), ("type", o 6), ("repr", .ok (st "r")), ("_get_signature_object", sig), ("dir", .ok (listV [st "a"])), ("inspect.getattr_static", o 8), ("inspect.unwrap", un), ("iscoroutinefunction", yes)]
def aSig : A := .ok (V.list [.obj 11, .obj 12])
theorem specIn_wrong {p} (spec) (w) (d : look clNs (p ((me1, spec, .obj 3), none, none) w ab) ≠ look clNs (specInA ((me1, spec, .obj 3), none, none) w ab)) : ¬SpecInL p := not_obeys (f := specInA) (fun _ _ _ _ => addSpecIn_iff) clNs _ w ab d
/-- A mock is taken as a spec, as before 3.11. -/
theorem specIn_wrong1 : ¬SpecInL (fun a w s => specInA a { w with run := fun c s => if c.fn = cs "_is_instance_mock" then (no, s.attrs) else w.run c s } s) := specIn_wrong (.obj 2) (siW yes yes no aSig ok) (by decide +kernel)
/-- The class of an object is not looked for: _spec_class is the spec itself. -/
theorem specIn_wrong2 : ¬SpecInL (fun a => storeAs "_spec_class" a.1.2.1 (specInA a)) := specIn_wrong (.obj 2) (siW no no no aSig ok) (by decide +kernel)
/-- The whole pair is kept as the signature. -/
theorem specIn_wrong3 : ¬SpecInL (fun a => storeAs "_spec_signature" (V.list [.obj 11, .obj 12]) (specInA a)) := specIn_wrong (.obj 2) (siW no no no aSig ok) (by decide +kernel)
/-- A ValueError of unwrap goes on. -/
theorem specIn_wrong4 : ¬SpecInL (fun a w s => match specInA a w s with | (.ok v, s) => if s.log.any (fun c => c.fn = cs "inspect.unwrap") then (.error (valueX []), s) else (.ok v, s) | r => r) := specIn_wrong (.obj 2) (siW no no no aSig (.error (valueX []))) (by decide +kernel)
/-- The coroutine functions are not noted. -/
theorem specIn_wrong5 : ¬SpecInL (fun a w s => specInA a { w with run := fun c s => if c.fn = cs "iscoroutinefunction" then (no, s.attrs) else w.run c s } s) := specIn_wrong (.obj 2) (siW no no no aSig ok) (by decide +kernel)
/-- spec_set is dropped. -/
theorem specIn_wrong6 : ¬SpecInL (fun a => specInA ((a.1.1, a.1.2.1, .none), a.2)) := specIn_wrong .none (siW no no no aSig ok) (by decide +kernel)
def ExtendSpecL (p : V × V → M V) : Prop := Obeys (fun a => ExtendSpecAt a.1 a.2) p
def extendSpecA (a : V × V) : M V := extendSpec a.1 a.2
theorem extendSpec_law : ExtendSpecL extendSpecA := obeys fun _ _ _ _ => extendSpec_iff
def esW (old : A) : World := ckW [("__dict__", o 5), ("get", o 6), ("extend", o 7)] [(.obj 6, old)] [("bool", yes)]
theorem extendSpec_wrong {p} (old) (d : look clNs (p (me1, V.list [st "a"]) (esW old) ab) ≠ look clNs (extendSpecA (me1, V.list [st "a"]) (esW old) ab)) : ¬ExtendSpecL p := not_obeys (f := extendSpecA) (fun _ _ _ _ => extendSpec_iff) clNs _ _ ab d
/-- The new names take the place of the old ones. -/
theorem extendSpec_wrong1 : ¬ExtendSpecL (fun a => do let l ← iterM a.2; let v ← newM 0 (V.list l); let _ ← store a.1 "__dict__" (cs "_mock_methods") v; return .none) := extendSpec_wrong (o 8) (by decide +kernel)
/-- `append`: the names are one member. -/
theorem extendSpec_wrong2 : ¬ExtendSpecL (fun a => extendSpecA (a.1, V.list [a.2])) := extendSpec_wrong (o 8) (by decide +kernel)
/-- A mock without a spec stays one. -/
theorem extendSpec_wrong3 : ¬ExtendSpecL (fun a => do let m ← meth (← readP a.1 "__dict__") "get" [st "_mock_methods"]; if (← truthM m) = true then extendSpecA a else return .none) := extendSpec_wrong ok (by decide +kernel)

/-! ### reset_mock -/
abbrev ResetArgs := V × Option V × Option V × Option V
def ResetL (p : ResetArgs → Nat → World → S → Option (R V)) : Prop := ∀ a : ResetArgs, LoopFrom (ResetStepAt a.1 a.2.1 a.2.2.1 a.2.2.2) (.start, .none) (p a)
def resetMock (a : ResetArgs) (n : Nat) : World → S → Option (R V) := loopM (resetStep a.1 a.2.1 a.2.2.1 a.2.2.2) n (.start, .none)
theorem resetMock_law : ResetL resetMock := fun _ => loop_from resetStep_iff _
/-- One child, 21, and the return value r -/
def ncRsW (kid r : V) (vis state : A) : World := ckW [("_mock_children", o 5), ("values", o 6), ("_mock_return_value", .ok r), ("reset_mock", o 8), ("append", o 9)] [(.obj 6, .ok (V.list [kid]))] [("id", .ok (.int 77)), ("in", vis), ("isinstance", state), ("_is_instance_mock", yes), ("_CallList", o 10)]
theorem resetMock_wrong {p} (a : ResetArgs) (w)
    (d : (seen clNs (p a 5 w ab)).isSome = true ∧ (seen clNs (resetMock a 5 w ab)).isSome = true ∧ seen clNs (p a 5 w ab) ≠ seen clNs (resetMock a 5 w ab)) : ¬ResetL p := fun L =>
  loop_wrong (p := fun n _ => p a n) resetStep_iff clNs 5 (.start, .none) w ab d (L a)
/-- m with its calls seen otherwise -/
def alteredN (f : Call → Call) (m : Nat → World → S → Option (R V)) (n : Nat) (w : World) (s : S) : Option (R V) := (m n { w with run := fun c s => w.run (f c) { s with log := s.log.map f } } s).map fun r => (r.1, { r.2 with log := r.2.log.map f })
/-- return_value and side_effect are not handed on to the children. -/
theorem resetMock_wrong1 : ¬ResetL (fun a => alteredN (fun c => { c with kw := [] }) (resetMock a)) := resetMock_wrong (me1, none, some (.bool true), none) (ncRsW (.obj 21) (.obj 22) no no) (by decide +kernel)
/-- return_value=True is the default. -/
theorem resetMock_wrong2 : ¬ResetL (fun a => resetMock (a.1, a.2.1, some (dflt a.2.2.1 (.bool true)), a.2.2.2)) := resetMock_wrong (me1, none, none, none) (ncRsW (.obj 21) (.obj 22) no no) (by decide +kernel)
/-- `visited` is not looked at: a mock that is its own child is reset for ever. -/
theorem resetMock_wrong3 : ¬ResetL (fun a => resetMock (a.1, none, a.2.2)) := resetMock_wrong (me1, some (.obj 3), none, none) (ncRsW (.obj 21) (.obj 22) yes no) (by decide +kernel)
/-- A deleted child is asked too. -/
theorem resetMock_wrong4 : ¬ResetL (fun a n w s => (resetMock a n w s).map fun r => if r.2.log.any (fun c => c.args.contains (.meth (cs "_deleted"))) then (.error AE, r.2) else r) := resetMock_wrong (me1, none, none, none) (ncRsW (.meth (cs "_deleted")) (.obj 22) no no) (by decide +kernel)
/-- Each child gets a list of its own. -/
theorem resetMock_wrong5 : ¬ResetL (fun a => alteredN (fun c => if c.fn = cs "()" ∧ c.args.head? = some (.obj 8) then { c with args := [.obj 8] } else c) (resetMock a)) := resetMock_wrong (me1, some (.obj 3), none, none) (ncRsW (.obj 21) (.obj 22) no no) (by decide +kernel)
/-- The list is one that all calls share. -/
theorem resetMock_wrong6 : ¬ResetL (fun a n w s => resetMock (a.1, some (dflt a.2.1 (.dict (V.list [.int 0, .int 0, .nil]))), a.2.2) n w s) := resetMock_wrong (me1, none, none, none) (ncRsW (.obj 21) (.obj 22) no no) (by decide +kernel)

/-! ### configure_mock -/
def ConfigureL (p : V × Names → M V) : Prop := Obeys (fun a => ConfigureAt a.1 a.2) p
def configureA (a : V × Names) : M V := configure a.1 a.2
theorem configure_law : ConfigureL configureA := obeys fun _ _ _ _ => configure_iff
theorem configure_wrong {p} (k : Names) (w) (d : look clNs (p (me1, k) w ab) ≠ look clNs (configureA (me1, k) w ab)) : ¬ConfigureL p := not_obeys (f := configureA) (fun _ _ _ _ => configure_iff) clNs _ w ab d
def ncCoW (a : A) : World := ckW [("m", a), ("n", o 6)]
/-- In the order in which they are given: `m.x` may come before `m`. -/
theorem configure_wrong1 : ¬ConfigureL (fun a => putAll a.1 a.2) := configure_wrong [(cs "m.x", .int 1), (cs "m", .int 2)] (ncCoW (o 5)) (by decide +kernel)
/-- A name with a dot is one attribute. -/
theorem configure_wrong2 : ¬ConfigureL (fun a => do for p in (CoreLibs.InspectMod.byName (byDots a.2)).map (·.2) do let _ ← setN a.1 p.1 p.2
                                                    return .none) := configure_wrong [(cs "m.x", .int 1)] (ncCoW (o 5)) (by decide +kernel)
/-- Only two names are looked at. -/
theorem configure_wrong3 : ¬ConfigureL (fun a => configureA (a.1, a.2.map fun p => (joinC 46 ((splitC 46 p.1).take 2), p.2))) := configure_wrong [(cs "m.n.x", .int 1)] (ncCoW (o 5)) (by decide +kernel)
/-- By the names, not by the number of dots -/
theorem configure_wrong4 : ¬ConfigureL (fun a => putAll a.1 (CoreLibs.InspectMod.byName a.2)) := configure_wrong [(cs "z", .int 1), (cs "a.b", .int 2)] (ncCoW (o 5)) (by decide +kernel)
/-- An error is let pass. -/
theorem configure_wrong5 : ¬ConfigureL (fun a => quiet (configureA a)) := configure_wrong [(cs "m.x", .int 1)] (ncCoW (.ok (.int 5))) (by decide +kernel)

/-! ### __getattr__ -/
def GetAttrL (p : V × T → M V) : Prop := Obeys (fun a => GetAttrAt a.1 a.2) p
def getAttrA (a : V × T) : M V := getAttrU a.1 a.2
theorem getAttr_law : GetAttrL getAttrA := obeys fun _ _ _ _ => getAttrU_iff
def gaW (methods kid wraps isIn state auto : A) : World := ckW [("_mock_methods", methods), ("_mock_unsafe", no), ("_mock_children", o 5), ("get", o 6), ("_mock_wraps", wraps), ("a", o 12), ("_get_child_mock", o 8), ("spec", o 13), ("spec_set", ok), ("instance", no), ("parent", ok), ("name", ok), ("__dict__", o 14)]
  [(.obj 6, kid), (.obj 8, o 9)] [("in", isIn), ("bool", yes), ("isinstance", state), ("create_autospec", auto), ("repr", .ok (st "r"))]
theorem getAttr_wrong {p} (n : String) (w) (d : look clNs (p (me1, cs n) w ab) ≠ look clNs (getAttrA (me1, cs n) w ab)) : ¬GetAttrL p := not_obeys (f := getAttrA) (fun _ _ _ _ => getAttrU_iff) clNs _ w ab d
/-- A name that is not in the spec gives a child. -/
theorem getAttr_wrong1 : ¬GetAttrL (fun a => if isMagicT a.2 = true then raise (attrX a.2) else unlessTypo a.1 a.2) := getAttr_wrong "a" (gaW (o 4) ok ok no no ok) (by decide +kernel)
/-- `assert_foo` is an attribute like others. -/
theorem getAttr_wrong2 : ¬GetAttrL (fun a => do if (← readP a.1 "_mock_methods") = .none then lockedChild a.1 a.2 else getAttrA a) := getAttr_wrong "assert_foo" (gaW ok ok ok no no ok) (by decide +kernel)
/-- `called_once` is let pass, as before 3.12. -/
theorem getAttr_wrong3 : ¬GetAttrL (fun a => if a.2 ∈ denyNames then getAttrA (a.1, cs "a") else getAttrA a) := getAttr_wrong "called_once" (gaW ok ok ok no no ok) (by decide +kernel)
/-- The child is not kept: each reading gives another one. -/
theorem getAttr_wrong4 : ¬GetAttrL (fun a => without "[]=" (getAttrA a)) := getAttr_wrong "a" (gaW ok ok ok no no ok) (by decide +kernel)
/-- The lock stays taken after an exception. -/
theorem getAttr_wrong5 : ¬GetAttrL (fun a => fun w s => match getAttrA a w s with | (.error e, s) => (.error e, { s with log := s.log.filter fun c => c.fn ≠ cs "NonCallableMock._lock.__exit__" }) | r => r) := getAttr_wrong "a" (gaW ok (.ok (.meth (cs "_deleted"))) ok no no ok) (by decide +kernel)
/-- The attribute of the wrapped object is not looked up. -/
theorem getAttr_wrong6 : ¬GetAttrL (fun a w s => getAttrA a { w with run := fun c s => if c.args = [me1, st "_mock_wraps"] then (ok, s.attrs) else w.run c s } s) := getAttr_wrong "a" (gaW ok ok (o 7) no no ok) (by decide +kernel)
/-- An InvalidSpecError of create_autospec goes on as it is. -/
theorem getAttr_wrong7 : ¬GetAttrL (fun a w s => match getAttrA a w s with | (.error e, s) => (.error (if e.is "InvalidSpecError" = true then specX [] else e), s) | r => r) := getAttr_wrong "a" (gaW ok (o 7) ok no yes (.error (specX []))) (by decide +kernel)

/-! ### _extract_mock_name, __repr__ -/
def MockNameL (p : Kinds → V → Nat → World → S → Option (R V)) : Prop := ∀ k a, LoopFrom (ClimbAt k a) none (p k a)
def mockNameN (k : Kinds) (a : V) (n : Nat) : World → S → Option (R V) := loopM (climbStep k a) n none
theorem mockName_law : MockNameL mockNameN := fun _ _ => loop_from climb_iff _
/-- Two mocks, 2 over 1: a name for each, and the name of the upper one -/
def ncNaW (a b n : V) : World := ⟨fun c s => ((match c.args with
  | [.obj k, .str x] => if x = cs "_mock_new_name" then .ok (if k = 1 then a else b) else if x = cs "_mock_new_parent" then .ok (if k = 1 then .obj 2 else .none) else .ok n
  | _ => ok), s.attrs), fun _ _ => ([], none)⟩
/-- The type of each object is C, but that of 9 is a subclass of str with the text n in it. -/
def kj : Kinds := { name := fun _ => cs "C", base := fun n => if n = 9 then some (st "n") else none }
theorem mockName_wrong {p} (w) (d : (seen clNs (p kj me1 5 w ab)).isSome = true ∧ (seen clNs (mockNameN kj me1 5 w ab)).isSome = true ∧ seen clNs (p kj me1 5 w ab) ≠ seen clNs (mockNameN kj me1 5 w ab)) : ¬MockNameL p := fun L =>
  loop_wrong (p := fun n _ => p kj me1 n) climb_iff clNs 5 none w ab d (L kj me1)
def renamedTo (f : V → V) (m : Nat → World → S → Option (R V)) (n : Nat) (w : World) (s : S) : Option (R V) := (m n w s).map fun r => (match r.1 with | .ok v => .ok (f v) | .error e => .error e, r.2)
/-- A dot before '()': `mock.()` -/
theorem mockName_wrong1 : ¬MockNameL (fun k a => renamedTo (fun v => if v = st "mock()" then st "mock.()" else v) (mockNameN k a)) := mockName_wrong (ncNaW (st "()") (st "") .none) (by decide +kernel)
/-- The name of the uppermost mock is not looked at. -/
theorem mockName_wrong2 : ¬MockNameL (fun k a => renamedTo (fun _ => st "mock.a") (mockNameN k a)) := mockName_wrong (ncNaW (st "a") (st "") (st "m")) (by decide +kernel)
/-- A name that is no text is written as its str(). -/
theorem mockName_wrong3 : ¬MockNameL (fun k a n w s => (mockNameN k a n w s).map fun r => (match r.1 with | .error _ => .ok (st "5.a") | r => r, r.2)) := mockName_wrong (ncNaW (st "a") (st "") (.int 5)) (by decide +kernel)
/-- The names from the inner to the outer one -/
theorem mockName_wrong4 : ¬MockNameL (fun k a => renamedTo (fun v => if v = st "m.a" then st "a.m" else v) (mockNameN k a)) := mockName_wrong (ncNaW (st "a") (st "") (st "m")) (by decide +kernel)
/-- The world of one mock without a parent, whose name is an object -/
def ncOne (n : V) : World := ⟨fun c s => ((match c.args with | [_, .str x] => if x = cs "_mock_name" then .ok n else if x = cs "_mock_new_parent" then .ok .none else .ok (st "") | _ => .ok (.bool true)), s.attrs), fun _ _ => ([], none)⟩
/-- Each object is called a list in the error of join. -/
theorem mockName_wrong5 : ¬MockNameL (fun _ => mockNameN { name := fun _ => cs "list" }) := mockName_wrong (ncOne (.obj 8)) (by decide +kernel)
/-- An instance of a subclass of str is no text for join. -/
theorem mockName_wrong6 : ¬MockNameL (fun k => mockNameN { k with base := fun _ => none }) := mockName_wrong (ncOne (.obj 9)) (by decide +kernel)
def MockReprL (p : V → M V) : Prop := Obeys MockReprAt p
theorem mockRepr_law : MockReprL mockRepr := obeys fun _ _ _ _ => mockRepr_iff
def mrW (n spec set : A) : World := ckW [("_extract_mock_name", o 5), ("_spec_class", spec), ("_spec_set", set), ("__name__", .ok (st "C"))] [(.obj 5, n)] [("type", o 6), ("id", .ok (.int 9))]
theorem mockRepr_wrong {p} (w) (d : look clNs (p me1 w ab) ≠ look clNs (mockRepr me1 w ab)) : ¬MockReprL p := not_obeys (At := MockReprAt) (fun _ _ _ _ => mockRepr_iff) clNs _ w ab d
/-- The default name is written too. -/
theorem mockRepr_wrong1 : ¬MockReprL (fun a => swap (st "<C id='9'>") (st "<C name='mock' id='9'>") (mockRepr a)) := mockRepr_wrong (mrW (.ok (st "mock")) ok no) (by decide +kernel)
/-- `spec=` also for spec_set -/
theorem mockRepr_wrong2 : ¬MockReprL (fun a w s => mockRepr a { w with run := fun c s => if c.args = [me1, st "_spec_set"] then (no, s.attrs) else w.run c s } s) := mockRepr_wrong (mrW (.ok (st "mock")) (o 7) yes) (by decide +kernel)
/-- The name without quotes -/
theorem mockRepr_wrong3 : ¬MockReprL (fun a => swap (st "<C name='a' id='9'>") (st "<C name=a id='9'>") (mockRepr a)) := mockRepr_wrong (mrW (.ok (st "a")) ok no) (by decide +kernel)
/-- The number without quotes -/
theorem mockRepr_wrong4 : ¬MockReprL (fun a => swap (st "<C id='9'>") (st "<C id=9>") (mockRepr a)) := mockRepr_wrong (mrW (.ok (st "mock")) ok no) (by decide +kernel)

/-! ### __dir__ -/
def MockDirL (p : V × V → M V) : Prop := Obeys (fun a => MockDirAt a.1 a.2) p
def mockDirA (a : V × V) : M V := mockDir a.1 a.2
theorem mockDir_law : MockDirL mockDirA := obeys fun _ _ _ _ => mockDir_iff
def nameList (l : List String) : V := listV (l.map fun t => st t)
def mdW (methods : A) : World := ckW [("_mock_methods", methods), ("__dict__", .ok (nameList ["_p", "__len__"])), ("_mock_children", o 6), ("items", o 7)] [(.obj 7, .ok (V.list [V.list [st "z", .meth (cs "_deleted")], V.list [st "c", .obj 9]]))] [("type", o 5), ("dir", .ok (nameList ["b", "_q", "b"]))]
theorem mockDir_wrong {p} (f) (w) (d : look clNs (p (me1, f) w ab) ≠ look clNs (mockDirA (me1, f) w ab)) : ¬MockDirL p := not_obeys (f := mockDirA) (fun _ _ _ _ => mockDir_iff) clNs _ w ab d
/-- The names with `_` at the front are not left out. -/
theorem mockDir_wrong1 : ¬MockDirL (fun a => fun w s => match mockDirA a w s with | (.ok _, s) => (.ok (newV s 0 (V.list [st "__len__", st "_p", st "_q", st "b", st "c"])), s) | r => r) := mockDir_wrong (.bool true) (mdW ok) (by decide +kernel)
/-- FILTER_DIR is not looked at. -/
theorem mockDir_wrong2 : ¬MockDirL (fun a => mockDirA (a.1, .bool true)) := mockDir_wrong (.bool false) (mdW ok) (by decide +kernel)
/-- The spec is not looked at. -/
theorem mockDir_wrong3 : ¬MockDirL (fun a w s => mockDirA a { w with run := fun c s => if c.args = [me1, st "_mock_methods"] then (ok, s.attrs) else w.run c s } s) := mockDir_wrong (.bool true) (mdW (.ok (nameList ["a"]))) (by decide +kernel)
/-- A tuple of names is taken as a list. -/
theorem mockDir_wrong4 : ¬MockDirL (fun a w s => mockDirA a { w with run := fun c s => if c.args = [me1, st "_mock_methods"] then (.ok (nameList ["a"]), s.attrs) else w.run c s } s) := mockDir_wrong (.bool true) (mdW (.ok (V.list [st "a"]))) (by decide +kernel)
/-- A deleted child is shown. -/
theorem mockDir_wrong5 : ¬MockDirL (fun a => fun w s => match mockDirA a w s with | (.ok _, s) => (.ok (newV s 0 (V.list [st "__len__", st "b", st "c", st "z"])), s) | r => r) := mockDir_wrong (.bool true) (mdW ok) (by decide +kernel)
/-- The new list that _mock_extend_spec_methods has stored is not looked at. -/
theorem mockDir_wrong6 : ¬MockDirL (fun a w s => mockDirA a { w with run := fun c s => if c.args = [me1, st "_mock_methods"] then (ok, s.attrs) else w.run c s } s) := mockDir_wrong (.bool true) (mdW (.ok (.dict (V.list [.int 3, .int 0, V.list [st "f"]])))) (by decide +kernel)

/-! ### __setattr__, __delattr__ -/
def SetAttrL (p : V × T × V → M V) : Prop := Obeys (fun a => SetAttrAt a.1 a.2.1 a.2.2) p
def setAttrA (a : V × T × V) : M V := setAttrU a.1 a.2.1 a.2.2
theorem setAttr_law : SetAttrL setAttrA := obeys fun _ _ _ _ => setAttrU_iff
def ncSaW (set methods isIn mock sealed : A) : World := ckW [("_spec_set", set), ("_mock_methods", methods), ("__dict__", o 5), ("_mock_children", o 6), ("_mock_sealed", sealed), ("_extract_mock_name", o 7)] [(.obj 7, .ok (st "m"))]
  [("in", isIn), ("_is_instance_mock", mock), ("isinstance", no), ("_check_and_set_parent", mock), ("type", o 8), ("_get_method", o 9)]
theorem setAttr_wrong {p} (n : String) (w) (d : look clNs (p (me1, cs n, .obj 3) w ab) ≠ look clNs (setAttrA (me1, cs n, .obj 3) w ab)) : ¬SetAttrL p := not_obeys (f := setAttrA) (fun _ _ _ _ => setAttrU_iff) clNs _ w ab d
/-- spec_set hinders nothing. -/
theorem setAttr_wrong1 : ¬SetAttrL (fun a => if a.2.1 ∈ allowedNames then setAttrA a else setOther a.1 a.2.1 a.2.2) := setAttr_wrong "a" (ncSaW yes (o 4) no no no) (by decide +kernel)
/-- A magic method is set on the object, where Python does not look for it. -/
theorem setAttr_wrong2 : ¬SetAttrL (fun a => without "setattr" (setAttrA a)) := setAttr_wrong "__len__" (ncSaW no ok no no no) (by decide +kernel)
/-- __init__ and the like are let pass. -/
theorem setAttr_wrong3 : ¬SetAttrL (fun a => if a.2.1 ∈ unsupportedMagics then setEnd a.1 a.2.1 a.2.2 else setAttrA a) := setAttr_wrong "__init__" (ncSaW no ok no no no) (by decide +kernel)
/-- A mock as the value is no child: its calls are not recorded. -/
theorem setAttr_wrong4 : ¬SetAttrL (fun a => without "[]=" (setAttrA a)) := setAttr_wrong "a" (ncSaW no ok no yes no) (by decide +kernel)
/-- A sealed mock takes each attribute. -/
theorem setAttr_wrong5 : ¬SetAttrL (fun a w s => setAttrA a { w with run := fun c s => if c.args = [me1, st "_mock_sealed"] then (no, s.attrs) else w.run c s } s) := setAttr_wrong "a" { ncSaW no ok no no yes with run := fun c s => if c.args = [me1, st "a"] then (.error AE, s.attrs) else (ncSaW no ok no no yes).run c s } (by decide +kernel)
/-- The function that is stored is the value itself, which does not get the mock as its first argument. -/
theorem setAttr_wrong6 : ¬SetAttrL (fun a => reArg "object.__setattr__" (fun l => l.take 2 ++ [a.2.2]) (setAttrA a)) := setAttr_wrong "__len__" (ncSaW no ok no no no) (by decide +kernel)
def MagicRunL (p : V × V × List V × Names → M V) : Prop := Obeys (fun a => MagicRunAt a.1 a.2.1 a.2.2.1 a.2.2.2) p
def magicRunA (a : V × V × List V × Names) : M V := magicRun a.1 a.2.1 a.2.2.1 a.2.2.2
theorem magicRun_law : MagicRunL magicRunA := obeys fun _ _ _ _ => magicRun_iff
theorem magicRun_wrong {p} (d : look clNs (p (me1, .obj 3, [.int 1], [(cs "k", .int 2)]) (ckW [] [(.obj 3, o 5)]) ab) ≠ look clNs (magicRunA (me1, .obj 3, [.int 1], [(cs "k", .int 2)]) (ckW [] [(.obj 3, o 5)]) ab)) : ¬MagicRunL p := not_obeys (f := magicRunA) (fun _ _ _ _ => magicRun_iff) clNs _ _ ab d
/-- Without the mock -/
theorem magicRun_wrong1 : ¬MagicRunL (fun a => callV a.2.1 a.2.2.1 a.2.2.2) := magicRun_wrong (by decide +kernel)
/-- Without the keyword arguments -/
theorem magicRun_wrong2 : ¬MagicRunL (fun a => callV a.2.1 (a.1 :: a.2.2.1)) := magicRun_wrong (by decide +kernel)
/-- The answer is lost. -/
theorem magicRun_wrong3 : ¬MagicRunL (fun a => lost (magicRunA a)) := magicRun_wrong (by decide +kernel)
def DelAttrL (p : V × T → M V) : Prop := Obeys (fun a => DelAttrAt a.1 a.2) p
def delAttrA (a : V × T) : M V := delAttrU a.1 a.2
theorem delAttr_law : DelAttrL delAttrA := obeys fun _ _ _ _ => delAttrU_iff
def daW (kid isIn : A) : World := ckW [("_mock_children", o 5), ("get", o 6), ("__dict__", o 7), ("__delattr__", o 8)] [(.obj 6, kid)] [("in", isIn), ("type", o 9), ("_safe_super", o 10)]
theorem delAttr_wrong {p} (n : String) (w) (d : look clNs (p (me1, cs n) w ab) ≠ look clNs (delAttrA (me1, cs n) w ab)) : ¬DelAttrL p := not_obeys (f := delAttrA) (fun _ _ _ _ => delAttrU_iff) clNs _ w ab d
/-- The name is only taken out: the next reading makes a new child. -/
theorem delAttr_wrong1 : ¬DelAttrL (fun a => without "[]=" (delAttrA a)) := delAttr_wrong "a" (daW (.ok (.meth (cs "_missing"))) no) (by decide +kernel)
/-- A second deletion is no error. -/
theorem delAttr_wrong2 : ¬DelAttrL (fun a => quiet (delAttrA a)) := delAttr_wrong "a" (daW (.ok (.meth (cs "_deleted"))) no) (by decide +kernel)
/-- A name that was never asked for is an error. -/
theorem delAttr_wrong3 : ¬DelAttrL (fun a w s => match delAttrA a w s with | (.ok _, s) => if s.log.any (fun c => c.fn = cs "del []") then (.ok .none, s) else (.error (attrX a.2), s) | r => r) := delAttr_wrong "a" (daW (.ok (.meth (cs "_missing"))) no) (by decide +kernel)
/-- A magic method stays on the class. -/
theorem delAttr_wrong4 : ¬DelAttrL (fun a => delRest a.1 a.2) := delAttr_wrong "__len__" (daW (.ok (.obj 3)) yes) (by decide +kernel)

/-! ### _get_child_mock -/
def ChildMockL (p : V × Names → M V) : Prop := Obeys (fun a => ChildMockAt a.1 a.2) p
def childMockA (a : V × Names) : M V := childMock a.1 a.2
theorem childMock_law : ChildMockL childMockA := obeys fun _ _ _ _ => childMock_iff
/-- subs: the classes that the type of the mock is a subclass of -/
def ncCmW (sealed isIn methods : A) (subs : List String) : World := ⟨fun c s => if c.fn = cs "issubclass" then (.ok (.bool (subs.any fun n => c.args.contains (cls n))), s.attrs) else
  (ckW [("_mock_sealed", sealed), ("_extract_mock_name", o 4), ("__dict__", o 5), ("_mock_methods", methods), ("__mro__", .ok (V.list [.obj 21, .obj 22]))] [(.obj 4, .ok (st "m")), (.obj 22, o 23)] [("in", isIn), ("[]", o 6), ("type", o 7), ("AsyncMock", o 8), ("MagicMock", o 9), ("Mock", o 10)]).run c s, fun _ _ => ([], none)⟩
def nm (t : String) : Names := [(cs "name", st t), (cs "_new_name", st t)]
theorem childMock_wrong {p} (k : Names) (w) (d : look clNs (p (me1, k) w ab) ≠ look clNs (childMockA (me1, k) w ab)) : ¬ChildMockL p := not_obeys (f := childMockA) (fun _ _ _ _ => childMock_iff) clNs _ w ab d
/-- A sealed mock makes children. -/
theorem childMock_wrong1 : ¬ChildMockL (fun a w s => childMockA a { w with run := fun c s => if c.args = [me1, st "_mock_sealed"] then (no, s.attrs) else w.run c s } s) := childMock_wrong (nm "a") (ncCmW yes no ok []) (by decide +kernel)
/-- A coroutine function of the spec gives a plain mock. -/
theorem childMock_wrong2 : ¬ChildMockL (fun a w s => childMockA a { w with run := fun c s => if c.fn = cs "in" then (no, s.attrs) else w.run c s } s) := childMock_wrong (nm "a") (ncCmW no yes ok ["NonCallableMock"]) (by decide +kernel)
/-- `type(self)` for a callable mock: the class that was made for this one object -/
theorem childMock_wrong3 : ¬ChildMockL (fun a => altered (renamed "()" fun c => match c.args with | [.obj 22] => { c with args := [.obj 21] } | _ => c) (childMockA a)) := childMock_wrong (nm "a") (ncCmW no no ok ["CallableMixin"]) (by decide +kernel)
/-- The children of a NonCallableMagicMock cannot be called. -/
theorem childMock_wrong4 : ¬ChildMockL (fun a => altered (renamed "MagicMock" fun c => { c with fn := cs "NonCallableMagicMock" }) (childMockA a)) := childMock_wrong (nm "a") (ncCmW no no ok ["NonCallableMagicMock", "NonCallableMock"]) (by decide +kernel)
/-- __aenter__ of a MagicMock is a MagicMock. -/
theorem childMock_wrong5 : ¬ChildMockL (fun a => altered (renamed "AsyncMock" fun c => { c with fn := cs "MagicMock" }) (childMockA a)) := childMock_wrong (nm "__aenter__") (ncCmW no no ok ["MagicMock", "CallableMixin"]) (by decide +kernel)
/-- The keyword arguments are dropped. -/
theorem childMock_wrong6 : ¬ChildMockL (fun a => altered (fun c => { c with kw := [] }) (childMockA a)) := childMock_wrong (nm "a") (ncCmW no no ok ["CallableMixin"]) (by decide +kernel)
/-- The text of the error names no attribute. -/
theorem childMock_wrong7 : ¬ChildMockL (fun a => childMockA (a.1, a.2.filter fun p => p.1 ≠ cs "name")) := childMock_wrong (nm "a") (ncCmW yes no ok []) (by decide +kernel)

/-! ### What the entries say -/
def NcMakeHere : Prop := NcNewL ncNewA ∧ NcInitL ncInitA ∧ SpecInL specInA ∧ ExtendSpecL extendSpecA
theorem ncMakeHere : NcMakeHere := ⟨ncNew_law, ncInit_law, specIn_law, extendSpec_law⟩
def NcUseHere : Prop := ResetL resetMock ∧ ConfigureL configureA ∧ MockNameL mockNameN ∧ MockReprL mockRepr ∧ MockDirL mockDirA
theorem ncUseHere : NcUseHere := ⟨resetMock_law, configure_law, mockName_law, mockRepr_law, mockDir_law⟩
def NcAttrHere : Prop := GetAttrL getAttrA ∧ SetAttrL setAttrA ∧ MagicRunL magicRunA ∧ DelAttrL delAttrA ∧ ChildMockL childMockA
theorem ncAttrHere : NcAttrHere := ⟨getAttr_law, setAttr_law, magicRun_law, delAttr_law, childMock_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
