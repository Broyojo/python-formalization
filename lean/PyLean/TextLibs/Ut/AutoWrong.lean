import PyLean.TextLibs.Ut.PatchWrong
import PyLean.TextLibs.Ut.Auto
import PyLean.TextLibs.Ut.AutoMagic

/-! The laws of Ut/AutoMagic.lean and Ut/Auto.lean (_mock_set_magics, create_autospec, _must_skip and _SpecState of Lib/unittest/mock.py), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _mock_set_magics -/
abbrev TmArgs := List T × List T × V
def TheMagicsL (p : TmArgs → M V) : Prop := Obeys (fun a => TheMagicsAt a.1 a.2.1 a.2.2) p
def theMagicsA (a : TmArgs) : M V := theMagics a.1 a.2.1 a.2.2
theorem theMagics_law : TheMagicsL theMagicsA := obeys fun _ _ _ _ => theMagics_iff
def tmagA : TmArgs := ([cs "__len__", cs "__int__"], [cs "__aenter__"], me1)
/-- m is _mock_methods, d the names that the class has, b whether a name that is not wanted is in the class -/
def tmagW (m : A) (d : List V) (b : A) : World := ckW [("_mock_methods", m), ("__dict__", .ok (V.list d))] [] [("type", o 5), ("MagicProxy", o 7), ("in", b)]
/-- __dict__ of the class is an object of its own, which is asked with `in` and iter. -/
def tmagD (m : A) (d : List V) (b : A) : World := ckW [("_mock_methods", m), ("__dict__", o 6)] [] [("type", o 5), ("MagicProxy", o 7), ("in", b), ("iter", .ok (V.list d))]
theorem theMagics_wrong {p} (w) (d : look clNs (p tmagA w ab) ≠ look clNs (theMagicsA tmagA w ab)) : ¬TheMagicsL p := not_obeys (f := theMagicsA) (fun _ _ _ _ => theMagics_iff) clNs _ w ab d
/-- The names of the async methods are left out. -/
theorem theMagics_wrong1 : ¬TheMagicsL (fun a => theMagicsA (a.1, [], a.2.2)) := theMagics_wrong (tmagW ok [] no) (by decide +kernel)
/-- The spec is not looked at: the mock gets each magic method. -/
theorem theMagics_wrong2 : ¬TheMagicsL (fun a => putNew a.2.2 (a.1 ++ a.2.1.filter (· ∉ a.1))) := theMagics_wrong (tmagD (.ok (V.list [st "__len__"])) [] no) (by decide +kernel)
/-- A name that the spec has not stays. -/
theorem theMagics_wrong3 : ¬TheMagicsL (fun a => without "delattr" (theMagicsA a)) := theMagics_wrong (tmagD (.ok (V.list [st "__len__"])) [] yes) (by decide +kernel)
/-- What the class has already is overwritten. -/
theorem theMagics_wrong4 : ¬TheMagicsL (fun a => faked (isFn "iter") (.ok .nil) (theMagicsA a)) := theMagics_wrong (tmagD ok [st "__len__"] no) (by decide +kernel)
/-- An empty list of names counts as none. -/
theorem theMagics_wrong5 : ¬TheMagicsL (fun a => do if (← truthM (← getOr a.2.2 "_mock_methods" .none)) = false then putNew a.2.2 (a.1 ++ a.2.1.filter (· ∉ a.1)) else theMagicsA a) := theMagics_wrong (tmagD (.ok .nil) [] no) (by decide +kernel)
/-- The methods are set on the mock itself: the interpreter does not find them there. -/
theorem theMagics_wrong6 : ¬TheMagicsL (fun a => reArg "setattr" (fun l => a.2.2 :: l.drop 1) (theMagicsA a)) := theMagics_wrong (tmagD ok [] no) (by decide +kernel)

/-! ### _SpecState, _must_skip -/
abbrev StArgs := V × StateArgs
def StateInitL (p : StArgs → M V) : Prop := Obeys (fun a => StateInitAt a.1 a.2) p
def stateInitA (a : StArgs) : M V := stateInit a.1 a.2
theorem stateInit_law : StateInitL stateInitA := obeys fun _ _ _ _ => stateInit_iff
def sW0 : World := ckW [] [] []
theorem stateInit_wrong {p} (a : StateArgs) (d : look clNs (p (me1, a) sW0 ab) ≠ look clNs (stateInitA (me1, a) sW0 ab)) : ¬StateInitL p := not_obeys (f := stateInitA) (fun _ _ _ _ => stateInit_iff) clNs _ sW0 ab d
theorem stateInit_wrong1 : ¬StateInitL (fun a => stateInitA (a.1, { a.2 with specSet := some (dflt a.2.specSet .none) })) := stateInit_wrong { spec := .obj 2 } (by decide +kernel)
/-- The fifth argument is the instance, as create_autospec takes it to be. -/
theorem stateInit_wrong2 : ¬StateInitL (fun a => stateInitA (a.1, { a.2 with ids := a.2.inst, inst := a.2.ids })) := stateInit_wrong { spec := .obj 2, ids := some (.bool true) } (by decide +kernel)
theorem stateInit_wrong3 : ¬StateInitL (fun a => stateInitA (a.1, { a.2 with parent := none })) := stateInit_wrong { spec := .obj 2, parent := some (.obj 3) } (by decide +kernel)
theorem stateInit_wrong4 : ¬StateInitL (fun a => stateInitA (a.1, { a.2 with name := a.2.parent, parent := a.2.name })) := stateInit_wrong { spec := .obj 2, name := some (st "a") } (by decide +kernel)
abbrev SkArgs := V × T × V
def MustSkipL (p : SkArgs → M V) : Prop := Obeys (fun a => MustSkipAt a.1 a.2.1 a.2.2) p
def mustSkipA (a : SkArgs) : M V := mustSkip a.1 a.2.1 a.2.2
theorem mustSkip_law : MustSkipL mustSkipA := obeys fun _ _ _ _ => mustSkip_iff
def skA : SkArgs := (.obj 2, cs "a", .int 1)
/-- t: is the spec a class, and what is found a staticmethod or a function? i: is the name in the __dict__ of the object? r: what is found in the only class -/
def skW (t i r : A) : World := ckW [("__dict__", o 5), ("__class__", o 3), ("__mro__", .ok (V.list [.obj 4])), ("get", o 6)] [(.obj 6, r)] [("isinstance", t), ("in", i)]
theorem mustSkip_wrong {p} (w) (d : look clNs (p skA w ab) ≠ look clNs (mustSkipA skA w ab)) : ¬MustSkipL p := not_obeys (f := mustSkipA) (fun _ _ _ _ => mustSkip_iff) clNs _ w ab d
/-- self is skipped for an instance too. -/
theorem mustSkip_wrong1 : ¬MustSkipL (fun a => mustSkipA (a.1, a.2.1, .bool true)) := mustSkip_wrong (skW yes no dfl) (by decide +kernel)
/-- What the object itself has is not looked at. -/
theorem mustSkip_wrong2 : ¬MustSkipL (fun a => faked (isFn "in") no (mustSkipA a)) := mustSkip_wrong (skW no yes dfl) (by decide +kernel)
/-- A name that no class has is not skipped. -/
theorem mustSkip_wrong3 : ¬MustSkipL (fun a => do let r ← mustSkipA a; if r = a.2.2 then return .bool false else return r) := mustSkip_wrong (skW yes no dfl) (by decide +kernel)
/-- A staticmethod has a self. -/
theorem mustSkip_wrong4 : ¬MustSkipL (fun a => do let _ ← mustSkipA a; return a.2.2) := mustSkip_wrong (skW yes no (o 7)) (by decide +kernel)
/-- An object without a __dict__ is an error. -/
theorem mustSkip_wrong5 : ¬MustSkipL (fun a => do if (← isA "isinstance" [a.1, cls "type"]) = false then do if (← inM (.str a.2.1) (← readP a.1 "__dict__")) = true then return .bool false else skipFrom (← readP a.1 "__class__") (.str a.2.1) a.2.2 else skipFrom a.1 (.str a.2.1) a.2.2) :=
  mustSkip_wrong { skW no no dfl with run := fun c s => if c.args = [.obj 2, st "__dict__"] then (.error AE, s.attrs) else (skW no no dfl).run c s } (by decide +kernel)

/-! ### create_autospec -/
def CreateAutoL (p : AutoArgs → M V) : Prop := Obeys CreateAutoAt p
theorem createAuto_law : CreateAutoL createAuto := obeys fun _ _ _ _ => createAuto_iff
def isOf (n : String) (c : Call) : Bool := decide (c.fn = cs "isinstance") && decide (c.args.drop 1 = [if n = "type" then cls "type" else funcTypes])
/-- The spec is the object 2 with one attribute a, which is the object 11; the mock is 20. l goes first. -/
def auW (l : List (String × A)) (kids : A := o 21) (a : A := o 11) : World := ckW [("a", a), ("_mock_children", kids), ("_mock_extend_spec_methods", o 22), ("configure_mock", o 23), ("mock", o 24), ("name", .ok (st "f")), ("type", o 25)] []
  (l ++ [("dir", .ok (V.list [st "a"])), ("_is_list", no), ("isinstance", no), ("_is_instance_mock", no), ("_is_async_func", no), ("is_dataclass", no), ("fields", .ok (V.list [.obj 26])), ("inspect.isdatadescriptor", no), ("_callable", yes), ("_instance_callable", yes), ("_is_magic", no),
    ("iscoroutinefunction", no), ("_SpecState", o 27), ("MagicMock", o 20), ("NonCallableMagicMock", o 20), ("AsyncMock", o 20), ("create_autospec", o 28), ("_must_skip", yes), ("_set_signature", o 29), ("_set_async_signature", o 30), ("repr", .ok (st "r")), ("type", o 31)])
theorem createAuto_wrong {p} (a : AutoArgs) (w) (d : look clNs (p a w ab) ≠ look clNs (createAuto a w ab)) : ¬CreateAutoL p := not_obeys (At := CreateAutoAt) (fun _ _ _ _ => createAuto_iff) clNs _ w ab d
/-- unsafe=True is the default. -/
theorem createAuto_wrong1 : ¬CreateAutoL (fun a => createAuto { a with unsafe_ := some (dflt a.unsafe_ (.bool true)) }) := createAuto_wrong { spec := .obj 2 } (auW []) (by decide +kernel)
/-- instance=True is the default. -/
theorem createAuto_wrong2 : ¬CreateAutoL (fun a => createAuto { a with inst := some (dflt a.inst (.bool true)) }) := createAuto_wrong { spec := .obj 2 } (auW []) (by decide +kernel)
/-- The keyword arguments for the mock are dropped. -/
theorem createAuto_wrong3 : ¬CreateAutoL (fun a => createAuto { a with kw := [] }) := createAuto_wrong { spec := .obj 2, kw := [(cs "a", .int 1)] } (auW []) (by decide +kernel)
/-- spec_set is taken for spec. -/
theorem createAuto_wrong4 : ¬CreateAutoL (fun a => createAuto { a with specSet := none }) := createAuto_wrong { spec := .obj 2, specSet := some (.bool true) } (auW []) (by decide +kernel)
/-- A mock as spec is let pass. -/
theorem createAuto_wrong5 : ¬CreateAutoL (fun a => faked (isFn "_is_instance_mock") no (createAuto a)) := createAuto_wrong { spec := .obj 2 } (auW [("_is_instance_mock", yes)]) (by decide +kernel)
/-- The mock of a class has a return value without a spec. -/
theorem createAuto_wrong6 : ¬CreateAutoL (without "create_autospec" ∘ createAuto) := createAuto_wrong { spec := .obj 2 } (auW [("isinstance", yes)]) (by decide +kernel)
/-- An attribute that raises AttributeError is an error of the whole. -/
theorem createAuto_wrong7 : ¬CreateAutoL (fun a w s => createAuto a { w with run := fun c s => match w.run c s with | (.error e, s) => (.error (if e = AE then RT else e), s) | r => r } s) := createAuto_wrong { spec := .obj 2 } (auW [] (a := .error AE)) (by decide +kernel)
/-- Each attribute that is no function is made a mock at once, no _SpecState. -/
theorem createAuto_wrong8 : ¬CreateAutoL (altered (renamed "_SpecState" fun c => ⟨cs "create_autospec", c.args, c.kw⟩) ∘ createAuto) := createAuto_wrong { spec := .obj 2 } (auW []) (by decide +kernel)
/-- The fields of a dataclass are not looked at. -/
theorem createAuto_wrong9 : ¬CreateAutoL (faked (isFn "is_dataclass") no ∘ createAuto) := createAuto_wrong { spec := .obj 2, inst := some (.bool true) } (auW [("isinstance", yes), ("is_dataclass", yes)]) (by decide +kernel)
/-- An async function with instance=True gives a mock. -/
theorem createAuto_wrong10 : ¬CreateAutoL (faked (isFn "_is_async_func") no ∘ createAuto) := createAuto_wrong { spec := .obj 2, inst := some (.bool true) } (auW [("_is_async_func", yes)]) (by decide +kernel)
/-- The mock is not a child of _parent. -/
theorem createAuto_wrong11 : ¬CreateAutoL (fun a w s => match createAuto a w s with | (r, s) => (r, { s with log := s.log.filter fun c => !(decide (c.fn = cs "[]=") && decide ((c.args.drop 1).take 1 = [dflt a.name .none])) })) :=
  createAuto_wrong { spec := .obj 2, parent := some (.obj 3), name := some (st "n") } (auW []) (by decide +kernel)

/-! ### What the entries say -/
def TheMagicsHere : Prop := TheMagicsL theMagicsA
theorem theMagicsHere : TheMagicsHere := theMagics_law
def AutoHere : Prop := CreateAutoL createAuto ∧ MustSkipL mustSkipA ∧ StateInitL stateInitA
theorem autoHere : AutoHere := ⟨createAuto_law, mustSkip_law, stateInit_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
