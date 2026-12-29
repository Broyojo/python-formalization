import PyLean.TextLibs.Ut.AsyncWrong
import PyLean.TextLibs.Ut.Mock

/-! The laws of the sentinels and of the helpers for kinds and signatures (Lib/unittest/mock.py), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def mkNs : List String := ["self.name", "self._sentinels"]
/-- One attribute of the object behind its own table: a list of pairs -/
def tableS (l : List (V × V)) : S := have_ [("self._sentinels", .dict (pairsV l))]

/-! ### The sentinels -/
def SentObjInitL (p : V → M V) : Prop := Obeys SentObjInitAt p
theorem sentObjInit_law : SentObjInitL sentObjInit := obeys fun _ _ _ _ => sentObjInit_iff
theorem sentObjInit_wrong {p} (a) (d : look mkNs (p a w0 ab) ≠ look mkNs (sentObjInit a w0 ab)) : ¬SentObjInitL p := not_obeys (At := SentObjInitAt) (fun _ _ _ _ => sentObjInit_iff) mkNs a w0 ab d
theorem sentObjInit_wrong1 : ¬SentObjInitL (fun _ => return .none) := sentObjInit_wrong (st "a") (by decide +kernel)
theorem sentObjInit_wrong2 : ¬SentObjInitL (fun a => do set "self.name" a; return a) := sentObjInit_wrong (st "a") (by decide +kernel)
/-- The text of the name is kept. -/
theorem sentObjInit_wrong3 : ¬SentObjInitL (fun a => do set "self.name" (.str (← strM a)); return .none) := sentObjInit_wrong .none (by decide +kernel)
def SentObjTextL (p : T → M V) : Prop := Obeys SentObjTextAt p
theorem sentObjText_law : SentObjTextL sentObjText := obeys fun _ _ _ _ => sentObjText_iff
theorem sentObjText_wrong {p} (s) (d : look mkNs (p C1 w0 s) ≠ look mkNs (sentObjText C1 w0 s)) : ¬SentObjTextL p := not_obeys (At := SentObjTextAt) (fun _ _ _ _ => sentObjText_iff) mkNs C1 w0 s d
theorem sentObjText_wrong1 : ¬SentObjTextL (fun c => do return .str (cs "<sentinel." ++ ((← oneS (← sf c "name")) ++ cs ">"))) := sentObjText_wrong (have_ [("self.name", st "a")]) (by decide +kernel)
/-- As an f-string: a tuple is one name. -/
theorem sentObjText_wrong2 : ¬SentObjTextL (fun c => do return .str (cs "sentinel." ++ (← shown (← sf c "name")))) := sentObjText_wrong (have_ [("self.name", .nil)]) (by decide +kernel)
/-- Without a name a text all the same -/
theorem sentObjText_wrong3 : ¬SentObjTextL (fun _ => do return .str (cs "sentinel." ++ (← oneS (← orClass "self.name" (st "?"))))) := sentObjText_wrong ab (by decide +kernel)
def SentInitL (p : M V) : Prop := Obeys (fun _ : Unit => SentInitAt) fun _ => p
theorem sentInit_law : SentInitL sentInit := obeys fun _ _ _ _ => sentInit_iff
theorem sentInit_wrong {p} (s) (d : look mkNs (p w0 s) ≠ look mkNs (sentInit w0 s)) : ¬SentInitL p := not_obeys (At := fun _ : Unit => SentInitAt) (f := fun _ => sentInit) (fun _ _ _ _ => sentInit_iff) mkNs () w0 s d
theorem sentInit_wrong1 : ¬SentInitL (return .none) := sentInit_wrong ab (by decide +kernel)
/-- One table for all, that was there before -/
theorem sentInit_wrong2 : ¬SentInitL (do set "self._sentinels" (.dict .nil); return .none) := sentInit_wrong ab (by decide +kernel)
/-- A table that is there stays. -/
theorem sentInit_wrong3 : ¬SentInitL (fun w s => if (s.attrs (cs "self._sentinels")).isSome = true then (.ok .none, s) else sentInit w s) := sentInit_wrong (tableS []) (by decide +kernel)
def SentGetL (p : V → M V) : Prop := Obeys SentGetAt p
theorem sentGet_law : SentGetL sentGet := obeys fun _ _ _ _ => sentGet_iff
theorem sentGet_wrong {p} (a s) (d : look mkNs (p a w0 s) ≠ look mkNs (sentGet a w0 s)) : ¬SentGetL p := not_obeys (At := SentGetAt) (fun _ _ _ _ => sentGet_iff) mkNs a w0 s d
/-- Each access makes a new object. -/
theorem sentGet_wrong1 : ¬SentGetL (fun n => fun w s => sentGet n w (s.put [(cs "self._sentinels", .dict .nil)])) := sentGet_wrong (st "a") (tableS [(st "a", .obj 5)]) (by decide +kernel)
/-- The new object is not kept: get in place of setdefault. -/
theorem sentGet_wrong2 : ¬SentGetL (fun n => fun w s => ((sentGet n w s).1, s)) := sentGet_wrong (st "a") (tableS []) (by decide +kernel)
/-- `__bases__` gives a sentinel too. -/
theorem sentGet_wrong3 : ¬SentGetL (fun n => fun w s => if n = st "__bases__" then (.ok (newSent s n), s) else sentGet n w s) := sentGet_wrong (st "__bases__") (tableS []) (by decide +kernel)
/-- All dunder names are refused. -/
theorem sentGet_wrong4 : ¬SentGetL (fun n => do if n = st "__len__" then raise (builtinX "AttributeError" []) else sentGet n) := sentGet_wrong (st "__len__") (tableS []) (by decide +kernel)
/-- The object is made with the text 'name'. -/
theorem sentGet_wrong5 : ¬SentGetL (fun n => fun w s => match sentGet n w s with | (.ok _, t) => (.ok (newSent s (st "name")), t) | r => r) := sentGet_wrong (st "a") (tableS []) (by decide +kernel)
theorem sentModule_law : GivesL (st "sentinel") sentModule := fun _ _ => rfl
theorem sentModule_wrong {p : M V} (d : look mkNs (p w0 ab) ≠ look mkNs ((.ok (st "sentinel"), ab) : R V)) : ¬GivesL (st "sentinel") p := fun h => d (by rw [h w0 ab])
theorem sentModule_wrong1 : ¬GivesL (st "sentinel") (return st "sentinel.") := sentModule_wrong (by decide +kernel)
theorem sentModule_wrong2 : ¬GivesL (st "sentinel") (sentObjText C1) := sentModule_wrong (by decide +kernel)
theorem sentModule_wrong3 : ¬GivesL (st "sentinel") (return V.list [st "sentinel"]) := sentModule_wrong (by decide +kernel)

/-! ### Kinds of objects -/
def IsAsyncObjL (p : V → M V) : Prop := Obeys IsAsyncObjAt p
theorem isAsyncObj_law : IsAsyncObjL isAsyncObj := obeys fun _ _ _ _ => isAsyncObj_iff
theorem isAsyncObj_wrong {p} (w) (d : look mkNs (p (.obj 1) w ab) ≠ look mkNs (isAsyncObj (.obj 1) w ab)) : ¬IsAsyncObjL p := not_obeys (At := IsAsyncObjAt) (fun _ _ _ _ => isAsyncObj_iff) mkNs (.obj 1) w ab d
/-- An AsyncMock is no async object. -/
theorem isAsyncObj_wrong1 : ¬IsAsyncObjL (fun o => do if (← truthM (← call "_is_instance_mock" [o])) = true then return .bool false else asyncOf o) := isAsyncObj_wrong (tell [yes, yes, o 2, yes]) (by decide +kernel)
/-- The method is asked, not its function. -/
theorem isAsyncObj_wrong2 : ¬IsAsyncObjL (fun o => do if (← truthM (← call "_is_instance_mock" [o])) = true then (do if (← askM "isinstance" o (cls "AsyncMock")) = true then coroutineLike o else return .bool false) else coroutineLike o) := isAsyncObj_wrong (tell [no, o 2, yes]) (by decide +kernel)
/-- An awaitable object is not looked for. -/
theorem isAsyncObj_wrong3 : ¬IsAsyncObjL (fun o => altered (renamed "inspect.isawaitable" fun c => { c with fn := cs "inspect.iscoroutine" }) (isAsyncObj o)) := isAsyncObj_wrong (tell [no, .error AE, no, yes]) (by decide +kernel)
/-- An error of the lookup of `__func__` is passed over. -/
theorem isAsyncObj_wrong4 : ¬IsAsyncObjL (fun o => do if (← truthM (← call "_is_instance_mock" [o])) = true then isAsyncObj o else (do coroutineLike (← tryX (readA o "__func__") ["Exception"] fun _ => return o))) := isAsyncObj_wrong (tell [no, VE, yes]) (by decide +kernel)
def IsAsyncFuncL (p : V → M V) : Prop := Obeys IsAsyncFuncAt p
theorem isAsyncFunc_law : IsAsyncFuncL isAsyncFunc := obeys fun _ _ _ _ => isAsyncFunc_iff
theorem isAsyncFunc_wrong {p} (w) (d : look mkNs (p (.obj 1) w ab) ≠ look mkNs (isAsyncFunc (.obj 1) w ab)) : ¬IsAsyncFuncL p := not_obeys (At := IsAsyncFuncAt) (fun _ _ _ _ => isAsyncFunc_iff) mkNs (.obj 1) w ab d
theorem isAsyncFunc_wrong1 : ¬IsAsyncFuncL (fun f => call "iscoroutinefunction" [f]) := isAsyncFunc_wrong (tell [.error AE, yes]) (by decide +kernel)
theorem isAsyncFunc_wrong2 : ¬IsAsyncFuncL (fun f => do if (← hasM f "__code__") = true then call "iscoroutinefunction" [f] else return .bool false) := isAsyncFunc_wrong (tell [ok, yes]) (by decide +kernel)
/-- None in place of False -/
theorem isAsyncFunc_wrong3 : ¬IsAsyncFuncL (fun f => do let c ← getOr f "__code__" .none; if (← truthM c) = true then call "iscoroutinefunction" [f] else return c) := isAsyncFunc_wrong (tell [.error AE]) (by decide +kernel)
def IsInstMockL (p : V → M V) : Prop := Obeys IsInstMockAt p
theorem isInstMock_law : IsInstMockL isInstMock := obeys fun _ _ _ _ => isInstMock_iff
theorem isInstMock_wrong {p} (w) (d : look mkNs (p (.obj 1) w ab) ≠ look mkNs (isInstMock (.obj 1) w ab)) : ¬IsInstMockL p := not_obeys (At := IsInstMockAt) (fun _ _ _ _ => isInstMock_iff) mkNs (.obj 1) w ab d
theorem isInstMock_wrong1 : ¬IsInstMockL (fun a => call "isinstance" [a, cls "NonCallableMock"]) := isInstMock_wrong (tell [o 2, yes]) (by decide +kernel)
theorem isInstMock_wrong2 : ¬IsInstMockL (fun a => do call "issubclass" [← call "type" [a], cls "Mock"]) := isInstMock_wrong (tell [o 2, yes]) (by decide +kernel)
/-- The class that `__class__` gives, which a mock with a spec has changed -/
theorem isInstMock_wrong3 : ¬IsInstMockL (fun a => do call "issubclass" [← readA a "__class__", cls "NonCallableMock"]) := isInstMock_wrong (tell [o 2, yes]) (by decide +kernel)
def IsExcL (p : V → M V) : Prop := Obeys IsExcAt p
theorem isExc_law : IsExcL isExc := obeys fun _ _ _ _ => isExc_iff
theorem isExc_wrong {p} (w) (d : look mkNs (p (.obj 1) w ab) ≠ look mkNs (isExc (.obj 1) w ab)) : ¬IsExcL p := not_obeys (At := IsExcAt) (fun _ _ _ _ => isExc_iff) mkNs (.obj 1) w ab d
theorem isExc_wrong1 : ¬IsExcL (fun a => call "isinstance" [a, cls "BaseException"]) := isExc_wrong (tell [no, yes, yes]) (by decide +kernel)
theorem isExc_wrong2 : ¬IsExcL (fun a => altered (fun c => { c with args := c.args.map fun v => if v = cls "BaseException" then cls "Exception" else v }) (isExc a)) := isExc_wrong (tell [yes]) (by decide +kernel)
/-- issubclass is asked of what is no class: a TypeError. -/
theorem isExc_wrong3 : ¬IsExcL (fun a => do let r ← call "isinstance" [a, cls "BaseException"]; if (← truthM r) = true then return r else call "issubclass" [a, cls "BaseException"]) := isExc_wrong (tell [no, no]) (by decide +kernel)
def ExtractMockL (p : V → M V) : Prop := Obeys ExtractMockAt p
theorem extractMock_law : ExtractMockL extractMock := obeys fun _ _ _ _ => extractMock_iff
theorem extractMock_wrong {p} (w) (d : look mkNs (p (.obj 1) w ab) ≠ look mkNs (extractMock (.obj 1) w ab)) : ¬ExtractMockL p := not_obeys (At := ExtractMockAt) (fun _ _ _ _ => extractMock_iff) mkNs (.obj 1) w ab d
/-- Each object with an attribute mock -/
theorem extractMock_wrong1 : ¬ExtractMockL (fun a => getOr a "mock" a) := extractMock_wrong (tell [no]) (by decide +kernel)
theorem extractMock_wrong2 : ¬ExtractMockL (fun a => do if (← askM "isinstance" a (cls "function")) = true then getOr a "mock" a else return a) := extractMock_wrong (tell [no]) (by decide +kernel)
/-- Without `mock` the AttributeError -/
theorem extractMock_wrong3 : ¬ExtractMockL (fun a => do if (← askM "isinstance" a funTypes) = true then readA a "mock" else return a) := extractMock_wrong (tell [yes, .error AE]) (by decide +kernel)
def CallableL (p : V → M V) : Prop := Obeys CallableAt p
theorem callable_law : CallableL callableU := obeys fun _ _ _ _ => callable_iff
theorem callable_wrong {p} (w) (d : look mkNs (p (.obj 1) w ab) ≠ look mkNs (callableU (.obj 1) w ab)) : ¬CallableL p := not_obeys (At := CallableAt) (fun _ _ _ _ => callable_iff) mkNs (.obj 1) w ab d
/-- A staticmethod is callable, whatever its function is. -/
theorem callable_wrong1 : ¬CallableL (fun a => do if (← askM "isinstance" a (cls "type")) = true then return .bool true else if (← getOr a "__call__" .none) ≠ .none then return .bool true else return .bool false) := callable_wrong (tell [no, yes, o 2, no]) (by decide +kernel)
/-- `__call__ = None` counts as callable. -/
theorem callable_wrong2 : ¬CallableL (fun a => do if (← askM "isinstance" a (cls "type")) = true then return .bool true else if (← askM "isinstance" a (V.list [cls "staticmethod", cls "classmethod", cls "method"])) = true then (do call "_callable" [← readP a "__func__"]) else return .bool (← hasM a "__call__")) := callable_wrong (tell [no, no, ok]) (by decide +kernel)
theorem callable_wrong3 : ¬CallableL (fun a => altered (fun c => { c with args := c.args.map fun v => if v = V.list [cls "staticmethod", cls "classmethod", cls "method"] then V.list [cls "staticmethod", cls "classmethod"] else v }) (callableU a)) := callable_wrong (tell [no, yes, o 2, yes]) (by decide +kernel)
def IsListL (p : V → M V) : Prop := Obeys IsListAt p
theorem isListU_law : IsListL isListU := obeys fun _ _ _ _ => isListU_iff
theorem isListU_wrong {p} (w) (d : look mkNs (p (.obj 1) w ab) ≠ look mkNs (isListU (.obj 1) w ab)) : ¬IsListL p := not_obeys (At := IsListAt) (fun _ _ _ _ => isListU_iff) mkNs (.obj 1) w ab d
theorem isListU_wrong1 : ¬IsListL (fun a => do return .bool (decide ((← call "type" [a]) = cls "list"))) := isListU_wrong (tell [.ok (cls "tuple")]) (by decide +kernel)
/-- With isinstance: subclasses, namedtuples too -/
theorem isListU_wrong2 : ¬IsListL (fun a => call "isinstance" [a, V.list [cls "list", cls "tuple"]]) := isListU_wrong (tell [yes]) (by decide +kernel)
theorem isListU_wrong3 : ¬IsListL (fun a => do let t ← call "type" [a]; return .bool (decide (t = cls "list" ∨ t = cls "tuple" ∨ t = cls "set"))) := isListU_wrong (tell [.ok (cls "set")]) (by decide +kernel)
def InstCallableL (p : V → M V) : Prop := Obeys InstCallableAt p
theorem instCallable_law : InstCallableL instCallable := obeys fun _ _ _ _ => instCallable_iff
theorem instCallable_wrong {p} (w) (d : look mkNs (p (.obj 1) w ab) ≠ look mkNs (instCallable (.obj 1) w ab)) : ¬InstCallableL p := not_obeys (At := InstCallableAt) (fun _ _ _ _ => instCallable_iff) mkNs (.obj 1) w ab d
/-- A class is callable itself. -/
theorem instCallable_wrong1 : ¬InstCallableL (fun a => do if (← getOr a "__call__" .none) ≠ .none then return .bool true else return .bool false) := instCallable_wrong (tell [yes, .ok .nil, o 3, o 4]) (by decide +kernel)
/-- Only the class itself is asked, not its bases. -/
theorem instCallable_wrong2 : ¬InstCallableL (fun a => do if (← askM "isinstance" a (cls "type")) = true then (do let _ ← readA a "__mro__"; anyCall [a]) else instCallable a) := instCallable_wrong (tell [yes, .ok (V.list [.obj 2]), o 3, o 4, ok, o 5, o 6, o 7]) (by decide +kernel)
/-- `__call__ = None` in the class ends the search. -/
theorem instCallable_wrong3 : ¬InstCallableL (fun a => do
    if (← askM "isinstance" a (cls "type")) = true then do
      match (← readA a "__mro__").members with
      | some l => (do if (← meth (← readA a "__dict__") "get" [st "__call__"]) = .none then return .bool false else anyCall l)
      | none => raise badShape
    else instCallable a) := instCallable_wrong (tell [yes, .ok (V.list [.obj 2]), o 3, o 4, ok, o 5, o 6, o 7]) (by decide +kernel)
def IsMagicL (p : V → M V) : Prop := Obeys IsMagicAt p
theorem isMagic_law : IsMagicL isMagic := obeys fun _ _ _ _ => isMagic_iff
theorem isMagic_wrong {p} (a) (d : look mkNs (p a w0 ab) ≠ look mkNs (isMagic a w0 ab)) : ¬IsMagicL p := not_obeys (At := IsMagicAt) (fun _ _ _ _ => isMagic_iff) mkNs a w0 ab d
/-- startswith and endswith: '__' and '___' are magic. -/
theorem isMagic_wrong1 : ¬IsMagicL (fun n => match n with | .str t => return .bool ((cs "__").isPrefixOf t && (cs "__").isSuffixOf t) | _ => raise badShape) := isMagic_wrong (st "___") (by decide +kernel)
theorem isMagic_wrong2 : ¬IsMagicL (fun n => match n with | .str t => return .bool ((cs "__").isPrefixOf t) | _ => raise badShape) := isMagic_wrong (st "__a") (by decide +kernel)
/-- '____' is not magic. -/
theorem isMagic_wrong3 : ¬IsMagicL (fun n => match n with | .str t => return .bool (isMagicT t && decide (4 < t.length)) | _ => raise badShape) := isMagic_wrong (st "____") (by decide +kernel)

/-! ### Signatures -/
def GetSigL (p : SigArgs → M V) : Prop := Obeys GetSigAt p
theorem getSig_law : GetSigL getSig := obeys fun _ _ _ _ => getSig_iff
def sigA (i e : Bool) : SigArgs := (.obj 1, .bool i, .bool e)
theorem getSig_wrong {p} (a w) (d : look mkNs (p a w ab) ≠ look mkNs (getSig a w ab)) : ¬GetSigL p := not_obeys (At := GetSigAt) (fun _ _ _ _ => getSig_iff) mkNs a w ab d
/-- self of `__init__` stays. -/
theorem getSig_wrong1 : ¬GetSigL (fun a => do if (← askM "isinstance" a.1 (cls "type")) = true then (do if (← truthM a.2.1) = true then sigOther a else (do sigOf (← readA a.1 "__init__") a.2.2)) else sigOther a) := getSig_wrong (sigA false false) (tell [yes, o 2, o 3, o 4]) (by decide +kernel)
/-- For an instance the class is asked for `__init__` too. -/
theorem getSig_wrong2 : ¬GetSigL (fun a => do if (← askM "isinstance" a.1 (cls "type")) = true then (do sigOf (← readA a.1 "__init__") (.bool true)) else sigOther a) := getSig_wrong (sigA true false) (tell [yes, no, no, o 2, o 3]) (by decide +kernel)
/-- The annotations are evaluated. -/
theorem getSig_wrong3 : ¬GetSigL (fun a => altered (renamed "inspect.signature" fun c => { c with kw := [] }) (getSig a)) := getSig_wrong (sigA false false) (tell [no, no, yes, o 3]) (by decide +kernel)
/-- The ValueError of inspect.signature goes on. -/
theorem getSig_wrong4 : ¬GetSigL (fun a => do if (← askM "isinstance" a.1 (cls "type")) = true then getSig a else if (← askM "isinstance" a.1 (V.list [cls "classmethod", cls "staticmethod"])) = true then getSig a else if (← askM "isinstance" a.1 funTypes) = true then (do let g ← call "inspect.signature" [a.1] [(cs "annotation_format", .int 3)]; return V.list [a.1, g]) else getSig a) := getSig_wrong (sigA false false) (tell [no, no, yes, VE]) (by decide +kernel)
/-- A staticmethod loses its first argument like a classmethod. -/
theorem getSig_wrong5 : ¬GetSigL (fun a => do if (← askM "isinstance" a.1 (cls "type")) = true then getSig a else if (← askM "isinstance" a.1 (V.list [cls "classmethod", cls "staticmethod"])) = true then (do let _ ← askM "isinstance" a.1 (cls "classmethod"); sigOf (← readA a.1 "__func__") (.bool true)) else getSig a) := getSig_wrong (sigA false false) (tell [no, yes, no, o 2, o 3]) (by decide +kernel)
def CopyDetailsL (p : V × V → M V) : Prop := Obeys (fun a => CopyDetailsAt a.1 a.2) p
theorem copyDetails_law : CopyDetailsL fun a => copyDetails a.1 a.2 := obeys fun _ _ _ _ => copyDetails_iff
theorem copyDetails_wrong {p} (w) (d : look mkNs (p (.obj 1, .obj 2) w ab) ≠ look mkNs (copyDetails (.obj 1) (.obj 2) w ab)) : ¬CopyDetailsL p := not_obeys (At := fun a : V × V => CopyDetailsAt a.1 a.2) (f := fun a => copyDetails a.1 a.2) (fun _ _ _ _ => copyDetails_iff) mkNs (.obj 1, .obj 2) w ab d
/-- The first attribute that is missing ends the work. -/
theorem copyDetails_wrong1 : ¬CopyDetailsL (fun a => tryX (do let _ ← call "setattr" [a.2, st "__name__", ← readA a.1 "__name__"]; copyAll a.1 a.2 (detailNames.drop 1)) ["AttributeError"] fun _ => return .none) := copyDetails_wrong (tell [.error AE]) (by decide +kernel)
theorem copyDetails_wrong2 : ¬CopyDetailsL (fun a => copyAll a.1 a.2 (detailNames ++ ["__dict__"])) := copyDetails_wrong w0 (by decide +kernel)
/-- Each exception is passed over. -/
theorem copyDetails_wrong3 : ¬CopyDetailsL (fun a => do let _ ← quiet (do call "setattr" [a.2, st "__name__", ← readA a.1 "__name__"]); copyAll a.1 a.2 (detailNames.drop 1)) := copyDetails_wrong (tell [.error TE]) (by decide +kernel)
def CheckSigL (p : CheckArgs → M V) : Prop := Obeys CheckSigAt p
theorem checkSig_law : CheckSigL checkSig := obeys fun _ _ _ _ => checkSig_iff
def pairW : World := tell [.ok (V.list [.obj 5, .obj 6]), o 7, o 8, o 9, o 10, o 11]
theorem checkSig_wrong {p} (w) (d : look mkNs (p (.obj 1, .obj 2, .bool true, none) w ab) ≠ look mkNs (checkSig (.obj 1, .obj 2, .bool true, none) w ab)) : ¬CheckSigL p := not_obeys (At := CheckSigAt) (fun _ _ _ _ => checkSig_iff) mkNs (.obj 1, .obj 2, .bool true, none) w ab d
theorem checkSig_wrong1 : ¬CheckSigL (fun a => checkSigU a.1 a.2.1 a.2.2.1 (dflt a.2.2.2 (.bool true))) := checkSig_wrong pairW (by decide +kernel)
/-- skipfirst and instance change their places. -/
theorem checkSig_wrong2 : ¬CheckSigL (fun a => checkSigU a.1 a.2.1 (dflt a.2.2.2 (.bool false)) a.2.2.1) := checkSig_wrong pairW (by decide +kernel)
/-- Set on the mock itself, not on its class -/
theorem checkSig_wrong3 : ¬CheckSigL (fun a => altered (renamed "setattr" fun c => { c with args := a.2.1 :: c.args.drop 1 }) (checkSig a)) := checkSig_wrong pairW (by decide +kernel)
def SetSigL (p : V × V × Option V → M V) : Prop := Obeys SetSigAt p
theorem setSig_law : SetSigL setSig := obeys fun _ _ _ _ => setSig_iff
def execW (n : String) (b : A) : World := by_ [("isinstance", no), ("_get_signature_object", .ok (V.list [.obj 5, .obj 6])), ("getattr", .ok (st n)), ("isidentifier", b), ("exec", o 9)]
theorem setSig_wrong {p} (w) (d : look mkNs (p (.obj 1, .obj 2, none) w ab) ≠ look mkNs (setSig (.obj 1, .obj 2, none) w ab)) : ¬SetSigL p := not_obeys (At := SetSigAt) (fun _ _ _ _ => setSig_iff) mkNs (.obj 1, .obj 2, none) w ab d
/-- The name of a lambda gets into the source. -/
theorem setSig_wrong1 : ¬SetSigL (fun a => altered (renamed "exec" fun c => { c with args := .str (funSrc (cs "<lambda>")) :: c.args.drop 1 }) (setSig a)) := setSig_wrong (execW "<lambda>" no) (by decide +kernel)
/-- The mock is the answer. -/
theorem setSig_wrong2 : ¬SetSigL (fun a => do let _ ← setSig a; return a.1) := setSig_wrong (execW "f" yes) (by decide +kernel)
/-- Without a signature the answer is None. -/
theorem setSig_wrong3 : ¬SetSigL (fun a => do let r ← setSig a; if r = a.1 then return .none else return r) := setSig_wrong w0 (by decide +kernel)
/-- The signature is not checked in the function that is made. -/
theorem setSig_wrong4 : ¬SetSigL (fun a => altered (renamed "exec" fun c => { c with args := st "def f(*args, **kwargs):\n    return mock(*args, **kwargs)" :: c.args.drop 1 }) (setSig a)) := setSig_wrong (execW "f" yes) (by decide +kernel)
def ChecksigL (p : FnArgs → M V) : Prop := Obeys (fun a => ChecksigAt a.1 a.2.1 a.2.2) p
theorem checksig_law : ChecksigL fun a => checksig a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => checksig_iff
theorem checksig_wrong {p} (w) (d : look mkNs (p fnA w ab) ≠ look mkNs (checksig fnA.1 fnA.2.1 fnA.2.2 w ab)) : ¬ChecksigL p := not_obeys (f := fun a : FnArgs => checksig a.1 a.2.1 a.2.2) (fun _ _ _ _ => checksig_iff) mkNs fnA w ab d
theorem checksig_wrong1 : ¬ChecksigL (fun a => checksig a.1 a.2.1 []) := checksig_wrong (tell [o 2]) (by decide +kernel)
theorem checksig_wrong2 : ¬ChecksigL (fun a => methK a.1 "bind" a.2.1 a.2.2) := checksig_wrong (tell [o 2, o 3]) (by decide +kernel)
theorem checksig_wrong3 : ¬ChecksigL (fun a => do let _ ← methK a.1 "bind_partial" a.2.1 a.2.2; return .none) := checksig_wrong (tell [o 2]) (by decide +kernel)
abbrev DFnArgs := V × FnArgs
def ChecksigSelfL (p : DFnArgs → M V) : Prop := Obeys (fun a => ChecksigSelfAt a.1 a.2.1 a.2.2.1 a.2.2.2) p
def checksigSelfA (a : DFnArgs) : M V := checksigSelf a.1 a.2.1 a.2.2.1 a.2.2.2
theorem checksigSelf_law : ChecksigSelfL checksigSelfA := obeys fun _ _ _ _ => checksigSelf_iff
theorem checksigSelf_wrong {p} (a : DFnArgs) (w) (d : look mkNs (p a w ab) ≠ look mkNs (checksigSelfA a w ab)) : ¬ChecksigSelfL p := not_obeys (f := checksigSelfA) (fun _ _ _ _ => checksigSelf_iff) mkNs a w ab d
/-- `def checksig(*args, **kwargs)`: the mock itself is bound as the first argument. -/
theorem checksigSelf_wrong1 : ¬ChecksigSelfL (fun a => checksig a.2.1 a.2.2.1 a.2.2.2) := checksigSelf_wrong (.none, fnA) (tell [o 2]) (by decide +kernel)
theorem checksigSelf_wrong2 : ¬ChecksigSelfL (fun a => checksigSelf a.1 a.2.1 a.2.2.1 []) := checksigSelf_wrong (.none, fnA) (tell [o 2]) (by decide +kernel)
/-- A call without self is let through. -/
theorem checksigSelf_wrong3 : ¬ChecksigSelfL (fun a => if a.2.2.1 = [] then checksig a.2.1 [] a.2.2.2 else checksigSelfA a) := checksigSelf_wrong (.none, .obj 1, [], []) (tell [o 2]) (by decide +kernel)
/-- A call without self is always refused, also when func has defaults: those are copied to checksig. -/
theorem checksigSelf_wrong4 : ¬ChecksigSelfL (fun a => checksigSelfA (.none, a.2)) := checksigSelf_wrong (V.list [.int 1], .obj 1, [], []) (tell [o 2]) (by decide +kernel)
/-- The defaults of func are bound as if they were given. -/
theorem checksigSelf_wrong5 : ¬ChecksigSelfL (fun a => if a.2.2.1 = [] then checksigSelf .none a.2.1 (a.1.members.getD []) a.2.2.2 else checksigSelfA a) := checksigSelf_wrong (V.list [.int 1, .int 2], .obj 1, [], []) (tell [o 2]) (by decide +kernel)

/-- The function that _set_signature makes has another name than the mock has in its namespace, which its body calls. -/
def AutospecNames : Prop := ∀ (a : V × V × Option V) (w : World) (s : S), ∀ c ∈ (setSig a w s).2.log.drop s.log.length, c.fn = cs "exec" → c.args.head? ≠ some (.str (funSrc (cs "mock")))
theorem autospecNames_refuted : ¬AutospecNames := fun h => by
  have m : (⟨cs "exec", [.str (funSrc (cs "mock")), dictV [(cs "_checksig_", checkerOf "_set_signature" (.obj 6)), (cs "mock", .obj 1)]], []⟩ : Call) ∈ (setSig (.obj 1, .obj 2, none) (execW "mock" yes) ab).2.log.drop ab.log.length := by decide +kernel
  exact h _ _ _ _ m rfl rfl

/-! ### What the entries say -/
def SentinelsHere : Prop := SentObjInitL sentObjInit ∧ SentObjTextL sentObjText ∧ SentInitL sentInit ∧ SentGetL sentGet ∧ GivesL (st "sentinel") sentModule
theorem sentinelsHere : SentinelsHere := ⟨sentObjInit_law, sentObjText_law, sentInit_law, sentGet_law, sentModule_law⟩
def KindsHere : Prop := IsAsyncObjL isAsyncObj ∧ IsAsyncFuncL isAsyncFunc ∧ IsInstMockL isInstMock ∧ IsExcL isExc ∧ ExtractMockL extractMock ∧ CallableL callableU ∧ IsListL isListU ∧ InstCallableL instCallable ∧ IsMagicL isMagic
theorem kindsHere : KindsHere := ⟨isAsyncObj_law, isAsyncFunc_law, isInstMock_law, isExc_law, extractMock_law, callable_law, isListU_law, instCallable_law, isMagic_law⟩
def SignaturesHere : Prop := GetSigL getSig ∧ (CopyDetailsL fun a => copyDetails a.1 a.2) ∧ CheckSigL checkSig ∧ SetSigL setSig ∧ (ChecksigL fun a => checksig a.1 a.2.1 a.2.2) ∧ ChecksigSelfL checksigSelfA
theorem signaturesHere : SignaturesHere := ⟨getSig_law, copyDetails_law, checkSig_law, setSig_law, checksig_law, checksigSelf_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
