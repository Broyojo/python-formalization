import PyLean.TextLibs.Pyd.Kinds
import PyLean.TextLibs.Pyd.TextWrong

/-! Wrong functions for the laws of Kinds.lean, and the statement of the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def IsDataLaw (p : V → M V) : Prop := ∀ o w s, IsDataAt o w s (p o w s)
theorem isData_wrong {p} (w) (d : look [] (p (.obj 1) w ab) ≠ look [] (isData (.obj 1) w ab)) : ¬IsDataLaw p := fun L => off [] (isData_iff.1 (L (.obj 1) w ab)) d
/-- Code objects are data. -/
theorem isData_wrong1 : ¬IsDataLaw (fun o => do return .bool (!(← anyOf o ["inspect.ismodule", "inspect.isclass", "inspect.isroutine", "inspect.isframe", "inspect.istraceback"]))) := isData_wrong (tell []) (by decide +kernel)
/-- The answer is the other way round. -/
theorem isData_wrong2 : ¬IsDataLaw (fun o => do return .bool (← anyOf o ["inspect.ismodule", "inspect.isclass", "inspect.isroutine", "inspect.isframe", "inspect.istraceback", "inspect.iscode"])) := isData_wrong (tell []) (by decide +kernel)
/-- Only functions are asked for, no other routines. -/
theorem isData_wrong3 : ¬IsDataLaw (fun o => altered (renamed "inspect.isroutine" fun c => { c with fn := cs "inspect.isfunction" }) (isData o)) := isData_wrong (tell []) (by decide +kernel)
/-- All are asked, also behind one that is true. -/
theorem isData_wrong4 : ¬IsDataLaw (fun o => do if (← call "inspect.ismodule" [o]).truth = true then (do let _ ← call "inspect.isclass" [o]; return .bool false) else return .bool (!(← anyOf o ["inspect.isclass", "inspect.isroutine", "inspect.isframe", "inspect.istraceback", "inspect.iscode"]))) := isData_wrong (tell [yes]) (by decide +kernel)
def IsBoundLaw (p : V → M V) : Prop := ∀ o w s, IsBoundAt o w s (p o w s)
theorem isBound_wrong {p} (w) (d : look [] (p (.obj 1) w ab) ≠ look [] (isBound (.obj 1) w ab)) : ¬IsBoundLaw p := fun L => off [] (isBound_iff.1 (L (.obj 1) w ab)) d
/-- Functions in C are never bound. -/
theorem isBound_wrong1 : ¬IsBoundLaw (fun f => do return .bool (← call "inspect.ismethod" [f]).truth) := isBound_wrong (tell []) (by decide +kernel)
/-- A function of a module is bound to it. -/
theorem isBound_wrong2 : ¬IsBoundLaw (fun f => do
    if (← call "inspect.ismethod" [f]).truth = true then return .bool true else if (← call "inspect.isbuiltin" [f]).truth = true then (do let o ← call "getattr" [f, st "__self__", .none]; let _ ← call "inspect.ismodule" [o]; return .bool (decide (o ≠ .none))) else return .bool false) :=
  isBound_wrong (tell [no, yes, o 2, yes]) (by decide +kernel)
/-- A `__self__` of None counts. -/
theorem isBound_wrong3 : ¬IsBoundLaw (fun f => do
    if (← call "inspect.ismethod" [f]).truth = true then return .bool true else if (← call "inspect.isbuiltin" [f]).truth = true then (do let o ← call "getattr" [f, st "__self__", .none]; return .bool (!(← call "inspect.ismodule" [o]).truth)) else return .bool false) :=
  isBound_wrong (tell [no, yes, .ok .none, no]) (by decide +kernel)
/-- `__self__` has no default. -/
theorem isBound_wrong4 : ¬IsBoundLaw (fun f => altered (renamed "getattr" fun c => { c with args := c.args.take 2 }) (isBound f)) := isBound_wrong (tell [no, yes, o 2, no]) (by decide +kernel)

def AllMethodsLaw (p : V → M V) : Prop := ∀ o w s, AllMethodsAt o w s (p o w s)
theorem allMethods_wrong {p} (w) (d : look [] (p (.obj 1) w ab) ≠ look [] (allMethods (.obj 1) w ab)) : ¬AllMethodsLaw p := fun L => off [] (allMethods_iff.1 (L (.obj 1) w ab)) d
def kv (l : List (String × V)) : V := V.list (l.map fun x => V.list [st x.1, x.2])
/-- The bases are not asked. -/
theorem allMethods_wrong1 : ¬AllMethodsLaw (fun cl => do
    let own ← namesM (firsts (← listM (← call "inspect.getmembers" [cl, .meth (cs "isroutine")]))); let vs ← gather (fun n => call "getattr" [cl, n]) own.eraseDups []; return .dict (V.list (pairsV own.eraseDups vs))) :=
  allMethods_wrong (tell [.ok (kv [("a", .int 1)]), .ok (V.list [.obj 2]), .ok (.dict (kv [("b", .int 2)])), o 7, o 8]) (by decide +kernel)
/-- A value is what the base has. -/
theorem allMethods_wrong2 : ¬AllMethodsLaw (fun cl => altered (renamed "getattr" fun c => if c.args.drop 1 = [st "b"] then { c with args := [.obj 2, st "b"] } else c) (allMethods cl)) :=
  allMethods_wrong (tell [.ok (kv []), .ok (V.list [.obj 2]), .ok (.dict (kv [("b", .int 2)])), o 7]) (by decide +kernel)
/-- All members are taken, not the routines only. -/
theorem allMethods_wrong3 : ¬AllMethodsLaw (fun cl => altered (renamed "inspect.getmembers" fun c => { c with args := [cl] }) (allMethods cl)) := allMethods_wrong (tell [.ok .nil, .ok .nil]) (by decide +kernel)
/-- A name that has gone since is left out. -/
theorem allMethods_wrong4 : ¬AllMethodsLaw (fun cl => tryX (allMethods cl) ["AttributeError"] fun _ => return .dict .nil) := allMethods_wrong (tell [.ok (kv [("a", .int 1)]), .ok .nil, AE]) (by decide +kernel)
def SplitListLaw (p : V → V → M V) : Prop := ∀ l f w s, SplitListAt l f w s (p l f w s)
theorem splitList_wrong {p} (w) (d : look [] (p (V.list [.int 1, .int 2]) (.obj 1) w ab) ≠ look [] (splitList (V.list [.int 1, .int 2]) (.obj 1) w ab)) : ¬SplitListLaw p := fun L => off [] (splitList_iff.1 (L _ _ w ab)) d
/-- The two lists are exchanged. -/
theorem splitList_wrong1 : ¬SplitListLaw (fun l f => do match (← splitList l f).members with | some [a, b] => return V.list [b, a] | _ => return .none) := splitList_wrong (tell [yes, no]) (by decide +kernel)
/-- It stops at the first that is not taken. -/
theorem splitList_wrong2 : ¬SplitListLaw (fun l f => do match ← listM l with
    | x :: r => (if (← call "call" [f, x]).truth = true then (do match (← splitList (V.list r) f).members with | some [a, b] => return V.list [.cons x a, b] | _ => return .none) else return V.list [.nil, V.list (x :: r)])
    | [] => return V.list [.nil, .nil]) := splitList_wrong (tell [no, yes]) (by decide +kernel)
/-- The predicate is asked twice, as the docstring has it. -/
theorem splitList_wrong3 : ¬SplitListLaw (fun l f => do let a ← splitList l f; let _ ← splitList l f; return a) := splitList_wrong (tell []) (by decide +kernel)

def VisibleLaw (p : V → Option V → Option V → M V) : Prop := ∀ n a o all obj w s, Arg a .none all → Arg o .none obj → VisibleAt n all obj w s (p n a o w s)
theorem visible_wrong {p} (n a o) (w) (d : look [] (p n a o w ab) ≠ look [] (visibleNameA n a o w ab)) : ¬VisibleLaw p := fun L => off [] (visible_iff.1 (L n a o _ _ w ab (arg_iff.2 rfl) (arg_iff.2 rfl))) d
/-- `__all__` comes first. -/
theorem visible_wrong1 : ¬VisibleLaw (fun n a o => do if dflt a .none = .none then visibleNameA n a o else match n with | .str t => inM t (dflt a .none) | n => visibleNameA n a o) := visible_wrong (st "__init__") (some (V.list [])) none (tell []) (by decide +kernel)
/-- Every name with two underscores on both sides is shown. -/
theorem visible_wrong2 : ¬VisibleLaw (fun n a o => do let r ← visibleNameA n a o; if r = .int 0 then return .int 1 else return r) := visible_wrong (st "__doc__") none none (tell []) (by decide +kernel)
/-- The fields of a namedtuple with an underscore are hidden. -/
theorem visible_wrong3 : ¬VisibleLaw (fun n a o => do match n with | .str t => (if starts [95, 95] t then visibleNameA n a o else if starts [95] t then return .bool false else visibleNameA n a o) | n => visibleNameA n a o) := visible_wrong (st "_asdict") none (some (.obj 1)) (tell [yes]) (by decide +kernel)
/-- A variable that has the name of a feature is hidden, whatever it is. -/
theorem visible_wrong4 : ¬VisibleLaw (fun n a o => do let r ← visibleNameA n a o; if n = st "division" then return .bool false else return r) := visible_wrong (st "division") none (some (.obj 1)) (tell [.ok (.int 1), no]) (by decide +kernel)
/-- The features are hidden in `__future__` itself. -/
theorem visible_wrong5 : ¬VisibleLaw (fun n a o => do if n = st "division" then return .bool false else visibleNameA n a o) := visible_wrong (st "division") none (some (.meth (cs "__future__"))) (tell []) (by decide +kernel)
/-- An empty `__all__` counts as none. -/
theorem visible_wrong6 : ¬VisibleLaw (fun n a o => visibleNameA n (if (dflt a .none).truth = true then a else none) o) := visible_wrong (st "x") (some (V.list [])) none (tell []) (by decide +kernel)

def ClassifyLaw (p : V → M V) : Prop := ∀ o w s, ClassifyAt o w s (p o w s)
theorem classify_wrong {p} (w) (d : look [] (p (.obj 1) w ab) ≠ look [] (classify (.obj 1) w ab)) : ¬ClassifyLaw p := fun L => off [] (classify_iff.1 (L (.obj 1) w ab)) d
def oneAttr (k : String) : A := .ok (V.list [V.list [st "a", st k, .obj 2, .obj 3]])
/-- Nothing is changed. -/
theorem classify_wrong1 : ¬ClassifyLaw (fun o => call "inspect.classify_class_attrs" [o]) := classify_wrong (tell [oneAttr "data", yes, no]) (by decide +kernel)
/-- A property is always readonly. -/
theorem classify_wrong2 : ¬ClassifyLaw (fun o => do match ← classify o with
    | .cons (.cons n (.cons k r)) l => return .cons (.cons n (.cons (if k = st "data descriptor" then st "readonly property" else k) r)) l | v => return v) := classify_wrong (tell [oneAttr "property", yes, yes, o 9]) (by decide +kernel)
/-- A bound method stays a method. -/
theorem classify_wrong3 : ¬ClassifyLaw (fun o => do match ← classify o with
    | .cons (.cons n (.cons k r)) l => return .cons (.cons n (.cons (if k = st "static method" then st "method" else k) r)) l | v => return v) := classify_wrong (tell [oneAttr "method", no, yes]) (by decide +kernel)
/-- The defining class is left out. -/
theorem classify_wrong4 : ¬ClassifyLaw (fun o => do match ← classify o with
    | .cons (.cons n (.cons k (.cons _ r))) l => return .cons (.cons n (.cons k r)) l | v => return v) := classify_wrong (tell [oneAttr "data", no]) (by decide +kernel)
def SortAttrsLaw (p : V → V → M V) : Prop := ∀ a o w s, SortAttrsAt a o w s (p a o w s)
def twoAttrs : V := V.list [V.list [st "b", .int 1], V.list [st "a", .int 2]]
theorem sortAttrs_wrong {p} (a w) (d : look [] (p a (.obj 1) w ab) ≠ look [] (sortAttrs a (.obj 1) w ab)) : ¬SortAttrsLaw p := fun L => off [] (sortAttrs_iff.1 (L a _ w ab)) d
/-- `_fields` is not asked for: the names alone give the order. -/
theorem sortAttrs_wrong1 : ¬SortAttrsLaw (fun a _ => do match named_ (← listM a) with | some l => return V.list [.none, V.list ((sortK (fun x => (0, x.1)) l).map (·.2))] | none => raise badShape) := sortAttrs_wrong twoAttrs (tell []) (by decide +kernel)
/-- The fields come behind the others. -/
theorem sortAttrs_wrong2 : ¬SortAttrsLaw (fun a o => do let f ← call "getattr" [o, st "_fields", .nil]; match named_ (← listM a) with | some l => return V.list [.none, V.list ((sortK (fun x => (-rank ((fieldNames f).getD []) x.1, x.1)) l).map (·.2))] | none => raise badShape) :=
  sortAttrs_wrong twoAttrs (tell [.ok (V.list [st "b"])]) (by decide +kernel)
/-- Without fields the order stays. -/
theorem sortAttrs_wrong3 : ¬SortAttrsLaw (fun a o => do let _ ← call "getattr" [o, st "_fields", .nil]; return V.list [.none, a]) := sortAttrs_wrong twoAttrs (tell []) (by decide +kernel)
/-- A `_fields` that is no list is an error. -/
theorem sortAttrs_wrong4 : ¬SortAttrsLaw (fun a o => do let f ← call "getattr" [o, st "_fields", .nil]; if f = .none then raise (typeX (cs "'NoneType' object is not iterable")) else sortAttrs a o) := sortAttrs_wrong twoAttrs (tell []) (by decide +kernel)
/-- The sorted list is the answer, and attrs stays as it was. -/
theorem sortAttrs_wrong5 : ¬SortAttrsLaw (fun a o => do match (← sortAttrs a o).members with | some [_, l] => return V.list [l, a] | _ => return .none) := sortAttrs_wrong twoAttrs (tell []) (by decide +kernel)

def KindsHere : Prop := IsDataLaw isData ∧ IsBoundLaw isBound ∧ AllMethodsLaw allMethods ∧ SplitListLaw splitList ∧ VisibleLaw visibleNameA ∧ ClassifyLaw classify ∧ SortAttrsLaw sortAttrs
theorem kindsHere : KindsHere := ⟨fun _ _ _ => isData_iff.2 rfl, fun _ _ _ => isBound_iff.2 rfl, fun _ _ _ => allMethods_iff.2 rfl, fun _ _ _ _ => splitList_iff.2 rfl,
  fun _ _ _ _ _ _ _ h1 h2 => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact visible_iff.2 rfl, fun _ _ _ => classify_iff.2 rfl, fun _ _ _ _ => sortAttrs_iff.2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
