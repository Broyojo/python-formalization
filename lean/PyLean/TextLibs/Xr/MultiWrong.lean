import PyLean.TextLibs.Xr.Multi
import PyLean.TextLibs.Xr.PacketWrong

/-! The laws of _MultiCallMethod, MultiCallIterator, MultiCall and _Method for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

def TwoLaw (a b : String) (p : V → V → M V) : Prop := ∀ x y w s, p x y w s = (.ok .none, s.put [(cs a, x), (cs b, y)])
/-- The list of the calls is new and empty. -/
def MultiInitLaw (p : V → M V) : Prop := ∀ x w s, p x w s = (.ok .none, s.put [(cs "self._MultiCall__server", x), (cs "self._MultiCall__call_list", .nil)])
def ResultsLaw (p : V → M V) : Prop := ∀ x w s, p x w s = (.ok .none, s.put [(cs "self.results", x)])
def ArgsLaw (At : List V → World → S → R V → Prop) (p : List V → M V) : Prop := ∀ a w s, At a w s (p a w s)
def mmInit : V → V → M V := initTwo "self._MultiCallMethod__call_list" "self._MultiCallMethod__name"
def methodInit : V → V → M V := initTwo "self._Method__send" "self._Method__name"
def multiInit (server : V) : M V := initTwo "self._MultiCall__server" "self._MultiCall__call_list" server .nil
def iterInit : V → M V := putA "self.results"
abbrev MmAttrLaw := L1 (DottedAt "MultiCallMethod" "__call_list")
abbrev MethodAttrLaw := L1 (DottedAt "Method" "__send")
abbrev MultiAttrLaw := L1 fun v _ => MultiAttrAt v
def MultiHere : Prop := TwoLaw "self._MultiCallMethod__call_list" "self._MultiCallMethod__name" mmInit ∧ MmAttrLaw (dotted "MultiCallMethod" "__call_list") ∧ ArgsLaw KeepCallAt keepCall ∧
  ResultsLaw iterInit ∧ L1 ResultAt resultAt ∧ MultiInitLaw multiInit ∧ L0 MultiReprAt multiRepr ∧ MultiAttrLaw multiAttr ∧ L0 MultiCallAt multiCall
def MethodHere : Prop := TwoLaw "self._Method__send" "self._Method__name" methodInit ∧ MethodAttrLaw (dotted "Method" "__send") ∧ ArgsLaw SendCallAt sendCall
theorem multiHere : MultiHere := ⟨fun _ _ _ _ => rfl, fun _ _ _ => dotted_iff.2 rfl, fun _ _ _ => keepCall_iff.2 rfl, fun _ _ _ => rfl, fun _ _ _ => result_iff.2 rfl, fun _ _ _ => rfl, fun _ _ => multiRepr_iff.2 rfl,
  fun _ w _ => (multiAttr_iff (w := w)).2 rfl, fun _ _ => multiCall_iff.2 rfl⟩
theorem methodHere : MethodHere := ⟨fun _ _ _ _ => rfl, fun _ _ _ => dotted_iff.2 rfl, fun _ _ _ => sendCall_iff.2 rfl⟩

/-! ### The inits -/
theorem two_wrong {a b p} (d : look [a, b] (p (.int 1) (.int 2) (tell []) (have_ [])) ≠ look [a, b] ((.ok V.none, (have_ []).put [(cs a, .int 1), (cs b, .int 2)]) : R V)) : ¬TwoLaw a b p := fun L => off _ (L _ _ _ _) d
theorem mmInit_wrong1 : ¬TwoLaw "self._MultiCallMethod__call_list" "self._MultiCallMethod__name" (fun a b => mmInit b a) := two_wrong (by decide +kernel)
/-- The list is a new one. -/
theorem mmInit_wrong2 : ¬TwoLaw "self._MultiCallMethod__call_list" "self._MultiCallMethod__name" (fun _ b => mmInit .nil b) := two_wrong (by decide +kernel)
theorem mmInit_wrong3 : ¬TwoLaw "self._MultiCallMethod__call_list" "self._MultiCallMethod__name" (fun a b => do mmInit a (.str (← strM b))) := two_wrong (by decide +kernel)
theorem methodInit_wrong1 : ¬TwoLaw "self._Method__send" "self._Method__name" (fun a b => methodInit b a) := two_wrong (by decide +kernel)
theorem methodInit_wrong2 : ¬TwoLaw "self._Method__send" "self._Method__name" (fun a _ => putA "self._Method__send" a) := two_wrong (by decide +kernel)
theorem methodInit_wrong3 : ¬TwoLaw "self._Method__send" "self._Method__name" (fun a b => do methodInit a (.str (← strM b))) := two_wrong (by decide +kernel)
def initNames : List String := ["self._MultiCall__server", "self._MultiCall__call_list"]
theorem multiInit_wrong {p} (s) (d : look initNames (p (.int 1) (tell []) s) ≠ look initNames ((.ok V.none, s.put [(cs "self._MultiCall__server", .int 1), (cs "self._MultiCall__call_list", .nil)]) : R V)) : ¬MultiInitLaw p := fun L => off _ (L _ _ _) d
theorem multiInit_wrong1 : ¬MultiInitLaw (fun _ => initTwo "self._MultiCall__server" "self._MultiCall__call_list" .none .nil) := multiInit_wrong (have_ []) (by decide +kernel)
theorem multiInit_wrong2 : ¬MultiInitLaw (fun x => initTwo "self._MultiCall__server" "self._MultiCall__call_list" x (Dt.tupleV [])) := multiInit_wrong (have_ []) (by decide +kernel)
/-- The calls of before stay at a second __init__. -/
theorem multiInit_wrong3 : ¬MultiInitLaw (putA "self._MultiCall__server") := multiInit_wrong (have_ [("self._MultiCall__call_list", V.list [.int 1])]) (by decide +kernel)
theorem iterInit_wrong {p} (x) (d : look ["self.results"] (p x (tell []) (have_ [])) ≠ look ["self.results"] ((.ok V.none, (have_ []).put [(cs "self.results", x)]) : R V)) : ¬ResultsLaw p := fun L => off _ (L _ _ _) d
theorem iterInit_wrong1 : ¬ResultsLaw (fun x => ifV x (iterInit x) (iterInit .nil)) := iterInit_wrong .none (by decide +kernel)
/-- The results are copied to a tuple. -/
theorem iterInit_wrong2 : ¬ResultsLaw (fun x => match listOf x with | some l => iterInit (Dt.tupleV l) | none => iterInit x) := iterInit_wrong .nil (by decide +kernel)
theorem iterInit_wrong3 : ¬ResultsLaw (fun x => do let _ ← iterInit x; return x) := iterInit_wrong (.int 1) (by decide +kernel)

/-! ### Names with a dot -/
def mmS : S := have_ [("self._MultiCallMethod__call_list", .nil), ("self._MultiCallMethod__name", st "a")]
def meS : S := have_ [("self._Method__send", .obj 1), ("self._Method__name", st "a")]
theorem mmAttr_wrong {p : V → M V} (d : look [] (p (st "b") (tell []) mmS) ≠ look [] (dotted "MultiCallMethod" "__call_list" (st "b") (tell []) mmS)) : ¬MmAttrLaw p := no1 (At := DottedAt "MultiCallMethod" "__call_list") (m := dotted "MultiCallMethod" "__call_list") dotted_iff (st "b") [] _ _ d
theorem methodAttr_wrong {p : V → M V} (d : look [] (p (st "b") (tell []) meS) ≠ look [] (dotted "Method" "__send" (st "b") (tell []) meS)) : ¬MethodAttrLaw p := no1 (At := DottedAt "Method" "__send") (m := dotted "Method" "__send") dotted_iff (st "b") [] _ _ d
/-- Only the last name -/
theorem mmGetattr_wrong1 : ¬MmAttrLaw (fun v => do return madeTwo "_MultiCallMethod" (← priv "self._MultiCallMethod__call_list") v) := mmAttr_wrong (by decide +kernel)
theorem mmGetattr_wrong2 : ¬MmAttrLaw (fun v => do return madeTwo "_MultiCallMethod" (← priv "self._MultiCallMethod__call_list") (.str ((← strM (← priv "self._MultiCallMethod__name")) ++ (← strM v)))) := mmAttr_wrong (by decide +kernel)
theorem mmGetattr_wrong3 : ¬MmAttrLaw (fun v => do return madeTwo "_MultiCallMethod" (← priv "self._MultiCallMethod__call_list") (.str ((← strM v) ++ (46 :: (← strM (← priv "self._MultiCallMethod__name")))))) := mmAttr_wrong (by decide +kernel)
/-- An object of the other class -/
theorem mmGetattr_wrong4 : ¬MmAttrLaw (fun v => do return madeTwo "_Method" (← priv "self._MultiCallMethod__call_list") (.str ((← strM (← priv "self._MultiCallMethod__name")) ++ (46 :: (← strM v))))) := mmAttr_wrong (by decide +kernel)
theorem methodGetattr_wrong1 : ¬MethodAttrLaw (fun v => do return madeTwo "_Method" (← priv "self._Method__send") v) := methodAttr_wrong (by decide +kernel)
theorem methodGetattr_wrong2 : ¬MethodAttrLaw (fun v => do return madeTwo "_Method" (← priv "self._Method__send") (.str ((← strM (← priv "self._Method__name")) ++ (47 :: (← strM v))))) := methodAttr_wrong (by decide +kernel)
/-- self itself with a longer name -/
theorem methodGetattr_wrong3 : ¬MethodAttrLaw (fun v => do let _ ← putA "self._Method__name" (.str ((← strM (← priv "self._Method__name")) ++ (46 :: (← strM v)))); return cls "self") := methodAttr_wrong (by decide +kernel)
def mcS (l : List V) (server : V := .obj 1) : S := have_ [("self._MultiCall__call_list", V.list l), ("self._MultiCall__server", server), ("self.__class__.__name__", st "Sub")]
theorem multiAttr_wrong {p : V → M V} (l) (d : look [] (p (st "b") (tell []) (mcS l)) ≠ look [] (multiAttr (st "b") (tell []) (mcS l))) : ¬MultiAttrLaw p := no1 (At := fun v _ => MultiAttrAt v) (m := multiAttr) (fun {_ w _ _} => multiAttr_iff (w := w)) (st "b") [] _ _ d
theorem multiGetattr_wrong1 : ¬MultiAttrLaw (fun v => return madeTwo "_MultiCallMethod" .nil v) := multiAttr_wrong [.int 1] (by decide +kernel)
theorem multiGetattr_wrong2 : ¬MultiAttrLaw (fun v => do return madeTwo "_MultiCallMethod" (← priv "self._MultiCall__server") v) := multiAttr_wrong [] (by decide +kernel)
theorem multiGetattr_wrong3 : ¬MultiAttrLaw (fun v => do return madeTwo "_MultiCallMethod" (← priv "self._MultiCall__call_list") (.str (46 :: (← strM v)))) := multiAttr_wrong [] (by decide +kernel)

/-! ### Calls -/
theorem args_wrong {At : List V → World → S → R V → Prop} {p m : List V → M V} (h : ∀ {a w s y}, At a w s y ↔ y = m a w s) (a ns w s) (d : look ns (p a w s) ≠ look ns (m a w s)) : ¬ArgsLaw At p := fun L => law_wrong (fun _ _ _ => h) ns w s d (L a w s)
def mmN : List String := ["self._MultiCallMethod__call_list"]
def mm1 : S := have_ [("self._MultiCallMethod__call_list", V.list [.int 0]), ("self._MultiCallMethod__name", st "a")]
/-- The new call comes first. -/
theorem mmCall_wrong1 : ¬ArgsLaw KeepCallAt (fun a => do putA "self._MultiCallMethod__call_list" (.cons (Dt.tupleV [← priv "self._MultiCallMethod__name", Dt.tupleV a]) (← priv "self._MultiCallMethod__call_list"))) := args_wrong keepCall_iff [.int 1] mmN (tell []) mm1 (by decide +kernel)
/-- The arguments are not in a tuple of their own. -/
theorem mmCall_wrong2 : ¬ArgsLaw KeepCallAt (fun a => do putA "self._MultiCallMethod__call_list" (V.list [.int 0, Dt.tupleV ((← priv "self._MultiCallMethod__name") :: a)])) := args_wrong keepCall_iff [.int 1] mmN (tell []) mm1 (by decide +kernel)
theorem mmCall_wrong3 : ¬ArgsLaw KeepCallAt (fun a => do putA "self._MultiCallMethod__call_list" (V.list [.int 0, Dt.tupleV [← priv "self._MultiCallMethod__name", V.list a]])) := args_wrong keepCall_iff [.int 1] mmN (tell []) mm1 (by decide +kernel)
/-- The answer is the list. -/
theorem mmCall_wrong4 : ¬ArgsLaw KeepCallAt (fun a => do let _ ← keepCall a; priv "self._MultiCallMethod__call_list") := args_wrong keepCall_iff [.int 1] mmN (tell []) mm1 (by decide +kernel)
theorem methodCall_wrong1 : ¬ArgsLaw SendCallAt (fun a => do applyV (← priv "self._Method__send") ((← priv "self._Method__name") :: a)) := args_wrong sendCall_iff [.int 1] [] (tell []) meS (by decide +kernel)
/-- The answer is lost. -/
theorem methodCall_wrong2 : ¬ArgsLaw SendCallAt (fun a => do let _ ← sendCall a; return .none) := args_wrong sendCall_iff [] [] (tell [ok (.int 5)]) meS (by decide +kernel)
theorem methodCall_wrong3 : ¬ArgsLaw SendCallAt (fun a => do applyV (← priv "self._Method__send") [← priv "self._Method__name", V.list a]) := args_wrong sendCall_iff [] [] (tell []) meS (by decide +kernel)

/-! ### MultiCallIterator.__getitem__ -/
def rS (l : List V) : S := have_ [("self.results", V.list l)]
def rN : List String := ["raised.faultCode", "raised.faultString"]
def fd : V := dictV [(st "faultCode", .int 4), (st "faultString", st "m")]
def picked (f : V → M V) (i : V) : M V := do f (← itemOf (← ownA "self.results" "MultiCallIterator") i)
/-- A fault is the answer and no error. -/
theorem iterItem_wrong1 : ¬L1 ResultAt (picked fun x => if isDict x = true then return x else itemOf x (.int 0)) := no1 result_iff (.int 0) rN (tell []) (rS [fd]) (by decide +kernel)
theorem iterItem_wrong2 : ¬L1 ResultAt (picked fun x => do let c ← keyOf x "faultCode"; let t ← keyOf x "faultString"; faultRaised t c) := no1 result_iff (.int 0) rN (tell []) (rS [fd]) (by decide +kernel)
/-- The list itself and not its member -/
theorem iterItem_wrong3 : ¬L1 ResultAt (picked fun x => return x) := no1 result_iff (.int 0) rN (tell []) (rS [V.list [.int 5]]) (by decide +kernel)
/-- An empty list is None. -/
theorem iterItem_wrong4 : ¬L1 ResultAt (picked fun x => if x = .nil then return .none else itemOf x (.int 0)) := no1 result_iff (.int 0) rN (tell []) (rS [.nil]) (by decide +kernel)
/-- A tuple counts as a list. -/
theorem iterItem_wrong5 : ¬L1 ResultAt (picked fun x => itemOf x (.int 0)) := no1 result_iff (.int 0) rN (tell []) (rS [Dt.tupleV [.int 5]]) (by decide +kernel)
/-- What is no list is given back as it is. -/
theorem iterItem_wrong6 : ¬L1 ResultAt (picked fun x => if (listOf x).isSome = true then itemOf x (.int 0) else return x) := no1 result_iff (.int 0) rN (tell []) (rS [.int 5]) (by decide +kernel)
/-- A negative place is an error. -/
theorem iterItem_wrong7 : ¬L1 ResultAt (fun i => if ((numOf i).getD 0) < 0 then raise (rangeX "list") else resultAt i) := no1 result_iff (.int (-1)) rN (tell []) (rS [V.list [.int 5]]) (by decide +kernel)
/-- A key of a subclass of str is not found by its text. -/
theorem iterItem_wrong8 : ¬L1 ResultAt (fun i => unseen "text of " (resultAt i)) := no1 result_iff (.int 0) rN (tell [])
  (have_ [("text of 5", st "faultCode"), ("self.results", V.list [dictV [(.obj 5, .int 4), (st "faultString", st "m")]])]) (by decide +kernel)

/-! ### MultiCall -/
/-- The name does not follow a subclass. -/
theorem multiRepr_wrong1 : ¬L0 MultiReprAt (do let i ← call "id" [cls "self"]; return .str (cs "<MultiCall at " ++ (hexId ((numOf i).getD 0) ++ cs ">"))) := no0 multiRepr_iff [] (tell [ok (.int 255)]) (mcS []) (by decide +kernel)
theorem multiRepr_wrong2 : ¬L0 MultiReprAt (do let i ← call "id" [cls "self"]; return .str (cs "<Sub at " ++ ((hexId ((numOf i).getD 0)).drop 2 ++ cs ">"))) := no0 multiRepr_iff [] (tell [ok (.int 255)]) (mcS []) (by decide +kernel)
/-- Large letters -/
theorem multiRepr_wrong3 : ¬L0 MultiReprAt (do let _ ← call "id" [cls "self"]; return .str (cs "<Sub at 0xFF>")) := no0 multiRepr_iff [] (tell [ok (.int 255)]) (mcS []) (by decide +kernel)
def twoCalls : List V := [Dt.tupleV [st "a", Dt.tupleV [.int 1]], Dt.tupleV [st "b", Dt.tupleV []]]
def mcW : World := tell [ok (.obj 2), ok (V.list [.int 9])]
def sent (f : List (V × V) → V) (after : V → M V) : M V := do
  match (listOf (← priv "self._MultiCall__call_list")).bind duos with
  | some ps => do after (← method "multicall" (← method ".system" (← priv "self._MultiCall__server") []) [f ps])
  | none => raise badShape
def asked (ps : List (V × V)) : V := V.list (ps.map fun p => dictV [(st "methodName", p.1), (st "params", p.2)])
theorem multiCall_wrong {p : M V} (d : look initNames (p mcW (mcS twoCalls)) ≠ look initNames (multiCall mcW (mcS twoCalls))) : ¬L0 MultiCallAt p := no0 multiCall_iff initNames _ _ d
/-- The list of the calls is emptied. -/
theorem multiCall_wrong1 : ¬L0 MultiCallAt (do let r ← multiCall; let _ ← putA "self._MultiCall__call_list" .nil; return r) := multiCall_wrong (by decide +kernel)
theorem multiCall_wrong2 : ¬L0 MultiCallAt (sent (fun ps => asked ps.reverse) fun r => return made "MultiCallIterator" r) := multiCall_wrong (by decide +kernel)
/-- The bare results -/
theorem multiCall_wrong3 : ¬L0 MultiCallAt (sent asked fun r => return r) := multiCall_wrong (by decide +kernel)
theorem multiCall_wrong4 : ¬L0 MultiCallAt (sent (fun ps => V.list (ps.map fun p => dictV [(st "methodname", p.1), (st "params", p.2)])) fun r => return made "MultiCallIterator" r) := multiCall_wrong (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
