import PyLean.CoreLibs.AnnotLib.Rows7
import PyLean.CoreLibs.AnnotLib.Tape

/-! What the registry names for Lib/annotationlib.py, eighth part: wrong functions for the functions of the parts five to seven, on a small outside. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

/-! ### The outside for the examples -/

def sV (s : String) : V := .k (.str (cs s))
def iV (n : Int) : V := .k (.int n)
def noV : V := .k .none
def fnA : Fn := ⟨.obj 7, [], [], 0, noV, noV⟩
def fnB : Fn := ⟨.obj 7, [cs "x", cs "y"], [0, 1], 0, noV, noV⟩
/-- 1 is the class `m.C`, 2 the builtin method of an instance, 3 an object of a subclass of str, 4 an annotate function without cells and 5 one with two, 6 a module, 8 a partial of 9, 10 an object without annotations, 11 a wrapper of itself. -/
def T0 : Tables := { bases := [("NotImplementedError", ["NotImplementedError", "Exception"]), ("SystemExit", ["SystemExit"]), ("KeyError", ["KeyError", "Exception"]), ("AttributeError", ["AttributeError", "Exception"])]
                     types := [1], modules := [6], callables := [4, 5, 8, 9, 11], strs := [3], partials := [8]
                     named := [(1, ⟨.ok (sV "m"), .ok none, .ok (cs "C")⟩), (2, ⟨.ok noV, .ok (some ⟨false, .ok (sV "own"), .ok (sV "ty")⟩), .ok (cs "f")⟩)], fns := [(4, fnA), (5, fnB)]
                     texts := [(sV "m", .ok (cs "m")), (sV "ty", .ok (cs "ty")), (.obj 3, .ok (cs "s*"))], reprs := [(iV 5, .ok (cs "5")), (iV 9, .ok (cs "9")), (.obj 1, .ok (cs "<C>")), (.obj 10, .ok (cs "ten")), (.obj 9, .ok (cs "f9")), (sV "u", .ok (cs "'u'")), (.obj 3, .ok (cs "'s*'"))]
                     attrs := [((.obj 10, cs "__annotations__"), .ok none), ((.obj 10, cs "__annotate__"), .ok none), ((.obj 9, cs "__annotations__"), .ok (some (.dict [(sV "a", sV "int"), (sV "b", iV 5)]))), ((.obj 9, cs "__annotate__"), .ok (some (.obj 4))),
                       ((.obj 9, cs "__globals__"), .ok (some (.dict [(sV "g", iV 1)]))), ((.obj 9, cs "__wrapped__"), .ok none), ((.obj 9, cs "__type_params__"), .ok (some (.tup [.obj 10]))), ((.obj 8, cs "__annotations__"), .ok (some (.dict [(sV "a", sV "int")]))),
                       ((.obj 8, cs "__wrapped__"), .ok none), ((.obj 8, cs "func"), .ok (some (.obj 9))), ((.obj 8, cs "__globals__"), .ok none), ((.obj 8, cs "__type_params__"), .ok none), ((.obj 11, cs "__annotations__"), .ok (some (iV 5))), ((.obj 11, cs "__annotate__"), .ok none), ((.obj 11, cs "__wrapped__"), .ok (some (.obj 11)))]
                     cells := [some (iV 5), none], builtins := [(.obj 4, [(cs "b", iV 1)]), (.obj 5, [])], globals := [[(cs "g", iV 2)]], names := [(.obj 10, cs "T")] }
def W0 : World (List Step) := T0.world
def h0 : St := ⟨[], []⟩
/-- A state with nothing on the heap, and a script. -/
def tape (l : List Step) : TS := (h0, l)
def callS (f : Nat) (n : Int) (r : R V) (looks : List PStr := []) : Step := ⟨"call", [.obj f, iV n], looks, r⟩
def mkS (d : Nat) (cells : V := noV) : Step := ⟨"mk", [.obj 7, iV d, cells, noV, noV], [], .ok noV⟩
def nie : R V := .error ("NotImplementedError", [])
def verr : R V := .error ("ValueError", [])
def dA (v : V) : V := .dict [(sV "a", v)]
def getS (t : String) (g l r : V) : Step := ⟨"eval", [sV t, g, l], [], .ok r⟩
/-- An outcome in the place of another one, with the same state. -/
def out {α : Type} (x : R α) (r : R α × TS) : R α × TS := (x, r.2)
/-- The same outcome with another heap. -/
def heapTo {α : Type} (f : St → St) (r : R α × TS) : R α × TS := (r.1, f r.2.1, r.2.2)

/-! ### Texts, and the class namespace -/

/-- Wrong for `_rewrite_star_unpack`: nothing changes; the space in front is not skipped; every text is wrapped; the space is removed. For `type_repr`: `__module__` is left out; `builtins` is written; the module of `__self__` for that of its type; the repr of a class; `Ellipsis`. For `_stringify_single`: a str is quoted; a str object becomes its repr; a class is written by `type_repr`; `Ellipsis`. For `annotations_to_string`: the list of keys is reversed; a str is quoted; a class is written by its repr; one entry is lost. For `get_annotate_from_class_namespace`: the other name first; no second name; None at a KeyError; every exception is caught. -/
theorem textWrong : (¬ OnlyP RewriteIs id ∧ ¬ OnlyP RewriteIs (fun a => if a.head? = some 42 then rewriteStar a else a) ∧ ¬ OnlyP RewriteIs (fun a => cs "(" ++ a ++ cs ",)[0]") ∧ ¬ OnlyP RewriteIs (fun a => rewriteStar (a.dropWhile isSpace))) ∧
    (let S := TypeReprIs W0; let f := fun (i : V × TS) => typeRepr W0 i.1 i.2; ¬ OnlyP S (fun i => if i.1 = .obj 1 then out (.ok (cs "C")) (f i) else f i) ∧ ¬ OnlyP S (fun i => match W0.named i.1 with | some n => (match n.module with | .ok m => (do let a ← W0.str m; let q ← lift n.qual; pure (a ++ cs "." ++ q) : M TS PStr) i.2 | _ => f i) | _ => f i) ∧
      ¬ OnlyP S (fun i => if i.1 = .obj 2 then out (.ok (cs "own.f")) (f i) else f i) ∧ ¬ OnlyP S (fun i => W0.repr i.1 i.2) ∧ ¬ OnlyP S (fun i => if i.1 = .k .ell then out (.ok (cs "Ellipsis")) (f i) else f i)) ∧
    (let S := SingleIs W0; let f := fun (i : V × TS) => stringifySingle W0 i.1 i.2; let g := fun (t : V → M TS PStr) (i : V × TS) => (do let x ← t i.1; pure (.k (.str x)) : M TS V) i.2; ¬ OnlyP S (fun i => match i.1 with | .k (.str _) => g W0.repr i | _ => f i) ∧ ¬ OnlyP S (fun i => if W0.isStr i.1 then g W0.str i else f i) ∧ ¬ OnlyP S (g (typeRepr W0)) ∧ ¬ OnlyP S (fun i => if i.1 = .k .ell then out (.ok (sV "Ellipsis")) (f i) else f i)) ∧
    (let S := StringsIs W0; let f := fun (i : V × TS) => toStrings W0 i.1 i.2; let d := fun (g : List (V × V) → List (V × V)) (i : V × TS) => ((f i).1.map fun v => match v with | .dict l => .dict (g l) | v => v, (f i).2);
      ¬ OnlyP S (d List.reverse) ∧ ¬ OnlyP S (d fun l => l.map fun p => (p.1, .k (.str (cs "'" ++ (match p.2 with | .k (.str s) => s | _ => []) ++ cs "'")))) ∧ ¬ OnlyP S (fun i => (do let l ← W0.items i.1; let r ← mapVals (stringifySingle W0) l; pure (.dict r) : M TS V) i.2) ∧ ¬ OnlyP S (d (List.drop 1))) ∧
    (let item := fun (r : R V) (k : PStr) (s : List PStr) => (r, s ++ [k]); let get := fun (k : PStr) (d : V) (s : List PStr) => ((.ok (.tup [.k (.str k), d]) : R V), s ++ [k]);
      let bad := fun (r : R V) (g : List PStr → R V × List PStr) => ¬ OnlyP (NamespaceIs W0.isa (item r) get) g;
      bad (.ok noV) (get (cs "__annotate_func__") noV) ∧ bad (.error ("KeyError", [])) (item (.error ("KeyError", [])) (cs "__annotate__")) ∧ bad (.error ("KeyError", [])) (fun s => (.ok noV, s ++ [cs "__annotate__"])) ∧ bad (.error ("SystemExit", [])) (fun s => get (cs "__annotate_func__") noV (s ++ [cs "__annotate__"]))) := by
  refine ⟨⟨notOnlyP rewriteE (cs "*a") (by decide +kernel), notOnlyP rewriteE (cs " *a") (by decide +kernel), notOnlyP rewriteE (cs "a") (by decide +kernel), notOnlyP rewriteE (cs " *a") (by decide +kernel)⟩,
    ⟨notOnlyP (typeReprE W0) (.obj 1, tape []) (by decide +kernel), notOnlyP (typeReprE W0) (.obj 2, tape []) (by decide +kernel), notOnlyP (typeReprE W0) (.obj 2, tape []) (by decide +kernel), notOnlyP (typeReprE W0) (.obj 1, tape []) (by decide +kernel), notOnlyP (typeReprE W0) (.k .ell, tape []) (by decide +kernel)⟩,
    ⟨notOnlyP (singleE W0) (sV "u", tape []) (by decide +kernel), notOnlyP (singleE W0) (.obj 3, tape []) (by decide +kernel), notOnlyP (singleE W0) (.obj 1, tape []) (by decide +kernel), notOnlyP (singleE W0) (.k .ell, tape []) (by decide +kernel)⟩,
    ⟨notOnlyP (stringsE W0) (.dict [(sV "a", iV 5), (sV "b", sV "u")], tape []) (by decide +kernel), notOnlyP (stringsE W0) (dA (sV "u"), tape []) (by decide +kernel), notOnlyP (stringsE W0) (dA (.obj 1), tape []) (by decide +kernel), notOnlyP (stringsE W0) (dA (iV 5), tape []) (by decide +kernel)⟩,
    ⟨notOnlyP (namespaceE _ _ _) [] (by decide +kernel), notOnlyP (namespaceE _ _ _) [] (by decide +kernel), notOnlyP (namespaceE _ _ _) [] (by decide +kernel), notOnlyP (namespaceE _ _ _) [] (by decide +kernel)⟩⟩

/-! ### The closure -/

def closureF (i : ClosureIn) : (Option (List Cl) × Cell) × St := buildClosure i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.1 i.2.2.2.2.2.2
def hD : St := ⟨[], [initD [] none none noV 3]⟩
def cIn (f : Fn) (allow : Bool) : ClosureIn := (fun n => if n = 0 then some (iV 5) else none, f, some 1, .k (.bool true), 0, allow, hD)
/-- Wrong for `_build_closure`: an empty tuple for no closure; a full cell is replaced although it may stay; every cell stays; the new objects are not registered; they have no cell; they have no owner; they are of no class; the dict of the cells is lost. -/
theorem closureWrong : (let S := ClosureIs; let f := closureF; let fr := fun (t : Fr → Fr) (i : ClosureIn) => ((f i).1, { (f i).2 with frs := (f i).2.frs.map t }); ¬ OnlyP S (fun i => ((some ((f i).1.1.getD []), (f i).1.2), (f i).2)) ∧ ¬ OnlyP S (fun i => closureF (i.1, i.2.1, i.2.2.1, i.2.2.2.1, i.2.2.2.2.1, false, i.2.2.2.2.2.2)) ∧
    ¬ OnlyP S (fun i => ((some (i.2.1.closure.map .old), (f i).1.2), i.2.2.2.2.2.2)) ∧ ¬ OnlyP S (fun i => ((f i).1, { (f i).2 with sds := i.2.2.2.2.2.2.sds })) ∧ ¬ OnlyP S (fr fun x => { x with cell := .none }) ∧ ¬ OnlyP S (fr fun x => { x with owner := none }) ∧ ¬ OnlyP S (fr fun x => { x with isClass := noV }) ∧ ¬ OnlyP S (fun i => (((f i).1.1, .none), (f i).2))) :=
  ⟨notOnlyP closureE (cIn fnA true) (by decide +kernel), notOnlyP closureE (cIn fnB true) (by decide +kernel), notOnlyP closureE (cIn fnB true) (by decide +kernel), notOnlyP closureE (cIn fnB true) (by decide +kernel), notOnlyP closureE (cIn fnB true) (by decide +kernel), notOnlyP closureE (cIn fnB true) (by decide +kernel), notOnlyP closureE (cIn fnB true) (by decide +kernel), notOnlyP closureE (cIn fnB true) (by decide +kernel)⟩

/-! ### `call_annotate_function` -/

abbrev CI := CallAnnIn (List Step)
def cF (i : CI) : R V × TS := callAnnotate W0 i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
/-- STRING for a function that supports nothing but fake globals: its first call, that with format 2, the new function and its call. -/
def strTape (r : R V) (looks : List PStr := []) (probe : R V := .ok noV) : TS := tape [callS 4 4 nie, callS 4 2 probe, mkS 0, callS 1000 2 r looks]
def fwdTape (r : R V) (l : List Step := []) (looks : List PStr := []) : TS := tape (callS 4 3 nie :: mkS 0 :: callS 1000 2 r looks :: l)
/-- Wrong for `call_annotate_function`. The start: format 2 is passed on; the function is never asked in its own way; each exception of it leads to the fake globals; VALUE that is not supported gives an empty dict; a format that is not known is a NotImplementedError. STRING: the values as they are; no first call with format 2; a function that refuses format 2 too gets fake globals all the same; the globals of the function are used. FORWARDREF: the objects stay stringifiers; the cells are not opened; a second exception is caught too; no second call; the second call keeps the globals; a function that refuses format 2 raises. The option `_is_evaluate` is forgotten. The owner is forgotten. -/
theorem callWrong : (let S := CallAnnIs W0;
    (¬ OnlyP S (fun i => if fmtIs i.2.1 2 then W0.call i.1 [i.2.1] i.2.2.2.2 else cF i) ∧ ¬ OnlyP S (fun i => if fmtIs i.2.1 4 then callString W0 i.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 else cF i) ∧ ¬ OnlyP S (fun i => match W0.call i.1 [i.2.1] i.2.2.2.2 with | (.error _, s) => callString W0 i.1 i.2.2.1 i.2.2.2.1 s | r => r) ∧
      ¬ OnlyP S (fun i => match cF i with | (.error ("RuntimeError", _), s) => (.ok (.dict []), s) | r => r) ∧ ¬ OnlyP S (fun i => match cF i with | (.error ("ValueError", _), s) => (nie, s) | r => r)) ∧
    (¬ OnlyP S (fun i => match cF i with | (.ok (.dict l), s) => (.ok (.dict (l.map fun p => (p.1, iV 5))), s) | r => r) ∧ ¬ OnlyP S (fun i => match W0.call i.1 [i.2.1] i.2.2.2.2 with | (.error _, s) => (do let r ← fakeCall W0 fnA (initD [] none none (.k (.bool false)) 4) none false; lift r.2.2 : M TS V) s | r => r) ∧
      ¬ OnlyP S (fun i => match cF i with | (.ok (.dict _), s) => (.ok (.dict []), s) | r => r) ∧ ¬ OnlyP S (fun i => heapTo (fun h => { h with sds := h.sds.map fun d => { d with globals := some 0 } }) (cF i))) ∧
    (¬ OnlyP S (fun i => heapTo (fun h => { h with frs := h.frs.map fun f => { f with isRef := false } }) (cF i)) ∧ ¬ OnlyP S (fun i => match cF i with | (.error _, s) => (.ok noV, s) | r => r) ∧ ¬ OnlyP S (fun i => heapTo (fun h => { h with sds := h.sds.take 1 }) (cF i)) ∧ ¬ OnlyP S (fun i => heapTo (fun h => { h with sds := h.sds.map fun d => { d with items := [(cs "b", iV 1), (cs "g", iV 2)] } }) (cF i))) ∧
    (¬ OnlyP S (fun i => cF (i.1, i.2.1, i.2.2.1, false, i.2.2.2.2)) ∧ ¬ OnlyP S (fun i => cF (i.1, i.2.1, none, i.2.2.2.1, i.2.2.2.2)))) := by
  have e := callAnnE W0
  exact ⟨⟨notOnlyP e (.obj 4, iV 2, none, false, tape [callS 4 2 (.ok noV)]) (by decide +kernel), notOnlyP e (.obj 4, iV 4, none, false, tape [callS 4 4 (.ok (dA (iV 5)))]) (by decide +kernel), notOnlyP e (.obj 4, iV 4, none, false, tape [callS 4 4 verr]) (by decide +kernel), notOnlyP e (.obj 4, iV 1, none, false, tape [callS 4 1 nie]) (by decide +kernel), notOnlyP e (.obj 4, iV 9, none, false, tape [callS 4 9 nie]) (by decide +kernel)⟩,
    ⟨notOnlyP e (.obj 4, iV 4, none, false, strTape (.ok (dA (iV 5)))) (by decide +kernel), notOnlyP e (.obj 4, iV 4, none, false, strTape (.ok (dA (iV 5)))) (by decide +kernel), notOnlyP e (.obj 4, iV 4, none, false, tape [callS 4 4 nie, callS 4 2 nie, callS 4 1 (.ok (dA (iV 5)))]) (by decide +kernel), notOnlyP e (.obj 4, iV 4, none, false, strTape (.ok (dA (iV 5)))) (by decide +kernel)⟩,
    ⟨notOnlyP e (.obj 4, iV 3, none, false, fwdTape (.ok (dA (.st 0))) [] [cs "u"]) (by decide +kernel), notOnlyP e (.obj 4, iV 3, none, false, fwdTape verr [mkS 1, callS 1001 2 verr]) (by decide +kernel), notOnlyP e (.obj 4, iV 3, none, false, fwdTape verr [mkS 1, callS 1001 2 (.ok (dA (iV 5)))]) (by decide +kernel), notOnlyP e (.obj 4, iV 3, none, false, fwdTape verr [mkS 1, callS 1001 2 (.ok (dA (iV 5)))]) (by decide +kernel)⟩,
    notOnlyP e (.obj 4, iV 4, none, true, strTape (.ok (iV 5))) (by decide +kernel), notOnlyP e (.obj 4, iV 3, some 1, false, fwdTape (.ok (dA (.st 0))) [] [cs "u"]) (by decide +kernel)⟩
def eF (i : V × V × Option Nat × TS) : R V × TS := callEvaluate W0 i.1 i.2.1 i.2.2.1 i.2.2.2
/-- Wrong for `call_evaluate_function`: `_is_evaluate` is false; the owner is not passed on; always VALUE. -/
theorem evaluateWrong : (let S := EvaluateIs W0; ¬ OnlyP S (fun i => cF (i.1, i.2.1, i.2.2.1, false, i.2.2.2)) ∧ ¬ OnlyP S (fun i => eF (i.1, i.2.1, none, i.2.2.2)) ∧ ¬ OnlyP S (fun i => eF (i.1, iV 1, i.2.2.1, i.2.2.2))) :=
  ⟨notOnlyP (evaluateE W0) (.obj 4, iV 4, none, strTape (.ok (iV 5))) (by decide +kernel), notOnlyP (evaluateE W0) (.obj 4, iV 3, some 1, fwdTape (.ok (.st 0)) [] [cs "u"]) (by decide +kernel), notOnlyP (evaluateE W0) (.obj 4, iV 4, none, tape [callS 4 4 (.ok (iV 5))]) (by decide +kernel)⟩

/-! ### `get_annotations` -/

def dF (i : V × TS) : R (Option V) × TS := dunder W0 i.1 i.2
def baseS (r : R V) : Step := ⟨"base", [.obj 1], [], r⟩
/-- Wrong for `_get_dunder_annotations`: an AttributeError passes; another exception is None; a value that is no dict is given back; an empty dict for None; a copy that is empty. For `_get_and_call_annotate`: a value that is no dict is given back; None for an exception; always VALUE; the object is not the owner. -/
theorem dunderWrong : (let S := DunderIs W0; ¬ OnlyP S (fun i => if W0.isType i.1 then ((W0.baseAnn i.1 i.2).1.map some, (W0.baseAnn i.1 i.2).2) else dF i) ∧ ¬ OnlyP S (fun i => match dF i with | (.error _, s) => (.ok none, s) | r => r) ∧ ¬ OnlyP S (fun i => W0.getattr i.1 (cs "__annotations__") i.2) ∧ ¬ OnlyP S (fun i => match dF i with | (.ok none, s) => (.ok (some (.dict [])), s) | r => r) ∧ ¬ OnlyP S (fun i => match dF i with | (.ok (some _), s) => (.ok (some (.dict [])), s) | r => r)) ∧
    (let S := GetCallIs W0; let f := fun (i : V × V × TS) => getCall W0 i.1 i.2.1 i.2.2; ¬ OnlyP S (fun i => match f i with | (.error ("ValueError", _), s) => (.ok (some (iV 5)), s) | r => r) ∧ ¬ OnlyP S (fun i => match f i with | (.error _, s) => (.ok none, s) | r => r) ∧ ¬ OnlyP S (fun i => f (i.1, iV 1, i.2.2)) ∧ ¬ OnlyP S (fun i => heapTo (fun h => { h with sds := h.sds.map fun d => { d with owner := none } }) (f i)) ∧ ¬ OnlyP S (fun i => match f i with | (.ok none, s) => (.ok (some (.dict [])), s) | r => r)) :=
  ⟨⟨notOnlyP (dunderE W0) (.obj 1, tape [baseS (.error ("AttributeError", []))]) (by decide +kernel), notOnlyP (dunderE W0) (.obj 1, tape [baseS verr]) (by decide +kernel), notOnlyP (dunderE W0) (.obj 11, tape []) (by decide +kernel), notOnlyP (dunderE W0) (.obj 10, tape []) (by decide +kernel), notOnlyP (dunderE W0) (.obj 9, tape []) (by decide +kernel)⟩,
    notOnlyP (getCallE W0) (.obj 9, iV 1, tape [callS 4 1 (.ok (iV 9))]) (by decide +kernel), notOnlyP (getCallE W0) (.obj 9, iV 1, tape [callS 4 1 verr]) (by decide +kernel), notOnlyP (getCallE W0) (.obj 9, iV 4, tape [callS 4 4 (.ok (.dict []))]) (by decide +kernel), notOnlyP (getCallE W0) (.obj 9, iV 3, fwdTape (.ok (.dict []))) (by decide +kernel), notOnlyP (getCallE W0) (.obj 10, iV 1, tape []) (by decide +kernel)⟩
abbrev GI := GetIn (List Step)
def gF (i : GI) : R V × TS := getAnnotations W0 5 i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2
def gG (g : V) : V := .dict [(sV "g", g)]
def lT : V := .dict [(sV "T", .obj 10)]
/-- Wrong for `get_annotations`: `eval_str` is forgotten; `eval_str` with another format is ignored; no type parameters; `globals` is forgotten; `locals` is forgotten; a partial is not unwrapped; `{}` for an object that is no class and no callable; STRING returns `__annotations__` as it is; FORWARDREF asks `__annotate__` first; a dict that is empty for VALUE; format 2 is VALUE; a format that is not known is VALUE. -/
theorem getWrong : (let S := GetIs W0 5; ¬ OnlyP S (fun i => gF (i.1, i.2.1, i.2.2.1, false, i.2.2.2.2)) ∧ ¬ OnlyP S (fun i => if fmtIs i.2.2.2.2.1 1 then gF i else gF (i.1, i.2.1, i.2.2.1, false, i.2.2.2.2)) ∧
    ¬ OnlyP S (fun i => (do let sp ← spaces W0 5 i.1 i.2.1 i.2.2.1; let r ← mapVals (evalOne W0 sp.1 sp.2) [(sV "a", sV "int"), (sV "b", iV 5)]; pure (.dict r) : M TS V) i.2.2.2.2.2) ∧ ¬ OnlyP S (fun i => gF (i.1, none, i.2.2)) ∧ ¬ OnlyP S (fun i => gF (i.1, i.2.1, none, i.2.2.2)) ∧
    ¬ OnlyP S (fun i => if W0.isPartial i.1 i.2.2.2.2.2 then gF (i.1, some noV, i.2.2) else gF i) ∧ ¬ OnlyP S (fun i => match gF i with | (.error ("TypeError", _), s) => (.ok (.dict []), s) | r => r) ∧ ¬ OnlyP S (fun i => if fmtIs i.2.2.2.2.1 4 then gF (i.1, i.2.1, i.2.2.1, i.2.2.2.1, iV 3, i.2.2.2.2.2) else gF i) ∧
    ¬ OnlyP S (fun i => if fmtIs i.2.2.2.2.1 3 then (do let r ← getCall W0 i.1 (iV 3); pure (r.getD noV) : M TS V) i.2.2.2.2.2 else gF i) ∧ ¬ OnlyP S (fun i => out (.ok (.dict [])) (gF i)) ∧ ¬ OnlyP S (fun i => if fmtIs i.2.2.2.2.1 2 ∨ i.2.2.2.2.1 = iV 9 then gF (i.1, i.2.1, i.2.2.1, i.2.2.2.1, iV 1, i.2.2.2.2.2) else gF i)) := by
  have e := getE W0 5; have t1 := getS "int" (gG (iV 1)) lT (iV 7)
  exact ⟨notOnlyP e (.obj 9, none, none, true, iV 1, tape [getS "int" (gG (iV 1)) lT (iV 7)]) (by decide +kernel), notOnlyP e (.obj 9, none, none, true, iV 3, tape []) (by decide +kernel), notOnlyP e (.obj 9, none, none, true, iV 1, tape [getS "int" (gG (iV 1)) lT (iV 7)]) (by decide +kernel),
    notOnlyP e (.obj 9, some (gG (iV 3)), none, true, iV 1, tape [getS "int" (gG (iV 3)) lT (iV 7)]) (by decide +kernel), notOnlyP e (.obj 9, none, some (gG (iV 4)), true, iV 1, tape [getS "int" (gG (iV 1)) (.dict [(sV "T", .obj 10), (sV "g", iV 4)]) (iV 7)]) (by decide +kernel), notOnlyP e (.obj 8, none, none, true, iV 1, tape [getS "int" (gG (iV 1)) noV (iV 7)]) (by decide +kernel),
    notOnlyP e (.obj 10, none, none, false, iV 1, tape []) (by decide +kernel), notOnlyP e (.obj 9, none, none, false, iV 4, tape [callS 4 4 (.ok (dA (sV "z")))]) (by decide +kernel), notOnlyP e (.obj 9, none, none, false, iV 3, tape [callS 4 3 (.ok (dA (sV "z")))]) (by decide +kernel), notOnlyP e (.obj 9, none, none, false, iV 1, tape []) (by decide +kernel), notOnlyP e (.obj 9, none, none, false, iV 2, tape []) (by decide +kernel)⟩

/-! ### The rows -/

def TextRow : Prop := (OnlyP RewriteIs rewriteStar ∧ ∀ (τ : Type) (W : World τ), OnlyP (TypeReprIs W) (fun i => typeRepr W i.1 i.2) ∧ OnlyP (SingleIs W) (fun i => stringifySingle W i.1 i.2) ∧ OnlyP (StringsIs W) (fun i => toStrings W i.1 i.2)) ∧
  (∀ (σ : Type) (isa) (item : PStr → M σ V) (get : PStr → V → M σ V), OnlyP (NamespaceIs isa item get) (fromNamespace isa item get)) ∧ (type_of% textWrong)
theorem textRow_proven : TextRow := ⟨⟨rewriteE, fun _ W => ⟨typeReprE W, singleE W, stringsE W⟩⟩, fun _ => namespaceE, textWrong⟩
def ClosureRow : Prop := OnlyP ClosureIs closureF ∧ (type_of% closureWrong)
theorem closureRow_proven : ClosureRow := ⟨closureE, closureWrong⟩
def CallRow : Prop := (∀ (τ : Type) (W : World τ), OnlyP (CallAnnIs W) (fun i => callAnnotate W i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) ∧ OnlyP (EvaluateIs W) (fun i => callEvaluate W i.1 i.2.1 i.2.2.1 i.2.2.2)) ∧ (type_of% callWrong) ∧ (type_of% evaluateWrong)
theorem callRow_proven : CallRow := ⟨fun _ W => ⟨callAnnE W, evaluateE W⟩, callWrong, evaluateWrong⟩
def GetRow : Prop := (∀ (τ : Type) (W : World τ), OnlyP (DunderIs W) (fun i => dunder W i.1 i.2) ∧ OnlyP (GetCallIs W) (fun i => getCall W i.1 i.2.1 i.2.2) ∧ (∀ fuel, OnlyP (GetIs W fuel) (fun i => getAnnotations W fuel i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2)) ∧ UnwrapLaw W) ∧ (type_of% dunderWrong) ∧ (type_of% getWrong)
theorem getRow_proven : GetRow := ⟨fun _ W => ⟨dunderE W, getCallE W, getE W, unwrapLaw W⟩, dunderWrong, getWrong⟩
end PyLean.CoreLibs.AnnotLib
