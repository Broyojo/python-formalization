import PyLean.CoreLibs.AnnotLib.Rows11
import PyLean.CoreLibs.AnnotLib.Rows8
import PyLean.CoreLibs.AnnotLib.TapeRef

/-! What the registry names for Lib/annotationlib.py, twelfth part: wrong functions for ForwardRef, and the rows. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

/-! ### The outside for the examples -/

/-- 1 is a class of the module `m1` with the type parameter 10, which is called T; 4 a function; 6 the module `m1`. The name x is 2 in the globals 0, 5 in the globals 1, 7 in the class, 3 in builtins. -/
def T1 : Tables := { T0 with globals := [[(cs "x", iV 2)], [(cs "x", iV 5)]], sysModules := [(sV "m1", .obj 6)]
                             attrs := [((.obj 1, cs "__module__"), .ok (some (sV "m1")))]
                             bases := [("SyntaxError", ["SyntaxError", "Exception"]), ("ValueError", ["ValueError", "Exception"]), ("NameError", ["NameError", "Exception"])]
                             reprs := [(sV "m1", .ok (cs "'m1'")), (sV "x", .ok (cs "'x'")), (sV "y", .ok (cs "'y'")), (.obj 4, .ok (cs "f4")), (iV 5, .ok (cs "5")), (sV "*a", .ok (cs "'*a'"))]
                             unparse := [(aName (cs "x"), .ok (cs "x")), (aName (cs "m.C"), .ok (cs "m.C"))] }
def Q1 : RefTables := { dattrs := [((.obj 6, cs "__dict__"), .ok (some 1)), ((.obj 4, cs "__globals__"), .ok (some 1))], tparams := [(.obj 1, .ok (some [.obj 10])), (.obj 4, .ok none)], pnames := [(.obj 10, .ok (cs "T"))]
                        varsOf := [(.obj 1, .ok [(cs "x", iV 7)])], idents := [cs "x", cs "T", cs "z"], builtin := [(cs "x", iV 3)], formats := [(iV 9, cs "9")], parseEval := [(cs "x", .ok (aName (cs "x")))] }
def W1 : RefWorld (List Step) := T1.refWorld Q1
/-- A ForwardRef with a text. -/
def rf (t : String) : Fr := { isRef := true, arg := some (cs t) }
def hR (l : List Fr) (t : List Step := []) : TS := (⟨l, []⟩, t)
def stepR (k : String) (a : List V) (r : R V) : Step := ⟨k, a, [], r⟩

/-! ### Creation, the text and the code -/

/-- Wrong for `__init__`: only the text is set; the two flags are exchanged; no check of the type; the stored text stays; the stringifier dict is lost. For `__init_subclass__`: no exception. For `_ExtraNameFixer.__init__`: no attribute. -/
theorem createWrong : (let S := InitRefIs W1; let f := fun (i : Fr × RefArgs × TS) => initRef W1 i.1 i.2.1 i.2.2; let g := fun (t : Fr → Fr → Fr) (i : Fr × RefArgs × TS) => ((f i).1.map (t i.1), (f i).2);
      ¬ OnlyP S (g fun old new => { old with arg := new.arg }) ∧ ¬ OnlyP S (g fun _ new => { new with isArg := new.isClass, isClass := new.isArg }) ∧ ¬ OnlyP S (fun i => match f i with | (.error _, s) => (.ok i.1, s) | r => r) ∧ ¬ OnlyP S (g fun old new => { new with cache := old.cache }) ∧ ¬ OnlyP S (g fun _ new => { new with sd := none })) ∧
    ¬ OnlyP (SubIs (σ := Unit) (α := Unit)) (fun i => (.ok (), i.2.2)) ∧ ¬ OnlyP FixerIs (fun _ => []) := by
  let old : Fr := { isRef := true, cache := some (cs "q"), owner := some 4, sd := some 1 }
  exact ⟨⟨notOnlyP (initRefE W1) (old, (sV "x", noV, none, .k (.bool true), .k (.bool false)), hR []) (by decide +kernel), notOnlyP (initRefE W1) (old, (sV "x", noV, none, .k (.bool true), .k (.bool false)), hR []) (by decide +kernel), notOnlyP (initRefE W1) (old, (iV 5, noV, none, noV, noV), hR []) (by decide +kernel),
      notOnlyP (initRefE W1) (old, (sV "x", noV, none, noV, noV), hR []) (by decide +kernel), notOnlyP (initRefE W1) (old, (sV "x", noV, none, noV, noV), hR []) (by decide +kernel)⟩,
    notOnlyP subE ([], [], ()) (by decide +kernel), notOnlyP fixerE [] (by decide +kernel)⟩
theorem argE : OnlyP (fun i : Nat × TS => ArgIs W1 i.1 i.2) (fun i => argOf W1 i.1 i.2) := fun i r => argC W1 i.1 i.2 r
theorem resolvedE : OnlyP (fun i : Nat × TS => ResolvedIs W1 i.1 i.2) (fun i => resolvedStr W1 i.1 i.2) := fun i r => resolvedC W1 i.1 i.2 r
theorem codeE : OnlyP (fun i : Nat × TS => CodeIs W1 i.1 i.2) (fun i => codeOf W1 i.1 i.2) := fun i r => codeC W1 i.1 i.2 r
/-- The same outcome with the heap that was there before. -/
def stay {α : Type} (i : Nat × TS) (r : R α × TS) : R α × TS := (r.1, i.2.1, r.2.2)
/-- Wrong for `__forward_arg__`: the text of the tree is not stored; the tree is unparsed although there is a text; no exception for an object without both. For `__resolved_str__`: nothing is stored; the extra names are not used; the stored text is not used; the result is also the new `__arg__`. For `__forward_code__`: a star in front is not rewritten; a SyntaxError passes as it is; a ValueError becomes a SyntaxError; the code is not stored; the stored code is not used. For `visit_Name`: the node stays; the repr in the place of the `type_repr`; every name is replaced. -/
theorem slotWrong : (let S := fun i : Nat × TS => ArgIs W1 i.1 i.2; let f := fun (i : Nat × TS) => argOf W1 i.1 i.2; ¬ OnlyP S (fun i => stay i (f i)) ∧ ¬ OnlyP S (fun i => argOf W1 i.1 (withFr i.2 i.1 fun f => if f.node = .none then f else { f with arg := none })) ∧ ¬ OnlyP S (fun i => match f i with | (.error _, s) => (.ok [], s) | r => r)) ∧
    (let S := fun i : Nat × TS => ResolvedIs W1 i.1 i.2; let f := fun (i : Nat × TS) => resolvedStr W1 i.1 i.2; ¬ OnlyP S (fun i => stay i (f i)) ∧ ¬ OnlyP S (fun i => argOf W1 i.1 i.2) ∧ ¬ OnlyP S (fun i => f (i.1, withFr i.2 i.1 fun f => { f with cache := none })) ∧ ¬ OnlyP S (fun i => ((f i).1, withFr (f i).2 i.1 fun f => { f with arg := f.cache }))) ∧
    (let S := fun i : Nat × TS => CodeIs W1 i.1 i.2; let f := fun (i : Nat × TS) => codeOf W1 i.1 i.2; ¬ OnlyP S (fun i => W1.compile ((i.2.1.fr i.1).arg.getD []) i.2) ∧ ¬ OnlyP S (fun i => match f i with | (.error _, s) => (.error ("SyntaxError", []), s) | r => r) ∧
      ¬ OnlyP S (fun i => match f i with | (.error _, s) => (.error ("SyntaxError", cs "Forward reference must be an expression -- got 'x'"), s) | r => r) ∧ ¬ OnlyP S (fun i => stay i (f i)) ∧ ¬ OnlyP S (fun i => f (i.1, withFr i.2 i.1 fun f => { f with code := none }))) ∧
    (let S := VNameIs W1; let f := fun (i : Names × PStr × A × TS) => visitName W1 i.1 i.2.1 i.2.2.1 i.2.2.2; ¬ OnlyP S (fun i => (.ok i.2.2.1, i.2.2.2)) ∧ ¬ OnlyP S (fun i => match i.1.lookup i.2.1 with | some v => (W1.repr v >>= fun t => pure (aName t) : M TS A) i.2.2.2 | none => f i) ∧ ¬ OnlyP S (fun i => (.ok (aName (cs "m.C")), i.2.2.2))) := by
  let bare : Fr := { isRef := true }
  exact ⟨⟨notOnlyP argE (0, hR [{ bare with node := .ast (aName (cs "x")) }]) (by decide +kernel), notOnlyP argE (0, hR [{ rf "y" with node := .ast (aName (cs "x")) }]) (by decide +kernel), notOnlyP argE (0, hR [bare]) (by decide +kernel)⟩,
    ⟨notOnlyP resolvedE (0, hR [rf "x"]) (by decide +kernel), notOnlyP resolvedE (0, hR [{ rf "x" with extra := some [(cs "x", .obj 1)] }]) (by decide +kernel), notOnlyP resolvedE (0, hR [{ rf "x" with cache := some (cs "y") }]) (by decide +kernel), notOnlyP resolvedE (0, hR [{ rf "x" with extra := some [(cs "x", .obj 1)] }]) (by decide +kernel)⟩,
    ⟨notOnlyP codeE (0, hR [rf "*a"] [stepR "compile" [sV "(*a,)[0]"] (.ok (iV 1))]) (by decide +kernel), notOnlyP codeE (0, hR [rf "x"] [stepR "compile" [sV "x"] (.error ("SyntaxError", []))]) (by decide +kernel), notOnlyP codeE (0, hR [rf "x"] [stepR "compile" [sV "x"] (.error ("ValueError", []))]) (by decide +kernel),
      notOnlyP codeE (0, hR [rf "x"] [stepR "compile" [sV "x"] (.ok (iV 1))]) (by decide +kernel), notOnlyP codeE (0, hR [{ rf "x" with code := some 1 }]) (by decide +kernel)⟩,
    notOnlyP (vnameE W1) ([(cs "x", .obj 1)], cs "x", aName (cs "x"), hR []) (by decide +kernel), notOnlyP (vnameE W1) ([(cs "x", .obj 1)], cs "x", aName (cs "x"), hR []) (by decide +kernel), notOnlyP (vnameE W1) ([], cs "x", aName (cs "x"), hR []) (by decide +kernel)⟩

/-! ### `evaluate` -/

abbrev EI := Nat × EvalArgs × TS
def vF (i : EI) : R V × TS := evaluateRef W1 i.1 i.2.1 i.2.2
/-- `evaluate` as if the slots were others; the slots stay. -/
def onSlots (g : Fr → Fr) (i : EI) : R V × TS := let r := vF (i.1, i.2.1, withFr i.2.2 i.1 g); (r.1, i.2.2.1, r.2.2)
def aG : EvalArgs := (none, none, none, none, iV 1)
def exprTape : List Step := [stepR "evald" [iV 1, iV 0, boolV false, .dict []] (.error ("NameError", [])), stepR "after" [] (.ok (.dict [])), stepR "evalf" [iV 1, iV 0, iV 0] (.ok (iV 8))]
/-- Wrong for `evaluate`: STRING is `__forward_arg__`; the contents of the cell are not used; a format that is not known is VALUE; FORWARDREF raises NameError; `__owner__` is not used; `__forward_module__` is not used; the locals of the caller are not used; the extra names are not used; the type parameters of the owner are not used; the globals of the caller are not used; for an expression FORWARDREF does not evaluate a second time; the owner that is given is not used. -/
theorem evalWrong : (let S := EvaluateRefIs W1; ¬ OnlyP S (fun i => if fmtIs i.2.1.2.2.2.2 4 then (argOf W1 i.1 >>= fun t => pure (.k (.str t)) : M TS V) i.2.2 else vF i) ∧ ¬ OnlyP S (onSlots fun f => { f with cell := .none }) ∧ ¬ OnlyP S (fun i => if i.2.1.2.2.2.2 = iV 9 then vF (i.1, { i.2.1 with snd := (i.2.1.2.1, i.2.1.2.2.1, i.2.1.2.2.2.1, iV 1) }, i.2.2) else vF i) ∧
    ¬ OnlyP S (fun i => if fmtIs i.2.1.2.2.2.2 3 then vF (i.1, (i.2.1.1, i.2.1.2.1, i.2.1.2.2.1, i.2.1.2.2.2.1, iV 1), i.2.2) else vF i) ∧ ¬ OnlyP S (onSlots fun f => { f with owner := none }) ∧ ¬ OnlyP S (onSlots fun f => { f with module := noV }) ∧ ¬ OnlyP S (fun i => vF (i.1, (i.2.1.1, none, i.2.1.2.2), i.2.2)) ∧
    ¬ OnlyP S (onSlots fun f => { f with extra := none }) ∧ ¬ OnlyP S (fun i => vF (i.1, (i.2.1.1, i.2.1.2.1, some (i.2.1.2.2.1.getD []), i.2.1.2.2.2), i.2.2)) ∧ ¬ OnlyP S (fun i => vF (i.1, (none, i.2.1.2), i.2.2)) ∧ ¬ OnlyP S (fun i => match evaluateRef W1 i.1 (i.2.1.1, i.2.1.2.1, i.2.1.2.2.1, i.2.1.2.2.2.1, iV 1) i.2.2 with | (.error _, s) => (.ok (.st i.1), s) | r => r) ∧
    ¬ OnlyP S (fun i => vF (i.1, (i.2.1.1, i.2.1.2.1, i.2.1.2.2.1, none, i.2.1.2.2.2.2), i.2.2))) := by
  have e := evaluateRefE W1
  exact ⟨notOnlyP e (0, (none, none, none, none, iV 4), hR [{ rf "x" with cache := some (cs "y") }]) (by decide +kernel), notOnlyP e (0, aG, hR [{ rf "x" with cell := .cell 0 }]) (by decide +kernel), notOnlyP e (0, (none, none, none, none, iV 9), hR [rf "x"]) (by decide +kernel),
    notOnlyP e (0, (none, none, none, none, iV 3), hR [rf "z"]) (by decide +kernel), notOnlyP e (0, aG, hR [{ rf "x" with owner := some 4 }]) (by decide +kernel), notOnlyP e (0, aG, hR [{ rf "x" with module := sV "m1", globals := some 0 }]) (by decide +kernel), notOnlyP e (0, (some 0, some [(cs "x", iV 1)], none, none, iV 1), hR [rf "x"]) (by decide +kernel),
    notOnlyP e (0, (some 0, some [(cs "x", iV 1)], none, none, iV 1), hR [{ rf "x" with extra := some [(cs "x", iV 8)] }]) (by decide +kernel), notOnlyP e (0, (some 0, none, none, some 1, iV 1), hR [rf "T"]) (by decide +kernel), notOnlyP e (0, (some 0, none, none, none, iV 1), hR [rf "x"]) (by decide +kernel),
    notOnlyP e (0, (some 0, none, none, none, iV 3), hR [{ rf "x.y" with code := some 1 }] exprTape) (by decide +kernel), notOnlyP e (0, (none, none, none, some 4, iV 1), hR [rf "x"]) (by decide +kernel)⟩
def oldTape (g : V) (t : V) : List Step := [stepR "deprecated" [sV "ForwardRef._evaluate", .k (.str deprecatedText), .tup [iV 3, iV 16]] (.ok noV), stepR "evalfwd" [.st 0, iV 1, iV 2, t, g] (.ok (iV 7))]
def oF (i : Nat × V × V × Option V × V × TS) : R V × TS := evaluateOld W1 i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2
def warnS (r : R V) : Step := stepR "warn" [sV "typing.ForwardRef._evaluate"] r
/-- Wrong for `_evaluate`: no warning for no `type_params`; an exception of a warning is ignored; None for no `type_params`; the guard is not passed on; globals and locals are exchanged. -/
theorem oldWrong : (let S := OldIs W1; ¬ OnlyP S (fun i => oF (i.1, i.2.1, i.2.2.1, some (i.2.2.2.1.getD (.tup [])), i.2.2.2.2)) ∧ ¬ OnlyP S (fun i => match oF i with | (.error _, s) => (.ok noV, s) | r => r) ∧ ¬ OnlyP S (fun i => oF (i.1, i.2.1, i.2.2.1, some (i.2.2.2.1.getD noV), i.2.2.2.2)) ∧ ¬ OnlyP S (fun i => oF (i.1, i.2.1, i.2.2.1, i.2.2.2.1, noV, i.2.2.2.2.2)) ∧
    ¬ OnlyP S (fun i => oF (i.1, i.2.2.1, i.2.1, i.2.2.2))) :=
  ⟨notOnlyP (oldE W1) (0, iV 1, iV 2, none, iV 5, hR [] (warnS (.ok noV) :: oldTape (iV 5) (.tup []))) (by decide +kernel), notOnlyP (oldE W1) (0, iV 1, iV 2, none, iV 5, hR [] [warnS (.error ("ValueError", []))]) (by decide +kernel), notOnlyP (oldE W1) (0, iV 1, iV 2, none, iV 5, hR [] (warnS (.ok noV) :: oldTape (iV 5) (.tup []))) (by decide +kernel),
    notOnlyP (oldE W1) (0, iV 1, iV 2, some (iV 4), iV 5, hR [] (oldTape (iV 5) (iV 4))) (by decide +kernel), notOnlyP (oldE W1) (0, iV 1, iV 2, some (iV 4), iV 5, hR [] (oldTape (iV 5) (iV 4))) (by decide +kernel)⟩

/-! ### Comparison, hash, `|` and repr -/

theorem boolLaw1 : BoolLaw W1 := fun b => by cases b <;> rfl
def qF (i : Nat × V × TS) : R (Option V) × TS := eqRef W1 i.1 i.2.1 i.2.2
/-- `__eq__` as if a slot were the same in all objects; the slots stay. -/
def blind (g : Fr → Fr) (i : Nat × V × TS) : R (Option V) × TS := let r := qF (i.1, i.2.1, { i.2.2.1 with frs := i.2.2.1.frs.map g }, i.2.2.2); (r.1, i.2.2.1, r.2.2)
def pair (f g : Fr) : Nat × V × TS := (0, .st 1, hR [f, g])
/-- Wrong for `__eq__`: False for another object; the module does not count; the globals, the class flag, the cell, the owner, the extra names do not count; `is_argument` counts; the order of the extra names counts; the result is always a bool. -/
theorem eqWrong : (let S := EqIs W1; ¬ OnlyP S (fun i => match qF i with | (.ok none, s) => (.ok (some (boolV false)), s) | r => r) ∧ ¬ OnlyP S (blind fun f => { f with module := noV }) ∧ ¬ OnlyP S (blind fun f => { f with globals := none }) ∧ ¬ OnlyP S (blind fun f => { f with isClass := noV }) ∧ ¬ OnlyP S (blind fun f => { f with cell := .none }) ∧ ¬ OnlyP S (blind fun f => { f with owner := none }) ∧ ¬ OnlyP S (blind fun f => { f with extra := none }) ∧
    ¬ OnlyP S (fun i => if (i.2.2.1.fr 0).isArg ≠ (i.2.2.1.fr 1).isArg then (.ok (some (boolV false)), i.2.2) else qF i) ∧ ¬ OnlyP S (fun i => if (i.2.2.1.fr 0).extra ≠ (i.2.2.1.fr 1).extra then (.ok (some (boolV false)), i.2.2) else qF i)) ∧
    ¬ OnlyP (EqIs ({ W1 with eq := fun _ _ => pure (iV 0) } : RefWorld (List Step))) (fun i => (.ok (some (boolV false)), i.2.2)) := by
  have e := eqRefE W1 boolLaw1; have e2 := eqRefE ({ W1 with eq := fun _ _ => pure (iV 0) } : RefWorld (List Step)) fun b => by cases b <;> rfl
  exact ⟨⟨notOnlyP e (0, iV 1, hR [rf "x"]) (by decide +kernel), notOnlyP e (pair (rf "x") { rf "x" with module := sV "m1" }) (by decide +kernel), notOnlyP e (pair (rf "x") { rf "x" with globals := some 1 }) (by decide +kernel), notOnlyP e (pair (rf "x") { rf "x" with isClass := boolV true }) (by decide +kernel), notOnlyP e (pair (rf "x") { rf "x" with cell := .cell 0 }) (by decide +kernel),
    notOnlyP e (pair (rf "x") { rf "x" with owner := some 4 }) (by decide +kernel), notOnlyP e (pair (rf "x") { rf "x" with extra := some [(cs "a", iV 1)] }) (by decide +kernel), notOnlyP e (pair (rf "x") { rf "x" with isArg := boolV true }) (by decide +kernel),
    notOnlyP e (pair { rf "x" with extra := some [(cs "a", iV 1), (cs "b", iV 2)] } { rf "x" with extra := some [(cs "b", iV 2), (cs "a", iV 1)] }) (by decide +kernel)⟩, notOnlyP e2 (pair (rf "x") (rf "x")) (by decide +kernel)⟩
/-- An object whose bool is a ValueError, as an array has it, is what `==` gives for two different objects. -/
def Warr : RefWorld (List Step) := { W1 with eq := fun a b => pure (if a = b then boolV true else iV 7), boolOf := fun v => match v with | .k (.bool b) => pure b | _ => throw ("ValueError", cs "ambiguous") }
theorem boolLawArr : BoolLaw Warr := fun b => rfl
/-- `__eq__` with another bool of what `==` gives. -/
def eqBool (b : V → M TS Bool) (i : Nat × V × TS) : R (Option V) × TS := eqRef { Warr with boolOf := b } i.1 i.2.1 i.2.2
/-- An exception of bool is an answer. -/
def orB (d : Bool) (v : V) : M TS Bool := fun s => match Warr.boolOf v s with | (.error _, s) => (.ok d, s) | r => r
def exOf (a : V) (f : Fr) : Fr := { f with extra := some [(cs "a", a)] }
/-- Wrong for `__eq__`: an exception of the bool of what `==` gives is taken as false, or as true; in the chain, and for the value of an extra name. -/
theorem eqBoolWrong : ¬ OnlyP (EqIs Warr) (eqBool (orB false)) ∧ ¬ OnlyP (EqIs Warr) (eqBool (orB true)) ∧ ¬ OnlyP (EqIs Warr) (fun i => match eqRef Warr i.1 i.2.1 i.2.2 with | (.error e, s) => if ((i.2.2.1.fr i.1).extra ≠ none) then (.ok (some (boolV false)), s) else (.error e, s) | r => r) := by
  have e := eqRefE Warr boolLawArr
  exact ⟨notOnlyP e (pair (rf "x") { rf "x" with module := sV "m1" }) (by decide +kernel), notOnlyP e (pair (rf "x") { rf "x" with module := sV "m1" }) (by decide +kernel), notOnlyP e (pair (exOf (iV 1) (rf "x")) (exOf (iV 2) (rf "x"))) (by decide +kernel)⟩
def keyS (m : V) (c : V) (e : V) : Step := stepR "hash" [sV "x", m, noV, boolV false, c, noV, e] (.ok (iV 42))
def two : Fr := { rf "x" with module := sV "m1", cell := .dict [(cs "b", 1), (cs "a", 0)], extra := some [(cs "b", iV 2), (cs "a", iV 1)] }
def twoS : Step := keyS (sV "m1") (.tup [.tup [sV "a", iV 0], .tup [sV "b", iV 1]]) (.tup [.tup [sV "a", iV 1], .tup [sV "b", iV 2]])
def hF (i : Nat × TS) : R Int × TS := hashRef W1 i.1 i.2
/-- `__hash__` as if the slots were others; the slots stay. -/
def hashOn (g : Fr → Fr) (i : Nat × TS) : R Int × TS := let r := hF (i.1, withFr i.2 i.1 g); (r.1, i.2.1, r.2.2)
/-- Wrong for `__hash__`: the module does not count; the cells do not count; the extra names do not count; the text of the tree is not stored; one hash for all. For `|`: the two are exchanged; NotImplemented for None. For the repr: no module; the flag is always written; no owner; `__forward_arg__` in the place of the resolved text; the owner comes before the module. -/
theorem restWrong : (let S := HashRefIs W1; ¬ OnlyP S (hashOn fun f => { f with module := noV }) ∧ ¬ OnlyP S (hashOn fun f => { f with cell := .none }) ∧ ¬ OnlyP S (hashOn fun f => { f with extra := none }) ∧ ¬ OnlyP S (fun i => stay i (hF i)) ∧ ¬ OnlyP S (fun i => (.ok 0, i.2))) ∧
    (¬ OnlyP (OrIs W1 true) (fun i => rorRef W1 i.1 i.2.1 i.2.2) ∧ ¬ OnlyP (OrIs W1 true) (fun i => orRef W1 i.1 i.2.1 (i.2.2.1, [])) ∧ ¬ OnlyP (OrIs W1 true) (fun i => (.ok i.2.1, i.2.2))) ∧ (¬ OnlyP (OrIs W1 false) (fun i => orRef W1 i.1 i.2.1 i.2.2) ∧ ¬ OnlyP (OrIs W1 false) (fun i => rorRef W1 i.1 i.2.1 (i.2.2.1, [])) ∧ ¬ OnlyP (OrIs W1 false) (fun i => (.ok i.2.1, i.2.2))) ∧
    (let S := ReprRefIs W1; let f := fun (i : Nat × TS) => reprRef W1 i.1 i.2; let g := fun (t : Fr → Fr) (i : Nat × TS) => ((f (i.1, withFr i.2 i.1 t)).1, (f i).2); ¬ OnlyP S (g fun f => { f with module := noV }) ∧ ¬ OnlyP S (g fun f => { f with isClass := boolV true }) ∧ ¬ OnlyP S (g fun f => { f with owner := none }) ∧ ¬ OnlyP S (g fun f => { f with cache := none }) ∧
      ¬ OnlyP S (fun i => if (f i).1 = .ok (cs "ForwardRef('x', module='m1', owner=f4)") then (.ok (cs "ForwardRef('x', owner=f4, module='m1')"), (f i).2) else f i)) := by
  have e := hashRefE W1; have r := reprRefE W1; have o := orE W1
  exact ⟨⟨notOnlyP e (0, hR [two] [twoS]) (by decide +kernel), notOnlyP e (0, hR [two] [twoS]) (by decide +kernel), notOnlyP e (0, hR [two] [twoS]) (by decide +kernel), notOnlyP e (0, hR [{ isRef := true, node := .ast (aName (cs "x")) }] [keyS noV noV noV]) (by decide +kernel), notOnlyP e (0, hR [two] [twoS]) (by decide +kernel)⟩,
    ⟨notOnlyP o.1 (0, iV 1, hR [] [stepR "union" [.st 0, iV 1] (.ok (iV 9))]) (by decide +kernel), notOnlyP o.1 (0, iV 1, hR [] [stepR "union" [.st 0, iV 1] (.ok (iV 9))]) (by decide +kernel), notOnlyP o.1 (0, iV 1, hR [] [stepR "union" [.st 0, iV 1] (.ok (iV 9))]) (by decide +kernel)⟩,
    ⟨notOnlyP o.2 (0, iV 1, hR [] [stepR "union" [iV 1, .st 0] (.ok (iV 9))]) (by decide +kernel), notOnlyP o.2 (0, iV 1, hR [] [stepR "union" [iV 1, .st 0] (.ok (iV 9))]) (by decide +kernel), notOnlyP o.2 (0, iV 1, hR [] [stepR "union" [iV 1, .st 0] (.ok (iV 9))]) (by decide +kernel)⟩,
    notOnlyP r (0, hR [{ rf "x" with module := sV "m1" }]) (by decide +kernel), notOnlyP r (0, hR [rf "x"]) (by decide +kernel), notOnlyP r (0, hR [{ rf "x" with owner := some 4 }]) (by decide +kernel), notOnlyP r (0, hR [{ rf "x" with cache := some (cs "y") }]) (by decide +kernel), notOnlyP r (0, hR [{ rf "x" with module := sV "m1", owner := some 4 }]) (by decide +kernel)⟩

/-! ### The rows -/

def CreateRow : Prop := ((∀ (τ : Type) (W : RefWorld τ), OnlyP (InitRefIs W) (fun i => initRef W i.1 i.2.1 i.2.2)) ∧ (∀ σ α : Type, OnlyP (SubIs (σ := σ) (α := α)) (fun i => initSubclass i.1 i.2.1 i.2.2)) ∧ OnlyP FixerIs initFixer) ∧ (type_of% createWrong)
theorem createRow_proven : CreateRow := ⟨⟨fun _ W => initRefE W, fun _ _ => subE, fixerE⟩, createWrong⟩
def SlotRow : Prop := (∀ (τ : Type) (W : RefWorld τ), OnlyP (fun i : Nat × (St × τ) => ArgIs W i.1 i.2) (fun i => argOf W i.1 i.2) ∧ OnlyP (fun i : Nat × (St × τ) => ResolvedIs W i.1 i.2) (fun i => resolvedStr W i.1 i.2) ∧ OnlyP (fun i : Nat × (St × τ) => CodeIs W i.1 i.2) (fun i => codeOf W i.1 i.2) ∧
  OnlyP (VNameIs W) (fun i => visitName W i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ OnlyP (VisitLaw W) (visit W)) ∧ (type_of% slotWrong)
theorem slotRow_proven : SlotRow := ⟨fun _ W => ⟨fun i => argC W i.1 i.2, fun i => resolvedC W i.1 i.2, fun i => codeC W i.1 i.2, vnameE W, visitLaw_iff W⟩, slotWrong⟩
def EvalRow : Prop := (∀ (τ : Type) (W : RefWorld τ), OnlyP (EvaluateRefIs W) (fun i => evaluateRef W i.1 i.2.1 i.2.2) ∧ OnlyP (OldIs W) (fun i => evaluateOld W i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2)) ∧ (∀ l new n, (addNew l new).lookup n = (l.lookup n).or (new.lookup n)) ∧ (type_of% evalWrong) ∧ (type_of% oldWrong)
theorem evalRow_proven : EvalRow := ⟨fun _ W => ⟨evaluateRefE W, oldE W⟩, fun l new n => addNew_lookup new l n, evalWrong, oldWrong⟩
def EqRow : Prop := (∀ (τ : Type) (W : RefWorld τ), (BoolLaw W → OnlyP (EqIs W) (fun i => eqRef W i.1 i.2.1 i.2.2)) ∧ OnlyP (HashRefIs W) (fun i => hashRef W i.1 i.2) ∧ OnlyP (OrIs W true) (fun i => orRef W i.1 i.2.1 i.2.2) ∧ OnlyP (OrIs W false) (fun i => rorRef W i.1 i.2.1 i.2.2) ∧ OnlyP (ReprRefIs W) (fun i => reprRef W i.1 i.2)) ∧ SortLaw ∧ (type_of% eqWrong) ∧ (type_of% eqBoolWrong) ∧ (type_of% restWrong)
theorem eqRow_proven : EqRow := ⟨fun _ W => ⟨eqRefE W, hashRefE W, (orE W).1, (orE W).2, reprRefE W⟩, sortLaw, eqWrong, eqBoolWrong, restWrong⟩
end PyLean.CoreLibs.AnnotLib
