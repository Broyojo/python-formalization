import PyLean.TextLibs.Ut.RunWrong
import PyLean.TextLibs.Ut.Warns

/-! The laws of Ut/Raises.lean and Ut/Warns.lean, and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def rsNs : List String := ["self.test_case", "self.expected", "self.expected_regex", "self.obj_name", "self.msg", "self.exception", "self.warnings_manager", "self.warnings", "self.warning", "self.filename", "self.lineno"]

/-! ### _is_subtype -/
def IsSubtypeL (p : V × V → M V) : Prop := Obeys (fun a w s x => IsSubtypeAt a.1 w a.2 s x) p
theorem isSubtype_law : IsSubtypeL fun a => isSubtype a.1 a.2 := obeys fun _ _ _ _ => isSubtype_iff
theorem isSubtype_wrong {p} (v w) (d : look rsNs (p (.obj 1, v) w ab) ≠ look rsNs (isSubtype (.obj 1) v w ab)) : ¬IsSubtypeL p := not_obeys (f := fun a : V × V => isSubtype a.1 a.2) (fun _ _ _ _ => isSubtype_iff) rsNs (_, v) w ab d
/-- One member is enough. -/
theorem isSubtype_wrong1 : ¬IsSubtypeL (fun a => match a.2 with | .cons x l => do if (← truthM (← isSubtype a.1 x)) = true then return .bool true else isSubtype a.1 l | v => isSubtype a.1 v) := isSubtype_wrong (V.list [.obj 2, .obj 3]) (tell [yes, yes, no]) (by decide +kernel)
/-- A tuple inside a tuple is refused. -/
theorem isSubtype_wrong2 : ¬IsSubtypeL (fun a => match a.2 with | .cons (.cons _ _) _ => return .bool false | v => isSubtype a.1 v) := isSubtype_wrong (V.list [V.list [.obj 2]]) (tell [yes, yes]) (by decide +kernel)
/-- What is no class is given to issubclass. -/
theorem isSubtype_wrong3 : ¬IsSubtypeL (fun a => match a.2 with | .cons x l => isSubtype a.1 (.cons x l) | .nil => return .bool true | v => call "issubclass" [v, a.1]) := isSubtype_wrong (.int 5) (tell [no]) (by decide +kernel)
/-- The empty tuple is refused. -/
theorem isSubtype_wrong4 : ¬IsSubtypeL (fun a => if a.2 = .nil then return .bool false else isSubtype a.1 a.2) := isSubtype_wrong .nil w0 (by decide +kernel)

/-! ### The making of a context, _raiseFailure, __enter__ -/
def CtxInitL (p : V → M V) : Prop := Obeys (fun t _ s y => y = (.ok .none, s.put [(cs "self.test_case", t)])) p
theorem ctxInit_law : CtxInitL ctxInit := fun _ _ _ => rfl
theorem ctxInit_wrong {p} (d : look rsNs (p (.obj 1) w0 ab) ≠ look rsNs (ctxInit (.obj 1) w0 ab)) : ¬CtxInitL p := not_obeys (f := ctxInit) (fun _ _ _ _ => Iff.rfl) rsNs _ w0 ab d
theorem ctxInit_wrong1 : ¬CtxInitL (fun _ => nothing0) := ctxInit_wrong (by decide +kernel)
theorem ctxInit_wrong2 : ¬CtxInitL (fun t => clAfter (ctxInit t) [("self.msg", .none)]) := ctxInit_wrong (by decide +kernel)
theorem ctxInit_wrong3 : ¬CtxInitL (fun t => do let _ ← ctxInit t; return me) := ctxInit_wrong (by decide +kernel)
def RaiseFailureL (p : T × V → M V) : Prop := Obeys (fun a => RaiseFailureAt a.1 a.2) p
theorem raiseFailure_law : RaiseFailureL fun a => raiseFailure a.1 a.2 := obeys fun _ _ _ _ => raiseFailure_iff
def rfS : S := have_ [("self.test_case", .obj 1), ("self.msg", .obj 2)]
def rfW : World := tell [o 3, .ok (st "long"), o 4, ax AS]
theorem raiseFailure_wrong {p} (d : look rsNs (p (C1, st "m") rfW rfS) ≠ look rsNs (raiseFailure C1 (st "m") rfW rfS)) : ¬RaiseFailureL p := not_obeys (f := fun a : T × V => raiseFailure a.1 a.2) (fun _ _ _ _ => raiseFailure_iff) rsNs (_, _) _ _ d
/-- The message of the user is not looked at. -/
theorem raiseFailure_wrong1 : ¬RaiseFailureL (fun a => do raiseV (← callV (← readP (← sf a.1 "test_case") "failureException") [a.2])) := raiseFailure_wrong (by decide +kernel)
/-- The two messages are turned round. -/
theorem raiseFailure_wrong2 : ¬RaiseFailureL (fun a => altered (fun c => match c.args with | [f, a, b] => { c with args := [f, b, a] } | _ => c) (raiseFailure a.1 a.2)) := raiseFailure_wrong (by decide +kernel)
/-- The exception is the answer. -/
theorem raiseFailure_wrong3 : ¬RaiseFailureL (fun a => tryX (raiseFailure a.1 a.2) ["AssertionError"] fun e => return excObj e) := raiseFailure_wrong (by decide +kernel)
def RaisesInitL (p : V × V × Option V → M V) : Prop := Obeys (fun a w s y => ∀ v, Arg a.2.2 .none v → RaisesInitAt a.1 a.2.1 v w s y) p
theorem raisesInitA_iff : ∀ (a : V × V × Option V) w s y, (∀ v, Arg a.2.2 .none v → RaisesInitAt a.1 a.2.1 v w s y) ↔ y = raisesInitA a.1 a.2.1 a.2.2 w s := fun a w s _ => given (f := fun v => raisesInit a.1 a.2.1 v w s) fun _ => raisesInit_iff
theorem raisesInit_law : RaisesInitL fun a => raisesInitA a.1 a.2.1 a.2.2 := obeys raisesInitA_iff
theorem raisesInit_wrong {p} (r w) (d : look rsNs (p (.obj 1, .obj 2, r) w ab) ≠ look rsNs (raisesInitA (.obj 1) (.obj 2) r w ab)) : ¬RaisesInitL p := not_obeys raisesInitA_iff rsNs (.obj 1, .obj 2, r) w ab d
/-- None is compiled too. -/
theorem raisesInit_wrong1 : ¬RaisesInitL (fun a => do let r ← call "re.compile" [dflt a.2.2 .none]; let _ ← raisesInitA a.1 a.2.1 none; set "self.expected_regex" r; return .none) := raisesInit_wrong none w0 (by decide +kernel)
/-- The pattern is kept as it was given. -/
theorem raisesInit_wrong2 : ¬RaisesInitL (fun a => clAfter (raisesInitA a.1 a.2.1 a.2.2) [("self.expected_regex", dflt a.2.2 .none)]) := raisesInit_wrong (some (st "a")) (tell [o 3]) (by decide +kernel)
theorem raisesInit_wrong3 : ¬RaisesInitL (fun a => raisesInitA a.2.1 a.1 a.2.2) := raisesInit_wrong none w0 (by decide +kernel)
theorem raisesInit_wrong4 : ¬RaisesInitL (fun a => quiet (raisesInitA a.1 a.2.1 a.2.2)) := raisesInit_wrong (some (st "(")) (tell [.error RT]) (by decide +kernel)
def EnterSelfL (p : M V) : Prop := GivesL (.meth (cs "self")) p
theorem enterSelf_law : EnterSelfL enterSelf := fun _ _ => rfl
theorem enterSelf_wrong1 : ¬EnterSelfL nothing0 := fun L => off rsNs (L w0 ab) (by decide +kernel)
theorem enterSelf_wrong2 : ¬EnterSelfL (sf C1 "a") := fun L => off rsNs (L w0 ab) (by decide +kernel)
theorem enterSelf_wrong3 : ¬EnterSelfL (do set "self.exception" .none; return me) := fun L => off rsNs (L w0 ab) (by decide +kernel)

/-! ### handle -/
def HandleL (p : T × T × List V × Names → M V) : Prop := Obeys (fun a => HandleCtxAt a.1 a.2.1 a.2.2.1 a.2.2.2) p
theorem handle_law : HandleL fun a => handle a.1 a.2.1 a.2.2.1 a.2.2.2 := obeys fun _ _ _ _ => handleCtx_iff
def hdS : S := have_ [("self.expected", .obj 1), ("self._base_type", cls "BaseException"), ("self._base_type_str", st "an exception type")]
theorem handle_wrong {p} (a k w) (d : look rsNs (p (C1, cs "assertRaises", a, k) w hdS) ≠ look rsNs (handle C1 (cs "assertRaises") a k w hdS)) : ¬HandleL p := not_obeys (f := fun a : T × T × List V × Names => handle a.1 a.2.1 a.2.2.1 a.2.2.2) (fun _ _ _ _ => handleCtx_iff) rsNs (_, _, a, k) w hdS d
/-- The type is checked only when there is something to call. -/
theorem handle_wrong1 : ¬HandleL (fun a => if a.2.2.1 = [] then do set "self.msg" (popMsg a.2.2.2).1; return me else handle a.1 a.2.1 a.2.2.1 a.2.2.2) := handle_wrong [] [] (tell [no]) (by decide +kernel)
/-- msg is taken for the message also when there is something to call. -/
theorem handle_wrong2 : ¬HandleL (fun a => if a.2.2.1 = [] then handle a.1 a.2.1 [] a.2.2.2 else do set "self.msg" (popMsg a.2.2.2).1; handle a.1 a.2.1 a.2.2.1 (popMsg a.2.2.2).2) := handle_wrong [.obj 2] [(cs "msg", st "m")] (tell [yes, yes]) (by decide +kernel)
/-- Other names are passed over. -/
theorem handle_wrong3 : ¬HandleL (fun a => if a.2.2.1 = [] then handle a.1 a.2.1 [] (a.2.2.2.filter fun x => x.1 = cs "msg") else handle a.1 a.2.1 a.2.2.1 a.2.2.2) := handle_wrong [] [(cs "k", .int 1)] (tell [yes, yes]) (by decide +kernel)
/-- The context is the answer also after the call. -/
theorem handle_wrong4 : ¬HandleL (fun a => do let _ ← handle a.1 a.2.1 a.2.2.1 a.2.2.2; return me) := handle_wrong [.obj 2] [] (tell [yes, yes]) (by decide +kernel)
/-- An exception that `__exit__` does not want is lost. -/
theorem handle_wrong5 : ¬HandleL (fun a => quiet (handle a.1 a.2.1 a.2.2.1 a.2.2.2) "RuntimeError") := handle_wrong [.obj 2] [] (tell [yes, yes, .ok (st "f"), ok, .error RT, no]) (by decide +kernel)
/-- The arguments go nowhere. -/
theorem handle_wrong6 : ¬HandleL (fun a => handle a.1 a.2.1 (a.2.2.1.take 1) a.2.2.2) := handle_wrong [.obj 2, .int 1] [] (tell [yes, yes, .ok (st "f")]) (by decide +kernel)
/-- An object without a name is an error. -/
theorem handle_wrong7 : ¬HandleL (fun a => match a.2.2.1 with | [] => handle a.1 a.2.1 [] a.2.2.2 | f :: l => do let _ ← isSubtype (cls "BaseException") (.obj 1); set "self.obj_name" (← readP f "__name__"); withSelf (callV f l a.2.2.2)) := handle_wrong [.obj 2] [] (tell [yes, yes, .error AE, .ok (st "o")]) (by decide +kernel)

/-! ### _AssertRaisesContext.__exit__ -/
def RaisesExitL (p : T × V × V × V → M V) : Prop := Obeys (fun a => RaisesExitAt a.1 a.2.1 a.2.2.1 a.2.2.2) p
theorem raisesExit_law : RaisesExitL fun a => raisesExit a.1 a.2.1 a.2.2.1 a.2.2.2 := obeys fun _ _ _ _ => raisesExit_iff
def rxS (rx : V := .none) (n : V := .none) : S := have_ [("self.expected", .obj 1), ("self.expected_regex", rx), ("self.obj_name", n), ("self.warnings_manager", .obj 9), ("self.warnings", V.list [.obj 20, .obj 21])]
theorem raisesExit_wrong {p} (a w s) (d : look rsNs (p (C1, a, .obj 3, .obj 4) w s) ≠ look rsNs (raisesExit C1 a (.obj 3) (.obj 4) w s)) : ¬RaisesExitL p := not_obeys (f := fun a : T × V × V × V => raisesExit a.1 a.2.1 a.2.2.1 a.2.2.2) (fun _ _ _ _ => raisesExit_iff) rsNs (_, _, _, _) w s d
/-- The frames are not cleared. -/
theorem raisesExit_wrong1 : ¬RaisesExitL (fun a => if a.2.1 = .none then raisesExit a.1 a.2.1 a.2.2.1 a.2.2.2 else raisesRest a.1 a.2.1 a.2.2.1) := raisesExit_wrong (.obj 2) (tell [ok, no]) (rxS) (by decide +kernel)
/-- An exception of another class is a failure. -/
theorem raisesExit_wrong2 : ¬RaisesExitL (fun a => do let r ← raisesExit a.1 a.2.1 a.2.2.1 a.2.2.2; if r = .bool false then raise AS else return r) := raisesExit_wrong (.obj 2) (tell [ok, no]) (rxS) (by decide +kernel)
/-- The exception is kept with its traceback. -/
theorem raisesExit_wrong3 : ¬RaisesExitL (fun a => clAfter (raisesExit a.1 a.2.1 a.2.2.1 a.2.2.2) [("self.exception", a.2.2.1)]) := raisesExit_wrong (.obj 2) (tell [ok, yes, o 5, o 6]) (rxS) (by decide +kernel)
/-- The regex is not looked at. -/
theorem raisesExit_wrong4 : ¬RaisesExitL (fun a => do set "self.expected_regex" .none; raisesExit a.1 a.2.1 a.2.2.1 a.2.2.2) := raisesExit_wrong (.obj 2) (tell [ok, yes, o 5, o 6, o 7, .ok (st "t"), ok]) (rxS (.obj 8)) (by decide +kernel)
/-- What was called is not told. -/
theorem raisesExit_wrong5 : ¬RaisesExitL (fun a => do set "self.obj_name" .none; raisesExit a.1 a.2.1 a.2.2.1 a.2.2.2) := raisesExit_wrong .none (tell [.ok (st "E"), .error AS]) (rxS .none (st "f")) (by decide +kernel)
/-- No exception is well. -/
theorem raisesExit_wrong6 : ¬RaisesExitL (fun a => if a.2.1 = .none then return .none else raisesExit a.1 a.2.1 a.2.2.1 a.2.2.2) := raisesExit_wrong .none (tell [.ok (st "E"), .error AS]) (rxS) (by decide +kernel)

/-! ### _AssertWarnsContext, _AssertNotWarnsContext -/
def WarnsEnterL (p : T → M V) : Prop := Obeys WarnsEnterAt p
theorem warnsEnter_law : WarnsEnterL warnsEnter := obeys fun _ _ _ _ => warnsEnter_iff
theorem warnsEnter_wrong {p} (w) (d : look rsNs (p C1 w ab) ≠ look rsNs (warnsEnter C1 w ab)) : ¬WarnsEnterL p := not_obeys (At := WarnsEnterAt) (fun _ _ _ _ => warnsEnter_iff) rsNs C1 w ab d
def mods : A := .ok (V.list [.obj 20, .none, .obj 21])
/-- The registries are left as they are. -/
theorem warnsEnter_wrong1 : ¬WarnsEnterL (fun c => altered (renamed "setattr" fun c => { c with args := c.args.take 1 }) (warnsEnter c)) := warnsEnter_wrong (tell [mods, .ok (st "r"), ok, ok, o 5, o 6, o 7]) (by decide +kernel)
theorem warnsEnter_wrong2 : ¬WarnsEnterL (fun c => altered (renamed "warnings.catch_warnings" fun c => { c with kw := [] }) (warnsEnter c)) := warnsEnter_wrong (tell [mods, ok, ok, o 5, o 6, o 7]) (by decide +kernel)
theorem warnsEnter_wrong3 : ¬WarnsEnterL (fun c => altered (renamed "warnings.simplefilter" fun c => { c with args := [st "default"] }) (warnsEnter c)) := warnsEnter_wrong (tell [mods, ok, ok, o 5, o 6, o 7]) (by decide +kernel)
/-- The list of the warnings is the answer. -/
theorem warnsEnter_wrong4 : ¬WarnsEnterL (fun c => do let _ ← warnsEnter c; sf c "warnings") := warnsEnter_wrong (tell [mods, ok, ok, o 5, o 6, o 7]) (by decide +kernel)
def ExitL (At : T → V → V → V → World → S → R V → Prop) (p : T × V × V × V → M V) : Prop := Obeys (fun a => At a.1 a.2.1 a.2.2.1 a.2.2.2) p
theorem warnsExit_law : ExitL WarnsExitAt fun a => warnsExit a.1 a.2.1 a.2.2.1 a.2.2.2 := obeys fun _ _ _ _ => warnsExit_iff
theorem notWarnsExit_law : ExitL NotWarnsExitAt fun a => notWarnsExit a.1 a.2.1 a.2.2.1 a.2.2.2 := obeys fun _ _ _ _ => notWarnsExit_iff
theorem warnsExit_wrong {p} (a w s) (d : look rsNs (p (C1, a, .none, .none) w s) ≠ look rsNs (warnsExit C1 a .none .none w s)) : ¬ExitL WarnsExitAt p := not_obeys (f := fun a : T × V × V × V => warnsExit a.1 a.2.1 a.2.2.1 a.2.2.2) (fun _ _ _ _ => warnsExit_iff) rsNs (_, _, _, _) w s d
theorem notWarnsExit_wrong {p} (a w s) (d : look rsNs (p (C1, a, .none, .none) w s) ≠ look rsNs (notWarnsExit C1 a .none .none w s)) : ¬ExitL NotWarnsExitAt p := not_obeys (f := fun a : T × V × V × V => notWarnsExit a.1 a.2.1 a.2.2.1 a.2.2.2) (fun _ _ _ _ => notWarnsExit_iff) rsNs (_, _, _, _) w s d
/-- Two warnings of the class: exit, its answer, the name, then for each: message, is it one, and for the first its place -/
def twoW : World := tell [o 10, ok, .ok (st "W"), o 11, yes, .ok (st "f"), .ok (.int 1), o 12, yes, .ok (st "g"), .ok (.int 2)]
/-- The last one that matches is kept. -/
theorem warnsExit_wrong1 : ¬ExitL WarnsExitAt (fun a => clAfter (warnsExit a.1 a.2.1 a.2.2.1 a.2.2.2) [("self.warning", .obj 12)]) := warnsExit_wrong .none twoW (rxS) (by decide +kernel)
/-- The others are not given again. -/
theorem warnsExit_wrong2 : ¬ExitL WarnsExitAt (fun a => do
    let _ ← managerExit a.1 a.2.1 a.2.2.1 a.2.2.2
    if a.2.1 ≠ .none then return .none else do
      let name ← expectedName a.1
      let (first, matched, _) ← scan a.1 (← listU (← sf a.1 "warnings")) .none false []
      if matched = true then return .none else notWarned a.1 name first) := warnsExit_wrong .none (tell [o 10, ok, .ok (st "W"), o 11, no, o 12, no]) (rxS) (by decide +kernel)
/-- An exception of the block is looked over for a missing warning. -/
theorem warnsExit_wrong3 : ¬ExitL WarnsExitAt (fun a => warnsExit a.1 .none a.2.2.1 a.2.2.2) := warnsExit_wrong (.obj 2) twoW (rxS) (by decide +kernel)
/-- A warning with another text is told as no warning. -/
theorem warnsExit_wrong4 : ¬ExitL WarnsExitAt (fun a => altered (renamed "self._raiseFailure" fun c => { c with args := [st "W not triggered"] }) (warnsExit a.1 a.2.1 a.2.2.1 a.2.2.2)) :=
  warnsExit_wrong .none (byR [("self._raiseFailure", .error AS), ("isinstance", yes), ("str", .ok (st "t"))] [("__exit__", o 10), ("__name__", .ok (st "W")), ("message", o 11), ("search", o 13), ("pattern", .ok (st "p")), ("module", ok), ("category", ok), ("filename", ok), ("lineno", ok), ("source", ok)]) (rxS (.obj 8)) (by decide +kernel)
/-- The warnings filter is not put back. -/
theorem warnsExit_wrong5 : ¬ExitL WarnsExitAt (fun a => if a.2.1 ≠ .none then return .none else warnsExit a.1 a.2.1 a.2.2.1 a.2.2.2) := warnsExit_wrong (.obj 2) (tell [o 10]) (rxS) (by decide +kernel)
/-- The first loop ends at the first warning that is not the one. -/
theorem notWarnsExit_wrong1 : ¬ExitL NotWarnsExitAt (fun a => do
    let l ← listU (← sf a.1 "warnings")
    set "self.warnings" (V.list (l.take 1)); let r ← notWarnsExit a.1 a.2.1 a.2.2.1 a.2.2.2; set "self.warnings" (V.list l); return r) := notWarnsExit_wrong .none (tell [o 10, ok, .ok (st "W"), o 11, no, o 12, yes, .error AS]) (rxS) (by decide +kernel)
theorem notWarnsExit_wrong2 : ¬ExitL NotWarnsExitAt (fun a => altered (renamed "self._raiseFailure" fun c => { c with args := [st "W not triggered"] }) (notWarnsExit a.1 a.2.1 a.2.2.1 a.2.2.2)) := notWarnsExit_wrong .none (tell [o 10, ok, .ok (st "W"), o 11, yes, .error AS]) (rxS) (by decide +kernel)
theorem notWarnsExit_wrong3 : ¬ExitL NotWarnsExitAt (fun a => warnsExit a.1 a.2.1 a.2.2.1 a.2.2.2) := notWarnsExit_wrong .none twoW (rxS) (by decide +kernel)
/-- An exception that comes out of the block is lost. -/
theorem notWarnsExit_wrong4 : ¬ExitL NotWarnsExitAt (fun a => do let _ ← notWarnsExit a.1 a.2.1 a.2.2.1 a.2.2.2; return .bool true) := notWarnsExit_wrong (.obj 2) (tell [o 10]) (rxS) (by decide +kernel)

/-! ### The methods -/
def ThroughL (ctx name : String) (p : V × List V × Names → M V) : Prop := Obeys (fun a => ThroughAt ctx [a.1, .meth (cs "self")] name a.2.1 a.2.2) p
def ThroughRegexL (ctx name : String) (p : (V × V) × List V × Names → M V) : Prop := Obeys (fun a => ThroughAt ctx [a.1.1, .meth (cs "self"), a.1.2] name a.2.1 a.2.2) p
theorem through_law {c n} : ThroughL c n fun a => through c [a.1, me] n a.2.1 a.2.2 := obeys fun _ _ _ _ => through_iff
theorem throughRegex_law {c n} : ThroughRegexL c n fun a => through c [a.1.1, me, a.1.2] n a.2.1 a.2.2 := obeys fun _ _ _ _ => through_iff
def thA : V × List V × Names := (.obj 1, [.obj 2], [(cs "k", .int 3)])
def thW : World := tell [o 4, o 5, o 6]
theorem through_wrong {c n p} (d : look rsNs (p thA thW ab) ≠ look rsNs (through c [.obj 1, me] n [.obj 2] [(cs "k", .int 3)] thW ab)) : ¬ThroughL c n p := not_obeys (f := fun a : V × List V × Names => through c [a.1, me] n a.2.1 a.2.2) (fun _ _ _ _ => through_iff) rsNs thA thW ab d
theorem throughRegex_wrong {c n p} (d : look rsNs (p ((.obj 1, .obj 7), thA.2) thW ab) ≠ look rsNs (through c [.obj 1, me, .obj 7] n [.obj 2] [(cs "k", .int 3)] thW ab)) : ¬ThroughRegexL c n p := not_obeys (f := fun a : (V × V) × List V × Names => through c [a.1.1, me, a.1.2] n a.2.1 a.2.2) (fun _ _ _ _ => through_iff) rsNs ((.obj 1, .obj 7), thA.2) thW ab d
theorem assertRaises_wrong1 : ¬ThroughL "_AssertRaisesContext" "assertRaises" (fun a => assertWarnsU a.1 a.2.1 a.2.2) := through_wrong (by decide +kernel)
theorem assertRaises_wrong2 : ¬ThroughL "_AssertRaisesContext" "assertRaises" (fun a => assertRaisesU a.1 a.2.1 []) := through_wrong (by decide +kernel)
theorem assertRaises_wrong3 : ¬ThroughL "_AssertRaisesContext" "assertRaises" (fun a => lost (assertRaisesU a.1 a.2.1 a.2.2)) := through_wrong (by decide +kernel)
theorem assertWarns_wrong1 : ¬ThroughL "_AssertWarnsContext" "assertWarns" (fun a => assertNotWarnsU a.1 a.2.1 a.2.2) := through_wrong (by decide +kernel)
theorem assertWarns_wrong2 : ¬ThroughL "_AssertWarnsContext" "assertWarns" (fun a => assertWarnsU a.1 [] a.2.2) := through_wrong (by decide +kernel)
theorem assertWarns_wrong3 : ¬ThroughL "_AssertWarnsContext" "assertWarns" (fun a => lost (assertWarnsU a.1 a.2.1 a.2.2)) := through_wrong (by decide +kernel)
theorem assertNotWarns_wrong1 : ¬ThroughL "_AssertNotWarnsContext" "_assertNotWarns" (fun a => assertWarnsU a.1 a.2.1 a.2.2) := through_wrong (by decide +kernel)
theorem assertNotWarns_wrong2 : ¬ThroughL "_AssertNotWarnsContext" "_assertNotWarns" (fun a => through "_AssertNotWarnsContext" [a.1, me] "assertNotWarns" a.2.1 a.2.2) := through_wrong (by decide +kernel)
theorem assertNotWarns_wrong3 : ¬ThroughL "_AssertNotWarnsContext" "_assertNotWarns" (fun a => assertNotWarnsU a.1 a.2.1 []) := through_wrong (by decide +kernel)
theorem assertRaisesRegex_wrong1 : ¬ThroughRegexL "_AssertRaisesContext" "assertRaisesRegex" (fun a => assertRaisesU a.1.1 a.2.1 a.2.2) := throughRegex_wrong (by decide +kernel)
theorem assertRaisesRegex_wrong2 : ¬ThroughRegexL "_AssertRaisesContext" "assertRaisesRegex" (fun a => assertRaisesRegexU a.1.2 a.1.1 a.2.1 a.2.2) := throughRegex_wrong (by decide +kernel)
theorem assertRaisesRegex_wrong3 : ¬ThroughRegexL "_AssertRaisesContext" "assertRaisesRegex" (fun a => assertRaisesRegexU a.1.1 a.1.2 a.2.1 []) := throughRegex_wrong (by decide +kernel)
theorem assertWarnsRegex_wrong1 : ¬ThroughRegexL "_AssertWarnsContext" "assertWarnsRegex" (fun a => assertRaisesRegexU a.1.1 a.1.2 a.2.1 a.2.2) := throughRegex_wrong (by decide +kernel)
theorem assertWarnsRegex_wrong2 : ¬ThroughRegexL "_AssertWarnsContext" "assertWarnsRegex" (fun a => assertWarnsU a.1.1 a.2.1 a.2.2) := throughRegex_wrong (by decide +kernel)
theorem assertWarnsRegex_wrong3 : ¬ThroughRegexL "_AssertWarnsContext" "assertWarnsRegex" (fun a => lost (assertWarnsRegexU a.1.1 a.1.2 a.2.1 a.2.2)) := throughRegex_wrong (by decide +kernel)
def AssertLogsL (p : Option V × Option V × Option V → M V) : Prop := Obeys (fun a w s y => ∀ l, Arg a.1 .none l → ∀ v, Arg a.2.1 .none v → ∀ f, Arg a.2.2 .none f → y = w.ask "_AssertLogsContext" [.meth (cs "self"), l, v] s [(cs "no_logs", .bool false), (cs "formatter", f)]) p
def AssertNoLogsL (p : Option V × Option V → M V) : Prop := Obeys (fun a w s y => ∀ l, Arg a.1 .none l → ∀ v, Arg a.2 .none v → y = w.ask "_AssertLogsContext" [.meth (cs "self"), l, v] s [(cs "no_logs", .bool true)]) p
theorem assertLogs_iff : ∀ (a : Option V × Option V × Option V) w s y, (∀ l, Arg a.1 .none l → ∀ v, Arg a.2.1 .none v → ∀ f, Arg a.2.2 .none f → y = w.ask "_AssertLogsContext" [.meth (cs "self"), l, v] s [(cs "no_logs", .bool false), (cs "formatter", f)]) ↔ y = assertLogsU a.1 a.2.1 a.2.2 w s :=
  fun _ _ _ _ => (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (one_iff fun _ => arg_iff))
theorem assertNoLogs_iff : ∀ (a : Option V × Option V) w s y, (∀ l, Arg a.1 .none l → ∀ v, Arg a.2 .none v → y = w.ask "_AssertLogsContext" [.meth (cs "self"), l, v] s [(cs "no_logs", .bool true)]) ↔ y = assertNoLogsU a.1 a.2 w s :=
  fun _ _ _ _ => (one_iff fun _ => arg_iff).trans (one_iff fun _ => arg_iff)
theorem assertLogs_law : AssertLogsL fun a => assertLogsU a.1 a.2.1 a.2.2 := obeys assertLogs_iff
theorem assertNoLogs_law : AssertNoLogsL fun a => assertNoLogsU a.1 a.2 := obeys assertNoLogs_iff
theorem assertLogs_wrong {p} (a w) (d : look rsNs (p a w ab) ≠ look rsNs (assertLogsU a.1 a.2.1 a.2.2 w ab)) : ¬AssertLogsL p := not_obeys assertLogs_iff rsNs a w ab d
theorem assertNoLogs_wrong {p} (a w) (d : look rsNs (p a w ab) ≠ look rsNs (assertNoLogsU a.1 a.2 w ab)) : ¬AssertNoLogsL p := not_obeys assertNoLogs_iff rsNs a w ab d
/-- The level is given as INFO when it is left out. -/
theorem assertLogs_wrong1 : ¬AssertLogsL (fun a => assertLogsU a.1 (some (dflt a.2.1 (st "INFO"))) a.2.2) := assertLogs_wrong (none, none, none) w0 (by decide +kernel)
theorem assertLogs_wrong2 : ¬AssertLogsL (fun a => assertLogsU a.1 a.2.1 none) := assertLogs_wrong (none, none, some (.obj 1)) w0 (by decide +kernel)
theorem assertLogs_wrong3 : ¬AssertLogsL (fun a => assertNoLogsU a.1 a.2.1) := assertLogs_wrong (none, none, none) w0 (by decide +kernel)
theorem assertNoLogs_wrong1 : ¬AssertNoLogsL (fun a => assertLogsU a.1 a.2 none) := assertNoLogs_wrong (none, none) w0 (by decide +kernel)
theorem assertNoLogs_wrong2 : ¬AssertNoLogsL (fun a => assertNoLogsU a.2 a.1) := assertNoLogs_wrong (some (.obj 1), none) w0 (by decide +kernel)
theorem assertNoLogs_wrong3 : ¬AssertNoLogsL (fun a => assertNoLogsU (some (dflt a.1 (st "root"))) a.2) := assertNoLogs_wrong (none, none) w0 (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
