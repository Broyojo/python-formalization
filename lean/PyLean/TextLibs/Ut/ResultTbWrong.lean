import PyLean.TextLibs.Ut.ResultWrong
import PyLean.TextLibs.Ut.ResultTb
import PyLean.TextLibs.Ut.Signals

/-! The laws of the rest of Lib/unittest/result.py and of Lib/unittest/signals.py, and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _exc_info_to_string -/
def ExcInfoL (p : AddArgs → M V) : Prop := Obeys (fun a => ExcInfoAt a.1 a.2.1 a.2.2) p
theorem excInfo_law : ExcInfoL fun a => excInfoToString a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => excInfo_iff
theorem excInfo_wrong {p} (e w s) (d : look resNs (p (C1, e, .obj 2) w s) ≠ look resNs (excInfoToString C1 e (.obj 2) w s)) : ¬ExcInfoL p := not_obeys (f := fun a : AddArgs => excInfoToString a.1 a.2.1 a.2.2) (fun _ _ _ _ => excInfo_iff) resNs _ w s d
/-- The traceback, the object, format, its lines -/
def exW (l : List A := []) : World := tell ([o 5, o 6, o 7, .ok (V.list [st "a\n", st "b\n"])] ++ l)
def plainS : S := rsS [("self.buffer", .bool false)]
/-- The traceback as it was given -/
theorem excInfo_wrong1 : ¬ExcInfoL (fun a => altered (renamed "traceback.TracebackException" fun c => { c with args := c.args.take 2 ++ [.obj 33] }) (excInfoToString a.1 a.2.1 a.2.2)) := excInfo_wrong err3 exW plainS (by decide +kernel)
/-- `compact` is left out. -/
theorem excInfo_wrong2 : ¬ExcInfoL (fun a => altered (renamed "traceback.TracebackException" fun c => { c with kw := c.kw.take 1 }) (excInfoToString a.1 a.2.1 a.2.2)) := excInfo_wrong err3 exW plainS (by decide +kernel)
/-- The locals are never shown. -/
theorem excInfo_wrong3 : ¬ExcInfoL (fun a => do let l ← sf a.1 "tb_locals"; set "self.tb_locals" (.bool false); let r ← excInfoToString a.1 a.2.1 a.2.2; set "self.tb_locals" l; return r) := excInfo_wrong err3 exW (rsS [("self.buffer", .bool false), ("self.tb_locals", .bool true)]) (by decide +kernel)
/-- The output is left out. -/
theorem excInfo_wrong4 : ¬ExcInfoL (fun a => do let l ← sf a.1 "buffer"; set "self.buffer" (.bool false); let r ← excInfoToString a.1 a.2.1 a.2.2; set "self.buffer" l; return r) := excInfo_wrong err3 (exW [o 8, .ok (st "out"), o 9, .ok (st "e\n")]) rsS (by decide +kernel)
/-- Colours without a stream -/
theorem excInfo_wrong5 : ¬ExcInfoL (fun a => altered (fun c => { c with kw := c.kw.map fun k => if k.1 = cs "colorize" then (k.1, .bool true) else k }) (excInfoToString a.1 a.2.1 a.2.2)) := excInfo_wrong err3 exW plainS (by decide +kernel)
/-- More than three: the rest is dropped. -/
theorem excInfo_wrong6 : ¬ExcInfoL (fun a => match a.2.1 with | .cons x (.cons y (.cons z _)) => excInfoToString a.1 (V.list [x, y, z]) a.2.2 | e => excInfoToString a.1 e a.2.2) := excInfo_wrong (V.list [.obj 31, .obj 32, .obj 33, .obj 34]) exW plainS (by decide +kernel)

/-! ### _clean_tracebacks -/
/-- The loop as a function of its bound -/
def CleanL (e v tb test : V) (p : Nat → World → S → Option (R V)) : Prop := LoopFrom (TbStepAt test) (tbFrom e v tb) p
theorem clean_law (e v tb test) : CleanL e v tb test fun n => loopM (tbStep test) n (tbFrom e v tb) := loop_from tbStep_iff _
theorem clean_wrong {test} {p : Nat → Cs → World → S → Option (R V)} (n a w) (d : (seen resNs (p n a w ab)).isSome = true ∧ (seen resNs (loopM (tbStep test) n a w ab)).isSome = true ∧ seen resNs (p n a w ab) ≠ seen resNs (loopM (tbStep test) n a w ab)) : ¬LoopFrom (TbStepAt test) a fun n => p n a := loop_wrong tbStep_iff resNs n a w ab d
/-- No level of the traceback is one of the runner; no exception is behind the one that is given, but o behind the first. -/
def clW (cause : A) (relevant : A := no) : World := ⟨fun c s => (if c.fn = cs "bool" then yes else if c.fn = cs "self._is_relevant_tb_level" then relevant else if c.fn = cs "type" then o 40
  else match c.args with | [v, .str n] => if n = cs "tb_next" then ok else if n = cs "failureException" then o 1 else if n = cs "__cause__" then (if v = .obj 2 then cause else o 2) else if n = cs "__traceback__" then o 9 else ok | _ => ok, s.attrs), fun _ _ => ([], none)⟩
/-- The traceback of the last exception is the answer. -/
theorem clean_wrong1 : ¬CleanL (.obj 1) (.obj 2) (.obj 3) (.obj 4) fun n => loopM (fun c => match c.1 with | .skip t v tb => tbStep (.obj 4) (.skip t v tb, c.2.1, c.2.2.1, none) | _ => tbStep (.obj 4) c) n (tbFrom (.obj 1) (.obj 2) (.obj 3)) := clean_wrong 12 _ (clW (o 6)) (by decide +kernel)
def causeTwice (c : Cs) : M (Cs ⊕ V) := fun w s => altered (fun k => { k with args := k.args.map fun v => if v = st "__context__" then st "__cause__" else v }) (tbStep (.obj 4) c) w s
/-- The context of an exception is not looked at. -/
theorem clean_wrong2 : ¬CleanL (.obj 1) (.obj 2) (.obj 3) (.obj 4) fun n => loopM causeTwice n (tbFrom (.obj 1) (.obj 2) (.obj 3)) := clean_wrong 12 _ (clW ok) (by decide +kernel)
/-- The levels of the runner stay. -/
theorem clean_wrong3 : ¬CleanL (.obj 1) (.obj 2) (.obj 3) (.obj 4) fun n => loopM (fun c => match c.1 with | .skip t v tb => do if t = (← readP (.obj 4) "failureException") then do let _ ← call "self._remove_unittest_tb_frames" [tb]; turnEnd v tb c.2.1 c.2.2.1 c.2.2.2 else turnEnd v tb c.2.1 c.2.2.1 c.2.2.2 | _ => tbStep (.obj 4) c) n (tbFrom (.obj 1) (.obj 2) (.obj 3)) := clean_wrong 12 _ (clW ok yes) (by decide +kernel)
/-- The frames of the assert methods stay. -/
theorem clean_wrong4 : ¬CleanL (.obj 1) (.obj 2) (.obj 3) (.obj 4) fun n => loopM (fun c => match c.1 with | .skip _ v tb => tbStep (.obj 4) (.skip .none v tb, c.2) | _ => tbStep (.obj 4) c) n (tbFrom (.obj 1) (.obj 2) (.obj 3)) := clean_wrong 12 _ (clW ok) (by decide +kernel)
/-- An exception that is behind itself is looked at again. -/
theorem clean_wrong5 : ¬CleanL (.obj 1) (.obj 2) (.obj 3) (.obj 4) fun n => loopM (fun c => match c.1 with | .next => tbStep (.obj 4) (.next, c.2.1, [], c.2.2.2) | _ => if c.2.2.2 = some (.obj 3) then return .inr (.int 0) else tbStep (.obj 4) (c.1, c.2.1, [], c.2.2.2)) n (tbFrom (.obj 1) (.obj 2) (.obj 3)) := clean_wrong 12 _ (clW (o 2)) (by decide +kernel)

/-! ### The levels, repr -/
def IsRelevantL (p : V → M V) : Prop := Obeys IsRelevantAt p
theorem isRelevant_law : IsRelevantL isRelevant := obeys fun _ _ _ _ => isRelevant_iff
theorem isRelevant_wrong {p} (w) (d : look resNs (p (.obj 1) w ab) ≠ look resNs (isRelevant (.obj 1) w ab)) : ¬IsRelevantL p := not_obeys (At := IsRelevantAt) (fun _ _ _ _ => isRelevant_iff) resNs (.obj 1) w ab d
def globsOf (b : Bool) : A := .ok (dictV [(cs "__unittest", .bool b)])
/-- The value of the name counts: __unittest = False. -/
theorem isRelevant_wrong1 : ¬IsRelevantL (fun tb => do let g ← readP (← readP tb "tb_frame") "f_globals"; return .bool (decide (g = dictV [(cs "__unittest", .bool true)]))) := isRelevant_wrong (tell [o 5, globsOf false]) (by decide +kernel)
/-- The locals of the frame -/
theorem isRelevant_wrong2 : ¬IsRelevantL (fun tb => do marked' (← readP (← readP tb "tb_frame") "f_locals")) := isRelevant_wrong (tell [o 5, globsOf true]) (by decide +kernel)
/-- Another name -/
theorem isRelevant_wrong3 : ¬IsRelevantL (fun tb => do let g ← readP (← readP tb "tb_frame") "f_globals"; match namesIn g with | some l => return .bool (decide (st "__unittest__" ∈ l)) | none => return .bool false) := isRelevant_wrong (tell [o 5, globsOf true]) (by decide +kernel)
/-- An object without a frame is not one of the runner. -/
theorem isRelevant_wrong4 : ¬IsRelevantL (fun tb => tryX (isRelevant tb) ["AttributeError"] fun _ => return .bool false) := isRelevant_wrong (tell [.error AE]) (by decide +kernel)
/-- Only keys and members that are the text itself are found; an object that is equal to it is not asked. -/
def exactOnly (tb : V) : M V := do let g ← readP (← readP tb "tb_frame") "f_globals"; match namesIn g with | some l => return .bool (decide (st "__unittest" ∈ l)) | none => marked' g
theorem isRelevant_wrong5 : ¬IsRelevantL exactOnly := isRelevant_wrong (tell [o 5, .ok (listV [.obj 7]), yes]) (by decide +kernel)
theorem isRelevant_wrong6 : ¬IsRelevantL exactOnly := isRelevant_wrong (tell [o 5, .ok (.dict (V.list [V.list [.obj 7, .int 1]])), yes]) (by decide +kernel)
def RemoveFramesL (tb : V) (p : Nat → World → S → Option (R V)) : Prop := LoopFrom CutStepAt (.none, tb) p
theorem removeFrames_law (tb) : RemoveFramesL tb fun n => loopM cutStep n (.none, tb) := loop_from cutStep_iff _
theorem removeFrames_wrong {p : Nat → V × V → World → S → Option (R V)} (n a w) (d : (seen resNs (p n a w ab)).isSome = true ∧ (seen resNs (loopM cutStep n a w ab)).isSome = true ∧ seen resNs (p n a w ab) ≠ seen resNs (loopM cutStep n a w ab)) : ¬LoopFrom CutStepAt a fun n => p n a := loop_wrong cutStep_iff resNs n a w ab d
/-- One level of the user, and one of unittest -/
def cutW : World := tell [yes, no, o 2, yes, yes]
/-- The level of unittest is the last that stays. -/
theorem removeFrames_wrong1 : ¬RemoveFramesL (.obj 1) fun n => loopM (fun c => do let (prev, tb) := c; if (← ofRunner tb) = true then do let _ ← setV tb "tb_next" .none; return .inr .none else if tb = .none then return .inr .none else do let _ := prev; return .inl (tb, ← readP tb "tb_next")) n (.none, .obj 1) := removeFrames_wrong (p := fun n => loopM (fun c => do let (prev, tb) := c; if (← ofRunner tb) = true then do let _ ← setV tb "tb_next" .none; return .inr .none else if tb = .none then return .inr .none else do let _ := prev; return .inl (tb, ← readP tb "tb_next")) n) 9 _ cutW (by decide +kernel)
/-- Nothing is cut. -/
theorem removeFrames_wrong2 : ¬RemoveFramesL (.obj 1) fun n => loopM (fun c => do match ← cutStep (.none, c.2) with | .inl d => return .inl d | .inr _ => return .inr .none) n (.none, .obj 1) := removeFrames_wrong (p := fun n => loopM (fun c => do match ← cutStep (.none, c.2) with | .inl d => return .inl d | .inr _ => return .inr .none) n) 9 _ cutW (by decide +kernel)
/-- The answer is the traceback. -/
theorem removeFrames_wrong3 : ¬RemoveFramesL (.obj 1) fun n => loopM (fun c => do match ← cutStep c with | .inl d => return .inl d | .inr _ => return .inr c.2) n (.none, .obj 1) := removeFrames_wrong (p := fun n => loopM (fun c => do match ← cutStep c with | .inl d => return .inl d | .inr _ => return .inr c.2) n) 9 _ cutW (by decide +kernel)
def ResultReprL (p : T → M V) : Prop := Obeys ResultReprAt p
theorem resultRepr_law : ResultReprL resultRepr := obeys fun _ _ _ _ => resultRepr_iff
theorem resultRepr_wrong {p} (w s) (d : look resNs (p C1 w s) ≠ look resNs (resultRepr C1 w s)) : ¬ResultReprL p := not_obeys (At := ResultReprAt) (fun _ _ _ _ => resultRepr_iff) resNs C1 w s d
/-- The failures and the errors change their places. -/
theorem resultRepr_wrong1 : ¬ResultReprL (fun c => do let f ← sf c "failures"; let e ← sf c "errors"; set "self.failures" e; set "self.errors" f; let r ← resultRepr c; set "self.failures" f; set "self.errors" e; return r) := resultRepr_wrong (tell [.ok (st "m.C")]) rsS (by decide +kernel)
/-- %s in place of %i: True tests -/
theorem resultRepr_wrong2 : ¬ResultReprL (fun c => do let r ← resultRepr c; if (← sf c "testsRun") = .bool true then return st "<m.C run=True errors=1 failures=0>" else return r) := resultRepr_wrong (tell [.ok (st "m.C")]) (rsS [("self.testsRun", .bool true)]) (by decide +kernel)
/-- The name of the class without its module -/
theorem resultRepr_wrong3 : ¬ResultReprL (fun c => do let _ ← call "util.strclass" [.meth c]; return .str (cs "<" ++ (c ++ cs " run=3 errors=1 failures=0>"))) := resultRepr_wrong (tell [.ok (st "m.C")]) rsS (by decide +kernel)
/-- No tests for None -/
theorem resultRepr_wrong4 : ¬ResultReprL (fun c => quiet (resultRepr c)) := resultRepr_wrong (tell [.ok (st "m.C")]) (rsS [("self.testsRun", .none)]) (by decide +kernel)

/-! ### signals.py -/
def sgNs : List String := ["self.called", "self.original_handler", "self.default_handler", "signals._interrupt_handler"]
def InterruptInitL (p : V → M V) : Prop := Obeys InterruptInitAt p
theorem interruptInit_law : InterruptInitL interruptInit := obeys fun _ _ _ _ => interruptInit_iff
theorem interruptInit_wrong {p} (a w) (d : look sgNs (p a w ab) ≠ look sgNs (interruptInit a w ab)) : ¬InterruptInitL p := not_obeys (At := InterruptInitAt) (fun _ _ _ _ => interruptInit_iff) sgNs a w ab d
/-- SIG_DFL and SIG_IGN change their places. -/
theorem interruptInit_wrong1 : ¬InterruptInitL (fun d => do let r ← interruptInit (if d = .int 0 then .int 1 else if d = .int 1 then .int 0 else d); set "self.original_handler" d; return r) := interruptInit_wrong (.int 0) (tell [yes]) (by decide +kernel)
/-- The handler from before is the one that is put in its place. -/
theorem interruptInit_wrong2 : ¬InterruptInitL (fun d => do let r ← interruptInit d; match ← attr (cs "self.default_handler") with | some h => do set "self.original_handler" h; return r | none => return r) := interruptInit_wrong (.int 1) (tell [yes]) (by decide +kernel)
/-- Another number is kept as the handler. -/
theorem interruptInit_wrong3 : ¬InterruptInitL (fun d => tryX (interruptInit d) ["TypeError"] fun _ => do set "self.default_handler" d; return .none) := interruptInit_wrong (.int 5) (tell [yes]) (by decide +kernel)
/-- `called` is not set. -/
theorem interruptInit_wrong4 : ¬InterruptInitL (fun d => do let r ← interruptInit d; set "self.called" .none; return r) := interruptInit_wrong (.obj 5) (tell [no]) (by decide +kernel)
/-- The function that stands for SIG_IGN: for all two arguments None, no call and no change -/
def IgnoringL (p : V → V → M V) : Prop := ∀ a b, GivesL .none (p a b)
theorem ignoring_law : IgnoringL ignoringRun := fun _ _ _ _ => rfl
theorem ignoring_wrong {p : V → V → M V} (w) (d : look sgNs (p (.int 2) .none w ab) ≠ look sgNs (ignoringRun (.int 2) .none w ab)) : ¬IgnoringL p := fun L => off sgNs (L _ _ w ab) d
/-- It raises KeyboardInterrupt, as the function for SIG_DFL does. -/
theorem ignoring_wrong1 : ¬IgnoringL (fun _ _ => raise KE) := ignoring_wrong w0 (by decide +kernel)
/-- It stops the results. -/
theorem ignoring_wrong2 : ¬IgnoringL (fun _ _ => do let l ← iterM (← call "_results.keys"); stopAll l) := ignoring_wrong (tell [.ok (V.list [.obj 1])]) (by decide +kernel)
/-- It says that it was called. -/
theorem ignoring_wrong3 : ¬IgnoringL (fun _ _ => do set "self.called" (.bool true); return .none) := ignoring_wrong w0 (by decide +kernel)
/-- It gives the number of the signal. -/
theorem ignoring_wrong4 : ¬IgnoringL (fun a _ => return a) := ignoring_wrong w0 (by decide +kernel)
def InterruptCallL (p : AddArgs → M V) : Prop := Obeys (fun a => InterruptCallAt a.1 a.2.1 a.2.2) p
theorem interruptCall_law : InterruptCallL fun a => interruptCall a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => interruptCall_iff
theorem interruptCall_wrong {p} (w) (b : Bool) (d : look sgNs (p (C1, .int 2, .obj 6) w (have_ [("self.called", .bool b), ("self.default_handler", .obj 5)])) ≠ look sgNs (interruptCall C1 (.int 2) (.obj 6) w (have_ [("self.called", .bool b), ("self.default_handler", .obj 5)]))) : ¬InterruptCallL p := not_obeys (f := fun a : AddArgs => interruptCall a.1 a.2.1 a.2.2) (fun _ _ _ _ => interruptCall_iff) sgNs _ w _ d
def icW (now : V) : World := by_ [("signal.getsignal", .ok now), ("()", ok), ("_results.keys", .ok (V.list [.obj 7, .obj 8])), ("getattr", o 9)]
/-- `elif self.called`: the default handler runs once. -/
theorem interruptCall_wrong1 : ¬InterruptCallL (fun a => do let i ← call "signal.getsignal" [sigint]; if i ≠ me then do let _ ← callV (← sf a.1 "default_handler") [a.2.1, a.2.2]; interruptThird else interruptSecond a.1 a.2.1 a.2.2) := interruptCall_wrong (icW .none) true (by decide +kernel)
/-- Another handler is installed: only this one is called. -/
theorem interruptCall_wrong2 : ¬InterruptCallL (fun a => do let i ← call "signal.getsignal" [sigint]; if i ≠ me then do let _ ← callV (← sf a.1 "default_handler") [a.2.1, a.2.2]; return .none else interruptSecond a.1 a.2.1 a.2.2) := interruptCall_wrong (icW .none) false (by decide +kernel)
/-- The first signal ends the program. -/
theorem interruptCall_wrong3 : ¬InterruptCallL (fun a => do set "self.called" (.bool true); interruptCall a.1 a.2.1 a.2.2) := interruptCall_wrong (icW me) false (by decide +kernel)
/-- The default handler is called without arguments. -/
theorem interruptCall_wrong4 : ¬InterruptCallL (fun a => do let i ← call "signal.getsignal" [sigint]; if i ≠ me then do let _ ← callV (← sf a.1 "default_handler") []; interruptSecond a.1 a.2.1 a.2.2 else interruptSecond a.1 a.2.1 a.2.2) := interruptCall_wrong (icW .none) false (by decide +kernel)
/-- The first result only -/
theorem interruptCall_wrong5 : ¬InterruptCallL (fun a => do let _ ← call "signal.getsignal" [sigint]; let _ := a; set "self.called" (.bool true); match ← iterM (← call "_results.keys") with | r :: _ => do let _ ← meth r "stop"; return .none | [] => return .none) := interruptCall_wrong (icW me) false (by decide +kernel)
def RegisterL (p : V → M V) : Prop := Obeys RegisterAt p
theorem register_law : RegisterL registerResult := obeys fun _ _ _ _ => registerResult_iff
theorem register_wrong {p} (w) (d : look sgNs (p (.obj 1) w ab) ≠ look sgNs (registerResult (.obj 1) w ab)) : ¬RegisterL p := not_obeys (At := RegisterAt) (fun _ _ _ _ => registerResult_iff) sgNs (.obj 1) w ab d
theorem register_wrong1 : ¬RegisterL (fun r => do let _ ← call "_results.__setitem__" [r, .none]; return .none) := register_wrong w0 (by decide +kernel)
theorem register_wrong2 : ¬RegisterL (fun r => do let _ ← call "_results.__setitem__" [r, .int 1]; return r) := register_wrong w0 (by decide +kernel)
/-- An object that cannot be registered is passed over. -/
theorem register_wrong3 : ¬RegisterL (fun r => quiet (registerResult r)) := register_wrong (tell [.error TE]) (by decide +kernel)
def RemoveL (p : V → M V) : Prop := Obeys RemoveAt p
theorem remove_law : RemoveL removeResult := obeys fun _ _ _ _ => removeResult_iff
theorem remove_wrong {p} (w) (d : look sgNs (p (.obj 1) w ab) ≠ look sgNs (removeResult (.obj 1) w ab)) : ¬RemoveL p := not_obeys (At := RemoveAt) (fun _ _ _ _ => removeResult_iff) sgNs (.obj 1) w ab d
/-- The 1 itself -/
theorem remove_wrong1 : ¬RemoveL (fun r => call "_results.pop" [r, .none]) := remove_wrong (tell [.ok (.int 1)]) (by decide +kernel)
/-- Without a default -/
theorem remove_wrong2 : ¬RemoveL (fun r => do return .bool (← truthM (← call "_results.pop" [r]))) := remove_wrong w0 (by decide +kernel)
/-- Always True -/
theorem remove_wrong3 : ¬RemoveL (fun r => do let _ ← removeResult r; return .bool true) := remove_wrong w0 (by decide +kernel)
def InstallL (p : Unit → M V) : Prop := Obeys InstallAt p
theorem install_law : InstallL fun _ => installHandler := obeys fun _ _ _ _ => installHandler_iff
theorem install_wrong {p : Unit → M V} (w s) (d : look sgNs (p () w s) ≠ look sgNs (installHandler w s)) : ¬InstallL p := not_obeys (At := InstallAt) (f := fun _ => installHandler) (fun _ _ _ _ => installHandler_iff) sgNs () w s d
def glob (v : V) : S := have_ [("signals._interrupt_handler", v)]
/-- Installed again each time: the handler of unittest would be its own default. -/
theorem install_wrong1 : ¬InstallL (fun _ => do set "signals._interrupt_handler" .none; installHandler) := install_wrong w0 (glob (.obj 5)) (by decide +kernel)
/-- The global is not set. -/
theorem install_wrong2 : ¬InstallL (fun _ => do let h ← call "_InterruptHandler" [← call "signal.getsignal" [sigint]]; let _ ← call "signal.signal" [sigint, h]; return .none) := install_wrong (tell [o 1, o 2]) (glob .none) (by decide +kernel)
/-- The global is set when the handler is in its place: an exception of signal.signal leaves it None. -/
theorem install_wrong3 : ¬InstallL (fun _ => tryX installHandler ["Exception"] fun e => do set "signals._interrupt_handler" .none; raise e) := install_wrong (tell [o 1, o 2, VE]) (glob .none) (by decide +kernel)
def RemoveHandlerL (p : Option V → M V) : Prop := Obeys (fun a w s y => ∀ m, Arg a .none m → RemoveHandlerAt m w s y) p
theorem removeHandlerA_iff (a : Option V) (w s y) : (∀ m, Arg a .none m → RemoveHandlerAt m w s y) ↔ y = removeHandlerA a w s := given (f := fun v => removeHandler v w s) fun _ => removeHandler_iff
theorem removeHandler_law : RemoveHandlerL removeHandlerA := obeys removeHandlerA_iff
theorem removeHandler_wrong {p} (a w s) (d : look sgNs (p a w s) ≠ look sgNs (removeHandlerA a w s)) : ¬RemoveHandlerL p := not_obeys (f := removeHandlerA) removeHandlerA_iff sgNs a w s d
/-- The global is None again. -/
theorem removeHandler_wrong1 : ¬RemoveHandlerL (fun a => do let r ← removeHandlerA a; if a = none then do set "signals._interrupt_handler" .none; return r else return r) := removeHandler_wrong none w0 (glob (.obj 5)) (by decide +kernel)
/-- The default handler is installed, not the one from before. -/
theorem removeHandler_wrong2 : ¬RemoveHandlerL (fun a => altered (fun c => { c with args := c.args.map fun v => if v = st "original_handler" then st "default_handler" else v }) (removeHandlerA a)) := removeHandler_wrong none w0 (glob (.obj 5)) (by decide +kernel)
/-- As a decorator it removes the handler at once. -/
theorem removeHandler_wrong3 : ¬RemoveHandlerL (fun a => do let _ ← removeHandlerA none; removeHandlerA a) := removeHandler_wrong (some (.obj 1)) (tell [o 5, ok, o 7, o 8]) (glob (.obj 5)) (by decide +kernel)
/-- A module without a handler: an error -/
theorem removeHandler_wrong4 : ¬RemoveHandlerL (fun a => do if a = none then do let _ ← call "signal.signal" [sigint, ← readP (← globalM) "original_handler"]; return .none else removeHandlerA a) := removeHandler_wrong none w0 (glob .none) (by decide +kernel)
def WithoutRunL (p : InnerArgs → M V) : Prop := Obeys (fun a => WithoutRunAt a.1 a.2.1 a.2.2) p
theorem withoutRun_law : WithoutRunL fun a => withoutRun a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => withoutRun_iff
theorem withoutRun_wrong {p} (w) (d : look sgNs (p (.obj 1, [.int 5], [(cs "k", .int 6)]) w ab) ≠ look sgNs (withoutRun (.obj 1) [.int 5] [(cs "k", .int 6)] w ab)) : ¬WithoutRunL p := not_obeys (f := fun a : InnerArgs => withoutRun a.1 a.2.1 a.2.2) (fun _ _ _ _ => withoutRun_iff) sgNs _ w ab d
/-- Without `finally` -/
theorem withoutRun_wrong1 : ¬WithoutRunL (fun a => do let i ← call "signal.getsignal" [sigint]; let _ ← call "removeHandler"; let r ← callV a.1 a.2.1 a.2.2; let _ ← call "signal.signal" [sigint, i]; return r) := withoutRun_wrong (tell [o 3, ok, VE]) (by decide +kernel)
/-- The answer of the method is thrown away. -/
theorem withoutRun_wrong2 : ¬WithoutRunL (fun a => lost (withoutRun a.1 a.2.1 a.2.2)) := withoutRun_wrong (tell [o 3, ok, o 4]) (by decide +kernel)
/-- The handler is asked for when it is removed already. -/
theorem withoutRun_wrong3 : ¬WithoutRunL (fun a => do let _ ← call "removeHandler"; let i ← call "signal.getsignal" [sigint]; finally_ (callV a.1 a.2.1 a.2.2) (do let _ ← call "signal.signal" [sigint, i]; return ())) := withoutRun_wrong w0 (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
