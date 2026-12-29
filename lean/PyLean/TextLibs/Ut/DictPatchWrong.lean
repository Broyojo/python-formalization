import PyLean.TextLibs.Ut.AwaitsWrong
import PyLean.TextLibs.Ut.DictPatch

/-! The laws of Ut/DictPatch.lean (_patch_dict of Lib/unittest/mock.py), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The calls of n are not made: they give None. -/
def without (n : String) (m : M V) : M V := fun w s => match m w s with | (r, s') => (r, { s' with log := s'.log.filter fun c => c.fn ≠ cs n })

/-! ### __init__, __call__ -/
def PdInitL (p : V × DictArgs → M V) : Prop := Obeys (fun a => PdInitAt a.1 a.2) p
def pdInitA (a : V × DictArgs) : M V := pdInit a.1 a.2
theorem pdInit_law : PdInitL pdInitA := obeys fun _ _ _ _ => pdInit_iff
def pdW : World := ckW [("values", o 5), ("update", o 6), ("in_dict", o 7), ("clear", yes), ("_original", o 8), ("_patch_dict", o 9), ("_unpatch_dict", o 9), ("decorate_class", o 10), ("decorate_async_callable", o 11), ("decorate_callable", o 12), ("__enter__", o 13), ("append", o 14)]
  [(.obj 10, o 20), (.obj 11, o 21), (.obj 12, o 22), (.obj 13, o 23)] [("dict", o 15), ("isinstance", no), ("inspect.iscoroutinefunction", yes)]
theorem pdInit_wrong {p} (a : DictArgs) (d : look clNs (p (me1, a) pdW ab) ≠ look clNs (pdInitA (me1, a) pdW ab)) : ¬PdInitL p := not_obeys (f := pdInitA) (fun _ _ _ _ => pdInit_iff) clNs _ pdW ab d
/-- clear=True is the default. -/
theorem pdInit_wrong1 : ¬PdInitL (fun a => pdInitA (a.1, { a.2 with clear := some (dflt a.2.clear (.bool true)) })) := pdInit_wrong { dict := .obj 2 } (by decide +kernel)
/-- The keyword arguments are dropped. -/
theorem pdInit_wrong2 : ¬PdInitL (fun a => pdInitA (a.1, { a.2 with kw := [] })) := pdInit_wrong { dict := .obj 2, kw := [(cs "a", .int 1)] } (by decide +kernel)
/-- values is kept as it is, no copy of it. -/
theorem pdInit_wrong3 : ¬PdInitL (fun a => without "dict" (altered (renamed "setattr" fun c => if c.args = [me1, st "values", .obj 15] then { c with args := [me1, st "values", dflt a.2.values .nil] } else c) (pdInitA a))) := pdInit_wrong { dict := .obj 2, values := some (.obj 3) } (by decide +kernel)
def PdCallL (p : V × V → M V) : Prop := Obeys (fun a => PdCallAt a.1 a.2) p
def pdCallA (a : V × V) : M V := pdCall a.1 a.2
theorem pdCall_law : PdCallL pdCallA := obeys fun _ _ _ _ => pdCall_iff
theorem pdCall_wrong {p} (w := pdW) (d : look clNs (p (me1, .obj 2) w ab) ≠ look clNs (pdCallA (me1, .obj 2) w ab)) : ¬PdCallL p := not_obeys (f := pdCallA) (fun _ _ _ _ => pdCall_iff) clNs _ w ab d
/-- A coroutine function is wrapped like any other: the dict is put back before it runs. -/
theorem pdCall_wrong1 : ¬PdCallL (fun a => do if (← isA "isinstance" [a.2, cls "type"]) = true then meth a.1 "decorate_class" [a.2] else meth a.1 "decorate_callable" [a.2]) := pdCall_wrong (d := by decide +kernel)
theorem pdCall_wrong2 : ¬PdCallL (fun a => lost (pdCallA a)) := pdCall_wrong (d := by decide +kernel)
/-- A class is wrapped as a callable. -/
theorem pdCall_wrong3 : ¬PdCallL (fun a => do if (← isA "inspect.iscoroutinefunction" [a.2]) = true then meth a.1 "decorate_async_callable" [a.2] else meth a.1 "decorate_callable" [a.2]) := pdCall_wrong (d := by decide +kernel)

/-! ### The decorators -/
abbrev AroundArgs := (V × V) × List V × Names
def WrapItL (n : String) (p : V × V → M V) : Prop := Obeys (fun a => PdDecorateAt n a.1 a.2) p
def wrapItA (n : String) (a : V × V) : M V := pdDecorate n a.1 a.2
theorem wrapIt_law {n} : WrapItL n (wrapItA n) := obeys fun _ _ _ _ => pdDecorate_iff
def syncName : String := "_patch_dict.decorate_callable.<locals>._inner"
def asyncName : String := "_patch_dict.decorate_async_callable.<locals>._inner"
def deW : World := ckW [("_patch_dict", o 9), ("_unpatch_dict", o 10)] [(.obj 5, o 6), (.obj 2, .error AE)] [("wraps", o 5)]
theorem wrapIt_wrong {p} (n : String) (d : look clNs (p (me1, .obj 2) deW ab) ≠ look clNs (wrapItA n (me1, .obj 2) deW ab)) : ¬WrapItL n p := not_obeys (f := wrapItA n) (fun _ _ _ _ => pdDecorate_iff) clNs _ deW ab d
/-- Without functools.wraps -/
theorem wrapIt_wrong1 : ¬WrapItL syncName (fun a => return V.list [cls syncName, a.1, a.2]) := wrapIt_wrong _ (by decide +kernel)
/-- One _inner for both kinds -/
theorem wrapIt_wrong2 : ¬WrapItL asyncName (wrapItA syncName) := wrapIt_wrong _ (by decide +kernel)
theorem wrapIt_wrong3 : ¬WrapItL syncName (wrapItA asyncName) := wrapIt_wrong _ (by decide +kernel)
/-- f itself is the answer. -/
theorem wrapIt_wrong4 : ¬WrapItL syncName (fun a => do let _ ← wrapItA syncName a; return a.2) := wrapIt_wrong _ (by decide +kernel)
def InnerL (p : AroundArgs → M V) : Prop := Obeys (fun a => PdInnerAt a.1.1 a.1.2 a.2.1 a.2.2) p
def innerA (a : AroundArgs) : M V := pdInner a.1.1 a.1.2 a.2.1 a.2.2
theorem inner_law : InnerL innerA := obeys fun _ _ _ _ => pdInner_iff
def inA : AroundArgs := ((me1, .obj 2), [.int 2], [(cs "k", .int 3)])
theorem inner_wrong {p} (d : look clNs (p inA deW ab) ≠ look clNs (innerA inA deW ab)) : ¬InnerL p := not_obeys (f := innerA) (fun _ _ _ _ => pdInner_iff) clNs _ deW ab d
/-- After an exception the dict stays patched. -/
theorem inner_wrong1 : ¬InnerL (fun a => do let _ ← meth a.1.1 "_patch_dict"; let r ← callV a.1.2 a.2.1 a.2.2; let _ ← meth a.1.1 "_unpatch_dict"; return r) := inner_wrong (by decide +kernel)
theorem inner_wrong2 : ¬InnerL (fun a => innerA (a.1, a.2.1, [])) := inner_wrong (by decide +kernel)
/-- The exception is lost. -/
theorem inner_wrong3 : ¬InnerL (fun a => quiet (innerA a)) := inner_wrong (by decide +kernel)
def InnerAsyncL (p : AroundArgs → M V) : Prop := Obeys (fun a => PdInnerAAt a.1.1 a.1.2 a.2.1 a.2.2) p
def innerAsyncA (a : AroundArgs) : M V := pdInnerA a.1.1 a.1.2 a.2.1 a.2.2
theorem innerAsync_law : InnerAsyncL innerAsyncA := obeys fun _ _ _ _ => pdInnerA_iff
def dfW : World := ckW [("_patch_dict", o 9), ("_unpatch_dict", o 10)] [(.obj 2, o 3)] [("await", .error AE)]
theorem innerAsync_wrong {p} (d : look clNs (p inA dfW ab) ≠ look clNs (innerAsyncA inA dfW ab)) : ¬InnerAsyncL p := not_obeys (f := innerAsyncA) (fun _ _ _ _ => pdInnerA_iff) clNs _ dfW ab d
/-- The coroutine is given back: the dict is as before when it runs. -/
theorem innerAsync_wrong1 : ¬InnerAsyncL innerA := innerAsync_wrong (by decide +kernel)
theorem innerAsync_wrong2 : ¬InnerAsyncL (fun a => do let _ ← meth a.1.1 "_patch_dict"; let r ← awaitM (← callV a.1.2 a.2.1 a.2.2); let _ ← meth a.1.1 "_unpatch_dict"; return r) := innerAsync_wrong (by decide +kernel)
theorem innerAsync_wrong3 : ¬InnerAsyncL (fun a => innerAsyncA (a.1, a.2.1, [])) := innerAsync_wrong (by decide +kernel)
/-- The type of each object is C, but that of 77 is Name, a subclass of str with the text te in it. -/
def kd : Kinds := { name := fun v => if v = .obj 77 then cs "Name" else cs "C", base := fun n => if n = 77 then some (st "te") else none }
def PdClassL (p : Kinds × V × V × V → M V) : Prop := Obeys (fun a => PdClassAt a.1 a.2.1 a.2.2.1 a.2.2.2) p
def pdClassA (a : Kinds × V × V × V) : M V := pdClass a.1 a.2.1 a.2.2.1 a.2.2.2
theorem pdClass_law : PdClassL pdClassA := obeys fun _ _ _ _ => pdClass_iff
def clsW (n : String) (pre : V := st "test") : World := ckW [("TEST_PREFIX", .ok pre), ("test_a", o 5), ("a", o 5), ("__call__", o 6), ("in_dict", o 7), ("values", o 8), ("clear", o 9)] [] [("dir", .ok (listV [st n])), ("_patch_dict", o 10)]
theorem pdClass_wrong {p} (n : String) (pre : V := st "test") (d : look clNs (p (kd, me1, .obj 2, .obj 3) (clsW n pre) ab) ≠ look clNs (pdClassA (kd, me1, .obj 2, .obj 3) (clsW n pre) ab)) : ¬PdClassL p := not_obeys (f := pdClassA) (fun _ _ _ _ => pdClass_iff) clNs _ _ ab d
/-- Every callable is wrapped. -/
theorem pdClass_wrong1 : ¬PdClassL (fun a w s => pdClassA a { w with run := fun c s => if c.args = [a.2.2.2, st "TEST_PREFIX"] then (.ok (st ""), s.attrs) else w.run c s } s) := pdClass_wrong "a" (d := by decide +kernel)
/-- The answer is None, so a decorated class is lost. -/
theorem pdClass_wrong2 : ¬PdClassL (fun a => lost (pdClassA a)) := pdClass_wrong "a" (d := by decide +kernel)
/-- clear is not passed on. -/
theorem pdClass_wrong3 : ¬PdClassL (fun a => altered (renamed "_patch_dict" fun c => { c with args := c.args.take 2 }) (pdClassA a)) := pdClass_wrong "test_a" (d := by decide +kernel)
/-- One _patch_dict of self wraps them all. -/
theorem pdClass_wrong4 : ¬PdClassL (fun a => without "_patch_dict" (pdClassA a)) := pdClass_wrong "test_a" (d := by decide +kernel)
/-- Bytes as TEST_PREFIX begin no name: no TypeError. -/
theorem pdClass_wrong5 : ¬PdClassL (fun a => quiet (pdClassA a) "TypeError") := pdClass_wrong "test_a" (rawV "bytes" (cs "te")) (by decide +kernel)
/-- An instance of a subclass of str is no text. -/
theorem pdClass_wrong6 : ¬PdClassL (fun a => pdClassA ({ a.1 with base := fun _ => none }, a.2)) := pdClass_wrong "test_a" (.obj 77) (by decide +kernel)

/-! ### Entering and leaving -/
def PdEnterL (p : V → M V) : Prop := Obeys PdEnterAt p
theorem pdEnter_law : PdEnterL pdEnter := obeys fun _ _ _ _ => pdEnter_iff
theorem pdEnter_wrong {p} (d : look clNs (p me1 pdW ab) ≠ look clNs (pdEnter me1 pdW ab)) : ¬PdEnterL p := not_obeys (f := pdEnter) (fun _ _ _ _ => pdEnter_iff) clNs _ pdW ab d
theorem pdEnter_wrong1 : ¬PdEnterL (fun a => do let _ ← pdEnter a; return a) := pdEnter_wrong (by decide +kernel)
/-- The dict is read before it is patched: a name in the place of a dict would be given back. -/
theorem pdEnter_wrong2 : ¬PdEnterL (fun a => do let d ← readP a "in_dict"; let _ ← meth a "_patch_dict"; return d) := pdEnter_wrong (by decide +kernel)
theorem pdEnter_wrong3 : ¬PdEnterL (fun a => meth a "_patch_dict") := pdEnter_wrong (by decide +kernel)
def PdPatchL (p : V → M V) : Prop := Obeys PdPatchAt p
theorem pdPatch_law : PdPatchL pdPatch := obeys fun _ _ _ _ => pdPatch_iff
/-- c: clear; cp: the method copy; u: the method update -/
def ppW (c cp u : A) : World := ckW [("values", .ok (.dict (pairsV [(st "a", .int 1)]))), ("in_dict", o 7), ("clear", c), ("copy", cp), ("update", u)] [(.obj 5, o 6), (.obj 8, ok)] [("isinstance", no), ("iter", .ok (V.list [st "z"])), ("[]", o 3)]
theorem pdPatch_wrong {p} (w) (d : look clNs (p me1 w ab) ≠ look clNs (pdPatch me1 w ab)) : ¬PdPatchL p := not_obeys (f := pdPatch) (fun _ _ _ _ => pdPatch_iff) clNs _ w ab d
/-- clear is not looked at. -/
theorem pdPatch_wrong1 : ¬PdPatchL (fun a => without "_clear_dict" (pdPatch a)) := pdPatch_wrong (ppW yes (o 5) (o 8)) (by decide +kernel)
/-- No copy: the dict itself is kept. -/
theorem pdPatch_wrong2 : ¬PdPatchL (fun a => altered (renamed "setattr" fun c => if c.args = [me1, st "_original", .obj 6] then { c with args := [me1, st "_original", .obj 7] } else c) (pdPatch a)) := pdPatch_wrong (ppW no (o 5) (o 8)) (by decide +kernel)
/-- A dict without copy() is refused. -/
theorem pdPatch_wrong3 : ¬PdPatchL (fun a => do let _ ← meth (← readP a "in_dict") "copy"; pdPatch a) := pdPatch_wrong (ppW no (.error AE) (o 8)) (by decide +kernel)
/-- An object without update() stays as it is. -/
theorem pdPatch_wrong4 : ¬PdPatchL (fun a => without "[]=" (pdPatch a)) := pdPatch_wrong (ppW no (o 5) (.error AE)) (by decide +kernel)
def PdUnpatchL (p : V → M V) : Prop := Obeys PdUnpatchAt p
theorem pdUnpatch_law : PdUnpatchL pdUnpatch := obeys fun _ _ _ _ => pdUnpatch_iff
theorem pdUnpatch_wrong {p} (d : look clNs (p me1 pdW ab) ≠ look clNs (pdUnpatch me1 pdW ab)) : ¬PdUnpatchL p := not_obeys (f := pdUnpatch) (fun _ _ _ _ => pdUnpatch_iff) clNs _ pdW ab d
/-- Keys that were added stay. -/
theorem pdUnpatch_wrong1 : ¬PdUnpatchL (fun a => without "_clear_dict" (pdUnpatch a)) := pdUnpatch_wrong (by decide +kernel)
/-- in_dict is replaced by the copy: who holds the dict sees no change. -/
theorem pdUnpatch_wrong2 : ¬PdUnpatchL (fun a => do let l ← readP a "_original"; lost (setV a "in_dict" l)) := pdUnpatch_wrong (by decide +kernel)
theorem pdUnpatch_wrong3 : ¬PdUnpatchL (fun a => do let d ← readP a "in_dict"; let l ← readP a "values"; let _ ← call "_clear_dict" [d]; updateM d l) := pdUnpatch_wrong (by decide +kernel)
def PdExitL (p : V × List V → M V) : Prop := Obeys (fun a => PdExitAt a.1 a.2) p
def pdExitA (a : V × List V) : M V := pdExit a.1 a.2
theorem pdExit_law : PdExitL pdExitA := obeys fun _ _ _ _ => pdExit_iff
theorem pdExit_wrong {p} (w) (d : look clNs (p (me1, [.obj 4]) w ab) ≠ look clNs (pdExitA (me1, [.obj 4]) w ab)) : ¬PdExitL p := not_obeys (f := pdExitA) (fun _ _ _ _ => pdExit_iff) clNs _ w ab d
/-- True: the exception of the with statement is lost. -/
theorem pdExit_wrong1 : ¬PdExitL (fun a => do let _ ← pdExitA a; return .bool true) := pdExit_wrong pdW (by decide +kernel)
theorem pdExit_wrong2 : ¬PdExitL (fun a => lost (pdExitA a)) := pdExit_wrong pdW (by decide +kernel)
/-- Without a copy the dict is emptied. -/
theorem pdExit_wrong3 : ¬PdExitL (fun a => do let _ ← readP a.1 "_original"; let _ ← meth a.1 "_unpatch_dict"; return .bool false) := pdExit_wrong (ckW [("_original", ok), ("_unpatch_dict", o 9)]) (by decide +kernel)
def PdStartL (p : V × V → M V) : Prop := Obeys (fun a => PdStartAt a.1 a.2) p
def pdStartA (a : V × V) : M V := pdStart a.1 a.2
theorem pdStart_law : PdStartL pdStartA := obeys fun _ _ _ _ => pdStart_iff
theorem pdStart_wrong {p} (w := pdW) (d : look clNs (p (me1, .obj 2) w ab) ≠ look clNs (pdStartA (me1, .obj 2) w ab)) : ¬PdStartL p := not_obeys (f := pdStartA) (fun _ _ _ _ => pdStart_iff) clNs _ w ab d
theorem pdStart_wrong1 : ¬PdStartL (fun a => lost (pdStartA a)) := pdStart_wrong (d := by decide +kernel)
/-- stopall() does not learn of it. -/
theorem pdStart_wrong2 : ¬PdStartL (fun a => meth a.1 "__enter__") := pdStart_wrong (d := by decide +kernel)
/-- It is active although __enter__ has raised. -/
theorem pdStart_wrong3 : ¬PdStartL (fun a => do let _ ← meth a.2 "append" [a.1]; meth a.1 "__enter__") := pdStart_wrong (d := by decide +kernel)
def PdStopL (p : V × V → M V) : Prop := Obeys (fun a => PdStopAt a.1 a.2) p
def pdStopA (a : V × V) : M V := pdStop a.1 a.2
theorem pdStop_law : PdStopL pdStopA := obeys fun _ _ _ _ => pdStop_iff
def psW (r : A) : World := ckW [("remove", o 5), ("__exit__", o 6)] [(.obj 5, r), (.obj 6, no)]
theorem pdStop_wrong {p} (r) (d : look clNs (p (me1, .obj 2) (psW r) ab) ≠ look clNs (pdStopA (me1, .obj 2) (psW r) ab)) : ¬PdStopL p := not_obeys (f := pdStopA) (fun _ _ _ _ => pdStop_iff) clNs _ _ ab d
/-- A patch that is not active is left all the same. -/
theorem pdStop_wrong1 : ¬PdStopL (fun a => do let _ ← quiet (meth a.2 "remove" [a.1]) "ValueError"; meth a.1 "__exit__" [.none, .none, .none]) := pdStop_wrong (.error (builtinX "ValueError" [])) (by decide +kernel)
/-- An error for a patch that is not active -/
theorem pdStop_wrong2 : ¬PdStopL (fun a => do let _ ← meth a.2 "remove" [a.1]; meth a.1 "__exit__" [.none, .none, .none]) := pdStop_wrong (.error (builtinX "ValueError" [])) (by decide +kernel)
theorem pdStop_wrong3 : ¬PdStopL (fun a => lost (pdStopA a)) := pdStop_wrong ok (by decide +kernel)

/-! ### _clear_dict, _patch_stopall -/
def ClearDictL (p : V → M V) : Prop := Obeys ClearDictAt p
theorem clearDict_law : ClearDictL clearDict := obeys fun _ _ _ _ => clearDict_iff
def cdW (c : A) : World := ckW [("clear", c)] [] [("iter", .ok (listV [st "a", st "b"]))]
theorem clearDict_wrong {p} (c) (d : look clNs (p me1 (cdW c) ab) ≠ look clNs (clearDict me1 (cdW c) ab)) : ¬ClearDictL p := not_obeys (f := clearDict) (fun _ _ _ _ => clearDict_iff) clNs _ _ ab d
theorem clearDict_wrong1 : ¬ClearDictL (fun a => lost (meth a "clear")) := clearDict_wrong (.error AE) (by decide +kernel)
/-- Each exception of clear() leads to the keys. -/
theorem clearDict_wrong2 : ¬ClearDictL (fun a => tryX (lost (meth a "clear")) ["Exception"] fun _ => do droppedKeys a (← iterM a)) := clearDict_wrong (.error TE) (by decide +kernel)
/-- Only the first key goes. -/
theorem clearDict_wrong3 : ¬ClearDictL (fun a => tryX (lost (meth a "clear")) ["AttributeError"] fun _ => do droppedKeys a ((← iterM a).take 1)) := clearDict_wrong (.error AE) (by decide +kernel)
def StopEachL (p : V → Nat → World → S → Option (R V)) : Prop := ∀ a, LoopFrom (StopStepAt a) none (p a)
def stopEach (a : V) (n : Nat) : World → S → Option (R V) := loopM (stopStep a) n none
theorem stopEach_law : StopEachL stopEach := fun _ => loop_from stopStep_iff _
/-- Two patches; the method stop of the first gives a. -/
def saW (a : A := o 9) : World := ⟨fun c s => (if c.fn = cs "next" then (if s.log.length ≤ 2 then o 3 else if s.log.length ≤ 5 then o 4 else .error (builtinX "StopIteration" [])) else if c.args = [.obj 3, st "stop"] then a else o 9, s.attrs), fun _ _ => ([], none)⟩
theorem stopEach_wrong {p : V → Nat → World → S → Option (R V)} (w) (d : (seen clNs (p me1 5 w ab)).isSome = true ∧ (seen clNs (stopEach me1 5 w ab)).isSome = true ∧ seen clNs (p me1 5 w ab) ≠ seen clNs (stopEach me1 5 w ab)) : ¬StopEachL p := fun L =>
  loop_wrong (p := fun n _ => p me1 n) stopStep_iff clNs 5 none w ab d (L me1)
/-- The first patch is the first to go. -/
theorem stopEach_wrong1 : ¬StopEachL (fun a n w s => (stopEach a n w s).map fun r => (r.1, { r.2 with log := r.2.log.filter fun c => c.fn ≠ cs "reversed" })) := stopEach_wrong saW (by decide +kernel)
/-- Only one patch is stopped. -/
theorem stopEach_wrong2 : ¬StopEachL (fun a => always (do let i ← call "reversed" [a]; let p ← call "next" [i]; lost (meth p "stop"))) := stopEach_wrong saW (by decide +kernel)
/-- An exception of one stop() does not keep the others from being stopped. -/
theorem stopEach_wrong3 : ¬StopEachL (fun a => always (do let i ← call "reversed" [a]; let p ← call "next" [i]; quiet (meth p "stop"))) := stopEach_wrong (saW (.error AE)) (by decide +kernel)

/-! ### What the entries say -/
def DictMakeHere : Prop := PdInitL pdInitA ∧ PdCallL pdCallA ∧ (WrapItL syncName (wrapItA syncName) ∧ InnerL innerA) ∧ (WrapItL asyncName (wrapItA asyncName) ∧ InnerAsyncL innerAsyncA) ∧ PdClassL pdClassA
theorem dictMakeHere : DictMakeHere := ⟨pdInit_law, pdCall_law, ⟨wrapIt_law, inner_law⟩, ⟨wrapIt_law, innerAsync_law⟩, pdClass_law⟩
def DictUseHere : Prop := PdEnterL pdEnter ∧ PdPatchL pdPatch ∧ PdUnpatchL pdUnpatch ∧ PdExitL pdExitA ∧ PdStartL pdStartA ∧ PdStopL pdStopA ∧ ClearDictL clearDict ∧ StopEachL stopEach
theorem dictUseHere : DictUseHere := ⟨pdEnter_law, pdPatch_law, pdUnpatch_law, pdExit_law, pdStart_law, pdStop_law, clearDict_law, stopEach_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
