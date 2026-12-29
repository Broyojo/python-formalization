import PyLean.TextLibs.Ut.Log
import PyLean.TextLibs.Ut.UtilLists

/-! Lib/unittest/result.py, CPython 3.15.2, with its laws. `c` is the name of the class of self; sys.stdout and sys.stderr are attributes of the state under these names. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Small steps -/
/-- A step of a proof that the kernel checks as a rewriting, not by computing the state -/
theorem then_set {β : Type} {n v} {w : World} {s} {k : Unit → S → R β} : Then (set n v w s) k = k () (s.put [(cs n, v)]) := Eq.trans rfl rfl
theorem then_puts {β : Type} {l} {w : World} {s} {k : Unit → S → R β} : Then (puts l w s) k = k () (s.put l) := Eq.trans rfl rfl
/-- The name of an object that a function made, or that was given one -/
def nameOf : V → Option (Int × Int) | .dict (.cons (.int i) (.cons (.int k) (.cons _ .nil))) => some (i, k) | _ => none
/-- `d.append(v)`, where d is what the attribute n held a moment ago. If it holds this list still, v is at the end of it; if it holds another one now, this one stays as it is. -/
def appendBack (n : String) (d v : V) : M Unit := do
  let _ ← listU d
  match (← attr (cs n)) with
  | some e => do if nameOf e = nameOf d then do let l ← listU e; setIn n (V.list (l ++ [v])) else return ()
  | none => return ()
def AppendBack {β : Type} (n : String) (d v : V) (s : S) (y : R β) (K : S → Prop) : Prop := IsList d s y fun _ =>
  (∀ e, s.attrs (cs n) = some e → (nameOf e = nameOf d → IsList e s y fun l => K (s.putIn (cs n) (V.list (l ++ [v])))) ∧ (¬nameOf e = nameOf d → K s)) ∧ (s.attrs (cs n) = none → K s)
theorem appendBack_iff {β : Type} {n d v w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : AppendBack n d v s y K ↔ y = Then (appendBack n d v w s) k := by
  unfold AppendBack appendBack; rw [bind_run, then_then]; refine list_iff fun _ => ?_
  rw [opt_iff, bind_run, then_then, attr_run, then_ok]
  cases s.attrs (cs n) with
  | none => exact h _
  | some e => dsimp only; rw [ite_run, then_ite]; refine if_iff ?_ (h _); rw [bind_run, then_then]; exact list_iff fun _ => h _
/-- An attribute of a module that is not there -/
def noModAttr (m n : String) : X := builtinX "AttributeError" [] (cs "module '" ++ (cs m ++ (cs "' has no attribute '" ++ (cs n ++ cs "'"))))
def sysM (n : String) : M V := heldM ("sys." ++ n) (noModAttr "sys" n)
def SysAt {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Held s ("sys." ++ n) (noModAttr "sys" n) y K
theorem sys_iff {β : Type} {s : S} {n w} {y : R β} {K} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : SysAt s n y K ↔ y = Then (sysM n w s) k := held_iff h
/-- `o.f(*args)` for an answer of any kind -/
def meth (o : V) (n : String) (args : List V := []) : M V := do callV (← readP o n) args
def Meth {β : Type} (o : V) (n : String) (args : List V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ReadP o n w s y fun f s => Called f args [] w s y K
theorem meth_iff {β : Type} {o n a w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Meth o n a w s y K ↔ y = Then (meth o n a w s) k := by unfold Meth meth; rw [bind_run, then_then]; exact readP_iff fun _ _ => called_iff h
/-- `n += 1` for an attribute: an int, a bool, or an error; another object is asked for its sum. -/
def plusX (v : V) : X := match v with | .str _ => typeX (cs "can only concatenate str (not \"int\") to str") | v => typeX (cs "unsupported operand type(s) for +=: '" ++ (typeName v ++ cs "' and 'int'"))
def plusOne (v : V) : M V := match numOf v with | some i => return .int (i + 1) | none => if plain v = true then raise (plusX v) else call "+" [v, .int 1]
def PlusOne {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ i, numOf v = some i → K (.int (i + 1)) s) ∧ (numOf v = none → (plain v = true → y = (.error (plusX v), s)) ∧ (¬plain v = true → On (w.ask "+" [v, .int 1] s) y K))
theorem plusOne_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PlusOne v w s y K ↔ y = Then (plusOne v w s) k := by
  unfold PlusOne plusOne; rw [opt_iff]; cases numOf v with
  | some i => exact h _ _
  | none => dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
def nl : T := [10]
/-- t with a line feed at its end -/
def ended (t : T) : T := if t.getLast? = some 10 then t else t ++ nl
def Ended (t r : T) : Prop := ((∃ i, t = i ++ nl) → r = t) ∧ (¬(∃ i, t = i ++ nl) → r = t ++ nl)
theorem ended_iff {t r} : Ended t r ↔ r = ended t := by
  have e : (∃ i, t = i ++ nl) ↔ t.getLast? = some 10 := by rw [List.getLast?_eq_some_iff]; rfl
  unfold Ended ended; rw [e]; split
  · next h => exact ⟨fun l => l.1 h, fun l => ⟨fun _ => l, fun q => absurd h q⟩⟩
  · next h => exact ⟨fun l => l.2 h, fun l => ⟨fun q => absurd q h, fun _ => l⟩⟩
/-- `sys.<n>.getvalue()`, a text -/
def getvalue (n : String) : M T := do text (← meth (← sysM n) "getvalue")
def Getvalue {β : Type} (n : String) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := SysAt s n y fun o => Meth o "getvalue" [] w s y fun v s => IsText v s y fun t => K t s
theorem getvalue_iff {β : Type} {n w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Getvalue n w s y K ↔ y = Then (getvalue n w s) k := by
  unfold Getvalue getvalue; simp only [bind_run, then_then]; exact sys_iff fun _ => meth_iff fun _ _ => isText_iff fun _ => h _ _
macro "utr" : tactic => `(tactic| (simp only [bind_run, ite_run, ask_run, then_set, setIn_run, newM_run, puts, pure_run, raise_run, try_run, then_then, then_ite, then_else, then_ok, then_error, st, cls, me]; repeat' first
  | with_reducible exact readP_end
  | with_reducible exact call_end
  | with_reducible exact called_end
  | with_reducible refine self_iff fun _ => ?_
  | with_reducible refine sys_iff fun _ => ?_
  | with_reducible refine len_iff fun _ _ => ?_
  | with_reducible refine appendTo_iff fun _ => ?_
  | with_reducible refine appendBack_iff fun _ => ?_
  | with_reducible refine getvalue_iff fun _ _ => ?_
  | with_reducible refine plusOne_iff fun _ _ => ?_
  | with_reducible refine meth_iff fun _ _ => ?_
  | with_reducible refine orClass_iff fun _ => ?_
  | with_reducible refine iter_iff fun _ _ => ?_
  | with_reducible refine in_iff fun _ _ => ?_
  | with_reducible refine isNumT_iff fun _ => ?_
  | ut1))

/-! ### failfast (:12-18) -/
/-- The function inner of `failfast(method)`, as it is given to functools.wraps -/
def innerOf (method : V) : V := V.list [cls "failfast.<locals>.inner", method]
def failfastU (method : V) : M V := do let d ← call "functools.wraps" [method]; callV d [innerOf method]
def FailfastAt (method : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "functools.wraps" [method] s) y fun d s => Called d [innerOf method] [] w s y fun v s => y = (.ok v, s)
theorem failfastU_iff {m w s y} : FailfastAt m w s y ↔ y = failfastU m w s := by unfold FailfastAt failfastU; utr
/-- `if getattr(self, 'failfast', False): self.stop()` -/
def stopFirst : M Unit := do if (← truthM (← orClass "self.failfast" (.bool false))) = true then do let _ ← call "self.stop"; return () else return ()
def StopFirst {β : Type} (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := OrClass s "self.failfast" (.bool false) fun f => Truth f w s y fun b s => (b = true → On (w.ask "self.stop" [] s) y fun _ s => K s) ∧ (¬b = true → K s)
theorem stopFirst_iff {β : Type} {w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : StopFirst w s y K ↔ y = Then (stopFirst w s) k := by
  unfold StopFirst stopFirst; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
  exact orClass_iff fun _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => h _) (h _)
def innerRun (method : V) (args : List V) (kw : Names) : M V := do stopFirst; callV method (me :: args) kw
def InnerRunAt (method : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := StopFirst w s y fun s => Called method (me :: args) kw w s y fun v s => y = (.ok v, s)
theorem innerRun_iff {m a k w s y} : InnerRunAt m a k w s y ↔ y = innerRun m a k w s := by unfold InnerRunAt innerRun; rw [bind_run]; refine stopFirst_iff fun _ => called_end

/-! ### The object, and its output (:35-109, 181-183) -/
/-- stream, descriptions and verbosity are not looked at. -/
def resultInit (_ : Option V × Option V × Option V) : M V := do
  let f ← newM 0 .nil; let e ← newM 1 .nil; let k ← newM 2 .nil; let x ← newM 3 .nil; let u ← newM 4 .nil; let d ← newM 5 .nil
  puts [(cs "self.failfast", .bool false), (cs "self.failures", f), (cs "self.errors", e), (cs "self.testsRun", .int 0), (cs "self.skipped", k), (cs "self.expectedFailures", x), (cs "self.unexpectedSuccesses", u), (cs "self.collectedDurations", d),
    (cs "self.shouldStop", .bool false), (cs "self.buffer", .bool false), (cs "self.tb_locals", .bool false), (cs "self._stdout_buffer", .none), (cs "self._stderr_buffer", .none)]
  set "self._original_stdout" (← sysM "stdout")
  set "self._original_stderr" (← sysM "stderr")
  set "self._mirrorOutput" (.bool false)
  return .none
def ResultInitAt (_ : Option V × Option V × Option V) (_ : World) (s : S) (y : R V) : Prop :=
  let s := s.put [(cs "self.failfast", .bool false), (cs "self.failures", newV s 0 .nil), (cs "self.errors", newV s 1 .nil), (cs "self.testsRun", .int 0), (cs "self.skipped", newV s 2 .nil), (cs "self.expectedFailures", newV s 3 .nil), (cs "self.unexpectedSuccesses", newV s 4 .nil), (cs "self.collectedDurations", newV s 5 .nil),
    (cs "self.shouldStop", .bool false), (cs "self.buffer", .bool false), (cs "self.tb_locals", .bool false), (cs "self._stdout_buffer", .none), (cs "self._stderr_buffer", .none)]
  SysAt s "stdout" y fun o => SysAt (s.put [(cs "self._original_stdout", o)]) "stderr" y fun e => y = (.ok .none, ((s.put [(cs "self._original_stdout", o)]).put [(cs "self._original_stderr", e)]).put [(cs "self._mirrorOutput", .bool false)])
theorem resultInit_iff {a w s y} : ResultInitAt a w s y ↔ y = resultInit a w s := by
  unfold ResultInitAt resultInit
  iterate 6 rw [bind_run, newM_run, then_ok]
  rw [bind_run, then_puts, bind_run]; refine sys_iff fun _ => ?_
  rw [bind_run, then_set, bind_run]; refine sys_iff fun _ => ?_
  rw [bind_run, then_set, bind_run, then_set, pure_run]
def startTest (c : T) (_test : V) : M V := do
  set "self.testsRun" (← plusOne (← sf c "testsRun"))
  set "self._mirrorOutput" (.bool false)
  let _ ← call "self._setupStdout"
  return .none
def StartTestAt (c : T) (_test : V) (w : World) (s : S) (y : R V) : Prop := Self s c "testsRun" y fun n => PlusOne n w s y fun n s => On (w.ask "self._setupStdout" [] ((s.put [(cs "self.testsRun", n)]).put [(cs "self._mirrorOutput", .bool false)])) y fun _ s => y = (.ok .none, s)
theorem startTest_iff {c t w s y} : StartTestAt c t w s y ↔ y = startTest c t w s := by unfold StartTestAt startTest; utr
/-- `sys.<n> = self.<v>` -/
def sysFrom (c : T) (n v : String) : M Unit := do set ("sys." ++ n) (← sf c v)
def setupStdout (c : T) : M V := do
  if (← truthM (← sf c "buffer")) = true then do
    if (← sf c "_stderr_buffer") = .none then do
      set "self._stderr_buffer" (← call "io.StringIO")
      set "self._stdout_buffer" (← call "io.StringIO")
      set "sys.stdout" (← sf c "_stdout_buffer")
      set "sys.stderr" (← sf c "_stderr_buffer")
      return .none
    else do
      set "sys.stdout" (← sf c "_stdout_buffer")
      set "sys.stderr" (← sf c "_stderr_buffer")
      return .none
  else return .none
def SetupStdoutAt (c : T) (w : World) (s : S) (y : R V) : Prop :=
  let Use (s : S) : Prop := Self s c "_stdout_buffer" y fun o => Self (s.put [(cs "sys.stdout", o)]) c "_stderr_buffer" y fun e => y = (.ok .none, (s.put [(cs "sys.stdout", o)]).put [(cs "sys.stderr", e)])
  Self s c "buffer" y fun b => Truth b w s y fun b s => (b = true → Self s c "_stderr_buffer" y fun e =>
    (e = .none → On (w.ask "io.StringIO" [] s) y fun e s => On (w.ask "io.StringIO" [] (s.put [(cs "self._stderr_buffer", e)])) y fun o s => Use (s.put [(cs "self._stdout_buffer", o)])) ∧ (¬e = .none → Use s)) ∧ (¬b = true → y = (.ok .none, s))
theorem setupStdout_iff {c w s y} : SetupStdoutAt c w s y ↔ y = setupStdout c w s := by unfold SetupStdoutAt setupStdout; utr
def stopTest (_test : V) : M V := do let _ ← call "self._restoreStdout"; set "self._mirrorOutput" (.bool false); return .none
def StopTestAt (_test : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._restoreStdout" [] s) y fun _ s => y = (.ok .none, s.put [(cs "self._mirrorOutput", .bool false)])
theorem stopTest_iff {t w s y} : StopTestAt t w s y ↔ y = stopTest t w s := by unfold StopTestAt stopTest; utr
/-- `if t: ... self.<n>.write(line % t)`, t with a line feed at its end -/
def writeTo (c : T) (n line : String) (t : T) : M Unit := do if t ≠ [] then do let o ← sf c n; let _ ← meth o "write" [.str (cs line ++ ended t)]; return () else return ()
def WriteTo {β : Type} (c : T) (n line : String) (t : T) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := (t ≠ [] → Self s c n y fun o => ∀ r, Ended t r → Meth o "write" [.str (cs line ++ r)] w s y fun _ s => K s) ∧ (¬t ≠ [] → K s)
theorem writeTo_iff {β : Type} {c n l t w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : WriteTo c n l t w s y K ↔ y = Then (writeTo c n l t w s) k := by
  unfold WriteTo writeTo; simp only [ite_run, then_ite, bind_run, then_then, pure_run, then_ok]
  exact if_iff (self_iff fun _ => (one_iff fun _ => ended_iff).trans (meth_iff fun _ _ => h _)) (h _)
/-- `self.<n>.seek(0); self.<n>.truncate()` -/
def rewind (c : T) (n : String) : M Unit := do let b ← sf c n; let _ ← meth b "seek" [.int 0]; let b ← sf c n; let _ ← meth b "truncate"; return ()
def Rewind {β : Type} (c : T) (n : String) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Self s c n y fun b => Meth b "seek" [.int 0] w s y fun _ s => Self s c n y fun b => Meth b "truncate" [] w s y fun _ s => K s
theorem rewind_iff {β : Type} {c n w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Rewind c n w s y K ↔ y = Then (rewind c n w s) k := by
  unfold Rewind rewind; simp only [bind_run, then_then, pure_run, then_ok]; exact self_iff fun _ => meth_iff fun _ _ => self_iff fun _ => meth_iff fun _ _ => h _
def outLine : String := "\nStdout:\n"
def errLine : String := "\nStderr:\n"
def restoreRest (c : T) : M V := do
  set "sys.stdout" (← sf c "_original_stdout")
  set "sys.stderr" (← sf c "_original_stderr")
  rewind c "_stdout_buffer"
  rewind c "_stderr_buffer"
  return .none
def restoreStdout (c : T) : M V := do
  if (← truthM (← sf c "buffer")) = true then do
    if (← truthM (← sf c "_mirrorOutput")) = true then do
      let o ← getvalue "stdout"
      let e ← getvalue "stderr"
      writeTo c "_original_stdout" outLine o
      writeTo c "_original_stderr" errLine e
      restoreRest c
    else restoreRest c
  else return .none
def RestoreRest (c : T) (w : World) (y : R V) (s : S) : Prop := Self s c "_original_stdout" y fun o => Self (s.put [(cs "sys.stdout", o)]) c "_original_stderr" y fun e => Rewind c "_stdout_buffer" w ((s.put [(cs "sys.stdout", o)]).put [(cs "sys.stderr", e)]) y fun s => Rewind c "_stderr_buffer" w s y fun s => y = (.ok .none, s)
theorem restoreRest_iff {c w s y} : RestoreRest c w y s ↔ y = restoreRest c w s := by
  unfold RestoreRest restoreRest; simp only [bind_run, then_set, pure_run]; refine self_iff fun _ => ?_; refine self_iff fun _ => ?_; refine rewind_iff fun _ => ?_; refine rewind_iff fun _ => ?_; with_reducible exact Iff.rfl
def RestoreStdoutAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "buffer" y fun b => Truth b w s y fun b s => (b = true → Self s c "_mirrorOutput" y fun m => Truth m w s y fun m s =>
  (m = true → Getvalue "stdout" w s y fun o s => Getvalue "stderr" w s y fun e s => WriteTo c "_original_stdout" outLine o w s y fun s => WriteTo c "_original_stderr" errLine e w s y (RestoreRest c w y)) ∧ (¬m = true → RestoreRest c w y s)) ∧ (¬b = true → y = (.ok .none, s))
theorem restoreStdout_iff {c w s y} : RestoreStdoutAt c w s y ↔ y = restoreStdout c w s := by
  unfold RestoreStdoutAt restoreStdout; simp only [bind_run, ite_run, pure_run]
  exact self_iff fun _ => truth_iff fun _ _ => if_iff (self_iff fun _ => truth_iff fun _ _ => if_iff (getvalue_iff fun _ _ => getvalue_iff fun _ _ => writeTo_iff fun _ => writeTo_iff fun _ => restoreRest_iff) restoreRest_iff) Iff.rfl
def stopU : M V := do set "self.shouldStop" (.bool true); return .none
def StopAt (_ : Unit) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s.put [(cs "self.shouldStop", .bool true)])
theorem stopU_iff {u w s y} : StopAt u w s y ↔ y = stopU w s := Iff.rfl

/-! ### What is added (:111-179) -/
/-- `self.<n>.append((test, self._exc_info_to_string(err, test)))`: the list is taken before the text is made. -/
def addText (c : T) (n : String) (who err test : V) : M Unit := do
  let l ← sf c n
  let t ← call "self._exc_info_to_string" [err, test]
  appendBack ("self." ++ n) l (V.list [who, t])
def AddText {β : Type} (c : T) (n : String) (who err test : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Self s c n y fun l => On (w.ask "self._exc_info_to_string" [err, test] s) y fun t s => AppendBack ("self." ++ n) l (V.list [who, t]) s y K
theorem addText_iff {β : Type} {c n x e t w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : AddText c n x e t w s y K ↔ y = Then (addText c n x e t w s) k := by
  unfold AddText addText; simp only [bind_run, then_then]; exact self_iff fun _ => on_iff fun _ _ => appendBack_iff h
/-- The value and state of an answer None, with _mirrorOutput True -/
def mirrored (s : S) : R V := (.ok .none, s.put [(cs "self._mirrorOutput", .bool true)])
def addTo (n : String) (c : T) (test err : V) : M V := do stopFirst; addText c n test err test; set "self._mirrorOutput" (.bool true); return .none
def addErrorR := addTo "errors"
def addFailureR := addTo "failures"
def AddToAt (n : String) (c : T) (test err : V) (w : World) (s : S) (y : R V) : Prop := StopFirst w s y fun s => AddText c n test err test w s y fun s => y = mirrored s
theorem addTo_iff {n c t e w s y} : AddToAt n c t e w s y ↔ y = addTo n c t e w s := by unfold AddToAt addTo; simp only [bind_run]; exact stopFirst_iff fun _ => addText_iff fun _ => Iff.rfl
/-- What `v[0]` is looked for in: the kind for the text of the error, and the members; or the pairs of a dict -/
inductive Zero | seq (kind : String) (l : List V) | pairs (l : List (V × V)) | other
def zeroOf (v : V) : Zero := match v with
  | .str t => .seq "string" (t.map fun c => .str [c])
  | .nil => .seq "tuple" []
  | .cons a b => .seq "tuple" (a :: (b.members.getD []))
  | v => match inner v with
    | .dict l => match l.members.bind fun l => l.mapM fun p => match p with | .cons k (.cons x .nil) => some (k, x) | _ => none with | some l => .pairs l | none => .other
    | l => match l.members with | some l => .seq "list" l | none => .other
def noFirst (kind : String) : X := builtinX "IndexError" ["LookupError"] (cs kind ++ cs " index out of range")
def noZero : X := builtinX "KeyError" ["LookupError"] (cs "0")
/-- An object is asked whether it is equal to another; None, a bool, an int, a text, a tuple are not. -/
def asked (v : V) : Bool := match v with | .obj _ | .meth _ => true | _ => false
/-- K holds of the first member of l for which p is true; N when there is none -/
def FirstIn {α : Type} (p : α → Bool) (l : List α) (K : α → Prop) (N : Prop) : Prop := (∀ a x b, l = a ++ x :: b → p x = true → (∀ q ∈ a, ¬p q = true) → K x) ∧ ((∀ x ∈ l, ¬p x = true) → N)
theorem firstIn_iff {α : Type} {p : α → Bool} {l : List α} {K : α → Prop} {N : Prop} : FirstIn p l K N ↔ (match l.find? p with | some x => K x | none => N) := by
  unfold FirstIn; cases e : l.find? p with
  | none => have e := List.find?_eq_none.1 e; exact ⟨fun k => k.2 e, fun k => ⟨fun a x b q z _ => absurd z (e x (by rw [q]; simp)), fun _ => k⟩⟩
  | some x =>
    obtain ⟨z, a, b, q, n⟩ := List.find?_eq_some_iff_append.1 e
    refine ⟨fun k => k.1 a x b q z fun r hr m => (by have := n r hr; rw [m] at this; cases this), fun k => ⟨fun a' x' b' q' z' n' => ?_, fun m => absurd z (m x (by rw [q]; simp))⟩⟩
    have : l.find? p = some x' := List.find?_eq_some_iff_append.2 ⟨z', a', b', q', fun r hr => by have := n' r hr; simpa using this⟩
    rw [e] at this; cases this; exact k
/-- The search for the key 0 stops at a key that is equal to it, and at an object. -/
def stops0 (p : V × V) : Bool := decide (numOf p.1 = some 0) || asked p.1
/-- `v[0]` -/
def firstU (v : V) : M V := match zeroOf v with
  | .seq _ (a :: _) => return a
  | .seq k [] => raise (noFirst k)
  | .pairs l => match l.find? stops0 with | some p => if numOf p.1 = some 0 then return p.2 else call "[]" [v, .int 0] | none => raise noZero
  | .other => if plain v = true then raise (noItemX v) else call "[]" [v, .int 0]
/-- The first member; in a dict the value of the key that is equal to 0. When an object comes before it among the keys, the outside is asked what the dict gives for 0; so is an object in the place of err. -/
def FirstU {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := match zeroOf v with
  | .seq _ (a :: _) => K a s
  | .seq k [] => y = (.error (noFirst k), s)
  | .pairs l => FirstIn stops0 l (fun p => (numOf p.1 = some 0 → K p.2 s) ∧ (¬numOf p.1 = some 0 → On (w.ask "[]" [v, .int 0] s) y K)) (y = (.error noZero, s))
  | .other => (plain v = true → y = (.error (noItemX v), s)) ∧ (¬plain v = true → On (w.ask "[]" [v, .int 0] s) y K)
theorem firstU_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FirstU v w s y K ↔ y = Then (firstU v w s) k := by
  unfold FirstU firstU
  cases zeroOf v with
  | seq n l => cases l with | nil => exact Iff.rfl | cons a l => exact h _ _
  | other => dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
  | pairs l =>
    dsimp only; rw [firstIn_iff]
    cases l.find? stops0 with
    | none => exact Iff.rfl
    | some p => dsimp only; rw [ite_run, then_ite]; exact if_iff (h _ _) (on_iff h)
def addSubTestR (c : T) (test subtest err : V) : M V := do
  if err ≠ .none then do
    stopFirst
    let e ← firstU err
    let f ← readP test "failureException"
    if (← truthM (← call "issubclass" [e, f])) = true then do addText c "failures" subtest err test; set "self._mirrorOutput" (.bool true); return .none
    else do addText c "errors" subtest err test; set "self._mirrorOutput" (.bool true); return .none
  else return .none
def AddSubTestAt (c : T) (test subtest err : V) (w : World) (s : S) (y : R V) : Prop := (err ≠ .none → StopFirst w s y fun s => FirstU err w s y fun e s => ReadP test "failureException" w s y fun f s => On (w.ask "issubclass" [e, f] s) y fun r s => Truth r w s y fun b s =>
  (b = true → AddText c "failures" subtest err test w s y fun s => y = mirrored s) ∧ (¬b = true → AddText c "errors" subtest err test w s y fun s => y = mirrored s)) ∧ (¬err ≠ .none → y = (.ok .none, s))
theorem addSubTestR_iff {c t u e w s y} : AddSubTestAt c t u e w s y ↔ y = addSubTestR c t u e w s := by
  unfold AddSubTestAt addSubTestR; simp only [bind_run, ite_run]
  refine if_iff (stopFirst_iff fun _ => firstU_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => truth_iff fun _ _ => if_iff ?_ ?_) Iff.rfl <;> exact addText_iff fun _ => Iff.rfl
def addSkipR (c : T) (test reason : V) : M V := do appendTo "self.skipped" (noField c "skipped") (V.list [test, reason]); return .none
def AddSkipAt (c : T) (test reason : V) (w : World) (s : S) (y : R V) : Prop := AppendTo "self.skipped" (noField c "skipped") (V.list [test, reason]) w s y fun s => y = (.ok .none, s)
theorem addSkipR_iff {c t r w s y} : AddSkipAt c t r w s y ↔ y = addSkipR c t r w s := by unfold AddSkipAt addSkipR; utr
def addExpectedR (c : T) (test err : V) : M V := do addText c "expectedFailures" test err test; return .none
def AddExpectedAt (c : T) (test err : V) (w : World) (s : S) (y : R V) : Prop := AddText c "expectedFailures" test err test w s y fun s => y = (.ok .none, s)
theorem addExpectedR_iff {c t r w s y} : AddExpectedAt c t r w s y ↔ y = addExpectedR c t r w s := by unfold AddExpectedAt addExpectedR; rw [bind_run]; exact addText_iff fun _ => Iff.rfl
def addUnexpectedR (c : T) (test : V) : M V := do stopFirst; appendTo "self.unexpectedSuccesses" (noField c "unexpectedSuccesses") test; return .none
def AddUnexpectedAt (c : T) (test : V) (w : World) (s : S) (y : R V) : Prop := StopFirst w s y fun s => AppendTo "self.unexpectedSuccesses" (noField c "unexpectedSuccesses") test w s y fun s => y = (.ok .none, s)
theorem addUnexpectedR_iff {c t w s y} : AddUnexpectedAt c t w s y ↔ y = addUnexpectedR c t w s := by unfold AddUnexpectedAt addUnexpectedR; rw [bind_run]; refine stopFirst_iff fun _ => ?_; utr
def addDurationR (test elapsed : V) : M V := do
  match ← attr (cs "self.collectedDurations") with
  | some l => do let t ← strM test; appendBack "self.collectedDurations" l (V.list [.str t, elapsed]); return .none
  | none => return .none
def AddDurationRAt (test elapsed : V) (w : World) (s : S) (y : R V) : Prop := (∀ l, s.attrs (cs "self.collectedDurations") = some l → Str test w s y fun t s => AppendBack "self.collectedDurations" l (V.list [.str t, elapsed]) s y fun s => y = (.ok .none, s)) ∧ (s.attrs (cs "self.collectedDurations") = none → y = (.ok .none, s))
theorem addDurationR_iff {t e w s y} : AddDurationRAt t e w s y ↔ y = addDurationR t e w s := by
  unfold AddDurationRAt addDurationR; rw [opt_iff, bind_run, attr_run, then_ok]; cases s.attrs (cs "self.collectedDurations") with
  | none => exact Iff.rfl
  | some l => dsimp only; utr
def wasSuccessful (c : T) : M V := do
  let f ← lenM (← sf c "failures")
  let e ← lenM (← sf c "errors")
  if f = e ∧ e = 0 then do
    match ← attr (cs "self.unexpectedSuccesses") with
    | some l => do return .bool (decide ((← lenM l) = 0))
    | none => return .bool true
  else return .bool false
/-- True when there are no failures, no errors and, if they are kept, no unexpected successes; these are only looked at when the others are empty. -/
def WasSuccessfulAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "failures" y fun f => Len f w s y fun f s => Self s c "errors" y fun e => Len e w s y fun e s =>
  (f = 0 ∧ e = 0 → (∀ l, s.attrs (cs "self.unexpectedSuccesses") = some l → Len l w s y fun u s => (u = 0 → y = (.ok (.bool true), s)) ∧ (¬u = 0 → y = (.ok (.bool false), s))) ∧ (s.attrs (cs "self.unexpectedSuccesses") = none → y = (.ok (.bool true), s))) ∧ (¬(f = 0 ∧ e = 0) → y = (.ok (.bool false), s))
theorem bool_ans {p : Prop} [Decidable p] {s : S} {y : R V} : ((p → y = (.ok (.bool true), s)) ∧ (¬p → y = (.ok (.bool false), s))) ↔ y = (.ok (.bool (decide p)), s) := by
  by_cases h : p <;> simp [h]
theorem wasSuccessful_iff {c w s y} : WasSuccessfulAt c w s y ↔ y = wasSuccessful c w s := by
  unfold WasSuccessfulAt wasSuccessful; simp only [bind_run, ite_run, pure_run]
  refine self_iff fun _ => len_iff fun f _ => self_iff fun _ => len_iff fun e s => ?_
  rw [show (f = 0 ∧ e = 0) ↔ (f = e ∧ e = 0) from ⟨fun h => ⟨h.1.trans h.2.symm, h.2⟩, fun h => ⟨h.1.trans h.2, h.2⟩⟩]
  refine if_iff ?_ Iff.rfl
  rw [opt_iff, attr_run, then_ok]; cases s.attrs (cs "self.unexpectedSuccesses") with
  | none => exact Iff.rfl
  | some l => dsimp only; rw [bind_run]; exact len_iff fun u s => bool_ans
end PyLean.TextLibs.Pdb.Out.Dt.Ut
