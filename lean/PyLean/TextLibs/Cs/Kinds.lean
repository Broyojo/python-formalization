import PyLean.TextLibs.Cs.Proxy

/-! Lib/multiprocessing/managers.py:1016-1250: Namespace, Value, Array and the proxy types of SyncManager -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)

macro_rules | `(tactic| cz1) => `(tactic| with_reducible refine step_iff (fun _ h => subAt_iff h) fun _ _ => ?_)

/-! ### Namespace, Value and Array -/
/-- A text that begins with '_' -/
def hidden : V → Bool | .str (95 :: _) => true | _ => false

/-- Namespace.__init__ (:1017-1018); a is self and kwds. -/
def spaceInit (a : V × Names) : L V := do let n ← lift nowM; let d ← rd a.1 "__dict__"; let _ ← me d "update" [dictAt n a.2] []; return V.none
def SpaceInitAt (a : V × Names) (w : World) (s : S) (y : R V) : Prop := NowAt s y fun n s => ReadP a.1 "__dict__" w s y fun d s => MethK d "update" [dictAt n a.2] [] w s y fun _ s => y = (.ok V.none, s)
theorem spaceInit_iff {a w s y} : SpaceInitAt a w s y ↔ Gives (spaceInit a) w s y := by unfold SpaceInitAt spaceInit; cz

/-- The text of one attribute (:1024) -/
def spaceKeep (l : List T) (n v : V) : L (List T) := do let t ← lift (strA n); let r ← lift (repA v); return (l ++ [t ++ (cs "=" ++ r)])
def SpaceKeepAt (l : List T) (n v : V) (w : World) (s : S) (y : R (List T)) : Prop := StrA n w s y fun t s => RepW w y .whole v s fun r s => y = (.ok (l ++ [t ++ (cs "=" ++ r)]), s)
theorem spaceKeep_iff {l n v w s y} : SpaceKeepAt l n v w s y ↔ Gives (spaceKeep l n v) w s y := by unfold SpaceKeepAt spaceKeep; cz

/-- One turn of the loop (:1022-1024) -/
def spaceOne (l : List T) (i : V) : L (List T) := do let p ← unpackL 2 i; if isText (p.getD 0 .none) = true then if hidden (p.getD 0 .none) = true then return l else spaceKeep l (p.getD 0 .none) (p.getD 1 .none) else do let b ← me (p.getD 0 .none) "startswith" [(.str (cs "_"))] []; do if (← is b) = true then return l else spaceKeep l (p.getD 0 .none) (p.getD 1 .none)
def SpaceOneAt (l : List T) (i : V) (w : World) (s : S) (y : R (List T)) : Prop := Unpacks 2 i w s y fun p s => (isText (p.getD 0 .none) = true → (hidden (p.getD 0 .none) = true → y = (.ok l, s)) ∧ (¬(hidden (p.getD 0 .none) = true) → SpaceKeepAt l (p.getD 0 .none) (p.getD 1 .none) w s y)) ∧ (¬(isText (p.getD 0 .none) = true) → MethK (p.getD 0 .none) "startswith" [(.str (cs "_"))] [] w s y fun b s => Truth b w s y fun b0 s => (b0 = true → y = (.ok l, s)) ∧ (¬b0 = true → SpaceKeepAt l (p.getD 0 .none) (p.getD 1 .none) w s y))
theorem spaceOne_iff {l i w s y} : SpaceOneAt l i w s y ↔ Gives (spaceOne l i) w s y := by unfold SpaceOneAt spaceOne; repeat' (first | cz1 | exact spaceKeep_iff | refine behind_iff (fun _ => spaceKeep_iff) fun _ _ => ?_)

/-- Namespace.__repr__ (:1019-1026) -/
def spaceRepr (o : V) : L V := do let d ← rd o "__dict__"; let m ← itemsL d; let l ← forL (V.list m) [] (fun l i => spaceOne l i); let q ← lift (sortK (l.map V.str)); let c ← rd o "__class__"; let n ← rd c "__name__"; let n ← lift (strA n); return (V.str (n ++ (cs "(" ++ (joinT (cs ", ") q ++ cs ")"))))
def SpaceReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__dict__" w s y fun d s => Behind (ItemsL d w s) y fun m s => For (V.list m) [] (fun l i s (z1 : R (List T)) => SpaceOneAt l i w s z1) w s y fun l s => SortK (l.map V.str) s y fun q s => ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => StrA n w s y fun n s => y = (.ok (V.str (n ++ (cs "(" ++ (joinT (cs ", ") q ++ cs ")")))), s)
theorem spaceRepr_iff {o w s y} : SpaceReprAt o w s y ↔ Gives (spaceRepr o) w s y := by unfold SpaceReprAt spaceRepr; repeat' (first | cz1 | exact itemsL_iff | exact spaceOne_iff | refine behind_iff (fun _ => itemsL_iff) fun _ _ => ?_ | refine behind_iff (fun _ => spaceOne_iff) fun _ _ => ?_)

/-- Value.__init__ (:1029-1031); a is self, typecode, value and lock, which is not looked at. -/
def valueInit (a : V × V × V × Option V) : L V := do let _ ← sets a.1 "_typecode" a.2.1; let _ ← sets a.1 "_value" a.2.2.1; return V.none
def ValueInitAt (a : V × V × V × Option V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_typecode" a.2.1 w s y fun s => Put a.1 "_value" a.2.2.1 w s y fun s => y = (.ok V.none, s)
theorem valueInit_iff {a w s y} : ValueInitAt a w s y ↔ Gives (valueInit a) w s y := by unfold ValueInitAt valueInit; cz

/-- Value.get (:1032-1033), which the property value reads too -/
def valueGet (o : V) : L V := do let v ← rd o "_value"; return v
def ValueGetAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_value" w s y fun v s => y = (.ok v, s)
theorem valueGet_iff {o w s y} : ValueGetAt o w s y ↔ Gives (valueGet o) w s y := by unfold ValueGetAt valueGet; cz

/-- Value.set (:1034-1035), which the property value uses too -/
def valueSet (a : V × V) : L V := do let _ ← sets a.1 "_value" a.2; return V.none
def ValueSetAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_value" a.2 w s y fun s => y = (.ok V.none, s)
theorem valueSet_iff {a w s y} : ValueSetAt a w s y ↔ Gives (valueSet a) w s y := by unfold ValueSetAt valueSet; cz

/-- Value.__repr__ (:1036-1037) -/
def valueRepr (o : V) : L V := do let t ← fn "type" [o] []; let n ← rd t "__name__"; let n ← lift (strA n); let c ← rd o "_typecode"; let c ← lift (repA c); let v ← rd o "_value"; let v ← lift (repA v); return (V.str (n ++ (cs "(" ++ (c ++ (cs ", " ++ (v ++ cs ")"))))))
def ValueReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s []) y fun t s => ReadP t "__name__" w s y fun n s => StrA n w s y fun n s => ReadP o "_typecode" w s y fun c s => RepW w y .whole c s fun c s => ReadP o "_value" w s y fun v s => RepW w y .whole v s fun v s => y = (.ok (V.str (n ++ (cs "(" ++ (c ++ (cs ", " ++ (v ++ cs ")")))))), s)
theorem valueRepr_iff {o w s y} : ValueReprAt o w s y ↔ Gives (valueRepr o) w s y := by unfold ValueReprAt valueRepr; cz

/-- Array (:1040-1041); a is typecode, sequence and lock, which is not looked at. -/
def arrayP (a : V × V × Option V) : L V := do let v ← fn "array.array" [a.1, a.2.1] []; return v
def ArrayPAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "array.array" [a.1, a.2.1] s []) y fun v s => y = (.ok v, s)
theorem arrayP_iff {a w s y} : ArrayPAt a w s y ↔ Gives (arrayP a) w s y := by unfold ArrayPAt arrayP; cz

/-! ### The proxies: each method is a call of self._callmethod(). -/

/-- `return self._callmethod(n)` -/
def askP (n : String) (o : V) : L V := do let v ← me o "_callmethod" [.str (cs n)] []; return v
def AskPAt (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_callmethod" [.str (cs n)] [] w s y fun v s => y = (.ok v, s)
theorem askP_iff {n o w s y} : AskPAt n o w s y ↔ Gives (askP n o) w s y := by unfold AskPAt askP; cz

/-- `return self._callmethod(n, args)`; a is self and args. -/
def sendP (n : String) (a : V × List V) : L V := do let v ← me a.1 "_callmethod" [.str (cs n), V.list a.2] []; return v
def SendPAt (n : String) (a : V × List V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_callmethod" [.str (cs n), V.list a.2] [] w s y fun v s => y = (.ok v, s)
theorem sendP_iff {n a w s y} : SendPAt n a w s y ↔ Gives (sendP n a) w s y := by unfold SendPAt sendP; cz

/-- `return self._callmethod(n, (t,))` with the default d for t; a is self and t. -/
def optP (n : String) (d : V) (a : V × Option V) : L V := do let t := dflt a.2 d; let v ← me a.1 "_callmethod" [.str (cs n), V.list [t]] []; return v
def OptPAt (n : String) (d : V) (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 d t → MethK a.1 "_callmethod" [.str (cs n), V.list [t]] [] w s y fun v s => y = (.ok v, s)
theorem optP_iff {n d a w s y} : OptPAt n d a w s y ↔ Gives (optP n d a) w s y := by unfold OptPAt optP; rw [one_iff fun _ => arg_iff]; cz

/-- A property of BarrierProxy -/
def readPx (n : String) (o : V) : L V := do let v ← me o "_callmethod" [(.str (cs "__getattribute__")), V.list [.str (cs n)]] []; return v
def ReadPxAt (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_callmethod" [(.str (cs "__getattribute__")), V.list [.str (cs n)]] [] w s y fun v s => y = (.ok v, s)
theorem readPx_iff {n o w s y} : ReadPxAt n o w s y ↔ Gives (readPx n o) w s y := by unfold ReadPxAt readPx; cz

/-- `self._callmethod(n, (value,)); return self`; a is self and value. -/
def inPlace (n : String) (a : V × V) : L V := do let _ ← me a.1 "_callmethod" [.str (cs n), V.list [a.2]] []; return a.1
def InPlaceAt (n : String) (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_callmethod" [.str (cs n), V.list [a.2]] [] w s y fun _ s => y = (.ok a.1, s)
theorem inPlace_iff {n a w s y} : InPlaceAt n a w s y ↔ Gives (inPlace n a) w s y := by unfold InPlaceAt inPlace; cz

/-- ValueProxy.set (:1157-1158) -/
def setVP (a : V × V) : L V := do let v ← me a.1 "_callmethod" [(.str (cs "set")), V.list [a.2]] []; return v
def SetVPAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_callmethod" [(.str (cs "set")), V.list [a.2]] [] w s y fun v s => y = (.ok v, s)
theorem setVP_iff {a w s y} : SetVPAt a w s y ↔ Gives (setVP a) w s y := by unfold SetVPAt setVP; cz

/-- IteratorProxy.__iter__ (:1049-1050) and PoolProxy.__enter__ (:1247-1248) -/
def selfP (o : V) : L V := do return o
def SelfPAt (o : V) (w : World) (s : S) (y : R V) : Prop := y = (.ok o, s)
theorem selfP_iff {o w s y} : SelfPAt o w s y ↔ Gives (selfP o) w s y := by unfold SelfPAt selfP; cz

/-- AcquirerProxy.acquire (:1063-1065); a is self, blocking and timeout. -/
def acquireP (a : V × Option V × Option V) : L V := do let b := dflt a.2.1 (.bool true); let t := dflt a.2.2 .none; if t = .none then do let v ← me a.1 "_callmethod" [(.str (cs "acquire")), V.list [b]] []; return v else do let v ← me a.1 "_callmethod" [(.str (cs "acquire")), V.list [b, t]] []; return v
def AcquirePAt (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.2.1 (.bool true) b → ∀ t, Arg a.2.2 .none t → (t = .none → MethK a.1 "_callmethod" [(.str (cs "acquire")), V.list [b]] [] w s y fun v s => y = (.ok v, s)) ∧ (¬(t = .none) → MethK a.1 "_callmethod" [(.str (cs "acquire")), V.list [b, t]] [] w s y fun v s => y = (.ok v, s))
theorem acquireP_iff {a w s y} : AcquirePAt a w s y ↔ Gives (acquireP a) w s y := by unfold AcquirePAt acquireP; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; cz

/-- AcquirerProxy.__exit__ (:1072-1073); a is self and the three arguments. -/
def leaveP (a : V × V × V × V) : L V := do let v ← me a.1 "_callmethod" [(.str (cs "release"))] []; return v
def LeavePAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_callmethod" [(.str (cs "release"))] [] w s y fun v s => y = (.ok v, s)
theorem leaveP_iff {a w s y} : LeavePAt a w s y ↔ Gives (leaveP a) w s y := by unfold LeavePAt leaveP; cz

/-- PoolProxy.__exit__ (:1249-1250) -/
def leavePool (a : V × V × V × V) : L V := do let _ ← me a.1 "terminate" [] []; return V.none
def LeavePoolAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "terminate" [] [] w s y fun _ s => y = (.ok V.none, s)
theorem leavePool_iff {a w s y} : LeavePoolAt a w s y ↔ Gives (leavePool a) w s y := by unfold LeavePoolAt leavePool; cz

/-- One turn of the loop (:1093-1099): r is result, p predicate and e endtime. -/
def waitTurnP (o p e r : V) : L (V ⊕ V) := do if (← is r) = true then return (.inr r) else if e = .none then do let _ ← me o "wait" [.none] []; let r ← app p [] []; return (.inl r) else do let t ← fn "time.monotonic" [] []; let x ← lift (subM e t); let z ← lift (leZero x); if z = true then return (.inr r) else do let _ ← me o "wait" [x] []; let r ← app p [] []; return (.inl r)
def WaitTurnPAt (o p e r : V) (w : World) (s : S) (y : R (V ⊕ V)) : Prop := Truth r w s y fun b2 s => (b2 = true → y = (.ok (.inr r), s)) ∧ (¬b2 = true → (e = .none → MethK o "wait" [.none] [] w s y fun _ s => Called p [] [] w s y fun r s => y = (.ok (.inl r), s)) ∧ (¬(e = .none) → On (w.ask "time.monotonic" [] s []) y fun t s => SubAt e t w s y fun x s => LeZero x w s y fun z s => (z = true → y = (.ok (.inr r), s)) ∧ (¬(z = true) → MethK o "wait" [x] [] w s y fun _ s => Called p [] [] w s y fun r s => y = (.ok (.inl r), s))))
theorem waitTurnP_iff {o p e r w s y} : WaitTurnPAt o p e r w s y ↔ Gives (waitTurnP o p e r) w s y := by unfold WaitTurnPAt waitTurnP; cz

/-- ConditionProxy.wait_for (:1084-1100); a is self, predicate and timeout. -/
def waitForP (a : V × V × Option V) : L V := do let t := dflt a.2.2 .none; let r ← app a.2.1 [] []; do if (← is r) = true then return r else if t = .none then loop (waitTurnP a.1 a.2.1 .none) r else do let m ← fn "time.monotonic" [] []; let e ← lift (plusM "+" m t); if e = .none then do if (← is r) = true then return r else do let _f ← rd a.1 "wait"; fail (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'waittime' where it is not associated with a value")) else loop (waitTurnP a.1 a.2.1 e) r
def WaitForPAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2.2 .none t → Called a.2.1 [] [] w s y fun r s => Truth r w s y fun b4 s => (b4 = true → y = (.ok r, s)) ∧ (¬b4 = true → (t = .none → Runs (fun u s r => WaitTurnPAt a.1 a.2.1 .none u w s r) r s y) ∧ (¬(t = .none) → On (w.ask "time.monotonic" [] s []) y fun m s => PlusAt "+" m t w s y fun e s => (e = .none → Truth r w s y fun b3 s => (b3 = true → y = (.ok r, s)) ∧ (¬b3 = true → ReadP a.1 "wait" w s y fun _f s => y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'waittime' where it is not associated with a value")), s))) ∧ (¬(e = .none) → Runs (fun u s r => WaitTurnPAt a.1 a.2.1 e u w s r) r s y)))
theorem waitForP_iff {a w s y} : WaitForPAt a w s y ↔ Gives (waitForP a) w s y := by unfold WaitForPAt waitForP; rw [one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact gives_loop fun r s y => waitTurnP_iff (r := r) (s := s) (y := y) | refine behind_iff (fun _ => gives_loop fun r s y => waitTurnP_iff (r := r) (s := s) (y := y)) fun _ _ => ?_)

/-- NamespaceProxy.__getattr__ (:1136-1140); a is self and key. -/
def spaceGet (a : V × V) : L V := do let c ← lift (elemM a.2 0); let b ← lift (eqM c (.str (cs "_"))); do if (← is b) = true then do let v ← fn "object.__getattribute__" [a.1, a.2] []; return v else do let m ← fn "object.__getattribute__" [a.1, (.str (cs "_callmethod"))] []; let v ← app m [(.str (cs "__getattribute__")), V.list [a.2]] []; return v
def SpaceGetAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ElemAt a.2 0 w s y fun c s => Compared c (.str (cs "_")) w s y fun b s => Truth b w s y fun b5 s => (b5 = true → On (w.ask "object.__getattribute__" [a.1, a.2] s []) y fun v s => y = (.ok v, s)) ∧ (¬b5 = true → On (w.ask "object.__getattribute__" [a.1, (.str (cs "_callmethod"))] s []) y fun m s => Called m [(.str (cs "__getattribute__")), V.list [a.2]] [] w s y fun v s => y = (.ok v, s))
theorem spaceGet_iff {a w s y} : SpaceGetAt a w s y ↔ Gives (spaceGet a) w s y := by unfold SpaceGetAt spaceGet; cz

/-- NamespaceProxy.__setattr__ (:1141-1145); a is self, key and value. -/
def spaceSet (a : V × V × V) : L V := do let c ← lift (elemM a.2.1 0); let b ← lift (eqM c (.str (cs "_"))); do if (← is b) = true then do let v ← fn "object.__setattr__" [a.1, a.2.1, a.2.2] []; return v else do let m ← fn "object.__getattribute__" [a.1, (.str (cs "_callmethod"))] []; let v ← app m [(.str (cs "__setattr__")), V.list [a.2.1, a.2.2]] []; return v
def SpaceSetAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := ElemAt a.2.1 0 w s y fun c s => Compared c (.str (cs "_")) w s y fun b s => Truth b w s y fun b6 s => (b6 = true → On (w.ask "object.__setattr__" [a.1, a.2.1, a.2.2] s []) y fun v s => y = (.ok v, s)) ∧ (¬b6 = true → On (w.ask "object.__getattribute__" [a.1, (.str (cs "_callmethod"))] s []) y fun m s => Called m [(.str (cs "__setattr__")), V.list [a.2.1, a.2.2]] [] w s y fun v s => y = (.ok v, s))
theorem spaceSet_iff {a w s y} : SpaceSetAt a w s y ↔ Gives (spaceSet a) w s y := by unfold SpaceSetAt spaceSet; cz

/-- NamespaceProxy.__delattr__ (:1146-1150); a is self and key. -/
def spaceDel (a : V × V) : L V := do let c ← lift (elemM a.2 0); let b ← lift (eqM c (.str (cs "_"))); do if (← is b) = true then do let v ← fn "object.__delattr__" [a.1, a.2] []; return v else do let m ← fn "object.__getattribute__" [a.1, (.str (cs "_callmethod"))] []; let v ← app m [(.str (cs "__delattr__")), V.list [a.2]] []; return v
def SpaceDelAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ElemAt a.2 0 w s y fun c s => Compared c (.str (cs "_")) w s y fun b s => Truth b w s y fun b7 s => (b7 = true → On (w.ask "object.__delattr__" [a.1, a.2] s []) y fun v s => y = (.ok v, s)) ∧ (¬b7 = true → On (w.ask "object.__getattribute__" [a.1, (.str (cs "_callmethod"))] s []) y fun m s => Called m [(.str (cs "__delattr__")), V.list [a.2]] [] w s y fun v s => y = (.ok v, s))
theorem spaceDel_iff {a w s y} : SpaceDelAt a w s y ↔ Gives (spaceDel a) w s y := by unfold SpaceDelAt spaceDel; cz

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs
