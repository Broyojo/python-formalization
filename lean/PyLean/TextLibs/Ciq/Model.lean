import PyLean.TextLibs.Cii.Model
import PyLean.TextLibs.Ft.Base

/-! Lib/concurrent/interpreters/_queues.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- UNBOUND of _queues.py (:49); the one of _crossinterp.py is cls "UNBOUND". -/
def ciqOwn : V := cls "_queues.UNBOUND"
/-- _serialize_unbound(unbound) (:52-55) -/
def ciqFlag (v : V) : L V := do if v = ciqOwn then cipFlag (cls "UNBOUND") else cipFlag v
def CiqFlag (v : V) (w : World) (s : S) (y : R V) : Prop := (v = ciqOwn → CipFlag (cls "UNBOUND") w s y) ∧ (¬v = ciqOwn → CipFlag v w s y)
theorem ciqFlag_iff {v w s y} : CiqFlag v w s y ↔ Gives (ciqFlag v) w s y := by
  unfold CiqFlag ciqFlag; exact gives_if (cipFlag_iff) (cipFlag_iff)
/-- _resolve_unbound(flag) (:58-62) -/
def ciqBack (f : V) : L V := do let r ← cipBack f (cls "ItemInterpreterDestroyed"); if r = cls "UNBOUND" then return ciqOwn else return r
def CiqBack (f : V) (w : World) (s : S) (y : R V) : Prop := Behind (CipBack f (cls "ItemInterpreterDestroyed") w s) y fun r s => (r = cls "UNBOUND" → y = (.ok (ciqOwn), s)) ∧ (¬(r = cls "UNBOUND") → y = (.ok (r), s))
theorem ciqBack_iff {f w s y} : CiqBack f w s y ↔ Gives (ciqBack f) w s y := by
  unfold CiqBack ciqBack; exact behind_iff (fun _ => cipBack_iff) fun _ _ => gives_if (gives_pure) (gives_pure)
/-- `unboundop, = _serialize_unbound(unbounditems)` -/
def ciqOp (v : V) : L V := do let p ← ciqFlag v; let m ← lift (unpackS 1 p); return m.getD 0 .none
def CiqOp (v : V) (w : World) (s : S) (y : R V) : Prop := Behind (CiqFlag v w s) y fun p s => UnpackS 1 p w s y fun m s => y = (.ok (m.getD 0 .none), s)
theorem ciqOp_iff {v w s y} : CiqOp v w s y ↔ Gives (ciqOp v) w s y := by
  unfold CiqOp ciqOp; exact behind_iff (fun _ => ciqFlag_iff) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_pure
structure CiqMake where
  size : Option V := none
  items : Option V := none
/-- create(maxsize=0, *, unbounditems=UNBOUND) (:65-79) -/
def ciqCreate (a : CiqMake) : L V := do let n := dflt a.size (.int 0); let v := dflt a.items ciqOwn; let p ← ciqOp v; let q ← fn "_queues.create" [n, p, .int (-1)] []; let o ← fn "Queue" [q] []; let _ ← me o "_set_unbound" [p, v] []; return o
def CiqCreate (a : CiqMake) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.size (.int 0) n → ∀ v, Arg a.items ciqOwn v → Behind (CiqOp v w s) y fun p s => On (w.ask "_queues.create" [n, p, .int (-1)] s []) y fun q s => On (w.ask "Queue" [q] s []) y fun o s => MethK o "_set_unbound" [p, v] [] w s y fun _ s => y = (.ok (o), s)
theorem ciqCreate_iff {a w s y} : CiqCreate a w s y ↔ Gives (ciqCreate a) w s y := by
  unfold CiqCreate ciqCreate; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => ciqOp_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- `u == p`, where two empty dicts and two empty lists are equal -/
def ciqSame (u p : V) : L V := do if (u = dictOf [] ∧ p = dictOf []) ∨ (u = Ut.listV [] ∧ p = Ut.listV []) then return .bool true else lift (eqZ u p) >>= fun b => return b
def CiqSame (u p : V) (w : World) (s : S) (y : R V) : Prop := ((u = dictOf [] ∧ p = dictOf []) ∨ (u = Ut.listV [] ∧ p = Ut.listV []) → y = (.ok (.bool true), s)) ∧ (¬((u = dictOf [] ∧ p = dictOf []) ∨ (u = Ut.listV [] ∧ p = Ut.listV [])) → EqZ w y u p s fun b s => y = (.ok (b), s))
theorem ciqSame_iff {u p w s y} : CiqSame u p w s y ↔ Gives (ciqSame u p) w s y := by
  unfold CiqSame ciqSame; exact gives_if (gives_pure) (step_iff (fun _ h => eqZ_iff h) fun _ _ => gives_pure)
/-- One turn of the loop of list_all() (:86-91) -/
def ciqListed (q p : V) : L V := do let o ← fn "Queue" [q] []; let b ← lift (Ut.hasM o "_unbound"); if b = true then do let u ← rd o "_unbound"; let u ← lift (itemAt u 0); let b ← ciqSame u p; let b ← lift (truthM b); if b = true then return o else fail (builtinX "AssertionError" [] []) else do let _ ← me o "_set_unbound" [p] []; return o
def CiqListed (q p : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Queue" [q] s []) y fun o s => Ut.Has o "_unbound" w s y fun b s => (b = true → ReadP o "_unbound" w s y fun u s => ItemAt u 0 w s y fun u s => Behind (CiqSame u p w s) y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (o), s)) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] []), s))) ∧ (¬b = true → MethK o "_set_unbound" [p] [] w s y fun _ s => y = (.ok (o), s))
theorem ciqListed_iff {q p w s y} : CiqListed q p w s y ↔ Gives (ciqListed q p) w s y := by
  unfold CiqListed ciqListed; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => Ut.has_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => behind_iff (fun _ => ciqSame_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_raise)) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- list_all() (:82-92) -/
def ciqList (_u : Unit) : L V := do let p ← fn "_queues.list_all" [] []; let l ← forL p [] fun l x => (do let m ← lift (unpackS 3 x); let r ← ciqListed (m.getD 0 .none) (m.getD 1 .none); return (l ++ [r])); lift (newOf l) >>= fun l => return l
def CiqList (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_queues.list_all" [] s []) y fun p s => For p [] (fun l x s z' => UnpackS 3 x w s z' fun m s => Behind (CiqListed (m.getD 0 .none) (m.getD 1 .none) w s) z' fun r s => z' = (.ok ((l ++ [r])), s)) w s y fun l s => NewOf l s y fun l s => y = (.ok (l), s)
theorem ciqList_iff {_u w s y} : CiqList _u w s y ↔ Gives (ciqList _u) w s y := by
  unfold CiqList ciqList; exact step_iff (fun _ h => on_iff h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => ciqListed_iff) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure
/-- :109-112, where e is the KeyError -/
def ciqFresh (c i : V) (e : X) : L V := do let o ← fn "super().__new__" [c] (handling e); let _ ← sets o "_id" i; let _ ← fn "_known_queues.__setitem__" [i, o] (handling e); let _ ← fn "_queues.bind" [i] (handling e); return o
def CiqFresh (c i : V) (e : X) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__new__" [c] s (handling e)) y fun o s => Put o "_id" i w s y fun s => On (w.ask "_known_queues.__setitem__" [i, o] s (handling e)) y fun _ s => On (w.ask "_queues.bind" [i] s (handling e)) y fun _ s => y = (.ok (o), s)
theorem ciqFresh_iff {c i e w s y} : CiqFresh c i e w s y ↔ Gives (ciqFresh c i e) w s y := by
  unfold CiqFresh ciqFresh; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- Queue.__new__(cls, id, /) (:100-113) -/
def ciqNew (c v : V) : L V := do let i ← ciiId v; match ← tryL (α := V) (fn "_known_queues.__getitem__" [i] [] >>= fun o => return o) ["KeyError"] with | .inl e => (ciqFresh c i e) | .inr o => (return o)
def CiqNew (c v : V) (w : World) (s : S) (y : R V) : Prop := Behind (CiiId v w s) y fun i s => Caught (fun z' : R V => On (w.ask "_known_queues.__getitem__" [i] s []) z' fun o s => z' = (.ok (o), s)) ["KeyError"] y (fun e s => CiqFresh c i e w s y) (fun o s => y = (.ok (o), s))
theorem ciqNew_iff {c v w s y} : CiqNew c v w s y ↔ Gives (ciqNew c v) w s y := by
  unfold CiqNew ciqNew; exact behind_iff (fun _ => ciiId_iff) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => ciqFresh_iff) (fun _ _ => gives_pure)
/-- :116-119 -/
def ciqFree (o : V) : L Unit := do match ← tryL (α := Unit) (do let i ← rd o "_id"; let _ ← fn "_queues.release" [i] []; return ()) ["QueueNotFoundError"] with | .inl _e => (return ()) | .inr u => (return u)
def CiqFree (o : V) (w : World) (s : S) (y : R Unit) : Prop := Caught (fun z' : R Unit => ReadP o "_id" w s z' fun i s => On (w.ask "_queues.release" [i] s []) z' fun _ s => z' = (.ok (()), s)) ["QueueNotFoundError"] y (fun _e s => y = (.ok (()), s)) (fun u s => y = (.ok (u), s))
theorem ciqFree_iff {o w s y} : CiqFree o w s y ↔ Gives (ciqFree o) w s y := by
  unfold CiqFree ciqFree; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- Queue.__del__(self) (:115-123) -/
def ciqDel (o : V) : L V := do let _ ← ciqFree o; match ← tryL (α := V) (do let i ← rd o "_id"; let _ ← fn "_known_queues.__delitem__" [i] []; return V.none) ["KeyError"] with | .inl _e => (return V.none) | .inr v => (return v)
def CiqDel (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (CiqFree o w s) y fun _ s => Caught (fun z' : R V => ReadP o "_id" w s z' fun i s => On (w.ask "_known_queues.__delitem__" [i] s []) z' fun _ s => z' = (.ok (V.none), s)) ["KeyError"] y (fun _e s => y = (.ok (V.none), s)) (fun v s => y = (.ok (v), s))
theorem ciqDel_iff {o w s y} : CiqDel o w s y ↔ Gives (ciqDel o) w s y := by
  unfold CiqDel ciqDel; exact behind_iff (fun _ => ciqFree_iff) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- Queue.__repr__(self) (:125-126) -/
def ciqRepr (o : V) : L V := ciiRepr o
def CiqRepr (o : V) (w : World) (s : S) (y : R V) : Prop := CiiRepr o w s y
theorem ciqRepr_iff {o w s y} : CiqRepr o w s y ↔ Gives (ciqRepr o) w s y := by
  unfold CiqRepr ciqRepr; exact ciiRepr_iff
/-- Queue.__hash__(self) (:128-129) -/
def ciqHash (o : V) : L V := ciiHash o
def CiqHash (o : V) (w : World) (s : S) (y : R V) : Prop := CiiHash o w s y
theorem ciqHash_iff {o w s y} : CiqHash o w s y ↔ Gives (ciqHash o) w s y := by
  unfold CiqHash ciqHash; exact ciiHash_iff
/-- Queue.__reduce__(self) (:132-133) -/
def ciqReduce (o : V) : L V := ciiReduce o
def CiqReduce (o : V) (w : World) (s : S) (y : R V) : Prop := CiiReduce o w s y
theorem ciqReduce_iff {o w s y} : CiqReduce o w s y ↔ Gives (ciqReduce o) w s y := by
  unfold CiqReduce ciqReduce; exact ciiReduce_iff
/-- :137-138 -/
def ciqItems (p v : V) : L V := do if v = .none then ciqBack p else return v
def CiqItems (p v : V) (w : World) (s : S) (y : R V) : Prop := (v = .none → CiqBack p w s y) ∧ (¬v = .none → y = (.ok (v), s))
theorem ciqItems_iff {p v w s y} : CiqItems p v w s y ↔ Gives (ciqItems p v) w s y := by
  unfold CiqItems ciqItems; exact gives_if (ciqBack_iff) (gives_pure)
/-- Queue._set_unbound(self, op, items=None) (:135-141) -/
def ciqSet (o p : V) (items : Option V) : L V := do let b ← lift (Ut.hasM o "_unbound"); if b = true then fail (builtinX "AssertionError" [] []) else do let v := dflt items .none; let v ← ciqItems p v; let _ ← sets o "_unbound" (V.list [p, v]); return V.list [p, v]
def CiqSet (o p : V) (items : Option V) (w : World) (s : S) (y : R V) : Prop := Ut.Has o "_unbound" w s y fun b s => (b = true → y = (.error (builtinX "AssertionError" [] []), s)) ∧ (¬b = true → ∀ v, Arg items .none v → Behind (CiqItems p v w s) y fun v s => Put o "_unbound" (V.list [p, v]) w s y fun s => y = (.ok (V.list [p, v]), s))
theorem ciqSet_iff {o p items w s y} : CiqSet o p items w s y ↔ Gives (ciqSet o p items) w s y := by
  unfold CiqSet ciqSet; exact step_iff (fun _ h => Ut.has_iff h) fun _ _ => gives_if (gives_raise) ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => ciqItems_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))
/-- Queue.id(self) (:144-145) -/
def ciqIdOf (o : V) : L V := rd o "_id" >>= fun i => return i
def CiqIdOf (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_id" w s y fun i s => y = (.ok (i), s)
theorem ciqIdOf_iff {o w s y} : CiqIdOf o w s y ↔ Gives (ciqIdOf o) w s y := by
  unfold CiqIdOf ciqIdOf; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- :152-153, where e is the AttributeError -/
def ciqAsk (o : V) (e : X) : L V := do let i ← rd o "_id"; let p ← fn "_queues.get_queue_defaults" [i] (handling e); let m ← lift (unpackS 2 p); let u ← me o "_set_unbound" [m.getD 0 .none] (handling e); let m ← lift (unpackS 2 u); return m.getD 1 .none
def CiqAsk (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := ReadP o "_id" w s y fun i s => On (w.ask "_queues.get_queue_defaults" [i] s (handling e)) y fun p s => UnpackS 2 p w s y fun m s => MethK o "_set_unbound" [m.getD 0 .none] (handling e) w s y fun u s => UnpackS 2 u w s y fun m s => y = (.ok (m.getD 1 .none), s)
theorem ciqAsk_iff {o e w s y} : CiqAsk o e w s y ↔ Gives (ciqAsk o e) w s y := by
  unfold CiqAsk ciqAsk; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_pure
/-- Queue.unbounditems(self) (:148-154) -/
def ciqUnbound (o : V) : L V := do match ← tryL (α := V) (do let u ← rd o "_unbound"; let m ← lift (unpackS 2 u); return m.getD 1 .none) ["AttributeError"] with | .inl e => (ciqAsk o e) | .inr v => (return v)
def CiqUnbound (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_unbound" w s z' fun u s => UnpackS 2 u w s z' fun m s => z' = (.ok (m.getD 1 .none), s)) ["AttributeError"] y (fun e s => CiqAsk o e w s y) (fun v s => y = (.ok (v), s))
theorem ciqUnbound_iff {o w s y} : CiqUnbound o w s y ↔ Gives (ciqUnbound o) w s y := by
  unfold CiqUnbound ciqUnbound; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_pure) (fun _ _ => ciqAsk_iff) (fun _ _ => gives_pure)
/-- Queue.maxsize(self) (:157-162) -/
def ciqSize (o : V) : L V := do match ← tryL (α := V) (rd o "_maxsize" >>= fun n => return n) ["AttributeError"] with | .inl e => (do let i ← rd o "_id"; let n ← fn "_queues.get_maxsize" [i] (handling e); let _ ← sets o "_maxsize" n; rd o "_maxsize" >>= fun n => return n) | .inr n => (return n)
def CiqSize (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_maxsize" w s z' fun n s => z' = (.ok (n), s)) ["AttributeError"] y (fun e s => ReadP o "_id" w s y fun i s => On (w.ask "_queues.get_maxsize" [i] s (handling e)) y fun n s => Put o "_maxsize" n w s y fun s => ReadP o "_maxsize" w s y fun n s => y = (.ok (n), s)) (fun n s => y = (.ok (n), s))
theorem ciqSize_iff {o w s y} : CiqSize o w s y ↔ Gives (ciqSize o) w s y := by
  unfold CiqSize ciqSize; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- Queue.empty(self) (:164-165) -/
def ciqEmpty (o : V) : L V := do let n ← me o "qsize" [] []; lift (eqZ n (.int 0)) >>= fun b => return b
def CiqEmpty (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "qsize" [] [] w s y fun n s => EqZ w y n (.int 0) s fun b s => y = (.ok (b), s)
theorem ciqEmpty_iff {o w s y} : CiqEmpty o w s y ↔ Gives (ciqEmpty o) w s y := by
  unfold CiqEmpty ciqEmpty; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => gives_pure
/-- Queue.full(self) (:167-168) -/
def ciqFull (o : V) : L V := do let i ← rd o "_id"; fn "_queues.is_full" [i] [] >>= fun r => return r
def CiqFull (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_id" w s y fun i s => On (w.ask "_queues.is_full" [i] s []) y fun r s => y = (.ok (r), s)
theorem ciqFull_iff {o w s y} : CiqFull o w s y ↔ Gives (ciqFull o) w s y := by
  unfold CiqFull ciqFull; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- Queue.qsize(self) (:170-171) -/
def ciqCount (o : V) : L V := do let i ← rd o "_id"; fn "_queues.get_count" [i] [] >>= fun r => return r
def CiqCount (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_id" w s y fun i s => On (w.ask "_queues.get_count" [i] s []) y fun r s => y = (.ok (r), s)
theorem ciqCount_iff {o w s y} : CiqCount o w s y ↔ Gives (ciqCount o) w s y := by
  unfold CiqCount ciqCount; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- 0.01, the float -/
def ciqDelay : V := fltV (F64.ofBits 0x3F847AE147AE147B)
/-- `int(t)` for a text or bytes t, whose digits are those of u; the message shows v. -/
def ciqDigits (v : V) (u : T) : L V := lift (Dt.Pd.Xr.Im.Ft.intText v u)
def CiqDigits (v : V) (u : T) (w : World) (s : S) (y : R V) : Prop := Dt.Pd.Xr.Im.Ft.IntText v u w s y
theorem ciqDigits_iff {v u w s y} : CiqDigits v u w s y ↔ Gives (ciqDigits v u) w s y := Dt.Pd.Xr.Im.Ft.intText_iff.trans gives_lift
/-- `int(x)` for a float x -/
def ciqWhole (x : F64) : L V := lift (Dt.Pd.Xr.Im.Ft.intFlt x)
def CiqWhole (x : F64) (w : World) (s : S) (y : R V) : Prop := Dt.Pd.Xr.Im.Ft.IntFlt x w s y
theorem ciqWhole_iff {x w s y} : CiqWhole x w s y ↔ Gives (ciqWhole x) w s y := Dt.Pd.Xr.Im.Ft.intFlt_iff.trans gives_lift
/-- `int(v)` -/
def ciqInt (v : V) : L V := optL (numOf v) (fun i => (return .int i)) (optL (hmaText v) (fun t => (ciqDigits (.str t) (t.map Dt.Pd.Xr.Im.Ft.plainOf))) (optL (rawIn v) (fun t => (ciqDigits (Dt.Pd.Xr.bytesV t) t)) (optL (fltOf v) (fun x => (ciqWhole x)) (do if isObj v = true then fn "int" [v] [] >>= fun i => return i else fail (typeX (cs "int() argument must be a string, a bytes-like object or a real number, not '" ++ kindName v ++ cs "'"))))))
def CiqInt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ i, (numOf v) = some i → y = (.ok (.int i), s)) ∧ ((numOf v) = none → (∀ t, (hmaText v) = some t → CiqDigits (.str t) (t.map Dt.Pd.Xr.Im.Ft.plainOf) w s y) ∧ ((hmaText v) = none → (∀ t, (rawIn v) = some t → CiqDigits (Dt.Pd.Xr.bytesV t) t w s y) ∧ ((rawIn v) = none → (∀ x, (fltOf v) = some x → CiqWhole x w s y) ∧ ((fltOf v) = none → (isObj v = true → On (w.ask "int" [v] s []) y fun i s => y = (.ok (i), s)) ∧ (¬(isObj v = true) → y = (.error (typeX (cs "int() argument must be a string, a bytes-like object or a real number, not '" ++ kindName v ++ cs "'")), s))))))
theorem ciqInt_iff {v w s y} : CiqInt v w s y ↔ Gives (ciqInt v) w s y := by
  unfold CiqInt ciqInt; exact optL_iff (fun _ => gives_pure) (optL_iff (fun _ => ciqDigits_iff) (optL_iff (fun _ => ciqDigits_iff) (optL_iff (fun _ => ciqWhole_iff) (gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_raise)))))
/-- `end` (:219-223 and :254-258), or none without a timeout -/
def ciqEnd (t : V) : L (Option V) := do if t = .none then return none else do let t ← ciqInt t; let b ← lift (ltZ t (.int 0)); let b ← lift (truthM b); if b = true then fail (valueX (cs "timeout value must be non-negative")) else do let m ← fn "time.monotonic" [] []; let r ← lift (plusM "+" m t); return some r
def CiqEnd (t : V) (w : World) (s : S) (y : R (Option V)) : Prop := (t = .none → y = (.ok (none), s)) ∧ (¬t = .none → Behind (CiqInt t w s) y fun t s => LtZ t (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → y = (.error (valueX (cs "timeout value must be non-negative")), s)) ∧ (¬b = true → On (w.ask "time.monotonic" [] s []) y fun m s => PlusAt "+" m t w s y fun r s => y = (.ok (some r), s)))
theorem ciqEnd_iff {t w s y} : CiqEnd t w s y ↔ Gives (ciqEnd t) w s y := by
  unfold CiqEnd ciqEnd; exact gives_if (gives_pure) (behind_iff (fun _ => ciqInt_iff) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure))
/-- `timeout is not None and time.monotonic() >= end` -/
def ciqLate (till : Option V) (e : X) : L Bool := optL till (fun z => (do let m ← fn "time.monotonic" [] (handling e); let b ← lift (geM m z); lift (truthM b) >>= fun b => return b)) (return false)
def CiqLate (till : Option V) (e : X) (w : World) (s : S) (y : R Bool) : Prop := (∀ z, till = some z → On (w.ask "time.monotonic" [] s (handling e)) y fun m s => GeM m z w s y fun b s => Truth b w s y fun b s => y = (.ok (b), s)) ∧ (till = none → y = (.ok (false), s))
theorem ciqLate_iff {till e w s y} : CiqLate till e w s y ↔ Gives (ciqLate till e) w s y := by
  unfold CiqLate ciqLate; exact optL_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- The handler of both loops (:227-230 and :262-265) -/
def ciqNap (z : Option V) (d : V) (e : X) : L Unit := do let b ← ciqLate z e; if b = true then fail e else do let _ ← fn "time.sleep" [d] (handling e); return ()
def CiqNap (z : Option V) (d : V) (e : X) (w : World) (s : S) (y : R Unit) : Prop := Behind (CiqLate z e w s) y fun b s => (b = true → y = (.error e, s)) ∧ (¬b = true → On (w.ask "time.sleep" [d] s (handling e)) y fun _ s => y = (.ok (()), s))
theorem ciqNap_iff {z d e w s y} : CiqNap z d e w s y ↔ Gives (ciqNap z d e) w s y := by
  unfold CiqNap ciqNap; exact behind_iff (fun _ => ciqLate_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
structure CiqTry where
  self : V
  obj : V
  op : V
  till : Option V
  delay : V
/-- One turn of the loop of put() (:224-232) -/
def ciqPush (a : CiqTry) (_ : Unit) : L (Unit ⊕ V) := do match ← tryL (α := V) (do let i ← rd a.self "_id"; let _ ← fn "_queues.put" [i, a.obj, a.op] []; return V.none) ["QueueFull"] with | .inl e => (do let _ ← ciqNap a.till a.delay e; return .inl ()) | .inr v => (return .inr v)
def CiqPush (a : CiqTry) (w : World) (_ : Unit) (s : S) (y : R (Unit ⊕ V)) : Prop := Caught (fun z' : R V => ReadP a.self "_id" w s z' fun i s => On (w.ask "_queues.put" [i, a.obj, a.op] s []) z' fun _ s => z' = (.ok (V.none), s)) ["QueueFull"] y (fun e s => Behind (CiqNap a.till a.delay e w s) y fun _ s => y = (.ok (.inl ()), s)) (fun v s => y = (.ok (.inr v), s))
theorem ciqPush_iff {a w u s y} : CiqPush a w u s y ↔ Gives (ciqPush a u) w s y := by
  unfold CiqPush ciqPush; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => ciqNap_iff) fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- unboundop (:215-218 and :235-238) -/
def ciqOpOf (v : V) : L V := do if v = .none then return .int (-1) else ciqOp v
def CiqOpOf (v : V) (w : World) (s : S) (y : R V) : Prop := (v = .none → y = (.ok (.int (-1)), s)) ∧ (¬v = .none → CiqOp v w s y)
theorem ciqOpOf_iff {v w s y} : CiqOpOf v w s y ↔ Gives (ciqOpOf v) w s y := by
  unfold CiqOpOf ciqOpOf; exact gives_if (gives_pure) (ciqOp_iff)
structure CiqGive where
  block : Option V := none
  timeout : Option V := none
  items : Option V := none
  delay : Option V := none
/-- Queue.put(self, obj, block=True, timeout=None, *, unbounditems=None, _delay=10 / 1000) (:173-232) -/
def ciqPut (o x : V) (a : CiqGive) : L V := do let b := dflt a.block (.bool true); let t := dflt a.timeout .none; let v := dflt a.items .none; let d := dflt a.delay ciqDelay; let b ← lift (truthM b); if b = true then do let p ← ciqOpOf v; let z ← ciqEnd t; let q := (⟨o, x, p, z, d⟩ : CiqTry); loop (ciqPush q) () >>= fun r => return r else me o "put_nowait" [x] [(cs "unbounditems", v)] >>= fun r => return r
def CiqPut (o x : V) (a : CiqGive) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.block (.bool true) b → ∀ t, Arg a.timeout .none t → ∀ v, Arg a.items .none v → ∀ d, Arg a.delay ciqDelay d → Truth b w s y fun b s => (b = true → Behind (CiqOpOf v w s) y fun p s => Behind (CiqEnd t w s) y fun z s => (let q := (⟨o, x, p, z, d⟩ : CiqTry); Behind (Runs (CiqPush q w) () s) y fun r s => y = (.ok (r), s))) ∧ (¬b = true → MethK o "put_nowait" [x] [(cs "unbounditems", v)] w s y fun r s => y = (.ok (r), s))
theorem ciqPut_iff {o x a w s y} : CiqPut o x a w s y ↔ Gives (ciqPut o x a) w s y := by
  unfold CiqPut ciqPut; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => ciqOpOf_iff) fun _ _ => behind_iff (fun _ => ciqEnd_iff) fun _ _ => behind_iff (fun _ => gives_loop (At := CiqPush _ w) (step := ciqPush _) fun _ _ _ => ciqPush_iff) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)))))
/-- Queue.put_nowait(self, obj, *, unbounditems=None) (:234-239) -/
def ciqPutNow (o x : V) (items : Option V) : L V := do let v := dflt items .none; let p ← ciqOpOf v; let i ← rd o "_id"; let _ ← fn "_queues.put" [i, x, p] []; return V.none
def CiqPutNow (o x : V) (items : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg items .none v → Behind (CiqOpOf v w s) y fun p s => ReadP o "_id" w s y fun i s => On (w.ask "_queues.put" [i, x, p] s []) y fun _ s => y = (.ok (V.none), s)
theorem ciqPutNow_iff {o x items w s y} : CiqPutNow o x items w s y ↔ Gives (ciqPutNow o x items) w s y := by
  unfold CiqPutNow ciqPutNow; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => ciqOpOf_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- `obj, unboundop = _queues.get(self._id)` -/
def ciqTake (o : V) : L (V × V) := do let i ← rd o "_id"; let p ← fn "_queues.get" [i] []; let m ← lift (unpackS 2 p); return (m.getD 0 .none, m.getD 1 .none)
def CiqTake (o : V) (w : World) (s : S) (y : R (V × V)) : Prop := ReadP o "_id" w s y fun i s => On (w.ask "_queues.get" [i] s []) y fun p s => UnpackS 2 p w s y fun m s => y = (.ok ((m.getD 0 .none, m.getD 1 .none)), s)
theorem ciqTake_iff {o w s y} : CiqTake o w s y ↔ Gives (ciqTake o) w s y := by
  unfold CiqTake ciqTake; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_pure
/-- What is done with the two (:268-271 and :283-286) -/
def ciqGot (p : V × V) : L V := do if p.2 = .none then return p.1 else do if p.1 = .none then ciqBack p.2 else do let t ← lift (repA p.1); fail (builtinX "AssertionError" [] t)
def CiqGot (p : V × V) (w : World) (s : S) (y : R V) : Prop := (p.2 = .none → y = (.ok (p.1), s)) ∧ (¬p.2 = .none → (p.1 = .none → CiqBack p.2 w s y) ∧ (¬p.1 = .none → RepW w y .whole p.1 s fun t s => y = (.error (builtinX "AssertionError" [] t), s)))
theorem ciqGot_iff {p w s y} : CiqGot p w s y ↔ Gives (ciqGot p) w s y := by
  unfold CiqGot ciqGot; exact gives_if (gives_pure) (gives_if (ciqBack_iff) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise))
structure CiqWait where
  self : V
  till : Option V
  delay : V
/-- One turn of the loop of get() (:259-267) -/
def ciqPull (a : CiqWait) (_ : Unit) : L (Unit ⊕ (V × V)) := do match ← tryL (α := (V × V)) (ciqTake a.self >>= fun p => return p) ["QueueEmpty"] with | .inl e => (do let _ ← ciqNap a.till a.delay e; return .inl ()) | .inr p => (return .inr p)
def CiqPull (a : CiqWait) (w : World) (_ : Unit) (s : S) (y : R (Unit ⊕ (V × V))) : Prop := Caught (fun z' : R (V × V) => Behind (CiqTake a.self w s) z' fun p s => z' = (.ok (p), s)) ["QueueEmpty"] y (fun e s => Behind (CiqNap a.till a.delay e w s) y fun _ s => y = (.ok (.inl ()), s)) (fun p s => y = (.ok (.inr p), s))
theorem ciqPull_iff {a w u s y} : CiqPull a w u s y ↔ Gives (ciqPull a u) w s y := by
  unfold CiqPull ciqPull; exact caught_iff (fun _ => behind_iff (fun _ => ciqTake_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => ciqNap_iff) fun _ _ => gives_pure) (fun _ _ => gives_pure)
structure CiqHow where
  block : Option V := none
  timeout : Option V := none
  delay : Option V := none
/-- Queue.get(self, block=True, timeout=None, *, _delay=10 / 1000) (:241-271) -/
def ciqGet (o : V) (a : CiqHow) : L V := do let b := dflt a.block (.bool true); let t := dflt a.timeout .none; let d := dflt a.delay ciqDelay; let b ← lift (truthM b); if b = true then do let z ← ciqEnd t; let q := (⟨o, z, d⟩ : CiqWait); let p ← loop (ciqPull q) (); ciqGot p else me o "get_nowait" [] [] >>= fun r => return r
def CiqGet (o : V) (a : CiqHow) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.block (.bool true) b → ∀ t, Arg a.timeout .none t → ∀ d, Arg a.delay ciqDelay d → Truth b w s y fun b s => (b = true → Behind (CiqEnd t w s) y fun z s => (let q := (⟨o, z, d⟩ : CiqWait); Behind (Runs (CiqPull q w) () s) y fun p s => CiqGot p w s y)) ∧ (¬b = true → MethK o "get_nowait" [] [] w s y fun r s => y = (.ok (r), s))
theorem ciqGet_iff {o a w s y} : CiqGet o a w s y ↔ Gives (ciqGet o a) w s y := by
  unfold CiqGet ciqGet; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => ciqEnd_iff) fun _ _ => behind_iff (fun _ => gives_loop (At := CiqPull _ w) (step := ciqPull _) fun _ _ _ => ciqPull_iff) fun _ _ => ciqGot_iff) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))))
/-- Queue.get_nowait(self) (:273-286), whose handler raises the same exception again -/
def ciqGetNow (o : V) : L V := do let p ← ciqTake o; ciqGot p
def CiqGetNow (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (CiqTake o w s) y fun p s => CiqGot p w s y
theorem ciqGetNow_iff {o w s y} : CiqGetNow o w s y ↔ Gives (ciqGetNow o) w s y := by
  unfold CiqGetNow ciqGetNow; exact behind_iff (fun _ => ciqTake_iff) fun _ _ => ciqGot_iff

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

