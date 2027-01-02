import PyLean.TextLibs.Cpr.Model
import PyLean.TextLibs.Aio.ReplMain

/-! Lib/_threading_local.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- _localimpl.__init__(self) (:28-34) -/
def lclInit (o : V) : L V := do let n ← fn "id" [o] []; let t ← lift (strA n); let _ ← sets o "key" (.str (cs "_threading_local._localimpl." ++ t)); let d ← lift (newM 0 (dictOf [])); let _ ← sets o "dicts" d; return V.none
def LclInit (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "id" [o] s []) y fun n s => StrA n w s y fun t s => Put o "key" (.str (cs "_threading_local._localimpl." ++ t)) w s y fun s => NewD (dictOf []) s y fun d s => Put o "dicts" d w s y fun s => y = (.ok (V.none), s)
theorem lclInit_iff {o w s y} : LclInit o w s y ↔ Gives (lclInit o) w s y := by
  unfold LclInit lclInit; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- _localimpl.get_dict(self) (:36-40) -/
def lclGet (o : V) : L V := do let t ← fn "current_thread" [] []; let d ← rd o "dicts"; let i ← fn "id" [t] []; let p ← lift (itemGet d i); lift (itemAt p 1) >>= fun r => return r
def LclGet (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "current_thread" [] s []) y fun t s => ReadP o "dicts" w s y fun d s => On (w.ask "id" [t] s []) y fun i s => ItemGet d i w s y fun p s => ItemAt p 1 w s y fun r s => y = (.ok (r), s)
theorem lclGet_iff {o w s y} : LclGet o w s y ↔ Gives (lclGet o) w s y := by
  unfold LclGet lclGet; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure
/-- local_deleted(_, key=key) of create_dict() with (wrthread, key) (:48-52) -/
def lclLocalGone (a : V × V) : L V := do let t ← app a.1 [] []; if t = .none then return V.none else do let d ← rd t "__dict__"; let _ ← lift (itemDel d a.2); return V.none
def LclLocalGone (a : V × V) (w : World) (s : S) (y : R V) : Prop := Called a.1 [] [] w s y fun t s => (t = .none → y = (.ok (V.none), s)) ∧ (¬t = .none → ReadP t "__dict__" w s y fun d s => ItemDel d a.2 w s y fun _ s => y = (.ok (V.none), s))
theorem lclLocalGone_iff {a w s y} : LclLocalGone a w s y ↔ Gives (lclLocalGone a) w s y := by
  unfold LclLocalGone lclLocalGone; exact step_iff (fun _ h => called_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemDel_iff h) fun _ _ => gives_pure)
/-- thread_deleted(_, idt=idt) of create_dict() with (wrlocal, idt) (:53-60) -/
def lclThreadGone (a : V × V) : L V := do let l ← app a.1 [] []; if l = .none then return V.none else do let d ← rd l "dicts"; let _ ← me d "pop" [a.2] []; return V.none
def LclThreadGone (a : V × V) (w : World) (s : S) (y : R V) : Prop := Called a.1 [] [] w s y fun l s => (l = .none → y = (.ok (V.none), s)) ∧ (¬l = .none → ReadP l "dicts" w s y fun d s => MethK d "pop" [a.2] [] w s y fun _ s => y = (.ok (V.none), s))
theorem lclThreadGone_iff {a w s y} : LclThreadGone a w s y ↔ Gives (lclThreadGone a) w s y := by
  unfold LclThreadGone lclThreadGone; exact step_iff (fun _ h => called_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- A function that create_dict() makes, as ref() gets it: its name, and the default of its second parameter, which is made with it (:48, :53) -/
def lclHeld (n : String) (v : V) : V := V.list [cls n, v]
/-- _localimpl.create_dict(self) (:42-65) -/
def lclCreate (o : V) : L V := do let d ← lift (newM 0 (dictOf [])); let k ← rd o "key"; let t ← fn "current_thread" [] []; let i ← fn "id" [t] []; let u ← fn "ref" [o, lclHeld "local_deleted" k] []; let v ← fn "ref" [t, lclHeld "thread_deleted" i] []; let q ← rd t "__dict__"; let _ ← lift (itemSet q k u); let q ← rd o "dicts"; let _ ← lift (itemSet q i (V.list [v, d])); return d
def LclCreate (o : V) (w : World) (s : S) (y : R V) : Prop := NewD (dictOf []) s y fun d s => ReadP o "key" w s y fun k s => On (w.ask "current_thread" [] s []) y fun t s => On (w.ask "id" [t] s []) y fun i s => On (w.ask "ref" [o, lclHeld "local_deleted" k] s []) y fun u s => On (w.ask "ref" [t, lclHeld "thread_deleted" i] s []) y fun v s => ReadP t "__dict__" w s y fun q s => ItemSet q k u w s y fun s => ReadP o "dicts" w s y fun q s => ItemSet q i (V.list [v, d]) w s y fun s => y = (.ok (d), s)
theorem lclCreate_iff {o w s y} : LclCreate o w s y ↔ Gives (lclCreate o) w s y := by
  unfold LclCreate lclCreate; exact step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure
/-- create_dict(self) (:42-65), and after it the first of its two functions, local_deleted(_), or, for false, the second one, thread_deleted(_), with what create_dict() has left in them -/
def lclLater (a : V × Bool) : L V := do let d ← lift (newM 0 (dictOf [])); let k ← rd a.1 "key"; let t ← fn "current_thread" [] []; let i ← fn "id" [t] []; let u ← fn "ref" [a.1, lclHeld "local_deleted" k] []; let v ← fn "ref" [t, lclHeld "thread_deleted" i] []; let q ← rd t "__dict__"; let _ ← lift (itemSet q k u); let q ← rd a.1 "dicts"; let _ ← lift (itemSet q i (V.list [v, d])); if a.2 = true then do let t ← app v [] []; if t = .none then return V.none else do let d ← rd t "__dict__"; let _ ← lift (itemDel d k); return V.none else do let l ← app u [] []; if l = .none then return V.none else do let d ← rd l "dicts"; let _ ← me d "pop" [i] []; return V.none
def LclLater (a : V × Bool) (w : World) (s : S) (y : R V) : Prop := NewD (dictOf []) s y fun d s => ReadP a.1 "key" w s y fun k s => On (w.ask "current_thread" [] s []) y fun t s => On (w.ask "id" [t] s []) y fun i s => On (w.ask "ref" [a.1, lclHeld "local_deleted" k] s []) y fun u s => On (w.ask "ref" [t, lclHeld "thread_deleted" i] s []) y fun v s => ReadP t "__dict__" w s y fun q s => ItemSet q k u w s y fun s => ReadP a.1 "dicts" w s y fun q s => ItemSet q i (V.list [v, d]) w s y fun s => (a.2 = true → Called v [] [] w s y fun t s => (t = .none → y = (.ok (V.none), s)) ∧ (¬t = .none → ReadP t "__dict__" w s y fun d s => ItemDel d k w s y fun _ s => y = (.ok (V.none), s))) ∧ (¬a.2 = true → Called u [] [] w s y fun l s => (l = .none → y = (.ok (V.none), s)) ∧ (¬l = .none → ReadP l "dicts" w s y fun d s => MethK d "pop" [i] [] w s y fun _ s => y = (.ok (V.none), s)))
theorem lclLater_iff {a w s y} : LclLater a w s y ↔ Gives (lclLater a) w s y := by
  unfold LclLater lclLater; exact step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_if (step_iff (fun _ h => called_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemDel_iff h) fun _ _ => gives_pure)) (step_iff (fun _ h => called_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- localargs: the tuple and the dict that __new__() has put there -/
def lclArgs (p : V) : Option (List V × Names) := match p.members with
  | some [a, .dict k] => some (a.members.getD [], (k.members.getD []).filterMap fun x => match x.members with | some [.str n, v] => some (n, v) | _ => none)
  | _ => none
/-- The dict of this thread, for which __init__() is called when it is new (:71-76) -/
def lclDict (o i : V) : L V := do match ← tryL (α := V) (me i "get_dict" [] [] >>= fun d => return d) ["KeyError"] with | .inl e => (do let d ← me i "create_dict" [] (handling e); let p ← rd i "localargs"; let f ← rd o "__init__"; optL (lclArgs p) (fun q => (do let _ ← app f q.1 (q.2 ++ handling e); return d)) (fail badShape)) | .inr d => (return d)
def LclDict (o i : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK i "get_dict" [] [] w s z' fun d s => z' = (.ok (d), s)) ["KeyError"] y (fun e s => MethK i "create_dict" [] (handling e) w s y fun d s => ReadP i "localargs" w s y fun p s => ReadP o "__init__" w s y fun f s => (∀ q, (lclArgs p) = some q → Called f q.1 (q.2 ++ handling e) w s y fun _ s => y = (.ok (d), s)) ∧ ((lclArgs p) = none → y = (.error badShape, s))) (fun d s => y = (.ok (d), s))
theorem lclDict_iff {o i w s y} : LclDict o i w s y ↔ Gives (lclDict o i) w s y := by
  unfold LclDict lclDict; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_raise)) (fun _ _ => gives_pure)
def lclStopped : X := builtinX "RuntimeError" [] (cs "generator raised StopIteration")
/-- The dict and the lock (:70-77); a StopIteration leaves the generator as a RuntimeError -/
def lclEnter (o : V) : L (V × V) := do match ← tryL (α := (V × V)) (do let i ← fn "object.__getattribute__" [o, st "_local__impl"] []; let d ← lclDict o i; let k ← rd i "locallock"; return (d, k)) ["StopIteration"] with | .inl _e => (fail lclStopped) | .inr p => (return p)
def LclEnter (o : V) (w : World) (s : S) (y : R (V × V)) : Prop := Caught (fun z' : R (V × V) => On (w.ask "object.__getattribute__" [o, st "_local__impl"] s []) z' fun i s => Behind (LclDict o i w s) z' fun d s => ReadP i "locallock" w s z' fun k s => z' = (.ok ((d, k)), s)) ["StopIteration"] y (fun _e s => y = (.error lclStopped, s)) (fun p s => y = (.ok (p), s))
theorem lclEnter_iff {o w s y} : LclEnter o w s y ↔ Gives (lclEnter o) w s y := by
  unfold LclEnter lclEnter; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => lclDict_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- f(*l) in the generator -/
def lclStep (f : String) (l : List V) : L V := do match ← tryL (α := V) (fn f l [] >>= fun r => return r) ["StopIteration"] with | .inl _e => (fail lclStopped) | .inr r => (return r)
def LclStep (f : String) (l : List V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask f l s []) z' fun r s => z' = (.ok (r), s)) ["StopIteration"] y (fun _e s => y = (.error lclStopped, s)) (fun r s => y = (.ok (r), s))
theorem lclStep_iff {f l w s y} : LclStep f l w s y ↔ Gives (lclStep f l) w s y := by
  unfold LclStep lclStep; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- The end of the `with` after an exception: whether the lock swallows it -/
def lclEnd (k : V) (e : X) : L Bool := do match ← tryL (α := Bool) (do let r ← fn "with end" [k, excObj e] []; lift (truthM r) >>= fun b => return b) ["StopIteration"] with | .inl _e => (fail lclStopped) | .inr b => (return b)
def LclEnd (k : V) (e : X) (w : World) (s : S) (y : R Bool) : Prop := Caught (fun z' : R Bool => On (w.ask "with end" [k, excObj e] s []) z' fun r s => Truth r w s z' fun b s => z' = (.ok (b), s)) ["StopIteration"] y (fun _e s => y = (.error lclStopped, s)) (fun b s => y = (.ok (b), s))
theorem lclEnd_iff {k e w s y} : LclEnd k e w s y ↔ Gives (lclEnd k e) w s y := by
  unfold LclEnd lclEnd; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- `with _patch(self): return f(*l)` (:68-79) -/
def lclWith (o : V) (f : String) (l : List V) : L V := do let p ← lclEnter o; if plain p.2 = true then fail (noWithX p.2) else do let _ ← lclStep "with" [p.2]; match ← tryL (α := V) (fn "object.__setattr__" [o, st "__dict__", p.1] [] >>= fun r => return r) ["BaseException"] with | .inl e => (do let b ← lclEnd p.2 e; if b = true then fail (builtinX "RuntimeError" [] (cs "generator didn't yield")) else do if e.is "StopIteration" = true then fail lclStopped else fail e) | .inr _v => (do match ← tryL (α := V) (fn f l [] >>= fun r => return r) ["BaseException"] with | .inl e => (do let b ← lclEnd p.2 e; if b = true then return V.none else fail e) | .inr r => (do let _ ← lclStep "with end" [p.2, .none]; return r))
def LclWith (o : V) (f : String) (l : List V) (w : World) (s : S) (y : R V) : Prop := Behind (LclEnter o w s) y fun p s => (plain p.2 = true → y = (.error (noWithX p.2), s)) ∧ (¬(plain p.2 = true) → Behind (LclStep "with" [p.2] w s) y fun _ s => Caught (fun z' : R V => On (w.ask "object.__setattr__" [o, st "__dict__", p.1] s []) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => Behind (LclEnd p.2 e w s) y fun b s => (b = true → y = (.error (builtinX "RuntimeError" [] (cs "generator didn't yield")), s)) ∧ (¬b = true → (e.is "StopIteration" = true → y = (.error lclStopped, s)) ∧ (¬(e.is "StopIteration" = true) → y = (.error e, s)))) (fun _v s => Caught (fun z' : R V => On (w.ask f l s []) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => Behind (LclEnd p.2 e w s) y fun b s => (b = true → y = (.ok (V.none), s)) ∧ (¬b = true → y = (.error e, s))) (fun r s => Behind (LclStep "with end" [p.2, .none] w s) y fun _ s => y = (.ok (r), s))))
theorem lclWith_iff {o f l w s y} : LclWith o f l w s y ↔ Gives (lclWith o f l) w s y := by
  unfold LclWith lclWith; exact behind_iff (fun _ => lclEnter_iff) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => lclStep_iff) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => lclEnd_iff) fun _ _ => gives_if (gives_raise) (gives_if (gives_raise) (gives_raise))) (fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => lclEnd_iff) fun _ _ => gives_if (gives_pure) (gives_raise)) (fun _ _ => behind_iff (fun _ => lclStep_iff) fun _ _ => gives_pure)))
structure LclNewBy where
  cls : V
  args : List V := []
  kw : Names := []
def lclTaken (a : LclNewBy) : Bool := decide (a.args ≠ [] ∨ a.kw ≠ [])
/-- `(args or kw) and (cls.__init__ is object.__init__)` (:86) -/
def lclRefuse (a : LclNewBy) : L Bool := do if lclTaken a = true then do let i ← rd a.cls "__init__"; return decide (i = cls "object.__init__") else return false
def LclRefuse (a : LclNewBy) (w : World) (s : S) (y : R Bool) : Prop := (lclTaken a = true → ReadP a.cls "__init__" w s y fun i s => y = (.ok (decide (i = cls "object.__init__")), s)) ∧ (¬(lclTaken a = true) → y = (.ok (false), s))
theorem lclRefuse_iff {a w s y} : LclRefuse a w s y ↔ Gives (lclRefuse a) w s y := by
  unfold LclRefuse lclRefuse; exact gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_pure)
/-- local.__new__(cls, /, *args, **kw) (:85-97) -/
def lclNew (a : LclNewBy) : L V := do let b ← lclRefuse a; if b = true then fail (typeX (cs "Initialization arguments are not supported")) else do let o ← fn "object.__new__" [a.cls] []; let i ← fn "_localimpl" [] []; let _ ← sets i "localargs" (V.list [V.list a.args, dictOf (a.kw.map fun p => (.str p.1, p.2))]); let k ← fn "RLock" [] []; let _ ← sets i "locallock" k; let _ ← fn "object.__setattr__" [o, st "_local__impl", i] []; let _ ← me i "create_dict" [] []; return o
def LclNew (a : LclNewBy) (w : World) (s : S) (y : R V) : Prop := Behind (LclRefuse a w s) y fun b s => (b = true → y = (.error (typeX (cs "Initialization arguments are not supported")), s)) ∧ (¬b = true → On (w.ask "object.__new__" [a.cls] s []) y fun o s => On (w.ask "_localimpl" [] s []) y fun i s => Put i "localargs" (V.list [V.list a.args, dictOf (a.kw.map fun p => (.str p.1, p.2))]) w s y fun s => On (w.ask "RLock" [] s []) y fun k s => Put i "locallock" k w s y fun s => On (w.ask "object.__setattr__" [o, st "_local__impl", i] s []) y fun _ s => MethK i "create_dict" [] [] w s y fun _ s => y = (.ok (o), s))
theorem lclNew_iff {a w s y} : LclNew a w s y ↔ Gives (lclNew a) w s y := by
  unfold LclNew lclNew; exact behind_iff (fun _ => lclRefuse_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- local.__getattribute__(self, name) (:99-101) -/
def lclRead (a : V × V) : L V := lclWith a.1 "object.__getattribute__" [a.1, a.2] >>= fun r => return r
def LclRead (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (LclWith a.1 "object.__getattribute__" [a.1, a.2] w s) y fun r s => y = (.ok (r), s)
theorem lclRead_iff {a w s y} : LclRead a w s y ↔ Gives (lclRead a) w s y := by
  unfold LclRead lclRead; exact behind_iff (fun _ => lclWith_iff) fun _ _ => gives_pure
/-- :104-107, :112-115 -/
def lclFixed (o : V) : L V := do let c ← rd o "__class__"; let n ← rd c "__name__"; let t ← lift (repA n); fail (builtinX "AttributeError" [] (t ++ cs " object attribute '__dict__' is read-only"))
def LclFixed (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => RepW w y .whole n s fun t s => y = (.error (builtinX "AttributeError" [] (t ++ cs " object attribute '__dict__' is read-only")), s)
theorem lclFixed_iff {o w s y} : LclFixed o w s y ↔ Gives (lclFixed o) w s y := by
  unfold LclFixed lclFixed; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise
/-- local.__setattr__(self, name, value) (:103-109) -/
def lclWrite (a : V × V × V) : L V := do let e ← lift (eqM a.2.1 (st "__dict__")); let e ← lift (truthM e); if e = true then lclFixed a.1 else lclWith a.1 "object.__setattr__" [a.1, a.2.1, a.2.2] >>= fun r => return r
def LclWrite (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Compared a.2.1 (st "__dict__") w s y fun e s => Truth e w s y fun e s => (e = true → LclFixed a.1 w s y) ∧ (¬e = true → Behind (LclWith a.1 "object.__setattr__" [a.1, a.2.1, a.2.2] w s) y fun r s => y = (.ok (r), s))
theorem lclWrite_iff {a w s y} : LclWrite a w s y ↔ Gives (lclWrite a) w s y := by
  unfold LclWrite lclWrite; exact step_iff (fun _ h => compared_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (lclFixed_iff) (behind_iff (fun _ => lclWith_iff) fun _ _ => gives_pure)
/-- local.__delattr__(self, name) (:111-117) -/
def lclDelete (a : V × V) : L V := do let e ← lift (eqM a.2 (st "__dict__")); let e ← lift (truthM e); if e = true then lclFixed a.1 else lclWith a.1 "object.__delattr__" [a.1, a.2] >>= fun r => return r
def LclDelete (a : V × V) (w : World) (s : S) (y : R V) : Prop := Compared a.2 (st "__dict__") w s y fun e s => Truth e w s y fun e s => (e = true → LclFixed a.1 w s y) ∧ (¬e = true → Behind (LclWith a.1 "object.__delattr__" [a.1, a.2] w s) y fun r s => y = (.ok (r), s))
theorem lclDelete_iff {a w s y} : LclDelete a w s y ↔ Gives (lclDelete a) w s y := by
  unfold LclDelete lclDelete; exact step_iff (fun _ h => compared_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (lclFixed_iff) (behind_iff (fun _ => lclWith_iff) fun _ _ => gives_pure)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

