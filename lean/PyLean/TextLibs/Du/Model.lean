import PyLean.TextLibs.Pr.Boot
import PyLean.TextLibs.Sy.Cond

/-! Lib/multiprocessing/dummy/__init__.py (:34-124) and Lib/multiprocessing/dummy/connection.py (:18-75), CPython 3.15.2, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open Pr
open PyLean.Binary64 (F64)

/-! ### DummyProcess and the functions beside it (dummy/__init__.py:34-76) -/
structure DummyArgs where
  self : V
  group : Option V := none
  target : Option V := none
  name : Option V := none
  args : Option V := none
  kwargs : Option V := none
def dummyInit (a : DummyArgs) : L V := do
  let _ ← fn "threading.Thread.__init__" [a.self, dflt a.group .none, dflt a.target .none, dflt a.name .none, dflt a.args (V.list []), dflt a.kwargs .none]; let _ ← sets a.self "_pid" .none
  let c ← fn "weakref.WeakKeyDictionary"; let _ ← sets a.self "_children" c; let _ ← sets a.self "_start_called" (.bool false); let p ← fn "current_process"; let _ ← sets a.self "_parent" p; return .none
def DummyInitAt (a : DummyArgs) (w : World) (s : S) (y : R V) : Prop := ∀ g t n x k, Arg a.group .none g → Arg a.target .none t → Arg a.name .none n → Arg a.args (V.list []) x → Arg a.kwargs .none k →
  On (w.ask "threading.Thread.__init__" [a.self, g, t, n, x, k] s) y fun _ s => Put a.self "_pid" .none w s y fun s => On (w.ask "weakref.WeakKeyDictionary" [] s) y fun c s => Put a.self "_children" c w s y fun s => Put a.self "_start_called" (.bool false) w s y fun s =>
  On (w.ask "current_process" [] s) y fun p s => Put a.self "_parent" p w s y fun s => y = (.ok .none, s)
theorem dummyInit_iff {a w s y} : DummyInitAt a w s y ↔ Gives (dummyInit a) w s y := by
  have e : DummyInitAt a w s y ↔ DummyInitAt ⟨a.self, some (dflt a.group .none), some (dflt a.target .none), some (dflt a.name .none), some (dflt a.args (V.list [])), some (dflt a.kwargs .none)⟩ w s y := by
    unfold DummyInitAt; simp only [arg_iff]; exact Iff.rfl
  rw [e]; unfold DummyInitAt dummyInit; simp only [arg_iff]
  refine Iff.trans ⟨fun h => h _ _ _ _ _ rfl rfl rfl rfl rfl, fun h _ _ _ _ _ a b c d e => by subst a b c d e; exact h⟩ ?_
  pk
def parentText (a b : T) : T := cs "Parent is " ++ (a ++ (cs " but current_process is " ++ b))
def dummyStart (o : V) : L V := do
  let p ← rd o "_parent"; let c ← fn "current_process"
  if p = c then do
    let _ ← sets o "_start_called" (.bool true)
    if (← lift (Ut.hasM (← rd o "_parent") "_children")) = true then do let d ← rd (← rd o "_parent") "_children"; let _ ← lift (itemSet d o .none); let _ ← fn "threading.Thread.start" [o]; return .none
    else do let _ ← fn "threading.Thread.start" [o]; return .none
  else do
    let p ← rd o "_parent"; let c ← fn "current_process"; let a ← lift (repA p); let b ← lift (repA c); fail (builtinX "RuntimeError" [] (parentText a b))
def DummyStartAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_parent" w s y fun p s => On (w.ask "current_process" [] s) y fun c s =>
  (p = c → Put o "_start_called" (.bool true) w s y fun s => ReadP o "_parent" w s y fun p s => Ut.Has p "_children" w s y fun b s =>
    (b = true → ReadP o "_parent" w s y fun p s => ReadP p "_children" w s y fun d s => ItemSet d o .none w s y fun s => On (w.ask "threading.Thread.start" [o] s) y fun _ s => y = (.ok .none, s)) ∧
    (¬b = true → On (w.ask "threading.Thread.start" [o] s) y fun _ s => y = (.ok .none, s))) ∧
  (¬p = c → ReadP o "_parent" w s y fun p s => On (w.ask "current_process" [] s) y fun c s => RepW w y .whole p s fun a s => RepW w y .whole c s fun b s =>
    y = (.error (builtinX "RuntimeError" [] (cs "Parent is " ++ (a ++ (cs " but current_process is " ++ b)))), s))
theorem dummyStart_iff {a w s y} : DummyStartAt a w s y ↔ Gives (dummyStart a) w s y := by
  unfold DummyStartAt dummyStart; pk
  refine step_iff (fun _ h => Ut.has_iff h) fun _ _ => ?_; pk
  try (refine step_iff (fun _ h => itemSet_iff h) fun _ _ => ?_; pk)
def dummyExit (o : V) : L V := do
  if (← is (← rd o "_start_called")) = true then do if (← is (← me o "is_alive")) = true then return .none else return .int 0
  else return .none
def DummyExitAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_start_called" w s y fun v s => Truth v w s y fun b s =>
  (b = true → MethK o "is_alive" [] [] w s y fun v s => Truth v w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → y = (.ok (.int 0), s))) ∧ (¬b = true → y = (.ok .none, s))
theorem dummyExit_iff {a w s y} : DummyExitAt a w s y ↔ Gives (dummyExit a) w s y := by unfold DummyExitAt dummyExit; pk
/-- The loop for the children that are left; c is the dict that they are taken out of. -/
def dropDead (c : V) : List V → L V | [] => return .none | p :: l => do if (← is (← me p "is_alive")) = true then dropDead c l else do let _ ← me c "pop" [p, .none]; dropDead c l
def DropDead (c : V) (w : World) (y : R V) : List V → S → Prop
  | [], s => y = (.ok .none, s)
  | p :: l, s => MethK p "is_alive" [] [] w s y fun v s => Truth v w s y fun b s => (b = true → DropDead c w y l s) ∧ (¬b = true → MethK c "pop" [p, .none] [] w s y fun _ s => DropDead c w y l s)
theorem dropDead_iff {c w} {y : R V} : ∀ {l s}, DropDead c w y l s ↔ Gives (dropDead c l) w s y
  | [], _ => gives_pure
  | _ :: _, _ => by unfold DropDead dropDead; pk <;> exact dropDead_iff
def liveKids (_ : Unit) : L V := do let c ← rd (← fn "current_process") "_children"; let l ← listL c; let _ ← dropDead c l; let l ← listL c; let v ← lift (newOf l); return v
def LiveKidsAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "current_process" [] s) y fun p s => ReadP p "_children" w s y fun c s => ListOf c w s y fun l s => Behind (fun r => DropDead c w r l s) y fun _ s => ListOf c w s y fun l s => NewOf l s y fun v s => y = (.ok v, s)
theorem liveKids_iff {a w s y} : LiveKidsAt a w s y ↔ Gives (liveKids a) w s y := by unfold LiveKidsAt liveKids; pk; refine behind_iff (fun _ => dropDead_iff) fun _ _ => ?_; pk
/-- freeze_support() (:75-76) and shutdown() (:119-120): `pass` -/
def passes (_ : Unit) : L V := return .none
def PassesAt (_ : Unit) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s)
theorem passes_iff {a w s y} : PassesAt a w s y ↔ Gives (passes a) w s y := gives_pure

/-! ### Namespace, Array, Value, Manager, Pool (dummy/__init__.py:82-124) -/
/-- kw is a dict that is made for the call; nothing can see it before update() gets it. -/
def spaceInit (a : V × Names) : L V := do let f ← rd (← rd a.1 "__dict__") "update"; let k ← lift (newM 0 (.dict (V.list (a.2.map fun p => V.list [.str p.1, p.2])))); let _ ← app f [k]; return .none
def SpaceInitAt (a : V × Names) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "__dict__" w s y fun d s => ReadP d "update" w s y fun f s => NewKw a.2 s y fun k s => Called f [k] [] w s y fun _ s => y = (.ok .none, s)
theorem spaceInit_iff {a w s y} : SpaceInitAt a w s y ↔ Gives (spaceInit a) w s y := by unfold SpaceInitAt spaceInit; pk; refine step_iff (fun _ h => newKw_iff h) fun _ _ => ?_; pk
/-- `bool(name.startswith('_'))`: bytes want bytes. -/
def lowName (n : V) : M Bool := if (rawIn n).isSome = true then raise (typeX (cs "startswith first arg must be bytes or a tuple of bytes, not str")) else Ut.edgeM "startswith" n (.str (cs "_"))
def LowName {β : Type} (n : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ((rawIn n).isSome = true → y = (.error (builtinX "TypeError" [] (cs "startswith first arg must be bytes or a tuple of bytes, not str")), s)) ∧ (¬(rawIn n).isSome = true → Ut.EdgeAt "startswith" n (.str (cs "_")) w s y K)
theorem lowName_iff {β : Type} {n w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : LowName n w s y K ↔ y = Then (lowName n w s) k := by
  unfold LowName lowName; rw [ite_run, then_ite]; exact if_iff Iff.rfl (Ut.edgeAt_iff h)
/-- The texts `name=value` of the names that do not begin with '_', in the order of the items -/
def shownOf : List V → List T → L (List T)
  | [], r => return r
  | x :: l, r => do
    let m ← lift (unpackS 2 x)
    if (← lift (lowName (nthV m 0))) = true then shownOf l r else do let n ← lift (strA (nthV m 0)); let v ← lift (repA (nthV m 1)); shownOf l (r ++ [n ++ (cs "=" ++ v)])
def ShownOf (w : World) (y : R V) (K : List T → S → Prop) : List V → List T → S → Prop
  | [], r, s => K r s
  | x :: l, r, s => UnpackS 2 x w s y fun m s => LowName (nthV m 0) w s y fun b s => (b = true → ShownOf w y K l r s) ∧ (¬b = true → StrA (nthV m 0) w s y fun n s => RepW w y .whole (nthV m 1) s fun v s => ShownOf w y K l (r ++ [n ++ (cs "=" ++ v)]) s)
theorem shownOf_iff {w} {y : R V} {K} {k : List T → L V} (h : ∀ v s, K v s ↔ Gives (k v) w s y) : ∀ {l r s}, ShownOf w y K l r s ↔ Gives (shownOf l r >>= k) w s y
  | [], r, s => by unfold ShownOf shownOf; exact (h _ _).trans pure_bind'
  | x :: l, r, s => by
    unfold ShownOf shownOf; rw [bind_bind]; refine step_iff (fun _ h => unpackS_iff h) fun m s => ?_
    rw [bind_bind]; refine step_iff (fun _ h => lowName_iff h) fun b s => ?_
    cases b with
    | true => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun n => absurd rfl n⟩⟩ (shownOf_iff h)
    | false =>
      refine Iff.trans ⟨fun g => g.2 (by decide), fun g => ⟨fun q => (by cases q), fun _ => g⟩⟩ ?_
      show _ ↔ Gives ((lift (strA (nthV m 0)) >>= _) >>= k) w s y
      rw [bind_bind]; refine step_iff (fun _ h => strA_iff h) fun _ _ => ?_
      rw [bind_bind]; exact step_iff (fun _ h => repW_iff h) fun _ _ => shownOf_iff h
def spaceRepr (o : V) : L V := do
  let l ← listL (← me (← rd o "__dict__") "items"); let r ← shownOf l []; let c ← rd (← rd o "__class__") "__name__"; let t ← lift (strA c); return .str (t ++ (cs "(" ++ (joinT (cs ", ") (sortNames r) ++ cs ")")))
/-- Joined t r: the texts of r one after the other with ', ' between them -/
def Joined : List T → T → Prop | [], t => t = [] | [a], t => t = a | a :: b :: l, t => ∃ u, Joined (b :: l) u ∧ t = a ++ (cs ", " ++ u)
theorem joined_iff : ∀ {l t}, Joined l t ↔ t = joinT (cs ", ") l
  | [], _ | [_], _ => Iff.rfl
  | a :: b :: l, t => by unfold Joined; simp only [joined_iff (l := b :: l), exists_eq_left]; exact Iff.rfl
def SpaceReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__dict__" w s y fun d s => MethK d "items" [] [] w s y fun i s => ListOf i w s y fun l s => ShownOf w y (fun r s => ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => StrA n w s y fun t s =>
  ∀ q u, Sorted r q → Joined q u → y = (.ok (.str (t ++ (cs "(" ++ (u ++ cs ")")))), s)) l [] s
theorem spaceRepr_iff {a w s y} : SpaceReprAt a w s y ↔ Gives (spaceRepr a) w s y := by
  unfold SpaceReprAt spaceRepr; pk; refine shownOf_iff fun r s => ?_; pk
  refine Iff.trans ?_ gives_pure
  simp only [sorted_iff, joined_iff]; exact ⟨fun h => h _ _ rfl rfl, fun h _ _ a b => by subst a; subst b; exact h⟩
/-- lock is not looked at. -/
def arrayNew (a : V × V × Option V) : L V := do let v ← fn "array.array" [a.1, a.2.1]; return v
def ArrayNewAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "array.array" [a.1, a.2.1] s) y fun v s => y = (.ok v, s)
theorem arrayNew_iff {a w s y} : ArrayNewAt a w s y ↔ Gives (arrayNew a) w s y := by unfold ArrayNewAt arrayNew; pk
/-- self, typecode, value, and lock, which is not looked at -/
def valueInit (a : V × V × V × Option V) : L V := do let _ ← sets a.1 "_typecode" a.2.1; let _ ← sets a.1 "_value" a.2.2.1; return .none
def ValueInitAt (a : V × V × V × Option V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_typecode" a.2.1 w s y fun s => Put a.1 "_value" a.2.2.1 w s y fun s => y = (.ok .none, s)
theorem valueInit_iff {a w s y} : ValueInitAt a w s y ↔ Gives (valueInit a) w s y := by unfold ValueInitAt valueInit; pk
def valueSet (a : V × V) : L V := do let _ ← sets a.1 "_value" a.2; return .none
def ValueSetAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_value" a.2 w s y fun s => y = (.ok .none, s)
theorem valueSet_iff {a w s y} : ValueSetAt a w s y ↔ Gives (valueSet a) w s y := by unfold ValueSetAt valueSet; pk
/-- Each member is made a text before the next one is read. -/
def valueRepr (o : V) : L V := do
  let n ← rd (← fn "type" [o]) "__name__"; let n ← lift (strA n); let a ← lift (repA (← rd o "_typecode")); let b ← lift (repA (← rd o "_value")); return .str (cs "<" ++ (n ++ (cs "(" ++ (a ++ (cs ", " ++ (b ++ cs ")>"))))))
def ValueReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s) y fun c s => ReadP c "__name__" w s y fun n s => StrA n w s y fun n s => ReadP o "_typecode" w s y fun a s => RepW w y .whole a s fun a s => ReadP o "_value" w s y fun b s => RepW w y .whole b s fun b s =>
  y = (.ok (.str (cs "<" ++ (n ++ (cs "(" ++ (a ++ (cs ", " ++ (b ++ cs ")>"))))))), s)
theorem valueRepr_iff {a w s y} : ValueReprAt a w s y ↔ Gives (valueRepr a) w s y := by
  unfold ValueReprAt valueRepr; pk
def theManager (_ : Unit) : L V := do let v ← lift (itemGet (← rd (cls "sys") "modules") (.str (cs "multiprocessing.dummy"))); return v
def TheManagerAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "modules" w s y fun m s => ItemGet m (.str (cs "multiprocessing.dummy")) w s y fun v s => y = (.ok v, s)
theorem theManager_iff {a w s y} : TheManagerAt a w s y ↔ Gives (theManager a) w s y := by unfold TheManagerAt theManager; pk
/-- processes, initializer, initargs -/
def threadPool (a : Option V × Option V × Option V) : L V := do
  let f ← fn "import" [st "..pool", V.list [st "ThreadPool"]]; let v ← app f [dflt a.1 .none, dflt a.2.1 .none, dflt a.2.2 (V.list [])]; return v
def ThreadPoolAt (a : Option V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ p i x, Arg a.1 .none p → Arg a.2.1 .none i → Arg a.2.2 (V.list []) x →
  On (w.ask "import" [.str (cs "..pool"), V.list [.str (cs "ThreadPool")]] s) y fun f s => Called f [p, i, x] [] w s y fun v s => y = (.ok v, s)
theorem threadPool_iff {a w s y} : ThreadPoolAt a w s y ↔ Gives (threadPool a) w s y := by
  unfold ThreadPoolAt threadPool; simp only [arg_iff]
  refine Iff.trans ⟨fun h => h _ _ _ rfl rfl rfl, fun h _ _ _ a b c => by subst a b c; exact h⟩ ?_; pk

/-! ### dummy/connection.py: Listener, Client, Pipe (:18-48) -/
/-- self, address, family, backlog; address and family are not looked at. -/
def listInit (a : V × Option V × Option V × Option V) : L V := do let q ← fn "Queue" [dflt a.2.2.2 (.int 1)]; let _ ← sets a.1 "_backlog_queue" q; return .none
def ListInitAt (a : V × Option V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.2.2.2 (.int 1) b → On (w.ask "Queue" [b] s) y fun q s => Put a.1 "_backlog_queue" q w s y fun s => y = (.ok .none, s)
theorem listInit_iff {a w s y} : ListInitAt a w s y ↔ Gives (listInit a) w s y := by unfold ListInitAt listInit; rw [one_iff fun _ => arg_iff]; pk
def acceptD (o : V) : L V := do let l ← starL (← me (← rd o "_backlog_queue") "get"); let v ← fn "Connection" l; return v
def AcceptDAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_backlog_queue" w s y fun q s => MethK q "get" [] [] w s y fun v s => StarL v w s y fun l s => On (w.ask "Connection" l s) y fun v s => y = (.ok v, s)
theorem acceptD_iff {a w s y} : AcceptDAt a w s y ↔ Gives (acceptD a) w s y := by unfold AcceptDAt acceptD; pk; refine starL_iff fun _ _ => ?_; pk
def listClose (o : V) : L V := do let _ ← sets o "_backlog_queue" .none; return .none
def ListCloseAt (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_backlog_queue" .none w s y fun s => y = (.ok .none, s)
theorem listClose_iff {a w s y} : ListCloseAt a w s y ↔ Gives (listClose a) w s y := by unfold ListCloseAt listClose; pk
/-- `return self` -/
def itself (o : V) : L V := return o
def ItselfAt (o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok o, s)
theorem itself_iff {a w s y} : ItselfAt a w s y ↔ Gives (itself a) w s y := gives_pure
/-- self and the three arguments, which are not looked at -/
def leaves (a : V × V × V × V) : L V := do let _ ← me a.1 "close"; return .none
def LeavesAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "close" [] [] w s y fun _ s => y = (.ok .none, s)
theorem leaves_iff {a w s y} : LeavesAt a w s y ↔ Gives (leaves a) w s y := by unfold LeavesAt leaves; pk
def clientD (a : V) : L V := do let i ← fn "Queue"; let o ← fn "Queue"; let _ ← me a "put" [V.list [o, i]]; let v ← fn "Connection" [i, o]; return v
def ClientDAt (a : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Queue" [] s) y fun i s => On (w.ask "Queue" [] s) y fun o s => MethK a "put" [V.list [o, i]] [] w s y fun _ s => On (w.ask "Connection" [i, o] s) y fun v s => y = (.ok v, s)
theorem clientD_iff {a w s y} : ClientDAt a w s y ↔ Gives (clientD a) w s y := by unfold ClientDAt clientD; pk
/-- duplex is not looked at. -/
def pipeD (_ : Option V) : L V := do let a ← fn "Queue"; let b ← fn "Queue"; let c ← fn "Connection" [a, b]; let d ← fn "Connection" [b, a]; return V.list [c, d]
def PipeDAt (_ : Option V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Queue" [] s) y fun a s => On (w.ask "Queue" [] s) y fun b s => On (w.ask "Connection" [a, b] s) y fun c s => On (w.ask "Connection" [b, a] s) y fun d s => y = (.ok (V.list [c, d]), s)
theorem pipeD_iff {a w s y} : PipeDAt a w s y ↔ Gives (pipeD a) w s y := by unfold PipeDAt pipeD; pk

/-! ### dummy/connection.py: Connection (:51-75) -/
/-- self, _in, _out -/
def connInit (a : V × V × V) : L V := do
  let _ ← sets a.1 "_out" a.2.2; let _ ← sets a.1 "_in" a.2.1; let p ← rd a.2.2 "put"; let _ ← sets a.1 "send" p; let _ ← sets a.1 "send_bytes" p; let g ← rd a.2.1 "get"; let _ ← sets a.1 "recv" g; let _ ← sets a.1 "recv_bytes" g; return .none
def ConnInitAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_out" a.2.2 w s y fun s => Put a.1 "_in" a.2.1 w s y fun s => ReadP a.2.2 "put" w s y fun p s => Put a.1 "send" p w s y fun s => Put a.1 "send_bytes" p w s y fun s =>
  ReadP a.2.1 "get" w s y fun g s => Put a.1 "recv" g w s y fun s => Put a.1 "recv_bytes" g w s y fun s => y = (.ok .none, s)
theorem connInit_iff {a w s y} : ConnInitAt a w s y ↔ Gives (connInit a) w s y := by unfold ConnInitAt connInit; pk
/-- `self._in.qsize() > 0` -/
def moreIn (o : V) : L V := do let n ← me (← rd o "_in") "qsize"; let v ← lift (gtM n (.int 0)); return v
def MoreIn (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_in" w s y fun q s => MethK q "qsize" [] [] w s y fun n s => GtAt n (.int 0) w s y fun v s => y = (.ok v, s)
theorem moreIn_iff {o w s y} : MoreIn o w s y ↔ Gives (moreIn o) w s y := by unfold MoreIn moreIn; pk; exact last_iff (gt_iff fun _ _ => Iff.rfl)
def zeroV : V := fltV (F64.ofInt 0)
/-- `self._in.not_empty.wait(t)` -/
def waitIn (o t : V) : L V := do let v ← me (← rd (← rd o "_in") "not_empty") "wait" [t]; return v
def WaitIn (o t : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_in" w s y fun q s => ReadP q "not_empty" w s y fun c s => MethK c "wait" [t] [] w s y fun v s => y = (.ok v, s)
theorem waitIn_iff {o t w s y} : WaitIn o t w s y ↔ Gives (waitIn o t) w s y := by unfold WaitIn waitIn; pk
def pollD (a : V × Option V) : L V := do
  let r ← moreIn a.1
  if (← is r) = true then return .bool true else do
    let r ← lift (leM (dflt a.2 zeroV) zeroV)
    if (← is r) = true then return .bool false else do let c ← rd (← rd a.1 "_in") "not_empty"; let _ ← withA c fun _ => waitIn a.1 (dflt a.2 zeroV); moreIn a.1
def PollDAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 (fltV (F64.ofInt 0)) t → Behind (MoreIn a.1 w s) y fun r s => Truth r w s y fun b s => (b = true → y = (.ok (.bool true), s)) ∧
  (¬b = true → LeM t (fltV (F64.ofInt 0)) w s y fun r s => Truth r w s y fun b s => (b = true → y = (.ok (.bool false), s)) ∧
    (¬b = true → ReadP a.1 "_in" w s y fun q s => ReadP q "not_empty" w s y fun c s => Behind (WithA c (fun _ s r => WaitIn a.1 t w s r) w s) y fun _ s => MoreIn a.1 w s y))
theorem pollD_iff {a w s y} : PollDAt a w s y ↔ Gives (pollD a) w s y := by
  unfold PollDAt pollD; rw [one_iff fun _ => arg_iff]; refine behind_iff (fun _ => moreIn_iff) fun _ _ => ?_; pk
  refine step_iff (fun _ h => leM_iff h) fun _ _ => ?_; pk
  exact behind_iff (fun _ => withA_iff fun _ _ _ => waitIn_iff) fun _ _ => moreIn_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du
