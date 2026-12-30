import PyLean.TextLibs.Sy.Sem

/-! Lib/multiprocessing/process.py, CPython 3.15.2: the public functions, and BaseProcess but for __repr__ and _bootstrap (:37-264), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Pr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `{}`: a dict that is new -/
def newD : M V := newM 0 (.dict .nil)
def NewD {β : Type} (s : S) (_ : R β) (K : V → S → Prop) : Prop := K (newV s 0 (.dict .nil)) s
theorem newD_iff {β : Type} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NewD s y K ↔ y = Then (newD w s) k := h _ _
macro "pk" : tactic => `(tactic| repeat' first
  | with_reducible refine step_iff (fun _ h => newD_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => newOf_iff h) fun _ _ => ?_
  | cp1
  | with_reducible exact last_iff (newOf_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (plusAt_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (gP_iff fun _ _ => Iff.rfl)
  | exact gives_raise)

/-! ### The public functions (:37-65) -/
/-- current_process() and parent_process() give the global n. -/
def ownGlobal (n : String) (_ : Unit) : L V := do let v ← lift (gP n); return v
def OwnGlobalAt (n : String) (_ : Unit) (_ : World) (s : S) (y : R V) : Prop := GPAt n s y fun v s => y = (.ok v, s)
theorem ownGlobal_iff {n a w s y} : OwnGlobalAt n a w s y ↔ Gives (ownGlobal n a) w s y := by unfold OwnGlobalAt ownGlobal; pk
def activeKids (_ : Unit) : L V := do let _ ← fn "_cleanup"; let l ← listL (← lift (gP "_children")); let v ← lift (newOf l); return v
def ActiveKidsAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_cleanup" [] s) y fun _ s => GPAt "_children" s y fun c s => ListOf c w s y fun l s => NewOf l s y fun v s => y = (.ok v, s)
theorem activeKids_iff {a w s y} : ActiveKidsAt a w s y ↔ Gives (activeKids a) w s y := by unfold ActiveKidsAt activeKids; pk
/-- `_children.discard(o)` and what is given behind it -/
def dropKid (o r : V) : L V := do let _ ← me (← lift (gP "_children")) "discard" [o]; return r
def DropKid (o r : V) (w : World) (s : S) (y : R V) : Prop := GPAt "_children" s y fun c s => MethK c "discard" [o] [] w s y fun _ s => y = (.ok r, s)
theorem dropKid_iff {o r w s y} : DropKid o r w s y ↔ Gives (dropKid o r) w s y := by unfold DropKid dropKid; pk
/-- The body of the loop for the process p: its _popen is read once. -/
def cleanOne (p : V) : L V := do
  let c ← rd p "_popen"
  if (← is c) = true then do let r ← me c "poll"; if r = .none then return .none else dropKid p .none
  else return .none
def CleanOne (p : V) (w : World) (s : S) (y : R V) : Prop := ReadP p "_popen" w s y fun c s => Truth c w s y fun b s => (b = true → MethK c "poll" [] [] w s y fun r s => (r = .none → y = (.ok .none, s)) ∧ (¬r = .none → DropKid p .none w s y)) ∧ (¬b = true → y = (.ok .none, s))
theorem cleanOne_iff {p w s y} : CleanOne p w s y ↔ Gives (cleanOne p) w s y := by unfold CleanOne cleanOne; pk; exact dropKid_iff
def cleanAll : List V → L V | [] => return .none | p :: l => do let _ ← cleanOne p; cleanAll l
def CleanAll (w : World) (y : R V) : List V → S → Prop | [], s => y = (.ok .none, s) | p :: l, s => Behind (CleanOne p w s) y fun _ s => CleanAll w y l s
theorem cleanAll_iff {w} {y : R V} : ∀ {l s}, CleanAll w y l s ↔ Gives (cleanAll l) w s y
  | [], _ => gives_pure
  | _ :: _, _ => by unfold CleanAll cleanAll; exact behind_iff (fun _ => cleanOne_iff) fun _ _ => cleanAll_iff
/-- The list is made before the loop begins. -/
def cleanup (_ : Unit) : L V := do let l ← listL (← lift (gP "_children")); cleanAll l
def CleanupAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := GPAt "_children" s y fun c s => ListOf c w s y fun l s => CleanAll w y l s
theorem cleanup_iff {a w s y} : CleanupAt a w s y ↔ Gives (cleanup a) w s y := by unfold CleanupAt cleanup; pk; exact cleanAll_iff

/-! ### BaseProcess (:77-264) -/
def noPopen (_ : V) : L V := fail (builtinX "NotImplementedError" ["RuntimeError"] [])
def NoPopenAt (_ : V) (_ : World) (s : S) (y : R V) : Prop := y = (.error (builtinX "NotImplementedError" ["RuntimeError"] []), s)
theorem noPopen_iff {a w s y} : NoPopenAt a w s y ↔ Gives (noPopen a) w s y := gives_raise
/-- `assert b, t` and what follows -/
def must (b : Bool) (t : String) (p : L V) : L V := if b = true then p else fail (builtinX "AssertionError" [] (cs t))
def Must (b : Bool) (t : String) (s : S) (y : R V) (K : Prop) : Prop := (b = true → K) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] (cs t)), s))
theorem must_iff {b t p w s y K} (h : K ↔ Gives p w s y) : Must b t s y K ↔ Gives (must b t p) w s y := by unfold Must must; exact gives_if h gives_raise
/-- `':'.join(str(i) for i in self._identity)`: a StopIteration that leaves the generator is a RuntimeError. -/
def colons : List T → T | [] => [] | [a] => a | a :: l => a ++ (cs ":" ++ colons l)
theorem gives_ret {α : Type} {m : L α} {w s y} : Gives (m >>= fun a => pure a) w s y ↔ Gives m w s y := by
  rw [gives_bind]; constructor
  · rintro ⟨⟨e | a, t⟩, h, g⟩
    · have g : y = (.error e, t) := g
      rw [g]; exact h
    · rw [gives_pure.2 g]; exact h
  · intro h; refine ⟨y, h, ?_⟩
    rcases y with ⟨e | a, t⟩
    · exact rfl
    · exact gives_pure.1 rfl
/-- One turn of the generator: str() of the member -/
def TextTurn (l : List T) (x : V) (w : World) (s : S) (r : R (List T)) : Prop := StrA x w s r fun t s => r = (.ok (l ++ [t]), s)
/-- iter() is called where the generator is made, so that its own StopIteration goes on as it is. -/
def strAll (v : V) : L (List T) := do
  let q ← lift (srcM v)
  match ← tryL (loop (forTurn fun l x => do let t ← lift (strA x); return l ++ [t]) (q, [])) ["StopIteration"] with | .inl _ => fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration")) | .inr l => return l
def StrAll (v : V) (w : World) (s : S) (y : R (List T)) : Prop := Source v w s y fun q s => Caught (Runs (ForTurn (fun l x s r => TextTurn l x w s r) w) (q, []) s) ["StopIteration"] y
  (fun _ s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) fun l s => y = (.ok l, s)
theorem strAll_iff {v w s y} : StrAll v w s y ↔ Gives (strAll v) w s y := by
  unfold StrAll strAll; exact step_iff (fun _ h => source_iff h) fun q s =>
    caught_iff (fun _ => gives_loop (forTurn_iff fun _ _ _ _ => by unfold TextTurn; pk)) (fun _ _ => gives_raise) fun _ _ => gives_pure
structure ProcArgs where
  self : V
  group : Option V := none
  target : Option V := none
  name : Option V := none
  args : Option V := none
  kwargs : Option V := none
  daemon : Option V := none
/-- The last part of __init__(): daemon and _dangling -/
def initEnd (o d : V) : L V := do
  if d = .none then do let _ ← me (cls "_dangling") "add" [o]; return .none else do let _ ← sets o "daemon" d; let _ ← me (cls "_dangling") "add" [o]; return .none
def InitEnd (o d : V) (w : World) (s : S) (y : R V) : Prop := (d = .none → MethK (.meth (cs "_dangling")) "add" [o] [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬d = .none → Put o "daemon" d w s y fun s => MethK (.meth (cs "_dangling")) "add" [o] [] w s y fun _ s => y = (.ok .none, s))
theorem initEnd_iff {o d w s y} : InitEnd o d w s y ↔ Gives (initEnd o d) w s y := by unfold InitEnd initEnd; pk
/-- The name: the one given when it is true, else that of the class, '-' and the numbers of the identity -/
def initName (o n d : V) : L V := do
  if (← is n) = true then do let _ ← sets o "_name" n; initEnd o d
  else do
    let c ← rd (← fn "type" [o]) "__name__"; let a ← lift (plusM "+" c (.str (cs "-"))); let l ← strAll (← rd o "_identity")
    let v ← lift (plusM "+" a (.str (colons l))); let _ ← sets o "_name" v; initEnd o d
def InitName (o n d : V) (w : World) (s : S) (y : R V) : Prop := Truth n w s y fun b s => (b = true → Put o "_name" n w s y fun s => InitEnd o d w s y) ∧ (¬b = true → On (w.ask "type" [o] s) y fun c s => ReadP c "__name__" w s y fun c s =>
  PlusAt "+" c (.str (cs "-")) w s y fun a s => ReadP o "_identity" w s y fun i s => Behind (StrAll i w s) y fun l s => PlusAt "+" a (.str (colons l)) w s y fun v s => Put o "_name" v w s y fun s => InitEnd o d w s y)
theorem initName_iff {o n d w s y} : InitName o n d w s y ↔ Gives (initName o n d) w s y := by
  unfold InitName initName; pk
  · exact initEnd_iff
  · exact behind_iff (fun _ => strAll_iff) fun _ _ => by pk; exact initEnd_iff
/-- kwargs: a new dict of what dict() makes of it when it is true, else a new empty one -/
def initKw (o k n d : V) : L V := do
  if (← is k) = true then do let v ← fn "dict" [k]; let _ ← sets o "_kwargs" v; initName o n d else do let v ← lift newD; let _ ← sets o "_kwargs" v; initName o n d
def InitKw (o k n d : V) (w : World) (s : S) (y : R V) : Prop := Truth k w s y fun b s => (b = true → On (w.ask "dict" [k] s) y fun v s => Put o "_kwargs" v w s y fun s => InitName o n d w s y) ∧ (¬b = true → NewD s y fun v s => Put o "_kwargs" v w s y fun s => InitName o n d w s y)
theorem initKw_iff {o k n d w s y} : InitKw o k n d w s y ↔ Gives (initKw o k n d) w s y := by unfold InitKw initKw; pk <;> exact initName_iff
def procInit (a : ProcArgs) : L V :=
  must (decide (dflt a.group V.none = V.none)) "group argument must be None for now" do
    let c ← fn "next" [← lift (gP "_process_counter")]; let i ← lift (plusM "+" (← rd (← lift (gP "_current_process")) "_identity") (V.list [c])); let _ ← sets a.self "_identity" i
    let g ← me (← rd (← lift (gP "_current_process")) "_config") "copy"; let _ ← sets a.self "_config" g; let p ← fn "os.getpid"; let _ ← sets a.self "_parent_pid" p
    let m ← rd (← lift (gP "_current_process")) "name"; let _ ← sets a.self "_parent_name" m; let _ ← sets a.self "_popen" .none; let _ ← sets a.self "_closed" (.bool false); let _ ← sets a.self "_target" (dflt a.target .none)
    let l ← listL (dflt a.args (V.list [])); let _ ← sets a.self "_args" (V.list l); initKw a.self (dflt a.kwargs .none) (dflt a.name .none) (dflt a.daemon .none)
def ProcInitAt (a : ProcArgs) (w : World) (s : S) (y : R V) : Prop := ∀ g, Arg a.group .none g → ∀ t, Arg a.target .none t → ∀ n, Arg a.name .none n → ∀ x, Arg a.args (V.list []) x → ∀ k, Arg a.kwargs .none k → ∀ d, Arg a.daemon .none d →
  Must (decide (g = V.none)) "group argument must be None for now" s y (GPAt "_process_counter" s y fun c s => On (w.ask "next" [c] s) y fun c s => GPAt "_current_process" s y fun p s => ReadP p "_identity" w s y fun i s => PlusAt "+" i (V.list [c]) w s y fun i s =>
    Put a.self "_identity" i w s y fun s => GPAt "_current_process" s y fun p s => ReadP p "_config" w s y fun g s => MethK g "copy" [] [] w s y fun g s => Put a.self "_config" g w s y fun s => On (w.ask "os.getpid" [] s) y fun p s => Put a.self "_parent_pid" p w s y fun s =>
    GPAt "_current_process" s y fun p s => ReadP p "name" w s y fun m s => Put a.self "_parent_name" m w s y fun s => Put a.self "_popen" .none w s y fun s => Put a.self "_closed" (.bool false) w s y fun s => Put a.self "_target" t w s y fun s =>
    ListOf x w s y fun l s => Put a.self "_args" (V.list l) w s y fun s => InitKw a.self k n d w s y)
theorem procInit_iff {a w s y} : ProcInitAt a w s y ↔ Gives (procInit a) w s y := by
  unfold ProcInitAt procInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]
  refine must_iff ?_; pk; exact initKw_iff
def checkOpen (o : V) : L V := do if (← is (← rd o "_closed")) = true then fail (builtinX "ValueError" [] (cs "process object is closed")) else return .none
def CheckOpenAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_closed" w s y fun c s => Truth c w s y fun b s => (b = true → y = (.error (builtinX "ValueError" [] (cs "process object is closed")), s)) ∧ (¬b = true → y = (.ok .none, s))
theorem checkOpen_iff {a w s y} : CheckOpenAt a w s y ↔ Gives (checkOpen a) w s y := by unfold CheckOpenAt checkOpen; pk
/-- `self._target(*self._args, **self._kwargs)`; what it answers is not given. `**` is looked at first, then `*` is gone through, one member after the other. -/
def runM (o : V) : L V := do
  if (← is (← rd o "_target")) = true then do let f ← rd o "_target"; let x ← rd o "_args"; let k ← rd o "_kwargs"; let _ ← lift (namesM k); let l ← starL x; let _ ← lift (starCall f (V.list l) k); return .none else return .none
def RunAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_target" w s y fun t s => Truth t w s y fun b s => (b = true → ReadP o "_target" w s y fun f s => ReadP o "_args" w s y fun x s => ReadP o "_kwargs" w s y fun k s => NamesAt k s y fun _ s => StarL x w s y fun l s => StarCall f (V.list l) k w s y fun _ s => y = (.ok .none, s)) ∧
  (¬b = true → y = (.ok .none, s))
theorem runM_iff {a w s y} : RunAt a w s y ↔ Gives (runM a) w s y := by unfold RunAt runM; pk; refine step_iff (fun _ h => namesM_iff h) fun _ _ => starL_iff fun _ _ => ?_; pk
/-- `assert self._parent_pid == os.getpid(), t` and what follows -/
def ownChild (o : V) (t : String) (p : L V) : L V := do let i ← rd o "_parent_pid"; let j ← fn "os.getpid"; let b ← is (← lift (eqM i j)); must b t p
def OwnChild (o : V) (t : String) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := ReadP o "_parent_pid" w s y fun i s => On (w.ask "os.getpid" [] s) y fun j s => Compared i j w s y fun e s => Truth e w s y fun b s => Must b t s y (K s)
theorem ownChild_iff {o t p w s y K} (h : ∀ s, K s ↔ Gives p w s y) : OwnChild o t w s y K ↔ Gives (ownChild o t p) w s y := by unfold OwnChild ownChild; pk; exact must_iff (h _)
def startM (o : V) : L V := do
  let _ ← me o "_check_closed"; let p ← rd o "_popen"
  must (decide (p = .none)) "cannot start a process twice" <| ownChild o "can only start a process object created by current process" do
    let d ← is (← me (← rd (← lift (gP "_current_process")) "_config") "get" [.str (cs "daemon")])
    must (!d) "daemonic processes are not allowed to have children" do
      let _ ← fn "_cleanup"; let p ← me o "_Popen" [o]; let _ ← sets o "_popen" p; let t ← rd (← rd o "_popen") "sentinel"; let _ ← sets o "_sentinel" t
      let _ ← fn "delattr" [o, .str (cs "_target")]; let _ ← fn "delattr" [o, .str (cs "_args")]; let _ ← fn "delattr" [o, .str (cs "_kwargs")]; let _ ← me (← lift (gP "_children")) "add" [o]; return .none
def StartAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_check_closed" [] [] w s y fun _ s => ReadP o "_popen" w s y fun p s => Must (decide (p = .none)) "cannot start a process twice" s y <|
  OwnChild o "can only start a process object created by current process" w s y fun s => GPAt "_current_process" s y fun c s => ReadP c "_config" w s y fun g s => MethK g "get" [.str (cs "daemon")] [] w s y fun d s => Truth d w s y fun d s =>
  Must (!d) "daemonic processes are not allowed to have children" s y <| On (w.ask "_cleanup" [] s) y fun _ s => MethK o "_Popen" [o] [] w s y fun p s => Put o "_popen" p w s y fun s => ReadP o "_popen" w s y fun p s => ReadP p "sentinel" w s y fun t s => Put o "_sentinel" t w s y fun s =>
  On (w.ask "delattr" [o, .str (cs "_target")] s) y fun _ s => On (w.ask "delattr" [o, .str (cs "_args")] s) y fun _ s => On (w.ask "delattr" [o, .str (cs "_kwargs")] s) y fun _ s => GPAt "_children" s y fun c s => MethK c "add" [o] [] w s y fun _ s => y = (.ok .none, s)
theorem startM_iff {a w s y} : StartAt a w s y ↔ Gives (startM a) w s y := by unfold StartAt startM; pk; refine must_iff (ownChild_iff fun _ => ?_); pk; refine must_iff ?_; pk
/-- interrupt(), terminate() and kill(): the method n of self._popen -/
def tellPopen (n : String) (o : V) : L V := do let _ ← me o "_check_closed"; let _ ← me (← rd o "_popen") n; return .none
def TellPopenAt (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_check_closed" [] [] w s y fun _ s => ReadP o "_popen" w s y fun p s => MethK p n [] [] w s y fun _ s => y = (.ok .none, s)
theorem tellPopen_iff {n a w s y} : TellPopenAt n a w s y ↔ Gives (tellPopen n a) w s y := by unfold TellPopenAt tellPopen; pk
/-- a is self and timeout. -/
def joinM (a : V × Option V) : L V := do
  let _ ← me a.1 "_check_closed"
  ownChild a.1 "can only join a child process" do
    let p ← rd a.1 "_popen"
    must (!decide (p = .none)) "can only join a started process" do let r ← me (← rd a.1 "_popen") "wait" [dflt a.2 .none]; if r = .none then return .none else dropKid a.1 .none
def JoinMAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 .none t → MethK a.1 "_check_closed" [] [] w s y fun _ s => OwnChild a.1 "can only join a child process" w s y fun s => ReadP a.1 "_popen" w s y fun p s =>
  Must (!decide (p = .none)) "can only join a started process" s y <| ReadP a.1 "_popen" w s y fun p s => MethK p "wait" [t] [] w s y fun r s => (r = .none → y = (.ok .none, s)) ∧ (¬r = .none → DropKid a.1 .none w s y)
theorem joinM_iff {a w s y} : JoinMAt a w s y ↔ Gives (joinM a) w s y := by unfold JoinMAt joinM; rw [one_iff fun _ => arg_iff]; pk; refine ownChild_iff fun _ => ?_; pk; refine must_iff ?_; pk; exact dropKid_iff
def isAlive (o : V) : L V := do
  let _ ← me o "_check_closed"
  if o = (← lift (gP "_current_process")) then return .bool true else
    ownChild o "can only test a child process" do
      if (← rd o "_popen") = .none then return .bool false else do let r ← me (← rd o "_popen") "poll"; if r = .none then return .bool true else dropKid o (.bool false)
def IsAliveAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_check_closed" [] [] w s y fun _ s => GPAt "_current_process" s y fun c s => (o = c → y = (.ok (.bool true), s)) ∧ (¬o = c → OwnChild o "can only test a child process" w s y fun s =>
  ReadP o "_popen" w s y fun p s => (p = .none → y = (.ok (.bool false), s)) ∧ (¬p = .none → ReadP o "_popen" w s y fun p s => MethK p "poll" [] [] w s y fun r s => (r = .none → y = (.ok (.bool true), s)) ∧ (¬r = .none → DropKid o (.bool false) w s y)))
theorem isAlive_iff {a w s y} : IsAliveAt a w s y ↔ Gives (isAlive a) w s y := by unfold IsAliveAt isAlive; pk; refine ownChild_iff fun _ => ?_; pk; exact dropKid_iff
def runningT : String := "Cannot close a process while it is still running. You should first call join() or terminate()."
def closeM (o : V) : L V := do
  if (← rd o "_popen") = .none then do let _ ← sets o "_closed" (.bool true); return .none
  else do
    if (← me (← rd o "_popen") "poll") = .none then fail (builtinX "ValueError" [] (cs runningT))
    else do let _ ← me (← rd o "_popen") "close"; let _ ← sets o "_popen" .none; let _ ← fn "delattr" [o, .str (cs "_sentinel")]; let _ ← me (← lift (gP "_children")) "discard" [o]; let _ ← sets o "_closed" (.bool true); return .none
def CloseAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_popen" w s y fun p s => (p = .none → Put o "_closed" (.bool true) w s y fun s => y = (.ok .none, s)) ∧ (¬p = .none → ReadP o "_popen" w s y fun p s => MethK p "poll" [] [] w s y fun r s =>
  (r = .none → y = (.error (builtinX "ValueError" [] (cs "Cannot close a process while it is still running. You should first call join() or terminate().")), s)) ∧ (¬r = .none → ReadP o "_popen" w s y fun p s => MethK p "close" [] [] w s y fun _ s => Put o "_popen" .none w s y fun s =>
    On (w.ask "delattr" [o, .str (cs "_sentinel")] s) y fun _ s => GPAt "_children" s y fun c s => MethK c "discard" [o] [] w s y fun _ s => Put o "_closed" (.bool true) w s y fun s => y = (.ok .none, s)))
theorem closeM_iff {a w s y} : CloseAt a w s y ↔ Gives (closeM a) w s y := by unfold CloseAt closeM; pk
/-! #### The properties -/
/-- BaseProcess.name and _ParentProcess.ident: the attribute n of self -/
def ownField (n : String) (o : V) : L V := do let v ← rd o n; return v
def OwnFieldAt (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun v s => y = (.ok v, s)
theorem ownField_iff {n a w s y} : OwnFieldAt n a w s y ↔ Gives (ownField n a) w s y := by unfold OwnFieldAt ownField; pk
def isText : V → Bool | .str _ => true | _ => false
/-- a is self and the new name. -/
def nameSet (a : V × V) : L V := must (isText a.2) "name must be a string" do let _ ← sets a.1 "_name" a.2; return .none
def NameSetAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ((∃ t, a.2 = .str t) → Put a.1 "_name" a.2 w s y fun s => y = (.ok .none, s)) ∧ ((¬∃ t, a.2 = .str t) → y = (.error (builtinX "AssertionError" [] (cs "name must be a string")), s))
theorem nameSet_iff {a w s y} : NameSetAt a w s y ↔ Gives (nameSet a) w s y := by
  have e : (∃ t, a.2 = .str t) ↔ isText a.2 = true := by cases a.2 <;> simp [isText]
  unfold NameSetAt nameSet; rw [e]; exact must_iff (by pk)
def daemonGet (o : V) : L V := do let v ← me (← rd o "_config") "get" [.str (cs "daemon"), .bool false]; return v
def DaemonGetAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_config" w s y fun c s => MethK c "get" [.str (cs "daemon"), .bool false] [] w s y fun v s => y = (.ok v, s)
theorem daemonGet_iff {a w s y} : DaemonGetAt a w s y ↔ Gives (daemonGet a) w s y := by unfold DaemonGetAt daemonGet; pk
/-- a is self and daemonic. -/
def daemonSet (a : V × V) : L V := do let p ← rd a.1 "_popen"; must (decide (p = .none)) "process has already started" do let c ← rd a.1 "_config"; let _ ← lift (itemSet c (.str (cs "daemon")) a.2); return .none
def DaemonSetAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_popen" w s y fun p s => Must (decide (p = .none)) "process has already started" s y <| ReadP a.1 "_config" w s y fun c s => ItemSet c (.str (cs "daemon")) a.2 w s y fun s => y = (.ok .none, s)
theorem daemonSet_iff {a w s y} : DaemonSetAt a w s y ↔ Gives (daemonSet a) w s y := by unfold DaemonSetAt daemonSet; pk; refine must_iff ?_; pk
def keyGet (o : V) : L V := do let c ← rd o "_config"; let v ← lift (itemGet c (.str (cs "authkey"))); return v
def KeyGetAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_config" w s y fun c s => ItemGet c (.str (cs "authkey")) w s y fun v s => y = (.ok v, s)
theorem keyGet_iff {a w s y} : KeyGetAt a w s y ↔ Gives (keyGet a) w s y := by unfold KeyGetAt keyGet; pk
/-- a is self and authkey. -/
def keySet (a : V × V) : L V := do let k ← fn "AuthenticationString" [a.2]; let c ← rd a.1 "_config"; let _ ← lift (itemSet c (.str (cs "authkey")) k); return .none
def KeySetAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "AuthenticationString" [a.2] s) y fun k s => ReadP a.1 "_config" w s y fun c s => ItemSet c (.str (cs "authkey")) k w s y fun s => y = (.ok .none, s)
theorem keySet_iff {a w s y} : KeySetAt a w s y ↔ Gives (keySet a) w s y := by unfold KeySetAt keySet; pk
def exitGet (o : V) : L V := do
  let _ ← me o "_check_closed"
  if (← rd o "_popen") = .none then do let v ← rd o "_popen"; return v else do let v ← me (← rd o "_popen") "poll"; return v
def ExitGetAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_check_closed" [] [] w s y fun _ s => ReadP o "_popen" w s y fun p s => (p = .none → ReadP o "_popen" w s y fun v s => y = (.ok v, s)) ∧
  (¬p = .none → ReadP o "_popen" w s y fun p s => MethK p "poll" [] [] w s y fun v s => y = (.ok v, s))
theorem exitGet_iff {a w s y} : ExitGetAt a w s y ↔ Gives (exitGet a) w s y := by unfold ExitGetAt exitGet; pk
def identGet (o : V) : L V := do
  let _ ← me o "_check_closed"
  if o = (← lift (gP "_current_process")) then do let v ← fn "os.getpid"; return v else do let p ← rd o "_popen"; if (← is p) = true then do let v ← rd (← rd o "_popen") "pid"; return v else return p
def IdentGetAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_check_closed" [] [] w s y fun _ s => GPAt "_current_process" s y fun c s => (o = c → On (w.ask "os.getpid" [] s) y fun v s => y = (.ok v, s)) ∧
  (¬o = c → ReadP o "_popen" w s y fun p s => Truth p w s y fun b s => (b = true → ReadP o "_popen" w s y fun q s => ReadP q "pid" w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → y = (.ok p, s)))
theorem identGet_iff {a w s y} : IdentGetAt a w s y ↔ Gives (identGet a) w s y := by unfold IdentGetAt identGet; pk
def sentinelGet (o : V) : L V := do
  let _ ← me o "_check_closed"
  match ← tryL (do let v ← rd o "_sentinel"; return v) ["AttributeError"] with | .inl _ => fail (builtinX "ValueError" [] (cs "process not started")) | .inr v => return v
def SentinelGetAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_check_closed" [] [] w s y fun _ s => Caught (fun r : R V => ReadP o "_sentinel" w s r fun v s => r = (.ok v, s)) ["AttributeError"] y
  (fun _ s => y = (.error (builtinX "ValueError" [] (cs "process not started")), s)) fun v s => y = (.ok v, s)
theorem sentinelGet_iff {a w s y} : SentinelGetAt a w s y ↔ Gives (sentinelGet a) w s y := by unfold SentinelGetAt sentinelGet; pk
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Pr
