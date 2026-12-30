import PyLean.TextLibs.Mu.WrongLog

/-! Lib/multiprocessing/util.py: wrong functions that the laws of Mu/Fin.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _run_after_forkers and register_after_fork -/
def RunAfterL (p : Unit → M V) : Prop := Obeys RunAfterAt p
def item (i f x : Nat) : V := V.list [V.list [.int i, .int 5, .obj f], .obj x]
def raW (l : List V) (r : List A := [ok]) : World := slW [] [("items", [lst l]), ("", r)]
def exc (c : String) : A := oops c ["Exception"]
/-- The functions run as they stand in the dict; or the last registered first. -/
theorem runAfter_wrong1 : ¬RunAfterL (fun _ => do Ut.eachM afterOne (← iterM (← meth (← gM "_afterfork_registry") "items")); return .none) := wu runAfter_iff () (raW [item 2 6 7, item 1 8 9]) gU (by decide +kernel)
theorem runAfter_wrong2 : ¬RunAfterL (fun _ => do let l ← iterM (← meth (← gM "_afterfork_registry") "items"); Ut.eachM afterOne (sorts (fun a b => earlier b a) l); return .none) := wu runAfter_iff () (raW [item 1 6 7, item 2 8 9]) gU (by decide +kernel)
/-- An exception ends the loop; or it is not told. -/
theorem runAfter_wrong3 : ¬RunAfterL (fun _ => do let l ← iterM (← meth (← gM "_afterfork_registry") "items"); Ut.eachM (fun p => do let (k, x) ← unpackTwo p; match funcOf k with | some f => do let _ ← callV f [x]; return () | none => return ()) l; return .none) := wu runAfter_iff () (raW [item 1 6 7] [exc "ValueError"]) gU (by decide +kernel)
theorem runAfter_wrong4 : ¬RunAfterL (fun a => skip "info" (runAfter a)) := wu runAfter_iff () (raW [item 1 6 7] [exc "ValueError"]) gU (by decide +kernel)
/-- The object is not given to its function. -/
theorem runAfter_wrong5 : ¬RunAfterL (fun a => said (List.take 1) (runAfter a)) := wu runAfter_iff () (raW [item 1 6 7]) gU (by decide +kernel)
def RegisterAfterL (p : V × V → M V) : Prop := Obeys RegisterAfterAt p
def rgW : World := slW [] [("next", [int 3]), ("id", [int 77])]
/-- The key has no id: two objects are kept apart all the same, but it is another key; or no number, so that there is no order. -/
theorem registerAfter_wrong1 : ¬RegisterAfterL (fun a => reArg "[]=" (fun l => match l with | [g, _, v] => [g, V.list [.int 3, a.2], v] | l => l) (registerAfter a)) := wu registerAfter_iff (.obj 1, .obj 2) rgW gU (by decide +kernel)
theorem registerAfter_wrong2 : ¬RegisterAfterL (fun a => reArg "[]=" (fun l => match l with | [g, _, v] => [g, V.list [.int 77, a.2], v] | l => l) (registerAfter a)) := wu registerAfter_iff (.obj 1, .obj 2) rgW gU (by decide +kernel)
theorem registerAfter_wrong3 : ¬RegisterAfterL (fun a => registerAfter (a.2, a.1)) := wu registerAfter_iff (.obj 1, .obj 2) rgW gU (by decide +kernel)
theorem registerAfter_wrong4 : ¬RegisterAfterL (fun a => lacking (isFn "[]=") (registerAfter a)) := wu registerAfter_iff (.obj 1, .obj 2) rgW gU (by decide +kernel)
/-- Numbers are taken from the counter of the finalizers. -/
theorem registerAfter_wrong5 : ¬RegisterAfterL (fun a => reArg "next" (fun _ => [cls "_finalizer_counter"]) (registerAfter a)) := wu registerAfter_iff (.obj 1, .obj 2) rgW gU (by decide +kernel)

/-! ### Finalize.__init__ -/
def FinInitL (p : V × V × FinArgs → M V) : Prop := Obeys FinInitAt p
def inW (ref : A := o 8) : World := slW [("_key", tuple [.int 1, .int 3])] [("next", [int 3]), ("os.getpid", [int 5]), ("weakref.ref", [ref])]
def inA (obj : V := .obj 2) (a k p : Option V := none) : V × V × FinArgs := (me1, obj, ⟨.obj 6, a, k, p⟩)
theorem finInit_wrong1 : ¬FinInitL (fun a => finInit (a.1, a.2.1, { a.2.2 with exitpriority := some (dflt a.2.2.exitpriority (.int 0)) })) := wu finInit_iff inA inW gU (by decide +kernel)
theorem finInit_wrong2 : ¬FinInitL (fun a => finInit (a.1, a.2.1, { a.2.2 with args := none })) := wu finInit_iff (inA (a := some (V.list [.int 7]))) inW gU (by decide +kernel)
theorem finInit_wrong3 : ¬FinInitL (fun a => finInit (a.1, a.2.1, { a.2.2 with kwargs := none })) := wu finInit_iff (inA (k := some (.obj 7))) inW gU (by decide +kernel)
/-- No object and no priority is let through; or a text as the priority. -/
theorem finInit_wrong4 : ¬FinInitL (fun a => if a.2.1 = .none then finInit (a.1, a.2.1, { a.2.2 with exitpriority := some (dflt a.2.2.exitpriority (.int 0)) }) else finInit a) := wu finInit_iff (inA .none) inW gU (by decide +kernel)
theorem finInit_wrong5 : ¬FinInitL (fun a => finRest a.1 a.2.2) := wu finInit_iff (inA .none (p := some (st "1"))) inW gU (by decide +kernel)
/-- The object is not watched; or without the callback. -/
theorem finInit_wrong6 : ¬FinInitL (fun a => finRest a.1 a.2.2) := wu finInit_iff inA inW gU (by decide +kernel)
theorem finInit_wrong7 : ¬FinInitL (fun a => reArg "weakref.ref" (List.take 1) (finInit a)) := wu finInit_iff inA inW gU (by decide +kernel)
/-- The key has the number first. -/
theorem finInit_wrong8 : ¬FinInitL (fun a => setAs "_key" (V.list [.int 3, dflt a.2.2.exitpriority .none]) (finInit a)) := wu finInit_iff (inA (p := some (.int 9))) inW gU (by decide +kernel)
theorem finInit_wrong9 : ¬FinInitL (fun a => noSet "_pid" (finInit a)) := wu finInit_iff inA inW gU (by decide +kernel)
/-- kwargs stays None. -/
theorem finInit_wrong10 : ¬FinInitL (fun a => setAs "_kwargs" .none (finInit a)) := wu finInit_iff inA inW gU (by decide +kernel)
/-- It is not put into the registry. -/
theorem finInit_wrong11 : ¬FinInitL (fun a => lacking (isFn "[]=") (finInit a)) := wu finInit_iff inA inW gU (by decide +kernel)
/-- An object without weak references is let through. -/
theorem finInit_wrong12 : ¬FinInitL (fun a => passes "TypeError" (finInit a)) := wu finInit_iff inA (inW (oops "TypeError")) gU (by decide +kernel)

/-! ### Finalize.__call__ -/
def FinCallL (p : CallArgs → M V) : Prop := Obeys FinCallAt p
def fcW (pid : Int := 5) (back : A := o 9) (del : A := ok) : World :=
  slW [("_key", tuple [.int 1, .int 3]), ("_pid", int pid), ("_callback", o 6), ("_args", tuple [.int 7]), ("_kwargs", .ok (newV s0 0 (.dict (V.list [V.list [st "a", .int 1]]))))] [("del []", [del]), ("", [int 5, ok, back, ok])]
def fcA : CallArgs := { self := me1 }
/-- What is not registered any more is not told; or its KeyError goes on. -/
theorem finCall_wrong1 : ¬FinCallL (fun a => lacking (fun c => isFn "()" c && decide (target c = [])) (finCall a)) := wu finCall_iff fcA (fcW (del := exc "KeyError")) gU (by decide +kernel)
theorem finCall_wrong2 : ¬FinCallL (fun a => do delKey (dflt a.registry (cls "_finalizer_registry")) a.self; let r ← runBack a.self; return r) := wu finCall_iff fcA (fcW (del := exc "KeyError")) gU (by decide +kernel)
/-- The callback runs in another process too. -/
theorem finCall_wrong3 : ¬FinCallL (fun a => seenAs "_pid" (int 5) (finCall a)) := wu finCall_iff fcA (fcW 6) gU (by decide +kernel)
/-- Other defaults -/
theorem finCall_wrong4 : ¬FinCallL (fun a => finCall { a with getpid := some (dflt a.getpid (cls "os.getppid")) }) := wu finCall_iff fcA fcW gU (by decide +kernel)
theorem finCall_wrong5 : ¬FinCallL (fun a => finCall { a with registry := some (dflt a.registry (cls "_afterfork_registry")) }) := wu finCall_iff fcA fcW gU (by decide +kernel)
theorem finCall_wrong6 : ¬FinCallL (fun a => finCall { a with subDebug := some (dflt a.subDebug (cls "debug")) }) := wu finCall_iff fcA fcW gU (by decide +kernel)
/-- The registry that is given is not used. -/
theorem finCall_wrong7 : ¬FinCallL (fun a => finCall { a with registry := none }) := wu finCall_iff { self := me1, registry := some (.obj 12) } fcW gU (by decide +kernel)
/-- The answer of the callback, its arguments or its keywords are dropped. -/
theorem finCall_wrong8 : ¬FinCallL (fun a => give0 (finCall a)) := wu finCall_iff fcA fcW gU (by decide +kernel)
theorem finCall_wrong9 : ¬FinCallL (fun a => altered (fun c => if c.args.take 1 = [.obj 6] then { c with args := c.args.take 1 } else c) (finCall a)) := wu finCall_iff fcA fcW gU (by decide +kernel)
theorem finCall_wrong10 : ¬FinCallL (fun a => altered (fun c => { c with kw := [] }) (finCall a)) := wu finCall_iff fcA fcW gU (by decide +kernel)
/-- The key stays; or all is set to None also after an exception of the callback. -/
theorem finCall_wrong11 : ¬FinCallL (fun a => noSet "_key" (finCall a)) := wu finCall_iff fcA fcW gU (by decide +kernel)
theorem finCall_wrong12 : ¬FinCallL (fun a => do match ← tryE (finCall a) ["ValueError"] with | .inl e => do clear5 a.self; raise e | .inr v => return v) := wu finCall_iff fcA (fcW (back := exc "ValueError")) gU (by decide +kernel)

/-! ### cancel, still_active, __repr__ -/
def CancelL (p : V → M V) : Prop := Obeys CancelAt p
def cnW (del : A := ok) : World := slW [("_key", tuple [.int 1, .int 3])] [("del []", [del])]
theorem cancel_wrong1 : ¬CancelL (fun a => do delKey (← gM "_finalizer_registry") a; clear5 a; return .none) := wu cancel_iff me1 (cnW (exc "KeyError")) gU (by decide +kernel)
theorem cancel_wrong2 : ¬CancelL (fun a => noSet "_callback" (cancelM a)) := wu cancel_iff me1 cnW gU (by decide +kernel)
theorem cancel_wrong3 : ¬CancelL (fun a => lacking (isFn "del []") (cancelM a)) := wu cancel_iff me1 cnW gU (by decide +kernel)
/-- After a KeyError the attributes are set to None too. -/
theorem cancel_wrong4 : ¬CancelL (fun a => do match ← tryE (delKey (← gM "_finalizer_registry") a) ["KeyError"] with | .inl _ => do clear5 a; return .none | .inr _ => do clear5 a; return .none) := wu cancel_iff me1 (cnW (exc "KeyError")) gU (by decide +kernel)
def StillActiveL (p : V → M V) : Prop := Obeys StillActiveAt p
def saW (k : A := tuple [.int 1, .int 3]) (i : A := no) : World := slW [("_key", k)] [("in", [i])]
theorem stillActive_wrong1 : ¬StillActiveL (fun a => onAnswer (fun _ => .bool true) (stillActive a)) := wu stillActive_iff me1 saW gU (by decide +kernel)
theorem stillActive_wrong2 : ¬StillActiveL (fun a => do let k ← readP a "_key"; return .bool (decide (k ≠ .none))) := wu stillActive_iff me1 saW gU (by decide +kernel)
theorem stillActive_wrong3 : ¬StillActiveL (fun a => turned "TypeError" (.bool false) (stillActive a)) := wu stillActive_iff me1 (saW (i := exc "TypeError")) gU (by decide +kernel)
theorem stillActive_wrong4 : ¬StillActiveL (fun a => reArg "in" (fun l => l.take 1 ++ [cls "_afterfork_registry"]) (stillActive a)) := wu stillActive_iff me1 saW gU (by decide +kernel)
def FinReprL (p : V → M V) : Prop := Obeys FinReprAt p
def frW (ref : A := o 8) (prio : V := .int 0) (args : A := tuple [.int 7]) (fname : A := txt "f") : World :=
  slW [("__class__", o 5), ("_callback", o 6), ("_args", args), ("_kwargs", .ok .none), ("_key", tuple [prio, .int 3]), ("__name__", fname)] [("_weakref", [ref])]
/-- The priority 0 is not shown. -/
theorem finRepr_wrong1 : ¬FinReprL (fun a => onAnswer (fun _ => st "<f object, callback=f, args=(7,)>") (finRepr a)) := wr finRepr_iff me1 frW (by decide +kernel)
/-- Empty arguments are shown. -/
theorem finRepr_wrong2 : ¬FinReprL (fun a => onAnswer (fun _ => st "<f object, callback=f, args=()>") (finRepr a)) := wr finRepr_iff me1 (frW (prio := .none) (args := tuple [])) (by decide +kernel)
/-- An object that is gone is shown with its callback; or one that has no _weakref raises. -/
theorem finRepr_wrong3 : ¬FinReprL (fun a => heard "_weakref" (o 8) (finRepr a)) := wr finRepr_iff me1 (frW (.ok .none)) (by decide +kernel)
theorem finRepr_wrong4 : ¬FinReprL (fun a => do finShown a (← meth a "_weakref")) := wr finRepr_iff me1 (frW (oops "AttributeError")) (by decide +kernel)
/-- The callback needs a name. -/
theorem finRepr_wrong5 : ¬FinReprL (fun a => do let _ ← readP (← readP a "_callback") "__name__"; finRepr a) := wr finRepr_iff me1 frW (by decide +kernel)
/-- The arguments are left out. -/
theorem finRepr_wrong6 : ¬FinReprL (fun a => seenAs "_args" (tuple []) (finRepr a)) := wr finRepr_iff me1 frW (by decide +kernel)

/-! ### _run_finalizers -/
def PickL (p : V × V → M V) : Prop := Obeys PickAt p
/-- `>`; or a priority None is picked; or None as the least priority picks nothing. -/
theorem pick_wrong1 : ¬PickL (fun a => pickA ((numOf a.1).elim a.1 (fun i => .int (i + 1)), a.2)) := wr pickAt_iff (.int 0, V.list [.int 0, .int 1]) (slW []) (by decide +kernel)
theorem pick_wrong2 : ¬PickL (fun a => if a.1 = .none then return .bool true else pickA a) := wr pickAt_iff (.none, V.list [.none, .int 1]) (slW []) (by decide +kernel)
theorem pick_wrong3 : ¬PickL (fun a => if a.1 = .none then return .bool false else pickA a) := wr pickAt_iff (.none, V.list [.int 0, .int 1]) (slW []) (by decide +kernel)
def RunFinalizersL (p : Option V → M V) : Prop := Obeys RunFinalizersAt p
def fkey (p n : Int) : V := V.list [.int p, .int n]
def rfW (l : List V) (f : A := o 6) (r : List A := [ok]) : World := slW [] [("iter", [lst l]), ("get", [f]), ("", r)]
def allBy (order : List V → List V) (one : V → M Unit) (a : Option V) : M V := do
  let l ← iterM (← gM "_finalizer_registry"); let l ← Tm.eachM (asked (dflt a .none)) l; Ut.eachM one (order (yeses l))
  if dflt a .none = .none then do let _ ← meth (← gM "_finalizer_registry") "clear"; return .none else return V.none
/-- The lowest priority comes first; or the finalizer that was made first; or they come as they stand. -/
theorem runFinalizers_wrong1 : ¬RunFinalizersL (allBy (fun l => (sorts sooner l).reverse) finOne) := wu runFinalizers_iff none (rfW [fkey 1 1, fkey 2 2]) gU (by decide +kernel)
theorem runFinalizers_wrong2 : ¬RunFinalizersL (allBy id finOne) := wu runFinalizers_iff none (rfW [fkey 1 1, fkey 1 2]) gU (by decide +kernel)
/-- `>` for the least priority; or 0 is the default. -/
theorem runFinalizers_wrong3 : ¬RunFinalizersL (fun a => runFinalizers (a.map fun v => (numOf v).elim v fun i => .int (i + 1))) := wu runFinalizers_iff (some (.int 0)) (rfW [fkey 0 1]) gU (by decide +kernel)
theorem runFinalizers_wrong4 : ¬RunFinalizersL (fun a => runFinalizers (some (dflt a (.int 0)))) := wu runFinalizers_iff none (rfW [fkey (-1) 1]) gU (by decide +kernel)
/-- The registry is not emptied at the end; or also when a least priority is given. -/
theorem runFinalizers_wrong5 : ¬RunFinalizersL (fun a => skip "clear" (runFinalizers a)) := wu runFinalizers_iff none (rfW []) gU (by decide +kernel)
theorem runFinalizers_wrong6 : ¬RunFinalizersL (fun a => do let _ ← runFinalizers a; let _ ← meth (← gM "_finalizer_registry") "clear"; return .none) := wu runFinalizers_iff (some (.int 0)) (rfW []) gU (by decide +kernel)
/-- An exception of a finalizer goes on; or it is not printed. -/
theorem runFinalizers_wrong7 : ¬RunFinalizersL (allBy (sorts sooner) fun k => do let f ← meth (← gM "_finalizer_registry") "get" [k]; let _ ← call "sub_debug" [st "calling %s", f]; let _ ← callV f; return ()) := wu runFinalizers_iff none (rfW [fkey 1 1] (r := [exc "ValueError"])) gU (by decide +kernel)
theorem runFinalizers_wrong8 : ¬RunFinalizersL (fun a => skip "traceback.print_exc" (runFinalizers a)) := wu runFinalizers_iff none (rfW [fkey 1 1] (r := [exc "ValueError"])) gU (by decide +kernel)
/-- A finalizer that another one took away is called: None is no function. -/
theorem runFinalizers_wrong9 : ¬RunFinalizersL (fun a => heard "get" (o 6) (runFinalizers a)) := wu runFinalizers_iff none (rfW [fkey 1 1] (.ok .none)) gU (by decide +kernel)
/-- The registry is None at the end of the interpreter: TypeError -/
theorem runFinalizers_wrong10 : ¬RunFinalizersL (allBy (sorts sooner) finOne) := wu runFinalizers_iff none (rfW []) (gU (reg := .none)) (by decide +kernel)

/-! ### is_exiting and _exit_function -/
def IsExitingL (p : Unit → M V) : Prop := Obeys IsExitingAt p
theorem isExiting_wrong1 : ¬IsExitingL (fun _ => gM "_exiting") := wu isExiting_iff () (slW []) (gU (exiting := .none)) (by decide +kernel)
theorem isExiting_wrong2 : ¬IsExitingL (fun a => do return .bool (← truthM (← isExiting a))) := wu isExiting_iff () (slW []) (gU (exiting := .int 1)) (by decide +kernel)
theorem isExiting_wrong3 : ¬IsExitingL (fun _ => do return .bool (decide ((← gM "_exiting") ≠ .none))) := wu isExiting_iff () (slW []) gU (by decide +kernel)
def ExitFunctionL (p : ExitArgs → M V) : Prop := Obeys ExitFunctionAt p
def efW (daemon : A := yes) (cur : A := o 4) (first : A := ok) : World := slW [("daemon", daemon), ("name", txt "P-1"), ("_popen", o 7)] [("", [first, ok, ok, cur, lst [.obj 5]])]
/-- A second call runs all again; or the first call is not noted. -/
theorem exitFunction_wrong1 : ¬ExitFunctionL (fun a => do setG "_exiting" (.bool false); exitFunction a) := wu exitFunction_iff {} efW (gU (exiting := .bool true)) (by decide +kernel)
theorem exitFunction_wrong2 : ¬ExitFunctionL (fun a => do let v ← exitFunction a; setG "_exiting" (.bool false); return v) := wu exitFunction_iff {} efW gU (by decide +kernel)
/-- All finalizers run before the children end. -/
theorem exitFunction_wrong3 : ¬ExitFunctionL (fun a => said (fun l => if l = [cls "_run_finalizers", .int 0] then l.take 1 else l) (exitFunction a)) := wu exitFunction_iff {} efW gU (by decide +kernel)
/-- Every child is ended, not only a daemon; or none; or none is waited for. -/
theorem exitFunction_wrong4 : ¬ExitFunctionL (fun a => seenAs "daemon" yes (exitFunction a)) := wu exitFunction_iff {} (efW no) gU (by decide +kernel)
theorem exitFunction_wrong5 : ¬ExitFunctionL (fun a => skip "terminate" (exitFunction a)) := wu exitFunction_iff {} efW gU (by decide +kernel)
theorem exitFunction_wrong6 : ¬ExitFunctionL (fun a => skip "join" (exitFunction a)) := wu exitFunction_iff {} efW gU (by decide +kernel)
/-- The children are looked for without a process. -/
theorem exitFunction_wrong7 : ¬ExitFunctionL (fun a => exitFunction { a with current := some (cls "active_children") }) := wu exitFunction_iff {} (efW (cur := .ok .none)) gU (by decide +kernel)
/-- Other defaults -/
theorem exitFunction_wrong8 : ¬ExitFunctionL (fun a => exitFunction { a with info := some (dflt a.info (cls "debug")) }) := wu exitFunction_iff {} efW gU (by decide +kernel)
theorem exitFunction_wrong9 : ¬ExitFunctionL (fun a => exitFunction { a with run := none }) := wu exitFunction_iff { run := some (.obj 12) } efW gU (by decide +kernel)
/-- An exception of the log is swallowed. -/
theorem exitFunction_wrong10 : ¬ExitFunctionL (fun a => passes "ValueError" (exitFunction a)) := wu exitFunction_iff {} (efW (first := exc "ValueError")) gU (by decide +kernel)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu
