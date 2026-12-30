import PyLean.TextLibs.Mu.WrongFds

/-! Lib/multiprocessing/queues.py, CPython 3.15.2: Queue without its thread, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### Small parts -/
/-- What follows a body that has a law of its own -/
def After {α β : Type} (A : R α → Prop) (y : R β) (K : α → S → Prop) : Prop := (∀ v s, A (.ok v, s) → K v s) ∧ ∀ e s, A (.error e, s) → y = (.error e, s)
theorem after_iff {α β : Type} {A : R α → Prop} {m : R α} {y : R β} {K} {k : α → S → R β} (hA : ∀ r, A r ↔ r = m) (h : ∀ v s, K v s ↔ y = k v s) : After A y K ↔ y = Then m k := by
  unfold After; simp only [hA]; rcases m with ⟨e | v, s⟩
  · exact ⟨fun g => g.2 e s rfl, fun g => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact g⟩⟩
  · exact ⟨fun g => (h _ _).1 (g.1 v s rfl), fun g => ⟨fun _ _ q => (by cases q; exact (h _ _).2 g), fun _ _ q => by cases q⟩⟩
/-- `v <= 0` -/
def leZero (v : V) : M Bool := if isObj v = true then do truthM (← call "<=" [v, .int 0]) else match leV v (.int 0) with
  | some b => return b | none => raise (typeX (cs "'<=' not supported between instances of '" ++ (kindName v ++ cs "' and 'int'")))
def LeZero {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true → On (w.ask "<=" [v, .int 0] s) y fun b s => Truth b w s y K) ∧ (¬isObj v = true →
  (∀ b, LeIs v (.int 0) b → K b s) ∧ ((¬∃ b, LeIs v (.int 0) b) → y = (.error (typeX (cs "'<=' not supported between instances of '" ++ (kindName v ++ cs "' and 'int'"))), s)))
theorem leZero_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LeZero v w s y K ↔ y = Then (leZero v w s) k := by
  unfold LeZero leZero; rw [ite_run, then_ite, bind_run, then_then]; refine if_iff (on_iff fun _ _ => truth_iff h) ?_
  simp only [leIs_iff]; cases leV v (.int 0) with
  | none => exact ⟨fun g => g.2 (by simp), fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩
  | some b => exact ⟨fun g => (h _ _).1 (g.1 b rfl), fun g => ⟨fun _ q => (by cases q; exact (h _ _).2 g), fun n => absurd ⟨b, rfl⟩ n⟩⟩
/-- a and b are no objects. -/
def subV (a b : V) : Except X V := match kdOf a, kdOf b with
  | .num i, .num j => .ok (.int (i - j))
  | .flt x, .flt z => .ok (fltV (F64.sub x z))
  | .flt x, .num j => asF j (F64.sub x)
  | .num i, .flt z => asF i fun x => F64.sub x z
  | _, _ => .error (noOpX "-" a b)
/-- `a - b` -/
def subM (a b : V) : M V := if isObj a = true ∨ isObj b = true then call "-" [a, b] else fun _ s => (subV a b, s)
/-- r is `a - b` of two values that are no objects. -/
def SubV (a b : V) (r : Except X V) : Prop :=
  (∀ i j, kdOf a = .num i → kdOf b = .num j → r = .ok (.int (i - j))) ∧ (∀ x z, kdOf a = .flt x → kdOf b = .flt z → r = .ok (fltV (F64.sub x z))) ∧
  (∀ x j, kdOf a = .flt x → kdOf b = .num j → ((F64.ofInt j).isInf = true → r = .error (builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float"))) ∧ (¬(F64.ofInt j).isInf = true → r = .ok (fltV (F64.sub x (F64.ofInt j))))) ∧
  (∀ i z, kdOf a = .num i → kdOf b = .flt z → ((F64.ofInt i).isInf = true → r = .error (builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float"))) ∧ (¬(F64.ofInt i).isInf = true → r = .ok (fltV (F64.sub (F64.ofInt i) z)))) ∧
  (¬((∃ i, kdOf a = .num i) ∨ ∃ x, kdOf a = .flt x) ∨ ¬((∃ i, kdOf b = .num i) ∨ ∃ x, kdOf b = .flt x) → r = .error (typeX (cs "unsupported operand type(s) for -: '" ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'"))))))
theorem subV_iff {a b r} : SubV a b r ↔ r = subV a b := by
  unfold SubV subV asF; cases kdOf a <;> cases kdOf b <;> simp [bigX, noOpX, typeX] <;> first | rfl | (split <;> simp_all) | skip
def SubAt {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj a = true ∨ isObj b = true → On (w.ask "-" [a, b] s) y K) ∧ (¬(isObj a = true ∨ isObj b = true) → ∀ r, SubV a b r → (∀ v, r = .ok v → K v s) ∧ ∀ e, r = .error e → y = (.error e, s))
theorem subAt_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : SubAt a b w s y K ↔ y = Then (subM a b w s) k := by
  unfold SubAt subM; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  rw [one_iff fun _ => subV_iff]; cases subV a b with
  | ok v => exact Iff.trans ⟨fun g => g.1 v rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ e => by cases e⟩⟩ (h _ _)
  | error e => exact ⟨fun g => g.2 e rfl, fun g => ⟨fun _ e => (by cases e), fun _ e => by cases e; exact g⟩⟩
/-- `sys.platform == 'win32'` -/
def isWin : M Bool := do truthM (← eqM (← readP sysV "platform") (st "win32"))
def IsWin {β : Type} (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ReadP (.meth (cs "sys")) "platform" w s y fun p s => Compared p (.str (cs "win32")) w s y fun e s => Truth e w s y K
theorem isWin_iff {β : Type} {w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IsWin w s y K ↔ y = Then (isWin w s) k := by
  unfold IsWin isWin; simp only [bind_run, then_then]; exact readP_iff fun _ _ => compared_iff' fun _ _ => truth_iff h
/-- `if sys.platform != 'win32'` -/
def notWin : M Bool := do truthM (← Ut.neM (← readP sysV "platform") (st "win32"))
def NotWin {β : Type} (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ReadP (.meth (cs "sys")) "platform" w s y fun p s => NotSame p (.str (cs "win32")) w s y fun e s => Truth e w s y K
theorem notWin_iff {β : Type} {w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NotWin w s y K ↔ y = Then (notWin w s) k := by
  unfold NotWin notWin; simp only [bind_run, then_then]; exact readP_iff fun _ _ => notSame_iff fun _ _ => truth_iff h
/-- `with f: ...`; a value that is no object is no context manager. -/
def noWithX (f : V) : X := typeX (cs "'" ++ (kindName f ++ cs "' object does not support the context manager protocol (missed __exit__ method)"))
def withW (f : V) (m : M V) : M V := if plain f = true then raise (noWithX f) else within f fun _ => m
def WithW {β : Type} (f : V) (P : S → R V → Prop) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (plain f = true → y = (.error (builtinX "TypeError" [] (cs "'" ++ (kindName f ++ cs "' object does not support the context manager protocol (missed __exit__ method)"))), s)) ∧ (¬plain f = true → Within f (fun _ => P) w s y K)
theorem withW_iff {β : Type} {f w s} {m : M V} {P} {y : R β} {K} {k : V → S → R β} (hP : ∀ s r, P s r ↔ r = m w s) (h : ∀ v s, K v s ↔ y = k v s) : WithW f P w s y K ↔ y = Then (withW f m w s) k := by
  unfold WithW withW; rw [ite_run, then_ite]; exact if_iff Iff.rfl (within_iff (fun _ => hP) h)
/-- `a, b, ... = v` for m names; bytes give numbers. -/
def unpackZ (m : Nat) (v : V) : M (List V) := if fltOf v ≠ none then raise (typeX (cs "cannot unpack non-iterable float object")) else match rawIn v with
  | some t => let l := t.map fun c : Nat => V.int c
    if l.length < m then raise (fewN m l.length) else if m < l.length then raise (manyN m v l.length) else return l
  | none => unpackN m v
def UnpackZ {β : Type} (m : Nat) (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (fltOf v ≠ none → y = (.error (builtinX "TypeError" [] (cs "cannot unpack non-iterable float object")), s)) ∧ (¬fltOf v ≠ none →
  (∀ t, rawIn v = some t → (t.length < m → y = (.error (fewN m t.length), s)) ∧ (¬t.length < m → (m < t.length → y = (.error (manyN m v t.length), s)) ∧ (¬m < t.length → K (t.map fun c : Nat => V.int c) s))) ∧ (rawIn v = none → UnpackN m v w s y K))
theorem unpackZ_iff {β : Type} {m v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ l s, K l s ↔ y = k l s) : UnpackZ m v w s y K ↔ y = Then (unpackZ m v w s) k := by
  unfold UnpackZ unpackZ; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_
  cases rawIn v with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ (unpackN_iff h)
  | some t =>
    refine Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩ ?_
    simp only [List.length_map, ite_run, then_ite]; exact if_iff Iff.rfl (if_iff Iff.rfl (h _ _))
/-- `self.n = v` for each pair, in order -/
def setAll (o : V) : List (String × V) → M V | [] => return .none | (n, v) :: l => do let _ ← setV o n v; setAll o l
def SetAll (o : V) (w : World) (y : R V) : List (String × V) → S → (S → Prop) → Prop | [], s, K => K s | (n, v) :: l, s, K => Put o n v w s y fun s => SetAll o w y l s K
theorem setAll_iff {o w} {y : R V} : ∀ {l s K} {k : V → S → R V}, (∀ s, K s ↔ y = k .none s) → (SetAll o w y l s K ↔ y = Then (setAll o l w s) k)
  | [], _, _, _, h => h _
  | (n, v) :: l, _, _, _, h => by unfold SetAll setAll; rw [bind_run, then_then]; exact put_iff fun _ _ => setAll_iff h
/-- `self.n` for each name, in order -/
def readAll (o : V) : List String → M (List V) | [] => return [] | n :: l => do let v ← readP o n; let r ← readAll o l; return v :: r
def ReadAll {β : Type} (o : V) (w : World) (y : R β) : List String → S → (List V → S → Prop) → Prop | [], s, K => K [] s | n :: l, s, K => ReadP o n w s y fun v s => ReadAll o w y l s fun r s => K (v :: r) s
theorem readAll_iff {β : Type} {o w} {y : R β} : ∀ {l s K} {k : List V → S → R β}, (∀ v s, K v s ↔ y = k v s) → (ReadAll o w y l s K ↔ y = Then (readAll o l w s) k)
  | [], _, _, _, h => h _ _
  | n :: l, _, _, _, h => by unfold ReadAll readAll; simp only [bind_run, then_then, pure_run, then_ok]; exact readP_iff fun _ _ => readAll_iff fun _ _ => h _ _
def emptyX : X := builtinX "Empty" []
def fullX : X := builtinX "Full" []
/-- `raise ValueError(f"Queue {self!r} is closed")` -/
def closedM (o : V) : M V := do let r ← repA o; raise (valueX (cs "Queue " ++ (r ++ cs " is closed")))
def ClosedAt (o : V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole o s fun r s => y = (.error (builtinX "ValueError" [] (cs "Queue " ++ (r ++ cs " is closed"))), s)
theorem closed_iff {o w s y} : ClosedAt o w s y ↔ y = closedM o w s := by unfold ClosedAt closedM; rw [bind_run]; exact repW_iff fun _ _ => Iff.rfl

macro "mq" : tactic => `(tactic| (
  try simp only [bind_run, ite_run, pure_run, raise_run, call_run, newM_run, tryE_run, then_then, then_ite, then_ok, then_error, then_else]
  repeat' first
    | with_reducible exact Iff.rfl
    | with_reducible exact ask_end
    | with_reducible exact meth_end
    | with_reducible exact closed_iff
    | with_reducible refine if_iff ?_ ?_
    | with_reducible refine methK_iff' fun _ _ => ?_
    | with_reducible refine meth_iff fun _ _ => ?_
    | with_reducible refine readP_iff fun _ _ => ?_
    | with_reducible refine called_iff fun _ _ => ?_
    | with_reducible refine on_iff fun _ _ => ?_
    | with_reducible refine put_iff fun _ _ => ?_
    | with_reducible refine truth_iff fun _ _ => ?_
    | with_reducible refine isWin_iff fun _ _ => ?_
    | with_reducible refine notWin_iff fun _ _ => ?_
    | with_reducible refine leZero_iff fun _ _ => ?_
    | with_reducible refine subAt_iff fun _ _ => ?_
    | with_reducible refine plusAt_iff fun _ _ => ?_
    | with_reducible refine repW_iff fun _ _ => ?_
    | with_reducible refine readAll_iff fun _ _ => ?_
    | with_reducible refine setAll_iff fun _ => ?_
    | with_reducible refine unpackTwo_iff fun _ _ _ => ?_
    | with_reducible refine unpackN_iff fun _ _ => ?_
    | refine on_iff fun _ _ => ?_
    | refine meth_iff fun _ _ => ?_
    | refine methK_iff' fun _ _ => ?_
    | refine readP_iff fun _ _ => ?_
    | refine called_iff fun _ _ => ?_
    | refine put_iff fun _ _ => ?_))

/-! ### Queue.__init__, __getstate__, __setstate__, _after_fork, _reset (:35-82) -/
/-- What __init__ does with the size; a is self and ctx. -/
def initRest (a : V × V) (m : V) : M V := do
  let o := a.1; let c := a.2
  let _ ← setV o "_maxsize" m; let (r, x) ← unpackTwo (← call "connection.Pipe" [] [(cs "duplex", .bool false)]); let _ ← setV o "_reader" r; let _ ← setV o "_writer" x
  let l ← meth c "Lock"; let _ ← setV o "_rlock" l; let p ← call "os.getpid"; let _ ← setV o "_opid" p
  let l ← (do if (← isWin) = true then return .none else meth c "Lock" : M V); let _ ← setV o "_wlock" l
  let b ← meth c "BoundedSemaphore" [m]; let _ ← setV o "_sem" b; let _ ← setV o "_ignore_epipe" (.bool false); let _ ← meth o "_reset"
  if (← notWin) = true then do let _ ← call "register_after_fork" [o, cls "_after_fork"]; return .none else return .none
def InitRest (o c m : V) (w : World) (s : S) (y : R V) : Prop :=
  Put o "_maxsize" m w s y fun s => On (w.ask "connection.Pipe" [] s [(cs "duplex", .bool false)]) y fun p s => UnpackTwo p w s y fun r x s => Put o "_reader" r w s y fun s => Put o "_writer" x w s y fun s =>
  Meth c "Lock" [] w s y fun l s => Put o "_rlock" l w s y fun s => On (w.ask "os.getpid" [] s) y fun p s => Put o "_opid" p w s y fun s =>
    let Go : V → S → Prop := fun l s => Put o "_wlock" l w s y fun s => Meth c "BoundedSemaphore" [m] w s y fun b s => Put o "_sem" b w s y fun s => Put o "_ignore_epipe" (.bool false) w s y fun s => Meth o "_reset" [] w s y fun _ s =>
      NotWin w s y fun b s => (b = true → On (w.ask "register_after_fork" [o, .meth (cs "_after_fork")] s) y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
    IsWin w s y fun b s => (b = true → Go .none s) ∧ (¬b = true → Meth c "Lock" [] w s y Go)
theorem initRest_iff {a m w s y} : InitRest a.1 a.2 m w s y ↔ y = initRest a m w s := by unfold InitRest initRest; mq
/-- self, maxsize and ctx -/
structure QArgs where
  self : V
  maxsize : Option V := none
  ctx : V
def queueInit (a : QArgs) : M V := do
  if (← leZero (dflt a.maxsize (.int 0))) = true then do initRest (a.self, a.ctx) (← call "import" [st "synchronize", V.list [st "SEM_VALUE_MAX"]]) else initRest (a.self, a.ctx) (dflt a.maxsize (.int 0))
def QueueInitAt (a : QArgs) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.maxsize (.int 0) m → LeZero m w s y fun b s =>
  (b = true → On (w.ask "import" [.str (cs "synchronize"), V.list [.str (cs "SEM_VALUE_MAX")]] s) y fun m s => InitRest a.self a.ctx m w s y) ∧ (¬b = true → InitRest a.self a.ctx m w s y)
theorem queueInit_iff {a w s y} : QueueInitAt a w s y ↔ y = queueInit a w s := by
  unfold QueueInitAt queueInit; rw [arg_all]; simp only [bind_run, ite_run]
  exact leZero_iff fun _ _ => if_iff (on_iff fun _ _ => initRest_iff (a := (a.self, a.ctx))) (initRest_iff (a := (a.self, a.ctx)))
abbrev stateNames : List String := ["_ignore_epipe", "_maxsize", "_reader", "_writer", "_rlock", "_wlock", "_sem", "_opid"]
def queueGetstate (o : V) : M V := do let _ ← call "context.assert_spawning" [o]; let l ← readAll o stateNames; return V.list l
def QueueGetstateAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "context.assert_spawning" [o] s) y fun _ s => ReadAll o w y ["_ignore_epipe", "_maxsize", "_reader", "_writer", "_rlock", "_wlock", "_sem", "_opid"] s fun l s => y = (.ok (V.list l), s)
theorem queueGetstate_iff {a w s y} : QueueGetstateAt a w s y ↔ y = queueGetstate a w s := by unfold QueueGetstateAt queueGetstate; mq
/-- a is self and state. -/
def queueSetstate (a : V × V) : M V := do let l ← unpackZ 8 a.2; let _ ← setAll a.1 (stateNames.zip l); let _ ← meth a.1 "_reset"; return .none
def QueueSetstateAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := UnpackZ 8 a.2 w s y fun l s => SetAll a.1 w y (["_ignore_epipe", "_maxsize", "_reader", "_writer", "_rlock", "_wlock", "_sem", "_opid"].zip l) s fun s => Meth a.1 "_reset" [] w s y fun _ s => y = (.ok .none, s)
theorem queueSetstate_iff {a w s y} : QueueSetstateAt a w s y ↔ y = queueSetstate a w s := by
  unfold QueueSetstateAt queueSetstate; simp only [bind_run]; exact unpackZ_iff fun _ _ => setAll_iff (k := fun _ s => Then (meth a.1 "_reset" [] w s) fun _ s => (.ok V.none, s)) fun _ => meth_iff fun _ _ => Iff.rfl
def afterFork (o : V) : M V := do let _ ← call "debug" [st "Queue._after_fork()"]; let _ ← methK o "_reset" [] [(cs "after_fork", .bool true)]; return .none
def AfterForkAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "debug" [.str (cs "Queue._after_fork()")] s) y fun _ s => MethK o "_reset" [] [(cs "after_fork", .bool true)] w s y fun _ s => y = (.ok .none, s)
theorem afterFork_iff {a w s y} : AfterForkAt a w s y ↔ y = afterFork a w s := by unfold AfterForkAt afterFork; mq
def resetRest (o : V) : M V := do
  let d ← call "collections.deque"; let _ ← setV o "_buffer" d
  let _ ← setV o "_thread" .none; let _ ← setV o "_jointhread" .none; let _ ← setV o "_joincancelled" (.bool false); let _ ← setV o "_closed" (.bool false); let _ ← setV o "_close" .none
  let f ← readP (← readP o "_writer") "send_bytes"; let _ ← setV o "_send_bytes" f; let f ← readP (← readP o "_reader") "recv_bytes"; let _ ← setV o "_recv_bytes" f; let f ← readP (← readP o "_reader") "poll"; let _ ← setV o "_poll" f; return .none
def ResetRest (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "collections.deque" [] s) y fun d s => Put o "_buffer" d w s y fun s =>
  Put o "_thread" .none w s y fun s => Put o "_jointhread" .none w s y fun s => Put o "_joincancelled" (.bool false) w s y fun s => Put o "_closed" (.bool false) w s y fun s => Put o "_close" .none w s y fun s =>
  ReadP o "_writer" w s y fun x s => ReadP x "send_bytes" w s y fun f s => Put o "_send_bytes" f w s y fun s => ReadP o "_reader" w s y fun x s => ReadP x "recv_bytes" w s y fun f s => Put o "_recv_bytes" f w s y fun s =>
  ReadP o "_reader" w s y fun x s => ReadP x "poll" w s y fun f s => Put o "_poll" f w s y fun s => y = (.ok .none, s)
theorem resetRest_iff {o w s y} : ResetRest o w s y ↔ y = resetRest o w s := by unfold ResetRest resetRest; mq
/-- a is self and after_fork. -/
def queueReset (a : V × Option V) : M V := do
  if (← truthM (dflt a.2 (.bool false))) = true then do let _ ← meth (← readP a.1 "_notempty") "_at_fork_reinit"; resetRest a.1
  else do let c ← call "threading.Condition" [← call "threading.Lock"]; let _ ← setV a.1 "_notempty" c; resetRest a.1
def QueueResetAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2 (.bool false) f → Truth f w s y fun b s =>
  (b = true → ReadP a.1 "_notempty" w s y fun n s => Meth n "_at_fork_reinit" [] w s y fun _ s => ResetRest a.1 w s y) ∧
  (¬b = true → On (w.ask "threading.Lock" [] s) y fun l s => On (w.ask "threading.Condition" [l] s) y fun c s => Put a.1 "_notempty" c w s y fun s => ResetRest a.1 w s y)
theorem queueReset_iff {a w s y} : QueueResetAt a w s y ↔ y = queueReset a w s := by
  unfold QueueResetAt queueReset; rw [arg_all]; simp only [bind_run, ite_run]
  exact truth_iff fun _ _ => if_iff (readP_iff fun _ _ => meth_iff fun _ _ => resetRest_iff) (on_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => resetRest_iff)

/-! ### put and get (:84-136) -/
structure PutArgs where
  self : V
  obj : V
  block : Option V := none
  timeout : Option V := none
/-- `if self._thread is None: self._start_thread()`, `self._buffer.append(obj)` -/
def feedBuffer (o x : V) : M V := do
  if (← readP o "_thread") = .none then do let _ ← meth o "_start_thread"; let _ ← meth (← readP o "_buffer") "append" [x]; return .none else do let _ ← meth (← readP o "_buffer") "append" [x]; return .none
def FeedBuffer {β : Type} (o x : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP o "_thread" w s y fun t s =>
  let Go : S → Prop := fun s => ReadP o "_buffer" w s y fun b s => Meth b "append" [x] w s y fun _ s => K s
  (t = .none → Meth o "_start_thread" [] w s y fun _ s => Go s) ∧ (¬t = .none → Go s)
theorem feedBuffer_iff {β : Type} {o x w s} {y : R β} {K} {k : V → S → R β} (h : ∀ s, K s ↔ y = k .none s) : FeedBuffer o x w s y K ↔ y = Then (feedBuffer o x w s) k := by
  unfold FeedBuffer feedBuffer; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact readP_iff fun _ _ => if_iff (meth_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => h _) (readP_iff fun _ _ => meth_iff fun _ _ => h _)
/-- The two questions before anything is put: a closed queue, and room in it; then k runs. -/
def withRoom (a : PutArgs) (k : M V) : M V := do
  if (← truthM (← readP a.self "_closed")) = true then closedM a.self else do
    if (← truthM (← meth (← readP a.self "_sem") "acquire" [dflt a.block (.bool true), dflt a.timeout .none])) = true then k else raise fullX
def WithRoom (o b t : V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := ReadP o "_closed" w s y fun c s => Truth c w s y fun c s => (c = true → ClosedAt o w s y) ∧ (¬c = true →
  ReadP o "_sem" w s y fun m s => Meth m "acquire" [b, t] w s y fun g s => Truth g w s y fun g s => (g = true → K s) ∧ (¬g = true → y = (.error (builtinX "Full" []), s)))
theorem withRoom_iff {a : PutArgs} {w s y} {K} {k : M V} (h : ∀ s, K s ↔ y = k w s) : WithRoom a.self (dflt a.block (.bool true)) (dflt a.timeout .none) w s y K ↔ y = withRoom a k w s := by
  unfold WithRoom withRoom; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff closed_iff (readP_iff fun _ _ => meth_iff fun _ _ => truth_iff fun _ _ => if_iff (h _) Iff.rfl)
def putIn (o x : V) : M V := do let _ ← feedBuffer o x; let _ ← meth (← readP o "_notempty") "notify"; return .none
def queuePut (a : PutArgs) : M V := withRoom a do let _ ← withW (← readP a.self "_notempty") <| putIn a.self a.obj; return .none
def QueuePutAt (a : PutArgs) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.block (.bool true) b → ∀ t, Arg a.timeout .none t → WithRoom a.self b t w s y fun s => ReadP a.self "_notempty" w s y fun n s =>
  WithW n (fun s r => FeedBuffer a.self a.obj w s r fun s => ReadP a.self "_notempty" w s r fun n s => Meth n "notify" [] w s r fun _ s => r = (.ok V.none, s)) w s y fun _ s => y = (.ok .none, s)
theorem putIn_iff {o x w s} {y : R V} : (FeedBuffer o x w s y fun s => ReadP o "_notempty" w s y fun n s => Meth n "notify" [] w s y fun _ s => y = (.ok V.none, s)) ↔ y = putIn o x w s := by
  unfold putIn; simp only [bind_run]; exact feedBuffer_iff fun _ => readP_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
theorem queuePut_iff {a w s y} : QueuePutAt a w s y ↔ y = queuePut a w s := by
  unfold QueuePutAt queuePut; rw [arg_all, arg_all]
  exact withRoom_iff fun _ => by simp only [bind_run]; exact readP_iff fun _ _ => withW_iff (fun _ _ => putIn_iff) fun _ _ => Iff.rfl
structure GetArgs where
  self : V
  block : Option V := none
  timeout : Option V := none
def takeOne (o : V) : M V := do let r ← meth o "_recv_bytes"; let _ ← meth (← readP o "_sem") "release"; return r
def TakeOne (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "_recv_bytes" [] w s y fun r s => ReadP o "_sem" w s y fun m s => Meth m "release" [] w s y fun _ s => y = (.ok r, s)
theorem takeOne_iff {o w s y} : TakeOne o w s y ↔ y = takeOne o w s := by unfold TakeOne takeOne; mq
/-- A block that is true and no timeout -/
def getWait (o : V) : M V := do let r ← withW (← readP o "_rlock") <| meth o "_recv_bytes"; let _ ← meth (← readP o "_sem") "release"; return r
def GetWait (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_rlock" w s y fun l s => WithW l (fun s r => Meth o "_recv_bytes" [] w s r fun v s => r = (.ok v, s)) w s y fun r s => ReadP o "_sem" w s y fun m s => Meth m "release" [] w s y fun _ s => y = (.ok r, s)
theorem getWait_iff {o w s y} : GetWait o w s y ↔ y = getWait o w s := by unfold GetWait getWait; simp only [bind_run]; exact readP_iff fun _ _ => withW_iff (fun _ _ => meth_end) fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
def unboundX : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'deadline' where it is not associated with a value")
/-- The part of the try statement; d is the deadline when there is one. -/
def pollTake (o b : V) (d : Option V) : M V := do
  if (← truthM b) = true then (match d with
    | none => raise unboundX
    | some d => do
      let t ← subM d (← call "time.monotonic")
      if (← truthM (← meth o "_poll" [t])) = true then takeOne o else raise emptyX)
  else do if (← truthM (← meth o "_poll")) = true then takeOne o else raise emptyX
def PollTake (o b : V) (d : Option V) (w : World) (s : S) (y : R V) : Prop := Truth b w s y fun b s =>
  (b = true → (d = none → y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'deadline' where it is not associated with a value")), s)) ∧ ∀ e, d = some e →
    On (w.ask "time.monotonic" [] s) y fun n s => SubAt e n w s y fun t s => Meth o "_poll" [t] w s y fun p s => Truth p w s y fun p s => (p = true → TakeOne o w s y) ∧ (¬p = true → y = (.error (builtinX "Empty" []), s))) ∧
  (¬b = true → Meth o "_poll" [] w s y fun p s => Truth p w s y fun p s => (p = true → TakeOne o w s y) ∧ (¬p = true → y = (.error (builtinX "Empty" []), s)))
theorem pollTake_iff {o b d w s y} : PollTake o b d w s y ↔ y = pollTake o b d w s := by
  unfold PollTake pollTake; simp only [bind_run, ite_run]
  refine truth_iff fun _ _ => if_iff ?_ (meth_iff fun _ _ => truth_iff fun _ _ => if_iff takeOne_iff Iff.rfl)
  cases d with
  | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ e => by cases e⟩⟩
  | some d =>
    refine Iff.trans ⟨fun g => g.2 d rfl, fun g => ⟨fun e => (by cases e), fun _ e => by cases e; exact g⟩⟩ ?_
    simp only [bind_run, ite_run]; exact on_iff fun _ _ => subAt_iff fun _ _ => meth_iff fun _ _ => truth_iff fun _ _ => if_iff takeOne_iff Iff.rfl
def lockTake (o b t : V) (d : Option V) : M V := do
  if (← truthM (← meth (← readP o "_rlock") "acquire" [b, t])) = true then finalM (pollTake o b d) (do meth (← readP o "_rlock") "release") else raise emptyX
def LockTake (o b t : V) (d : Option V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_rlock" w s y fun l s => Meth l "acquire" [b, t] w s y fun g s => Truth g w s y fun g s =>
  (g = true → Final (PollTake o b d w s) y fun s K => ReadP o "_rlock" w s y fun l s => Meth l "release" [] w s y fun _ s => K s) ∧ (¬g = true → y = (.error (builtinX "Empty" []), s))
theorem lockTake_iff {o b t d w s y} : LockTake o b t d w s y ↔ y = lockTake o b t d w s := by
  unfold LockTake lockTake; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => meth_iff fun _ _ => truth_iff fun _ _ => if_iff (final_iff (fun _ => pollTake_iff) fun _ _ => by rw [bind_run, then_then]; exact readP_iff fun _ _ => meth_iff fun _ _ => Iff.rfl) Iff.rfl
def getTimed (o b t : V) : M V := do if (← truthM b) = true then do let d ← plusM "+" (← call "time.monotonic") t; lockTake o b t (some d) else lockTake o b t none
def GetTimed (o b t : V) (w : World) (s : S) (y : R V) : Prop := Truth b w s y fun c s => (c = true → On (w.ask "time.monotonic" [] s) y fun n s => PlusAt "+" n t w s y fun d s => LockTake o b t (some d) w s y) ∧ (¬c = true → LockTake o b t none w s y)
theorem getTimed_iff {o b t w s y} : GetTimed o b t w s y ↔ y = getTimed o b t w s := by
  unfold GetTimed getTimed; simp only [bind_run, ite_run]; exact truth_iff fun _ _ => if_iff (on_iff fun _ _ => plusAt_iff fun _ _ => lockTake_iff) lockTake_iff
def loadsM (m : M V) : M V := do let r ← m; call "_ForkingPickler.loads" [r]
def Loads (A : S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := After (A s) y fun r s => y = w.ask "_ForkingPickler.loads" [r] s
theorem loads_iff {A : S → R V → Prop} {m : M V} {w s y} (h : ∀ s r, A s r ↔ r = m w s) : Loads A w s y ↔ y = loadsM m w s := by unfold Loads loadsM; rw [bind_run]; exact after_iff (h s) fun _ _ => Iff.rfl
def queueGet (a : GetArgs) : M V := do
  let o := a.self; let b := dflt a.block (.bool true); let t := dflt a.timeout .none
  if (← truthM (← readP o "_closed")) = true then closedM o else do
    if (← truthM b) = true then (if t = .none then loadsM (getWait o) else loadsM (getTimed o b t)) else loadsM (getTimed o b t)
def QueueGetAt (a : GetArgs) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.block (.bool true) b → ∀ t, Arg a.timeout .none t → ReadP a.self "_closed" w s y fun c s => Truth c w s y fun c s => (c = true → ClosedAt a.self w s y) ∧ (¬c = true →
  Truth b w s y fun c s => (c = true → (t = .none → Loads (GetWait a.self w) w s y) ∧ (¬t = .none → Loads (GetTimed a.self b t w) w s y)) ∧ (¬c = true → Loads (GetTimed a.self b t w) w s y))
theorem queueGet_iff {a w s y} : QueueGetAt a w s y ↔ y = queueGet a w s := by
  unfold QueueGetAt queueGet; rw [arg_all, arg_all]; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff closed_iff (truth_iff fun _ _ => if_iff (if_iff (loads_iff fun _ _ => getWait_iff) (loads_iff fun _ _ => getTimed_iff)) (loads_iff fun _ _ => getTimed_iff))
def qsizeM (o : V) : M V := do let m ← readP o "_maxsize"; subM m (← meth (← readP o "_sem") "get_value")
def QsizeAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_maxsize" w s y fun m s => ReadP o "_sem" w s y fun x s => Meth x "get_value" [] w s y fun v s => SubAt m v w s y fun r s => y = (.ok r, s)
theorem qsize_iff {o w s y} : QsizeAt o w s y ↔ y = qsizeM o w s := by
  unfold QsizeAt qsizeM; simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => (subAt_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
/-- `not self._poll()`, of Queue and of SimpleQueue -/
def emptyM (o : V) : M V := do return .bool (!(← truthM (← meth o "_poll")))
def EmptyAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "_poll" [] w s y fun p s => Truth p w s y fun b s => (b = true → y = (.ok (.bool false), s)) ∧ (¬b = true → y = (.ok (.bool true), s))
theorem empty_iff {o w s y} : EmptyAt o w s y ↔ y = emptyM o w s := by unfold EmptyAt emptyM; simp only [bind_run]; exact meth_iff fun _ _ => truth_iff fun b _ => by cases b <;> simp <;> exact Iff.rfl
def fullM (o : V) : M V := do meth (← readP (← readP o "_sem") "_semlock") "_is_zero"
def FullAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_sem" w s y fun m s => ReadP m "_semlock" w s y fun l s => Meth l "_is_zero" [] w s y fun v s => y = (.ok v, s)
theorem full_iff {o w s y} : FullAt o w s y ↔ y = fullM o w s := by unfold FullAt fullM; mq
def getNowait (o : V) : M V := meth o "get" [.bool false]
def GetNowaitAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "get" [.bool false] w s y fun v s => y = (.ok v, s)
theorem getNowait_iff {o w s y} : GetNowaitAt o w s y ↔ y = getNowait o w s := meth_end
/-- a is self and obj. -/
def putNowait (a : V × V) : M V := meth a.1 "put" [a.2, .bool false]
def PutNowaitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Meth a.1 "put" [a.2, .bool false] w s y fun v s => y = (.ok v, s)
theorem putNowait_iff {a w s y} : PutNowaitAt a w s y ↔ y = putNowait a w s := meth_end

/-! ### The end of a queue (:138-171) -/
def closeQ (o : V) : M V := do
  let _ ← setV o "_closed" (.bool true); let c ← readP o "_close"
  if (← truthM c) = true then do let _ ← setV o "_close" .none; let _ ← callV c; return .none else return .none
def CloseQAt (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_closed" (.bool true) w s y fun s => ReadP o "_close" w s y fun c s => Truth c w s y fun b s => (b = true → Put o "_close" .none w s y fun s => Called c [] [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem closeQ_iff {o w s y} : CloseQAt o w s y ↔ y = closeQ o w s := by unfold CloseQAt closeQ; mq
def joinThread (o : V) : M V := do
  let _ ← call "debug" [st "Queue.join_thread()"]
  if (← truthM (← readP o "_closed")) = true then do if (← truthM (← readP o "_jointhread")) = true then do let _ ← meth o "_jointhread"; return .none else return .none
  else do let r ← repA o; raise (builtinX "AssertionError" [] (cs "Queue " ++ (r ++ cs " not closed")))
def JoinThreadAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "debug" [.str (cs "Queue.join_thread()")] s) y fun _ s => ReadP o "_closed" w s y fun c s => Truth c w s y fun c s =>
  (c = true → ReadP o "_jointhread" w s y fun j s => Truth j w s y fun b s => (b = true → Meth o "_jointhread" [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))) ∧
  (¬c = true → RepW w y .whole o s fun r s => y = (.error (builtinX "AssertionError" [] (cs "Queue " ++ (r ++ cs " not closed"))), s))
theorem joinThread_iff {o w s y} : JoinThreadAt o w s y ↔ y = joinThread o w s := by unfold JoinThreadAt joinThread; mq
def cancelJoin (o : V) : M V := do
  let _ ← call "debug" [st "Queue.cancel_join_thread()"]; let _ ← setV o "_joincancelled" (.bool true)
  match ← tryE (do meth (← readP o "_jointhread") "cancel") ["AttributeError"] with | .inl _ => return .none | .inr _ => return .none
def CancelJoinAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "debug" [.str (cs "Queue.cancel_join_thread()")] s) y fun _ s => Put o "_joincancelled" (.bool true) w s y fun s =>
  Attempt (fun r => ReadP o "_jointhread" w s r fun j s => Meth j "cancel" [] w s r fun v s => r = (.ok v, s)) ["AttributeError"] y (fun _ s => y = (.ok .none, s)) fun _ s => y = (.ok .none, s)
theorem cancelJoin_iff {o w s y} : CancelJoinAt o w s y ↔ y = cancelJoin o w s := by
  unfold CancelJoinAt cancelJoin; simp only [bind_run, tryE_run]
  exact on_iff fun _ _ => put_iff fun _ _ => attempt_iff (fun _ => readP_iff fun _ _ => meth_end) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
def terminateBroken (o : V) : M V := do
  let _ ← meth (← readP o "_reader") "close"
  if (← isWin) = true then do let _ ← meth (← readP o "_writer") "close"; let _ ← meth o "close"; let _ ← meth o "join_thread"; return .none else do let _ ← meth o "close"; let _ ← meth o "join_thread"; return .none
def TerminateBrokenAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_reader" w s y fun r s => Meth r "close" [] w s y fun _ s => IsWin w s y fun b s =>
  let Go : S → Prop := fun s => Meth o "close" [] w s y fun _ s => Meth o "join_thread" [] w s y fun _ s => y = (.ok .none, s)
  (b = true → ReadP o "_writer" w s y fun x s => Meth x "close" [] w s y fun _ s => Go s) ∧ (¬b = true → Go s)
theorem terminateBroken_iff {o w s y} : TerminateBrokenAt o w s y ↔ y = terminateBroken o w s := by unfold TerminateBrokenAt terminateBroken; mq

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq
