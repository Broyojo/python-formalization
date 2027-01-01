import PyLean.TextLibs.Aio.ReplMain
import PyLean.TextLibs.Aio.ToolsShow

/-! Lib/asyncio/tools.py, CPython 3.15.2: the functions that ask another process, print or end this one (:14-23, 147-149, 219-289), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- CycleFoundException.__init__(cycles, id2name) (:16-23) -/
def tvCycle (a : V × V × V) : L V := do let _ ← fn "super().__init__" [a.2.1,a.2.2] []; let _ ← sets a.1 "cycles" a.2.1; let _ ← sets a.1 "id2name" a.2.2; return .none
def TvCycle (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__init__" [a.2.1,a.2.2] s []) y fun _ s => Put a.1 "cycles" a.2.1 w s y fun s => Put a.1 "id2name" a.2.2 w s y fun s => y = (.ok (.none), s)
theorem tvCycle_iff {a w s y} : TvCycle a w s y ↔ Gives (tvCycle a) w s y := by
  unfold TvCycle tvCycle; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- get_all_awaited_by(pid) (:147-149) -/
def tvAll (pid : V) : L V := do let u ← fn "RemoteUnwinder" [pid] []; me u "get_all_awaited_by" [] [] >>= fun r => return r
def TvAll (pid : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "RemoteUnwinder" [pid] s []) y fun u s => MethK u "get_all_awaited_by" [] [] w s y fun r s => y = (.ok (r), s)
theorem tvAll_iff {pid w s y} : TvAll pid w s y ↔ Gives (tvAll pid) w s y := by
  unfold TvAll tvAll; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- exit_with_permission_help_text() (:227-239); k is the exception that is handled, if there is one. -/
def tvHelp (k : Names) : L V := do let x ← rd sysV "stderr"; let _ ← fn "print" [st "Error: The specified process cannot be attached to due to insufficient permissions.\nSee the Python documentation for details on required privileges and troubleshooting:\nhttps://docs.python.org/3/howto/remote_debugging.html#permission-requirements\n"] ((cs "file",x) :: k); let _ ← fn "sys.exit" [.int 1] k; return .none
def TvHelp (k : Names) (w : World) (s : S) (y : R V) : Prop := ReadP sysV "stderr" w s y fun x s => On (w.ask "print" [st "Error: The specified process cannot be attached to due to insufficient permissions.\nSee the Python documentation for details on required privileges and troubleshooting:\nhttps://docs.python.org/3/howto/remote_debugging.html#permission-requirements\n"] s ((cs "file",x) :: k)) y fun _ s => On (w.ask "sys.exit" [.int 1] s k) y fun _ s => y = (.ok (.none), s)
theorem tvHelp_iff {k w s y} : TvHelp k w s y ↔ Gives (tvHelp k) w s y := by
  unfold TvHelp tvHelp; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
structure AskArgs where
  pid : V
  retries : Option V
  /-- The __context__ of an exception, the __context__ of that, and so on -/
  ctx : X → List X
/-- The last failure is told (:257-261): of a RuntimeError the exception that it began with. -/
def tvLast (a : AskArgs) (e : X) : L V := do let g := if e.is "RuntimeError" = true then (e :: a.ctx e).getLastD e else e; let x ← rd sysV "stderr"; let _ ← fn "print" [.str (cs "Error retrieving tasks: " ++ g.text)] ((cs "file",x) :: handling e); let _ ← fn "sys.exit" [.int 1] (handling e); return .none
def TvLast (a : AskArgs) (e : X) (w : World) (s : S) (y : R V) : Prop := (let g := if e.is "RuntimeError" = true then (e :: a.ctx e).getLastD e else e; ReadP sysV "stderr" w s y fun x s => On (w.ask "print" [.str (cs "Error retrieving tasks: " ++ g.text)] s ((cs "file",x) :: handling e)) y fun _ s => On (w.ask "sys.exit" [.int 1] s (handling e)) y fun _ s => y = (.ok (.none), s))
theorem tvLast_iff {a e w s y} : TvLast a e w s y ↔ Gives (tvLast a e) w s y := by
  unfold TvLast tvLast; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- A computed value or exception -/
def exM {α : Type} (r : Except X α) : M α := match r with | .ok a => return a | .error e => raise e
def ExM {α β : Type} (r : Except X α) (_ : World) (s : S) (y : R β) (K : α → S → Prop) : Prop := (∀ a, r = .ok a → K a s) ∧ ∀ e, r = .error e → y = (.error e, s)
theorem exM_iff {α β : Type} {r : Except X α} {w s} {y : R β} {K} {k : α → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ExM r w s y K ↔ y = Then (exM r w s) k := by
  unfold ExM exM; cases r with
  | ok a => exact ⟨fun g => (h _ _).1 (g.1 a rfl), fun g => ⟨fun _ e => (by cases e; exact (h _ _).2 g), fun _ e => (by cases e)⟩⟩
  | error e => exact ⟨fun g => g.2 e rfl, fun g => ⟨fun _ q => (by cases q), fun _ q => (by cases q; exact g)⟩⟩
/-- `range(retries + 1)` ends at this number plus 1; of an object that is no number the answer is outside. -/
def turnsOf (v : V) : Except X Int := match numOf v with
  | some i => .ok i
  | none => match v with
    | .none => .error (typeX (cs "unsupported operand type(s) for +: 'NoneType' and 'int'"))
    | .str _ => .error (typeX (cs "can only concatenate str (not \"int\") to str"))
    | v => if (fltOf v).isSome = true then .error (typeX (cs "'float' object cannot be interpreted as an integer")) else .error badShape
/-- One turn of the loop (:246-261): i is attempt. What comes after a call of sys.exit() that comes back is the next turn. -/
def tvTurn (a : AskArgs) (n : Int) (i : Int) : L (Int ⊕ V) := do if i < n + 1 then do match ← tryL (α := V) (fn "get_all_awaited_by" [a.pid] [] >>= fun r => return r) ["PermissionError", "ProcessLookupError", "RuntimeError", "OSError", "UnicodeDecodeError", "MemoryError"] with | .inl e => (do if e.is "PermissionError" = true then do let _ ← fn "exit_with_permission_help_text" [] (handling e); return .inl (i + 1) else do if e.is "ProcessLookupError" = true then do let p ← lift (fmtA a.pid); let x ← rd sysV "stderr"; let _ ← fn "print" [.str (cs "Error: process " ++ (p ++ cs " not found."))] ((cs "file",x) :: handling e); let _ ← fn "sys.exit" [.int 1] (handling e); return .inl (i + 1) else do if i < n then return .inl (i + 1) else do let _ ← tvLast a e; return .inl (i + 1)) | .inr r => (return .inr r) else return .inr .none
def TvTurn (a : AskArgs) (n : Int) (w : World) (i : Int) (s : S) (y : R (Int ⊕ V)) : Prop := (i < n + 1 → Caught (fun z' : R V => On (w.ask "get_all_awaited_by" [a.pid] s []) z' fun r s => z' = (.ok (r), s)) ["PermissionError", "ProcessLookupError", "RuntimeError", "OSError", "UnicodeDecodeError", "MemoryError"] y (fun e s => (e.is "PermissionError" = true → On (w.ask "exit_with_permission_help_text" [] s (handling e)) y fun _ s => y = (.ok (.inl (i + 1)), s)) ∧ (¬(e.is "PermissionError" = true) → (e.is "ProcessLookupError" = true → FmtA a.pid w s y fun p s => ReadP sysV "stderr" w s y fun x s => On (w.ask "print" [.str (cs "Error: process " ++ (p ++ cs " not found."))] s ((cs "file",x) :: handling e)) y fun _ s => On (w.ask "sys.exit" [.int 1] s (handling e)) y fun _ s => y = (.ok (.inl (i + 1)), s)) ∧ (¬(e.is "ProcessLookupError" = true) → (i < n → y = (.ok (.inl (i + 1)), s)) ∧ (¬(i < n) → Behind (TvLast a e w s) y fun _ s => y = (.ok (.inl (i + 1)), s))))) (fun r s => y = (.ok (.inr r), s))) ∧ (¬(i < n + 1) → y = (.ok (.inr .none), s))
theorem tvTurn_iff {a n w i s y} : TvTurn a n w i s y ↔ Gives (tvTurn a n i) w s y := by
  unfold TvTurn tvTurn; exact gives_if (caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_if (step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_if (gives_pure) (behind_iff (fun _ => tvLast_iff) fun _ _ => gives_pure)))) (fun _ _ => gives_pure)) (gives_pure)
/-- _get_awaited_by_tasks(pid, retries) (:245-261) -/
def tvAsk (a : AskArgs) : L V := do let v := dflt a.retries (.int 3); let n ← lift (exM (turnsOf v)); loop (tvTurn a n) 0 >>= fun r => return r
def TvAsk (a : AskArgs) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg a.retries (.int 3) v → ExM (turnsOf v) w s y fun n s => Behind (Runs (TvTurn a n w) 0 s) y fun r s => y = (.ok (r), s)
theorem tvAsk_iff {a w s y} : TvAsk a w s y ↔ Gives (tvAsk a) w s y := by
  unfold TvAsk tvAsk; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => exM_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := TvTurn _ _ w) (step := tvTurn _ _) fun _ _ _ => tvTurn_iff) fun _ _ => gives_pure)
/-! ### What is shown -/
/-- `exception.id2name.get(tid, hex(tid))` for each tid of one cycle: hex(tid) is asked also when it is not used. -/
def cycleNames (names : List (Tools.Key × T)) : List Tools.Key → Except X (List T)
  | [] => .ok []
  | k :: l => do let h ← Tools.hexKey k; let r ← cycleNames names l; return (Tools.dget names k).getD h :: r
def CycleNames (p : List (Tools.Key × T) → List Tools.Key → Except X (List T)) : Prop := ∀ names, (∀ l : List Int, p names (l.map .int) = .ok (l.map fun i => match Tools.dget names (.int i) with | some n => n | none => (if i < 0 then cs "-0x" else cs "0x") ++ (Nat.toDigits 16 i.natAbs).map Char.toNat)) ∧
  ∀ l, (∃ t, Tools.Key.str t ∈ l) → p names l = .error (builtinX "TypeError" [] (cs "'str' object cannot be interpreted as an integer"))
theorem cycleNames_law : CycleNames cycleNames := fun names => ⟨fun l => by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons]; unfold cycleNames; rw [ih]
    show Except.ok _ = _; rw [List.map_cons]; congr 2
    have : Tools.hexK i = (if i < 0 then cs "-0x" else cs "0x") ++ (Nat.toDigits 16 i.natAbs).map Char.toNat := by unfold Tools.hexK; split <;> rfl
    rw [this]; cases Tools.dget names (.int i) <;> rfl, fun l => by
  induction l with
  | nil => rintro ⟨_, m⟩; cases m
  | cons k l ih =>
    rintro ⟨t, m⟩; unfold cycleNames
    cases k with
    | str _ => rfl
    | int i => rw [ih ⟨t, (List.mem_cons.1 m).resolve_left fun q => by cases q⟩]; rfl⟩
/-- `' → '` -/
def arrowT : T := [0x20, 0x2192, 0x20]
/-- One turn of `for c in exception.cycles` (:222-224) -/
def tvOneCycle (names : List (Tools.Key × T)) (l : List (List Tools.Key)) : L (List (List Tools.Key) ⊕ V) := optL l.head? (fun c => (do let t ← lift (exM (cycleNames names c)); let x ← rd sysV "stderr"; let _ ← fn "print" [.str (cs "cycle: " ++ Tools.joined arrowT t)] [(cs "file",x)]; return .inl l.tail)) (return .inr .none)
def TvOneCycle (names : List (Tools.Key × T)) (w : World) (l : List (List Tools.Key)) (s : S) (y : R (List (List Tools.Key) ⊕ V)) : Prop := (∀ c, l.head? = some c → ExM (cycleNames names c) w s y fun t s => ReadP sysV "stderr" w s y fun x s => On (w.ask "print" [.str (cs "cycle: " ++ Tools.joined arrowT t)] s [(cs "file",x)]) y fun _ s => y = (.ok (.inl l.tail), s)) ∧ (l.head? = none → y = (.ok (.inr .none), s))
theorem tvOneCycle_iff {names w l s y} : TvOneCycle names w l s y ↔ Gives (tvOneCycle names l) w s y := by
  unfold TvOneCycle tvOneCycle; exact optL_iff (fun _ => step_iff (fun _ h => exM_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
structure CycleExc where
  cycles : List (List Tools.Key)
  names : List (Tools.Key × T)
/-- _print_cycle_exception(exception) (:219-224) -/
def tvTell (e : CycleExc) : L V := do let x ← rd sysV "stderr"; let _ ← fn "print" [st "ERROR: await-graph contains cycles - cannot print a tree!"] [(cs "file",x)]; let x ← rd sysV "stderr"; let _ ← fn "print" [st ""] [(cs "file",x)]; loop (tvOneCycle e.names) e.cycles >>= fun r => return r
def TvTell (e : CycleExc) (w : World) (s : S) (y : R V) : Prop := ReadP sysV "stderr" w s y fun x s => On (w.ask "print" [st "ERROR: await-graph contains cycles - cannot print a tree!"] s [(cs "file",x)]) y fun _ s => ReadP sysV "stderr" w s y fun x s => On (w.ask "print" [st ""] s [(cs "file",x)]) y fun _ s => Behind (Runs (TvOneCycle e.names w) e.cycles s) y fun r s => y = (.ok (r), s)
theorem tvTell_iff {e w s y} : TvTell e w s y ↔ Gives (tvTell e) w s y := by
  unfold TvTell tvTell; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := TvOneCycle _ w) (step := tvOneCycle _) fun _ _ _ => tvOneCycle_iff) fun _ _ => gives_pure
/-- `f'{v:<n}'` of a text or an int; an object is outside. -/
def padded (v : V) (n : Nat) : Except X T :=
  let fill := fun t : T => t ++ List.replicate (n - t.length) 32
  match v with
  | .str t => .ok (fill t)
  | .int i => .ok (fill (Tools.decT i))
  | .bool b => .ok (fill (if b = true then cs "1" else cs "0"))
  | v => if isObj v = true then .error badShape else .error (typeX (cs "unsupported format string passed to " ++ (kindName v ++ cs ".__format__")))
def cellsOf (k : T) : List Nat → List V → Except X (List T)
  | [], _ => .ok []
  | _ :: _, [] => .error (builtinX "IndexError" ["LookupError"] (k ++ cs " index out of range"))
  | n :: ns, v :: vs => do let t ← padded v n; let r ← cellsOf k ns vs; return t :: r
/-- The line of one row, which is a list or a tuple (:275) -/
def rowLine (v : V) : Except X T := match itemsU v with
  | some l => if isObj v = true then .error badShape else do let r ← cellsOf (kindName v) [10, 20, 20, 50, 50, 15, 15] l; return Tools.joined (cs " ") r
  | none => .error badShape
/-- t, and spaces up to the width n -/
def leftT (n : Nat) (t : T) : T := t ++ List.replicate (n - t.length) 32
def RowLine (p : V → Except X T) : Prop := ∀ (i : Int) (a b c d e f : T), p (V.list [.int i, .str a, .str b, .str c, .str d, .str e, .str f]) =
  .ok (leftT 10 (Tools.decT i) ++ cs " " ++ leftT 20 a ++ cs " " ++ leftT 20 b ++ cs " " ++ leftT 50 c ++ cs " " ++ leftT 50 d ++ cs " " ++ leftT 15 e ++ cs " " ++ leftT 15 f)
theorem rowLine_law : RowLine rowLine := fun i a b c d e f => by
  show Except.ok _ = Except.ok _
  congr 1; simp [Tools.joined, List.intersperse, leftT, List.append_assoc]
/-- display_awaited_by_tasks_table(pid, retries=3) (:264-275) -/
def tvTable (a : V × Option V) : L V := do let n := dflt a.2 (.int 3); let t ← fn "_get_awaited_by_tasks" [a.1] [(cs "retries",n)]; let t ← fn "build_task_table" [t] []; let _ ← fn "print" [st "tid        task id              task name            coroutine stack                                    awaiter chain                                      awaiter name    awaiter id     "] []; let _ ← fn "print" [.str (List.replicate 180 45)] []; let _ ← forL t () fun _ row => (do let l ← lift (exM (rowLine row)); let _ ← fn "print" [.str l] []; return () : L Unit); return .none
def TvTable (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2 (.int 3) n → On (w.ask "_get_awaited_by_tasks" [a.1] s [(cs "retries",n)]) y fun t s => On (w.ask "build_task_table" [t] s []) y fun t s => On (w.ask "print" [st "tid        task id              task name            coroutine stack                                    awaiter chain                                      awaiter name    awaiter id     "] s []) y fun _ s => On (w.ask "print" [.str (List.replicate 180 45)] s []) y fun _ s => For t () (fun _ row s z' => ExM (rowLine row) w s z' fun l s => On (w.ask "print" [.str l] s []) z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (.none), s)
theorem tvTable_iff {a w s y} : TvTable a w s y ↔ Gives (tvTable a) w s y := by
  unfold TvTable tvTable; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => exM_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- `'\n'.join(v)` -/
def linesM (v : V) : M T := do let l ← iterJz v; let t ← textsM 0 l; return Tools.joined [10] t
def LinesAt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := IterJz v w s y fun l s => Texts s y 0 l fun t => K (t.intersperse [10]).flatten s
theorem linesM_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LinesAt v w s y K ↔ y = Then (linesM v w s) k := by
  unfold LinesAt linesM; simp only [bind_run, then_then, pure_run, then_ok]; exact iterJz_iff fun _ _ => texts_iff fun _ => h _ _
/-- display_awaited_by_tasks_tree(pid, retries=3) (:278-289); when sys.exit() comes back, result has no value. -/
def tvTree (a : V × Option V) : L V := do let n := dflt a.2 (.int 3); let t ← fn "_get_awaited_by_tasks" [a.1] [(cs "retries",n)]; match ← tryL (α := V) (fn "build_async_tree" [t] [] >>= fun r => return r) ["CycleFoundException"] with | .inl e => (do let _ ← fn "_print_cycle_exception" [excObj e] (handling e); let _ ← fn "sys.exit" [.int 1] (handling e); fail (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'result' where it is not associated with a value"))) | .inr r => (do let _ ← forL r () fun _ tree => (do let l ← lift (linesM tree); let _ ← fn "print" [.str l] []; return () : L Unit); return .none)
def TvTree (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2 (.int 3) n → On (w.ask "_get_awaited_by_tasks" [a.1] s [(cs "retries",n)]) y fun t s => Caught (fun z' : R V => On (w.ask "build_async_tree" [t] s []) z' fun r s => z' = (.ok (r), s)) ["CycleFoundException"] y (fun e s => On (w.ask "_print_cycle_exception" [excObj e] s (handling e)) y fun _ s => On (w.ask "sys.exit" [.int 1] s (handling e)) y fun _ s => y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'result' where it is not associated with a value")), s)) (fun r s => For r () (fun _ tree s z' => LinesAt tree w s z' fun l s => On (w.ask "print" [.str l] s []) z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (.none), s))
theorem tvTree_iff {a w s y} : TvTree a w s y ↔ Gives (tvTree a) w s y := by
  unfold TvTree tvTree; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_raise) (fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => linesM_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

