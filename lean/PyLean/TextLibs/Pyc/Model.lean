import PyLean.TextLibs.Pyk.Model

/-! Lib/_pyrepl/commands.py, CPython 3.15.2: the mirrors of the commands that do not change the buffer themselves, with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

structure PcNew where
  reader : V
  name : V
  event : V
/-- Command.__init__(self, reader, event_name, event) (:48-57) -/
def pcInit (o : V) (a : PcNew) : L V := do let _ ← sets o "reader" a.reader; let _ ← sets o "event" a.event; let _ ← sets o "event_name" a.name; return V.none
def PcInit (o : V) (a : PcNew) (w : World) (s : S) (y : R V) : Prop := Put o "reader" a.reader w s y fun s => Put o "event" a.event w s y fun s => Put o "event_name" a.name w s y fun s => y = (.ok (V.none), s)
theorem pcInit_iff {o a w s y} : PcInit o a w s y ↔ Gives (pcInit o a) w s y := by
  unfold PcInit pcInit; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- Command.do(self) (:59-60) -/
def pcDo (_o : V) : L V := return V.none
def PcDo (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (V.none), s)
theorem pcDo_iff {_o w s y} : PcDo _o w s y ↔ Gives (pcDo _o) w s y := by
  unfold PcDo pcDo; exact gives_pure
/-- is_kill(command) (:99-100) -/
def pcKill (c : V) : L V := do if c = .none then return .bool false else fn "issubclass" [c, cls "KillCommand"] [] >>= fun b => return b
def PcKill (c : V) (w : World) (s : S) (y : R V) : Prop := (c = .none → y = (.ok (.bool false), s)) ∧ (¬c = .none → On (w.ask "issubclass" [c, cls "KillCommand"] s []) y fun b s => y = (.ok (b), s))
theorem pcKill_iff {c w s y} : PcKill c w s y ↔ Gives (pcKill c) w s y := by
  unfold PcKill pcKill; exact gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- is_yank(command) (:103-104) -/
def pcYankIs (c : V) : L V := do if c = .none then return .bool false else fn "issubclass" [c, cls "YankCommand"] [] >>= fun b => return b
def PcYankIs (c : V) (w : World) (s : S) (y : R V) : Prop := (c = .none → y = (.ok (.bool false), s)) ∧ (¬c = .none → On (w.ask "issubclass" [c, cls "YankCommand"] s []) y fun b s => y = (.ok (b), s))
theorem pcYankIs_iff {c w s y} : PcYankIs c w s y ↔ Gives (pcYankIs c) w s y := by
  unfold PcYankIs pcYankIs; exact gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- o.n, an int -/
def pcNum (o : V) (n : String) : L Int := do let v ← rd o n; optL (numOf v) (fun i => (return i)) (fail badShape)
def PcNum (o : V) (n : String) (w : World) (s : S) (y : R Int) : Prop := ReadP o n w s y fun v s => (∀ i, (numOf v) = some i → y = (.ok (i), s)) ∧ ((numOf v) = none → y = (.error badShape, s))
theorem pcNum_iff {o n w s y} : PcNum o n w s y ↔ Gives (pcNum o n) w s y := by
  unfold PcNum pcNum; exact step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise)
/-- self.event, a list of texts -/
def pcEvent (o : V) : L (List T) := do let v ← rd o "event"; optL (pkTexts v) (fun l => (return l)) (fail badShape)
def PcEvent (o : V) (w : World) (s : S) (y : R (List T)) : Prop := ReadP o "event" w s y fun v s => (∀ l, (pkTexts v) = some l → y = (.ok (l), s)) ∧ ((pkTexts v) = none → y = (.error badShape, s))
theorem pcEvent_iff {o w s y} : PcEvent o w s y ↔ Gives (pcEvent o) w s y := by
  unfold PcEvent pcEvent; exact step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise)
/-- int(c) -/
def pcInt (t : T) : L Int := optL (pkInt t 10) (fun i => (return i)) (do let r ← lift (repA (.str t)); fail (valueX (cs "invalid literal for int() with base 10: " ++ r)))
def PcInt (t : T) (w : World) (s : S) (y : R Int) : Prop := (∀ i, (pkInt t 10) = some i → y = (.ok (i), s)) ∧ ((pkInt t 10) = none → RepW w y .whole (.str t) s fun r s => y = (.error (valueX (cs "invalid literal for int() with base 10: " ++ r)), s))
theorem pcInt_iff {t w s y} : PcInt t w s y ↔ Gives (pcInt t) w s y := by
  unfold PcInt pcInt; exact optL_iff (fun _ => gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- :117-121 -/
def pcSign (r : V) : L Unit := do let a ← rd r "arg"; if a = .none then do let _ ← sets r "arg" (.int (-1)); return () else do let i ← pcNum r "arg"; let _ ← sets r "arg" (.int (-i)); return ()
def PcSign (r : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP r "arg" w s y fun a s => (a = .none → Put r "arg" (.int (-1)) w s y fun s => y = (.ok (()), s)) ∧ (¬a = .none → Behind (PcNum r "arg" w s) y fun i s => Put r "arg" (.int (-i)) w s y fun s => y = (.ok (()), s))
theorem pcSign_iff {r w s y} : PcSign r w s y ↔ Gives (pcSign r) w s y := by
  unfold PcSign pcSign; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => pcNum_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- :124-130 -/
def pcMore (r : V) (d : Int) : L Unit := do let a ← rd r "arg"; if a = .none then do let _ ← sets r "arg" (.int d); return () else do let i ← pcNum r "arg"; if i < 0 then do let i ← pcNum r "arg"; let _ ← sets r "arg" (.int (10 * i - d)); return () else do let i ← pcNum r "arg"; let _ ← sets r "arg" (.int (10 * i + d)); return ()
def PcMore (r : V) (d : Int) (w : World) (s : S) (y : R Unit) : Prop := ReadP r "arg" w s y fun a s => (a = .none → Put r "arg" (.int d) w s y fun s => y = (.ok (()), s)) ∧ (¬a = .none → Behind (PcNum r "arg" w s) y fun i s => (i < 0 → Behind (PcNum r "arg" w s) y fun i s => Put r "arg" (.int (10 * i - d)) w s y fun s => y = (.ok (()), s)) ∧ (¬(i < 0) → Behind (PcNum r "arg" w s) y fun i s => Put r "arg" (.int (10 * i + d)) w s y fun s => y = (.ok (()), s)))
theorem pcMore_iff {r d w s y} : PcMore r d w s y ↔ Gives (pcMore r d) w s y := by
  unfold PcMore pcMore; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => pcNum_iff) fun _ _ => gives_if (behind_iff (fun _ => pcNum_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => pcNum_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))
/-- digit_arg.do(self) (:113-131) -/
def pcDigit (o : V) : L V := do let r ← rd o "reader"; let l ← pcEvent o; optL l.getLast? (fun c => (do if c = cs "-" then do let _ ← pcSign r; let _ ← me r "invalidate_prompt" [] []; return V.none else do let d ← pcInt c; let _ ← pcMore r d; let _ ← me r "invalidate_prompt" [] []; return V.none)) (fail (builtinX "IndexError" ["LookupError"] (cs "list index out of range")))
def PcDigit (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => Behind (PcEvent o w s) y fun l s => (∀ c, l.getLast? = some c → (c = cs "-" → Behind (PcSign r w s) y fun _ s => MethK r "invalidate_prompt" [] [] w s y fun _ s => y = (.ok (V.none), s)) ∧ (¬(c = cs "-") → Behind (PcInt c w s) y fun d s => Behind (PcMore r d w s) y fun _ s => MethK r "invalidate_prompt" [] [] w s y fun _ s => y = (.ok (V.none), s))) ∧ (l.getLast? = none → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s))
theorem pcDigit_iff {o w s y} : PcDigit o w s y ↔ Gives (pcDigit o) w s y := by
  unfold PcDigit pcDigit; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pcEvent_iff) fun _ _ => optL_iff (fun _ => gives_if (behind_iff (fun _ => pcSign_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (behind_iff (fun _ => pcInt_iff) fun _ _ => behind_iff (fun _ => pcMore_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (gives_raise)
/-- clear_screen.do(self) (:134-138) -/
def pcClear (o : V) : L V := do let r ← rd o "reader"; let _ ← fn "trace" [st "command.clear_screen"] []; let c ← rd r "console"; let _ ← me c "clear" [] []; let _ ← me r "invalidate_full" [] []; return V.none
def PcClear (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => On (w.ask "trace" [st "command.clear_screen"] s []) y fun _ s => ReadP r "console" w s y fun c s => MethK c "clear" [] [] w s y fun _ s => MethK r "invalidate_full" [] [] w s y fun _ s => y = (.ok (V.none), s)
theorem pcClear_iff {o w s y} : PcClear o w s y ↔ Gives (pcClear o) w s y := by
  unfold PcClear pcClear; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- refresh.do(self) (:142-144) -/
def pcRefresh (o : V) : L V := do let _ ← fn "trace" [st "command.refresh"] []; let r ← rd o "reader"; let _ ← me r "invalidate_full" [] []; return V.none
def PcRefresh (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "trace" [st "command.refresh"] s []) y fun _ s => ReadP o "reader" w s y fun r s => MethK r "invalidate_full" [] [] w s y fun _ s => y = (.ok (V.none), s)
theorem pcRefresh_iff {o w s y} : PcRefresh o w s y ↔ Gives (pcRefresh o) w s y := by
  unfold PcRefresh pcRefresh; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- repaint.do(self) (:148-151) -/
def pcRepaint (o : V) : L V := do let _ ← fn "trace" [st "command.repaint"] []; let r ← rd o "reader"; let _ ← me r "invalidate_full" [] []; let r ← rd o "reader"; let c ← rd r "console"; let _ ← me c "repaint" [] []; return V.none
def PcRepaint (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "trace" [st "command.repaint"] s []) y fun _ s => ReadP o "reader" w s y fun r s => MethK r "invalidate_full" [] [] w s y fun _ s => ReadP o "reader" w s y fun r s => ReadP r "console" w s y fun c s => MethK c "repaint" [] [] w s y fun _ s => y = (.ok (V.none), s)
theorem pcRepaint_iff {o w s y} : PcRepaint o w s y ↔ Gives (pcRepaint o) w s y := by
  unfold PcRepaint pcRepaint; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- unix_line_discard.do(self) (:168-170) -/
def pcDiscard (o : V) : L V := do let r ← rd o "reader"; let f ← rd o "kill_range"; let a ← me r "bol" [] []; let b ← rd r "pos"; let _ ← app f [a, b] []; return V.none
def PcDiscard (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => ReadP o "kill_range" w s y fun f s => MethK r "bol" [] [] w s y fun a s => ReadP r "pos" w s y fun b s => Called f [a, b] [] w s y fun _ s => y = (.ok (V.none), s)
theorem pcDiscard_iff {o w s y} : PcDiscard o w s y ↔ Gives (pcDiscard o) w s y := by
  unfold PcDiscard pcDiscard; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- range(n) as its members -/
def pcRange (n : Int) : V := V.list ((List.range n.toNat).map fun i => .int (i : Nat))
/-- range(r.get_arg()) -/
def pcTimes (r : V) : L V := do let n ← me r "get_arg" [] []; optL (numOf n) (fun i => (return pcRange i)) (do if isObj n = true then fail badShape else fail (typeX (cs "'" ++ kindName n ++ cs "' object cannot be interpreted as an integer")))
def PcTimes (r : V) (w : World) (s : S) (y : R V) : Prop := MethK r "get_arg" [] [] w s y fun n s => (∀ i, (numOf n) = some i → y = (.ok (pcRange i), s)) ∧ ((numOf n) = none → (isObj n = true → y = (.error badShape, s)) ∧ (¬(isObj n = true) → y = (.error (typeX (cs "'" ++ kindName n ++ cs "' object cannot be interpreted as an integer")), s)))
theorem pcTimes_iff {r w s y} : PcTimes r w s y ↔ Gives (pcTimes r) w s y := by
  unfold PcTimes pcTimes; exact step_iff (fun _ h => methK_iff' h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_if (gives_raise) (gives_raise))
/-- unix_word_rubout.do(self) (:174-177) and backward_kill_word.do(self) (:188-191) -/
def pcRubout (o : V) : L V := do let r ← rd o "reader"; let n ← pcTimes r; let _ ← forL n () fun _ _i => (do let f ← rd o "kill_range"; let a ← me r "bow" [] []; let b ← rd r "pos"; let _ ← app f [a, b] []; return () : L Unit); return V.none
def PcRubout (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => Behind (PcTimes r w s) y fun n s => For n () (fun _ _i s z' => ReadP o "kill_range" w s z' fun f s => MethK r "bow" [] [] w s z' fun a s => ReadP r "pos" w s z' fun b s => Called f [a, b] [] w s z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (V.none), s)
theorem pcRubout_iff {o w s y} : PcRubout o w s y ↔ Gives (pcRubout o) w s y := by
  unfold PcRubout pcRubout; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pcTimes_iff) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- kill_word.do(self) (:181-184) -/
def pcKillWord (o : V) : L V := do let r ← rd o "reader"; let n ← pcTimes r; let _ ← forL n () fun _ _i => (do let f ← rd o "kill_range"; let a ← rd r "pos"; let b ← me r "eow" [] []; let _ ← app f [a, b] []; return () : L Unit); return V.none
def PcKillWord (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => Behind (PcTimes r w s) y fun n s => For n () (fun _ _i s z' => ReadP o "kill_range" w s z' fun f s => ReadP r "pos" w s z' fun a s => MethK r "eow" [] [] w s z' fun b s => Called f [a, b] [] w s z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (V.none), s)
theorem pcKillWord_iff {o w s y} : PcKillWord o w s y ↔ Gives (pcKillWord o) w s y := by
  unfold PcKillWord pcKillWord; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pcTimes_iff) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure

/-- v[-1] for a list -/
def pcLast (v : V) : L V := optL (lstIn v) (fun l => (optL l.getLast? (fun x => (return x)) (fail (builtinX "IndexError" ["LookupError"] (cs "list index out of range"))))) (fail badShape)
def PcLast (v : V) (_ : World) (s : S) (y : R V) : Prop := (∀ l, (lstIn v) = some l → (∀ x, l.getLast? = some x → y = (.ok (x), s)) ∧ (l.getLast? = none → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s))) ∧ ((lstIn v) = none → y = (.error badShape, s))
theorem pcLast_iff {v w s y} : PcLast v w s y ↔ Gives (pcLast v) w s y := by
  unfold PcLast pcLast; exact optL_iff (fun _ => optL_iff (fun _ => gives_pure) (gives_raise)) (gives_raise)
/-- yank.do(self) (:195-200) -/
def pcYank (o : V) : L V := do let r ← rd o "reader"; let b ← flagL r "kill_ring"; if b = true then do let f ← rd r "insert"; let k ← rd r "kill_ring"; let x ← pcLast k; let _ ← app f [x] []; return V.none else do let _ ← me r "error" [st "nothing to yank"] []; return V.none
def PcYank (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => Behind (FlagL r "kill_ring" w s) y fun b s => (b = true → ReadP r "insert" w s y fun f s => ReadP r "kill_ring" w s y fun k s => Behind (PcLast k w s) y fun x s => Called f [x] [] w s y fun _ s => y = (.ok (V.none), s)) ∧ (¬b = true → MethK r "error" [st "nothing to yank"] [] w s y fun _ s => y = (.ok (V.none), s))
theorem pcYank_iff {o w s y} : PcYank o w s y ↔ Gives (pcYank o) w s y := by
  unfold PcYank pcYank; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pcLast_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- self.reader.console.finish() and self.reader.finish() -/
def pcFinish (o : V) : L Unit := do let r ← rd o "reader"; let c ← rd r "console"; let _ ← me c "finish" [] []; let r ← rd o "reader"; let _ ← me r "finish" [] []; return ()
def PcFinish (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "reader" w s y fun r s => ReadP r "console" w s y fun c s => MethK c "finish" [] [] w s y fun _ s => ReadP o "reader" w s y fun r s => MethK r "finish" [] [] w s y fun _ s => y = (.ok (()), s)
theorem pcFinish_iff {o w s y} : PcFinish o w s y ↔ Gives (pcFinish o) w s y := by
  unfold PcFinish pcFinish; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- interrupt.do(self) (:223-228), where SIGINT is 2 -/
def pcInterrupt (o : V) : L V := do let _ ← pcFinish o; let p ← fn "os.getpid" [] []; let _ ← fn "os.kill" [p, .int 2] []; return V.none
def PcInterrupt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (PcFinish o w s) y fun _ s => On (w.ask "os.getpid" [] s []) y fun p s => On (w.ask "os.kill" [p, .int 2] s []) y fun _ s => y = (.ok (V.none), s)
theorem pcInterrupt_iff {o w s y} : PcInterrupt o w s y ↔ Gives (pcInterrupt o) w s y := by
  unfold PcInterrupt pcInterrupt; exact behind_iff (fun _ => pcFinish_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- ctrl_c.do(self) (:232-235) -/
def pcCtrlC (o : V) : L V := do let _ ← pcFinish o; fail (⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩)
def PcCtrlC (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (PcFinish o w s) y fun _ s => y = (.error (⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩), s)
theorem pcCtrlC_iff {o w s y} : PcCtrlC o w s y ↔ Gives (pcCtrlC o) w s y := by
  unfold PcCtrlC pcCtrlC; exact behind_iff (fun _ => pcFinish_iff) fun _ _ => gives_raise
/-- suspend.do(self) (:239-253), where SIGSTOP is 19 on Linux -/
def pcSuspend (o : V) : L V := do let r ← rd o "reader"; let p ← rd r "pos"; let c ← rd r "console"; let _ ← me c "finish" [] []; let i ← fn "os.getpid" [] []; let _ ← fn "os.kill" [i, .int 19] []; let c ← rd r "console"; let _ ← me c "prepare" [] []; let _ ← sets r "pos" p; let _ ← me r "invalidate_full" [] []; let _ ← fn "trace" [st "command.suspend sync_rendered_screen"] []; let c ← rd r "console"; let f ← rd c "sync_rendered_screen"; let e ← fn "RenderedScreen.empty" [] []; let d ← rd r "console"; let q ← rd d "posxy"; let _ ← app f [e, q] []; return V.none
def PcSuspend (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => ReadP r "pos" w s y fun p s => ReadP r "console" w s y fun c s => MethK c "finish" [] [] w s y fun _ s => On (w.ask "os.getpid" [] s []) y fun i s => On (w.ask "os.kill" [i, .int 19] s []) y fun _ s => ReadP r "console" w s y fun c s => MethK c "prepare" [] [] w s y fun _ s => Put r "pos" p w s y fun s => MethK r "invalidate_full" [] [] w s y fun _ s => On (w.ask "trace" [st "command.suspend sync_rendered_screen"] s []) y fun _ s => ReadP r "console" w s y fun c s => ReadP c "sync_rendered_screen" w s y fun f s => On (w.ask "RenderedScreen.empty" [] s []) y fun e s => ReadP r "console" w s y fun d s => ReadP d "posxy" w s y fun q s => Called f [e, q] [] w s y fun _ s => y = (.ok (V.none), s)
theorem pcSuspend_iff {o w s y} : PcSuspend o w s y ↔ Gives (pcSuspend o) w s y := by
  unfold PcSuspend pcSuspend; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- left.do(self) (:319-326) -/
def pcLeft (o : V) : L V := do let r ← rd o "reader"; let n ← pcTimes r; let _ ← forL n () fun _ _i => (do let p ← pcNum r "pos"; if p - 1 ≥ 0 then do let _ ← sets r "pos" (.int (p - 1)); return () else do let q ← rd o "reader"; let _ ← me q "error" [st "start of buffer"] []; return () : L Unit); return V.none
def PcLeft (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => Behind (PcTimes r w s) y fun n s => For n () (fun _ _i s z' => Behind (PcNum r "pos" w s) z' fun p s => (p - 1 ≥ 0 → Put r "pos" (.int (p - 1)) w s z' fun s => z' = (.ok (()), s)) ∧ (¬(p - 1 ≥ 0) → ReadP o "reader" w s z' fun q s => MethK q "error" [st "start of buffer"] [] w s z' fun _ s => z' = (.ok (()), s))) w s y fun _ s => y = (.ok (V.none), s)
theorem pcLeft_iff {o w s y} : PcLeft o w s y ↔ Gives (pcLeft o) w s y := by
  unfold PcLeft pcLeft; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pcTimes_iff) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => pcNum_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) fun _ _ => gives_pure
/-- right.do(self) (:330-338) -/
def pcRight (o : V) : L V := do let r ← rd o "reader"; let b ← rd r "buffer"; let n ← pcTimes r; let _ ← forL n () fun _ _i => (do let p ← pcNum r "pos"; let m ← lift (lenZ b); if p + 1 ≤ m then do let _ ← sets r "pos" (.int (p + 1)); return () else do let q ← rd o "reader"; let _ ← me q "error" [st "end of buffer"] []; return () : L Unit); return V.none
def PcRight (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => ReadP r "buffer" w s y fun b s => Behind (PcTimes r w s) y fun n s => For n () (fun _ _i s z' => Behind (PcNum r "pos" w s) z' fun p s => LenZ b w s z' fun m s => (p + 1 ≤ m → Put r "pos" (.int (p + 1)) w s z' fun s => z' = (.ok (()), s)) ∧ (¬(p + 1 ≤ m) → ReadP o "reader" w s z' fun q s => MethK q "error" [st "end of buffer"] [] w s z' fun _ s => z' = (.ok (()), s))) w s y fun _ s => y = (.ok (V.none), s)
theorem pcRight_iff {o w s y} : PcRight o w s y ↔ Gives (pcRight o) w s y := by
  unfold PcRight pcRight; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pcTimes_iff) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => pcNum_iff) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) fun _ _ => gives_pure
/-- self.reader.pos = v -/
def pcPut (o v : V) : L V := do let r ← rd o "reader"; let _ ← sets r "pos" v; return V.none
def PcPut (o v : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => Put r "pos" v w s y fun s => y = (.ok (V.none), s)
theorem pcPut_iff {o v w s y} : PcPut o v w s y ↔ Gives (pcPut o v) w s y := by
  unfold PcPut pcPut; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- beginning_of_line.do(self) (:342-343) -/
def pcBol (o : V) : L V := do let r ← rd o "reader"; let v ← me r "bol" [] []; pcPut o v
def PcBol (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => MethK r "bol" [] [] w s y fun v s => PcPut o v w s y
theorem pcBol_iff {o w s y} : PcBol o w s y ↔ Gives (pcBol o) w s y := by
  unfold PcBol pcBol; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => pcPut_iff
/-- end_of_line.do(self) (:347-348) -/
def pcEol (o : V) : L V := do let r ← rd o "reader"; let v ← me r "eol" [] []; pcPut o v
def PcEol (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => MethK r "eol" [] [] w s y fun v s => PcPut o v w s y
theorem pcEol_iff {o w s y} : PcEol o w s y ↔ Gives (pcEol o) w s y := by
  unfold PcEol pcEol; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => pcPut_iff
/-- home.do(self) (:352-353) -/
def pcHome (o : V) : L V := pcPut o (.int 0)
def PcHome (o : V) (w : World) (s : S) (y : R V) : Prop := PcPut o (.int 0) w s y
theorem pcHome_iff {o w s y} : PcHome o w s y ↔ Gives (pcHome o) w s y := by
  unfold PcHome pcHome; exact pcPut_iff
/-- end.do(self) (:357-358) -/
def pcEnd (o : V) : L V := do let r ← rd o "reader"; let b ← rd r "buffer"; let n ← lift (lenZ b); pcPut o (.int n)
def PcEnd (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => ReadP r "buffer" w s y fun b s => LenZ b w s y fun n s => PcPut o (.int n) w s y
theorem pcEnd_iff {o w s y} : PcEnd o w s y ↔ Gives (pcEnd o) w s y := by
  unfold PcEnd pcEnd; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => pcPut_iff
/-- forward_word.do(self) (:362-365) -/
def pcForward (o : V) : L V := do let r ← rd o "reader"; let n ← pcTimes r; let _ ← forL n () fun _ _i => (do let p ← me r "eow" [] []; let _ ← sets r "pos" p; return () : L Unit); return V.none
def PcForward (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => Behind (PcTimes r w s) y fun n s => For n () (fun _ _i s z' => MethK r "eow" [] [] w s z' fun p s => Put r "pos" p w s z' fun s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (V.none), s)
theorem pcForward_iff {o w s y} : PcForward o w s y ↔ Gives (pcForward o) w s y := by
  unfold PcForward pcForward; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pcTimes_iff) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- backward_word.do(self) (:369-372) -/
def pcBackward (o : V) : L V := do let r ← rd o "reader"; let n ← pcTimes r; let _ ← forL n () fun _ _i => (do let p ← me r "bow" [] []; let _ ← sets r "pos" p; return () : L Unit); return V.none
def PcBackward (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => Behind (PcTimes r w s) y fun n s => For n () (fun _ _i s z' => MethK r "bow" [] [] w s z' fun p s => Put r "pos" p w s z' fun s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (V.none), s)
theorem pcBackward_iff {o w s y} : PcBackward o w s y ↔ Gives (pcBackward o) w s y := by
  unfold PcBackward pcBackward; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pcTimes_iff) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- A list or a text n times -/
def pcRepeat {α : Type} (l : List α) (n : Int) : List α := (List.replicate n.toNat l).flatten
/-- r.get_arg() as the factor of a list or a text -/
def pcCount (r : V) : L Int := do let n ← me r "get_arg" [] []; optL (numOf n) (fun i => (return i)) (do if isObj n = true then fail badShape else fail (typeX (cs "can't multiply sequence by non-int of type '" ++ kindName n ++ cs "'")))
def PcCount (r : V) (w : World) (s : S) (y : R Int) : Prop := MethK r "get_arg" [] [] w s y fun n s => (∀ i, (numOf n) = some i → y = (.ok (i), s)) ∧ ((numOf n) = none → (isObj n = true → y = (.error badShape, s)) ∧ (¬(isObj n = true) → y = (.error (typeX (cs "can't multiply sequence by non-int of type '" ++ kindName n ++ cs "'")), s)))
theorem pcCount_iff {r w s y} : PcCount r w s y ↔ Gives (pcCount r) w s y := by
  unfold PcCount pcCount; exact step_iff (fun _ h => methK_iff' h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_if (gives_raise) (gives_raise))
/-- :381-387 -/
def pcPasted (r p : V) : L Unit := do let c ← rd r "console"; let e ← me c "getpending" [] []; let d ← rd e "data"; let d ← lift (plusM "+=" (st "") d); let b ← lift (truthM d); let _ ← whenL b (do let _ ← me r "insert" [d] []; let _ ← me r "invalidate_buffer" [p] []; return ()); return ()
def PcPasted (r p : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP r "console" w s y fun c s => MethK c "getpending" [] [] w s y fun e s => ReadP e "data" w s y fun d s => PlusAt "+=" (st "") d w s y fun d s => Truth d w s y fun b s => Behind (WhenL b (fun s z' => MethK r "insert" [d] [] w s z' fun _ s => MethK r "invalidate_buffer" [p] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (()), s)
theorem pcPasted_iff {r p w s y} : PcPasted r p w s y ↔ Gives (pcPasted r p) w s y := by
  unfold PcPasted pcPasted; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- self_insert.do(self) (:376-387) -/
def pcSelf (o : V) : L V := do let r ← rd o "reader"; let l ← pcEvent o; let n ← pcCount r; let p ← rd r "pos"; let _ ← me r "insert" [Ut.listV ((pcRepeat l n).map V.str)] []; let b ← flagL r "paste_mode"; let _ ← whenL b (do let _ ← pcPasted r p; return ()); return V.none
def PcSelf (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => Behind (PcEvent o w s) y fun l s => Behind (PcCount r w s) y fun n s => ReadP r "pos" w s y fun p s => MethK r "insert" [Ut.listV ((pcRepeat l n).map V.str)] [] w s y fun _ s => Behind (FlagL r "paste_mode" w s) y fun b s => Behind (WhenL b (fun s z' => Behind (PcPasted r p w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (V.none), s)
theorem pcSelf_iff {o w s y} : PcSelf o w s y ↔ Gives (pcSelf o) w s y := by
  unfold PcSelf pcSelf; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pcEvent_iff) fun _ _ => behind_iff (fun _ => pcCount_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => pcPasted_iff) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- insert_nl.do(self) (:391-393) -/
def pcNewline (o : V) : L V := do let r ← rd o "reader"; let f ← rd r "insert"; let n ← pcCount r; let _ ← app f [.str (pcRepeat [10] n)] []; return V.none
def PcNewline (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => ReadP r "insert" w s y fun f s => Behind (PcCount r w s) y fun n s => Called f [.str (pcRepeat [10] n)] [] w s y fun _ s => y = (.ok (V.none), s)
theorem pcNewline_iff {o w s y} : PcNewline o w s y ↔ Gives (pcNewline o) w s y := by
  unfold PcNewline pcNewline; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pcCount_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- help.do(self) (:462-467) -/
def pcHelp (o : V) : L V := do let r ← rd o "reader"; let f ← me r "suspend" [] []; let _v ← Cs.withV f (fun _g => (do let h ← fn "_sitebuiltins._Helper" [] []; let m ← app h [] []; let r ← rd o "reader"; let _ ← sets r "msg" m; return V.none : L V)); let r ← rd o "reader"; let _ ← me r "invalidate_prompt" [] []; return V.none
def PcHelp (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => MethK r "suspend" [] [] w s y fun f s => Behind (fun z => Cs.WithV f (fun _g s z' => On (w.ask "_sitebuiltins._Helper" [] s []) z' fun h s => Called h [] [] w s z' fun m s => ReadP o "reader" w s z' fun r s => Put r "msg" m w s z' fun s => z' = (.ok (V.none), s)) w s z) y fun _v s => ReadP o "reader" w s y fun r s => MethK r "invalidate_prompt" [] [] w s y fun _ s => y = (.ok (V.none), s)
theorem pcHelp_iff {o w s y} : PcHelp o w s y ↔ Gives (pcHelp o) w s y := by
  unfold PcHelp pcHelp; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- invalid_key.do(self) (:471-474) -/
def pcBadKey (o : V) : L V := do let r ← rd o "reader"; let c ← rd r "console"; let p ← me c "getpending" [] []; let l ← pcEvent o; let d ← rd p "data"; let t ← lift (plusM "+" (.str l.flatten) d); optL (hmaText t) (fun t1 => (do let r ← rd o "reader"; let u ← lift (repA (.str t1)); let _ ← me r "error" [.str (cs "`" ++ u ++ cs "' not bound")] []; return V.none)) (fail badShape)
def PcBadKey (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => ReadP r "console" w s y fun c s => MethK c "getpending" [] [] w s y fun p s => Behind (PcEvent o w s) y fun l s => ReadP p "data" w s y fun d s => PlusAt "+" (.str l.flatten) d w s y fun t s => (∀ t1, (hmaText t) = some t1 → ReadP o "reader" w s y fun r s => RepW w y .whole (.str t1) s fun u s => MethK r "error" [.str (cs "`" ++ u ++ cs "' not bound")] [] w s y fun _ s => y = (.ok (V.none), s)) ∧ ((hmaText t) = none → y = (.error badShape, s))
theorem pcBadKey_iff {o w s y} : PcBadKey o w s y ↔ Gives (pcBadKey o) w s y := by
  unfold PcBadKey pcBadKey; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => pcEvent_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => optL_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_raise)
/-- invalid_command.do(self) (:478-480) -/
def pcBadCommand (o : V) : L V := do let n ← rd o "event_name"; optL (hmaText n) (fun n1 => (do let r ← rd o "reader"; let _ ← me r "error" [.str (cs "command `" ++ n1 ++ cs "' not known")] []; return V.none)) (fail badShape)
def PcBadCommand (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "event_name" w s y fun n s => (∀ n1, (hmaText n) = some n1 → ReadP o "reader" w s y fun r s => MethK r "error" [.str (cs "command `" ++ n1 ++ cs "' not known")] [] w s y fun _ s => y = (.ok (V.none), s)) ∧ ((hmaText n) = none → y = (.error badShape, s))
theorem pcBadCommand_iff {o w s y} : PcBadCommand o w s y ↔ Gives (pcBadCommand o) w s y := by
  unfold PcBadCommand pcBadCommand; exact step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_raise)
/-- self.reader.console.m() -/
def pcConsole (o : V) (m : String) : L Unit := do let r ← rd o "reader"; let c ← rd r "console"; let _ ← me c m [] []; return ()
def PcConsole (o : V) (m : String) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "reader" w s y fun r s => ReadP r "console" w s y fun c s => MethK c m [] [] w s y fun _ s => y = (.ok (()), s)
theorem pcConsole_iff {o m w s y} : PcConsole o m w s y ↔ Gives (pcConsole o m) w s y := by
  unfold PcConsole pcConsole; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- show_history.do(self) (:484-499), where os.linesep is "\n" -/
def pcHistory (o : V) : L V := do let _ ← pcConsole o "clear"; let r ← rd o "reader"; let h ← rd r "history"; optL (pkTexts h) (fun h1 => (do let _ ← pcConsole o "restore"; let p ← fn "get_pager" [] []; let f ← fn "gethistoryfile" [] []; let _ ← app p [.str (List.intercalate [10] h1), f] []; let _ ← pcConsole o "prepare"; let r ← rd o "reader"; let _ ← me r "invalidate_full" [] []; return V.none)) (fail badShape)
def PcHistory (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (PcConsole o "clear" w s) y fun _ s => ReadP o "reader" w s y fun r s => ReadP r "history" w s y fun h s => (∀ h1, (pkTexts h) = some h1 → Behind (PcConsole o "restore" w s) y fun _ s => On (w.ask "get_pager" [] s []) y fun p s => On (w.ask "gethistoryfile" [] s []) y fun f s => Called p [.str (List.intercalate [10] h1), f] [] w s y fun _ s => Behind (PcConsole o "prepare" w s) y fun _ s => ReadP o "reader" w s y fun r s => MethK r "invalidate_full" [] [] w s y fun _ s => y = (.ok (V.none), s)) ∧ ((pkTexts h) = none → y = (.error badShape, s))
theorem pcHistory_iff {o w s y} : PcHistory o w s y ↔ Gives (pcHistory o) w s y := by
  unfold PcHistory pcHistory; exact behind_iff (fun _ => pcConsole_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => pcConsole_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => pcConsole_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_raise)
/-- paste_mode.do(self) (:503-505) -/
def pcPaste (o : V) : L V := do let r ← rd o "reader"; let b ← flagL r "paste_mode"; let r ← rd o "reader"; let _ ← sets r "paste_mode" (.bool (!b)); let r ← rd o "reader"; let _ ← me r "invalidate_prompt" [] []; return V.none
def PcPaste (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "reader" w s y fun r s => Behind (FlagL r "paste_mode" w s) y fun b s => ReadP o "reader" w s y fun r s => Put r "paste_mode" (.bool (!b)) w s y fun s => ReadP o "reader" w s y fun r s => MethK r "invalidate_prompt" [] [] w s y fun _ s => y = (.ok (V.none), s)
theorem pcPaste_iff {o w s y} : PcPaste o w s y ↔ Gives (pcPaste o) w s y := by
  unfold PcPaste pcPaste; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- The end of a bracketed paste: ESC [201~ -/
def pcDone : T := 27 :: cs "[201~"
/-- Whether the text has the end of a paste in it -/
def pcHas : T → Bool
  | [] => false
  | c :: t => pcDone.isPrefixOf (c :: t) || pcHas t
/-- data.replace(done, ""), where the first k characters belong to one that is taken away -/
def pcDrop : Nat → T → T
  | _, [] => []
  | k + 1, _ :: t => pcDrop k t
  | 0, c :: t => if pcDone.isPrefixOf (c :: t) = true then pcDrop 5 t else c :: pcDrop 0 t
/-- One turn of the loop of perform_bracketed_paste.do() (:513-515) -/
def pcRead (o : V) (t : T) : L (T ⊕ T) := do if pcHas t = true then return .inr t else do let r ← rd o "reader"; let c ← rd r "console"; let e ← me c "getpending" [] []; let d ← rd e "data"; let u ← lift (plusM "+=" (.str t) d); optL (hmaText u) (fun u1 => (return .inl u1)) (fail badShape)
def PcRead (o : V) (w : World) (t : T) (s : S) (y : R (T ⊕ T)) : Prop := (pcHas t = true → y = (.ok (.inr t), s)) ∧ (¬(pcHas t = true) → ReadP o "reader" w s y fun r s => ReadP r "console" w s y fun c s => MethK c "getpending" [] [] w s y fun e s => ReadP e "data" w s y fun d s => PlusAt "+=" (.str t) d w s y fun u s => (∀ u1, (hmaText u) = some u1 → y = (.ok (.inl u1), s)) ∧ ((hmaText u) = none → y = (.error badShape, s)))
theorem pcRead_iff {o w t s y} : PcRead o w t s y ↔ Gives (pcRead o t) w s y := by
  unfold PcRead pcRead; exact gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise))
/-- perform_bracketed_paste.do(self) (:509-521) -/
def pcBracketed (o : V) : L V := do let a ← fn "time.time" [] []; let z := ([] : T); let t ← loop (pcRead o) z; let b ← fn "time.time" [] []; let d ← lift (subM b a); let _ ← fn "trace" [st "bracketed pasting of {l} chars done in {s:.2f}s"] [(cs "l", .int t.length), (cs "s", d)]; let r ← rd o "reader"; let _ ← me r "insert" [.str (pcDrop 0 t)] []; return V.none
def PcBracketed (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "time.time" [] s []) y fun a s => (let z := ([] : T); Behind (Runs (PcRead o w) z s) y fun t s => On (w.ask "time.time" [] s []) y fun b s => SubAt b a w s y fun d s => On (w.ask "trace" [st "bracketed pasting of {l} chars done in {s:.2f}s"] s [(cs "l", .int t.length), (cs "s", d)]) y fun _ s => ReadP o "reader" w s y fun r s => MethK r "insert" [.str (pcDrop 0 t)] [] w s y fun _ s => y = (.ok (V.none), s))
theorem pcBracketed_iff {o w s y} : PcBracketed o w s y ↔ Gives (pcBracketed o) w s y := by
  unfold PcBracketed pcBracketed; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := PcRead _ w) (step := pcRead _) fun _ _ _ => pcRead_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => subAt_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

