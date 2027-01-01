import PyLean.TextLibs.Aio.ProRead

/-! Lib/asyncio/proactor_events.py, CPython 3.15.2: _ProactorBaseWritePipeTransport and _ProactorWritePipeTransport (:330-456), _ProactorDuplexPipeTransport and _ProactorSocketTransport (:619-654), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

structure ProWriteBy where
  self : V
  data : V
  kind : T
/-- The data and the state are fit for a write (:337-344); kind is the name of the class of an object. -/
def qwMay (a : ProWriteBy) : L Unit := do let b ← askF "isinstance" [a.data,bytesLike] []; if b = true then do let b ← flagL a.self "_eof_written"; if b = true then fail (wireX "write_eof() already called") else do let q ← rd a.self "_empty_waiter"; if q = .none then return () else fail (wireX "unable to write; sendfile is in progress") else fail (typeX (cs "data argument must be a bytes-like object, not " ++ typeBy (fun _ => a.kind) a.data))
def QwMay (a : ProWriteBy) (w : World) (s : S) (y : R Unit) : Prop := Behind (AskF "isinstance" [a.data,bytesLike] [] w s) y fun b s => (b = true → Behind (FlagL a.self "_eof_written" w s) y fun b s => (b = true → y = (.error (wireX "write_eof() already called"), s)) ∧ (¬b = true → ReadP a.self "_empty_waiter" w s y fun q s => (q = .none → y = (.ok (()), s)) ∧ (¬q = .none → y = (.error (wireX "unable to write; sendfile is in progress"), s)))) ∧ (¬b = true → y = (.error (typeX (cs "data argument must be a bytes-like object, not " ++ typeBy (fun _ => a.kind) a.data)), s))
theorem qwMay_iff {a w s y} : QwMay a w s y ↔ Gives (qwMay a) w s y := by
  unfold QwMay qwMay; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (gives_raise))) (gives_raise)
/-- Nothing is being written: a write of bytes(data) begins (:361-364). -/
def qwFirst (o d : V) : L V := do let q ← rd o "_buffer"; if q = .none then do let f ← rd o "_loop_writing"; let b ← lift (bytesM d); let _ ← app f [] [(cs "data",b)]; return .none else fail (assertX "")
def QwFirst (o d : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_buffer" w s y fun q s => (q = .none → ReadP o "_loop_writing" w s y fun f s => BytesM d w s y fun b s => Called f [] [(cs "data",b)] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬q = .none → y = (.error (assertX ""), s))
theorem qwFirst_iff {o d w s y} : QwFirst o d w s y ↔ Gives (qwFirst o d) w s y := by
  unfold QwFirst qwFirst; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => bytesM_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_raise)
/-- A write is under way: the data is copied into the buffer (:365-372). -/
def qwStore (o d : V) : L V := do let b ← flagL o "_buffer"; if b = true then do let q ← rd o "_buffer"; let _ ← me q "extend" [d] []; let _ ← me o "_maybe_pause_protocol" [] []; return .none else do let q ← fn "bytearray" [d] []; let _ ← sets o "_buffer" q; let _ ← me o "_maybe_pause_protocol" [] []; return .none
def QwStore (o d : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_buffer" w s) y fun b s => (b = true → ReadP o "_buffer" w s y fun q s => MethK q "extend" [d] [] w s y fun _ s => MethK o "_maybe_pause_protocol" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → On (w.ask "bytearray" [d] s []) y fun q s => Put o "_buffer" q w s y fun s => MethK o "_maybe_pause_protocol" [] [] w s y fun _ s => y = (.ok (.none), s))
theorem qwStore_iff {o d w s y} : QwStore o d w s y ↔ Gives (qwStore o d) w s y := by
  unfold QwStore qwStore; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- write(data) (:336-372) -/
def qwWrite (a : ProWriteBy) : L V := do let _ ← qwMay a; let b ← lift (truthM a.data); if b = true then do let c ← flagL a.self "_conn_lost"; if c = true then swLate a.self else do let q ← rd a.self "_write_fut"; if q = .none then qwFirst a.self a.data else qwStore a.self a.data else return .none
def QwWrite (a : ProWriteBy) (w : World) (s : S) (y : R V) : Prop := Behind (QwMay a w s) y fun _ s => Truth a.data w s y fun b s => (b = true → Behind (FlagL a.self "_conn_lost" w s) y fun c s => (c = true → SwLate a.self w s y) ∧ (¬c = true → ReadP a.self "_write_fut" w s y fun q s => (q = .none → QwFirst a.self a.data w s y) ∧ (¬q = .none → QwStore a.self a.data w s y))) ∧ (¬b = true → y = (.ok (.none), s))
theorem qwWrite_iff {a w s y} : QwWrite a w s y ↔ Gives (qwWrite a) w s y := by
  unfold QwWrite qwWrite; exact behind_iff (fun _ => qwMay_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (swLate_iff) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (qwFirst_iff) (qwStore_iff))) (gives_pure)
/-- `f is not None and self._write_fut is None and self._closing` -/
def qwGone (o f : V) : L Bool := do if f = .none then return false else do let q ← rd o "_write_fut"; if q = .none then flagL o "_closing" >>= fun c => return c else return false
def QwGone (o f : V) (w : World) (s : S) (y : R Bool) : Prop := (f = .none → y = (.ok (false), s)) ∧ (¬f = .none → ReadP o "_write_fut" w s y fun q s => (q = .none → Behind (FlagL o "_closing" w s) y fun c s => y = (.ok (c), s)) ∧ (¬q = .none → y = (.ok (false), s)))
theorem qwGone_iff {o f w s y} : QwGone o f w s y ↔ Gives (qwGone o f) w s y := by
  unfold QwGone qwGone; exact gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure) (gives_pure))
/-- What is written next: the data that is given, else the buffer, which is taken away (:385-387) -/
def qwRest (o d : V) : L V := do if d = .none then do let q ← rd o "_buffer"; let _ ← sets o "_buffer" .none; return q else return d
def QwRest (o d : V) (w : World) (s : S) (y : R V) : Prop := (d = .none → ReadP o "_buffer" w s y fun q s => Put o "_buffer" .none w s y fun s => y = (.ok (q), s)) ∧ (¬d = .none → y = (.ok (d), s))
theorem qwRest_iff {o d w s y} : QwRest o d w s y ↔ Gives (qwRest o d) w s y := by
  unfold QwRest qwRest; exact gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure)
/-- There is nothing more to write (:389-399). -/
def qwEmpty (o : V) : L V := do let c ← flagL o "_closing"; let _ ← whenL c (do let _ ← stUp o; let _ ← urLeave o .none; return ()); let e ← flagL o "_eof_written"; let _ ← whenL e (do let _ ← swShut o; return ()); let _ ← me o "_maybe_resume_protocol" [] []; return .none
def QwEmpty (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_closing" w s) y fun c s => Behind (WhenL c (fun s z' => Behind (StUp o w s) z' fun _ s => Behind (UrLeave o .none w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (FlagL o "_eof_written" w s) y fun e s => Behind (WhenL e (fun s z' => Behind (SwShut o w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => MethK o "_maybe_resume_protocol" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem qwEmpty_iff {o w s y} : QwEmpty o w s y ↔ Gives (qwEmpty o) w s y := by
  unfold QwEmpty qwEmpty; exact behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => stUp_iff) fun _ _ => behind_iff (fun _ => urLeave_iff) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => swShut_iff) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- `self._write_fut.add_done_callback(self._loop_writing)` -/
def qwHook (o : V) : L Unit := do let q ← rd o "_write_fut"; let f ← rd q "add_done_callback"; let g ← rd o "_loop_writing"; let _ ← app f [g] []; return ()
def QwHook (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_write_fut" w s y fun q s => ReadP q "add_done_callback" w s y fun f s => ReadP o "_loop_writing" w s y fun g s => Called f [g] [] w s y fun _ s => y = (.ok (()), s)
theorem qwHook_iff {o w s y} : QwHook o w s y ↔ Gives (qwHook o) w s y := by
  unfold QwHook qwHook; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- d is given to the proactor (:401-408). -/
def qwSend (o d : V) : L V := do let l ← rd o "_loop"; let p ← rd l "_proactor"; let f ← rd p "send"; let q ← rd o "_sock"; let r ← app f [q,d] []; let _ ← sets o "_write_fut" r; let q ← rd o "_write_fut"; let b ← askB q "done" [] []; if b = true then do let _ ← qwHook o; return .none else do let n ← rd o "_pending_write"; let b ← lift (eqNum n 0); let b ← lift (truthM b); if b = true then do let k ← lift (lenZ d); let _ ← sets o "_pending_write" (.int k); let _ ← qwHook o; let _ ← me o "_maybe_pause_protocol" [] []; return .none else fail (assertX "")
def QwSend (o d : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_loop" w s y fun l s => ReadP l "_proactor" w s y fun p s => ReadP p "send" w s y fun f s => ReadP o "_sock" w s y fun q s => Called f [q,d] [] w s y fun r s => Put o "_write_fut" r w s y fun s => ReadP o "_write_fut" w s y fun q s => Behind (AskB q "done" [] [] w s) y fun b s => (b = true → Behind (QwHook o w s) y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → ReadP o "_pending_write" w s y fun n s => EqNum n 0 w s y fun b s => Truth b w s y fun b s => (b = true → LenZ d w s y fun k s => Put o "_pending_write" (.int k) w s y fun s => Behind (QwHook o w s) y fun _ s => MethK o "_maybe_pause_protocol" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.error (assertX ""), s)))
theorem qwSend_iff {o d w s y} : QwSend o d w s y ↔ Gives (qwSend o d) w s y := by
  unfold QwSend qwSend; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (behind_iff (fun _ => qwHook_iff) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => qwHook_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_raise))
/-- The waiter of sendfile() is told when nothing is under way (:409-410). -/
def qwIdle (o : V) : L V := do let q ← rd o "_empty_waiter"; if q = .none then return .none else do let q ← rd o "_write_fut"; if q = .none then do let q ← rd o "_empty_waiter"; let _ ← me q "set_result" [.none] []; return .none else return .none
def QwIdle (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_empty_waiter" w s y fun q s => (q = .none → y = (.ok (.none), s)) ∧ (¬q = .none → ReadP o "_write_fut" w s y fun q s => (q = .none → ReadP o "_empty_waiter" w s y fun q s => MethK q "set_result" [.none] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬q = .none → y = (.ok (.none), s)))
theorem qwIdle_iff {o w s y} : QwIdle o w s y ↔ Gives (qwIdle o) w s y := by
  unfold QwIdle qwIdle; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure))
/-- `if not data: ... else: ...` (:388-408); b is the truth of data. -/
def qwNext (o d : V) (b : Bool) : L V := do if b = true then qwSend o d else qwEmpty o
def QwNext (o d : V) (b : Bool) (w : World) (s : S) (y : R V) : Prop := (b = true → QwSend o d w s y) ∧ (¬b = true → QwEmpty o w s y)
theorem qwNext_iff {o d b w s y} : QwNext o d b w s y ↔ Gives (qwNext o d b) w s y := by
  unfold QwNext qwNext; exact gives_if (qwSend_iff) (qwEmpty_iff)
/-- The body of the try (:376-410) -/
def qwTurn (o f d : V) : L V := do let b ← qwGone o f; if b = true then return .none else do let q ← rd o "_write_fut"; if sameThing f q = true then do let _ ← sets o "_write_fut" .none; let _ ← sets o "_pending_write" (.int 0); let b ← lift (truthM f); let _ ← whenL b (do let _ ← me f "result" [] []; return ()); let d ← qwRest o d; let b ← lift (truthM d); let _ ← qwNext o d b; qwIdle o else fail (assertX "")
def QwTurn (o f d : V) (w : World) (s : S) (y : R V) : Prop := Behind (QwGone o f w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → ReadP o "_write_fut" w s y fun q s => (sameThing f q = true → Put o "_write_fut" .none w s y fun s => Put o "_pending_write" (.int 0) w s y fun s => Truth f w s y fun b s => Behind (WhenL b (fun s z' => MethK f "result" [] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (QwRest o d w s) y fun d s => Truth d w s y fun b s => Behind (QwNext o d b w s) y fun _ s => QwIdle o w s y) ∧ (¬(sameThing f q = true) → y = (.error (assertX ""), s)))
theorem qwTurn_iff {o f d w s y} : QwTurn o f d w s y ↔ Gives (qwTurn o f d) w s y := by
  unfold QwTurn qwTurn; exact behind_iff (fun _ => qwGone_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => qwRest_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => qwNext_iff) fun _ _ => qwIdle_iff) (gives_raise))
/-- _loop_writing(f=None, data=None) (:374-414) -/
def qwLoop (a : V × Option V × Option V) : L V := do let f := dflt a.2.1 .none; let d := dflt a.2.2 .none; match ← tryL (α := V) (qwTurn a.1 f d >>= fun r => return r) ["OSError"] with | .inl e => (do if e.is "ConnectionResetError" = true then do let _ ← me a.1 "_force_close" [excObj e] (handling e); return .none else do let _ ← me a.1 "_fatal_error" [excObj e,st "Fatal write error on pipe transport"] (handling e); return .none) | .inr _v => (return .none)
def QwLoop (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2.1 .none f → ∀ d, Arg a.2.2 .none d → Caught (fun z' : R V => Behind (QwTurn a.1 f d w s) z' fun r s => z' = (.ok (r), s)) ["OSError"] y (fun e s => (e.is "ConnectionResetError" = true → MethK a.1 "_force_close" [excObj e] (handling e) w s y fun _ s => y = (.ok (.none), s)) ∧ (¬(e.is "ConnectionResetError" = true) → MethK a.1 "_fatal_error" [excObj e,st "Fatal write error on pipe transport"] (handling e) w s y fun _ s => y = (.ok (.none), s))) (fun _v s => y = (.ok (.none), s))
theorem qwLoop_iff {a w s y} : QwLoop a w s y ↔ Gives (qwLoop a) w s y := by
  unfold QwLoop qwLoop; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (caught_iff (fun _ => behind_iff (fun _ => qwTurn_iff) fun _ _ => gives_pure) (fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (fun _ _ => gives_pure)))
/-- can_write_eof() (:416-417, :646-647), a constant -/
def qwTrue (_o : V) : L V := return .bool true
def QwTrue (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool true), s)
theorem qwTrue_iff {_o w s y} : QwTrue _o w s y ↔ Gives (qwTrue _o) w s y := by
  unfold QwTrue qwTrue; exact gives_pure
/-- write_eof() (:419-420) -/
def qwClose (o : V) : L V := do let _ ← me o "close" [] []; return .none
def QwClose (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "close" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem qwClose_iff {o w s y} : QwClose o w s y ↔ Gives (qwClose o) w s y := by
  unfold QwClose qwClose; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- abort() (:422-423, :482-483) -/
def qwAbort (o : V) : L V := do let _ ← me o "_force_close" [.none] []; return .none
def QwAbort (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_force_close" [.none] [] w s y fun _ s => y = (.ok (.none), s)
theorem qwAbort_iff {o w s y} : QwAbort o w s y ↔ Gives (qwAbort o) w s y := by
  unfold QwAbort qwAbort; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- _make_empty_waiter() (:425-431) -/
def qwMake (o : V) : L V := do let q ← rd o "_empty_waiter"; if q = .none then do let l ← rd o "_loop"; let f ← me l "create_future" [] []; let _ ← sets o "_empty_waiter" f; let q ← rd o "_write_fut"; let _ ← whenL (decide (q = .none)) (do let q ← rd o "_empty_waiter"; let _ ← me q "set_result" [.none] []; return ()); rd o "_empty_waiter" >>= fun q => return q else fail (wireX "Empty waiter is already set")
def QwMake (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_empty_waiter" w s y fun q s => (q = .none → ReadP o "_loop" w s y fun l s => MethK l "create_future" [] [] w s y fun f s => Put o "_empty_waiter" f w s y fun s => ReadP o "_write_fut" w s y fun q s => Behind (WhenL (decide (q = .none)) (fun s z' => ReadP o "_empty_waiter" w s z' fun q s => MethK q "set_result" [.none] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP o "_empty_waiter" w s y fun q s => y = (.ok (q), s)) ∧ (¬q = .none → y = (.error (wireX "Empty waiter is already set"), s))
theorem qwMake_iff {o w s y} : QwMake o w s y ↔ Gives (qwMake o) w s y := by
  unfold QwMake qwMake; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_raise)
/-- _reset_empty_waiter() (:433-434) -/
def qwReset (o : V) : L V := do let _ ← sets o "_empty_waiter" .none; return .none
def QwReset (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_empty_waiter" .none w s y fun s => y = (.ok (.none), s)
theorem qwReset_iff {o w s y} : QwReset o w s y ↔ Gives (qwReset o) w s y := by
  unfold QwReset qwReset; exact step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-! ### _ProactorWritePipeTransport -/
/-- __init__(*args, **kw) (:438-441); super().__init__() is that of _ProactorBasePipeTransport. -/
def qwInit (a : ProInitBy) : L V := do let _ ← qbInit a; let l ← rd a.self "_loop"; let p ← rd l "_proactor"; let f ← rd p "recv"; let q ← rd a.self "_sock"; let r ← app f [q,.int 16] []; let _ ← sets a.self "_read_fut" r; let q ← rd a.self "_read_fut"; let f ← rd q "add_done_callback"; let g ← rd a.self "_pipe_closed"; let _ ← app f [g] []; return .none
def QwInit (a : ProInitBy) (w : World) (s : S) (y : R V) : Prop := Behind (QbInit a w s) y fun _ s => ReadP a.self "_loop" w s y fun l s => ReadP l "_proactor" w s y fun p s => ReadP p "recv" w s y fun f s => ReadP a.self "_sock" w s y fun q s => Called f [q,.int 16] [] w s y fun r s => Put a.self "_read_fut" r w s y fun s => ReadP a.self "_read_fut" w s y fun q s => ReadP q "add_done_callback" w s y fun f s => ReadP a.self "_pipe_closed" w s y fun g s => Called f [g] [] w s y fun _ s => y = (.ok (.none), s)
theorem qwInit_iff {a w s y} : QwInit a w s y ↔ Gives (qwInit a) w s y := by
  unfold QwInit qwInit; exact behind_iff (fun _ => qbInit_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- `v == b''` is true for bytes and a bytearray that are empty; an object is asked. -/
def proNoBytes (v : V) : M V := if isObj v = true then call "==" [v, bytesV []] else return .bool (decide (rawIn v = some []))
def ProNoBytes {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "==" [v, bytesV []] s) y K) ∧ (¬isObj v = true → (rawIn v = some [] → K (.bool true) s) ∧ (rawIn v ≠ some [] → K (.bool false) s))
theorem proNoBytes_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ProNoBytes v w s y K ↔ y = Then (proNoBytes v w s) k := by
  unfold ProNoBytes proNoBytes; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  rw [pure_run, then_ok, ← h]
  by_cases e : rawIn v = some []
  · rw [decide_eq_true e]; exact ⟨fun g => g.1 e, fun g => ⟨fun _ => g, fun q => absurd e q⟩⟩
  · rw [decide_eq_false e]; exact ⟨fun g => g.2 e, fun g => ⟨fun q => absurd q e, fun _ => g⟩⟩
/-- The AssertionError with the two futures (:451) -/
def qwOther (f q : V) : L V := do let t ← lift (repA f); let u ← lift (repA q); fail (builtinX "AssertionError" [] (cs "(" ++ (t ++ (cs ", " ++ (u ++ cs ")")))))
def QwOther (f q : V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole f s fun t s => RepW w y .whole q s fun u s => y = (.error (builtinX "AssertionError" [] (cs "(" ++ (t ++ (cs ", " ++ (u ++ cs ")"))))), s)
theorem qwOther_iff {f q w s y} : QwOther f q w s y ↔ Gives (qwOther f q) w s y := by
  unfold QwOther qwOther; exact step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise
/-- The other side has closed the pipe, and this one is open (:451-456). -/
def qwEnded (o f : V) : L V := do let q ← rd o "_read_fut"; if sameThing f q = true then do let _ ← sets o "_read_fut" .none; let q ← rd o "_write_fut"; if q = .none then do let _ ← me o "close" [] []; return .none else do let _ ← me o "_force_close" [excObj brokenX] []; return .none else do let q ← rd o "_read_fut"; qwOther f q
def QwEnded (o f : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_read_fut" w s y fun q s => (sameThing f q = true → Put o "_read_fut" .none w s y fun s => ReadP o "_write_fut" w s y fun q s => (q = .none → MethK o "close" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬q = .none → MethK o "_force_close" [excObj brokenX] [] w s y fun _ s => y = (.ok (.none), s))) ∧ (¬(sameThing f q = true) → ReadP o "_read_fut" w s y fun q s => QwOther f q w s y)
theorem qwEnded_iff {o f w s y} : QwEnded o f w s y ↔ Gives (qwEnded o f) w s y := by
  unfold QwEnded qwEnded; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (step_iff (fun _ h => readP_iff h) fun _ _ => qwOther_iff)
/-- _pipe_closed(fut) (:443-456) -/
def qwClosed (a : V × V) : L V := do let c ← askB a.2 "cancelled" [] []; if c = true then return .none else do let r ← me a.2 "result" [] []; let b ← lift (proNoBytes r); let b ← lift (truthM b); if b = true then do let c ← flagL a.1 "_closing"; if c = true then do let q ← rd a.1 "_read_fut"; if q = .none then return .none else fail (assertX "") else qwEnded a.1 a.2 else fail (assertX "")
def QwClosed (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (AskB a.2 "cancelled" [] [] w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → MethK a.2 "result" [] [] w s y fun r s => ProNoBytes r w s y fun b s => Truth b w s y fun b s => (b = true → Behind (FlagL a.1 "_closing" w s) y fun c s => (c = true → ReadP a.1 "_read_fut" w s y fun q s => (q = .none → y = (.ok (.none), s)) ∧ (¬q = .none → y = (.error (assertX ""), s))) ∧ (¬c = true → QwEnded a.1 a.2 w s y)) ∧ (¬b = true → y = (.error (assertX ""), s)))
theorem qwClosed_iff {a w s y} : QwClosed a w s y ↔ Gives (qwClosed a) w s y := by
  unfold QwClosed qwClosed; exact behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => proNoBytes_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (gives_raise)) (qwEnded_iff)) (gives_raise))
/-! ### _ProactorDuplexPipeTransport and _ProactorSocketTransport -/
/-- can_write_eof() of a duplex pipe (:624-625), a constant -/
def qsFalse (_o : V) : L V := return .bool false
def QsFalse (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool false), s)
theorem qsFalse_iff {_o w s y} : QsFalse _o w s y ↔ Gives (qsFalse _o) w s y := by
  unfold QsFalse qsFalse; exact gives_pure
/-- write_eof() of a duplex pipe (:627-628), a body that only raises -/
def qsNever (_o : V) : L V := fail notImplX
def QsNever (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.error notImplX, s)
theorem qsNever_iff {_o w s y} : QsNever _o w s y ↔ Gives (qsNever _o) w s y := by
  unfold QsNever qsNever; exact gives_raise
/-- _ProactorSocketTransport.__init__(loop, sock, protocol, waiter=None, extra=None, server=None) (:638-641); super().__init__() is that of _ProactorReadPipeTransport. -/
def qsInit (a : ProInitBy) : L V := do let aw := dflt a.waiter .none; let x := dflt a.extra .none; let g := dflt a.server .none; let _ ← qrInit (⟨⟨a.self, a.loop, a.sock, a.protocol, some aw, some x, some g⟩, none⟩ : ProReadBy); let _ ← fn "base_events._set_nodelay" [a.sock] []; return .none
def QsInit (a : ProInitBy) (w : World) (s : S) (y : R V) : Prop := ∀ aw, Arg a.waiter .none aw → ∀ x, Arg a.extra .none x → ∀ g, Arg a.server .none g → Behind (QrInit (⟨⟨a.self, a.loop, a.sock, a.protocol, some aw, some x, some g⟩, none⟩ : ProReadBy) w s) y fun _ s => On (w.ask "base_events._set_nodelay" [a.sock] s []) y fun _ s => y = (.ok (.none), s)
theorem qsInit_iff {a w s y} : QsInit a w s y ↔ Gives (qsInit a) w s y := by
  unfold QsInit qsInit; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => qrInit_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)))
/-- _set_extra(sock) (:476-477, :643-644) -/
def qsExtra (a : V × V) : L V := do let _ ← qbExtra a; return .none
def QsExtra (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (QbExtra a w s) y fun _ s => y = (.ok (.none), s)
theorem qsExtra_iff {a w s y} : QsExtra a w s y ↔ Gives (qsExtra a) w s y := by
  unfold QsExtra qsExtra; exact behind_iff (fun _ => qbExtra_iff) fun _ _ => gives_pure
/-- `self._closing or self._eof_written` -/
def qsShuts (o : V) : L Bool := do let c ← flagL o "_closing"; if c = true then return true else flagL o "_eof_written" >>= fun e => return e
def QsShuts (o : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_closing" w s) y fun c s => (c = true → y = (.ok (true), s)) ∧ (¬c = true → Behind (FlagL o "_eof_written" w s) y fun e s => y = (.ok (e), s))
theorem qsShuts_iff {o w s y} : QsShuts o w s y ↔ Gives (qsShuts o) w s y := by
  unfold QsShuts qsShuts; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure)
/-- write_eof() of a socket (:649-654) -/
def qsEof (o : V) : L V := do let b ← qsShuts o; if b = true then return .none else do let _ ← sets o "_eof_written" (.bool true); let q ← rd o "_write_fut"; if q = .none then swShut o else return .none
def QsEof (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (QsShuts o w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → Put o "_eof_written" (.bool true) w s y fun s => ReadP o "_write_fut" w s y fun q s => (q = .none → SwShut o w s y) ∧ (¬q = .none → y = (.ok (.none), s)))
theorem qsEof_iff {o w s y} : QsEof o w s y ↔ Gives (qsEof o) w s y := by
  unfold QsEof qsEof; exact behind_iff (fun _ => qsShuts_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (swShut_iff) (gives_pure))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

