import PyLean.TextLibs.Cn.Sock

/-! Lib/multiprocessing/connection.py, CPython 3.15.2: PipeConnection (:278-385), which is there where _winapi is, with its laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def assertX : X := builtinX "AssertionError" [] []
/-- a is self and _CloseHandle. -/
def pipeClose (a : V × Option V) : L V := do
  let v ← rd a.1 "_send_ov"
  if v = .none then do let h ← rd a.1 "_handle"; let _ ← useOr "_winapi.CloseHandle" a.2 [h]; return .none
  else do let _ ← me v "cancel"; let h ← rd a.1 "_handle"; let _ ← useOr "_winapi.CloseHandle" a.2 [h]; return .none
def PipeCloseAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop :=
  let Shut : S → Prop := fun s => ReadP a.1 "_handle" w s y fun h s => Behind (UseOr "_winapi.CloseHandle" a.2 [h] w s) y fun _ s => y = (.ok .none, s)
  ReadP a.1 "_send_ov" w s y fun v s => (v = .none → Shut s) ∧ (¬v = .none → MethK v "cancel" [] [] w s y fun _ s => Shut s)
theorem pipeClose_iff {a w s y} : PipeCloseAt a w s y ↔ Gives (pipeClose a) w s y := by
  unfold PipeCloseAt pipeClose; dsimp only; repeat' first | exact behind_iff (fun _ => useOr_iff) fun _ _ => gives_pure | cp1
/-- The wait for an overlapped operation v that began with the error e: the event is waited for when e says that it is under way. -/
def pendWait (v e : V) : L V := do
  let p ← rd winV "ERROR_IO_PENDING"
  if (← is (← lift (eqM e p))) = true then do
    let f ← rd winV "WaitForMultipleObjects"; let x ← rd v "event"; let l ← lift (newOf [x]); let r ← app f [l, .bool false, .int 4294967295]
    if (← is (← lift (eqM r (.int 0)))) = true then return .none else fail assertX
  else return .none
def PendWait (v e : V) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "_winapi")) "ERROR_IO_PENDING" w s y fun p s => Compared e p w s y fun b s => Truth b w s y fun b s =>
  (b = true → ReadP (.meth (cs "_winapi")) "WaitForMultipleObjects" w s y fun f s => ReadP v "event" w s y fun x s => NewOf [x] s y fun l s => Called f [l, .bool false, .int 4294967295] [] w s y fun r s =>
    Compared r (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] []), s))) ∧ (¬b = true → y = (.ok .none, s))
theorem pendWait_iff {v e w s y} : PendWait v e w s y ↔ Gives (pendWait v e) w s y := by unfold PendWait pendWait; ck
/-- The part behind finally in _send_bytes(); h says which exception is on its way. The answer has the number of bytes and the error. -/
def sendEnd (o v : V) (h : Names) : L (List V) := do let _ ← sets o "_send_ov" .none; let l ← lift (unpackZ 2 (← me v "GetOverlappedResult" [.bool true] h)); return l
def SendEnd (o v : V) (h : Names) (w : World) (s : S) (y : R (List V)) : Prop := Put o "_send_ov" .none w s y fun s => MethK v "GetOverlappedResult" [.bool true] h w s y fun r s => UnpackZ 2 r w s y fun l s => y = (.ok l, s)
theorem sendEnd_iff {o v h w s y} : SendEnd o v h w s y ↔ Gives (sendEnd o v h) w s y := by unfold SendEnd sendEnd; ck; exact last_iff (unpackZ_iff fun _ _ => Iff.rfl)
/-- What is asked of the result l -/
def sentAll (b : V) (l : List V) : L V := do
  let a ← rd winV "ERROR_OPERATION_ABORTED"
  if (← is (← lift (eqM (other l) a))) = true then fail (builtinX "BrokenPipeError" ["ConnectionError", "OSError"] (cs "[Errno 32] handle is closed")) else do
    if (← is (← lift (eqM (other l) (.int 0)))) = true then do let n ← lift (lenZ b); if (← is (← lift (eqM (one l) (.int n)))) = true then return .none else fail assertX else fail assertX
def SentAll (b : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "_winapi")) "ERROR_OPERATION_ABORTED" w s y fun a s => Compared (other l) a w s y fun e s => Truth e w s y fun e s =>
  (e = true → y = (.error (builtinX "BrokenPipeError" ["ConnectionError", "OSError"] (cs "[Errno 32] handle is closed")), s)) ∧ (¬e = true → Compared (other l) (.int 0) w s y fun e s => Truth e w s y fun e s =>
    (e = true → LenZ b w s y fun n s => Compared (one l) (.int n) w s y fun e s => Truth e w s y fun e s => (e = true → y = (.ok .none, s)) ∧ (¬e = true → y = (.error (builtinX "AssertionError" [] []), s))) ∧
    (¬e = true → y = (.error (builtinX "AssertionError" [] []), s)))
theorem sentAll_iff {b l w s y} : SentAll b l w s y ↔ Gives (sentAll b l) w s y := by unfold SentAll sentAll; ck
/-- a is self and buf. -/
def pipeSend (a : V × V) : L V := do
  if (← rd a.1 "_send_ov") = .none then do
    let f ← rd winV "WriteFile"; let h ← rd a.1 "_handle"; let l ← lift (unpackZ 2 (← app f [h, a.2] [(cs "overlapped", .bool true)])); let _ ← sets a.1 "_send_ov" (one l)
    match ← tryL (pendWait (one l) (other l)) ["BaseException"] with
    | .inl e => match ← tryL (do let v ← me (one l) "cancel" [] (handling e); return v) ["BaseException"] with
      | .inl x => do let _ ← sendEnd a.1 (one l) (handling x); fail x
      | .inr _ => do let _ ← sendEnd a.1 (one l) (handling e); fail e
    | .inr _ => do let r ← sendEnd a.1 (one l) []; sentAll a.2 r
  else fail (builtinX "ValueError" [] (cs "concurrent send_bytes() calls are not supported"))
def PipeSendAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_send_ov" w s y fun v s =>
  (v = .none → ReadP (.meth (cs "_winapi")) "WriteFile" w s y fun f s => ReadP a.1 "_handle" w s y fun h s => Called f [h, a.2] [(cs "overlapped", .bool true)] w s y fun r s => UnpackZ 2 r w s y fun l s => Put a.1 "_send_ov" (one l) w s y fun s =>
    Caught (PendWait (one l) (other l) w s) ["BaseException"] y (fun e s => Caught (fun r : R V => MethK (one l) "cancel" [] (handling e) w s r fun v s => r = (.ok v, s)) ["BaseException"] y
        (fun x s => Behind (SendEnd a.1 (one l) (handling x) w s) y fun _ s => y = (.error x, s)) fun _ s => Behind (SendEnd a.1 (one l) (handling e) w s) y fun _ s => y = (.error e, s))
      fun _ s => Behind (SendEnd a.1 (one l) [] w s) y fun r s => SentAll a.2 r w s y) ∧
  (¬v = .none → y = (.error (builtinX "ValueError" [] (cs "concurrent send_bytes() calls are not supported")), s))
theorem pipeSend_iff {a w s y} : PipeSendAt a w s y ↔ Gives (pipeSend a) w s y := by
  unfold PipeSendAt pipeSend; ck <;> first | exact pendWait_iff | exact behind_iff (fun _ => sendEnd_iff) fun _ _ => gives_raise | exact behind_iff (fun _ => sendEnd_iff) fun _ _ => sentAll_iff
/-- The part behind finally in _recv_bytes(), with the read v and maxsize m: the message, or none when nothing was read -/
def readEnd (o v m : V) (h : Names) : L (Option V) := do
  let l ← lift (unpackZ 2 (← me v "GetOverlappedResult" [.bool true] h))
  if (← is (← lift (eqM (other l) (.int 0)))) = true then do let f ← fn "io.BytesIO" [] h; let p ← rd f "write"; let b ← me v "getbuffer" [] h; let _ ← app p [b] h; return some f
  else do
    let c ← rd winV "ERROR_MORE_DATA"
    if (← is (← lift (eqM (other l) c))) = true then do let r ← me o "_get_more_data" [v, m] h; return some r else return none
def ReadEnd (o v m : V) (h : Names) (w : World) (s : S) (y : R (Option V)) : Prop := MethK v "GetOverlappedResult" [.bool true] h w s y fun r s => UnpackZ 2 r w s y fun l s => Compared (other l) (.int 0) w s y fun e s => Truth e w s y fun e s =>
  (e = true → On (w.ask "io.BytesIO" [] s h) y fun f s => ReadP f "write" w s y fun p s => MethK v "getbuffer" [] h w s y fun b s => Called p [b] h w s y fun _ s => y = (.ok (some f), s)) ∧
  (¬e = true → ReadP (.meth (cs "_winapi")) "ERROR_MORE_DATA" w s y fun c s => Compared (other l) c w s y fun e s => Truth e w s y fun e s => (e = true → MethK o "_get_more_data" [v, m] h w s y fun r s => y = (.ok (some r), s)) ∧ (¬e = true → y = (.ok none, s)))
theorem readEnd_iff {o v m h w s y} : ReadEnd o v m h w s y ↔ Gives (readEnd o v m h) w s y := by unfold ReadEnd readEnd; ck
/-- A message that was read goes before the exception e. -/
def orRaise (e : X) (r : Option V) : L (Option V) := if r = none then fail e else return r
/-- What the try statement does, with z the number of bytes asked for -/
def readOnce (o z m : V) : L (Option V) := do
  let f ← rd winV "ReadFile"; let h ← rd o "_handle"; let l ← lift (unpackZ 2 (← app f [h, z] [(cs "overlapped", .bool true)]))
  match ← tryL (pendWait (one l) (other l)) ["BaseException"] with
  | .inl e => match ← tryL (do let v ← me (one l) "cancel" [] (handling e); return v) ["BaseException"] with
    | .inl x => do let r ← readEnd o (one l) m (handling x); orRaise x r
    | .inr _ => do let r ← readEnd o (one l) m (handling e); orRaise e r
  | .inr _ => readEnd o (one l) m []
def OrRaise (e : X) (r : Option V) (s : S) (y : R (Option V)) : Prop := (r = none → y = (.error e, s)) ∧ (¬r = none → y = (.ok r, s))
theorem orRaise_iff {e r} {w : World} {s y} : OrRaise e r s y ↔ Gives (orRaise e r) w s y := gives_if gives_raise gives_pure
def ReadOnce (o z m : V) (w : World) (s : S) (y : R (Option V)) : Prop := ReadP (.meth (cs "_winapi")) "ReadFile" w s y fun f s => ReadP o "_handle" w s y fun h s => Called f [h, z] [(cs "overlapped", .bool true)] w s y fun r s => UnpackZ 2 r w s y fun l s =>
  Caught (PendWait (one l) (other l) w s) ["BaseException"] y (fun e s => Caught (fun r : R V => MethK (one l) "cancel" [] (handling e) w s r fun v s => r = (.ok v, s)) ["BaseException"] y
      (fun x s => Behind (ReadEnd o (one l) m (handling x) w s) y fun r s => OrRaise x r s y) fun _ s => Behind (ReadEnd o (one l) m (handling e) w s) y fun r s => OrRaise e r s y)
    fun _ s => ReadEnd o (one l) m [] w s y
theorem readOnce_iff {o z m w s y} : ReadOnce o z m w s y ↔ Gives (readOnce o z m) w s y := by
  unfold ReadOnce readOnce; ck <;> first | exact pendWait_iff | exact behind_iff (fun _ => readEnd_iff) fun _ _ => orRaise_iff | exact readEnd_iff
def pipeRead (o z m : V) : L V := do
  match ← tryL (readOnce o z m) ["OSError"] with
  | .inl e => do let c ← fn "exc.winerror" [excObj e]; let p ← rd winV "ERROR_BROKEN_PIPE"; if (← is (← lift (eqM c p))) = true then fail (builtinX "EOFError" [] []) else fail e
  | .inr r => match r with | some v => return v | none => fail (builtinX "RuntimeError" [] (cs "shouldn't get here; expected KeyboardInterrupt"))
def PipeRead (o z m : V) (w : World) (s : S) (y : R V) : Prop := Caught (ReadOnce o z m w s) ["OSError"] y
  (fun e s => On (w.ask "exc.winerror" [excObj e] s) y fun c s => ReadP (.meth (cs "_winapi")) "ERROR_BROKEN_PIPE" w s y fun p s => Compared c p w s y fun b s => Truth b w s y fun b s => (b = true → y = (.error (builtinX "EOFError" [] []), s)) ∧ (¬b = true → y = (.error e, s)))
  fun r s => (∀ v, r = some v → y = (.ok v, s)) ∧ (r = none → y = (.error (builtinX "RuntimeError" [] (cs "shouldn't get here; expected KeyboardInterrupt")), s))
theorem pipeRead_iff {o z m w s y} : PipeRead o z m w s y ↔ Gives (pipeRead o z m) w s y := by
  unfold PipeRead pipeRead; refine caught_iff (fun _ => readOnce_iff) (fun _ _ => by ck) fun r s => ?_
  rw [opt_two]; cases r with | some v => exact gives_pure | none => exact gives_raise
/-- a is self and maxsize. -/
def pipeRecv (a : V × Option V) : L V := do
  if (← is (← rd a.1 "_got_empty_message")) = true then do let _ ← sets a.1 "_got_empty_message" (.bool false); let f ← fn "io.BytesIO"; return f
  else if dflt a.2 .none = .none then pipeRead a.1 (.int 128) (dflt a.2 .none) else do if (← lift (below 128 (dflt a.2 .none))) = true then pipeRead a.1 (.int 128) (dflt a.2 .none) else pipeRead a.1 (dflt a.2 .none) (dflt a.2 .none)
def PipeRecvAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.2 .none m → ReadP a.1 "_got_empty_message" w s y fun g s => Truth g w s y fun b s =>
  (b = true → Put a.1 "_got_empty_message" (.bool false) w s y fun s => On (w.ask "io.BytesIO" [] s) y fun f s => y = (.ok f, s)) ∧
  (¬b = true → (m = .none → PipeRead a.1 (.int 128) m w s y) ∧ (¬m = .none → Below 128 m w s y fun b s => (b = true → PipeRead a.1 (.int 128) m w s y) ∧ (¬b = true → PipeRead a.1 m m w s y)))
theorem pipeRecv_iff {a w s y} : PipeRecvAt a w s y ↔ Gives (pipeRecv a) w s y := by unfold PipeRecvAt pipeRecv; rw [one_iff fun _ => arg_iff]; ck <;> exact pipeRead_iff
/-- a is self and timeout. -/
def pipePoll (a : V × V) : L V := do
  if (← is (← rd a.1 "_got_empty_message")) = true then return .bool true else do
    let f ← rd winV "PeekNamedPipe"; let h ← rd a.1 "_handle"; let n ← lift (itemAt (← app f [h]) 0)
    if (← is (← lift (Ut.neM n (.int 0)))) = true then return .bool true else do
      let l ← lift (newOf [a.1]); let r ← fn "wait" [l, a.2]; if (← is r) = true then return .bool true else return .bool false
def PipePollAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_got_empty_message" w s y fun g s => Truth g w s y fun b s => (b = true → y = (.ok (.bool true), s)) ∧
  (¬b = true → ReadP (.meth (cs "_winapi")) "PeekNamedPipe" w s y fun f s => ReadP a.1 "_handle" w s y fun h s => Called f [h] [] w s y fun r s => ItemAt r 0 w s y fun n s => NotSame n (.int 0) w s y fun e s => Truth e w s y fun e s => (e = true → y = (.ok (.bool true), s)) ∧
    (¬e = true → NewOf [a.1] s y fun l s => On (w.ask "wait" [l, a.2] s) y fun r s => Truth r w s y fun b s => (b = true → y = (.ok (.bool true), s)) ∧ (¬b = true → y = (.ok (.bool false), s))))
theorem pipePoll_iff {a w s y} : PipePollAt a w s y ↔ Gives (pipePoll a) w s y := by unfold PipePollAt pipePoll; ck
/-- The rest of the message, whose length is n, is read and written behind what f has. -/
def moreRest (o f n : V) : L V := do
  let p ← rd winV "ReadFile"; let h ← rd o "_handle"; let l ← lift (unpackZ 2 (← app p [h, n] [(cs "overlapped", .bool true)])); let r ← lift (unpackZ 2 (← me (one l) "GetOverlappedResult" [.bool true]))
  if (← is (← lift (eqM (other r) (.int 0)))) = true then do
    if (← is (← lift (eqM (one r) n))) = true then do let p ← rd f "write"; let b ← me (one l) "getbuffer"; let _ ← app p [b]; return f else fail assertX
  else fail assertX
def MoreRest (o f n : V) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "_winapi")) "ReadFile" w s y fun p s => ReadP o "_handle" w s y fun h s => Called p [h, n] [(cs "overlapped", .bool true)] w s y fun r s => UnpackZ 2 r w s y fun l s =>
  MethK (one l) "GetOverlappedResult" [.bool true] [] w s y fun r s => UnpackZ 2 r w s y fun r s => Compared (other r) (.int 0) w s y fun e s => Truth e w s y fun e s =>
    (e = true → Compared (one r) n w s y fun e s => Truth e w s y fun e s => (e = true → ReadP f "write" w s y fun p s => MethK (one l) "getbuffer" [] [] w s y fun b s => Called p [b] [] w s y fun _ s => y = (.ok f, s)) ∧
      (¬e = true → y = (.error (builtinX "AssertionError" [] []), s))) ∧ (¬e = true → y = (.error (builtinX "AssertionError" [] []), s))
theorem moreRest_iff {o f n w s y} : MoreRest o f n w s y ↔ Gives (moreRest o f n) w s y := by unfold MoreRest moreRest; ck
/-- a is self, ov and maxsize. -/
def moreData (a : V × V × V) : L V := do
  let b ← me a.2.1 "getbuffer"; let f ← fn "io.BytesIO"; let _ ← me f "write" [b]; let p ← rd winV "PeekNamedPipe"; let h ← rd a.1 "_handle"; let n ← lift (itemAt (← app p [h]) 1)
  if (← lift (moreI n 0)) = true then do
    if a.2.2 = .none then moreRest a.1 f n else do
      let k ← lift (lenZ b); let t ← lift (plusM "+" (.int k) n)
      if (← is (← lift (gtM t a.2.2))) = true then do let _ ← me a.1 "_bad_message_length"; moreRest a.1 f n else moreRest a.1 f n
  else fail assertX
def MoreDataAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.2.1 "getbuffer" [] [] w s y fun b s => On (w.ask "io.BytesIO" [] s) y fun f s => MethK f "write" [b] [] w s y fun _ s => ReadP (.meth (cs "_winapi")) "PeekNamedPipe" w s y fun p s =>
  ReadP a.1 "_handle" w s y fun h s => Called p [h] [] w s y fun r s => ItemAt r 1 w s y fun n s => MoreI n 0 w s y fun e s => (e = true → (a.2.2 = .none → MoreRest a.1 f n w s y) ∧
      (¬a.2.2 = .none → LenZ b w s y fun k s => PlusAt "+" (.int k) n w s y fun t s => GtAt t a.2.2 w s y fun e s => Truth e w s y fun e s => (e = true → MethK a.1 "_bad_message_length" [] [] w s y fun _ s => MoreRest a.1 f n w s y) ∧ (¬e = true → MoreRest a.1 f n w s y))) ∧
    (¬e = true → y = (.error (builtinX "AssertionError" [] []), s))
theorem moreData_iff {a w s y} : MoreDataAt a w s y ↔ Gives (moreData a) w s y := by unfold MoreDataAt moreData; ck <;> exact moreRest_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn
