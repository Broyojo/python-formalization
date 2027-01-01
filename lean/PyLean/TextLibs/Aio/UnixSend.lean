import PyLean.TextLibs.Aio.UnixConn

/-! Lib/asyncio/unix_events.py, CPython 3.15.2: a file is sent with os.sendfile() (:355-461), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def noFileX : X := noSend (cs "not a regular file")
structure FileBy where
  self : V
  sock : V
  file : V
  offset : V
  count : V
/-- file.fileno(), or a SendfileNotAvailableError (:361-364) -/
def ufNumber (f : V) : L V := do match ← tryL (α := V) (me f "fileno" [] [] >>= fun n => return n) ["AttributeError", "UnsupportedOperation"] with | .inl _e => (fail noFileX) | .inr n => (return n)
def UfNumber (f : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK f "fileno" [] [] w s z' fun n s => z' = (.ok (n), s)) ["AttributeError", "UnsupportedOperation"] y (fun _e s => y = (.error noFileX, s)) (fun n s => y = (.ok (n), s))
theorem ufNumber_iff {f w s y} : UfNumber f w s y ↔ Gives (ufNumber f) w s y := by
  unfold UfNumber ufNumber; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- os.fstat(fileno).st_size, or a SendfileNotAvailableError (:365-368) -/
def ufSize (n : V) : L V := do match ← tryL (α := V) (do let i ← fn "os.fstat" [n] []; rd i "st_size" >>= fun z => return z) ["OSError"] with | .inl _e => (fail noFileX) | .inr z => (return z)
def UfSize (n : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "os.fstat" [n] s []) z' fun i s => ReadP i "st_size" w s z' fun z s => z' = (.ok (z), s)) ["OSError"] y (fun _e s => y = (.error noFileX, s)) (fun z s => y = (.ok (z), s))
theorem ufSize_iff {n w s y} : UfSize n w s y ↔ Gives (ufSize n) w s y := by
  unfold UfSize ufSize; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- Is there an os.sendfile() (:356-360)? -/
def ufHave (_u : Unit) : L Unit := do match ← tryL (α := V) (rd (cls "os") "sendfile" >>= fun f => return f) ["AttributeError"] with | .inl _e => (fail (noSend (cs "os.sendfile() is not available"))) | .inr _v => (return ())
def UfHave (_u : Unit) (w : World) (s : S) (y : R Unit) : Prop := Caught (fun z' : R V => ReadP (cls "os") "sendfile" w s z' fun f s => z' = (.ok (f), s)) ["AttributeError"] y (fun _e s => y = (.error (noSend (cs "os.sendfile() is not available")), s)) (fun _v s => y = (.ok (()), s))
theorem ufHave_iff {_u w s y} : UfHave _u w s y ↔ Gives (ufHave _u) w s y := by
  unfold UfHave ufHave; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- `count if count else fsize` -/
def ufBlock (c z : V) : L V := do let b ← lift (truthM c); if b = true then return c else return z
def UfBlock (c z : V) (w : World) (s : S) (y : R V) : Prop := Truth c w s y fun b s => (b = true → y = (.ok (c), s)) ∧ (¬b = true → y = (.ok (z), s))
theorem ufBlock_iff {c z w s y} : UfBlock c z w s y ↔ Gives (ufBlock c z) w s y := by
  unfold UfBlock ufBlock; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)
/-- _sock_sendfile_native(sock, file, offset, count) (:355-376) -/
def ufSend (a : FileBy) : L V := do let _ ← ufHave (); let n ← ufNumber a.file; let z ← ufSize n; let k ← ufBlock a.count z; let b ← lift (truthM k); if b = true then do let f ← me a.self "create_future" [] []; let _ ← me a.self "_sock_sendfile_native_impl" [f,.none,a.sock,n,a.offset,a.count,k,.int 0] []; awaitL f >>= fun v => return v else return .int 0
def UfSend (a : FileBy) (w : World) (s : S) (y : R V) : Prop := Behind (UfHave () w s) y fun _ s => Behind (UfNumber a.file w s) y fun n s => Behind (UfSize n w s) y fun z s => Behind (UfBlock a.count z w s) y fun k s => Truth k w s y fun b s => (b = true → MethK a.self "create_future" [] [] w s y fun f s => MethK a.self "_sock_sendfile_native_impl" [f,.none,a.sock,n,a.offset,a.count,k,.int 0] [] w s y fun _ s => Awaited f w s y fun v s => y = (.ok (v), s)) ∧ (¬b = true → y = (.ok (.int 0), s))
theorem ufSend_iff {a w s y} : UfSend a w s y ↔ Gives (ufSend a) w s y := by
  unfold UfSend ufSend; exact behind_iff (fun _ => ufHave_iff) fun _ _ => behind_iff (fun _ => ufNumber_iff) fun _ _ => behind_iff (fun _ => ufSize_iff) fun _ _ => behind_iff (fun _ => ufBlock_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure) (gives_pure)
/-- The arguments of _sock_sendfile_native_impl(): `old` is registered_fd, `file` is fileno and `sent` is total_sent. -/
structure SendfileBy where
  self : V
  fut : V
  old : V
  sock : V
  file : V
  offset : V
  count : V
  block : V
  sent : V
/-- _sock_sendfile_update_filepos(fileno, offset) (:451-453); SEEK_SET is 0. -/
def ufPlace (a : V × V × V) : L V := do let _ ← fn "os.lseek" [a.2.1,a.2.2,.int 0] []; return .none
def UfPlace (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.lseek" [a.2.1,a.2.2,.int 0] s []) y fun _ s => y = (.ok (.none), s)
theorem ufPlace_iff {a w s y} : UfPlace a w s y ↔ Gives (ufPlace a) w s y := by
  unfold UfPlace ufPlace; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- The file stands at the offset, and the future gets its result (m is set_result) or an exception (set_exception). -/
def ufEnd (a : SendfileBy) (m : String) (v : V) (k : Names) : L V := do let _ ← me a.self "_sock_sendfile_update_filepos" [a.file,a.offset] k; let _ ← me a.fut m [v] k; return .none
def UfEnd (a : SendfileBy) (m : String) (v : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := MethK a.self "_sock_sendfile_update_filepos" [a.file,a.offset] k w s y fun _ s => MethK a.fut m [v] k w s y fun _ s => y = (.ok (.none), s)
theorem ufEnd_iff {a m v k w s y} : UfEnd a m v k w s y ↔ Gives (ufEnd a m v k) w s y := by
  unfold UfEnd ufEnd; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- The rest is sent when the socket fd can be written (:403-407, :445-449). -/
def ufLater (a : SendfileBy) (fd : V) (k : Names) : L V := do let _ ← whenL (decide (a.old = .none)) (do let _ ← me a.self "_sock_add_cancellation_callback" [a.fut,a.sock] k; return ()); let w' ← rd a.self "add_writer"; let f ← rd a.self "_sock_sendfile_native_impl"; let _ ← app w' [fd,f,a.fut,fd,a.sock,a.file,a.offset,a.count,a.block,a.sent] k; return .none
def UfLater (a : SendfileBy) (fd : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := Behind (WhenL (decide (a.old = .none)) (fun s z' => MethK a.self "_sock_add_cancellation_callback" [a.fut,a.sock] k w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP a.self "add_writer" w s y fun w' s => ReadP a.self "_sock_sendfile_native_impl" w s y fun f s => Called w' [fd,f,a.fut,fd,a.sock,a.file,a.offset,a.count,a.block,a.sent] k w s y fun _ s => y = (.ok (.none), s)
theorem ufLater_iff {a fd k w s y} : UfLater a fd k w s y ↔ Gives (ufLater a fd k) w s y := by
  unfold UfLater ufLater; exact behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- ConnectionError("socket is not connected", errno.ENOTCONN): the first argument is its errno and the second, 107 on Linux, its strerror. -/
def lostX : X := builtinX "ConnectionError" ["OSError"] (cs "[Errno socket is not connected] 107")
/-- The OSError e, or a ConnectionError in its place when the connection was lost after the first call (:409-419), whose __cause__ is then e -/
def ufLost (a : SendfileBy) (e : X) : L X := do if a.old = .none then return e else do let i ← fn "errno" [excObj e] (handling e); if numOf i = some 107 ∧ e.mro.head? ≠ some (cs "ConnectionError") then do let _ ← sets (excObj lostX) "__cause__" (excObj e); return lostX else return e
def UfLost (a : SendfileBy) (e : X) (w : World) (s : S) (y : R X) : Prop := (a.old = .none → y = (.ok (e), s)) ∧ (¬a.old = .none → On (w.ask "errno" [excObj e] s (handling e)) y fun i s => (numOf i = some 107 ∧ e.mro.head? ≠ some (cs "ConnectionError") → Put (excObj lostX) "__cause__" (excObj e) w s y fun s => y = (.ok (lostX), s)) ∧ (¬(numOf i = some 107 ∧ e.mro.head? ≠ some (cs "ConnectionError")) → y = (.ok (e), s)))
theorem ufLost_iff {a e w s y} : UfLost a e w s y ↔ Gives (ufLost a e) w s y := by
  unfold UfLost ufLost; exact gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure))
/-- os.sendfile() raised e, an OSError (:408-431). -/
def ufFailed (a : SendfileBy) (e : X) : L V := do let x ← ufLost a e; let b ← lift (eqNum a.sent 0); let b ← lift (truthM b); if b = true then ufEnd a "set_exception" (excObj (noSend (cs "os.sendfile call failed"))) (handling e) else ufEnd a "set_exception" (excObj x) (handling e)
def UfFailed (a : SendfileBy) (e : X) (w : World) (s : S) (y : R V) : Prop := Behind (UfLost a e w s) y fun x s => EqNum a.sent 0 w s y fun b s => Truth b w s y fun b s => (b = true → UfEnd a "set_exception" (excObj (noSend (cs "os.sendfile call failed"))) (handling e) w s y) ∧ (¬b = true → UfEnd a "set_exception" (excObj x) (handling e) w s y)
theorem ufFailed_iff {a e w s y} : UfFailed a e w s y ↔ Gives (ufFailed a e) w s y := by
  unfold UfFailed ufFailed; exact behind_iff (fun _ => ufLost_iff) fun _ _ => step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (ufEnd_iff) (ufEnd_iff)
/-- os.sendfile() sent n bytes (:437-449). -/
def ufWent (a : SendfileBy) (fd n : V) : L V := do let b ← lift (eqNum n 0); let b ← lift (truthM b); if b = true then ufEnd a "set_result" a.sent [] else do let o ← lift (plusM "+=" a.offset n); let t ← lift (plusM "+=" a.sent n); ufLater { a with offset := o, sent := t } fd []
def UfWent (a : SendfileBy) (fd n : V) (w : World) (s : S) (y : R V) : Prop := EqNum n 0 w s y fun b s => Truth b w s y fun b s => (b = true → UfEnd a "set_result" a.sent [] w s y) ∧ (¬b = true → PlusAt "+=" a.offset n w s y fun o s => PlusAt "+=" a.sent n w s y fun t s => UfLater { a with offset := o, sent := t } fd [] w s y)
theorem ufWent_iff {a fd n w s y} : UfWent a fd n w s y ↔ Gives (ufWent a fd n) w s y := by
  unfold UfWent ufWent; exact step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (ufEnd_iff) (step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => ufLater_iff)
/-- One os.sendfile() (:400-449) -/
def ufTry (a : SendfileBy) (fd : V) : L V := do match ← tryL (α := V) (fn "os.sendfile" [fd,a.file,a.offset,a.block] [] >>= fun n => return n) ["BaseException"] with | .inl e => (do if blocksX e = true then ufLater a fd (handling e) else do if e.is "OSError" = true then ufFailed a e else do if exitsX e = true then fail e else ufEnd a "set_exception" (excObj e) (handling e)) | .inr n => (ufWent a fd n)
def UfTry (a : SendfileBy) (fd : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "os.sendfile" [fd,a.file,a.offset,a.block] s []) z' fun n s => z' = (.ok (n), s)) ["BaseException"] y (fun e s => (blocksX e = true → UfLater a fd (handling e) w s y) ∧ (¬(blocksX e = true) → (e.is "OSError" = true → UfFailed a e w s y) ∧ (¬(e.is "OSError" = true) → (exitsX e = true → y = (.error e, s)) ∧ (¬(exitsX e = true) → UfEnd a "set_exception" (excObj e) (handling e) w s y)))) (fun n s => UfWent a fd n w s y)
theorem ufTry_iff {a fd w s y} : UfTry a fd w s y ↔ Gives (ufTry a fd) w s y := by
  unfold UfTry ufTry; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_if (ufLater_iff) (gives_if (ufFailed_iff) (gives_if (gives_raise) (ufEnd_iff)))) (fun _ _ => ufWent_iff)
/-- `sys.maxsize//2 + 1`, where sys.maxsize is 2**63 - 1 -/
def blockMax : Int := 4611686018427387904
/-- min(blocksize, sys.maxsize//2 + 1) (:398) -/
def ufCut (k : V) : L V := do let b ← lift (ltZ (.int blockMax) k); let b ← lift (truthM b); if b = true then return .int blockMax else return k
def UfCut (k : V) (w : World) (s : S) (y : R V) : Prop := LtZ (.int blockMax) k w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (.int blockMax), s)) ∧ (¬b = true → y = (.ok (k), s))
theorem ufCut_iff {k w s y} : UfCut k w s y ↔ Gives (ufCut k) w s y := by
  unfold UfCut ufCut; exact step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)
/-- _sock_sendfile_native_impl(fut, registered_fd, sock, fileno, offset, count, blocksize, total_sent) (:378-449) -/
def ufStep (a : SendfileBy) : L V := do let fd ← me a.sock "fileno" [] []; let _ ← whenL (decide (a.old ≠ .none)) (do let _ ← me a.self "remove_writer" [a.old] []; return ()); let c ← askB a.fut "cancelled" [] []; if c = true then do let _ ← me a.self "_sock_sendfile_update_filepos" [a.file,a.offset] []; return .none else do let b ← lift (truthM a.count); if b = true then do let k ← lift (subM a.count a.sent); let l ← lift (loM k (.int 0)); let l ← lift (truthM l); if l = true then ufEnd a "set_result" a.sent [] else do let k ← ufCut k; ufTry { a with block := k } fd else do let k ← ufCut a.block; ufTry { a with block := k } fd
def UfStep (a : SendfileBy) (w : World) (s : S) (y : R V) : Prop := MethK a.sock "fileno" [] [] w s y fun fd s => Behind (WhenL (decide (a.old ≠ .none)) (fun s z' => MethK a.self "remove_writer" [a.old] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (AskB a.fut "cancelled" [] [] w s) y fun c s => (c = true → MethK a.self "_sock_sendfile_update_filepos" [a.file,a.offset] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬c = true → Truth a.count w s y fun b s => (b = true → SubAt a.count a.sent w s y fun k s => LoM k (.int 0) w s y fun l s => Truth l w s y fun l s => (l = true → UfEnd a "set_result" a.sent [] w s y) ∧ (¬l = true → Behind (UfCut k w s) y fun k s => UfTry { a with block := k } fd w s y)) ∧ (¬b = true → Behind (UfCut a.block w s) y fun k s => UfTry { a with block := k } fd w s y))
theorem ufStep_iff {a w s y} : UfStep a w s y ↔ Gives (ufStep a) w s y := by
  unfold UfStep ufStep; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => subAt_iff h) fun _ _ => step_iff (fun _ h => loM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (ufEnd_iff) (behind_iff (fun _ => ufCut_iff) fun _ _ => ufTry_iff)) (behind_iff (fun _ => ufCut_iff) fun _ _ => ufTry_iff))
/-- The function cb of _sock_add_cancellation_callback(), which holds on to self and sock -/
def ufCbV (o q : V) : V := V.list [cls "cb", o, q]
/-- _sock_add_cancellation_callback(fut, sock) (:455-461) -/
def ufWatch (a : V × V × V) : L V := do let _ ← me a.2.1 "add_done_callback" [ufCbV a.1 a.2.2] []; return .none
def UfWatch (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.2.1 "add_done_callback" [ufCbV a.1 a.2.2] [] w s y fun _ s => y = (.ok (.none), s)
theorem ufWatch_iff {a w s y} : UfWatch a w s y ↔ Gives (ufWatch a) w s y := by
  unfold UfWatch ufWatch; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- What a call cb(fut) does (:456-460); a is self, sock and the fut that it gets. -/
def ufCb (a : V × V × V) : L V := do let c ← askB a.2.2 "cancelled" [] []; if c = true then do let n ← me a.2.1 "fileno" [] []; let b ← lift (neNum n (-1)); let b ← lift (truthM b); let _ ← whenL b (do let _ ← me a.1 "remove_writer" [n] []; return ()); return .none else return .none
def UfCb (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (AskB a.2.2 "cancelled" [] [] w s) y fun c s => (c = true → MethK a.2.1 "fileno" [] [] w s y fun n s => NeNum n (-1) w s y fun b s => Truth b w s y fun b s => Behind (WhenL b (fun s z' => MethK a.1 "remove_writer" [n] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s)) ∧ (¬c = true → y = (.ok (.none), s))
theorem ufCb_iff {a w s y} : UfCb a w s y ↔ Gives (ufCb a) w s y := by
  unfold UfCb ufCb; exact behind_iff (fun _ => askB_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure) (gives_pure)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

