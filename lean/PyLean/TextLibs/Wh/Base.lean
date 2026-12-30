import PyLean.TextLibs.Sk.Send
import PyLean.TextLibs.Sl.Auth

/-! Lib/wsgiref/handlers.py, CPython 3.15.2: the methods of BaseHandler without a loop, and those of SimpleHandler and CGIHandler, with their laws. The first argument of each is self. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Constant bodies: _write, _flush, get_stdin, get_stderr and add_cgi_vars of BaseHandler (:412-439), and sendfile (:305-323) -/
def notHere : X := builtinX "NotImplementedError" ["RuntimeError"]
def absent (_ : List V) : M V := raise notHere
def AbsentAt (_ : List V) (_ : World) (s : S) (y : R V) : Prop := y = (.error (builtinX "NotImplementedError" ["RuntimeError"] []), s)
theorem absent_iff {a w s y} : AbsentAt a w s y ↔ y = absent a w s := Iff.rfl
def noSending (_ : V) : M V := return .bool false
def NoSendingAt (_ : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool false), s)
theorem noSending_iff {a w s y} : NoSendingAt a w s y ↔ y = noSending a w s := Iff.rfl

/-! ### SimpleHandler (:455-486) and CGIHandler.__init__ (:536-540) -/
structure InitArgs where
  self : V
  stdin : V
  stdout : V
  stderr : V
  environ : V
  thread : Option V := none
  process : Option V := none
def simpleInit (a : InitArgs) : M V := do
  let _ ← setV a.self "stdin" a.stdin; let _ ← setV a.self "stdout" a.stdout; let _ ← setV a.self "stderr" a.stderr; let _ ← setV a.self "base_env" a.environ
  let _ ← setV a.self "wsgi_multithread" (dflt a.thread (.bool true)); let _ ← setV a.self "wsgi_multiprocess" (dflt a.process (.bool false)); return .none
def SimpleInitAt (a : InitArgs) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.thread (.bool true) t → ∀ p, Arg a.process (.bool false) p →
  Put a.self "stdin" a.stdin w s y fun s => Put a.self "stdout" a.stdout w s y fun s => Put a.self "stderr" a.stderr w s y fun s => Put a.self "base_env" a.environ w s y fun s =>
    Put a.self "wsgi_multithread" t w s y fun s => Put a.self "wsgi_multiprocess" p w s y fun s => y = (.ok .none, s)
theorem simpleInit_iff {a w s y} : SimpleInitAt a w s y ↔ y = simpleInit a w s := by
  unfold SimpleInitAt simpleInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run]
  exact put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => Iff.rfl
def getStdin (o : V) : M V := readP o "stdin"
def getStderr (o : V) : M V := readP o "stderr"
def GetAt (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun v s => y = (.ok v, s)
theorem getStdin_iff {o w s y} : GetAt "stdin" o w s y ↔ y = getStdin o w s := Fi.readP_last
theorem getStderr_iff {o w s y} : GetAt "stderr" o w s y ↔ y = getStderr o w s := Fi.readP_last
def cgiVars (o : V) : M V := do let u ← readP (← readP o "environ") "update"; let _ ← callV u [← readP o "base_env"]; return .none
def CgiVarsAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "environ" w s y fun e s => ReadP e "update" w s y fun u s => ReadP o "base_env" w s y fun b s => Called u [b] [] w s y fun _ s => y = (.ok .none, s)
theorem cgiVars_iff {o w s y} : CgiVarsAt o w s y ↔ y = cgiVars o w s := by unfold CgiVarsAt cgiVars; simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => Iff.rfl
/-- stdout is asked for anew behind flush(). -/
def flushM (o : V) : M V := do let _ ← meth (← readP o "stdout") "flush"; let _ ← setV o "_flush" (← readP (← readP o "stdout") "flush"); return .none
def FlushAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "stdout" w s y fun f s => Meth f "flush" [] w s y fun _ s => ReadP o "stdout" w s y fun f s => ReadP f "flush" w s y fun g s => Put o "_flush" g w s y fun s => y = (.ok .none, s)
theorem flush_iff {o w s y} : FlushAt o w s y ↔ y = flushM o w s := by unfold FlushAt flushM; simp only [bind_run]; exact readP_iff fun _ _ => meth_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => put_iff fun _ _ => Iff.rfl
def cgiInit (o : V) : M V := do
  let i ← readP (← readP (cls "sys") "stdin") "buffer"; let u ← readP (← readP (cls "sys") "stdout") "buffer"; let e ← readP (cls "sys") "stderr"; let v ← call "read_environ"
  let _ ← call "BaseCGIHandler.__init__" [o, i, u, e, v] (kws [("multithread", .bool false), ("multiprocess", .bool true)]); return .none
def CgiInitAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "stdin" w s y fun i s => ReadP i "buffer" w s y fun i s => ReadP (.meth (cs "sys")) "stdout" w s y fun u s => ReadP u "buffer" w s y fun u s => ReadP (.meth (cs "sys")) "stderr" w s y fun e s =>
  On (w.ask "read_environ" [] s) y fun v s => On (w.ask "BaseCGIHandler.__init__" [o, i, u, e, v] s [(cs "multithread", .bool false), (cs "multiprocess", .bool true)]) y fun _ s => y = (.ok .none, s)
theorem cgiInit_iff {o w s y} : CgiInitAt o w s y ↔ y = cgiInit o w s := by
  unfold CgiInitAt cgiInit; simp only [bind_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### BaseHandler: questions and headers -/
/-- `d['k'] = v` -/
def noPutX (d : V) : X := typeX (cs "'" ++ (typeName d ++ cs "' object does not support item assignment"))
def setAt (d : V) (k : String) (v : V) : M V := if plain d = true then raise (noPutX d) else call "[]=" [d, st k, v]
def SetAt {β : Type} (d : V) (k : String) (v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := (plain d = true → y = (.error (typeX (cs "'" ++ (typeName d ++ cs "' object does not support item assignment"))), s)) ∧ (¬plain d = true → On (w.ask "[]=" [d, .str (cs k), v] s) y fun _ s => K s)
theorem setAt_iff {β : Type} {d n v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : SetAt d n v w s y K ↔ y = Then (setAt d n v w s) k := by
  unfold SetAt setAt; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
/-- `get_scheme` (:200-202) -/
def schemeM (o : V) : M V := do call "guess_scheme" [← readP o "environ"]
def SchemeAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "environ" w s y fun e s => On (w.ask "guess_scheme" [e] s) y fun v s => y = (.ok v, s)
theorem scheme_iff {o w s y} : SchemeAt o w s y ↔ y = schemeM o w s := by unfold SchemeAt schemeM; simp only [bind_run]; exact readP_iff fun _ _ => call_end
/-- `set_content_length` (:205-214) -/
def lengthM (o : V) : M V := do
  match ← tryE (do lenM (← readP o "result")) ["TypeError", "AttributeError", "NotImplementedError"] with
  | .inl _ => return .none
  | .inr n => if n = 1 then do let t ← strM (← readP o "bytes_sent"); let _ ← setAt (← readP o "headers") "Content-Length" (.str t); return .none else return .none
def LengthAt (o : V) (w : World) (s : S) (y : R V) : Prop := Attempt (fun r => ReadP o "result" w s r fun v s => Len v w s r fun n s => r = (.ok n, s)) ["TypeError", "AttributeError", "NotImplementedError"] y (fun _ s => y = (.ok .none, s)) fun n s =>
  (n = 1 → ReadP o "bytes_sent" w s y fun b s => Str b w s y fun t s => ReadP o "headers" w s y fun h s => SetAt h "Content-Length" (.str t) w s y fun s => y = (.ok .none, s)) ∧ (¬n = 1 → y = (.ok .none, s))
theorem len_end {v w s} {y : R Int} : (Len v w s y fun n s => y = (.ok n, s)) ↔ y = lenM v w s := (len_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
theorem length_iff {o w s y} : LengthAt o w s y ↔ y = lengthM o w s := by
  unfold LengthAt lengthM; rw [bind_run, tryE_run]
  refine attempt_iff (fun _ => by rw [bind_run]; exact readP_iff fun _ _ => len_end) (fun _ _ => Iff.rfl) fun _ _ => ?_
  dsimp only; simp only [bind_run, ite_run]; exact if_iff (readP_iff fun _ _ => str_iff fun _ _ => readP_iff fun _ _ => setAt_iff fun _ _ => Iff.rfl) Iff.rfl
/-- `cleanup_headers` (:218-224) -/
def cleanM (o : V) : M V := do if (← inM (st "Content-Length") (← readP o "headers")) = true then return .none else do let _ ← meth o "set_content_length"; return .none
def CleanAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "headers" w s y fun h s => InAt (.str (cs "Content-Length")) h w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → Meth o "set_content_length" [] w s y fun _ s => y = (.ok .none, s))
theorem clean_iff {o w s y} : CleanAt o w s y ↔ y = cleanM o w s := by unfold CleanAt cleanM; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => in_iff fun _ _ => if_iff Iff.rfl (meth_iff fun _ _ => Iff.rfl)
/-- `finish_content` (:326-334) -/
def finishContent (o : V) : M V := do
  if (← truthM (← readP o "headers_sent")) = true then return .none else do let _ ← meth (← readP o "headers") "setdefault" [st "Content-Length", st "0"]; let _ ← meth o "send_headers"; return .none
def FinishContentAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "headers_sent" w s y fun v s => Truth v w s y fun b s => (b = true → y = (.ok .none, s)) ∧
  (¬b = true → ReadP o "headers" w s y fun h s => Meth h "setdefault" [.str (cs "Content-Length"), .str (cs "0")] w s y fun _ s => Meth o "send_headers" [] w s y fun _ s => y = (.ok .none, s))
theorem finishContent_iff {o w s y} : FinishContentAt o w s y ↔ y = finishContent o w s := by unfold FinishContentAt finishContent; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => meth_iff fun _ _ => meth_iff fun _ _ => Iff.rfl)
/-- `result_is_file` (:358-361); isinstance() is asked for a wrapper that is not None. -/
def isFileM (o : V) : M V := do let c ← readP o "wsgi_file_wrapper"; if c = .none then return .bool false else call "isinstance" [← readP o "result", c]
def IsFileAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "wsgi_file_wrapper" w s y fun c s => (c = .none → y = (.ok (.bool false), s)) ∧ (¬c = .none → ReadP o "result" w s y fun r s => On (w.ask "isinstance" [r, c] s) y fun v s => y = (.ok v, s))
theorem isFile_iff {o w s y} : IsFileAt o w s y ↔ y = isFileM o w s := by unfold IsFileAt isFileM; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => call_end)
/-- `client_is_modern` (:364-366): the answer of !=, whatever it is -/
def modernM (o : V) : M V := do neM (← upperM (← itemGet (← readP o "environ") (st "SERVER_PROTOCOL"))) (st "HTTP/0.9")
def ModernAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "environ" w s y fun e s => ItemGet e (.str (cs "SERVER_PROTOCOL")) w s y fun v s => Upper v w s y fun v s => NotSame v (.str (cs "HTTP/0.9")) w s y fun b s => y = (.ok b, s)
theorem modern_iff {o w s y} : ModernAt o w s y ↔ y = modernM o w s := by
  unfold ModernAt modernM; simp only [bind_run]
  exact readP_iff fun _ _ => itemGet_iff fun _ _ => upper_iff fun _ _ => (notSame_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure]; exact Iff.rfl)
/-- `send_headers` (:349-355) -/
def sendHeaders (o : V) : M V := do
  let _ ← meth o "cleanup_headers"; let _ ← setV o "headers_sent" (.bool true)
  let go : M V := do let _ ← meth o "send_preamble"; let f ← readP o "_write"; let b ← call "bytes" [← readP o "headers"]; let _ ← callV f [b]; return .none
  if (← truthM (← readP o "origin_server")) = true then do if (← truthM (← meth o "client_is_modern")) = true then go else return .none else go
def SendHeadersAt (o : V) (w : World) (s : S) (y : R V) : Prop :=
  let Go : S → Prop := fun s => Meth o "send_preamble" [] w s y fun _ s => ReadP o "_write" w s y fun f s => ReadP o "headers" w s y fun h s => On (w.ask "bytes" [h] s) y fun b s => Called f [b] [] w s y fun _ s => y = (.ok .none, s)
  Meth o "cleanup_headers" [] w s y fun _ s => Put o "headers_sent" (.bool true) w s y fun s => ReadP o "origin_server" w s y fun v s => Truth v w s y fun b s =>
    (b = true → Meth o "client_is_modern" [] w s y fun v s => Truth v w s y fun b s => (b = true → Go s) ∧ (¬b = true → y = (.ok .none, s))) ∧ (¬b = true → Go s)
theorem sendHeaders_iff {o w s y} : SendHeadersAt o w s y ↔ y = sendHeaders o w s := by
  unfold SendHeadersAt sendHeaders; simp only [bind_run, ite_run]
  refine meth_iff fun _ _ => put_iff fun _ _ => readP_iff fun _ _ => truth_iff fun _ _ => if_iff (meth_iff fun _ _ => truth_iff fun _ _ => if_iff ?_ Iff.rfl) ?_ <;>
    exact meth_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => called_iff fun _ _ => Iff.rfl

/-! ### BaseHandler: the run -/
theorem methK_ask {β : Type} {o n a kw w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Ut.MethK o n a kw w s y K ↔ y = Then (Ut.methK o n a kw w s) k := by unfold Ut.MethK Ut.methK; rw [bind_run, then_then]; exact readP_iff fun _ _ => called_iff h
def aborted : List String := ["ConnectionAbortedError", "BrokenPipeError", "ConnectionResetError"]
/-- `run` (:129-150); handle_error() is called while the exception is being handled, which is what sys.exc_info() gives there. -/
def runM (a : V × V) : M V := do
  match ← tryE (do
    let _ ← meth a.1 "setup_environ"; let e ← readP a.1 "environ"; let f ← readP a.1 "start_response"; let r ← callV a.2 [e, f]
    let _ ← setV a.1 "result" r; meth a.1 "finish_response") ["BaseException"] with
  | .inr _ => return .none
  | .inl e => if aborted.any e.is = true then return .none else do
    match ← tryE (Ut.methK a.1 "handle_error" [] (handling e)) ["BaseException"] with
    | .inr _ => return .none
    | .inl e => do let _ ← meth a.1 "close"; raise e
def RunAt (a : V × V) (w : World) (s : S) (y : R V) : Prop :=
  Attempt (fun r => Meth a.1 "setup_environ" [] w s r fun _ s => ReadP a.1 "environ" w s r fun e s => ReadP a.1 "start_response" w s r fun f s => Called a.2 [e, f] [] w s r fun v s => Put a.1 "result" v w s r fun s => Meth a.1 "finish_response" [] w s r fun v s => r = (.ok v, s)) ["BaseException"] y
    (fun e s => (["ConnectionAbortedError", "BrokenPipeError", "ConnectionResetError"].any e.is = true → y = (.ok .none, s)) ∧ (¬["ConnectionAbortedError", "BrokenPipeError", "ConnectionResetError"].any e.is = true →
      Attempt (fun r => Ut.MethK a.1 "handle_error" [] (handling e) w s r fun v s => r = (.ok v, s)) ["BaseException"] y (fun e s => Meth a.1 "close" [] w s y fun _ s => y = (.error e, s)) fun _ s => y = (.ok .none, s))) fun _ s => y = (.ok .none, s)
theorem run_iff {a w s y} : RunAt a w s y ↔ y = runM a w s := by
  unfold RunAt runM aborted; rw [bind_run, tryE_run]
  refine attempt_iff (fun _ => ?_) (fun _ _ => ?_) fun _ _ => Iff.rfl
  · simp only [bind_run]; exact meth_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => put_iff fun _ _ => meth_last
  · dsimp only; rw [ite_run, bind_run, tryE_run]; refine if_iff Iff.rfl (attempt_iff (fun _ => (by simpa only [then_pure] using methK_ask (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl)) (fun _ _ => ?_) fun _ _ => Iff.rfl)
    dsimp only; rw [bind_run]; exact meth_iff fun _ _ => Iff.rfl
/-- `setup_environ` (:153-171); env is what copy() gave, also when self.environ is something else by then. -/
def setupM (o : V) : M V := do
  let env ← meth (← readP o "os_environ") "copy"; let _ ← setV o "environ" env; let _ ← meth o "add_cgi_vars"
  let _ ← setAt env "wsgi.input" (← meth o "get_stdin"); let _ ← setAt env "wsgi.errors" (← meth o "get_stderr"); let _ ← setAt env "wsgi.version" (← readP o "wsgi_version"); let _ ← setAt env "wsgi.run_once" (← readP o "wsgi_run_once")
  let _ ← setAt env "wsgi.url_scheme" (← meth o "get_scheme"); let _ ← setAt env "wsgi.multithread" (← readP o "wsgi_multithread"); let _ ← setAt env "wsgi.multiprocess" (← readP o "wsgi_multiprocess")
  let rest : M V := do
    if (← truthM (← readP o "origin_server")) = true then do
      if (← truthM (← readP o "server_software")) = true then do let d ← readP env "setdefault"; let _ ← callV d [st "SERVER_SOFTWARE", ← readP o "server_software"]; return .none else return .none
    else return .none
  if (← readP o "wsgi_file_wrapper") = .none then rest else do let _ ← setAt env "wsgi.file_wrapper" (← readP o "wsgi_file_wrapper"); rest
def SetupAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "os_environ" w s y fun c s => Meth c "copy" [] w s y fun env s => Put o "environ" env w s y fun s => Meth o "add_cgi_vars" [] w s y fun _ s =>
  let Rest : S → Prop := fun s => ReadP o "origin_server" w s y fun v s => Truth v w s y fun b s => (b = true → ReadP o "server_software" w s y fun v s => Truth v w s y fun b s =>
    (b = true → ReadP env "setdefault" w s y fun d s => ReadP o "server_software" w s y fun v s => Called d [.str (cs "SERVER_SOFTWARE"), v] [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))) ∧ (¬b = true → y = (.ok .none, s))
  Meth o "get_stdin" [] w s y fun v s => SetAt env "wsgi.input" v w s y fun s => Meth o "get_stderr" [] w s y fun v s => SetAt env "wsgi.errors" v w s y fun s => ReadP o "wsgi_version" w s y fun v s => SetAt env "wsgi.version" v w s y fun s =>
  ReadP o "wsgi_run_once" w s y fun v s => SetAt env "wsgi.run_once" v w s y fun s => Meth o "get_scheme" [] w s y fun v s => SetAt env "wsgi.url_scheme" v w s y fun s => ReadP o "wsgi_multithread" w s y fun v s => SetAt env "wsgi.multithread" v w s y fun s =>
  ReadP o "wsgi_multiprocess" w s y fun v s => SetAt env "wsgi.multiprocess" v w s y fun s => ReadP o "wsgi_file_wrapper" w s y fun f s =>
    (f = .none → Rest s) ∧ (¬f = .none → ReadP o "wsgi_file_wrapper" w s y fun v s => SetAt env "wsgi.file_wrapper" v w s y Rest)
theorem setup_iff {o w s y} : SetupAt o w s y ↔ y = setupM o w s := by
  unfold SetupAt setupM; simp only [bind_run, ite_run]
  refine readP_iff fun _ _ => meth_iff fun _ _ => put_iff fun _ _ => meth_iff fun _ _ => meth_iff fun _ _ => setAt_iff fun _ _ => meth_iff fun _ _ => setAt_iff fun _ _ => readP_iff fun _ _ => setAt_iff fun _ _ => readP_iff fun _ _ => setAt_iff fun _ _ =>
    meth_iff fun _ _ => setAt_iff fun _ _ => readP_iff fun _ _ => setAt_iff fun _ _ => readP_iff fun _ _ => setAt_iff fun _ _ => readP_iff fun _ _ => if_iff ?_ (readP_iff fun _ _ => setAt_iff fun _ _ => ?_) <;>
    exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => Iff.rfl) Iff.rfl) Iff.rfl
/-- `write` (:284-302) -/
def assertT (t : String) : X := builtinX "AssertionError" [] (cs t)
def writeM (a : V × V) : M V := do
  let o := a.1
  match bytesIn a.2 with
  | none => raise (assertT "write() argument must be a bytes instance")
  | some t => do
    let go : M V := do let _ ← meth o "_write" [a.2]; let _ ← meth o "_flush"; return .none
    if (← truthM (← readP o "status")) = true then do
      if (← truthM (← readP o "headers_sent")) = true then do let _ ← setV o "bytes_sent" (← plusM "+=" (← readP o "bytes_sent") (.int t.length)); go
      else do let _ ← setV o "bytes_sent" (.int t.length); let _ ← meth o "send_headers"; go
    else raise (assertT "write() before start_response()")
def WriteAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := let o := a.1
  ((∀ t, a.2 ≠ bytesV t) → y = (.error (builtinX "AssertionError" [] (cs "write() argument must be a bytes instance")), s)) ∧ ∀ t, a.2 = bytesV t →
    let Go : S → Prop := fun s => Meth o "_write" [a.2] w s y fun _ s => Meth o "_flush" [] w s y fun _ s => y = (.ok .none, s)
    ReadP o "status" w s y fun v s => Truth v w s y fun b s => (b = true → ReadP o "headers_sent" w s y fun v s => Truth v w s y fun b s =>
      (b = true → ReadP o "bytes_sent" w s y fun n s => PlusAt "+=" n (.int t.length) w s y fun n s => Put o "bytes_sent" n w s y Go) ∧ (¬b = true → Put o "bytes_sent" (.int t.length) w s y fun s => Meth o "send_headers" [] w s y fun _ s => Go s)) ∧
      (¬b = true → y = (.error (builtinX "AssertionError" [] (cs "write() before start_response()")), s))
theorem write_iff {a w s y} : WriteAt a w s y ↔ y = writeM a w s := by
  unfold WriteAt writeM; dsimp only
  cases h : bytesIn a.2 with
  | none => exact ⟨fun l => l.1 fun t e => (by rw [bytesIn_some.2 e] at h; cases h), fun l => ⟨fun _ => l, fun t e => by rw [bytesIn_some.2 e] at h; cases h⟩⟩
  | some t =>
    have e := bytesIn_some.1 h
    refine Iff.trans ⟨fun l => l.2 t e, fun l => ⟨fun n => absurd e (n t), fun t' e' => by obtain rfl := Option.some.inj ((bytesIn_some.2 e').symm.trans h); exact l⟩⟩ ?_
    dsimp only; simp only [bind_run, ite_run]
    refine readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => plusAt_iff fun _ _ => put_iff fun _ _ => ?_) (put_iff fun _ _ => meth_iff fun _ _ => ?_)) Iff.rfl <;>
      exact meth_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
/-- `hasattr(v, 'close')` and `v.close()`: a list, a tuple, a text and every other value that is no object has no close. -/
def noCloseX (v : V) : X := builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'close'"))
def closes (v : V) : M Bool := if isObj v = true then hasM v "close" else return false
def Closes {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true → Ut.Has v "close" w s y K) ∧ (¬isObj v = true → K false s)
theorem closes_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Closes v w s y K ↔ y = Then (closes v w s) k := by unfold Closes closes; rw [ite_run, then_ite]; exact if_iff (has_iff h) (h _ _)
def shutM (v : V) : M V := if isObj v = true then meth v "close" else raise (noCloseX v)
def Shut {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → Meth v "close" [] w s y K) ∧ (¬isObj v = true → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'close'"))), s))
theorem shut_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Shut v w s y K ↔ y = Then (shutM v w s) k := by unfold Shut shutM; rw [ite_run, then_ite]; exact if_iff (meth_iff h) Iff.rfl
/-- `close` (:336-346): the attributes are set whatever close() of the result did. -/
def resetM (o : V) : M V := do let _ ← setV o "result" .none; let _ ← setV o "headers" .none; let _ ← setV o "status" .none; let _ ← setV o "environ" .none; let _ ← setV o "bytes_sent" (.int 0); setV o "headers_sent" (.bool false)
def closeM (o : V) : M V := finalM (do if (← closes (← readP o "result")) = true then do let _ ← shutM (← readP o "result"); return .none else return .none) (resetM o)
def CloseAt (o : V) (w : World) (s : S) (y : R V) : Prop := Final (fun r => ReadP o "result" w s r fun v s => Closes v w s r fun b s => (b = true → ReadP o "result" w s r fun v s => Shut v w s r fun _ s => r = (.ok .none, s)) ∧ (¬b = true → r = (.ok .none, s))) y fun s K =>
  Put o "result" .none w s y fun s => Put o "headers" .none w s y fun s => Put o "status" .none w s y fun s => Put o "environ" .none w s y fun s => Put o "bytes_sent" (.int 0) w s y fun s => Put o "headers_sent" (.bool false) w s y K
theorem close_iff {o w s y} : CloseAt o w s y ↔ y = closeM o w s := by
  unfold CloseAt closeM resetM; refine final_iff (fun _ => ?_) fun _ _ => ?_
  · simp only [bind_run, ite_run]; exact readP_iff fun _ _ => closes_iff fun _ _ => if_iff (readP_iff fun _ _ => shut_iff fun _ _ => Iff.rfl) Iff.rfl
  · simp only [bind_run, then_then]; exact put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => Iff.rfl
/-- The members of a list -/
def listIn : V → Option (List V) | .dict v => (inner (.dict v)).members | _ => none
/-- The members that an index finds in a tuple, bytes, a bytearray or a list -/
def seqIn (v : V) : Option (List V) := if isTuple v = true then some (v.members.getD []) else match rawIn v with | some b => some (b.map fun c : Nat => .int c) | none => listIn v
/-- `v[i]` for a small number i: a member of a tuple, a list, bytes or a bytearray, else as in the other modules -/
def itemAt (v : V) (i : Nat) : M V := match seqIn v with
  | some l => (match l[i]? with | some x => return x | none => raise (builtinX "IndexError" ["LookupError"] ((if kindName v = cs "bytes" then [] else kindName v ++ cs " ") ++ cs "index out of range")))
  | none => itemGet v (.int i)
def ItemAt {β : Type} (v : V) (i : Nat) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ l, seqIn v = some l → (∀ x, l[i]? = some x → K x s) ∧ (l[i]? = none → y = (.error (builtinX "IndexError" ["LookupError"] ((if kindName v = cs "bytes" then [] else kindName v ++ cs " ") ++ cs "index out of range")), s))) ∧
  (seqIn v = none → ItemGet v (.int i) w s y K)
theorem itemAt_iff {β : Type} {v i w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ItemAt v i w s y K ↔ y = Then (itemAt v i w s) k := by
  unfold ItemAt itemAt; cases seqIn v with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ (itemGet_iff h)
  | some l =>
    refine Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩ ?_
    rw [opt_two]; dsimp only; cases l[i]? with | some x => exact h _ _ | none => exact Iff.rfl
/-- `log_exception` (:369-383) -/
def logM (a : V × V) : M V := do
  let _ ← call "import" [st "traceback"]; let e ← meth a.1 "get_stderr"
  let _ ← call "print_exception" [← itemAt a.2 0, ← itemAt a.2 1, ← itemAt a.2 2, ← readP a.1 "traceback_limit", e]; let _ ← meth e "flush"; return .none
def LogAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "traceback")] s) y fun _ s => Meth a.1 "get_stderr" [] w s y fun e s => ItemAt a.2 0 w s y fun c s => ItemAt a.2 1 w s y fun v s => ItemAt a.2 2 w s y fun t s => ReadP a.1 "traceback_limit" w s y fun l s =>
  On (w.ask "print_exception" [c, v, t, l, e] s) y fun _ s => Meth e "flush" [] w s y fun _ s => y = (.ok .none, s)
theorem log_iff {a w s y} : LogAt a w s y ↔ y = logM a w s := by
  unfold LogAt logM; simp only [bind_run]; exact on_iff fun _ _ => meth_iff fun _ _ => itemAt_iff fun _ _ => itemAt_iff fun _ _ => itemAt_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
/-- `handle_error` (:385-390) -/
def handleM (o : V) : M V := do
  let l ← readP o "log_exception"; let _ ← callV l [← call "sys.exc_info"]
  if (← truthM (← readP o "headers_sent")) = true then return .none
  else do let f ← readP o "error_output"; let e ← readP o "environ"; let r ← callV f [e, ← readP o "start_response"]; let _ ← setV o "result" r; let _ ← meth o "finish_response"; return .none
def HandleAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "log_exception" w s y fun l s => On (w.ask "sys.exc_info" [] s) y fun e s => Called l [e] [] w s y fun _ s => ReadP o "headers_sent" w s y fun v s => Truth v w s y fun b s => (b = true → y = (.ok .none, s)) ∧
  (¬b = true → ReadP o "error_output" w s y fun f s => ReadP o "environ" w s y fun e s => ReadP o "start_response" w s y fun g s => Called f [e, g] [] w s y fun r s => Put o "result" r w s y fun s => Meth o "finish_response" [] w s y fun _ s => y = (.ok .none, s))
theorem handle_iff {o w s y} : HandleAt o w s y ↔ y = handleM o w s := by
  unfold HandleAt handleM; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => on_iff fun _ _ => called_iff fun _ _ => readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => put_iff fun _ _ => meth_iff fun _ _ => Iff.rfl)
def frozen (h : V) : Prop := isTuple h = true ∨ (∃ t, h = .str t) ∨ ∃ t, h = bytesV t
/-- `start_response(status, h, sys.exc_info())`, and the list with error_body -/
def answers (a : V × V × V) (c h : V) : M V := do let _ ← callV a.2.2 [c, h, ← call "sys.exc_info"]; let b ← readP a.1 "error_body"; newM 0 (V.list [b])
def Answers (a : V × V × V) (c h : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sys.exc_info" [] s) y fun e s => Called a.2.2 [c, h, e] [] w s y fun _ s => ReadP a.1 "error_body" w s y fun b s => y = (.ok (newV s 0 (V.list [b])), s)
theorem answers_iff {a c h w s y} : Answers a c h w s y ↔ y = answers a c h w s := by unfold Answers answers; simp only [bind_run]; exact on_iff fun _ _ => called_iff fun _ _ => readP_iff fun _ _ => Iff.rfl
def isFrozen (h : V) : Bool := isTuple h || (match h with | .str _ => true | _ => false) || (bytesIn h).isSome
theorem frozen_iff {h : V} : frozen h ↔ isFrozen h = true := by
  unfold frozen isFrozen
  have b : (∃ t, h = bytesV t) ↔ (bytesIn h).isSome = true := by rw [Option.isSome_iff_exists]; exact exists_congr fun _ => bytesIn_some.symm
  rw [b]; cases h <;> simp
/-- `error_output` (:393-407): `error_headers[:]` is a new list for a list, and a tuple, a text or bytes stay what they are; it is named by the moment after sys.exc_info(). -/
def errorOut (a : V × V × V) : M V := do
  let c ← readP a.1 "error_status"; let h ← readP a.1 "error_headers"
  match listIn h with
  | some l => do let e ← call "sys.exc_info"; let h ← newM 0 (V.list l); let _ ← callV a.2.2 [c, h, e]; let b ← readP a.1 "error_body"; newM 0 (V.list [b])
  | none =>
    if isFrozen h = true then answers a c h
    else if isObj h = true then do let h ← call "[]" [h, cls "slice(None, None, None)"]; answers a c h
    else if plain h = true then raise (typeX (cs "'" ++ (typeName h ++ cs "' object is not subscriptable"))) else raise badShape
def ErrorOutAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "error_status" w s y fun c s => ReadP a.1 "error_headers" w s y fun h s =>
  (∀ l, listIn h = some l → On (w.ask "sys.exc_info" [] s) y fun e s => Called a.2.2 [c, newV s 0 (V.list l), e] [] w s y fun _ s => ReadP a.1 "error_body" w s y fun b s => y = (.ok (newV s 0 (V.list [b])), s)) ∧
  (listIn h = none → (frozen h → Answers a c h w s y) ∧ (¬frozen h → (isObj h = true → On (w.ask "[]" [h, .meth (cs "slice(None, None, None)")] s) y fun h s => Answers a c h w s y) ∧
    (¬isObj h = true → (plain h = true → y = (.error (typeX (cs "'" ++ (typeName h ++ cs "' object is not subscriptable"))), s)) ∧ (¬plain h = true → y = (.error badShape, s)))))
theorem errorOut_iff {a w s y} : ErrorOutAt a w s y ↔ y = errorOut a w s := by
  unfold ErrorOutAt errorOut; simp only [bind_run]
  refine readP_iff fun c _ => readP_iff fun h _ => ?_
  rw [opt_two]; cases listIn h with
  | some l => dsimp only; simp only [bind_run, newM_run, then_ok]; exact on_iff fun _ _ => called_iff fun _ _ => readP_iff fun _ _ => Iff.rfl
  | none => dsimp only; rw [frozen_iff]; simp only [ite_run, bind_run]; exact if_iff answers_iff (if_iff (on_iff fun _ _ => answers_iff) (if_iff Iff.rfl Iff.rfl))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
