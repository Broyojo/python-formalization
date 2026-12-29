import PyLean.TextLibs.Im.Calls

/-! Lib/imaplib.py: IMAP4_SSL (:1748-1785) and IMAP4_stream (:1789-1843), in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

def sslInit (host port ctx timeout : V) : M V := do
  let c ← (if ctx = V.none then call "ssl._create_stdlib_context" else return ctx : M V)
  set "self.ssl_context" c
  let _ ← call "IMAP4.__init__" [cls "self", host, port, timeout]
  return .none
/-- The context is kept before IMAP4.__init__ opens the connection. -/
def SslInitAt (host port ctx timeout : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => (ctx = V.none → z = w.ask "ssl._create_stdlib_context" [] s) ∧ (¬ctx = V.none → z = (.ok ctx, s))) y fun c s =>
  On (w.ask "IMAP4.__init__" [cls "self", host, port, timeout] (s.put [(cs "self.ssl_context", c)])) y fun _ s => y = (.ok .none, s)
theorem sslInit_iff {h p c t w s y} : SslInitAt h p c t w s y ↔ y = sslInit h p c t w s := by
  unfold sslInit; simp only [bind_run, set_run, then_ok]; exact got_iff (fun _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl) fun _ _ => on_iff fun _ _ => Iff.rfl
def sslSocket (timeout : V) : M V := do
  let sock ← call "IMAP4._create_socket" [cls "self", timeout]
  let c ← im "ssl_context"
  let f ← method ".wrap_socket" c []
  callK f [sock] [(cs "server_hostname", ← im "host")]
/-- The plain socket is made first; the wrap_socket of the context is looked up, then the host, and it is called with both. -/
def SslSocketAt (timeout : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "IMAP4._create_socket" [cls "self", timeout] s) y fun sock s => Im s "ssl_context" y fun c => Got (Method ".wrap_socket" c [] [] w s) y fun f s => Im s "host" y fun h => CallK f [sock] [(cs "server_hostname", h)] w s y
theorem sslSocket_iff {t w s y} : SslSocketAt t w s y ↔ y = sslSocket t w s := by
  unfold sslSocket; simp only [bind_run]; exact on_iff fun _ _ => im_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => im_iff fun _ => callK_iff
/-- One call, and None -/
def onlyCall (f : String) (args : List V) : M V := do let _ ← call f args; return .none
def OnlyCall (f : String) (args : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask f args s) y fun _ s => y = (.ok .none, s)
theorem onlyCall_iff {f a w s y} : OnlyCall f a w s y ↔ y = onlyCall f a w s := by unfold onlyCall; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
def sslOpen (host port timeout : V) : M V := onlyCall "IMAP4.open" [cls "self", host, port, timeout]
def streamInit (command : V) : M V := do set "self.command" command; onlyCall "IMAP4.__init__" [cls "self"]
/-- The three arguments are not looked at. -/
def streamOpen (_host _port _timeout : V) : M V := do
  set "self.host" .none
  set "self.port" .none
  set "self.sock" .none
  set "self._imaplib_file" .none
  set "self.process" (← call "subprocess.Popen" [← im "command"] [(cs "bufsize", .int 131072), (cs "stdin", .int (-1)), (cs "stdout", .int (-1)), (cs "shell", .bool true), (cs "close_fds", .bool true)])
  set "self.writefile" (← method ".stdin" (← im "process") [])
  set "self.readfile" (← method ".stdout" (← im "process") [])
  return .none
/-- The four attributes of the parent class are None; the process runs the command in a shell, with pipes for its input and output (-1 is subprocess.PIPE), which are writefile and readfile. -/
def StreamOpenAt (w : World) (s : S) (y : R V) : Prop := ∀ s0, s0 = s.put [(cs "self.host", .none), (cs "self.port", .none), (cs "self.sock", .none), (cs "self._imaplib_file", .none)] → Im s0 "command" y fun c =>
  On (w.ask "subprocess.Popen" [c] s0 [(cs "bufsize", .int 131072), (cs "stdin", .int (-1)), (cs "stdout", .int (-1)), (cs "shell", .bool true), (cs "close_fds", .bool true)]) y fun p s => ∀ s1, s1 = s.put [(cs "self.process", p)] →
  Im s1 "process" y fun p => Got (Method ".stdin" p [] [] w s1) y fun i s => ∀ s2, s2 = s.put [(cs "self.writefile", i)] → Im s2 "process" y fun p => Got (Method ".stdout" p [] [] w s2) y fun o s => y = (.ok .none, s.put [(cs "self.readfile", o)])
theorem streamOpen_iff {a b c w s y} : StreamOpenAt w s y ↔ y = streamOpen a b c w s := by
  unfold streamOpen StreamOpenAt; simp only [bind_run, set_run, then_ok, forall_eq]
  exact im_iff fun _ => on_iff fun _ _ => im_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => im_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
/-- `self.x.f(args)` -/
def onFile (x f : String) (args : List V) : M V := do method f (← im x) args
def OnFile (x f : String) (args : List V) (w : World) (s : S) (y : R V) : Prop := Im s x y fun v => Method f v args [] w s y
theorem onFile_iff {x f a w s y} : OnFile x f a w s y ↔ y = onFile x f a w s := by unfold onFile; rw [bind_run]; exact im_iff fun _ => method_iff
def streamRead (size : V) : M V := onFile "readfile" "read" [size]
def streamReadline : M V := onFile "readfile" "readline" []
def streamSend (data : V) : M V := do let _ ← onFile "writefile" "write" [data]; let _ ← onFile "writefile" "flush" []; return .none
def StreamSendAt (data : V) (w : World) (s : S) (y : R V) : Prop := Got (OnFile "writefile" "write" [data] w s) y fun _ s => Got (OnFile "writefile" "flush" [] w s) y fun _ s => y = (.ok .none, s)
theorem streamSend_iff {d w s y} : StreamSendAt d w s y ↔ y = streamSend d w s := by unfold streamSend; simp only [bind_run]; exact got_iff (fun _ => onFile_iff) fun _ _ => got_iff (fun _ => onFile_iff) fun _ _ => Iff.rfl
def streamShutdown : M V := do let _ ← onFile "readfile" "close" []; let _ ← onFile "writefile" "close" []; let _ ← onFile "process" "wait" []; return .none
/-- An error of one step leaves out the steps behind it. -/
def StreamShutdownAt (w : World) (s : S) (y : R V) : Prop := Got (OnFile "readfile" "close" [] w s) y fun _ s => Got (OnFile "writefile" "close" [] w s) y fun _ s => Got (OnFile "process" "wait" [] w s) y fun _ s => y = (.ok .none, s)
theorem streamShutdown_iff {w s y} : StreamShutdownAt w s y ↔ y = streamShutdown w s := by unfold streamShutdown; simp only [bind_run]; exact got_iff (fun _ => onFile_iff) fun _ _ => got_iff (fun _ => onFile_iff) fun _ _ => got_iff (fun _ => onFile_iff) fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
