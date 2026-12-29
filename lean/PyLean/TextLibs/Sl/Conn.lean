import PyLean.TextLibs.Sl.Text

/-! Lib/smtplib.py: the exceptions with fields (:97-125), and of SMTP the beginning, the connection, send, putcmd, getreply, docmd, close and quit (:236-439, :990-1011) -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### The exceptions -/
def putAll (o : V) : List (String × V) → M V | [] => return .none | (n, v) :: l => do let _ ← setV o n v; putAll o l
def PutAll (o : V) (w : World) (y : R V) : List (String × V) → S → Prop | [], s => y = (.ok .none, s) | (n, v) :: l, s => Put o n v w s y fun s => PutAll o w y l s
theorem putAll_iff {o w y} : ∀ {l s}, PutAll o w y l s ↔ y = putAll o l w s
  | [], _ => Iff.rfl
  | _ :: _, _ => by unfold PutAll putAll; rw [bind_run]; exact put_iff fun _ _ => putAll_iff
def responseX (o code msg : V) : M V := putAll o [("smtp_code", code), ("smtp_error", msg), ("args", V.list [code, msg])]
def senderX (o code msg sender : V) : M V := putAll o [("smtp_code", code), ("smtp_error", msg), ("sender", sender), ("args", V.list [code, msg, sender])]
def recipientsX (o r : V) : M V := putAll o [("recipients", r), ("args", V.list [r])]

/-! ### __init__ (:236-281) -/
def initName (o lh : V) : M V := do
  if lh ≠ .none then do let _ ← setV o "local_hostname" lh; return .none
  else do
    let f ← text (← call "socket.getfqdn")
    if 46 ∈ f then do let _ ← setV o "local_hostname" (.str f); return .none
    else do
      let a ← tryX (do let h ← call "socket.gethostname"; call "socket.gethostbyname" [h]) ["gaierror"] fun _ => return st "127.0.0.1"
      let a ← text a; let _ ← setV o "local_hostname" (.str (cs "[" ++ (a ++ cs "]"))); return .none
def InitName (o lh : V) (w : World) (s : S) (y : R V) : Prop := (lh ≠ .none → Put o "local_hostname" lh w s y fun s => y = (.ok .none, s)) ∧ (¬lh ≠ .none → On (w.ask "socket.getfqdn" [] s) y fun f s => IsText f s y fun f =>
  (46 ∈ f → Put o "local_hostname" (.str f) w s y fun s => y = (.ok .none, s)) ∧ (¬46 ∈ f →
    let Lit : V → S → Prop := fun a s => IsText a s y fun a => Put o "local_hostname" (.str (cs "[" ++ (a ++ cs "]"))) w s y fun s => y = (.ok .none, s)
    Attempt (fun r => On (w.ask "socket.gethostname" [] s) r fun h s => r = w.ask "socket.gethostbyname" [h] s) ["gaierror"] y (fun _ s => Lit (.str (cs "127.0.0.1")) s) Lit))
theorem initName_iff {o l w s y} : InitName o l w s y ↔ y = initName o l w s := by unfold InitName initName; sl
def smtpInit (o host port lh timeout src : V) : M V := do
  let _ ← setV o "timeout" timeout
  let e ← newM 0 (.dict .nil)
  let _ ← setV o "esmtp_features" e
  let _ ← setV o "command_encoding" (st "ascii"); let _ ← setV o "source_address" src; let _ ← setV o "_auth_challenge_count" (.int 0)
  if (← truthM host) = true then do
    let (c, m) ← replyM (← meth o "connect" [host, port])
    if c ≠ 220 then do let _ ← meth o "close"; raiseC "SMTPConnectError" [.int c, m] else initName o lh
  else initName o lh
/-- The arguments, none for one that is left out -/
structure InitArgs where
  host : Option V := none
  port : Option V := none
  lh : Option V := none
  timeout : Option V := none
  src : Option V := none
def noTime : V := cls "socket._GLOBAL_DEFAULT_TIMEOUT"
def smtpInitA (a : V × InitArgs) : M V := smtpInit a.1 (dflt a.2.host (st "")) (dflt a.2.port (.int 0)) (dflt a.2.lh .none) (dflt a.2.timeout noTime) (dflt a.2.src .none)
def SmtpInitAt (a : V × InitArgs) (w : World) (s : S) (y : R V) : Prop := ∀ host, Arg a.2.host (.str []) host → ∀ port, Arg a.2.port (.int 0) port → ∀ lh, Arg a.2.lh .none lh → ∀ t, Arg a.2.timeout (.meth (cs "socket._GLOBAL_DEFAULT_TIMEOUT")) t → ∀ src, Arg a.2.src .none src →
  Put a.1 "timeout" t w s y fun s => Put a.1 "esmtp_features" (newV s 0 (.dict .nil)) w s y fun s => Put a.1 "command_encoding" (.str (cs "ascii")) w s y fun s => Put a.1 "source_address" src w s y fun s => Put a.1 "_auth_challenge_count" (.int 0) w s y fun s =>
  Truth host w s y fun b s => (b = true → Meth a.1 "connect" [host, port] w s y fun r s => Reply r s y fun c m => (c ≠ 220 → Meth a.1 "close" [] w s y fun _ s => RaiseC "SMTPConnectError" [.int c, m] w s y) ∧ (¬c ≠ 220 → InitName a.1 lh w s y)) ∧
    (¬b = true → InitName a.1 lh w s y)
theorem smtpInit_iff {a w s y} : SmtpInitAt a w s y ↔ y = smtpInitA a w s := by
  unfold SmtpInitAt smtpInitA; repeat rw [one_iff fun _ => arg_iff]
  unfold smtpInit noTime; sl <;> exact initName_iff

/-! ### __enter__, close, __exit__, quit, set_debuglevel, _print_debug (:283-309, :990-1011) -/
def smtpEnter (o : V) : M V := return o
/-- `x = self.n; self.n = None; if x: x.close()` -/
def dropM (o : V) (n : String) : M V := do let x ← readP o n; let _ ← setV o n .none; if (← truthM x) = true then do let _ ← meth x "close"; return .none else return .none
def Drop (o : V) (n : String) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := ReadP o n w s y fun x s => Put o n .none w s y fun s => Truth x w s y fun b s => (b = true → Meth x "close" [] w s y fun _ s => K .none s) ∧ (¬b = true → K .none s)
theorem drop_iff {o n w s y} {K : V → S → Prop} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : Drop o n w s y K ↔ y = Then (dropM o n w s) k := by
  unfold Drop dropM; sl <;> exact h _ _
def smtpClose (o : V) : M V := finalM (dropM o "file") (dropM o "sock")
/-- The socket is closed also when an exception comes from the file. -/
def SmtpCloseAt (o : V) (w : World) (s : S) (y : R V) : Prop := Final (fun r => Drop o "file" w s r fun v s => r = (.ok v, s)) y fun s K => Drop o "sock" w s y fun _ s => K s
theorem smtpClose_iff {o w s y} : SmtpCloseAt o w s y ↔ y = smtpClose o w s :=
  final_iff (fun _ => (drop_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])) fun _ _ => drop_iff fun _ _ => Iff.rfl
theorem quiet_run {m : M V} {c : List String} {w s} : tryX m c (fun _ => (return V.none : M V)) w s = Else (m w s) c (fun _ s => (.ok V.none, s)) fun v s => (.ok v, s) := by
  unfold tryX Else; obtain ⟨x | v, s'⟩ := m w s <;> rfl
def exitTry (o : V) : M V := tryX (do let (c, m) ← replyM (← meth o "docmd" [st "QUIT"]); if c ≠ 221 then raiseC "SMTPResponseException" [.int c, m] else return V.none) ["SMTPServerDisconnected"] fun _ => return V.none
/-- The three arguments are not looked at. -/
def smtpExitA (a : V × List V) : M V := finalM (exitTry a.1) (meth a.1 "close")
def ExitTry (o : V) (w : World) (s : S) (y : R V) : Prop := Attempt (fun r => Meth o "docmd" [.str (cs "QUIT")] w s r fun v s => Reply v s r fun c m => (c ≠ 221 → RaiseC "SMTPResponseException" [.int c, m] w s r) ∧ (¬c ≠ 221 → r = (.ok V.none, s)))
  ["SMTPServerDisconnected"] y (fun _ s => y = (.ok V.none, s)) fun v s => y = (.ok v, s)
theorem exitTry_iff {o w s y} : ExitTry o w s y ↔ y = exitTry o w s := by
  unfold ExitTry exitTry; rw [quiet_run]
  refine attempt_iff (fun r => ?_) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  sl
/-- The connection is closed in each case, and an exception of close() goes before one of the try. -/
def SmtpExitAt (a : V × List V) (w : World) (s : S) (y : R V) : Prop := Final (ExitTry a.1 w s) y fun s K => Meth a.1 "close" [] w s y fun _ s => K s
theorem smtpExit_iff {a w s y} : SmtpExitAt a w s y ↔ y = smtpExitA a w s := final_iff (m := exitTry a.1) (f := meth a.1 "close") (fun _ => exitTry_iff) fun _ _ => meth_iff fun _ _ => Iff.rfl
def quitM (o : V) : M V := do
  let r ← meth o "docmd" [st "quit"]
  let _ ← setV o "ehlo_resp" .none; let _ ← setV o "helo_resp" .none
  let e ← newM 0 (.dict .nil)
  let _ ← setV o "esmtp_features" e; let _ ← setV o "does_esmtp" (.bool false); let _ ← meth o "close"; return r
def QuitAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "docmd" [.str (cs "quit")] w s y fun r s => Put o "ehlo_resp" .none w s y fun s => Put o "helo_resp" .none w s y fun s => Put o "esmtp_features" (newV s 0 (.dict .nil)) w s y fun s =>
  Put o "does_esmtp" (.bool false) w s y fun s => Meth o "close" [] w s y fun _ s => y = (.ok r, s)
theorem quit_iff {o w s y} : QuitAt o w s y ↔ y = quitM o w s := by unfold QuitAt quitM; sl
def setDebug (o level : V) : M V := do let _ ← setV o "debuglevel" level; return .none
def SetDebugAt (o level : V) (w : World) (s : S) (y : R V) : Prop := Put o "debuglevel" level w s y fun s => y = (.ok .none, s)
theorem setDebug_iff {o l w s y} : SetDebugAt o l w s y ↔ y = setDebug o l w s := by unfold SetDebugAt setDebug; sl
def printDebug (o : V) (args : List V) : M V := do
  if (← overM (← readP o "debuglevel") 1) = true then do let t ← meth (← call "datetime.datetime.now") "time"; let _ ← call "print" (t :: args) [(cs "file", cls "sys.stderr")]; return .none
  else do let _ ← call "print" args [(cs "file", cls "sys.stderr")]; return .none
def PrintDebugAt (o : V) (args : List V) (w : World) (s : S) (y : R V) : Prop := ReadP o "debuglevel" w s y fun d s => Over d 1 w s y fun b s =>
  (b = true → On (w.ask "datetime.datetime.now" [] s) y fun n s => Meth n "time" [] w s y fun t s => On (w.ask "print" (t :: args) s [(cs "file", .meth (cs "sys.stderr"))]) y fun _ s => y = (.ok .none, s)) ∧
  (¬b = true → On (w.ask "print" args s [(cs "file", .meth (cs "sys.stderr"))]) y fun _ s => y = (.ok .none, s))
theorem printDebug_iff {o a w s y} : PrintDebugAt o a w s y ↔ y = printDebug o a w s := by unfold PrintDebugAt printDebug; sl

/-! ### _get_socket and connect (:311-353) -/
def blockX : X := builtinX "ValueError" [] (cs "Non-blocking socket (timeout=0) is not supported")
/-- `if timeout is not None and not timeout: raise ValueError(...)`, else m -/
def timed (t : V) (m : M V) : M V := do if t ≠ .none then do if (← truthM t) = false then raise blockX else m else m
def Timed (t : V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := (t ≠ .none → Truth t w s y fun b s => (b = false → y = (.error blockX, s)) ∧ (¬b = false → K s)) ∧ (¬t ≠ .none → K s)
theorem timed_iff {t w s y K} {m : M V} (h : ∀ s, K s ↔ y = m w s) : Timed t w s y K ↔ y = timed t m w s := by unfold Timed timed; sl <;> exact h _
def openSock (o host port t : V) : M V := do let a ← readP o "source_address"; call "socket.create_connection" [V.list [host, port], t, a]
def getSocket (o host port t : V) : M V := timed t do
  if (← overM (← readP o "debuglevel") 0) = true then do let p ← readP o "_print_debug"; let a ← readP o "source_address"; let _ ← callV p [st "connect: to", V.list [host, port], a]; openSock o host port t
  else openSock o host port t
def GetSocketAt (o host port t : V) (w : World) (s : S) (y : R V) : Prop :=
  let Open : S → Prop := fun s => ReadP o "source_address" w s y fun a s => y = w.ask "socket.create_connection" [V.list [host, port], t, a] s
  Timed t w s y fun s => ReadP o "debuglevel" w s y fun d s => Over d 0 w s y fun b s =>
    (b = true → ReadP o "_print_debug" w s y fun p s => ReadP o "source_address" w s y fun a s => Called p [.str (cs "connect: to"), V.list [host, port], a] [] w s y fun _ s => Open s) ∧ (¬b = true → Open s)
theorem getSocket_iff {o h p t w s y} : GetSocketAt o h p t w s y ↔ y = getSocket o h p t w s := timed_iff fun s => by unfold openSock; sl
/-- host and port, when there is exactly one colon -/
def oneColon (t : T) : Option (T × T) := match t.dropWhile (· ≠ 58) with | [] => none | _ :: b => if 58 ∈ b then none else some (t.takeWhile (· ≠ 58), b)
def OneColon (t : T) (P : T → T → Prop) (Q : Prop) : Prop := (∀ a b, t = a ++ 58 :: b → 58 ∉ a → 58 ∉ b → P a b) ∧ ((¬∃ a b, t = a ++ 58 :: b ∧ 58 ∉ a ∧ 58 ∉ b) → Q)
theorem oneColon_some {t a b} : oneColon t = some (a, b) ↔ t = a ++ 58 :: b ∧ 58 ∉ a ∧ 58 ∉ b := by
  unfold oneColon
  constructor
  · obtain ⟨a', b', rfl, ha, hb⟩ := split_has (· ≠ 58) t
    rw [(split_at _ ha hb).1, (split_at _ ha hb).2]
    cases b' with
    | nil => intro h; cases h
    | cons c b' =>
      have hc : c = 58 := by simpa using hb c rfl
      subst hc; dsimp only; split
      · intro h; cases h
      · next n => intro h; cases h; exact ⟨rfl, fun h => by simpa using ha 58 h, n⟩
  · rintro ⟨rfl, ha, hb⟩
    have e := split_at (· ≠ 58) (a := a) (b := 58 :: b) (fun c hc => by simp; rintro rfl; exact ha hc) (by simp)
    rw [e.1, e.2]; dsimp only; rw [if_neg hb]
theorem oneColon_iff {t P Q} {y : R V} {p : T → T → R V} {q : R V} (h1 : ∀ a b, P a b ↔ y = p a b) (h2 : Q ↔ y = q) : OneColon t P Q ↔ y = (match oneColon t with | some (a, b) => p a b | none => q) := by
  unfold OneColon
  cases h : oneColon t with
  | none => exact ⟨fun l => h2.1 (l.2 fun ⟨a, b, e⟩ => by rw [oneColon_some.2 e] at h; cases h), fun l => ⟨fun a b e1 e2 e3 => (by rw [oneColon_some.2 ⟨e1, e2, e3⟩] at h; cases h), fun _ => h2.2 l⟩⟩
  | some x => obtain ⟨a, b⟩ := x; have e := oneColon_some.1 h; exact ⟨fun l => (h1 a b).1 (l.1 a b e.1 e.2.1 e.2.2), fun l => ⟨fun a' b' e1 e2 e3 => (by rw [oneColon_some.2 ⟨e1, e2, e3⟩] at h; cases h; exact (h1 a b).2 l), fun n => absurd ⟨a, b, e⟩ n⟩⟩
def connectEnd (o : V) (host : T) (port : V) : M V := do
  let _ ← call "sys.audit" [st "smtplib.connect", o, .str host, port]
  let f ← readP o "_get_socket"; let v ← callV f [.str host, port, ← readP o "timeout"]
  let _ ← setV o "sock" v; let _ ← setV o "file" .none
  let (c, m) ← replyM (← meth o "getreply")
  debugR o "connect:" m
  return V.list [.int c, m]
def connectTo (o : V) (host : T) (port : V) : M V := do
  let _ ← setV o "_host" (.str host)
  if (← truthM port) = false then do connectEnd o host (← readP o "default_port") else connectEnd o host port
def connectPort (o : V) (host : T) (port : V) : M V := do
  if (← truthM port) = false then (match oneColon host with
    | some (h, p) => do let p ← tryX (call "int" [.str p]) ["ValueError"] fun _ => raise (builtinX "OSError" [] (cs "nonnumeric port")); connectTo o h p
    | none => connectTo o host port)
  else connectTo o host port
def connectM (o : V) (host : T) (port src : V) : M V := do if (← truthM src) = true then do let _ ← setV o "source_address" src; connectPort o host port else connectPort o host port
def ConnectEnd (o : V) (host : T) (port : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sys.audit" [.str (cs "smtplib.connect"), o, .str host, port] s) y fun _ s => ReadP o "_get_socket" w s y fun f s => ReadP o "timeout" w s y fun t s => Called f [.str host, port, t] [] w s y fun v s =>
  Put o "sock" v w s y fun s => Put o "file" .none w s y fun s => Meth o "getreply" [] w s y fun r s => Reply r s y fun c m => DebugR o "connect:" m w s y fun s => y = (.ok (V.list [.int c, m]), s)
theorem connectEnd_iff {o h p w s y} : ConnectEnd o h p w s y ↔ y = connectEnd o h p w s := by unfold ConnectEnd connectEnd; sl
def ConnectTo (o : V) (host : T) (port : V) (w : World) (s : S) (y : R V) : Prop := Put o "_host" (.str host) w s y fun s => Truth port w s y fun b s => (b = false → ReadP o "default_port" w s y fun p s => ConnectEnd o host p w s y) ∧ (¬b = false → ConnectEnd o host port w s y)
theorem connectTo_iff {o h p w s y} : ConnectTo o h p w s y ↔ y = connectTo o h p w s := by unfold ConnectTo connectTo; sl <;> exact connectEnd_iff
abbrev ConnArgs := V × Option T × Option V × Option V
def connectA (a : ConnArgs) : M V := connectM a.1 (dflt a.2.1 (cs "localhost")) (dflt a.2.2.1 (.int 0)) (dflt a.2.2.2 .none)
/-- For a port that is false: the host up to its colon and the number behind it, when there is just one colon; else both as they are -/
def ConnectPort (o : V) (host : T) (port : V) (w : World) (s : S) (y : R V) : Prop := Truth port w s y fun b s =>
  (b = false → OneColon host (fun h p => Or (w.ask "int" [.str p] s) ["ValueError"] y (fun _ s => y = (.error (builtinX "OSError" [] (cs "nonnumeric port")), s)) fun p s => ConnectTo o h p w s y) (ConnectTo o host port w s y)) ∧
  (¬b = false → ConnectTo o host port w s y)
theorem connectPort_iff {o h p w s y} : ConnectPort o h p w s y ↔ y = connectPort o h p w s := by
  unfold ConnectPort connectPort; simp only [bind_run, ite_run]
  refine truth_iff fun _ s => if_iff ?_ connectTo_iff
  refine (oneColon_iff (p := fun h p => (do let p ← tryX (call "int" [.str p]) ["ValueError"] fun _ => raise (builtinX "OSError" [] (cs "nonnumeric port")); connectTo o h p : M V) w s) (fun h p => ?_) connectTo_iff).trans ?_
  · sl; exact connectTo_iff
  · split <;> next e => rw [e]
def ConnectAt (a : ConnArgs) (w : World) (s : S) (y : R V) : Prop := ∀ host, Arg a.2.1 (cs "localhost") host → ∀ port, Arg a.2.2.1 (.int 0) port → ∀ src, Arg a.2.2.2 .none src →
  Truth src w s y fun b s => (b = true → Put a.1 "source_address" src w s y fun s => ConnectPort a.1 host port w s y) ∧ (¬b = true → ConnectPort a.1 host port w s y)
theorem connect_iff {a w s y} : ConnectAt a w s y ↔ y = connectA a w s := by
  unfold ConnectAt connectA; repeat rw [one_iff fun _ => arg_iff]
  unfold connectM; sl <;> exact connectPort_iff

/-! ### send, putcmd, docmd (:355-385, :436-439) -/
def sendOut (o b : V) : M V := do
  let _ ← call "sys.audit" [st "smtplib.send", o, b]
  tryX (do let _ ← meth (← readP o "sock") "sendall" [b]; return .none) ["OSError"] fun _ => do let _ ← meth o "close"; raise (gone (cs "Server not connected"))
def SendOut (o b : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sys.audit" [.str (cs "smtplib.send"), o, b] s) y fun _ s =>
  Attempt (fun r => ReadP o "sock" w s r fun k s => Meth k "sendall" [b] w s r fun _ s => r = (.ok .none, s)) ["OSError"] y (fun _ s => Meth o "close" [] w s y fun _ s => y = (.error (gone (cs "Server not connected")), s)) fun v s => y = (.ok v, s)
theorem sendOut_iff {o b w s y} : SendOut o b w s y ↔ y = sendOut o b w s := by unfold SendOut sendOut; sl
/-- A text, also one of a subclass of str, is encoded. -/
def sendM (k : Kinds) (o x : V) : M V := do
  debugR o "send:" x
  if (← truthM (← readP o "sock")) = true then textOr (k.see x) (fun t => do let b ← encodeM (← readP o "command_encoding") t; sendOut o (bytesV b)) (sendOut o x) else raise (gone (cs "please run connect() first"))
def SendAt (q : Kinds) (o x : V) (w : World) (s : S) (y : R V) : Prop := DebugR o "send:" x w s y fun s => ReadP o "sock" w s y fun k s => Truth k w s y fun b s =>
  (b = true → TextOr (q.see x) (fun t => ReadP o "command_encoding" w s y fun e s => Encode e t s y fun b => SendOut o (bytesV b) w s y) (SendOut o x w s y)) ∧ (¬b = true → y = (.error (gone (cs "please run connect() first")), s))
theorem send_iff {q o x w s y} : SendAt q o x w s y ↔ y = sendM q o x w s := by unfold SendAt sendM; sl <;> exact sendOut_iff
/-- What stands for the line ends in the text of the error -/
def shownEnds (t : T) : T := t.flatMap fun c => if c = 10 then cs "\\n" else if c = 13 then cs "\\r" else [c]
def cmdX (t : T) : X := builtinX "ValueError" [] (cs "command and arguments contain prohibited newline characters: " ++ shownEnds t)
def putLine (o : V) (t : T) : M V := if 13 ∈ t ∨ 10 ∈ t then raise (cmdX t) else do let _ ← meth o "send" [.str (t ++ [13, 10])]; return .none
def putcmd (o : V) (cmd : T) (args : V) : M V := do
  if (← truthM (← eqM args (st ""))) = true then putLine o cmd else do let a ← fmtM args; putLine o (cmd ++ 32 :: a)
def PutLine (o : V) (t : T) (w : World) (s : S) (y : R V) : Prop := (13 ∈ t ∨ 10 ∈ t → y = (.error (cmdX t), s)) ∧ (¬(13 ∈ t ∨ 10 ∈ t) → Meth o "send" [.str (t ++ [13, 10])] w s y fun _ s => y = (.ok .none, s))
theorem putLine_iff {o t w s y} : PutLine o t w s y ↔ y = putLine o t w s := by unfold PutLine putLine; sl
def putcmdA (a : V × T × Option V) : M V := putcmd a.1 a.2.1 (dflt a.2.2 (st ""))
def PutcmdAt (a : V × T × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ args, Arg a.2.2 (.str []) args → Compared args (.str []) w s y fun b s => Truth b w s y fun b s =>
  (b = true → PutLine a.1 a.2.1 w s y) ∧ (¬b = true → Fmt args w s y fun t s => PutLine a.1 (a.2.1 ++ 32 :: t) w s y)
theorem putcmd_iff {a w s y} : PutcmdAt a w s y ↔ y = putcmdA a w s := by unfold PutcmdAt putcmdA; rw [one_iff fun _ => arg_iff]; unfold putcmd; sl <;> exact putLine_iff
def docmdA (a : V × V × Option V) : M V := do let _ ← meth a.1 "putcmd" [a.2.1, dflt a.2.2 (st "")]; meth a.1 "getreply"
def DocmdAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ args, Arg a.2.2 (.str []) args → Meth a.1 "putcmd" [a.2.1, args] w s y fun _ s => Meth a.1 "getreply" [] w s y fun v s => y = (.ok v, s)
theorem docmd_iff {a w s y} : DocmdAt a w s y ↔ y = docmdA a w s := by unfold DocmdAt docmdA; rw [one_iff fun _ => arg_iff]; sl

/-! ### getreply (:387-434) -/
/-- t without the characters of p at both ends -/
def trimBy (p : Nat → Bool) (t : T) : T := ((t.dropWhile p).reverse.dropWhile p).reverse
def TrimBy (p : Nat → Bool) (t r : T) : Prop := ∃ a b, t = a ++ (r ++ b) ∧ (∀ c ∈ a, p c = true) ∧ (∀ c ∈ b, p c = true) ∧ (∀ c, r.head? = some c → p c = false) ∧ ∀ c, r.getLast? = some c → p c = false
theorem dropWhile_nil {p : Nat → Bool} {t : T} (h : ∀ c ∈ t, p c = true) : t.dropWhile p = [] := by have := (split_at p (b := []) h (by simp)).2; rwa [List.append_nil] at this
theorem trimBy_iff {p t r} : TrimBy p t r ↔ r = trimBy p t := by
  constructor
  · rintro ⟨a, b, rfl, ha, hb, h1, h2⟩
    unfold trimBy
    cases r with
    | nil => rw [List.nil_append, dropWhile_nil (fun c hc => (List.mem_append.1 hc).elim (ha c) (hb c))]; rfl
    | cons x r =>
      rw [(split_at p ha (b := x :: r ++ b) (fun c hc => by cases hc; exact h1 x rfl)).2, List.reverse_append, (split_at p (a := b.reverse) (fun c hc => hb c (List.mem_reverse.1 hc)) (fun c hc => h2 c (by rw [← List.head?_reverse]; exact hc))).2, List.reverse_reverse]
  · rintro rfl
    obtain ⟨a, m, rfl, ha, hm⟩ := split_has p t
    obtain ⟨b, r, e, hb, hr⟩ := split_has p m.reverse
    unfold trimBy; rw [(split_at p ha hm).2, e, (split_at p hb hr).2]
    have em : m = r.reverse ++ b.reverse := by rw [← List.reverse_append, ← e, List.reverse_reverse]
    refine ⟨a, b.reverse, by rw [← em], ha, fun c hc => hb c (by simpa using hc), fun c hc => ?_, fun c hc => hr c (by simpa using hc)⟩
    cases h : r.reverse with
    | nil => rw [h] at hc; cases hc
    | cons x l => rw [h] at hc; exact hm c (by rw [em, h]; exact hc)
def joinNl : List T → T | [] => [] | [a] => a | a :: l => a ++ 10 :: joinNl l
def replyWs (c : Nat) : Bool := c = 32 ∨ c = 9 ∨ c = 13 ∨ c = 10
def lostT : T := cs "Connection unexpectedly closed"
def replyEnd (o c : V) (l : List T) : M (Option (List T) ⊕ V) := do
  if (← overM (← readP o "debuglevel") 0) = true then do
    let p ← readP o "_print_debug"; let t ← strM c
    let _ ← callV p [.str (cs "reply: retcode (" ++ (t ++ (cs "); Msg: " ++ bytesText (joinNl l))))]; return .inr (V.list [c, bytesV (joinNl l)])
  else return .inr (V.list [c, bytesV (joinNl l)])
def replyStep (o : V) : Option (List T) → M (Option (List T) ⊕ V)
  | none => do if (← readP o "file") = .none then do let v ← meth (← readP o "sock") "makefile" [st "rb"]; let _ ← setV o "file" v; return .inl (some []) else return .inl (some [])
  | some l => do
    let line ← tryX (do meth (← readP o "file") "readline" [.int 8193]) ["OSError"] fun e => do let _ ← meth o "close"; raise (gone (lostT ++ (cs ": " ++ e.text)))
    let b ← bytesM line
    if b = [] then do let _ ← meth o "close"; raise (gone lostT)
    else do
      debugR o "reply:" line
      if 8192 < b.length then do let _ ← meth o "close"; raiseC "SMTPResponseException" [.int 500, st "Line too long."]
      else do
        let l := l ++ [trimBy replyWs (b.drop 4)]
        let c ← tryX (do let c ← call "int" [bytesV (b.take 3)]; return some c) ["ValueError"] fun _ => return none
        match c with | none => replyEnd o (.int (-1)) l | some c => if (b.drop 3).take 1 = [45] then return .inl (some l) else replyEnd o c l
/-- The answer: the code and the lines, with \n between them -/
def ReplyEnd (o c : V) (l : List T) (w : World) (s : S) (y : R (Option (List T) ⊕ V)) : Prop :=
  let Out : S → Prop := fun s => y = (.ok (.inr (V.list [c, bytesV (joinNl l)])), s)
  ReadP o "debuglevel" w s y fun d s => Over d 0 w s y fun b s => (b = true → ReadP o "_print_debug" w s y fun p s => Str c w s y fun t s => Called p [.str (cs "reply: retcode (" ++ (t ++ (cs "); Msg: " ++ bytesText (joinNl l))))] [] w s y fun _ s => Out s) ∧ (¬b = true → Out s)
theorem replyEnd_iff {o c l w s y} : ReplyEnd o c l w s y ↔ y = replyEnd o c l w s := by unfold ReplyEnd replyEnd; sl
/-- One line: at its end the reading goes on, for a code that int() takes and a '-' behind it, or the answer is there. -/
def ReplyAt (o : V) (w : World) (a : Option (List T)) (s : S) (y : R (Option (List T) ⊕ V)) : Prop := match a with
  | none => ReadP o "file" w s y fun f s => (f = .none → ReadP o "sock" w s y fun k s => Meth k "makefile" [.str (cs "rb")] w s y fun v s => Put o "file" v w s y fun s => y = (.ok (.inl (some [])), s)) ∧ (¬f = .none → y = (.ok (.inl (some [])), s))
  | some l => Attempt (fun r => ReadP o "file" w s r fun f s => Meth f "readline" [.int 8193] w s r fun v s => r = (.ok v, s)) ["OSError"] y (fun e s => Meth o "close" [] w s y fun _ s => y = (.error (gone (cs "Connection unexpectedly closed" ++ (cs ": " ++ e.text))), s)) fun line s =>
    IsBytes line s y fun b => (b = [] → Meth o "close" [] w s y fun _ s => y = (.error (gone (cs "Connection unexpectedly closed")), s)) ∧ (¬b = [] → DebugR o "reply:" line w s y fun s =>
      (8192 < b.length → Meth o "close" [] w s y fun _ s => RaiseC "SMTPResponseException" [.int 500, .str (cs "Line too long.")] w s y) ∧ (¬8192 < b.length → ∀ x, TrimBy replyWs (b.drop 4) x →
        Or (w.ask "int" [bytesV (b.take 3)] s) ["ValueError"] y (fun _ s => ReplyEnd o (.int (-1)) (l ++ [x]) w s y) fun c s =>
          ((b.drop 3).take 1 = [45] → y = (.ok (.inl (some (l ++ [x]))), s)) ∧ (¬(b.drop 3).take 1 = [45] → ReplyEnd o c (l ++ [x]) w s y)))
theorem reply_step_iff {o} (w a s y) : ReplyAt o w a s y ↔ y = replyStep o a w s := by
  cases a with
  | none => unfold ReplyAt replyStep; sl
  | some l =>
    unfold ReplyAt replyStep lostT; simp only [one_iff fun _ => trimBy_iff]; sl
    all_goals first | exact replyEnd_iff | skip
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl
