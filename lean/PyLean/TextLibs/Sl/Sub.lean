import PyLean.TextLibs.Sl.Send

/-! Lib/smtplib.py: SMTP_SSL and LMTP (:1012-1099), and prompt (:1105-1108) -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The arguments of SMTP_SSL, and its context -/
def sslInit (a : V × InitArgs × Option V) : M V := do
  let ctx ← (do if dflt a.2.2 .none = .none then call "ssl._create_stdlib_context" else return dflt a.2.2 .none : M V)
  let _ ← setV a.1 "context" ctx; let _ ← smtpInitA (a.1, a.2.1); return .none
/-- What `SMTP.__init__` does with the same arguments, behind the setting of self.context -/
def SslInitAt (a : V × InitArgs × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ ctx, Arg a.2.2 .none ctx →
  let Go : V → S → Prop := fun ctx s => Put a.1 "context" ctx w s y fun s => ∀ r, SmtpInitAt (a.1, a.2.1) w s r → On r y fun _ s => y = (.ok .none, s)
  (ctx = .none → On (w.ask "ssl._create_stdlib_context" [] s) y Go) ∧ (¬ctx = .none → Go ctx s)
theorem sslInit_iff {a w s y} : SslInitAt a w s y ↔ y = sslInit a w s := by
  unfold SslInitAt sslInit; rw [one_iff fun _ => arg_iff]; simp only [one_iff fun _ => smtpInit_iff]; sl
def sslSocket (a : V × V × V × V) : M V := do
  let (o, host, port, t) := a
  debugM o [st "connect:", V.list [host, port]]
  let k ← getSocket o host port t
  let c ← readP o "context"; let p ← readP c "wrap_socket"; let h ← readP o "_host"
  callV p [k] [(cs "server_hostname", h)]
def SslSocketAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := Debug a.1 [.str (cs "connect:"), V.list [a.2.1, a.2.2.1]] w s y fun s => ∀ r, GetSocketAt a.1 a.2.1 a.2.2.1 a.2.2.2 w s r → On r y fun k s =>
  ReadP a.1 "context" w s y fun c s => ReadP c "wrap_socket" w s y fun p s => ReadP a.1 "_host" w s y fun h s => Called p [k] [(cs "server_hostname", h)] w s y fun v s => y = (.ok v, s)
theorem called_last {f a kw w s} {y : R V} : (Called f a kw w s y fun v s => y = (.ok v, s)) ↔ y = callV f a kw w s := (called_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
theorem sslSocket_iff {a w s y} : SslSocketAt a w s y ↔ y = sslSocket a w s := by
  unfold SslSocketAt sslSocket; simp only [one_iff fun _ => getSocket_iff]; sl0
  refine debug_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_last
/-- The port is 2003 when none is given. -/
def lmtpInit (a : V × InitArgs) : M V := do let _ ← smtpInitA (a.1, { a.2 with port := some (dflt a.2.port (.int 2003)) }); return .none
def LmtpInitAt (a : V × InitArgs) (w : World) (s : S) (y : R V) : Prop := ∀ port, Arg a.2.port (.int 2003) port → ∀ r, SmtpInitAt (a.1, { a.2 with port := some port }) w s r → On r y fun _ s => y = (.ok .none, s)
theorem lmtpInit_iff {a w s y} : LmtpInitAt a w s y ↔ y = lmtpInit a w s := by
  unfold LmtpInitAt lmtpInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => smtpInit_iff]; sl
/-- The connection to a Unix socket: self.sock is read again for each use of it. -/
def unixTry (o : V) (host : T) : M V := do
  let k ← call "socket.socket" [cls "socket.AF_UNIX", cls "socket.SOCK_STREAM"]; let _ ← setV o "sock" k
  let rest : M V := do let _ ← setV o "file" .none; let k ← readP o "sock"; let _ ← meth k "connect" [.str host]; return .none
  if (← readP o "timeout") ≠ .meth (cs "socket._GLOBAL_DEFAULT_TIMEOUT") then do let k ← readP o "sock"; let p ← readP k "settimeout"; let t ← readP o "timeout"; let _ ← callV p [t]; rest else rest
def UnixTry (o : V) (host : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "socket.socket" [.meth (cs "socket.AF_UNIX"), .meth (cs "socket.SOCK_STREAM")] s) y fun k s => Put o "sock" k w s y fun s =>
  let Rest : S → Prop := fun s => Put o "file" .none w s y fun s => ReadP o "sock" w s y fun k s => Meth k "connect" [.str host] w s y fun _ s => y = (.ok .none, s)
  ReadP o "timeout" w s y fun t s => (t ≠ .meth (cs "socket._GLOBAL_DEFAULT_TIMEOUT") → ReadP o "sock" w s y fun k s => ReadP k "settimeout" w s y fun p s => ReadP o "timeout" w s y fun t s => Called p [t] [] w s y fun _ s => Rest s) ∧
    (¬t ≠ .meth (cs "socket._GLOBAL_DEFAULT_TIMEOUT") → Rest s)
theorem unixTry_iff {o h w s y} : UnixTry o h w s y ↔ y = unixTry o h w s := by unfold UnixTry unixTry; sl
/-- The OSError itself is raised again, behind the closing of the socket. -/
def unixFail (o : V) (host : T) (e : X) : M V := do
  debugM o [st "connect fail:", .str host]
  if (← truthM (← readP o "sock")) = true then do let k ← readP o "sock"; let _ ← meth k "close"; let _ ← setV o "sock" .none; raise e else do let _ ← setV o "sock" .none; raise e
def UnixFail (o : V) (host : T) (e : X) (w : World) (s : S) (y : R V) : Prop := Debug o [.str (cs "connect fail:"), .str host] w s y fun s => ReadP o "sock" w s y fun k s => Truth k w s y fun b s =>
  (b = true → ReadP o "sock" w s y fun k s => Meth k "close" [] w s y fun _ s => Put o "sock" .none w s y fun s => y = (.error e, s)) ∧ (¬b = true → Put o "sock" .none w s y fun s => y = (.error e, s))
theorem unixFail_iff {o h e w s y} : UnixFail o h e w s y ↔ y = unixFail o h e w s := by unfold UnixFail unixFail; sl
def noCharX : X := builtinX "IndexError" ["LookupError"] (cs "string index out of range")
def lmtpUnix (o : V) (host : T) : M V := timed2 o do
  match ← tryE (unixTry o host) ["OSError"] with
  | .inl e => unixFail o host e
  | .inr _ => do let (c, m) ← replyM (← meth o "getreply"); debugM o [st "connect:", m]; return pair c m
where timed2 (o : V) (m : M V) : M V := do if (← readP o "timeout") ≠ .none then do if (← truthM (← readP o "timeout")) = false then raise blockX else m else m
def LmtpUnix (o : V) (host : T) (w : World) (s : S) (y : R V) : Prop :=
  let Go : S → Prop := fun s => Attempt (UnixTry o host w s) ["OSError"] y (fun e s => UnixFail o host e w s y) fun _ s => Meth o "getreply" [] w s y fun r s => Reply r s y fun c m => Debug o [.str (cs "connect:"), m] w s y fun s => y = (.ok (V.list [.int c, m]), s)
  ReadP o "timeout" w s y fun t s => (t ≠ .none → ReadP o "timeout" w s y fun t s => Truth t w s y fun b s => (b = false → y = (.error (builtinX "ValueError" [] (cs "Non-blocking socket (timeout=0) is not supported")), s)) ∧ (¬b = false → Go s)) ∧ (¬t ≠ .none → Go s)
theorem lmtpUnix_iff {o h w s y} : LmtpUnix o h w s y ↔ y = lmtpUnix o h w s := by
  unfold LmtpUnix lmtpUnix lmtpUnix.timed2 blockX
  have go : ∀ s, (Attempt (UnixTry o h w s) ["OSError"] y (fun e s => UnixFail o h e w s y) fun _ s => Meth o "getreply" [] w s y fun r s => Reply r s y fun c m => Debug o [.str (cs "connect:"), m] w s y fun s => y = (.ok (V.list [.int c, m]), s)) ↔
      y = (do match ← tryE (unixTry o h) ["OSError"] with
        | .inl e => unixFail o h e
        | .inr _ => do let (c, m) ← replyM (← meth o "getreply"); debugM o [st "connect:", m]; return pair c m : M V) w s := fun s => by
    rw [bind_run, tryE_run]; refine attempt_iff (fun _ => unixTry_iff) (fun _ _ => unixFail_iff) fun _ _ => ?_; sl
  simp only [bind_run (m := readP o "timeout"), ite_run]
  refine readP_iff fun _ _ => if_iff (readP_iff fun _ _ => ?_) (go _)
  rw [bind_run]; refine truth_iff fun _ _ => ?_
  rw [ite_run]; exact if_iff Iff.rfl (go _)
/-- A host that begins with / is a Unix socket; for another one it is `SMTP.connect`. -/
def lmtpConnect (a : ConnArgs) : M V := match dflt a.2.1 (cs "localhost") with
  | [] => raise noCharX
  | c :: r => if c ≠ 47 then connectM a.1 (c :: r) (dflt a.2.2.1 (.int 0)) (dflt a.2.2.2 .none) else lmtpUnix a.1 (c :: r)
def LmtpConnectAt (a : ConnArgs) (w : World) (s : S) (y : R V) : Prop := ∀ host, Arg a.2.1 (cs "localhost") host → (host = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "string index out of range")), s)) ∧
  ∀ c r, host = c :: r → (c ≠ 47 → ConnectAt a w s y) ∧ (¬c ≠ 47 → LmtpUnix a.1 host w s y)
theorem lmtpConnect_iff {a w s y} : LmtpConnectAt a w s y ↔ y = lmtpConnect a w s := by
  unfold LmtpConnectAt lmtpConnect; rw [one_iff fun _ => arg_iff]
  simp only [connect_iff]; unfold connectA
  cases dflt a.2.1 (cs "localhost") with
  | nil => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ _ q => by cases q⟩⟩
  | cons c r =>
    refine Iff.trans ⟨fun l => l.2 c r rfl, fun l => ⟨fun q => (by cases q), fun _ _ q => by cases q; exact l⟩⟩ ?_
    dsimp only; rw [ite_run]; exact if_iff Iff.rfl lmtpUnix_iff
/-- The function `prompt` of the script part of the module -/
def promptM (p : V) : M V := do
  let _ ← call "sys.stdout.write" [← plusM p (st ": ")]; let _ ← call "sys.stdout.flush"
  let l ← call "sys.stdin.readline"; textOr l (fun t => return .str (strip t)) (meth l "strip")
def PromptAt (p : V) (w : World) (s : S) (y : R V) : Prop := Plus p (.str (cs ": ")) w s y fun t s => On (w.ask "sys.stdout.write" [t] s) y fun _ s => On (w.ask "sys.stdout.flush" [] s) y fun _ s => On (w.ask "sys.stdin.readline" [] s) y fun l s =>
  TextOr l (fun t => ∀ u, Trim t u → y = (.ok (.str u), s)) (Meth l "strip" [] w s y fun v s => y = (.ok v, s))
theorem prompt_iff {p w s y} : PromptAt p w s y ↔ y = promptM p w s := by unfold PromptAt promptM; simp only [one_iff fun _ => trim_iff]; sl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl
