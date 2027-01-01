import PyLean.TextLibs.Aio.SslWrap

/-! Lib/asyncio/sslproto.py, CPython 3.15.2: the state of SSLProtocol, its buffers, limits and waiter (:263-383, 429-436, 488-532, 831-922), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### The members of the two Enums -/
def zsFree : V := cls "SSLProtocolState.UNWRAPPED"
def zsShake : V := cls "SSLProtocolState.DO_HANDSHAKE"
def zsWrap : V := cls "SSLProtocolState.WRAPPED"
def zsFlush : V := cls "SSLProtocolState.FLUSHING"
def zsShut : V := cls "SSLProtocolState.SHUTDOWN"
def zaInit : V := cls "AppProtocolState.STATE_INIT"
def zaMade : V := cls "AppProtocolState.STATE_CON_MADE"
def zaEof : V := cls "AppProtocolState.STATE_EOF"
def zaLost : V := cls "AppProtocolState.STATE_CON_LOST"
/-- `v == m`, as a truth value, for a member m of an Enum: these have no == of their own, so m is equal to itself only, and an object v is asked. -/
def isM (v m : V) : M Bool := match v with | .obj n => (do truthM (← call "==" [.obj n, m])) | v => return decide (v = m)
def IsM {β : Type} (v m : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (∀ n, v = .obj n → On (w.ask "==" [v, m] s) y fun r s => Truth r w s y K) ∧ ((∀ n, v ≠ .obj n) → (v = m → K true s) ∧ (v ≠ m → K false s))
theorem isM_iff {β : Type} {v m w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : IsM v m w s y K ↔ y = Then (isM v m w s) k := by
  have o : ∀ u : V, (∀ n, u ≠ .obj n) → (IsM u m w s y K ↔ y = k (decide (u = m)) s) := fun u hu => by
    unfold IsM; rw [← h]; by_cases e : u = m
    · rw [decide_eq_true e]; exact ⟨fun g => (g.2 hu).1 e, fun g => ⟨fun n q => absurd q (hu n), fun _ => ⟨fun _ => g, fun q => absurd e q⟩⟩⟩
    · rw [decide_eq_false e]; exact ⟨fun g => (g.2 hu).2 e, fun g => ⟨fun n q => absurd q (hu n), fun _ => ⟨fun q => absurd q e, fun _ => g⟩⟩⟩
  cases v with
  | obj n => exact Iff.trans ⟨fun g => g.1 n rfl, fun g => ⟨fun _ _ => g, fun q => absurd rfl (q n)⟩⟩ (by unfold isM; dsimp only; rw [bind_run, then_then]; exact on_iff fun _ _ => truth_iff h)
  | _ => exact o _ (fun n q => by cases q)
/-- `v != m` in the same way -/
def notM (v m : V) : M Bool := match v with | .obj n => (do truthM (← call "!=" [.obj n, m])) | v => return decide (v ≠ m)
def NotM {β : Type} (v m : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (∀ n, v = .obj n → On (w.ask "!=" [v, m] s) y fun r s => Truth r w s y K) ∧ ((∀ n, v ≠ .obj n) → (v ≠ m → K true s) ∧ (v = m → K false s))
theorem notM_iff {β : Type} {v m w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : NotM v m w s y K ↔ y = Then (notM v m w s) k := by
  have o : ∀ u : V, (∀ n, u ≠ .obj n) → (NotM u m w s y K ↔ y = k (decide (u ≠ m)) s) := fun u hu => by
    unfold NotM; rw [← h]; by_cases e : u = m
    · rw [decide_eq_false (fun q => q e)]; exact ⟨fun g => (g.2 hu).2 e, fun g => ⟨fun n q => absurd q (hu n), fun _ => ⟨fun q => absurd e q, fun _ => g⟩⟩⟩
    · rw [decide_eq_true e]; exact ⟨fun g => (g.2 hu).1 e, fun g => ⟨fun n q => absurd q (hu n), fun _ => ⟨fun _ => g, fun q => absurd q e⟩⟩⟩
  cases v with
  | obj n => exact Iff.trans ⟨fun g => g.1 n rfl, fun g => ⟨fun _ _ => g, fun q => absurd rfl (q n)⟩⟩ (by unfold notM; dsimp only; rw [bind_run, then_then]; exact on_iff fun _ _ => truth_iff h)
  | _ => exact o _ (fun n q => by cases q)
/-- The name of a member of one of the two Enums, with that of its class -/
def stateName (v : V) : Option T := if v ∈ [zsFree, zsShake, zsWrap, zsFlush, zsShut, zaInit, zaMade, zaEof, zaLost] then (match v with | .meth n => some n | _ => none) else none
/-- format() of a state: a member gives its class and its name. -/
def zsText (v : V) : L T := optL (stateName v) (fun n => (return n)) (lift (fmtA v) >>= fun t => return t)
def ZsText (v : V) (w : World) (s : S) (y : R T) : Prop := (∀ n, (stateName v) = some n → y = (.ok (n), s)) ∧ ((stateName v) = none → FmtA v w s y fun t s => y = (.ok (t), s))
theorem zsText_iff {v w s y} : ZsText v w s y ↔ Gives (zsText v) w s y := by
  unfold ZsText zsText; exact optL_iff (fun _ => gives_pure) (step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure)
/-- `self._state == m` -/
def zsIs (o m : V) : L Bool := do let v ← rd o "_state"; lift (isM v m) >>= fun b => return b
def ZsIs (o m : V) (w : World) (s : S) (y : R Bool) : Prop := ReadP o "_state" w s y fun v s => IsM v m w s y fun b s => y = (.ok (b), s)
theorem zsIs_iff {o m w s y} : ZsIs o m w s y ↔ Gives (zsIs o m) w s y := by
  unfold ZsIs zsIs; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => isM_iff h) fun _ _ => gives_pure
/-- `self._app_state == m` -/
def zaIs (o m : V) : L Bool := do let v ← rd o "_app_state"; lift (isM v m) >>= fun b => return b
def ZaIs (o m : V) (w : World) (s : S) (y : R Bool) : Prop := ReadP o "_app_state" w s y fun v s => IsM v m w s y fun b s => y = (.ok (b), s)
theorem zaIs_iff {o m w s y} : ZaIs o m w s y ↔ Gives (zaIs o m) w s y := by
  unfold ZaIs zaIs; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => isM_iff h) fun _ _ => gives_pure
/-- `self._state == m and new_state == n`; v is new_state. -/
def zsStep (o m v n : V) : L Bool := do let b ← zsIs o m; if b = true then lift (isM v n) >>= fun b => return b else return false
def ZsStep (o m v n : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (ZsIs o m w s) y fun b s => (b = true → IsM v n w s y fun b s => y = (.ok (b), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem zsStep_iff {o m v n w s y} : ZsStep o m v n w s y ↔ Gives (zsStep o m v n) w s y := by
  unfold ZsStep zsStep; exact behind_iff (fun _ => zsIs_iff) fun _ _ => gives_if (step_iff (fun _ h => isM_iff h) fun _ _ => gives_pure) (gives_pure)
/-- Is the step to the state v allowed (:497-525)? -/
def zsMay (o v : V) : L Bool := do let b ← lift (isM v zsFree); if b = true then return true else do let b ← zsStep o zsFree v zsShake; if b = true then return true else do let b ← zsStep o zsShake v zsWrap; if b = true then return true else do let b ← zsStep o zsWrap v zsFlush; if b = true then return true else zsStep o zsFlush v zsShut >>= fun b => return b
def ZsMay (o v : V) (w : World) (s : S) (y : R Bool) : Prop := IsM v zsFree w s y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Behind (ZsStep o zsFree v zsShake w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Behind (ZsStep o zsShake v zsWrap w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Behind (ZsStep o zsWrap v zsFlush w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Behind (ZsStep o zsFlush v zsShut w s) y fun b s => y = (.ok (b), s)))))
theorem zsMay_iff {o v w s y} : ZsMay o v w s y ↔ Gives (zsMay o v) w s y := by
  unfold ZsMay zsMay; exact step_iff (fun _ h => isM_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => zsStep_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => zsStep_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => zsStep_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => zsStep_iff) fun _ _ => gives_pure))))
/-- _set_state(new_state) (:496-532) -/
def zsSet (a : V × V) : L V := do let b ← zsMay a.1 a.2; if b = true then do let _ ← sets a.1 "_state" a.2; return .none else do let v ← rd a.1 "_state"; let t ← zsText v; let u ← zsText a.2; fail (builtinX "RuntimeError" [] (cs "cannot switch state from " ++ (t ++ (cs " to " ++ u))))
def ZsSet (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (ZsMay a.1 a.2 w s) y fun b s => (b = true → Put a.1 "_state" a.2 w s y fun s => y = (.ok (.none), s)) ∧ (¬b = true → ReadP a.1 "_state" w s y fun v s => Behind (ZsText v w s) y fun t s => Behind (ZsText a.2 w s) y fun u s => y = (.error (builtinX "RuntimeError" [] (cs "cannot switch state from " ++ (t ++ (cs " to " ++ u)))), s))
theorem zsSet_iff {a w s y} : ZsSet a w s y ↔ Gives (zsSet a) w s y := by
  unfold ZsSet zsSet; exact behind_iff (fun _ => zsMay_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => zsText_iff) fun _ _ => behind_iff (fun _ => zsText_iff) fun _ _ => gives_raise)
/-! ### SSLProtocol.__init__ -/
/-- A timeout: d for None, and a ValueError for what is not positive (:281-292) -/
def zpTime (n : String) (v d : V) : L V := do if v = .none then return d else do let b ← lift (loM v (.int 0)); let b ← lift (truthM b); if b = true then do let t ← lift (fmtA v); fail (builtinX "ValueError" [] (cs n ++ (cs " should be a positive number, got " ++ t))) else return v
def ZpTime (n : String) (v d : V) (w : World) (s : S) (y : R V) : Prop := (v = .none → y = (.ok (d), s)) ∧ (¬v = .none → LoM v (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → FmtA v w s y fun t s => y = (.error (builtinX "ValueError" [] (cs n ++ (cs " should be a positive number, got " ++ t))), s)) ∧ (¬b = true → y = (.ok (v), s)))
theorem zpTime_iff {n v d w s y} : ZpTime n v d w s y ↔ Gives (zpTime n v d) w s y := by
  unfold ZpTime zpTime; exact gives_if (gives_pure) (step_iff (fun _ h => loM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise) (gives_pure))
/-- `server_hostname if server_hostname and not server_side else None` (:299-302) -/
def zpHost (h sd : V) : L V := do let b ← lift (truthM h); if b = true then do let b ← lift (truthM sd); return if b = true then .none else h else return .none
def ZpHost (h sd : V) (w : World) (s : S) (y : R V) : Prop := Truth h w s y fun b s => (b = true → Truth sd w s y fun b s => y = (.ok (if b = true then .none else h), s)) ∧ (¬b = true → y = (.ok (.none), s))
theorem zpHost_iff {h sd w s y} : ZpHost h sd w s y ↔ Gives (zpHost h sd) w s y := by
  unfold ZpHost zpHost; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
structure ZpInitBy where
  has : Bool
  self : V
  loop : V
  protocol : V
  context : V
  waiter : V
  side : Option V
  host : Option V
  tell : Option V
  shake : Option V
  shut : Option V
/-- `self._ssl_buffer = bytearray(n)`, and a memoryview of it (:278-279, :434-435) -/
def zpBuffer (o n : V) : L Unit := do let q ← fn "bytearray" [n] []; let _ ← sets o "_ssl_buffer" q; let q ← rd o "_ssl_buffer"; let q ← fn "memoryview" [q] []; let _ ← sets o "_ssl_buffer_view" q; return ()
def ZpBuffer (o n : V) (w : World) (s : S) (y : R Unit) : Prop := On (w.ask "bytearray" [n] s []) y fun q s => Put o "_ssl_buffer" q w s y fun s => ReadP o "_ssl_buffer" w s y fun q s => On (w.ask "memoryview" [q] s []) y fun q s => Put o "_ssl_buffer_view" q w s y fun s => y = (.ok (()), s)
theorem zpBuffer_iff {o n w s y} : ZpBuffer o n w s y ↔ Gives (zpBuffer o n) w s y := by
  unfold ZpBuffer zpBuffer; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- The context that is given, or a new one (:294-296) -/
def zpPick (c sd h : V) : L V := do let b ← lift (truthM c); if b = true then return c else ztContext (sd, h)
def ZpPick (c sd h : V) (w : World) (s : S) (y : R V) : Prop := Truth c w s y fun b s => (b = true → y = (.ok (c), s)) ∧ (¬b = true → ZtContext (sd, h) w s y)
theorem zpPick_iff {c sd h w s y} : ZpPick c sd h w s y ↔ Gives (zpPick c sd h) w s y := by
  unfold ZpPick zpPick; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (ztContext_iff)
/-- Flow control (:336-351) -/
def zpFlow (o : V) : L V := do let _ ← sets o "_ssl_writing_paused" (.bool false); let _ ← sets o "_app_reading_paused" (.bool false); let _ ← sets o "_ssl_reading_paused" (.bool false); let _ ← sets o "_incoming_high_water" (.int 0); let _ ← sets o "_incoming_low_water" (.int 0); let _ ← me o "_set_read_buffer_limits" [] []; let _ ← sets o "_eof_received" (.bool false); let _ ← sets o "_app_writing_paused" (.bool false); let _ ← sets o "_outgoing_high_water" (.int 0); let _ ← sets o "_outgoing_low_water" (.int 0); let _ ← me o "_set_write_buffer_limits" [] []; let _ ← me o "_get_app_transport" [] []; return .none
def ZpFlow (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_ssl_writing_paused" (.bool false) w s y fun s => Put o "_app_reading_paused" (.bool false) w s y fun s => Put o "_ssl_reading_paused" (.bool false) w s y fun s => Put o "_incoming_high_water" (.int 0) w s y fun s => Put o "_incoming_low_water" (.int 0) w s y fun s => MethK o "_set_read_buffer_limits" [] [] w s y fun _ s => Put o "_eof_received" (.bool false) w s y fun s => Put o "_app_writing_paused" (.bool false) w s y fun s => Put o "_outgoing_high_water" (.int 0) w s y fun s => Put o "_outgoing_low_water" (.int 0) w s y fun s => MethK o "_set_write_buffer_limits" [] [] w s y fun _ s => MethK o "_get_app_transport" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem zpFlow_iff {o w s y} : ZpFlow o w s y ↔ Gives (zpFlow o) w s y := by
  unfold ZpFlow zpFlow; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- The two MemoryBIOs, the state and the SSLObject (:322-333); t is call_connection_made. -/
def zpBio (o t : V) : L V := do let q ← fn "ssl.MemoryBIO" [] []; let _ ← sets o "_incoming" q; let q ← fn "ssl.MemoryBIO" [] []; let _ ← sets o "_outgoing" q; let _ ← sets o "_state" zsFree; let _ ← sets o "_conn_lost" (.int 0); let b ← lift (truthM t); let _ ← sets o "_app_state" (if b = true then zaInit else zaMade); let c ← rd o "_sslcontext"; let f ← rd c "wrap_bio"; let i ← rd o "_incoming"; let j ← rd o "_outgoing"; let sd ← rd o "_server_side"; let h ← rd o "_server_hostname"; let q ← app f [i,j] [(cs "server_side",sd),(cs "server_hostname",h)]; let _ ← sets o "_sslobj" q; zpFlow o
def ZpBio (o t : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "ssl.MemoryBIO" [] s []) y fun q s => Put o "_incoming" q w s y fun s => On (w.ask "ssl.MemoryBIO" [] s []) y fun q s => Put o "_outgoing" q w s y fun s => Put o "_state" zsFree w s y fun s => Put o "_conn_lost" (.int 0) w s y fun s => Truth t w s y fun b s => Put o "_app_state" (if b = true then zaInit else zaMade) w s y fun s => ReadP o "_sslcontext" w s y fun c s => ReadP c "wrap_bio" w s y fun f s => ReadP o "_incoming" w s y fun i s => ReadP o "_outgoing" w s y fun j s => ReadP o "_server_side" w s y fun sd s => ReadP o "_server_hostname" w s y fun h s => Called f [i,j] [(cs "server_side",sd),(cs "server_hostname",h)] w s y fun q s => Put o "_sslobj" q w s y fun s => ZpFlow o w s y
theorem zpBio_iff {o t w s y} : ZpBio o t w s y ↔ Gives (zpBio o t) w s y := by
  unfold ZpBio zpBio; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => zpFlow_iff
/-- __init__(loop, app_protocol, sslcontext, waiter, server_side=False, server_hostname=None, call_connection_made=True, ssl_handshake_timeout=None, ssl_shutdown_timeout=None) (:270-351); `has`: is there a module ssl? -/
def zpInit (a : ZpInitBy) : L V := do let sd := dflt a.side (.bool false); let h := dflt a.host .none; let t := dflt a.tell (.bool true); let i := dflt a.shake .none; let j := dflt a.shut .none; if a.has = true then do let m ← rd a.self "max_size"; let _ ← zpBuffer a.self m; let i ← zpTime "ssl_handshake_timeout" i shakeV; let j ← zpTime "ssl_shutdown_timeout" j shutV; let c ← zpPick a.context sd h; let _ ← sets a.self "_server_side" sd; let h ← zpHost h sd; let _ ← sets a.self "_server_hostname" h; let _ ← sets a.self "_sslcontext" c; let d ← lift (newM 0 (.dict (V.list [V.list [st "sslcontext", c]]))); let _ ← sets a.self "_extra" d; let q ← fn "collections.deque" [] []; let _ ← sets a.self "_write_backlog" q; let _ ← sets a.self "_write_buffer_size" (.int 0); let _ ← sets a.self "_waiter" a.waiter; let _ ← sets a.self "_loop" a.loop; let _ ← me a.self "_set_app_protocol" [a.protocol] []; let _ ← sets a.self "_app_transport" .none; let _ ← sets a.self "_app_transport_created" (.bool false); let _ ← sets a.self "_transport" .none; let _ ← sets a.self "_ssl_handshake_timeout" i; let _ ← sets a.self "_ssl_shutdown_timeout" j; zpBio a.self t else fail (builtinX "RuntimeError" [] (cs "stdlib ssl module not available"))
def ZpInit (a : ZpInitBy) (w : World) (s : S) (y : R V) : Prop := ∀ sd, Arg a.side (.bool false) sd → ∀ h, Arg a.host .none h → ∀ t, Arg a.tell (.bool true) t → ∀ i, Arg a.shake .none i → ∀ j, Arg a.shut .none j → (a.has = true → ReadP a.self "max_size" w s y fun m s => Behind (ZpBuffer a.self m w s) y fun _ s => Behind (ZpTime "ssl_handshake_timeout" i shakeV w s) y fun i s => Behind (ZpTime "ssl_shutdown_timeout" j shutV w s) y fun j s => Behind (ZpPick a.context sd h w s) y fun c s => Put a.self "_server_side" sd w s y fun s => Behind (ZpHost h sd w s) y fun h s => Put a.self "_server_hostname" h w s y fun s => Put a.self "_sslcontext" c w s y fun s => NewD (.dict (V.list [V.list [st "sslcontext", c]])) s y fun d s => Put a.self "_extra" d w s y fun s => On (w.ask "collections.deque" [] s []) y fun q s => Put a.self "_write_backlog" q w s y fun s => Put a.self "_write_buffer_size" (.int 0) w s y fun s => Put a.self "_waiter" a.waiter w s y fun s => Put a.self "_loop" a.loop w s y fun s => MethK a.self "_set_app_protocol" [a.protocol] [] w s y fun _ s => Put a.self "_app_transport" .none w s y fun s => Put a.self "_app_transport_created" (.bool false) w s y fun s => Put a.self "_transport" .none w s y fun s => Put a.self "_ssl_handshake_timeout" i w s y fun s => Put a.self "_ssl_shutdown_timeout" j w s y fun s => ZpBio a.self t w s y) ∧ (¬a.has = true → y = (.error (builtinX "RuntimeError" [] (cs "stdlib ssl module not available")), s))
theorem zpInit_iff {a w s y} : ZpInit a w s y ↔ Gives (zpInit a) w s y := by
  unfold ZpInit zpInit; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => zpBuffer_iff) fun _ _ => behind_iff (fun _ => zpTime_iff) fun _ _ => behind_iff (fun _ => zpTime_iff) fun _ _ => behind_iff (fun _ => zpPick_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => zpHost_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => zpBio_iff) (gives_raise))))))
/-- `hasattr(app_protocol, 'get_buffer') and isinstance(app_protocol, protocols.BufferedProtocol)` -/
def zpBuffered (p : V) : L Bool := do let b ← askF "hasattr" [p,st "get_buffer"] []; if b = true then askF "isinstance" [p,cls "protocols.BufferedProtocol"] [] >>= fun b => return b else return false
def ZpBuffered (p : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (AskF "hasattr" [p,st "get_buffer"] [] w s) y fun b s => (b = true → Behind (AskF "isinstance" [p,cls "protocols.BufferedProtocol"] [] w s) y fun b s => y = (.ok (b), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem zpBuffered_iff {p w s y} : ZpBuffered p w s y ↔ Gives (zpBuffered p) w s y := by
  unfold ZpBuffered zpBuffered; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) (gives_pure)
/-- _set_app_protocol(app_protocol) (:353-362) -/
def zpSetApp (a : V × V) : L V := do let _ ← sets a.1 "_app_protocol" a.2; let b ← zpBuffered a.2; if b = true then do let f ← rd a.2 "get_buffer"; let _ ← sets a.1 "_app_protocol_get_buffer" f; let f ← rd a.2 "buffer_updated"; let _ ← sets a.1 "_app_protocol_buffer_updated" f; let _ ← sets a.1 "_app_protocol_is_buffer" (.bool true); return .none else do let _ ← sets a.1 "_app_protocol_is_buffer" (.bool false); return .none
def ZpSetApp (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_app_protocol" a.2 w s y fun s => Behind (ZpBuffered a.2 w s) y fun b s => (b = true → ReadP a.2 "get_buffer" w s y fun f s => Put a.1 "_app_protocol_get_buffer" f w s y fun s => ReadP a.2 "buffer_updated" w s y fun f s => Put a.1 "_app_protocol_buffer_updated" f w s y fun s => Put a.1 "_app_protocol_is_buffer" (.bool true) w s y fun s => y = (.ok (.none), s)) ∧ (¬b = true → Put a.1 "_app_protocol_is_buffer" (.bool false) w s y fun s => y = (.ok (.none), s))
theorem zpSetApp_iff {a w s y} : ZpSetApp a w s y ↔ Gives (zpSetApp a) w s y := by
  unfold ZpSetApp zpSetApp; exact step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => zpBuffered_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- _wakeup_waiter(exc=None) (:364-372) -/
def zpWake (a : V × Option V) : L V := do let e := dflt a.2 .none; let q ← rd a.1 "_waiter"; if q = .none then return .none else do let q ← rd a.1 "_waiter"; let c ← askB q "cancelled" [] []; let _ ← whenL (!c) (do let q ← rd a.1 "_waiter"; let _ ← me q (if e = .none then "set_result" else "set_exception") [e] []; return ()); let _ ← sets a.1 "_waiter" .none; return .none
def ZpWake (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2 .none e → ReadP a.1 "_waiter" w s y fun q s => (q = .none → y = (.ok (.none), s)) ∧ (¬q = .none → ReadP a.1 "_waiter" w s y fun q s => Behind (AskB q "cancelled" [] [] w s) y fun c s => Behind (WhenL (!c) (fun s z' => ReadP a.1 "_waiter" w s z' fun q s => MethK q (if e = .none then "set_result" else "set_exception") [e] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Put a.1 "_waiter" .none w s y fun s => y = (.ok (.none), s))
theorem zpWake_iff {a w s y} : ZpWake a w s y ↔ Gives (zpWake a) w s y := by
  unfold ZpWake zpWake; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))
/-- _get_app_transport() (:374-380) -/
def zpApp (o : V) : L V := do let t ← rd o "_app_transport"; let _ ← whenL (decide (t = .none)) (do let b ← flagL o "_app_transport_created"; if b = true then fail (builtinX "RuntimeError" [] (cs "Creating _SSLProtocolTransport twice")) else do let l ← rd o "_loop"; let t ← fn "_SSLProtocolTransport" [l,o] []; let _ ← sets o "_app_transport" t; let _ ← sets o "_app_transport_created" (.bool true); return ()); rd o "_app_transport" >>= fun t => return t
def ZpApp (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_app_transport" w s y fun t s => Behind (WhenL (decide (t = .none)) (fun s z' => Behind (FlagL o "_app_transport_created" w s) z' fun b s => (b = true → z' = (.error (builtinX "RuntimeError" [] (cs "Creating _SSLProtocolTransport twice")), s)) ∧ (¬b = true → ReadP o "_loop" w s z' fun l s => On (w.ask "_SSLProtocolTransport" [l,o] s []) z' fun t s => Put o "_app_transport" t w s z' fun s => Put o "_app_transport_created" (.bool true) w s z' fun s => z' = (.ok (()), s))) s) y fun _ s => ReadP o "_app_transport" w s y fun t s => y = (.ok (t), s)
theorem zpApp_iff {o w s y} : ZpApp o w s y ↔ Gives (zpApp o) w s y := by
  unfold ZpApp zpApp; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- _is_transport_closing() (:382-383) -/
def zpClosing (o : V) : L V := do let t ← rd o "_transport"; if t = .none then return .bool false else do let t ← rd o "_transport"; me t "is_closing" [] [] >>= fun v => return v
def ZpClosing (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_transport" w s y fun t s => (t = .none → y = (.ok (.bool false), s)) ∧ (¬t = .none → ReadP o "_transport" w s y fun t s => MethK t "is_closing" [] [] w s y fun v s => y = (.ok (v), s))
theorem zpClosing_iff {o w s y} : ZpClosing o w s y ↔ Gives (zpClosing o) w s y := by
  unfold ZpClosing zpClosing; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- How many bytes are wanted (:430-432) -/
def zpWant (o n : V) : L V := do let b ← lift (loM n (.int 0)); let b ← lift (truthM b); if b = true then rd o "max_size" >>= fun m => return m else do let m ← rd o "max_size"; let b ← lift (gtZ n m); let b ← lift (truthM b); if b = true then rd o "max_size" >>= fun m => return m else return n
def ZpWant (o n : V) (w : World) (s : S) (y : R V) : Prop := LoM n (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → ReadP o "max_size" w s y fun m s => y = (.ok (m), s)) ∧ (¬b = true → ReadP o "max_size" w s y fun m s => GtZ n m w s y fun b s => Truth b w s y fun b s => (b = true → ReadP o "max_size" w s y fun m s => y = (.ok (m), s)) ∧ (¬b = true → y = (.ok (n), s)))
theorem zpWant_iff {o n w s y} : ZpWant o n w s y ↔ Gives (zpWant o n) w s y := by
  unfold ZpWant zpWant; exact step_iff (fun _ h => loM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_pure))
/-- get_buffer(n) (:429-436) -/
def zpGetBuffer (a : V × V) : L V := do let n ← zpWant a.1 a.2; let q ← rd a.1 "_ssl_buffer"; let k ← lift (lenZ q); let b ← lift (ltZ (.int k) n); let b ← lift (truthM b); let _ ← whenL b (do let _ ← zpBuffer a.1 n; return ()); rd a.1 "_ssl_buffer_view" >>= fun q => return q
def ZpGetBuffer (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (ZpWant a.1 a.2 w s) y fun n s => ReadP a.1 "_ssl_buffer" w s y fun q s => LenZ q w s y fun k s => LtZ (.int k) n w s y fun b s => Truth b w s y fun b s => Behind (WhenL b (fun s z' => Behind (ZpBuffer a.1 n w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP a.1 "_ssl_buffer_view" w s y fun q s => y = (.ok (q), s)
theorem zpGetBuffer_iff {a w s y} : ZpGetBuffer a w s y ↔ Gives (zpGetBuffer a) w s y := by
  unfold ZpGetBuffer zpGetBuffer; exact behind_iff (fun _ => zpWant_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => zpBuffer_iff) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- _get_extra_info(name, default=None) (:488-494) -/
def zpExtra (a : V × V × Option V) : L V := do let d := dflt a.2.2 .none; let x ← rd a.1 "_extra"; let b ← lift (inM a.2.1 x); if b = true then do let x ← rd a.1 "_extra"; lift (itemGet x a.2.1) >>= fun v => return v else do let t ← rd a.1 "_transport"; if t = .none then return d else do let t ← rd a.1 "_transport"; me t "get_extra_info" [a.2.1,d] [] >>= fun v => return v
def ZpExtra (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.2.2 .none d → ReadP a.1 "_extra" w s y fun x s => InAt a.2.1 x w s y fun b s => (b = true → ReadP a.1 "_extra" w s y fun x s => ItemGet x a.2.1 w s y fun v s => y = (.ok (v), s)) ∧ (¬b = true → ReadP a.1 "_transport" w s y fun t s => (t = .none → y = (.ok (d), s)) ∧ (¬t = .none → ReadP a.1 "_transport" w s y fun t s => MethK t "get_extra_info" [a.2.1,d] [] w s y fun v s => y = (.ok (v), s)))
theorem zpExtra_iff {a w s y} : ZpExtra a w s y ↔ Gives (zpExtra a) w s y := by
  unfold ZpExtra zpExtra; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)))
/-! ### Flow control -/
/-- _get_write_buffer_size() (:860-861) -/
def zpOutSize (o : V) : L V := do let q ← rd o "_outgoing"; let a ← rd q "pending"; let n ← rd o "_write_buffer_size"; lift (plusM "+" a n) >>= fun n => return n
def ZpOutSize (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_outgoing" w s y fun q s => ReadP q "pending" w s y fun a s => ReadP o "_write_buffer_size" w s y fun n s => PlusAt "+" a n w s y fun n s => y = (.ok (n), s)
theorem zpOutSize_iff {o w s y} : ZpOutSize o w s y ↔ Gives (zpOutSize o) w s y := by
  unfold ZpOutSize zpOutSize; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure
/-- _get_read_buffer_size() (:904-905) -/
def zpInSize (o : V) : L V := do let q ← rd o "_incoming"; rd q "pending" >>= fun a => return a
def ZpInSize (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_incoming" w s y fun q s => ReadP q "pending" w s y fun a s => y = (.ok (a), s)
theorem zpInSize_iff {o w s y} : ZpInSize o w s y ↔ Gives (zpInSize o) w s y := by
  unfold ZpInSize zpInSize; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- _set_write_buffer_limits(high=None, low=None), _set_read_buffer_limits(high=None, low=None) (:863-867, :898-902) -/
def zpLimits (hi lo : String) (kb : Int) (a : V × Option V × Option V) : L V := do let h := dflt a.2.1 .none; let l := dflt a.2.2 .none; let p ← ztFlow ⟨h, l, kb⟩; let p ← lift (unpackS 2 p); let _ ← sets a.1 hi (nthV p 0); let _ ← sets a.1 lo (nthV p 1); return .none
def ZpLimits (hi lo : String) (kb : Int) (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ h, Arg a.2.1 .none h → ∀ l, Arg a.2.2 .none l → Behind (ZtFlow ⟨h, l, kb⟩ w s) y fun p s => UnpackS 2 p w s y fun p s => Put a.1 hi (nthV p 0) w s y fun s => Put a.1 lo (nthV p 1) w s y fun s => y = (.ok (.none), s)
theorem zpLimits_iff {hi lo kb a w s y} : ZpLimits hi lo kb a w s y ↔ Gives (zpLimits hi lo kb a) w s y := by
  unfold ZpLimits zpLimits; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => ztFlow_iff) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))
/-- _pause_reading() (:871-872) -/
def zpPauseApp (o : V) : L V := do let _ ← sets o "_app_reading_paused" (.bool true); return .none
def ZpPauseApp (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_app_reading_paused" (.bool true) w s y fun s => y = (.ok (.none), s)
theorem zpPauseApp_iff {o w s y} : ZpPauseApp o w s y ↔ Gives (zpPauseApp o) w s y := by
  unfold ZpPauseApp zpPauseApp; exact step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- The function resume of _resume_reading(), which holds on to self -/
def zpResumeV (o : V) : V := V.list [cls "resume", o]
/-- _resume_reading() (:874-885) -/
def zpResumeApp (o : V) : L V := do let b ← flagL o "_app_reading_paused"; if b = true then do let _ ← sets o "_app_reading_paused" (.bool false); let l ← rd o "_loop"; let _ ← me l "call_soon" [zpResumeV o] []; return .none else return .none
def ZpResumeApp (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_app_reading_paused" w s) y fun b s => (b = true → Put o "_app_reading_paused" (.bool false) w s y fun s => ReadP o "_loop" w s y fun l s => MethK l "call_soon" [zpResumeV o] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s))
theorem zpResumeApp_iff {o w s y} : ZpResumeApp o w s y ↔ Gives (zpResumeApp o) w s y := by
  unfold ZpResumeApp zpResumeApp; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- What a call resume() does (:878-884); o is self. -/
def zpResumed (o : V) : L V := do let b ← zsIs o zsWrap; if b = true then do let _ ← me o "_do_read" [] []; return .none else do let b ← zsIs o zsFlush; if b = true then do let _ ← me o "_do_flush" [] []; return .none else do let b ← zsIs o zsShut; let _ ← whenL b (do let _ ← me o "_do_shutdown" [] []; return ()); return .none
def ZpResumed (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (ZsIs o zsWrap w s) y fun b s => (b = true → MethK o "_do_read" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → Behind (ZsIs o zsFlush w s) y fun b s => (b = true → MethK o "_do_flush" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → Behind (ZsIs o zsShut w s) y fun b s => Behind (WhenL b (fun s z' => MethK o "_do_shutdown" [] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s)))
theorem zpResumed_iff {o w s y} : ZpResumed o w s y ↔ Gives (zpResumed o) w s y := by
  unfold ZpResumed zpResumed; exact behind_iff (fun _ => zsIs_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (behind_iff (fun _ => zsIs_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (behind_iff (fun _ => zsIs_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure))
/-- `size >= self.hi and not self.p` -/
def zpOver (o z : V) (hi p : String) : L Bool := do let h ← rd o hi; let b ← lift (geM z h); let b ← lift (truthM b); if b = true then do let b ← flagL o p; return !b else return false
def ZpOver (o z : V) (hi p : String) (w : World) (s : S) (y : R Bool) : Prop := ReadP o hi w s y fun h s => GeM z h w s y fun b s => Truth b w s y fun b s => (b = true → Behind (FlagL o p w s) y fun b s => y = (.ok (!b), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem zpOver_iff {o z hi p w s y} : ZpOver o z hi p w s y ↔ Gives (zpOver o z hi p) w s y := by
  unfold ZpOver zpOver; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure) (gives_pure)
/-- `size <= self.lo and self.p` -/
def zpUnder (o z : V) (lo p : String) : L Bool := do let h ← rd o lo; let b ← lift (loM z h); let b ← lift (truthM b); if b = true then flagL o p >>= fun b => return b else return false
def ZpUnder (o z : V) (lo p : String) (w : World) (s : S) (y : R Bool) : Prop := ReadP o lo w s y fun h s => LoM z h w s y fun b s => Truth b w s y fun b s => (b = true → Behind (FlagL o p w s) y fun b s => y = (.ok (b), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem zpUnder_iff {o z lo p w s y} : ZpUnder o z lo p w s y ↔ Gives (zpUnder o z lo p) w s y := by
  unfold ZpUnder zpUnder; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => loM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure) (gives_pure)
/-- `self._app_protocol.n()`, and what is done with its exceptions: SystemExit and KeyboardInterrupt go on, of another one the loop is told (:835-845, :848-858). -/
def zpProto (n : String) (o : V) : L V := do match ← tryL (α := V) (do let p ← rd o "_app_protocol"; let _ ← me p n [] []; return .none) ["BaseException"] with | .inl e => (do if exitsX e = true then fail e else do let l ← rd o "_loop"; let f ← rd l "call_exception_handler"; let t ← rd o "_app_transport"; let d ← lift (newM 0 (.dict (V.list [V.list [st "message", .str (cs "protocol." ++ (cs n ++ cs "() failed"))], V.list [st "exception", excObj e], V.list [st "transport", t], V.list [st "protocol", o]]))); let _ ← app f [d] (handling e); return .none) | .inr _v => (return .none)
def ZpProto (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_app_protocol" w s z' fun p s => MethK p n [] [] w s z' fun _ s => z' = (.ok (.none), s)) ["BaseException"] y (fun e s => (exitsX e = true → y = (.error e, s)) ∧ (¬(exitsX e = true) → ReadP o "_loop" w s y fun l s => ReadP l "call_exception_handler" w s y fun f s => ReadP o "_app_transport" w s y fun t s => NewD (.dict (V.list [V.list [st "message", .str (cs "protocol." ++ (cs n ++ cs "() failed"))], V.list [st "exception", excObj e], V.list [st "transport", t], V.list [st "protocol", o]])) s y fun d s => Called f [d] (handling e) w s y fun _ s => y = (.ok (.none), s))) (fun _v s => y = (.ok (.none), s))
theorem zpProto_iff {n o w s y} : ZpProto n o w s y ↔ Gives (zpProto n o) w s y := by
  unfold ZpProto zpProto; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)) (fun _ _ => gives_pure)
/-- _control_app_writing() (:831-858) -/
def zpAppFlow (o : V) : L V := do let z ← me o "_get_write_buffer_size" [] []; let b ← zpOver o z "_outgoing_high_water" "_app_writing_paused"; if b = true then do let _ ← sets o "_app_writing_paused" (.bool true); zpProto "pause_writing" o else do let b ← zpUnder o z "_outgoing_low_water" "_app_writing_paused"; if b = true then do let _ ← sets o "_app_writing_paused" (.bool false); zpProto "resume_writing" o else return .none
def ZpAppFlow (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_get_write_buffer_size" [] [] w s y fun z s => Behind (ZpOver o z "_outgoing_high_water" "_app_writing_paused" w s) y fun b s => (b = true → Put o "_app_writing_paused" (.bool true) w s y fun s => ZpProto "pause_writing" o w s y) ∧ (¬b = true → Behind (ZpUnder o z "_outgoing_low_water" "_app_writing_paused" w s) y fun b s => (b = true → Put o "_app_writing_paused" (.bool false) w s y fun s => ZpProto "resume_writing" o w s y) ∧ (¬b = true → y = (.ok (.none), s)))
theorem zpAppFlow_iff {o w s y} : ZpAppFlow o w s y ↔ Gives (zpAppFlow o) w s y := by
  unfold ZpAppFlow zpAppFlow; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => zpOver_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => zpProto_iff) (behind_iff (fun _ => zpUnder_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => zpProto_iff) (gives_pure))
/-- _control_ssl_reading() (:889-896) -/
def zpWireFlow (o : V) : L V := do let z ← me o "_get_read_buffer_size" [] []; let b ← zpOver o z "_incoming_high_water" "_ssl_reading_paused"; if b = true then do let _ ← sets o "_ssl_reading_paused" (.bool true); let t ← rd o "_transport"; let _ ← me t "pause_reading" [] []; return .none else do let b ← zpUnder o z "_incoming_low_water" "_ssl_reading_paused"; if b = true then do let _ ← sets o "_ssl_reading_paused" (.bool false); let t ← rd o "_transport"; let _ ← me t "resume_reading" [] []; return .none else return .none
def ZpWireFlow (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_get_read_buffer_size" [] [] w s y fun z s => Behind (ZpOver o z "_incoming_high_water" "_ssl_reading_paused" w s) y fun b s => (b = true → Put o "_ssl_reading_paused" (.bool true) w s y fun s => ReadP o "_transport" w s y fun t s => MethK t "pause_reading" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → Behind (ZpUnder o z "_incoming_low_water" "_ssl_reading_paused" w s) y fun b s => (b = true → Put o "_ssl_reading_paused" (.bool false) w s y fun s => ReadP o "_transport" w s y fun t s => MethK t "resume_reading" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s)))
theorem zpWireFlow_iff {o w s y} : ZpWireFlow o w s y ↔ Gives (zpWireFlow o) w s y := by
  unfold ZpWireFlow zpWireFlow; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => zpOver_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (behind_iff (fun _ => zpUnder_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure))
/-- pause_writing() (:909-914) -/
def zpPauseWire (o : V) : L V := do let b ← flagL o "_ssl_writing_paused"; if b = true then fail (assertX "") else do let _ ← sets o "_ssl_writing_paused" (.bool true); return .none
def ZpPauseWire (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_ssl_writing_paused" w s) y fun b s => (b = true → y = (.error (assertX ""), s)) ∧ (¬b = true → Put o "_ssl_writing_paused" (.bool true) w s y fun s => y = (.ok (.none), s))
theorem zpPauseWire_iff {o w s y} : ZpPauseWire o w s y ↔ Gives (zpPauseWire o) w s y := by
  unfold ZpPauseWire zpPauseWire; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- resume_writing() (:916-922) -/
def zpResumeWire (o : V) : L V := do let b ← flagL o "_ssl_writing_paused"; if b = true then do let _ ← sets o "_ssl_writing_paused" (.bool false); let _ ← me o "_process_outgoing" [] []; return .none else fail (assertX "")
def ZpResumeWire (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_ssl_writing_paused" w s) y fun b s => (b = true → Put o "_ssl_writing_paused" (.bool false) w s y fun s => MethK o "_process_outgoing" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.error (assertX ""), s))
theorem zpResumeWire_iff {o w s y} : ZpResumeWire o w s y ↔ Gives (zpResumeWire o) w s y := by
  unfold ZpResumeWire zpResumeWire; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_raise)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

