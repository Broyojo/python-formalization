import PyLean.TextLibs.Pyd.Loops

/-! Lib/pydoc.py: _start_server with the classes in it, and browse (:2289-2439, 2678-2710), with the laws. The attributes of the handler, the server and the thread stand under handler, server and thread; their other methods, and those of the bases, are calls. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The attribute n of the object p of the class c -/
def ownA (p c n : String) : M V := fun _ s => match s.attrs (cs (p ++ "." ++ n)) with | some v => (.ok v, s) | none => (.error (builtinX "AttributeError" [] (cs ("'" ++ c ++ "' object has no attribute '" ++ n ++ "'"))), s)
def Own (p c n : String) (s : S) (y : R V) (K : V → Prop) : Prop := (s.attrs (cs (p ++ "." ++ n)) = none → y = (.error (builtinX "AttributeError" [] (cs ("'" ++ c ++ "' object has no attribute '" ++ n ++ "'"))), s)) ∧ ∀ v, s.attrs (cs (p ++ "." ++ n)) = some v → K v
theorem own_iff {p c n s w} {y : R V} {K} {k : V → S → R V} (h : ∀ v, K v ↔ y = k v s) : Own p c n s y K ↔ y = Then (ownA p c n w s) k := by
  unfold Own ownA
  cases s.attrs (cs (p ++ "." ++ n)) with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some v => exact ⟨fun l => (h v).1 (l.2 v rfl), fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact (h v).2 l⟩⟩

/-! ### DocHandler (:2341-2364) -/
def hn (n : String) : M V := ownA "handler" "DocHandler" n
def HN (s : S) (n : String) (y : R V) (K : V → Prop) : Prop := Own "handler" "DocHandler" n s y K
/-- `v.encode('utf-8', 'backslashreplace')`; for a text the method is a call. -/
def encoded (v : V) : M V := if isStr v = true then call "encode" [v, st "utf-8", st "backslashreplace"] else do call "call" [← readP v "encode", st "utf-8", st "backslashreplace"]
def Encoded (v : V) (w : World) (s : S) (y : R V) : Prop := (isStr v = true → y = w.ask "encode" [v, .str (cs "utf-8"), .str (cs "backslashreplace")] s) ∧
  (¬isStr v = true → ReadP v "encode" w s y fun f s => y = w.ask "call" [f, .str (cs "utf-8"), .str (cs "backslashreplace")] s)
theorem encoded_iff {v w s y} : Encoded v w s y ↔ y = encoded v w s := by unfold encoded; simp only [ite_run, bind_run]; exact if_iff Iff.rfl (readP_iff fun _ _ => Iff.rfl)
def doGet : M V := do
  let p ← asText (← hn "path") "endswith"
  let ct := if cs ".css" <:+ p then cs "text/css" else cs "text/html"
  let _ ← call "handler.send_response" [.int 200]
  let _ ← call "handler.send_header" [st "Content-Type", .str (ct ++ cs "; charset=UTF-8")]
  let _ ← call "handler.end_headers"
  let f ← readP (← hn "wfile") "write"
  let u ← hn "urlhandler"
  let b ← encoded (← call "call" [u, ← hn "path", .str ct])
  let _ ← call "call" [f, b]
  return .none
/-- The status, one header and the end of them; then the page for the path, or the style sheet for a path that ends in .css, as bytes -/
def DoGetAt (w : World) (s : S) (y : R V) : Prop := HN s "path" y fun p => AsText p "endswith" s y fun p => ∀ ct, (cs ".css" <:+ p → ct = cs "text/css") → (¬cs ".css" <:+ p → ct = cs "text/html") →
  On (w.ask "handler.send_response" [.int 200] s) y fun _ s => On (w.ask "handler.send_header" [.str (cs "Content-Type"), .str (ct ++ cs "; charset=UTF-8")] s) y fun _ s => On (w.ask "handler.end_headers" [] s) y fun _ s =>
  HN s "wfile" y fun f => ReadP f "write" w s y fun f s => HN s "urlhandler" y fun u => HN s "path" y fun p => On (w.ask "call" [u, p, .str ct] s) y fun t s => Step (Encoded t w s) y fun b s => On (w.ask "call" [f, b] s) y fun _ s => y = (.ok .none, s)
theorem doGet_iff {w s y} : DoGetAt w s y ↔ y = doGet w s := by
  unfold doGet DoGetAt; simp only [bind_run, ask_run, chooseT]
  exact own_iff fun _ => asText_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => own_iff fun _ => readP_iff fun _ _ => own_iff fun _ => own_iff fun _ => on_iff fun _ _ => step_iff (fun _ => encoded_iff) fun _ _ => on_iff fun _ _ => Iff.rfl
def logMessage (_args : List V) : M V := return .none

/-! ### DocServer (:2366-2387) -/
def sn (n : String) : M V := ownA "server" "DocServer" n
def SN (s : S) (n : String) (y : R V) (K : V → Prop) : Prop := Own "server" "DocServer" n s y K
def server : V := .meth (cs "server")
def serverInit (host port callback : V) : M V := do
  puts [(cs "server.host", host), (cs "server.address", V.list [host, port]), (cs "server.callback", callback)]
  let _ ← call "server.base.__init__" [server, ← sn "address", ← sn "handler"]
  puts [(cs "server.quit", .bool false)]
  return .none
/-- The base gets the pair of host and port and the class of the handler; quit is false from then on, but not behind an error. -/
def ServerInitAt (host port callback : V) (w : World) (s : S) (y : R V) : Prop := ∀ s1, s1 = s.put [(cs "server.host", host), (cs "server.address", V.list [host, port]), (cs "server.callback", callback)] → SN s1 "address" y fun a => SN s1 "handler" y fun h =>
  On (w.ask "server.base.__init__" [.meth (cs "server"), a, h] s1) y fun _ s => y = (.ok .none, s.put [(cs "server.quit", .bool false)])
theorem serverInit_iff {h p c w s y} : ServerInitAt h p c w s y ↔ y = serverInit h p c w s := by
  unfold serverInit ServerInitAt; simp only [bind_run, puts_run, then_ok, forall_eq, ask_run]; exact own_iff fun _ => own_iff fun _ => on_iff fun _ _ => Iff.rfl
def serveTurn : M V := do
  if (← sn "quit").truth = true then return .bool false else
  let fd ← call "server.socket.fileno"
  let (rd, _, _) ← triple (← call "select.select" [V.list [fd], .nil, .nil, .int 1])
  if rd.truth = true then do let _ ← call "server.handle_request"; return .bool true else return .bool true
def ServeTurn (w : World) (s : S) (y : R V) : Prop := SN s "quit" y fun q => (q.truth = true → y = (.ok (.bool false), s)) ∧ (¬q.truth = true → On (w.ask "server.socket.fileno" [] s) y fun fd s => On (w.ask "select.select" [V.list [fd], .nil, .nil, .int 1] s) y fun r s =>
  IsTriple r s y fun rd _ _ => (rd.truth = true → On (w.ask "server.handle_request" [] s) y fun _ s => y = (.ok (.bool true), s)) ∧ (¬rd.truth = true → y = (.ok (.bool true), s)))
theorem serveTurn_iff {w s y} : ServeTurn w s y ↔ y = serveTurn w s := by
  unfold serveTurn; simp only [bind_run, ite_run, ask_run]
  exact own_iff fun _ => if_iff Iff.rfl (on_iff fun _ _ => on_iff fun _ _ => isTriple_iff (k := fun x s => if x.1.truth = true then Then (w.ask "server.handle_request" [] s) fun _ s => (.ok (V.bool true), s) else (.ok (V.bool true), s)) fun _ _ _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl)
/-- Behind the turns: m, and None -/
def closed (m : M V) (w : World) (r : R V) : R V := Then r fun _ s => Then (m w s) fun v s => (.ok v, s)
def serveUntil (n : Nat) : M V := fun w s => if spent (loopOf serveTurn n w s) = true then loopOf serveTurn n w s else closed (do let _ ← call "server.server_close"; return .none) w (loopOf serveTurn n w s)
/-- Until quit is true, a wait of one second at most for the socket, and a request when there is one; then the server is closed, but not behind an exception. -/
def ServeAt (w : World) (s : S) (y : R V) : Prop := ∃ r, Turns (ServeTurn w) r s ∧ r.1 ≠ .error fuelX ∧ On r y fun _ s => On (w.ask "server.server_close" [] s) y fun _ s => y = (.ok .none, s)
theorem serve_proven : LoopLaw ServeAt serveUntil := loop_post (Post := fun w r y => On r y fun _ s => On (w.ask "server.server_close" [] s) y fun _ s => y = (.ok .none, s)) (loop_base fun _ _ _ => serveTurn_iff) fun w r y => by
  unfold closed; simp only [bind_run, ask_run, then_then]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
def activate : M V := do
  let _ ← call "server.base.server_activate" [server]
  let c ← sn "callback"
  if c.truth = true then do let _ ← call "server.callback" [server]; return .none else return .none
def ActivateAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "server.base.server_activate" [.meth (cs "server")] s) y fun _ s => SN s "callback" y fun c =>
  (c.truth = true → On (w.ask "server.callback" [.meth (cs "server")] s) y fun _ s => y = (.ok .none, s)) ∧ (¬c.truth = true → y = (.ok .none, s))
theorem activate_iff {w s y} : ActivateAt w s y ↔ y = activate w s := by
  unfold activate; simp only [bind_run, ite_run, ask_run]; exact on_iff fun _ _ => own_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl

/-! ### ServerThread (:2389-2431) -/
def tn (n : String) : M V := ownA "thread" "ServerThread" n
def TN (s : S) (n : String) (y : R V) (K : V → Prop) : Prop := Own "thread" "ServerThread" n s y K
def bases (u : V) : List (T × V) := [(cs "DocHandler.urlhandler", V.list [.meth (cs "staticmethod"), u])]
def classes : List (T × V) := [(cs "DocServer.base", .meth (cs "http.server.HTTPServer")), (cs "DocServer.handler", .meth (cs "DocHandler")), (cs "DocHandler.MessageClass", .meth (cs "email.message.Message"))]
def threadRun : M V := tryX (do
    puts classes
    puts (bases (← tn "urlhandler"))
    let d ← call "DocServer" [← tn "host", ← tn "port", .meth (cs "thread.ready")]
    set "thread.docserver" d
    let _ ← call "call" [← readP d "serve_until_quit"]
    return .none) ["Exception"] fun e => do set "thread.error" (excObj e); return .none
/-- The classes get their attributes; the server is made with ready as its callback, kept, and serves; an Exception of any of this is kept as error. -/
def ThreadRunAt (w : World) (s : S) (y : R V) : Prop := Tried (fun z => ∀ s1, s1 = s.put [(cs "DocServer.base", .meth (cs "http.server.HTTPServer")), (cs "DocServer.handler", .meth (cs "DocHandler")), (cs "DocHandler.MessageClass", .meth (cs "email.message.Message"))] →
    TN s1 "urlhandler" z fun u => ∀ s2, s2 = s1.put [(cs "DocHandler.urlhandler", V.list [.meth (cs "staticmethod"), u])] → TN s2 "host" z fun h => TN s2 "port" z fun p => On (w.ask "DocServer" [h, p, .meth (cs "thread.ready")] s2) z fun d s =>
      ReadP d "serve_until_quit" w (s.put [(cs "thread.docserver", d)]) z fun f s => On (w.ask "call" [f] s) z fun _ s => z = (.ok .none, s))
  ["Exception"] y (fun e s => y = (.ok .none, s.put [(cs "thread.error", excObj e)])) fun v s => y = (.ok v, s)
theorem threadRun_iff {w s y} : ThreadRunAt w s y ↔ y = threadRun w s := by
  unfold threadRun ThreadRunAt; rw [try_else]; simp only [forall_eq]
  refine tried_iff (fun _ => ?_) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  simp only [bind_run, puts_run, set_run, then_ok, ask_run]
  exact own_iff fun _ => own_iff fun _ => own_iff fun _ => on_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- `%d` of v, at place i of the arguments -/
def noNumber (i : String) (v : V) : X := typeX (cs ("format argument " ++ i ++ ": %d requires a real number, not ") ++ (if v = .none then cs "NoneType" else typeName v))
def intText (v : V) : M T := match v with | .int i => numT i | .bool b => return (if b = true then cs "1" else cs "0") | v => if plain v = true then raise (noNumber "2" v) else raise badShape
def IntTextAt (v : V) (s : S) (y : R V) (K : T → Prop) : Prop := (∀ i, v = .int i → IsNumT i s y K) ∧ (v = .bool true → K (cs "1")) ∧ (v = .bool false → K (cs "0")) ∧ ((∀ i, v ≠ .int i) → (∀ b, v ≠ .bool b) → (plain v = true → y = (.error (noNumber "2" v), s)) ∧ (¬plain v = true → y = (.error badShape, s)))
theorem intText_iff {v s w} {y : R V} {K} {k : T → S → R V} (h : ∀ t, K t ↔ y = k t s) : IntTextAt v s y K ↔ y = Then (intText v w s) k := by
  have o : ∀ v : V, (∀ i, v ≠ .int i) → (∀ b, v ≠ .bool b) → intText v = (if plain v = true then raise (noNumber "2" v) else raise badShape) → (IntTextAt v s y K ↔ y = Then (intText v w s) k) := fun v a b e => by
    rw [e, ite_run, then_ite]; unfold IntTextAt
    exact ⟨fun h => (if_iff Iff.rfl Iff.rfl).1 (h.2.2.2 a b), fun h => ⟨fun i q => absurd q (a i), fun q => absurd q (b _), fun q => absurd q (b _), fun _ _ => (if_iff Iff.rfl Iff.rfl).2 h⟩⟩
  cases v with
  | int i => exact ⟨fun q => (isNumT_iff h).1 (q.1 i rfl), fun q => ⟨fun _ e => (by cases e; exact (isNumT_iff h).2 q), fun e => (by cases e), fun e => (by cases e), fun a => absurd rfl (a i)⟩⟩
  | bool b => cases b with
    | true => exact ⟨fun q => (h _).1 (q.2.1 rfl), fun q => ⟨fun _ e => (by cases e), fun _ => (h _).2 q, fun e => (by cases e), fun _ a => absurd rfl (a true)⟩⟩
    | false => exact ⟨fun q => (h _).1 (q.2.2.1 rfl), fun q => ⟨fun _ e => (by cases e), fun e => (by cases e), fun _ => (h _).2 q, fun _ a => absurd rfl (a false)⟩⟩
  | _ => exact o _ (fun _ q => by cases q) (fun _ q => by cases q) rfl
def ready (srv : V) : M V := do
  set "thread.serving" (.bool true)
  set "thread.host" (← readP srv "host")
  set "thread.port" (← readP srv "server_port")
  let h ← tn "host"
  let p ← tn "port"
  let h ← strM h
  let p ← intText p
  set "thread.url" (.str (cs "http://" ++ (h ++ (cs ":" ++ (p ++ cs "/")))))
  return .none
/-- serving is true at once; host and port are those of the server, and the address is made of them. -/
def ReadyAt (srv : V) (w : World) (s : S) (y : R V) : Prop := ReadP srv "host" w (s.put [(cs "thread.serving", .bool true)]) y fun h s => ReadP srv "server_port" w (s.put [(cs "thread.host", h)]) y fun p s => ∀ s1, s1 = s.put [(cs "thread.port", p)] →
  TN s1 "host" y fun h => TN s1 "port" y fun p => Str h w s1 y fun h s => IntTextAt p s y fun p => y = (.ok .none, s.put [(cs "thread.url", .str (cs "http://" ++ (h ++ (cs ":" ++ (p ++ cs "/")))))])
theorem ready_iff {v w s y} : ReadyAt v w s y ↔ y = ready v w s := by
  unfold ready ReadyAt; simp only [bind_run, set_run, then_ok, forall_eq]
  exact readP_iff fun _ _ => readP_iff fun _ _ => own_iff fun _ => own_iff fun _ => str_iff fun _ _ => intText_iff fun _ => Iff.rfl
def stop : M V := do
  let d ← tn "docserver"
  if plain d = true then raise (builtinX "AttributeError" [] (cs "'" ++ (typeName d ++ cs "' object has no attribute 'quit' and no __dict__ for setting new attributes"))) else
  let _ ← call "setattr" [d, st "quit", .bool true]
  let _ ← call "thread.join"
  puts [(cs "thread.docserver", .none), (cs "thread.serving", .bool false), (cs "thread.url", .none)]
  return .none
/-- The server is told to quit, the thread is waited for, and then forgotten. -/
def StopAt (w : World) (s : S) (y : R V) : Prop := TN s "docserver" y fun d => (plain d = true → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (typeName d ++ cs "' object has no attribute 'quit' and no __dict__ for setting new attributes"))), s)) ∧
  (¬plain d = true → On (w.ask "setattr" [d, .str (cs "quit"), .bool true] s) y fun _ s => On (w.ask "thread.join" [] s) y fun _ s => y = (.ok .none, s.put [(cs "thread.docserver", .none), (cs "thread.serving", .bool false), (cs "thread.url", .none)]))
theorem stop_iff {w s y} : StopAt w s y ↔ y = stop w s := by
  unfold stop; simp only [bind_run, ite_run, ask_run, puts_run, then_ok]; exact own_iff fun _ => if_iff Iff.rfl (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl)

/-! ### _start_server (:2433-2439) -/
def waitTurn : M V := do
  if (← tn "error").truth = true then return .bool false else
  let b ← (do let v ← tn "serving"; if v.truth = true then tn "docserver" else return v : M V)
  if b.truth = true then return .bool false else
  let _ ← call "time.sleep" [.meth (cs "0.01")]
  return .bool true
def WaitTurn (w : World) (s : S) (y : R V) : Prop := TN s "error" y fun e => (e.truth = true → y = (.ok (.bool false), s)) ∧ (¬e.truth = true → TN s "serving" y fun v => Step (fun z => (v.truth = true → TN s "docserver" z fun d => z = (.ok d, s)) ∧ (¬v.truth = true → z = (.ok v, s))) y fun b s =>
  (b.truth = true → y = (.ok (.bool false), s)) ∧ (¬b.truth = true → On (w.ask "time.sleep" [.meth (cs "0.01")] s) y fun _ s => y = (.ok (.bool true), s)))
theorem get_self {s : S} {p c n} {z : R V} {w} : (Own p c n s z fun d => z = (.ok d, s)) ↔ z = ownA p c n w s := by
  rw [show ownA p c n w s = Then (ownA p c n w s) fun d s => (.ok d, s) by rcases ownA p c n w s with ⟨_ | _, _⟩ <;> rfl]
  exact own_iff fun _ => Iff.rfl
theorem waitTurn_iff {w s y} : WaitTurn w s y ↔ y = waitTurn w s := by
  unfold waitTurn; simp only [bind_run, ite_run, ask_run, then_then]
  exact own_iff fun _ => if_iff Iff.rfl (own_iff fun _ => step_iff (fun _ => if_iff get_self Iff.rfl) fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl))
def launch (u h p : V) : M V := do
  puts [(cs "thread.urlhandler", u), (cs "thread.host", h)]
  puts [(cs "thread.port", ← call "int" [p])]
  let _ ← call "threading.Thread.__init__" [.meth (cs "thread")]
  puts [(cs "thread.serving", .bool false), (cs "thread.error", .none), (cs "thread.docserver", .none)]
  call "thread.start"
def Launched (u h p : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := On (w.ask "int" [p] (s.put [(cs "thread.urlhandler", u), (cs "thread.host", h)])) y fun p s => On (w.ask "threading.Thread.__init__" [.meth (cs "thread")] (s.put [(cs "thread.port", p)])) y fun _ s =>
  On (w.ask "thread.start" [] (s.put [(cs "thread.serving", .bool false), (cs "thread.error", .none), (cs "thread.docserver", .none)])) y K
theorem launched_iff {u h p w s y} {K : V → S → Prop} {k : V → S → R V} (q : ∀ v s, K v s ↔ y = k v s) : Launched u h p w s y K ↔ y = Then (launch u h p w s) k := by
  unfold launch; simp only [bind_run, puts_run, ask_run, then_ok, then_then]; exact on_iff fun _ _ => on_iff fun _ _ => on_iff q
def startServer (u h p : V) (n : Nat) : M V := do
  let _ ← launch u h p
  fun w s => if spent (loopOf waitTurn n w s) = true then loopOf waitTurn n w s else closed (return .meth (cs "thread")) w (loopOf waitTurn n w s)
/-- The thread is made with the number of the port, and started; it is given back as soon as it has an error, or serves and has its server, and until then there are short rests. -/
def StartServerAt (u h p : V) (w : World) (s : S) (y : R V) : Prop := Launched u h p w s y fun _ s => ∃ r, Turns (WaitTurn w) r s ∧ r.1 ≠ .error fuelX ∧ On r y fun _ s => y = (.ok (.meth (cs "thread")), s)
theorem startServer_proven {u h p} : LoopLaw (StartServerAt u h p) (startServer u h p) :=
  loop_pre (Pre := Launched u h p) (At := fun _ w s y => ∃ r, Turns (WaitTurn w) r s ∧ r.1 ≠ .error fuelX ∧ On r y fun _ s => y = (.ok (.meth (cs "thread")), s)) (fun _ _ _ _ _ q => launched_iff q) fun _ =>
    loop_post (Post := fun _ r y => On r y fun _ s => y = (.ok (.meth (cs "thread")), s)) (loop_base fun _ _ _ => waitTurn_iff) fun _ _ _ => on_iff fun _ _ => Iff.rfl

/-! ### browse (:2678-2710) -/
def helpLine : V := st "Server commands: [b]rowser, [q]uit"
def browseTurn (t : V) : M V := do
  if (← readP t "serving").truth = true then
    let c ← lowerM (← asText (← call "input" [st "server> "]) "lower")
    if c = cs "q" then return .bool false else
    if c = cs "b" then do let _ ← call "webbrowser.open" [← readP t "url"]; return .bool true else
    let _ ← call "print" [helpLine]
    return .bool true
  else return .bool false
def BrowseTurn (t : V) (w : World) (s : S) (y : R V) : Prop := ReadP t "serving" w s y fun v s => (v.truth = true → On (w.ask "input" [.str (cs "server> ")] s) y fun c s => AsText c "lower" s y fun c => Lower c s y fun c =>
    (c = cs "q" → y = (.ok (.bool false), s)) ∧ (¬c = cs "q" → (c = cs "b" → ReadP t "url" w s y fun u s => On (w.ask "webbrowser.open" [u] s) y fun _ s => y = (.ok (.bool true), s)) ∧
    (¬c = cs "b" → On (w.ask "print" [.str (cs "Server commands: [b]rowser, [q]uit")] s) y fun _ s => y = (.ok (.bool true), s)))) ∧ (¬v.truth = true → y = (.ok (.bool false), s))
theorem browseTurn_iff {t w s y} : BrowseTurn t w s y ↔ y = browseTurn t w s := by
  unfold browseTurn; simp only [bind_run, ite_run, ask_run]
  exact readP_iff fun _ _ => if_iff (on_iff fun _ _ => asText_iff fun _ => lower_iff fun _ => if_iff Iff.rfl (if_iff (readP_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl))) Iff.rfl
def greet (t : V) : M V := do let _ ← call "print" [st "Server ready at", ← readP t "url"]; call "print" [helpLine]
def Greeted (t : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := ReadP t "url" w s y fun u s => On (w.ask "print" [.str (cs "Server ready at"), u] s) y fun _ s => On (w.ask "print" [.str (cs "Server commands: [b]rowser, [q]uit")] s) y K
theorem greeted_iff {t w s y} {K : V → S → Prop} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : Greeted t w s y K ↔ y = Then (greet t w s) k := by
  unfold greet; simp only [bind_run, ask_run, then_then]; exact readP_iff fun _ _ => on_iff fun _ _ => on_iff h
def asked (t : V) (n : Nat) : M V := do let _ ← greet t; loopOf (browseTurn t) n
def halt (t : V) : M V := do if (← readP t "serving").truth = true then do let _ ← call "call" [← readP t "stop"]; call "print" [st "Server stopped"] else return .none
/-- `except (KeyboardInterrupt, EOFError): print()`, and `finally`: a server that still serves is stopped, whatever has happened. -/
def leave (t : V) (w : World) (r : R V) : R V :=
  let z := Else r ["KeyboardInterrupt", "EOFError"] (fun _ s => Then (w.ask "print" [] s) fun _ s => (.ok .none, s)) fun v s => (.ok v, s)
  Then (halt t w z.2) fun _ s => (z.1, s)
def Leaving (t : V) (w : World) (r y : R V) : Prop := ∀ z, Or r ["KeyboardInterrupt", "EOFError"] z (fun _ s => On (w.ask "print" [] s) z fun _ s => z = (.ok .none, s)) (fun v s => z = (.ok v, s)) → ReadP t "serving" w z.2 y fun v s =>
  (v.truth = true → ReadP t "stop" w s y fun f s => On (w.ask "call" [f] s) y fun _ s => On (w.ask "print" [.str (cs "Server stopped")] s) y fun _ s => y = (z.1, s)) ∧ (¬v.truth = true → y = (z.1, s))
theorem leaving_iff {t w r y} : Leaving t w r y ↔ y = leave t w r := by
  unfold Leaving leave
  have o : ∀ z : R V, Or r ["KeyboardInterrupt", "EOFError"] z (fun _ s => On (w.ask "print" [] s) z fun _ s => z = (.ok .none, s)) (fun v s => z = (.ok v, s)) ↔ z = Else r ["KeyboardInterrupt", "EOFError"] (fun _ s => Then (w.ask "print" [] s) fun _ s => (.ok .none, s)) fun v s => (.ok v, s) :=
    fun _ => or_iff (fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  simp only [o, forall_eq]
  unfold halt; simp only [bind_run, ite_run, ask_run, then_then, then_ite]
  exact readP_iff fun _ _ => if_iff (readP_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) Iff.rfl
def opened (ob t : V) : M V := if ob.truth = true then do call "webbrowser.open" [← readP t "url"] else return .none
def Opened (ob t : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := (ob.truth = true → ReadP t "url" w s y fun u s => On (w.ask "webbrowser.open" [u] s) y K) ∧ (¬ob.truth = true → K .none s)
theorem opened_iff {o t w s y} {K : V → S → Prop} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : Opened o t w s y K ↔ y = Then (opened o t w s) k := by
  unfold opened; simp only [ite_run, bind_run, then_ite, then_then]; exact if_iff (readP_iff fun _ _ => on_iff h) (h _ _)
def talk (ob t : V) (n : Nat) : M V := do
  let _ ← opened ob t
  fun w s => if spent (asked t n w s) = true then asked t n w s else leave t w (asked t n w s)
def firstLook (hostname port : V) : M (V × V) := do
  let t ← call "_start_server" [.meth (cs "_url_handler"), hostname, port]
  return (t, ← readP t "error")
def told2 (t : V) : M V := do let _ ← call "print" [← readP t "error"]; return .none
def browse (port ob hostname : V) (n : Nat) : M V := do
  let x ← firstLook hostname port
  if x.2.truth = true then told2 x.1 else do
    let v ← readP x.1 "serving"
    if v.truth = true then talk ob x.1 n else return .none
def browseA (port ob hostname : Option V) : Nat → M V := browse (dflt port (.int 0)) (dflt ob (.bool true)) (dflt hostname (st "localhost"))
def Talk (ob t : V) (w : World) (s : S) (y : R V) : Prop := Opened ob t w s y fun _ s => ∃ r, (Greeted t w s r fun _ s => Turns (BrowseTurn t w) r s) ∧ r.1 ≠ .error fuelX ∧ Leaving t w r y
/-- An error of the thread is printed. A server is shown in the browser, if asked for, and by its address; then commands are read until q, the end of the input, an interrupt or the end of the server, which is stopped at the end when it still serves. -/
def BrowseAt (port ob hostname : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_start_server" [.meth (cs "_url_handler"), hostname, port] s) y fun t s => ReadP t "error" w s y fun e s =>
  (e.truth = true → ReadP t "error" w s y fun e s => On (w.ask "print" [e] s) y fun _ s => y = (.ok .none, s)) ∧ (¬e.truth = true → ReadP t "serving" w s y fun v s => (v.truth = true → Talk ob t w s y) ∧ (¬v.truth = true → y = (.ok .none, s)))
theorem talk_proven {ob t} : LoopLaw (Talk ob t) (talk ob t) :=
  loop_pre (Pre := Opened ob t) (At := fun _ w s y => ∃ r, (Greeted t w s r fun _ s => Turns (BrowseTurn t w) r s) ∧ r.1 ≠ .error fuelX ∧ Leaving t w r y) (fun _ _ _ _ _ q => opened_iff q) fun _ =>
    loop_post (Post := Leaving t) (loop_pre (Pre := Greeted t) (At := fun _ w s y => Turns (BrowseTurn t w) y s) (fun _ _ _ _ _ q => greeted_iff q) fun _ => loop_base fun _ _ _ => browseTurn_iff) fun _ _ _ => leaving_iff
theorem browse_proven {p ob h} : LoopLaw (BrowseAt p ob h) (browse p ob h) :=
  loop_pre (α := V × V) (Pre := fun w s y K => On (w.ask "_start_server" [.meth (cs "_url_handler"), h, p] s) y fun t s => ReadP t "error" w s y fun e s => K (t, e) s)
    (At := fun x w s y => (x.2.truth = true → ReadP x.1 "error" w s y fun e s => On (w.ask "print" [e] s) y fun _ s => y = (.ok .none, s)) ∧ (¬x.2.truth = true → ReadP x.1 "serving" w s y fun v s => (v.truth = true → Talk ob x.1 w s y) ∧ (¬v.truth = true → y = (.ok .none, s))))
    (fun w s y K k q => by unfold firstLook; simp only [bind_run, ask_run, then_then]; exact on_iff fun _ _ => readP_iff fun _ _ => q _ _) fun x =>
    loop_if (loop_none fun _ _ _ => by unfold told2; simp only [bind_run, ask_run]; exact readP_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
      (loop_pre (Pre := fun w s y K => ReadP x.1 "serving" w s y K) (At := fun v w s y => (v.truth = true → Talk ob x.1 w s y) ∧ (¬v.truth = true → y = (.ok .none, s))) (fun _ _ _ _ _ q => readP_iff q) fun _ => loop_if talk_proven (loop_none fun _ _ _ => Iff.rfl))
end PyLean.TextLibs.Pdb.Out.Dt.Pd
