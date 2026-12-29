import PyLean.TextLibs.Pyd.Cli

/-! Wrong functions for the laws of Server.lean and Serve.lean, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _url_handler -/
def UrlHandlerLaw (p : V → Option V → M V) : Prop := ∀ u x c, Arg x (.str (cs "text/html")) c → ∀ w s, UrlHandlerAt u c w s (p u x w s)
theorem urlHandler_here : UrlHandlerLaw urlHandlerA := fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact urlHandler_iff.2 rfl
def urlS : S := have_ [("sys.builtin_module_names", V.list [st "a"]), ("sys.path", .nil), ("pydoc.__file__", st "f"), ("Helper.topics", .dict .nil), ("Helper.keywords", .dict .nil)]
theorem urlHandler_wrong {p} (u : V) (x w) (d : look [] (p u x w urlS) ≠ look [] (urlHandlerA u x w urlS)) : ¬UrlHandlerLaw p := fun L => law_wrong (fun _ _ _ => urlHandler_iff) [] w urlS d (L u x _ (arg_iff.2 rfl) w urlS)
/-- The handler for pages, with another way to make them -/
def pagesBy (f : T → M V) (u : V) (x : Option V) : M V := match u with | .str t => if dflt x (st "text/html") = st "text/html" then f (if t.head? = some 47 then t.tail else t) else urlHandlerA u x | _ => urlHandlerA u x
def pageBy (body : T → M V) (err : T → X → M V) (t : T) : M V := do let (a, b) ← pair (← tryX (body (cut (cs ".html") t)) ["Exception"] (err t)); urlPage a b
/-- A request without a type is for a style sheet. -/
theorem urlHandler_wrong1 : ¬UrlHandlerLaw (fun u x => urlHandlerA u (some (dflt x (st "text/css")))) := urlHandler_wrong (st "a") none (tell []) (by decide +kernel)
/-- The slash at the beginning stays. -/
theorem urlHandler_wrong2 : ¬UrlHandlerLaw (fun u x => urlHandlerA (match u with | .str t => .str (47 :: t) | u => u) x) := urlHandler_wrong (st "/a") none (tell [KE]) (by decide +kernel)
/-- An error gives no page. -/
theorem urlHandler_wrong3 : ¬UrlHandlerLaw (pagesBy fun t => do let (a, b) ← pair (← urlBody (cut (cs ".html") t)); urlPage a b) := urlHandler_wrong (st "a") none (tell [KE]) (by decide +kernel)
/-- The page of an error names the request without its .html. -/
theorem urlHandler_wrong4 : ¬UrlHandlerLaw (pagesBy (pageBy urlBody fun t => urlError (cut (cs ".html") t))) := urlHandler_wrong (st "a.html") none (tell [KE, tx "H", vl [st "E"], tx "E", KE]) (by decide +kernel)
/-- An object that is asked for is looked for among the topics first. -/
theorem urlHandler_wrong5 : ¬UrlHandlerLaw (pagesBy (pageBy (fun t => if t = cs "get?key=a" then urlKey (cs "topic?key") (cs "a") else urlBody t) urlError)) := urlHandler_wrong (st "get?key=a") none (tell [KE]) (by decide +kernel)
/-- Any error of a topic makes it an object. -/
theorem urlHandler_wrong6 : ¬UrlHandlerLaw (pagesBy (pageBy (fun t => if t = cs "topic?key=a" then tryX (urlTopic (cs "a")) ["Exception"] (fun _ => urlObject (cs "a")) else urlBody t) urlError)) := urlHandler_wrong (st "topic?key=a") none (tell [KE]) (by decide +kernel)
/-- The module is not loaded again. -/
theorem urlHandler_wrong7 : ¬UrlHandlerLaw (fun u x => altered (renamed "locate" fun c => { c with kw := [] }) (urlHandlerA u x)) := urlHandler_wrong (st "a") none (tell [KE]) (by decide +kernel)
/-- A type that is not known gives a page. -/
theorem urlHandler_wrong8 : ¬UrlHandlerLaw (fun u x => urlHandlerA u (if x = some (st "text/css") then x else none)) := urlHandler_wrong (st "a") (some (st "x")) (tell [KE]) (by decide +kernel)
/-- An empty request is an error. -/
theorem urlHandler_wrong9 : ¬UrlHandlerLaw (pagesBy (pageBy (fun t => if t = [] then raise badUrl else urlBody t) urlError)) := urlHandler_wrong (st "/") none (tell [KE]) (by decide +kernel)
/-- A StopIteration of escape for a line of an error comes out as it is, and not as a RuntimeError. -/
theorem urlHandler_wrong10 : ¬UrlHandlerLaw (fun u x => tryX (urlHandlerA u x) ["RuntimeError"] fun _ => raise (builtinX "StopIteration" ["Exception"] [])) :=
  urlHandler_wrong (st "a") none (tell [KE, tx "H", vl [st "E"], .error (builtinX "StopIteration" ["Exception"] [])]) (by decide +kernel)

/-! ### _start_server -/
def DoGetLaw (p : M V) : Prop := ∀ w s, DoGetAt w s (p w s)
theorem doGet_here : DoGetLaw doGet := fun _ _ => doGet_iff.2 rfl
def getS (path : String) : S := have_ [("handler.path", st path), ("handler.wfile", .obj 1), ("handler.urlhandler", .obj 2)]
theorem doGet_wrong {p} (path : String) (w) (d : look [] (p w (getS path)) ≠ look [] (doGet w (getS path))) : ¬DoGetLaw p := fun L => law_wrong (fun _ _ _ => doGet_iff) [] w (getS path) d (L w (getS path))
/-- A style sheet is sent as a page. -/
theorem doGet_wrong1 : ¬DoGetLaw (altered (renamed "handler.send_header" fun c => { c with args := [st "Content-Type", st "text/html; charset=UTF-8"] }) doGet) := doGet_wrong "/a.css" (tell []) (by decide +kernel)
/-- What has no bytes is an error. -/
theorem doGet_wrong2 : ¬DoGetLaw (altered (renamed "encode" fun c => { c with args := c.args.take 2 }) doGet) := doGet_wrong "/" (tell [ok, ok, ok, o 3, tx "a", o 4]) (by decide +kernel)
/-- The status of an error is sent. -/
theorem doGet_wrong3 : ¬DoGetLaw (altered (renamed "handler.send_response" fun c => { c with args := [.int 404] }) doGet) := doGet_wrong "/" (tell []) (by decide +kernel)
/-- The handler does not learn the type. -/
theorem doGet_wrong4 : ¬DoGetLaw (altered (renamed "call" fun c => if c.args.length = 3 then { c with args := c.args.take 2 } else c) doGet) := doGet_wrong "/" (tell [ok, ok, ok, o 3, KE]) (by decide +kernel)
def LogMessageLaw (p : List V → M V) : Prop := ∀ a w s y, y = p a w s ↔ y = (.ok .none, s)
theorem logMessage_here : LogMessageLaw logMessage := fun _ _ _ _ => Iff.rfl
theorem logMessage_wrong {p} (d : look [] (p [st "a"] w0 ab) ≠ look [] ((.ok .none, ab) : R V)) : ¬LogMessageLaw p := fun L => off [] ((L [st "a"] w0 ab _).1 rfl) d
/-- It is printed. -/
theorem logMessage_wrong1 : ¬LogMessageLaw (fun a => do let _ ← call "print" a; return .none) := logMessage_wrong (by decide +kernel)
/-- The arguments come back. -/
theorem logMessage_wrong2 : ¬LogMessageLaw (fun a => return V.list a) := logMessage_wrong (by decide +kernel)
/-- It is an error. -/
theorem logMessage_wrong3 : ¬LogMessageLaw (fun _ => raise (builtinX "NotImplementedError" ["RuntimeError"])) := logMessage_wrong (by decide +kernel)
def ServerInitLaw (p : V → V → V → M V) : Prop := ∀ a b c w s, ServerInitAt a b c w s (p a b c w s)
theorem serverInit_here : ServerInitLaw serverInit := fun _ _ _ _ _ => serverInit_iff.2 rfl
def initS : S := have_ [("server.handler", .obj 9)]
def initNs : List String := ["server.host", "server.address", "server.callback", "server.quit"]
theorem serverInit_wrong {p} (w) (d : look initNs (p (st "h") (.int 1) (.obj 2) w initS) ≠ look initNs (serverInit (st "h") (.int 1) (.obj 2) w initS)) : ¬ServerInitLaw p := fun L => law_wrong (fun _ _ _ => serverInit_iff) initNs w initS d (L _ _ _ w initS)
/-- Host and port are exchanged. -/
theorem serverInit_wrong1 : ¬ServerInitLaw (fun a b => serverInit b a) := serverInit_wrong (tell []) (by decide +kernel)
/-- quit is false also behind an error. -/
theorem serverInit_wrong2 : ¬ServerInitLaw (fun a b c => do puts [(cs "server.quit", .bool false)]; serverInit a b c) := serverInit_wrong (tell [KE]) (by decide +kernel)
/-- The callback is dropped. -/
theorem serverInit_wrong3 : ¬ServerInitLaw (fun a b _ => serverInit a b .none) := serverInit_wrong (tell []) (by decide +kernel)
theorem loop_wrong {At : World → S → R V → Prop} {p q : Nat → M V} (hq : LoopLaw At q) (ns : List String) (n m : Nat) (w s) (h1 : (look [] (p n w s)).2.1 ≠ some fuelX) (h2 : (look [] (q m w s)).2.1 ≠ some fuelX) (d : look ns (p n w s) ≠ look ns (q m w s)) : ¬LoopLaw At p := fun L => by
  have fin : ∀ {r : R V}, (look [] r).2.1 ≠ some fuelX → r.1 ≠ .error fuelX := fun {r} h e => h (by unfold look; rw [e])
  obtain ⟨a, ha⟩ := hq.1 _ _ _ (L.2 n w s (fin h1))
  obtain ⟨b, hb⟩ := hq.1 _ _ _ (hq.2 m w s (fin h2))
  exact off ns ((ha (a + b) (by omega)).symm.trans (hb (a + b) (by omega))) d
def serveS : S := have_ [("server.quit", .bool false)]
/-- A turn that sets quit when a request is handled -/
def quitW (l : List A) : World := ⟨fun c s => (l.getD s.log.length (.ok .none), fun n => if n = cs "server.quit" ∧ c.fn = cs "server.handle_request" then some (.bool true) else s.attrs n), fun _ _ => ([], none)⟩
def sel (rd : V) : A := .ok (V.list [rd, .nil, .nil])
theorem serve_wrong {p} (w) (h1 : (look [] (p 3 w serveS)).2.1 ≠ some fuelX) (h2 : (look [] (serveUntil 3 w serveS)).2.1 ≠ some fuelX) (d : look ["server.quit"] (p 3 w serveS) ≠ look ["server.quit"] (serveUntil 3 w serveS)) : ¬LoopLaw ServeAt p := loop_wrong serve_proven _ 3 3 w serveS h1 h2 d
def ready1 : World := quitW [.ok (.int 5), sel (V.list [.int 5])]
/-- The server is not closed. -/
theorem serve_wrong1 : ¬LoopLaw ServeAt (loopOf serveTurn) := serve_wrong ready1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The wait has no bound. -/
theorem serve_wrong2 : ¬LoopLaw ServeAt (fun n => altered (renamed "select.select" fun c => { c with args := c.args.take 3 }) (serveUntil n)) := serve_wrong ready1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The server is closed behind an exception too. -/
theorem serve_wrong3 : ¬LoopLaw ServeAt (fun n => finally_ (loopOf serveTurn n) (do let _ ← call "server.server_close"; return ())) := serve_wrong (tell [KE]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- A request is waited for also when there is none. -/
theorem serve_wrong4 : ¬LoopLaw ServeAt (fun n => do
    let _ ← loopOf (do
      if (← sn "quit").truth = true then return .bool false else
      let _ ← call "select.select" [V.list [← call "server.socket.fileno"], .nil, .nil, .int 1]
      let _ ← call "server.handle_request"
      return .bool true) n
    let _ ← call "server.server_close"
    return .none) :=
  serve_wrong ⟨fun c s => (([.ok (.int 5), sel .nil] : List A).getD s.log.length (.ok .none), fun n => if n = cs "server.quit" ∧ c.fn = cs "select.select" then some (.bool true) else s.attrs n), fun _ _ => ([], none)⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ActivateLaw (p : M V) : Prop := ∀ w s, ActivateAt w s (p w s)
theorem activate_here : ActivateLaw activate := fun _ _ => activate_iff.2 rfl
theorem activate_wrong {p} (c : V) (w) (d : look [] (p w (have_ [("server.callback", c)])) ≠ look [] (activate w (have_ [("server.callback", c)]))) : ¬ActivateLaw p := fun L => law_wrong (fun _ _ _ => activate_iff) [] w _ d (L w _)
/-- The callback does not get the server. -/
theorem activate_wrong1 : ¬ActivateLaw (altered (renamed "server.callback" fun c => { c with args := [] }) activate) := activate_wrong (.obj 1) (tell []) (by decide +kernel)
/-- None is called. -/
theorem activate_wrong2 : ¬ActivateLaw (do let _ ← call "server.base.server_activate" [server]; let _ ← call "server.callback" [server]; return .none) := activate_wrong .none (tell []) (by decide +kernel)
/-- The base is not told. -/
theorem activate_wrong3 : ¬ActivateLaw (do let _ ← call "server.callback" [server]; return .none) := activate_wrong (.obj 1) (tell []) (by decide +kernel)
def ThreadRunLaw (p : M V) : Prop := ∀ w s, ThreadRunAt w s (p w s)
theorem threadRun_here : ThreadRunLaw threadRun := fun _ _ => threadRun_iff.2 rfl
def threadS : S := have_ [("thread.urlhandler", .obj 1), ("thread.host", st "h"), ("thread.port", .int 1), ("thread.docserver", .none), ("thread.error", .none), ("thread.serving", .bool true), ("thread.url", st "u")]
def threadNs : List String := ["thread.docserver", "thread.error", "DocServer.base", "DocServer.handler", "DocHandler.urlhandler"]
theorem threadRun_wrong {p} (w) (d : look threadNs (p w threadS) ≠ look threadNs (threadRun w threadS)) : ¬ThreadRunLaw p := fun L => law_wrong (fun _ _ _ => threadRun_iff) threadNs w threadS d (L w threadS)
/-- An exception goes on. -/
theorem threadRun_wrong1 : ¬ThreadRunLaw (do let r ← threadRun; let e ← tn "error"; if e = .none then return r else raise (builtinX "KeyError" ["LookupError"])) := threadRun_wrong (tell [KE]) (by decide +kernel)
/-- A KeyboardInterrupt is kept as an error. -/
theorem threadRun_wrong2 : ¬ThreadRunLaw (tryX threadRun ["BaseException"] fun e => do set "thread.error" (excObj e); return .none) := threadRun_wrong (tell [.error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩]) (by decide +kernel)
/-- The function becomes a method of the handler. -/
theorem threadRun_wrong3 : ¬ThreadRunLaw (do let r ← threadRun; puts [(cs "DocHandler.urlhandler", ← tn "urlhandler")]; return r) := threadRun_wrong (tell [o 5]) (by decide +kernel)
/-- The server is kept when it has ended. -/
theorem threadRun_wrong4 : ¬ThreadRunLaw (do let r ← threadRun; let e ← tn "error"; if e = .none then return r else do set "thread.docserver" .none; return r) := threadRun_wrong (tell [o 5, o 6, KE]) (by decide +kernel)
def ReadyLaw (p : V → M V) : Prop := ∀ v w s, ReadyAt v w s (p v w s)
theorem ready_here : ReadyLaw ready := fun _ _ _ => ready_iff.2 rfl
def readyNs : List String := ["thread.serving", "thread.host", "thread.port", "thread.url"]
theorem ready_wrong {p} (w) (d : look readyNs (p (.obj 1) w ab) ≠ look readyNs (ready (.obj 1) w ab)) : ¬ReadyLaw p := fun L => law_wrong (fun _ _ _ => ready_iff) readyNs w ab d (L (.obj 1) w ab)
def readyW : World := tell [tx "h", .ok (.int 80)]
/-- The address has no slash at its end. -/
theorem ready_wrong1 : ¬ReadyLaw (fun v => do let r ← ready v; set "thread.url" (st "http://h:80"); return r) := ready_wrong readyW (by decide +kernel)
/-- It serves only when all is known. -/
theorem ready_wrong2 : ¬ReadyLaw (fun v => do let h ← readP v "host"; let _ ← call "x"; set "thread.host" h; ready v) := ready_wrong (tell [KE]) (by decide +kernel)
/-- The port that was asked for is kept. -/
theorem ready_wrong3 : ¬ReadyLaw (fun v => altered (renamed "getattr" fun c => if c.args = [.obj 1, st "server_port"] then { c with args := [.obj 1, st "port"] } else c) (ready v)) := ready_wrong readyW (by decide +kernel)
def StopLaw (p : M V) : Prop := ∀ w s, StopAt w s (p w s)
theorem stop_here : StopLaw stop := fun _ _ => stop_iff.2 rfl
def stopS : S := have_ [("thread.docserver", .obj 1), ("thread.serving", .bool true), ("thread.url", st "u")]
def stopNs : List String := ["thread.docserver", "thread.serving", "thread.url"]
theorem stop_wrong {p} (w) (d : look stopNs (p w stopS) ≠ look stopNs (stop w stopS)) : ¬StopLaw p := fun L => law_wrong (fun _ _ _ => stop_iff) stopNs w stopS d (L w stopS)
/-- The thread is not waited for. -/
theorem stop_wrong1 : ¬StopLaw (do let _ ← call "setattr" [← tn "docserver", st "quit", .bool true]; puts [(cs "thread.docserver", .none), (cs "thread.serving", .bool false), (cs "thread.url", .none)]; return .none) := stop_wrong (tell []) (by decide +kernel)
/-- It serves no more although the wait was broken off. -/
theorem stop_wrong2 : ¬StopLaw (do set "thread.serving" (.bool false); stop) := stop_wrong (tell [ok, KE]) (by decide +kernel)
/-- The address stays. -/
theorem stop_wrong3 : ¬StopLaw (do let u ← tn "url"; let r ← stop; set "thread.url" u; return r) := stop_wrong (tell []) (by decide +kernel)
def StartLaw (p : V → V → V → Nat → M V) : Prop := ∀ u h q, LoopLaw (StartServerAt u h q) (p u h q)
theorem start_here : StartLaw startServer := fun _ _ _ => startServer_proven
/-- The first rest brings the server. -/
def startW (l : List A) : World := ⟨fun c s => (l.getD s.log.length (.ok .none), fun n => if c.fn = cs "time.sleep" ∧ n = cs "thread.serving" then some (.bool true) else if c.fn = cs "time.sleep" ∧ n = cs "thread.docserver" then some (.obj 5) else s.attrs n), fun _ _ => ([], none)⟩
theorem start_wrong {p : V → V → V → Nat → M V} (w) (h1 : (look [] (p (.obj 1) (st "h") (st "80") 3 w ab)).2.1 ≠ some fuelX) (h2 : (look [] (startServer (.obj 1) (st "h") (st "80") 3 w ab)).2.1 ≠ some fuelX)
    (d : look ["thread.host", "thread.port"] (p (.obj 1) (st "h") (st "80") 3 w ab) ≠ look ["thread.host", "thread.port"] (startServer (.obj 1) (st "h") (st "80") 3 w ab)) : ¬StartLaw p := fun L => loop_wrong startServer_proven _ 3 3 w ab h1 h2 d (L _ _ _)
def eighty : List A := [.ok (.int 80)]
/-- The thread is given back before it serves. -/
theorem start_wrong1 : ¬StartLaw (fun u h q _ => do let _ ← launch u h q; return .meth (cs "thread")) := start_wrong (startW eighty) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The port stays a text. -/
theorem start_wrong2 : ¬StartLaw (fun u h q n => do let r ← startServer u h q n; set "thread.port" q; return r) := start_wrong (startW eighty) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The rests are longer. -/
theorem start_wrong3 : ¬StartLaw (fun u h q n => altered (renamed "time.sleep" fun c => { c with args := [.int 1] }) (startServer u h q n)) := start_wrong (startW eighty) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The thread is run and not started. -/
theorem start_wrong4 : ¬StartLaw (fun u h q n => altered (renamed "thread.start" fun c => { c with fn := cs "thread.run" }) (startServer u h q n)) := start_wrong (startW eighty) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### browse -/
def BrowseLaw (p : Option V → Option V → Option V → Nat → M V) : Prop := ∀ a b c q o h, Arg a (.int 0) q → Arg b (.bool true) o → Arg c (.str (cs "localhost")) h → LoopLaw (BrowseAt q o h) (p a b c)
theorem browse_here : BrowseLaw browseA := fun _ _ _ _ _ _ h1 h2 h3 => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact browse_proven
theorem browse_wrong {p : Option V → Option V → Option V → Nat → M V} (a b c) (w) (h1 : (look [] (p a b c 3 w ab)).2.1 ≠ some fuelX) (h2 : (look [] (browseA a b c 3 w ab)).2.1 ≠ some fuelX) (d : look [] (p a b c 3 w ab) ≠ look [] (browseA a b c 3 w ab)) : ¬BrowseLaw p :=
  fun L => loop_wrong browse_proven [] 3 3 w ab h1 h2 d (L a b c _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl))
/-- The thread, no error, it serves; the address and two lines; it serves, and the answer of the user -/
def browseW (l : List A) : World := tell ([o 1, ok, yes, tx "u", ok, ok, yes] ++ l)
/-- The port is 8000. -/
theorem browse_wrong1 : ¬BrowseLaw (fun a => browseA (some (dflt a (.int 8000)))) := browse_wrong none none none (tell [KE]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- No browser is opened. -/
theorem browse_wrong2 : ¬BrowseLaw (fun a b => browseA a (some (dflt b (.bool false)))) := browse_wrong none none none (tell [o 1, ok, yes, KE]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The server serves on all interfaces. -/
theorem browse_wrong3 : ¬BrowseLaw (fun a b c => browseA a b (some (dflt c (st "")))) := browse_wrong none none none (tell [KE]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- An interrupt goes on. -/
theorem browse_wrong4 : ¬BrowseLaw (fun a b c n w s => match browseA a b c n w s with | (r, u) => if u.log.length = 10 then (.error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩, u) else (r, u)) :=
  browse_wrong none (some (.bool false)) none (browseW [.error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩, ok, no]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- An error leaves the server running. -/
theorem browse_wrong5 : ¬BrowseLaw (fun a b c n w s => match browseA a b c n w s with | (.error e, u) => (.error e, { u with log := u.log.filter fun c => c.fn ≠ cs "call" }) | r => r) :=
  browse_wrong none (some (.bool false)) none (browseW [KE, yes, o 7]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ServerHere : Prop := UrlHandlerLaw urlHandlerA
theorem serverHere : ServerHere := urlHandler_here
def ServeHere : Prop := StartLaw startServer ∧ DoGetLaw doGet ∧ LogMessageLaw logMessage ∧ ServerInitLaw serverInit ∧ LoopLaw ServeAt serveUntil ∧ ActivateLaw activate ∧ ThreadRunLaw threadRun ∧ ReadyLaw ready ∧ StopLaw stop ∧ BrowseLaw browseA
theorem serveHere : ServeHere := ⟨start_here, doGet_here, logMessage_here, serverInit_here, serve_proven, activate_here, threadRun_here, ready_here, stop_here, browse_here⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
