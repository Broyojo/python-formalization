import PyLean.TextLibs.Xs.Handler

/-! Lib/xmlrpc/server.py: the servers, the CGI handler and the documenting classes without their HTML (:569-700, :803-1000), with the laws, in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-! ### The servers (:589-638) -/
def serverInit (addr handler logRequests allow_none encoding bind use_builtin_types : V) : M V := do
  let _ ← putA "self.logRequests" logRequests
  let _ ← dispInit allow_none encoding use_builtin_types
  let _ ← call "socketserver.TCPServer.__init__" [me, addr, handler, bind]
  return .none
/-- logRequests is kept, the dispatcher is made ready, and then the TCPServer is, with the address, the class of the handlers and bind_and_activate. -/
def ServerInitAt (addr h l a e b u : V) (w : World) (s : S) (y : R V) : Prop := Got (DispInitAt a e u w (s.put [(cs "self.logRequests", l)])) y fun _ s => On (w.ask "socketserver.TCPServer.__init__" [me, addr, h, b] s) y fun _ s => y = (.ok .none, s)
theorem serverInit_iff {x h l a e b u w s y} : ServerInitAt x h l a e b u w s y ↔ y = serverInit x h l a e b u w s := by
  unfold serverInit; simp only [bind_run]
  show _ ↔ y = Then (dispInit a e u w (s.put [(cs "self.logRequests", l)])) _
  exact got_iff (fun _ => dispInit_iff) fun _ _ => on_iff fun _ _ => Iff.rfl
def pathsInit (addr handler logRequests allow_none encoding bind use_builtin_types : V) : M V := do
  let _ ← serverInit addr handler logRequests allow_none encoding bind use_builtin_types
  puts [(cs "self.dispatchers", dictV []), (cs "the dict self.dispatchers", cls "a new dict"), (cs "self.allow_none", allow_none)]
  ifV encoding (putA "self.encoding" encoding) (putA "self.encoding" (st "utf-8"))
/-- All that a SimpleXMLRPCServer does, then no dispatchers, in a new dict, and allow_none and the encoding once more -/
def PathsInitAt (addr h l a e b u : V) (w : World) (s : S) (y : R V) : Prop := Got (ServerInitAt addr h l a e b u w s) y fun _ s => IfV e w (s.put [(cs "self.dispatchers", dictV []), (cs "the dict self.dispatchers", cls "a new dict"), (cs "self.allow_none", a)]) y
  (fun s => y = (.ok .none, s.put [(cs "self.encoding", e)])) fun s => y = (.ok .none, s.put [(cs "self.encoding", st "utf-8")])
theorem pathsInit_iff {x h l a e b u w s y} : PathsInitAt x h l a e b u w s y ↔ y = pathsInit x h l a e b u w s := by
  unfold pathsInit; rw [bind_run]
  exact got_iff (fun _ => serverInit_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
abbrev mp : String := "MultiPathXMLRPCServer"
def addDispatcher (path dispatcher : V) : M V := do let _ ← putIn "self.dispatchers" mp path dispatcher; return dispatcher
def AddDispatcherAt (p d : V) (w : World) (s : S) (y : R V) : Prop := Got (PutIn "self.dispatchers" "MultiPathXMLRPCServer" p d w s) y fun _ s => y = (.ok d, s)
theorem addDispatcher_iff {p d w s y} : AddDispatcherAt p d w s y ↔ y = addDispatcher p d w s := by unfold addDispatcher; rw [bind_run]; exact got_iff (fun _ => putIn_iff) fun _ _ => Iff.rfl
def getDispatcher (path : V) : M V := do match ← getIn "self.dispatchers" mp path with | some d => return d | none => keyErr path
/-- A path without a dispatcher is a KeyError with the path. -/
def GetDispatcherAt (p : V) (w : World) (s : S) (y : R V) : Prop := Got (GetIn "self.dispatchers" "MultiPathXMLRPCServer" p w s) y fun o s => (∀ d, o = some d → y = (.ok d, s)) ∧ (o = none → Dt.Repr p w s y fun t s => y = (.error (builtinX "KeyError" ["LookupError"] t), s))
theorem opt_two {α β : Type} {o : Option α} {P : α → Prop} {Q : Prop} {y : R β} {f : Option α → R β} (h1 : ∀ a, P a ↔ y = f (some a)) (h2 : Q ↔ y = f none) : ((∀ a, o = some a → P a) ∧ (o = none → Q)) ↔ y = f o := by
  cases o with
  | some a => exact ⟨fun q => (h1 a).1 (q.1 a rfl), fun q => ⟨fun _ e => (by cases e; exact (h1 a).2 q), fun e => by cases e⟩⟩
  | none => exact ⟨fun q => h2.1 (q.2 rfl), fun q => ⟨fun _ e => (by cases e), fun _ => h2.2 q⟩⟩
theorem getDispatcher_iff {p w s y} : GetDispatcherAt p w s y ↔ y = getDispatcher p w s := by
  unfold getDispatcher; rw [bind_run]
  exact got_iff (fun _ => getIn_iff) fun o s => opt_two (f := fun o => (match o with | some d => return d | none => keyErr p : M V) w s) (fun _ => Iff.rfl) (by show _ ↔ y = keyErr p w s; unfold keyErr; rw [bind_run]; exact Dt.repr_iff fun _ _ => Iff.rfl)
/-- `dumps(Fault(1, t), encoding=self.encoding, allow_none=self.allow_none)` and its `.encode(...)` -/
def lowLevel (t : T) : M V := do
  let enc ← ownA "self.encoding" mp
  let a ← ownA "self.allow_none" mp
  respond (ownA "self.encoding" mp) (← call "dumps" [madeTwo "Fault" (.int 1) (.str t)] [(cs "encoding", enc), (cs "allow_none", a)])
def LowLevel (t : T) (w : World) (y : R V) (s : S) : Prop := Own s "self.encoding" "MultiPathXMLRPCServer" y fun enc => Own s "self.allow_none" "MultiPathXMLRPCServer" y fun a =>
  On (w.ask "dumps" [madeTwo "Fault" (.int 1) (.str t)] s [(cs "encoding", enc), (cs "allow_none", a)]) y fun r s => Respond "self.encoding" "MultiPathXMLRPCServer" r w s y
theorem lowLevel_iff {t w y s} : LowLevel t w y s ↔ y = lowLevel t w s := by unfold lowLevel; simp only [bind_run]; exact own_iff fun _ => own_iff fun _ => on_iff fun _ _ => respond_iff
/-- The KeyError of a path that has no dispatcher; its text, the repr of the path, is only made when it is asked for. -/
def noPathX : X := builtinX "KeyError" ["LookupError"] []
def noDispatcher (path : V) : M V := do
  let c ← strM (← call "type" [excObj noPathX])
  let t ← Dt.reprM path
  lowLevel (c ++ (58 :: t))
def askPath (data dispatch_method path : V) : M (Option V) := do match ← getIn "self.dispatchers" mp path with
  | some d => do return some (← method "_marshaled_dispatch" d [data, dispatch_method, path])
  | none => return none
def pathsMarshaled (data dispatch_method path : V) : M V := do
  match ← tryX (askPath data dispatch_method path) ["BaseException"] (fun e => do return some (← lowLevel (← twoTexts e))) with
  | some r => return r
  | none => noDispatcher path
def AskPath (data dm path : V) (w : World) (s : S) (z : R (Option V)) : Prop := Got (GetIn "self.dispatchers" "MultiPathXMLRPCServer" path w s) z fun o s =>
  (∀ d, o = some d → Got (Method "_marshaled_dispatch" d [data, dm, path] [] w s) z fun r s => z = (.ok (some r), s)) ∧ (o = none → z = (.ok none, s))
/-- The answer is that of the dispatcher of the path, which gets all three, as it is. Every exception of it, and of the lookup, a KeyboardInterrupt too, is dumped as a Fault with the code 1 and the texts of its type and of itself, and encoded; a path without a dispatcher is a KeyError, whose text is the repr of the path. -/
def PathsMarshaledAt (data dm path : V) (w : World) (s : S) (y : R V) : Prop := Tried (AskPath data dm path w s) ["BaseException"] y (fun e s => TwoTexts e w s y fun t s => LowLevel t w y s) fun o s => (∀ r, o = some r → y = (.ok r, s)) ∧
  (o = none → On (w.ask "type" [excObj (builtinX "KeyError" ["LookupError"] [])] s) y fun c s => Str c w s y fun c s => Dt.Repr path w s y fun t s => LowLevel (c ++ (cs ":" ++ t)) w y s)
theorem askPath_iff {d m p w s z} : AskPath d m p w s z ↔ z = askPath d m p w s := by
  unfold askPath; rw [bind_run]
  exact got_iff (fun _ => getIn_iff) fun o s => opt_two (f := fun o => (match o with | some x => do return some (← method "_marshaled_dispatch" x [d, m, p]) | none => return none : M (Option V)) w s) (fun _ => by dsimp only; rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => Iff.rfl) Iff.rfl
theorem then_self {α : Type} (r : R α) : (Then r fun a s => (.ok a, s)) = r := by rcases r with ⟨_ | _, _⟩ <;> rfl
theorem pathsMarshaled_iff {d m p w s y} : PathsMarshaledAt d m p w s y ↔ y = pathsMarshaled d m p w s := by
  unfold pathsMarshaled; rw [bind_run, try_run]
  refine Iff.trans ?_ (iff_of_eq (congrArg (y = ·) (else_ok (g := fun e s => (do return some (← lowLevel (← twoTexts e)) : M (Option V)) w s) (k := fun o s => (match o with | some r => return r | none => noDispatcher p : M V) w s) (g' := fun e s => Then (twoTexts e w s) fun t s => lowLevel t w s)
    fun e s => by simp only [bind_run, then_then]; congr 1; funext t s; exact then_self _).symm))
  refine tried_iff (fun _ => askPath_iff) (fun _ _ => twoTexts_iff fun _ _ => lowLevel_iff) fun o s => opt_two (f := fun o => (match o with | some r => return r | none => noDispatcher p : M V) w s) (fun _ => Iff.rfl) ?_
  show _ ↔ y = noDispatcher p w s
  unfold noDispatcher; simp only [bind_run]; exact on_iff fun _ _ => str_iff fun _ _ => Dt.repr_iff fun _ _ => lowLevel_iff

/-! ### CGIXMLRPCRequestHandler (:640-700) -/
def stdout : M V := Dt.modA "sys" "stdout"
/-- `sys.stdout.flush()`, `sys.stdout.buffer.write(v)`, `sys.stdout.buffer.flush()` -/
def putOut (v : V) : M V := do
  let _ ← method "flush" (← stdout) []
  let _ ← method "write" (← method ".buffer" (← stdout) []) [v]
  let _ ← method "flush" (← method ".buffer" (← stdout) []) []
  return .none
def PutOut (v : V) (w : World) (y : R V) (s : S) : Prop := Dt.OfMod s "sys" "stdout" y fun o => Got (Method "flush" o [] [] w s) y fun _ s => Dt.OfMod s "sys" "stdout" y fun o => Got (Method ".buffer" o [] [] w s) y fun b s => Got (Method "write" b [v] [] w s) y fun _ s =>
  Dt.OfMod s "sys" "stdout" y fun o => Got (Method ".buffer" o [] [] w s) y fun b s => Got (Method "flush" b [] [] w s) y fun _ s => y = (.ok .none, s)
theorem putOut_iff {v w y s} : PutOut v w y s ↔ y = putOut v w s := by
  unfold putOut stdout; simp only [bind_run]
  exact Dt.ofMod_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => Dt.ofMod_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Dt.ofMod_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
/-- The type, the length of v, an empty line, and v -/
def printed (type : String) (v : V) : M V := do
  let _ ← call "print" [.str (cs "Content-Type: " ++ cs type)]
  let n ← strM (← lenM v)
  let _ ← askAll [("print", [.str (cs "Content-Length: " ++ n)]), ("print", [])]
  putOut v
def Printed (type : String) (v : V) (w : World) (y : R V) (s : S) : Prop := On (w.ask "print" [.str (cs "Content-Type: " ++ cs type)] s) y fun _ s => Got (LenAt v w s) y fun n s => Str n w s y fun n s => Asks w y (PutOut v w y) [("print", [.str (cs "Content-Length: " ++ n)]), ("print", [])] s
theorem printed_iff {c v w y s} : Printed c v w y s ↔ y = printed c v w s := by unfold printed; simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => len_iff) fun _ _ => str_iff fun _ _ => asks_iff (fun _ => putOut_iff) _ _
def handleXmlrpc (request_text : V) : M V := do printed "text/xml" (← call "self._marshaled_dispatch" [request_text])
/-- The answer goes to the bytes of the standard output, behind the lines of text, which are flushed before it. -/
def HandleXmlrpcAt (t : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._marshaled_dispatch" [t] s) y fun r s => Printed "text/xml" r w y s
theorem handleXmlrpc_iff {t w s y} : HandleXmlrpcAt t w s y ↔ y = handleXmlrpc t w s := by unfold handleXmlrpc; rw [bind_run]; exact on_iff fun _ _ => printed_iff
/-- `DEFAULT_ERROR_MESSAGE % {...}` of http/server.py:92-111 -/
def errorPage (code message explain : String) : String := "<!DOCTYPE HTML>\n<html lang=\"en\">\n    <head>\n        <meta charset=\"utf-8\">\n        <style type=\"text/css\">\n            :root {\n                color-scheme: light dark;\n            }\n        </style>\n        <title>Error response</title>\n    </head>\n    <body>\n        <h1>Error response</h1>\n        <p>Error code: " ++
  code ++ "</p>\n        <p>Message: " ++ message ++ ".</p>\n        <p>Error code explanation: " ++ code ++ " - " ++ explain ++ ".</p>\n    </body>\n</html>\n"
def page400 : T := cs (errorPage "400" "Bad Request" "Bad request syntax or unsupported method")
def handleGet : M V := do
  let _ ← askAll [("print", [st "Status: 400 Bad Request"]), ("print", [st "Content-Type: text/html;charset=utf-8"]), ("print", [.str (cs "Content-Length: " ++ Bd.num page400.length)]), ("print", [])]
  putOut (bytesV page400)
/-- One page for the status 400, whatever was asked -/
def HandleGetAt (w : World) (s : S) (y : R V) : Prop := Asks w y (PutOut (bytesV (cs "<!DOCTYPE HTML>\n<html lang=\"en\">\n    <head>\n        <meta charset=\"utf-8\">\n        <style type=\"text/css\">\n            :root {\n                color-scheme: light dark;\n            }\n        </style>\n        <title>Error response</title>\n    </head>\n    <body>\n        <h1>Error response</h1>\n        <p>Error code: 400</p>\n        <p>Message: Bad Request.</p>\n        <p>Error code explanation: 400 - Bad request syntax or unsupported method.</p>\n    </body>\n</html>\n")) w y)
  [("print", [st "Status: 400 Bad Request"]), ("print", [st "Content-Type: text/html;charset=utf-8"]), ("print", [st "Content-Length: 468"]), ("print", [])] s
theorem page_text : page400 = cs "<!DOCTYPE HTML>\n<html lang=\"en\">\n    <head>\n        <meta charset=\"utf-8\">\n        <style type=\"text/css\">\n            :root {\n                color-scheme: light dark;\n            }\n        </style>\n        <title>Error response</title>\n    </head>\n    <body>\n        <h1>Error response</h1>\n        <p>Error code: 400</p>\n        <p>Message: Bad Request.</p>\n        <p>Error code explanation: 400 - Bad request syntax or unsupported method.</p>\n    </body>\n</html>\n" := by decide +kernel
theorem page_length : V.str (cs "Content-Length: " ++ Bd.num page400.length) = st "Content-Length: 468" := by decide +kernel
theorem handleGet_iff {w s y} : HandleGetAt w s y ↔ y = handleGet w s := by unfold handleGet HandleGetAt; rw [page_length, ← page_text, bind_run]; exact asks_iff (fun _ => putOut_iff) _ _
def readText (request_text : V) : M V := do
  let length ← tryX (do call "int" [← call "os.environ.get" [st "CONTENT_LENGTH", .none]]) ["ValueError", "TypeError"] fun _ => return .int (-1)
  let t ← (if request_text = .none then do method "read" (← Dt.modA "sys" "stdin") [length] else return request_text : M V)
  let _ ← call "self.handle_xmlrpc" [t]
  return .none
def handleRequest (request_text : V) : M V := if request_text = .none then do
    ifV (← cmpM .eq (← call "os.environ.get" [st "REQUEST_METHOD", .none]) (st "GET")) (do let _ ← call "self.handle_get"; return .none) (readText request_text)
  else readText request_text
def ReadText (t : V) (w : World) (y : R V) (s : S) : Prop := Got (fun z => Tried (fun x => On (w.ask "os.environ.get" [st "CONTENT_LENGTH", .none] s) x fun l s => x = w.ask "int" [l] s) ["ValueError", "TypeError"] z (fun _ s => z = (.ok (.int (-1)), s)) fun n s => z = (.ok n, s)) y fun n s =>
  (t = .none → Dt.OfMod s "sys" "stdin" y fun i => Got (Method "read" i [n] [] w s) y fun t s => On (w.ask "self.handle_xmlrpc" [t] s) y fun _ s => y = (.ok .none, s)) ∧ (¬t = .none → On (w.ask "self.handle_xmlrpc" [t] s) y fun _ s => y = (.ok .none, s))
/-- Without a text the method GET of the environment gets handle_get, and nothing is read. Else the text, when it is not given, is read from the standard input, as many characters as CONTENT_LENGTH says, or all, by -1, when this is no number or not there; it goes to handle_xmlrpc. A text that is given is taken, also when it is empty, whatever the method is. -/
def HandleRequestAt (t : V) (w : World) (s : S) (y : R V) : Prop := (t = .none → On (w.ask "os.environ.get" [st "REQUEST_METHOD", .none] s) y fun m s => Got (CmpAt .eq m (st "GET") w s) y fun r s => IfV r w s y (fun s => On (w.ask "self.handle_get" [] s) y fun _ s => y = (.ok .none, s)) (ReadText t w y)) ∧
  (¬t = .none → ReadText t w y s)
theorem readText_iff {t w y s} : ReadText t w y s ↔ y = readText t w s := by
  unfold readText; rw [bind_run]
  refine got_iff (fun z => ?_) fun n s => ?_
  · rw [try_run]; exact tried_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  · rw [bind_run, ite_run, then_ite]
    exact if_iff (by simp only [bind_run, then_then]; exact Dt.ofMod_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl)
theorem handleRequest_iff {t w s y} : HandleRequestAt t w s y ↔ y = handleRequest t w s := by
  unfold handleRequest; rw [ite_run]
  exact if_iff (by simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl) fun _ => readText_iff) readText_iff

/-! ### The documenting classes (:803-1000) -/
def docTitle : T := cs "XML-RPC Server Documentation"
def docWords : List (T × V) := [(cs "self.server_name", .str docTitle), (cs "self.server_documentation", st "This server exports the following methods through the XML-RPC protocol."), (cs "self.server_title", .str docTitle)]
def generatorInit : M V := do puts docWords; return .none
/-- What a new one says, until a setter changes it -/
def newDocs : List (T × V) := [(cs "self.server_name", st "XML-RPC Server Documentation"), (cs "self.server_documentation", st "This server exports the following methods through the XML-RPC protocol."), (cs "self.server_title", st "XML-RPC Server Documentation")]
def docServerInit (addr handler logRequests allow_none encoding bind use_builtin_types : V) : M V := do let _ ← serverInit addr handler logRequests allow_none encoding bind use_builtin_types; generatorInit
def DocServerInitAt (addr h l a e b u : V) (w : World) (s : S) (y : R V) : Prop := Got (ServerInitAt addr h l a e b u w s) y fun _ s => y = (.ok .none, s.put newDocs)
theorem docServerInit_iff {x h l a e b u w s y} : DocServerInitAt x h l a e b u w s y ↔ y = docServerInit x h l a e b u w s := by unfold docServerInit; rw [bind_run]; exact got_iff (fun _ => serverInit_iff) fun _ _ => Iff.rfl
def docCgiInit : M V := do let _ ← dispInit (.bool false) .none (.bool false); generatorInit
def DocCgiInitAt (w : World) (s : S) (y : R V) : Prop := y = (.ok .none, ((s.put [(cs "self.funcs", dictV []), (cs "the dict self.funcs", cls "a new dict"), (cs "self.instance", .none), (cs "self.allow_none", .bool false)]).put [(cs "self.encoding", st "utf-8"), (cs "self.use_builtin_types", .bool false)]).put newDocs)
theorem docCgiInit_iff {w s y} : DocCgiInitAt w s y ↔ y = docCgiInit w s := by
  refine iff_of_eq (congrArg (y = ·) ?_)
  have h := (dispInit_iff (a := .bool false) (e := .none) (b := .bool false) (w := w) (s := s) (y := dispInit (.bool false) .none (.bool false) w s)).2 rfl
  have h : dispInit (.bool false) .none (.bool false) w s = _ := (h.2 (by decide)).2 (fun n e => by cases e) |>.2 (by decide)
  unfold docCgiInit; rw [bind_run, h]; rfl
def docCgiGet : M V := do printed "text/html" (← encodeV (← call "self.generate_html_documentation") [st "utf-8"])
def DocCgiGetAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.generate_html_documentation" [] s) y fun d s => Got (EncodeV d [st "utf-8"] w s) y fun r s => Printed "text/html" r w y s
theorem docCgiGet_iff {w s y} : DocCgiGetAt w s y ↔ y = docCgiGet w s := by unfold docCgiGet; simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => encodeV_iff) fun _ _ => printed_iff
/-- The end of a with statement whose body raised e -/
def leaveWith (f : V) (e : X) : M V := do ifV (← call "__exit__" [f, excObj e]) (return .none) (raise e)
def getCss (_url : V) : M V := do
  let here ← call "os.path.dirname" [← call "os.path.realpath" [cls "__file__"]]
  let path ← call "os.path.join" [here, st "..", st "pydoc_data", st "_pydoc.css"]
  let f ← call "open" [path] [(cs "mode", st "rb")]
  let fp ← call "__enter__" [f]
  fun w s => match method "read" fp [] [] w s with
    | (.ok v, s) => (do let _ ← call "__exit__" [f, .none]; return v : M V) w s
    | (.error e, s) => leaveWith f e w s
/-- The bytes of pydoc_data/_pydoc.css beside the folder of this file, for every url, which is not looked at; the file is closed, also when the reading raises. -/
def GetCssAt (_url : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.realpath" [cls "__file__"] s) y fun p s => On (w.ask "os.path.dirname" [p] s) y fun d s => On (w.ask "os.path.join" [d, st "..", st "pydoc_data", st "_pydoc.css"] s) y fun p s =>
  On (w.ask "open" [p] s [(cs "mode", st "rb")]) y fun f s => On (w.ask "__enter__" [f] s) y fun fp s => ∀ x, Method "read" fp [] [] w s x → (∀ v s, x = (.ok v, s) → On (w.ask "__exit__" [f, .none] s) y fun _ s => y = (.ok v, s)) ∧
    ∀ e s, x = (.error e, s) → On (w.ask "__exit__" [f, excObj e] s) y fun t s => IfV t w s y (fun s => y = (.ok .none, s)) fun s => y = (.error e, s)
theorem getCss_iff {u w s y} : GetCssAt u w s y ↔ y = getCss u w s := by
  unfold getCss; simp only [bind_run]
  refine on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun f _ => on_iff fun fp s => ?_
  simp only [method_iff, forall_eq]
  rcases method "read" fp [] [] w s with ⟨e | v, t⟩
  · refine Iff.trans ⟨fun q => q.2 e t rfl, fun q => ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h; exact q)⟩⟩ ?_
    dsimp only; unfold leaveWith; rw [bind_run]; exact on_iff fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
  · refine Iff.trans ⟨fun q => q.1 v t rfl, fun q => ⟨fun _ _ h => (by cases h; exact q), fun _ _ h => (by cases h)⟩⟩ ?_
    dsimp only; exact on_iff fun _ _ => Iff.rfl
abbrev dh (n : String) : M V := ownA n "DocXMLRPCRequestHandler"
abbrev Dh {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Own s n "DocXMLRPCRequestHandler" y K
/-- `v.endswith('.css')` -/
def isCss (v : V) : M V := match textOf v with
  | some t => return .bool (decide (cs ".css" <:+ t))
  | none => if (rawOf v).isSome = true then raise (typeX (cs "endswith first arg must be bytes or a tuple of bytes, not str")) else method "endswith" v [st ".css"]
def IsCss (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, textOf v = some t → y = (.ok (.bool (decide (cs ".css" <:+ t))), s)) ∧ (textOf v = none →
  ((rawOf v).isSome = true → y = (.error (typeX (cs "endswith first arg must be bytes or a tuple of bytes, not str")), s)) ∧ (¬(rawOf v).isSome = true → Method "endswith" v [st ".css"] [] w s y))
theorem isCss_iff {v w s y} : IsCss v w s y ↔ y = isCss v w s := by
  refine (optR_iff (p := fun t => (.ok (.bool (decide (cs ".css" <:+ t))), s)) (q := (if (rawOf v).isSome = true then raise (typeX (cs "endswith first arg must be bytes or a tuple of bytes, not str")) else method "endswith" v [st ".css"] : M V) w s)
    (fun _ => Iff.rfl) ?_).trans (iff_of_eq (congrArg (y = ·) ?_))
  · rw [ite_run]; exact if_iff Iff.rfl method_iff
  · unfold isCss; cases textOf v <;> rfl
def sendPage (type : String) (r : V) : M V := do
  let _ ← askAll [("self.send_response", [.int 200]), ("self.send_header", [st "Content-Type", .str (cs type ++ cs "; charset=UTF-8")])]
  let n ← strM (← lenM r)
  let _ ← askAll [("self.send_header", [st "Content-length", .str n]), ended_]
  let _ ← method "write" (← dh "self.wfile") [r]
  return .none
def SendPage (type : String) (r : V) (w : World) (y : R V) (s : S) : Prop := Asks w y (fun s => Got (LenAt r w s) y fun n s => Str n w s y fun n s => Asks w y (fun s => Dh s "self.wfile" y fun f => Got (Method "write" f [r] [] w s) y fun _ s => y = (.ok .none, s))
  [("self.send_header", [st "Content-length", .str n]), ("self.end_headers", [])] s) [("self.send_response", [.int 200]), ("self.send_header", [st "Content-Type", .str (cs type ++ cs "; charset=UTF-8")])] s
theorem sendPage_iff {c r w y s} : SendPage c r w y s ↔ y = sendPage c r w s := by
  unfold sendPage; rw [bind_run]
  refine asks_iff (fun s => ?_) _ _
  simp only [bind_run]
  exact got_iff (fun _ => len_iff) fun _ _ => str_iff fun _ _ => asks_iff (fun _ => own_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl) _ _
def doGet : M V := do
  ifV (← call "self.is_rpc_path_valid")
    (do ifV (← isCss (← dh "self.path")) (do sendPage "text/css" (← call "self._get_css" [← dh "self.path"])) (do sendPage "text/html" (← encodeV (← method "generate_html_documentation" (← dh "self.server") []) [st "utf-8"])))
    (do let _ ← call "self.report_404"; return .none)
/-- A path that is not right gets report_404. A path that ends in '.css' gets the style sheet, every other one the documentation of the server, with the status 200, the type and the length. No exception is caught, and one of making the page comes before the status. -/
def DoGetAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.is_rpc_path_valid" [] s) y fun v s => IfV v w s y
  (fun s => Dh s "self.path" y fun p => Got (IsCss p w s) y fun c s => IfV c w s y (fun s => Dh s "self.path" y fun p => On (w.ask "self._get_css" [p] s) y fun r s => SendPage "text/css" r w y s)
    fun s => Dh s "self.server" y fun v => Got (Method "generate_html_documentation" v [] [] w s) y fun d s => Got (EncodeV d [st "utf-8"] w s) y fun r s => SendPage "text/html" r w y s)
  fun s => On (w.ask "self.report_404" [] s) y fun _ s => y = (.ok .none, s)
theorem doGet_iff {w s y} : DoGetAt w s y ↔ y = doGet w s := by
  unfold doGet; rw [bind_run]
  refine on_iff fun _ _ => ifV_iff (fun _ => ?_) fun _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
  simp only [bind_run]
  exact own_iff fun _ => got_iff (fun _ => isCss_iff) fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact own_iff fun _ => on_iff fun _ _ => sendPage_iff) fun _ => by simp only [bind_run]; exact own_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => encodeV_iff) fun _ _ => sendPage_iff
def pageText (title contents : T) : T := cs "<!DOCTYPE>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n<title>Python: " ++ (title ++ (cs "</title>\n<link rel=\"stylesheet\" type=\"text/css\" href=\"/pydoc.css\"></head><body>" ++ (contents ++ cs "</body></html>")))
def htmlPage (title contents : V) : M V := do return .str (pageText (← strM title) (← strM contents))
/-- The title and the contents are written as they are, without an escape. -/
def HtmlPageAt (t c : V) (w : World) (s : S) (y : R V) : Prop := Str t w s y fun t s => Str c w s y fun c s =>
  y = (.ok (.str (cs "<!DOCTYPE>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n<title>Python: " ++ (t ++ (cs "</title>\n<link rel=\"stylesheet\" type=\"text/css\" href=\"/pydoc.css\"></head><body>" ++ (c ++ cs "</body></html>"))))), s)
theorem htmlPage_iff {t c w s y} : HtmlPageAt t c w s y ↔ y = htmlPage t c w s := by unfold htmlPage; simp only [bind_run]; exact str_iff fun _ _ => str_iff fun _ _ => Iff.rfl
/-! ExampleService (:982-990), which is only there when the file is run as a program -/
def getData : M V := return st "42"
def currentTime : M V := call "datetime.datetime.now"
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
