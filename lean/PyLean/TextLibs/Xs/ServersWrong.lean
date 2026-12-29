import PyLean.TextLibs.Xs.HandlerWrong
import PyLean.TextLibs.Xs.Servers

/-! The laws of the servers and of the CGI handler of Lib/xmlrpc/server.py for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

abbrev Start := V → V → V → V → V → V → V → M V
/-- The seven arguments of a server; the class of the handlers has the name c when it is left out. -/
def InitLaw (c : String) (At : V → V → V → V → V → V → V → World → S → R V → Prop) (p : V → O → O → O → O → O → O → M V) : Prop := ∀ x h l a e b u h' l' a' e' b' u', Arg h (cls c) h' → Arg l (.bool true) l' → Arg a (.bool false) a' → Arg e .none e' → Arg b (.bool true) b' → Arg u (.bool false) u' →
  ∀ w s, At x h' l' a' e' b' u' w s (p x h l a e b u w s)
def given (c : String) (f : Start) (x : V) (h l a e b u : O) : M V := f x (dflt h (cls c)) (dflt l (.bool true)) (dflt a (.bool false)) (dflt e .none) (dflt b (.bool true)) (dflt u (.bool false))
theorem given_law {c At f} (h : ∀ {x h l a e b u w s y}, At x h l a e b u w s y ↔ y = f x h l a e b u w s) : InitLaw c At (given c f) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 _ _ => by
  rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4, arg_iff.1 h5, arg_iff.1 h6]; exact h.2 rfl
def PathsMarshaledLaw (p : V → O → O → M V) : Prop := ∀ d m k m' k', Arg m .none m' → Arg k .none k' → ∀ w s, PathsMarshaledAt d m' k' w s (p d m k w s)
def pathsMarshaledA (d : V) (m k : O) : M V := pathsMarshaled d (dflt m .none) (dflt k .none)
/-- `CGIXMLRPCRequestHandler(allow_none, encoding, use_builtin_types)`: the dispatcher and nothing more -/
def cgiInitA (a e b : O) : M V := dispInit (dflt a (.bool false)) (dflt e .none) (dflt b (.bool false))
def HandleRequestLaw (p : O → M V) : Prop := ∀ t t', Arg t .none t' → ∀ w s, HandleRequestAt t' w s (p t w s)
def handleRequestA (t : O) : M V := handleRequest (dflt t .none)
def simple : String := "SimpleXMLRPCRequestHandler"
def ServersHere : Prop := InitLaw "SimpleXMLRPCRequestHandler" ServerInitAt (given simple serverInit) ∧ InitLaw "SimpleXMLRPCRequestHandler" PathsInitAt (given simple pathsInit) ∧ L2 AddDispatcherAt addDispatcher ∧ L1 GetDispatcherAt getDispatcher ∧ PathsMarshaledLaw pathsMarshaledA ∧
  DispInitLaw cgiInitA ∧ L1 HandleXmlrpcAt handleXmlrpc ∧ L0 HandleGetAt handleGet ∧ HandleRequestLaw handleRequestA
theorem serversHere : ServersHere := ⟨given_law serverInit_iff, given_law pathsInit_iff, fun _ _ _ _ => addDispatcher_iff.2 rfl, fun _ _ _ => getDispatcher_iff.2 rfl, fun _ _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact pathsMarshaled_iff.2 rfl,
  fun _ _ _ _ _ _ h1 h2 h3 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact dispInit_iff.2 rfl, fun _ _ _ => handleXmlrpc_iff.2 rfl, fun _ _ => handleGet_iff.2 rfl, fun _ _ h _ _ => by rw [arg_iff.1 h]; exact handleRequest_iff.2 rfl⟩

/-! ### The servers -/
def iN : List String := ["the dict self.funcs", "the dict self.dispatchers", "self.logRequests", "self.funcs", "self.encoding", "self.allow_none", "self.use_builtin_types", "self.dispatchers", "self.server_name", "self.server_title", "self.server_documentation"]
theorem init_wrong {c At f} {p : V → O → O → O → O → O → O → M V} (h : ∀ {x h l a e b u w s y}, At x h l a e b u w s y ↔ y = f x h l a e b u w s) (a e b : O) (d : look iN (p (.int 1) none none a e b none (tell []) (have_ [])) ≠ look iN (given c f (.int 1) none none a e b none (tell []) (have_ []))) : ¬InitLaw c At p :=
  fun L => law_wrong (fun _ _ _ => h) iN _ _ d (L _ _ _ _ _ _ _ _ _ _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
def utf : O := some (st "latin-1")
/-- No request is logged. -/
theorem serverInit_wrong1 : ¬InitLaw simple ServerInitAt (fun x h _ => given simple serverInit x h (some (.bool false))) := init_wrong serverInit_iff none none none (by decide +kernel)
/-- bind_and_activate is not handed on. -/
theorem serverInit_wrong2 : ¬InitLaw simple ServerInitAt (fun x h l a e _ => given simple serverInit x h l a e none) := init_wrong serverInit_iff none none (some (.bool false)) (by decide +kernel)
/-- allow_none and the encoding, one for the other -/
theorem serverInit_wrong3 : ¬InitLaw simple ServerInitAt (fun x h l a e => given simple serverInit x h l e a) := init_wrong serverInit_iff (some (.bool true)) utf none (by decide +kernel)
theorem serverInit_wrong4 : ¬InitLaw simple ServerInitAt (given "BaseHTTPRequestHandler" serverInit) := init_wrong serverInit_iff none none none (by decide +kernel)
theorem pathsInit_wrong1 : ¬InitLaw simple PathsInitAt (given simple serverInit) := init_wrong pathsInit_iff none none none (by decide +kernel)
theorem pathsInit_wrong2 : ¬InitLaw simple PathsInitAt (fun x h l a e b u => do let _ ← given simple pathsInit x h l a e b u; putA "self.encoding" (dflt e .none)) := init_wrong pathsInit_iff none none none (by decide +kernel)
/-- None is kept as an encoding, and no other. -/
theorem pathsInit_wrong3 : ¬InitLaw simple PathsInitAt (fun x h l a _ => given simple pathsInit x h l a none) := init_wrong pathsInit_iff none utf none (by decide +kernel)
/-- The dict of the dispatchers that is there is emptied. -/
theorem pathsInit_wrong4 : ¬InitLaw simple PathsInitAt (fun x h l a e b u => emptied "self.dispatchers" (given simple pathsInit x h l a e b u)) := init_wrong pathsInit_iff none none none (by decide +kernel)
def e0S : S := have_ []
def dN2 : List String := ["self.dispatchers"]
def dS : S := have_ [("self.dispatchers", dictV [(st "/a", .obj 1)]), ("self.encoding", st "utf-8"), ("self.allow_none", .bool false)]
theorem add_wrong {p : V → V → M V} (k : V) (d : look dN2 (p k (.obj 2) (tell []) dS) ≠ look dN2 (addDispatcher k (.obj 2) (tell []) dS)) : ¬L2 AddDispatcherAt p := no2 addDispatcher_iff _ _ dN2 _ _ d
/-- The answer is None. -/
theorem addDispatcher_wrong1 : ¬L2 AddDispatcherAt (fun k v => do let _ ← addDispatcher k v; return .none) := add_wrong (st "/b") (by decide +kernel)
/-- An old one stays. -/
theorem addDispatcher_wrong2 : ¬L2 AddDispatcherAt (fun k v => do match ← getIn "self.dispatchers" mp k with | some o => return o | none => addDispatcher k v) := add_wrong (st "/a") (by decide +kernel)
theorem addDispatcher_wrong3 : ¬L2 AddDispatcherAt (fun k v => do let _ ← putA "self.dispatchers" (dictV []); addDispatcher k v) := add_wrong (st "/b") (by decide +kernel)
/-- The hash of a path puts an empty dict in the place of dispatchers. -/
def swapD : World := ⟨fun _ s => (.ok (.int 1), (s.put [(cs "self.dispatchers", dictV []), (cs "the dict self.dispatchers", .int 1), (cs "the former self.dispatchers ", (s.attrs (cs "self.dispatchers")).getD .none)]).attrs), fun _ _ => ([], none)⟩
/-- The dict is loaded after the hash, so that the dispatcher goes into the new one. -/
theorem addDispatcher_wrong5 : ¬L2 AddDispatcherAt (fun k v => do let _ ← hashAs "dict key" k; let l ← dictA "self.dispatchers" mp; let _ ← putA "self.dispatchers" (dictV (l ++ [(k, v)])); return v) :=
  no2 addDispatcher_iff (.obj 3) (.obj 2) ["self.dispatchers", "the former self.dispatchers "] swapD dS (by decide +kernel)
/-- The new dict is asked. -/
theorem getDispatcher_wrong5 : ¬L1 GetDispatcherAt (fun k => do let _ ← hashAs "dict key" k; match findIn e0S k (← dictA "self.dispatchers" mp) with | some v => return v | none => keyErr k) :=
  no1 getDispatcher_iff (.obj 3) [] swapD (have_ [("self.dispatchers", dictV [(.obj 3, .obj 1)])]) (by decide +kernel)
theorem get_wrong {p : V → M V} (k : V) (d : look dN2 (p k (tell []) dS) ≠ look dN2 (getDispatcher k (tell []) dS)) : ¬L1 GetDispatcherAt p := no1 getDispatcher_iff _ dN2 _ _ d
theorem getDispatcher_wrong1 : ¬L1 GetDispatcherAt (fun k => do return (← getIn "self.dispatchers" mp k).getD .none) := get_wrong (st "/b") (by decide +kernel)
/-- The dispatcher is taken away. -/
theorem getDispatcher_wrong2 : ¬L1 GetDispatcherAt (fun k => do let r ← getDispatcher k; let _ ← putA "self.dispatchers" (dictV []); return r) := get_wrong (st "/a") (by decide +kernel)
/-- A path without a dispatcher has that of '/a'. -/
theorem getDispatcher_wrong3 : ¬L1 GetDispatcherAt (fun k => tryX (getDispatcher k) ["KeyError"] fun _ => getDispatcher (st "/a")) := get_wrong (st "/b") (by decide +kernel)
theorem paths_wrong {p : V → O → O → M V} (k : O) (l) (d : look [] (p (.int 1) (some (.int 2)) k (tell l) dS) ≠ look [] (pathsMarshaledA (.int 1) (some (.int 2)) k (tell l) dS)) : ¬PathsMarshaledLaw p := fun L => law_wrong (fun _ _ _ => pathsMarshaled_iff) [] _ _ d (L _ _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
def ka : O := some (st "/a")
/-- dispatch_method is not handed on. -/
theorem pathsMarshaled_wrong1 : ¬PathsMarshaledLaw (fun d _ k => pathsMarshaledA d none k) := paths_wrong ka [] (by decide +kernel)
/-- A KeyboardInterrupt goes on. -/
theorem pathsMarshaled_wrong2 : ¬PathsMarshaledLaw (fun d m k => do match ← tryX (askPath d (dflt m .none) (dflt k .none)) ["Exception"] (fun e => do return some (← lowLevel (← twoTexts e))) with | some r => return r | none => noDispatcher (dflt k .none)) := paths_wrong ka [.error KI] (by decide +kernel)
/-- A path without a dispatcher is an exception. -/
theorem pathsMarshaled_wrong3 : ¬PathsMarshaledLaw (fun d m k => do let _ ← getDispatcher (dflt k .none); pathsMarshaledA d m k) := paths_wrong none [] (by decide +kernel)
/-- The Fault has the code 0. -/
theorem pathsMarshaled_wrong4 : ¬PathsMarshaledLaw (fun d m k => relog "dumps" (fun c => { c with args := [madeTwo "Fault" (.int 0) (st "x")] }) (pathsMarshaledA d m k)) := paths_wrong none [] (by decide +kernel)
/-- The bytes of the dispatcher are encoded again. -/
theorem pathsMarshaled_wrong5 : ¬PathsMarshaledLaw (fun d m k => do let r ← pathsMarshaledA d m k; call "encode" [r]) := paths_wrong ka [ok (bytesV (cs "r"))] (by decide +kernel)

/-! ### CGIXMLRPCRequestHandler -/
theorem cgi_wrong {p : O → O → O → M V} (a e b : O) (d : look iN (p a e b (tell []) (have_ [])) ≠ look iN (cgiInitA a e b (tell []) (have_ []))) : ¬DispInitLaw p := fun L => law_wrong (fun _ _ _ => dispInit_iff) iN _ _ d (L _ _ _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
theorem cgiInit_wrong1 : ¬DispInitLaw (fun a e _ => cgiInitA a e none) := cgi_wrong none none (some (.bool true)) (by decide +kernel)
theorem cgiInit_wrong2 : ¬DispInitLaw (fun a _ b => cgiInitA a none b) := cgi_wrong none utf none (by decide +kernel)
theorem cgiInit_wrong3 : ¬DispInitLaw (fun a e b => cgiInitA (a.or (some (.bool true))) e b) := cgi_wrong none none none (by decide +kernel)
def ioS : S := have_ [("sys.stdout", .obj 1), ("sys.stdin", .obj 2)]
theorem xmlrpc_wrong {p : V → M V} (d : look [] (p (st "t") (tell [ok (bytesV (cs "abc"))]) ioS) ≠ look [] (handleXmlrpc (st "t") (tell [ok (bytesV (cs "abc"))]) ioS)) : ¬L1 HandleXmlrpcAt p := no1 handleXmlrpc_iff _ [] _ _ d
/-- The bytes go out before the lines of text. -/
theorem handleXmlrpc_wrong1 : ¬L1 HandleXmlrpcAt (fun t => do
    let r ← call "self._marshaled_dispatch" [t]
    let _ ← askAll [("print", [st "Content-Type: text/xml"]), ("print", [st "Content-Length: 3"]), ("print", [])]
    let _ ← method "write" (← method ".buffer" (← stdout) []) [r]
    let _ ← method "flush" (← method ".buffer" (← stdout) []) []
    return .none) := xmlrpc_wrong (by decide +kernel)
theorem handleXmlrpc_wrong2 : ¬L1 HandleXmlrpcAt (fun t => do printed "text/html" (← call "self._marshaled_dispatch" [t])) := xmlrpc_wrong (by decide +kernel)
/-- Without the empty line -/
theorem handleXmlrpc_wrong3 : ¬L1 HandleXmlrpcAt (fun t w s => match handleXmlrpc t w s with | (r, s) => (r, { s with log := s.log.filter fun c => !(c.fn == cs "print" && c.args.isEmpty) })) := xmlrpc_wrong (by decide +kernel)
def gets : List A := [ok .none, ok .none, ok .none, ok .none, ok .none, ok (.obj 3), ok .none, ok (.obj 3), ok .none]
theorem get_wrong' {p : M V} (d : look [] (p (tell gets) ioS) ≠ look [] (handleGet (tell gets) ioS)) : ¬L0 HandleGetAt p := no0 handleGet_iff [] _ _ d
theorem handleGet_wrong1 : ¬L0 HandleGetAt (relog "print" (fun c => if c.args = [st "Status: 400 Bad Request"] then { c with args := [st "Status: 501 Not Implemented"] } else c) handleGet) := get_wrong' (by decide +kernel)
/-- The page is written as a text. -/
theorem handleGet_wrong2 : ¬L0 HandleGetAt (relog "write" (fun c => { c with args := c.args.take 1 ++ [.str page400] }) handleGet) := get_wrong' (by decide +kernel)
/-- The type without the charset -/
theorem handleGet_wrong3 : ¬L0 HandleGetAt (relog "print" (fun c => if c.args = [st "Content-Type: text/html;charset=utf-8"] then { c with args := [st "Content-Type: text/html"] } else c) handleGet) := get_wrong' (by decide +kernel)
theorem request_wrong' {p : O → M V} (t : O) (l) (d : look [] (p t (tell l) ioS) ≠ look [] (handleRequestA t (tell l) ioS)) : ¬HandleRequestLaw p := fun L => law_wrong (fun _ _ _ => handleRequest_iff) [] _ _ d (L _ _ (arg_iff.2 rfl) _ _)
/-- A text that is given is not looked at for the method GET. -/
theorem handleRequest_wrong1 : ¬HandleRequestLaw (fun t => do ifV (← cmpM .eq (← call "os.environ.get" [st "REQUEST_METHOD", .none]) (st "GET")) (do let _ ← call "self.handle_get"; return .none) (readText (dflt t .none))) := request_wrong' (some (st "x")) [okS "GET"] (by decide +kernel)
/-- An empty text is none. -/
theorem handleRequest_wrong2 : ¬HandleRequestLaw (fun t => do ifV (dflt t .none) (handleRequestA t) (handleRequestA none)) := request_wrong' (some (st "")) [okS "GET"] (by decide +kernel)
/-- Without a length nothing is read. -/
theorem handleRequest_wrong3 : ¬HandleRequestLaw (fun t => relog "read" (fun c => if c.args = [.obj 2, .int (-1)] then { c with args := [.obj 2, .int 0] } else c) (handleRequestA t)) := request_wrong' none [okS "POST", ok .none, .error (typeX (cs "x"))] (by decide +kernel)
/-- A length that is no number is an exception. -/
theorem handleRequest_wrong4 : ¬HandleRequestLaw (fun t => do let _ ← tryX (handleRequestA t) [] fun _ => return .none; let n ← call "os.environ.get" [st "CONTENT_LENGTH", .none]; call "int" [n]) := request_wrong' none [okS "GET"] (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
