import PyLean.TextLibs.Hs.Serve
import PyLean.TextLibs.Hs.Wrong

/-! Lib/http/server.py: the laws of Hs/Serve.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### HTTPServer, HTTPSServer -/
def ServerBindL (p : V → M V) : Prop := Obeys ServerBindAt p
def sbW (a : V) (b : A := ok) : World := slW [("server_address", .ok a)] [("socketserver.TCPServer.server_bind", [b]), ("socket.getfqdn", [.ok (st "full")])]
def v6 : V := V.list [st "::1", .int 80, .int 0, .int 0]
theorem serverBind_wrong {p : V → M V} (a b) (d : look [] (p me1 (sbW a b) s0) ≠ look [] (serverBind me1 (sbW a b) s0)) : ¬ServerBindL p := not_obeys (f := serverBind) (fun _ _ _ _ => serverBind_iff) [] _ _ s0 d
/-- An address of IPv6 has four parts. -/
theorem serverBind_wrong1 : ¬ServerBindL (fun o => do let _ ← call "socketserver.TCPServer.server_bind" [o]; let (h, p) ← unpackTwo (← readP o "server_address"); let _ ← setV o "server_name" (← call "socket.getfqdn" [h]); let _ ← setV o "server_port" p; return .none) := serverBind_wrong v6 ok (by decide +kernel)
theorem serverBind_wrong2 : ¬ServerBindL (fun o => setAs "server_name" (st "::1") (serverBind o)) := serverBind_wrong v6 ok (by decide +kernel)
theorem serverBind_wrong3 : ¬ServerBindL (fun o => noSet "server_port" (serverBind o)) := serverBind_wrong v6 ok (by decide +kernel)
theorem serverBind_wrong4 : ¬ServerBindL (fun o => passes "OSError" (serverBind o)) := serverBind_wrong v6 ose (by decide +kernel)
def HttpsInitL (p : V × HttpsArgs → M V) : Prop := Obeys HttpsInitAt p
def hiA (b l : Option V := none) : V × HttpsArgs := (me1, { addr := .obj 2, handler := .obj 3, certfile := st "c", keyfile := some (st "k"), password := some (st "p"), bind := b, alpn := l })
theorem httpsInit_wrong {p : V × HttpsArgs → M V} (a i) (d : look [] (p a (slW [] [("import", [i])]) s0) ≠ look [] (httpsInit a (slW [] [("import", [i])]) s0)) : ¬HttpsInitL p := not_obeys (f := httpsInit) (fun _ _ _ _ => httpsInit_iff) [] _ _ s0 d
theorem httpsInit_wrong1 : ¬HttpsInitL (fun a => httpsInit (a.1, { a.2 with bind := none })) := httpsInit_wrong (hiA (some (.bool false))) (o 4) (by decide +kernel)
/-- A default that is not a new list -/
theorem httpsInit_wrong2 : ¬HttpsInitL (fun a => httpsInit (a.1, { a.2 with alpn := some (dflt a.2.alpn (V.list [st "http/1.1"])) })) := httpsInit_wrong hiA (o 4) (by decide +kernel)
/-- An empty list is taken as None. -/
theorem httpsInit_wrong3 : ¬HttpsInitL (fun a => httpsInit (a.1, { a.2 with alpn := if a.2.alpn = some (listV []) then none else a.2.alpn })) := httpsInit_wrong (hiA none (some (listV []))) (o 4) (by decide +kernel)
theorem httpsInit_wrong4 : ¬HttpsInitL (fun a => httpsInit (a.1, { a.2 with keyfile := a.2.password, password := a.2.keyfile })) := httpsInit_wrong hiA (o 4) (by decide +kernel)
/-- The ImportError goes on. -/
theorem httpsInit_wrong5 : ¬HttpsInitL (fun a => do let _ ← call "import" [st "ssl"]; httpsInit a) := httpsInit_wrong hiA (oops "ImportError") (by decide +kernel)
def ServerActivateL (p : V → M V) : Prop := Obeys ServerActivateAt p
def saW : World := slW [("socket", o 4)] [("_create_context", [o 5]), ("wrap_socket", [o 6])]
theorem serverActivate_wrong {p : V → M V} (d : look [] (p me1 saW s0) ≠ look [] (serverActivate me1 saW s0)) : ¬ServerActivateL p := not_obeys (f := serverActivate) (fun _ _ _ _ => serverActivate_iff) [] _ _ s0 d
theorem serverActivate_wrong1 : ¬ServerActivateL (fun o => noKw "wrap_socket" (serverActivate o)) := serverActivate_wrong (by decide +kernel)
theorem serverActivate_wrong2 : ¬ServerActivateL (fun o => noSet "socket" (serverActivate o)) := serverActivate_wrong (by decide +kernel)
theorem serverActivate_wrong3 : ¬ServerActivateL (fun o => skip "super().server_activate" (serverActivate o)) := serverActivate_wrong (by decide +kernel)
def CreateContextL (p : V → M V) : Prop := Obeys CreateContextAt p
def ccW : World := slW [("ssl", o 4), ("Purpose", o 5), ("CLIENT_AUTH", o 6), ("SERVER_AUTH", o 7), ("certfile", .ok (st "c")), ("keyfile", .ok (st "k")), ("password", .ok (st "p")), ("alpn_protocols", .ok (listV [st "a"]))] [("create_default_context", [o 8])]
theorem createContext_wrong {p : V → M V} (d : look [] (p me1 ccW s0) ≠ look [] (createContext me1 ccW s0)) : ¬CreateContextL p := not_obeys (f := createContext) (fun _ _ _ _ => createContext_iff) [] _ _ s0 d
theorem createContext_wrong1 : ¬CreateContextL (fun o => attrAs "CLIENT_AUTH" "SERVER_AUTH" (createContext o)) := createContext_wrong (by decide +kernel)
theorem createContext_wrong2 : ¬CreateContextL (fun o => giving "load_cert_chain" (fun l => l.take 2) (createContext o)) := createContext_wrong (by decide +kernel)
theorem createContext_wrong3 : ¬CreateContextL (fun o => skip "set_alpn_protocols" (createContext o)) := createContext_wrong (by decide +kernel)
theorem createContext_wrong4 : ¬CreateContextL (fun o => lost (createContext o)) := createContext_wrong (by decide +kernel)

/-! ### nobody_uid, executable, _get_best_family, _make_server -/
def NobodyUidL (p : Unit → M V) : Prop := Obeys NobodyUidAt p
def nbS (v : V) : S := have_ [("server.nobody", v)]
def nbW (i : A := o 4) (n : A := .error KeyE) : World := slW [] [("import", [i]), ("getpwnam", [n]), ("getpwall", [.ok (V.list [.obj 5, .obj 6, .obj 7])]), ("[]", [.ok (.int 3), .ok (.int 9), .ok (.int 4)])]
theorem nobodyUid_wrong {p : Unit → M V} (w v) (d : look ["server.nobody"] (p () w (nbS v)) ≠ look ["server.nobody"] (nobodyUid () w (nbS v))) : ¬NobodyUidL p := not_obeys (f := nobodyUid) (fun _ _ _ _ => nobodyUid_iff) _ _ w _ d
/-- The number is not kept. -/
theorem nobodyUid_wrong1 : ¬NobodyUidL (fun a w s => match nobodyUid a w s with | (r, s') => (r, { s' with attrs := s.attrs })) := nobodyUid_wrong nbW .none (by decide +kernel)
/-- -1 is kept. -/
theorem nobodyUid_wrong2 : ¬NobodyUidL (fun a => do let r ← nobodyUid a; set "server.nobody" r; return r) := nobodyUid_wrong (nbW (oops "ImportError")) .none (by decide +kernel)
/-- The largest number itself, which is one of a user -/
theorem nobodyUid_wrong3 : ¬NobodyUidL (fun a => do let r ← nobodyUid a; if r = .int 10 then do set "server.nobody" (.int 9); return .int 9 else return r) := nobodyUid_wrong nbW .none (by decide +kernel)
/-- One more than the last user -/
theorem nobodyUid_wrong4 : ¬NobodyUidL (fun a => do let r ← nobodyUid a; if r = .int 10 then do set "server.nobody" (.int 5); return .int 5 else return r) := nobodyUid_wrong nbW .none (by decide +kernel)
/-- `if nobody is not None` -/
theorem nobodyUid_wrong5 : ¬NobodyUidL (fun a => do let v ← heldM "server.nobody" noNobody; if v ≠ .none then return v else nobodyUid a) := nobodyUid_wrong nbW (.int 0) (by decide +kernel)
/-- A text has no member 2, whatever its length is. -/
theorem nobodyUid_wrong6 : ¬NobodyUidL (fun a => retold (fun _ => cs "string indices must be integers, not 'str'") (nobodyUid a)) := nobodyUid_wrong (nbW (o 4) (.ok (st "ab"))) .none (by decide +kernel)
theorem nobodyUid_wrong7 : ¬NobodyUidL (fun a => onAnswer (fun _ => st "b") (nobodyUid a)) := nobodyUid_wrong (nbW (o 4) (.ok (st "abc"))) .none (by decide +kernel)
def ExecutableL (p : V → M V) : Prop := Obeys ExecutableAt p
theorem executable_wrong {p : V → M V} (r) (d : look [] (p (st "/x") (slW [] [("os.access", [r])]) s0) ≠ look [] (executable (st "/x") (slW [] [("os.access", [r])]) s0)) : ¬ExecutableL p := not_obeys (f := executable) (fun _ _ _ _ => executable_iff) [] _ _ s0 d
theorem executable_wrong1 : ¬ExecutableL (fun p => call "os.access" [p, cls "os.R_OK"]) := executable_wrong yes (by decide +kernel)
theorem executable_wrong2 : ¬ExecutableL (fun p => lost (executable p)) := executable_wrong yes (by decide +kernel)
theorem executable_wrong3 : ¬ExecutableL (fun p => passes "TypeError" (executable p)) := executable_wrong (oops "TypeError") (by decide +kernel)
def BestFamilyL (p : List V → M V) : Prop := Obeys BestFamilyAt p
def inf (n : Nat) : V := V.list [.obj n, .int 1, .int 6, st "", .obj (n + 1)]
def bfW (l : List V) : World := slW [] [("socket.getaddrinfo", [.ok (listV l)])]
theorem bestFamily_wrong {p : List V → M V} (l) (d : look [] (p [st "h", .int 80] (bfW l) s0) ≠ look [] (bestFamily [st "h", .int 80] (bfW l) s0)) : ¬BestFamilyL p := not_obeys (f := bestFamily) (fun _ _ _ _ => bestFamily_iff) [] _ _ s0 d
theorem bestFamily_wrong1 : ¬BestFamilyL (fun a => bestFamily (a.take 1)) := bestFamily_wrong [inf 2] (by decide +kernel)
theorem bestFamily_wrong2 : ¬BestFamilyL (fun a => noKw "socket.getaddrinfo" (bestFamily a)) := bestFamily_wrong [inf 2] (by decide +kernel)
/-- The last answer -/
theorem bestFamily_wrong3 : ¬BestFamilyL (fun a => do let _ ← bestFamily a; return V.list [.obj 4, .obj 5]) := bestFamily_wrong [inf 2, inf 4] (by decide +kernel)
theorem bestFamily_wrong4 : ¬BestFamilyL (fun a => passes "StopIteration" (bestFamily a)) := bestFamily_wrong [] (by decide +kernel)
theorem bestFamily_wrong5 : ¬BestFamilyL (fun a => passes "ValueError" (bestFamily a)) := bestFamily_wrong [V.list [.obj 2]] (by decide +kernel)
def MakeServerL (p : MakeArgs → M V) : Prop := Obeys MakeServerAt p
def msW : World := slW [] [("_get_best_family", [.ok (V.list [.obj 2, .obj 3])]), ("()", [o 9])]
def certA : MakeArgs := { cert := some (st "c"), key := some (st "k"), password := some (st "p") }
theorem makeServer_wrong {p : MakeArgs → M V} (a) (d : look [] (p a msW s0) ≠ look [] (makeServer a msW s0)) : ¬MakeServerL p := not_obeys (f := makeServer) (fun _ _ _ _ => makeServer_iff) [] a msW s0 d
theorem makeServer_wrong1 : ¬MakeServerL (fun a => makeServer { a with port := some (dflt a.port (.int 80)) }) := makeServer_wrong {} (by decide +kernel)
theorem makeServer_wrong2 : ¬MakeServerL (fun a => makeServer { a with protocol := some (dflt a.protocol (st "HTTP/1.1")) }) := makeServer_wrong {} (by decide +kernel)
theorem makeServer_wrong3 : ¬MakeServerL (fun a => makeServer { a with handler := some (dflt a.handler (cls "SimpleHTTPRequestHandler")) }) := makeServer_wrong {} (by decide +kernel)
theorem makeServer_wrong4 : ¬MakeServerL (fun a => makeServer { a with cert := none }) := makeServer_wrong certA (by decide +kernel)
theorem makeServer_wrong5 : ¬MakeServerL (fun a => makeServer { a with password := none }) := makeServer_wrong certA (by decide +kernel)
theorem makeServer_wrong6 : ¬MakeServerL (fun a => noSet "address_family" (makeServer a)) := makeServer_wrong {} (by decide +kernel)
theorem makeServer_wrong7 : ¬MakeServerL (fun a => makeServer { a with content := none }) := makeServer_wrong { content := some (st "t") } (by decide +kernel)

/-! ### test, _main, DualStackServerMixin, __getattr__ -/
def TestServerL (p : MakeArgs → M V) : Prop := Obeys TestServerAt p
def tsW (host : String := "h") (run : A := ok) : World := slW [("http_server", o 5), ("socket", o 6), ("serving", .ok (st "<s>")), ("url", .ok (st "<u>")), ("reset", .ok (st "<r>"))]
  [("_make_server", [o 2]), ("__enter__", [o 3]), ("__exit__", [ok]), ("getsockname", [.ok (V.list [st host, .int 80])]), ("_colorize.get_theme", [o 4]), ("serve_forever", [run])]
theorem testServer_wrong {p : MakeArgs → M V} (a w) (d : look [] (p a w s0) ≠ look [] (testServer a w s0)) : ¬TestServerL p := not_obeys (f := testServer) (fun _ _ _ _ => testServer_iff) [] a w s0 d
theorem testServer_wrong1 : ¬TestServerL (fun a => testServer { a with port := some (dflt a.port (.int 80)) }) := testServer_wrong {} tsW (by decide +kernel)
theorem testServer_wrong2 : ¬TestServerL (fun a => testServer { a with bind := none }) := testServer_wrong { bind := some (st "b") } tsW (by decide +kernel)
/-- The end by Ctrl-C has no status. -/
theorem testServer_wrong3 : ¬TestServerL (fun a => skip "sys.exit" (testServer a)) := testServer_wrong {} (tsW "h" (.error KE)) (by decide +kernel)
theorem testServer_wrong4 : ¬TestServerL (fun a => skip "__exit__" (testServer a)) := testServer_wrong {} tsW (by decide +kernel)
/-- An address of IPv6 without [ ] in the URL -/
theorem testServer_wrong5 : ¬TestServerL (fun a => reArg "print" (fun l => l.map fun v => match v with | .str t => .str (t.filter fun c => c ≠ 91 ∧ c ≠ 93) | v => v) (testServer a)) := testServer_wrong {} (tsW "::1") (by decide +kernel)
/-- http: also with a certificate -/
theorem testServer_wrong6 : ¬TestServerL (fun a => do if a.cert = some (st "c") then reArg "print" (fun _ => [st "http"]) (testServer a) else testServer a) := testServer_wrong { cert := some (st "c") } tsW (by decide +kernel)
/-- Another exception ends the program as well. -/
theorem testServer_wrong7 : ¬TestServerL (fun a => passes "OSError" (testServer a)) := testServer_wrong {} (tsW "h" ose) (by decide +kernel)
theorem testServer_wrong8 : ¬TestServerL (fun a => noKw "_make_server" (testServer a)) := testServer_wrong {} tsW (by decide +kernel)
def HttpMainL (p : Option V → M V) : Prop := Obeys HttpMainAt p
def hmW (cert key file : V) (opened : A := o 7) : World := slW [("tls_cert", .ok cert), ("tls_key", .ok key), ("tls_password_file", .ok file), ("port", .ok (.int 80)), ("bind", .ok (st "b")), ("protocol", .ok (st "P")), ("content_type", .ok (st "t"))]
  [("argparse.ArgumentParser", [o 2]), ("os.getcwd", [.ok (st "/c")]), ("parse_args", [o 3]), ("open", [opened]), ("__enter__", [o 8]), ("read", [.ok (st " p\n")]), ("__exit__", [ok])]
def testKw (g : Names → Names) (m : M V) : M V := altered (fun c => if c.fn = cs "test" then { c with kw := g c.kw } else c) m
theorem httpMain_wrong {p : Option V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (httpMain a w s0)) : ¬HttpMainL p := not_obeys (f := httpMain) (fun _ _ _ _ => httpMain_iff) [] a w s0 d
theorem httpMain_wrong1 : ¬HttpMainL (fun _ => httpMain none) := httpMain_wrong (some (listV [st "80"])) (hmW .none .none .none) (by decide +kernel)
/-- A key without a certificate is no error. -/
theorem httpMain_wrong2 : ¬HttpMainL (fun a => skip "error" (httpMain a)) := httpMain_wrong none (hmW .none (st "k") .none) (by decide +kernel)
/-- The password with the end of its line -/
theorem httpMain_wrong3 : ¬HttpMainL (fun a => testKw (fun k => k.map fun x => if x.2 = st "p" then (x.1, st " p\n") else x) (httpMain a)) := httpMain_wrong none (hmW (st "c") .none (st "f")) (by decide +kernel)
theorem httpMain_wrong4 : ¬HttpMainL (fun a => testKw (fun k => k.map fun x => if x.1 = cs "ServerClass" then (x.1, cls "HTTPDualStackServer") else x) (httpMain a)) := httpMain_wrong none (hmW (st "c") .none .none) (by decide +kernel)
theorem httpMain_wrong5 : ¬HttpMainL (fun a => testKw (fun k => k.filter fun x => x.1 ≠ cs "tls_key") (httpMain a)) := httpMain_wrong none (hmW (st "c") (st "k") .none) (by decide +kernel)
/-- A file with the password that cannot be read is no error of the parser. -/
theorem httpMain_wrong6 : ¬HttpMainL (fun a => skip "error" (httpMain a)) := httpMain_wrong none (hmW (st "c") .none (st "f") ose) (by decide +kernel)
/-- Another default of an option -/
theorem httpMain_wrong7 : ¬HttpMainL (fun a => altered (fun c => { c with kw := c.kw.map fun x => if x.2 = .int 8000 then (x.1, .int 8080) else x }) (httpMain a)) := httpMain_wrong none (hmW .none .none .none) (by decide +kernel)
/-- `except OSError` round all of it: an exception of another class of the file goes on. -/
theorem httpMain_wrong8 : ¬HttpMainL (fun a => passes "ValueError" (httpMain a)) := httpMain_wrong none (hmW (st "c") .none (st "f") (oops "ValueError")) (by decide +kernel)
def MixinBindL (p : V → M V) : Prop := Obeys MixinBindAt p
def mbW (a : A := ok) : World := slW [("socket", o 2)] [("setsockopt", [a]), ("super().server_bind", [o 3])]
theorem mixinBind_wrong {p : V → M V} (a) (d : look [] (p me1 (mbW a) s0) ≠ look [] (mixinBind me1 (mbW a) s0)) : ¬MixinBindL p := not_obeys (f := mixinBind) (fun _ _ _ _ => mixinBind_iff) [] _ _ s0 d
theorem mixinBind_wrong1 : ¬MixinBindL (fun o => do let _ ← meth (← readP o "socket") "setsockopt" [cls "socket.IPPROTO_IPV6", cls "socket.IPV6_V6ONLY", .int 0]; call "super().server_bind" [o]) := mixinBind_wrong ose (by decide +kernel)
/-- `suppress(BaseException)` -/
theorem mixinBind_wrong2 : ¬MixinBindL (fun o => tryX (mixinBind o) ["KeyboardInterrupt"] fun _ => call "super().server_bind" [o]) := mixinBind_wrong (.error KE) (by decide +kernel)
theorem mixinBind_wrong3 : ¬MixinBindL (fun o => giving "setsockopt" (fun l => l.take 2 ++ [.int 1]) (mixinBind o)) := mixinBind_wrong ok (by decide +kernel)
theorem mixinBind_wrong4 : ¬MixinBindL (fun o => lost (mixinBind o)) := mixinBind_wrong ok (by decide +kernel)
def FinishRequestL (p : V × V × V × V → M V) : Prop := Obeys FinishRequestAt p
def frW : World := slW [("directory", .ok (st "/d")), ("header", .ok (V.list [st "a", st "b"]))] [("RequestHandlerClass", [o 5])]
theorem finishRequest_wrong {p : V × V × V × V → M V} (d : look [] (p (.obj 2, me1, .obj 3, .obj 4) frW s0) ≠ look [] (finishRequest (.obj 2, me1, .obj 3, .obj 4) frW s0)) : ¬FinishRequestL p := not_obeys (f := finishRequest) (fun _ _ _ _ => finishRequest_iff) [] _ _ s0 d
theorem finishRequest_wrong1 : ¬FinishRequestL (fun a => noKw "RequestHandlerClass" (finishRequest a)) := finishRequest_wrong (by decide +kernel)
theorem finishRequest_wrong2 : ¬FinishRequestL (fun a => giving "RequestHandlerClass" (fun l => l.take 2) (finishRequest a)) := finishRequest_wrong (by decide +kernel)
theorem finishRequest_wrong3 : ¬FinishRequestL (fun a => onAnswer (fun _ => .obj 5) (finishRequest a)) := finishRequest_wrong (by decide +kernel)
def ModuleAttrL (p : V → M V) : Prop := Obeys ModuleAttrAt p
theorem moduleAttr_wrong {p : V → M V} (n r) (d : look [] (p n (slW [] [("warnings._deprecated", [r])]) s0) ≠ look [] (moduleAttr n (slW [] [("warnings._deprecated", [r])]) s0)) : ¬ModuleAttrL p := not_obeys (f := moduleAttr) (fun _ _ _ _ => moduleAttr_iff) [] _ _ s0 d
theorem moduleAttr_wrong1 : ¬ModuleAttrL (fun n => skip "warnings._deprecated" (moduleAttr n)) := moduleAttr_wrong (st "__version__") ok (by decide +kernel)
theorem moduleAttr_wrong2 : ¬ModuleAttrL (fun n => noKw "warnings._deprecated" (moduleAttr n)) := moduleAttr_wrong (st "__version__") ok (by decide +kernel)
theorem moduleAttr_wrong3 : ¬ModuleAttrL (fun n => onAnswer (fun _ => st "0.7") (moduleAttr n)) := moduleAttr_wrong (st "__version__") ok (by decide +kernel)
/-- The name without its quotes -/
theorem moduleAttr_wrong4 : ¬ModuleAttrL (fun n => retold (fun t => t.filter (· ≠ 39)) (moduleAttr n)) := moduleAttr_wrong (st "x") ok (by decide +kernel)
/-- A warning that is made an error is not heard. -/
theorem moduleAttr_wrong5 : ¬ModuleAttrL (fun n => tryX (moduleAttr n) ["DeprecationWarning"] fun _ => return st "0.6") := moduleAttr_wrong (st "__version__") (oops "DeprecationWarning") (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs
