import PyLean.TextLibs.Tls.Text

/-! Lib/ssl.py, CPython 3.15.2: SSLContext (:434-693) and the functions that make one (:696-798), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- __new__(cls, protocol=None, *args, **kwargs) (:444-453); the arguments behind protocol are not looked at. -/
def xcNew (a : V × Option V) : L V := do let p := dflt a.2 .none; if p = .none then do let _ ← fn "warnings.warn" [st "ssl.SSLContext() without protocol argument is deprecated."] [(cs "category",cls "DeprecationWarning"),(cs "stacklevel",.int 2)]; fn "_SSLContext.__new__" [a.1,.int 2] [] >>= fun o => return o else fn "_SSLContext.__new__" [a.1,p] [] >>= fun o => return o
def XcNew (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.2 .none p → (p = .none → On (w.ask "warnings.warn" [st "ssl.SSLContext() without protocol argument is deprecated."] s [(cs "category",cls "DeprecationWarning"),(cs "stacklevel",.int 2)]) y fun _ s => On (w.ask "_SSLContext.__new__" [a.1,.int 2] s []) y fun o s => y = (.ok (o), s)) ∧ (¬p = .none → On (w.ask "_SSLContext.__new__" [a.1,p] s []) y fun o s => y = (.ok (o), s))
theorem xcNew_iff {a w s y} : XcNew a w s y ↔ Gives (xcNew a) w s y := by
  unfold XcNew xcNew; exact (one_iff fun _ => arg_iff).trans (gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))
/-- _encode_hostname(hostname) (:455-461) -/
def xcHost (a : V × V) : L V := do if a.2 = .none then return .none else do if isStr a.2 = true then do let b ← fn "str.encode" [a.2,st "idna"] []; xtText b else xtText a.2
def XcHost (a : V × V) (w : World) (s : S) (y : R V) : Prop := (a.2 = .none → y = (.ok (.none), s)) ∧ (¬a.2 = .none → (isStr a.2 = true → On (w.ask "str.encode" [a.2,st "idna"] s []) y fun b s => XtText b w s y) ∧ (¬(isStr a.2 = true) → XtText a.2 w s y))
theorem xcHost_iff {a w s y} : XcHost a w s y ↔ Gives (xcHost a) w s y := by
  unfold XcHost xcHost; exact gives_if (gives_pure) (gives_if (step_iff (fun _ h => on_iff h) fun _ _ => xtText_iff) (xtText_iff))
structure TlsWrapBy where
  self : V
  sock : V
  side : Option V
  hello : Option V
  ragged : Option V
  host : Option V
  session : Option V
/-- wrap_socket(sock, server_side=False, do_handshake_on_connect=True, suppress_ragged_eofs=True, server_hostname=None, session=None) (:463-477) -/
def xcWrap (a : TlsWrapBy) : L V := do let b := dflt a.side (.bool false); let d := dflt a.hello (.bool true); let r := dflt a.ragged (.bool true); let h := dflt a.host .none; let s' := dflt a.session .none; let c ← rd a.self "sslsocket_class"; me c "_create" [] [(cs "sock",a.sock),(cs "server_side",b),(cs "do_handshake_on_connect",d),(cs "suppress_ragged_eofs",r),(cs "server_hostname",h),(cs "context",a.self),(cs "session",s')] >>= fun v => return v
def XcWrap (a : TlsWrapBy) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.side (.bool false) b → ∀ d, Arg a.hello (.bool true) d → ∀ r, Arg a.ragged (.bool true) r → ∀ h, Arg a.host .none h → ∀ s', Arg a.session .none s' → ReadP a.self "sslsocket_class" w s y fun c s => MethK c "_create" [] [(cs "sock",a.sock),(cs "server_side",b),(cs "do_handshake_on_connect",d),(cs "suppress_ragged_eofs",r),(cs "server_hostname",h),(cs "context",a.self),(cs "session",s')] w s y fun v s => y = (.ok (v), s)
theorem xcWrap_iff {a w s y} : XcWrap a w s y ↔ Gives (xcWrap a) w s y := by
  unfold XcWrap xcWrap; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)))))
structure TlsBioBy where
  self : V
  incoming : V
  outgoing : V
  side : Option V
  host : Option V
  session : Option V
/-- wrap_bio(incoming, outgoing, server_side=False, server_hostname=None, session=None) (:479-487) -/
def xcBio (a : TlsBioBy) : L V := do let b := dflt a.side (.bool false); let h := dflt a.host .none; let s' := dflt a.session .none; let c ← rd a.self "sslobject_class"; let f ← rd c "_create"; let h ← me a.self "_encode_hostname" [h] []; app f [a.incoming,a.outgoing] [(cs "server_side",b),(cs "server_hostname",h),(cs "session",s'),(cs "context",a.self)] >>= fun v => return v
def XcBio (a : TlsBioBy) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.side (.bool false) b → ∀ h, Arg a.host .none h → ∀ s', Arg a.session .none s' → ReadP a.self "sslobject_class" w s y fun c s => ReadP c "_create" w s y fun f s => MethK a.self "_encode_hostname" [h] [] w s y fun h s => Called f [a.incoming,a.outgoing] [(cs "server_side",b),(cs "server_hostname",h),(cs "session",s'),(cs "context",a.self)] w s y fun v s => y = (.ok (v), s)
theorem xcBio_iff {a w s y} : XcBio a w s y ↔ Gives (xcBio a) w s y := by
  unfold XcBio xcBio; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)))
/-- bytes(protocol, 'ascii') -/
def xcBytes (v : V) : L T := optL (strOf v) (fun t => (asciiL t >>= fun b => return b)) (fail (typeX (cs "encoding without a string argument")))
def XcBytes (v : V) (w : World) (s : S) (y : R T) : Prop := (∀ t, (strOf v) = some t → Behind (AsciiL t w s) y fun b s => y = (.ok (b), s)) ∧ ((strOf v) = none → y = (.error (typeX (cs "encoding without a string argument")), s))
theorem xcBytes_iff {v w s y} : XcBytes v w s y ↔ Gives (xcBytes v) w s y := by
  unfold XcBytes xcBytes; exact optL_iff (fun _ => behind_iff (fun _ => asciiL_iff) fun _ _ => gives_pure) (gives_raise)
/-- One protocol behind l: its length as a byte, and its bytes -/
def xcAdd (w' : String) (l : T) (v : V) : L T := do let b ← xcBytes v; if b.length = 0 ∨ 255 < b.length then fail (tlsX (cs "'" ++ (cs w' ++ cs " protocols must be 1 to 255 in length'"))) else return l ++ (b.length :: b)
def XcAdd (w' : String) (l : T) (v : V) (w : World) (s : S) (y : R T) : Prop := Behind (XcBytes v w s) y fun b s => (b.length = 0 ∨ 255 < b.length → y = (.error (tlsX (cs "'" ++ (cs w' ++ cs " protocols must be 1 to 255 in length'"))), s)) ∧ (¬(b.length = 0 ∨ 255 < b.length) → y = (.ok (l ++ (b.length :: b)), s))
theorem xcAdd_iff {w' l v w s y} : XcAdd w' l v w s y ↔ Gives (xcAdd w' l v) w s y := by
  unfold XcAdd xcAdd; exact behind_iff (fun _ => xcBytes_iff) fun _ _ => gives_if (gives_raise) (gives_pure)
/-- The bytearray of a list of protocols -/
def xcProtos (w' : String) (v : V) : L T := (forL v ([] : T) fun t p => (xcAdd w' t p >>= fun t => return t)) >>= fun t => return t
def XcProtos (w' : String) (v : V) (w : World) (s : S) (y : R T) : Prop := For v ([] : T) (fun t p s z' => Behind (XcAdd w' t p w s) z' fun t s => z' = (.ok (t), s)) w s y fun t s => y = (.ok (t), s)
theorem xcProtos_iff {w' v w s y} : XcProtos w' v w s y ↔ Gives (xcProtos w' v) w s y := by
  unfold XcProtos xcProtos; exact for_iff (fun _ _ _ _ => behind_iff (fun _ => xcAdd_iff) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- set_npn_protocols(npn_protocols) (:489-503) -/
def xcNpn (a : V × V) : L V := do let _ ← fn "warnings.warn" [st "ssl NPN is deprecated, use ALPN instead",cls "DeprecationWarning"] [(cs "stacklevel",.int 2)]; let t ← xcProtos "NPN" a.2; let _ ← me a.1 "_set_npn_protocols" [tlsArray t] []; return .none
def XcNpn (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings.warn" [st "ssl NPN is deprecated, use ALPN instead",cls "DeprecationWarning"] s [(cs "stacklevel",.int 2)]) y fun _ s => Behind (XcProtos "NPN" a.2 w s) y fun t s => MethK a.1 "_set_npn_protocols" [tlsArray t] [] w s y fun _ s => y = (.ok (.none), s)
theorem xcNpn_iff {a w s y} : XcNpn a w s y ↔ Gives (xcNpn a) w s y := by
  unfold XcNpn xcNpn; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => xcProtos_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- set_alpn_protocols(alpn_protocols) (:518-527) -/
def xcAlpn (a : V × V) : L V := do let t ← xcProtos "ALPN" a.2; let _ ← me a.1 "_set_alpn_protocols" [tlsArray t] []; return .none
def XcAlpn (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (XcProtos "ALPN" a.2 w s) y fun t s => MethK a.1 "_set_alpn_protocols" [tlsArray t] [] w s y fun _ s => y = (.ok (.none), s)
theorem xcAlpn_iff {a w s y} : XcAlpn a w s y ↔ Gives (xcAlpn a) w s y := by
  unfold XcAlpn xcAlpn; exact behind_iff (fun _ => xcProtos_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- The function shim_cb of set_servername_callback(), which holds on to self and the callback -/
def shimF (o f : V) : V := V.list [cls "shim_cb", o, f]
/-- set_servername_callback(server_name_callback) (:505-516) -/
def xcName (a : V × V) : L V := do if a.2 = .none then do let _ ← sets a.1 "sni_callback" .none; return .none else do let b ← askF "callable" [a.2] []; if b = true then do let _ ← sets a.1 "sni_callback" (shimF a.1 a.2); return .none else fail (typeX (cs "not a callable object"))
def XcName (a : V × V) (w : World) (s : S) (y : R V) : Prop := (a.2 = .none → Put a.1 "sni_callback" .none w s y fun s => y = (.ok (.none), s)) ∧ (¬a.2 = .none → Behind (AskF "callable" [a.2] [] w s) y fun b s => (b = true → Put a.1 "sni_callback" (shimF a.1 a.2) w s y fun s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.error (typeX (cs "not a callable object")), s)))
theorem xcName_iff {a w s y} : XcName a w s y ↔ Gives (xcName a) w s y := by
  unfold XcName xcName; exact gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_raise))
structure TlsShimBy where
  self : V
  func : V
  sslobj : V
  name : V
  context : V
/-- A call shim_cb(sslobj, servername, sslctx) (:512-514) -/
def xcShim (a : TlsShimBy) : L V := do let n ← me a.self "_encode_hostname" [a.name] []; app a.func [a.sslobj,n,a.context] [] >>= fun v => return v
def XcShim (a : TlsShimBy) (w : World) (s : S) (y : R V) : Prop := MethK a.self "_encode_hostname" [a.name] [] w s y fun n s => Called a.func [a.sslobj,n,a.context] [] w s y fun v s => y = (.ok (v), s)
theorem xcShim_iff {a w s y} : XcShim a w s y ↔ Gives (xcShim a) w s y := by
  unfold XcShim xcShim; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
structure TlsStoreBy where
  self : V
  store : V
  purpose : V
/-- `trust is True or purpose.oid in trust` -/
def xcTrusted (t p : V) : L Bool := do if t = .bool true then return true else do let o ← rd p "oid"; lift (inM o t) >>= fun b => return b
def XcTrusted (t p : V) (w : World) (s : S) (y : R Bool) : Prop := (t = .bool true → y = (.ok (true), s)) ∧ (¬(t = .bool true) → ReadP p "oid" w s y fun o s => InAt o t w s y fun b s => y = (.ok (b), s))
theorem xcTrusted_iff {t p w s y} : XcTrusted t p w s y ↔ Gives (xcTrusted t p) w s y := by
  unfold XcTrusted xcTrusted; exact gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_pure)
/-- One certificate of the store (:532-538) -/
def xcCert (a : TlsStoreBy) (c : V) : L Unit := do let l ← lift (unpackS 3 c); let e ← lift (eqZ (nthV l 1) (st "x509_asn")); let e ← lift (truthM e); whenL e (do let t ← xcTrusted (nthV l 2) a.purpose; whenL t (do match ← tryL (α := V) (me a.self "load_verify_locations" [] [(cs "cadata",nthV l 0)] >>= fun v => return v) ["SSLError"] with | .inl x => (do let _ ← fn "warnings.warn" [.str (cs "Bad certificate in Windows certificate store: " ++ x.text)] (handling x); return ()) | .inr _v => (return ())))
def XcCert (a : TlsStoreBy) (c : V) (w : World) (s : S) (y : R Unit) : Prop := UnpackS 3 c w s y fun l s => EqZ w y (nthV l 1) (st "x509_asn") s fun e s => Truth e w s y fun e s => WhenL e (fun s z' => Behind (XcTrusted (nthV l 2) a.purpose w s) z' fun t s => WhenL t (fun s z' => Caught (fun z' : R V => MethK a.self "load_verify_locations" [] [(cs "cadata",nthV l 0)] w s z' fun v s => z' = (.ok (v), s)) ["SSLError"] z' (fun x s => On (w.ask "warnings.warn" [.str (cs "Bad certificate in Windows certificate store: " ++ x.text)] s (handling x)) z' fun _ s => z' = (.ok (()), s)) (fun _v s => z' = (.ok (()), s))) s z') s y
theorem xcCert_iff {a c w s y} : XcCert a c w s y ↔ Gives (xcCert a c) w s y := by
  unfold XcCert xcCert; exact step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => whenL_iff fun _ _ => behind_iff (fun _ => xcTrusted_iff) fun _ _ => whenL_iff fun _ _ => caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- _load_windows_store_certs(storename, purpose) (:529-540) -/
def xcStore (a : TlsStoreBy) : L V := do match ← tryL (α := Unit) (do let l ← fn "enum_certificates" [a.store] []; let _ ← forL l () fun _ c => (do let _ ← xcCert a c; return () : L Unit); return ()) ["PermissionError"] with | .inl e => (do let _ ← fn "warnings.warn" [st "unable to enumerate Windows certificate store"] (handling e); return .none) | .inr _v => (return .none)
def XcStore (a : TlsStoreBy) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R Unit => On (w.ask "enum_certificates" [a.store] s []) z' fun l s => For l () (fun _ c s z' => Behind (XcCert a c w s) z' fun _ s => z' = (.ok (()), s)) w s z' fun _ s => z' = (.ok (()), s)) ["PermissionError"] y (fun e s => On (w.ask "warnings.warn" [st "unable to enumerate Windows certificate store"] s (handling e)) y fun _ s => y = (.ok (.none), s)) (fun _v s => y = (.ok (.none), s))
theorem xcStore_iff {a w s y} : XcStore a w s y ↔ Gives (xcStore a) w s y := by
  unfold XcStore xcStore; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => xcCert_iff) fun _ _ => gives_pure) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- load_default_certs(purpose=Purpose.SERVER_AUTH) (:542-548) -/
def xcLoad (a : V × Option V) : L V := do let p := dflt a.2 (cls "Purpose.SERVER_AUTH"); let b ← askF "isinstance" [p,cls "_ASN1Object"] []; if b = true then do let m ← rd (cls "sys") "platform"; let _ ← whenL (decide (m = st "win32")) (do let l ← rd a.1 "_windows_cert_stores"; let _ ← forL l () fun _ n => (do let _ ← me a.1 "_load_windows_store_certs" [n,p] []; return () : L Unit); return ()); let _ ← me a.1 "set_default_verify_paths" [] []; return .none else do let t ← lift (strA p); fail (typeX t)
def XcLoad (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.2 (cls "Purpose.SERVER_AUTH") p → Behind (AskF "isinstance" [p,cls "_ASN1Object"] [] w s) y fun b s => (b = true → ReadP (cls "sys") "platform" w s y fun m s => Behind (WhenL (decide (m = st "win32")) (fun s z' => ReadP a.1 "_windows_cert_stores" w s z' fun l s => For l () (fun _ n s z' => MethK a.1 "_load_windows_store_certs" [n,p] [] w s z' fun _ s => z' = (.ok (()), s)) w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => MethK a.1 "set_default_verify_paths" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → StrA p w s y fun t s => y = (.error (typeX t), s))
theorem xcLoad_iff {a w s y} : XcLoad a w s y ↔ Gives (xcLoad a) w s y := by
  unfold XcLoad xcLoad; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => strA_iff h) fun _ _ => gives_raise))
/-! ### The properties (:550-693) -/
/-- `return c(super().n)` -/
def xcGet (n c : String) (o : V) : L V := do let v ← fn ("_SSLContext." ++ n ++ ".__get__") [o] []; fn c [v] [] >>= fun r => return r
def XcGet (n c : String) (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask ("_SSLContext." ++ n ++ ".__get__") [o] s []) y fun v s => On (w.ask c [v] s []) y fun r s => y = (.ok (r), s)
theorem xcGet_iff {n c o w s y} : XcGet n c o w s y ↔ Gives (xcGet n c o) w s y := by
  unfold XcGet xcGet; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- `super(SSLContext, SSLContext).n.__set__(self, value)` -/
def xcSet (n : String) (a : V × V) : L V := do let _ ← fn ("_SSLContext." ++ n ++ ".__set__") [a.1,a.2] []; return .none
def XcSet (n : String) (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask ("_SSLContext." ++ n ++ ".__set__") [a.1,a.2] s []) y fun _ s => y = (.ok (.none), s)
theorem xcSet_iff {n a w s y} : XcSet n a w s y ↔ Gives (xcSet n a) w s y := by
  unfold XcSet xcSet; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- The setter of minimum_version (:555-559); TLSVersion.SSLv3 is 768, and ~Options.OP_NO_SSLv3 is 4261412863. -/
def xcLeast (a : V × V) : L V := do let b ← lift (eqNum a.2 768); let b ← lift (truthM b); let _ ← whenL b (do let p ← rd a.1 "options"; let p ← lift (bitM "&=" p (.int 4261412863)); let _ ← sets a.1 "options" p; return ()); xcSet "minimum_version" a
def XcLeast (a : V × V) (w : World) (s : S) (y : R V) : Prop := EqNum a.2 768 w s y fun b s => Truth b w s y fun b s => Behind (WhenL b (fun s z' => ReadP a.1 "options" w s z' fun p s => BitM "&=" p (.int 4261412863) w s z' fun p s => Put a.1 "options" p w s z' fun s => z' = (.ok (()), s)) s) y fun _ s => XcSet "minimum_version" a w s y
theorem xcLeast_iff {a w s y} : XcLeast a w s y ↔ Gives (xcLeast a) w s y := by
  unfold XcLeast xcLeast; exact step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => xcSet_iff
/-- hostname_checks_common_name (:577-581); HOSTFLAG_NEVER_CHECK_SUBJECT is 32. -/
def xcCommon (o : V) : L V := do let h ← rd o "_host_flags"; let m ← lift (bitM "&" h (.int 32)); lift (neNum m 32) >>= fun b => return b
def XcCommon (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_host_flags" w s y fun h s => BitM "&" h (.int 32) w s y fun m s => NeNum m 32 w s y fun b s => y = (.ok (b), s)
theorem xcCommon_iff {o w s y} : XcCommon o w s y ↔ Gives (xcCommon o) w s y := by
  unfold XcCommon xcCommon; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => gives_pure
/-- Its setter (:583-588) -/
def xcSetCommon (a : V × V) : L V := do let b ← lift (truthM a.2); let h ← rd a.1 "_host_flags"; let h ← lift (bitM (if b = true then "&=" else "|=") h (.int (if b = true then -33 else 32))); let _ ← sets a.1 "_host_flags" h; return .none
def XcSetCommon (a : V × V) (w : World) (s : S) (y : R V) : Prop := Truth a.2 w s y fun b s => ReadP a.1 "_host_flags" w s y fun h s => BitM (if b = true then "&=" else "|=") h (.int (if b = true then -33 else 32)) w s y fun h s => Put a.1 "_host_flags" h w s y fun s => y = (.ok (.none), s)
theorem xcSetCommon_iff {a w s y} : XcSetCommon a w s y ↔ Gives (xcSetCommon a) w s y := by
  unfold XcSetCommon xcSetCommon; exact step_iff (fun _ h => truth_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- _msg_callback (:594-631) -/
def xcMsg (o : V) : L V := do let f ← fn "_SSLContext._msg_callback.__get__" [o] []; if f = .none then return .none else rd f "user_function" >>= fun u => return u
def XcMsg (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_SSLContext._msg_callback.__get__" [o] s []) y fun f s => (f = .none → y = (.ok (.none), s)) ∧ (¬f = .none → ReadP f "user_function" w s y fun u s => y = (.ok (u), s))
theorem xcMsg_iff {o w s y} : XcMsg o w s y ↔ Gives (xcMsg o) w s y := by
  unfold XcMsg xcMsg; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)
/-- The function inner of the setter of _msg_callback: what it holds on to, and its attribute user_function -/
def innerF (f : V) : V := V.list [cls "inner", f, f]
/-- Its setter (:633-669) -/
def xcSetMsg (a : V × V) : L V := do if a.2 = .none then xcSet "_msg_callback" (a.1, .none) else do let b ← askF "hasattr" [a.2,st "__call__"] []; if b = true then xcSet "_msg_callback" (a.1, innerF a.2) else do let t ← lift (fmtA a.2); fail (typeX (t ++ cs " is not callable."))
def XcSetMsg (a : V × V) (w : World) (s : S) (y : R V) : Prop := (a.2 = .none → XcSet "_msg_callback" (a.1, .none) w s y) ∧ (¬a.2 = .none → Behind (AskF "hasattr" [a.2,st "__call__"] [] w s) y fun b s => (b = true → XcSet "_msg_callback" (a.1, innerF a.2) w s y) ∧ (¬b = true → FmtA a.2 w s y fun t s => y = (.error (typeX (t ++ cs " is not callable.")), s)))
theorem xcSetMsg_iff {a w s y} : XcSetMsg a w s y ↔ Gives (xcSetMsg a) w s y := by
  unfold XcSetMsg xcSetMsg; exact gives_if (xcSet_iff) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (xcSet_iff) (step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise))
/-- `try: v = c(v) except ValueError: pass` -/
def xcAs (c : String) (v : V) : L V := do match ← tryL (α := V) (fn c [v] [] >>= fun r => return r) ["ValueError"] with | .inl _e => (return v) | .inr r => (return r)
def XcAs (c : String) (v : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask c [v] s []) z' fun r s => z' = (.ok (r), s)) ["ValueError"] y (fun _e s => y = (.ok (v), s)) (fun r s => y = (.ok (r), s))
theorem xcAs_iff {c v w s y} : XcAs c v w s y ↔ Gives (xcAs c v) w s y := by
  unfold XcAs xcAs; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
structure TlsMsgBy where
  func : V
  conn : V
  direction : V
  version : V
  kind : V
  type : V
  data : V
/-- The class of msg_type (:655-660): HEADER is 256 and ALERT 21. -/
def xcKind (k : V) : L String := do let b ← lift (eqNum k 256); let b ← lift (truthM b); if b = true then return "_TLSContentType" else do let b ← lift (eqNum k 21); let b ← lift (truthM b); return if b = true then "_TLSAlertType" else "_TLSMessageType"
def XcKind (k : V) (w : World) (s : S) (y : R String) : Prop := EqNum k 256 w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok ("_TLSContentType"), s)) ∧ (¬b = true → EqNum k 21 w s y fun b s => Truth b w s y fun b s => y = (.ok (if b = true then "_TLSAlertType" else "_TLSMessageType"), s))
theorem xcKind_iff {k w s y} : XcKind k w s y ↔ Gives (xcKind k) w s y := by
  unfold XcKind xcKind; exact step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)
/-- A call inner(conn, direction, version, content_type, msg_type, data) (:644-665) -/
def xcInner (a : TlsMsgBy) : L V := do let v ← xcAs "TLSVersion" a.version; let k ← xcAs "_TLSContentType" a.kind; let n ← xcKind k; let m ← xcAs n a.type; app a.func [a.conn,a.direction,v,k,m,a.data] [] >>= fun r => return r
def XcInner (a : TlsMsgBy) (w : World) (s : S) (y : R V) : Prop := Behind (XcAs "TLSVersion" a.version w s) y fun v s => Behind (XcAs "_TLSContentType" a.kind w s) y fun k s => Behind (XcKind k w s) y fun n s => Behind (XcAs n a.type w s) y fun m s => Called a.func [a.conn,a.direction,v,k,m,a.data] [] w s y fun r s => y = (.ok (r), s)
theorem xcInner_iff {a w s y} : XcInner a w s y ↔ Gives (xcInner a) w s y := by
  unfold XcInner xcInner; exact behind_iff (fun _ => xcAs_iff) fun _ _ => behind_iff (fun _ => xcAs_iff) fun _ _ => behind_iff (fun _ => xcKind_iff) fun _ _ => behind_iff (fun _ => xcAs_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- verify_mode (:683-689) -/
def xcMode (o : V) : L V := do let v ← fn "_SSLContext.verify_mode.__get__" [o] []; xcAs "VerifyMode" v >>= fun r => return r
def XcMode (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_SSLContext.verify_mode.__get__" [o] s []) y fun v s => Behind (XcAs "VerifyMode" v w s) y fun r s => y = (.ok (r), s)
theorem xcMode_iff {o w s y} : XcMode o w s y ↔ Gives (xcMode o) w s y := by
  unfold XcMode xcMode; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => xcAs_iff) fun _ _ => gives_pure
/-! ### create_default_context() and _create_unverified_context() -/
structure TlsCasBy where
  file : V
  path : V
  data : V
/-- `cafile or capath or cadata` -/
def xdAny (a : TlsCasBy) : L Bool := do let b ← lift (truthM a.file); if b = true then return true else do let b ← lift (truthM a.path); if b = true then return true else lift (truthM a.data) >>= fun b => return b
def XdAny (a : TlsCasBy) (w : World) (s : S) (y : R Bool) : Prop := Truth a.file w s y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Truth a.path w s y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Truth a.data w s y fun b s => y = (.ok (b), s)))
theorem xdAny_iff {a w s y} : XdAny a w s y ↔ Gives (xdAny a) w s y := by
  unfold XdAny xdAny; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure))
/-- The certificates that are trusted (:730-736, :785-792); CERT_NONE is 0. -/
def xdCas (c p : V) (a : TlsCasBy) : L V := do let b ← xdAny a; if b = true then do let _ ← me c "load_verify_locations" [a.file,a.path,a.data] []; return .none else do let m ← rd c "verify_mode"; let b ← lift (neNum m 0); let b ← lift (truthM b); let _ ← whenL b (do let _ ← me c "load_default_certs" [p] []; return ()); return .none
def XdCas (c p : V) (a : TlsCasBy) (w : World) (s : S) (y : R V) : Prop := Behind (XdAny a w s) y fun b s => (b = true → MethK c "load_verify_locations" [a.file,a.path,a.data] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → ReadP c "verify_mode" w s y fun m s => NeNum m 0 w s y fun b s => Truth b w s y fun b s => Behind (WhenL b (fun s z' => MethK c "load_default_certs" [p] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s))
theorem xdCas_iff {c p a w s y} : XdCas c p a w s y ↔ Gives (xdCas c p a) w s y := by
  unfold XdCas xdCas; exact behind_iff (fun _ => xdAny_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- The file for the keys (:737-741, :794-798) -/
def xdKeys (c : V) : L V := do let b ← askF "hasattr" [c,st "keylog_filename"] []; if b = true then do let f ← fn "os.environ.get" [st "SSLKEYLOGFILE"] []; let b ← lift (truthM f); if b = true then do let i ← flagL (cls "sys.flags") "ignore_environment"; let _ ← whenL (!i) (do let _ ← sets c "keylog_filename" f; return ()); return .none else return .none else return .none
def XdKeys (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AskF "hasattr" [c,st "keylog_filename"] [] w s) y fun b s => (b = true → On (w.ask "os.environ.get" [st "SSLKEYLOGFILE"] s []) y fun f s => Truth f w s y fun b s => (b = true → Behind (FlagL (cls "sys.flags") "ignore_environment" w s) y fun i s => Behind (WhenL (!i) (fun s z' => Put c "keylog_filename" f w s z' fun s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s))) ∧ (¬b = true → y = (.ok (.none), s))
theorem xdKeys_iff {c w s y} : XdKeys c w s y ↔ Gives (xdKeys c) w s y := by
  unfold XdKeys xdKeys; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
/-- `purpose == Purpose.n`; for a member of Purpose the answer is known. -/
def xdIs (p : V) (n : String) : L Bool := do if p = cls "Purpose.SERVER_AUTH" ∨ p = cls "Purpose.CLIENT_AUTH" then return decide (p = cls n) else do let b ← lift (eqZ p (cls n)); lift (truthM b) >>= fun b => return b
def XdIs (p : V) (n : String) (w : World) (s : S) (y : R Bool) : Prop := (p = cls "Purpose.SERVER_AUTH" ∨ p = cls "Purpose.CLIENT_AUTH" → y = (.ok (decide (p = cls n)), s)) ∧ (¬(p = cls "Purpose.SERVER_AUTH" ∨ p = cls "Purpose.CLIENT_AUTH") → EqZ w y p (cls n) s fun b s => Truth b w s y fun b s => y = (.ok (b), s))
theorem xdIs_iff {p n w s y} : XdIs p n w s y ↔ Gives (xdIs p n) w s y := by
  unfold XdIs xdIs; exact gives_if (gives_pure) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)
/-- `raise x(purpose)` -/
def xdFail (x : T → X) (p : V) : L V := do let t ← lift (strA p); fail (x t)
def XdFail (x : T → X) (p : V) (w : World) (s : S) (y : R V) : Prop := StrA p w s y fun t s => y = (.error (x t), s)
theorem xdFail_iff {x p w s y} : XdFail x p w s y ↔ Gives (xdFail x p) w s y := by
  unfold XdFail xdFail; exact step_iff (fun _ h => strA_iff h) fun _ _ => gives_raise
/-- A context that verifies the server (:711-714); PROTOCOL_TLS_CLIENT is 16 and CERT_REQUIRED 2. -/
def xdServer (_u : Unit) : L V := do let c ← fn "SSLContext" [.int 16] []; let _ ← sets c "verify_mode" (.int 2); let _ ← sets c "check_hostname" (.bool true); return c
def XdServer (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "SSLContext" [.int 16] s []) y fun c s => Put c "verify_mode" (.int 2) w s y fun s => Put c "check_hostname" (.bool true) w s y fun s => y = (.ok (c), s)
theorem xdServer_iff {_u w s y} : XdServer _u w s y ↔ Gives (xdServer _u) w s y := by
  unfold XdServer xdServer; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- The context for the purpose p (:710-718); PROTOCOL_TLS_SERVER is 17. -/
def xdMake (p : V) : L V := do let b ← xdIs p "Purpose.SERVER_AUTH"; if b = true then xdServer () else do let b ← xdIs p "Purpose.CLIENT_AUTH"; if b = true then fn "SSLContext" [.int 17] [] >>= fun c => return c else xdFail valueX p
def XdMake (p : V) (w : World) (s : S) (y : R V) : Prop := Behind (XdIs p "Purpose.SERVER_AUTH" w s) y fun b s => (b = true → XdServer () w s y) ∧ (¬b = true → Behind (XdIs p "Purpose.CLIENT_AUTH" w s) y fun b s => (b = true → On (w.ask "SSLContext" [.int 17] s []) y fun c s => y = (.ok (c), s)) ∧ (¬b = true → XdFail valueX p w s y))
theorem xdMake_iff {p w s y} : XdMake p w s y ↔ Gives (xdMake p) w s y := by
  unfold XdMake xdMake; exact behind_iff (fun _ => xdIs_iff) fun _ _ => gives_if (xdServer_iff) (behind_iff (fun _ => xdIs_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (xdFail_iff))
structure TlsDefaultBy where
  purpose : Option V
  file : Option V
  path : Option V
  data : Option V
/-- create_default_context(purpose=Purpose.SERVER_AUTH, *, cafile=None, capath=None, cadata=None) (:696-742); VERIFY_X509_PARTIAL_CHAIN | VERIFY_X509_STRICT is 524320. -/
def xdDefault (a : TlsDefaultBy) : L V := do let p := dflt a.purpose (cls "Purpose.SERVER_AUTH"); let f := dflt a.file .none; let q := dflt a.path .none; let d := dflt a.data .none; let b ← askF "isinstance" [p,cls "_ASN1Object"] []; if b = true then do let c ← xdMake p; let g ← rd c "verify_flags"; let g ← lift (bitM "|=" g (.int 524320)); let _ ← sets c "verify_flags" g; let _ ← xdCas c p ⟨f, q, d⟩; let _ ← xdKeys c; return c else xdFail typeX p
def XdDefault (a : TlsDefaultBy) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.purpose (cls "Purpose.SERVER_AUTH") p → ∀ f, Arg a.file .none f → ∀ q, Arg a.path .none q → ∀ d, Arg a.data .none d → Behind (AskF "isinstance" [p,cls "_ASN1Object"] [] w s) y fun b s => (b = true → Behind (XdMake p w s) y fun c s => ReadP c "verify_flags" w s y fun g s => BitM "|=" g (.int 524320) w s y fun g s => Put c "verify_flags" g w s y fun s => Behind (XdCas c p ⟨f, q, d⟩ w s) y fun _ s => Behind (XdKeys c w s) y fun _ s => y = (.ok (c), s)) ∧ (¬b = true → XdFail typeX p w s y)
theorem xdDefault_iff {a w s y} : XdDefault a w s y ↔ Gives (xdDefault a) w s y := by
  unfold XdDefault xdDefault; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (behind_iff (fun _ => xdMake_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => xdCas_iff) fun _ _ => behind_iff (fun _ => xdKeys_iff) fun _ _ => gives_pure) (xdFail_iff)))))
/-- The protocol (:761-769) -/
def xdWhich (p v : V) : L V := do let b ← xdIs p "Purpose.SERVER_AUTH"; if b = true then return if v = .none then .int 16 else v else do let b ← xdIs p "Purpose.CLIENT_AUTH"; if b = true then return if v = .none then .int 17 else v else xdFail valueX p
def XdWhich (p v : V) (w : World) (s : S) (y : R V) : Prop := Behind (XdIs p "Purpose.SERVER_AUTH" w s) y fun b s => (b = true → y = (.ok (if v = .none then .int 16 else v), s)) ∧ (¬b = true → Behind (XdIs p "Purpose.CLIENT_AUTH" w s) y fun b s => (b = true → y = (.ok (if v = .none then .int 17 else v), s)) ∧ (¬b = true → XdFail valueX p w s y))
theorem xdWhich_iff {p v w s y} : XdWhich p v w s y ↔ Gives (xdWhich p v) w s y := by
  unfold XdWhich xdWhich; exact behind_iff (fun _ => xdIs_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => xdIs_iff) fun _ _ => gives_if (gives_pure) (xdFail_iff))
structure TlsLooseBy where
  protocol : Option V
  reqs : Option V
  check : Option V
  purpose : Option V
  cert : Option V
  key : Option V
  file : Option V
  path : Option V
  data : Option V
/-- The mode and the check of the name (:771-778) -/
def xdMode (c h r : V) : L V := do let _ ← sets c "check_hostname" h; let _ ← whenL (decide (r ≠ .none)) (do let _ ← sets c "verify_mode" r; return ()); let b ← lift (truthM h); let _ ← whenL b (do let _ ← sets c "check_hostname" (.bool true); return ()); return .none
def XdMode (c h r : V) (w : World) (s : S) (y : R V) : Prop := Put c "check_hostname" h w s y fun s => Behind (WhenL (decide (r ≠ .none)) (fun s z' => Put c "verify_mode" r w s z' fun s => z' = (.ok (()), s)) s) y fun _ s => Truth h w s y fun b s => Behind (WhenL b (fun s z' => Put c "check_hostname" (.bool true) w s z' fun s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s)
theorem xdMode_iff {c h r w s y} : XdMode c h r w s y ↔ Gives (xdMode c h r) w s y := by
  unfold XdMode xdMode; exact step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- `keyfile and not certfile` -/
def xdLone (e k : V) : L Bool := do let b ← lift (truthM k); if b = true then do let b ← lift (truthM e); return !b else return false
def XdLone (e k : V) (w : World) (s : S) (y : R Bool) : Prop := Truth k w s y fun b s => (b = true → Truth e w s y fun b s => y = (.ok (!b), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem xdLone_iff {e k w s y} : XdLone e k w s y ↔ Gives (xdLone e k) w s y := by
  unfold XdLone xdLone; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- `certfile or keyfile` -/
def xdEither (e k : V) : L Bool := do let b ← lift (truthM e); if b = true then return true else lift (truthM k) >>= fun b => return b
def XdEither (e k : V) (w : World) (s : S) (y : R Bool) : Prop := Truth e w s y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Truth k w s y fun b s => y = (.ok (b), s))
theorem xdEither_iff {e k w s y} : XdEither e k w s y ↔ Gives (xdEither e k) w s y := by
  unfold XdEither xdEither; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)
/-- The certificate of this side (:780-783) -/
def xdOwn (c e k : V) : L V := do let b ← xdLone e k; if b = true then fail (valueE "certfile must be specified") else do let b ← xdEither e k; let _ ← whenL b (do let _ ← me c "load_cert_chain" [e,k] []; return ()); return .none
def XdOwn (c e k : V) (w : World) (s : S) (y : R V) : Prop := Behind (XdLone e k w s) y fun b s => (b = true → y = (.error (valueE "certfile must be specified"), s)) ∧ (¬b = true → Behind (XdEither e k w s) y fun b s => Behind (WhenL b (fun s z' => MethK c "load_cert_chain" [e,k] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s))
theorem xdOwn_iff {c e k w s y} : XdOwn c e k w s y ↔ Gives (xdOwn c e k) w s y := by
  unfold XdOwn xdOwn; exact behind_iff (fun _ => xdLone_iff) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => xdEither_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- _create_unverified_context(protocol=None, *, cert_reqs=CERT_NONE, check_hostname=False, purpose=Purpose.SERVER_AUTH, certfile=None, keyfile=None, cafile=None, capath=None, cadata=None) (:744-798) -/
def xdLoose (a : TlsLooseBy) : L V := do let v := dflt a.protocol .none; let r := dflt a.reqs (.int 0); let h := dflt a.check (.bool false); let p := dflt a.purpose (cls "Purpose.SERVER_AUTH"); let e := dflt a.cert .none; let k := dflt a.key .none; let f := dflt a.file .none; let q := dflt a.path .none; let d := dflt a.data .none; let b ← askF "isinstance" [p,cls "_ASN1Object"] []; if b = true then do let v ← xdWhich p v; let c ← fn "SSLContext" [v] []; let _ ← xdMode c h r; let _ ← xdOwn c e k; let _ ← xdCas c p ⟨f, q, d⟩; let _ ← xdKeys c; return c else xdFail typeX p
def XdLoose (a : TlsLooseBy) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg a.protocol .none v → ∀ r, Arg a.reqs (.int 0) r → ∀ h, Arg a.check (.bool false) h → ∀ p, Arg a.purpose (cls "Purpose.SERVER_AUTH") p → ∀ e, Arg a.cert .none e → ∀ k, Arg a.key .none k → ∀ f, Arg a.file .none f → ∀ q, Arg a.path .none q → ∀ d, Arg a.data .none d → Behind (AskF "isinstance" [p,cls "_ASN1Object"] [] w s) y fun b s => (b = true → Behind (XdWhich p v w s) y fun v s => On (w.ask "SSLContext" [v] s []) y fun c s => Behind (XdMode c h r w s) y fun _ s => Behind (XdOwn c e k w s) y fun _ s => Behind (XdCas c p ⟨f, q, d⟩ w s) y fun _ s => Behind (XdKeys c w s) y fun _ s => y = (.ok (c), s)) ∧ (¬b = true → XdFail typeX p w s y)
theorem xdLoose_iff {a w s y} : XdLoose a w s y ↔ Gives (xdLoose a) w s y := by
  unfold XdLoose xdLoose; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (behind_iff (fun _ => xdWhich_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => xdMode_iff) fun _ _ => behind_iff (fun _ => xdOwn_iff) fun _ _ => behind_iff (fun _ => xdCas_iff) fun _ _ => behind_iff (fun _ => xdKeys_iff) fun _ _ => gives_pure) (xdFail_iff))))))))))
/-- hostname_checks_common_name of a module _ssl without HOSTFLAG_NEVER_CHECK_SUBJECT (:590-592); the body is constant. -/
def xcAlways (_o : V) : L V := return .bool true
def XcAlways (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool true), s)
theorem xcAlways_iff {_o w s y} : XcAlways _o w s y ↔ Gives (xcAlways _o) w s y := by
  unfold XcAlways xcAlways; exact gives_pure
structure TlsPeerBy where
  addr : V
  version : Option V
  cas : Option V
  timeout : Option V
/-- get_server_certificate(addr, ssl_version=PROTOCOL_TLS_CLIENT, ca_certs=None, timeout=_GLOBAL_DEFAULT_TIMEOUT) (:1565-1585), for sockets whose __exit__() gives nothing true -/
def xdServerCert (a : TlsPeerBy) : L V := do let v := dflt a.version (.int 16); let q := dflt a.cas .none; let t := dflt a.timeout (cls "socket._GLOBAL_DEFAULT_TIMEOUT"); let l ← lift (unpackS 2 a.addr); let c ← fn "_create_stdlib_context" [v] [(cs "cert_reqs",.int (if q = .none then 0 else 2)),(cs "cafile",q)]; let f ← fn "create_connection" [a.addr] [(cs "timeout",t)]; let d ← Cs.withV f (fun g => (do let h ← me c "wrap_socket" [g] [(cs "server_hostname",nthV l 0)]; Cs.withV h (fun i => (me i "getpeercert" [.bool true] [] >>= fun d => return d : L V)) >>= fun d => return d : L V)); xtPem d
def XdServerCert (a : TlsPeerBy) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg a.version (.int 16) v → ∀ q, Arg a.cas .none q → ∀ t, Arg a.timeout (cls "socket._GLOBAL_DEFAULT_TIMEOUT") t → UnpackS 2 a.addr w s y fun l s => On (w.ask "_create_stdlib_context" [v] s [(cs "cert_reqs",.int (if q = .none then 0 else 2)),(cs "cafile",q)]) y fun c s => On (w.ask "create_connection" [a.addr] s [(cs "timeout",t)]) y fun f s => Behind (fun z => Cs.WithV f (fun g s z' => MethK c "wrap_socket" [g] [(cs "server_hostname",nthV l 0)] w s z' fun h s => Behind (fun z => Cs.WithV h (fun i s z' => MethK i "getpeercert" [.bool true] [] w s z' fun d s => z' = (.ok (d), s)) w s z) z' fun d s => z' = (.ok (d), s)) w s z) y fun d s => XtPem d w s y
theorem xdServerCert_iff {a w s y} : XdServerCert a w s y ↔ Gives (xdServerCert a) w s y := by
  unfold XdServerCert xdServerCert; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure) fun _ _ => xtPem_iff)))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

