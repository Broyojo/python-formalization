import PyLean.TextLibs.Tls.Ctx

/-! Lib/ssl.py, CPython 3.15.2: _check_sslobject_params() (:376-387), SSLObject (:807-999), _sslcopydoc() (:1002-1005) and what SSLSocket (:1012-1502) asks of its _sslobj, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- 0.0 -/
def zeroF : V := .dict (.cons (.meth (cs "float")) (.cons (.int 0) .nil))
structure TlsCheckBy where
  side : V
  context : Option V
  host : Option V
  session : Option V
/-- What a server may not be given (:379-384) -/
def xoServer (h v : V) : L Unit := do let b ← lift (truthM h); if b = true then fail (valueE "server_hostname can only be specified in client mode") else do if v = .none then return () else fail (valueE "session can only be specified in client mode")
def XoServer (h v : V) (w : World) (s : S) (y : R Unit) : Prop := Truth h w s y fun b s => (b = true → y = (.error (valueE "server_hostname can only be specified in client mode"), s)) ∧ (¬b = true → (v = .none → y = (.ok (()), s)) ∧ (¬v = .none → y = (.error (valueE "session can only be specified in client mode"), s)))
theorem xoServer_iff {h v w s y} : XoServer h v w s y ↔ Gives (xoServer h v) w s y := by
  unfold XoServer xoServer; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (gives_if (gives_pure) (gives_raise))
/-- `if context.check_hostname and not server_hostname: raise` (:385-386) -/
def xoNamed (c h : V) : L V := do let b ← flagL c "check_hostname"; if b = true then do let n ← lift (truthM h); if n = true then return .none else fail (valueE "check_hostname requires server_hostname") else return .none
def XoNamed (c h : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL c "check_hostname" w s) y fun b s => (b = true → Truth h w s y fun n s => (n = true → y = (.ok (.none), s)) ∧ (¬n = true → y = (.error (valueE "check_hostname requires server_hostname"), s))) ∧ (¬b = true → y = (.ok (.none), s))
theorem xoNamed_iff {c h w s y} : XoNamed c h w s y ↔ Gives (xoNamed c h) w s y := by
  unfold XoNamed xoNamed; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_raise)) (gives_pure)
/-- _check_sslobject_params(server_side, context=None, server_hostname=None, session=None) (:376-386) -/
def xoCheck (a : TlsCheckBy) : L V := do let c := dflt a.context .none; let h := dflt a.host .none; let s' := dflt a.session .none; let b ← lift (truthM a.side); let _ ← whenL b (do let _ ← xoServer h s'; return ()); xoNamed c h
def XoCheck (a : TlsCheckBy) (w : World) (s : S) (y : R V) : Prop := ∀ c, Arg a.context .none c → ∀ h, Arg a.host .none h → ∀ s', Arg a.session .none s' → Truth a.side w s y fun b s => Behind (WhenL b (fun s z' => Behind (XoServer h s' w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => XoNamed c h w s y
theorem xoCheck_iff {a w s y} : XoCheck a w s y ↔ Gives (xoCheck a) w s y := by
  unfold XoCheck xoCheck; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => xoServer_iff) fun _ _ => gives_pure) fun _ _ => xoNamed_iff)))
/-! ### SSLObject -/
/-- __init__(*args, **kwargs) of SSLObject (:823-827) and of SSLSocket (:1017-1022), which looks at no argument: by_ is the method that makes the instances. -/
def xoNo (by_ : String) (o : V) : L V := do let c ← rd o "__class__"; let n ← rd c "__name__"; let n ← lift (fmtA n); fail (typeX (n ++ cs (" does not have a public constructor. Instances are returned by SSLContext." ++ by_ ++ "().")))
def XoNo (by_ : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => FmtA n w s y fun n s => y = (.error (typeX (n ++ cs (" does not have a public constructor. Instances are returned by SSLContext." ++ by_ ++ "()."))), s)
theorem xoNo_iff {by_ o w s y} : XoNo by_ o w s y ↔ Gives (xoNo by_ o) w s y := by
  unfold XoNo xoNo; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise
structure TlsMakeBy where
  cls : V
  incoming : V
  outgoing : V
  side : Option V
  host : Option V
  session : Option V
  context : Option V
/-- SSLObject._create(incoming, outgoing, server_side=False, server_hostname=None, session=None, context=None) (:829-841) -/
def xoMake (a : TlsMakeBy) : L V := do let b := dflt a.side (.bool false); let h := dflt a.host .none; let s' := dflt a.session .none; let c := dflt a.context .none; let _ ← xoCheck ⟨b, some c, some h, some s'⟩; let o ← me a.cls "__new__" [a.cls] []; let q ← me c "_wrap_bio" [a.incoming,a.outgoing] [(cs "server_side",b),(cs "server_hostname",h),(cs "owner",o),(cs "session",s')]; let _ ← sets o "_sslobj" q; return o
def XoMake (a : TlsMakeBy) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.side (.bool false) b → ∀ h, Arg a.host .none h → ∀ s', Arg a.session .none s' → ∀ c, Arg a.context .none c → Behind (XoCheck ⟨b, some c, some h, some s'⟩ w s) y fun _ s => MethK a.cls "__new__" [a.cls] [] w s y fun o s => MethK c "_wrap_bio" [a.incoming,a.outgoing] [(cs "server_side",b),(cs "server_hostname",h),(cs "owner",o),(cs "session",s')] w s y fun q s => Put o "_sslobj" q w s y fun s => y = (.ok (o), s)
theorem xoMake_iff {a w s y} : XoMake a w s y ↔ Gives (xoMake a) w s y := by
  unfold XoMake xoMake; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => xoCheck_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))))
/-- `return self._sslobj.n`, for a property n -/
def xoGet (n : String) (o : V) : L V := do let q ← rd o "_sslobj"; rd q n >>= fun v => return v
def XoGet (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_sslobj" w s y fun q s => ReadP q n w s y fun v s => y = (.ok (v), s)
theorem xoGet_iff {n o w s y} : XoGet n o w s y ↔ Gives (xoGet n o) w s y := by
  unfold XoGet xoGet; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- `self._sslobj.n = v`, the setter of a property n -/
def xoSet (n : String) (a : V × V) : L V := do let q ← rd a.1 "_sslobj"; let _ ← sets q n a.2; return .none
def XoSet (n : String) (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_sslobj" w s y fun q s => Put q n a.2 w s y fun s => y = (.ok (.none), s)
theorem xoSet_iff {n a w s y} : XoSet n a w s y ↔ Gives (xoSet n a) w s y := by
  unfold XoSet xoSet; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- `return self._sslobj.n()` -/
def xoCall (n : String) (o : V) : L V := do let q ← rd o "_sslobj"; me q n [] [] >>= fun v => return v
def XoCall (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_sslobj" w s y fun q s => MethK q n [] [] w s y fun v s => y = (.ok (v), s)
theorem xoCall_iff {n o w s y} : XoCall n o w s y ↔ Gives (xoCall n o) w s y := by
  unfold XoCall xoCall; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- read(len=1024, buffer=None) (:877-887) -/
def xoRead (a : V × Option V × Option V) : L V := do let n := dflt a.2.1 (.int 1024); let b := dflt a.2.2 .none; let q ← rd a.1 "_sslobj"; me q "read" (if b = .none then [n] else [n, b]) [] >>= fun v => return v
def XoRead (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2.1 (.int 1024) n → ∀ b, Arg a.2.2 .none b → ReadP a.1 "_sslobj" w s y fun q s => MethK q "read" (if b = .none then [n] else [n, b]) [] w s y fun v s => y = (.ok (v), s)
theorem xoRead_iff {a w s y} : XoRead a w s y ↔ Gives (xoRead a) w s y := by
  unfold XoRead xoRead; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- write(data) (:889-895) -/
def xoWrite (a : V × V) : L V := do let q ← rd a.1 "_sslobj"; me q "write" [a.2] [] >>= fun v => return v
def XoWrite (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_sslobj" w s y fun q s => MethK q "write" [a.2] [] w s y fun v s => y = (.ok (v), s)
theorem xoWrite_iff {a w s y} : XoWrite a w s y ↔ Gives (xoWrite a) w s y := by
  unfold XoWrite xoWrite; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- getpeercert(binary_form=False) (:897-904) -/
def xoCert (a : V × Option V) : L V := do let b := dflt a.2 (.bool false); let q ← rd a.1 "_sslobj"; me q "getpeercert" [b] [] >>= fun v => return v
def XoCert (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.2 (.bool false) b → ReadP a.1 "_sslobj" w s y fun q s => MethK q "getpeercert" [b] [] w s y fun v s => y = (.ok (v), s)
theorem xoCert_iff {a w s y} : XoCert a w s y ↔ Gives (xoCert a) w s y := by
  unfold XoCert xoCert; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- get_channel_binding(cb_type='tls-unique') (:987-991) -/
def xoBinding (a : V × Option V) : L V := do let t := dflt a.2 (st "tls-unique"); let q ← rd a.1 "_sslobj"; me q "get_channel_binding" [t] [] >>= fun v => return v
def XoBinding (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 (st "tls-unique") t → ReadP a.1 "_sslobj" w s y fun q s => MethK q "get_channel_binding" [t] [] w s y fun v s => y = (.ok (v), s)
theorem xoBinding_iff {a w s y} : XoBinding a w s y ↔ Gives (xoBinding a) w s y := by
  unfold XoBinding xoBinding; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- get_verified_chain() and get_unverified_chain() of SSLObject (:906-929) and of SSLSocket (:1193-1208): n is the name. ENCODING_DER of _ssl is 2. -/
def xoChain (n : String) (o : V) : L V := do let q ← rd o "_sslobj"; let c ← me q n [] []; if c = .none then lift (newOf []) >>= fun l => return l else do let l ← forL c ([] : List V) fun l d => (do let b ← me d "public_bytes" [.int 2] []; return l ++ [b]); lift (newOf l) >>= fun l => return l
def XoChain (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_sslobj" w s y fun q s => MethK q n [] [] w s y fun c s => (c = .none → NewOf [] s y fun l s => y = (.ok (l), s)) ∧ (¬c = .none → For c ([] : List V) (fun l d s z' => MethK d "public_bytes" [.int 2] [] w s z' fun b s => z' = (.ok (l ++ [b]), s)) w s y fun l s => NewOf l s y fun l s => y = (.ok (l), s))
theorem xoChain_iff {n o w s y} : XoChain n o w s y ↔ Gives (xoChain n o) w s y := by
  unfold XoChain xoChain; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure) (for_iff (fun _ _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure)
/-- selected_npn_protocol() of SSLObject (:931-939) -/
def xoNpn (_o : V) : L V := do let _ ← fn "warnings.warn" [st "ssl NPN is deprecated, use ALPN instead",cls "DeprecationWarning"] [(cs "stacklevel",.int 2)]; return .none
def XoNpn (_o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings.warn" [st "ssl NPN is deprecated, use ALPN instead",cls "DeprecationWarning"] s [(cs "stacklevel",.int 2)]) y fun _ s => y = (.ok (.none), s)
theorem xoNpn_iff {_o w s y} : XoNpn _o w s y ↔ Gives (xoNpn _o) w s y := by
  unfold XoNpn xoNpn; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- do_handshake() of SSLObject (:979-981) -/
def xoShake (o : V) : L V := do let q ← rd o "_sslobj"; let _ ← me q "do_handshake" [] []; return .none
def XoShake (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_sslobj" w s y fun q s => MethK q "do_handshake" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem xoShake_iff {o w s y} : XoShake o w s y ↔ Gives (xoShake o) w s y := by
  unfold XoShake xoShake; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- _sslcopydoc(func) (:1002-1005) -/
def xoDoc (f : V) : L V := do let n ← rd f "__name__"; let m ← fn "getattr" [cls "SSLObject",n] []; let d ← rd m "__doc__"; let _ ← sets f "__doc__" d; return f
def XoDoc (f : V) (w : World) (s : S) (y : R V) : Prop := ReadP f "__name__" w s y fun n s => On (w.ask "getattr" [cls "SSLObject",n] s []) y fun m s => ReadP m "__doc__" w s y fun d s => Put f "__doc__" d w s y fun s => y = (.ok (f), s)
theorem xoDoc_iff {f w s y} : XoDoc f w s y ↔ Gives (xoDoc f) w s y := by
  unfold XoDoc xoDoc; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-! ### SSLSocket: what it asks of _sslobj -/
/-- The property context (:1112-1115) -/
def xsContext (o : V) : L V := rd o "_context" >>= fun v => return v
def XsContext (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_context" w s y fun v s => y = (.ok (v), s)
theorem xsContext_iff {o w s y} : XsContext o w s y ↔ Gives (xsContext o) w s y := by
  unfold XsContext xsContext; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- Its setter (:1117-1120) -/
def xsSetContext (a : V × V) : L V := do let _ ← sets a.1 "_context" a.2; let q ← rd a.1 "_sslobj"; let _ ← sets q "context" a.2; return .none
def XsSetContext (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_context" a.2 w s y fun s => ReadP a.1 "_sslobj" w s y fun q s => Put q "context" a.2 w s y fun s => y = (.ok (.none), s)
theorem xsSetContext_iff {a w s y} : XsSetContext a w s y ↔ Gives (xsSetContext a) w s y := by
  unfold XsSetContext xsSetContext; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- The properties session and session_reused (:1122-1126, :1134-1138) -/
def xsGet (n : String) (o : V) : L V := do let q ← rd o "_sslobj"; if q = .none then return .none else do let q ← rd o "_sslobj"; rd q n >>= fun v => return v
def XsGet (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_sslobj" w s y fun q s => (q = .none → y = (.ok (.none), s)) ∧ (¬q = .none → ReadP o "_sslobj" w s y fun q s => ReadP q n w s y fun v s => y = (.ok (v), s))
theorem xsGet_iff {n o w s y} : XsGet n o w s y ↔ Gives (xsGet n o) w s y := by
  unfold XsGet xsGet; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)
/-- The setter of session (:1128-1132) -/
def xsSetSession (a : V × V) : L V := do let _ ← sets a.1 "_session" a.2; let q ← rd a.1 "_sslobj"; if q = .none then return .none else do let q ← rd a.1 "_sslobj"; let _ ← sets q "session" a.2; return .none
def XsSetSession (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_session" a.2 w s y fun s => ReadP a.1 "_sslobj" w s y fun q s => (q = .none → y = (.ok (.none), s)) ∧ (¬q = .none → ReadP a.1 "_sslobj" w s y fun q s => Put q "session" a.2 w s y fun s => y = (.ok (.none), s))
theorem xsSetSession_iff {a w s y} : XsSetSession a w s y ↔ Gives (xsSetSession a) w s y := by
  unfold XsSetSession xsSetSession; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- dup() (:1140-1142) -/
def xsDup (o : V) : L V := do let c ← rd o "__class__"; let n ← rd c "__name__"; let n ← lift (strA n); fail (builtinX "NotImplementedError" ["RuntimeError"] (cs "Can't dup() " ++ (n ++ cs " instances")))
def XsDup (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => StrA n w s y fun n s => y = (.error (builtinX "NotImplementedError" ["RuntimeError"] (cs "Can't dup() " ++ (n ++ cs " instances"))), s)
theorem xsDup_iff {o w s y} : XsDup o w s y ↔ Gives (xsDup o) w s y := by
  unfold XsDup xsDup; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => gives_raise
/-- _checkClosed(msg=None) (:1144-1146), a constant -/
def xsPass (_a : V × Option V) : L V := return .none
def XsPass (_a : V × Option V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.none), s)
theorem xsPass_iff {_a w s y} : XsPass _a w s y ↔ Gives (xsPass _a) w s y := by
  unfold XsPass xsPass; exact gives_pure
/-- _check_connected() (:1148-1154) -/
def xsLinked (o : V) : L V := do let c ← flagL o "_connected"; if c = true then return .none else do let _ ← me o "getpeername" [] []; return .none
def XsLinked (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_connected" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → MethK o "getpeername" [] [] w s y fun _ s => y = (.ok (.none), s))
theorem xsLinked_iff {o w s y} : XsLinked o w s y ↔ Gives (xsLinked o) w s y := by
  unfold XsLinked xsLinked; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- write(data) (:1177-1184) -/
def xsWrite (a : V × V) : L V := do let _ ← me a.1 "_checkClosed" [] []; let q ← rd a.1 "_sslobj"; if q = .none then fail (valueE "Write on closed or unwrapped SSL socket.") else xoWrite a
def XsWrite (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_checkClosed" [] [] w s y fun _ s => ReadP a.1 "_sslobj" w s y fun q s => (q = .none → y = (.error (valueE "Write on closed or unwrapped SSL socket."), s)) ∧ (¬q = .none → XoWrite a w s y)
theorem xsWrite_iff {a w s y} : XsWrite a w s y ↔ Gives (xsWrite a) w s y := by
  unfold XsWrite xsWrite; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_raise) (xoWrite_iff)
/-- getpeercert(binary_form=False) (:1186-1190) -/
def xsCert (a : V × Option V) : L V := do let _ ← me a.1 "_checkClosed" [] []; let _ ← me a.1 "_check_connected" [] []; xoCert a
def XsCert (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_checkClosed" [] [] w s y fun _ s => MethK a.1 "_check_connected" [] [] w s y fun _ s => XoCert a w s y
theorem xsCert_iff {a w s y} : XsCert a w s y ↔ Gives (xsCert a) w s y := by
  unfold XsCert xsCert; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => xoCert_iff
/-- selected_npn_protocol() (:1210-1218) -/
def xsNpn (o : V) : L V := do let _ ← me o "_checkClosed" [] []; xoNpn o
def XsNpn (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_checkClosed" [] [] w s y fun _ s => XoNpn o w s y
theorem xsNpn_iff {o w s y} : XsNpn o w s y ↔ Gives (xsNpn o) w s y := by
  unfold XsNpn xsNpn; exact step_iff (fun _ h => methK_iff' h) fun _ _ => xoNpn_iff
/-- selected_alpn_protocol() (:1220-1226); HAS_ALPN of _ssl -/
def xsAlpn (o : V) : L V := do let _ ← me o "_checkClosed" [] []; let q ← rd o "_sslobj"; if q = .none then return .none else do let h ← flagL (cls "_ssl") "HAS_ALPN"; if h = true then xoCall "selected_alpn_protocol" o else return .none
def XsAlpn (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_checkClosed" [] [] w s y fun _ s => ReadP o "_sslobj" w s y fun q s => (q = .none → y = (.ok (.none), s)) ∧ (¬q = .none → Behind (FlagL (cls "_ssl") "HAS_ALPN" w s) y fun h s => (h = true → XoCall "selected_alpn_protocol" o w s y) ∧ (¬h = true → y = (.ok (.none), s)))
theorem xsAlpn_iff {o w s y} : XsAlpn o w s y ↔ Gives (xsAlpn o) w s y := by
  unfold XsAlpn xsAlpn; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (xoCall_iff) (gives_pure))
/-- cipher(), group(), client_sigalg(), server_sigalg(), shared_ciphers() and compression() (:1228-1274), where d is None, and pending() (:1394-1400), where d is 0 -/
def xsCall (n : String) (d o : V) : L V := do let _ ← me o "_checkClosed" [] []; let q ← rd o "_sslobj"; if q = .none then return d else xoCall n o
def XsCall (n : String) (d o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_checkClosed" [] [] w s y fun _ s => ReadP o "_sslobj" w s y fun q s => (q = .none → y = (.ok (d), s)) ∧ (¬q = .none → XoCall n o w s y)
theorem xsCall_iff {n d o w s y} : XsCall n d o w s y ↔ Gives (xsCall n d o) w s y := by
  unfold XsCall xsCall; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (xoCall_iff)
/-- version() (:1497-1502) -/
def xsVersion (o : V) : L V := do let q ← rd o "_sslobj"; if q = .none then return .none else xoCall "version" o
def XsVersion (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_sslobj" w s y fun q s => (q = .none → y = (.ok (.none), s)) ∧ (¬q = .none → XoCall "version" o w s y)
theorem xsVersion_iff {o w s y} : XsVersion o w s y ↔ Gives (xsVersion o) w s y := by
  unfold XsVersion xsVersion; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (xoCall_iff)
/-- The ValueError of unwrap() and verify_client_post_handshake() -/
def xsWrapped (o : V) : L V := do let t ← lift (strA o); fail (valueX (cs "No SSL wrapper around " ++ t))
def XsWrapped (o : V) (w : World) (s : S) (y : R V) : Prop := StrA o w s y fun t s => y = (.error (valueX (cs "No SSL wrapper around " ++ t)), s)
theorem xsWrapped_iff {o w s y} : XsWrapped o w s y ↔ Gives (xsWrapped o) w s y := by
  unfold XsWrapped xsWrapped; exact step_iff (fun _ h => strA_iff h) fun _ _ => gives_raise
/-- unwrap() (:1407-1414) -/
def xsUnwrap (o : V) : L V := do let b ← flagL o "_sslobj"; if b = true then do let q ← rd o "_sslobj"; let v ← me q "shutdown" [] []; let _ ← sets o "_sslobj" .none; return v else xsWrapped o
def XsUnwrap (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_sslobj" w s) y fun b s => (b = true → ReadP o "_sslobj" w s y fun q s => MethK q "shutdown" [] [] w s y fun v s => Put o "_sslobj" .none w s y fun s => y = (.ok (v), s)) ∧ (¬b = true → XsWrapped o w s y)
theorem xsUnwrap_iff {o w s y} : XsUnwrap o w s y ↔ Gives (xsUnwrap o) w s y := by
  unfold XsUnwrap xsUnwrap; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (xsWrapped_iff)
/-- verify_client_post_handshake() (:1416-1421) -/
def xsPost (o : V) : L V := do let b ← flagL o "_sslobj"; if b = true then xoCall "verify_client_post_handshake" o else xsWrapped o
def XsPost (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_sslobj" w s) y fun b s => (b = true → XoCall "verify_client_post_handshake" o w s y) ∧ (¬b = true → XsWrapped o w s y)
theorem xsPost_iff {o w s y} : XsPost o w s y ↔ Gives (xsPost o) w s y := by
  unfold XsPost xsPost; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (xoCall_iff) (xsWrapped_iff)
/-- shutdown(how) (:1402-1405) -/
def xsShut (a : V × V) : L V := do let _ ← me a.1 "_checkClosed" [] []; let _ ← sets a.1 "_sslobj" .none; let _ ← fn "socket.shutdown" [a.1,a.2] []; return .none
def XsShut (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_checkClosed" [] [] w s y fun _ s => Put a.1 "_sslobj" .none w s y fun s => On (w.ask "socket.shutdown" [a.1,a.2] s []) y fun _ s => y = (.ok (.none), s)
theorem xsShut_iff {a w s y} : XsShut a w s y ↔ Gives (xsShut a) w s y := by
  unfold XsShut xsShut; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- _real_close() (:1423-1425) -/
def xsClose (o : V) : L V := do let _ ← sets o "_sslobj" .none; let _ ← fn "socket._real_close" [o] []; return .none
def XsClose (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_sslobj" .none w s y fun s => On (w.ask "socket._real_close" [o] s []) y fun _ s => y = (.ok (.none), s)
theorem xsClose_iff {o w s y} : XsClose o w s y ↔ Gives (xsClose o) w s y := by
  unfold XsClose xsClose; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- get_channel_binding(cb_type='tls-unique') (:1486-1495), for a cb_type that is a text, or None or a number -/
def xsBinding (a : V × Option V) : L V := do let t := dflt a.2 (st "tls-unique"); let q ← rd a.1 "_sslobj"; if q = .none then do if t = st "tls-unique" then return .none else do let t ← lift (fmtA t); fail (valueX (t ++ cs " channel binding type not implemented")) else xoBinding (a.1, some t)
def XsBinding (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 (st "tls-unique") t → ReadP a.1 "_sslobj" w s y fun q s => (q = .none → (t = st "tls-unique" → y = (.ok (.none), s)) ∧ (¬(t = st "tls-unique") → FmtA t w s y fun t s => y = (.error (valueX (t ++ cs " channel binding type not implemented")), s))) ∧ (¬q = .none → XoBinding (a.1, some t) w s y)
theorem xsBinding_iff {a w s y} : XsBinding a w s y ↔ Gives (xsBinding a) w s y := by
  unfold XsBinding xsBinding; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_if (gives_pure) (step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise)) (xoBinding_iff))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

