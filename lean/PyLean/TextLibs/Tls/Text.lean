import PyLean.TextLibs.Aio.ProLoop
import PyLean.TextLibs.Cs.Shared

/-! Lib/ssl.py, CPython 3.15.2: the functions of the module for names, addresses, dates and certificates (:280-426, 1512-1588), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The str() of an SSLError with one argument is that of the tuple of its arguments; t is the repr() of the argument. -/
def tlsText (t : T) : T := cs "(" ++ (t ++ cs ",)")
def tlsX (t : T) : X := builtinX "SSLError" ["OSError"] (tlsText t)
def certX (t : T) : X := builtinX "SSLCertVerificationError" ["SSLError", "OSError", "ValueError"] (tlsText t)
/-- A bytearray -/
def tlsArray (b : T) : V := .dict (V.list [.meth (cs "bytearray"), .str b])
/-- t before its first dot, and behind it -/
def dotHead (t : T) : T := t.takeWhile (· ≠ 46)
def dotRest (t : T) : T := (t.dropWhile (· ≠ 46)).drop 1
/-- raise CertificateError("... {!r}.".format(dn)) -/
def xtWild (t : String) (dn : T) : L V := do let r ← lift (repA (.str dn)); let r ← lift (repA (.str (cs t ++ (r ++ cs ".")))); fail (certX r)
def XtWild (t : String) (dn : T) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole (.str dn) s fun r s => RepW w y .whole (.str (cs t ++ (r ++ cs "."))) s fun r s => y = (.error (certX r), s)
theorem xtWild_iff {t dn w s y} : XtWild t dn w s y ↔ Gives (xtWild t dn) w s y := by
  unfold XtWild xtWild; exact step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise
/-- _dnsname_match() for a dn that is not empty (:293-326); 42 is * and 46 is a dot. -/
def xtName (dn host : T) : L V := do if dn.count 42 = 0 then return .bool (decide (lowerT' dn = lowerT' host)) else do if 1 < dn.count 42 then xtWild "too many wildcards in certificate DNS name: " dn else do if 42 ∈ dotRest dn then xtWild "wildcard can only be present in the leftmost label: " dn else do if ¬46 ∈ dn then xtWild "sole wildcard without additional labels are not support: " dn else do if ¬dotHead dn = [42] then xtWild "partial wildcards in leftmost label are not supported: " dn else do if dotHead host = [] ∨ ¬46 ∈ host then return .bool false else return .bool (decide (lowerT' (dotRest dn) = lowerT' (dotRest host)))
def XtName (dn host : T) (w : World) (s : S) (y : R V) : Prop := (dn.count 42 = 0 → y = (.ok (.bool (decide (lowerT' dn = lowerT' host))), s)) ∧ (¬(dn.count 42 = 0) → (1 < dn.count 42 → XtWild "too many wildcards in certificate DNS name: " dn w s y) ∧ (¬(1 < dn.count 42) → (42 ∈ dotRest dn → XtWild "wildcard can only be present in the leftmost label: " dn w s y) ∧ (¬(42 ∈ dotRest dn) → (¬46 ∈ dn → XtWild "sole wildcard without additional labels are not support: " dn w s y) ∧ (¬(¬46 ∈ dn) → (¬dotHead dn = [42] → XtWild "partial wildcards in leftmost label are not supported: " dn w s y) ∧ (¬(¬dotHead dn = [42]) → (dotHead host = [] ∨ ¬46 ∈ host → y = (.ok (.bool false), s)) ∧ (¬(dotHead host = [] ∨ ¬46 ∈ host) → y = (.ok (.bool (decide (lowerT' (dotRest dn) = lowerT' (dotRest host)))), s)))))))
theorem xtName_iff {dn host w s y} : XtName dn host w s y ↔ Gives (xtName dn host) w s y := by
  unfold XtName xtName; exact gives_if (gives_pure) (gives_if (xtWild_iff) (gives_if (xtWild_iff) (gives_if (xtWild_iff) (gives_if (xtWild_iff) (gives_if (gives_pure) (gives_pure))))))
/-- _dnsname_match(dn, hostname) (:280-326), for a dn that is a text or None -/
def xtMatch (a : Option T × T) : L V := optL a.1 (fun dn => (do if dn = [] then return .bool false else xtName dn a.2)) (return .bool false)
def XtMatch (a : Option T × T) (w : World) (s : S) (y : R V) : Prop := (∀ dn, a.1 = some dn → (dn = [] → y = (.ok (.bool false), s)) ∧ (¬(dn = []) → XtName dn a.2 w s y)) ∧ (a.1 = none → y = (.ok (.bool false), s))
theorem xtMatch_iff {a w s y} : XtMatch a w s y ↔ Gives (xtMatch a) w s y := by
  unfold XtMatch xtMatch; exact optL_iff (fun _ => gives_if (gives_pure) (xtName_iff)) (gives_pure)
/-- The IPv6 address (:352-361) -/
def xtSix (n : V) : L V := do match ← tryL (α := V) (do let f ← rd (cls "socket") "AF_INET6"; fn "socket.inet_pton" [f,n] [] >>= fun v => return v) ["OSError", "AttributeError"] with | .inl e => (do let r ← lift (repA n); fail (valueX (r ++ cs (if e.is "OSError" = true then " is neither an IPv4 nor an IP6 address." else " is not an IPv4 address.")))) | .inr v => (return v)
def XtSix (n : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP (cls "socket") "AF_INET6" w s z' fun f s => On (w.ask "socket.inet_pton" [f,n] s []) z' fun v s => z' = (.ok (v), s)) ["OSError", "AttributeError"] y (fun e s => RepW w y .whole n s fun r s => y = (.error (valueX (r ++ cs (if e.is "OSError" = true then " is neither an IPv4 nor an IP6 address." else " is not an IPv4 address."))), s)) (fun v s => y = (.ok (v), s))
theorem xtSix_iff {n w s y} : XtSix n w s y ↔ Gives (xtSix n) w s y := by
  unfold XtSix xtSix; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- _inet_paton(ipname) (:329-361) -/
def xtPack (n : V) : L V := do match ← tryL (α := V) (fn "socket.inet_aton" [n] [] >>= fun v => return v) ["OSError"] with | .inl _e => (xtSix n) | .inr a => (do let t ← fn "socket.inet_ntoa" [a] []; let b ← lift (eqZ t n); let b ← lift (truthM b); if b = true then return a else do let r ← lift (repA n); fail (valueX (r ++ cs " is not a quad-dotted IPv4 address.")))
def XtPack (n : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "socket.inet_aton" [n] s []) z' fun v s => z' = (.ok (v), s)) ["OSError"] y (fun _e s => XtSix n w s y) (fun a s => On (w.ask "socket.inet_ntoa" [a] s []) y fun t s => EqZ w y t n s fun b s => Truth b w s y fun b s => (b = true → y = (.ok (a), s)) ∧ (¬b = true → RepW w y .whole n s fun r s => y = (.error (valueX (r ++ cs " is not a quad-dotted IPv4 address.")), s)))
theorem xtPack_iff {n w s y} : XtPack n w s y ↔ Gives (xtPack n) w s y := by
  unfold XtPack xtPack; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => xtSix_iff) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise))
/-- t without the whitespace at its end -/
def endCut (t : T) : T := (t.reverse.dropWhile UnicodeObj.isSpace).reverse
/-- _ipaddress_match(cert_ipaddress, host_ip) (:364-373), for a cert_ipaddress that is a text -/
def xtSame (a : T × V) : L V := do let p ← xtPack (.str (endCut a.1)); lift (eqZ p a.2) >>= fun v => return v
def XtSame (a : T × V) (w : World) (s : S) (y : R V) : Prop := Behind (XtPack (.str (endCut a.1)) w s) y fun p s => EqZ w y p a.2 s fun v s => y = (.ok (v), s)
theorem xtSame_iff {a w s y} : XtSame a w s y ↔ Gives (xtSame a) w s y := by
  unfold XtSame xtSame; exact behind_iff (fun _ => xtPack_iff) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => gives_pure
/-- `p if os.path.n(p) else None` -/
def xtThere (n : String) (p : V) : L V := do let b ← askF n [p] []; if b = true then return p else return .none
def XtThere (n : String) (p : V) (w : World) (s : S) (y : R V) : Prop := Behind (AskF n [p] [] w s) y fun b s => (b = true → y = (.ok (p), s)) ∧ (¬b = true → y = (.ok (.none), s))
theorem xtThere_iff {n p w s y} : XtThere n p w s y ↔ Gives (xtThere n p) w s y := by
  unfold XtThere xtThere; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_pure) (gives_pure)
/-- get_default_verify_paths() (:394-405); the named tuple is made outside. -/
def xtPaths (_u : Unit) : L V := do let p ← fn "_ssl.get_default_verify_paths" [] []; let a ← lift (itemAt p 0); let b ← lift (itemAt p 1); let c ← fn "os.environ.get" [a,b] []; let a ← lift (itemAt p 2); let b ← lift (itemAt p 3); let d ← fn "os.environ.get" [a,b] []; let c ← xtThere "os.path.isfile" c; let d ← xtThere "os.path.isdir" d; let l ← lift (argsM p); fn "DefaultVerifyPaths" (c :: d :: l) [] >>= fun r => return r
def XtPaths (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_ssl.get_default_verify_paths" [] s []) y fun p s => ItemAt p 0 w s y fun a s => ItemAt p 1 w s y fun b s => On (w.ask "os.environ.get" [a,b] s []) y fun c s => ItemAt p 2 w s y fun a s => ItemAt p 3 w s y fun b s => On (w.ask "os.environ.get" [a,b] s []) y fun d s => Behind (XtThere "os.path.isfile" c w s) y fun c s => Behind (XtThere "os.path.isdir" d w s) y fun d s => ArgsAt p w s y fun l s => On (w.ask "DefaultVerifyPaths" (c :: d :: l) s []) y fun r s => y = (.ok (r), s)
theorem xtPaths_iff {_u w s y} : XtPaths _u w s y ↔ Gives (xtPaths _u) w s y := by
  unfold XtPaths xtPaths; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => xtThere_iff) fun _ _ => behind_iff (fun _ => xtThere_iff) fun _ _ => step_iff (fun _ h => argsM_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-! ### _ASN1Object: `super().__new__` is that of the named tuple, which is outside. -/
/-- __new__(cls, oid) (:413-414) -/
def xaNew (a : V × V) : L V := do let p ← fn "_ssl.txt2obj" [a.2] [(cs "name",.bool false)]; let l ← lift (argsM p); fn "super().__new__" (a.1 :: l) [] >>= fun r => return r
def XaNew (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_ssl.txt2obj" [a.2] s [(cs "name",.bool false)]) y fun p s => ArgsAt p w s y fun l s => On (w.ask "super().__new__" (a.1 :: l) s []) y fun r s => y = (.ok (r), s)
theorem xaNew_iff {a w s y} : XaNew a w s y ↔ Gives (xaNew a) w s y := by
  unfold XaNew xaNew; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => argsM_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- fromnid(nid) (:416-420), a.1 is cls -/
def xaId (a : V × V) : L V := do let p ← fn "_ssl.nid2obj" [a.2] []; let l ← lift (argsM p); fn "super().__new__" (a.1 :: l) [] >>= fun r => return r
def XaId (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_ssl.nid2obj" [a.2] s []) y fun p s => ArgsAt p w s y fun l s => On (w.ask "super().__new__" (a.1 :: l) s []) y fun r s => y = (.ok (r), s)
theorem xaId_iff {a w s y} : XaId a w s y ↔ Gives (xaId a) w s y := by
  unfold XaId xaId; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => argsM_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- fromname(name) (:422-426), a.1 is cls -/
def xaName (a : V × V) : L V := do let p ← fn "_ssl.txt2obj" [a.2] [(cs "name",.bool true)]; let l ← lift (argsM p); fn "super().__new__" (a.1 :: l) [] >>= fun r => return r
def XaName (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_ssl.txt2obj" [a.2] s [(cs "name",.bool true)]) y fun p s => ArgsAt p w s y fun l s => On (w.ask "super().__new__" (a.1 :: l) s []) y fun r s => y = (.ok (r), s)
theorem xaName_iff {a w s y} : XaName a w s y ↔ Gives (xaName a) w s y := by
  unfold XaName xaName; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => argsM_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-! ### Dates and certificates -/
def asciiL (t : T) : L T := lift (asciiM t) >>= fun b => return b
/-- t.encode('ascii'): its characters as bytes, or a UnicodeEncodeError -/
def AsciiL (t : T) (_ : World) (s : S) (y : R T) : Prop := Ascii t s y fun b => y = (.ok b, s)
theorem asciiL_iff {t w s y} : AsciiL t w s y ↔ Gives (asciiL t) w s y := step_iff (K := fun b s => y = (.ok b, s)) (fun _ h => ascii_iff fun b => h b s) fun _ _ => gives_pure
def tlsMonths : List T := ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"].map cs
/-- t.title() -/
def titleT (t : T) : T := match UnicodeObj.unicodeTitle t with | .ok r => r | .error _ => t
/-- cert_time_to_seconds(cert_time) (:1512-1540), for a text; strptime() gives a struct_time, and a tuple is taken: for another answer the entry says nothing. -/
def xtTime (t : T) : L V := do if titleT (t.take 3) ∈ tlsMonths then do let p ← fn "time.strptime" [.str (t.drop 3),st " %d %H:%M:%S %Y GMT"] []; let y' ← lift (itemAt p 0); if isTuple p = true then fn "calendar.timegm" [V.list (y' :: .int (tlsMonths.idxOf (titleT (t.take 3)) + 1) :: ((p.members.getD []).drop 2).take 4)] [] >>= fun v => return v else fail badShape else do let r ← lift (repA (.str t)); fail (valueX (cs "time data " ++ (r ++ cs " does not match format \"%b %d %H:%M:%S %Y GMT\"")))
def XtTime (t : T) (w : World) (s : S) (y : R V) : Prop := (titleT (t.take 3) ∈ tlsMonths → On (w.ask "time.strptime" [.str (t.drop 3),st " %d %H:%M:%S %Y GMT"] s []) y fun p s => ItemAt p 0 w s y fun y' s => (isTuple p = true → On (w.ask "calendar.timegm" [V.list (y' :: .int (tlsMonths.idxOf (titleT (t.take 3)) + 1) :: ((p.members.getD []).drop 2).take 4)] s []) y fun v s => y = (.ok (v), s)) ∧ (¬(isTuple p = true) → y = (.error badShape, s))) ∧ (¬(titleT (t.take 3) ∈ tlsMonths) → RepW w y .whole (.str t) s fun r s => y = (.error (valueX (cs "time data " ++ (r ++ cs " does not match format \"%b %d %H:%M:%S %Y GMT\""))), s))
theorem xtTime_iff {t w s y} : XtTime t w s y ↔ Gives (xtTime t) w s y := by
  unfold XtTime xtTime; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_raise)) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- The text that v is, for a str -/
def textOf : V → Option T | .str t => some t | _ => none
/-- `v.n` for a value without that attribute -/
def tlsLacks (v : V) (n : String) : X := builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ (cs "' object has no attribute '" ++ (cs n ++ cs "'"))))
/-- cert_time_to_seconds() of a value that is no str and no object of the outside: the title() of the first three bytes of bytes or a bytearray is no str, and so none of the months. -/
def xtOdd (v : V) : L V := do let c ← lift (Wh.cutM v "slice(None, 3, None)" fun _ l => l.take 3); if (rawIn c).isSome = true then do let r ← lift (repA v); fail (valueX (cs "time data " ++ (r ++ cs " does not match format \"%b %d %H:%M:%S %Y GMT\""))) else fail (tlsLacks c "title")
def XtOdd (v : V) (w : World) (s : S) (y : R V) : Prop := Wh.Cut v "slice(None, 3, None)" (fun _ l => l.take 3) w s y fun c s => ((rawIn c).isSome = true → RepW w y .whole v s fun r s => y = (.error (valueX (cs "time data " ++ (r ++ cs " does not match format \"%b %d %H:%M:%S %Y GMT\""))), s)) ∧ (¬(rawIn c).isSome = true → y = (.error (tlsLacks c "title"), s))
theorem xtOdd_iff {v w s y} : XtOdd v w s y ↔ Gives (xtOdd v) w s y := by
  unfold XtOdd xtOdd; exact step_iff (fun _ h => Wh.cut_iff h) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (gives_raise)
/-- cert_time_to_seconds(cert_time) (:1512-1540), for each value but an object of the outside -/
def xtWhen (v : V) : L V := optL (textOf v) xtTime (do if isObj v = true then fail badShape else xtOdd v)
def XtWhen (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, textOf v = some t → XtTime t w s y) ∧ (textOf v = none → (isObj v = true → y = (.error badShape, s)) ∧ (¬isObj v = true → XtOdd v w s y))
theorem xtWhen_iff {v w s y} : XtWhen v w s y ↔ Gives (xtWhen v) w s y := by
  unfold XtWhen xtWhen; exact optL_iff (fun _ => xtTime_iff) (gives_if (gives_raise) (xtOdd_iff))
def pemHead : T := cs "-----BEGIN CERTIFICATE-----"
def pemFoot : T := cs "-----END CERTIFICATE-----"
/-- DER_cert_to_PEM_cert(der_cert_bytes) (:1545-1550) -/
def xtPem (d : V) : L V := do let b ← fn "base64.b64encode" [d] [(cs "wrapcol",.int 64)]; let t ← fn "str" [b,st "ASCII"] []; let t ← lift (fmtA t); return .str (pemHead ++ (cs "\n" ++ (t ++ (cs "\n" ++ (pemFoot ++ cs "\n")))))
def XtPem (d : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "base64.b64encode" [d] s [(cs "wrapcol",.int 64)]) y fun b s => On (w.ask "str" [b,st "ASCII"] s []) y fun t s => FmtA t w s y fun t s => y = (.ok (.str (pemHead ++ (cs "\n" ++ (t ++ (cs "\n" ++ (pemFoot ++ cs "\n")))))), s)
theorem xtPem_iff {d w s y} : XtPem d w s y ↔ Gives (xtPem d) w s y := by
  unfold XtPem xtPem; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure
/-- t.strip() -/
def bothCut (t : T) : T := endCut (t.dropWhile UnicodeObj.isSpace)
/-- t[n:-m] for m > 0 -/
def between (n m : Nat) (t : T) : T := (t.take (t.length - m)).drop n
/-- PEM_cert_to_DER_cert(pem_cert_string) (:1552-1563), for a text; the two lines are 27 and 25 characters long. -/
def xtDer (t : T) : L V := do if ¬pemHead <+: t then fail (valueE "Invalid PEM encoding; must start with -----BEGIN CERTIFICATE-----") else do if ¬pemFoot <:+ bothCut t then fail (valueE "Invalid PEM encoding; must end with -----END CERTIFICATE-----") else do let b ← asciiL (between 27 25 (bothCut t)); fn "base64.decodebytes" [bytesV b] [] >>= fun v => return v
def XtDer (t : T) (w : World) (s : S) (y : R V) : Prop := (¬pemHead <+: t → y = (.error (valueE "Invalid PEM encoding; must start with -----BEGIN CERTIFICATE-----"), s)) ∧ (¬(¬pemHead <+: t) → (¬pemFoot <:+ bothCut t → y = (.error (valueE "Invalid PEM encoding; must end with -----END CERTIFICATE-----"), s)) ∧ (¬(¬pemFoot <:+ bothCut t) → Behind (AsciiL (between 27 25 (bothCut t)) w s) y fun b s => On (w.ask "base64.decodebytes" [bytesV b] s []) y fun v s => y = (.ok (v), s)))
theorem xtDer_iff {t w s y} : XtDer t w s y ↔ Gives (xtDer t) w s y := by
  unfold XtDer xtDer; exact gives_if (gives_raise) (gives_if (gives_raise) (behind_iff (fun _ => asciiL_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))
/-- PEM_cert_to_DER_cert(pem_cert_string) (:1552-1563), for each value but an object of the outside: bytes and a bytearray have a startswith() that takes no str. -/
def xtPemIn (v : V) : L V := optL (textOf v) xtDer (do if isObj v = true then fail badShape else do if (rawIn v).isSome = true then fail (typeX (cs "startswith first arg must be bytes or a tuple of bytes, not str")) else fail (tlsLacks v "startswith"))
def XtPemIn (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, textOf v = some t → XtDer t w s y) ∧ (textOf v = none → (isObj v = true → y = (.error badShape, s)) ∧ (¬isObj v = true → ((rawIn v).isSome = true → y = (.error (typeX (cs "startswith first arg must be bytes or a tuple of bytes, not str")), s)) ∧ (¬(rawIn v).isSome = true → y = (.error (tlsLacks v "startswith"), s))))
theorem xtPemIn_iff {v w s y} : XtPemIn v w s y ↔ Gives (xtPemIn v) w s y := by
  unfold XtPemIn xtPemIn; exact optL_iff (fun _ => xtDer_iff) (gives_if (gives_raise) (gives_if (gives_raise) (gives_raise)))
/-- _PROTOCOL_NAMES: the names of _SSLMethod by their numbers -/
def methodNames : V := dictOf ([(2, "PROTOCOL_TLS"), (3, "PROTOCOL_TLSv1"), (4, "PROTOCOL_TLSv1_1"), (5, "PROTOCOL_TLSv1_2"), (16, "PROTOCOL_TLS_CLIENT"), (17, "PROTOCOL_TLS_SERVER")].map fun p : Int × String => (.int p.1, st p.2))
/-- get_protocol_name(protocol_code) (:1587-1588) -/
def xtMethod (v : V) : L V := optL (Cx.noHash v) (fun t => (fail (typeX (cs "cannot use '" ++ (kindName v ++ (cs "' as a frozendict key (unhashable type: '" ++ (t ++ cs "')"))))))) (lift (getM methodNames v (st "<unknown>")) >>= fun r => return r)
def XtMethod (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (Cx.noHash v) = some t → y = (.error (typeX (cs "cannot use '" ++ (kindName v ++ (cs "' as a frozendict key (unhashable type: '" ++ (t ++ cs "')"))))), s)) ∧ ((Cx.noHash v) = none → GetAt methodNames v (st "<unknown>") w s y fun r s => y = (.ok (r), s))
theorem xtMethod_iff {v w s y} : XtMethod v w s y ↔ Gives (xtMethod v) w s y := by
  unfold XtMethod xtMethod; exact optL_iff (fun _ => gives_raise) (step_iff (fun _ h => getM_iff h) fun _ _ => gives_pure)
/-- The first byte of b over 127, and its place -/
def asciiBad (b : T) : Option (Nat × Nat) := b.zipIdx.find? fun p => decide (128 ≤ p.1)
def hexDigit (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n
/-- v.decode('ascii'), of bytes, a bytearray or an object -/
def xtText (v : V) : L V := optL (rawIn v) (fun b => (optL (asciiBad b) (fun p => (fail (builtinX "UnicodeDecodeError" ["UnicodeError", "ValueError"] (cs "'ascii' codec can't decode byte 0x" ++ (hexDigit (p.1 / 16) :: hexDigit (p.1 % 16) :: (cs " in position " ++ (Bd.num p.2 ++ cs ": ordinal not in range(128)"))))))) (return .str b))) (me v "decode" [st "ascii"] [] >>= fun t => return t)
def XtText (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ b, (rawIn v) = some b → (∀ p, (asciiBad b) = some p → y = (.error (builtinX "UnicodeDecodeError" ["UnicodeError", "ValueError"] (cs "'ascii' codec can't decode byte 0x" ++ (hexDigit (p.1 / 16) :: hexDigit (p.1 % 16) :: (cs " in position " ++ (Bd.num p.2 ++ cs ": ordinal not in range(128)"))))), s)) ∧ ((asciiBad b) = none → y = (.ok (.str b), s))) ∧ ((rawIn v) = none → MethK v "decode" [st "ascii"] [] w s y fun t s => y = (.ok (t), s))
theorem xtText_iff {v w s y} : XtText v w s y ↔ Gives (xtText v) w s y := by
  unfold XtText xtText; exact optL_iff (fun _ => optL_iff (fun _ => gives_raise) (gives_pure)) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

