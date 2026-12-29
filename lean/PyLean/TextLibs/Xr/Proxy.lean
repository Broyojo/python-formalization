import PyLean.TextLibs.Xr.Transport

/-! Lib/xmlrpc/client.py: Transport.request, single_request and parse_response (:1136-1174, :1303-1325), and ServerProxy (:1395-1474), with the laws, in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-! ### request (:1136-1147) -/
def resets : List String := ["errno.ECONNRESET", "errno.ECONNABORTED", "errno.EPIPE"]
/-- `v in (a, b, ...)`, for the values that the state has under these names -/
def oneOf (v : V) (yes no : M V) : List String → M V
  | [] => no
  | n :: l => do ifM (← cmpM .eq (← priv n) v) yes (oneOf v yes no l)
def OneOf (v : V) (w : World) (y : R V) (Yes No : S → Prop) : List String → S → Prop
  | [], s => No s
  | n :: l, s => Priv s n y fun a => Got (CmpAt .eq a v w s) y fun r s => IsTrue r w s y Yes (OneOf v w y Yes No l)
theorem oneOf_iff {v w y} {Yes No : S → Prop} {yes no : M V} (h1 : ∀ s, Yes s ↔ y = yes w s) (h2 : ∀ s, No s ↔ y = no w s) : ∀ l s, OneOf v w y Yes No l s ↔ y = oneOf v yes no l w s
  | [], s => h2 s
  | n :: l, s => by unfold OneOf oneOf; simp only [bind_run]; exact priv_iff fun _ => got_iff (fun _ => cmp_iff) fun _ _ => ifM_iff h1 (oneOf_iff h1 h2 l)
def single (host handler body verbose : V) : M V := call "self.single_request" [host, handler, body, verbose]
/-- What an exception of the first try makes: e.errno is in the state under error.errno. -/
def afterFirst (host handler body verbose : V) (e : X) : M V :=
  if e.is "RemoteDisconnected" = true then single host handler body verbose else do oneOf (← priv "error.errno") (single host handler body verbose) (raise e) resets
def request (host handler body verbose : V) : M V := tryX (single host handler body verbose) ["RemoteDisconnected", "OSError"] (afterFirst host handler body verbose)
/-- One request; a RemoteDisconnected, or an OSError whose errno is one of the three, makes one more, with the same arguments, and the result of this is the result, whatever it is. Every other exception goes on. -/
def RequestAt (host handler body verbose : V) (w : World) (s : S) (y : R V) : Prop :=
  let Again (s : S) : Prop := y = w.ask "self.single_request" [host, handler, body, verbose] s
  Or (w.ask "self.single_request" [host, handler, body, verbose] s) ["RemoteDisconnected", "OSError"] y (fun e s => (e.is "RemoteDisconnected" = true → Again s) ∧ (¬e.is "RemoteDisconnected" = true →
    Priv s "error.errno" y fun n => OneOf n w y Again (fun s => y = (.error e, s)) ["errno.ECONNRESET", "errno.ECONNABORTED", "errno.EPIPE"] s)) fun v s => y = (.ok v, s)
theorem request_iff {h g b v w s y} : RequestAt h g b v w s y ↔ y = request h g b v w s := by
  unfold request; rw [try_run]
  refine or_iff (fun e s => ?_) fun _ _ => Iff.rfl
  unfold afterFirst; rw [ite_run]
  exact if_iff Iff.rfl (by rw [bind_run]; exact priv_iff fun _ => oneOf_iff (yes := single h g b v) (no := raise e) (fun _ => Iff.rfl) (fun _ => Iff.rfl) resets s)

/-! ### single_request (:1149-1174) -/
/-- The try block: the answer of parse_response, or the response whose status is not 200 -/
def firstPart (host handler body verbose : V) : M (Bool × V) := do
  let conn ← call "self.send_request" [host, handler, body, verbose]
  let resp ← method "getresponse" conn []
  ifM (← cmpM .eq (← method ".status" resp []) (.int 200)) (do let _ ← putA "self.verbose" verbose; return (true, ← call "self.parse_response" [resp])) (return (false, resp))
def FirstPartAt (host handler body verbose : V) (w : World) (s : S) (z : R (Bool × V)) : Prop := On (w.ask "self.send_request" [host, handler, body, verbose] s) z fun c s => Got (Method "getresponse" c [] [] w s) z fun r s =>
  Got (Method ".status" r [] [] w s) z fun k s => Got (CmpAt .eq k (.int 200) w s) z fun q s => IsTrue q w s z (fun s => On (w.ask "self.parse_response" [r] (s.put [(cs "self.verbose", verbose)])) z fun v s => z = (.ok (true, v), s)) fun s => z = (.ok (false, r), s)
theorem firstPart_iff {h g b v w s z} : FirstPartAt h g b v w s z ↔ z = firstPart h g b v w s := by
  unfold firstPart; simp only [bind_run]
  exact on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifM_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => Iff.rfl) fun _ => Iff.rfl
/-- `raise ProtocolError(...)`: its attributes are put under these names. -/
def raiseProtocol (host handler resp : V) : M V := do
  let url ← addM host handler
  let status ← method ".status" resp []
  let reason ← method ".reason" resp []
  let headers ← dictM (← method "getheaders" resp [])
  fun _ s => (.error (errorX "ProtocolError" []), s.put [(cs "raised.url", url), (cs "raised.errcode", status), (cs "raised.errmsg", reason), (cs "raised.headers", headers)])
def RaiseProtocolAt (host handler resp : V) (w : World) (y : R V) (s : S) : Prop := Got (AddAt host handler w s) y fun u s => Got (Method ".status" resp [] [] w s) y fun k s => Got (Method ".reason" resp [] [] w s) y fun m s =>
  Got (Method "getheaders" resp [] [] w s) y fun l s => Got (DictAt l w s) y fun h s => y = (.error (errorX "ProtocolError" []), s.put [(cs "raised.url", u), (cs "raised.errcode", k), (cs "raised.errmsg", m), (cs "raised.headers", h)])
theorem raiseProtocol_iff {h g r w y s} : RaiseProtocolAt h g r w y s ↔ y = raiseProtocol h g r w s := by
  unfold raiseProtocol; simp only [bind_run]
  exact got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => dict_iff) fun _ _ => Iff.rfl
def onError {α : Type} (e : X) : M α := if e.is "Fault" = true then raise e else do let _ ← call "self.close"; raise e
def singleRequest (host handler body verbose : V) : M V := do
  let (done, v) ← tryX (firstPart host handler body verbose) ["Fault", "Exception"] onError
  if done = true then return v else do
    ifV (← method "getheader" v [st "content-length", st ""]) (do let _ ← method "read" v []; raiseProtocol host handler v) (raiseProtocol host handler v)
/-- With the status 200 the answer is that of parse_response. An exception up to there closes the connection and goes on, unless it is a Fault, or none of class Exception; when the close raises too, that exception goes on. With another status the response is read when it says a length, and a ProtocolError tells the host and the handler as one text, the status, the reason and the headers as a dict; the connection stays. -/
def SingleRequestAt (host handler body verbose : V) (w : World) (s : S) (y : R V) : Prop := Tried (FirstPartAt host handler body verbose w s) ["Fault", "Exception"] y
  (fun e s => (e.is "Fault" = true → y = (.error e, s)) ∧ (¬e.is "Fault" = true → On (w.ask "self.close" [] s) y fun _ s => y = (.error e, s)))
  fun p s => (p.1 = true → y = (.ok p.2, s)) ∧ (¬p.1 = true → Got (Method "getheader" p.2 [st "content-length", st ""] [] w s) y fun l s =>
    IfV l w s y (fun s => Got (Method "read" p.2 [] [] w s) y fun _ s => RaiseProtocolAt host handler p.2 w y s) (RaiseProtocolAt host handler p.2 w y))
theorem else_then {α β : Type} {r : R α} {c} {g : X → S → R α} {k : α → S → R β} (h : ∀ e s, ∃ x t, g e s = (.error x, t)) : Then (Else r c g fun a s => (.ok a, s)) k = Else r c (fun e s => Then (g e s) k) k := by
  rcases r with ⟨e | a, s⟩
  · unfold Else; dsimp only; split <;> rfl
  · rfl
theorem singleRequest_iff {h g b v w s y} : SingleRequestAt h g b v w s y ↔ y = singleRequest h g b v w s := by
  unfold singleRequest; rw [bind_run, try_run, else_then]
  · refine tried_iff (fun _ => firstPart_iff) (fun e s => ?_) fun p s => ?_
    · unfold onError; rw [ite_run, then_ite]
      exact if_iff Iff.rfl (by rw [bind_run, then_then]; exact on_iff fun _ _ => Iff.rfl)
    · dsimp only; rw [ite_run]
      exact if_iff Iff.rfl (by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => raiseProtocol_iff) fun _ => raiseProtocol_iff)
  · intro e s; unfold onError; rw [ite_run]
    split
    · exact ⟨_, _, rfl⟩
    · rw [bind_run]
      rcases call "self.close" [] [] w s with ⟨x | a, t⟩
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩

/-! ### parse_response (:1303-1325) -/
def pour (stream p : V) : Nat → M V
  | 0 => raise fuelX
  | n + 1 => do
    let data ← method "read" stream [.int 1024]
    let rest : M V := do let _ ← method "feed" p [data]; pour stream p n
    ifV data (do ifV (← tr "self.verbose") (do let _ ← call "print" [st "body:", .str (← reprM data)]; rest) rest) (return .none)
/-- Pieces of 1024 are read until one is false; each goes to the parser, after it is printed when verbose is true. -/
def Pour (stream p : V) (w : World) (y : R V) : Nat → S → Prop
  | 0, s => y = (.error fuelX, s)
  | n + 1, s => Got (Method "read" stream [.int 1024] [] w s) y fun d s => IfV d w s y (fun s => Tr s "self.verbose" y fun v =>
    IfV v w s y (fun s => Repr d w s y fun t s => On (w.ask "print" [st "body:", .str t] s) y fun _ s => Got (Method "feed" p [d] [] w s) y fun _ s => Pour stream p w y n s) fun s => Got (Method "feed" p [d] [] w s) y fun _ s => Pour stream p w y n s) fun s => y = (.ok .none, s)
theorem pour_iff {q p w y} : ∀ n s, Pour q p w y n s ↔ y = pour q p n w s
  | 0, _ => Iff.rfl
  | n + 1, s => by
    unfold Pour pour; simp only [bind_run]
    have rest : ∀ d s, (Got (Method "feed" p [d] [] w s) y fun _ s => Pour q p w y n s) ↔ y = (do let _ ← method "feed" p [d]; pour q p n : M V) w s := fun d s => by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => pour_iff n _
    exact got_iff (fun _ => method_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact own_iff fun _ => ifV_iff (fun _ => by simp only [bind_run]; exact repr_iff fun _ _ => on_iff fun _ _ => by rw [← bind_run]; exact rest _ _) (rest _)) fun _ => Iff.rfl
def parseWith (n : Nat) (response stream : V) (other : Bool) : M V := do
  let (p, u) ← unpack2 (← call "self.getparser")
  let _ ← pour stream p n
  if other = true then do let _ ← method "close" stream []; let _ ← method "close" p []; method "close" u [] else do let _ ← method "close" p []; method "close" u []
def parseResponse (n : Nat) (response : V) : M V := do
  let zip : M V := do ifM (← cmpM .eq (← method "getheader" response [st "Content-Encoding", st ""]) (st "gzip")) (do parseWith n response (← call "GzipDecodedResponse" [response]) true) (parseWith n response response false)
  if known response = true then parseWith n response response false else do ifM (← call "hasattr" [response, st "getheader"]) zip (parseWith n response response false)
def ParseWith (n : Nat) (stream : V) (other : Bool) (w : World) (y : R V) (s : S) : Prop := On (w.ask "self.getparser" [] s) y fun g s => Unpack2 g w s y fun p u s =>
  Got (fun z => Pour stream p w z n s) y fun _ s => (other = true → Got (Method "close" stream [] [] w s) y fun _ s => Got (Method "close" p [] [] w s) y fun _ s => Method "close" u [] [] w s y) ∧ (¬other = true → Got (Method "close" p [] [] w s) y fun _ s => Method "close" u [] [] w s y)
/-- A response that has getheader and says that it is gzip is read through a GzipDecodedResponse, which is closed at the end; the response itself is not closed. The parser is closed, and the answer is that of the close of the target. -/
def ParseResponseAt (n : Nat) (response : V) (w : World) (s : S) (y : R V) : Prop := (known response = true → ParseWith n response false w y s) ∧ (¬known response = true → On (w.ask "hasattr" [response, st "getheader"] s) y fun h s => IsTrue h w s y (fun s =>
  Got (Method "getheader" response [st "Content-Encoding", st ""] [] w s) y fun e s => Got (CmpAt .eq e (st "gzip") w s) y fun r s => IsTrue r w s y (fun s => On (w.ask "GzipDecodedResponse" [response] s) y fun z s => ParseWith n z true w y s) (ParseWith n response false w y)) (ParseWith n response false w y))
theorem parseWith_iff {n a q o w y s} : ParseWith n q o w y s ↔ y = parseWith n a q o w s := by
  unfold parseWith; simp only [bind_run]
  refine on_iff fun _ _ => unpack2_iff fun _ _ _ => got_iff (fun _ => pour_iff _ _) fun _ _ => ?_
  rw [ite_run]
  exact if_iff (by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => method_iff) (by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => method_iff)
theorem parseResponse_iff {n v w s y} : ParseResponseAt n v w s y ↔ y = parseResponse n v w s := by
  unfold parseResponse; rw [ite_run]
  exact if_iff parseWith_iff (by
    rw [bind_run]
    exact on_iff fun _ _ => ifM_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifM_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => parseWith_iff) fun _ => parseWith_iff) fun _ => parseWith_iff)
theorem le_ifV {v : V} {a a' b b' : M V} (h1 : Le a a') (h2 : Le b b') : Le (ifV v a b) (ifV v a' b') := by unfold ifV; exact le_ite h2 (le_ifM h1 h2)
theorem pour_le {q p : V} : ∀ n, Le (pour q p n) (pour q p (n + 1))
  | 0 => le_none _
  | n + 1 => by
    unfold pour
    have r (d : V) : Le (do let _ ← method "feed" p [d]; pour q p n) (do let _ ← method "feed" p [d]; pour q p (n + 1)) := le_bind (le_refl _) fun _ => pour_le n
    exact le_bind (le_refl _) fun d => le_ifV (le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => r d) (r d)) (le_refl _)
theorem parseWith_le {n a q o} : Le (parseWith n a q o) (parseWith (n + 1) a q o) := le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (pour_le n) fun _ => le_refl _
theorem parseResponse_settled (v : V) : Settled fun n => parseResponse n v := settled fun n => by
  unfold parseResponse
  exact le_ite parseWith_le (le_bind (le_refl _) fun _ => le_ifM (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifM (le_bind (le_refl _) fun _ => parseWith_le) parseWith_le) parseWith_le)

/-! ### ServerProxy (:1395-1474) -/
def sp (n : String) : String := "self._ServerProxy__" ++ n
/-- `v == t` for a scheme and a text -/
def isScheme (v : V) (t : String) (a b : M V) : M V := do ifM (← cmpM .eq v (st t)) a b
def IsScheme (v : V) (t : String) (w : World) (s : S) (y : R V) (A B : S → Prop) : Prop := Got (CmpAt .eq v (st t) w s) y fun r s => IsTrue r w s y A B
theorem isScheme_iff {v t w s y} {A B : S → Prop} {a b : M V} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : IsScheme v t w s y A B ↔ y = isScheme v t a b w s := by unfold isScheme; rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifM_iff h1 h2
/-- `v in ("http", "https")` compares each text with v. -/
def isKnown (v : V) (a b : M V) : M V := do ifM (← cmpM .eq (st "http") v) a (do ifM (← cmpM .eq (st "https") v) a b)
def IsKnown (v : V) (w : World) (s : S) (y : R V) (A B : S → Prop) : Prop := Got (CmpAt .eq (st "http") v w s) y fun r s => IsTrue r w s y A fun s => Got (CmpAt .eq (st "https") v w s) y fun r s => IsTrue r w s y A B
theorem isKnown_iff {v w s y} {A B : S → Prop} {a b : M V} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : IsKnown v w s y A B ↔ y = isKnown v a b w s := by
  unfold isKnown; rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifM_iff h1 fun _ => by rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifM_iff h1 h2
def protocolX : X := builtinX "OSError" [] (cs "unsupported XML-RPC protocol")
theorem ifV_then {α β : Type} (v : V) (a b : M α) (k : α → S → R β) (w s) : Then (ifV v a b w s) k = ifV v (fun w s => Then (a w s) k) (fun w s => Then (b w s) k) w s := by
  unfold ifV; rw [ite_run, ite_run, then_ite, then_ifM]
def proxyEnd (transport encoding verbose allow_none : V) : M V := do
  let _ ← putA (sp "transport") transport
  let _ ← ifV encoding (putA (sp "encoding") encoding) (putA (sp "encoding") (st "utf-8"))
  let _ ← putA (sp "verbose") verbose
  let _ ← putA (sp "allow_none") allow_none
  return .none
def newTransport (scheme use_datetime use_builtin_types headers context : V) : M V :=
  let kw := [(cs "use_datetime", use_datetime), (cs "use_builtin_types", use_builtin_types), (cs "headers", headers)]
  isScheme scheme "https" (call "SafeTransport" [] (kw ++ [(cs "context", context)])) (call "Transport" [] kw)
def proxyMain (scheme netloc a b c transport encoding verbose allow_none use_datetime use_builtin_types headers context : V) : M V := do
  let _ ← putA (sp "host") netloc
  let handler ← call "urllib.parse.urlunsplit" [V.list [st "", st "", a, b, c]]
  let _ ← putA (sp "handler") handler
  let _ ← ifV handler (return .none) (putA (sp "handler") (st "/RPC2"))
  if transport = .none then do proxyEnd (← newTransport scheme use_datetime use_builtin_types headers context) encoding verbose allow_none else proxyEnd transport encoding verbose allow_none
def proxyInit (uri transport encoding verbose allow_none use_datetime use_builtin_types headers context : V) : M V := do
  let p ← call "urllib.parse.urlsplit" [uri]
  match tupleOf p with
  | some [scheme, netloc, a, b, c] =>
    let go := proxyMain scheme netloc a b c transport encoding verbose allow_none use_datetime use_builtin_types headers context
    isKnown scheme go (raise protocolX)
  | _ => raise badShape
def ProxyEndAt (t e v a : V) (w : World) (s : S) (y : R V) : Prop := IfV e w (s.put [(cs (sp "transport"), t)]) y
  (fun s => y = (.ok .none, s.put [(cs (sp "encoding"), e), (cs (sp "verbose"), v), (cs (sp "allow_none"), a)])) fun s => y = (.ok .none, s.put [(cs (sp "encoding"), st "utf-8"), (cs (sp "verbose"), v), (cs (sp "allow_none"), a)])
def NewTransportAt (scheme d b h x : V) (w : World) (s : S) (y : R V) : Prop := IsScheme scheme "https" w s y
  (fun s => y = w.ask "SafeTransport" [] s [(cs "use_datetime", d), (cs "use_builtin_types", b), (cs "headers", h), (cs "context", x)]) fun s => y = w.ask "Transport" [] s [(cs "use_datetime", d), (cs "use_builtin_types", b), (cs "headers", h)]
def ProxyMainAt (scheme netloc a b c t e v n d u h x : V) (w : World) (y : R V) (s : S) : Prop :=
  let End (s : S) : Prop := (t = .none → Got (NewTransportAt scheme d u h x w s) y fun t s => ProxyEndAt t e v n w s y) ∧ (¬t = .none → ProxyEndAt t e v n w s y)
  On (w.ask "urllib.parse.urlunsplit" [V.list [st "", st "", a, b, c]] (s.put [(cs (sp "host"), netloc)])) y fun g s => IfV g w (s.put [(cs (sp "handler"), g)]) y End fun s => End (s.put [(cs (sp "handler"), st "/RPC2")])
/-- The scheme is http or https, else nothing is set. The host is that of the address, the handler all of it behind the host, "/RPC2" when this is empty. A transport that is given is kept; else a new one is made, of the class that the scheme says, with the options, and the context for https only. A false encoding is utf-8. -/
def ProxyInitAt (uri t e v n d u h x : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "urllib.parse.urlsplit" [uri] s) y fun p s =>
  (∀ scheme netloc a b c, p = Dt.tupleV [scheme, netloc, a, b, c] → IsKnown scheme w s y (ProxyMainAt scheme netloc a b c t e v n d u h x w y) fun s => y = (.error protocolX, s)) ∧
  ((∀ scheme netloc a b c, p ≠ Dt.tupleV [scheme, netloc, a, b, c]) → y = (.error badShape, s))
theorem proxyEnd_iff {t e v a w s y} : ProxyEndAt t e v a w s y ↔ y = proxyEnd t e v a w s := by
  unfold proxyEnd; rw [bind_run, put_run, then_ok, bind_run, ifV_then]
  exact ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
theorem newTransport_iff {c d b h x w s y} : NewTransportAt c d b h x w s y ↔ y = newTransport c d b h x w s := isScheme_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
theorem proxyMain_iff {q r a b c t e v n d u h x w y s} : ProxyMainAt q r a b c t e v n d u h x w y s ↔ y = proxyMain q r a b c t e v n d u h x w s := by
  have k : ∀ s, ((t = .none → Got (NewTransportAt q d u h x w s) y fun t s => ProxyEndAt t e v n w s y) ∧ (¬t = .none → ProxyEndAt t e v n w s y)) ↔ y = (if t = .none then do proxyEnd (← newTransport q d u h x) e v n else proxyEnd t e v n : M V) w s := fun s => by
    rw [ite_run]; exact if_iff (by rw [bind_run]; exact got_iff (fun _ => newTransport_iff) fun _ _ => proxyEnd_iff) proxyEnd_iff
  unfold proxyMain; rw [bind_run, put_run, then_ok, bind_run]
  refine on_iff fun g s => ?_
  rw [bind_run, put_run, then_ok, bind_run, ifV_then]
  exact ifV_iff (fun _ => k _) fun _ => k _
theorem proxyInit_iff {uri t e v n d u h x w s y} : ProxyInitAt uri t e v n d u h x w s y ↔ y = proxyInit uri t e v n d u h x w s := by
  unfold proxyInit; rw [bind_run]
  refine on_iff fun p s => ?_
  by_cases z : ∃ q r a b c, p = Dt.tupleV [q, r, a, b, c]
  · obtain ⟨q, r, a, b, c, rfl⟩ := z
    rw [tupleOf_iff.2 rfl]
    refine Iff.trans ⟨fun l => l.1 q r a b c rfl, fun l => ⟨fun q' r' a' b' c' e => ?_, fun f => absurd rfl (f q r a b c)⟩⟩ (isKnown_iff (fun _ => proxyMain_iff) fun _ => Iff.rfl)
    cases e; exact l
  · have : ∀ m : V → V → V → V → V → M V, (match tupleOf p with | some [q, r, a, b, c] => m q r a b c | _ => raise badShape : M V) = raise badShape := fun m => by
      split
      · rename_i f; exact absurd ⟨_, _, _, _, _, tupleOf_iff.1 f⟩ z
      · rfl
    rw [this]
    exact ⟨fun l => l.2 fun q r a b c f => z ⟨q, r, a, b, c, f⟩, fun l => ⟨fun q r a b c f => absurd ⟨q, r, a, b, c, f⟩ z, fun _ => l⟩⟩
def proxyClose : M V := do let _ ← method "close" (← priv (sp "transport")) []; return .none
def ProxyCloseAt (w : World) (s : S) (y : R V) : Prop := Priv s (sp "transport") y fun t => Got (Method "close" t [] [] w s) y fun _ s => y = (.ok .none, s)
theorem proxyClose_iff {w s y} : ProxyCloseAt w s y ↔ y = proxyClose w s := by unfold proxyClose; simp only [bind_run]; exact priv_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
def keyZero : X := builtinX "KeyError" ["LookupError"] (cs "0")
/-- `v[0]` of a value with one member. A dict is asked for the key 0, which True and False can be too. -/
def firstOf (v : V) : M V := match textOf v with
  | some t => return .str t
  | none => match rawOf v with
    | some t => match t with | c :: _ => return .int (Int.ofNat c) | [] => raise badShape
    | none => match pairsOf v with
      | some l => match l with | (k, x) :: _ => (if known k = false then raise badShape else if numOf k = some 0 then return x else raise keyZero) | [] => raise badShape
      | none => itemOf v (.int 0)
def FirstAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, textOf v = some t → y = (.ok (.str t), s)) ∧ (textOf v = none →
  (∀ t, rawOf v = some t → (∀ c r, t = c :: r → y = (.ok (.int (Int.ofNat c)), s)) ∧ (t = [] → y = (.error badShape, s))) ∧ (rawOf v = none →
  (∀ l, pairsOf v = some l → (∀ k x r, l = (k, x) :: r → (known k = false → y = (.error badShape, s)) ∧ (¬known k = false → (numOf k = some 0 → y = (.ok x, s)) ∧ (¬numOf k = some 0 → y = (.error keyZero, s)))) ∧ (l = [] → y = (.error badShape, s))) ∧
  (pairsOf v = none → ItemOfAt v (.int 0) w s y)))
theorem first_iff {v w s y} : FirstAt v w s y ↔ y = firstOf v w s := by
  refine (optR_iff (o := textOf v) (p := fun t => (.ok (.str t), s)) (fun _ => Iff.rfl) (optR_iff (o := rawOf v) (p := fun t => (match t with | c :: _ => return .int (Int.ofNat c) | [] => raise badShape : M V) w s) (fun t => ?_)
    (optR_iff (o := pairsOf v) (p := fun l => (match l with | (k, x) :: _ => (if known k = false then raise badShape else if numOf k = some 0 then return x else raise keyZero) | [] => raise badShape : M V) w s) (fun l => ?_) itemOf_iff))).trans (iff_of_eq (congrArg (y = ·) ?_))
  · cases t with
    | nil => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ _ e => (by cases e), fun _ => q⟩⟩
    | cons c t => exact ⟨fun q => q.1 c t rfl, fun q => ⟨fun _ _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  · cases l with
    | nil => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ _ _ e => (by cases e), fun _ => q⟩⟩
    | cons c t =>
      obtain ⟨k, x⟩ := c
      refine Iff.trans ⟨fun q => q.1 k x t rfl, fun q => ⟨fun _ _ _ e => (by cases e; exact q), fun e => by cases e⟩⟩ ?_
      dsimp only; simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)
  · unfold firstOf; cases textOf v <;> cases rawOf v <;> cases pairsOf v <;> rfl
/-- `text.encode(...)`: the codec is asked, for a text and for an object. -/
def encodeV (text : V) (args : List V) : M V := if known text = true ∧ textOf text = none then raise (attrX text "encode") else call "encode" (text :: args)
def EncodeV (text : V) (args : List V) (w : World) (s : S) (y : R V) : Prop := (known text = true ∧ textOf text = none → y = (.error (attrX text "encode"), s)) ∧ (¬(known text = true ∧ textOf text = none) → y = w.ask "encode" (text :: args) s)
theorem encodeV_iff {t a w s y} : EncodeV t a w s y ↔ y = encodeV t a w s := by unfold encodeV; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
def proxyRequest (methodname params : V) : M V := do
  let e ← priv (sp "encoding")
  let a ← priv (sp "allow_none")
  let text ← call "dumps" [params, methodname] [(cs "encoding", e), (cs "allow_none", a)]
  let body ← encodeV text [← priv (sp "encoding"), st "xmlcharrefreplace"]
  let t ← priv (sp "transport")
  let h ← priv (sp "host")
  let g ← priv (sp "handler")
  let v ← priv (sp "verbose")
  let response ← method "request" t [h, g, body] [(cs "verbose", v)]
  ifM (← cmpM .eq (← lenM response) (.int 1)) (firstOf response) (return response)
/-- The parameters are dumped with the name, and the text encoded, where a character that the encoding has not is written as a number; the transport gets host, handler and body, and verbose by its name. Of an answer with one member this is the result, else the answer as it is. -/
def ProxyRequestAt (n p : V) (w : World) (s : S) (y : R V) : Prop := Priv s "self._ServerProxy__encoding" y fun e => Priv s "self._ServerProxy__allow_none" y fun a => On (w.ask "dumps" [p, n] s [(cs "encoding", e), (cs "allow_none", a)]) y fun d s =>
  Priv s "self._ServerProxy__encoding" y fun e => Got (EncodeV d [e, st "xmlcharrefreplace"] w s) y fun b s => Priv s "self._ServerProxy__transport" y fun t => Priv s "self._ServerProxy__host" y fun h => Priv s "self._ServerProxy__handler" y fun g => Priv s "self._ServerProxy__verbose" y fun v =>
  Got (Method "request" t [h, g, b] [(cs "verbose", v)] w s) y fun r s => Got (LenAt r w s) y fun l s => Got (CmpAt .eq l (.int 1) w s) y fun q s => IsTrue q w s y (fun s => FirstAt r w s y) fun s => y = (.ok r, s)
theorem proxyRequest_iff {n p w s y} : ProxyRequestAt n p w s y ↔ y = proxyRequest n p w s := by
  unfold proxyRequest; simp only [bind_run]
  exact priv_iff fun _ => priv_iff fun _ => on_iff fun _ _ => priv_iff fun _ => got_iff (fun _ => encodeV_iff) fun _ _ => priv_iff fun _ => priv_iff fun _ => priv_iff fun _ => priv_iff fun _ => got_iff (fun _ => method_iff) fun _ _ =>
    got_iff (fun _ => len_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifM_iff (fun _ => first_iff) fun _ => Iff.rfl
def proxyRepr : M V := do
  let c ← strM (← classA "ServerProxy")
  let h ← strM (← priv (sp "host"))
  let g ← strM (← priv (sp "handler"))
  return .str (cs "<" ++ (c ++ (cs " for " ++ (h ++ (g ++ cs ">")))))
/-- The name of the class of self, which may be a subclass, the host and the handler; each is made a text before the next is read. -/
def ProxyReprAt (w : World) (s : S) (y : R V) : Prop := Get s "self.__class__.__name__" "ServerProxy" y fun c => Str c w s y fun c s => Priv s "self._ServerProxy__host" y fun h => Str h w s y fun h s => Priv s "self._ServerProxy__handler" y fun g => Str g w s y fun g s =>
  y = (.ok (.str (cs "<" ++ (c ++ (cs " for " ++ (h ++ (g ++ cs ">")))))), s)
theorem proxyRepr_iff {w s y} : ProxyReprAt w s y ↔ y = proxyRepr w s := by
  unfold proxyRepr classA; simp only [bind_run]
  exact get_iff fun _ => str_iff fun _ _ => priv_iff fun _ => str_iff fun _ _ => priv_iff fun _ => str_iff fun _ _ => Iff.rfl
/-- `_Method(self.__request, name)`: a new object with the bound method and the name -/
def proxyAttr (name : V) : M V := return madeTwo "_Method" (cls "self._ServerProxy__request") name
def ProxyAttrAt (name : V) (s : S) (y : R V) : Prop := y = (.ok (madeTwo "_Method" (cls "self._ServerProxy__request") name), s)
def noAttrX (t : T) : X := builtinX "AttributeError" [] (cs "Attribute " ++ (t ++ cs " not found"))
def proxyCall (attr : V) : M V := isScheme attr "close" (return cls "self._ServerProxy__close") (isScheme attr "transport" (priv (sp "transport")) (do raise (noAttrX (← reprM attr))))
/-- "close" gives the bound method that closes the transport, which is not called, and "transport" the transport itself; for all else the error has the repr of the argument, a tuple too. -/
def ProxyCallAt (a : V) (w : World) (s : S) (y : R V) : Prop := IsScheme a "close" w s y (fun s => y = (.ok (cls "self._ServerProxy__close"), s)) fun s => IsScheme a "transport" w s y (fun s => Priv s "self._ServerProxy__transport" y fun t => y = (.ok t, s)) fun s =>
  Repr a w s y fun t s => y = (.error (noAttrX t), s)
theorem proxyCall_iff {a w s y} : ProxyCallAt a w s y ↔ y = proxyCall a w s := isScheme_iff (fun _ => Iff.rfl) fun _ => isScheme_iff (fun s => by
  unfold Priv priv sp
  show _ ↔ y = (match s.attrs (cs "self._ServerProxy__transport") with | some v => (.ok v, s) | none => (.error badShape, s))
  cases s.attrs (cs "self._ServerProxy__transport") with
  | some v => exact ⟨fun q => q.1 v rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩) fun _ => by rw [bind_run]; exact repr_iff fun _ _ => Iff.rfl
/-- `return self` -/
def proxyEnter : M V := return me
/-- The arguments are not looked at, and the answer is None, so that no exception is held back. -/
def proxyExit (_ : List V) : M V := do let _ ← proxyClose; return .none
theorem proxyExit_iff {a w s y} : ProxyCloseAt w s y ↔ y = proxyExit a w s := by
  unfold proxyExit proxyClose; simp only [bind_run, then_then]; exact priv_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
