import PyLean.TextLibs.Xr.Proxy
import PyLean.TextLibs.Xr.MultiWrong

/-! The laws of Transport and SafeTransport for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

def TransportInitLaw (p : O → O → O → M V) : Prop := ∀ d b h d' b' h', Arg d (.bool false) d' → Arg b (.bool false) b' → Arg h (Dt.tupleV []) h' → ∀ w s, TransportInitAt d' b' h' w s (p d b h w s)
def transportInitA (d b h : O) : M V := transportInit (d.getD (.bool false)) (b.getD (.bool false)) (h.getD (Dt.tupleV []))
def SafeInitLaw (p : O → O → O → O → M V) : Prop := ∀ d b h c d' b' h' c', Arg d (.bool false) d' → Arg b (.bool false) b' → Arg h (Dt.tupleV []) h' → Arg c .none c' → ∀ w s, SafeInitAt d' b' h' c' w s (p d b h c w s)
def safeInitA (d b h c : O) : M V := safeInit (d.getD (.bool false)) (b.getD (.bool false)) (h.getD (Dt.tupleV [])) (c.getD .none)
def SendRequestLaw (p : V → V → V → V → M V) : Prop := ∀ h g b d w s, SendRequestAt h g b d w s (p h g b d w s)
/-- verbose is False when it is left out. -/
def RequestLaw (p : V → V → V → O → M V) : Prop := ∀ h g b v v', Arg v (.bool false) v' → ∀ w s, RequestAt h g b v' w s (p h g b v w s)
def requestA (h g b : V) (v : O) : M V := request h g b (v.getD (.bool false))
def SingleRequestLaw (p : V → V → V → O → M V) : Prop := ∀ h g b v v', Arg v (.bool false) v' → ∀ w s, SingleRequestAt h g b v' w s (p h g b v w s)
def singleRequestA (h g b : V) (v : O) : M V := singleRequest h g b (v.getD (.bool false))
/-- The law holds for each number of turns, and when some are enough, more give the same. -/
def SendHeadersLaw (p : Nat → V → V → M V) : Prop := (∀ n c h w s, SendHeadersAt n c h w s (p n c h w s)) ∧ ∀ c h, Settled fun n => p n c h
def ParseResponseLaw (p : Nat → V → M V) : Prop := (∀ n v w s, ParseResponseAt n v w s (p n v w s)) ∧ ∀ v, Settled fun n => p n v
def TransportHere : Prop := TransportInitLaw transportInitA ∧ RequestLaw requestA ∧ SingleRequestLaw singleRequestA ∧ L0 GetparserTAt getparserT ∧ L1 GetHostInfoAt getHostInfo ∧ L1 MakeConnectionAt makeConnection ∧ L0 CloseTAt closeT ∧
  SendRequestLaw sendRequest ∧ SendHeadersLaw sendHeaders ∧ L2 SendContentAt sendContent ∧ ParseResponseLaw parseResponse
def SafeHere : Prop := SafeInitLaw safeInitA ∧ L1 SafeConnectionAt safeConnection
theorem transportHere : TransportHere := ⟨fun _ _ _ _ _ _ h1 h2 h3 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact transportInit_iff.2 rfl, fun _ _ _ _ _ h _ _ => by rw [arg_iff.1 h]; exact request_iff.2 rfl,
  fun _ _ _ _ _ h _ _ => by rw [arg_iff.1 h]; exact singleRequest_iff.2 rfl, fun _ _ => getparserT_iff.2 rfl, fun _ _ _ => getHostInfo_iff.2 rfl, fun _ _ _ => makeConnection_iff.2 rfl, fun _ _ => closeT_iff.2 rfl,
  fun _ _ _ _ _ _ => sendRequest_iff.2 rfl, ⟨fun _ _ _ _ _ => sendHeaders_iff.2 rfl, sendHeaders_settled⟩, fun _ _ _ _ => sendContent_iff.2 rfl, ⟨fun _ _ _ _ => parseResponse_iff.2 rfl, parseResponse_settled⟩⟩
theorem safeHere : SafeHere := ⟨fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4]; exact safeInit_iff.2 rfl, fun _ _ _ => safeConnection_iff.2 rfl⟩

/-! ### Transport.__init__ -/
def initN : List String := ["self._use_datetime", "self._use_builtin_types", "self._connection", "self._headers", "self._extra_headers", "self.context"]
theorem tInit_wrong {p : O → O → O → M V} (d b h : O) (e : look initN (p d b h (tell []) (have_ [])) ≠ look initN (transportInitA d b h (tell []) (have_ []))) : ¬TransportInitLaw p :=
  fun L => law_wrong (fun _ _ _ => transportInit_iff) initN _ _ e (L d b h _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- The default of use_builtin_types is True. -/
theorem tInit_wrong1 : ¬TransportInitLaw (fun d b h => transportInitA d (some (b.getD (.bool true))) h) := tInit_wrong none none none (by decide +kernel)
/-- The headers stay what was given. -/
theorem tInit_wrong2 : ¬TransportInitLaw (fun d b h => do let _ ← transportInitA d b h; putA "self._headers" (h.getD (Dt.tupleV []))) := tInit_wrong none none none (by decide +kernel)
/-- The headers are copied before anything is set. -/
theorem tInit_wrong3 : ¬TransportInitLaw (fun d b h => do let l ← listM (h.getD (Dt.tupleV [])); transportInitA d b (some l)) := tInit_wrong none none (some (.int 5)) (by decide +kernel)
theorem tInit_wrong4 : ¬TransportInitLaw (fun d b h => do let _ ← transportInitA d b h; putA "self._connection" .none) := tInit_wrong none none none (by decide +kernel)
theorem tInit_wrong5 : ¬TransportInitLaw (fun d b _ => transportInitA d b none) := tInit_wrong none none (some (V.list [.int 1])) (by decide +kernel)
theorem safeInit_wrong {p : O → O → O → O → M V} (d b h c : O) (e : look initN (p d b h c (tell []) (have_ [])) ≠ look initN (safeInitA d b h c (tell []) (have_ []))) : ¬SafeInitLaw p :=
  fun L => law_wrong (fun _ _ _ => safeInit_iff) initN _ _ e (L d b h c _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
theorem safeInit_wrong1 : ¬SafeInitLaw (fun d b h _ => safeInitA d b h none) := safeInit_wrong none none none (some (.obj 1)) (by decide +kernel)
theorem safeInit_wrong2 : ¬SafeInitLaw (fun d b h c => safeInitA d b h (some (c.getD (.bool true)))) := safeInit_wrong none none none none (by decide +kernel)
theorem safeInit_wrong3 : ¬SafeInitLaw (fun d b _ c => safeInitA d b none c) := safeInit_wrong none none (some (V.list [.int 1])) none (by decide +kernel)
/-- The init of Transport is not called. -/
theorem safeInit_wrong4 : ¬SafeInitLaw (fun _ _ _ c => putA "self.context" (c.getD .none)) := safeInit_wrong none none none none (by decide +kernel)

/-! ### getparser and close -/
def tS (l : List (String × V)) : S := have_ (l ++ [("self.__class__.__name__", st "Sub"), ("self._use_datetime", .int 1), ("self._use_builtin_types", .int 2)])
theorem getparserT_wrong1 : ¬L0 GetparserTAt (do call "getparser" [] [(cs "use_datetime", ← tr "self._use_builtin_types"), (cs "use_builtin_types", ← tr "self._use_datetime")]) := no0 getparserT_iff [] (tell []) (tS []) (by decide +kernel)
theorem getparserT_wrong2 : ¬L0 GetparserTAt (do call "getparser" [] [(cs "use_datetime", ← tr "self._use_datetime")]) := no0 getparserT_iff [] (tell []) (tS []) (by decide +kernel)
theorem getparserT_wrong3 : ¬L0 GetparserTAt (do call "getparser" []) := no0 getparserT_iff [] (tell []) (tS []) (by decide +kernel)
/-- The error names the class Transport for a subclass too. -/
theorem getparserT_wrong4 : ¬L0 GetparserTAt (unseen "self.__class__" getparserT) := no0 getparserT_iff [] (tell []) (have_ [("self.__class__.__name__", st "Sub")]) (by decide +kernel)
def cN : List String := ["self._connection", "self._extra_headers"]
def connS (c : V) : S := tS [("self._connection", Dt.tupleV [st "h", c])]
def boom : A := .error (valueX "x")
/-- The connection is kept. -/
theorem closeT_wrong1 : ¬L0 CloseTAt (do let (_, c) ← unpack2 (← tr "self._connection"); ifV c (do let _ ← method "close" c []; return .none) (return .none)) := no0 closeT_iff cN (tell [.ok (.bool true)]) (connS (.obj 1)) (by decide +kernel)
/-- It is forgotten only behind its close. -/
theorem closeT_wrong2 : ¬L0 CloseTAt (do let (_, c) ← unpack2 (← tr "self._connection"); ifV c (do let _ ← method "close" c []; let _ ← putA "self._connection" noConn; return .none) (return .none)) := no0 closeT_iff cN (tell [.ok (.bool true), boom]) (connS (.obj 1)) (by decide +kernel)
/-- None is closed too. -/
theorem closeT_wrong3 : ¬L0 CloseTAt (do let (_, c) ← unpack2 (← tr "self._connection"); let _ ← putA "self._connection" noConn; let _ ← method "close" c []; return .none) := no0 closeT_iff cN (tell []) (connS .none) (by decide +kernel)
theorem closeT_wrong4 : ¬L0 CloseTAt (tryX closeT ["ValueError"] fun _ => return .none) := no0 closeT_iff cN (tell [.ok (.bool true), boom]) (connS (.obj 1)) (by decide +kernel)

/-! ### get_host_info -/
def hW (auth : V) : World := tell [.ok (Dt.tupleV [auth, st "h"]), .ok (bytesV (cs "u")), .ok (bytesV (cs "a\nb\n"))]
def onHeader (f : V → V) (m : M V) : M V := do let r ← m; match tupleOf r with | some [a, h, x] => return Dt.tupleV [a, f h, x] | _ => return r
/-- Only the last newline is taken away. -/
theorem hostInfo_wrong1 : ¬L1 GetHostInfoAt (fun h => onHeader (fun l => if l = .nil then l else V.list [Dt.tupleV [st "Authorization", st "Basic a\nb"]]) (getHostInfo h)) := no1 getHostInfo_iff (st "u@h") [] (hW (st "u")) (have_ []) (by decide +kernel)
/-- A tuple is taken for a name. -/
theorem hostInfo_wrong2 : ¬L1 GetHostInfoAt (fun h => hostInfo h (.dict .nil)) := no1 getHostInfo_iff (Dt.tupleV [st "u@h", .dict .nil]) [] (hW (st "u")) (have_ []) (by decide +kernel)
/-- The x509 values are lost. -/
theorem hostInfo_wrong3 : ¬L1 GetHostInfoAt (fun h => do let r ← getHostInfo h; match tupleOf r with | some [a, h, _] => return Dt.tupleV [a, h, .dict .nil] | _ => return r) := no1 getHostInfo_iff (Dt.tupleV [st "u@h", dictV [(st "k", .int 1)]]) [] (hW (st "u")) (have_ []) (by decide +kernel)
/-- An empty text before the '@' gives a header. -/
theorem hostInfo_wrong4 : ¬L1 GetHostInfoAt (fun h => do let (a, h) ← unpack2 (← call "urllib.parse._splituser" [h]); if a = .none then return Dt.tupleV [h, .nil, .dict .nil] else hostInfo h (.dict .nil)) := no1 getHostInfo_iff (st "@h") [] (hW (st "")) (have_ []) (by decide +kernel)
/-- Without a user the headers are None. -/
theorem hostInfo_wrong5 : ¬L1 GetHostInfoAt (fun h => onHeader (fun l => if l = .nil then .none else l) (getHostInfo h)) := no1 getHostInfo_iff (st "h") [] (hW .none) (have_ []) (by decide +kernel)
/-- The host keeps the user. -/
theorem hostInfo_wrong6 : ¬L1 GetHostInfoAt (fun h => do let r ← getHostInfo h; match tupleOf r with | some [_, l, x] => return Dt.tupleV [h, l, x] | _ => return r) := no1 getHostInfo_iff (st "u@h") [] (hW (st "u")) (have_ []) (by decide +kernel)

/-! ### make_connection -/
def oldS : S := tS [("self._connection", Dt.tupleV [st "h", .int 7]), ("self.context", .obj 3)]
def newW (x509 : V) : World := tell [.ok (Dt.tupleV [st "c", V.list [.int 1], x509]), .ok (.obj 9)]
def fresh (host : V) : M V := do
  let (chost, extra, _) ← unpack3 (← call "self.get_host_info" [host])
  let _ ← putA "self._extra_headers" extra
  keepConn host (← call "http.client.HTTPConnection" [chost])
/-- No connection is used again. -/
theorem makeConnection_wrong1 : ¬L1 MakeConnectionAt fresh := no1 makeConnection_iff (st "h") cN (newW .none) oldS (by decide +kernel)
/-- Any connection is used again. -/
theorem makeConnection_wrong2 : ¬L1 MakeConnectionAt (fun h => do ifV (← tr "self._connection") (do itemOf (← tr "self._connection") (.int 1)) (fresh h)) := no1 makeConnection_iff (st "g") cN (newW .none) oldS (by decide +kernel)
/-- It is kept with the host without the user, so that it is not found again. -/
theorem makeConnection_wrong3 : ¬L1 MakeConnectionAt (fun h => reuse h do
    let (chost, extra, _) ← unpack3 (← call "self.get_host_info" [h])
    let _ ← putA "self._extra_headers" extra
    keepConn chost (← call "http.client.HTTPConnection" [chost])) := no1 makeConnection_iff (st "g") cN (newW .none) oldS (by decide +kernel)
theorem makeConnection_wrong4 : ¬L1 MakeConnectionAt (fun h => reuse h do
    let (chost, _, _) ← unpack3 (← call "self.get_host_info" [h])
    keepConn h (← call "http.client.HTTPConnection" [chost])) := no1 makeConnection_iff (st "g") cN (newW .none) oldS (by decide +kernel)
/-- The new connection is not kept. -/
theorem makeConnection_wrong5 : ¬L1 MakeConnectionAt (fun h => reuse h do let (chost, extra, _) ← unpack3 (← call "self.get_host_info" [h]); let _ ← putA "self._extra_headers" extra; call "http.client.HTTPConnection" [chost]) :=
  no1 makeConnection_iff (st "g") cN (newW .none) oldS (by decide +kernel)
def safeW (x509 : V) : World := tell [.ok (.bool true), .ok (Dt.tupleV [st "c", V.list [.int 1], x509]), .ok (.obj 9)]
def safeWith (k : V → V → V → M V) (host : V) : M V := reuse host do
  ifM (← call "hasattr" [cls "http.client", st "HTTPSConnection"]) (do
    let (chost, extra, x509) ← unpack3 (← call "self.get_host_info" [host])
    let _ ← putA "self._extra_headers" extra
    keepConn host (← k chost (← ownA "self.context" "SafeTransport") x509)) (raise noHttps)
theorem safe_wrong {p : V → M V} (x) (d : look cN (p (st "g") (safeW x) oldS) ≠ look cN (safeConnection (st "g") (safeW x) oldS)) : ¬L1 SafeConnectionAt p := no1 safeConnection_iff (st "g") cN _ _ d
theorem safeConnection_wrong1 : ¬L1 SafeConnectionAt makeConnection := safe_wrong .none (by decide +kernel)
theorem safeConnection_wrong2 : ¬L1 SafeConnectionAt (safeWith fun h _ x => ifV x (starred x (httpsWith h .none)) (httpsWith h .none [])) := safe_wrong .none (by decide +kernel)
theorem safeConnection_wrong3 : ¬L1 SafeConnectionAt (safeWith fun h c _ => httpsWith h c []) := safe_wrong (dictV [(st "key_file", st "k")]) (by decide +kernel)
/-- None as the x509 values is an error. -/
theorem safeConnection_wrong4 : ¬L1 SafeConnectionAt (safeWith fun h c x => starred x (httpsWith h c)) := safe_wrong .none (by decide +kernel)
/-- A context in the x509 values takes the place of the other one. -/
theorem safeConnection_wrong5 : ¬L1 SafeConnectionAt (safeWith fun h c x => starred x fun l => match l.lookup (st "context") with | some c => httpsWith h c (l.filter fun p => p.1 ≠ st "context") | none => httpsWith h c l) := safe_wrong (dictV [(st "context", .int 1)]) (by decide +kernel)
/-- Without https the plain connection is made. -/
theorem safeConnection_wrong6 : ¬L1 SafeConnectionAt (fun h => tryX (safeConnection h) ["NotImplementedError"] fun _ => makeConnection h) := no1 safeConnection_iff (st "g") cN (tell [.ok (.bool false)]) oldS (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
