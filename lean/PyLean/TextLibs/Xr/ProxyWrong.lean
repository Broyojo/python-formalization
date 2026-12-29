import PyLean.TextLibs.Xr.RequestWrong

/-! The laws of ServerProxy for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-- The options of a ServerProxy, each given or left out -/
structure Opts where
  transport : O := none
  encoding : O := none
  verbose : O := none
  allow_none : O := none
  use_datetime : O := none
  use_builtin_types : O := none
  headers : O := none
  context : O := none
def ProxyInitLaw (p : V → Opts → M V) : Prop := ∀ u (o : Opts) t e v n d b h c, Arg o.transport .none t → Arg o.encoding .none e → Arg o.verbose (.bool false) v → Arg o.allow_none (.bool false) n → Arg o.use_datetime (.bool false) d →
  Arg o.use_builtin_types (.bool false) b → Arg o.headers (Dt.tupleV []) h → Arg o.context .none c → ∀ w s, ProxyInitAt u t e v n d b h c w s (p u o w s)
def proxyInitA (u : V) (o : Opts) : M V := proxyInit u (o.transport.getD .none) (o.encoding.getD .none) (o.verbose.getD (.bool false)) (o.allow_none.getD (.bool false)) (o.use_datetime.getD (.bool false)) (o.use_builtin_types.getD (.bool false)) (o.headers.getD (Dt.tupleV [])) (o.context.getD .none)
def ProxyAttrLaw (p : V → M V) : Prop := ∀ n w s, ProxyAttrAt n s (p n w s)
/-- self, and nothing changes. -/
def EnterLaw (p : M V) : Prop := ∀ w s, p w s = (.ok me, s)
def ExitLaw (p : List V → M V) : Prop := ∀ a w s, ProxyCloseAt w s (p a w s)
def ProxyHere : Prop := ProxyInitLaw proxyInitA ∧ L0 ProxyCloseAt proxyClose ∧ L2 ProxyRequestAt proxyRequest ∧ L0 ProxyReprAt proxyRepr ∧ ProxyAttrLaw proxyAttr ∧ L1 ProxyCallAt proxyCall ∧ EnterLaw proxyEnter ∧ ExitLaw proxyExit
theorem proxyHere : ProxyHere := ⟨fun _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4, arg_iff.1 h5, arg_iff.1 h6, arg_iff.1 h7, arg_iff.1 h8]; exact proxyInit_iff.2 rfl,
  fun _ _ => proxyClose_iff.2 rfl, fun _ _ _ _ => proxyRequest_iff.2 rfl, fun _ _ => proxyRepr_iff.2 rfl, fun _ _ _ => rfl, fun _ _ _ => proxyCall_iff.2 rfl, fun _ _ => rfl, fun _ _ _ => proxyExit_iff.2 rfl⟩

/-! ### The constructor -/
def pN : List String := ["self._ServerProxy__host", "self._ServerProxy__handler", "self._ServerProxy__transport", "self._ServerProxy__encoding", "self._ServerProxy__verbose", "self._ServerProxy__allow_none"]
def urlW (scheme : String) (handler : V) : World := tell [ok (Dt.tupleV [st scheme, st "h", st "/p", st "q", st ""]), ok handler, ok (.obj 1)]
theorem pInit_wrong {p : V → Opts → M V} (o : Opts) (scheme : String) (handler : V) (d : look pN (p (st "u") o (urlW scheme handler) (have_ [])) ≠ look pN (proxyInitA (st "u") o (urlW scheme handler) (have_ []))) : ¬ProxyInitLaw p :=
  fun L => law_wrong (fun _ _ _ => proxyInit_iff) pN _ _ d (L _ o _ _ _ _ _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- An empty handler becomes "/". -/
theorem pInit_wrong1 : ¬ProxyInitLaw (fun u o => do let r ← proxyInitA u o; if (← priv (sp "handler")) = st "/RPC2" then do let _ ← putA (sp "handler") (st "/"); return r else return r) := pInit_wrong {} "http" (st "") (by decide +kernel)
/-- A Transport gets the context too. -/
theorem pInit_wrong2 : ¬ProxyInitLaw (fun u o => relog "Transport" (fun c => { c with kw := c.kw ++ [(cs "context", .none)] }) (proxyInitA u o)) := pInit_wrong {} "http" (st "/p") (by decide +kernel)
/-- https with a Transport -/
theorem pInit_wrong3 : ¬ProxyInitLaw (fun u o => relog "SafeTransport" (fun c => { c with fn := cs "Transport" }) (proxyInitA u o)) := pInit_wrong {} "https" (st "/p") (by decide +kernel)
/-- Another scheme is taken for http. -/
theorem pInit_wrong4 : ¬ProxyInitLaw (fun u o => do
    let p ← call "urllib.parse.urlsplit" [u]
    match tupleOf p with
    | some [scheme, netloc, a, b, c] => proxyMain scheme netloc a b c (o.transport.getD .none) (o.encoding.getD .none) (o.verbose.getD (.bool false)) (o.allow_none.getD (.bool false)) (o.use_datetime.getD (.bool false)) (o.use_builtin_types.getD (.bool false)) (o.headers.getD (Dt.tupleV [])) (o.context.getD .none)
    | _ => raise badShape) := pInit_wrong {} "ftp" (st "/p") (by decide +kernel)
/-- The headers are lost. -/
theorem pInit_wrong5 : ¬ProxyInitLaw (fun u o => proxyInitA u { o with headers := none }) := pInit_wrong { headers := some (V.list [.int 1]) } "http" (st "/p") (by decide +kernel)
/-- A given transport is not used. -/
theorem pInit_wrong6 : ¬ProxyInitLaw (fun u o => proxyInitA u { o with transport := none }) := pInit_wrong { transport := some (.obj 5) } "http" (st "/p") (by decide +kernel)
/-- A left out encoding stays None. -/
theorem pInit_wrong7 : ¬ProxyInitLaw (fun u o => do let r ← proxyInitA u o; let _ ← putA (sp "encoding") (o.encoding.getD .none); return r) := pInit_wrong {} "http" (st "/p") (by decide +kernel)
theorem pInit_wrong8 : ¬ProxyInitLaw (fun u o => proxyInitA u { o with allow_none := some (o.allow_none.getD (.bool true)) }) := pInit_wrong {} "http" (st "/p") (by decide +kernel)
/-- The query is dropped from the handler. -/
theorem pInit_wrong9 : ¬ProxyInitLaw (fun u o => relog "urllib.parse.urlunsplit" (fun c => { c with args := [V.list [st "", st "", st "/p", st "", st ""]] }) (proxyInitA u o)) := pInit_wrong {} "http" (st "/p") (by decide +kernel)

/-! ### close, the context manager and the attributes -/
def pS (l : List (String × V)) : S := have_ (l ++ [("self._ServerProxy__host", st "h"), ("self._ServerProxy__handler", st "/g"), ("self._ServerProxy__transport", .obj 1), ("self._ServerProxy__encoding", st "latin-1"), ("self._ServerProxy__verbose", .int 1), ("self._ServerProxy__allow_none", .int 2),
  ("self.__class__.__name__", st "Sub")])
theorem pClose_wrong1 : ¬L0 ProxyCloseAt (return .none) := no0 proxyClose_iff pN (tell []) (pS []) (by decide +kernel)
theorem pClose_wrong2 : ¬L0 ProxyCloseAt (do method "close" (← priv (sp "transport")) []) := no0 proxyClose_iff pN (tell [ok (.int 5)]) (pS []) (by decide +kernel)
/-- The transport is forgotten. -/
theorem pClose_wrong3 : ¬L0 ProxyCloseAt (do let r ← proxyClose; let _ ← putA (sp "transport") .none; return r) := no0 proxyClose_iff pN (tell []) (pS []) (by decide +kernel)
theorem pClose_wrong4 : ¬L0 ProxyCloseAt (tryX proxyClose ["Exception"] fun _ => return .none) := no0 proxyClose_iff pN (tell [boom]) (pS []) (by decide +kernel)
theorem pExit_wrong {p : List V → M V} (a) (w) (d : look pN (p a w (pS [])) ≠ look pN (proxyClose w (pS []))) : ¬ExitLaw p := fun L => law_wrong (fun _ _ _ => proxyClose_iff) pN _ _ d (L a _ _)
/-- The exception of the block is held back. -/
theorem pExit_wrong1 : ¬ExitLaw (fun a => do let _ ← proxyExit a; return .bool true) := pExit_wrong [] (tell []) (by decide +kernel)
/-- It closes only when the block raised nothing. -/
theorem pExit_wrong2 : ¬ExitLaw (fun a => if a.head? = some .none then proxyExit a else return .none) := pExit_wrong [cls "ValueError", .obj 5, .obj 6] (tell []) (by decide +kernel)
theorem pExit_wrong3 : ¬ExitLaw (fun _ => return .none) := pExit_wrong [] (tell []) (by decide +kernel)
theorem pEnter_wrong {p : M V} (d : look pN (p (tell []) (pS [])) ≠ look pN ((.ok me, pS []) : R V)) : ¬EnterLaw p := fun L => off pN (L _ _) d
theorem pEnter_wrong1 : ¬EnterLaw (return .none) := pEnter_wrong (by decide +kernel)
theorem pEnter_wrong2 : ¬EnterLaw (priv (sp "transport")) := pEnter_wrong (by decide +kernel)
theorem pEnter_wrong3 : ¬EnterLaw (do let _ ← call "self.close"; return me) := pEnter_wrong (by decide +kernel)
theorem pGetattr_wrong {p : V → M V} (n) (d : look pN (p n (tell []) (pS [])) ≠ look pN ((.ok (madeTwo "_Method" (cls "self._ServerProxy__request") n), pS []) : R V)) : ¬ProxyAttrLaw p := fun L => off pN (L _ _ _) d
/-- The method is called at once. -/
theorem pGetattr_wrong1 : ¬ProxyAttrLaw (fun n => proxyRequest n (Dt.tupleV [])) := pGetattr_wrong (st "a") (by decide +kernel)
/-- Names with two underscores are an AttributeError. -/
theorem pGetattr_wrong2 : ¬ProxyAttrLaw (fun n => match n with | .str (95 :: 95 :: _) => raise (attrX me "x") | _ => proxyAttr n) := pGetattr_wrong (st "__len__") (by decide +kernel)
theorem pGetattr_wrong3 : ¬ProxyAttrLaw (fun n => return madeTwo "_MultiCallMethod" (cls "self._ServerProxy__request") n) := pGetattr_wrong (st "a") (by decide +kernel)

/-! ### __repr__ and __call__ -/
theorem pRepr_wrong1 : ¬L0 ProxyReprAt (do return .str (cs "<ServerProxy for " ++ ((← strM (← priv (sp "host"))) ++ ((← strM (← priv (sp "handler"))) ++ cs ">")))) := no0 proxyRepr_iff pN (tell []) (pS []) (by decide +kernel)
theorem pRepr_wrong2 : ¬L0 ProxyReprAt (do return .str ((← strM (← classA "ServerProxy")) ++ (cs " for " ++ (← strM (← priv (sp "host")))))) := no0 proxyRepr_iff pN (tell []) (pS []) (by decide +kernel)
/-- The host is written by repr. -/
theorem pRepr_wrong3 : ¬L0 ProxyReprAt (do return .str (cs "<" ++ ((← strM (← classA "ServerProxy")) ++ (cs " for " ++ ((← reprM (← priv (sp "host"))) ++ ((← strM (← priv (sp "handler"))) ++ cs ">")))))) := no0 proxyRepr_iff pN (tell []) (pS []) (by decide +kernel)
/-- "close" closes at once. -/
theorem pCall_wrong1 : ¬L1 ProxyCallAt (fun a => isScheme a "close" proxyClose (proxyCall a)) := no1 proxyCall_iff (st "close") pN (tell []) (pS []) (by decide +kernel)
/-- The text of the argument without quotes -/
theorem pCall_wrong2 : ¬L1 ProxyCallAt (fun a => isScheme a "close" (proxyCall a) (isScheme a "transport" (proxyCall a) (do raise (noAttrX (← strM a))))) := no1 proxyCall_iff (st "x") pN (tell []) (pS []) (by decide +kernel)
/-- Another name is a method of the server. -/
theorem pCall_wrong3 : ¬L1 ProxyCallAt (fun a => isScheme a "close" (proxyCall a) (isScheme a "transport" (proxyCall a) (proxyAttr a))) := no1 proxyCall_iff (st "x") pN (tell []) (pS []) (by decide +kernel)
/-- `"..." % attr` takes a tuple apart. -/
theorem pCall_wrong4 : ¬L1 ProxyCallAt (fun a => isScheme a "close" (proxyCall a) (isScheme a "transport" (proxyCall a) (do raise (noAttrX (← Dt.pctR a))))) := no1 proxyCall_iff (Dt.tupleV [.int 1]) pN (tell [ok (st "(1,)")]) (pS []) (by decide +kernel)
theorem pCall_wrong5 : ¬L1 ProxyCallAt (fun a => isScheme a "transport" (return .none) (proxyCall a)) := no1 proxyCall_iff (st "transport") pN (tell []) (pS []) (by decide +kernel)

/-! ### __request -/
def rpcW (answer : V) : World := tell [ok (st "xml"), ok (bytesV (cs "xml")), ok answer]
theorem pRequest_wrong {p : V → V → M V} (answer : V) (d : look pN (p (st "m") (Dt.tupleV [.int 1]) (rpcW answer) (pS [])) ≠ look pN (proxyRequest (st "m") (Dt.tupleV [.int 1]) (rpcW answer) (pS []))) : ¬L2 ProxyRequestAt p := no2 proxyRequest_iff _ _ pN _ _ d
/-- verbose is lost. -/
theorem pRequest_wrong1 : ¬L2 ProxyRequestAt (fun n p => relog "request" (fun c => { c with kw := [] }) (proxyRequest n p)) := pRequest_wrong .nil (by decide +kernel)
theorem pRequest_wrong2 : ¬L2 ProxyRequestAt (fun n p => relog "dumps" (fun c => { c with kw := c.kw.take 1 }) (proxyRequest n p)) := pRequest_wrong .nil (by decide +kernel)
/-- A character that the encoding has not is an error. -/
theorem pRequest_wrong3 : ¬L2 ProxyRequestAt (fun n p => relog "encode" (fun c => { c with args := c.args.take 2 ++ [st "strict"] }) (proxyRequest n p)) := pRequest_wrong .nil (by decide +kernel)
theorem pRequest_wrong4 : ¬L2 ProxyRequestAt (fun n p => relog "encode" (fun c => { c with args := c.args.take 1 ++ [st "utf-8", st "xmlcharrefreplace"] }) (proxyRequest n p)) := pRequest_wrong .nil (by decide +kernel)
/-- The first of more answers too -/
theorem pRequest_wrong5 : ¬L2 ProxyRequestAt (fun n p => do itemOf (← proxyRequest n p) (.int 0)) := pRequest_wrong (Dt.tupleV [.int 1, .int 2]) (by decide +kernel)
/-- One answer stays in its tuple. -/
theorem pRequest_wrong6 : ¬L2 ProxyRequestAt (fun n p => do let r ← proxyRequest n p; return Dt.tupleV [r]) := pRequest_wrong (Dt.tupleV [.int 1]) (by decide +kernel)
theorem pRequest_wrong7 : ¬L2 ProxyRequestAt (fun n p => proxyRequest p n) := pRequest_wrong .nil (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
