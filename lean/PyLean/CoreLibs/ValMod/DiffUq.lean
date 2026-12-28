import PyLean.CoreLibs.ValMod.UqProxy
import PyLean.CoreLibs.ValMod.UqReq
import PyLean.CoreLibs.ValMod.UqOpen3
import PyLean.CoreLibs.ValMod.UqPath
import PyLean.CoreLibs.ValMod.UqRedir
import PyLean.CoreLibs.ValMod.DiffIn

/-! `valmod.*` cases of urllib.request, see difftest/corelibs_values_url.py -/

namespace PyLean.CoreLibs.ValMod.Uq
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open Ins (textI optT ansI textsI)

def dicI (l : List V) : Rp.Dic := l.filterMap fun v => match v with | .tup [.str a, .str b] => some (a, b) | _ => none
def dicO (d : Rp.Dic) : V := .lst (d.map fun p => .tup [.str p.1, .str p.2])
def optO : Option T → V | some t => .str t | none => .none
/-- A table of answers of a function of a text -/
def tabI (l : List V) (t : T) : V := (l.findSome? fun v => match v with | .tup [.str a, b] => if a = t then some b else none | _ => none).getD .none
def outI (r : Except (V ⊕ Int) V) : Except V V := r.mapError fun e => match e with | .inl v => v | .inr k => .exc "LookupError" [.int k]

def uqRun (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "proxy_bypass_environment", [.lst env, .str h, p] =>
    some (.ok (.bool (bypassEnv lower (dicI env) h (match p with | .lst l => some (dicI l) | _ => none))))
  | "_proxy_bypass_winreg_override", [.str h, .str o, .lst t] =>
    some (.ok (.bool (winreg (fun _ s => match tabI t s with | .bool b => b | _ => false) h o)))
  | "proxy_bypass", [.lst env, .str h, sys] =>
    some (outI ((bypassMac lower (dicI env) (fun _ => ansI (fun v => match v with | .bool b => b | _ => false) sys) h).map .bool))
  | "getproxies", [.lst env, m] =>
    some (outI ((proxiesMac lower (dicI env) (ansI (fun v => match v with | .lst l => dicI l | _ => []) m)).map fun d => dicO (d.mergeSort fun a b => decide (a.1 ≤ b.1))))
  | "_is_local_authority", [h, .lst t, .lst names, .str x, .bool r] =>
    some (.ok (.bool (isLocal (optT h) (fun s => optT (tabI t s)) (names.map textI) x r)))
  | "_parse_proxy", [.str t] => some ((parseProxy t).map fun r => .tup [optO r.1, optO r.2.1, optO r.2.2.1, .str r.2.2.2])
  | _, _ => none

/-! Password managers: a user and a password are any two values, the user None is `none` -/

def keyI : V → Key | .tup [s, .str a, .str p] => (optT s, (a, p)) | _ => (none, ([], []))
def keyO (k : Key) : V := .tup [optO k.1, .str k.2.1, .str k.2.2]
def itemsI {K A : Type} (f : V → K) (g : V → A) : V → List (K × A)
  | .lst l => l.filterMap fun v => match v with | .tup [k, a] => some (f k, g a) | _ => none
  | _ => []
def keysI : V → List Key | .tup l => l.map keyI | _ => []
def pairI : V → Option T × V | .tup [u, p] => (optT u, p) | _ => (none, .none)
def pairO (p : Option T × V) : V := .tup [optO p.1, p.2]
def storeI (v : V) : Store (Option T × V) := itemsI optT (itemsI keysI pairI) v
def storeO (s : Store (Option T × V)) : V := .lst (s.map fun p => .tup [optO p.1, .lst (p.2.map fun q => .tup [.tup (q.1.map keyO), pairO q.2])])
def authI (v : V) : List (Key × V) := itemsI keyI id v
def whole {A : Type} (f : A → V) (r : A × Except V Unit) : V := .tup [f r.1, match r.2 with | .ok _ => .none | .error (.exc c l) => .tup [.str (cs ((c.splitOn ".").getLastD c)), .tup l] | .error v => v]
def uriI : V → List T | .str t => [t] | .lst l => l.map textI | _ => []
def noneO : Option (Option T × V) → V | some p => pairO p | none => .tup [.none, .none]

def uqRun2 (nf : T → T) (ip : T → Option Bool) (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "HTTPPasswordMgr.add_password", [s, r, u, x, y] => some (.ok (whole storeO (addPassword nf ip (storeI s) (optT r) (uriI u) (optT x, y))))
  | "HTTPPasswordMgr.find_user_password", [s, r, .str u] => some ((findUser nf ip (storeI s) (optT r) u).map noneO)
  | "HTTPPasswordMgrWithDefaultRealm.find_user_password", [s, r, .str u] => some ((findDefault nf ip (storeI s) (optT r) u).map noneO)
  | "HTTPPasswordMgrWithPriorAuth.update_authenticated", [s, u, x] =>
    some (.ok (whole (fun d => .lst (d.map fun p => .tup [keyO p.1, p.2])) (updateAuth nf ip (authI s) (uriI u) x)))
  | "HTTPPasswordMgrWithPriorAuth.is_authenticated", [s, .str u] => some ((isAuth nf ip (authI s) u).map fun r => r.getD .none)
  | _, _ => none

/-! Headers and digests: a table has the bytes that base64 or a hash got, and its answer -/

def rqI (h u : V) : Rq := ⟨match h with | .lst l => dicI l | _ => [], match u with | .lst l => dicI l | _ => []⟩
def rqO (r : Rq) : V := .tup [dicO r.headers, dicO r.unred]
def capI (t : T) : T := (UnicodeObj.unicodeCapitalize t).toOption.getD t
def utf8I (t : T) : Except V (List Nat) := if t.any UnicodeObj.isSurrogate then .error (encErr t) else .ok (utf8 t)
def asciiI (t : T) : Except V (List Nat) :=
  if t.all (· < 128) then .ok t else
    let a := (t.takeWhile (· < 128)).length
    .error (.exc "UnicodeEncodeError" [.str (cs "ascii"), .str t, .int a, .int (a + ((t.drop a).takeWhile (128 ≤ ·)).length : Nat), .str (cs "ordinal not in range(128)")])
def tableI (l : List V) (b : List Nat) : T := match tabI l b with | .str t => t | _ => cs "not asked"
def hashI (m s x : List V) : Hash := ⟨asciiI, tableI m, tableI s, tableI x⟩

def uqRun3 (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "AbstractBasicAuthHandler.retry_http_basic_auth", [.lst b, .str u, p, .str n, h, r] =>
    some ((retryBasic capI utf8I (tableI b) (u, optT p) n (rqI h r)).map fun q => .tup [rqO q.1, .bool q.2])
  | "AbstractBasicAuthHandler.http_request", [.lst b, i, .str u, .str p, h, r] =>
    some ((basicRequest capI utf8I (tableI b) (match i with | .bool b => some b | _ => none) (u, p) (rqI h r)).map rqO)
  | "AbstractDigestAuthHandler.get_algorithm_impls", [.lst m, .lst s, .lst x, .str n, .str t, .str d] =>
    some (match algorithmImpls (hashI m s x) n with | .error e => .error e | .ok (H, KD) => do return .tup [.str (← H t), .str (← KD t d)])
  | "AbstractDigestAuthHandler.get_cnonce", [.lst s, .int n, .str a, .str b, .str r] => some ((cnonce (hashI [] s []) n.toNat a b r).map .str)
  | "AbstractDigestAuthHandler.get_authorization", [.lst m, .lst s, .lst x, .lst ch, u, .str p, .str me, .str se, .int n, l, .str ct, .str r] =>
    let W := hashI m s x
    let r := getAuthorization W (fun k a => cnonce W k a ct r) ⟨dicI ch, optT u, p, me, se⟩ (n.toNat, optT l)
    some (.ok (whole (fun q => .tup [.int q.1, optO q.2.1, optO q.2.2]) ((r.1.1, r.1.2, match r.2 with | .ok t => t | _ => none), r.2.map fun _ => ())))
  | _, _ => none

/-! Openers, `do_request_`, `do_open`, proxies, redirections; `add_handler` is run for several handlers in turn -/

def txtO (t : T → V) (x : T) : T := match t x with | .str s => s | _ => cs "not asked"
def bodyI : V → Body
  | .tup [.str t] => if t = cs "file" then .file else .other
  | .tup [.str t, .int n] => if t = cs "str" then .str n.toNat else .buffer n.toNat
  | _ => .none
def placeKey : Place → T
  | .openP p => cs "open " ++ p | .response p => cs "response " ++ p | .request p => cs "request " ++ p
  | .error p (.inl n) => cs "error " ++ p ++ cs (" i" ++ toString n) | .error p (.inr k) => cs "error " ++ p ++ cs " s" ++ k
def evO : Ev → V
  | .connect h => .tup [.str (cs "connect"), .str h] | .debuglevel => .tup [.str (cs "debuglevel")]
  | .tunnel h d => .tup [.str (cs "tunnel"), .str h, dicO d]
  | .request m s h c => .tup [.str (cs "request"), .str m, .str s, dicO h, .bool c]
  | .getresponse => .tup [.str (cs "getresponse")] | .close => .tup [.str (cs "close")] | .sockClose => .tup [.str (cs "sock.close")]
def endO : End → V
  | .response u => .tup [.str (cs "response"), .str u] | .urlError k => .tup [.str (cs "URLError"), .int k]
  | .raises k => .tup [.str (cs "raises"), .int k] | .noHost => .tup [.str (cs "no host given")]

def uqRun4 (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "build_opener", [.lst sub, .lst ds, .lst hs] =>
    let sb (x y : Int) := sub.any fun v => match v with | .tup [.int a, .int b] => a == x && b == y | _ => false
    let hs : List (Hn (Int × Int)) := hs.filterMap fun v => match v with | .tup [.bool t, .int c, .int i] => some ⟨t, (c, i)⟩ | _ => none
    let ds := ds.filterMap fun v => match v with | .int n => some (n, (-1 : Int)) | _ => none
    some (.ok (.lst ((buildOpener (fun x y => sb x.1 y.1) ds hs).map fun x => match x with
      | .inl k => .tup [.int k.1, .int (-1)] | .inr h => .tup [.int h.cls.1, .int (if h.isType then -1 else h.cls.2)])))
  | "OpenerDirector.add_handler", [.lst ints, .lst hs] =>
    let int (t : T) : Option Int := match tabI ints t with | .int n => some n | _ => none
    let r := hs.foldl (fun (st : Od (Int × Int) × List V) v => match v with
      | .tup [.int i, .int ord, .lst ms] =>
        let r := addHandler int (fun x y => x.2 < y.2) st.1 (i, ord) (ms.map textI)
        (r.1, st.2 ++ [.bool r.2])
      | _ => st) (⟨[], []⟩, [])
    let ids (l : List (Int × Int)) : V := .lst (l.map fun h => .int h.1)
    some (.ok (.tup [ids r.1.handlers, .lst (((r.1.filed.map fun p => (placeKey p.1, p.2)).mergeSort fun a b => decide (a.1 ≤ b.1)).map fun p => .tup [.str p.1, ids p.2]), .lst r.2]))
  | "AbstractHTTPHandler._get_content_length", [b, .str m] => some (.ok (match contentLength upper (bodyI b) m with | some n => .int n | none => .none))
  | "AbstractHTTPHandler.do_request_", [h, b, .str s, .str f, .str m, .str auth, .lst add, hd, un] =>
    some ((doRequest capI upper (dicI add) (fun _ => auth) { rqI hd un with host := optT h, data := bodyI b, selector := s, fullUrl := f, method := m }).map rqO)
  | "AbstractHTTPHandler.do_open", [.lst title, h, .str m, .str s, .str f, t, hd, un, q, g, .bool sock] =>
    let N : Net := ⟨match q with | .tup [.bool o, .int k] => some (o, k.toNat) | _ => none, match g with | .int k => some k.toNat | _ => none, sock⟩
    let r := doOpen (txtO (tabI title)) N { rqI hd un with host := optT h, method := m, selector := s, fullUrl := f, tunnelHost := optT t }
    some (.ok (.tup [.lst (r.1.map evO), endO r.2]))
  | "ProxyHandler.proxy_open", [.lst b, .lst unq, .bool by_, .tup [.str t, .str h, tu, .str s, .str f, .lst hd], .str p] =>
    some ((proxyOpen capI (txtO (tabI unq)) utf8I (tableI b) (fun _ => by_) ⟨t, h, optT tu, s, f, dicI hd⟩ p).map fun r =>
      .tup [.str r.1.type, .str r.1.host, optO r.1.tunnel, .str r.1.selector, .str r.1.full, dicO r.1.headers, .bool r.2])
  | "HTTPRedirectHandler.redirect_request", [.int c, .str m, .lst h, .str u] =>
    some (.ok (match redirect lower c m (dicI h) u with | some r => .tup [.str r.1, .str r.2.1, dicO r.2.2] | none => .str (cs "HTTPError")))
  | _, _ => none

/-! Texts of URLs, paths, `data:` and `urlretrieve`; bytes are texts of the characters 0-255 -/

/-- `t.encode("utf-8", "surrogateescape")` -/
def encFs (t : T) : Except V (List Nat) := match UnicodeObj.utf8Encode t .surrogateescape with
  | .ok b => .ok b
  | .error _ =>
    let a := (t.takeWhile fun c => !(UnicodeObj.isSurrogate c && !(0xDC80 ≤ c && c ≤ 0xDCFF))).length
    .error (.exc "UnicodeEncodeError" [.str (cs "utf-8"), .str t, .int a, .int (a + ((t.drop a).takeWhile UnicodeObj.isSurrogate).length : Nat), .str (cs "surrogates not allowed")])
def unqFs (t : T) : T := (TextLibs.Url.unquote (.str t) (some .utf8) (some .surrogateescape)).toOption.getD (cs "refused")
def revO : Rev → V
  | .openFile n => .tup [.str (cs "open"), optO n] | .hook n b s => .tup [.str (cs "hook"), .int n, .int b, .int s] | .write b => .tup [.str (cs "write"), .str b]
  | .closeFile => .tup [.str (cs "close file")] | .closeResponse => .tup [.str (cs "close")]

def uqRun5 (nf : T → T) (ip : T → Option Bool) (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "urllib.request_host", [.str u, h] => some ((requestHostU nf ip u (optT h)).map .str)
  | "Request.full_url", [.str u] => some (.ok (let r := fullUrl u; .tup [.str r.1, optO r.2]))
  | "DataHandler.data_open", [.str u] => some ((dataOpen b64D u).map fun r => .tup [.str r.1, .str r.2])
  | "pathname2url", [.str p, .bool add] => some ((pathToUrl encFs p add).map .str)
  | "url2pathname", [.lst loc, .str u, .bool n] => some ((urlToPath nf ip (fun a => match tabI loc a with | .bool b => b | _ => false) unqFs u n).map .str)
  | "urlretrieve", [t, .str p, .str tmp, f, .bool h, c, .lst b] =>
    let r := urlretrieve (optT t) p tmp (optT f) h (match c with | .int n => some (.ok n) | .none => none | e => some (.error (.exc "ValueError" [e]))) (b.map textI)
    some (.ok (whole (fun (l : List Rev × Option T) => .tup [.lst (l.1.map revO), optO l.2]) ((r.1, r.2.toOption), r.2.map fun _ => ())))
  | _, _ => none

/-! Redirections with the functions of urllib.parse as they are modelled, and realms -/

def upI (nf : T → T) (ip : T → Option Bool) : Up where
  urlparse v := match TextLibs.Url.urlparse nf ip (.str v) (.str []) true false with
    | .ok r => match r.fields.map (·.getD []) with | [a, b, c, d, e, f] => .ok (a, b, c, d, e, f) | _ => .error .none
    | .error e => .error (excOf e)
  urlunparse x := match TextLibs.Url.urlparse nf ip (.str []) (.str []) true false with
    | .ok r => match TextLibs.Url.parseGeturl { r with fields := [some x.1, some x.2.1, some x.2.2.1, some x.2.2.2.1, some x.2.2.2.2.1, some x.2.2.2.2.2] } with | .ok (.str t) => t | _ => cs "refused"
    | .error _ => cs "refused"
  urljoin b u := match TextLibs.Url.urljoin nf ip (.str b) (.str u) true with | .ok (.str t) => .ok t | .ok _ => .error .none | .error e => .error (excOf e)
  lw := lower
def visI (l : List V) : List (T × Nat) := l.filterMap fun v => match v with | .tup [.str a, .int n] => some (a, n.toNat) | _ => none

def uqRun6 (nf : T → T) (ip : T → Option Bool) (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "HTTPRedirectHandler.http_error_302", [.str f, .str m, .lst h, d, .int c, .str msg, l, u] =>
    some ((http302 (upI nf ip) ⟨f, m, dicI h, match d with | .lst d => some (visI d) | _ => none⟩ c msg (optT l) (optT u)).map fun r => match r with
      | .nothing => .none
      | .httpError u m => .tup [.str (cs "HTTPError"), .str u, .str m]
      | .opens u m h d => .tup [.str (cs "open"), .str u, .str m, dicO h, .lst (d.map fun p => .tup [.str p.1, .int p.2])])
  | "AbstractBasicAuthHandler._parse_realm", [.lst w, .str h] =>
    let r := parseRealm (fun _ => w.map textI) h
    some (.ok (.tup [.lst (r.1.map fun p => .tup [.str p.1, optO p.2]), .int r.2.1, .bool r.2.2]))
  | _, _ => none

end PyLean.CoreLibs.ValMod.Uq
