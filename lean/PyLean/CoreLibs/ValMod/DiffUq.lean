import PyLean.CoreLibs.ValMod.UqProxy
import PyLean.CoreLibs.ValMod.UqReq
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

end PyLean.CoreLibs.ValMod.Uq
