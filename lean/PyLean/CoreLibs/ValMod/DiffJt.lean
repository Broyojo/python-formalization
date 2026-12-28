import PyLean.CoreLibs.ValMod.JarCookie
import PyLean.CoreLibs.ValMod.DiffPool
import PyLean.CoreLibs.ValMod.JarDomain
import PyLean.CoreLibs.ValMod.PolFold

/-! # Differential tests of `JarTuple.lean` and `JarCookie.lean` -/

namespace PyLean.CoreLibs.ValMod.Jt

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

def valI : V → Val | .str t => .text t | .int n => .num n | .bool true => .yes | .bool false => .num 0 | _ => .missing
def valO : Val → V | .text t => .str t | .num n => .int n | .yes => .bool true | .missing => .none
def txtI : V → T | .str t => t | _ => []
def pairI : V → T × Val | .tup [k, v] => (txtI k, valI v) | _ => ([], .missing)
def pairsI : V → List (T × Val) | .lst l => l.map pairI | _ => []
def pairsO (l : List (T × Val)) : V := .lst (l.map fun p => .tup [.str p.1, valO p.2])
def setI (v : V) : (T × Val) × List (T × Val) := match pairsI v with | p :: r => (p, r) | [] => (([], .missing), [])
/-- Tables for `lower` and `int` -/
def wtI (lo ints now : V) : Wt :=
  ⟨fun t => match pairsI lo |>.find? fun p => p.1 == t with | some (_, .text u) => u | _ => t, fun t => match pairsI ints |>.find? fun p => p.1 == t with | some (_, .num n) => some n | _ => none, match now with | .int n => n | _ => 0⟩
def ckO (c : Ck) : V := .tup [match c.version with | some n => .int n | none => .none, .str c.name, valO c.value, valO c.port, .bool c.portSpecified, .str c.domain, .bool c.domainSpecified, .bool c.domainInitialDot,
  .str c.path, .bool c.pathSpecified, valO c.secure, match c.expires with | some n => .int n | none => .none, valO c.discard, valO c.comment, valO c.commentUrl, pairsO c.rest]
def rqI : V → Rq
  | .tup [p, h, port, e, .str sp] => ⟨txtI p, txtI h, valI port, fun t => match pairsI e |>.find? fun p => p.1 == t with | some (_, .text u) => u | _ => t, fun c => sp.contains c⟩
  | _ => ⟨[], [], .missing, id, fun _ => false⟩
def clO (c : T × T × T) : V := .tup [.str c.1, .str c.2.1, .str c.2.2]

def jtRun (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "_normalized_cookie_tuples", [.lst l, lo, i, now] =>
    some ((normTuples (wtI lo i now) (l.map setI)).map fun r => .lst (r.map fun t => .tup [.str t.1, valO t.2.1, pairsO t.2.2.1, pairsO t.2.2.2]))
  | "_cookie_from_cookie_tuple", [n, v, std, rest, q, i, now, _] =>
    let r := cookieFrom (wtI (.lst []) i now) (rqI q) (txtI n, valI v, pairsI std, pairsI rest)
    some (.ok (.tup [match r.1 with | some c => ckO c | none => .none, .lst (r.2.toList.map clO)]))
  | "_cookies_from_attrs_set", [.lst l, q, lo, i, now, _] =>
    some ((cookiesFrom (wtI lo i now) (rqI q) (l.map setI)).map fun r => .tup [.lst (r.1.map ckO), .lst (r.2.map clO)])
  | "set_ok_domain", [.tup [.bool b, .bool n, .bool sp, .bool st], .int fl, .str d, .int v, .str h, .str e, .bool m, .bool ip, lo, _] =>
    some (.ok (.bool (Jd.setOkDomain ⟨b, n, fun _ _ => m, fun _ => ip, (wtI lo (.lst []) (.int 0)).lower, h, e, st, fl.toNat, sp, d, v⟩)))
  | "EmailPolicy._fold", [.str src, m, .str sep, .bool u, .str n, hd, v, .bool b] =>
    let err : V := .exc "LookupError" [.str (cs "factory")]
    let p : Pf.Pol := ⟨src, match m with | .int k => some k.toNat | _ => none, sep, u, fun n t => if n = cs "bad" then .error err else .ok (n ++ [0] ++ t)⟩
    some ((Pf.fold p n (match hd with | .bool true => .header (if txtI v = cs "bad" then .error err else .ok (txtI v)) | _ => .text (txtI v)) b).map .str)
  | _, _ => none

end PyLean.CoreLibs.ValMod.Jt
