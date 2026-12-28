import PyLean.CoreLibs.ValMod.JarMake
import PyLean.CoreLibs.ValMod.DiffJt

/-! # Differential tests of `JarLoad.lean`, `JarLoad2.lean` and `JarMake.lean` -/

namespace PyLean.CoreLibs.ValMod.Jl

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Jt (txtI valO pairsO ckO rqI clO)

def optN : Option Int → V | some n => .int n | none => .none
def optT : Option T → V | some t => .str t | none => .none
def kkO (c : Kk) : V := .tup [optN c.version, .str c.name, optT c.value, valO c.port, valO c.portSpecified, .str c.domain, .bool c.domainSpecified, valO c.domainInitialDot, valO c.path, valO c.pathSpecified,
  valO c.secure, optN c.expires, valO c.discard, valO c.comment, valO c.commentUrl, pairsO c.rest]
def evO : Ev → V | .now => .str (cs "now") | .read => .str (cs "read") | .warn => .str (cs "warn") | .set c => kkO c
def endO : End → V
  | .done => .none | .load m => .tup [.str (cs "LoadError"), .str m] | .os k => .tup [.str (cs "OSError"), .int k] | .other k => .tup [.str (cs "ValueError"), .int k] | .unbound => .tup [.str (cs "UnboundLocalError")]
def runO (r : Run) : V := .tup [.lst (r.1.map evO), endO r.2]
def rdI : V → Rd | .str t => .line t | .int k => .os k.toNat | .tup [.int k] => .other k.toNat | _ => .line []
/-- A table of the answers for texts; a number, or none -/
def tab (v : V) (t : T) : Option V := match v with | .lst l => l.findSome? (fun p => match p with | .tup [.str a, x] => if a == t then some x else none | _ => none) | _ => none
def tabN (v : V) (t : T) : Option Int := match tab v t with | some (.int n) => some n | _ => none

/-- A table of `iso2time`: a number, None, or False for an exception -/
def tabIso (v : V) (t : T) : Option (Option Int) := match tab v t with | some (.int n) => some (some n) | some .none => some none | _ => none
def evM : Jm.Ev → V | .warn => .str (cs "warn") | .clear c => clO c
def mkO (m : Jm.Mk) : V := .tup [ckO { m.c with domain := lower m.c.domain }, .bool m.rfc2109]
def txts : V → List T | .lst l => l.map txtI | _ => []

def jlRun (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "MozillaCookieJar._really_load", [.lst rs, .str name, .bool d, .bool e, .int now, num] => some (.ok (runO (mozLoad (tabN num) now name d e (rs.map rdI))))
  | "LWPCookieJar._really_load", [.lst rs, .str name, .bool d, .bool e, .int now, iso, ints] => some (.ok (runO (Lwp.load ⟨tabIso iso, tabN ints⟩ now name d e (rs.map rdI))))
  | "CookieJar.make_cookies", [h2, h1, .bool r, .bool n, as2109, .int now, .int year, ints, q, _] =>
    let x := Jm.make ⟨r, n, match as2109 with | .bool b => some b | _ => none, tabN ints, now, year, rqI q⟩ (txts h2) (txts h1)
    some (.ok (.tup [.lst (x.1.map evM), .lst (x.2.map mkO)]))
  | _, _ => none

end PyLean.CoreLibs.ValMod.Jl
