import PyLean.DiffCore
import PyLean.CoreLibs.ValMod.Request
import PyLean.CoreLibs.ValMod.DateParse
import PyLean.CoreLibs.ValMod.Policy
import PyLean.CoreLibs.ValMod.Marks
import PyLean.CoreLibs.ValMod.Small
import PyLean.CoreLibs.ValMod.Mail
import PyLean.CoreLibs.ValMod.Web2
import PyLean.CoreLibs.ValMod.HttpList
import PyLean.CoreLibs.ValMod.More
import PyLean.CoreLibs.ValMod.Robots7
import PyLean.CoreLibs.ValMod.Words3
import PyLean.CoreLibs.ValMod.CkSave
import PyLean.CoreLibs.ValMod.SetHandler
import PyLean.CoreLibs.ValMod.DiffMg
import PyLean.CoreLibs.ValMod.DiffPm
import PyLean.CoreLibs.ValMod.DiffSt
import PyLean.CoreLibs.ValMod.DiffRq
import PyLean.CoreLibs.ValMod.DiffIn
import PyLean.CoreLibs.ValMod.DiffUq
import PyLean.CoreLibs.ValMod.UqMacBypassDiff
import PyLean.CoreLibs.ValMod.DiffPool
import PyLean.CoreLibs.ValMod.DiffJt
import PyLean.CoreLibs.ValMod.DiffJl

/-! `valmod.*` difftest cases, see difftest/corelibs_values.py: a body of the model, run in the world of values that its statement uses, on real arguments. -/

namespace PyLean.CoreLibs.ValMod

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailRest
open PyLean.CoreLibs.Cli (cs)
open Sm
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.ThreadMod
open PyLean.CoreLibs.FutMod

def natsIn (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM Json.getNat?
partial def vIn (j : Json) : Except String V := match j with
  | .null => .ok .none
  | .bool b => .ok (.bool b)
  | .num _ => .int <$> j.getInt?
  | .obj _ =>
    match j.getObjVal? "s", j.getObjVal? "b", j.getObjVal? "t", j.getObjVal? "l", j.getObjVal? "d" with
    | .ok v, _, _, _, _ => .str <$> natsIn v
    | _, .ok v, _, _, _ => .byt <$> natsIn v
    | _, _, .ok v, _, _ => do .ok (.tup (← (← v.getArr?).toList.mapM vIn))
    | _, _, _, .ok v, _ => do .ok (.lst (← (← v.getArr?).toList.mapM vIn))
    | _, _, _, _, .ok v => do .ok (.dct (← (← v.getArr?).toList.mapM pair))
    | _, _, _, _, _ => match j.getObjVal? "o", j.getObjVal? "m", j.getObjVal? "f" with
      | .ok v, _, _ => do .ok (.obj (← getStr j "c") (← (← v.getArr?).toList.mapM fun p => do .ok (← (← p.getArrVal? 0).getStr?, ← vIn (← p.getArrVal? 1))))
      | _, .ok v, _ => do .ok (.mat (← natsIn (← v.getArrVal? 0)) (← (← v.getArrVal? 1).getNat?) (← (← v.getArrVal? 2).getNat?) (← (← (← v.getArrVal? 3).getArr?).toList.mapM vIn))
      | _, _, .ok v => .flt <$> v.getInt?
      | _, _, _ => .error "value"
  | _ => .error "value"
where pair (p : Json) : Except String (V × V) := do .ok (← vIn (← p.getArrVal? 0), ← vIn (← p.getArrVal? 1))
partial def vOut : V → Json
  | .none => .null
  | .bool b => toJson b
  | .int n => toJson n
  | .flt n => Json.mkObj [("f", toJson n)]
  | .str t => Json.mkObj [("s", toJson t)]
  | .byt t => Json.mkObj [("b", toJson t)]
  | .tup l => Json.mkObj [("t", Json.arr (l.map vOut).toArray)]
  | .lst l => Json.mkObj [("l", Json.arr (l.map vOut).toArray)]
  | .dct l => Json.mkObj [("d", Json.arr (l.map fun p => Json.arr #[vOut p.1, vOut p.2]).toArray)]
  | .obj c l => Json.mkObj [("c", toJson c), ("o", Json.arr (l.map fun p => Json.arr #[toJson p.1, vOut p.2]).toArray)]
  | .mat t i j g => Json.mkObj [("m", Json.arr #[toJson t, toJson i, toJson j, Json.arr (g.map vOut).toArray])]
  | .exc c l => Json.mkObj [("x", toJson c), ("a", Json.arr (l.map vOut).toArray)]
  | .name s => Json.mkObj [("name", toJson s)]
  | .clo s l => Json.mkObj [("clo", toJson s), ("a", Json.arr (l.map vOut).toArray)]
/-- `nf` maps a character to its NFKC form, `ip` has the texts that `ipaddress.ip_address` takes, with true for IPv4. -/
structure Ctx where
  nf : T → T
  ip : T → Option Bool
def ctxIn (j : Json) : Except String Ctx := do
  let nf ← match j.getObjVal? "nf" with
    | .ok v => (← v.getArr?).toList.mapM fun p => do .ok (← (← p.getArrVal? 0).getNat?, ← natsIn (← p.getArrVal? 1))
    | .error _ => .ok []
  let ip ← match j.getObjVal? "ip" with
    | .ok v => (← v.getArr?).toList.mapM fun p => do .ok (← natsIn (← p.getArrVal? 0), ← (← p.getArrVal? 1).getBool?)
    | .error _ => .ok []
  .ok ⟨fun t => t.flatMap fun c => (List.lookup c nf).getD [c], fun t => List.lookup t ip⟩
/-- An exception with its class and all its arguments -/
def outcome : Except V V → Json
  | .ok v => Json.mkObj [("ok", vOut v)]
  | .error (.exc c l) => Json.mkObj [("exc", toJson c), ("args", Json.arr (l.map vOut).toArray)]
  | .error _ => Json.mkObj [("exc", toJson "?"), ("args", .null)]
abbrev Fns := Ctx → String → List V → Option (M Unit V V)
def hostRun : Fns := fun c fn a => match fn, a with
  | "is_HDN", [t] => some (isHDN W0 t)
  | "liberal_is_HDN", [t] => some (liberalIsHDN W0 t)
  | "domain_match", [a, b] => some (domainMatch W1 (a, b))
  | "user_domain_match", [a, b] => some (userDomainMatch W1 (a, b))
  | "reach", [t] => some (reach W1 t)
  | "strip_quotes", [t] => some (stripQuotes W0 t)
  | "unmatched", [t] => some (unmatched Wm t)
  | "uppercase_escaped_char", [t] => some (uppercaseEscapedChar Wm t)
  | "escape_path", [t] => some (escapePath Wp t)
  | "request_host", [r] => some (requestHost (W2 c.nf c.ip) r)
  | "eff_request_host", [r] => some (effRequestHost (W3 c.nf c.ip) r)
  | "request_path", [r] => some (requestPath (W2 c.nf c.ip) r)
  | "request_port", [r] => some (requestPort (W2 c.nf c.ip) r)
  | "is_third_party", [r] => some (isThirdParty (W3 c.nf c.ip) r)
  | _, _ => none
/-- The first argument is what the clock says: the seconds, or the year. -/
def dateRun : Fns := fun _ fn a => match fn, a with
  | "_timegm", [t] => some (cjTimegm Wd t)
  | "time2isoz", [.int now, t] => some (time2isoz (Wn now) (some t))
  | "time2netscape", [.int now, t] => some (time2netscape (Wn now) (some t))
  | "offset_from_tz_string", [t] => some (offsetFromTz Wz t)
  | "_str2time", [.int cy, d, m, y, h, i, s, z] => some (str2time (Wp0 cy) (d, m, y, h, i, s, z))
  | "http2time", [.int cy, t] => some (http2time (Wpt cy) t)
  | "iso2time", [.int cy, t] => some (iso2time (Wpt cy) t)
  | _, _ => none
def markRun : Fns := fun _ fn a => match fn, a with
  | "_aiff", [h] => some (aiff Wb h)
  | "_au", [h] => some (au Wb h)
  | "_wav", [h] => some (wav Wb h)
  | "_jpeg", [h] => some (jpeg Wb h)
  | "_png", [h] => some (png Wb h)
  | "_gif", [h] => some (gif Wb h)
  | "_tiff", [h] => some (tiff Wb h)
  | "_rgb", [h] => some (rgb Wb h)
  | "_pbm", [h] => some (pbm Wb h)
  | "_pgm", [h] => some (pgm Wb h)
  | "_ppm", [h] => some (ppm Wb h)
  | "_rast", [h] => some (rast Wb h)
  | "_xbm", [h] => some (xbm Wb h)
  | "_bmp", [h] => some (bmp Wb h)
  | "_webp", [h] => some (webp Wb h)
  | "_exr", [h] => some (exr Wb h)
  | _, _ => none
/-- Bodies with loops or attributes that they set -/
abbrev FnsS := Ctx → String → List V → Option M1
def polRun : FnsS := fun c fn a =>
  let W := Wpol c.nf c.ip
  let W' := Wpo2 c.nf c.ip 1000
  match fn, a with
  | "is_blocked", [p, d] => some (dpIsBlocked W 1000 (p, d))
  | "is_not_allowed", [p, d] => some (dpIsNotAllowed W 1000 (p, d))
  | "set_ok_version", [p, k, r] => some (dpSetOkVersion W (p, k, r))
  | "return_ok_version", [p, k, r] => some (dpReturnOkVersion W (p, k, r))
  | "set_ok_verifiability", [p, k, r] => some (dpSetOkVerif W (p, k, r))
  | "return_ok_verifiability", [p, k, r] => some (dpReturnOkVerif W (p, k, r))
  | "set_ok_name", [p, k, r] => some (dpSetOkName W (p, k, r))
  | "set_ok_path", [p, k, r] => some (dpSetOkPath W' (p, k, r))
  | "path_return_ok", [p, k, r] => some (dpPathReturnOk W (p, k, r))
  | "set_ok_port", [p, k, r] => some (dpSetOkPort W 1000 (p, k, r))
  | "return_ok_port", [p, k, r] => some (dpReturnOkPort W 1000 (p, k, r))
  | "return_ok_domain", [p, k, r] => some (dpReturnOkDomain W (p, k, r))
  | "domain_return_ok", [p, k, r] => some (dpDomainReturnOk W' (p, k, r))
  | _, _ => none
/-- What the outsides say for this case, written by the test as an object -/
def envIn (l : List (String × V)) : Env where
  opt := match look "opt" l with | some (.int n) => n | _ => 0
  cpus := match look "cpus" l with | some (.int n) => some n | _ => none
  counter := match look "counter" l with | some (.int n) => n | _ => 0
  out := match look "out" l with | some (.str t) => .ok t | some (.tup [.str t, .int k]) => .error (t, k) | _ => .ok []
  dec := fun _ _ _ => match look "dec" l with | some (.tup [.str c, .tup m]) => .error (.exc (UnicodeObj.toLeanString c) m) | some (.str t) => .ok t | _ => .ok []
  sig := fun n => match look "sig" l with | some (.dct d) => (d.findSome? fun p => match p with | (.int k, .str t) => if k = n then some (UnicodeObj.toLeanString t) else none | _ => none) | _ => none
  rp := fun v => match look "rp" l with | some (.lst d) => (d.findSome? fun p => match p with | .tup [x, .str t] => if (vOut x).compress = (vOut v).compress then some t else none | _ => none).getD (cs "?") | _ => cs "?"
/-- The two attributes that the statement speaks of -/
def poolOut (m : M1) : M1 := do
  let _ ← m
  return .tup [← attrI "_max_workers" (.name "self"), ← attrI "_thread_name_prefix" (.name "self")]
def smallRun : FnsS := fun _ fn a => match fn, a with
  | "_translate_newlines", [.obj _ e, d, c, r] => some (translate (Wsm (envIn e)) (d, c, r))
  | "Popen._translate_newlines", [.obj _ e, d, c, r] => some (popenTranslate (Wsm2 (envIn e)) (.name "self", d, c, r))
  | "_optim_args_from_interpreter_flags", [.obj _ e] => some (optimArgs (Wsm (envIn e)) ())
  | "getstatusoutput", [.obj _ e, c] => some (getStatusOutput (Wsm (envIn e)) (c, none, none))
  | "getoutput", [.obj _ e, c] => some (getOutput (Wsm2 (envIn e)) (c, none, none))
  | "CalledProcessError.__str__", [.obj _ e, x] => some (errStr (Wsm (envIn e)) x)
  | "CompletedProcess.__repr__", [.obj _ e, x] => some (doneRepr (Wsm (envIn e)) x)
  | "Popen.__repr__", [.obj _ e, .obj c l] => some (do return .str (← popenRepr (Wsm (envIn e)) (.obj c (("__class__", .obj "type" [("__name__", .str (cs c))]) :: l))))
  | "active_count", [.dct a, .dct l] => some fun s => activeCount (Wsm {}) () (threads a l s.cells)
  | "_enumerate", [.dct a, .dct l] => some fun s => enumerateInner (Wsm {}) () (threads a l s.cells)
  | "enumerate", [.dct a, .dct l] => some fun s => enumerateAll (Wsm {}) () (threads a l s.cells)
  | "ThreadPoolExecutor.__init__", [.obj _ e, w, p] => some (poolOut (poolInit (Wsm (envIn e)) (.name "self", some w, (match p with | .none => none | p => some p), none, none, none)))
  | _, _ => none
def mailRun : FnsS := fun _ fn a => match fn, a with
  | "Address.addr_spec", [a] => some (addrSpec Wma a)
  | "Address.__str__", [a] => some (addressStr Wmb a)
  | "Address.__eq__", [a, b] => some (addressEq Wma (a, b))
  | "Group.__str__", [g] => some (groupStr Wmc 1000 g)
  | "Group.__eq__", [a, b] => some (groupEq Wmc (a, b))
  | "Header._nonctext", [c] => some (nonctext Wma (.none, c))
  | "_Accumulator.__str__", [.int k, l] => some (accStr (Wac k) 1000 l)
  | "_Accumulator.__len__", [.int k, l] => some (accLen (Wac k) 1000 l)
  | "_Accumulator.is_onlyws", [.int k, l] => some (accOnlyws (vX (also mailT txt) cmps [] (accE k 1000)) l)
  | "Charset.__eq__", [a, b] => some (charsetEq Wch (a, b))
  | _, _ => none
def webRun : FnsS := fun c fn a => match fn, a with
  | "HTTPPasswordMgr.is_suburi", [b, t] => some (NetMod.pmIsSub Web.Wis (.name "self", b, t))
  | "HTTPPasswordMgr._is_suburi_with_scheme", [b, t] => some (NetMod.pmIsSubScheme Web.Wis2 (.name "self", b, t))
  | "HTTPPasswordMgr.reduce_uri", [u, d] => some (NetMod.pmReduce (Web.Wrd c.nf c.ip) (.name "self", u, some d))
  | "HTTPPasswordMgr._reduce_uri_with_scheme", [u, d] => some (NetMod.pmReduceScheme (Web.Wrd2 c.nf c.ip) (.name "self", u, some d))
  | "Request.has_header", [r, k] => some (rqHasHeader Web.Whd (r, k))
  | "Request.get_header", [r, k, d] => some (rqGetHeader Web.Whd (r, k, some d))
  | "Request.header_items", [r] => some (rqHeaderItems Web.Whd r)
  | "RuleLine.applies_to", [r, t] => some (ruleAppliesTo Web.Wru (r, t))
  | "RuleLine.__str__", [r] => some (ruleStr Web.Whd r)
  | "RobotFileParser._find_entry", [f, u] => some (rpFindEntry (Web.Wfi 1000) 1000 (f, u))
  | "RobotFileParser.crawl_delay", [f, u] => some (rpCrawlDelay (Web.Wfd 1000) (f, u))
  | "RobotFileParser.request_rate", [f, u] => some (rpRequestRate (Web.Wfd 1000) (f, u))
  | "Cookie.__str__", [c] => some (cookieStr Web.Wck c)
  | "parse_http_list", [t] => some (rqHttpList Web.Whl 1000 t)
  | "Thread.__repr__", [t] => some (threadRepr More.Wth t)
  | "AddressHeader.addresses", [a, g] => some fun s => EmailRest.getAddresses More.Wad 1000 (.name "self") { s with attrs := [("_addresses", a), ("_groups", g)] }
  | "Request._parse", [.str u, .str full, .str rp] => some (do
      let _ ← fun s => NetMod.rqParse (More.Wpa fun _ => rp) (.name "self") { s with attrs := [("_full_url", .str u), ("full_url", .str full)] }
      return .tup [← attrI "type" (.name "self"), ← attrI "host" (.name "self"), ← attrI "selector" (.name "self")])
  | "Entry.applies_to", [e, u] => some (entryAppliesTo Web.Wen 1000 (e, u))
  | _, _ => none
/-- An object as the tuple of its attributes; a matcher as True -/
partial def flat : V → V
  | .obj _ l => .tup (l.map fun p => flat p.2)
  | .lst l => .lst (l.map flat)
  | .tup l => .tup (l.map flat)
  | .dct l => .lst (l.map fun p => .tup [p.1, flat p.2])
  | .name _ => .bool true
  | v => v
/-- `_add_entry` for all entries in turn -/
def addAll (l : List V) : Except V (Except V V × (List V × Web.Book)) :=
  l.foldlM (fun q e => match rpAddEntry Web.Wbo 1000 (.name "self", e) q.2 with | (.ok v, s) => .ok (.ok v, s) | (.error e, _) => .error e) (.ok .none, ([], ⟨[], []⟩))
def textsOf (v : V) : List V := match v with | .lst l => l | _ => []
/-- `parse`, with `_add_entry` of its entries: the entries, the groups, and the site maps -/
def readAll (lines : V) : Except V (List V × List (V × V) × List T × Bool) := match rpParse Web.Wps 10000 (.name "self", lines) {} with
  | (.error e, _) => .error e
  | (.ok _, s) => match addAll (s.added.map Web.Ent.v) with | .error e => .error e | .ok (_, _, b) => .ok (b.entries, b.groups, s.maps, s.stamped)
def liftE (r : Except V V) : M St V V := fun s => (r, s)
def robotRun : FnsS := fun c fn a => match fn, a with
  | "normalize", [t] => some (rpNormalize Web.Wnm t)
  | "normalize_uri", [t] => some (rpNormalizeUri Web.Wnu t)
  | "normalize_pattern", [t] => some (rpNormalizePattern Web.Wnu t)
  | "translate_pattern", [t] => some (rpTranslate Web.Wtr 1000 t)
  | "RuleLine.__init__", [.str t, .bool b] => some (liftE (flat <$> Web.newRule t b))
  | "merge_entries", [a, b] => some (liftE (flat <$> Web.mergeV a b))
  | "RobotFileParser._add_entry", [.lst l] => some (liftE do let r ← addAll l; return flat (.tup [.lst r.2.2.entries, .dct r.2.2.groups]))
  | "RobotFileParser.parse", [l] => some (liftE do let r ← readAll l; return flat (.tup [.lst r.1, .dct r.2.1, .lst (r.2.2.1.map .str), .bool r.2.2.2]))
  | "Entry.__str__", [e] => some (liftE (entryStr Web.Wes 1000 e ([], [])).1)
  | "RobotFileParser.__str__", [l, d] => some (do let r ← liftE (do return .lst (← readAll l).1); rpStr Web.Wfs (.obj "RobotFileParser" [("entries", r), ("default_entry", d)]))
  | "RobotFileParser.can_fetch", [l, u, t, no, al, tm] => some (do
      let g ← liftE (do return .dct (← readAll l).2.1)
      rpCanFetch (Web.Wcf c.nf c.ip 1000) (.obj "RobotFileParser" [("groups", g), ("last_checked", tm), ("disallow_all", no), ("allow_all", al)], u, t))
  | _, _ => none
/-- `repr` of the values of a cookie as the test says it: pairs of a value and its text -/
def reprIn (tab : List V) (v : V) : T := match tab.find? fun q => match q with | .tup [w, _] => (vOut w).compress == (vOut v).compress | _ => false with | some (.tup [_, .str t]) => t | _ => []
def member (l : V) (t : T) : Bool := match l with | .lst l => l.any (fun v => match v with | .str u => u == t | _ => false) | _ => false
/-- What the policy of the test says: yes to the domains and the paths in two lists, and to the cookies whose value is not the text `no` -/
def verdict (d p : V) : Ja.Verdict := ⟨member d, member p, fun c => match c with | .obj _ l => (match look "value" l with | some (.str t) => t != cs "no" | _ => true) | _ => false⟩
/-- The jar with the policy that `Verdict` stands for -/
def polJar : V → V | .obj c l => .obj c [("_cookies", (look "_cookies" l).getD .none), ("_policy", .name "policy")] | v => v
def ckRepr (tab : List V) (v : V) : Except V V := (cookieRepr (Ja.Wcr (reprIn tab)) 1000 v ⟨[], []⟩).1
def jarRun : FnsS := fun _ fn a => match fn, a with
  | "split_header_words", [v] => some (liftE (match splitHeaderWords Wo.Wsh 1000 v ⟨[], none, none⟩ with | (.ok (.name "result"), s) => .ok (match s.out with | some l => .lst l | none => .none) | (.ok _, _) => .ok (.name "?") | (.error e, _) => .error e))
  | "join_header_words", [v] => some (liftE (joinHeaderWords Wo.Wjo 1000 v ⟨[], [], none, none⟩).1)
  | "parse_ns_headers", [.int cy, v] => some (liftE (match parseNsHeaders (Wo.Wns fun t => (http2time (Wpt cy) (.str t) ()).1) 1000 v ⟨[], [], none, none⟩ with | (.ok (.name "result"), s) => .ok (match s.out with | some l => .lst l | none => .none) | (.ok _, _) => .ok (.name "?") | (.error e, _) => .error e))
  | "deepvalues", [v] => some (liftE (Ja.deepV 1000 100 v))
  | "CookieJar.__iter__", [j] => some (liftE (Ja.jarItems 1000 100 j))
  | "CookieJar.__len__", [j] => some (liftE (jarLen (Ja.Wjs 1000 100 .ok .ok) 1000 j ⟨[], []⟩).1)
  | "CookieJar.__repr__", [j, .lst tab] => some (liftE (jarRepr (Ja.Wjs 1000 100 (ckRepr tab) .ok) 1000 j ⟨[], []⟩).1)
  | "CookieJar.__str__", [j] => some (liftE (jarStr (Ja.Wjs 1000 100 .ok fun c => (cookieStr Web.Wck c ⟨[], []⟩).1) 1000 j ⟨[], []⟩).1)
  | "Cookie.__repr__", [c, .lst tab] => some (liftE (ckRepr tab c))
  | "CookieJar._cookies_for_domain", [j, d, p, t] => some (liftE (Ja.forDomain 1000 (verdict d p) (polJar j) t))
  | "CookieJar._cookies_for_request", [j, d, p] => some (liftE (Ja.forRequest 1000 (verdict d p) (polJar j)))
  | "CookieJar._cookie_attrs", [l] => some (liftE (match jarCookieAttrs Ja.Wca 1000 (Ja.selfC, l) ⟨[], []⟩ with | (.ok (.name "attrs"), s) => .ok (.lst s.out) | (.ok v, _) => .ok v | (.error e, _) => .error e))
  | "lwp_cookie_str", [c] => some (liftE (lwpCookieStr (Ja.Wlw 1000) 1000 c ⟨[], []⟩).1)
  | "LWPCookieJar.as_lwp_str", [j, d, e, .int now] => some (liftE (lwpAsStr (Ja.Was 1000 100 now) 1000 (j, some d, some e) ⟨[], []⟩).1)
  | "MozillaCookieJar.save", [j, f, d, e, .int now] => some (liftE (match mozSave (Ja.Wmz 1000 100 now) 1000 (j, some f, some d, some e) ⟨[], none, false⟩ with
      | (.ok v, s) => .ok (.tup [v, match s.file with | some (f, t) => .tup [.str f, .str t] | none => .none, .bool s.shut])
      | (.error e, _) => .error e))
  | _, _ => none
def lineRun : FnsS := fun _ fn a => match fn, a with
  | "validate_header_name", [n, .str r] => some (liftE (match EmailMod.validateName (Hl.Wnm fun _ => r) n () with | (.ok _, _) => .ok .none | (.error e, _) => .error e))
  | "Compat32.header_source_parse", [l] => some (liftE (EmailMod.sourceParse Hl.Wsr (.name "self", l) ()).1)
  | "EmailPolicy.header_source_parse", [l] => some (liftE (EmailMod.sourceParse Hl.Wsr (.name "self", l) ()).1)
  | "EmailPolicy.header_fetch_parse", [n, v] => some (liftE (EmailMod.newFetch (Hl.Wfe fun n v => .ok (.tup [n, v])) (.name "self", n, v) ()).1)
  | "_append_doc", [.str d, .str a] => some (liftE (Hl.docF d a))
  | "ContentManager._find_set_handler", [.lst reg, .lst mro] => some (liftE (Hl.setF (reg.filterMap fun p => match p with | .tup [k, h] => (match k with | .int i => some (.cls i.toNat, h) | .str t => some (.txt t, h) | _ => some (.non, h)) | _ => none)
      (mro.filterMap fun c => match c with | .tup [.int i, .str m, .str q, .str n] => some ⟨i.toNat, m, q, n⟩ | _ => none) 100))
  | "Generator._write_lines", [.str nl, .str b, t] => some (liftE (match EmailMod.writeLines Hl.Wwl 1000 (Hl.genV nl, t) ⟨[], b⟩ with | (.ok _, s) => .ok (.str s.out) | (.error e, _) => .error e))
  | _, _ => none
def runs : List Fns := [hostRun, dateRun, markRun]
def msgRun : FnsS := fun c fn a => (Mg.mgRun fn a <|> Pm.pmRun fn a <|> St.stRun fn a <|> Rq.rqRun fn a <|> Ins.inRun fn a <|> Uq.uqRun fn a <|> Uq.uqRun2 c.nf c.ip fn a <|> Uq.uqRun3 fn a <|> Uq.uqRun4 fn a <|> Uq.uqRun5 c.nf c.ip fn a <|> Uq.uqRun6 c.nf c.ip fn a <|> Pool.poolRun fn a <|> Jt.jtRun fn a <|> Jl.jlRun fn a).map fun r => liftE (r.mapError Mg.bareExc)
def runsS : List FnsS := [polRun, smallRun, mailRun, webRun, robotRun, jarRun, lineRun, msgRun]
def handler : Handler := fun fn j => if fn = "mac_bypass" then some (.ok (Uq.Mac.runMac j)) else some do
  let a ← (← (← field j "a").getArr?).toList.mapM vIn
  let c ← ctxIn j
  match runs.findSome? fun f => f c fn a with
  | some m => .ok (outcome (m ()).1)
  | none => match runsS.findSome? fun f => f c fn a with
    | some m => .ok (outcome (m ⟨[], []⟩).1)
    | none => .error s!"no {fn}"
end PyLean.CoreLibs.ValMod
