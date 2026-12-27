import PyLean.DiffCore
import PyLean.CoreLibs.HttpMod.Conn

/-! Difftest of Lib/http/client.py, difftest/corelibs_http_client_diff.py. A str is a list of code points; the sockets, files and bodies are objects in memory. -/

namespace PyLean.CoreLibs.HttpMod.Tape

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.CoreLibs.HttpMod

/-- An object: what it is, and its number. -/
structure U where
  kind : String
  id : Nat
  deriving DecidableEq, Repr, Inhabited
/-- A body of the harness: its items, its bytes if it is a buffer, its texts, its truth. -/
structure Obj where
  kind : String
  items : List (V U)
  raw : Bytes
  repr : PStr
  type : PStr
  truth : Bool
  deriving Inhabited
structure Ext where
  log : List String := []
  count : Nat := 0
  fails : List (Nat × String) := []
  /-- What the next reads give at most; -1 for one byte more than asked for. -/
  caps : List Int := []
  /-- What is left in each file, what the next sockets will have, the header blocks, the bodies, the iterators. -/
  files : List Bytes := []
  inputs : List Bytes := []
  heads : List (List (PStr × PStr)) := []
  objs : List Obj := []
  its : List (Bool × List (V U)) := []
  socks : Nat := 0
  idna : List (PStr × Except String Bytes) := []
  urls : List (PStr × Option PStr) := []
abbrev O (α : Type) := Op Ext U α

def show_ (s : List Nat) : String := toString s
def showV : V U → String
  | .none => "None" | .bytes b => "b" ++ show_ b | .str s => "s" ++ show_ s | .int n => toString n | .other u => s!"{u.kind}{u.id}"
def excOf (c : String) : Exc U := match c with
  | "IncompleteRead" => .incomplete [122] (some 3) | "BadStatusLine" => .badStatus (cs "boom") | "NoProto" => .py "OSError" (cs "noproto") | "Own" => .user ⟨"IncompleteRead", 0⟩
  | c => .py c (cs "boom")
def op {α : Type} (name : String) (r : Ext → Except (Exc U) α × Ext) : O α := fun e =>
  let e := { e with log := name :: e.log, count := e.count + 1 }
  match e.fails.lookup e.count with
  | some c => (.error (excOf c), e)
  | none => r e
def ok {α : Type} (a : α) : Ext → Except (Exc U) α × Ext := fun e => (.ok a, e)
def bad {α : Type} (c t : String) : O α := fun e => (.error (.py c (cs t)), e)
/-- Take from the file `i`: of what is there, `part` gives what the call asks for. -/
def take (i : Nat) (extra : Bool) (part : Bytes → Nat) : Ext → Except (Exc U) Bytes × Ext := fun e =>
  let l := e.files.getD i []
  let n := part l
  let (c, rest) := match e.caps with | [] => ((n : Int), []) | c :: r => (c, r)
  let n := if c = -1 then (if extra then n + 1 else n) else if c < -1 then n else min n c.toNat
  (.ok (l.take n), { e with files := e.files.set i (l.drop n), caps := rest })
def asked (n : Int) (l : Bytes) : Nat := if n < 0 then l.length else min n.toNat l.length
def lineLen (n : Int) (l : Bytes) : Nat := asked n (l.take ((l.takeWhile (· ≠ 10)).length + 1))
/-- The parser of the harness: `name: value` in each line. -/
def parseHead (t : PStr) : List (PStr × PStr) := (t.splitOn 10).filterMap fun l =>
  let l := if l.getLast? = some 13 then l.dropLast else l
  if 58 ∈ l then some (l.takeWhile (· ≠ 58), ((l.dropWhile (· ≠ 58)).drop 1).dropWhile fun c => c = 32 || c = 9) else none
def objOf (e : Ext) (u : U) : Obj := e.objs.getD u.id default

def world (e0 : Ext) (maxLine maxHeaders maxInterim minBuf : Nat) : World Ext U where
  maxLine := maxLine
  maxHeaders := maxHeaders
  maxInterim := maxInterim
  minBuf := minBuf
  fuel := 100000
  isA u c := u.kind = c
  noProto e := match e with | .py "OSError" m => m = cs "noproto" | _ => false
  print t := op s!"print {show_ t}" (ok ())
  auditConnect h p := op s!"audit connect {show_ h} {p}" (ok ())
  auditSend v := op s!"audit send {showV v}" (ok ())
  readline u n := op s!"readline {u.id} {n}" (take u.id false (lineLen n))
  read u n := op s!"read {u.id} {match n with | some n => toString n | none => "None"}" (take u.id true (asked (n.getD (-1))))
  read1 u n := op s!"read1 {u.id} {n}" (take u.id true (asked n))
  peek u n := op s!"peek {u.id} {n}" fun e =>
    let (r, e') := take u.id false List.length e
    (r, { e' with files := e.files })
  readinto u n := op s!"readinto {u.id} {n}" fun e => match take u.id true (asked n) e with
    | (.ok b, e) => (.ok (b, b.length), e)
    | (.error x, e) => (.error x, e)
  flush u := op s!"flush {u.id}" (ok ())
  close u := op s!"close {u.kind}{u.id}" (ok ())
  fileno u := op s!"fileno {u.id}" (ok (u.id + 3))
  parse t := op s!"parse {show_ t}" fun e => (.ok ⟨"h", e.heads.length⟩, { e with heads := e.heads ++ [parseHead t] })
  hget h k := op s!"get {h.id} {show_ k}" fun e => (.ok (((e.heads.getD h.id []).find? fun q => lower q.1 = lower k).map (·.2)), e)
  hall h k := op s!"get_all {h.id} {show_ k}" fun e =>
    let l := ((e.heads.getD h.id []).filter fun q => lower q.1 = lower k).map (·.2)
    (.ok (if l = [] then none else some l), e)
  hitems h := op s!"items {h.id}" fun e => (.ok (e.heads.getD h.id []), e)
  create h p t s := op s!"create {show_ h} {p} {showV t} {showV s}" fun e => (.ok ⟨"sock", e.socks⟩, { e with socks := e.socks + 1 })
  nodelay u := op s!"nodelay {u.id}" (ok ())
  makefile u := op s!"makefile {u.kind}{u.id}" fun e => (.ok ⟨"f", e.files.length⟩, { e with files := e.files ++ [e.inputs.headD []], inputs := e.inputs.drop 1 })
  sendall u v := op s!"sendall {u.kind}{u.id} {showV v}" fun e => match v with
    | .bytes _ => (.ok (), e)
    | .other o => if o.kind = "buf" then (.ok (), e) else (.error (.py "TypeError" (cs "a bytes-like object is required")), e)
    | _ => (.error (.py "TypeError" (cs "a bytes-like object is required")), e)
  context := op "context" (ok ⟨"ctx", 0⟩)
  alpn u := op s!"alpn {u.id}" (ok ())
  hasPha u := fun e => (.ok (u.id % 2 = 0), e)
  setPha u := op s!"pha {u.id}" (ok ())
  wrap x u n := op s!"wrap {x.id} {u.kind}{u.id} {show_ n}" (ok ⟨"tls", u.id⟩)
  idna s := fun e => match (e.idna.lookup s).getD (.error "missing") with
    | .ok b => (.ok b, e)
    | .error c => (.error (.py c (cs "~")), e)
  netloc s := fun e => match (e.urls.lookup s).getD none with
    | some b => (.ok b, e)
    | none => (.error (.py "ValueError" (cs "~")), e)
  utf8 b := if b.all (· < 128) then fun e => (.ok b, e) else bad "UnicodeDecodeError" "~"
  hasRead u := u.kind = "file" || u.kind = "text"
  isText u := u.kind = "text"
  nbytes u := if u.kind = "buf" then some (objOf e0 u).raw.length else none
  iterable u := u.kind = "iter" || u.kind = "tuple" || u.kind = "buf"
  hasEncode u := u.kind = "enc"
  tuple u := if u.kind = "tuple" then some (objOf e0 u).items else none
  truth u := fun e => (.ok (objOf e u).truth, e)
  len u := if u.kind = "buf" || u.kind = "tuple" then fun e => (.ok (objOf e u).items.length, e) else bad "TypeError" "~"
  raw u := if u.kind = "buf" then fun e => (.ok (objOf e u).raw, e) else bad "TypeError" "~"
  encode u c := if u.kind = "enc" then op s!"encode {u.id} {c}" fun e => (.ok (.bytes (objOf e u).raw), e) else bad "AttributeError" "~"
  readBody u n := op s!"block {u.id} {showV n}" fun e =>
    let o := objOf e u
    (.ok (o.items.headD (if u.kind = "text" then .str [] else .bytes [])), { e with objs := e.objs.set u.id { o with items := o.items.drop 1 } })
  repr u := fun e => (.ok (objOf e u).repr, e)
  str u := fun e => (.ok (objOf e u).repr, e)
  typeRepr u := (objOf e0 u).type
  iter v := fun e =>
    let new (b : Bool) (l : List (V U)) : Except (Exc U) U × Ext := (.ok ⟨"it", e.its.length⟩, { e with its := e.its ++ [(b, l)] })
    match v with
    | .bytes b => new false (b.map fun n => .int (Int.ofNat n))
    | .str s => new false (s.map fun c => .str [c])
    | .other u => if u.kind = "iter" then (op s!"iter {u.id}" fun e => (.ok ⟨"it", e.its.length⟩, { e with its := e.its ++ [(true, (objOf e u).items)] })) e
      else if u.kind = "tuple" ∨ u.kind = "buf" then new false (objOf e u).items else (.error (.py "TypeError" (cs "~")), e)
    | _ => (.error (.py "TypeError" (cs "~")), e)
  next u := fun e =>
    let (b, l) := e.its.getD u.id (false, [])
    let go : Ext → Except (Exc U) (Option (V U)) × Ext := fun e => (.ok l.head?, { e with its := e.its.set u.id (b, l.drop 1) })
    if b then op "next" go e else go e

/-! ### Json -/

def nats (j : Json) : Except String (List Nat) := fromJson? j
def arr (j : Json) : Except String (List Json) := do return (← j.getArr?).toList
def optJ {α : Type} (g : Json → Except String α) (j : Json) : Except String (Option α) := if j.isNull then pure none else some <$> g j
def uOf (j : Json) : Except String U := do return ⟨← (← j.getObjVal? "o").getStr?, ← (← j.getObjVal? "i").getNat?⟩
def vOf (j : Json) : Except String (V U) := do
  if j.isNull then return .none
  if let .ok b := j.getObjVal? "b" then return .bytes (← nats b)
  if let .ok b := j.getObjVal? "s" then return .str (← nats b)
  if let .ok b := j.getObjVal? "n" then return .int (← b.getInt?)
  return .other (← uOf j)
def pair {α β : Type} (g : Json → Except String α) (h : Json → Except String β) (j : Json) : Except String (α × β) := do
  match ← arr j with
  | [a, b] => return (← g a, ← h b)
  | _ => throw "pair"
def f (j : Json) (k : String) : Except String Json := j.getObjVal? k
def optN : Option Nat → Json | none => .null | some n => toJson n
def optI : Option Int → Json | none => .null | some n => toJson n
def optS : Option (List Nat) → Json | none => .null | some n => toJson n
def optB : Option Bool → Json | none => "UNKNOWN" | some n => .bool n
def optU : Option U → Json | none => .null | some u => toJson s!"{u.kind}{u.id}"
def text (s : PStr) : Json := if s.head? = some 126 then "~" else toJson s
def excJ : Exc U → Json
  | .incomplete p e => .arr #["IncompleteRead", toJson p, optI e]
  | .badStatus l => .arr #["BadStatusLine", toJson l]
  | .remote => .arr #["RemoteDisconnected", toJson (cs "Remote end closed connection without response")]
  | .py c m => .arr #[c, text m]
  | .user u => .arr #["Own", toJson u.id]
def res {α : Type} (g : α → Json) : Except (Exc U) α → Json
  | .ok a => Json.mkObj [("ok", g a)]
  | .error e => Json.mkObj [("exc", excJ e)]
def itemsJ (l : List (PStr × PStr)) : Json := .arr (l.map fun q => .arr #[toJson q.1, toJson q.2]).toArray
def hvJ : HV U → Json
  | .none => .null | .str s => Json.mkObj [("s", toJson s)] | .strs l => toJson l | .obj u => Json.mkObj [("o", toJson u.id)]
def respJ (r : Resp U) : Json :=
  let known := r.chunked.isSome
  .arr #[optU r.fp, optU r.headers, optI r.version, optI r.status, optI r.code, optS r.reason, optB r.chunked, if known then optI r.chunkLeft else .null, if known then optI r.length else .null, optB r.willClose, optI r.maxHeaders, .bool r.closed]
def objJ (j : Json) : Except String Obj := do
  return { kind := ← (← f j "kind").getStr?, items := ← (← arr (← f j "items")).mapM vOf, raw := ← nats (← f j "raw"), repr := ← nats (← f j "repr"), type := ← nats (← f j "type"), truth := ← (← f j "truth").getBool? }
def extOf (j : Json) : Except String Ext := do
  return { fails := ← (← arr (← f j "fails")).mapM (pair Json.getNat? Json.getStr?), caps := ← (← arr (← f j "caps")).mapM Json.getInt?, inputs := ← (← arr (← f j "inputs")).mapM nats,
           objs := ← (← arr (← f j "objs")).mapM objJ, idna := ← (← arr (← f j "idna")).mapM (pair nats fun j => return match nats j with | .ok b => .ok b | _ => .error (j.getStr?.toOption.getD "")), urls := ← (← arr (← f j "urls")).mapM (pair nats (optJ nats)) }
def worldOf (j : Json) (e : Ext) : Except String (World Ext U) := do
  match ← (← arr (← f j "consts")).mapM Json.getNat? with
  | [a, b, c, d] => return world e a b c d
  | _ => throw "consts"

/-! ### Responses -/

def respOp (W : World Ext U) (o : Json) : Except String (M Ext U Json) := do
  let n : Except String Int := do (← f o "n").getInt?
  let m : Except String (Option Int) := do optJ Json.getInt? (← f o "n")
  let bytes (m : M Ext U Bytes) : M Ext U Json := do return toJson (← m)
  let begun (m : M Ext U Bytes) : M Ext U Json := do if (← getH).r.willClose.isNone then return .null else return toJson (← m)
  let early : M Ext U Bool := do let s ← getH; return s.r.willClose.isNone && s.r.chunked == some false
  let unit (m : M Ext U Unit) : M Ext U Json := do m; return .null
  match ← (← f o "op").getStr? with
  | "begin" => return unit (begin W (← m))
  | "status" => return do let r ← readStatus W; return .arr #[toJson r.1, toJson r.2.1, toJson r.2.2]
  | "read" => let n ← m; return do if ← early then return .null else return toJson (← readR W n)
  | "read1" => return begun (read1R W (← n))
  | "peek" => return begun (peekR W (← n))
  | "readline" => return begun (readlineR W (← n))
  | "readinto" =>
    let k ← (← f o "n").getNat?
    return do if ← early then return .null else
      setH fun s => { s with buf := List.replicate k 35 }
      let r ← tryX (do return Json.mkObj [("ok", toJson (← readinto W))]) fun e => some (pure (Json.mkObj [("exc", excJ e)]))
      return .arr #[r, toJson (← getH).buf]
  | "safe" => return bytes (safeRead W (← n))
  | "close" => return unit (closeR W)
  | "closeconn" => return unit (closeConn W)
  | "flush" => return unit (flushR W)
  | "fileno" => return do return toJson (← filenoR W)
  | "header" =>
    let k ← nats (← f o "name")
    let d ← (do
      let j ← f o "default"
      if j.isNull then return HV.none
      if let .ok b := j.getObjVal? "s" then return .str (← nats b)
      if let .ok b := j.getObjVal? "o" then return .obj ⟨"d", ← b.getNat?⟩
      return .strs (← (← arr j).mapM nats))
    return do return hvJ (← getheader W k d)
  | "headers" => return do return itemsJ (← getheaders W)
  | "isclosed" => return do return .bool (← isclosed)
  | "info" => return do return optU (← info)
  | "getcode" => return do return optI (← getcode)
  | "geturl" => return do return toJson (← geturl)
  | "seturl" => 
    let t ← nats (← f o "url")
    return unit (setR fun r => { r with url := some t })
  | "readable" => return do return .bool (← readable)
  | o => throw o
def respRun (j : Json) : Except String Json := do
  let e ← extOf j
  let W ← worldOf j e
  let dbg ← (← f j "debug").getInt?
  let mth ← optJ nats (← f j "method")
  let (r, s) := (newResp W ⟨"sock", 0⟩ dbg mth : M Ext U (Resp U)) { ext := e }
  let r0 := res (fun _ => .null) r
  match r with
  | .error _ => return Json.mkObj [("out", .arr #[r0]), ("r", .null), ("log", toJson s.ext.log.reverse)]
  | .ok r =>
    let mut s := { s with r := r }
    let mut out := [r0]
    for o in ← arr (← f j "ops") do
      let (v, s') := (← respOp W o) s
      s := s'
      out := res id v :: out
    return Json.mkObj [("out", .arr out.reverse.toArray), ("r", respJ s.r), ("log", toJson s.ext.log.reverse)]

/-! ### Connections -/

def headersOf (j : Json) : Except String (List (PStr × V U)) := do (← arr j).mapM (pair nats vOf)
def connOp (W : World Ext U) (o : Json) : Except String (C Ext U Json) := do
  let unit (m : C Ext U Unit) : C Ext U Json := do m; return .null
  let v (k : String) : Except String (V U) := do vOf (← f o k)
  let b (k : String) : Except String Bool := do (← f o k).getBool?
  let s (k : String) : Except String PStr := do nats (← f o k)
  match ← (← f o "op").getStr? with
  | "new" =>
    let a : Args U := { host := ← s "host", port := ← optJ Json.getInt? (← f o "port"), timeout := ← v "timeout", source := ← v "source", blocksize := ← v "blocksize", maxHeaders := ← optJ Json.getInt? (← f o "max"), context := ← optJ uOf (← f o "context") }
    let https ← b "https"
    return do
      let c ← (if https then newConnS W a else newConn 80 a)
      setC fun _ => c
      return .null
  | "tunnel" => return unit (setTunnel W (← s "host") (← optJ Json.getInt? (← f o "port")) (← headersOf (← f o "headers")))
  | "debug" => return unit (setDebug (← (← f o "n").getInt?))
  | "auto" => let x ← b "v"; return unit (setC fun c => { c with autoOpen := x })
  | "http10" => return unit (setC fun c => { c with vsn := 10, vsnStr := cs "HTTP/1.0" })
  | "connect" => return unit (connect W)
  | "close" => return unit (connClose W)
  | "send" => return unit (sendC W (← v "v"))
  | "putrequest" => return unit (putrequest W (← s "method") (← s "url") (← b "skiphost") (← b "skipenc"))
  | "putheader" =>
    let n ← (do match ← v "name" with | .str s => pure (Sum.inl s) | .bytes s => pure (Sum.inr s) | _ => throw "name")
    return unit (putheader W n (← (← arr (← f o "values")).mapM vOf))
  | "endheaders" => return unit (endheaders W (← v "body") (← b "chunked"))
  | "request" => return unit (request W (← s "method") (← s "url") (← v "body") (← headersOf (← f o "headers")) (← b "chunked"))
  | "getresponse" => return do return toJson (← getresponse W)
  | "proxy" => return do return optU (← proxyHeaders W)
  | "resp" =>
    let i ← (← f o "i").getNat?
    let m ← respOp W (← f o "do")
    return do
      if i < (← getH).rs.length then onResp i m else return .null
  | o => throw o
def connJ (c : Conn U) : Json := .arr #[optU c.context, toJson c.host, toJson c.port, optU c.sock, .arr (c.buffer.map fun l => toJson l).toArray, optN c.response, toJson c.phase.text, optS c.method, optS c.tunnelHost, if c.tunnelHost.isSome then toJson c.tunnelPort else .null,
  .arr (c.tunnelHeaders.map fun q => .arr #[toJson q.1, toJson (showV q.2)]).toArray, match c.rawProxy with | none => .null | some l => toJson l, toJson c.debug, optI c.maxHeaders]
def connRun (j : Json) : Except String Json := do
  let e ← extOf j
  let W ← worldOf j e
  let mut s : CS Ext U := { ext := e }
  let mut out : List Json := []
  for o in ← arr (← f j "ops") do
    let (v, s') := (← connOp W o) s
    s := s'
    out := res id v :: out
    if out.length = 1 then if let .error _ := v then break
  return Json.mkObj [("out", .arr out.reverse.toArray), ("c", connJ s.c), ("rs", .arr (s.rs.map respJ).toArray), ("log", toJson s.ext.log.reverse)]

/-! ### Small functions -/

def argOf (j : Json) : Except String Arg := do
  match ← (vOf j) with
  | .none => return .none | .bytes b => return .bytes b | .str s => return .str s | .int n => return .int n | _ => throw "arg"
def argJ : Arg → Json
  | .none => .null | .bytes b => Json.mkObj [("b", toJson b)] | .str s => Json.mkObj [("s", toJson s)] | .int n => Json.mkObj [("n", toJson n)]
def excObjJ (o : ExcObj) : Json := .arr #[.arr (o.args.map argJ).toArray, .arr (o.attrs.map fun q => .arr #[toJson q.1, argJ q.2]).toArray]
def smallRun (j : Json) : Except String Json := do
  let s (k : String) : Except String (List Nat) := do nats (← f j k)
  let pureX {α : Type} (g : α → Json) (m : XM (Exc U) Unit α) : Json := res g (m ()).1
  let b (l : List Nat) : Json := toJson l
  match ← (← f j "what").getStr? with
  | "encode" => return pureX b (encodeNamed (← s "a") (← s "b"))
  | "strip6" => return pureX b (strip6 (← s "a"))
  | "wrap6" => return b (wrap6 (← s "a"))
  | "hostport" => return pureX (fun q => .arr #[toJson q.1, toJson q.2]) (hostport 80 (← s "a") (← optJ Json.getInt? (← f j "port")))
  | "method" => return pureX (fun _ => .null) (checkMethod (← s "a"))
  | "url" => return pureX (fun _ => .null) (checkUrl (← s "a"))
  | "name" => return .bool (legalName (← s "a"))
  | "value" => return .bool (illegalValue (← s "a"))
  | "matching" => return toJson (matching (← s "a") (← (← arr (← f j "keys")).mapM nats))
  | "int16" => return optI (intOf 16 (← s "a"))
  | "int10" => return optI (intOfStr (← s "a"))
  | "words" => return toJson (words (← (← f j "k").getNat?) (← s "a"))
  | "ascii" => return pureX b (encodeRequest (← s "a"))
  | "unknown" => return excObjJ (newUnknownProtocol (← argOf (← f j "x")))
  | "incomplete" => return excObjJ (newIncomplete (← argOf (← f j "x")) (← argOf (← f j "y")))
  | "increpr" => return b (incompleteRepr (← s "a") (← s "b") (← optJ Json.getInt? (← f j "y")))
  | "badstatus" => return excObjJ (newBadStatus (← argOf (← f j "x")))
  | "toolong" => return excObjJ (newLineTooLong 65536 (← s "a"))
  | "remote" => return excObjJ (newRemote (← (← arr (← f j "xs")).mapM argOf))
  | w => throw w

def handler : Handler := fun fn j =>
  let go (r : Except String Json) := some (r.map fun v => Json.mkObj [("ok", v)])
  match fn with
  | "resp" => go (respRun j)
  | "conn" => go (connRun j)
  | "small" => go (smallRun j)
  | _ => none

end PyLean.CoreLibs.HttpMod.Tape

namespace PyLean.CoreLibs.HttpMod
def handler := Tape.handler
end PyLean.CoreLibs.HttpMod
