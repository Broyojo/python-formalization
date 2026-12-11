import PyLean.DiffCore
import PyLean.Ipaddress.Model
import PyLean.Ipaddress.Exploded
import PyLean.Ipaddress.Parse4
import PyLean.Ipaddress.Hosts
import PyLean.Ipaddress.Mask4
import PyLean.Ipaddress.Parse6
import PyLean.Ipaddress.Parse6Errors
import PyLean.Ipaddress.Special
import PyLean.Ipaddress.Factory
import PyLean.Ipaddress.Arith
import PyLean.Ipaddress.Embedded
import PyLean.Ipaddress.Compare
import PyLean.Ipaddress.AddrOps
import PyLean.Ipaddress.Text
import PyLean.Ipaddress.Reduce
import PyLean.Ipaddress.ReprText
import PyLean.Ipaddress.IfaceExtra
import PyLean.Ipaddress.Hash
import PyLean.Ipaddress.SummarizeGen
import PyLean.Ipaddress.Collapse
import PyLean.Ipaddress.Format

/-! Differential-testing handler for `ipaddress`. A network is `[addr, prefixlen, scope]`, the scope
id of its network address a string or `null` (and may be left out on input). -/

namespace PyLean.Ipaddress

open Lean PyLean PyLean.Diff

def encScope : Option String → Json
  | some s => toJson s
  | none => Json.null

def encNet (n : Net) : Json := Json.arr #[toJson n.addr, toJson n.prefixlen, encScope n.scope]

def getScope (v : Option Json) : Except String (Option String) :=
  match v with
  | none | some .null => pure none
  | some s => some <$> s.getStr?

def getNet (j : Json) (bits : Nat) (key : String) : Except String Net := do
  let arr ← (← j.getObjVal? key).getArr?
  let some a := arr[0]? | throw s!"{key}: missing addr"
  let some p := arr[1]? | throw s!"{key}: missing prefixlen"
  return ⟨bits, ← a.getNat?, ← p.getNat?, ← getScope arr[2]?⟩

/-- An int: a JSON number, or `[sign, k, d]` for `sign * 10 ** k + d` (an int of more than 4300
digits, which `json.dumps` cannot write under the int/str digit limit). -/
def getBigInt (x : Json) : Except String Int :=
  match x.getInt? with
  | .ok v => .ok v
  | .error _ => do
    let sg ← (← x.getArrVal? 0).getInt?
    let k ← (← x.getArrVal? 1).getNat?
    let d ← (← x.getArrVal? 2).getInt?
    return sg * (10 : Int) ^ k + d

/-- `"arg": ["int", n]`, `["bytes", [b, ...]]` or `["str", s]`; `n` as `getBigInt` reads it. -/
def getAddrArg (j : Json) : Except String AddrArg := do
  let arg ← j.getObjVal? "arg"
  match ← (← arg.getArrVal? 0).getStr? with
  | "int" => return .int (← getBigInt (← arg.getArrVal? 1))
  | "bytes" => return .bytes ((← (← arg.getArrVal? 1).getArr?).toList.filterMap (fun x => x.getNat?.toOption))
  | _ => return .str (← (← arg.getArrVal? 1).getStr?).toList

/-- `{"k": "addr", "bits": b, "ip": n, "scope": s}`, `{"k": "iface", "bits": b, "ip": n, "scope": s,
"prefixlen": p}`, `{"k": "net", "bits": b, "net": [a, p, s]}` or `{"k": "other", "ty": "int"}`. -/
def getOperand (j : Json) : Except String Operand := do
  match ← getStr j "k" with
  | "addr" => return .addr (← getNat j "bits") (← getNat j "ip") (← getScope (j.getObjVal? "scope").toOption)
  | "iface" =>
    let sc ← getScope (j.getObjVal? "scope").toOption
    return .iface (← getNat j "bits") (← getNat j "ip") sc (← getNat j "prefixlen")
  | "net" => return .net (← getNet j (← getNat j "bits") "net")
  | _ => return .other (← getStr j "ty")

/-- A `_make_netmask` argument: `["int", n]`, `["str", s]`, `["bytes", [b, ...]]`, `["num", n, ty]`
(a number equal to the int n), `["other", ty]`, `["unhashable", key, ty, cls, msg]`. -/
def getMaskArg (arg : Json) : Except String MaskArg := do
  match ← (← arg.getArrVal? 0).getStr? with
    | "int" => pure (MaskArg.int (← getBigInt (← arg.getArrVal? 1)))
    | "bytes" => pure (MaskArg.bytes ((← (← arg.getArrVal? 1).getArr?).toList.filterMap
        (fun x => x.getNat?.toOption)))
    | "num" => pure (MaskArg.numEq (← (← arg.getArrVal? 1).getInt?) (← (← arg.getArrVal? 2).getStr?))
    | "other" => pure (MaskArg.other (← (← arg.getArrVal? 1).getStr?))
    | "unhashable" => do
      -- `["unhashable", key, %T name, exception class, str(exception)]`: an exact `TypeError` is
      -- `.typeError`, any other class (a `TypeError` subclass included) is `.named`.
      let cls ← (← arg.getArrVal? 3).getStr?
      let m ← (← arg.getArrVal? 4).getStr?
      pure (MaskArg.unhashable (← (← arg.getArrVal? 2).getStr?)
        (if cls = "TypeError" then .typeError m else .named cls m))
    | _ => pure (MaskArg.str (← (← arg.getArrVal? 1).getStr?).toList)

/-- An exception class and message as raised by Python code. -/
def mkExc (cls m : String) : PyExc :=
  if cls = "ValueError" then .valueError m else if cls = "TypeError" then .typeError m else .named cls m

/-- A factory's address object: `["int", n]`, `["bytes", [b, ...]]`, `["str", s]`, `["obj", s]` (an
object whose `__str__` returns `s`) or `["objerr", cls, msg]` (whose `__str__` raises). -/
def getAObj (x : Json) : Except String AObj := do
  match ← (← x.getArrVal? 0).getStr? with
  | "int" => return .int (← getBigInt (← x.getArrVal? 1))
  | "bytes" => return .bytes ((← (← x.getArrVal? 1).getArr?).toList.filterMap (fun x => x.getNat?.toOption))
  | "obj" => return .obj (.ok (← (← x.getArrVal? 1).getStr?).toList)
  | "objerr" => return .obj (.error (mkExc (← (← x.getArrVal? 1).getStr?) (← (← x.getArrVal? 2).getStr?)))
  | _ => return .str (← (← x.getArrVal? 1).getStr?).toList

/-- `["one", a]`, `["tuple0"]`, `["tuple1", a]`, `["tuple2", a, mask]` or `["tupleMany", n]`. -/
def getNArg (x : Json) : Except String NArg := do
  match ← (← x.getArrVal? 0).getStr? with
  | "tuple0" => return .tuple0
  | "tuple1" => return .tuple1 (← getAObj (← x.getArrVal? 1))
  | "tuple2" => return .tuple2 (← getAObj (← x.getArrVal? 1)) (← getMaskArg (← x.getArrVal? 2))
  | "tupleMany" => return .tupleMany (← (← x.getArrVal? 1).getNat?)
  | _ => return .one (← getAObj (← x.getArrVal? 1))

def encSc (sc : Option (List Char)) : Json :=
  match sc with | some x => toJson (String.ofList x) | none => Json.null

def encKey : HKey → Json
  | .int n => Json.arr #[toJson "int", toJson n]
  | .str x => Json.arr #[toJson "str", toJson (String.ofList x)]
  | .none => Json.arr #[toJson "none"]
  | .tup l => Json.arr #[toJson "tup", Json.arr (l.map encKey).toArray]

/-- A drained generator: `{"ok": [items]}` when it ended normally; `{"exc": "<class>@next", "msg"}`
when its first `next()` raised (so a call-time exception, plain `{"exc"}`, differs); and
`{"ok": {"items": [...], "exc", "msg"}}` when it raised after yielding. -/
def encRun {α : Type} (enc : α → Json) : Run α → Json
  | (xs, none) => Json.mkObj [("ok", Json.arr (xs.map enc).toArray)]
  | ([], some e) => Json.mkObj [("exc", toJson (e.className ++ "@next")), ("msg", toJson e.message)]
  | (xs, some e) => Json.mkObj [("ok", Json.mkObj [("items", Json.arr (xs.map enc).toArray),
      ("exc", toJson e.className), ("msg", toJson e.message)])]

/-- An operand as `["addr", bits, ip, scope]`, `["iface", bits, ip, scope, prefixlen]`,
`["net", bits, addr, prefixlen, scope]` or `["other", ty]`. -/
def encOp : Operand → Json
  | .addr b ip sc => Json.arr #[toJson "addr", toJson b, toJson ip, encScope sc]
  | .iface b ip sc p => Json.arr #[toJson "iface", toJson b, toJson ip, encScope sc, toJson p]
  | .net n => Json.arr #[toJson "net", toJson n.bits, toJson n.addr, toJson n.prefixlen, encScope n.scope]
  | .other ty => Json.arr #[toJson "other", toJson ty]

/-- `{"notiter": ty}` or `{"items": [operand, ...], "err": null | [cls, msg]}`. -/
def getIterable (j : Json) : Except String Iterable := do
  match j.getObjVal? "notiter" with
  | .ok t => return .notIterable (← t.getStr?)
  | .error _ =>
    let items ← (← j.getObjVal? "items").getArr?
    let ops ← items.toList.mapM getOperand
    let err ← match j.getObjVal? "err" with
      | .ok .null | .error _ => pure none
      | .ok e => pure (some (mkExc (← (← e.getArrVal? 0).getStr?) (← (← e.getArrVal? 1).getStr?)))
    return .iter ops err

def encKeyItem : KeyItem → Json
  | .int n => toJson n
  | .addr b ip sc => Json.arr #[toJson "addr", toJson b, toJson ip, encScope sc]
  | .self => toJson "self"

def run (fn : String) (j : Json) : Except String Json := do
  let bits ← (← j.getObjVal? "bits").getNat?
  match fn with
  | "exploded" =>
    let kind ← match ← getStr j "kind" with
      | "address" => pure V6Kind.address
      | "interface" => pure V6Kind.interface
      | "network" => pure V6Kind.network
      | k => throw s!"unknown kind {k}"
    let scope := (getStr j "scope").toOption.map String.toList
    return encPy (fun cs => toJson (String.ofList cs))
      (explode kind (← getNat j "ip") (← getNat j "prefixlen") scope)
  | "factory" =>
    -- `ip_address`, `ip_network(arg, strict)` or `ip_interface` with empty netmask caches
    let a ← getNArg (← j.getObjVal? "arg")
    match ← getStr j "kind" with
    | "address" =>
      match a with
      | .one o => return encPy (fun (b, ip, sc) => Json.arr #[toJson b, toJson ip, encSc sc]) (ipAddress o)
      | _ => throw "address takes one object"
    | "network" =>
      let strict := (j.getObjVal? "strict").toOption.bind (fun x => x.getBool?.toOption) |>.getD true
      return encPy (fun (n : Net) => Json.arr #[toJson n.bits, toJson n.addr, toJson n.prefixlen, encScope n.scope])
        (ipNetwork [] [] a strict)
    | _ =>
      return encPy (fun (b, ip, sc, p) => Json.arr #[toJson b, toJson ip, encSc sc, toJson p])
        (ipInterface [] [] a)
  | "addr_flags" =>
    -- [is_reserved, is_private, is_global, is_multicast, is_unspecified, is_loopback,
    -- is_link_local] and, for IPv6, is_site_local
    let ip ← getNat j "ip"
    let fl : List Bool := if bits = 128 then
        [isReserved6 ip, isPrivate6 ip, isGlobal6 ip, isMulticast6 ip, isUnspecified6 ip,
         isLoopback6 ip, isLinkLocal6 ip, isSiteLocal6 ip]
      else [isReserved4 ip, isPrivate4 ip, isGlobal4 ip, isMulticast4 ip, isUnspecified4 ip,
         isLoopback4 ip, isLinkLocal4 ip]
    return encPy toJson (.ok fl : Py (List Bool))
  | "net_flags" =>
    -- [is_reserved, is_private, is_global, is_multicast, is_unspecified, is_loopback,
    -- is_link_local] and, for IPv6, is_site_local
    let n ← getNet j bits "net"
    let fl : List Bool := [netIsReserved n, netIsPrivate n,
        if bits = 128 then netIsGlobal n else netIsGlobal4 n, netIsMulticast n, netIsUnspecified n,
        netIsLoopback n, netIsLinkLocal n] ++ (if bits = 128 then [netIsSiteLocal6 n] else [])
    return encPy toJson (.ok fl : Py (List Bool))
  | "iface_unspecified" =>
    return encPy toJson (.ok (ifaceIsUnspecified bits (← getNat j "ip") (← getNat j "prefixlen")) : Py Bool)
  | "getattr" =>
    -- `"werr"`: the warning filters turn `DeprecationWarning` into an error.
    let werr := (getBool j "werr").toOption.getD false
    let warn : Py Unit := if werr then .error (.named "DeprecationWarning" "~deprecated") else .ok ()
    return encPy toJson (moduleGetattr warn (← getStr j "name"))
  | "summarize" =>
    let first ← getOperand (← j.getObjVal? "first")
    let last ← getOperand (← j.getObjVal? "last")
    return encRun encNet (summarizeGen first last)
  | "mknet" =>
    let a ← getBigInt (← j.getObjVal? "addr")
    let p ← getBigInt (← j.getObjVal? "prefixlen")
    return encPy encNet (mkNet bits a p)
  | "subnets" =>
    let n ← getNet j bits "net"
    let d ← (← j.getObjVal? "diff").getInt?
    return encPy (fun ns => Json.arr (ns.map encNet).toArray) (subnets n d (← getOptInt j "new_prefix"))
  | "supernet" =>
    let n ← getNet j bits "net"
    let d ← (← j.getObjVal? "diff").getInt?
    return encPy encNet (supernet n d (← getOptInt j "new_prefix"))
  | "getitem" =>
    let n ← getNet j bits "net"
    let i ← (← j.getObjVal? "i").getInt?
    return encPy toJson (getitem n i)
  | "contains" =>
    let n ← getNet j bits "net"
    return encPy toJson (containsOp n (← getOperand (← j.getObjVal? "other")))
  | "overlaps" =>
    let a ← getNet j bits "a"
    return encPy toJson (overlapsOp a (← getOperand (← j.getObjVal? "other")))
  | "subnet_of" =>
    let a ← getNet j bits "a"
    return encPy toJson (subnetOfOp a (← getOperand (← j.getObjVal? "other")))
  | "supernet_of" =>
    let a ← getNet j bits "a"
    return encPy toJson (supernetOfOp a (← getOperand (← j.getObjVal? "other")))
  | "tuple_mask4" =>
    -- `IPv4Network((addr, mask))` with a str address and a str mask: `IPv4Address(addr)`, then
    -- `_make_netmask(mask)`, then the host-bits check (ipaddress.py:1541-1546).
    let addr ← getStr j "addr"
    let mask ← getStr j "s"
    let r : Py Net := do
      let a ← ipv4Init (.str addr.toList)
      let p ← makeNetmask4 mask.toList
      mkNet 32 a p
    return encPy encNet r
  | "v4_ip_int" =>
    return encPy toJson (ipIntFromString4 (← getStr j "s").toList)
  | "v4_string_from_ip_int" =>
    return encPy (fun cs => toJson (String.ofList cs)) (stringFromIpInt4Py (← (← j.getObjVal? "n").getInt?))
  | "address_exclude" =>
    let a ← getNet j bits "a"
    return encPy (fun ns => Json.arr (ns.map encNet).toArray) (addressExcludeOp a (← getOperand (← j.getObjVal? "other")))
  | "hosts" =>
    let n ← getNet j bits "net"
    return encPy toJson (.ok (Json.arr #[toJson (iterList n), toJson (hostsList n), toJson n.numAddresses]) : Py Json)
  | "v6init" =>
    let a ← getAddrArg j
    let r : Py (Nat × Option (List Char) × List Char) := do
      let (ip, sc) ← ipv6Init a
      let t ← ipv6StrPy ip sc
      pure (ip, sc, t)
    return encPy (fun (ip, sc, t) => Json.arr #[toJson ip,
        match sc with | some x => toJson (String.ofList x) | none => Json.null, toJson (String.ofList t)]) r
  | "mask4" =>
    return encPy toJson (makeNetmask4 (← getStr j "s").toList)
  | "mask" =>
    -- `"arg"`: `["int", n]`, `["str", s]`, `["bytes", [b, ...]]`, `["num", n, ty]` (a number equal
    -- to the int n), `["other", ty]`, `["unhashable", key, ty, cls, msg]`; `"cache"`: the ints `_make_netmask` was
    -- called with first, in order, after the class cache was cleared.
    let a ← getMaskArg (← j.getObjVal? "arg")
    let pre : List Int ← match j.getObjVal? "cache" with
      | .ok v => do
        let arr ← v.getArr?
        arr.toList.mapM (fun x => x.getInt?)
      | .error _ => pure []
    let cache := pre.foldl (fun c k => (makeNetmaskCached bits c (.int k)).2) []
    return encPy toJson (makeNetmaskCached bits cache a).1
  | "prefix_from_ip_int" =>
    return encPy toJson (prefixFromIpInt bits (← getNat j "n"))
  | "string_from_ip_int" =>
    let a ← match j.getObjVal? "n" with
      | .ok .null | .error _ => pure none
      | .ok v => some <$> v.getInt?
    let cls ← match (getStr j "cls").toOption with
      | some "interface" => pure V6Cls.interface
      | some "network" => pure V6Cls.network
      | _ => pure V6Cls.address
    return encPy (fun cs => toJson (String.ofList cs)) (stringFromIpInt6Py cls a)
  | "mapped_to_str" =>
    return encPy (fun cs => toJson (String.ofList cs)) (ipv4MappedToStr (← getNat j "ip"))
  | "v6_ip_int" =>
    return encPy toJson (ipIntFromString6 (← getStr j "s").toList)
  | "parse_hextet" =>
    let s := (← getStr j "s").toList
    return encPy toJson (match parseHextet s with
      | .ok v => .ok v
      | .error e => .error (.valueError ((hexMsg s e).getD "~ValueError")) : Py Nat)
  | "parse_octet" =>
    let s := (← getStr j "s").toList
    return encPy toJson (match parseOctet s with
      | .ok v => .ok v
      | .error e => .error (.valueError ((octetMsg s e).getD "~ValueError")) : Py Nat)
  | "v4init" =>
    return encPy (fun n => Json.arr #[toJson n, toJson (String.ofList (ipv4Str n))]) (ipv4Init (← getAddrArg j))
  | "to_packed" =>
    -- `"kind"`: `"int"` (`"v"` the int), `"overflow"`, `"attr"`, `"keyerr"` (an object whose
    -- `to_bytes` raises `OverflowError('custom')`, has no `to_bytes`, raises `KeyError('boom')`), or
    -- `"bytes"` (`to_bytes` returns `"b"`).
    let a : PackArg ← match ← getStr j "kind" with
      | "int" => pure (.int (← getBigInt (← j.getObjVal? "v")))
      | "overflow" => pure (.obj (.error (.overflowError "custom")))
      | "attr" => pure (.obj (.error (.named "AttributeError" "~no to_bytes")))
      | "keyerr" => pure (.obj (.error (.keyError "'boom'")))
      | _ => pure (.obj (.ok ((← (← j.getObjVal? "b").getArr?).toList.filterMap (fun x => x.getNat?.toOption))))
    return encPy toJson (intToPacked (← getNat j "k") (← getNat j "ver") a)
  | "addr_packed" =>
    let ip ← getNat j "ip"
    let r : Py (List Nat × Nat) := do
      let bs ← addrPacked bits ip
      let (ip2, _) ← addrInit bits (.bytes bs)
      pure (bs, ip2)
    return encPy (fun (bs, ip2) => Json.arr #[toJson bs, toJson ip2]) r
  | "addr_arith" =>
    -- `"arg"`: `["int", n]` (an int or a bool) or `["other"]`.
    let arg ← j.getObjVal? "arg"
    let a : IntArg ← match ← (← arg.getArrVal? 0).getStr? with
      | "int" => pure (.int (← getBigInt (← arg.getArrVal? 1)))
      | _ => pure .other
    -- `"recv"`: an address or interface operand; the netmask cache is empty (`CacheOk`).
    let recv ← match ← getOperand (← j.getObjVal? "recv") with
      | .addr b x sc => pure (AddrObj.addr b x sc)
      | .iface b x sc p => pure (AddrObj.iface b x sc p)
      | _ => throw "addr_arith: receiver must be an address or interface"
    return encPy (fun o => match o with
        | some (.addr _ ip sc) => Json.arr #[toJson "addr", toJson ip, encScope sc, Json.null]
        | some (.iface _ ip sc p) => Json.arr #[toJson "iface", toJson ip, encScope sc, toJson p]
        | _ => toJson "NotImplemented")
      (addrArith (← getBool j "sub") [] recv a)
  | "text" =>
    let ip ← getNat j "ip"
    let p ← getNat j "prefixlen"
    let sc ← getScope (j.getObjVal? "scope").toOption
    let enc := fun (l : List Char) => toJson (String.ofList l)
    if (← getStr j "kind") = "network" then
      let n : Net := ⟨bits, ip, p, sc⟩
      return encPy id (.ok (Json.arr #[encPy enc (netStrPy n), encPy enc (netWithPrefixlen n),
        encPy enc (netWithNetmask n), encPy enc (netWithHostmask n), toJson n.hostmask]) : Py Json)
    else
      return encPy id (.ok (Json.arr #[encPy enc (ifaceStrPy bits ip (scopeChars sc) p),
        encPy enc (ifaceWithPrefixlen bits ip p), encPy enc (ifaceWithNetmask bits ip sc p),
        encPy enc (ifaceWithHostmask bits ip sc p), toJson (ifaceHostmask bits ip sc p)]) : Py Json)
  | "forms" =>
    let kind ← match ← getStr j "kind" with
      | "address" => pure V6Kind.address
      | "interface" => pure V6Kind.interface
      | _ => pure V6Kind.network
    let ip ← getNat j "ip"
    let p ← getNat j "prefixlen"
    let sc := (← getScope (j.getObjVal? "scope").toOption).map String.toList
    let enc := fun (l : List Char) => toJson (String.ofList l)
    return encPy id (.ok (Json.arr #[encPy enc (explodedOf bits kind ip p sc),
      encPy enc (compressedOf bits kind ip p sc)]) : Py Json)
  | "reduce" | "repr" | "iface_extra" | "hash" =>
    let kind ← getStr j "kind"
    let ip ← getNat j "ip"
    let p ← getNat j "prefixlen"
    let sc ← getScope (j.getObjVal? "scope").toOption
    let v := if bits = 32 then "4" else "6"
    let cname := if kind = "address" then s!"IPv{v}Address" else if kind = "network" then s!"IPv{v}Network"
      else s!"IPv{v}Interface"
    let encA : AObj → Json := fun a => match a with
      | .int x => Json.arr #[toJson "int", toJson x]
      | .str x => Json.arr #[toJson "str", toJson (String.ofList x)]
      | _ => Json.null
    let encN : NArg → Json := fun a => match a with
      | .one x => encA x
      | _ => Json.null
    if fn = "repr" then
      let r : Py (List Nat) := if kind = "address" then addrReprPy cname bits ip (scopeChars sc)
        else if kind = "network" then netReprPy cname ⟨bits, ip, p, sc⟩
        else ifaceReprPy cname bits ip (scopeChars sc) p
      return encPy (fun l => Json.arr #[toJson cname, toJson (String.ofList (l.map Char.ofNat))]) r
    if fn = "hash" then
      let o : Operand := if kind = "address" then .addr bits ip sc else if kind = "network" then .net ⟨bits, ip, p, sc⟩
        else .iface bits ip sc p
      return encPy id (.ok (Json.arr #[encKey (hashKey o), toJson true]) : Py Json)
    if fn = "iface_extra" then
      let lb : Bool := if bits = 32 then isLoopback4 ip else ifaceIsLoopback6 ip p
      return encPy (fun (r : Nat × Option (List Char)) => Json.arr #[Json.arr #[toJson r.1, encSc r.2], toJson lb])
        (ifaceIp bits ip)
    if kind = "address" then
      return encPy id (do
        let a ← addrReduce bits ip (scopeChars sc)
        let r ← addrInit bits a
        pure (Json.arr #[encA a, toJson r.1, encSc r.2]))
    if kind = "network" then
      return encPy id (do
        let a ← netReduce ⟨bits, ip, p, sc⟩
        let r ← netInit bits [] a true
        pure (Json.arr #[encN a, encNet r]))
    return encPy id (do
      let a ← ifaceReduce bits ip (scopeChars sc) p
      let r ← ifaceInit bits [] a
      pure (Json.arr #[encN a, toJson r.1, encSc r.2.1, toJson r.2.2]))
  | "ipv6_mapped" =>
    let recv ← match ← getOperand (← j.getObjVal? "recv") with
      | .addr b x sc => pure (AddrObj.addr b x sc)
      | .iface b x sc p => pure (AddrObj.iface b x sc p)
      | _ => throw "ipv6_mapped: receiver must be an address or interface"
    return encPy (fun (r : Nat × Option (List Char)) => Json.arr #[toJson r.1,
        match r.2 with | some x => toJson (String.ofList x) | none => Json.null])
      (ipv6MappedOf recv)
  | "iface_cmp" =>
    let ip ← getNat j "ip"
    let sc ← getScope (j.getObjVal? "scope").toOption
    let p ← getNat j "prefixlen"
    let o ← getOperand (← j.getObjVal? "other")
    let r := if (← getStr j "op") = "lt" then ifaceLtFull bits ip sc p o else ifaceEqFull bits ip sc p o
    return encPy (fun x => match x with | some b => toJson b | none => toJson "NotImplemented") r
  | "revptr" =>
    let kind ← match ← getStr j "kind" with
      | "address" => pure V6Kind.address
      | "interface" => pure V6Kind.interface
      | _ => pure V6Kind.network
    let sc ← getScope (j.getObjVal? "scope").toOption
    return encPy (fun s => toJson (String.ofList s))
      (reversePointer bits kind (← getNat j "ip") (← getNat j "prefixlen") (sc.map String.toList))
  | "embedded" =>
    let ip ← getNat j "ip"
    let s4 : Json := match sixtofour ip with | some v => toJson v | none => Json.null
    let t : Json := match teredo ip with | some (a, b) => Json.arr #[toJson a, toJson b] | none => Json.null
    return encPy id (.ok (Json.arr #[s4, t]) : Py Json)
  | "revptr4" =>
    let kind ← match ← getStr j "kind" with
      | "address" => pure V6Kind.address
      | "interface" => pure V6Kind.interface
      | _ => pure V6Kind.network
    return encPy toJson (.ok (String.ofList (reversePointer4 kind (← getNat j "ip") (← getNat j "prefixlen"))) : Py String)
  | "compare_networks" =>
    let a ← getNet j bits "a"
    return encPy toJson (compareNetworks a (← getOperand (← j.getObjVal? "other")))
  | "net_lt" | "net_eq" =>
    let a ← getNet j bits "a"
    let o ← getOperand (← j.getObjVal? "other")
    let r := if fn = "net_lt" then netLtOp a o else netEqOp a o
    return encPy (fun x => match x with | some b => toJson b | none => toJson "NotImplemented") r
  | "addr_cmp" =>
    let ip ← getNat j "ip"
    let sc ← getScope (j.getObjVal? "scope").toOption
    let o ← getOperand (← j.getObjVal? "other")
    let r := if (← getStr j "op") = "lt" then addrLtOp bits ip o else addrEqOp bits ip sc o
    return encPy (fun x => match x with | some b => toJson b | none => toJson "NotImplemented") r
  | "find_range" =>
    return encRun (fun (p : Operand × Operand) => Json.arr #[encOp p.1, encOp p.2])
      (findAddressRange (← getIterable (← j.getObjVal? "it")))
  | "collapse_internal" =>
    return encRun encNet (collapseInternal (← getIterable (← j.getObjVal? "it")))
  | "collapse" =>
    -- "setord": the order CPython's `set(ips)` iterates in, as indices into the deduplicated list in
    -- insertion order (computed by the generator in the same process); absent, insertion order.
    let idx ← match j.getObjVal? "setord" with
      | .ok .null | .error _ => pure none
      | .ok v => do
        let a ← v.getArr?
        pure (some (← a.toList.mapM (·.getNat?)))
    let ord : List Operand → List Operand := fun s =>
      match idx with
      | some is => if is.length = s.length then is.filterMap (fun i => s[i]?) else s
      | none => s
    match collapseAddresses ord (← getIterable (← j.getObjVal? "it")) with
    | .error e => return encPy (fun (_ : Unit) => Json.null) (.error e)
    | .ok r => return encRun encNet r
  | "format" =>
    let o ← getOperand (← j.getObjVal? "obj")
    let fmt := (← getStr j "fmt").toList.map Char.toNat
    return encPy (fun (t : UnicodeObj.Str) => toJson (String.ofList (t.map Char.ofNat))) (addrFormat o fmt)
  | "mixed_key" =>
    let o ← getOperand (← j.getObjVal? "obj")
    return match getMixedTypeKey o with
      | .notImplemented => Json.mkObj [("ok", toJson "NotImplemented")]
      | .tup items => Json.mkObj [("ok", Json.arr (items.map encKeyItem).toArray)]
  | "address_class" =>
    let r ← j.getObjVal? "recv"
    let recv ← match r.getStr? with
      | .ok "v4" => pure NetRecv.v4
      | .ok "v6" => pure NetRecv.v6
      | _ => do
        let m ← match ← r.getArrVal? 0 with
          | .null => pure none
          | x => some <$> x.getStr?
        pure (NetRecv.other m (← (← r.getArrVal? 1).getStr?) (← (← r.getArrVal? 2).getStr?))
    return encPy (fun (c : AddrCls) => toJson (match c with | .v4 => "IPv4Address" | .v6 => "IPv6Address"))
      (addressClassOf recv)
  | other => throw s!"unknown fn {other}"

def handler : Handler := fun fn j => some (run fn j)


end PyLean.Ipaddress
