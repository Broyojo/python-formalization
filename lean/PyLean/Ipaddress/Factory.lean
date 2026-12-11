import PyLean.Ipaddress.Mask4
import PyLean.Ipaddress.Parse6

/-!
Construction, CPython 3.15.2 `Lib/ipaddress.py`: `_split_optional_netmask` (:153-158),
`_IPAddressBase._split_addr_prefix` (:525-547), `IPv4Network.__init__` (:1499-1549),
`IPv6Network.__init__` (:2298-2344), `IPv4Interface.__init__` (:1415-1421),
`IPv6Interface.__init__` (:2209-2215), and the factories `ip_address` (:25-51), `ip_network`
(:54-80) and `ip_interface` (:83-114).

Arguments. An object passed where an address is expected is an int (a `bool` is an int subclass and
takes the same path, `isinstance(address, int)` at :1286, :1939, :536), a bytes object, a str, or
any other object, given by what `str()` of it returns or raises; `str()` is assumed to give the
same answer each time it is called (the classes call it more than once), and `repr()` of such an
object (only in messages) not to raise. A tuple passed to an address class is such an object (it
is neither int nor bytes). Network and interface classes also take tuples (:539), modelled by their
length and, for length one and two, their items. Masks are `MaskArg`s and go through the class's
`_netmask_cache` (`makeNetmaskCached`, `Mask4`).

Messages that embed `repr()` of a str are exact when `reprPlain` renders it; other `repr`s give
`~` messages, compared by class only.
-/

namespace PyLean.Ipaddress

open PyLean

/-- An object where an address is expected. -/
inductive AObj where
  | int (v : Int)
  | bytes (b : List Nat)
  | str (s : List Char)
  /-- Any other object, by the result of `str()` on it. -/
  | obj (str : Py (List Char))

/-- An argument of `IPv4Network`, `IPv6Network`, `IPv4Interface`, `IPv6Interface`, `ip_network` or
`ip_interface`. -/
inductive NArg where
  /-- A non-tuple. -/
  | one (a : AObj)
  /-- `()`. -/
  | tuple0
  /-- `(addr,)`. -/
  | tuple1 (addr : AObj)
  /-- `(addr, mask)`. -/
  | tuple2 (addr : AObj) (mask : MaskArg)
  /-- A tuple of `n >= 3` items. -/
  | tupleMany (n : Nat)

/-- `repr(address)` in the factories' messages (:51, :80, :114): an int through the digit limit
(`fmtIntD`), bytes exactly, a str where `reprPlain` renders it; otherwise unrendered (`none`). -/
def reprAObj : AObj → Py (Option String)
  | .int v => (fmtIntD v).map some
  | .bytes b => .ok (some (bytesRepr b))
  | .str s => .ok (reprPlain s)
  | .obj _ => .ok none

/-- The `str` branch of `IPv4Address.__init__` (:1299-1302) or `IPv6Address.__init__`
(:1952-1959) for the text `s` of an object other than a str: the same, except that the `'/'`
message shows `repr` of the object. -/
def addrInitObjStr (bits : Nat) (s : List Char) : Py (Nat × Option (List Char)) :=
  if '/' ∈ s then .error (.named "AddressValueError" "~Unexpected '/' in")
  else if bits = 32 then (ipv4Init (.str s)).map (·, none) else ipv6Init (.str s)

/-- `IPv4Address(address)` (`bits = 32`, :1269-1302) or `IPv6Address(address)` (`bits = 128`,
:1921-1959): the `_ip` and `_scope_id` stored (IPv4 has no scope id). -/
def addrInit (bits : Nat) : AObj → Py (Nat × Option (List Char))
  | .int v => if bits = 32 then (ipv4Init (.int v)).map (·, none) else ipv6Init (.int v)
  | .bytes b => if bits = 32 then (ipv4Init (.bytes b)).map (·, none) else ipv6Init (.bytes b)
  | .str s => if bits = 32 then (ipv4Init (.str s)).map (·, none) else ipv6Init (.str s)
  | .obj r => do
    let s ← r
    addrInitObjStr bits s

/-- `_split_optional_netmask(address)`, :153-158, given `str(address)` and whether `address` is a
str (for the message): `str(address).split('/')`, and `AddressValueError` for more than two parts. -/
def splitOptionalNetmask (s : List Char) (isStr : Bool) : Py (List (List Char)) :=
  let addr := splitOn1 '/' s
  if addr.length > 2 then
    .error (.named "AddressValueError"
      (if isStr then ((reprPlain s).map ("Only one '/' permitted in " ++ ·)).getD "~Only one '/' permitted in"
       else "~Only one '/' permitted in"))
  else .ok addr

/-- `cls._split_addr_prefix(address)`, :525-547, for `max_prefixlen` `bits`, followed by the
callers' `addr, mask = ...` (:1416, :1534, :2210, :2329): int and bytes keep the argument with mask
`max_prefixlen` (:536-537); a non-tuple goes through `_split_optional_netmask` (:539-542); then a
sequence of more than one item is returned whole (:545-546), and unpacking more than two raises
`ValueError`; a sequence of one item gives it with `max_prefixlen` (:547), and `()` raises
`IndexError` at `address[0]`. -/
def splitAddrPrefix (bits : Nat) : NArg → Py (AObj × MaskArg)
  | .one (.int v) => .ok (.int v, .int bits)
  | .one (.bytes b) => .ok (.bytes b, .int bits)
  | .one (.str s) => do
    let parts ← splitOptionalNetmask s true
    match parts with
    | [a, m] => .ok (.str a, .str m)
    | a :: _ => .ok (.str a, .int bits)
    | [] => .error (.indexError "list index out of range")
  | .one (.obj r) => do
    let s ← r
    let parts ← splitOptionalNetmask s false
    match parts with
    | [a, m] => .ok (.str a, .str m)
    | a :: _ => .ok (.str a, .int bits)
    | [] => .error (.indexError "list index out of range")
  | .tuple0 => .error (.indexError "tuple index out of range")
  | .tuple1 a => .ok (a, .int bits)
  | .tuple2 a m => .ok (a, m)
  | .tupleMany n => .error (.valueError s!"too many values to unpack (expected 2, got {n})")

/-- `IPv4Network(address, strict)` (`bits = 32`, :1499-1549) or `IPv6Network(address, strict)`
(`bits = 128`, :2298-2344) with the class's netmask cache `c`: split (:1534, :2329), the network address
(:1536, :2331), the mask (:1537, :2332), then the host bits (:1538-1544, :2333-2339): `ValueError('%s has host bits set')`
when strict, else the network address is rebuilt from the masked int, without a scope id. -/
def netInit (bits : Nat) (c : NetmaskCache) (a : NArg) (strict : Bool) : Py Net := do
  let (addr, mask) ← splitAddrPrefix bits a
  let (ip, sc) ← addrInit bits addr
  let p ← (makeNetmaskCached bits c mask).1
  let packed := ip
  if packed &&& ipIntFromPrefix bits p ≠ packed then
    if strict then throw (.valueError "~has host bits set")
    else return ⟨bits, packed &&& ipIntFromPrefix bits p, p, none⟩
  return ⟨bits, ip, p, sc.map String.ofList⟩

/-- `IPv4Interface(address)` (:1415-1421) or `IPv6Interface(address)` (:2209-2215): split, the
address (`IPvXAddress.__init__(self, addr)`), then `self.network = IPvXNetwork((addr, mask),
strict=False)` and its prefix length. Returns `_ip`, `_scope_id` and `_prefixlen`; the network is
`ifaceNet` of them (`Model`). -/
def ifaceInit (bits : Nat) (c : NetmaskCache) (a : NArg) : Py (Nat × Option (List Char) × Nat) := do
  let (addr, mask) ← splitAddrPrefix bits a
  let (ip, sc) ← addrInit bits addr
  let n ← netInit bits c (.tuple2 addr mask) false
  return (ip, sc, n.prefixlen)

/-- The exceptions the factories catch, `(AddressValueError, NetmaskValueError)` (:42, :71, :105);
the model has no subclasses of them. -/
def factoryCatches : PyExc → Bool
  | .named "AddressValueError" _ | .named "NetmaskValueError" _ => true
  | _ => false

/-- The factories' `ValueError(f'{address!r} does not appear to be an IPv4 or IPv6 {kind}')`. -/
def notAppear {α : Type} (r : Option String) (kind : String) : Py α :=
  .error (.valueError ((r.map (· ++ s!" does not appear to be an IPv4 or IPv6 {kind}")).getD
    s!"~does not appear to be an IPv4 or IPv6 {kind}"))

/-- `try IPv4 ... except: pass; try IPv6 ... except: pass; raise ValueError(...)`, the shape of all
three factories. -/
def tryBoth {α : Type} (v4 v6 : Py α) (rep : Py (Option String)) (kind : String) : Py α :=
  match v4 with
  | .ok x => .ok x
  | .error e =>
    if !factoryCatches e then .error e
    else match v6 with
      | .ok x => .ok x
      | .error e' =>
        if !factoryCatches e' then .error e'
        else do
          let r ← rep
          notAppear r kind

/-- `ip_address(address)`, :25-51: `(max_prefixlen, _ip, _scope_id)` of the address made. -/
def ipAddress (a : AObj) : Py (Nat × Nat × Option (List Char)) :=
  tryBoth ((addrInit 32 a).map fun (ip, sc) => (32, ip, sc)) ((addrInit 128 a).map fun (ip, sc) => (128, ip, sc))
    (reprAObj a) "address"

/-- `repr(address)` of a network or interface argument. -/
def reprNArg : NArg → Py (Option String)
  | .one a => reprAObj a
  | _ => .ok none

/-- `ip_network(address, strict)`, :54-80, with the IPv4 and IPv6 netmask caches. -/
def ipNetwork (c4 c6 : NetmaskCache) (a : NArg) (strict : Bool) : Py Net :=
  tryBoth (netInit 32 c4 a strict) (netInit 128 c6 a strict) (reprNArg a) "network"

/-- `ip_interface(address)`, :83-114: `(max_prefixlen, _ip, _scope_id, _prefixlen)`. -/
def ipInterface (c4 c6 : NetmaskCache) (a : NArg) : Py (Nat × Nat × Option (List Char) × Nat) :=
  tryBoth ((ifaceInit 32 c4 a).map fun (ip, sc, p) => (32, ip, sc, p))
    ((ifaceInit 128 c6 a).map fun (ip, sc, p) => (128, ip, sc, p)) (reprNArg a) "interface"

end PyLean.Ipaddress
