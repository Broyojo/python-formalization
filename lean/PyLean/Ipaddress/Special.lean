import PyLean.Ipaddress.Exploded
import PyLean.Ipaddress.Lookup
import PyLean.Ipaddress.Subnets

/-!
Special-purpose address flags, CPython 3.15.2 `Lib/ipaddress.py`: `IPv4Address.is_reserved`,
`is_private`, `is_global`, `is_multicast`, `is_unspecified`, `is_loopback`, `is_link_local`
(:1309-1400), the `IPv6Address` flags (:2037-2163), which look through `ipv4_mapped` first, the
network flags of `_BaseNetwork` (:1015-1120), `IPv4Network.is_global` (:1551-1563) and
`IPv6Network.is_site_local` (:2358-2371), over the tables `_IPv4Constants` (:1566-1601) and
`_IPv6Constants` (:2374-2418).

`self in net` is `_BaseNetwork.__contains__` (:731-741) on an address of `net`'s version, which
tests `other._ip & net.netmask._ip == net.network_address._ip` (`contains`). An `IPv4Interface` or
`IPv6Interface` is a subclass of its address class (:1413, :2207) and inherits these properties
(except the `is_unspecified` and `IPv6Interface.is_loopback` overrides, :1479-1481, :2273-2279), so
the address functions below are of `_ip` alone; the scope id plays no part. The `lru_cache` on
`is_private` and `is_global` (:1321, :1343, :2093, :1552) is keyed by `self` and only repeats an
earlier result for an equal object, whose `_ip` is the same.
-/

namespace PyLean.Ipaddress

open PyLean

/-- `IPv4Network('a/p')` of a table entry: no host bits, no scope id. -/
def n4 (a p : Nat) : Net := ⟨32, a, p, none⟩

/-- `IPv6Network('a/p')` of a table entry. -/
def n6 (a p : Nat) : Net := ⟨128, a, p, none⟩

/-- A 128-bit int from its eight hextets, high first. -/
def hx8 (a b c d e f g h : Nat) : Nat :=
  ((((((a * 65536 + b) * 65536 + c) * 65536 + d) * 65536 + e) * 65536 + f) * 65536 + g) * 65536 + h

/-! ## `_IPv4Constants`, ipaddress.py:1566-1601 -/

/-- `IPv4Network('169.254.0.0/16')`, :1567. -/
def v4LinkLocal : Net := n4 0xA9FE0000 16
/-- `IPv4Network('127.0.0.0/8')`, :1569. -/
def v4Loopback : Net := n4 0x7F000000 8
/-- `IPv4Network('224.0.0.0/4')`, :1571. -/
def v4Multicast : Net := n4 0xE0000000 4
/-- `IPv4Network('100.64.0.0/10')`, :1573. -/
def v4Public : Net := n4 0x64400000 10
/-- `_private_networks`, :1577-1592, in order. -/
def v4PrivateNets : List Net :=
  [n4 0x00000000 8,   -- 0.0.0.0/8
   n4 0x0A000000 8,   -- 10.0.0.0/8
   n4 0x7F000000 8,   -- 127.0.0.0/8
   n4 0xA9FE0000 16,  -- 169.254.0.0/16
   n4 0xAC100000 12,  -- 172.16.0.0/12
   n4 0xC0000000 24,  -- 192.0.0.0/24
   n4 0xC00000AA 31,  -- 192.0.0.170/31
   n4 0xC0000200 24,  -- 192.0.2.0/24
   n4 0xC0A80000 16,  -- 192.168.0.0/16
   n4 0xC6120000 15,  -- 198.18.0.0/15
   n4 0xC6336400 24,  -- 198.51.100.0/24
   n4 0xCB007100 24,  -- 203.0.113.0/24
   n4 0xF0000000 4,   -- 240.0.0.0/4
   n4 0xFFFFFFFF 32]  -- 255.255.255.255/32
/-- `_private_networks_exceptions`, :1594-1597: `192.0.0.9/32`, `192.0.0.10/32`. -/
def v4PrivateExc : List Net := [n4 0xC0000009 32, n4 0xC000000A 32]
/-- `IPv4Network('240.0.0.0/4')`, :1599. -/
def v4Reserved : Net := n4 0xF0000000 4

/-! ## `IPv4Address` flags -/

/-- `IPv4Address.is_reserved`, :1309-1318: `self in self._constants._reserved_network`. -/
def isReserved4 (ip : Nat) : Bool := contains v4Reserved ip

/-- `IPv4Address.is_private`, :1320-1340: in some private network and in no exception. -/
def isPrivate4 (ip : Nat) : Bool :=
  v4PrivateNets.any (fun net => contains net ip) && v4PrivateExc.all (fun net => !contains net ip)

/-- `IPv4Address.is_global`, :1342-1358: `self not in _public_network and not self.is_private`. -/
def isGlobal4 (ip : Nat) : Bool := !contains v4Public ip && !isPrivate4 ip

/-- `IPv4Address.is_multicast`, :1360-1369. -/
def isMulticast4 (ip : Nat) : Bool := contains v4Multicast ip

/-- `IPv4Address.is_unspecified`, :1371-1380: `self == IPv4Address('0.0.0.0')` (:1601), which
`_BaseAddress.__eq__` (:569-574) decides on `_ip` (an `IPv4Interface` overrides this property). -/
def isUnspecified4 (ip : Nat) : Bool := addrEq 32 ip none 0 none

/-- `IPv4Address.is_loopback`, :1382-1390. -/
def isLoopback4 (ip : Nat) : Bool := contains v4Loopback ip

/-- `IPv4Address.is_link_local`, :1392-1400. -/
def isLinkLocal4 (ip : Nat) : Bool := contains v4LinkLocal ip

/-! ## `_IPv6Constants`, ipaddress.py:2374-2418 -/

/-- `IPv6Network('fe80::/10')`, :2376. -/
def v6LinkLocal : Net := n6 (hx8 0xfe80 0 0 0 0 0 0 0) 10
/-- `IPv6Network('ff00::/8')`, :2378. -/
def v6Multicast : Net := n6 (hx8 0xff00 0 0 0 0 0 0 0) 8
/-- `_private_networks`, :2382-2396, in order. -/
def v6PrivateNets : List Net :=
  [n6 (hx8 0 0 0 0 0 0 0 1) 128,            -- ::1/128
   n6 0 128,                                  -- ::/128
   n6 (hx8 0 0 0 0 0 0xffff 0 0) 96,         -- ::ffff:0:0/96
   n6 (hx8 0x64 0xff9b 1 0 0 0 0 0) 48,      -- 64:ff9b:1::/48
   n6 (hx8 0x100 0 0 0 0 0 0 0) 64,          -- 100::/64
   n6 (hx8 0x2001 0 0 0 0 0 0 0) 23,         -- 2001::/23
   n6 (hx8 0x2001 0xdb8 0 0 0 0 0 0) 32,     -- 2001:db8::/32
   n6 (hx8 0x2002 0 0 0 0 0 0 0) 16,         -- 2002::/16
   n6 (hx8 0x3fff 0 0 0 0 0 0 0) 20,         -- 3fff::/20
   n6 (hx8 0xfc00 0 0 0 0 0 0 0) 7,          -- fc00::/7
   n6 (hx8 0xfe80 0 0 0 0 0 0 0) 10]         -- fe80::/10
/-- `_private_networks_exceptions`, :2398-2405. -/
def v6PrivateExc : List Net :=
  [n6 (hx8 0x2001 1 0 0 0 0 0 1) 128,       -- 2001:1::1/128
   n6 (hx8 0x2001 1 0 0 0 0 0 2) 128,       -- 2001:1::2/128
   n6 (hx8 0x2001 3 0 0 0 0 0 0) 32,        -- 2001:3::/32
   n6 (hx8 0x2001 4 0x112 0 0 0 0 0) 48,    -- 2001:4:112::/48
   n6 (hx8 0x2001 0x20 0 0 0 0 0 0) 28,     -- 2001:20::/28
   n6 (hx8 0x2001 0x30 0 0 0 0 0 0) 28]     -- 2001:30::/28
/-- `_reserved_networks`, :2407-2416, in order. -/
def v6ReservedNets : List Net :=
  [n6 0 8, n6 (hx8 0x100 0 0 0 0 0 0 0) 8,
   n6 (hx8 0x200 0 0 0 0 0 0 0) 7, n6 (hx8 0x400 0 0 0 0 0 0 0) 6,
   n6 (hx8 0x800 0 0 0 0 0 0 0) 5, n6 (hx8 0x1000 0 0 0 0 0 0 0) 4,
   n6 (hx8 0x4000 0 0 0 0 0 0 0) 3, n6 (hx8 0x6000 0 0 0 0 0 0 0) 3,
   n6 (hx8 0x8000 0 0 0 0 0 0 0) 3, n6 (hx8 0xA000 0 0 0 0 0 0 0) 3,
   n6 (hx8 0xC000 0 0 0 0 0 0 0) 3, n6 (hx8 0xE000 0 0 0 0 0 0 0) 4,
   n6 (hx8 0xF000 0 0 0 0 0 0 0) 5, n6 (hx8 0xF800 0 0 0 0 0 0 0) 6,
   n6 (hx8 0xFE00 0 0 0 0 0 0 0) 9]
/-- `IPv6Network('fec0::/10')`, :2418. -/
def v6SiteLocal : Net := n6 (hx8 0xfec0 0 0 0 0 0 0 0) 10

/-! ## `IPv6Address` flags

Each but `is_site_local` reads `self.ipv4_mapped` first (:2165-2176, `ipv4Mapped`) and, for an
IPv4-mapped address, returns the IPv4 address's flag. -/

/-- `IPv6Address.is_multicast`, :2037-2049. -/
def isMulticast6 (ip : Nat) : Bool :=
  match ipv4Mapped ip with
  | some v4 => isMulticast4 v4
  | none => contains v6Multicast ip

/-- `IPv6Address.is_reserved`, :2051-2063: `any(self in x for x in _reserved_networks)`. -/
def isReserved6 (ip : Nat) : Bool :=
  match ipv4Mapped ip with
  | some v4 => isReserved4 v4
  | none => v6ReservedNets.any (fun net => contains net ip)

/-- `IPv6Address.is_link_local`, :2065-2076. -/
def isLinkLocal6 (ip : Nat) : Bool :=
  match ipv4Mapped ip with
  | some v4 => isLinkLocal4 v4
  | none => contains v6LinkLocal ip

/-- `IPv6Address.is_site_local`, :2078-2090: no `ipv4_mapped` step. -/
def isSiteLocal6 (ip : Nat) : Bool := contains v6SiteLocal ip

/-- `IPv6Address.is_private`, :2092-2115. -/
def isPrivate6 (ip : Nat) : Bool :=
  match ipv4Mapped ip with
  | some v4 => isPrivate4 v4
  | none => v6PrivateNets.any (fun net => contains net ip) && v6PrivateExc.all (fun net => !contains net ip)

/-- `IPv6Address.is_global`, :2117-2135: the IPv4 address's `is_global`, else `not self.is_private`. -/
def isGlobal6 (ip : Nat) : Bool :=
  match ipv4Mapped ip with
  | some v4 => isGlobal4 v4
  | none => !isPrivate6 ip

/-- `IPv6Address.is_unspecified`, :2137-2149. -/
def isUnspecified6 (ip : Nat) : Bool :=
  match ipv4Mapped ip with
  | some v4 => isUnspecified4 v4
  | none => ip == 0

/-- `IPv6Address.is_loopback`, :2151-2163. -/
def isLoopback6 (ip : Nat) : Bool :=
  match ipv4Mapped ip with
  | some v4 => isLoopback4 v4
  | none => ip == 1

/-! ## Network flags

`self.network_address` and `self.broadcast_address` are addresses of the network's class
(`_address_class`), so `.is_x` is the flag of that family; `bits` picks it. -/

/-- The flag of an address of the family with `max_prefixlen` `bits`. -/
def byFamily (f4 f6 : Nat → Bool) (bits ip : Nat) : Bool := if bits = 128 then f6 ip else f4 ip

/-- `_BaseNetwork.is_multicast`, :1015-1025. -/
def netIsMulticast (n : Net) : Bool :=
  byFamily isMulticast4 isMulticast6 n.bits n.addr && byFamily isMulticast4 isMulticast6 n.bits n.broadcast

/-- `_BaseNetwork.is_reserved`, :1047-1057. -/
def netIsReserved (n : Net) : Bool :=
  byFamily isReserved4 isReserved6 n.bits n.addr && byFamily isReserved4 isReserved6 n.bits n.broadcast

/-- `_BaseNetwork.is_link_local`, :1059-1068. -/
def netIsLinkLocal (n : Net) : Bool :=
  byFamily isLinkLocal4 isLinkLocal6 n.bits n.addr && byFamily isLinkLocal4 isLinkLocal6 n.bits n.broadcast

/-- `_BaseNetwork.is_loopback`, :1110-1120. -/
def netIsLoopback (n : Net) : Bool :=
  byFamily isLoopback4 isLoopback6 n.bits n.addr && byFamily isLoopback4 isLoopback6 n.bits n.broadcast

/-- `IPv6Network.is_site_local`, :2358-2371. -/
def netIsSiteLocal6 (n : Net) : Bool := isSiteLocal6 n.addr && isSiteLocal6 n.broadcast

/-- `_constants._private_networks` and `_private_networks_exceptions` of the family. -/
def privTables (bits : Nat) : List Net × List Net :=
  if bits = 128 then (v6PrivateNets, v6PrivateExc) else (v4PrivateNets, v4PrivateExc)

/-- `_BaseNetwork.is_private`, :1070-1085: one private network holds both ends, and no exception
holds either. It tests membership in the tables directly, not the address's `is_private`, so it
never looks through `ipv4_mapped`. -/
def netIsPrivate (n : Net) : Bool :=
  (privTables n.bits).1.any (fun p => contains p n.addr && contains p n.broadcast) &&
    (privTables n.bits).2.all (fun e => !contains e n.addr && !contains e n.broadcast)

/-- `_BaseNetwork.is_global`, :1087-1096 (what `IPv6Network` uses): `not self.is_private`. -/
def netIsGlobal (n : Net) : Bool := !netIsPrivate n

/-- `IPv4Network.is_global`, :1551-1563: not both ends in `100.64.0.0/10`, and not private. -/
def netIsGlobal4 (n : Net) : Bool :=
  !(contains v4Public n.addr && contains v4Public n.broadcast) && !netIsPrivate n

end PyLean.Ipaddress
