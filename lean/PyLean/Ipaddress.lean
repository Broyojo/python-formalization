import PyLean.Registry
import PyLean.Ipaddress.Model
import PyLean.Ipaddress.Spec
import PyLean.Ipaddress.Validation
import PyLean.Ipaddress.Lookup
import PyLean.Ipaddress.Summarize
import PyLean.Ipaddress.Subnets
import PyLean.Ipaddress.Exploded
import PyLean.Ipaddress.Parse4Props
import PyLean.Ipaddress.Hosts
import PyLean.Ipaddress.Mask4
import PyLean.Ipaddress.Parse6Props
import PyLean.Ipaddress.Parse6Spec
import PyLean.Ipaddress.Parse6Errors
import PyLean.Ipaddress.Compress6
import PyLean.Ipaddress.Iface
import PyLean.Ipaddress.SpecialNet
import PyLean.Ipaddress.FactoryTop
import PyLean.Ipaddress.FactoryDispatch
import PyLean.Ipaddress.Arith
import PyLean.Ipaddress.Embedded
import PyLean.Ipaddress.Compare
import PyLean.Ipaddress.AddrOps
import PyLean.Ipaddress.Text
import PyLean.Ipaddress.ParseChars
import PyLean.Ipaddress.Reduce
import PyLean.Ipaddress.ReprText
import PyLean.Ipaddress.IfaceExtra
import PyLean.Ipaddress.Hash
import PyLean.Ipaddress.SummarizeGen
import PyLean.Ipaddress.FormatProps
import PyLean.Ipaddress.CollapseProps
import PyLean.Ipaddress.CollapseCover
import PyLean.Ipaddress.CollapseMixedProofs
import PyLean.Ipaddress.CollapseTotal
import PyLean.Ipaddress.Mend

/-!
`Lib/ipaddress.py`, CPython 3.15.2. The model covers the integer core of networks and their
operations on addresses, networks and other objects (`Operand`), `exploded` of IPv6 objects,
`is_unspecified` of interfaces, masks, and IPv4 and IPv6 text: parsing, refusals, formatting and
the address constructors.
-/

namespace PyLean.Ipaddress

open PyLean.Registry

/-- `_ip_int_from_prefix`, ipaddress.py:424-434, docstring "Turn the prefix length into a bitwise
netmask": for a prefix length `p <= max_prefixlen` (the documented argument) the netmask is `p`
ones followed by `max_prefixlen - p` zeros. -/
def IpIntFromPrefixSpec : Prop :=
  ∀ bits p : Nat, p ≤ bits → ipIntFromPrefix bits p = (2 ^ p - 1) <<< (bits - p)

theorem ipIntFromPrefixSpec_proven : IpIntFromPrefixSpec := ipIntFromPrefix_eq

def entries : List Entry := [
  { id := "ipaddress-net-order", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.__lt__", "_BaseNetwork.__eq__", "_BaseNetwork.compare_networks"]
    statement := "For every network s. Against a network n of its version: a lower network address gives s < n True, s == n False, compare_networks -1; a higher one False, False, 1; the same address with another scope id (IPv6) False, False, 1; the same address and scope id: a lower netmask True, False, -1, a higher one False, False, 1, the same False, True, 0. Against a network of the other version: < raises TypeError, == is False, compare_networks raises TypeError. Against an address or interface: < is NotImplemented; == is NotImplemented for its version and False for the other; compare_networks raises AttributeError for 'network_address' and TypeError. Against any other object, one without a version attribute: NotImplemented twice, and AttributeError for 'version'."
    source := "docstring of compare_networks; Lib/ipaddress.py:708-718, :720-726, :863-909"
    status := .proven, prop := ``Mend.NetOrder, thm := some ``Mend.netOrder_proven
    notes := "Method level: NotImplemented is the value returned. An object that only looks like a network (it has a version of its own) is not covered. The two TypeErrors embed str() of the operands and are compared by class. Wrong functions refuted (7): the higher address first, no netmask in <, the longer prefix first, == without the netmask, == without the scope id, compare_networks with the signs exchanged, 0 for another scope id. Difftest: ipaddress_diff.py fns net_lt, net_eq, compare_networks." },
  { id := "ipaddress-format-specs", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseAddress.__format__"]
    statement := "format(obj, spec) for every address and interface of either version: '' gives str(self); a spec that ends in 's' gives format(str(self), spec); the sixteen specs made of an optional '#', then an optional '_', then one of x, b, n, X give the zero-padded digits of int(self) (max_prefixlen binary digits for b and IPv4's n, max_prefixlen / 4 hexadecimal digits for x, X and IPv6's n), in groups of four with '_', after 0b or 0x with '#', in upper case with the prefix for X; every other spec raises TypeError('unsupported format string passed to <class name>.__format__')."
    source := "docstring of __format__; Lib/ipaddress.py:613-660"
    status := .proven, prop := ``Mend.Format, thm := some ``Mend.format_proven
    notes := "Limit: specs without lone surrogates in the last clause. Wrong functions refuted (6): a pattern that never matches, X not read, '#' dropped, 'xx' read (no fullmatch), '_#x' read, 'd' read. Difftest: ipaddress_diff.py fn format." },
  { id := "ipaddress-ip-address-catches", pyFile := "Lib/ipaddress.py"
    pyFns := ["ip_address"]
    statement := "ip_address(a) for every argument (int, str, bytes, an object whose str() returns or raises): IPv4Address(a) if that succeeds; if it raises anything but AddressValueError or NetmaskValueError, that exception; otherwise the same with IPv6Address(a); if both are caught, ValueError('<repr of a> does not appear to be an IPv4 or IPv6 address'), or what repr(a) raises."
    source := "docstring of ip_address; Lib/ipaddress.py:25-51"
    status := .proven, prop := ``Mend.IpAddress, thm := some ``Mend.ipAddress_proven
    notes := "The two constructors have entries of their own; ipaddress-ip-address gives the results by kind of argument. The default repr of an object is not modelled: its text is compared by the rest of the message. Wrong functions refuted (4): every exception caught, none caught, IPv6 first, ip_network's text. Difftest: ipaddress_diff.py fn factory." },
  { id := "ipaddress-subnets-validation", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.subnets"]
    statement := "subnets raises ValueError for new_prefix shorter than the current prefix, for both arguments set, and for a negative or too-large prefixlen_diff."
    source := "subnets docstring, Lib/ipaddress.py:940-946", status := .refuted
    prop := ``SubnetsRejectsInvalidArgs, thm := some ``subnetsRejectsInvalidArgs_refuted
    bug := some "ipaddress-subnets-host-network-skips-validation"
    notes := "A /32 or /128 network yields itself before any argument is checked." },
  { id := "ipaddress-subnets-args", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.subnets"]
    statement := "A network of one address yields itself (scope id included) for any arguments; otherwise new_prefix shorter than the prefix, new_prefix with prefixlen_diff != 1, a negative prefixlen_diff and a new prefix past max_prefixlen raise ValueError with the source's messages, and new_prefix=k equals prefixlen_diff=k-prefixlen."
    source := "subnets docstring, Lib/ipaddress.py:922-946; code :947-972", status := .proven
    prop := ``SubnetsArgs, thm := some ``subnetsArgs_proven
    notes := "With ipaddress-subnets-partition (valid prefixlen_diff) every argument is covered." },
  { id := "ipaddress-supernet-validation", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.supernet"]
    statement := "supernet raises ValueError for new_prefix longer than the current prefix, for both arguments set, and when prefixlen - prefixlen_diff < 0."
    source := "supernet docstring, Lib/ipaddress.py:987-994", status := .refuted
    prop := ``SupernetRejectsInvalidArgs, thm := some ``supernetRejectsInvalidArgs_refuted
    bug := some "ipaddress-supernet-zero-prefix-skips-validation"
    notes := "A /0 network returns itself before any argument is checked." },
  { id := "ipaddress-supernet-args", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.supernet"]
    statement := "A /0 network returns itself (scope id included) for any arguments; otherwise new_prefix longer than the prefix and new_prefix with prefixlen_diff != 1 raise ValueError, new_prefix=k equals prefixlen_diff=prefixlen-k, a prefixlen_diff past the prefix raises ValueError naming both, and a negative one raises ValueError('negative shift count')."
    source := "supernet docstring, Lib/ipaddress.py:975-994; code :995-1013", status := .proven
    prop := ``SupernetArgs, thm := some ``supernetArgs_proven
    notes := "With ipaddress-supernet-contains (0 <= prefixlen_diff <= prefixlen) every argument is covered." },
  { id := "ipaddress-getitem-sequence", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.__getitem__"]
    statement := "net[i] returns addr + i mod size for -size <= i < size and raises IndexError otherwise."
    source := "invariant: sequence indexing", status := .proven
    prop := ``GetitemSequence, thm := some ``getitemSequence_proven },
  { id := "ipaddress-contains-mem", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.__contains__"]
    statement := "address in net, and interface in net (by its address alone), holds exactly for the addresses of the block, whatever either scope id; an address or interface of the other version and any network are not in it; an object without version raises AttributeError."
    source := "invariant; comment at Lib/ipaddress.py:732", status := .proven
    prop := ``ContainsMem, thm := some ``containsMem_proven },
  { id := "ipaddress-overlaps-share", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.overlaps", "_BaseNetwork.__contains__"]
    statement := "a.overlaps(b) holds exactly when the blocks share an address for b of the same version, is False for b of the other version, and raises TypeError for an address, an interface or a non-container."
    source := "overlaps docstring, Lib/ipaddress.py:744", status := .proven
    prop := ``OverlapsShareAddress, thm := some ``overlapsShareAddress_proven },
  { id := "ipaddress-subnet-of-mem", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.subnet_of", "_BaseNetwork._is_subnet_of"]
    statement := "For a network b of the same version, a.subnet_of(b) holds exactly when every address of a is in b and, for IPv6 networks with the same network address, their scope ids are equal (the <= of :1033 is total_ordering's < or ==, and only == reads the scope id); another version, an address, an interface or an object without version raise TypeError."
    source := "subnet_of docstring, Lib/ipaddress.py:1040; code :1028-1037; IPv6Address.__eq__ :2009-2015", status := .proven
    prop := ``SubnetOfMem, thm := some ``subnetOfMem_proven
    notes := "Net carries the network address's scope id. The docstring's reading without the scope condition is ipaddress-subnet-of-scope-blind, refuted. supernet_of, which passes its argument as a, is ipaddress-supernet-of-mem." },
  { id := "ipaddress-supernet-of-mem", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.supernet_of", "_BaseNetwork._is_subnet_of"]
    statement := "a.supernet_of(o) runs _is_subnet_of(o, a) with o first: for a network o of the same version it equals o.subnet_of(a), True exactly when every address of o is in a and, for IPv6 networks with the same network address, their scope ids are equal; o of another version (network, address or interface) raises TypeError('... are not of the same version'); an address or interface of the same version (no network_address) and an object without version raise TypeError('Unable to test subnet containment between ...') through the caught AttributeError."
    source := "supernet_of docstring, Lib/ipaddress.py:1044; code :1028-1037, :1043-1045", status := .proven
    prop := ``SupernetOfMem, thm := some ``supernetOfMem_proven
    notes := "isSubnetOf takes two Operands (the first was a Net before). Difftest fn supernet_of (networks, addresses, interfaces of both versions, ints, None)." },
  { id := "ipaddress-subnet-of-scope-blind", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.subnet_of", "_BaseNetwork._is_subnet_of"]
    statement := "A network all of whose addresses are in a network b of the same version is a subnet of b, whatever the scope ids."
    source := "subnet_of docstring, Lib/ipaddress.py:1040, read on addresses", status := .refuted
    prop := ``SubnetOfScopeBlind, thm := some ``subnetOfScopeBlind_refuted
    bug := some "ipaddress-scoped-address-ordering"
    notes := "IPv6Network('fe80::%1/64').subnet_of(IPv6Network('fe80::/10')) is False; IPv6Network('fe80:0:0:1::%1/64') is a subnet of it. Upstream gh-151769 (open)." },
  { id := "ipaddress-summarize-generator", pyFile := "Lib/ipaddress.py"
    pyFns := ["summarize_address_range", "_count_righthand_zero_bits"]
    statement := "For every two operands (addresses, interfaces, networks of either version and any scope id, other objects) the call returns a generator whose first next() raises TypeError('first and last must be IP addresses, not networks') unless both are addresses or interfaces, else TypeError('<str(first)> and <str(last)> are not of the same version') for two versions (any mix, IPv4Interface with IPv6Address included), else ValueError('last IP address must be greater than first') when first > last (two addresses: by _ip, equal ints with different IPv6 scope ids too; interface first, address last: always; address first, interface last: never; two interfaces: unless first precedes or equals last by network address, scope id, prefix length, address), each with nothing yielded; otherwise it yields the valid unscoped networks of the greedy summary of int(first)..int(last) (empty when int(first) > int(last)) and ends."
    source := "summarize_address_range docstring and doctest, Lib/ipaddress.py:198-221; code :223-249", status := .proven
    prop := ``SummarizeGenSpec, thm := some ``summarizeGenSpec_proven
    notes := "summarizeGen drains the generator (Run: yields, then how it ended). greedy_unique: Greedy admits one list. Difftest fn summarize (addresses and interfaces of both versions, scoped IPv6 ones, networks, ints; exceptions marked @next when raised by the first next())." },
  { id := "ipaddress-summarize-scope-blind", pyFile := "Lib/ipaddress.py"
    pyFns := ["summarize_address_range"]
    statement := "For addresses of one version with int(first) <= int(last), summarize_address_range returns, whatever the scope ids (the loop reads only _ip)."
    source := "summarize_address_range docstring, Lib/ipaddress.py:198-221", status := .refuted
    prop := ``SummarizeScopeBlind, thm := some ``summarizeScopeBlind_refuted
    bug := some "ipaddress-scoped-address-ordering"
    notes := "summarize_address_range(IPv6Address('::1%a'), IPv6Address('::1')) raises ValueError: both ::1%a > ::1 and ::1 > ::1%a are True. Upstream gh-151769 (open)." },
  { id := "ipaddress-crzb-exact", pyFile := "Lib/ipaddress.py"
    pyFns := ["_count_righthand_zero_bits"]
    statement := "_count_righthand_zero_bits(n, bits) is bits for 0 and otherwise the number of trailing zero bits of n, capped at bits."
    source := "_count_righthand_zero_bits docstring, Lib/ipaddress.py:182-191", status := .proven
    prop := ``CrzbExact, thm := some ``crzbExact_proven },
  { id := "ipaddress-subnets-partition", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.subnets"]
    statement := "For a valid prefixlen_diff, subnets returns 2^diff valid networks of the new prefix, with no scope id, that tile the network in order."
    source := "subnets docstring, Lib/ipaddress.py:922-946; code :967-972", status := .proven
    prop := ``SubnetsPartition, thm := some ``subnetsPartition_proven },
  { id := "ipaddress-supernet-contains", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.supernet"]
    statement := "For 0 <= diff <= prefixlen, supernet returns a valid network of prefix prefixlen - diff, with no scope id, holding every address of self."
    source := "supernet docstring, Lib/ipaddress.py:975-994; code :1010-1013", status := .proven
    prop := ``SupernetContains, thm := some ``supernetContains_proven
    notes := "Containment is stated on addresses: for a scoped self whose network address is the supernet's, self.subnet_of(self.supernet()) is False (ipaddress-subnet-of-scope-blind)." },
  { id := "ipaddress-address-exclude-partition", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.address_exclude", "_BaseNetwork.subnets", "_BaseNetwork.subnet_of",
      "_BaseNetwork._is_subnet_of"]
    statement := "For a network o of the same version with no scope id that o.subnet_of(s) accepts (s may have one), address_exclude yields, for each prefix length from s.prefixlen+1 to o.prefixlen in that order, the block of that length next to the one holding o, and these cover s minus o once; an o that subnet_of refuses raises ValueError; another version, an address or an object without version raise TypeError or AttributeError."
    source := "address_exclude docstring, Lib/ipaddress.py:789-822, and its doctest in Doc/library/ipaddress.rst; code :824-861", status := .proven
    prop := ``AddressExcludePartition, thm := some ``addressExcludePartition_proven
    notes := "The docstring's example lists the blocks in ascending order; the code and the rst doctest yield them largest first, which is what is stated. A scoped o is ipaddress-address-exclude-total, refuted." },
  { id := "ipaddress-address-exclude-total", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.address_exclude", "_BaseNetwork.subnets", "_BaseNetwork.subnet_of",
      "_BaseNetwork._is_subnet_of"]
    statement := "For every network o of the same version that o.subnet_of(s) accepts, list(s.address_exclude(o)) returns."
    source := "address_exclude docstring, Lib/ipaddress.py:813-822 (Returns, Raises)", status := .refuted
    prop := ``AddressExcludeTotal, thm := some ``addressExcludeTotal_refuted
    bug := some "ipaddress-address-exclude-scoped-assertion"
    notes := "IPv6Network('fe80::%a/126').address_exclude(IPv6Network('fe80::%a/128')) raises AssertionError: the halves subnets() builds have no scope id, so none equals o. Duplicate of gh-158727 (closed, not planned)." },
  { id := "ipaddress-address-exclude-scoped", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.address_exclude", "_BaseNetwork.subnets", "_BaseNetwork.subnet_of",
      "_BaseNetwork._is_subnet_of"]
    statement := "For IPv6 networks s and o, o with a scope id and accepted by o.subnet_of(s), list(s.address_exclude(o)) is [] when o == s and raises AssertionError otherwise."
    source := "Lib/ipaddress.py:831-852 (the scoped case AddressExcludePartition sets aside)", status := .proven
    prop := ``AddressExcludeScoped, thm := some ``addressExcludeScoped_proven
    notes := "With ipaddress-address-exclude-partition (unscoped o) every network o is covered; this is the behaviour behind gh-158727." },
  { id := "ipaddress-exploded-total", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseV6._explode_shorthand_ip_string"]
    statement := "exploded succeeds on every IPv6 address, interface and network the constructors accept."
    source := "exploded, Lib/ipaddress.py:386-389: a property with no failure mode, as compressed and str()", status := .refuted
    prop := ``ExplodedTotal, thm := some ``explodedTotal_refuted
    bug := some "ipaddress-exploded-scoped-network-raises"
    notes := "gh-88178 fixed IPv6Address and IPv6Interface in 3.15; IPv6Network still re-parses str(network_address), scope id included." },
  { id := "ipaddress-exploded-keeps-suffix", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address._explode_shorthand_ip_string", "_BaseV6._explode_shorthand_ip_string"]
    statement := "exploded of an IPv6 interface ends in /prefixlen, and of a scoped IPv6 address in %scope, as compressed does."
    source := "invariant: exploded and compressed are two spellings of one object", status := .refuted
    prop := ``ExplodedKeepsSuffix, thm := some ``explodedKeepsSuffix_refuted
    bug := some "ipaddress-exploded-ipv4-mapped-truncates"
    notes := "IPv6Address._explode_shorthand_ip_string keeps 30 characters of the base result, which cuts off everything after the sixth group." },
  { id := "ipaddress-exploded-by-case", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address._explode_shorthand_ip_string", "_BaseV6._explode_shorthand_ip_string",
      "_BaseV6._ip_int_from_string", "_BaseV6._string_from_ip_int", "IPv6Address.__str__"]
    statement := "For every 128-bit address, exploded of an unscoped network and of any address or interface outside ::ffff:0:0/96 is the eight hextets with the prefix and scope id; of an IPv4-mapped address or interface it is the first 30 characters of that and a dotted quad."
    source := "Lib/ipaddress.py:1861-1884, :1961-1966", status := .proven
    prop := ``ExplodedByCase, thm := some ``explodedByCase_proven
    notes := "The re-parse of :1875 is modelled (ipIntFromString6). The two refuted entries above are the cases this one sets aside or describes as they are." },
  { id := "ipaddress-exploded-hextets", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseV6._explode_shorthand_ip_string"]
    statement := "For every 128-bit ip, the eight hextets exploded prints, read as a base-65536 number, are ip."
    source := "invariant: exploded names the same address", status := .proven
    prop := ``HextetsRecompose, thm := some ``hextetsRecompose_proven },
  { id := "ipaddress-iface-unspecified", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Interface.is_unspecified", "IPv6Interface.is_unspecified"]
    statement := "An IPv4 or IPv6 interface is unspecified exactly when its address is zero and its prefix is the full length."
    source := "Lib/ipaddress.py:1479-1481, :2273-2275; _BaseNetwork.is_unspecified docstring, :1099-1106", status := .proven
    prop := ``IfaceUnspecified, thm := some ``ifaceUnspecified_proven },
  { id := "ipaddress-v4-text-roundtrip", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Address.__init__", "_BaseV4._ip_int_from_string", "_BaseV4._parse_octet",
      "_BaseV4._string_from_ip_int", "_BaseAddress.__str__"]
    statement := "For every n in [0, 2**32), IPv4Address(str(IPv4Address(n))) stores n."
    source := "docs: IPv4Address(int(IPv4Address('192.0.2.1'))) == IPv4Address('192.0.2.1'); invariant: str round-trips", status := .proven
    prop := ``V4RoundTrip, thm := some ``v4RoundTrip_proven
    notes := "Difftest fn v4init (strings, ints, bytes, exact messages)." },
  { id := "ipaddress-v4-text-canonical", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Address.__init__", "_BaseV4._ip_int_from_string", "_BaseV4._parse_octet",
      "_BaseV4._string_from_ip_int", "_BaseAddress.__str__"]
    statement := "For every string s that IPv4Address accepts, the address is below 2**32 and str of it is s: the parser accepts exactly one spelling per address."
    source := "ipaddress.py:1229-1230, leading zeros rejected 'as strict as glibc's inet_pton()' (bpo-36384)", status := .proven
    prop := ``V4Canonical, thm := some ``v4Canonical_proven
    notes := "Smoke-tested on 300k random strings over digits, dots, spaces, signs and non-ASCII digits." },
  { id := "ipaddress-v4-str-refusals", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Address.__init__", "_BaseV4._ip_int_from_string", "_BaseV4._parse_octet"]
    statement := "IPv4Address(s) for a str s stores an int or raises AddressValueError, never another class, with the message of the first failed check: '/', empty, not four parts, then the first octet _parse_octet refuses ('<message> in <repr>')."
    source := "IPv4Address docstring Raises, Lib/ipaddress.py:1281-1282; ip_address relies on the class, :41-49", status := .proven
    prop := ``V4StrRefusals, thm := some ``v4StrRefusals_proven },
  { id := "ipaddress-v4-ip-int-from-string", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseV4._ip_int_from_string", "_BaseV4._parse_octet"]
    statement := "For every str s, '/' included, _BaseV4._ip_int_from_string(s) returns n exactly when _string_from_ip_int(n) is s, so every string holding '/' (such as the tuple mask '255.0.0.0/8') is refused; every refusal is AddressValueError with the message of the first failed check: empty, not four parts, then the first octet _parse_octet refuses ('<message> in <repr>')."
    source := "_ip_int_from_string docstring Raises, Lib/ipaddress.py:1189-1190; _prefix_from_ip_string passes mask strings to it directly, :505-508", status := .proven
    prop := ``V4IpIntFromString, thm := some ``v4IpIntFromString_proven
    notes := "Difftest fns v4_ip_int (strings with '/') and tuple_mask4 (IPv4Network((addr, mask)) with str masks holding '/')." },
  { id := "ipaddress-v4-string-from-ip-int", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseV4._string_from_ip_int"]
    statement := "For every int n, _BaseV4._string_from_ip_int(n) raises OverflowError(\"can't convert negative int to unsigned\") for n < 0 and OverflowError('int too big to convert') for n >= 2**32, and otherwise returns the one string s that _ip_int_from_string reads back as n."
    source := "_string_from_ip_int docstring, Lib/ipaddress.py:1243-1250 ('Turns a 32-bit integer into dotted decimal notation'); code :1252; int.to_bytes, Objects/longobject.c:1108-1254", status := .proven
    prop := ``StringFromIpInt4Spec, thm := some ``stringFromIpInt4Spec_proven
    notes := "Difftest fn v4_string_from_ip_int (ints around 0 and 2**32, huge and negative ones)." },
  { id := "ipaddress-v4-parse-octet", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseV4._parse_octet"]
    statement := "_parse_octet refuses the empty string, a non-ASCII-digit character, more than three digits, a leading zero and a value above 255, in that order, and reads every other string as its decimal value."
    source := "_parse_octet docstring, Lib/ipaddress.py:1207-1218; code :1219-1239", status := .proven
    prop := ``ParseOctetSpec, thm := some ``parseOctetSpec_proven },
  { id := "ipaddress-v4-init-int-bytes", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Address.__init__", "_IPAddressBase._check_int_address", "_IPAddressBase._check_packed_address"]
    statement := "IPv4Address(int) accepts exactly [0, 2**32) and stores the int, otherwise AddressValueError naming the int and the bound; four big-endian bytes give the int back, any other length raises AddressValueError with the bytes' repr and both lengths."
    source := "IPv4Address docstring, ipaddress.py:1271-1284; _check_int_address and _check_packed_address", status := .proven
    prop := ``V4InitIntBytes, thm := some ``v4InitIntBytes_proven },
  { id := "ipaddress-v6-init-int-bytes", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address.__init__", "_IPAddressBase._check_int_address", "_IPAddressBase._check_packed_address"]
    statement := "IPv6Address(int) accepts exactly [0, 2**128) and stores the int with no scope id, otherwise AddressValueError naming the int and the bound; sixteen bytes are read big-endian, so n.to_bytes(16, 'big') gives n back, and any other length raises AddressValueError with the bytes' repr and both lengths."
    source := "IPv6Address docstring, ipaddress.py:1924-1935; code :1939-1950", status := .proven
    prop := ``V6InitIntBytes, thm := some ``v6InitIntBytes_proven },
  { id := "ipaddress-hosts-doc", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.hosts", "IPv6Network.hosts", "_BaseNetwork.__iter__", "_BaseNetwork.num_addresses",
      "_BaseNetwork.broadcast_address"]
    statement := "For every valid IPv4 or IPv6 network, list(net) is every address from the network address up, num_addresses counts them, and the int values of list(net.hosts()) are those of that list minus exactly what the documentation excludes (IPv4: network and broadcast below /31; IPv6: the Subnet-Router anycast address below /127). Only int values are compared: for a scoped IPv6 /128 network, hosts() is the per-instance lambda (Lib/ipaddress.py:2343-2344) and yields the address with its scope id, so list(net.hosts()) == list(net) is False for IPv6Network('fe80::1%1/128')."
    source := "Doc/library/ipaddress.rst, hosts() for IPv4Network and IPv6Network", status := .proven
    prop := ``HostsDoc, thm := some ``hostsDoc_proven
    notes := "Difftest fn hosts (list, hosts, num_addresses on prefixes within 10 of the maximum)." },
  { id := "ipaddress-ip-int-from-prefix", pyFile := "Lib/ipaddress.py"
    pyFns := ["_IPAddressBase._ip_int_from_prefix"]
    statement := "For a prefix length p <= max_prefixlen, _ip_int_from_prefix(p) is p ones followed by max_prefixlen - p zeros."
    source := "_ip_int_from_prefix docstring, Lib/ipaddress.py:425-433", status := .proven
    prop := ``IpIntFromPrefixSpec, thm := some ``ipIntFromPrefixSpec_proven },
  { id := "ipaddress-prefix-from-ip-int", pyFile := "Lib/ipaddress.py"
    pyFns := ["_IPAddressBase._prefix_from_ip_int", "_count_righthand_zero_bits"]
    statement := "For max_prefixlen 32 and 128 and every int >= 0, _prefix_from_ip_int returns the prefix length whose netmask is the int, found as if by trying every prefix length; every other int below 2**max_prefixlen raises ValueError('Netmask pattern %r mixes zeroes & ones') with its big-endian bytes, and every larger int raises OverflowError('int too big to convert') from to_bytes."
    source := "_prefix_from_ip_int docstring Raises, Lib/ipaddress.py:438-447; code :448-459", status := .proven
    prop := ``PrefixFromIpIntSpec, thm := some ``prefixFromIpIntSpec_proven },
  { id := "ipaddress-prefix-string", pyFile := "Lib/ipaddress.py"
    pyFns := ["_IPAddressBase._prefix_from_prefix_string", "_IPAddressBase._report_invalid_netmask"]
    statement := "For max_prefixlen 32 and 128, _prefix_from_prefix_string reads a non-empty string of at most 4300 ASCII digits whose value is at most max_prefixlen as that value, str(p) as p, and raises NetmaskValueError('%r is not a valid netmask') for everything else."
    source := "_prefix_from_prefix_string docstring Raises, Lib/ipaddress.py:468-478", status := .proven
    prop := ``PrefixStringSpec, thm := some ``prefixStringSpec_proven
    notes := "The 4300-digit cap is int()'s default str-digits limit; '0' * 5000 is refused (difftest)." },
  { id := "ipaddress-prefix-from-ip-string", pyFile := "Lib/ipaddress.py"
    pyFns := ["_IPAddressBase._prefix_from_ip_string", "_IPAddressBase._prefix_from_ip_int",
      "_IPAddressBase._report_invalid_netmask", "_BaseV4._ip_int_from_string", "_BaseV4._parse_octet"]
    statement := "_prefix_from_ip_string raises NetmaskValueError('%r is not a valid netmask') for a string IPv4Address refuses and for a quad that is neither a netmask nor the complement of one, and otherwise returns the prefix of the netmask, else of the complement."
    source := "_prefix_from_ip_string docstring Raises, Lib/ipaddress.py:493-503", status := .proven
    prop := ``PrefixFromIpStringSpec, thm := some ``prefixFromIpStringSpec_proven },
  { id := "ipaddress-v4-mask-roundtrip", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseV4._make_netmask", "_IPAddressBase._prefix_from_prefix_string",
      "_IPAddressBase._prefix_from_ip_string", "_IPAddressBase._prefix_from_ip_int",
      "_IPAddressBase._report_invalid_netmask"]
    statement := "For every prefix length p in [0, 32] and every cache, an IPv4 mask string is read as p when it is str(p), the netmask of /p, or (0 < p < 32) the hostmask of /p."
    source := "Doc/library/ipaddress.rst, IPv4Network: prefix, net mask or host mask", status := .proven
    prop := ``MaskRoundTrip, thm := some ``maskRoundTrip_proven
    notes := "Difftest fn mask4 (_make_netmask on prefix strings, netmasks, hostmasks, flipped bits, random quads, junk; exact NetmaskValueError messages)." },
  { id := "ipaddress-v4-mask-int", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseV4._make_netmask", "_BaseV6._make_netmask", "_IPAddressBase._report_invalid_netmask",
      "_IPAddressBase._prefix_from_prefix_string", "_IPAddressBase._prefix_from_ip_string"]
    statement := "With any cache _make_netmask filled, for both families: an int mask is its own prefix length in [0, max_prefixlen] and otherwise raises NetmaskValueError('<n> is not a valid netmask'); a str is read by _prefix_from_prefix_string, and for IPv4 failing that by _prefix_from_ip_string; a bytes of ASCII digits within range is read as its value, other bytes raise NetmaskValueError, or for IPv4 non-empty ones TypeError; a number equal to an int gives the cached prefix if that int is cached, else AttributeError; another object raises AttributeError, an unhashable one TypeError."
    source := "ipaddress.py:1153-1177 and :1628-1646; IPv4Network docs, a two-tuple with a prefix length", status := .proven
    prop := ``MaskInt, thm := some ``maskInt_proven
    notes := "The cache is modelled (makeNetmaskCached); its effect on a non-int key equal to a cached int is refuted as ipaddress-v4-netmask-cache and ipaddress-v6-netmask-cache. Difftest fn mask pre-fills the class cache from the case." },
  { id := "ipaddress-v6-text-roundtrip", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address.__init__", "_BaseV6._ip_int_from_string", "_BaseV6._parse_hextet",
      "_BaseV6._compress_hextets", "_BaseV6._string_from_ip_int", "_BaseV6._split_scope_id",
      "IPv6Address.__str__", "IPv6Address._ipv4_mapped_ipv6_to_str", "IPv6Address.ipv4_mapped"]
    statement := "For every 128-bit int and every accepted scope id, str(IPv6Address) succeeds and IPv6Address of it gives the same address and scope (what __reduce__ relies on)."
    source := "IPv6Address docstring; __reduce__ pickles str(self)", status := .proven
    prop := ``V6RoundTrip, thm := some ``v6RoundTrip_proven
    notes := "Difftest fn v6init (parse, scope, str). The proof covers every _compress_hextets output shape (29) and the ::ffff:a.b.c.d form." },
  { id := "ipaddress-v6-str-form", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address.__str__", "IPv6Address._ipv4_mapped_ipv6_to_str", "IPv6Address.ipv4_mapped",
      "_BaseV6._string_from_ip_int", "_BaseAddress.__str__"]
    statement := "For every 128-bit address, ipv4_mapped is the low 32 bits exactly in ::ffff:0:0/96; such an address prints as '::ffff:' and its dotted quad, every other address as _string_from_ip_int of it, and a scope id follows a '%'; _ipv4_mapped_ipv6_to_str refuses an unmapped address with AddressValueError."
    source := "_ipv4_mapped_ipv6_to_str docstring (RFC 4291 2.2 item 3), Lib/ipaddress.py:1981-1989; ipv4_mapped docstring :2167-2173", status := .proven
    prop := ``V6StrForm, thm := some ``v6StrForm_proven },
  { id := "ipaddress-v6-split-scope", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseV6._split_scope_id", "IPv6Address.__init__"]
    statement := "_split_scope_id gives no scope id for a string without '%', the text after the first '%' otherwise, and raises AddressValueError('Invalid IPv6 address: \"%r\"') for an empty scope id or one holding '%', which IPv6Address passes on."
    source := "_split_scope_id docstring (RFC 4007), Lib/ipaddress.py:1896-1913", status := .proven
    prop := ``SplitScopeSpec, thm := some ``splitScopeSpec_proven },
  { id := "ipaddress-v6-parse-hextet", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseV6._parse_hextet"]
    statement := "_parse_hextet reads every spelling of one to four hex digits, either case, leading zeros allowed, as its value; a non-hex character, five or more digits and the empty string raise its three ValueErrors."
    source := "_parse_hextet docstring, Lib/ipaddress.py:1763-1775", status := .proven
    prop := ``HextetSpec, thm := some ``hextetSpec_proven },
  { id := "ipaddress-v6-parse-spellings", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseV6._ip_int_from_string", "_BaseV6._parse_hextet", "_BaseV6._compress_hextets",
      "IPv4Address.__init__", "_BaseV4._ip_int_from_string", "_BaseV4._parse_octet"]
    statement := "_ip_int_from_string reads eight hextets in any spelling _parse_hextet accepts, uncompressed, as _compress_hextets writes them, or with any run of one or more zero groups replaced by '::' (one group, a shorter run, either end, all eight), as the address with those groups; and six hextets, written out or with a zero run replaced by '::', followed by a dotted quad IPv4Address accepts, as those groups and the quad's 32 bits (::13.1.68.3 as well as ::ffff:a.b.c.d)."
    source := "RFC 4291 2.2 (the forms ipaddress docs accept); _ip_int_from_string docstring, Lib/ipaddress.py:1650-1659; code :1683-1760", status := .proven
    prop := ``V6ParseSpellings, thm := some ``v6ParseSpellings_proven
    notes := "run_parse and run_parse4 check the 36 and 21 shapes of a '::' run one by one. With ipaddress-v6-parse-refusals every string is pinned." },
  { id := "ipaddress-v6-parse-refusals", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseV6._ip_int_from_string", "_BaseV6._parse_hextet", "IPv4Address.__init__"]
    statement := "_ip_int_from_string raises only AddressValueError, and each of its refusals (empty, over 45 characters, fewer than 3 parts, a bad IPv4 suffix, more than 8 colons, two '::', leading or trailing ':', too many parts with or without '::', a bad hextet) happens exactly under the source's condition, in its order, with its message."
    source := "_ip_int_from_string docstring Raises, Lib/ipaddress.py:1658-1659; ip_address relies on the class, :41-49", status := .proven
    prop := ``V6ParseRefusals, thm := some ``v6ParseRefusals_proven },
  { id := "ipaddress-v4-netmask-cache", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseV4._make_netmask"]
    statement := "The result of _make_netmask(arg) does not depend on what earlier calls cached."
    source := "invariant: a cache must not change results; docs: the mask is an int prefix length or a str", status := .refuted
    prop := ``NetmaskCacheTransparent, thm := some ``netmaskCacheTransparent_refuted
    bug := some "ipaddress-netmask-cache-history" },
  { id := "ipaddress-v6-netmask-cache", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseV6._make_netmask"]
    statement := "The result of IPv6's _make_netmask(arg) does not depend on what earlier calls cached."
    source := "invariant: a cache must not change results; docs: the mask is an int prefix length or a str", status := .refuted
    prop := ``NetmaskCacheTransparent6, thm := some ``netmaskCacheTransparent6_refuted
    bug := some "ipaddress-netmask-cache-history"
    notes := "64.0 raises AttributeError with an empty cache and gives /64 once the int 64 is cached (:1637)." },
  { id := "ipaddress-v6-init-str", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address.__init__", "_BaseV6._split_scope_id"]
    statement := "IPv6Address(s) for a str holding '/' raises AddressValueError(\"Unexpected '/' in %r\") before the scope id is split off, so the scope id an address stores is None or a non-empty string without '%' or '/'."
    source := "IPv6Address.__init__, Lib/ipaddress.py:1952-1959; the address_exclude re-parse (:837-838) relies on it", status := .proven
    prop := ``V6InitStr, thm := some ``v6InitStr_proven
    notes := "Difftest fn v6init has strings with '/' before and after '%'." },
  { id := "ipaddress-v4-mask-doc-rule", pyFile := "Lib/ipaddress.py"
    pyFns := ["_IPAddressBase._prefix_from_ip_string", "_IPAddressBase._prefix_from_ip_int", "_BaseV4._make_netmask"]
    statement := "A dotted mask whose first field is non-zero is accepted only as a netmask, as the documentation's rule says."
    source := "Doc/library/ipaddress.rst, IPv4Network item 1", status := .refuted
    prop := ``DocMaskRule, thm := some ``docMaskRule_refuted, bug := some "ipaddress-mask-rule-hostmask-first-field" },
  { id := "ipaddress-v6-compress-rfc5952", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseV6._compress_hextets", "_BaseV6._string_from_ip_int"]
    statement := "cls._string_from_ip_int() raises TypeError for IPv6Address and IPv6Interface (cls._ip is the slot descriptor) and AttributeError for IPv6Network (no _ip); for every class it raises ValueError above 2**128 - 1; for every int in [0, 2**128) it writes the eight hextets in '%x' joined by ':' when no two adjacent hextets are zero, and otherwise replaces the first longest run of zero hextets (length at least two) by '::'; for a negative int -m it returns the text of the leading 31 hex digits of m with '-' before it when their top group is non-zero, so -m and m give the same text for 0 < m < 2**112."
    source := "RFC 5952 4.2; the ipaddress docs' compressed form; _string_from_ip_int docstring Raises, Lib/ipaddress.py:1845-1846; code :1849-1859", status := .proven
    prop := ``CompressRFC5952, thm := some ``compressRFC5952_proven
    notes := "The loop of _compress_hextets reads a hextet only through hextet == '0', and '%x' % v == '0' iff v == 0, so the fold runs on the Bool mask; decide checks the run it ends on for all 256 masks. '%032x' and the slices are mirrored on Int (fmt032x, hextetsOfInt in Fmt6); a negative int passes the one-sided check at :1852. Only private callers could pass one, every public caller passes _ip or _ip >> 32, so no bug record. Difftest fn string_from_ip_int (negative ints down to -(2**200))." },
  { id := "ipaddress-v4-is-reserved", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Address.is_reserved"]
    statement := "For every 32-bit address, IPv4Address.is_reserved is True exactly for 240.0.0.0 to 255.255.255.255."
    source := "is_reserved docstring, Lib/ipaddress.py:1310-1317; table :1599", status := .proven
    prop := ``IsReserved4Spec, thm := some ``isReserved4Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-v4-is-multicast", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Address.is_multicast"]
    statement := "For every 32-bit address, IPv4Address.is_multicast is True exactly for 224.0.0.0 to 239.255.255.255."
    source := "is_multicast docstring (RFC 3171), Lib/ipaddress.py:1361-1369; table :1571", status := .proven
    prop := ``IsMulticast4Spec, thm := some ``isMulticast4Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-v4-is-loopback", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Address.is_loopback"]
    statement := "For every 32-bit address, IPv4Address.is_loopback is True exactly for 127.0.0.0 to 127.255.255.255."
    source := "is_loopback docstring (RFC 3330), Lib/ipaddress.py:1383-1390; table :1569", status := .proven
    prop := ``IsLoopback4Spec, thm := some ``isLoopback4Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-v4-is-link-local", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Address.is_link_local"]
    statement := "For every 32-bit address, IPv4Address.is_link_local is True exactly for 169.254.0.0 to 169.254.255.255."
    source := "is_link_local docstring (RFC 3927), Lib/ipaddress.py:1393-1400; table :1567", status := .proven
    prop := ``IsLinkLocal4Spec, thm := some ``isLinkLocal4Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-v4-is-unspecified", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Address.is_unspecified"]
    statement := "IPv4Address.is_unspecified is True exactly for 0.0.0.0 (the == with _unspecified_address compares _ip)."
    source := "is_unspecified docstring (RFC 5735 3), Lib/ipaddress.py:1372-1380; :1601", status := .proven
    prop := ``IsUnspecified4Spec, thm := some ``isUnspecified4Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-v4-is-private", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Address.is_private"]
    statement := "For every 32-bit address, IPv4Address.is_private is True exactly for an address in one of the fourteen not-globally-reachable IANA blocks (0/8, 10/8, 127/8, 169.254/16, 172.16/12, 192.0.0/24, 192.0.0.170/31, 192.0.2/24, 192.168/16, 198.18/15, 198.51.100/24, 203.0.113/24, 240/4, 255.255.255.255) other than 192.0.0.9 and 192.0.0.10; so False on 100.64.0.0/10."
    source := "is_private docstring, Lib/ipaddress.py:1323-1335; code :1336-1339; tables :1577-1597", status := .proven
    prop := ``IsPrivate4Spec, thm := some ``isPrivate4Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-v4-is-global", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Address.is_global", "IPv4Address.is_private"]
    statement := "For every 32-bit address, IPv4Address.is_global is 'not in 100.64.0.0/10 and not is_private', so it is the opposite of is_private except on 100.64.0.0/10, where both are False."
    source := "is_global and is_private docstrings, Lib/ipaddress.py:1323-1335, :1345-1356; code :1358", status := .proven
    prop := ``IsGlobal4Spec, thm := some ``isGlobal4Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-v6-is-multicast", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address.is_multicast"]
    statement := "For every 128-bit address, IPv6Address.is_multicast is, for an IPv4-mapped address, whether the embedded address is in 224.0.0.0/4, and otherwise whether the address is in ff00::/8."
    source := "is_multicast docstring (RFC 2373 2.7), Lib/ipaddress.py:2038-2049; table :2378", status := .proven
    prop := ``IsMulticast6Spec, thm := some ``isMulticast6Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-v6-is-reserved", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address.is_reserved"]
    statement := "For every 128-bit address, IPv6Address.is_reserved is, for an IPv4-mapped address, whether the embedded address is in 240.0.0.0/4, and otherwise whether it is in one of the fifteen reserved blocks, together 0::-1fff:..., 4000::-fbff:... and fe00::-fe7f:...."
    source := "is_reserved docstring, Lib/ipaddress.py:2052-2063; table :2407-2416", status := .proven
    prop := ``IsReserved6Spec, thm := some ``isReserved6Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-v6-is-link-local", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address.is_link_local"]
    statement := "For every 128-bit address, IPv6Address.is_link_local is, for an IPv4-mapped address, whether the embedded address is in 169.254.0.0/16, and otherwise whether it is in fe80::/10."
    source := "is_link_local docstring (RFC 4291), Lib/ipaddress.py:2066-2076; table :2376", status := .proven
    prop := ``IsLinkLocal6Spec, thm := some ``isLinkLocal6Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-v6-is-site-local", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address.is_site_local"]
    statement := "For every 128-bit address, IPv6Address.is_site_local is True exactly for fec0::/10, with no ipv4_mapped step."
    source := "is_site_local docstring (RFC 3513 2.5.6), Lib/ipaddress.py:2079-2090; table :2418", status := .proven
    prop := ``IsSiteLocal6Spec, thm := some ``isSiteLocal6Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-v6-is-unspecified", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address.is_unspecified"]
    statement := "IPv6Address.is_unspecified is True exactly for :: and for the IPv4-mapped ::ffff:0.0.0.0."
    source := "is_unspecified docstring (RFC 2373 2.5.2), Lib/ipaddress.py:2138-2149", status := .proven
    prop := ``IsUnspecified6Spec, thm := some ``isUnspecified6Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-v6-is-loopback", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address.is_loopback"]
    statement := "IPv6Address.is_loopback is True exactly for ::1 and for IPv4-mapped addresses whose embedded address is in 127.0.0.0/8."
    source := "is_loopback docstring (RFC 2373 2.5.3), Lib/ipaddress.py:2152-2163", status := .proven
    prop := ``IsLoopback6Spec, thm := some ``isLoopback6Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-v6-is-private", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address.is_private"]
    statement := "For every 128-bit address, IPv6Address.is_private is the IPv4 rule of the embedded address for an IPv4-mapped address, and otherwise membership in one of the eleven not-globally-reachable IANA IPv6 blocks and in none of the six exceptions."
    source := "is_private docstring, Lib/ipaddress.py:2095-2107 (address.is_private == address.ipv4_mapped.is_private); code :2109-2115; tables :2382-2405", status := .proven
    prop := ``IsPrivate6Spec, thm := some ``isPrivate6Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-v6-is-global", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address.is_global"]
    statement := "For every 128-bit address, IPv6Address.is_global is the IPv4 is_global rule of the embedded address for an IPv4-mapped address (not in 100.64.0.0/10 and not private), and otherwise exactly the opposite of is_private."
    source := "is_global docstring, Lib/ipaddress.py:2119-2130 (address.is_global == address.ipv4_mapped.is_global); code :2132-2135", status := .proven
    prop := ``IsGlobal6Spec, thm := some ``isGlobal6Spec_proven
    notes := "Difftest fn addr_flags (addresses at the edges of every table block, IPv4-mapped ones, and interfaces, which inherit the flag)." },
  { id := "ipaddress-net-is-multicast", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.is_multicast"]
    statement := "For every valid network of either version, is_multicast is the flag of the network address and of the last address network + size - 1; for an IPv4 network it holds exactly when every address of the block is multicast."
    source := "Doc/library/ipaddress.rst, IPv4Network attributes ('true for the network as a whole if they are true for both the network address and the broadcast address'); Lib/ipaddress.py:1015-1025", status := .proven
    prop := ``NetMulticastSpec, thm := some ``netMulticastSpec_proven
    notes := "Difftest fn net_flags (networks around every table block, IPv4-mapped IPv6 networks, scoped ones)." },
  { id := "ipaddress-net-is-reserved", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.is_reserved"]
    statement := "For every valid network of either version, is_reserved is the flag of the network address and of the last address; for an IPv4 network it holds exactly when every address is in 240.0.0.0/4."
    source := "Doc/library/ipaddress.rst, IPv4Network attributes; Lib/ipaddress.py:1047-1057", status := .proven
    prop := ``NetReservedSpec, thm := some ``netReservedSpec_proven
    notes := "Difftest fn net_flags (networks around every table block, IPv4-mapped IPv6 networks, scoped ones). For IPv6 only the endpoint rule holds: ::/8 is reserved but holds ::ffff:1.2.3.4, which is not; the docs promise only the endpoint rule." },
  { id := "ipaddress-net-is-link-local", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.is_link_local"]
    statement := "For every valid network of either version, is_link_local is the flag of the network address and of the last address; for an IPv4 network it holds exactly when every address is in 169.254.0.0/16."
    source := "Doc/library/ipaddress.rst, IPv4Network attributes; Lib/ipaddress.py:1059-1068", status := .proven
    prop := ``NetLinkLocalSpec, thm := some ``netLinkLocalSpec_proven
    notes := "Difftest fn net_flags (networks around every table block, IPv4-mapped IPv6 networks, scoped ones)." },
  { id := "ipaddress-net-is-loopback", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.is_loopback"]
    statement := "For every valid network of either version, is_loopback is the flag of the network address and of the last address; for an IPv4 network it holds exactly when every address is in 127.0.0.0/8."
    source := "Doc/library/ipaddress.rst, IPv4Network attributes; Lib/ipaddress.py:1110-1120", status := .proven
    prop := ``NetLoopbackSpec, thm := some ``netLoopbackSpec_proven
    notes := "Difftest fn net_flags (networks around every table block, IPv4-mapped IPv6 networks, scoped ones)." },
  { id := "ipaddress-net-is-unspecified", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.is_unspecified"]
    statement := "For every valid network of either version, is_unspecified is the flag of the network address and of the last address; an IPv4 network is unspecified exactly when every address of it is 0.0.0.0."
    source := "Doc/library/ipaddress.rst, IPv4Network attributes; Lib/ipaddress.py:1099-1108", status := .proven
    prop := ``NetUnspecifiedSpec, thm := some ``netUnspecifiedSpec_proven
    notes := "Difftest fn net_flags (networks around every table block, IPv4-mapped IPv6 networks, scoped ones)." },
  { id := "ipaddress-v6-net-is-site-local", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Network.is_site_local"]
    statement := "For every valid IPv6 network, is_site_local is the flag of the network address and of the last address, and holds exactly when every address of the block is in fec0::/10."
    source := "Doc/library/ipaddress.rst, IPv6Network.is_site_local; Lib/ipaddress.py:2358-2371", status := .proven
    prop := ``NetSiteLocalSpec, thm := some ``netSiteLocalSpec_proven
    notes := "Difftest fn net_flags (networks around every table block, IPv4-mapped IPv6 networks, scoped ones)." },
  { id := "ipaddress-net-is-private", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.is_private"]
    statement := "For every valid network of either version, is_private holds exactly when one block of the family's private table holds the whole network and no exception block holds either end."
    source := "is_private docstring, Lib/ipaddress.py:1072-1077; code :1079-1085", status := .proven
    prop := ``NetPrivateSpec, thm := some ``netPrivateSpec_proven
    notes := "Difftest fn net_flags (networks around every table block, IPv4-mapped IPv6 networks, scoped ones)." },
  { id := "ipaddress-net-private-doc-rule", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.is_private", "_BaseNetwork.is_global"]
    statement := "For every valid network, is_private is true exactly when it is true for both the network address and the broadcast address."
    source := "Doc/library/ipaddress.rst, IPv4Network attributes (IPv6Network refers to them)", status := .refuted
    prop := ``NetPrivateDocRule, thm := some ``netPrivateDocRule_refuted, bug := some "ipaddress-network-private-ignores-ipv4-mapped"
    notes := "IPv6Network('::ffff:8.8.8.8/128') is private and not global; its only address is global and not private. The network flag reads the IPv6 table (::ffff:0:0/96) and never looks through ipv4_mapped. IPv4Network('0.0.0.0/0') also breaks the literal rule (ends private in different blocks), plausibly intended." },
  { id := "ipaddress-net-host-agrees", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.is_private", "_BaseNetwork.is_global", "IPv4Network.is_global"]
    statement := "A one-address IPv4 network has the is_private and is_global of its address; so does a one-address IPv6 network whose address is not IPv4-mapped (IPv6Network.is_global is not is_private)."
    source := "Doc/library/ipaddress.rst, IPv4Network attributes; Lib/ipaddress.py:1070-1096, :1551-1563", status := .proven
    prop := ``NetHostAgrees, thm := some ``netHostAgrees_proven
    notes := "The narrowed form of ipaddress-net-private-doc-rule (refuted): the IPv4-mapped case is what it excludes. Difftest fn net_flags (networks around every table block, IPv4-mapped IPv6 networks, scoped ones)." },
  { id := "ipaddress-v4-net-global", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Network.is_global"]
    statement := "For every valid IPv4 network, is_global is 'not both ends in 100.64.0.0/10 and not is_private', so is_private and is_global are never both True."
    source := "IPv4Network.is_global docstring, Lib/ipaddress.py:1555-1560; code :1561-1563", status := .proven
    prop := ``NetGlobal4Spec, thm := some ``netGlobal4Spec_proven
    notes := "Difftest fn net_flags (networks around every table block, IPv4-mapped IPv6 networks, scoped ones)." },
  { id := "ipaddress-split-optional-netmask", pyFile := "Lib/ipaddress.py"
    pyFns := ["_split_optional_netmask"]
    statement := "For every text: no '/' gives one part, one '/' splits it in two, two or more raise AddressValueError (for a str with message \"Only one '/' permitted in \" + repr)."
    source := "Lib/ipaddress.py:153-158", status := .proven
    prop := ``SplitOptionalNetmaskSpec, thm := some ``splitOptionalNetmaskSpec_proven
    notes := "Difftest fn factory (ip_address/ip_network/ip_interface over int, bytes, str, objects whose __str__ returns or raises, (addr,), (addr, mask), (), long tuples)." },
  { id := "ipaddress-split-addr-prefix", pyFile := "Lib/ipaddress.py"
    pyFns := ["_IPAddressBase._split_addr_prefix", "_split_optional_netmask"]
    statement := "For every argument, with the callers' unpacking: int and bytes get mask max_prefixlen; a str or other object (via str(), whose exception propagates) splits on '/'; (addr,) gets max_prefixlen, (addr, mask) is kept, () raises IndexError and longer tuples ValueError."
    source := "Lib/ipaddress.py:525-547 and the callers' `addr, mask =` at :1416, :1534, :2210, :2329", status := .proven
    prop := ``SplitAddrPrefixSpec, thm := some ``splitAddrPrefixSpec_proven
    notes := "Objects are modelled by the result of their str() (deterministic __str__). Difftest fn factory (ip_address/ip_network/ip_interface over int, bytes, str, objects whose __str__ returns or raises, (addr,), (addr, mask), (), long tuples)." },
  { id := "ipaddress-network-init", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Network.__init__", "IPv6Network.__init__", "_IPAddressBase._split_addr_prefix"]
    statement := "For every argument and strict, with any netmask cache _make_netmask filled and bytes below 256: split, address and mask errors propagate in that order; the default mask gives the address as a /max_prefixlen network with its scope id; with host bits strict=True raises ValueError('... has host bits set') and strict=False masks them and drops the scope id; every network built is valid."
    source := "Lib/ipaddress.py:1534-1544 (IPv4Network.__init__ :1499-1549), :2329-2339 (IPv6Network.__init__ :2298-2344)", status := .proven
    prop := ``NetInitSpec, thm := some ``netInitSpec_proven
    notes := "The hosts assignment at :1546-1549 / :2341-2344 is modelled by hostsList (Hosts.lean). The host-bits message embeds str(self) and is compared by class. Difftest fn factory (ip_address/ip_network/ip_interface over int, bytes, str, objects whose __str__ returns or raises, (addr,), (addr, mask), (), long tuples)." },
  { id := "ipaddress-interface-init", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Interface.__init__", "IPv6Interface.__init__"]
    statement := "For every argument, with any netmask cache _make_netmask filled: the interface is split, then the address, then the mask, each error propagating; the inner IPvXNetwork((addr, mask), strict=False) never fails afterwards, and the interface keeps the address, its scope id and a prefix length at most max_prefixlen."
    source := "Lib/ipaddress.py:1415-1421, :2209-2215", status := .proven
    prop := ``IfaceInitSpec, thm := some ``ifaceInitSpec_proven
    notes := "netmask/hostmask are cached properties of the network modelled elsewhere. Difftest fn factory (ip_address/ip_network/ip_interface over int, bytes, str, objects whose __str__ returns or raises, (addr,), (addr, mask), (), long tuples)." },
  { id := "ipaddress-ip-address", pyFile := "Lib/ipaddress.py"
    pyFns := ["ip_address"]
    statement := "For every int, str and bytes and every object whose str() raises: ints below 2**32 are IPv4, below 2**128 IPv6, else ValueError naming the int (or the digit-limit ValueError past 4300 digits); a str is IPv4 if IPv4Address reads it, else IPv6 if IPv6Address does, else '<repr> does not appear to be an IPv4 or IPv6 address' with no other exception escaping; bytes of length 4/16 are IPv4/IPv6; a str() exception propagates unless it is an AddressValueError or NetmaskValueError."
    source := "Lib/ipaddress.py:25-51", status := .proven
    prop := ``IpAddressSpec, thm := some ``ipAddressSpec_proven
    notes := "Difftest fn factory (ip_address/ip_network/ip_interface over int, bytes, str, objects whose __str__ returns or raises, (addr,), (addr, mask), (), long tuples)." },
  { id := "ipaddress-ip-network", pyFile := "Lib/ipaddress.py"
    pyFns := ["ip_network"]
    statement := "For every argument (int/bool, bytes, str, other objects, tuples) and strict: the IPv4Network result is returned; exactly an AddressValueError or NetmaskValueError from it moves on to IPv6Network; both rejecting raises ValueError('<repr> does not appear to be an IPv4 or IPv6 network'); any other exception propagates. A str gives a valid network or ValueError only; an int has the ip_address closed form."
    source := "Lib/ipaddress.py:54-80", status := .proven
    prop := ``IpNetworkSpec, thm := some ``ipNetworkSpec_proven
    notes := "Difftest fn factory (ip_address/ip_network/ip_interface over int, bytes, str, objects whose __str__ returns or raises, (addr,), (addr, mask), (), long tuples)." },
  { id := "ipaddress-ip-interface", pyFile := "Lib/ipaddress.py"
    pyFns := ["ip_interface"]
    statement := "For every argument: the IPv4Interface result is returned; exactly an AddressValueError or NetmaskValueError from it moves on to IPv6Interface; both rejecting raises ValueError('<repr> does not appear to be an IPv4 or IPv6 interface'); any other exception propagates. An int has the ip_address closed form; every interface returned is in range."
    source := "Lib/ipaddress.py:83-114", status := .proven
    prop := ``IpInterfaceSpec, thm := some ``ipInterfaceSpec_proven
    notes := "Difftest fn factory (ip_address/ip_network/ip_interface over int, bytes, str, objects whose __str__ returns or raises, (addr,), (addr, mask), (), long tuples)." },
  { id := "ipaddress-v6-net-is-global", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.is_global"]
    statement := "For every valid IPv6 network of any prefix length, is_global is true exactly when no _private_networks block holds both the network address and network + size - 1, or an exception block holds one of them; is_global and is_private are complements."
    source := "Lib/ipaddress.py:1087-1096, :1070-1085, :2382-2405", status := .proven
    prop := ``NetGlobal6Spec, thm := some ``netGlobal6Spec_proven
    notes := "IPv4Network overrides is_global (NetGlobal4Spec). Difftest fn net_flags." },
  { id := "ipaddress-int-to-packed", pyFile := "Lib/ipaddress.py"
    pyFns := ["v4_int_to_packed", "v6_int_to_packed"]
    statement := "For every int (bool included): in [0, 256**k) gives k big-endian bytes that read back as the int, otherwise ValueError('Address negative or too large for IPvN'); for any other object an OverflowError from its to_bytes becomes that ValueError and every other exception or result passes through."
    source := "Lib/ipaddress.py:117-150", status := .proven
    prop := ``IntToPackedSpec, thm := some ``intToPackedSpec_proven
    notes := "Duck typing: the argument only needs to_bytes. Difftest fn to_packed (ints, bools, huge ints, objects whose to_bytes raises OverflowError/KeyError, returns bytes, or is missing)." },
  { id := "ipaddress-addr-packed", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Address.packed", "IPv6Address.packed"]
    statement := "For every address of either version, packed is the max_prefixlen/8 big-endian bytes of _ip, never an error, and the bytes constructor reads it back as the same _ip with no scope id."
    source := "Lib/ipaddress.py:1304-1307, :2032-2035", status := .proven
    prop := ``AddrPackedSpec, thm := some ``addrPackedSpec_proven
    notes := "Difftest fn addr_packed." },
  { id := "ipaddress-addr-arith", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseAddress.__add__", "_BaseAddress.__sub__"]
    statement := "For every receiver, an address or an interface of either version (scope id and prefix length included), and every right operand: a non-int gives NotImplemented; for an int or bool n, r = int(self) +/- n in range gives an object of self.__class__: the address r, or the interface r/max_prefixlen (the receiver's prefix is not kept), both with no scope id; otherwise AddressValueError '<r> (< 0) ...' or '<r> (>= 2**B) ...', or the digit-limit ValueError past 4300 digits."
    source := "Lib/ipaddress.py:588-596, with the address __init__'s int path :1286-1288, :1939-1941, the interface __init__ :1415-1421, :2209-2215 (_split_addr_prefix :536-537) and _check_int_address :407-414", status := .proven
    prop := ``AddrArithSpec, thm := some ``addrArithSpec_proven
    notes := "Method level: NotImplemented is returned, Python's binary-op fallback is not modelled. An int subclass with its own __radd__ is out of scope. The interface class's netmask cache is assumed to hold only what _make_netmask computed (CacheOk). Difftest fn addr_arith (address and interface receivers)." },
  { id := "ipaddress-sixtofour", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address.sixtofour"]
    statement := "For every IPv6 address, sixtofour is None exactly outside 2002::/16 and otherwise the 32 bits after the first 16; every IPv4 address placed after 2002 with any low 80 bits is read back."
    source := "Lib/ipaddress.py:2193-2204", status := .proven
    prop := ``SixtofourSpec, thm := some ``sixtofourSpec_proven
    notes := "Difftest fn embedded." },
  { id := "ipaddress-teredo", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Address.teredo"]
    statement := "For every IPv6 address, teredo is None exactly outside 2001::/32 and otherwise (bits 64-95, the low 32 bits inverted); every server and client encoded that way with any middle 32 bits are read back."
    source := "Lib/ipaddress.py:2178-2191", status := .proven
    prop := ``TeredoSpec, thm := some ``teredoSpec_proven
    notes := "~x & 0xFFFFFFFF is modelled as 0xFFFFFFFF - x % 2**32. Difftest fn embedded." },
  { id := "ipaddress-v4-reverse-pointer", pyFile := "Lib/ipaddress.py"
    pyFns := ["_IPAddressBase.reverse_pointer", "_BaseV4._reverse_pointer"]
    statement := "For every IPv4 address a.b.c.d, reverse_pointer is 'd.c.b.a.in-addr.arpa'; for every IPv4 interface or network (prefix length at most 32) the text a.b.c.d/p is split on dots too, giving 'd/p.c.b.a.in-addr.arpa'."
    source := "Lib/ipaddress.py:396-405, :1254-1261, str at :601-602, :674-675, :1427-1429", status := .proven
    prop := ``ReversePointer4Spec, thm := some ``reversePointer4Spec_proven
    notes := "The network/interface result is known upstream (python/cpython#74713, #91601, #125641), so no refutation is recorded. ipaddress-reverse-pointer covers both versions. Difftest fn revptr4." },
  { id := "ipaddress-reverse-pointer", pyFile := "Lib/ipaddress.py"
    pyFns := ["_IPAddressBase.reverse_pointer", "_BaseV4._reverse_pointer", "_BaseV6._reverse_pointer",
      "IPv6Address._reverse_pointer", "_BaseV6._explode_shorthand_ip_string",
      "IPv6Address._explode_shorthand_ip_string"]
    statement := "For every IPv4 object reverse_pointer is the IPv4 form; for every IPv6 address, interface and network (any _ip, prefix length, scope id) it is the 32 nibbles of _ip reversed and dotted, then ip6.arpa (RFC 3596 2.5), preceded by the reversed, colon-free text exploded appends: '%scope' for an address outside ::ffff:0:0/96, '%scope/prefixlen' for such an interface, '/prefixlen' for an unscoped network; IPv4-mapped addresses and interfaces drop scope and prefix; a scoped network raises AddressValueError from the re-parse of str(network_address), or would name the address that parse read."
    source := "reverse_pointer docstring, Lib/ipaddress.py:396-405 (the 2001:db8::1 example); _BaseV6._reverse_pointer :1886-1893 (RFC 3596 2.5); IPv6Address._reverse_pointer :1969-1978; exploded :1861-1884, :1961-1967", status := .proven
    prop := ``ReversePointerSpec, thm := some ``reversePointerSpec_proven
    notes := "The scope id and prefix in the name (e.g. '0.h.t.e.%.1.0...ip6.arpa', '4.6./.0...') are the IPv6 side of python/cpython#74713/#91601 (no network form) and #155836 (open: the scope id in reverse_pointer), so no refutation is recorded. reversePointer_scoped_net evaluates the scoped-network AddressValueError. Difftest fn revptr." },
  { id := "ipaddress-iface-compare", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Interface.__eq__", "IPv4Interface.__lt__", "IPv6Interface.__eq__", "IPv6Interface.__lt__"]
    statement := "For every IPv4 or IPv6 interface and every operand: against an interface of its version == holds exactly when the addresses (IPv6: with scope ids) and the networks (address, IPv6 scope id, prefix length) are equal, and < is lexicographic on network address (scope ids included in the tie), prefix length, address; against an address of its version both are False; against an address or interface of the other version == is False and < raises TypeError; against a network or an object without _ip both return NotImplemented."
    source := "Lib/ipaddress.py:1431-1453, :2225-2247 (comments: the unassociated address is less than all interfaces and never equal to one)", status := .proven
    prop := ``IfaceCompareSpec, thm := some ``ifaceCompareSpec_proven
    notes := "Method level (NotImplemented returned; the reflected fallback is not modelled). Difftest fn iface_cmp." },
  { id := "ipaddress-hostmask", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.hostmask", "IPv4Interface.hostmask", "IPv6Interface.hostmask"]
    statement := "For every network and interface of prefix length p <= B, hostmask is 2**(B - p) - 1, which with the netmask adds up to 2**B - 1; an interface's depends only on its prefix length."
    source := "Doc/library/ipaddress.rst, IPv4Network.hostmask ('The host mask, as an IPv4Address object'); Lib/ipaddress.py:755-757, :1423-1425, :2217-2219", status := .proven
    prop := ``HostmaskSpec, thm := some ``hostmaskSpec_proven
    notes := "Difftest fn text (last item)." },
  { id := "ipaddress-net-text", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.__str__", "_BaseNetwork.with_prefixlen", "_BaseNetwork.with_netmask",
      "_BaseNetwork.with_hostmask"]
    statement := "For every valid network of either version and any scope id, str, with_prefixlen, with_netmask and with_hostmask are exactly A/p, A/p, A/M and A/H: A is str(network_address) (the dotted quad; for IPv6 '::ffff:' and the dotted quad in ::ffff:0:0/96, else _string_from_ip_int's RFC 5952 text, then %scope), p the decimal prefix length, M and H str() of the netmask 2**B - 2**(B-p) and host mask 2**(B-p) - 1 (no scope id); with an allowed scope id A, M and H read back as the address and scope id and the two masks."
    source := "Doc/library/ipaddress.rst, IPv4Network.with_prefixlen/with_netmask/with_hostmask; Lib/ipaddress.py:674-675, :759-769", status := .proven
    prop := ``NetTextSpec, thm := some ``netTextSpec_proven
    notes := "Difftest fn text (networks of both versions, scoped and IPv4-mapped ones)." },
  { id := "ipaddress-iface-text", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Interface.__str__", "IPv4Interface.with_prefixlen", "IPv4Interface.with_netmask",
      "IPv4Interface.with_hostmask", "IPv6Interface.__str__", "IPv6Interface.with_prefixlen",
      "IPv6Interface.with_netmask", "IPv6Interface.with_hostmask"]
    statement := "For every interface of either version (any address, prefix length p <= B, any scope id): str is exactly S/p with S str() of the address (for IPv6 the IPv4-mapped spelling and %scope included); with_prefixlen, with_netmask and with_hostmask are exactly A/p, A/M, A/H with A = _string_from_ip_int(_ip) (for IPv6 the RFC 5952 text, no mapped spelling, no scope id) and M, H str() of the netmask 2**B - 2**(B-p) and the host mask 2**(B-p) - 1; for IPv4 S = A; with an allowed scope id the texts read back as the address with and without scope id and the masks."
    source := "Doc/library/ipaddress.rst, IPv4Interface.with_prefixlen/with_netmask/with_hostmask; Lib/ipaddress.py:1427-1477, :2221-2271", status := .proven
    prop := ``IfaceTextSpec, thm := some ``ifaceTextSpec_proven
    notes := "For IPv6, with_* drop the scope id and the IPv4-mapped spelling that str keeps: python/cpython#158725 (closed not planned) and #129538 (open, IPv6Interface.ip), so no refutation is recorded. Difftest fn text." },
  { id := "ipaddress-exploded-compressed", pyFile := "Lib/ipaddress.py"
    pyFns := ["_IPAddressBase.exploded", "_IPAddressBase.compressed", "_BaseV4._explode_shorthand_ip_string"]
    statement := "For every IPv4 address, interface and network exploded == compressed == str(self), the dotted quad followed by /prefixlen for interfaces and networks; for every IPv6 object compressed is str(self), the RFC 5952 text with the scope id (and /prefixlen), which reads back as the address and scope id, and exploded is the 32 hex digits by ExplodedByCase's cases; for a scoped IPv6 network exploded raises exactly the AddressValueError _ip_int_from_string raises on str(network_address), which holds %scope (the parser accepts only hex digits, : and .)."
    source := "exploded and compressed docstrings, Lib/ipaddress.py:386-394; _BaseV4._explode_shorthand_ip_string :1150-1151", status := .proven
    prop := ``ExplodedCompressedSpec, thm := some ``explodedCompressedSpec_proven
    notes := "Scoped networks and the mapped suffix are also on record as the refuted ipaddress-exploded-total and ipaddress-exploded-keeps-suffix; ipIntFromString6_chars (ParseChars) is the lemma that the re-parse of a text holding % fails. Difftest fns forms, exploded." },
  { id := "ipaddress-hash", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseAddress.__hash__", "IPv6Address.__hash__", "_BaseNetwork.__hash__",
      "IPv4Interface.__hash__", "IPv6Interface.__hash__"]
    statement := "For every hash function (str hashes are randomized): an IPv4 address hashes hex(_ip), an IPv6 address (_ip, _scope_id), an interface (_ip, _prefixlen, network address), a network (network address, netmask); and for every two addresses, interfaces or networks of either version, a == b (operator dispatch: the interface's reflected __eq__ first against an address of its version) gives True only when they hash alike."
    source := "object.__hash__ docs: objects which compare equal have the same hash value; Lib/ipaddress.py:604-605, :728-729, :1455-1456, :2006-2007, :2249-2250", status := .proven
    prop := ``HashSpec, thm := some ``hashSpec_proven
    notes := "Two NotImplemented fall back to identity, false for distinct objects. Difftest fn hash: CPython's hash(obj) equals hash() of the modelled key." },
  { id := "ipaddress-reduce", pyFile := "Lib/ipaddress.py"
    pyFns := ["_IPAddressBase.__reduce__", "_BaseAddress.__reduce__", "IPv6Address.__reduce__"]
    statement := "For every valid network, every interface and every address of either version (scope ids as the constructors allow), __reduce__'s argument is exactly str(self) (the pinned text) for networks, interfaces and IPv6 addresses and the int _ip for an IPv4 address, and calling the class on it (any netmask cache, either strict) rebuilds the same network address, prefix length and scope id, or the same _ip, scope id and prefix length."
    source := "pickle docs: __reduce__ returns a callable and its arguments, called to rebuild the object; Lib/ipaddress.py:549-550, :610-611, :1458, :2017-2018, :2252", status := .proven
    prop := ``ReduceSpec, thm := some ``reduceSpec_proven
    notes := "IPv4Interface and IPv6Interface take _IPAddressBase.__reduce__ by assignment, so they pickle by text, not by _ip as their IPv4Address base would. Difftest fn reduce." },
  { id := "ipaddress-repr", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseAddress.__repr__", "_BaseNetwork.__repr__"]
    statement := "For every address, interface and network of either version, any class name and any scope id, repr is exactly name + '(' + repr(str(self)) + ')' with str(self) the pinned text and repr of a str the unicode_repr model; without a scope id the text is plain ASCII, so repr is name('text')."
    source := "Lib/ipaddress.py:598-599, :671-672; Objects/unicodeobject.c:12707-12795 (unicode_repr)", status := .proven
    prop := ``ReprSpec, thm := some ``reprSpec_proven
    notes := "Difftest fn repr (scope ids with quotes, backslashes, control and non-ASCII characters)." },
  { id := "ipaddress-iface-ip", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Interface.ip", "IPv6Interface.ip"]
    statement := "For every interface of either version, ip is the address with the same _ip and no scope id, whose str() is the text of that _ip alone."
    source := "Doc/library/ipaddress.rst, IPv4Interface.ip ('The address without network information'); Lib/ipaddress.py:1460-1462, :2254-2256", status := .proven
    prop := ``IfaceIpSpec, thm := some ``ifaceIpSpec_proven
    notes := "Dropping the scope id is python/cpython#129538 (open), so no refutation is recorded. Difftest fn iface_extra." },
  { id := "ipaddress-iface-loopback6", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv6Interface.is_loopback"]
    statement := "For every 128-bit address and prefix length p <= 128, IPv6Interface.is_loopback is true exactly for ::1/128 and for an address in ::ffff:127.0.0.0/104 with p >= 104."
    source := "Lib/ipaddress.py:2277-2279 (super().is_loopback and self.network.is_loopback), :2151-2163, :1110-1120", status := .proven
    prop := ``IfaceLoopback6, thm := some ``ifaceLoopback6_proven
    notes := "IPv4Interface has no such override and answers from the address alone (python/cpython#151785, open), so no refutation is recorded here. Difftest fn iface_extra." },
  { id := "ipaddress-ipv6-mapped", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Address.ipv6_mapped"]
    statement := "For every IPv4 address a, ipv6_mapped is ::ffff:a (_ip 0xffff * 2**32 + a, no scope id), whose ipv4_mapped is a; for every IPv4Interface it raises AddressValueError(\"Unexpected '/' in '::ffff:a/p'\")."
    source := "ipv6_mapped docstring, Lib/ipaddress.py:1402-1410; IPv4Interface.__str__ :1427-1429; IPv6Address.__init__ :1952-1959", status := .proven
    prop := ``Ipv6MappedSpec, thm := some ``ipv6MappedSpec_proven
    notes := "Difftest fn ipv6_mapped (addresses and interfaces)." },
  { id := "ipaddress-ipv6-mapped-total", pyFile := "Lib/ipaddress.py"
    pyFns := ["IPv4Address.ipv6_mapped"]
    statement := "ipv6_mapped returns an IPv6Address for every IPv4Address and every IPv4Interface, which inherits it."
    source := "Doc/library/ipaddress.rst: IPv4Interface inherits all attributes of IPv4Address; ipv6_mapped, Lib/ipaddress.py:1402-1410", status := .refuted
    prop := ``Ipv6MappedTotal, thm := some ``ipv6MappedTotal_refuted, bug := some "ipaddress-ipv6-mapped-interface-raises"
    notes := "IPv4Interface('1.2.3.4/24').ipv6_mapped formats str(self), which ends in /24." },
  { id := "ipaddress-module-getattr", pyFile := "Lib/ipaddress.py"
    pyFns := ["__getattr__"]
    statement := "For every missing name: '__version__' gives '1.0' after the deprecation warning, whose exception (warnings as errors) propagates instead; any other name raises AttributeError(\"module 'ipaddress' has no attribute \" + repr(name))."
    source := "Lib/ipaddress.py:2425-2431", status := .proven
    prop := ``ModuleGetattrSpec, thm := some ``moduleGetattrSpec_proven
    notes := "Names the module defines never reach __getattr__ and are out of scope. Difftest fn getattr (plain and quoted names, warnings ignored or raised)." },
  { id := "ipaddress-net-compare", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork.compare_networks", "_BaseNetwork.__lt__", "_BaseNetwork.__eq__"]
    statement := "For every network and every operand (network, address, interface, object without version): two networks of one version give compare_networks -1 when s < n, else 0 when s == n, else 1, as the operators do (scope ids included); an address, interface or network of another version raises TypeError in compare_networks, a network of another version in __lt__; __lt__ returns NotImplemented for non-networks; __eq__ returns NotImplemented for objects without version and same-version addresses/interfaces, False for other-version ones; compare_networks raises AttributeError(\"'T' object has no attribute 'version'\") for an object without version and AttributeError(\"'IPvNAddress'/'IPvNInterface' object has no attribute 'network_address'\") for a same-version address or interface, whose network attribute compares as a network; unscoped networks compare antisymmetrically."
    source := "Lib/ipaddress.py:708-726, :863-909", status := .proven
    prop := ``NetCompareSpec, thm := some ``netCompareSpec_proven
    notes := "Method level: NotImplemented is returned, Python's reflected-operator fallback is not modelled. Messages embedding str() are compared by class. Difftest fns compare_networks, net_lt, net_eq." },
  { id := "ipaddress-addr-compare", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseAddress.__eq__", "_BaseAddress.__lt__", "IPv6Address.__eq__"]
    statement := "For every IPv4 or IPv6 address and every operand: against an address or interface of its version == is same _ip and, for IPv6, the same scope id, and < is _ip < (scope ignored); against an address or interface of the other version == is False and < raises TypeError; against a network or an object without _ip both return NotImplemented."
    source := "Lib/ipaddress.py:569-584, :2009-2015", status := .proven
    prop := ``AddrCompareSpec, thm := some ``addrCompareSpec_proven
    notes := "Method level (NotImplemented returned; the reflected fallback is not modelled). Difftest fn addr_cmp." },
  { id := "ipaddress-format", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseAddress.__format__"]
    statement := "For every address and interface of either version and every format string: '' gives str(self); a spec ending in 's' gives format(str(self), spec); a full match of (#?)(_?)([xbnX]) gives the max_prefixlen binary digits (b, and n for IPv4) or max_prefixlen/4 hex digits (x, X, and n for IPv6) of int(self), zero-padded, in '_'-separated groups of four with '_', after 0b/0x with '#', upper-cased with the prefix for X; anything else raises TypeError('unsupported format string passed to <class name>.__format__')."
    source := "_BaseAddress.__format__ docstring, Lib/ipaddress.py:613-626; code :627-660"
    status := .proven
    prop := ``AddrFormatSpec, thm := some ``addrFormatSpec_proven
    notes := "Through int.__format__ and str.__format__ as modelled in UnicodeObj.FormatSpec (parse, format_long_internal slow path, insert_thousands_grouping with grouping 4, fill_number); expectedFmt is stated with fixedDigits and group4, independent of that machinery. Difftest fn format." },
  { id := "ipaddress-mixed-type-key", pyFile := "Lib/ipaddress.py"
    pyFns := ["get_mixed_type_key", "_BaseAddress._get_address_key", "_BaseNetwork._get_networks_key"]
    statement := "get_mixed_type_key(obj) is (version, network_address, netmask) for a network, the netmask being p ones then max_prefixlen - p zeros with no scope id and the network address carrying the network's scope id; (version, obj) with obj itself for an address or an interface; NotImplemented for anything else."
    source := "get_mixed_type_key docstring, Lib/ipaddress.py:355-372; code :373-377, :607-608, :911-919"
    status := .proven
    prop := ``MixedKeySpec, thm := some ``mixedKeySpec_proven
    notes := "KeyItem.self is the argument object itself (identity), not a copy. Difftest fn mixed_key." },
  { id := "ipaddress-address-class", pyFile := "Lib/ipaddress.py"
    pyFns := ["_BaseNetwork._address_class"]
    statement := "self._address_class is IPv4Address for an IPv4Network and IPv6Address for an IPv6Network (class attributes that shadow the property); any other receiver of the base property raises NotImplementedError('%200s has no associated address class' % (type(self),)), the class repr right-justified to 200 characters."
    source := "_BaseNetwork._address_class, Lib/ipaddress.py:776-782; IPv4Network :1497, IPv6Network :2296"
    status := .proven
    prop := ``AddressClassSpec, thm := some ``addressClassSpec_proven
    notes := "Class repr per type_repr (Objects/typeobject.c): <class 'module.qualname'>, or <class 'tp_name'> for builtins or a non-str __module__. Difftest fn address_class." },
  { id := "ipaddress-find-address-range", pyFile := "Lib/ipaddress.py"
    pyFns := ["_find_address_range"]
    statement := "Draining _find_address_range(it) for every argument: a non-iterable raises its TypeError; an empty iterable raises RuntimeError('generator raised StopIteration') or the iterator's exception; items whose neighbours all have _ip yield (first, last) of each maximal run of consecutive _ip values in order, the last one dropped when the iterator then raises; at the first neighbour pair where one lacks _ip, the runs closed before it, then AttributeError for the right one if it lacks _ip, else the left one."
    source := "_find_address_range docstring, Lib/ipaddress.py:161-170; code :171-178"
    status := .proven
    prop := ``FindRangeSpec, thm := some ``findRangeSpec_proven
    notes := "runs is an independent right-to-left grouping; the generator groups left to right. Smoke-tested on 3.15.2 (20000 cases with networks, ints and iterator errors). Difftest fn find_range." },
  { id := "ipaddress-collapse-cover", pyFile := "Lib/ipaddress.py"
    pyFns := ["collapse_addresses", "_collapse_addresses_internal", "_find_address_range",
      "summarize_address_range"]
    statement := "For addresses, interfaces and networks of one version without scope ids, collapse_addresses returns a generator that yields the canonical cover of their union (valid unscoped networks, ascending, disjoint, covering exactly the arguments' integers, none whose parent block is wholly covered) and ends."
    source := "collapse_addresses docstring, Lib/ipaddress.py:302-322; code :324-352, :252-298"
    status := .proven, prop := ``CollapseCover, thm := some ``collapseCover_proven
    notes := "End to end through the mirror, for every order set(ips) may iterate in (SetOrder ord): the split loop, set() (dedupPy, == a decidable equality here), sorted() (CPython's list.sort, ListSort.listSortImplF pyLt on the set's order; sortOp_good: Python's < is the strict total order opLt on unscoped addresses and interfaces of one version, addresses by _ip, then interfaces by network, prefix length, _ip, an integer key opKey, so the sort raises nothing and returns the one sorted list isortB opLt, whatever the set's order), _find_address_range (FindRangeSpec), summarize_address_range (SummarizeGenSpec, the run's first <= last in that order), and _collapse_addresses_internal (CollapseMerge.lean: one value per supernet key, union of stack and dict preserved, fuel 2*len+1 enough; the skip loop keeps the networks no earlier one contains; the dyadic argument no_small_cover). The conclusion admits one list (collapseCover_unique, canonOut_unique), so it fixes the result. Smoke-tested on 3.15.2: 60000 cases (3 seeds) against an independent computation of the maximal aligned blocks. Difftest fns collapse and collapse_internal check the mirror."},
  { id := "ipaddress-collapse-internal-cover", pyFile := "Lib/ipaddress.py"
    pyFns := ["_collapse_addresses_internal"]
    statement := "_collapse_addresses_internal(nets), drained, for valid networks of one version without scope ids in any order with any repetitions, ends without an exception and yields the canonical cover of their union (valid unscoped networks, ascending, disjoint, covering exactly the arguments' integers, none whose parent block is wholly covered), the only list with these properties."
    source := "_collapse_addresses_internal docstring, Lib/ipaddress.py:253-275; code :277-298"
    status := .proven, prop := ``CollapseInternalCover, thm := some ``collapseInternalCover_proven
    notes := "Merge loop (:279-288): mergeLoop_ok keeps (supernet(v), v) entries with distinct keys and the union of stack and dict values; sibling_union for a merge, /0 included (its key is itself). Sort (:291): sorted() (Python/bltinmodule.c:2745-2775) runs list.sort, modelled at every length by ListSort.listSortImplF (list_sort_impl, Objects/listobject.c:2965-3227: count_run, binarysort, merge_collapse, merge_lo/merge_hi with galloping, merge_force_collapse); netSort_one (CollapseSortF.lean, via the refinement SortRefine.listSortImplF_ref and the key network address*256+prefix length) shows it raises nothing and returns the (network address, prefix length) order for distinct values. Skip loop (:291-298): skipLoop_none. Maximality: no_small_cover, from distinct supernet keys. Uniqueness: canonOut_unique. Smoke-tested on 3.15.2: 60000 cases (3 seeds) of shuffled, repeated networks against an independent computation of the maximal aligned blocks. Difftest fn collapse_internal checks the mirror." },
  { id := "ipaddress-collapse-scoped-merge", pyFile := "Lib/ipaddress.py"
    pyFns := ["collapse_addresses", "_collapse_addresses_internal"]
    statement := "For networks of one version, whatever their scope ids, collapse_addresses returns a generator that ends without an exception and yields networks covering exactly the integers the arguments cover."
    source := "collapse_addresses docstring, Lib/ipaddress.py:302-322"
    status := .refuted
    prop := ``CollapseUnion, thm := some ``collapseUnion_refuted
    bug := some "ipaddress-collapse-scoped-merge"
    notes := "collapse_addresses([IPv6Network('fe80::%a/64'), IPv6Network('fe80::/64')]) yields IPv6Network('fe80::/63'): the dict key supernet() has no scope id, existing != net (:285) compares it, so the two copies merge as siblings. Computed by decide on the model; reproduced on 3.15.2 and main." },
  { id := "ipaddress-collapse-scoped-ifaces", pyFile := "Lib/ipaddress.py"
    pyFns := ["collapse_addresses", "_find_address_range"]
    statement := "collapse_addresses on well-formed IPv6 interfaces, whatever their scope ids, does not raise at the call."
    source := "collapse_addresses docstring, Lib/ipaddress.py:302-322 (TypeError only for mixed versions)"
    status := .refuted
    prop := ``CollapseIfacesNoRaise, thm := some ``collapseIfacesNoRaise_refuted
    bug := some "ipaddress-scoped-address-ordering"
    notes := "collapse_addresses([IPv6Interface('::%a/64'), IPv6Interface('::1/65')]) raises ValueError('last IP address must be greater than first'): the scoped interface order is not a strict weak order (gh-151769, duplicate), neither is < the other, so when set(ips) iterates '::%a/64' first (CPython's set does for these two; interface hashes are of ints) list.sort keeps it first (sortF_const: a comparison answering False everywhere leaves the list as it is), _find_address_range pairs them and summarize_address_range refuses because '::%a/64' > '::1/65'. The statement quantifies over every set order, so the refutation shows one (id) where it fails; computed by decide on the model's steps; reproduced on 3.15.2 and main." },
  { id := "ipaddress-collapse-all", pyFile := "Lib/ipaddress.py"
    pyFns := ["collapse_addresses"]
    statement := "collapse_addresses on any iterable: a non-iterable raises iter()'s TypeError; the split loop raises at the first offending item, AttributeError('<type>' object has no attribute '_prefixlen') for a non-IP object, TypeError('<item> and <ips[-1]> are not of the same version') for an address, interface or one-address network after one of the other version, TypeError('<item> and <nets[-1]> ...') for a larger network after one of the other version; items that pass and an iterable that then raises propagate its exception; addresses and networks of one version without scope ids give the canonical cover of their union; unscoped addresses of one version with larger networks of the other give a generator that yields nothing and raises TypeError('<a> and <b> are not of the same version'), a a network of the addresses' version holding one of their integers, b one of the networks' version holding one of the networks."
    source := "collapse_addresses, Lib/ipaddress.py:301-352 (checks :325-342, sorted at :291 via _BaseNetwork.__lt__ :708-718)"
    status := .proven, prop := ``CollapseAll, thm := some ``collapseAll_proven
    notes := "CollapseCover ∧ CollapseSplitErrors ∧ CollapseIterErrors ∧ CollapseMixedDeferred (CollapseMixed.lean). The split errors fix the message to the last element of the list (getLastD), not the first, and the first offending item (pre passes, post arbitrary). The deferred case runs the mirror end to end: set, sorted, _find_address_range, summarize_address_range, then _collapse_addresses_internal(addrs + nets), whose merge loop pops the nets first (mergeLoop_blocks: the dict is the nets' entries then the addresses'), and CollapseInternalBlocks fixes the left operand's version through CPython's list.sort at every length (ListSort.listSortImplF; SortCross.sortF_cross: while nothing raises every run holds one version and the array keeps the versions where they stood, count_run and binarysort compare a later item on the left with an earlier one, and merge_at's first comparison is gallop_right of the right run's first item in the left run, :2650). The exact exception (which pair) is ipaddress-collapse-all-exact. Wrong functions rejected: raising at call for the deferred case, returning .ok ([], none) on two versions, naming ips[0] instead of ips[-1], swapping the operands of the deferred TypeError, raising AttributeError for every object. Smoke-tested on 3.15.2: 40000 random lists (2 seeds) for the split errors and deferred case; 12000 two-version lists up to 600 networks (3 seeds, 10088 with at least 64 dict values), the block case never with the networks' version on the left. Difftest fn collapse with interleaved and block mixed-version lists of up to 160 items." },
  { id := "ipaddress-collapse-internal-all", pyFile := "Lib/ipaddress.py"
    pyFns := ["_collapse_addresses_internal"]
    statement := "_collapse_addresses_internal(nets), drained: an iterable that raises propagates its exception and yields nothing; valid networks of one version without scope ids give the canonical cover of their union; valid networks (scope ids allowed) of which two differ in version yield nothing and raise TypeError('<a> and <b> are not of the same version') with a, b of different versions each holding an argument; for a block of one version followed by a block of the other, a has the first block's version."
    source := "_collapse_addresses_internal, Lib/ipaddress.py:252-298; _BaseNetwork.__lt__ :708-718; list.sort Objects/listobject.c:2965-3227"
    status := .proven, prop := ``CollapseInternalAll, thm := some ``collapseInternalAll_proven
    notes := "list(addresses) passes the iterable's exception on; CollapseInternalCover; CollapseInternalMixed and CollapseInternalBlocks at every length through ListSort.listSortImplF (list_sort_impl, Objects/listobject.c:2965-3227). mergeLoop_any: every dict value is a valid network holding an argument, each width present survives, fuel 2*len+1 suffices. SortCross.sortF_cross, for any comparison that answers within a version and raises across (Cmp; it need not be an order, so scoped IPv6 networks, gh-151769, are covered): while nothing raises, every pending run holds one version (count_run, binarysort and merge_at compare a new item with one of its run, two runs of one version merge without raising), so with two versions present the sort raises, and the raising comparison has on its left an item standing after its right operand in the array, so for the caller's blocks (ys's entries first in the dict) the left operand has xs's version. Wrong functions rejected: yielding the cover of one version, ([], none), a TypeError naming two networks of one version, the right block's version on the left. Smoke-tested on 3.15.2: 12000 random two-version lists (3 seeds) up to 600 networks, 30% with scoped IPv6 networks, always raising, block order never reversed. Difftest fn collapse_internal with mixed versions and scoped networks." },
  { id := "ipaddress-collapse-internal-all-exact", pyFile := "Lib/ipaddress.py"
    pyFns := ["_collapse_addresses_internal"]
    statement := "_collapse_addresses_internal(nets), drained: an iterable that raises propagates its exception and yields nothing; valid networks of one version without scope ids give the canonical cover of their union; valid networks of which two differ in version, any number of them in any order, scope ids allowed, yield nothing and raise exactly the exception sorted() raises on the dict values the merge loop leaves, in dict order: TypeError('<a> and <b> are not of the same version') with a.__lt__(b) the first comparison between networks of different versions that CPython's list.sort makes (count_run, binarysort, merges, gallops), a and b dict values of different versions each holding an argument."
    source := "_collapse_addresses_internal, Lib/ipaddress.py:252-298; _BaseNetwork.__lt__ :708-718; sorted Python/bltinmodule.c:2745-2775; list.sort Objects/listobject.c:2965-3227"
    status := .proven, prop := ``CollapseInternalAllExact, thm := some ``collapseInternalAllExact_proven
    notes := "The generator's exception is stated as (ListSort.listSortImplF netLtPy (d.map (·.2)) false).2, the project's model of list.sort at every length (no 64 cut-off), run on the dict d that mergeLoop builds (mergeLoop_any with MG: valid, each inside an argument). No order assumption: on scoped IPv6 networks __lt__ within a version is not a strict weak order; that the sort raises comes from SortCross.sortF_cross through sort_vmsg (for any comparison that answers within a version and raises across, the fallible timsort raises the exception of a cross-version pair whenever two values differ in version), and the exception stated is whatever listSortImplF returns, its first failing comparison. Wrong functions rejected: ([], none), any fixed pair of versions, the first two values of different versions in dict order (the reviewer's [2::/64, ::/64, 3.0.0.0/32, 1.0.0.0/32] gives '3.0.0.0/32 and ::/64'), the same with scope ids ([1.0.0.0/32, 3.0.0.0/32, ::%a/64, 2::/64] gives '3.0.0.0/32 and ::%a/64', not '1.0.0.0/32 and 2::/64'), the cover of one version. Smoke-tested on 3.15.2: 12000 random two-version unscoped lists (3 seeds), up to 600 networks, 10088 with at least 64 dict values, and 5894 lists (3 seeds) with scope ids on half the IPv6 networks, the generator's message equal to sorted() of the dict values every time; the difftest (3 seeds x 50000) runs the model on mixed lists of 64 and more items too (175-212 per seed), 100% agreement. Difftest fn collapse_internal with mixed versions." },
  { id := "ipaddress-collapse-all-exact", pyFile := "Lib/ipaddress.py"
    pyFns := ["collapse_addresses"]
    statement := "collapse_addresses on any iterable: a non-iterable raises iter()'s TypeError; the split loop raises at the first offending item (AttributeError for a non-IP object, TypeError naming the item and ips[-1] or nets[-1]); items that pass and an iterable that then raises propagate its exception; addresses and networks of one version without scope ids give the canonical cover of their union; address-like items (addresses, interfaces, one-address networks) of one version with larger networks of the other, scope ids allowed on addresses and networks, give the generator _collapse_addresses_internal(addrs + nets), addrs the summaries of the addresses (set, sorted, _find_address_range, summarize_address_range), which yields nothing and raises exactly the exception list.sort raises on the dict values of addrs + nets; with scoped interfaces among them too, the call raises ValueError('last IP address must be greater than first') or the same holds for some addrs covering exactly the addresses' integers."
    source := "collapse_addresses, Lib/ipaddress.py:301-352 (checks :325-342, summaries :343-350, sorted at :291 via _BaseNetwork.__lt__ :708-718)"
    status := .proven, prop := ``CollapseAllExact, thm := some ``collapseAllExact_proven
    notes := "CollapseCover ∧ CollapseSplitErrors ∧ CollapseIterErrors ∧ CollapseMixedExact (CollapseMixed.lean). The split errors fix the message to the last element of the list (getLastD) and the first offending item. CollapseMixedExact, first conjunct (no item an interface with a scope id; scoped IPv6Address and scoped /128 IPv6Network allowed): runs the mirror end to end, addrsOf (set, sorted, _find_address_range, summarize_address_range) returns networks of the addresses' version covering exactly their integers (scoped addresses compare on _ip alone, :576-584, so the sort is by a strict weak order, isortB_sorted; equal _ips under other scope ids start runs of their own and are summarized from their _ips, notSumGtA, so addrs does not depend on the set's order), collapseAddresses returns collapseInternal of (addrs ++ nets), and its exception is the one ListSort.listSortImplF (list.sort at every length) raises on the merge loop's dict values (collapseInternalExact_proven, MixedOut). Second conjunct (any scope ids): ValueError at the call or MixedOut for some addrs (addrs_gen: the runs of any order are consecutive, so summarize_address_range either refuses or covers the run). Both conjuncts hold for every order set(ips) may iterate in (SetOrder; sorted() is ListSort.listSortImplF pyLt on that order, sortOp_weak and sortF_total). With scoped interfaces the order is not a strict weak order (gh-151769, ipaddress-collapse-scoped-ifaces), so which disjunct holds depends on the set's order; ipaddress-collapse-total pins it for each order. Wrong functions rejected: raising at call for the deferred case, returning .ok ([], none), naming ips[0] instead of ips[-1], the first cross-version pair in dict order instead of list.sort's (the reviewer's [IPv4Address('1.0.0.0'), IPv4Address('3.0.0.0'), IPv6Network('::/64'), IPv6Network('2::/64')] gives '3.0.0.0/32 and ::/64', and with '::%a/64' '3.0.0.0/32 and ::%a/64'), and summarizing merged intervals instead of the runs, or dropping scoped addresses, for scoped addresses. Smoke-tested on 3.15.2 as for ipaddress-collapse-internal-all-exact, plus 24000 random lists (PYTHONHASHSEED 0, 1, 7, 12345, 3 seeds each, up to 600 items) with scoped IPv6 addresses and scoped /128 networks among unscoped address-like items of one version and networks of the other: the generator's message equal every time to that of _collapse_addresses_internal on an independent recomputation of addrsOf plus the networks; 24000 more with scoped /128 interfaces: 916 ValueError at the call, the rest the deferred TypeError. Difftest fn collapse with interleaved and block mixed-version lists, scope ids on IPv6 addresses and one-address networks." },
  { id := "ipaddress-collapse-internal-total", pyFile := "Lib/ipaddress.py"
    pyFns := ["_collapse_addresses_internal"]
    statement := "_collapse_addresses_internal(addresses), drained, on every input: a non-iterable raises iter()'s TypeError; an iterable that raises passes its exception on and yields nothing; for every list of valid networks (either version, any scope ids, any length, any repetitions) the merge loop ends with a dict d (mergeLoop, the source's key and insertion order), each entry (supernet(v), v) with v a valid network containing an argument, d non-empty for a non-empty argument, and the outcome is exactly: if list.sort (ListSort.listSortImplF with _BaseNetwork.__lt__) raises on d's values in dict order, nothing yielded and that exception, else the networks the loop of :291-298 yields from the sorted values (skipLoop) and no exception; on one version the sort raises nothing and returns a permutation, so the generator ends without exception and yields at least one network for a non-empty argument; on two versions it yields nothing and raises TypeError('<a> and <b> are not of the same version') for two dict values of different versions."
    source := "_collapse_addresses_internal docstring, Lib/ipaddress.py:253-275; code :277-298; sorted Python/bltinmodule.c:2745-2775; list.sort Objects/listobject.c:2965-3227"
    status := .proven, prop := ``CollapseInternalTotal, thm := some ``collapseInternalTotal_proven
    notes := "One statement for every list of valid networks, no case left to a disjunction or an existential cover: the outcome is pinned to the source's three steps (merge dict, list.sort at every length, skip loop), and on top the one-version and two-version facts. Proof (CollapseTotal.lean, internalOut_of): mergeLoop_any (every value MG: valid and containing an argument; each width present survives; fuel 2*len+1 enough), sortF_total (Refines with no exception: a comparison that answers within a version makes listSortImplF raise nothing and permute, ListSort.sortPermOnError_proven), SortCross.sort_vmsg for two versions. CollapseInternalCover pins the one-version unscoped list further (the canonical cover). Wrong functions rejected: yielding nothing or ([], none) on scoped one-version lists (list(_collapse_addresses_internal([IPv6Network('::%a/64')])) is [IPv6Network('::%a/64')]: d = [(::/63, ::%a/64)], one value, yielded), the first cross-version pair in dict order, any fixed cover. Smoke-tested on 3.15.2: 51000 lists (3 seeds, PYTHONHASHSEED 11-13) of up to 230 networks of both versions, half with IPv6 scope ids, against an independent transcription (merge loop over a list of entries, Python's sorted(), skip loop on broadcast integers): equal every time, 24378 raising; every one-version list ended without exception and yielded at least one network. Difftest fn collapse_internal." },
  { id := "ipaddress-collapse-total", pyFile := "Lib/ipaddress.py"
    pyFns := ["collapse_addresses", "_collapse_addresses_internal", "_find_address_range"]
    statement := "collapse_addresses(addresses) on every input, for every order set(ips) may iterate in: a non-iterable raises iter()'s TypeError; for objects as the constructors build them, either the first item x to fail the split loop's checks after items pre that pass makes the call raise exactly splitErr pre x (TypeError naming x and ips[-1] or nets[-1], or AttributeError '_prefixlen'), or all pass and an iterable that then raises e makes the call raise e, or else set(ips) keeps the distinct addresses s, list.sort on s in the set's order raises nothing and gives a permutation L, and with the ranges _find_address_range yields from L (ends of the maximal runs of consecutive _ip): no range has first > last when no item is a scoped interface; a range with first > last makes the call raise exactly ValueError('last IP address must be greater than first'); otherwise the call returns the generator _collapse_addresses_internal(addrs + nets), addrs the concatenated summaries of the ranges (valid networks), whose outcome is exactly InternalOut's (the merge dict, list.sort's exception or the skip loop's yields)."
    source := "collapse_addresses docstring, Lib/ipaddress.py:302-322; code :324-352; summarize_address_range :229-230; _collapse_addresses_internal :277-298"
    status := .proven, prop := ``CollapseTotal, thm := some ``collapseTotal_proven
    notes := "One statement for every input list and every set order (SetOrder ord: CPython's set iterates in its hash table's order, which the model takes as a parameter; the statement holds for each permutation, so it pins the outcome wherever the order cannot matter, and in the 35 of 21982 small smoke cases where it can, all have scoped interfaces, gh-151769). The model's sorted(set(ips)) is CPython's list.sort (ListSort.listSortImplF pyLt) on that order. Proof (CollapseTotal.lean): split_first and splitErr_eq from CollapseSplitErrors (the first failing prefix, by the three checks); collapseIterErrors; dedupPy_eq with pyEq_any (== is object equality on addresses and interfaces of one version, scope ids included); sortF_total (pyLt never raises on them); sortOp_weak and notSumGtA for the no-scoped-interface clause (opLt as an integer key, ListSort.sortCore_eq and stableSort_spec); extend_exact (findRangeSpec, run_sum, per range ValueError iff SumGt) ; internalOut_of for the generator. Wrong functions rejected: raising ValueError whenever a scoped interface is present (collapse_addresses([IPv6Interface('::%a/64'), IPv4Network('1.0.0.0/8')]): one range, first > last false, the generator raises TypeError('::/128 and 1.0.0.0/8 are not of the same version')), returning .ok ([], none) for [IPv6Address('::%a')] (yields IPv6Network('::/128')), naming ips[0], raising at the call for mixed versions. Smoke-tested on 3.15.2: 51000 random lists (3 seeds, PYTHONHASHSEED 11-13) up to 380 items, a third with IPv6 scope ids on addresses, interfaces and networks, two versions, repetitions, non-IP objects, against an independent transcription of the statement with the set's actual order: equal every time (593 ValueErrors at the call); for the 21982 that pass the split loop with at most 5 distinct addresses, the statement run on every permutation of the set contained CPython's outcome every time. Difftest fn collapse carries CPython's set order (setord) so the model runs on it, scoped interfaces included." },
]

end PyLean.Ipaddress
