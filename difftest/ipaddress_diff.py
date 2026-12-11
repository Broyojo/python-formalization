"""Differential test: Lean model of ipaddress vs. the running CPython.

Usage: python3 difftest/ipaddress_diff.py [--cases N] [--seed S]

Exits non-zero on any mismatch. See difftest/common.py.
"""

import ipaddress
import warnings

import common

NET = {32: ipaddress.IPv4Network, 128: ipaddress.IPv6Network}
ADDR = {32: ipaddress.IPv4Address, 128: ipaddress.IPv6Address}
MAX_LIST = 1 << 12  # skip cases whose output would be larger than this


def edge_addr(rng, bits):
    top = (1 << bits) - 1
    k = rng.randrange(bits + 1)
    return rng.choice([
        0, 1, top, top - 1, 1 << k, (1 << k) - 1, min(top, (1 << k) + 1),
        rng.randrange(top + 1), rng.randrange(top + 1),
    ]) & top


def edge_prefix(rng, bits):
    return rng.choice([0, 1, bits - 1, bits, rng.randrange(bits + 1), rng.randrange(bits + 1)])


def rand_net(rng, bits):
    p = edge_prefix(rng, bits)
    mask = ((1 << bits) - 1) ^ (((1 << bits) - 1) >> p)
    return (edge_addr(rng, bits) & mask, p)


SCOPES = ["1", "eth0", "x y", "a.b"]


def rand_scope(rng, bits, p=0.3):
    """A scope id for an IPv6 network address or address, or None."""
    if bits != 128 or rng.random() >= p:
        return None
    return rng.choice(SCOPES)


def rand_snet(rng, bits):
    """A network as [addr, prefixlen, scope]."""
    a, p = rand_net(rng, bits)
    return [a, p, rand_scope(rng, bits)]


# Ints around the int/str digit limit (4300 digits), which the error messages format with %d/%r.
# JSON cannot carry them (json.dumps hits the same limit), so they travel as [sign, k, d] for
# sign * 10**k + d; `big` turns that back into the int.
def gen_big(rng):
    return [rng.choice([1, -1]), rng.choice([4299, 4299, 4300, 4300, 4301, 5000]),
            rng.choice([0, 0, 1, -1, 12345])]


def big(x):
    return x[0] * 10**x[1] + x[2] if isinstance(x, list) else x


def edge_int(rng, lo, hi):
    return rng.choice([lo, hi, lo - 1, hi + 1, 0, 1, -1, rng.randint(lo, hi)])


V4_PIECES = ["0", "1", "9", "10", "99", "100", "199", "255", "256", "300", "999", "1000", "00", "01",
             "001", "010", "0x1", "-1", "+1", " 1", "1 ", "", "a", "\u0663", "\uff11", "1\n", "25\u0665",
             "2\u00b2", "'", "\\"]


def gen_v4(rng):
    k = rng.random()
    if k < 0.3:
        n = rng.choice([0, 1, 255, 256, 2**24, 2**32 - 1, rng.randrange(2**32)])
        return ["str", str(ipaddress.IPv4Address(n))]
    if k < 0.75:
        parts = [rng.choice(V4_PIECES) if rng.random() < 0.4 else str(rng.randrange(256))
                 for _ in range(rng.choice([4, 4, 4, 3, 5, 1, 0]))]
        s = ".".join(parts)
        if rng.random() < 0.05:
            s = s.replace(".", "/", 1)
        if rng.random() < 0.05:
            s = s + rng.choice(["\n", " ", ".", "%"])
        return ["str", s]
    if k < 0.88:
        if rng.random() < 0.15:
            return ["int", gen_big(rng)]
        return ["int", rng.choice([-1, 0, 2**32 - 1, 2**32, -(2**40), 2**64, rng.randrange(2**32)])]
    return ["bytes", [rng.randrange(256) for _ in range(rng.choice([4, 4, 3, 5, 0, 16]))]]


def gen_mask(rng):
    k = rng.random()
    if k < 0.3:
        p = rng.randint(0, 40)
        return rng.choice(["", "0", "00"]) + str(p) if rng.random() < 0.2 else str(p)
    if k < 0.75:
        p = rng.randint(0, 32)
        m = ((1 << 32) - 1) ^ (((1 << 32) - 1) >> p)
        if rng.random() < 0.5:
            m ^= (1 << 32) - 1
        if rng.random() < 0.2:
            m ^= 1 << rng.randrange(32)
        return str(ipaddress.IPv4Address(m))
    if k < 0.9:
        return str(ipaddress.IPv4Address(rng.randrange(1 << 32)))
    return rng.choice([" 24", "24 ", "+24", "-1", "", "\u0662\u0664", "1.2.3", "255.255.255.0.0",
                       "0x18", "1e1", "255.255.255.00", "'", "24\n"])


def gen_slash_mask(rng):
    """A mask string for the tuple form `(addr, mask)`, often holding '/', which reaches
    `_BaseV4._ip_int_from_string` without `IPv4Address`'s '/' check."""
    q = gen_mask(rng)
    k = rng.random()
    if k < 0.35:
        return q + "/" + str(rng.randint(0, 33))
    if k < 0.5:
        i = rng.randrange(len(q) + 1)
        return q[:i] + "/" + q[i:]
    if k < 0.65:
        return rng.choice(["255.0.0.0/8", "/", "//", "8/", "/8", "255.255.255.0/24", "0.0.0.255/0.0.0.255",
                           "255.0.0.0/255.0.0.0", "255.255.0.0/", "/255.255.0.0", "1/2.3.4", "1.2/3.4"])
    return q


V6_TOKS = ["0", "1", "ffff", "FFFF", "0000", "00000", "12345", "abcd", "g", "", "db8", "001",
           "1.2.3.4", "01.2.3.4", "255.255.255.255", "1.2.3", "300.1.1.1", " 1", "a.b"]


def gen_v6(rng):
    k = rng.random()
    if k < 0.35:
        n = rng.choice([0, 1, 2**128 - 1, 0xffff00000000 | rng.randrange(2**32), rng.randrange(2**128),
                        rng.randrange(2**16) << (16 * rng.randrange(8)),
                        int("".join(rng.choice(["0000", "%04x" % rng.randrange(65536)]) for _ in range(8)), 16)])
        s = str(ipaddress.IPv6Address(n))
        if rng.random() < 0.3:
            s = ipaddress.IPv6Address(n).exploded
        if rng.random() < 0.2:
            s = s.upper()
    else:
        parts = [rng.choice(V6_TOKS) for _ in range(rng.randint(1, 11))]
        s = ":".join(parts)
        if rng.random() < 0.3:
            s = s.replace(":", "::", 1)
    if rng.random() < 0.15:
        s += "%" + rng.choice(["eth0", "1", "", "a%b", "x y", "a/b", "/"])
    if rng.random() < 0.05:
        i = rng.randrange(len(s) + 1)
        s = s[:i] + "/" + s[i:]
    if rng.random() < 0.03:
        s = rng.choice(["", "::/1", "1" * 46, "1:" * 60, "%", "::%", "::1%a/b", "fe80::%eth0/64"])
    return s


def gen_iface(rng, bits, ip=None):
    """An interface: address, scope id (IPv6) and prefix length."""
    if ip is None:
        ip = edge_addr(rng, bits)
    p = edge_prefix(rng, bits)
    if rng.random() < 0.3:
        # no host bits, so a scope id stays on the network address
        ip &= ((1 << bits) - 1) ^ (((1 << bits) - 1) >> p)
    return {"k": "iface", "bits": bits, "ip": ip, "scope": rand_scope(rng, bits, 0.4), "prefixlen": p}


def gen_operand(rng, bits):
    """An address, an interface, a network of either version, or an object without `version`."""
    k = rng.random()
    if k < 0.15:
        return {"k": "other", "ty": rng.choice(["int", "NoneType"])}
    b = bits if rng.random() < 0.75 else (160 - bits)
    if k < 0.4:
        return {"k": "addr", "bits": b, "ip": edge_addr(rng, b), "scope": rand_scope(rng, b)}
    if k < 0.55:
        return gen_iface(rng, b)
    return {"k": "net", "bits": b, "net": rand_snet(rng, b)}


# --- collapse_addresses, _find_address_range, _collapse_addresses_internal, __format__,
# --- get_mixed_type_key, _address_class

ITER_ERRS = [["ValueError", "boom"], ["KeyError", "'k'"], ["TypeError", "bad item"]]


def region_item(rng, bits, base, span):
    """An unscoped address, interface, one-address network or network near `base`."""
    top = (1 << bits) - 1
    ip = (base + rng.randrange(span)) & top
    k = rng.random()
    if k < 0.3:
        return {"k": "addr", "bits": bits, "ip": ip, "scope": None}
    if k < 0.45:
        p = rng.choice([bits, bits - 1, bits - 4, rng.randint(max(0, bits - 12), bits), rng.randint(0, bits)])
        return {"k": "iface", "bits": bits, "ip": ip, "scope": None, "prefixlen": p}
    if k < 0.6:
        return {"k": "net", "bits": bits, "net": [ip, bits, None]}
    r = rng.random()
    p = bits - rng.randint(1, max(1, span.bit_length() - 3)) if r < 0.88 else rng.randint(0, bits) if r < 0.97 else 0
    mask = top ^ (top >> p)
    return {"k": "net", "bits": bits, "net": [ip & mask, p, None]}


def gen_region(rng, bits):
    span = rng.choice([4, 16, 64, 256, 4096])
    top = (1 << bits) - 1
    base = rng.choice([0, top - span + 1, edge_addr(rng, bits) & ~(span - 1) & top,
                       rng.randrange(top + 1) & ~(span - 1) & top])
    return base, span


def gen_iterable(rng, items):
    r = rng.random()
    if r < 0.04:
        return {"notiter": rng.choice(["int", "NoneType"])}
    return {"items": items, "err": rng.choice(ITER_ERRS) if r < 0.15 else None}


def gen_collapse(rng):
    fn = rng.choice(["collapse", "collapse", "collapse", "collapse_internal", "find_range"])
    bits = rng.choice([32, 128])
    base, span = gen_region(rng, bits)
    # mostly short lists; some long enough that list.sort merges runs (64 or more values)
    n = rng.randint(0, 10) if fn == "find_range" or rng.random() < 0.9 else rng.randint(40, 160)
    items = [region_item(rng, bits, base, span) for _ in range(n)]
    if fn == "collapse_internal":
        items = [x if x["k"] == "net" or rng.random() < 0.1 else {"k": "net", "bits": bits, "net": [x["ip"], bits, None]}
                 for x in items]
    if fn == "find_range" and rng.random() < 0.6:
        # runs of consecutive ints, addresses and interfaces
        start, items = base, []
        for _ in range(rng.randint(1, 4)):
            start = (start + rng.choice([1, 2, 3, 5])) & ((1 << bits) - 1)
            for i in range(rng.randint(1, 4)):
                ip = (start + i) & ((1 << bits) - 1)
                items.append({"k": "addr", "bits": bits, "ip": ip, "scope": None} if rng.random() < 0.7 else
                             {"k": "iface", "bits": bits, "ip": ip, "scope": None, "prefixlen": rng.randint(0, bits)})
            start += 4
    if rng.random() < 0.15:
        ob = 160 - bits
        b2, s2 = gen_region(rng, ob)
        items.insert(rng.randint(0, len(items)), region_item(rng, ob, b2, s2))
    if fn != "find_range" and rng.random() < 0.2:
        # several objects of the other version, interleaved or as a block, sometimes many
        ob = 160 - bits
        b2, s2 = gen_region(rng, ob)
        more = [region_item(rng, ob, b2, s2) for _ in range(rng.randint(1, 8) if rng.random() < 0.8 else rng.randint(40, 160))]
        if fn == "collapse_internal":
            more = [x if x["k"] == "net" else {"k": "net", "bits": ob, "net": [x["ip"], ob, None]} for x in more]
        mode = rng.random()
        if mode < 0.35:
            items = items + more
        elif mode < 0.55:
            items = more + items
        else:
            for x in more:
                items.insert(rng.randint(0, len(items)), x)
    if rng.random() < 0.08:
        items.insert(rng.randint(0, len(items)), {"k": "other", "ty": rng.choice(["int", "NoneType"])})
    if fn != "collapse_internal" and rng.random() < 0.15:
        # scope ids on IPv6 addresses, one-address networks and interfaces (whose order with scope
        # ids depends on the set's iteration order: the case carries CPython's, "setord")
        for x in items:
            if x.get("bits") == 128 and rng.random() < 0.5:
                sc = rng.choice(["a", "b", "eth0"])
                if x["k"] == "addr":
                    x["scope"] = sc
                elif x["k"] == "net" and x["net"][1] == 128:
                    x["net"][2] = sc
                elif x["k"] == "iface" and rng.random() < 0.6:
                    x["scope"] = sc
        if rng.random() < 0.5:
            # the same integers again under other scope ids
            for x in [y for y in items if y.get("k") == "addr" and y.get("bits") == 128][:8]:
                items.insert(rng.randint(0, len(items)), dict(x, scope=rng.choice([None, "a", "eth0"])))
    if fn != "find_range" and rng.random() < 0.06:
        # scoped IPv6 networks: two networks only, so no set and at most two values to sort
        bits = 128
        a, p = rand_net(rng, 128)
        q = max(0, min(128, p + rng.choice([0, 0, 1, -1])))
        top = (1 << 128) - 1
        b = a & (top ^ (top >> q))
        if rng.random() < 0.4 and p > 0:
            b, q = a ^ (1 << (128 - p)), p
        items = [{"k": "net", "bits": 128, "net": [a, p, rng.choice(["a", "eth0"])]},
                 {"k": "net", "bits": 128, "net": [b, q, rng.choice([None, "a"])]}]
        rng.shuffle(items)
    it = gen_iterable(rng, items)
    case = {"mod": "ipaddress", "fn": fn, "bits": bits, "it": it}
    if fn == "collapse" and "items" in it:
        case["setord"] = set_order(it["items"])
    return case


def set_order(items):
    """The order in which `set(ips)` (Lib/ipaddress.py:345) iterates, in this process, as indices into
    the deduplicated `ips` in insertion order (the set keeps the first of equal objects); None when the
    split loop would stop first."""
    ips = []
    for o in items:
        x = make_operand(o)
        if isinstance(x, ipaddress._BaseAddress):
            ips.append(x)
        elif isinstance(x, ipaddress._BaseNetwork):
            if x._prefixlen == x.max_prefixlen:
                ips.append(x.network_address)
        else:
            return None
    if len({x.version for x in ips}) > 1:
        return None
    ins = []
    for x in ips:
        if not any(k == x for k in ins):
            ins.append(x)
    idx = []
    for x in set(ips):
        i = next((i for i, k in enumerate(ins) if k is x), None)
        if i is None:
            return None
        idx.append(i)
    return idx


FMT_POOL = ["", "s", "b", "x", "X", "n", "#b", "#x", "#X", "#n", "_b", "_x", "_X", "_n", "#_b", "#_x", "#_X",
            "#_n", "_#x", "20s", ">20s", "<20s", "^21s", "*^30s", ".3s", ".0s", "40.5s", "=s", "+s", " s", "-s",
            "#s", "zs", ",s", "_s", "05s", "010s", "xs", "d", "10", ">20", "", "o", "c", "e", "%", " ", "\n",
            "x\n", "#", "_", "##x", "__x", "bx", "s ", "S", "0s", "x" * 3, "és", "0>5s", "1" * 25 + "s",
            "<<10s", ".s", ".,s", "._s", ",_s", "_,s", "10,s", "q<5s"]


def gen_format(rng):
    bits = rng.choice([32, 128])
    ip = edge_addr(rng, bits)
    obj = ({"k": "addr", "bits": bits, "ip": ip, "scope": rand_scope(rng, bits)} if rng.random() < 0.6
           else gen_iface(rng, bits, ip))
    if rng.random() < 0.8:
        fmt = rng.choice(FMT_POOL)
    else:
        fmt = "".join(rng.choice("#_xbnXs0123456789<>^=+- ,.z%dSé") for _ in range(rng.randint(0, 5)))
    return {"mod": "ipaddress", "fn": "format", "bits": bits, "obj": obj, "fmt": fmt}


def gen_keys(rng):
    bits = rng.choice([32, 128])
    if rng.random() < 0.6:
        return {"mod": "ipaddress", "fn": "mixed_key", "bits": bits, "obj": gen_operand(rng, bits)}
    r = rng.random()
    if r < 0.2:
        recv = rng.choice(["v4", "v6"])
    else:
        mod = rng.choice([None, "builtins", "__main__", "mod", "a.b", "été", "x" * 150])
        qual = rng.choice(["C", "Outer.<locals>.C", "q" * 190, "q" * 210, "ü", "C D"])
        name = rng.choice(["C", "N", "ü" * 3, "x" * 120])
        recv = [mod, qual, name]
    return {"mod": "ipaddress", "fn": "address_class", "bits": bits, "recv": recv}


HEX_CHARS = "0123456789abcdefABCDEF"


def gen_hextet(rng):
    k = rng.random()
    if k < 0.6:
        return "".join(rng.choice(HEX_CHARS) for _ in range(rng.randint(1, 4)))
    if k < 0.75:
        return "".join(rng.choice(HEX_CHARS) for _ in range(rng.randint(5, 7)))
    return rng.choice(["", "g", "0x1", " 1", "1 ", "\u0661", "+1", "-1", "1.2", "'", "%"])


def gen_v6_spelling(rng):
    """Uncompressed, compressed or dotted-quad spellings in mixed case with leading zeros."""
    k = rng.random()
    n = rng.choice([rng.randrange(2**128), 0, 2**128 - 1, rng.randrange(2**16) << (16 * rng.randrange(8))])
    groups = ["%x" % ((n >> (16 * (7 - i))) & 0xffff) for i in range(8)]
    groups = [g.zfill(rng.randint(len(g), 4)) for g in groups]
    groups = [g.upper() if rng.random() < 0.3 else g for g in groups]
    if k < 0.4:
        return ":".join(groups)
    if k < 0.7:
        i = rng.randrange(8)
        j = rng.randrange(i, 9)
        return ":".join(groups[:i]) + "::" + ":".join(groups[j:])
    q = ".".join(str(rng.randrange(256)) for _ in range(4))
    if k < 0.8:
        return ":".join(groups[:6]) + ":" + q
    if k < 0.88:
        i = rng.randrange(7)
        return ":".join(groups[:i]) + "::" + ":".join(groups[i:6]) + (":" if i < 6 else "") + q
    # a run of one or more groups before the quad replaced by '::' (::13.1.68.3, 1::5:6:1.2.3.4)
    i = rng.randrange(6)
    j = rng.randrange(i + 1, 7)
    return ":".join(groups[:i]) + "::" + ":".join(groups[j:6]) + (":" if j < 6 else "") + q


def gen_addr_arg(rng, bits):
    k = rng.random()
    if k < 0.6:
        return ["str", gen_v6(rng) if rng.random() < 0.6 else gen_v6_spelling(rng)]
    if k < 0.8:
        top = (1 << bits) - 1
        if rng.random() < 0.15:
            return ["int", gen_big(rng)]
        return ["int", rng.choice([-1, 0, top, top + 1, -(2**200), 2**200, rng.randrange(top + 1)])]
    return ["bytes", [rng.randrange(256) for _ in range(rng.choice([16, 16, 15, 17, 4, 0, 1]))]]


def gen_mask_arg(rng, bits):
    if rng.random() < 0.3:
        if rng.random() < 0.15:
            return ["int", gen_big(rng)]
        return ["int", rng.choice([-1, 0, 1, bits - 1, bits, bits + 1, 2**64, rng.randint(-5, bits + 5)])]
    if rng.random() < 0.35:
        p = rng.randint(0, bits + 3)
        return rng.choice([
            ["bytes", list(str(p).encode())],
            ["bytes", list(rng.choice([b"", b"0", b"08", b" 8", b"+8", b"255.0.0.0", b"255.255.255.0",
                                       b"ffff::", b"0" * 5000, b"0" * 4300, b"\xd9\xa1", b"1e1"]))],
            ["num", p, "float"],
            ["num", rng.choice([0, 1, bits, bits + 1, -1]), "float"],
            ["other", rng.choice(["NoneType", "float", "tuple"])],
            unhashable_case(rng.choice(sorted(UNHASHABLE))),
        ])
    k = rng.random()
    if bits == 32 and k < 0.5:
        return ["str", gen_mask(rng)]
    p = rng.randint(0, bits + 3)
    return ["str", rng.choice([str(p), "0" + str(p), "00" + str(p), " " + str(p), str(p) + "\n", "+" + str(p),
                               "", "\u0661\u0662", "1e1", "0x10", "0" * 5000, "0" * 4300, "0" * 4299 + "1",
                               "255.255.255.0", "ffff::"])]


# Special-purpose flags (is_private & co.): addresses and networks at the edges of the CPython tables.
def _table_nets(bits):
    C = ipaddress._IPv4Constants if bits == 32 else ipaddress._IPv6Constants
    nets = list(C._private_networks) + list(C._private_networks_exceptions)
    for k in ("_linklocal_network", "_loopback_network", "_multicast_network", "_public_network",
              "_reserved_network", "_sitelocal_network"):
        if hasattr(C, k):
            nets.append(getattr(C, k))
    nets += list(getattr(C, "_reserved_networks", []))
    return nets


TABLES = {32: _table_nets(32), 128: _table_nets(128)}


def flag_addr(rng, bits):
    top = (1 << bits) - 1
    k = rng.random()
    if k < 0.6:
        n = rng.choice(TABLES[bits])
        lo, hi = int(n.network_address), int(n.broadcast_address)
        x = rng.choice([lo - 1, lo, lo + 1, hi - 1, hi, hi + 1, rng.randint(lo, hi)])
    elif k < 0.75 and bits == 128:
        return 0xffff00000000 | flag_addr(rng, 32)
    elif k < 0.8:
        x = rng.choice([0, 1, 2, top, 0xffff00000000, 0xffff00000001, 0xffff7f000001])
    else:
        x = edge_addr(rng, bits)
    return x & top


def flag_net(rng, bits):
    k = rng.random()
    if k < 0.5:
        n = rng.choice(TABLES[bits])
        p = max(0, min(bits, n.prefixlen + rng.choice([-2, -1, 0, 0, 1, 2, 8])))
        a = flag_addr(rng, bits)
    elif k < 0.65 and bits == 128:
        p = rng.choice([96, 97, 100, 104, 112, 120, 127, 128, rng.randint(96, 128)])
        a = 0xffff00000000 | flag_addr(rng, 32)
    else:
        a, p = rand_net(rng, bits)
    mask = ((1 << bits) - 1) ^ (((1 << bits) - 1) >> p)
    return [a & mask, p, rand_scope(rng, bits, 0.1)]


def gen_flags(rng):
    bits = rng.choice([32, 128])
    if rng.random() < 0.55:
        c = {"mod": "ipaddress", "fn": "addr_flags", "bits": bits, "ip": flag_addr(rng, bits)}
        if rng.random() < 0.3:
            c["via_iface"] = rng.randint(0, bits)
        return c
    return {"mod": "ipaddress", "fn": "net_flags", "bits": bits, "net": flag_net(rng, bits)}


ADDR_FLAGS = ["is_reserved", "is_private", "is_global", "is_multicast", "is_unspecified", "is_loopback",
              "is_link_local"]


def run_flags(c):
    bits = c["bits"]
    names = ADDR_FLAGS + (["is_site_local"] if bits == 128 else [])
    if c["fn"] == "addr_flags":
        a = ADDR[bits](c["ip"])
        if "via_iface" in c:
            # interfaces inherit every flag but is_unspecified (both) and is_loopback (IPv6),
            # which they override; those are read off the address
            i = {32: ipaddress.IPv4Interface, 128: ipaddress.IPv6Interface}[bits]((c["ip"], c["via_iface"]))
            own = {"is_unspecified"} | ({"is_loopback"} if bits == 128 else set())
            return [getattr(a if k in own else i, k) for k in names]
        return [getattr(a, k) for k in names]
    n = make_net(bits, c["net"])
    return [getattr(n, k) for k in names]


# The factories ip_address / ip_network / ip_interface over every argument shape.
class _StrObj:
    def __init__(self, s):
        self.s = s

    def __str__(self):
        return self.s


class _ErrObj:
    def __init__(self, cls, msg):
        self.cls, self.msg = cls, msg

    def __str__(self):
        raise self.cls(self.msg)


EXC_CLASSES = {"ValueError": ValueError, "TypeError": TypeError, "RuntimeError": RuntimeError,
               "AddressValueError": ipaddress.AddressValueError,
               "NetmaskValueError": ipaddress.NetmaskValueError}


def _v4t(rng):
    x = gen_v4(rng)
    if x[0] == "str" and isinstance(x[1], str):
        return x[1]
    return str(ipaddress.IPv4Address(edge_addr(rng, 32)))


def gen_factory_text(rng):
    k = rng.random()
    if k < 0.3:
        return _v4t(rng)
    if k < 0.55:
        return gen_v6(rng)
    if k < 0.65:
        return gen_v6_spelling(rng)
    a = rng.choice([_v4t(rng), gen_v6(rng), str(ipaddress.IPv4Address(edge_addr(rng, 32))),
                    str(ipaddress.IPv6Address(edge_addr(rng, 128)))])
    bits = 32 if "." in a and ":" not in a else 128
    m = gen_mask_arg(rng, bits)
    tail = m[1] if m[0] == "str" else str(rng.randint(0, 130))
    return rng.choice([a + "/" + tail, a + "/" + tail + "/" + tail, "/" + tail, a + "/", a])


def gen_aobj(rng):
    k = rng.random()
    if k < 0.55:
        return ["str", gen_factory_text(rng)]
    if k < 0.75:
        if rng.random() < 0.15:
            return ["int", gen_big(rng)]
        return ["int", rng.choice([-1, 0, 1, 2**32 - 1, 2**32, 2**128 - 1, 2**128, -(2**200),
                                   rng.randrange(2**32), rng.randrange(2**128)])]
    if k < 0.88:
        n = rng.choice([4, 4, 16, 16, 0, 1, 3, 5, 15, 17])
        return ["bytes", [rng.choice([0, 255, rng.randrange(256)]) for _ in range(n)]]
    if k < 0.96:
        return ["obj", gen_factory_text(rng)]
    cls = rng.choice(sorted(EXC_CLASSES))
    return ["objerr", cls, "boom"]


def gen_factory(rng):
    kind = rng.choice(["address", "network", "interface"])
    if kind == "address":
        arg = ["one", gen_aobj(rng)]
    else:
        k = rng.random()
        if k < 0.6:
            arg = ["one", gen_aobj(rng)]
        elif k < 0.7:
            arg = ["tuple1", gen_aobj(rng)]
        elif k < 0.95:
            a = gen_aobj(rng)
            arg = ["tuple2", a, gen_mask_arg(rng, rng.choice([32, 128]))]
        else:
            arg = rng.choice([["tuple0"], ["tupleMany", rng.choice([3, 4])]])
    c = {"mod": "ipaddress", "fn": "factory", "bits": 32, "kind": kind, "arg": arg}
    if kind == "network":
        c["strict"] = rng.random() < 0.5
    return c


def make_aobj(x):
    if x[0] == "obj":
        return _StrObj(x[1])
    if x[0] == "objerr":
        return _ErrObj(EXC_CLASSES[x[1]], x[2])
    return make_arg(x)


def run_factory(c):
    for cls in (ipaddress.IPv4Network, ipaddress.IPv6Network):
        cls._netmask_cache.clear()
    try:
        a = c["arg"]
        if a[0] == "one":
            arg = make_aobj(a[1])
        elif a[0] == "tuple0":
            arg = ()
        elif a[0] == "tuple1":
            arg = (make_aobj(a[1]),)
        elif a[0] == "tuple2":
            arg = (make_aobj(a[1]), make_mask_arg(a[2]))
        else:
            arg = tuple(range(a[1]))
        kind = c["kind"]
        if kind == "address":
            r = ipaddress.ip_address(arg)
            return [r.max_prefixlen, r._ip, getattr(r, "scope_id", None)]
        if kind == "network":
            r = ipaddress.ip_network(arg, c["strict"])
            na = r.network_address
            return [r.max_prefixlen, na._ip, r.prefixlen, getattr(na, "scope_id", None)]
        r = ipaddress.ip_interface(arg)
        return [r.max_prefixlen, r._ip, getattr(r, "scope_id", None), r.network.prefixlen]
    finally:
        for cls in (ipaddress.IPv4Network, ipaddress.IPv6Network):
            cls._netmask_cache.clear()


def gen_arith(rng):
    bits = rng.choice([32, 128])
    fn = rng.choice(["to_packed", "addr_packed", "addr_arith", "addr_arith", "addr_cmp", "addr_cmp",
                     "iface_cmp", "iface_cmp"])
    c = {"mod": "ipaddress", "fn": fn, "bits": bits}
    if fn == "iface_cmp":
        me = gen_iface(rng, bits)
        c.update(ip=me["ip"], scope=me["scope"], prefixlen=me["prefixlen"], op=rng.choice(["eq", "lt"]))
        k = rng.random()
        if k < 0.35:
            # same address, often the same network or scope id
            o = gen_iface(rng, bits, rng.choice([me["ip"], me["ip"], edge_addr(rng, bits)]))
            if rng.random() < 0.5:
                o["prefixlen"] = me["prefixlen"]
            if rng.random() < 0.5:
                o["scope"] = me["scope"]
            c["other"] = o
        elif k < 0.5:
            c["other"] = {"k": "addr", "bits": bits, "ip": rng.choice([me["ip"], edge_addr(rng, bits)]),
                          "scope": rng.choice([me["scope"], rand_scope(rng, bits, 0.4)])}
        else:
            c["other"] = gen_operand(rng, bits)
        return c
    if fn == "addr_cmp":
        ip = edge_addr(rng, bits)
        c.update(ip=ip, scope=rand_scope(rng, bits, 0.4), op=rng.choice(["eq", "lt"]))
        k = rng.random()
        if k < 0.5:
            sc = c["scope"] if rng.random() < 0.4 else rand_scope(rng, bits, 0.4)
            c["other"] = {"k": "addr", "bits": bits, "ip": rng.choice([ip, ip, edge_addr(rng, bits)]), "scope": sc}
        elif k < 0.65:
            c["other"] = gen_iface(rng, bits, rng.choice([ip, edge_addr(rng, bits)]))
        else:
            c["other"] = gen_operand(rng, bits)
        return c
    if fn == "to_packed":
        k = rng.choice([4, 16])
        c.update(k=k, ver=4 if k == 4 else 6)
        kind = rng.choice(["int"] * 6 + ["overflow", "attr", "keyerr", "bytes"])
        c["kind"] = kind
        if kind == "int":
            top = 256 ** k
            c["v"] = rng.choice([0, 1, -1, top - 1, top, top + 1, -top, 2**32, 2**32 - 1, 2**128,
                                 2**128 - 1, rng.randrange(top), -rng.randrange(1, top), 2**200,
                                 [1, 4400, 7], [-1, 4400, 0], "T", "F"])
            if c["v"] in ("T", "F"):
                c["v"], c["asbool"] = int(c["v"] == "T"), True
        elif kind == "bytes":
            c["b"] = [rng.randrange(256) for _ in range(rng.randint(0, 5))]
    elif fn == "addr_packed":
        c["ip"] = edge_addr(rng, bits)
    else:
        c.update(ip=edge_addr(rng, bits), scope=rand_scope(rng, bits, 0.4), sub=rng.random() < 0.5)
        if rng.random() < 0.5:
            c["recv"] = gen_iface(rng, bits, c["ip"])
            c["ip"] = c["recv"]["ip"]
        else:
            c["recv"] = {"k": "addr", "bits": bits, "ip": c["ip"], "scope": c["scope"]}
        top = 1 << bits
        if rng.random() < 0.15:
            c["arg"] = ["other", rng.choice(["str", "float", "none"])]
        else:
            c["arg"] = ["int", rng.choice([0, 1, -1, 2, -2, top, -top, top - 1, c["ip"], -c["ip"],
                                           top - c["ip"], top - c["ip"] - 1, c["ip"] + 1, -c["ip"] - 1,
                                           rng.randrange(-top, top), 2**200, -(2**200), "T", "F",
                                           [1, 4400, 3], [-1, 4400, 3]])]
            if c["arg"][1] in ("T", "F"):
                c["arg"][1], c["asbool"] = int(c["arg"][1] == "T"), True
    return c


class _Overflow:
    def to_bytes(self, k):
        raise OverflowError("custom")


class _KeyErr:
    def to_bytes(self, k):
        raise KeyError("boom")


class _Bytes:
    def __init__(self, b):
        self.b = b

    def to_bytes(self, k):
        return self.b


def run_arith(c):
    bits = c["bits"]
    if c["fn"] == "to_packed":
        f = ipaddress.v4_int_to_packed if c["k"] == 4 else ipaddress.v6_int_to_packed
        kind = c["kind"]
        x = {"int": lambda: bool(c["v"]) if c.get("asbool") else big(c["v"]), "overflow": _Overflow, "attr": object, "keyerr": _KeyErr,
             "bytes": lambda: _Bytes(bytes(c["b"]))}[kind]()
        return list(f(x))
    if c["fn"] == "addr_cmp":
        a, o = make_addr(bits, c["ip"], c["scope"]), make_operand(c["other"])
        r = a.__lt__(o) if c["op"] == "lt" else a.__eq__(o)
        return "NotImplemented" if r is NotImplemented else r
    if c["fn"] == "iface_cmp":
        a = make_operand({"k": "iface", "bits": bits, "ip": c["ip"], "scope": c["scope"],
                          "prefixlen": c["prefixlen"]})
        o = make_operand(c["other"])
        r = type(a).__lt__(a, o) if c["op"] == "lt" else type(a).__eq__(a, o)
        return "NotImplemented" if r is NotImplemented else r
    if c["fn"] == "addr_packed":
        bs = ADDR[bits](c["ip"]).packed
        return [list(bs), ADDR[bits](bs)._ip]
    a = make_operand(c["recv"])
    arg = c["arg"]
    x = big(arg[1]) if arg[0] == "int" else {"str": "1", "float": 1.0, "none": None}[arg[1]]
    if c.get("asbool"):
        x = bool(x)
    r = a.__sub__(x) if c["sub"] else a.__add__(x)
    if r is NotImplemented:
        return "NotImplemented"
    if isinstance(r, (ipaddress.IPv4Interface, ipaddress.IPv6Interface)):
        return ["iface", r._ip, getattr(r, "scope_id", None), r._prefixlen]
    return ["addr", r._ip, getattr(r, "scope_id", None), None]


def gen_text(rng):
    """str/with_prefixlen/with_netmask/with_hostmask/hostmask of a network or an interface."""
    bits = rng.choice([32, 128])
    kind = rng.choice(["network", "interface"])
    ip = rng.choice([edge_addr(rng, bits), 0xffff00000000 | rng.randrange(1 << 32)]) if bits == 128 else edge_addr(rng, 32)
    p = edge_prefix(rng, bits)
    if kind == "network":
        ip &= ((1 << bits) - 1) ^ ((1 << (bits - p)) - 1)
    return {"mod": "ipaddress", "fn": "text", "bits": bits, "kind": kind, "ip": ip, "prefixlen": p,
            "scope": rand_scope(rng, bits, 0.4)}


def run_text(c):
    if c["kind"] == "network":
        o = make_net(c["bits"], [c["ip"], c["prefixlen"], c["scope"]])
    else:
        o = make_operand({"k": "iface", "bits": c["bits"], "ip": c["ip"], "scope": c["scope"],
                          "prefixlen": c["prefixlen"]})
    return [common.py_result(lambda: str(o)), common.py_result(lambda: o.with_prefixlen),
            common.py_result(lambda: o.with_netmask), common.py_result(lambda: o.with_hostmask),
            int(o.hostmask)]


def gen_forms(rng):
    c = gen_revptr(rng)
    c["fn"] = "forms"
    return c


def run_forms(c):
    if c["bits"] == 32:
        cls = {"address": ipaddress.IPv4Address, "interface": ipaddress.IPv4Interface,
               "network": ipaddress.IPv4Network}[c["kind"]]
        o = cls(c["ip"]) if c["kind"] == "address" else cls((c["ip"], c["prefixlen"]))
    else:
        o = make_v6(c)
    return [common.py_result(lambda: o.exploded), common.py_result(lambda: o.compressed)]


def gen_ipv6_mapped(rng):
    recv = (gen_iface(rng, 32) if rng.random() < 0.5
            else {"k": "addr", "bits": 32, "ip": edge_addr(rng, 32), "scope": None})
    return {"mod": "ipaddress", "fn": "ipv6_mapped", "bits": 32, "recv": recv}


def run_ipv6_mapped(c):
    r = make_operand(c["recv"]).ipv6_mapped
    return [r._ip, r.scope_id]


def gen_embedded(rng):
    k = rng.random()
    if k < 0.25:
        return gen_text(rng)
    if k < 0.35:
        return gen_ipv6_mapped(rng)
    if k < 0.5:
        return gen_forms(rng)
    if rng.random() < 0.5:
        pre = rng.choice([0x2002, 0x2002, 0x2001, 0x2003, 0x2000, 0xffff, 0, edge_addr(rng, 16)])
        ip = (pre << 112) | edge_addr(rng, 112)
        if rng.random() < 0.4:
            ip = (0x20010000 << 96) | (rng.choice([0, 1, 0xffffffff, rng.randrange(2**32)]) << 64) | edge_addr(rng, 64)
        return {"mod": "ipaddress", "fn": "embedded", "bits": 128, "ip": ip}
    if rng.random() < 0.6:
        return gen_revptr(rng)
    kind = rng.choice(["address", "interface", "network"])
    ip, p = edge_addr(rng, 32), edge_prefix(rng, 32)
    if kind == "network":
        ip &= ((1 << 32) - 1) ^ ((1 << (32 - p)) - 1)
    return {"mod": "ipaddress", "fn": "revptr4", "bits": 32, "kind": kind, "ip": ip, "prefixlen": p}


def gen_revptr(rng):
    """reverse_pointer of an address, interface or network of either version."""
    bits = rng.choice([32, 128, 128])
    kind = rng.choice(["address", "interface", "network"])
    if bits == 32:
        ip, p, scope = edge_addr(rng, 32), edge_prefix(rng, 32), None
    else:
        ip = rng.choice([edge_addr(rng, 128), 0, 1, 0xffff00000000 | rng.randrange(1 << 32), 0xffff00000000,
                         0xffff00000000 | 0xffffffff, (0x20010db8 << 96) | rng.randrange(1 << 32),
                         0xfffe00000000 | rng.randrange(1 << 32), 0x1ffff00000000 | rng.randrange(1 << 32)])
        p = edge_prefix(rng, 128)
        scope = rng.choice([None, None, "eth0", "1", "a:b", "a.b", "z", ":"])
    if kind == "network":
        ip &= ((1 << bits) - 1) ^ ((1 << (bits - p)) - 1)
    return {"mod": "ipaddress", "fn": "revptr", "bits": bits, "kind": kind, "ip": ip, "prefixlen": p,
            "scope": scope}


def run_revptr(c):
    if c["bits"] == 32:
        cls = {"address": ipaddress.IPv4Address, "interface": ipaddress.IPv4Interface,
               "network": ipaddress.IPv4Network}[c["kind"]]
        return (cls(c["ip"]) if c["kind"] == "address" else cls((c["ip"], c["prefixlen"]))).reverse_pointer
    return make_v6(c).reverse_pointer


def run_embedded(c):
    if c["fn"] == "embedded":
        a = ipaddress.IPv6Address(c["ip"])
        s, t = a.sixtofour, a.teredo
        return [s._ip if s is not None else None, [t[0]._ip, t[1]._ip] if t is not None else None]
    cls = {"address": ipaddress.IPv4Address, "interface": ipaddress.IPv4Interface,
           "network": ipaddress.IPv4Network}[c["kind"]]
    return (cls(c["ip"]) if c["kind"] == "address" else cls((c["ip"], c["prefixlen"]))).reverse_pointer


REPR_SCOPES = ["1", "eth0", "a'b", 'a"b', "a'\"b", "a\\b", "x\ty", "\x7f", "é", " ",
               "\U0001f600", "\x80", "­"]


def gen_objx(rng):
    """__reduce__, repr, and (interfaces) ip and is_loopback of an address, interface or network."""
    bits = rng.choice([32, 128])
    kind = rng.choice(["address", "interface", "network"])
    fn = rng.choice(["reduce", "repr", "iface_extra", "hash"])
    if fn == "iface_extra":
        kind = "interface"
    if bits == 128:
        ip = rng.choice([edge_addr(rng, 128), 1, 0, 0xffff00000000 | rng.randrange(1 << 32),
                         0xffff7f000000 | rng.randrange(1 << 24), 0xffff7f000001])
    else:
        ip = edge_addr(rng, 32)
    p = rng.choice([edge_prefix(rng, bits), bits, 104 if bits == 128 else 8, 103, 105, 127]) % (bits + 1)
    if kind == "network":
        ip &= ((1 << bits) - 1) ^ ((1 << (bits - p)) - 1)
    scope = None
    if bits == 128 and rng.random() < 0.5:
        scope = rng.choice(REPR_SCOPES if fn == "repr" else SCOPES)
    return {"mod": "ipaddress", "fn": fn, "bits": bits, "kind": kind, "ip": ip, "prefixlen": p,
            "scope": scope}


def make_objx(c):
    bits, kind = c["bits"], c["kind"]
    if kind == "address":
        return make_addr(bits, c["ip"], c["scope"])
    if kind == "network":
        return make_net(bits, [c["ip"], c["prefixlen"], c["scope"]])
    return make_operand({"k": "iface", "bits": bits, "ip": c["ip"], "scope": c["scope"],
                         "prefixlen": c["prefixlen"]})


def run_objx(c):
    o = make_objx(c)
    if c["fn"] == "repr":
        return [type(o).__name__, repr(o)]
    if c["fn"] == "hash":
        bits, ip, p, sc = c["bits"], c["ip"], c["prefixlen"], c["scope"]
        if c["kind"] == "address":
            k = ["str", hex(ip)] if bits == 32 else ["tup", [["int", ip], ["str", sc] if sc else ["none"]]]
        elif c["kind"] == "network":
            k = ["tup", [["int", ip], ["int", ((1 << bits) - 1) ^ ((1 << (bits - p)) - 1)]]]
        else:
            k = ["tup", [["int", ip], ["int", p], ["int", ip & (((1 << bits) - 1) ^ ((1 << (bits - p)) - 1))]]]
        dec = lambda x: (x[1] if x[0] in ("str", "int") else None if x[0] == "none"
                         else tuple(dec(y) for y in x[1]))
        return [k, hash(o) == hash(dec(k))]
    if c["fn"] == "iface_extra":
        a = o.ip
        return [[a._ip, getattr(a, "scope_id", None)], o.is_loopback]
    cls, args = o.__reduce__()
    a = args[0]
    ea = ["int", a] if isinstance(a, int) else ["str", a]
    o2 = cls(*args)
    if c["kind"] == "address":
        return [ea, o2._ip, getattr(o2, "scope_id", None)]
    if c["kind"] == "network":
        return [ea, enc_net(o2)]
    return [ea, o2._ip, getattr(o2, "scope_id", None), o2._prefixlen]


def gen_case(rng):
    if rng.random() < 0.10:
        return gen_collapse(rng)
    if rng.random() < 0.05:
        return gen_format(rng)
    if rng.random() < 0.03:
        return gen_keys(rng)
    if rng.random() < 0.06:
        return gen_objx(rng)
    if rng.random() < 0.06:
        return gen_embedded(rng)
    if rng.random() < 0.08:
        return gen_arith(rng)
    if rng.random() < 0.15:
        return gen_factory(rng)
    if rng.random() < 0.12:
        return gen_flags(rng)
    if rng.random() < 0.15:
        if rng.random() < 0.5:
            return {"mod": "ipaddress", "fn": "v6init", "bits": 128, "arg": ["str", gen_v6(rng)]}
        return {"mod": "ipaddress", "fn": "v6init", "bits": 128, "arg": gen_addr_arg(rng, 128)}
    if rng.random() < 0.08:
        fn = rng.choice(["tuple_mask4", "v4_ip_int", "v4_string_from_ip_int"])
        c = {"mod": "ipaddress", "fn": fn, "bits": 32}
        if fn == "tuple_mask4":
            c["addr"] = rng.choice([str(ipaddress.IPv4Address(edge_addr(rng, 32))), "10.0.0.0", "0.0.0.0",
                                    "10.0.0.0/8", "1.2.3", "10.0.0.0 "])
            c["s"] = gen_slash_mask(rng)
        elif fn == "v4_ip_int":
            k = rng.random()
            if k < 0.6:
                c["s"] = gen_slash_mask(rng)
            elif k < 0.8:
                a = gen_v4(rng)
                c["s"] = a[1] if a[0] == "str" else str(ipaddress.IPv4Address(rng.randrange(2**32)))
            else:
                c["s"] = gen_mask(rng)
        else:
            c["n"] = rng.choice([0, 1, 255, 256, 2**24, 2**32 - 1, 2**32, 2**32 + 1, -1, -2**32, -2**40,
                                 2**64, -(2**200), 2**200, rng.randrange(2**32), -rng.randrange(1, 2**40)])
        return c
    if rng.random() < 0.12:
        fn = rng.choice(["mask", "prefix_from_ip_int", "string_from_ip_int", "mapped_to_str", "v6_ip_int",
                         "parse_hextet", "parse_octet"])
        bits = rng.choice([32, 128])
        c = {"mod": "ipaddress", "fn": fn, "bits": bits}
        if fn == "mask":
            c["arg"] = gen_mask_arg(rng, bits)
            c["cache"] = rng.sample([0, 1, 8, 24, 32, 64, 128, -1, bits + 1], rng.randint(0, 3))
        elif fn == "prefix_from_ip_int":
            p = rng.randint(0, bits)
            m = ((1 << bits) - 1) ^ (((1 << bits) - 1) >> p)
            c["n"] = rng.choice([m, m ^ ((1 << bits) - 1), m ^ (1 << rng.randrange(bits)), rng.randrange(1 << bits),
                                 0, (1 << bits) - 1, 1 << bits, (1 << bits) + 1, m << 1, m + (1 << bits),
                                 2**200, rng.randrange(1 << (bits + 8))])
        elif fn == "string_from_ip_int":
            m = rng.choice([1, 2, 0xffff, 0x10000, rng.randrange(1, 2**16), rng.randrange(1, 2**112),
                            2**112 - 1, 2**112, 2**112 + 5, rng.randrange(2**112, 2**124), 2**124 - 1,
                            2**124, 2**124 + 1, 16**31 - 1, 16**31, 2**128 - 1, 2**128, 2**200,
                            2**200 + 12345, rng.randrange(1, 2**300), edge_addr(rng, 128) or 1,
                            int("".join(rng.choice(["0000", "%04x" % rng.randrange(65536)]) for _ in range(8)), 16) or 1])
            c["n"] = rng.choice([None, 2**128, 2**128 - 1, 2**200, edge_addr(rng, 128), -m, -m, 0])
            c["cls"] = rng.choice(["address", "interface", "network"])
        elif fn == "mapped_to_str":
            c["ip"] = rng.choice([0xffff00000000 | rng.randrange(1 << 32), edge_addr(rng, 128), 0xffff00000000])
        elif fn == "v6_ip_int":
            c["s"] = gen_v6(rng).split("%")[0] if rng.random() < 0.5 else gen_v6_spelling(rng)
        elif fn == "parse_hextet":
            c["s"] = gen_hextet(rng)
        else:
            c["s"] = rng.choice(V4_PIECES + [str(rng.randrange(1000)), "0" * rng.randint(1, 5)])
        return c
    if rng.random() < 0.1:
        return {"mod": "ipaddress", "fn": "mask4", "bits": 32, "s": gen_mask(rng)}
    if rng.random() < 0.3:
        return {"mod": "ipaddress", "fn": "v4init", "bits": 32, "arg": gen_v4(rng)}
    if rng.random() < 0.15:
        bits = rng.choice([32, 128])
        p = bits - rng.choice([0, 0, 1, 1, 2, 3, 4, 7, 10])
        a = edge_addr(rng, bits) & (((1 << bits) - 1) ^ ((1 << (bits - p)) - 1))
        return {"mod": "ipaddress", "fn": "hosts", "bits": bits, "net": [a, p]}
    bits = rng.choice([32, 128])
    fn = rng.choice(["summarize", "summarize", "mknet", "subnets", "supernet", "getitem",
                     "contains", "overlaps", "subnet_of", "supernet_of", "address_exclude",
                     "exploded", "iface_unspecified", "getattr", "compare_networks", "net_lt", "net_eq"])
    c = {"mod": "ipaddress", "fn": fn, "bits": bits}
    if fn == "exploded":
        ip = rng.choice([edge_addr(rng, 128), 0, 1, rand_net(rng, 128)[0],
                         0xffff00000000 | rng.randrange(1 << 32), 0xffff00000000])
        p = edge_prefix(rng, 128)
        kind = rng.choice(["address", "interface", "network"])
        if kind == "network":
            ip, p = rand_net(rng, 128) if rng.random() < 0.8 else ((0xffff00000000 | rng.randrange(1 << 32)), 128)
        c.update(bits=128, kind=kind, ip=ip, prefixlen=p,
                 scope=rng.choice([None, None, "eth0", "1", "a.b", "z"]))
    elif fn == "iface_unspecified":
        p = edge_prefix(rng, bits)
        c.update(ip=rng.choice([0, 0, edge_addr(rng, bits)]), prefixlen=p)
    elif fn == "getattr":
        c.update(name=rng.choice(["__version__", "__version__", "foo", "_nope", "__all__x", "a'b", "a\\b",
                                  "x\ny", "\u00e9", "", "__Version__"]), werr=rng.random() < 0.3)
    elif fn == "summarize":
        a, b = edge_addr(rng, bits), edge_addr(rng, bits)
        if rng.random() < 0.8:
            a, b = min(a, b), max(a, b)
        if rng.random() < 0.15:
            b = a
        first = {"k": "addr", "bits": bits, "ip": a, "scope": rand_scope(rng, bits)}
        last = {"k": "addr", "bits": bits, "ip": b, "scope": rand_scope(rng, bits)}
        if rng.random() < 0.1:
            last["scope"] = first["scope"]
        # interfaces pass the isinstance check and compare by network first
        if rng.random() < 0.3:
            first = gen_iface(rng, bits, a)
        if rng.random() < 0.3:
            last = gen_iface(rng, bits, b)
            if first["k"] == "iface" and rng.random() < 0.4:
                last["prefixlen"] = first["prefixlen"]
                if rng.random() < 0.5:
                    last["scope"] = first["scope"]
        if rng.random() < 0.15:
            first = gen_operand(rng, bits)
        if rng.random() < 0.15:
            last = gen_operand(rng, bits)
        c.update(first=first, last=last)
    elif fn == "mknet":
        c.update(addr=edge_int(rng, 0, (1 << bits) - 1) if rng.random() < 0.3 else edge_addr(rng, bits),
                 prefixlen=edge_int(rng, 0, bits))
        if rng.random() < 0.1:
            c[rng.choice(["addr", "prefixlen"])] = gen_big(rng)
    elif fn in ("subnets", "supernet"):
        net = rand_snet(rng, bits)
        c.update(net=net, diff=1 if rng.random() < 0.5 else edge_int(rng, -2, bits + 2),
                 new_prefix=None if rng.random() < 0.5 else edge_int(rng, 0, bits))
        if fn == "subnets":
            d = c["diff"] if c["new_prefix"] is None else c["new_prefix"] - net[1]
            if 0 <= d and net[1] + d <= bits and d > 12:
                return None
    elif fn == "getitem":
        net = rand_snet(rng, bits)
        size = 1 << (bits - net[1])
        c.update(net=net, i=edge_int(rng, -size, size - 1))
    elif fn == "contains":
        other = {"k": "addr", "bits": bits, "ip": edge_addr(rng, bits), "scope": rand_scope(rng, bits)}
        if rng.random() < 0.3:
            other = gen_operand(rng, bits)
        c.update(net=rand_snet(rng, bits), other=other)
    else:
        a = rand_snet(rng, bits)
        if rng.random() < 0.8:
            # Pick b inside a, so the exclusion actually runs; sometimes at a's own network address.
            q = rng.randint(a[1], bits)
            mask = ((1 << bits) - 1) ^ (((1 << bits) - 1) >> q)
            hostbits = (1 << (bits - a[1])) - 1
            host = 0 if rng.random() < 0.3 else edge_addr(rng, bits) & hostbits
            b = [(a[0] | host) & mask, q, rand_scope(rng, bits, 0.4)]
            if rng.random() < 0.3:
                b[2] = a[2]
        else:
            b = rand_snet(rng, bits)
        other = {"k": "net", "bits": bits, "net": b}
        if rng.random() < 0.25:
            other = gen_operand(rng, bits)
        if fn == "address_exclude" and other["k"] == "net" and other["net"][1] - a[1] > 12 and \
                other["bits"] == bits:
            return None
        c.update(a=a, other=other)
    return c


def enc_net(n):
    return [int(n.network_address), n.prefixlen, getattr(n.network_address, "scope_id", None)]


def make_addr(bits, ip, scope):
    if scope is None:
        return ADDR[bits](ip)
    return ADDR[bits](f"{ADDR[bits](ip)}%{scope}")


def make_net(bits, t):
    """A network from [addr, prefixlen] or [addr, prefixlen, scope]; a scope goes through the text."""
    if len(t) > 2 and t[2] is not None:
        return NET[bits](f"{ADDR[bits](t[0])}%{t[2]}/{t[1]}")
    return NET[bits]((t[0], t[1]))


def make_v6(c):
    text = str(ipaddress.IPv6Address(c["ip"]))
    if c["scope"]:
        text += "%" + c["scope"]
    if c["kind"] == "address":
        return ipaddress.IPv6Address(text)
    return {"interface": ipaddress.IPv6Interface, "network": ipaddress.IPv6Network}[c["kind"]](
        f"{text}/{c['prefixlen']}")


def module_attr(name, werr=False):
    with warnings.catch_warnings():
        warnings.simplefilter("error" if werr else "ignore", DeprecationWarning)
        return getattr(ipaddress, name)


IFACE = {32: ipaddress.IPv4Interface, 128: ipaddress.IPv6Interface}


def make_operand(o):
    if o["k"] == "addr":
        return make_addr(o["bits"], o["ip"], o.get("scope"))
    if o["k"] == "iface":
        if o.get("scope") is None:
            return IFACE[o["bits"]]((o["ip"], o["prefixlen"]))
        return IFACE[o["bits"]](f"{ADDR[o['bits']](o['ip'])}%{o['scope']}/{o['prefixlen']}")
    if o["k"] == "net":
        return make_net(o["bits"], o["net"])
    return {"int": 5, "NoneType": None}[o["ty"]]


def make_mask_arg(arg):
    kind = arg[0]
    if kind == "bytes":
        return bytes(arg[1])
    if kind == "num":
        return float(arg[1])
    if kind == "other":
        return {"NoneType": None, "float": 8.5, "tuple": (8,)}[arg[1]]
    if kind == "unhashable":
        return UNHASHABLE[arg[1]][1]()
    return big(arg[1])


class _NoHash:
    __module__ = "mod"
    __hash__ = None


class _HashValueError:
    __module__ = "mod"

    def __hash__(self):
        raise ValueError("boom")


class _TypeErrorSub(TypeError):
    pass


class _HashTypeErrorSub:
    def __hash__(self):
        raise _TypeErrorSub("sub")


class _HashTypeError2:
    __module__ = "mod.sub"

    def __hash__(self):
        raise TypeError("a", 2)


# key -> (the type's name as `%T` prints it, a factory); the hash exception is read off the object.
UNHASHABLE = {
    "list": ("list", lambda: [8]),
    "bytearray": ("bytearray", lambda: bytearray(b"8")),
    "tuple-list": ("tuple", lambda: ([8],)),
    "nohash": ("mod._NoHash", _NoHash),
    "valueerror": ("mod._HashValueError", _HashValueError),
    "typeerror-sub": ("_HashTypeErrorSub", _HashTypeErrorSub),
    "typeerror-2": ("mod.sub._HashTypeError2", _HashTypeError2),
}


def unhashable_case(key):
    """`["unhashable", key, %T name, exception class, str(exception)]` for the object's hash error."""
    try:
        hash(UNHASHABLE[key][1]())
    except Exception as e:
        return ["unhashable", key, UNHASHABLE[key][0], type(e).__name__, str(e)]
    raise AssertionError(key)


def make_arg(arg):
    kind, val = arg
    return bytes(val) if kind == "bytes" else big(val) if kind == "int" else val


def make_exc(e):
    if e[0] == "KeyError":
        return KeyError("k")
    return {"ValueError": ValueError, "TypeError": TypeError}[e[0]](e[1])


def make_iterable(it):
    if "notiter" in it:
        return {"int": 5, "NoneType": None}[it["notiter"]]
    objs = [make_operand(o) for o in it["items"]]
    err = it.get("err")

    def g():
        yield from objs
        if err:
            raise make_exc(err)
    return g()


def enc_op(x):
    if isinstance(x, (ipaddress.IPv4Interface, ipaddress.IPv6Interface)):
        return ["iface", x.max_prefixlen, x._ip, getattr(x, "scope_id", None), x._prefixlen]
    if isinstance(x, (ipaddress.IPv4Address, ipaddress.IPv6Address)):
        return ["addr", x.max_prefixlen, x._ip, getattr(x, "scope_id", None)]
    if isinstance(x, (ipaddress.IPv4Network, ipaddress.IPv6Network)):
        return ["net", x.max_prefixlen, int(x.network_address), x.prefixlen,
                getattr(x.network_address, "scope_id", None)]
    return ["other", type(x).__name__]


def drain(g, enc):
    """Drain a generator the way Diff.lean's encRun encodes it."""
    items = []
    try:
        for x in g:
            items.append(enc(x))
    except Exception as e:
        if items:
            return {"ok": {"items": items, "exc": type(e).__name__, "msg": str(e)}}
        return {"exc": type(e).__name__ + "@next", "msg": str(e)}
    return {"ok": items}


def make_recv(recv):
    if recv == "v4":
        return ipaddress.IPv4Network("10.0.0.0/8")
    if recv == "v6":
        return ipaddress.IPv6Network("::/8")
    mod, qual, name = recv

    class C:
        pass
    C.__name__ = name
    C.__qualname__ = qual
    C.__module__ = mod if mod is not None else 5
    return C()


def run_new(c):
    fn = c["fn"]
    if fn in ("collapse", "collapse_internal", "find_range"):
        it = make_iterable(c["it"])
        if fn == "find_range":
            return drain(ipaddress._find_address_range(it), lambda p: [enc_op(p[0]), enc_op(p[1])])
        if fn == "collapse_internal":
            return drain(ipaddress._collapse_addresses_internal(it), enc_net)
        try:
            g = ipaddress.collapse_addresses(it)
        except Exception as e:
            return {"exc": type(e).__name__, "msg": str(e)}
        return drain(g, enc_net)
    if fn == "format":
        obj = make_operand(c["obj"])
        return common.py_result(lambda: format(obj, c["fmt"]))
    if fn == "mixed_key":
        obj = make_operand(c["obj"])
        k = ipaddress.get_mixed_type_key(obj)
        if k is NotImplemented:
            return {"ok": "NotImplemented"}
        return {"ok": ["self" if x is obj else x if isinstance(x, int) else
                       ["addr", x.max_prefixlen, x._ip, getattr(x, "scope_id", None)] for x in k]}
    if fn == "address_class":
        r = make_recv(c["recv"])
        if isinstance(c["recv"], str):
            return common.py_result(lambda: r._address_class.__name__)
        return common.py_result(lambda: ipaddress._BaseNetwork._address_class.fget(r))
    return None


def run_python(c):
    bits = c["bits"]
    Net = NET[bits]
    mk = lambda t: make_net(bits, t)
    if c["fn"] in ("collapse", "collapse_internal", "find_range", "format", "mixed_key", "address_class"):
        return run_new(c)
    try:
        fn = c["fn"]
        if fn == "summarize":
            return drain(ipaddress.summarize_address_range(make_operand(c["first"]), make_operand(c["last"])),
                         enc_net)
        if fn == "factory":
            return {"ok": run_factory(c)}
        if fn in ("embedded", "revptr4"):
            return {"ok": run_embedded(c)}
        if fn == "revptr":
            return {"ok": run_revptr(c)}
        if fn == "text":
            return {"ok": run_text(c)}
        if fn == "ipv6_mapped":
            return {"ok": run_ipv6_mapped(c)}
        if fn == "forms":
            return {"ok": run_forms(c)}
        if fn in ("reduce", "repr", "iface_extra", "hash"):
            return {"ok": run_objx(c)}
        if fn in ("to_packed", "addr_packed", "addr_arith", "addr_cmp", "iface_cmp"):
            return {"ok": run_arith(c)}
        if fn in ("addr_flags", "net_flags"):
            return {"ok": run_flags(c)}
        if fn == "v6init":
            a = ipaddress.IPv6Address(make_arg(c["arg"]))
            return {"ok": [a._ip, a.scope_id, str(a)]}
        if fn == "mask4":
            return {"ok": ipaddress.IPv4Network._make_netmask(c["s"])[1]}
        if fn == "mask":
            cls = NET[bits]
            cls._netmask_cache.clear()
            for k in c.get("cache", []):
                try:
                    cls._make_netmask(k)
                except Exception:
                    pass
            arg = make_mask_arg(c["arg"])
            try:
                return {"ok": cls._make_netmask(arg)[1]}
            finally:
                cls._netmask_cache.clear()
        if fn == "prefix_from_ip_int":
            return {"ok": NET[bits]._prefix_from_ip_int(c["n"])}
        if fn == "tuple_mask4":
            return {"ok": enc_net(ipaddress.IPv4Network((c["addr"], c["s"])))}
        if fn == "v4_ip_int":
            return {"ok": ipaddress.IPv4Address._ip_int_from_string(c["s"])}
        if fn == "v4_string_from_ip_int":
            return {"ok": ipaddress.IPv4Address._string_from_ip_int(c["n"])}
        if fn == "string_from_ip_int":
            cls = {"address": ipaddress.IPv6Address, "interface": ipaddress.IPv6Interface,
                   "network": ipaddress.IPv6Network}[c.get("cls", "address")]
            if c["n"] is None:
                return {"ok": cls._string_from_ip_int()}
            return {"ok": cls._string_from_ip_int(c["n"])}
        if fn == "mapped_to_str":
            return {"ok": ipaddress.IPv6Address(c["ip"])._ipv4_mapped_ipv6_to_str()}
        if fn == "v6_ip_int":
            return {"ok": ipaddress.IPv6Address._ip_int_from_string(c["s"])}
        if fn == "parse_hextet":
            return {"ok": ipaddress.IPv6Address._parse_hextet(c["s"])}
        if fn == "parse_octet":
            return {"ok": ipaddress.IPv4Address._parse_octet(c["s"])}
        if fn == "hosts":
            net = NET[bits](tuple(c["net"]))
            return {"ok": [[int(x) for x in net], [int(x) for x in net.hosts()], net.num_addresses]}
        if fn == "v4init":
            a = ipaddress.IPv4Address(make_arg(c["arg"]))
            v = [a._ip, str(a)]
        elif fn == "exploded":
            v = make_v6(c).exploded
        elif fn == "iface_unspecified":
            cls = {32: ipaddress.IPv4Interface, 128: ipaddress.IPv6Interface}[bits]
            v = cls((c["ip"], c["prefixlen"])).is_unspecified
        elif fn == "getattr":
            v = module_attr(c["name"], c.get("werr", False))
        elif fn == "mknet":
            v = enc_net(Net((big(c["addr"]), big(c["prefixlen"]))))
        elif fn == "subnets":
            v = [enc_net(n) for n in mk(c["net"]).subnets(c["diff"], c["new_prefix"])]
        elif fn == "supernet":
            v = enc_net(mk(c["net"]).supernet(c["diff"], c["new_prefix"]))
        elif fn == "getitem":
            v = int(mk(c["net"])[c["i"]])
        elif fn == "contains":
            v = make_operand(c["other"]) in mk(c["net"])
        elif fn == "overlaps":
            v = mk(c["a"]).overlaps(make_operand(c["other"]))
        elif fn == "subnet_of":
            v = mk(c["a"]).subnet_of(make_operand(c["other"]))
        elif fn == "supernet_of":
            v = mk(c["a"]).supernet_of(make_operand(c["other"]))
        elif fn == "compare_networks":
            v = mk(c["a"]).compare_networks(make_operand(c["other"]))
        elif fn in ("net_lt", "net_eq"):
            a, o = mk(c["a"]), make_operand(c["other"])
            v = a.__lt__(o) if fn == "net_lt" else a.__eq__(o)
            if v is NotImplemented:
                v = "NotImplemented"
        elif fn == "address_exclude":
            v = [enc_net(n) for n in mk(c["a"]).address_exclude(make_operand(c["other"]))]
        return {"ok": v}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


if __name__ == "__main__":
    common.main(gen_case, run_python)
