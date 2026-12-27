"""Lib/_markupbase.py and Lib/html/parser.py against lean/PyLean/TextLibs/Hp: every body with all methods of `self` scripted, the parser with
scripted handlers that raise, change it and call back into it, `parse_declaration`, and every regular expression, on texts built from the
grammar and then damaged and cut.

    python3 difftest/textlibs_htmlparser.py [--cases N] [--seed S]
"""
import _markupbase
import html.parser as M
import re

import common

B, H = _markupbase.ParserBase, M.HTMLParser
EXC = {c.__name__: c for c in (ValueError, TypeError, IndexError, KeyError, AssertionError)}


class Mine(Exception):
    pass


J = lambda t: None if t is None else [ord(c) for c in t]
U = lambda l: None if l is None else "".join(map(chr, l))
attrs = lambda a: [[J(k), J(v)] for k, v in a]


def raise_(e):
    raise EXC.get(e[0], Mine)(e[1])


def act(p, a):
    k = a["a"]
    if k == "raise":
        raise_(a["e"])
    elif k == "feed":
        H.feed(p, U(a["t"]))
    elif k == "close":
        H.close(p)
    elif k == "reset":
        p.reset()
    elif k == "cdata":
        H.set_cdata_mode(p, U(a["t"]), escapable=a["b"])
    elif k == "clear":
        H.clear_cdata_mode(p)
    elif k == "support":
        p._set_support_cdata(a["b"])
    elif k == "setraw":
        p.rawdata = U(a["t"])
    elif k == "setconvert":
        p.convert_charrefs = a["b"]


NONE = {"a": "none"}


def event(name, conv=lambda a: [J(a[0])]):
    def f(self, *a):
        self.log.append([name, *self.getpos(), J(getattr(self, "_HTMLParser__starttag_text", None))] + conv(a))
        act(self, self.tape.pop(0) if self.tape else NONE)
    return f


TWO = lambda a: [J(a[0]), attrs(a[1])]
EV = dict(handle_starttag=event("starttag", TWO), handle_endtag=event("endtag"), handle_data=event("data"), handle_charref=event("charref"),
          handle_entityref=event("entityref"), handle_comment=event("comment"), handle_decl=event("decl"), handle_pi=event("pi"),
          unknown_decl=event("unknown"))
Hand = type("Hand", (H,), EV)
HandSE = type("HandSE", (Hand,), dict(handle_startendtag=event("startendtag", TWO)))
Base = type("Base", (B,), EV | {"updatepos": B.updatepos})


def state(p):
    g = lambda n, d: getattr(p, n, d)
    return [J(p.rawdata), p.lineno, p.offset, J(p.lasttag), J(p.interesting.pattern), J(p.cdata_elem), p._support_cdata, p._escapable,
            [J(x) for x in p._pending], p._pending_len, p._parse_threshold, J(p._HTMLParser__starttag_text)]


def result(p, thunk, enc=lambda v: v):
    try:
        r = enc(thunk())
    except Exception as e:
        r = [clsname(e), str(e)]
    return {"ok": [r, p.log, state(p)]}


def clsname(e):
    return "Mine" if type(e) is Mine else type(e).__name__


# --- all methods scripted ---

def scripted(name, default, enc=list):
    def f(self, *a, **k):
        if name == "set_cdata_mode":
            a = (J(a[0]), k["escapable"])
        elif name == "parse_comment":
            a = (a[0], bool(k.get("report", True)))
        elif name == "goahead":
            a = (bool(a[0]),)
        self.log.append([name] + enc(a))
        x = self.tape.pop(0) if self.tape else NONE
        if x["a"] not in ("feed", "close"):
            H.reset(self) if x["a"] == "reset" else act(self, x)
        if default is None:
            return None
        if name == "_scan_name":
            return (U(x.get("t")), x["j"]) if x["a"] == "ret" else (None, -1)
        return x["j"] if x["a"] == "ret" else a[1] if name == "updatepos" else -1
    return f


one = lambda a: [J(a[0])]
SC = {"handle_starttag": ("starttag", TWO), "handle_startendtag": ("startendtag", TWO), "handle_endtag": ("endtag", one), "handle_data": ("data", one),
      "handle_charref": ("charref", one), "handle_entityref": ("entityref", one), "handle_comment": ("comment", one), "handle_decl": ("decl", one),
      "handle_pi": ("pi", one), "unknown_decl": ("unknown", one)}
SC = {k: scripted(n, None, e) for k, (n, e) in SC.items()}
SC |= {n: scripted(n, None) for n in ("reset", "goahead", "set_cdata_mode", "clear_cdata_mode")}
INT = ["updatepos", "_scan_name", "parse_marked_section", "parse_comment", "_parse_doctype_subset", "_parse_doctype_element", "_parse_doctype_attlist",
       "_parse_doctype_notation", "_parse_doctype_entity", "parse_html_declaration", "parse_bogus_comment", "parse_pi", "parse_starttag",
       "check_for_whole_start_tag", "parse_endtag"]
SC |= {n: scripted(n, -1) for n in INT}
Scripted = type("Scripted", (H,), SC)
BODY_B = ["ParserBase.reset", "getpos", "updatepos", "_scan_name", "parse_declaration", "parse_marked_section", "ParserBase.parse_comment",
          "_parse_doctype_subset", "_parse_doctype_element", "_parse_doctype_attlist", "_parse_doctype_notation", "_parse_doctype_entity"]
BODY_H = ["reset", "__init__", "feed", "close", "get_starttag_text", "set_cdata_mode", "clear_cdata_mode", "_set_support_cdata", "goahead", "goahead",
          "goahead", "goahead", "parse_html_declaration", "parse_comment", "parse_bogus_comment", "parse_pi", "parse_starttag", "parse_starttag",
          "check_for_whole_start_tag", "parse_endtag", "handle_startendtag"]
EMPTY = ["handle_starttag", "handle_endtag", "handle_charref", "handle_entityref", "handle_data", "handle_comment", "handle_decl", "handle_pi",
         "unknown_decl", "ParserBase.unknown_decl"]
RX_B = ["_declname_match", "_declstringlit_match", "_commentclose", "_markedsectionclose", "_msmarkedsectionclose"]
RX_H = ["interesting_normal", "incomplete", "entityref", "charref", "incomplete_charref", "attr_charref", "starttagopen", "endtagopen", "piclose",
        "commentclose", "commentabruptclose", "tagfind_tolerant", "attrfind_tolerant", "locatetagend", "attrfind_tolerant", "locatetagend",
        "attrfind_tolerant", "locatetagend"]


def call_body(p, c):
    n, i, k, b, t = c["name"], c["i"], c["k"], c["b"], U(c["t"])
    f = getattr(B if n in BODY_B or n.startswith("ParserBase") else H, n.split(".")[-1])
    pair = lambda v: list(v)
    match n:
        case "ParserBase.reset" | "reset" | "getpos" | "close" | "clear_cdata_mode" | "get_starttag_text":
            return result(p, lambda: f(p), {"getpos": pair, "get_starttag_text": J}.get(n, lambda v: v))
        case "__init__":
            return result(p, lambda: f(p, convert_charrefs=b, scripting=i == 1))
        case "updatepos" | "_scan_name" | "_parse_doctype_subset" | "_parse_doctype_element" | "_parse_doctype_attlist" | "_parse_doctype_notation" | "_parse_doctype_entity":
            return result(p, lambda: f(p, i, k), (lambda v: [J(v[0]), v[1]]) if n == "_scan_name" else lambda v: v)
        case "parse_marked_section" | "ParserBase.parse_comment" | "parse_comment" | "parse_bogus_comment":
            return result(p, lambda: f(p, i, b))
        case "handle_starttag":
            return result(p, lambda: f(p, t, i))
        case _ if n in EMPTY:
            return result(p, lambda: f(p, t))
        case "feed":
            return result(p, lambda: f(p, t))
        case "set_cdata_mode":
            return result(p, lambda: f(p, t, escapable=b))
        case "_set_support_cdata" | "goahead":
            return result(p, lambda: f(p, b))
        case "handle_startendtag":
            return result(p, lambda: f(p, t, [(t, None)]))
        case _:
            return result(p, lambda: f(p, i))


def run_python(c):
    fn = c["fn"]
    if fn == "hp.rx":
        n = c["name"]
        if n.startswith("cdata"):
            p = re.compile({"cdata script": r"</script(?=[\t\n\r\f />])", "cdata k&": r"&|</sk(?=[\t\n\r\f />])"}[n], re.I | re.A)
        else:
            p = getattr(_markupbase if n in RX_B else M, n)
        t, i = U(c["t"]), c["i"]
        g = lambda m, k: J(m.group(k)) if k <= m.re.groups else None
        e = lambda m: m and [m.start(), m.end(), g(m, 1), g(m, 2), g(m, 3)]
        return {"ok": [e((p if n.endswith("_match") else p.match)(t, i)), e((p.__self__ if n.endswith("_match") else p).search(t, i))]}
    if fn == "hp.init":
        p = Scripted.__new__(Scripted)
        p.log, p.tape = [], [dict(a) for a in c["tape"]]
        try:
            assert H.__init__(p, *c["args"], **{U(n): v for n, v in c["kw"]}) is None
        except TypeError:
            return {"ok": "TypeError"}
        except Exception:
            pass
        return {"ok": [p.convert_charrefs, p.scripting]}
    if fn == "hp.attr":
        t = U(c["t"])

        def e(f):
            try:
                return J(f())
            except Exception as x:
                return [clsname(x), str(x)]
        return {"ok": [e(lambda: M._unescape_attrvalue(t)), e(lambda: M._replace_attr_charref(re.compile("(?s).*").match(t)))]}
    if fn == "hp.tok":
        p = HandSE.__new__(HandSE)
        p.log, p.tape = [], []
        H.__init__(p, convert_charrefs=c["convert"], scripting=c["scripting"])
        p._set_support_cdata(c["support"])
        try:
            for x in c["pieces"]:
                p.feed(U(x))
            p.close()
        except Exception as x:
            return {"ok": [clsname(x), str(x)]}
        return {"ok": [e[:3] + e[4:] for e in p.log]}
    if fn == "hp.run":
        p = (HandSE if c["se"] else Hand).__new__(HandSE if c["se"] else Hand)
        p.log, p.tape = [], [dict(a) for a in c["tape"]]
        H.__init__(p, convert_charrefs=c["convert"], scripting=c["scripting"])

        def go():
            for a in c["ops"]:
                try:
                    act(p, a)
                except Exception as x:
                    p.log.append(["exc", clsname(x), str(x)])
        return result(p, go)
    cls = {"hp.body": Scripted, "hp.decl": HandSE if c.get("html") else Base}[fn]
    p = cls.__new__(cls)
    if isinstance(p, H):
        H.reset(p)
    else:
        p.__dict__.update(Hand().__dict__)
        p._HTMLParser__starttag_text = None
        B.reset(p)
    p.log, p.tape = [], [dict(a) for a in c["tape"]]
    p.rawdata, p._decl_otherchars = U(c["raw"]), U(c["other"])
    if fn == "hp.decl":
        p.convert_charrefs = True
        return result(p, lambda: B.parse_declaration(p, c["i"]))
    p.lineno, p.offset, p.convert_charrefs, p.scripting = c["lineno"], c["offset"], c["convert"], c["scripting"]
    p._support_cdata, p._parse_threshold = c["support"], c["threshold"]
    p._pending = [U(x) for x in c["pending"]]
    p._pending_len = sum(map(len, p._pending))
    if c["elem"] is not None:
        H.set_cdata_mode(p, U(c["elem"]), escapable=c["escapable"])
    p._escapable = c["escapable"]
    return call_body(p, c)


# --- texts ---

WS = ["", "", "", " ", " ", "\t", "\n", "\r", "\f", "\x0b", "\xa0", "  ", "\n ", "\x85"]
NAME = ["a", "b", "A", "x", "div", "Br", "a1", "é", "a:b", "İ", "K", "a-b", "a_b", "a.b", "\ud800", "Σ", "aΣ"]
RAWEL = ["script", "style", "xmp", "iframe", "noembed", "noframes", "textarea", "title", "plaintext", "noscript", "SCRIPT", "Title", "PlainText"]
NUM = ["1", "65", "38", "60", "128", "0", "x41", "X3c", "x", "12a", "x4g", "", "0" * 33 + "65", "0" * 40, "x" + "0" * 35 + "41", "999999999", "xd800"]
ENT = ["amp", "lt", "gt", "notit", "not", "copy", "a.b", "a-", "amp-", "a", "CounterClockwiseContourIntegral", "nbsp", "é", "zz", "ampx" * 9]
AT = ["b", "c", "B", "=", "'", '"', "b'", "é", "data-x", "/", "<", "b\x0bc"]


def ws(rng):
    return rng.choice(WS)


def ref(rng):
    return rng.choice(["&#" + rng.choice(NUM), "&" + rng.choice(ENT)]) + rng.choice([";", ";", "", " ", "=", "<", "a", "-"])


def words(rng):
    return "".join(rng.choice(["foo", " ", "\n", "x y", "&", "<", ">", "é", "'", '"', "=", ";", "-", "]", ref(rng), ref(rng), "bar baz " * 5]) for _ in range(rng.randrange(4)))


def value(rng):
    v = "".join(rng.choice(["v", " ", "/", ">", "=", "\n", "<", ref(rng), ref(rng), "é"]) for _ in range(rng.randrange(3)))
    q = rng.choice(["'", '"', "'", '"', ""])
    return q + (v if q else v.replace(" ", "")) + (q if rng.random() < .9 else "")


def tag(rng):
    t = rng.choice(["<", "<", "<", "</"]) + rng.choice(NAME + RAWEL)
    for _ in range(rng.choice([0, 0, 1, 2, 3])):
        t += rng.choice([" ", " ", " ", "\n", "/", "", ws(rng)]) + rng.choice(AT)
        if rng.random() < .7:
            t += ws(rng) + "=" + ws(rng) + value(rng)
    return t + ws(rng) + rng.choice([">", ">", ">", "/>", "/ >", "", "//>"])


def name(rng):
    return rng.choice(["foo", "a", "B-c", "x.y_1", "é", "1a", "", "if", "CDATA", "temp", "endif", "Else", "include"]) + ws(rng)


def lit(rng):
    return rng.choice(['"', "'"]) + rng.choice(["", "a b", ">", "-//W3C//", "]", "\n"]) + rng.choice(['"', "'", '"', "'", ""]) + ws(rng)


def inner(rng):
    k = rng.randrange(8)
    if k == 0:
        return "<!--" + rng.choice(["", "x", "a > b", "-", "--"]) + rng.choice(["-->", "-- >", "->", ">", "--"])
    if k == 1:
        return "%" + name(rng) + rng.choice([";", "", ";"])
    if k == 2:
        return ws(rng)
    d = rng.choice(["ELEMENT", "ATTLIST", "ENTITY", "NOTATION", "attlist", "element", "foo"])
    t = "<!" + d + rng.choice([" ", "\n", " ", ""]) + rng.choice(["", "", "", "% ", "%", "%  \n"]) + name(rng)
    for _ in range(rng.randrange(4)):
        t += rng.choice([lambda: name(rng) + name(rng), lambda: lit(rng), lambda: "(" + rng.choice(["a|b", "a, b", ""]) + rng.choice([")", ")", ""]) + ws(rng),
                         lambda: "#" + name(rng), lambda: name(rng) + "(a|b) " + lit(rng), lambda: name(rng) + "CDATA #REQUIRED "])()
    return t + rng.choice([">", ">", ">", "", "]"])


def decl(rng):
    k = rng.randrange(10)
    if k < 5:
        t = "<!" + rng.choice(["DOCTYPE", "doctype", "Doctype", "ELEMENT", "attlist", "link", "foo", ""]) + rng.choice([" ", " ", "\n", ""])
        for _ in range(rng.randrange(4)):
            t += rng.choice([name(rng), lit(rng), name(rng), "&", ",", "é"])
        if rng.random() < .6:
            t += "[" + "".join(inner(rng) for _ in range(rng.randrange(4))) + rng.choice(["]", "]", "]", ""]) + ws(rng)
        return t + rng.choice([">", ">", ">", ""])
    if k < 7:
        return "<![" + ws(rng) + name(rng) + rng.choice(["[", "", "x]"]) + words(rng) + rng.choice(["]]>", "] ]>", "]>", "] >", "]]", "]\n]\n>", ""])
    return rng.choice(["<![CDATA[" + words(rng) + rng.choice(["]]>", ">", "]]", ""]), "<!--" + rng.choice(["", "-", ">", "->", "x", "--!", "- -"]) + words(rng) +
                       rng.choice(["-->", "--!>", "-- >", "--", "--!", "-", ""]), "<?" + words(rng) + rng.choice([">", "?>", ""]), "<!" + words(rng) + ">", "</" + words(rng) + ">", "<!>", "</>"])


def raw_elem(rng):
    e = rng.choice(RAWEL)
    return "<" + e + rng.choice(["", " a=b", " "]) + ">" + words(rng) + rng.choice(["", tag(rng), "</" + e, "<!--", "</" + e + "x>", "</" + e[:2]]) + words(rng) + \
        rng.choice(["</" + e + ">", "</" + e.swapcase() + " >", "</" + e + "/x='>'>", "</" + e, ""]) + words(rng)


def damage(rng, t):
    t = list(t)
    for _ in range(rng.choice([0, 0, 0, 1, 1, 2, 4])):
        if t:
            i = rng.randrange(len(t))
            t[i:i + rng.randrange(3)] = rng.choice(["", "", "<", ">", "/", "!", "-", "&", "#", ";", "'", '"', "=", " ", "\n", "[", "]", "%", "(", "x"])
    if rng.random() < .3:
        t = t[:rng.randrange(len(t) + 1)]
    return "".join(t)


def document(rng):
    if rng.random() < .002:
        return "a &#" + "1" * 4301 + ";"
    return damage(rng, "".join(rng.choice([words, tag, tag, tag, decl, raw_elem, ref])(rng) for _ in range(rng.choice([1, 1, 2, 3, 5]))))


def an_act(rng, raw, body):
    r = rng.random()
    if body and r < .6:
        n = len(raw)
        a = {"a": "ret", "j": rng.choice([rng.randrange(n + 1), rng.randrange(n + 1), rng.randrange(n + 1), n, -1, -2, n + 3, n - 1])}
        if rng.random() < .8:
            a["t"] = J(rng.choice(["doctype", "attlist", "element", "entity", "notation", "temp", "cdata", "if", "endif", "link", "x", "linktype"]))
        return a
    if r < (.72 if body else .75):
        return NONE
    return rng.choice([lambda: {"a": "raise", "e": rng.choice([["ValueError", "v"], ["Mine", "m"], ["AssertionError", ""]])},
                       lambda: {"a": "feed", "t": J(document(rng)[:30])}, lambda: {"a": "close"}, lambda: {"a": "reset"},
                       lambda: {"a": "cdata", "t": J(rng.choice(RAWEL + ["b", "x"])), "b": rng.random() < .5}, lambda: {"a": "clear"},
                       lambda: {"a": "support", "b": rng.random() < .5}, lambda: {"a": "setraw", "t": J(document(rng)[:40])},
                       lambda: {"a": "setconvert", "b": rng.random() < .5}])()


def cut(rng, t):
    if rng.random() < .15:
        return list(t)
    l = sorted(rng.randrange(len(t) + 1) for _ in range(rng.choice([0, 1, 1, 2, 4])))
    return [t[a:b] for a, b in zip([0] + l, l + [len(t)])]


def gen_case(rng):
    if rng.random() < .03:
        kw = rng.sample(["convert_charrefs", "scripting", "bogus"], rng.choice([0, 1, 1, 2, 2, 3]))
        return dict(mod="textlibs", fn="hp.init", args=[rng.random() < .5 for _ in range(rng.choice([0, 0, 0, 0, 1, 2]))], kw=[[J(n), rng.random() < .5] for n in kw], tape=[])
    r = rng.random()
    if r < .2:
        return dict(mod="textlibs", fn="hp.tok", convert=rng.random() < .5, scripting=rng.random() < .3, support=rng.random() < .8,
                    pieces=[J(x) for x in cut(rng, document(rng))])
    if r < .4:
        t = document(rng)
        ops = [{"a": "feed", "t": J(x)} for x in cut(rng, t)] + [{"a": "close"}] * (rng.random() < .85)
        if rng.random() < .1:
            ops.insert(rng.randrange(len(ops) + 1), rng.choice([{"a": "close"}, {"a": "reset"}, {"a": "support", "b": False}]))
        tape = [an_act(rng, t, False) for _ in range(rng.randrange(8))] if rng.random() < .3 else []
        return dict(mod="textlibs", fn="hp.run", convert=rng.random() < .5, scripting=rng.random() < .3, se=rng.random() < .3, tape=tape, ops=ops)
    if r < .5:
        t = rng.choice(["", "", "x", "\n"]) + damage(rng, decl(rng)) + rng.choice(["", " ", "x"])
        html = rng.random() < .3
        tape = [an_act(rng, t, False) for _ in range(rng.randrange(3))] if rng.random() < .3 else []
        if not html:
            tape = [a for a in tape if a["a"] in ("none", "raise", "setraw")]
        return dict(mod="textlibs", fn="hp.decl", html=html, tape=tape, raw=J(t), other=J(rng.choice(["", "", "&,"])), i=max(t.find("<!"), 0))
    if r < .6:
        n = rng.choice(RX_B + RX_H + ["cdata script", "cdata k&"])
        t = rng.choice([document, decl, tag, lambda r: lit(r) + tag(r), lambda r: name(r) + tag(r)[1:], lambda r: ref(r) + words(r),
                        lambda r: rng.choice(["</script", "</SK", "</ſK", "</SCRİPT", "</sK", "&"]) + rng.choice([" ", "", ">", "x"])])(rng)
        return dict(mod="textlibs", fn="hp.rx", name=n, t=J(t), i=rng.choice([0, 0, 1, 1, 2, -1, len(t), rng.randrange(len(t) + 1)]))
    if r < .65:
        t = rng.choice([ref(rng), value(rng), words(rng), ref(rng) + ref(rng)])
        return dict(mod="textlibs", fn="hp.attr", t=J(t))
    n = rng.choice(BODY_B[2:] + BODY_B + BODY_H * 2 + EMPTY)
    t = rng.choice(["", "", "", "\n", "x"]) + (decl(rng) if n in BODY_B else document(rng))
    if rng.random() < .3:
        t = damage(rng, t)
    pre = {"parse_starttag": "<", "check_for_whole_start_tag": "<", "parse_endtag": "</", "parse_pi": "<?", "parse_comment": "<!--", "parse_bogus_comment": "<!",
           "parse_html_declaration": "<!", "parse_declaration": "<!", "parse_marked_section": "<![", "ParserBase.parse_comment": "<!--"}.get(n)
    i = rng.randrange(len(t) + 1)
    if pre and rng.random() < .9:
        if t.find(pre) < 0:
            t = pre + t
        i = t.find(pre)
    if n == "__init__":
        i = rng.randrange(2)
    elif rng.random() < .03:
        i = rng.choice([-1, -2, len(t) + 2])
    return dict(mod="textlibs", fn="hp.body", name=n, raw=J(t), i=i, k=rng.choice([rng.randrange(len(t) + 1), len(t)]), b=rng.random() < .5,
                t=J(rng.choice([rng.choice(RAWEL), rng.choice(NAME), document(rng)[:20]]) if n != "set_cdata_mode" else rng.choice(RAWEL + ["b", "É", "aΣ"])),
                lineno=rng.randrange(1, 4), offset=rng.randrange(5), other=J(rng.choice(["", "&,"])), convert=rng.random() < .5, scripting=rng.random() < .5,
                support=rng.random() < .8, escapable=rng.random() < .5, threshold=rng.choice([1, 1, 5, 30]),
                pending=[J(document(rng)[:5]) for _ in range(rng.choice([0, 0, 1, 2]))], elem=J(rng.choice([None, None, None, "script", "title", "b", "plaintext"])),
                tape=[an_act(rng, t, True) for _ in range(rng.randrange(10))])


if __name__ == "__main__":
    common.main(gen_case, run_python)
