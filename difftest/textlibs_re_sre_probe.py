"""Named inputs for the textlibs-re-sre-* registry entries (Modules/_sre/sre.c, CPython 3.15.2).

Each check is CPython's outcome on one input; the entry notes cite the check names as the inputs on
which a named wrong function gives something else. Prints "OK <n> <version>" when all agree.
Run: python3 difftest/textlibs_re_sre_probe.py
"""
import re, _sre, sys, array
ok = 0
def chk(name, f, expect):
    global ok
    try:
        got = f()
    except Exception as e:
        got = (type(e).__name__, str(e))
    if got != expect:
        print("FAIL", name, got, expect); return
    ok += 1
def E(f):
    def g():
        try:
            f(); return "noexc"
        except Exception as e:
            return (type(e).__name__, str(e))
    return g
class Long: pass
Long.__name__ = "L" * 300
P = re.compile
# getstring
chk("gs-bytearray-accepted", lambda: P(b'a').search(bytearray(b'xa')).span(), (1, 2))
chk("gs-noncontig-refused", E(lambda: P(b'a').search(memoryview(b'abcd')[::2])), ("TypeError", "expected string or bytes-like object, got 'memoryview'"))
chk("gs-trunc200", E(lambda: P('a').search(Long())), ("TypeError", "expected string or bytes-like object, got '" + "L"*200 + "'"))
chk("gs-charsize", lambda: P('\u20ac').search('a\u20ac\U0001F600').span(), (1, 2))
# state_init
chk("si-clamp-neg", lambda: P('a').search('abc', -5).span(), (0, 1))
chk("si-no-swap", lambda: P('a*').search('abc', 2, 1), None)
chk("si-str-on-bytes", E(lambda: P('a').search(b'a')), ("TypeError", "cannot use a string pattern on a bytes-like object"))
chk("si-bytes-on-str", E(lambda: P(b'a').search('a')), ("TypeError", "cannot use a bytes pattern on a string-like object"))
chk("si-order", E(lambda: P('a').search(5, 2**63)), ("OverflowError", "Python int too large to convert to C ssize_t"))
# getslice/state_getslice
s = "abcd"
chk("gsl-identity", lambda: P('.*').fullmatch(s).group() is s, True)
class S(str): pass
chk("gsl-subclass-copy", lambda: type(P('.*').fullmatch(S("ab")).group()), str)
chk("gsl-findall-unset-empty", lambda: P('(a)|b').findall('b'), [''])
chk("gsl-split-unset-none", lambda: P('(a)|b').split('xbx'), ['x', None, 'x'])
b = b"abcd"
chk("gsl-bytes-identity", lambda: P(b'.*').fullmatch(b).group() is b, True)
# new_match
chk("nm-group-unset", lambda: P('(a)?b').search('b').span(1), (-1, -1))
chk("nm-lastindex", lambda: P('(a)(b)?').search('a').lastindex, 1)
chk("nm-pos", lambda: (lambda m: (m.pos, m.endpos))(P('b').search('abc', -3, 99)), (0, 3))
# match-like
chk("ml-prefix-anchored", lambda: P('b').match('ab'), None)
chk("ml-full", lambda: P('a').fullmatch('ab'), None)
chk("ml-search", lambda: P('b').search('ab').span(), (1, 2))
chk("ml-pos-first", E(lambda: P('a').search('a', 1.5, 2**64)), ("TypeError", "'float' object cannot be interpreted as an integer"))
chk("ml-alias", lambda: P('a').match is not None and P('a').match('ab').span(), (0, 1))
# scanner
sc = P('a').scanner('aa')
chk("sc-step1", lambda: sc.search().span(), (0, 1))
chk("sc-step2", lambda: sc.search().span(), (1, 2))
chk("sc-exhaust", lambda: (sc.search(), sc.search()), (None, None))
sc2 = P('a|').scanner('ba')
chk("sc-empty-advance", lambda: [sc2.search().span() for _ in range(3)], [(0, 0), (1, 2), (2, 2)])
chk("sc-match-anchored", lambda: P('a').scanner('ba').match(), None)
chk("sc-lastindex-reset", lambda: (lambda sc: (sc.search().lastindex, sc.search().lastindex))(P('(a)|b').scanner('ab')), (1, None))
ba = bytearray(b'aa'); sc3 = P(b'a').scanner(ba)
chk("sc-holds-buffer", E(lambda: ba.append(1)), ("BufferError", "Existing exports of data: object cannot be re-sized"))
it = P('a').finditer('a')
chk("fi-stop", lambda: [m.span() for m in it], [(0, 1)])
chk("fi-scanner-pos", lambda: [m.span() for m in P('a').finditer('aaa', 1, 2)], [(1, 2)])
chk("fi-pos-err", E(lambda: P('a').finditer('a', 2**63)), ("OverflowError", "Python int too large to convert to C ssize_t"))
chk("sc-lastmark-reset", lambda: (lambda sc: (sc.search().span(1), sc.search().span(1)))(P('(a)|b').scanner('ab')), ((0, 1), (-1, -1)))
# template
chk("tpl-even", E(lambda: _sre.template(P('a'), ['', 0])), ("TypeError", "invalid template"))
chk("tpl-neg", E(lambda: _sre.template(P('a'), ['', -1, ''])), ("TypeError", "invalid template"))
chk("tpl-nonint", E(lambda: _sre.template(P('a'), ['', 'x', ''])), ("TypeError", "an integer is required"))
chk("tpl-big", E(lambda: _sre.template(P('a'), ['', 2**63, ''])), ("OverflowError", "Python int too large to convert to C ssize_t"))
chk("tpl-ok", lambda: type(_sre.template(P('a'), ['x', 0, ''])).__name__, "SRE_Template")
class Ix:
    def __index__(self): return 1
chk("tpl-index-obj", E(lambda: _sre.template(P('a'), ['', Ix(), ''])), ("TypeError", "an integer is required"))
chk("tpl-first-bad-neg", E(lambda: _sre.template(P('a'), ['', -1, '', 'x', ''])), ("TypeError", "invalid template"))
chk("tpl-first-bad-obj", E(lambda: _sre.template(P('a'), ['', 'x', '', -1, ''])), ("TypeError", "an integer is required"))
chk("tpl-big-neg", E(lambda: _sre.template(P('a'), ['', -2**63 - 1, ''])), ("OverflowError", "Python int too large to convert to C ssize_t"))
chk("tpl-min", E(lambda: _sre.template(P('a'), ['', -2**63, ''])), ("TypeError", "invalid template"))
# expand
chk("ex-unset-empty", lambda: P('(a)?b').search('b').expand(r'[\1]'), '[]')
chk("ex-nosuch", E(lambda: P('a').search('a').expand(r'\g<1>')), ("PatternError", "invalid group reference 1 at position 3"))
chk("ex-order", lambda: P('(a)(b)').search('ab').expand(r'\2-\1'), 'b-a')
lit = 'xyz'
chk("ex-literal", lambda: P('a').search('a').expand(lit), 'xyz')
chk("ex-bytes", lambda: P(b'(a)').search(b'a').expand(bytearray(br'<\1>')), b'<a>')
# compile_template
chk("ct-str-subclass", lambda: P('a').sub(S(r'[\g<0>]'), 'ab'), '[a]b')
chk("ct-bytearray-retry", lambda: P(b'a').sub(bytearray(br'[\g<0>]'), b'ab'), b'[a]b')
chk("ct-int", E(lambda: P('a').sub(5, 'ab')), ("TypeError", "decoding to str: need a bytes-like object, int found"))
chk("ct-released", E(lambda: (lambda m: (m.release(), P(b'a').sub(m, b'a')))(memoryview(b'x'))), ("ValueError", "operation forbidden on released memoryview object"))
# findall
chk("fa-pos-gt-end", lambda: P('').findall('abc', 2, 1), [])
chk("fa-shape1", lambda: P('(a)').findall('aa'), ['a', 'a'])
chk("fa-shape2", lambda: P('(a)(b)?').findall('a'), [('a', '')])
chk("fa-shape0", lambda: P('a').findall('aa'), ['a', 'a'])
chk("fa-empty", lambda: P('x*').findall('ab'), ['', '', ''])
chk("fa-whole-match", lambda: P('a').findall('xaya'), ['a', 'a'])
chk("fa-group1-not-whole", lambda: P('a(b)').findall('abab'), ['b', 'b'])
chk("fa-all-matches", lambda: P('a').findall('aaa'), ['a', 'a', 'a'])
chk("fa-empty-advance", lambda: P('a|').findall('ba'), ['', 'a', ''])
chk("fa-unset-empty", lambda: P('(a)|(b)').findall('ab'), [('a', ''), ('', 'b')])
chk("fa-reset-lastmark", lambda: P('(a)|b').findall('ab'), ['a', ''])
# split
chk("sp-neg", lambda: P('a').split('bab', -1), ['bab'])
chk("sp-max", lambda: P('a').split('aaa', 1), ['', 'aa'])
chk("sp-groups", lambda: P('(a)').split('bab'), ['b', 'a', 'b'])
w = 'bbb'
chk("sp-identity", lambda: P('a').split(w)[0] is w, True)
chk("sp-maxsplit-first", E(lambda: P('a').split(5, 1.5)), ("TypeError", "'float' object cannot be interpreted as an integer"))
chk("sp-segment", lambda: P('-').split('a-b-c'), ['a', 'b', 'c'])
chk("sp-groups-each", lambda: P('(-)').split('a-b-c'), ['a', '-', 'b', '-', 'c'])
chk("sp-empty-advance", lambda: P('x*').split('ab'), ['', 'a', 'b', ''])
chk("sp-maxsplit2", lambda: P('-').split('a-b-c-d', 2), ['a', 'b', 'c-d'])
chk("sp-tail-empty", lambda: P('-').split('a-'), ['a', ''])
# sub
chk("sub-neg", lambda: P('a').subn('x', 'aaa', -1), ('aaa', 0))
chk("sub-count", lambda: P('a').subn('x', 'aaa', 2), ('xxa', 2))
chk("sub-identity", lambda: P('z').sub('x', w) is w, True)
def boom(m): raise ValueError("boom")
chk("sub-callable-raise", E(lambda: P('a').sub(boom, 'a')), ("ValueError", "boom"))
chk("sub-filter-before-subject", E(lambda: P('a').sub(5, 7)), ("TypeError", "decoding to str: need a bytes-like object, int found"))
chk("sub-literal-nocompile", lambda: P('a').sub('$1', 'a'), '$1')
chk("sub-count-first", E(lambda: P('a').sub(5, 'a', 1.5)), ("TypeError", "'float' object cannot be interpreted as an integer"))
chk("sub-none-callable", lambda: P('a').sub(lambda m: None, 'bab'), 'bb')
chk("sub-segments", lambda: P('b').subn('X', 'abcbd'), ('aXcXd', 2))
chk("sub-template-each", lambda: P('(b)').sub(r'<\1>', 'abcb'), 'a<b>c<b>')
chk("sub-callable-each", lambda: P(r'\d').sub(lambda m: str(int(m.group()) * 2), 'a1b2'), 'a2b4')
chk("sub-empty-advance", lambda: P('x*').subn('-', 'abc'), ('-a-b-c-', 4))
chk("sub-bytes", lambda: P(b'b').sub(b'X', b'abcb'), b'aXcX')
# hash/richcompare
p1 = P('a'); p2 = _sre.compile('a', p1.flags, list(re._compiler._code(re._parser.parse('a'), 0)), 0, {}, ())
chk("h-eq", lambda: hash(p1) == hash(p2), True)
chk("h-flags", lambda: hash(P('a')) != hash(P('a', re.I)), True)
chk("h-unhashable", E(lambda: hash(_sre.compile(bytearray(b'a'), 0, [1], 0, {}, ()))), ("TypeError", "unhashable type: 'bytearray'"))
chk("rc-ne", lambda: P('a') != P('a', re.I), True)
chk("rc-eq", lambda: P('a') == P('a'), True)
chk("rc-lt", lambda: P('a').__lt__(P('a')), NotImplemented)
chk("rc-other", lambda: P('a') == 'a', False)
class Raise(str):
    def __eq__(self, o): raise ValueError("eq")
    __hash__ = str.__hash__
pr1 = _sre.compile(Raise('a'), 32, [1], 0, {}, ()); pr2 = _sre.compile(Raise('a'), 32, [1], 0, {}, ())
chk("rc-identity-first", lambda: pr1 == pr1, True)
chk("rc-raises", E(lambda: pr1 == pr2), ("ValueError", "eq"))
chk("rc-code-first", lambda: pr1 == _sre.compile(Raise('a'), 0, [1], 0, {}, ()), False)
# compile
chk("c-flags-first", E(lambda: _sre.compile(5, 2**31, None, -1, [], [])), ("OverflowError", "Python int too large to convert to C int"))
chk("c-code-type", E(lambda: _sre.compile('a', 0, None, 0, {}, ())), ("TypeError", "compile() argument 'code' must be list, not None"))
chk("c-neg", E(lambda: _sre.compile('a', 0, [-1], 0, {}, ())), ("OverflowError", "can't convert negative value to unsigned int"))
chk("c-32", E(lambda: _sre.compile('a', 0, [2**32], 0, {}, ())), ("OverflowError", "regular expression code size limit exceeded"))
chk("c-64", E(lambda: _sre.compile('a', 0, [2**64], 0, {}, ())), ("OverflowError", "Python int too large to convert to C unsigned long"))
chk("c-gi-type", E(lambda: _sre.compile('a', 0, [1], 0, [], ())), ("TypeError", "compile() argument 'groupindex' must be dict, not list"))
chk("c-pattern-after-code", E(lambda: _sre.compile(5, 0, ['x'], 0, {}, ())), ("TypeError", "an integer is required"))
chk("c-pattern", E(lambda: _sre.compile(5, 0, [1], 0, {}, ())), ("TypeError", "expected string or bytes-like object, got 'int'"))
chk("c-validate", E(lambda: _sre.compile('a', 0, [99], 0, {}, ())), ("RuntimeError", "invalid SRE code"))
gi = {'x': 1}
px = _sre.compile('(?P<x>a)', 32, list(re._compiler._code(re._parser.parse('(?P<x>a)'), 0)), 1, gi, (None, 'x'))
gi['y'] = 2
chk("gi-live", lambda: dict(px.groupindex), {'x': 1, 'y': 2})
chk("gi-empty-new", lambda: (lambda p: (type(p.groupindex).__name__, p.groupindex is not p.groupindex))(P('a')), ('dict', True))
chk("gi-proxy", lambda: type(P('(?P<x>a)').groupindex).__name__, 'mappingproxy')
# last*
chk("li-none", lambda: P('a').search('a').lastindex, None)
chk("lg-name", lambda: P('(?P<x>a)').search('a').lastgroup, 'x')
chk("lg-unnamed", lambda: P('(?P<x>a)(b)').search('ab').lastgroup, None)
chk("lg-none", lambda: P('(a)').search('a').lastgroup, None)
# regs
m = P('(a)?b').search('b')
chk("regs-content", lambda: m.regs, ((0, 1), (-1, -1)))
chk("regs-cached", lambda: m.regs is m.regs, True)
chk("pair-span", lambda: P('(a)').search('xa').span(1), (1, 2))
chk("regs-pair-order", lambda: P('(a)').search('xa').regs, ((1, 2), (1, 2)))
chk("regs-group0", lambda: P('b(c)?').search('ab').regs, ((1, 2), (-1, -1)))
# match repr
chk("mr", lambda: repr(P('a+').search('x' + 'a' * 60)), "<re.Match object; span=(1, 61), match='" + 'a' * 49 + ">")
chk("mr-bytes", lambda: repr(P(b'a').search(b'a')), "<re.Match object; span=(0, 1), match=b'a'>")
chk("mr-span", lambda: repr(P('b').search('ab')), "<re.Match object; span=(1, 2), match='b'>")
# unicode helpers
chk("u-neg", lambda: _sre.unicode_tolower(-5), -5)
chk("u-big", lambda: _sre.unicode_tolower(0x110000 + 65), 0x110000 + 65)
chk("u-iscased-big", lambda: _sre.unicode_iscased(0x110041), False)
chk("u-ascii", lambda: [_sre.unicode_tolower(c) == _sre.ascii_tolower(c) for c in range(128)] == [True] * 128, True)
chk("u-iscased-ascii", lambda: [_sre.unicode_iscased(c) == _sre.ascii_iscased(c) for c in range(128)] == [True] * 128, True)
chk("u-range", E(lambda: _sre.unicode_tolower(2**31)), ("OverflowError", "Python int too large to convert to C int"))
chk("u-nonascii", lambda: _sre.unicode_tolower(0xC9), 0xE9)
chk("u-iscased-dotless", lambda: _sre.unicode_iscased(0x131), True)
# validator (_validate and its helpers): _sre.compile(None, 0, code, groups, {}, ())
def V(code, groups=0):
    return E(lambda: _sre.compile(None, 0, code, groups, {}, ()))
BAD = ("RuntimeError", "invalid SRE code")
chk("v-ok", V([16, 97, 1]), "noexc")
chk("v-mark-2g", V([17, 0, 17, 1, 1], 1), "noexc")
chk("v-mark", V([17, 2, 1], 1), BAD)
chk("v-groupref", V([11, 1, 1], 1), BAD)
chk("v-groupref-ok", V([11, 0, 1], 1), "noexc")
chk("v-in-failure", V([13, 4, 16, 97, 1, 1]), BAD)
chk("v-in-ok", V([13, 4, 16, 97, 0, 1]), "noexc")
chk("v-jump-end", V([15, 0, 1]), BAD)
chk("v-branch-ok", V([7, 5, 16, 97, 15, 7, 5, 16, 98, 15, 2, 0, 1]), "noexc")
chk("v-branch-target", V([7, 5, 16, 97, 15, 7, 5, 16, 98, 15, 3, 0, 1]), BAD)
chk("v-repeat-until", V([23, 5, 0, 1, 16, 97, 18, 1]), "noexc")
chk("v-repeat-success", V([23, 5, 0, 1, 16, 97, 1, 1]), BAD)
chk("v-possessive-success", V([28, 5, 0, 1, 16, 97, 1, 1]), "noexc")
chk("v-possessive-until", V([28, 5, 0, 1, 16, 97, 18, 1]), BAD)
chk("v-min-max", V([24, 6, 2, 1, 16, 97, 1, 1]), BAD)
chk("v-info-none", V([14, 4, 0, 1, 1, 1]), "noexc")
chk("v-info-flags", V([14, 4, 5, 1, 1, 1]), BAD)
chk("v-big-wrap", V([13, 68, 10, 2**29] + [0] * 64 + [0, 1]), "noexc")
chk("v-big-one", V([13, 68, 10, 1] + [0] * 64 + [0, 1]), BAD)
chk("v-groups-neg", V([1], -1), BAD)
chk("v-groups-max", V([1], 2**30 - 1), "noexc")
chk("v-groups-over", V([1], 2**30), BAD)
chk("v-empty", V([]), BAD)
chk("v-no-success", V([16, 97, 0]), BAD)
# ValidatorSpec wrong functions (ReSreValidate.lean): no input is OobReach, so each must raise, not crash
chk("v-mark-raise", V([17, 0, 1], 0), BAD)
chk("v-mark-lit35", V([17, 0, 16, 35, 1], 0), BAD)
chk("v-success-only", V([1], 0), "noexc")
chk("v-in-short", V([13, 3, 16, 97, 0, 1]), BAD)
chk("v-info-short-inarray", V([14, 2, 1, 0, 0, 1, 0, 16, 0, 1]), BAD)
# pattern_repr: _sre.compile(obj, flags, [SUCCESS], 0, {}, ())
def R(obj, fl):
    return lambda: repr(_sre.compile(obj, fl, [1], 0, {}, ()))
chk("r-str-unicode", R("a", 32), "re.compile('a')")
chk("r-bytes-unicode", R(b"a", 32), "re.compile(b'a', re.UNICODE)")
chk("r-none-unicode", R(None, 32), "re.compile(None, re.UNICODE)")
chk("r-str-unicode-ascii", R("a", 32 | 256), "re.compile('a', re.UNICODE|re.ASCII)")
chk("r-order", R("a", 256 | 2 | 64), "re.compile('a', re.IGNORECASE|re.VERBOSE|re.ASCII)")
chk("r-rest", R("a", 2 | 1 | 512), "re.compile('a', re.IGNORECASE|0x201)")
chk("r-neg", R("a", -1), "re.compile('a', re.IGNORECASE|re.LOCALE|re.MULTILINE|re.DOTALL|re.UNICODE|"
    "re.VERBOSE|re.DEBUG|re.ASCII|0xfffffe01)")
chk("r-min", R("a", -2**31), "re.compile('a', 0x80000000)")
chk("r-trunc", lambda: len(R("x" * 300, 0)()), len("re.compile(") + 200 + 1)
# match_getitem
m2 = re.search("(?P<x>a)(?P<y>b)?", "za")
m0 = re.search("(a)(b)?", "za")
chk("g-0", lambda: m2[0], "a")
chk("g-name", lambda: m2["x"], "a")
chk("g-unset", lambda: m2["y"], None)
chk("g-bool", lambda: m2[True], "a")
chk("g-neg", E(lambda: m2[-1]), ("IndexError", "no such group"))
chk("g-huge", E(lambda: m2[2**100]), ("IndexError", "no such group"))
chk("g-hugeneg", E(lambda: m2[-2**100]), ("IndexError", "no such group"))
chk("g-past", E(lambda: m2[3]), ("IndexError", "no such group"))
chk("g-missing", E(lambda: m2["q"]), ("IndexError", "no such group"))
chk("g-float", E(lambda: m2[1.5]), ("IndexError", "no such group"))
chk("g-unh-named", E(lambda: m2[[]]), ("TypeError", "cannot use 'list' as a dict key (unhashable type: 'list')"))
chk("g-unh-plain", E(lambda: m0[[]]), ("IndexError", "no such group"))
chk("g-name-plain", E(lambda: m0["x"]), ("IndexError", "no such group"))
class RaiseIdx:
    def __index__(self): raise ValueError("i")
chk("g-index-raises", E(lambda: m0[RaiseIdx()]), ("ValueError", "i"))
pbig = _sre.compile("(a)", 0, list(re._compiler._code(re._parser.parse("(a)"), 0)), 1, {"g": 2**64}, (None, "g"))
chk("g-name-overflow", E(lambda: pbig.search("a")["g"]), ("OverflowError", "Python int too large to convert to C ssize_t"))
print("OK", ok, sys.version.split()[0])
