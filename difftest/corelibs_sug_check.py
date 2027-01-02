"""What the entries csuggest-* say, on python3 itself: _suggestions._generate_suggestions(), which calls _Py_CalculateSuggestions()."""

import _suggestions
import _testinternalcapi

f = _suggestions._generate_suggestions


def same(a, b):
    assert a == b, (a, b)


# the closest, and the first of those that are equally near
same(f(["fob", "foa", "foo1"], "foo"), "fob")
same(f(["foa", "Foo", "fob"], "foo"), "Foo")
same(f(["foa", "fOo", "Foo"], "foo"), "fOo")
# the name itself does not count
same(f(["foo"], "foo"), None)
same(f(["foo", "fob"], "foo"), "fob")
# (3 + 3 + 3) / 3: one letter and one case, but not two letters
same((f(["Fob"], "foo"), f(["fab"], "foo"), f(["fbb"], "foo")), ("Fob", None, None))
same((f([""], "a"), f([""], ""), f(["a"], "")), (None, None, None))
same((f(["b"], "a"), f(["A"], "a")), (None, "A"))
# @ and ` are no letters in two cases, and only ASCII letters are
same((f(["`"], "@"), f(["É"], "é"), f(["aé"], "aÉ")), (None, "É", "aé"))
# 750 names
same((f(["foo"] * 748 + ["fob"], "foo"), f(["foo"] * 749 + ["fob"], "foo")), ("fob", None))
# 40 bytes in the middle
a, b = "x" + "a" * 39, "y" + "a" * 38 + "b"
same(f([b], a), b)
a, b = "x" + "a" * 40, "y" + "a" * 39 + "b"
same(f([b], a), None)
same(f(["x" + "a" * 60], "y" + "a" * 60), "x" + "a" * 60)
# a name that cannot be encoded ends it, also after a near one
for names, name in (["fob", "\ud800"], "foo"), (["fob"], "\ud800"):
    try:
        f(names, name)
    except UnicodeEncodeError as e:
        same(e.reason, "surrogates not allowed")
    else:
        raise AssertionError
same(f(["\ud800"] * 750, "foo"), None)
# the other function
same(_testinternalcapi.test_edit_cost(), None)
print("the suggestions are checked")
