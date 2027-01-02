"""What the entry of lean/PyLean/CoreLibs/Ums.lean says about the module unicodedata, on python3 itself."""

import importlib.util
import re
import sys
import unicodedata as u
from pathlib import Path

import corelibs_cln

assert u.unidata_version == "17.0.0" and u.ucd_3_2_0.unidata_version == "3.2.0"
assert type(u.ucd_3_2_0) is u.UCD and u.UCD.__name__ == "UCD" and u.UCD.__module__ == "unicodedata"
try:
    u.UCD()
    raise AssertionError
except TypeError:
    pass
assert repr(u._ucnhash_CAPI).startswith('<capsule object "unicodedata._ucnhash_CAPI" at ')
new = [n for n in vars(u) if not n.startswith("__") and not callable(getattr(u, n)) or n == "UCD"]
assert new == ["unidata_version", "UCD", "ucd_3_2_0", "_ucnhash_CAPI"], new
# a second module has a state, a type and an object of its own, and a capsule with the same pointer
spec = importlib.util.find_spec("unicodedata")
other = importlib.util.module_from_spec(spec)
spec.loader.exec_module(other)
assert other is not u and other.UCD is not u.UCD and other.ucd_3_2_0 is not u.ucd_3_2_0
if hasattr(u, "iter_graphemes"):
    a, b = iter(u.iter_graphemes("a")), iter(other.iter_graphemes("a"))
    assert type(a) is not type(b) and type(a) is type(u.iter_graphemes("b")) and type(next(a)) is not type(next(b))
model = (Path(__file__).resolve().parent.parent / "lean/PyLean/CoreLibs/Ums/Model.lean").read_text()
assert re.search(r'  doc := "(.*)"', model)[1].replace("\\n", "\n") == u.__doc__
import ctypes

get = ctypes.pythonapi.PyCapsule_GetPointer
get.restype, get.argtypes = ctypes.c_void_p, [ctypes.py_object, ctypes.c_char_p]
name = b"unicodedata._ucnhash_CAPI"
assert get(u._ucnhash_CAPI, name) == get(other._ucnhash_CAPI, name) != None
destructor = ctypes.pythonapi.PyCapsule_GetDestructor
destructor.restype, destructor.argtypes = ctypes.c_void_p, [ctypes.py_object]
assert destructor(u._ucnhash_CAPI) is None
assert sys.version_info[:3] == (3, 15, 2)
print("ok")
