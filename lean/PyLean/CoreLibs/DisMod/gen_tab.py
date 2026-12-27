"""Writes Tab.lean from the tables of `opcode` and `dis` of the running interpreter: python3 gen_tab.py > Tab.lean (CPython 3.15.2)."""

import dis
import opcode
import sys

assert sys.version_info[:3] == (3, 15, 2)
q = lambda s: '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'
nums = lambda l: "[" + ", ".join(map(str, l)) + "]"
strs = lambda l: "[" + ", ".join(map(q, l)) + "]"
N = len(dis._all_opname)
assert opcode.opname == dis._all_opname and len(set(dis._all_opname)) == N and all(dis._all_opname[v] == k for k, v in dis._all_opmap.items())
print('''import PyLean.CoreLibs.InspectMod.Outside

/-! The tables of `opcode` that Lib/dis.py uses, CPython 3.15.2. Written by gen_tab.py from the interpreter; difftest/corelibs_dis_diff.py compares every use of them. An opcode stands for its name in a dict that has names for keys. -/

namespace PyLean.CoreLibs.DisMod.Tab
''')
def d(name, ty, v, doc):
    print(f"/-- {doc} -/\ndef {name} : {ty} := {v}")
d("allNames", "List String", strs(dis._all_opname), "`_all_opname`, which is equal to `opname`.")
d("deoptmap", "List (Nat × Nat)", "[" + ", ".join(f"({dis._all_opmap[a]}, {dis._all_opmap[b]})" for a, b in dis.deoptmap.items()) + "]", "`deoptmap`.")
d("cacheEntries", "List (Nat × Nat)", "[" + ", ".join(f"({dis._all_opmap[a]}, {b})" for a, b in opcode._inline_cache_entries.items()) + "]", "`_inline_cache_entries`.")
d("cacheFormat", "List (Nat × List (String × Nat))", "[" + ", ".join(f"({dis._all_opmap[a]}, [" + ", ".join(f"({q(x)}, {y})" for x, y in b.items()) + "])" for a, b in opcode._cache_format.items()) + "]", "`_cache_format`.")
for n in ("hasarg", "hasconst", "hasname", "hasjrel", "hasjabs", "hasjump", "hasexc", "haslocal", "hasfree", "hascompare"):
    d(n, "List Nat", nums(getattr(opcode, n)), f"`{n}`.")
d("cmpOp", "List String", strs(opcode.cmp_op), "`cmp_op`.")
d("nbOps", "List String", strs(b for a, b in opcode._nb_ops), "The second parts of `_nb_ops`.")
d("intrinsic1", "List String", strs(opcode._intrinsic_1_descs), "`_intrinsic_1_descs`.")
d("intrinsic2", "List String", strs(opcode._intrinsic_2_descs), "`_intrinsic_2_descs`.")
d("specialMethods", "List String", strs(opcode._special_method_names), "`_special_method_names`.")
d("common", "List (Bool × String)", "[" + ", ".join(f"({str(isinstance(o, type)).lower()}, {q(o.__name__ if isinstance(o, type) else repr(o))})" for o in opcode._common_constants) + "]", "`_common_constants`: whether it is a class, and its `__name__` or repr.")
for n in "CONVERT_VALUE SET_FUNCTION_ATTRIBUTE ENTER_EXECUTOR IMPORT_NAME LOAD_GLOBAL LOAD_SMALL_INT BINARY_OP LOAD_ATTR LOAD_SUPER_ATTR CALL_INTRINSIC_1 CALL_INTRINSIC_2 LOAD_COMMON_CONSTANT LOAD_SPECIAL LOAD_FAST_LOAD_FAST LOAD_FAST_BORROW_LOAD_FAST_BORROW STORE_FAST_LOAD_FAST STORE_FAST_STORE_FAST IS_OP CONTAINS_OP END_ASYNC_FOR JUMP_BACKWARD JUMP_BACKWARD_NO_INTERRUPT CACHE EXTENDED_ARG STORE_NAME STORE_GLOBAL LOAD_CONST".split():
    d(n, "Nat", dis._all_opmap[n], f"`opmap['{n}']`.")
print("\nend PyLean.CoreLibs.DisMod.Tab")
