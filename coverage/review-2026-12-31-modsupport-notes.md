# Review FB: Python/modsupport.c, structmember.c, pystrcmp.c (31 FAITHFUL, 1 HOLLOW)

## HOLLOW: PyMember_GetOne (structmember-get)
- `Law.get` has the hypothesis `Inside p s`, whose first part is `p + 8 <= (raw s).length`, for every member type; the frame
  says so too ("at least 8 bytes from its start on"). C reads 1, 2 or 4 bytes for the small types.
- Ordinary inputs without 8 bytes behind the start (offsets read on 3.15.2):
  - `typing.TypeVar('T').__contravariant__`: Py_T_BOOL at 73, basicsize 80; `__infer_variance__` at 74; the same in TypeVarTuple, ParamSpec
  - `zlib._ZlibDecompressor().eof`, `.needs_input`: Py_T_BOOL at 177 and 178, basicsize 184
  - any `struct { PyObject_HEAD int a; int b; }`: b at 20 of 24
- Wrong function that passes: one that is right only when 8 bytes follow, e.g. gives NULL for a small member at the end.
- Naming the limit does not help: it drops documented member types at an ordinary place.
- Mend: ask for the k bytes that the type reads (1, 2, 4 or 8; for STRING_INPLACE the bytes up to the NUL; none for
  _Py_T_NONE, an unknown type and Py_RELATIVE_OFFSET). The model `getOne_` needs no change. Then drop the sentence from the
  frame and put members at the very end of the block in the difftest (it always leaves 8 bytes).

## Frame sentence that also touches the other structmember rows
- PyMember_SetOne: `Write` asks only for `p + k <= length`, so the Lean law covers the last small member, but the shared frame
  narrows it in English. Counted FAITHFUL; the sentence should go.
- member_get_object always reads 8 bytes, and _PyMember_GetOffset reads none: not affected.

## Limits judged acceptable
- Formats that read behind the NUL: brackets that do not match are a programmer's error. I tried the author's reader on all 290135
  formats of up to 7 characters of `()[]#&,sO` with matching brackets: none reads on, as the frame says.
- Module without a dict: by the entry unreachable before the module is cleared (not tried); the branch is in the law.
- References after a failed build; which array and *p_nargs in _Py_VaBuildStack(): the first is named, the others are in the law
  and follow from lines 562-597. The reference of AddIntConstant / AddStringConstant is in the law and follows from PyModule_Add().
- Memory failures are in the laws; no test reaches them.

## Small wording (no verdict)
- buildvalue-items says for tuple, list and stack that a negative n gives NULL, but not for do_mkdict(); the law has it.
- modsupport frame: the text of PyModule_AddStringConstant() is not said to be non-NULL.
- Msp/Wrong.lean: the heading speaks of a name that is not cut, but no converter there drops the 200-byte cut; the law refuses it.
- structmember frame: a negative offset is not named; the model takes a natural number.

## CPython
- PyModule_AddObjectRef(), branch without a dict: PyModule_GetName() gives NULL there, which goes to '%s'. Unchanged on today's main.
- Today's main differs from 3.15.2 in these three files only by `#ifdef` for `#if Py_GIL_DISABLED` in PyABIInfo_Check().

## Not checked
- No Lean, lake or difftest was run; that the proofs build is taken from the running build.
- The proof files were read only in small part (law assembly, get_law); Smb/Wrong.lean only to the first PyMember_GetOne()
  cases, Bvl/Wrong.lean only its beginning. The Gta world behind the difftests was not reviewed.
- C behaviour was judged by reading; the interpreter was used only for the member offsets. Free-threaded branches: outside the build.
