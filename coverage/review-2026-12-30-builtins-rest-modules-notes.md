# Review CQ: bltinmodule.c (36 rows) and moduleobject.c (25 rows)

61 FAITHFUL, 0 HOLLOW. Method: C body, mirror, law and English read side by side. Every law is `law <-> Gives f` for all outsides,
so a function that differs from the mirror on some outside is refused; the review therefore was about mirror against source.
About 65 calls were run on 3.15.2 (t2.py, t3.py, tty.py here) and all agree with the model.

## HOLLOW rows
None.

## Limits that are missing in the frames (notes, no defect in scope)
- blt-input: say that the line of PyOS_Readline() is a C string, so it stops at a null byte. The builtin uses strlen(). The list
  `readline` may contain 0, and for such a list the law strips the last element of the whole list. PyOS_StdioReadline() itself
  takes "ab\0cd\n" for an unfinished line and goes on reading, seen with a pty. The difftest has no line with a null byte.
- blt-build-class: `repr200` maps code points with Char.ofNat, so a repr() with a lone surrogate (only from a `__repr__` of a
  metaclass or a str subclass) gives a null character in the text. mobj has the sentence on surrogates, runFrame has not.
- blt-lazy-import: the branch `builtins module has no dict` (:343-348) is not in the model. It cannot be reached, since tp_new sets
  md_dict; the mobj frame says so, runFrame does not.
- blt-eval, blt-exec: "`__builtins__` is put into globals" is a step that can raise: a frozendict without `__builtins__` is
  TypeError("cannot assign __builtins__ to frozendict globals"). The law covers it (Ask); the English could name it, because it
  lists frozendict among the good globals without a word.
- mobj-object: the file name in the SystemError of PyModule_GetDict() is __FILE__, so it depends on the build directory.
- blt-init: which functions the module is created with (builtin_methods) is in the step `create` and not told.

## CPython
- `__lazy_import__("json", None)` is TypeError on 3.15.2 though the signature says globals=None. Known: gh-161229, closed; main takes
  None for a missing argument, for locals too. The model is right for 3.15.2 and has to change at the next pin. Nothing to file.
- input() losing the last character: already in bugs/, duplicate of gh-149495.
- No new bug, no lead on security or memory safety.

## Rows that count already
- builtin___import___impl (importsys-*): statement and source looked at only; one call with the five arguments. No objection.

## Easy bodies
23: the 16 of blt-one-call, builtin_dir, module_repr, _Py_module_getattro, module___init___impl, PyModule_GetDict, PyModule_GetName,
PyModule_GetFilename.

## Not checked
- No Lean, lake or difftest run; that the build passes and that the difftests give 100% is taken from the entries.
- Of the wrong functions, EnvWrong.lean and the end of In.lean were read; RunWrong, AttrWrong and ObjWrong were not opened.
- Not run on 3.15.2: branches for C code without a frame, a pending lazy submodule, -P, the C API functions, syntax trees,
  _feature_version, the audit events, the two codec ways back of input().
- Diff.lean, EnvDiff.lean, RunDiff.lean and the difftest scripts were only searched, not read.
- Code that Argument Clinic makes, as the frames say.
