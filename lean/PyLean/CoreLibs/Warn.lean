import PyLean.Registry
import PyLean.CoreLibs.Warn.Diff
import PyLean.CoreLibs.Warn.Props
import PyLean.CoreLibs.Warn.FiltersProps
import PyLean.CoreLibs.Warn.OptionProps
import PyLean.CoreLibs.Warn.WarnCallProps
import PyLean.CoreLibs.Warn.ContextProps
import PyLean.CoreLibs.Warn.FmtProps
import PyLean.CoreLibs.Warn.MatchFnProps
import PyLean.CoreLibs.Warn.DeprProps
import PyLean.CoreLibs.Warn.UnawaitedProps
import PyLean.CoreLibs.Warn.ShowCProps
import PyLean.CoreLibs.Warn.ShowCExact
import PyLean.CoreLibs.Warn.CapiProps

/-! Registry for the `Warn` area of CoreLibs: Python/_warnings.c and Lib/_py_warnings.py,
`warn_explicit` in both twins, CPython 3.15.2. -/

namespace PyLean.CoreLibs.Warn

open PyLean.Registry

def cFns : List String := ["warn_explicit", "get_filter", "check_matched", "already_warned", "update_registry",
  "get_once_registry", "get_default_action", "get_warnings_attr", "call_show_warning", "warnings_warn_explicit_impl"]

def entries : List Entry := [
  { id := "warn-capi-fork", pyFile := "Python/_warnings.c"
    pyFns := ["_PyWarnings_BeforeFork", "_PyWarnings_AfterFork"]
    statement := "After os.fork() from a thread t, the child's warnings lock is the parent's (owner t and recursion level) when t held it, and free otherwise, so the child's thread can always take it, and the saved flag is false again."
    source := ":286-299 with _PyRecursiveMutex_at_fork_reinit (Python/lock.c)", status := .proven
    prop := ``ForkSpec, thm := some ``fork_proven
    notes := "Difftest warn.capi_* (WARN_CAPI=1, Warn/DiffCapi.lean): the C API called through ctypes.PyDLL on 3.15.2 (the unexported functions through real async generators, coroutines, os.fork and _warnings.warn_explicit(module_globals=...)), from generated Python frame stacks in a new thread; 3 seeds x 17000 cases (11, 12, 13), 100% (capi_fork: 346, 336, 372 cases; the parent holds the lock 0..3 deep from the forking thread, from another thread, or not at all, and the child reports whether it holds it, how many _release_lock() calls succeed and whether _acquire_lock() returns). Wrong functions rejected on 3.15.2: the identity (the lock kept owned by another thread: the child of a fork while another thread held it gets a free lock, 0 releases, acquire returns); always free (a fork while the forking thread held it 3 deep: the child holds it, 3 releases succeed); keeping the owner but resetting the level to 1 (that child: 3 releases, not 1)." },
  { id := "warn-capi-get-source-line", pyFile := "Python/_warnings.c"
    pyFns := ["get_source_line"]
    statement := "get_source_line(module_globals, lineno): _bless_my_loader(module_globals) first (its exception propagates); the module name is module_globals['__spec__'].name when __spec__ is present and not None (a missing name attribute falls back, other lookup errors propagate), else module_globals['__name__']; with no name (missing or None) the result is None; a missing loader.get_source gives None and other lookup errors propagate; get_source(name) raising ImportError or a subclass gives None, any other exception propagates; a None source gives None; a non-str source raises TypeError 'must be str, not <type>'; otherwise line lineno (from 1) of source.splitlines() (str.splitlines line breaks, \\r\\n one break), None when lineno is out of range."
    source := ":1213-1296 with Objects/stringlib/split.h:336-388", status := .proven
    prop := ``GetSourceLineSpec, thm := some ``getSourceLine_proven
    notes := "Difftest warn.capi_* (WARN_CAPI=1, Warn/DiffCapi.lean): the C API called through ctypes.PyDLL on 3.15.2 (the unexported functions through real async generators, coroutines, os.fork and _warnings.warn_explicit(module_globals=...)), from generated Python frame stacks in a new thread; 3 seeds x 17000 cases (11, 12, 13), 100% (capi_gsl: 2184, 2141, 2233 cases; dict and frozendict globals, __spec__ missing, None, without name, raising AttributeError or ValueError, a key whose __eq__ raises, loaders raising ImportError, ModuleNotFoundError, an ImportError subclass or ValueError, returning None, bytes or strs over line-break characters incl. \\v \\f \\x1c \\x85 \\u2028 and CR LF, linenos -2**31..2**31-1). Wrong functions rejected on 3.15.2: the 3.14.7 body (__name__ only: __spec__.name 'pkg.m' with __name__ 'm' gives pkg.m's line 'P2'); ImportError not cleared (an ImportError subclass from get_source gives None); no range check / PyList_GetItem without the lineno bounds (lineno 0 and 3 of a 2-line source give None); the line stripped (line 1 of '  a \\r\\nb' is '  a '); splitting on \\n only (line 3 of '  a \\r\\nb\\x0cc' is 'c'). Scope: the name and source are strs or (for the name) one opaque object; the loader lookup is modelled as an attribute read on the result of _bless_my_loader." },
  { id := "warn-capi-warn-unicode", pyFile := "Python/_warnings.c"
    pyFns := ["warn_unicode"]
    statement := "warn_unicode(category, message, s, source) is C warnings.warn(message, category, s, source=source) with RuntimeWarning for a NULL category, for every Py_ssize_t stack level and every category (it is not checked), and records source exactly when the warning is shown through _showwarnmsg."
    source := ":1381-1396", status := .proven
    prop := ``WarnUnicodeSpec, thm := some ``warnUnicode_proven
    notes := "Difftest warn.capi_* (WARN_CAPI=1, Warn/DiffCapi.lean): the C API called through ctypes.PyDLL on 3.15.2 (the unexported functions through real async generators, coroutines, os.fork and _warnings.warn_explicit(module_globals=...)), from generated Python frame stacks in a new thread; 3 seeds x 17000 cases (11, 12, 13), 100%. The hypothesis on s is the Py_ssize_t type invariant. Wrong functions rejected on 3.15.2 (through PyErr_WarnEx and PyErr_ResourceWarning): UserWarning for a NULL category (category 9 RuntimeWarning shown); the source dropped (PyErr_ResourceWarning(src, ...) shows source src); the stack level ignored (stack level 2 shows the caller's caller, b.py). A stack level of -2**63 warns from <sys>: setup_context's --stack_level wraps (:1047; WarnCall.cDecIters, measured), a case the difftest generates." },
  { id := "warn-capi-warn-ex", pyFile := "Python/_warnings.c"
    pyFns := ["PyErr_WarnEx", "warn_unicode"]
    statement := "PyErr_WarnEx(category, text, s): a text that is not valid UTF-8 fails with the strict decoder's UnicodeDecodeError before anything else runs; otherwise it is C warnings.warn(text, category or RuntimeWarning, s), with no source, for every Py_ssize_t s."
    source := ":1456-1466", status := .proven
    prop := ``PyErrWarnExSpec, thm := some ``pyErrWarnEx_proven
    notes := "Difftest warn.capi_* (WARN_CAPI=1, Warn/DiffCapi.lean): the C API called through ctypes.PyDLL on 3.15.2 (the unexported functions through real async generators, coroutines, os.fork and _warnings.warn_explicit(module_globals=...)), from generated Python frame stacks in a new thread; 3 seeds x 17000 cases (11, 12, 13), 100% (capi_ex: 3477, 3420, 3448 cases; NULL, Warning, non-Warning, non-callable and raising-constructor categories, texts with invalid UTF-8, surrogates, U+2028, every action, stack levels -2**63..2**63-1 over generated stacks and registries). Wrong functions rejected on 3.15.2: UserWarning for NULL (RuntimeWarning shown); s + 1 frames (s = 1 warns from the calling frame a.py:2); the replace error handler (b'a\\x80b' raises UnicodeDecodeError ... 0x80 in position 1); a category check (the int 5 as category: TypeError 'int' object is not callable from the call, after the registry of the frame was created). PyErr_Warn is excluded (not exported)." },
  { id := "warn-capi-warn-format-v", pyFile := "Python/_warnings.c"
    pyFns := ["_PyErr_WarnFormatV", "warn_unicode"]
    statement := "_PyErr_WarnFormatV(source, category, s, format, args): a non-ASCII byte in the format fails first (ValueError naming the byte), then the conversions in order (the first raising str()/repr() propagates); otherwise C warnings.warn(message, category or RuntimeWarning, s, source=source)."
    source := ":1398-1413 with PyUnicode_FromFormatV (Objects/unicodeobject.c:3169-3180, unicode_from_format :3115-3167, unicode_fromformat_arg :2698-3113)", status := .proven
    prop := ``WarnFormatVSpec, thm := some ``warnFormatV_proven
    notes := "Difftest warn.capi_* (WARN_CAPI=1, Warn/DiffCapi.lean): the C API called through ctypes.PyDLL on 3.15.2 (the unexported functions through real async generators, coroutines, os.fork and _warnings.warn_explicit(module_globals=...)), from generated Python frame stacks in a new thread; 3 seeds x 17000 cases (11, 12, 13), 100% (through PyErr_WarnFormat, PyErr_ResourceWarning and _PyErr_WarnFormat). Conversions modelled: literal text, %%, %s (UTF-8 bytes, replace handler), %d, %U, %S, %R. Wrong functions rejected on 3.15.2: no ASCII check (format b'\\xc3\\xa9': ValueError 'PyUnicode_FromFormatV() expects an ASCII-encoded format string, got a non-ASCII byte: 0xc3'); a failed conversion skipped (a %R whose repr raises ValueError('sv') raises it and warns nothing); UserWarning for NULL (RuntimeWarning shown)." },
  { id := "warn-capi-warn-format", pyFile := "Python/_warnings.c"
    pyFns := ["PyErr_WarnFormat", "_PyErr_WarnFormatV", "warn_unicode"]
    statement := "PyErr_WarnFormat(category, s, format, ...): the formatting errors of PyUnicode_FromFormatV first; otherwise C warnings.warn(message, category or RuntimeWarning, s) with no source."
    source := ":1415-1426", status := .proven
    prop := ``PyErrWarnFormatSpec, thm := some ``pyErrWarnFormat_proven
    notes := "Difftest warn.capi_* (WARN_CAPI=1, Warn/DiffCapi.lean): the C API called through ctypes.PyDLL on 3.15.2 (the unexported functions through real async generators, coroutines, os.fork and _warnings.warn_explicit(module_globals=...)), from generated Python frame stacks in a new thread; 3 seeds x 17000 cases (11, 12, 13), 100% (capi_fmt: 1982, 2017, 1976 cases; formats over literals, %%, %s with invalid UTF-8, %d at C int limits, %U, %S and %R of objects whose str/repr return non-ASCII, '' or raise or return an int). Wrong functions rejected on 3.15.2: %S as repr ('%S|%R' of an object with str and repr 'é\\u2028'-like gives both texts as written: 'é |é -5é' for %S|%R%d%s); a source attached (shown source None); UserWarning for NULL (RuntimeWarning shown)." },
  { id := "warn-capi-warn-format-private", pyFile := "Python/_warnings.c"
    pyFns := ["_PyErr_WarnFormat", "_PyErr_WarnFormatV", "warn_unicode"]
    statement := "_PyErr_WarnFormat(source, category, s, format, ...): the formatting errors first; otherwise C warnings.warn(message, category or RuntimeWarning, s, source=source)."
    source := ":1428-1439", status := .proven
    prop := ``PrivWarnFormatSpec, thm := some ``privWarnFormat_proven
    notes := "Difftest warn.capi_* (WARN_CAPI=1, Warn/DiffCapi.lean): the C API called through ctypes.PyDLL on 3.15.2 (the unexported functions through real async generators, coroutines, os.fork and _warnings.warn_explicit(module_globals=...)), from generated Python frame stacks in a new thread; 3 seeds x 17000 cases (11, 12, 13), 100% (not exported; reached through _PyErr_WarnUnawaitedAgenMethod, capi_agen: 1340, 1375, 1399 cases). Wrong functions rejected on 3.15.2: the source dropped (the shown warning's source is the async generator); stack level 2 (shown from the frame running the drop, a.py:2); a failed repr not propagated (a qualname whose repr raises ValueError('qr') warns nothing and reports qr to sys.unraisablehook)." },
  { id := "warn-capi-resource-warning", pyFile := "Python/_warnings.c"
    pyFns := ["PyErr_ResourceWarning", "_PyErr_WarnFormatV", "warn_unicode"]
    statement := "PyErr_ResourceWarning(source, s, format, ...): the formatting errors first; otherwise C warnings.warn(message, ResourceWarning, s, source=source)."
    source := ":1441-1453", status := .proven
    prop := ``PyErrResourceWarningSpec, thm := some ``pyErrResourceWarning_proven
    notes := "Difftest warn.capi_* (WARN_CAPI=1, Warn/DiffCapi.lean): the C API called through ctypes.PyDLL on 3.15.2 (the unexported functions through real async generators, coroutines, os.fork and _warnings.warn_explicit(module_globals=...)), from generated Python frame stacks in a new thread; 3 seeds x 17000 cases (11, 12, 13), 100% (capi_res: 1687, 1775, 1632 cases). Wrong functions rejected on 3.15.2: RuntimeWarning or UserWarning (ResourceWarning shown); the source dropped (source object 0 shown); the stack level ignored (s = 2 warns from b.py)." },
  { id := "warn-capi-warn-explicit-object", pyFile := "Python/_warnings.c"
    pyFns := ["PyErr_WarnExplicitObject"]
    statement := "PyErr_WarnExplicitObject(category, message, filename, lineno, module, registry) is warnings.warn_explicit(message, category, filename, lineno, module, registry) with RuntimeWarning for a NULL category, module omitted for NULL and registry None for NULL, for every C int lineno, its result and registry included."
    source := ":1480-1501", status := .proven
    prop := ``PyErrWarnExplicitObjectSpec, thm := some ``pyErrWarnExplicitObject_proven
    notes := "Difftest warn.capi_* (WARN_CAPI=1, Warn/DiffCapi.lean): the C API called through ctypes.PyDLL on 3.15.2 (the unexported functions through real async generators, coroutines, os.fork and _warnings.warn_explicit(module_globals=...)), from generated Python frame stacks in a new thread; 3 seeds x 17000 cases (11, 12, 13), 100% (capi_xo: 866, 842, 843 cases; str and Warning-instance messages, NULL, None, str and int modules, NULL/None/dict/stale/seen/int registries, linenos at C int limits). Wrong functions rejected on 3.15.2: UserWarning for NULL (RuntimeWarning shown); module None treated as NULL (module None: no warning, result 0, registry untouched); no registry type check (registry 5: TypeError \"'registry' must be a dict or None\"); the category used for a Warning-instance message (W1('w1') with category ValueError shows W1)." },
  { id := "warn-capi-warn-explicit", pyFile := "Python/_warnings.c"
    pyFns := ["PyErr_WarnExplicit", "PyErr_WarnExplicitObject"]
    statement := "PyErr_WarnExplicit(category, text, filename, lineno, module, registry): text (strict UTF-8), then filename (the filesystem codec), then module (strict UTF-8, when not NULL) are decoded, the first failure returned before anything else; otherwise warnings.warn_explicit(text, category or RuntimeWarning, filename, lineno, module, registry)."
    source := ":1503-1533", status := .proven
    prop := ``PyErrWarnExplicitSpec, thm := some ``pyErrWarnExplicit_proven
    notes := "Difftest warn.capi_* (WARN_CAPI=1, Warn/DiffCapi.lean): the C API called through ctypes.PyDLL on 3.15.2 (the unexported functions through real async generators, coroutines, os.fork and _warnings.warn_explicit(module_globals=...)), from generated Python frame stacks in a new thread; 3 seeds x 17000 cases (11, 12, 13), 100% (capi_x: 1662, 1660, 1661 cases). The filesystem decoder is a parameter; the difftest passes UTF-8 file names (Lean's String holds no lone surrogate, so surrogateescape results are out of the difftest's reach). Wrong functions rejected on 3.15.2: module decoded first (text b'\\xff' with module b'\\xc3': the error names 0xff in position 0); module NULL as None (NULL module warns, from the file name); UserWarning for NULL (RuntimeWarning shown); a lenient decoder (module b'a\\xc3' raises UnicodeDecodeError ... unexpected end of data)." },
  { id := "warn-capi-warn-explicit-format", pyFile := "Python/_warnings.c"
    pyFns := ["PyErr_WarnExplicitFormat"]
    statement := "PyErr_WarnExplicitFormat(category, filename, lineno, module, registry, format, ...): filename, then module, then the format are converted, the first failure returned; otherwise, for a non-NULL category, warnings.warn_explicit(message, category, filename, lineno, module, registry); for a NULL category, warn_explicit's registry check raises TypeError for a registry that is neither a dict nor None, and any other registry crashes (SIGSEGV) in PyObject_CallOneArg(NULL, message)."
    source := ":1535-1577 with warn_explicit :812-818, :830", status := .proven
    prop := ``PyErrWarnExplicitFormatSpec, thm := some ``pyErrWarnExplicitFormat_proven
    notes := "Difftest warn.capi_* (WARN_CAPI=1, Warn/DiffCapi.lean): the C API called through ctypes.PyDLL on 3.15.2 (the unexported functions through real async generators, coroutines, os.fork and _warnings.warn_explicit(module_globals=...)), from generated Python frame stacks in a new thread; 3 seeds x 17000 cases (11, 12, 13), 100% (capi_xf: 1742, 1737, 1713 cases; a NULL category run in a child interpreter given the case's registry, whose SIGSEGV or TypeError is the outcome). Wrong functions rejected on 3.15.2: the format converted before the module (module b'\\xff' with a %R that raises: UnicodeDecodeError, not the repr's ValueError); a conversion error skipped (ValueError('sv') raised); RuntimeWarning for NULL as in PyErr_WarnExplicit (a NULL category crashes: warn-capi-warn-explicit-format-null); a NULL category crashing whatever the registry (NULL category with registry 5: TypeError \"'registry' must be a dict or None\", process alive; the child gets the case's registry); the registry checked before the conversions (NULL category, registry 5, module b'\\xff': UnicodeDecodeError); fun _ => error (a non-NULL category with an ignore filter returns 0)." },
  { id := "warn-capi-warn-explicit-format-null", pyFile := "Python/_warnings.c"
    pyFns := ["PyErr_WarnExplicitFormat"]
    statement := "PyErr_WarnExplicitFormat is 'similar to PyErr_WarnExplicit, but uses PyUnicode_FromFormat': for a format with no conversion, the two agree on every category, NULL included (PyErr_WarnEx documents NULL as the default category)."
    source := "docs: Doc/c-api/exceptions.rst:442-447; PyErr_WarnExplicit reaches the NULL default :1486-1487 through :1527, PyErr_WarnExplicitFormat calls warn_explicit directly :1558-1569", status := .refuted
    prop := ``WarnExplicitFormatNull, thm := some ``warnExplicitFormatNull_refuted, bug := some "corelibs-warnings-explicit-format-null-category"
    notes := "PyErr_WarnExplicitFormat(NULL, 'f.py', 1, 'm', NULL, 'x') dies with SIGSEGV on 3.15.2 and main (PyObject_CallOneArg(NULL, message) in warn_explicit :830, reached when the registry is NULL, None or a dict; registry 5 raises TypeError first, :815-818); PyErr_WarnExplicit(NULL, 'x', 'f.py', 1, 'm', NULL) warns a RuntimeWarning. The crash is modelled as the outcome named SIGSEGV." },
  { id := "warn-capi-unawaited-agen", pyFile := "Python/_warnings.c"
    pyFns := ["_PyErr_WarnUnawaitedAgenMethod", "_PyErr_WarnFormat", "_PyErr_WarnFormatV", "warn_unicode"]
    statement := "_PyErr_WarnUnawaitedAgenMethod(agen, method) warns 'coroutine method <repr(method)> of <repr(agen.__qualname__)> was never awaited' as C warnings.warn(message, RuntimeWarning, 1, source=agen), a raising repr failing first; any failure goes to sys.unraisablehook with 'Exception ignored while finalizing async generator <repr(agen)>' (None when that repr raises), and the exception pending before the call is restored."
    source := ":1579-1591", status := .proven
    prop := ``UnawaitedAgenSpec, thm := some ``unawaitedAgen_proven
    notes := "Difftest warn.capi_* (WARN_CAPI=1, Warn/DiffCapi.lean): the C API called through ctypes.PyDLL on 3.15.2 (the unexported functions through real async generators, coroutines, os.fork and _warnings.warn_explicit(module_globals=...)), from generated Python frame stacks in a new thread; 3 seeds x 17000 cases (11, 12, 13), 100% (capi_agen: 1340, 1375, 1399 cases; asend/athrow/aclose objects dropped unawaited, qualnames 'q', 'f.<locals>.g', 'é', a str subclass whose repr raises ValueError('qr') and one whose str raises, every action incl. error). The address in repr(agen) is replaced by <REPR> on both sides. Wrong functions rejected on 3.15.2: %S for the qualname (the message quotes it: of 'q'); stack level 2 (a.py:2, the frame running the drop); the source dropped (source is the generator); the error not sent to the hook (action error: RuntimeWarning reported to sys.unraisablehook with that message, nothing raised)." },
  { id := "warn-capi-unawaited-coro", pyFile := "Python/_warnings.c"
    pyFns := ["_PyErr_WarnUnawaitedCoroutine", "_PyErr_WarnFormat", "_PyErr_WarnFormatV", "warn_unicode", "get_warnings_attr"]
    statement := "_PyErr_WarnUnawaitedCoroutine(coro): it looks up warnings._warn_unawaited_coroutine (importing warnings); a lookup error goes to sys.unraisablehook ('Exception ignored while finalizing coroutine <repr(coro)>', None when that repr raises); with the function, it calls it with coro, and a raised exception goes to the hook; the fallback 'coroutine '<str(cr_qualname)>' was never awaited' (C warnings.warn, RuntimeWarning, stack level 1, source=coro, failures to the hook) runs unless the call returned or raised a RuntimeWarning (or subclass); and that fallback text is what _warn_unawaited_coroutine warns for a coroutine without cr_origin."
    source := ":1594-1643 with get_warnings_attr :223-256 and Lib/_py_warnings.py:896-917", status := .proven
    prop := ``UnawaitedCoroSpec, thm := some ``unawaitedCoro_proven
    notes := "Difftest warn.capi_* (WARN_CAPI=1, Warn/DiffCapi.lean): the C API called through ctypes.PyDLL on 3.15.2 (the unexported functions through real async generators, coroutines, os.fork and _warnings.warn_explicit(module_globals=...)), from generated Python frame stacks in a new thread; 3 seeds x 17000 cases (11, 12, 13), 100% (capi_coro: 1714, 1697, 1723 cases; _warn_unawaited_coroutine returning, raising RuntimeWarning, a RuntimeWarning subclass or ValueError, deleted, or a module __getattr__ raising KeyError or a non-AttributeError; warnings import raising or sys.modules['warnings'] = None; qualnames whose str raises). Wrong functions rejected on 3.15.2: no hook (a returning _warn_unawaited_coroutine: no warning, called); the fallback skipped only for exactly RuntimeWarning (a RWSub raised: no fallback); the fallback always skipped on error (ValueError raised: reported, then the fallback warns); a lookup error not reported (KeyError reported, then the fallback warns); source None (source is the coroutine)." },
  { id := "warn-wm-init-exact", pyFile := "Lib/_py_warnings.py"
    pyFns := ["WarningMessage.__init__"]
    statement := "WarningMessage(...) stores its eight arguments unchanged and _category_name = category.__name__ when category is truthy (its __bool__ consulted; exceptions from __bool__ and __name__ propagate), else None."
    source := ":633-643", status := .proven
    prop := ``Fmt.WmInitSpec, thm := some ``Fmt.wmInit_proven
    notes := "Difftest warn.fmt (WARN_FMT=1) 3 seeds x 17000 cases, user objects as fallible callbacks; mutants of _py_warnings.py rejected on 3.15.2: category is not None test, module dropped, file/line swapped." },
  { id := "warn-wm-str-exact", pyFile := "Lib/_py_warnings.py"
    pyFns := ["WarningMessage.__str__"]
    statement := "str(WarningMessage) is the {message : %r, category : %r, module : %r, filename : %r, lineno : %s, line : %r} text over the stored fields, each repr/str callback's exception propagating in field order."
    source := ":645-649", status := .proven
    prop := ``Fmt.WmStrSpec, thm := some ``Fmt.wmStr_proven
    notes := "Difftest warn.fmt (WARN_FMT=1) 3 seeds x 17000 cases, user objects as fallible callbacks; mutants of _py_warnings.py rejected on 3.15.2: lineno %r, module omitted, category not its name." },
  { id := "warn-wm-repr-exact", pyFile := "Lib/_py_warnings.py"
    pyFns := ["WarningMessage.__repr__"]
    statement := "repr(WarningMessage) is '<' + type qualname + ' ' + str(self) + '>', exceptions of str(self) propagating."
    source := ":651-652", status := .proven
    prop := ``Fmt.WmReprSpec, thm := some ``Fmt.wmRepr_proven
    notes := "Difftest warn.fmt (WARN_FMT=1) 3 seeds x 17000 cases, user objects as fallible callbacks; mutants of _py_warnings.py rejected on 3.15.2: repr of fields, __module__ for qualname, no brackets." },
  { id := "warn-formatimpl-exact", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_formatwarnmsg_impl"]
    statement := "_formatwarnmsg_impl builds 'file:line: Cat: msg\n', the stripped source line (msg.line or linecache.getline, Exception from linecache import/getline swallowed, BaseException propagating), then the tracemalloc block (frames with their source lines, or the enable-tracemalloc hint, or nothing), with the unbound-linecache case when msg.line is given; every successful result ends in a newline."
    source := ":153-210", status := .proven
    prop := ``Fmt.FormatImplSpec, thm := some ``Fmt.formatImpl_proven
    notes := "Difftest warn.fmt (WARN_FMT=1) 3 seeds x 17000 cases, user objects as fallible callbacks; mutants of _py_warnings.py rejected on 3.15.2: no strip, except BaseException, inverted is_tracing, frame lines read despite unbound linecache." },
  { id := "warn-formatwarning-exact", pyFile := "Lib/_py_warnings.py"
    pyFns := ["formatwarning"]
    statement := "formatwarning(message, category, filename, lineno, line) equals _formatwarnmsg_impl of WarningMessage(message, category, filename, lineno, None, line), category named by category.__name__ even when falsy."
    source := ":127-130", status := .proven
    prop := ``Fmt.FormatwarningSpec, thm := some ``Fmt.formatwarning_proven
    notes := "Difftest warn.fmt (WARN_FMT=1) 3 seeds x 17000 cases, user objects as fallible callbacks; mutants of _py_warnings.py rejected on 3.15.2: line dropped, str(msg), _category_name used." },
  { id := "warn-showwarning-exact", pyFile := "Lib/_py_warnings.py"
    pyFns := ["showwarning"]
    statement := "showwarning writes exactly the formatwarning text to file, or to sys.stderr when file is None (nothing when that is None); OSError from write is swallowed, any other exception propagates; formatting errors propagate before any write; a recording context logs the message instead, and a current context whose log attribute was deleted raises AttributeError naming its class ('_GlobalContext', or '_Context' inside a context-aware catch_warnings)."
    source := ":121-124, :133-150", status := .proven
    prop := ``Fmt.ShowwarningSpec, thm := some ``Fmt.showwarning_proven
    notes := "Difftest warn.fmt (WARN_FMT=1) 3 seeds x 17000 cases, user objects as fallible callbacks, with _Context objects whose log was deleted and fresh interpreters under -X context_aware_warnings=1 (inside catch_warnings, catch_warnings(record=True), and outside); mutants of _py_warnings.py rejected on 3.15.2: line dropped, file ignored, every Exception swallowed; and the earlier model naming '_GlobalContext' for every context (99 of 300 missing-log cases mismatch)." },
  { id := "warn-globalctx-init-exact", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_GlobalContext.__init__"]
    statement := "_GlobalContext() has log = None, so _showwarnmsg_impl through the global context writes rather than records."
    source := ":68-69", status := .proven
    prop := ``Fmt.GlobalCtxSpec, thm := some ``Fmt.globalCtx_proven
    notes := "Difftest warn.fmt (WARN_FMT=1) 3 seeds x 17000 cases, user objects as fallible callbacks; mutants of _py_warnings.py rejected on 3.15.2: log = [], no log attribute, extra super().__init__([])." },
  { id := "warn-match-filename-exact", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_match_filename"]
    statement := "_match_filename(pattern, filename) returns the first truthy pattern.match result among: the filename itself (pos none); then, for a .py/.pyw (case-insensitive on Windows) or other filename, its module-like dotted form (slashes to dots, /__init__ dropped for .py) matched at 0 and after each dot; False when none matches; exceptions from match and truth tests propagate in that order."
    source := ":523-553", status := .proven
    prop := ``MatchFn.MatchFilenameSpec, thm := some ``MatchFn.matchFilename_proven
    notes := "Difftest warn.fmt (WARN_FMT=1) 3 seeds x 17000 cases, user objects as fallible callbacks; mutants of _py_warnings.py rejected on 3.15.2: 3.14 behaviour (no dotted loop), split on '/', keep /__init__." },
  { id := "warn-deprecated-init-exact", pyFile := "Lib/_py_warnings.py"
    pyFns := ["deprecated.__init__"]
    statement := "deprecated(message, category=, stacklevel=) accepts exactly isinstance(message, str) values, storing the three arguments unchanged; otherwise TypeError naming type(message).__name__."
    source := ":782-796", status := .proven
    prop := ``Depr.DeprInitSpec, thm := some ``Depr.deprInit_proven
    notes := "Difftest warn.fmt (WARN_FMT=1) 3 seeds x 17000 cases, user objects as fallible callbacks; mutants of _py_warnings.py rejected on 3.15.2: exact str check, stacklevel converted, repr of message." },
  { id := "warn-deprecated-call-exact", pyFile := "Lib/_py_warnings.py"
    pyFns := ["deprecated.__call__"]
    statement := "deprecated(...)(arg): category None only sets __deprecated__; a class gets wrapped __new__ (warning only for arg itself, object.__new__ argument check) and __init_subclass__ (own or inherited); a callable gets a wraps() wrapper marked coroutine iff iscoroutinefunction; otherwise TypeError; each warning is warn(msg, category, stacklevel + 1) computed per call; every exception propagates in order."
    source := ":798-870", status := .proven
    prop := ``Depr.DepCallSpec, thm := some ``Depr.depCall_proven
    notes := "Difftest warn.fmt (WARN_FMT=1) 3 seeds x 17000 cases, user objects as fallible callbacks; mutants of _py_warnings.py rejected on 3.15.2: warn for subclasses, stacklevel not +1, no takes-no-arguments check, __deprecated__ not set on arg." },
  { id := "warn-deprecated-fn-exact", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_deprecated"]
    statement := "_deprecated(name, message, remove=, _version=) formats remove[0], remove[1] (IndexError for shorter), raises RuntimeError when remove < version[:2] (tuple order) or equal and not alpha, else warns the default or formatted message as DeprecationWarning with stacklevel 3."
    source := ":876-892", status := .proven
    prop := ``Depr.DeprecatedFnSpec, thm := some ``Depr.deprecated_proven
    notes := "Difftest warn.fmt (WARN_FMT=1) 3 seeds x 17000 cases, user objects as fallible callbacks; mutants of _py_warnings.py rejected on 3.15.2: >= instead of >, alpha test inverted, stacklevel 2." },
  { id := "warn-unawaited-exact", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_warn_unawaited_coroutine"]
    statement := "_warn_unawaited_coroutine(coro) warns once (RuntimeWarning, stacklevel 2, source=coro) 'coroutine <qualname> was never awaited', plus, with cr_origin, the origin frames oldest first with stripped linecache lines and runs of more than three equal frames compressed (StackSummary rule), trailing newlines removed; import, getline and warn exceptions propagate."
    source := ":896-917", status := .proven
    prop := ``Unaw.UnawaitedSpec, thm := some ``Unaw.unawaited_proven
    notes := "Difftest warn.fmt (WARN_FMT=1) 3 seeds x 17000 cases, user objects as fallible callbacks; mutants of _py_warnings.py rejected on 3.15.2: origin not reversed, no rstrip, source omitted." },
  { id := "warn-show-warning-c-twin", pyFile := "Python/_warnings.c"
    pyFns := ["show_warning"]
    statement := "C's fallback printer show_warning (used when warnings._showwarnmsg is missing) writes the same text as Python's _showwarnmsg_impl, formatwarning(message, category, filename, lineno, line) with line the source line C got from module_globals, when format(o, '') is str(o), the writes succeed and linecache reads the line C's display_source_line reads."
    source := "twin: _py_warnings.py:133-210 (through :127-130) against _warnings.c:669-736", status := .refuted
    prop := ``ShowC.ShowWarningTwin, thm := some ``ShowC.showWarningTwin_refuted, bug := some "corelibs-warnings-c-show-warning-sourceline"
    notes := "A source line '    x = 1' from module_globals: Python writes '  x = 1', C writes the line raw ('    x = 1', no two-space indent; :711-722 compute the stripped `truncated` and never use it, :724 writes `sourceline`); showWarningTwin_witness gives C's exact writes. Also showWarningTwin_refuted_blank: a blank source line, Python nothing, C an empty line. Measured on 3.15.2 and main. The file name ranges over strs and str subclasses (FnView: C's str(filename) is the subclass's __str__, Python's f-string field is format(o, '') = str(o) for a str subclass, Objects/unicode_formatter.c:1801-1807; measured on 3.15.2, both write 'OTHER' for a subclass whose __str__ returns it)." },
  { id := "warn-show-warning-c-twin-narrow", pyFile := "Python/_warnings.c"
    pyFns := ["show_warning"]
    statement := "With no source line from module_globals (C reads the file itself through display_source_line), and a line whose surrounding whitespace is only leading spaces, tabs and form feeds, C's show_warning writes exactly formatwarning's text and reports no lost sys.stderr, for a file name that is a str or a str subclass (whose __str__ C writes and Python formats), when format(o, '') is str(o), the writes succeed and linecache reads, for that object, the line display_source_line reads from its data."
    source := "twin: _py_warnings.py:127-210 against _warnings.c:669-736 and traceback.c:486-634", status := .proven
    prop := ``ShowC.ShowWarningTwinNarrow, thm := some ``ShowC.showWarningTwinNarrow_proven
    notes := "Without the whitespace condition: showWarningTwinAnyLine_refuted, a file line 'x = 1 ' keeps its trailing space in C (display_source_line strips only leading ' ', '\\t', '\\f', traceback.c:593-609) and loses it in Python's strip(). Difftest warn.cshow (WARN_FMT=1): fresh 3.15.2 interpreters with warnings._showwarnmsg deleted, warn_explicit with module_globals source lines or a real file read by display_source_line, a recorder sys.stderr failing on chosen texts, None or deleted sys.stderr, a category whose __name__ raises or is 42, a text whose str() raises; 3 seeds x 17000 cases (1007, 986, 1031 cshow), 100%. Wrong models rejected on 3.15.2 (1500 cshow cases): the stripped line indented (146 mismatches), going on after a failed header write (125), no newline after the source line (145), no 'lost sys.stderr' (98), no indentation strip in display_source_line (8). File names now also str subclass instances (difftest fnsub, see warn-show-warning-c-exact)." },
  { id := "warn-show-warning-c-exact", pyFile := "Python/_warnings.c"
    pyFns := ["show_warning"]
    statement := "For all inputs, C show_warning's output on every path, each written out: category.__name__ raising writes nothing and prints no 'lost sys.stderr'; a deleted sys.stderr prints only 'lost sys.stderr'; a None (or str, int) sys.stderr writes nothing and prints nothing; for a file object, the header texts str(filename) (a str subclass's __str__, which may return other text or raise), ':lineno: ', str(name), ': ', str(text), newline are written in order up to, not including, the first whose str() raises or whose write raises, with nothing after; after a full header, a module_globals line is written raw then a newline (nothing if the line's write raises), else display_source_line writes nothing for a <...> name (tested on the file name's data, not its str()) or an unread line, else '  ', the line with leading spaces/tabs/form feeds removed, newline, cut at the first refused write. Never raises (every error cleared, :735)."
    source := "whole body :669-736 with fileobject.c:107-157 and traceback.c:486-634", status := .proven
    prop := ``ShowC.ShowWarningExact, thm := some ``ShowC.showWarningExact_proven
    notes := "ExactSpec (Warn/ShowCExact.lean) has one field per path (20), each with its explicit output list, not computed by the model. filename is a StrArg (its data and a fallible str() result), since warn_explicit's clinic converter only checks PyUnicode_Check (Python/clinic/_warnings.c.h:233) and passes a str subclass through to :689, where PyFile_WriteObject calls its __str__ (Objects/fileobject.c:119, object.c:801-840); warn_explicit does not str(), hash or compare it on the way (only, when module is omitted, a filter's module pattern is matched against it by _py_warnings._match_filename, check_matched :196-206, a separate row; measured: a subclass whose __hash__ and __eq__ raise is shown normally). Wrong functions rejected in Lean (¬ ExactSpec _, witnesses by decide +kernel): going on after str(text) or str(name) raises with '' in its place, writing a header when __name__ raises, writing anything when sys.stderr is deleted or None, treating None as deleted, ignoring refused writes, writing the module_globals line stripped and indented, writing the file name's data instead of its __str__, writing the data and going on when __str__ raises, display_source_line given str(filename) instead of the data. Measured on 3.15.2 (warnings._showwarnmsg deleted, _warnings.warn_explicit): a subclass __str__ returning 'OTHER' writes 'OTHER'; raising ValueError or returning 5 writes nothing and warn_explicit returns None; returning a str subclass writes it; a '<x>' subclass with another __str__ reads no file; a real file's subclass name with __str__ 'NOTAFILE' still has its line read and shown. Out of scope: a str subclass with __index__/__int__/__float__, which io.open in display_source_line opens as a file descriptor (and closes; seen on 3.15.2). Each path checked on 3.15.2 (fresh interpreter, warnings._showwarnmsg deleted, recorder sys.stderr, C stderr captured): all 19 earlier outputs as stated (the str(filename) paths as measured above), and every earlier wrong function's output differs. Difftest warn.cshow (WARN_FMT=1) with a category whose __name__ is an object whose str raises, more refused texts (str(text), '42', a file line), and file names passed as exact strs or str subclass instances whose __str__ is inherited, returns 'OTHER', '<string>' or a str subclass, raises, or returns 5 (fnsub): 3 seeds x 17000 cases (1008, 1044, 1030 cshow, of which 502, 519, 519 subclass), 100%. Scope: f.write(t) is a function of the text (a stateful file is out of scope)." },
  { id := "warn-show-warning-c-stops", pyFile := "Python/_warnings.c"
    pyFns := ["show_warning"]
    statement := "show_warning never raises (every error is cleared, :735) and stops at the first failed write: its writes are always a prefix of what it writes when every write returns, and for a file object exactly that run cut before the first text whose write raises; it prints 'lost sys.stderr' exactly when category.__name__ was read and sys.stderr is deleted (a None sys.stderr ends it silently); with a module_globals source line and writes returning, it writes str(filename) (a str subclass's __str__), ':lineno: ', str(category.__name__), ': ', str(text), newline, the source line as given, newline."
    source := "invariant: the error label :732-735 and the write sequence :688-730", status := .proven
    prop := ``ShowC.ShowWarningStops, thm := some ``ShowC.showWarningStops_proven
    notes := "Difftest warn.cshow (WARN_FMT=1): fresh 3.15.2 interpreters with warnings._showwarnmsg deleted, warn_explicit with module_globals source lines or a real file read by display_source_line, a recorder sys.stderr failing on chosen texts, None or deleted sys.stderr, a category whose __name__ raises or is 42, a text whose str() raises; 3 seeds x 17000 cases (1007, 986, 1031 cshow), 100%. Wrong models rejected on 3.15.2 (1500 cshow cases): the stripped line indented (146 mismatches), going on after a failed header write (125), no newline after the source line (145), no 'lost sys.stderr' (98), no indentation strip in display_source_line (8)." },
  { id := "warn-twins-narrow", pyFile := "Python/_warnings.c"
    pyFns := cFns
    statement := "For callbacks that do not raise, warnings._showwarnmsg (callable) and warnings.WarningMessage present and C's import of warnings succeeding, a filters list (in warnings.filters or a context) of 5-tuples with a str action error/ignore/always/all/default, compiled patterns and int lines that fit Py_ssize_t, such a str defaultaction, a dict onceregistry, an int line that fits C int, a module omitted or a str, a message that can be built and whose __class__ is not overridden, no module_globals, and a registry that is None or a dict whose version is an exact int within C long, C warn_explicit and _py_warnings.warn_explicit give the same result, leave the same registry and once registry (True == 1), and C shows the warning through _showwarnmsg as Python does."
    source := "twin: _py_warnings.py:556-625 against _warnings.c:797-922", status := .proven
    prop := ``WarnTwinsNarrow, thm := some ``warnTwinsNarrow_proven
    notes := "Difftest corelibs area warn: plain-str filters, 5-element lists, short items, non-str and unhashable actions, non-int filter lines, tuple filters, context filters, deleted defaultaction and onceregistry, a non-dict onceregistry, deleted or non-callable _showwarnmsg, deleted WarningMessage, module_globals (an int, a dict, a dict whose loader raises), mapping registries, non-int linenos, non-str modules, raising message constructors, True versions, Warning-instance messages, messages whose __class__ lies or raises, module __getattr__s that raise for deleted attributes, an __import__ hook that raises and sys.modules['warnings'] = None included; 200k cases over 4 seeds, 100%. Every hypothesis is on record as a refutation (the entries below)." },
  { id := "warn-twins-py", pyFile := "Lib/_py_warnings.py"
    pyFns := ["warn_explicit"]
    statement := "The same agreement, from the Python twin's side."
    source := "twin: _py_warnings.py:556-625 against _warnings.c:797-922", status := .proven
    prop := ``WarnTwinsNarrow, thm := some ``warnTwinsNarrow_proven },
  { id := "warn-twins-once", pyFile := "Python/_warnings.c"
    pyFns := cFns
    statement := "With the once action as well, the twins agree."
    source := "docs: once prints the first occurrence regardless of location; twin", status := .refuted
    prop := ``WarnTwinsOnce, thm := some ``warnTwinsOnce_refuted, bug := some "corelibs-warnings-once-per-module" },
  { id := "warn-twins-module", pyFile := "Lib/_py_warnings.py"
    pyFns := ["warn_explicit"]
    statement := "With the module action as well, the twins agree."
    source := "twin; docs: module prints the first occurrence for each module regardless of line number", status := .refuted
    prop := ``WarnTwinsModule, thm := some ``warnTwinsModule_refuted, bug := some "corelibs-warnings-py-twin" },
  { id := "warn-twins-valid-lines", pyFile := "Python/_warnings.c"
    pyFns := ["warn_explicit", "get_filter"]
    statement := "With filter lines as filterwarnings accepts them (any int >= 0), the twins agree."
    source := "twin; docs: lineno is an integer line number", status := .refuted
    prop := ``WarnTwinsValidLines, thm := some ``warnTwinsValidLines_refuted, bug := some "corelibs-warnings-filter-lineno-overflow" },
  { id := "warn-twins-any-version", pyFile := "Python/_warnings.c"
    pyFns := ["warn_explicit", "already_warned"]
    statement := "With any int as the registry's version, the twins agree."
    source := "twin", status := .refuted
    prop := ``WarnTwinsAnyVersion, thm := some ``warnTwinsAnyVersion_refuted, bug := some "corelibs-warnings-registry-version-systemerror" },
  { id := "warn-no-system-error", pyFile := "Python/_warnings.c"
    pyFns := ["warn_explicit", "already_warned"]
    statement := "C warn_explicit never leaks an internal error (SystemError), for every registry of ints."
    source := "invariant: no internal error leaking", status := .refuted
    prop := ``NoSystemError, thm := some ``noSystemError_refuted, bug := some "corelibs-warnings-registry-version-systemerror" },
  { id := "warn-twins-raising", pyFile := "Python/_warnings.c"
    pyFns := ["check_matched", "get_filter"]
    statement := "With callbacks that may raise, the twins agree."
    source := "twin", status := .refuted
    prop := ``WarnTwinsRaising, thm := some ``warnTwinsRaising_refuted, bug := some "corelibs-warnings-py-twin" },
  { id := "warn-twins-none-module", pyFile := "Python/_warnings.c"
    pyFns := ["warn_explicit"]
    statement := "With module=None passed explicitly, the twins agree."
    source := "twin", status := .refuted
    prop := ``WarnTwinsNoneModule, thm := some ``warnTwinsNoneModule_refuted, bug := some "corelibs-warnings-py-twin" },
  { id := "warn-twins-any-line", pyFile := "Python/_warnings.c"
    pyFns := ["warn_explicit"]
    statement := "With any int line, the twins agree."
    source := "twin", status := .refuted
    prop := ``WarnTwinsAnyLine, thm := some ``warnTwinsAnyLine_refuted, bug := some "corelibs-warnings-py-twin" },
  { id := "warn-twins-unknown-action", pyFile := "Python/_warnings.c"
    pyFns := ["warn_explicit"]
    statement := "With an unknown action, the twins leave the same registry."
    source := "twin", status := .refuted
    prop := ``WarnTwinsUnknownAction, thm := some ``warnTwinsUnknownAction_refuted, bug := some "corelibs-warnings-py-twin" },
  { id := "warn-twins-inexact-version", pyFile := "Python/_warnings.c"
    pyFns := ["already_warned"]
    statement := "With a registry version that is not an exact int (True, an int subclass), the twins agree."
    source := "twin", status := .refuted
    prop := ``WarnTwinsInexactVersion, thm := some ``warnTwinsInexactVersion_refuted, bug := some "corelibs-warnings-py-twin" },
  { id := "warn-twins-plain-filter", pyFile := "Python/_warnings.c"
    pyFns := ["check_matched", "get_filter"]
    statement := "With filters whose patterns are plain strs (as C's internal default filters are), the twins agree."
    source := "twin", status := .refuted
    prop := ``WarnTwinsPlainFilter, thm := some ``warnTwinsPlainFilter_refuted, bug := some "corelibs-warnings-py-twin" },
  { id := "warn-twins-item-shape", pyFile := "Python/_warnings.c"
    pyFns := ["get_filter"]
    statement := "With filters-list items that are 5-element lists or carry a non-str action, the twins agree."
    source := "twin", status := .refuted
    prop := ``WarnTwinsItemShape, thm := some ``warnTwinsItemShape_refuted, bug := some "corelibs-warnings-py-twin" },
  { id := "warn-twins-module-obj", pyFile := "Python/_warnings.c"
    pyFns := ["check_matched", "get_filter"]
    statement := "With a module argument that is not a str, the twins agree."
    source := "twin", status := .refuted
    prop := ``WarnTwinsModuleObj, thm := some ``warnTwinsModuleObj_refuted, bug := some "corelibs-warnings-py-twin" },
  { id := "warn-twins-reg-obj", pyFile := "Python/_warnings.c"
    pyFns := ["warn_explicit"]
    statement := "With a registry that is neither a dict nor None, the twins raise the same exception."
    source := "twin", status := .refuted
    prop := ``WarnTwinsRegObj, thm := some ``warnTwinsRegObj_refuted, bug := some "corelibs-warnings-py-twin" },
  { id := "warn-twins-msg-raises", pyFile := "Python/_warnings.c"
    pyFns := ["warn_explicit"]
    statement := "When the message cannot be built (category(message) or str(message) raising), the twins raise the same exception."
    source := "twin", status := .refuted
    prop := ``WarnTwinsMsgRaises, thm := some ``warnTwinsMsgRaises_refuted, bug := some "corelibs-warnings-py-twin" },
  { id := "warn-twins-dflt-type", pyFile := "Python/_warnings.c"
    pyFns := ["warn_explicit", "get_filter"]
    statement := "With a defaultaction that is not a str, the twins raise the same exception."
    source := "twin", status := .refuted
    prop := ``WarnTwinsDfltType, thm := some ``warnTwinsDfltType_refuted, bug := some "corelibs-warnings-py-twin" },
  { id := "warn-twins-line-obj", pyFile := "Python/_warnings.c"
    pyFns := ["get_filter"]
    statement := "With a filter line that is not an int, the twins agree."
    source := "twin", status := .refuted
    prop := ``WarnTwinsLineObj, thm := some ``warnTwinsLineObj_refuted, bug := some "corelibs-warnings-py-twin-warn" },
  { id := "warn-twins-module-state", pyFile := "Python/_warnings.c"
    pyFns := ["get_filter", "get_once_registry", "get_default_action", "get_warnings_attr", "call_show_warning", "warn_explicit"]
    statement := "For every state of warnings.filters (list or tuple, or a context's), defaultaction (or deleted), onceregistry (a dict, another object, or deleted), _showwarnmsg and WarningMessage, the twins agree."
    source := "twin", status := .refuted
    prop := ``WarnTwinsModuleState, thm := some ``warnTwinsModuleState_refuted_tuple, bug := some "corelibs-warnings-py-twin-warn"
    notes := "Also refuted by warnTwinsModuleState_refuted_ctxTuple, _show (C falls back to show_warning when _showwarnmsg is deleted), _once (TypeError against AttributeError), _dflt (C uses the cached default), and _dfltGetattr, _onceGetattr, _showGetattr, _wmGetattr (a module __getattr__ raising an AttributeError subclass for a deleted attribute: C's PyObject_GetOptionalAttr clears it, Python's _wm.x raises it), and _noncallable (_showwarnmsg = 5: C's PyCallable_Check TypeError, :757-761, against Python's \"'int' object is not callable\")." },
  { id := "warn-lookup-raises", pyFile := "Python/_warnings.c"
    pyFns := ["get_default_action", "get_once_registry", "call_show_warning", "get_warnings_attr", "warn_explicit"]
    statement := "A module __getattr__ that raises an exception whose class is not under AttributeError, for a deleted defaultaction (reached with no filter), onceregistry (once action, no registry), _showwarnmsg or WarningMessage (always action): C warn_explicit and _py_warnings.warn_explicit both raise it, for every call with an int line in C int, a module omitted or a str, and a message that can be built."
    source := "the 'NULL && PyErr_Occurred()' returns of :410-412, :438-441, :749-752, :763-768; twin", status := .proven
    prop := ``LookupRaisesTwins, thm := some ``lookupRaisesTwins_proven
    notes := "Measured on 3.15.2 with KeyError for each attribute (both twins raise it); difftest warn.c / warn.py getattr cases." },
  { id := "warn-lookup-raises-py", pyFile := "Lib/_py_warnings.py"
    pyFns := ["warn_explicit"]
    statement := "The same, from the Python side: _wm.defaultaction, _wm.onceregistry, _wm._showwarnmsg and _wm.WarningMessage propagate what the module __getattr__ raises."
    source := "twin", status := .proven
    prop := ``LookupRaisesTwins, thm := some ``lookupRaisesTwins_proven },
  { id := "warn-twins-class-read", pyFile := "Lib/_py_warnings.py"
    pyFns := ["warn_explicit"]
    statement := "With any message __class__ (as isinstance and message.__class__ read it), C warn_explicit and _py_warnings.warn_explicit agree, under the other hypotheses of warn-twins-narrow."
    source := "twin", status := .refuted
    prop := ``WarnTwinsClassRead, thm := some ``warnTwinsClassRead_refuted, bug := some "corelibs-warnings-class-read"
    notes := "A str subclass whose __class__ claims W1, with the error action: C raises the UserWarning, Python's raise message raises TypeError. Also warnTwinsClassRead_refuted_raise (__class__ raises ValueError: C shows, Python raises) and _inst (a Warning instance whose __class__ lies: different registry keys)." },
  { id := "warn-twins-class-read-c", pyFile := "Python/_warnings.c"
    pyFns := ["warn_explicit"]
    statement := "The same, from the C side (PyObject_TypeCheck and Py_TYPE, :822-833)."
    source := "twin", status := .refuted
    prop := ``WarnTwinsClassRead, thm := some ``warnTwinsClassRead_refuted, bug := some "corelibs-warnings-class-read" },
  { id := "warn-twins-import", pyFile := "Python/_warnings.c"
    pyFns := ["call_show_warning", "get_warnings_attr"]
    statement := "For every outcome of C's import of warnings in call_show_warning, C warn_explicit and _py_warnings.warn_explicit agree (and C shows through _showwarnmsg), under the other hypotheses of warn-twins-narrow."
    source := "twin", status := .refuted
    prop := ``WarnTwinsImport, thm := some ``warnTwinsImport_refuted, bug := some "corelibs-warnings-show-import"
    notes := "A builtins.__import__ that raises RuntimeError for warnings: C raises it, Python shows the warning. Also warnTwinsImport_refuted_none (bug corelibs-warnings-show-sysmodules-none): sys.modules['warnings'] = None makes C print through show_warning, past a record log." },
  { id := "warn-twins-module-state-py", pyFile := "Lib/_py_warnings.py"
    pyFns := ["warn_explicit"]
    statement := "The same, from the Python side."
    source := "twin", status := .refuted
    prop := ``WarnTwinsModuleState, thm := some ``warnTwinsModuleState_refuted_show, bug := some "corelibs-warnings-py-twin-warn" },
  { id := "warn-twins-globals", pyFile := "Python/_warnings.c"
    pyFns := ["warnings_warn_explicit_impl"]
    statement := "With module_globals given, the twins agree (here for an ignored warning)."
    source := "twin", status := .refuted
    prop := ``WarnTwinsGlobals, thm := some ``warnTwinsGlobals_refuted, bug := some "corelibs-warnings-py-twin-warn"
    notes := "module_globals=5 and a dict whose loader's get_source raises (warnTwinsGlobals_refuted_loader): C raises before the filters, Python returns None." },
  { id := "warn-py-unknown-action", pyFile := "Lib/_py_warnings.py"
    pyFns := ["warn_explicit"]
    statement := "_py_warnings raises RuntimeError for an unknown action whenever C does, for every filters list."
    source := "twin; the RuntimeError the code means to raise", status := .refuted
    prop := ``PyUnknownActionRaises, thm := some ``pyUnknownActionRaises_refuted, bug := some "corelibs-warnings-py-twin" },
  -- filters-list API (Warn/Filters.lean, FiltersProps.lean)
  { id := "warn-filterwarnings-spec", pyFile := "Lib/_py_warnings.py"
    pyFns := ["filterwarnings", "_add_filter"]
    statement := "On a filters list whose elements' == against the new item does not raise, filterwarnings succeeds exactly for the documented arguments (one of the seven actions, str message and module that compile, a Warning subclass, an int lineno >= 0), and then the new item is first and the first element equal to it is removed (append: last, unless an equal element is present), and the version moves on by one."
    source := "docstring :256-265 and the comment at :324-325", status := .proven
    prop := ``FilterwarningsSpec, thm := some ``filterwarningsSpec_proven
    notes := "Difftest warn.filt_c / warn.filt_py: scripts of filterwarnings, simplefilter, resetwarnings, _filters_mutated and the C lock on lists (with elements whose __eq__ raises), tuples and a deleted warnings.filters." },
  { id := "warn-simplefilter-warncat", pyFile := "Lib/_py_warnings.py"
    pyFns := ["simplefilter", "filterwarnings"]
    statement := "For a category that is a Warning subclass, simplefilter(a, c, l, ap) does exactly what filterwarnings(a, '', c, '', l, ap) does, for every action, lineno and filters state."
    source := "docstring :295-302: the parameters mean what they mean for filterwarnings", status := .proven
    prop := ``SimpleIsFilterWarnCat, thm := some ``simpleIsFilterWarnCat_proven },
  { id := "warn-simplefilter-any-cat", pyFile := "Lib/_py_warnings.py"
    pyFns := ["simplefilter"]
    statement := "For every category, simplefilter does what filterwarnings with an empty message and module does."
    source := "docstring :295-302", status := .refuted
    prop := ``SimpleIsFilter, thm := some ``simpleIsFilter_refuted, bug := some "corelibs-warnings-simplefilter-category"
    notes := "Duplicate of python/cpython#125893." },
  { id := "warn-version-bumps", pyFile := "Lib/_py_warnings.py"
    pyFns := ["filterwarnings", "simplefilter", "resetwarnings", "_filters_mutated", "_add_filter"]
    statement := "Every successful filterwarnings, simplefilter, resetwarnings (list, tuple or deleted filters) and _filters_mutated (at any lock depth) moves the filters version on by exactly one, and C _filters_mutated_lock_held does whenever it succeeds."
    source := "invariant: registries are invalidated by the version (_warnings.c:616-632, _py_warnings.py:570-572)", status := .proven
    prop := ``VersionBumps, thm := some ``versionBumps_proven },
  { id := "warn-version-bumps-c", pyFile := "Python/_warnings.c"
    pyFns := ["warnings_filters_mutated_lock_held_impl"]
    statement := "The same, from the C side: _filters_mutated_lock_held moves the version on by one whenever it succeeds."
    source := "invariant", status := .proven
    prop := ``VersionBumps, thm := some ``versionBumps_proven },
  { id := "warn-lock-spec", pyFile := "Python/_warnings.c"
    pyFns := ["warnings_acquire_lock_impl", "warnings_release_lock_impl", "warnings_filters_mutated_lock_held_impl",
              "warnings_lock", "warnings_unlock", "warnings_lock_held"]
    statement := "For every thread and lock state: _acquire_lock succeeds exactly when no other thread holds the lock, releasing right after gives the state back, _release_lock raises RuntimeError exactly when the calling thread does not hold the lock (another thread holding it is not enough), and _filters_mutated_lock_held raises RuntimeError exactly when no thread holds it."
    source := "invariant; the 'cannot release un-acquired lock' and 'warnings lock is not held' errors", status := .proven
    prop := ``LockSpec, thm := some ``lockSpec_proven
    notes := "Difftest warn.filt_c runs the lock from the main thread and a helper thread." },
  { id := "warn-mutated-lock-twins", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_filters_mutated_lock_held"]
    statement := "Under C's precondition (the lock is held, _warnings.c:1368), the C and Python _filters_mutated_lock_held agree: both move the version on by one."
    source := "twin", status := .proven
    prop := ``MutatedLockHeldTwins, thm := some ``mutatedLockHeldTwins_proven
    notes := "Without the lock C raises and Python does not; that breaks C's stated precondition, so it is not recorded as a defect." },
  { id := "warn-reset-spec", pyFile := "Lib/_py_warnings.py"
    pyFns := ["resetwarnings"]
    statement := "For every class relation: resetwarnings leaves an empty list (and moves the version on); a tuple refuses item deletion with TypeError; with warnings.filters deleted nothing changes but the version (for the plain AttributeError, in every relation CPython can have), and the same for a module __getattr__ raising an exception under AttributeError, while any other exception from it propagates."
    source := "docstring :338: 'Clear the list of warning filters'", status := .proven
    prop := ``ResetSpec, thm := some ``resetSpec_proven },
  { id := "warn-filters-lookup-raises", pyFile := "Python/_warnings.c"
    pyFns := ["get_warnings_filters", "get_warnings_context_filters"]
    statement := "For a deleted warnings.filters whose module __getattr__ raises an exception not under AttributeError: C get_warnings_filters returns that error (:347-349), as does get_warnings_context_filters with _global_context set (its PyObject_GetAttr of _filters, :327-331, runs the property), and Python's _GlobalContext._filters lets it out, so _get_filters(), simplefilter, resetwarnings and catch_warnings.__enter__ (both modes) raise it, while no _Context is current."
    source := "the 'NULL && PyErr_Occurred()' return of :347-349; the except AttributeError of :75-80", status := .proven
    prop := ``FiltersLookupRaises, thm := some ``filtersLookupRaises_proven
    notes := "Measured on 3.15.2 with KeyError (C and Python warn_explicit, simplefilter, resetwarnings, _get_filters, catch_warnings().__enter__ all raise it; also under -X context_aware_warnings=1 after a catch_warnings round trip leaves _global_context set; with an AttributeError subclass C uses its cached list, Python []). Difftest warn.filt_* and warn.ctx: deleted filters with a module __getattr__ raising KeyError or an AttributeError subclass." },
  { id := "warn-filters-lookup-raises-py", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_GlobalContext._filters", "_get_filters", "_add_filter", "resetwarnings", "catch_warnings.__enter__"]
    statement := "The same, from the Python side: _GlobalContext._filters routes the lookup error through except AttributeError (the class relation), and _add_filter, resetwarnings and __enter__ propagate what escapes."
    source := "the except AttributeError of :75-80", status := .proven
    prop := ``FiltersLookupRaises, thm := some ``filtersLookupRaises_proven },
  { id := "warn-add-filter-valueerror", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_add_filter"]
    statement := "For every class relation (PyType_IsSubtype over the MRO): an exception raised by an element's __eq__ during filters.remove whose class has ValueError in its MRO (every builtin ValueError subclass, io.UnsupportedOperation, a user class whose MRO contains ValueError) is taken for 'not in the list': the new item is inserted in front and every element, the raising one included, stays; any other exception propagates."
    source := "the except ValueError of :326-329", status := .proven
    prop := ``AddFilterValueError, thm := some ``addFilterValueError_proven
    notes := "Difftest warn.filt_*: elements whose __eq__ raises ValueError, UnicodeError or KeyError." },
  { id := "warn-get-warnings-attr", pyFile := "Python/_warnings.c"
    pyFns := ["get_warnings_attr"]
    statement := "For every class relation, get_warnings_attr: with try_import, an exception from import warnings whose class has ImportError in its MRO (ModuleNotFoundError, ImportCycleError, a user class whose MRO contains ImportError) is cleared and gives NULL, any other import error propagates; without it, warnings missing from sys.modules gives NULL; a present attribute is returned, a missing one is NULL (no error), and a module __getattr__ that raises an exception whose class has AttributeError in its MRO gives NULL too, while any other exception from it propagates."
    source := "the comments of :219-222 and :232-233 ('Fallback to the C implementation')", status := .proven
    prop := ``GetWarningsAttrSpec, thm := some ``getWarningsAttrSpec_proven
    notes := "Measured on 3.15.2: sys.modules['warnings'] = None, or a finder raising ImportCycleError or a user ImportError subclass for warnings, makes warn_explicit print through show_warning (a ValueError propagates); a warnings module whose __getattr__ raises ValueError makes warn_explicit raise it. call_show_warning and get_default_action are written over getWarningsAttr (Model.lean)." },
  { id := "warn-defaults-twin-narrow", pyFile := "Python/_warnings.c"
    pyFns := ["init_filters", "create_filter"]
    statement := "For every module name that is __main__ or does not start with __main__, C's initial filters and the list _setup_defaults builds pick the same filter action for every warning."
    source := "twin: _setup_defaults (:920-928) against init_filters (:101-132)", status := .proven
    prop := ``DefaultsTwinNarrow, thm := some ``defaultsTwinNarrow_proven
    notes := "Difftest warn.defaults compares both lists with fresh interpreters (with and without _warnings)." },
  { id := "warn-defaults-twin-py", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_setup_defaults"]
    statement := "The same agreement, from the Python side."
    source := "twin", status := .proven
    prop := ``DefaultsTwinNarrow, thm := some ``defaultsTwinNarrow_proven },
  { id := "warn-defaults-twin", pyFile := "Python/_warnings.c"
    pyFns := ["init_filters", "create_filter"]
    statement := "For every module name, the two default lists pick the same action."
    source := "twin", status := .refuted
    prop := ``DefaultsTwin, thm := some ``defaultsTwin_refuted, bug := some "corelibs-warnings-py-twin-warn" },
  -- -W options (Warn/Option.lean, OptionProps.lean)
  { id := "warn-getaction", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_getaction"]
    statement := "Every action name stands for itself, the empty field for 'default', every answer is an action name the field is a prefix of, and anything else raises _OptionError."
    source := "docs: the -W action may be abbreviated", status := .proven
    prop := ``GetactionSpec, thm := some ``getactionSpec_proven },
  { id := "warn-getaction-abbrev", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_getaction"]
    statement := "A non-empty prefix of an action name stands for that name unless it also abbreviates a name earlier in default, always, all, ignore, module, once, error."
    source := "docs: the -W action may be abbreviated", status := .proven
    prop := ``GetactionAbbrev, thm := some ``getactionAbbrev_proven },
  { id := "warn-options-narrow", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_processoptions", "_setoption", "_getcategory", "_getaction"]
    statement := "When imports raise only ImportError, getattr only AttributeError, every attribute named is a class and re.compile raises only PatternError (the same with or without re.I), no list of -W options makes _processoptions raise, on a filters list whose elements' == does not raise."
    source := "invariant: _processoptions reports invalid options as 'Invalid -W option ignored'", status := .proven
    prop := ``ProcessOptionsNoEscapeNarrow, thm := some ``processOptionsNoEscapeNarrow_proven
    notes := "Difftest warn.opt: option lists over abbreviated and invalid actions, raw and escaped regexes, dotted category names, int() forms of the line field, on the real builtins and re." },
  { id := "warn-options-no-escape", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_processoptions", "_setoption", "_getcategory"]
    statement := "No -W option makes _processoptions raise (so `import warnings` cannot fail at startup)."
    source := "invariant; bpo-39056", status := .refuted
    prop := ``ProcessOptionsNoEscape, thm := some ``processOptionsNoEscape_refuted, bug := some "corelibs-warnings-option-escape"
    notes := "Also refuted by processOptionsNoEscape_refuted_module (empty module name) and processOptionsNoEscape_refuted_regex (repetition overflow)." },
  -- warnings.warn (Warn/WarnCall.lean, WarnCallProps.lean)
  { id := "warn-call-twins-narrow", pyFile := "Python/_warnings.c"
    pyFns := ["warnings_warn_impl", "get_category", "do_warn", "setup_context", "next_external_frame",
              "is_internal_frame", "is_filename_to_skip", "is_internal_filename"]
    statement := "For a str or Warning message whose __class__ is not overridden, a Warning subclass or None category, a stacklevel from 1 to the C int maximum, skip_file_prefixes a tuple of strs, frames with C int lines and globals whose __name__ is a str or missing and whose registry is missing, None or a dict with an exact version in C long, and the hypotheses of warn-twins-narrow: C and Python warnings.warn give the same result and use and leave the same registry and once registry. The twins' registry lookups are separate mirrors (cRegOf, pyRegOf)."
    source := "twin: _py_warnings.py:465-520 against _warnings.c:1015-1211", status := .proven
    prop := ``WarnCallTwinsNarrow, thm := some ``warnCallTwinsNarrow_proven
    notes := "Difftest warn.call_c / warn.call_py: generated stacks of frames (exec'd functions with chosen filenames and globals) run in a fresh thread, so they are the whole stack." },
  { id := "warn-call-twins-narrow-py", pyFile := "Lib/_py_warnings.py"
    pyFns := ["warn", "_next_external_frame", "_is_internal_frame", "_is_filename_to_skip", "_is_internal_filename"]
    statement := "The same agreement, from the Python side."
    source := "twin", status := .proven
    prop := ``WarnCallTwinsNarrow, thm := some ``warnCallTwinsNarrow_proven },
  { id := "warn-internal-filename", pyFile := "Python/_warnings.c"
    pyFns := ["is_internal_filename"]
    statement := "is_internal_filename (and _is_internal_filename, the same internalFn) holds exactly when the filename contains both 'importlib' and '_bootstrap'."
    source := "docstring of _is_internal_frame :450", status := .proven
    prop := ``InternalFnSpec, thm := some ``internalFnSpec_proven },
  { id := "warn-internal-filename-py", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_is_internal_filename"]
    statement := "The same, from the Python side."
    source := "docstring of _is_internal_frame :450", status := .proven
    prop := ``InternalFnSpec, thm := some ``internalFnSpec_proven },
  { id := "warn-next-external", pyFile := "Python/_warnings.c"
    pyFns := ["next_external_frame"]
    statement := "next_external_frame (and _next_external_frame, the same nextExt) with a skip test that does not raise returns the first frame after the current one that is neither internal nor skipped, or none."
    source := "docstring of _next_external_frame :455", status := .proven
    prop := ``NextExtSpec, thm := some ``nextExtSpec_proven },
  { id := "warn-next-external-py", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_next_external_frame"]
    statement := "The same, from the Python side."
    source := "docstring of _next_external_frame :455", status := .proven
    prop := ``NextExtSpec, thm := some ``nextExtSpec_proven },
  { id := "warn-category-errors", pyFile := "Python/_warnings.c"
    pyFns := ["get_category", "warnings_warn_impl"]
    statement := "With a str message whose __class__ does not make it a Warning for Python (not overridden, a class that is not a Warning subclass, or a read raising an exception under AttributeError) and a category that is not a Warning subclass (an instance or another class), both twins raise TypeError, for every class relation, stacklevel within Py_ssize_t and tuple of prefixes."
    source := "docs: category must be a subclass of Warning", status := .proven
    prop := ``WarnCatErr, thm := some ``warnCatErr_proven },
  { id := "warn-category-errors-py", pyFile := "Lib/_py_warnings.py"
    pyFns := ["warn"]
    statement := "The same, from the Python side."
    source := "docs", status := .proven
    prop := ``WarnCatErr, thm := some ``warnCatErr_proven },
  { id := "warn-category-errors-any-cls", pyFile := "Lib/_py_warnings.py"
    pyFns := ["warn"]
    statement := "For every str message, Python warn raises TypeError for a category that is not a Warning subclass."
    source := "docs: category must be a subclass of Warning; twin", status := .refuted
    prop := ``WarnCatErrAnyCls, thm := some ``warnCatErrAnyCls_refuted, bug := some "corelibs-warnings-class-read"
    notes := "A str subclass whose __class__ claims UserWarning, with category=5: Python takes UserWarning (:469-470); C raises TypeError." },
  { id := "warn-call-twins-cls", pyFile := "Lib/_py_warnings.py"
    pyFns := ["warn"]
    statement := "With any message __class__, C and Python warnings.warn agree, under the other hypotheses of warn-call-twins-narrow."
    source := "twin", status := .refuted
    prop := ``WarnCallTwinsCls, thm := some ``warnCallTwinsCls_refuted, bug := some "corelibs-warnings-class-read"
    notes := "Also warnCallTwinsCls_refuted_raise (__class__ raises ValueError) and _inst (a UserWarning instance whose __class__ gives DeprecationWarning: different registry keys)." },
  { id := "warn-call-twins-cls-c", pyFile := "Python/_warnings.c"
    pyFns := ["get_category"]
    statement := "The same, from the C side (get_category's PyObject_TypeCheck, :1121-1123)."
    source := "twin", status := .refuted
    prop := ``WarnCallTwinsCls, thm := some ``warnCallTwinsCls_refuted, bug := some "corelibs-warnings-class-read" },
  { id := "warn-category-message", pyFile := "Python/_warnings.c"
    pyFns := ["get_category"]
    statement := "The two category TypeErrors have the same message."
    source := "twin", status := .refuted
    prop := ``WarnCatMsg, thm := some ``warnCatMsg_refuted, bug := some "corelibs-warnings-py-twin-warn" },
  { id := "warn-call-twins", pyFile := "Python/_warnings.c"
    pyFns := ["warnings_warn_impl", "setup_context"]
    statement := "For every stacklevel and skip_file_prefixes, the twins give the same result and use the same registry."
    source := "twin", status := .refuted
    prop := ``WarnCallTwins, thm := some ``warnCallTwins_refuted, bug := some "corelibs-warnings-py-twin-warn"
    notes := "stacklevel=0; also warnCallTwins_refuted_prefix (a tuple prefix), _huge (stacklevel 2**64), _order (warn('x', 5, skip_file_prefixes=[]): C's skip_file_prefixes TypeError first), _nameNone (C drops the warning, Python shows it) and _nameObj (C uses '<string>', Python passes the object)." },
  { id := "warn-call-twins-py", pyFile := "Lib/_py_warnings.py"
    pyFns := ["warn"]
    statement := "The same, from the Python side."
    source := "twin", status := .refuted
    prop := ``WarnCallTwins, thm := some ``warnCallTwins_refuted, bug := some "corelibs-warnings-py-twin-warn" },
  -- catch_warnings and the contexts (Warn/Context.lean, ContextProps.lean)
  { id := "warn-filter-list-twins", pyFile := "Python/_warnings.c"
    pyFns := ["get_warnings_context", "get_warnings_context_filters", "get_warnings_filters"]
    statement := "While warnings.filters exists and no filters container is a tuple, the list C's get_filter searches (the context's _filters, else warnings.filters) is the one Python's _get_filters() returns, in context mode or while no context is set."
    source := "twin", status := .proven
    prop := ``FilterListTwins, thm := some ``filterListTwins_proven },
  { id := "warn-filter-list-twins-py", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_get_filters", "_get_context", "_GlobalContext._filters"]
    statement := "The same, from the Python side."
    source := "twin", status := .proven
    prop := ``FilterListTwins, thm := some ``filterListTwins_proven },
  { id := "warn-filter-list-twins-any", pyFile := "Python/_warnings.c"
    pyFns := ["get_warnings_filters"]
    statement := "Also when warnings.filters was deleted, C and Python search the same list."
    source := "twin", status := .refuted
    prop := ``FilterListTwinsAny, thm := some ``filterListTwinsAny_refuted, bug := some "corelibs-warnings-py-twin-warn" },
  { id := "warn-filter-list-cached", pyFile := "Python/_warnings.c"
    pyFns := ["get_warnings_filters"]
    statement := "With warnings.filters deleted and its lookup cleared (no module __getattr__, or one raising an exception under AttributeError) and no context set, C searches the object it cached when it last read warnings.filters, and its list check runs on that object: a cached list gives its contents, a cached tuple ValueError '_warnings.filters must be a list'."
    source := "Py_SETREF of :352 and the check of :355-360", status := .proven
    prop := ``CFilterListCached, thm := some ``cFilterListCached_proven
    notes := "Measured on 3.15.2: warnings.filters = (...) (C caches the tuple and raises), then del warnings.filters: C warn_explicit raises the same ValueError." },
  { id := "warn-filter-list-twins-cached", pyFile := "Python/_warnings.c"
    pyFns := ["get_warnings_filters"]
    statement := "When the current warnings.filters (if any) is a list, C and Python search the same list, also when only the object C cached is a tuple."
    source := "twin", status := .refuted
    prop := ``FilterListTwinsCached, thm := some ``filterListTwinsCached_refuted, bug := some "corelibs-warnings-py-twin-warn"
    notes := "warnings.filters = (...) then del warnings.filters: C raises ValueError from the cached tuple, Python's _GlobalContext._filters gives []." },
  { id := "warn-filter-list-twins-tuple", pyFile := "Python/_warnings.c"
    pyFns := ["get_warnings_filters", "get_warnings_context_filters"]
    statement := "Also with a tuple as warnings.filters, C and Python search the same list."
    source := "twin", status := .refuted
    prop := ``FilterListTwinsTuple, thm := some ``filterListTwinsTuple_refuted, bug := some "corelibs-warnings-py-twin-warn"
    notes := "Also filterListTwinsTuple_refuted_ctx: with _global_context set (get_warnings_context_filters, :332-337)." },
  { id := "warn-ctx-filter-list-set", pyFile := "Python/_warnings.c"
    pyFns := ["get_warnings_context_filters", "get_warnings_filters"]
    statement := "With the context variable set to _global_context and warnings.filters deleted (its lookup error caught), C searches [] as Python's _get_filters() does, not the list get_warnings_filters cached; a tuple as warnings.filters under _global_context, or as a current _Context's _filters, raises ValueError('_filters of warnings._warnings_context must be a list'), where the unset path raises ValueError('_warnings.filters must be a list')."
    source := "get_warnings_context_filters :318-339 against get_warnings_filters :343-362", status := .proven
    prop := ``CtxFilterListSet, thm := some ``ctxFilterListSet_proven
    notes := "Measured on 3.15.2 under -X context_aware_warnings=1: with a cached ('error', None, Warning, None, 0) and del warnings.filters, warn_explicit raises while the variable is unset and shows the warning once a catch_warnings round trip leaves _global_context set; a tuple then gives the context message. ctxFilterList_set_vs_unset computes the two paths on one state." },
  { id := "warn-show-dispatch", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_showwarnmsg", "_showwarnmsg_impl", "_formatwarnmsg"]
    statement := "_showwarnmsg calls a replaced showwarning instead of the implementation, and an exception it raises propagates (TypeError when it is not callable); for a deleted showwarning, an exception from the module __getattr__ whose class is not under AttributeError propagates, and one under it (the plain AttributeError among them) goes on like the original showwarning to _showwarnmsg_impl, which outside record mode writes what _formatwarnmsg returned: _formatwarnmsg_impl's text for the original or a caught deleted formatwarning, exactly the text a replaced formatwarning returned (None for a hook returning nothing); it propagates an exception from a replaced formatwarning, TypeError for a non-callable one, the original _showwarnmsg_impl or a log's append, RecursionError for the original showwarning, and a deleted formatwarning's lookup error unless under AttributeError; the write loses the warning when sys.stderr is None or the write raises an exception whose class has OSError in its MRO (BrokenPipeError, io.UnsupportedOperation, a user class whose MRO contains OSError), writes it when the write succeeds, and propagates any other exception from the write (a class whose custom mro() leaves OSError out included). Quantified over every class relation."
    source := "docs: showwarning may be replaced; _showwarnmsg_impl's comments :141-150", status := .proven
    prop := ``ShowDispatch, thm := some ``showDispatch_proven },
  { id := "warn-nested-record", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_Context.copy", "_new_context", "catch_warnings.__enter__", "_showwarnmsg_impl"]
    statement := "A catch_warnings() entered inside a catch_warnings(record=True) still records every warning shown through _showwarnmsg into the outer list, in both modes (with contexts, _Context.copy passes the log on; without, the inner __enter__ leaves _showwarnmsg_impl alone)."
    source := "_Context.copy :59-60; docs: record=True", status := .proven
    prop := ``NestedRecord, thm := some ``nestedRecord_proven
    notes := "Measured on 3.15.2 in both context modes; difftest warn.ctx enters objects in any order." },
  { id := "warn-exit-not-entered", pyFile := "Lib/_py_warnings.py"
    pyFns := ["catch_warnings.__exit__"]
    statement := "__exit__ of a catch_warnings that was never entered raises RuntimeError('Cannot exit <repr> without entering first') (a KeyError from the repr propagates instead) and changes nothing."
    source := ":728-729", status := .proven
    prop := ``ExitNotEntered, thm := some ``exitNotEntered_proven },
  { id := "warn-repr-spec", pyFile := "Lib/_py_warnings.py"
    pyFns := ["catch_warnings.__repr__"]
    statement := "catch_warnings.__repr__ raises KeyError when sys.modules['warnings'] is missing; otherwise it is the class name with record=True when recording and module=<repr> exactly when self._module is not sys.modules['warnings'] at the time of the call."
    source := ":689-696", status := .proven
    prop := ``ReprSpec, thm := some ``reprSpec_proven
    notes := "Measured on 3.15.2 (module=, a swapped and a missing sys.modules['warnings']); difftest warn.ctx repr cases." },
  { id := "warn-catch-restores", pyFile := "Lib/_py_warnings.py"
    pyFns := ["catch_warnings.__init__", "catch_warnings.__enter__", "catch_warnings.__exit__", "_Context.__init__",
              "_Context.copy", "_new_context", "_set_context", "_get_context", "_get_filters", "_GlobalContext._filters"]
    statement := "In both context modes, in a state where (with contexts and no current _Context) a deleted warnings.filters reads as [] (its lookup error is caught; always so with no module __getattr__), a catch_warnings(...) whose action simplefilter accepts enters; with no action the block sees a copy of the filters (a new list, same contents), with one it sees the old filters with simplefilter's item added (in front, the first equal one removed; with append at the end unless present); a second __enter__ raises RuntimeError and changes nothing; and whatever the block does to the filters it sees, __exit__ makes _get_filters() what it was and restores showwarning (and without contexts warnings.filters and _showwarnmsg_impl), the version moving on by one."
    source := "docs: copies and, upon exit, restores the warnings filter and showwarning()", status := .proven
    prop := ``CatchRestores, thm := some ``catchRestores_proven
    notes := "Difftest warn.ctx agrees on 200k cases over 4 seeds. Without the condition on a deleted warnings.filters the statement is false (catchRestoresAnyRead_refuted: a module __getattr__ raising KeyError makes __enter__ raise, as measured on 3.15.2); that is the documented behaviour, recorded in warn-filters-lookup-raises." },
  { id := "warn-catch-enter-atomic", pyFile := "Lib/_py_warnings.py"
    pyFns := ["catch_warnings.__enter__"]
    statement := "An __enter__ that raises leaves _showwarnmsg_impl, warnings.filters and the context as they were."
    source := "invariant: a with statement does not call __exit__ when __enter__ raises", status := .refuted
    prop := ``EnterAtomic, thm := some ``enterAtomic_refuted, bug := some "corelibs-warnings-catch-enter-leak" },
  { id := "warn-record-captures", pyFile := "Lib/_py_warnings.py"
    pyFns := ["_showwarnmsg", "_showwarnmsg_impl", "_Context._record_warning", "catch_warnings.__enter__",
              "_new_context", "_set_context"]
    statement := "Inside catch_warnings(record=True), every warning shown through _showwarnmsg is appended to the returned list and written nowhere (with contexts, when _showwarnmsg_impl is the module's own)."
    source := "docs: record=True appends the warnings to a list", status := .proven
    prop := ``RecordCaptures, thm := some ``recordCaptures_proven
    notes := "Difftest warn.ctx: scripts of catch_warnings objects entered and exited (twice, out of order, with bad actions), shows through _showwarnmsg with replaced hooks and failing writers, in both context modes." }
]

end PyLean.CoreLibs.Warn
