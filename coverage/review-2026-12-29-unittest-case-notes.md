# Notes: 74 rows of Lib/unittest/case.py (below :774, FunctionTestCase, _SubTest) and 8 of Modules/_elementtree.c
82 rows: 70 FAITHFUL, 12 HOLLOW. Runs on 3.15.2 through ssh for each "model differs", but not for the NULL fields of module_exec (read in the source).

## Limits or words to add
- utFrame (all unittest entries): "An outcome 'NOT THE SHAPE' (badShape) says nothing about Python." Without it _addError with an exc_info that is no tuple (int: TypeError, () : IndexError) reads as a claim.
- unittest-reports: "exc_info is None or the tuple of three."
- unittest-raises-context: "What failureException gives is an exception" (stands in unittest-calls only; failureException = int is TypeError "exceptions must derive from BaseException").
- unittest-cleanups: "The runs start with no exceptions, with no outcome looked up (none), and with no list made (false)." LoopLaw holds for each start and the proposition does not say which one is the function; the same for debug (false) in unittest-run. Only Diff.lean has the start values.
- unittest-cleanups: "The global _module_cleanups is there", if NameError is not modelled.
- unittest-names: "== of two objects is one call, also when Python asks the other side" (stands in unittest-function-case only).
- unittest-function-case: "other._x in the state are the attributes of `other`; for other = self they are those of self."
- unittest-subtest: "The maps are dicts, whose iteration raises nothing."
- unittest-making: "The new lists and the new dict are values here", if the new object is not modelled.
- etc-module: get_elementtree_state_by_cls has no conjunct for a module without a state, but the English says NULL for it. Add the conjunct.
- etc-module: "PyType_GetModuleState and PyType_GetModuleByDef also set a TypeError when there is no module." The law gives NULL only.
- etc-module: the names Element, TreeBuilder, XMLParser are typeName of an opaque type; no conjunct joins Spec and typeName.
- etc-module: "The factories, m_traverse, m_clear and m_free of the definition are not looked at; the two functions are known by name."

## HOLLOW rows by defect
- StopIteration out of a generator expression becomes RuntimeError: _is_subtype, handle, _subDescription. The frame has NoStop for contextmanager already.
- Text of the AttributeError: addClassCleanup, doClassCleanups ("type object 'C' has no attribute"), FunctionTestCase.__eq__ (class of other), addModuleCleanup, doModuleCleanups (NameError).
- A new object is only a value: __init_subclass__, _AssertWarnsContext.__enter__, and also __init__.
- Name that is a str subclass: __init__.
- Argument of an outside call kept in a docstring only, and fields that C sets to NULL: module_exec.

## The difftest
- textlibs_unittest.py puts _class_cleanups of TestCase into the model's state when the class has none (op_c_addClassCleanup, op_c_doClassCleanups): this hides the difference above.
- StopIteration is raised by blocks and by some methods only, never by isinstance, issubclass or repr.
- expectedFailure is run on objects only; None, int, str, bool checked by hand here: the texts are right.

## Not checked line by line
- Proofs; RaisesWrong.lean from warnsExit_wrong2 on; the bodies of the refutations in CaseWrong2.lean; Diff.lean (start values only); textlibs_etree_c_mod.py (searched only).
- expat's own copy of a piece before the handlers run (XML_CONTEXT_BYTES) is taken from knowledge, not read.

## Patterns
- Each At relation has a theorem ..._iff that it leaves one outcome, so a wrong function passes only through what the frame cannot see: identity, arguments in docstrings, texts of missing attributes.
- PyInit__elementtree uses ModuleExecLaw in its law; its own body is not touched by the defect of module_exec.
