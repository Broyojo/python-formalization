# Review DA: Objects/typevarobject.c, 104 rows: 104 FAITHFUL, 0 HOLLOW

## Must be mended (no row is judged by it, see the reason)
- lean/PyLean/CoreLibs/Tal.lean, `frame`, shared by the four entries typealias-*: "`|` with an alias is the union of the two" is FALSE.
  Input: `type A = int; A | 'B'` is TypeError "unsupported operand type(s) for |: 'typing.TypeAliasType' and 'str'"; `A | 1` and `'B' | A` too.
  nb_or of an alias is _Py_union_type_or() (NotImplemented when one side is not unionable), not make_union().
  Mend: "that `|` with an alias is _Py_union_type_or() (entry union-build), which refuses a str or an int".
  Why not HOLLOW: the sentence lists a type table that is outside; no function of this file and none of the 104 rows does `|` for an alias.
  Read by the letter ("a false English statement about an ordinary input"), it would sink all 21 typealias-* rows. Caller's decision.
  corelibs_tal.py has no `|` operation, so no test touches the sentence.

## Missing sentences (notes)
- hash(P.args) is TypeError "unhashable type: 'typing.ParamSpecArgs'": the type has tp_richcompare and no tp_hash. No entry says it.
- typevar-lazy: "a new str" for format 4: a text of one Latin-1 character (value 3) can be a shared str. The law (W.str) allows both.
- typevar-lazy: c('a') and c(1.0) give the TypeError of `__index__`; the English says only "is an int or has `__index__`".
- `__default__` and `__bound__` of a type variable write NULL behind an exception, `__value__` of an alias does not. Both entries are right;
  one sentence that names the difference would help.

## Looked for and not found
- Laws are equivalences for every state and outside, so a function with another answer, order or exception is refused.
- Hypotheses: alias rows want a value or a function (both constructors give one; stated in the frame). Heap in Deep is proved for the test world.
- "NOT REACHED" of getValue_/evValue_: only after tp_clear; named in the frame.
- Citations of all model functions agree with the rows; every changed modelled row is in the pyFns of the entry in its ids column.
- No sorry, admit, native_decide, axiom or implemented_by in Tva or Tal.
- Rows that already count (_Py_typing_type_repr): used as outside here, not reviewed again.

## CPython (3.15.2 and main of 2026-12-31 have the same code)
- typevar_bound/constraints/default, paramspec_default, typevartuple_default: `self->bound = Py_XNewRef(bound)` overwrites without giving back
  a value that a re-entrant evaluation stored: one leaked reference, and the stored value is lost when the outer evaluation raises.
  typealias_get_value() does it right. Exotic, low value. Not searched for an existing issue.

## Run on 3.15.2 (t.py, t2.py, t3.py here, about 130 expressions)
Constructors, order of errors, lazy and re-entrant reads, formats, prepare_subst, aliases, NoDefault, Generic, weak references, exec without `__name__`.

## Not checked
- No build, audit or difftest was run; the claims of 100% and the counts of wrong functions are taken as written.
- Proofs were not read line by line; Wrong.lean was only sampled.
- Interpreter without Generic, C code without a frame, and the order of the steps in the dealloc functions: from the source only.
