# Review of weakrefobject.c (49 rows) and unionobject.c (27 rows): 73 FAITHFUL, 3 HOLLOW

## HOLLOW
1. union_nb_or (unionobject.c:398). The statement says "when the left or the right operand is a union its own `|` checks both by typing".
   False for a union on the right of a class, alias, sentinel or type alias: `int | Union[str, T]`. The left type's slot, _Py_union_type_or(), is asked first and answers.
   Run on 3.15.2 with a spy on typing._type_check: `int | U` asks for nothing, `U | int` asks for T. With sys.modules['typing'] = None, `int | U` works and `U | int` is ModuleNotFoundError.
   (`None | U` and `'A' | U` do reach union_nb_or.) Also: "a | b has the same as Union[a, b]" is proven (Deep.pipe) for _Py_union_type_or only.
   Mend: say which operands reach it, and add a field to Deep: nbOr a b gives what fromTuple gives for a tuple with a and b, for all a and b (both are AddsAt with checked = true).
2. _Py_union_from_tuple (485) and union_class_getitem (507). Law is exact for every input. The meaning (Deep.build) needs each member to be Unionable, so that typing is not asked.
   That leaves out ordinary programs: Union['A', int], Optional[T], Union[List[int], None], Union[Annotated[int, []], str], Literal members. Only `hyp`, in the notes, names it; the statement says "ordinary arguments".
   And for a str "Union[t] has the arguments of t" is false: Union['A', int].__args__ == (ForwardRef('A'), int).
   Mend: in Quiet/Fine add "typing._type_check(x, msg) gives c x and changes nothing", put c x in place of x in `opened`, and say in the statement that a str stands for its ForwardRef.
   This is a judgement call: if the exact step law alone is accepted for these two rows, only the sentence needs mending.

## Answers on the author's limits
- None and unhashable members: in Deep, by `opened` and H, for kinds that typing need not check (list[{}]). Annotated[int, []] is not, since it is a typing object. The step laws cover all.
- Order-free equality: one instance (Real.order_free), named as a run in `hyp` and not claimed as more. It is not a part of Laws, so it credits nothing. A law "same members, any order, are equal" would be worth having.
  The statement says that hash(u) does not depend on the order: true, but it is a fact of frozenset and is not proven here.
- u[...] with a broken typing module: left out of the difftest only, the law getitem has it. Allowed.
- Deep.pipe asks Fine of the members of a union though this path never asks typing, so int | Optional[T] is left out without need. Its English is true and the step law covers it; hence FAITHFUL.
- Deep of weakref: Sane and Chain are type invariants or true of the outside, with an instance (Real.sane, Real.start). Allowed.

## Missing limits (notes only)
- Proxies have no hash (hash(p) is TypeError, dead or alive). Not in the frame, and "each use of a dead proxy is ReferenceError" reads otherwise; `type(p)` and `is` are no uses either.
- _PyStaticType_ClearWeakRefs works on the list of one interpreter; the model has one list for each object.
- 'M.T' for %T: the module is left out for builtins and __main__.
- A callback that cannot be called is accepted by ref() in 3.15.2 (`ref(c, 5)`); the model does so too, a sentence would help. main now refuses it.
- No isinstance/issubclass code and no pickling hooks stand in unionobject.c 3.15.2; the texts for wrong counts in u[...] belong to genericaliasobject.c.

## Exclusions
gc_traverse, union_traverse (GC policy) and unionbuilder_finalize (reference counts only): allowed.

## Possible CPython bug
_PyWeakref_CallableProxyType has no tp_methods, _PyWeakref_ProxyType has proxy_methods. For an object with __call__, __reversed__ and __bytes__, reversed(weakref.proxy(o)) is TypeError
"'weakref.CallableProxyType' object is not reversible" and bytes() ignores __bytes__ (TypeError, or the bytes of iter(o)); without __call__ both work. The table is the same on main today.
Three searches of the issues found nothing, which means little. unionobject.c on main is the same file as 3.15.2; weakrefobject.c moved to Argument Clinic for __new__ and __init__.

## Not checked
The proofs were not built. The difftests were not run. The free-threaded build. The wrong-function theorems were read by their statements (Uni) and their list in the notes (Wkr), not one by one.
gc_clear, a pending exception, a failing PyTuple_New and _PyStaticType_ClearWeakRefs are checked against the source only, as the difftest does not reach them. No memory-safety lead was found.
