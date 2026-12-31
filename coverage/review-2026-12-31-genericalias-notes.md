# Review of genericaliasobject.c (37 rows), _Py_typing_type_repr (1), unionobject.c (3): 41 FAITHFUL, 0 HOLLOW

## HOLLOW
None. No law was found false, no plausible wrong function passes, and no ordinary program lies outside of Law.

## Least sure: _Py_subs_parameters, subs_tvars, ga_getitem, _Py_make_parameters
Law is exact and is written over lists (fresh, picked, bound), not over the places of the C tuples, so I accept it by itself.
Deep covers less than a reader expects:
1. Deep.getitem needs `(W.alias a s).params = some p`: parameters that are made already. The first list[T][int] of a program is not in it. `hyp` does not name this.
   Mend: chain Deep.parameters and Deep.getitem, or name the hypothesis.
2. Becomes has no argument with type variables of its own: dict[str, list[T]][int], a list or tuple as an argument, *Ts. `hyp` says "step by step laws only". These are ordinary; run1 to run3 run some of them. x[values] is an outside call in Law.
   Mend: a case of Becomes for an alias (its parameters bound, getItem gives r) and one for lists and tuples.
3. Vars needs that asking for __parameters__ changes nothing. A new inner list[T] in dict[U, list[T]] writes its own parameters then, so Deep.parameters begins with inner ones that are made. Law and run2 have the other case.
A reviewer who demands a deep law for each ordinary program would call these four rows HOLLOW.

## Sentences to mend (not about what CPython does)
- hyp: "Real.whole, Real.leaves and Real.becomes for a TypeVar without a default and these values". "These values" has just listed tuples and aliases; Real.whole and Real.becomes prove neither. The docstring of Real.whole also says "or an alias without a star", which is not in its list.
  By reading, Whole is true for an alias without a star in that world; it is only not proven.
- hyp: params_two is only the answer of getOpt for an alias whose parameters are made; it is not a Vars.
- "The answer is a new tuple" (parameters): with no type variable it is the one empty tuple, `list[int].__parameters__ is dict[int, int].__parameters__` is True. The law does not claim newness. One sentence in the frame would do.
- "!= is the opposite of the answer": it is False when the answer is the object True, else True. This differs only for a tuple subclass with its own __eq__.

## Limits
- RecursionError log not compared: needs a list that has itself as an item. Exotic, named, allowed.
- typing's text cut at an address, bool left out beside int, no hash of a class alias: limits of the difftest only, the laws have these cases.
- Missing: texts are Lean strings, so a __qualname__ with a lone surrogate is not covered.
- Exclusions (ga_traverse, ga_iter_dealloc, ga_iter_traverse, ga_iter_clear): all allowed by the GC and dealloc policy.

## Unions, run on 3.15.2 with a spy on typing._type_check, U = Union[str, T]
int | U and list[int] | U ask for nothing; U | int, None | U ask for T; 'A' | U asks for 'A' and T. T | U, List[int] | U and Literal[1] | U use their own `|`.
Union['A', int], Optional[T], Union[List[int], None], Annotated[int, []] and Literal[1]/Literal[True] members, equality in both orders and equal hashes are as stated.

## Other changes of the branch
Cvar, Wkr, Uni: the new sentences are true (run: hash() of a proxy, a Context, a Token; ContextVar[int]; ref(o, 5)). The cache law over a history (Always) is by induction on each call, refused ones too; its hypotheses (Sane, fewer than 2^64 - 1 switches) are in the notes of the entry and not in the statement. No row that counts was found wrong.

## Possible CPython bugs
- hash(alias) == -1 is SystemError: known, gh-164370; main has `result == -1 ? -2 : result`, the only difference of this file. unionobject.c is the same on main, _Py_typing_type_repr() too.
- From reading only, a possible crash: a list argument that gets itself as an item after __parameters__ was made is walked by _Py_subs_parameters() without a recursion check.

## Not checked
Proofs not built, difftests not run, free-threaded build, MemoryError paths; the proofs of the wrong functions were read by their statements only.
