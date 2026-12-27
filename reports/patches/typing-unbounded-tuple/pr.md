# gh-XXXXXX: Fix substitution of an argument followed by an unbounded tuple in TypeVarTuple generics

`C[int, *tuple[str, ...]]` raised TypeError for `class C(Generic[T1, *Ts, T2])`. `_typevartuple_prepare_subst()` subtracted the number of arguments before the unbounded tuple when it filled the parameters after the `TypeVarTuple`.

The tests had such arguments only for generics with type variables on one side of `*Ts`. Added the three cases for `[T1, *Ts, T2]`; the first one failed.
