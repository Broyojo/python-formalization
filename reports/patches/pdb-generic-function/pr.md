# gh-XXXXXX: Fix pdb breakpoints on functions with type parameters

`break g` before `def g[T](x): ...` has been executed raised `StopIteration`, because the code object of such a function is not a constant of the module but of its type parameter scope. `find_function()` now looks there too.
