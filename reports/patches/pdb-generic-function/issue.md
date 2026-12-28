<!-- title: pdb: break on a function with type parameters raises StopIteration -->
### Bug report

`k.py`:

```python
def g[T](x: T) -> T:
    return x

print(g(1))
```

```
$ python -m pdb k.py
> k.py(1)<module>()
-> def g[T](x: T) -> T:
(Pdb) break g
Traceback (most recent call last):
  ...
  File ".../pdb.py", line 161, in find_function
    funccode = next(c for c in code.co_consts if
                    isinstance(c, CodeType) and c.co_name == funcname)
StopIteration
Uncaught exception. Entering post mortem debugging
Running 'cont' or 'step' will restart the program
```

The session then continues inside `pdb.py`. For a function without type parameters the breakpoint is set.

`find_function()` compiles the text of the function and looks for its code object in `co_consts` of the module. With type parameters it is one level deeper, in the constants of `<generic parameters of g>`. The breakpoint can be set after the `def` statement has been executed.

gh-125884 and gh-141982 were about annotated and `async` functions in the same place.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [textlibs-pdb-break-generic-function](https://github.com/Broyojo/python-formalization/blob/main/bugs/textlibs-pdb-break-generic-function.yaml)
