<!-- title: PyArg_ParseArrayAndKeywords() does not name an unexpected keyword that follows a valid one -->
### Bug report

```python
from _testcapi import pyarg_parsearrayandkeywords as f

for kwargs in {'bad': 3, 'b': 2}, {'b': 2, 'bad': 3}:
    try:
        f(1, **kwargs)
    except TypeError as e:
        print(e)
```

prints

```
this function got an unexpected keyword argument 'bad'
invalid keyword argument for this function
```

The second message should be the same as the first. `PyArg_ParseTupleAndKeywords()` names the keyword in both cases.

`vgetargskeywords_impl()` decrements `nkwargs` for each keyword it uses, but then also uses `nkwargs` as the length of `kwnames` when it looks for the unexpected keyword, so it doesn't look at the last ones.

`PyArg_ParseArrayAndKeywords()` is new in 3.15 (gh-144175).

### CPython versions tested on:

3.15, CPython main branch

### Operating systems tested on:

Linux
