<!-- title: doctest: two regressions in DocTestCase in 3.15 -->
### Bug report

Both work in 3.14.

**1. `run()` without a result reports a passing test as an error**

```python
import doctest
test = doctest.DocTestParser().get_doctest('>>> 1 + 1\n2\n', {}, 'two', 'two.py', 0)
result = doctest.DocTestCase(test).run()
print(result)
print(result.errors[0][1].splitlines()[-1])
```

```
<unittest.result.TestResult run=1 errors=1 failures=0>
AttributeError: 'NoneType' object has no attribute 'addSubTest'
```

`DocTestCase.run()` saves its argument, but `TestCase.run()` creates the result itself if the argument is `None`.

**2. A failure is not reported if the test has no real file name**

```python
import doctest, unittest
for filename in None, '<string>':
    test = doctest.DocTestParser().get_doctest('>>> 1 + 1\n3\n', {}, 'two', filename, 0)
    result = unittest.TestResult()
    doctest.DocTestCase(test).run(result)
    print(result.errors[0][1].splitlines()[-1])
```

```
TypeError: expected string or bytes-like object, got 'NoneType'
AttributeError: 'types.SimpleNamespace' object has no attribute 'co_qualname'. Did you mean '.co_filename' instead of '.co_qualname'?
```

The result has an error with a traceback from `linecache` instead of a failure which shows the example. `DocTest.filename` is documented to be `None` if the test does not come from a file.

Both came with the subtests for examples (gh-108885).

### CPython versions tested on:

3.14 (not affected), 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Records: [textlibs-doctest-case-run-without-result](https://github.com/Broyojo/python-formalization/blob/main/bugs/textlibs-doctest-case-run-without-result.yaml), [textlibs-doctest-case-failure-without-file](https://github.com/Broyojo/python-formalization/blob/main/bugs/textlibs-doctest-case-failure-without-file.yaml)
