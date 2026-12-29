<!-- title: IsolatedAsyncioTestCase: the same test case object cannot be run twice -->
### Bug report

```python
import unittest

class Test(unittest.IsolatedAsyncioTestCase):
    async def test(self):
        pass

test = Test('test')
print(test.run())
print(test.run())
```

```
<unittest.result.TestResult run=1 errors=0 failures=0>
Traceback (most recent call last):
  ...
AssertionError: asyncio runner is already initialized
```

A `TestCase` can be run as often as you like, for example in a loop to find a flaky test. Here the exception also leaves `run()`, so it is not recorded in the result.

`_tearDownAsyncioRunner()` closes the runner but leaves it in `self._asyncioRunner`. In 3.10 `_tearDownAsyncioLoop()` set `self._asyncioTestLoop = None`. That was lost in the change to `asyncio.Runner` (GH-31799).

Two smaller problems in the same file:

- The deprecation warning for a test that returns a value has a stray comma, so its message is a tuple: `('It is deprecated to return a value that is not None from a test case (...)',)`.
- `_callCleanup()` has no `/` after `function`, unlike in `TestCase`. After `self.addCleanup(f, function=1)` the cleanup fails with a TypeError, and `f` is not called.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux
