# gh-XXXXXX: Allow running an IsolatedAsyncioTestCase object more than once

`_tearDownAsyncioRunner()` now resets `self._asyncioRunner`, as `_tearDownAsyncioLoop()` did with the loop in 3.10. A `debug()` that raises still keeps its runner, because `doCleanups()` can be called after it.

This also removes the comma that made the message of the return value deprecation a tuple, and makes `function` positional-only in `_callCleanup()`, as in `TestCase`.
