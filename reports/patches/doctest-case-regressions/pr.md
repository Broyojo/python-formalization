# gh-XXXXXX: Fix regressions in doctest.DocTestCase

`DocTestCase` now uses the result object that `TestCase.run()` uses, so `run()` works without an argument again. The frame which it adds to the traceback of a failure has a file name and the code attributes which `linecache` needs, so failures in tests without a file are reported again.
