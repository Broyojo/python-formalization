# gh-XXXXXX: Support poll(None) in multiprocessing.dummy

`poll()` compared the timeout with `0.0` without a check for `None`.

The wait now uses `Condition.wait_for()`. A message that arrives between the first `qsize()` and the wait was missed before. That only cost the rest of the timeout, but with `None` it would block forever.
