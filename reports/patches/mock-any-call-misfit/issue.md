<!-- title: mock: assert_any_call() raises TypeError after a call that does not match the spec -->
### Bug report

```python
from unittest.mock import Mock

def f(a): pass

m = Mock(spec=f)
m(1, 2)
m(3)
m.assert_any_call(3)
```

```
TypeError: object of type 'TypeError' has no len()
```

`m(3)` was called, so this should pass. For a call that was not made, for example `m.assert_any_call(4)`, the same TypeError hides the AssertionError.

`Mock(spec=f)` records calls that do not match the signature of `f`. For these `_call_matcher()` returns the TypeError from `sig.bind()`, and `_AnyComparer.__contains__()` takes `len()` of it. `AsyncMock.assert_any_await()` has the same problem.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux
