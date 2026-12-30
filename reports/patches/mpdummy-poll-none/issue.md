<!-- title: multiprocessing.dummy: Connection.poll(None) raises TypeError -->
### Bug report

```python
import threading
from multiprocessing.dummy import Pipe

a, b = Pipe()
threading.Timer(0.5, b.send, ['x']).start()
print(a.poll(None))
```

```
TypeError: '<=' not supported between instances of 'NoneType' and 'float'
```

With `from multiprocessing import Pipe` this waits and prints `True`. The documentation of `Connection.poll()` says that `None` means an infinite timeout.

If a message is there already, `poll(None)` returns `True`, so the error depends on the timing.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux
