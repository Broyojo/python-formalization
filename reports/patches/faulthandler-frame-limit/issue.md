<!-- title: faulthandler no longer shows that a stack has more than 100 frames -->
### Bug report

```python
import faulthandler

def func(n):
    if n > 1:
        func(n - 1)
    else:
        faulthandler.dump_traceback(all_threads=False)

func(149)
```

`faulthandler` writes at most 100 frames. Up to Python 3.12 the output ended with a line `  ...` if there were more:

```
  File "<stdin>", line 5 in func
  ...
```

Since 3.13 it just ends after the 100th frame, so the output looks like a complete stack.

The line was replaced in GH-113944 by a message "plus N frames", but that code can't be reached: the loop stops when `depth` is equal to `MAX_FRAME_DEPTH`, and the message is only written if it is greater.

### CPython versions tested on:

3.10, 3.12, 3.13, 3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux
