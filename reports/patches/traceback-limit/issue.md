<!-- title: Uncaught exception loses traceback frames if sys.tracebacklimit is a little more than their number -->
### Bug report

```python
import sys

sys.tracebacklimit = 5

def a(): b()
def b(): c()
def c(): 1 / 0

a()
```

There are 4 frames and the limit is 5, but only the last frame is printed:

```
Traceback (most recent call last):
  File "example.py", line 7, in c
    def c(): 1 / 0
             ~~^~~
ZeroDivisionError: division by zero
```

Expected: all 4 frames, as with a limit of 4 or of 8.

With `n` frames and a limit `t`, where `n < t < 2*n`, only the last `t - n` frames are shown. In `StackSummary._extract_from_extended_frame_gen()`, `frame_gen[len(frame_gen) - limit:]` then has a negative start, which counts from the end.

**The default is not affected**: this needs `sys.tracebacklimit` to be set. But setting it to 1000, the documented default, is enough to lose frames of a traceback with 501 to 999 frames. So this should be fixed before gh-123596, if that makes 1000 the real default again.

The line was added in gh-110721 (3.13), when uncaught exceptions began to be printed by `traceback.py`. The C code in `Python/traceback.c` handles these limits correctly.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [textlibs-traceback-limit-few-frames](https://github.com/Broyojo/python-formalization/blob/main/bugs/textlibs-traceback-limit-few-frames.yaml)
