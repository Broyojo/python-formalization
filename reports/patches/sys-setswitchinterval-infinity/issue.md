<!-- title: sys.setswitchinterval(float("inf")) sets the switch interval to 0 -->
### Bug report

```python
import sys

for interval in float("inf"), 1e14, float("nan"):
    sys.setswitchinterval(interval)
    print(interval, sys.getswitchinterval())
```

On x86-64 Linux this prints

```
inf 0.0
100000000000000.0 0.0
nan 9223372036854.775
```

Asking for a very long interval gives the shortest one. `sys_setswitchinterval_impl()` converts `1e6 * interval` to `unsigned long` without checking the range, which is undefined behavior in C, so other platforms can give other values.

I'd use the longest possible interval for infinity and values that are too large, and raise `ValueError` for NaN.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux
