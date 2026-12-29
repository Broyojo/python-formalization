<!-- title: pdb: next past an except* that does not match raises TypeError -->
### Bug report

`k.py`:

```python
def f():
    try:
        raise ExceptionGroup("g", [ValueError(1)])
    except* TypeError:
        pass

try:
    f()
except* ValueError:
    print("handled")
```

`break f`, `continue`, and then `next` until the function is left:

```
  File ".../bdb.py", line 441, in stop_here
    return frame.f_lineno >= self.stoplineno
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
TypeError: '>=' not supported between instances of 'NoneType' and 'int'
Uncaught exception. Entering post mortem debugging
```

The exception is raised inside the program that is debugged, which ends there. Without pdb it prints `handled`.

The code that raises the rest of the group again has no line number, so `frame.f_lineno` is None when the frame is left. In post mortem debugging of such a frame, `list` and `until` raise a `TypeError` for the same reason (`do_list`, `do_until`, `set_until`).

gh-101517 was the same kind of problem: since then `Bdb.format_stack_entry()` accepts a line number that is None.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [textlibs-pdb-except-star-no-line](https://github.com/Broyojo/python-formalization/blob/main/bugs/textlibs-pdb-except-star-no-line.yaml)
