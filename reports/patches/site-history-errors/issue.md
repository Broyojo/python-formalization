<!-- title: site: every OSError is ignored when the history file is written -->
### Bug report

`write_history()` in `Lib/site.py` has

```python
except OSError:
    if errno.EROFS:
        pass  # gh-128066: read-only file system
    else:
        raise
```

`errno.EROFS` is a constant that is never zero, so the `raise` is never reached. The history is lost without a message if, for example, the disk is full. The fix of gh-128066 (gh-134380) meant to ignore only a read-only file system.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux
