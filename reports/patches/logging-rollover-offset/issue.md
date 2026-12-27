<!-- title: TimedRotatingFileHandler: midnight rollover is hours off on days of a clock change in Europe/Dublin -->
### Bug report

```python
import logging.handlers, os, time
from unittest import mock

os.environ["TZ"] = "Europe/Dublin"
time.tzset()
now = time.mktime((2026, 10, 25, 0, 0, 5, 0, 0, -1))
with mock.patch("time.time", lambda: now):
    h = logging.handlers.TimedRotatingFileHandler("app.log", when="midnight", delay=True)
print(time.ctime(h.rolloverAt))
```

This prints `Sun Oct 25 22:00:00 2026`. Expected: `Mon Oct 26 00:00:00 2026`, as with `Europe/London`, which has the same clock.

On that day the file is rolled over at 22:00. At the next midnight the name for that date is already taken, so there is no rollover, and the messages of that evening end up in the file of the next day. In March, the rollover is at 02:00 instead of midnight.

`computeRollover()` adds or subtracts one hour when `tm_isdst` changes. In the tz database, Dublin has its standard time in summer and `tm_isdst=1` in winter, so the correction goes the wrong way. (Some systems build the data without this; macOS is not affected.) Africa/Casablanca has the same problem around Ramadan. In Australia/Lord_Howe the change is 30 minutes, and in Antarctica/Troll two hours, so there one hour is wrong too. `doRollover()` does the same when it computes the name of the backup.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [textlibs-logging-rollover-dst](https://github.com/Broyojo/python-formalization/blob/main/bugs/textlibs-logging-rollover-dst.yaml)
