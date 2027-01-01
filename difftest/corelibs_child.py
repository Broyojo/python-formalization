"""Checks of python3 itself in a process of its own, which the difftests of lean/PyLean/CoreLibs run before their cases. A child that fails, or that ends before its last line, ends the difftest."""

import subprocess
import sys


def child(args, last, lines=None, want=None, **kw):
    """Runs python3 with args: its status is 0, the last line that it prints is `last`, and the lines of its stderr that `lines` takes are those of `want`, in this order; gives them."""
    r = subprocess.run([sys.executable, *args], capture_output=True, text=True, timeout=300, **kw)
    out = r.stdout.splitlines()
    if r.returncode or not out or out[-1] != last:
        raise AssertionError("the check in python3 has failed: status %d, %r, %s" % (r.returncode, r.stdout[-300:], r.stderr[-1500:]))
    seen = [x for x in r.stderr.splitlines() if lines(x)] if lines else []
    if lines and seen != want:
        raise AssertionError("other lines on stderr: %r, and not %r" % (seen, want))
    print(last)
    return seen
