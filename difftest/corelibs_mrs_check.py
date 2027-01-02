"""What the entry of lean/PyLean/CoreLibs/Mrs.lean says, on python3 itself, with a terminal for stdin where it asks for one."""

import os
import pty
import subprocess
import sys
import tempfile

LINE = b'Type "help", "copyright", "credits" or "license" for more information.'


def go(*args, text=b"", tty=False, env=None):
    e = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")} | {"PYTHON_BASIC_REPL": "1", "TERM": "dumb"} | (env or {})
    if not tty:
        r = subprocess.run([sys.executable, *args], input=text, capture_output=True, env=e)
        return r.returncode, r.stdout, r.stderr
    a, b = pty.openpty()
    os.write(a, text + b"\x04\x04")
    r = subprocess.run([sys.executable, *args], stdin=b, capture_output=True, env=e, timeout=60)
    os.close(a), os.close(b)
    return r.returncode, r.stdout, r.stderr


MODS = "import sys; print('readline' in sys.modules, 'rlcompleter' in sys.modules)"
first = b"Python " + sys.version.encode() + b" on " + sys.platform.encode() + b"\n"
# the header
assert go()[2] == b"" and go("-i")[2].startswith(first + LINE + b"\n") and go("-i", "-q")[2].count(b"Python") == 0
assert go("-i", "-S")[2].startswith(first) and LINE not in go("-i", "-S")[2]
assert first not in go("-i", "-c", "pass")[2] and first in go("-v", "-c", "pass")[2] and first not in go("-v", "-q", "-c", "pass")[2]
assert go(tty=True)[2].startswith(first + LINE)
# readline: a terminal is asked for, and -i alone does not do
have = [subprocess.run([sys.executable, "-c", "import " + m], capture_output=True).returncode == 0 for m in ("readline", "rlcompleter")]
both = ("%s %s\n" % tuple(have)).encode()
assert b"False False\n" in go("-i", "-c", MODS)[1] and b"False False\n" in go("-c", MODS, tty=True)[1]
assert both in go("-i", "-c", MODS, tty=True)[1], (both, go("-i", "-c", MODS, tty=True))
assert b"False False\n" in go("-I", "-i", "-c", MODS, tty=True)[1]
# the importer of a file name: a directory with __main__.py, a file, and an error that is no exit
with tempfile.TemporaryDirectory() as tmp:
    with open(tmp + "/__main__.py", "w") as f:
        f.write("import sys; print(sys.path[0])")
    assert go(tmp) == (0, tmp.encode() + b"\n", b"") and go(tmp + "/__main__.py") == (0, tmp.encode() + b"\n", b"")
# the exit code of an exception
assert go("-c", "1/0")[0] == 1 and go("-c", "raise SystemExit(7)")[0] == 7 and go("-c", "raise SystemExit('text')")[::2] == (1, b"text\n")
# the inspect flag: SystemExit ends the interactive part
assert go("-i", "-c", "raise SystemExit(7)", text=b"raise SystemExit(4)\n")[0] == 4
assert sys.version_info[:3] == (3, 15, 2)
print("ok")
