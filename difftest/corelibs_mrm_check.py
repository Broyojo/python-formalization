"""What the entry of lean/PyLean/CoreLibs/Mrm.lean says about exit codes, on python3 itself."""

import signal
import subprocess
import sys


def go(*args, **kw):
    r = subprocess.run([sys.executable, *args], stderr=subprocess.PIPE, **({"stdout": subprocess.PIPE} | kw))
    return r.returncode, r.stdout, r.stderr


assert go("-c", "pass")[0] == 0 and go("-c", "raise SystemExit(3)")[0] == 3 and go("-c", "1/0")[0] == 1
assert go("--version") == (0, b"Python 3.15.2\n", b"") and go("-h")[0] == 0 and go("--no-such-option")[0] == 2
# an initialization with an error ends the process by Py_ExitStatusException()
code, _, err = go("-X", "utf8=7", "-c", "pass")
assert code == 1 and err.startswith(b"Fatal Python error: ") and b"preconfig_init_utf8_mode: invalid -X utf8 option value" in err, err
with open("/dev/full", "w") as full:
    assert go("-c", "print('x')", stdout=full)[0] == 120
    assert go("-c", "print('x'); raise SystemExit(3)", stdout=full)[0] == 120
    assert go("-c", "print('x'); raise KeyboardInterrupt", stdout=full)[0] == -signal.SIGINT
assert go("-c", "raise KeyboardInterrupt")[0] == -signal.SIGINT
# one that is caught does not count, and the handler of the program does not matter
assert go("-c", "try: raise KeyboardInterrupt\nexcept KeyboardInterrupt: pass")[0] == 0
assert go("-c", "import signal; signal.signal(2, signal.SIG_IGN); raise KeyboardInterrupt")[0] == -signal.SIGINT
# the signal is blocked: the process is still there, with 130
assert go("-c", "import signal; signal.pthread_sigmask(signal.SIG_BLOCK, [2]); raise KeyboardInterrupt")[0] == 130
assert sys.version_info[:3] == (3, 15, 2)
print("ok")
