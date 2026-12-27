"""Direct tests of the laws of Lib/subprocess.py that are proven in lean/PyLean/CoreLibs/SubprocMod (CmdLaw, CommunicateLaw, WaitLaw, RunLaw, InitLaw); corelibs_laws.py runs them. No model is used.

The bodies are those of the real module. Where a law speaks of every child, clock or thread, these are played by objects of this file that are put in the place of `os`, the selector and the clock of the module; one case in fifty has a real child, a short `sh` that is waited for."""

import io
import os
import selectors
import signal
import subprocess
import types
from subprocess import DEVNULL, PIPE, STDOUT, Popen, TimeoutExpired, list2cmdline
from unittest import mock


def ms_parse(line):
    """The five rules of the docstring of list2cmdline, read as a parser"""
    done, cur, on, quoted, i = [], "", False, False, 0
    while i < len(line):
        j = i
        while j < len(line) and line[j] == "\\":
            j += 1
        n, c = j - i, line[j:j + 1]
        if n:
            on = True
        if c == '"':
            cur += "\\" * (n // 2)
            if n % 2:
                cur += '"'
            else:
                quoted = not quoted
            on = True
        else:
            cur += "\\" * n
            if c in (" ", "\t") and c and not quoted:
                if on:
                    done.append(cur)
                cur, on = "", False
            elif c:
                cur += c
                on = True
        i = j + 1
    return done + [cur] if on else done


def law_cmdline(rng):
    """For any list of texts the five rules read back what list2cmdline was given."""
    l = ["".join(rng.choice('\\\\\\"" \ta\u00e9\nb') for _ in range(rng.choice([0, 1, 2, 3, 6, 12]))) for _ in range(rng.randrange(5))]
    line = list2cmdline(l)
    assert ms_parse(line) == l, (l, line)


class Sys:
    """A child that runs a script on three pipes, the selector and the clock"""

    def __init__(self, rng, script, piped, view):
        self.rng, self.script, self.view = rng, list(script), view
        self.cap = rng.choice([1, 2, 3, 5, 8])
        self.pipe_buf = rng.randint(1, self.cap)
        self.inp, self.out, self.got = b"", {1: b"", 2: b""}, b""
        self.open = {0: True, 1: piped[1], 2: piped[2]}
        self.own = {0: piped[0], 1: piped[1], 2: piped[2]}
        self.reg = {}
        self.clock = 0

    def act(self):
        """One action, or as much of a write as fits; False if the child waits or is done"""
        if not self.script:
            return False
        what, x = self.script[0]
        if what == "read":
            if self.open[0] and x:
                if not self.inp and self.own[0]:
                    return False
                self.got, self.inp = self.got + self.inp[:x], self.inp[x:]
        elif what == "close":
            self.open[x] = False
        elif self.open[what] and x:
            room = self.cap - len(self.out[what])
            if room <= 0:
                return False
            self.out[what] += x[:room]
            self.script[0] = (what, x[room:])
            return True
        del self.script[0]
        return True

    def tick(self):
        for _ in range(self.rng.choice([0, 0, 1, 2, 5])):
            self.act()

    def ended(self, fd):
        return not self.open[fd] or not self.script

    def ready(self):
        r = []
        for fd, key in self.reg.items():
            if fd == 0 and (self.ended(0) or self.cap - len(self.inp) >= self.pipe_buf) or fd and (self.out[fd] or self.ended(fd)):
                r.append((key, key.events))
        return r

    # the selector
    def get_map(self):
        return self.reg

    def select(self, timeout=None):
        self.tick()
        while timeout is None and not self.ready():
            assert self.act(), "deadlock"
        r = self.ready()
        self.rng.shuffle(r)
        return r

    def unregister(self, f):
        del self.reg[f if isinstance(f, int) else f.fd]

    # os
    def write(self, fd, data):
        assert fd == 0 and self.own[0] and len(data) <= self.pipe_buf
        self.tick()
        if self.ended(0):
            raise BrokenPipeError
        n = min(len(data), self.cap - len(self.inp))
        assert n or not data, "a write that waits"
        self.inp += bytes(data[:n])
        return n

    def read(self, fd, n):
        self.tick()
        assert self.out[fd] or self.ended(fd), "a read that waits"
        r, self.out[fd] = self.out[fd][:n], self.out[fd][n:]
        return r

    def time(self):
        self.clock += self.rng.choice([0, 0, 1, 3])
        return self.clock


class File:
    def __init__(self, sys, fd):
        self.sys, self.fd = sys, fd

    def fileno(self):
        return self.fd

    def close(self):
        self.sys.own[self.fd] = False


def script_of(rng):
    data = lambda: bytes(rng.randrange(97, 123) for _ in range(rng.choice([0, 1, 2, 4, 9])))
    return [rng.choice([("read", rng.randrange(6)), ("read", 9), (1, data()), (2, data()), (1, data()), ("close", rng.randrange(3))]) for _ in range(rng.randrange(9))]


def writes(script, fd):
    r = b""
    for what, x in script:
        if (what, x) == ("close", fd):
            break
        if what == fd:
            r += x
    return r


def law_communicate(rng):
    """_communicate_io_posix, called with an end time until it has finished or for the last time without one: no deadlock, no exception; the child has read a prefix of the input; the outputs are prefixes of what it writes, and all of it at the end."""
    if rng.random() < 0.02:
        return real_child(rng)
    script = script_of(rng)
    view = bytes(rng.randrange(97, 123) for _ in range(rng.choice([1, 2, 5, 13])))
    piped = [rng.random() < 0.7, rng.random() < 0.8, rng.random() < 0.8]
    s = Sys(rng, script, piped, view)
    files = {fd: File(s, fd) for fd in range(3)}
    for fd in range(3):
        if piped[fd]:
            s.reg[fd] = selectors.SelectorKey(files[fd], fd, selectors.EVENT_READ if fd else selectors.EVENT_WRITE, None)
    bufs = {files[fd]: [] for fd in (1, 2) if piped[fd]}
    off, done, limits = 0, False, [rng.randrange(12) for _ in range(rng.randrange(4))] + [None]
    with mock.patch.multiple(subprocess, os=s, _time=s.time, _PIPE_BUF=s.pipe_buf):
        for t in limits:
            if not done:
                end = None if t is None else s.clock + t
                off, done = subprocess._communicate_io_posix(s, files[0] if 0 in s.reg else None, memoryview(view), off, bufs, end, **rng.choice([{}, {"close_on_eof": True}]))
                assert t is not None or done
            assert view.startswith(s.got)
            for fd in (1, 2):
                if piped[fd]:
                    text, all_ = b"".join(bufs[files[fd]]), writes(script, fd)
                    assert text == all_ if done else all_.startswith(text), (script, text)


def real_child(rng):
    """The same with a real child and communicate(): what it reads from stdin it writes to stderr."""
    parts, want, reads = [], b"", 0
    for _ in range(rng.randrange(5)):
        k = rng.randrange(3)
        if k == 0:
            n = rng.choice([1, 7, 5000])
            parts.append(f"head -c {n} >&2")
            reads += n
        elif k == 1:
            n = rng.choice([1, 9, 70000])
            c = rng.choice("abc")
            parts.append(f"head -c {n} /dev/zero | tr '\\0' {c}")
            want += c.encode() * n
        else:
            parts.append("sleep 0.003")
    data = bytes(rng.randrange(256) for _ in range(50)) * rng.choice([1, 40, 1600])
    p = Popen(["sh", "-c", "; ".join(parts) or ":"], stdin=PIPE, stdout=PIPE, stderr=PIPE)
    try:
        for t in [rng.choice([0.001, 0.004])] * rng.randrange(3) + [20]:
            try:
                out, err = p.communicate(data, timeout=t) if not p._communication_started else p.communicate(timeout=t)
            except TimeoutExpired as e:
                assert want.startswith(e.output or b"") and data.startswith(e.stderr or b""), parts
                assert t < 20
                continue
            break
    finally:
        p.kill()
        p.wait()
    assert out == want and data.startswith(err), parts


class Lock:
    """_waitpid_lock: just before this thread asks for it, another one can have it and set returncode, or still have it."""

    def __init__(self, world):
        self.world, self.mine = world, False

    def locked(self):
        return self.mine

    def acquire(self, blocking=True):
        assert blocking is False and not self.mine
        w = self.world
        w.interfere(0.3)
        self.mine = not w.other or w.rng.random() < 0.8
        return self.mine

    def __enter__(self):
        assert not self.mine, "deadlock"
        self.world.interfere(0.3)
        self.mine = True

    def release(self):
        assert self.mine
        self.mine = False

    def __exit__(self, *a):
        self.release()


class Proc(Popen):
    """A Popen without a child, that notes each value that is given to returncode"""

    def __init__(self, world):
        self.world, self.log, self._rc = world, [], None
        self.pid, self.args, self._waitpid_lock, self._child_created = 1 << 40, ["x"], Lock(world), True
        self._sigint_wait_secs = 0.25

    @property
    def returncode(self):
        return self._rc

    @returncode.setter
    def returncode(self, v):
        self._rc = v
        if v is not None:
            self.log.append(("set", v))

    def __del__(self):
        pass


class Outside:
    """The system: any answer of waitpid, any exception, and another thread that sets returncode when it can have the lock"""

    WNOHANG, ECHILD = os.WNOHANG, subprocess._del_safe.ECHILD

    def __init__(self, rng, other):
        self.rng, self.other, self.p, self.t = rng, other, None, 0.0

    def interfere(self, chance):
        p = self.p
        if self.other and p._rc is None and not p._waitpid_lock.locked() and self.rng.random() < chance:
            p.returncode = self.rng.choice([0, 3, -9])

    def step(self):
        self.interfere(0.1)
        if self.rng.random() < 0.03:
            raise self.rng.choice([OSError, KeyboardInterrupt, ChildProcessError(10, "x"), ProcessLookupError, MemoryError])

    def waitpid(self, pid, flags):
        self.step()
        if not flags or self.rng.random() < 0.3:
            return pid if self.rng.random() < 0.8 else 0, self.rng.choice([0, 256, 9, 15, 0x137f])
        return 0, 0

    def kill(self, pid, sig):
        self.p.log.append(("kill", sig))
        self.step()

    def pidfd_open(self, pid, flags):
        self.step()
        raise OSError

    def time(self):
        self.t += self.rng.choice([0, 0.01, 0.3])
        self.step()
        return self.t

    def sleep(self, d):
        self.t += d
        self.step()


def law_returncode(rng):
    """Any calls of the methods, with any answers of the system and another thread or none: returncode gets a value once, and keeps it; without another thread nothing is sent after that."""
    other = rng.random() < 0.5
    w = Outside(rng, other)
    w.p = p = Proc(w)
    safe = mock.Mock(wraps=subprocess._del_safe)
    safe.waitpid, safe.WNOHANG, safe.ECHILD = w.waitpid, os.WNOHANG, w.ECHILD
    safe.WIFSTOPPED, safe.WSTOPSIG, safe.waitstatus_to_exitcode = os.WIFSTOPPED, os.WSTOPSIG, os.waitstatus_to_exitcode
    fake_os = mock.Mock(waitpid=w.waitpid, kill=w.kill, pidfd_open=w.pidfd_open, WNOHANG=os.WNOHANG)
    kept = None
    with mock.patch.multiple(subprocess, os=fake_os, _time=w.time, time=mock.Mock(sleep=w.sleep)), mock.patch.object(Popen._internal_poll, "__defaults__", (None, safe)), mock.patch.object(Popen._handle_exitstatus, "__defaults__", (safe,)):
        for _ in range(rng.randrange(1, 7)):
            f = rng.choice([p.poll, lambda: p._internal_poll(_deadstate=rng.choice([None, 0, 99])), p.wait, lambda: p.wait(rng.choice([-1, 0, 0.02, 1])), lambda: p.send_signal(signal.SIGINT), p.terminate, p.kill])
            try:
                f()
            except (OSError, KeyboardInterrupt, MemoryError, TimeoutExpired, AssertionError):
                pass
            assert not p._waitpid_lock.locked()
            assert kept is None or p.returncode == kept
            kept = p.returncode
    sets = [i for i, e in enumerate(p.log) if e[0] == "set"]
    assert len(sets) <= 1, p.log
    assert other or not sets or sets[0] == len(p.log) - 1, p.log


class Quiet:
    def __enter__(self):
        return self

    def __exit__(self, *a):
        pass

    def register(self, *a):
        pass


class Talker(Popen):
    """A Popen without a child, whose loop over the pipes gives pieces that the test sets"""

    play = None

    def __init__(self, args, **kw):
        assert kw == {"stdout": PIPE, "stderr": PIPE}
        self.args, self.stdin, self.returncode = args, None, None
        self.stdout, self.stderr = mock.Mock(closed=False), mock.Mock(closed=False)
        self._input, self._communication_started, self.text_mode = None, False, False
        self._sigint_wait_secs, self.killed = 0.25, False

    def __del__(self):
        pass

    def wait(self, timeout=None):
        if not self.killed and not self.play[3]:
            raise TimeoutExpired(self.args, timeout)
        self.returncode = self.play[4]
        return self.returncode

    def poll(self):
        return self.returncode

    def kill(self):
        self.killed = True


def law_run_output(rng):
    """run() with capture_output, a timeout and check: a timeout before both pipes have ended gives a TimeoutExpired with all that was read; a status that is not 0 a CalledProcessError with all of both outputs."""
    if rng.random() < 0.02:
        a = rng.choice(["", "x", "yz"])
        slow = rng.random() < 0.3
        try:
            subprocess.run(["sh", "-c", f"printf '{a}'; printf '{a}2' >&2; " + ("exec sleep 5" if slow else "exit 3")], capture_output=True, timeout=0.2 if slow else 20, check=True)
        except TimeoutExpired as e:
            assert slow and e.timeout == 0.2 and (e.output or b"", e.stderr or b"") in ((a.encode(), a.encode() + b"2"), (b"", b""), (a.encode(), b""))
        except subprocess.CalledProcessError as e:
            assert not slow and (e.returncode, e.output, e.stderr) == (3, a.encode(), a.encode() + b"2")
        else:
            raise AssertionError
        return
    piece = lambda: bytes(rng.randrange(97, 123) for _ in range(rng.randrange(1, 4)))
    out, err = ([piece() for _ in range(rng.randrange(4))] for _ in range(2))
    done = rng.random() < 0.5
    status = rng.choice([1, 3, -9, 255])
    Talker.play = out, err, done, True, status

    def loop(sel, stdin, view, off, bufs, end, close_on_eof):
        a, b = bufs.values()
        a += out
        b += err
        return 0, done

    args = rng.choice([["a"], "a b"])
    with mock.patch.multiple(subprocess, Popen=Talker, _PopenSelector=Quiet, _communicate_io_posix=loop):
        try:
            subprocess.run(args, capture_output=True, timeout=5, check=True)
        except TimeoutExpired as e:
            assert not done and (e.cmd, e.timeout, e.output, e.stderr) == (args, 5, b"".join(out) if out else None, b"".join(err) if err else None)
        except subprocess.CalledProcessError as e:
            assert done and (e.cmd, e.returncode, e.output, e.stderr) == (args, status, b"".join(out), b"".join(err))
        else:
            raise AssertionError


def open_fds():
    r = set(map(int, os.listdir("/proc/self/fd")))
    for fd in list(r):
        try:
            os.fstat(fd)
        except OSError:     # that of the listing itself
            r.remove(fd)
    return r


def law_init(rng):
    """__init__ that fails in io.open or TextIOWrapper for one of the pipes, or in _execute_child, before or after that has closed the ends of the child: of the descriptors that it opened exactly the own ends for which no file has been made stay open, each other one is closed once, and none that was given."""
    given = os.pipe()
    left = []
    try:
        before = open_fds()
        closed, made, own = [], [], []
        close, handles = os.close, Popen._get_handles
        place, j, early = rng.choice(["open", "wrap", "child", "child"]), rng.randrange(3), rng.random() < 0.5
        count = {"open": 0, "wrap": 0}

        def note(fd):
            closed.append(fd)
            close(fd)

        def seen(self, *a):
            r = handles(self, *a)
            own.extend(f for a, f in zip(a, (r[1], r[2], r[4])) if a == PIPE)
            return r

        def failing(kind, f):
            def g(*a, **k):
                count[kind] += 1
                if place == kind and count[kind] == j + 1:
                    raise error("x")
                r = f(*a, **k)
                if kind == "open":
                    made.append(a[0])
                return r
            return g

        def fail(self, args, exe, pre, cfd, pas, cwd, env, si, cf, sh, r, w, c, d, e, f, *rest):
            if early:
                self._close_pipe_fds(r, w, c, d, e, f)
            raise error("x")

        error = rng.choice([ValueError, KeyboardInterrupt, FileNotFoundError])
        std = lambda *more: rng.choice([None, PIPE, PIPE, DEVNULL, given[1], *more])
        kw = dict(stdin=std(), stdout=std(), stderr=std(STDOUT), text=rng.random() < 0.6)
        pipes = [kw[n] for n in ("stdin", "stdout", "stderr")].count(PIPE)
        real = place == "child" and rng.random() < 0.2
        raised = False
        io_ = types.SimpleNamespace(**{**vars(io), "open": failing("open", io.open), "TextIOWrapper": failing("wrap", io.TextIOWrapper)})
        with mock.patch.object(subprocess.os, "close", note), mock.patch.object(subprocess, "io", io_), mock.patch.object(Popen, "_get_handles", seen):
            try:
                if real:
                    Popen(["/nonexistent/x"], **kw)
                else:
                    with mock.patch.object(Popen, "_execute_child", fail):
                        Popen(["x"], **kw)
            except (ValueError, KeyboardInterrupt, FileNotFoundError):
                raised = True
        assert raised and len(own) == pipes
        if place != "child" and (j >= pipes or place == "wrap" and not kw["text"]):
            assert len(made) == pipes       # it came to _execute_child
        else:
            assert len(made) == {"open": j, "wrap": j + 1, "child": pipes}[place]
        left = [fd for fd in own if fd not in made]
        assert open_fds() == before | set(left), (kw, place, j)
        assert not set(closed) & {given[1], *left} and (real or len(set(closed)) == len(closed)), (kw, closed)
    finally:
        for fd in left:
            os.close(fd)
        os.close(given[0])
        os.close(given[1])


LAWS = {"subprocess-cmdline-law": (law_cmdline, 1), "subprocess-communicate-law": (law_communicate, 1), "subprocess-returncode-law": (law_returncode, 1), "subprocess-run-output-law": (law_run_output, 1), "subprocess-init-closes-law": (law_init, 1)}
