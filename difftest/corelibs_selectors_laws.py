"""Direct tests of the laws of Lib/selectors.py that are proven in lean/PyLean/CoreLibs/SelectMod (MapLaw, SetLaw, ReadyLaw); corelibs_laws.py runs them. No model is used.

The bodies are those of the real classes. For the laws of the poll-like selectors the lower selector is an object of this file, which refuses a call or answers as it likes; one case in ten has the real `select.poll` or `select.epoll` and pipes."""

import os
import select
import selectors
from selectors import EpollSelector, PollSelector, SelectorKey, SelectSelector


class File:
    """A file object whose number changes; None is that of a closed file."""

    def __init__(self, rng):
        self.rng, self.now = rng, None

    def turn(self):
        self.now = self.rng.choice([None, -1, 0, 1, 2, 3, 3, 4])

    def fileno(self):
        if self.now is None:
            raise ValueError("closed")
        return self.now


class Lower:
    """A lower selector: `fail` is an exception that the next calls raise; the number is not in it then."""
    fail = None

    def __init__(self):
        self.map = {}

    def _do(self, fd, m):
        if self.fail:
            self.map.pop(fd, None)
            raise self.fail
        if m is None:
            del self.map[fd]
        else:
            self.map[fd] = m

    def register(self, fd, m):
        self._do(fd, m)

    def modify(self, fd, m):
        if not self.fail and fd not in self.map:
            raise FileNotFoundError
        self._do(fd, m)

    def unregister(self, fd):
        self._do(fd, None)


class Data:
    """Data that are equal or not as the case says"""

    def __init__(self, rng):
        self.rng = rng

    def __ne__(self, other):
        self.said = self.rng.random() < .5
        return self.said


EVENTS = [0, 1, 1, 2, 2, 3, 3, 4, 5, 8, -1, -4, 2**70 + 1]
low_of = lambda e: (1 if e & 1 else 0) | (4 if e & 2 else 0)


def number(f, m):
    """The number that a file object gives now, or else that of the first key with this object; None if there is none"""
    n = f if isinstance(f, int) else f.now
    if n is not None and n >= 0:
        return n
    return next((k.fd for k in m.values() if k.fileobj is f), None)


def outcome(g, *a):
    try:
        return g(*a)
    except Exception as e:
        return type(e)


def steps(rng, sel, fail, split):
    """Random calls. The outcomes and the map are those of a dict; `fail(e)` sets what the lower selector raises. `split`: `modify` with other events is unregister and register."""
    files = [File(rng) for _ in range(3)] + [0, 1, 3, 4, -1]
    m = {}

    def register(f, ev, x, err):
        n = number(f, m)
        if ev == 0 or ev & ~3 or n is None:
            return ValueError
        if n in m:
            return KeyError
        if err:
            return type(err)
        m[n] = SelectorKey(f, n, ev, x)
        return m[n]

    for _ in range(rng.randrange(1, 12)):
        for f in files[:3]:
            if rng.random() < .3:
                f.turn()
        f, ev, x = rng.choice(files), rng.choice(EVENTS), rng.choice([None, 1, Data(rng), Data(rng)])
        err = rng.choice([None, None, None, OSError(), KeyError(), OverflowError()]) if fail else None
        if fail:
            fail(err)
        what, n = rng.choice(["register", "register", "unregister", "modify", "modify"]), number(f, m)
        if what == "register":
            got, want = outcome(sel.register, f, ev, x), register(f, ev, x, err)
        elif what == "unregister":
            got = outcome(sel.unregister, f)
            want = ValueError if n is None else m.pop(n, KeyError)
            if err and not isinstance(want, type) and not isinstance(err, OSError):
                want = type(err)
        else:
            old = m.get(n)
            got = outcome(sel.modify, f, ev, x)
            if n is None or old is None:
                want = ValueError if n is None else KeyError
            elif ev != old.events and split:
                del m[n]
                want = register(f, ev, x, None)
            elif ev != old.events and err:
                del m[n]
                want = type(err)
            elif ev != old.events or (x.said if isinstance(x, Data) else old.data.said if isinstance(old.data, Data) else x != old.data):
                m[n] = want = SelectorKey(old.fileobj, n, ev, x)
            else:
                want = old
        same = got is want if isinstance(want, type) else not isinstance(got, type) and len(got) == 4 and all(a is b or type(a) is int and a == b for a, b in zip(got, want))
        assert same, (what, f, ev, got, want)
        assert list(sel._fd_to_key) == list(m) and all(a is b or type(a) is int and a == b for n in m for a, b in zip(sel._fd_to_key[n], m[n]))
        yield m


def law_map(rng):
    """For a selector over poll or epoll and any calls of register, unregister and modify, also after exceptions: the outcomes and the map are those of a dict, and the lower selector has the same numbers with the events of the keys. The comparison of the data does not raise."""
    base = rng.choice([PollSelector, EpollSelector, selectors._PollLikeSelector])
    cls = type("C", (base,), {"_selector_cls": Lower, "_EVENT_READ": 1, "_EVENT_WRITE": 4})
    sel = cls()
    for m in steps(rng, sel, lambda e: setattr(sel._selector, "fail", e), False):
        assert sel._selector.map == {n: low_of(k.events) for n, k in m.items()}


def law_sets(rng):
    """For SelectSelector and any calls: the outcomes and the map are those of a dict, and `_readers` and `_writers` are the numbers of the keys with the bit 1 and 2 in their events."""
    sel = SelectSelector()
    for m in steps(rng, sel, None, True):
        assert sel._readers == {n for n, k in m.items() if k.events & 1} and sel._writers == {n for n, k in m.items() if k.events & 2}


def law_select(rng):
    """`select` of the poll-like selectors and of epoll: for each answer of the lower selector, in order, whose number is registered, the key and those of the events that it has; an InterruptedError gives an empty list, another exception goes on."""
    base = rng.choice([PollSelector, EpollSelector])
    timeout = rng.choice([None, 0, -1, 0.25, 3])
    if rng.random() < .1:
        pipes = [os.pipe() for _ in range(rng.randrange(3))]
        try:
            with base() as sel:
                keys = {fd: sel.register(fd, rng.choice([1, 2, 3])) for p in pipes for fd in p if rng.random() < .8}
                full = [w for _, w in pipes if rng.random() < .5]
                for w in full:
                    os.write(w, b"x")
                got = sel.select(0)
                want = {(keys[fd], keys[fd].events & (1 if i == 0 else 2)) for p in pipes for i, fd in enumerate(p) if fd in keys and (p[1] in full if i == 0 else True)}
                assert {g for g in got if g[1]} == {g for g in want if g[1]} and all(g[0] is keys[g[0].fd] and g[1] & ~g[0].events == 0 for g in got), (got, want)
        finally:
            for p in pipes:
                os.close(p[0])
                os.close(p[1])
        return
    answer = [(rng.randrange(5), rng.choice([0, 1, 4, 5, 8, 16, 17, 32, rng.randrange(1 << 12)])) for _ in range(rng.randrange(6))]
    err = rng.choice([None, None, None, InterruptedError(), OSError(), ValueError()])

    class Answers(Lower):
        def poll(self, *a):
            if err:
                raise err
            return answer
    sel = type("C", (base,), {"_selector_cls": Answers})()
    keys = {fd: sel.register(fd, rng.choice([1, 2, 3])) for fd in range(4) if rng.random() < .6}
    for fd in keys:
        if rng.random() < .1:
            keys[fd] = sel.modify(fd, rng.choice([0, 4, 7, -1]))
    got = outcome(sel.select, timeout)
    if err:
        assert got == [] if isinstance(err, InterruptedError) else got is type(err)
        return
    want = [(keys[n], ((2 if e & ~1 else 0) | (1 if e & ~4 else 0)) & keys[n].events) for n, e in answer if n in keys]
    assert got == want and all(a[0] is b[0] for a, b in zip(got, want)), (got, want)


LAWS = {"selectors-map-law": (law_map, 1), "selectors-sets-law": (law_sets, 1), "selectors-select-law": (law_select, 1)}
