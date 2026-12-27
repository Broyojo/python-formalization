"""Direct test of the law of Lib/socketserver.py that is proven in lean/PyLean/CoreLibs/SockServMod/ServeLaw.lean; corelibs_laws.py runs it. No model is used.

The bodies are those of the real TCPServer. The selector, the listening socket and the requests are objects of this file; in one case of 1000 they are real, on 127.0.0.1, with `serve_forever` in a thread."""

import selectors
import socket
import socketserver
import threading
from socketserver import TCPServer

STOPS = (KeyboardInterrupt, SystemExit, GeneratorExit)


class Request:
    def __init__(self, i, rng):
        self.i, self.gone, self.ok, self.cut = i, rng.random() < .2, rng.random() < .8, rng.random() < .3
        self.fails = rng.choice([None, None, None, ValueError, OSError, StopIteration, *(STOPS if rng.random() < .3 else ())])
        self.closed = 0

    def shutdown(self, how):
        assert how == socket.SHUT_WR
        if self.cut:
            raise OSError("not connected")

    def close(self):
        self.closed += 1


class Listener:
    def __init__(self, queue):
        self.queue, self.taken = queue, []

    def accept(self):
        r = self.queue.pop(0)
        self.taken.append(r)
        if r.gone:
            raise ConnectionAbortedError
        return r, ("addr", r.i)


class Server(TCPServer):
    def verify_request(self, request, address):
        assert address == ("addr", request.i)
        return request.ok

    def handle_error(self, request, address):
        self.errors.append(request)

    def service_actions(self):
        if self.later:
            self.ask()

    def ask(self):
        self._BaseServer__shutdown_request = True      # the first line of `shutdown`


def law_serve(rng):
    if rng.random() < .001:
        return real(rng)
    count = iter(range(1000))
    new = lambda: [Request(next(count), rng) for _ in range(rng.choice([0, 0, 1, 1, 2, 3]))]
    handled = []

    def handler(request, address, server):
        assert server is s and address == ("addr", request.i)
        handled.append(request)
        if request.fails:
            raise request.fails("x")

    s = Server(("127.0.0.1", 0), handler, bind_and_activate=False)
    s.socket.close()
    s.errors, s.later = [], False
    s.socket = lis = Listener(new())
    asked = rng.randrange(8)
    rounds = [[new(), False, False] for _ in range(asked + rng.randrange(3) + 1)]
    before = rng.random() < .1
    for r in rounds[asked:]:
        r[rng.choice([1, 2])] = True
    if before:
        s.ask()
    if rng.random() < .5:
        s._BaseServer__is_shut_down.set()
    everything, seen = list(lis.queue), []

    class Selector:
        def __enter__(self):
            return self

        def __exit__(self, *a):
            pass

        def register(self, f, events):
            assert f is s and events == selectors.EVENT_READ and not s._BaseServer__is_shut_down.is_set()

        def select(self, timeout):
            r = rounds[len(seen)]
            seen.append(r)
            lis.queue += r[0]
            everything.extend(r[0])
            s.later = r[2]
            if r[1]:
                s.ask()
            return [1] if lis.queue else []

    old, socketserver._ServerSelector = socketserver._ServerSelector, Selector
    raised = None
    try:
        s.serve_forever(*rng.choice([(), (0,), (.1,)]))
    except BaseException as e:
        raised = e
    finally:
        socketserver._ServerSelector = old
    assert not s._BaseServer__shutdown_request and s._BaseServer__is_shut_down.is_set()
    assert not any(r[1] or r[2] for r in seen[:-1]) and not (before and seen)
    assert lis.taken + lis.queue == everything
    assert handled == [r for r in lis.taken if not r.gone and r.ok]
    assert all(r.closed == (r in lis.taken and not r.gone) for r in everything)
    if raised is not None:
        assert type(raised) in STOPS and handled[-1].fails is type(raised), raised


def real(rng):
    """Clients that are connected and served, then `shutdown` from this thread"""
    got = []

    class Handler(socketserver.StreamRequestHandler):
        timeout = 20

        def handle(self):
            line = self.rfile.readline()
            got.append(line)
            self.wfile.write(line.upper())
            if line.startswith(b"bad"):
                raise ValueError

    class Quiet(TCPServer):
        def handle_error(self, request, address):
            pass

    with Quiet(("127.0.0.1", 0), Handler) as s:
        t = threading.Thread(target=s.serve_forever, args=(.01,), daemon=True)
        t.start()
        sent = []
        for i in range(rng.randrange(4)):
            line = rng.choice([b"a", b"bad"]) + b"%d\n" % i
            sent.append(line)
            with socket.create_connection(s.server_address, timeout=20) as c:
                c.sendall(line)
                with c.makefile("rb") as f:
                    assert f.read() == line.upper()      # until the server closes it
        assert t.is_alive()
        s.shutdown()
        t.join(20)
        assert not t.is_alive() and got == sent and not s._BaseServer__shutdown_request


LAWS = {"socketserver-serve-law": (law_serve, 1)}
