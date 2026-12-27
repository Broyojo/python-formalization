"""Lib/socketserver.py: each function and method, run on scripted steps. See corelibs_subprocess_steps.py and corelibs_selectors.py; new here:

* `from m import n` in a body is a step that gives the object.
* a generator that is stored in a slice is the list of its items, as `list` makes of it before it changes anything.
* `socket.error` is OSError, and a name with two underscores in a class is not made longer (`_BaseServer__shutdown_request`).
"""

import ast
import socketserver

import common
import corelibs_selectors as C
import corelibs_subprocess_steps as Q
import steplib as L
from corelibs_subprocess_steps import LEFT, S, args_, call, const, flag, maybe, none, ns, obj, rnd

for n, b in [("ChildProcessError", "OSError"), ("SystemExit", "BaseException")]:
    if n not in Q.X:
        L.xclass(n, b)
Q.X["socket.error"] = Q.X["OSError"]


class Steps(C.Steps):
    def visit_ImportFrom(self, n):
        x, = n.names
        self.local.add(x.name)
        return ast.Assign([ast.Name(x.name, ast.Store())], call("_step", const(f"from {n.module} import {x.name}")))

    def visit_Call(self, n):
        if isinstance(n.func, ast.Attribute) and n.func.attr == "join" and not n.args:      # of a thread, not of a text
            return call("_step", const("_.join()"), self.visit(n.func.value))
        return super().visit_Call(n)

    def visit_FunctionDef(self, n):
        n.args.defaults = [ast.Name(ast.unparse(d), ast.Load()) if isinstance(d, ast.Constant) and isinstance(d.value, float) else d for d in n.args.defaults]      # the global of its text
        return super().visit_FunctionDef(n)

    def visit_GeneratorExp(self, n):
        return self.visit(ast.ListComp(n.elt, n.generators))


C.Steps = Steps
sv = C.load(socketserver, dict(_inv=lambda a: ~a, _fmt=lambda f, *a: f.format(*a)), consts=dict(__name__="socketserver"))
num = lambda: rnd(None, 0, 5, obj(), obj())
req = lambda: (obj(), obj())
some = {"_.get_request()": lambda: rnd(req(), req(), req(), obj()), "_.recvfrom(_)": lambda: rnd(req(), req(), obj()), "os.waitpid(_, _)": lambda: rnd((0, 0), (77, 0), (obj(), obj()), obj()), "_.gettimeout()": num, ".timeout": num, ".active_children": none, "_ - _": lambda: rnd(-1, 0, 2, obj()),
        "os.fork()": lambda: rnd(0, 77, obj()), ".wbufsize": lambda: rnd(0, -1, obj()), ".rbufsize": lambda: rnd(-1, obj()), ".max_children": lambda: rnd(1, 40, obj()), ".block_on_close": flag, ".daemon": flag, ".request": lambda: rnd(req(), req(), obj())}
case = lambda name, args, w=1, **c: sv.case(name, args, weight=w, **{**c, "kinds": {**some, **c.get("kinds", {})}})
P = "BaseServer."
stop = {"kinds": {".__shutdown_request": lambda: rnd(False, False, False, True, obj())}}
case(P + "__init__", ns(3))
case(P + "server_activate", ns(1))
case(P + "serve_forever", ns(1, maybe), 10, odds={"truth": .5}, **stop)
case(P + "shutdown", ns(1))
case(P + "service_actions", ns(1))
case(P + "handle_request", ns(1), 10, odds={"truth": .4, "_ < _": .4})
case(P + "_handle_request_noblock", ns(1), 8, raises=["ValueError", "SystemExit"] * 3)
case(P + "handle_timeout", ns(1))
case(P + "verify_request", ns(3))
case(P + "process_request", ns(3))
case(P + "server_close", ns(1))
case(P + "finish_request", ns(3))
case(P + "shutdown_request", ns(2))
case(P + "close_request", ns(2))
case(P + "handle_error", ns(3), 2)
case(P + "__enter__", ns(1))
case(P + "__exit__", lambda: [obj(), args_()])
P = "TCPServer."
case(P + "__init__", ns(3, maybe), 5)
case(P + "server_bind", ns(1), 6, odds={"truth": .8, "_ == _": .4, "hasattr(_, 'SO_REUSEADDR')": .8, "hasattr(_, 'SO_REUSEPORT')": .8})
case(P + "server_activate", ns(1))
case(P + "server_close", ns(1))
case(P + "fileno", ns(1))
case(P + "get_request", ns(1))
case(P + "shutdown_request", ns(2), 3)
case(P + "close_request", ns(2))
P = "UDPServer."
case(P + "get_request", ns(1), 2)
case(P + "server_activate", ns(1))
case(P + "shutdown_request", ns(2))
case(P + "close_request", ns(2))
P = "ForkingMixIn."
case(P + "collect_children", ns(1, lambda: rnd(LEFT, True, False, obj())), 14, raises=["ChildProcessError"] * 5, ints={"len(_)": [0, 0, 1, 2, 40, 41]}, odds={"_ >= _": .4}, kinds={".active_children": lambda: rnd(None, *(obj() for _ in range(12)))})
case(P + "handle_timeout", ns(1))
case(P + "service_actions", ns(1))
case(P + "process_request", ns(3), 9, raises=["ValueError", "SystemExit"] * 3)
case(P + "server_close", ns(1), 2)
case("_Threads.append", ns(2), 2)
case("_Threads.pop_all", ns(1))
case("_Threads.join", ns(1), 3)
case("_Threads.reap", ns(1), 5)
case("_NoThreads.append", ns(2))
case("_NoThreads.join", ns(1))
P = "ThreadingMixIn."
case(P + "process_request_thread", ns(3), 5, raises=["ValueError", "SystemExit"] * 3)
case(P + "process_request", ns(3), 5)
case(P + "server_close", ns(1))
P = "BaseRequestHandler."
case(P + "__init__", ns(4), 3)
case(P + "setup", ns(1))
case(P + "handle", ns(1))
case(P + "finish", ns(1))
case("StreamRequestHandler.setup", ns(1), 6)
case("StreamRequestHandler.finish", ns(1), 4)
case("_SocketWriter.__init__", ns(2))
case("_SocketWriter.writable", ns(1))
case("_SocketWriter.write", ns(2), 2)
case("_SocketWriter.fileno", ns(1))
case("DatagramRequestHandler.setup", ns(1), 3)
case("DatagramRequestHandler.finish", ns(1), 2)
case("__getattr__", lambda: [rnd("__version__", "__version__", "a", "it's", "", obj())], 3)
assert set(sv.main) == set(sv.fns), set(sv.main) ^ set(sv.fns)
gen_case = Q.make(key="sockserv", sv=sv)

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
