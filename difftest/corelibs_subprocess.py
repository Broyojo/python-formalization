"""Lib/subprocess.py: the exceptions, the small helpers and the functions around Popen, each run on scripted steps. See corelibs_subprocess_steps.py."""

import subprocess

import common
import corelibs_subprocess_steps as Q
from corelibs_subprocess_steps import LEFT, Pairs, S, args_, exn, flag, kwds, maybe, none, ns, obj, pick, rnd

GLOBS = ("_active", "_USE_POSIX_SPAWN", "_HAVE_POSIX_SPAWN_CLOSEFROM", "_CAN_USE_PIDFD_OPEN", "_CAN_USE_KQUEUE", "sys.warnoptions", "sys.platform", "_can_fork_exec", "sys.flags.optimize", "sys.flags.isolated", "sys.flags.ignore_environment", "sys.flags.no_user_site", "sys.flags.safe_path", "sys.flags.bytes_warning", "sys.flags.dev_mode",
         "sys.flags.warn_default_encoding", "sys.flags.utf8_mode")
CONSTS = dict(_mswindows=False, PIPE=-1, STDOUT=-2, DEVNULL=-3)
TEXTS = dict(texts=["", "a", "b/c", "it's"])
sp = Q.Module(subprocess, fresh=("_on_error_fd_closer", "_communicate"), globs=GLOBS, consts=CONSTS, lists={"list2cmdline": ["result", "bs_buf"], "__repr__": ["args"], "_optim_args_from_interpreter_flags": ["args"], "_args_from_interpreter_flags": ["flag_opt_map"], "_posix_spawn": ["sigset", "file_actions"], "_execute_child": ["low_fds_to_close", "env_list"], "__init__": ["gids", "to_close"]})
code = lambda: rnd(None, 0, 1, 2, -9, -15, 300, obj(), obj())
sp.case("CalledProcessError.__init__", ns(3, maybe, maybe))
sp.case("CalledProcessError.__str__", ns(1), weight=4, odds={"isinstance(_, int)": .8, "_ < _": .7}, raises=["ValueError"] * 4, kinds={".returncode": lambda: rnd(0, 1, -9, -15, obj(), obj())}, **TEXTS)
sp.case("CalledProcessError.stdout", ns(1))
sp.case("CalledProcessError.stdout=", ns(2))
sp.case("TimeoutExpired.__init__", ns(3, maybe, maybe))
sp.case("TimeoutExpired.__str__", ns(1), weight=2, kinds={".timeout": lambda: rnd(None, 0, 5, obj())}, **TEXTS)
sp.case("TimeoutExpired.stdout", ns(1))
sp.case("TimeoutExpired.stdout=", ns(2))
sp.case("_cleanup", ns(0), weight=4, kinds={"_active": lambda: rnd(None, obj(), obj(), obj()), "_._internal_poll(_deadstate=_)": none}, raises=["ValueError"] * 3)
sp.case("_deadline_remaining", lambda: [rnd(None, 0, 5, obj(), obj())], weight=2, kinds={"_time()": lambda: rnd(3, obj())})
sp.case("_flush_stdin", ns(1), weight=4, raises=["ValueError", "BrokenPipeError", "ConnectionError"] * 2, kinds={".closed": lambda: rnd(True, False, obj())})
sp.case("_make_input_view", lambda: [rnd(None, "", "a", obj(), obj(), obj())], weight=3)
sp.case("_translate_newlines", ns(3), weight=2)
sp.case("getstatusoutput", ns(1, maybe, maybe), weight=5, raises=["CalledProcessError"] * 5 + ["TimeoutExpired"], kinds={"_[_:]": lambda: rnd("\n", "\n", "", "a", obj())})
sp.case("getoutput", ns(1, maybe, maybe), weight=2)
KW = lambda *n: lambda: Pairs((k, rnd(None, "", "a", 0, 1, True, False, obj(), obj())) for k in S.rng.sample(n, S.rng.randrange(min(4, len(n)) + 1)))
sp.case("call", lambda: [args_(), maybe(), KW("args", "shell", "x")()], weight=3, raises=["TimeoutExpired"] * 2)
sp.case("check_call", lambda: [args_(), KW("args", "args", "shell")()] if S.rng.random() < 0 else [args_(), KW("args", "shell")()], weight=4, kinds={"call(*_, **_)": lambda: rnd(0, 0, 1, -9, None, obj())})
sp.case("check_output", lambda: [args_(), maybe(), Pairs(list(KW("text", "encoding", "errors", "universal_newlines", "shell")()) + ([("input", rnd(None, None, None, "", obj()))] if S.rng.random() < .7 else []) + ([(rnd("stdout", "check"), obj())] if S.rng.random() < .1 else []))], weight=6)
sp.case("CompletedProcess.__init__", ns(3, maybe, maybe))
sp.case("CompletedProcess.__repr__", ns(1), weight=4, kinds={".stdout": none, ".stderr": none})
sp.case("CompletedProcess.check_returncode", ns(1), weight=2, kinds={".returncode": code})
sp.case("run", lambda: [args_(), rnd(LEFT, None, "", obj()), rnd(LEFT, False, True, obj()), maybe(), rnd(LEFT, True, False, obj()), KW("stdin", "stdout", "stderr", "shell")()], weight=12, raises=["TimeoutExpired"] * 3,
        kinds={"_.communicate(_, timeout=_)": lambda: rnd((None, None), (obj(), obj()), (obj(), obj()), (obj(),), obj()), "_.poll()": code})
two = lambda: rnd((obj(), obj()), (obj(), obj()), (obj(), obj()), obj())
sp.case("_communicate_io_posix", ns(1, lambda: rnd(None, obj(), obj(), obj()), obj, lambda: rnd(0, 5, obj()), obj, lambda: rnd(None, obj(), obj()), lambda: rnd(LEFT, True, True, False, obj())), weight=16,
        kinds={"_deadline_remaining(_)": lambda: rnd(None, 1, 2, 5, 0, -1, obj()), "next": lambda: two(), "_.fileno()": lambda: rnd(3, 4, obj()), ".fd": lambda: rnd(3, 3, 4, 5, obj()), "os.write(_, _)": lambda: rnd(0, 1, 5, obj())},
        items={"next": two}, odds={"truth": .8, "_ > _": .1, "_ <= _": .1, "_ in _": .8}, ints={"len(_)": [0, 1, 5, 6, 10, 20]}, raises=["BrokenPipeError", "OSError"] * 3)
opt = lambda: rnd(0, 0, 1, 2, obj())
sp.case("_optim_args_from_interpreter_flags", ns(0), weight=2, kinds={"sys.flags.optimize": opt})
sp.case("_args_from_interpreter_flags", ns(0), weight=10, kinds={"getattr(_, _)": opt, "sys.flags.bytes_warning": opt, "sys.flags.dev_mode": flag, "sys.flags.isolated": flag, "_[_]": lambda: rnd(True, True, "x", 1, obj())},
        items={"next": lambda: rnd("dev", "a", "default", obj())}, **TEXTS)
sp.case("_text_encoding", ns(0), weight=5, odds={"truth": .8, "_ != _": .3}, kinds={".co_filename": lambda: rnd("a", "a", "a", "b", obj())})
sp.case("list2cmdline", ns(1), weight=12, kinds={"os.fsdecode(_)": lambda: "".join(S.rng.choice('\\\\\\"" \t\nab\u00e9') for _ in range(rnd(0, 1, 2, 3, 6, 12)))}, never={"next"}, raises=["TypeError"])
sp.case("_use_posix_spawn", ns(0), weight=8, odds={"hasattr(_, 'posix_spawn')": .9}, raises=["AttributeError", "ValueError", "OSError"], ints={"len(_)": [2, 2, 2, 1, 0]},
        kinds={"os.environ.get(_)": lambda: rnd(None, None, None, "0", "1", "2", ""), "sys.platform": lambda: rnd("linux", "linux", "linux", "darwin", "sunos5", "win32"), "_[_]": lambda: rnd("glibc", "glibc", "musl", obj()), "int(_)": lambda: rnd(0, 1, 2, 24)})
sp.case("_can_use_pidfd_open", ns(0), weight=3, odds={"hasattr(_, 'pidfd_open')": .8}, raises=["OSError"] * 4)
sp.case("_can_use_kqueue", ns(0), weight=5, odds={"hasattr(_, _)": .93}, raises=["OSError"] * 4, kinds={"select.kqueue()": lambda: rnd(None, obj(), obj(), obj(), obj())})
secs = lambda: rnd(0, "0.25", obj(), 1)
sp.case("Popen.__repr__", ns(1), weight=3, texts=["", "a", "b" * 20, "c" * 25, "d" * 26, "it's"])
sp.case("Popen.universal_newlines", ns(1))
sp.case("Popen.universal_newlines=", lambda: [obj(), rnd(None, "", "a", 0, 1, obj())])
sp.case("Popen._translate_newlines", ns(4))
sp.case("Popen.__enter__", ns(1))
kbd = lambda: rnd(None, Q.X["KeyboardInterrupt"], Q.X["ValueError"], obj())
sp.case("Popen.__exit__", ns(1, kbd, obj, obj), weight=8, raises=["TimeoutExpired"] * 3, kinds={"._sigint_wait_secs": lambda: rnd(0, 1, obj(), obj())}, odds={"_ == _": .6, "_ > _": .7})
sp.case("Popen.__del__", ns(1, maybe, maybe), weight=4, kinds={".returncode": lambda: rnd(None, None, 0, obj()), "_active": none}, odds={"truth": .8})
sp.case("Popen._get_devnull", ns(1), weight=2)
sp.case("Popen._stdin_write", ns(2), weight=5, raises=["BrokenPipeError", "OSError", "TimeoutError"] * 2)
sp.case("Popen.communicate", ns(1, lambda: rnd(LEFT, None, "", "a", obj(), obj()), lambda: rnd(LEFT, None, None, 5, obj())), weight=14, raises=["TimeoutExpired", "KeyboardInterrupt"] * 4, odds={"truth": .4, "_ == _": .3},
        kinds={"_._communicate(_, _, _)": two, ".stdin": none, ".stdout": none, ".stderr": none, "._communication_started": lambda: rnd(False, False, True, obj()), "_time()": lambda: rnd(3, obj())})
sp.case("Popen.poll", ns(1), weight=2, kinds={"_._internal_poll()": lambda: rnd(None, 0, -9, obj())})
sp.case("Popen._check_timeout", ns(1, lambda: rnd(None, 5, obj(), obj()), maybe_ := (lambda: rnd(None, obj())), maybe_, maybe_, lambda: rnd(LEFT, True, False, obj())), weight=4, kinds={"_time()": lambda: rnd(6, 5, obj())})
sp.case("Popen.wait", ns(1, lambda: rnd(LEFT, None, None, 5, obj())), weight=6, raises=["TimeoutExpired", "KeyboardInterrupt"] * 4, kinds={"_time()": lambda: rnd(3, obj())})
fd = lambda: rnd(-1, -1, 3, 4, 5, obj())
sp.case("Popen._close_pipe_fds", ns(1, fd, fd, fd, fd, fd, fd), weight=5, kinds={"getattr(_, '_devnull', _)": lambda: rnd(None, 4, obj())}, odds={"_ != _": .8})
sp.case("Popen._on_error_fd_closer", ns(1), weight=5, raises=["OSError", "KeyboardInterrupt"] * 3)
std = lambda: rnd(None, -1, -1, -3, 5, obj())
sp.case("Popen._get_handles", ns(1, std, std, lambda: rnd(None, -1, -1, -2, -3, 5, obj())), weight=8, kinds={"os.pipe()": lambda: rnd((7, 8), (obj(), obj())), ".pipesize": lambda: rnd(-1, 4096, obj()), "_._get_devnull()": lambda: rnd(9, obj())}, odds={"_ == _": .4})
sp.case("Popen._posix_spawn", ns(4, flag, flag, fd, fd, fd, fd, fd, fd), weight=5, kinds={"getattr(_, _, _)": none}, odds={"_ != _": .7})
sp.case("Popen._handle_exitstatus", ns(2, maybe), weight=2, kinds={"_.WIFSTOPPED(_)": flag, "_.WSTOPSIG(_)": lambda: rnd(5, 19, obj()), "_.waitstatus_to_exitcode(_)": lambda: rnd(0, 1, -9, obj())})
rc = lambda: rnd(None, None, None, None, 0, -9, obj())
sp.case("Popen._internal_poll", ns(1, maybe, maybe), weight=10, kinds={".returncode": rc, "_.waitpid(_, _)": two, "_.acquire(_)": lambda: rnd(True, True, False, obj())}, raises=["OSError", "ChildProcessError"] * 3)
sp.case("Popen._try_wait", ns(2), weight=3, kinds={"os.waitpid(_, _)": two}, raises=["ChildProcessError", "ProcessLookupError"] * 3)
less = {"_deadline_remaining(_)": lambda: rnd(1, 2, 3, 0, -1, obj()), "_time()": lambda: rnd(1, 2, obj()), "min(_, _)": lambda: rnd(1, 2, 0, obj()), "max(_, _)": lambda: rnd(0, 1, 2), "_CAN_USE_PIDFD_OPEN": lambda: rnd(True, True, obj(), False),
        "_CAN_USE_KQUEUE": lambda: rnd(True, True, obj(), False)}
sp.case("Popen._wait_pidfd", ns(1, lambda: rnd(5, obj())), weight=6, kinds=less, odds={"truth": .4, "_ <= _": .3})
sp.case("Popen._wait_kqueue", ns(1, lambda: rnd(5, obj())), weight=6, kinds=less, odds={"truth": .4, "_ <= _": .3})
gone = lambda: rnd(True, False, False, obj())
sp.case("Popen._wait", ns(1, lambda: rnd(None, None, 5, -1, obj(), obj())), weight=16, kinds={**less, ".returncode": rc, "_._wait_pidfd(_)": gone, "_._wait_kqueue(_)": gone, "_.acquire(_)": lambda: rnd(True, True, False, obj()),
        "_._try_wait(_)": lambda: rnd((0, 0), (77, 0), (77, 9), (obj(), obj()), obj()), ".pid": lambda: rnd(77, 77, 77, obj()), "_ - _": lambda: rnd(2, obj())}, odds={"_ == _": .5, "_ < _": .1, "_ <= _": .15})
yes_ = lambda: rnd(True, True, False, obj())
sp.case("Popen._communicate", ns(1, lambda: rnd(None, "", "a", obj(), obj()), lambda: rnd(None, obj()), lambda: rnd(None, obj())), weight=16, raises=["TimeoutExpired", "BrokenPipeError"] * 2, odds={"truth": .7},
        kinds={".stdin": none, ".stdout": none, ".stderr": none, "._input": lambda: rnd(None, "", obj(), obj()), "_communicate_io_posix(_, _, _, _, _, _, close_on_eof=_)": lambda: rnd((5, True), (5, True), (5, False), (obj(), obj())), ".closed": flag,
               "._communication_started": flag, ".text_mode": flag})
sp.case("Popen._save_input", ns(1, lambda: rnd(None, "", "a", obj())), weight=4, odds={"truth": .8}, kinds={".stdin": none, "._input": lambda: rnd(None, None, None, "a", obj())})
sp.case("Popen.send_signal", ns(2), weight=4, kinds={".returncode": rc}, raises=["ProcessLookupError"] * 4)
sp.case("Popen.terminate", ns(1))
sp.case("Popen.kill", ns(1))
err = lambda: exn(rnd("OSError", "ValueError", "SubprocessError"))
often = lambda v, *w: lambda: v if S.rng.random() < .75 else (lambda x: x() if x is obj else x)(rnd(*w))       # `obj` stands for an object
ctext = lambda: rnd("noexec", "noexec:chdir", "", "x", obj())
sp.case("Popen._execute_child", ns(1, obj, lambda: rnd(None, None, "", obj()), often(None, obj), flag, often((), (5,), obj), none, none, obj, obj, often(False, True, obj), fd, fd, fd, fd, fd, fd, flag, often(None, 5, obj), often(None, [1], []), often(None, 5), often(-1, 0, 18, obj), often(False, True),
        often(-1, 0, 5)), weight=22, odds={"truth": .7, "_ == _": .5, "_ > _": .8, "_ in _": .1, "isinstance(_, (str, bytes))": .3, "isinstance(_, os.PathLike)": .3, "issubclass(_, OSError)": .8, "_ < _": .4, "_ != _": .7}, raises=["ValueError", "ChildProcessError"] * 2, items={"next": two}, ints={"len(_)": [5, 5, 5, 50001]},
        kinds={"_USE_POSIX_SPAWN": often(True, False, obj), "_HAVE_POSIX_SPAWN_CLOSEFROM": flag, "os.pipe()": lambda: rnd((8, 9), (1, 2), (obj(), obj())), "os.dup(_)": lambda: rnd(2, 3, 4, obj()), "_.split(_, _)": lambda: tuple(obj() for _ in range(rnd(3, 3, 3, 3, 2, 1))),
               "os.waitpid(_, _)": two, "_.decode()": ctext, "int(_, _)": lambda: rnd(0, 2, 13, obj()), "_(_)": err, "_(_, _)": err, "_(_, _, _)": err, "os.strerror(_)": lambda: rnd("No such file", obj()), "tuple(_)": lambda: rnd((3, 9), obj())})
num = lambda: often(None, 0, 5, -1, obj, obj)()
sp.case("Popen.__init__", lambda: ([obj(), obj(), often(-1, None, 1, 0, 4096, obj)(), none(), std(), rnd(None, None, -1, -1, -3, -2, 5, obj()), rnd(None, -1, -2, 5, obj()), none(), rnd(True, True, False, obj()), rnd(False, True, obj()), none(), none(), often(None, "", True, False, obj)(),
        often(None, None, None, obj)(), often(0, 0, 0, obj, 8)(), flag(), flag(), often((), (5,), obj)(), num(), num(), often(None, obj, obj)(), rnd(None, None, "utf-8", "", obj()), rnd(None, "strict", obj()), rnd(None, None, True, False, obj()), rnd(-1, 18), often(-1, None, 4096, obj)(), rnd(None, 0, obj())]
        [:S.rng.choice([27] * 9 + [2, 3, 6])]), weight=30, odds={"isinstance(_, int)": .93, "isinstance(_, str)": .4, "_ != _": .6, "_ < _": .1, "_ == _": .4, "hasattr(_, 'setregid')": .95, "hasattr(_, 'setgroups')": .95, "hasattr(_, 'setreuid')": .95},
        raises=["ImportError"] * 2, **TEXTS,
        kinds={"_can_fork_exec": often(True, True, False, obj), "sys.platform": lambda: rnd("wasi", obj()), ".text_mode": lambda: rnd(True, False, "utf-8", obj()), ".stdin": none, ".stdout": none, ".stderr": none, "._closed_child_pipe_fds": flag,
               "_._get_handles(_, _, _)": lambda: tuple(fd() for _ in range(rnd(6, 6, 6, 6, 6, 6, 6, 6, 5, 7))), ".gr_gid": lambda: rnd(5, 0, obj()), ".pw_uid": lambda: rnd(5, 0, obj())})
assert set(sp.main) == set(sp.fns), set(sp.main) ^ set(sp.fns)
gen_case = Q.make(key="subproc", sp=sp)

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
