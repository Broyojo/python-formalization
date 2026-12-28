"""py_compile.main() and pickletools._main(args) from the command line on.

    python3 difftest/mend3_files_diff.py --cases 20000 --seed 1

As climain_diff.py: the real function runs on the real argparse, and compile, dis, open, the streams and sys are replaced by objects that
note each use and answer with a value or an exception of any type; the model has to ask for the same things in the same order and end alike.
The template of --preamble is formatted by the real str.format.
"""

import argparse
import pickletools
import py_compile

import climain_diff as cli
import common

enc, cps = cli.enc, cli.cps
PARSE = argparse.ArgumentParser.parse_args


def ops_of(run, asys):
    ops = cli.argparse_ops(run, asys)

    def message(parser, message, file=None):
        assert file == "stderr"
        head = f"{parser.prog}: error: "
        if message.startswith(head):
            assert message.endswith("\n")
            run.do("print_error", [enc(message[len(head):-1])], lambda: None)
        else:
            run.do("stderr", [enc(message)], lambda: None)
    return [(c, n, message if n == "_print_message" else f) for c, n, f in ops]


class PyCompileError(py_compile.PyCompileError):
    def __init__(self, run, name):
        Exception.__init__(self)
        self._run, self._msg = run, name

    @property
    def msg(self):
        return self._run.do("excmsg", [["PyCompileError", self._msg]], lambda: self._run.rng.choice(["", "Sorry: \u00e9", "text"]))


class PycSys:
    def __init__(self, run):
        self.run, self.stdin, self.implementation = run, self, self

    def readlines(self):
        def lines():
            return [self.run.rng.choice(["a.py\n", "b", "\n", "", "c\n\n", "d\r\n", "e.x.py\n", "bad\n"]) for _ in range(self.run.rng.randrange(4))]
        return self.run.do("readlines", [], lines, encode=lambda l: [cps(x) for x in l])

    @property
    def cache_tag(self):
        return self.run.do("cache_tag", [], lambda: self.run.rng.choice([None, "cpython-315", "", self.run.obj()]))


def gen_pyc(rng):
    run = cli.Run(rng, rng.choice([0, 0, 0.05, 0.2]))
    args = names(rng, ["-q", "--quiet", "-h", "--help"], ["a.py", "b", "x.tar.gz", ".hidden", "d.r/f", "f.", ""])
    argv = ["prog"] + args if rng.random() < 0.98 else []

    def compile_(name, cfile, doraise):
        assert doraise is True
        if rng.random() < 0.15:
            e = PyCompileError(run, f"m{run.new_id()}")
            run.trace.append(["compile", [enc(name), enc(cfile)], {"e": ["PyCompileError", e._msg]}])
            raise e
        run.do("compile", [enc(name), enc(cfile)], lambda: None)
    with cli.patched(*ops_of(run, cli.ArgparseSys(run, argv)), (py_compile, "sys", PycSys(run)), (py_compile, "compile", compile_)):
        got = cli.finish(run, py_compile.main)
    return {"fn": "rand.files_pyc", "args": None, "trace": run.trace, "excargs": run.excargs, **cli.env_of(args), "_got": got}


class Out(cli.Obj):
    def __getattr__(self, name):
        raise AttributeError(name)

    def write(self, text):
        self._run.do("write", [enc(self), enc(text)], lambda: None)

    def close(self):
        self._run.do("close", [enc(self)], lambda: None)


class PtSys:
    def __init__(self, run):
        self.run, self.out = run, None

    @property
    def stdin(self):
        return self.run.do("attr", ["stdin"], self.run.obj)

    @property
    def stdout(self):
        run = self.run
        if self.out is None:
            self.out = run.do("attr", ["stdout"], lambda: run.obj(Out))
            return self.out
        same = run.do("is_stdout", [enc(self.out)], lambda: run.rng.random() < 0.6)
        return self.out if same else object()


class Template(str):
    def format(self, **k):
        assert list(k) == ["name"]
        run = self._run
        try:
            t = str.format(self, **k)
        except Exception as e:
            run.trace.append(["format", [enc(str(self)), enc(k["name"])], {"e": [type(e).__name__, str(e)]}])
            raise
        run.trace.append(["format", [enc(str(self)), enc(k["name"])], {"v": enc(str(t))}])
        return t


def gen_pt(rng):
    run = cli.Run(rng, rng.choice([0, 0, 0.05, 0.2]))
    args = names(rng, ["-o", "--output", "-m", "--memo", "-l", "--indentlevel", "-a", "--annotate", "-p", "--preamble", "-h"], ["f", "g h", "\u00e9"])
    if rng.random() < 0.3:
        args += [rng.choice(["-p", "--preamble"]), rng.choice(["{name}", "{0}", "{", "x {name!r:>9}", "{name.x}", "{nam}", "", "{name[0]}"])]
    if rng.random() < 0.3:
        args += [rng.choice(["-l", "--indent"]), rng.choice(["0", "8", "-1", "x", "1_0", "9" * 5000])]
    given = rng.random() < 0.6
    psys, memos = PtSys(run), []

    def open_(path, mode):
        if mode == "w":
            psys.out = run.do("open_w", [enc(path)], lambda: run.obj(Out))
            return psys.out
        assert mode == "rb"
        return run.do("open", [enc(path)], run.obj)

    def dis(f, out, memo, indent, annotate):
        assert memo is None or type(memo) is dict
        if memo is not None:
            assert all(memo is m for m in memos) and len(memo) == len(memos)
            memo[len(memos)] = 0
            memos.append(memo)
        run.do("dis", [enc(f), enc(out), None if memo is None else enc("memo"), indent, annotate], lambda: None)

    def parse_args(self, a=None, namespace=None):
        ns = PARSE(self, a, namespace)
        ns.preamble = Template(ns.preamble)
        ns.preamble._run = run
        return ns
    with cli.patched(*ops_of(run, cli.ArgparseSys(run, args if given else ["prog"] + args)), (argparse.ArgumentParser, "parse_args", parse_args),
                     (pickletools, "sys", psys), (pickletools, "open", open_), (pickletools, "dis", dis)):
        got = cli.finish(run, lambda: pickletools._main(args if given else None))
    return {"fn": "rand.files_pt", "args": [cps(a) for a in args] if given else None, "trace": run.trace, "excargs": run.excargs,
            **cli.env_of([a for a in args if len(a) < 300]), "_got": got}


def names(rng, opts, files):
    if rng.random() < 0.3:
        return cli.cli_args(rng, opts)
    args = [rng.choice(files + ["-"]) for _ in range(rng.choice([1, 1, 2, 3]))]
    for _ in range(rng.choice([0, 0, 1, 2])):
        args.insert(rng.randrange(len(args) + 1), rng.choice(opts + ["--"]))
    return args


def gen(rng):
    c = gen_pyc(rng) if rng.random() < 0.5 else gen_pt(rng)
    c["mod"] = "corelibs"
    return c


if __name__ == "__main__":
    common.main(gen, lambda c: c["_got"])
