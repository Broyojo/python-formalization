"""`stopiteration_error` of Python/intrinsics.c against lean/PyLean/Bytecode/StopIterErr.lean: a generator, a coroutine or an
asynchronous generator, by the flags of its code, both flags and none too, raises an instance of a class, and the exception that
comes out is looked at, with its links."""

import types
import warnings

import common

warnings.simplefilter("ignore")
BASES = [StopIteration, StopAsyncIteration, ValueError, RuntimeError, GeneratorExit, KeyboardInterrupt, Exception, BaseException, OSError]


def body(e):
    raise e
    yield


def coded(flags):
    code = body.__code__
    return types.FunctionType(code.replace(co_flags=code.co_flags & ~0x2a0 | flags), {})


BODY = {f: coded(f) for f in (0x20, 0x80, 0x200, 0x280, 0xa0, 0x220, 0x2a0, 0)}


def make(bases):
    try:
        return type("E", bases, {})
    except TypeError:
        return None


CLASSES = [c for n in (1, 2) for bases in ([(a,) for a in BASES] if n == 1 else [(a, b) for a in BASES for b in BASES if a is not b])
           if (c := make(bases))]
CLASSES += [make((c,)) for c in CLASSES[:12]]


class Fake(ValueError):
    __class__ = StopIteration


def gen_case(rng):
    c = CLASSES + [Fake]
    k = rng.randrange(len(c)) if rng.random() < 0.6 else rng.choice([0, 1])
    return {"mod": "bytecode", "fn": "stop_err", "flags": rng.choice(list(BODY)), "k": k, "cause": rng.random() < 0.5,
            "context": rng.random() < 0.5, "mro": [b.__name__ for b in c[k].__mro__[1:]]}


def run_python(c):
    e = (CLASSES + [Fake])[c["k"]]()
    cause, context = Exception(), Exception()
    if c["cause"]:
        e.__cause__ = cause
    if c["context"]:
        e.__context__ = context
    name = lambda x: None if x is None else {id(e): "exc", id(cause): "cause", id(context): "context"}.get(id(x), "?")
    o = BODY[c["flags"]](e)
    try:
        if type(o) is types.AsyncGeneratorType:
            o.asend(None).send(None)
        else:
            o.send(None)
    except BaseException as r:
        new = None if r is e else [type(r).__name__, *r.args, name(r.__cause__), name(r.__context__), r.__suppress_context__]
        return {"ok": [new, name(e.__cause__), name(e.__context__)]}


if __name__ == "__main__":
    common.main(gen_case, run_python)
