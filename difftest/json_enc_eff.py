"""JSONEncoder and _make_iterencode of Lib/json/encoder.py on objects whose methods are scripted, for json_diff.py (fn `enceff`).

The model is lean/PyLean/JsonMod/EncObj.lean, run by EncObjTape.lean. Each call of a scripted method, and each chunk that the
consumer of the generator gets, writes a line to a log and takes a pair from a tape: changes to make to lists and dicts, and an
outcome: the default, an object, or an exception, which the consumer throws into the generator (GeneratorExit: it closes it)."""

import json.encoder as je

NAMES = ["skipkeys", "ensure_ascii", "check_circular", "allow_nan", "sort_keys", "indent", "item_separator", "key_separator",
         "default"]
CONST = {0: None, 1: True, 2: False}


class NoteErr(Exception):
    st = None

    @property
    def add_note(self):
        NoteErr.st.call(f"getnote {self.args[0]}")
        return lambda text: NoteErr.st.call(f"note {self.args[0]} {text}")


ERR = {"ValueError": ValueError, "TypeError": TypeError, "RuntimeError": RuntimeError, "KeyError": KeyError, "NoteErr": NoteErr,
       "StopIteration": StopIteration, "GeneratorExit": GeneratorExit}


class State:
    def __init__(self, case):
        self.kinds, self.tape, self.log, self.objs, self.ids = case["objs"], list(case["tape"]), [], {}, {}
        for i in range(len(self.kinds)):
            self.obj(10 + i)
        for i, (k, *v) in enumerate(self.kinds):
            o = self.objs[10 + i]
            if k in ("list", "slist"):
                list.extend(o, [self.obj(x) for x in v[0]])
            elif k == "dict":
                for a, b in v[0]:
                    o[self.obj(a)] = self.obj(b)
            elif k in ("sdict", "sit"):
                o._l = [self.obj(x) for x in v[0]]

    def obj(self, j):
        if isinstance(j, str):
            return j
        if j in CONST:
            return CONST[j]
        if j == 8:
            return self.default
        if j not in self.objs:
            k, *v = self.kinds[j - 10]
            o = {"int": lambda: int(str(v[0])), "flt": lambda: float(v[0]), "sflt": lambda: SFloat(1.5),
                 "strsub": lambda: SStr(v[0]), "list": list, "dict": dict, "slist": SList, "sdict": SDict, "plain": Plain,
                 "cprop": CProp, "sit": SIter, "tuple": lambda: tuple(self.obj(x) for x in v[0])}[k]()
            self.objs[j] = o
            self.ids[id(o)] = j
            if k in ("slist", "sdict", "plain", "cprop", "sit", "sflt", "strsub"):
                o._st, o._r = self, j
        return self.objs[j]

    def name(self, o):
        if id(o) in self.ids:
            return str(self.ids[id(o)])
        if type(o) is str:
            return f"'{o}'"
        if o is None or o is True or o is False or type(o) is float:
            return repr(o)
        if o == self.default:
            return "8"
        raise AssertionError(type(o))

    def call(self, line, default=None):
        """The scripted outcome; `default` when the tape gives none."""
        self.log.append(line)
        if not self.tape:
            return default
        cmds, (k, *v) = self.tape.pop(0)
        for c, r, *a in cmds:
            o = self.objs.get(r)
            if c == "append" and type(o) is list:
                o.append(self.obj(a[0]))
            if c == "setitem" and type(o) is dict:
                o[a[0]] = self.obj(a[1])
        if k == "d":
            return default
        if k == "o":
            return self.obj(v[0])
        raise ERR[k](*(() if k in ("StopIteration", "GeneratorExit") else v))

    def text(self, line, default):
        o = self.call(line, default)
        return o if type(o) in TEXTS else default

    def text_or_none(self, line, default):
        """For `+` and `*`: None, too, so that newline_indent can be None with an indent."""
        o = self.call(line, default)
        return o if o is None or type(o) in TEXTS else default

    def default(self, o):
        return self.call(f"default {self.name(o)}", "d")


class SFloat(float):
    def __ne__(self, o):
        return self._st.call(f"ne {self._r}", False)

    def __eq__(self, o):
        return self._st.call(f"eq {self._r} {self._st.name(o)}", False)

    def __repr__(self):
        return scripted_repr(self)

    def __hash__(self):
        return id(self)


def scripted_repr(self):
    r = self._st.call(f"repr {self._r}")
    return r if type(r) is str else f"<{self._r}>"


class SStr(str):
    __repr__ = scripted_repr


def scripted_bool(self, d):
    r = self._st.call(f"bool {self._r}", d)
    return r if type(r) is bool else d


class Next:
    def __init__(self, st, r, l):
        self.st, self.r, self.l = st, r, list(l)

    def __iter__(self):
        return self

    def __next__(self):
        end = object()
        x = self.st.call(f"next {self.r}", end)
        if x is not end:
            return x
        if not self.l:
            raise StopIteration
        return self.l.pop(0)


class SList(list):
    def __bool__(self):
        return scripted_bool(self, len(self) > 0)

    def __iter__(self):
        self._st.call(f"iter {self._r}")
        return Next(self._st, self._r, list.__getitem__(self, slice(None)))


class SDict(dict):
    def __bool__(self):
        return scripted_bool(self, len(self._l) > 0)

    def items(self):
        self._st.call(f"items {self._r}")
        return list(self._l)


class Plain:
    def __bool__(self):
        return scripted_bool(self, True)

    def __add__(self, o):
        return self._st.text_or_none(f"add {self._r} {self._st.name(o)}", "+")

    def __radd__(self, o):
        return self._st.text_or_none(f"radd {self._r} {self._st.name(o)}", "+")

    def __mul__(self, n):
        return self._st.text_or_none(f"mul {self._r} {n}", "*")

    __repr__ = scripted_repr


TEXTS = (str, SStr, Plain)


class Cls:
    def __init__(self, st, r):
        self.st, self.r = st, r

    @property
    def __name__(self):
        n = self.st.call(f"name {self.r}")
        return n if type(n) is str else "N"


class CProp:
    @property
    def __class__(self):
        self._st.call(f"class {self._r}")
        return Cls(self._st, self._r)

    __repr__ = scripted_repr


class SIter:
    def __init__(self):
        pass

    __repr__ = scripted_repr

    def __iter__(self):
        self._st.call(f"iter {self._r}")
        return Next(self._st, self._r, self._l)


class Self(je.JSONEncoder):
    def __init__(self):
        pass

    def __setattr__(self, n, v):
        ST[0].call(f"set {n} {ST[0].name(v)}")
        self.__dict__[n] = v

    def __getattribute__(self, n):
        if n not in NAMES or not ST:
            return super().__getattribute__(n)
        v = self.__dict__[n]
        r = ST[0].call(f"get {n}", v)
        if n in ("check_circular", "default") or n.endswith("separator") and type(r) not in TEXTS:
            return v
        if n == "indent" and not all(x is None or type(x) in TEXTS for x in (r, v)):
            return v
        return r


class Over(Self):
    def iterencode(self, o, _one_shot=False):
        assert _one_shot is True
        return ST[0].call(f"iterencode {ST[0].name(o)}", "ab")


ST = []


def my_sorted(x):
    x = list(x)
    if any(type(p) is not tuple or len(p) != 2 or type(p[0]) is not str for p in x) or len({p[0] for p in x}) != len(x):
        raise TypeError("unsortable")
    return [tuple([*p]) for p in sorted(x, key=lambda p: p[0])]


def outcome(f):
    try:
        return {"ok": f()}
    except (Exception, GeneratorExit) as e:
        stop = isinstance(e, (StopIteration, GeneratorExit))
        return {"exc": type(e).__name__, "msg": "" if stop else str(e.args[0]), "notes": list(getattr(e, "__notes__", []))}


def drive(st, gen):
    step = lambda: next(gen)
    while True:
        try:
            chunk = step()
        except StopIteration:
            return None
        try:
            st.call(f"yield {st.name(chunk)}")
        except GeneratorExit:
            gen.close()
            raise
        except BaseException as e:
            step = lambda e=e: gen.throw(e)
        else:
            step = lambda: next(gen)


def run(c):
    st = State(c)
    NoteErr.st = st
    ST[:] = [st]
    a = [st.obj(x) for x in c["args"]]
    op = c["op"]
    self = (Over if op == "encode" else Self)()
    if op != "init":
        self.__dict__.update(zip(NAMES, a))
    saved = je.c_make_encoder
    je.sorted = my_sorted

    def make_c(markers, default, encoder, *rest):
        assert markers in (None, {}) and encoder in (je.encode_basestring, je.encode_basestring_ascii)
        ascii = str(encoder is je.encode_basestring_ascii).lower()
        st.call(" ".join(["makeC", str(markers is not None).lower(), st.name(default), ascii, *map(st.name, rest)]))

        def enc(o, level):
            assert level == 0
            return st.call(f"callC {st.name(o)}", "c")
        return enc

    je.c_make_encoder = make_c if c["hasC"] else None
    try:
        if op == "init":
            names = [*NAMES[:6], "separators", "default"]
            out = outcome(lambda: je.JSONEncoder.__init__(self, **dict(zip(names, a))))
        elif op == "default":
            out = outcome(lambda: st.name(je.JSONEncoder.default(self, a[9])))
        elif op == "encode":
            out = outcome(lambda: st.name(je.JSONEncoder.encode(self, a[9])))
        elif op == "iter":
            box = []
            out = outcome(lambda: box.append(je.JSONEncoder.iterencode(self, a[9], a[10])))
            if box and type(box[0]).__name__ == "generator":
                out = ["gen", outcome(lambda: drive(st, box[0]))]
            elif box:
                out = ["obj", st.name(box[0])]
        else:
            enc = lambda o: st.text(f"encoder {st.name(o)}", f"<{st.name(o)}>")
            fl = lambda o: st.text(f"floatstr {st.name(o)}", "F")
            make = je._make_iterencode({} if a[2] is True else None, st.default, enc, a[5], fl, a[7], a[6], a[4], a[0], False)
            out = outcome(lambda: drive(st, make(a[9], c["level"])))
    finally:
        je.c_make_encoder = saved
        del je.sorted
    d = self.__dict__
    ST.clear()
    return {"ok": [out, st.log, [st.name(d[n]) if n in d else "-" for n in NAMES]]}


def gen(rng):
    wild = rng.choice([0, 0.05, 0.15, 0.4])
    cyclic = rng.random() < 0.6
    objs = []
    n = rng.randint(3, 12)
    simple = lambda: rng.choice(["", "a", "b", "cd", "é\"", 0, 1, 2])

    def ref(i):
        return rng.randint(10 + i + 1, 9 + n) if i + 1 < n and rng.random() < 0.75 else simple()

    def key(i):
        return rng.choice(["a", "b", "c", "é"]) if rng.random() < 0.6 else ref(i)

    kinds = ["int", "flt", "sflt", "strsub", "list", "list", "list", "tuple", "dict", "dict", "dict", "slist", "sdict", "plain",
             "cprop", "sit"]
    for i in range(n):
        k = rng.choice(kinds)
        vals = lambda: [ref(i) for _ in range(rng.choice([0, 1, 2, 2, 3]))]
        if k == "int":
            objs.append([k, rng.choice([0, 3, -7, 12, 2**70]) + i * 100 * (i > 0)])
        elif k == "flt":
            objs.append([k, rng.choice(["1.5", "nan", "inf", "-inf", "-2.25"])])
        elif k == "strsub":
            objs.append([k, rng.choice(["", "s", "xy"]) + chr(65 + i) * rng.randint(0, 1)])
        elif k in ("list", "tuple", "slist", "sit"):
            objs.append([k, vals()])
            if objs[-1] == ["tuple", []]:  # one object for all of them
                objs[-1] = ["list", []]
        elif k == "sdict":
            objs.append([k, vals()])
        elif k == "dict":
            objs.append([k, []])
        else:
            objs.append([k])
    # Pairs of an sdict, and the keys of a dict, which have to be hashable and different.
    for i in range(n):
        if objs[i][0] == "sdict" and rng.random() < 0.8:
            objs[i][1] = []
            for _ in range(rng.randint(0, 3)):
                objs.append(["tuple", [key(i), ref(i)]])
                objs[i][1].append(9 + len(objs))
        if objs[i][0] == "dict":
            seen, l = set(), []
            for _ in range(rng.choice([0, 1, 2, 2, 3])):
                a = key(i)
                kind = objs[a - 10] if type(a) is int and a >= 10 else None
                if kind and kind[0] not in ("int", "flt", "sflt", "strsub", "plain", "cprop", "sit"):
                    continue
                h = ("k", kind[1]) if kind and kind[0] in ("strsub",) else ("k", a) if type(a) is str else (
                    ("n", int(kind[1])) if kind and kind[0] == "int" else ("r", a))
                if h not in seen:
                    seen.add(h)
                    l.append([a, ref(i)])
            objs[i][1] = l
    total = len(objs)
    # Cycles that no code makes.
    if cyclic and rng.random() < 0.3:
        for o in objs:
            if o[0] == "list" and rng.random() < 0.5:
                o[1].append(rng.randint(10, 9 + n))
    any_obj = lambda: rng.randint(10, 9 + n) if cyclic and rng.random() < 0.7 else rng.choice(["", "x", "yz", 0, 1, 2])
    count = [0]

    def outcome_():
        cmds = []
        if cyclic and rng.random() < wild:
            for _ in range(rng.randint(1, 2)):
                r = rng.randint(10, 9 + n)
                cmds.append(["append", r, any_obj()] if rng.random() < 0.6 else ["setitem", r, rng.choice(["zz", "zy"]), any_obj()])
        u = rng.random()
        if u > wild:
            return [cmds, ["d"]]
        if u > wild * 0.35:
            return [cmds, ["o", any_obj()]]
        count[0] += 1
        return [cmds, [rng.choice(["ValueError", "TypeError", "NoteErr", "NoteErr", "StopIteration", "GeneratorExit"]), f"m{count[0]}"]]

    op = rng.choice(["init", "default", "encode", "encode", "iter", "iter", "iter", "iter", "make", "make", "make"])
    b = lambda p: 1 if rng.random() < p else 2
    texty = [i + 10 for i in range(n) if objs[i][0] in ("strsub", "plain")]
    text = lambda *xs: rng.choice(texty) if texty and rng.random() < 0.15 else rng.choice(xs)
    odd = lambda x: rng.randint(10, 9 + n) if rng.random() < 0.1 else x
    if op == "init":
        args = [any_obj() if rng.random() < 0.5 else rng.choice([0, 1, 2]) for _ in range(8)]
        args[5] = rng.choice([0, 0, args[5]])
        args[6] = 0 if rng.random() < 0.3 else rng.randint(10, 9 + n)
        if rng.random() < 0.3:
            objs.append([rng.choice(["tuple", "list"]), [",", ":"]])
            args[6] = 9 + len(objs)
    else:
        indent = 0 if rng.random() < 0.5 else text("", " ", "\t")
        if op == "iter" and indent != 0 and rng.random() < 0.5:
            indent = rng.choice([rng.randint(10, 9 + n), 1, 2])
            if indent >= 10 and objs[indent - 10][0] == "int" and objs[indent - 10][1] > 2**60:
                indent = 1
        args = [odd(b(0.5)), odd(b(0.5)), 1 if cyclic else 2, odd(b(0.5)), odd(b(0.3)), indent, text(", ", ","), text(": ", ":"), 8,
                rng.choice([10, 10, 10, 11, 12, any_obj()]), odd(b(0.4))]
    tape = [outcome_() for _ in range(rng.choice([0, 10, 40]))]
    if op == "make" and rng.random() < 0.35:
        # An indent whose `*` and `+` are scripted: '{', then _indent * level, '\n' + that, and the separator + that.
        objs += [["plain"], ["plain"], ["dict", [[k, rng.choice([0, 1, "a", "", any_obj()])] for k in "ab"[:rng.randint(1, 2)]]]]
        p, q = 7 + len(objs), 8 + len(objs)
        args[5], args[6] = p, rng.choice([q, q, args[6]])
        root = rng.random()
        if root < 0.8:
            args[9] = 9 + len(objs)
        plus = rng.choice([0, 0, 0, "", "n", p])
        sep = rng.choice([0, "s", "s", q])
        tape[:0] = [[[], ["d"]]] * (root < 0.8) + [[[], ["o", rng.choice([p, p, q, 0])]], [[], ["o", plus]], [[], ["o", sep]]]
    elif op == "make" and rng.random() < 0.3:
        # An item whose value fails: add_note is looked up, then the key's repr is made, then the note is added.
        objs += [["strsub", "k"], ["plain"], ["dict", [[8 + len(objs) + 2, 8 + len(objs) + 3]]]]
        args[4], args[5], args[9] = 2, 0, 9 + len(objs)
        some = lambda: rng.choice([["d"], ["d"], ["d"], ["o", "t"], ["ValueError", f"n{rng.randint(0, 9)}"], ["NoteErr", "n"], ["GeneratorExit", ""]])
        err = rng.choice([["NoteErr", "m"], ["NoteErr", "m"], ["NoteErr", "m"], ["ValueError", "m"], ["GeneratorExit", ""], ["StopIteration", ""]])
        tape[:0] = [[[], ["d"]]] * 4 + [[[], err], [[], some()], [[], some()], [[], some()]]
    return {"mod": "json", "fn": "enceff", "op": op, "objs": objs, "args": args, "hasC": rng.random() < 0.7,
            "level": rng.choice([0, 0, 1, 2]), "tape": tape}
