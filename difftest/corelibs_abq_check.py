"""Programs of their own, for difftest/corelibs_abq.py: classes of abc.ABCMeta in python3 itself, with its module _abc. It ends with the line that the difftest waits for."""

import _abc
import abc
import collections.abc
import gc
import weakref


def same(a, b):
    assert a == b, (a, b)


def raises(f, *a):
    try:
        f(*a)
    except BaseException as e:
        return type(e).__name__, str(e)
    raise AssertionError("no exception")


assert abc.ABCMeta.__module__ == "abc" and abc._abc_register is _abc._abc_register
names = lambda s: sorted(r().__name__ for r in s)


def dump(c):
    r, k, n, v = _abc._get_dump(c)
    return names(r), names(k), names(n), v


def registration():
    class A(metaclass=abc.ABCMeta):
        pass

    class B:
        pass

    class C(B):
        pass

    t = abc.get_cache_token()
    same(dump(A), ([], [], [], t))
    same(issubclass(C, A), False)
    same(dump(A), ([], [], ["C"], t))
    assert A.register(B) is B
    same(abc.get_cache_token(), t + 1)
    # the negative cache stays until the next question
    # and the question of register() itself is in it
    same(dump(A), (["B"], [], ["B", "C"], t))
    same(issubclass(C, A), True)
    same(dump(A), (["B"], ["C"], [], t + 1))
    # a class that is registered itself is not kept in the cache
    same(issubclass(B, A), True)
    same(dump(A), (["B"], ["C"], [], t + 1))
    # what is already so changes nothing, and the same class again neither
    assert A.register(B) is B and A.register(C) is C and A.register(A) is A
    same(abc.get_cache_token(), t + 1)
    same(raises(A.register, 5), ("TypeError", "Can only register classes"))

    class D(A):
        pass

    same(raises(D.register, A), ("RuntimeError", "Refusing to create an inheritance cycle"))
    _abc._reset_caches(A)
    same(dump(A)[1:3], ([], []))
    _abc._reset_registry(A)
    same(dump(A)[0], [])


def hooks():
    class M(abc.ABCMeta):
        pass

    answer = None

    class A(metaclass=M):
        @classmethod
        def __subclasshook__(cls, c):
            if isinstance(answer, BaseException):
                raise answer
            return answer

    text = "__subclasshook__ must return either False, True, or NotImplemented"
    for answer in (None, 1, 0, "True", []):
        same(raises(issubclass, int, A), ("AssertionError", text))
    answer = ValueError("v")
    same(raises(issubclass, int, A), ("ValueError", "v"))
    same(dump(A)[1:3], ([], []))
    answer = True
    same(issubclass(int, A), True)
    answer = False
    # the caches are asked first
    same((issubclass(int, A), issubclass(str, A)), (True, False))
    answer = True
    same(issubclass(str, A), False)
    same(dump(A)[1:3], (["int"], ["str"]))

    class E(A):
        pass

    # False of the hook is stronger than real inheritance
    _abc._reset_caches(A)
    answer = False
    same(issubclass(E, A), False)


def order():
    told = []

    class Meta(type):
        def __subclasscheck__(cls, c):
            told.append(cls.__name__)
            return cls.__name__ == "Yes" and c is int

    class A(metaclass=abc.ABCMeta):
        pass

    class No(metaclass=Meta):
        pass

    class Yes(metaclass=Meta):
        pass

    class S(A):
        @classmethod
        def __subclasshook__(cls, c):
            told.append("S")
            return NotImplemented

    A.register(No)
    A.register(Yes)
    told.clear()
    same(issubclass(int, A), True)
    assert told in (["Yes"], ["No", "Yes"]), told

    class B(metaclass=abc.ABCMeta):
        pass

    class T(B):
        __subclasshook__ = S.__subclasshook__

    told.clear()
    B.register(No)
    told.clear()
    same(issubclass(int, B), False)
    same(told, ["No", "S"])
    # a subclass that says yes is enough
    T.register(int)
    same(issubclass(bool, B), True)

    class F(metaclass=abc.ABCMeta):
        __subclasses__ = lambda: ()

    same(raises(issubclass, int, F), ("TypeError", "__subclasses__() must return a list"))
    same(raises(issubclass, 5, F), ("TypeError", "issubclass() arg 1 must be a class"))
    same(raises(_abc._abc_subclasscheck, int, int), ("AttributeError", "type object 'int' has no attribute '_abc_impl'"))
    F._abc_impl = 5
    same(raises(issubclass, int, F), ("TypeError", "_abc_impl is set to a wrong type"))
    same(raises(isinstance, 5, F), ("TypeError", "_abc_impl is set to a wrong type"))


def instances():
    asked = []

    class M(abc.ABCMeta):
        def __subclasscheck__(cls, c):
            asked.append(c.__name__)
            return answers.pop(0)

    class A(metaclass=M):
        pass

    class X:
        pass

    class L:
        __class__ = X

    for answers, x, r, q in (([5], X(), 5, ["X"]), ([[]], X(), [], ["X"]), (["a"], L(), "a", ["X"]), ([0, 7], L(), 7, ["X", "L"]), ([[], None], L(), None, ["X", "L"])):
        asked.clear()
        same((_abc._abc_instancecheck(A, x), asked), (r, q))

    class N:
        @property
        def __class__(self):
            raise AttributeError

    asked.clear()
    answers = [True]
    same((_abc._abc_instancecheck(A, N()), asked), (True, ["N"]))

    class R:
        @property
        def __class__(self):
            raise KeyError("k")

    same(raises(_abc._abc_instancecheck, A, R()), ("KeyError", "'k'"))

    class U:
        # no weak reference can be made to an int, and __class__ can be one
        __class__ = 5

    same(raises(_abc._abc_instancecheck, collections.abc.Sized, U()), ("TypeError", "issubclass() arg 1 must be a class"))


def abstracts():
    class A(metaclass=abc.ABCMeta):
        @abc.abstractmethod
        def f(self):
            pass

        @property
        @abc.abstractmethod
        def g(self):
            pass

        def h(self):
            pass

    same(A.__abstractmethods__, frozenset("fg"))

    class B(A):
        f = 5
        # a name of a base that is not a method
    same(B.__abstractmethods__, frozenset("g"))
    del A.g
    abc.update_abstractmethods(A)

    class C(A):
        pass

    same(C.__abstractmethods__, frozenset("f"))

    class Bad:
        @property
        def __isabstractmethod__(self):
            raise ZeroDivisionError("z")

    same(raises(lambda: abc.ABCMeta("D", (), {"x": Bad()})), ("ZeroDivisionError", "z"))

    class Items:
        def __init__(self, v):
            self.v = v

        def items(self):
            return self.v

    class Fake:
        __bases__ = ()

        def __init__(self, v):
            self.v = v

        def __getattribute__(self, k):
            return Items(object.__getattribute__(self, "v")) if k == "__dict__" else object.__getattribute__(self, k)

    same(raises(_abc._abc_init, Fake([5])), ("TypeError", "items() returned non-iterable"))
    same(raises(_abc._abc_init, Fake([(1, 2, 3)])), ("TypeError", "items() returned item which size is not 2"))
    f = Fake([[1, abc.abstractmethod(lambda: 0)]])
    same((_abc._abc_init(f), object.__getattribute__(f, "__abstractmethods__")), (None, frozenset([1])))
    f = Fake([])
    f.__bases__ = []
    same(raises(_abc._abc_init, f), ("TypeError", "__bases__ is not tuple"))


def flags():
    SEQ, MAP = 1 << 5, 1 << 6

    def made(v):
        return abc.ABCMeta("C", (), {"__abc_tpflags__": v})

    for v, on in ((SEQ, SEQ), (MAP, MAP), (0, 0), (SEQ | 1, SEQ), (-1 - MAP, SEQ), (True, 0), (5.5, 0), (None, 0)):
        c = made(v)
        same((c.__flags__ & (SEQ | MAP), "__abc_tpflags__" in c.__dict__), (on, False))
    both = ("TypeError", "__abc_tpflags__ cannot be both Py_TPFLAGS_SEQUENCE and Py_TPFLAGS_MAPPING")
    same(raises(made, SEQ | MAP), both)
    same(raises(made, -1), both)
    same(raises(made, 2**63)[0], "OverflowError")

    class X:
        pass

    class Y(X):
        pass

    made(SEQ).register(X)
    same((X.__flags__ & (SEQ | MAP), Y.__flags__ & (SEQ | MAP)), (SEQ, SEQ))
    collections.abc.Mapping.register(X)
    same((X.__flags__ & (SEQ | MAP), Y.__flags__ & (SEQ | MAP)), (MAP, MAP))
    # a class that has these flags already: its subclasses are not visited

    class P:
        pass

    class Q(P):
        pass

    made(SEQ).register(P)
    collections.abc.Mapping.register(Q)
    made(SEQ).register(P)
    same((P.__flags__ & (SEQ | MAP), Q.__flags__ & (SEQ | MAP)), (SEQ, MAP))

    # an immutable class keeps its flags, and its subclasses are not visited
    class Z(complex):
        pass

    made(SEQ).register(complex)
    same((complex.__flags__ & (SEQ | MAP), Z.__flags__ & (SEQ | MAP)), (0, 0))
    same([c.__flags__ & (SEQ | MAP) for c in (str, bytes, bytearray, int, list, dict)], [0, 0, 0, 0, SEQ, MAP])
    made(SEQ).register(Z)
    same(Z.__flags__ & (SEQ | MAP), SEQ)


def dead():
    class A(metaclass=abc.ABCMeta):
        pass

    class B:
        pass

    class C:
        pass

    A.register(B)
    issubclass(C, A)
    w = weakref.ref(B), weakref.ref(C)
    same((len(_abc._get_dump(A)[0]), len(_abc._get_dump(A)[2])), (1, 1))
    del B, C
    gc.collect()
    same([r() for r in w], [None, None])
    # a reference that dies leaves the set
    same((len(_abc._get_dump(A)[0]), len(_abc._get_dump(A)[2])), (0, 0))
    same(issubclass(int, A), False)


registration()
hooks()
order()
instances()
abstracts()
flags()
dead()
print("the classes are checked")
