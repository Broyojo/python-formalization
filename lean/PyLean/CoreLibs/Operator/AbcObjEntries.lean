import PyLean.Registry
import PyLean.CoreLibs.Operator.AbcObjWrong

/-! Registry entries of Lib/abc.py: the bodies over arbitrary objects, with those of Modules/_abc.c (AbcObj*.lean). -/

namespace PyLean.CoreLibs.Operator.AbcObj

open PyLean PyLean.Registry PyLean.CoreLibs.Functools.Eff

/-- A method of `ABCMeta` is a call of this `_abc` function with its two arguments in this order: whatever it does,
returns or raises is what the method does, returns or raises. -/
def PassesTo (F g : ∀ {σ : Type}, AbcFns σ → Ref → Ref → AM σ Ref) : Prop :=
  ∀ (σ : Type) (A : AbcFns σ) (a b : Ref) (s : St σ), F A a b s = g A a b s

/-- `ABCMeta.__new__` over any `_abc_init`, and what the real one does. -/
def NewBody : Prop := NewIs @metaNew ∧ InitIs @cInit
theorem newBody_proven : NewBody := ⟨new_is, init_is⟩

def RegisterBody : Prop :=
  PassesTo @metaRegister @AbcFns.register ∧ RegisterIs (fun {_} W fuel cls c => metaRegister (cFns W fuel) cls c)
theorem registerBody_proven : RegisterBody := ⟨fun _ _ _ _ _ => rfl, register_is⟩

def InstancecheckBody : Prop :=
  PassesTo @metaInstancecheck @AbcFns.instancecheck ∧ InstancecheckIs (fun {_} W cls x => metaInstancecheck (cFns W 0) cls x)
theorem instancecheckBody_proven : InstancecheckBody := ⟨fun _ _ _ _ _ => rfl, instancecheck_is⟩

/-- The `bool` object of an answer. -/
def asObject {σ : Type} (W : AWorld σ) : Py Bool × St σ → Py Ref × St σ
  | (.ok b, s) => (.ok (W.bool b), s)
  | (.error e, s) => (.error e, s)

def SubclasscheckBody : Prop :=
  PassesTo @metaSubclasscheck @AbcFns.subclasscheck ∧ SubclasscheckIs @abcSubclasscheck ∧
  ∀ (σ : Type) (W : AWorld σ) (fuel : Nat) (cls c : Ref) (s : St σ),
    metaSubclasscheck (cFns W fuel) cls c s = asObject W (abcSubclasscheck W fuel cls c s)
theorem subclasscheckBody_proven : SubclasscheckBody := by
  refine ⟨fun _ _ _ _ _ => rfl, subclasscheck_is, fun σ W fuel cls c s => ?_⟩
  show (abcSubclasscheck W fuel cls c >>= fun b => pure (W.bool b)) s = _
  rw [bind_run]
  rcases abcSubclasscheck W fuel cls c s with ⟨_ | _, _⟩ <;> rfl

def DumpBody : Prop := DumpIs @dumpRegistry ∧ GetDumpIs @cGetDump
theorem dumpBody_proven : DumpBody := ⟨dump_is, getDump_is⟩

def UpdateBody : Prop := UpdateIs @updateAbstractmethods
theorem updateBody_proven : UpdateBody := update_is

/-- The two arguments the other way round. -/
theorem wrongPasses : ¬PassesTo (fun {_} A a b => A.register b a) @AbcFns.register ∧
    ¬PassesTo (fun {_} A a b => A.subclasscheck a b) @AbcFns.instancecheck ∧
    ¬PassesTo (fun {_} A a b => do let _ ← A.register a b; pure b) @AbcFns.register := by
  let A : AbcFns Unit := ⟨pure, fun a _ => pure a, fun _ _ => pure 1, fun _ _ => pure 2, pure, pure 0⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg Prod.fst (h Unit A 0 1 ((), {}))) (by decide)
  · exact absurd (congrArg Prod.fst (h Unit A 0 1 ((), {}))) (by decide)
  · exact absurd (congrArg Prod.fst (h Unit A 0 1 ((), {}))) (by decide)

def scope : String := "AbcObj.lean, AbcObjSpec.lean, AbcObjProof.lean, AbcObjWrong.lean. Every object is an identity, and every operation on one (attribute read or store, call, bool, iter, next, issubclass, weak reference, lookup in a set) is any function of the whole state: it can raise any exception, change anything, the registries, caches, counter and flags included, and answer differently the next time. No step is assumed to succeed. A loop has fuel, any number. x_unique proves that the statement fixes the function. Not modelled: MemoryError, other threads, __context__. Difftest: corelibs_abc_diff.py."

def abcObjEntries : List Entry := [
  { id := "corelibs-abc-new-any", pyFile := "Lib/abc.py"
    pyFns := ["ABCMeta.__new__", "_abc__abc_init", "compute_abstract_methods", "abc_data_new"]
    statement := "ABCMeta.__new__(mcls, name, bases, namespace, **kwargs), for every object and state: super().__new__ gets the five arguments as they were given, _abc_init gets the class it made, and the result is that class, whatever _abc_init returned; an exception of either goes out. _abc_init(cls): a new frozenset; for each item of cls.__dict__, in order, which must be a pair, the key is added when __isabstractmethod__ of the value is true; then for each base in cls.__bases__, which must be a tuple, that has __abstractmethods__, each name in it that cls has and whose value on cls is abstract is added; only then is the set stored as cls.__abstractmethods__. Then a new _abc_data without registry or caches, with the counter of that moment as its version, is stored as cls._abc_impl. Then __abc_tpflags__ leaves the namespace of the class: an exact int gives its SEQUENCE or MAPPING flag, both are a TypeError, one that is no C long is an OverflowError, and anything else is dropped. The first exception of any step goes out and nothing runs after it."
    source := "Lib/abc.py:105-108; Modules/_abc.c:124-143, :362-482, :497-544; docs of abc", status := .proven
    prop := ``NewBody, thm := some ``newBody_proven
    notes := scope ++ " super().__new__ is any operation: type.__new__ or that of another metaclass. Wrong functions refuted: the keywords dropped, no _abc_init, its exception swallowed, its result returned; the version 0, the bases not looked at, both flags let through, an exception of a test swallowed, __abc_tpflags__ not taken." },
  { id := "corelibs-abc-register-any", pyFile := "Lib/abc.py"
    pyFns := ["ABCMeta.register", "_abc__abc_register_impl", "_add_to_weak_set", "_get_impl"]
    statement := "ABCMeta.register(cls, subclass) is _abc_register(cls, subclass), whatever that does. The real one, for every object and state, ABCs included: a subclass that is no type is TypeError('Can only register classes'); then issubclass(subclass, cls) is asked, and if it is true the result is subclass and nothing changes; then issubclass(cls, subclass), and if that is true it is RuntimeError('Refusing to create an inheritance cycle'); then cls._abc_impl is read, a TypeError when it is no _abc_data; subclass goes into its registry, once; the counter goes up by one modulo 2**64; when cls is a type with the SEQUENCE or MAPPING flag, subclass and its subclasses get it; and the result is subclass. An exception of any step goes out, and nothing runs after it."
    source := "Lib/abc.py:110-115; Modules/_abc.c:165-178, :223-257, :558-607; docs of register", status := .proven
    prop := ``RegisterBody, thm := some ``registerBody_proven
    notes := scope ++ " Wrong functions refuted: the cycle tested first, not tested, the counter not moved, the flags not copied, an exception of the first question taken for a no, cls returned, the arguments swapped." },
  { id := "corelibs-abc-register-then-check", pyFile := "Lib/abc.py"
    pyFns := ["ABCMeta.register", "ABCMeta.__subclasscheck__"]
    statement := "After a register(cls, c) that did register c (both issubclass questions were false), c is in the registry, the counter is one higher, and _abc_subclasscheck(cls, c) is true, also when an earlier check had put c in the negative cache, for every __subclasshook__ that returns NotImplemented."
    source := "docs of register", status := .proven
    prop := ``RegisterThenCheck, thm := some ``registerThenCheck_proven
    notes := "AbcObjLaws.lean. Hypotheses: c hashes and compares by identity and has weak references (the scope limit of AGENTS.md for metaclasses); cls._abc_impl always gives the same _abc_data; its version is not ahead of the counter; fewer than 2**64 - 1 registrations." },
  { id := "corelibs-abc-register-flags", pyFile := "Lib/abc.py"
    pyFns := ["ABCMeta.register"]
    statement := "The copy of the collection flags in register (_PyType_SetFlagsRecursive), when it ends: every class keeps its flags, or is subclass or a subclass of it, through types that are not immutable, and has exactly the flag of cls; subclass has it unless it is immutable; and when subclass did not have it before, so have its direct subclasses that are not immutable."
    source := "Modules/_abc.c:596-605; Objects/typeobject.c:6531-6576", status := .proven
    prop := ``SpreadFlags, thm := some ``spreadFlags_proven
    notes := "AbcObjLaws.lean. spreadFlags is the function that corelibs-abc-register-any names. It stops at a class that has the flag already, as the C code does." },
  { id := "corelibs-abc-instancecheck-any", pyFile := "Lib/abc.py"
    pyFns := ["ABCMeta.__instancecheck__", "_abc__abc_instancecheck_impl", "_in_weak_set", "_get_impl"]
    statement := "ABCMeta.__instancecheck__(cls, instance) is _abc_instancecheck(cls, instance), whatever that does. The real one, for every object and state: cls._abc_impl; then c = instance.__class__, or type(instance) when that is an AttributeError; True when c is in the cache. When c is type(instance): False when the version is the counter and c is in the negative cache, and otherwise what cls.__subclasscheck__(c) returns, of any type. When it is not: r = cls.__subclasscheck__(c) is returned when it is true, and otherwise what cls.__subclasscheck__(t) returns, where t was type(instance) before the first call. An exception of any step, the truth test of r included, goes out, and nothing runs after it. A lookup in a set that is empty does not touch c, and a c without weak references is in no set."
    source := "Lib/abc.py:117-119; Modules/_abc.c:165-201, :622-696", status := .proven
    prop := ``InstancecheckBody, thm := some ``instancecheckBody_proven
    notes := scope ++ " Wrong functions refuted: an exception of the first check swallowed and the type checked, bool(r) returned, only __class__ checked, an old negative cache believed, _abc_subclasscheck called instead." },
  { id := "corelibs-abc-subclasscheck-any", pyFile := "Lib/abc.py"
    pyFns := ["ABCMeta.__subclasscheck__", "_abc__abc_subclasscheck_impl", "subclasscheck_check_registry", "_in_weak_set", "_add_to_weak_set", "_get_impl"]
    statement := "ABCMeta.__subclasscheck__(cls, subclass) is _abc_subclasscheck(cls, subclass), whatever that does. The real one, for every object and state: a subclass that is no type is TypeError('issubclass() arg 1 must be a class'). True when it is in the cache. A negative cache whose version is behind the counter is emptied and gets the counter as its version; in one that is not, a subclass gives False. Then cls.__subclasshook__(subclass): True is cached, False goes into the negative cache, and anything but NotImplemented is AssertionError('__subclasshook__ must return either False, True, or NotImplemented'). Then True, cached, when cls is in the MRO of subclass; True, not cached, when subclass is in the registry; then issubclass(subclass, r) for each r in a copy of the registry that is still alive, until one is true, which is cached; then cls.__subclasses__(), a TypeError when it is no list, and issubclass(subclass, s) for each s in it, until one is true, which is cached; the list is read as it is at each step. When none is, False goes into the negative cache. An exception of any step goes out, nothing runs after it and nothing is cached."
    source := "Lib/abc.py:121-123; Modules/_abc.c:165-257, :717-853, :857-919; docs of __subclasshook__", status := .proven
    prop := ``SubclasscheckBody, thm := some ``subclasscheckBody_proven
    notes := scope ++ " The order of the copy of the registry is any permutation. Wrong functions refuted: only the first registered class or only the first subclass asked, a registered class itself cached, an exception of a registered class taken for a no, None taken for NotImplemented, the old negative cache not emptied, always False." },
  { id := "corelibs-abc-dump-any", pyFile := "Lib/abc.py"
    pyFns := ["ABCMeta._dump_registry", "_abc__get_dump"]
    statement := "cls._dump_registry(file), for every object and state, prints six lines with print(line, file=file), each made and printed before the next is looked at: 'Class: M.Q' of cls.__module__ and cls.__qualname__; 'Inv. counter: N' of get_cache_token(); then _get_dump(cls) is called and unpacked into four values, and '_abc_registry: ', '_abc_cache: ', '_abc_negative_cache: ' and '_abc_negative_cache_version: ' come with the repr of each, in this order. The result is None. An exception of any step goes out with the lines before it printed. The real _get_dump gives copies of the registry, the cache and the negative cache of cls._abc_impl, and the version."
    source := "Lib/abc.py:125-135; Modules/_abc.c:341-358", status := .proven
    prop := ``DumpBody, thm := some ``dumpBody_proven
    notes := scope ++ " An f-string is the list of its parts; print, get_cache_token and _get_dump are any function in the first part. Wrong functions refuted: file not given to print, the caches swapped, the counter read before the first line, an exception of print swallowed; an empty dump, the counter instead of the version." },
  { id := "corelibs-abc-update-any", pyFile := "Lib/abc.py", pyFns := ["update_abstractmethods"]
    statement := "update_abstractmethods(cls), for every object and state. When reading cls.__abstractmethods__ is an AttributeError the result is cls and nothing else is done. Otherwise a new set gets, for each class that cls.__bases__ iterates over and each name that its __abstractmethods__ iterates over, if it has one, the name when __isabstractmethod__ of getattr(cls, name, None) is true; then, for each pair that cls.__dict__.items() iterates over, the name when __isabstractmethod__ of the value is true. A frozenset of it is stored as cls.__abstractmethods__, and the result is cls itself. The first exception of any step, the store included, goes out: before the store nothing has been stored."
    source := "Lib/abc.py:146-181; docstring of update_abstractmethods", status := .proven
    prop := ``UpdateBody, thm := some ``updateBody_proven
    notes := scope ++ " Wrong functions refuted: an AttributeError let out for a class that is no ABC, None returned, the class's own items not looked at, an exception of a test taken for a no, nothing stored." }
]

end PyLean.CoreLibs.Operator.AbcObj
