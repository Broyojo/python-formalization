import PyLean.TextLibs.ReApi
import PyLean.CoreLibs.Functools.Lru

/-!
The module level of `Lib/re/__init__.py`, CPython 3.15.2: `_compile` with its two caches, the public
functions that forward to it (`prefixmatch`, `fullmatch`, `search`, `sub`, `subn`, `split`, `findall`,
`finditer`, `compile`), `purge`, `escape`, `_compile_template` and `_pickle`.

Scope. The SRE engine (`Modules/_sre`) is not part of these rows: the `Pattern` method a function
forwards to is a fallible callback `call` that receives the pattern object, the method name and the
exact arguments (for `sub` and `subn` it may also change the module state), and `_compiler.compile`
is a fallible callback `Env.cc` (its own model is `compilePat`).
Objects are modelled by identity: a compiled pattern carries an `id`, fresh for every successful
compile. `str` and `bytes` subclasses that override `__eq__` or `__hash__` are out of scope: a pattern
is equal to another of the same class with the same characters. The arguments of the public functions
are bound as `Python/ceval.c:1738-1984` (`initialize_locals`) binds them; the "Did you mean" suggestion
of an unknown keyword (`_Py_CalculateSuggestions`) is not rendered, so that message starts with `~`.
-/

namespace PyLean.TextLibs.Re.Mod

open PyLean PyLean.TextLibs.Re PyLean.CoreLibs.Functools

/-! ### Objects -/

/-- A compiled pattern object: its identity and its contents. -/
structure PObj where
  id : Nat
  pat : Pat
  deriving Repr, Inhabited

/-- A `flags` argument that is not an `int` (nor a `RegexFlag`): its identity, its class, `hash(flags)`
(the value, or the exception its `__hash__` raises), its truth value (`__bool__` may raise) and
`flags & DEBUG` (which may raise). How it compares equal to another flags value is the callback
`Env.feq`. -/
structure FObj where
  id : Nat
  cls : String
  hash : Py Int
  truth : Py Bool
  band : Py Bool
  deriving Repr, DecidableEq

/-- The `flags` argument: an `int` (including `bool` and the `_zero_sentinel`), a `RegexFlag` member
(its `.value`), or another object. -/
inductive FArg where
  | int (v : Int)
  | rflag (v : Int)
  | obj (o : FObj)
  deriving Repr, DecidableEq

/-- `flags` after `if isinstance(flags, RegexFlag): flags = flags.value`. -/
inductive FV where
  | int (v : Int)
  | obj (o : FObj)
  deriving Repr, DecidableEq

/-- The `pattern` argument: an instance of `str` or `bytes` (`cls` is its class, `str`, `bytes` or a
subclass), a compiled pattern, or another object (its class and the exception its `__hash__` raises,
if any). -/
inductive MArg where
  | str (cls : String) (s : List Nat)
  | bytes (cls : String) (s : List Nat)
  | pat (o : PObj)
  | obj (cls : String) (hashErr : Option PyExc)
  deriving Repr, Inhabited

/-- What `_compiler.compile(pattern, flags)` is given. -/
structure Src where
  cls : String
  isbytes : Bool
  s : List Nat
  deriving Repr, DecidableEq

/-- A key of `_cache` and `_cache2`, the tuple `(type(pattern), pattern, flags)`: only a `str` or
`bytes` pattern is ever stored, so the key is its class, its kind, its characters and the flags
object itself. -/
structure KObj where
  cls : String
  isbytes : Bool
  s : List Nat
  f : FV
  deriving Repr, DecidableEq

/-- An entry of a cache dict: the key, the hash stored with it (`me_hash`) and the value. A cache is
its entries in dict order (insertion order; a deleted entry is gone). -/
abbrev Ent := KObj × Int × PObj

/-- What `_compile` calls that is not part of its body: `_compiler.compile` (`cc`); `stored == new` for
two flags values that are not the same object and not both `int` (`feq`: `PyObject_RichCompare` and
the truth of its result, `Objects/object.c:1122-1148`; Python code, fallible: the `__eq__` of the flags
object, reflected when the stored one is an `int`); the hash of the key tuple from the hash of its
flags (`thash`: `tuple_hash`, `Objects/tupleobject.c:372-414`, over the hashes of `type(pattern)` and of
`pattern`, which cannot fail for a `str` or `bytes`, and of `flags`); `hash()` of an `int` (`ihash`);
and `except KeyError` (`isKE`: the exception is a `KeyError` or of a subclass). -/
structure Env where
  cc : Src → FV → Py Pat
  feq : FV → FV → Py Bool
  thash : Src → Int → Int
  ihash : Int → Int
  isKE : PyExc → Bool

/-- A key of `_compile_template`'s `lru_cache`: the pattern compares as `pattern_richcompare`,
`Modules/_sre/sre.c:3113-3160`, does (flags, kind, code, pattern), and the replacement as a `str` or
`bytes` value; `unhashable` is a replacement whose `__hash__` raises `TypeError`. -/
inductive RKey where
  | str (s : List Nat)
  | bytes (s : List Nat)
  | unhashable (cls : String)
  | obj (cls : String)
  deriving Repr, DecidableEq

/-- The pattern part of a template key: what `pattern_richcompare` compares. -/
structure PKey where
  flags : Nat
  isbytes : Int
  code : List Nat
  pattern : Option (List Nat)
  deriving Repr, DecidableEq

abbrev TKey := PKey × RKey

/-- A template object made by `_sre.template`: its identity and the list it was made from. -/
structure TObj where
  id : Nat
  items : List TItem
  deriving Repr, DecidableEq, Inhabited

/-- The module state: `_cache` (LRU) and `_cache2` (FIFO) in dict order, the state of
`_compile_template`'s `lru_cache`, the module globals `_MAXCACHE` and `_MAXCACHE2` (read at every
call), and the next identities of a new pattern and a new template. -/
structure St where
  c1 : List Ent
  c2 : List Ent
  tpl : CLru TKey TObj
  max1 : Nat
  max2 : Nat
  next : Nat
  tnext : Nat

/-- The state at import: empty caches, `_MAXCACHE = 512`, `_MAXCACHE2 = 256`,
`Lib/re/__init__.py:328-329`. -/
def St.init (next tnext : Nat) : St := ⟨[], [], emptyC, 512, 256, next, tnext⟩

/-! ### `_compile`, `Lib/re/__init__.py:332-374`

The two caches are dicts whose keys are tuples. A dict operation hashes the key (`_PyObject_HashFast`;
a failure that is exactly a `TypeError` becomes `cannot use 'tuple' as a dict key (...)`,
`dict_unhashable_type`, `Objects/dictobject.c:2441-2460`) and looks it up (`_Py_dict_lookup`,
`:1328-1391`, with `compare_generic`, `:1182-1207`): an entry matches when it is the key itself, or
when its stored hash equals the key's and `stored == key` is true; that comparison is Python code and
its exception propagates. The key tuple is built afresh at every call, so it is never a stored key.

Scope, stated once: a lookup is modelled as visiting the entries of the key's hash in dict order and
comparing each, which is what the probe loop does: an entry goes to the first empty slot of its hash's
probe sequence and slots never become empty again (a deletion leaves `DKIX_DUMMY`; a resize re-inserts
in dict order), so the entries of one hash lie on that sequence in insertion order, all before its
first empty slot. When the sequence passes a slot twice the comparison runs twice; comparisons are
values here, so how many times a flags object's `__eq__` or `__hash__` runs is not modelled, nor one
that changes `_cache` or `_cache2` (CPython then restarts the lookup, `DKIX_KEY_CHANGED`). -/

/-- `if isinstance(flags, RegexFlag): flags = flags.value`, `:334-335`. -/
def flagsValue : FArg → FV
  | .int v => .int v
  | .rflag v => .int v
  | .obj o => .obj o

/-- `hash(flags)`. -/
def fhashV (E : Env) : FV → Py Int
  | .int v => .ok (E.ihash v)
  | .obj o => o.hash

/-- The exception `hash(pattern)` raises. -/
def phash : MArg → Option PyExc
  | .obj _ e => e
  | _ => none

/-- `dict_unhashable_type`, `Objects/dictobject.c:2441-2460`: a failed hash of a dict key that is
exactly a `TypeError` is re-raised as `cannot use 'tuple' as a dict key (...)`; anything else as it
is. -/
def dictErr : PyExc → PyExc
  | .typeError m => .typeError s!"cannot use 'tuple' as a dict key ({m})"
  | e => e

/-- `hash((type(pattern), pattern, flags))`, item by item (`tuple_hash`,
`Objects/tupleobject.c:372-414`): the exception an item's hash raises, or the key and its hash (`none`
for a pattern that is not a `str` or `bytes`: no cache holds a key of its type, so no entry compares
equal to it, and the first items of the tuples differ before any Python code runs). -/
def keyHash (E : Env) (pattern : MArg) (f : FV) : Py (Option (KObj × Int)) :=
  match phash pattern with
  | some e => .error e
  | none =>
    match fhashV E f with
    | .error e => .error e
    | .ok fh =>
      .ok (match pattern with
        | .str c s => some (⟨c, false, s, f⟩, E.thash ⟨c, false, s⟩ fh)
        | .bytes c s => some (⟨c, true, s, f⟩, E.thash ⟨c, true, s⟩ fh)
        | _ => none)

/-- `PyObject_RichCompareBool(stored, new, Py_EQ)` on the flags items, `Objects/object.c:1122-1148`:
the same object is equal; two `int`s compare by value (no Python code); anything else is `feq`. -/
def flagsEq (E : Env) : FV → FV → Py Bool
  | .int a, .int b => .ok (decide (a = b))
  | .obj a, .obj b => if a.id = b.id then .ok true else E.feq (.obj a) (.obj b)
  | a, b => E.feq a b

/-- `stored == key` for two key tuples, `tuple_richcompare`, `Objects/tupleobject.c:738-788`: item by
item with `PyObject_RichCompareBool`, stopping at the first item that differs. The types compare by
identity (classes by identity); two patterns of the same class compare as `str` or `bytes` do (no
Python code: subclasses that override `__eq__` are out of scope); then the flags (`flagsEq`). -/
def keyEq (E : Env) (sk k : KObj) : Py Bool :=
  if sk.cls ≠ k.cls then .ok false
  else if sk.isbytes ≠ k.isbytes ∨ sk.s ≠ k.s then .ok false
  else flagsEq E sk.f k.f

/-- The lookup: the position of the first entry whose stored hash is `h` and which compares equal to
`k`, the exception of the first comparison that raises, or `none`. -/
def dlook (E : Env) (k : KObj) (h : Int) : List Ent → Py (Option Nat)
  | [] => .ok none
  | (sk, eh, _) :: rest =>
    if eh = h then
      match keyEq E sk k with
      | .error e => .error e
      | .ok true => .ok (some 0)
      | .ok false =>
        match dlook E k h rest with
        | .error e => .error e
        | .ok r => .ok (r.map (· + 1))
    else
      match dlook E k h rest with
      | .error e => .error e
      | .ok r => .ok (r.map (· + 1))

/-- `d[key]` (`_PyDict_Subscript`, `Objects/dictobject.c:3786-3794`, and `_PyDict_SubscriptKnownHash`, `:3756-3783`): hash, then look up; `none` is the
`KeyError` of a missing key. -/
def getD (E : Env) (kh : Py (Option (KObj × Int))) (d : List Ent) : Py (Option PObj) :=
  match kh with
  | .error e => .error (dictErr e)
  | .ok none => .ok none
  | .ok (some (k, h)) =>
    match dlook E k h d with
    | .error e => .error e
    | .ok none => .ok none
    | .ok (some i) => .ok ((d[i]?).map (·.2.2))

/-- `d.pop(key, None)` (`pop_lock_held`, `Objects/dictobject.c:3278-3311`, and `_PyDict_Pop_KnownHash`,
`:3234-3275`): an empty dict gives the default without hashing; otherwise hash, look up, and remove
the entry found. -/
def popD (E : Env) (kh : Py (Option (KObj × Int))) (d : List Ent) : Py (Option PObj × List Ent) :=
  if d.isEmpty then .ok (none, d)
  else
    match kh with
    | .error e => .error (dictErr e)
    | .ok none => .ok (none, d)
    | .ok (some (k, h)) =>
      match dlook E k h d with
      | .error e => .error e
      | .ok none => .ok (none, d)
      | .ok (some i) => .ok ((d[i]?).map (·.2.2), d.eraseIdx i)

/-- `d[key] = p` (`setitem_take2_lock_held`, `Objects/dictobject.c:2749-2760`, and `insertdict`,
`:2001-2051`): hash, look up; an entry found keeps its key and stored hash and gets the new value
(`replace_value`), otherwise the key goes at the end. -/
def setD (E : Env) (kh : Py (Option (KObj × Int))) (p : PObj) (d : List Ent) : Py (List Ent) :=
  match kh with
  | .error e => .error (dictErr e)
  | .ok none => .ok d
  | .ok (some (k, h)) =>
    match dlook E k h d with
    | .error e => .error e
    | .ok (some i) => .ok (d.modify i fun q => (q.1, q.2.1, p))
    | .ok none => .ok (d ++ [(k, h, p)])

/-- `if len(d) >= limit: try: del d[next(iter(d))] except (StopIteration, ...): pass`: the oldest
entry goes (its lookup meets no earlier entry of its hash, and finds it by identity); an empty dict
stops at `StopIteration`, which is caught. -/
def evict (limit : Nat) (d : List Ent) : List Ent :=
  if d.length ≥ limit then d.drop 1 else d

/-- `if flags:` for a compiled pattern, `:346`. -/
def truthF : FV → Py Bool
  | .int v => .ok (v ≠ 0)
  | .obj o => o.truth

/-- `flags & DEBUG` (`DEBUG = 128`), `:353`: bit 7 of the two's complement of an `int`. -/
def debugF : FV → Py Bool
  | .int v => .ok (v / 128 % 2 = 1)
  | .obj o => o.band

/-- `_compiler.isstring(pattern)`, `Lib/re/_compiler.py:587-588`: `isinstance(obj, (str, bytes))`. -/
def isstring : MArg → Bool
  | .str _ _ | .bytes _ _ => true
  | _ => false

/-- The source a `str` or `bytes` pattern hands to `_compiler.compile`. -/
def srcOf : MArg → Src
  | .str c s => ⟨c, false, s⟩
  | .bytes c s => ⟨c, true, s⟩
  | _ => ⟨"", false, []⟩

/-- The tail of `_compile`, `:363-374`: `_cache[key] = p`; then the oldest entry of `_cache2` goes when
it is full, and `_cache2[key] = p`. -/
def store (E : Env) (kh : Py (Option (KObj × Int))) (p : PObj) (st : St) : Py PObj × St :=
  match setD E kh p st.c1 with
  | .error e => (.error e, st)
  | .ok c1 =>
    let c2 := evict st.max2 st.c2
    match setD E kh p c2 with
    | .error e => (.error e, { st with c1, c2 })
    | .ok c2' => (.ok p, { st with c1, c2 := c2' })

/-- `_compile`, `:340-374`, once the `_cache2` lookup has missed (or raised a `KeyError`, which
`except KeyError: pass` swallows). -/
def compileMiss (E : Env) (st : St) (pattern : MArg) (flags : FV) (kh : Py (Option (KObj × Int))) :
    Py PObj × St :=
  match popD E kh st.c1 with
  | .error e => (.error e, st)
  | .ok (some p, c1) => store E kh p { st with c1 }
  | .ok (none, c1) =>
    let st := { st with c1 }
    match pattern with
    | .pat o =>
      match truthF flags with
      | .error e => (.error e, st)
      | .ok true =>
        (.error (.valueError "cannot process flags argument with a compiled pattern"), st)
      | .ok false => (.ok o, st)
    | _ =>
      if !isstring pattern then
        (.error (.typeError "first argument must be string or compiled pattern"), st)
      else
        match E.cc (srcOf pattern) flags with
        | .error e => (.error e, st)
        | .ok q =>
          let p : PObj := ⟨st.next, q⟩
          let st := { st with next := st.next + 1 }
          match debugF flags with
          | .error e => (.error e, st)
          | .ok true => (.ok p, st)
          | .ok false => store E kh p { st with c1 := evict st.max1 st.c1 }

/-- `_compile(pattern, flags)`, `Lib/re/__init__.py:332-374`. `E.cc` is `_compiler.compile`; the
pattern it returns gets the identity `st.next`. -/
def compileM (E : Env) (st : St) (pattern : MArg) (flags0 : FArg) : Py PObj × St :=
  let flags := flagsValue flags0
  let kh := keyHash E pattern flags
  match getD E kh st.c2 with
  | .ok (some p) => (.ok p, st)
  | .error e => if E.isKE e then compileMiss E st pattern flags kh else (.error e, st)
  | .ok none => compileMiss E st pattern flags kh

/-! ### Binding the arguments, `Python/ceval.c:1738-1984` -/

/-- A `def`'s parameters: the positional-or-keyword names, how many of the last ones have defaults,
whether it has `*args`, and the keyword-only names (each with a default). -/
structure Sig where
  qual : String
  params : List String
  ndef : Nat
  varargs : Bool
  kwonly : List String

def Sig.names (sg : Sig) : List String := sg.params ++ sg.kwonly

/-- `repr` of a parameter name. -/
def qname (n : String) : String := "'" ++ n ++ "'"

/-- `got an unexpected keyword argument`, `Python/ceval.c:1842-1879`; the suggestion is not rendered,
and there is none to make when the function has no parameters. -/
def unexpectedMsg (sg : Sig) (k : String) : String :=
  (if sg.names.isEmpty then "" else "~") ++ s!"{sg.qual}() got an unexpected keyword argument '{k}'"

/-- `got multiple values for argument`, `Python/ceval.c:1894-1900`. -/
def multipleMsg (qual k : String) : String := s!"{qual}() got multiple values for argument '{k}'"

/-- The keyword loop, `Python/ceval.c:1803-1903`: each keyword names a parameter (else "unexpected",
with a "Did you mean" suggestion when there are parameters to suggest), and that parameter is not
yet bound by one of the first `npos` positional arguments or an earlier keyword. -/
def kwLoop {α : Type} (sg : Sig) (npos : Nat) : List (String × α) → List String → Py Unit
  | [], _ => .ok ()
  | (k, _) :: rest, seen =>
    if !sg.names.contains k then .error (.typeError (unexpectedMsg sg k))
    else if (sg.params.take npos).contains k || seen.contains k then
      .error (.typeError (multipleMsg sg.qual k))
    else kwLoop sg npos rest (k :: seen)

/-- `too_many_positional`, `Python/ceval.c:1616-1672`. -/
def tooManyMsg (sg : Sig) (ngiven kwGiven : Nat) : String :=
  let argc := sg.params.length
  let (sig, plural) :=
    if sg.ndef ≠ 0 then (s!"from {argc - sg.ndef} to {argc}", true) else (s!"{argc}", argc ≠ 1)
  let kwSig :=
    if kwGiven ≠ 0 then
      s!" positional argument{if ngiven ≠ 1 then "s" else ""} (and {kwGiven} keyword-only argument{if kwGiven ≠ 1 then "s" else ""})"
    else ""
  s!"{sg.qual}() takes {sig} positional argument{if plural then "s" else ""} but {ngiven}{kwSig} {if ngiven = 1 ∧ kwGiven = 0 then "was" else "were"} given"

/-- `format_missing`, `Python/ceval.c:1514-1575`. -/
def missingMsg (qual : String) (names : List String) : String :=
  let ns := names.map qname
  let nameStr := match ns with
    | [a] => a
    | [a, b] => a ++ " and " ++ b
    | _ => String.intercalate ", " (ns.take (ns.length - 2)) ++ ", " ++
        ns.getD (ns.length - 2) "" ++ ", and " ++ ns.getD (ns.length - 1) ""
  s!"{qual}() missing {names.length} required positional argument{if names.length = 1 then "" else "s"}: {nameStr}"

/-- The positional parameters below `end_` (the ones without defaults) that neither a positional
argument nor a keyword bound, `Python/ceval.c:1577-1614`. -/
def missingNames {α : Type} (sg : Sig) (args : List α) (kws : List (String × α)) : List String :=
  ((sg.params.take (sg.params.length - sg.ndef)).zipIdx.filter
    (fun (n, i) => i ≥ args.length && (kws.lookup n).isNone)).map (·.1)

/-- `initialize_locals`, `Python/ceval.c:1738-1984`, for a function without `**kwargs` and without
positional-only parameters whose keyword-only parameters all have defaults: the keyword loop, then
the count of positional arguments, then the missing ones. -/
def bindArgs {α : Type} (sg : Sig) (args : List α) (kws : List (String × α)) : Py Unit := do
  let argc := sg.params.length
  kwLoop sg (min args.length argc) kws []
  if args.length > argc ∧ !sg.varargs then
    throw (.typeError (tooManyMsg sg args.length (kws.filter (fun k => sg.kwonly.contains k.1)).length))
  let miss := missingNames sg args kws
  if args.length < argc ∧ miss ≠ [] then
    throw (.typeError (missingMsg sg.qual miss))

/-- The value bound to the parameter at position `j` named `n`: the positional argument there, or the
keyword (`none`: the default). -/
def pick {α : Type} (args : List α) (kws : List (String × α)) (j : Nat) (n : String) : Option α :=
  match args[j]? with
  | some a => some a
  | none => kws.lookup n

/-- A keyword-only parameter's value. -/
def pickKw {α : Type} (kws : List (String × α)) (n : String) : Option α := kws.lookup n

/-! ### The public functions, `Lib/re/__init__.py:163-297` -/

/-- How the model reads an argument object as `_compile`'s `pattern` and `flags`, and whether it is
`_zero_sentinel` (by identity). -/
structure View (α : Type) where
  pat : α → MArg
  flags : α → FArg
  isZs : α → Bool

/-- An argument handed on to a `Pattern` method: an object of the call, or the `_zero_sentinel` default
of `count` or `maxsplit`. -/
inductive Arg (α : Type) where
  | val (a : α)
  | zs
  deriving Repr, DecidableEq

/-- `name(pattern, string, flags=0)` whose body is `return _compile(pattern, flags).name(string)`. -/
def sig3 (q : String) : Sig := ⟨q, ["pattern", "string", "flags"], 1, false, []⟩

/-- The flags of a function whose `flags` defaults to `0` (or to `_zero_sentinel`, an `int` equal to
`0` that is not a `RegexFlag`). -/
def flagsOr {α : Type} (V : View α) : Option α → FArg
  | some a => V.flags a
  | none => .int 0

/-- `_compile(pattern, flags).name(*rest)`: the compile, then the method, which does not change the
module state (`Pattern.prefixmatch`, `fullmatch`, `search`, `findall`, `finditer` and `split` call no
code of the `re` module). -/
def thenCall {α R : Type} (E : Env) (call : PObj → String → List (Arg α) → Py R)
    (st : St) (pattern : MArg) (flags : FArg) (name : String) (rest : List (Arg α)) : Py R × St :=
  match compileM E st pattern flags with
  | (.error e, st) => (.error e, st)
  | (.ok o, st) => (call o name rest, st)

/-- `_compile(pattern, flags).name(*rest)` with a method that may change the module state:
`Pattern.sub` and `Pattern.subn` call `re._compile_template` for a replacement string with a
backslash (`pattern_subx`, `Modules/_sre/sre.c:1228-1274`, through `compile_template`, `:1169-1223`), which changes its `lru_cache`, and may run Python
code (a callable `repl`) that changes anything. -/
def thenCallS {α R : Type} (E : Env) (call : PObj → String → List (Arg α) → St → Py R × St)
    (st : St) (pattern : MArg) (flags : FArg) (name : String) (rest : List (Arg α)) : Py R × St :=
  match compileM E st pattern flags with
  | (.error e, st) => (.error e, st)
  | (.ok o, st) => call o name rest st

/-- `prefixmatch`, `fullmatch`, `search`, `findall`, `finditer`, `Lib/re/__init__.py:163-166`,
`171-174`, `176-179`, `272-280`, `282-287`: bind `(pattern, string, flags=0)`, then
`return _compile(pattern, flags).name(string)`. -/
def oneShot {α R : Type} [Inhabited α] (name : String) (E : Env)
    (call : PObj → String → List (Arg α) → Py R) (V : View α) (st : St) (args : List α)
    (kws : List (String × α)) : Py R × St :=
  match bindArgs (sig3 name) args kws with
  | .error e => (.error e, st)
  | .ok () =>
    let pattern := (pick args kws 0 "pattern").getD default
    let string := (pick args kws 1 "string").getD default
    let flags := pick args kws 2 "flags"
    thenCall E call st (V.pat pattern) (flagsOr V flags) name [.val string]

/-- `prefixmatch`, `Lib/re/__init__.py:163-166` (`match` is the same function, `:169`). -/
def prefixmatch {α R : Type} [Inhabited α] := @oneShot α R _ "prefixmatch"
/-- `fullmatch`, `Lib/re/__init__.py:171-174`. -/
def fullmatch {α R : Type} [Inhabited α] := @oneShot α R _ "fullmatch"
/-- `search`, `Lib/re/__init__.py:176-179`. -/
def search {α R : Type} [Inhabited α] := @oneShot α R _ "search"
/-- `findall`, `Lib/re/__init__.py:272-280`. -/
def findall {α R : Type} [Inhabited α] := @oneShot α R _ "findall"
/-- `finditer`, `Lib/re/__init__.py:282-287`. -/
def finditer {α R : Type} [Inhabited α] := @oneShot α R _ "finditer"

/-- `compile(pattern, flags=0)`, `Lib/re/__init__.py:289-291`: `return _compile(pattern, flags)`. -/
def compileF {α : Type} [Inhabited α] (E : Env) (V : View α) (st : St)
    (args : List α) (kws : List (String × α)) : Py PObj × St :=
  match bindArgs ⟨"compile", ["pattern", "flags"], 1, false, []⟩ args kws with
  | .error e => (.error e, st)
  | .ok () =>
    compileM E st (V.pat ((pick args kws 0 "pattern").getD default)) (flagsOr V (pick args kws 1 "flags"))

/-- `x is not _zero_sentinel` for a keyword-only value (`none`: not passed, the default sentinel). -/
def isSetB {α : Type} (V : View α) : Option α → Bool
  | some a => !V.isZs a
  | none => false

/-- A keyword-only value handed on: `_zero_sentinel` unless another object was passed. -/
def asArgO {α : Type} (V : View α) : Option α → Arg α
  | some a => if V.isZs a then .zs else .val a
  | none => .zs

/-- A call `warnings.warn(message, category, stacklevel=n)`: the category by its class name (classes
by identity). -/
structure WCall where
  msg : String
  category : String
  stacklevel : Nat
  deriving Repr, DecidableEq

/-- The `*args` handling of `sub`, `subn` and `split`, `Lib/re/__init__.py:192-208` (`:221-238`,
`:250-267`): `first` is `count` or `maxsplit`, `least` the number of required parameters. The values,
`none` for `_zero_sentinel`; then, when `*args` is not empty, `import warnings` (already imported:
no effect) and `warnings.warn("'<first>' is passed as positional argument", DeprecationWarning,
stacklevel=2)`, the callback `warn`: Python code that may raise (an `error` filter) and may change
the module state (a `showwarning` hook). -/
def shuffle {α : Type} (V : View α) (warn : WCall → St → Py Unit × St) (fn first : String)
    (least : Nat) (args : List α) (kwFirst kwFlags : Option α) (st : St) :
    Py (Arg α × Option α) × St :=
  match args with
  | [] => (.ok (asArgO V kwFirst, kwFlags), st)
  | a :: rest =>
    if isSetB V kwFirst then
      (.error (.typeError s!"{fn}() got multiple values for argument '{first}'"), st)
    else
      let tail : Py (Option α) :=
        match rest with
        | [] => .ok kwFlags
        | b :: rest2 =>
          if isSetB V kwFlags then .error (.typeError s!"{fn}() got multiple values for argument 'flags'")
          else if !rest2.isEmpty then
            .error (.typeError s!"{fn}() takes from {least} to {least + 2} positional arguments but {least + 2 + rest2.length} were given")
          else .ok (some b)
      match tail with
      | .error e => (.error e, st)
      | .ok fl =>
        match warn ⟨s!"'{first}' is passed as positional argument", "DeprecationWarning", 2⟩ st with
        | (.error e, st) => (.error e, st)
        | (.ok (), st) => (.ok (if V.isZs a then .zs else .val a, fl), st)

/-- The flags `_compile` gets: a value that is `_zero_sentinel` is the `int` `0`. -/
def flagsZ {α : Type} (V : View α) : Option α → FArg
  | some a => if V.isZs a then .int 0 else V.flags a
  | none => .int 0

/-- `sub` and `subn`, `Lib/re/__init__.py:185-210` and `213-240`: bind
`(pattern, repl, string, *args, count=_zero_sentinel, flags=_zero_sentinel)`, sort out `*args`, then
`return _compile(pattern, flags).name(repl, string, count)`, the method being free to change the
module state. -/
def subLike {α R : Type} [Inhabited α] (name : String) (E : Env)
    (call : PObj → String → List (Arg α) → St → Py R × St) (V : View α)
    (warn : WCall → St → Py Unit × St) (st : St) (args : List α) (kws : List (String × α)) :
    Py R × St :=
  match bindArgs ⟨name, ["pattern", "repl", "string"], 0, true, ["count", "flags"]⟩ args kws with
  | .error e => (.error e, st)
  | .ok () =>
    let pattern := (pick args kws 0 "pattern").getD default
    let repl := (pick args kws 1 "repl").getD default
    let string := (pick args kws 2 "string").getD default
    match shuffle V warn name "count" 3 (args.drop 3) (pickKw kws "count") (pickKw kws "flags") st with
    | (.error e, st) => (.error e, st)
    | (.ok (count, flags), st) =>
      thenCallS E call st (V.pat pattern) (flagsZ V flags) name [.val repl, .val string, count]

/-- `sub`, `Lib/re/__init__.py:185-210`. -/
def sub {α R : Type} [Inhabited α] := @subLike α R _ "sub"
/-- `subn`, `Lib/re/__init__.py:213-240`. -/
def subn {α R : Type} [Inhabited α] := @subLike α R _ "subn"

/-- `split`, `Lib/re/__init__.py:243-269`: bind
`(pattern, string, *args, maxsplit=_zero_sentinel, flags=_zero_sentinel)`, sort out `*args`, then
`return _compile(pattern, flags).split(string, maxsplit)`. -/
def split {α R : Type} [Inhabited α] (E : Env)
    (call : PObj → String → List (Arg α) → Py R) (V : View α) (warn : WCall → St → Py Unit × St)
    (st : St) (args : List α) (kws : List (String × α)) : Py R × St :=
  match bindArgs ⟨"split", ["pattern", "string"], 0, true, ["maxsplit", "flags"]⟩ args kws with
  | .error e => (.error e, st)
  | .ok () =>
    let pattern := (pick args kws 0 "pattern").getD default
    let string := (pick args kws 1 "string").getD default
    match shuffle V warn "split" "maxsplit" 2 (args.drop 2) (pickKw kws "maxsplit") (pickKw kws "flags") st with
    | (.error e, st) => (.error e, st)
    | (.ok (maxsplit, flags), st) =>
      thenCall E call st (V.pat pattern) (flagsZ V flags) "split" [.val string, maxsplit]

/-- `purge()`, `Lib/re/__init__.py:293-297`: `_cache.clear()`, `_cache2.clear()`,
`_compile_template.cache_clear()` (which also zeroes the hit and miss counts,
`Modules/_functoolsmodule.c:1796-1812`). -/
def purge {α : Type} (st : St) (args : List α) (kws : List (String × α)) : Py Unit × St :=
  match bindArgs ⟨"purge", [], 0, false, []⟩ args kws with
  | .error e => (.error e, st)
  | .ok () => (.ok (), { st with c1 := [], c2 := [], tpl := emptyC })

/-! ### `escape`, `Lib/re/__init__.py:299-315` -/

/-- `_special_chars_map`, `:305`: the code points of `()[]{}?*+-|^$\.&~#`, space, `\t`, `\n`, `\r`,
`\v` and `\f`. -/
def specialSet : List Nat :=
  [40, 41, 91, 93, 123, 125, 63, 42, 43, 45, 124, 94, 36, 92, 46, 38, 126, 35, 32, 9, 10, 13, 11, 12]

/-- `str.translate(_special_chars_map)`. -/
def translate (s : List Nat) : List Nat :=
  s.flatMap fun c => if specialSet.contains c then [92, c] else [c]

/-- The `pattern` of `escape`: an instance of `str`, a bytes-like object (its bytes), or another
object (its class). -/
inductive EArg where
  | str (s : List Nat)
  | buf (b : List Nat)
  | obj (cls : String)
  deriving Repr, DecidableEq

/-- The result of `escape`: a `str` or a `bytes`. -/
inductive EOut where
  | str (s : List Nat)
  | bytes (b : List Nat)
  deriving Repr, DecidableEq

/-- `.encode('latin1')`, which fails on a code point above 255. -/
def latin1 (s : List Nat) : Py (List Nat) :=
  if s.all (· < 256) then .ok s
  else .error (.named "UnicodeEncodeError" "~'latin-1' codec can't encode character")

/-- `escape(pattern)`, `Lib/re/__init__.py:307-315`, after binding `(pattern)`. `str(pattern, 'latin1')`
decodes a bytes-like object byte for byte and refuses anything else,
`Objects/unicodeobject.c:3467-3517` (`PyUnicode_FromEncodedObject`, message `:3501`). -/
def escapeBody (p : EArg) : Py EOut :=
  match p with
  | .str s => .ok (.str (translate s))
  | .buf b => do
    let d := b
    let r ← latin1 (translate d)
    return .bytes r
  | .obj cls => .error (.typeError s!"decoding to str: need a bytes-like object, {cls} found")

def escapeF {α : Type} [Inhabited α] (V : α → EArg) (args : List α) (kws : List (String × α)) :
    Py EOut :=
  match bindArgs ⟨"escape", ["pattern"], 0, false, []⟩ args kws with
  | .error e => .error e
  | .ok () => escapeBody (V ((pick args kws 0 "pattern").getD default))

/-! ### `_compile_template` and `_pickle` -/

/-- The `repl` of `_compile_template`: a `str`, a hashable bytes-like object, an object whose hash
raises `TypeError` (`unhashable type: ...`), or another hashable object. -/
inductive RArg where
  | str (s : List Nat)
  | bytes (s : List Nat)
  | unhashable (cls : String)
  | obj (cls : String)
  deriving Repr, DecidableEq

/-- The `lru_cache` key of a call `(pattern, repl)` with two positional arguments: the tuple of both,
`Modules/_functoolsmodule.c:1237-1295`. -/
def tkeyOf (p : Pat) (r : RArg) : TKey :=
  (⟨p.flags, p.isbytes, p.code.toList, p.pattern⟩, match r with
    | .str s => .str s
    | .bytes s => .bytes s
    | .unhashable c => .unhashable c
    | .obj c => .obj c)

/-- The exception hashing the key raises: `unhashable type: 'cls'`. -/
def tkeyErr (k : TKey) : Option PyExc :=
  match k.2 with
  | .unhashable c => some (.typeError s!"unhashable type: '{c}'")
  | _ => none

/-- `_sre.template(pattern, template)`, `Modules/_sre/sre.c:1724-1774`: the list must have an odd
length; the group indices are `Nat` here, so the negative-index check never fires. -/
def sreTemplate (id : Nat) (items : List TItem) : Py TObj :=
  if items.length % 2 = 0 ∨ items.length < 1 then .error (.typeError "invalid template")
  else .ok ⟨id, items⟩

/-- The body of `_compile_template(pattern, repl)`, `Lib/re/__init__.py:377-379`:
`_sre.template(pattern, _parser.parse_template(repl, pattern))`. `Tokenizer(repl)` takes a `str`, or
decodes a bytes-like object as latin-1, and refuses anything else (`Lib/re/_parser.py:231-239`). -/
def templateBody (id : Nat) (p : Pat) (r : RArg) : Py TObj := do
  let (istext, s) ← match r with
    | .str s => pure (true, s)
    | .bytes s => pure (false, s)
    | .unhashable c | .obj c =>
      (.error (.typeError s!"decoding to str: need a bytes-like object, {c} found") : Py (Bool × List Nat))
  let items ← parseTemplate istext s p.groups p.groupindex
  sreTemplate id items

/-- The `Prog` of a call: the body runs to a value or an exception; it does not re-enter the cache. -/
def progOf (r : Py TObj) : Prog TKey TObj :=
  match r with
  | .ok t => .ret t
  | .error e => .raise e

/-- `_compile_template`, `Lib/re/__init__.py:376-379`: `@functools.lru_cache(_MAXCACHE)` (512) around
the body, through the C wrapper `callC` (`Modules/_functoolsmodule.c:1589-1617`). A new template gets
the identity `st.tnext`. -/
def compileTemplate (st : St) (p : Pat) (r : RArg) : Py TObj × St :=
  let cfg : Cfg TKey TObj :=
    ⟨512, fun _ _ => progOf (templateBody st.tnext p r),
      ⟨fun k _ => tkeyErr k, fun k _ => tkeyErr k, fun _ _ => none, fun k _ => tkeyErr k⟩, default⟩
  let (res, tpl) := callC cfg 3 (tkeyOf p r) st.tpl
  let made := match res with
    | .ok _ => tpl.misses != st.tpl.misses
    | .error _ => false
  (res, { st with tpl, tnext := if made then st.tnext + 1 else st.tnext })

/-- `_pickle(p)`, `Lib/re/__init__.py:385-386`: `return _compile, (p.pattern, p.flags)`. `g` is the
module global `_compile` as found at the call, and `ga` reads an attribute of `p`; the global first,
then `p.pattern`, then `p.flags`. -/
def pickle {γ β : Type} (g : γ) (ga : String → Py β) : Py (γ × β × β) := do
  let a ← ga "pattern"
  let b ← ga "flags"
  return (g, a, b)

/-- The attributes `pattern` and `flags` of a compiled pattern (`pattern` is the source, or `None`). -/
inductive PAttr where
  | src (s : Option (List Nat))
  | flags (f : Nat)
  deriving Repr, DecidableEq

/-- `getattr(p, name)` for a compiled pattern, `Modules/_sre/sre.c:3194-3203` (`pattern_members`: `pattern` :3195-3196, `flags` :3197-3198), or another object
(its class), which has neither attribute. -/
def patAttr (p : Option Pat) (cls : String) (name : String) : Py PAttr :=
  match p with
  | some q =>
    if name = "pattern" then .ok (.src q.pattern)
    else if name = "flags" then .ok (.flags q.flags)
    else .error (.named "AttributeError" s!"'re.Pattern' object has no attribute '{name}'")
  | none => .error (.named "AttributeError" ("'" ++ cls ++ "' object has no attribute '" ++ name ++ "'"))

end PyLean.TextLibs.Re.Mod
