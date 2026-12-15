import PyLean.TextLibs.ReApi
import PyLean.CoreLibs.Functools.Lru

/-!
The module level of `Lib/re/__init__.py`, CPython 3.15.2: `_compile` with its two caches, the public
functions that forward to it (`prefixmatch`, `fullmatch`, `search`, `sub`, `subn`, `split`, `findall`,
`finditer`, `compile`), `purge`, `escape`, `_compile_template` and `_pickle`.

Scope. The SRE engine (`Modules/_sre`) is not part of these rows: the `Pattern` method a function
forwards to is a fallible callback `call` that receives the pattern object, the method name and the
exact arguments, and `_compiler.compile` is a fallible callback `cc` (its own model is `compilePat`).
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

/-- A `flags` argument that is not an `int` (nor a `RegexFlag`): its class, what it compares equal
to (`.inl v`: the `int` `v`, with the same hash; `.inr c`: an equivalence class of other objects), the
exception its `__hash__` raises if any, its truth value (`__bool__` may raise) and `flags & DEBUG`
(which may raise). -/
structure FObj where
  cls : String
  ecls : Int ⊕ Nat
  hashErr : Option PyExc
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

/-- A key of `_cache` and `_cache2`, `(type(pattern), pattern, flags)`: only a `str` or `bytes`
pattern is ever stored, so the key is its class, its kind, its characters and what `flags` compares
equal to. -/
structure Key where
  cls : String
  isbytes : Bool
  s : List Nat
  f : Int ⊕ Nat
  deriving Repr, DecidableEq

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

/-- The module state: `_cache` (LRU) and `_cache2` (FIFO) from oldest to newest, the state of
`_compile_template`'s `lru_cache`, the module globals `_MAXCACHE` and `_MAXCACHE2` (read at every
call), and the next identities of a new pattern and a new template. -/
structure St where
  c1 : List (Key × PObj)
  c2 : List (Key × PObj)
  tpl : CLru TKey TObj
  max1 : Nat
  max2 : Nat
  next : Nat
  tnext : Nat

/-- The state at import: empty caches, `_MAXCACHE = 512`, `_MAXCACHE2 = 256`,
`Lib/re/__init__.py:327-328`. -/
def St.init (next tnext : Nat) : St := ⟨[], [], emptyC, 512, 256, next, tnext⟩

/-! ### `_compile`, `Lib/re/__init__.py:332-374` -/

/-- `if isinstance(flags, RegexFlag): flags = flags.value`, `:334-335`. -/
def flagsValue : FArg → FV
  | .int v => .int v
  | .rflag v => .int v
  | .obj o => .obj o

/-- What `flags` compares equal to. -/
def fkey : FV → Int ⊕ Nat
  | .int v => .inl v
  | .obj o => o.ecls

/-- The exception `hash(flags)` raises. -/
def fhash : FV → Option PyExc
  | .int _ => none
  | .obj o => o.hashErr

/-- The exception `hash(pattern)` raises. -/
def phash : MArg → Option PyExc
  | .obj _ e => e
  | _ => none

/-- A failed hash of a dict key: a `TypeError` (exactly) is re-raised as
`cannot use 'tuple' as a dict key (...)`, `Objects/dictobject.c:2441-2460`; anything else as it is. -/
def dictErr : PyExc → PyExc
  | .typeError m => .typeError s!"cannot use 'tuple' as a dict key ({m})"
  | e => e

/-- The key `(type(pattern), pattern, flags)` hashed as a tuple does, item by item: the exception
it raises, or the key (`none` for a pattern that is not a `str` or `bytes`, which no cache holds). -/
def keyOf (pattern : MArg) (f : FV) : Py (Option Key) :=
  match phash pattern with
  | some e => .error (dictErr e)
  | none =>
    match fhash f with
    | some e => .error (dictErr e)
    | none =>
      .ok (match pattern with
        | .str c s => some ⟨c, false, s, fkey f⟩
        | .bytes c s => some ⟨c, true, s, fkey f⟩
        | _ => none)

/-- `d[key]` and `d.pop(key, None)` on a cache: the value, if the key is there. -/
def lookupK (k : Option Key) (d : List (Key × PObj)) : Option PObj :=
  match k with
  | some k => (d.find? (·.1 = k)).map (·.2)
  | none => none

/-- `d.pop(key, None)`: the value and the dict without the key. -/
def popK (k : Option Key) (d : List (Key × PObj)) : Option PObj × List (Key × PObj) :=
  match k with
  | some k =>
    match d.find? (·.1 = k) with
    | some p => (some p.2, d.eraseP (·.1 = k))
    | none => (none, d)
  | none => (none, d)

/-- `d[key] = p`: an existing key keeps its place, a new one goes at the end. -/
def setK (k : Key) (p : PObj) (d : List (Key × PObj)) : List (Key × PObj) :=
  if d.any (·.1 = k) then d.map (fun q => if q.1 = k then (k, p) else q) else d ++ [(k, p)]

/-- `if len(d) >= limit: try: del d[next(iter(d))] except (StopIteration, ...): pass`: the oldest
entry goes; an empty dict stops at `StopIteration`, which is caught. -/
def evict (limit : Nat) (d : List (Key × PObj)) : List (Key × PObj) :=
  if d.length ≥ limit then d.drop 1 else d

/-- `if flags:` for a compiled pattern, `:347`. -/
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

/-- The tail of `_compile`, `:362-374`: append to `_cache` and to `_cache2`, dropping the oldest entry
of `_cache2` when it is full. -/
def store (k : Key) (p : PObj) (st : St) : Py PObj × St :=
  let c1 := setK k p st.c1
  let c2 := setK k p (evict st.max2 st.c2)
  (.ok p, { st with c1, c2 })

/-- `_compile(pattern, flags)`, `Lib/re/__init__.py:332-374`. `cc` is `_compiler.compile`; the
pattern it returns gets the identity `st.next`. -/
def compileM (cc : Src → FV → Py Pat) (st : St) (pattern : MArg) (flags0 : FArg) : Py PObj × St :=
  let flags := flagsValue flags0
  match keyOf pattern flags with
  | .error e => (.error e, st)
  | .ok key =>
    match lookupK key st.c2 with
    | some p => (.ok p, st)
    | none =>
      let (hit, c1) := popK key st.c1
      let st := { st with c1 }
      match hit, key with
      | some p, some k => store k p st
      | some p, none => (.ok p, st)
      | none, _ =>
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
            match cc (srcOf pattern) flags with
            | .error e => (.error e, st)
            | .ok q =>
              let p : PObj := ⟨st.next, q⟩
              let st := { st with next := st.next + 1 }
              match debugF flags with
              | .error e => (.error e, st)
              | .ok true => (.ok p, st)
              | .ok false =>
                match key with
                | some k => store k p { st with c1 := evict st.max1 st.c1 }
                | none => (.ok p, st)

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

/-- `_compile(pattern, flags).name(*rest)`: the compile, then the method. -/
def thenCall {α R : Type} (cc : Src → FV → Py Pat) (call : PObj → String → List (Arg α) → Py R)
    (st : St) (pattern : MArg) (flags : FArg) (name : String) (rest : List (Arg α)) : Py R × St :=
  match compileM cc st pattern flags with
  | (.error e, st) => (.error e, st)
  | (.ok o, st) => (call o name rest, st)

/-- `prefixmatch`, `fullmatch`, `search`, `findall`, `finditer`, `Lib/re/__init__.py:163-166`,
`171-174`, `176-179`, `272-280`, `282-287`: bind `(pattern, string, flags=0)`, then
`return _compile(pattern, flags).name(string)`. -/
def oneShot {α R : Type} [Inhabited α] (name : String) (cc : Src → FV → Py Pat)
    (call : PObj → String → List (Arg α) → Py R) (V : View α) (st : St) (args : List α)
    (kws : List (String × α)) : Py R × St :=
  match bindArgs (sig3 name) args kws with
  | .error e => (.error e, st)
  | .ok () =>
    let pattern := (pick args kws 0 "pattern").getD default
    let string := (pick args kws 1 "string").getD default
    let flags := pick args kws 2 "flags"
    thenCall cc call st (V.pat pattern) (flagsOr V flags) name [.val string]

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
def compileF {α : Type} [Inhabited α] (cc : Src → FV → Py Pat) (V : View α) (st : St)
    (args : List α) (kws : List (String × α)) : Py PObj × St :=
  match bindArgs ⟨"compile", ["pattern", "flags"], 1, false, []⟩ args kws with
  | .error e => (.error e, st)
  | .ok () =>
    compileM cc st (V.pat ((pick args kws 0 "pattern").getD default)) (flagsOr V (pick args kws 1 "flags"))

/-- `x is not _zero_sentinel` for a keyword-only value (`none`: not passed, the default sentinel). -/
def isSetB {α : Type} (V : View α) : Option α → Bool
  | some a => !V.isZs a
  | none => false

/-- A keyword-only value handed on: `_zero_sentinel` unless another object was passed. -/
def asArgO {α : Type} (V : View α) : Option α → Arg α
  | some a => if V.isZs a then .zs else .val a
  | none => .zs

/-- The `*args` handling of `sub`, `subn` and `split`, `Lib/re/__init__.py:192-208`: `first` is
`count` or `maxsplit`, `least` the number of required parameters. The values, `none` for
`_zero_sentinel`; then `warnings.warn(..., DeprecationWarning, stacklevel=2)` (`warn`, which raises
under an `error` filter) when `*args` is not empty. -/
def shuffle {α : Type} (V : View α) (warn : String → Py Unit) (fn first : String) (least : Nat)
    (args : List α) (kwFirst kwFlags : Option α) : Py (Arg α × Option α) :=
  match args with
  | [] => .ok (asArgO V kwFirst, kwFlags)
  | a :: rest =>
    if isSetB V kwFirst then .error (.typeError s!"{fn}() got multiple values for argument '{first}'")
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
      | .error e => .error e
      | .ok fl =>
        match warn s!"'{first}' is passed as positional argument" with
        | .error e => .error e
        | .ok () => .ok (if V.isZs a then .zs else .val a, fl)

/-- The flags `_compile` gets: a value that is `_zero_sentinel` is the `int` `0`. -/
def flagsZ {α : Type} (V : View α) : Option α → FArg
  | some a => if V.isZs a then .int 0 else V.flags a
  | none => .int 0

/-- `sub` and `subn`, `Lib/re/__init__.py:185-210` and `213-240`: bind
`(pattern, repl, string, *args, count=_zero_sentinel, flags=_zero_sentinel)`, sort out `*args`, then
`return _compile(pattern, flags).name(repl, string, count)`. -/
def subLike {α R : Type} [Inhabited α] (name : String) (cc : Src → FV → Py Pat)
    (call : PObj → String → List (Arg α) → Py R) (V : View α) (warn : String → Py Unit) (st : St)
    (args : List α) (kws : List (String × α)) : Py R × St :=
  match bindArgs ⟨name, ["pattern", "repl", "string"], 0, true, ["count", "flags"]⟩ args kws with
  | .error e => (.error e, st)
  | .ok () =>
    let pattern := (pick args kws 0 "pattern").getD default
    let repl := (pick args kws 1 "repl").getD default
    let string := (pick args kws 2 "string").getD default
    match shuffle V warn name "count" 3 (args.drop 3) (pickKw kws "count") (pickKw kws "flags") with
    | .error e => (.error e, st)
    | .ok (count, flags) =>
      thenCall cc call st (V.pat pattern) (flagsZ V flags) name [.val repl, .val string, count]

/-- `sub`, `Lib/re/__init__.py:185-210`. -/
def sub {α R : Type} [Inhabited α] := @subLike α R _ "sub"
/-- `subn`, `Lib/re/__init__.py:213-240`. -/
def subn {α R : Type} [Inhabited α] := @subLike α R _ "subn"

/-- `split`, `Lib/re/__init__.py:243-269`: bind
`(pattern, string, *args, maxsplit=_zero_sentinel, flags=_zero_sentinel)`, sort out `*args`, then
`return _compile(pattern, flags).split(string, maxsplit)`. -/
def split {α R : Type} [Inhabited α] (cc : Src → FV → Py Pat)
    (call : PObj → String → List (Arg α) → Py R) (V : View α) (warn : String → Py Unit) (st : St)
    (args : List α) (kws : List (String × α)) : Py R × St :=
  match bindArgs ⟨"split", ["pattern", "string"], 0, true, ["maxsplit", "flags"]⟩ args kws with
  | .error e => (.error e, st)
  | .ok () =>
    let pattern := (pick args kws 0 "pattern").getD default
    let string := (pick args kws 1 "string").getD default
    match shuffle V warn "split" "maxsplit" 2 (args.drop 2) (pickKw kws "maxsplit") (pickKw kws "flags") with
    | .error e => (.error e, st)
    | .ok (maxsplit, flags) =>
      thenCall cc call st (V.pat pattern) (flagsZ V flags) "split" [.val string, maxsplit]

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
`Objects/unicodeobject.c:3554-3575`. -/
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

/-- `getattr(p, name)` for a compiled pattern, `Modules/_sre/sre.c:3236-3260`, or another object
(its class), which has neither attribute. -/
def patAttr (p : Option Pat) (cls : String) (name : String) : Py PAttr :=
  match p with
  | some q =>
    if name = "pattern" then .ok (.src q.pattern)
    else if name = "flags" then .ok (.flags q.flags)
    else .error (.named "AttributeError" s!"'re.Pattern' object has no attribute '{name}'")
  | none => .error (.named "AttributeError" ("'" ++ cls ++ "' object has no attribute '" ++ name ++ "'"))

end PyLean.TextLibs.Re.Mod
