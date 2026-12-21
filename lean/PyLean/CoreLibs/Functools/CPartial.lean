import PyLean.CoreLibs.Functools.Partial

/-!
`partial_new` and `partial_call`, Modules/_functoolsmodule.c:161-322 and :591-675, with their twins `_partial_new` and
`partial.__call__`, Lib/functools.py:313-357 and :380-393, on objects whose keyword names are keys of a real dict.

The keyword dicts are lists of `(key, value)` in insertion order. A key is an exact `str` or a `str` subclass with its own
`__hash__` and `__eq__`. Inserting a key, as `PyDict_Merge` and `{**a, **b}` do, compares it with every stored key of the
same hash, in insertion order, which is the order of their slots on the probe chain; two exact `str` compare without
running code, any other pair runs `__eq__`, which can raise, and can change the world, here the `partial` object being
merged or called (`__setstate__`). Copying a dict clones its table and compares nothing: `PyDict_Copy`,
Objects/dictobject.c:4549-4564, through the fast copy of `copy_lock_held_untracked` :4490-4529, and `{**d}` into an empty
dict, `dict_dict_merge` :4178-4205. Both clone only a dict without (many) deleted entries; a stored keyword dict after
`del p.keywords[k]` is re-inserted instead, which compares its own colliding keys, and is out of scope.

Every object is a `PArg α`: `.ph` is the `Placeholder` singleton, which a call can also pass on.
-/

namespace PyLean.CoreLibs.Functools.CRow

open PyLean PyLean.CoreLibs.Functools

/-- The hash of a key: that of an exact `str` with this text, or another value of a user `__hash__`. A user hash is
taken to differ from every `str` hash: a collision of the two runs the same comparison as `.str`. -/
inductive KHash where
  | str (s : String)
  | user (h : Int)
  deriving Repr, DecidableEq

/-- A keyword name: identity, text, whether it is an exact `str`, and its hash. An exact `str` has `hash = .str s`. -/
structure KKey where
  id : Nat
  s : String
  exact : Bool
  hash : KHash
  deriving Repr, DecidableEq

/-- `PyObject_RichCompareBool(startkey, key, Py_EQ)` for a stored key and the key being inserted, when they are not both
exact `str`: the `__eq__` that runs, its truth value, and what it does to the world. -/
structure KEnv (σ : Type) where
  eq : KKey → KKey → σ → Py Bool × σ

/-- The lookup of `insertdict`, Objects/dictobject.c:2001-2049, through `do_lookup`, :1082-1123, and `compare_generic`,
:1182-1207: the
first stored key that is the same object, or of the same hash and equal. Two exact `str` are compared by `unicode_eq`. The
dict being filled is not reachable from Python, so the lookup never restarts. -/
def kFind {σ β : Type} (E : KEnv σ) (key : KKey) : List (KKey × β) → Nat → σ → Py (Option Nat) × σ
  | [], _, s => (.ok none, s)
  | (k, _) :: rest, i, s =>
    if k.id = key.id then (.ok (some i), s)
    else if k.hash ≠ key.hash then kFind E key rest (i + 1) s
    else if k.exact ∧ key.exact then
      if k.s = key.s then (.ok (some i), s) else kFind E key rest (i + 1) s
    else
      match E.eq k key s with
      | (.error e, s) => (.error e, s)
      | (.ok true, s) => (.ok (some i), s)
      | (.ok false, s) => kFind E key rest (i + 1) s

/-- A found entry keeps its key and takes the new value. -/
def setValAt {β : Type} : List (KKey × β) → Nat → β → List (KKey × β)
  | [], _, _ => []
  | (k, _) :: r, 0, v => (k, v) :: r
  | p :: r, n + 1, v => p :: setValAt r n v

/-- `insertdict`: replace the value of an equal key, or append. -/
def kInsert {σ β : Type} (E : KEnv σ) (d : List (KKey × β)) (key : KKey) (v : β) (s : σ) :
    Py (List (KKey × β)) × σ :=
  match kFind E key d 0 s with
  | (.error e, s) => (.error e, s)
  | (.ok (some i), s) => (.ok (setValAt d i v), s)
  | (.ok none, s) => (.ok (d ++ [(key, v)]), s)

/-- `dict_dict_merge(d, src, 1)`, Objects/dictobject.c:4170-4256, into a non-empty `d`: each item of `src` in order. -/
def kMergeLoop {σ β : Type} (E : KEnv σ) : List (KKey × β) → List (KKey × β) → σ → Py (List (KKey × β)) × σ
  | d, [], s => (.ok d, s)
  | d, (k, v) :: rest, s =>
    match kInsert E d k v s with
    | (.error e, s) => (.error e, s)
    | (.ok d, s) => kMergeLoop E d rest s

/-- `dict_dict_merge`: an empty `src` changes nothing, :4175-4177, and an empty target takes a clone of `src`, :4178-4203. -/
def kMerge {σ β : Type} (E : KEnv σ) (d src : List (KKey × β)) (s : σ) : Py (List (KKey × β)) × σ :=
  if src.isEmpty then (.ok d, s)
  else if d.isEmpty then (.ok src, s)
  else kMergeLoop E d src s

/-! ### Objects -/

/-- A callable, or what is in the place of one: any object, with `callable(x)` and whether its type supports vectorcall
(`PyVectorcall_Function(x) != NULL`), or a `partial` instance, of `partial` or of a subclass (`sub` is the identity of a
`__call__` it overrides), with its instance `__dict__` created or not, and its state. -/
inductive PFn (α : Type) where
  | obj (id : Nat) (callable : Bool) (vec : Bool)
  | part (sub : Option Nat) (dictSet : Bool) (fn : PFn α) (args : List (PArg α)) (kw : List (KKey × PArg α))
      (phcount : Int)
  deriving Repr, DecidableEq

def PFn.callable {α : Type} : PFn α → Bool
  | .obj _ c _ => c
  | .part .. => true

/-- The state of a `partial` object: `pto->fn`, `pto->args`, `pto->kw`, `pto->phcount`; in Python `func`, `args`,
`keywords` and `_phcount`. -/
structure PObj (α : Type) where
  fn : PFn α
  args : List (PArg α)
  kw : List (KKey × PArg α)
  phcount : Int
  deriving Repr, DecidableEq

/-- The state of a `partial` instance; another object has none, and then the world of the merge is never consulted. -/
def PFn.state {α : Type} : PFn α → PObj α
  | .part _ _ fn args kw ph => ⟨fn, args, kw, ph⟩
  | f => ⟨f, [], [], 0⟩

/-- A read past the end of the `new_args` tuple in the merge loop of `partial_new`, :269-272, which C does not check. -/
def oobReadNew : PyExc := .named "SIGSEGV" "read past the end of the new arguments"

/-! ### `partial_new` -/

/-- The first branch of the loop at Modules/_functoolsmodule.c:260-268: `i < npargs`. A stored placeholder takes
`new_args[j]` while `j < new_nargs`, and each one taken decrements `pto_phcount`. The result is the items, `j`, and
`pto_phcount`. -/
def newHead {α : Type} (new : List (PArg α)) : List (PArg α) → Nat → Int → List (PArg α) × Nat × Int
  | [], j, c => ([], j, c)
  | item :: rest, j, c =>
    match item, new[j]? with
    | .ph, some x =>
      let r := newHead new rest (j + 1) (c - 1)
      (x :: r.1, r.2)
    | _, _ =>
      let r := newHead new rest j c
      (item :: r.1, r.2)

/-- `k` reads `src[j]`, `src[j+1]`, ..., with no bound: `none` at the first read past the end. The second branch of the
loop at :269-272, and the second loop of `partial_call`, :655-660. -/
def readTail {β : Type} (src : List β) : Nat → Nat → Option (List β)
  | _, 0 => some []
  | j, k + 1 =>
    match src[j]? with
    | none => none
    | some x => (readTail src (j + 1) k).map (x :: ·)

/-- The number of placeholders among `new_args[0 .. new_nargs - 2]`, :239-245: the last one was checked at :187. -/
def countPhInit {α : Type} (args : List (PArg α)) : Nat := phCount args.dropLast

/-- The arguments of `partial_new`, Modules/_functoolsmodule.c:233-293: `ptoArgs` is the stored tuple of a `partial` taken
apart, `pph` its `pto_phcount`, trusted. The merge loop runs when `pto_phcount > 0 && new_nargs > 0`, :247-279, into a tuple of
`npargs + max(0, new_nargs - pto_phcount)` items; otherwise `new_args` alone, :280-283, or the two tuples concatenated,
:284-293. The count is
`pto_phcount`, decremented once per slot filled, plus the placeholders of `new_args`. -/
def cNewArgs {α : Type} (ptoArgs : Option (List (PArg α))) (pph : Int) (args : List (PArg α)) :
    Py (List (PArg α) × Int) :=
  let phcount := countPhInit args
  match ptoArgs with
  | some pa =>
    if pph > 0 ∧ !args.isEmpty then
      let extra : Nat := if (args.length : Int) > pph then (args.length - pph).toNat else 0
      let h := newHead args pa 0 pph
      match readTail args h.2.1 extra with
      | none => .error oobReadNew
      | some t => .ok (h.1 ++ t, h.2.2 + phcount)
    else .ok (pa ++ args, pph + phcount)
  | none => .ok (args, phcount)

/-- `partial_new`, Modules/_functoolsmodule.c:161-322. `func` is `none` when `args` has no first item. `type` is not
modelled: the new object is its state. A `partial` instance is taken apart only when its `__dict__` was never created,
:212-223, and then `pto_phcount` is the stored count, trusted. `E`'s world is the wrapped `partial`; C read `fn` at :218 and
stored it at :230, and built the arguments at :247-293, before the keywords are copied and merged, :306-314, so what
`__eq__` does to it there does not matter: the result keeps `fn` even when a key's `__eq__` replaces the wrapped
partial's `func`. The empty-dict tests of :295-305 make the keywords the call's `kw`, a reference or a copy, and otherwise
a copy of the stored ones with `kw` merged in, whose failure fails the call, :309-312. -/
def partialNewC {α : Type} (E : KEnv (PObj α)) (func : Option (PFn α)) (args : List (PArg α))
    (kw : List (KKey × PArg α)) : Py (PObj α) :=
  match func with
  | none => .error partialNoFuncC
  | some func =>
    if !func.callable then .error (.typeError "the first argument must be callable")
    else if trailingPh args then .error (.typeError trailingMsg)
    else if kw.any (fun p => isPh p.2) then .error (.typeError kwPhMsg)
    else
      let (ptoArgs, ptoKw, fn, pph) : Option (List (PArg α)) × List (KKey × PArg α) × PFn α × Int :=
        match func with
        | .part _ false fn pa pk pp => (some pa, pk, fn, pp)
        | f => (none, [], f, 0)
      match cNewArgs ptoArgs pph args with
      | .error e => .error e
      | .ok (targs, ph) =>
        let kwr : Py (List (KKey × PArg α)) :=
          if ptoKw.isEmpty then .ok kw else (kMerge E ptoKw kw func.state).1
        match kwr with
        | .error e => .error e
        | .ok k => .ok ⟨fn, targs, k, ph⟩

/-- Lines 329-344 of `_partial_new`, Lib/functools.py, for the arguments: `func._merger` is the merger of `func.args`,
which is what every constructor stores. `None` in its place is called when `_phcount` is not `0` but there are no
placeholders, which only `__setstate__` with a tuple subclass can store. -/
def pyNewArgs {α : Type} (pa : List (PArg α)) (pph : Int) (args : List (PArg α)) : Py (List (PArg α) × Int) :=
  if !args.isEmpty then
    let tot := pa ++ args
    if pph ≠ 0 then
      let nargs := args.length
      let tot := if (nargs : Int) < pph then tot ++ List.replicate (pph - nargs).toNat .ph else tot
      match (prepareMerger pa).2 with
      | none => .error (.typeError "'NoneType' object is not callable")
      | some order =>
        match itemget order tot with
        | .error e => .error e
        | .ok tot =>
          let tot := if (nargs : Int) > pph then tot ++ args.drop pph.toNat else tot
          .ok (tot, ((prepareMerger tot).1 : Int))
    else .ok (tot, ((prepareMerger tot).1 : Int))
  else .ok (pa, pph)

/-- `_partial_new`, Lib/functools.py:313-357, for `partial`. `isinstance(func, partial)` takes every `partial` apart,
with or without a `__dict__`. `{**func.keywords, **keywords}` at :345 runs the merge, and `func.func` is read after it,
at :346, from the world as `__eq__` left it. -/
def partialNewPy {α : Type} (E : KEnv (PObj α)) (func : Option (PFn α)) (args : List (PArg α))
    (kw : List (KKey × PArg α)) : Py (PObj α) :=
  match func with
  | none => .error partialNoFuncPy
  | some func =>
    if !func.callable then .error (.typeError "the first argument must be callable")
    else if trailingPh args then .error (.typeError trailingMsg)
    else if kw.any (fun p => isPh p.2) then .error (.typeError kwPhMsg)
    else
      match func with
      | .part _ _ _ pa pk pp =>
        match pyNewArgs pa pp args with
        | .error e => .error e
        | .ok (tot, ph) =>
          match kMerge E pk kw func.state with
          | (.error e, _) => .error e
          | (.ok k, w) => .ok ⟨w.fn, tot, k, ph⟩
      | f => .ok ⟨f, args, kw, ((prepareMerger args).1 : Int)⟩

/-! ### `partial_call` -/

/-- A completed call of the wrapped object: which object, with which positional and keyword arguments. -/
structure CallRec (α : Type) where
  fn : PFn α
  args : List (PArg α)
  kw : List (KKey × PArg α)
  deriving Repr, DecidableEq

/-- `missing positional arguments` with C's `%zd` of `pto_phcount`. -/
def missingMsgI (ph : Int) (got : Nat) : String :=
  s!"missing positional arguments in 'partial' call; expected at least {ph}, got {got}"

/-- The first loop of the merge, Modules/_functoolsmodule.c:645-653: each stored placeholder takes `args[j]`, with no bound
on `j`; `none` at a read past the end of the call's arguments. -/
def callHead {α : Type} (args : List (PArg α)) : List (PArg α) → Nat → Option (List (PArg α) × Nat)
  | [], j => some ([], j)
  | item :: rest, j =>
    match item with
    | .ph =>
      match args[j]? with
      | none => none
      | some a => (callHead args rest (j + 1)).map (fun r => (a :: r.1, r.2))
    | .val _ => (callHead args rest j).map (fun r => (item :: r.1, r.2))

/-- `partial_call`, Modules/_functoolsmodule.c:591-675. `pto->phcount` is read at :600, before the keywords are merged;
`pto->args` at :634 and :642, and `pto->fn` at :671, after. A merge runs only when there are stored keywords, and then on a
copy, :618-628; `E`'s world is the object itself, so a re-entrant `__setstate__` in a key's `__eq__` shows. With no stored
placeholders the stored tuple is concatenated as it is, :662-669. The result is the call of `pto->fn`, and the object as
the merge left it. -/
def partialCallC {α : Type} (E : KEnv (PObj α)) (p : PObj α) (args : List (PArg α)) (kwargs : List (KKey × PArg α)) :
    Py (CallRec α) × PObj α :=
  let nargs := args.length
  let ph := p.phcount
  if (nargs : Int) < ph then (.error (.typeError (missingMsgI ph nargs)), p)
  else
    let (kwr, p) : Py (List (KKey × PArg α)) × PObj α :=
      if p.kw.isEmpty then (.ok kwargs, p) else kMerge E p.kw kwargs p
    match kwr with
    | .error e => (.error e, p)
    | .ok totKw =>
      if ph ≠ 0 then
        let ptoN := p.args.length
        match callHead args p.args 0 with
        | none => (.error oobRead, p)
        | some (h, j) =>
          match readTail args j ((ptoN + nargs : Int) - ph - ptoN).toNat with
          | none => (.error oobRead, p)
          | some t => (.ok ⟨p.fn, h ++ t, totKw⟩, p)
      else (.ok ⟨p.fn, p.args ++ args, totKw⟩, p)

/-- `partial.__call__`, Lib/functools.py:380-393: `_phcount`, the merger and `args` are read first, :381-384, then the
keywords are merged, :392, and `self.func` is read for the call, :393. `self._merger` is the merger of `self.args`. -/
def partialCallPy {α : Type} (E : KEnv (PObj α)) (p : PObj α) (args : List (PArg α)) (kwargs : List (KKey × PArg α)) :
    Py (CallRec α) × PObj α :=
  let phcount := p.phcount
  let r : Py (List (PArg α) × List (PArg α)) :=
    if phcount ≠ 0 then
      match (prepareMerger p.args).2 with
      | none => .error (.typeError "'NoneType' object is not callable")
      | some order =>
        match itemget order (p.args ++ args) with
        | .error _ => .error (.typeError (missingMsgI phcount args.length))
        | .ok pto => .ok (pto, args.drop phcount.toNat)
    else .ok (p.args, args)
  match r with
  | .error e => (.error e, p)
  | .ok (ptoArgs, rest) =>
    match kMerge E p.kw kwargs p with
    | (.error e, p) => (.error e, p)
    | (.ok kw, p) => (.ok ⟨p.fn, ptoArgs ++ rest, kw⟩, p)

end PyLean.CoreLibs.Functools.CRow
