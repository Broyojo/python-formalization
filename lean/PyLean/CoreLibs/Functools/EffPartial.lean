import PyLean.CoreLibs.Functools.Eff

/-!
`_partial_new`, `_partial_repr`, `partial.__setstate__` and `_unwrap_partialmethod` of Lib/functools.py over any world
(`Eff.lean`): the mirrors, and what they do on every path. The C twin of `partial` is modelled in `CPartial.lean`.
-/

namespace PyLean.CoreLibs.Functools.Eff

open PyLean PyLean.CoreLibs.Functools

section
variable {σ : Type}

/-! ### `_partial_new`, Lib/functools.py:313-357 -/

/-- Lib/functools.py:350-357. -/
def storePartial (W : EWorld σ) (cls func args keywords phcount merger : Ref) : EM σ Ref := do
  let self ← W.call (W.glob "object.__new__") [cls] []
  W.setattr self "func" func
  W.setattr self "args" args
  W.setattr self "keywords" keywords
  W.setattr self "_phcount" phcount
  W.setattr self "_merger" merger
  pure self

/-- `phcount, merger = _partial_prepare_merger(args)`; that function is mirrored in `Partial.lean`. -/
def prepareE (W : EWorld σ) (args : Ref) : EM σ (Ref × Ref) := do
  let r ← W.call (W.glob "_partial_prepare_merger") [args] []
  W.unpack2 r

/-- Lib/functools.py:334-341, `if pto_phcount:` with `args` not empty: `tup` is the tuple `args`, `n` its length. -/
def mergeStored (W : EWorld σ) (func ph tot tup : Ref) (n : Nat) : EM σ Ref := do
  let lt ← W.cmp .lt (W.int n) ph
  let tot ← (do
    if ← W.truth lt then
      let one ← W.make (.tuple [W.glob "Placeholder"])
      let d ← W.binop "-" ph (W.int n)
      let pad ← W.binop "*" one d
      W.binop "+=" tot pad
    else pure tot)
  let merger ← W.getattr func "_merger"
  let tot ← W.call merger [tot] []
  let gt ← W.cmp .gt (W.int n) ph
  if ← W.truth gt then
    let rest ← W.sliceFrom tup ph
    W.binop "+=" tot rest
  else pure tot

/-- `_partial_new(cls, func, *args, **keywords)`. -/
def partialNewE (W : EWorld σ) (cls func : Ref) (args : List Ref) (kw : List (String × Ref)) : EM σ Ref := do
  let tup ← W.make (.tuple args)
  let keywords ← W.make (.kwdict kw)
  let base ← (do
    if ← W.issub cls .partialObj then
      if ← W.isCallable func then pure Kind.partialObj
      else raise (.typeError "the first argument must be callable")
    else if ← (do if ← W.isCallable func then pure true else hasattr W func "__get__") then pure Kind.partialmethodObj
    else
      let r ← W.repr func
      raise (.typeError s!"the first argument {r} must be a callable or a descriptor"))
  if args.getLast? = some (W.glob "Placeholder") then raise (.typeError trailingMsg) else
  if W.glob "Placeholder" ∈ kw.map (·.2) then raise (.typeError kwPhMsg) else
  if ← W.isinst func base then
    let ph ← W.getattr func "_phcount"
    let tot ← W.getattr func "args"
    let (tot, ph, merger) ← (do
      if args ≠ [] then
        let tot ← W.binop "+=" tot tup
        let tot ← (do if ← W.truth ph then mergeStored W func ph tot tup args.length else pure tot)
        let (ph, merger) ← prepareE W tot
        pure (tot, ph, merger)
      else
        let merger ← W.getattr func "_merger"
        pure (tot, ph, merger))
    let stored ← W.getattr func "keywords"
    let keywords ← W.mergeDicts stored keywords
    let func ← W.getattr func "func"
    storePartial W cls func tot keywords ph merger
  else
    let (ph, merger) ← prepareE W tup
    storePartial W cls func tup keywords ph merger

/-! ### `_partial_repr`, Lib/functools.py:359-366 -/

/-- `f(x)` for `list.extend`. When `f` runs in a `map` (`viaMap`), its `StopIteration` is taken for the end of the `map`:
`none`. -/
def itemE (viaMap : Bool) (f : Ref → EM σ String) (x : Ref) : EM σ (Option String) := fun s =>
  match f x s with
  | (.ok t, s) => (.ok (some t), s)
  | (.error e, s) => if viaMap = true ∧ e = .stopIteration then (.ok none, s) else (.error e, s)

/-- The texts `f(x)` for the `x` of an iterator `it`; `modelFuel` when it has more items than the first argument. -/
def drainE (W : EWorld σ) (viaMap : Bool) (f : Ref → EM σ String) (it : Ref) : Nat → EM σ (List String)
  | 0 => raise .modelFuel
  | n + 1 => do
    match ← W.next it with
    | none => pure []
    | some x =>
      match ← itemE viaMap f x with
      | none => pure []
      | some t =>
        let ts ← drainE W viaMap f it n
        pure (t :: ts)

/-- `f"{k}={v!r}"` of an item `(k, v)`. -/
def kwText (W : EWorld σ) (item : Ref) : EM σ String := do
  let (k, v) ← W.unpack2 item
  let t ← W.format k
  let u ← W.repr v
  pure (t ++ "=" ++ u)

/-- `_partial_repr(self)`. -/
def partialReprE (W : EWorld σ) (self : Ref) (fuel : Nat) : EM σ String := do
  let cls ← W.type self
  let module ← W.getattr cls "__module__"
  let qualname ← W.getattr cls "__qualname__"
  let func ← W.getattr self "func"
  let r ← W.repr func
  let args ← W.getattr self "args"
  let it ← W.iter args
  let rs ← drainE W true W.repr it fuel
  let kws ← W.getattr self "keywords"
  let items ← W.getattr kws "items"
  let view ← W.call items [] []
  let it ← W.iter view
  let ks ← inGen (drainE W false (kwText W) it fuel)
  let m ← W.format module
  let q ← W.format qualname
  pure (m ++ "." ++ q ++ "(" ++ ", ".intercalate (r :: rs ++ ks) ++ ")")

/-! ### `partial.__setstate__`, Lib/functools.py:404-432 -/

/-- `type(o) is C`. -/
def EWorld.isExactly (W : EWorld σ) (o : Ref) (c : String) : EM σ Bool := fun s => (.ok (decide (W.typeOf o s = W.glob c)), s)

/-- `partial.__setstate__(self, state)`. -/
def setstateE (W : EWorld σ) (self state : Ref) : EM σ Unit := do
  if !(← W.isinst state .tuple) then raise (.typeError "argument to __setstate__ must be a tuple") else
  if (← W.len state) ≠ 4 then
    let n ← W.len state
    raise (.typeError s!"expected 4 items in state, got {n}")
  else
  let (func, args, kwds, ns) ← W.unpack4 state
  let bad ← (do
    if !(← W.isCallable func) then pure true
    else if !(← W.isinst args .tuple) then pure true
    else if ← (do if kwds ≠ W.none then pure (!(← W.isinst kwds .dict)) else pure false) then pure true
    else if ns ≠ W.none then pure (!(← W.isinst ns .dict)) else pure false)
  if bad then raise (.typeError invalidState) else
  let trailing ← (do
    if ← W.truth args then
      let last ← W.item args (W.int (-1))
      pure (decide (last = W.glob "Placeholder"))
    else pure false)
  if trailing then raise (.typeError trailingMsg) else
  let (ph, merger) ← prepareE W args
  let args ← W.call (W.glob "tuple") [args] []
  let kwds ← (do
    if kwds = W.none then W.make .dict
    else if !(← W.isExactly kwds "dict") then W.call (W.glob "dict") [kwds] []
    else pure kwds)
  let ns ← (if ns = W.none then W.make .dict else pure ns)
  W.setattr self "__dict__" ns
  W.setattr self "func" func
  W.setattr self "args" args
  W.setattr self "keywords" kwds
  W.setattr self "_phcount" ph
  W.setattr self "_merger" merger

/-! ### `_unwrap_partialmethod`, Lib/functools.py:505-514 -/

/-- `while <test on f>: f = <next>`, `step f` giving the next `f`, or `none` when the test is false. -/
def whileE (step : Ref → EM σ (Option Ref)) : Nat → Ref → EM σ Ref
  | 0, _ => raise .modelFuel
  | n + 1, f => do
    match ← step f with
    | none => pure f
    | some g => whileE step n g

/-- Lib/functools.py:509-510. The attribute is read again when the test on the first read is true. -/
def stepMarked (W : EWorld σ) (f : Ref) : EM σ (Option Ref) := do
  let m ← getattrD W f "__partialmethod__" W.none
  if ← W.isinst m .partialmethodObj then
    let g ← W.getattr f "__partialmethod__"
    pure (some g)
  else pure none

/-- Lib/functools.py:511-512, and with `partialObj` :500-501. -/
def stepFunc (W : EWorld σ) (K : Kind) (f : Ref) : EM σ (Option Ref) := do
  if ← W.isinst f K then
    let g ← W.getattr f "func"
    pure (some g)
  else pure none

/-- The body of the outer loop, Lib/functools.py:509-513. -/
def unwrapRound (W : EWorld σ) (n : Nat) (f : Ref) : EM σ Ref := do
  let f ← whileE (stepMarked W) n f
  let f ← whileE (stepFunc W .partialmethodObj) n f
  whileE (stepFunc W .partialObj) n f

/-- `while func is not prev`. -/
def unwrapLoop (W : EWorld σ) : Nat → Ref → Ref → EM σ Ref
  | 0, _, _ => raise .modelFuel
  | n + 1, prev, f =>
    if f = prev then pure f
    else do
      let g ← unwrapRound W n f
      unwrapLoop W n f g

/-- `_unwrap_partialmethod(func)`. -/
def unwrapPmE (W : EWorld σ) (fuel : Nat) (f : Ref) : EM σ Ref := unwrapLoop W fuel W.none f

/-! ### What they do -/

/-- With enough fuel, and any more, the outcome is `out`. -/
def Gives {α : Type} (f : Nat → EM σ α) (s : σ) (out : Py α × σ) : Prop := ∃ n0, ∀ n, n0 ≤ n → f n s = out

/-- `partial(func, *args, **kw)` and `partialmethod(...)`: `_partial_new`, on every path and in every world, `cls` being
`partial`, `partialmethod` or a subclass of one.

* The checks come first, in this order, and nothing is stored before them: `func` not callable (for `partialmethod`, and
  without `__get__` too, with its `repr` in the text); the last positional argument is `Placeholder`; a keyword is
  `Placeholder`. The last two are the same for both classes.
* `func` that is no `partial` (for `partialmethod`, no `partialmethod`: a `partial` there is left as it is): the new
  object stores `func` itself, the tuple of the arguments, the dict of the keywords, and what `_partial_prepare_merger`
  gives for that tuple.
* Otherwise `func` is taken apart by its attributes `_phcount`, `args`, `_merger`, `keywords` and `func`, whatever class or
  `__dict__` it has. Without new arguments its `args`, `_phcount` and `_merger` are stored. With them, `args` is extended;
  when `_phcount` is true, missing arguments are `Placeholder`s, `_merger` puts the new ones in the places of the
  placeholders, and those beyond `_phcount` follow; and a merger is prepared for the result. The keywords are
  `{**func.keywords, **keywords}`, for both classes, and the function is `func.func`.
* The first operation that raises, a read of any of those attributes included, ends it with that exception. -/
def PartialNewIs (new : {σ : Type} → EWorld σ → Ref → Ref → List Ref → List (String × Ref) → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (cls func : Ref) (args : List Ref) (kw : List (String × Ref)) (s0 : σ),
    let P := W.glob "Placeholder"
    let r := new W cls func args kw s0
    let tup := W.new (.tuple args) s0
    let kws := W.new (.kwdict kw) tup.2
    -- after the check of `func`, for the class `K`
    let rest (K : Kind) (s : σ) : Prop :=
      (args.getLast? = some P → r = (.error (.typeError "trailing Placeholders are not allowed"), s)) ∧
      (args.getLast? ≠ some P → (∃ k, (k, P) ∈ kw) →
        r = (.error (.typeError "Placeholder cannot be passed as a keyword argument"), s)) ∧
      (args.getLast? ≠ some P → (∀ k, (k, P) ∉ kw) →
        Then (W.isinst func K s) r fun nested s =>
          (nested = false → Then (prepareE W tup.1 s) r fun p s => r = storePartial W cls func tup.1 kws.1 p.1 p.2 s) ∧
          (nested = true →
            Then (W.getattr func "_phcount" s) r fun ph s =>
            Then (W.getattr func "args" s) r fun stored s =>
            let finish (tot ph merger : Ref) (s : σ) : Prop :=
              Then (W.getattr func "keywords" s) r fun d s =>
              Then (W.mergeDicts d kws.1 s) r fun d s =>
              Then (W.getattr func "func" s) r fun inner s => r = storePartial W cls inner tot d ph merger s
            (args = [] → Then (W.getattr func "_merger" s) r fun merger s => finish stored ph merger s) ∧
            (args ≠ [] →
              Then (W.binop "+=" stored tup.1 s) r fun tot s =>
              Then (W.truth ph s) r fun hasPh s =>
              let prepared (tot : Ref) (s : σ) : Prop :=
                Then (prepareE W tot s) r fun p s => finish tot p.1 p.2 s
              (hasPh = false → prepared tot s) ∧
              (hasPh = true →
                Then (W.cmp .lt (W.int args.length) ph s) r fun c s =>
                Then (W.truth c s) r fun few s =>
                let merged (tot : Ref) (s : σ) : Prop :=
                  Then (W.getattr func "_merger" s) r fun m s =>
                  Then (W.call m [tot] [] s) r fun tot s =>
                  Then (W.cmp .gt (W.int args.length) ph s) r fun c s =>
                  Then (W.truth c s) r fun many s =>
                  (many = false → prepared tot s) ∧
                  (many = true →
                    Then (W.sliceFrom tup.1 ph s) r fun beyond s =>
                    Then (W.binop "+=" tot beyond s) r fun tot s => prepared tot s)
                (few = false → merged tot s) ∧
                (few = true →
                  let one := W.new (.tuple [P]) s
                  Then (W.binop "-" ph (W.int args.length) one.2) r fun d s =>
                  Then (W.binop "*" one.1 d s) r fun pad s =>
                  Then (W.binop "+=" tot pad s) r fun tot s => merged tot s)))))
    Then (W.issub cls .partialObj kws.2) r fun isPartial s =>
      (isPartial = true →
        (W.callable func s = false → r = (.error (.typeError "the first argument must be callable"), s)) ∧
        (W.callable func s = true → rest .partialObj s)) ∧
      (isPartial = false →
        (W.callable func s = true → rest .partialmethodObj s) ∧
        (W.callable func s = false →
          (∀ g s1, W.getattr func "__get__" s = (.ok g, s1) → rest .partialmethodObj s1) ∧
          (∀ e s1, W.getattr func "__get__" s = (.error e, s1) →
            (W.isAttr e = false → r = (.error e, s1)) ∧
            (W.isAttr e = true → Then (W.repr func s1) r fun t s =>
              r = (.error (.typeError ("the first argument " ++ t ++ " must be a callable or a descriptor")), s)))))

/-- What `storePartial` does: a new instance, whose five attributes are set in this order; it is the result. -/
def PartialStoreIs (store : {σ : Type} → EWorld σ → Ref → Ref → Ref → Ref → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (cls func args keywords phcount merger : Ref) (s : σ),
    let r := store W cls func args keywords phcount merger s
    Then (W.call (W.glob "object.__new__") [cls] [] s) r fun self s =>
    Then (W.setattr self "func" func s) r fun _ s =>
    Then (W.setattr self "args" args s) r fun _ s =>
    Then (W.setattr self "keywords" keywords s) r fun _ s =>
    Then (W.setattr self "_phcount" phcount s) r fun _ s =>
    Then (W.setattr self "_merger" merger s) r fun _ s => r = (.ok self, s)

def PartialNewBody : Prop :=
  PartialNewIs (fun {_} W c f a k => partialNewE W c f a k) ∧ PartialStoreIs (fun {_} W c f a k p m => storePartial W c f a k p m)

/-- The texts `f` gives for the items of the iterator `it`, up to its end, or, when `f` runs in a `map`, up to the first
`StopIteration` of `f`. -/
inductive Drained (W : EWorld σ) (viaMap : Bool) (f : Ref → EM σ String) (it : Ref) : List String → σ → σ → Prop
  | done {s s'} : W.next it s = (.ok none, s') → Drained W viaMap f it [] s s'
  | cut {x s s1 s'} : viaMap = true → W.next it s = (.ok (some x), s1) → f x s1 = (.error .stopIteration, s') →
      Drained W viaMap f it [] s s'
  | more {x t ts s s1 s2 s'} : W.next it s = (.ok (some x), s1) → f x s1 = (.ok t, s2) → Drained W viaMap f it ts s2 s' →
      Drained W viaMap f it (t :: ts) s s'

/-- `next` or `f` raises `e` at some item; not a `StopIteration` of `f` in a `map`. -/
inductive DrainFails (W : EWorld σ) (viaMap : Bool) (f : Ref → EM σ String) (it : Ref) (e : PyExc) : σ → σ → Prop
  | next {s s'} : W.next it s = (.error e, s') → DrainFails W viaMap f it e s s'
  | item {x s s1 s'} : ¬(viaMap = true ∧ e = .stopIteration) → W.next it s = (.ok (some x), s1) → f x s1 = (.error e, s') →
      DrainFails W viaMap f it e s s'
  | later {x t s s1 s2 s'} : W.next it s = (.ok (some x), s1) → f x s1 = (.ok t, s2) → DrainFails W viaMap f it e s2 s' →
      DrainFails W viaMap f it e s s'

/-- The text of one keyword: the key formatted, then the `repr` of the value, the first exception coming out. -/
def KwTextIs (kt : {σ : Type} → EWorld σ → Ref → EM σ String) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (item : Ref) (s : σ),
    let r := kt W item s
    Then (W.unpack2 item s) r fun p s => Then (W.format p.1 s) r fun t s => Then (W.repr p.2 s) r fun u s =>
      r = (.ok (t ++ "=" ++ u), s)

/-- `repr` of a `partial` or a `partialmethod` in Python, inside `recursive_repr`: `module.qualname(func, args..., k=v...)`.

* In this order: the class's `__module__` and `__qualname__`; `self.func` and its `repr`; `self.args`, read after that `repr`
  ran, and the `repr` of each item; `self.keywords`, read after those, and for each item of its `items()` the text of
  `KwTextIs`; then the two names are formatted. So code run by a `repr` that replaces the arguments or keywords of this
  object, or changes the dict during the loop, shows in what is read after it.
* An exception of any of these, the `RuntimeError` of `next` on a dict that changed size, a `repr` or a format included, is
  the outcome, and nothing after it runs. Two exceptions to that: a `StopIteration` of the `repr` of an argument ends the
  arguments, silently, since `map` lets it through to `list.extend` (`Drained.cut`); one of a keyword comes out as a
  `RuntimeError`, since the texts are made in a generator expression (`genExc`). -/
def PartialReprIs (rep : {σ : Type} → EWorld σ → Ref → Nat → EM σ String) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (self : Ref) (s0 : σ),
    let T := W.typeOf self s0
    let G (out : Py String × σ) : Prop := Gives (rep W self) s0 out
    -- the next operation: its exception is the outcome
    let Next {α : Type} (o : Py α × σ) (k : α → σ → Prop) : Prop :=
      (∀ e s, o = (.error e, s) → G (.error e, s)) ∧ ∀ a s, o = (.ok a, s) → k a s
    Next (W.getattr T "__module__" s0) fun m s =>
    Next (W.getattr T "__qualname__" s) fun q s =>
    Next (W.getattr self "func" s) fun f s =>
    Next (W.repr f s) fun fr s =>
    Next (W.getattr self "args" s) fun a s =>
    Next (W.iter a s) fun it s =>
    (∀ e s', DrainFails W true W.repr it e s s' → G (.error e, s')) ∧
    ∀ rs s', Drained W true W.repr it rs s s' →
    Next (W.getattr self "keywords" s') fun k s =>
    Next (W.getattr k "items" s) fun i s =>
    Next (W.call i [] [] s) fun v s =>
    Next (W.iter v s) fun it s =>
    (∀ e s', DrainFails W false (kwText W) it e s s' → G (.error (genExc e), s')) ∧
    ∀ ks s', Drained W false (kwText W) it ks s s' →
    Next (W.format m s') fun mt s =>
    Next (W.format q s) fun qt s =>
      G (.ok (mt ++ "." ++ qt ++ "(" ++ ", ".intercalate (fr :: rs ++ ks) ++ ")"), s)

def PartialReprBody : Prop := PartialReprIs (fun {_} W self n => partialReprE W self n) ∧ KwTextIs (fun {_} W i => kwText W i)

/-- `partial.__setstate__(self, state)`, on every path and in every world.

* `state` that is no `tuple` (by `isinstance`) is a `TypeError`. A `len` other than 4 is one that shows `len(state)`, asked
  again; a tuple subclass can answer both and its iteration as it likes. Then four values are unpacked.
* `func` must be callable, `args` a `tuple` by `isinstance`, and `kwds` and `namespace` each `None` or a `dict` by
  `isinstance`, tested in this order: else "invalid partial state". `args` true with `args[-1]` the `Placeholder` is the
  other `TypeError`.
* `_partial_prepare_merger(args)` then sees the `args` of the state, before `tuple(args)` is taken of it. `kwds` is a new
  dict for `None`, the same object when its type is exactly `dict`, else `dict(kwds)`; the namespace is a new dict for
  `None`, else the same object.
* Only then is `self` changed: `__dict__`, `func`, `args`, `keywords`, `_phcount`, `_merger`, in this order. So every failure
  before leaves no attribute of `self` set: the outcome is there, in the state the failing operation left. -/
def SetstateIs (ss : {σ : Type} → EWorld σ → Ref → Ref → EM σ Unit) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (self state : Ref) (s : σ),
    let r := ss W self state s
    let invalid (s : σ) : Prop := r = (.error (.typeError "invalid partial state"), s)
    Then (W.isinst state .tuple s) r fun isTuple s =>
    (isTuple = false → r = (.error (.typeError "argument to __setstate__ must be a tuple"), s)) ∧
    (isTuple = true →
      Then (W.len state s) r fun n s =>
      (n ≠ 4 → Then (W.len state s) r fun n s =>
        r = (.error (.typeError ("expected 4 items in state, got " ++ toString n)), s)) ∧
      (n = 4 →
        Then (W.unpack4 state s) r fun v s =>
        let func := v.1
        let args := v.2.1
        let kwds := v.2.2.1
        let ns := v.2.2.2
        (W.callable func s = false → invalid s) ∧
        (W.callable func s = true →
          Then (W.isinst args .tuple s) r fun ok s =>
          (ok = false → invalid s) ∧
          (ok = true →
            let valid (s : σ) : Prop :=
              Then (W.truth args s) r fun some s =>
              let store (s : σ) : Prop :=
                Then (prepareE W args s) r fun p s =>
                Then (W.call (W.glob "tuple") [args] [] s) r fun args s =>
                let set (kwds : Ref) (s : σ) : Prop :=
                  let n := if ns = W.none then W.new .dict s else (ns, s)
                  Then (W.setattr self "__dict__" n.1 n.2) r fun _ s =>
                  Then (W.setattr self "func" func s) r fun _ s =>
                  Then (W.setattr self "args" args s) r fun _ s =>
                  Then (W.setattr self "keywords" kwds s) r fun _ s =>
                  Then (W.setattr self "_phcount" p.1 s) r fun _ s =>
                  r = W.setattr self "_merger" p.2 s
                (kwds = W.none → set (W.new .dict s).1 (W.new .dict s).2) ∧
                (kwds ≠ W.none → W.typeOf kwds s = W.glob "dict" → set kwds s) ∧
                (kwds ≠ W.none → W.typeOf kwds s ≠ W.glob "dict" →
                  Then (W.call (W.glob "dict") [kwds] [] s) r fun kwds s => set kwds s)
              (some = false → store s) ∧
              (some = true → Then (W.item args (W.int (-1)) s) r fun last s =>
                (last = W.glob "Placeholder" → r = (.error (.typeError "trailing Placeholders are not allowed"), s)) ∧
                (last ≠ W.glob "Placeholder" → store s))
            let checkNs (s : σ) : Prop :=
              (ns = W.none → valid s) ∧
              (ns ≠ W.none → Then (W.isinst ns .dict s) r fun ok s => (ok = false → invalid s) ∧ (ok = true → valid s))
            (kwds = W.none → checkNs s) ∧
            (kwds ≠ W.none → Then (W.isinst kwds .dict s) r fun ok s =>
              (ok = false → invalid s) ∧ (ok = true → checkNs s))))))

def SetstateBody : Prop := SetstateIs (fun {_} W self state => setstateE W self state)

/-- The loop `while <test on f>: f = <next>` ends at `g`. -/
inductive Walk (step : Ref → EM σ (Option Ref)) : Ref → σ → Ref → σ → Prop
  | stop {f s s'} : step f s = (.ok none, s') → Walk step f s f s'
  | go {f g h s s1 s'} : step f s = (.ok (some g), s1) → Walk step g s1 h s' → Walk step f s h s'

/-- It ends in the exception `e`. -/
inductive WalkFails (step : Ref → EM σ (Option Ref)) (e : PyExc) : Ref → σ → σ → Prop
  | here {f s s'} : step f s = (.error e, s') → WalkFails step e f s s'
  | go {f g s s1 s'} : step f s = (.ok (some g), s1) → WalkFails step e g s1 s' → WalkFails step e f s s'

/-- The three inner loops from `f`, one after the other, end at `g`: `__partialmethod__` while it is a `partialmethod`, then
`func` of a `partialmethod`, then `func` of a `partial`. -/
def Round (W : EWorld σ) (f : Ref) (s : σ) (g : Ref) (s' : σ) : Prop :=
  ∃ f1 s1 f2 s2, Walk (stepMarked W) f s f1 s1 ∧ Walk (stepFunc W .partialmethodObj) f1 s1 f2 s2 ∧
    Walk (stepFunc W .partialObj) f2 s2 g s'

/-- One of the three raises `e`. -/
def RoundFails (W : EWorld σ) (e : PyExc) (f : Ref) (s s' : σ) : Prop :=
  WalkFails (stepMarked W) e f s s' ∨
  (∃ f1 s1, Walk (stepMarked W) f s f1 s1 ∧ WalkFails (stepFunc W .partialmethodObj) e f1 s1 s') ∨
  (∃ f1 s1 f2 s2, Walk (stepMarked W) f s f1 s1 ∧ Walk (stepFunc W .partialmethodObj) f1 s1 f2 s2 ∧
    WalkFails (stepFunc W .partialObj) e f2 s2 s')

/-- Rounds from `f`, up to one that ends where it began, whose object is the result, or to an exception. -/
inductive Unwraps (W : EWorld σ) : Ref → σ → Py Ref × σ → Prop
  | same {f s s'} : Round W f s f s' → Unwraps W f s (.ok f, s')
  | fails {f s s' e} : RoundFails W e f s s' → Unwraps W f s (.error e, s')
  | next {f g s s1 out} : Round W f s g s1 → g ≠ f → Unwraps W g s1 out → Unwraps W f s out

/-- `_unwrap_partialmethod(func)`, on every path and in every world.

* `None` is returned at once. Otherwise rounds of the three loops run (`Unwraps`), an object that is both, a `partial` with a
  `__partialmethod__` attribute say, going by `__partialmethod__` first; the result is the object at which a whole round
  changes nothing, and an exception of any read or `isinstance` comes out.
* One step of a loop: `stepMarked` reads `__partialmethod__`, an `AttributeError` meaning `None`, and when that is a
  `partialmethod` takes the attribute again, so another object, or an exception, of the second read is what counts;
  `stepFunc` takes `func`.
* It does not always end: from a `partial` whose `func` is itself, which `__setstate__` can make, with no
  `__partialmethod__`, no amount of steps gives a result. -/
def UnwrapPmIs (u : {σ : Type} → EWorld σ → Nat → Ref → EM σ Ref) (marked : {σ : Type} → EWorld σ → Ref → EM σ (Option Ref))
    (inner : {σ : Type} → EWorld σ → Kind → Ref → EM σ (Option Ref)) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (f : Ref) (s : σ),
    Gives (fun n => u W n W.none) s (.ok W.none, s) ∧
    (∀ out, f ≠ W.none → Unwraps W f s out → Gives (fun n => u W n f) s out) ∧
    (let r := marked W f s
     let tested (m : Ref) (s : σ) : Prop := Then (W.isinst m .partialmethodObj s) r fun b s =>
       (b = false → r = (.ok none, s)) ∧
       (b = true → Then (W.getattr f "__partialmethod__" s) r fun g s => r = (.ok (some g), s))
     (∀ m s1, ReadsOr W f "__partialmethod__" W.none m s s1 → tested m s1) ∧
     (∀ e s1, W.getattr f "__partialmethod__" s = (.error e, s1) → W.isAttr e = false → r = (.error e, s1))) ∧
    (∀ K, let r := inner W K f s
     Then (W.isinst f K s) r fun b s => (b = false → r = (.ok none, s)) ∧
       (b = true → Then (W.getattr f "func" s) r fun g s => r = (.ok (some g), s))) ∧
    (f ≠ W.none → W.getattr f "__partialmethod__" s = (.error (.named "AttributeError" ""), s) →
      W.isinst W.none .partialmethodObj s = (.ok false, s) → W.isinst f .partialmethodObj s = (.ok false, s) →
      W.isinst f .partialObj s = (.ok true, s) → W.getattr f "func" s = (.ok f, s) →
      ∀ n, u W n f s = (.error .modelFuel, s))

def UnwrapPmBody : Prop :=
  UnwrapPmIs (fun {_} W n f => unwrapPmE W n f) (fun {_} W f => stepMarked W f) (fun {_} W K f => stepFunc W K f)

end

end PyLean.CoreLibs.Functools.Eff
