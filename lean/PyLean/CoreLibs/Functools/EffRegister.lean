import PyLean.CoreLibs.Functools.EffUnique

/-!
`register` and `dispatch` of `singledispatch`, Lib/functools.py:914-997, with `_find_impl` as `dispatch` runs it, over any
world. The registry, the cache and the token are part of the state, so user code that runs in the middle, such as an
`__instancecheck__`, a `__subclasscheck__`, a `__subclasshook__` or a metaclass's `__mro__`, can call `register` or
`dispatch` of the same function: what it changes is what the rest of the body sees.

Classes are compared and hashed by identity. The `__args__` of a union, `__mro__` and `__bases__` are tuples.
-/

namespace PyLean.CoreLibs.Functools.Eff

open PyLean PyLean.CoreLibs.Functools

/-- `registry`, `dispatch_cache` and `cache_token` of one `singledispatch(func)`, Lib/functools.py:910-912, the dicts in
insertion order. An implementation is any object: `dispatch_cache` can hold `None`. -/
structure SDVars where
  registry : Registry Ref
  cache : Registry Ref
  token : Option Nat
  deriving DecidableEq, Repr

/-- A world whose state holds the variables of the `singledispatch` function. -/
structure SWorld (σ : Type) extends EWorld σ where
  /-- `issubclass(a, b)`. -/
  issubclass : Ref → Ref → EM σ Bool
  /-- The items of a tuple or a list. -/
  seq : Ref → EM σ (List Ref)
  /-- What `dispatch_cache[o]` does with `o` before the lookup: `ref(o)`, and the hash of it. -/
  weakKey : Ref → EM σ Unit
  /-- `get_cache_token()`. -/
  abcToken : σ → Nat
  vars : σ → SDVars
  setVars : SDVars → σ → σ
  /-- `isinstance(e, KeyError)`. -/
  isKey : PyExc → Bool
  vars_set : ∀ v s, vars (setVars v s) = v
  key_key : ∀ m, isKey (.keyError m) = true

section
variable {σ : Type}

def SWorld.get (W : SWorld σ) : EM σ SDVars := fun s => (.ok (W.vars s), s)
def SWorld.put (W : SWorld σ) (f : SDVars → SDVars) : EM σ Unit := fun s => (.ok (), W.setVars (f (W.vars s)) s)

def SWorld.now (W : SWorld σ) : EM σ Nat := fun s => (.ok (W.abcToken s), s)
/-- `cache_token = get_cache_token()`. -/
def SWorld.takeToken (W : SWorld σ) : EM σ Unit := fun s => (.ok (), W.setVars { W.vars s with token := some (W.abcToken s) } s)

/-- `o.a`, for an attribute that is a tuple. -/
def attrSeq (W : SWorld σ) (o : Ref) (a : String) : EM σ (List Ref) := do W.seq (← W.getattr o a)

/-- `all(p(x) for x in xs)`. -/
def allE {α : Type} (p : α → EM σ Bool) : List α → EM σ Bool
  | [] => pure true
  | x :: xs => do if ← p x then allE p xs else pure false

/-! ### `register` -/

/-- `_is_valid_dispatch_type(cls)`, Lib/functools.py:937-941. -/
def validE (W : SWorld σ) (cls : Ref) : EM σ Bool := do
  if ← W.isinst cls .cls then pure true
  else if ← W.isinst cls .unionType then
    inGen (allE (fun a => W.isinst a .cls) (← attrSeq W cls "__args__"))
  else pure false

/-- The end of `register`, Lib/functools.py:989-997. `cache_token` is read after the registry has changed, and
`get_cache_token()` after `hasattr`. -/
def storeE (W : SWorld σ) (cls func : Ref) : EM σ Ref := do
  if ← W.isinst cls .unionType then
    let args ← attrSeq W cls "__args__"
    W.put (fun v => { v with registry := args.foldl (fun r a => regSet r a func) v.registry })
  else W.put (fun v => { v with registry := regSet v.registry cls func })
  if ← (do if (← W.get).token = none then hasattr W.toEWorld cls "__abstractmethods__" else pure false) then
    W.takeToken
  W.put (fun v => { v with cache := [] })
  pure func

/-- `next(iter(get_type_hints(func, format=Format.FORWARDREF).items()))`, unpacked, Lib/functools.py:971. -/
def firstHint (W : SWorld σ) (func : Ref) : EM σ (Ref × Ref) := do
  let hints ← W.call (W.glob "get_type_hints") [func] [("format", W.glob "Format.FORWARDREF")]
  let items ← W.getattr hints "items"
  let view ← W.call items [] []
  let it ← W.iter view
  match ← W.next it with
  | none => raise .stopIteration
  | some p => W.unpack2 p

/-- The three texts at Lib/functools.py:974-987. -/
def badHint (W : SWorld σ) (argname cls : Ref) (what : String) : EM σ Ref := do
  let a ← W.repr argname
  let c ← W.repr cls
  raise (.typeError s!"Invalid annotation for {a}. {c}{what}")

/-- `register(cls, func=None)`, Lib/functools.py:943-997; `func` is `None` when it is left out. The imports at :969-970 are
taken to succeed. -/
def registerE (W : SWorld σ) (cls func : Ref) : EM σ Ref := do
  if ← validE W cls then
    if func = W.none then W.make (.registerWith cls) else storeE W cls func
  else if func ≠ W.none then
    let c ← W.repr cls
    raise (.typeError s!"Invalid first argument to `register()`. {c} is not a class or union type.")
  else
    let ann ← getattrD W.toEWorld cls "__annotate__" W.none
    if ann = W.none then
      let c ← W.repr cls
      raise (.typeError (s!"Invalid first argument to `register()`: {c}. " ++
        "Use either `@register(some_class)` or plain `@register` on an annotated function."))
    else
      let hint ← firstHint W cls
      if ← validE W hint.2 then storeE W hint.2 cls
      else if ← W.isinst hint.2 .unionType then badHint W hint.1 hint.2 " not all arguments are classes."
      else if ← W.isinst hint.2 .forwardRef then badHint W hint.1 hint.2 " is an unresolved forward reference."
      else badHint W hint.1 hint.2 " is not a class."

/-- Calling `lambda f: register(cls, f)`, Lib/functools.py:952. -/
def registerWithE (W : SWorld σ) (cls f : Ref) : EM σ Ref := registerE W cls f

/-! ### `_find_impl` on the live registry, Lib/functools.py:783-894 -/

def sizeMsg : String := "dictionary changed size during iteration"

/-- `next` of an iterator over `registry.keys()` that has given `i` keys and was made when there were `n`:
`dictiter_iternextkey`, Objects/dictobject.c. No key is ever deleted. -/
def nextKey (W : SWorld σ) (n i : Nat) : EM σ (Option Ref) := do
  let v ← W.get
  if v.registry.length ≠ n then raise (.named "RuntimeError" sizeMsg) else pure (v.registry[i]?.map Prod.fst)

/-- `is_related(typ)`, Lib/functools.py:837-840. -/
def relatedS (W : SWorld σ) (cls : Ref) (bases : List Ref) (typ : Ref) : EM σ Bool := do
  if typ ∈ bases then pure false
  else if !(← hasattr W.toEWorld typ "__mro__") then pure false
  else if ← W.isinst typ .genericAlias then pure false
  else W.issubclass cls typ

/-- `[n for n in types if is_related(n)]` over the view of the registry, Lib/functools.py:841, from the key `i` on. The
first argument is more than the number of keys left. -/
def relatedLive (W : SWorld σ) (cls : Ref) (bases : List Ref) (n : Nat) : Nat → Nat → EM σ (List Ref)
  | 0, _ => raise .modelFuel
  | k + 1, i => do
    match ← nextKey W n i with
    | none => pure []
    | some typ => do
      let b ← relatedS W cls bases typ
      let r ← relatedLive W cls bases n k (i + 1)
      pure (if b then typ :: r else r)

/-- `is_strict_base(typ)`, Lib/functools.py:844-848. -/
def strictBaseS (W : SWorld σ) (typ : Ref) : List Ref → EM σ Bool
  | [] => pure false
  | o :: os => do
    if typ ≠ o then
      if typ ∈ (← attrSeq W o "__mro__") then pure true else strictBaseS W typ os
    else strictBaseS W typ os

/-- `found`, Lib/functools.py:855-858, from the subclasses. -/
def foundS (W : SWorld σ) (cls : Ref) (bases types : List Ref) : List Ref → EM σ (List (List Ref))
  | [] => pure []
  | sub :: subs => do
    if ← (if sub ∉ bases then W.issubclass cls sub else pure false) then
      let m ← attrSeq W sub "__mro__"
      let r ← foundS W cls bases types subs
      pure (m.filter (fun s => types.contains s) :: r)
    else foundS W cls bases types subs

/-- The loop at Lib/functools.py:853-867. -/
def growS (W : SWorld σ) (cls : Ref) (bases types : List Ref) : List Ref → List Ref → EM σ (List Ref)
  | acc, [] => pure acc
  | acc, typ :: rest => do
    let subs ← W.seq (← W.call (← W.getattr typ "__subclasses__") [] [])
    let found ← foundS W cls bases types subs
    growS W cls bases types (extendMro acc typ found) rest

/-- `l[:b]` and `l[b:]`: a negative `b` counts from the end. -/
def cut (l : List Ref) (b : Int) : Nat := if b < 0 then (l.length + b).toNat else b.toNat

/-- The loop at Lib/functools.py:800-805, with `len(cls.__bases__)` read again when a base is found. -/
def boundaryS (W : SWorld σ) (cls : Ref) : Nat → List Ref → EM σ Int
  | _, [] => pure 0
  | i, b :: bs => do
    if ← hasattr W.toEWorld b "__abstractmethods__" then
      let l ← attrSeq W cls "__bases__"
      pure ((l.length : Int) - i)
    else boundaryS W cls (i + 1) bs

/-- The test at Lib/functools.py:811-813. -/
def introducesS (W : SWorld σ) (cls base : Ref) : EM σ Bool := do
  if ← W.issubclass cls base then
    let a ← inGen (anyE (fun b => W.issubclass b base) (← attrSeq W cls "__bases__"))
    pure (!a)
  else pure false

/-- `_c3_mro(cls, abcs)`, Lib/functools.py:783-826; `modelFuel` when the bases go deeper than the first argument. -/
def c3MroS (W : SWorld σ) : Nat → Ref → List Ref → EM σ (List Ref)
  | 0, _, _ => raise .modelFuel
  | n + 1, cls, abcs => do
    let boundary ← boundaryS W cls 0 (← attrSeq W cls "__bases__").reverse
    let l ← attrSeq W cls "__bases__"
    let explicitBases := l.take (cut l boundary)
    let l ← attrSeq W cls "__bases__"
    let otherBases := l.drop (cut l boundary)
    let abstractBases ← filterE (introducesS W cls) abcs
    let abcs := abstractBases.foldl List.erase abcs
    let e ← mapE (fun b => c3MroS W n b abcs) explicitBases
    let a ← mapE (fun b => c3MroS W n b abcs) abstractBases
    let o ← mapE (fun b => c3MroS W n b abcs) otherBases
    lift (mergeAll ([[cls]] ++ e ++ a ++ o ++ [explicitBases] ++ [abstractBases] ++ [otherBases]))

/-- `_compose_mro` once the related types are picked, Lib/functools.py:849-868. -/
def composeRest (W : SWorld σ) (n : Nat) (cls : Ref) (bases types : List Ref) : EM σ (List Ref) := do
  let types ← filterE (fun t => do pure (!(← strictBaseS W t types))) types
  let mro ← growS W cls bases types [] types
  c3MroS W n cls mro

/-- `_compose_mro(cls, registry.keys())`, Lib/functools.py:828-868. -/
def composeS (W : SWorld σ) (n : Nat) (cls : Ref) : EM σ (List Ref) := do
  let bases ← attrSeq W cls "__mro__"
  let size := (← W.get).registry.length
  let types ← relatedLive W cls bases size (size + 1) 0
  composeRest W n cls bases types

/-- `t in registry`. -/
def SDVars.has (v : SDVars) (t : Ref) : Bool := (v.registry.lookup t).isSome

/-- The loop of `_find_impl`, Lib/functools.py:882-893, with `match`. -/
def findLoopS (W : SWorld σ) (cls : Ref) : Option Ref → List Ref → EM σ (Option Ref)
  | m, [] => pure m
  | none, t :: ts => do if (← W.get).has t then findLoopS W cls (some t) ts else findLoopS W cls none ts
  | some m, t :: _ => do
    if ← (do
        if !(← W.get).has t then pure false
        else if t ∈ (← attrSeq W cls "__mro__") then pure false
        else if m ∈ (← attrSeq W cls "__mro__") then pure false
        else pure (!(← W.issubclass m t))) then
      let a ← W.format m
      let b ← W.format t
      raise (.named "RuntimeError" s!"Ambiguous dispatch: {a} or {b}")
    else pure (some m)

/-- `registry.get(match)`. -/
def SDVars.implOf (v : SDVars) (m : Option Ref) (none : Ref) : Ref := (m.bind (fun t => v.registry.lookup t)).getD none

/-- `_find_impl(cls, registry)`, Lib/functools.py:870-894, on the registry as it is at each step. -/
def findImplS (W : SWorld σ) (n : Nat) (cls : Ref) : EM σ Ref := do
  let mro ← composeS W n cls
  let m ← findLoopS W cls none mro
  pure ((← W.get).implOf m W.none)

/-! ### `dispatch` -/

/-- `dispatch(cls)`, Lib/functools.py:914-935, for any object. -/
def dispatchE (W : SWorld σ) (n : Nat) (cls : Ref) : EM σ Ref := do
  if let some t := (← W.get).token then
    let current ← W.now
    if t ≠ current then W.put (fun v => { v with cache := [], token := some current })
  tryE (do
      W.weakKey cls
      match (← W.get).cache.lookup cls with
      | some i => pure i
      | none => raise (.keyError ""))
    W.isKey (do
      let impl ← (do
        match (← W.get).registry.lookup cls with
        | some i => pure i
        | none => findImplS W n cls)
      W.weakKey cls
      W.put (fun v => { v with cache := regSet v.cache cls impl })
      pure impl)

end

end PyLean.CoreLibs.Functools.Eff
