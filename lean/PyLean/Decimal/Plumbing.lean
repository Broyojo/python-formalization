import PyLean.Decimal.Context

/-!
`_pydecimal`'s context objects by identity: `getcontext`, `setcontext`, `localcontext`,
`_ContextManager`, and the `Context` methods whose result depends on which object is which
(`copy` and `_shallow_copy` differ only there), plus `__repr__`, `__reduce__`, `clear_flags`,
`clear_traps`, `_ignore_flags`, `_regard_flags`, `_set_rounding`, `__delattr__`.

A `Heap` holds every context, signal dict and `_ignored_flags` list by id. A context's `flags`
and `traps` are the ids of the dicts it holds and `_ignored_flags` the id of its list, so two
contexts can share one dict (`_shallow_copy`, `Context(flags=d)`) and a mutation through one
shows through the other. The attribute values are checked by the value-level models of
`Context.py` (`pySetattr`, `setSignalDict`, `signalDictOf`), which this file calls.

Scope (classes by identity, as AGENTS.md allows): `context in (DefaultContext, BasicContext,
ExtendedContext)` compares by identity, which holds for a `Context` (it defines no `__eq__`) and
for any object whose class keeps `object.__eq__`; an object passed to `setcontext` whose `__eq__`
answers true for a template is out of scope. `ctx.copy()` on an object that is not a `Context`
raises `AttributeError` here; a duck-typed object with its own `copy` method is out of scope.
`_ignored_flags` lists hold signals (the module assigns nothing else).
-/

namespace PyLean.Decimal

open PyLean

/-- `f` with the value at `i` replaced. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun j => if j = i then v else f j

/-- A `Context` object's attributes: the scalars as `pySetattr` stores them, and the ids of
the `flags` dict, the `traps` dict and the `_ignored_flags` list it holds. -/
structure CtxCell where
  prec : Int
  rounding : Rounding
  roundingObj : Option (Nat × List EqAns × StrErr) := none
  emin : Int
  emax : Int
  capitals : Int
  clamp : Int
  flags : Nat
  traps : Nat
  ignored : Nat
  deriving Repr, DecidableEq, Inhabited

/-- A `_ContextManager` object: `new_context`, and `saved_context` once `__enter__` set it. -/
structure MgrCell where
  newContext : Nat
  saved : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- The objects the context functions touch, by id, and the value of `_current_context_var`
(`none`: unset, so `.get()` raises `LookupError`). `dc`, `bc`, `ec` are the ids of
`DefaultContext`, `BasicContext`, `ExtendedContext`. Ids at or above `next` are unused. -/
structure Heap where
  ctxs : Nat → Option CtxCell
  dicts : Nat → List (SigKey × SigVal)
  lists : Nat → List Signal
  mgrs : Nat → Option MgrCell
  next : Nat
  var : Option Nat
  dc : Nat
  bc : Nat
  ec : Nat

namespace Heap

/-- A new dict holding `d`. -/
def allocDict (h : Heap) (d : List (SigKey × SigVal)) : Nat × Heap :=
  (h.next, { h with dicts := upd h.dicts h.next d, next := h.next + 1 })

/-- A new list holding `l`. -/
def allocList (h : Heap) (l : List Signal) : Nat × Heap :=
  (h.next, { h with lists := upd h.lists h.next l, next := h.next + 1 })

/-- A new context object. -/
def allocCtx (h : Heap) (c : CtxCell) : Nat × Heap :=
  (h.next, { h with ctxs := upd h.ctxs h.next (some c), next := h.next + 1 })

def setCtx (h : Heap) (i : Nat) (c : CtxCell) : Heap := { h with ctxs := upd h.ctxs i (some c) }
def setDict (h : Heap) (i : Nat) (d : List (SigKey × SigVal)) : Heap := { h with dicts := upd h.dicts i d }
def setList (h : Heap) (i : Nat) (l : List Signal) : Heap := { h with lists := upd h.lists i l }

/-- The context with id `c` as the value-level `PyContext` (`Context.lean`) its attributes
make: the scalars, and the signal entries and other keys of the dicts it holds. -/
def view (h : Heap) (c : CtxCell) : PyContext :=
  { prec := c.prec, rounding := c.rounding, emin := c.emin, emax := c.emax,
    capitals := c.capitals, clamp := c.clamp
    flags := sigEntries (h.dicts c.flags), traps := sigEntries (h.dicts c.traps)
    ignored := h.lists c.ignored, roundingObj := c.roundingObj
    flagsExtra := extrasOf (h.dicts c.flags), trapsExtra := extrasOf (h.dicts c.traps) }

end Heap

/-- `AttributeError` for an attribute lookup on an object that does not have it: `ctx.copy()`
on an object that is not a `Context` (the message names its class, not modelled: `~`). -/
def noAttr (attr : String) : PyExc :=
  .named "AttributeError" s!"~object has no attribute '{attr}'"

/-- The context with id `i`, or the `AttributeError` reading `attr` from a non-context raises. -/
def Heap.ctx (h : Heap) (i : Nat) (attr : String) : Py CtxCell :=
  match h.ctxs i with
  | some c => .ok c
  | none => .error (noAttr attr)

/-- A value assigned to a context attribute or passed to `Context()`: a dict object of the heap
by id, or any other value (`CtxArg`; a `.dict` there is a dict nobody else holds). -/
inductive HArg where
  | ref (id : Nat)
  | arg (v : CtxArg)
  deriving Repr, Inhabited

def Heap.deref (h : Heap) : HArg → CtxArg
  | .ref i => .dict (h.dicts i)
  | .arg v => v

/-- The object `rounding` holds, as a value to assign again (`PyContext.roundingArg`). -/
def CtxCell.roundingArg (c : CtxCell) : CtxArg :=
  match c.roundingObj with
  | none => .str c.rounding.name
  | some (id, eq, st) => .eqObj id eq st

/-- The scalar attributes of `p` written into the cell. -/
def CtxCell.setScalars (c : CtxCell) (p : PyContext) : CtxCell :=
  { c with prec := p.prec, rounding := p.rounding, roundingObj := p.roundingObj, emin := p.emin
           emax := p.emax, capitals := p.capitals, clamp := p.clamp }

/-- `setattr(ctx, name, value)` on the context `cid`, through `Context.__setattr__`
(_pydecimal.py:4030-4053, modelled by `pySetattr`, which checks the value): `flags` and `traps`
then hold the dict object itself (`object.__setattr__(self, name, d)`, :4028), a dict built in
place a new one; `_ignored_flags` a new list; the scalars their checked value. -/
def hSetattr (h : Heap) (cid : Nat) (name : String) (v : HArg) : Py Heap := do
  let c ← h.ctx cid name
  let p ← pySetattr (h.view c) name (h.deref v)
  if name == "flags" || name == "traps" then
    let (i, h) := match v with
      | .ref i => (i, h)
      | .arg w => h.allocDict (match w with | .dict d => d | _ => [])
    return h.setCtx cid (if name == "flags" then { c with flags := i } else { c with traps := i })
  else if name == "_ignored_flags" then
    let (i, h) := h.allocList p.ignored
    return h.setCtx cid { c with ignored := i }
  else
    return h.setCtx cid (c.setScalars p)

/-- The arguments of `Context(...)`: `flags` and `traps` by `HArg`, `_ignored_flags` the list
object by id (`none`: `None`). -/
structure HInit where
  prec : CtxArg := .none
  rounding : CtxArg := .none
  emin : CtxArg := .none
  emax : CtxArg := .none
  capitals : CtxArg := .none
  clamp : CtxArg := .none
  flags : HArg := .arg .none
  traps : HArg := .arg .none
  ignored : Option Nat := none
  deriving Repr, Inhabited

/-- `dict.fromkeys(_signals, 0)`, _pydecimal.py:3999. -/
def zeroFlags : List (SigKey × SigVal) := keyed (pySignals.map (fun s => (s, false)))

/-- The dict `self.traps = ...` or `self.flags = ...` assigns, _pydecimal.py:3991-4003, built
before `_set_signal_dict` checks it: `None` gives a new dict (`dflt`, `dc.traps.copy()` or
`dict.fromkeys(_signals, 0)`), a dict object is itself, a list `l` a new
`dict((s, int(s in l)) for s in _signals + l)` (`signalDictOf`), anything else fails at
`_signals + value` (`list_concat`). -/
def hSigArg (h : Heap) (dflt : List (SigKey × SigVal)) : HArg → Py (Nat × Heap)
  | .ref i => .ok (i, h)
  | .arg .none => .ok (h.allocDict dflt)
  | .arg (.dict d) => .ok (h.allocDict d)
  | .arg (.list l) => do return h.allocDict (← signalDictOf l)
  | .arg _ => .error (.typeError "~can only concatenate list to list")

/-- `Context.__init__`, _pydecimal.py:3969-4003, by identity: each attribute is assigned in
source order through `__setattr__` (`pySetattr` checks it), `_ignored_flags` holds the list
object given or a new `[]` (:3986-3989), and `traps` and `flags` the dict `hSigArg` gives,
checked by `_set_signal_dict` (:4019-4028). `dc` is `DefaultContext` (:3974-3977). The new
object is allocated last: a refused value leaves only unreachable objects behind. -/
def hInit (h : Heap) (a : HInit) : Py (Nat × Heap) := do
  let dcc ← h.ctx h.dc "prec"
  let dc := h.view dcc
  let p := dc
  let p ← pySetattr p "prec" (orElseArg a.prec (.int dc.prec))
  let p ← pySetattr p "rounding" (orElseArg a.rounding dc.roundingArg)
  let p ← pySetattr p "Emin" (orElseArg a.emin (.int dc.emin))
  let p ← pySetattr p "Emax" (orElseArg a.emax (.int dc.emax))
  let p ← pySetattr p "capitals" (orElseArg a.capitals (.int dc.capitals))
  let p ← pySetattr p "clamp" (orElseArg a.clamp (.int dc.clamp))
  let (ig, h) := match a.ignored with
    | none => h.allocList []
    | some i => (i, h)
  let (t, h) ← hSigArg h (h.dicts dcc.traps) a.traps
  let _ ← setSignalDict (.dict (h.dicts t))
  let (f, h) ← hSigArg h zeroFlags a.flags
  let _ ← setSignalDict (.dict (h.dicts f))
  let cell : CtxCell :=
    { prec := p.prec, rounding := p.rounding, roundingObj := p.roundingObj, emin := p.emin
      emax := p.emax, capitals := p.capitals, clamp := p.clamp, flags := f, traps := t, ignored := ig }
  return h.allocCtx cell

/-- The arguments `copy` and `_shallow_copy` pass to `Context`: the attributes of `c`, with the
dicts given. -/
def copyArgs (c : CtxCell) (f t : HArg) : HInit :=
  { prec := .int c.prec, rounding := c.roundingArg
    emin := .int c.emin, emax := .int c.emax, capitals := .int c.capitals, clamp := .int c.clamp
    flags := f, traps := t, ignored := some c.ignored }

/-- `Context._shallow_copy`, _pydecimal.py:4089-4094: a new context holding the same `flags`
and `traps` dicts and `_ignored_flags` list. -/
def hShallowCopy (h : Heap) (cid : Nat) : Py (Nat × Heap) := do
  let c ← h.ctx cid "_shallow_copy"
  hInit h (copyArgs c (.ref c.flags) (.ref c.traps))

/-- `Context.copy` (and `__copy__`), _pydecimal.py:4096-4103: `self.flags.copy()` and
`self.traps.copy()`, in that order, are new dicts with the same items; the `_ignored_flags`
list is still shared. -/
def hCopy (h : Heap) (cid : Nat) : Py (Nat × Heap) := do
  let c ← h.ctx cid "copy"
  let (f, h) := h.allocDict (h.dicts c.flags)
  let (t, h) := h.allocDict (h.dicts c.traps)
  hInit h (copyArgs c (.ref f) (.ref t))

/-- Every value of a dict set to `0`. -/
def zeroValues (d : List (SigKey × SigVal)) : List (SigKey × SigVal) :=
  d.map (fun p => (p.1, { truth := false }))

/-- `Context.clear_flags`, _pydecimal.py:4079-4082: `self.flags[flag] = 0` for every key of
the dict, in place (the keys stay, so the iteration is not disturbed). -/
def hClearFlags (h : Heap) (cid : Nat) : Py Heap := do
  let c ← h.ctx cid "clear_flags"
  return h.setDict c.flags (zeroValues (h.dicts c.flags))

/-- `Context.clear_traps`, _pydecimal.py:4084-4087. -/
def hClearTraps (h : Heap) (cid : Nat) : Py Heap := do
  let c ← h.ctx cid "clear_traps"
  return h.setDict c.traps (zeroValues (h.dicts c.traps))

/-- `Context._ignore_flags(*flags)`, _pydecimal.py:4131-4136: `_ignored_flags` becomes a new
list, the old one followed by the flags (the old list is not mutated), and `list(flags)` is
returned. -/
def hIgnoreFlags (h : Heap) (cid : Nat) (flags : List Signal) : Py (List Signal × Heap) := do
  let c ← h.ctx cid "_ignore_flags"
  let (i, h) := h.allocList (h.lists c.ignored ++ flags)
  return (flags, h.setCtx cid { c with ignored := i })

/-- `Context._ignore_all_flags`, _pydecimal.py:4127-4129: `self._ignore_flags(*_signals)`. -/
def hIgnoreAllFlags (h : Heap) (cid : Nat) : Py (List Signal × Heap) :=
  hIgnoreFlags h cid pySignals

/-- An argument of `_regard_flags(*flags)`: a signal, or a tuple or list of them. -/
inductive RegArg where
  | sig (s : Signal)
  | seq (l : List Signal)
  deriving Repr, DecidableEq, Inhabited

/-- `self._ignored_flags.remove(flag)` for each flag, in place on the list object: each removes
the first equal element, and a flag not in the list raises `ValueError`, the removals before it
kept (the list is mutated, so they stay visible after the exception). A tuple or list among the
flags (not first) equals no signal. The result is the heap and the exception, if any. -/
def removeEach (h : Heap) (lid : Nat) : List RegArg → Heap × Option PyExc
  | [] => (h, none)
  | .sig f :: fs =>
    if f ∈ h.lists lid then removeEach (h.setList lid ((h.lists lid).erase f)) lid fs
    else (h, some (.valueError "list.remove(x): x not in list"))
  | .seq _ :: _ => (h, some (.valueError "list.remove(x): x not in list"))

/-- The flags `_regard_flags` removes: a tuple or list given first stands for all of them
(_pydecimal.py:4140-4141). -/
def regardList : List RegArg → List RegArg
  | .seq l :: _ => l.map RegArg.sig
  | fl => fl

/-- `Context._regard_flags(*flags)`, _pydecimal.py:4138-4143. -/
def hRegardFlags (h : Heap) (cid : Nat) (flags : List RegArg) : Heap × Option PyExc :=
  match h.ctx cid "_ignored_flags" with
  | .error e => (h, some e)
  | .ok c => removeEach h c.ignored (regardList flags)

/-- `Context._set_rounding(type)`, _pydecimal.py:4156-4173: the object `rounding` held before
(the mode name, or the object stored by `__eq__`), after `self.rounding = type`. -/
def hSetRounding (h : Heap) (cid : Nat) (type : CtxArg) : Py (CtxArg × Heap) := do
  let c ← h.ctx cid "rounding"
  let rounding := c.roundingArg
  let h ← hSetattr h cid "rounding" (.arg type)
  return (rounding, h)

/-- `Context.__delattr__`, _pydecimal.py:4055-4056: every attribute name is refused. -/
def pyDelattrMsg (name : String) : Py Unit :=
  .error (.named "AttributeError" s!"{name} cannot be deleted")

/-- The second item of `Context.__reduce__`'s result. -/
structure ReduceArgs where
  prec : Int
  rounding : CtxArg
  emin : Int
  emax : Int
  capitals : Int
  clamp : Int
  flags : List SigKey
  traps : List SigKey
  deriving Repr, Inhabited

/-- `[sig for sig, v in d.items() if v]`: the keys with a true value, in insertion order. -/
def setKeys (d : List (SigKey × SigVal)) : List SigKey := (d.filter (fun p => p.2.truth)).map (·.1)

/-- `Context.__reduce__`, _pydecimal.py:4059-4064: `(self.__class__, args)`, `typeOf` giving each
object's class by identity (a subclass of `Context` is its own class). -/
def hReduce (typeOf : Nat → Nat) (h : Heap) (cid : Nat) : Py (Nat × ReduceArgs) := do
  let c ← h.ctx cid "__reduce__"
  let flags := setKeys (h.dicts c.flags)
  let traps := setKeys (h.dicts c.traps)
  let args : ReduceArgs := { prec := c.prec, rounding := c.roundingArg, emin := c.emin, emax := c.emax
                             capitals := c.capitals, clamp := c.clamp, flags, traps }
  return (typeOf cid, args)

/-- `'%d' % n`: the decimal spelling, or the int/str-limit `ValueError` past 4300 digits
(Objects/unicode_format.c `formatlong` through `_PyLong_Format`). -/
def pctD (n : Int) : Py String := do
  strLimit n.natAbs
  return toString n

/-- `'%s' % rounding` for the object `rounding` holds: a mode name prints itself, another
object (`eqObj`) its `str()`, which can raise. -/
def roundingText (c : CtxCell) : Py String :=
  match c.roundingObj with
  | none => .ok c.rounding.name
  | some (_, _, some e) => .error e
  | some (_, _, none) => .ok "~"

/-- `[f.__name__ for f, v in d.items() if v]`, item by item: `bool(v)` first (it can raise), then for a
true value the key's `__name__`: a signal's class name; `keyName` is what reading
`__name__` from any other key gives (a string, or the `AttributeError` most objects raise). -/
def setNamesH (keyName : SigKey → Py String) : List (SigKey × SigVal) → Py (List String)
  | [] => .ok []
  | (k, v) :: rest => do
    if ← v.test then
      let n ← match k with
        | .sig s => pure s.name
        | k => keyName k
      return n :: (← setNamesH keyName rest)
    else setNamesH keyName rest

/-- `Context.__repr__`, _pydecimal.py:4066-4077: the `%`-format reads `prec`, `rounding`,
`Emin`, `Emax`, `capitals`, `clamp` in that order (`%d` of an int past 4300 digits raises), then
the names of the set flags and of the set traps. -/
def hRepr (keyName : SigKey → Py String) (h : Heap) (cid : Nat) : Py String := do
  let c ← h.ctx cid "__repr__"
  let prec ← pctD c.prec
  let rounding ← roundingText c
  let emin ← pctD c.emin
  let emax ← pctD c.emax
  let capitals ← pctD c.capitals
  let clamp ← pctD c.clamp
  let s0 := s!"Context(prec={prec}, rounding={rounding}, Emin={emin}, Emax={emax}, capitals={capitals}, clamp={clamp}"
  let fl ← setNamesH keyName (h.dicts c.flags)
  let s1 := "flags=[" ++ ", ".intercalate fl ++ "]"
  let tr ← setNamesH keyName (h.dicts c.traps)
  let s2 := "traps=[" ++ ", ".intercalate tr ++ "]"
  return ", ".intercalate [s0, s1, s2] ++ ")"

/-! ## The current context -/

/-- `getcontext`, _pydecimal.py:358-370: `_current_context_var.get()`, or on `LookupError` a new
`Context()` that becomes the current context. -/
def hGetcontext (h : Heap) : Py (Nat × Heap) :=
  match h.var with
  | some o => .ok (o, h)
  | none => do
    let (c, h) ← hInit h {}
    return (c, { h with var := some c })

/-- `setcontext`, _pydecimal.py:372-377: a template is replaced by a copy with its flags
cleared; any other object (a `Context` or not) becomes the current context as is. -/
def hSetcontext (h : Heap) (o : Nat) : Py Heap := do
  if o = h.dc ∨ o = h.bc ∨ o = h.ec then
    let (c, h) ← hCopy h o
    let h ← hClearFlags h c
    return { h with var := some c }
  return { h with var := some o }

/-- `_ContextManager.__init__`, _pydecimal.py:3941-3942: `new_context = new_context.copy()`. -/
def hMgrInit (h : Heap) (ctx : Nat) : Py (Nat × Heap) := do
  let (n, h) ← hCopy h ctx
  return (h.next, { h with mgrs := upd h.mgrs h.next (some { newContext := n }), next := h.next + 1 })

/-- The manager with id `m` (managers exist once created; a missing id is not a manager). -/
def Heap.mgr (h : Heap) (m : Nat) : Py MgrCell :=
  match h.mgrs m with
  | some c => .ok c
  | none => .error (noAttr "new_context")

/-- `_ContextManager.__enter__`, _pydecimal.py:3943-3946: `saved_context = getcontext()`, then
`setcontext(new_context)`; returns `new_context`. -/
def hMgrEnter (h : Heap) (m : Nat) : Py (Nat × Heap) := do
  let mc ← h.mgr m
  let (saved, h) ← hGetcontext h
  let h := { h with mgrs := upd h.mgrs m (some { mc with saved := some saved }) }
  let h ← hSetcontext h mc.newContext
  return (mc.newContext, h)

/-- `_ContextManager.__exit__`, _pydecimal.py:3947-3948: `setcontext(self.saved_context)`, an
`AttributeError` when `__enter__` never ran. -/
def hMgrExit (h : Heap) (m : Nat) : Py Heap := do
  let mc ← h.mgr m
  match mc.saved with
  | some s => hSetcontext h s
  | none => .error (.named "AttributeError" "'_ContextManager' object has no attribute 'saved_context'")

/-- `setattr(ctx_manager.new_context, key, value)` for each keyword in order, a key outside
`_context_attributes` refused first (_pydecimal.py:419-423). -/
def hApplyKwargs (h : Heap) (n : Nat) : List (String × HArg) → Py Heap
  | [] => .ok h
  | (key, value) :: rest =>
    if key ∈ contextAttributes then do
      let h ← hSetattr h n key value
      hApplyKwargs h n rest
    else .error (.typeError s!"'{key}' is an invalid keyword argument for this function")

/-- `localcontext(ctx=None, **kwargs)`, _pydecimal.py:381-424: the manager's id and the heap, or
the exception and the heap it leaves. `getcontext()` (:417-418) may create and set the current
context, and that stays when what follows raises (a refused keyword, :420-421, or a refused value,
:422). The objects made after it (the manager and the copy, with the keywords assigned so far) are
unreachable once the call raises, so the heap kept is the one `getcontext()` left. -/
def hLocalcontextSt (h : Heap) (ctx : Option Nat) (kwargs : List (String × HArg)) :
    Except (PyExc × Heap) (Nat × Heap) :=
  match (match ctx with
    | none => hGetcontext h
    | some c => (pure (c, h) : Py (Nat × Heap))) with
  | .error e => .error (e, h)
  | .ok (ctx, h1) =>
    match (do
      let (m, h) ← hMgrInit h1 ctx
      let mc ← h.mgr m
      let h ← hApplyKwargs h mc.newContext kwargs
      return (m, h) : Py (Nat × Heap)) with
    | .error e => .error (e, h1)
    | .ok r => .ok r

/-- `localcontext` without the heap an exception leaves. -/
def hLocalcontext (h : Heap) (ctx : Option Nat) (kwargs : List (String × HArg)) : Py (Nat × Heap) :=
  match hLocalcontextSt h ctx kwargs with
  | .ok r => .ok r
  | .error (e, _) => .error e

/-! ## The C twin's context manager (Modules/_decimal/_decimal.c) -/

/-- A `_decimal` context manager: `local` (`loc`) and `global` (`glob`), both fixed when it is created. -/
structure CMgr where
  loc : Nat
  glob : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `_decimal_localcontext_impl`, _decimal.c:2073-2120, for a `ctx` that is a context or `None`
and no keywords: `global` is the current context at the call (`CURRENT_CONTEXT`, :2082), and
`local` a copy of `ctx` or of it (:2083-2092). The copy is `context_copy` (:1672-1686), whose
attributes are those of the source; only identity matters here, so it is `hCopy`. -/
def cLocalcontext (h : Heap) (ctx : Option Nat) : Py (CMgr × Heap) := do
  let (glob, h) ← hGetcontext h
  let loc := ctx.getD glob
  let (lc, h) ← hCopy h loc
  return ({ loc := lc, glob }, h)

/-- `ctxmanager_set_local`, _decimal.c:2152-2163: `PyDec_SetCurrentContext(local)`. -/
def cMgrEnter (h : Heap) (m : CMgr) : Py Heap := hSetcontext h m.loc

/-- `ctxmanager_restore_global`, _decimal.c:2166-2177: `PyDec_SetCurrentContext(global)`. -/
def cMgrExit (h : Heap) (m : CMgr) : Py Heap := hSetcontext h m.glob

end PyLean.Decimal
