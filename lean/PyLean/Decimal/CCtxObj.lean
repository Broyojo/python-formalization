import PyLean.Decimal.ContextProps
import PyLean.Decimal.MiscExact
import PyLean.Decimal.Plumbing

/-!
`_decimal`'s `Context` objects by identity (Modules/_decimal/_decimal.c, CPython 3.15.2): the
methods that create, copy, pickle and clear contexts, `Etiny`/`Etop`, `IEEEContext`, and the
current context (`getcontext`, `setcontext`, `localcontext` and its manager).

A `CHeap` holds every `Context` object by id with its `mpd_context_t` and `capitals`
(`CContext`, CContext.lean) and its class. CPython is built with `WITH_DECIMAL_CONTEXTVAR`
(configure.ac:4442), so the current context is the value of `current_context_var`, `var` here;
the thread-dict variants (_decimal.c:1805-1930) are not compiled.

Scope: `PyObject_CallObject(Context)` and `PyContextVar_Set` fail only on memory exhaustion, which
is not modelled; `newtrap` (scratch for libmpdec's trap handler, read by nothing Python sees) is
not modelled. Classes are by identity (`ctxClsC` is `decimal.Context`).
-/

namespace PyLean.Decimal

open PyLean

/-- `decimal.Context`, by identity. -/
def ctxClsC : Nat := 0

/-- A `_decimal` context manager object: `local` and `global` (_decimal.c:2109-2110). -/
structure CMgrC where
  loc : Nat
  glob : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The `_decimal` objects the context functions touch: every `Context` by id with its class,
the managers, `current_context_var` (`none`: unset), and the ids of the three templates
(`state->default_context_template`, `basic_context_template`, `extended_context_template`).
Ids at or above `next` are unused. -/
structure CHeap where
  ctxs : Nat → Option CContext
  cls : Nat → Nat
  mgrs : Nat → Option CMgrC
  next : Nat
  var : Option Nat
  dc : Nat
  bc : Nat
  ec : Nat

/-- Ids at or above `next` hold no object (how the heap is built). -/
def CHeap.WF (h : CHeap) : Prop := ∀ i, h.next ≤ i → h.ctxs i = none ∧ h.mgrs i = none

/-- A new `Context` object holding `c`, of class `decimal.Context`. -/
def CHeap.alloc (h : CHeap) (c : CContext) : Nat × CHeap :=
  (h.next, { h with ctxs := upd h.ctxs h.next (some c), cls := upd h.cls h.next ctxClsC,
                    next := h.next + 1 })

def CHeap.set (h : CHeap) (i : Nat) (c : CContext) : CHeap := { h with ctxs := upd h.ctxs i (some c) }

/-- `self` of a `Context` method: clinic's `self` converter only binds a `Context` (the
descriptor check, outside the body), so a missing id is that `TypeError`. -/
def CHeap.self (h : CHeap) (i : Nat) : Py CContext :=
  match h.ctxs i with
  | some c => .ok c
  | none => .error (.typeError "~descriptor requires a 'decimal.Context' object")

/-! ## Copies, pickling, clearing -/

/-- `context_copy`, _decimal.c:1671-1686: `PyObject_CallObject(PyDecContext_Type, NULL)` makes a
new `decimal.Context` (whatever the class of `v`), then `*CTX(copy) = *CTX(v)` copies every
field of the `mpd_context_t` (prec, emax, emin, traps, status, round, clamp), `newtrap` is reset,
and `CtxCaps(copy) = CtxCaps(v)`: so the new object holds `v`'s values. -/
def contextCopyH (h : CHeap) (v : CContext) : Nat × CHeap :=
  h.alloc
    { prec := v.prec, emax := v.emax, emin := v.emin, traps := v.traps,
      status := v.status, round := v.round, clamp := v.clamp, capitals := v.capitals }

/-- `_decimal_Context_copy_impl`, _decimal.c:1695-1703, and `_decimal_Context___copy___impl`,
:1709-1717: `context_copy(state, self)`. -/
def cCtxCopy (h : CHeap) (self : Nat) : Py (Nat × CHeap) := do
  let c ← h.self self
  return contextCopyH h c
def cCtxDunderCopy (h : CHeap) (self : Nat) : Py (Nat × CHeap) := do
  let c ← h.self self
  return contextCopyH h c

/-- `_decimal_Context___reduce___impl`, _decimal.c:1723-1756: `signals_as_list` of `status`, then
of `traps` (each a list of the signals set, in `signal_map` order), and
`Py_BuildValue("O(nsnniiOO)", Py_TYPE(self), prec, mpd_round_string[round], emin, emax,
capitals, clamp, flags, traps)`. -/
def cCtxReduce (h : CHeap) (self : Nat) : Py (Nat × CtxInit) := do
  let c ← h.self self
  let flags := signalsAsList c.status
  let traps := signalsAsList c.traps
  return (h.cls self,
    { prec := .int c.prec, rounding := .str c.round.name, emin := .int c.emin, emax := .int c.emax,
      capitals := .int c.capitals, clamp := .int c.clamp
      flags := .list (flags.map .sig), traps := .list (traps.map .sig) })

/-- `_decimal_Context_Etiny_impl`, _decimal.c:930-935: `mpd_etiny`, libmpdec/mpdecimal.c:214-218,
`emin - (prec - 1)`. -/
def cEtiny (c : CContext) : Int := c.emin - (c.prec - 1)

/-- `_decimal_Context_Etop_impl`, _decimal.c:946-951: `mpd_etop`, libmpdec/mpdecimal.c:221-225,
`emax - (prec - 1)`. -/
def cEtop (c : CContext) : Int := c.emax - (c.prec - 1)

/-- `_decimal_Context_clear_traps_impl`, _decimal.c:1402-1409: `CTX(self)->traps = 0`. -/
def cCtxClearTraps (h : CHeap) (self : Nat) : Py CHeap := do
  let c ← h.self self
  return h.set self { c with traps := [] }

/-- `_decimal_Context_clear_flags_impl`, _decimal.c:1416-1423: `CTX(self)->status = 0`. -/
def cCtxClearFlags (h : CHeap) (self : Nat) : Py CHeap := do
  let c ← h.self self
  return h.set self { c with status := [] }

/-! ## `IEEEContext` -/

/-- `_decimal_IEEEContext`, clinic/_decimal.c.h:346-368: the `Py_ssize_t` converter
(`clinicSsize`: `_PyNumber_Index`, which takes an int or calls `__index__`, then
`PyLong_AsSsize_t`), its error returned before the body; and `_decimal_IEEEContext_impl`,
_decimal.c:1640-1669: `bits <= 0 || bits > INT_MAX` and then `mpd_ieee_context`
(libmpdec/context.c:128-146: refuses `bits <= 0`, `bits > MPD_IEEE_CONTEXT_MAX_BITS` = 512 on a
64-bit build, `bits % 32`) both go to the `ValueError`; otherwise `mpd_ieee_context` sets prec,
emax, emin, round, traps, status, newtrap, clamp; `PyObject_CallObject(Context)` makes a new
context (`context_new` sets `capitals = 1`, :1477, and `context_init` with no arguments changes
nothing) and `*CTX(context) = ctx` overwrites its `mpd_context_t`. -/
def cIEEEContext (warn : Py Unit) (h : CHeap) (v : IndexArg) : Py (Nat × CHeap) := do
  let bits ← clinicSsize warn v
  let err : PyExc := .valueError s!"argument must be a multiple of 32, with a maximum of {mpdIeeeMaxBits}"
  if bits ≤ 0 ∨ bits > 2 ^ 31 - 1 then throw err
  if bits ≤ 0 ∨ bits > mpdIeeeMaxBits ∨ bits % 32 ≠ 0 then throw err
  let emax : Int := 3 * 2 ^ (bits / 16 + 3).toNat
  let ctx : CContext :=
    { prec := 9 * (bits / 32) - 2, emax := emax, emin := 1 - emax,
      round := .halfEven, traps := [], status := [], clamp := 1, capitals := 1 }
  return h.alloc ctx

/-! ## The current context (`WITH_DECIMAL_CONTEXTVAR`) -/

/-- `init_current_context`, _decimal.c:1931-1948: `context_copy` of the default template, its
`status` cleared, set as `current_context_var`, and returned. -/
def initCurrentContextH (h : CHeap) : Py (Nat × CHeap) := do
  let t ← h.self h.dc
  let (c, h) := contextCopyH h t
  let cc ← h.self c
  let h := h.set c { cc with status := [] }
  return (c, { h with var := some c })

/-- `current_context`, _decimal.c:1950-1963: `PyContextVar_Get`; the context held, or
`init_current_context`. -/
def currentContextH (h : CHeap) : Py (Nat × CHeap) :=
  match h.var with
  | some o => .ok (o, h)
  | none => initCurrentContextH h

/-- `PyDec_GetCurrentContext`, _decimal.c:1975-1981, and `_decimal_getcontext_impl`, :2022-2027. -/
def cGetCurrentContext (h : CHeap) : Py (Nat × CHeap) := currentContextH h
def cGetcontext (h : CHeap) : Py (Nat × CHeap) := cGetCurrentContext h

/-- `CONTEXT_CHECK`, _decimal.c:1776-1781. -/
def contextCheckH (h : CHeap) (v : Nat) : Py Unit :=
  match h.ctxs v with
  | some _ => .ok ()
  | none => .error (.typeError "argument must be a context")

/-- `PyDec_SetCurrentContext`, _decimal.c:1983-2013: `CONTEXT_CHECK(v)`; a template is replaced by
a `context_copy` with `status` cleared; `PyContextVar_Set`. `_decimal_setcontext`, :2037-2043. -/
def cSetCurrentContext (h : CHeap) (v : Nat) : Py CHeap := do
  contextCheckH h v
  let (v, h) ← if v = h.dc ∨ v = h.bc ∨ v = h.ec then do
      let t ← h.self v
      let (c, h) := contextCopyH h t
      let cc ← h.self c
      pure (c, h.set c { cc with status := [] })
    else pure (v, h)
  return { h with var := some v }
def cSetcontext (h : CHeap) (v : Nat) : Py CHeap := cSetCurrentContext h v

/-- The `ctx` argument of `localcontext`: `None`, or an object by id. -/
inductive LocalArgH where
  | none
  | obj (id : Nat)

/-- `_decimal_localcontext_impl`, _decimal.c:2071-2120, with the clinic keywords (`prec` ... `traps`,
`None` when not passed) as `a`: `CURRENT_CONTEXT(global)` (which may create and set the current
context, and that stays when what follows fails), `local = global` for `None`, else a non-context
is refused; `context_copy(local)`, `context_setattrs` on the copy (an error drops the copy, which
nothing else holds, so the heap kept is the one `CURRENT_CONTEXT` left); then a new manager holding
the copy and `global`. The result is the heap after the call and the manager's id or the error. -/
def cLocalcontextH (h : CHeap) (local_ : LocalArgH) (a : CtxInit) : CHeap × Py Nat :=
  match currentContextH h with
  | .error e => (h, .error e)
  | .ok (global, h1) =>
    let loc : Py Nat := match local_ with
      | .none => .ok global
      | .obj o => match h1.ctxs o with
        | some _ => .ok o
        | none => .error (.typeError "optional argument must be a context")
    match loc with
    | .error e => (h1, .error e)
    | .ok l =>
      match h1.self l with
      | .error e => (h1, .error e)
      | .ok lc =>
        let (cp, h2) := contextCopyH h1 lc
        match contextSetattrs lc a with
        | .error e => (h1, .error e)
        | .ok lc' =>
          let h3 := h2.set cp lc'
          ({ h3 with
              mgrs := upd h3.mgrs h3.next (some { loc := cp, glob := global }),
              next := h3.next + 1 }, .ok h3.next)

/-- The manager with id `m` (one made by `localcontext`). -/
def CHeap.mgr (h : CHeap) (m : Nat) : Py CMgrC :=
  match h.mgrs m with
  | some c => .ok c
  | none => .error (.typeError "~descriptor requires a 'decimal.ContextManager' object")

/-- `ctxmanager_set_local`, _decimal.c:2151-2163: `PyDec_SetCurrentContext(local)`, then `local`. -/
def cMgrSetLocal (h : CHeap) (m : Nat) : Py (Nat × CHeap) := do
  let mc ← h.mgr m
  let h ← cSetCurrentContext h mc.loc
  return (mc.loc, h)

/-- `ctxmanager_restore_global`, _decimal.c:2165-2177: `PyDec_SetCurrentContext(global)`. -/
def cMgrRestoreGlobal (h : CHeap) (m : Nat) : Py CHeap := do
  let mc ← h.mgr m
  cSetCurrentContext h mc.glob

end PyLean.Decimal
