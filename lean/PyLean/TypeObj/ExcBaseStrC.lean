import PyLean.TypeObj.ExcCore

/-!
`BaseException_str`, `BaseException_repr` and `KeyError_str` at the level of C pointers and
references (`Objects/exceptions.c:162-202`, `:3018-3035`, CPython 3.15.2).

`baseExceptionStr`, `baseExceptionRepr` and `keyErrorStr` in `ExcCore.lean` are what the
interpreter and the difftest run; their heap never frees anything. This file follows who holds
which object in each branch:

* **No argument.** `str` is the constant `""` (`:170-171`); `repr` formats the empty tuple, whose
  `tuple_repr` returns `"()"` before anything else (`Objects/tupleobject.c:290-292`). No Python
  code runs.
* **One argument.** The functions pass the borrowed pointer `PyTuple_GET_ITEM(self->args, 0)` to
  `PyObject_Str` or `PyObject_Repr` (`:174`, `:194-195` through `%R`, `:3032`) and hold no
  reference of their own. The item's method runs with `self` held by its frame, and can drop
  every other reference to the item: replace `e.args`, `del` a global, empty a list. When it has,
  the frame's reference is the last one and the item is freed as the method returns. A reference
  of the method's caller's (a variable, a list) does not protect the item, because the method can
  drop it too. If the method returned something other than a `str`, `PyObject_Str`/`PyObject_Repr`
  then format `"%T.__str__() must return a str, not %T"` with the freed item
  (`Objects/object.c:833-835`, `:791-793`): a read of freed memory.
* **Two or more arguments.** `PyObject_Str(self->args)` and the `%R` of `self->args` reach
  `tuple_repr`, which calls `Py_ReprEnter(v)` (`Objects/tupleobject.c:298`) before converting any
  item. `Py_ReprEnter` appends the tuple to the thread's repr list with `PyList_Append`
  (`Objects/object.c:3136`), a strong reference, kept until `Py_ReprLeave` (`tupleobject.c:346`,
  `:351`; `object.c:3162`). An `e.args = ...` inside an item's method drops only the exception's
  reference: the tuple, and so each of its items, stays alive for the whole loop, including the
  `%T` that `PyObject_Repr` formats for an item (`PyUnicodeWriter_WriteRepr`,
  `tupleobject.c:332`). Python code has no name for that list and, without gc introspection, cannot drop its reference:
  dropping its own references to the tuple or the items (`del t`, `del g`) leaves the list's.
  After `tuple_repr` returns a `str` nothing reads the tuple.

## The heap

Objects are numbered; `0` is `None`, immortal. An object's references are `ext` (held by frames,
variables, closures and containers that Python code reaches) plus one per occurrence in each live
tuple, so an object is freed exactly when `ext` is `0` and no live tuple holds it (`live`). Items
are not tuples, so no cycle arises and this is the reference count. A tuple's references are split
in two: `TObj.ext`, held by C (`self->args` and the repr list), and `pyT t`, held by Python
variables and containers; it is freed when both are `0` and then stops holding its items. A freed
tuple is never referenced again, and Python code reaches only objects it holds (`wf`), so nothing
freed comes back.

## Scope

* What a method does, any number of times in any order: `e.args = (items)` (`setArgs`):
  `BaseException_args_set_impl` (`:352-365`) builds a new tuple (`PySequence_Tuple`, here always a
  fresh one) and `Py_XSETREF` drops the exception's reference to the old one; drop one reference
  to any object (`drop`: `del g`, `del self`, a list emptied, a global rebound), its own frame's
  reference to `self` included, so the item's count after the method is any value the method
  chooses; drop one Python reference to a tuple (`dropT`: `del t` after `t = e.args`). A drop
  below `0` is a no-op, as there is nothing left to drop.
* Outside the scope: a nested `repr(e)` (the `"(...)"` branch of `Py_ReprEnter`,
  `tupleobject.c:299-301`); the memory errors of `Py_ReprEnter` and `PyUnicodeWriter`; new
  references a method creates (they only keep objects alive longer); and the repr list's reference
  reached through `gc.get_referrers` (excluded by the entries' stated hypothesis: Doc/library/gc.rst:78-82, :175-179 say get_objects and get_referrers are for debugging only). That
  last route is real: on 3.15.2 under `-X dev`, a method of the first of two arguments that runs
  `for r in gc.get_referrers(t): if type(r) is list and any(x is t for x in r): r.clear()`, then
  `del g1, g2, t; e.args = (); return 1` crashes `str`, `repr` and `KeyError` `str` (SIGSEGV), so
  the two-or-more-argument statements below hold only without it.
* A method's result is a `str`, a raise, or another object (`nonStr`). An exact `str` item, whose
  `PyObject_Str` returns it with no call (`object.c:808-810`), behaves as a method with no acts.
-/

namespace PyLean.TypeObj.BaseStrC

/-- What Python code does while a method runs: `e.args = (items)`, drop a reference to an
object, or drop a Python reference to a tuple. -/
inductive Act where
  | setArgs (items : List Nat)
  | drop (a : Nat)
  | dropT (t : Nat)
  deriving DecidableEq, Repr

/-- The result of a `__str__` or `__repr__`. -/
inductive MRes where
  | str (s : String)
  | raise
  | nonStr
  deriving DecidableEq, Repr

/-- A `__str__` or `__repr__`: its assignments in order, then its result. -/
structure Meth where
  acts : List Act := []
  result : MRes
  deriving DecidableEq, Repr

/-- A tuple: the references to it held by C (`self->args`, the repr list), and its items. -/
structure TObj where
  ext : Nat
  items : List Nat
  deriving DecidableEq, Repr

/-- The C heap. `str a`/`repr a` are the methods of object `a`, `ext a` its references from
outside tuples; `tups` are the tuples by address, `pyT t` the Python references to tuple `t`;
`args` is the tuple in `self->args`; `fresh` the next tuple address. -/
structure St where
  str : Nat → Meth
  repr : Nat → Meth
  ext : Nat → Nat
  tups : List (Nat × TObj)
  pyT : Nat → Nat
  args : Nat
  fresh : Nat

/-- Outcome of a C function: a value, a raised exception, or undefined behaviour. -/
inductive CR (α : Type) where
  | ok (a : α) (s : St)
  | raise (s : St)
  | ub (what : String) (s : St)

def CR.isUb {α : Type} : CR α → Bool
  | .ub _ _ => true
  | _ => false

/-- The tuple at address `t`. -/
def findT (s : St) (t : Nat) : Option TObj := (s.tups.find? (·.1 == t)).map (·.2)

/-- The items of `self->args`. -/
def argItems (s : St) : List Nat := ((findT s s.args).map (·.items)).getD []

/-- Is object `a` still allocated: `None`, held from outside tuples, or held by a live tuple
(one with a reference from C or from Python). -/
def live (s : St) (a : Nat) : Bool :=
  a == 0 || decide (1 ≤ s.ext a) ||
    s.tups.any (fun p => decide (1 ≤ p.2.ext + s.pyT p.1) && p.2.items.contains a)

/-- `Py_INCREF` of an object. -/
def incObj (s : St) (a : Nat) : St := { s with ext := fun b => if b = a then s.ext a + 1 else s.ext b }

/-- `Py_DECREF` of an object. -/
def decObj (s : St) (a : Nat) : St := { s with ext := fun b => if b = a then s.ext a - 1 else s.ext b }

def modT (s : St) (t : Nat) (f : TObj → TObj) : St :=
  { s with tups := s.tups.map fun p => (p.1, if p.1 = t then f p.2 else p.2) }

/-- `Py_INCREF` of a tuple. -/
def incTup (s : St) (t : Nat) : St := modT s t fun x => { x with ext := x.ext + 1 }

/-- `Py_DECREF` of a tuple; at `0` it is freed and no longer holds its items. -/
def decTup (s : St) (t : Nat) : St := modT s t fun x => { x with ext := x.ext - 1 }

/-- A fresh tuple holding `xs` goes into `self->args`. -/
def pushT (s : St) (xs : List Nat) : St :=
  { s with tups := (s.fresh, ⟨1, xs⟩) :: s.tups, args := s.fresh, fresh := s.fresh + 1 }

/-- One act of a method. `e.args = (items)` (`:352-365`): a fresh tuple holding the items goes
into `self->args`, then `Py_XSETREF` drops the exception's reference to the old tuple. `drop a`:
`Py_DECREF` of one reference to `a`. `dropT t`: one Python reference to tuple `t` goes. -/
def runAct (s : St) : Act → St
  | .setArgs xs =>
    decTup (pushT s xs) s.args
  | .drop a => decObj s a
  | .dropT t => { s with pyT := fun u => if u = t then s.pyT t - 1 else s.pyT u }

/-- `PyObject_Str(v)` (`str := true`) or `PyObject_Repr(v)` on a borrowed `v`,
`Objects/object.c:760-841`: the method runs with `self` held by its frame; a non-`str` result is
formatted with `%T` of `v` after the frame let go of it (`:791-793`, `:833-835`). -/
def conv (isStr : Bool) (a : Nat) (s : St) : CR String :=
  if a = 0 then .ok "None" s
  else if live s a = false then
    .ub s!"{if isStr then "PyObject_Str" else "PyObject_Repr"} of freed object {a}" s
  else
    let m := if isStr then s.str a else s.repr a
    let s := decObj (m.acts.foldl runAct (incObj s a)) a
    match m.result with
    | .str r => .ok r s
    | .raise => .raise s
    | .nonStr => if live s a then .raise s else .ub s!"%T of freed object {a}" s

/-- The loop of `tuple_repr` (`tupleobject.c:321-335`): the repr of each item read from the
tuple; the first raise ends it. -/
def reprItems : List Nat → St → CR (List String)
  | [], s => .ok [] s
  | a :: rest, s =>
    match conv false a s with
    | .ok r s => match reprItems rest s with
      | .ok rs s => .ok (r :: rs) s
      | .raise s => .raise s
      | .ub w s => .ub w s
    | .raise s => .raise s
    | .ub w s => .ub w s

/-- `tuple_repr`, `Objects/tupleobject.c:285-353`: `"()"` for no items before anything else;
otherwise `Py_ReprEnter` takes a reference to the tuple (`:298`), the items are converted, and
`Py_ReprLeave` drops it on success and on error (`:346`, `:351`). -/
def tupleRepr (t : Nat) (s : St) : CR String :=
  match findT s t with
  | none => .ub s!"no tuple {t}" s
  | some tt =>
    if tt.items = [] then .ok "()" s
    else
      match reprItems tt.items (incTup s t) with
      | .ok rs s =>
        .ok ("(" ++ ", ".intercalate rs ++ (if tt.items.length = 1 then ",)" else ")")) (decTup s t)
      | .raise s => .raise (decTup s t)
      | .ub w s => .ub w s

/-- `BaseException_str`, `Objects/exceptions.c:162-182`. -/
def baseStrC (s : St) : CR String :=
  match argItems s with
  | [] => .ok "" s
  | [x] => conv true x s
  | _ => tupleRepr s.args s

/-- `BaseException_repr`, `Objects/exceptions.c:184-202`, for a class named `E`. -/
def baseReprC (s : St) : CR String :=
  match argItems s with
  | [x] => match conv false x s with
    | .ok r s => .ok ("E(" ++ r ++ ")") s
    | .raise s => .raise s
    | .ub w s => .ub w s
  | _ => match tupleRepr s.args s with
    | .ok r s => .ok ("E" ++ r) s
    | .raise s => .raise s
    | .ub w s => .ub w s

/-- `KeyError_str`, `Objects/exceptions.c:3018-3035`. -/
def keyStrC (s : St) : CR String :=
  match argItems s with
  | [x] => conv false x s
  | _ => baseStrC s

/-- A state Python code can reach (type invariants): tuple addresses distinct and below `fresh`,
and no Python reference to an address not yet used; `self->args` a live tuple, whose `ext` counts
the exception's reference; and every object a method assigns into `e.args` held from outside
tuples, since the method's code names it (a global, a closure or an attribute). -/
def wf (s : St) : Prop :=
  (∀ p ∈ s.tups, p.1 < s.fresh) ∧ (s.tups.map (·.1)).Nodup ∧
  (∀ t, s.fresh ≤ t → s.pyT t = 0) ∧
  (∃ tt, findT s s.args = some tt ∧ 1 ≤ tt.ext) ∧
  (∀ a, ∀ m ∈ [s.str a, s.repr a], ∀ xs, Act.setArgs xs ∈ m.acts → ∀ x ∈ xs, x = 0 ∨ 1 ≤ s.ext x)

/-! ## Lemmas -/

def fT (L : List (Nat × TObj)) (t : Nat) : Option TObj := (L.find? (·.1 == t)).map (·.2)

theorem fT_map (L : List (Nat × TObj)) (t t' : Nat) (f : TObj → TObj) :
    fT (L.map fun p => (p.1, if p.1 = t' then f p.2 else p.2)) t =
      if t = t' then (fT L t).map f else fT L t := by
  induction L with
  | nil => by_cases h : t = t' <;> simp [fT, h]
  | cons p L ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : k = t
    · subst hk
      by_cases h : k = t' <;> simp [fT, h]
    · have hb : (k == t) = false := by simpa using hk
      simp only [fT, List.map_cons, List.find?_cons, hb] at ih ⊢
      exact ih

theorem findT_modT (s : St) (t t' : Nat) (f : TObj → TObj) :
    findT (modT s t' f) t = if t = t' then (findT s t).map f else findT s t :=
  fT_map s.tups t t' f

/-- Tuple `t` with items `xs` is held from outside `self->args` (the repr list). -/
def Hold (t : Nat) (xs : List Nat) (s : St) : Prop :=
  t < s.fresh ∧ ∃ e, findT s t = some ⟨e, xs⟩ ∧ (if s.args = t then 2 else 1) ≤ e

theorem hold_incObj {t : Nat} {xs : List Nat} {s : St} (a : Nat) (h : Hold t xs s) :
    Hold t xs (incObj s a) := h

theorem hold_decObj {t : Nat} {xs : List Nat} {s : St} (a : Nat) (h : Hold t xs s) :
    Hold t xs (decObj s a) := h

theorem hold_runAct {t : Nat} {xs : List Nat} {s : St} (act : Act) (h : Hold t xs s) :
    Hold t xs (runAct s act) := by
  obtain ⟨hf, e, he, hle⟩ := h
  cases act with
  | drop a => exact ⟨hf, e, he, hle⟩
  | dropT u => exact ⟨hf, e, he, hle⟩
  | setArgs ys =>
    have hne : t ≠ s.fresh := Nat.ne_of_lt hf
    have h1 : findT (pushT s ys) t = some ⟨e, xs⟩ := by
      have hb : (s.fresh == t) = false := by simp [Ne.symm hne]
      simp only [findT, pushT, List.find?_cons, hb]
      exact he
    refine ⟨Nat.lt_succ_of_lt hf, ?_⟩
    show ∃ e', findT (modT (pushT s ys) s.args _) t = some ⟨e', xs⟩ ∧
      (if s.fresh = t then 2 else 1) ≤ e'
    rw [findT_modT, h1, if_neg (Ne.symm hne)]
    by_cases ha : t = s.args
    · rw [if_pos ha]
      rw [if_pos ha.symm] at hle
      exact ⟨e - 1, rfl, by omega⟩
    · rw [if_neg ha]
      rw [if_neg (fun h' => ha h'.symm)] at hle
      exact ⟨e, rfl, hle⟩

theorem hold_foldl {t : Nat} {xs : List Nat} (acts : List Act) :
    ∀ s, Hold t xs s → Hold t xs (acts.foldl runAct s) := by
  induction acts with
  | nil => intro s h; exact h
  | cons a acts ih => intro s h; exact ih _ (hold_runAct a h)

theorem mem_of_findT {s : St} {t : Nat} {tt : TObj} (h : findT s t = some tt) :
    ∃ p ∈ s.tups, p.2 = tt := by
  simp only [findT, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p, List.mem_of_find?_eq_some hp, rfl⟩

theorem live_of_hold {t : Nat} {xs : List Nat} {s : St} {a : Nat} (h : Hold t xs s) (ha : a ∈ xs) :
    live s a = true := by
  obtain ⟨_, e, he, hle⟩ := h
  obtain ⟨p, hp, hpe⟩ := mem_of_findT he
  have h1 : 1 ≤ e := by split at hle <;> omega
  have hc : p.2.items.contains a = true := by
    rw [hpe]
    first | exact List.elem_eq_true_of_mem ha | simpa using ha
  have hany : s.tups.any (fun p => decide (1 ≤ p.2.ext + s.pyT p.1) && p.2.items.contains a) = true :=
    List.any_eq_true.mpr ⟨p, hp, by rw [hc, hpe]; simp; omega⟩
  unfold live
  rw [hany]
  simp

/-- The outcome is not undefined behaviour and its state satisfies `P`. -/
def CR.okWith {α : Type} (P : St → Prop) : CR α → Prop
  | .ok _ s => P s
  | .raise s => P s
  | .ub _ _ => False

theorem conv_hold {t : Nat} {xs : List Nat} {s : St} {a : Nat} (b : Bool) (h : Hold t xs s)
    (ha : a ∈ xs) : (conv b a s).okWith (Hold t xs) := by
  unfold conv
  by_cases h0 : a = 0
  · simp [h0, CR.okWith, h]
  · have hl := live_of_hold h ha
    simp only [h0, ite_false, hl, Bool.true_eq_false]
    generalize (if b = true then s.str a else s.repr a) = m
    have h3 : Hold t xs (decObj (m.acts.foldl runAct (incObj s a)) a) :=
      hold_decObj a (hold_foldl _ _ (hold_incObj a h))
    cases m.result with
    | str r => exact h3
    | raise => exact h3
    | nonStr => simp [live_of_hold h3 ha, CR.okWith, h3]

theorem reprItems_hold {t : Nat} {xs : List Nat} :
    ∀ ys : List Nat, (∀ y ∈ ys, y ∈ xs) → ∀ s, Hold t xs s → (reprItems ys s).okWith (Hold t xs) := by
  intro ys
  induction ys with
  | nil => intro _ s h; exact h
  | cons y ys ih =>
    intro hsub s h
    have hc := conv_hold false h (hsub y (List.mem_cons_self ..))
    have hsub' : ∀ z ∈ ys, z ∈ xs := fun z hz => hsub z (List.mem_cons_of_mem _ hz)
    simp only [reprItems]
    split
    · rename_i r s1 hcv
      rw [hcv] at hc
      have hr := ih hsub' s1 hc
      split
      · rename_i rs s2 hri
        rw [hri] at hr
        exact hr
      · rename_i s2 hri
        rw [hri] at hr
        exact hr
      · rename_i w s2 hri
        rw [hri] at hr
        exact hr.elim
    · rename_i s1 hcv
      rw [hcv] at hc
      exact hc
    · rename_i w s1 hcv
      rw [hcv] at hc
      exact hc.elim

/-- `tuple_repr` of a tuple whose holder outside the repr list is accounted for never reads freed
memory. -/
theorem tupleRepr_noUb {s : St} {t : Nat} {tt : TObj} (hf : t < s.fresh) (ht : findT s t = some tt)
    (hargs : s.args = t → 1 ≤ tt.ext) : (tupleRepr t s).isUb = false := by
  unfold tupleRepr
  rw [ht]
  simp only
  by_cases hn : tt.items = []
  · simp [hn, CR.isUb]
  · simp only [hn, ite_false]
    have hh : Hold t tt.items (incTup s t) := by
      refine ⟨hf, tt.ext + 1, ?_, ?_⟩
      · simp [incTup, findT_modT, ht]
      · show (if s.args = t then 2 else 1) ≤ tt.ext + 1
        by_cases ha : s.args = t
        · have := hargs ha; simp [ha]; omega
        · simp [ha]
    have hr := reprItems_hold tt.items (fun y hy => hy) _ hh
    revert hr
    cases reprItems tt.items (incTup s t) <;> simp [CR.okWith, CR.isUb]

theorem wf_args {s : St} (h : wf s) : s.args < s.fresh ∧ ∃ tt, findT s s.args = some tt ∧ 1 ≤ tt.ext := by
  obtain ⟨hlt, _, _, ⟨tt, ht, he⟩, _⟩ := h
  refine ⟨?_, tt, ht, he⟩
  simp only [findT, Option.map_eq_some_iff] at ht
  obtain ⟨q, hq, _⟩ := ht
  have hq1 : q.1 = s.args := by simpa using List.find?_some hq
  exact hq1 ▸ hlt q (List.mem_of_find?_eq_some hq)

/-! ## Properties -/

/-- **`str(e)` with one argument never reads freed memory**, from every reachable state and for
every method of the item that assigns `e.args`. Refuted: the 1-argument path of the bug. -/
def BaseExceptionStrNoCrash : Prop :=
  ∀ s : St, wf s → (argItems s).length = 1 → (baseStrC s).isUb = false

/-- **`repr(e)` with one argument never reads freed memory.** Refuted. -/
def BaseExceptionReprNoCrash : Prop :=
  ∀ s : St, wf s → (argItems s).length = 1 → (baseReprC s).isUb = false

/-- **`str(KeyError(k))` with one argument never reads freed memory.** Refuted. -/
def KeyErrorStrNoCrash : Prop :=
  ∀ s : St, wf s → (argItems s).length = 1 → (keyStrC s).isUb = false

/-- **`str(e)` with no argument or two or more never reads freed memory.** From every reachable
state, whatever the items' methods do (`e.args` assignments, drops of any reference Python code
holds, the frame's `self` included): with no argument the result is the constant `""`; with two or
more `tuple_repr`'s `Py_ReprEnter` holds the tuple and so its items (`tupleobject.c:298`,
`object.c:3136`) until `Py_ReprLeave` (`tupleobject.c:346`, `:351`), and Python code cannot drop
that reference (except through `gc.get_referrers` or `gc.get_objects`, excluded by the stated hypothesis; see the module doc). With one
argument there is no such statement: any reference besides `e.args` can be dropped by the method
(`heldLone_ub`). -/
def BaseExceptionStrNoCrashElse : Prop :=
  ∀ s : St, wf s → (argItems s).length ≠ 1 → (baseStrC s).isUb = false

/-- **`repr(e)`: the same for `BaseException_repr`**; with no argument `tuple_repr` returns
`"()"` before anything else (`tupleobject.c:290-292`). -/
def BaseExceptionReprNoCrashElse : Prop :=
  ∀ s : St, wf s → (argItems s).length ≠ 1 → (baseReprC s).isUb = false

/-- **`str(KeyError(...))`: the same for `KeyError_str`**, whose other counts go through
`BaseException_str` (`exceptions.c:3034`). -/
def KeyErrorStrNoCrashElse : Prop :=
  ∀ s : St, wf s → (argItems s).length ≠ 1 → (keyStrC s).isUb = false

theorem tupleRepr_args_noUb {s : St} (h : wf s) : (tupleRepr s.args s).isUb = false := by
  obtain ⟨hf, tt, ht, he⟩ := wf_args h
  exact tupleRepr_noUb hf ht (fun _ => he)

theorem baseStrC_else {s : St} (h : wf s) (hn : (argItems s).length ≠ 1) :
    (baseStrC s).isUb = false := by
  unfold baseStrC
  match hm : argItems s with
  | [] => simp [CR.isUb]
  | [x] => rw [hm] at hn; simp at hn
  | _ :: _ :: _ => exact tupleRepr_args_noUb h

theorem baseExceptionStrNoCrashElse_proven : BaseExceptionStrNoCrashElse :=
  fun _ h hn => baseStrC_else h hn

theorem baseExceptionReprNoCrashElse_proven : BaseExceptionReprNoCrashElse := by
  intro s h hn
  unfold baseReprC
  have ht := tupleRepr_args_noUb h
  match hm : argItems s with
  | [x] => rw [hm] at hn; simp at hn
  | [] => revert ht; cases tupleRepr s.args s <;> simp [CR.isUb]
  | _ :: _ :: _ => revert ht; cases tupleRepr s.args s <;> simp [CR.isUb]

theorem keyErrorStrNoCrashElse_proven : KeyErrorStrNoCrashElse := by
  intro s h hn
  unfold keyStrC
  match hm : argItems s with
  | [x] => rw [hm] at hn; simp at hn
  | [] => exact baseStrC_else h hn
  | _ :: _ :: _ => exact baseStrC_else h hn

/-- The method of the reproducer: `e.args = ()`, then `return 1`. -/
def dropArgs : Meth := { acts := [.setArgs []], result := .nonStr }

/-- `e = Exception(S())`, where `S.__str__` and `S.__repr__` run `e.args = ()` and return `1`:
the item (object 1) is held only by the args tuple (tuple 0). The reproducer of
`typeobj-exc-str-borrowed-arg-free`. -/
def uafArg : St :=
  { str := fun a => if a = 1 then dropArgs else { result := .str "" },
    repr := fun a => if a = 1 then dropArgs else { result := .str "" },
    ext := fun _ => 0, tups := [(0, ⟨1, [1]⟩)], pyT := fun _ => 0, args := 0, fresh := 1 }

theorem uafArg_wf : wf uafArg := by
  refine ⟨by simp [uafArg], by simp [uafArg], fun _ _ => rfl, ⟨_, rfl, Nat.le_refl _⟩, ?_⟩
  intro a m hm xs hx x hxm
  by_cases ha : a = 1 <;> simp_all [uafArg, dropArgs]

theorem uafArg_one : (argItems uafArg).length = 1 := by decide

theorem baseExceptionStrNoCrash_refuted : ¬BaseExceptionStrNoCrash := by
  intro h
  have := h uafArg uafArg_wf uafArg_one
  have hu : (baseStrC uafArg).isUb = true := by decide
  rw [hu] at this
  exact Bool.noConfusion this

theorem baseExceptionReprNoCrash_refuted : ¬BaseExceptionReprNoCrash := by
  intro h
  have := h uafArg uafArg_wf uafArg_one
  have hu : (baseReprC uafArg).isUb = true := by decide
  rw [hu] at this
  exact Bool.noConfusion this

theorem keyErrorStrNoCrash_refuted : ¬KeyErrorStrNoCrash := by
  intro h
  have := h uafArg uafArg_wf uafArg_one
  have hu : (keyStrC uafArg).isUb = true := by decide
  rw [hu] at this
  exact Bool.noConfusion this

/-- **The same state with a method that returns a `str` is fine**: the item is freed as the
method returns, but nothing reads it afterwards, so `str(e)` is the method's result. This is
what 3.15.2 prints when `__str__` returns `"s"`; only the `%T` error path reads the freed item. -/
def StrResultOnUafArgOk : Prop :=
  ∃ s', baseStrC { uafArg with str := fun a => if a = 1 then { acts := [.setArgs []], result := .str "s" } else { result := .str "" } } = .ok "s" s'

theorem strResultOnUafArgOk_proven : StrResultOnUafArgOk := ⟨_, rfl⟩

/-- `Exception(S(), S())` with the reproducer's methods: both items are held only by the args
tuple. -/
def uafTwo : St :=
  { uafArg with tups := [(0, ⟨1, [1, 2]⟩)], repr := fun a => if a = 1 ∨ a = 2 then dropArgs else { result := .str "" } }

/-- **With two arguments the reproducer's methods raise the `TypeError` and read nothing freed**,
in `str`, `repr` and `KeyError` `str` alike: what 3.15.2 under `-X dev` prints
(`TypeError: S.__repr__() must return a str, not int`). -/
def TwoArgsRaise : Prop :=
  (∃ s', baseStrC uafTwo = .raise s') ∧ (∃ s', baseReprC uafTwo = .raise s') ∧
    (∃ s', keyStrC uafTwo = .raise s')

theorem twoArgsRaise_proven : TwoArgsRaise := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- A method that returns `""` and does nothing else. -/
def emptyMeth : Meth := { result := .str "" }

/-- The method of `g = S(); e = Exception(g)` where `S.__str__`/`__repr__` run `global g; del g;
e.args = (); return 1`. -/
def dropHeld : Meth := { acts := [.drop 1, .setArgs []], result := .nonStr }

/-- The item (object 1) is held by the args tuple and by the global `g`. -/
def heldArg : St :=
  { uafArg with
    ext := fun a => if a = 1 then 1 else 0
    str := fun a => if a = 1 then dropHeld else emptyMeth
    repr := fun a => if a = 1 then dropHeld else emptyMeth }

/-- **A lone argument with a reference of its own is still read after it is freed**: the method
drops that reference and `e.args`, so the frame's is the last one. What 3.15.2 does under
`-X dev` (SIGSEGV in `str`, `repr` and `KeyError` `str`); an earlier version of this file claimed
the opposite, from a model whose methods could only assign `e.args`. -/
theorem heldLone_ub : wf heldArg ∧ argItems heldArg = [1] ∧ heldArg.ext 1 = 1 ∧
    (baseStrC heldArg).isUb = true ∧ (baseReprC heldArg).isUb = true ∧
    (keyStrC heldArg).isUb = true := by
  refine ⟨⟨by simp [heldArg, uafArg], by simp [heldArg, uafArg], fun _ _ => rfl,
    ⟨_, rfl, Nat.le_refl _⟩, ?_⟩, by decide, rfl, by decide, by decide, by decide⟩
  intro a m hm xs hx x hxm
  by_cases ha : a = 1 <;> simp_all [heldArg, dropHeld, emptyMeth]

/-- `Exception(g1, g2)` where each method runs `del g1, g2, t; e.args = (); return 1`, with
`t = e.args` held (tuple 0 has one Python reference) and both items held by globals. -/
def dropTwo : Meth := { acts := [.drop 1, .drop 2, .dropT 0, .setArgs []], result := .nonStr }

def heldTwo : St :=
  { uafArg with
    tups := [(0, ⟨1, [1, 2]⟩)]
    pyT := fun t => if t = 0 then 1 else 0
    ext := fun a => if a = 1 ∨ a = 2 then 1 else 0
    str := fun a => if a = 1 ∨ a = 2 then dropTwo else emptyMeth
    repr := fun a => if a = 1 ∨ a = 2 then dropTwo else emptyMeth }

/-- **Dropping every Python reference with two arguments still raises the `TypeError`**, as
3.15.2 does under `-X dev`: the repr list holds the tuple. -/
def TwoArgsDropRaise : Prop :=
  (∃ s', baseStrC heldTwo = .raise s') ∧ (∃ s', baseReprC heldTwo = .raise s') ∧
    (∃ s', keyStrC heldTwo = .raise s')

theorem twoArgsDropRaise_proven : TwoArgsDropRaise := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

end PyLean.TypeObj.BaseStrC
