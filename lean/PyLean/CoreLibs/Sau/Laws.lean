import PyLean.CoreLibs.Sau.Model

/-! What the functions of Sau do (Python/sysmodule.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Sau
open PyLean.CoreLibs.Flp (T cs)

/-- f n is what comes out when each loop has at most n steps, `none` when this is not enough. What comes out is an r with P r; and for each such r it comes out, from some n on. -/
def Computes {X : Type} (f : Nat → Option X) (P : X → Prop) : Prop := (∀ n r, f n = some r → P r) ∧ ∀ r, P r → ∃ n, ∀ m, n ≤ m → f m = some r

section
variable {O H V S : Type} (W : World O H V S)
/-- While a hook of C runs, hooks of C can only be added at the end. -/
def Grows : Prop := ∀ e event args s, ∃ l, (W.chook e event args s).2.chooks = s.chooks ++ l
/-- The hooks of C from number i on are called, each with the state that the one before it left and with the same tuple; also one that was added meanwhile. At the end is true, or false when a hook gave a negative number: then no other one is called. -/
inductive CRun (event : List Nat) (args : O) : Nat → St O H S → Bool → St O H S → Prop
  | over {i s} : s.chooks[i]? = none → CRun event args i s true s
  | refused {i s e r t} : s.chooks[i]? = some e → W.chook e event args s = (r, t) → r < 0 → CRun event args i s false t
  | next {i s e r t b u} : s.chooks[i]? = some e → W.chook e event args s = (r, t) → 0 ≤ r → CRun event args (i + 1) t b u → CRun event args i s b u
/-- can is what hook.`__cantrace__` says: its truth, and without this attribute the number of PyObject_GetOptionalAttr(). -/
def CanTrace (hook : O) (s : St O H S) (can : Int) (t : St O H S) : Prop :=
  (∀ r u, W.cantrace hook s = (r, none, u) → can = r ∧ t = u) ∧ ∀ r o u, W.cantrace hook s = (r, some o, u) → W.isTrue o u = (can, t)
/-- hook(name, args) gives o; when can is not 0, tstate->tracing is one less during the call. -/
def Called (hook name args : O) (can : Int) (s : St O H S) (o : Option O) (t : St O H S) : Prop :=
  (can = 0 → W.call hook name args s = (o, t)) ∧
  (can ≠ 0 → ∃ u, W.call hook name args { s with tracing := s.tracing - 1 } = (o, u) ∧ t = { u with tracing := u.tracing + 1 })
/-- The hooks of Python from number i on are called in order, also one that was added meanwhile; the first one whose `__cantrace__` or whose call fails is the last. At the end of the list a StopIteration that a hook of C has left set is dropped. -/
inductive PRun (name args : O) : Nat → St O H S → St O H S → Prop
  | over {i s} : (s.hooks.getD [])[i]? = none → (∀ e, s.exc = some e → W.isStopIteration e = false) → PRun name args i s s
  | dropped {i s e} : (s.hooks.getD [])[i]? = none → s.exc = some e → W.isStopIteration e = true → PRun name args i s { s with exc := none }
  | unknown {i s hook can t} : (s.hooks.getD [])[i]? = some hook → CanTrace W hook s can t → can < 0 → PRun name args i s t
  | raised {i s hook can t u} : (s.hooks.getD [])[i]? = some hook → CanTrace W hook s can t → 0 ≤ can → Called W hook name args can t none u → PRun name args i s u
  | next {i s hook can t o u v} : (s.hooks.getD [])[i]? = some hook → CanTrace W hook s can t → 0 ≤ can → Called W hook name args can t (some o) u → PRun name args (i + 1) u v → PRun name args i s v
/-- a is the tuple of arguments: an empty one without a format, else what the format gives, in a tuple of its own when it is none. `none`: this failed. -/
def Args (fmt : List Nat) (vargs : V) (s : St O H S) (a : Option O) (t : St O H S) : Prop :=
  (fmt = [] → W.empty s = (a, t)) ∧
  (fmt ≠ [] → (∀ u, W.build fmt vargs s = (none, u) → a = none ∧ t = u) ∧
    ∀ o u, W.build fmt vargs s = (some o, u) → (W.isTuple o = true → a = some o ∧ t = u) ∧ (W.isTuple o = false → W.pack o u = (a, t)))
/-- What an event gives when there is a hook: -1 with the exception that came, or 0 with the exception that was set before. -/
inductive Ends (event fmt : List Nat) (vargs : V) (s : St O H S) : Int × St O H S → Prop
  | noArgs {t} : Args W fmt vargs { s with exc := none } none t → Ends event fmt vargs s (-1, t)
  | refused {a t u} : Args W fmt vargs { s with exc := none } (some a) t → CRun W event a 0 t false u → Ends event fmt vargs s (-1, u)
  | onlyC {a t u} : Args W fmt vargs { s with exc := none } (some a) t → CRun W event a 0 t true u → u.hooks = none → Ends event fmt vargs s (0, { u with exc := s.exc })
  | noName {a t u v} : Args W fmt vargs { s with exc := none } (some a) t → CRun W event a 0 t true u → u.hooks ≠ none → W.str event u = (none, v) → Ends event fmt vargs s (-1, v)
  | raised {a t u name v w} : Args W fmt vargs { s with exc := none } (some a) t → CRun W event a 0 t true u → u.hooks ≠ none → W.str event u = (some name, v) →
      PRun W name a 0 { v with tracing := v.tracing + 1 } w → w.exc ≠ none → Ends event fmt vargs s (-1, { w with tracing := w.tracing - 1 })
  | heard {a t u name v w} : Args W fmt vargs { s with exc := none } (some a) t → CRun W event a 0 t true u → u.hooks ≠ none → W.str event u = (some name, v) →
      PRun W name a 0 { v with tracing := v.tracing + 1 } w → w.exc = none → Ends event fmt vargs s (0, { w with tracing := w.tracing - 1, exc := s.exc })
/-- r comes out of an event: 0 and nothing else without a thread state or without any hook. -/
def Result (ts : Bool) (event fmt : List Nat) (vargs : V) (s : St O H S) (r : Int × St O H S) : Prop :=
  (ts = false ∨ s.chooks = [] ∧ s.hooks = none → r = (0, s)) ∧ (ts = true → s.chooks ≠ [] ∨ s.hooks ≠ none → Ends W event fmt vargs s r)
/-- A hook of C comes to the end of the list, or there is no memory for the item; a MemoryError needs a thread state. -/
def AddedC (ts : Bool) (hook : H) (s : St O H S) (r : Int × St O H S) : Prop :=
  (∀ t, W.malloc s = (true, t) → r = (0, { t with chooks := t.chooks ++ [hook] })) ∧
  ∀ t, W.malloc s = (false, t) → (ts = true → r = (-1, W.noMemory t)) ∧ (ts = false → r = (-1, t))
/-- The same for a hook of Python, with a new list for the first one. -/
def AddedPy (hook : O) (s : St O H S) (r : Option O × St O H S) : Prop :=
  let append (l : List O) (s : St O H S) : Prop := (∀ t, W.append hook s = (true, t) → t.hooks = some l → r = (some W.nothing, { t with hooks := some (l ++ [hook]) })) ∧ ∀ t, W.append hook s = (false, t) → r = (none, t)
  (∀ l, s.hooks = some l → append l s) ∧
  (s.hooks = none → (∀ t, W.newList s = (true, t) → append [] { t with hooks := some [] }) ∧ ∀ t, W.newList s = (false, t) → r = (none, t))
/-- PyList_Append() leaves the list as it is until the item is there. -/
def Appends : Prop := ∀ o s, (W.append o s).2.hooks = s.hooks
end

structure Fns where
  should : ∀ {O H S : Type}, Option (St O H S) → Bool
  tstate : ∀ {O H V S : Type}, World O H V S → Nat → Bool → List Nat → Option (List Nat) → V → St O H S → Option (Int × St O H S)
  audit : ∀ {O H V S : Type}, World O H V S → Nat → Bool → List Nat → Option (List Nat) → V → St O H S → Option (Int × St O H S)
  publicAudit : ∀ {O H V S : Type}, World O H V S → Nat → List Nat → Option (List Nat) → V → St O H S → Option (Int × St O H S)
  auditTuple : ∀ {O H V S : Type}, World O H V S → Nat → List Nat → Option O → St O H S → Option (Int × St O H S)
  clear : ∀ {O H V S : Type}, World O H V S → Nat → Bool → St O H S → Option (St O H S)
  insert : ∀ {H : Type}, List H → H → List H
  addC : ∀ {O H V S : Type}, World O H V S → Nat → H → St O H S → Option (Int × St O H S)
  addPy : ∀ {O H V S : Type}, World O H V S → Nat → O → St O H S → Option (Option O × St O H S)
  sysAudit : ∀ {O H V S : Type}, World O H V S → Nat → List Nat → O → St O H S → Option (Option O × St O H S)
def fns : Fns := ⟨should_, fun W => tstate_ W, fun W => audit_ W, fun W => publicAudit_ W, fun W => auditTuple_ W, fun W => clear_ W, insert_, fun W => addC_ W, fun W => addPy_ W, fun W => sysAudit_ W⟩

structure Law (F : Fns) : Prop where
  should : ∀ {O H S : Type}, F.should (none : Option (St O H S)) = false ∧ ∀ s : St O H S, F.should (some s) = true ↔ s.chooks ≠ [] ∨ s.hooks ≠ none
  tstate : ∀ {O H V S : Type} (W : World O H V S), Grows W → ∀ ts event fmt vargs s, Computes (fun n => F.tstate W n ts event fmt vargs s) (Result W ts event (fmt.getD []) vargs s)
  audit : ∀ {O H V S : Type} (W : World O H V S), Grows W → ∀ ts event fmt vargs s, Computes (fun n => F.audit W n ts event fmt vargs s) (Result W ts event (fmt.getD []) vargs s)
  publicAudit : ∀ {O H V S : Type} (W : World O H V S), Grows W → ∀ event fmt vargs s, Computes (fun n => F.publicAudit W n event fmt vargs s) (Result W s.thread event (fmt.getD []) vargs s)
  auditTuple : ∀ {O H V S : Type} (W : World O H V S), Grows W → ∀ event s,
    Computes (fun n => F.auditTuple W n event none s) (Result W s.thread event [] W.noargs s) ∧
    ∀ a, (W.isTuple a = true → Computes (fun n => F.auditTuple W n event (some a) s) (Result W s.thread event [79] (W.one a) s)) ∧
      (W.isTuple a = false → ∀ n, F.auditTuple W n event (some a) s = some (-1, W.typeError (cs "args must be tuple, got ") a s))
  clear : ∀ {O H V S : Type} (W : World O H V S), Grows W → ∀ ts s, (ts = false ∨ s.finalizing = false → ∀ n, F.clear W n ts s = some s) ∧
    (ts = true → s.finalizing = true → ∀ t, t = (if s.verbose = 0 then s else W.stderr (cs "# clear sys.audit hooks\n") s) →
      Computes (fun n => F.clear W n ts s) fun u => ∃ r v, Result W true (bytes "cpython._PySys_ClearAuditHooks") [] W.noargs t (r, v) ∧ u = { v with exc := none, chooks := [] })
  insert : ∀ {H : Type} (l : List H) e, F.insert l e = l ++ [e]
  addC : ∀ {O H V S : Type} (W : World O H V S), Grows W → ∀ hook s,
    (s.initialized = false ∨ s.thread = false → ∀ n, ∃ r, F.addC W n hook s = some r ∧ AddedC W false hook s r) ∧
    (s.initialized = true → s.thread = true → Computes (fun n => F.addC W n hook s) fun r => ∃ q t, Result W true (bytes "sys.addaudithook") [] W.noargs s (q, t) ∧
      (0 ≤ q → AddedC W true hook t r) ∧
      (q < 0 → (∀ e, t.exc = some e → W.isRuntimeError e = true → r = (0, { t with exc := none })) ∧ ((∀ e, t.exc = some e → W.isRuntimeError e = false) → r = (-1, t))))
  addPy : ∀ {O H V S : Type} (W : World O H V S), Grows W → Appends W → ∀ hook s,
    Computes (fun n => F.addPy W n hook s) fun r => ∃ q t, Result W true (bytes "sys.addaudithook") [] W.noargs s (q, t) ∧
      (0 ≤ q → AddedPy W hook t r) ∧
      (q < 0 → (∀ e, t.exc = some e → W.isException e = true → r = (some W.nothing, { t with exc := none })) ∧ ((∀ e, t.exc = some e → W.isException e = false) → r = (none, t)))
  sysAudit : ∀ {O H V S : Type} (W : World O H V S), Grows W → ∀ event args s,
    Computes (fun n => F.sysAudit W n event args s) fun r => ∃ q t, Result W true event [79] (W.one args) s (q, t) ∧ (q < 0 → r = (none, t)) ∧ (0 ≤ q → r = (some W.nothing, t))
end PyLean.CoreLibs.Sau
