import PyLean.CoreLibs.Cll.Model

/-!
What each function of Objects/call.c gives, for each state and each outside. A predicate `…At … s K` says that the function, begun in the state s, ends with a result for which K holds; the laws take `y = ·` for K.
-/

namespace PyLean.CoreLibs.Cll

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt

structure Fns where
  nullError : ∀ {O E S : Type}, Option E → L E S O
  check : ∀ {O E S : Type}, World O E S → Option O → String → Ret O E → L E S O
  slotResult : String → String → Bool → Bool → Option String
  notCallable : ∀ {O E S : Type}, World O E S → O → L E S O
  asDict : ∀ {O E S : Type}, World O E S → List O → O → L E S O
  makeTp : ∀ {O E S : Type}, World O E S → O → Option Ptr → Nat → Option O → L E S O
  function : ∀ {O E S : Type}, World O E S → O → S → Bool
  callNoArgs : ∀ {O E S : Type}, World O E S → O → L E S O
  unpackDict : ∀ {O E S : Type} [Inhabited O], World O E S → Option Ptr → Nat → O → L E S (Ptr × O)
  vectorDictT : ∀ {O E S : Type} [Inhabited O], World O E S → O → Option Ptr → Nat → Option O → L E S O
  vectorDict : ∀ {O E S : Type} [Inhabited O], World O E S → O → Option Ptr → Nat → Option O → L E S O
  vectorCallT : ∀ {O E S : Type} [Inhabited O], World O E S → O → O → Option O → L E S (Ret O E)
  vectorCall : ∀ {O E S : Type} [Inhabited O], World O E S → O → O → Option O → L E S (Ret O E)
  vectorcall : ∀ {O E S : Type}, World O E S → O → Option Ptr → Nat → Option O → L E S O
  callT : ∀ {O E S : Type} [Inhabited O], World O E S → O → O → Option O → L E S (Ret O E)
  call : ∀ {O E S : Type} [Inhabited O], World O E S → O → O → Option O → L E S (Ret O E)
  cfunctionCall : ∀ {O E S : Type} [Inhabited O], World O E S → O → O → Option O → L E S (Ret O E)
  callOneArg : ∀ {O E S : Type} [Inhabited O], World O E S → O → O → L E S O
  functionVector : ∀ {O E S : Type}, World O E S → O → Option Ptr → Nat → Option O → L E S (Ret O E)
  callWithKw : ∀ {O E S : Type} [Inhabited O], World O E S → O → Option O → Option O → L E S (Ret O E)
  callObject : ∀ {O E S : Type} [Inhabited O], World O E S → O → Option O → L E S (Ret O E)
  callPrepend : ∀ {O E S : Type} [Inhabited O], World O E S → O → O → O → Option O → L E S O
  callVa : ∀ {O E S : Type}, World O E S → Option E → Option O → Option String → List O → L E S O
  callFunction : ∀ {O E S : Type}, World O E S → Option E → Option O → Option String → List O → L E S O
  evalFunction : ∀ {O E S : Type}, World O E S → Option E → Option O → Option String → List O → L E S O
  functionSizeT : ∀ {O E S : Type}, World O E S → Option E → Option O → Option String → List O → L E S O
  callmethod : ∀ {O E S : Type}, World O E S → O → Option String → List O → L E S O
  callMethod : ∀ {O E S : Type}, World O E S → Option E → Option O → Option String → Option String → List O → L E S O
  evalMethod : ∀ {O E S : Type}, World O E S → Option E → Option O → Option String → Option String → List O → L E S O
  methodSizeT : ∀ {O E S : Type}, World O E S → Option E → Option O → Option String → Option String → List O → L E S O
  callMethodO : ∀ {O E S : Type}, World O E S → Option E → Option O → Option O → Option String → List O → L E S O
  callMethodId : ∀ {O E S : Type}, World O E S → Option E → Option O → Option String → Option String → List O → L E S O
  callMethodFormat : ∀ {O E S : Type}, World O E S → O → Option String → List O → L E S O
  vacall : ∀ {O E S : Type}, World O E S → Option E → Option O → Option O → List O → L E S O
  vectorPrepend : ∀ {O E S : Type}, World O E S → O → O → Option Ptr → Nat → Option O → L E S O
  vectorMethod : ∀ {O E S : Type} [DecidableEq O], World O E S → O → Ptr → Nat → Option O → L E S O
  methodObjArgs : ∀ {O E S : Type}, World O E S → Option E → Option O → Option O → List O → L E S O
  functionObjArgs : ∀ {O E S : Type}, World O E S → Option E → Option O → List O → L E S O
def fns : Fns where
  nullError := nullError_
  check := check_
  slotResult := slotResult_
  notCallable := notCallable_
  asDict := asDict_
  makeTp := makeTp_
  function := function_
  callNoArgs := callNoArgs_
  unpackDict := unpackDict_
  vectorDictT := vectorDictT_
  vectorDict := vectorDict_
  vectorCallT := vectorCallT_
  vectorCall := vectorCall_
  vectorcall := vectorcall_
  callT := callT_
  call := call_
  cfunctionCall := cfunctionCall_
  callOneArg := callOneArg_
  functionVector := functionVector_
  callWithKw := callWithKw_
  callObject := callObject_
  callPrepend := callPrepend_
  callVa := callVa_
  callFunction := callFunction_
  evalFunction := evalFunction_
  functionSizeT := functionSizeT_
  callmethod := callmethod_
  callMethod := callMethod_
  evalMethod := evalMethod_
  methodSizeT := methodSizeT_
  callMethodO := callMethodO_
  callMethodId := callMethodId_
  callMethodFormat := callMethodFormat_
  vacall := vacall_
  vectorPrepend := vectorPrepend_
  vectorMethod := vectorMethod_
  methodObjArgs := methodObjArgs_
  functionObjArgs := functionObjArgs_

section
variable {O E S α β : Type}
/-- An exception of the outside is the result; else k goes on with the answer. -/
def Asks (r : Except E α × S) (K : Res E S β → Prop) (k : α → S → Prop) : Prop := match r with | (.error e, s) => K (.error (.out e), s) | (.ok a, s) => k a s
def Raises (cls msg : String) (s : S) (K : Res E S β → Prop) : Prop := K (.error (.new cls msg), s)
/-- An object is given on. NULL without an exception is a SystemError with the repr() of the callee or the name of the place. An object with an exception e is a SystemError, too, or what the repr() raises, with e as the cause. -/
def CheckedAt (W : World O E S) (c : Option O) (wh : String) (r : Ret O E) (s : S) (K : Res E S O → Prop) : Prop := match r with
  | .val x => K (.ok x, s)
  | .null => match c with
    | some c => Asks (W.repr c s) K fun t s => Raises "SystemError" s!"{t} returned NULL without setting an exception" s K
    | none => Raises "SystemError" s!"{wh} returned NULL without setting an exception" s K
  | .both _ e => let ends := fun x s => K (.error (.out (W.withCause x e s).1), (W.withCause x e s).2)
    match c with
    | some c => match W.repr c s with | (.ok t, s) => ends (.new "SystemError" s!"{t} returned a result with an exception set") s | (.error x, s) => ends (.out x) s
    | none => ends (.new "SystemError" s!"{wh} returned a result with an exception set") s
/-- 'NAME' object is not callable, with a hint for a module that has something callable of its own name; what goes wrong in the search for that is dropped. -/
def NotCallableAt (W : World O E S) (c : O) (s : S) (K : Res E S O → Prop) : Prop :=
  let plain := fun s => Raises "TypeError" s!"'{cut 200 (W.tpName c s)}' object is not callable" s K
  (W.isModule c s = false → plain s) ∧ (W.isModule c s = true → match W.moduleName c s with
    | (.error _, s) => plain s
    | (.ok n, s) => match W.optAttr c n s with
      | (.ok (some a), s) => (W.callable a s = true → Raises "TypeError" s!"'{cut 200 (W.tpName c s)}' object is not callable. Did you mean: '{W.text n s}.{W.text n s}(...)'?" s K) ∧ (W.callable a s = false → plain s)
      | (_, s) => plain s)
/-- The call of tp_call with a tuple and a dict or NULL, one level deeper; the level is given back in any case. -/
def SlotAt (W : World O E S) (c t : O) (kw : Option O) (s : S) (K : Res E S O → Prop) : Prop :=
  Asks (W.enter " while calling a Python object" s) K fun _ s => match W.tp c t kw s with
    | (.error e, s) => K (.error (.out e), W.leave s)
    | (.ok r, s) => CheckedAt W (some c) "" r (W.leave s) K
/-- The arguments become a new tuple; a dict of keywords goes on as it is, and names with values behind the arguments become a new dict, or NULL when there are none. -/
def TpAt (W : World O E S) (c : O) (args : Option Ptr) (n : Nat) (kw : Option O) (s : S) (K : Res E S O → Prop) : Prop :=
  (W.callable c s = false → NotCallableAt W c s K) ∧ (W.callable c s = true → ∀ t s1, W.newTuple (read W args n s) s = (t, s1) → match kw with
    | none => SlotAt W c t none s1 K
    | some k => (W.isDict k s1 = true → SlotAt W c t (some k) s1 K) ∧ (W.isDict k s1 = false →
      (W.items k s1 = [] → SlotAt W c t none s1 K) ∧ (W.items k s1 ≠ [] → Asks (W.fromItems (W.items k s1) (read W (args.map (·.add n)) (W.items k s1).length s1) s1) K fun d s => SlotAt W c t (some d) s K)))
/-- By vectorcall, with the arguments as they are, when the type has the flag and the object the pointer; else by tp_call -/
def VecAt (W : World O E S) (c : O) (args : Option Ptr) (nargsf : Nat) (kw : Option O) (s : S) (K : Res E S O → Prop) : Prop :=
  (W.hasFlag c s = true ∧ W.hasPtr c s = true → Asks (W.vec c args nargsf kw s) K fun r s => CheckedAt W (some c) "" r s K) ∧ (¬(W.hasFlag c s = true ∧ W.hasPtr c s = true) → TpAt W c args (nargsf % 2 ^ 63) kw s K)
/-- A new array with room for one more before the arguments, the values of the dict behind them, and a new tuple of its keys, which must be strings -/
def UnpackAt [Inhabited O] (W : World O E S) (args : Option Ptr) (n : Nat) (d : O) (s : S) (K : Res E S β → Prop) (k : Ptr → O → S → Prop) : Prop :=
  (1152921504606846974 < n + (W.pairs d s).length → Raises "MemoryError" "" s K) ∧ (n + (W.pairs d s).length ≤ 1152921504606846974 →
    ∀ names s1, W.newTuple ((W.pairs d s).map (·.1)) s = (names, s1) → ∀ a s2, W.newArr (default :: read W args n s ++ (W.pairs d s).map (·.2)) s1 = (a, s2) →
      ((∀ p ∈ W.pairs d s, W.isStr p.1 s = true) → k ⟨a, 1⟩ names s2) ∧ (¬(∀ p ∈ W.pairs d s, W.isStr p.1 s = true) → Raises "TypeError" "keywords must be strings" s2 K))
/-- Keywords from a dict: by vectorcall as names and values, and as NULL when there are none; by tp_call as the dict itself, also an empty one -/
def DictAt [Inhabited O] (W : World O E S) (c : O) (args : Option Ptr) (nargsf : Nat) (kw : Option O) (s : S) (K : Res E S O → Prop) : Prop :=
  let bare := Asks (W.vec c args nargsf none s) K fun r s => CheckedAt W (some c) "" r s K
  (W.hasFlag c s = true ∧ W.hasPtr c s = true → match kw with
    | none => bare
    | some d => (W.pairs d s = [] → bare) ∧ (W.pairs d s ≠ [] → UnpackAt W args (nargsf % 2 ^ 63) d s K fun p names s => Asks (W.vec c (some p) (nargsf % 2 ^ 63 + 2 ^ 63) (some names) s) K fun r s => CheckedAt W (some c) "" r s K)) ∧
  (¬(W.hasFlag c s = true ∧ W.hasPtr c s = true) → TpAt W c args (nargsf % 2 ^ 63) kw s K)
/-- A result that went through the check -/
def valK (K : Res E S (Ret O E) → Prop) : Res E S O → Prop := fun r => K (r.1.map .val, r.2)
/-- A tuple and a dict by vectorcall: the items of the tuple in their place. Without keywords what the callee gives is not checked. -/
def PtrAt [Inhabited O] (W : World O E S) (c t : O) (kw : Option O) (s : S) (K : Res E S (Ret O E) → Prop) : Prop :=
  let bare := Asks (W.vec c (some (W.itemsPtr t s)) (W.items t s).length none s) K fun r s => K (.ok r, s)
  match kw with
  | none => bare
  | some d => (W.pairs d s = [] → bare) ∧ (W.pairs d s ≠ [] → UnpackAt W (some (W.itemsPtr t s)) (W.items t s).length d s K fun p names s1 =>
    Asks (W.vec c (some p) ((W.items t s).length + 2 ^ 63) (some names) s1) K fun r s => CheckedAt W (some c) "" r s (valK K))
def CallAt [Inhabited O] (W : World O E S) (c t : O) (kw : Option O) (s : S) (K : Res E S (Ret O E) → Prop) : Prop :=
  (W.hasFlag c s = true ∧ W.hasPtr c s = true → PtrAt W c t kw s K) ∧ (¬(W.hasFlag c s = true ∧ W.hasPtr c s = true) →
    (W.callable c s = false → NotCallableAt W c s (valK K)) ∧ (W.callable c s = true → SlotAt W c t kw s (valK K)))
/-- A new array of these objects, and the call with all of them -/
def ArrayAt (W : World O E S) (c : O) (l : List O) (s : S) (K : Res E S O → Prop) : Prop := ∀ a s1, W.newArr l s = (a, s1) → VecAt W c (some ⟨a, 0⟩) l.length none s1 K
/-- NULL where an object is needed: the exception that is set already stays, and without one it is a SystemError. -/
def NullAt (set : Option E) (s : S) (K : Res E S O → Prop) : Prop := (set = none → Raises "SystemError" "null argument to internal routine" s K) ∧ ∀ e, set = some e → K (.error (.out e), s)
/-- NULL or an empty format is a call without arguments; one object that is a tuple stands for its items. -/
def FormatAt (W : World O E S) (set : Option E) (c : Option O) (format : Option String) (va : List O) (s : S) (K : Res E S O → Prop) : Prop := match c with
  | none => NullAt set s K
  | some c => (format.getD "" = "" → VecAt W c none 0 none s K) ∧ (format.getD "" ≠ "" → Asks (W.build (format.getD "") va s) K fun l s =>
    (∀ x, l = [x] → W.isTuple x s = true → VecAt W c (some (W.itemsPtr x s)) (W.items x s).length none s K) ∧ (¬(∃ x, l = [x] ∧ W.isTuple x s = true) → ArrayAt W c l s K))
def AttrAt (W : World O E S) (c : O) (format : Option String) (va : List O) (s : S) (K : Res E S O → Prop) : Prop :=
  (W.callable c s = false → Raises "TypeError" s!"attribute of type '{cut 200 (W.tpName c s)}' is not callable" s K) ∧ (W.callable c s = true → FormatAt W none (some c) format va s K)
/-- NULL for the object or the name is a SystemError; else the attribute is asked for by `get` and called. -/
def MethodAt {N : Type} (W : World O E S) (get : O → N → Op E S O) (set : Option E) (o : Option O) (name : Option N) (format : Option String) (va : List O) (s : S) (K : Res E S O → Prop) : Prop :=
  (o = none ∨ name = none → NullAt set s K) ∧ ∀ x n, o = some x → name = some n → Asks (get x n s) K fun c s => AttrAt W c format va s K
/-- x stands before the arguments: in the place before them with the flag, which gets back what it had, and else in a new array. -/
def PrependAt (W : World O E S) (c x : O) (args : Option Ptr) (nargsf : Nat) (kw : Option O) (s : S) (K : Res E S O → Prop) : Prop :=
  let total := nargsf % 2 ^ 63 + (kw.elim 0 fun k => (W.items k s).length)
  (∀ p, args = some p → 2 ^ 63 ≤ nargsf → VecAt W c (some ⟨p.arr, p.off - 1⟩) (nargsf % 2 ^ 63 + 1) kw (W.store ⟨p.arr, p.off - 1⟩ x s) fun r => K (r.1, W.store ⟨p.arr, p.off - 1⟩ (W.load ⟨p.arr, p.off - 1⟩ s) r.2)) ∧
  (nargsf < 2 ^ 63 → (total = 0 → ArrayAt W c [x] s K) ∧ (total ≠ 0 → ∀ a s1, W.newArr (x :: read W args total s) s = (a, s1) → VecAt W c (some ⟨a, 0⟩) (nargsf % 2 ^ 63 + 1) kw s1 K))
end

/-- One field for each function. e is the exception that is set when the call begins; one is there only when an object is NULL, as when a C program hands on what a failed call gave it. -/
structure Law (F : Fns) : Prop where
  nullError : ∀ {O E S : Type} (e : Option E) (s : S) (y : Res E S O), NullAt e s (y = ·) ↔ Gives (F.nullError e) s y
  check : ∀ {O E S : Type} (W : World O E S) c wh r s y, CheckedAt W c wh r s (y = ·) ↔ Gives (F.check W c wh r) s y
  /-- The process ends with this text when success and exception do not fit; else the answer is 1. -/
  slotResult : ∀ type slot success raised, (success = raised → F.slotResult type slot success raised = some (if success = true then s!"Slot {slot} of type {type} succeeded with an exception set" else s!"Slot {slot} of type {type} failed without setting an exception")) ∧ (success ≠ raised → F.slotResult type slot success raised = none)
  notCallable : ∀ {O E S : Type} (W : World O E S) c s y, NotCallableAt W c s (y = ·) ↔ Gives (F.notCallable W c) s y
  asDict : ∀ {O E S : Type} (W : World O E S) values names s y, Asks (W.fromItems (W.items names s) values s) (y = ·) (fun d s => y = (.ok d, s)) ↔ Gives (F.asDict W values names) s y
  makeTp : ∀ {O E S : Type} (W : World O E S) c a n k s y, TpAt W c a n k s (y = ·) ↔ Gives (F.makeTp W c a n k) s y
  function : ∀ {O E S : Type} (W : World O E S) c s, F.function W c s = true ↔ W.hasFlag c s = true ∧ W.hasPtr c s = true
  callNoArgs : ∀ {O E S : Type} (W : World O E S) c s y, VecAt W c none 0 none s (y = ·) ↔ Gives (F.callNoArgs W c) s y
  unpackDict : ∀ {O E S : Type} [Inhabited O] (W : World O E S) a n d s y, UnpackAt W a n d s (y = ·) (fun p names s => y = (.ok (p, names), s)) ↔ Gives (F.unpackDict W a n d) s y
  vectorDictT : ∀ {O E S : Type} [Inhabited O] (W : World O E S) c a n k s y, DictAt W c a n k s (y = ·) ↔ Gives (F.vectorDictT W c a n k) s y
  vectorDict : ∀ {O E S : Type} [Inhabited O] (W : World O E S) c a n k s y, DictAt W c a n k s (y = ·) ↔ Gives (F.vectorDict W c a n k) s y
  vectorCallT : ∀ {O E S : Type} [Inhabited O] (W : World O E S) c t k s y, PtrAt W c t k s (y = ·) ↔ Gives (F.vectorCallT W c t k) s y
  /-- The flag of the type is not looked at. -/
  vectorCall : ∀ {O E S : Type} [Inhabited O] (W : World O E S) c t k s y, ((W.hasOffset c s = true ∧ W.hasPtr c s = true → PtrAt W c t k s (y = ·)) ∧
    (¬(W.hasOffset c s = true ∧ W.hasPtr c s = true) → Raises "TypeError" s!"'{cut 200 (W.tpName c s)}' object does not support vectorcall" s (y = ·))) ↔ Gives (F.vectorCall W c t k) s y
  vectorcall : ∀ {O E S : Type} (W : World O E S) c a n k s y, VecAt W c a n k s (y = ·) ↔ Gives (F.vectorcall W c a n k) s y
  callT : ∀ {O E S : Type} [Inhabited O] (W : World O E S) c t k s y, CallAt W c t k s (y = ·) ↔ Gives (F.callT W c t k) s y
  call : ∀ {O E S : Type} [Inhabited O] (W : World O E S) c t k s y, CallAt W c t k s (y = ·) ↔ Gives (F.call W c t k) s y
  cfunctionCall : ∀ {O E S : Type} [Inhabited O] (W : World O E S) c t k s y, CallAt W c t k s (y = ·) ↔ Gives (F.cfunctionCall W c t k) s y
  callOneArg : ∀ {O E S : Type} [Inhabited O] (W : World O E S) c x s y, (∀ a s1, W.newArr [default, x] s = (a, s1) → VecAt W c (some ⟨a, 1⟩) (1 + 2 ^ 63) none s1 (y = ·)) ↔ Gives (F.callOneArg W c x) s y
  /-- The locals are NULL for optimized code, and else the globals. -/
  functionVector : ∀ {O E S : Type} (W : World O E S) f a n k s y, ((W.optimized f s = true → Asks (W.evalVector f none a (n % 2 ^ 63) k s) (y = ·) fun r s => y = (.ok r, s)) ∧
    (W.optimized f s = false → Asks (W.evalVector f (some (W.globals f s)) a (n % 2 ^ 63) k s) (y = ·) fun r s => y = (.ok r, s))) ↔ Gives (F.functionVector W f a n k) s y
  callWithKw : ∀ {O E S : Type} [Inhabited O] (W : World O E S) c a k s y, ((∃ t, a = some t ∧ W.isTuple t s = false) → Raises "TypeError" "argument list must be a tuple" s (y = ·)) ∧ (¬(∃ t, a = some t ∧ W.isTuple t s = false) →
    ((∃ d, k = some d ∧ W.isDict d s = false) → Raises "TypeError" "keyword list must be a dictionary" s (y = ·)) ∧ (¬(∃ d, k = some d ∧ W.isDict d s = false) → (a = none → DictAt W c none 0 k s (valK (y = ·))) ∧ ∀ t, a = some t → CallAt W c t k s (y = ·))) ↔ Gives (F.callWithKw W c a k) s y
  callObject : ∀ {O E S : Type} [Inhabited O] (W : World O E S) c a s y, ((a = none → VecAt W c none 0 none s (valK (y = ·))) ∧ ∀ t, a = some t → (W.isTuple t s = false → Raises "TypeError" "argument list must be a tuple" s (y = ·)) ∧ (W.isTuple t s = true → CallAt W c t none s (y = ·))) ↔ Gives (F.callObject W c a) s y
  callPrepend : ∀ {O E S : Type} [Inhabited O] (W : World O E S) c x t k s y, (∀ a s1, W.newArr (x :: W.items t s) s = (a, s1) → DictAt W c (some ⟨a, 0⟩) ((W.items t s).length + 1) k s1 (y = ·)) ↔ Gives (F.callPrepend W c x t k) s y
  callVa : ∀ {O E S : Type} (W : World O E S) e c f l s y, (e = none ∨ c = none) → (FormatAt W e c f l s (y = ·) ↔ Gives (F.callVa W e c f l) s y)
  callFunction : ∀ {O E S : Type} (W : World O E S) e c f l s y, (e = none ∨ c = none) → (FormatAt W e c f l s (y = ·) ↔ Gives (F.callFunction W e c f l) s y)
  evalFunction : ∀ {O E S : Type} (W : World O E S) e c f l s y, (e = none ∨ c = none) → (FormatAt W e c f l s (y = ·) ↔ Gives (F.evalFunction W e c f l) s y)
  functionSizeT : ∀ {O E S : Type} (W : World O E S) e c f l s y, (e = none ∨ c = none) → (FormatAt W e c f l s (y = ·) ↔ Gives (F.functionSizeT W e c f l) s y)
  callmethod : ∀ {O E S : Type} (W : World O E S) c f l s y, AttrAt W c f l s (y = ·) ↔ Gives (F.callmethod W c f l) s y
  callMethod : ∀ {O E S : Type} (W : World O E S) e o n f l s y, (e = none ∨ o = none ∨ n = none) → (MethodAt W W.attrString e o n f l s (y = ·) ↔ Gives (F.callMethod W e o n f l) s y)
  evalMethod : ∀ {O E S : Type} (W : World O E S) e o n f l s y, (e = none ∨ o = none ∨ n = none) → (MethodAt W W.attrString e o n f l s (y = ·) ↔ Gives (F.evalMethod W e o n f l) s y)
  methodSizeT : ∀ {O E S : Type} (W : World O E S) e o n f l s y, (e = none ∨ o = none ∨ n = none) → (MethodAt W W.attrString e o n f l s (y = ·) ↔ Gives (F.methodSizeT W e o n f l) s y)
  callMethodO : ∀ {O E S : Type} (W : World O E S) e o n f l s y, (e = none ∨ o = none ∨ n = none) → (MethodAt W W.attr e o n f l s (y = ·) ↔ Gives (F.callMethodO W e o n f l) s y)
  callMethodId : ∀ {O E S : Type} (W : World O E S) e o n f l s y, (e = none ∨ o = none ∨ n = none) → (MethodAt W W.attrId e o n f l s (y = ·) ↔ Gives (F.callMethodId W e o n f l) s y)
  callMethodFormat : ∀ {O E S : Type} (W : World O E S) c f l s y, AttrAt W c f l s (y = ·) ↔ Gives (F.callMethodFormat W c f l) s y
  vacall : ∀ {O E S : Type} (W : World O E S) e b c l s y, (e = none ∨ c = none) → (((c = none → NullAt e s (y = ·)) ∧ ∀ x, c = some x → ArrayAt W x (b.toList ++ l) s (y = ·)) ↔ Gives (F.vacall W e b c l) s y)
  /-- With the flag args is not NULL. -/
  vectorPrepend : ∀ {O E S : Type} (W : World O E S) c x a n k s y, (2 ^ 63 ≤ n → a ≠ none) → (PrependAt W c x a n k s (y = ·) ↔ Gives (F.vectorPrepend W c x a n k) s y)
  /-- The object is args[0], so there is one argument at least. An attribute is called without it, a function of the class with it, and a class method with the class in its place. -/
  vectorMethod : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) n (a : Ptr) k names s y, 1 ≤ k % 2 ^ 63 → (Asks (W.method (W.load a s) n s) (y = ·) (fun r s1 => (r.1 = none → VecAt W r.2 (some ⟨a.arr, a.off + 1⟩) (k - 1) names s1 (y = ·)) ∧
    (r.1 = some (W.load a s) → VecAt W r.2 (some a) (k % 2 ^ 63) names s1 (y = ·)) ∧ ∀ o, r.1 = some o → o ≠ W.load a s → PrependAt W r.2 o (some ⟨a.arr, a.off + 1⟩) (k - 1) names s1 (y = ·)) ↔ Gives (F.vectorMethod W n a k names) s y)
  methodObjArgs : ∀ {O E S : Type} (W : World O E S) e o n l s y, (e = none ∨ o = none ∨ n = none) → (((o = none ∨ n = none → NullAt e s (y = ·)) ∧ ∀ x m, o = some x → n = some m → Asks (W.method x m s) (y = ·) fun r s => ArrayAt W r.2 (r.1.toList ++ l) s (y = ·)) ↔ Gives (F.methodObjArgs W e o n l) s y)
  functionObjArgs : ∀ {O E S : Type} (W : World O E S) e c l s y, (e = none ∨ c = none) → (((c = none → NullAt e s (y = ·)) ∧ ∀ x, c = some x → ArrayAt W x l s (y = ·)) ↔ Gives (F.functionObjArgs W e c l) s y)
end PyLean.CoreLibs.Cll
