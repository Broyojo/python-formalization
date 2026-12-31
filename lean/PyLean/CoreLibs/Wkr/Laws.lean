import PyLean.CoreLibs.Wkr.Model

/-! What each function of Objects/weakrefobject.c gives, step by step, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Wkr

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step ptrText)

/-- The functions of the file. Two that behave the same have a field each. -/
structure Fns where
  count : ∀ {O E S : Type}, World O E S → O → L E S Nat
  init : ∀ {O : Type}, O → Option O → Ref O
  clearHeld : ∀ {O E S : Type} [DecidableEq O], World O E S → O → Bool → L E S (Option O)
  clear : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S Unit
  clearRef : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S Unit
  dealloc : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S Unit
  gcClear : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S Unit
  vectorcall : ∀ {O E S : Type}, World O E S → O → List O → List (String × O) → L E S O
  hashHeld : ∀ {O E S : Type}, World O E S → O → L E S Int
  hash : ∀ {O E S : Type}, World O E S → O → L E S Int
  repr : ∀ {O E S : Type}, World O E S → O → L E S String
  compare : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → Cmp → L E S O
  basics : ∀ {O E S : Type}, World O E S → List O → S → Option O × Option O
  insertAfter : ∀ {O : Type} [DecidableEq O], O → O → List O → List O
  insertHead : ∀ {O : Type}, O → List O → List O
  reuse : ∀ {O E S : Type}, World O E S → List O → Ty → Option O → S → Option O
  isBasicRef : ∀ {O E S : Type}, World O E S → O → S → Bool
  isBasicProxy : ∀ {O E S : Type}, World O E S → O → S → Bool
  isBasic : ∀ {O E S : Type}, World O E S → O → S → Bool
  insert : ∀ {O E S : Type} [DecidableEq O], World O E S → O → List O → S → List O
  alloc : ∀ {O E S : Type}, World O E S → Ty → O → Option O → L E S O
  create : ∀ {O E S : Type} [DecidableEq O], World O E S → Ty → O → Option O → L E S O
  parse : ∀ {O E S : Type}, String → List O → L E S (O × Option O)
  new : ∀ {O E S : Type} [DecidableEq O], World O E S → Ty → List O → List (String × O) → L E S O
  refInit : ∀ {O E S : Type}, World O E S → O → List O → List (String × O) → L E S Unit
  check : ∀ {O E S : Type}, Option O → L E S O
  unwrap : ∀ {O E S : Type}, World O E S → O → L E S O
  unary : ∀ {O E S : Type}, World O E S → Un → O → L E S O
  binary : ∀ {O E S : Type}, World O E S → Bin → O → O → L E S O
  ternary : ∀ {O E S : Type}, World O E S → Ter → O → O → Option O → L E S O
  method : ∀ {O E S : Type}, World O E S → Met → O → L E S O
  proxyRepr : ∀ {O E S : Type}, World O E S → O → L E S String
  setattr : ∀ {O E S : Type}, World O E S → O → O → Option O → L E S Unit
  proxyCompare : ∀ {O E S : Type}, World O E S → O → O → Cmp → L E S O
  bool : ∀ {O E S : Type}, World O E S → O → L E S Bool
  proxyDealloc : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S Unit
  contains : ∀ {O E S : Type}, World O E S → O → O → L E S Bool
  length : ∀ {O E S : Type}, World O E S → O → L E S Int
  setitem : ∀ {O E S : Type}, World O E S → O → O → Option O → L E S Unit
  iter : ∀ {O E S : Type}, World O E S → O → L E S O
  iternext : ∀ {O E S : Type}, World O E S → O → L E S (Option O)
  newRef : ∀ {O E S : Type} [DecidableEq O], World O E S → O → Option O → L E S O
  newProxy : ∀ {O E S : Type} [DecidableEq O], World O E S → O → Option O → L E S O
  isDead : ∀ {O E S : Type}, World O E S → Option O → L E S Bool
  getRef : ∀ {O E S : Type}, World O E S → Option O → L E S (Option O)
  getObject : ∀ {O E S : Type}, World O E S → Option O → L E S O
  callback : ∀ {O E S : Type}, World O E S → O → O → L E S Unit
  clearWeakRefs : ∀ {O E S : Type} [DecidableEq O], World O E S → Option O → L E S Unit
  clearNoCallbacks : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S Unit
  clearStatic : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S Unit
  clearAll : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S Unit
  isDead0 : ∀ {O E S : Type}, World O E S → O → L E S Bool
def fns : Fns where
  count := count_
  init := init_
  clearHeld := clearHeld_
  clear := clear_
  clearRef := clearRef_
  dealloc := dealloc_
  gcClear := clear_
  vectorcall := vectorcall_
  hashHeld := hash_
  hash := hash_
  repr := repr_
  compare := compare_
  basics := basics_
  insertAfter := insertAfter_
  insertHead := insertHead_
  reuse := reuse_
  isBasicRef := isBasicRef_
  isBasicProxy := isBasicProxy_
  isBasic := isBasic_
  insert := insert_
  alloc := alloc_
  create := create_
  parse := parse_
  new := new_
  refInit := refInit_
  check := check_
  unwrap := unwrap_
  unary := fun W n => unary_ W (unName n)
  binary := fun W n => binary_ W (binName n)
  ternary := fun W n => ternary_ W (terName n)
  method := fun W n => method_ W (metName n)
  proxyRepr := proxyRepr_
  setattr := setattr_
  proxyCompare := proxyCompare_
  bool := bool_
  proxyDealloc := dealloc_
  contains := contains_
  length := length_
  setitem := setitem_
  iter := iter_
  iternext := iternext_
  newRef := newRef_
  newProxy := newProxy_
  isDead := isDead_
  getRef := getRef_
  getObject := getObject_
  callback := callback_
  clearWeakRefs := clearWeakRefs_
  clearNoCallbacks := clearNoCallbacks_
  clearStatic := clearAll_
  clearAll := clearAll_
  isDead0 := isDead0_

section
variable {O E S α β : Type}
/-- The references of these objects are given back, one after the other. -/
def giveBack (W : World O E S) : List O → S → S | [], s => s | o :: l, s => giveBack W l (W.drop o s)
/-- The answer or the exception of a step of the outside, as that of the function, when these references are given back behind it -/
def EndsWith (W : World O E S) (r : Except E α × S) (held : List O) (y : Res E S α) : Prop := (∀ a s, r = (.ok a, s) → y = (.ok a, giveBack W held s)) ∧ ∀ e s, r = (.error e, s) → y = (.error (.out e), giveBack W held s)
/-- The weak reference r leads to the object o, which is not on its way out. -/
def Leads (W : World O E S) (r o : O) (s : S) : Prop := (W.ref r s).obj = some o ∧ W.zero o s = false
def Dead (W : World O E S) (r : O) (s : S) : Prop := ∀ o, ¬Leads W r o s
def refError : Exc E := .new "ReferenceError" "weakly-referenced object no longer exists"
def Proxy (W : World O E S) (x : O) (s : S) : Prop := W.isWr x s = true ∧ (W.ty x s = .proxy ∨ W.ty x s = .callable)
/-- An object in a slot of a proxy: what a live proxy leads to, or the object itself; a dead proxy is ReferenceError, and what is held is given back. -/
def Unwrap (W : World O E S) (held : List O) (x : O) (s : S) (y : Res E S β) (K : O → Prop) : Prop :=
  (¬Proxy W x s → K x) ∧ (Proxy W x s → (∀ o, Leads W x o s → K o) ∧ (Dead W x s → y = (.error refError, giveBack W held s)))
/-- The object that a proxy leads to, or ReferenceError -/
def Refers (W : World O E S) (x : O) (s : S) (y : Res E S β) (K : O → Prop) : Prop := (∀ o, Leads W x o s → K o) ∧ (Dead W x s → y = (.error refError, s))
/-- A basic reference has no callback, and its type is ref itself; a basic proxy has none either. -/
def BRef (W : World O E S) (r : O) (s : S) : Prop := (W.ref r s).cb = none ∧ W.ty r s = .ref
def BProxy (W : World O E S) (r : O) (s : S) : Prop := (W.ref r s).cb = none ∧ (W.ty r s = .proxy ∨ W.ty r s = .callable)
/-- The basic reference of a list is its first one, and the basic proxy the first one or the one behind the basic reference. -/
def FirstRef (W : World O E S) (l : List O) (s : S) (r : O) : Prop := BRef W r s ∧ ∃ t, l = r :: t
def FirstProxy (W : World O E S) (l : List O) (s : S) (p : O) : Prop := BProxy W p s ∧ ((∃ t, l = p :: t) ∨ ∃ r t, l = r :: p :: t ∧ BRef W r s)
/-- The reference that is used again: for a call without a callback and the types ref, proxy and callable proxy only -/
def Again (W : World O E S) (l : List O) (t : Ty) (cb : Option O) (s : S) (r : O) : Prop := cb = none ∧ W.zero r s = false ∧ ((t = .ref ∧ FirstRef W l s r) ∨ ((t = .proxy ∨ t = .callable) ∧ FirstProxy W l s r))
/-- The place of a new one: a basic reference at the head, a basic proxy behind the basic reference, each other one behind the two. -/
def Put (W : World O E S) (new : O) (l : List O) (s : S) (l' : List O) : Prop :=
  (BRef W new s → l' = new :: l) ∧
  (BProxy W new s → (∀ r t, l = r :: t → BRef W r s → l' = r :: new :: t) ∧ ((∀ r, ¬FirstRef W l s r) → l' = new :: l)) ∧
  (¬BRef W new s → ¬BProxy W new s → (∀ r p t, l = r :: p :: t → BRef W r s → BProxy W p s → l' = r :: p :: new :: t) ∧
    (∀ x t, l = x :: t → (BProxy W x s ∨ (BRef W x s ∧ ∀ p, ¬FirstProxy W l s p)) → l' = x :: new :: t) ∧ ((∀ r, ¬FirstRef W l s r) → (∀ p, ¬FirstProxy W l s p) → l' = new :: l))
variable [DecidableEq O]
/-- r is taken out of the list of its object and leads to nothing from now on; one that is dead stays as it is. -/
def OutAt (W : World O E S) (r : O) (s : S) (K : S → Prop) : Prop := Opt (W.ref r s).obj (K s) fun o => ∀ s1, s1 = W.putList o ((W.list o s).filter fun x => x ≠ r) s → K (W.putRef r { W.ref r s1 with obj := none } s1)
/-- The same, and the callback is taken from it. -/
def TakeAt (W : World O E S) (r : O) (s : S) (K : Option O → S → Prop) : Prop := OutAt W r s fun s => K (W.ref r s).cb (W.putRef r { W.ref r s with cb := none } s)
def ClearAt (W : World O E S) (r : O) (s : S) (K : S → Prop) : Prop := TakeAt W r s fun cb s => Opt cb (K s) fun c => K (W.drop c s)
def HashAt (W : World O E S) (r : O) (s : S) (y : Res E S Int) : Prop := ((W.ref r s).hash ≠ -1 → y = (.ok (W.ref r s).hash, s)) ∧ ((W.ref r s).hash = -1 → (Dead W r s → y = (.error (.new "TypeError" "weak object has gone away"), s)) ∧
  ∀ o, Leads W r o s → Try (W.hash o s) (fun e s => y = (.error (.out e), W.drop o (W.putRef r { W.ref r s with hash := -1 } s))) fun h s => y = (.ok h, W.drop o (W.putRef r { W.ref r s with hash := h } s)))
/-- None for the callback is no callback. -/
def CreateAt (W : World O E S) (t : Ty) (o : O) (cb : Option O) (s : S) (y : Res E S O) : Prop :=
  (W.supports o s = false → y = (.error (.new "TypeError" s!"cannot create weak reference to '{W.tpName o s}' object"), s)) ∧
  (W.supports o s = true → ∀ cb', (cb = some W.none → cb' = none) → (cb ≠ some W.none → cb' = cb) → (∀ r, Again W (W.list o s) t cb' s r → y = (.ok r, s)) ∧
    ((∀ r, ¬Again W (W.list o s) t cb' s r) → ∀ r s1 l, W.newRef t ⟨some o, cb', -1⟩ s = (r, s1) → Put W r (W.list o s1) s1 l → y = (.ok r, W.putList o l s1)))
def ParseAt (name : String) (a : List O) (s : S) (y : Res E S β) (K : O → Option O → Prop) : Prop := (a = [] → y = (.error (.new "TypeError" s!"{name} expected at least 1 argument, got 0"), s)) ∧ (∀ o, a = [o] → K o none) ∧ (∀ o c, a = [o, c] → K o (some c)) ∧
  (2 < a.length → y = (.error (.new "TypeError" s!"{name} expected at most 2 arguments, got {a.length}"), s))
/-- One turn: the first of the list goes, its callback stays in it. -/
def AllTurn (W : World O E S) (o : O) (_ : Unit) (s : S) (x : Res E S (Unit ⊕ Unit)) : Prop := (W.list o s = [] → x = (.ok (.inr ()), s)) ∧ ∀ r l, W.list o s = r :: l → OutAt W r s fun s => x = (.ok (.inl ()), s)
def AllAt (W : World O E S) (o : O) (s : S) (y : Res E S Unit) : Prop := Runs (AllTurn W o) () s y
/-- One turn: when the first of the list is basic, it goes; there is another turn when the first one is basic then. -/
def BasicTurn (W : World O E S) (o : O) (_ : Unit) (s : S) (x : Res E S (Unit ⊕ Unit)) : Prop :=
  let next := fun s => ((∀ r l, W.list o s = r :: l → ¬(BRef W r s ∨ BProxy W r s)) → x = (.ok (.inr ()), s)) ∧ ∀ r l, W.list o s = r :: l → BRef W r s ∨ BProxy W r s → x = (.ok (.inl ()), s)
  ((∀ r l, W.list o s = r :: l → ¬(BRef W r s ∨ BProxy W r s)) → next s) ∧ ∀ r l, W.list o s = r :: l → BRef W r s ∨ BProxy W r s → TakeAt W r s fun _ s => next s
/-- One turn: the first of the list goes, and it is kept with its callback, unless it is on its way out itself: then its callback is given back. The last turn is the one behind which the list is empty. -/
def CollectTurn (W : World O E S) (o : O) (items : List (O × Option O)) (s : S) (x : Res E S (List (O × Option O) ⊕ List (O × Option O))) : Prop :=
  let next := fun items s s' => (W.list o s = [] → x = (.ok (.inr items), s')) ∧ (W.list o s ≠ [] → x = (.ok (.inl items), s'))
  (W.list o s = [] → x = (.ok (.inr items), s)) ∧ ∀ r l, W.list o s = r :: l → TakeAt W r s fun cb s => (W.zero r s = false → next (items ++ [(r, cb)]) s s) ∧ (W.zero r s = true → Opt cb (next items s s) fun c => next items s (W.drop c s))
omit [DecidableEq O] in
/-- One callback is called with its reference. Its answer is given back, and its exception is told as unraisable. -/
def CallAt (W : World O E S) (r cb : O) (s : S) (K : S → Prop) : Prop := Try (W.call cb r s) (fun e s => K (W.unraisable e "Exception ignored while calling weakref callback %R" (some cb) s)) fun x s => K (W.drop x s)
omit [DecidableEq O] in
/-- The callbacks in turn, each once; one that raises does not stop the others. -/
def CallsAt (W : World O E S) : List (O × Option O) → S → (S → Prop) → Prop
  | [], s, K => K s
  | p :: l, s, K => Opt p.2 (CallsAt W l s K) fun cb => CallAt W p.1 cb s fun s => CallsAt W l s K
end

/-- One field for each function -/
structure Law (F : Fns) : Prop where
  count : ∀ {O E S : Type} (W : World O E S) o s y, ((W.supports o s = true → y = (.ok (W.list o s).length, s)) ∧ (W.supports o s = false → y = (.ok 0, s))) ↔ Gives (F.count W o) s y
  init : ∀ {O : Type} (o : O) cb, (F.init o cb).obj = some o ∧ (F.init o cb).cb = cb ∧ (F.init o cb).hash = -1
  clearHeld : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) r s y, (TakeAt W r s (fun cb s => y = (.ok cb, s)) ↔ Gives (F.clearHeld W r true) s y) ∧ (OutAt W r s (fun s => y = (.ok none, s)) ↔ Gives (F.clearHeld W r false) s y)
  clear : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) r s y, ClearAt W r s (fun s => y = (.ok (), s)) ↔ Gives (F.clear W r) s y
  /-- The callback stays. -/
  clearRef : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) r s y, OutAt W r s (fun s => y = (.ok (), s)) ↔ Gives (F.clearRef W r) s y
  dealloc : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) r s y, ClearAt W r s (fun s => y = (.ok (), W.free r s)) ↔ Gives (F.dealloc W r) s y
  gcClear : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) r s y, ClearAt W r s (fun s => y = (.ok (), s)) ↔ Gives (F.gcClear W r) s y
  vectorcall : ∀ {O E S : Type} (W : World O E S) r a k s y, ((k ≠ [] → y = (.error (.new "TypeError" "weakref() takes no keyword arguments"), s)) ∧ (k = [] → a ≠ [] → y = (.error (.new "TypeError" s!"weakref expected 0 arguments, got {a.length}"), s)) ∧
    (k = [] → a = [] → (∀ o, Leads W r o s → y = (.ok o, s)) ∧ (Dead W r s → y = (.ok W.none, s)))) ↔ Gives (F.vectorcall W r a k) s y
  /-- A hash that is known stays, also when the object is gone. -/
  hashHeld : ∀ {O E S : Type} (W : World O E S) r s y, HashAt W r s y ↔ Gives (F.hashHeld W r) s y
  hash : ∀ {O E S : Type} (W : World O E S) r s y, HashAt W r s y ↔ Gives (F.hash W r) s y
  repr : ∀ {O E S : Type} (W : World O E S) r s y, ((Dead W r s → y = (.ok s!"<weakref at {ptrText (W.addr r)}; dead>", s)) ∧ ∀ o, Leads W r o s → Try (W.name o s) (fun e s => y = (.error (.out e), W.drop o s)) fun n s =>
    Opt n (y = (.ok s!"<weakref at {ptrText (W.addr r)}; to '{W.fullName o s}' at {ptrText (W.addr o)}>", W.drop o s)) fun n =>
      (W.isStr n s = true → y = (.ok s!"<weakref at {ptrText (W.addr r)}; to '{W.fullName o s}' at {ptrText (W.addr o)} ({W.text n s})>", W.drop n (W.drop o s))) ∧
      (W.isStr n s = false → y = (.ok s!"<weakref at {ptrText (W.addr r)}; to '{W.fullName o s}' at {ptrText (W.addr o)}>", W.drop n (W.drop o s)))) ↔ Gives (F.repr W r) s y
  /-- With a dead one only identity counts, and the live one of the two is given back. -/
  compare : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) v w c s y, ((¬((c = .eq ∨ c = .ne) ∧ W.isWr v s = true ∧ W.isWr w s = true) → y = (.ok W.notImpl, s)) ∧ ((c = .eq ∨ c = .ne) ∧ W.isWr v s = true ∧ W.isWr w s = true →
    (∀ a b, Leads W v a s → Leads W w b s → EndsWith W (W.compare a b c s) [a, b] y) ∧
    (Dead W v s ∨ Dead W w s → ∀ s1, (∀ a, Leads W v a s → s1 = W.drop a s) → (∀ b, Leads W w b s → s1 = W.drop b s) → (Dead W v s → Dead W w s → s1 = s) → (c = .eq → y = (.ok (W.ofBool (decide (v = w))), s1)) ∧ (c = .ne → y = (.ok (W.ofBool (!decide (v = w))), s1))))) ↔ Gives (F.compare W v w c) s y
  basics : ∀ {O E S : Type} (W : World O E S) l s, (∀ r, (F.basics W l s).1 = some r ↔ FirstRef W l s r) ∧ ∀ p, (F.basics W l s).2 = some p ↔ FirstProxy W l s p
  insertAfter : ∀ {O : Type} [DecidableEq O] (new prev : O) a b, prev ∉ a → F.insertAfter new prev (a ++ prev :: b) = a ++ prev :: new :: b
  insertHead : ∀ {O : Type} (new : O) l, F.insertHead new l = new :: l
  reuse : ∀ {O E S : Type} (W : World O E S) l t cb s r, F.reuse W l t cb s = some r ↔ Again W l t cb s r
  isBasicRef : ∀ {O E S : Type} (W : World O E S) r s, F.isBasicRef W r s = true ↔ BRef W r s
  isBasicProxy : ∀ {O E S : Type} (W : World O E S) r s, F.isBasicProxy W r s = true ↔ BProxy W r s
  isBasic : ∀ {O E S : Type} (W : World O E S) r s, F.isBasic W r s = true ↔ BRef W r s ∨ BProxy W r s
  insert : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) new l s l', Put W new l s l' ↔ l' = F.insert W new l s
  alloc : ∀ {O E S : Type} (W : World O E S) t o cb s y, y = (.ok (W.newRef t ⟨some o, cb, -1⟩ s).1, (W.newRef t ⟨some o, cb, -1⟩ s).2) ↔ Gives (F.alloc W t o cb) s y
  create : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) t o cb s y, CreateAt W t o cb s y ↔ Gives (F.create W t o cb) s y
  parse : ∀ {O E S : Type} (name : String) (a : List O) (s : S) (y : Res E S (O × Option O)), ParseAt name a s y (fun o cb => y = (.ok (o, cb), s)) ↔ Gives (F.parse name a) s y
  /-- The keywords are not looked at here: `__init__` refuses them. -/
  new : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) t a k s y, ParseAt "__new__" a s y (fun o cb => CreateAt W t o cb s y) ↔ Gives (F.new W t a k) s y
  refInit : ∀ {O E S : Type} (W : World O E S) r a k s y, ((k ≠ [] → y = (.error (.new "TypeError" "ref() takes no keyword arguments"), s)) ∧ (k = [] → ParseAt "__init__" a s y fun _ _ => y = (.ok (), s))) ↔ Gives (F.refInit W r a k) s y
  check : ∀ {O E S : Type} (o : Option O) (s : S) (y : Res E S O), Opt o (y = (.error (.new "ReferenceError" "weakly-referenced object no longer exists"), s)) (fun o => y = (.ok o, s)) ↔ Gives (F.check o) s y
  unwrap : ∀ {O E S : Type} (W : World O E S) x s y, Unwrap W [] x s y (fun o => y = (.ok o, s)) ↔ Gives (F.unwrap W x) s y
  /-- Each slot has its own function of the C API. -/
  unary : ∀ p ∈ [(Un.str, "PyObject_Str"), (.neg, "PyNumber_Negative"), (.pos, "PyNumber_Positive"), (.abs, "PyNumber_Absolute"), (.invert, "PyNumber_Invert"), (.int, "PyNumber_Long"), (.float, "PyNumber_Float"), (.index, "PyNumber_Index")],
    ∀ {O E S : Type} (W : World O E S) x s y, Unwrap W [] x s y (fun x => EndsWith W (W.api p.2 [x] s) [x] y) ↔ Gives (F.unary W p.1 x) s y
  /-- The first object is looked at first, whichever of the two the proxy is. -/
  binary : ∀ p ∈ [(Bin.getattr, "PyObject_GetAttr"), (.getitem, "PyObject_GetItem"), (.add, "PyNumber_Add"), (.sub, "PyNumber_Subtract"), (.mul, "PyNumber_Multiply"), (.floorDiv, "PyNumber_FloorDivide"), (.trueDiv, "PyNumber_TrueDivide"), (.mod, "PyNumber_Remainder"),
      (.divmod, "PyNumber_Divmod"), (.lshift, "PyNumber_Lshift"), (.rshift, "PyNumber_Rshift"), (.and, "PyNumber_And"), (.xor, "PyNumber_Xor"), (.or, "PyNumber_Or"), (.matmul, "PyNumber_MatrixMultiply"),
      (.iadd, "PyNumber_InPlaceAdd"), (.isub, "PyNumber_InPlaceSubtract"), (.imul, "PyNumber_InPlaceMultiply"), (.ifloorDiv, "PyNumber_InPlaceFloorDivide"), (.itrueDiv, "PyNumber_InPlaceTrueDivide"), (.imod, "PyNumber_InPlaceRemainder"),
      (.ilshift, "PyNumber_InPlaceLshift"), (.irshift, "PyNumber_InPlaceRshift"), (.iand, "PyNumber_InPlaceAnd"), (.ixor, "PyNumber_InPlaceXor"), (.ior, "PyNumber_InPlaceOr"), (.imatmul, "PyNumber_InPlaceMatrixMultiply")],
    ∀ {O E S : Type} (W : World O E S) x v s y, Unwrap W [] x s y (fun x => Unwrap W [x] v s y fun v => EndsWith W (W.api p.2 [x, v] s) [x, v] y) ↔ Gives (F.binary W p.1 x v) s y
  ternary : ∀ p ∈ [(Ter.call, "PyObject_Call"), (.pow, "PyNumber_Power"), (.ipow, "PyNumber_InPlacePower")],
    ∀ {O E S : Type} (W : World O E S) x v w s y, Unwrap W [] x s y (fun x => Unwrap W [x] v s y fun v => Opt w (EndsWith W (W.api p.2 [x, v] s) [x, v] y) fun w => Unwrap W [x, v] w s y fun w => EndsWith W (W.api p.2 [x, v, w] s) [x, v, w] y) ↔ Gives (F.ternary W p.1 x v w) s y
  method : ∀ p ∈ [(Met.bytes, "__bytes__"), (.reversed, "__reversed__")], ∀ {O E S : Type} (W : World O E S) x s y, Unwrap W [] x s y (fun x => EndsWith W (W.method x p.2 s) [x] y) ↔ Gives (F.method W p.1 x) s y
  proxyRepr : ∀ {O E S : Type} (W : World O E S) x s y, ((∀ o, Leads W x o s → y = (.ok s!"<weakproxy at {ptrText (W.addr x)}; to '{W.fullName o s}' at {ptrText (W.addr o)}>", W.drop o s)) ∧ (Dead W x s → y = (.ok s!"<weakproxy at {ptrText (W.addr x)}; dead>", s))) ↔ Gives (F.proxyRepr W x) s y
  /-- The name and the value go on as they are, a proxy too; without a value the attribute is deleted. -/
  setattr : ∀ {O E S : Type} (W : World O E S) x n v s y, Refers W x s y (fun o => EndsWith W (W.setAttr o n v s) [o] y) ↔ Gives (F.setattr W x n v) s y
  proxyCompare : ∀ {O E S : Type} (W : World O E S) x v c s y, Unwrap W [] x s y (fun x => Unwrap W [x] v s y fun v => EndsWith W (W.compare x v c s) [x, v] y) ↔ Gives (F.proxyCompare W x v c) s y
  bool : ∀ {O E S : Type} (W : World O E S) x s y, Refers W x s y (fun o => EndsWith W (W.truth o s) [o] y) ↔ Gives (F.bool W x) s y
  proxyDealloc : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) r s y, ClearAt W r s (fun s => y = (.ok (), W.free r s)) ↔ Gives (F.proxyDealloc W r) s y
  /-- The value goes on as it is, a proxy too. -/
  contains : ∀ {O E S : Type} (W : World O E S) x v s y, Refers W x s y (fun o => EndsWith W (W.contains o v s) [o] y) ↔ Gives (F.contains W x v) s y
  length : ∀ {O E S : Type} (W : World O E S) x s y, Refers W x s y (fun o => EndsWith W (W.length o s) [o] y) ↔ Gives (F.length W x) s y
  setitem : ∀ {O E S : Type} (W : World O E S) x k v s y, Refers W x s y (fun o => Opt v (EndsWith W (W.delItem o k s) [o] y) fun v => EndsWith W (W.setItem o k v s) [o] y) ↔ Gives (F.setitem W x k v) s y
  iter : ∀ {O E S : Type} (W : World O E S) x s y, Refers W x s y (fun o => EndsWith W (W.iter o s) [o] y) ↔ Gives (F.iter W x) s y
  iternext : ∀ {O E S : Type} (W : World O E S) x s y, Refers W x s y (fun o => (W.isIter o s = true → EndsWith W (W.next o s) [o] y) ∧ (W.isIter o s = false → y = (.error (.new "TypeError" s!"Weakref proxy referenced a non-iterator '{cut200 (W.tpName o s)}' object"), W.drop o s))) ↔ Gives (F.iternext W x) s y
  newRef : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o cb s y, CreateAt W .ref o cb s y ↔ Gives (F.newRef W o cb) s y
  newProxy : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o cb s y, ((W.callable o s = true → CreateAt W .callable o cb s y) ∧ (W.callable o s = false → CreateAt W .proxy o cb s y)) ↔ Gives (F.newProxy W o cb) s y
  isDead : ∀ {O E S : Type} (W : World O E S) r s y, Opt r (y = (.error (.new "SystemError" s!"{W.file}:{968}: bad argument to internal function"), s)) (fun r => (W.isWr r s = false → y = (.error (.new "TypeError" s!"expected a weakref, got {W.fullName r s}"), s)) ∧
    (W.isWr r s = true → (∀ o, Leads W r o s → y = (.ok false, s)) ∧ (Dead W r s → y = (.ok true, s)))) ↔ Gives (F.isDead W r) s y
  getRef : ∀ {O E S : Type} (W : World O E S) r s y, Opt r (y = (.error (.new "SystemError" s!"{W.file}:{983}: bad argument to internal function"), s)) (fun r => (W.isWr r s = false → y = (.error (.new "TypeError" "expected a weakref"), s)) ∧
    (W.isWr r s = true → (∀ o, Leads W r o s → y = (.ok (some o), s)) ∧ (Dead W r s → y = (.ok none, s)))) ↔ Gives (F.getRef W r) s y
  getObject : ∀ {O E S : Type} (W : World O E S) r s y, ((∀ q, r = some q → W.isWr q s = false) → y = (.error (.new "SystemError" s!"{W.file}:{1001}: bad argument to internal function"), s)) ∧
    (∀ q, r = some q → W.isWr q s = true → (∀ o, Leads W q o s → y = (.ok o, W.drop o s)) ∧ (Dead W q s → y = (.ok W.none, s))) ↔ Gives (F.getObject W r) s y
  callback : ∀ {O E S : Type} (W : World O E S) r cb s y, CallAt W r cb s (fun s => y = (.ok (), s)) ↔ Gives (F.callback W r cb) s y
  /-- The basic ones go first, then all others; only then the callbacks are called, in the order of the list. The exception that is pending is put aside for this time. -/
  clearWeakRefs : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o s y, ((∀ q, o = some q → W.supports q s = false ∨ W.zero q s = false) → y = (.error (.new "SystemError" s!"{W.file}:{1044}: bad argument to internal function"), s)) ∧
    (∀ q, o = some q → W.supports q s = true → W.zero q s = true → (W.list q s = [] → y = (.ok (), s)) ∧ (W.list q s ≠ [] → Behind (Runs (BasicTurn W q) () s) y fun _ s =>
      ∀ n, (W.supports q s = true → n = (W.list q s).length) → (W.supports q s = false → n = 0) → (n = 0 → y = (.ok (), s)) ∧ (n ≠ 0 → ∀ exc s1, W.takeExc s = (exc, s1) → Try (W.newTuple (n * 2) s1)
        (fun e s => Behind (AllAt W q s) y fun _ s => y = (.ok (), W.putExc exc (W.unraisable e "Exception ignored while clearing object weakrefs" none s)))
        fun _ s => Behind (Runs (CollectTurn W q) [] s) y fun items s => CallsAt W items s fun s => y = (.ok (), W.putExc exc (giveBack W (items.flatMap fun p => p.1 :: p.2.toList).reverse s))))) ↔ Gives (F.clearWeakRefs W o) s y
  clearNoCallbacks : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o s y, ((W.supports o s = true → AllAt W o s y) ∧ (W.supports o s = false → y = (.ok (), s))) ↔ Gives (F.clearNoCallbacks W o) s y
  clearStatic : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o s y, AllAt W o s y ↔ Gives (F.clearStatic W o) s y
  clearAll : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o s y, AllAt W o s y ↔ Gives (F.clearAll W o) s y
  isDead0 : ∀ {O E S : Type} (W : World O E S) r s y, ((∀ o, Leads W r o s → y = (.ok false, s)) ∧ (Dead W r s → y = (.ok true, s))) ↔ Gives (F.isDead0 W r) s y
end PyLean.CoreLibs.Wkr
