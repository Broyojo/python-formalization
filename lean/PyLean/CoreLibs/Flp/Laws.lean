import PyLean.CoreLibs.Flp.Model

/-! What the functions of the proxy of f_locals give (Objects/frameobject.c, CPython 3.15.2). A statement about a call has two or three goals: E for an exception, K for an answer. -/

namespace PyLean.CoreLibs.Flp

variable {O S : Type} [DecidableEq O]

/-- A call of the outside -/
def Call {α : Type} (r : Except (Exc O) α × St O S) (E : Exc O → St O S → Prop) (K : α → St O S → Prop) : Prop :=
  (∀ e s, r = (.error e, s) → E e s) ∧ ∀ a s, r = (.ok a, s) → K a s

section
variable (W : World O S) (f : O)

/-- The place i of the fast locals has the name n. -/
def Named (n : O) (i : Nat) : Prop := (W.names f)[i]? = some n
/-- The place is for a variable that lives in a cell: a free variable or a cell variable. -/
def Shared (i : Nat) : Prop := (W.kinds f).getD i 0 = 128 ∨ ((W.kinds f).getD i 0).testBit 6 = true
instance (i : Nat) : Decidable (Shared W f i) := inferInstanceAs (Decidable (_ ∨ _))
def Hidden (i : Nat) : Prop := ((W.kinds f).getD i 0).testBit 4 = true
/-- What stands at the place, and the value of the variable: what the cell holds when a cell stands there, else what stands there; `none` when it has no value -/
def slot (i : Nat) (s : St O S) : Option O := (s.frames f).fast.getD i none
def var (i : Nat) (s : St O S) : Option O := (slot f i s).bind fun o => if Shared W f i ∧ W.isCell o = true then s.cells o else some o

/-- A name counts for reading when the variable has a value, for writing when it is not hidden. -/
def Fits (read : Bool) (i : Nat) (s : St O S) : Prop := (read = true → var W f i s ≠ none) ∧ (read = false → ¬Hidden W f i)
/-- The comparisons of a key with the names that have its hash, in order, up to the first that is equal and counts -/
def Compared (key : O) (read : Bool) (E : Exc O → St O S → Prop) (K : Nat → St O S → Prop) (M : St O S → Prop) : List (O × Nat) → St O S → Prop
  | [], s => M s
  | (n, i) :: l, s => Call (W.eq n key s) E fun same s => (same = true → Fits W f read i s → K i s) ∧ (¬(same = true ∧ Fits W f read i s) → Compared key read E K M l s)
/-- The search for a key among the variables: first hash(key). Then the places whose name is the same object as the key, of which the first that counts is taken; when there are some, no name is compared. Else the names with the same hash are compared. -/
def Search (key : O) (read : Bool) (s : St O S) (E : Exc O → St O S → Prop) (K : Nat → St O S → Prop) (M : St O S → Prop) : Prop :=
  Call (W.hash key s) E fun h s =>
    (∀ i, Named W f key i → Fits W f read i s → (∀ j, j < i → Named W f key j → ¬Fits W f read j s) → K i s) ∧
    ((∃ i, Named W f key i) → (∀ i, Named W f key i → ¬Fits W f read i s) → M s) ∧
    ((∀ i, ¬Named W f key i) → Compared W f key read E K M ((W.names f).zipIdx.filter fun p => W.nameHash p.1 = h) s)

/-- The value of a key: that of the variable, else that in the dict of the extra names, else a KeyError -/
def Got (key : O) (s : St O S) (E : Exc O → St O S → Prop) (K : O → St O S → Prop) : Prop :=
  let missing := fun s => Call (W.repr key s) E fun t s => E (.msg "KeyError" (cs "local variable '" ++ t ++ cs "' is not defined")) s
  Search W f key true s E (fun i s => ∀ v, var W f i s = some v → K v s) fun s =>
    ((s.frames f).extra = none → missing s) ∧
    ∀ d, (s.frames f).extra = some d → Call (W.find d key s) E fun r s =>
      (r = none → missing s) ∧ ∀ j, r = some j → ∀ d k v, (s.frames f).extra = some d → d[j]? = some (k, v) → K v s

/-- A value is given to a variable. In a cell it is what the cell holds from now on. Else it takes the place, and an object that stood there and is not immortal is kept in f_overwritten_fast_locals; when it is the same object nothing changes. -/
structure Stored (i : Nat) (v : O) (s s' : St O S) : Prop where
  cell : ∀ c, slot f i s = some c → Shared W f i → W.isCell c = true → s' = { s with cells := fun c' => if c' = c then some v else s.cells c' }
  same : slot f i s = some v → ¬(Shared W f i ∧ W.isCell v = true) → s' = s
  empty : slot f i s = none → s' = s.on f fun r => { r with fast := r.fast.set i (some v) }
  other : ∀ o, slot f i s = some o → o ≠ v → ¬(Shared W f i ∧ W.isCell o = true) →
    s' = s.on f fun r => { r with fast := r.fast.set i (some v), saved := if W.immortal o = true then r.saved else some (r.saved.getD [] ++ [o]) }
/-- The place of a free variable holds a cell or nothing. -/
def Proper (i : Nat) (s : St O S) : Prop := (W.kinds f).getD i 0 = 128 → ∀ o, slot f i s = some o → W.isCell o = true
/-- p[key] = v, and `del p[key]` for none: a variable that is not hidden, else the dict of the extra names, which is made when the first name is put into it -/
def Put (key : O) (value : Option O) (s : St O S) (E : Exc O → St O S → Prop) (K : St O S → Prop) : Prop :=
  Search W f key false s E (fun i s => (value = none → E (.msg "ValueError" (cs "cannot remove local variables from FrameLocalsProxy")) s) ∧ ∀ v, value = some v → Proper W f i s → ∀ s', Stored W f i v s s' → K s') fun s =>
    let d0 := (s.frames f).extra.getD []
    let s0 := s.on f fun r => { r with extra := some d0 }
    ((s.frames f).extra = none → value = none → E (.key key) s) ∧
    (¬((s.frames f).extra = none ∧ value = none) → Call (W.find d0 key s0) E fun r s => ∀ d, (s.frames f).extra = some d →
      let now := fun d => K (s.on f fun r => { r with extra := some d })
      (value = none → r = none → E (.key key) s) ∧ (value = none → ∀ j, r = some j → now (d.take j ++ d.drop (j + 1))) ∧
      ∀ v, value = some v → (r = none → now (d ++ [(key, v)])) ∧ ∀ j, r = some j → ∀ k w, d[j]? = some (k, w) → now (d.take j ++ (k, v) :: d.drop (j + 1)))

/-- The variables that have a value, in the order of the code, with their names and values, and then the extra names -/
def shown (s : St O S) : List (O × O) := (W.names f).zipIdx.filterMap (fun p => (var W f p.2 s).map fun v => (p.1, v)) ++ (s.frames f).extra.getD []
end

section
variable (W : World O S)
/-- merge(): the keys of the other mapping, and for each the value from it, which is then put into the proxy -/
def Merging (f other : O) (E : Exc O → St O S → Prop) (K : St O S → Prop) : List O → St O S → Prop
  | [], s => K s
  | k :: l, s =>
    let got := fun v s => Put W f k (some v) s E (Merging f other E K l)
    (∀ g, W.proxy other = some g → Got W g k s E got) ∧ (W.proxy other = none → Call (W.item other k s) E got)
def Merge (f other : O) (s : St O S) (E : Exc O → St O S → Prop) (K : St O S → Prop) : Prop :=
  (∀ g, W.proxy other = some g → Merging W f other E K ((shown W g s).map (·.1)) s) ∧
  (W.proxy other = none → Call (W.keys other s) E (Merging W f other E K))
/-- A dict that holds the items d gets those of a proxy: the names that it shows at the begin, each with the value that it has when its turn comes -/
def Filling (g : O) (E : Exc O → St O S → Prop) (K : List (O × O) → St O S → Prop) : List O → List (O × O) → St O S → Prop
  | [], d, s => K d s
  | k :: l, d, s => Got W g k s E fun v s => Call (W.find d k s) E fun r s =>
    (r = none → Filling g E K l (d ++ [(k, v)]) s) ∧ ∀ j, r = some j → ∀ k' w, d[j]? = some (k', w) → Filling g E K l (d.take j ++ (k', v) :: d.drop (j + 1)) s
def Fill (g : O) (d : List (O × O)) (s : St O S) (E : Exc O → St O S → Prop) (K : List (O × O) → St O S → Prop) : Prop := Filling W g E K ((shown W g s).map (·.1)) d s
/-- The dict gets the items of an object: a proxy or another one -/
def Updated (o : O) (d : List (O × O)) (s : St O S) (E : Exc O → St O S → Prop) (K : List (O × O) → St O S → Prop) : Prop :=
  (∀ g, W.proxy o = some g → Fill W g d s E K) ∧ (W.proxy o = none → Call (W.update d o s) E K)
/-- An object that merge(), `|` and `|=` do not take -/
def Foreign (o : O) : Prop := W.isDict o = false ∧ W.proxy o = none
/-- KeyError or a subclass -/
def IsKeyError (e : Exc O) : Prop := (∃ o, e = .out o ∧ W.isKeyError o = true) ∨ (∃ t, e = .msg "KeyError" t) ∨ ∃ k, e = .key k
/-- get() and setdefault(): the value, or the default D for a KeyError -/
def Default (f key : O) (s : St O S) (y : Res O S) (D : St O S → Prop) : Prop :=
  Got W f key s (fun e s => (IsKeyError W e → D s) ∧ (¬IsKeyError W e → y = (.error e, s))) fun v s => y = (.ok (.obj v), s)
/-- pop(key) without a default, and with one; in an empty dict nothing is looked for, so hash(key) is not called again. -/
def Popped (f key : O) (default : Option O) (s : St O S) (y : Res O S) : Prop :=
  let missing := fun s => (∀ v, default = some v → y = (.ok (.obj v), s)) ∧ (default = none → y = (.error (.key key), s))
  let err := fun e s => y = (.error e, s)
  Search W f key false s err (fun _ s => y = (.error (.msg "ValueError" (cs "cannot remove local variables from FrameLocalsProxy")), s)) fun s =>
    ((s.frames f).extra = none → missing s) ∧
    ((s.frames f).extra = some [] → missing s) ∧
    ∀ d, d ≠ [] → (s.frames f).extra = some d → Call (W.find d key s) err fun r s =>
      (r = none → missing s) ∧ ∀ j, r = some j → ∀ d k v, (s.frames f).extra = some d → d[j]? = some (k, v) → y = (.ok (.obj v), s.on f fun r => { r with extra := some (d.take j ++ d.drop (j + 1)) })
def typeError (t : String) : Exc O := .msg "TypeError" (cs t)
end

structure Fns where
  getval : ∀ {O S : Type} [DecidableEq O], World O S → O → Nat → St O S → Option O
  hasval : ∀ {O S : Type} [DecidableEq O], World O S → O → Nat → St O S → Bool
  getkeyindex : ∀ {O S : Type} [DecidableEq O], World O S → O → O → Bool → St O S → Except (Exc O) (Option (Nat × Option O)) × St O S
  getitem : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Except (Exc O) O × St O S
  addOverwritten : ∀ {O S : Type} [DecidableEq O], O → O → St O S → St O S
  setitem : ∀ {O S : Type} [DecidableEq O], World O S → O → O → Option O → St O S → Except (Exc O) Unit × St O S
  merge : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Except (Option (Exc O)) Unit × St O S
  keys : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → List O
  values : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → List O
  items : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → List (O × O)
  length : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Nat
  iter : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Ans O
  reversed : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Ans O
  new : ∀ {O S : Type} [DecidableEq O], World O S → List O → Nat → Except (Exc O) (Ans O)
  proxyNew : ∀ {O S : Type} [DecidableEq O], World O S → O → Except (Exc O) (Ans O)
  richcompare : ∀ {O S : Type} [DecidableEq O], World O S → O → O → Nat → St O S → Res O S
  repr : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Res O S
  or : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Res O S
  inplaceOr : ∀ {O S : Type} [DecidableEq O], World O S → O → O → O → St O S → Res O S
  contains : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Except (Exc O) Bool × St O S
  containsMethod : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Res O S
  update : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Res O S
  get : ∀ {O S : Type} [DecidableEq O], World O S → O → List O → St O S → Res O S
  setdefault : ∀ {O S : Type} [DecidableEq O], World O S → O → List O → St O S → Res O S
  pop : ∀ {O S : Type} [DecidableEq O], World O S → O → List O → St O S → Res O S
  copy : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Res O S
def fns : Fns where
  getval W := getval_ W
  hasval W := hasval_ W
  getkeyindex W := getkeyindex_ W
  getitem W := getitem_ W
  addOverwritten f o s := addOverwritten_ f o s
  setitem W := setitem_ W
  merge W := merge_ W
  keys W := keys_ W
  values W := values_ W
  items W := items_ W
  length W := length_ W
  iter W := iter_ W
  reversed W := reversed_ W
  new W := new_ W
  proxyNew W := proxyNew_ W
  richcompare W := richcompare_ W
  repr W := repr_ W
  or W := or_ W
  inplaceOr W := inplaceOr_ W
  contains W := contains_ W
  containsMethod W := containsMethod_ W
  update W := update_ W
  get W := get_ W
  setdefault W := setdefault_ W
  pop W := pop_ W
  copy W := copy_ W

structure Law (F : Fns) : Prop where
  getval : ∀ {O S : Type} [DecidableEq O] (W : World O S) f i s, (slot f i s = none → F.getval W f i s = none) ∧ ∀ o, slot f i s = some o →
    (Shared W f i → W.isCell o = true → F.getval W f i s = s.cells o) ∧ (¬(Shared W f i ∧ W.isCell o = true) → F.getval W f i s = some o)
  hasval : ∀ {O S : Type} [DecidableEq O] (W : World O S) f i s, F.hasval W f i s = true ↔ var W f i s ≠ none
  getkeyindex : ∀ {O S : Type} [DecidableEq O] (W : World O S) f key read s, Search W f key read s (fun e s' => F.getkeyindex W f key read s = (.error e, s'))
    (fun i s' => (read = true → F.getkeyindex W f key read s = (.ok (some (i, var W f i s')), s')) ∧ (read = false → F.getkeyindex W f key read s = (.ok (some (i, none)), s'))) fun s' => F.getkeyindex W f key read s = (.ok none, s')
  getitem : ∀ {O S : Type} [DecidableEq O] (W : World O S) f key s, Got W f key s (fun e s' => F.getitem W f key s = (.error e, s')) fun v s' => F.getitem W f key s = (.ok v, s')
  addOverwritten : ∀ {O S : Type} [DecidableEq O] (f o : O) (s : St O S), F.addOverwritten f o s = s.on f fun r => { r with saved := some (r.saved.getD [] ++ [o]) }
  setitem : ∀ {O S : Type} [DecidableEq O] (W : World O S) f key value s, Put W f key value s (fun e s' => F.setitem W f key value s = (.error e, s')) fun s' => F.setitem W f key value s = (.ok (), s')
  merge : ∀ {O S : Type} [DecidableEq O] (W : World O S) f other s, (Foreign W other → F.merge W f other s = (.error none, s)) ∧
    (¬Foreign W other → Merge W f other s (fun e s' => F.merge W f other s = (.error (some e), s')) fun s' => F.merge W f other s = (.ok (), s'))
  keys : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, F.keys W f s = (shown W f s).map (·.1)
  values : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, F.values W f s = (shown W f s).map (·.2)
  items : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, F.items W f s = shown W f s
  length : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, F.length W f s = (shown W f s).length
  iter : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, F.iter W f s = .iter ((shown W f s).map (·.1))
  reversed : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, F.reversed W f s = .list ((shown W f s).map (·.1)).reverse
  new : ∀ {O S : Type} [DecidableEq O] (W : World O S) args kwds, (args.length ≠ 1 → F.new W args kwds = .error (.msg "TypeError" (cs "FrameLocalsProxy expected 1 argument, got " ++ num args.length))) ∧ ∀ o, args = [o] →
    (W.isFrame o = false → F.new W args kwds = .error (.msg "TypeError" (cs "expect frame, not " ++ W.typeName o))) ∧
    (W.isFrame o = true → 0 < kwds → F.new W args kwds = .error (typeError "FrameLocalsProxy takes no keyword arguments")) ∧ (W.isFrame o = true → kwds = 0 → F.new W args kwds = .ok (.proxy o))
  proxyNew : ∀ {O S : Type} [DecidableEq O] (W : World O S) o, (W.isFrame o = true → F.proxyNew W o = .ok (.proxy o)) ∧ (W.isFrame o = false → F.proxyNew W o = .error (.msg "TypeError" (cs "expect frame, not " ++ W.typeName o)))
  richcompare : ∀ {O S : Type} [DecidableEq O] (W : World O S) f rhs op s,
    (∀ g, W.proxy rhs = some g → (op = 2 → F.richcompare W f rhs op s = (.ok (.bool (decide (f = g))), s)) ∧ (op = 3 → F.richcompare W f rhs op s = (.ok (.bool (decide (f ≠ g))), s)) ∧ (op ≠ 2 → op ≠ 3 → F.richcompare W f rhs op s = (.ok .notImplemented, s))) ∧
    (W.proxy rhs = none → W.isDict rhs = true → Fill W f [] s (fun e s' => F.richcompare W f rhs op s = (.error e, s')) fun d s' => Call (W.compare d rhs op s') (fun e s' => F.richcompare W f rhs op s = (.error e, s')) fun r s' => F.richcompare W f rhs op s = (.ok (.obj r), s')) ∧
    (Foreign W rhs → F.richcompare W f rhs op s = (.ok .notImplemented, s))
  repr : ∀ {O S : Type} [DecidableEq O] (W : World O S) p f s, (p ∈ s.reprs → F.repr W p f s = (.ok (.str (cs "{...}")), s)) ∧
    (p ∉ s.reprs → let left := fun (s : St O S) => { s with reprs := s.reprs.erase p }
      Fill W f [] { s with reprs := p :: s.reprs } (fun e s' => F.repr W p f s = (.error e, left s')) fun d s' => Call (W.reprDict d s') (fun e s' => F.repr W p f s = (.error e, left s')) fun t s' => F.repr W p f s = (.ok (.str t), left s'))
  or : ∀ {O S : Type} [DecidableEq O] (W : World O S) a b s, (Foreign W b → F.or W a b s = (.ok .notImplemented, s)) ∧
    (¬Foreign W b → let err := fun e s' => F.or W a b s = (.error e, s')
      Updated W a [] s err fun d s' => Updated W b d s' err fun d s' => F.or W a b s = (.ok (.dict d), s'))
  inplaceOr : ∀ {O S : Type} [DecidableEq O] (W : World O S) p f other s, (Foreign W other → F.inplaceOr W p f other s = (.ok .notImplemented, s)) ∧
    (¬Foreign W other → Merge W f other s (fun e s' => F.inplaceOr W p f other s = (.ok (.lost e), s')) fun s' => F.inplaceOr W p f other s = (.ok (.obj p), s'))
  contains : ∀ {O S : Type} [DecidableEq O] (W : World O S) f key s, let err := fun e s' => F.contains W f key s = (.error e, s')
    Search W f key true s err (fun _ s' => F.contains W f key s = (.ok true, s')) fun s' => ((s'.frames f).extra = none → F.contains W f key s = (.ok false, s')) ∧
      ∀ d, (s'.frames f).extra = some d → Call (W.find d key s') err fun r s' => F.contains W f key s = (.ok (decide (r ≠ none)), s')
  containsMethod : ∀ {O S : Type} [DecidableEq O] (W : World O S) f key s, let err := fun e s' => F.containsMethod W f key s = (.error e, s')
    Search W f key true s err (fun _ s' => F.containsMethod W f key s = (.ok (.bool true), s')) fun s' => ((s'.frames f).extra = none → F.containsMethod W f key s = (.ok (.bool false), s')) ∧
      ∀ d, (s'.frames f).extra = some d → Call (W.find d key s') err fun r s' => F.containsMethod W f key s = (.ok (.bool (decide (r ≠ none))), s')
  update : ∀ {O S : Type} [DecidableEq O] (W : World O S) f other s, let refused := fun s' => F.update W f other s = (.error (typeError "update() argument must be dict or another FrameLocalsProxy"), s')
    (Foreign W other → refused s) ∧ (¬Foreign W other → Merge W f other s (fun _ s' => refused s') fun s' => F.update W f other s = (.ok (.obj W.none), s'))
  get : ∀ {O S : Type} [DecidableEq O] (W : World O S) f args s, (args.length = 0 ∨ 2 < args.length → F.get W f args s = (.error (typeError "get expected 1 or 2 arguments"), s)) ∧
    (∀ key, args = [key] → Default W f key s (F.get W f args s) fun s' => F.get W f args s = (.ok (.obj W.none), s')) ∧
    ∀ key v, args = [key, v] → Default W f key s (F.get W f args s) fun s' => F.get W f args s = (.ok (.obj v), s')
  setdefault : ∀ {O S : Type} [DecidableEq O] (W : World O S) f args s, (args.length = 0 ∨ 2 < args.length → F.setdefault W f args s = (.error (typeError "setdefault expected 1 or 2 arguments"), s)) ∧
    let go := fun key v => Default W f key s (F.setdefault W f args s) fun s' => Put W f key (some v) s' (fun e s' => F.setdefault W f args s = (.error e, s')) fun s' => F.setdefault W f args s = (.ok (.obj v), s')
    (∀ key, args = [key] → go key W.none) ∧ ∀ key v, args = [key, v] → go key v
  pop : ∀ {O S : Type} [DecidableEq O] (W : World O S) f args s, (args = [] → F.pop W f args s = (.error (typeError "pop expected at least 1 argument, got 0"), s)) ∧
    (2 < args.length → F.pop W f args s = (.error (.msg "TypeError" (cs "pop expected at most 2 arguments, got " ++ num args.length)), s)) ∧
    (∀ key, args = [key] → Popped W f key none s (F.pop W f args s)) ∧ ∀ key v, args = [key, v] → Popped W f key (some v) s (F.pop W f args s)
  copy : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, Fill W f [] s (fun e s' => F.copy W f s = (.error e, s')) fun d s' => F.copy W f s = (.ok (.dict d), s')
end PyLean.CoreLibs.Flp
