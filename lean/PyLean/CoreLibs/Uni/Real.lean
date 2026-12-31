import PyLean.CoreLibs.Uni.Proofs

/-!
The world of the difftest of Objects/unionobject.c: classes whose metaclass logs hash() and `==` and can raise, builtin classes, None, list[...], type variables, forward references, str, int and tuples.
Two builtin objects that are equal are one object here, such as list[int] made twice.
-/

namespace PyLean.CoreLibs.Uni.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Uni

inductive V | none | ty (n : String) | k (n : Nat) | ga (x : V) | dict (n : Int) | tv (n : Nat) | fr (s : String) | str (s : String) | i (n : Int) | itup (l : List Int) | sen | ta | nt | t (id : Nat) | u (id : Nat) | fs (id : Nat) | typing | check | ni | b (v : Bool)
  deriving DecidableEq, Inhabited
structure X where
  cls : String
  msg : String
  deriving DecidableEq
/-- One class: its hash, the numbers of the calls of hash() that raise (`always`: each), who is equal to it, and whether its `==` and its name raise -/
structure Cls where
  hash : Int
  always : Bool
  fails : List Nat
  group : Nat
  eqBad : Bool
  nameBad : Bool
structure St where
  unions : Array (Uobj V) := #[]
  tuples : Array (List V) := #[]
  sets : Array (List V) := #[]
  /-- the frozensets whose hash was asked for -/
  hashed : List Nat := []
  hashes : List Nat := []
  log : Array String := #[]

def shown : V → String
  | .none => "None" | .ty n => n | .k n => s!"k{n}" | .ga x => s!"list[{shown x}]" | .dict n => s!"d{n}" | .tv n => s!"T{n}" | .fr s => s!"F{s}" | .str s => s!"s{s}" | .i n => s!"{n}" | .itup l => s!"{l}" | .sen => "sen" | .ta => "ta" | .nt => "nt"
  | .t n => s!"t{n}" | .u n => s!"U{n}" | .fs n => s!"fs{n}" | .typing => "typing" | .check => "check" | .ni => "NI" | .b v => toString v
def say (t : String) (s : St) : St := { s with log := s.log.push t }
def cls0 : Cls := ⟨0, false, [], 0, false, false⟩
def tupText (l : List Int) : String := match l with | [x] => s!"({x},)" | l => "(" ++ ", ".intercalate (l.map toString) ++ ")"
section
variable (cs : Array Cls)
def hashable : V → Bool | .dict _ => false | .ga x => hashable x | _ => true
def hashOf (x : V) (s : St) : Except X Int × St := match x with
  | .k n =>
    let c := cs.getD n cls0
    let i := s.hashes.count n
    let s := say s!"hash k{n}" { s with hashes := n :: s.hashes }
    (if c.always || i ∈ c.fails then .error ⟨"Boom", "hash"⟩ else .ok c.hash, s)
  | .fs n => (.ok 1, { s with hashed := n :: s.hashed })
  | x => (if hashable x then .ok 0 else .error ⟨"TypeError", "unhashable type: 'dict'"⟩, s)
def eqOf (a b : V) (s : St) : Except X Bool × St := match a, b with
  | .k n, .k m => (if (cs.getD n cls0).eqBad then .error ⟨"Boom", "eq"⟩ else .ok ((cs.getD n cls0).group = (cs.getD m cls0).group), say s!"eq k{n} k{m}" s)
  | _, _ => (.ok (a = b), s)
/-- The entries of a set that have the hash of x are asked, in the order in which they came. -/
def find (x : V) : List V → St → Except X Bool × St
  | [], s => (.ok false, s)
  | y :: l, s =>
    if y = x then (.ok true, s)
    else match y, x with
      | .k n, .k m => if (cs.getD n cls0).hash = (cs.getD m cls0).hash then match eqOf cs y x s with
          | (.ok false, s) => find x l s
          | r => r
        else find x l s
      | _, _ => find x l s
/-- A small set is a table with 8 places: the order in which its entries are visited. A set that does not fit there has its entries in the order in which they came. -/
def places (l : List V) : List V :=
  let put (t : Array (Option V)) (x : V) : Array (Option V) := Id.run do
    let h := match x with | .k n => (cs.getD n cls0).hash.toNat | _ => 0
    let mut i := h % 8
    for _ in [0:8] do
      if (t.getD i .none).isSome then i := (i * 5 + 1) % 8
    return t.setIfInBounds i (some x)
  let p := (l.foldl put (Array.replicate 8 Option.none)).toList.filterMap id
  if (∀ x ∈ p, x ∈ l) ∧ ∀ x ∈ l, x ∈ p then p else l
def within (m : List V) : List V → St → Except X Bool × St
  | [], s => (.ok true, s)
  | x :: l, s => match find cs x m s with | (.ok true, s) => within m l s | r => r
/-- The hash of an element of a frozenset, up to the builtin objects -/
def hashNo : V → Int | .k n => (cs.getD n cls0).hash | _ => 0
def setEq (n m : Nat) (s : St) : Except X Bool × St :=
  let a := s.sets.getD n []; let b := s.sets.getD m []
  let hs (l : List V) : List Int := (l.map (hashNo cs)).mergeSort
  if a.length ≠ b.length then (.ok false, s)
  else if n ∈ s.hashed ∧ m ∈ s.hashed ∧ hs a ≠ hs b then (.ok false, s)
  else within cs b (places cs a) s
/-- What _Py_typing_type_repr() writes -/
def typeText (x : V) (s : St) : Except X String × St := match x with
  | .k n => (if (cs.getD n cls0).nameBad then .error ⟨"Boom", "name"⟩ else .ok s!"m.K{n}", say s!"name k{n}" s)
  | x => (.ok (go x), s)
where go : V → String
  | .ty "NoneType" => "None" | .ty "typing.Union" => "<class 'typing.Union'>" | .ty n => n | .ga x => s!"list[{go x}]" | .dict n => s!"\{{n}: 0}" | .tv n => s!"~T{n}" | .fr s => s!"ForwardRef('{s}')" | .str s => s!"'{s}'" | .i n => s!"{n}" | .itup l => tupText l | .sen => "SEN" | .ta => "m.TA" | .nt => "NT(1)" | .none => "None"
  | .k n => s!"m.K{n}" | _ => "?"
def texts : List V → St → Except X (List String) × St
  | [], s => (.ok [], s)
  | x :: l, s => match typeText cs x s with
    | (.error e, s) => (.error e, s)
    | (.ok t, s) => match texts l s with | (.ok r, s) => (.ok (t :: r), s) | r => r
def unionText (u : V) (s : St) : Except X String × St := match u with
  | .u n => match texts cs (match (s.unions.getD n ⟨V.none, V.none, none, none⟩).args with | V.t m => s.tuples.getD m [] | _ => []) s with | (.ok l, s) => (.ok (" | ".intercalate l), s) | (.error e, s) => (.error e, s)
  | x => typeText cs x s
/-- typing._type_check(x, msg) -/
def typeCheck (x : V) (msg : String) : Except X V := match x with
  | .none => .ok (.ty "NoneType")
  | .str s => .ok (.fr s)
  | .itup l => .error ⟨"TypeError", s!"{msg} Got {tupText l}."⟩
  | x => .ok x
def paramsOf : V → List Nat | .tv n => [n] | .ga x => paramsOf x | _ => []
def putIn (p : Nat → V) : V → V | .tv n => p n | .ga x => .ga (putIn p x) | x => x
def itemsOf (x : V) (s : St) : List V := match x with | .t n => s.tuples.getD n [] | .itup l => l.map .i | _ => []
/-- _Py_subs_parameters() for type variables without bounds and defaults -/
def subs (u args ps item : V) (s : St) : Except X V × St :=
  let ns := (itemsOf ps s).flatMap paramsOf
  let its := match item with | .t _ | .itup _ => itemsOf item s | x => [x]
  if ns.isEmpty then match unionText cs u s with | (.ok t, s) => (.error ⟨"TypeError", s!"{t} is not a generic class"⟩, s) | (.error e, s) => (.error e, s)
  else if its.length ≠ ns.length then match unionText cs u s with
    | (.ok t, s) => (.error ⟨"TypeError", if its.length > ns.length then s!"Too many arguments for {t}; actual {its.length}, expected {ns.length}" else s!"Too few arguments for {t}; actual {its.length}, expected at least {its.length + 1}"⟩, s)
    | (.error e, s) => (.error e, s)
  else
    let at_ (n : Nat) : Except X V := typeCheck (its.getD (ns.idxOf n) .none) "Parameters to generic types must be types."
    match (itemsOf args s).mapM (fun x => (paramsOf x).mapM at_ |>.map fun _ => putIn (fun n => match at_ n with | .ok v => v | .error _ => .none) x) with
    | .error e => (.error e, s)
    | .ok l => (.ok (.t s.tuples.size), { s with tuples := s.tuples.push l })
/-- `how`: 1 when typing cannot be imported, 2 when it has no `_type_check` -/
def world (how : Nat) : World V X St where
  isType x _ := match x with | .ty _ | .k _ => true | _ => false
  isSentinel x _ := x = .sen
  isAlias x _ := match x with | .ga _ => true | _ => false
  isUnion x _ := match x with | .u _ => true | _ => false
  isTypeAlias x _ := x = .ta
  none := .none
  noneType := .ty "NoneType"
  unionType := .ty "typing.Union"
  notImpl := .ni
  ofBool := .b
  isTuple x _ := match x with | .t _ | .itup _ => true | _ => false
  items := itemsOf
  newTuple l s := (.t s.tuples.size, { s with tuples := s.tuples.push l })
  newFrozen l s := (.fs s.sets.size, { s with sets := s.sets.push l })
  union x s := match x with | .u n => s.unions.getD n ⟨.none, .none, none, none⟩ | _ => ⟨.none, .none, none, none⟩
  putParams x p s := match x with | .u n => { s with unions := s.unions.modify n fun o => { o with params := some p } } | _ => s
  newUnion x s := (.u s.unions.size, { s with unions := s.unions.push x })
  hash := hashOf cs
  eq a b s := match a, b with | V.fs n, V.fs m => setEq cs n m s | _, _ => eqOf cs a b s
  setHas l x s := match hashOf cs x s with | (.error e, s) => (.error e, s) | (.ok _, s) => find cs x l s
  setAdd l x s := match hashOf cs x s with
    | (.error e, s) => (.error e, s)
    | (.ok _, s) => match find cs x l s with | (.ok true, s) => (.ok l, s) | (.ok false, s) => (.ok (l ++ [x]), s) | (.error e, s) => (.error e, s)
  str t s := (.str t, s)
  imp _ s := (if how = 1 then .error ⟨"ModuleNotFoundError", "import of typing halted; None in sys.modules"⟩ else .ok .typing, s)
  getAttrString _ n s := (if how = 2 then .error ⟨"AttributeError", s!"module 'typing' has no attribute '{n}'"⟩ else .ok .check, s)
  call _ a s := (match a with | [x, .str m] => typeCheck x m | _ => .error ⟨"?", "?"⟩, s)
  isStr x _ := match x with | .str _ => true | _ => false
  text x _ := match x with | .str t => t | _ => ""
  getAttr _ n s := (match n with | .str "__module__" => .ok (.str "typing") | _ => .error ⟨"?", "?"⟩, s)
  generic x n s := (match n with
    | .str "__args__" => match x with | .u m => .ok ((s.unions.getD m ⟨.none, .none, none, none⟩).args) | _ => .error ⟨"?", "?"⟩
    | .str n => .error ⟨"AttributeError", s!"'typing.Union' object has no attribute '{n}'"⟩
    | _ => .error ⟨"TypeError", "attribute name must be string, not 'int'"⟩, s)
  repr := unionText cs
  typeRepr := typeText cs
  makeParams x s := (.ok (.t s.tuples.size), { s with tuples := s.tuples.push (((itemsOf x s).flatMap paramsOf).eraseDups.map .tv) })
  subs := subs cs
  clearWeak _ s := s
  drop _ s := s
  free _ s := s
end
end PyLean.CoreLibs.Uni.Real
