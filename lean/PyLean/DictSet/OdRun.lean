import PyLean.DictSet.OdViews
import PyLean.DictSet.OdObjLaw

/-!
A world in which the programs of OdTable.lean, OdUpdate.lean, OdMeth.lean and OdViews.lean run: ods whose dict has an index table that
is probed as in dictobject.c, keys whose `__hash__`, `__eq__` and `__repr__` are in a log and can raise, a class whose methods are
too, and iterables and mappings that log and raise. The difftest difftest/dictset_odict_rest.py runs the same cases on CPython, and
OdRestWrong.lean takes its examples from here.
-/

namespace PyLean.DictSet.OdObj.Run

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise)

inductive Ob
  | key (n : Nat) | val (n : Nat) | str (s : String) | none | notImpl | bool (b : Bool)
  /-- The exceptions: that of the `n`th call, a `KeyError`, and one with a `__context__`. -/
  | err (n : Nat) | kerr (o : Ob) | ctx (a b : Ob)
  /-- An od or a dict, a class, a view of an od by its kind (0 keys, 1 values, 2 items), an iterator. -/
  | od (i : Nat) | cls (c : Nat) | view (i kind : Nat) | it (n : Nat)
  /-- Tuples and lists, a `dict` with `str` keys as the list of its items. -/
  | nil | cons (a b : Ob) | lst (a : Ob) | kw (a : Ob)
  /-- An iterable that logs; an object with `keys()` and `__getitem__`; one with `items()`; the bound methods; `iter`. -/
  | sq (n : Nat) | mp (n : Nat) | im (n : Nat) | mkeys (o : Ob) | mitems (o : Ob) | iterFn
  deriving DecidableEq, Inhabited, Repr

def Ob.ofList : List Ob → Ob
  | [] => .nil
  | a :: l => .cons a (ofList l)
def Ob.toList : Ob → List Ob
  | .cons a b => a :: b.toList
  | _ => []

/-- The keys object of a dict and its entries. An index is `none` for `DKIX_EMPTY` and `some none` for `DKIX_DUMMY`. -/
structure DictS where
  log2 : Nat := 0
  index : List (Option (Option Nat)) := [.none]
  ents : List (Option (Ob × Int × Ob)) := []
  usable : Nat := 0
  /-- The address of the keys object, 0 for `Py_EMPTY_KEYS`. -/
  id : Nat := 0

/-- `cls`: 0 is `OrderedDict`, 1 an empty subclass, 2 one whose methods log, 9 is `dict`. -/
structure OdSt where
  cls : Nat
  f : OdF Ob Nat Nat
  d : DictS

structure ItSt where
  it : It Ob
  kind : Kind
  od : Nat
  /-- The items that are left of an iterator over something else; the `sq` object if it logs. -/
  seq : Option (List Ob)
  sq : Option Nat

structure S where
  hash : List Nat
  cls : List Nat
  seqs : List (List Ob)
  muted : Bool := false
  /-- Does the next call raise? With no act left, or muted, it does not. -/
  acts : List Bool := []
  calls : Nat := 0
  log : List (String × Ob × Ob) := []
  ods : List OdSt := []
  its : List ItSt := []
  tmp : It Ob := ⟨false, .none, 0, 0⟩
  nodes : Nat := 1
  keys : Nat := 1
  running : List Ob := []

abbrev M := JM S Ob

def call (what : String) (a b : Ob := .none) : M Unit := fun s =>
  if s.muted then (.ok (), s) else
  let s' := { s with acts := s.acts.tail, calls := s.calls + 1, log := s.log ++ [(what, a, b)] }
  if s.acts.head?.getD false then (.error (.obj (.err s.calls)), s') else (.ok (), s')

def zeroF : OdF Ob Nat Nat := ⟨.none, .none, fun _ => .none, fun _ => .none, fun _ => .none, fun _ => 0, fun _ => .none, 0, .none, 0⟩
def odAt (i : Nat) (s : S) : OdSt := s.ods[i]?.getD ⟨0, zeroF, {}⟩
def modAt (i : Nat) (f : OdSt → OdSt) (s : S) : S := { s with ods := s.ods.modify i f }
def itAt (n : Nat) (s : S) : ItSt := s.its[n]?.getD ⟨⟨false, .none, 0, 0⟩, ⟨true, false, false⟩, 0, .none, .none⟩

/-! ### The dict -/

def keysE : Keys S Ob where
  eq
    | .key a, .key b => do
      call "eq" (.key a) (.key b)
      read fun s => s.cls[a]? == s.cls[b]?
    | a, b => pure (a == b)
  hash
    | .key a => do
      call "hash" (.key a)
      read fun s => (s.hash[a]?.getD 0 : Nat)
    | _ => pure 0

/-- The entries that a lookup meets, up to an empty place (dictobject.c, `do_lookup`). -/
def probeD (d : DictS) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, perturb, i => match d.index[i]?.join with
    | .none => []
    | some e =>
      let perturb := perturb / 32
      let rest := probeD d n perturb ((i * 5 + perturb + 1) % d.index.length)
      match e with | some ix => ix :: rest | .none => rest

/-- `find_empty_slot`: the first place without an entry. -/
def emptySlot (d : DictS) : Nat → Nat → Nat → Nat
  | 0, _, i => i
  | n + 1, perturb, i => match (d.index[i]?.join).join with
    | .none => i
    | some _ =>
      let perturb := perturb / 32
      emptySlot d n perturb ((i * 5 + perturb + 1) % d.index.length)

def rounds : Nat := 200

def lookAt (i : Nat) (k : Ob) (h : Int) : M (Option Nat) := fun s =>
  let d := (odAt i s).d
  scan keysE d.ents k h (probeD d rounds h.toNat (h.toNat % d.index.length)) s

def usedD (d : DictS) : Nat := d.ents.countP (·.isSome)

/-- `insert_combined_dict` with room. -/
def insertD (d : DictS) (k v : Ob) (h : Int) : DictS :=
  let p := emptySlot d rounds h.toNat (h.toNat % d.index.length)
  { d with index := d.index.set p (some (some d.ents.length)), ents := d.ents ++ [some (k, h, v)], usable := d.usable - 1 }

def emptyD (log2 id : Nat) : DictS := ⟨log2, .replicate (2 ^ log2) .none, [], 2 ^ log2 * 2 / 3, id⟩

/-- The smallest size that is a power of two, at least 8 and at least `n`. -/
def log2For (n : Nat) : Nat := ((List.range 20).find? fun l => 3 ≤ l ∧ n ≤ 2 ^ l).getD 20

/-- `dictresize` to `GROWTH_RATE`: a new keys object with the entries that are there. -/
def growD (d : DictS) (id : Nat) : DictS :=
  (d.ents.filterMap fun x => x).foldl (fun d (k, h, v) => insertD d k v h) (emptyD (log2For (usedD d * 3)) id)

def dictSetD (i : Nat) (k v : Ob) (h : Int) : M Unit := do
  if (← read fun s => (odAt i s).d.id) = 0 then
    change fun s => { modAt i (fun o => { o with d := insertD (emptyD 3 s.keys) k v h }) s with keys := s.keys + 1 }
  else match ← lookAt i k h with
    | some ix => change (modAt i fun o => { o with d := { o.d with ents := o.d.ents.modify ix fun e => e.map fun (k, h, _) => (k, h, v) } })
    | .none =>
      if (← read fun s => (odAt i s).d.usable) = 0 then
        change fun s => { modAt i (fun o => { o with d := growD o.d s.keys }) s with keys := s.keys + 1 }
      change (modAt i fun o => { o with d := insertD o.d k v h })

def dropEnt (i ix : Nat) : S → S := modAt i fun o => { o with d := { o.d with
  ents := o.d.ents.set ix .none, index := o.d.index.map fun e => if e = some (some ix) then some .none else e } }

def valD (i ix : Nat) (s : S) : Option Ob := ((odAt i s).d.ents[ix]?.join).map fun x => x.2.2

def getD (i : Nat) (k : Ob) : M (Option Ob) := do
  let h ← keysE.hash k
  match ← lookAt i k h with
  | .none => pure .none
  | some ix => read (valD i ix)

def keyErrOf (k : Option Ob) : Exn Ob := .obj (.kerr (k.getD .none))

/-- The od `i`; the iterator that is stepped is the `slot`th one. `base` is the size of an instance, `head` that of a
`PyDictKeysObject`. -/
def odW (i slot : Nat) (base head : Nat) : MW S Ob Nat Nat where
  ow := {
    keyError := keyErrOf
    lookup := lookAt i
    keys := fun s => (odAt i s).d.id
    nentries := fun _ s => (odAt i s).d.ents.length
    getIndex := fun _ _ => raise .fuel
    fastAt := fun _ _ => .none, first := fun _ => .none, last := fun _ => .none, next := fun _ _ => .none, prev := fun _ _ => .none
    key := fun _ _ => .none, hashOf := fun _ _ => 0, odState := fun _ => 0
    size := fun s => usedD (odAt i s).d
    hash := keysE.hash
    clearNode := fun _ _ _ => raise .fuel
    dictPop := fun k h => do
      match ← lookAt i k h with
      | .none => pure .none
      | some ix =>
        let v ← read (valD i ix)
        change (dropEnt i ix)
        return v
    newRefNull := raise .fuel
    getItemRef := getD i
    it := fun s => (itAt slot s).it
    setIt := fun it s => { s with its := s.its.modify slot fun x => { x with it := it } }
    resultFree := fun _ => false, recycle := fun a b => pure (.cons a (.cons b .nil)), newPair := fun a b => pure (.cons a (.cons b .nil)) }
  log2 := fun _ s => (odAt i s).d.log2
  od := fun s => (odAt i s).f
  setOd := fun f => modAt i fun o => { o with f := f }
  newTable := fun _ => pure ()
  newNode := fun s => (.ok s.nodes, { s with nodes := s.nodes + 1 })
  drop := fun _ s => s
  dictSet := dictSetD i
  dictDel := fun k h => do
    match ← lookAt i k h with
    | .none => raise (keyErrOf (some k))
    | some ix => change (dropEnt i ix)
  chain
    | .obj a, .obj b => .obj (.ctx a b)
    | e, _ => e
  getItemErr := getD i
  dictClear := modAt i fun o => { o with d := {} }
  dictSizeof := fun s =>
    let d := (odAt i s).d
    if d.id = 0 then base else base + head + 2 ^ d.log2 + 2 ^ d.log2 * 2 / 3 * 24
  enter := id
  leave := id

/-! ### Objects -/

def newDict (c : Nat) : M Ob := fun s => (.ok (.od s.ods.length), { s with ods := s.ods ++ [⟨c, zeroF, {}⟩] })
def newSlot (x : ItSt) : M Ob := fun s => (.ok (.it s.its.length), { s with its := s.its ++ [x] })
def seqSlot (l : List Ob) (sq : Option Nat := .none) : M Ob :=
  newSlot ⟨⟨false, .none, 0, 0⟩, ⟨true, false, false⟩, 0, some l, sq⟩
def ofNew : Option (NewIter Ob) → M Ob
  | some ⟨.od i, k, _, it⟩ => newSlot ⟨it, k, i, .none, .none⟩
  | _ => raise .fuel
def clsOf (o : Ob) (s : S) : Nat := match o with | .od i => (odAt i s).cls | _ => 10
def loud (o : Ob) (what : String) (a : Ob := .none) : M Unit := do
  if (← read (clsOf o)) = 2 then call what a
def pairsOf (d : DictS) : List Ob := (d.ents.filterMap fun x => x).map fun (k, _, v) => .cons k (.cons v .nil)
def steps : Nat := 60

/-- All that `next` gives. -/
def allOf (next : Ob → M (Option Ob)) (it : Ob) : Nat → M (List Ob)
  | 0 => raise .fuel
  | n + 1 => do match ← next it with
    | .none => pure []
    | some x => return x :: (← allOf next it n)

/-- What needs no call of a class or of another `repr`. -/
def world0 (base head : Nat) : OW S Ob Nat Nat where
  od | .od i => odW i 0 base head | _ => odW 1000 0 base head
  none := .none
  notImpl := .notImpl
  bool := .bool
  str := .str
  tuple := .ofList
  list l := .lst (.ofList l)
  typeOf o s := .cls (clsOf o s)
  typeName o _ := match o with | .cls 0 => "OrderedDict" | .cls 1 => "Sub" | .cls 2 => "Loud" | _ => "dict"
  isOd o s := clsOf o s < 3
  isOdExact o s := clsOf o s = 0
  isAnyDict o s := clsOf o s < 10
  isAnyDictExact o s := clsOf o s = 9
  iter _ := raise .fuel
  next _ := raise .fuel
  getItem o k := match o with
    | .od i => do
      loud o "getitem" k
      match ← getD i k with
      | some v => pure v
      | .none => raise (keyErrOf (some k))
    | .mp _ => do
      call "mget" k
      match k with | .key n => pure (.val (100 + n)) | _ => pure (.val 99)
    | _ => raise .fuel
  setItem o k v := match o with
    | .od i => do
      loud o "setitem" k
      if let .str _ := k then return ()
      setItemP (odW i 0 base head) steps k v
    | _ => raise .fuel
  contains o k := match o with
    | .od i => do
      loud o "contains" k
      let h ← keysE.hash k
      return (← lookAt i k h).isSome
    | _ => raise .fuel
  optAttr o name := match o, name with
    | .mp n, "keys" => do call "attr"; return some (.mkeys (.mp n))
    | .im n, "items" => do call "attr"; return some (.mitems (.im n))
    | .od i, "keys" => return some (.mkeys (.od i))
    | _, _ => pure .none
  call0
    | .mkeys (.mp n) => do call "keys"; return .sq n
    | .mitems (.im n) => do call "items"; return .sq n
    | .mkeys (.od i) => return .view i 0
    | .cls c => newDict c
    | _ => raise .fuel
  call1 _ _ := raise .fuel
  meth0 o _ := match o with
    | .od i => do loud o "items"; return .view i 2
    | _ => raise .fuel
  dictItems
    | .od i => do return .lst (.ofList (← read fun s => pairsOf (odAt i s).d))
    | .kw a => pure (.lst a)
    | _ => raise .fuel
  dictSize o s := match o with | .kw a => a.toList.length | .od i => usedD (odAt i s).d | _ => 0
  dictCopy _ := raise .fuel
  dictCompare v w ne := match v, w with
    | .od i, .od j => fun s =>
      let a := (odAt i s).d
      let rec go : List (Ob × Int × Ob) → M Bool
        | [] => pure true
        | (k, h, x) :: t => do match ← lookAt j k h with
          | .none => pure false
          | some ix => if (← read (valD j ix)) = some x then go t else pure false
      (do let e ← (if usedD a = usedD (odAt j s).d then go (a.ents.filterMap fun x => x) else pure false : M Bool)
          return .bool (e != ne) : M Ob) s
    | _, _ => raise .fuel
  eqBool a b := if a = b then pure true else keysE.eq a b
  repr _ := raise .fuel
  reprEnter o s := if s.running.contains o then (.ok true, s) else (.ok false, { s with running := o :: s.running })
  reprLeave o s := { s with running := s.running.erase o }
  getState o := do
    if (← read (clsOf o)) = 2 then
      call "getstate"
      return .val 5
    return .none
  builtin _ := pure .iterFn
  odType := .cls 0
  alloc
    | .cls c => newDict c
    | _ => raise .fuel
  dictEmpty o s := match o with | .od i => modAt i (fun o => { o with d := {} }) s | _ => s
  isPlainDict o s := clsOf o s = 9
  fromKeysDict _ _ _ _ := raise .fuel
  enter2 _ _ s := s
  leave2 s := s
  gcNew := pure ()
  tpName _ _ := "?"
  enterIt := id
  leaveIt := id
  tmp := (·.tmp)
  setTmp it s := { s with tmp := it }
  isStop _ := false

/-- The kind of a view and its two iterators. -/
def viewIt (H : OW S Ob Nat Nat) (i kind : Nat) (rev : Bool) : M Ob := do
  let v := some (Ob.od i)
  ofNew (← match kind, rev with
    | 0, false => keysIterP H v | 0, true => keysReversedP H v
    | 1, false => valuesIterP H v | 1, true => valuesReversedP H v
    | _, false => itemsIterP H v | _, true => itemsReversedP H v)

def iterO (H : OW S Ob Nat Nat) (o : Ob) : M Ob := do match o with
  | .sq n =>
    call "iter" (.sq n)
    seqSlot (← read fun s => s.seqs[n]?.getD []) (some n)
  | .lst l => seqSlot l.toList
  | .nil => seqSlot []
  | .cons a b => seqSlot (a :: b.toList)
  | .it n => pure (.it n)
  | .view i k => viewIt H i k false
  | .od i =>
    if (← read (clsOf o)) = 9 then seqSlot (← read fun s => (pairsOf (odAt i s).d).map fun p => p.toList.head?.getD .none)
    else ofNew (some (← odictIterP H o))
  | .val _ => raise (.py (.typeError "'int' object is not iterable"))
  | _ => raise .fuel

def nextO (H : OW S Ob Nat Nat) (base head : Nat) : Ob → M (Option Ob)
  | .it n => do
    let x ← read (itAt n)
    match x.seq with
    | some l =>
      if let some q := x.sq then call "next" (.sq q)
      change fun s => { s with its := s.its.modify n fun x => { x with seq := some l.tail } }
      return l.head?
    | .none => iternextLockP { H with od := fun _ => odW x.od n base head } steps (.od x.od) x.kind
  | _ => raise .fuel

/-- `n` levels of calls and of `repr`. -/
def world (base head : Nat) : Nat → OW S Ob Nat Nat
  | 0 => let H := world0 base head; { H with iter := iterO H, next := nextO H base head }
  | n + 1 =>
    let H := world base head n
    { H with
      call1 := fun c a => do match c with
        | .cls c => do
          let o ← newDict c
          initP H steps o [a] .none
          return o
        | _ => raise .fuel
      dictCopy := fun o => do
        let o' ← newDict 9
        let j ← match o' with | .od j => pure j | _ => raise .fuel
        let view ← H.call0 (.mkeys o)
        let it ← H.iter view
        let ks ← allOf H.next it steps
        for k in ks do
          let v ← H.getItem o k
          let h ← keysE.hash k
          dictSetD j k v h
        return o'
      repr := fun o => do match o with
        | .key k =>
          call "repr" o
          return "K" ++ toString k
        | .val k => return toString k
        | .od i =>
          if (← read (clsOf o)) = 9 then
            let mut parts : List String := []
            for (k, _, v) in ((← read fun s => (odAt i s).d).ents.filterMap fun x => x) do
              let a ← H.repr k
              let b ← H.repr v
              parts := parts ++ [a ++ ": " ++ b]
            return "{" ++ ", ".intercalate parts ++ "}"
          else reprP H o
        | _ => raise .fuel }

end PyLean.DictSet.OdObj.Run
