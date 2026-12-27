import PyLean.DictSet.OdViews
import PyLean.DictSet.OdObjLaw

/-!
A world in which the programs of Objects/odictobject.c (OdTable.lean, OdUpdate.lean, OdMeth.lean, OdViews.lean; CPython 3.15.2) run on
a heap of ods and dicts whose keys are well behaved. The laws about the order of the keys (Laws.lean) are about these runs.

* `Cfg.e` is `==` of keys and `Cfg.h` their hash: an equivalence and a function that agrees with it, without an effect (`Fine`). This is
  what the documentation asks of the keys of a dict. `Cfg.same` is `==` of values, any function; an object is equal to itself without
  a call of it (`PyObject_RichCompareBool`).
* A dict is its table of entries, in the order of `dk_entries`, a deleted one being `none`. `Cfg.probe` are the entries that the slots
  of the index table name, in the order in which a lookup of this hash meets them: any function that leaves out no entry of the hash.
* `Cfg.grow` says when the insertion of a new key makes a new keys object, and of which size: any function. The new object has another
  address than all before it. Then the deleted entries are gone and the table `od_fast_nodes` of the od is stale.
* The nodes of an od are pointers with `next` and `prev`, in memory of their own for each od.
* No allocation fails, and the locks do nothing (default build).
-/

namespace PyLean.DictSet.OdObj.Order

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- The objects. `atom` is an object of any other kind. A list or tuple is a chain of its items; `lst` is a list. -/
inductive Ob (κ : Type)
  | atom (a : κ) | none | notImpl | bool (b : Bool) | str (s : String)
  /-- An od or a dict by its address, the class `OrderedDict` or `dict`, `od.keys` bound, a `keys()` or `items()` view, an iterator. -/
  | od (i : Nat) | cls (isOd : Bool) | keysOf (i : Nat) | view (i : Nat) (items : Bool) | it (n : Nat)
  | nil | cons (a b : Ob κ) | lst (a : Ob κ)
  deriving DecidableEq

def Ob.ofList {κ : Type} : List (Ob κ) → Ob κ
  | [] => .nil
  | a :: l => .cons a (ofList l)
def Ob.toList {κ : Type} : Ob κ → List (Ob κ)
  | .cons a b => a :: b.toList
  | _ => []

/-- A tuple of two. -/
abbrev Ob.pair {κ : Type} (a b : Ob κ) : Ob κ := .cons a (.cons b .nil)

abbrev Entries (κ : Type) := List (Option (Ob κ × Int × Ob κ))

/-- The entries, the address of the keys object, and `dk_log2_size`. -/
structure DictS (κ : Type) where
  ents : Entries κ
  kid : Nat
  log2 : Nat

structure ObjS (κ : Type) where
  isOd : Bool
  f : OdF (Ob κ) Nat Nat
  d : DictS κ

/-- An iterator over the od `od`, or over the items `seq` that are left. -/
structure ItS (κ : Type) where
  it : It (Ob κ) := ⟨false, .none, 0, 0⟩
  kind : Kind := ⟨true, false, false⟩
  od : Nat := 0
  seq : Option (List (Ob κ)) := .none

/-- The heap: the ods and dicts by address, the iterators, and the next free address of each sort. -/
structure S (κ : Type) where
  obj : Nat → ObjS κ
  objs : Nat
  its : Nat → ItS κ
  nIts : Nat
  tmp : It (Ob κ)
  nodes : Nat
  kids : Nat

structure Cfg (κ : Type) where
  e : Ob κ → Ob κ → Bool
  h : Ob κ → Int
  same : Ob κ → Ob κ → Bool
  probe : Entries κ → Int → List Nat
  grow : DictS κ → Option Nat

structure Fine {κ : Type} (C : Cfg κ) : Prop where
  refl : ∀ a, C.e a a = true
  symm : ∀ a b, C.e a b = true → C.e b a = true
  trans : ∀ a b c, C.e a b = true → C.e b c = true → C.e a c = true
  agree : ∀ a b, C.e a b = true → C.h a = C.h b
  reach : ∀ (l : Entries κ) (i : Nat) (x : Ob κ × Int × Ob κ), l[i]? = some (some x) → i ∈ C.probe l x.2.1

section
variable {κ : Type} [DecidableEq κ]

abbrev M (κ : Type) := JM (S κ) (Ob κ)

def keysE (C : Cfg κ) : Keys (S κ) (Ob κ) := ⟨fun a b => pure (C.e a b), fun a => pure (C.h a)⟩

def modObj (i : Nat) (g : ObjS κ → ObjS κ) (s : S κ) : S κ := { s with obj := upd s.obj i (g (s.obj i)) }

/-- `_Py_dict_lookup` in the dict `i`. -/
def look (C : Cfg κ) (i : Nat) (k : Ob κ) (h : Int) : M κ (Option Nat) := fun s =>
  scan (keysE C) (s.obj i).d.ents k h (C.probe (s.obj i).d.ents h) s

def withEnts (i : Nat) (g : Entries κ → Entries κ) : S κ → S κ :=
  modObj i fun o => { o with d := { o.d with ents := g o.d.ents } }

/-- `_PyDict_SetItem_KnownHash_LockHeld`: a new value for an entry, or a new entry at the end. -/
def dictSetD (C : Cfg κ) (i : Nat) (k v : Ob κ) (h : Int) : M κ Unit := do
  match ← look C i k h with
  | some j => change (withEnts i fun l => l.modify j fun x => x.map fun (k, h, _) => (k, h, v))
  | none => match C.grow (← read fun s => (s.obj i).d) with
    | none => change (withEnts i fun l => l ++ [some (k, h, v)])
    | some n => change fun s => { modObj i (fun o => { o with
        d := ⟨(o.d.ents.filter (·.isSome)) ++ [some (k, h, v)], s.kids, n⟩ }) s with kids := s.kids + 1 }

def valD (i j : Nat) (s : S κ) : Option (Ob κ) := ((s.obj i).d.ents[j]?.join).map fun x => x.2.2

def getD (C : Cfg κ) (i : Nat) (k : Ob κ) : M κ (Option (Ob κ)) := do
  match ← look C i k (C.h k) with
  | none => pure none
  | some j => read (valD i j)

def usedD (l : Entries κ) : Nat := l.countP (·.isSome)

/-- `KeyError(key)`. -/
def keyErr (k : Option (Ob κ)) : Exn (Ob κ) := .obj (.cons (.str "KeyError") (k.getD .none))

/-- The od `i`; the iterator that is stepped is the `slot`th one. -/
def odW (C : Cfg κ) (i slot : Nat) : MW (S κ) (Ob κ) Nat Nat where
  ow := {
    keyError := keyErr
    lookup := look C i
    keys := fun s => (s.obj i).d.kid
    nentries := fun _ s => (s.obj i).d.ents.length
    getIndex := fun _ _ => raise .fuel
    fastAt := fun _ _ => none, first := fun _ => none, last := fun _ => none, next := fun _ _ => none, prev := fun _ _ => none
    key := fun _ _ => .none, hashOf := fun _ _ => 0, odState := fun _ => 0
    size := fun s => usedD (s.obj i).d.ents
    hash := fun k => pure (C.h k)
    clearNode := fun _ _ _ => raise .fuel
    dictPop := fun k h => do
      match ← look C i k h with
      | none => pure none
      | some j =>
        let v ← read (valD i j)
        change (withEnts i fun l => l.set j none)
        return v
    newRefNull := raise .fuel
    getItemRef := getD C i
    it := fun s => (s.its slot).it
    setIt := fun it s => { s with its := upd s.its slot { s.its slot with it := it } }
    resultFree := fun _ => false, recycle := fun a b => pure (.pair a b), newPair := fun a b => pure (.pair a b) }
  log2 := fun _ s => (s.obj i).d.log2
  od := fun s => (s.obj i).f
  setOd := fun f => modObj i fun o => { o with f := f }
  newTable := fun _ => pure ()
  newNode := fun s => (.ok s.nodes, { s with nodes := s.nodes + 1 })
  drop := fun _ s => s
  dictSet := dictSetD C i
  dictDel := fun k h => do
    match ← look C i k h with
    | none => raise (keyErr (some k))
    | some j => change (withEnts i fun l => l.set j none)
  chain := fun e _ => e
  getItemErr := getD C i
  dictClear := fun s => { modObj i (fun o => { o with d := ⟨[], s.kids, 0⟩ }) s with kids := s.kids + 1 }
  dictSizeof := fun _ => 0
  enter := id
  leave := id

/-! ### Objects -/

def zeroF : OdF (Ob κ) Nat Nat :=
  ⟨none, none, fun _ => none, fun _ => none, fun _ => .none, fun _ => 0, fun _ => none, 0, none, 0⟩
/-- `tp_alloc`: zeros. The dict has a keys object of its own here; the shared one of empty dicts, `Py_EMPTY_KEYS`, is not modelled. -/
def newObj (isOd : Bool) : M κ (Ob κ) := fun s =>
  (.ok (.od s.objs), { s with obj := upd s.obj s.objs ⟨isOd, zeroF, ⟨[], s.kids, 0⟩⟩, objs := s.objs + 1, kids := s.kids + 1 })
def newIt (x : ItS κ) : M κ (Ob κ) := fun s => (.ok (.it s.nIts), { s with its := upd s.its s.nIts x, nIts := s.nIts + 1 })
def addrOf : Ob κ → Nat | .od i => i | _ => 0
def isObj : Ob κ → Bool | .od _ => true | _ => false
/-- The iterator object for what `odictiter_new` made. -/
def ofNew (x : NewIter (Ob κ)) : M κ (Ob κ) := newIt { it := x.it, kind := x.kind, od := addrOf x.odict }
def live (l : Entries κ) : List (Ob κ × Ob κ) := l.filterMap fun x => x.map fun x => (x.1, x.2.2)
def pairs (l : List (Ob κ × Ob κ)) : List (Ob κ) := l.map fun p => .pair p.1 p.2

/-- `PyObject_RichCompareBool(a, b, Py_EQ)` of two values. -/
def sameV (C : Cfg κ) (a b : Ob κ) : Bool := decide (a = b) || C.same a b

/-- `dict_equal_lock_held(a, b)`, dictobject.c:4622-4681, from the entries `l` of `a` on. -/
def dictEq (C : Cfg κ) (j : Nat) : Entries κ → M κ Bool
  | [] => pure true
  | none :: t => dictEq C j t
  | some (k, h, x) :: t => do
    match ← look C j k h with
    | none => pure false
    | some n => match ← read (valD j n) with
      | none => pure false
      | some y => if sameV C x y then dictEq C j t else pure false

/-- All but iterators. -/
def world0 (C : Cfg κ) : OW (S κ) (Ob κ) Nat Nat where
  od o := odW C (addrOf o) 0
  none := .none
  notImpl := .notImpl
  bool := .bool
  str := .str
  tuple := .ofList
  list l := .lst (.ofList l)
  typeOf o s := .cls (isObj o && (s.obj (addrOf o)).isOd)
  typeName o _ := match o with | .cls true => "OrderedDict" | _ => "dict"
  isOd o s := isObj o && (s.obj (addrOf o)).isOd
  isOdExact o s := isObj o && (s.obj (addrOf o)).isOd
  isAnyDict o _ := isObj o
  isAnyDictExact o s := isObj o && !(s.obj (addrOf o)).isOd
  iter _ := raise .fuel
  next _ := raise .fuel
  getItem o k := match o with
    | .od i => do match ← getD C i k with
      | some v => pure v
      | none => raise (keyErr (some k))
    | _ => raise .fuel
  setItem o k v := match o with
    -- `fuel` is that of a resize, which walks over the nodes
    | .od i => fun s => setItemP (odW C i 0) (s.nodes + 2) k v s
    | _ => raise .fuel
  contains o k := match o with
    | .od i => do return (← look C i k (C.h k)).isSome
    | _ => raise .fuel
  optAttr o name := match o, name with
    | .od i, "keys" => return some (.keysOf i)
    | _, _ => pure none
  call0
    | .keysOf i => return .view i false
    | .cls b => newObj b
    | _ => raise .fuel
  call1 _ _ := raise .fuel
  meth0 o name := match o, name with
    | .od i, "items" => return .view i true
    | _, _ => raise .fuel
  dictItems
    | .od i => read fun s => .lst (.ofList (pairs (live (s.obj i).d.ents)))
    | _ => raise .fuel
  dictSize o s := usedD (s.obj (addrOf o)).d.ents
  dictCopy _ := raise .fuel
  dictCompare v w ne := match v, w with
    | .od i, .od j => fun s =>
      (do let r ← if usedD (s.obj i).d.ents = usedD (s.obj j).d.ents then dictEq C j (s.obj i).d.ents else pure false
          return .bool (r != ne) : M κ (Ob κ)) s
    | _, _ => raise .fuel
  eqBool a b := pure (decide (a = b) || C.e a b)
  repr _ := raise .fuel
  reprEnter _ := raise .fuel
  reprLeave _ s := s
  getState _ := return .none
  builtin _ := raise .fuel
  odType := .cls true
  alloc
    | .cls b => newObj b
    | _ => raise .fuel
  dictEmpty _ s := s
  isPlainDict o s := isObj o && !(s.obj (addrOf o)).isOd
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

/-- `iter(o)`. -/
def iterO (C : Cfg κ) : Ob κ → M κ (Ob κ)
  | .lst l => newIt { seq := some l.toList }
  | .nil => newIt { seq := some [] }
  | .cons a b => newIt { seq := some (a :: b.toList) }
  | .it n => pure (.it n)
  | .view i items => do
    match ← (if items then itemsIterP (world0 C) (some (.od i)) else keysIterP (world0 C) (some (.od i))) with
    | some x => ofNew x
    | none => raise .fuel
  | .od i => do ofNew (← odictIterP (world0 C) (.od i))
  | _ => raise .fuel

/-- The world in which the iterator `n` is stepped. -/
def itWorld (C : Cfg κ) (n : Nat) : OW (S κ) (Ob κ) Nat Nat := { world0 C with od := fun o => odW C (addrOf o) n }

/-- A step of the iterator `n`, whose fields are `x`. -/
def stepIt (C : Cfg κ) (n : Nat) (x : ItS κ) : Option (List (Ob κ)) → M κ (Option (Ob κ))
  | some l => fun s => (.ok l.head?, { s with its := upd s.its n { x with seq := some l.tail } })
  | none => fun s => iternextLockP (itWorld C n) (s.nodes + 2) (.od x.od) x.kind s

/-- `next(o)`. -/
def nextO (C : Cfg κ) : Ob κ → M κ (Option (Ob κ))
  | .it n => fun s => stepIt C n (s.its n) (s.its n).seq s
  | _ => raise .fuel

def world (C : Cfg κ) : OW (S κ) (Ob κ) Nat Nat := { world0 C with iter := iterO C, next := nextO C }

/-- `list(it)` for an iterator, at most `n` steps. -/
def toEnd (C : Cfg κ) (it : Ob κ) : Nat → M κ (List (Ob κ))
  | 0 => raise .fuel
  | n + 1 => do
    match ← (world C).next it with
    | none => pure []
    | some x => return x :: (← toEnd C it n)

end
end PyLean.DictSet.OdObj.Order
