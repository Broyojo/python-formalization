import PyLean.TypeObj.Model

/-!
The dict object as the model stores it: the entries in the payload, the hashes recorded at
insertion (`keyHashes`), and the index table (`Obj.table`, `DictTable.lean`). The lookup that
runs `__eq__` is `dictProbe` in `Protocol.lean`.
-/

namespace PyLean.TypeObj

/-- The hash of a str. CPython randomises it per process, so a str key's slot, and hence how
often a colliding key's `__eq__` runs, is not reproducible; theorems claim nothing about it and
the difftests use no str key among colliding hashes. This is FNV-1a over the code points, kept away from the small ints of ordinary code. -/
def strHash (t : String) : Int :=
  let h := t.toList.foldl (fun (acc : Nat) c => ((acc ^^^ c.toNat) * 1099511628211) % 2 ^ 64)
    14695981039346656037
  ((h % 2 ^ 61 : Nat) : Int) + 2 ^ 61

/-- The entries of the dict at `a`. -/
def dictEntries (w : World) (a : Addr) : List (Val × Val) :=
  match (w.objAt a).body with
  | .dict es | .frozen es => es
  | _ => []

/-- The entries of a dict object. -/
def objEntries (o : Obj) : List (Val × Val) :=
  match o.body with
  | .dict es | .frozen es => es
  | _ => []

/-- `me_hash` of key `k` of the dict object `o`. A key with no record was stored by a C path of
the model, and is an exact str. -/
def objStoredHash (o : Obj) (k : Val) : Int :=
  match o.keyHashes.find? (·.1.is k), k with
  | some (_, h), _ => h
  | none, .str t => strHash t
  | none, _ => 0

/-- `me_hash` of key `k` of the dict at `a`. -/
def storedHash (w : World) (a : Addr) (k : Val) : Int := objStoredHash (w.objAt a) k

/-- `PyUnicode_CheckExact(key)`: exact strs are the `.str` values. -/
def isExactStr : Val → Bool
  | .str _ => true
  | _ => false

/-- The hashes (as `size_t`) of the live entries of `o`, in entry order. -/
def objLiveHashes (o : Obj) : List Nat := (objEntries o).map fun e => hashBits (objStoredHash o e.1)

/-- The index table of the dict object `o`: the one a dict operation of the model stored, or, for
a dict the model built from a list of entries, the table of `PyDict_New()` with the entries
inserted in that order. A stored table always has one live entry per payload pair; one that did
not would be read as the built one. -/
def objTable (o : Obj) : DictKeys :=
  let built := freshTable ((objEntries o).map fun e => (hashBits (objStoredHash o e.1), isExactStr e.1))
  match o.table with
  | some t => if t.used == (objEntries o).length then t else built
  | none => built

/-- `mp->ma_keys` of the dict at `a`. -/
def dictKeysOf (w : World) (a : Addr) : DictKeys := objTable (w.objAt a)

/-- A new key `k` with value `v` stored in the dict object `o` with entries `es` by a C path of
the model that compares keys by identity (instance and module namespaces, `dictSetEntry`): the
pair goes at the end and takes a slot in the table (`insertNew`). -/
def objDictAppend (o : Obj) (es : List (Val × Val)) (k v : Val) : Obj :=
  { o with body := .dict (es ++ [(k, v)]),
           table := some ((objTable o).insertNew (objLiveHashes o) (hashBits (objStoredHash o k))
             (isExactStr k)) }

/-- `PyDict_DelItem(d, k)` on such a dict: the first entry that is `k` goes, and its slot becomes
`DKIX_DUMMY` (`DictKeys.delete`). -/
def objDictDelStr (o : Obj) (es : List (Val × Val)) (k : Val) : Obj :=
  match es.findIdx? (·.1.is k) with
  | none => o
  | some j =>
    let t := objTable o
    let t' := match t.entryOfPos j with
      | some ix => t.delete (hashBits (objStoredHash o k)) ix
      | none => none
    { o with body := .dict (es.eraseIdx j), table := t' }

end PyLean.TypeObj
