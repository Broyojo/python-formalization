import PyLean.CoreLibs.Blt.Base

/-!
Python/hamt.c, CPython 3.15.2: the trie of contextvars, its nodes and what is done with them, as it is written.

A node is a value: C fills a node before it hands it out and never writes to it afterwards, so a node that is shared by two trees is the
same value in both. Where the code asks whether it got the very node back that it gave (`sub_node == val_or_node`), the functions here answer
`none` for "the same node, with a new reference" and `some n` for a new one. A step gets the state of the outside and gives an answer or
an exception and a new state.
-/

namespace PyLean.CoreLibs.Hamt

open PyLean.CoreLibs.Blt (Op Exc Res up)

variable {O E S α β : Type}

/-- A piece of the program: the state, then the result and the state behind it. -/
def M (E S α : Type) := S → Res E S α
instance : Monad (M E S) where
  pure a := fun s => (.ok a, s)
  bind p k := fun s => match p s with | (.ok a, s) => k a s | (.error e, s) => (.error e, s)
/-- A step of the outside -/
def ask (f : Op E S α) : M E S α := fun s => up (f s)
/-- What CPython never does: the program would read outside of an array, or shift by 32 bits or more. The laws show that it is not reached. -/
def never : M E S α := fun s => (.error (.new "NOT REACHED" ""), s)

/-- What the tree asks its keys: PyObject_Hash(), whose answer is never -1, and `a == b` with its truth value -/
structure Keys (O E S : Type) where
  hash : O → Op E S Int
  eq : O → O → Op E S Bool

abbrev H32 := BitVec 32
/-- An int32_t that is made of a Py_hash_t: the two halves with XOR, and -2 for -1 (hamt.c:421-425) -/
def fold32 (h : Int) : H32 :=
  let xored := BitVec.ofInt 32 h ^^^ BitVec.ofInt 32 (h >>> 32)
  if xored = -1#32 then -2#32 else xored
/-- hamt_hash() (:395-427) -/
def hash_ (N : Keys O E S) (o : O) : M E S H32 := do let h ← ask (N.hash o); return fold32 h
/-- hamt_mask() (:430-433) -/
def mask_ (hash : H32) (shift : Nat) : Nat := ((hash >>> shift) &&& 0x01f#32).toNat
/-- hamt_bitpos() (:436-439) -/
def bitpos_ (hash : H32) (shift : Nat) : H32 := 1#32 <<< mask_ hash shift
/-- _Py_popcount32(): the number of the bits that are set -/
def popcount (x : H32) : Nat := ((List.range 32).filter fun i => x.getLsbD i).length
/-- hamt_bitindex() (:442-445) -/
def bitindex_ (bitmap bit : H32) : Nat := popcount (bitmap &&& (bit - 1#32))
/-- PyObject_RichCompareBool(a, b, Py_EQ) -/
def same_ (N : Keys O E S) [DecidableEq O] (a b : O) : M E S Bool := if a = b then return true else ask (N.eq a b)

/-- The three kinds of nodes. b_array of a bitmap node has a key and its value, or NULL and another node, for each bit that is set. -/
inductive Node (O : Type) where
  | bitmap (b_bitmap : H32) (b_array : List ((O × O) ⊕ Node O))
  | array (a_count : Int) (a_array : List (Option (Node O)))
  | collision (c_hash : H32) (c_array : List (O × O))
abbrev Slot (O : Type) := (O × O) ⊕ Node O
/-- The size that `HAMT_ARRAY_NODE_SIZE` names -/
def arraySize : Nat := 32

/-- hamt_node_bitmap_new(0): the empty node, of which there is one -/
def emptyNode : Node O := .bitmap 0#32 []
/-- hamt_node_bitmap_count() (:529-532) and hamt_node_collision_count() (:1376-1379), Py_SIZE(node) / 2 -/
def bitmapCount_ (slots : List (Slot O)) : Nat := (2 * slots.length) / 2
def collisionCount_ (l : List (O × O)) : Nat := (2 * l.length) / 2
/-- hamt_node_bitmap_clone_without() (:556-583) -/
def cloneWithout_ (bm : H32) (slots : List (Slot O)) (bit : H32) : Node O :=
  .bitmap (bm &&& ~~~bit) (slots.take (bitindex_ bm bit) ++ slots.drop (bitindex_ bm bit + 1))

/-- What an assoc function gives: the node, `none` for self, and added_leaf -/
abbrev AsV (O : Type) := Option (Node O) × Bool
/-- hamt_node_assoc(node, shift, hash, key, val, &added_leaf) -/
abbrev AsF (E S O : Type) := Node O → Nat → H32 → O → O → Bool → M E S (AsV O)
def got (n : Node O) (r : Option (Node O)) : Node O := r.getD n

/-- hamt_node_new_bitmap_or_collision() (:586-641); rec is hamt_node_assoc(). -/
def newBitmapOrCollision_ (N : Keys O E S) (rec : AsF E S O) (shift : Nat) (key1 val1 : O) (key2_hash : H32) (key2 val2 : O) : M E S (Node O) := do
  let key1_hash ← hash_ N key1
  if key1_hash = key2_hash then return .collision key1_hash [(key1, val1), (key2, val2)]
  else do
    let (r, added) ← rec emptyNode shift key1_hash key1 val1 false
    let n2 := got emptyNode r
    let (r, _) ← rec n2 shift key2_hash key2 val2 added
    return got n2 r

/-- The loop of hamt_node_bitmap_assoc() that copies the pairs of a bitmap node to an array node (:811-841): i goes from 0 to 31, and b_array is read from the front. -/
def grow_ (N : Keys O E S) (rec : AsF E S O) (shift : Nat) (bm : H32) (jdx : Nat) (new : Node O) : List Nat → List (Slot O) → Bool → M E S (List (Option (Node O)) × Bool)
  | [], _, added => return ([], added)
  | i :: is, slots, added =>
    if bm.getLsbD i = true then match slots with
      | [] => never
      | .inr n :: slots => do let (l, added) ← grow_ N rec shift bm jdx new is slots added; return (some n :: l, added)
      | .inl (k, v) :: slots => do
        let rehash ← hash_ N k
        let (r, added) ← rec emptyNode shift rehash k v added
        let (l, added) ← grow_ N rec shift bm jdx new is slots added
        return (some (got emptyNode r) :: l, added)
    else do let (l, added) ← grow_ N rec shift bm jdx new is slots added; return ((if i = jdx then some new else none) :: l, added)

/-- hamt_node_bitmap_assoc() (:644-902); rec is hamt_node_assoc(). -/
def bitmapAssoc_ (N : Keys O E S) [DecidableEq O] (rec : AsF E S O) (bm : H32) (slots : List (Slot O)) (shift : Nat) (hash : H32) (key val : O) (added : Bool) : M E S (AsV O) :=
  if bm &&& bitpos_ hash shift ≠ 0#32 then match slots[bitindex_ bm (bitpos_ hash shift)]? with
    | none => never
    | some (.inr sub) => do
      let (r, added) ← rec sub (shift + 5) hash key val added
      match r with
      | none => return (none, added)
      | some sub => return (some (.bitmap bm (slots.set (bitindex_ bm (bitpos_ hash shift)) (.inr sub))), added)
    | some (.inl (k, v)) => do
      let eq ← same_ N key k
      if eq = true then
        if val = v then return (none, added)
        else return (some (.bitmap bm (slots.set (bitindex_ bm (bitpos_ hash shift)) (.inl (k, val)))), added)
      else do
        let sub ← newBitmapOrCollision_ N rec (shift + 5) k v hash key val
        return (some (.bitmap bm (slots.set (bitindex_ bm (bitpos_ hash shift)) (.inr sub))), true)
  else
    if popcount bm ≥ 16 then do
      let (r, added) ← rec emptyNode (shift + 5) hash key val added
      let (l, added) ← grow_ N rec (shift + 5) bm (mask_ hash shift) (got emptyNode r) (List.range arraySize) slots added
      return (some (.array (popcount bm + 1) l), added)
    else return (some (.bitmap (bm ||| bitpos_ hash shift) (slots.take (bitindex_ bm (bitpos_ hash shift)) ++ .inl (key, val) :: slots.drop (bitindex_ bm (bitpos_ hash shift)))), true)

/-- hamt_node_collision_find_index() (:1245-1269): the place of the pair, `none` for F_NOT_FOUND -/
def findIndex_ (N : Keys O E S) [DecidableEq O] (key : O) : List (O × O) → Nat → M E S (Option Nat)
  | [], _ => return none
  | (el, _) :: l, i => do
    let cmp ← same_ N key el
    if cmp = true then return some i else findIndex_ N key l (i + 1)
/-- hamt_node_collision_assoc() (:1272-1373) -/
def collisionAssoc_ (N : Keys O E S) [DecidableEq O] (rec : AsF E S O) (c_hash : H32) (l : List (O × O)) (shift : Nat) (hash : H32) (key val : O) (added : Bool) : M E S (AsV O) :=
  if hash = c_hash then do
    match ← findIndex_ N key l 0 with
    | none => return (some (.collision c_hash (l ++ [(key, val)])), true)
    | some i => match l[i]? with
      | none => never
      | some (k, v) => if v = val then return (none, added) else return (some (.collision c_hash (l.set i (k, val))), added)
  else do
    let new := [(.inr (.collision c_hash l) : Slot O)]
    let (r, added) ← bitmapAssoc_ N rec (bitpos_ c_hash shift) new shift hash key val added
    return (some (got (.bitmap (bitpos_ c_hash shift) new) r), added)
/-- hamt_node_array_assoc() (:1608-1688). `child_node == self` compares the child with the array node and not with the old child, so it is never true: an array node is always made anew. -/
def arrayAssoc_ (N : Keys O E S) [DecidableEq O] (rec : AsF E S O) (count : Int) (l : List (Option (Node O))) (shift : Nat) (hash : H32) (key val : O) (added : Bool) : M E S (AsV O) :=
  match l[mask_ hash shift]? with
  | none => never
  | some none => do
    let (r, added) ← bitmapAssoc_ N rec 0#32 [] (shift + 5) hash key val added
    return (some (.array (count + 1) (l.set (mask_ hash shift) (some (got emptyNode r)))), added)
  | some (some node) => do
    let (r, added) ← rec node (shift + 5) hash key val added
    return (some (.array count (l.set (mask_ hash shift) (some (got node r)))), added)
/-- hamt_node_assoc() (:1937-1968). The number bounds the depth. -/
def nodeAssoc (N : Keys O E S) [DecidableEq O] : Nat → AsF E S O
  | 0, _, _, _, _, _, _ => never
  | n + 1, .bitmap bm slots, shift, hash, key, val, added => if 32 ≤ shift then never else bitmapAssoc_ N (nodeAssoc N n) bm slots shift hash key val added
  | n + 1, .array count l, shift, hash, key, val, added => if 32 ≤ shift then never else arrayAssoc_ N (nodeAssoc N n) count l shift hash key val added
  | n + 1, .collision c_hash l, shift, hash, key, val, added => collisionAssoc_ N (nodeAssoc N n) c_hash l shift hash key val added

/-- hamt_without_t without W_ERROR, which is an exception -/
inductive Wo (O : Type) | notFound | empty | new (n : Node O)
abbrev WoF (E S O : Type) := Node O → Nat → H32 → O → M E S (Wo O)
/-- `IS_BITMAP_NODE(n) && count == 1 && b_array[0] != NULL`: the pair of a bitmap node with one pair -/
def single : Node O → Option (O × O)
  | .bitmap _ [.inl p] => some p
  | _ => none
/-- A child as it goes into a bitmap node: a bitmap node with one pair is merged into it. -/
def inlined (n : Node O) : Slot O := match single n with | some p => .inl p | none => .inr n
/-- hamt_node_bitmap_without() (:905-1041); rec is hamt_node_without(). Py_UNREACHABLE() for W_EMPTY is `never`. -/
def bitmapWithout_ (N : Keys O E S) [DecidableEq O] (rec : WoF E S O) (bm : H32) (slots : List (Slot O)) (shift : Nat) (hash : H32) (key : O) : M E S (Wo O) :=
  if bm &&& bitpos_ hash shift = 0#32 then return .notFound
  else
    match slots[bitindex_ bm (bitpos_ hash shift)]? with
    | none => never
    | some (.inr sub) => do
      match ← rec sub (shift + 5) hash key with
      | .empty => never
      | .new sub => return .new (.bitmap bm (slots.set (bitindex_ bm (bitpos_ hash shift)) (inlined sub)))
      | .notFound => return .notFound
    | some (.inl (k, _)) => do
      let cmp ← same_ N k key
      if cmp = true then
        if bitmapCount_ slots = 1 then return .empty else return .new (cloneWithout_ bm slots (bitpos_ hash shift))
      else return .notFound
/-- hamt_node_collision_without() (:1382-1467) -/
def collisionWithout_ (N : Keys O E S) [DecidableEq O] (c_hash : H32) (l : List (O × O)) (shift : Nat) (hash : H32) (key : O) : M E S (Wo O) :=
  if hash ≠ c_hash then return .notFound
  else do
    match ← findIndex_ N key l 0 with
    | none => return .notFound
    | some i =>
      if collisionCount_ l - 1 = 0 then return .empty
      else if collisionCount_ l - 1 = 1 then match l[if i = 0 then 1 else 0]? with
        | none => never
        | some p => return .new (.bitmap (bitpos_ hash shift) [.inl p])
      else return .new (.collision c_hash (l.take i ++ l.drop (i + 1)))
/-- The loop of hamt_node_array_without() that makes a bitmap node (:1771-1834): the bits, and what goes into b_array -/
def shrink (idx : Nat) : Nat → List (Option (Node O)) → H32 × List (Slot O)
  | _, [] => (0#32, [])
  | i, none :: l => shrink idx (i + 1) l
  | i, some n :: l => if i = idx then shrink idx (i + 1) l else ((1#32 <<< i) ||| (shrink idx (i + 1) l).1, inlined n :: (shrink idx (i + 1) l).2)
/-- hamt_node_array_without() (:1691-1842) -/
def arrayWithout_ (rec : WoF E S O) (count : Int) (l : List (Option (Node O))) (shift : Nat) (hash : H32) (key : O) : M E S (Wo O) :=
  match l[mask_ hash shift]? with
  | none => never
  | some none => return .notFound
  | some (some node) => do
    match ← rec node (shift + 5) hash key with
    | .notFound => return .notFound
    | .new sub => return .new (.array count (l.set (mask_ hash shift) (some sub)))
    | .empty =>
      if count - 1 = 0 then return .empty
      else if count - 1 ≥ 16 then return .new (.array (count - 1) (l.set (mask_ hash shift) none))
      else return .new (.bitmap (shrink (mask_ hash shift) 0 l).1 (shrink (mask_ hash shift) 0 l).2)
/-- hamt_node_without() (:1971-1995) -/
def nodeWithout (N : Keys O E S) [DecidableEq O] : Nat → WoF E S O
  | 0, _, _, _, _ => never
  | n + 1, .bitmap bm slots, shift, hash, key => if 32 ≤ shift then never else bitmapWithout_ N (nodeWithout N n) bm slots shift hash key
  | n + 1, .array count l, shift, hash, key => if 32 ≤ shift then never else arrayWithout_ (nodeWithout N n) count l shift hash key
  | _ + 1, .collision c_hash l, shift, hash, key => collisionWithout_ N c_hash l shift hash key

/-- hamt_find_t without F_ERROR, which is an exception: `none` is F_NOT_FOUND. -/
abbrev FiF (E S O : Type) := Node O → Nat → H32 → O → M E S (Option O)
/-- hamt_node_bitmap_find() (:1044-1092) -/
def bitmapFind_ (N : Keys O E S) [DecidableEq O] (rec : FiF E S O) (bm : H32) (slots : List (Slot O)) (shift : Nat) (hash : H32) (key : O) : M E S (Option O) :=
  if bm &&& bitpos_ hash shift = 0#32 then return none
  else match slots[bitindex_ bm (bitpos_ hash shift)]? with
    | none => never
    | some (.inr sub) => rec sub (shift + 5) hash key
    | some (.inl (k, v)) => do let eq ← same_ N key k; if eq = true then return some v else return none
/-- hamt_node_collision_find() (:1470-1493) -/
def collisionFind_ (N : Keys O E S) [DecidableEq O] (l : List (O × O)) (key : O) : M E S (Option O) := do
  match ← findIndex_ N key l 0 with
  | none => return none
  | some i => match l[i]? with | none => never | some (_, v) => return some v
/-- hamt_node_array_find() (:1845-1862) -/
def arrayFind_ (rec : FiF E S O) (l : List (Option (Node O))) (shift : Nat) (hash : H32) (key : O) : M E S (Option O) :=
  match l[mask_ hash shift]? with
  | none => never
  | some none => return none
  | some (some node) => rec node (shift + 5) hash key
/-- hamt_node_find() (:1998-2033) -/
def nodeFind (N : Keys O E S) [DecidableEq O] : Nat → FiF E S O
  | 0, _, _, _, _ => never
  | n + 1, .bitmap bm slots, shift, hash, key => if 32 ≤ shift then never else bitmapFind_ N (nodeFind N n) bm slots shift hash key
  | n + 1, .array _ l, shift, hash, key => if 32 ≤ shift then never else arrayFind_ (nodeFind N n) l shift hash key
  | _ + 1, .collision _ l, _, _, key => collisionFind_ N l key

/-- The number of levels of a tree (_Py_HAMT_MAX_TREE_DEPTH) -/
def maxDepth : Nat := 8

mutual
/-- The pairs of a tree, from the left to the right -/
def Node.pairs : Node O → List (O × O)
  | .bitmap _ slots => slotPairs slots
  | .array _ l => kidPairs l
  | .collision _ l => l
def slotPairs : List ((O × O) ⊕ Node O) → List (O × O)
  | [] => []
  | .inl p :: l => p :: slotPairs l
  | .inr n :: l => n.pairs ++ slotPairs l
def kidPairs : List (Option (Node O)) → List (O × O)
  | [] => []
  | none :: l => kidPairs l
  | some n :: l => n.pairs ++ kidPairs l
end
end PyLean.CoreLibs.Hamt
