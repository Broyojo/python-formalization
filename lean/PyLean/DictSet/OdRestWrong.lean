import PyLean.DictSet.OdRun
import PyLean.JsonMod.AnyTape

/-! Wrong functions for the statements of OdUpdate.lean, OdMeth.lean and OdViews.lean, each refuted by the statement of the function
it is a wrong version of, in the world of OdRun.lean. -/

namespace PyLean.DictSet.OdObj.Run

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise)

/-! ### The example: keys 0 and 1 have one hash -/

abbrev W : OW S Ob Nat Nat := world 112 32 2
abbrev w (i : Nat) : MW S Ob Nat Nat := W.od (.od i)
/-- The world whose locks are in the log. -/
def lock (what : String) (s : S) : S := { s with log := s.log ++ [(what, .none, .none)] }
def L : OW S Ob Nat Nat := { W with
  od := fun o => { W.od o with enter := lock "enter", leave := lock "leave" }
  enter2 := fun _ _ => lock "enter", leave2 := lock "leave", enterIt := lock "enter", leaveIt := lock "leave" }

def fill (i : Nat) (ks : List Nat) (s : S) : S := ks.foldl (fun s k => (setItemP (w i) 30 (.key k) (.val (100 + k)) s).2) s
/-- 0: `OrderedDict` of the keys 0, 1, 2; 1: the same of the class with loud methods; 2: `OrderedDict` of 2, 1, 0; 3: one of key 0;
4: a `dict` with key 1. The iterables: 0 is `[(k3, 7), (k0, 8)]`, 1 `[(k3, 7), (k0,)]`, 2 and 3 the pairs, 4 a triple, 5 one
item, 6 `[k3, k0]`, 7 `[(k3, 7, 7)]`. -/
def s0 : S :=
  let s : S := {
    hash := [0, 0, 1, 2], cls := [0, 1, 2, 3], muted := true,
    seqs := [[.sq 2, .sq 3], [.sq 2, .sq 5], [.key 3, .val 7], [.key 0, .val 8], [.key 3, .val 7, .val 7], [.key 0], [.key 3, .key 0], [.sq 4]],
    ods := [⟨0, zeroF, {}⟩, ⟨2, zeroF, {}⟩, ⟨0, zeroF, {}⟩, ⟨0, zeroF, {}⟩, ⟨9, zeroF, {}⟩],
    its := [⟨⟨true, some (.key 0), 3, 3⟩, ⟨true, true, false⟩, 0, .none, .none⟩] }
  let s := fill 3 [0] (fill 2 [2, 1, 0] (fill 1 [0, 1, 2] (fill 0 [0, 1, 2] s)))
  { (dictSetD 4 (.key 1) (.val 5) 0 s).2 with muted := false }
/-- The `n`th call raises. -/
def at' (n : Nat) (s : S := s0) : S := { s with acts := .replicate n false ++ [true] }

def keysOf (f : OdF Ob Nat Nat) : Nat → Option Nat → List Ob
  | 0, _ => []
  | _, .none => []
  | n + 1, some x => f.key x :: keysOf f n (f.next x)
/-- What can be compared of an od: its class, list and entries, the size of its table, `od_state`. -/
structure SeenOd where
  cls : Nat
  list : List Ob
  ents : List (Option (Ob × Int × Ob))
  fastSize : Nat
  state : Nat
  deriving DecidableEq
def seenOd (cls : Nat) (f : OdF Ob Nat Nat) (d : DictS) : SeenOd := ⟨cls, keysOf f 9 f.first, d.ents, f.fastSize, f.state⟩
/-- What can be compared: the outcome, the log, the ods, the iterators, and whose `repr` runs. -/
structure Seen (α : Type) where
  out : Except (Exn Ob) α
  log : List (String × Ob × Ob)
  ods : List SeenOd
  its : List (It Ob)
  running : List Ob
  deriving DecidableEq
def seen {α : Type} (r : Out S Ob α) : Seen α := ⟨r.1, r.2.log, r.2.ods.map fun o => seenOd o.cls o.f o.d, r.2.its.map (·.it), r.2.running⟩

/-- `R` does not fulfil a statement whose only outcome is `X`. -/
theorem refute {α : Type} {P : Prop} {R X : Out S Ob α} (e : P ↔ R = X) (d : seen R ≠ seen X) : ¬P := fun h => d (congrArg seen (e.1 h))

/-! For the statements that take the laws of the fields of an od (`Mem`): one od whose list and table are a field of the state. -/

structure T where
  s : S
  f : OdF Ob Nat Nat := zeroF
def up {α : Type} (m : M α) : JM T Ob α := fun t => let (r, s) := m t.s; (r, { t with s })
def upC (f : S → S) (t : T) : T := { t with s := f t.s }
/-- The od with the dict of od 0; the locks are in the log. -/
def one : MW T Ob Nat Nat :=
  let W := odW 0 0 112 32
  { ow := {
      keyError := W.ow.keyError, lookup := fun k h => up (W.ow.lookup k h), keys := fun t => W.ow.keys t.s
      nentries := fun k t => W.ow.nentries k t.s, getIndex := fun _ _ => raise .fuel
      fastAt := fun _ _ => none, first := fun _ => none, last := fun _ => none, next := fun _ _ => none, prev := fun _ _ => none
      key := fun _ _ => .none, hashOf := fun _ _ => 0, odState := fun _ => 0, size := fun t => W.ow.size t.s
      hash := fun k => up (W.ow.hash k), clearNode := fun _ _ _ => raise .fuel, dictPop := fun k h => up (W.ow.dictPop k h)
      newRefNull := raise .fuel, getItemRef := fun k => up (W.ow.getItemRef k), it := fun t => W.ow.it t.s
      setIt := fun i => upC (W.ow.setIt i), resultFree := fun _ => false
      recycle := fun _ _ => raise .fuel, newPair := fun _ _ => raise .fuel }
    log2 := fun k t => W.log2 k t.s, od := (·.f), setOd := fun f t => { t with f }, newTable := fun _ => pure (), newNode := up W.newNode
    drop := fun _ t => t, dictSet := fun k v h => up (W.dictSet k v h), dictDel := fun k h => up (W.dictDel k h), chain := W.chain
    getItemErr := fun k => up (W.getItemErr k), dictClear := upC W.dictClear, dictSizeof := fun t => W.dictSizeof t.s
    enter := upC (lock "enter"), leave := upC (lock "leave") }
theorem one_mem : Mem one.toNodeW := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
/-- `clear` and `move_to_end` use of other objects only the od and `None`. -/
def oneO : OW T Ob Nat Nat := {
  od := fun _ => one, none := .none, notImpl := .notImpl, bool := .bool, str := .str, tuple := .ofList, list := fun l => .lst (.ofList l)
  typeOf := fun _ _ => .cls 0, typeName := fun _ _ => "", isOd := fun _ _ => true, isOdExact := fun _ _ => true
  isAnyDict := fun _ _ => true, isAnyDictExact := fun _ _ => false, iter := fun _ => raise .fuel, next := fun _ => raise .fuel
  getItem := fun _ _ => raise .fuel, setItem := fun _ _ _ => raise .fuel, contains := fun _ _ => raise .fuel
  optAttr := fun _ _ => raise .fuel, call0 := fun _ => raise .fuel, call1 := fun _ _ => raise .fuel, meth0 := fun _ _ => raise .fuel
  dictItems := fun _ => raise .fuel, dictSize := fun _ _ => 0, dictCopy := fun _ => raise .fuel, dictCompare := fun _ _ _ => raise .fuel
  eqBool := fun _ _ => raise .fuel, repr := fun _ => raise .fuel, reprEnter := fun _ => raise .fuel, reprLeave := fun _ => id
  getState := fun _ => raise .fuel, builtin := fun _ => raise .fuel, odType := .cls 0, alloc := fun _ => raise .fuel
  dictEmpty := fun _ => id, isPlainDict := fun _ _ => false, fromKeysDict := fun _ _ _ _ => raise .fuel, enter2 := fun _ _ => id
  leave2 := id, gcNew := raise .fuel, tpName := fun _ _ => "", enterIt := id, leaveIt := id, tmp := fun t => t.s.tmp
  setTmp := fun _ => id, isStop := fun _ => false }
/-- The od of the keys 0, 1, 2. -/
def t0 : T :=
  let t : T := { s := { hash := [0, 0, 1, 2], cls := [0, 1, 2, 3], muted := true, seqs := [], ods := [⟨0, zeroF, {}⟩] } }
  let t := [0, 1, 2].foldl (fun t k => (setItemP one 30 (.key k) (.val (100 + k)) t).2) t
  { t with s := { t.s with muted := false, log := [] } }
def seenT {α : Type} (r : Out T Ob α) : Seen α × SeenOd := (seen (r.1, r.2.s), seenOd 0 r.2.f {})
theorem refuteT {α : Type} {P : Prop} {R X : Out T Ob α} (e : P ↔ R = X) (d : seenT R ≠ seenT X) : ¬P := fun h => d (congrArg seenT (e.1 h))

section
variable {σ O N K : Type} [DecidableEq O] [DecidableEq N] [DecidableEq K]

/-! ### Setting and deleting -/

/-- The item stays though its node could not be made; the exception of the deletion is lost; a new key goes to the front. -/
def skW1 (W : MW σ O N K) (n : Nat) (k v : O) (h : Int) : JM σ O Unit := do W.dictSet k v h; addNewP W.toNodeW n k h
def skW2 (W : MW σ O N K) (n : Nat) (k v : O) (h : Int) : JM σ O Unit := setKnownP { W with chain := fun _ e => e } n k v h
def skW3 (W : MW σ O N K) (n : Nat) (k v : O) (h : Int) : JM σ O Unit := do addNewP W.toNodeW n k h; W.dictSet k v h
/-- `hash` twice; an exception of `hash` lost; 0 for the hash. -/
def siW1 (W : MW σ O N K) (n : Nat) (k v : O) : JM σ O Unit := do let _ ← W.ow.hash k; setItemLockedP W n k v
def siW2 (W : MW σ O N K) (n : Nat) (k v : O) : JM σ O Unit := fun s => match setItemLockedP W n k v s with
  | (.error _, s) => (.ok (), s)
  | r => r
def siW3 (W : MW σ O N K) (n : Nat) (k v : O) : JM σ O Unit := do let _ ← W.ow.hash k; setKnownP W n k v 0
/-- No lock; the lock not given back after an exception; the exception lost. -/
def slW1 (W : MW σ O N K) (n : Nat) (k v : O) : JM σ O Unit := setItemLockedP W n k v
def slW2 (W : MW σ O N K) (n : Nat) (k v : O) : JM σ O Unit := do
  change W.enter
  setItemLockedP W n k v
  change W.leave
def slW3 (W : MW σ O N K) (n : Nat) (k v : O) : JM σ O Unit := critical W.enter W.leave (siW2 W n k v)
/-- The dict first; no error for a key that is not there; the node stays. -/
def dlW1 (W : MW σ O N K) (n : Nat) (k : O) : JM σ O Unit := do
  let h ← W.ow.hash k
  W.dictDel k h
  clearNodeP W.toNodeW n none k h
def dlW2 (W : MW σ O N K) (n : Nat) (k : O) : JM σ O Unit := do
  let h ← W.ow.hash k
  clearNodeP W.toNodeW n none k h
  let _ ← W.ow.dictPop k h
def dlW3 (W : MW σ O N K) (_ : Nat) (k : O) : JM σ O Unit := do let h ← W.ow.hash k; W.dictDel k h
/-- The same three for `del`, the last with no error for a key that is not there. -/
def diW1 (W : MW σ O N K) (n : Nat) (k : O) : JM σ O Unit := delItemLockedP W n k
def diW2 (W : MW σ O N K) (n : Nat) (k : O) : JM σ O Unit := do change W.enter; delItemLockedP W n k; change W.leave
def diW3 (W : MW σ O N K) (n : Nat) (k : O) : JM σ O Unit := critical W.enter W.leave (dlW2 W n k)
/-- Always deletes; `del` does nothing; no lock. -/
def asW1 (W : MW σ O N K) (n : Nat) (v : O) (_ : Option O) : JM σ O Unit := delItemP W n v
def asW2 (W : MW σ O N K) (n : Nat) (v : O) (w : Option O) : JM σ O Unit := match w with | some x => setItemP W n v x | none => pure ()
def asW3 (W : MW σ O N K) (n : Nat) (v : O) (w : Option O) : JM σ O Unit := assSubP { W with enter := id, leave := id } n v w
/-- The C path for a subclass too; the default is not set; always the default. -/
def sdW1 (H : OW σ O N K) (n : Nat) (o k d : O) : JM σ O O := setdefaultP { H with isOdExact := fun _ _ => true } n o k d
def sdW2 (H : OW σ O N K) (_ : Nat) (o k d : O) : JM σ O O := do return ((← (H.od o).getItemErr k).getD d)
def sdW3 (H : OW σ O N K) (n : Nat) (o k d : O) : JM σ O O := do let _ ← setdefaultP H n o k d; return d
/-- `hash` twice; the default not looked at; a missing key is `None` for no default. -/
def poW1 (W : MW σ O N K) (n : Nat) (k : O) (d : Option O) : JM σ O O := do let _ ← W.ow.hash k; popP W n k d
def poW2 (W : MW σ O N K) (n : Nat) (k : O) (_ : Option O) : JM σ O O := popP W n k none
def poW3 (W : MW σ O N K) (n : Nat) (k : O) (d : Option O) : JM σ O O := popP W n k (some (d.getD k))
/-- Only the list; only the dict; the od itself is the result. -/
def clW1 (H : OW σ O N K) (n : Nat) (o : O) : JM σ O O := do clearNodesP (H.od o).toNodeW n; return H.none
def clW2 (H : OW σ O N K) (_ : Nat) (o : O) : JM σ O O := do change (H.od o).dictClear; return H.none
def clW3 (H : OW σ O N K) (n : Nat) (o : O) : JM σ O O := do let _ ← clearP H n o; return o
/-- A `dict`; two objects; an object that is not returned. -/
def noW1 (H : OW σ O N K) (type : O) : JM σ O O := newOdP { H with odType := type }
def noW2 (H : OW σ O N K) : JM σ O O := do let _ ← newOdP H; newOdP H
def noW3 (H : OW σ O N K) : JM σ O O := do let _ ← newOdP H; return H.none
/-- Always an exact `OrderedDict`; the methods for an exact one too; `hash` called for each key. -/
def coW1 (H : OW σ O N K) (n : Nat) (o : O) : JM σ O O := copyP { H with isOdExact := fun _ _ => true } n o
def coW2 (H : OW σ O N K) (n : Nat) (o : O) : JM σ O O := copyP { H with isOdExact := fun _ _ => false } n o
def coW3 (H : OW σ O N K) (n : Nat) (o : O) : JM σ O O := do
  let new ← newOdP H
  updateArgP H n new o
  return new
/-- Always to the end; `hash` first; no error for a key that is not there; a node at the end is taken out and put back. -/
def mvW1 (H : OW σ O N K) (n : Nat) (o k : O) (_ : Bool) : JM σ O O := moveP H n o k true
def mvW2 (H : OW σ O N K) (n : Nat) (o k : O) (l : Bool) : JM σ O O := do let _ ← (H.od o).ow.hash k; moveP H n o k l
def mvW3 (H : OW σ O N K) (n : Nat) (o k : O) (l : Bool) : JM σ O O := fun s => match moveP H n o k l s with
  | (.error _, s) => (.ok H.none, s)
  | r => r
/-- That of the dict; without the nodes; without the table. -/
def szW1 (W : MW σ O N K) : JM σ O Nat := read W.dictSizeof
def szW2 (W : MW σ O N K) : JM σ O Nat := read fun s => W.dictSizeof s + 8 * (W.od s).fastSize
def szW3 (W : MW σ O N K) : JM σ O Nat := read fun s => W.dictSizeof s + 32 * W.ow.size s
/-- The state after the items; the od iterated and not `items()`; the state left out. -/
def rdW1 (H : OW σ O N K) (o : O) : JM σ O O := do
  let items ← H.meth0 o "items"
  let it ← H.iter items
  let st ← H.getState o
  let ty ← read (H.typeOf o)
  return H.tuple [ty, H.tuple [], st, H.none, it]
def rdW2 (H : OW σ O N K) (o : O) : JM σ O O := reduceP { H with meth0 := fun a _ => pure a } o
def rdW3 (H : OW σ O N K) (o : O) : JM σ O O := reduceP { H with getState := fun _ => pure H.none } o
/-- The mark stays after an exception; no look whether the `repr` runs already; the `repr` of the dict alone. -/
def rpW1 (H : OW σ O N K) (o : O) : JM σ O String := do
  if (← read (H.od o).ow.size) = 0 then return (← read fun s => H.typeName (H.typeOf o s) s) ++ "()"
  if ← H.reprEnter o then return "..."
  let c ← H.dictCopy o
  let t ← H.repr c
  change (H.reprLeave o)
  return (← read fun s => H.typeName (H.typeOf o s) s) ++ "(" ++ t ++ ")"
def rpW2 (H : OW σ O N K) (o : O) : JM σ O String := reprP { H with reprEnter := fun _ => pure false } o
def rpW3 (H : OW σ O N K) (o : O) : JM σ O String := do let c ← H.dictCopy o; H.repr c
/-- The order does not count; a dict is `NotImplemented`; `!=` is `==`. -/
def cmW1 (H : OW σ O N K) (n : Nat) (v w : O) (op : CmpOp) : JM σ O O := cmpP { H with isOd := fun o s => H.isOd o s && decide (o = v) } n v w op
def cmW2 (H : OW σ O N K) (n : Nat) (v w : O) (op : CmpOp) : JM σ O O := cmpP { H with isAnyDict := H.isOd } n v w op
def cmW3 (H : OW σ O N K) (n : Nat) (v w : O) (op : CmpOp) : JM σ O O := cmpP H n v w (if op = .ne then .eq else op)
/-- No lock; the lock not given back after an exception; the order does not count. -/
def rcW1 (H : OW σ O N K) (n : Nat) (v w : O) (op : CmpOp) : JM σ O O := cmpP H n v w op
def rcW2 (H : OW σ O N K) (n : Nat) (v w : O) (op : CmpOp) : JM σ O O := do
  change (H.enter2 v w)
  let r ← cmpP H n v w op
  change H.leave2
  return r
def rcW3 (H : OW σ O N K) (n : Nat) (v w : O) (op : CmpOp) : JM σ O O := critical (H.enter2 v w) H.leave2 (cmW1 H n v w op)

/-! ### Other objects -/

/-- A third item is not looked at; the first exception is lost; the iterator of the pairs is walked before anything is set. -/
def apW1 (H : OW σ O N K) (n : Nat) (o p : O) : JM σ O Unit := do
  let it ← H.iter p
  whileX (fun (_ : Unit) => do
    let some p ← H.next it | return .inr ()
    let i ← H.iter p
    let some k ← H.next i | raise (valueErr "need more than 0 values to unpack")
    let some v ← H.next i | raise (valueErr "need more than 1 value to unpack")
    H.setItem o k v
    return .inl ()) n ()
def apW2 (H : OW σ O N K) (n : Nat) (o p : O) : JM σ O Unit := fun s => match addPairsP H n o p s with
  | (.error _, s) => (.ok (), s)
  | r => r
def apW3 (H : OW σ O N K) (n : Nat) (o p : O) : JM σ O Unit := do
  let _ ← whileX (fun (it : O) => do return match ← H.next it with | some _ => .inl it | none => .inr ()) n (← H.iter p)
  addPairsP H n o p
/-- `keys` is asked for twice; an exception is lost; the argument is read twice. -/
def uaW1 (H : OW σ O N K) (n : Nat) (o a : O) : JM σ O Unit := do let _ ← H.optAttr a "keys"; updateArgP H n o a
def uaW2 (H : OW σ O N K) (n : Nat) (o a : O) : JM σ O Unit := fun s => match updateArgP H n o a s with
  | (.error _, s) => (.ok (), s)
  | r => r
def uaW3 (H : OW σ O N K) (n : Nat) (o a : O) : JM σ O Unit := do updateArgP H n o a; updateArgP H n o a
/-- The keyword arguments first, not at all, or a second argument ignored. -/
def upW1 (H : OW σ O N K) (n : Nat) (o : O) (as : List O) (kw : Option O) : JM σ O O := do let _ ← updateP H n o [] kw; updateP H n o as none
def upW2 (H : OW σ O N K) (n : Nat) (o : O) (as : List O) (_ : Option O) : JM σ O O := updateP H n o as none
def upW3 (H : OW σ O N K) (n : Nat) (o : O) (as : List O) (kw : Option O) : JM σ O O := updateP H n o (as.take 1) kw
/-- The text of `update`; the od is emptied first; nothing is set. -/
def inW1' (H : OW σ O N K) (n : Nat) (o : O) (as : List O) (kw : Option O) : JM σ O Unit := do let _ ← updateP H n o as kw
def inW2' (H : OW σ O N K) (n : Nat) (o : O) (as : List O) (kw : Option O) : JM σ O Unit := do let _ ← clearP H n o; initP H n o as kw
def inW3' (H : OW σ O N K) (n : Nat) (o : O) (as : List O) (kw : Option O) : JM σ O Unit := do initP H n o (as.drop 2) kw
/-- The left operand is changed; any other operand will do; a copy of the left one only. -/
def orW1 (H : OW σ O N K) (n : Nat) (a b : O) : JM σ O O := do updateArgP H n a b; orP H n a b
def orW2 (H : OW σ O N K) (n : Nat) (a b : O) : JM σ O O := orP { H with isAnyDict := fun _ _ => true } n a b
def orW3 (H : OW σ O N K) (_ : Nat) (a _ : O) : JM σ O O := do H.call1 (← read (H.typeOf a)) a
/-- The other operand is the result; `NotImplemented` for an iterable; nothing is set. -/
def ioW1 (H : OW σ O N K) (n : Nat) (a b : O) : JM σ O O := do updateArgP H n a b; return b
def ioW2 (H : OW σ O N K) (n : Nat) (a b : O) : JM σ O O := do if ← read (H.isAnyDict b) then iorP H n a b else return H.notImpl
def ioW3 (H : OW σ O N K) (_ : Nat) (a _ : O) : JM σ O O := pure a
/-- The iterable first; `None` for the value; a second object of the class. -/
def fkW1 (H : OW σ O N K) (n : Nat) (t q v : O) : JM σ O O := do
  let it ← H.iter q
  let d ← H.call0 t
  whileX (fromKeysPass H d v it) n ()
  return d
def fkW2 (H : OW σ O N K) (n : Nat) (t q _ : O) : JM σ O O := fromKeysP H n t q H.none
def fkW3 (H : OW σ O N K) (n : Nat) (t q v : O) : JM σ O O := do let _ ← fromKeysP H n t q v; H.call0 t

/-! ### Iterators and views -/

/-- Always from the first node; no pair for items; the size is not taken. -/
def inW1n (H : OW σ O N K) (o : O) (k : Kind) : JM σ O (NewIter O) := do return { (← iterNewP H o { k with reversed := false }) with kind := k }
def inW2n (H : OW σ O N K) (o : O) (k : Kind) : JM σ O (NewIter O) := do return { (← iterNewP H o k) with result := none }
def inW3n (H : OW σ O N K) (o : O) (k : Kind) : JM σ O (NewIter O) := do
  let r ← iterNewP H o k
  return { r with it := { r.it with size := 0 } }
/-- The lock is not taken, or not given back after an exception; an exception is the end. -/
def ilW1 (H : OW σ O N K) (n : Nat) (o : O) (k : Kind) : JM σ O (Option O) := iternextP (full (H.od o).toNodeW n) k
def ilW2 (H : OW σ O N K) (n : Nat) (o : O) (k : Kind) : JM σ O (Option O) := do
  change H.enterIt
  let r ← ilW1 H n o k
  change H.leaveIt
  return r
def ilW3 (H : OW σ O N K) (n : Nat) (o : O) (k : Kind) : JM σ O (Option O) := critical H.enterIt H.leaveIt fun s => match ilW1 H n o k s with
  | (.error _, s) => (.ok none, s)
  | r => r
/-- The iterator itself is walked; only the first item; an empty list. -/
def irW1 (H : OW σ O N K) (n : Nat) (o : O) (k : Kind) : JM σ O O :=
  iterReduceP { H with tmp := (H.od o).ow.it, setTmp := (H.od o).ow.setIt } n o k
def irW2 (H : OW σ O N K) (n : Nat) (o : O) (k : Kind) : JM σ O O := do
  change (H.setTmp (← read (H.od o).ow.it))
  let x ← iternextP (tmpWorld H n o) k
  return H.tuple [← H.builtin "iter", H.tuple [H.list x.toList]]
def irW3 (H : OW σ O N K) (_ : Nat) (_ : O) (_ : Kind) : JM σ O O := do return H.tuple [← H.builtin "iter", H.tuple [H.list []]]

/-- For an iterator of one kind: that in the other direction; with the pairs of items, or without; `None` for a view that has a dict; an
exception for one that has none. -/
def viW1 (H : OW σ O N K) (k : Kind) (dv : Option O) : JM σ O (Option (NewIter O)) := do
  let some od := dv | return none
  return some (← iterNewP H od { k with reversed := !k.reversed })
def viW2 (H : OW σ O N K) (k : Kind) (dv : Option O) : JM σ O (Option (NewIter O)) := do
  let some od := dv | return none
  return some (← iterNewP H od (if k.keys && k.values then { k with keys := false } else { k with keys := true, values := true }))
def viW3 (_ : OW σ O N K) (_ : Kind) (_ : Option O) : JM σ O (Option (NewIter O)) := pure none
def viW4 (H : OW σ O N K) (k : Kind) (dv : Option O) : JM σ O (Option (NewIter O)) := do
  let some od := dv | raise .fuel
  return some (← iterNewP H od k)
/-- The function as it is, for any kind. -/
def viW (H : OW σ O N K) (k : Kind) (dv : Option O) : JM σ O (Option (NewIter O)) := do
  let some od := dv | return none
  return some (← iterNewP H od k)
/-- A view of another type; a view of a copy; a view of anything. -/
def vnW1 (H : OW σ O N K) (_ : String) (od : O) : JM σ O (NewView O) := viewNewP H "dict_keys" od
def vnW2 (H : OW σ O N K) (n : Nat) (t : String) (od : O) : JM σ O (NewView O) := do viewNewP H t (← copyP H n od)
def vnW3 (H : OW σ O N K) (t : String) (od : O) : JM σ O (NewView O) := viewNewP { H with isAnyDict := fun _ _ => true } t od
end

/-! ### The refutations -/

abbrev k (n : Nat) : Ob := .key n
abbrev o (n : Nat) : Ob := .od n
/-- `{"a": 1}`. -/
abbrev kwA : Option Ob := some (.kw (.cons (.cons (.str "a") (.cons (.val 1) .nil)) .nil))

theorem skW1_refuted : ¬SetKnownSteps (w 3) 30 (k 1) (.val 3) 0 (at' 1) (skW1 (w 3) 30 (k 1) (.val 3) 0 (at' 1)) :=
  refute (setKnown_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem skW2_refuted : ¬SetKnownSteps (w 3) 30 (k 1) (.val 3) 0 { s0 with acts := [false, true, true] } (skW2 (w 3) 30 (k 1) (.val 3) 0 { s0 with acts := [false, true, true] }) :=
  refute (setKnown_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem skW3_refuted : ¬SetKnownSteps (w 3) 30 (k 1) (.val 3) 0 (at' 1) (skW3 (w 3) 30 (k 1) (.val 3) 0 (at' 1)) :=
  refute (setKnown_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem siW1_refuted : ¬SetItemLockedSteps (w 3) 30 (k 3) (.val 3) s0 (siW1 (w 3) 30 (k 3) (.val 3) s0) :=
  refute (setItemLocked_iff _ _ _ _ _ _) (by decide +kernel)
theorem siW2_refuted : ¬SetItemLockedSteps (w 3) 30 (k 3) (.val 3) (at' 0) (siW2 (w 3) 30 (k 3) (.val 3) (at' 0)) :=
  refute (setItemLocked_iff _ _ _ _ _ _) (by decide +kernel)
theorem siW3_refuted : ¬SetItemLockedSteps (w 3) 30 (k 3) (.val 3) s0 (siW3 (w 3) 30 (k 3) (.val 3) s0) :=
  refute (setItemLocked_iff _ _ _ _ _ _) (by decide +kernel)
theorem slW1_refuted : ¬SetItemSteps (L.od (o 3)) 30 (k 3) (.val 3) s0 (slW1 (L.od (o 3)) 30 (k 3) (.val 3) s0) :=
  refute (setItem_iff _ _ _ _ _ _) (by decide +kernel)
theorem slW2_refuted : ¬SetItemSteps (L.od (o 3)) 30 (k 3) (.val 3) (at' 0) (slW2 (L.od (o 3)) 30 (k 3) (.val 3) (at' 0)) :=
  refute (setItem_iff _ _ _ _ _ _) (by decide +kernel)
theorem slW3_refuted : ¬SetItemSteps (L.od (o 3)) 30 (k 3) (.val 3) (at' 0) (slW3 (L.od (o 3)) 30 (k 3) (.val 3) (at' 0)) :=
  refute (setItem_iff _ _ _ _ _ _) (by decide +kernel)
theorem dlW1_refuted : ¬DelItemLockedSteps one 30 (k 0) t0 (dlW1 one 30 (k 0) t0) :=
  refuteT (delItemLocked_iff _ one_mem _ _ _ _) (by decide +kernel)
theorem dlW2_refuted : ¬DelItemLockedSteps one 30 (k 3) t0 (dlW2 one 30 (k 3) t0) :=
  refuteT (delItemLocked_iff _ one_mem _ _ _ _) (by decide +kernel)
theorem dlW3_refuted : ¬DelItemLockedSteps one 30 (k 0) t0 (dlW3 one 30 (k 0) t0) :=
  refuteT (delItemLocked_iff _ one_mem _ _ _ _) (by decide +kernel)
theorem diW1_refuted : ¬DelItemSteps one 30 (k 0) t0 (diW1 one 30 (k 0) t0) :=
  refuteT (delItem_iff _ one_mem _ _ _ _) (by decide +kernel)
theorem diW2_refuted : ¬DelItemSteps one 30 (k 0) { t0 with s := { t0.s with acts := [true] } } (diW2 one 30 (k 0) { t0 with s := { t0.s with acts := [true] } }) :=
  refuteT (delItem_iff _ one_mem _ _ _ _) (by decide +kernel)
theorem diW3_refuted : ¬DelItemSteps one 30 (k 3) t0 (diW3 one 30 (k 3) t0) :=
  refuteT (delItem_iff _ one_mem _ _ _ _) (by decide +kernel)
theorem asW1_refuted : ¬AssSubSteps one 30 (k 0) (some (.val 3)) t0 (asW1 one 30 (k 0) (some (.val 3)) t0) :=
  refuteT (assSub_iff _ one_mem _ _ _ _ _) (by decide +kernel)
theorem asW2_refuted : ¬AssSubSteps one 30 (k 0) none t0 (asW2 one 30 (k 0) none t0) :=
  refuteT (assSub_iff _ one_mem _ _ _ _ _) (by decide +kernel)
theorem asW3_refuted : ¬AssSubSteps one 30 (k 0) none t0 (asW3 one 30 (k 0) none t0) :=
  refuteT (assSub_iff _ one_mem _ _ _ _ _) (by decide +kernel)
theorem sdW1_refuted : ¬SetdefaultSteps W 30 (o 1) (k 3) (.val 3) s0 (sdW1 W 30 (o 1) (k 3) (.val 3) s0) :=
  refute (setdefault_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem sdW2_refuted : ¬SetdefaultSteps W 30 (o 0) (k 3) (.val 3) s0 (sdW2 W 30 (o 0) (k 3) (.val 3) s0) :=
  refute (setdefault_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem sdW3_refuted : ¬SetdefaultSteps W 30 (o 0) (k 0) (.val 3) s0 (sdW3 W 30 (o 0) (k 0) (.val 3) s0) :=
  refute (setdefault_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem poW1_refuted : ¬PopSteps (w 0) 30 (k 0) none s0 (poW1 (w 0) 30 (k 0) none s0) :=
  refute (pop_iff _ _ _ _ _ _) (by decide +kernel)
theorem poW2_refuted : ¬PopSteps (w 0) 30 (k 3) (some (.val 3)) s0 (poW2 (w 0) 30 (k 3) (some (.val 3)) s0) :=
  refute (pop_iff _ _ _ _ _ _) (by decide +kernel)
theorem poW3_refuted : ¬PopSteps (w 0) 30 (k 3) none s0 (poW3 (w 0) 30 (k 3) none s0) :=
  refute (pop_iff _ _ _ _ _ _) (by decide +kernel)
theorem clW1_refuted : ¬ClearSteps oneO 30 (o 0) t0 (clW1 oneO 30 (o 0) t0) :=
  refuteT (clear_iff _ _ _ one_mem _ _) (by decide +kernel)
theorem clW2_refuted : ¬ClearSteps oneO 30 (o 0) t0 (clW2 oneO 30 (o 0) t0) :=
  refuteT (clear_iff _ _ _ one_mem _ _) (by decide +kernel)
theorem clW3_refuted : ¬ClearSteps oneO 30 (o 0) t0 (clW3 oneO 30 (o 0) t0) :=
  refuteT (clear_iff _ _ _ one_mem _ _) (by decide +kernel)
theorem noW1_refuted : ¬NewOdSteps W s0 (noW1 W (.cls 9) s0) := refute (newOd_iff _ _ _) (by decide +kernel)
theorem noW2_refuted : ¬NewOdSteps W s0 (noW2 W s0) := refute (newOd_iff _ _ _) (by decide +kernel)
theorem noW3_refuted : ¬NewOdSteps W s0 (noW3 W s0) := refute (newOd_iff _ _ _) (by decide +kernel)
theorem coW1_refuted : ¬CopySteps W 30 (o 1) s0 (coW1 W 30 (o 1) s0) :=
  refute (copy_iff _ _ _ _ _) (by decide +kernel)
theorem coW2_refuted : ¬CopySteps W 30 (o 0) s0 (coW2 W 30 (o 0) s0) :=
  refute (copy_iff _ _ _ _ _) (by decide +kernel)
theorem coW3_refuted : ¬CopySteps W 30 (o 0) s0 (coW3 W 30 (o 0) s0) :=
  refute (copy_iff _ _ _ _ _) (by decide +kernel)
theorem mvW1_refuted : ¬MoveSteps oneO 30 (o 0) (k 1) false t0 (mvW1 oneO 30 (o 0) (k 1) false t0) :=
  refuteT (move_iff _ _ _ _ _ one_mem _ _) (by decide +kernel)
theorem mvW2_refuted : ¬MoveSteps oneO 30 (o 0) (k 2) true t0 (mvW2 oneO 30 (o 0) (k 2) true t0) :=
  refuteT (move_iff _ _ _ _ _ one_mem _ _) (by decide +kernel)
theorem mvW3_refuted : ¬MoveSteps oneO 30 (o 0) (k 3) true t0 (mvW3 oneO 30 (o 0) (k 3) true t0) :=
  refuteT (move_iff _ _ _ _ _ one_mem _ _) (by decide +kernel)
theorem szW1_refuted : ¬SizeofSteps (w 0)  s0 (szW1 (w 0)  s0) :=
  refute (sizeof_iff _ _ _) (by decide +kernel)
theorem szW2_refuted : ¬SizeofSteps (w 0)  s0 (szW2 (w 0)  s0) :=
  refute (sizeof_iff _ _ _) (by decide +kernel)
theorem szW3_refuted : ¬SizeofSteps (w 0)  s0 (szW3 (w 0)  s0) :=
  refute (sizeof_iff _ _ _) (by decide +kernel)
theorem rdW1_refuted : ¬ReduceSteps W (o 1) s0 (rdW1 W (o 1) s0) :=
  refute (reduce_iff _ _ _ _) (by decide +kernel)
theorem rdW2_refuted : ¬ReduceSteps W (o 1) s0 (rdW2 W (o 1) s0) :=
  refute (reduce_iff _ _ _ _) (by decide +kernel)
theorem rdW3_refuted : ¬ReduceSteps W (o 1) s0 (rdW3 W (o 1) s0) :=
  refute (reduce_iff _ _ _ _) (by decide +kernel)
theorem rpW1_refuted : ¬ReprSteps W (o 0) (at' 0) (rpW1 W (o 0) (at' 0)) :=
  refute (repr_iff _ _ _ _) (by decide +kernel)
theorem rpW2_refuted : ¬ReprSteps W (o 0) { s0 with running := [o 0] } (rpW2 W (o 0) { s0 with running := [o 0] }) :=
  refute (repr_iff _ _ _ _) (by decide +kernel)
theorem rpW3_refuted : ¬ReprSteps W (o 0) s0 (rpW3 W (o 0) s0) :=
  refute (repr_iff _ _ _ _) (by decide +kernel)
theorem cmW1_refuted : ¬CmpSteps W 30 (o 0) (o 2) .eq s0 (cmW1 W 30 (o 0) (o 2) .eq s0) :=
  refute (cmp_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem cmW2_refuted : ¬CmpSteps W 30 (o 0) (o 4) .eq s0 (cmW2 W 30 (o 0) (o 4) .eq s0) :=
  refute (cmp_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem cmW3_refuted : ¬CmpSteps W 30 (o 0) (o 2) .ne s0 (cmW3 W 30 (o 0) (o 2) .ne s0) :=
  refute (cmp_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem rcW1_refuted : ¬RichcompareSteps L 30 (o 0) (o 2) .eq s0 (rcW1 L 30 (o 0) (o 2) .eq s0) :=
  refute (richcompare_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem rcW2_refuted : ¬RichcompareSteps L 30 (o 0) (o 2) .eq (at' 0) (rcW2 L 30 (o 0) (o 2) .eq (at' 0)) :=
  refute (richcompare_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem rcW3_refuted : ¬RichcompareSteps L 30 (o 0) (o 2) .eq s0 (rcW3 L 30 (o 0) (o 2) .eq s0) :=
  refute (richcompare_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem apW1_refuted : ¬AddPairsSteps W 30 (o 3) (.sq 7) s0 (apW1 W 30 (o 3) (.sq 7) s0) :=
  refute (addPairs_iff _ _ _ _ _ _) (by decide +kernel)
theorem apW2_refuted : ¬AddPairsSteps W 30 (o 3) (.sq 1) s0 (apW2 W 30 (o 3) (.sq 1) s0) :=
  refute (addPairs_iff _ _ _ _ _ _) (by decide +kernel)
theorem apW3_refuted : ¬AddPairsSteps W 30 (o 3) (.sq 0) s0 (apW3 W 30 (o 3) (.sq 0) s0) :=
  refute (addPairs_iff _ _ _ _ _ _) (by decide +kernel)
theorem uaW1_refuted : ¬UpdateArgSteps W 30 (o 3) (.mp 6) s0 (uaW1 W 30 (o 3) (.mp 6) s0) :=
  refute (updateArg_iff _ _ _ _ _ _) (by decide +kernel)
theorem uaW2_refuted : ¬UpdateArgSteps W 30 (o 3) (.sq 1) s0 (uaW2 W 30 (o 3) (.sq 1) s0) :=
  refute (updateArg_iff _ _ _ _ _ _) (by decide +kernel)
theorem uaW3_refuted : ¬UpdateArgSteps W 30 (o 3) (.mp 6) s0 (uaW3 W 30 (o 3) (.mp 6) s0) :=
  refute (updateArg_iff _ _ _ _ _ _) (by decide +kernel)
theorem upW1_refuted : ¬UpdateSteps W 30 (o 1) [o 4] kwA s0 (upW1 W 30 (o 1) [o 4] kwA s0) :=
  refute (update_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem upW2_refuted : ¬UpdateSteps W 30 (o 1) [o 4] kwA s0 (upW2 W 30 (o 1) [o 4] kwA s0) :=
  refute (update_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem upW3_refuted : ¬UpdateSteps W 30 (o 1) [o 4, o 4] none s0 (upW3 W 30 (o 1) [o 4, o 4] none s0) :=
  refute (update_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem inW1'_refuted : ¬InitSteps W 30 (o 1) [o 4, o 4] none s0 (inW1' W 30 (o 1) [o 4, o 4] none s0) :=
  refute (init_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem inW2'_refuted : ¬InitSteps W 30 (o 3) [o 4] none s0 (inW2' W 30 (o 3) [o 4] none s0) :=
  refute (init_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem inW3'_refuted : ¬InitSteps W 30 (o 3) [o 4] none s0 (inW3' W 30 (o 3) [o 4] none s0) :=
  refute (init_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem orW1_refuted : ¬OrSteps W 30 (o 3) (o 4) s0 (orW1 W 30 (o 3) (o 4) s0) :=
  refute (or_iff' _ _ _ _ _ _) (by decide +kernel)
theorem orW2_refuted : ¬OrSteps W 30 (o 3) (.val 3) s0 (orW2 W 30 (o 3) (.val 3) s0) :=
  refute (or_iff' _ _ _ _ _ _) (by decide +kernel)
theorem orW3_refuted : ¬OrSteps W 30 (o 3) (o 4) s0 (orW3 W 30 (o 3) (o 4) s0) :=
  refute (or_iff' _ _ _ _ _ _) (by decide +kernel)
theorem ioW1_refuted : ¬IorSteps W 30 (o 3) (o 4) s0 (ioW1 W 30 (o 3) (o 4) s0) :=
  refute (ior_iff _ _ _ _ _ _) (by decide +kernel)
theorem ioW2_refuted : ¬IorSteps W 30 (o 3) (.sq 0) s0 (ioW2 W 30 (o 3) (.sq 0) s0) :=
  refute (ior_iff _ _ _ _ _ _) (by decide +kernel)
theorem ioW3_refuted : ¬IorSteps W 30 (o 3) (o 4) s0 (ioW3 W 30 (o 3) (o 4) s0) :=
  refute (ior_iff _ _ _ _ _ _) (by decide +kernel)
theorem fkW1_refuted : ¬FromKeysSteps W 30 (.cls 0) (.val 3) (.val 5) s0 (fkW1 W 30 (.cls 0) (.val 3) (.val 5) s0) :=
  refute (fromKeys_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem fkW2_refuted : ¬FromKeysSteps W 30 (.cls 0) (.sq 6) (.val 5) s0 (fkW2 W 30 (.cls 0) (.sq 6) (.val 5) s0) :=
  refute (fromKeys_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem fkW3_refuted : ¬FromKeysSteps W 30 (.cls 0) (.sq 6) (.val 5) s0 (fkW3 W 30 (.cls 0) (.sq 6) (.val 5) s0) :=
  refute (fromKeys_iff _ _ _ _ _ _ _) (by decide +kernel)
theorem inW1n_refuted : ¬IterNewSteps W (o 0) ⟨true, true, true⟩ s0 (inW1n W (o 0) ⟨true, true, true⟩ s0) :=
  refute (iterNew_iff _ _ _ _ _) (by decide +kernel)
theorem inW2n_refuted : ¬IterNewSteps W (o 0) ⟨true, true, true⟩ s0 (inW2n W (o 0) ⟨true, true, true⟩ s0) :=
  refute (iterNew_iff _ _ _ _ _) (by decide +kernel)
theorem inW3n_refuted : ¬IterNewSteps W (o 0) ⟨true, true, true⟩ s0 (inW3n W (o 0) ⟨true, true, true⟩ s0) :=
  refute (iterNew_iff _ _ _ _ _) (by decide +kernel)
/-- `iter(od)` and `reversed(od)`: the other direction; an iterator over items; the end of the list as the first key. -/
theorem odictIter_wrong : ¬KeyIter W (o 0) false (·.first) s0 (odictReversedP W (o 0) s0) ∧
    ¬KeyIter W (o 0) false (·.first) s0 (iterNewP W (o 0) ⟨true, true, false⟩ s0) ∧
    ¬KeyIter W (o 0) false (·.first) s0 ((do return { (← odictReversedP W (o 0)) with kind := ⟨true, false, false⟩ } : M _) s0) :=
  ⟨refute (odictIter_iff _ _ _ _) (by decide +kernel), refute (odictIter_iff _ _ _ _) (by decide +kernel),
    refute (odictIter_iff _ _ _ _) (by decide +kernel)⟩
theorem odictReversed_wrong : ¬KeyIter W (o 0) true (·.last) s0 (odictIterP W (o 0) s0) ∧
    ¬KeyIter W (o 0) true (·.last) s0 (iterNewP W (o 0) ⟨true, true, true⟩ s0) ∧
    ¬KeyIter W (o 0) true (·.last) s0 ((do return { (← odictIterP W (o 0)) with kind := ⟨true, false, true⟩ } : M _) s0) :=
  ⟨refute (odictReversed_iff _ _ _ _) (by decide +kernel), refute (odictReversed_iff _ _ _ _) (by decide +kernel),
    refute (odictReversed_iff _ _ _ _) (by decide +kernel)⟩
/-- The six iterators of views, by their kinds. -/
def kinds : List Kind := [⟨true, false, false⟩, ⟨true, false, true⟩, ⟨true, true, false⟩, ⟨true, true, true⟩, ⟨false, true, false⟩, ⟨false, true, true⟩]
theorem viewIter_wrong : ∀ kd ∈ kinds, ¬ViewIterSteps W kd (some (o 0)) s0 (viW1 W kd (some (o 0)) s0) ∧
    ¬ViewIterSteps W kd (some (o 0)) s0 (viW2 W kd (some (o 0)) s0) ∧ ¬ViewIterSteps W kd (some (o 0)) s0 (viW3 W kd (some (o 0)) s0) ∧
    ¬ViewIterSteps W kd none s0 (viW4 W kd none s0) := by
  have D : ∀ kd ∈ kinds, seen (viW1 W kd (some (o 0)) s0) ≠ seen (viW W kd (some (o 0)) s0) ∧
    seen (viW2 W kd (some (o 0)) s0) ≠ seen (viW W kd (some (o 0)) s0) ∧ seen (viW3 W kd (some (o 0)) s0) ≠ seen (viW W kd (some (o 0)) s0) ∧
    seen (viW4 W kd none s0) ≠ seen (viW W kd none s0) := by decide +kernel
  exact fun kd h => have ⟨a, b, c, d⟩ := D kd h
    ⟨refute (viewIter_iff _ _ _ _ _) a, refute (viewIter_iff _ _ _ _ _) b, refute (viewIter_iff _ _ _ _ _) c, refute (viewIter_iff _ _ _ _ _) d⟩
theorem viewNew_wrong : ∀ t ∈ ["odict_keys", "odict_items", "odict_values"], ¬ViewNewSteps W t (o 0) s0 (vnW1 W t (o 0) s0) ∧
    ¬ViewNewSteps W t (o 0) s0 (vnW2 W 30 t (o 0) s0) ∧ ¬ViewNewSteps W t (.val 0) s0 (vnW3 W t (.val 0) s0) := by
  have D : ∀ t ∈ ["odict_keys", "odict_items", "odict_values"], seen (vnW1 W t (o 0) s0) ≠ seen (viewNewP W t (o 0) s0) ∧
    seen (vnW2 W 30 t (o 0) s0) ≠ seen (viewNewP W t (o 0) s0) ∧ seen (vnW3 W t (.val 0) s0) ≠ seen (viewNewP W t (.val 0) s0) := by
    decide +kernel
  exact fun t h => have ⟨a, b, c⟩ := D t h
    ⟨refute (viewNew_iff _ _ _ _ _) a, refute (viewNew_iff _ _ _ _ _) b, refute (viewNew_iff _ _ _ _ _) c⟩
theorem ilW1_refuted : ¬IternextLockSteps L 30 (o 0) ⟨true, true, false⟩ s0 (ilW1 L 30 (o 0) ⟨true, true, false⟩ s0) :=
  refute (iternextLock_iff _ _ _ _ _ _) (by decide +kernel)
theorem ilW2_refuted : ¬IternextLockSteps L 30 (o 0) ⟨true, true, false⟩ (at' 0) (ilW2 L 30 (o 0) ⟨true, true, false⟩ (at' 0)) :=
  refute (iternextLock_iff _ _ _ _ _ _) (by decide +kernel)
theorem ilW3_refuted : ¬IternextLockSteps L 30 (o 0) ⟨true, true, false⟩ (at' 0) (ilW3 L 30 (o 0) ⟨true, true, false⟩ (at' 0)) :=
  refute (iternextLock_iff _ _ _ _ _ _) (by decide +kernel)
theorem irW1_refuted : ¬IterReduceSteps W 30 (o 0) ⟨true, true, false⟩ s0 (irW1 W 30 (o 0) ⟨true, true, false⟩ s0) :=
  refute (iterReduce_iff _ _ _ _ _ _) (by decide +kernel)
theorem irW2_refuted : ¬IterReduceSteps W 30 (o 0) ⟨true, true, false⟩ s0 (irW2 W 30 (o 0) ⟨true, true, false⟩ s0) :=
  refute (iterReduce_iff _ _ _ _ _ _) (by decide +kernel)
theorem irW3_refuted : ¬IterReduceSteps W 30 (o 0) ⟨true, true, false⟩ s0 (irW3 W 30 (o 0) ⟨true, true, false⟩ s0) :=
  refute (iterReduce_iff _ _ _ _ _ _) (by decide +kernel)

end PyLean.DictSet.OdObj.Run
