import PyLean.CoreLibs.Sml.Model
import PyLean.CoreLibs.Gal.Proofs

/-! What each function of the three files gives, for each state and each outside -/

namespace PyLean.CoreLibs.Sml

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made)

structure Fns where
  cellGet : ∀ {O E S : Type}, World O E S → O → L E S (Option O)
  cellSet : ∀ {O E S : Type}, World O E S → O → Option O → L E S Unit
  cellCompare : ∀ {O E S : Type}, World O E S → Option O → Option O → Cmp → L E S O
  cellRich : ∀ {O E S : Type}, World O E S → O → O → Cmp → L E S O
  cellRepr : ∀ {O E S : Type}, World O E S → O → L E S String
  cellContents : ∀ {O E S : Type}, World O E S → O → L E S O
  cellPut : ∀ {O E S : Type}, World O E S → O → Option O → L E S Unit
  revNew : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S O
  revVector : ∀ {O E S : Type} [DecidableEq O], World O E S → O → List O → Nat → Option (List String) → L E S O
  revNext : ∀ {O E S : Type}, World O E S → O → L E S (Option O)
  revLen : ∀ {O E S : Type}, World O E S → O → L E S O
  revReduce : ∀ {O E S : Type}, World O E S → O → L E S O
  revSet : ∀ {O E S : Type}, World O E S → O → O → L E S O
  nsNew : ∀ {O E S : Type}, World O E S → O → L E S O
  nsInit : ∀ {O E S : Type}, World O E S → O → List O → Option O → L E S Unit
  nsRepr : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S String
  nsCompare : ∀ {O E S : Type}, World O E S → O → O → Cmp → L E S O
  nsReduce : ∀ {O E S : Type}, World O E S → O → L E S O
  nsReplace : ∀ {O E S : Type}, World O E S → O → List O → Option O → L E S O
  nsMake : ∀ {O E S : Type}, World O E S → Option O → L E S O
def fns : Fns where
  cellGet := cellGet_
  cellSet := cellSet_
  cellCompare := cellCompare_
  cellRich := cellRich_
  cellRepr := cellRepr_
  cellContents := cellContents_
  cellPut := cellPut_
  revNew := revNew_
  revVector := revVector_
  revNext := revNext_
  revLen := revLen_
  revReduce := revReduce_
  revSet := revSet_
  nsNew := nsNew_
  nsInit := nsInit_
  nsRepr := nsRepr_
  nsCompare := nsCompare_
  nsReduce := nsReduce_
  nsReplace := nsReplace_
  nsMake := nsMake_

section
variable {O E S β : Type}
/-- Contents are compared by PyObject_RichCompare(); an empty cell is equal to an empty one and less than any other. -/
def ContentsAt (W : World O E S) (a b : Option O) (c : Cmp) (s : S) (y : Res E S O) : Prop :=
  (∀ x z, a = some x → b = some z → Ask (W.richCmp x z c s) y fun r s => y = (.ok r, s)) ∧ (a = none → b = none → y = (.ok (W.ofBool (decide (c = .eq ∨ c = .le ∨ c = .ge))), s)) ∧
  (∀ z, a = none → b = some z → y = (.ok (W.ofBool (decide (c = .lt ∨ c = .le ∨ c = .ne))), s)) ∧ (∀ x, a = some x → b = none → y = (.ok (W.ofBool (decide (c = .gt ∨ c = .ge ∨ c = .ne))), s))
def NotReversible (W : World O E S) (x : O) (s : S) (y : Res E S β) : Prop := y = (.error (.new "TypeError" s!"'{cut 200 (W.tpName x s)}' object is not reversible"), s)
/-- `__reversed__` of the type is called, None there is a refusal, and without it a sequence is read from its end. -/
def RevAt (W : World O E S) (type seq : O) (s : S) (y : Res E S O) : Prop := Ask (W.special seq s) y fun m s => Opt m
  ((W.isSeq seq s = false → NotReversible W seq s y) ∧ (W.isSeq seq s = true → Ask (W.size seq s) y fun n s => Made (W.newRev type ⟨n - 1, some seq⟩ s) fun r s => y = (.ok r, s)))
  fun m => (m = W.none → NotReversible W seq s y) ∧ (m ≠ W.none → Ask (W.callNo m s) y fun r s => y = (.ok r, s))
/-- The size of the sequence of a reversed object, which is a SystemError without one -/
def SizeAt (W : World O E S) (q : Option O) (s : S) (y : Res E S β) (K : Int → S → Prop) : Prop := Opt q (y = (.error (.new "SystemError" "null argument to internal routine"), s)) fun q => Ask (W.size q s) y K
/-- The keywords, or what a mapping gives, go into the dict of x, when all are strings. -/
def PutAt (W : World O E S) (x d : O) (s : S) (y : Res E S β) (K : S → Prop) : Prop :=
  (W.strKeys d s = false → y = (.error (.new "TypeError" "keywords must be strings"), s)) ∧ (W.strKeys d s = true → Ask (W.update (W.dict x s) d s) y fun _ s => K s)
def KwAt (W : World O E S) (x : O) (k : Option O) (s : S) (y : Res E S Unit) : Prop := Opt k (y = (.ok (), s)) fun k => PutAt W x k s y fun s => y = (.ok (), s)
def InitAt (W : World O E S) (x : O) (args : List O) (k : Option O) (s : S) (y : Res E S Unit) : Prop :=
  (args = [] → KwAt W x k s y) ∧ (∀ a, args = [a] → (W.exactDict a s = true → PutAt W x a s y fun s => KwAt W x k s y) ∧ (W.exactDict a s = false → Ask (W.toDict a s) y fun d s => PutAt W x d s y fun s => KwAt W x k s y)) ∧
  (1 < args.length → y = (.error (.new "TypeError" s!"{cut 200 (W.shortName x s)} expected at most 1 argument, got {args.length}"), s))
/-- The texts KEY=REPR of the keys that are strings, not empty and still there; each value is read when its turn comes. -/
def PairsAt (W : World O E S) (d : O) : List O → S → Res E S β → (List String → S → Prop) → Prop
  | [], s, _, K => K [] s
  | k :: l, s, y, K => (W.isStr k s = true ∧ W.text k s ≠ "" → Ask (W.get d k s) y fun v s1 => Opt v (PairsAt W d l s1 y K) fun v => Ask (W.repr v s1) y fun t s2 => PairsAt W d l s2 y fun ts s3 => K (s!"{W.text k s}={t}" :: ts) s3) ∧
    (¬(W.isStr k s = true ∧ W.text k s ≠ "") → PairsAt W d l s y K)
def NewAt (W : World O E S) (type : O) (s : S) (K : O → S → Prop) : Prop := Made (W.alloc type s) fun x s => Made (W.newDict s) fun d s => K x (W.putDict x d s)
end

/-- One field for each function -/
structure Law (F : Fns) : Prop where
  cellGet : ∀ {O E S : Type} (W : World O E S) c s y, ((W.isCell c s = false → y = (.error (.new "SystemError" "Objects/cellobject.c:59: bad argument to internal function"), s)) ∧ (W.isCell c s = true → y = (.ok (W.cell c s), s))) ↔ Gives (F.cellGet W c) s y
  cellSet : ∀ {O E S : Type} (W : World O E S) c v s y, ((W.isCell c s = false → y = (.error (.new "SystemError" "Objects/cellobject.c:69: bad argument to internal function"), s)) ∧ (W.isCell c s = true → y = (.ok (), W.putCell c v s))) ↔ Gives (F.cellSet W c v) s y
  cellCompare : ∀ {O E S : Type} (W : World O E S) a b c s y, ContentsAt W a b c s y ↔ Gives (F.cellCompare W a b c) s y
  cellRich : ∀ {O E S : Type} (W : World O E S) a b c s y, ((W.isCell a s = false ∨ W.isCell b s = false → y = (.ok W.notImpl, s)) ∧ (¬(W.isCell a s = false ∨ W.isCell b s = false) → ContentsAt W (W.cell a s) (W.cell b s) c s y)) ↔ Gives (F.cellRich W a b c) s y
  cellRepr : ∀ {O E S : Type} (W : World O E S) c s y, Opt (W.cell c s) (y = (.ok s!"<cell at {W.addr c s}: empty>", s)) (fun x => y = (.ok s!"<cell at {W.addr c s}: {cut 80 (W.tpName x s)} object at {W.addr x s}>", s)) ↔ Gives (F.cellRepr W c) s y
  cellContents : ∀ {O E S : Type} (W : World O E S) c s y, Opt (W.cell c s) (y = (.error (.new "ValueError" "Cell is empty"), s)) (fun x => y = (.ok x, s)) ↔ Gives (F.cellContents W c) s y
  cellPut : ∀ {O E S : Type} (W : World O E S) c v s y, y = (.ok (), W.putCell c v s) ↔ Gives (F.cellPut W c v) s y
  revNew : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) t q s y, RevAt W t q s y ↔ Gives (F.revNew W t q) s y
  /-- The bit 63 of nargsf is no part of the number of arguments. -/
  revVector : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) t a n k s y, ((k.getD [] ≠ [] → y = (.error (.new "TypeError" "reversed() takes no keyword arguments"), s)) ∧ (¬k.getD [] ≠ [] → (n % 2 ^ 63 ≠ 1 → y = (.error (.new "TypeError" s!"reversed expected 1 argument, got {n % 2 ^ 63}"), s)) ∧
    (¬n % 2 ^ 63 ≠ 1 → RevAt W t (a.getD 0 W.none) s y))) ↔ Gives (F.revVector W t a n k) s y
  /-- The item at the index; the index that was read before the item was asked for is counted down by one. Without an item the iterator gives up its sequence, and IndexError and StopIteration are its end. -/
  revNext : ∀ {O E S : Type} (W : World O E S) r s y, ((0 ≤ (W.rev r s).index → Opt (W.rev r s).seq (y = (.error (.new "SystemError" "null argument to internal routine"), W.putRev r ⟨-1, none⟩ s)) fun q => Try (W.getItem q (W.rev r s).index s)
      (fun e s1 => (W.matches_ e "IndexError" = true ∨ W.matches_ e "StopIteration" = true → y = (.ok none, W.putRev r ⟨-1, none⟩ s1)) ∧ (¬(W.matches_ e "IndexError" = true ∨ W.matches_ e "StopIteration" = true) → y = (.error (.out e), W.putRev r ⟨-1, none⟩ s1)))
      fun x s1 => y = (.ok (some x), W.putRev r ⟨(W.rev r s).index - 1, (W.rev r s1).seq⟩ s1)) ∧ (¬0 ≤ (W.rev r s).index → y = (.ok none, W.putRev r ⟨-1, none⟩ s))) ↔ Gives (F.revNext W r) s y
  revLen : ∀ {O E S : Type} (W : World O E S) r s y, (((W.rev r s).index = -1 → Made (W.int 0 s) fun i s => y = (.ok i, s)) ∧ (¬(W.rev r s).index = -1 → SizeAt W (W.rev r s).seq s y fun n s1 =>
    Made (W.int (if n < (W.rev r s).index + 1 then 0 else (W.rev r s).index + 1) s1) fun i s => y = (.ok i, s))) ↔ Gives (F.revLen W r) s y
  /-- (type, (sequence,), index), and (type, ((),)) for one that is used up -/
  revReduce : ∀ {O E S : Type} (W : World O E S) r s y, (((W.rev r s).index ≠ -1 → Opt (W.rev r s).seq (y = (.error (.new "SystemError" "NULL object passed to Py_BuildValue"), s)) fun q => Made (W.newTuple [q] s) fun u s1 => Made (W.int (W.rev r s).index s1) fun i s2 => Made (W.newTuple [W.typeOf r s, u, i] s2) fun t s => y = (.ok t, s)) ∧
    (¬(W.rev r s).index ≠ -1 → Made (W.newTuple [] s) fun e s1 => Made (W.newTuple [e] s1) fun u s2 => Made (W.newTuple [W.typeOf r s, u] s2) fun t s => y = (.ok t, s))) ↔ Gives (F.revReduce W r) s y
  /-- The state is an int first, also for an iterator that is used up; then the index is the nearest to it from -1 to size - 1. -/
  revSet : ∀ {O E S : Type} (W : World O E S) r x s y, Ask (W.asSsize x s) y (fun i s => ((W.rev r s).index ≠ -1 → SizeAt W (W.rev r s).seq s y fun n s1 => y = (.ok W.none, W.putRev r ⟨if i < -1 then -1 else if i > n - 1 then n - 1 else i, (W.rev r s1).seq⟩ s1)) ∧
    (¬(W.rev r s).index ≠ -1 → y = (.ok W.none, s))) ↔ Gives (F.revSet W r x) s y
  nsNew : ∀ {O E S : Type} (W : World O E S) t s y, NewAt W t s (fun x s => y = (.ok x, s)) ↔ Gives (F.nsNew W t) s y
  nsInit : ∀ {O E S : Type} (W : World O E S) x a k s y, InitAt W x a k s y ↔ Gives (F.nsInit W x a k) s y
  nsRepr : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s y, Ask (W.enter x s) y (fun i s1 => let name := if W.typeOf x s = W.nsType then "namespace" else W.tpName x s
    (i = true → y = (.ok s!"{name}(...)", s1)) ∧ (i = false → ∃ r : Res E S String, PairsAt W (W.dict x s1) (W.keys (W.dict x s1) s1) s1 r (fun ts s => r = (.ok s!"{name}({", ".intercalate ts})", s)) ∧ y = (r.1, W.leave x r.2))) ↔ Gives (F.nsRepr W x) s y
  nsCompare : ∀ {O E S : Type} (W : World O E S) a b c s y, (((c = .eq ∨ c = .ne) ∧ W.isNs a s = true ∧ W.isNs b s = true → Ask (W.richCmp (W.dict a s) (W.dict b s) c s) y fun r s => y = (.ok r, s)) ∧
    (¬((c = .eq ∨ c = .ne) ∧ W.isNs a s = true ∧ W.isNs b s = true) → y = (.ok W.notImpl, s))) ↔ Gives (F.nsCompare W a b c) s y
  nsReduce : ∀ {O E S : Type} (W : World O E S) x s y, Made (W.newTuple [] s) (fun e s1 => Made (W.newTuple [W.typeOf x s, e, W.dict x s] s1) fun r s => y = (.ok r, s)) ↔ Gives (F.nsReduce W x) s y
  /-- The type is called without arguments; the dict of the answer gets what the dict of x has, and then the keywords. -/
  nsReplace : ∀ {O E S : Type} (W : World O E S) x a k s y, ((a ≠ [] → y = (.error (.new "TypeError" "__replace__() takes no positional arguments"), s)) ∧ (¬a ≠ [] → Ask (W.callNo (W.typeOf x s) s) y fun r s =>
    (W.isNs r s = false → y = (.error (.new "TypeError" s!"expect types.SimpleNamespace type, but {W.fullName x s}() returned '{W.fullName r s}' object"), s)) ∧
    (¬W.isNs r s = false → Ask (W.update (W.dict r s) (W.dict x s) s) y fun _ s => Opt k (y = (.ok r, s)) fun k => Ask (W.update (W.dict r s) k s) y fun _ s => y = (.ok r, s)))) ↔ Gives (F.nsReplace W x a k) s y
  nsMake : ∀ {O E S : Type} (W : World O E S) k s y, NewAt W W.nsType s (fun x s => Opt k (y = (.ok x, s)) fun k => Ask (W.update (W.dict x s) k s) y fun _ s => y = (.ok x, s)) ↔ Gives (F.nsMake W k) s y
end PyLean.CoreLibs.Sml
