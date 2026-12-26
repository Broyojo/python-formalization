import PyLean.CoreLibs.Functools.EffPartialProps
import PyLean.CoreLibs.Functools.Strength

/-!
`_c3_merge`, `_c3_mro` and `_compose_mro` of Lib/functools.py. The merge works on lists of class identities (`Dispatch.lean`).
The other two run user code, `__subclasscheck__`, `__subclasshook__` and a metaclass's attributes, so they are programs over
the state (`Eff.lean`): each test can raise and change the state. `__bases__` and `__mro__` are those of real classes and
stay as they are during a run.
-/

namespace PyLean.CoreLibs.Functools.Eff

open PyLean PyLean.CoreLibs.Functools

/-- A class hierarchy whose tests are any functions of the state. -/
structure CWorld (σ : Type) where
  bases : Cls → List Cls
  mro : Cls → List Cls
  /-- `issubclass(a, b)`. -/
  isSub : Cls → Cls → EM σ Bool
  /-- `hasattr(c, '__abstractmethods__')`. -/
  isAbc : Cls → EM σ Bool
  /-- `hasattr(t, '__mro__')`. -/
  hasMro : Cls → EM σ Bool
  /-- `isinstance(t, GenericAlias)`. -/
  isAlias : Cls → EM σ Bool
  /-- `c.__subclasses__()`. -/
  subclasses : Cls → EM σ (List Cls)

section
variable {σ : Type}

/-- `[x for x in xs if p(x)]`. -/
def filterE {α : Type} (p : α → EM σ Bool) : List α → EM σ (List α)
  | [] => pure []
  | x :: xs => do
    let b ← p x
    let r ← filterE p xs
    pure (if b then x :: r else r)

/-- `any(p(x) for x in xs)`. -/
def anyE {α : Type} (p : α → EM σ Bool) : List α → EM σ Bool
  | [] => pure false
  | x :: xs => do if ← p x then pure true else anyE p xs

/-! ### The merge -/

/-- `_c3_merge(sequences)`: `c3Merge` with as much fuel as it can use. -/
def mergeAll (seqs : List (List Cls)) : Py (List Cls) := c3Merge ((seqs.map List.length).sum + 1) seqs

/-- `_c3_merge(sequences)`, the whole of it, for any lists.

* All empty: the empty list.
* Otherwise take the first head, in the order of the sequences, that is in no tail, `c`: the result starts with `c`, and goes
  on as the merge of the same sequences without `c` at their heads; an error of that is the error.
* No such head: `RuntimeError`. -/
def C3MergeIs (m : List (List Cls) → Py (List Cls)) : Prop :=
  ∀ seqs : List (List Cls),
    ((∀ s ∈ seqs, s = []) → m seqs = .ok []) ∧
    (∀ pre c t post, seqs = pre ++ (c :: t) :: post → (∀ u ∈ seqs, c ∉ u.tail) →
      (∀ h r, h :: r ∈ pre → ∃ u ∈ seqs, h ∈ u.tail) →
      m seqs = match m (seqs.map (fun s => if s.head? = some c then s.tail else s)) with
        | .ok l => .ok (c :: l)
        | .error e => .error e) ∧
    ((∃ s ∈ seqs, s ≠ []) → (∀ h r, h :: r ∈ seqs → ∃ u ∈ seqs, h ∈ u.tail) →
      m seqs = .error (.named "RuntimeError" "Inconsistent hierarchy"))

def C3MergeBody : Prop := C3MergeIs mergeAll

/-! ### `_c3_mro`, Lib/functools.py:783-826 -/

/-- The loop at Lib/functools.py:800-805, `i` counting from the last base; `n` is `len(cls.__bases__)`. -/
def boundaryE (W : CWorld σ) (n : Nat) : Nat → List Cls → EM σ Nat
  | _, [] => pure 0
  | i, b :: bs => do if ← W.isAbc b then pure (n - i) else boundaryE W n (i + 1) bs

/-- The test at Lib/functools.py:811-813. -/
def introducesE (W : CWorld σ) (cls base : Cls) : EM σ Bool := do
  if ← W.isSub cls base then
    let a ← inGen (anyE (fun b => W.isSub b base) (W.bases cls))
    pure (!a)
  else pure false

/-- `_c3_mro(cls, abcs)`; `modelFuel` when the bases go deeper than the first argument. -/
def c3MroE (W : CWorld σ) : Nat → Cls → List Cls → EM σ (List Cls)
  | 0, _, _ => raise .modelFuel
  | n + 1, cls, abcs => do
    let boundary ← boundaryE W (W.bases cls).length 0 (W.bases cls).reverse
    let explicitBases := (W.bases cls).take boundary
    let otherBases := (W.bases cls).drop boundary
    let abstractBases ← filterE (introducesE W cls) abcs
    let abcs := abstractBases.foldl List.erase abcs
    let e ← mapE (fun b => c3MroE W n b abcs) explicitBases
    let a ← mapE (fun b => c3MroE W n b abcs) abstractBases
    let o ← mapE (fun b => c3MroE W n b abcs) otherBases
    lift (mergeAll ([[cls]] ++ e ++ a ++ o ++ [explicitBases] ++ [abstractBases] ++ [otherBases]))

/-- The bases of the list, the last one first, are asked for `__abstractmethods__` until one has it: `some` its number of
bases before and with it, or 0 when none has. -/
inductive Boundary (W : CWorld σ) : List Cls → Nat → σ → σ → Prop
  | none {s} : Boundary W [] 0 s s
  | here {bs b s s'} : W.isAbc b s = (.ok true, s') → Boundary W (bs ++ [b]) (bs.length + 1) s s'
  | before {bs b k s s1 s'} : W.isAbc b s = (.ok false, s1) → Boundary W bs k s1 s' → Boundary W (bs ++ [b]) k s s'

/-- One of these questions raises `e`. -/
inductive BoundaryFails (W : CWorld σ) (e : PyExc) : List Cls → σ → σ → Prop
  | here {bs b s s'} : W.isAbc b s = (.error e, s') → BoundaryFails W e (bs ++ [b]) s s'
  | before {bs b s s1 s'} : W.isAbc b s = (.ok false, s1) → BoundaryFails W e bs s1 s' → BoundaryFails W e (bs ++ [b]) s s'

/-- `cls` introduces `base`: it is a subclass of `base` and none of its direct bases is, asked in order. `b = false` when it is
no subclass, or some base is one, where the questions stop. -/
def Introduces (W : CWorld σ) (cls base : Cls) (b : Bool) (s s' : σ) : Prop :=
  (b = false ∧ W.isSub cls base s = (.ok false, s')) ∨
  ∃ s1, W.isSub cls base s = (.ok true, s1) ∧ anyE (fun b => W.isSub b base) (W.bases cls) s1 = (.ok (!b), s')

/-- `picked` is what of `xs` passes the test `P`, in order. -/
inductive Picked {α : Type} (P : α → Bool → σ → σ → Prop) : List α → List α → σ → σ → Prop
  | nil {s} : Picked P [] [] s s
  | yes {x xs l s s1 s'} : P x true s s1 → Picked P xs l s1 s' → Picked P (x :: xs) (x :: l) s s'
  | no {x xs l s s1 s'} : P x false s s1 → Picked P xs l s1 s' → Picked P (x :: xs) l s s'

/-- `_c3_mro(cls, abcs)`, on every path, the recursion being `mro n` in `mro (n + 1)`.

* The bases are split after the last one that has `__abstractmethods__`, asked from the last on: `explicit` up to it, the
  others after it.
* The ABCs that `cls` introduces (`Introduces`) are picked from `abcs`, in the order of `abcs`; an exception of an
  `issubclass`, of `cls` or of a base, for the first or a later ABC, is the outcome; for a base, a `StopIteration` comes out as
  a `RuntimeError`, because `any` asks the bases in a generator expression (`genExc`).
* The recursive calls, for the explicit bases, then the picked ABCs, then the other bases, get `abcs` without the picked
  ones; the first exception of one is the outcome.
* The result is `_c3_merge` (`C3MergeIs`) of, in this order: `[cls]`, the linearizations of the explicit bases, of the picked
  ABCs and of the other bases, then the explicit bases, the picked ABCs and the other bases. So the picked ABCs come after the
  explicit ones and before the others wherever C3 leaves a choice, and in the order of `abcs` among themselves. -/
def C3MroIs (mro : {σ : Type} → CWorld σ → Nat → Cls → List Cls → EM σ (List Cls)) : Prop :=
  ∀ (σ : Type) (W : CWorld σ) (n : Nat) (cls : Cls) (abcs : List Cls) (s : σ),
    let r := mro W (n + 1) cls abcs s
    (∀ e s1, BoundaryFails W e (W.bases cls) s s1 → r = (.error e, s1)) ∧
    ∀ k s1, Boundary W (W.bases cls) k s s1 →
    let explicit := (W.bases cls).take k
    let others := (W.bases cls).drop k
    (∀ pre base post l s2, abcs = pre ++ base :: post → Picked (Introduces W cls) pre l s1 s2 →
      Stops (W.isSub cls base s2) r ∧
      (∀ s3, W.isSub cls base s2 = (.ok true, s3) → ∀ bs b bs' s4, W.bases cls = bs ++ b :: bs' →
        anyE (fun b => W.isSub b base) bs s3 = (.ok false, s4) → Stops (genRun (W.isSub b base s4)) r)) ∧
    ∀ picked s2, Picked (Introduces W cls) abcs picked s1 s2 →
    let left := picked.foldl List.erase abcs
    let sub (l : List Cls) := mapE (fun b => mro W n b left) l
    (abcs.Nodup → left = abcs.filter (fun c => decide (c ∉ picked))) ∧
    Then (sub explicit s2) r fun e s =>
    Then (sub picked s) r fun a s =>
    Then (sub others s) r fun o s =>
      r = (mergeAll ([[cls]] ++ e ++ a ++ o ++ [explicit, picked, others]), s)

def C3MroBody : Prop := C3MroIs (fun {_} W n c l => c3MroE W n c l)

/-! ### `_compose_mro`, Lib/functools.py:828-868 -/

/-- `is_related`, Lib/functools.py:837-840. -/
def relatedE (W : CWorld σ) (cls typ : Cls) : EM σ Bool := do
  if typ ∈ W.mro cls then pure false
  else if !(← W.hasMro typ) then pure false
  else if ← W.isAlias typ then pure false
  else W.isSub cls typ

/-- `is_strict_base`, Lib/functools.py:844-848. -/
def strictBase (W : CWorld σ) (types : List Cls) (typ : Cls) : Bool :=
  types.any (fun other => typ != other && (W.mro other).contains typ)

/-- `found`, Lib/functools.py:855-858. -/
def foundE (W : CWorld σ) (cls : Cls) (types : List Cls) (typ : Cls) : EM σ (List (List Cls)) := do
  let subs ← W.subclasses typ
  let subs ← filterE (fun sub => if sub ∉ W.mro cls then W.isSub cls sub else pure false) subs
  pure (subs.map (fun sub => (W.mro sub).filter (fun s => types.contains s)))

/-- `for x in xs: if x not in acc: acc.append(x)`. -/
def addNew (acc xs : List Cls) : List Cls := xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc

/-- Lib/functools.py:859-867. `sort` is stable. -/
def extendMro (acc : List Cls) (typ : Cls) (found : List (List Cls)) : List Cls :=
  if found.isEmpty then acc ++ [typ]
  else (found.mergeSort (fun a b => decide (b.length ≤ a.length))).foldl addNew acc

/-- The loop at Lib/functools.py:853-867. -/
def growE (W : CWorld σ) (cls : Cls) (types : List Cls) : List Cls → List Cls → EM σ (List Cls)
  | acc, [] => pure acc
  | acc, typ :: rest => do
    let found ← foundE W cls types typ
    growE W cls types (extendMro acc typ found) rest

/-- `_compose_mro(cls, types)`. -/
def composeMroE (W : CWorld σ) (fuel : Nat) (cls : Cls) (types : List Cls) : EM σ (List Cls) := do
  let types ← filterE (relatedE W cls) types
  let types := types.filter (fun t => !strictBase W types t)
  let mro ← growE W cls types [] types
  c3MroE W fuel cls mro

/-- `typ` is unrelated, or already in the MRO, or neither, by the questions asked in the order of the source. -/
def Related (W : CWorld σ) (cls typ : Cls) (b : Bool) (s s' : σ) : Prop :=
  (typ ∈ W.mro cls ∧ b = false ∧ s' = s) ∨
  (typ ∉ W.mro cls ∧
    ((W.hasMro typ s = (.ok false, s') ∧ b = false) ∨
     ∃ s1, W.hasMro typ s = (.ok true, s1) ∧
      ((W.isAlias typ s1 = (.ok true, s') ∧ b = false) ∨
       ∃ s2, W.isAlias typ s1 = (.ok false, s2) ∧ W.isSub cls typ s2 = (.ok b, s'))))

/-- A subclass of an ABC counts when it is not in the MRO of `cls` and `cls` is a subclass of it. -/
def Useful (W : CWorld σ) (cls sub : Cls) (b : Bool) (s s' : σ) : Prop :=
  (sub ∈ W.mro cls ∧ b = false ∧ s' = s) ∨ (sub ∉ W.mro cls ∧ W.isSub cls sub s = (.ok b, s'))

/-- What the turn of `typ` adds to the list `acc`. `found` has, for each useful subclass of `typ`, in the order of
`__subclasses__()`, the types of the selection in its MRO. Without one, `typ` is appended, even when it is there. Otherwise
those of the longest lists come first, lists of one length in the order found, and each type is added unless it is there. -/
def Added (W : CWorld σ) (cls : Cls) (sel : List Cls) (typ : Cls) (acc acc' : List Cls) (s s' : σ) : Prop :=
  ∃ subs s1 useful, W.subclasses typ s = (.ok subs, s1) ∧ Picked (Useful W cls) subs useful s1 s' ∧
    let found := useful.map (fun sub => (W.mro sub).filter (fun x => decide (x ∈ sel)))
    (found = [] → acc' = acc ++ [typ]) ∧
    (found ≠ [] → ∃ sorted : List (List Cls), sorted.Perm found ∧ sorted.Pairwise (fun a b => b.length ≤ a.length) ∧
      (∀ n, sorted.filter (fun l => decide (l.length = n)) = found.filter (fun l => decide (l.length = n))) ∧
      acc' = addNew acc sorted.flatten)

inductive AllAdded (W : CWorld σ) (cls : Cls) (sel : List Cls) : List Cls → List Cls → List Cls → σ → σ → Prop
  | nil {acc s} : AllAdded W cls sel [] acc acc s s
  | cons {t ts a b c s s1 s'} : Added W cls sel t a b s s1 → AllAdded W cls sel ts b c s1 s' →
      AllAdded W cls sel (t :: ts) a c s s'

/-- `_compose_mro(cls, types)`, on every path.

* The types that are related are picked in the order of `types` (`Related`): not in `cls.__mro__`, with an `__mro__`, no
  `GenericAlias`, and `cls` a subclass. An exception of any of these questions, for any of the types, is the outcome.
* Those that are a strict base of another picked one are dropped, which leaves the selection.
* For each of the selection in order, the list to insert grows by `Added`; an exception of `__subclasses__()`, or of
  `issubclass(cls, sub)` for a subclass, is the outcome.
* The result is `_c3_mro(cls, abcs=mro)` for that list, in that order.
* `addNew` keeps a list without repeats so. So the list has a repeat only when a type without useful subclass is appended that
  an earlier turn had added, or that `types` had twice. -/
def ComposeMroIs (compose : {σ : Type} → CWorld σ → Nat → Cls → List Cls → EM σ (List Cls)) : Prop :=
  ∀ (σ : Type) (W : CWorld σ) (n : Nat) (cls : Cls) (types : List Cls) (s : σ),
    let r := compose W n cls types s
    (∀ pre typ post l s1, types = pre ++ typ :: post → Picked (Related W cls) pre l s s1 → typ ∉ W.mro cls →
      Stops (W.hasMro typ s1) r ∧
      ∀ s2, W.hasMro typ s1 = (.ok true, s2) → Stops (W.isAlias typ s2) r ∧
      ∀ s3, W.isAlias typ s2 = (.ok false, s3) → Stops (W.isSub cls typ s3) r) ∧
    ∀ rel s1, Picked (Related W cls) types rel s s1 →
    let sel := rel.filter (fun t => decide (¬ ∃ other ∈ rel, t ≠ other ∧ t ∈ W.mro other))
    (∀ pre typ post acc s2, sel = pre ++ typ :: post → AllAdded W cls sel pre [] acc s1 s2 →
      Stops (W.subclasses typ s2) r ∧
      ∀ subs s3, W.subclasses typ s2 = (.ok subs, s3) → ∀ p sub q l s4, subs = p ++ sub :: q →
        Picked (Useful W cls) p l s3 s4 → sub ∉ W.mro cls → Stops (W.isSub cls sub s4) r) ∧
    (∀ acc s2, AllAdded W cls sel sel [] acc s1 s2 → r = c3MroE W n cls acc s2) ∧
    (∀ acc l : List Cls, acc.Nodup → (addNew acc l).Nodup ∧ ∀ x, x ∈ addNew acc l ↔ x ∈ acc ∨ x ∈ l)

def ComposeMroBody : Prop := ComposeMroIs (fun {_} W n c l => composeMroE W n c l)

/-! ### Without ABCs -/

/-- The world of a real class hierarchy: nothing raises and the state is empty. -/
def quiet (bases mro : Cls → List Cls) (abc : Cls → Bool) : CWorld Unit where
  bases := bases
  mro := mro
  isSub a b := pure ((mro a).contains b)
  isAbc c := pure (abc c)
  hasMro _ := pure true
  isAlias _ := pure false
  subclasses _ := pure []

/-- "If no abcs are given, the algorithm works exactly like the built-in C3 linearization used for method resolution",
Lib/functools.py:786-787: when the built-in one, the merge of `[cls]`, the MROs of the bases and the list of the bases, gives
every class its `__mro__`, so does `_c3_mro` with enough fuel. -/
def C3MroLikeBuiltin : Prop :=
  ∀ (bases mro : Cls → List Cls) (abc : Cls → Bool),
    (∀ c, mergeAll ([[c]] ++ (bases c).map mro ++ [bases c]) = .ok (mro c)) →
    ∀ c, Gives (fun n => c3MroE (quiet bases mro abc) n c []) () (.ok (mro c), ())

end

end PyLean.CoreLibs.Functools.Eff
