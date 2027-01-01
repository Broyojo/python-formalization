import PyLean.CoreLibs.Ixc.Model

/-! What the functions of Ixc do (Python/import.c, CPython 3.15.2). `r` is always the answer with the state that is left. -/

namespace PyLean.CoreLibs.Ixc
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S : Type} [DecidableEq O]
/-- e is the first entry of the table with the key k: its value, or `none` when there is none -/
def First (t : Table O) (k : List Nat) (e : Option (Option (Val O))) : Prop :=
  ((∀ x ∈ t, x.1 ≠ k) → e = none) ∧ ∀ front v back, t = front ++ (k, v) :: back → (∀ x ∈ front, x.1 ≠ k) → e = some v
/-- t' is t with the value v in the first entry with the key k -/
def Changed (t : Table O) (k : List Nat) (v : Option (Val O)) (t' : Table O) : Prop :=
  ((∀ x ∈ t, x.1 ≠ k) → t' = t) ∧ ∀ front w back, t = front ++ (k, w) :: back → (∀ x ∈ front, x.1 ≠ k) → t' = front ++ (k, v) :: back
/-- The state with another m_base of one definition -/
def Rebased (d : Nat) (b : Base O) (s t : St O S) : Prop :=
  t.exc = s.exc ∧ t.table = s.table ∧ t.locked = s.locked ∧ t.out = s.out ∧ t.base d = b ∧ ∀ n, n ≠ d → t.base n = s.base n
variable (W : World O S)
def KeySays (a b : O) (sep : Nat) (s : St O S) (r : Option (List Nat) × St O S) : Prop :=
  let x := W.utf8 a s
  let y := W.utf8 b x.2
  (x.1 = none ∨ y.1 = none → r = (none, y.2)) ∧ ∀ p q, x.1 = some p → y.1 = some q →
    (W.memory (.key (p.length + q.length + 2)) y.2.out = true → r = (some (p ++ sep :: q), y.2)) ∧ (W.memory (.key (p.length + q.length + 2)) y.2.out = false → r = (none, W.noMemory y.2))
/-- What a look into the table for path and name finds: no table or no key, or the entry -/
def Looks (key : O → O → Nat → St O S → Option (List Nat) × St O S) (path name : O) (s : St O S) (no : St O S → Prop) (next : List Nat → Option (Option (Val O)) → St O S → Prop) : Prop :=
  (s.table = none → no s) ∧ ∀ t, s.table = some t → let k := key path name 58 s
    (k.1 = none → no k.2) ∧ ∀ x, k.1 = some x → ∀ e, First t x e → next x e k.2
/-- After a new value for the definition d has been taken, filled and stored, or a step has failed; `found` is whether the entry is there, with NULL as value -/
def AddSays (found : Bool) (key : Option (List Nat)) (d : Nat) (mInit : Option Nat) (mIndex : Int) (mDict : Option O) (origin : Nat) (old : Base O) (s : St O S) (r : Option (Option (Val O) × St O S)) : Prop :=
  (W.memory .value s.out = false → ∀ u, Rebased d old (W.noMemory s) u → r = some (none, { u with locked := false })) ∧
  (W.memory .value s.out = true →
    -- the old m_init and m_index come back, and m_copy is NULL
    let failed (s : St O S) : Prop := ∀ u, Rebased d { old with mCopy := none } s u → r = some (none, { u with locked := false })
    let filled (v : Val O) (b : Base O) (s : St O S) : Prop := ∀ u, Rebased d b s u →
      (found = true → ∀ t', (∀ t k, u.table = some t → key = some k → ∃ x, t' = some x ∧ Changed t k (some v) x) → (u.table = none ∨ key = none → t' = u.table) → r = some (some v, { u with table := t', locked := false })) ∧
      (found = false → (W.memory .entry u.out = false → failed (W.noMemory u)) ∧ (W.memory .entry u.out = true → (key = none → r = none) ∧
        ∀ k, key = some k → ∀ t', (u.table = none → t' = none) → (∀ t, u.table = some t → t' = some (t ++ [(k, some v)])) → r = some (some v, { u with table := t', locked := false })))
    (mDict = none → filled ⟨d, mInit, mIndex, none, origin⟩ ⟨mInit, mIndex, (s.base d).mCopy⟩ s) ∧
    ∀ x, mDict = some x → let c := W.copyDict x s
      (c.1 = none → failed c.2) ∧ ∀ y, c.1 = some y → filled ⟨d, mInit, mIndex, some (y, W.interpId c.2.out), origin⟩ ⟨mInit, mIndex, some y⟩ c.2)
end

structure Fns where
  acquire : ∀ {O S : Type}, St O S → St O S
  release : ∀ {O S : Type}, St O S → St O S
  alloc : ∀ {O S : Type}, World O S → St O S → Option (Val O) × St O S
  index : ∀ {O : Type}, Val O → Int
  fixup : ∀ {O S : Type}, Val O → St O S → St O S
  restore : ∀ {O S : Type}, Nat → Base O → St O S → St O S
  delDef : ∀ {O S : Type}, Val O → St O S → St O S
  initDict : ∀ {O S : Type}, World O S → Val O → Option O → St O S → (Int × Val O) × St O S
  delDict : ∀ {O : Type}, Val O → Val O
  core : ∀ {O S : Type} [DecidableEq O], World O S → O → O → S → Option O
  isCore : ∀ {O S : Type} [DecidableEq O], World O S → O → O → Int
  getDict : ∀ {O S : Type} [DecidableEq O], World O S → Val O → O → O → St O S → Option O
  delValue : ∀ {O S : Type}, Option (Val O) → St O S → St O S
  kind : ∀ {O S : Type}, World O S → Option Nat → Bool → St O S → Nat
  key : ∀ {O S : Type}, World O S → O → O → Nat → St O S → Option (List Nat) × St O S
  hash : ∀ {O S : Type}, World O S → List Nat → Nat
  compare' : List Nat → List Nat → Int
  nextMatch : ∀ {O : Type}, Nat → Option (Val O) → Option (Val O) → Int × Option (Val O)
  findDef : ∀ {O : Type}, Nat → Table O → Option (Val O)
  init : ∀ {O S : Type}, World O S → St O S → Int × St O S
  find : ∀ {O S : Type}, World O S → Bool → O → O → St O S → Option (Option (Val O)) × Option (List Nat) × St O S
  get : ∀ {O S : Type}, World O S → O → O → St O S → Option (Val O) × St O S
  set : ∀ {O S : Type}, World O S → O → O → Nat → Option Nat → Int → Option O → Nat → St O S → Option (Option (Val O) × St O S)
  delete : ∀ {O S : Type}, World O S → O → O → St O S → St O S
  clearAll : ∀ {O S : Type}, St O S → Option (St O S)
def fns : Fns := ⟨acquire_, release_, alloc_, index_, fixup_, restore_, delDef_, initDict_, delDict_, core_, isCore_, getDict_, delValue_, kind_, key_, hash_, compare_, nextMatch_, findDef_, init_, find_, get_, set_, delete_, clearAll_⟩

structure Law (F : Fns) : Prop where
  acquire : ∀ {O S : Type} (s : St O S), F.acquire s = { s with locked := true }
  release : ∀ {O S : Type} (s : St O S), F.release s = { s with locked := false }
  alloc : ∀ {O S : Type} (W : World O S) s, (W.memory .value s.out = true → F.alloc W s = (some ⟨0, none, 0, none, 0⟩, s)) ∧ (W.memory .value s.out = false → F.alloc W s = (none, W.noMemory s))
  index : ∀ {O : Type} (v : Val O), F.index v = v.mIndex
  fixup : ∀ {O S : Type} (v : Val O) (s : St O S), (v.mDict = none → Rebased v.definition ⟨v.mInit, v.mIndex, (s.base v.definition).mCopy⟩ s (F.fixup v s)) ∧
    ∀ c i, v.mDict = some (c, i) → Rebased v.definition ⟨v.mInit, v.mIndex, some c⟩ s (F.fixup v s)
  restore : ∀ {O S : Type} d old (s : St O S), Rebased d old s (F.restore d old s)
  delDef : ∀ {O S : Type} (v : Val O) (s : St O S), Rebased v.definition ⟨(s.base v.definition).mInit, (s.base v.definition).mIndex, none⟩ s (F.delDef v s)
  initDict : ∀ {O S : Type} (W : World O S) v s, F.initDict W v none s = ((0, v), s) ∧ ∀ d, let c := W.copyDict d s
    (c.1 = none → F.initDict W v (some d) s = ((-1, v), c.2)) ∧ ∀ x, c.1 = some x → F.initDict W v (some d) s = ((0, { v with mDict := some (x, W.interpId c.2.out) }), c.2)
  delDict : ∀ {O : Type} (v : Val O), F.delDict v = { v with mDict := none }
  core : ∀ {O S : Type} [DecidableEq O] (W : World O S) name path s, (path = name → W.isText name (cs "sys") = true → F.core W name path s = some (W.sysCopy s)) ∧
    (path = name → W.isText name (cs "sys") = false → W.isText name (cs "builtins") = true → F.core W name path s = some (W.builtinsCopy s)) ∧
    (path ≠ name ∨ W.isText name (cs "sys") = false ∧ W.isText name (cs "builtins") = false → F.core W name path s = none)
  isCore : ∀ {O S : Type} [DecidableEq O] (W : World O S) name path, (path = name ∧ (W.isText name (cs "sys") = true ∨ W.isText name (cs "builtins") = true) → F.isCore W name path = 1) ∧
    (path ≠ name ∨ W.isText name (cs "sys") = false ∧ W.isText name (cs "builtins") = false → F.isCore W name path = 0)
  getDict : ∀ {O S : Type} [DecidableEq O] (W : World O S) v name path s, (v.origin = 1 → F.getDict W v name path s = F.core W name path s.out) ∧ (v.origin ≠ 1 → F.getDict W v name path s = (s.base v.definition).mCopy)
  delValue : ∀ {O S : Type} (s : St O S), F.delValue none s = s ∧ ∀ v, F.delValue (some v) s = F.delDef v s
  kind : ∀ {O S : Type} (W : World O S) check s, F.kind W none check s = 1 ∧ ∀ d, (W.hasSlots d s.out = true → F.kind W (some d) check s = 2) ∧ (W.hasSlots d s.out = false →
    (check = true ∧ W.size d s.out = -1 ∨ (s.base d).mInit ≠ none → F.kind W (some d) check s = 1) ∧ ((check = false ∨ W.size d s.out ≠ -1) → (s.base d).mInit = none → F.kind W (some d) check s = 0))
  key : ∀ {O S : Type} (W : World O S) a b sep s, KeySays W a b sep s (F.key W a b sep s)
  hash : ∀ {O S : Type} (W : World O S) k, F.hash W k = W.hashBuffer k
  compare' : ∀ a b, (a = b → F.compare' a b = 1) ∧ (a ≠ b → F.compare' a b = 0)
  nextMatch : ∀ {O : Type} d (m : Option (Val O)), F.nextMatch d none m = (0, m) ∧ ∀ v, (v.definition = d → F.nextMatch d (some v) m = (1, some v)) ∧ (v.definition ≠ d → F.nextMatch d (some v) m = (0, m))
  /-- the first entry whose value has NULL as definition, for any d -/
  findDef : ∀ {O : Type} d (t : Table O), ((∀ x ∈ t, ∀ v, x.2 = some v → v.definition ≠ 0) → F.findDef d t = none) ∧
    ∀ (front : Table O) k v back, t = front ++ (k, some v) :: back → (∀ x ∈ front, ∀ w, x.2 = some w → w.definition ≠ 0) → v.definition = 0 → F.findDef d t = some v
  init : ∀ {O S : Type} (W : World O S) s, (W.memory .table s.out = true → F.init W s = (0, { s with table := some [] })) ∧ (W.memory .table s.out = false → F.init W s = (-1, W.noMemory { s with table := none }))
  find : ∀ {O S : Type} (W : World O S) wants path name s, let r := F.find W wants path name s
    Looks (F.key W) path name s (fun s => r = (none, none, s)) fun k e s => (wants = true → r = (e, some k, s)) ∧ (wants = false → r = (e, none, s))
  get : ∀ {O S : Type} (W : World O S) path name s, let r := F.get W path name s
    Looks (F.key W) path name { s with locked := true } (fun s => r = (none, { s with locked := false })) fun _ e s =>
      (e = none ∨ e = some none → r = (none, { s with locked := false })) ∧ ∀ v, e = some (some v) → r = (some v, { s with locked := false })
  set : ∀ {O S : Type} (W : World O S) path name d mInit mIndex mDict origin s, let r := F.set W path name d mInit mIndex mDict origin s
    let old := s.base d
    let go (s : St O S) : Prop := Looks (F.key W) path name s (fun s => AddSays W false none d mInit mIndex mDict origin old s r) fun k e s =>
      (∀ v, e = some (some v) → r = some (some v, { s with locked := false })) ∧ (e = some none → AddSays W true (some k) d mInit mIndex mDict origin old s r) ∧ (e = none → AddSays W false (some k) d mInit mIndex mDict origin old s r)
    (s.table ≠ none → go { s with locked := true }) ∧
    (s.table = none → (W.memory .table s.out = true → go { s with locked := true, table := some [] }) ∧
      (W.memory .table s.out = false → ∀ u, Rebased d old (W.noMemory { s with locked := true }) u → r = some (none, { u with locked := false })))
  delete : ∀ {O S : Type} (W : World O S) path name s, let r := F.delete W path name s
    Looks (F.key W) path name { s with locked := true } (fun s => r = { s with locked := false }) fun k e u =>
      (e = none ∨ e = some none → r = { u with locked := false }) ∧
      ∀ v, e = some (some v) → ∀ t t', s.table = some t → Changed t k none t' → r = { F.delDef v { u with table := some t' } with locked := false }
  /-- each definition of a value in the table loses its m_copy -/
  clearAll : ∀ {O S : Type} (s : St O S), (s.table = none → F.clearAll s = none) ∧ ∀ t, s.table = some t → ∃ u, F.clearAll s = some u ∧ u.table = none ∧ u.exc = s.exc ∧ u.locked = s.locked ∧ u.out = s.out ∧
    ∀ d, ((∃ x ∈ t, ∃ v, x.2 = some v ∧ v.definition = d) → u.base d = { s.base d with mCopy := none }) ∧ ((∀ x ∈ t, ∀ v, x.2 = some v → v.definition ≠ d) → u.base d = s.base d)
end PyLean.CoreLibs.Ixc
