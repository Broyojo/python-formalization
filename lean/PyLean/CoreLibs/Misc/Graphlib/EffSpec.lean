import PyLean.CoreLibs.Misc.Graphlib.Eff

/-!
What the methods of `Eff.lean` do, for every world. `R` is always the whole outcome: result or exception, with the sorter and
the state that it leaves. A statement follows the lookups in their order; an exception of one is `R`, with the sorter as it is
at that point.
-/

namespace PyLean.CoreLibs.Misc.Graphlib.Eff

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref)

section
variable {σ τ α β : Type}

/-- `r` is the outcome of the next step: its exception is `R`, and after a value `k` holds. -/
def Then (r : Except Exc α × τ) (R : Except Exc β × τ) (k : α → τ → Prop) : Prop :=
  (∀ e s, r = (.error e, s) → R = (.error e, s)) ∧ ∀ a s, r = (.ok a, s) → k a s

/-- The next step looks `node` up in a dict or set with these keys (`World.lookup`: the hash, with the texts of an
unhashable node, then the keys). `put` completes the state. -/
def FindThen (W : World σ) (c : Box) (keys : List Ref) (node : Ref) (s : σ) (put : σ → τ) (R : Except Exc β × τ)
    (k : Option (Fin keys.length) → σ → Prop) : Prop :=
  (∀ e s', W.lookup c keys node s = (.error e, s') → R = (.error (.py e), put s')) ∧
  ∀ o s', W.lookup c keys node s = (.ok o, s') → k o s'

/-- The same for `d[node]`: finding none is a `KeyError`. -/
def KeyThen (W : World σ) (keys : List Ref) (node : Ref) (s : σ) (put : σ → τ) (R : Except Exc β × τ)
    (k : Fin keys.length → σ → Prop) : Prop :=
  FindThen W .dict keys node s put R fun o s' => (o = none → R = (.error (.keyError node), put s')) ∧ ∀ i, o = some i → k i s'

/-- The next step is `repr(node)`. -/
def ReprThen (W : World σ) (node : Ref) (s : σ) (put : σ → τ) (R : Except Exc β × τ) (k : String → σ → Prop) : Prop :=
  (∀ e s', W.repr node s = (.error e, s') → R = (.error (.py e), put s')) ∧ ∀ t s', W.repr node s = (.ok t, s') → k t s'

/-! ### `_get_nodeinfo`, `add`, `__init__` -/

/-- The next step is `_get_nodeinfo(node)`. A node that is found: its position, and nothing changes. One that is not: a new
`_NodeInfo`, without predecessors and successors, at the end; or, when the second lookup does find a key, in the place of the
`_NodeInfo` of that key. -/
def InfoThen (W : World σ) (node : Ref) (S : Sorter) (s : σ) (R : Except Exc β × (Sorter × σ))
    (k : Nat → Sorter → σ → Prop) : Prop :=
  FindThen W .dict (keysOf S.node2info) node s (S, ·) R fun o s1 =>
    (∀ i, o = some i → k i S s1) ∧
    (o = none → FindThen W .dict (keysOf S.node2info) node s1 (S, ·) R fun o s2 =>
      (o = none → k S.node2info.length { S with node2info := S.node2info ++ [(node, ⟨node, 0, []⟩)] } s2) ∧
      (∀ i, o = some i → k i { S with node2info := onInfo S.node2info i fun _ => ⟨node, 0, []⟩ } s2))

/-- `_get_nodeinfo(node)` returns that `_NodeInfo` (its position), in the sorter so changed. -/
def NodeinfoIs (f : {σ : Type} → World σ → Ref → SM σ Nat) : Prop :=
  ∀ (σ : Type) (W : World σ) (node : Ref) (S : Sorter) (s : σ),
    InfoThen W node S s (f W node (S, s)) fun i S' s' => f W node (S, s) = (.ok i, (S', s'))

/-- `node` is appended to the successors of each of `preds`, in order, a predecessor that is new being added last. -/
def EdgesThen (W : World σ) (node : Ref) (R : Except Exc Unit × (Sorter × σ)) : List Ref → Sorter → σ → Prop
  | [], S, s => R = (.ok (), (S, s))
  | pred :: preds, S, s => InfoThen W pred S s R fun i S s =>
    EdgesThen W node R preds
      { S with node2info := onInfo S.node2info i fun x => { x with successors := x.successors ++ [node] } } s

/-- `add(node, *preds)`. After `prepare()` it is refused. Otherwise `node` has `len(preds)` more predecessors, all at once,
and then come the edges. An exception half way keeps what was done. -/
def AddIs (f : {σ : Type} → World σ → Ref → List Ref → SM σ Unit) : Prop :=
  ∀ (σ : Type) (W : World σ) (node : Ref) (preds : List Ref) (S : Sorter) (s : σ),
    (S.ready ≠ none →
      f W node preds (S, s) = (.error (.py (.valueError "Nodes cannot be added after a call to prepare()")), (S, s))) ∧
    (S.ready = none → InfoThen W node S s (f W node preds (S, s)) fun i S' s' =>
      EdgesThen W node (f W node preds (S, s)) preds
        { S' with node2info := onInfo S'.node2info i fun x => { x with npredecessors := x.npredecessors + preds.length } } s')

/-- The loop over `graph.items()`: the next item, its two parts, `self.add`, the predecessors, and only then the call. -/
def ItemsThen (W : World σ) (I : InitWorld σ) (R : Except Exc Unit × (Sorter × σ)) : Nat → Sorter × σ → Prop
  | 0, s => R = (.error .fuel, s)
  | fuel + 1, s => Then (I.next s) R fun o s =>
    (o = none → R = (.ok (), s)) ∧
    ∀ item, o = some item → Then (I.unpack item s) R fun p s => Then (I.getAdd s) R fun g s =>
      Then (I.star p.2 s) R fun preds s =>
        (g = none → Then (addE W p.1 preds s) R fun _ s => ItemsThen W I R fuel s) ∧
        (∀ g', g = some g' → Then (I.callAdd g' p.1 preds s) R fun _ s => ItemsThen W I R fuel s)

/-- `__init__(graph)`, on a new object or one in use: no nodes, `_ready_nodes` is `None`, both counters are 0; then nothing
for `None`, and for another graph the loop. -/
def InitIs (f : {σ : Type} → World σ → InitWorld σ → Nat → Bool → SM σ Unit) : Prop :=
  ∀ (σ : Type) (W : World σ) (I : InitWorld σ) (fuel : Nat) (S : Sorter) (s : σ),
    f W I fuel true (S, s) = (.ok (), (⟨[], none, 0, 0⟩, s)) ∧
    Then (I.items (⟨[], none, 0, 0⟩, s)) (f W I fuel false (S, s)) fun _ s' => ItemsThen W I (f W I fuel false (S, s)) fuel s'

/-! ### `get_ready`, `done` -/

/-- Each of `nodes` in turn is looked up and marked as passed out. -/
def MarksThen (W : World σ) (R : Except Exc β × (Sorter × σ)) (k : Sorter → σ → Prop) : List Ref → Sorter → σ → Prop
  | [], S, s => k S s
  | node :: nodes, S, s => KeyThen W (keysOf S.node2info) node s (S, ·) R fun i s =>
    MarksThen W R k nodes { S with node2info := onInfo S.node2info i fun x => { x with npredecessors := -1 } } s

/-- `get_ready()`: refused before `prepare()`. Otherwise the ready nodes, in their order; each is marked; then there are none
ready, and `_npassedout` is larger by their number. After an exception of a lookup the nodes before it are marked, and
nothing else is changed. -/
def GetReadyIs (f : {σ : Type} → World σ → SM σ (List Ref)) : Prop :=
  ∀ (σ : Type) (W : World σ) (S : Sorter) (s : σ),
    (S.ready = none → f W (S, s) = (.error (.py (.valueError "prepare() must be called first")), (S, s))) ∧
    (∀ l, S.ready = some l → MarksThen W (f W (S, s)) (fun S' s' =>
      f W (S, s) = (.ok l, ({ S' with ready := some [], npassedout := S.npassedout + l.length }, s'))) l S s)

/-- Each successor in turn is looked up and has one predecessor less; one that has none left is appended to the ready
nodes. -/
def ReleaseThen (W : World σ) (R : Except Exc β × (Sorter × σ)) (k : Sorter → σ → Prop) : List Ref → Sorter → σ → Prop
  | [], S, s => k S s
  | x :: xs, S, s => KeyThen W (keysOf S.node2info) x s (S, ·) R fun j s =>
    ReleaseThen W R k xs
      { S with
        node2info := onInfo S.node2info j fun i => { i with npredecessors := i.npredecessors - 1 }
        ready := if (infoAt S.node2info j).npredecessors = 1 then S.ready.map (· ++ [x]) else S.ready } s

/-- The nodes of a call of `done`, one after the other. -/
def DoneThen (W : World σ) (R : Except Exc Unit × (Sorter × σ)) : List Ref → Sorter → σ → Prop
  | [], S, s => R = (.ok (), (S, s))
  | node :: nodes, S, s =>
    let refuse := fun (e : String → PyExc) (s : σ) =>
      ReprThen W node s (S, ·) R fun t s => R = (.error (.py (e t)), (S, s))
    FindThen W .dict (keysOf S.node2info) node s (S, ·) R fun o s =>
      (o = none → refuse (fun t => .valueError s!"node {t} was not added using add()") s) ∧
      ∀ i, o = some i →
        let n := (infoAt S.node2info i).npredecessors
        (0 ≤ n → refuse (fun t => .valueError s!"node {t} was not passed out (still not ready)") s) ∧
        (n = -2 → refuse (fun t => .valueError s!"node {t} was already marked done") s) ∧
        (n < -2 → refuse (fun t => .assertionError s!"node {t}: unknown status {n}") s) ∧
        (n = -1 → ReleaseThen W R (fun S s => DoneThen W R nodes { S with nfinished := S.nfinished + 1 } s)
          (infoAt S.node2info i).successors
          { S with node2info := onInfo S.node2info i fun x => { x with npredecessors := -2 } } s)

/-- `done(*nodes)`: refused before `prepare()`; otherwise the nodes in turn. The first bad one is the outcome, and the nodes
before it stay done. -/
def DoneIs (f : {σ : Type} → World σ → List Ref → SM σ Unit) : Prop :=
  ∀ (σ : Type) (W : World σ) (nodes : List Ref) (S : Sorter) (s : σ),
    (S.ready = none → f W nodes (S, s) = (.error (.py (.valueError "prepare() must be called first")), (S, s))) ∧
    (S.ready ≠ none → DoneThen W (f W nodes (S, s)) nodes S s)

/-! ### Proofs -/

theorem bind_run (m : XM τ α) (f : α → XM τ β) (s : τ) : (m >>= f) s =
    match m s with
    | (.error e, s) => (.error e, s)
    | (.ok a, s) => f a s := rfl
theorem pure_run (a : α) (s : τ) : (pure a : XM τ α) s = (.ok a, s) := rfl

theorem bind_ok {m : XM τ α} {f : α → XM τ β} {s s' : τ} {a : α} (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by
  rw [bind_run, h]
theorem bind_err {m : XM τ α} {f : α → XM τ β} {s s' : τ} {e : Exc} (h : m s = (.error e, s')) :
    (m >>= f) s = (.error e, s') := by rw [bind_run, h]

theorem then_run {m : XM τ α} {f : α → XM τ β} {s : τ} {R : Except Exc β × τ} {k : α → τ → Prop} (hR : R = (m >>= f) s)
    (h : ∀ a s', m s = (.ok a, s') → R = f a s' → k a s') : Then (m s) R k :=
  ⟨fun _ _ he => hR.trans (bind_err he), fun a s' ha => h a s' ha (hR.trans (bind_ok ha))⟩

theorem look_err {W : World σ} {c : Box} {keys : List Ref} {node : Ref} {s s' : σ} {e : PyExc}
    (h : W.lookup c keys node s = (.error e, s')) : look W c keys node s = (.error (.py e), s') := by
  simp only [look, user, bind_run, h]
theorem look_ok {W : World σ} {c : Box} {keys : List Ref} {node : Ref} {s s' : σ} {o : Option (Fin keys.length)}
    (h : W.lookup c keys node s = (.ok o, s')) : look W c keys node s = (.ok (o.map (·.val)), s') := by
  simp only [look, user, bind_run, h, pure_run]
theorem lookKey_none {W : World σ} {keys : List Ref} {node : Ref} {s s' : σ} (h : W.lookup .dict keys node s = (.ok none, s')) :
    lookKey W keys node s = (.error (.keyError node), s') := by
  simp only [lookKey, bind_run, look_ok h]; rfl
theorem lookKey_some {W : World σ} {keys : List Ref} {node : Ref} {s s' : σ} {i : Fin keys.length}
    (h : W.lookup .dict keys node s = (.ok (some i), s')) : lookKey W keys node s = (.ok i.val, s') := by
  simp only [lookKey, bind_run, look_ok h]; rfl
theorem lookKey_err {W : World σ} {keys : List Ref} {node : Ref} {s s' : σ} {e : PyExc}
    (h : W.lookup .dict keys node s = (.error e, s')) : lookKey W keys node s = (.error (.py e), s') := by
  simp only [lookKey, bind_run, look_err h]

theorem out_run {m : XM σ α} {S : Sorter} {s s' : σ} {r : Except Exc α} (h : m s = (r, s')) :
    out m (S, s) = (r, (S, s')) := by simp only [out, h]

theorem find_run {W : World σ} {c : Box} {keys : List Ref} {node : Ref} {S : Sorter} {s : σ} {f : Option Nat → SM σ β}
    {R : Except Exc β × (Sorter × σ)} {k : Option (Fin keys.length) → σ → Prop}
    (hR : R = (out (look W c keys node) >>= f) (S, s))
    (h : ∀ o s', R = f (o.map (·.val)) (S, s') → k o s') : FindThen W c keys node s (S, ·) R k :=
  ⟨fun _ _ he => hR.trans (bind_err (out_run (look_err he))), fun o s' ho => h o s' (hR.trans (bind_ok (out_run (look_ok ho))))⟩

theorem key_run {W : World σ} {keys : List Ref} {node : Ref} {S : Sorter} {s : σ} {f : Nat → SM σ β}
    {R : Except Exc β × (Sorter × σ)} {k : Fin keys.length → σ → Prop}
    (hR : R = (out (lookKey W keys node) >>= f) (S, s))
    (h : ∀ i s', R = f i.val (S, s') → k i s') : KeyThen W keys node s (S, ·) R k :=
  ⟨fun _ _ he => hR.trans (bind_err (out_run (lookKey_err he))),
   fun o s' ho => ⟨fun hn => hR.trans (bind_err (out_run (lookKey_none (hn ▸ ho)))),
    fun i hi => h i s' (hR.trans (bind_ok (out_run (lookKey_some (hi ▸ ho)))))⟩⟩

theorem repr_run {W : World σ} {node : Ref} {S : Sorter} {s : σ} {f : String → SM σ β} {R : Except Exc β × (Sorter × σ)}
    {k : String → σ → Prop} (hR : R = (out (user (W.repr node)) >>= f) (S, s))
    (h : ∀ t s', R = f t (S, s') → k t s') : ReprThen W node s (S, ·) R k :=
  ⟨fun e s' he => hR.trans (bind_err (out_run (by simp only [user, he]))),
   fun t s' ht => h t s' (hR.trans (bind_ok (out_run (by simp only [user, ht]))))⟩

theorem bind_assoc' {γ : Type} (m : XM τ α) (f : α → XM τ β) (g : β → XM τ γ) (s : τ) :
    ((m >>= f) >>= g) s = (m >>= fun a => f a >>= g) s := by
  simp only [bind_run]
  rcases m s with ⟨_ | _, _⟩ <;> rfl

theorem nodeinfo_run {W : World σ} {node : Ref} {S : Sorter} {s : σ} {f : Nat → SM σ β} {R : Except Exc β × (Sorter × σ)}
    {k : Nat → Sorter → σ → Prop} (hR : R = (getNodeinfo W node >>= f) (S, s))
    (h : ∀ i S' s', R = f i (S', s') → k i S' s') : InfoThen W node S s R k := by
  have hR : R = (out (look W .dict (keysOf S.node2info) node) >>= fun o => (match o with
      | some i => pure i
      | none => do
        match ← out (look W .dict (keysOf S.node2info) node) with
        | some i => do updInfo i fun _ => Info.new node; pure i
        | none => do
          upd fun S => { S with node2info := S.node2info ++ [(node, Info.new node)] }
          pure S.node2info.length : SM σ Nat) >>= f) (S, s) := by
    rw [hR, ← bind_assoc']; rfl
  refine find_run hR fun o s1 h1 => ⟨fun i hi => ?_, fun hn => ?_⟩
  · subst hi; exact h _ _ _ h1
  · subst hn
    have h1 := h1.trans (bind_assoc' _ _ _ _)
    refine find_run h1 fun o s2 h2 => ⟨fun hn => ?_, fun i hi => ?_⟩
    · subst hn; exact h _ _ _ h2
    · subst hi; exact h _ _ _ h2

/-- `_get_nodeinfo`. -/
def NodeinfoBody : Prop := NodeinfoIs getNodeinfo
theorem nodeinfoBody_proven : NodeinfoBody := fun σ W node S s => by
  refine nodeinfo_run (f := pure) ?_ fun i S' s' h => h
  simp only [bind_run, pure_run]
  rcases getNodeinfo W node (S, s) with ⟨_ | _, _⟩ <;> rfl

theorem edges_run {W : World σ} {node : Ref} {R : Except Exc Unit × (Sorter × σ)} : ∀ (preds : List Ref) (S : Sorter) (s : σ),
    R = each (fun pred => do
      let predInfo ← getNodeinfo W pred
      updInfo predInfo fun i => { i with successors := i.successors ++ [node] }) preds (S, s) →
    EdgesThen W node R preds S s
  | [], _, _, h => h
  | _ :: preds, _, _, h => nodeinfo_run (h.trans (bind_assoc' _ _ _ _)) fun _ _ _ h => edges_run preds _ _ h

/-- `TopologicalSorter.add`. -/
def AddBody : Prop := AddIs addE
theorem addBody_proven : AddBody := fun σ W node preds S s => by
  constructor
  · intro h
    have : S.ready.isSome = true := by cases hr : S.ready <;> simp_all
    simp only [addE, bind_run, get, this, if_true]; rfl
  · intro h
    refine nodeinfo_run (f := fun i => (do
      updInfo i fun i => { i with npredecessors := i.npredecessors + preds.length }
      each (fun pred => do
        let predInfo ← getNodeinfo W pred
        updInfo predInfo fun i => { i with successors := i.successors ++ [node] }) preds : SM σ Unit)) ?_
      fun i S' s' h => edges_run preds _ _ h
    simp only [addE, bind_run, get, h, Option.isSome_none, Bool.false_eq_true, if_false]

theorem items_run {W : World σ} {I : InitWorld σ} {R : Except Exc Unit × (Sorter × σ)} : ∀ (fuel : Nat) (s : Sorter × σ),
    R = initLoop W I fuel s → ItemsThen W I R fuel s
  | 0, _, h => h
  | fuel + 1, s, h => by
    refine then_run h fun o s1 _ h1 => ⟨fun hn => ?_, fun item hi => ?_⟩
    · subst hn; exact h1
    · subst hi
      refine then_run h1 fun p s2 _ h2 => then_run h2 fun g s3 _ h3 => then_run h3 fun preds s4 _ h4 => ⟨fun hg => ?_, fun g' hg => ?_⟩
      · subst hg; exact then_run h4 fun _ s5 _ h5 => items_run fuel s5 h5
      · subst hg; exact then_run h4 fun _ s5 _ h5 => items_run fuel s5 h5

/-- `TopologicalSorter.__init__`. -/
def InitBody : Prop := InitIs initE
theorem initBody_proven : InitBody := fun _ _ _ fuel _ _ =>
  ⟨rfl, then_run (R := _) rfl fun _ s' _ h => items_run fuel s' h⟩

theorem keysOf_onInfo (m : N2I) (i : Nat) (f : Info → Info) : keysOf (onInfo m i f) = keysOf m := by
  unfold keysOf onInfo
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.getElem?_modify]
  by_cases h : i = j
  · subst h; cases m[i]? <;> simp
  · simp [h]

theorem infoAt_onInfo {m : N2I} {i : Nat} (f : Info → Info) (h : i < m.length) : infoAt (onInfo m i f) i = f (infoAt m i) := by
  simp [infoAt, onInfo, List.getElem?_modify, List.getElem?_eq_getElem h]

theorem marks_run {W : World σ} {keys : List Ref} {f : Unit → SM σ β} {R : Except Exc β × (Sorter × σ)} {k : Sorter → σ → Prop} :
    ∀ (nodes : List Ref) (S : Sorter) (s : σ), keysOf S.node2info = keys →
      R = (each (fun node => do
        let i ← out (lookKey W keys node)
        updInfo i fun i => { i with npredecessors := -1 }) nodes >>= f) (S, s) →
      (∀ S' s', S'.npassedout = S.npassedout → R = f () (S', s') → k S' s') → MarksThen W R k nodes S s
  | [], S, s, _, h, hk => hk S s rfl h
  | _ :: nodes, S, s, hS, h, hk => by
    subst hS
    refine key_run ((h.trans (bind_assoc' _ _ _ _)).trans (bind_assoc' _ _ _ _)) fun i s' h1 => ?_
    exact marks_run nodes _ s' (by dsimp only; exact keysOf_onInfo _ _ _) h1 hk

/-- `TopologicalSorter.get_ready`. -/
def GetReadyBody : Prop := GetReadyIs getReadyE
theorem getReadyBody_proven : GetReadyBody := fun σ W S s => by
  refine ⟨fun h => ?_, fun l h => ?_⟩
  · simp only [getReadyE, bind_run, get, h]; rfl
  · refine marks_run (f := fun _ => (do
      upd fun S => { S with ready := some [], npassedout := S.npassedout + l.length }
      pure l : SM σ (List Ref))) l S s rfl ?_ fun S' s' hp h => ?_
    · simp only [getReadyE, bind_run, get, h]
    · rw [h, ← hp]; rfl

theorem release_run {W : World σ} {keys : List Ref} {f : Unit → SM σ β} {R : Except Exc β × (Sorter × σ)}
    {k : Sorter → σ → Prop} : ∀ (xs : List Ref) (S : Sorter) (s : σ), keysOf S.node2info = keys →
      R = (each (fun successor => do
        let j ← out (lookKey W keys successor)
        updInfo j fun i => { i with npredecessors := i.npredecessors - 1 }
        let S ← get
        if (infoAt S.node2info j).npredecessors = 0 then upd fun S => { S with ready := S.ready.map (· ++ [successor]) }
        else pure ()) xs >>= f) (S, s) →
      (∀ S' s', R = f () (S', s') → k S' s') → ReleaseThen W R k xs S s
  | [], S, s, _, h, hk => hk S s h
  | x :: xs, S, s, hS, h, hk => by
    subst hS
    refine key_run ((h.trans (bind_assoc' _ _ _ _)).trans (bind_assoc' _ _ _ _)) fun j s' h1 => ?_
    have hj : j.val < S.node2info.length := by have := j.isLt; simpa [keysOf] using this
    refine release_run (keys := keysOf S.node2info) xs _ s' (by dsimp only; exact keysOf_onInfo _ _ _) ?_ hk
    rw [h1]
    simp only [bind_run, updInfo, upd, get, infoAt_onInfo _ hj]
    by_cases hp : (infoAt S.node2info j).npredecessors = 1
    · rw [if_pos hp, if_pos (by omega)]; rfl
    · rw [if_neg hp, if_neg (by omega)]; rfl

theorem done_run {W : World σ} {R : Except Exc Unit × (Sorter × σ)} : ∀ (nodes : List Ref) (S : Sorter) (s : σ),
    R = each (doneOne W) nodes (S, s) → DoneThen W R nodes S s
  | [], _, _, h => h
  | node :: nodes, S, s, h => by
    have h : R = ((out (look W .dict (keysOf S.node2info) node) >>= _) >>= _) (S, s) := h
    refine find_run (h.trans (bind_assoc' _ _ _ _)) fun o s1 h1 => ⟨fun hn => ?_, fun i hi => ?_⟩
    · subst hn
      exact repr_run (h1.trans (bind_assoc' _ _ _ _)) fun t s2 h2 => h2
    · subst hi
      dsimp only [Option.map] at h1
      refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
      · rw [if_pos (by omega), if_pos (by omega)] at h1
        exact repr_run (h1.trans (bind_assoc' _ _ _ _)) fun t s2 h2 => h2
      · rw [if_pos (by omega), if_neg (by omega), if_pos hp] at h1
        exact repr_run (h1.trans (bind_assoc' _ _ _ _)) fun t s2 h2 => h2
      · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)] at h1
        exact repr_run (h1.trans (bind_assoc' _ _ _ _)) fun t s2 h2 => h2
      · rw [if_neg (by omega)] at h1
        refine release_run _ _ s1 (by dsimp only; exact keysOf_onInfo _ _ _) ((h1.trans (bind_assoc' _ _ _ _)).trans (bind_assoc' _ _ _ _)) ?_
        exact fun S' s' h2 => done_run nodes _ s' h2

/-- `TopologicalSorter.done`. -/
def DoneBody : Prop := DoneIs doneE
theorem doneBody_proven : DoneBody := fun σ W nodes S s => by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [doneE, bind_run, get, h]; rfl
  · obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 h
    refine done_run nodes S s ?_
    simp only [doneE, bind_run, get, hl]

end

end PyLean.CoreLibs.Misc.Graphlib.Eff
