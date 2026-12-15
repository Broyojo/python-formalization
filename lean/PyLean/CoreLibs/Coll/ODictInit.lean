import PyLean.CoreLibs.Coll.ODictInitM
import PyLean.CoreLibs.Coll.ODictObj
import PyLean.CoreLibs.Coll.Diff
import PyLean.CoreLibs.Coll.CounterXor

/-!
Whole-body laws of the pure-Python `OrderedDict.__init__`, `__ior__`, `__or__`, `__ror__` (ODictInitM.lean):
for every class (every `__setitem__`, `update`, constructor a subclass may define) the order in which the body
calls them and what it returns; and for `OrderedDict` itself the exact storage, link order and exception, over
every argument whose iteration, `keys()`, `[key]`, unpacking or `hash()` may raise.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.Coll

open PyLean

variable {κ ν : Type} [DecidableEq κ]

/-! ### What `MutableMapping.update` reads, and what it stores -/

/-- What `MutableMapping.update` reads from `other`, as the steps of its loop: each `(key, value)` it reads,
or the exception reading it raised (`other[key]`, or the unpacking), with how the iteration ends; `.error`
is an exception before the loop (`hasattr`, `keys()`, `iter()`). -/
def readSeq : UArg κ ν → Py (FIt (Py (κ × ν)))
  | .mapping m => m.iter.map (fun it => ⟨it.xs.map (fun k => (m.getitem k).map (k, ·)), it.stop⟩)
  | .other hk ks g ps =>
    match hk with
    | .error e => .error e
    | .ok true => ks.map (fun it => ⟨it.xs.map (fun k => (g k).map (k, ·)), it.stop⟩)
    | .ok false => ps

/-- The pairs `od[k] = v` stores from a list of steps, in order, before the first failure (the step's own
exception, or `hash(k)`'s from `key not in self`, with the dict's `TypeError` rewording), and that failure. -/
def writesOf (K : KOps κ) : List (Py (κ × ν)) → List (κ × ν) × Option PyExc
  | [] => ([], none)
  | .error e :: _ => ([], some e)
  | .ok (k, v) :: t =>
    match dHash K k with
    | .error e => ([], some e)
    | .ok () => let r := writesOf K t; ((k, v) :: r.1, r.2)

/-- The whole `update(other, **kwds)` into an `OrderedDict`: the pairs stored, in order, and the exception that
stopped it (an exception before the loop, a step's, the iteration's end, then the keywords'). -/
def mmWrites (K : KOps κ) (seq : Py (FIt (Py (κ × ν)))) (kwds : List (κ × ν)) : List (κ × ν) × Option PyExc :=
  match seq with
  | .error e => ([], some e)
  | .ok it =>
    match writesOf K it.xs with
    | (ws, some e) => (ws, some e)
    | (ws, none) =>
      match it.stop with
      | some e => (ws, some e)
      | none => let r := writesOf K (kwds.map .ok); (ws ++ r.1, r.2)

/-- The items of an instance in link order. -/
def odItemsL (o : OD κ ν) : List (κ × ν) := o.keysList.filterMap (fun k => (D.get? o.d k).map (k, ·))

/-! ### Lemmas -/

theorem odSet_err (K : KOps κ) (o : OD κ ν) (k : κ) (v : ν) (e : PyExc) (hd : dHash K k = .error e) :
    odSet K o k v = .error e := by
  simp [odSet, dMem, hd]

theorem firstSeen_cons (l : List κ) (k : κ) (ks : List κ) :
    firstSeen l (k :: ks) = firstSeen (if k ∈ l then l else l ++ [k]) ks := by
  simp [firstSeen, List.foldl_cons]

theorem firstSeen_append (l a b : List κ) : firstSeen l (a ++ b) = firstSeen (firstSeen l a) b := by
  simp [firstSeen, List.foldl_append]

/-- **The `od[k] = v` loop over steps.** From any instance with list `L`, it stores `writesOf`'s pairs and stops
with its exception: the dict is the dict update by those pairs (later values win, in place for old keys), and
the links list `L`'s keys then the new ones in first-seen order. -/
theorem writes_loop (K : KOps κ) :
    ∀ (xs : List (Py (κ × ν))) (o : OD κ ν) (L : List (Nat × κ)), ODInv o L →
      ∃ o' L', loopS (fun o (p : Py (κ × ν)) => do let (k, v) ← p; odSet K o k v) o xs = (o', (writesOf K xs).2) ∧
        ODInv o' L' ∧ o'.d = D.update o.d (writesOf K xs).1 ∧
        L'.map (·.2) = firstSeen (L.map (·.2)) ((writesOf K xs).1.map (·.1))
  | [], o, L, I => ⟨o, L, rfl, I, rfl, rfl⟩
  | .error e :: t, o, L, I => ⟨o, L, rfl, I, rfl, rfl⟩
  | .ok (k, v) :: t, o, L, I => by
    cases hd : dHash K k with
    | error e =>
      refine ⟨o, L, ?_, I, ?_, ?_⟩
      · simp only [loopS, ok_bind, odSet_err K o k v e hd, writesOf, hd]
      · simp [writesOf, hd, D.update]
      · simp [writesOf, hd, firstSeen]
    | ok u =>
      cases u
      have hk := hash_of_dHash hd
      obtain ⟨o1, h1, I1, _⟩ := odSetInv_proven κ ν K o L k v I hk
      obtain ⟨o1', h1', hd1⟩ := odSet_d K o k v hk
      rw [h1] at h1'
      cases h1'
      obtain ⟨o2, L2, h2, I2, hd2, hL2⟩ := writes_loop K t o1 _ I1
      refine ⟨o2, L2, ?_, I2, ?_, ?_⟩
      · simp only [loopS, ok_bind, h1, writesOf, hd]
        exact h2
      · simp only [writesOf, hd, hd2, hd1, D.update, List.foldl_cons]
      · simp only [writesOf, hd, List.map_cons, firstSeen_cons, hL2]
        congr 1
        by_cases hm : k ∈ L.map (·.2) <;> simp [hm]

theorem loopS_congr' {σ α : Type} {f g : σ → α → Py σ} (h : ∀ s x, f s x = g s x) (s : σ) (xs : List α) :
    loopS f s xs = loopS g s xs := by
  have : f = g := funext fun s => funext fun x => h s x
  subst this; rfl

/-- **`MutableMapping.update` is one loop over `readSeq`.** For every `__setitem__` `SI`: `update(other, **kwds)`
stores, with `SI`, the steps `readSeq other` gives, in order (the value read before the store), stopping at the
first exception, then the keywords in order. -/
theorem mmUpdate_seq (SI : OD κ ν → κ → ν → Py (OD κ ν)) (o : OD κ ν) (other : UArg κ ν) (kwds : List (κ × ν)) :
    mmUpdate SI o other kwds =
      (forPy (fun o (p : Py (κ × ν)) => do let (k, v) ← p; SI o k v) o (readSeq other)).andThen
        (fun o => loopS (fun o (p : κ × ν) => SI o p.1 p.2) o kwds) := by
  have key : ∀ (ks : Py (FIt κ)) (g : κ → Py ν),
      forPy (fun o key => do let v ← g key; SI o key v) o ks =
        forPy (fun o (p : Py (κ × ν)) => do let (k, v) ← p; SI o k v) o
          (ks.map (fun it => ⟨it.xs.map (fun k => (g k).map (k, ·)), it.stop⟩)) := by
    intro ks g
    cases ks with
    | error e => rfl
    | ok it =>
      simp only [forPy, Except.map, forIt]
      rw [loopS_map]
      congr 1
      apply loopS_congr'
      intro s x
      cases g x <;> rfl
  unfold mmUpdate
  cases other with
  | mapping m => simp only [readSeq]; rw [key]
  | other hk ks g ps =>
    cases hk with
    | error e => rfl
    | ok b =>
      cases b
      · rfl
      · simp only [readSeq]; rw [key]

theorem kwds_loop (K : KOps κ) (o : OD κ ν) (kwds : List (κ × ν)) :
    loopS (fun o (p : κ × ν) => odSet K o p.1 p.2) o kwds =
      loopS (fun o (p : Py (κ × ν)) => do let (k, v) ← p; odSet K o k v) o (kwds.map .ok) := by
  rw [loopS_map]
  apply loopS_congr'
  intro s x
  cases x; rfl

/-- **`update` into an `OrderedDict`, in closed form.** From any instance with list `L`, every argument and
keywords: the exception is `mmWrites`'s, the dict is updated by `mmWrites`'s pairs, and the links keep `L`'s
keys and then the new ones in first-seen order. -/
theorem mmUpdate_closed (K : KOps κ) (o : OD κ ν) (L : List (Nat × κ)) (I : ODInv o L) (other : UArg κ ν)
    (kwds : List (κ × ν)) :
    ∃ o' L', mmUpdate (odSet K) o other kwds = (o', (mmWrites K (readSeq other) kwds).2) ∧ ODInv o' L' ∧
      o'.d = D.update o.d (mmWrites K (readSeq other) kwds).1 ∧
      L'.map (·.2) = firstSeen (L.map (·.2)) ((mmWrites K (readSeq other) kwds).1.map (·.1)) := by
  rw [mmUpdate_seq]
  cases hs : readSeq other with
  | error e => exact ⟨o, L, rfl, I, rfl, rfl⟩
  | ok it =>
    obtain ⟨o1, L1, h1, I1, hd1, hL1⟩ := writes_loop K it.xs o L I
    simp only [forPy, forIt, h1, mmWrites]
    cases hw : (writesOf K it.xs).2 with
    | some e =>
      have : writesOf K it.xs = ((writesOf K it.xs).1, some e) := by rw [← hw]
      rw [this]
      exact ⟨o1, L1, rfl, I1, hd1, hL1⟩
    | none =>
      have : writesOf K it.xs = ((writesOf K it.xs).1, none) := by rw [← hw]
      rw [this]
      simp only
      cases hst : it.stop with
      | some e => exact ⟨o1, L1, rfl, I1, hd1, hL1⟩
      | none =>
        simp only [Out.andThen]
        rw [kwds_loop]
        obtain ⟨o2, L2, h2, I2, hd2, hL2⟩ := writes_loop K (kwds.map .ok) o1 L1 I1
        refine ⟨o2, L2, h2, I2, ?_, ?_⟩
        · rw [hd2, hd1]; simp [D.update, List.foldl_append]
        · rw [hL2, hL1, List.map_append, firstSeen_append]

theorem keys_map_items (d : D κ ν) : ∀ (ks : List κ), (∀ k ∈ ks, ∃ v, D.get? d k = some v) →
    ks.map (fun k => (match D.get? d k with
      | some v => (.ok v : Py ν)
      | none => .error (.keyError "~key")).map (k, ·)) =
      (ks.filterMap (fun k => (D.get? d k).map (k, ·))).map .ok
  | [], _ => rfl
  | k :: ks, h => by
    obtain ⟨v, hv⟩ := h k (by simp)
    simp only [List.map_cons, List.filterMap_cons, hv, Option.map_some]
    rw [keys_map_items d ks (fun k' hk' => h k' (by simp [hk']))]
    rfl

theorem writesOf_ok (K : KOps κ) : ∀ (ps : List (κ × ν)), (∀ q ∈ ps, K.hash q.1 = .ok ()) →
    writesOf K (ps.map .ok) = (ps, none)
  | [], _ => rfl
  | (k, v) :: t, h => by
    simp only [List.map_cons, writesOf, dHash_ok (h (k, v) (by simp))]
    rw [writesOf_ok K t (fun q hq => h q (by simp [hq]))]

/-- An instance read as an argument gives its items in link order, none failing. -/
theorem mmWrites_odArg (K : KOps κ) (o : OD κ ν) (L : List (Nat × κ)) (I : ODInv o L)
    (hL : ∀ k ∈ L.map (·.2), K.hash k = .ok ()) :
    mmWrites K (readSeq (odArg o)) [] = (odItemsL o, none) ∧ (odItemsL o).map (·.1) = L.map (·.2) ∧
      ∀ q ∈ odItemsL o, D.get? o.d q.1 = some q.2 := by
  have hval : ∀ k ∈ L.map (·.2), ∃ v, D.get? o.d k = some v := fun k hk => get?_some_of_inv I hk
  have hk := keysList_inv I
  obtain ⟨h1, h2⟩ := filterMap_items o.d (L.map (·.2)) hval
  have hi : odItemsL o = (L.map (·.2)).filterMap (fun k => (D.get? o.d k).map (k, ·)) := by
    simp only [odItemsL, hk]
  refine ⟨?_, by rw [hi]; exact h1, by rw [hi]; exact h2⟩
  have hs0 : readSeq (odArg o) = .ok ⟨o.keysList.map (fun k => (match D.get? o.d k with
      | some v => (.ok v : Py ν)
      | none => .error (.keyError "~key")).map (k, ·)), none⟩ := rfl
  have hs : readSeq (odArg o) = .ok ⟨(odItemsL o).map .ok, none⟩ := by
    rw [hs0, hk, keys_map_items o.d _ hval, ← hi]
  rw [hs]
  have hh : ∀ q ∈ odItemsL o, K.hash q.1 = .ok () := by
    intro q hq
    apply hL
    rw [← (show (odItemsL o).map (·.1) = L.map (·.2) by rw [hi]; exact h1)]
    exact List.mem_map_of_mem hq
  simp only [mmWrites, writesOf_ok K _ hh, List.map_nil, writesOf, List.append_nil]

theorem odItemsL_WF (o : OD κ ν) (L : List (Nat × κ)) (I : ODInv o L) (h : (odItemsL o).map (·.1) = L.map (·.2)) :
    D.WF (odItemsL o) := by
  unfold D.WF D.keys; rw [h]; exact I.keys

/-! ### `__init__` -/

/-- **`OrderedDict.__init__`, the whole body.** (1) For every class (any `__setitem__`, a raising one included),
every state of `self` (a populated instance too) and every argument: `__init__(other, **kwds)` is
`MutableMapping.update` dispatching on `other` (a `Mapping`: `iter(other)` and `other[key]`; else `hasattr(other,
"keys")`, which may raise, then `other.keys()` and `other[key]`; else unpacking each item of `iter(other)`),
storing each step with the class's `__setitem__` (never its `update`) in order, value read first, stopping at
the first exception and keeping the earlier stores, then the keywords in order. (2) For `OrderedDict` itself,
from any instance with link list `L`: the exception is exactly `mmWrites`'s; the dict is the old one updated
by the pairs stored (the later value wins for a repeated key, keywords after the positional source:
`OrderedDict([('a', 1)], a=2)['a'] == 2`); the links keep `L`'s keys then the new ones in first-seen order.

So an `__init__` that cleared a populated `self`, rolled back on an exception, kept the first value of a
repeated key, stored keywords first, called `self.update`, or read `keys()` of a `Mapping` fails it.

Source: docstring, Lib/collections/__init__.py:114-116 ('The signature is the same as regular dictionaries.
Keyword argument order is preserved.'); :113-117, :228; Lib/_collections_abc.py:965-984. -/
def ODInitLaw : Prop :=
  (∀ (κ ν : Type) [DecidableEq κ] (C : ODCls κ ν) (o : OD κ ν) (other : UArg κ ν) (kwds : List (κ × ν)),
    odInitM C o other kwds =
      (forPy (fun o (p : Py (κ × ν)) => do let (k, v) ← p; C.setitem o k v) o (readSeq other)).andThen
        (fun o => loopS (fun o (p : κ × ν) => C.setitem o p.1 p.2) o kwds)) ∧
  (∀ (κ ν : Type) [DecidableEq κ] (K : KOps κ) (o : OD κ ν) (L : List (Nat × κ)) (other : UArg κ ν)
    (kwds : List (κ × ν)), ODInv o L →
    ∃ o' L', odInitM (odClass K) o other kwds = (o', (mmWrites K (readSeq other) kwds).2) ∧ ODInv o' L' ∧
      o'.d = D.update o.d (mmWrites K (readSeq other) kwds).1 ∧
      L'.map (·.2) = firstSeen (L.map (·.2)) ((mmWrites K (readSeq other) kwds).1.map (·.1)))

theorem odInitLaw_proven : ODInitLaw :=
  ⟨fun _ _ _ C o other kwds => mmUpdate_seq C.setitem o other kwds,
   fun _ _ _ K o L other kwds I => mmUpdate_closed K o L I other kwds⟩

/-! ### `__ior__` -/

/-- **`od |= other`, the whole body.** (1) For every class: `__ior__` calls the class's `update` once with
`other` (any object: no type test) and returns `self` itself, or the exception `update` raised, `self` keeping
what `update` stored. (2) For `OrderedDict` itself, from any instance with link list `L` and every argument:
the exception is `mmWrites`'s (no keywords), the dict is updated in place by the pairs stored (the right
operand's values win), and the links keep `L`'s keys then the new ones in first-seen order.

So a `|=` that returned a copy, rolled back on an exception, or kept the old value of an existing key fails it.

Source: PEP 584 (`d |= other` is `d.update(other)`); Lib/collections/__init__.py:326-328, :228. -/
def ODIorLaw : Prop :=
  (∀ (κ ν : Type) [DecidableEq κ] (C : ODCls κ ν) (self : Nat) (o : OD κ ν) (other : UArg κ ν),
    odIorM C self o other = ((C.update o other).1, match (C.update o other).2 with
      | none => .ok self
      | some e => .error e)) ∧
  (∀ (κ ν : Type) [DecidableEq κ] (K : KOps κ) (self : Nat) (o : OD κ ν) (L : List (Nat × κ)) (other : UArg κ ν),
    ODInv o L →
    ∃ o' L', odIorM (odClass K) self o other = (o', match (mmWrites K (readSeq other) []).2 with
        | none => .ok self
        | some e => .error e) ∧ ODInv o' L' ∧
      o'.d = D.update o.d (mmWrites K (readSeq other) []).1 ∧
      L'.map (·.2) = firstSeen (L.map (·.2)) ((mmWrites K (readSeq other) []).1.map (·.1)))

theorem odIorLaw_proven : ODIorLaw := by
  refine ⟨fun κ ν _ C self o other => ?_, fun κ ν _ K self o L other I => ?_⟩
  · unfold odIorM
    cases C.update o other with
    | mk o' e => cases e <;> rfl
  · obtain ⟨o', L', h, I', hd, hL⟩ := mmUpdate_closed K o L I other []
    refine ⟨o', L', ?_, I', hd, hL⟩
    have hu : (odClass K).update o other = mmUpdate (odSet K) o other [] := rfl
    unfold odIorM
    rw [hu, h]
    cases (mmWrites K (readSeq other) []).2 <;> rfl

/-! ### `__or__` -/

/-- **`od | other`, the whole body.** (1) For every class: against an object that is neither a `dict` nor a
`frozendict` the result is `NotImplemented`; otherwise the class's constructor is called on `self` first (its
exception propagates), then the class's `update` on the new instance with `other` (its exception propagates),
and the result is the new object (`fresh`), of `self`'s class. (2) For `OrderedDict` itself, from any instance
with link list `L` and hashable keys, and every `dict`/`frozendict` `other` (its `__iter__` and `[key]` may
raise): the copy reads `self`'s items in link order without failing; the result is the exception of `mmWrites`
for `other`, or a new `OrderedDict` whose dict is `self`'s items updated by `other`'s pairs (the right operand
wins, PEP 584), with `self`'s keys first in their order and then `other`'s new ones.

So a `|` that mutated or returned `self`, let the left operand win, ignored the subclass, or accepted a
non-dict fails it.

Source: PEP 584; Lib/collections/__init__.py:330-335. Type invariant: stored keys hash. -/
def ODOrLaw : Prop :=
  (∀ (κ ν : Type) [DecidableEq κ] (C : ODCls κ ν) (fresh : Nat) (o : OD κ ν), odOrM C fresh o none = none) ∧
  (∀ (κ ν : Type) [DecidableEq κ] (C : ODCls κ ν) (fresh : Nat) (o : OD κ ν) (m : MArg κ ν),
    (∀ e, C.call (C.asArg o) = .error e → odOrM C fresh o (some m) = some (.error e)) ∧
    (∀ n, C.call (C.asArg o) = .ok n → odOrM C fresh o (some m) = some (match C.update n (.mapping m) with
      | (n', none) => .ok (fresh, C.name, n')
      | (_, some e) => .error e))) ∧
  (∀ (κ ν : Type) [DecidableEq κ] (K : KOps κ) (fresh : Nat) (o : OD κ ν) (L : List (Nat × κ)) (m : MArg κ ν),
    ODInv o L → (∀ k ∈ L.map (·.2), K.hash k = .ok ()) →
    mmWrites K (readSeq (odArg o)) [] = (odItemsL o, none) ∧
    (odItemsL o).map (·.1) = L.map (·.2) ∧ (∀ q ∈ odItemsL o, D.get? o.d q.1 = some q.2) ∧
    ∃ n N, odOrM (odClass K) fresh o (some m) = some (match (mmWrites K (readSeq (.mapping m)) []).2 with
        | none => .ok (fresh, "OrderedDict", n)
        | some e => .error e) ∧ ODInv n N ∧
      n.d = D.update (odItemsL o) (mmWrites K (readSeq (.mapping m)) []).1 ∧
      N.map (·.2) = firstSeen (L.map (·.2)) ((mmWrites K (readSeq (.mapping m)) []).1.map (·.1)))

theorem odOrLaw_proven : ODOrLaw := by
  refine ⟨fun _ _ _ C fresh o => rfl, fun κ ν _ C fresh o m => ⟨fun e he => ?_, fun n hn => ?_⟩, ?_⟩
  · simp [odOrM, he]
  · simp only [odOrM, hn, Option.map_some, ok_bind]
    cases C.update n (.mapping m) with
    | mk n' e => cases e <;> rfl
  · intro κ ν _ K fresh o L m I hL
    obtain ⟨hw, hk, hv⟩ := mmWrites_odArg K o L I hL
    refine ⟨hw, hk, hv, ?_⟩
    obtain ⟨n0, N0, h0, J0, hd0, hN0⟩ := mmUpdate_closed K OD.new [] odInv_new (odArg o) []
    rw [hw] at h0 hd0 hN0
    obtain ⟨n, N, h, J, hd, hN⟩ := mmUpdate_closed K n0 N0 J0 (.mapping m) []
    refine ⟨n, N, ?_, J, ?_, ?_⟩
    · have hc : (odClass K).call ((odClass K).asArg o) = .ok n0 := by
        show (mmUpdate (odSet K) OD.new (odArg o) []).toPy = _
        rw [h0]; rfl
      simp only [odOrM, hc, Option.map_some, ok_bind]
      have hu : (odClass K).update n0 (.mapping m) = mmUpdate (odSet K) n0 (.mapping m) [] := rfl
      rw [hu, h]
      cases (mmWrites K (readSeq (.mapping m)) []).2 <;> rfl
    · rw [hd, hd0]
      simp only [OD.new]
      rw [update_nil_WF (odItemsL_WF o L I hk)]
    · rw [hN, hN0]
      simp only [List.map_nil, hk]
      rw [firstSeen_nodup _ I.keys]

/-! ### `__ror__` -/

/-- **`other | od` through `od.__ror__`, the whole body.** (1) For every class: `NotImplemented` against an object
that is neither a `dict` nor a `frozendict`; otherwise the class's constructor is called on `other` first, then
the class's `update` on the new instance with `self`, each exception propagating, and the result is the new
object (`fresh`) of `self`'s class. (2) For `OrderedDict` itself, from any instance with link list `L` and
hashable keys, and every `dict`/`frozendict` `other`: the result is the exception of `mmWrites` for `other`, or a
new `OrderedDict` whose dict is `other`'s stored pairs updated by `self`'s items in link order (`self`'s values
win, PEP 584), with `other`'s keys first in first-seen order and then `self`'s new ones.

So a reflected `|` that let `other`'s values win, put `self`'s keys first, or returned `self` fails it.

Source: PEP 584; Lib/collections/__init__.py:337-342. Type invariant: stored keys hash. -/
def ODRorLaw : Prop :=
  (∀ (κ ν : Type) [DecidableEq κ] (C : ODCls κ ν) (fresh : Nat) (o : OD κ ν), odRorM C fresh o none = none) ∧
  (∀ (κ ν : Type) [DecidableEq κ] (C : ODCls κ ν) (fresh : Nat) (o : OD κ ν) (m : MArg κ ν),
    (∀ e, C.call (.mapping m) = .error e → odRorM C fresh o (some m) = some (.error e)) ∧
    (∀ n, C.call (.mapping m) = .ok n → odRorM C fresh o (some m) = some (match C.update n (C.asArg o) with
      | (n', none) => .ok (fresh, C.name, n')
      | (_, some e) => .error e))) ∧
  (∀ (κ ν : Type) [DecidableEq κ] (K : KOps κ) (fresh : Nat) (o : OD κ ν) (L : List (Nat × κ)) (m : MArg κ ν),
    ODInv o L → (∀ k ∈ L.map (·.2), K.hash k = .ok ()) →
    ∃ n N, odRorM (odClass K) fresh o (some m) = some (match (mmWrites K (readSeq (.mapping m)) []).2 with
        | none => .ok (fresh, "OrderedDict", n)
        | some e => .error e) ∧ ODInv n N ∧
      n.d = D.update (D.update [] (mmWrites K (readSeq (.mapping m)) []).1) (odItemsL o) ∧
      N.map (·.2) = firstSeen (firstSeen [] ((mmWrites K (readSeq (.mapping m)) []).1.map (·.1))) (L.map (·.2)))

theorem odRorLaw_proven : ODRorLaw := by
  refine ⟨fun _ _ _ C fresh o => rfl, fun κ ν _ C fresh o m => ⟨fun e he => ?_, fun n hn => ?_⟩, ?_⟩
  · simp [odRorM, he]
  · simp only [odRorM, hn, Option.map_some, ok_bind]
    cases C.update n (C.asArg o) with
    | mk n' e => cases e <;> rfl
  · intro κ ν _ K fresh o L m I hL
    obtain ⟨hw, hk, hv⟩ := mmWrites_odArg K o L I hL
    obtain ⟨n0, N0, h0, J0, hd0, hN0⟩ := mmUpdate_closed K OD.new [] odInv_new (.mapping m) []
    obtain ⟨n, N, h, J, hd, hN⟩ := mmUpdate_closed K n0 N0 J0 (odArg o) []
    rw [hw] at h hd hN
    refine ⟨n, N, ?_, J, ?_, ?_⟩
    · have hc : (odClass K).call (.mapping m) = (Out.toPy (n0, (mmWrites K (readSeq (.mapping m)) []).2)) := by
        show (mmUpdate (odSet K) OD.new (.mapping m) []).toPy = _
        rw [h0]
      simp only [odRorM, hc, Option.map_some]
      cases (mmWrites K (readSeq (.mapping m)) []).2 with
      | some e => rfl
      | none =>
        simp only [Out.toPy, ok_bind]
        have hu : (odClass K).update n0 ((odClass K).asArg o) = mmUpdate (odSet K) n0 (odArg o) [] := rfl
        rw [hu, h]
        rfl
    · rw [hd, hd0]; rfl
    · rw [hN, hN0, hk]; rfl

/-! ### Witnesses, each checked on 3.15.2 against the pure-Python class -/

/-- An iterable of pairs (not a `Mapping`, no `keys`). -/
def pairsArg (ps : List (Py (String × Int))) : UArg String Int :=
  .other (.ok false) (.ok (FIt.ofList [])) (fun _ => .error (.typeError "~no")) (.ok (FIt.ofList ps))

/-- A plain dict as a `Mapping` argument. -/
def dictM (d : Ctr String) : MArg String Int :=
  ⟨.ok (FIt.ofList (D.keys d)), fun k => match D.get? d k with
    | some v => .ok v
    | none => .error (.keyError (rkStr k))⟩

/-- `OrderedDict([('a', 1)], a=2)` is `[('a', 2)]`: the keyword is stored after the positional pair. -/
example : let r := odInitM (odClass kStr) OD.new (pairsArg [.ok ("a", 1)]) [("a", 2)]
    r.2 = none ∧ odItems r.1 = [("a", 2)] := by decide +kernel

/-- `__init__` again on `OrderedDict(a=1)` with `[('b', 2), ([1], 3)]`: `b` is stored, then the unhashable key
raises, and `a` stays. -/
example : let r := odInitM (odClass kStr) (odFromItems [("a", 1)]) (pairsArg [.ok ("b", 2), .ok ("#L", 3)]) []
    r.2 = some (.typeError "~cannot use 'list' as a dict key (unhashable type: 'list')") ∧
      odItems r.1 = [("a", 1), ("b", 2)] := by decide +kernel

/-- `od |= {'a': 5, 'c': 3}` on `OrderedDict(a=1, b=2)` returns `od` itself, the right value winning in place. -/
example : let r := odIorM (odClass kStr) 1 (odFromItems [("a", 1), ("b", 2)]) (.mapping (dictM [("a", 5), ("c", 3)]))
    r.2 = .ok 1 ∧ odItems r.1 = [("a", 5), ("b", 2), ("c", 3)] := by decide +kernel

/-- `OrderedDict(a=1, c=0) | {'a': 9, 'b': 2}` is a new `OrderedDict` `[('a', 9), ('c', 0), ('b', 2)]`. -/
example : (match odOrM (odClass kStr) 2 (odFromItems [("a", 1), ("c", 0)]) (some (dictM [("a", 9), ("b", 2)])) with
    | some (.ok (i, nm, n)) => some (i, nm, odItems n)
    | _ => none) = some (2, "OrderedDict", [("a", 9), ("c", 0), ("b", 2)]) := by decide +kernel

/-- `OrderedDict(a=1, c=0).__ror__({'a': 9, 'b': 2})` is `[('a', 1), ('b', 2), ('c', 0)]`: `other`'s keys first,
`self`'s values winning. -/
example : (match odRorM (odClass kStr) 2 (odFromItems [("a", 1), ("c", 0)]) (some (dictM [("a", 9), ("b", 2)])) with
    | some (.ok (i, nm, n)) => some (i, nm, odItems n)
    | _ => none) = some (2, "OrderedDict", [("a", 1), ("b", 2), ("c", 0)]) := by decide +kernel

end PyLean.CoreLibs.Coll
