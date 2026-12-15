import PyLean.CoreLibs.Coll.CounterProps3
import PyLean.CoreLibs.Coll.Diff

/-!
Whole-body laws of `Counter.__xor__` and `Counter.__ixor__` (Lib/collections/__init__.py:910-935,
:1019-1033, CPython 3.15.2) over every key type and every count type: counts are arbitrary objects
whose `-`, `abs()`, truth test and `> 0` are the fallible callbacks of `Num` (user code that may raise),
`other[elem]` and `other.items()` of the in-place operand are fallible too, and each law pins the
exact result object, post-state and exception of every path.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.Coll

open PyLean

variable {κ ν : Type} [DecidableEq κ]

/-! ### A `result[elem] = value` loop with fallible values -/

theorem bind_cons_none {α : Type} (x : Py (List (Option α))) (r : List α) :
    ((x >>= fun l => Except.ok (none :: l)) >>= fun os => Except.ok (r ++ os.filterMap id)) =
      (x >>= fun os => Except.ok (r ++ os.filterMap id)) := by
  cases x <;> rfl

theorem bind_cons_some {α : Type} (x : Py (List (Option α))) (r : List α) (q : α) :
    ((x >>= fun l => Except.ok (some q :: l)) >>= fun os => Except.ok (r ++ os.filterMap id)) =
      (x >>= fun os => Except.ok ((r ++ [q]) ++ os.filterMap id)) := by
  cases x <;> simp

/-- A loop whose body may raise stores, in order, the items its body produced before the first
exception: it is `mapM` over the items, then the stored ones appended. -/
theorem loopInto_mapM (K : KOps κ) {f : κ → ν → Py (Option ν)} :
    ∀ (l r : D κ ν), D.WF l → HashOk K l → (∀ p ∈ l, ∀ v, f p.1 p.2 = .ok (some v) → p.1 ∉ D.keys r) →
      loopInto K f r l = (do
        let os ← l.mapM (fun p => do let o ← f p.1 p.2; pure (o.map (fun v => (p.1, v))))
        pure (r ++ os.filterMap id))
  | [], r, _, _, _ => by simp [loopInto]
  | (e, c) :: t, r, hw, hh, hf => by
    have he : K.hash e = .ok () := hh e (by simp [D.keys])
    have hn := D.notMem_of_cons hw
    have hht : HashOk K t := fun k hk => hh k (by simp [D.keys] at hk ⊢; exact Or.inr hk)
    cases hfe : f e c with
    | error x => simp [loopInto, hfe, List.mapM_cons]
    | ok o =>
      cases o with
      | none =>
        simp only [loopInto, hfe, ok_bind, pure_py]
        rw [loopInto_mapM K t r (D.WF_of_cons hw) hht (fun p hp => hf p (by simp [hp]))]
        simp only [List.mapM_cons, hfe, ok_bind, pure_py, Option.map_none]
        rw [bind_cons_none]
      | some v =>
        have hfr : e ∉ D.keys r := hf (e, c) (by simp) v hfe
        simp only [loopInto, hfe, ok_bind, dSet_ok r v he, D.set_of_notMem v hfr]
        rw [loopInto_mapM K t (r ++ [(e, v)]) (D.WF_of_cons hw) hht ?_]
        · simp only [List.mapM_cons, hfe, ok_bind, pure_py, Option.map_some]
          rw [bind_cons_some]
        · intro p hp w hw'
          simp only [D.keys_append, D.keys_cons, D.keys_nil, List.mem_append, List.mem_singleton, not_or]
          refine ⟨hf p (by simp [hp]) w hw', ?_⟩
          intro hpe
          have hm := D.mem_keys_of_mem hp
          rw [hpe] at hm
          exact hn hm

/-- The keys `mapM` stores come from the items it ran on. -/
theorem mapM_stored_keys {g : κ × ν → Py (Option (κ × ν))} (hg : ∀ p q, g p = .ok (some q) → q.1 = p.1) :
    ∀ (l : D κ ν) (os : List (Option (κ × ν))), l.mapM g = .ok os → ∀ q ∈ os.filterMap id, q.1 ∈ D.keys l
  | [], os, h, q, hq => by
    simp only [List.mapM_nil, pure_py, Except.ok.injEq] at h; subst h; simp at hq
  | p :: t, os, h, q, hq => by
    simp only [List.mapM_cons] at h
    cases hp : g p with
    | error x => rw [hp] at h; cases h
    | ok o =>
      rw [hp] at h
      cases ht : t.mapM g with
      | error x => simp [ht] at h
      | ok os' =>
        simp only [ht, ok_bind, pure_py, Except.ok.injEq] at h
        subst h
        cases o with
        | none =>
          have := mapM_stored_keys hg t os' ht q (by simpa using hq)
          simp [D.keys] at this ⊢; exact Or.inr this
        | some q' =>
          simp only [List.filterMap_cons, id, List.mem_cons] at hq
          rcases hq with rfl | hq
          · have := hg p q hp; simp [D.keys, this]
          · have := mapM_stored_keys hg t os' ht q hq
            simp [D.keys] at this ⊢; exact Or.inr this

theorem mapM_congr' {α β : Type} {f g : α → Py β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x (by simp), mapM_congr' xs (fun y hy => h y (by simp [hy]))]

/-! ### `Counter.__xor__` -/

/-- What `__xor__`'s first loop does with the item `(elem, count)` of `self`, :929-931:
`abs(count - other[elem])` (`other[elem]` is `0` for a missing key, through `__missing__`), its truth
test, and the item stored when that is true. -/
def xorLeft (N : Num ν) (b : D κ ν) (p : κ × ν) : Py (Option (κ × ν)) := do
  let d ← N.sub p.2 ((D.get? b p.1).getD N.zero)
  let n ← N.abs d
  let t ← N.truth n
  pure (if t then some (p.1, n) else none)

/-- What the second loop does with the item `(elem, count)` of `other`, :933-934: nothing for a key of
`self` (and then `count` is not tested), else the truth test of `count` and, when true, `abs(count)`. -/
def xorRight (N : Num ν) (a : D κ ν) (p : κ × ν) : Py (Option (κ × ν)) :=
  if D.mem a p.1 then pure none
  else do
    let t ← N.truth p.2
    if t then do
      let v ← N.abs p.2
      pure (some (p.1, v))
    else pure none

theorem xorLeft_key (N : Num ν) (b : D κ ν) (p q : κ × ν) (h : xorLeft N b p = .ok (some q)) : q.1 = p.1 := by
  unfold xorLeft at h
  cases hs : N.sub p.2 ((D.get? b p.1).getD N.zero) with
  | error x => rw [hs, error_bind] at h; cases h
  | ok d =>
    rw [hs, ok_bind] at h
    cases ha : N.abs d with
    | error x => rw [ha, error_bind] at h; cases h
    | ok n =>
      rw [ha, ok_bind] at h
      cases ht : N.truth n with
      | error x => rw [ht, error_bind] at h; cases h
      | ok t =>
        rw [ht, ok_bind] at h
        cases t <;> simp at h
        rw [← h]

/-- **`p ^ q` for every count type, raising callbacks included.** For every key type (hashable keys, as
stored keys are) and every count type whose `-`, `abs()` and truth test are any functions that may
raise: against an object that is not a `Counter`, `__xor__` returns `NotImplemented`; against a
`Counter` `q` it runs `abs(p[e] - q[e])` and its truth test for each item of `p` in `p`'s order, then, for
each item of `q` in `q`'s order whose key is not in `p`, the truth test of `q[e]` and, when true,
`abs(q[e])`; the first exception any of these raises is the result; otherwise the result is a new object
(the given fresh id) of class `Counter` itself, whatever `p`'s class, holding the stored items of the first
pass then those of the second, in that order, each value the very object the callback returned.

So a body that dropped `abs`, tested `> 0` instead of truth, omitted `elem not in self`, stored `count`
instead of `abs(count)`, or built `type(self)()` fails this.

Source: docstring, Lib/collections/__init__.py:911-923 ('Absolute value of count differences'); :925-935.
Type invariants: a dict's keys are distinct and hash. -/
def XorLaw : Prop :=
  ∀ (κ ν : Type) [DecidableEq κ] (K : KOps κ) (N : Num ν) (fresh : Nat) (self : CObj κ ν) (b : D κ ν),
    D.WF self.data → D.WF b → HashOk K self.data → HashOk K b →
    xorObj K N fresh self .other = none ∧
    xorObj K N fresh self (.ctr b) = some (do
      let l ← self.data.mapM (xorLeft N b)
      let r ← b.mapM (xorRight N self.data)
      pure ⟨fresh, "Counter", l.filterMap id ++ r.filterMap id⟩)

theorem xorLaw_proven : XorLaw := by
  intro κ ν _ K N fresh self b wa wb ha hb
  refine ⟨rfl, ?_⟩
  obtain ⟨sid, scls, a⟩ := self
  simp only [xorObj, Option.some.injEq] at wa ha ⊢
  let f1 : κ → ν → Py (Option ν) := fun e count => do
    let o ← dGet K b e N.zero
    let d ← N.sub count o
    let newcount ← N.abs d
    let t ← N.truth newcount
    pure (if t then some newcount else none)
  let f2 : κ → ν → Py (Option ν) := fun e count => do
    let m ← dMem K a e
    if !m then do
      let t ← N.truth count
      if t then do
        let v ← N.abs count
        pure (some v)
      else pure none
    else pure none
  have h1 : ∀ p ∈ a, (do let o ← f1 p.1 p.2; pure (o.map (fun v => (p.1, v))) : Py _) = xorLeft N b p := by
    intro p hp
    simp only [f1, dGet_ok b N.zero (hash_of_mem ha hp), ok_bind, xorLeft]
    cases N.sub p.2 ((D.get? b p.1).getD N.zero) with
    | error x => rfl
    | ok d =>
      simp only [ok_bind]
      cases N.abs d with
      | error x => rfl
      | ok n =>
        simp only [ok_bind]
        cases N.truth n with
        | error x => rfl
        | ok t => cases t <;> rfl
  have h2 : ∀ p ∈ b, (do let o ← f2 p.1 p.2; pure (o.map (fun v => (p.1, v))) : Py _) = xorRight N a p := by
    intro p hp
    simp only [f2, dMem_ok a (hash_of_mem hb hp), ok_bind, xorRight]
    cases hm : D.mem a p.1
    · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
      cases N.truth p.2 with
      | error x => rfl
      | ok t =>
        cases t
        · rfl
        · simp only [ok_bind, if_true]
          cases N.abs p.2 with
          | error x => rfl
          | ok v => rfl
    · rfl
  have hx : xorC K N a b = (do let r ← loopInto K f1 [] a; loopInto K f2 r b) := rfl
  rw [hx, loopInto_mapM K a [] wa ha (by simp)]
  rw [mapM_congr' a h1]
  cases hl : a.mapM (xorLeft N b) with
  | error x => rfl
  | ok os =>
    simp only [ok_bind, pure_py, List.nil_append]
    rw [loopInto_mapM K b (os.filterMap id) wb hb ?_]
    · rw [mapM_congr' b h2]
      cases b.mapM (xorRight N a) <;> rfl
    · intro p hp v hv hk
      obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hk
      have hka := mapM_stored_keys (g := xorLeft N b) (xorLeft_key N b) a os hl q hq
      rw [hqe] at hka
      have hm : D.mem a p.1 = true := D.mem_iff.2 hka
      simp [f2, dMem_ok a (hash_of_mem hb hp), hm] at hv

/-! ### `Counter.__ixor__` -/

/-- `__ixor__`'s new value for the item `(elem, count)` of `self`, :1029: `other[elem]` (user code for a
non-`Counter` operand), `count - other[elem]`, then `abs()`. -/
def ixorVal (N : Num ν) (o : IOpnd κ ν) (p : κ × ν) : Py ν := do
  let x ← o.getitem p.1
  let d ← N.sub p.2 x
  N.abs d

/-- The items of `l`, each value replaced by `g` of its item, up to the first item on which `g` raises:
that item and the later ones keep their values, and the exception comes with them. -/
def vmap (g : κ × ν → Py ν) : D κ ν → D κ ν × Option PyExc
  | [] => ([], none)
  | p :: t =>
    match g p with
    | .error e => (p :: t, some e)
    | .ok v => let r := vmap g t; ((p.1, v) :: r.1, r.2)

/-- The items `(e, c)` of `xs` in order: `hash(e)` (with the dict's `TypeError` rewording) on each; a key
not yet in the dict is appended with `f c`; the first exception stops it, keeping what was appended. -/
def appendNew (K : KOps κ) (f : ν → Py ν) : D κ ν → List (κ × ν) → D κ ν × Option PyExc
  | s, [] => (s, none)
  | s, (e, c) :: t =>
    match dHash K e with
    | .error x => (s, some x)
    | .ok () =>
      if e ∈ D.keys s then appendNew K f s t
      else match f c with
        | .error x => (s, some x)
        | .ok v => appendNew K f (s ++ [(e, v)]) t

/-- `count > 0` answered true. -/
def gtTrue (N : Num ν) (p : κ × ν) : Bool :=
  match N.gt p.2 N.zero with
  | .ok b => b
  | .error _ => false

/-- `_keep_positive` in closed form: `count > 0` (with its truth test) is asked of every item in order;
the first exception leaves the dict as it was; otherwise exactly the items answered true remain, in
order. -/
def keepPos (N : Num ν) (s : D κ ν) : D κ ν × Option PyExc :=
  match s.mapM (fun p => N.gt p.2 N.zero) with
  | .error e => (s, some e)
  | .ok _ => (s.filter (gtTrue N), none)

/-- `self ^= other` in closed form: the values of `self` replaced in place by `abs(count - other[elem])`
up to the first exception; then `other.items()` (whose call or iteration may raise), its new keys
appended with `abs(count)`; then `_keep_positive`. -/
def ixorSpec (K : KOps κ) (N : Num ν) (a : D κ ν) (o : IOpnd κ ν) : D κ ν × Option PyExc :=
  Out.andThen (Out.andThen (vmap (ixorVal N o) a) (fun s1 =>
    match o.items with
    | .error e => (s1, some e)
    | .ok it =>
      match appendNew K N.abs s1 it.xs with
      | (s2, none) => (s2, it.stop)
      | r => r)) (keepPos N)

theorem set_mid {pre t : D κ ν} {x : κ} (w v : ν) (h : x ∉ D.keys pre) :
    D.set (pre ++ (x, w) :: t) x v = pre ++ (x, v) :: t := by
  induction pre with
  | nil => simp [D.set]
  | cons q pre ih =>
    obtain ⟨a, b⟩ := q
    have ha : a ≠ x := fun e => h (by simp [D.keys, e])
    have h' : x ∉ D.keys pre := fun hx => h (by simp [D.keys] at hx ⊢; exact Or.inr hx)
    simp [D.set, ha, ih h']

theorem vmap_keys (g : κ × ν → Py ν) : ∀ (l : D κ ν), D.keys (vmap g l).1 = D.keys l
  | [] => rfl
  | p :: t => by
    unfold vmap
    cases g p with
    | error e => rfl
    | ok v => simp [D.keys_cons, vmap_keys g t]

/-- The first loop of `__ixor__` is `vmap`. -/
theorem loop_vmap (K : KOps κ) (g : κ × ν → Py ν) (f : D κ ν → κ × ν → Py (D κ ν))
    (hf : ∀ s p, f s p = (g p >>= fun v => dSet K s p.1 v)) :
    ∀ (rest pre : D κ ν), D.WF (pre ++ rest) → HashOk K rest →
      loopS f (pre ++ rest) rest = (pre ++ (vmap g rest).1, (vmap g rest).2)
  | [], pre, _, _ => by simp [loopS, vmap]
  | (x, w) :: t, pre, hw, hh => by
    have hx : K.hash x = .ok () := hh x (by simp [D.keys])
    have hht : HashOk K t := fun k hk => hh k (by simp [D.keys] at hk ⊢; exact Or.inr hk)
    have hnp : x ∉ D.keys pre := by
      intro hm
      unfold D.WF at hw
      rw [D.keys_append] at hw
      exact (List.nodup_append.1 hw).2.2 x hm x (by simp [D.keys]) rfl
    simp only [loopS, hf, vmap]
    cases hg : g (x, w) with
    | error e => rfl
    | ok v =>
      simp only [ok_bind, dSet_ok _ v hx, set_mid w v hnp]
      have := loop_vmap K g f hf t (pre ++ [(x, v)]) (by
        unfold D.WF at hw ⊢
        simpa [D.keys_append, D.keys] using hw) hht
      simp only [List.append_assoc, List.singleton_append] at this
      rw [this]

theorem hash_of_dHash {K : KOps κ} {e : κ} (h : dHash K e = .ok ()) : K.hash e = .ok () := by
  unfold dHash at h
  cases hk : K.hash e with
  | ok u => rfl
  | error x => rw [hk] at h; cases x <;> simp at h

/-- The second loop of `__ixor__` is `appendNew`. -/
theorem loop_appendNew (K : KOps κ) (N : Num ν) :
    ∀ (xs : List (κ × ν)) (s : D κ ν), D.WF s →
      loopS (fun s (p : κ × ν) => do
        let m ← dMem K s p.1
        if !m then do
          let v ← N.abs p.2
          dSet K s p.1 v
        else pure s) s xs = appendNew K N.abs s xs
  | [], s, _ => rfl
  | (e, c) :: t, s, hw => by
    simp only [loopS, appendNew, dMem]
    cases hd : dHash K e with
    | error x => rfl
    | ok u =>
      cases u
      simp only [ok_bind, pure_py]
      by_cases hm : e ∈ D.keys s
      · have : D.mem s e = true := D.mem_iff.2 hm
        simp only [this, Bool.not_true, Bool.false_eq_true, if_false, if_pos hm]
        exact loop_appendNew K N t s hw
      · have : D.mem s e = false := D.mem_false_iff.2 hm
        simp only [this, Bool.not_false, if_true, if_neg hm]
        cases N.abs c with
        | error x => rfl
        | ok v =>
          simp only [ok_bind, dSet, hd, ok_bind, pure_py, D.set_of_notMem v hm]
          exact loop_appendNew K N t _ (by
            unfold D.WF at hw ⊢
            simp only [D.keys_append, D.keys_cons, D.keys_nil]
            exact List.nodup_append.2 ⟨hw, by simp, fun a ha b hb hab => hm (by simp at hb; subst hb; subst hab; exact ha)⟩)

theorem appendNew_inv (K : KOps κ) (f : ν → Py ν) :
    ∀ (xs : List (κ × ν)) (s : D κ ν), D.WF s → HashOk K s →
      D.WF (appendNew K f s xs).1 ∧ HashOk K (appendNew K f s xs).1
  | [], s, hw, hh => ⟨hw, hh⟩
  | (e, c) :: t, s, hw, hh => by
    simp only [appendNew]
    cases hd : dHash K e with
    | error x => exact ⟨hw, hh⟩
    | ok u =>
      cases u
      simp only
      by_cases hm : e ∈ D.keys s
      · simp only [if_pos hm]; exact appendNew_inv K f t s hw hh
      · simp only [if_neg hm]
        cases f c with
        | error x => exact ⟨hw, hh⟩
        | ok v =>
          refine appendNew_inv K f t _ ?_ ?_
          · unfold D.WF at hw ⊢
            simp only [D.keys_append, D.keys_cons, D.keys_nil]
            exact List.nodup_append.2 ⟨hw, by simp, fun a ha b hb hab => hm (by simp at hb; subst hb; subst hab; exact ha)⟩
          · intro k hk
            simp only [D.keys_append, D.keys_cons, D.keys_nil, List.mem_append, List.mem_singleton] at hk
            rcases hk with hk | rfl
            · exact hh k hk
            · exact hash_of_dHash hd

/-- `[elem for elem, count in self.items() if not count > 0]` (`filterPy`) raises what the first
raising `count > 0` raises, and otherwise keeps the items answered false. -/
theorem filterPy_gt (N : Num ν) :
    ∀ (s : D κ ν), filterPy (fun (p : κ × ν) => do let b ← N.gt p.2 N.zero; pure (!b)) s =
      match s.mapM (fun p => N.gt p.2 N.zero) with
      | .error e => .error e
      | .ok _ => .ok (s.filter (fun p => !gtTrue N p))
  | [] => rfl
  | p :: t => by
    simp only [filterPy, List.mapM_cons]
    cases hg : N.gt p.2 N.zero with
    | error e => rfl
    | ok b =>
      simp only [ok_bind]
      rw [filterPy_gt N t]
      cases t.mapM (fun p => N.gt p.2 N.zero) with
      | error e => rfl
      | ok bs =>
        cases b <;> simp [List.filter_cons, gtTrue, hg]

theorem keepPositive_closed (K : KOps κ) (rk : κ → String) (N : Num ν) (s : D κ ν)
    (hw : D.WF s) (hh : HashOk K s) : keepPositive K rk N s = keepPos N s := by
  unfold keepPositive keepPos
  rw [filterPy_gt N s]
  cases s.mapM (fun p => N.gt p.2 N.zero) with
  | error e => rfl
  | ok bs =>
    simp only
    rw [loopS_pure (g := fun s p => D.del s p.1) _ s (by
      intro s' p hp
      have hp' := (List.mem_filter.1 hp).1
      exact ((delitemGuard_proven κ ν K rk s' p.1).1 (hash_of_mem hh hp')).1)]
    rw [foldl_del s hw]
    congr 1
    apply List.filter_congr
    intro q hq
    have := mem_keys_filter_iff hw hq (fun p => !gtTrue N p)
    cases h : gtTrue N q <;> simp_all

/-- **`self ^= other` for every count type and every operand, raising callbacks included.** For every
key type (hashable keys, as stored keys are), every count type whose `-`, `abs()` and `> 0` (with its
truth test) are any functions that may raise, and every right operand (a `Counter`, a dict, any object:
`other[elem]` and `other.items()` with its iteration are user code that may raise, and the items may
repeat a key or have an unhashable one): `self ^= other` leaves `self` (the same object, which it returns
when nothing raised) holding `ixorSpec`: first every value of `self` replaced in place, in `self`'s order,
by `abs(count - other[elem])` until the first exception, which stops everything keeping the values
already replaced; then `other.items()` is called and iterated, each key hashed, each key not yet in
`self` appended with `abs(count)`, until the first exception (from the call, `next()`, `hash()` or
`abs()`), which keeps what was appended; then `count > 0` asked of every item, and either exactly the
items answered true remain, in order, or the first exception of `>` leaves `self` as the loops left it.

So an in-place update that rolled back on an exception, skipped `abs`, appended a key already present,
let `other`'s count win for a key of `self`, kept non-positive results, or returned a new object fails it.

Source: docstring, Lib/collections/__init__.py:1020-1026; :1028-1033, :956-961. Type invariants: a
dict's keys are distinct and hash. -/
def IxorLaw : Prop :=
  ∀ (κ ν : Type) [DecidableEq κ] (K : KOps κ) (rk : κ → String) (N : Num ν) (self : CObj κ ν) (o : IOpnd κ ν),
    D.WF self.data → HashOk K self.data →
    ixorObj K rk N self o =
      ({ self with data := (ixorSpec K N self.data o).1 },
        match (ixorSpec K N self.data o).2 with
        | none => .ok self.id
        | some e => .error e)

theorem ixor_closed (K : KOps κ) (rk : κ → String) (N : Num ν) (a : D κ ν) (o : IOpnd κ ν)
    (hw : D.WF a) (hh : HashOk K a) : ixorC K rk N a o = ixorSpec K N a o := by
  have h1 := loop_vmap K (ixorVal N o) (fun s (p : κ × ν) => do
      let x ← o.getitem p.1
      let d ← N.sub p.2 x
      let v ← N.abs d
      dSet K s p.1 v) (by
        intro s p
        simp only [ixorVal]
        cases o.getitem p.1 with
        | error e => rfl
        | ok x =>
          simp only [ok_bind]
          cases N.sub p.2 x with
          | error e => rfl
          | ok d => rfl) a [] (by simpa using hw) hh
  simp only [List.nil_append] at h1
  unfold ixorC ixorSpec
  rw [h1]
  have hw1 : D.WF (vmap (ixorVal N o) a).1 := by unfold D.WF at hw ⊢; rw [vmap_keys]; exact hw
  have hh1 : HashOk K (vmap (ixorVal N o) a).1 := by intro k hk; rw [vmap_keys] at hk; exact hh k hk
  generalize vmap (ixorVal N o) a = r1 at hw1 hh1
  obtain ⟨s1, e1⟩ := r1
  cases e1 with
  | some e => rfl
  | none =>
    simp only [Out.andThen]
    cases hi : o.items with
    | error e => simp [forPy]
    | ok it =>
      simp only [forPy, forIt]
      rw [loop_appendNew K N it.xs s1 hw1]
      have hinv := appendNew_inv K N.abs it.xs s1 hw1 hh1
      generalize appendNew K N.abs s1 it.xs = r2 at hinv
      obtain ⟨s2, e2⟩ := r2
      cases e2 with
      | some e => rfl
      | none =>
        simp only
        cases it.stop with
        | some e => rfl
        | none => exact keepPositive_closed K rk N s2 hinv.1 hinv.2

theorem ixorLaw_proven : IxorLaw := by
  intro κ ν _ K rk N self o hw hh
  unfold ixorObj
  rw [ixor_closed K rk N self.data o hw hh]
  rfl

/-! ### Witnesses, each checked on 3.15.2 (`coll_V` of the difftest is `vNum`) -/

/-- The docstring example with a subclass on the left: the result is a plain `Counter`. -/
example : xorObj kStr intNum 2 ⟨1, "coll_SubCounter", [("a", 5), ("b", 3), ("c", 2), ("d", 2)]⟩
    (.ctr [("a", 1), ("b", 3), ("c", 5), ("e", 1)]) =
    some (.ok ⟨2, "Counter", [("a", 4), ("c", 3), ("d", 2), ("e", 1)]⟩) := by decide +kernel

/-- `Counter(a=V(95)) ^ Counter(a=V(2))`: `abs(V(93))`'s truth test raises. -/
example : xorObj kStr vNum 2 ⟨1, "Counter", [("a", 95)]⟩ (.ctr [("a", 2)]) =
    some (.error (.named "OSError" "bool")) := by decide +kernel

/-- `c ^= {'b': V(1)}` with `c = Counter(a=V(3), b=V(1))`: `other['a']` raises `KeyError('a')` first,
`c` unchanged. -/
example : ixorObj kStr rkStr vNum ⟨1, "Counter", [("a", 3), ("b", 1)]⟩ (dictOpnd kStr rkStr [("b", 1)]) =
    (⟨1, "Counter", [("a", 3), ("b", 1)]⟩, .error (.keyError "'a'")) := by decide +kernel

/-- `c ^= Counter(a=V(1))` with `c = Counter(a=V(3), b=V(91))`: `a` is replaced, then `V(91) - 0` raises;
the replaced value stays. -/
example : ixorObj kStr rkStr vNum ⟨1, "Counter", [("a", 3), ("b", 91)]⟩ (ctrOpnd kStr vNum [("a", 1)]) =
    (⟨1, "Counter", [("a", 2), ("b", 91)]⟩, .error (.valueError "sub")) := by decide +kernel

/-- `c ^= coll_IO([('a', V(1)), ('c', V(-2))], tail=True)` with `c = Counter(a=V(3))`: the new key `c`
is appended before `items()` raises, and `_keep_positive` does not run. -/
example : ixorObj kStr rkStr vNum ⟨1, "Counter", [("a", 3)]⟩ (ioOpnd [("a", 1), ("c", -2)] true) =
    (⟨1, "Counter", [("a", 2), ("c", 2)]⟩, .error (.valueError "boom")) := by decide +kernel

/-- `c ^= Counter(b=-2, a=3)` with `c = Counter(a=3)`: the zero count is dropped and `c` itself is
returned. -/
example : ixorObj kStr rkStr intNum ⟨1, "Counter", [("a", 3)]⟩ (ctrOpnd kStr intNum [("b", -2), ("a", 3)]) =
    (⟨1, "Counter", [("b", 2)]⟩, .ok 1) := by decide +kernel

/-- `c ^= Counter()` with `c = Counter(a=V(3), b=V(94))`: `V(94) > 0` raises inside `_keep_positive`,
which deletes nothing. -/
example : ixorObj kStr rkStr vNum ⟨1, "Counter", [("a", 3), ("b", 94)]⟩ (ctrOpnd kStr vNum []) =
    (⟨1, "Counter", [("a", 3), ("b", 94)]⟩, .error (.named "RuntimeError" "gt")) := by decide +kernel

end PyLean.CoreLibs.Coll
