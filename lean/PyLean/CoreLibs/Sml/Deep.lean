import PyLean.CoreLibs.Sml.Proofs

/-! What the functions of the three files mean for a program: a cell gives what was put into it, reversed() gives the items from the last to the first and can be copied, and a namespace has the attributes that it was made with. -/

namespace PyLean.CoreLibs.Sml

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt

variable {O E S α β : Type}

/-! ### Cells -/
/-- Writing the field of a cell writes this one. -/
structure Cells (W : World O E S) : Prop where
  put : ∀ c v s, W.isCell c s = true → W.cell c (W.putCell c v s) = v ∧ W.isCell c (W.putCell c v s) = true
  other : ∀ c c' v s, c' ≠ c → W.cell c' (W.putCell c v s) = W.cell c' s
/-- The number of the contents, and a smaller one for an empty cell -/
def rank (v : O → Int) (low : Int) : Option O → Int | none => low | some x => v x

/-! ### reversed -/
/-- next(r), n times; `none` is StopIteration. -/
def nexts (F : Fns) (W : World O E S) (r : O) : Nat → L E S (List (Option O))
  | 0 => return []
  | n + 1 => do let x ← F.revNext W r; let l ← nexts F W r n; return x :: l
/-- The reversed objects that there are stay as they are. -/
def Keep (W : World O E S) (live : O → S → Prop) (s s' : S) : Prop := ∀ r, live r s → live r s' ∧ W.rev r s' = W.rev r s
/-- live says that a reversed object is there; writing its fields writes them. -/
structure Revs (W : World O E S) (live : O → S → Prop) : Prop where
  put : ∀ r v s, live r s → live r (W.putRev r v s) ∧ W.rev r (W.putRev r v s) = v
  new : ∀ t v s, live (W.newRev t v s).1 (W.newRev t v s).2 ∧ W.rev (W.newRev t v s).1 (W.newRev t v s).2 = v
/-- q is a sequence without `__reversed__` with the items l, for as long as N holds; its methods can change what is no reversed object. -/
structure Items (W : World O E S) (live : O → S → Prop) (N : S → Prop) (q : O) (l : List O) : Prop where
  special : ∀ s, N s → ∃ s', W.special q s = (.ok none, s') ∧ N s' ∧ Keep W live s s'
  isSeq : ∀ s, N s → W.isSeq q s = true
  size : ∀ s, N s → ∃ s', W.size q s = (.ok l.length, s') ∧ N s' ∧ Keep W live s s'
  item : ∀ s (i : Nat) (h : i < l.length), N s → ∃ s', W.getItem q i s = (.ok l[i], s') ∧ N s' ∧ Keep W live s s'
  put : ∀ r v s, N s → N (W.putRev r v s)
  new : ∀ t v s, N s → N (W.newRev t v s).2
/-- What n calls of next() give when k items are left -/
def left (l : List O) (k n : Nat) : List (Option O) := ((l.take k).reverse.map some ++ List.replicate n none).take n

/-! ### Namespaces -/
/-- What there is stays, with its dict, and each dict but x has the same values. -/
def Same (W : World O E S) (at_ : O → O → S → Option O) (old : O → S → Prop) (x : Option O) (s s' : S) : Prop :=
  ∀ z, old z s → old z s' ∧ W.dict z s' = W.dict z s ∧ W.exactDict z s' = W.exactDict z s ∧ (some z ≠ x → ∀ k, at_ z k s' = at_ z k s)
/-- x is a new namespace with a new dict, and nothing else is changed. -/
structure New (W : World O E S) (at_ : O → O → S → Option O) (old : O → S → Prop) (isD : O → Prop) (x : O) (s s' : S) : Prop where
  new : ¬old x s
  there : old x s'
  isNs : W.isNs x s' = true
  newDict : ¬old (W.dict x s') s
  dict : old (W.dict x s') s'
  real : isD (W.dict x s')
  same : Same W at_ old none s s'
/-- old says that an object is there, isD that it is a dict, at_ d k is the value of the key k in the dict d, and str that a key is a str. -/
structure Dicts (W : World O E S) (at_ : O → O → S → Option O) (old : O → S → Prop) (isD str : O → Prop) : Prop where
  keys : ∀ d s, old d s → (∀ k v, at_ d k s = some v → str k) → W.strKeys d s = true
  update : ∀ d e s, isD d → isD e → old d s → old e s → ∃ s', W.update d e s = (.ok (), s') ∧ (∀ k, at_ d k s' = (at_ e k s).or (at_ d k s)) ∧ Same W at_ old (some d) s s' ∧ ∀ x, W.isNs x s' = W.isNs x s
  made : ∀ t s, let x := W.alloc t s; let d := W.newDict x.2; let s' := W.putDict x.1 d.1 d.2; New W at_ old isD x.1 s s' ∧ ∀ k, at_ (W.dict x.1 s') k s' = none
/-- The value that a dict, when there is one, has for a key -/
def got (at_ : O → O → S → Option O) (d : Option O) (s : S) (k : O) : Option O := d.bind fun d => at_ d k s
/-- type(*args, **kwds) of a namespace -/
def made (F : Fns) (W : World O E S) (t : O) (args : List O) (kwds : Option O) : L E S O := do
  let x ← F.nsNew W t
  F.nsInit W x args kwds
  return x

structure Deep (F : Fns) : Prop where
  /-- cell_contents and PyCell_Get() give what cell_contents = v or PyCell_Set() put there, and nothing behind `del`. -/
  putGet : ∀ {O E S : Type} (W : World O E S), Cells W → ∀ c v s, W.isCell c s = true → ∃ s', Gives (F.cellSet W c v) s (.ok (), s') ∧ Gives (F.cellPut W c v) s (.ok (), s') ∧ Gives (F.cellGet W c) s' (.ok v, s') ∧
    Gives (F.cellContents W c) s' (match v with | some x => .ok x | none => .error (.new "ValueError" "Cell is empty"), s') ∧ ∀ c', c' ≠ c → W.cell c' s' = W.cell c' s
  /-- When the contents compare as numbers do, so do the cells, and an empty one is below all. -/
  order : ∀ {O E S : Type} (W : World O E S) a b c s (v : O → Int) low, W.isCell a s = true → W.isCell b s = true → (∀ x, W.cell a s = some x ∨ W.cell b s = some x → low < v x) →
    (∀ x z, W.cell a s = some x → W.cell b s = some z → W.richCmp x z c s = (.ok (W.ofBool (cmpInt (v x) (v z) c)), s)) → Gives (F.cellRich W a b c) s (.ok (W.ofBool (cmpInt (rank v low (W.cell a s)) (rank v low (W.cell b s)) c)), s)
  /-- for x in reversed(q): the items from the last to the first, then StopIteration for ever -/
  walk : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) live N q l, Revs W live → Items W live N q l → ∀ t n s, N s → ∃ s', Gives (do let r ← F.revNew W t q; nexts F W r n) s (.ok (left l l.length n), s')
  /-- The same from each place, and `__length_hint__` is the number of the items that are left. -/
  rest : ∀ {O E S : Type} (W : World O E S) live N q l, Revs W live → Items W live N q l → ∀ r (k : Nat) s, N s → live r s → k ≤ l.length → W.rev r s = ⟨k - 1, some q⟩ →
    (∀ n, ∃ s', Gives (nexts F W r n) s (.ok (left l k n), s')) ∧ ∃ s', Gives (F.revLen W r) s (.ok (W.int k s').1, (W.int k s').2)
  /-- `__setstate__(j)` goes to the nearest place that there is, for one that is not used up. -/
  jump : ∀ {O E S : Type} (W : World O E S) live N q l, Revs W live → Items W live N q l → ∀ r x (j : Int) (k : Nat) s, N s → live r s → 0 < k → k ≤ l.length → W.rev r s = ⟨k - 1, some q⟩ → W.asSsize x s = (.ok j, s) →
    ∃ s', Gives (F.revSet W r x) s (.ok W.none, s') ∧ N s' ∧ live r s' ∧ W.rev r s' = ⟨max (-1) (min j (l.length - 1)), some q⟩
  /-- What copy.copy() and pickle do with the answer of `__reduce__`, reversed(q) and `__setstate__(index)`, makes an iterator at the same place. -/
  copy : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) live N q l, Revs W live → Items W live N q l → ∀ t x (k : Nat) s, N s → 0 < k → k ≤ l.length → (∀ s, W.asSsize x s = (.ok (k - 1), s)) →
    ∃ r s', Gives (do let r ← F.revNew W t q; let _ ← F.revSet W r x; return r) s (.ok r, s') ∧ N s' ∧ live r s' ∧ W.rev r s' = ⟨k - 1, some q⟩
  /-- SimpleNamespace(a, **k): a new object whose attributes are those of k, and those of the dict a that are not in k -/
  attrs : ∀ {O E S : Type} (W : World O E S) at_ old isD str, Dicts W at_ old isD str → ∀ t (a k : Option O) s, (∀ d, a = some d ∨ k = some d → isD d ∧ old d s ∧ ∀ q v, at_ d q s = some v → str q) → (∀ d, a = some d → W.exactDict d s = true) →
    ∃ x s', Gives (made F W t a.toList k) s (.ok x, s') ∧ New W at_ old isD x s s' ∧ ∀ q, at_ (W.dict x s') q s' = (got at_ k s q).or (got at_ a s q)
  /-- _PyNamespace_New(k) -/
  attrsC : ∀ {O E S : Type} (W : World O E S) at_ old isD str, Dicts W at_ old isD str → ∀ (k : Option O) s, (∀ d, k = some d → isD d ∧ old d s) → ∃ x s', Gives (F.nsMake W k) s (.ok x, s') ∧ New W at_ old isD x s s' ∧ ∀ q, at_ (W.dict x s') q s' = got at_ k s q
  /-- copy.replace(x, **k), for a class whose call without arguments gives a new empty namespace: the attributes of k, and those of x that are not in k; x is as it was. -/
  replace : ∀ {O E S : Type} (W : World O E S) at_ old isD str, Dicts W at_ old isD str → ∀ x (k : Option O) r s s1, W.callNo (W.typeOf x s) s = (.ok r, s1) → New W at_ old isD r s s1 → (∀ q, at_ (W.dict r s1) q s1 = none) → old x s → isD (W.dict x s) → old (W.dict x s) s → (∀ d, k = some d → isD d ∧ old d s) →
    ∃ s', Gives (F.nsReplace W x [] k) s (.ok r, s') ∧ New W at_ old isD r s s' ∧ ∀ q, at_ (W.dict r s') q s' = (got at_ k s q).or (at_ (W.dict x s) q s)
  /-- repr(x) when the keys are str that are not empty and the repr() of the values, t, change nothing: NAME(key=repr, ...) in the order of the dict -/
  text : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s s1 (ps : List (O × O)) (t : O → String), W.enter x s = (.ok false, s1) → W.keys (W.dict x s1) s1 = ps.map (·.1) →
    (∀ p ∈ ps, W.isStr p.1 s1 = true ∧ W.text p.1 s1 ≠ "" ∧ W.get (W.dict x s1) p.1 s1 = (.ok (some p.2), s1) ∧ W.repr p.2 s1 = (.ok (t p.2), s1)) →
    Gives (F.nsRepr W x) s (.ok s!"{if W.typeOf x s = W.nsType then "namespace" else W.tpName x s}({", ".intercalate (ps.map fun p => s!"{W.text p.1 s1}={t p.2}")})", W.leave x s1)

/-! ### Proofs -/
theorem ask_ok {r : Except E α × S} {a : α} {s : S} {y : Res E S β} {K : α → S → Prop} (e : r = (.ok a, s)) (h : K a s) : Ask r y K := by rw [e]; exact h
theorem opt_n {A : Prop} {B : α → Prop} (h : A) : Opt none A B := ⟨fun _ => h, nofun⟩
theorem opt_s {A : Prop} {B : α → Prop} {a : α} (h : B a) : Opt (some a) A B := ⟨nofun, fun _ e => by cases e; exact h⟩
theorem then_ {m : L E S α} {k : α → L E S β} {s s1 : S} {a : α} {y : Res E S β} (h : Gives m s (.ok a, s1)) (g : Gives (k a) s1 y) : Gives (m >>= k) s y := gives_bind.2 ⟨_, h, g⟩
theorem ret_ {a : α} {s : S} : Gives (pure a : L E S α) s (.ok a, s) := gives_pure.1 rfl
section
variable {F : Fns} (h : Law F) {W : World O E S} {live : O → S → Prop} {N : S → Prop} {q : O} {l : List O} (R : Revs W live) (I : Items W live N q l)
include h
theorem next_none {r : O} {s : S} (v : live r s) (e : (W.rev r s).index < 0) (R : Revs W live) : ∃ s', Gives (F.revNext W r) s (.ok none, s') ∧ live r s' ∧ (W.rev r s').index < 0 :=
  ⟨_, (h.revNext W r s _).1 ⟨fun g => absurd g (by omega), fun _ => rfl⟩, (R.put r _ s v).1, by rw [(R.put r _ s v).2]; exact (by decide : (-1 : Int) < 0)⟩
theorem nexts_none (R : Revs W live) {r : O} : ∀ (n : Nat) (s : S), live r s → (W.rev r s).index < 0 → ∃ s', Gives (nexts F W r n) s (.ok (List.replicate n none), s')
  | 0, s, _, _ => ⟨s, ret_⟩
  | n + 1, s, v, e => by
    obtain ⟨s1, a, v1, e1⟩ := next_none h v e R
    obtain ⟨s2, b⟩ := nexts_none R n s1 v1 e1
    exact ⟨s2, then_ a (then_ b ret_)⟩
include R I
theorem next_some {r : O} {s : S} {k : Nat} (v : live r s) (n : N s) (lt : k < l.length) (e : W.rev r s = ⟨k, some q⟩) : ∃ s', Gives (F.revNext W r) s (.ok (some l[k]), s') ∧ N s' ∧ live r s' ∧ W.rev r s' = ⟨(k : Int) - 1, some q⟩ := by
  obtain ⟨s1, a, n1, kp⟩ := I.item s k lt n
  have k1 := kp r v
  refine ⟨W.putRev r ⟨(k : Int) - 1, some q⟩ s1, (h.revNext W r s _).1 ?_, I.put _ _ _ n1, R.put r _ s1 k1.1⟩
  rw [e]; refine ⟨fun _ => opt_s ?_, fun g => absurd (Int.natCast_nonneg k) g⟩
  show Try (W.getItem q k s) _ _
  rw [a]; show _ = _; rw [k1.2, e]
theorem nexts_some {r : O} : ∀ (k n : Nat) (s : S), N s → live r s → k ≤ l.length → W.rev r s = ⟨(k : Int) - 1, some q⟩ → ∃ s', Gives (nexts F W r n) s (.ok (left l k n), s')
  | _, 0, s, _, _, _, _ => ⟨s, by unfold left; rw [List.take_zero]; exact ret_⟩
  | 0, n + 1, s, _, v, _, e => by
    obtain ⟨s', g⟩ := nexts_none h R (n + 1) s v (by rw [e]; exact (by decide : ((0 : Nat) : Int) - 1 < 0))
    exact ⟨s', by unfold left; simpa using g⟩
  | k + 1, n + 1, s, m, v, le, e => by
    obtain ⟨s1, a, n1, v1, e1⟩ := next_some h R I v m (k := k) le (by rw [e]; congr 1; omega)
    obtain ⟨s2, b⟩ := nexts_some k n s1 n1 v1 (by omega) e1
    refine ⟨s2, ?_⟩
    have t : left l (k + 1) (n + 1) = some l[k] :: left l k n := by
      unfold left; rw [List.take_succ_eq_append_getElem le, List.reverse_append]
      simp [List.replicate_succ', ← List.append_assoc, List.take_append]
    rw [t]; exact then_ a (then_ b ret_)
theorem rev_new [DecidableEq O] (t : O) {s : S} (n : N s) : ∃ r s', Gives (F.revNew W t q) s (.ok r, s') ∧ N s' ∧ live r s' ∧ W.rev r s' = ⟨(l.length : Int) - 1, some q⟩ := by
  obtain ⟨s1, a, n1, _⟩ := I.special s n
  obtain ⟨s2, b, n2, _⟩ := I.size s1 n1
  refine ⟨_, _, (h.revNew W t q s _).1 (ask_ok a (opt_n ⟨fun g => absurd (g.symm.trans (I.isSeq _ n1)) (by decide), fun _ => ask_ok b fun r s3 e => ?_⟩)), I.new t _ s2 n2, R.new t _ s2⟩
  rw [e]
theorem jump_ {r x : O} {j : Int} {k : Nat} {s : S} (n : N s) (v : live r s) (p : 0 < k) (e : W.rev r s = ⟨(k : Int) - 1, some q⟩) (a : W.asSsize x s = (.ok j, s)) :
    ∃ s', Gives (F.revSet W r x) s (.ok W.none, s') ∧ N s' ∧ live r s' ∧ W.rev r s' = ⟨max (-1) (min j ((l.length : Int) - 1)), some q⟩ := by
  obtain ⟨s1, b, n1, kp⟩ := I.size s n
  have k1 := kp r v
  refine ⟨_, (h.revSet W r x s _).1 (ask_ok a ⟨fun _ => ?_, fun g => absurd (show (W.rev r s).index ≠ -1 by rw [e]; show (k : Int) - 1 ≠ -1; omega) g⟩), I.put r ⟨_, some q⟩ _ n1, R.put r _ s1 k1.1⟩
  rw [e]; refine opt_s (ask_ok b ?_)
  rw [k1.2, e]
  have c : (if j < -1 then -1 else if j > (l.length : Int) - 1 then (l.length : Int) - 1 else j) = max (-1) (min j ((l.length : Int) - 1)) := by
    split
    · omega
    · split <;> omega
  dsimp only; rw [c]
end
section
variable {F : Fns} (h : Law F) {W : World O E S} {at_ : O → O → S → Option O} {old : O → S → Prop} {isD str : O → Prop} (D : Dicts W at_ old isD str)
include D
/-- A dict that was there before goes into the one of a new namespace. -/
theorem fill {x d : O} {s s1 : S} (n : New W at_ old isD x s s1) (i0 : isD d) (o : old d s) : ∃ s2, W.update (W.dict x s1) d s1 = (.ok (), s2) ∧ New W at_ old isD x s s2 ∧ W.dict x s2 = W.dict x s1 ∧ ∀ k, at_ (W.dict x s2) k s2 = (at_ d k s).or (at_ (W.dict x s1) k s1) := by
  obtain ⟨s2, a, b, c, i⟩ := D.update (W.dict x s1) d s1 n.real i0 n.dict (n.same d o).1
  have e : W.dict x s2 = W.dict x s1 := (c x n.there).2.1
  refine ⟨s2, a, ⟨n.new, (c x n.there).1, (i x).trans n.isNs, by rw [e]; exact n.newDict, by rw [e]; exact (c _ n.dict).1, by rw [e]; exact n.real, fun z o => ?_⟩, e, fun k => ?_⟩
  · have p := n.same z o; have r := c z p.1
    exact ⟨r.1, r.2.1.trans p.2.1, r.2.2.1.trans p.2.2.1, fun _ k => (r.2.2.2 (fun f => n.newDict (Option.some.inj f ▸ o)) k).trans (p.2.2.2 nofun k)⟩
  · rw [e, b k, (n.same d o).2.2.2 nofun k]
include h
theorem new_ (t : O) (s : S) : ∃ x s', Gives (F.nsNew W t) s (.ok x, s') ∧ New W at_ old isD x s s' ∧ ∀ k, at_ (W.dict x s') k s' = none := by
  refine ⟨_, _, (h.nsNew W t s _).1 fun x s1 e d s2 f => ?_, D.made t s⟩
  dsimp only; rw [e]; dsimp only; rw [f]
/-- The keywords, when there are any, are the last that go into it. -/
theorem kw_ {x : O} {k : Option O} {s s1 : S} (n : New W at_ old isD x s s1) (o : ∀ d, k = some d → isD d ∧ old d s ∧ ∀ q v, at_ d q s = some v → str q) :
    ∃ s2, KwAt W x k s1 (.ok (), s2) ∧ New W at_ old isD x s s2 ∧ ∀ q, at_ (W.dict x s2) q s2 = (got at_ k s q).or (at_ (W.dict x s1) q s1) := by
  cases k with
  | none => exact ⟨s1, opt_n rfl, n, fun q => rfl⟩
  | some d =>
    obtain ⟨i0, o, st⟩ := o d rfl
    obtain ⟨s2, a, b, _, c⟩ := fill D n i0 o
    have p := n.same d o
    exact ⟨s2, opt_s ⟨fun g => absurd (g.symm.trans (D.keys d s1 p.1 fun q v e => st q v ((p.2.2.2 nofun q).symm.trans e))) (by decide), fun _ => ask_ok a rfl⟩, b, c⟩
end
theorem deep : Deep fns where
  putGet W C c v s i := by
    have p := C.put c v s i
    refine ⟨W.putCell c v s, (law.cellSet W c v s _).1 ⟨fun g => absurd (g.symm.trans i) (by decide), fun _ => rfl⟩, (law.cellPut W c v s _).1 rfl, (law.cellGet W c _ _).1 ⟨fun g => absurd (g.symm.trans p.2) (by decide), fun _ => by rw [p.1]⟩, (law.cellContents W c _ _).1 ?_, fun c' n => C.other c c' v s n⟩
    rw [p.1]; cases v
    · exact opt_n rfl
    · exact opt_s rfl
  order W a b c s v low i j lo e := by
    refine (law.cellRich W a b c s _).1 ⟨fun g => by rw [i, j] at g; exact absurd g (by decide), fun _ => ?_⟩
    generalize W.cell a s = x at *; generalize W.cell b s = z at *
    refine ⟨fun x' z' e1 e2 => ?_, fun e1 e2 => ?_, fun z' e1 e2 => ?_, fun x' e1 e2 => ?_⟩ <;> subst e1 <;> subst e2
    · exact ask_ok (e _ _ rfl rfl) rfl
    · show (Except.ok (W.ofBool (cmpInt low low c)), s) = _; congr 3; cases c <;> simp [cmpInt]
    · have := lo z' (.inr rfl); show (Except.ok (W.ofBool (cmpInt low (v z') c)), s) = _; congr 3; cases c <;> simp [cmpInt] <;> omega
    · have := lo x' (.inl rfl); show (Except.ok (W.ofBool (cmpInt (v x') low c)), s) = _; congr 3; cases c <;> simp [cmpInt] <;> omega
  walk W live N q l R I t n s m := by
    obtain ⟨r, s1, a, n1, v1, e1⟩ := rev_new law R I t m
    obtain ⟨s2, b⟩ := nexts_some law R I l.length n s1 n1 v1 (Nat.le_refl _) e1
    exact ⟨s2, then_ a b⟩
  rest W live N q l R I r k s n v le e := by
    refine ⟨fun m => nexts_some law R I k m s n v le e, ?_⟩
    obtain ⟨s1, b, _, _⟩ := I.size s n
    cases k with
    | zero => exact ⟨s, (law.revLen W r s _).1 ⟨fun _ i s' f => by rw [show W.int ((0 : Nat) : Int) s = _ from f], fun g => absurd (by rw [e]; rfl) g⟩⟩
    | succ k =>
      refine ⟨s1, (law.revLen W r s _).1 ⟨fun g => absurd g (by rw [e]; show ((k + 1 : Nat) : Int) - 1 ≠ -1; omega), fun _ => ?_⟩⟩
      rw [e]; refine opt_s (ask_ok b fun i s' f => ?_)
      have c : (if (l.length : Int) < ((k + 1 : Nat) : Int) - 1 + 1 then 0 else ((k + 1 : Nat) : Int) - 1 + 1) = ((k + 1 : Nat) : Int) := by split <;> omega
      dsimp only at f; rw [c] at f; rw [f]
  jump W live N q l R I r x j k s n v p le e a := jump_ law R I n v p e a
  copy W live N q l R I t x k s n p le a := by
    obtain ⟨r, s1, b, n1, v1, e1⟩ := rev_new law R I t n
    obtain ⟨s2, c, n2, v2, e2⟩ := jump_ law R I n1 v1 (k := l.length) (by omega) e1 (a s1)
    exact ⟨r, s2, then_ b (then_ c ret_), n2, v2, e2.trans (by congr 1; omega)⟩
  attrs W at_ old isD str D t a k s o ex := by
    obtain ⟨x, s1, g, n1, em⟩ := new_ law D t s
    cases a with
    | none =>
      obtain ⟨s2, b, n2, c⟩ := kw_ law D n1 fun d e => o d (.inr e)
      exact ⟨x, s2, then_ g (then_ ((law.nsInit W x [] k s1 _).1 ⟨fun _ => b, nofun, fun f => absurd f (by simp)⟩) ret_), n2, fun q => by rw [c q, em q]; rfl⟩
    | some a =>
      obtain ⟨ia, oa, st⟩ := o a (.inl rfl)
      obtain ⟨s2, b, n2, _, c⟩ := fill D n1 ia oa
      obtain ⟨s3, b3, n3, c3⟩ := kw_ law D n2 fun d e => o d (.inr e)
      have p := n1.same a oa
      refine ⟨x, s3, then_ g (then_ (a := ()) ((law.nsInit W x [a] k s1 _).1 ⟨nofun, fun _ f => ?_, fun f => absurd f (by simp)⟩) ret_), n3, fun q => by rw [c3 q, c q, em q, Option.or_none]; rfl⟩
      cases f
      exact ⟨fun _ => ⟨fun g => absurd (g.symm.trans (D.keys a s1 p.1 fun q v e => st q v ((p.2.2.2 nofun q).symm.trans e))) (by decide), fun _ => ask_ok b b3⟩, fun g => absurd (g.symm.trans (p.2.2.1.trans (ex a rfl))) (by decide)⟩
  attrsC W at_ old isD str D k s o := by
    have m := D.made W.nsType s
    cases k with
    | none =>
      refine ⟨_, _, (law.nsMake W none s _).1 fun x s1 e d s2 f => opt_n ?_, m⟩
      rw [e]; dsimp only; rw [f]
    | some k =>
      obtain ⟨s3, a, n, _, c⟩ := fill D m.1 (o k rfl).1 (o k rfl).2
      refine ⟨_, s3, (law.nsMake W (some k) s _).1 fun x s1 e d s2 f => opt_s ?_, n, fun q => by rw [c q, m.2 q, Option.or_none]; rfl⟩
      rw [e] at a ⊢; dsimp only at a ⊢; rw [f] at a; exact ask_ok a rfl
  replace W at_ old isD str D x k r s s1 ca n em ox id_ od o := by
    have p := n.same x ox
    obtain ⟨s2, a, n2, _, c⟩ := fill D n id_ od
    have a : W.update (W.dict r s1) (W.dict x s1) s1 = (.ok (), s2) := by rw [p.2.1]; exact a
    have em2 : ∀ q, at_ (W.dict r s2) q s2 = at_ (W.dict x s) q s := fun q => by rw [c q, em q, Option.or_none]
    cases k with
    | none => exact ⟨s2, (law.nsReplace W x [] none s _).1 ⟨fun g => absurd rfl g, fun _ => ask_ok ca ⟨fun g => absurd (g.symm.trans n.isNs) (by decide), fun _ => ask_ok a (opt_n rfl)⟩⟩, n2, fun q => em2 q⟩
    | some k =>
      obtain ⟨s3, b, n3, _, d⟩ := fill D n2 (o k rfl).1 (o k rfl).2
      exact ⟨s3, (law.nsReplace W x [] (some k) s _).1 ⟨fun g => absurd rfl g, fun _ => ask_ok ca ⟨fun g => absurd (g.symm.trans n.isNs) (by decide), fun _ => ask_ok a (opt_s (ask_ok b rfl))⟩⟩, n3, fun q => by rw [d q, em2 q]; rfl⟩
  text W x s s1 ps t en ks al := by
    refine (law.nsRepr W x s _).1 (ask_ok en ⟨nofun, fun _ => ⟨(.ok _, s1), ?_, rfl⟩⟩)
    rw [ks]
    have go : ∀ (ps : List (_ × _)) (K : List String → _ → Prop) (y : Res _ _ String), (∀ p ∈ ps, W.isStr p.1 s1 = true ∧ W.text p.1 s1 ≠ "" ∧ W.get (W.dict x s1) p.1 s1 = (.ok (some p.2), s1) ∧ W.repr p.2 s1 = (.ok (t p.2), s1)) →
        K (ps.map fun p => s!"{W.text p.1 s1}={t p.2}") s1 → PairsAt W (W.dict x s1) (ps.map (·.1)) s1 y K := by
      intro ps; induction ps with
      | nil => exact fun _ _ _ h => h
      | cons p ps ih =>
        intro K y al h
        obtain ⟨a, b, c, d⟩ := al p (List.mem_cons_self ..)
        exact ⟨fun _ => ask_ok c (opt_s (ask_ok d (ih _ y (fun p m => al p (List.mem_cons_of_mem _ m)) h))), fun g => absurd ⟨a, b⟩ g⟩
    exact go ps _ _ al rfl
end PyLean.CoreLibs.Sml
