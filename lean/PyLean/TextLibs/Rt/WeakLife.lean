import PyLean.TextLibs.Ws.Body

/-! The death of the items of a `WeakSet` after an operator. A reference is `ref i c`: `c` says whether it has the callback `self._remove`, which takes it out of `data` when the item `i` dies. Two references of one item are equal, whatever `c` is. No item dies during a call; every item here can be referred to, and hash and `==` raise nothing. -/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Rt.Wl

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Ws

inductive O where
  | none | other | fn | item (i : Nat) | ref (i : Nat) (c : Bool) | ws (k : Nat) | set (k : Nat) | lst (l : List Nat) | it (k : Nat) | gen (s : String) (k : Nat)
  deriving DecidableEq, Inhabited
abbrev Refs := List (Nat × Bool)
structure St where
  sets : Nat → Refs
  dat : Nat → Nat
  its : Nat → List Nat := fun _ => []
  top : Nat
abbrev Mk (α : Type) := M St α
def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α := fun m => if m = k then v else f m
def unmodelled {α : Type} : Mk α := raise (.named "unmodelled" "")
def has (i : Nat) (a : Refs) : Bool := a.any (·.1 = i)
/-- A set keeps the reference that it has, when an equal one is added. -/
def insert (i : Nat) (c : Bool) (a : Refs) : Refs := if has i a = true then a else a ++ [(i, c)]
def discard (i : Nat) (a : Refs) : Refs := a.filter (·.1 ≠ i)
def change (k : Nat) (f : Refs → Refs) : Mk Unit := fun s => (.ok (), { s with sets := upd s.sets k (f (s.sets k)) })
def openIt (l : List Nat) : Mk O := fun s => (.ok (.it s.top), { s with its := upd s.its s.top l, top := s.top + 1 })
/-- What an iterable gives: a WeakSet its items -/
def gives (s : St) : O → List Nat | .ws j => (s.sets (s.dat j)).map (·.1) | .lst l => l | _ => []
def nextO : O → Mk (Option O)
  | .it k => fun s => match s.its k with | [] => (.ok Option.none, s) | i :: r => (.ok (some (.item i)), { s with its := upd s.its k r })
  | _ => unmodelled
def call1 (n : String) (a : List O) : Mk O := match n, a with
  | "ref(_)", [.item i] => pure (.ref i false)
  | "ref(_, _)", [.item i, .fn] => pure (.ref i true)
  | "iter(_)", [o] => fun s => openIt (gives s o) s
  | "_.clear()", [.set k] => do change k fun _ => []; return .none
  | "_.add(_)", [.set k, .ref i c] => do change k (insert i c); return .none
  | "(ref(item) for item in _)", [.it k] => pure (.gen n k)
  | "(ref(item, self._remove) for item in _), self", [.it k, .ws _] => pure (.gen n k)
  | _, _ => unmodelled
def world (call : String → List O → Mk O) : World St O where
  none := .none
  bool _ := .other
  int _ := .other
  str _ := .other
  tup _ := .other
  lst _ := .other
  typ _ := .other
  sentinel := .other
  builtinLimit := .other
  notImplemented := .other
  isNone o := match o with | .none => true | _ => false
  same a b := decide (a = b)
  same_eq := by simp
  attr n o := match n, o with | "data", .ws k => fun s => (.ok (.set (s.dat k)), s) | "_remove", .ws k => pure .fn | _, _ => unmodelled
  setattr _ _ _ := unmodelled
  call := call
  num _ _ := unmodelled
  test _ _ := unmodelled
  truth _ := unmodelled
  text _ := unmodelled
  next := nextO
  pair _ := unmodelled
  triple _ := unmodelled
  quad _ := unmodelled
  isExc c e := c == e.className
def w1 : World St O := world call1
/-- The references that a generator expression gives, by its mirrored body, taken by `u` into the set `k` -/
def drain (n k : Nat) (u : Nat → Bool → Refs → Refs) : O → Mk Unit
  | .gen "(ref(item) for item in _)" j => refsGen w1 n (into k u) (.it j)
  | .gen "(ref(item, self._remove) for item in _), self" j => refsRemGen w1 n (into k u) (.ws 0) (.it j)
  | _ => unmodelled
where into (k : Nat) (u : Nat → Bool → Refs → Refs) : O → Mk Unit | .ref i c => change k (u i c) | _ => unmodelled
/-- A new set of what the generator gives, if `p` takes it -/
def collect (n : Nat) (p : Nat → Bool) (g : O) : Mk Refs := fun s =>
  match drain n s.top (fun i c a => if p i = true then insert i c a else a) g { s with sets := upd s.sets s.top [], top := s.top + 1 } with
  | (.ok _, s') => (.ok (s'.sets s.top), s')
  | (.error e, s') => (.error e, s')
/-- The methods of a builtin set with a generator, as Objects/setobject.c has them: the intersection is a new set of the keys that the generator gives (:1762-1785), and the symmetric difference first makes a set of them. -/
def call2 (n : Nat) (m : String) (a : List O) : Mk O := match m, a with
  | "_.difference_update(_)", [.set k, g] => do drain n k (fun i _ a => discard i a) g; return .none
  | "_.intersection_update(_)", [.set k, g] => fun s => (do let l ← collect n (fun i => has i (s.sets k)) g; change k fun _ => l; return O.none : Mk O) s
  | "_.symmetric_difference_update(_)", [.set k, g] => do let l ← collect n (fun _ => true) g; change k (l.foldl fun a r => if has r.1 a = true then discard r.1 a else a ++ [r]); return .none
  | m, a => call1 m a
def w2 (n : Nat) : World St O := world (call2 n)
abbrev FO := Nat → O → O → Mk O
def isub : FO := fun n => orClear (w2 n) "_.difference_update(_)" genRefs false
def ixor : FO := fun n => orClear (w2 n) "_.symmetric_difference_update(_)" genRem true
def iandV : FO := fun n => iand (w2 n)
/-- `x.add(i)`, for the item `i` that is the first of the list `o` -/
def addV : FO := fun n x o => match o with | .lst (i :: _) => (do Ws.add w1 x (.item i); return x) | _ => unmodelled

/-- The item `i` dies: the callbacks of its references take them out of the sets. -/
def dies (s : St) (i : Nat) : St := { s with sets := fun k => (s.sets k).filter fun r => !(r.1 == i && r.2) }
/-- `len(x)`: the number of the references in `data` -/
def count (s : St) (x : Nat) : Nat := (s.sets (s.dat x)).length
/-- All references of `x` were made by `add`, as they are in a WeakSet that no `&=` has touched. -/
def Fine (s : St) (x : Nat) : Prop := ∀ r ∈ s.sets (s.dat x), r.2 = true
/-- After the operator, when all items that are in the set have died, `len(self)` is 0. More: no item that has died is in `data`. -/
def Forgets (f : FO) : Prop := ∀ (s : St) (n x : Nat) (o : O), x < s.top → s.dat x < s.top → Fine s x → (gives s o).length < n →
  let r := f n (.ws x) o s
  ∀ dead : List Nat, (∀ i ∈ dead, i ∉ ((dead.foldl dies r.2).sets (r.2.dat x)).map (·.1)) ∧ ((∀ a ∈ r.2.sets (r.2.dat x), a.1 ∈ dead) → count (dead.foldl dies r.2) x = 0)

theorem dies_all (x : Nat) : ∀ (dead : List Nat) (s : St), Fine s x → (dead.foldl dies s).dat = s.dat ∧ ∀ r, r ∈ (dead.foldl dies s).sets (s.dat x) ↔ r ∈ s.sets (s.dat x) ∧ r.1 ∉ dead
  | [], s, _ => by simp
  | i :: l, s, h => by
    have h' : Fine (dies s i) x := fun r hr => h r (List.mem_filter.1 hr).1
    obtain ⟨a, b⟩ := dies_all x l (dies s i) h'
    refine ⟨a, fun r => ?_⟩
    rw [List.foldl_cons]
    refine (b r).trans ?_
    show r ∈ (s.sets (s.dat x)).filter _ ∧ _ ↔ _
    rw [List.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; simp [h r h1] at h2; exact ⟨h1, by simp [h2, h3]⟩
    · rintro ⟨h1, h2⟩; simp at h2; exact ⟨⟨h1, by simp [h2.1]⟩, h2.2⟩
theorem forgets_of {f : FO} (h : ∀ (s : St) (n x : Nat) (o : O), x < s.top → s.dat x < s.top → Fine s x → (gives s o).length < n → Fine (f n (.ws x) o s).2 x) : Forgets f := by
  intro s n x o h1 h2 h3 h4 r dead
  obtain ⟨a, b⟩ := dies_all x dead r.2 (h s n x o h1 h2 h3 h4)
  refine ⟨fun i hi hm => ?_, fun hd => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; exact ((b p).1 hp).2 hi
  · unfold count; rw [a, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    intro p hp; have := (b p).1 hp; exact this.2 (hd p this.1)

/-- A loop whose passes keep `I` for the set `k` and leave the rest -/
theorem loop {body : Unit → O → Mk Unit} (k j : Nat) (I : Refs → Prop) (hb : ∀ i s, I (s.sets k) → ∃ a, I a ∧ body () (.item i) s = (.ok (), { s with sets := upd s.sets k a })) :
    ∀ (l : List Nat) (n : Nat) (s : St), l.length < n → s.its j = l → I (s.sets k) → ∃ s', forX w1 body (.it j) n () s = (.ok (), s') ∧ I (s'.sets k) ∧ (∀ m, m ≠ k → s'.sets m = s.sets m) ∧ s'.dat = s.dat ∧ s'.top = s.top
  | [], n + 1, s, _, h, hi => by
    have e1 : w1.next (.it j) s = (.ok none, s) := by show (match s.its j with | [] => _ | v :: r => _ : Except PyExc (Option O) × St) = _; rw [h]
    exact ⟨s, by rw [forX, bind_run, e1]; rfl, hi, fun _ _ => rfl, rfl, rfl⟩
  | i :: l, n + 1, s, hn, h, hi => by
    let s1 : St := { s with its := upd s.its j l }
    have e1 : w1.next (.it j) s = (.ok (some (.item i)), s1) := by show (match s.its j with | [] => _ | v :: r => _ : Except PyExc (Option O) × St) = _; rw [h]
    obtain ⟨a, ha, e2⟩ := hb i s1 hi
    obtain ⟨s', e, h1, h2, h3, h4⟩ := loop k j I hb l n { s1 with sets := upd s1.sets k a } (by simp at hn; omega) (by simp [s1, upd]) (by simpa [upd] using ha)
    refine ⟨s', by rw [forX, bind_run, e1]; dsimp only; rw [bind_run, e2]; exact e, h1, fun m hm => ?_, h3, h4⟩
    rw [h2 m hm]; simp [upd, hm, s1]
  | _, 0, _, hn, _, _ => absurd hn (by omega)
def FineL (a : Refs) : Prop := ∀ r ∈ a, r.2 = true
theorem insert_fine {i : Nat} {a : Refs} (h : FineL a) : FineL (insert i true a) := by
  unfold insert; split
  · exact h
  · intro r hr; rcases List.mem_append.1 hr with h' | h'
    · exact h r h'
    · simp at h'; rw [h']
theorem discard_fine {i : Nat} {a : Refs} (h : FineL a) : FineL (discard i a) := fun r hr => h r (List.mem_filter.1 hr).1
theorem toggles_fine : ∀ (l a : Refs), FineL l → FineL a → FineL (l.foldl (fun a r => if has r.1 a = true then discard r.1 a else a ++ [r]) a)
  | [], a, _, h => h
  | r :: l, a, hl, h => by
    rw [List.foldl_cons]
    refine toggles_fine l _ (fun x hx => hl x (by simp [hx])) ?_
    split
    · exact discard_fine h
    · intro x hx; rcases List.mem_append.1 hx with h' | h'
      · exact h x h'
      · simp at h'; rw [h']; exact hl r (by simp)
theorem add_fine : Forgets addV := by
  refine forgets_of fun s n x o h1 h2 h3 h4 => ?_
  unfold addV
  cases o with
  | lst l => cases l with
    | nil => exact h3
    | cons i l =>
      show FineL (upd s.sets (s.dat x) (insert i true (s.sets (s.dat x))) (s.dat x))
      simp only [upd, if_true]; exact insert_fine h3
  | _ => exact h3
def opened (s : St) (o : O) : St := { s with its := upd s.its s.top (gives s o), top := s.top + 1 }
theorem call_iter (n : Nat) (o : O) (s : St) : (w2 n).call "iter(_)" [o] s = (.ok (.it s.top), opened s o) := rfl
theorem call_refs (n k : Nat) : (w2 n).call genRefs [.it k] = pure (.gen genRefs k) := rfl
theorem call_rem (n k x : Nat) : (w2 n).call genRem [.it k, .ws x] = pure (.gen genRem k) := rfl
theorem call_diff (n k j : Nat) : (w2 n).call "_.difference_update(_)" [.set k, .gen genRefs j] = (do refsGen w1 n (drain.into k fun i _ a => discard i a) (.it j); return .none) := rfl
theorem call_sym (n k j : Nat) : (w2 n).call "_.symmetric_difference_update(_)" [.set k, .gen genRem j] = (do let l ← collect n (fun _ => true) (.gen genRem j); change k (l.foldl fun a r => if has r.1 a = true then discard r.1 a else a ++ [r]); return .none) := rfl
theorem drain_rem (n k j : Nat) (u : Nat → Bool → Refs → Refs) : drain n k u (.gen genRem j) = refsRemGen w1 n (drain.into k u) (.ws 0) (.it j) := rfl
theorem dat_run (n x : Nat) (s : St) : Ws.dat (w2 n) (.ws x) s = (.ok (.set (s.dat x)), s) := rfl
theorem sub_fine : Forgets isub := by
  refine forgets_of fun s n x o h1 h2 h3 h4 => ?_
  unfold isub orClear
  by_cases hx : (w2 n).same (.ws x) o = true
  · rw [if_pos hx]
    show FineL (upd s.sets (s.dat x) [] (s.dat x)); simp [upd, FineL]
  · obtain ⟨s', e, a1, a2, a3, a4⟩ := loop (body := fun _ i => do drain.into (s.dat x) (fun i _ a => discard i a) (← w1.call "ref(_)" [i])) (s.dat x) s.top FineL (fun i t ht => ⟨discard i (t.sets (s.dat x)), discard_fine ht, rfl⟩) (gives s o) n (opened s o) h4 (by simp [opened, upd]) h3
    have e : refsGen w1 n (drain.into (s.dat x) fun i _ a => discard i a) (.it s.top) (opened s o) = (.ok (), s') := e
    rw [if_neg hx, bind_run, if_neg (by decide)]
    unfold withRefs
    rw [bind_run, dat_run]; dsimp only
    rw [bind_run, call_iter]; dsimp only
    rw [bind_run, call_refs]; dsimp only [pure_run]
    rw [call_diff, bind_run, e]
    show FineL (s'.sets (s'.dat x))
    rw [a3]; exact a1
theorem xor_fine : Forgets ixor := by
  refine forgets_of fun s n x o h1 h2 h3 h4 => ?_
  unfold ixor orClear
  by_cases hx : (w2 n).same (.ws x) o = true
  · rw [if_pos hx]
    show FineL (upd s.sets (s.dat x) [] (s.dat x)); simp [upd, FineL]
  · let s1 : St := { opened s o with sets := upd s.sets (s.top + 1) [], top := s.top + 2 }
    obtain ⟨s', e, a1, a2, a3, a4⟩ := loop (body := fun _ i => do drain.into (s.top + 1) (fun i c a => if true = true then insert i c a else a) (← w1.call "ref(_, _)" [i, ← w1.attr "_remove" (.ws 0)])) (s.top + 1) s.top FineL (fun i t ht => ⟨insert i true (t.sets (s.top + 1)), insert_fine ht, rfl⟩) (gives s o) n s1 h4 (by simp [s1, opened, upd]) (by simp [s1, upd, FineL])
    have e : refsRemGen w1 n (drain.into (s.top + 1) fun i c a => if true = true then insert i c a else a) (.ws 0) (.it s.top) s1 = (.ok (), s') := e
    have c : collect n (fun _ => true) (.gen genRem s.top) (opened s o) = (.ok (s'.sets (s.top + 1)), s') := by
      unfold collect; rw [drain_rem]
      show (match refsRemGen w1 n (drain.into (s.top + 1) fun i c a => if true = true then insert i c a else a) (.ws 0) (.it s.top) s1 with | (.ok _, s') => _ | (.error e, s') => _) = _
      rw [e]; rfl
    rw [if_neg hx, bind_run, if_pos rfl]
    unfold withRefs
    rw [bind_run, dat_run]; dsimp only
    rw [bind_run, call_iter]; dsimp only
    rw [bind_run, call_rem]; dsimp only [pure_run]
    rw [call_sym, bind_run, c]
    show FineL (upd s'.sets (s.dat x) _ (s'.dat x))
    rw [a3]; show FineL (upd s'.sets (s.dat x) _ (s.dat x))
    simp only [upd, if_true]
    refine toggles_fine _ _ a1 ?_
    rw [a2 (s.dat x) (by omega)]
    have : s1.sets (s.dat x) = s.sets (s.dat x) := by simp [s1, upd, show s.dat x ≠ s.top + 1 by omega]
    rw [this]; exact h3
/-- `self -= other`, `self ^= other` and `self.add(item)` -/
def OthersForget : Prop := Forgets isub ∧ Forgets ixor ∧ Forgets addV
theorem othersForget_proven : OthersForget := ⟨sub_fine, xor_fine, add_fine⟩
def AndForgets : Prop := Forgets iandV
/-- Five items; `s &= WeakSet(of the same)`; all die: `len(s)` is still 5. -/
theorem andForgets_refuted : ¬AndForgets := fun h => by
  let d : Refs := [(1, true), (2, true), (3, true), (4, true), (5, true)]
  have := (h { sets := fun _ => d, dat := id, top := 2 } 9 0 (.ws 1) (by decide) (by decide) (by unfold Fine; decide) (by decide) [1, 2, 3, 4, 5]).2 (by decide +kernel)
  exact absurd this (by decide +kernel)
end PyLean.TextLibs.Rt.Wl
