import PyLean.TextLibs.EtC.Iter
import PyLean.TextLibs.EtC.MethodsWrong

/-! Laws of `Iter.lean`, and wrong functions that do not have them. -/

namespace PyLean.TextLibs.EtC
open PyLean
variable {ω : Type}

/-- The new parent is on top, and its first child comes next. The array gets twice its size if it is full, and else it stays. -/
def PushLaw (f : Obj → Obj → M ω Unit) : Prop := ∀ it p s, let i := s.iter it
  (i.stack.length < i.size → f it p s = (.ok (), s.putIter it { i with stack := (p, 0) :: i.stack })) ∧
  (i.size ≤ i.stack.length → f it p s = (.ok (), s.putIter it { i with stack := (p, 0) :: i.stack, size := 2 * i.size }))
/-- The element that comes now, and the iterator after it is taken: the root, once, if there is no parent; else the next child of the parent on top. -/
def Comes (i : Iter) (s : S ω) (e : Obj) (i' : Iter) : Prop := (i.stack = [] ∧ i.root = some e ∧ i' = { i with root := none }) ∨
  ∃ p k rest, i.stack = (p, k) :: rest ∧ (kids s p)[k]? = some e ∧ i' = { i with stack := (p, k + 1) :: rest }
/-- None is passed over without a look at its truth; another object is the answer if it is true. An exception goes on. -/
def Says (E : IO ω) (t : Obj) (s : S ω) (r : Except Exc (Option Obj) × S ω) : Prop := (t = E.none → r = (.ok none, s)) ∧
  (t ≠ E.none → Then (E.truth t) s r fun b s' => (b = true → r = (.ok (some t), s')) ∧ (b = false → r = (.ok none, s')))
/-- What the element `e` gives. For `iter()`: itself, if no tag is looked for or if `e.tag == tag`. For `itertext()`: its text, if its tag is None or a str. -/
def Look (E : IO ω) (i : Iter) (e : Obj) (s : S ω) (r : Except Exc (Option Obj) × S ω) : Prop :=
  (i.gettext = false → (i.sought = E.none → r = (.ok (some e), s)) ∧
    (i.sought ≠ E.none → Then (E.eq (s.get e).tag i.sought) s r fun b s' => (b = true → r = (.ok (some e), s')) ∧ (b = false → r = (.ok none, s')))) ∧
  (i.gettext = true → ((s.get e).tag ≠ E.none ∧ E.isStr (s.get e).tag = false → r = (.ok none, s)) ∧
    ((s.get e).tag = E.none ∨ E.isStr (s.get e).tag = true → Then (getText E e) s r fun t s' => Says E t s' r))
/-- One turn: an element comes, is put on the stack and is looked at; or the parent on top has no child left and goes, and then `itertext()` looks at its tail, but not at that of the root. -/
def Turn (E : IO ω) (it : Obj) (s : S ω) (r : Except Exc (Option Obj) × S ω) : Prop := let i := s.iter it
  (∃ e i' n, Comes i s e i' ∧ (i'.stack.length < i.size → n = i.size) ∧ (i.size ≤ i'.stack.length → n = 2 * i.size) ∧
    let j := { i' with stack := (e, 0) :: i'.stack, size := n }; Look E j e (s.putIter it j) r) ∨
  ∃ e k rest, i.stack = (e, k) :: rest ∧ (kids s e)[k]? = none ∧ let s := s.putIter it { i with stack := rest }
    (i.gettext = false ∨ rest = [] → r = (.ok none, s)) ∧ (i.gettext = true → rest ≠ [] → Then (getTail E e) s r fun t s' => Says E t s' r)
/-- Turns up to the first one that gives something or raises; at the end, without a parent and a root, there is no answer (StopIteration), and nothing changes. -/
inductive Walk (E : IO ω) (it : Obj) : S ω → Except Exc (Option Obj) × S ω → Prop
  | over {s} : (s.iter it).stack = [] → (s.iter it).root = none → Walk E it s (.ok none, s)
  | gives {s x s'} : Turn E it s (.ok (some x), s') → Walk E it s (.ok (some x), s')
  | raises {s e s'} : Turn E it s (.error e, s') → Walk E it s (.error e, s')
  | goes {s s' r} : Turn E it s (.ok none, s') → Walk E it s' r → Walk E it s r
/-- `next(it)`, for each finite run -/
def NextLaw (f : IO ω → Obj → Nat → M ω (Option Obj)) : Prop := ∀ E it s r, Walk E it s r → Ends (fun n => f E it n s) r

theorem push_law : PushLaw (ω := ω) pushParent := by
  intro it p s
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [pushParent, Nat.not_le.2 h]
  · simp [pushParent, h, Nat.mul_comm]

/-- The outcome of a turn as `turn` gives it -/
def up (r : Except Exc (Option Obj) × S ω) : Except Exc (Option (Option Obj)) × S ω := (r.1.map (·.map some), r.2)
theorem says_run {E : IO ω} {t : Obj} {s : S ω} {r} (h : Says E t s r) : giveText E t s = up r := by
  by_cases c : t = E.none
  · rw [h.1 c]; simp [giveText, c, up, Except.map]
  · have := h.2 c; revert this
    simp only [giveText, c, if_false, bind_run, ite_run, Then]
    rcases E.truth t s with ⟨_ | b, s'⟩
    · intro h; rw [h]; rfl
    · cases b <;> intro h <;> simp at h <;> rw [h] <;> rfl
theorem look_run {E : IO ω} {it e : Obj} {s : S ω} {j r} (hs : pushParent it e s = (.ok (), s.putIter it j)) (h : Look E j e (s.putIter it j) r) : visit E it e s = up r := by
  simp only [visit, bind_run, hs, now_run, iter_put, ite_run]
  cases g : j.gettext with
  | false =>
    have h := h.1 g
    by_cases c : j.sought = E.none
    · rw [h.1 c]; simp [c, up, Except.map]
    · have := h.2 c; revert this
      simp only [Bool.false_eq_true, if_false, c, bind_run, ite_run, Then]
      rcases E.eq _ _ _ with ⟨_ | b, s'⟩
      · intro h; rw [h]; rfl
      · cases b <;> intro h <;> simp at h <;> rw [h] <;> rfl
  | true =>
    have h := h.2 g
    simp only [if_true]
    by_cases c : ((s.putIter it j).get e).tag ≠ E.none ∧ E.isStr ((s.putIter it j).get e).tag = false
    · rw [h.1 c, if_pos c]; simp [up, Except.map]
    · rw [if_neg c]
      have := h.2 (by by_cases d : ((s.putIter it j).get e).tag = E.none
                      · exact .inl d
                      · exact .inr (by cases q : E.isStr ((s.putIter it j).get e).tag with | true => rfl | false => exact absurd ⟨d, q⟩ c))
      revert this
      simp only [bind_run, Then]
      rcases getText E e _ with ⟨_ | t, s'⟩
      · intro h; rw [h]; rfl
      · exact says_run
theorem turn_run {E : IO ω} {it : Obj} {s : S ω} {r} (h : Turn E it s r) : turn E it s = up r := by
  rcases h with ⟨e, i', n, hc, h1, h2, h⟩ | ⟨e, k, rest, hs, hk, h1, h2⟩
  · have push : ∀ s' : S ω, s'.iter it = i' → i'.size = (s.iter it).size → pushParent it e s' = (.ok (), s'.putIter it { i' with stack := (e, 0) :: i'.stack, size := n }) := by
      intro s' a b
      by_cases c : i'.stack.length < (s.iter it).size
      · simp [pushParent, a, b, Nat.not_le.2 c, h1 c]
      · have c := Nat.not_lt.1 c; simp [pushParent, a, b, c, h2 c, Nat.mul_comm]
    rcases hc with ⟨a, b, rfl⟩ | ⟨p, k, rest, a, b, rfl⟩
    · have hv := look_run (s := s.putIter it { s.iter it with root := none }) (by rw [push _ (iter_put ..) rfl]) (by simpa using h)
      simp only [turn, bind_run, now_run, a, b, updIter_run]
      simp only [a] at hv
      exact hv
    · have hv := look_run (s := s.putIter it { s.iter it with stack := (p, k + 1) :: rest }) (by rw [push _ (iter_put ..) rfl]) (by simpa using h)
      simp only [turn, bind_run, now_run, a, childAt_eq, b, updIter_run]
      exact hv
  · simp only [turn, bind_run, now_run, hs, childAt_eq, hk, updIter_run, ite_run]
    by_cases c : (s.iter it).gettext = true ∧ rest ≠ []
    · have := h2 c.1 c.2; revert this
      simp only [if_pos c, bind_run, Then]
      rcases getTail E e _ with ⟨_ | t, s'⟩
      · intro h; rw [h]; rfl
      · exact says_run
    · rw [if_neg c, h1 (by cases g : (s.iter it).gettext <;> simp_all)]; rfl
theorem next_law : NextLaw (ω := ω) next := by
  intro E it s r h
  induction h with
  | over a b =>
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp [next, turn, a, b]
  | gives h | raises h =>
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp [next, turn_run h, up, Except.map]
  | goes h _ ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simpa [next, turn_run h, up, Except.map] using hm n (by omega)

theorem says_total (E : IO ω) (t : Obj) (s : S ω) : ∃ r, Says E t s r := by
  by_cases c : t = E.none
  · exact ⟨_, fun _ => rfl, fun h => absurd c h⟩
  · simp only [Says, Then]
    rcases E.truth t s with ⟨e | b, s'⟩
    · exact ⟨_, fun h => absurd h c, fun _ => rfl⟩
    · cases b
      · exact ⟨_, fun h => absurd h c, fun _ => ⟨nofun, fun _ => rfl⟩⟩
      · exact ⟨_, fun h => absurd h c, fun _ => ⟨fun _ => rfl, nofun⟩⟩
theorem then_total {m : M ω α} {s : S ω} {k : α → S ω → Except Exc β × S ω → Prop} (h : ∀ a s, ∃ r, k a s r) : ∃ r, Then m s r fun a s => k a s r := by
  simp only [Then]
  rcases m s with ⟨e | a, s'⟩
  · exact ⟨_, rfl⟩
  · exact h a s'
theorem look_total (E : IO ω) (i : Iter) (e : Obj) (s : S ω) : ∃ r, Look E i e s r := by
  cases g : i.gettext with
  | false =>
    by_cases c : i.sought = E.none
    · exact ⟨_, fun _ => ⟨fun _ => rfl, fun h => absurd c h⟩, fun h => by simp [g] at h⟩
    · obtain ⟨r, hr⟩ := then_total (m := E.eq (s.get e).tag i.sought) (s := s) (k := fun b s' r => (b = true → r = (.ok (some e), s')) ∧ (b = false → r = (.ok none, s')))
        (fun b s' => match b with | false => ⟨(.ok none, s'), nofun, fun _ => rfl⟩ | true => ⟨(.ok (some e), s'), fun _ => rfl, nofun⟩)
      exact ⟨r, fun _ => ⟨fun h => absurd h c, fun _ => hr⟩, fun h => by simp [g] at h⟩
  | true =>
    by_cases c : (s.get e).tag ≠ E.none ∧ E.isStr (s.get e).tag = false
    · exact ⟨_, fun h => by simp [g] at h, fun _ => ⟨fun _ => rfl, fun h => h.elim (absurd · c.1) fun h => by simp [c.2] at h⟩⟩
    · obtain ⟨r, hr⟩ := then_total (m := getText E e) (s := s) (says_total E)
      exact ⟨r, fun h => by simp [g] at h, fun _ => ⟨fun h => absurd h c, fun _ => hr⟩⟩
theorem turn_total (E : IO ω) (it : Obj) (s : S ω) (h : ¬((s.iter it).stack = [] ∧ (s.iter it).root = none)) : ∃ r, Turn E it s r := by
  have size : ∀ i' : Iter, ∃ n, (i'.stack.length < (s.iter it).size → n = (s.iter it).size) ∧ ((s.iter it).size ≤ i'.stack.length → n = 2 * (s.iter it).size) := fun i' => by
    by_cases c : i'.stack.length < (s.iter it).size
    · exact ⟨_, fun _ => rfl, fun h => absurd c (Nat.not_lt.2 h)⟩
    · exact ⟨_, fun h => absurd h c, fun _ => rfl⟩
  have come : ∀ e i', Comes (s.iter it) s e i' → ∃ r, Turn E it s r := fun e i' c => by
    obtain ⟨n, h1, h2⟩ := size i'
    obtain ⟨r, hr⟩ := look_total E { i' with stack := (e, 0) :: i'.stack, size := n } e (s.putIter it { i' with stack := (e, 0) :: i'.stack, size := n })
    exact ⟨r, .inl ⟨e, i', n, c, h1, h2, hr⟩⟩
  rcases hs : (s.iter it).stack with _ | ⟨⟨p, k⟩, rest⟩
  · rcases hr : (s.iter it).root with _ | e
    · exact absurd ⟨hs, hr⟩ h
    · exact come e _ (.inl ⟨hs, hr, rfl⟩)
  · rcases hk : (kids s p)[k]? with _ | e
    · by_cases c : (s.iter it).gettext = true ∧ rest ≠ []
      · obtain ⟨r, hr⟩ := then_total (m := getTail E p) (s := s.putIter it { s.iter it with stack := rest }) (says_total E)
        exact ⟨r, .inr ⟨p, k, rest, hs, hk, fun h => h.elim (fun h => by simp [c.1] at h) (absurd · c.2), fun _ _ => hr⟩⟩
      · exact ⟨_, .inr ⟨p, k, rest, hs, hk, fun _ => rfl, fun a b => absurd ⟨a, b⟩ c⟩⟩
    · exact come e _ (.inr ⟨p, k, rest, hs, hk, rfl⟩)
/-- Each run of the mirror that ends is a `Walk`: the law leaves out no finite run. -/
theorem walk_next (E : IO ω) (it : Obj) : ∀ n s, (next E it n s).1 ≠ .error fuelOut → Walk E it s (next E it n s)
  | 0, _, h => absurd rfl h
  | n + 1, s, h => by
    by_cases c : (s.iter it).stack = [] ∧ (s.iter it).root = none
    · have : next E it (n + 1) s = (.ok none, s) := by simp [next, turn, c.1, c.2]
      rw [this]; exact .over c.1 c.2
    · obtain ⟨⟨r, s'⟩, hr⟩ := turn_total E it s c
      have e := turn_run hr
      revert h
      rcases r with x | _ | x <;> simp only [next, bind_run, e, up, Except.map, Option.map]
      · exact fun _ => .raises hr
      · exact fun h => .goes hr (walk_next E it n s' h)
      · exact fun _ => .gives hr

/-! Wrong functions -/
def wPu1 : Obj → Obj → M W Unit := fun it p => updIter it fun i => { i with stack := (p, 0) :: i.stack }
def wPu2 : Obj → Obj → M W Unit := fun it p => updIter it fun i => { i with stack := (p, 1) :: i.stack, size := if i.stack.length ≥ i.size then i.size * 2 else i.size }
def wPu3 : Obj → Obj → M W Unit := fun it p => updIter it fun i => { i with stack := i.stack ++ [(p, 0)], size := if i.stack.length ≥ i.size then i.size * 2 else i.size }
def wPu4 : Obj → Obj → M W Unit := fun it p => updIter it fun i => { i with stack := (p, 0) :: i.stack, size := if i.stack.length > i.size then i.size * 2 else i.size }
/-- `s0` with the iterator 90, and with the elements 14 (the text is '') and 15 (the tag is no str) -/
def sI (i : Iter) : S W := { s0 with
  it := fun x => if x = 90 then some i else none
  el := fun x => if x = 14 then some ⟨2, 40, ⟨1, false⟩, t0, none⟩ else if x = 15 then some ⟨2, 60, ⟨41, false⟩, t0, none⟩ else s0.el x }
def fullI : Iter := ⟨[(10, 0), (11, 1)], 2, none, 0, false⟩
def roomI : Iter := ⟨[(11, 1)], 2, none, 0, false⟩
theorem ne_iter {α : Type} {a b : Except Exc α × S W} (h : a = b) : (a.2.iter 90) = b.2.iter 90 := congrArg (fun z => z.2.iter 90) h
theorem wPu1_no : ¬PushLaw wPu1 := fun h => absurd (ne_iter ((h 90 12 (sI fullI)).2 (by decide))) (by decide)
theorem wPu2_no : ¬PushLaw wPu2 := fun h => absurd (ne_iter ((h 90 12 (sI roomI)).1 (by decide))) (by decide)
theorem wPu3_no : ¬PushLaw wPu3 := fun h => absurd (ne_iter ((h 90 12 (sI roomI)).1 (by decide))) (by decide)
theorem wPu4_no : ¬PushLaw wPu4 := fun h => absurd (ne_iter ((h 90 12 (sI fullI)).2 (by decide))) (by decide)

/-- What a person could write in place of `turn`: one mistake for each flag -/
structure Slip where
  rootTail : Bool := false
  noTail : Bool := false
  skipRoot : Bool := false
  swallow : Bool := false
  noTruth : Bool := false
  anyTag : Bool := false
  noSought : Bool := false
def slipText (w : Slip) (t : Obj) : M W (Option (Option Obj)) := if t = 0 then return none else if w.noTruth = true then return some (some t) else giveText EW t
def slipVisit (w : Slip) (it e : Obj) (root : Bool) : M W (Option (Option Obj)) := do
  pushParent it e
  let i ← now fun s => s.iter it
  let tag ← now fun s => (s.get e).tag
  if root = true ∧ w.skipRoot = true then return none
  else if i.gettext = true then
    if tag ≠ 0 ∧ EW.isStr tag = false ∧ w.anyTag = false then return none else slipText w (← getText EW e)
  else if i.sought = 0 ∨ w.noSought = true then return some (some e)
  else fun s => match EW.eq tag i.sought s with
    | (.ok b, s) => (.ok (if b = true then some (some e) else none), s)
    | (.error x, s) => if w.swallow = true then (.ok none, s) else (.error x, s)
def slipTurn (w : Slip) (it : Obj) : M W (Option (Option Obj)) := do
  let i ← now fun s => s.iter it
  match i.stack with
  | [] => match i.root with
    | none => return some none
    | some r => do updIter it fun i => { i with root := none }; slipVisit w it r true
  | (e, k) :: rest => do
    match ← now (childAt e k) with
    | none => do
      updIter it fun i => { i with stack := rest }
      if i.gettext = true ∧ (rest ≠ [] ∨ w.rootTail = true) ∧ w.noTail = false then slipText w (← getTail EW e) else return none
    | some c => do updIter it fun i => { i with stack := (e, k + 1) :: rest }; slipVisit w it c false
def slipNext (w : Slip) (it : Obj) : Nat → M W (Option Obj)
  | 0 => err fuelOut
  | n + 1 => do match ← slipTurn w it with | none => slipNext w it n | some r => return r
def wNx (w : Slip) : IO W → Obj → Nat → M W (Option Obj) := fun _ it _ => slipNext w it 12
theorem next_must {w : Slip} (h : NextLaw (wNx w)) (i : Iter) (c : (next EW 90 12 (sI i)).1 ≠ .error fuelOut) : (slipNext w 90 12 (sI i)).1 = (next EW 90 12 (sI i)).1 :=
  congrArg Prod.fst (ends_const (f := fun n => wNx w EW 90 n (sI i)) (fun _ => rfl) (h EW 90 (sI i) _ (walk_next EW 90 12 (sI i) c)))
macro "nx " h:term " at " i:term : term => `(absurd (next_must $h $i (by decide +kernel)) (by decide +kernel))
/-- Without a mistake it is `next`, in these places. -/
theorem slip_ok : ∀ i ∈ [(⟨[], 8, some 11, 40, false⟩ : Iter), ⟨[], 8, some 13, 40, false⟩, ⟨[], 8, some 11, 0, true⟩, ⟨[(12, 0)], 8, none, 0, true⟩, ⟨[(12, 0), (11, 2)], 8, none, 0, true⟩, ⟨[], 8, some 14, 0, true⟩, ⟨[], 8, some 15, 0, true⟩],
    (slipNext {} 90 12 (sI i)).1 = (next EW 90 12 (sI i)).1 := by decide +kernel
/-- The tail of the root is given too. -/
theorem wNx1_no : ¬NextLaw (wNx { rootTail := true }) := fun h => nx h at ⟨[(12, 0)], 8, none, 0, true⟩
/-- No tails -/
theorem wNx2_no : ¬NextLaw (wNx { noTail := true }) := fun h => nx h at ⟨[(12, 0), (11, 2)], 8, none, 0, true⟩
/-- `iter()` begins with the first child. -/
theorem wNx3_no : ¬NextLaw (wNx { skipRoot := true }) := fun h => nx h at ⟨[], 8, some 11, 0, false⟩
/-- An exception of `==` means not equal. -/
theorem wNx4_no : ¬NextLaw (wNx { swallow := true }) := fun h => nx h at ⟨[], 8, some 13, 40, false⟩
/-- An empty text is given too. -/
theorem wNx5_no : ¬NextLaw (wNx { noTruth := true }) := fun h => nx h at ⟨[], 8, some 14, 0, true⟩
/-- The text of an element whose tag is no str is given too. -/
theorem wNx6_no : ¬NextLaw (wNx { anyTag := true }) := fun h => nx h at ⟨[], 8, some 15, 0, true⟩
/-- The tag that is looked for is dropped. -/
theorem wNx7_no : ¬NextLaw (wNx { noSought := true }) := fun h => nx h at ⟨[], 8, some 11, 40, false⟩
end PyLean.TextLibs.EtC
