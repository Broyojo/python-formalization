import PyLean.TextLibs.Ws.Body
import PyLean.CoreLibs.Misc.Graphlib.Order

/-!
A world of actual values for the operators of `WeakSet`, Lib/_weakrefset.py. An item is a number: two items that are equal are the same number, as a set sees them; `weak i` says whether a weak reference to `i` can be made (`ref(5)` is a TypeError). No item dies during a call, and hash and `==` of the items raise nothing. A reference is `ref i`, and references are equal when their items are.

The state has the builtin sets (`sets k`: the items that the set refers to, each once; their order is of no meaning, and no statement speaks of it), `dat k`, the set that is `data` of the WeakSet `ws k`, and the iterators. The other operand is a WeakSet or the list of what an iterable gives.

`w1` has the steps that run no code of the file. In `w2` the methods of a builtin set take the items from a generator expression by running its mirrored body, one item after the other; `i in self` is the mirrored `__contains__`, and `WeakSet(items)` is a new set to which the mirrored `add` adds each item. In `w3` `self.intersection(other)` is the mirrored one.
-/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Rt.Wk

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Ws

inductive O where
  | none | notImplemented | fn (k : Nat)
  | bool (b : Bool)
  | item (i : Nat)
  | ref (i : Nat)
  | ws (k : Nat)
  | set (k : Nat)
  | lst (l : List Nat)
  | it (k : Nat)
  | gen (s : String) (a : List O)
  | other
  deriving Inhabited

mutual
def same : O → O → Bool
  | .none, .none => true | .notImplemented, .notImplemented => true | .other, .other => true
  | .fn a, .fn b => a == b | .bool a, .bool b => a == b | .item a, .item b => a == b | .ref a, .ref b => a == b
  | .ws a, .ws b => a == b | .set a, .set b => a == b | .lst a, .lst b => a == b | .it a, .it b => a == b
  | .gen a l, .gen b m => a == b && sames l m
  | _, _ => false
def sames : List O → List O → Bool
  | [], [] => true
  | a :: l, b :: m => same a b && sames l m
  | _, _ => false
end
mutual
theorem same_iff : ∀ a b, same a b = true ↔ a = b
  | .gen a l, b => by cases b <;> simp [same, sames_iff l]
  | .none, b | .notImplemented, b | .other, b | .fn _, b | .bool _, b | .item _, b | .ref _, b | .ws _, b | .set _, b | .lst _, b | .it _, b => by cases b <;> simp [same]
theorem sames_iff : ∀ l m, sames l m = true ↔ l = m
  | [], m => by cases m <;> simp [sames]
  | a :: l, m => by cases m <;> simp [sames, same_iff a, sames_iff l]
end

structure St where
  sets : Nat → List Nat
  dat : Nat → Nat
  its : Nat → List Nat := fun _ => []
  top : Nat
abbrev Mk (α : Type) := M St α
def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α := fun m => if m = k then v else f m
def unmodelled {α : Type} : Mk α := raise (.named "unmodelled" "")
def noRef : PyExc := .typeError "~cannot create weak reference"
/-- One item more, one less, or the other way round -/
def insert (i : Nat) (l : List Nat) : List Nat := if i ∈ l then l else l ++ [i]
def discard (i : Nat) (l : List Nat) : List Nat := l.filter (· ≠ i)
def toggle (i : Nat) (l : List Nat) : List Nat := if i ∈ l then discard i l else l ++ [i]
def change (k : Nat) (f : List Nat → List Nat) : Mk Unit := fun s => (.ok (), { s with sets := upd s.sets k (f (s.sets k)) })
def setOf (k : Nat) : Mk (List Nat) := fun s => (.ok (s.sets k), s)
def newSet : Mk Nat := fun s => (.ok s.top, { s with sets := upd s.sets s.top [], top := s.top + 1 })
def openIt (l : List Nat) : Mk O := fun s => (.ok (.it s.top), { s with its := upd s.its s.top l, top := s.top + 1 })
def iterO : O → Mk O
  | .ws j => fun s => openIt (s.sets (s.dat j)) s
  | .lst l => openIt l
  | _ => unmodelled
def nextO : O → Mk (Option O)
  | .it k => fun s => match s.its k with | [] => (.ok Option.none, s) | i :: r => (.ok (some (.item i)), { s with its := upd s.its k r })
  | _ => unmodelled
/-- `a <= b`, `a < b`, `a == b` of builtin sets, as set_richcompare does: the sizes first -/
def sub (a b : List Nat) : Bool := a.all (· ∈ b)
def cmp (op : String) (a b : List Nat) : Option Bool := match op with
  | "_ < _" => some (decide (a.length < b.length) && sub a b)
  | "_ > _" => some (decide (b.length < a.length) && sub b a)
  | "_ == _" => some (decide (a.length = b.length) && sub a b)
  | _ => Option.none
section
variable (weak : Nat → Bool)
def refO (i : Nat) : Mk O := if weak i = true then pure (.ref i) else raise noRef
def call1 (n : String) (a : List O) : Mk O := match n, a with
  | "ref(_)", [.item i] => refO weak i
  | "ref(_, _)", [.item i, .fn _] => refO weak i
  | "iter(_)", [o] => iterO o
  | "_.clear()", [.set k] => do change k fun _ => []; return .none
  | "_.add(_)", [.set k, .ref i] => do change k (insert i); return .none
  | "(ref(item) for item in _)", a => pure (.gen n a)
  | "(ref(item, self._remove) for item in _), self", a => pure (.gen n a)
  | "(item for item in _ if item in self), self", a => pure (.gen n a)
  | "(e for s in (self, other) for e in s), self, other", a => pure (.gen n a)
  | "map(ref, _)", [o] => do return .gen n [← iterO o]
  | n, [.set a, .set b] => do match cmp n (← setOf a) (← setOf b) with | some b => return .bool b | Option.none => unmodelled
  | _, _ => unmodelled
def test1 (n : String) (a : List O) : Mk Bool := match n, a with
  | "_ in _", [.ref i, .set k] => do return decide (i ∈ (← setOf k))
  | "isinstance(_, _.__class__)", [o, .ws _] => pure (match o with | .ws _ => true | _ => false)
  | _, _ => unmodelled
def world (call : String → List O → Mk O) (num : String → List O → Mk Int) (test : String → List O → Mk Bool) : World St O where
  none := .none
  bool := .bool
  int _ := .other
  str _ := .other
  tup _ := .other
  lst _ := .other
  typ _ := .other
  sentinel := .other
  builtinLimit := .other
  notImplemented := .notImplemented
  isNone o := match o with | .none => true | _ => false
  same := same
  same_eq := same_iff
  attr n o := match n, o with | "data", .ws k => fun s => (.ok (.set (s.dat k)), s) | "_remove", .ws k => pure (.fn k) | _, _ => unmodelled
  setattr _ _ _ := unmodelled
  call := call
  num := num
  test := test
  truth _ := unmodelled
  text _ := unmodelled
  next := nextO
  pair _ := unmodelled
  triple _ := unmodelled
  quad _ := unmodelled
  isExc c e := c == e.className
def w1 : World St O := world (call1 weak) (fun _ _ => unmodelled) test1
/-- `i in self` is the mirrored `__contains__`. -/
def wIn : World St O := world (call1 weak) (fun _ _ => unmodelled) fun n a => match n, a with
  | "_ in _", [.item i, .ws k] => contains (w1 weak) (.ws k) (.item i)
  | n, a => test1 n a
/-- A generator expression, whose items `yld` takes: its mirrored body -/
def drain (n : Nat) (yld : O → Mk Unit) : O → Mk Unit
  | .gen "(ref(item) for item in _)" [i] => refsGen (w1 weak) n yld i
  | .gen "(ref(item, self._remove) for item in _), self" [i, x] => refsRemGen (w1 weak) n yld x i
  | .gen "(item for item in _ if item in self), self" [i, x] => inGen (wIn weak) n yld x i
  | .gen "(e for s in (self, other) for e in s), self, other" [x, o] => unionGen (w1 weak) n yld x o
  | .gen "map(ref, _)" [i] => refsGen (w1 weak) n yld i
  | _ => unmodelled
/-- A new builtin set of what the generator gives -/
def collect (n : Nat) (g : O) : Mk Nat := do
  let t ← newSet
  drain weak n (fun r => match r with | .ref i => change t (insert i) | _ => unmodelled) g
  return t
def stop : PyExc := .named "the loop ends" ""
/-- What set_intersection (Objects/setobject.c:1756-1785) makes of the set `k` and a generator: a new set of the items that are in both. It ends the loop when it has as many as `k`, so what comes after is not asked for; that is only looked at when one is added. -/
def meet (n k : Nat) (g : O) : Mk Nat := do
  let t ← newSet
  tryX (drain weak n (fun r => match r with
    | .ref i => do if i ∈ (← setOf k) then (do change t (insert i); if (← setOf t).length ≥ (← setOf k).length then raise stop else pure ()) else pure ()
    | _ => unmodelled) g) fun e => if e = stop then some (pure ()) else Option.none
  return t
def call2 (n : Nat) (m : String) (a : List O) : Mk O := match m, a with
  | "_.difference_update(_)", [.set k, g] => do drain weak n (fun r => match r with | .ref i => change k (discard i) | _ => unmodelled) g; return .none
  | "_.intersection_update(_)", [.set k, g] => do let t ← meet weak n k g; let l ← setOf t; change k fun _ => l; return .none
  | "_.symmetric_difference_update(_)", [.set k, g] => do let t ← collect weak n g; let l ← setOf t; change k (l.foldl fun a i => toggle i a); return .none
  | "_.issubset(_)", [.set k, g] => do let t ← meet weak n k g; return .bool (decide ((← setOf t).length = (← setOf k).length))
  | "_.issuperset(_)", [.set k, g] => tryX (do
      drain weak n (fun r => match r with | .ref i => (do if i ∈ (← setOf k) then pure () else raise stop) | _ => unmodelled) g
      return .bool true) fun e => if e = stop then some (pure (.bool false)) else Option.none
  | "set(_)", [g] => do return .set (← collect weak n g)
  | "_.__class__(_)", [.ws _, g] => fun s =>
      let x := s.top
      (do drain weak n (fun i => Ws.add (w1 weak) (.ws x) i) g; return O.ws x : Mk O) { s with sets := upd s.sets (x + 1) [], dat := upd s.dat x (x + 1), top := s.top + 2 }
  | m, a => call1 weak m a
def w2 (n : Nat) : World St O := world (call2 weak n) (fun _ _ => unmodelled) test1
def w3 (n : Nat) : World St O := world (fun m a => match m, a with | "_.intersection(_)", [x, o] => inter (w2 weak n) x o | m, a => call2 weak n m a)
  (fun m a => match m, a with | "len(_)", [.ws k] => do return ((← setOf (← fun s => (.ok (s.dat k), s))).length : Int) | _, _ => unmodelled) test1

/-! ### The statements -/

/-- What the other operand gives, one after the other -/
def gives (s : St) : O → List Nat
  | .ws j => s.sets (s.dat j)
  | .lst l => l
  | _ => []
def Operand (s : St) (n : Nat) (o : O) : Prop := (∃ j, o = .ws j ∧ j < s.top) ∨ ∃ l, o = .lst l ∧ l.length < n
/-- A state as it can be: each WeakSet has its own set, whose items can all be referred to and stand there once. `n` is the bound of the model for the length of a loop. -/
structure Ok (s : St) (n : Nat) : Prop where
  below : ∀ j, j < s.top → s.dat j < s.top
  own : ∀ i j, i < s.top → j < s.top → s.dat i = s.dat j → i = j
  once : ∀ j, j < s.top → (s.sets (s.dat j)).Nodup
  weak : ∀ j, j < s.top → ∀ i ∈ s.sets (s.dat j), weak i = true
  small : ∀ j, j < s.top → (s.sets (s.dat j)).length < n
/-- Nothing that was there has changed, but for the sets in `but`. -/
def Kept (s s' : St) (but : List Nat) : Prop := (∀ j, j < s.top → s'.dat j = s.dat j) ∧ ∀ k, k < s.top → k ∉ but → s'.sets k = s.sets k
def members (s : St) (x : Nat) : List Nat := s.sets (s.dat x)
abbrev FO := Nat → O → O → Mk O
/-- `op=`: gives `self`, whose items are then the `P` ones; TypeError if the other operand has an item to which there is no weak reference, and `Q` says what the items are then. Nothing else changes. -/
def InPlace (P : List Nat → List Nat → Nat → Prop) (Q : List Nat → List Nat → Nat → Prop) (f : FO) : Prop := ∀ (s : St) (n x : Nat) (o : O), Ok weak s n → x < s.top → Operand s n o →
  let r := f n (.ws x) o s
  let l := gives s o
  r.1 = (if l.all weak = true then .ok (.ws x) else .error noRef) ∧ (∀ i, i ∈ members r.2 x ↔ if l.all weak = true then P (members s x) l i else Q (members s x) l i) ∧ (members r.2 x).Nodup ∧ Kept s r.2 [s.dat x]
/-- A comparison gives `P` of the two operands and changes nothing. -/
def Compare (P : List Nat → List Nat → Prop) (f : FO) : Prop := ∀ (s : St) (n x : Nat) (o : O), Ok weak s n → x < s.top → Operand s n o →
  let r := f n (.ws x) o s
  (if (gives s o).all weak = true then ∃ b, r.1 = .ok (.bool b) ∧ (b = true ↔ P (members s x) (gives s o)) else r.1 = .error noRef) ∧ Kept s r.2 []
/-- A new WeakSet, that is not one of those there were, with the `P` items; nothing else changes. -/
def Fresh (E : List Nat → Bool) (P : List Nat → List Nat → Nat → Prop) (f : FO) : Prop := ∀ (s : St) (n x : Nat) (o : O), Ok weak s n → x < s.top → Operand s n o →
  let r := f n (.ws x) o s
  (if E (gives s o) = true then ∃ y, r.1 = .ok (.ws y) ∧ s.top ≤ y ∧ (∀ i, i ∈ members r.2 y ↔ P (members s x) (gives s o) i) ∧ (members r.2 y).Nodup else r.1 = .error noRef) ∧ Kept s r.2 []
end

def isub (weak : Nat → Bool) : FO := fun n => orClear (w2 weak n) "_.difference_update(_)" genRefs false
def ixor (weak : Nat → Bool) : FO := fun n => orClear (w2 weak n) "_.symmetric_difference_update(_)" genRem true
def iandV (weak : Nat → Bool) : FO := fun n => iand (w2 weak n)
def le (weak : Nat → Bool) : FO := fun n => withRefs (w2 weak n) "_.issubset(_)" genRefs []
def ge (weak : Nat → Bool) : FO := fun n => withRefs (w2 weak n) "_.issuperset(_)" genRefs []
def lt (weak : Nat → Bool) : FO := fun n => order (w2 weak n) "_ < _"
def gt (weak : Nat → Bool) : FO := fun n => order (w2 weak n) "_ > _"
def eqV (weak : Nat → Bool) : FO := fun n => eq (w2 weak n)
def interV (weak : Nat → Bool) : FO := fun n => inter (w2 weak n)
def unionV (weak : Nat → Bool) : FO := fun n => union (w2 weak n)
def disjointV (weak : Nat → Bool) (n : Nat) (x o : O) : Mk Bool := isdisjoint (w3 weak n) x o

/-! ### Loops -/

/-- `u` for each item in turn, up to the first that raises -/
def fold (G : Nat → List Nat → Except PyExc Unit × List Nat) : List Nat → List Nat → Except PyExc Unit × List Nat
  | [], a => (.ok (), a)
  | i :: l, a => match G i a with | (.ok _, a) => fold G l a | (.error e, a) => (.error e, a)
/-- A loop whose passes change only the set `k`, while the other sets are `S` and the WeakSets `D` -/
theorem loop {W : World St O} (hW : W.next = nextO) {body : Unit → O → Mk Unit} {G : Nat → List Nat → Except PyExc Unit × List Nat} (k j : Nat) (S D : Nat → _) (N : Nat)
    (hb : ∀ i s, s.dat = D → (∀ m, m ≠ k → m < N → s.sets m = S m) → N ≤ s.top → body () (.item i) s = ((G i (s.sets k)).1, { s with sets := upd s.sets k (G i (s.sets k)).2 })) :
    ∀ (l : List Nat) (n : Nat) (s : St), l.length < n → s.its j = l → s.dat = D → (∀ m, m ≠ k → m < N → s.sets m = S m) → N ≤ s.top →
    ∃ s', forX W body (.it j) n () s = ((fold G l (s.sets k)).1, s') ∧ s'.sets = upd s.sets k (fold G l (s.sets k)).2 ∧ s'.dat = D ∧ s'.top = s.top := by
  intro l; induction l with
  | nil =>
    intro n s hn h hD hS hN; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have e1 : W.next (.it j) s = (.ok none, s) := by rw [hW]; show (match s.its j with | [] => _ | v :: r => _ : Except PyExc (Option O) × St) = _; rw [h]
    refine ⟨s, by rw [forX, bind_run, e1]; rfl, ?_, hD, rfl⟩
    funext m; unfold upd fold; split <;> simp_all
  | cons i l ih =>
    intro n s hn h hD hS hN; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    let s1 : St := { s with its := upd s.its j l }
    have e1 : W.next (.it j) s = (.ok (some (.item i)), s1) := by rw [hW]; show (match s.its j with | [] => _ | v :: r => _ : Except PyExc (Option O) × St) = _; rw [h]
    have e2 := hb i s1 hD hS hN
    rw [forX, bind_run, e1]; dsimp only; rw [bind_run, e2]
    rw [fold]
    rcases hG : G i (s.sets k) with ⟨e | u, a⟩
    · refine ⟨_, rfl, ?_, hD, rfl⟩; rfl
    · dsimp only
      have hk : ({ s1 with sets := upd s1.sets k a } : St).sets k = a := by simp [upd]
      obtain ⟨s', e, h1, h2, h3⟩ := ih n { s1 with sets := upd s1.sets k a } (by simp at hn; omega) (by show upd s.its j l j = l; simp [upd]) hD (by intro m hm hm2; show upd s.sets k _ m = _; simp [upd, hm, hS m hm hm2]) hN
      rw [hk] at e h1
      refine ⟨s', e, ?_, h2, h3⟩
      rw [h1]; funext m; show upd (upd s.sets k _) k _ m = _; unfold upd; split <;> rfl

/-! ### What the loops do to a set -/

theorem mem_insert (i j : Nat) (a : List Nat) : j ∈ insert i a ↔ j ∈ a ∨ j = i := by
  unfold insert; split
  · next h => exact ⟨.inl, fun x => x.elim id fun e => e ▸ h⟩
  · simp
theorem insert_nodup {i : Nat} {a : List Nat} (h : a.Nodup) : (insert i a).Nodup := by
  unfold insert; split
  · exact h
  · next hi => rw [List.nodup_append]; exact ⟨h, by simp, fun x hx y hy => by simp at hy; rintro rfl; exact hi (hy ▸ hx)⟩
theorem inserts : ∀ (l a : List Nat), (∀ j, j ∈ l.foldl (fun a i => insert i a) a ↔ j ∈ a ∨ j ∈ l) ∧ (a.Nodup → (l.foldl (fun a i => insert i a) a).Nodup)
  | [], a => by simp
  | i :: l, a => by
    obtain ⟨h1, h2⟩ := inserts l (insert i a)
    exact ⟨fun j => by rw [List.foldl_cons, h1, mem_insert, List.mem_cons, or_assoc], fun h => h2 (insert_nodup h)⟩
theorem discards : ∀ (l a : List Nat), (∀ j, j ∈ l.foldl (fun a i => discard i a) a ↔ j ∈ a ∧ j ∉ l) ∧ (a.Nodup → (l.foldl (fun a i => discard i a) a).Nodup)
  | [], a => by simp
  | i :: l, a => by
    obtain ⟨h1, h2⟩ := discards l (discard i a)
    exact ⟨fun j => by rw [List.foldl_cons, h1]; simp [discard, and_assoc], fun h => h2 (h.sublist List.filter_sublist)⟩
theorem toggles : ∀ (l a : List Nat), l.Nodup → (∀ j, j ∈ l.foldl (fun a i => toggle i a) a ↔ ¬(j ∈ a ↔ j ∈ l)) ∧ (a.Nodup → (l.foldl (fun a i => toggle i a) a).Nodup)
  | [], a, _ => by simp
  | i :: l, a, hl => by
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨h1, h2⟩ := toggles l (toggle i a) hl
    have hm : ∀ j, j ∈ toggle i a ↔ if j = i then i ∉ a else j ∈ a := by
      intro j; unfold toggle discard; by_cases e : i ∈ a <;> by_cases e2 : j = i <;> simp [e, e2]
    refine ⟨fun j => ?_, fun h => h2 ?_⟩
    · rw [List.foldl_cons, h1, hm, List.mem_cons]; by_cases e : j = i
      · subst e; simp [hi]
      · simp [e]
    · unfold toggle; split
      · exact h.sublist List.filter_sublist
      · next hi => rw [List.nodup_append]; exact ⟨h, by simp, fun x hx y hy => by simp at hy; rintro rfl; exact hi (hy ▸ hx)⟩
/-- One item: its reference, and with it the change `u`; or the TypeError -/
def refG (weak : Nat → Bool) (u : Nat → List Nat → List Nat) (i : Nat) (a : List Nat) : Except PyExc Unit × List Nat := if weak i = true then (.ok (), u i a) else (.error noRef, a)
theorem fold_ref (weak : Nat → Bool) (u : Nat → List Nat → List Nat) : ∀ l a, fold (refG weak u) l a = if l.all weak = true then (.ok (), l.foldl (fun a i => u i a) a) else (.error noRef, (l.takeWhile weak).foldl (fun a i => u i a) a)
  | [], a => rfl
  | i :: l, a => by
    unfold fold refG; by_cases h : weak i = true
    · simp only [h, if_true, List.all_cons, Bool.true_and, List.takeWhile_cons, List.foldl_cons]; exact fold_ref weak u l (u i a)
    · simp [h]
section
variable (weak : Nat → Bool)
/-- The effect of a generator that is drained into the set `k` -/
def Does (m : Mk Unit) (s : St) (k : Nat) (r : Except PyExc Unit × List Nat) : Prop := ∃ s', m s = (r.1, s') ∧ s'.sets = upd s.sets k r.2 ∧ s'.dat = s.dat ∧ s'.top = s.top
def intoSet (k : Nat) (u : Nat → List Nat → List Nat) : O → Mk Unit := fun r => match r with | .ref i => change k (u i) | _ => unmodelled
theorem noChange (t : St) (k : Nat) : { t with sets := upd t.sets k (t.sets k) } = t := by
  have : upd t.sets k (t.sets k) = t.sets := by funext m; simp only [upd]; split <;> simp_all
  rw [this]
theorem ref_step (k i : Nat) (u : Nat → List Nat → List Nat) (t : St) : ((refO weak i >>= intoSet k u) : Mk Unit) t = ((refG weak u i (t.sets k)).1, { t with sets := upd t.sets k (refG weak u i (t.sets k)).2 }) := by
  unfold refO refG; by_cases h : weak i = true
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; dsimp only; rw [noChange]; rfl
theorem refs_does (k j n : Nat) (u : Nat → List Nat → List Nat) (s : St) (h : (s.its j).length < n) :
    Does (refsGen (w1 weak) n (intoSet k u) (.it j)) s k (fold (refG weak u) (s.its j) (s.sets k)) :=
  loop (W := w1 weak) rfl k j s.sets s.dat s.top (fun i t _ _ _ => ref_step weak k i u t) _ _ s h rfl rfl (fun _ _ _ => rfl) (Nat.le_refl _)
theorem refsRem_does (k j n x : Nat) (u : Nat → List Nat → List Nat) (s : St) (h : (s.its j).length < n) :
    Does (refsRemGen (w1 weak) n (intoSet k u) (.ws x) (.it j)) s k (fold (refG weak u) (s.its j) (s.sets k)) :=
  loop (W := w1 weak) rfl k j s.sets s.dat s.top (fun i t _ _ _ => ref_step weak k i u t) _ _ s h rfl rfl (fun _ _ _ => rfl) (Nat.le_refl _)
/-- A generator over the open iterator `j` that gives a reference to each item -/
def RefGen (g : O) (j : Nat) : Prop := g = .gen "(ref(item) for item in _)" [.it j] ∨ (∃ x, g = .gen "(ref(item, self._remove) for item in _), self" [.it j, .ws x]) ∨ g = .gen "map(ref, _)" [.it j]
theorem drain_does {g : O} {j : Nat} (hg : RefGen g j) (k n : Nat) (u : Nat → List Nat → List Nat) (s : St) (h : (s.its j).length < n) :
    Does (drain weak n (intoSet k u) g) s k (fold (refG weak u) (s.its j) (s.sets k)) := by
  rcases hg with rfl | ⟨x, rfl⟩ | rfl
  · exact refs_does weak k j n u s h
  · exact refsRem_does weak k j n x u s h
  · exact refs_does weak k j n u s h
theorem collect_run {g : O} {j : Nat} (hg : RefGen g j) (n : Nat) (s : St) (h : (s.its j).length < n) :
    ∃ s', collect weak n g s = ((match (fold (refG weak insert) (s.its j) []).1 with | .ok _ => .ok s.top | .error e => .error e), s') ∧ s'.sets = upd s.sets s.top (fold (refG weak insert) (s.its j) []).2 ∧ s'.dat = s.dat ∧ s'.top = s.top + 1 := by
  obtain ⟨s', e, h1, h2, h3⟩ := drain_does weak hg s.top n insert { s with sets := upd s.sets s.top [], top := s.top + 1 } h
  have hk : upd s.sets s.top [] s.top = [] := by simp [upd]
  dsimp only at e h1 h2 h3; rw [hk] at e h1
  refine ⟨s', ?_, ?_, h2, h3⟩
  · unfold collect; rw [bind_run]; show (match (drain weak n (intoSet s.top insert) g >>= fun _ => (pure s.top : Mk Nat)) { s with sets := upd s.sets s.top [], top := s.top + 1 } with | r => r) = _
    dsimp only; rw [bind_run, e]; cases (fold (refG weak insert) (s.its j) []).1 <;> rfl
  · rw [h1]; funext m; simp only [upd]; split <;> rfl
/-- `iter(o)`: what `o` gives now -/
theorem iter_gives {s : St} {n : Nat} {o : O} (ho : Operand s n o) : iterO o s = (.ok (.it s.top), { s with its := upd s.its s.top (gives s o), top := s.top + 1 }) := by
  rcases ho with ⟨j, rfl, _⟩ | ⟨l, rfl, _⟩ <;> rfl
theorem gives_len {s : St} {n : Nat} {o : O} (hs : Ok weak s n) (ho : Operand s n o) : (gives s o).length < n := by
  rcases ho with ⟨j, rfl, h⟩ | ⟨l, rfl, h⟩; exact hs.small j h; exact h
/-- The state after `iter(o)` -/
def begun (s : St) (o : O) : St := { s with its := upd s.its s.top (gives s o), top := s.top + 1 }
theorem begun_its (s : St) (o : O) : (begun s o).its s.top = gives s o := by simp [begun, upd]
theorem withRefs_run {s : St} {n : Nat} {o : O} (ho : Operand s n o) (x : Nat) (method : String) (f : Nat → List O) (gen : String) (more : List O) (hg : ∀ a, call2 weak n gen a = pure (.gen gen a)) :
    withRefs (w2 weak n) method gen more (.ws x) o s = call2 weak n method [.set (s.dat x), .gen gen (.it s.top :: more)] (begun s o) := by
  unfold withRefs; rw [bind_run]
  show (iterO o >>= fun it => (call2 weak n gen (it :: more) >>= fun g => call2 weak n method [.set (s.dat x), g]) : Mk O) s = _
  rw [bind_run, iter_gives ho]; dsimp only; rw [hg]; rfl
end
end PyLean.TextLibs.Rt.Wk
