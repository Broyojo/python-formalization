import PyLean.CoreLibs.Hamt.ObjProofs

/-! A world of hamt.c that can be run, the one of the difftest: the hypotheses Frozen, Good and Wf of the laws hold for it. -/

namespace PyLean.CoreLibs.Hamt.Real

open PyLean.CoreLibs.Blt

/-- k is a key of the case, h a hamt, it an iterator, p a tuple; the hamt 0 is the empty one.
For the world of context.c: v is a variable with its hash, c a context, t a token, s a string, f a function of the case, miss Token.MISSING. -/
inductive V | none | ni | b (v : Bool) | i (v : Int) | k (n : Nat) | h (n : Nat) | it (n : Nat) | p (n : Nat) | v (n : Nat) (h : Int) | c (n : Nat) | t (n : Nat) | s (t : String) | f (n : Nat) | miss
  deriving DecidableEq, Inhabited
/-- An exception: one of a class with a text, KeyError with an argument, the key itself, which is a KeyError, or one of another class with an argument -/
inductive X | py (cls msg : String) | key (v : V) | self (v : V) | arg (cls : String) (v : V)
structure St where
  trees : Array (Node V × Int) := #[]
  its : Array (ItObj V) := #[]
  tups : Array (V × V) := #[]
  /-- the number of calls of `__hash__` and `__eq__` up to now, and each call with its arguments -/
  calls : Nat := 0
  log : Array (String × V × V) := #[]
/-- The hash and the class of each key, and whether it is an instance of KeyError; the calls that raise; the hash of None -/
structure Case where
  keys : Array (Int × Int × Bool)
  bad : List Nat
  hNone : Int
  /-- the hashes of the strings -/
  strs : List (String × Int) := []
def Case.key (c : Case) (n : Nat) : Int × Int × Bool := c.keys.getD n (0, 0, false)

def call {α : Type} (c : Case) (f : String) (a b : V) (r : α) (s : St) : Except X α × St :=
  (if c.bad.contains (s.calls + 1) then .error (.py "Boom" s!"#{s.calls + 1}") else .ok r, { s with calls := s.calls + 1, log := s.log.push (f, a, b) })
def noIter : ItObj V := ⟨Option.none, iterInit_ emptyNode, .keys⟩
def world (c : Case) : World V X St where
  hash v := match v with
    | .k n => call c "hash" v .none (c.key n).1
    | .i n => fun s => (.ok (if n = -1 then -2 else n), s)
    | .none => fun s => (.ok c.hNone, s)
    | .v _ h => fun s => (.ok h, s)
    | .s t => fun s => (.ok ((c.strs.lookup t).getD 0), s)
    | _ => fun s => (.error (.py "TypeError" "?"), s)
  eq a b := match a, b with
    | .k m, .k n => call c "eq" a b ((c.key m).2.1 == (c.key n).2.1)
    | .k _, _ => call c "eq" a b false
    | _, .k _ => call c "eq" b a false
    | _, _ => fun s => (.ok (a = b), s)
  tree o s := match o with | .h (n + 1) => s.trees.getD n (emptyNode, 0) | _ => (emptyNode, 0)
  isHamt o s := match o with | .h 0 => true | .h (n + 1) => n < s.trees.size | _ => false
  newTree t c s := (.h (s.trees.size + 1), { s with trees := s.trees.push (t, c) })
  empty := .h 0
  iter o s := match o with | .it n => s.its.getD n noIter | _ => noIter
  isIter o s := match o with | .it n => n < s.its.size | _ => false
  putIter o x s := match o with | .it n => { s with its := s.its.setIfInBounds n x } | _ => s
  newIter x s := (.it s.its.size, { s with its := s.its.push x })
  pair a b s := (.p s.tups.size, { s with tups := s.tups.push (a, b) })
  tuple o s := match o with | .p n => s.tups[n]? | _ => Option.none
  none := .none
  notImpl := .ni
  ofBool := .b
  setObject cls o s := (if cls ≠ "KeyError" then .arg cls o else match o with
    | .none => .py cls ""
    | .k n => if (c.key n).2.2 = true then .self o else .key o
    | _ => .key o, s)
  weak _ _ := true
  clearWeak o s := { s with log := s.log.push ("callback", o, .none) }
  free o s := { s with log := s.log.push ("freed", o, .none) }

theorem getD_push {α : Type} {l : Array α} {n : Nat} {x d : α} (h : n < l.size) : (l.push x).getD n d = l.getD n d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt h]
theorem getD_last {α : Type} {l : Array α} {x d : α} : (l.push x).getD l.size d = x := by simp [Array.getD_eq_getD_getElem?]
variable {c : Case}
theorem same_fields {s s' : St} (a : s'.trees = s.trees) (b : s'.its = s.its) (d : s'.tups = s.tups) : Same (world c) s s' where
  hamt o h := by
    constructor
    · rw [← h]; show (match o with | .h 0 => true | .h (n + 1) => decide (n < s'.trees.size) | _ => false) = _; rw [a]; rfl
    · show (match o with | .h (n + 1) => s'.trees.getD n (emptyNode, 0) | _ => (emptyNode, 0)) = _; rw [a]; rfl
  iter o h := by
    constructor
    · rw [← h]; show (match o with | .it n => decide (n < s'.its.size) | _ => false) = _; rw [b]; rfl
    · show (match o with | .it n => s'.its.getD n noIter | _ => noIter) = _; rw [b]; rfl
  tuple o p h := by rw [← h]; show (match o with | .p n => s'.tups[n]? | _ => Option.none) = _; rw [d]; rfl
/-- The world of a case is Frozen. -/
theorem frozen : Frozen (world c) where
  hash k s := by cases k <;> exact same_fields rfl rfl rfl
  eq a b s := by cases a <;> cases b <;> exact same_fields rfl rfl rfl
  new t n s := by
    refine ⟨by show decide (s.trees.size < s.trees.size) = false; simp, by show decide (s.trees.size < (s.trees.push (t, n)).size) = true; simp, by show (s.trees.push (t, n)).getD s.trees.size _ = _; exact getD_last, ⟨fun o h => ?_, fun o h => ⟨h, rfl⟩, fun o p h => h⟩⟩
    match o, h with
    | .h 0, _ => exact ⟨rfl, rfl⟩
    | .h (m + 1), h =>
      have h : m < s.trees.size := of_decide_eq_true h
      exact ⟨by show decide (m < (s.trees.push (t, n)).size) = true; simp; omega, getD_push h⟩
  empty s := ⟨rfl, rfl⟩
  iter x s := by
    refine ⟨by show decide (s.its.size < s.its.size) = false; simp, by show decide (s.its.size < (s.its.push x).size) = true; simp, by show (s.its.push x).getD s.its.size _ = _; exact getD_last, ⟨fun o h => ⟨h, rfl⟩, fun o h => ?_, fun o p h => h⟩⟩
    match o, h with
    | .it m, h =>
      have h : m < s.its.size := of_decide_eq_true h
      exact ⟨by show decide (m < (s.its.push x).size) = true; simp; omega, getD_push h⟩
  putIter i x s h := by
    match i, h with
    | .it m, h =>
      have h : m < s.its.size := of_decide_eq_true h
      refine ⟨by show decide (m < (s.its.setIfInBounds m x).size) = true; simpa using h, by show (s.its.setIfInBounds m x).getD m noIter = _; simp [Array.getD_eq_getD_getElem?, h], fun o h => ⟨h, rfl⟩, fun j n k => ?_, fun _ _ h => h⟩
      match j, k with
      | .it l, k =>
        have k : l < s.its.size := of_decide_eq_true k
        have n : m ≠ l := fun e => n (by rw [e])
        exact ⟨by show decide (l < (s.its.setIfInBounds m x).size) = true; simpa using k, by show (s.its.setIfInBounds m x).getD l noIter = s.its.getD l noIter; simp [Array.getD_eq_getD_getElem?, n]⟩
  pair a b s := by
    refine ⟨by show s.tups[s.tups.size]? = _; simp, by show (s.tups.push (a, b))[s.tups.size]? = _; simp, ⟨fun o h => ⟨h, rfl⟩, fun o h => ⟨h, rfl⟩, fun o p h => ?_⟩⟩
    match o, h with
    | .p m, h =>
      have h : s.tups[m]? = some p := h
      show (s.tups.push (a, b))[m]? = some p
      have l : m < s.tups.size := (Array.getElem?_eq_some_iff.1 h).1
      rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt l)]; exact h
def isKey : V → Prop | .k _ => True | _ => False
def hashOf (c : Case) : V → H32 | .k n => fold32 (c.key n).1 | _ => 0#32
def eqOf (c : Case) : V → V → Bool | .k m, .k n => (c.key m).2.1 == (c.key n).2.1 | _, _ => false
theorem call_ok {α : Type} {f a b} {r x : α} {s s'} (h : call c f a b r s = (.ok x, s')) : x = r := by
  unfold call at h
  by_cases t : c.bad.contains (s.calls + 1) = true
  · rw [ite_eq_left t] at h; cases h
  · rw [ite_eq_right t] at h; cases h; rfl
/-- The keys of a case whose equal keys have equal hashes are Good, also when calls of them raise. -/
theorem good (h : ∀ m n, (c.key m).2.1 = (c.key n).2.1 → fold32 (c.key m).1 = fold32 (c.key n).1) : Good (world c) (hashOf c) (eqOf c) isKey where
  hash k s i s' hk e := by match k, hk with | .k n, _ => rw [call_ok e]; rfl
  eq a b s r s' ha hb e := by match a, ha, b, hb with | .k m, _, .k n, _ => exact call_ok e
  respects a b ha hb e := by match a, ha, b, hb with | .k m, _, .k n, _ => exact h m n (by simpa [eqOf] using e)
  symm a b ha hb := by match a, ha, b, hb with | .k m, _, .k n, _ => exact BEq.comm
  trans a b d ha hb hd e f := by
    match a, ha, b, hb, d, hd with
    | .k m, _, .k n, _, .k l, _ =>
      rcases e with e | e
      · rw [e]; exact f
      · rcases f with f | f
        · rw [← f]; exact .inr e
        · exact .inr (by have e : ((c.key m).2.1 == (c.key n).2.1) = true := e; have f : ((c.key n).2.1 == (c.key l).2.1) = true := f; show ((c.key m).2.1 == (c.key l).2.1) = true; rw [beq_iff_eq] at *; exact e.trans f)
/-- And a hamt is well-formed: the empty one, and by assocDeep and withoutDeep what is made of it. -/
theorem wf (s : St) : Wf (world c) (hashOf c) (eqOf c) isKey (.h 0) s := empty_wf frozen s
end PyLean.CoreLibs.Hamt.Real
