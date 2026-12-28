import PyLean.TextLibs.Rt.Attr
import PyLean.TextLibs.Sh.Base
import PyLean.TextLibs.Mb.Single
import PyLean.UnicodeObj

/-!
A world of actual values for the bodies over `Sh.World`: `V` is None, a bool, an int, a text (its code points), bytes, a tuple, a list, a dict in its order, an exception with its arguments, or an object `obj n`. The state has the attributes of the objects (`heap n name`; the contents of a dict or list that is changed in place are its attribute `[]`) and the iterators that are open.

A step such as `W.call "_.lower()" [x]` means here what Python computes for such values. What each step does stands in tables of `name ↦ function`; a step that is in no table, or gets values for which the table says nothing, raises `unmodelled`, which is no exception of Python, so that a law about results cannot hold through it.
-/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Rt

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

inductive V where
  | none
  | bool (b : Bool)
  | int (n : Int)
  | str (t : T)
  | byt (t : T)
  | tup (l : List V)
  | lst (l : List V)
  | dct (l : List (V × V))
  | obj (n : Nat)
  | exc (c : String) (l : List V)
  | name (s : String)
  | clo (s : String) (l : List V)
  | it (n : Nat)
  deriving Inhabited

abbrev Heap := Nat → String → Option V
structure St where
  heap : Heap
  its : Nat → List V := fun _ => []
  top : Nat := 0
def Heap.set (h : Heap) (n : Nat) (a : String) (v : V) : Heap := fun m b => if m = n ∧ b = a then some v else h m b
abbrev Mv (α : Type) := M St V α
abbrev Rv (α : Type) := Res St V α
/-- The outcome with what is left of the objects; the iterators are not looked at. -/
def see {α : Type} (r : Rv α) : Except V α × Heap := (r.1, r.2.heap)

def unmodelled {α : Type} : Mv α := raise (.exc "unmodelled" [])
def bad (c : String) (t : T) : V := .exc c [.str t]

/-! ### Texts -/

def lower (t : T) : T := match UnicodeObj.unicodeLower t with | .ok r => r | .error _ => t
def upper (t : T) : T := match UnicodeObj.unicodeUpper t with | .ok r => r | .error _ => t
/-- Python's decimal digits of an int -/
def dec (n : Int) : T := cs (toString n)
def spaces (n : Nat) : T := List.replicate n 32
/-- `str.replace(a, b)` for a text `a` of one character -/
def swap (a b : Nat) (t : T) : T := t.map fun c => if c = a then b else c
/-- `str(v)` and `repr(v)` for the values that the bodies show -/
def reprV : V → Option T
  | .none => some (cs "None")
  | .bool b => some (cs (if b then "True" else "False"))
  | .int n => some (dec n)
  | .str t => some (UnicodeObj.unicodeRepr t)
  | _ => none
def strV : V → Option T
  | .str t => some t
  | .exc _ [.str t] => some t
  | .exc _ [] => some []
  | v => reprV v
/-- `fmt % args` for the places %s, %r, %d, %%, %*s and %-*s; the last two take the width from the arguments, and a negative one puts the spaces behind. -/
def pct : T → List V → Option T
  | 37 :: 37 :: r, a => (pct r a).map (37 :: ·)
  | 37 :: 115 :: r, v :: a => match strV v, pct r a with | some t, some x => some (t ++ x) | _, _ => none
  | 37 :: 114 :: r, v :: a => match reprV v, pct r a with | some t, some x => some (t ++ x) | _, _ => none
  | 37 :: 100 :: r, .int n :: a => (pct r a).map (dec n ++ ·)
  | 37 :: 42 :: 115 :: r, .int w :: .str t :: a => (pct r a).map ((if 0 ≤ w then spaces (w.toNat - t.length) ++ t else t ++ spaces (w.natAbs - t.length)) ++ ·)
  | 37 :: 45 :: 42 :: 115 :: r, .int w :: .str t :: a => (pct r a).map (t ++ spaces (w.natAbs - t.length) ++ ·)
  | 37 :: _, _ => none
  | c :: r, a => (pct r a).map (c :: ·)
  | [], [] => some []
  | [], _ => none
def strs : List V → Option (List T)
  | [] => some []
  | .str t :: l => (strs l).map (t :: ·)
  | _ => none
theorem strs_map (l : List T) : strs (l.map .str) = some l := by induction l with | nil => rfl | cons t l ih => simp [strs, ih]

/-! ### The tables -/

abbrev Tbl := String → List V → Option (Mv V)
abbrev TTbl := String → List V → Option Bool
/-- The first table that knows the step says what it does. -/
def also (t t' : Tbl) : Tbl := fun n a => match t n a with | some m => some m | none => t' n a
def alsoT (t t' : TTbl) : TTbl := fun n a => match t n a with | some m => some m | none => t' n a
def look {α : Type} (n : String) : List (String × α) → Option α
  | [] => none
  | (m, x) :: r => if n = m then some x else look n r
def attrV (n : String) : V → Mv V
  | .obj k => fun s => match s.heap k n with | some v => (.ok v, s) | none => (.error (bad "AttributeError" (cs n)), s)
  | _ => unmodelled
def setV (n : String) : V → V → Mv Unit
  | .obj k, v => fun s => (.ok (), { s with heap := s.heap.set k n v })
  | .exc _ _, _ => if n = "__cause__" then pure () else unmodelled
  | _, _ => unmodelled
def truthV : V → Bool
  | .none => false
  | .bool b => b
  | .int n => n != 0
  | .str t => !t.isEmpty
  | .byt t => !t.isEmpty
  | .tup l => !l.isEmpty
  | .lst l => !l.isEmpty
  | .dct l => !l.isEmpty
  | _ => true
def isNoneV : V → Bool | .none => true | _ => false
/-- `a is b` for a constant of a module, which is no other value -/
def sameV : V → V → Bool | .name a, .name b => a == b | .none, .none => true | .bool a, .bool b => a == b | _, _ => false
/-- The classes above an exception class, as far as the bodies ask for them -/
def isExcV (c : String) : V → Bool
  | .exc d _ => c == d || (c == "Exception" && d != "KeyboardInterrupt" && d != "unmodelled") || (c == "ValueError" && (d == "UnicodeEncodeError" || d == "UnicodeDecodeError")) || (c == "OSError" && d == "FileNotFoundError") || (c == "ImportError" && d == "ModuleNotFoundError")
  | _ => false
def lenV : V → Option Int
  | .str t => some t.length
  | .byt t => some t.length
  | .lst t => some t.length
  | .tup t => some t.length
  | _ => none
def textV (v : V) : Mv T := match strV v with | some t => pure t | none => unmodelled
def reprM (v : V) : Mv T := match reprV v with | some t => pure t | none => unmodelled
def numV (n : String) (a : List V) : Mv Int := match n, a with
  | "len(_)", [v] => match lenV v with | some n => pure n | none => unmodelled
  | _, _ => unmodelled
def nextV : V → Mv (Option V)
  | .it k => fun s => match s.its k with | [] => (.ok none, s) | v :: r => (.ok (some v), { s with its := fun j => if j = k then r else s.its j })
  | _ => unmodelled
def itemsV : V → Mv (List V)
  | .tup l => pure l
  | .lst l => pure l
  | _ => unmodelled
def pairV : V → Mv (V × V) | .tup [a, b] => pure (a, b) | _ => unmodelled
def tripleV : V → Mv (V × V × V) | .tup [a, b, c] => pure (a, b, c) | _ => unmodelled
/-- The contents of a list or dict that is changed in place -/
def inside (k : Nat) : Mv V := attrV "[]" (.obj k)
/-- The truth of a value; of a list or dict that is changed in place, whether it has something in it -/
def truthM (v : V) : Mv Bool := fun s => match v with
  | .obj k => (.ok (match s.heap k "[]" with | some v => truthV v | none => true), s)
  | v => (.ok (truthV v), s)
/-- The world of values: `l` the calls, `t` the tests, `g` the names of a module that stand for values -/
def vW (l : Tbl) (t : TTbl) (g : List (String × V) := []) : World St V where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup := .tup
  lst := .lst
  glob n := (look n g).getD (.name n)
  clo := .clo
  exc := .exc
  isNone := isNoneV
  isNone_none := rfl
  same := sameV
  isExc := isExcV
  attr := attrV
  setattr := setV
  call n a := (l n a).getD unmodelled
  num := numV
  test n a := match t n a with | some b => pure b | none => unmodelled
  callKw _ _ _ := unmodelled
  truth := truthM
  text := textV
  repr := reprM
  items := itemsV
  pair := pairV
  triple := tripleV
  next := nextV
  out := .exc "unmodelled" []

/-- `l[i]` for an int of either sign -/
def at_ {α : Type} (l : List α) (i : Int) : Option α := if 0 ≤ i then l[i.toNat]? else if 0 ≤ l.length + i then l[(l.length + i).toNat]? else none
@[rrun] theorem at_0 {α : Type} (x : α) (l : List α) : at_ (x :: l) 0 = some x := rfl
@[rrun] theorem at_1 {α : Type} (x y : α) (l : List α) : at_ (x :: y :: l) 1 = some y := rfl
@[rrun] theorem at_2 {α : Type} (x y z : α) (l : List α) : at_ (x :: y :: z :: l) 2 = some z := rfl
def itemV : V → Int → Mv V
  | .str s, i => match at_ s i with | some c => pure (.str [c]) | none => raise (bad "IndexError" (cs "string index out of range"))
  | .tup l, i => match at_ l i with | some v => pure v | none => raise (bad "IndexError" (cs "tuple index out of range"))
  | .lst l, i => match at_ l i with | some v => pure v | none => raise (bad "IndexError" (cs "list index out of range"))
  | _, _ => unmodelled
/-- Where a bound of a slice falls: a negative one is counted from the end. -/
def bound (n : Nat) (i : Int) : Nat := if 0 ≤ i then min i.toNat n else (n + i).toNat
def fromV : V → Int → Mv V
  | .str s, i => pure (.str (s.drop (bound s.length i)))
  | .lst l, i => pure (.lst (l.drop (bound l.length i)))
  | .tup l, i => pure (.tup (l.drop (bound l.length i)))
  | _, _ => unmodelled
def uptoV : V → Int → Mv V
  | .str s, i => pure (.str (s.take (bound s.length i)))
  | .lst l, i => pure (.lst (l.take (bound l.length i)))
  | .tup l, i => pure (.tup (l.take (bound l.length i)))
  | _, _ => unmodelled
def openIt (l : List V) : Mv V := fun s => (.ok (.it s.top), { s with its := fun j => if j = s.top then l else s.its j, top := s.top + 1 })
def pctM (f : T) (a : List V) : Mv V := match pct f a with | some t => pure (.str t) | none => unmodelled
def joinM (s : T) (l : List V) : Mv V := match strs l with | some x => pure (.str (s.intercalate x)) | none => unmodelled

/-- A new empty dict, `l.append(v)`, `iter(l)` for a list that is changed in place -/
def newDict : Mv V := fun s => (.ok (.obj s.top), { s with heap := s.heap.set s.top "[]" (.dct []), top := s.top + 1 })
def appendM (k : Nat) (v : V) : Mv V := fun s => match s.heap k "[]" with | some (.lst l) => (.ok .none, { s with heap := s.heap.set k "[]" (.lst (l ++ [v])) }) | _ => (.error (.exc "unmodelled" []), s)
def iterM (k : Nat) : Mv V := fun s => match s.heap k "[]" with | some (.lst l) => openIt l s | _ => (.error (.exc "unmodelled" []), s)
@[rrun] theorem newDict_run (s : St) : newDict s = (.ok (.obj s.top), { s with heap := s.heap.set s.top "[]" (.dct []), top := s.top + 1 }) := rfl
@[rrun] theorem appendM_run (k : Nat) (v : V) (s : St) : appendM k v s = match s.heap k "[]" with | some (.lst l) => (.ok .none, { s with heap := s.heap.set k "[]" (.lst (l ++ [v])) }) | _ => (.error (.exc "unmodelled" []), s) := rfl
@[rrun] theorem iterM_run (k : Nat) (s : St) : iterM k s = match s.heap k "[]" with | some (.lst l) => openIt l s | _ => (.error (.exc "unmodelled" []), s) := rfl
/-- The steps on values that need nothing but themselves -/
def base (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.lower()", [.str t] => some (pure (.str (lower t)))
  | "_.upper()", [.str t] => some (pure (.str (upper t)))
  | "_.startswith(_)", [.str s, .str t] => some (pure (.bool (t.isPrefixOf s)))
  | "_.replace(_, _)", [.str s, .str [a], .str [b]] => some (pure (.str (swap a b s)))
  | "_ + _", [.str s, .str t] => some (pure (.str (s ++ t)))
  | "_ + _", [.lst s, .lst t] => some (pure (.lst (s ++ t)))
  | "_ + _", [.int a, .int b] => some (pure (.int (a + b)))
  | "_ += _", [.int a, .int b] => some (pure (.int (a + b)))
  | "_ += _", [.str a, .str b] => some (pure (.str (a ++ b)))
  | "_ - _", [.int a, .int b] => some (pure (.int (a - b)))
  | "_ -= _", [.int a, .int b] => some (pure (.int (a - b)))
  | "_ * _", [.int a, .int b] => some (pure (.int (a * b)))
  | "_ * _", [.str s, .int b] => some (pure (.str (List.replicate b.toNat s).flatten))
  | "max(_, _)", [.int a, .int b] => some (pure (.int (max a b)))
  | "min(_, _)", [.int a, .int b] => some (pure (.int (min a b)))
  | "_[_]", [v, .int i] => some (itemV v i)
  | "_[_:]", [v, .int i] => some (fromV v i)
  | "_[:_]", [v, .int i] => some (uptoV v i)
  | "_ % _", [.str f, .tup l] => some (pctM f l)
  | "_ % _", [.str f, .str t] => some (pctM f [.str t])
  | "_ % _", [.str f, .int t] => some (pctM f [.int t])
  | "_.join(_)", [.str s, .lst l] => some (joinM s l)
  | "iter(_)", [.lst l] => some (openIt l)
  | "iter(_)", [.tup l] => some (openIt l)
  | "iter(_)", [.str t] => some (openIt (t.map fun c => .str [c]))
  | "gettext(_)", [v] => some (pure v)
  | "_.append(_)", [.obj k, v] => some (appendM k v)
  | "iter(_)", [.obj k] => some (iterM k)
  | _, _ => none
/-- The comparisons -/
def cmps (n : String) (a : List V) : Option Bool := match n, a with
  | "_ == _", [.str a, .str b] => some (a == b)
  | "_ == _", [.int a, .int b] => some (a == b)
  | "_ == _", [.none, .str _] => some false
  | "_ != _", [.str a, .str b] => some (a != b)
  | "_ != _", [.int a, .int b] => some (a != b)
  | "_ >= _", [.int a, .int b] => some (decide (a ≥ b))
  | "_ > _", [.int a, .int b] => some (decide (a > b))
  | "_ < _", [.int a, .int b] => some (decide (a < b))
  | "_ <= _", [.int a, .int b] => some (decide (a ≤ b))
  | _, _ => none

@[rrun] theorem cs_dash : cs "-" = [45] := rfl
@[rrun] theorem cs_under : cs "_" = [95] := rfl
rtable base
rtable cmps
rtable itemsV
rtable pairV
rtable tripleV
rtable numV
rtable lenV
rtable itemV
rtable fromV
rtable uptoV
rtable truthV
rtable isNoneV
rtable sameV
rtable strV
rtable reprV
rtable textV
@[rrun] theorem attrV_obj (n : String) (k : Nat) (s : St) : attrV n (.obj k) s = match s.heap k n with | some v => (.ok v, s) | none => (.error (bad "AttributeError" (cs n)), s) := rfl
@[rrun] theorem setV_obj (n : String) (k : Nat) (v : V) (s : St) : setV n (.obj k) v s = (.ok (), { s with heap := s.heap.set k n v }) := rfl
/-- The cause of an exception is not a part of its value: class and arguments. -/
@[rrun] theorem setV_cause (c : String) (a : List V) (v : V) (s : St) : setV "__cause__" (.exc c a) v s = (.ok (), s) := rfl
@[rrun] theorem set_get (h : Heap) (n m : Nat) (a b : String) (v : V) : h.set n a v m b = if m = n ∧ b = a then some v else h m b := rfl

@[rrun] theorem truth_none (s : St) : truthM .none s = (.ok false, s) := rfl
@[rrun] theorem truth_bool (b : Bool) (s : St) : truthM (.bool b) s = (.ok b, s) := rfl
@[rrun] theorem truth_int (n : Int) (s : St) : truthM (.int n) s = (.ok (n != 0), s) := rfl
@[rrun] theorem truth_str (t : T) (s : St) : truthM (.str t) s = (.ok (!t.isEmpty), s) := rfl
@[rrun] theorem truth_lst (t : List V) (s : St) : truthM (.lst t) s = (.ok (!t.isEmpty), s) := rfl
@[rrun] theorem truth_tup (t : List V) (s : St) : truthM (.tup t) s = (.ok (!t.isEmpty), s) := rfl
@[rrun] theorem truth_obj (k : Nat) (s : St) : truthM (.obj k) s = (.ok (match s.heap k "[]" with | some v => truthV v | none => true), s) := rfl
section
variable (l : Tbl) (t : TTbl) (g : List (String × V))
@[rrun] theorem w_call (n : String) (a : List V) : (vW l t g).call n a = (l n a).getD unmodelled := rfl
@[rrun] theorem w_test (n : String) (a : List V) : (vW l t g).test n a = match t n a with | some b => pure b | none => unmodelled := rfl
@[rrun] theorem w_attr : (vW l t g).attr = attrV := rfl
@[rrun] theorem w_setattr : (vW l t g).setattr = setV := rfl
@[rrun] theorem w_none : (vW l t g).none = .none := rfl
@[rrun] theorem w_bool : (vW l t g).bool = .bool := rfl
@[rrun] theorem w_int : (vW l t g).int = .int := rfl
@[rrun] theorem w_str : (vW l t g).str = .str := rfl

@[rrun] theorem w_tup : (vW l t g).tup = .tup := rfl
@[rrun] theorem w_lst : (vW l t g).lst = .lst := rfl
@[rrun] theorem w_glob (n : String) : (vW l t g).glob n = (look n g).getD (.name n) := rfl
@[rrun] theorem w_clo : (vW l t g).clo = .clo := rfl
@[rrun] theorem w_exc : (vW l t g).exc = .exc := rfl
@[rrun] theorem w_isNone : (vW l t g).isNone = isNoneV := rfl
@[rrun] theorem w_same : (vW l t g).same = sameV := rfl
@[rrun] theorem w_isExc : (vW l t g).isExc = isExcV := rfl
@[rrun] theorem w_num : (vW l t g).num = numV := rfl
@[rrun] theorem w_truth : (vW l t g).truth = truthM := rfl
@[rrun] theorem w_text : (vW l t g).text = textV := rfl
@[rrun] theorem w_repr : (vW l t g).repr = reprM := rfl
@[rrun] theorem w_items : (vW l t g).items = itemsV := rfl
@[rrun] theorem w_pair : (vW l t g).pair = pairV := rfl
@[rrun] theorem w_triple : (vW l t g).triple = tripleV := rfl
@[rrun] theorem w_next : (vW l t g).next = nextV := rfl
end
theorem ite_run {α : Type} (c : Prop) [Decidable c] (a b : Mv α) (s : St) : (if c then a else b) s = if c then a s else b s := by split <;> rfl
/-- A loop over a list whose passes only change objects: `g` is what a pass does. -/
def foldE {α β : Type} (g : α → β → Heap → Except V α × Heap) : List β → α → Heap → Except V α × Heap
  | [], b, h => (.ok b, h)
  | x :: l, b, h => match g b x h with | (.ok b, h) => foldE g l b h | (.error e, h) => (.error e, h)
theorem for_run {α : Type} {W : World St V} (hW : W.next = nextV) {body : α → V → Mv α} {g : α → V → Heap → Except V α × Heap} (k : Nat) :
    ∀ (l : List V) (n : Nat) (b : α) (s : St), (∀ b, ∀ x ∈ l, ∀ s, body b x s = ((g b x s.heap).1, { s with heap := (g b x s.heap).2 })) → s.its k = l → l.length < n → see (forX W body (.it k) n b s) = foldE g l b s.heap ∧ (forX W body (.it k) n b s).2.top = s.top := by
  intro l; induction l with
  | nil =>
    intro n b s hb h hn; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : forX W body (.it k) (n + 1) b s = (.ok b, s) := by
      have e1 : W.next (.it k) s = (.ok none, s) := by rw [hW]; show (match s.its k with | [] => _ | v :: r => _ : Rv (Option V)) = _; rw [h]
      show whileX W _ (n + 1) b s = _
      rw [whileX, bind_run, bind_run, e1]; rfl
    rw [this]; exact ⟨rfl, rfl⟩
  | cons x l ih =>
    intro n b s hb h hn; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let s1 : St := { s with its := fun j => if j = k then l else s.its j }
    have e : forX W body (.it k) (n + 1) b s = match g b x s.heap with | (.ok b, h) => forX W body (.it k) n b { s1 with heap := h } | (.error e, h) => (.error e, { s1 with heap := h }) := by
      have e1 : W.next (.it k) s = (.ok (some x), s1) := by rw [hW]; show (match s.its k with | [] => _ | v :: r => _ : Rv (Option V)) = _; rw [h]
      have e2 := hb b x List.mem_cons_self s1
      have e3 : s1.heap = s.heap := rfl
      rw [e3] at e2
      show whileX W _ (n + 1) b s = _
      rw [whileX, bind_run, bind_run, e1]
      dsimp only
      rw [bind_run, e2]
      rcases g b x s.heap with ⟨e | c, h2⟩
      · rfl
      · rfl
    rw [e]
    rcases hg : g b x s.heap with ⟨e | c, h2⟩
    · simp only [foldE, hg]; exact ⟨rfl, rfl⟩
    · simp only [foldE, hg]
      exact ih n c { s1 with heap := h2 } (fun b y m => hb b y (List.mem_cons_of_mem _ m)) (by simp [s1]) (by simp at hn; omega)
/-- One pass of a loop, for a body that is followed step by step -/
theorem for_nil {α : Type} {W : World St V} (hW : W.next = nextV) {body : α → V → Mv α} {k n : Nat} {b : α} {s : St} (h : s.its k = []) : forX W body (.it k) (n + 1) b s = (.ok b, s) := by
  have e1 : W.next (.it k) s = (.ok none, s) := by rw [hW]; show (match s.its k with | [] => _ | v :: r => _ : Rv (Option V)) = _; rw [h]
  show whileX W _ (n + 1) b s = _
  rw [whileX, bind_run, bind_run, e1]; rfl
def pop (s : St) (k : Nat) (l : List V) : St := { s with its := fun j => if j = k then l else s.its j }
theorem for_cons {α : Type} {W : World St V} (hW : W.next = nextV) {body : α → V → Mv α} {k n : Nat} {b : α} {s : St} {x : V} {l : List V} (h : s.its k = x :: l) :
    forX W body (.it k) (n + 1) b s = match body b x (pop s k l) with | (.ok b, s) => forX W body (.it k) n b s | (.error e, s) => (.error e, s) := by
  have e1 : W.next (.it k) s = (.ok (some x), pop s k l) := by rw [hW]; show (match s.its k with | [] => _ | v :: r => _ : Rv (Option V)) = _; rw [h]; rfl
  show whileX W _ (n + 1) b s = _
  rw [whileX, bind_run, bind_run, e1]
  dsimp only
  rw [bind_run]
  rcases body b x (pop s k l) with ⟨e | c, s2⟩ <;> rfl
@[simp] theorem pop_heap (s : St) (k : Nat) (l : List V) : (pop s k l).heap = s.heap := rfl
@[simp] theorem pop_its (s : St) (k : Nat) (l : List V) : (pop s k l).its k = l := by simp [pop]
@[simp] theorem pop_top (s : St) (k : Nat) (l : List V) : (pop s k l).top = s.top := rfl
/-- The state in which a loop over `l` begins -/
def begun (s : St) (l : List V) : St := { s with its := fun j => if j = s.top then l else s.its j, top := s.top + 1 }
theorem openIt_run (l : List V) (s : St) : openIt l s = (.ok (.it s.top), begun s l) := rfl
@[simp] theorem begun_its (s : St) (l : List V) : (begun s l).its s.top = l := by simp [begun]
@[simp] theorem begun_heap (s : St) (l : List V) : (begun s l).heap = s.heap := rfl
/-- A loop over texts that only collects something for each, while the objects are `H` -/
theorem for_map {β : Type} {W : World St V} (hW : W.next = nextV) {body : List β → V → Mv (List β)} {G : T → β} (H : Heap) (hb : ∀ b t s, s.heap = H → body b (.str t) s = (.ok (b ++ [G t]), s)) (k : Nat) :
    ∀ (l : List T) (n : Nat) (b : List β) (s : St), l.length < n → s.heap = H → s.its k = l.map .str → ∃ s', forX W body (.it k) n b s = (.ok (b ++ l.map G), s') ∧ s'.heap = H
  | [], n + 1, b, s, _, hs, h => ⟨s, by rw [for_nil hW h]; simp, hs⟩
  | t :: l, n + 1, b, s, hn, hs, h => by
    have h : s.its k = .str t :: l.map .str := h
    rw [for_cons hW h, hb _ _ _ (by simpa using hs)]; dsimp only
    obtain ⟨s', e, e2⟩ := for_map hW H hb k l n (b ++ [G t]) (pop s k (l.map .str)) (by simp at hn; omega) (by simpa using hs) (by simp)
    exact ⟨s', by rw [e]; simp, e2⟩
  | l, 0, _, _, hn, _, _ => absurd hn (by omega)
theorem pct_lit : ∀ (d f : T) (a : List V), 37 ∉ d → pct (d ++ f) a = (pct f a).map (d ++ ·)
  | [], f, a, _ => by simp
  | c :: d, f, a, h => by
    simp only [List.mem_cons, not_or] at h
    have : pct (c :: (d ++ f)) a = (pct (d ++ f) a).map (c :: ·) := by
      have hc : c ≠ 37 := Ne.symm h.1
      rw [pct.eq_def]; split <;> simp_all
    rw [List.cons_append, this, pct_lit d f a h.2]; cases pct f a <;> rfl

/-! ### For the tests and the wrong functions -/

mutual
/-- A value as numbers -/
def enc : V → List Nat
  | .none => [0]
  | .bool b => [1, if b then 1 else 0]
  | .int n => [2, if n < 0 then 1 else 0, n.natAbs]
  | .str t => 3 :: t.length :: t
  | .byt t => 4 :: t.length :: t
  | .tup l => 5 :: l.length :: encs l
  | .lst l => 6 :: l.length :: encs l
  | .dct l => [7, l.length]
  | .obj n => [8, n]
  | .exc c l => 9 :: (cs c ++ encs l)
  | .name s => 10 :: cs s
  | .clo s l => 11 :: (cs s ++ encs l)
  | .it n => [12, n]
def encs : List V → List Nat
  | [] => []
  | v :: l => enc v ++ encs l
end
/-- What a function gives or raises, and an attribute after it -/
def gave (r : Except V V × Heap) : List Nat := match r.1 with | .ok v => 0 :: enc v | .error e => 1 :: enc e
def left (k : Nat) (a : String) {α : Type} (r : Except V α × Heap) : Option (List Nat) := (r.2 k a).map enc
def errOf {α : Type} (r : Except V α × Heap) : Option (List Nat) := match r.1 with | .ok _ => none | .error e => some (enc e)
/-- Objects from a list of their attributes -/
def heapOf (l : List (Nat × String × V)) : Heap := fun n a => (l.find? fun x => x.1 = n ∧ x.2.1 = a).map (·.2.2)
def stOf (l : List (Nat × String × V)) (top : Nat := 100) : St := { heap := heapOf l, top := top }
end PyLean.TextLibs.Rt
