import PyLean.TextLibs.Rt.Log2
import PyLean.TextLibs.Tb.Frames

/-!
Five functions of Lib/traceback.py on actual values: the values and objects are those of `Val.lean`, the exceptions those of `Core.lean`.

`linecache` is a parameter: `src f i` is what `linecache.getline(f, i)` gives for line `i` of the file `f` (`''` for a line that is not there), and `code c i` what `linecache._getline_from_code(c, i)` gives. `self._set_lines()` in `line` is the mirrored body.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt.Fr

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Rt hiding unmodelled
open PyLean.UnicodeObj (isSpace isLinebreak)

abbrev V := PyLean.TextLibs.Rt.V
abbrev St := PyLean.TextLibs.Rt.St
abbrev Mt (α : Type) := M St α
mutual
/-- Whether two values are the same -/
def eqV : V → V → Bool
  | .none, .none => true
  | .bool a, .bool b => a == b | .int a, .int b => a == b | .str a, .str b => a == b | .byt a, .byt b => a == b | .obj a, .obj b => a == b | .name a, .name b => a == b | .it a, .it b => a == b
  | .tup a, .tup b => eqVs a b | .lst a, .lst b => eqVs a b | .dct a, .dct b => eqPs a b
  | .exc c a, .exc d b => c == d && eqVs a b | .clo c a, .clo d b => c == d && eqVs a b
  | _, _ => false
def eqVs : List V → List V → Bool
  | [], [] => true
  | a :: l, b :: m => eqV a b && eqVs l m
  | _, _ => false
def eqPs : List (V × V) → List (V × V) → Bool
  | [], [] => true
  | (a, c) :: l, (b, d) :: m => eqV a b && eqV c d && eqPs l m
  | _, _ => false
end
mutual
theorem eqV_iff : ∀ a b, eqV a b = true ↔ a = b
  | .none, b | .bool _, b | .int _, b | .str _, b | .byt _, b | .obj _, b | .name _, b | .it _, b => by cases b <;> simp [eqV]
  | .tup l, b | .lst l, b | .exc _ l, b | .clo _ l, b => by cases b <;> simp [eqV, eqVs_iff l]
  | .dct l, b => by cases b <;> simp [eqV, eqPs_iff l]
theorem eqVs_iff : ∀ a b, eqVs a b = true ↔ a = b
  | [], b => by cases b <;> simp [eqVs]
  | a :: l, b => by cases b <;> simp [eqVs, eqV_iff a, eqVs_iff l]
theorem eqPs_iff : ∀ a b, eqPs a b = true ↔ a = b
  | [], b => by cases b <;> simp [eqPs]
  | (a, c) :: l, b => by
    cases b with
    | nil => simp [eqPs]
    | cons x m => obtain ⟨x, y⟩ := x; simp [eqPs, eqV_iff a, eqV_iff c, eqPs_iff l]
end
def lost {α : Type} : Mt α := raise (.named "unmodelled" "")
def attrT (n : String) : V → Mt V
  | .obj k => fun s => match s.heap k n with | some v => (.ok v, s) | none => (.error (.named "AttributeError" n), s)
  | _ => lost
def setT (n : String) : V → V → Mt Unit
  | .obj k, v => fun s => (.ok (), { s with heap := s.heap.set k n v })
  | _, _ => lost
def nextT : V → Mt (Option V)
  | .it k => fun s => match s.its k with | [] => (.ok none, s) | v :: r => (.ok (some v), { s with its := fun j => if j = k then r else s.its j })
  | _ => lost
/-- `t.rstrip()` and `t.strip()` -/
def rstrip (t : T) : T := (t.reverse.dropWhile isSpace).reverse
def strip (t : T) : T := rstrip (t.dropWhile isSpace)
/-- The ints from `a` up to `b`, without `b` -/
def upTo (a b : Int) : List Int := (List.range (b - a).toNat).map fun (i : Nat) => a + (i : Int)
def joinT (s : T) (l : List V) : Mt V := match strs l with | some x => pure (.str (s.intercalate x)) | none => lost
def openT (l : List V) : Mt V := fun s => (.ok (.it s.top), begun s l)
def partT (t : T) (c : Nat) : V := .tup [.str (t.takeWhile (· != c)), .str (if c ∈ t then [c] else []), .str ((t.dropWhile (· != c)).drop 1)]
/-- The lines of a text with their ends, as `str.splitlines(True)` -/
def keep : T → List T
  | [] => []
  | 13 :: 10 :: t => [13, 10] :: keep t
  | c :: t => if isLinebreak c then [c] :: keep t else match keep t with
    | [] => [[c]]
    | l :: r => (c :: l) :: r
/-- `textwrap.indent(t, p, lambda line: True)`, Lib/textwrap.py:447-466 -/
def indentAll (p t : T) : T := (keep t).flatMap (p ++ ·)
def itemT (l : List V) (i : Int) : Mt V := match at_ l i with | some v => pure v | none => raise (.indexError "tuple index out of range")
section
variable (src : T → Int → T) (code : V → Int → T)
def callT (n : String) (a : List V) : Mt V := match n, a with
  | "range(_, _)", [.int a, .int b] => pure (.lst ((upTo a b).map .int))
  | "_ + _", [.int a, .int b] => pure (.int (a + b))
  | "_ + _", [.str a, .str b] => pure (.str (a ++ b))
  | "_ * _", [.int a, .int b] => pure (.int (a * b))
  | "_ * _", [.str a, .int b] => pure (.str (List.replicate b.toNat a).flatten)
  | "_ // _", [.int a, .int b] => pure (.int (a.fdiv b))
  | "iter(_)", [.lst l] => openT l
  | "linecache.getline(_, _)", [.str f, .int i] => pure (.str (src f i))
  | "linecache._getline_from_code(_, _)", [c, .int i] => pure (.str (code c i))
  | "_.rstrip()", [.str t] => pure (.str (rstrip t))
  | "_.strip()", [.str t] => pure (.str (strip t))
  | "_.startswith(_)", [.str a, .str b] => pure (.bool (b.isPrefixOf a))
  | "'\\n'.join(_)", [.lst l] => joinT [10] l
  | "_.partition(_)", [.str t, .str [c]] => pure (partT t c)
  | "_[_]", [.tup l, .int i] => itemT l i
  | "_.indent()", [k] => do
    let d ← attrT "exception_group_depth" k
    match d with | .int d => pure (.str (List.replicate (2 * d).toNat 32)) | _ => lost
  | "textwrap.indent(_, _, lambda line: True)", [.str t, .str p] => pure (.str (indentAll p t))
  | "_.co_positions()", [k] => attrT "positions" k
  | "itertools.islice(_, _, _)", [.lst l, .int k, .none] => if k < 0 then raise (.valueError "Indices for islice() must be None or an integer: 0 <= x <= sys.maxsize.") else openT (l.drop k.toNat)
  | "next(_)", [.it k] => do match ← nextT (.it k) with | some v => pure v | none => raise .stopIteration
  | _, _ => lost
def testT (n : String) (a : List V) : Mt Bool := match n, a with
  | "_ < _", [.int a, .int b] => pure (decide (a < b))
  | "_ in _", [.str t, .tup l] => match strs l with | some x => pure (decide (t ∈ x)) | none => lost
  | "_ in _", [.none, .tup l] => match strs l with | some x => pure false | none => lost
  | "_ in _", [.int _, .tup l] => match strs l with | some x => pure false | none => lost
  | "isinstance(_, str)", [.str _] => pure true
  | "isinstance(_, str)", [.none] => pure false
  | "isinstance(_, str)", [.int _] => pure false
  | "isinstance(_, str)", [.lst _] => pure false
  | _, _ => lost
def world (call : String → List V → Mt V) : World St V where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup := .tup
  lst := .lst
  typ _ := .name "type"
  sentinel := .name "_sentinel"
  builtinLimit := .name "BUILTIN_EXCEPTION_LIMIT"
  notImplemented := .name "NotImplemented"
  isNone := isNoneV
  same := eqV
  same_eq := eqV_iff
  attr := attrT
  setattr := setT
  call := call
  num _ _ := lost
  test := testT
  truth v := pure (truthV v)
  text _ := lost
  next := nextT
  pair _ := lost
  triple _ := lost
  quad _ := lost
  isExc _ _ := false
/-- In `w1` the steps run no code of the file; in `w2` `self._set_lines()` is the mirrored body. -/
def w1 : World St V := world (callT src code)
def call2 (n : Nat) (m : String) (a : List V) : Mt V := match m, a with
  | "_._set_lines()", [k] => do setLines (w1 src code) n k; return .none
  | m, a => callT src code m a
def w2 (n : Nat) : World St V := world (call2 src code n)
end
rtable callT
rtable testT
section
variable (c : String → List V → Mt V)
@[rrun] theorem f_none : (world c).none = .none := rfl
@[rrun] theorem f_bool : (world c).bool = .bool := rfl
@[rrun] theorem f_int : (world c).int = .int := rfl
@[rrun] theorem f_str : (world c).str = .str := rfl
@[rrun] theorem f_tup : (world c).tup = .tup := rfl
@[rrun] theorem f_lst : (world c).lst = .lst := rfl
@[rrun] theorem f_isNone : (world c).isNone = isNoneV := rfl
@[rrun] theorem f_attr : (world c).attr = attrT := rfl
@[rrun] theorem f_setattr : (world c).setattr = setT := rfl
@[rrun] theorem f_call : (world c).call = c := rfl
@[rrun] theorem f_test : (world c).test = testT := rfl
@[rrun] theorem f_truth (v : V) : (world c).truth v = pure (truthV v) := rfl
end
@[rrun] theorem w1_eq (src : T → Int → T) (code : V → Int → T) : w1 src code = world (callT src code) := rfl
@[rrun] theorem attrT_obj (n : String) (k : Nat) (s : St) : attrT n (.obj k) s = match s.heap k n with | some v => (.ok v, s) | none => (.error (.named "AttributeError" n), s) := rfl
@[rrun] theorem setT_obj (n : String) (k : Nat) (v : V) (s : St) : setT n (.obj k) v s = (.ok (), { s with heap := s.heap.set k n v }) := rfl
@[rrun] theorem openT_run (l : List V) (s : St) : openT l s = (.ok (.it s.top), begun s l) := rfl
@[rrun] theorem nextT_run (k : Nat) (s : St) : nextT (.it k) s = match s.its k with | [] => (.ok none, s) | v :: r => (.ok (some v), { s with its := fun j => if j = k then r else s.its j }) := rfl
theorem iteT {α : Type} (c : Prop) [Decidable c] (a b : Mt α) (s : St) : (if c then a else b) s = if c then a s else b s := by split <;> rfl
macro "go" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [rrun, ↓bind_run, ↓pure_run, ↓raise_run, ↓iteT, reduceCtorEq, String.reduceEq, false_implies, implies_true, List.cons.injEq, and_false, false_and, and_true, true_and, reduceIte, Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, Nat.reduceAdd, Nat.reduceEqDiff, $l,*])
def see {α : Type} (r : Out PyExc St α) : Except PyExc α × Heap := (r.1, r.2.heap)

/-! ### `TracebackException.exc_type_str` -/

/-- `exc_type_str`: None if there is no exception type; the qualified name for a type of `__main__` or `builtins`; else the module, a dot and the qualified name, where a module that is no text (None, an int, a list) is written `<unknown>`. Nothing changes. -/
def TypeLaw (f : V → Mt V) : Prop := ∀ (s : St) (k : Nat) (q : T), s.heap k "exc_type_qualname" = some (.str q) →
  (s.heap k "_have_exc_type" = some (.bool false) → f (.obj k) s = (.ok .none, s)) ∧
  (s.heap k "_have_exc_type" = some (.bool true) →
    (∀ m, s.heap k "exc_type_module" = some (.str m) → f (.obj k) s = (.ok (.str (if m = cs "__main__" ∨ m = cs "builtins" then q else m ++ 46 :: q)), s)) ∧
    ((s.heap k "exc_type_module" = some .none ∨ ∃ n, s.heap k "exc_type_module" = some (.int n)) → f (.obj k) s = (.ok (.str (cs "<unknown>." ++ q)), s)))
def TypeReal : Prop := ∀ src code, TypeLaw (excTypeStr (w1 src code))
theorem typeReal_proven : TypeReal := by
  intro src code s k q h
  refine ⟨fun h1 => ?_, fun h1 => ⟨fun m h2 => ?_, ?_⟩⟩
  · unfold excTypeStr; go [h1]
  · unfold excTypeStr; go [h1, h, h2, strs, Option.map_some]
    by_cases hm : m = cs "__main__" ∨ m = cs "builtins"
    · rw [if_pos hm]; simp [hm]
    · rw [if_neg hm]; simp only [List.mem_cons, List.not_mem_nil, or_false, hm, decide_false, Bool.false_eq_true, if_false]; go [add]; simp [show (cs "." : T) = [46] from rfl]
  · rintro (h2 | ⟨n, h2⟩)
    · unfold excTypeStr; go [h1, h, h2, strs, Option.map_some, add]; rfl
    · unfold excTypeStr; go [h1, h, h2, strs, Option.map_some, add]; rfl

/-! ### `_get_code_position` -/

/-- `_get_code_position(code, i)`, where `co_positions()` gives the items of `l`, one for each code unit of two bytes: four Nones for a negative index, else the item of the unit in which the byte `i` lies; behind the last one StopIteration. No object changes. -/
def PositionLaw (f : V → V → Mt V) : Prop := ∀ (s : St) (k : Nat) (l : List V), s.heap k "positions" = some (.lst l) →
  (∀ i : Int, i < 0 → see (f (.obj k) (.int i) s) = (.ok (.tup [.none, .none, .none, .none]), s.heap)) ∧
  ∀ (a : List V) (x : V) (b : List V) (i : Nat), (l = a ++ x :: b → (i = 2 * a.length ∨ i = 2 * a.length + 1) → see (f (.obj k) (.int i) s) = (.ok x, s.heap)) ∧ (2 * l.length ≤ i → see (f (.obj k) (.int i) s) = (.error .stopIteration, s.heap))
def PositionReal : Prop := ∀ src code, PositionLaw (codePosition (w1 src code))
theorem positionReal_proven : PositionReal := by
  intro src code s k l h
  refine ⟨fun i hi => ?_, fun a x b i => ⟨fun hl hi => ?_, fun hi => ?_⟩⟩
  · unfold codePosition; go [h, hi, decide_true]; rfl
  all_goals
    have e : ((i : Int).fdiv 2) = ((i / 2 : Nat) : Int) := by rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; omega
    have h0 : ¬((i : Int) < 0) := by omega
    have h1 : ¬(((i / 2 : Nat) : Int) < 0) := by omega
  · have : l.drop (i / 2) = x :: b := by rw [show i / 2 = a.length by omega, hl, List.drop_left]
    unfold codePosition; go [h, h0, h1, e, decide_false, Int.toNat_natCast, this, begun_its]; rfl
  · have : l.drop (i / 2) = [] := List.drop_eq_nil_of_le (by omega)
    unfold codePosition; go [h, h0, h1, e, decide_false, Int.toNat_natCast, this, begun_its]; rfl
end PyLean.TextLibs.Rt.Fr
