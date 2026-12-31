import PyLean.CoreLibs.Blt.Base

/-! The outside of Python/bltinmodule.c for the functions that work on iterators and numbers, and the checks of arguments that they share. -/

namespace PyLean.CoreLibs.Blt

open PyLean.Binary64 (F64)

/-- What the checks for a type tell of an object: `intExact` is PyLong_CheckExact(), `bool` PyBool_Check(), `intSub` another subclass of int, `flt` an exact
float, `fltSub` a subclass of float, `cplx` an exact complex; str, bytes and bytearray with their subclasses. `other` is everything else, a subclass of complex too. -/
inductive Kind | intExact (i : Int) | bool (b : Bool) | intSub (i : Int) | flt (x : F64) | fltSub (x : F64) | cplx (re im : F64) | str | bytes | bytearray | other
  deriving DecidableEq

/-- What the functions ask of the outside. Each step gets the state and gives the next one, so that code that runs in it may do anything to the objects. -/
structure World (O E S : Type) where
  none : O
  /-- the object `bool`, the type -/
  boolT : O
  ofBool : Bool → O
  kind : O → Kind
  /-- Py_TYPE(x)->tp_name as it is now: for many types of C code the module is in it, 'collections.deque' -/
  tname : O → S → String
  /-- PyErr_ExceptionMatches(PyExc_StopIteration) -/
  isStop : E → Bool
  /-- PyObject_GetIter() -/
  iter : O → Op E S O
  /-- the slot tp_iternext: `none` is NULL without an exception -/
  next : O → Op E S (Option O)
  /-- PyObject_IsTrue() -/
  truth : O → Op E S Bool
  /-- a call with arguments by place and by name -/
  call : O → List O → List (String × O) → Op E S O
  /-- PyObject_RichCompare() with Py_LT -/
  lt : O → O → Op E S O
  /-- PyObject_RichCompare() with Py_GT -/
  gt : O → O → Op E S O
  /-- PyNumber_Add() -/
  add : O → O → Op E S O
  /-- PyCallable_Check(), PyIter_Check(), and whether the type has the slot am_anext -/
  callable : O → Bool
  isIter : O → Bool
  hasAnext : O → Bool
  /-- PyObject_GetAIter() and the slot am_anext -/
  aiter : O → Op E S O
  anext : O → Op E S O
  /-- PySequence_List(): a new list object -/
  toList : O → Op E S O
  /-- the method sort of this list object, called with arguments by name; its answer is dropped -/
  sort : O → List (String × O) → Op E S Unit
  /-- a new int, float, complex -/
  ofInt : Int → O
  ofFlt : F64 → O
  ofCplx : F64 → F64 → O
  /-- _Py_CalculateSuggestions(): the name that is meant, if there is one -/
  suggest : List String → String → Option String

variable {O E S α β γ σ : Type}

/-- PyIter_Next() (Objects/abstract.c): a StopIteration is the end. -/
def pyIterNext (W : World O E S) (it : O) : L E S (Option O) := do
  match ← try_ (W.next it) with
  | .ok v => return v
  | .error e => if W.isStop e = true then return none else throwX (.out e)
/-- K0 holds behind the end of the iterator, K1 of an item. -/
def NextOf (W : World O E S) (it : O) (s : S) (y : Res E S β) (K0 : S → Prop) (K1 : O → S → Prop) : Prop :=
  Try (W.next it s) (fun e s => (W.isStop e = true → K0 s) ∧ (¬W.isStop e = true → y = (.error (.out e), s))) fun v s => Opt v (K0 s) fun x => K1 x s
theorem throw_bind {e} {k : α → L E S β} {s : S} {y} : y = (.error e, s) ↔ Gives (throwX e >>= k) s y := (gives_of_run (r := (.error e, s)) fun _ => rfl).symm
theorem gives_congr {p q : L E S α} (h : ∀ n s, p.run n s = q.run n s) {s y} : Gives p s y ↔ Gives q s y := exists_congr fun n => by rw [h]
theorem bind_bind {m : L E S α} {f : α → L E S β} {g : β → L E S γ} {s y} : Gives ((m >>= f) >>= g) s y ↔ Gives (m >>= fun a => f a >>= g) s y := gives_congr fun n s => by
  show bindR (bindR (m.run n s) _) _ = bindR (m.run n s) _
  rcases m.run n s with _ | ⟨_ | _, _⟩ <;> rfl
theorem ite_bind {c : Prop} [Decidable c] {p q : L E S α} {k : α → L E S β} : (if c then p else q) >>= k = if c then p >>= k else q >>= k := by split <;> rfl
theorem next_iff {W : World O E S} {it} {k : Option O → L E S β} {K0 : S → Prop} {K1 : O → S → Prop} {s y} (h0 : ∀ s, K0 s ↔ Gives (k none) s y) (h1 : ∀ x s, K1 x s ↔ Gives (k (some x)) s y) :
    NextOf W it s y K0 K1 ↔ Gives (pyIterNext W it >>= k) s y := by
  unfold NextOf pyIterNext; rw [bind_bind]; refine try_iff (fun e s => ?_) fun v s => ?_
  · dsimp only; rw [ite_bind]; exact if_iff ((h0 s).trans pure_bind_iff.symm) throw_bind
  · dsimp only; rw [pure_bind_iff]; cases v with
    | none => exact ⟨fun l => (h0 s).1 (l.1 rfl), fun l => ⟨fun _ => (h0 s).2 l, nofun⟩⟩
    | some x => exact ⟨fun l => (h1 x s).1 (l.2 x rfl), fun l => ⟨nofun, fun _ e => by cases e; exact (h1 x s).2 l⟩⟩

theorem opt_two {v : Option α} {p : L E S β} {q : α → L E S β} {K0 : Prop} {K1 : α → Prop} {s y} (h1 : K0 ↔ Gives p s y) (h2 : ∀ a, K1 a ↔ Gives (q a) s y) : Opt v K0 K1 ↔ Gives (match v with | some a => q a | none => p) s y := by
  cases v with
  | none => exact ⟨fun l => h1.1 (l.1 rfl), fun l => ⟨fun _ => h1.2 l, nofun⟩⟩
  | some a => exact ⟨fun l => (h2 a).1 (l.2 a rfl), fun l => ⟨nofun, fun _ e => by cases e; exact (h2 a).2 l⟩⟩
/-- The program goes on with the state, which only the text of an error looks at. -/
def withS (f : S → L E S α) : L E S α := ⟨fun n s => (f s).run n s, fun h => (f _).mono h⟩
theorem withS_iff {f : S → L E S α} {s y} : Gives (withS f) s y ↔ Gives (f s) s y := Iff.rfl

/-- _PyArg_CheckPositional() with min and max (Python/getargs.c:2836-2877), with a name -/
def argText (name : String) (n min max : Nat) : String :=
  let m := if n < min then min else max
  s!"{name} expected {if min = max then "" else if n < min then "at least " else "at most "}{m} argument{if m = 1 then "" else "s"}, got {n}"
def checkArgs (name : String) (n min max : Nat) : L E S Unit := if n < min ∨ max < n then fail "TypeError" (argText name n min max) else return ()
theorem check_bad {name : String} {n min max} {k : Unit → L E S β} {s y} (h : n < min ∨ max < n) : y = (.error (.new "TypeError" (argText name n min max)), s) ↔ Gives (checkArgs name n min max >>= k) s y := by
  unfold checkArgs; rw [ite_eq_left h]; exact fail_bind
theorem check_ok {name : String} {n min max} {k : Unit → L E S β} {s y} (h : ¬(n < min ∨ max < n)) : Gives (checkArgs name n min max >>= k) s y ↔ Gives (k ()) s y := by
  unfold checkArgs; rw [ite_eq_right h]; exact pure_bind_iff
theorem toStr (x : String) : toString x = x := rfl
theorem text22 {name : String} {n : Nat} : argText name n 2 2 = s!"{name} expected 2 arguments, got {n}" := by
  have h : " expected 2 arguments, got " = " expected " ++ ("" ++ ("2" ++ (" argument" ++ ("s" ++ ", got ")))) := by decide
  have h2 : Nat.repr 2 = "2" := by decide
  simp [argText, toStr, h, h2, String.append_assoc]
theorem text11 {name : String} {n : Nat} : argText name n 1 1 = s!"{name} expected 1 argument, got {n}" := by
  have h : " expected 1 argument, got " = " expected " ++ ("" ++ ("1" ++ (" argument" ++ ("" ++ ", got ")))) := by decide
  have h2 : Nat.repr 1 = "1" := by decide
  simp [argText, toStr, h, h2, String.append_assoc]
theorem text12 {name : String} : argText name 0 1 2 = s!"{name} expected at least 1 argument, got 0" := by
  have h : " expected at least 1 argument, got 0" = " expected " ++ ("at least " ++ ("1" ++ (" argument" ++ ("" ++ (", got " ++ "0"))))) := by decide
  have h2 : Nat.repr 1 = "1" := by decide
  have h3 : Nat.repr 0 = "0" := by decide
  simp [argText, toStr, h, h2, h3, String.append_assoc]
theorem text12' {name : String} {n : Nat} (g : 2 < n) : argText name n 1 2 = s!"{name} expected at most 2 arguments, got {n}" := by
  have h : " expected at most 2 arguments, got " = " expected " ++ ("at most " ++ ("2" ++ (" argument" ++ ("s" ++ ", got ")))) := by decide
  have h2 : Nat.repr 2 = "2" := by decide
  have h3 : n ≠ 0 := by omega
  simp [argText, toStr, h, h2, h3, String.append_assoc]

/-- An exception of a function that is modelled elsewhere: one that C code raises -/
def ofPy (r : Py α) : L E S α := match r with | .ok a => return a | .error e => fail e.className e.message

/-- The text of error_unexpected_keyword_arg() (Python/getargs.c:1606-1628) -/
def badKeyword (W : World O E S) (name : String) (known : List String) (k : String) : String :=
  match W.suggest known k with
  | some g => s!"{name}() got an unexpected keyword argument '{k}'. Did you mean '{g}'?"
  | none => s!"{name}() got an unexpected keyword argument '{k}'"
/-- The text for more keywords than there are (Python/getargs.c:1742-1754, :2336-2348) -/
def manyKeywords (name : String) (len n : Nat) : String := s!"{name}() takes at most {len} keyword argument{if len = 1 then "" else "s"} ({n} given)"
end PyLean.CoreLibs.Blt
