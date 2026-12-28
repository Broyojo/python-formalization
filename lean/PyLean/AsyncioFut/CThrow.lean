import PyLean.Core

/-! # `FutureIter_throw` (`Modules/_asynciomodule.c:1907-1982`): `it.throw(type[, value[, traceback]])` for the iterator of a C future -/

namespace PyLean.AsyncioFut.CThrow

/-- The first argument: an exception class, an exception, another object -/
inductive Typ (C X : Type) | cls (c : C) | inst (x : X) | other
/-- The second argument: None or nothing, an exception, another object -/
inductive Val (X O : Type) | none_ | exn (x : X) | obj (o : O)
/-- The third argument: a traceback, None or nothing, another object -/
inductive Tb (T : Type) | tb (t : T) | none_ | other
/-- What is asked outside, with the world `W`, in which are the iterator, all exceptions and all code: `C` classes, `X` exceptions, `O` objects, `T` tracebacks -/
structure Env (W C X O T : Type) where
  /-- `PyErr_WarnEx(DeprecationWarning, ...)`, with the exception of a filter -/
  warn : W → Option X × W
  clsOf : X → C
  /-- `PyObject_IsSubclass(type(x), c)` -/
  isSub : X → C → W → Except X Bool × W
  /-- `c()` for no value, `c(*value)` for a tuple, else `c(value)`, with a TypeError if this is no exception (`_PyErr_CreateException`, `Python/errors.c:32-56`) -/
  create : C → Val X O → W → Except X X × W
  tbOf : X → W → Option T
  setTb : X → T → W → W
  /-- A new RecursionError "maximum recursion depth exceeded while normalizing an exception" -/
  recErr : W → X × W
  /-- `Py_CLEAR(self->future)`: the iterator lets its future go; this can be the end of the future. -/
  clear : W → W
/-- What comes out; it is always an exception: a TypeError of this function with its text, or another one -/
inductive Out (X : Type) | typeError (m : String) | exn (x : X)
deriving DecidableEq
/-- The arguments; those that are not given are as None. -/
structure Args (C X O T : Type) where
  typ : Typ C X
  value : Val X O
  tb : Tb T
variable {W C X O T : Type}

/-! ## The body -/

/-- One round of `PyErr_NormalizeException` (`Python/errors.c:406-459`): the class and the exception, or what was raised -/
def attempt (V : Env W C X O T) (c : C) (val : Val X O) (w : W) : Except X (C × X) × W :=
  let new := fun (w : W) => match V.create c val w with | (.ok x, w) => (.ok (c, x), w) | (.error e, w) => (.error e, w)
  match val with
  | .exn x => match V.isSub x c w with
    | (.error e, w) => (.error e, w)
    | (.ok true, w) => (.ok (V.clsOf x, x), w)
    | (.ok false, w) => new w
  | _ => new w
/-- `PyErr_NormalizeException(&type, &val, &tb)` (`Python/errors.c:398-498`) for a class. What a round raised is normalized in its turn; `left` more times, then it is a RecursionError. -/
def normalize (V : Env W C X O T) : Nat → C → Val X O → Option T → W → (C × X × Option T) × W
  | 0, c, val, tb, w => match attempt V c val w with
    | (.ok (c, x), w) => ((c, x, tb), w)
    | (.error _, w) => let r := V.recErr w; ((V.clsOf r.1, r.1, tb), r.2)
  | left + 1, c, val, tb, w => match attempt V c val w with
    | (.ok (c, x), w) => ((c, x, tb), w)
    | (.error e, w) => normalize V left (V.clsOf e) (.exn e) ((V.tbOf e w).or tb) w
def tbError : String := "throw() third argument must be a traceback"
def valError : String := "instance exception may not have a separate value"
def typError : String := "exceptions must be classes deriving BaseException or instances of such a class"
def putTb (V : Env W C X O T) (x : X) (tb : Option T) (w : W) : Out X × W := (.exn x, match tb with | none => w | some t => V.setTb x t w)
/-- `PyErr_Restore(type, val, tb)` (`Python/errors.c:58-99`): an exception that is not exactly of the class is given to the class once more. -/
def restore [DecidableEq C] (V : Env W C X O T) (c : C) (x : X) (tb : Option T) (w : W) : Out X × W :=
  if c = V.clsOf x then putTb V x tb w else match V.create c (.exn x) w with
    | (.error e, w) => (.exn e, w)
    | (.ok y, w) => putTb V y tb w
/-- `:1924-1981`, after the warning -/
def body [DecidableEq C] (V : Env W C X O T) (a : Args C X O T) (w : W) : Out X × W :=
  let go := fun (tb : Option T) => match a.typ with
    | .cls c => let r := normalize V 31 c a.value tb w; restore V r.1.1 r.1.2.1 r.1.2.2 (V.clear r.2)
    | .inst x => match a.value with
      | .none_ => restore V (V.clsOf x) x (tb.or (V.tbOf x w)) (V.clear w)
      | _ => (.typeError valError, w)
    | .other => (.typeError typError, w)
  match a.tb with
  | .other => (.typeError tbError, w)
  | .tb t => go (some t)
  | .none_ => go none
abbrev ThrowF (W C X O T : Type) := Env W C X O T → Nat → Args C X O T → W → Out X × W
/-- `n` is the number of arguments. -/
def throw [DecidableEq C] : ThrowF W C X O T := fun V n a w =>
  if n < 1 then (.typeError ("throw expected at least 1 argument, got " ++ toString n), w)
  else if 3 < n then (.typeError ("throw expected at most 3 arguments, got " ++ toString n), w)
  else if 1 < n then match V.warn w with | (some e, w) => (.exn e, w) | (none, w) => body V a w
  else body V a w

/-! ## What it does -/

def Tb.given : Tb T → Option T | .tb t => some t | _ => none
/-- The question before the class is called: a value that is an exception is not one of the class. -/
def NotOwn (V : Env W C X O T) (c : C) (w w1 : W) : Val X O → Prop | .exn x => V.isSub x c w = (.ok false, w1) | _ => w1 = w
/-- One try to get an exception from a class and a value: a value that is an exception of the class is the exception; any other goes to the class. -/
inductive Try (V : Env W C X O T) (c : C) : Val X O → W → Except X (C × X) → W → Prop
  | own {x w w1} (h : V.isSub x c w = (.ok true, w1)) : Try V c (.exn x) w (.ok (V.clsOf x, x)) w1
  | refused {x e w w1} (h : V.isSub x c w = (.error e, w1)) : Try V c (.exn x) w (.error e) w1
  | new {val y w w1 w2} (h : NotOwn V c w w1 val) (h1 : V.create c val w1 = (.ok y, w2)) : Try V c val w (.ok (c, y)) w2
  | failed {val e w w1 w2} (h : NotOwn V c w w1 val) (h1 : V.create c val w1 = (.error e, w2)) : Try V c val w (.error e) w2
/-- An exception that a try raises takes the place of the wanted one and is tried with its own class and its own traceback, or else the one before; after `left` + 1 such exceptions there is a RecursionError. -/
inductive Norm (V : Env W C X O T) : Nat → C → Val X O → Option T → W → C → X → Option T → W → Prop
  | made {left c val tb w c' x w1} (h : Try V c val w (.ok (c', x)) w1) : Norm V left c val tb w c' x tb w1
  | again {left c val tb w e w1 c' x t w2} (h : Try V c val w (.error e) w1) (h1 : Norm V left (V.clsOf e) (.exn e) ((V.tbOf e w1).or tb) w1 c' x t w2) : Norm V (left + 1) c val tb w c' x t w2
  | limit {c val tb w e w1} (h : Try V c val w (.error e) w1) : Norm V 0 c val tb w (V.clsOf (V.recErr w1).1) (V.recErr w1).1 tb (V.recErr w1).2
/-- `x` goes out with the traceback `t`, if there is one; else it keeps its own. -/
def Raised (V : Env W C X O T) (x : X) (t : Option T) (w : W) (r : Out X × W) : Prop := r.1 = .exn x ∧ (t = none → r.2 = w) ∧ ∀ k, t = some k → r.2 = V.setTb x k w
/-- After the warning, by the arguments. A TypeError of this function changes nothing: the iterator keeps its future. Else the future is let go when the exception is there, before the traceback is put on it. If the class gave an exception that is not exactly of this class, the class is called with that one, after the future is gone, and what comes goes out. -/
def After (V : Env W C X O T) (a : Args C X O T) (w : W) (r : Out X × W) : Prop :=
  (a.tb = .other → r = (.typeError tbError, w)) ∧
  (a.tb ≠ .other →
    (a.typ = .other → r = (.typeError typError, w)) ∧
    (∀ x, a.typ = .inst x → (a.value ≠ .none_ → r = (.typeError valError, w)) ∧ (a.value = .none_ → Raised V x (a.tb.given.or (V.tbOf x w)) (V.clear w) r)) ∧
    ∀ c, a.typ = .cls c → ∃ c' x t w1, Norm V 31 c a.value a.tb.given w c' x t w1 ∧ (c' = V.clsOf x → Raised V x t (V.clear w1) r) ∧
      (c' ≠ V.clsOf x → (∀ y w2, V.create c' (.exn x) (V.clear w1) = (.ok y, w2) → Raised V y t w2 r) ∧ ∀ e w2, V.create c' (.exn x) (V.clear w1) = (.error e, w2) → r = (.exn e, w2)))
/-- **The law of `throw`.** -/
def ThrowIs (f : ThrowF W C X O T) : Prop := ∀ V n a w,
  (n = 0 → f V n a w = (.typeError "throw expected at least 1 argument, got 0", w)) ∧ (3 < n → f V n a w = (.typeError ("throw expected at most 3 arguments, got " ++ toString n), w)) ∧
  (n = 1 → After V a w (f V n a w)) ∧
  (n = 2 ∨ n = 3 → (∀ e w1, V.warn w = (some e, w1) → f V n a w = (.exn e, w1)) ∧ ∀ w1, V.warn w = (none, w1) → After V a w1 (f V n a w))

theorem try_is (V : Env W C X O T) (c : C) (val : Val X O) (w : W) : Try V c val w (attempt V c val w).1 (attempt V c val w).2 := by
  have new : ∀ w1, NotOwn V c w w1 val →
      let r : Except X (C × X) × W := match V.create c val w1 with | (.ok x, w) => (.ok (c, x), w) | (.error e, w) => (.error e, w)
      Try V c val w r.1 r.2 := by
    intro w1 h
    rcases h1 : V.create c val w1 with ⟨e | y, w2⟩
    · exact .failed h h1
    · exact .new h h1
  unfold attempt
  cases val with
  | none_ => exact new w rfl
  | obj o => exact new w rfl
  | exn x =>
    dsimp only
    rcases h : V.isSub x c w with ⟨e | b, w1⟩
    · exact .refused h
    · cases b with
      | true => exact .own h
      | false => exact new w1 h
theorem norm_is (V : Env W C X O T) : ∀ left c val tb w, let r := normalize V left c val tb w; Norm V left c val tb w r.1.1 r.1.2.1 r.1.2.2 r.2 := by
  intro left
  induction left with
  | zero =>
    intro c val tb w
    have h := try_is V c val w
    unfold normalize
    rcases h1 : attempt V c val w with ⟨e | ⟨c', x⟩, w1⟩ <;> rw [h1] at h
    · exact .limit h
    · exact .made h
  | succ left ih =>
    intro c val tb w
    have h := try_is V c val w
    unfold normalize
    rcases h1 : attempt V c val w with ⟨e | ⟨c', x⟩, w1⟩ <;> rw [h1] at h
    · exact .again h (ih _ _ _ _)
    · exact .made h
theorem put_is (V : Env W C X O T) (x : X) (t : Option T) (w : W) : Raised V x t w (putTb V x t w) := by
  cases t <;> simp [Raised, putTb]
section
variable [DecidableEq C]
theorem body_is (V : Env W C X O T) (a : Args C X O T) (w : W) : After V a w (body V a w) := by
  obtain ⟨typ, value, tb⟩ := a
  have go : ∀ tb : Tb T, tb ≠ .other → body V ⟨typ, value, tb⟩ w = match typ with
    | .cls c => let r := normalize V 31 c value tb.given w; restore V r.1.1 r.1.2.1 r.1.2.2 (V.clear r.2)
    | .inst x => match value with
      | .none_ => restore V (V.clsOf x) x (tb.given.or (V.tbOf x w)) (V.clear w)
      | _ => (.typeError valError, w)
    | .other => (.typeError typError, w) := by intro tb h; cases tb <;> first | rfl | exact absurd rfl h
  refine ⟨fun h => by dsimp only at h; subst h; rfl, fun h => ?_⟩
  dsimp only at h
  rw [go tb h]
  refine ⟨fun h => by dsimp only at h; subst h; rfl, fun x h => ?_, fun c h => ?_⟩ <;> dsimp only at h ⊢ <;> subst h
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · cases value <;> first | rfl | exact absurd rfl h
    · subst h; dsimp only; unfold restore; rw [if_pos rfl]; exact put_is V x _ _
  · refine ⟨_, _, _, _, norm_is V 31 c value tb.given w, fun h => ?_, fun h => ⟨fun y w2 h1 => ?_, fun e w2 h1 => ?_⟩⟩ <;> dsimp only <;> unfold restore
    · rw [if_pos h]; exact put_is V _ _ _
    · rw [if_neg h, h1]; exact put_is V _ _ _
    · rw [if_neg h, h1]
theorem throw_is : ThrowIs (W := W) (C := C) (X := X) (O := O) (T := T) throw := by
  intro V n a w
  refine ⟨fun h => by subst h; rfl, fun h => ?_, fun h => ?_, fun h => ⟨fun e w1 h1 => ?_, fun w1 h1 => ?_⟩⟩
  · unfold throw; rw [if_neg (by omega), if_pos h]
  · subst h; exact body_is V a w
  · unfold throw; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), h1]
  · unfold throw; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), h1]; exact body_is V a w1
end

theorem try_det {V : Env W C X O T} {c : C} {val : Val X O} {w w1 w2 : W} {r r'} (h : Try V c val w r w1) (h' : Try V c val w r' w2) : r = r' ∧ w1 = w2 := by
  cases h <;> cases h' <;> (try cases val) <;> simp_all [NotOwn]
theorem norm_det {V : Env W C X O T} {left c val tb w c1 x1 t1 w1 c2 x2 t2 w2} (h : Norm V left c val tb w c1 x1 t1 w1) (h' : Norm V left c val tb w c2 x2 t2 w2) : c1 = c2 ∧ x1 = x2 ∧ t1 = t2 ∧ w1 = w2 := by
  induction h with
  | made h => cases h' with
    | made h' => obtain ⟨a, rfl⟩ := try_det h h'; cases a; exact ⟨rfl, rfl, rfl, rfl⟩
    | again h' _ => cases (try_det h h').1
    | limit h' => cases (try_det h h').1
  | again h _ ih => cases h' with
    | made h' => cases (try_det h h').1
    | again h' h2 => obtain ⟨a, rfl⟩ := try_det h h'; cases a; exact ih h2
  | limit h => cases h' with
    | made h' => cases (try_det h h').1
    | limit h' => obtain ⟨_, rfl⟩ := try_det h h'; exact ⟨rfl, rfl, rfl, rfl⟩
theorem raised_det {V : Env W C X O T} {x : X} {t : Option T} {w : W} {r r' : Out X × W} (h : Raised V x t w r) (h' : Raised V x t w r') : r = r' := by
  refine Prod.ext (h.1.trans h'.1.symm) ?_
  cases t with
  | none => exact (h.2.1 rfl).trans (h'.2.1 rfl).symm
  | some k => exact (h.2.2 k rfl).trans (h'.2.2 k rfl).symm
theorem after_det {V : Env W C X O T} {a : Args C X O T} {w : W} {r r' : Out X × W} (h : After V a w r) (h' : After V a w r') : r = r' := by
  obtain ⟨typ, value, tb⟩ := a
  by_cases ht : tb = .other
  · exact (h.1 ht).trans (h'.1 ht).symm
  · obtain ⟨a1, a2, a3⟩ := h.2 ht
    obtain ⟨b1, b2, b3⟩ := h'.2 ht
    cases typ with
    | other => exact (a1 rfl).trans (b1 rfl).symm
    | inst x =>
      by_cases hv : value = .none_
      · exact raised_det ((a2 x rfl).2 hv) ((b2 x rfl).2 hv)
      · exact ((a2 x rfl).1 hv).trans ((b2 x rfl).1 hv).symm
    | cls c =>
      obtain ⟨c', x, t, w1, n, p, q⟩ := a3 c rfl
      obtain ⟨c2, x2, t2, w2, n', p', q'⟩ := b3 c rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := norm_det n n'
      by_cases hc : c' = V.clsOf x
      · exact raised_det (p hc) (p' hc)
      · rcases hy : V.create c' (.exn x) (V.clear w1) with ⟨e | y, w3⟩
        · exact ((q hc).2 e w3 hy).trans ((q' hc).2 e w3 hy).symm
        · exact raised_det ((q hc).1 y w3 hy) ((q' hc).1 y w3 hy)
/-- The law leaves nothing open. -/
theorem throw_det {f g : ThrowF W C X O T} (hf : ThrowIs f) (hg : ThrowIs g) : f = g := by
  funext V n a w
  obtain ⟨a1, a2, a3, a4⟩ := hf V n a w
  obtain ⟨b1, b2, b3, b4⟩ := hg V n a w
  by_cases h0 : n = 0
  · rw [a1 h0, b1 h0]
  · by_cases h3 : 3 < n
    · rw [a2 h3, b2 h3]
    · by_cases h1 : n = 1
      · exact after_det (a3 h1) (b3 h1)
      · have h2 : n = 2 ∨ n = 3 := by omega
        rcases hw : V.warn w with ⟨_ | e, w1⟩
        · exact after_det ((a4 h2).2 w1 hw) ((b4 h2).2 w1 hw)
        · rw [(a4 h2).1 e w1 hw, (b4 h2).1 e w1 hw]
/-- The entry -/
def Throw : Prop := ∀ (W C X O T : Type) [DecidableEq C], ThrowIs (W := W) (C := C) (X := X) (O := O) (T := T) throw ∧ ∀ f g : ThrowF W C X O T, ThrowIs f → ThrowIs g → f = g
theorem throw_proven : Throw := fun _ _ _ _ _ _ => ⟨throw_is, fun _ _ => throw_det⟩

/-! ## Wrong functions: the world is the log of the calls -/

/-- The exception `x` has the class `x % 10`. A call of class 7 raises 73, of the class 3; one of class 8 gives an exception of class 4. 21 has the traceback 50, 73 has none. Class 9 raises 79, of its own class, whenever it is asked. -/
def V0 : Env (List String) Nat Nat Nat Nat :=
  ⟨fun w => (none, w ++ ["warn"]), fun x => x % 10, fun x c w => (if c = 9 then .error 79 else .ok (x % 10 = c), w ++ [s!"sub {c}"]),
   fun c _ w => (if c = 7 then .error 73 else if c = 9 then .error 79 else if c = 8 then .ok 104 else .ok (100 + c), w ++ [s!"create {c}"]),
   fun x _ => if x = 21 then some 50 else none, fun x t w => w ++ [s!"tb {x} {t}"], fun w => (205, w), fun w => w ++ ["clear"]⟩
abbrev F0 := ThrowF (List String) Nat Nat Nat Nat
theorem wrong_of {f : F0} (n : Nat) (a : Args Nat Nat Nat Nat) (h : f V0 n a [] ≠ throw V0 n a []) : ¬ThrowIs f := fun hf => h (by rw [throw_det hf throw_is])
/-- The future is let go before the exception is made. -/
def wEarly : F0 := fun V n a w => match a.typ, a.tb with | .cls _, .none_ => if n = 1 then throw { V with clear := id } n a (V.clear w) else throw V n a w | _, _ => throw V n a w
/-- It is let go after a TypeError too. -/
def wAlways : F0 := fun V n a w => match throw V n a w with | (.typeError m, w) => (.typeError m, V.clear w) | r => r
/-- It is kept. -/
def wKeep : F0 := fun V => throw { V with clear := id }
/-- One argument warns too. -/
def wWarn : F0 := fun V n a w => if n = 1 then throw V 2 a w else throw V n a w
/-- An exception loses the traceback that it has. -/
def wTb : F0 := fun V => throw { V with tbOf := fun _ _ => none }
/-- The value given with an exception is not looked at. -/
def wValue : F0 := fun V n a w => match a.typ with | .inst _ => throw V n { a with value := .none_ } w | _ => throw V n a w
/-- A value that is an exception of the class is an argument for a new one. -/
def wNew : F0 := fun V => throw { V with isSub := fun _ _ w => (.ok false, w) }
/-- The first argument is looked at before the traceback. -/
def wOrder : F0 := fun V n a w => match a.typ, a.tb with | .other, .other => throw V n { a with tb := .none_ } w | _, _ => throw V n a w
/-- An exception on the way does not get the traceback of the arguments. -/
def wFailed : F0 := fun V n a w => match a.typ, a.tb with | .cls c, .tb _ => (match V.create c a.value w with | (.error _, _) => throw V n { a with tb := .none_ } w | _ => throw V n a w) | _, _ => throw V n a w
/-- An exception of another class goes out as it is. -/
def wOnce : F0 := fun V n a w => match a.typ with | .cls c => let r := normalize V 31 c a.value a.tb.given w; putTb V r.1.2.1 r.1.2.2 (V.clear r.2) | _ => throw V n a w
/-- An exception on the way goes out as it is; there is no RecursionError. -/
def wLimit : F0 := fun V => throw { V with recErr := fun w => (79, w) }
def ThrowWrong : Prop := ¬ThrowIs wEarly ∧ ¬ThrowIs wAlways ∧ ¬ThrowIs wKeep ∧ ¬ThrowIs wWarn ∧ ¬ThrowIs wTb ∧ ¬ThrowIs wValue ∧ ¬ThrowIs wNew ∧ ¬ThrowIs wOrder ∧ ¬ThrowIs wFailed ∧ ¬ThrowIs wOnce ∧ ¬ThrowIs wLimit
theorem throwWrong_proven : ThrowWrong :=
  ⟨wrong_of 1 ⟨.cls 3, .none_, .none_⟩ (by decide +kernel), wrong_of 1 ⟨.other, .none_, .none_⟩ (by decide +kernel), wrong_of 1 ⟨.inst 2, .none_, .none_⟩ (by decide +kernel), wrong_of 1 ⟨.inst 2, .none_, .none_⟩ (by decide +kernel),
   wrong_of 1 ⟨.inst 21, .none_, .none_⟩ (by decide +kernel), wrong_of 2 ⟨.inst 2, .obj 9, .none_⟩ (by decide +kernel), wrong_of 2 ⟨.cls 1, .exn 1, .none_⟩ (by decide +kernel), wrong_of 3 ⟨.other, .none_, .other⟩ (by decide +kernel),
   wrong_of 3 ⟨.cls 7, .none_, .tb 60⟩ (by decide +kernel), wrong_of 1 ⟨.cls 8, .none_, .none_⟩ (by decide +kernel), wrong_of 1 ⟨.cls 9, .none_, .none_⟩ (by decide +kernel)⟩

end PyLean.AsyncioFut.CThrow
