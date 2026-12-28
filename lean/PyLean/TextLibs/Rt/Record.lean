import PyLean.TextLibs.Rt.Log2

/-! `Formatter.format`, Lib/logging/__init__.py, and `SocketHandler.makePickle`, Lib/logging/handlers.py, on actual values -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-! ### `Formatter.format` -/

/-- The methods that `format` calls, and that a subclass can override: `msg` is the text of `getMessage()`, `uses` what `usesTime()` gives, `time d` the text of `formatTime(record, d)`, `body m t` that of `formatMessage(record)` for a record with the message `m` and the time `t`, `exc v` that of `formatException(v)`. -/
structure Methods where
  msg : T
  uses : Bool
  time : V → T
  body : T → Option V → T
  exc : V → T
def bodyM (m : Methods) (k : Nat) : Mv V := fun s => match s.heap k "message" with
  | some (.str t) => (.ok (.str (m.body t (s.heap k "asctime"))), s)
  | _ => (.error (.exc "unmodelled" []), s)
@[rrun] theorem bodyM_run (m : Methods) (k : Nat) (s : St) : bodyM m k s = match s.heap k "message" with
  | some (.str t) => (.ok (.str (m.body t (s.heap k "asctime"))), s)
  | _ => (.error (.exc "unmodelled" []), s) := rfl
def fmtT (m : Methods) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.getMessage()", [_] => some (pure (.str m.msg))
  | "_.usesTime()", [_] => some (pure (.bool m.uses))
  | "_.formatTime(_, _)", [_, _, d] => some (pure (.str (m.time d)))
  | "_.formatMessage(_)", [_, .obj k] => some (bodyM m k)
  | "_.formatException(_)", [_, v] => some (pure (.str (m.exc v)))
  | "_.formatStack(_)", [_, v] => some (pure v)
  | _, _ => none
rtable fmtT
abbrev Wr (m : Methods) : World St V := vW (also (fmtT m) base) cmps
/-- `b` on lines of its own behind `a`: a line end comes between if `a` does not end with one, also for an empty `a`. -/
def Below (a b r : T) : Prop := ((∃ y, a = y ++ [10]) ∧ r = a ++ b) ∨ ((¬∃ y, a = y ++ [10]) ∧ r = a ++ 10 :: b)
/-- `b` behind `a` as in `Below`, or nothing for an empty `b` -/
def Under (a b r : T) : Prop := if b = [] then r = a else Below a b r
def textOf : V → T | .str t => t | _ => []
/-- `format(record)`: the text of `formatMessage` for the record whose `message` is now the message and, if the format uses the time, whose `asctime` is now the time; below it the text of the exception, if there is one that is not empty: the one in `exc_text`, or, if that is None or empty and `exc_info` is true, that of `formatException`, which then stays in `exc_text`; below that `stack_info` if it is a text that is not empty. No other attribute changes. `exc_text` and `stack_info` are None or a text; `formatStack` gives its argument, as that of the class does. -/
def FormatLaw (f : Methods → V × V → Mv V) : Prop := ∀ (m : Methods) (s : St) (j k : Nat) (d i e st : V), s.heap j "datefmt" = some d → s.heap k "exc_info" = some i → s.heap k "exc_text" = some e → s.heap k "stack_info" = some st →
  (∀ q, i ≠ .obj q) → (e = .none ∨ ∃ t, e = .str t) → (st = .none ∨ ∃ t, st = .str t) → j ≠ k →
  let time := if m.uses = true then some (.str (m.time d)) else s.heap k "asctime"
  let x := if textOf e = [] ∧ truthV i = true then m.exc i else textOf e
  ∃ a r h, Under (m.body m.msg time) x a ∧ Under a (textOf st) r ∧ see (f m (.obj j, .obj k) s) = (.ok (.str r), h) ∧
    h k "message" = some (.str m.msg) ∧ h k "asctime" = time ∧ h k "exc_text" = (if textOf e = [] ∧ truthV i = true then some (.str (m.exc i)) else some e) ∧
    ∀ q n, (q ≠ k ∨ n ≠ "message" ∧ n ≠ "asctime" ∧ n ≠ "exc_text") → h q n = s.heap q n
def FormatReal : Prop := FormatLaw fun m => Lg.format (Wr m)
def ended (a : T) : T := if (a.drop (bound a.length (-1)) == [10]) = true then a else a ++ [10]
theorem ended_below (a b : T) : Below a b (ended a ++ b) := by
  unfold ended Below
  by_cases h : ∃ y, a = y ++ [10]
  · rw [if_pos ((last_line a).2 h)]; exact .inl ⟨h, rfl⟩
  · rw [if_neg (fun h' => h ((last_line a).1 h'))]; exact .inr ⟨h, by simp⟩
theorem endLine_run (m : Methods) (a : T) (s : St) : Lg.endLine (Wr m) (.str a) s = (.ok (.str (ended a)), s) := by
  have c1 : (cs "\n" : T) = [10] := rfl
  unfold Lg.endLine; run [c1]
  unfold ended
  by_cases h : (a.drop (bound a.length (-1)) == [10]) = true
  · simp [bne, h]
  · have h : (a.drop (bound a.length (-1)) == [10]) = false := by simpa using h
    simp [bne, h]
def par (a b : T) : T := if b = [] then a else ended a ++ b
theorem par_under (a b : T) : Under a b (par a b) := by unfold Under par; split; rfl; exact ended_below a b
theorem par_nil (a : T) : par a [] = a := rfl
theorem par_cons (a : T) (c : Nat) (b : T) : par a (c :: b) = ended a ++ c :: b := rfl
def afterF (m : Methods) (k : Nat) (d i e : V) (h : Heap) : Heap :=
  let h := h.set k "message" (.str m.msg)
  let h := if m.uses = true then h.set k "asctime" (.str (m.time d)) else h
  if textOf e = [] ∧ truthV i = true then h.set k "exc_text" (.str (m.exc i)) else h
theorem truth_val (i : V) (hi : ∀ q, i ≠ .obj q) (s : St) : truthM i s = (.ok (truthV i), s) := by cases i <;> first | rfl | exact absurd rfl (hi _)
set_option maxHeartbeats 4000000 in
theorem format_run (m : Methods) (s : St) (j k : Nat) (d i e st : V) (h1 : s.heap j "datefmt" = some d) (h2 : s.heap k "exc_info" = some i) (h3 : s.heap k "exc_text" = some e) (h4 : s.heap k "stack_info" = some st)
    (hi : ∀ q, i ≠ .obj q) (he : e = .none ∨ ∃ t, e = .str t) (hs : st = .none ∨ ∃ t, st = .str t) (hj : j ≠ k) :
    see (Lg.format (Wr m) (.obj j, .obj k) s) = (.ok (.str (par (par (m.body m.msg (if m.uses = true then some (.str (m.time d)) else s.heap k "asctime")) (if textOf e = [] ∧ truthV i = true then m.exc i else textOf e)) (textOf st))), afterF m k d i e s.heap) := by
  have ht := truth_val i hi
  unfold Lg.format afterF
  rcases hs with rfl | ⟨t, rfl⟩ <;> try cases t
  all_goals cases hu : m.uses <;> cases hti : truthV i <;> rcases he with rfl | ⟨t, rfl⟩ <;> try cases t
  all_goals cases hx : m.exc i
  all_goals
    run [hu, hti, ht, h1, h2, h3, h4, hx, textOf, endLine_run, List.isEmpty_nil, List.isEmpty_cons, par_nil, par_cons, List.nil_append, see, hj]
end PyLean.TextLibs.Rt
