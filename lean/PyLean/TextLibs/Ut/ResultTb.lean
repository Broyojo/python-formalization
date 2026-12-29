import PyLean.TextLibs.Ut.Result

/-! Lib/unittest/result.py: the text of an exception, and what is taken out of its tracebacks (:185-259), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _exc_info_to_string (:185-208) -/
def fewX (n : Nat) : X := valueX (cs "not enough values to unpack (expected 3, got " ++ (Bd.num n ++ cs ")"))
/-- A tuple, a list and a dict say how many they have. -/
def manyX (v : V) (n : Nat) : X := valueX (cs "too many values to unpack (expected 3" ++ ((match v with | .dict (.cons (.meth _) _) => [] | .cons _ _ | .dict _ => cs ", got " ++ Bd.num n | _ => []) ++ cs ")"))
def unpackX (v : V) : X := typeX (cs "cannot unpack non-iterable " ++ (typeName v ++ cs " object"))
/-- `a, b, c = l` for the members l of v -/
def three (v : V) (l : List V) : M (V × V × V) := match l with | [a, b, c] => return (a, b, c) | l => raise (if l.length < 3 then fewX l.length else manyX v l.length)
def unpack3 (v : V) : M (V × V × V) := match itemsU v with
  | some l => three v l
  | none => if plain v = true then raise (unpackX v) else do three v (← listU (← call "iter" [v]))
def Three {β : Type} (v : V) (l : List V) (s : S) (y : R β) (K : V → V → V → Prop) : Prop := (∀ a b c, l = [a, b, c] → K a b c) ∧ (l.length < 3 → y = (.error (fewX l.length), s)) ∧ (3 < l.length → y = (.error (manyX v l.length), s))
theorem three_iff {β : Type} {v l s w} {y : R β} {K} {k : V × V × V → S → R β} (h : ∀ a b c, K a b c ↔ y = k (a, b, c) s) : Three v l s y K ↔ y = Then (three v l w s) k := by
  unfold Three
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · exact ⟨fun l => l.2.1 (by decide), fun l => ⟨fun _ _ _ q => (by cases q), fun _ => l, fun q => by cases q⟩⟩
  · exact ⟨fun l => l.2.1 (by simp), fun l => ⟨fun _ _ _ q => (by cases q), fun _ => l, fun q => by simp at q⟩⟩
  · exact ⟨fun l => l.2.1 (by simp), fun l => ⟨fun _ _ _ q => (by cases q), fun _ => l, fun q => by simp at q⟩⟩
  · exact ⟨fun l => (h _ _ _).1 (l.1 _ _ _ rfl), fun l => ⟨fun _ _ _ q => (by cases q; exact (h _ _ _).2 l), fun q => (by simp at q), fun q => by simp at q⟩⟩
  · have e : three v (a :: b :: c :: d :: l) w s = (.error (manyX v (a :: b :: c :: d :: l).length), s) := by
      show (raise (if (a :: b :: c :: d :: l).length < 3 then _ else _) : M _) w s = _
      rw [if_neg (by simp)]; rfl
    rw [e]; exact ⟨fun l => l.2.2 (by simp), fun l => ⟨fun _ _ _ q => (by cases q), fun q => (by simp at q; omega), fun _ => l⟩⟩
def Unpack3 {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → V → V → S → Prop) : Prop := (∀ l, itemsU v = some l → Three v l s y fun a b c => K a b c s) ∧ (itemsU v = none → (plain v = true → y = (.error (unpackX v), s)) ∧ (¬plain v = true → On (w.ask "iter" [v] s) y fun l s => IsList l s y fun l => Three v l s y fun a b c => K a b c s))
theorem unpack3_iff {β : Type} {v w s} {y : R β} {K} {k : V × V × V → S → R β} (h : ∀ a b c s, K a b c s ↔ y = k (a, b, c) s) : Unpack3 v w s y K ↔ y = Then (unpack3 v w s) k := by
  unfold Unpack3 unpack3; rw [opt_iff]; cases itemsU v with
  | some l => exact three_iff fun _ _ _ => h _ _ _ _
  | none => dsimp only; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_; simp only [bind_run, then_then]; exact on_iff fun _ _ => list_iff fun _ => three_iff fun _ _ _ => h _ _ _ _
/-- The members of l, all texts -/
def textsM' : List V → M (List T) | [] => return [] | v :: l => do let t ← text v; return t :: (← textsM' l)
def AreTexts {β : Type} (s : S) (y : R β) : List V → (List T → Prop) → Prop | [], K => K [] | v :: l, K => IsText v s y fun t => AreTexts s y l fun r => K (t :: r)
theorem areTexts_iff {β : Type} {s w} {y : R β} : ∀ {l K} {k : List T → S → R β}, (∀ v, K v ↔ y = k v s) → (AreTexts s y l K ↔ y = Then (textsM' l w s) k)
  | [], _, _, h => h _
  | v :: l, _, _, h => by unfold AreTexts textsM'; simp only [bind_run, then_then, pure_run, then_ok]; exact isText_iff fun _ => areTexts_iff fun _ => h _
/-- What is written behind the traceback for a text t of a stream: nothing for none -/
def section_ (line : String) (t : T) : T := if t = [] then [] else cs line ++ ended t
def Section (line : String) (t r : T) : Prop := (t = [] → r = []) ∧ (¬t = [] → ∀ e, Ended t e → r = cs line ++ e)
theorem section_iff {l t r} : Section l t r ↔ r = section_ l t := by
  unfold Section section_; rw [one_iff fun _ => ended_iff]; split
  · next h => exact ⟨fun l => l.1 h, fun l => ⟨fun _ => l, fun q => absurd h q⟩⟩
  · next h => exact ⟨fun l => l.2 h, fun l => ⟨fun q => absurd q h, fun _ => l⟩⟩
def canColor : M V := do match ← attr (cs "self.stream") with | some f => call "can_colorize" [] [(cs "file", f)] | none => return .bool false
def excInfoToString (c : T) (err test : V) : M V := do
  let (e, v, tb) ← unpack3 err
  let tb ← call "self._clean_tracebacks" [e, v, tb, test]
  let l ← sf c "tb_locals"
  let x ← call "traceback.TracebackException" [e, v, tb] [(cs "capture_locals", l), (cs "compact", .bool true)]
  let color ← canColor
  let f ← callV (← readP x "format") [] [(cs "colorize", color)]
  let lines ← iterM f
  if (← truthM (← sf c "buffer")) = true then do
    let o ← getvalue "stdout"
    let e ← getvalue "stderr"
    let t ← textsM' lines
    return .str (t.flatten ++ (section_ outLine o ++ section_ errLine e))
  else do let t ← textsM' lines; return .str t.flatten
def ExcInfoAt (c : T) (err test : V) (w : World) (s : S) (y : R V) : Prop := Unpack3 err w s y fun e v tb s => On (w.ask "self._clean_tracebacks" [e, v, tb, test] s) y fun tb s => Self s c "tb_locals" y fun l => On (w.ask "traceback.TracebackException" [e, v, tb] s [(cs "capture_locals", l), (cs "compact", .bool true)]) y fun x s =>
  let Go (color : V) (s : S) : Prop := ReadP x "format" w s y fun f s => Called f [] [(cs "colorize", color)] w s y fun f s => Iter f w s y fun lines s => Self s c "buffer" y fun b => Truth b w s y fun b s =>
    (b = true → Getvalue "stdout" w s y fun o s => Getvalue "stderr" w s y fun e s => AreTexts s y lines fun t => ∀ p, Section outLine o p → ∀ q, Section errLine e q → y = (.ok (.str (t.flatten ++ (p ++ q))), s)) ∧ (¬b = true → AreTexts s y lines fun t => y = (.ok (.str t.flatten), s))
  (∀ f, s.attrs (cs "self.stream") = some f → On (w.ask "can_colorize" [] s [(cs "file", f)]) y Go) ∧ (s.attrs (cs "self.stream") = none → Go (.bool false) s)
theorem canColor_iff {β : Type} {w s} {y : R β} {K : V → S → Prop} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ((∀ f, s.attrs (cs "self.stream") = some f → On (w.ask "can_colorize" [] s [(cs "file", f)]) y K) ∧ (s.attrs (cs "self.stream") = none → K (.bool false) s)) ↔ y = Then (canColor w s) k := by
  unfold canColor; rw [opt_iff, bind_run, then_then, attr_run, then_ok]; cases s.attrs (cs "self.stream") with
  | some f => exact on_iff h
  | none => exact h _ _
theorem excInfo_iff {c e t w s y} : ExcInfoAt c e t w s y ↔ y = excInfoToString c e t w s := by
  unfold ExcInfoAt excInfoToString; simp only [bind_run, ite_run, pure_run]
  refine unpack3_iff fun _ _ _ _ => on_iff fun _ _ => self_iff fun _ => on_iff fun _ _ => canColor_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => iter_iff fun _ _ => self_iff fun _ => truth_iff fun _ _ => if_iff ?_ (areTexts_iff fun _ => Iff.rfl)
  exact getvalue_iff fun _ _ => getvalue_iff fun _ _ => areTexts_iff fun _ => (one_iff fun _ => section_iff).trans (one_iff fun _ => section_iff)

/-! ### _clean_tracebacks (:210-236) -/
/-- Where the function is: at the next exception of the list, or at the levels of the traceback of one -/
inductive Cl | next | skip (type value tb : V)
  deriving DecidableEq
/-- The place, the exceptions that wait, those that were seen, and the first traceback, none before it is there -/
abbrev Cs := Cl × List (V × V × V) × List V × Option V
/-- c, one of the two behind an exception: it waits when it is one and was not seen before. -/
def queue (c : V) (l : List (V × V × V)) (seen : List V) : M (List (V × V × V) × List V) :=
  if c ≠ .none ∧ c ∉ seen then do let t ← call "type" [c]; let b ← readP c "__traceback__"; return (l ++ [(t, c, b)], seen ++ [c]) else return (l, seen)
def Queue {β : Type} (c : V) (l : List (V × V × V)) (seen : List V) (w : World) (s : S) (y : R β) (K : List (V × V × V) → List V → S → Prop) : Prop :=
  (c ≠ .none ∧ c ∉ seen → On (w.ask "type" [c] s) y fun t s => ReadP c "__traceback__" w s y fun b s => K (l ++ [(t, c, b)]) (seen ++ [c]) s) ∧ (¬(c ≠ .none ∧ c ∉ seen) → K l seen s)
theorem queue_iff {β : Type} {c l seen w s} {y : R β} {K} {k : List (V × V × V) × List V → S → R β} (h : ∀ a b s, K a b s ↔ y = k (a, b) s) : Queue c l seen w s y K ↔ y = Then (queue c l seen w s) k := by
  unfold Queue queue; simp only [ite_run, then_ite, bind_run, then_then, pure_run, then_ok]; exact if_iff (on_iff fun _ _ => readP_iff fun _ _ => h _ _ _) (h _ _ _)
/-- `while tb and self._is_relevant_tb_level(tb)`: is this level one of the runner? -/
def ofRunner (tb : V) : M Bool := do if (← truthM tb) = true then do truthM (← call "self._is_relevant_tb_level" [tb]) else return false
def OfRunner {β : Type} (tb : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Truth tb w s y fun b s => (b = true → On (w.ask "self._is_relevant_tb_level" [tb] s) y fun r s => Truth r w s y K) ∧ (¬b = true → K false s)
theorem ofRunner_iff {β : Type} {tb w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ a s, K a s ↔ y = k a s) : OfRunner tb w s y K ↔ y = Then (ofRunner tb w s) k := by
  unfold OfRunner ofRunner; simp only [ite_run, then_ite, bind_run, then_then, pure_run, then_ok]; exact truth_iff fun _ _ => if_iff (on_iff fun _ _ => truth_iff h) (h _ _)
/-- `for c in (value.__cause__, value.__context__)` -/
def behind (v : V) (l : List (V × V × V)) (seen : List V) : M (List (V × V × V) × List V) :=
  if v = .none then return (l, seen) else do
    let a ← readP v "__cause__"; let b ← readP v "__context__"
    let (l, seen) ← queue a l seen
    queue b l seen
def Behind {β : Type} (v : V) (l : List (V × V × V)) (seen : List V) (w : World) (s : S) (y : R β) (K : List (V × V × V) → List V → S → Prop) : Prop := (v = .none → K l seen s) ∧
  (¬v = .none → ReadP v "__cause__" w s y fun a s => ReadP v "__context__" w s y fun b s => Queue a l seen w s y fun l seen s => Queue b l seen w s y K)
theorem behind_iff {β : Type} {v l seen w s} {y : R β} {K} {k : List (V × V × V) × List V → S → R β} (h : ∀ a b s, K a b s ↔ y = k (a, b) s) : Behind v l seen w s y K ↔ y = Then (behind v l seen w s) k := by
  unfold Behind behind; simp only [ite_run, then_ite, bind_run, then_then, pure_run, then_ok]; exact if_iff (h _ _ _) (readP_iff fun _ _ => readP_iff fun _ _ => queue_iff fun _ _ _ => queue_iff h)
/-- The end of a turn (:225-235): the first traceback is the answer, each other is put on its exception. -/
def turnEnd (v tb : V) (l : List (V × V × V)) (seen : List V) (ret : Option V) : M (Cs ⊕ V) := do
  match ret with
  | none => do let (l, seen) ← behind v l seen; return .inl (.next, l, seen, some tb)
  | some r => do let _ ← setV v "__traceback__" tb; let (l, seen) ← behind v l seen; return .inl (.next, l, seen, some r)
def TurnEnd (v tb : V) (l : List (V × V × V)) (seen : List V) (ret : Option V) (w : World) (y : R (Cs ⊕ V)) (s : S) : Prop :=
  (∀ r, ret = some r → Put v "__traceback__" tb w s y fun s => Behind v l seen w s y fun l seen s => y = (.ok (.inl (.next, l, seen, some r)), s)) ∧ (ret = none → Behind v l seen w s y fun l seen s => y = (.ok (.inl (.next, l, seen, some tb)), s))
theorem turnEnd_iff {v tb l seen r w y s} : TurnEnd v tb l seen r w y s ↔ y = turnEnd v tb l seen r w s := by
  unfold TurnEnd turnEnd; rw [opt_iff]; cases r with
  | none => dsimp only; rw [bind_run]; exact behind_iff fun _ _ _ => Iff.rfl
  | some r => dsimp only; simp only [bind_run]; exact put_iff fun _ _ => behind_iff fun _ _ _ => Iff.rfl
def tbStep (test : V) : Cs → M (Cs ⊕ V)
  | (.next, l, seen, ret) => match l.getLast? with
    | none => return .inr (dflt ret .none)
    | some (t, v, tb) => return .inl (.skip t v tb, l.dropLast, seen, ret)
  | (.skip t v tb, l, seen, ret) => do
    if (← ofRunner tb) = true then do let n ← readP tb "tb_next"; return .inl (.skip t v n, l, seen, ret)
    else do
      if t = (← readP test "failureException") then do let _ ← call "self._remove_unittest_tb_frames" [tb]; turnEnd v tb l seen ret
      else turnEnd v tb l seen ret
/-- One turn of the while loops. The last exception of the list is taken first. -/
def TbStepAt (test : V) (w : World) (c : Cs) (s : S) (y : R (Cs ⊕ V)) : Prop :=
  let l := c.2.1; let seen := c.2.2.1; let ret := c.2.2.2
  (c.1 = .next → (l = [] → y = (.ok (.inr (dflt ret .none)), s)) ∧ ∀ i x, l = i ++ [x] → y = (.ok (.inl (.skip x.1 x.2.1 x.2.2, i, seen, ret)), s)) ∧
  ∀ t v tb, c.1 = .skip t v tb → OfRunner tb w s y fun b s => (b = true → ReadP tb "tb_next" w s y fun n s => y = (.ok (.inl (.skip t v n, l, seen, ret)), s)) ∧
    (¬b = true → ReadP test "failureException" w s y fun f s => (t = f → On (w.ask "self._remove_unittest_tb_frames" [tb] s) y fun _ s => TurnEnd v tb l seen ret w y s) ∧ (¬t = f → TurnEnd v tb l seen ret w y s))
theorem tbStep_iff {test} : ∀ w c s y, TbStepAt test w c s y ↔ y = tbStep test c w s := by
  rintro w ⟨h, l, seen, ret⟩ s y
  unfold TbStepAt; dsimp only
  cases h with
  | next =>
    simp only [forall_const, reduceCtorEq, false_implies, implies_true, and_true]
    rw [last_cases (l := l) (B := fun i x => y = (.ok (.inl (.skip x.1 x.2.1 x.2.2, i, seen, ret)), s))]
    unfold tbStep; dsimp only; cases l.getLast? <;> exact Iff.rfl
  | skip t v tb =>
    simp only [Cl.skip.injEq, and_imp, reduceCtorEq, false_implies, true_and]
    refine Iff.trans ⟨fun k => k t v tb rfl rfl rfl, fun k => by rintro _ _ _ rfl rfl rfl; exact k⟩ ?_
    unfold tbStep; dsimp only; simp only [bind_run, ite_run]
    exact ofRunner_iff fun _ _ => if_iff (readP_iff fun _ _ => Iff.rfl) (readP_iff fun _ _ => if_iff (on_iff fun _ _ => turnEnd_iff) turnEnd_iff)
def tbFrom (e v tb : V) : Cs := (.next, [(e, v, tb)], [v], none)

/-! ### _is_relevant_tb_level, _remove_unittest_tb_frames, __repr__ (:238-259) -/
/-- The names in g: the keys of a dict, or the members of a list or a tuple; a text has none, and an object is asked. -/
def namesIn (g : V) : Option (List V) := match g with | .str _ => none | g => itemsU g
def NamesIn (g : V) (l : List V) : Prop := (∀ t, g ≠ .str t) ∧ itemsU g = some l
theorem namesIn_iff {g l} : NamesIn g l ↔ namesIn g = some l := by
  unfold NamesIn namesIn; cases g <;> simp
/-- The search for '__unittest' stops at this text, and at an object. -/
def stopsU (v : V) : Bool := decide (v = st "__unittest") || asked v
/-- `'__unittest' in g` -/
def marked' (g : V) : M V := match namesIn g with
  | some l => match l.find? stopsU with | some v => if v = st "__unittest" then return .bool true else do return .bool (← truthM (← call "in" [st "__unittest", g])) | none => return .bool false
  | none => do return .bool (← inM (st "__unittest") g)
def isRelevant (tb : V) : M V := do marked' (← readP (← readP tb "tb_frame") "f_globals")
def IsRelevantAt (tb : V) (w : World) (s : S) (y : R V) : Prop := ReadP tb "tb_frame" w s y fun f s => ReadP f "f_globals" w s y fun g s =>
  (∀ l, NamesIn g l → FirstIn stopsU l (fun v => (v = st "__unittest" → y = (.ok (.bool true), s)) ∧ (¬v = st "__unittest" → AskIn (st "__unittest") g w s y fun b s => y = (.ok (.bool b), s))) (y = (.ok (.bool false), s))) ∧ ((¬∃ l, NamesIn g l) → InAt (st "__unittest") g w s y fun b s => y = (.ok (.bool b), s))
theorem isRelevant_iff {tb w s y} : IsRelevantAt tb w s y ↔ y = isRelevant tb w s := by
  unfold IsRelevantAt isRelevant; simp only [bind_run]
  refine readP_iff fun _ _ => readP_iff fun g s => ?_
  unfold marked'; simp only [namesIn_iff]
  cases namesIn g with
  | none => exact ⟨fun l => (in_iff fun _ _ => Iff.rfl).1 (l.2 fun ⟨_, q⟩ => by cases q), fun l => ⟨fun _ q => (by cases q), fun _ => (in_iff fun _ _ => Iff.rfl).2 l⟩⟩
  | some m =>
    refine Iff.trans ⟨fun l => l.1 m rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => absurd ⟨m, rfl⟩ q⟩⟩ ?_
    rw [firstIn_iff]; dsimp only; cases m.find? stopsU with
    | none => exact Iff.rfl
    | some v => dsimp only; rw [ite_run]; refine if_iff Iff.rfl ?_; simp only [bind_run]; exact on_iff fun _ _ => truth_iff fun _ _ => Iff.rfl
/-- One turn of `while tb and not self._is_relevant_tb_level(tb): prev = tb; tb = tb.tb_next`, with the end; the state is (prev, tb). -/
def cutStep : V × V → M (V × V ⊕ V)
  | (prev, tb) => do
    if (← (do if (← truthM tb) = true then do return !(← truthM (← call "self._is_relevant_tb_level" [tb])) else return false : M Bool)) = true then do let n ← readP tb "tb_next"; return .inl (tb, n)
    else if prev ≠ .none then do let _ ← setV prev "tb_next" .none; return .inr .none else return .inr .none
def CutStepAt (w : World) (c : V × V) (s : S) (y : R (V × V ⊕ V)) : Prop :=
  let End (s : S) : Prop := (c.1 ≠ .none → Put c.1 "tb_next" .none w s y fun s => y = (.ok (.inr .none), s)) ∧ (¬c.1 ≠ .none → y = (.ok (.inr .none), s))
  Truth c.2 w s y fun b s => (b = true → On (w.ask "self._is_relevant_tb_level" [c.2] s) y fun r s => Truth r w s y fun r s => ((!r) = true → ReadP c.2 "tb_next" w s y fun n s => y = (.ok (.inl (c.2, n)), s)) ∧ (¬(!r) = true → End s)) ∧ (¬b = true → End s)
theorem cutStep_iff : ∀ w c s y, CutStepAt w c s y ↔ y = cutStep c w s := by
  rintro w ⟨prev, tb⟩ s y
  have fin : ∀ s, ((prev ≠ .none → Put prev "tb_next" .none w s y fun s => y = (.ok (.inr .none), s)) ∧ (¬prev ≠ .none → y = (.ok (.inr .none), s))) ↔ y = (if prev ≠ .none then do let _ ← setV prev "tb_next" .none; return .inr .none else return .inr .none : M (V × V ⊕ V)) w s := fun s => by
    rw [ite_run]; exact if_iff (by rw [bind_run]; exact put_iff fun _ _ => Iff.rfl) Iff.rfl
  unfold CutStepAt cutStep; dsimp only; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  refine truth_iff fun _ _ => if_iff (on_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => Iff.rfl) ((fin _).trans ?_)) ((fin _).trans ?_) <;> simp only [bind_run, ite_run, pure_run, Bool.false_eq_true, if_false]
def intX (v : V) : X := typeX (cs "format argument 2: %i requires a real number, not " ++ typeName v)
/-- `'%i' % v` for the second argument: an int, a bool; None and texts are errors. -/
def intText (v : V) : M T := match numOf v with | some i => numT i | none => if plain v = true then raise (intX v) else raise badShape
def IntText {β : Type} (v : V) (s : S) (y : R β) (K : T → Prop) : Prop := (∀ i, numOf v = some i → IsNumT i s y K) ∧ (numOf v = none → (plain v = true → y = (.error (intX v), s)) ∧ (¬plain v = true → y = (.error badShape, s)))
theorem intText_iff {β : Type} {v s w} {y : R β} {K} {k : T → S → R β} (h : ∀ t, K t ↔ y = k t s) : IntText v s y K ↔ y = Then (intText v w s) k := by
  unfold IntText intText; rw [opt_iff]; cases numOf v with
  | some i => exact isNumT_iff h
  | none => dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl Iff.rfl
def resultRepr (c : T) : M V := do
  let n ← call "util.strclass" [.meth c]
  let r ← sf c "testsRun"
  let e ← lenM (← sf c "errors")
  let f ← lenM (← sf c "failures")
  let n ← strM n
  let r ← intText r; let e ← numT e; let f ← numT f
  return .str (cs "<" ++ (n ++ (cs " run=" ++ (r ++ (cs " errors=" ++ (e ++ (cs " failures=" ++ (f ++ cs ">"))))))))
def ResultReprAt (c : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "util.strclass" [.meth c] s) y fun n s => Self s c "testsRun" y fun r => Self s c "errors" y fun e => Len e w s y fun e s => Self s c "failures" y fun f => Len f w s y fun f s =>
  Str n w s y fun n s => IntText r s y fun r => IsNumT e s y fun e => IsNumT f s y fun f => y = (.ok (.str (cs "<" ++ (n ++ (cs " run=" ++ (r ++ (cs " errors=" ++ (e ++ (cs " failures=" ++ (f ++ cs ">"))))))))), s)
theorem resultRepr_iff {c w s y} : ResultReprAt c w s y ↔ y = resultRepr c w s := by
  unfold ResultReprAt resultRepr; simp only [bind_run]
  exact on_iff fun _ _ => self_iff fun _ => self_iff fun _ => len_iff fun _ _ => self_iff fun _ => len_iff fun _ _ => str_iff fun _ _ => intText_iff fun _ => isNumT_iff fun _ => isNumT_iff fun _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut
