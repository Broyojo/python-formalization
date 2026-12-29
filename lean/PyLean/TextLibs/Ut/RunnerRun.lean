import PyLean.TextLibs.Ut.Runner
import PyLean.TextLibs.Ut.LoaderDiscover
import PyLean.Binary64.Model

/-! Lib/unittest/runner.py, CPython 3.15.2: TextTestRunner (:180-312), with its laws. `c` is the name of the class of self. A float is an object of the outside: it is compared by a call, and `'%.3f' % x` is a call of this name, whose answer is the text. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### The object, and the result that it makes (:188-216) -/
/-- What `TextTestRunner(...)` may be given; none: the argument is left out. -/
structure RunnerArgs where
  stream : Option V := none
  descriptions : Option V := none
  verbosity : Option V := none
  failfast : Option V := none
  buffer : Option V := none
  resultclass : Option V := none
  warnings : Option V := none
  tbLocals : Option V := none
  durations : Option V := none
def textRunnerW (stream descriptions verbosity failfast buffer resultclass warnings tbLocals durations : V) : M V := do
  let stream ← (if stream = .none then sysM "stderr" else return stream : M V)
  set "self.stream" (← call "_WritelnDecorator" [stream])
  puts [(cs "self.descriptions", descriptions), (cs "self.verbosity", verbosity), (cs "self.failfast", failfast), (cs "self.buffer", buffer), (cs "self.tb_locals", tbLocals), (cs "self.durations", durations), (cs "self.warnings", warnings)]
  if resultclass ≠ .none then do set "self.resultclass" resultclass; return .none else return .none
def TextRunnerW (stream descriptions verbosity failfast buffer resultclass warnings tbLocals durations : V) (w : World) (s : S) (y : R V) : Prop :=
  let Kept (s : S) : Prop :=
    let s := s.put [(cs "self.descriptions", descriptions), (cs "self.verbosity", verbosity), (cs "self.failfast", failfast), (cs "self.buffer", buffer), (cs "self.tb_locals", tbLocals), (cs "self.durations", durations), (cs "self.warnings", warnings)]
    (resultclass ≠ .none → y = (.ok .none, s.put [(cs "self.resultclass", resultclass)])) ∧ (¬resultclass ≠ .none → y = (.ok .none, s))
  let Made (o : V) (s : S) : Prop := On (w.ask "_WritelnDecorator" [o] s) y fun d s => Kept (s.put [(cs "self.stream", d)])
  (stream = .none → SysAt s "stderr" y fun o => Made o s) ∧ (¬stream = .none → Made stream s)
theorem textRunnerW_iff {b1 b2 b3 b4 b5 b6 b7 b8 b9 w s y} : TextRunnerW b1 b2 b3 b4 b5 b6 b7 b8 b9 w s y ↔ y = textRunnerW b1 b2 b3 b4 b5 b6 b7 b8 b9 w s := by
  unfold TextRunnerW textRunnerW; simp only [bind_run, ite_run, then_ite, pure_run, then_ok, then_then, then_puts, then_set, ask_run]
  have r : ∀ s : S, ((b6 ≠ .none → y = (.ok .none, s.put [(cs "self.resultclass", b6)])) ∧ (¬b6 ≠ .none → y = (.ok .none, s))) ↔ y = if b6 ≠ .none then (.ok .none, s.put [(cs "self.resultclass", b6)]) else (.ok .none, s) := fun s => if_iff Iff.rfl Iff.rfl
  refine if_iff (c := b1 = .none) (sys_iff fun _ => ?_) ?_ <;> exact on_iff fun _ _ => r _
def textRunner (a : RunnerArgs) : M V := textRunnerW (dflt a.stream .none) (dflt a.descriptions (.bool true)) (dflt a.verbosity (.int 1)) (dflt a.failfast (.bool false)) (dflt a.buffer (.bool false)) (dflt a.resultclass .none)
  (dflt a.warnings .none) (dflt a.tbLocals (.bool false)) (dflt a.durations .none)
/-- The defaults are a part of the law; without a resultclass the one of the class stays. -/
def TextRunnerAt (a : RunnerArgs) (w : World) (s : S) (y : R V) : Prop := ∀ stream descriptions verbosity failfast buffer resultclass warnings tbLocals durations,
  Arg a.stream .none stream → Arg a.descriptions (.bool true) descriptions → Arg a.verbosity (.int 1) verbosity → Arg a.failfast (.bool false) failfast → Arg a.buffer (.bool false) buffer → Arg a.resultclass .none resultclass →
  Arg a.warnings .none warnings → Arg a.tbLocals (.bool false) tbLocals → Arg a.durations .none durations → TextRunnerW stream descriptions verbosity failfast buffer resultclass warnings tbLocals durations w s y
theorem textRunner_iff {a w s y} : TextRunnerAt a w s y ↔ y = textRunner a w s := by
  unfold TextRunnerAt textRunner
  refine ⟨fun l => textRunnerW_iff.1 (l _ _ _ _ _ _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl)), ?_⟩
  intro l _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4, arg_iff.1 h5, arg_iff.1 h6, arg_iff.1 h7, arg_iff.1 h8, arg_iff.1 h9]; exact textRunnerW_iff.2 l
/-- `self.resultclass(self.stream, self.descriptions, self.verbosity, ...)` -/
def makeWith (c : T) (kw : M Names) : M V := do
  let f ← orClass "self.resultclass" (cls "TextTestResult")
  let a ← sf c "stream"; let b ← sf c "descriptions"; let d ← sf c "verbosity"
  callV f [a, b, d] (← kw)
/-- Any TypeError, one from inside the constructor too, is taken for a constructor without `durations`. -/
def makeResult (c : T) : M V := tryX (makeWith c (do return [(cs "durations", ← sf c "durations")])) ["TypeError"] fun _ => makeWith c (return [])
def MakeWith (c : T) (kw : S → R V → (Names → Prop) → Prop) (w : World) (s : S) (x : R V) : Prop := OrClass s "self.resultclass" (.meth (cs "TextTestResult")) fun f => Self s c "stream" x fun a => Self s c "descriptions" x fun b => Self s c "verbosity" x fun d =>
  kw s x fun k => x = callV f [a, b, d] k w s
def MakeResultAt (c : T) (w : World) (s : S) (y : R V) : Prop := ∀ x, MakeWith c (fun s x K => Self s c "durations" x fun d => K [(cs "durations", d)]) w s x → Or x ["TypeError"] y (fun _ s => MakeWith c (fun _ _ K => K []) w s y) fun r s => y = (.ok r, s)
theorem makeResult_iff {c w s y} : MakeResultAt c w s y ↔ y = makeResult c w s := by
  have h1 : ∀ x s, MakeWith c (fun s x K => Self s c "durations" x fun d => K [(cs "durations", d)]) w s x ↔ x = makeWith c (do return [(cs "durations", ← sf c "durations")]) w s := fun x s => by
    unfold MakeWith makeWith; simp only [bind_run, then_then, pure_run, then_ok]; exact orClass_iff fun _ => self_iff fun _ => self_iff fun _ => self_iff fun _ => self_iff fun _ => Iff.rfl
  have h2 : ∀ s, MakeWith c (fun _ _ K => K []) w s y ↔ y = makeWith c (return []) w s := fun s => by
    unfold MakeWith makeWith; simp only [bind_run, pure_run, then_ok]; exact orClass_iff fun _ => self_iff fun _ => self_iff fun _ => self_iff fun _ => Iff.rfl
  unfold MakeResultAt makeResult; rw [one_iff fun x => h1 x s, try_run]; exact or_iff (fun _ _ => h2 _) fun _ _ => Iff.rfl

/-! ### The slowest tests (:218-238) -/
/-- The function `lambda x: x[1]` that sorted gets -/
def durKey (x : V) : M V := secondU x
def DurKeyAt (x : V) (w : World) (s : S) (y : R V) : Prop := SecondU x w s y fun v s => y = (.ok v, s)
theorem durKey_iff {x w s y} : DurKeyAt x w s y ↔ y = durKey x w s := by unfold DurKeyAt durKey; rw [secondU_iff fun _ _ => Iff.rfl, then_pure]
def durKeyName : V := cls "TextTestRunner._printDurations.<locals>.<lambda>"
/-- `l[:d]` for a d that is not None: an int, a bool, or an object that is asked for its index, which may be any int. A text is refused. -/
def sliceX : X := typeX (cs "slice indices must be integers or have an __index__ method")
def upTo (l : List V) (i : Int) : List V := if 0 ≤ i then l.take i.toNat else l.take (l.length + i).toNat
def UpTo (l : List V) (i : Int) (r : List V) : Prop := ∃ u, l = r ++ u ∧ ((0 ≤ i → (r.length : Int) = min i l.length) ∧ (i < 0 → (r.length : Int) = max 0 (l.length + i)))
theorem upTo_iff {l i r} : UpTo l i r ↔ r = upTo l i := by
  have len : ∀ {n : Nat} {r u : List V}, l = r ++ u → r.length = min n l.length → r = l.take n := fun {n r u} e h => by
    have h2 : (l.take n).length = r.length := by rw [List.length_take, h]
    have : l.take r.length = r := by rw [e]; exact List.take_left
    rw [← this]; rw [h]; rw [List.take_eq_take_iff]; omega
  unfold UpTo upTo; split
  · next h => exact ⟨fun ⟨u, e, q, _⟩ => len e (by have := q h; omega), fun e => ⟨l.drop i.toNat, by rw [e, List.take_append_drop], fun _ => by rw [e, List.length_take]; omega, fun q => by omega⟩⟩
  · next h => exact ⟨fun ⟨u, e, _, q⟩ => len e (by have := q (by omega); omega), fun e => ⟨l.drop (l.length + i).toNat, by rw [e, List.take_append_drop], fun q => absurd q h, fun _ => by rw [e, List.length_take]; omega⟩⟩
def indexOf (d : V) : M Int := match numOf d with | some i => return i | none => if plain d = true then raise sliceX else do anInt (← call "operator.index" [d])
def IndexOf {β : Type} (d : V) (w : World) (s : S) (y : R β) (K : Int → S → Prop) : Prop := (∀ i, numOf d = some i → K i s) ∧ (numOf d = none → (plain d = true → y = (.error sliceX, s)) ∧ (¬plain d = true → On (w.ask "operator.index" [d] s) y fun i s => AnInt i s y fun i => K i s))
theorem indexOf_iff {β : Type} {d w s} {y : R β} {K} {k : Int → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IndexOf d w s y K ↔ y = Then (indexOf d w s) k := by
  unfold IndexOf indexOf; rw [opt_iff]; cases numOf d with
  | some i => exact h _ _
  | none => dsimp only; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_; rw [bind_run, then_then]; exact on_iff fun _ _ => anInt_iff fun _ => h _ _
/-- `x < 0.001`: the float is an object of the outside with this name. An int is less when it is not positive. -/
def milli : V := .meth (cs "0.001")
def milliX (v : V) : X := typeX (cs "'<' not supported between instances of '" ++ (typeName v ++ cs "' and 'float'"))
def tiny (v : V) : M V := match numOf v with | some i => return .bool (decide (i ≤ 0)) | none => if plain v = true then raise (milliX v) else call "<" [v, milli]
def Tiny {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ i, numOf v = some i → (i ≤ 0 → K (.bool true) s) ∧ (¬i ≤ 0 → K (.bool false) s)) ∧ (numOf v = none → (plain v = true → y = (.error (milliX v), s)) ∧ (¬plain v = true → On (w.ask "<" [v, milli] s) y K))
theorem tiny_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Tiny v w s y K ↔ y = Then (tiny v w s) k := by
  unfold Tiny tiny; rw [opt_iff]; cases numOf v with
  | some i => dsimp only; rw [pure_run, then_ok]; by_cases q : i ≤ 0 <;> simp only [q, not_true_eq_false, not_false_eq_true, forall_const, false_implies, and_true, true_and, decide_true, decide_false] <;> exact h _ _
  | none => dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
/-- `'%.3f' % x`, the n-th argument of the format when there are more: an int is made a float, which is a whole number again. -/
def realX (n : Option Nat) (kind : String) (v : V) : X := typeX (cs "format argument" ++ ((match n with | some n => cs " " ++ Bd.num n | none => []) ++ (cs ": %" ++ (cs kind ++ (cs " requires a real number, not " ++ typeName v)))))
def bigFloatX : X := builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float")
def thousandths (i : Int) : Option T := let f := Binary64.F64.ofInt i; if f.isFinite = true then some ((if i < 0 then cs "-" else []) ++ (Bd.num f.toRat.num.natAbs ++ cs ".000")) else none
def fixed3 (n : Option Nat) (v : V) : M T := match numOf v with
  | some i => match thousandths i with | some t => return t | none => raise bigFloatX
  | none => if plain v = true then raise (realX n "f" v) else do text (← call "%.3f" [v])
def Fixed3 {β : Type} (n : Option Nat) (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop :=
  (∀ i, numOf v = some i → (∀ t, thousandths i = some t → K t s) ∧ (thousandths i = none → y = (.error bigFloatX, s))) ∧
  (numOf v = none → (plain v = true → y = (.error (realX n "f" v), s)) ∧ (¬plain v = true → On (w.ask "%.3f" [v] s) y fun t s => IsText t s y fun t => K t s))
theorem fixed3_iff {β : Type} {n v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Fixed3 n v w s y K ↔ y = Then (fixed3 n v w s) k := by
  unfold Fixed3 fixed3; rw [opt_iff]; cases numOf v with
  | some i => dsimp only; rw [opt_iff]; cases thousandths i with | some t => exact h _ _ | none => exact Iff.rfl
  | none => dsimp only; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_; rw [bind_run, then_then]; exact on_iff fun _ _ => isText_iff fun _ => h _ _
/-- `'%-10s' % t`: blanks behind it up to 10 characters -/
def pad10 (t : T) : T := t ++ List.replicate (10 - t.length) 32
/-- The rows of the table; the answer is whether one was hidden. -/
def durRows (c : T) : List V → Bool → M Bool
  | [], hidden => return hidden
  | row :: l, hidden => do
    let (test, elapsed) ← unpackTwo row
    if (← (do if (← truthM (← cmpM "<" (← sf c "verbosity") (.int 2))) = true then truthM (← tiny elapsed) else return false : M Bool)) = true then durRows c l true
    else do
      let f ← streamF c "writeln"
      let e ← fixed3 none elapsed
      let t ← strM test
      doV f [.str (pad10 (e ++ cs "s") ++ (cs " " ++ t))]
      durRows c l hidden
def DurRow {β : Type} (c : T) (test elapsed : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := StreamF c "writeln" w s y fun f s => Fixed3 none elapsed w s y fun e s => Str test w s y fun t s =>
  ∀ n, n + (e.length + 1) = max 10 (e.length + 1) → Do f [.str (e ++ (cs "s" ++ (List.replicate n 32 ++ (cs " " ++ t))))] w s y K
def DurRows {β : Type} (c : T) (w : World) (y : R β) (K : Bool → S → Prop) : List V → Bool → S → Prop
  | [], hidden, s => K hidden s
  | row :: l, hidden, s => UnpackTwo row w s y fun test elapsed s => Self s c "verbosity" y fun v => Cmp "<" v (.int 2) w s y fun r s => Truth r w s y fun b s =>
    (b = true → Tiny elapsed w s y fun r s => Truth r w s y fun b s => (b = true → DurRows c w y K l true s) ∧ (¬b = true → DurRow c test elapsed w s y (DurRows c w y K l hidden))) ∧
    (¬b = true → DurRow c test elapsed w s y (DurRows c w y K l hidden))
theorem durRow_iff {β : Type} {c a e w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : DurRow c a e w s y K ↔ y = Then ((do let f ← streamF c "writeln"; let e ← fixed3 none e; let t ← strM a; doV f [.str (pad10 (e ++ cs "s") ++ (cs " " ++ t))] : M Unit) w s) k := by
  unfold DurRow; simp only [bind_run, then_then]
  refine streamF_iff fun f s => fixed3_iff fun e s => str_iff fun t s => ?_
  have p : ∀ n, n + (e.length + 1) = max 10 (e.length + 1) ↔ n = 10 - (e.length + 1) := fun n => by omega
  rw [one_iff p]
  have q : pad10 (e ++ cs "s") ++ (cs " " ++ t) = e ++ (cs "s" ++ (List.replicate (10 - (e.length + 1)) 32 ++ (cs " " ++ t))) := by
    unfold pad10; rw [show (e ++ cs "s").length = e.length + 1 from by rw [List.length_append]; rfl]; simp only [List.append_assoc]
  rw [q]; exact do_iff h
theorem durRows_iff {β : Type} {c w} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : ∀ l b s, DurRows c w y K l b s ↔ y = Then (durRows c l b w s) k
  | [], _, _ => h _ _
  | row :: l, b, s => by
    unfold DurRows durRows; rw [bind_run, then_then]; refine unpackTwo_iff fun a e s => ?_
    have last : ∀ s, DurRow c a e w s y (DurRows c w y K l b) ↔ y = Then ((do let f ← streamF c "writeln"; let e ← fixed3 none e; let t ← strM a; doV f [.str (pad10 (e ++ cs "s") ++ (cs " " ++ t))]; durRows c l b : M Bool) w s) k := fun s => by
      rw [durRow_iff (k := fun _ s => Then (durRows c l b w s) k) (durRows_iff h l b)]; simp only [bind_run, then_then]
    dsimp only
    simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
    simp only [bind_run, then_then] at last
    exact self_iff fun _ => cmp_iff fun _ _ => truth_iff fun _ _ => if_iff (tiny_iff fun _ _ => truth_iff fun _ _ => if_iff (durRows_iff h l true _) (last _)) (by rw [if_neg (by decide)]; exact last _)
def hiddenLine : String := "\n(durations < 0.001s were hidden; use -v to show these durations)"
/-- What follows the table is sorted (:226-238) -/
def durTable (c : T) (result : V) (l : List V) : M V := do
  sayW c "writeln" [st "Slowest test durations"]
  let go : M V := do if (← durRows c l false) = true then do sayW c "writeln" [st hiddenLine]; return .none else do sayW c "writeln" [st ""]; return .none
  if (← hasM result "separator2") = true then do let f ← streamF c "writeln"; doV f [← readP result "separator2"]; go else go
def printDurations (c : T) (result : V) : M V := do
  if (← truthM (← readP result "collectedDurations")) = true then do
    let l ← listU (← call "sorted" [← readP result "collectedDurations"] [(cs "key", durKeyName), (cs "reverse", .bool true)])
    if (← truthM (← cmpM ">" (← sf c "durations") (.int 0))) = true then do
      let d ← sf c "durations"
      if d = .none then durTable c result l else do durTable c result (upTo l (← indexOf d))
    else durTable c result l
  else return .none
def DurTable (c : T) (result : V) (w : World) (y : R V) (l : List V) (s : S) : Prop := SayW c "writeln" [.str (cs "Slowest test durations")] w s y fun s =>
  let Rows (s : S) : Prop := DurRows c w y (fun h s => (h = true → SayW c "writeln" [.str (cs hiddenLine)] w s y (noneAt y)) ∧ (¬h = true → SayW c "writeln" [.str (cs "")] w s y (noneAt y))) l false s
  Has result "separator2" w s y fun b s => (b = true → StreamF c "writeln" w s y fun f s => ReadP result "separator2" w s y fun v s => Do f [v] w s y Rows) ∧ (¬b = true → Rows s)
def PrintDurationsAt (c : T) (result : V) (w : World) (s : S) (y : R V) : Prop := ReadP result "collectedDurations" w s y fun d s => Truth d w s y fun b s =>
  (b = true → ReadP result "collectedDurations" w s y fun d s => On (w.ask "sorted" [d] s [(cs "key", durKeyName), (cs "reverse", .bool true)]) y fun l s => IsList l s y fun l =>
    Self s c "durations" y fun d => Cmp ">" d (.int 0) w s y fun r s => Truth r w s y fun b s =>
      (b = true → Self s c "durations" y fun d => (d = .none → DurTable c result w y l s) ∧ (¬d = .none → IndexOf d w s y fun i s => ∀ r, UpTo l i r → DurTable c result w y r s)) ∧ (¬b = true → DurTable c result w y l s)) ∧ (¬b = true → noneAt y s)
theorem durTable_iff {c r w y l s} : DurTable c r w y l s ↔ y = durTable c r l w s := by
  unfold DurTable durTable; rw [bind_run]; refine sayW_iff fun s => ?_
  have go : ∀ s, DurRows c w y (fun h s => (h = true → SayW c "writeln" [.str (cs hiddenLine)] w s y (noneAt y)) ∧ (¬h = true → SayW c "writeln" [.str (cs "")] w s y (noneAt y))) l false s ↔
      y = (do if (← durRows c l false) = true then do sayW c "writeln" [st hiddenLine]; return .none else do sayW c "writeln" [st ""]; return .none : M V) w s := fun s => by
    simp only [bind_run, ite_run]; exact durRows_iff (k := fun h s => if h = true then Then (sayW c "writeln" [st hiddenLine] w s) (fun _ s => (Except.ok V.none, s)) else Then (sayW c "writeln" [st ""] w s) fun _ s => (Except.ok V.none, s)) (fun h _ => if_iff (c := h = true) (sayW_iff fun _ => Iff.rfl) (sayW_iff fun _ => Iff.rfl)) _ _ _
  dsimp only; rw [bind_run]; simp only [ite_run]; refine has_iff fun _ s => if_iff ?_ (go _)
  rw [bind_run]; refine streamF_iff fun _ _ => ?_; rw [bind_run]; refine readP_iff fun _ _ => ?_; rw [bind_run]; exact do_iff fun _ => go _
theorem printDurations_iff {c r w s y} : PrintDurationsAt c r w s y ↔ y = printDurations c r w s := by
  unfold PrintDurationsAt printDurations; simp only [bind_run, ite_run, ask_run]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => on_iff fun _ _ => list_iff fun _ => self_iff fun _ => cmp_iff fun _ _ => truth_iff fun _ _ =>
    if_iff (self_iff fun _ => if_iff durTable_iff (indexOf_iff fun _ _ => (one_iff fun _ => upTo_iff).trans durTable_iff)) durTable_iff) Iff.rfl

/-! ### The run (:240-312) -/
/-- `getattr(o, n, None)`, called unless it is None -/
def callHook (o : V) (n : String) : M Unit := do let f ← getOr o n .none; if f ≠ .none then doV f [] else return ()
def CallHook {β : Type} (o : V) (n : String) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := GetOr o n .none w s y fun f s => (f ≠ .none → Do f [] w s y K) ∧ (¬f ≠ .none → K s)
theorem callHook_iff {β : Type} {o n w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : CallHook o n w s y K ↔ y = Then (callHook o n w s) k := by
  unfold CallHook callHook; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]; exact getOr_iff fun _ _ => if_iff (do_iff h) (h _)
/-- The body of the with statement (:247-263): the answer is the two times. stopTestRun is called also behind an exception of the test, not behind one of startTestRun. -/
def timed (c : T) (test result : V) : M (V × V) := do
  if (← truthM (← sf c "warnings")) = true then do let _ ← call "warnings.simplefilter" [← sf c "warnings"]; go else go
where go : M (V × V) := do
  let a ← call "time.perf_counter"
  callHook result "startTestRun"
  let _ ← finally_ (callV test [result]) (callHook result "stopTestRun")
  return (a, ← call "time.perf_counter")
def TimedGo (test result : V) (w : World) (s : S) (x : R (V × V)) : Prop := On (w.ask "time.perf_counter" [] s) x fun a s => CallHook result "startTestRun" w s x fun s =>
  ∀ r, (Called test [result] [] w s r fun v s => r = (.ok v, s)) → CallHook result "stopTestRun" w r.2 x fun s => (∀ e, r.1 = .error e → x = (.error e, s)) ∧ ((∃ v, r.1 = .ok v) → On (w.ask "time.perf_counter" [] s) x fun b s => x = (.ok (a, b), s))
def Timed (c : T) (test result : V) (w : World) (s : S) (x : R (V × V)) : Prop := Self s c "warnings" x fun v => Truth v w s x fun b s => (b = true → Self s c "warnings" x fun v => On (w.ask "warnings.simplefilter" [v] s) x fun _ s => TimedGo test result w s x) ∧ (¬b = true → TimedGo test result w s x)
theorem timedGo_iff {t r w s x} : TimedGo t r w s x ↔ x = timed.go t r w s := by
  unfold TimedGo timed.go; simp only [bind_run, ask_run, pure_run]
  refine on_iff fun a s => callHook_iff fun s => ?_
  rw [one_iff fun _ => called_end]; unfold finally_; rcases callV t [r] [] w s with ⟨e | v, s⟩
  · dsimp only; rw [then_then]; exact callHook_iff fun s => ⟨fun l => l.1 _ rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun ⟨_, q⟩ => by cases q⟩⟩
  · dsimp only; rw [then_then]; refine callHook_iff fun s => ?_
    show _ ↔ x = Then (w.ask "time.perf_counter" [] s) fun b s => (.ok (a, b), s)
    exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l.2 ⟨_, rfl⟩), fun l => ⟨fun _ q => (by cases q), fun _ => (on_iff fun _ _ => Iff.rfl).2 l⟩⟩
theorem timed_iff {c t r w s x} : Timed c t r w s x ↔ x = timed c t r w s := by
  unfold Timed timed; simp only [bind_run, ite_run]; exact self_iff fun _ => truth_iff fun _ _ => if_iff (self_iff fun _ => on_iff fun _ _ => timedGo_iff) timedGo_iff
/-- `with warnings.catch_warnings(): m`: the methods are looked up first; the exception is given to __exit__, and is gone when this says something true. Then the names of the body are not set. -/
def caughtBy (m : M (V × V)) : M (Option (V × V)) := do
  let cm ← call "warnings.catch_warnings"
  let _ ← call "with" [cm]
  fun w s => match m w s with
    | (.ok r, s) => Then (call "with end" [cm, .none] [] w s) fun _ s => (.ok (some r), s)
    | (.error e, s) => Then ((do truthM (← call "with end" [cm, excObj e])) w s) fun b s => if b = true then (.ok none, s) else (.error e, s)
def CaughtBy {β : Type} (P : S → R (V × V) → Prop) (w : World) (s : S) (y : R β) (K : Option (V × V) → S → Prop) : Prop := On (w.ask "warnings.catch_warnings" [] s) y fun cm s => On (w.ask "with" [cm] s) y fun _ s => ∀ x, P s x →
  (∀ r s, x = (.ok r, s) → On (w.ask "with end" [cm, .none] s) y fun _ s => K (some r) s) ∧
  (∀ e s, x = (.error e, s) → On (w.ask "with end" [cm, excObj e] s) y fun r s => Truth r w s y fun b s => (b = true → K none s) ∧ (¬b = true → y = (.error e, s)))
theorem caughtBy_iff {β : Type} {P m w s} {y : R β} {K} {k : Option (V × V) → S → R β} (hm : ∀ s x, P s x ↔ x = m w s) (h : ∀ r s, K r s ↔ y = k r s) : CaughtBy P w s y K ↔ y = Then (caughtBy m w s) k := by
  unfold CaughtBy caughtBy; simp only [bind_run, then_then]; refine on_iff fun cm s => on_iff fun _ s => ?_
  rw [one_iff fun _ => hm _ _]; rcases m w s with ⟨e | r, s⟩
  · dsimp only; simp only [bind_run, then_then, then_ite, then_ok, then_error]
    exact ⟨fun l => (on_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) Iff.rfl).1 (l.2 _ _ rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => (by cases q; exact (on_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) Iff.rfl).2 l)⟩⟩
  · dsimp only; rw [then_then]
    exact ⟨fun l => (on_iff fun _ _ => h _ _).1 (l.1 _ _ rfl), fun l => ⟨fun _ _ q => (by cases q; exact (on_iff fun _ _ => h _ _).2 l), fun _ _ q => by cases q⟩⟩
/-- `"%d" % v`, the first of three arguments -/
def decM (v : V) : M T := match numOf v with | some i => numT i | none => if plain v = true then raise (realX (some 1) "d" v) else raise badShape
def Dec {β : Type} (v : V) (s : S) (y : R β) (K : T → Prop) : Prop := (∀ i, numOf v = some i → IsNumT i s y K) ∧ (numOf v = none → (plain v = true → y = (.error (realX (some 1) "d" v), s)) ∧ (¬plain v = true → y = (.error badShape, s)))
theorem decM_iff {β : Type} {v s w} {y : R β} {K} {k : T → S → R β} (h : ∀ t, K t ↔ y = k t s) : Dec v s y K ↔ y = Then (decM v w s) k := by
  unfold Dec decM; rw [opt_iff]; cases numOf v with
  | some i => exact isNumT_iff h
  | none => dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl Iff.rfl
/-- `"Ran %d test%s in %.3fs" % (run, run != 1 and "s" or "", time_taken)` and the empty line -/
def ranLine (c : T) (run taken : V) : M Unit := do
  let f ← streamF c "writeln"
  let many ← truthM (← neM run (.int 1))
  let n ← decM run
  let t ← fixed3 (some 3) taken
  doV f [.str (cs "Ran " ++ (n ++ (cs " test" ++ ((if many = true then cs "s" else []) ++ (cs " in " ++ (t ++ cs "s"))))))]
  sayW c "writeln" []
def RanLine {β : Type} (c : T) (run taken : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := StreamF c "writeln" w s y fun f s => NotSame run (.int 1) w s y fun r s => Truth r w s y fun many s => Dec run s y fun n => Fixed3 (some 3) taken w s y fun t s =>
  ∀ ending, (many = true → ending = cs "s") ∧ (¬many = true → ending = []) → Do f [.str (cs "Ran " ++ (n ++ (cs " test" ++ (ending ++ (cs " in " ++ (t ++ cs "s"))))))] w s y fun s => SayW c "writeln" [] w s y K
theorem ranLine_iff {β : Type} {c r t w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : RanLine c r t w s y K ↔ y = Then (ranLine c r t w s) k := by
  unfold RanLine ranLine; simp only [bind_run, then_then]
  refine streamF_iff fun _ _ => notSame_iff fun _ _ => truth_iff fun many _ => decM_iff fun _ => fixed3_iff fun _ _ => (one_iff (c := if many = true then cs "s" else []) fun e => ?_).trans (do_iff fun _ => sayW_iff h)
  split
  · next q => exact ⟨fun l => l.1 q, fun l => ⟨fun _ => l, fun p => absurd q p⟩⟩
  · next q => exact ⟨fun l => l.2 q, fun l => ⟨fun p => absurd p q, fun _ => l⟩⟩
/-- `len(v)` as the member of map(): three names wait for the members, and got of them are there. The StopIteration of a len is the end of map(), so that there are too few. -/
def fewLens (got : Nat) : X := valueX (cs "not enough values to unpack (expected 3, got " ++ (Bd.num got ++ cs ")"))
def mapLen (got : Nat) (v : V) : M Int := tryX (lenM v) ["StopIteration"] fun _ => raise (fewLens got)
def MapLen {β : Type} (got : Nat) (v : V) (w : World) (s : S) (y : R β) (K : Int → S → Prop) : Prop := (∀ n, sizeOf v = some n → K n s) ∧ (sizeOf v = none → (plain v = true → y = (.error (lenX v), s)) ∧
  (¬plain v = true → Or (w.ask "len" [v] s) ["StopIteration"] y (fun _ s => y = (.error (fewLens got), s)) fun n s => AnInt n s y fun n => K n s))
theorem mapLen_iff {β : Type} {g v w s} {y : R β} {K} {k : Int → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : MapLen g v w s y K ↔ y = Then (mapLen g v w s) k := by
  unfold MapLen mapLen; rw [opt_iff, try_run, then_else]; unfold lenM; cases sizeOf v with
  | some n => exact h _ _
  | none =>
    dsimp only; rw [ite_run]
    by_cases p : plain v = true
    · rw [if_pos p]; exact ⟨fun l => l.1 p, fun l => ⟨fun _ => l, fun q => absurd p q⟩⟩
    · rw [if_neg p]; refine Iff.trans ⟨fun l => l.2 p, fun l => ⟨fun q => absurd q p, fun _ => l⟩⟩ ?_
      rw [bind_run, ask_run]; refine (or_iff (k := fun n s => Then (anInt n w s) k) (fun _ _ => Iff.rfl) fun _ _ => anInt_iff fun _ => h _ _).trans ?_
      rcases w.ask "len" [v] s with ⟨e | n, s⟩
      · unfold Else Then; dsimp only; split <;> rfl
      · cases n <;> rfl
/-- The three counts (:277-285): an AttributeError of the reading, not one of len, means 0 for all. -/
def counts (result : V) : M (Int × Int × Int) := do
  match ← tryO (do let e ← readP result "expectedFailures"; let u ← readP result "unexpectedSuccesses"; return (e, u, ← readP result "skipped")) ["AttributeError"] with
  | none => return (0, 0, 0)
  | some (e, u, k) => do let e ← mapLen 0 e; let u ← mapLen 1 u; return (e, u, ← mapLen 2 k)
def Counts {β : Type} (result : V) (w : World) (s : S) (y : R β) (K : Int → Int → Int → S → Prop) : Prop :=
  ∀ x : R (V × V × V), (ReadP result "expectedFailures" w s x fun e s => ReadP result "unexpectedSuccesses" w s x fun u s => ReadP result "skipped" w s x fun k s => x = (.ok (e, u, k), s)) →
    Or x ["AttributeError"] y (fun _ s => K 0 0 0 s) fun r s => MapLen 0 r.1 w s y fun e s => MapLen 1 r.2.1 w s y fun u s => MapLen 2 r.2.2 w s y fun k s => K e u k s
theorem counts_iff {β : Type} {r w s} {y : R β} {K} {k : Int × Int × Int → S → R β} (h : ∀ a b c s, K a b c s ↔ y = k (a, b, c) s) : Counts r w s y K ↔ y = Then (counts r w s) k := by
  have e : ∀ x : R (V × V × V), (ReadP r "expectedFailures" w s x fun e s => ReadP r "unexpectedSuccesses" w s x fun u s => ReadP r "skipped" w s x fun k s => x = (.ok (e, u, k), s)) ↔
      x = (do let e ← readP r "expectedFailures"; let u ← readP r "unexpectedSuccesses"; return (e, u, ← readP r "skipped") : M (V × V × V)) w s := fun x => by
    simp only [bind_run, pure_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => Iff.rfl
  unfold Counts counts; rw [one_iff e]; show _ ↔ y = Then (Then (tryO _ _ w s) _) k; rw [then_then, tryO_run]
  refine or_iff (fun _ _ => h _ _ _ _) fun a s => ?_
  obtain ⟨a, b, d⟩ := a; dsimp only; simp only [bind_run, then_then, pure_run, then_ok]
  exact mapLen_iff fun _ _ => mapLen_iff fun _ _ => mapLen_iff fun _ _ => h _ _ _ _
/-- `if n: infos.append(f"{t.<colour>}<word>={n}{t.reset}")` -/
def infoPart (t : V) (colour word : String) (n : Int) : M (List T) := if n ≠ 0 then do
    let a ← tint t colour; let d ← numT n; let r ← tint t "reset"; return [a ++ (cs word ++ (cs "=" ++ (d ++ r)))]
  else return []
def InfoPart {β : Type} (t : V) (colour word : String) (n : Int) (w : World) (s : S) (y : R β) (K : List T → S → Prop) : Prop :=
  (n ≠ 0 → Tint t colour w s y fun a s => IsNumT n s y fun d => Tint t "reset" w s y fun r s => K [a ++ (cs word ++ (cs "=" ++ (d ++ r)))] s) ∧ (¬n ≠ 0 → K [] s)
theorem infoPart_iff {β : Type} {t o x n w s} {y : R β} {K} {k : List T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : InfoPart t o x n w s y K ↔ y = Then (infoPart t o x n w s) k := by
  unfold InfoPart infoPart; simp only [ite_run, then_ite, bind_run, then_then, pure_run, then_ok]; exact if_iff (tint_iff fun _ _ => isNumT_iff fun _ => tint_iff fun _ _ => h _ _) (h _ _)
def paintW (c : T) (t : V) (colour word : String) : M Unit := do let f ← streamF c "write"; doV f [.str (← paint t colour (cs word))]
def PaintW {β : Type} (c : T) (t : V) (colour word : String) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := StreamF c "write" w s y fun f s => Paint t colour (cs word) w s y fun x s => Do f [.str x] w s y K
theorem paintW_iff {β : Type} {c t o x w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : PaintW c t o x w s y K ↔ y = Then (paintW c t o x w s) k := by
  unfold PaintW paintW; simp only [bind_run, then_then]; exact streamF_iff fun _ _ => paint_iff fun _ _ => do_iff h
/-- `FAILED` with the failures and errors, `NO TESTS RAN`, or `OK` (:290-301) -/
def verdictT (c : T) (t result run : V) (skipped : Int) : M (List T) := do
  if (← truthM (← meth result "wasSuccessful")) = true then do
    if (← (do if (← truthM (← eqM run (.int 0))) = true then return decide (skipped = 0) else return false : M Bool)) = true then do paintW c t "warn" "NO TESTS RAN"; return []
    else do paintW c t "passed" "OK"; return []
  else do
    paintW c t "fail_info" "FAILED"
    let f ← lenM (← readP result "failures")
    let e ← lenM (← readP result "errors")
    return (← infoPart t "fail_info" "failures" f) ++ (← infoPart t "fail_info" "errors" e)
def VerdictT {β : Type} (c : T) (t result run : V) (skipped : Int) (w : World) (s : S) (y : R β) (K : List T → S → Prop) : Prop := Meth result "wasSuccessful" [] w s y fun r s => Truth r w s y fun b s =>
  (b = true → Compared run (.int 0) w s y fun r s => Truth r w s y fun z s => (z = true ∧ skipped = 0 → PaintW c t "warn" "NO TESTS RAN" w s y (K [])) ∧ (¬(z = true ∧ skipped = 0) → PaintW c t "passed" "OK" w s y (K []))) ∧
  (¬b = true → PaintW c t "fail_info" "FAILED" w s y fun s => ReadP result "failures" w s y fun f s => Len f w s y fun f s => ReadP result "errors" w s y fun e s => Len e w s y fun e s =>
    InfoPart t "fail_info" "failures" f w s y fun a s => InfoPart t "fail_info" "errors" e w s y fun b s => K (a ++ b) s)
theorem verdictT_iff {β : Type} {c t r n k' w s} {y : R β} {K} {k : List T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : VerdictT c t r n k' w s y K ↔ y = Then (verdictT c t r n k' w s) k := by
  unfold VerdictT verdictT; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
  refine meth_iff fun _ _ => truth_iff fun _ _ => if_iff (compared_iff fun _ _ => truth_iff fun z s => ?_) (paintW_iff fun _ => readP_iff fun _ _ => len_iff fun _ _ => readP_iff fun _ _ => len_iff fun _ _ => infoPart_iff fun _ _ => infoPart_iff fun _ _ => h _ _)
  have g := if_iff (c := z = true ∧ k' = 0) (paintW_iff (c := c) (t := t) (o := "warn") (x := "NO TESTS RAN") (w := w) (s := s) (k := fun _ s => k [] s) fun s => h [] s) (paintW_iff (c := c) (t := t) (o := "passed") (x := "OK") (w := w) (s := s) (k := fun _ s => k [] s) fun s => h [] s)
  rw [g]; cases z <;> by_cases q : k' = 0 <;> simp [q]
/-- What is written at the end (:302-311): the parts in the order skipped, expected failures, unexpected successes behind those of the verdict -/
def summaryT (c : T) (t : V) (infos : List T) (e u k : Int) : M Unit := do
  let a ← infoPart t "warn" "skipped" k
  let b ← infoPart t "warn" "expected failures" e
  let d ← infoPart t "fail" "unexpected successes" u
  let l := infos ++ (a ++ (b ++ d))
  if l ≠ [] then sayW c "writeln" [.str (cs " (" ++ (joinT (cs ", ") l ++ cs ")"))] else sayW c "write" [st "\n"]
  sayW c "flush" []
def SummaryT {β : Type} (c : T) (t : V) (infos : List T) (e u k : Int) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := InfoPart t "warn" "skipped" k w s y fun a s => InfoPart t "warn" "expected failures" e w s y fun b s => InfoPart t "fail" "unexpected successes" u w s y fun d s =>
  (infos ++ (a ++ (b ++ d)) ≠ [] → SayW c "writeln" [.str (cs " (" ++ (joinT (cs ", ") (infos ++ (a ++ (b ++ d))) ++ cs ")"))] w s y fun s => SayW c "flush" [] w s y K) ∧ (¬infos ++ (a ++ (b ++ d)) ≠ [] → SayW c "write" [.str (cs "\n")] w s y fun s => SayW c "flush" [] w s y K)
theorem summaryT_iff {β : Type} {c t l e u n w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : SummaryT c t l e u n w s y K ↔ y = Then (summaryT c t l e u n w s) k := by
  unfold SummaryT summaryT; simp only [bind_run, then_then, ite_run, then_ite]
  exact infoPart_iff fun _ _ => infoPart_iff fun _ _ => infoPart_iff fun _ _ => if_iff (sayW_iff fun _ => sayW_iff h) (sayW_iff fun _ => sayW_iff h)
/-- Everything behind the durations (:269-312) -/
def report3 (c : T) (result taken : V) : M V := do
  let run ← readP result "testsRun"
  ranLine c run taken
  let (e, u, k) ← counts result
  let t ← readP (← call "get_theme" [] [(cs "tty_file", ← sf c "stream")]) "unittest"
  let l ← verdictT c t result run k
  summaryT c t l e u k
  return result
def Report3 (c : T) (result taken : V) (w : World) (y : R V) (s : S) : Prop := ReadP result "testsRun" w s y fun run s => RanLine c run taken w s y fun s => Counts result w s y fun e u k s => Self s c "stream" y fun o =>
  On (w.ask "get_theme" [] s [(cs "tty_file", o)]) y fun t s => ReadP t "unittest" w s y fun t s => VerdictT c t result run k w s y fun l s => SummaryT c t l e u k w s y fun s => y = (.ok result, s)
theorem report3_iff {c r t w y s} : Report3 c r t w y s ↔ y = report3 c r t w s := by
  unfold Report3 report3; simp only [bind_run, ask_run, pure_run]
  exact readP_iff fun _ _ => ranLine_iff fun _ => counts_iff fun _ _ _ _ => self_iff fun _ => on_iff fun _ _ => readP_iff fun _ _ => verdictT_iff fun _ _ => summaryT_iff fun _ => Iff.rfl
/-- The table of durations and the line before the counts (:266-270) -/
def report2 (c : T) (result taken : V) : M V := do
  if (← hasM result "separator2") = true then do let f ← streamF c "writeln"; doV f [← readP result "separator2"]; report3 c result taken else report3 c result taken
def Report2 (c : T) (result taken : V) (w : World) (y : R V) (s : S) : Prop := Has result "separator2" w s y fun b s => (b = true → StreamF c "writeln" w s y fun f s => ReadP result "separator2" w s y fun v s => Do f [v] w s y (Report3 c result taken w y)) ∧ (¬b = true → Report3 c result taken w y s)
theorem report2_iff {c r t w y s} : Report2 c r t w y s ↔ y = report2 c r t w s := by
  unfold Report2 report2; simp only [bind_run, ite_run]; exact has_iff fun _ _ => if_iff (streamF_iff fun _ _ => readP_iff fun _ _ => do_iff fun _ => report3_iff) report3_iff
def unboundTime : X := unboundX "stop_time"
/-- `time_taken = stop_time - start_time`; the two are not there when the exception of the body was swallowed. -/
def runT (c : T) (test : V) : M V := do
  let result ← call "self._makeResult"
  let _ ← call "registerResult" [result]
  let _ ← setV result "failfast" (← sf c "failfast")
  let _ ← setV result "buffer" (← sf c "buffer")
  let _ ← setV result "tb_locals" (← sf c "tb_locals")
  match ← caughtBy (timed c test result) with
  | none => raise unboundTime
  | some (a, b) => do
    let taken ← minusM b a
    let _ ← meth result "printErrors"
    if (← sf c "durations") ≠ .none then do let _ ← call "self._printDurations" [result]; report2 c result taken else report2 c result taken
def RunTAt (c : T) (test : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._makeResult" [] s) y fun result s => On (w.ask "registerResult" [result] s) y fun _ s =>
  Self s c "failfast" y fun v => Put result "failfast" v w s y fun s => Self s c "buffer" y fun v => Put result "buffer" v w s y fun s => Self s c "tb_locals" y fun v => Put result "tb_locals" v w s y fun s =>
    CaughtBy (Timed c test result w) w s y fun r s => (∀ a b, r = some (a, b) → Minus b a w s y fun taken s => Meth result "printErrors" [] w s y fun _ s => Self s c "durations" y fun d =>
      (d ≠ .none → On (w.ask "self._printDurations" [result] s) y fun _ s => Report2 c result taken w y s) ∧ (¬d ≠ .none → Report2 c result taken w y s)) ∧ (r = none → y = (.error unboundTime, s))
theorem runT_iff {c t w s y} : RunTAt c t w s y ↔ y = runT c t w s := by
  unfold RunTAt runT; simp only [bind_run, ask_run]
  refine on_iff fun result _ => on_iff fun _ _ => self_iff fun _ => put_iff fun _ _ => self_iff fun _ => put_iff fun _ _ => self_iff fun _ => put_iff fun _ _ => caughtBy_iff (fun _ _ => timed_iff) fun r s => ?_
  rcases r with _ | ⟨a, b⟩
  · exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ => l⟩⟩
  · have g : (Minus b a w s y fun taken s => Meth result "printErrors" [] w s y fun _ s => Self s c "durations" y fun d => (d ≠ .none → On (w.ask "self._printDurations" [result] s) y fun _ s => Report2 c result taken w y s) ∧ (¬d ≠ .none → Report2 c result taken w y s)) ↔
        y = (do let taken ← minusM b a; let _ ← meth result "printErrors"; if (← sf c "durations") ≠ .none then do let _ ← call "self._printDurations" [result]; report2 c result taken else report2 c result taken : M V) w s := by
      simp only [bind_run, ite_run, ask_run]
      exact minus_iff fun _ _ => meth_iff fun _ _ => self_iff fun _ => if_iff (on_iff fun _ _ => report2_iff) report2_iff
    exact ⟨fun l => g.1 (l.1 _ _ rfl), fun l => ⟨fun _ _ q => (by cases q; exact g.2 l), fun q => by cases q⟩⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
