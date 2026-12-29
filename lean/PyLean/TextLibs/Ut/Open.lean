import PyLean.TextLibs.Ut.AutoMagic
import PyLean.TextLibs.Ut.Auto

/-! Lib/unittest/mock.py: _to_stream, mock_open with the functions in it, and seal, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _to_stream (:2968-2972) -/
def toStream (d : V) : M V := do if (← isA "isinstance" [d, cls "bytes"]) = true then call "io.BytesIO" [d] else call "io.StringIO" [d]
def ToStreamAt (d : V) (w : World) (s : S) (y : R V) : Prop := IsA "isinstance" [d, .meth (cs "bytes")] w s y fun b s => (b = true → y = w.ask "io.BytesIO" [d] s) ∧ (¬b = true → y = w.ask "io.StringIO" [d] s)
theorem toStream_iff {d w s y} : ToStreamAt d w s y ↔ y = toStream d w s := by unfold ToStreamAt toStream; simp only [bind_run, ite_run]; exact isA_iff fun _ _ => if_iff Iff.rfl Iff.rfl

/-! ### mock_open (:2975-3058). The globals file_spec and open_spec are attributes of the state, mock.file_spec and mock.open_spec. -/
def modGlobal (n : String) : M V := fun _ s => (.ok ((s.attrs (cs n)).getD .none), s)
def ModGlobal (n : String) (s : S) (K : V → Prop) : Prop := (∀ v, s.attrs (cs n) = some v → K v) ∧ (s.attrs (cs n) = none → K .none)
theorem modGlobal_iff {n w s} {y : R V} {K} {k : V → S → R V} (h : ∀ v, K v ↔ y = k v s) : ModGlobal n s K ↔ y = Then (modGlobal n w s) k := by
  unfold ModGlobal modGlobal; rw [opt_iff]; cases s.attrs (cs n) with
  | none => exact h _
  | some v => exact h v
def dirOf (v : V) : M (List T) := do namesT (← iterM (← call "dir" [v]))
def DirOf (v : V) (w : World) (s : S) (y : R V) (K : List T → S → Prop) : Prop := On (w.ask "dir" [v] s) y fun d s => Iter d w s y fun l s => NamesT l s y fun l => K l s
theorem dirOf_iff {v w s y K} {k : List T → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : DirOf v w s y K ↔ y = Then (dirOf v w s) k := by
  unfold DirOf dirOf; simp only [bind_run, then_then]; exact on_iff fun _ _ => iter_iff fun _ _ => namesT_iff fun _ => h _ _
/-- A new list with each name once, kept in the global n -/
def store1 (n : String) (l : List T) : M Unit := fun _ s => (.ok (), s.put [(cs n, newV s 0 (V.list ((dedup l).map .str)))])
def fileSpec : M Unit := do
  if (← modGlobal "mock.file_spec") = .none then do let a ← dirOf (cls "TextIOWrapper"); let b ← dirOf (cls "BytesIO"); store1 "mock.file_spec" (a ++ b) else return ()
def openSpec : M Unit := do if (← modGlobal "mock.open_spec") = .none then do store1 "mock.open_spec" (← dirOf (cls "open")) else return ()
/-- r has the members of l, each once. -/
def Once (l r : List T) : Prop := r = dedup l
def FileSpec (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := ModGlobal "mock.file_spec" s fun g => (g = .none → DirOf (.meth (cs "TextIOWrapper")) w s y fun a s => DirOf (.meth (cs "BytesIO")) w s y fun b s => ∀ r, Once (a ++ b) r → K (s.put [(cs "mock.file_spec", newV s 0 (V.list (r.map .str)))])) ∧ (¬g = .none → K s)
def OpenSpec (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := ModGlobal "mock.open_spec" s fun g => (g = .none → DirOf (.meth (cs "open")) w s y fun a s => ∀ r, Once a r → K (s.put [(cs "mock.open_spec", newV s 0 (V.list (r.map .str)))])) ∧ (¬g = .none → K s)
theorem fileSpec_iff {w s y K} {k : Unit → S → R V} (h : ∀ s, K s ↔ y = k () s) : FileSpec w s y K ↔ y = Then (fileSpec w s) k := by
  unfold FileSpec fileSpec; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact modGlobal_iff fun _ => if_iff (dirOf_iff fun _ _ => dirOf_iff fun _ _ => (one_iff fun _ => Iff.rfl).trans (h _)) (h _)
theorem openSpec_iff {w s y K} {k : Unit → S → R V} (h : ∀ s, K s ↔ y = k () s) : OpenSpec w s y K ↔ y = Then (openSpec w s) k := by
  unfold OpenSpec openSpec; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact modGlobal_iff fun _ => if_iff (dirOf_iff fun _ _ => (one_iff fun _ => Iff.rfl).trans (h _)) (h _)
/-- A function in mock_open: its name, the handle, and _state: the one list of this call of mock_open, by its name (newV), with what is in it now -/
def inner1 (n : String) (h state : V) : V := V.list [cls ("mock_open.<locals>." ++ n), h, state]
/-- A list that the function made as an object only, without what is in it; another object as it is -/
def refOf (d : V) : V := match d with | .dict (.cons (.int i) (.cons (.int k) _)) => .dict (V.list [.int i, .int k]) | d => d
/-- What the generator _readline_side_effect() holds: the handle, and the same _state -/
def lineGen (h state : V) : V := V.list [cls "mock_open.<locals>._readline_side_effect", h, refOf state]
/-- `o.a.b = v` -/
def set2 (o : V) (a b : String) (v : V) : M V := do setV (← readP o a) b v
def Set2 (o : V) (a b : String) (v : V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := ReadP o a w s y fun x s => Put x b v w s y K
theorem set2_iff {o a b v w s y K} {k : V → S → R V} (h : ∀ v s, K s ↔ y = k v s) : Set2 o a b v w s y K ↔ y = Then (set2 o a b v w s) k := by
  unfold Set2 set2; simp only [bind_run, then_then]; exact readP_iff fun _ _ => put_iff h
/-- The handle and the mock are made ready. state is the list _state with stream and None in it; from `_state[1] = ...` on it is the same list with the generator at the second place. -/
def openEnd (mock stream state data h : V) : M V := do
  let _ ← set2 h "__enter__" "return_value" h
  let _ ← set2 h "write" "return_value" .none; let _ ← set2 h "read" "return_value" .none; let _ ← set2 h "readline" "return_value" .none; let _ ← set2 h "readlines" "return_value" .none
  let _ ← set2 h "read" "side_effect" (inner1 "_read_side_effect" h state)
  let g ← newM 0 (lineGen h state)
  let _ ← set2 h "readline" "side_effect" g
  let _ ← set2 h "readlines" "side_effect" (inner1 "_readlines_side_effect" h (refill state (V.list [stream, g]))); let _ ← set2 h "__iter__" "side_effect" (inner1 "_iter_side_effect" h (refill state (V.list [stream, g])))
  let _ ← set2 h "__next__" "side_effect" (inner1 "_next_side_effect" h (refill state (V.list [stream, g])))
  let _ ← set2 h "__exit__" "side_effect" (V.list [cls "mock_open.<locals>._exit_side_effect", h])
  let _ ← setV mock "side_effect" (V.list [cls "mock_open.<locals>.reset_data", h, refill state (V.list [stream, g]), data])
  let _ ← setV mock "return_value" h
  return mock
def OpenEnd (mock stream state data h : V) (w : World) (s : S) (y : R V) : Prop :=
  Set2 h "__enter__" "return_value" h w s y fun s => Set2 h "write" "return_value" .none w s y fun s => Set2 h "read" "return_value" .none w s y fun s => Set2 h "readline" "return_value" .none w s y fun s => Set2 h "readlines" "return_value" .none w s y fun s =>
  Set2 h "read" "side_effect" (inner1 "_read_side_effect" h state) w s y fun s => ∀ g, g = newV s 0 (lineGen h state) → ∀ now, now = refill state (V.list [stream, g]) → Set2 h "readline" "side_effect" g w s y fun s =>
  Set2 h "readlines" "side_effect" (inner1 "_readlines_side_effect" h now) w s y fun s => Set2 h "__iter__" "side_effect" (inner1 "_iter_side_effect" h now) w s y fun s => Set2 h "__next__" "side_effect" (inner1 "_next_side_effect" h now) w s y fun s =>
  Set2 h "__exit__" "side_effect" (V.list [.meth (cs "mock_open.<locals>._exit_side_effect"), h]) w s y fun s => Put mock "side_effect" (V.list [.meth (cs "mock_open.<locals>.reset_data"), h, now, data]) w s y fun s => Put mock "return_value" h w s y fun s => y = (.ok mock, s)
theorem openEnd_iff {m t u d h w s y} : OpenEnd m t u d h w s y ↔ y = openEnd m t u d h w s := by
  unfold OpenEnd openEnd; simp only [bind_run, newM_run, then_ok, pure_run]
  refine set2_iff fun _ _ => set2_iff fun _ _ => set2_iff fun _ _ => set2_iff fun _ _ => set2_iff fun _ _ => set2_iff fun _ _ => ?_
  rw [one_iff fun _ => Iff.rfl, one_iff fun _ => Iff.rfl]
  exact set2_iff fun _ _ => set2_iff fun _ _ => set2_iff fun _ _ => set2_iff fun _ _ => set2_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => Iff.rfl
/-- `_state = [_read_data, None]`: a new list, made once for all the functions -/
def mockOpen (mock data : Option V) : M V := do
  let data := dflt data (st "")
  let stream ← call "_to_stream" [data]
  let state ← newM 0 (V.list [stream, .none])
  fileSpec; openSpec
  if dflt mock .none = .none then do
    let m ← call "MagicMock" [] [(cs "name", st "open"), (cs "spec", ← modGlobal "mock.open_spec")]
    openEnd m stream state data (← call "MagicMock" [] [(cs "spec", ← modGlobal "mock.file_spec")])
  else do openEnd (dflt mock .none) stream state data (← call "MagicMock" [] [(cs "spec", ← modGlobal "mock.file_spec")])
def MockOpenAt (mock data : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg mock .none m → ∀ d, Arg data (.str []) d → On (w.ask "_to_stream" [d] s) y fun stream s => ∀ state, state = newV s 0 (V.list [stream, .none]) → FileSpec w s y fun s => OpenSpec w s y fun s =>
  let Rest : V → S → Prop := fun m s => ModGlobal "mock.file_spec" s fun f => On (w.ask "MagicMock" [] s [(cs "spec", f)]) y fun h s => OpenEnd m stream state d h w s y
  (m = .none → ModGlobal "mock.open_spec" s fun o => On (w.ask "MagicMock" [] s [(cs "name", .str (cs "open")), (cs "spec", o)]) y Rest) ∧ (¬m = .none → Rest m s)
theorem mockOpen_iff {m d w s y} : MockOpenAt m d w s y ↔ y = mockOpen m d w s := by
  unfold MockOpenAt mockOpen; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run, ite_run, newM_run, then_ok]
  refine on_iff fun _ _ => ?_
  rw [one_iff fun _ => Iff.rfl]
  exact fileSpec_iff fun _ => openSpec_iff fun _ => if_iff (modGlobal_iff fun _ => on_iff fun _ _ => modGlobal_iff fun _ => on_iff fun _ _ => openEnd_iff) (modGlobal_iff fun _ => on_iff fun _ _ => openEnd_iff)

/-! ### The functions in mock_open; t is their _state, which is asked by its index. -/
/-- `t[i]` -/
def at_ (t : V) (i : Int) : M V := call "[]" [t, .int i]
/-- _readlines_side_effect and _read_side_effect -/
def readSide (n : String) (h t : V) (args : List V) (kw : Names) : M V := do
  if (← readP (← readP h n) "return_value") ≠ .none then do readP (← readP h n) "return_value" else do callV (← readP (← at_ t 0) n) args kw
def ReadSideAt (n : String) (h t : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := ReadP h n w s y fun x s => ReadP x "return_value" w s y fun v s =>
  (v ≠ .none → ReadP h n w s y fun x s => ReadP x "return_value" w s y fun v s => y = (.ok v, s)) ∧ (¬v ≠ .none → On (w.ask "[]" [t, .int 0] s) y fun f s => ReadP f n w s y fun g s => Called g args kw w s y fun v s => y = (.ok v, s))
theorem readSide_iff {n h t a k w s y} : ReadSideAt n h t a k w s y ↔ y = readSide n h t a k w s := by
  unfold ReadSideAt readSide at_; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_end) (on_iff fun _ _ => readP_iff fun _ _ => called_end)
def nextSide (h t : V) : M V := do
  if (← readP (← readP h "readline") "return_value") ≠ .none then do readP (← readP h "readline") "return_value" else do call "next" [← at_ t 0]
def NextSideAt (h t : V) (w : World) (s : S) (y : R V) : Prop := ReadP h "readline" w s y fun x s => ReadP x "return_value" w s y fun v s =>
  (v ≠ .none → ReadP h "readline" w s y fun x s => ReadP x "return_value" w s y fun v s => y = (.ok v, s)) ∧ (¬v ≠ .none → On (w.ask "[]" [t, .int 0] s) y fun f s => y = w.ask "next" [f] s)
theorem nextSide_iff {h t w s y} : NextSideAt h t w s y ↔ y = nextSide h t w s := by
  unfold NextSideAt nextSide at_; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_end) (on_iff fun _ _ => Iff.rfl)
def exitSide (h _type _value _tb : V) : M V := do let _ ← meth h "close"; return .none
def ExitSideAt (h _type _value _tb : V) (w : World) (s : S) (y : R V) : Prop := Meth h "close" [] w s y fun _ s => y = (.ok .none, s)
theorem exitSide_iff {h a b c w s y} : ExitSideAt h a b c w s y ↔ y = exitSide h a b c w s := by unfold ExitSideAt exitSide; simp only [bind_run, pure_run]; exact meth_iff fun _ _ => Iff.rfl
/-- reset_data: the arguments of the call are not looked at. -/
def resetData (h t data : V) (_args : List V) (_kw : Names) : M V := do
  let _ ← call "[]=" [t, .int 0, ← call "_to_stream" [data]]
  if (← truthM (← eqM (← readP (← readP h "readline") "side_effect") (← at_ t 1))) = true then do
    let _ ← call "[]=" [t, .int 1, ← newM 0 (lineGen h t)]
    let _ ← set2 h "readline" "side_effect" (← at_ t 1)
    return defaultV
  else return defaultV
def ResetDataAt (h t data : V) (_args : List V) (_kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_to_stream" [data] s) y fun x s => On (w.ask "[]=" [t, .int 0, x] s) y fun _ s => ReadP h "readline" w s y fun x s => ReadP x "side_effect" w s y fun a s =>
  On (w.ask "[]" [t, .int 1] s) y fun b s => Compared a b w s y fun r s => Truth r w s y fun b s =>
    (b = true → On (w.ask "[]=" [t, .int 1, newV s 0 (lineGen h t)] s) y fun _ s => On (w.ask "[]" [t, .int 1] s) y fun g s => Set2 h "readline" "side_effect" g w s y fun s => y = (.ok (.meth (cs "DEFAULT")), s)) ∧ (¬b = true → y = (.ok (.meth (cs "DEFAULT")), s))
theorem resetData_iff {h t d a k w s y} : ResetDataAt h t d a k w s y ↔ y = resetData h t d a k w s := by
  unfold ResetDataAt resetData at_; simp only [bind_run, ite_run, newM_run, then_ok, pure_run]
  exact on_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => compared_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => set2_iff fun _ _ => Iff.rfl) Iff.rfl
/-- Where a generator stands: before its first step, in the loop over readline.return_value, in the loop over an iterator, or in the loop over readline() -/
inductive Gen | start | fixed | lines (it : V) | rest
  deriving DecidableEq
abbrev Step := Option (V × Gen)
/-- `next()` of the iterator of a for loop -/
def nextLine (i : V) : M Step := do match (← tryX (do return some (← call "next" [i])) ["StopIteration"] fun _ => return none) with | some v => return some (v, .lines i) | none => return none
def NextLine (i : V) (w : World) (s : S) (y : R Step) : Prop := Or (w.ask "next" [i] s) ["StopIteration"] y (fun _ s => y = (.ok none, s)) fun v s => y = (.ok (some (v, .lines i)), s)
theorem nextLine_iff {i w s y} : NextLine i w s y ↔ y = nextLine i w s := by
  have e1 : tryX (do return some (← call "next" [i]) : M (Option V)) ["StopIteration"] (fun _ => return none) w s = Else (w.ask "next" [i] s) ["StopIteration"] (fun _ s => (.ok none, s)) fun v s => (.ok (some v), s) := by
    rw [try_run, bind_run]; show Else (Then (w.ask "next" [i] s) _) _ _ _ = _; unfold Else; rcases w.ask "next" [i] s with ⟨_ | _, _⟩ <;> rfl
  unfold NextLine nextLine; rw [bind_run, e1, then_else]; exact or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- One step of _iter_side_effect: what it yields and where it stands then, or none at its end -/
def iterRaw (h t : V) : Gen → M Step
  | .start => do
    if (← readP (← readP h "readline") "return_value") ≠ .none then do return some (← readP (← readP h "readline") "return_value", .fixed)
    else do let f ← at_ t 0; if plain f = true then raise (iterX f) else nextLine (← call "iter" [f])
  | .fixed => do return some (← readP (← readP h "readline") "return_value", .fixed)
  | .lines i => nextLine i
  | .rest => return none
def IterRaw (h t : V) (w : World) (s : S) (y : R Step) : Gen → Prop
  | .start => ReadP h "readline" w s y fun x s => ReadP x "return_value" w s y fun v s => (v ≠ .none → ReadP h "readline" w s y fun x s => ReadP x "return_value" w s y fun v s => y = (.ok (some (v, .fixed)), s)) ∧
    (¬v ≠ .none → On (w.ask "[]" [t, .int 0] s) y fun f s => (plain f = true → y = (.error (iterX f), s)) ∧ (¬plain f = true → On (w.ask "iter" [f] s) y fun i s => NextLine i w s y))
  | .fixed => ReadP h "readline" w s y fun x s => ReadP x "return_value" w s y fun v s => y = (.ok (some (v, .fixed)), s)
  | .lines i => NextLine i w s y
  | .rest => y = (.ok none, s)
theorem iterRaw_iff {h t w s y} : ∀ {g}, IterRaw h t w s y g ↔ y = iterRaw h t g w s
  | .start => by unfold IterRaw iterRaw at_; simp only [bind_run, ite_run, pure_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => nextLine_iff))
  | .fixed => by unfold IterRaw iterRaw; simp only [bind_run, pure_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => Iff.rfl
  | .lines _ => nextLine_iff
  | .rest => Iff.rfl
def iterStep (h t : V) (g : Gen) : M Step := noStopM (iterRaw h t g)
def IterStepAt (h t : V) (g : Gen) (w : World) (s : S) (y : R Step) : Prop := ∀ q, IterRaw h t w s q g → NoStop q y
theorem iterStep_iff {h t g w s y} : IterStepAt h t g w s y ↔ y = iterStep h t g w s := by unfold IterStepAt iterStep noStopM; rw [one_iff fun _ => iterRaw_iff, noStop_iff]
/-- `yield _state[0].readline(*args, **kwargs)` -/
def oneLine (t : V) (args : List V) (kw : Names) : M Step := do return some (← callV (← readP (← at_ t 0) "readline") args kw, .rest)
def OneLine (t : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R Step) : Prop := On (w.ask "[]" [t, .int 0] s) y fun f s => ReadP f "readline" w s y fun g s => Called g args kw w s y fun v s => y = (.ok (some (v, .rest)), s)
theorem oneLine_iff {t a k w s y} : OneLine t a k w s y ↔ y = oneLine t a k w s := by unfold OneLine oneLine at_; simp only [bind_run, pure_run]; exact on_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => Iff.rfl
/-- One step of _readline_side_effect, which has no end -/
def lineRaw (h t : V) (args : List V) (kw : Names) (g : Gen) : M Step := do
  if g = .rest then oneLine t args kw else do match (← iterStep h t g) with | some r => return some r | none => oneLine t args kw
def LineRaw (h t : V) (args : List V) (kw : Names) (g : Gen) (w : World) (s : S) (y : R Step) : Prop := (g = .rest → OneLine t args kw w s y) ∧
  (¬g = .rest → ∀ q, IterStepAt h t g w s q → On q y fun r s => (∀ x, r = some x → y = (.ok (some x), s)) ∧ (r = none → OneLine t args kw w s y))
theorem lineRaw_iff {h t a k g w s y} : LineRaw h t a k g w s y ↔ y = lineRaw h t a k g w s := by
  unfold LineRaw lineRaw; rw [ite_run]
  refine if_iff oneLine_iff ?_
  rw [one_iff fun _ => iterStep_iff, bind_run]
  refine on_iff fun r s => ?_
  rw [opt_iff]; cases r with
  | some x => exact Iff.rfl
  | none => exact oneLine_iff
def lineStep (h t : V) (args : List V) (kw : Names) (g : Gen) : M Step := noStopM (lineRaw h t args kw g)
def LineStepAt (h t : V) (args : List V) (kw : Names) (g : Gen) (w : World) (s : S) (y : R Step) : Prop := ∀ q, LineRaw h t args kw g w s q → NoStop q y
theorem lineStep_iff {h t a k g w s y} : LineStepAt h t a k g w s y ↔ y = lineStep h t a k g w s := by unfold LineStepAt lineStep noStopM; rw [one_iff fun _ => lineRaw_iff, noStop_iff]
/-- For the difftest: n steps, with what they yield; "end" stands for the end. -/
def genRun (step : Gen → M Step) : Nat → Gen → List V → M V
  | 0, _, r => return V.list r
  | n + 1, g, r => do match (← step g) with | some (v, g) => genRun step n g (r ++ [v]) | none => return V.list (r ++ [cls "end"])

/-! ### seal (:3173-3194) -/
def sealOne (o : V) (n : T) (m : V) : M V := do
  if (← isA "isinstance" [m, cls "NonCallableMock"]) = false then return .none
  else do
    let c ← meth (← readP m "_mock_children") "get" [.str n]
    if (← isA "isinstance" [c, cls "_SpecState"]) = true then return .none
    else do if (← readP m "_mock_new_parent") = o then call "seal" [m] else return .none
def SealOne (o : V) (n : T) (m : V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := IsA "isinstance" [m, .meth (cs "NonCallableMock")] w s y fun b s => (b = false → K s) ∧ (¬b = false →
  ReadP m "_mock_children" w s y fun c s => Meth c "get" [.str n] w s y fun c s => IsA "isinstance" [c, .meth (cs "_SpecState")] w s y fun b s => (b = true → K s) ∧ (¬b = true →
    ReadP m "_mock_new_parent" w s y fun p s => (p = o → On (w.ask "seal" [m] s) y fun _ s => K s) ∧ (¬p = o → K s)))
theorem sealOne_iff {o n m w s y K} {k : V → S → R V} (h : ∀ v s, K s ↔ y = k v s) : SealOne o n m w s y K ↔ y = Then (sealOne o n m w s) k := by
  unfold SealOne sealOne; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact isA_iff fun _ _ => if_iff (h _ _) (readP_iff fun _ _ => meth_iff fun _ _ => isA_iff fun _ _ => if_iff (h _ _) (readP_iff fun _ _ => if_iff (on_iff h) (h _ _)))
def sealAll (o : V) : List T → M V
  | [] => return .none
  | n :: l => do match (← tryX (do return some (← call "getattr" [o, .str n])) ["AttributeError"] fun _ => return none) with | some m => do let _ ← sealOne o n m; sealAll o l | none => sealAll o l
def SealAll (o : V) (w : World) (y : R V) : List T → S → Prop
  | [], s => y = (.ok .none, s)
  | n :: l, s => Or (w.ask "getattr" [o, .str n] s) ["AttributeError"] y (fun _ s => SealAll o w y l s) fun m s => SealOne o n m w s y fun s => SealAll o w y l s
theorem sealAll_iff {o w y} : ∀ {l s}, SealAll o w y l s ↔ y = sealAll o l w s
  | [], _ => Iff.rfl
  | n :: l, s => by
    have e1 : tryX (do return some (← call "getattr" [o, .str n]) : M (Option V)) ["AttributeError"] (fun _ => return none) w s = Else (w.ask "getattr" [o, .str n] s) ["AttributeError"] (fun _ s => (.ok none, s)) fun v s => (.ok (some v), s) := by
      rw [try_run, bind_run]; show Else (Then (w.ask "getattr" [o, .str n] s) _) _ _ _ = _; unfold Else; rcases w.ask "getattr" [o, .str n] s with ⟨_ | _, _⟩ <;> rfl
    unfold SealAll sealAll; rw [bind_run, e1, then_else]
    refine or_iff (fun _ _ => sealAll_iff) fun _ _ => ?_
    simp only [then_ok, bind_run]; exact sealOne_iff fun _ _ => sealAll_iff
def sealU (o : V) : M V := do let _ ← setV o "_mock_sealed" (.bool true); sealAll o (← dirOf o)
def SealAt (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_mock_sealed" (.bool true) w s y fun s => DirOf o w s y fun l s => SealAll o w y l s
theorem seal_iff {o w s y} : SealAt o w s y ↔ y = sealU o w s := by unfold SealAt sealU; simp only [bind_run]; exact put_iff fun _ _ => dirOf_iff fun _ _ => sealAll_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut
