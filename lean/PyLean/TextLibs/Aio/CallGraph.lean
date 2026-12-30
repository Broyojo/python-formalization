import PyLean.TextLibs.Aio.Small

/-! Lib/asyncio/graph.py, CPython 3.15.2, with its laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### What is done with a limit -/
/-- `v != 0` -/
def notZero (v : V) : M V := if isObj v = true then call "!=" [v, .int 0] else return .bool (!sameVal v (.int 0))
def NotZero {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "!=" [v, .int 0] s) y K) ∧ (¬isObj v = true → (SameVal v (.int 0) → K (.bool false) s) ∧ (¬SameVal v (.int 0) → K (.bool true) s))
theorem notZero_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NotZero v w s y K ↔ y = Then (notZero v w s) k := by
  unfold NotZero notZero; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  rw [sameVal_iff, pure_run, then_ok]; cases sameVal v (.int 0) with
  | true => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun n => absurd rfl n⟩⟩ (h _ _)
  | false => exact Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun n => (by cases n), fun _ => g⟩⟩ (h _ _)
/-- `v *= -1`: a number with the other sign, a text or tuple with nothing in it -/
def lessThan0 (v : V) : Option V := match numOf v with
  | some i => some (.int (-i))
  | none => match v with
    | .str _ => some (.str [])
    | .nil => some .nil
    | .cons _ _ => some .nil
    | .dict (.cons (.meth k) (.cons (.int b) .nil)) => if k = cs "float" then some (.dict (V.list [.meth k, .int (if b < 9223372036854775808 then b + 9223372036854775808 else b - 9223372036854775808)])) else none
    | v => if kindName v = cs "bytes" ∨ kindName v = cs "bytearray" then some (.dict (V.list [.meth (kindName v), .str []])) else none
def turned (v : V) : L V := if isObj v = true then fn "*" [v, .int (-1)] else optL (lessThan0 v) (fun v => return v) (fail badShape)
def Turned (v : V) (w : World) (s : S) (y : R V) : Prop := (isObj v = true → On (w.ask "*" [v, .int (-1)] s) y fun v s => y = (.ok v, s)) ∧ (¬isObj v = true → (∀ u, lessThan0 v = some u → y = (.ok u, s)) ∧ (lessThan0 v = none → y = (.error badShape, s)))
theorem turned_iff {v w s y} : Turned v w s y ↔ Gives (turned v) w s y := by unfold Turned turned; exact gives_if (last_iff (on_iff fun _ _ => Iff.rfl)) (optL_iff (fun _ => gives_pure) gives_raise)
/-- The end of a slice: an int, or what the __index__() of an object gives -/
def endM (v : V) : L Int := if isObj v = true then do let r ← fn "__index__" [v]; let i ← lift (intOf v r); return i else optL (numOf v) (fun i => return i) (fail (typeX (cs "slice indices must be integers or have an __index__ method")))
def EndAt (v : V) (w : World) (s : S) (y : R Int) : Prop := (isObj v = true → On (w.ask "__index__" [v] s) y fun r s => (∀ i, numOf r = some i → y = (.ok i, s)) ∧ (numOf r = none → y = (.error (typeX (tName v ++ (cs ".__index__() must return an int, not " ++ tName r))), s))) ∧
  (¬isObj v = true → (∀ i, numOf v = some i → y = (.ok i, s)) ∧ (numOf v = none → y = (.error (typeX (cs "slice indices must be integers or have an __index__ method")), s)))
theorem endM_iff {v w s y} : EndAt v w s y ↔ Gives (endM v) w s y := by unfold EndAt endM; exact gives_if (step_iff (fun _ h => on_iff h) fun r s => by
    unfold intOf; rw [opt_two]; cases numOf r with | some i => exact last_iff Iff.rfl | none => exact gives_raise) (optL_iff (fun _ => gives_pure) gives_raise)
/-- A place in n members, a negative one counted from behind -/
def place (n : Nat) (i : Int) : Nat := if i < 0 then (n + i).toNat else i.toNat
/-- `if v > 0: l = l[:v]`, `elif v < 0: l = l[v:]` -/
def cutBy (v : V) (l : List V) : L (List V) := do
  if (← is (← lift (gtZ v (.int 0)))) = true then do let i ← endM v; return l.take (place l.length i)
  else if (← is (← lift (ltZ v (.int 0)))) = true then do let i ← endM v; return l.drop (place l.length i) else return l
def CutBy (v : V) (l : List V) (w : World) (s : S) (y : R (List V)) : Prop := GtZ v (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → Behind (EndAt v w s) y fun i s => y = (.ok (l.take (place l.length i)), s)) ∧
  (¬b = true → LtZ v (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → Behind (EndAt v w s) y fun i s => y = (.ok (l.drop (place l.length i)), s)) ∧ (¬b = true → y = (.ok l, s)))
macro "gs" : tactic => `(tactic| repeat' first
  | with_reducible refine behind_iff (fun _ => endM_iff) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => gtZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => ltZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => notZero_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => intL_iff h) fun _ _ => ?_
  | with_reducible exact last_iff (intL_iff fun _ _ => Iff.rfl)
  | with_reducible exact flagL_iff
  | with_reducible refine behind_iff (fun _ => tryA_iff) fun _ _ => ?_
  | with_reducible refine behind_iff (fun _ => hasTrue_iff) fun _ _ => ?_
  | with_reducible refine behind_iff (fun _ => flagL_iff) fun _ _ => ?_
  | with_reducible refine behind_iff (fun _ => joinL_iff) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => loM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => lessOne_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => plusAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => lenZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => fmtA_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => repE_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => pctRep_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => itemAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => lastAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => eqZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => newOf_iff h) fun _ _ => ?_
  | with_reducible exact last_iff (newOf_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (repW_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (repE_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (fmtA_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (plusAt_iff fun _ _ => Iff.rfl)
  | cp1)
theorem cutBy_iff {v l w s y} : CutBy v l w s y ↔ Gives (cutBy v l) w s y := by unfold CutBy cutBy; gs

/-! ### _build_graph_for_future -/
def noFuture (o : V) : L V := do let t ← lift (repA o); fail (typeX (t ++ cs " object does not appear to be compatible with asyncio.Future"))
def NoFuture (o : V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole o s fun t s => y = (.error (typeX (t ++ cs " object does not appear to be compatible with asyncio.Future")), s)
theorem noFuture_iff {o w s y} : NoFuture o w s y ↔ Gives (noFuture o) w s y := by unfold NoFuture noFuture; gs
/-- What a future runs, or None -/
def coroOfF (o l : V) : L V := do let g ← tryA o "get_coro"; if (← is (g.getD .none)) = true then do if (← is (← lift (notZero l))) = true then do let c ← app (g.getD .none) []; return c else return .none else return .none
def CoroOfF (o l : V) (w : World) (s : S) (y : R V) : Prop := Behind (TryA o "get_coro" w s) y fun g s => Truth (g.getD .none) w s y fun b s => (b = true → NotZero l w s y fun z s => Truth z w s y fun z s =>
  (z = true → Called (g.getD .none) [] [] w s y fun c s => y = (.ok c, s)) ∧ (¬z = true → y = (.ok .none, s))) ∧ (¬b = true → y = (.ok .none, s))
theorem coroOfF_iff {o l w s y} : CoroOfF o l w s y ↔ Gives (coroOfF o l) w s y := by unfold CoroOfF coroOfF; gs
/-- One turn of the while; q is coro and st. -/
def coroTurn (q : V × List V) : L ((V × List V) ⊕ List V) := do
  if q.1 = .none then return .inr q.2 else do
    if (← tryA q.1 "cr_await") = none then do
      if (← tryA q.1 "ag_await") = none then return .inr q.2 else do let f ← rd q.1 "cr_frame"; let e ← fn "FrameCallGraphEntry" [f]; let c ← rd q.1 "ag_await"; return .inl (c, q.2 ++ [e])
    else do
      if (← rd q.1 "cr_frame") = .none then do let c ← rd q.1 "cr_await"; return .inl (c, q.2)
      else do let f ← rd q.1 "cr_frame"; let e ← fn "FrameCallGraphEntry" [f]; let c ← rd q.1 "cr_await"; return .inl (c, q.2 ++ [e])
def CoroTurn (w : World) (q : V × List V) (s : S) (y : R ((V × List V) ⊕ List V)) : Prop := (q.1 = .none → y = (.ok (.inr q.2), s)) ∧ (¬q.1 = .none → Behind (TryA q.1 "cr_await" w s) y fun a s =>
  (a = none → Behind (TryA q.1 "ag_await" w s) y fun a s => (a = none → y = (.ok (.inr q.2), s)) ∧ (¬a = none → ReadP q.1 "cr_frame" w s y fun f s => On (w.ask "FrameCallGraphEntry" [f] s) y fun e s => ReadP q.1 "ag_await" w s y fun c s => y = (.ok (.inl (c, q.2 ++ [e])), s))) ∧
  (¬a = none → ReadP q.1 "cr_frame" w s y fun f s => (f = .none → ReadP q.1 "cr_await" w s y fun c s => y = (.ok (.inl (c, q.2)), s)) ∧
    (¬f = .none → ReadP q.1 "cr_frame" w s y fun f s => On (w.ask "FrameCallGraphEntry" [f] s) y fun e s => ReadP q.1 "cr_await" w s y fun c s => y = (.ok (.inl (c, q.2 ++ [e])), s))))
theorem coroTurn_iff {q w s y} : CoroTurn w q s y ↔ Gives (coroTurn q) w s y := by unfold CoroTurn coroTurn; gs
/-- The graphs of those that wait for o -/
def parents (o l : V) : L (List V) := do
  if (← flagL o "_asyncio_awaited_by") = true then do let p ← rd o "_asyncio_awaited_by"; let r ← forL p [] fun a x => (do let g ← fn "_build_graph_for_future" [x] [(cs "limit", l)]; return a ++ [g] : L (List V)); return r else return []
def Parents (o l : V) (w : World) (s : S) (y : R (List V)) : Prop := Behind (FlagL o "_asyncio_awaited_by" w s) y fun b s => (b = true → ReadP o "_asyncio_awaited_by" w s y fun p s =>
  For p [] (fun a x s r => On (w.ask "_build_graph_for_future" [x] s [(cs "limit", l)]) r fun g s => r = (.ok (a ++ [g]), s)) w s y fun r s => y = (.ok r, s)) ∧ (¬b = true → y = (.ok [], s))
theorem parents_iff {o l w s y} : Parents o l w s y ↔ Gives (parents o l) w s y := by
  unfold Parents parents; gs; rw [← gives_ret (m := forL _ _ _)]; exact for_iff (fun _ _ _ _ => by gs) fun _ _ => gives_pure
def builtG (a : V × Option V) : L V := do
  if (← is (← fn "isinstance" [a.1, cls "futures.Future"])) = true then do
    let c ← coroOfF a.1 (dflt a.2 .none); let l ← loop coroTurn (c, []); let p ← parents a.1 (dflt a.2 .none)
    if dflt a.2 .none = .none then do let g ← fn "FutureCallGraph" [a.1, V.list l.reverse, V.list p]; return g
    else do let l ← cutBy (dflt a.2 .none) l; let g ← fn "FutureCallGraph" [a.1, V.list l.reverse, V.list p]; return g
  else noFuture a.1
def BuiltAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2 .none n → On (w.ask "isinstance" [a.1, .meth (cs "futures.Future")] s) y fun b s => Truth b w s y fun b s =>
  (b = true → Behind (CoroOfF a.1 n w s) y fun c s => Behind (Runs (CoroTurn w) (c, []) s) y fun l s => Behind (Parents a.1 n w s) y fun p s =>
    (n = .none → On (w.ask "FutureCallGraph" [a.1, V.list l.reverse, V.list p] s) y fun g s => y = (.ok g, s)) ∧
    (¬n = .none → Behind (CutBy n l w s) y fun l s => On (w.ask "FutureCallGraph" [a.1, V.list l.reverse, V.list p] s) y fun g s => y = (.ok g, s))) ∧ (¬b = true → NoFuture a.1 w s y)
theorem builtG_iff {a w s y} : BuiltAt a w s y ↔ Gives (builtG a) w s y := by
  unfold BuiltAt builtG; rw [one_iff fun _ => arg_iff]; gs
  · refine behind_iff (fun _ => coroOfF_iff) fun _ _ => behind_iff (fun _ => gives_loop (At := CoroTurn w) (step := coroTurn) fun _ _ _ => coroTurn_iff) fun _ _ => behind_iff (fun _ => parents_iff) fun _ _ => ?_
    gs; refine behind_iff (fun _ => cutBy_iff) fun _ _ => ?_; gs
  · exact noFuture_iff

/-! ### capture_call_graph -/
structure GraphArgs where
  future : Option V
  depth : Option V
  limit : Option V
def asyncKinds : V := V.list [cls "types.CoroutineType", cls "types.AsyncGeneratorType"]
/-- One turn of the while; q is the frame and the entries so far. -/
def frameTurn (q : V × List V) : L ((V × List V) ⊕ List V) := do
  if q.1 = .none then return .inr q.2 else do
    let g ← rd q.1 "f_generator"; let a ← fn "isinstance" [g, asyncKinds]; let e ← fn "FrameCallGraphEntry" [q.1]
    if (← is a) = true then do
      if (← rd q.1 "f_back") = .none then do let b ← rd q.1 "f_back"; return .inl (b, q.2 ++ [e])
      else do let b ← rd q.1 "f_back"; if (← rd b "f_generator") = .none then return .inr (q.2 ++ [e]) else do let b ← rd q.1 "f_back"; return .inl (b, q.2 ++ [e])
    else do let b ← rd q.1 "f_back"; return .inl (b, q.2 ++ [e])
def FrameTurn (w : World) (q : V × List V) (s : S) (y : R ((V × List V) ⊕ List V)) : Prop := (q.1 = .none → y = (.ok (.inr q.2), s)) ∧ (¬q.1 = .none → ReadP q.1 "f_generator" w s y fun g s =>
  On (w.ask "isinstance" [g, V.list [.meth (cs "types.CoroutineType"), .meth (cs "types.AsyncGeneratorType")]] s) y fun a s => On (w.ask "FrameCallGraphEntry" [q.1] s) y fun e s => Truth a w s y fun a s =>
  (a = true → ReadP q.1 "f_back" w s y fun b s => (b = .none → ReadP q.1 "f_back" w s y fun b s => y = (.ok (.inl (b, q.2 ++ [e])), s)) ∧ (¬b = .none → ReadP q.1 "f_back" w s y fun b s => ReadP b "f_generator" w s y fun g s =>
    (g = .none → y = (.ok (.inr (q.2 ++ [e])), s)) ∧ (¬g = .none → ReadP q.1 "f_back" w s y fun b s => y = (.ok (.inl (b, q.2 ++ [e])), s)))) ∧
  (¬a = true → ReadP q.1 "f_back" w s y fun b s => y = (.ok (.inl (b, q.2 ++ [e])), s)))
theorem frameTurn_iff {q w s y} : FrameTurn w q s y ↔ Gives (frameTurn q) w s y := by unfold FrameTurn frameTurn; gs
/-- The graph of the current task f -/
def ownGraph (f d l : V) : L V := do
  if (← is (← fn "isinstance" [f, cls "futures.Future"])) = true then do
    let r ← (do if (← is (← lift (notZero l))) = true then do let r ← fn "sys._getframe" [d]; return r else return .none : L V)
    let c ← loop frameTurn (r, []); let p ← parents f l
    if l = .none then do let g ← fn "FutureCallGraph" [f, V.list c, V.list p]; return g
    else do let n ← turned l; let c ← cutBy n c; let g ← fn "FutureCallGraph" [f, V.list c, V.list p]; return g
  else noFuture f
def OwnGraph (f d l : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "isinstance" [f, .meth (cs "futures.Future")] s) y fun b s => Truth b w s y fun b s =>
  (b = true → Behind (fun r : R V => NotZero l w s r fun z s => Truth z w s r fun z s => (z = true → On (w.ask "sys._getframe" [d] s) r fun x s => r = (.ok x, s)) ∧ (¬z = true → r = (.ok .none, s))) y fun r s =>
    Behind (Runs (FrameTurn w) (r, []) s) y fun c s => Behind (Parents f l w s) y fun p s => (l = .none → On (w.ask "FutureCallGraph" [f, V.list c, V.list p] s) y fun g s => y = (.ok g, s)) ∧
    (¬l = .none → Behind (Turned l w s) y fun n s => Behind (CutBy n c w s) y fun c s => On (w.ask "FutureCallGraph" [f, V.list c, V.list p] s) y fun g s => y = (.ok g, s))) ∧ (¬b = true → NoFuture f w s y)
theorem ownGraph_iff {f d l w s y} : OwnGraph f d l w s y ↔ Gives (ownGraph f d l) w s y := by
  unfold OwnGraph ownGraph; gs
  · refine behind_iff (fun _ => by gs) fun _ _ => behind_iff (fun _ => gives_loop (At := FrameTurn w) (step := frameTurn) fun _ _ _ => frameTurn_iff) fun _ _ => behind_iff (fun _ => parents_iff) fun _ _ => ?_
    gs; refine behind_iff (fun _ => turned_iff) fun _ _ => behind_iff (fun _ => cutBy_iff) fun _ _ => ?_; gs
  · exact noFuture_iff
def capturedOf (f d l : V) : L V := do
  let r ← fn "events._get_running_loop"
  if f = .none then do
    if r = .none then fail (rtX (cs "capture_call_graph() is called outside of a running event loop and no *future* to introspect was provided"))
    else do let c ← fn "tasks.current_task" [] [(cs "loop", r)]; if c = .none then return .none else ownGraph c d l
  else do
    if r = .none then do let g ← fn "_build_graph_for_future" [f] [(cs "limit", l)]; return g
    else do let c ← fn "tasks.current_task" [] [(cs "loop", r)]; if f = c then ownGraph f d l else do let g ← fn "_build_graph_for_future" [f] [(cs "limit", l)]; return g
def captured (a : GraphArgs) : L V := capturedOf (dflt a.future .none) (dflt a.depth (.int 1)) (dflt a.limit .none)
def CapturedAt (a : GraphArgs) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.future .none f → ∀ d, Arg a.depth (.int 1) d → ∀ l, Arg a.limit .none l → On (w.ask "events._get_running_loop" [] s) y fun r s =>
  (f = .none → (r = .none → y = (.error (builtinX "RuntimeError" [] (cs "capture_call_graph() is called outside of a running event loop and no *future* to introspect was provided")), s)) ∧
    (¬r = .none → On (w.ask "tasks.current_task" [] s [(cs "loop", r)]) y fun c s => (c = .none → y = (.ok .none, s)) ∧ (¬c = .none → OwnGraph c d l w s y))) ∧
  (¬f = .none → (r = .none → On (w.ask "_build_graph_for_future" [f] s [(cs "limit", l)]) y fun g s => y = (.ok g, s)) ∧
    (¬r = .none → On (w.ask "tasks.current_task" [] s [(cs "loop", r)]) y fun c s => (f = c → OwnGraph f d l w s y) ∧ (¬f = c → On (w.ask "_build_graph_for_future" [f] s [(cs "limit", l)]) y fun g s => y = (.ok g, s))))
theorem captured_iff {a w s y} : CapturedAt a w s y ↔ Gives (captured a) w s y := by
  unfold CapturedAt captured; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; unfold capturedOf; gs <;> exact ownGraph_iff

/-! ### format_call_graph, print_call_graph -/
/-- `  |   File NAME, line N, in WHAT()`, f is the frame and c the code -/
def placeLine (f c : V) (tag : String) : L T := do
  let k ← rd f "f_code"; let n ← rd k "co_filename"; let n ← lift (repA n); let i ← rd f "f_lineno"; let i ← lift (fmtA i); let q ← rd c "co_qualname"; let q ← lift (fmtA q)
  return cs "  |   File " ++ (n ++ (cs ", line " ++ (i ++ (cs (", in " ++ tag) ++ (q ++ cs "()")))))
def PlaceLine (f c : V) (tag : String) (w : World) (s : S) (y : R T) : Prop := ReadP f "f_code" w s y fun k s => ReadP k "co_filename" w s y fun n s => RepW w y .whole n s fun n s => ReadP f "f_lineno" w s y fun i s => FmtA i w s y fun i s =>
  ReadP c "co_qualname" w s y fun q s => FmtA q w s y fun q s => y = (.ok (cs "  |   File " ++ (n ++ (cs ", line " ++ (i ++ (cs (", in " ++ tag) ++ (q ++ cs "()")))))), s)
theorem placeLine_iff {f c t w s y} : PlaceLine f c t w s y ↔ Gives (placeLine f c t) w s y := by unfold PlaceLine placeLine; gs
/-- The same for a frame without a generator, whose code is read a second time -/
def plainLine (f : V) : L T := do
  let k ← rd f "f_code"; let n ← rd k "co_filename"; let n ← lift (repA n); let i ← rd f "f_lineno"; let i ← lift (fmtA i); let c ← rd f "f_code"; let q ← rd c "co_qualname"; let q ← lift (fmtA q)
  return cs "  |   File " ++ (n ++ (cs ", line " ++ (i ++ (cs ", in " ++ (q ++ cs "()")))))
def PlainLine (f : V) (w : World) (s : S) (y : R T) : Prop := ReadP f "f_code" w s y fun k s => ReadP k "co_filename" w s y fun n s => RepW w y .whole n s fun n s => ReadP f "f_lineno" w s y fun i s => FmtA i w s y fun i s =>
  ReadP f "f_code" w s y fun c s => ReadP c "co_qualname" w s y fun q s => FmtA q w s y fun q s => y = (.ok (cs "  |   File " ++ (n ++ (cs ", line " ++ (i ++ (cs ", in " ++ (q ++ cs "()")))))), s)
theorem plainLine_iff {f w s y} : PlainLine f w s y ↔ Gives (plainLine f) w s y := by unfold PlainLine plainLine; gs
/-- The frame and the code of the generator g under the names m and n; none when one is not there -/
def twoOf (g : V) (m n : String) : L (Option (V × V)) := do match ← tryL (do let f ← rd g m; let c ← rd g n; return (f, c)) ["AttributeError"] with | .inl _ => return none | .inr p => return some p
def TwoOf (g : V) (m n : String) (w : World) (s : S) (y : R (Option (V × V))) : Prop := Caught (fun r : R (V × V) => ReadP g m w s r fun f s => ReadP g n w s r fun c s => r = (.ok (f, c), s)) ["AttributeError"] y (fun _ s => y = (.ok none, s)) fun p s => y = (.ok (some p), s)
theorem twoOf_iff {g m n w s y} : TwoOf g m n w s y ↔ Gives (twoOf g m n) w s y := caught_iff (fun _ => by gs) (fun _ _ => gives_pure) fun _ _ => gives_pure
def genLine (g : V) : L T := do
  let a ← twoOf g "cr_frame" "cr_code"; optL a (fun p => placeLine p.1 p.2 "async ") do
    let a ← twoOf g "ag_frame" "ag_code"; optL a (fun p => placeLine p.1 p.2 "async generator ") do let f ← rd g "gi_frame"; let c ← rd g "gi_code"; placeLine f c "generator "
def GenLine (g : V) (w : World) (s : S) (y : R T) : Prop := Behind (TwoOf g "cr_frame" "cr_code" w s) y fun a s => (∀ p, a = some p → PlaceLine p.1 p.2 "async " w s y) ∧ (a = none →
  Behind (TwoOf g "ag_frame" "ag_code" w s) y fun a s => (∀ p, a = some p → PlaceLine p.1 p.2 "async generator " w s y) ∧ (a = none → ReadP g "gi_frame" w s y fun f s => ReadP g "gi_code" w s y fun c s => PlaceLine f c "generator " w s y))
theorem genLine_iff {g w s y} : GenLine g w s y ↔ Gives (genLine g) w s y := by
  refine behind_iff (fun _ => twoOf_iff) fun _ _ => optL_iff (fun _ => placeLine_iff) (behind_iff (fun _ => twoOf_iff) fun _ _ => optL_iff (fun _ => placeLine_iff) ?_); gs; exact placeLine_iff
/-- The line of one entry of the stack -/
def entryLine (e : V) : L T := do
  let f ← rd e "frame"; if (← rd f "f_generator") = .none then do let f ← rd e "frame"; plainLine f else do let g ← rd f "f_generator"; genLine g
def EntryLine (e : V) (w : World) (s : S) (y : R T) : Prop := ReadP e "frame" w s y fun f s => ReadP f "f_generator" w s y fun g s => (g = .none → ReadP e "frame" w s y fun f s => PlainLine f w s y) ∧ (¬g = .none → ReadP f "f_generator" w s y fun g s => GenLine g w s y)
theorem entryLine_iff {e w s y} : EntryLine e w s y ↔ Gives (entryLine e) w s y := by unfold EntryLine entryLine; gs <;> first | exact plainLine_iff | exact genLine_iff
/-- A line of the level n -/
def lined (n : Nat) (t : T) : T := (List.replicate n (cs "    ")).flatten ++ t
/-- The first line for the graph o -/
def titleLine (o : V) : L T := do
  let f ← rd o "future"
  if (← is (← fn "isinstance" [f, cls "tasks.Task"])) = true then do
    let f ← rd o "future"; let n ← me f "get_name"; let n ← lift (repA n); let f ← rd o "future"; let i ← fn "id" [f]; let i ← lift (intL i); return cs "* Task(name=" ++ (n ++ (cs ", id=" ++ (hexT i ++ cs ")")))
  else do let f ← rd o "future"; let i ← fn "id" [f]; let i ← lift (intL i); return cs "* Future(id=" ++ (hexT i ++ cs ")")
def TitleLine (o : V) (w : World) (s : S) (y : R T) : Prop := ReadP o "future" w s y fun f s => On (w.ask "isinstance" [f, .meth (cs "tasks.Task")] s) y fun b s => Truth b w s y fun b s =>
  (b = true → ReadP o "future" w s y fun f s => MethK f "get_name" [] [] w s y fun n s => RepW w y .whole n s fun n s => ReadP o "future" w s y fun f s => On (w.ask "id" [f] s) y fun i s => IntIs i s y fun i s => y = (.ok (cs "* Task(name=" ++ (n ++ (cs ", id=" ++ (hexT i ++ cs ")")))), s)) ∧
  (¬b = true → ReadP o "future" w s y fun f s => On (w.ask "id" [f] s) y fun i s => IntIs i s y fun i s => y = (.ok (cs "* Future(id=" ++ (hexT i ++ cs ")")), s))
theorem titleLine_iff {o w s y} : TitleLine o w s y ↔ Gives (titleLine o) w s y := by unfold TitleLine titleLine; gs
/-- The lines of the graph o at the level n, but for those of the graphs in it -/
def ownLines (o : V) (n : Nat) (l : List T) : L (List T) := do
  let t ← titleLine o
  if (← flagL o "call_stack") = true then do
    let c ← rd o "call_stack"; let r ← forL c (l ++ [lined n t, lined n (cs "  + Call stack:")]) fun a e => (do let t ← entryLine e; return a ++ [lined n t] : L (List T)); return r
  else return l ++ [lined n t]
def OwnLines (o : V) (n : Nat) (l : List T) (w : World) (s : S) (y : R (List T)) : Prop := Behind (TitleLine o w s) y fun t s => Behind (FlagL o "call_stack" w s) y fun b s =>
  (b = true → ReadP o "call_stack" w s y fun c s => For c (l ++ [lined n t, lined n (cs "  + Call stack:")]) (fun a e s r => Behind (EntryLine e w s) r fun t s => r = (.ok (a ++ [lined n t]), s)) w s y fun r s => y = (.ok r, s)) ∧ (¬b = true → y = (.ok (l ++ [lined n t]), s))
theorem ownLines_iff {o n l w s y} : OwnLines o n l w s y ↔ Gives (ownLines o n l) w s y := by
  unfold OwnLines ownLines; refine behind_iff (fun _ => titleLine_iff) fun _ _ => ?_; gs
  rw [← gives_ret (m := forL _ _ _)]; exact for_iff (fun _ _ _ _ => behind_iff (fun _ => entryLine_iff) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- render_level(o, buf, n): its lines, and when there is one that waits for it the graphs that come next, with their level -/
def level (o : V) (n : Nat) (l : List T) (r : List (Src × Nat)) : L (List (Src × Nat) × List T) := do
  let l ← ownLines o n l
  if (← flagL o "awaited_by") = true then do let a ← rd o "awaited_by"; let q ← lift (srcM a); return ((q, n + 1) :: r, l ++ [lined n (cs "  + Awaited by:")]) else return (r, l)
def Level (o : V) (n : Nat) (l : List T) (r : List (Src × Nat)) (w : World) (s : S) (y : R (List (Src × Nat) × List T)) : Prop := Behind (OwnLines o n l w s) y fun l s => Behind (FlagL o "awaited_by" w s) y fun b s =>
  (b = true → ReadP o "awaited_by" w s y fun a s => Source a w s y fun q s => y = (.ok ((q, n + 1) :: r, l ++ [lined n (cs "  + Awaited by:")]), s)) ∧ (¬b = true → y = (.ok (r, l), s))
theorem level_iff {o n l r w s y} : Level o n l r w s y ↔ Gives (level o n l r) w s y := by
  unfold Level level; refine behind_iff (fun _ => ownLines_iff) fun _ _ => ?_; gs; exact step_iff (fun _ h => source_iff h) fun _ _ => gives_pure
/-- The recursion of render_level(): q is the loops that are not at their end, the innermost first, each with its level, and the lines so far. The next member of the innermost one is shown, with those in it before the member behind it. -/
def levelTurn (q : List (Src × Nat) × List T) : L ((List (Src × Nat) × List T) ⊕ List T) := match q.1 with
  | [] => return .inr q.2
  | (i, n) :: r => do match ← lift (nextM i) with | none => return .inl (r, q.2) | some (x, i) => do let p ← level x n q.2 ((i, n) :: r); return .inl p
def LevelTurn (w : World) (q : List (Src × Nat) × List T) (s : S) (y : R ((List (Src × Nat) × List T) ⊕ List T)) : Prop := (q.1 = [] → y = (.ok (.inr q.2), s)) ∧
  ∀ i n r, q.1 = (i, n) :: r → Member i w s y (fun s => y = (.ok (.inl (r, q.2)), s)) fun x i s => Behind (Level x n q.2 ((i, n) :: r) w s) y fun p s => y = (.ok (.inl p), s)
theorem levelTurn_iff {q w s y} : LevelTurn w q s y ↔ Gives (levelTurn q) w s y := by
  obtain ⟨l, b⟩ := q; unfold LevelTurn levelTurn; cases l with
  | nil => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ _ _ e => by cases e⟩⟩ gives_pure
  | cons p r =>
    obtain ⟨i, n⟩ := p
    refine Iff.trans ⟨fun g => g.2 i n r rfl, fun g => ⟨fun e => (by cases e), fun _ _ _ e => by cases e; exact g⟩⟩ ?_
    exact step_iff (K := fun o s => match o with | none => y = (.ok (.inl (r, b)), s) | some (x, i) => Behind (Level x n b ((i, n) :: r) w s) y fun p s => y = (.ok (.inl p), s)) (fun _ h => member_iff (fun s => h none s) fun x q s => h (some (x, q)) s) fun o s => by
      rcases o with _ | ⟨x, q⟩
      · exact gives_pure
      · exact behind_iff (fun _ => level_iff) fun _ _ => gives_pure
def formatted (a : GraphArgs) : L V := do
  let d ← lift (plusM "+" (dflt a.depth (.int 1)) (.int 1)); let g ← fn "capture_call_graph" [dflt a.future .none] [(cs "depth", d), (cs "limit", dflt a.limit .none)]
  if g = .none then return .str [] else do let p ← level g 0 [] []; let l ← loop levelTurn p; return .str (l.intersperse [10]).flatten
def FormattedAt (a : GraphArgs) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.future .none f → ∀ d, Arg a.depth (.int 1) d → ∀ l, Arg a.limit .none l → PlusAt "+" d (.int 1) w s y fun d s =>
  On (w.ask "capture_call_graph" [f] s [(cs "depth", d), (cs "limit", l)]) y fun g s => (g = .none → y = (.ok (.str []), s)) ∧ (¬g = .none → Behind (Level g 0 [] [] w s) y fun p s => Behind (Runs (LevelTurn w) p s) y fun l s => y = (.ok (.str (l.intersperse [10]).flatten), s))
theorem formatted_iff {a w s y} : FormattedAt a w s y ↔ Gives (formatted a) w s y := by
  unfold FormattedAt formatted; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; gs
  exact behind_iff (fun _ => level_iff) fun _ _ => behind_iff (fun _ => gives_loop (At := LevelTurn w) (step := levelTurn) fun _ _ _ => levelTurn_iff) fun _ _ => gives_pure
/-- g is the arguments but file. -/
def printed (a : GraphArgs × Option V) : L V := do let t ← fn "format_call_graph" [dflt a.1.future .none] [(cs "depth", dflt a.1.depth (.int 1)), (cs "limit", dflt a.1.limit .none)]; let _ ← fn "print" [t] [(cs "file", dflt a.2 .none)]; return .none
def PrintedAt (a : GraphArgs × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.1.future .none f → ∀ d, Arg a.1.depth (.int 1) d → ∀ l, Arg a.1.limit .none l → ∀ o, Arg a.2 .none o →
  On (w.ask "format_call_graph" [f] s [(cs "depth", d), (cs "limit", l)]) y fun t s => On (w.ask "print" [t] s [(cs "file", o)]) y fun _ s => y = (.ok .none, s)
theorem printed_iff {a w s y} : PrintedAt a w s y ↔ Gives (printed a) w s y := by unfold PrintedAt printed; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; gs
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
