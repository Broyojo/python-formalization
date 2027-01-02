import PyLean.CoreLibs.Ums.Model

/-! The laws of the setup, their proofs, and wrong functions. -/

namespace PyLean.CoreLibs.Ums

structure Fns where
  getState : World → Nat → Nat
  newOld : (Nat → Option Nat) → Nat → String → String → String → M (Option Nat)
  createCapi : (Nat → Option Nat) → M (Option Nat)
  exec : (Nat → Option Nat) → Nat → M Int
  init : (Nat → Option Nat) → M (Option Nat)
def fns : Fns := ⟨Ums.getState, Ums.newOld, Ums.createCapi, Ums.exec, Ums.init⟩

/-- The calls of a setup without a failure, where h k is the object of the k-th call that can fail -/
def calls (m : Nat) (h : Nat → Nat) : List Ev := [
  .typeOf m "Segment_spec" none, .typeOf m "GraphemeBreakIterator_spec" none, .addString m "unidata_version" "17.0.0", .typeAlone "ucd_type_spec", .addType m (h 3),
  .gcNew (h 3), .track (h 5) ⟨h 3, "3.2.0", "get_change_3_2_0", "normalization_3_2_0"⟩, .decref (h 3), .add m "ucd_3_2_0" (some (h 5)),
  .capsule "capi_getucname" "capi_getcode" "unicodedata._ucnhash_CAPI" none, .add m "_ucnhash_CAPI" (some (h 7))]
/-- The calls when the n-th one that can fail does -/
def stopped (m : Nat) (h : Nat → Nat) (n : Nat) : List Ev :=
  if n ≤ 3 then (calls m h).take (n + 1)
  else if n = 4 then (calls m h).take 5 ++ [.decref (h 3)]
  else if n = 5 then (calls m h).take 6 ++ [.decref (h 3), .add m "ucd_3_2_0" none]
  else if n = 6 then (calls m h).take 9
  else if n = 7 then (calls m h).take 10 ++ [.add m "_ucnhash_CAPI" none]
  else calls m h
/-- The world w with the types of the module in its state, as far as they were made before the n-th call, and these calls in the log -/
def after (w : World) (m : Nat) (h : Nat → Nat) (n : Nat) (l : List Ev) (exc : Option Nat) : World :=
  { w with
    mem := fun p => if p = w.mdState m then ⟨if 0 < n then some (h 0) else (w.mem p).segment, if 1 < n then some (h 1) else (w.mem p).iterator⟩ else w.mem p
    log := l, asked := min 9 (n + 1), exc := exc }

structure Law (F : Fns) : Prop where
  /-- The pointer in md_state of this module; nothing else is looked at. -/
  getState : ∀ w m, F.getState w m = w.mdState m
  newOld : ∀ ans t name rec norm w, w.log = [] → w.asked = 0 → F.newOld ans t name rec norm w = (match ans 0 with
    | none => (none, { w with log := [.gcNew t], asked := 1, exc := some 0 })
    | some o => (some o, { w with log := [.gcNew t, .track o ⟨t, name, rec, norm⟩], asked := 1 }))
  createCapi : ∀ ans w, w.log = [] → w.asked = 0 → F.createCapi ans w = (ans 0, { w with log := [.capsule "capi_getucname" "capi_getcode" "unicodedata._ucnhash_CAPI" none], asked := 1, exc := if ans 0 = none then some 0 else w.exc })
  execGood : ∀ ans m h w, w.log = [] → w.asked = 0 → (∀ k, k < 9 → ans k = some (h k)) → F.exec ans m w = (0, after w m h 9 (calls m h) w.exc)
  execBad : ∀ ans m h w n, w.log = [] → w.asked = 0 → n < 9 → (∀ k, k < n → ans k = some (h k)) → ans n = none → F.exec ans m w = (-1, after w m h n (stopped m h n) (some n))
  init : ∀ ans w, w.log = [] → w.asked = 0 → F.init ans w = (ans 0, { w with log := [.defInit moduleDef], asked := 1, exc := if ans 0 = none then some 0 else w.exc })

theorem law : Law fns where
  getState _ _ := rfl
  newOld ans t name rec norm w l a := by
    obtain ⟨s, mem, log, asked, exc⟩ := w; subst l a
    show Ums.newOld ans t name rec norm _ = _
    cases h : ans 0 <;> simp [Ums.newOld, call, tell, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure]
  createCapi ans w l a := by
    obtain ⟨s, mem, log, asked, exc⟩ := w; subst l a
    show Ums.createCapi ans _ = _
    cases h : ans 0 <;> simp [Ums.createCapi, call, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure]
  execGood ans m h w l a g := by
    obtain ⟨s, mem, log, asked, exc⟩ := w; subst l a
    have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide); have g3 := g 3 (by decide); have g4 := g 4 (by decide)
    have g5 := g 5 (by decide); have g6 := g 6 (by decide); have g7 := g 7 (by decide); have g8 := g 8 (by decide)
    show Ums.exec ans m _ = _
    simp [Ums.exec, Ums.newOld, Ums.createCapi, Ums.getState, addObj, store, call, tell, g0, g1, g2, g3, g4, g5, g6, g7, g8, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, after, calls]
    congr 2 <;> (funext p; by_cases e : p = s m <;> simp [e])
  execBad ans m h w n l a b g z := by
    obtain ⟨s, mem, log, asked, exc⟩ := w; subst l a
    show Ums.exec ans m _ = _
    have c : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    have g' (k : Nat) : k < n → ans k = some (h k) := g k
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have g0 := g' 0; have g1 := g' 1; have g2 := g' 2; have g3 := g' 3; have g4 := g' 4; have g5 := g' 5; have g6 := g' 6; have g7 := g' 7
      simp only [Nat.lt_irrefl, Nat.not_lt_zero, false_implies, Nat.reduceLT, true_implies] at g0 g1 g2 g3 g4 g5 g6 g7
      simp [Ums.exec, Ums.newOld, Ums.createCapi, Ums.getState, addObj, store, call, tell, g0, g1, g2, g3, g4, g5, g6, g7, z, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, after, calls, stopped]
      try (congr 2 <;> (funext p; by_cases e : p = s m <;> simp [e]))
  init ans w l a := by
    obtain ⟨s, mem, log, asked, exc⟩ := w; subst l a
    show Ums.init ans _ = _
    cases h : ans 0 <;> simp [Ums.init, call, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure]

/-- The type of the older databases, once it is made, is given back exactly once, whatever fails after it; nothing else is given back here. -/
theorem once (ans : Nat → Option Nat) (m : Nat) (h : Nat → Nat) (w : World) (n : Nat) (l : w.log = []) (a : w.asked = 0) (b : n < 9) (g : ∀ k, k < n → ans k = some (h k)) (z : ans n = none) :
    (Ums.exec ans m w).2.log.filter (fun e => match e with | .decref _ => true | _ => false) = if 3 < n then [.decref (h 3)] else [] := by
  have q : Ums.exec ans m w = _ := law.execBad ans m h w n l a b g z
  have c : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rw [q]; rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! Wrong functions -/
def w0 : World := { mdState := (· + 50), mem := fun _ => ⟨none, none⟩ }
/-- An answer for each call but one -/
def but (n k : Nat) : Option Nat := if k = n then none else some (k + 10)
theorem getState_wrong1 : ¬ Law { fns with getState := fun _ m => m } := fun q => absurd (q.getState w0 1) (by decide)
theorem getState_wrong2 : ¬ Law { fns with getState := fun w _ => w.mdState 0 } := fun q => absurd (q.getState w0 1) (by decide)
theorem getState_wrong3 : ¬ Law { fns with getState := fun w m => if (w.mem (w.mdState m)).segment = none then 0 else w.mdState m } := fun q => absurd (q.getState w0 1) (by decide)
theorem newOld_wrong1 : ¬ Law { fns with newOld := fun ans t n r c => Ums.newOld ans t n c r } := fun q => absurd (congrArg (·.2.log) (q.newOld some 1 "3.2.0" "a" "b" w0 rfl rfl)) (by decide +kernel)
theorem newOld_wrong2 : ¬ Law { fns with newOld := fun ans t _ r c => Ums.newOld ans t "3.2.0" r c } := fun q => absurd (congrArg (·.2.log) (q.newOld some 1 "4.1.0" "a" "b" w0 rfl rfl)) (by decide +kernel)
theorem newOld_wrong3 : ¬ Law { fns with newOld := fun ans t _ _ _ => call ans (.gcNew t) } := fun q => absurd (congrArg (·.2.log) (q.newOld some 1 "3.2.0" "a" "b" w0 rfl rfl)) (by decide +kernel)
theorem newOld_wrong4 : ¬ Law { fns with newOld := fun ans t n r c => do let o ← Ums.newOld ans t n r c; pure (some (o.getD 0)) } := fun q => absurd (congrArg (·.1) (q.newOld (but 0) 1 "3.2.0" "a" "b" w0 rfl rfl)) (by decide +kernel)
theorem createCapi_wrong1 : ¬ Law { fns with createCapi := fun ans => call ans (.capsule "capi_getucname" "capi_getcode" "unicodedata.ucnhash_CAPI" none) } := fun q => absurd (congrArg (·.2.log) (q.createCapi some w0 rfl rfl)) (by decide +kernel)
theorem createCapi_wrong2 : ¬ Law { fns with createCapi := fun ans => call ans (.capsule "capi_getucname" "capi_getcode" "unicodedata._ucnhash_CAPI" (some "PyMem_Free")) } := fun q => absurd (congrArg (·.2.log) (q.createCapi some w0 rfl rfl)) (by decide +kernel)
theorem createCapi_wrong3 : ¬ Law { fns with createCapi := fun _ => pure none } := fun q => absurd (congrArg (·.1) (q.createCapi some w0 rfl rfl)) (by decide +kernel)
theorem exec_wrong1 : ¬ Law { fns with exec := fun _ _ => pure 0 } := fun q => absurd (congrArg (·.1) (q.execBad (but 0) 1 (· + 10) w0 0 rfl rfl (by decide) (fun k h => absurd h (Nat.not_lt_zero k)) rfl)) (by decide +kernel)
theorem but_good (n : Nat) : ∀ k, k < n → but n k = some (k + 10) := fun k h => if_neg (by omega)
/-- The type is not given back when it cannot be added. -/
theorem exec_wrong2 : ¬ Law { fns with exec := fun ans m => do let r ← Ums.exec ans m; modify fun w => { w with log := if w.exc = some 4 then w.log.dropLast else w.log }; pure r } := fun q =>
  absurd (congrArg (·.2.log) (q.execBad (but 4) 1 (· + 10) w0 4 rfl rfl (by decide) (but_good 4) rfl)) (by decide +kernel)
/-- The types are stored in the state of another module. -/
theorem exec_wrong3 : ¬ Law { fns with exec := fun ans m => do let w ← get; set { w with mdState := fun _ => 7 }; let r ← Ums.exec ans m; modify fun v => { v with mdState := w.mdState }; pure r } := fun q =>
  absurd (congrArg (fun r => (r.2.mem 51).segment) (q.execGood (fun k => some (k + 10)) 1 (· + 10) w0 rfl rfl fun _ _ => rfl)) (by decide +kernel)
/-- A failure of the last call is not told. -/
theorem exec_wrong4 : ¬ Law { fns with exec := fun ans m => do let r ← Ums.exec ans m; pure (if (← get).exc = some 8 then 0 else r) } := fun q =>
  absurd (congrArg (·.1) (q.execBad (but 8) 1 (· + 10) w0 8 rfl rfl (by decide) (but_good 8) rfl)) (by decide +kernel)
/-- The order of the first two types -/
theorem exec_wrong5 : ¬ Law { fns with exec := fun ans m => do let r ← Ums.exec ans m; modify fun w => { w with log := match w.log with | a :: b :: l => b :: a :: l | l => l }; pure r } := fun q =>
  absurd (congrArg (·.2.log) (q.execGood (fun k => some (k + 10)) 1 (· + 10) w0 rfl rfl fun _ _ => rfl)) (by decide +kernel)
theorem init_wrong1 : ¬ Law { fns with init := fun _ => pure none } := fun q => absurd (congrArg (·.1) (q.init some w0 rfl rfl)) (by decide +kernel)
theorem init_wrong2 : ¬ Law { fns with init := fun ans => call ans (.defInit { moduleDef with slots := moduleDef.slots.dropLast }) } := fun q => absurd (congrArg (·.2.log) (q.init some w0 rfl rfl)) (by decide +kernel)
theorem init_wrong3 : ¬ Law { fns with init := fun ans => do let r ← Ums.init ans; pure (some (r.getD 0)) } := fun q => absurd (congrArg (·.1) (q.init (but 0) w0 rfl rfl)) (by decide +kernel)

end PyLean.CoreLibs.Ums
