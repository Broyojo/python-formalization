import PyLean.CoreLibs.Tst.Laws
import PyLean.CoreLibs.Thn.Proofs

/-! The functions for the start and the end of threads follow their laws. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.Tst
open Thn (Mem)
variable {S : Type}

theorem bootFree_eq (W : World S) (b : Boot) (me : Nat) (d : Int) (m : Mem S) : bootFree W b me d m = BootGone W b me d m := by
  unfold bootFree BootGone
  simp only [show ∀ m, Thn.decref W.thn me m = Thn.Dropped W.thn me m from Thn.law.decref W.thn me]
  by_cases h : d = 0
  · simp [h, does, World.act]
  · by_cases k : b.kwargs = 0 <;> simp [h, k, does, World.act, parts]
theorem runExit_eq (W : World S) (me : Nat) (m : Mem S) : runExit W me m = Leaves W me m := by
  unfold runExit Leaves
  simp only [show ∀ m, Thn.decref W.thn me m = Thn.Dropped W.thn me m from Thn.law.decref W.thn me,
    show ∀ m, Thn.removeShutdown W.thn me m = _ from Thn.law.remove W.thn me]
  rfl
theorem run_eq (W : World S) (b : Boot) (me : Nat) (m : Mem S) : threadRun W b me m = Ran W b me m := by
  unfold threadRun Ran
  simp only [bootFree_eq, runExit_eq]
  try dsimp only
  have e : Thn.incref (W.act .waitReady m) = more (does W [.waitReady] m) := rfl
  rw [e]
  split
  · rfl
  · congr 1
    unfold Called
    by_cases h : (W.int (.call b.func b.args b.kwargs) (does W [.bind b.ts, .acquire b.ts, .count 1] (W.int (.mustExit b.ts) (more (does W [.waitReady] m))).2)).1 = 0
    · by_cases k : (W.int (.matches "SystemExit") (W.int (.call b.func b.args b.kwargs) (does W [.bind b.ts, .acquire b.ts, .count 1] (W.int (.mustExit b.ts) (more (does W [.waitReady] m))).2)).2).1 = 0
      · simp [does, World.act] at h k ⊢; simp [h, k]
      · simp [does, World.act] at h k ⊢; simp [h, k]
    · simp [does, World.act] at h ⊢; simp [h]
theorem force_eq (W : World S) (m : Mem S) : forceDone W m = Forced W m := by
  unfold forceDone Forced
  simp only [show ∀ s m, Thn.setState W.thn s m = Thn.marked W.thn s m from Thn.law.setState W.thn]; rfl
theorem failed_eq (W : World S) (m : Mem S) : startFailed W m = Failed W m := by
  unfold startFailed Failed
  rw [Thn.once_eq, show forceDone W = Forced W from funext (force_eq W)]
theorem start_eq (W : World S) (f a k : Obj) (d : Int) (me : Nat) (m : Mem S) : handleStart W f a k d me m = StartSays W f a k d me m := by
  unfold handleStart StartSays
  simp only [failed_eq, bootFree_eq]
  try dsimp only
  have e : W.act (.handle .lock) m = Thn.held W.thn m := rfl
  rw [e]
  have w : (if d ≠ 0 then THREADING_DAEMON else THREADING) = (if d = 0 then 3 else 6) := by by_cases h : d = 0 <;> simp [h, THREADING, THREADING_DAEMON]
  rw [w]
  have i : ∀ m, (if k ≠ 0 then W.act (.incref k) (W.act (.incref a) (W.act (.incref f) m)) else W.act (.incref a) (W.act (.incref f) m)) = does W ((parts f a k).map .incref) m := by
    intro m; by_cases h : k = 0 <;> simp [h, does, World.act, parts]
  rw [i]
  by_cases h : (Thn.held W.thn m).h.state = 1
  · simp only [Thn.NOT_STARTED, Thn.STARTING, Thn.RUNNING, h, ne_eq, not_true_eq_false, if_false]
    rfl
  · simp only [Thn.NOT_STARTED, h, ne_eq, not_false_eq_true, if_true]
    rfl
theorem bit10 (n : Nat) : n &&& (1 <<< 10) = 0 ↔ n.testBit 10 = false := by
  have e : n &&& (1 <<< 10) = if n.testBit 10 then 2 ^ 10 else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (1 <<< 10) = 2 ^ 10 from rfl, Nat.testBit_and, Nat.testBit_two_pow]
    by_cases h : 10 = i
    · subst h; cases n.testBit 10 <;> decide
    · have e : (2 ^ 10).testBit i = false := by rw [Nat.testBit_two_pow]; simp [h]
      cases n.testBit 10 <;> simp [h, e]
  rw [e]; cases n.testBit 10 <;> simp
theorem doStart_eq (W : World S) (f a k : Obj) (d : Int) (me : Nat) (m : Mem S) : doStart W f a k d me m = DoStart W f a k d me m := by
  unfold doStart DoStart
  simp only [start_eq, bit10]
  simp only [show ∀ m, Thn.addShutdown W.thn me m = _ from Thn.law.add W.thn me, show ∀ m, Thn.removeShutdown W.thn me m = _ from Thn.law.remove W.thn me]
  split
  · rfl
  · try dsimp only
    split
    · rfl
    · generalize StartSays W f a k d me _ = r
      by_cases h : r.1 < 0
      · rw [if_pos h, if_neg (show ¬ 0 ≤ r.1 by omega)]
      · rw [if_neg h, if_pos (show 0 ≤ r.1 by omega)]
theorem startNew_eq (W : World S) (mod : Obj) (l : List Obj) (me : Nat) (m : Mem S) : startNew W mod l me m = StartNewSays W mod l me m := by
  unfold startNew StartNewSays
  have e : W.act (.moduleState mod) m = does W [.moduleState mod] m := rfl
  rw [e]
  generalize does W [.moduleState mod] m = m
  simp only [Bool.not_eq_true', doStart_eq, show ∀ m, Thn.decref W.thn me m = Thn.Dropped W.thn me m from Thn.law.decref W.thn me, show ∀ m, Thn.new W.thn me m = Thn.New W.thn me m from Thn.law.new W.thn me, show ∀ m, Thn.getIdent W.thn m = _ from Thn.law.getIdent W.thn]
  try dsimp only
  by_cases h : l.length < 2
  · have c : checkPositional "start_new_thread" l.length 2 3 = some s!"start_new_thread expected at least 2 arguments, got {l.length}" := by
      unfold checkPositional; simp [h, show ("start_new_thread expected " ++ "at least " : String) = "start_new_thread expected at least " by decide +kernel, String.append_assoc]
      try rfl
    rw [c, if_pos h]; rfl
  · rw [if_neg h]
    by_cases g : 3 < l.length
    · have c : checkPositional "start_new_thread" l.length 2 3 = some s!"start_new_thread expected at most 3 arguments, got {l.length}" := by
        unfold checkPositional; simp [h, g, show l.length ≠ 0 by omega, String.append_assoc]
        try rfl
      rw [c, if_pos g]; rfl
    · have c : checkPositional "start_new_thread" l.length 2 3 = none := by
        unfold checkPositional; simp [h, show l.length ≠ 0 by omega, show l.length ≤ 3 by omega]
      rw [c, if_neg g]
      try dsimp only
      generalize l.getD 0 0 = f
      generalize l.getD 1 0 = a
      generalize l.getD 2 0 = k
      by_cases z : k = 0
      · subst z
        simp only [NONE, ne_eq, not_true_eq_false, if_false, if_true]
        split
        · rfl
        · split
          · rfl
          · rfl
      · simp only [NONE, ne_eq, z, not_false_eq_true, if_false, if_true]
        rfl
theorem newObject_eq (W : World S) (me : Nat) (m : Mem S) : Thn.objNew W.thn me m = NewObject W me m := Thn.law.objNew W.thn me m
theorem joinableWith_eq (W : World S) (f o : Obj) (d : Int) (me : Nat) (m : Mem S) : joinableWith W f o d me m =
    let e := W.int .emptyTuple m
    let s := DoStart W f e.1.toNat 0 d me e.2
    if e.1 = 0 then (0, e.2) else if s.1 < 0 then (0, does W [.decref e.1.toNat, .decref o] s.2) else ((o : Int), does W [.decref e.1.toNat] s.2) := by
  unfold joinableWith; simp only [doStart_eq]; rfl
theorem joinable_eq (W : World S) (mod : Obj) (me : Nat) (m : Mem S) : startJoinable W mod me m = JoinableSays W mod me m := by
  unfold startJoinable JoinableSays Prepared
  dsimp only
  have e : W.act (.moduleState mod) m = does W [.moduleState mod] m := rfl
  rw [e]
  rcases W.parse (does W [.moduleState mod] m) with ⟨_ | ⟨f, o, d⟩, m⟩
  · rfl
  · simp only [joinableWith_eq, newObject_eq, NONE]
    generalize d.getD 1 = d
    by_cases c : (W.int (.callable f) m).1 = 0
    · cases o <;> simp [c, raised, does, World.raise, World.act]
    · simp only [c, if_false]
      have go : ∀ m, (let r := W.int (.audit "_thread.start_joinable_thread" "OiO" [↑f, d, ((1 : Nat) : Int)]) m
          if r.1 < 0 then ((0 : Int), r.2) else
            if (NewObject W me r.2).1 = 0 then (0, (NewObject W me r.2).2) else
              let n := NewObject W me r.2
              let e := W.int .emptyTuple n.2
              let s := DoStart W f e.1.toNat 0 d me e.2
              if e.1 = 0 then (0, e.2) else if s.1 < 0 then (0, does W [.decref e.1.toNat, .decref n.1.toNat] s.2) else ((n.1.toNat : Int), does W [.decref e.1.toNat] s.2)) =
          (let u := W.int (.audit "_thread.start_joinable_thread" "OiO" [↑f, d, ((1 : Nat) : Int)]) m
           let n := NewObject W me u.2
           let e := W.int .emptyTuple n.2
           match (if u.1 < 0 then (none, u.2) else if n.1 = 0 then (none, n.2) else if e.1 = 0 then (none, e.2) else (some (f, n.1.toNat, d, e.1.toNat), e.2) : Option (Obj × Obj × Int × Obj) × Mem S) with
           | (none, m) => (0, m)
           | (some (f, o, d, e), m) =>
             let s := DoStart W f e 0 d me m
             if s.1 < 0 then (0, does W [.decref e, .decref o] s.2) else ((o : Int), does W [.decref e] s.2)) := by
        intro m; try dsimp only
        split
        · rfl
        · split
          · rfl
          · split <;> rfl
      rcases o with _ | o
      · simp only [Option.getD, Bool.false_eq_true, if_false, if_true, true_and, show ¬ ((1 : Int) = 0) by decide]; exact go _
      · by_cases h : o = 1
        · subst h; simp only [Option.getD, ne_eq, not_true_eq_false, Bool.false_eq_true, if_false, if_true, true_and, show ¬ ((1 : Int) = 0) by decide]; exact go _
        · simp only [Option.getD, h, ne_eq, not_false_eq_true, if_true, if_false, false_and]
          by_cases t : (W.int (.isHandle o) (W.int (.callable f) m).2).1 = 0
          · simp [t, raised, does, World.raise, World.act]
          · simp only [t, decide_false, Bool.false_eq_true, if_false]
            split
            · rfl
            · have last : ∀ e : Int × Mem S, (let s := DoStart W f e.1.toNat 0 d me e.2
                  if e.1 = 0 then ((0 : Int), e.2) else if s.1 < 0 then (0, does W [.decref e.1.toNat, .decref o] s.2) else ((o : Int), does W [.decref e.1.toNat] s.2)) =
                  (match (if e.1 = 0 then (none, e.2) else (some (f, ((o : Nat) : Int).toNat, d, e.1.toNat), e.2) : Option (Obj × Obj × Int × Obj) × Mem S) with
                   | (none, m) => (0, m)
                   | (some (f, o, d, e), m) =>
                     let s := DoStart W f e 0 d me m
                     if s.1 < 0 then (0, does W [.decref e, .decref o] s.2) else ((o : Int), does W [.decref e] s.2)) := by
                intro e; dsimp only
                by_cases z : e.1 = 0
                · simp only [z, if_true]
                · simp only [z, if_false]; rfl
              exact last _
theorem make_eq (W : World S) (mod o : Obj) (me : Nat) (m : Mem S) : makeHandle W mod o me m = MakeSays W mod o me m := by
  unfold makeHandle MakeSays
  simp only [newObject_eq]
  rfl
theorem getName_eq (W : World S) (m : Mem S) : getName W m = W.int (if (W.getName m).1.1 = 0 then .decodeFs (W.getName m).1.2 else .fromErrno (W.getName m).1.1) (W.getName m).2 := by
  unfold getName
  rcases W.getName m with ⟨⟨r, n⟩, m⟩
  by_cases h : r = 0 <;> simp [h]
theorem setName_eq (W : World S) (o : Obj) (m : Mem S) : setName W o m = SetNameSays W o m := by
  unfold setName SetNameSays setNameTo
  dsimp only
  rcases W.encode o (W.encoding m) "replace" m with ⟨_ | ⟨e, b⟩, m⟩
  · rfl
  · simp only [NAME_MAXLEN, gt_iff_lt, NONE]
    by_cases h : 15 < b.length
    · simp only [h, if_true, true_and]
      by_cases t : (W.int (.newBytes (b.take 15)) m).1 = 0
      · simp [t, does, World.act]
      · simp only [t, if_false]
        by_cases r : (W.int (.setName ((b.take 15).takeWhile (· ≠ 0))) (does W [.decref e] (W.int (.newBytes (b.take 15)) m).2)).1 = 0
        · simp [does, World.act] at r ⊢ <;> simp [r]
        · simp [does, World.act] at r ⊢ <;> simp [r]
    · have t : b.take 15 = b := List.take_of_length_le (by omega)
      simp only [h, if_false, false_and, t, Int.toNat_natCast]
      by_cases r : (W.int (.setName (b.takeWhile (· ≠ 0))) m).1 = 0
      · simp [does, World.act] at r ⊢ <;> simp [r]
      · simp [does, World.act] at r ⊢ <;> simp [r]

theorem fold_some (W : World S) (mine : Int) (i : Nat) (l : List Nat) (m : Mem S) :
    l.foldl (fun (r : Option Nat × Mem S) i =>
      let a := W.int (.identOf i) r.2
      if r.1.isSome then r else if a.1 = mine then (none, a.2) else (some i, (W.int (.increfOf i) a.2).2)) (some i, m) = (some i, m) := by
  induction l with | nil => rfl | cons _ _ h => simpa using h
theorem find_eq (W : World S) (mine : Int) (l : List Nat) (m : Mem S) : findOther W mine l m =
    l.foldl (fun (r : Option Nat × Mem S) i =>
      let a := W.int (.identOf i) r.2
      if r.1.isSome then r else if a.1 = mine then (none, a.2) else (some i, (W.int (.increfOf i) a.2).2)) (none, m) := by
  induction l generalizing m with
  | nil => rfl
  | cons i l h =>
    unfold findOther
    rw [List.foldl_cons]
    by_cases g : (W.int (.identOf i) m).1 = mine
    · simp only [g, ne_eq, not_true_eq_false, if_false, Option.isSome_none, Bool.false_eq_true, if_true]; exact h _
    · simp only [g, ne_eq, not_false_eq_true, if_true, Option.isSome_none, Bool.false_eq_true, if_false]
      exact (fold_some W mine i l _).symm
theorem other_eq (W : World S) (mine : Int) (m : Mem S) : Other W mine m =
    ((findOther W mine (W.act (.handle .headLock) m).shutdown (W.act (.handle .headLock) m)).1, W.act (.handle .headUnlock) (findOther W mine (W.act (.handle .headLock) m).shutdown (W.act (.handle .headLock) m)).2) := by
  unfold Other; rw [find_eq]; rfl
theorem loop_step (W : World S) (mine : Int) (n : Nat) (m : Mem S) : shutdownLoop W mine (n + 1) m =
    match Other W mine m with
    | (none, m) => some (1, m)
    | (some i, m) => if (W.int (.joinOf i (-1)) m).1 < 0 then some (0, (W.int (.decrefOf i) (W.int (.joinOf i (-1)) m).2).2)
      else shutdownLoop W mine n (W.int (.decrefOf i) (W.int (.joinOf i (-1)) m).2).2 := by
  rw [other_eq]
  conv => lhs; unfold shutdownLoop
  try dsimp only
  cases (findOther W mine (W.act (.handle .headLock) m).shutdown (W.act (.handle .headLock) m)).1 <;> rfl
theorem loop_eq (W : World S) (mine : Int) (m : Mem S) (r : Int × Mem S) : (∃ n, shutdownLoop W mine n m = some r) ↔ Drained W mine m r := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing m with
    | zero => simp [shutdownLoop] at h
    | succ n ih =>
      rw [loop_step] at h
      rcases e : Other W mine m with ⟨_ | i, k⟩
      · rw [e] at h; simp only [Option.some.injEq] at h; exact h ▸ .over e
      · rw [e] at h; dsimp only at h
        by_cases g : (W.int (.joinOf i (-1)) k).1 < 0
        · rw [if_pos g, Option.some.injEq] at h; exact h ▸ .broken e g
        · rw [if_neg g] at h; exact .again e (by omega) (ih _ h)
  · intro h
    induction h with
    | over e => exact ⟨1, by rw [loop_step, e]⟩
    | broken e g => exact ⟨1, by rw [loop_step, e]; dsimp only; rw [if_pos g]⟩
    | again e g _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, by rw [loop_step, e]; dsimp only; rw [if_neg (by omega)]; exact h⟩

/-- A step of the mirror and one of the law -/
def Same (f : Step S) (g : Mem (St S) → Bool × Mem (St S)) : Prop := ∀ m, (f m).1.isSome = (g m).1 ∧ (f m).2 = (g m).2
theorem goes_bad (l : List (Mem (St S) → Bool × Mem (St S))) (m : Mem (St S)) :
    l.foldl (fun (r : Int × Mem (St S)) f => if r.1 < 0 then r else (if (f r.2).1 then 0 else -1, (f r.2).2)) (-1, m) = (-1, m) := by
  induction l with | nil => rfl | cons _ _ h => simpa using h
theorem seq_cons (f : Step S) (l : List (Step S)) (g : Mem (St S) → Bool × Mem (St S)) (k : List (Mem (St S) → Bool × Mem (St S)))
    (h : Same f g) (t : ∀ m, seq l m = Goes k m) (m : Mem (St S)) : seq (f :: l) m = Goes (g :: k) m := by
  unfold Goes
  rw [List.foldl_cons]
  have := h m
  unfold seq
  rcases e : f m with ⟨_ | u, n⟩
  · rw [e] at this; simp only [Option.isSome_none] at this
    simp [← this.1, ← this.2, goes_bad]
  · rw [e] at this; simp only [Option.isSome_some] at this
    have t := t n; unfold Goes at t
    simp [← this.1, ← this.2, t]
theorem same_try (W : World (St S)) (c : Types → Call) : Same (try_ W c) (tells W c) := by
  intro m; unfold try_ tells
  by_cases h : (W.int (c m.rest.t) m).1 < 0
  · simp [h, show ¬ 0 ≤ (W.int (c m.rest.t) m).1 by omega]
  · simp [h, show 0 ≤ (W.int (c m.rest.t) m).1 by omega]
theorem same_make (W : World (St S)) (c : Call) (f : Obj → Types → Types) : Same (make W c f) (keeps W c fun t o => f o t) := by
  intro m; unfold make keeps setT
  by_cases h : (W.int c m).1 = 0 <;> simp [h]
theorem timeout_eq : timeoutMax = Binary64.F64.ofInt 9223372036 := by decide +kernel
theorem exec_eq (W : World (St S)) (mod : Obj) (m : Mem (St S)) : exec W mod m = ExecSays W mod m := by
  unfold exec ExecSays
  rw [timeout_eq]
  apply seq_cons _ _ _ _ (same_make W _ _); intro m
  apply seq_cons _ _ _ _ (same_try W _); intro m
  apply seq_cons _ _ _ _ (same_make W _ _); intro m
  apply seq_cons _ _ _ _ (same_try W _); intro m
  apply seq_cons _ _ _ _ (same_try W _); intro m
  apply seq_cons _ _ _ _ (same_make W _ _); intro m
  apply seq_cons _ _ _ _ (same_try W _); intro m
  apply seq_cons _ _ _ _ (same_make W _ _); intro m
  apply seq_cons _ _ _ _ (same_make W _ _); intro m
  apply seq_cons _ _ _ _ (same_try W _); intro m
  apply seq_cons _ _ _ _ (same_try W _); intro m
  apply seq_cons _ _ _ _ (same_make W _ _); intro m
  apply seq_cons _ _ _ _ (same_try W _); intro m
  apply seq_cons _ _ _ _ (fun m => same_try W (fun _ => _) _); intro m
  apply seq_cons _ _ _ _ (fun m => ⟨rfl, rfl⟩); intro m
  apply seq_cons _ _ _ _ (same_try W _); intro m
  rfl
theorem clearOne_eq (W : World (St S)) (g : Types → Obj) (z : Types → Types) (m : Mem (St S)) : clearOne W g z m = drops W g z m := by
  unfold clearOne drops
  by_cases h : g m.rest.t = 0 <;> simp [h, does, World.act, setT]
theorem clear_eq (W : World (St S)) (mod : Obj) (m : Mem (St S)) : clear W mod m = (0, ClearSays W mod m) := by
  unfold clear ClearSays
  simp only [clearOne_eq, show ∀ m, Thn.clearShutdown W.thn m = _ from Thn.law.clear W.thn]
  rfl

theorem law : Law (fns : Fns S) where
  bootFree := bootFree_eq
  run := run_eq
  force := force_eq
  start := start_eq
  doStart W f a k d me m _ := doStart_eq W f a k d me m
  startNew := startNew_eq
  joinable W mod me m _ := joinable_eq W mod me m
  make := make_eq
  getName := getName_eq
  setName := setName_eq
  shutdown W mod m r := loop_eq W _ _ r
  exec := exec_eq
  clear := clear_eq
  free W mod m := by show (clear W mod m).2 = _; rw [clear_eq]
  init _ _ := rfl

end PyLean.CoreLibs.Tst
