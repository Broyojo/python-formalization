import PyLean.CoreLibs.Sgh.Laws

/-! The handlers of signals, the waits with a siginfo_t and the module _signal follow their laws. -/

set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.Sgh
open PyLean.CoreLibs.Loop
variable {S : Type}

theorem obj_eq (W : World S) (c : Call) (m : M S) : W.obj c m = gives W c m := rfl
theorem act_eq (W : World S) (c : Call) (m : M S) : W.act c m = does W [c] m := rfl
theorem func_eq (i : Nat) (m : M S) : getHandler i m = func i m := by
  unfold getHandler func
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases m.hs[i]? <;> rfl
theorem tripped_eq (i : Nat) (m : M S) : m.tripped i = (m.hs.map (·.tripped)).getD i 0 := by
  unfold M.tripped
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases m.hs[i]? <;> rfl
theorem modify_eq (l : List H) (i : Nat) (f : H → H) : l.set i (f (l.getD i {})) = l.modify i f := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set, List.getElem?_modify, List.getD_eq_getElem?_getD]
  by_cases h : i = j
  · subst h
    by_cases k : i < l.length
    · simp [k]
    · simp [k, List.getElem?_eq_none (Nat.le_of_not_lt k)]
  · simp [h]
theorem put_eq (i : Nat) (f : Obj) (m : M S) : setHandler i f m = put i f m := by
  unfold setHandler put; rw [← modify_eq]
theorem mark_eq (i : Nat) (v : Int) (m : M S) : m.trip i v = mark i v m := by
  unfold M.trip mark; rw [← modify_eq]
theorem equal_eq (W : World S) (f a : Obj) : compareHandler W f a = equal W f a := by
  unfold compareHandler equal
  by_cases h : f = 0
  · simp [h]
  · by_cases k : a = 0
    · simp [k]
    · cases e : W.int f with
      | none => simp [h, k]
      | some n => simp [h, k, eq_comm, Bool.beq_eq_decide_eq]
theorem silent_eq (W : World S) (f : Obj) (m : M S) : (f = 0 ∨ f = 1 ∨ equal W f m.ign = true ∨ equal W f m.dfl = true) ↔ silent W f m = true := by
  unfold silent
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]
theorem trip_eq (W : World S) (n : Nat) (m : M S) : tripSignal W n m = Trip W n m := by
  unfold tripSignal Trip
  rw [mark_eq]
  simp only [act_eq, EAGAIN]
  have key (a : M S) : (if a.fd ≠ -1 then (if (W.ask (.write a.fd (n % 256)) a).1.r < 0 then (if (W.ask (.write a.fd (n % 256)) a).2.warn ≠ 0 ∨ (W.ask (.write a.fd (n % 256)) a).2.errno ≠ 11 then does W [.pending (W.ask (.write a.fd (n % 256)) a).2.errno] (W.ask (.write a.fd (n % 256)) a).2 else (W.ask (.write a.fd (n % 256)) a).2) else (W.ask (.write a.fd (n % 256)) a).2) else a) =
      (if a.fd = -1 then a else if (W.ask (.write a.fd (n % 256)) a).1.r < 0 ∧ ((W.ask (.write a.fd (n % 256)) a).2.warn ≠ 0 ∨ (W.ask (.write a.fd (n % 256)) a).2.errno ≠ 11) then does W [.pending (W.ask (.write a.fd (n % 256)) a).2.errno] (W.ask (.write a.fd (n % 256)) a).2 else (W.ask (.write a.fd (n % 256)) a).2) := by
    by_cases h : a.fd = -1
    · simp [h]
    · by_cases k : (W.ask (.write a.fd (n % 256)) a).1.r < 0 <;> simp [h, k]
  exact key _
theorem handle_stop (W : World S) (f : Obj) (l : List Nat) (m : M S) : l.foldl (Handle W f) (-1, m) = (-1, m) := by
  induction l with
  | nil => rfl
  | cons i l h => rw [List.foldl_cons, show Handle W f (-1, m) i = (-1, m) from rfl]; exact h
theorem handle_one (W : World S) (f : Obj) (i : Nat) (l : List Nat) (m : M S) : checkLoop W f (i :: l) m = (if (Handle W f (0, m) i).1 = 0 then checkLoop W f l (Handle W f (0, m) i).2 else Handle W f (0, m) i) := by
  conv => lhs; unfold checkLoop
  unfold Handle
  simp only [tripped_eq, mark_eq, func_eq, equal_eq, silent_eq, obj_eq, act_eq, NONE]
  generalize hn : mark i 0 m = n
  by_cases a : (m.hs.map (·.tripped)).getD i 0 = 0
  · simp only [a, if_true, or_true]
  · simp only [a, if_false, or_false, ne_eq, not_true_eq_false]
    by_cases b : silent W (func i n) n = true
    · simp only [b, if_true]; rfl
    · simp only [b, if_false, Bool.false_eq_true]
      generalize hx : (if f = 0 then gives W (.args i 1) n else if (gives W (.frameObject f) n).1 = 0 then gives W (.frameObject f) n else gives W (.args i (gives W (.frameObject f) n).1) (gives W (.frameObject f) n).2) = x
      have hy : (if f = 0 then gives W (.args i 1) n else if ¬(gives W (.frameObject f) n).1 = 0 then gives W (.args i (gives W (.frameObject f) n).1) (gives W (.frameObject f) n).2 else (0, (gives W (.frameObject f) n).2)) = x := by
        rw [← hx]
        by_cases c : f = 0
        · simp [c]
        · by_cases d : (gives W (.frameObject f) n).1 = 0
          · simp only [c, d, if_true, if_false, not_true_eq_false]; rw [← d]
          · simp only [c, d, if_true, if_false, not_false_eq_true]
      rw [hy]
      by_cases c : x.1 = 0
      · simp [c]
      · by_cases d : (gives W (.call (func i n) x.1) x.2).1 = 0
        · simp [c, d]
        · simp [c, d]; rfl
theorem loop_eq (W : World S) (f : Obj) (l : List Nat) (m : M S) : checkLoop W f l m = l.foldl (Handle W f) (0, m) := by
  induction l generalizing m with
  | nil => rfl
  | cons i l h =>
    rw [handle_one, List.foldl_cons]
    have : (Handle W f (0, m) i).1 = 0 ∨ (Handle W f (0, m) i).1 = -1 := by
      unfold Handle; dsimp only
      repeat' split
      all_goals simp
    rcases e : Handle W f (0, m) i with ⟨a, n⟩
    rw [e] at this
    rcases this with rfl | rfl
    · exact h n
    · rw [handle_stop]; rfl
theorem check_eq (W : World S) (m : M S) : checkTstate W m = Check W m := by
  unfold checkTstate Check
  dsimp only
  split
  · rfl
  · rw [loop_eq]; rfl
theorem check_neg (W : World S) (f : Obj) (l : List Nat) (m : M S) : (l.foldl (Handle W f) (0, m)).1 = 0 ∨ (l.foldl (Handle W f) (0, m)).1 = -1 := by
  induction l generalizing m with
  | nil => exact .inl rfl
  | cons i l h =>
    rw [List.foldl_cons]
    have : (Handle W f (0, m) i).1 = 0 ∨ (Handle W f (0, m) i).1 = -1 := by
      unfold Handle; dsimp only
      repeat' split
      all_goals simp
    rcases e : Handle W f (0, m) i with ⟨a, n⟩
    rw [e] at this
    rcases this with rfl | rfl
    · exact h n
    · rw [handle_stop]; exact .inr rfl

/-! No signal is lost. -/
theorem does_hs (W : World S) (q : Quiet W) (l : List Call) (m : M S) : (does W l m).hs = m.hs := by
  induction l generalizing m with
  | nil => rfl
  | cons c l h => exact (h _).trans (q c m)
theorem marked_mark (m n : M S) (i j : Nat) (h : n.hs = (mark i 0 m).hs) : marked n j ↔ marked m j ∧ j ≠ i := by
  unfold marked
  rw [h]
  unfold mark
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_modify]
  by_cases e : i = j
  · subst e; simp; cases m.hs[i]? <;> simp
  · have : j ≠ i := fun x => e x.symm
    simp only [e, if_false, this, ne_eq, not_false_eq_true, and_true]
    cases m.hs[j]? <;> simp
theorem handle_quiet (W : World S) (q : Quiet W) (f : Obj) (m : M S) (i : Nat) :
    let r := Handle W f (0, m) i
    (r.1 = 0 ∧ ∀ j, marked r.2 j ↔ marked m j ∧ j ≠ i) ∨ (r.1 = -1 ∧ r.2.isTripped = 1 ∧ marked m i ∧ ∀ j, marked r.2 j ↔ marked m j ∧ j ≠ i) := by
  intro r
  by_cases t : (m.hs.map (·.tripped)).getD i 0 = 0
  · have : r = (0, m) := if_pos (.inr t)
    rw [this]
    refine .inl ⟨rfl, fun j => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩⟩
    rintro rfl; exact h t
  · have key : (r.1 = 0 ∨ (r.1 = -1 ∧ r.2.isTripped = 1)) ∧ r.2.hs = (mark i 0 m).hs := by
      have g (c : Call) (m : M S) : (gives W c m).2.hs = m.hs := q c m
      show (_ ∨ _) ∧ _
      simp only [r]
      unfold Handle
      dsimp only
      rw [if_neg (by simpa using t)]
      repeat' split
      all_goals (refine ⟨by first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩, ?_⟩; simp only [does_hs W q, g])
    obtain ⟨a | ⟨a, b⟩, c⟩ := key
    · exact .inl ⟨a, fun j => marked_mark m _ i j c⟩
    · exact .inr ⟨a, b, t, fun j => marked_mark m _ i j c⟩
theorem fold_quiet (W : World S) (q : Quiet W) (f : Obj) (n k : Nat) (m : M S) :
    let r := (List.range' k n).foldl (Handle W f) (0, m)
    (r.1 = 0 ∧ ∀ j, marked r.2 j ↔ marked m j ∧ ¬ (k ≤ j ∧ j < k + n)) ∨
    (r.1 = -1 ∧ r.2.isTripped = 1 ∧ ∃ i, k ≤ i ∧ i < k + n ∧ marked m i ∧ ∀ j, marked r.2 j ↔ marked m j ∧ ¬ (k ≤ j ∧ j ≤ i)) := by
  induction n generalizing k m with
  | zero => exact .inl ⟨rfl, fun j => ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩⟩
  | succ n ih =>
    intro r
    have e : r = (List.range' (k + 1) n).foldl (Handle W f) (Handle W f (0, m) k) := by
      show (List.range' k (n + 1)).foldl _ _ = _
      rw [List.range'_succ, List.foldl_cons]
    have h := handle_quiet W q f m k
    rcases d : Handle W f (0, m) k with ⟨a, p⟩
    rw [d] at e h
    dsimp only at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, t, g, h⟩
    · have := ih (k + 1) p
      rw [← e] at this
      rcases this with ⟨a, b⟩ | ⟨a, b, i, c, d, g, j⟩
      · exact .inl ⟨a, fun j => by rw [b, h]; constructor <;> (rintro x; refine ⟨by first | exact x.1.1 | exact ⟨x.1, by omega⟩, by omega⟩)⟩
      · refine .inr ⟨a, b, i, by omega, by omega, ((h i).1 g).1, fun l => ?_⟩
        rw [j, h]; constructor <;> (rintro x; refine ⟨by first | exact x.1.1 | exact ⟨x.1, by omega⟩, by omega⟩)
    · rw [handle_stop] at e
      rw [e]
      exact .inr ⟨rfl, t, k, by omega, by omega, g, fun j => by rw [h]; constructor <;> (rintro x; exact ⟨x.1, by omega⟩)⟩
theorem all_eq : all = List.range' 1 64 := by decide
theorem mem_all (i : Nat) : i ∈ all ↔ 1 ≤ i ∧ i < 65 := by rw [all_eq, List.mem_range']; constructor <;> intro h <;> first | (obtain ⟨j, a, b⟩ := h; omega) | exact ⟨i - 1, by omega, by omega⟩
theorem none_lost (W : World S) (m : M S) (q : Quiet W) (t : m.isTripped ≠ 0) : NoneLost m (checkTstate W m) := by
  rw [check_eq]
  unfold Check
  dsimp only
  rw [if_neg t, all_eq]
  have e (j : Nat) : marked (gives W .frame { m with isTripped := 0 }).2 j ↔ marked m j := by
    unfold marked; rw [show (gives W .frame { m with isTripped := 0 }).2.hs = m.hs from q _ _]
  rcases fold_quiet W q (gives W .frame { m with isTripped := 0 }).1 64 1 (gives W .frame { m with isTripped := 0 }).2 with ⟨a, b⟩ | ⟨a, b, i, c, d, g, j⟩
  · refine .inl ⟨a, fun i h => ?_⟩
    rw [b]; have := (mem_all i).1 h; omega
  · refine .inr ⟨a, b, i, (mem_all i).2 ⟨c, d⟩, (e i).1 g, fun l h => ?_⟩
    have := (mem_all l).1 h
    rw [j, e]; constructor <;> (rintro x; exact ⟨x.1, by omega⟩)
theorem bit_eq (n i : Nat) : (n.testBit i = true) ↔ n / 2 ^ i % 2 = 1 := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp
theorem check_sign (W : World S) (m : M S) : (Check W m).1 = 0 ∨ (Check W m).1 = -1 := by
  unfold Check; dsimp only; split
  · exact .inl rfl
  · exact check_neg ..
theorem checkSignals_eq (W : World S) (m : M S) : checkSignals W m = CheckSignals W m := by
  unfold checkSignals CheckSignals
  simp only [bit_eq, check_eq, act_eq, show (2 ^ 4 : Nat) = 16 from rfl, show (2 ^ 3 : Nat) = 8 from rfl]
  rw [show (if (W.ask .breaker m).1.a.toNat / 16 % 2 = 1 then does W [.runGC] (does W [.unsetGC] (W.ask .breaker m).2) else (W.ask .breaker m).2) = (if (W.ask .breaker m).1.a.toNat / 16 % 2 = 1 then does W [.unsetGC, .runGC] (W.ask .breaker m).2 else (W.ask .breaker m).2) from rfl]
  generalize (if (W.ask .breaker m).1.a.toNat / 16 % 2 = 1 then does W [.unsetGC, .runGC] (W.ask .breaker m).2 else (W.ask .breaker m).2) = g
  by_cases b : (W.ask .breaker m).1.a.toNat / 8 % 2 = 1
  · simp only [b, if_true, true_and, decide_eq_true_eq]
    split
    · rfl
    · by_cases h : (W.ask .canHandle (does W [.remote] (W.ask .raiseAsync g).2)).1.r = 0
      · simp only [h, ne_eq, not_true_eq_false, if_false, if_true]
      · simp only [h, ne_eq, not_false_eq_true, if_false, if_true]; split <;> rfl
  · simp only [b, if_false, false_and, Bool.false_eq_true]
    by_cases h : (W.ask .canHandle (does W [.remote] g)).1.r = 0
    · simp only [h, ne_eq, not_true_eq_false, if_false, if_true]
    · simp only [h, ne_eq, not_false_eq_true, if_false, if_true]; split <;> rfl

theorem signal_eq (W : World S) (o : Obj) (n : Int) (h : Obj) (m : M S) : signal W o n h m = Signal W o n h m := by
  unfold signal Signal World.fail
  simp only [check_eq, equal_eq, func_eq, put_eq, act_eq, NONE]
  split
  · rfl
  · by_cases k : 1 ≤ n ∧ n ≤ 64
    · rw [if_neg (by omega), if_neg (show ¬¬(1 ≤ n ∧ n ≤ 64) from fun x => x k)]
      have set (a : Act) (m : M S) : (match some a with
          | none => ((0 : Obj), does W [.raise "TypeError" "signal handler must be signal.SIG_IGN, signal.SIG_DFL, or a callable object"] m)
          | some func' => if (Check W m).1 ≠ 0 then (0, (Check W m).2) else
            if (W.ask (.setsig n.toNat func') (Check W m).2).1.r = -1 then (0, does W [.fromErrno (W.ask (.setsig n.toNat func') (Check W m).2).2.errno] (W.ask (.setsig n.toNat func') (Check W m).2).2)
            else if func n.toNat (W.ask (.setsig n.toNat func') (Check W m).2).2 ≠ 0 then (func n.toNat (W.ask (.setsig n.toNat func') (Check W m).2).2, put n.toNat h (does W [.incref h] (W.ask (.setsig n.toNat func') (Check W m).2).2))
              else (1, put n.toNat h (does W [.incref h] (W.ask (.setsig n.toNat func') (Check W m).2).2))) =
          (if (Check W m).1 ≠ 0 then (0, (Check W m).2)
            else if (W.ask (.setsig n.toNat a) (Check W m).2).1.r = -1 then (0, does W [.fromErrno (W.ask (.setsig n.toNat a) (Check W m).2).2.errno] (W.ask (.setsig n.toNat a) (Check W m).2).2)
            else (if func n.toNat (W.ask (.setsig n.toNat a) (Check W m).2).2 = 0 then 1 else func n.toNat (W.ask (.setsig n.toNat a) (Check W m).2).2, put n.toNat h (does W [.incref h] (W.ask (.setsig n.toNat a) (Check W m).2).2))) := by
        dsimp only
        split
        · rfl
        · split
          · rfl
          · by_cases z : func n.toNat (W.ask (.setsig n.toNat a) (Check W m).2).2 = 0
            · simp only [z, ne_eq, not_true_eq_false, if_false, if_true]
            · simp only [z, ne_eq, not_false_eq_true, if_false, if_true]
      by_cases a : (W.ask (.callable h) (W.ask .canHandle (does W [.moduleState o] m)).2).1.r = 0
      · simp only [a, ne_eq, not_true_eq_false, if_false]
        by_cases b : equal W h (W.ask (.callable h) (W.ask .canHandle (does W [.moduleState o] m)).2).2.mign = true
        · simp only [b, if_true]; exact set .ign _
        · simp only [b, if_false, Bool.false_eq_true]
          by_cases c : equal W h (W.ask (.callable h) (W.ask .canHandle (does W [.moduleState o] m)).2).2.mdfl = true
          · simp only [c, if_true]; exact set .dfl _
          · simp only [c, if_false, Bool.false_eq_true]
      · simp only [a, ne_eq, not_false_eq_true, if_true]; exact set .handler _
    · rw [if_pos (by omega), if_pos k]
theorem wakeup_eq (W : World S) (o : Obj) (w : Int) (m : M S) : setWakeupFd W o w m = SetWakeup W o w m := by
  unfold setWakeupFd SetWakeup World.fail
  simp only [act_eq, obj_eq]
  by_cases f : (W.ask (.asInt o) m).1.r = -1
  · simp only [f, if_true, true_and, decide_eq_true_eq, ne_eq, not_true_eq_false, if_false]
  · simp only [f, if_false, false_and, Bool.false_eq_true, ne_eq, not_false_eq_true, if_true]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          all_goals first | rfl | (rename_i h; exact (if_neg h).symm) | (rename_i h; exact (if_pos (Decidable.not_not.1 h)).symm)
theorem interruptEx_eq (W : World S) (n : Int) (m : M S) : setInterruptEx W n m = InterruptEx W n m := by
  unfold setInterruptEx InterruptEx
  simp only [equal_eq, func_eq, trip_eq]
  by_cases h : 1 ≤ n ∧ n ≤ 64
  · rw [if_neg (by omega), if_neg (show ¬¬(1 ≤ n ∧ n ≤ 64) from fun x => x h)]
    cases equal W (func n.toNat m) m.ign <;> cases equal W (func n.toNat m) m.dfl <;> rfl
  · rw [if_pos (by omega), if_pos h]
theorem interrupted_eq (W : World S) (m : M S) : interruptOccurred W m = Interrupted W m := by
  unfold interruptOccurred Interrupted
  simp only [tripped_eq, mark_eq, SIGINT]
  split
  · rename_i h; rw [if_pos (.inl h)]
  · rename_i h
    split
    · rename_i k; rw [if_pos (.inr k)]
    · rename_i k; rw [if_neg fun x => x.elim h k]
theorem marks_eq (l : List Nat) (m : M S) : l.foldl (fun m i => m.trip i 0) m = { m with hs := m.hs.mapIdx fun i h => if i ∈ l then ⟨0, h.func⟩ else h } := by
  induction l generalizing m with
  | nil =>
    have : (m.hs.mapIdx fun i h => if i ∈ ([] : List Nat) then ⟨0, h.func⟩ else h) = m.hs := by apply List.ext_getElem?; intro j; simp
    rw [this]; rfl
  | cons a l h =>
    rw [List.foldl_cons, h, mark_eq]
    unfold mark
    congr 1
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_mapIdx, List.getElem?_modify]
    cases m.hs[j]? with
    | none => rfl
    | some x =>
      by_cases e : a = j
      · subst e; simp
      · have : j ≠ a := fun x => e x.symm
        simp [e, this]
theorem unmark_eq (m : M S) : signals.foldl (fun m i => m.trip i 0) m = unmark m := by
  rw [marks_eq]
  unfold unmark
  congr 2
  funext i h
  have : i ∈ signals ↔ 1 ≤ i ∧ i ≤ 64 := (mem_all i).trans (by omega)
  simp only [this]
theorem fork_eq (m : M S) : clearPending m = AfterFork m := by
  unfold clearPending AfterFork
  rw [unmark_eq]; rfl
theorem install_eq (W : World S) (m : M S) : installHandlers W m = Install W m := rfl
theorem init_eq (W : World S) (i : Int) (m : M S) : init W i m = Init W i m := by
  unfold init Init
  simp only [obj_eq, unmark_eq, install_eq]
  split
  · rename_i h; rw [h]
  · split
    · rename_i h; rw [h]
    · by_cases z : i = 0
      · simp only [z, ne_eq, not_true_eq_false, if_false, if_true]
      · simp only [z, ne_eq, not_false_eq_true, if_false, if_true]; split <;> rfl
theorem drop_eq (W : World S) (o : Obj) (m : M S) : xdecref W o m = does W (drop o) m := by
  unfold xdecref drop; split <;> rfl
theorem does_append (W : World S) (a b : List Call) (m : M S) : does W (a ++ b) m = does W b (does W a m) := List.foldl_append ..
theorem fini_eq (W : World S) (m : M S) : fini W m = Fini W m := by
  unfold fini Fini
  have : finiOne W = fun (m : M S) (i : Nat) => does W ((if silent W (func i m) m then [] else [.setsig i .dfl]) ++ drop (func i m)) (put i 0 (mark i 0 m)) := by
    funext m i
    unfold finiOne
    simp only [drop_eq, func_eq, put_eq, mark_eq, equal_eq, does_append, act_eq]
    congr 1
    have d : (put i 0 (mark i 0 m)).dfl = m.dfl := rfl
    have g : (put i 0 (mark i 0 m)).ign = m.ign := rfl
    rw [d, g]
    by_cases s : silent W (func i m) m = true
    · rw [if_pos s]
      refine (if_neg ?_).trans rfl
      · have := (silent_eq W (func i m) m).2 s
        simp only [NONE] at this ⊢
        rintro ⟨a, b, c, e⟩
        simp only [Bool.not_eq_true', Bool.not_eq_true] at c e
        rcases this with x | x | x | x
        · exact a x
        · exact b x
        · rw [x] at e; simp at e
        · rw [x] at c; simp at c
    · have : ¬ _ := fun x => s ((silent_eq W (func i m) m).1 x)
      simp only [not_or, Bool.not_eq_true] at this
      rw [if_neg s]
      refine (if_pos ?_).trans rfl
      simp [this, NONE]
  rw [this]
  simp only [drop_eq]
  rfl
theorem constants_eq (W : World S) (o : Obj) (m : M S) : addConstants W o constants m = Constants W o m := by
  have stop (l : List (String × Int)) (m : M S) : l.foldl (fun r c => let a := W.ask (.intConst o c.1 c.2) r.2; if r.1 ≠ 0 then r else ((if a.1.r < 0 then -1 else 0 : Int), a.2)) (-1, m) = (-1, m) := by
    induction l with
    | nil => rfl
    | cons c l h => rw [List.foldl_cons]; exact h
  have (l : List (String × Int)) (m : M S) : addConstants W o l m = l.foldl (fun r c => let a := W.ask (.intConst o c.1 c.2) r.2; if r.1 ≠ 0 then r else (if a.1.r < 0 then -1 else 0, a.2)) (0, m) := by
    induction l generalizing m with
    | nil => rfl
    | cons c l h =>
      rcases c with ⟨n, v⟩
      unfold addConstants
      rw [List.foldl_cons]
      simp only [ne_eq, not_true_eq_false, if_false]
      split
      · exact (stop l _).symm
      · exact h _
  exact this constants m
attribute [local irreducible] constants table
theorem getSet_eq (W : World S) (d : Obj) (m : M S) : getSetHandlers W d m = GetSet W d m := by
  unfold getSetHandlers GetSet
  have : getSetOne W = fun (m : M S) (i : Nat) =>
      let g := W.ask (.getsig i) m
      let f := if g.1.r = 0 then g.2.dfl else if g.1.r = 1 then g.2.ign else 1
      does W (drop (func i g.2)) (put i f (does W [.incref f] g.2)) := by
    funext m i
    unfold getSetOne
    simp only [drop_eq, func_eq, put_eq, act_eq, NONE]
  rw [this, show signals = all from rfl]
  simp only [func_eq, put_eq, act_eq, obj_eq, SIGINT]
  have key (a : M S) : (if func 2 a = a.dfl then (if (gives W (.getItem d "default_int_handler") a).1 = 0 then ((-1 : Int), (gives W (.getItem d "default_int_handler") a).2) else (0, does W [.setsig 2 .handler] (does W [.decref (func 2 a)] (put 2 (gives W (.getItem d "default_int_handler") a).1 (gives W (.getItem d "default_int_handler") a).2)))) else (0, a)) =
      (if func 2 a ≠ a.dfl then (0, a) else if (gives W (.getItem d "default_int_handler") a).1 = 0 then (-1, (gives W (.getItem d "default_int_handler") a).2) else (0, does W [.decref a.dfl, .setsig 2 .handler] (put 2 (gives W (.getItem d "default_int_handler") a).1 (gives W (.getItem d "default_int_handler") a).2))) := by
    by_cases h : func 2 a = a.dfl
    · simp only [h, ne_eq, not_true_eq_false, if_false, if_true]; rfl
    · simp only [h, ne_eq, not_false_eq_true, if_false, if_true]
  exact key _
theorem execTypes_eq (W : World S) (o d : Obj) (m : M S) : execTypes W o d m = ExecTypes W o d m := by
  unfold execTypes ExecTypes
  simp only [obj_eq, getSet_eq]
  have key (p : Ans × M S) : (if p.1.r ≠ 0 then (if (GetSet W d p.2).1 < 0 then ((-1 : Int), (GetSet W d p.2).2) else (0, (GetSet W d p.2).2)) else (0, p.2)) = (if p.1.r = 0 then (0, p.2) else (if (GetSet W d p.2).1 < 0 then -1 else 0, (GetSet W d p.2).2)) := by
    by_cases h : p.1.r = 0
    · simp only [h, ne_eq, not_true_eq_false, if_false, if_true]
    · simp only [h, ne_eq, not_false_eq_true, if_false, if_true]; split <;> rfl
  split
  · rename_i h; rw [h]
  · split
    · rfl
    · exact key _
theorem execDict_eq (W : World S) (o : Obj) (m : M S) : execDict W o m = ExecItems W o m := by
  unfold execDict ExecItems
  simp only [obj_eq, execTypes_eq]
theorem exec_eq (W : World S) (o : Obj) (m : M S) : exec W o m = Exec W o m := by
  unfold exec Exec
  simp only [obj_eq, act_eq, constants_eq, execDict_eq]
  split
  · rename_i h; rw [h]
  · rfl
theorem fill_eq (W : World S) (i : Info) (m : M S) : fill W i m = Fill W i m := by
  unfold fill Fill
  simp only [obj_eq, act_eq]
  by_cases h : (gives W (.structNew m.info) m).1 = 0
  · simp only [h, if_true]
  · simp only [h, if_false]
    have key (a b : M S) (e : a = b) : (if (W.ask .occurred a).1.r ≠ 0 then ((0 : Obj), does W [.decref (gives W (.structNew m.info) m).1] (W.ask .occurred a).2) else ((gives W (.structNew m.info) m).1, (W.ask .occurred a).2)) =
        (if (W.ask .occurred b).1.r = 0 then ((gives W (.structNew m.info) m).1, (W.ask .occurred b).2) else (0, does W [.decref (gives W (.structNew m.info) m).1] (W.ask .occurred b).2)) := by
      subst e
      by_cases k : (W.ask .occurred a).1.r = 0 <;> simp [k]
    exact key _ _ rfl
theorem waitinfo_eq (W : World S) (o : Obj) (k : Nat) (m : M S) (r : Obj × M S) : (∃ n, sigwaitinfo W n o k m = some r) ↔ ∃ q, Runs (InfoTurn W k) m q ∧ r = Filled W o q := by
  let g (x : (Int × Int × Info) × M S) : Option Info × M S := if x.1.1 = -1 then (none, if x.1.2.1 = 0 then does W [.fromErrno x.2.errno] x.2 else x.2) else (some x.1.2.2, x.2)
  have h (s : M S) : InfoTurn W k s = (waitinfoTurn W k s).map id g := by
    unfold InfoTurn waitinfoTurn
    simp only [act_eq, checkSignals_eq, EINTR]
    by_cases a : (W.ask (.sigwaitinfo k) (does W [.detach] s)).1.r = -1
    · simp only [a, ne_eq, not_true_eq_false, if_false, true_and]
      by_cases b : (does W [.attach] (W.ask (.sigwaitinfo k) (does W [.detach] s)).2).errno = 4
      · simp only [b, not_true_eq_false, if_false, if_true]
        split
        · rfl
        · rename_i c; simp [g, c, Sum.map]
      · simp [b, g, a, Sum.map]
    · simp [a, g, Sum.map]
  rw [← map_iff]
  apply exists_congr
  intro n
  rw [turns_map (step := waitinfoTurn W k) (g := g) h, Option.map_map]
  unfold sigwaitinfo
  apply Eq.to_iff
  congr 2
  funext ⟨⟨a, b, c⟩, m⟩
  by_cases x : a = -1
  · by_cases y : b = 0 <;> simp [g, x, y, Filled, act_eq]
  · simp [g, x, Filled, fill_eq, act_eq]
theorem timed_eq (W : World S) (k : Nat) (d : Int) (p : Int × M S) : timedwaitTurn W k d p = TimedTurn W k d p := by
  unfold timedwaitTurn TimedTurn
  simp only [act_eq, checkSignals_eq, EINTR, EAGAIN, NONE]
  have key (w : Ans × M S) (q : M S) : (if w.1.r ≠ -1 then Sum.inr (.inr w.1.info, q) else if q.errno ≠ 4 then (if q.errno = 11 then .inr (.inl 1, q) else .inr (.inl 0, does W [.fromErrno q.errno] q)) else if (CheckSignals W q).1 ≠ 0 then .inr (.inl 0, (CheckSignals W q).2) else if (W.ask (.deadlineGet d) (CheckSignals W q).2).1.a < 0 then .inr (.inr w.1.info, (W.ask (.deadlineGet d) (CheckSignals W q).2).2) else .inl ((W.ask (.deadlineGet d) (CheckSignals W q).2).1.a, (W.ask (.deadlineGet d) (CheckSignals W q).2).2)) =
      (if w.1.r ≠ -1 then Sum.inr (.inr w.1.info, q) else if q.errno = 11 then .inr (.inl 1, q) else if q.errno ≠ 4 then .inr (.inl 0, does W [.fromErrno q.errno] q) else if (CheckSignals W q).1 ≠ 0 then .inr (.inl 0, (CheckSignals W q).2) else if 0 ≤ (W.ask (.deadlineGet d) (CheckSignals W q).2).1.a then .inl ((W.ask (.deadlineGet d) (CheckSignals W q).2).1.a, (W.ask (.deadlineGet d) (CheckSignals W q).2).2) else .inr (.inr w.1.info, (W.ask (.deadlineGet d) (CheckSignals W q).2).2) : (Int × M S) ⊕ (Obj ⊕ Info) × M S) := by
    by_cases b : w.1.r = -1
    · by_cases x : q.errno = 11
      · simp [b, x]
      · by_cases y : q.errno = 4
        · by_cases z : (CheckSignals W q).1 = 0
          · by_cases u : (W.ask (.deadlineGet d) (CheckSignals W q).2).1.a < 0
            · simp [b, y, z, u, show ¬ 0 ≤ (W.ask (.deadlineGet d) (CheckSignals W q).2).1.a by omega]
            · simp [b, y, z, u, show 0 ≤ (W.ask (.deadlineGet d) (CheckSignals W q).2).1.a by omega]
          · simp [b, y, z]
        · simp [b, x, y]
    · simp [b]
  by_cases a : (W.ask (.asTimespec p.1) p.2).1.r < 0
  · exact (if_pos a).trans (if_pos a).symm
  · exact (if_neg a).trans ((key _ _).trans (if_neg a).symm)
theorem timedwait_eq (W : World S) (o : Obj) (k : Nat) (t : Obj) (m : M S) (r : Obj × M S) : (∃ n, sigtimedwait W n o k t m = some r) ↔ TimedSays W o k t m r := by
  unfold sigtimedwait TimedSays World.fail
  dsimp only
  split
  · simp [eq_comm]
  · split
    · simp [eq_comm, act_eq]
    · rw [← map_iff, show timedwaitTurn W k = TimedTurn W k from funext fun d => funext (timed_eq W k d)]
      apply exists_congr
      intro n
      apply Eq.to_iff
      congr 2
      funext ⟨a, m⟩
      cases a with
      | inl a => rfl
      | inr a => exact fill_eq ..
theorem mask_eq (W : World S) (i : Obj) (p : Nat × M S) : converterTurn W i p = MaskTurn W i p := by
  unfold converterTurn MaskTurn
  simp only [act_eq, obj_eq, EINVAL]
  by_cases a : (gives W (.next i) p.2).1 = 0
  · simp only [a, if_true]
  · simp only [a, if_false]
    have key (n : Ans × M S) (d : M S) : (if n.1.a ≤ 0 ∨ n.1.a ≥ 65 then
          Sum.inr (none, if (if n.1.b ≠ 0 ∨ n.1.a ≠ -1 then (true, d) else (decide ((W.ask .occurred d).1.r = 0), (W.ask .occurred d).2)).1 = true then does W [.raise "ValueError" s!"signal number {n.1.a} out of range [1; 64]"] (if n.1.b ≠ 0 ∨ n.1.a ≠ -1 then (true, d) else (decide ((W.ask .occurred d).1.r = 0), (W.ask .occurred d).2)).2 else (if n.1.b ≠ 0 ∨ n.1.a ≠ -1 then (true, d) else (decide ((W.ask .occurred d).1.r = 0), (W.ask .occurred d).2)).2)
        else if (W.ask (.addSig n.1.a) d).1.r = 0 then .inl (p.1 ||| 2 ^ (n.1.a.toNat - 1), (W.ask (.addSig n.1.a) d).2)
        else if (W.ask (.addSig n.1.a) d).2.errno ≠ 22 then .inr (none, does W [.fromErrno (W.ask (.addSig n.1.a) d).2.errno] (W.ask (.addSig n.1.a) d).2)
        else if (W.ask (.warn s!"invalid signal number {n.1.a}, please use valid_signals()") (W.ask (.addSig n.1.a) d).2).1.r ≠ 0 then .inr (none, (W.ask (.warn s!"invalid signal number {n.1.a}, please use valid_signals()") (W.ask (.addSig n.1.a) d).2).2)
        else .inl (p.1, (W.ask (.warn s!"invalid signal number {n.1.a}, please use valid_signals()") (W.ask (.addSig n.1.a) d).2).2)) =
        (if 1 ≤ n.1.a ∧ n.1.a ≤ 64 then
          (if (W.ask (.addSig n.1.a) d).1.r = 0 then .inl (p.1 ||| 2 ^ (n.1.a.toNat - 1), (W.ask (.addSig n.1.a) d).2)
          else if (W.ask (.addSig n.1.a) d).2.errno ≠ 22 then .inr (none, does W [.fromErrno (W.ask (.addSig n.1.a) d).2.errno] (W.ask (.addSig n.1.a) d).2)
          else if (W.ask (.warn ("invalid signal number " ++ toString n.1.a ++ ", please use valid_signals()")) (W.ask (.addSig n.1.a) d).2).1.r = 0 then .inl (p.1, (W.ask (.warn ("invalid signal number " ++ toString n.1.a ++ ", please use valid_signals()")) (W.ask (.addSig n.1.a) d).2).2)
          else .inr (none, (W.ask (.warn ("invalid signal number " ++ toString n.1.a ++ ", please use valid_signals()")) (W.ask (.addSig n.1.a) d).2).2))
        else if n.1.a = -1 ∧ n.1.b = 0 then .inr (none, if (W.ask .occurred d).1.r = 0 then does W [.raise "ValueError" ("signal number " ++ toString n.1.a ++ " out of range [1; 64]")] (W.ask .occurred d).2 else (W.ask .occurred d).2)
        else .inr (none, does W [.raise "ValueError" ("signal number " ++ toString n.1.a ++ " out of range [1; 64]")] d) : (Nat × M S) ⊕ Option Nat × M S) := by
      have t1 : (s!"signal number {n.1.a} out of range [1; 64]") = "signal number " ++ toString n.1.a ++ " out of range [1; 64]" := rfl
      have t2 : (s!"invalid signal number {n.1.a}, please use valid_signals()") = "invalid signal number " ++ toString n.1.a ++ ", please use valid_signals()" := rfl
      rw [t1, t2]
      generalize "signal number " ++ toString n.1.a ++ " out of range [1; 64]" = T
      generalize "invalid signal number " ++ toString n.1.a ++ ", please use valid_signals()" = U
      by_cases a : 1 ≤ n.1.a ∧ n.1.a ≤ 64
      · rw [if_neg (by omega), if_pos a]
        by_cases b : (W.ask (.addSig n.1.a) d).1.r = 0
        · simp only [b, if_true]
        · by_cases c : (W.ask (.addSig n.1.a) d).2.errno = 22
          · by_cases e : (W.ask (.warn U) (W.ask (.addSig n.1.a) d).2).1.r = 0 <;> simp only [b, c, e, ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false]
          · simp only [b, c, ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false]
      · rw [if_pos (by omega), if_neg a]
        by_cases b : n.1.a = -1 ∧ n.1.b = 0
        · rw [if_neg (show ¬ (n.1.b ≠ 0 ∨ n.1.a ≠ -1) by omega), if_pos b]
          simp only [decide_eq_true_eq]
        · rw [if_pos (show n.1.b ≠ 0 ∨ n.1.a ≠ -1 by omega), if_neg b]
          simp only [if_true]
    exact key _ _
theorem converter_eq (W : World S) (o : Obj) (m : M S) (r : Option Nat × M S) : (∃ n, sigsetConverter W n o m = some r) ↔ MaskSays W o m r := by
  unfold sigsetConverter MaskSays
  simp only [obj_eq, act_eq]
  by_cases h1 : (W.ask .emptyset m).1.r < 0
  · simp only [h1, if_true]; simp [eq_comm]
  · simp only [h1, if_false]
    by_cases h2 : (gives W (.iter o) (W.ask .emptyset m).2).1 = 0
    · simp only [h2, if_true]; simp [eq_comm]
    · simp only [h2, if_false]
      rw [← map_iff, show converterTurn W _ = MaskTurn W _ from funext (mask_eq W _)]
      apply exists_congr
      intro n
      apply Eq.to_iff
      congr 2

set_option maxRecDepth 8000 in
theorem law : Law (fns : Fns S) := by
  constructor
  case get =>
    exact func_eq
  case set =>
    exact put_eq
  case compare =>
    intro W f a
    show compareHandler W f a = true ↔ _
    rw [equal_eq]; unfold equal
    cases e : W.int f with
    | none => simp
    | some n =>
      constructor
      · intro h; simp at h; exact ⟨n, h.1.1, h.1.2, rfl, h.2.symm⟩
      · rintro ⟨k, a, b, c, d⟩; simp at c; subst c; simp [a, b, d]
  case report =>
    intro _ _ _
    exact rfl
  case trip =>
    exact trip_eq
  case handler =>
    intro W n m
    show signalHandler W n m = _; unfold signalHandler; rw [trip_eq]
  case signal =>
    exact signal_eq
  case getsignal =>
    intro W n m
    show getsignal W n m = _
    unfold getsignal World.fail
    simp only [func_eq, act_eq, NONE]
    by_cases h : 1 ≤ n ∧ n ≤ 64
    · rw [if_neg (by omega), if_pos h]
      by_cases z : func n.toNat m = 0
      · simp only [z, ne_eq, not_true_eq_false, if_false, if_true]
      · simp only [z, ne_eq, not_false_eq_true, if_false, if_true]
    · rw [if_pos (by omega), if_neg h]
  case setWakeup =>
    exact wakeup_eq
  case capiWakeup =>
    intro fd m
    show capiSetWakeupFd fd m = _
    unfold capiSetWakeupFd
    by_cases h : fd < 0
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]
  case checkSignals =>
    exact checkSignals_eq
  case checkTstate =>
    exact check_eq
  case noneLost =>
    exact none_lost
  case checkPrivate =>
    exact check_eq
  case interruptEx =>
    exact interruptEx_eq
  case interrupt =>
    intro W m
    show (setInterruptEx W 2 m).2 = _; rw [interruptEx_eq]
  case occurred =>
    exact interrupted_eq
  case capiOccurred =>
    exact interrupted_eq
  case clearPending =>
    exact fork_eq
  case afterFork =>
    exact fork_eq
  case isMain =>
    intro _ _
    exact rfl
  case install =>
    exact install_eq
  case restore =>
    intro _ _
    exact rfl
  case init =>
    intro W i m
    show init W i m = _; exact init_eq W i m
  case fini =>
    intro W m
    simp only [fns]; exact fini_eq W m
  case constants =>
    intro W o m
    show addConstants W o Sgh.constants m = _; exact constants_eq W o m
  case getSet =>
    intro W d m
    simp only [fns]; exact getSet_eq W d m
  case exec =>
    intro W o m
    show exec W o m = _; exact exec_eq W o m
  case clear =>
    intro W o m
    show clear W o m = _; unfold clear; simp only [drop_eq]; rfl
  case free =>
    intro W o m
    show (clear W o m).2 = _; unfold clear; simp only [drop_eq]; rfl
  case initModule =>
    intro _ _
    exact rfl
  case fill =>
    exact fill_eq
  case waitinfo =>
    exact waitinfo_eq
  case timedwait =>
    exact timedwait_eq
  case converter =>
    exact converter_eq


end PyLean.CoreLibs.Sgh
