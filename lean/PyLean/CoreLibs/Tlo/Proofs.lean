import PyLean.CoreLibs.Tlo.Laws

/-! The functions of _thread._local follow their laws. -/

namespace PyLean.CoreLibs.Tlo
variable {O E S : Type}

theorem dummies_eq (W : World O E S) (m : Mem O S) : localdummies W m = dummies W m := by
  obtain ⟨int, obj, find, act, getExc, setExc, hasInit, exact_⟩ := W
  unfold localdummies dummies DUMMY
  cases h : m.key with
  | some k => simp
  | none =>
    dsimp only
    generalize obj (.alloc "_thread._localdummy") m = a; obtain ⟨_ | a, m1⟩ := a
    · simp
    · dsimp only
      generalize obj (.alloc "_thread._localdummy") _ = b; obtain ⟨_ | b, m2⟩ := b <;> simp
theorem watch_law (W : World O E S) (self : O) (m : Mem O S) : WatchSays W self m (sentinelWr W self m) := by
  obtain ⟨int, obj, find, act, getExc, setExc, hasInit, exact_⟩ := W
  unfold WatchSays sentinelWr; dsimp only
  generalize obj (.weakref (some self) none) m = a; obtain ⟨_ | a, m1⟩ := a
  · rfl
  · dsimp only
    generalize obj (.pair a m1.key) m1 = a; obtain ⟨_ | a, m2⟩ := a
    · rfl
    · dsimp only
      generalize obj (.clearLocals a) m2 = a; obtain ⟨_ | a, m3⟩ := a <;> rfl
theorem undo_eq (W : World O E S) (self : O) (m : Mem O S) : undo W self m = takenOut W self m := by
  have e : ("Exception ignored while " ++ "deleting thread local of" ++ " %R" : String) = "Exception ignored while deleting thread local of %R" := by decide +kernel
  unfold undo takenOut report; dsimp only
  simp only [toString]; rw [e]
theorem uninit_eq (W : World O E S) (self wr : O) (m : Mem O S) : uninit W self wr m = takenOutBoth W self wr m := by
  have e : ("Exception ignored while " ++ "deleting thread local of" ++ " %R" : String) = "Exception ignored while deleting thread local of %R" := by decide +kernel
  have e2 : ("Exception ignored while " ++ "discarding thread watchdog of" ++ " %R" : String) = "Exception ignored while discarding thread watchdog of %R" := by decide +kernel
  unfold uninit takenOutBoth report; dsimp only
  simp only [toString]; rw [e, e2]
theorem made_law (W : World O E S) (self : O) (m : Mem O S) : MadeSays W self m (localsdict W self m) := by
  obtain ⟨int, obj, find, act, getExc, setExc, hasInit, exact_⟩ := W
  unfold MadeSays localsdict
  rw [dummies_eq]
  dsimp only
  generalize dummies _ m = a; obtain ⟨r, m1⟩ := a
  dsimp only
  split
  · rfl
  · generalize obj .newDict m1 = b
    obtain ⟨_ | d, m2⟩ := b
    · rfl
    · dsimp only
      generalize int (.setItem m2.dicts m2.key d) m2 = c; obtain ⟨r, m3⟩ := c
      dsimp only
      split
      · rfl
      · refine ⟨_, watch_law _ self m3, ?_⟩
        generalize sentinelWr _ self m3 = w; obtain ⟨_ | x, m4⟩ := w
        · simp only [undo_eq]
        · dsimp only
          generalize int (.add m4.dogs x) m4 = e; obtain ⟨r, m5⟩ := e
          dsimp only
          split
          · rw [undo_eq]
          · rfl
theorem given_eq (W : World O E S) (args kw : Option O) (m : Mem O S) : arguments W args kw m = given W args kw m := by
  obtain ⟨int, obj, find, act, getExc, setExc, hasInit, exact_⟩ := W
  have k : ∀ o m, truth ⟨int, obj, find, act, getExc, setExc, hasInit, exact_⟩ o 0 m = (match o with | none => (0, m) | some o => int (.isTrue o) m) := by intro o m; cases o <;> rfl
  unfold arguments given
  cases hasInit with
  | true => rfl
  | false =>
    dsimp only
    rw [k]
    cases args with
    | none => simp only [k]; rfl
    | some a =>
      dsimp only
      by_cases c : (int (.isTrue a) m).1 = 0 <;> cases kw <;> simp [c, truth]
theorem new_law (W : World O E S) (type : String) (args kw : Option O) (m : Mem O S) : NewSays W type args kw m (localNew W type args kw m) := by
  obtain ⟨int, obj, find, act, getExc, setExc, hasInit, exact_⟩ := W
  unfold NewSays localNew
  rw [given_eq]
  generalize given _ args kw m = g; obtain ⟨rc, m1⟩ := g
  dsimp only
  by_cases h : rc = 0
  · subst h
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    generalize obj .newDict m1 = a; obtain ⟨_ | d, m2⟩ := a
    · rfl
    · dsimp only
      generalize obj .newSet m2 = a; obtain ⟨_ | s, m3⟩ := a
      · rfl
      · dsimp only
        generalize obj (.alloc type) m3 = a; obtain ⟨_ | self, m4⟩ := a
        · rfl
        · refine ⟨_, made_law _ self _, ?_⟩
          dsimp only
          generalize localsdict _ self _ = q; obtain ⟨_ | q, m5⟩ := q <;> rfl
  · rw [if_pos h]
    by_cases l : rc < 0
    · rw [if_pos l, if_neg (by omega)]
    · rw [if_neg l, if_pos (by omega), if_pos (by omega)]
theorem clear_eq (W : World O E S) (m : Mem O S) : localClear W m = (0, emptied W m) := by
  obtain ⟨int, obj, find, act, getExc, setExc, hasInit, exact_⟩ := W
  have d : ∀ (o : Option O) (m : Mem O S), drop ⟨int, obj, find, act, getExc, setExc, hasInit, exact_⟩ o m = match o with | none => m | some o => act (.decref o) m := by intro o m; cases o <;> rfl
  unfold localClear emptied; simp only [d]; rfl
theorem dict_law (W : World O E S) (self : O) (m : Mem O S) : DictSays W self m (ldict W self m) := by
  obtain ⟨int, obj, find, act, getExc, setExc, hasInit, exact_⟩ := W
  unfold DictSays ldict
  rw [dummies_eq]
  dsimp only
  generalize dummies _ m = a; obtain ⟨r, m1⟩ := a
  dsimp only
  split
  · rfl
  · generalize find (.find m1.dicts m1.key) m1 = b; obtain ⟨⟨r, f⟩, m2⟩ := b
    dsimp only
    split
    · rfl
    · cases f with
      | some d => rfl
      | none =>
        refine ⟨_, made_law _ self m2, ?_⟩
        generalize localsdict _ self m2 = q; obtain ⟨_ | ⟨d, x⟩, m3⟩ := q
        · rfl
        · dsimp only
          cases h : hasInit with
          | false => rfl
          | true =>
            simp only [if_true, Bool.true_eq_false, if_false]
            split
            · rw [uninit_eq]
            · rfl
theorem set_law (W : World O E S) (self name : O) (v : Option O) (m : Mem O S) : SetSays W self name v m (setattro W self name v m) := by
  obtain ⟨int, obj, find, act, getExc, setExc, hasInit, exact_⟩ := W
  refine ⟨_, dict_law _ self m, ?_⟩
  unfold setattro
  generalize ldict _ self m = q; obtain ⟨_ | d, m1⟩ := q
  · rfl
  · dsimp only
    generalize int (.isDict name) m1 = c; obtain ⟨r, m2⟩ := c
    dsimp only
    split
    · rfl
    · split <;> rfl
theorem get_law (W : World O E S) (self name : O) (m : Mem O S) : GetSays W self name m (getattro W self name m) := by
  obtain ⟨int, obj, find, act, getExc, setExc, hasInit, exact_⟩ := W
  refine ⟨_, dict_law _ self m, ?_⟩
  unfold getattro
  generalize ldict _ self m = q; obtain ⟨_ | d, m1⟩ := q
  · rfl
  · dsimp only
    generalize int (.isDict name) m1 = c; obtain ⟨r, m2⟩ := c
    dsimp only
    by_cases h : r = 1
    · subst h; simp
    · by_cases h' : r = -1
      · subst h'; simp
      · rw [if_neg h, if_neg h', if_neg h', if_neg h]
        generalize find (.find (some d) (some name)) m2 = f; obtain ⟨⟨r, x⟩, m3⟩ := f
        cases exact_ <;> by_cases z : r = 0 <;> simp [z]
theorem callback_eq (W : World O E S) (ref key wr : O) (m : Mem O S) : clearLocals W ref key wr m = cleared W ref key wr m := by
  obtain ⟨int, obj, find, act, getExc, setExc, hasInit, exact_⟩ := W
  have e : ("Exception ignored while " ++ "clearing thread local" ++ " %R" : String) = "Exception ignored while clearing thread local %R" := by decide +kernel
  have r : ∀ (self : O) (x : Int × Mem O S), report ⟨int, obj, find, act, getExc, setExc, hasInit, exact_⟩ "clearing thread local" self x = if x.1 < 0 then act (.unraisable "Exception ignored while clearing thread local %R" self) x.2 else x.2 := by
    intro self x; unfold report; simp only [toString]; rw [e]
  unfold clearLocals cleared without
  simp only [r]
  generalize obj (.deref ref) m = a; obtain ⟨_ | self, m1⟩ := a
  · rfl
  · dsimp only
    congr 1
    cases m1.dicts <;> dsimp only <;> split <;> rename_i h <;> simp only [h]
theorem law : Law (fns : Fns O E S) where
  dummyDealloc _ _ _ := rfl
  watch := watch_law
  dummies := dummies_eq
  made := made_law
  new := new_law
  clear := clear_eq
  dealloc W self m := by
    show localDealloc W self m = _
    unfold localDealloc ended unreferenced; simp only [clear_eq]
  dict := dict_law
  set := set_law
  get := get_law
  callback := callback_eq

end PyLean.CoreLibs.Tlo
