import PyLean.CoreLibs.Tlo.Proofs

/-! Wrong functions that the laws of _thread._local refute. The relations leave one answer, so a wrong function is refuted where it differs from the mirror. -/

namespace PyLean.CoreLibs.Tlo
set_option maxRecDepth 20000
variable {O E S : Type}

theorem watch_det {W : World O E S} {self : O} {m : Mem O S} {r r' : Option O × Mem O S} (h : WatchSays W self m r) (h' : WatchSays W self m r') : r = r' := by
  unfold WatchSays at h h'
  dsimp only at h h'
  repeat' split at h
  all_goals simp_all
theorem made_det {W : World O E S} {self : O} {m : Mem O S} {r r' : Option (O × O) × Mem O S} (h : MadeSays W self m r) (h' : MadeSays W self m r') : r = r' := by
  unfold MadeSays at h h'
  dsimp only at h h'
  split at h
  · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
  · rename_i c; rw [if_neg c] at h'
    split at h
    · rename_i e; rw [e] at h'; exact h.trans h'.symm
    · rename_i e; rw [e] at h'; dsimp only at h'
      split at h
      · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
      · rename_i c; rw [if_neg c] at h'
        obtain ⟨w, a, h⟩ := h; obtain ⟨w', a', h'⟩ := h'
        cases watch_det a a'
        split at h
        · rename_i e; rw [e] at h'; exact h.trans h'.symm
        · rename_i e; rw [e] at h'; dsimp only at h'
          split at h
          · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
          · rename_i c; rw [if_neg c] at h'; exact h.trans h'.symm
theorem new_det {W : World O E S} {type : String} {args kw : Option O} {m : Mem O S} {r r' : Option O × Mem O S} (h : NewSays W type args kw m r) (h' : NewSays W type args kw m r') : r = r' := by
  unfold NewSays at h h'
  dsimp only at h h'
  split at h
  · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
  · rename_i c; rw [if_neg c] at h'
    split at h
    · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
    · rename_i c; rw [if_neg c] at h'
      split at h
      · rename_i e; rw [e] at h'; exact h.trans h'.symm
      · rename_i e e2; rw [e, e2] at h'; exact h.trans h'.symm
      · rename_i e e2 e3; rw [e, e2, e3] at h'; exact h.trans h'.symm
      · rename_i e e2 e3; rw [e, e2, e3] at h'
        obtain ⟨q, a, h⟩ := h; obtain ⟨q', a', h'⟩ := h'
        cases made_det a a'; exact h.trans h'.symm
theorem dict_det {W : World O E S} {self : O} {m : Mem O S} {r r' : Option O × Mem O S} (h : DictSays W self m r) (h' : DictSays W self m r') : r = r' := by
  unfold DictSays at h h'
  dsimp only at h h'
  split at h
  · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
  · rename_i c; rw [if_neg c] at h'
    split at h
    · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
    · rename_i c; rw [if_neg c] at h'
      split at h
      · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
      · rename_i c; rw [if_neg c] at h'
        obtain ⟨q, a, h⟩ := h; obtain ⟨q', a', h'⟩ := h'
        cases made_det a a'
        split at h
        · rename_i e; rw [e] at h'; exact h.trans h'.symm
        · rename_i e; rw [e] at h'; dsimp only at h'
          split at h
          · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
          · rename_i c; rw [if_neg c] at h'
            split at h
            · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
            · rename_i c; rw [if_neg c] at h'; exact h.trans h'.symm
theorem set_det {W : World O E S} {self name : O} {v : Option O} {m : Mem O S} {r r' : Int × Mem O S} (h : SetSays W self name v m r) (h' : SetSays W self name v m r') : r = r' := by
  obtain ⟨q, a, h⟩ := h; obtain ⟨q', a', h'⟩ := h'
  cases dict_det a a'
  split at h
  · rename_i e; rw [e] at h'; exact h.trans h'.symm
  · rename_i e; rw [e] at h'; dsimp only at h h'
    split at h
    · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
    · rename_i c; rw [if_neg c] at h'
      split at h
      · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
      · rename_i c; rw [if_neg c] at h'; exact h.trans h'.symm
theorem get_det {W : World O E S} {self name : O} {m : Mem O S} {r r' : Option O × Mem O S} (h : GetSays W self name m r) (h' : GetSays W self name m r') : r = r' := by
  obtain ⟨q, a, h⟩ := h; obtain ⟨q', a', h'⟩ := h'
  cases dict_det a a'
  split at h
  · rename_i e; rw [e] at h'; exact h.trans h'.symm
  · rename_i e; rw [e] at h'; dsimp only at h h'
    split at h
    · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
    · rename_i c; rw [if_neg c] at h'
      split at h
      · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
      · rename_i c; rw [if_neg c] at h'
        split at h
        · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
        · rename_i c; rw [if_neg c] at h'; exact h.trans h'.symm

/-! A small world: the state is the log, an object is a number, and the calls in `bad` fail. -/
abbrev M := Mem Nat (List (Call Nat))
def sayc (c : Call Nat) (m : M) : M := { m with rest := c :: m.rest }
def w (bad : Call Nat → Bool) (isDict : Int) (found : Option Nat) (hasInit exact_ : Bool) : World Nat Nat (List (Call Nat)) where
  int c m := (if bad c then -1 else match c with | .isDict _ => isDict | .isTrue o => o | _ => 0, sayc c m)
  obj c m := (if bad c then none else some (100 + m.rest.length), sayc c m)
  find c m := (if bad c then (-1, none) else match c, found with | .find _ (some 5), _ => (1, some 55) | _, some x => (1, some x) | _, none => (0, none), sayc c m)
  act c m := sayc c m
  getExc m := (9, sayc (.raise "get" "") m)
  setExc e m := sayc (.raise "set" (toString e)) m
  hasInit := hasInit
  exact := exact_
def good : Call Nat → Bool := fun _ => false
def W0 := w good 0 none false true
def WI := w good 0 none true false
def WF := w good 0 (some 77) true false
def WD := w good 1 (some 77) true true
def noAdd := w (fun c => match c with | .add .. | .delItem .. => true | _ => false) 0 none true false
def noInit := w (fun c => match c with | .init .. | .delItem .. | .discard .. => true | _ => false) 0 none true false
def noRef := w (fun c => match c with | .weakref .. => true | _ => false) 0 none false true
def noAlloc := w (fun c => match c with | .alloc _ => true | _ => false) 0 none false true
def noDict := w (fun c => match c with | .newDict | .isDict _ | .pop .. | .discard .. => true | _ => false) 0 none false true
def noDict2 := w (fun c => match c with | .isDict _ => true | _ => false) 0 (some 77) false true
def m0 : M := ⟨none, none, false, some 1, some 2, some 3, some 4, []⟩
def mk : M := ⟨some 7, some 8, true, some 1, some 2, some 3, some 4, []⟩
def me : M := ⟨some 7, some 8, true, none, none, none, none, []⟩
abbrev F0 : Fns Nat Nat (List (Call Nat)) := fns

theorem dummyDealloc_wrong1 : ¬ Law { F0 with dummyDealloc := fun W s m => ended W s m } := fun q => absurd (q.dummyDealloc W0 9 mk) (by decide +kernel)
theorem dummyDealloc_wrong2 : ¬ Law { F0 with dummyDealloc := fun W s m => unreferenced W s (ended W s m) } := fun q => absurd (q.dummyDealloc W0 9 mk) (by decide +kernel)
theorem dummyDealloc_wrong3 : ¬ Law { F0 with dummyDealloc := fun W s m => W.act (.free s) (unreferenced W s m) } := fun q => absurd (q.dummyDealloc W0 9 mk) (by decide +kernel)
theorem watch_wrong1 : ¬ Law { F0 with watch := fun W s m => W.obj (.weakref m.sentinel none) m } := fun q => absurd (watch_det (q.watch W0 9 mk) (watch_law W0 9 mk)) (by decide +kernel)
theorem watch_wrong2 : ¬ Law { F0 with watch := fun W s m => sentinelWr W s { m with sentinel := m.key } } := fun q => absurd (watch_det (q.watch W0 9 mk) (watch_law W0 9 mk)) (by decide +kernel)
theorem watch_wrong3 : ¬ Law { F0 with watch := fun W s m => sentinelWr { W with obj := fun c => W.obj (match c with | .pair a _ => .pair s (some a) | c => c) } s m } := fun q => absurd (watch_det (q.watch W0 9 mk) (watch_law W0 9 mk)) (by decide +kernel)
theorem watch_wrong4 : ¬ Law { F0 with watch := fun W s m => match sentinelWr W s m with | (none, m) => (some 0, m) | r => r } := fun q => absurd (watch_det (q.watch noRef 9 mk) (watch_law noRef 9 mk)) (by decide +kernel)
theorem dummies_wrong1 : ¬ Law { F0 with dummies := fun W m => localdummies W { m with key := none } } := fun q => absurd (q.dummies W0 mk) (by decide +kernel)
theorem dummies_wrong2 : ¬ Law { F0 with dummies := fun W m => match localdummies W m with | (r, m) => (r, { m with sentinel := m.key }) } := fun q => absurd (q.dummies W0 m0) (by decide +kernel)
theorem dummies_wrong3 : ¬ Law { F0 with dummies := fun W m => match localdummies W m with | (_, m) => (0, m) } := fun q => absurd (q.dummies noAlloc m0) (by decide +kernel)
theorem dummies_wrong4 : ¬ Law { F0 with dummies := fun W m => if m.key.isSome then (0, m) else match localdummies W m with | (r, x) => (r, { x with key := if r < 0 then some 1 else x.key }) } := fun q => absurd (q.dummies noAlloc m0) (by decide +kernel)
theorem made_wrong1 : ¬ Law { F0 with made := fun W s m => match localsdict W s m with | (r, m) => (r.map fun x => (x.2, x.1), m) } := fun q => absurd (made_det (q.made W0 9 mk) (made_law W0 9 mk)) (by decide +kernel)
theorem made_wrong2 : ¬ Law { F0 with made := fun W s m => localsdict { W with int := fun c m => match c with | .add .. => (0, m) | c => W.int c m } s m } := fun q => absurd (made_det (q.made W0 9 mk) (made_law W0 9 mk)) (by decide +kernel)
theorem made_wrong3 : ¬ Law { F0 with made := fun W s m => localsdict { W with int := fun c m => match c with | .delItem .. => (0, m) | c => W.int c m } s m } := fun q => absurd (made_det (q.made noAdd 9 mk) (made_law noAdd 9 mk)) (by decide +kernel)
theorem made_wrong4 : ¬ Law { F0 with made := fun W s m => localsdict { W with act := fun _ m => m } s m } := fun q => absurd (made_det (q.made noAdd 9 mk) (made_law noAdd 9 mk)) (by decide +kernel)
theorem made_wrong5 : ¬ Law { F0 with made := fun W s m => localsdict { W with setExc := fun _ m => m } s m } := fun q => absurd (made_det (q.made noAdd 9 mk) (made_law noAdd 9 mk)) (by decide +kernel)
theorem new_wrong1 : ¬ Law { F0 with new := fun W t a k m => localNew { W with hasInit := true } t a k m } := fun q => absurd (new_det (q.new W0 "t" (some 1) none m0) (new_law W0 "t" (some 1) none m0)) (by decide +kernel)
theorem new_wrong2 : ¬ Law { F0 with new := fun W t a k m => localNew W t (some (a.getD 0)) k m } := fun q => absurd (new_det (q.new W0 "t" none none m0) (new_law W0 "t" none none m0)) (by decide +kernel)
theorem new_wrong3 : ¬ Law { F0 with new := fun W t a k m => localNew { W with hasInit := false } t a k m } := fun q => absurd (new_det (q.new WI "t" (some 1) none m0) (new_law WI "t" (some 1) none m0)) (by decide +kernel)
theorem new_wrong4 : ¬ Law { F0 with new := fun W t a _ m => localNew W t a none m } := fun q => absurd (new_det (q.new W0 "t" (some 0) (some 1) m0) (new_law W0 "t" (some 0) (some 1) m0)) (by decide +kernel)
theorem new_wrong5 : ¬ Law { F0 with new := fun W t a k m => match localNew W t a k m with | (r, m) => (r, { m with args := none }) } := fun q => absurd (new_det (q.new WI "t" (some 1) none m0) (new_law WI "t" (some 1) none m0)) (by decide +kernel)
theorem new_wrong6 : ¬ Law { F0 with new := fun W t a k m => match localNew W t a k m with | (none, m) => (some 0, m) | r => r } := fun q => absurd (new_det (q.new noRef "t" none none m0) (new_law noRef "t" none none m0)) (by decide +kernel)
theorem clear_wrong1 : ¬ Law { F0 with clear := fun W m => localClear W { m with dogs := none } } := fun q => absurd (q.clear W0 mk) (by decide +kernel)
theorem clear_wrong2 : ¬ Law { F0 with clear := fun W m => match localClear W m with | (_, m) => (1, m) } := fun q => absurd (q.clear W0 mk) (by decide +kernel)
theorem clear_wrong3 : ¬ Law { F0 with clear := fun _ m => (0, { m with args := none, kw := none, dicts := none, dogs := none }) } := fun q => absurd (q.clear W0 mk) (by decide +kernel)
theorem clear_wrong4 : ¬ Law { F0 with clear := fun W m => match localClear W m with | (r, m) => (r, { m with dicts := some 1 }) } := fun q => absurd (q.clear W0 mk) (by decide +kernel)
theorem dealloc_wrong1 : ¬ Law { F0 with dealloc := fun W s m => ended W s (emptied W (unreferenced W s m)) } := fun q => absurd (q.dealloc W0 9 mk) (by decide +kernel)
theorem dealloc_wrong2 : ¬ Law { F0 with dealloc := fun W s m => ended W s (unreferenced W s (emptied W (W.act (.untrack s) m))) } := fun q => absurd (q.dealloc W0 9 mk) (by decide +kernel)
theorem dealloc_wrong3 : ¬ Law { F0 with dealloc := fun W s m => ended W s (W.act (.untrack s) (unreferenced W s m)) } := fun q => absurd (q.dealloc W0 9 mk) (by decide +kernel)
theorem dict_wrong1 : ¬ Law { F0 with dict := fun W s m => ldict { W with find := fun _ m => ((0, none), m) } s m } := fun q => absurd (dict_det (q.dict WF 9 mk) (dict_law WF 9 mk)) (by decide +kernel)
theorem dict_wrong2 : ¬ Law { F0 with dict := fun W s m => ldict { W with hasInit := false } s m } := fun q => absurd (dict_det (q.dict WI 9 mk) (dict_law WI 9 mk)) (by decide +kernel)
theorem dict_wrong3 : ¬ Law { F0 with dict := fun W s m => ldict W s { m with args := none } } := fun q => absurd (dict_det (q.dict WI 9 mk) (dict_law WI 9 mk)) (by decide +kernel)
theorem dict_wrong4 : ¬ Law { F0 with dict := fun W s m => ldict { W with int := fun c m => match c with | .delItem .. => (0, m) | c => W.int c m } s m } := fun q => absurd (dict_det (q.dict noInit 9 mk) (dict_law noInit 9 mk)) (by decide +kernel)
theorem dict_wrong5 : ¬ Law { F0 with dict := fun W s m => ldict { W with int := fun c m => match c with | .discard .. => (0, m) | c => W.int c m } s m } := fun q => absurd (dict_det (q.dict noInit 9 mk) (dict_law noInit 9 mk)) (by decide +kernel)
theorem dict_wrong6 : ¬ Law { F0 with dict := fun W s m => match ldict W s m with | (none, m) => (some 0, m) | r => r } := fun q => absurd (dict_det (q.dict noInit 9 mk) (dict_law noInit 9 mk)) (by decide +kernel)
theorem set_wrong1 : ¬ Law { F0 with set := fun W s n v m => setattro { W with int := fun c m => match c with | .isDict _ => (0, m) | c => W.int c m } s n v m } := fun q => absurd (set_det (q.set WD 9 5 (some 6) mk) (set_law WD 9 5 (some 6) mk)) (by decide +kernel)
theorem set_wrong2 : ¬ Law { F0 with set := fun W s n v m => setattro { W with act := fun c m => W.act (match c with | .error _ t s n => .error "TypeError" t s n | c => c) m } s n v m } := fun q => absurd (set_det (q.set WD 9 5 (some 6) mk) (set_law WD 9 5 (some 6) mk)) (by decide +kernel)
theorem set_wrong3 : ¬ Law { F0 with set := fun W s n v m => setattro W s n (some (v.getD 0)) m } := fun q => absurd (set_det (q.set WF 9 5 none mk) (set_law WF 9 5 none mk)) (by decide +kernel)
theorem set_wrong4 : ¬ Law { F0 with set := fun W s n v m => match setattro W s n v m with | (_, m) => (0, m) } := fun q => absurd (set_det (q.set noDict 9 5 (some 6) mk) (set_law noDict 9 5 (some 6) mk)) (by decide +kernel)
theorem set_wrong5 : ¬ Law { F0 with set := fun W s n v m => W.int (.set s n v (m.dicts.getD 0)) m } := fun q => absurd (set_det (q.set WF 9 5 (some 6) mk) (set_law WF 9 5 (some 6) mk)) (by decide +kernel)
theorem get_wrong1 : ¬ Law { F0 with get := fun W s n m => getattro { W with exact := true } s n m } := fun q => absurd (get_det (q.get WF 9 5 mk) (get_law WF 9 5 mk)) (by decide +kernel)
theorem get_wrong2 : ¬ Law { F0 with get := fun W s n m => getattro { W with exact := false } s n m } := fun q => absurd (get_det (q.get (w good 0 (some 77) false true) 9 5 mk) (get_law (w good 0 (some 77) false true) 9 5 mk)) (by decide +kernel)
theorem get_wrong3 : ¬ Law { F0 with get := fun W s n m => match getattro W s n m with | (r, m) => (if r = some 77 then none else r, m) } := fun q => absurd (get_det (q.get WD 9 5 mk) (get_law WD 9 5 mk)) (by decide +kernel)
theorem get_wrong4 : ¬ Law { F0 with get := fun W s n m => match getattro W s n m with | (none, m) => (some 0, m) | r => r } := fun q => absurd (get_det (q.get noDict 9 5 mk) (get_law noDict 9 5 mk)) (by decide +kernel)
theorem get_wrong5 : ¬ Law { F0 with get := fun W s n m => if (W.int (.isDict n) m).1 = -1 then W.obj (.get s n 77) m else getattro W s n m } := fun q => absurd (get_det (q.get noDict2 9 5 mk) (get_law noDict2 9 5 mk)) (by decide +kernel)
theorem callback_wrong1 : ¬ Law { F0 with callback := fun _ _ _ _ m => m } := fun q => absurd (q.callback W0 1 2 3 mk) (by decide +kernel)
theorem callback_wrong2 : ¬ Law { F0 with callback := fun W r k d m => clearLocals { W with int := fun c m => match c with | .pop .. => (0, m) | c => W.int c m } r k d m } := fun q => absurd (q.callback W0 1 2 3 mk) (by decide +kernel)
theorem callback_wrong3 : ¬ Law { F0 with callback := fun W r k d m => clearLocals { W with int := fun c m => match c with | .discard .. => (0, m) | c => W.int c m } r k d m } := fun q => absurd (q.callback W0 1 2 3 mk) (by decide +kernel)
theorem callback_wrong4 : ¬ Law { F0 with callback := fun W r k d m => clearLocals W r k d { m with dicts := some (m.dicts.getD 0) } } := fun q => absurd (q.callback W0 1 2 3 me) (by decide +kernel)
theorem callback_wrong5 : ¬ Law { F0 with callback := fun W r k d m => clearLocals { W with act := fun c m => match c with | .unraisable .. => m | c => W.act c m } r k d m } := fun q => absurd (q.callback noDict 1 2 3 mk) (by decide +kernel)

end PyLean.CoreLibs.Tlo
