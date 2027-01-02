import PyLean.CoreLibs.Thr.Proofs

/-! Wrong functions that the laws of Python/thread.c refute, and that the laws of the loop leave one answer. -/

namespace PyLean.CoreLibs.Thr
set_option maxRecDepth 20000
variable {P K O S : Type}

theorem retry_det {F : Fns P K O S} (q : Law F) {W : World P K O S} (hW : Real W) {n m : Nat} {lock : P} {t : Int} {s : S} {x y : LockStatus × S}
    (h : F.retry W n lock t s = some x) (h' : retries W m lock t s = some y) : x = y := by
  obtain ⟨k, e⟩ := (law.retry W lock t s x hW).2 ((q.retry W lock t s x hW).1 ⟨n, h⟩)
  change retries W k lock t s = some x at e
  have a := law.more W k m lock t s x e
  have b := law.more W m k lock t s y h'
  change retries W (k + m) lock t s = some x at a
  change retries W (m + k) lock t s = some y at b
  rw [Nat.add_comm, b] at a; cases a; rfl

/-! A small world: the state is the log of the calls. -/
abbrev Log := List (Nat × List Int)
def W0 : World Nat Nat Nat Log where
  condattrInit s := (0, (1, []) :: s)
  condattrSetclock c s := (0, (2, [c]) :: s)
  malloc n s := (some (20 + s.length), (3, [n]) :: s)
  free p s := (4, [match p with | none => 0 | some p => p + 1]) :: s
  lockTimed p t f s := (if t = 0 then .failure else if s.length < 9 then .intr else .acquired, (5, [p, t, f]) :: s)
  unlock p s := (6, [(p : Int)]) :: s
  zero p s := (7, [(p : Int)]) :: s
  clock s := (1000 * s.length, (8, []) :: s)
  detach s := (9, []) :: s
  attach s := (10, []) :: s
  pending s := (0, (11, []) :: s)
  fromSeconds o r s := (some (o : Int), (12, [(o : Int), r]) :: s)
  raise c t s := (13, (c ++ t).toList.map fun c => (c.toNat : Int)) :: s
  stackMin := 131072
  attrInit s := (0, (14, []) :: s)
  attrSetstacksize n s := (0, (15, [(n : Int)]) :: s)
  attrDestroy s := (16, []) :: s
  keyDelete k s := (0, (17, [(k.getD 99 : Nat)]) :: s)
  initType n s := (0, (18, [(n.length : Int)]) :: s)
  newInfo n s := (some 50, (19, [(n.length : Int)]) :: s)
  str t s := (some (60 + t.length), (20, t.toList.map fun c => (c.toNat : Int)) :: s)
  confstr n s := ((3, [65, 66, 0, 63, 63]), (21, [(n : Int)]) :: s)
  decode l s := (some (80 + l.length), (22, l.map fun (x : Nat) => (x : Int)) :: s)
  clearExc s := (23, []) :: s
  decref o s := (24, [(o : Int)]) :: s
  finiType n s := (25, [(n.length : Int)]) :: s
/-- Nothing works, and signals are always handled with an exception. -/
def wBad : World Nat Nat Nat Log := { W0 with
  condattrSetclock := fun c s => (22, (2, [c]) :: s), malloc := fun n s => (none, (3, [n]) :: s), pending := fun s => (-1, (11, []) :: s), fromSeconds := fun o r s => (none, (12, [(o : Int), r]) :: s)
  attrSetstacksize := fun n s => (22, (15, [(n : Int)]) :: s), decode := fun l s => (none, (22, l.map fun (x : Nat) => (x : Int)) :: s), str := fun t s => (none, (20, [(t.length : Int)]) :: s) }
/-- The clock is slow. -/
def wSlow : World Nat Nat Nat Log := { W0 with clock := fun s => (s.length, (8, []) :: s) }
theorem real0 : Real W0 := fun _ _ h => by cases h
theorem realB : Real wBad := fun _ _ h => by cases h
theorem realS : Real wSlow := fun _ _ h => by cases h
def rt0 : Rt := ⟨0, 0, false, 5⟩
def rt1 : Rt := ⟨1, 1, false, 5⟩
abbrev F0 : Fns Nat Nat Nat Log := fns
instance (W : World Nat Nat Nat Log) (s r) : Decidable (InfoSays W s r) := by unfold InfoSays; dsimp only; repeat' split
                                                                              all_goals infer_instance
/-- What a loop leaves after enough rounds -/
def out (r : Option (LockStatus × Log)) : LockStatus × Log := r.getD (.failure, [(999, [])])
theorem out_some {r : Option (LockStatus × Log)} (h : r.isSome = true) : r = some (out r) := by cases r <;> first | rfl | cases h
/-- Both answers are there, so they are the same. -/
theorem retry_wrong {F : Fns Nat Nat Nat Log} (q : Law F) (W : World Nat Nat Nat Log) (hW : Real W) (t : Int)
    (h : (F.retry W 30 3 t []).isSome = true) (h' : (retries W 30 3 t []).isSome = true) : out (F.retry W 30 3 t []) = out (retries W 30 3 t []) :=
  retry_det q hW (out_some h) (out_some h')

theorem init_wrong1 : ¬ Law { F0 with init := fun W rt s => started W rt s } := fun q => absurd (q.init W0 rt1 []) (by decide +kernel)
theorem init_wrong2 : ¬ Law { F0 with init := fun _ rt s => ({ rt with initialized := 1 }, s) } := fun q => absurd (q.init W0 rt0 []) (by decide +kernel)
theorem init_wrong3 : ¬ Law { F0 with init := fun W rt s => match initThread W rt s with | (r, s) => ({ r with monotonic := true }, s) } := fun q => absurd (q.init wBad rt0 []) (by decide +kernel)
theorem init_wrong4 : ¬ Law { F0 with init := fun W rt s => initThread { W with condattrSetclock := fun _ => W.condattrSetclock 0 } rt s } := fun q => absurd (q.init W0 rt0 []) (by decide +kernel)
theorem alloc_wrong1 : ¬ Law { F0 with alloc := fun W rt s => match W.malloc 1 s with | (p, s) => (p.map fun p => (p, 0), rt, s) } := fun q => absurd (q.alloc W0 rt0 []) (by decide +kernel)
theorem alloc_wrong2 : ¬ Law { F0 with alloc := fun W rt s => match allocateLock W rt s with | (p, r) => (p.map fun p => (p.1, 1), r) } := fun q => absurd (q.alloc W0 rt1 []) (by decide +kernel)
theorem alloc_wrong3 : ¬ Law { F0 with alloc := fun W rt s => match allocateLock W rt s with | (p, r) => (some (p.getD (0, 0)), r) } := fun q => absurd (q.alloc wBad rt1 []) (by decide +kernel)
theorem alloc_wrong4 : ¬ Law { F0 with alloc := fun W rt s => allocateLock { W with malloc := fun _ => W.malloc 8 } rt s } := fun q => absurd (q.alloc W0 rt1 []) (by decide +kernel)
theorem free_wrong1 : ¬ Law { F0 with free := fun _ _ s => s } := fun q => absurd (q.free W0 (some 3) []) (by decide +kernel)
theorem free_wrong2 : ¬ Law { F0 with free := fun W _ s => W.free none s } := fun q => absurd (q.free W0 (some 3) []) (by decide +kernel)
theorem free_wrong3 : ¬ Law { F0 with free := fun W l s => match l with | none => s | l => W.free l s } := fun q => absurd (q.free W0 none []) (by decide +kernel)
theorem timedLock_wrong1 : ¬ Law { F0 with timedLock := fun W l us i s => acquireTimed W l (us / 1000) i s } := fun q => absurd (q.timedLock W0 3 (1000) (0) []) (by decide +kernel)
theorem timedLock_wrong2 : ¬ Law { F0 with timedLock := fun W l us _ s => acquireTimed W l us 0 s } := fun q => absurd (q.timedLock W0 3 (5) (2) []) (by decide +kernel)
theorem timedLock_wrong3 : ¬ Law { F0 with timedLock := fun W l us i s => W.lockTimed l (us * 1000) (if i = 0 then 0 else 4) s } := fun q => absurd (q.timedLock W0 3 (-5) (0) []) (by decide +kernel)
theorem timedLock_wrong4 : ¬ Law { F0 with timedLock := fun W l us i s => W.lockTimed l (if us < 0 then -1 else us * 1000) (if i = 0 then 0 else 4) s } := fun q => absurd (q.timedLock W0 3 (9223372036854775807) (0) []) (by decide +kernel)
theorem timedLock_wrong5 : ¬ Law { F0 with timedLock := fun W l us i s => W.lockTimed l (if us < 0 then -1 else min MAX (us * 1000)) (if i = 0 then 1 else 5) s } := fun q => absurd (q.timedLock W0 3 (5) (0) []) (by decide +kernel)
theorem release_wrong1 : ¬ Law { F0 with release := fun _ _ s => s } := fun q => absurd (q.release W0 3 []) (by decide +kernel)
theorem release_wrong2 : ¬ Law { F0 with release := fun W _ s => W.unlock 0 s } := fun q => absurd (q.release W0 3 []) (by decide +kernel)
theorem release_wrong3 : ¬ Law { F0 with release := fun W l s => W.zero l s } := fun q => absurd (q.release W0 3 []) (by decide +kernel)
theorem reinit_wrong1 : ¬ Law { F0 with reinit := fun W l s => (-1, W.zero l s) } := fun q => absurd (q.reinit W0 3 []) (by decide +kernel)
theorem reinit_wrong2 : ¬ Law { F0 with reinit := fun _ _ s => (0, s) } := fun q => absurd (q.reinit W0 3 []) (by decide +kernel)
theorem reinit_wrong3 : ¬ Law { F0 with reinit := fun W l s => (0, W.unlock l s) } := fun q => absurd (q.reinit W0 3 []) (by decide +kernel)
theorem lock_wrong1 : ¬ Law { F0 with lock := fun W l f s => acquireTimed W l f 0 s } := fun q => absurd (q.lock W0 3 2 []) (by decide +kernel)
theorem lock_wrong2 : ¬ Law { F0 with lock := fun W l _ s => acquireTimed W l (-1) 0 s } := fun q => absurd (q.lock W0 3 0 []) (by decide +kernel)
theorem lock_wrong3 : ¬ Law { F0 with lock := fun W l f s => acquireTimed W l (if f ≠ 0 then -1 else 0) 1 s } := fun q => absurd (q.lock W0 3 1 []) (by decide +kernel)
theorem getStack_wrong1 : ¬ Law { F0 with getStack := fun _ => 0 } := fun q => absurd (q.getStack rt1) (by decide +kernel)
theorem getStack_wrong2 : ¬ Law { F0 with getStack := fun rt => max rt.stacksize 32768 } := fun q => absurd (q.getStack rt1) (by decide +kernel)
theorem getStack_wrong3 : ¬ Law { F0 with getStack := fun rt => rt.initialized.toNat } := fun q => absurd (q.getStack rt1) (by decide +kernel)
theorem setStack_wrong1 : ¬ Law { F0 with setStack := fun W n rt s => if n = 0 then (0, rt, s) else setStacksize W n rt s } := fun q => absurd (q.setStack W0 0 rt1 []) (by decide +kernel)
theorem setStack_wrong2 : ¬ Law { F0 with setStack := fun W n rt s => setStacksize { W with stackMin := 0 } n rt s } := fun q => absurd (q.setStack W0 40000 rt1 []) (by decide +kernel)
theorem setStack_wrong3 : ¬ Law { F0 with setStack := fun W n rt s => if (n : Int) = W.stackMin then (-1, rt, s) else setStacksize W n rt s } := fun q => absurd (q.setStack W0 131072 rt1 []) (by decide +kernel)
theorem setStack_wrong4 : ¬ Law { F0 with setStack := fun W n rt s => match setStacksize W n rt s with | (r, _, s) => (r, { rt with stacksize := n }, s) } := fun q => absurd (q.setStack wBad 131072 rt1 []) (by decide +kernel)
theorem setStack_wrong5 : ¬ Law { F0 with setStack := fun W n rt s => setStacksize { W with attrDestroy := id } n rt s } := fun q => absurd (q.setStack wBad 131072 rt1 []) (by decide +kernel)
theorem setStack_wrong6 : ¬ Law { F0 with setStack := fun W n rt s => match setStacksize W n rt s with | (r, x) => (if r = -1 then -2 else r, x) } := fun q => absurd (q.setStack W0 5 rt1 []) (by decide +kernel)
theorem parseNone_wrong1 : ¬ Law { F0 with parse := fun W a b s => match a with | .none => ((-1, none), W.raise "TypeError" "" s) | a => parseTimeout W a b s } := fun q => absurd (q.parseNone W0 .none 1 [] (by decide)) (by decide +kernel)
theorem parseNone_wrong2 : ¬ Law { F0 with parse := fun W a b s => if a = .null then ((0, some (-1)), s) else parseTimeout W a b s } := fun q => absurd (q.parseNone W0 .null 1 [] (by decide)) (by decide +kernel)
theorem parseNone_wrong3 : ¬ Law { F0 with parse := fun W a b s => if a = .null then ((0, some (-1000000000)), s) else parseTimeout W a b s } := fun q => absurd (q.parseNone W0 .null 0 [] (by decide)) (by decide +kernel)
theorem parse_wrong1 : ¬ Law { F0 with parse := fun W a b s => parseTimeout W a (if b = 0 then 1 else b) s } := fun q => absurd (q.parse W0 5 0 []) (by decide +kernel)
theorem parse_wrong2 : ¬ Law { F0 with parse := fun W a b s => parseTimeout { W with fromSeconds := fun o _ => W.fromSeconds o 1 } a b s } := fun q => absurd (q.parse W0 5 1 []) (by decide +kernel)
theorem parse_wrong3 : ¬ Law { F0 with parse := fun W a b s => match parseTimeout W a b s with | ((c, _), s) => ((c, some 0), s) } := fun q => absurd (q.parse wBad 5 1 []) (by decide +kernel)
theorem parse_wrong4 : ¬ Law { F0 with parse := fun W a b s => match a with | .obj o => (match W.fromSeconds o 3 s with | (some t, s) => ((0, some t), s) | (none, s) => ((-1, none), s)) | _ => parseTimeout W a b s } := fun q => absurd (q.parse W0 9223372036854775807 1 []) (by decide +kernel)
theorem parse_wrong5 : ¬ Law { F0 with parse := fun W a b s => match parseTimeout W a b s with | ((c, t), s) => ((c, t.map (· / 1000)), s) } := fun q => absurd (q.parse W0 5000 1 []) (by decide +kernel)
theorem parse_wrong6 : ¬ Law { F0 with parse := fun W a b s => parseTimeout { W with raise := fun _ t => W.raise "ValueError" t } a b s } := fun q => absurd (q.parse W0 9223372036854775807 1 []) (by decide +kernel)
theorem retry_wrong1 : ¬ Law { F0 with retry := fun W n l _ s => retries W n l 0 s } := fun q => absurd (retry_wrong q W0 real0 (-1000000000) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem retry_wrong2 : ¬ Law { F0 with retry := fun W n l t s => retries W n l (t / 1000 * 1000) s } := fun q => absurd (retry_wrong q W0 real0 (1) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem retry_wrong3 : ¬ Law { F0 with retry := fun W n l t s => retries { W with detach := id, attach := id } n l t s } := fun q => absurd (retry_wrong q W0 real0 (-1000000000) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem retry_wrong4 : ¬ Law { F0 with retry := fun W n l t s => retries { W with pending := fun s => (0, (W.pending s).2) } n l t s } := fun q => absurd (retry_wrong q wBad realB (-1000000000) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem retry_wrong5 : ¬ Law { F0 with retry := fun W n l t s => retries { W with clock := fun s => (0, (W.clock s).2) } n l t s } := fun q => absurd (retry_wrong q W0 real0 (100000) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem retry_wrong6 : ¬ Law { F0 with retry := fun W n l t s => (retries W n l t s).map fun x => (if x.1 = .failure then .intr else x.1, x.2) } := fun q => absurd (retry_wrong q W0 real0 (2000) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem retry_wrong7 : ¬ Law { F0 with retry := fun W n l t s => retries { W with lockTimed := fun l t _ => W.lockTimed l t 0 } n l t s } := fun q => absurd (retry_wrong q W0 real0 (-1000000000) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem retry_wrong8 : ¬ Law { F0 with retry := fun W n l t s => if t < 0 then retries W n l 1000000 s else retries W n l t s } := fun q => absurd (retry_wrong q wSlow realS (-1000000000) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem tssAlloc_wrong1 : ¬ Law { F0 with tssAlloc := fun W s => match W.malloc 8 s with | (p, s) => (p.map fun p => (p, ⟨1, none⟩), s) } := fun q => absurd (q.tssAlloc W0 []) (by decide +kernel)
theorem tssAlloc_wrong2 : ¬ Law { F0 with tssAlloc := fun W s => match W.malloc 8 s with | (p, s) => (p.map fun p => (p, ⟨0, some 0⟩), s) } := fun q => absurd (q.tssAlloc W0 []) (by decide +kernel)
theorem tssAlloc_wrong3 : ¬ Law { F0 with tssAlloc := fun W s => match W.malloc 8 s with | (p, s) => (some (p.getD 0, ⟨0, none⟩), s) } := fun q => absurd (q.tssAlloc wBad []) (by decide +kernel)
theorem tssFree_wrong1 : ¬ Law { F0 with tssFree := fun W k s => match k with | some (p, _) => W.free (some p) s | none => s } := fun q => absurd (q.tssFree W0 1 ⟨1, some 7⟩ []) (by decide +kernel)
theorem tssFree_wrong2 : ¬ Law { F0 with tssFree := fun W k s => match k with | some (p, k) => W.free (some p) (W.keyDelete k.key s).2 | none => s } := fun q => absurd (q.tssFree W0 1 ⟨0, some 7⟩ []) (by decide +kernel)
theorem tssFree_wrong3 : ¬ Law { F0 with tssFree := fun W k s => match k with | some (p, k) => (W.keyDelete k.key (W.free (some p) s)).2 | none => s } := fun q => absurd (q.tssFree W0 1 ⟨1, some 7⟩ []) (by decide +kernel)
theorem tssFree_wrong4 : ¬ Law { F0 with tssFree := fun W k s => match k with | some x => tssFree W (some x) s | none => W.free none s } := fun q => absurd (q.tssNull W0 []) (by decide +kernel)
theorem tssCreated_wrong1 : ¬ Law { F0 with tssCreated := fun _ => 1 } := fun q => absurd (q.tssCreated ⟨0, some 1⟩) (by decide +kernel)
theorem tssCreated_wrong2 : ¬ Law { F0 with tssCreated := fun k => if k.created = 0 then 0 else 1 } := fun q => absurd (q.tssCreated ⟨5, some 1⟩) (by decide +kernel)
theorem tssCreated_wrong3 : ¬ Law { F0 with tssCreated := fun k => if k.key.isSome then 1 else 0 } := fun q => absurd (q.tssCreated ⟨0, some 1⟩) (by decide +kernel)
theorem info_wrong1 : ¬ Law { F0 with info := fun W s => getInfo { W with str := fun t => W.str (if t = "pymutex" then "semaphore" else t) } s } := fun q => absurd (q.info W0 []) (by decide +kernel)
theorem info_wrong2 : ¬ Law { F0 with info := fun W s => match getInfo W s with | (r, s) => (r.map fun x => (x.1, x.2.take 2 ++ [none]), s) } := fun q => absurd (q.info W0 []) (by decide +kernel)
theorem info_wrong3 : ¬ Law { F0 with info := fun W s => getInfo { W with decode := fun l => W.decode (l ++ [0]) } s } := fun q => absurd (q.info W0 []) (by decide +kernel)
theorem info_wrong4 : ¬ Law { F0 with info := fun W s => getInfo { W with decref := fun _ s => s } s } := fun q => absurd (q.info wBad []) (by decide +kernel)
theorem info_wrong5 : ¬ Law { F0 with info := fun W s => getInfo { W with clearExc := id } s } := fun q => absurd (q.info { W0 with decode := fun l s => (none, (22, l.map fun (x : Nat) => (x : Int)) :: s) } []) (by decide +kernel)
theorem info_wrong6 : ¬ Law { F0 with info := fun W s => getInfo { W with confstr := fun n s => (((W.confstr n s).1.1, (W.confstr n s).1.2), (W.confstr n s).2), str := fun t s => (some 1, (W.str t s).2) } s } := fun q => absurd (q.info wBad []) (by decide +kernel)
theorem fini_wrong1 : ¬ Law { F0 with fini := fun _ s => s } := fun q => absurd (q.fini W0 []) (by decide +kernel)
theorem fini_wrong2 : ¬ Law { F0 with fini := fun W s => W.finiType "" s } := fun q => absurd (q.fini W0 []) (by decide +kernel)
theorem fini_wrong3 : ¬ Law { F0 with fini := fun W s => W.finiType "sys.thread_info" (W.finiType "sys.thread_info" s) } := fun q => absurd (q.fini W0 []) (by decide +kernel)

end PyLean.CoreLibs.Thr
