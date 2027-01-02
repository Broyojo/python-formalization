import PyLean.TextLibs.Cpr.Model

/-! Lib/pathlib/_os.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### Copies by file descriptor -/
/-- _get_copy_blocksize(infd) (:23-39) -/
def posBlock (d : V) : L V := do match ← tryL (α := V) (do let r ← fn "os.fstat" [d] []; let z ← rd r "st_size"; let b ← lift (gtZ (.int 8388608) z); let b ← lift (truthM b); return if b = true then V.int 8388608 else z) ["OSError"] with | .inl _e => (do let m ← rd (cls "sys") "maxsize"; let b ← lift (ltZ m (.int 4294967296)); let b ← lift (truthM b); return .int 134217728) | .inr z => (do let m ← rd (cls "sys") "maxsize"; let b ← lift (ltZ m (.int 4294967296)); let b ← lift (truthM b); if b = true then do let b ← lift (ltZ (.int 1073741824) z); let b ← lift (truthM b); return if b = true then V.int 1073741824 else z else return z)
def PosBlock (d : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "os.fstat" [d] s []) z' fun r s => ReadP r "st_size" w s z' fun z s => GtZ (.int 8388608) z w s z' fun b s => Truth b w s z' fun b s => z' = (.ok (if b = true then V.int 8388608 else z), s)) ["OSError"] y (fun _e s => ReadP (cls "sys") "maxsize" w s y fun m s => LtZ m (.int 4294967296) w s y fun b s => Truth b w s y fun b s => y = (.ok (.int 134217728), s)) (fun z s => ReadP (cls "sys") "maxsize" w s y fun m s => LtZ m (.int 4294967296) w s y fun b s => Truth b w s y fun b s => (b = true → LtZ (.int 1073741824) z w s y fun b s => Truth b w s y fun b s => y = (.ok (if b = true then V.int 1073741824 else z), s)) ∧ (¬b = true → y = (.ok (z), s)))
theorem posBlock_iff {d w s y} : PosBlock d w s y ↔ Gives (posBlock d) w s y := by
  unfold PosBlock posBlock; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure))
/-- _ficlone(source_fd, target_fd) (:43-49) -/
def posClone (a : V × V) : L V := do let c ← rd (cls "fcntl") "FICLONE"; let _ ← fn "fcntl.ioctl" [a.2, c, a.1] []; return V.none
def PosClone (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP (cls "fcntl") "FICLONE" w s y fun c s => On (w.ask "fcntl.ioctl" [a.2, c, a.1] s []) y fun _ s => y = (.ok (V.none), s)
theorem posClone_iff {a w s y} : PosClone a w s y ↔ Gives (posClone a) w s y := by
  unfold PosClone posClone; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- One turn of the loop in _copy_file_range() (:76-81); z is blocksize, i is offset -/
def posRangeTurn (a : V × V) (z : V) (i : V) : L (V ⊕ V) := do let n ← fn "os.copy_file_range" [a.1, a.2, z] [(cs "offset_dst", i)]; let b ← lift (eqM n (.int 0)); let b ← lift (truthM b); if b = true then return .inr .none else do let i ← lift (plusM "+=" i n); return .inl i
def PosRangeTurn (a : V × V) (z : V) (w : World) (i : V) (s : S) (y : R (V ⊕ V)) : Prop := On (w.ask "os.copy_file_range" [a.1, a.2, z] s [(cs "offset_dst", i)]) y fun n s => Compared n (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (.inr .none), s)) ∧ (¬b = true → PlusAt "+=" i n w s y fun i s => y = (.ok (.inl i), s))
theorem posRangeTurn_iff {a z w i s y} : PosRangeTurn a z w i s y ↔ Gives (posRangeTurn a z i) w s y := by
  unfold PosRangeTurn posRangeTurn; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => compared_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure)
/-- _copy_file_range(source_fd, target_fd) (:66-81) -/
def posRange (a : V × V) : L V := do let z ← posBlock a.1; loop (posRangeTurn a z) (V.int 0) >>= fun r => return r
def PosRange (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (PosBlock a.1 w s) y fun z s => Behind (Runs (PosRangeTurn a z w) (V.int 0) s) y fun r s => y = (.ok (r), s)
theorem posRange_iff {a w s y} : PosRange a w s y ↔ Gives (posRange a) w s y := by
  unfold PosRange posRange; exact behind_iff (fun _ => posBlock_iff) fun _ _ => behind_iff (fun _ => gives_loop (At := PosRangeTurn _ _ w) (step := posRangeTurn _ _) fun _ _ _ => posRangeTurn_iff) fun _ _ => gives_pure
/-- One turn of the loop in _sendfile() (:94-98) -/
def posSendTurn (a : V × V) (z : V) (i : V) : L (V ⊕ V) := do let n ← fn "os.sendfile" [a.2, a.1, i, z] []; let b ← lift (eqM n (.int 0)); let b ← lift (truthM b); if b = true then return .inr .none else do let i ← lift (plusM "+=" i n); return .inl i
def PosSendTurn (a : V × V) (z : V) (w : World) (i : V) (s : S) (y : R (V ⊕ V)) : Prop := On (w.ask "os.sendfile" [a.2, a.1, i, z] s []) y fun n s => Compared n (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (.inr .none), s)) ∧ (¬b = true → PlusAt "+=" i n w s y fun i s => y = (.ok (.inl i), s))
theorem posSendTurn_iff {a z w i s y} : PosSendTurn a z w i s y ↔ Gives (posSendTurn a z i) w s y := by
  unfold PosSendTurn posSendTurn; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => compared_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure)
/-- _sendfile(source_fd, target_fd) (:87-98) -/
def posSend (a : V × V) : L V := do let z ← posBlock a.1; loop (posSendTurn a z) (V.int 0) >>= fun r => return r
def PosSend (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (PosBlock a.1 w s) y fun z s => Behind (Runs (PosSendTurn a z w) (V.int 0) s) y fun r s => y = (.ok (r), s)
theorem posSend_iff {a w s y} : PosSend a w s y ↔ Gives (posSend a) w s y := by
  unfold PosSend posSend; exact behind_iff (fun _ => posBlock_iff) fun _ _ => behind_iff (fun _ => gives_loop (At := PosSendTurn _ _ w) (step := posSendTurn _ _) fun _ _ _ => posSendTurn_iff) fun _ _ => gives_pure
/-! ### copyfileobj() -/
/-- Which of the four functions the module has; where the system has no such call, the name is None. -/
structure PosHas where
  clone : Bool
  mac : Bool
  range : Bool
  send : Bool
/-- `if f: try: f(source_fd, target_fd); return except OSError as err: if err.errno not in l: raise err` (:125-131 and the like): whether the copy is done -/
def posTry (h : Bool) (f : String) (l : List Int) (a b : V) : L Bool := do if h = true then do match ← tryL (α := V) (fn f [a, b] [] >>= fun v => return v) ["OSError"] with | .inl e => (do let n ← fn "errno" [excObj e] (handling e); if (numOf n).any (l.contains ·) = true then return false else fail e) | .inr _v => (return true) else return false
def PosTry (h : Bool) (f : String) (l : List Int) (a b : V) (w : World) (s : S) (y : R Bool) : Prop := (h = true → Caught (fun z' : R V => On (w.ask f [a, b] s []) z' fun v s => z' = (.ok (v), s)) ["OSError"] y (fun e s => On (w.ask "errno" [excObj e] s (handling e)) y fun n s => ((numOf n).any (l.contains ·) = true → y = (.ok (false), s)) ∧ (¬((numOf n).any (l.contains ·) = true) → y = (.error e, s))) (fun _v s => y = (.ok (true), s))) ∧ (¬h = true → y = (.ok (false), s))
theorem posTry_iff {h f l a b w s y} : PosTry h f l a b w s y ↔ Gives (posTry h f l a b) w s y := by
  unfold PosTry posTry; exact gives_if (caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_if (gives_pure) (gives_raise)) (fun _ _ => gives_pure)) (gives_pure)
/-- The copies by the system (:125-154), in this order. EBADF is 9, EOPNOTSUPP and ENOTSUP are 95, ETXTBSY is 26, EXDEV is 18, EINVAL is 22 and ENOTSOCK is 88 on Linux. -/
def posFast (m : PosHas) (a b : V) : L Bool := do let d ← posTry m.clone "_ficlone" [9, 95, 26, 18] a b; if d = true then return true else do let d ← posTry m.mac "_fcopyfile" [22, 95] a b; if d = true then return true else do let d ← posTry m.range "_copy_file_range" [26, 18] a b; if d = true then return true else posTry m.send "_sendfile" [88] a b >>= fun d => return d
def PosFast (m : PosHas) (a b : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (PosTry m.clone "_ficlone" [9, 95, 26, 18] a b w s) y fun d s => (d = true → y = (.ok (true), s)) ∧ (¬d = true → Behind (PosTry m.mac "_fcopyfile" [22, 95] a b w s) y fun d s => (d = true → y = (.ok (true), s)) ∧ (¬d = true → Behind (PosTry m.range "_copy_file_range" [26, 18] a b w s) y fun d s => (d = true → y = (.ok (true), s)) ∧ (¬d = true → Behind (PosTry m.send "_sendfile" [88] a b w s) y fun d s => y = (.ok (d), s))))
theorem posFast_iff {m a b w s y} : PosFast m a b w s y ↔ Gives (posFast m a b) w s y := by
  unfold PosFast posFast; exact behind_iff (fun _ => posTry_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => posTry_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => posTry_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => posTry_iff) fun _ _ => gives_pure)))
/-- :123-159, where p has the two descriptors -/
def posNamed (m : PosHas) (f t : V) (p : V × V) : L Bool := do match ← tryL (α := Bool) (posFast m p.1 p.2 >>= fun d => return d) ["OSError"] with | .inl e => (do let n ← rd f "name"; let _ ← fn "setattr" [excObj e, st "filename", n] []; let n ← rd t "name"; let _ ← fn "setattr" [excObj e, st "filename2", n] []; fail e) | .inr d => (return d)
def PosNamed (m : PosHas) (f t : V) (p : V × V) (w : World) (s : S) (y : R Bool) : Prop := Caught (fun z' : R Bool => Behind (PosFast m p.1 p.2 w s) z' fun d s => z' = (.ok (d), s)) ["OSError"] y (fun e s => ReadP f "name" w s y fun n s => On (w.ask "setattr" [excObj e, st "filename", n] s []) y fun _ s => ReadP t "name" w s y fun n s => On (w.ask "setattr" [excObj e, st "filename2", n] s []) y fun _ s => y = (.error e, s)) (fun d s => y = (.ok (d), s))
theorem posNamed_iff {m f t p w s y} : PosNamed m f t p w s y ↔ Gives (posNamed m f t p) w s y := by
  unfold PosNamed posNamed; exact caught_iff (fun _ => behind_iff (fun _ => posFast_iff) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- One turn of :164-165 -/
def posTurn (r t : V) (_u : Unit) : L (Unit ⊕ V) := do let b ← app r [.int 1048576] []; let g ← lift (truthM b); if g = true then do let _ ← app t [b] []; return .inl () else return .inr .none
def PosTurn (r t : V) (w : World) (_u : Unit) (s : S) (y : R (Unit ⊕ V)) : Prop := Called r [.int 1048576] [] w s y fun b s => Truth b w s y fun g s => (g = true → Called t [b] [] w s y fun _ s => y = (.ok (.inl ()), s)) ∧ (¬g = true → y = (.ok (.inr .none), s))
theorem posTurn_iff {r t w _u s y} : PosTurn r t w _u s y ↔ Gives (posTurn r t _u) w s y := by
  unfold PosTurn posTurn; exact step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_pure)
/-- :162-165 -/
def posPlain (f t : V) : L V := do let r ← rd f "read"; let t ← rd t "write"; loop (posTurn r t) () >>= fun v => return v
def PosPlain (f t : V) (w : World) (s : S) (y : R V) : Prop := ReadP f "read" w s y fun r s => ReadP t "write" w s y fun t s => Behind (Runs (PosTurn r t w) () s) y fun v s => y = (.ok (v), s)
theorem posPlain_iff {f t w s y} : PosPlain f t w s y ↔ Gives (posPlain f t) w s y := by
  unfold PosPlain posPlain; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := PosTurn _ _ w) (step := posTurn _ _) fun _ _ _ => posTurn_iff) fun _ _ => gives_pure
/-- :117-121: the two descriptors, or none -/
def posFds (f t : V) : L (Option (V × V)) := do match ← tryL (α := (V × V)) (do let a ← me f "fileno" [] []; let b ← me t "fileno" [] []; return (a, b)) ["Exception"] with | .inl _e => (return none) | .inr p => (return some p)
def PosFds (f t : V) (w : World) (s : S) (y : R (Option (V × V))) : Prop := Caught (fun z' : R (V × V) => MethK f "fileno" [] [] w s z' fun a s => MethK t "fileno" [] [] w s z' fun b s => z' = (.ok ((a, b)), s)) ["Exception"] y (fun _e s => y = (.ok (none), s)) (fun p s => y = (.ok (some p), s))
theorem posFds_iff {f t w s y} : PosFds f t w s y ↔ Gives (posFds f t) w s y := by
  unfold PosFds posFds; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- copyfileobj(source_f, target_f) (:113-165), where m tells what the module has -/
def posCopy (m : PosHas) (a : V × V) : L V := do let p ← posFds a.1 a.2; optL p (fun q => (do let d ← posNamed m a.1 a.2 q; if d = true then return V.none else posPlain a.1 a.2 >>= fun v => return v)) (posPlain a.1 a.2 >>= fun v => return v)
def PosCopy (m : PosHas) (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (PosFds a.1 a.2 w s) y fun p s => (∀ q, p = some q → Behind (PosNamed m a.1 a.2 q w s) y fun d s => (d = true → y = (.ok (V.none), s)) ∧ (¬d = true → Behind (PosPlain a.1 a.2 w s) y fun v s => y = (.ok (v), s))) ∧ (p = none → Behind (PosPlain a.1 a.2 w s) y fun v s => y = (.ok (v), s))
theorem posCopy_iff {m a w s y} : PosCopy m a w s y ↔ Gives (posCopy m a) w s y := by
  unfold PosCopy posCopy; exact behind_iff (fun _ => posFds_iff) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => posNamed_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => posPlain_iff) fun _ _ => gives_pure)) (behind_iff (fun _ => posPlain_iff) fun _ _ => gives_pure)
/-! ### Opening -/
/-- `cls = type(obj)`, and then cls.n(obj, *l), or, when there is no cls.n, a TypeError with the text a, cls.__name__, b -/
def posSpecial (n a b : String) (o : V) (l : List V) : L V := do let c ← fn "type" [o] []; let m ← tryA c n; optL m (fun k => (app k (o :: l) [] >>= fun v => return v)) (do let t ← rd c "__name__"; let t ← lift (fmtA t); fail (typeX (cs a ++ (t ++ cs b))))
def PosSpecial (n a b : String) (o : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s []) y fun c s => Behind (TryA c n w s) y fun m s => (∀ k, m = some k → Called k (o :: l) [] w s y fun v s => y = (.ok (v), s)) ∧ (m = none → ReadP c "__name__" w s y fun t s => FmtA t w s y fun t s => y = (.error (typeX (cs a ++ (t ++ cs b))), s))
theorem posSpecial_iff {n a b o l w s y} : PosSpecial n a b o l w s y ↔ Gives (posSpecial n a b o l) w s y := by
  unfold PosSpecial posSpecial; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => tryA_iff) fun _ _ => optL_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise)
/-- _open_reader(obj) (:168-176) -/
def posReader (o : V) : L V := posSpecial "__open_reader__" "" " can't be opened for reading" o [] >>= fun v => return v
def PosReader (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (PosSpecial "__open_reader__" "" " can't be opened for reading" o [] w s) y fun v s => y = (.ok (v), s)
theorem posReader_iff {o w s y} : PosReader o w s y ↔ Gives (posReader o) w s y := by
  unfold PosReader posReader; exact behind_iff (fun _ => posSpecial_iff) fun _ _ => gives_pure
/-- _open_writer(obj, mode) (:179-187) -/
def posWriter (a : V × V) : L V := posSpecial "__open_writer__" "" " can't be opened for writing" a.1 [a.2] >>= fun v => return v
def PosWriter (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (PosSpecial "__open_writer__" "" " can't be opened for writing" a.1 [a.2] w s) y fun v s => y = (.ok (v), s)
theorem posWriter_iff {a w s y} : PosWriter a w s y ↔ Gives (posWriter a) w s y := by
  unfold PosWriter posWriter; exact behind_iff (fun _ => posSpecial_iff) fun _ _ => gives_pure
/-- _open_updater(obj, mode) (:190-198) -/
def posUpdater (a : V × V) : L V := posSpecial "__open_updater__" "" " can't be opened for updating" a.1 [a.2] >>= fun v => return v
def PosUpdater (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (PosSpecial "__open_updater__" "" " can't be opened for updating" a.1 [a.2] w s) y fun v s => y = (.ok (v), s)
theorem posUpdater_iff {a w s y} : PosUpdater a w s y ↔ Gives (posUpdater a) w s y := by
  unfold PosUpdater posUpdater; exact behind_iff (fun _ => posSpecial_iff) fun _ _ => gives_pure
/-- vfspath(obj) (:250-261) -/
def posPath (o : V) : L V := posSpecial "__vfspath__" "expected JoinablePath object, not " "" o [] >>= fun v => return v
def PosPath (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (PosSpecial "__vfspath__" "expected JoinablePath object, not " "" o [] w s) y fun v s => y = (.ok (v), s)
theorem posPath_iff {o w s y} : PosPath o w s y ↔ Gives (posPath o) w s y := by
  unfold PosPath posPath; exact behind_iff (fun _ => posSpecial_iff) fun _ _ => gives_pure
structure PosOpenBy where
  obj : V
  mode : Option V := none
  buffering : Option V := none
  encoding : Option V := none
  errors : Option V := none
  newline : Option V := none
/-- c before the first member that is not smaller -/
def posPut (c : Nat) : T → T | [] => [c] | d :: l => if c ≤ d then c :: d :: l else d :: posPut c l
/-- `''.join(sorted(c for c in mode if c not in 'bt'))` -/
def posSorted (t : T) : T := (t.filter fun c => c ≠ 98 ∧ c ≠ 116).foldr posPut []
/-- :237-244, where m is the sorted mode -/
def posStream (o : V) (m : T) : L V := do if m = cs "r" then posReader o >>= fun v => return v else do if m = cs "a" ∨ m = cs "w" ∨ m = cs "x" then posWriter (o, .str m) >>= fun v => return v else do if m = cs "+r" ∨ m = cs "+w" then posUpdater (o, .str (m.drop 1)) >>= fun v => return v else fail (valueX (cs "invalid mode: " ++ m))
def PosStream (o : V) (m : T) (w : World) (s : S) (y : R V) : Prop := (m = cs "r" → Behind (PosReader o w s) y fun v s => y = (.ok (v), s)) ∧ (¬(m = cs "r") → (m = cs "a" ∨ m = cs "w" ∨ m = cs "x" → Behind (PosWriter (o, .str m) w s) y fun v s => y = (.ok (v), s)) ∧ (¬(m = cs "a" ∨ m = cs "w" ∨ m = cs "x") → (m = cs "+r" ∨ m = cs "+w" → Behind (PosUpdater (o, .str (m.drop 1)) w s) y fun v s => y = (.ok (v), s)) ∧ (¬(m = cs "+r" ∨ m = cs "+w") → y = (.error (valueX (cs "invalid mode: " ++ m)), s))))
theorem posStream_iff {o m w s y} : PosStream o m w s y ↔ Gives (posStream o m) w s y := by
  unfold PosStream posStream; exact gives_if (behind_iff (fun _ => posReader_iff) fun _ _ => gives_pure) (gives_if (behind_iff (fun _ => posWriter_iff) fun _ _ => gives_pure) (gives_if (behind_iff (fun _ => posUpdater_iff) fun _ _ => gives_pure) (gives_raise)))
/-- The checks of a binary mode (:230-235) -/
def posBinary (e r n : V) : L Unit := do if e = .none then do if r = .none then do if n = .none then return () else fail (valueX (cs "binary mode doesn't take a newline argument")) else fail (valueX (cs "binary mode doesn't take an errors argument")) else fail (valueX (cs "binary mode doesn't take an encoding argument"))
def PosBinary (e r n : V) (_ : World) (s : S) (y : R Unit) : Prop := (e = .none → (r = .none → (n = .none → y = (.ok (()), s)) ∧ (¬n = .none → y = (.error (valueX (cs "binary mode doesn't take a newline argument")), s))) ∧ (¬r = .none → y = (.error (valueX (cs "binary mode doesn't take an errors argument")), s))) ∧ (¬e = .none → y = (.error (valueX (cs "binary mode doesn't take an encoding argument")), s))
theorem posBinary_iff {e r n w s y} : PosBinary e r n w s y ↔ Gives (posBinary e r n) w s y := by
  unfold PosBinary posBinary; exact gives_if (gives_if (gives_if (gives_pure) (gives_raise)) (gives_raise)) (gives_raise)
/-- :229-247, for what open() does not take; b says whether the mode is binary -/
def posOther (o : V) (t : T) (b : Bool) (e r n : V) : L V := do if b = true then do let _ ← posBinary e r n; posStream o (posSorted t) >>= fun v => return v else do let v ← posStream o (posSorted t); fn "TextIOWrapper" [v, e, r, n] [] >>= fun v => return v
def PosOther (o : V) (t : T) (b : Bool) (e r n : V) (w : World) (s : S) (y : R V) : Prop := (b = true → Behind (PosBinary e r n w s) y fun _ s => Behind (PosStream o (posSorted t) w s) y fun v s => y = (.ok (v), s)) ∧ (¬b = true → Behind (PosStream o (posSorted t) w s) y fun v s => On (w.ask "TextIOWrapper" [v, e, r, n] s []) y fun v s => y = (.ok (v), s))
theorem posOther_iff {o t b e r n w s y} : PosOther o t b e r n w s y ↔ Gives (posOther o t b e r n) w s y := by
  unfold PosOther posOther; exact gives_if (behind_iff (fun _ => posBinary_iff) fun _ _ => behind_iff (fun _ => posStream_iff) fun _ _ => gives_pure) (behind_iff (fun _ => posStream_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- `if text: encoding = text_encoding(encoding)` (:221-224) -/
def posCoding (b : Bool) (e : V) : L V := do if b = true then return e else fn "text_encoding" [e] [] >>= fun e => return e
def PosCoding (b : Bool) (e : V) (w : World) (s : S) (y : R V) : Prop := (b = true → y = (.ok (e), s)) ∧ (¬b = true → On (w.ask "text_encoding" [e] s []) y fun e s => y = (.ok (e), s))
theorem posCoding_iff {b e w s y} : PosCoding b e w s y ↔ Gives (posCoding b e) w s y := by
  unfold PosCoding posCoding; exact gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- `'b' in mode` (:220) -/
def posHasB (m : V) : L Bool := do if kindName m = cs "bytes" ∨ kindName m = cs "bytearray" then fail (typeX (cs "a bytes-like object is required, not 'str'")) else lift (inM (st "b") m) >>= fun b => return b
def PosHasB (m : V) (w : World) (s : S) (y : R Bool) : Prop := (kindName m = cs "bytes" ∨ kindName m = cs "bytearray" → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬(kindName m = cs "bytes" ∨ kindName m = cs "bytearray") → InAt (st "b") m w s y fun b s => y = (.ok (b), s))
theorem posHasB_iff {m w s y} : PosHasB m w s y ↔ Gives (posHasB m) w s y := by
  unfold PosHasB posHasB; exact gives_if (gives_raise) (step_iff (fun _ h => in_iff h) fun _ _ => gives_pure)
/-- vfsopen(obj, mode='r', buffering=-1, encoding=None, errors=None, newline=None) (:201-247) -/
def posOpen (a : PosOpenBy) : L V := do let m := dflt a.mode (st "r"); let z := dflt a.buffering (.int (-1)); let e := dflt a.encoding .none; let r := dflt a.errors .none; let n := dflt a.newline .none; let d ← lift (neNum z (-1)); let d ← lift (truthM d); if d = true then fail (valueX (cs "buffer size can't be customized")) else do let b ← posHasB m; optL (hmaText m) (fun t => (do let e ← posCoding b e; match ← tryL (α := V) (fn "open" [a.obj, m, z, e, r, n] [] >>= fun v => return v) ["TypeError"] with | .inl _e => (posOther a.obj t b e r n >>= fun v => return v) | .inr v => (return v))) (fail badShape)
def PosOpen (a : PosOpenBy) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.mode (st "r") m → ∀ z, Arg a.buffering (.int (-1)) z → ∀ e, Arg a.encoding .none e → ∀ r, Arg a.errors .none r → ∀ n, Arg a.newline .none n → NeNum z (-1) w s y fun d s => Truth d w s y fun d s => (d = true → y = (.error (valueX (cs "buffer size can't be customized")), s)) ∧ (¬d = true → Behind (PosHasB m w s) y fun b s => (∀ t, (hmaText m) = some t → Behind (PosCoding b e w s) y fun e s => Caught (fun z' : R V => On (w.ask "open" [a.obj, m, z, e, r, n] s []) z' fun v s => z' = (.ok (v), s)) ["TypeError"] y (fun _e s => Behind (PosOther a.obj t b e r n w s) y fun v s => y = (.ok (v), s)) (fun v s => y = (.ok (v), s))) ∧ ((hmaText m) = none → y = (.error badShape, s)))
theorem posOpen_iff {a w s y} : PosOpen a w s y ↔ Gives (posOpen a) w s y := by
  unfold PosOpen posOpen; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => posHasB_iff) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => posCoding_iff) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => posOther_iff) fun _ _ => gives_pure) (fun _ _ => gives_pure)) (gives_raise)))))))
/-! ### Checks of two paths -/
/-- `err = OSError(EINVAL, t)` with the two names, which is raised (:274-281, :300-303) -/
def posSame (t : String) (a b : V) : L V := do let a ← posPath a; let b ← posPath b; let a ← lift (repA a); let b ← lift (repA b); fail (builtinX "OSError" [] (cs "[Errno 22] " ++ (cs t ++ (cs ": " ++ (a ++ (cs " -> " ++ b))))))
def PosSame (t : String) (a b : V) (w : World) (s : S) (y : R V) : Prop := Behind (PosPath a w s) y fun a s => Behind (PosPath b w s) y fun b s => RepW w y .whole a s fun a s => RepW w y .whole b s fun b s => y = (.error (builtinX "OSError" [] (cs "[Errno 22] " ++ (cs t ++ (cs ": " ++ (a ++ (cs " -> " ++ b)))))), s)
theorem posSame_iff {t a b w s y} : PosSame t a b w s y ↔ Gives (posSame t a b) w s y := by
  unfold PosSame posSame; exact behind_iff (fun _ => posPath_iff) fun _ _ => behind_iff (fun _ => posPath_iff) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise
/-- ensure_distinct_paths(source, target) (:264-281) -/
def posDistinct (a : V × V) : L V := do let e ← lift (eqM a.1 a.2); let b ← lift (truthM e); if b = true then posSame "Source and target are the same path" a.1 a.2 >>= fun v => return v else do let p ← rd a.2 "parents"; let b ← lift (inM a.1 p); if b = true then posSame "Source path is a parent of target path" a.1 a.2 >>= fun v => return v else return V.none
def PosDistinct (a : V × V) (w : World) (s : S) (y : R V) : Prop := Compared a.1 a.2 w s y fun e s => Truth e w s y fun b s => (b = true → Behind (PosSame "Source and target are the same path" a.1 a.2 w s) y fun v s => y = (.ok (v), s)) ∧ (¬b = true → ReadP a.2 "parents" w s y fun p s => InAt a.1 p w s y fun b s => (b = true → Behind (PosSame "Source path is a parent of target path" a.1 a.2 w s) y fun v s => y = (.ok (v), s)) ∧ (¬b = true → y = (.ok (V.none), s)))
theorem posDistinct_iff {a w s y} : PosDistinct a w s y ↔ Gives (posDistinct a) w s y := by
  unfold PosDistinct posDistinct; exact step_iff (fun _ h => compared_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => posSame_iff) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_if (behind_iff (fun _ => posSame_iff) fun _ _ => gives_pure) (gives_pure))
/-- :288-291: the two functions, or none for an AttributeError -/
def posIds (a b : V) : L (Option (V × V)) := do match ← tryL (α := (V × V)) (do let i ← rd a "info"; let x ← rd i "_file_id"; let i ← rd b "info"; let z ← rd i "_file_id"; return (x, z)) ["AttributeError"] with | .inl _e => (return none) | .inr p => (return some p)
def PosIds (a b : V) (w : World) (s : S) (y : R (Option (V × V))) : Prop := Caught (fun z' : R (V × V) => ReadP a "info" w s z' fun i s => ReadP i "_file_id" w s z' fun x s => ReadP b "info" w s z' fun i s => ReadP i "_file_id" w s z' fun z s => z' = (.ok ((x, z)), s)) ["AttributeError"] y (fun _e s => y = (.ok (none), s)) (fun p s => y = (.ok (some p), s))
theorem posIds_iff {a b w s y} : PosIds a b w s y ↔ Gives (posIds a b) w s y := by
  unfold PosIds posIds; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- The truth of `a != b`; tuples are compared by their members, and numbers by their value -/
def posNe (a b : V) : L Bool := do if isObj a = true then do let d ← fn "!=" [a, b] []; lift (truthM d) >>= fun d => return d else do if isObj b = true then do let d ← fn "!=" [b, a] []; lift (truthM d) >>= fun d => return d else return !cprEqual a b
def PosNe (a b : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj a = true → On (w.ask "!=" [a, b] s []) y fun d s => Truth d w s y fun d s => y = (.ok (d), s)) ∧ (¬(isObj a = true) → (isObj b = true → On (w.ask "!=" [b, a] s []) y fun d s => Truth d w s y fun d s => y = (.ok (d), s)) ∧ (¬(isObj b = true) → y = (.ok (!cprEqual a b), s)))
theorem posNe_iff {a b w s y} : PosNe a b w s y ↔ Gives (posNe a b) w s y := by
  unfold PosNe posNe; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure))
/-- :295-299: whether the function returns -/
def posDiffer (x z : V) : L Bool := do match ← tryL (α := Bool) (do let x ← app x [] []; let z ← app z [] []; posNe x z >>= fun d => return d) ["OSError", "ValueError"] with | .inl _e => (return true) | .inr d => (return d)
def PosDiffer (x z : V) (w : World) (s : S) (y : R Bool) : Prop := Caught (fun z' : R Bool => Called x [] [] w s z' fun x s => Called z [] [] w s z' fun z s => Behind (PosNe x z w s) z' fun d s => z' = (.ok (d), s)) ["OSError", "ValueError"] y (fun _e s => y = (.ok (true), s)) (fun d s => y = (.ok (d), s))
theorem posDiffer_iff {x z w s y} : PosDiffer x z w s y ↔ Gives (posDiffer x z) w s y := by
  unfold PosDiffer posDiffer; exact caught_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => posNe_iff) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- ensure_different_files(source, target) (:284-303) -/
def posDifferent (a : V × V) : L V := do let p ← posIds a.1 a.2; optL p (fun q => (do let d ← posDiffer q.1 q.2; if d = true then return V.none else posSame "Source and target are the same file" a.1 a.2 >>= fun v => return v)) (do let d ← posNe a.1 a.2; if d = true then return V.none else posSame "Source and target are the same file" a.1 a.2 >>= fun v => return v)
def PosDifferent (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (PosIds a.1 a.2 w s) y fun p s => (∀ q, p = some q → Behind (PosDiffer q.1 q.2 w s) y fun d s => (d = true → y = (.ok (V.none), s)) ∧ (¬d = true → Behind (PosSame "Source and target are the same file" a.1 a.2 w s) y fun v s => y = (.ok (v), s))) ∧ (p = none → Behind (PosNe a.1 a.2 w s) y fun d s => (d = true → y = (.ok (V.none), s)) ∧ (¬d = true → Behind (PosSame "Source and target are the same file" a.1 a.2 w s) y fun v s => y = (.ok (v), s)))
theorem posDifferent_iff {a w s y} : PosDifferent a w s y ↔ Gives (posDifferent a) w s y := by
  unfold PosDifferent posDifferent; exact behind_iff (fun _ => posIds_iff) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => posDiffer_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => posSame_iff) fun _ _ => gives_pure)) (behind_iff (fun _ => posNe_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => posSame_iff) fun _ _ => gives_pure))

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

