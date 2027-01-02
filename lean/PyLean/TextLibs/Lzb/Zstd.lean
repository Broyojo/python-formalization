import PyLean.TextLibs.Lzb.Files

/-! Lib/compression/zstd/_zstdfile.py and Lib/compression/zstd/__init__.py, CPython 3.15.2: the mirrors with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### _zstdfile.py -/
/-- _nbytes(dat) (:13-17) -/
def lzsBytes (v : V) : L V := optL (rawIn v) (fun t => (return .int t.length)) (do let m ← fn "memoryview" [v] []; Cs.withV m (fun mv => (rd mv "nbytes" >>= fun n => return n : L V)) >>= fun r => return r)
def LzsBytes (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (rawIn v) = some t → y = (.ok (.int t.length), s)) ∧ ((rawIn v) = none → On (w.ask "memoryview" [v] s []) y fun m s => Behind (fun z => Cs.WithV m (fun mv s z' => ReadP mv "nbytes" w s z' fun n s => z' = (.ok (n), s)) w s z) y fun r s => y = (.ok (r), s))
theorem lzsBytes_iff {v w s y} : LzsBytes v w s y ↔ Gives (lzsBytes v) w s y := by
  unfold LzsBytes lzsBytes; exact optL_iff (fun _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- `t.removesuffix("b")` -/
def lzsBare (t : T) : T := if t.getLast? = some 98 then t.dropLast else t
def LzsBare (t r : T) : Prop := (∀ u, t = u ++ [98] → r = u) ∧ ((¬∃ u, t = u ++ [98]) → r = t)
theorem lzsBare_iff {t r} : LzsBare t r ↔ r = lzsBare t := by
  unfold LzsBare lzsBare
  rcases List.eq_nil_or_concat t with rfl | ⟨u, c, rfl⟩
  · simp
  · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq, List.dropLast_concat]
    by_cases h : c = 98
    · subst h; rw [if_pos rfl]; exact ⟨fun g => g.1 u rfl, fun g => ⟨fun v e => by rw [g]; exact List.append_cancel_right e, fun n => absurd ⟨u, rfl⟩ n⟩⟩
    · rw [if_neg h]; exact ⟨fun g => g.2 fun ⟨v, e⟩ => h (by simpa using (List.append_inj_right' e rfl)), fun g => ⟨fun v e => absurd (by simpa using (List.append_inj_right' e rfl)) h, fun _ => g⟩⟩
/-- ZstdFile(file, /, mode='r', *, level=None, options=None, zstd_dict=None) -/
structure LzsBy where
  self : V
  file : V
  mode : Option V
  level : Option V
  options : Option V
  dict : Option V
/-- (:87-94) -/
def lzsBuffer (o p d : V) : L V := do let q ← rd o "_mode"; let b ← lzEq q 1; if b = true then lzReader "ZstdDecompressor" o [(cs "zstd_dict", d), (cs "options", p)] else return V.none
def LzsBuffer (o p d : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mode" w s y fun q s => Behind (LzEq q 1 w s) y fun b s => (b = true → LzReader "ZstdDecompressor" o [(cs "zstd_dict", d), (cs "options", p)] w s y) ∧ (¬b = true → y = (.ok (V.none), s))
theorem lzsBuffer_iff {o p d w s y} : LzsBuffer o p d w s y ↔ Gives (lzsBuffer o p d) w s y := by
  unfold LzsBuffer lzsBuffer; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (lzReader_iff) (gives_pure)
/-- (:77-94); t is the mode without its b. -/
def lzsTake (o f : V) (t : T) (p d : V) : L V := do let i ← lzPath f; if i = true then do let x ← fn "io.open" [f, .str (t ++ [98])] []; let _ ← sets o "_fp" x; let _ ← sets o "_close_fp" (.bool true); lzsBuffer o p d else do let i ← lzNamed f (if t = cs "r" then "read" else "write"); if i = true then do let _ ← sets o "_fp" f; lzsBuffer o p d else fail (typeX (cs "file must be a file-like object or a str, bytes, or PathLike object"))
def LzsTake (o f : V) (t : T) (p d : V) (w : World) (s : S) (y : R V) : Prop := Behind (LzPath f w s) y fun i s => (i = true → On (w.ask "io.open" [f, .str (t ++ [98])] s []) y fun x s => Put o "_fp" x w s y fun s => Put o "_close_fp" (.bool true) w s y fun s => LzsBuffer o p d w s y) ∧ (¬i = true → Behind (LzNamed f (if t = cs "r" then "read" else "write") w s) y fun i s => (i = true → Put o "_fp" f w s y fun s => LzsBuffer o p d w s y) ∧ (¬i = true → y = (.error (typeX (cs "file must be a file-like object or a str, bytes, or PathLike object")), s)))
theorem lzsTake_iff {o f t p d w s y} : LzsTake o f t p d w s y ↔ Gives (lzsTake o f t p d) w s y := by
  unfold LzsTake lzsTake; exact behind_iff (fun _ => lzPath_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => lzsBuffer_iff) (behind_iff (fun _ => lzNamed_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => lzsBuffer_iff) (gives_raise))
/-- (:63-94) -/
def lzsPick (o f : V) (t : T) (l p d : V) : L V := do if t = cs "r" then do if l = .none then do let _ ← sets o "_mode" (.int 1); lzsTake o f t p d else fail (typeX (cs "level is illegal in read mode")) else do if t = cs "w" ∨ t = cs "a" ∨ t = cs "x" then do if l = .none ∨ kindName l = cs "int" ∨ kindName l = cs "bool" then do let _ ← sets o "_mode" (.int 2); let c ← fn "ZstdCompressor" [] [(cs "level", l), (cs "options", p), (cs "zstd_dict", d)]; let _ ← sets o "_compressor" c; let _ ← sets o "_pos" (.int 0); lzsTake o f t p d else fail (typeX (cs "level must be int or None")) else do let r ← lift (repA (.str t)); fail (valueX (cs "Invalid mode: " ++ r))
def LzsPick (o f : V) (t : T) (l p d : V) (w : World) (s : S) (y : R V) : Prop := (t = cs "r" → (l = .none → Put o "_mode" (.int 1) w s y fun s => LzsTake o f t p d w s y) ∧ (¬l = .none → y = (.error (typeX (cs "level is illegal in read mode")), s))) ∧ (¬(t = cs "r") → (t = cs "w" ∨ t = cs "a" ∨ t = cs "x" → (l = .none ∨ kindName l = cs "int" ∨ kindName l = cs "bool" → Put o "_mode" (.int 2) w s y fun s => On (w.ask "ZstdCompressor" [] s [(cs "level", l), (cs "options", p), (cs "zstd_dict", d)]) y fun c s => Put o "_compressor" c w s y fun s => Put o "_pos" (.int 0) w s y fun s => LzsTake o f t p d w s y) ∧ (¬(l = .none ∨ kindName l = cs "int" ∨ kindName l = cs "bool") → y = (.error (typeX (cs "level must be int or None")), s))) ∧ (¬(t = cs "w" ∨ t = cs "a" ∨ t = cs "x") → RepW w y .whole (.str t) s fun r s => y = (.error (valueX (cs "Invalid mode: " ++ r)), s)))
theorem lzsPick_iff {o f t l p d w s y} : LzsPick o f t l p d w s y ↔ Gives (lzsPick o f t l p d) w s y := by
  unfold LzsPick lzsPick; exact gives_if (gives_if (step_iff (fun _ h => put_iff h) fun _ _ => lzsTake_iff) (gives_raise)) (gives_if (gives_if (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => lzsTake_iff) (gives_raise)) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise))
/-- __init__() (:33-94) -/
def lzsMake (a : LzsBy) : L V := do let m := dflt a.mode (st "r"); let l := dflt a.level .none; let p := dflt a.options .none; let d := dflt a.dict .none; let _ ← sets a.self "_fp" .none; let _ ← sets a.self "_close_fp" (.bool false); let _ ← sets a.self "_mode" (.int 0); let _ ← sets a.self "_buffer" .none; optL (strOf m) (fun t => (do if p = .none ∨ kindName p = cs "dict" then do let u := lzsBare t; lzsPick a.self a.file u l p d else fail (typeX (cs "options must be a dict or None")))) (fail (valueX (cs "mode must be a str")))
def LzsMake (a : LzsBy) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.mode (st "r") m → ∀ l, Arg a.level .none l → ∀ p, Arg a.options .none p → ∀ d, Arg a.dict .none d → Put a.self "_fp" .none w s y fun s => Put a.self "_close_fp" (.bool false) w s y fun s => Put a.self "_mode" (.int 0) w s y fun s => Put a.self "_buffer" .none w s y fun s => (∀ t, (strOf m) = some t → (p = .none ∨ kindName p = cs "dict" → ∀ u, LzsBare t u → LzsPick a.self a.file u l p d w s y) ∧ (¬(p = .none ∨ kindName p = cs "dict") → y = (.error (typeX (cs "options must be a dict or None")), s))) ∧ ((strOf m) = none → y = (.error (valueX (cs "mode must be a str")), s))
theorem lzsMake_iff {a w s y} : LzsMake a w s y ↔ Gives (lzsMake a) w s y := by
  unfold LzsMake lzsMake; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => optL_iff (fun _ => gives_if ((one_iff fun _ => lzsBare_iff).trans (lzsPick_iff)) (gives_raise)) (gives_raise)))))
/-- `getattr(self, '_buffer', None)` (:106) -/
def lzsHeld (o : V) : L V := do match ← tryL (α := V) (rd o "_buffer" >>= fun b => return b) ["AttributeError"] with | .inl _e => (return V.none) | .inr b => (return b)
def LzsHeld (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_buffer" w s z' fun b s => z' = (.ok (b), s)) ["AttributeError"] y (fun _e s => y = (.ok (V.none), s)) (fun b s => y = (.ok (b), s))
theorem lzsHeld_iff {o w s y} : LzsHeld o w s y ↔ Gives (lzsHeld o) w s y := by
  unfold LzsHeld lzsHeld; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- The body of the try (:104-111) -/
def lzsFlush (o : V) : L V := do let q ← rd o "_mode"; let b ← lzEq q 1; if b = true then do let h ← lzsHeld o; let b ← lift (truthM h); if b = true then do let f ← rd o "_buffer"; let _ ← me f "close" [] []; let _ ← sets o "_buffer" .none; return V.none else return V.none else do let q ← rd o "_mode"; let b ← lzEq q 2; if b = true then do let f ← rd o "flush"; let m ← rd o "FLUSH_FRAME"; let _ ← app f [m] []; let _ ← sets o "_compressor" .none; return V.none else return V.none
def LzsFlush (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mode" w s y fun q s => Behind (LzEq q 1 w s) y fun b s => (b = true → Behind (LzsHeld o w s) y fun h s => Truth h w s y fun b s => (b = true → ReadP o "_buffer" w s y fun f s => MethK f "close" [] [] w s y fun _ s => Put o "_buffer" .none w s y fun s => y = (.ok (V.none), s)) ∧ (¬b = true → y = (.ok (V.none), s))) ∧ (¬b = true → ReadP o "_mode" w s y fun q s => Behind (LzEq q 2 w s) y fun b s => (b = true → ReadP o "flush" w s y fun f s => ReadP o "FLUSH_FRAME" w s y fun m s => Called f [m] [] w s y fun _ s => Put o "_compressor" .none w s y fun s => y = (.ok (V.none), s)) ∧ (¬b = true → y = (.ok (V.none), s)))
theorem lzsFlush_iff {o w s y} : LzsFlush o w s y ↔ Gives (lzsFlush o) w s y := by
  unfold LzsFlush lzsFlush; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (behind_iff (fun _ => lzsHeld_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure)) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure))
/-- The finally (:112-119) -/
def lzsLast (o : V) (k : Names) : L V := do let _ ← sets o "_mode" (.int 0); lzShut "_close_fp" false o k
def LzsLast (o : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := Put o "_mode" (.int 0) w s y fun s => LzShut "_close_fp" false o k w s y
theorem lzsLast_iff {o k w s y} : LzsLast o k w s y ↔ Gives (lzsLast o k) w s y := by
  unfold LzsLast lzsLast; exact step_iff (fun _ h => put_iff h) fun _ _ => lzShut_iff
/-- close() (:96-119) -/
def lzsClose (o : V) : L V := do let f ← rd o "_fp"; if f = .none then return V.none else do match ← tryL (α := V) (lzsFlush o >>= fun v => return v) ["BaseException"] with | .inl e => (do let _ ← lzsLast o (handling e); fail e) | .inr _v => (lzsLast o [])
def LzsClose (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_fp" w s y fun f s => (f = .none → y = (.ok (V.none), s)) ∧ (¬f = .none → Caught (fun z' : R V => Behind (LzsFlush o w s) z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => Behind (LzsLast o (handling e) w s) y fun _ s => y = (.error e, s)) (fun _v s => LzsLast o [] w s y))
theorem lzsClose_iff {o w s y} : LzsClose o w s y ↔ Gives (lzsClose o) w s y := by
  unfold LzsClose lzsClose; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (caught_iff (fun _ => behind_iff (fun _ => lzsFlush_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => lzsLast_iff) fun _ _ => gives_raise) (fun _ _ => lzsLast_iff))
/-- write(data) (:121-136) -/
def lzsWrite (a : V × V) : L V := do let _ ← me a.1 "_check_can_write" [] []; let n ← lzsBytes a.2; lzPut a.1 a.2 n
def LzsWrite (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_check_can_write" [] [] w s y fun _ s => Behind (LzsBytes a.2 w s) y fun n s => LzPut a.1 a.2 n w s y
theorem lzsWrite_iff {a w s y} : LzsWrite a w s y ↔ Gives (lzsWrite a) w s y := by
  unfold LzsWrite lzsWrite; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => lzsBytes_iff) fun _ _ => lzPut_iff
/-- `self._compressor.last_mode == mode` (:156) -/
def lzsSame (o m : V) : L Bool := do let c ← rd o "_compressor"; let l ← rd c "last_mode"; let b ← lift (eqZ l m); lift (truthM b) >>= fun b => return b
def LzsSame (o m : V) (w : World) (s : S) (y : R Bool) : Prop := ReadP o "_compressor" w s y fun c s => ReadP c "last_mode" w s y fun l s => EqZ w y l m s fun b s => Truth b w s y fun b s => y = (.ok (b), s)
theorem lzsSame_iff {o m w s y} : LzsSame o m w s y ↔ Gives (lzsSame o m) w s y := by
  unfold LzsSame lzsSame; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- (:159-162) -/
def lzsOut (o m : V) : L V := do let c ← rd o "_compressor"; let d ← me c "flush" [m] []; let f ← rd o "_fp"; let _ ← me f "write" [d] []; let f ← rd o "_fp"; let h ← lzNamed f "flush"; if h = true then do let f ← rd o "_fp"; let _ ← me f "flush" [] []; return V.none else return V.none
def LzsOut (o m : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_compressor" w s y fun c s => MethK c "flush" [m] [] w s y fun d s => ReadP o "_fp" w s y fun f s => MethK f "write" [d] [] w s y fun _ s => ReadP o "_fp" w s y fun f s => Behind (LzNamed f "flush" w s) y fun h s => (h = true → ReadP o "_fp" w s y fun f s => MethK f "flush" [] [] w s y fun _ s => y = (.ok (V.none), s)) ∧ (¬h = true → y = (.ok (V.none), s))
theorem lzsOut_iff {o m w s y} : LzsOut o m w s y ↔ Gives (lzsOut o m) w s y := by
  unfold LzsOut lzsOut; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => lzNamed_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- flush(mode=FLUSH_BLOCK) (:138-162) -/
def lzsSync (a : V × Option V) : L V := do let m := dflt a.2 (.int 1); let q ← rd a.1 "_mode"; let b ← lzEq q 1; if b = true then return V.none else do let _ ← me a.1 "_check_not_closed" [] []; let x ← rd a.1 "FLUSH_BLOCK"; let z ← rd a.1 "FLUSH_FRAME"; let x ← lift (intL x); let z ← lift (intL z); let i ← lift (inInts m [x, z]); if i = true then do let b ← lzsSame a.1 m; if b = true then return V.none else lzsOut a.1 m else fail (valueX (cs "Invalid mode argument, expected either ZstdFile.FLUSH_FRAME or ZstdFile.FLUSH_BLOCK"))
def LzsSync (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.2 (.int 1) m → ReadP a.1 "_mode" w s y fun q s => Behind (LzEq q 1 w s) y fun b s => (b = true → y = (.ok (V.none), s)) ∧ (¬b = true → MethK a.1 "_check_not_closed" [] [] w s y fun _ s => ReadP a.1 "FLUSH_BLOCK" w s y fun x s => ReadP a.1 "FLUSH_FRAME" w s y fun z s => IntIs x s y fun x s => IntIs z s y fun z s => InInts m [x, z] w s y fun i s => (i = true → Behind (LzsSame a.1 m w s) y fun b s => (b = true → y = (.ok (V.none), s)) ∧ (¬b = true → LzsOut a.1 m w s y)) ∧ (¬i = true → y = (.error (valueX (cs "Invalid mode argument, expected either ZstdFile.FLUSH_FRAME or ZstdFile.FLUSH_BLOCK")), s)))
theorem lzsSync_iff {a w s y} : LzsSync a w s y ↔ Gives (lzsSync a) w s y := by
  unfold LzsSync lzsSync; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => intL_iff h) fun _ _ => step_iff (fun _ h => intL_iff h) fun _ _ => step_iff (fun _ h => inInts_iff h) fun _ _ => gives_if (behind_iff (fun _ => lzsSame_iff) fun _ _ => gives_if (gives_pure) (lzsOut_iff)) (gives_raise)))
/-- read(size=-1) (:164-173) -/
def lzsRead (a : V × Option V) : L V := do let n := dflt a.2 (.int (-1)); let _ ← me a.1 "_check_can_read" [] []; let b ← rd a.1 "_buffer"; me b "read" [if n = .none then .int (-1) else n] [] >>= fun r => return r
def LzsRead (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2 (.int (-1)) n → MethK a.1 "_check_can_read" [] [] w s y fun _ s => ReadP a.1 "_buffer" w s y fun b s => MethK b "read" [if n = .none then .int (-1) else n] [] w s y fun r s => y = (.ok (r), s)
theorem lzsRead_iff {a w s y} : LzsRead a w s y ↔ Gives (lzsRead a) w s y := by
  unfold LzsRead lzsRead; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- __next__() (:248-252) -/
def lzsNext (o : V) : L V := do let _ ← me o "_check_can_read" [] []; let b ← rd o "_buffer"; let r ← me b "readline" [] []; let b ← lift (truthM r); if b = true then return r else fail (builtinX "StopIteration" [] [])
def LzsNext (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_check_can_read" [] [] w s y fun _ s => ReadP o "_buffer" w s y fun b s => MethK b "readline" [] [] w s y fun r s => Truth r w s y fun b s => (b = true → y = (.ok (r), s)) ∧ (¬b = true → y = (.error (builtinX "StopIteration" [] []), s))
theorem lzsNext_iff {o w s y} : LzsNext o w s y ↔ Gives (lzsNext o) w s y := by
  unfold LzsNext lzsNext; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_raise)
/-- tell() (:254-260) -/
def lzsTell (o : V) : L V := do let _ ← me o "_check_not_closed" [] []; let q ← rd o "_mode"; let b ← lzEq q 1; if b = true then do let f ← rd o "_buffer"; me f "tell" [] [] >>= fun r => return r else do let q ← rd o "_mode"; let b ← lzEq q 2; if b = true then rd o "_pos" >>= fun p => return p else return V.none
def LzsTell (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_check_not_closed" [] [] w s y fun _ s => ReadP o "_mode" w s y fun q s => Behind (LzEq q 1 w s) y fun b s => (b = true → ReadP o "_buffer" w s y fun f s => MethK f "tell" [] [] w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → ReadP o "_mode" w s y fun q s => Behind (LzEq q 2 w s) y fun b s => (b = true → ReadP o "_pos" w s y fun p s => y = (.ok (p), s)) ∧ (¬b = true → y = (.ok (V.none), s)))
theorem lzsTell_iff {o w s y} : LzsTell o w s y ↔ Gives (lzsTell o) w s y := by
  unfold LzsTell lzsTell; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_pure))
/-- closed (:276-279) -/
def lzsGone (o : V) : L V := do let q ← rd o "_mode"; lift (eqZ q (.int 0)) >>= fun r => return r
def LzsGone (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mode" w s y fun q s => EqZ w y q (.int 0) s fun r s => y = (.ok (r), s)
theorem lzsGone_iff {o w s y} : LzsGone o w s y ↔ Gives (lzsGone o) w s y := by
  unfold LzsGone lzsGone; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => gives_pure
/-- open(file, /, mode='rb', *, level=None, options=None, zstd_dict=None, encoding=None, errors=None, newline=None) -/
structure LzsOpenBy where
  file : V
  mode : Option V
  level : Option V
  options : Option V
  dict : Option V
  encoding : Option V
  errors : Option V
  newline : Option V
/-- (:327-339) -/
def lzsText (t : Bool) (m e x n : V) : L V := do if t = true then do let b ← lzIn "b" m; if b = true then do let r ← lift (repA m); fail (valueX (cs "Invalid mode: " ++ r)) else return V.none else lzPlain "Argument \"" "\" not supported in binary mode" e x n
def LzsText (t : Bool) (m e x n : V) (w : World) (s : S) (y : R V) : Prop := (t = true → Behind (LzIn "b" m w s) y fun b s => (b = true → RepW w y .whole m s fun r s => y = (.error (valueX (cs "Invalid mode: " ++ r)), s)) ∧ (¬b = true → y = (.ok (V.none), s))) ∧ (¬t = true → LzPlain "Argument \"" "\" not supported in binary mode" e x n w s y)
theorem lzsText_iff {t m e x n w s y} : LzsText t m e x n w s y ↔ Gives (lzsText t m e x n) w s y := by
  unfold LzsText lzsText; exact gives_if (behind_iff (fun _ => lzIn_iff) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (gives_pure)) (lzPlain_iff)
/-- (:296-347) -/
def lzsOpen (a : LzsOpenBy) : L V := do let m := dflt a.mode (st "rb"); let l := dflt a.level .none; let p := dflt a.options .none; let d := dflt a.dict .none; let e := dflt a.encoding .none; let x := dflt a.errors .none; let n := dflt a.newline .none; let t ← lzIn "t" m; let m ← lzDrop m; let _ ← lzsText t m e x n; let b ← fn "ZstdFile" [a.file, m] [(cs "level", l), (cs "options", p), (cs "zstd_dict", d)]; if t = true then fn "io.TextIOWrapper" [b, e, x, n] [] >>= fun r => return r else return b
def LzsOpen (a : LzsOpenBy) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.mode (st "rb") m → ∀ l, Arg a.level .none l → ∀ p, Arg a.options .none p → ∀ d, Arg a.dict .none d → ∀ e, Arg a.encoding .none e → ∀ x, Arg a.errors .none x → ∀ n, Arg a.newline .none n → Behind (LzIn "t" m w s) y fun t s => Behind (LzDrop m w s) y fun m s => Behind (LzsText t m e x n w s) y fun _ s => On (w.ask "ZstdFile" [a.file, m] s [(cs "level", l), (cs "options", p), (cs "zstd_dict", d)]) y fun b s => (t = true → On (w.ask "io.TextIOWrapper" [b, e, x, n] s []) y fun r s => y = (.ok (r), s)) ∧ (¬t = true → y = (.ok (b), s))
theorem lzsOpen_iff {a w s y} : LzsOpen a w s y ↔ Gives (lzsOpen a) w s y := by
  unfold LzsOpen lzsOpen; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => lzIn_iff) fun _ _ => behind_iff (fun _ => lzDrop_iff) fun _ _ => behind_iff (fun _ => lzsText_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure))))))))

/-! ### __init__.py -/
/-- FrameInfo.__init__() (:49-51). FrameInfo(decompressed_size, dictionary_id) -/
def lzsInfo (a : V × V × V) : L V := do let _ ← fn "super().__setattr__" [a.1, st "decompressed_size", a.2.1] []; let _ ← fn "super().__setattr__" [a.1, st "dictionary_id", a.2.2] []; return V.none
def LzsInfo (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__setattr__" [a.1, st "decompressed_size", a.2.1] s []) y fun _ s => On (w.ask "super().__setattr__" [a.1, st "dictionary_id", a.2.2] s []) y fun _ s => y = (.ok (V.none), s)
theorem lzsInfo_iff {a w s y} : LzsInfo a w s y ↔ Gives (lzsInfo a) w s y := by
  unfold LzsInfo lzsInfo; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- FrameInfo.__repr__() (:53-55) -/
def lzsShow (o : V) : L V := do let d ← rd o "decompressed_size"; let d ← lift (fmtA d); let i ← rd o "dictionary_id"; let i ← lift (fmtA i); return .str (cs "FrameInfo(decompressed_size=" ++ (d ++ (cs ", dictionary_id=" ++ (i ++ cs ")"))))
def LzsShow (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "decompressed_size" w s y fun d s => FmtA d w s y fun d s => ReadP o "dictionary_id" w s y fun i s => FmtA i w s y fun i s => y = (.ok (.str (cs "FrameInfo(decompressed_size=" ++ (d ++ (cs ", dictionary_id=" ++ (i ++ cs ")"))))), s)
theorem lzsShow_iff {o w s y} : LzsShow o w s y ↔ Gives (lzsShow o) w s y := by
  unfold LzsShow lzsShow; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure
/-- FrameInfo.__setattr__(name, _) (:57-58) -/
def lzsFixed (a : V × V × V) : L V := do let r ← lift (repA a.2.1); fail (builtinX "AttributeError" [] (cs "can't set attribute " ++ r))
def LzsFixed (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole a.2.1 s fun r s => y = (.error (builtinX "AttributeError" [] (cs "can't set attribute " ++ r)), s)
theorem lzsFixed_iff {a w s y} : LzsFixed a w s y ↔ Gives (lzsFixed a) w s y := by
  unfold LzsFixed lzsFixed; exact step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise
/-- `*v` in a call -/
def lzsStar (v : V) : L (List V) := do if isObj v = true then listL v >>= fun l => return l else lift (argsM v) >>= fun l => return l
def LzsStar (v : V) (w : World) (s : S) (y : R (List V)) : Prop := (isObj v = true → ListOf v w s y fun l s => y = (.ok (l), s)) ∧ (¬(isObj v = true) → ArgsAt v w s y fun l s => y = (.ok (l), s))
theorem lzsStar_iff {v w s y} : LzsStar v w s y ↔ Gives (lzsStar v) w s y := by
  unfold LzsStar lzsStar; exact gives_if (listOf_iff fun _ _ => gives_pure) (step_iff (fun _ h => argsM_iff h) fun _ _ => gives_pure)
/-- get_frame_info(frame_buffer) (:61-76) -/
def lzsHead (v : V) : L V := do let t ← fn "_zstd.get_frame_info" [v] []; let l ← lzsStar t; fn "FrameInfo" l [] >>= fun r => return r
def LzsHead (v : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_zstd.get_frame_info" [v] s []) y fun t s => Behind (LzsStar t w s) y fun l s => On (w.ask "FrameInfo" l s []) y fun r s => y = (.ok (r), s)
theorem lzsHead_iff {v w s y} : LzsHead v w s y ↔ Gives (lzsHead v) w s y := by
  unfold LzsHead lzsHead; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => lzsStar_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- `tuple(_nbytes(sample) for sample in samples)`: a StopIteration does not come out of the generator. -/
def lzsSizes (l : List V) : L (List V) := do match ← tryL (α := (List V)) ((forL (V.list l) ([] : List V) fun r x => (do let n ← lzsBytes x; return r ++ [n])) >>= fun r => return r) ["StopIteration"] with | .inl _e => (fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))) | .inr r => (return r)
def LzsSizes (l : List V) (w : World) (s : S) (y : R (List V)) : Prop := Caught (fun z' : R (List V) => For (V.list l) ([] : List V) (fun r x s z' => Behind (LzsBytes x w s) z' fun n s => z' = (.ok (r ++ [n]), s)) w s z' fun r s => z' = (.ok (r), s)) ["StopIteration"] y (fun _e s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) (fun r s => y = (.ok (r), s))
theorem lzsSizes_iff {l w s y} : LzsSizes l w s y ↔ Gives (lzsSizes l) w s y := by
  unfold LzsSizes lzsSizes; exact caught_iff (fun _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => lzsBytes_iff) fun _ _ => gives_pure) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- train_dict(samples, dict_size), and the name of the type of each object -/
structure LzsTrainBy where
  samples : V
  size : V
  kind : V → T
def lzsWhole (v : V) : Bool := decide (kindName v = cs "int" ∨ kindName v = cs "bool")
/-- (:79-97) -/
def lzsTrain (a : LzsTrainBy) : L V := do if lzsWhole a.size = true then do let l ← listL a.samples; let b ← lift (bufsM a.kind 0 l); let z ← lzsSizes l; if b.flatten = [] then fail (valueX (cs "samples contained no data; can't train dictionary.")) else do let d ← fn "_zstd.train_dict" [bytesV b.flatten, V.list z, a.size] []; fn "ZstdDict" [d] [] >>= fun r => return r else do let r ← lift (repA (.str (if isObj a.size = true then a.kind a.size else kindName a.size))); fail (typeX (cs "dict_size must be an int object, not " ++ (r ++ cs ".")))
def LzsTrain (a : LzsTrainBy) (w : World) (s : S) (y : R V) : Prop := (lzsWhole a.size = true → ListOf a.samples w s y fun l s => Bufs a.kind w y 0 l s fun b s => Behind (LzsSizes l w s) y fun z s => (b.flatten = [] → y = (.error (valueX (cs "samples contained no data; can't train dictionary.")), s)) ∧ (¬(b.flatten = []) → On (w.ask "_zstd.train_dict" [bytesV b.flatten, V.list z, a.size] s []) y fun d s => On (w.ask "ZstdDict" [d] s []) y fun r s => y = (.ok (r), s))) ∧ (¬(lzsWhole a.size = true) → RepW w y .whole (.str (if isObj a.size = true then a.kind a.size else kindName a.size)) s fun r s => y = (.error (typeX (cs "dict_size must be an int object, not " ++ (r ++ cs "."))), s))
theorem lzsTrain_iff {a w s y} : LzsTrain a w s y ↔ Gives (lzsTrain a) w s y := by
  unfold LzsTrain lzsTrain; exact gives_if (listOf_iff fun _ _ => step_iff (fun _ h => bufs_iff h) fun _ _ => behind_iff (fun _ => lzsSizes_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- finalize_dict(zstd_dict, /, samples, dict_size, level), and the name of the type of each object -/
structure LzsEndBy where
  dict : V
  samples : V
  size : V
  level : V
  kind : V → T
/-- `isinstance(v, ZstdDict)` -/
def lzsIsDict (v : V) : L Bool := do if isObj v = true then askF "isinstance" [v, cls "ZstdDict"] [] >>= fun b => return b else return false
def LzsIsDict (v : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj v = true → Behind (AskF "isinstance" [v, cls "ZstdDict"] [] w s) y fun b s => y = (.ok (b), s)) ∧ (¬(isObj v = true) → y = (.ok (false), s))
theorem lzsIsDict_iff {v w s y} : LzsIsDict v w s y ↔ Gives (lzsIsDict v) w s y := by
  unfold LzsIsDict lzsIsDict; exact gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) (gives_pure)
/-- (:100-135) -/
def lzsFinal (a : LzsEndBy) : L V := do let i ← lzsIsDict a.dict; if i = true then do if lzsWhole a.size = true then do if lzsWhole a.level = true then do let l ← listL a.samples; let b ← lift (bufsM a.kind 0 l); let z ← lzsSizes l; if b.flatten = [] then fail (valueX (cs "The samples are empty content, can't finalize the dictionary.")) else do let c ← rd a.dict "dict_content"; let d ← fn "_zstd.finalize_dict" [c, bytesV b.flatten, V.list z, a.size, a.level] []; fn "ZstdDict" [d] [] >>= fun r => return r else fail (typeX (cs "level argument should be an int object.")) else fail (typeX (cs "dict_size argument should be an int object.")) else fail (typeX (cs "zstd_dict argument should be a ZstdDict object."))
def LzsFinal (a : LzsEndBy) (w : World) (s : S) (y : R V) : Prop := Behind (LzsIsDict a.dict w s) y fun i s => (i = true → (lzsWhole a.size = true → (lzsWhole a.level = true → ListOf a.samples w s y fun l s => Bufs a.kind w y 0 l s fun b s => Behind (LzsSizes l w s) y fun z s => (b.flatten = [] → y = (.error (valueX (cs "The samples are empty content, can't finalize the dictionary.")), s)) ∧ (¬(b.flatten = []) → ReadP a.dict "dict_content" w s y fun c s => On (w.ask "_zstd.finalize_dict" [c, bytesV b.flatten, V.list z, a.size, a.level] s []) y fun d s => On (w.ask "ZstdDict" [d] s []) y fun r s => y = (.ok (r), s))) ∧ (¬(lzsWhole a.level = true) → y = (.error (typeX (cs "level argument should be an int object.")), s))) ∧ (¬(lzsWhole a.size = true) → y = (.error (typeX (cs "dict_size argument should be an int object.")), s))) ∧ (¬i = true → y = (.error (typeX (cs "zstd_dict argument should be a ZstdDict object.")), s))
theorem lzsFinal_iff {a w s y} : LzsFinal a w s y ↔ Gives (lzsFinal a) w s y := by
  unfold LzsFinal lzsFinal; exact behind_iff (fun _ => lzsIsDict_iff) fun _ _ => gives_if (gives_if (gives_if (listOf_iff fun _ _ => step_iff (fun _ h => bufs_iff h) fun _ _ => behind_iff (fun _ => lzsSizes_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)) (gives_raise)) (gives_raise)) (gives_raise)
/-- compress(data, level=None, options=None, zstd_dict=None) -/
structure LzsPackBy where
  data : V
  level : Option V
  options : Option V
  dict : Option V
/-- (:138-151) -/
def lzsPack (a : LzsPackBy) : L V := do let l := dflt a.level .none; let p := dflt a.options .none; let d := dflt a.dict .none; let c ← fn "ZstdCompressor" [] [(cs "level", l), (cs "options", p), (cs "zstd_dict", d)]; me c "compress" [a.data] [(cs "mode", .int 2)] >>= fun r => return r
def LzsPack (a : LzsPackBy) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.level .none l → ∀ p, Arg a.options .none p → ∀ d, Arg a.dict .none d → On (w.ask "ZstdCompressor" [] s [(cs "level", l), (cs "options", p), (cs "zstd_dict", d)]) y fun c s => MethK c "compress" [a.data] [(cs "mode", .int 2)] w s y fun r s => y = (.ok (r), s)
theorem lzsPack_iff {a w s y} : LzsPack a w s y ↔ Gives (lzsPack a) w s y := by
  unfold LzsPack lzsPack; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)))
/-- One turn of `while True` (:165-173) -/
def lzsTurn (p d : V) (q : LzAt) : L (LzAt ⊕ List V) := do let c ← fn "ZstdDecompressor" [] [(cs "options", p), (cs "zstd_dict", d)]; let r ← me c "decompress" [q.1] []; let e ← flagL c "eof"; if e = true then do let u ← rd c "unused_data"; let b ← lift (truthM u); if b = true then return .inl (u, q.2 ++ [r]) else return .inr (q.2 ++ [r]) else fail (builtinX "ZstdError" [] (cs "Compressed data ended before the end-of-stream marker was reached"))
def LzsTurn (p d : V) (w : World) (q : LzAt) (s : S) (y : R (LzAt ⊕ List V)) : Prop := On (w.ask "ZstdDecompressor" [] s [(cs "options", p), (cs "zstd_dict", d)]) y fun c s => MethK c "decompress" [q.1] [] w s y fun r s => Behind (FlagL c "eof" w s) y fun e s => (e = true → ReadP c "unused_data" w s y fun u s => Truth u w s y fun b s => (b = true → y = (.ok (.inl (u, q.2 ++ [r])), s)) ∧ (¬b = true → y = (.ok (.inr (q.2 ++ [r])), s))) ∧ (¬e = true → y = (.error (builtinX "ZstdError" [] (cs "Compressed data ended before the end-of-stream marker was reached")), s))
theorem lzsTurn_iff {p d w q s y} : LzsTurn p d w q s y ↔ Gives (lzsTurn p d q) w s y := by
  unfold LzsTurn lzsTurn; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)) (gives_raise)
/-- decompress(data, zstd_dict=None, options=None), and the name of the type of each object -/
structure LzsUnpackBy where
  data : V
  dict : Option V
  options : Option V
  kind : V → T
/-- (:154-174) -/
def lzsUnpack (a : LzsUnpackBy) : L V := do let d := dflt a.dict .none; let p := dflt a.options .none; let l ← loop (lzsTurn p d) (a.data, ([] : List V)); let b ← lift (bufsM a.kind 0 l); return bytesV b.flatten
def LzsUnpack (a : LzsUnpackBy) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.dict .none d → ∀ p, Arg a.options .none p → Behind (Runs (LzsTurn p d w) (a.data, ([] : List V)) s) y fun l s => Bufs a.kind w y 0 l s fun b s => y = (.ok (bytesV b.flatten), s)
theorem lzsUnpack_iff {a w s y} : LzsUnpack a w s y ↔ Gives (lzsUnpack a) w s y := by
  unfold LzsUnpack lzsUnpack; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => gives_loop (At := LzsTurn _ _ w) (step := lzsTurn _ _) fun _ _ _ => lzsTurn_iff) fun _ _ => step_iff (fun _ h => bufs_iff h) fun _ _ => gives_pure))
/-- bounds() of CompressionParameter (c = true, :203-208) and of DecompressionParameter (c = false, :216-221) -/
def lzsBounds (c : Bool) (o : V) : L V := do let v ← rd o "value"; fn "_zstd.get_param_bounds" [v] [(cs "is_compress", .bool c)] >>= fun r => return r
def LzsBounds (c : Bool) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "value" w s y fun v s => On (w.ask "_zstd.get_param_bounds" [v] s [(cs "is_compress", .bool c)]) y fun r s => y = (.ok (r), s)
theorem lzsBounds_iff {c o w s y} : LzsBounds c o w s y ↔ Gives (lzsBounds c o) w s y := by
  unfold LzsBounds lzsBounds; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

