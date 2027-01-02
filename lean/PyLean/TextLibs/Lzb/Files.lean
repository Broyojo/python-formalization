import PyLean.TextLibs.Lzb.Streams

/-! Lib/lzma.py and Lib/bz2.py, and what Lib/compression/zstd/_zstdfile.py shares with them, CPython 3.15.2: the mirrors with their laws. The line numbers are those of the file that is named with them. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### The methods that the three classes share but for a name or a number -/
/-- `self.c(); return self._buffer.f(x)`, where x has the default d. -/
def lzAsk (c f : String) (d : V) (a : V × Option V) : L V := do let n := dflt a.2 d; let _ ← me a.1 c [] []; let b ← rd a.1 "_buffer"; me b f [n] [] >>= fun r => return r
def LzAsk (c f : String) (d : V) (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2 d n → MethK a.1 c [] [] w s y fun _ s => ReadP a.1 "_buffer" w s y fun b s => MethK b f [n] [] w s y fun r s => y = (.ok (r), s)
theorem lzAsk_iff {c f d a w s y} : LzAsk c f d a w s y ↔ Gives (lzAsk c f d a) w s y := by
  unfold LzAsk lzAsk; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- The same for an argument without a default -/
def lzAsk1 (c f : String) (a : V × V) : L V := do let _ ← me a.1 c [] []; let b ← rd a.1 "_buffer"; me b f [a.2] [] >>= fun r => return r
def LzAsk1 (c f : String) (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 c [] [] w s y fun _ s => ReadP a.1 "_buffer" w s y fun b s => MethK b f [a.2] [] w s y fun r s => y = (.ok (r), s)
theorem lzAsk1_iff {c f a w s y} : LzAsk1 c f a w s y ↔ Gives (lzAsk1 c f a) w s y := by
  unfold LzAsk1 lzAsk1; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- read1(size=-1): lzma.py:210-220, bz2.py:174-184, _zstdfile.py:175-188 -/
def lzRead1 (a : V × Option V) : L V := do let n := dflt a.2 (.int (-1)); let _ ← me a.1 "_check_can_read" [] []; let b ← lift (ltZ n (.int 0)); let b ← lift (truthM b); let b' ← rd a.1 "_buffer"; me b' "read1" [if b = true then .int 131072 else n] [] >>= fun r => return r
def LzRead1 (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2 (.int (-1)) n → MethK a.1 "_check_can_read" [] [] w s y fun _ s => LtZ n (.int 0) w s y fun b s => Truth b w s y fun b s => ReadP a.1 "_buffer" w s y fun b' s => MethK b' "read1" [if b = true then .int 131072 else n] [] w s y fun r s => y = (.ok (r), s)
theorem lzRead1_iff {a w s y} : LzRead1 a w s y ↔ Gives (lzRead1 a) w s y := by
  unfold LzRead1 lzRead1; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- seek(offset, whence=0): lzma.py:253-269, bz2.py:253-269, _zstdfile.py:217-235 -/
def lzGoto (c : String) (a : V × V × Option V) : L V := do let h := dflt a.2.2 (.int 0); let _ ← me a.1 c [] []; let b ← rd a.1 "_buffer"; me b "seek" [a.2.1, h] [] >>= fun r => return r
def LzGoto (c : String) (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ h, Arg a.2.2 (.int 0) h → MethK a.1 c [] [] w s y fun _ s => ReadP a.1 "_buffer" w s y fun b s => MethK b "seek" [a.2.1, h] [] w s y fun r s => y = (.ok (r), s)
theorem lzGoto_iff {c a w s y} : LzGoto c a w s y ↔ Gives (lzGoto c a) w s y := by
  unfold LzGoto lzGoto; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- readable() and writable(): lzma.py:180-188, bz2.py:143-151, _zstdfile.py:285-293; m is the number of the mode. -/
def lzHas (m : Int) (o : V) : L V := do let _ ← me o "_check_not_closed" [] []; let q ← rd o "_mode"; lift (eqZ q (.int m)) >>= fun r => return r
def LzHas (m : Int) (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_check_not_closed" [] [] w s y fun _ s => ReadP o "_mode" w s y fun q s => EqZ w y q (.int m) s fun r s => y = (.ok (r), s)
theorem lzHas_iff {m o w s y} : LzHas m o w s y ↔ Gives (lzHas m o) w s y := by
  unfold LzHas lzHas; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => gives_pure
/-- seekable(): lzma.py:176-178, bz2.py:139-141, _zstdfile.py:281-283 -/
def lzSeeks (o : V) : L V := do let r ← me o "readable" [] []; let b ← lift (truthM r); if b = true then do let q ← rd o "_buffer"; me q "seekable" [] [] >>= fun s' => return s' else return r
def LzSeeks (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "readable" [] [] w s y fun r s => Truth r w s y fun b s => (b = true → ReadP o "_buffer" w s y fun q s => MethK q "seekable" [] [] w s y fun s' s => y = (.ok (s'), s)) ∧ (¬b = true → y = (.ok (r), s))
theorem lzSeeks_iff {o w s y} : LzSeeks o w s y ↔ Gives (lzSeeks o) w s y := by
  unfold LzSeeks lzSeeks; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- fileno(): lzma.py:171-174, bz2.py:134-137, _zstdfile.py:262-265 -/
def lzNo (o : V) : L V := do let _ ← me o "_check_not_closed" [] []; let f ← rd o "_fp"; me f "fileno" [] [] >>= fun r => return r
def LzNo (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_check_not_closed" [] [] w s y fun _ s => ReadP o "_fp" w s y fun f s => MethK f "fileno" [] [] w s y fun r s => y = (.ok (r), s)
theorem lzNo_iff {o w s y} : LzNo o w s y ↔ Gives (lzNo o) w s y := by
  unfold LzNo lzNo; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- name: lzma.py:162-165, bz2.py:125-128, _zstdfile.py:267-270 -/
def lzName (o : V) : L V := do let _ ← me o "_check_not_closed" [] []; let f ← rd o "_fp"; rd f "name" >>= fun r => return r
def LzName (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_check_not_closed" [] [] w s y fun _ s => ReadP o "_fp" w s y fun f s => ReadP f "name" w s y fun r s => y = (.ok (r), s)
theorem lzName_iff {o w s y} : LzName o w s y ↔ Gives (lzName o) w s y := by
  unfold LzName lzName; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- mode: lzma.py:167-169, bz2.py:130-132, _zstdfile.py:272-274; m is _MODE_WRITE. -/
def lzMode (m : Int) (o : V) : L V := do let q ← rd o "_mode"; let b ← lzEq q m; return (if b = true then st "wb" else st "rb")
def LzMode (m : Int) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mode" w s y fun q s => Behind (LzEq q m w s) y fun b s => y = (.ok ((if b = true then st "wb" else st "rb")), s)
theorem lzMode_iff {m o w s y} : LzMode m o w s y ↔ Gives (lzMode m o) w s y := by
  unfold LzMode lzMode; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => lzEq_iff) fun _ _ => gives_pure
/-- tell(): lzma.py:271-276, bz2.py:271-276 -/
def lzTellF (o : V) : L V := do let _ ← me o "_check_not_closed" [] []; let q ← rd o "_mode"; let b ← lzEq q 1; if b = true then do let f ← rd o "_buffer"; me f "tell" [] [] >>= fun r => return r else rd o "_pos" >>= fun p => return p
def LzTellF (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_check_not_closed" [] [] w s y fun _ s => ReadP o "_mode" w s y fun q s => Behind (LzEq q 1 w s) y fun b s => (b = true → ReadP o "_buffer" w s y fun f s => MethK f "tell" [] [] w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → ReadP o "_pos" w s y fun p s => y = (.ok (p), s))
theorem lzTellF_iff {o w s y} : LzTellF o w s y ↔ Gives (lzTellF o) w s y := by
  unfold LzTellF lzTellF; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)
/-- closed: lzma.py:157-160, bz2.py:120-123 -/
def lzGone (o : V) : L V := do let f ← rd o "_fp"; return .bool (decide (f = .none))
def LzGone (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_fp" w s y fun f s => y = (.ok (.bool (decide (f = .none))), s)
theorem lzGone_iff {o w s y} : LzGone o w s y ↔ Gives (lzGone o) w s y := by
  unfold LzGone lzGone; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- The end of write(): z is the data that compress() gets and n its length: lzma.py:248-251, bz2.py:238-241, _zstdfile.py:133-136 -/
def lzPut (o z n : V) : L V := do let c ← rd o "_compressor"; let z ← me c "compress" [z] []; let f ← rd o "_fp"; let _ ← me f "write" [z] []; let p ← rd o "_pos"; let p ← lift (plusM "+=" p n); let _ ← sets o "_pos" p; return n
def LzPut (o z n : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_compressor" w s y fun c s => MethK c "compress" [z] [] w s y fun z s => ReadP o "_fp" w s y fun f s => MethK f "write" [z] [] w s y fun _ s => ReadP o "_pos" w s y fun p s => PlusAt "+=" p n w s y fun p s => Put o "_pos" p w s y fun s => y = (.ok (n), s)
theorem lzPut_iff {o z n w s y} : LzPut o z n w s y ↔ Gives (lzPut o z n) w s y := by
  unfold LzPut lzPut; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- write(data): lzma.py:232-251, bz2.py:222-241 -/
def lzWrite (a : V × V) : L V := do let _ ← me a.1 "_check_can_write" [] []; optL (rawIn a.2) (fun t => (lzPut a.1 a.2 (.int t.length))) (do let m ← fn "memoryview" [a.2] []; let n ← rd m "nbytes"; lzPut a.1 m n)
def LzWrite (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_check_can_write" [] [] w s y fun _ s => (∀ t, (rawIn a.2) = some t → LzPut a.1 a.2 (.int t.length) w s y) ∧ ((rawIn a.2) = none → On (w.ask "memoryview" [a.2] s []) y fun m s => ReadP m "nbytes" w s y fun n s => LzPut a.1 m n w s y)
theorem lzWrite_iff {a w s y} : LzWrite a w s y ↔ Gives (lzWrite a) w s y := by
  unfold LzWrite lzWrite; exact step_iff (fun _ h => methK_iff' h) fun _ _ => optL_iff (fun _ => lzPut_iff) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => lzPut_iff)

/-! ### close() -/
/-- What is set last; more is whether _buffer is among it. -/
def lzForget (c : String) (more : Bool) (o : V) : L V := do let _ ← sets o "_fp" .none; let _ ← sets o c (.bool false); if more = true then do let _ ← sets o "_buffer" .none; return V.none else return V.none
def LzForget (c : String) (more : Bool) (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_fp" .none w s y fun s => Put o c (.bool false) w s y fun s => (more = true → Put o "_buffer" .none w s y fun s => y = (.ok (V.none), s)) ∧ (¬more = true → y = (.ok (V.none), s))
theorem lzForget_iff {c more o w s y} : LzForget c more o w s y ↔ Gives (lzForget c more o) w s y := by
  unfold LzForget lzForget; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure)
/-- The `try: ... finally: ...` in the finally: lzma.py:149-155, bz2.py:111-118, _zstdfile.py:114-119; c is the attribute that says whether the file is to be closed. -/
def lzShut (c : String) (more : Bool) (o : V) (k : Names) : L V := do match ← tryL (α := V) (do let b ← flagL o c; if b = true then do let f ← rd o "_fp"; me f "close" [] k >>= fun r => return r else return V.none) ["BaseException"] with | .inl e => (do let _ ← lzForget c more o; fail e) | .inr _v => (lzForget c more o)
def LzShut (c : String) (more : Bool) (o : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (FlagL o c w s) z' fun b s => (b = true → ReadP o "_fp" w s z' fun f s => MethK f "close" [] k w s z' fun r s => z' = (.ok (r), s)) ∧ (¬b = true → z' = (.ok (V.none), s))) ["BaseException"] y (fun e s => Behind (LzForget c more o w s) y fun _ s => y = (.error e, s)) (fun _v s => LzForget c more o w s y)
theorem lzShut_iff {c more o k w s y} : LzShut c more o k w s y ↔ Gives (lzShut c more o k) w s y := by
  unfold LzShut lzShut; exact caught_iff (fun _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)) (fun _ _ => behind_iff (fun _ => lzForget_iff) fun _ _ => gives_raise) (fun _ _ => lzForget_iff)
/-- The body of the try: lzma.py:142-147, bz2.py:105-109 -/
def lzFlush (bz : Bool) (o : V) : L V := do let q ← rd o "_mode"; let b ← lzEq q 1; if b = true then do let f ← rd o "_buffer"; let _ ← me f "close" [] []; if bz = true then return V.none else do let _ ← sets o "_buffer" .none; return V.none else do let q ← rd o "_mode"; let b ← lzEq q 3; if b = true then do let f ← rd o "_fp"; let w' ← rd f "write"; let c ← rd o "_compressor"; let z ← me c "flush" [] []; let _ ← app w' [z] []; let _ ← sets o "_compressor" .none; return V.none else return V.none
def LzFlush (bz : Bool) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mode" w s y fun q s => Behind (LzEq q 1 w s) y fun b s => (b = true → ReadP o "_buffer" w s y fun f s => MethK f "close" [] [] w s y fun _ s => (bz = true → y = (.ok (V.none), s)) ∧ (¬bz = true → Put o "_buffer" .none w s y fun s => y = (.ok (V.none), s))) ∧ (¬b = true → ReadP o "_mode" w s y fun q s => Behind (LzEq q 3 w s) y fun b s => (b = true → ReadP o "_fp" w s y fun f s => ReadP f "write" w s y fun w' s => ReadP o "_compressor" w s y fun c s => MethK c "flush" [] [] w s y fun z s => Called w' [z] [] w s y fun _ s => Put o "_compressor" .none w s y fun s => y = (.ok (V.none), s)) ∧ (¬b = true → y = (.ok (V.none), s)))
theorem lzFlush_iff {bz o w s y} : LzFlush bz o w s y ↔ Gives (lzFlush bz o) w s y := by
  unfold LzFlush lzFlush; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure))
/-- close(): lzma.py:134-155 for bz = false, bz2.py:97-118 for bz = true -/
def lzClose (bz : Bool) (o : V) : L V := do let c ← flagL o "closed"; if c = true then return V.none else do match ← tryL (α := V) (lzFlush bz o >>= fun v => return v) ["BaseException"] with | .inl e => (do let _ ← lzShut "_closefp" bz o (handling e); fail e) | .inr _v => (lzShut "_closefp" bz o [])
def LzClose (bz : Bool) (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "closed" w s) y fun c s => (c = true → y = (.ok (V.none), s)) ∧ (¬c = true → Caught (fun z' : R V => Behind (LzFlush bz o w s) z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => Behind (LzShut "_closefp" bz o (handling e) w s) y fun _ s => y = (.error e, s)) (fun _v s => LzShut "_closefp" bz o [] w s y))
theorem lzClose_iff {bz o w s y} : LzClose bz o w s y ↔ Gives (lzClose bz o) w s y := by
  unfold LzClose lzClose; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (caught_iff (fun _ => behind_iff (fun _ => lzFlush_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => lzShut_iff) fun _ _ => gives_raise) (fun _ _ => lzShut_iff))

/-! ### __init__() of LZMAFile and BZ2File -/
/-- `v in (t, ...)` for a tuple of texts: v is asked whether it is equal to one after the other, up to the first that is. -/
def lzAmong (v : V) : List String → L Bool
  | [] => return false
  | t :: l => do let b ← dmbIs v t; if b = true then return true else lzAmong v l
def LzAmong (v : V) : List String → World → S → R Bool → Prop
  | [], _, s, y => y = (.ok false, s)
  | t :: l, w, s, y => Behind (DmbIs v t w s) y fun b s => (b = true → y = (.ok true, s)) ∧ (¬b = true → LzAmong v l w s y)
theorem lzAmong_iff {v w y} : ∀ {l s}, LzAmong v l w s y ↔ Gives (lzAmong v l) w s y
  | [], _ => gives_pure
  | _ :: _, _ => behind_iff (fun _ => dmbIs_iff) fun _ _ => gives_if gives_pure lzAmong_iff
/-- `t in v`, for a text t -/
def lzIn (t : String) (v : V) : L Bool := do if kindName v = cs "dict" then return decide (V.str (cs t) ∈ (itemsU v).getD []) else lift (inList t v) >>= fun b => return b
def LzIn (t : String) (v : V) (w : World) (s : S) (y : R Bool) : Prop := (kindName v = cs "dict" → y = (.ok (decide (V.str (cs t) ∈ (itemsU v).getD [])), s)) ∧ (¬(kindName v = cs "dict") → InList t v w s y fun b s => y = (.ok (b), s))
theorem lzIn_iff {t v w s y} : LzIn t v w s y ↔ Gives (lzIn t v) w s y := by
  unfold LzIn lzIn; exact gives_if (gives_pure) (step_iff (fun _ h => inList_iff h) fun _ _ => gives_pure)
/-- `isinstance(v, (str, bytes, os.PathLike))` -/
def lzPath (v : V) : L Bool := do if isObj v = true then askF "isinstance" [v, V.list [cls "str", cls "bytes", cls "PathLike"]] [] >>= fun b => return b else return (isStr v || (bytesIn v).isSome)
def LzPath (v : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj v = true → Behind (AskF "isinstance" [v, V.list [cls "str", cls "bytes", cls "PathLike"]] [] w s) y fun b s => y = (.ok (b), s)) ∧ (¬(isObj v = true) → y = (.ok ((isStr v || (bytesIn v).isSome)), s))
theorem lzPath_iff {v w s y} : LzPath v w s y ↔ Gives (lzPath v) w s y := by
  unfold LzPath lzPath; exact gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) (gives_pure)
/-- `hasattr(v, n)`, for a name that no value but an object has -/
def lzNamed (v : V) (n : String) : L Bool := lift (Wh.hasA v n) >>= fun b => return b
def LzNamed (v : V) (n : String) (w : World) (s : S) (y : R Bool) : Prop := Wh.HasA v n w s y fun b s => y = (.ok (b), s)
theorem lzNamed_iff {v n w s y} : LzNamed v n w s y ↔ Gives (lzNamed v n) w s y := by
  unfold LzNamed lzNamed; exact step_iff (fun _ h => Wh.hasA_iff h) fun _ _ => gives_pure
/-- `hasattr(v, "read") or hasattr(v, "write")` -/
def lzEither (v : V) : L Bool := do let b ← lzNamed v "read"; if b = true then return true else lzNamed v "write" >>= fun b => return b
def LzEither (v : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (LzNamed v "read" w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Behind (LzNamed v "write" w s) y fun b s => y = (.ok (b), s))
theorem lzEither_iff {v w s y} : LzEither v w s y ↔ Gives (lzEither v) w s y := by
  unfold LzEither lzEither; exact behind_iff (fun _ => lzNamed_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => lzNamed_iff) fun _ _ => gives_pure)
/-- `if "b" not in mode: mode += "b"` (lzma.py:118-119) -/
def lzWithB (m : V) : L V := do let i ← lzIn "b" m; if i = true then return m else lift (plusM "+=" m (st "b")) >>= fun m => return m
def LzWithB (m : V) (w : World) (s : S) (y : R V) : Prop := Behind (LzIn "b" m w s) y fun i s => (i = true → y = (.ok (m), s)) ∧ (¬i = true → PlusAt "+=" m (st "b") w s y fun m s => y = (.ok (m), s))
theorem lzWithB_iff {m w s y} : LzWithB m w s y ↔ Gives (lzWithB m) w s y := by
  unfold LzWithB lzWithB; exact behind_iff (fun _ => lzIn_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure)
/-- _fp, _closefp and _mode: lzma.py:117-127, where add is true, bz2.py:80-88; code is mode_code. -/
def lzFileOf (o f m : V) (add : Bool) (code : Int) : L V := do let i ← lzPath f; if i = true then do if add = true then do let m ← lzWithB m; let x ← fn "builtins.open" [f, m] []; let _ ← sets o "_fp" x; let _ ← sets o "_closefp" (.bool true); let _ ← sets o "_mode" (.int code); return V.none else do let x ← fn "builtins.open" [f, m] []; let _ ← sets o "_fp" x; let _ ← sets o "_closefp" (.bool true); let _ ← sets o "_mode" (.int code); return V.none else do let i ← lzEither f; if i = true then do let _ ← sets o "_fp" f; let _ ← sets o "_mode" (.int code); return V.none else fail (typeX (cs "filename must be a str, bytes, file or PathLike object"))
def LzFileOf (o f m : V) (add : Bool) (code : Int) (w : World) (s : S) (y : R V) : Prop := Behind (LzPath f w s) y fun i s => (i = true → (add = true → Behind (LzWithB m w s) y fun m s => On (w.ask "builtins.open" [f, m] s []) y fun x s => Put o "_fp" x w s y fun s => Put o "_closefp" (.bool true) w s y fun s => Put o "_mode" (.int code) w s y fun s => y = (.ok (V.none), s)) ∧ (¬add = true → On (w.ask "builtins.open" [f, m] s []) y fun x s => Put o "_fp" x w s y fun s => Put o "_closefp" (.bool true) w s y fun s => Put o "_mode" (.int code) w s y fun s => y = (.ok (V.none), s))) ∧ (¬i = true → Behind (LzEither f w s) y fun i s => (i = true → Put o "_fp" f w s y fun s => Put o "_mode" (.int code) w s y fun s => y = (.ok (V.none), s)) ∧ (¬i = true → y = (.error (typeX (cs "filename must be a str, bytes, file or PathLike object")), s)))
theorem lzFileOf_iff {o f m add code w s y} : LzFileOf o f m add code w s y ↔ Gives (lzFileOf o f m add code) w s y := by
  unfold LzFileOf lzFileOf; exact behind_iff (fun _ => lzPath_iff) fun _ _ => gives_if (gives_if (behind_iff (fun _ => lzWithB_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)) (behind_iff (fun _ => lzEither_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_raise))
/-- The DecompressReader and its buffer: lzma.py:130-132, bz2.py:91-93, _zstdfile.py:88-94 -/
def lzReader (dec : String) (o : V) (k : Names) : L V := do let f ← rd o "_fp"; let r ← fn "_streams.DecompressReader" [f, cls dec] k; let b ← fn "io.BufferedReader" [r] []; let _ ← sets o "_buffer" b; return V.none
def LzReader (dec : String) (o : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := ReadP o "_fp" w s y fun f s => On (w.ask "_streams.DecompressReader" [f, cls dec] s k) y fun r s => On (w.ask "io.BufferedReader" [r] s []) y fun b s => Put o "_buffer" b w s y fun s => y = (.ok (V.none), s)
theorem lzReader_iff {dec o k w s y} : LzReader dec o k w s y ↔ Gives (lzReader dec o k) w s y := by
  unfold LzReader lzReader; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- LZMAFile(filename=None, mode="r", *, format=None, check=-1, preset=None, filters=None) -/
structure LzmBy where
  self : V
  file : Option V
  mode : Option V
  format : Option V
  check : Option V
  preset : Option V
  filters : Option V
def lzmX : X := builtinX "LZMAError" [] (cs "Compressed data ended before the end-of-stream marker was reached")
/-- `if format is None: format = n` -/
def lzmOr (v : V) (n : Int) : L V := do if v = .none then return .int n else return v
def LzmOr (v : V) (n : Int) (_ : World) (s : S) (y : R V) : Prop := (v = .none → y = (.ok (.int n), s)) ∧ (¬v = .none → y = (.ok (v), s))
theorem lzmOr_iff {v n w s y} : LzmOr v n w s y ↔ Gives (lzmOr v n) w s y := by
  unfold LzmOr lzmOr; exact gives_if (gives_pure) (gives_pure)
/-- (:115-132); t is format and i filters. -/
def lzmRest (o f m t i : V) (code : Int) : L V := do let _ ← lzFileOf o f m true code; let q ← rd o "_mode"; let b ← lzEq q 1; if b = true then lzReader "LZMADecompressor" o [(cs "trailing_error", cls "LZMAError"), (cs "format", t), (cs "filters", i)] else return V.none
def LzmRest (o f m t i : V) (code : Int) (w : World) (s : S) (y : R V) : Prop := Behind (LzFileOf o f m true code w s) y fun _ s => ReadP o "_mode" w s y fun q s => Behind (LzEq q 1 w s) y fun b s => (b = true → LzReader "LZMADecompressor" o [(cs "trailing_error", cls "LZMAError"), (cs "format", t), (cs "filters", i)] w s y) ∧ (¬b = true → y = (.ok (V.none), s))
theorem lzmRest_iff {o f m t i code w s y} : LzmRest o f m t i code w s y ↔ Gives (lzmRest o f m t i code) w s y := by
  unfold LzmRest lzmRest; exact behind_iff (fun _ => lzFileOf_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (lzReader_iff) (gives_pure)
/-- LZMAFile.__init__() (lzma.py:49-132) -/
def lzmMake (a : LzmBy) : L V := do let f := dflt a.file .none; let m := dflt a.mode (st "r"); let t := dflt a.format .none; let c := dflt a.check (.int (-1)); let p := dflt a.preset .none; let i := dflt a.filters .none; let _ ← sets a.self "_fp" .none; let _ ← sets a.self "_closefp" (.bool false); let _ ← sets a.self "_mode" .none; let b ← lzAmong m ["r", "rb"]; if b = true then do let b ← lift (neNum c (-1)); let b ← lift (truthM b); if b = true then fail (valueX (cs "Cannot specify an integrity check when opening a file for reading")) else do if p = .none then do let t ← lzmOr t 0; lzmRest a.self f m t i 1 else fail (valueX (cs "Cannot specify a preset compression level when opening a file for reading")) else do let b ← lzAmong m ["w", "wb", "a", "ab", "x", "xb"]; if b = true then do let t ← lzmOr t 1; let x ← fn "LZMACompressor" [] [(cs "format", t), (cs "check", c), (cs "preset", p), (cs "filters", i)]; let _ ← sets a.self "_compressor" x; let _ ← sets a.self "_pos" (.int 0); lzmRest a.self f m t i 3 else do let r ← lift (repA m); fail (valueX (cs "Invalid mode: " ++ r))
def LzmMake (a : LzmBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.file .none f → ∀ m, Arg a.mode (st "r") m → ∀ t, Arg a.format .none t → ∀ c, Arg a.check (.int (-1)) c → ∀ p, Arg a.preset .none p → ∀ i, Arg a.filters .none i → Put a.self "_fp" .none w s y fun s => Put a.self "_closefp" (.bool false) w s y fun s => Put a.self "_mode" .none w s y fun s => Behind (LzAmong m ["r", "rb"] w s) y fun b s => (b = true → NeNum c (-1) w s y fun b s => Truth b w s y fun b s => (b = true → y = (.error (valueX (cs "Cannot specify an integrity check when opening a file for reading")), s)) ∧ (¬b = true → (p = .none → Behind (LzmOr t 0 w s) y fun t s => LzmRest a.self f m t i 1 w s y) ∧ (¬p = .none → y = (.error (valueX (cs "Cannot specify a preset compression level when opening a file for reading")), s)))) ∧ (¬b = true → Behind (LzAmong m ["w", "wb", "a", "ab", "x", "xb"] w s) y fun b s => (b = true → Behind (LzmOr t 1 w s) y fun t s => On (w.ask "LZMACompressor" [] s [(cs "format", t), (cs "check", c), (cs "preset", p), (cs "filters", i)]) y fun x s => Put a.self "_compressor" x w s y fun s => Put a.self "_pos" (.int 0) w s y fun s => LzmRest a.self f m t i 3 w s y) ∧ (¬b = true → RepW w y .whole m s fun r s => y = (.error (valueX (cs "Invalid mode: " ++ r)), s)))
theorem lzmMake_iff {a w s y} : LzmMake a w s y ↔ Gives (lzmMake a) w s y := by
  unfold LzmMake lzmMake; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => lzAmong_iff) fun _ _ => gives_if (step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (gives_if (behind_iff (fun _ => lzmOr_iff) fun _ _ => lzmRest_iff) (gives_raise))) (behind_iff (fun _ => lzAmong_iff) fun _ _ => gives_if (behind_iff (fun _ => lzmOr_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => lzmRest_iff) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise))))))))
/-- BZ2File(filename, mode="r", *, compresslevel=9) -/
structure LzbBy where
  self : V
  file : V
  mode : Option V
  level : Option V
/-- `1 <= v <= 9` -/
def lzbLevel (v : V) : L Bool := do let b ← lift (rightM "<=" ">=" (fun q => decide ((1 : Rat) ≤ q)) false 1 v); if b = true then do let b ← lift (loM v (.int 9)); lift (truthM b) >>= fun b => return b else return false
def LzbLevel (v : V) (w : World) (s : S) (y : R Bool) : Prop := Right "<=" ">=" (fun q => decide ((1 : Rat) ≤ q)) false 1 v w s y fun b s => (b = true → LoM v (.int 9) w s y fun b s => Truth b w s y fun b s => y = (.ok (b), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem lzbLevel_iff {v w s y} : LzbLevel v w s y ↔ Gives (lzbLevel v) w s y := by
  unfold LzbLevel lzbLevel; exact step_iff (fun _ h => right_iff h) fun _ _ => gives_if (step_iff (fun _ h => loM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- (:90-95) -/
def lzbLast (o : V) : L V := do let q ← rd o "_mode"; let b ← lzEq q 1; if b = true then lzReader "BZ2Decompressor" o [(cs "trailing_error", cls "OSError")] else do let _ ← sets o "_pos" (.int 0); return V.none
def LzbLast (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mode" w s y fun q s => Behind (LzEq q 1 w s) y fun b s => (b = true → LzReader "BZ2Decompressor" o [(cs "trailing_error", cls "OSError")] w s y) ∧ (¬b = true → Put o "_pos" (.int 0) w s y fun s => y = (.ok (V.none), s))
theorem lzbLast_iff {o w s y} : LzbLast o w s y ↔ Gives (lzbLast o) w s y := by
  unfold LzbLast lzbLast; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (lzReader_iff) (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- (:60-61, 78-91) -/
def lzbRead (o f : V) : L V := do let _ ← lzFileOf o f (st "rb") false 1; lzbLast o
def LzbRead (o f : V) (w : World) (s : S) (y : R V) : Prop := Behind (LzFileOf o f (st "rb") false 1 w s) y fun _ s => LzbLast o w s y
theorem lzbRead_iff {o f w s y} : LzbRead o f w s y ↔ Gives (lzbRead o f) w s y := by
  unfold LzbRead lzbRead; exact behind_iff (fun _ => lzFileOf_iff) fun _ _ => lzbLast_iff
/-- (:63-73, 78-93) -/
def lzbWrite (o f v : V) (m : String) : L V := do let c ← fn "BZ2Compressor" [v] []; let _ ← sets o "_compressor" c; let _ ← lzFileOf o f (st m) false 3; lzbLast o
def LzbWrite (o f v : V) (m : String) (w : World) (s : S) (y : R V) : Prop := On (w.ask "BZ2Compressor" [v] s []) y fun c s => Put o "_compressor" c w s y fun s => Behind (LzFileOf o f (st m) false 3 w s) y fun _ s => LzbLast o w s y
theorem lzbWrite_iff {o f v m w s y} : LzbWrite o f v m w s y ↔ Gives (lzbWrite o f v m) w s y := by
  unfold LzbWrite lzbWrite; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => lzFileOf_iff) fun _ _ => lzbLast_iff
/-- BZ2File.__init__() (bz2.py:37-95) -/
def lzbMake (a : LzbBy) : L V := do let m := dflt a.mode (st "r"); let v := dflt a.level (.int 9); let _ ← sets a.self "_fp" .none; let _ ← sets a.self "_closefp" (.bool false); let _ ← sets a.self "_mode" .none; let b ← lzbLevel v; if b = true then do let b ← lzAmong m ["", "r", "rb"]; if b = true then lzbRead a.self a.file else do let b ← lzAmong m ["w", "wb"]; if b = true then lzbWrite a.self a.file v "wb" else do let b ← lzAmong m ["x", "xb"]; if b = true then lzbWrite a.self a.file v "xb" else do let b ← lzAmong m ["a", "ab"]; if b = true then lzbWrite a.self a.file v "ab" else do let r ← lift (repA m); fail (valueX (cs "Invalid mode: " ++ r)) else fail (valueX (cs "compresslevel must be between 1 and 9"))
def LzbMake (a : LzbBy) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.mode (st "r") m → ∀ v, Arg a.level (.int 9) v → Put a.self "_fp" .none w s y fun s => Put a.self "_closefp" (.bool false) w s y fun s => Put a.self "_mode" .none w s y fun s => Behind (LzbLevel v w s) y fun b s => (b = true → Behind (LzAmong m ["", "r", "rb"] w s) y fun b s => (b = true → LzbRead a.self a.file w s y) ∧ (¬b = true → Behind (LzAmong m ["w", "wb"] w s) y fun b s => (b = true → LzbWrite a.self a.file v "wb" w s y) ∧ (¬b = true → Behind (LzAmong m ["x", "xb"] w s) y fun b s => (b = true → LzbWrite a.self a.file v "xb" w s y) ∧ (¬b = true → Behind (LzAmong m ["a", "ab"] w s) y fun b s => (b = true → LzbWrite a.self a.file v "ab" w s y) ∧ (¬b = true → RepW w y .whole m s fun r s => y = (.error (valueX (cs "Invalid mode: " ++ r)), s)))))) ∧ (¬b = true → y = (.error (valueX (cs "compresslevel must be between 1 and 9")), s))
theorem lzbMake_iff {a w s y} : LzbMake a w s y ↔ Gives (lzbMake a) w s y := by
  unfold LzbMake lzbMake; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => lzbLevel_iff) fun _ _ => gives_if (behind_iff (fun _ => lzAmong_iff) fun _ _ => gives_if (lzbRead_iff) (behind_iff (fun _ => lzAmong_iff) fun _ _ => gives_if (lzbWrite_iff) (behind_iff (fun _ => lzAmong_iff) fun _ _ => gives_if (lzbWrite_iff) (behind_iff (fun _ => lzAmong_iff) fun _ _ => gives_if (lzbWrite_iff) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise))))) (gives_raise)))
/-- (bz2.py:202-205, 216-219) -/
def lzbSize (v : V) : L V := do if kindName v = cs "int" ∨ kindName v = cs "bool" then return v else do let b ← lzNamed v "__index__"; if b = true then me v "__index__" [] [] >>= fun r => return r else fail (typeX (cs "Integer argument expected"))
def LzbSize (v : V) (w : World) (s : S) (y : R V) : Prop := (kindName v = cs "int" ∨ kindName v = cs "bool" → y = (.ok (v), s)) ∧ (¬(kindName v = cs "int" ∨ kindName v = cs "bool") → Behind (LzNamed v "__index__" w s) y fun b s => (b = true → MethK v "__index__" [] [] w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.error (typeX (cs "Integer argument expected")), s)))
theorem lzbSize_iff {v w s y} : LzbSize v w s y ↔ Gives (lzbSize v) w s y := by
  unfold LzbSize lzbSize; exact gives_if (gives_pure) (behind_iff (fun _ => lzNamed_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_raise))
/-- readline(size=-1) and readlines(size=-1) of BZ2File (bz2.py:194-220) -/
def lzbLines (f : String) (a : V × Option V) : L V := do let n := dflt a.2 (.int (-1)); let n ← lzbSize n; let _ ← me a.1 "_check_can_read" [] []; let b ← rd a.1 "_buffer"; me b f [n] [] >>= fun r => return r
def LzbLines (f : String) (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2 (.int (-1)) n → Behind (LzbSize n w s) y fun n s => MethK a.1 "_check_can_read" [] [] w s y fun _ s => ReadP a.1 "_buffer" w s y fun b s => MethK b f [n] [] w s y fun r s => y = (.ok (r), s)
theorem lzbLines_iff {f a w s y} : LzbLines f a w s y ↔ Gives (lzbLines f a) w s y := by
  unfold LzbLines lzbLines; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => lzbSize_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- writelines(seq) (bz2.py:243-251) -/
def lzbPutAll (a : V × V) : L V := fn "_streams.BaseStream.writelines" [a.1, a.2] [] >>= fun r => return r
def LzbPutAll (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_streams.BaseStream.writelines" [a.1, a.2] s []) y fun r s => y = (.ok (r), s)
theorem lzbPutAll_iff {a w s y} : LzbPutAll a w s y ↔ Gives (lzbPutAll a) w s y := by
  unfold LzbPutAll lzbPutAll; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure

/-! ### open() of lzma and bz2 -/
/-- `v.replace("t", "")` -/
def lzDrop (v : V) : L V := optL (strOf v) (fun t => (return .str (t.filter (· ≠ 116)))) (do if isObj v = true then me v "replace" [st "t", st ""] [] >>= fun r => return r else fail (builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'replace'"))))
def LzDrop (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (strOf v) = some t → y = (.ok (.str (t.filter (· ≠ 116))), s)) ∧ ((strOf v) = none → (isObj v = true → MethK v "replace" [st "t", st ""] [] w s y fun r s => y = (.ok (r), s)) ∧ (¬(isObj v = true) → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'replace'"))), s)))
theorem lzDrop_iff {v w s y} : LzDrop v w s y ↔ Gives (lzDrop v) w s y := by
  unfold LzDrop lzDrop; exact optL_iff (fun _ => gives_pure) (gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_raise))
/-- The arguments that only the text mode has; p and r stand on both sides of the name in the message. -/
def lzPlain (p r : String) (e x n : V) : L V := do if e = .none then do if x = .none then do if n = .none then return V.none else fail (valueX (cs (p ++ "newline" ++ r))) else fail (valueX (cs (p ++ "errors" ++ r))) else fail (valueX (cs (p ++ "encoding" ++ r)))
def LzPlain (p r : String) (e x n : V) (_ : World) (s : S) (y : R V) : Prop := (e = .none → (x = .none → (n = .none → y = (.ok (V.none), s)) ∧ (¬n = .none → y = (.error (valueX (cs (p ++ "newline" ++ r))), s))) ∧ (¬x = .none → y = (.error (valueX (cs (p ++ "errors" ++ r))), s))) ∧ (¬e = .none → y = (.error (valueX (cs (p ++ "encoding" ++ r))), s))
theorem lzPlain_iff {p r e x n w s y} : LzPlain p r e x n w s y ↔ Gives (lzPlain p r e x n) w s y := by
  unfold LzPlain lzPlain; exact gives_if (gives_if (gives_if (gives_pure) (gives_raise)) (gives_raise)) (gives_raise)
/-- lzma.py:305-314, bz2.py:300-309 -/
def lzCheck (m e x n : V) : L V := do let b ← lzIn "t" m; if b = true then do let b ← lzIn "b" m; if b = true then do let r ← lift (repA m); fail (valueX (cs "Invalid mode: " ++ r)) else return V.none else lzPlain "Argument '" "' not supported in binary mode" e x n
def LzCheck (m e x n : V) (w : World) (s : S) (y : R V) : Prop := Behind (LzIn "t" m w s) y fun b s => (b = true → Behind (LzIn "b" m w s) y fun b s => (b = true → RepW w y .whole m s fun r s => y = (.error (valueX (cs "Invalid mode: " ++ r)), s)) ∧ (¬b = true → y = (.ok (V.none), s))) ∧ (¬b = true → LzPlain "Argument '" "' not supported in binary mode" e x n w s y)
theorem lzCheck_iff {m e x n w s y} : LzCheck m e x n w s y ↔ Gives (lzCheck m e x n) w s y := by
  unfold LzCheck lzCheck; exact behind_iff (fun _ => lzIn_iff) fun _ _ => gives_if (behind_iff (fun _ => lzIn_iff) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (gives_pure)) (lzPlain_iff)
/-- lzma.py:320-324, bz2.py:314-318 -/
def lzWrap (b m e x n : V) : L V := do let t ← lzIn "t" m; if t = true then do let e ← fn "io.text_encoding" [e] []; fn "io.TextIOWrapper" [b, e, x, n] [] >>= fun r => return r else return b
def LzWrap (b m e x n : V) (w : World) (s : S) (y : R V) : Prop := Behind (LzIn "t" m w s) y fun t s => (t = true → On (w.ask "io.text_encoding" [e] s []) y fun e s => On (w.ask "io.TextIOWrapper" [b, e, x, n] s []) y fun r s => y = (.ok (r), s)) ∧ (¬t = true → y = (.ok (b), s))
theorem lzWrap_iff {b m e x n w s y} : LzWrap b m e x n w s y ↔ Gives (lzWrap b m e x n) w s y := by
  unfold LzWrap lzWrap; exact behind_iff (fun _ => lzIn_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- open(filename, mode="rb", *, format=None, check=-1, preset=None, filters=None, encoding=None, errors=None, newline=None) of lzma -/
structure LzmOpenBy where
  file : V
  mode : Option V
  format : Option V
  check : Option V
  preset : Option V
  filters : Option V
  encoding : Option V
  errors : Option V
  newline : Option V
/-- lzma.py:279-324 -/
def lzmOpen (a : LzmOpenBy) : L V := do let m := dflt a.mode (st "rb"); let t := dflt a.format .none; let c := dflt a.check (.int (-1)); let p := dflt a.preset .none; let i := dflt a.filters .none; let e := dflt a.encoding .none; let x := dflt a.errors .none; let n := dflt a.newline .none; let _ ← lzCheck m e x n; let d ← lzDrop m; let b ← fn "LZMAFile" [a.file, d] [(cs "format", t), (cs "check", c), (cs "preset", p), (cs "filters", i)]; lzWrap b m e x n
def LzmOpen (a : LzmOpenBy) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.mode (st "rb") m → ∀ t, Arg a.format .none t → ∀ c, Arg a.check (.int (-1)) c → ∀ p, Arg a.preset .none p → ∀ i, Arg a.filters .none i → ∀ e, Arg a.encoding .none e → ∀ x, Arg a.errors .none x → ∀ n, Arg a.newline .none n → Behind (LzCheck m e x n w s) y fun _ s => Behind (LzDrop m w s) y fun d s => On (w.ask "LZMAFile" [a.file, d] s [(cs "format", t), (cs "check", c), (cs "preset", p), (cs "filters", i)]) y fun b s => LzWrap b m e x n w s y
theorem lzmOpen_iff {a w s y} : LzmOpen a w s y ↔ Gives (lzmOpen a) w s y := by
  unfold LzmOpen lzmOpen; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => lzCheck_iff) fun _ _ => behind_iff (fun _ => lzDrop_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => lzWrap_iff))))))))
/-- open(filename, mode="rb", compresslevel=9, encoding=None, errors=None, newline=None) of bz2 -/
structure LzbOpenBy where
  file : V
  mode : Option V
  level : Option V
  encoding : Option V
  errors : Option V
  newline : Option V
/-- bz2.py:279-319 -/
def lzbOpen (a : LzbOpenBy) : L V := do let m := dflt a.mode (st "rb"); let v := dflt a.level (.int 9); let e := dflt a.encoding .none; let x := dflt a.errors .none; let n := dflt a.newline .none; let _ ← lzCheck m e x n; let d ← lzDrop m; let b ← fn "BZ2File" [a.file, d] [(cs "compresslevel", v)]; lzWrap b m e x n
def LzbOpen (a : LzbOpenBy) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.mode (st "rb") m → ∀ v, Arg a.level (.int 9) v → ∀ e, Arg a.encoding .none e → ∀ x, Arg a.errors .none x → ∀ n, Arg a.newline .none n → Behind (LzCheck m e x n w s) y fun _ s => Behind (LzDrop m w s) y fun d s => On (w.ask "BZ2File" [a.file, d] s [(cs "compresslevel", v)]) y fun b s => LzWrap b m e x n w s y
theorem lzbOpen_iff {a w s y} : LzbOpen a w s y ↔ Gives (lzbOpen a) w s y := by
  unfold LzbOpen lzbOpen; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => lzCheck_iff) fun _ _ => behind_iff (fun _ => lzDrop_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => lzWrap_iff)))))

/-! ### compress() and decompress() of lzma and bz2 -/
/-- `comp.compress(data) + comp.flush()` -/
def lzSum (c d : V) : L V := do let r ← me c "compress" [d] []; let q ← me c "flush" [] []; lift (plusM "+" r q) >>= fun v => return v
def LzSum (c d : V) (w : World) (s : S) (y : R V) : Prop := MethK c "compress" [d] [] w s y fun r s => MethK c "flush" [] [] w s y fun q s => PlusAt "+" r q w s y fun v s => y = (.ok (v), s)
theorem lzSum_iff {c d w s y} : LzSum c d w s y ↔ Gives (lzSum c d) w s y := by
  unfold LzSum lzSum; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure
/-- compress(data, format=FORMAT_XZ, check=-1, preset=None, filters=None) -/
structure LzmPackBy where
  data : V
  format : Option V
  check : Option V
  preset : Option V
  filters : Option V
/-- lzma.py:327-336 -/
def lzmPack (a : LzmPackBy) : L V := do let t := dflt a.format (.int 1); let c := dflt a.check (.int (-1)); let p := dflt a.preset .none; let i := dflt a.filters .none; let x ← fn "LZMACompressor" [t, c, p, i] []; lzSum x a.data
def LzmPack (a : LzmPackBy) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.format (.int 1) t → ∀ c, Arg a.check (.int (-1)) c → ∀ p, Arg a.preset .none p → ∀ i, Arg a.filters .none i → On (w.ask "LZMACompressor" [t, c, p, i] s []) y fun x s => LzSum x a.data w s y
theorem lzmPack_iff {a w s y} : LzmPack a w s y ↔ Gives (lzmPack a) w s y := by
  unfold LzmPack lzmPack; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => lzSum_iff))))
/-- bz2.py:321-329 -/
def lzbPack (a : V × Option V) : L V := do let v := dflt a.2 (.int 9); let x ← fn "BZ2Compressor" [v] []; lzSum x a.1
def LzbPack (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg a.2 (.int 9) v → On (w.ask "BZ2Compressor" [v] s []) y fun x s => LzSum x a.1 w s y
theorem lzbPack_iff {a w s y} : LzbPack a w s y ↔ Gives (lzbPack a) w s y := by
  unfold LzbPack lzbPack; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => lzSum_iff)
abbrev LzAt := V × List V
/-- One turn of `while True` (lzma.py:347-363); q is data and results. -/
def lzmTurn (t m i : V) (q : LzAt) : L (LzAt ⊕ List V) := do let d ← fn "LZMADecompressor" [t, m, i] []; match ← tryL (α := V) (me d "decompress" [q.1] [] >>= fun r => return r) ["LZMAError"] with | .inl e => (do if q.2 = [] then fail e else return .inr q.2) | .inr r => (do let e ← flagL d "eof"; if e = true then do let u ← rd d "unused_data"; let b ← lift (truthM u); if b = true then return .inl (u, q.2 ++ [r]) else return .inr (q.2 ++ [r]) else fail lzmX)
def LzmTurn (t m i : V) (w : World) (q : LzAt) (s : S) (y : R (LzAt ⊕ List V)) : Prop := On (w.ask "LZMADecompressor" [t, m, i] s []) y fun d s => Caught (fun z' : R V => MethK d "decompress" [q.1] [] w s z' fun r s => z' = (.ok (r), s)) ["LZMAError"] y (fun e s => (q.2 = [] → y = (.error e, s)) ∧ (¬(q.2 = []) → y = (.ok (.inr q.2), s))) (fun r s => Behind (FlagL d "eof" w s) y fun e s => (e = true → ReadP d "unused_data" w s y fun u s => Truth u w s y fun b s => (b = true → y = (.ok (.inl (u, q.2 ++ [r])), s)) ∧ (¬b = true → y = (.ok (.inr (q.2 ++ [r])), s))) ∧ (¬e = true → y = (.error lzmX, s)))
theorem lzmTurn_iff {t m i w q s y} : LzmTurn t m i w q s y ↔ Gives (lzmTurn t m i q) w s y := by
  unfold LzmTurn lzmTurn; exact step_iff (fun _ h => on_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_if (gives_raise) (gives_pure)) (fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)) (gives_raise))
/-- decompress(data, format=FORMAT_AUTO, memlimit=None, filters=None), and for the text of join() the names of the types of the objects -/
structure LzmUnpackBy where
  data : V
  format : Option V
  memlimit : Option V
  filters : Option V
  kind : V → T
/-- lzma.py:339-364 -/
def lzmUnpack (a : LzmUnpackBy) : L V := do let t := dflt a.format (.int 0); let m := dflt a.memlimit .none; let i := dflt a.filters .none; let l ← loop (lzmTurn t m i) (a.data, ([] : List V)); let b ← lift (bufsM a.kind 0 l); return bytesV b.flatten
def LzmUnpack (a : LzmUnpackBy) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.format (.int 0) t → ∀ m, Arg a.memlimit .none m → ∀ i, Arg a.filters .none i → Behind (Runs (LzmTurn t m i w) (a.data, ([] : List V)) s) y fun l s => Bufs a.kind w y 0 l s fun b s => y = (.ok (bytesV b.flatten), s)
theorem lzmUnpack_iff {a w s y} : LzmUnpack a w s y ↔ Gives (lzmUnpack a) w s y := by
  unfold LzmUnpack lzmUnpack; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => gives_loop (At := LzmTurn _ _ _ w) (step := lzmTurn _ _ _) fun _ _ _ => lzmTurn_iff) fun _ _ => step_iff (fun _ h => bufs_iff h) fun _ _ => gives_pure)))
/-- One turn of `while data` (bz2.py:338-351) -/
def lzbTurn (_u : Unit) (q : LzAt) : L (LzAt ⊕ List V) := do let b ← lift (truthM q.1); if b = true then do let d ← fn "BZ2Decompressor" [] []; match ← tryL (α := V) (me d "decompress" [q.1] [] >>= fun r => return r) ["OSError"] with | .inl e => (do if q.2 = [] then fail e else return .inr q.2) | .inr r => (do let e ← flagL d "eof"; if e = true then do let u ← rd d "unused_data"; return .inl (u, q.2 ++ [r]) else fail (valueX (cs "Compressed data ended before the end-of-stream marker was reached"))) else return .inr q.2
def LzbTurn (_u : Unit) (w : World) (q : LzAt) (s : S) (y : R (LzAt ⊕ List V)) : Prop := Truth q.1 w s y fun b s => (b = true → On (w.ask "BZ2Decompressor" [] s []) y fun d s => Caught (fun z' : R V => MethK d "decompress" [q.1] [] w s z' fun r s => z' = (.ok (r), s)) ["OSError"] y (fun e s => (q.2 = [] → y = (.error e, s)) ∧ (¬(q.2 = []) → y = (.ok (.inr q.2), s))) (fun r s => Behind (FlagL d "eof" w s) y fun e s => (e = true → ReadP d "unused_data" w s y fun u s => y = (.ok (.inl (u, q.2 ++ [r])), s)) ∧ (¬e = true → y = (.error (valueX (cs "Compressed data ended before the end-of-stream marker was reached")), s)))) ∧ (¬b = true → y = (.ok (.inr q.2), s))
theorem lzbTurn_iff {_u w q s y} : LzbTurn _u w q s y ↔ Gives (lzbTurn _u q) w s y := by
  unfold LzbTurn lzbTurn; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_if (gives_raise) (gives_pure)) (fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_raise))) (gives_pure)
/-- bz2.py:332-352 -/
def lzbUnpack (a : V × (V → T)) : L V := do let l ← loop (lzbTurn ()) (a.1, ([] : List V)); let b ← lift (bufsM a.2 0 l); return bytesV b.flatten
def LzbUnpack (a : V × (V → T)) (w : World) (s : S) (y : R V) : Prop := Behind (Runs (LzbTurn () w) (a.1, ([] : List V)) s) y fun l s => Bufs a.2 w y 0 l s fun b s => y = (.ok (bytesV b.flatten), s)
theorem lzbUnpack_iff {a w s y} : LzbUnpack a w s y ↔ Gives (lzbUnpack a) w s y := by
  unfold LzbUnpack lzbUnpack; exact behind_iff (fun _ => gives_loop (At := LzbTurn _ w) (step := lzbTurn _) fun _ _ _ => lzbTurn_iff) fun _ _ => step_iff (fun _ h => bufs_iff h) fun _ _ => gives_pure
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

