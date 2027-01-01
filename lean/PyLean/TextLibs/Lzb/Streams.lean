import PyLean.TextLibs.Dbm.Dumb
import PyLean.TextLibs.Aio.BeServe
import PyLean.TextLibs.Aio.SelWire

/-! Lib/compression/_common/_streams.py, CPython 3.15.2: the mirrors with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- `io.UnsupportedOperation` -/
def lzNotX (t : String) : X := builtinX "UnsupportedOperation" ["OSError", "ValueError"] (cs t)
/-- _check_not_closed() (:12-14) -/
def lzOpen (o : V) : L V := do let b ← flagL o "closed"; if b = true then fail (valueX (cs "I/O operation on closed file")) else return V.none
def LzOpen (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "closed" w s) y fun b s => (b = true → y = (.error (valueX (cs "I/O operation on closed file")), s)) ∧ (¬b = true → y = (.ok (V.none), s))
theorem lzOpen_iff {o w s y} : LzOpen o w s y ↔ Gives (lzOpen o) w s y := by
  unfold LzOpen lzOpen; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_raise) (gives_pure)
/-- _check_can_read() and _check_can_write() (:16-22): n is the method of self that is asked, and t the text. -/
def lzMay (n t : String) (o : V) : L V := do let r ← me o n [] []; let b ← lift (truthM r); if b = true then return V.none else fail (lzNotX t)
def LzMay (n t : String) (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o n [] [] w s y fun r s => Truth r w s y fun b s => (b = true → y = (.ok (V.none), s)) ∧ (¬b = true → y = (.error (lzNotX t), s))
theorem lzMay_iff {n t o w s y} : LzMay n t o w s y ↔ Gives (lzMay n t o) w s y := by
  unfold LzMay lzMay; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_raise)
/-- _check_can_seek() (:24-30) -/
def lzMaySeek (o : V) : L V := do let _ ← lzMay "readable" "Seeking is only supported on files open for reading" o; lzMay "seekable" "The underlying file object does not support seeking" o
def LzMaySeek (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (LzMay "readable" "Seeking is only supported on files open for reading" o w s) y fun _ s => LzMay "seekable" "The underlying file object does not support seeking" o w s y
theorem lzMaySeek_iff {o w s y} : LzMaySeek o w s y ↔ Gives (lzMaySeek o) w s y := by
  unfold LzMaySeek lzMaySeek; exact behind_iff (fun _ => lzMay_iff) fun _ _ => lzMay_iff

/-- readable() of DecompressReader (:36-37): the body is constant. -/
def lzYes (_ : V) : L V := return .bool true
def LzYes (_ : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool true), s)
theorem lzYes_iff {o w s y} : LzYes o w s y ↔ Gives (lzYes o) w s y := gives_pure
/-- The arguments of DecompressReader(fp, decomp_factory, trailing_error=(), **decomp_args) -/
structure LzBy where
  self : V
  fp : V
  factory : V
  trailing : Option V
  args : Names
/-- `self._decompressor = self._decomp_factory(**self._decomp_args)` (:53, :90-91, :128) -/
def lzRenew (o : V) : L V := do let f ← rd o "_decomp_factory"; let k ← rd o "_decomp_args"; let r ← lift (starCall f V.nil k); let _ ← sets o "_decompressor" r; return V.none
def LzRenew (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_decomp_factory" w s y fun f s => ReadP o "_decomp_args" w s y fun k s => StarCall f V.nil k w s y fun r s => Put o "_decompressor" r w s y fun s => y = (.ok (V.none), s)
theorem lzRenew_iff {o w s y} : LzRenew o w s y ↔ Gives (lzRenew o) w s y := by
  unfold LzRenew lzRenew; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => starCall_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- __init__() (:39-57) -/
def lzMake (a : LzBy) : L V := do let t := dflt a.trailing V.nil; let _ ← sets a.self "_fp" a.fp; let _ ← sets a.self "_eof" (.bool false); let _ ← sets a.self "_pos" (.int 0); let _ ← sets a.self "_size" (.int (-1)); let _ ← sets a.self "_decomp_factory" a.factory; let _ ← sets a.self "_decomp_args" (dictV a.args); let _ ← lzRenew a.self; let _ ← sets a.self "_trailing_error" t; return V.none
def LzMake (a : LzBy) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.trailing V.nil t → Put a.self "_fp" a.fp w s y fun s => Put a.self "_eof" (.bool false) w s y fun s => Put a.self "_pos" (.int 0) w s y fun s => Put a.self "_size" (.int (-1)) w s y fun s => Put a.self "_decomp_factory" a.factory w s y fun s => Put a.self "_decomp_args" (dictV a.args) w s y fun s => Behind (LzRenew a.self w s) y fun _ s => Put a.self "_trailing_error" t w s y fun s => y = (.ok (V.none), s)
theorem lzMake_iff {a w s y} : LzMake a w s y ↔ Gives (lzMake a) w s y := by
  unfold LzMake lzMake; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => lzRenew_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- close() (:59-61) -/
def lzEnd (o : V) : L V := do let _ ← sets o "_decompressor" .none; fn "RawIOBase.close" [o] [] >>= fun r => return r
def LzEnd (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_decompressor" .none w s y fun s => On (w.ask "RawIOBase.close" [o] s []) y fun r s => y = (.ok (r), s)
theorem lzEnd_iff {o w s y} : LzEnd o w s y ↔ Gives (lzEnd o) w s y := by
  unfold LzEnd lzEnd; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- seekable() (:63-64) -/
def lzCan (o : V) : L V := do let f ← rd o "_fp"; me f "seekable" [] [] >>= fun r => return r
def LzCan (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_fp" w s y fun f s => MethK f "seekable" [] [] w s y fun r s => y = (.ok (r), s)
theorem lzCan_iff {o w s y} : LzCan o w s y ↔ Gives (lzCan o) w s y := by
  unfold LzCan lzCan; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- readinto(b) (:66-70) -/
def lzInto (a : V × V) : L V := do let m ← fn "memoryview" [a.2] []; let d ← Cs.withV m (fun view => (do let c ← me view "cast" [st "B"] []; Cs.withV c (fun part => (do let f ← rd a.1 "read"; let n ← lift (lenZ part); let d ← app f [.int n] []; let k ← lift (lenZ d); let _ ← lift (itemSet part (V.list [cls "slice", .none, .int k, .none]) d); return d : L V)) >>= fun d => return d : L V)); let k ← lift (lenZ d); return .int k
def LzInto (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "memoryview" [a.2] s []) y fun m s => Behind (fun z => Cs.WithV m (fun view s z' => MethK view "cast" [st "B"] [] w s z' fun c s => Behind (fun z => Cs.WithV c (fun part s z' => ReadP a.1 "read" w s z' fun f s => LenZ part w s z' fun n s => Called f [.int n] [] w s z' fun d s => LenZ d w s z' fun k s => ItemSet part (V.list [cls "slice", .none, .int k, .none]) d w s z' fun s => z' = (.ok (d), s)) w s z) z' fun d s => z' = (.ok (d), s)) w s z) y fun d s => LenZ d w s y fun k s => y = (.ok (.int k), s)
theorem lzInto_iff {a w s y} : LzInto a w s y ↔ Gives (lzInto a) w s y := by
  unfold LzInto lzInto; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure

/-! ### read() -/
/-- `except t:` for the exception e: a class, or a tuple of classes; what is none of these is a TypeError. -/
def catchM (t : V) (e : X) : M Bool :=
  let l := if isTuple t = true then (itemsU t).getD [] else [t]
  if l.all (fun c => match c with | .meth _ => true | _ => false) = true then return l.any fun c => e.mro.any fun n => decide (c = .meth n)
  else raise (typeX (cs "catching classes that do not inherit from BaseException is not allowed"))
def CatchM {β : Type} (t : V) (e : X) (_ : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ∀ l, l = (if isTuple t = true then (itemsU t).getD [] else [t]) →
  ((∀ c ∈ l, ∃ n, c = .meth n) → ((∃ n ∈ e.mro, V.meth n ∈ l) → K true s) ∧ ((¬∃ n ∈ e.mro, V.meth n ∈ l) → K false s)) ∧
  ((¬∀ c ∈ l, ∃ n, c = .meth n) → y = (.error (typeX (cs "catching classes that do not inherit from BaseException is not allowed")), s))
theorem catchM_iff {β : Type} {t e w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : CatchM t e w s y K ↔ y = Then (catchM t e w s) k := by
  unfold CatchM catchM; rw [forall_eq]
  generalize (if isTuple t = true then (itemsU t).getD [] else [t]) = l
  have c : l.all (fun c => match c with | .meth _ => true | _ => false) = true ↔ ∀ c ∈ l, ∃ n, c = .meth n := by
    rw [List.all_eq_true]; refine forall_congr' fun c => forall_congr' fun _ => ?_
    cases c <;> simp
  rw [ite_run, then_ite, ← c]; refine if_iff ?_ Iff.rfl
  have d : (l.any fun c => e.mro.any fun n => decide (c = .meth n)) = true ↔ ∃ n ∈ e.mro, V.meth n ∈ l := by
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨c, m, n, q, r⟩ => ⟨n, q, r ▸ m⟩, fun ⟨n, q, m⟩ => ⟨_, m, n, q, rfl⟩⟩
  rw [pure_run, then_ok, ← h, ← d]
  cases (l.any fun c => e.mro.any fun n => decide (c = .meth n)) <;> simp
/-- `if data: break` (:103-104) -/
def lzGo (r : V) : L (V ⊕ V) := do let b ← lift (truthM r); if b = true then return .inr r else return .inl r
def LzGo (r : V) (w : World) (s : S) (y : R (V ⊕ V)) : Prop := Truth r w s y fun b s => (b = true → y = (.ok (.inr r), s)) ∧ (¬b = true → y = (.ok (.inl r), s))
theorem lzGo_iff {r w s y} : LzGo r w s y ↔ Gives (lzGo r) w s y := by
  unfold LzGo lzGo; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)
/-- The rest behind a stream, or a new block (:85-86) -/
def lzBlock (o : V) : L V := do let p ← rd o "_decompressor"; let u ← rd p "unused_data"; let b ← lift (truthM u); if b = true then return u else do let f ← rd o "_fp"; me f "read" [.int 131072] [] >>= fun r => return r
def LzBlock (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_decompressor" w s y fun p s => ReadP p "unused_data" w s y fun u s => Truth u w s y fun b s => (b = true → y = (.ok (u), s)) ∧ (¬b = true → ReadP o "_fp" w s y fun f s => MethK f "read" [.int 131072] [] w s y fun r s => y = (.ok (r), s))
theorem lzBlock_iff {o w s y} : LzBlock o w s y ↔ Gives (lzBlock o) w s y := by
  unfold LzBlock lzBlock; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- The block for a stream that is not at its end (:95-101) -/
def lzFeed (o : V) : L V := do let p ← rd o "_decompressor"; let n ← flagL p "needs_input"; if n = true then do let f ← rd o "_fp"; let r ← me f "read" [.int 131072] []; let b ← lift (truthM r); if b = true then return r else fail (builtinX "EOFError" [] (cs "Compressed file ended before the end-of-stream marker was reached")) else return bytesV []
def LzFeed (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_decompressor" w s y fun p s => Behind (FlagL p "needs_input" w s) y fun n s => (n = true → ReadP o "_fp" w s y fun f s => MethK f "read" [.int 131072] [] w s y fun r s => Truth r w s y fun b s => (b = true → y = (.ok (r), s)) ∧ (¬b = true → y = (.error (builtinX "EOFError" [] (cs "Compressed file ended before the end-of-stream marker was reached")), s))) ∧ (¬n = true → y = (.ok (bytesV []), s))
theorem lzFeed_iff {o w s y} : LzFeed o w s y ↔ Gives (lzFeed o) w s y := by
  unfold LzFeed lzFeed; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_raise)) (gives_pure)
/-- One turn of `while True` (:83-104); d is data, and the right side ends the loop. -/
def lzTurn (o size : V) (d : V) : L (V ⊕ V) := do let p ← rd o "_decompressor"; let e ← flagL p "eof"; if e = true then do let r ← lzBlock o; let b ← lift (truthM r); if b = true then do let _ ← lzRenew o; match ← tryL (α := V) (do let p ← rd o "_decompressor"; me p "decompress" [r, size] [] >>= fun x => return x) ["BaseException"] with | .inl e => (do let t ← rd o "_trailing_error"; let c ← lift (catchM t e); if c = true then return .inr d else fail e) | .inr x => (lzGo x) else return .inr d else do let r ← lzFeed o; let p ← rd o "_decompressor"; let x ← me p "decompress" [r, size] []; lzGo x
def LzTurn (o size : V) (w : World) (d : V) (s : S) (y : R (V ⊕ V)) : Prop := ReadP o "_decompressor" w s y fun p s => Behind (FlagL p "eof" w s) y fun e s => (e = true → Behind (LzBlock o w s) y fun r s => Truth r w s y fun b s => (b = true → Behind (LzRenew o w s) y fun _ s => Caught (fun z' : R V => ReadP o "_decompressor" w s z' fun p s => MethK p "decompress" [r, size] [] w s z' fun x s => z' = (.ok (x), s)) ["BaseException"] y (fun e s => ReadP o "_trailing_error" w s y fun t s => CatchM t e w s y fun c s => (c = true → y = (.ok (.inr d), s)) ∧ (¬c = true → y = (.error e, s))) (fun x s => LzGo x w s y)) ∧ (¬b = true → y = (.ok (.inr d), s))) ∧ (¬e = true → Behind (LzFeed o w s) y fun r s => ReadP o "_decompressor" w s y fun p s => MethK p "decompress" [r, size] [] w s y fun x s => LzGo x w s y)
theorem lzTurn_iff {o size w d s y} : LzTurn o size w d s y ↔ Gives (lzTurn o size d) w s y := by
  unfold LzTurn lzTurn; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (behind_iff (fun _ => lzBlock_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => lzRenew_iff) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => catchM_iff h) fun _ _ => gives_if (gives_pure) (gives_raise)) (fun _ _ => lzGo_iff)) (gives_pure)) (behind_iff (fun _ => lzFeed_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => lzGo_iff)
/-- (:79-111) -/
def lzFill (o size : V) : L V := do let d ← loop (lzTurn o size) V.none; let b ← lift (truthM d); if b = true then do let p ← rd o "_pos"; let k ← lift (lenZ d); let p ← lift (plusM "+=" p (.int k)); let _ ← sets o "_pos" p; return d else do let _ ← sets o "_eof" (.bool true); let p ← rd o "_pos"; let _ ← sets o "_size" p; return bytesV []
def LzFill (o size : V) (w : World) (s : S) (y : R V) : Prop := Behind (Runs (LzTurn o size w) V.none s) y fun d s => Truth d w s y fun b s => (b = true → ReadP o "_pos" w s y fun p s => LenZ d w s y fun k s => PlusAt "+=" p (.int k) w s y fun p s => Put o "_pos" p w s y fun s => y = (.ok (d), s)) ∧ (¬b = true → Put o "_eof" (.bool true) w s y fun s => ReadP o "_pos" w s y fun p s => Put o "_size" p w s y fun s => y = (.ok (bytesV []), s))
theorem lzFill_iff {o size w s y} : LzFill o size w s y ↔ Gives (lzFill o size) w s y := by
  unfold LzFill lzFill; exact behind_iff (fun _ => gives_loop (At := LzTurn _ _ w) (step := lzTurn _ _) fun _ _ _ => lzTurn_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- read(size=-1) (:72-111) -/
def lzRead (a : V × Option V) : L V := do let n := dflt a.2 (.int (-1)); let b ← lift (ltZ n (.int 0)); let b ← lift (truthM b); if b = true then me a.1 "readall" [] [] >>= fun r => return r else do let b ← lift (truthM n); if b = true then do let e ← flagL a.1 "_eof"; if e = true then return bytesV [] else lzFill a.1 n else return bytesV []
def LzRead (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2 (.int (-1)) n → LtZ n (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → MethK a.1 "readall" [] [] w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → Truth n w s y fun b s => (b = true → Behind (FlagL a.1 "_eof" w s) y fun e s => (e = true → y = (.ok (bytesV []), s)) ∧ (¬e = true → LzFill a.1 n w s y)) ∧ (¬b = true → y = (.ok (bytesV []), s)))
theorem lzRead_iff {a w s y} : LzRead a w s y ↔ Gives (lzRead a) w s y := by
  unfold LzRead lzRead; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (lzFill_iff)) (gives_pure)))
/-- One turn of `while data := self.read(sys.maxsize)` (:118-119) -/
def lzChunk (o : V) (l : List V) : L (List V ⊕ List V) := do let d ← me o "read" [.int 9223372036854775807] []; let b ← lift (truthM d); if b = true then return .inl (l ++ [d]) else return .inr l
def LzChunk (o : V) (w : World) (l : List V) (s : S) (y : R (List V ⊕ List V)) : Prop := MethK o "read" [.int 9223372036854775807] [] w s y fun d s => Truth d w s y fun b s => (b = true → y = (.ok (.inl (l ++ [d])), s)) ∧ (¬b = true → y = (.ok (.inr l), s))
theorem lzChunk_iff {o w l s y} : LzChunk o w l s y ↔ Gives (lzChunk o l) w s y := by
  unfold LzChunk lzChunk; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)
/-- readall() (:113-121); a.2 says the name of the type of an object, for the text of join(). -/
def lzAll (a : V × (V → T)) : L V := do let l ← loop (lzChunk a.1) ([] : List V); let t ← lift (bufsM a.2 0 l); return bytesV t.flatten
def LzAll (a : V × (V → T)) (w : World) (s : S) (y : R V) : Prop := Behind (Runs (LzChunk a.1 w) ([] : List V) s) y fun l s => Bufs a.2 w y 0 l s fun t s => y = (.ok (bytesV t.flatten), s)
theorem lzAll_iff {a w s y} : LzAll a w s y ↔ Gives (lzAll a) w s y := by
  unfold LzAll lzAll; exact behind_iff (fun _ => gives_loop (At := LzChunk _ w) (step := lzChunk _) fun _ _ _ => lzChunk_iff) fun _ _ => step_iff (fun _ h => bufs_iff h) fun _ _ => gives_pure

/-! ### _rewind(), seek() and tell() -/
/-- _rewind() (:124-128) -/
def lzBack (o : V) : L V := do let f ← rd o "_fp"; let _ ← me f "seek" [.int 0] []; let _ ← sets o "_eof" (.bool false); let _ ← sets o "_pos" (.int 0); lzRenew o
def LzBack (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_fp" w s y fun f s => MethK f "seek" [.int 0] [] w s y fun _ s => Put o "_eof" (.bool false) w s y fun s => Put o "_pos" (.int 0) w s y fun s => LzRenew o w s y
theorem lzBack_iff {o w s y} : LzBack o w s y ↔ Gives (lzBack o) w s y := by
  unfold LzBack lzBack; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => lzRenew_iff
/-- `v == n`, and its truth -/
def lzEq (v : V) (n : Int) : L Bool := do let b ← lift (eqZ v (.int n)); lift (truthM b) >>= fun b => return b
def LzEq (v : V) (n : Int) (w : World) (s : S) (y : R Bool) : Prop := EqZ w y v (.int n) s fun b s => Truth b w s y fun b s => y = (.ok (b), s)
theorem lzEq_iff {v n w s y} : LzEq v n w s y ↔ Gives (lzEq v n) w s y := by
  unfold LzEq lzEq; exact step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- One turn of `while self.read(io.DEFAULT_BUFFER_SIZE): pass` (:139-140) -/
def lzSkim (o : V) (_ : Unit) : L (Unit ⊕ Unit) := do let r ← me o "read" [.int 131072] []; let b ← lift (truthM r); if b = true then return .inl () else return .inr ()
def LzSkim (o : V) (w : World) (_ : Unit) (s : S) (y : R (Unit ⊕ Unit)) : Prop := MethK o "read" [.int 131072] [] w s y fun r s => Truth r w s y fun b s => (b = true → y = (.ok (.inl ()), s)) ∧ (¬b = true → y = (.ok (.inr ()), s))
theorem lzSkim_iff {o w u s y} : LzSkim o w u s y ↔ Gives (lzSkim o u) w s y := by
  unfold LzSkim lzSkim; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)
/-- (:138-140) -/
def lzToEnd (o : V) : L V := do let z ← rd o "_size"; let b ← lift (ltZ z (.int 0)); let b ← lift (truthM b); if b = true then do let _v ← loop (lzSkim o) (); return V.none else return V.none
def LzToEnd (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_size" w s y fun z s => LtZ z (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → Behind (Runs (LzSkim o w) () s) y fun _v s => y = (.ok (V.none), s)) ∧ (¬b = true → y = (.ok (V.none), s))
theorem lzToEnd_iff {o w s y} : LzToEnd o w s y ↔ Gives (lzToEnd o) w s y := by
  unfold LzToEnd lzToEnd; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => gives_loop (At := LzSkim _ w) (step := lzSkim _) fun _ _ _ => lzSkim_iff) fun _ _ => gives_pure) (gives_pure)
/-- offset as an absolute position (:132-143) -/
def lzAim (o n h : V) : L V := do let b ← lzEq h 0; if b = true then return n else do let b ← lzEq h 1; if b = true then do let p ← rd o "_pos"; lift (plusM "+" p n) >>= fun r => return r else do let b ← lzEq h 2; if b = true then do let _ ← lzToEnd o; let z ← rd o "_size"; lift (plusM "+" z n) >>= fun r => return r else do let t ← lift (fmtA h); fail (valueX (cs "Invalid value for whence: " ++ t))
def LzAim (o n h : V) (w : World) (s : S) (y : R V) : Prop := Behind (LzEq h 0 w s) y fun b s => (b = true → y = (.ok (n), s)) ∧ (¬b = true → Behind (LzEq h 1 w s) y fun b s => (b = true → ReadP o "_pos" w s y fun p s => PlusAt "+" p n w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → Behind (LzEq h 2 w s) y fun b s => (b = true → Behind (LzToEnd o w s) y fun _ s => ReadP o "_size" w s y fun z s => PlusAt "+" z n w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → FmtA h w s y fun t s => y = (.error (valueX (cs "Invalid value for whence: " ++ t)), s))))
theorem lzAim_iff {o n h w s y} : LzAim o n h w s y ↔ Gives (lzAim o n h) w s y := by
  unfold LzAim lzAim; exact behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (behind_iff (fun _ => lzToEnd_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise)))
/-- Is v an int, a bool or a float? -/
def lzNum (v : V) : Bool := (numOf v).isSome || (fltOf v).isSome
/-- `a -= b` -/
def lzMinus (a b : V) : L V := do if isObj a = true then fn "-=" [a, b] [] >>= fun r => return r else do if isObj b = true ∨ (lzNum a = true ∧ lzNum b = true) then lift (subM a b) >>= fun r => return r else fail (typeX (cs "unsupported operand type(s) for -=: '" ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'")))))
def LzMinus (a b : V) (w : World) (s : S) (y : R V) : Prop := (isObj a = true → On (w.ask "-=" [a, b] s []) y fun r s => y = (.ok (r), s)) ∧ (¬(isObj a = true) → (isObj b = true ∨ (lzNum a = true ∧ lzNum b = true) → SubAt a b w s y fun r s => y = (.ok (r), s)) ∧ (¬(isObj b = true ∨ (lzNum a = true ∧ lzNum b = true)) → y = (.error (typeX (cs "unsupported operand type(s) for -=: '" ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'"))))), s)))
theorem lzMinus_iff {a b w s y} : LzMinus a b w s y ↔ Gives (lzMinus a b) w s y := by
  unfold LzMinus lzMinus; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_if (step_iff (fun _ h => subAt_iff h) fun _ _ => gives_pure) (gives_raise))
/-- How many bytes are to be passed (:146-149) -/
def lzAhead (o n : V) : L V := do let p ← rd o "_pos"; let b ← lift (ltZ n p); let b ← lift (truthM b); if b = true then do let _ ← me o "_rewind" [] []; return n else do let p ← rd o "_pos"; lzMinus n p
def LzAhead (o n : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_pos" w s y fun p s => LtZ n p w s y fun b s => Truth b w s y fun b s => (b = true → MethK o "_rewind" [] [] w s y fun _ s => y = (.ok (n), s)) ∧ (¬b = true → ReadP o "_pos" w s y fun p s => LzMinus n p w s y)
theorem lzAhead_iff {o n w s y} : LzAhead o n w s y ↔ Gives (lzAhead o n) w s y := by
  unfold LzAhead lzAhead; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => lzMinus_iff)
/-- One turn of `while offset > 0` (:152-156) -/
def lzPass (o : V) (n : V) : L (V ⊕ Unit) := do let b ← lift (gtZ n (.int 0)); let b ← lift (truthM b); if b = true then do let f ← rd o "read"; let b ← lift (ltZ n (.int 131072)); let b ← lift (truthM b); let r ← app f [if b = true then n else .int 131072] []; let b ← lift (truthM r); if b = true then do let k ← lift (lenZ r); let n ← lzMinus n (.int k); return .inl n else return .inr () else return .inr ()
def LzPass (o : V) (w : World) (n : V) (s : S) (y : R (V ⊕ Unit)) : Prop := GtZ n (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → ReadP o "read" w s y fun f s => LtZ n (.int 131072) w s y fun b s => Truth b w s y fun b s => Called f [if b = true then n else .int 131072] [] w s y fun r s => Truth r w s y fun b s => (b = true → LenZ r w s y fun k s => Behind (LzMinus n (.int k) w s) y fun n s => y = (.ok (.inl n), s)) ∧ (¬b = true → y = (.ok (.inr ()), s))) ∧ (¬b = true → y = (.ok (.inr ()), s))
theorem lzPass_iff {o w n s y} : LzPass o w n s y ↔ Gives (lzPass o n) w s y := by
  unfold LzPass lzPass; exact step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => lenZ_iff h) fun _ _ => behind_iff (fun _ => lzMinus_iff) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
/-- seek(offset, whence=0) (:130-158) -/
def lzSeek (a : V × V × Option V) : L V := do let h := dflt a.2.2 (.int 0); let n ← lzAim a.1 a.2.1 h; let n ← lzAhead a.1 n; let _v ← loop (lzPass a.1) n; rd a.1 "_pos" >>= fun p => return p
def LzSeek (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ h, Arg a.2.2 (.int 0) h → Behind (LzAim a.1 a.2.1 h w s) y fun n s => Behind (LzAhead a.1 n w s) y fun n s => Behind (Runs (LzPass a.1 w) n s) y fun _v s => ReadP a.1 "_pos" w s y fun p s => y = (.ok (p), s)
theorem lzSeek_iff {a w s y} : LzSeek a w s y ↔ Gives (lzSeek a) w s y := by
  unfold LzSeek lzSeek; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => lzAim_iff) fun _ _ => behind_iff (fun _ => lzAhead_iff) fun _ _ => behind_iff (fun _ => gives_loop (At := LzPass _ w) (step := lzPass _) fun _ _ _ => lzPass_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)
/-- tell() (:160-162) -/
def lzTell (o : V) : L V := rd o "_pos" >>= fun p => return p
def LzTell (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_pos" w s y fun p s => y = (.ok (p), s)
theorem lzTell_iff {o w s y} : LzTell o w s y ↔ Gives (lzTell o) w s y := by
  unfold LzTell lzTell; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

