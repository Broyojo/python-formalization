import PyLean.TextLibs.Dt.Script
import PyLean.TextLibs.Tls.Sock

/-! Lib/dbm/dumb.py, CPython 3.15.2: the database of two files, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- `dbm.dumb.error`, which is OSError -/
def dmbX (t : String) : X := builtinX "OSError" [] (cs t)
def dmbMode : Names := [(cs "encoding", st "Latin-1")]
/-- `t.encode('utf-8')` -/
def dmbUtf8 (t : T) : L T := lift fun _ s => (utf8 t, s)
def DmbUtf8 (t : T) (_ : World) (s : S) (y : R T) : Prop := ∀ x, EncodeBy "utf-8" "surrogates not allowed" noSur (·.flatMap UnicodeObj.utf8EncodeChar) t x → y = (x, s)
theorem dmbUtf8_iff {t w s y} : DmbUtf8 t w s y ↔ Gives (dmbUtf8 t) w s y := by
  unfold DmbUtf8 dmbUtf8; rw [one_iff fun _ => encodeBy_iff]; exact gives_lift (m := fun _ s => (utf8 t, s))
/-- `t.encode('Latin-1')` -/
def dmbLatin (t : T) : L T := lift fun _ s => (encodeBy "latin-1" "ordinal not in range(256)" (· < 256) id t, s)
def DmbLatin (t : T) (_ : World) (s : S) (y : R T) : Prop := ∀ x, EncodeBy "latin-1" "ordinal not in range(256)" (· < 256) id t x → y = (x, s)
theorem dmbLatin_iff {t w s y} : DmbLatin t w s y ↔ Gives (dmbLatin t) w s y := by
  unfold DmbLatin dmbLatin; rw [one_iff fun _ => encodeBy_iff]; exact gives_lift (m := fun _ s => (encodeBy "latin-1" "ordinal not in range(256)" (· < 256) id t, s))
/-- The first multiple of 512 that is not less than i -/
def dmbUp (i : Int) : Int := (i + 511) / 512 * 512
def DmbUp (i m : Int) : Prop := (512 : Int) ∣ m ∧ i ≤ m ∧ m < i + 512
theorem dmbUp_iff {i m} : DmbUp i m ↔ m = dmbUp i := by
  unfold DmbUp dmbUp; constructor
  · rintro ⟨⟨k, rfl⟩, h1, h2⟩; omega
  · rintro rfl; exact ⟨⟨(i + 511) / 512, by omega⟩, by omega, by omega⟩
/-- How many blocks of 512 bytes n bytes take -/
def dmbBlocks (n : Nat) : Nat := (n + 511) / 512
def DmbBlocks (n b : Nat) : Prop := n ≤ 512 * b ∧ 512 * b < n + 512
theorem dmbBlocks_iff {n b} : DmbBlocks n b ↔ b = dmbBlocks n := by unfold DmbBlocks dmbBlocks; omega

/-- `if isinstance(v, str): v = v.encode('utf-8')` -/
def dmbKey (v : V) : L V := optL (strOf v) (fun t => (do let b ← dmbUtf8 t; return bytesV b)) (return v)
def DmbKey (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (strOf v) = some t → Behind (DmbUtf8 t w s) y fun b s => y = (.ok (bytesV b), s)) ∧ ((strOf v) = none → y = (.ok (v), s))
theorem dmbKey_iff {v w s y} : DmbKey v w s y ↔ Gives (dmbKey v) w s y := by
  unfold DmbKey dmbKey; exact optL_iff (fun _ => behind_iff (fun _ => dmbUtf8_iff) fun _ _ => gives_pure) (gives_pure)
/-- The bytes of a key or a value that is stored (:190-197) -/
def dmbBytes (t : String) (v : V) : L V := optL (strOf v) (fun u => (do let b ← dmbUtf8 u; return bytesV b)) (do if (rawIn v).isSome = true then return v else fail (typeX (cs t)))
def DmbBytes (t : String) (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ u, (strOf v) = some u → Behind (DmbUtf8 u w s) y fun b s => y = (.ok (bytesV b), s)) ∧ ((strOf v) = none → ((rawIn v).isSome = true → y = (.ok (v), s)) ∧ (¬((rawIn v).isSome = true) → y = (.error (typeX (cs t)), s)))
theorem dmbBytes_iff {t v w s y} : DmbBytes t v w s y ↔ Gives (dmbBytes t v) w s y := by
  unfold DmbBytes dmbBytes; exact optL_iff (fun _ => behind_iff (fun _ => dmbUtf8_iff) fun _ _ => gives_pure) (gives_if (gives_pure) (gives_raise))
/-- `raise error('DBM object has already been closed') from None` -/
def dmbClosed (_u : Unit) : L V := do let _ ← fn "setattr" [excObj (dmbX "DBM object has already been closed"), st "__suppress_context__", .bool true] []; fail (dmbX "DBM object has already been closed")
def DmbClosed (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "setattr" [excObj (dmbX "DBM object has already been closed"), st "__suppress_context__", .bool true] s []) y fun _ s => y = (.error (dmbX "DBM object has already been closed"), s)
theorem dmbClosed_iff {_u w s y} : DmbClosed _u w s y ↔ Gives (dmbClosed _u) w s y := by
  unfold DmbClosed dmbClosed; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_raise
/-- `v == "t"`, and its truth -/
def dmbIs (v : V) (t : String) : L Bool := do let b ← lift (eqZ v (st t)); lift (truthM b) >>= fun b => return b
def DmbIs (v : V) (t : String) (w : World) (s : S) (y : R Bool) : Prop := EqZ w y v (st t) s fun b s => Truth b w s y fun b s => y = (.ok (b), s)
theorem dmbIs_iff {v t w s y} : DmbIs v t w s y ↔ Gives (dmbIs v t) w s y := by
  unfold DmbIs dmbIs; exact step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- `flag in ('c', 'n')` -/
def dmbMay (flag : V) : L Bool := do let b ← dmbIs flag "c"; if b = true then return true else dmbIs flag "n"
def DmbMay (flag : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (DmbIs flag "c" w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → DmbIs flag "n" w s y)
theorem dmbMay_iff {flag w s y} : DmbMay flag w s y ↔ Gives (dmbMay flag) w s y := by
  unfold DmbMay dmbMay; exact behind_iff (fun _ => dmbIs_iff) fun _ _ => gives_if (gives_pure) (dmbIs_iff)
/-- The file self.n opened for writing, by the module _io or by self._io -/
def dmbOpens (n : String) (own : Bool) (k : Names) (o : V) : L V := do if own = true then do let q ← rd o "_io"; let f ← rd q "open"; let p ← rd o n; app f [p, st "w"] (dmbMode ++ k) >>= fun v => return v else do let p ← rd o n; fn "io.open" [p, st "w"] (dmbMode ++ k) >>= fun v => return v
def DmbOpens (n : String) (own : Bool) (k : Names) (o : V) (w : World) (s : S) (y : R V) : Prop := (own = true → ReadP o "_io" w s y fun q s => ReadP q "open" w s y fun f s => ReadP o n w s y fun p s => Called f [p, st "w"] (dmbMode ++ k) w s y fun v s => y = (.ok (v), s)) ∧ (¬own = true → ReadP o n w s y fun p s => On (w.ask "io.open" [p, st "w"] s (dmbMode ++ k)) y fun v s => y = (.ok (v), s))
theorem dmbOpens_iff {n own k o w s y} : DmbOpens n own k o w s y ↔ Gives (dmbOpens n own k o) w s y := by
  unfold DmbOpens dmbOpens; exact gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- `self._chmod(self.n)` -/
def dmbMark (n : String) (k : Names) (o : V) : L V := do let c ← rd o "_chmod"; let p ← rd o n; app c [p] k >>= fun v => return v
def DmbMark (n : String) (k : Names) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_chmod" w s y fun c s => ReadP o n w s y fun p s => Called c [p] k w s y fun v s => y = (.ok (v), s)
theorem dmbMark_iff {n k o w s y} : DmbMark n k o w s y ↔ Gives (dmbMark n k o) w s y := by
  unfold DmbMark dmbMark; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- The except clause that makes an empty file (:82-86, :96-100); e is the exception of the opening. -/
def dmbFresh (n : String) (own : Bool) (e : X) (o flag : V) : L V := do let b ← dmbMay flag; if b = true then do let f ← dmbOpens n own (handling e) o; let _v ← Cs.withV f (fun _g => (do let _ ← dmbMark n (handling e) o; return V.none : L V)); return V.none else fail e
def DmbFresh (n : String) (own : Bool) (e : X) (o flag : V) (w : World) (s : S) (y : R V) : Prop := Behind (DmbMay flag w s) y fun b s => (b = true → Behind (DmbOpens n own (handling e) o w s) y fun f s => Behind (fun z => Cs.WithV f (fun _g s z' => Behind (DmbMark n (handling e) o w s) z' fun _ s => z' = (.ok (V.none), s)) w s z) y fun _v s => y = (.ok (V.none), s)) ∧ (¬b = true → y = (.error e, s))
theorem dmbFresh_iff {n own e o flag w s y} : DmbFresh n own e o flag w s y ↔ Gives (dmbFresh n own e o flag) w s y := by
  unfold DmbFresh dmbFresh; exact behind_iff (fun _ => dmbMay_iff) fun _ _ => gives_if (behind_iff (fun _ => dmbOpens_iff) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => behind_iff (fun _ => dmbMark_iff) fun _ _ => gives_pure) fun _ _ => gives_pure) (gives_raise)

structure DmbMakeBy where
  self : V
  base : V
  mode : V
  flag : Option V
/-- __init__(filebasename, mode, flag='c') (:46-70) -/
def dmbMake (a : DmbMakeBy) : L V := do let f := dflt a.flag (st "c"); let q ← rd a.self "_os"; let b ← me q "fsencode" [a.base] []; let _ ← sets a.self "_mode" a.mode; let e ← lift (eqZ f (st "r")); let _ ← sets a.self "_readonly" e; let d ← lift (plusM "+" b (bytesV (cs ".dir"))); let _ ← sets a.self "_dirfile" d; let d ← lift (plusM "+" b (bytesV (cs ".dat"))); let _ ← sets a.self "_datfile" d; let d ← lift (plusM "+" b (bytesV (cs ".bak"))); let _ ← sets a.self "_bakfile" d; let _ ← sets a.self "_index" .none; let _ ← me a.self "_create" [f] []; let _ ← me a.self "_update" [f] []; return V.none
def DmbMake (a : DmbMakeBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.flag (st "c") f → ReadP a.self "_os" w s y fun q s => MethK q "fsencode" [a.base] [] w s y fun b s => Put a.self "_mode" a.mode w s y fun s => EqZ w y f (st "r") s fun e s => Put a.self "_readonly" e w s y fun s => PlusAt "+" b (bytesV (cs ".dir")) w s y fun d s => Put a.self "_dirfile" d w s y fun s => PlusAt "+" b (bytesV (cs ".dat")) w s y fun d s => Put a.self "_datfile" d w s y fun s => PlusAt "+" b (bytesV (cs ".bak")) w s y fun d s => Put a.self "_bakfile" d w s y fun s => Put a.self "_index" .none w s y fun s => MethK a.self "_create" [f] [] w s y fun _ s => MethK a.self "_update" [f] [] w s y fun _ s => y = (.ok (V.none), s)
theorem dmbMake_iff {a w s y} : DmbMake a w s y ↔ Gives (dmbMake a) w s y := by
  unfold DmbMake dmbMake; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- A file is removed, if it can be (:75-78) -/
def dmbDrop (p : V) : L V := do match ← tryL (α := V) (do let _ ← fn "os.remove" [p] []; return V.none) ["OSError"] with | .inl _e => (return V.none) | .inr _v => (return V.none)
def DmbDrop (p : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "os.remove" [p] s []) z' fun _ s => z' = (.ok (V.none), s)) ["OSError"] y (fun _e s => y = (.ok (V.none), s)) (fun _v s => y = (.ok (V.none), s))
theorem dmbDrop_iff {p w s y} : DmbDrop p w s y ↔ Gives (dmbDrop p) w s y := by
  unfold DmbDrop dmbDrop; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- The three files (:74-78) -/
def dmbDrops (o : V) : L V := do let a ← rd o "_datfile"; let b ← rd o "_bakfile"; let c ← rd o "_dirfile"; let _ ← dmbDrop a; let _ ← dmbDrop b; let _ ← dmbDrop c; return V.none
def DmbDrops (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_datfile" w s y fun a s => ReadP o "_bakfile" w s y fun b s => ReadP o "_dirfile" w s y fun c s => Behind (DmbDrop a w s) y fun _ s => Behind (DmbDrop b w s) y fun _ s => Behind (DmbDrop c w s) y fun _ s => y = (.ok (V.none), s)
theorem dmbDrops_iff {o w s y} : DmbDrops o w s y ↔ Gives (dmbDrops o) w s y := by
  unfold DmbDrops dmbDrops; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => dmbDrop_iff) fun _ _ => behind_iff (fun _ => dmbDrop_iff) fun _ _ => behind_iff (fun _ => dmbDrop_iff) fun _ _ => gives_pure
/-- The data file is opened, or made (:80-88) -/
def dmbTouch (o flag : V) : L V := do match ← tryL (α := V) (do let p ← rd o "_datfile"; fn "io.open" [p, st "r"] dmbMode >>= fun f => return f) ["OSError"] with | .inl e => (dmbFresh "_datfile" false e o flag) | .inr f => (do let _ ← me f "close" [] []; return V.none)
def DmbTouch (o flag : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_datfile" w s z' fun p s => On (w.ask "io.open" [p, st "r"] s dmbMode) z' fun f s => z' = (.ok (f), s)) ["OSError"] y (fun e s => DmbFresh "_datfile" false e o flag w s y) (fun f s => MethK f "close" [] [] w s y fun _ s => y = (.ok (V.none), s))
theorem dmbTouch_iff {o flag w s y} : DmbTouch o flag w s y ↔ Gives (dmbTouch o flag) w s y := by
  unfold DmbTouch dmbTouch; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => dmbFresh_iff) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- _create(flag) (:72-88) -/
def dmbCreate (a : V × V) : L V := do let e ← lift (eqZ a.2 (st "n")); let e ← lift (truthM e); if e = true then do let _ ← dmbDrops a.1; dmbTouch a.1 a.2 else dmbTouch a.1 a.2
def DmbCreate (a : V × V) (w : World) (s : S) (y : R V) : Prop := EqZ w y a.2 (st "n") s fun e s => Truth e w s y fun e s => (e = true → Behind (DmbDrops a.1 w s) y fun _ s => DmbTouch a.1 a.2 w s y) ∧ (¬e = true → DmbTouch a.1 a.2 w s y)
theorem dmbCreate_iff {a w s y} : DmbCreate a w s y ↔ Gives (dmbCreate a) w s y := by
  unfold DmbCreate dmbCreate; exact step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => dmbDrops_iff) fun _ _ => dmbTouch_iff) (dmbTouch_iff)
/-- `line.rstrip()` -/
def dmbLine (v : V) : L V := optL (strOf v) (fun t => (do let u := Pdb.rstrip t; return .str u)) (me v "rstrip" [] [] >>= fun r => return r)
def DmbLine (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (strOf v) = some t → ∀ u, Stripped t u → y = (.ok (.str u), s)) ∧ ((strOf v) = none → MethK v "rstrip" [] [] w s y fun r s => y = (.ok (r), s))
theorem dmbLine_iff {v w s y} : DmbLine v w s y ↔ Gives (dmbLine v) w s y := by
  unfold DmbLine dmbLine; exact optL_iff (fun _ => (one_iff fun _ => stripped_iff).trans (gives_pure)) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- `key.encode('Latin-1')` -/
def dmbCode (v : V) : L V := optL (strOf v) (fun t => (do let b ← dmbLatin t; return bytesV b)) (me v "encode" [st "Latin-1"] [] >>= fun r => return r)
def DmbCode (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (strOf v) = some t → Behind (DmbLatin t w s) y fun b s => y = (.ok (bytesV b), s)) ∧ ((strOf v) = none → MethK v "encode" [st "Latin-1"] [] w s y fun r s => y = (.ok (r), s))
theorem dmbCode_iff {v w s y} : DmbCode v w s y ↔ Gives (dmbCode v) w s y := by
  unfold DmbCode dmbCode; exact optL_iff (fun _ => behind_iff (fun _ => dmbLatin_iff) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- One line of the directory file (:104-107) -/
def dmbRead (o v : V) : L Unit := do let l ← dmbLine v; let p ← fn "ast.literal_eval" [l] []; let p ← lift (unpackS 2 p); let k ← dmbCode (nthV p 0); let i ← rd o "_index"; let _ ← lift (itemSet i k (nthV p 1)); return ()
def DmbRead (o v : V) (w : World) (s : S) (y : R Unit) : Prop := Behind (DmbLine v w s) y fun l s => On (w.ask "ast.literal_eval" [l] s []) y fun p s => UnpackS 2 p w s y fun p s => Behind (DmbCode (nthV p 0) w s) y fun k s => ReadP o "_index" w s y fun i s => ItemSet i k (nthV p 1) w s y fun s => y = (.ok (()), s)
theorem dmbRead_iff {o v w s y} : DmbRead o v w s y ↔ Gives (dmbRead o v) w s y := by
  unfold DmbRead dmbRead; exact behind_iff (fun _ => dmbLine_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => dmbCode_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure
/-- _update(flag) (:91-107) -/
def dmbUpdate (a : V × V) : L V := do let _ ← sets a.1 "_modified" (.bool false); let d ← lift (newM 0 (.dict (V.list []))); let _ ← sets a.1 "_index" d; match ← tryL (α := V) (do let p ← rd a.1 "_dirfile"; fn "io.open" [p, st "r"] dmbMode >>= fun f => return f) ["OSError"] with | .inl e => (dmbFresh "_dirfile" true e a.1 a.2) | .inr f => (do let _v ← Cs.withV f (fun _g => (do let _ ← forL f () fun _ l => (do let _ ← dmbRead a.1 l; return () : L Unit); return V.none : L V)); return V.none)
def DmbUpdate (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_modified" (.bool false) w s y fun s => NewD (.dict (V.list [])) s y fun d s => Put a.1 "_index" d w s y fun s => Caught (fun z' : R V => ReadP a.1 "_dirfile" w s z' fun p s => On (w.ask "io.open" [p, st "r"] s dmbMode) z' fun f s => z' = (.ok (f), s)) ["OSError"] y (fun e s => DmbFresh "_dirfile" true e a.1 a.2 w s y) (fun f s => Behind (fun z => Cs.WithV f (fun _g s z' => For f () (fun _ l s z' => Behind (DmbRead a.1 l w s) z' fun _ s => z' = (.ok (()), s)) w s z' fun _ s => z' = (.ok (V.none), s)) w s z) y fun _v s => y = (.ok (V.none), s))
theorem dmbUpdate_iff {a w s y} : DmbUpdate a w s y ↔ Gives (dmbUpdate a) w s y := by
  unfold DmbUpdate dmbUpdate; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => dmbFresh_iff) (fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => dmbRead_iff) fun _ _ => gives_pure) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- `key.decode('Latin-1')` -/
def dmbText (v : V) : L V := optL (rawIn v) (fun t => (return .str t)) (me v "decode" [st "Latin-1"] [] >>= fun r => return r)
def DmbText (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (rawIn v) = some t → y = (.ok (.str t), s)) ∧ ((rawIn v) = none → MethK v "decode" [st "Latin-1"] [] w s y fun r s => y = (.ok (r), s))
theorem dmbText_iff {v w s y} : DmbText v w s y ↔ Gives (dmbText v) w s y := by
  unfold DmbText dmbText; exact optL_iff (fun _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- A line of the directory file: `"%r, %r\n" % (key.decode('Latin-1'), pos_and_siz_pair)` -/
def dmbEntry (k v : V) : L V := do let k ← dmbText k; let a ← lift (repA k); let b ← lift (repA v); return .str (a ++ (cs ", " ++ (b ++ [10])))
def DmbEntry (k v : V) (w : World) (s : S) (y : R V) : Prop := Behind (DmbText k w s) y fun k s => RepW w y .whole k s fun a s => RepW w y .whole v s fun b s => y = (.ok (.str (a ++ (cs ", " ++ (b ++ [10])))), s)
theorem dmbEntry_iff {k v w s y} : DmbEntry k v w s y ↔ Gives (dmbEntry k v) w s y := by
  unfold DmbEntry dmbEntry; exact behind_iff (fun _ => dmbText_iff) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure
/-- (:119-122) -/
def dmbUnlink (o : V) : L V := do match ← tryL (α := V) (do let q ← rd o "_os"; let f ← rd q "unlink"; let p ← rd o "_bakfile"; let _ ← app f [p] []; return V.none) ["OSError"] with | .inl _e => (return V.none) | .inr _v => (return V.none)
def DmbUnlink (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_os" w s z' fun q s => ReadP q "unlink" w s z' fun f s => ReadP o "_bakfile" w s z' fun p s => Called f [p] [] w s z' fun _ s => z' = (.ok (V.none), s)) ["OSError"] y (fun _e s => y = (.ok (V.none), s)) (fun _v s => y = (.ok (V.none), s))
theorem dmbUnlink_iff {o w s y} : DmbUnlink o w s y ↔ Gives (dmbUnlink o) w s y := by
  unfold DmbUnlink dmbUnlink; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- (:124-127) -/
def dmbRename (o : V) : L V := do match ← tryL (α := V) (do let q ← rd o "_os"; let f ← rd q "rename"; let p ← rd o "_dirfile"; let r ← rd o "_bakfile"; let _ ← app f [p, r] []; return V.none) ["OSError"] with | .inl _e => (return V.none) | .inr _v => (return V.none)
def DmbRename (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_os" w s z' fun q s => ReadP q "rename" w s z' fun f s => ReadP o "_dirfile" w s z' fun p s => ReadP o "_bakfile" w s z' fun r s => Called f [p, r] [] w s z' fun _ s => z' = (.ok (V.none), s)) ["OSError"] y (fun _e s => y = (.ok (V.none), s)) (fun _v s => y = (.ok (V.none), s))
theorem dmbRename_iff {o w s y} : DmbRename o w s y ↔ Gives (dmbRename o) w s y := by
  unfold DmbRename dmbRename; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- _commit() (:112-136), which is sync() too -/
def dmbCommit (o : V) : L V := do let i ← rd o "_index"; if i = .none then return V.none else do let m ← rd o "_modified"; let m ← lift (truthM m); if m = true then do let _ ← dmbUnlink o; let _ ← dmbRename o; let f ← dmbOpens "_dirfile" true [] o; let _v ← Cs.withV f (fun g => (do let _ ← dmbMark "_dirfile" [] o; let i ← rd o "_index"; let l ← me i "items" [] []; let _ ← forL l () fun _ x => (do let p ← lift (unpackS 2 x); let t ← dmbEntry (nthV p 0) (nthV p 1); let _ ← me g "write" [t] []; return () : L Unit); return V.none : L V)); let _ ← sets o "_modified" (.bool false); return V.none else return V.none
def DmbCommit (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_index" w s y fun i s => (i = .none → y = (.ok (V.none), s)) ∧ (¬i = .none → ReadP o "_modified" w s y fun m s => Truth m w s y fun m s => (m = true → Behind (DmbUnlink o w s) y fun _ s => Behind (DmbRename o w s) y fun _ s => Behind (DmbOpens "_dirfile" true [] o w s) y fun f s => Behind (fun z => Cs.WithV f (fun g s z' => Behind (DmbMark "_dirfile" [] o w s) z' fun _ s => ReadP o "_index" w s z' fun i s => MethK i "items" [] [] w s z' fun l s => For l () (fun _ x s z' => UnpackS 2 x w s z' fun p s => Behind (DmbEntry (nthV p 0) (nthV p 1) w s) z' fun t s => MethK g "write" [t] [] w s z' fun _ s => z' = (.ok (()), s)) w s z' fun _ s => z' = (.ok (V.none), s)) w s z) y fun _v s => Put o "_modified" (.bool false) w s y fun s => y = (.ok (V.none), s)) ∧ (¬m = true → y = (.ok (V.none), s)))
theorem dmbCommit_iff {o w s y} : DmbCommit o w s y ↔ Gives (dmbCommit o) w s y := by
  unfold DmbCommit dmbCommit; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => dmbUnlink_iff) fun _ _ => behind_iff (fun _ => dmbRename_iff) fun _ _ => behind_iff (fun _ => dmbOpens_iff) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => behind_iff (fun _ => dmbMark_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => dmbEntry_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure))
/-- _verify_open() (:140-142) -/
def dmbVerify (o : V) : L V := do let i ← rd o "_index"; if i = .none then fail (dmbX "DBM object has already been closed") else return V.none
def DmbVerify (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_index" w s y fun i s => (i = .none → y = (.error (dmbX "DBM object has already been closed"), s)) ∧ (¬i = .none → y = (.ok (V.none), s))
theorem dmbVerify_iff {o w s y} : DmbVerify o w s y ↔ Gives (dmbVerify o) w s y := by
  unfold DmbVerify dmbVerify; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_raise) (gives_pure)
/-- __getitem__(key) (:144-152) -/
def dmbGet (a : V × V) : L V := do let k ← dmbKey a.2; let _ ← me a.1 "_verify_open" [] []; let i ← rd a.1 "_index"; let p ← lift (itemGet i k); let p ← lift (unpackS 2 p); let n ← rd a.1 "_datfile"; let f ← fn "io.open" [n, st "rb"] []; Cs.withV f (fun g => (do let _ ← me g "seek" [nthV p 0] []; me g "read" [nthV p 1] [] >>= fun d => return d : L V)) >>= fun d => return d
def DmbGet (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (DmbKey a.2 w s) y fun k s => MethK a.1 "_verify_open" [] [] w s y fun _ s => ReadP a.1 "_index" w s y fun i s => ItemGet i k w s y fun p s => UnpackS 2 p w s y fun p s => ReadP a.1 "_datfile" w s y fun n s => On (w.ask "io.open" [n, st "rb"] s []) y fun f s => Behind (fun z => Cs.WithV f (fun g s z' => MethK g "seek" [nthV p 0] [] w s z' fun _ s => MethK g "read" [nthV p 1] [] w s z' fun d s => z' = (.ok (d), s)) w s z) y fun d s => y = (.ok (d), s)
theorem dmbGet_iff {a w s y} : DmbGet a w s y ↔ Gives (dmbGet a) w s y := by
  unfold DmbGet dmbGet; exact behind_iff (fun _ => dmbKey_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- _addval(val) (:158-166) -/
def dmbAppend (a : V × V) : L V := do let n ← rd a.1 "_datfile"; let f ← fn "io.open" [n, st "rb+"] []; let q ← Cs.withV f (fun g => (do let _ ← me g "seek" [.int 0, .int 2] []; let t ← me g "tell" [] []; let t ← lift (intL t); let m := dmbUp t; let _ ← me g "write" [bytesV (List.replicate (m - t).toNat 0)] []; let _ ← me g "write" [a.2] []; return .int m : L V)); let z ← lift (lenZ a.2); return V.list [q, .int z]
def DmbAppend (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_datfile" w s y fun n s => On (w.ask "io.open" [n, st "rb+"] s []) y fun f s => Behind (fun z => Cs.WithV f (fun g s z' => MethK g "seek" [.int 0, .int 2] [] w s z' fun _ s => MethK g "tell" [] [] w s z' fun t s => IntIs t s z' fun t s => ∀ m, DmbUp t m → MethK g "write" [bytesV (List.replicate (m - t).toNat 0)] [] w s z' fun _ s => MethK g "write" [a.2] [] w s z' fun _ s => z' = (.ok (.int m), s)) w s z) y fun q s => LenZ a.2 w s y fun z s => y = (.ok (V.list [q, .int z]), s)
theorem dmbAppend_iff {a w s y} : DmbAppend a w s y ↔ Gives (dmbAppend a) w s y := by
  unfold DmbAppend dmbAppend; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => intL_iff h) fun _ _ => (one_iff fun _ => dmbUp_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure
/-- _setval(pos, val) (:172-176) -/
def dmbPut (a : V × V × V) : L V := do let n ← rd a.1 "_datfile"; let f ← fn "io.open" [n, st "rb+"] []; let _v ← Cs.withV f (fun g => (do let _ ← me g "seek" [a.2.1] []; let _ ← me g "write" [a.2.2] []; return V.none : L V)); let z ← lift (lenZ a.2.2); return V.list [a.2.1, .int z]
def DmbPut (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_datfile" w s y fun n s => On (w.ask "io.open" [n, st "rb+"] s []) y fun f s => Behind (fun z => Cs.WithV f (fun g s z' => MethK g "seek" [a.2.1] [] w s z' fun _ s => MethK g "write" [a.2.2] [] w s z' fun _ s => z' = (.ok (V.none), s)) w s z) y fun _v s => LenZ a.2.2 w s y fun z s => y = (.ok (V.list [a.2.1, .int z]), s)
theorem dmbPut_iff {a w s y} : DmbPut a w s y ↔ Gives (dmbPut a) w s y := by
  unfold DmbPut dmbPut; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure
/-- _addkey(key, pos_and_siz_pair) (:181-185) -/
def dmbAddKey (a : V × V × V) : L V := do let i ← rd a.1 "_index"; let _ ← lift (itemSet i a.2.1 a.2.2); let n ← rd a.1 "_dirfile"; let f ← fn "io.open" [n, st "a"] dmbMode; let _v ← Cs.withV f (fun g => (do let _ ← dmbMark "_dirfile" [] a.1; let q ← rd g "write"; let t ← dmbEntry a.2.1 a.2.2; let _ ← app q [t] []; return V.none : L V)); return V.none
def DmbAddKey (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_index" w s y fun i s => ItemSet i a.2.1 a.2.2 w s y fun s => ReadP a.1 "_dirfile" w s y fun n s => On (w.ask "io.open" [n, st "a"] s dmbMode) y fun f s => Behind (fun z => Cs.WithV f (fun g s z' => Behind (DmbMark "_dirfile" [] a.1 w s) z' fun _ s => ReadP g "write" w s z' fun q s => Behind (DmbEntry a.2.1 a.2.2 w s) z' fun t s => Called q [t] [] w s z' fun _ s => z' = (.ok (V.none), s)) w s z) y fun _v s => y = (.ok (V.none), s)
theorem dmbAddKey_iff {a w s y} : DmbAddKey a w s y ↔ Gives (dmbAddKey a) w s y := by
  unfold DmbAddKey dmbAddKey; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => behind_iff (fun _ => dmbMark_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => dmbEntry_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- `(z + _BLOCKSIZE - 1) // _BLOCKSIZE` -/
def dmbFill (z : V) : L V := do let z ← lift (plusM "+" z (.int 512)); let z ← lift (subM z (.int 1)); lift (floorM z 512) >>= fun z => return z
def DmbFill (z : V) (w : World) (s : S) (y : R V) : Prop := PlusAt "+" z (.int 512) w s y fun z s => SubAt z (.int 1) w s y fun z s => FloorAt z 512 w s y fun z s => y = (.ok (z), s)
theorem dmbFill_iff {z w s y} : DmbFill z w s y ↔ Gives (dmbFill z) w s y := by
  unfold DmbFill dmbFill; exact step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => subAt_iff h) fun _ _ => step_iff (fun _ h => floor_iff h) fun _ _ => gives_pure
/-- A key that is there gets the bytes v (:205-214). -/
def dmbOver (o k v : V) : L V := do let i ← rd o "_index"; let p ← lift (itemGet i k); let p ← lift (unpackS 2 p); let q ← dmbFill (nthV p 1); let n := dmbBlocks ((rawIn v).getD []).length; let b ← lift (rightM "<=" ">=" (fun q => decide (((n : Int) : Rat) ≤ q)) false n q); if b = true then do let r ← me o "_setval" [nthV p 0, v] []; let i ← rd o "_index"; let _ ← lift (itemSet i k r); return V.none else do let r ← me o "_addval" [v] []; let i ← rd o "_index"; let _ ← lift (itemSet i k r); return V.none
def DmbOver (o k v : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_index" w s y fun i s => ItemGet i k w s y fun p s => UnpackS 2 p w s y fun p s => Behind (DmbFill (nthV p 1) w s) y fun q s => ∀ n, DmbBlocks ((rawIn v).getD []).length n → Right "<=" ">=" (fun q => decide (((n : Int) : Rat) ≤ q)) false n q w s y fun b s => (b = true → MethK o "_setval" [nthV p 0, v] [] w s y fun r s => ReadP o "_index" w s y fun i s => ItemSet i k r w s y fun s => y = (.ok (V.none), s)) ∧ (¬b = true → MethK o "_addval" [v] [] w s y fun r s => ReadP o "_index" w s y fun i s => ItemSet i k r w s y fun s => y = (.ok (V.none), s))
theorem dmbOver_iff {o k v w s y} : DmbOver o k v w s y ↔ Gives (dmbOver o k v) w s y := by
  unfold DmbOver dmbOver; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => dmbFill_iff) fun _ _ => (one_iff fun _ => dmbBlocks_iff).trans (step_iff (fun _ h => right_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure))
/-- __setitem__(key, val) (:187-214) -/
def dmbSet (a : V × V × V) : L V := do let r ← rd a.1 "_readonly"; let r ← lift (truthM r); if r = true then fail (dmbX "The database is opened for reading only") else do let k ← dmbBytes "keys must be bytes or strings" a.2.1; let v ← dmbBytes "values must be bytes or strings" a.2.2; let _ ← me a.1 "_verify_open" [] []; let _ ← sets a.1 "_modified" (.bool true); let i ← rd a.1 "_index"; let b ← lift (inM k i); if b = true then dmbOver a.1 k v else do let f ← rd a.1 "_addkey"; let p ← me a.1 "_addval" [v] []; let _ ← app f [k, p] []; return V.none
def DmbSet (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_readonly" w s y fun r s => Truth r w s y fun r s => (r = true → y = (.error (dmbX "The database is opened for reading only"), s)) ∧ (¬r = true → Behind (DmbBytes "keys must be bytes or strings" a.2.1 w s) y fun k s => Behind (DmbBytes "values must be bytes or strings" a.2.2 w s) y fun v s => MethK a.1 "_verify_open" [] [] w s y fun _ s => Put a.1 "_modified" (.bool true) w s y fun s => ReadP a.1 "_index" w s y fun i s => InAt k i w s y fun b s => (b = true → DmbOver a.1 k v w s y) ∧ (¬b = true → ReadP a.1 "_addkey" w s y fun f s => MethK a.1 "_addval" [v] [] w s y fun p s => Called f [k, p] [] w s y fun _ s => y = (.ok (V.none), s)))
theorem dmbSet_iff {a w s y} : DmbSet a w s y ↔ Gives (dmbSet a) w s y := by
  unfold DmbSet dmbSet; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => dmbBytes_iff) fun _ _ => behind_iff (fun _ => dmbBytes_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_if (dmbOver_iff) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure))
/-- __delitem__(key) (:224-237) -/
def dmbDel (a : V × V) : L V := do let r ← rd a.1 "_readonly"; let r ← lift (truthM r); if r = true then fail (dmbX "The database is opened for reading only") else do let k ← dmbKey a.2; let _ ← me a.1 "_verify_open" [] []; let _ ← sets a.1 "_modified" (.bool true); let i ← rd a.1 "_index"; let _ ← lift (itemDel i k); let _ ← me a.1 "_commit" [] []; return V.none
def DmbDel (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_readonly" w s y fun r s => Truth r w s y fun r s => (r = true → y = (.error (dmbX "The database is opened for reading only"), s)) ∧ (¬r = true → Behind (DmbKey a.2 w s) y fun k s => MethK a.1 "_verify_open" [] [] w s y fun _ s => Put a.1 "_modified" (.bool true) w s y fun s => ReadP a.1 "_index" w s y fun i s => ItemDel i k w s y fun _ s => MethK a.1 "_commit" [] [] w s y fun _ s => y = (.ok (V.none), s))
theorem dmbDel_iff {a w s y} : DmbDel a w s y ↔ Gives (dmbDel a) w s y := by
  unfold DmbDel dmbDel; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => dmbKey_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemDel_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- keys() (:239-243) -/
def dmbKeys (o : V) : L V := do match ← tryL (α := V) (do let i ← rd o "_index"; let l ← listL i; lift (newOf l) >>= fun v => return v) ["TypeError"] with | .inl _e => (dmbClosed ()) | .inr v => (return v)
def DmbKeys (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_index" w s z' fun i s => ListOf i w s z' fun l s => NewOf l s z' fun v s => z' = (.ok (v), s)) ["TypeError"] y (fun _e s => DmbClosed () w s y) (fun v s => y = (.ok (v), s))
theorem dmbKeys_iff {o w s y} : DmbKeys o w s y ↔ Gives (dmbKeys o) w s y := by
  unfold DmbKeys dmbKeys; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => listOf_iff fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure) (fun _ _ => dmbClosed_iff) (fun _ _ => gives_pure)
/-- items() (:245-247) -/
def dmbItems (o : V) : L V := do let _ ← me o "_verify_open" [] []; let i ← rd o "_index"; let q ← me i "keys" [] []; let l ← forL q ([] : List V) fun l k => (do let v ← lift (itemGet o k); return l ++ [V.list [k, v]]); lift (newOf l) >>= fun v => return v
def DmbItems (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_verify_open" [] [] w s y fun _ s => ReadP o "_index" w s y fun i s => MethK i "keys" [] [] w s y fun q s => For q ([] : List V) (fun l k s z' => ItemGet o k w s z' fun v s => z' = (.ok (l ++ [V.list [k, v]]), s)) w s y fun l s => NewOf l s y fun v s => y = (.ok (v), s)
theorem dmbItems_iff {o w s y} : DmbItems o w s y ↔ Gives (dmbItems o) w s y := by
  unfold DmbItems dmbItems; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure
/-- __contains__(key) (:249-258) -/
def dmbHas (a : V × V) : L V := do let k ← dmbKey a.2; match ← tryL (α := V) (do let i ← rd a.1 "_index"; let b ← lift (inM k i); return (.bool b : V)) ["TypeError"] with | .inl e => (do let i ← rd a.1 "_index"; if i = .none then dmbClosed () else fail e) | .inr v => (return v)
def DmbHas (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (DmbKey a.2 w s) y fun k s => Caught (fun z' : R V => ReadP a.1 "_index" w s z' fun i s => InAt k i w s z' fun b s => z' = (.ok ((.bool b : V)), s)) ["TypeError"] y (fun e s => ReadP a.1 "_index" w s y fun i s => (i = .none → DmbClosed () w s y) ∧ (¬i = .none → y = (.error e, s))) (fun v s => y = (.ok (v), s))
theorem dmbHas_iff {a w s y} : DmbHas a w s y ↔ Gives (dmbHas a) w s y := by
  unfold DmbHas dmbHas; exact behind_iff (fun _ => dmbKey_iff) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (dmbClosed_iff) (gives_raise)) (fun _ _ => gives_pure)
/-- `iter(v)` for None or an object -/
def dmbIterOf (v : V) : L V := do if isObj v = true then fn "iter" [v] [] >>= fun r => return r else do if v = .none then fail (typeX (cs "'NoneType' object is not iterable")) else fail badShape
def DmbIterOf (v : V) (w : World) (s : S) (y : R V) : Prop := (isObj v = true → On (w.ask "iter" [v] s []) y fun r s => y = (.ok (r), s)) ∧ (¬(isObj v = true) → (v = .none → y = (.error (typeX (cs "'NoneType' object is not iterable")), s)) ∧ (¬v = .none → y = (.error badShape, s)))
theorem dmbIterOf_iff {v w s y} : DmbIterOf v w s y ↔ Gives (dmbIterOf v) w s y := by
  unfold DmbIterOf dmbIterOf; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_if (gives_raise) (gives_raise))
/-- iterkeys() (:260-264), which is __iter__() too -/
def dmbIter (o : V) : L V := do match ← tryL (α := V) (do let i ← rd o "_index"; dmbIterOf i >>= fun v => return v) ["TypeError"] with | .inl _e => (dmbClosed ()) | .inr v => (return v)
def DmbIter (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_index" w s z' fun i s => Behind (DmbIterOf i w s) z' fun v s => z' = (.ok (v), s)) ["TypeError"] y (fun _e s => DmbClosed () w s y) (fun v s => y = (.ok (v), s))
theorem dmbIter_iff {o w s y} : DmbIter o w s y ↔ Gives (dmbIter o) w s y := by
  unfold DmbIter dmbIter; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => dmbIterOf_iff) fun _ _ => gives_pure) (fun _ _ => dmbClosed_iff) (fun _ _ => gives_pure)
/-- __len__() (:267-271) -/
def dmbLen (o : V) : L V := do match ← tryL (α := V) (do let i ← rd o "_index"; let n ← lift (lenZ i); return (.int n : V)) ["TypeError"] with | .inl _e => (dmbClosed ()) | .inr v => (return v)
def DmbLen (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_index" w s z' fun i s => LenZ i w s z' fun n s => z' = (.ok ((.int n : V)), s)) ["TypeError"] y (fun _e s => DmbClosed () w s y) (fun v s => y = (.ok (v), s))
theorem dmbLen_iff {o w s y} : DmbLen o w s y ↔ Gives (dmbLen o) w s y := by
  unfold DmbLen dmbLen; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure) (fun _ _ => dmbClosed_iff) (fun _ _ => gives_pure)
/-- `self._index = self._datfile = self._dirfile = self._bakfile = None` -/
def dmbClear (o : V) : L V := do let _ ← sets o "_index" .none; let _ ← sets o "_datfile" .none; let _ ← sets o "_dirfile" .none; let _ ← sets o "_bakfile" .none; return V.none
def DmbClear (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_index" .none w s y fun s => Put o "_datfile" .none w s y fun s => Put o "_dirfile" .none w s y fun s => Put o "_bakfile" .none w s y fun s => y = (.ok (V.none), s)
theorem dmbClear_iff {o w s y} : DmbClear o w s y ↔ Gives (dmbClear o) w s y := by
  unfold DmbClear dmbClear; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- close() (:273-277), which is __del__() too -/
def dmbClose (o : V) : L V := do match ← tryL (α := V) (do let _ ← me o "_commit" [] []; return V.none) ["BaseException"] with | .inl e => (do let _ ← dmbClear o; fail e) | .inr _v => (dmbClear o)
def DmbClose (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK o "_commit" [] [] w s z' fun _ s => z' = (.ok (V.none), s)) ["BaseException"] y (fun e s => Behind (DmbClear o w s) y fun _ s => y = (.error e, s)) (fun _v s => DmbClear o w s y)
theorem dmbClose_iff {o w s y} : DmbClose o w s y ↔ Gives (dmbClose o) w s y := by
  unfold DmbClose dmbClose; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => dmbClear_iff) fun _ _ => gives_raise) (fun _ _ => dmbClear_iff)
/-- _chmod(file) (:281-282) -/
def dmbChmod (a : V × V) : L V := do let q ← rd a.1 "_os"; let f ← rd q "chmod"; let m ← rd a.1 "_mode"; let _ ← app f [a.2, m] []; return V.none
def DmbChmod (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_os" w s y fun q s => ReadP q "chmod" w s y fun f s => ReadP a.1 "_mode" w s y fun m s => Called f [a.2, m] [] w s y fun _ s => y = (.ok (V.none), s)
theorem dmbChmod_iff {a w s y} : DmbChmod a w s y ↔ Gives (dmbChmod a) w s y := by
  unfold DmbChmod dmbChmod; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- __enter__() (:284-285), whose body is constant -/
def dmbEnter (o : V) : L V := return o
def DmbEnter (o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (o), s)
theorem dmbEnter_iff {o w s y} : DmbEnter o w s y ↔ Gives (dmbEnter o) w s y := by
  unfold DmbEnter dmbEnter; exact gives_pure
/-- __exit__(*args) (:287-288) -/
def dmbExit (a : V × List V) : L V := do let _ ← me a.1 "close" [] []; return V.none
def DmbExit (a : V × List V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "close" [] [] w s y fun _ s => y = (.ok (V.none), s)
theorem dmbExit_iff {a w s y} : DmbExit a w s y ↔ Gives (dmbExit a) w s y := by
  unfold DmbExit dmbExit; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- The function `lambda k: self._index[k][0]` of reorganize(), which holds on to self -/
def dmbPlaceF (o : V) : V := V.list [cls "reorganize.<lambda>", o]
/-- A call of that function with k (:301) -/
def dmbPlace (a : V × V) : L V := do let i ← rd a.1 "_index"; let p ← lift (itemGet i a.2); lift (itemAt p 0) >>= fun q => return q
def DmbPlace (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_index" w s y fun i s => ItemGet i a.2 w s y fun p s => ItemAt p 0 w s y fun q s => y = (.ok (q), s)
theorem dmbPlace_iff {a w s y} : DmbPlace a w s y ↔ Gives (dmbPlace a) w s y := by
  unfold DmbPlace dmbPlace; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure
/-- `v * _BLOCKSIZE` for a number or an object -/
def dmbTimes (v : V) : L V := do if isObj v = true then fn "*" [v, .int 512] [] >>= fun r => return r else optL (fltOf v) (fun x => (return fltV (F64.mul x (F64.ofInt 512)))) (optL (numOf v) (fun i => (return .int (i * 512))) (fail badShape))
def DmbTimes (v : V) (w : World) (s : S) (y : R V) : Prop := (isObj v = true → On (w.ask "*" [v, .int 512] s []) y fun r s => y = (.ok (r), s)) ∧ (¬(isObj v = true) → (∀ x, (fltOf v) = some x → y = (.ok (fltV (F64.mul x (F64.ofInt 512))), s)) ∧ ((fltOf v) = none → (∀ i, (numOf v) = some i → y = (.ok (.int (i * 512)), s)) ∧ ((numOf v) = none → y = (.error badShape, s))))
theorem dmbTimes_iff {v w s y} : DmbTimes v w s y ↔ Gives (dmbTimes v) w s y := by
  unfold DmbTimes dmbTimes; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (optL_iff (fun _ => gives_pure) (optL_iff (fun _ => gives_pure) (gives_raise)))
/-- The value of the key k is moved to the place q of the file g (:302-311); what is given is the place behind it. -/
def dmbMove (o g q k : V) : L V := do let i ← rd o "_index"; let p ← lift (itemGet i k); let p ← lift (unpackS 2 p); let _ ← me g "seek" [nthV p 0] []; let v ← me g "read" [nthV p 1] []; let _ ← me g "seek" [q] []; let _ ← me g "write" [v] []; let i ← rd o "_index"; let _ ← lift (itemSet i k (V.list [q, nthV p 1])); let b ← dmbFill (nthV p 1); let b ← dmbTimes b; lift (plusM "+=" q b) >>= fun q => return q
def DmbMove (o g q k : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_index" w s y fun i s => ItemGet i k w s y fun p s => UnpackS 2 p w s y fun p s => MethK g "seek" [nthV p 0] [] w s y fun _ s => MethK g "read" [nthV p 1] [] w s y fun v s => MethK g "seek" [q] [] w s y fun _ s => MethK g "write" [v] [] w s y fun _ s => ReadP o "_index" w s y fun i s => ItemSet i k (V.list [q, nthV p 1]) w s y fun s => Behind (DmbFill (nthV p 1) w s) y fun b s => Behind (DmbTimes b w s) y fun b s => PlusAt "+=" q b w s y fun q s => y = (.ok (q), s)
theorem dmbMove_iff {o g q k w s y} : DmbMove o g q k w s y ↔ Gives (dmbMove o g q k) w s y := by
  unfold DmbMove dmbMove; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => behind_iff (fun _ => dmbFill_iff) fun _ _ => behind_iff (fun _ => dmbTimes_iff) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure
/-- reorganize() (:290-316) -/
def dmbPack (o : V) : L V := do let r ← rd o "_readonly"; let r ← lift (truthM r); if r = true then fail (dmbX "The database is opened for reading only") else do let _ ← me o "_verify_open" [] []; let _ ← me o "_commit" [] []; let n ← rd o "_datfile"; let f ← fn "io.open" [n, st "rb+"] []; let _v ← Cs.withV f (fun g => (do let i ← rd o "_index"; let l ← fn "sorted" [i] [(cs "key", dmbPlaceF o)]; let q ← forL l (.int 0) fun q k => (dmbMove o g q k >>= fun q => return q); let _ ← me g "truncate" [q] []; return V.none : L V)); let _ ← sets o "_modified" (.bool true); let _ ← me o "_commit" [] []; return V.none
def DmbPack (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_readonly" w s y fun r s => Truth r w s y fun r s => (r = true → y = (.error (dmbX "The database is opened for reading only"), s)) ∧ (¬r = true → MethK o "_verify_open" [] [] w s y fun _ s => MethK o "_commit" [] [] w s y fun _ s => ReadP o "_datfile" w s y fun n s => On (w.ask "io.open" [n, st "rb+"] s []) y fun f s => Behind (fun z => Cs.WithV f (fun g s z' => ReadP o "_index" w s z' fun i s => On (w.ask "sorted" [i] s [(cs "key", dmbPlaceF o)]) z' fun l s => For l (.int 0) (fun q k s z' => Behind (DmbMove o g q k w s) z' fun q s => z' = (.ok (q), s)) w s z' fun q s => MethK g "truncate" [q] [] w s z' fun _ s => z' = (.ok (V.none), s)) w s z) y fun _v s => Put o "_modified" (.bool true) w s y fun s => MethK o "_commit" [] [] w s y fun _ s => y = (.ok (V.none), s))
theorem dmbPack_iff {o w s y} : DmbPack o w s y ↔ Gives (dmbPack o) w s y := by
  unfold DmbPack dmbPack; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => dmbMove_iff) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
structure DmbOpenBy where
  file : V
  flag : Option V
  mode : Option V
/-- `f in ('r', 'w', 'c', 'n')` -/
def dmbKnown (f : V) : L Bool := do let b ← dmbIs f "r"; if b = true then return true else do let b ← dmbIs f "w"; if b = true then return true else dmbMay f
def DmbKnown (f : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (DmbIs f "r" w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Behind (DmbIs f "w" w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → DmbMay f w s y))
theorem dmbKnown_iff {f w s y} : DmbKnown f w s y ↔ Gives (dmbKnown f) w s y := by
  unfold DmbKnown dmbKnown; exact behind_iff (fun _ => dmbIs_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => dmbIs_iff) fun _ _ => gives_if (gives_pure) (dmbMay_iff))
/-- (:344-346) -/
def dmbMade (file f m : V) : L V := do let b ← dmbKnown f; if b = true then fn "_Database" [file, m] [(cs "flag", f)] >>= fun v => return v else fail (valueX (cs "Flag must be one of 'r', 'w', 'c', or 'n'"))
def DmbMade (file f m : V) (w : World) (s : S) (y : R V) : Prop := Behind (DmbKnown f w s) y fun b s => (b = true → On (w.ask "_Database" [file, m] s [(cs "flag", f)]) y fun v s => y = (.ok (v), s)) ∧ (¬b = true → y = (.error (valueX (cs "Flag must be one of 'r', 'w', 'c', or 'n'")), s))
theorem dmbMade_iff {file f m w s y} : DmbMade file f m w s y ↔ Gives (dmbMade file f m) w s y := by
  unfold DmbMade dmbMade; exact behind_iff (fun _ => dmbKnown_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_raise)
/-- open(file, flag='c', mode=0o666) (:320-346) -/
def dmbOpen (a : DmbOpenBy) : L V := do let f := dflt a.flag (st "c"); let m := dflt a.mode (.int 438); match ← tryL (α := V) (do let u ← fn "os.umask" [.int 0] []; let _ ← fn "os.umask" [u] []; return u) ["AttributeError"] with | .inl _e => (dmbMade a.file f m) | .inr u => (do let u ← lift (intL u); let m ← lift (bitM "&" m (.int (-u - 1))); dmbMade a.file f m)
def DmbOpen (a : DmbOpenBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.flag (st "c") f → ∀ m, Arg a.mode (.int 438) m → Caught (fun z' : R V => On (w.ask "os.umask" [.int 0] s []) z' fun u s => On (w.ask "os.umask" [u] s []) z' fun _ s => z' = (.ok (u), s)) ["AttributeError"] y (fun _e s => DmbMade a.file f m w s y) (fun u s => IntIs u s y fun u s => BitM "&" m (.int (-u - 1)) w s y fun m s => DmbMade a.file f m w s y)
theorem dmbOpen_iff {a w s y} : DmbOpen a w s y ↔ Gives (dmbOpen a) w s y := by
  unfold DmbOpen dmbOpen; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => dmbMade_iff) (fun _ _ => step_iff (fun _ h => intL_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => dmbMade_iff)))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

