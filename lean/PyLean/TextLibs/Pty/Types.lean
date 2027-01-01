import PyLean.TextLibs.Dbm.Sqlite
import PyLean.TextLibs.Tls.Text

/-! Lib/pathlib/types.py, CPython 3.15.2: the abstract classes of paths, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### The constant bodies -/
/-- What the body of each abstract method and of each method of a protocol does: none is `...`, which gives None. -/
def ptyBodies : List (String × Option X) :=
  let no := some (builtinX "NotImplementedError" ["RuntimeError"] [])
  [("_PathParser.split", none), ("_PathParser.splitext", none), ("_PathParser.normcase", none), ("PathInfo.exists", none), ("PathInfo.is_dir", none), ("PathInfo.is_file", none), ("PathInfo.is_symlink", none),
   ("_JoinablePath.parser", no), ("_JoinablePath.with_segments", no), ("_JoinablePath.__vfspath__", no), ("_ReadablePath.info", no), ("_ReadablePath.__open_reader__", no), ("_ReadablePath.iterdir", no), ("_ReadablePath.readlink", no),
   ("_WritablePath.symlink_to", no), ("_WritablePath.mkdir", no), ("_WritablePath.__open_writer__", no)]
/-- A body of that table; neither self nor an argument is looked at. -/
def ptyConst (b : Option X) (_a : V × List V) : L V := optL b (fun e => (fail e)) (return V.none)
def PtyConst (b : Option X) (_a : V × List V) (_ : World) (s : S) (y : R V) : Prop := (∀ e, b = some e → y = (.error e, s)) ∧ (b = none → y = (.ok (V.none), s))
theorem ptyConst_iff {b _a w s y} : PtyConst b _a w s y ↔ Gives (ptyConst b _a) w s y := by
  unfold PtyConst ptyConst; exact optL_iff (fun _ => gives_raise) (gives_pure)

/-! ### Texts -/
/-- `t.removesuffix(s)` -/
def ptyCut (t s : T) : T := if s.isSuffixOf t = true then t.take (t.length - s.length) else t
def PtyCut (t s r : T) : Prop := (∀ p, t = p ++ s → r = p) ∧ ((¬∃ p, t = p ++ s) → r = t)
theorem ptyCut_iff {t s r} : PtyCut t s r ↔ r = ptyCut t s := by
  unfold PtyCut ptyCut
  by_cases h : s.isSuffixOf t = true
  · rw [if_pos h]; obtain ⟨p, rfl⟩ := List.isSuffixOf_iff_suffix.1 h
    have e : (p ++ s).take ((p ++ s).length - s.length) = p := by simp
    rw [e]; exact ⟨fun l => l.1 p rfl, fun l => ⟨fun q k => l.trans (List.append_cancel_right k), fun n => absurd ⟨p, rfl⟩ n⟩⟩
  · rw [if_neg h]
    have n : ¬∃ p, t = p ++ s := fun ⟨p, k⟩ => h (List.isSuffixOf_iff_suffix.2 ⟨p, k.symm⟩)
    exact ⟨fun l => l.2 n, fun l => ⟨fun p k => absurd ⟨p, k⟩ n, fun _ => l⟩⟩
/-- `v.startswith('.')` -/
def ptyDotted (v : V) : L Bool := optL (strOf v) (fun t => (return decide (t.head? = some 46))) (do if isObj v = true then askB v "startswith" [st "."] [] >>= fun b => return b else do if (rawIn v).isSome = true then fail (typeX (cs "startswith first arg must be bytes or a tuple of bytes, not str")) else fail (tlsLacks v "startswith"))
def PtyDotted (v : V) (w : World) (s : S) (y : R Bool) : Prop := (∀ t, (strOf v) = some t → y = (.ok (decide (t.head? = some 46)), s)) ∧ ((strOf v) = none → (isObj v = true → Behind (AskB v "startswith" [st "."] [] w s) y fun b s => y = (.ok (b), s)) ∧ (¬(isObj v = true) → ((rawIn v).isSome = true → y = (.error (typeX (cs "startswith first arg must be bytes or a tuple of bytes, not str")), s)) ∧ (¬((rawIn v).isSome = true) → y = (.error (tlsLacks v "startswith"), s))))
theorem ptyDotted_iff {v w s y} : PtyDotted v w s y ↔ Gives (ptyDotted v) w s y := by
  unfold PtyDotted ptyDotted; exact optL_iff (fun _ => gives_pure) (gives_if (behind_iff (fun _ => askB_iff) fun _ _ => gives_pure) (gives_if (gives_raise) (gives_raise)))

/-! ### _explode_path -/
abbrev PtyUpTo := V × List V
structure PtyAt where
  path : V
  parent : V
  name : V
  names : List V
/-- One turn of the loop (:30-33) -/
def ptyUp (split : V) (a : PtyAt) : L (PtyAt ⊕ PtyUpTo) := do let b ← lift (neAny a.path a.parent); let b ← lift (truthM b); if b = true then do let r ← app split [a.parent] []; let r ← lift (unpackS 2 r); return .inl ⟨a.parent, nthV r 0, nthV r 1, a.names ++ [a.name]⟩ else return .inr (a.path, a.names)
def PtyUp (split : V) (w : World) (a : PtyAt) (s : S) (y : R (PtyAt ⊕ PtyUpTo)) : Prop := NeAny a.path a.parent w s y fun b s => Truth b w s y fun b s => (b = true → Called split [a.parent] [] w s y fun r s => UnpackS 2 r w s y fun r s => y = (.ok (.inl ⟨a.parent, nthV r 0, nthV r 1, a.names ++ [a.name]⟩), s)) ∧ (¬b = true → y = (.ok (.inr (a.path, a.names)), s))
theorem ptyUp_iff {split w a s y} : PtyUp split w a s y ↔ Gives (ptyUp split a) w s y := by
  unfold PtyUp ptyUp; exact step_iff (fun _ h => neAny_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_pure) (gives_pure)
/-- (:28-34), with the list as it is before it is an object -/
def ptyParts (path split : V) : L (V × List V) := do let r ← app split [path] []; let r ← lift (unpackS 2 r); loop (ptyUp split) ⟨path, nthV r 0, nthV r 1, []⟩ >>= fun v => return v
def PtyParts (path split : V) (w : World) (s : S) (y : R (V × List V)) : Prop := Called split [path] [] w s y fun r s => UnpackS 2 r w s y fun r s => Behind (Runs (PtyUp split w) ⟨path, nthV r 0, nthV r 1, []⟩ s) y fun v s => y = (.ok (v), s)
theorem ptyParts_iff {path split w s y} : PtyParts path split w s y ↔ Gives (ptyParts path split) w s y := by
  unfold PtyParts ptyParts; exact step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := PtyUp _ w) (step := ptyUp _) fun _ _ _ => ptyUp_iff) fun _ _ => gives_pure
/-- _explode_path(path, split) (:22-34) -/
def ptyExplode (a : V × V) : L V := do let r ← ptyParts a.1 a.2; let l ← lift (newOf r.2); return V.list [r.1, l]
def PtyExplode (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (PtyParts a.1 a.2 w s) y fun r s => NewOf r.2 s y fun l s => y = (.ok (V.list [r.1, l]), s)
theorem ptyExplode_iff {a w s y} : PtyExplode a w s y ↔ Gives (ptyExplode a) w s y := by
  unfold PtyExplode ptyExplode; exact behind_iff (fun _ => ptyParts_iff) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure

/-! ### _PathGlobber -/
/-- _PathGlobber.lexists(path) (:69-70) -/
def ptyThere (p : V) : L V := do let i ← rd p "info"; me i "exists" [] [(cs "follow_symlinks", .bool false)] >>= fun r => return r
def PtyThere (p : V) (w : World) (s : S) (y : R V) : Prop := ReadP p "info" w s y fun i s => MethK i "exists" [] [(cs "follow_symlinks", .bool false)] w s y fun r s => y = (.ok (r), s)
theorem ptyThere_iff {p w s y} : PtyThere p w s y ↔ Gives (ptyThere p) w s y := by
  unfold PtyThere ptyThere; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- `(child.info, child.name, child)` and its yield; "yield" is a yield of the tuple of its arguments. -/
def ptyGive (c : V) : L Unit := do let i ← rd c "info"; let n ← rd c "name"; let _ ← fn "yield" [i, n, c] []; return ()
def PtyGive (c : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP c "info" w s y fun i s => ReadP c "name" w s y fun n s => On (w.ask "yield" [i, n, c] s []) y fun _ s => y = (.ok (()), s)
theorem ptyGive_iff {c w s y} : PtyGive c w s y ↔ Gives (ptyGive c) w s y := by
  unfold PtyGive ptyGive; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- The generator of scandir(), over the iterator q that was made before it -/
def ptyEach (q : Src) : L V := do let _ ← loop (forTurn fun (_ : Unit) c => ptyGive c) (q, ()); return V.none
def PtyEach (q : Src) (w : World) (s : S) (y : R V) : Prop := Behind (Runs (ForTurn (fun (_ : Unit) c s z => PtyGive c w s z) w) (q, ()) s) y fun _ s => y = (.ok V.none, s)
theorem ptyEach_iff {q w s y} : PtyEach q w s y ↔ Gives (ptyEach q) w s y := by
  unfold PtyEach ptyEach; exact behind_iff (fun _ => gives_loop (forTurn_iff (B := fun (_ : Unit) c s z => PtyGive c w s z) fun _ c _ _ => ptyGive_iff (c := c))) fun _ _ => gives_pure
/-- _PathGlobber.scandir(path) (:73-74), run to its end; iterdir() is called, and its answer asked for an iterator, at once. -/
def ptyScan (p : V) : L V := do let l ← me p "iterdir" [] []; let l ← lift (srcM l); match ← tryL (α := V) (ptyEach l >>= fun v => return v) ["StopIteration"] with | .inl _e => (fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))) | .inr v => (return v)
def PtyScan (p : V) (w : World) (s : S) (y : R V) : Prop := MethK p "iterdir" [] [] w s y fun l s => Source l w s y fun l s => Caught (fun z' : R V => Behind (PtyEach l w s) z' fun v s => z' = (.ok (v), s)) ["StopIteration"] y (fun _e s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) (fun v s => y = (.ok (v), s))
theorem ptyScan_iff {p w s y} : PtyScan p w s y ↔ Gives (ptyScan p) w s y := by
  unfold PtyScan ptyScan; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => source_iff h) fun _ _ => caught_iff (fun _ => behind_iff (fun _ => ptyEach_iff) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- _PathGlobber.concat_path(path, text) (:77-78) -/
def ptyConcat (a : V × V) : L V := do let f ← rd a.1 "with_segments"; let t ← fn "vfspath" [a.1] []; let t ← lift (plusM "+" t a.2); app f [t] [] >>= fun r => return r
def PtyConcat (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "with_segments" w s y fun f s => On (w.ask "vfspath" [a.1] s []) y fun t s => PlusAt "+" t a.2 w s y fun t s => Called f [t] [] w s y fun r s => y = (.ok (r), s)
theorem ptyConcat_iff {a w s y} : PtyConcat a w s y ↔ Gives (ptyConcat a) w s y := by
  unfold PtyConcat ptyConcat; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure

/-! ### _JoinablePath -/
/-- `_explode_path(vfspath(self), self.parser.split)` -/
def ptyAll (o : V) : L (V × List V) := do let p ← fn "vfspath" [o] []; let q ← rd o "parser"; let f ← rd q "split"; ptyParts p f >>= fun r => return r
def PtyAll (o : V) (w : World) (s : S) (y : R (V × List V)) : Prop := On (w.ask "vfspath" [o] s []) y fun p s => ReadP o "parser" w s y fun q s => ReadP q "split" w s y fun f s => Behind (PtyParts p f w s) y fun r s => y = (.ok (r), s)
theorem ptyAll_iff {o w s y} : PtyAll o w s y ↔ Gives (ptyAll o) w s y := by
  unfold PtyAll ptyAll; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => ptyParts_iff) fun _ _ => gives_pure
/-- anchor (:114-116) -/
def ptyAnchor (o : V) : L V := do let r ← ptyAll o; return r.1
def PtyAnchor (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (PtyAll o w s) y fun r s => y = (.ok (r.1), s)
theorem ptyAnchor_iff {o w s y} : PtyAnchor o w s y ↔ Gives (ptyAnchor o) w s y := by
  unfold PtyAnchor ptyAnchor; exact behind_iff (fun _ => ptyAll_iff) fun _ _ => gives_pure
/-- name (:119-121) -/
def ptyName (o : V) : L V := do let q ← rd o "parser"; let f ← rd q "split"; let p ← fn "vfspath" [o] []; let r ← app f [p] []; lift (itemAt r 1) >>= fun r => return r
def PtyName (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "parser" w s y fun q s => ReadP q "split" w s y fun f s => On (w.ask "vfspath" [o] s []) y fun p s => Called f [p] [] w s y fun r s => ItemAt r 1 w s y fun r s => y = (.ok (r), s)
theorem ptyName_iff {o w s y} : PtyName o w s y ↔ Gives (ptyName o) w s y := by
  unfold PtyName ptyName; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure
/-- `self.parser.splitext(self.name)[n]` -/
def ptyExt (n : Nat) (o : V) : L V := do let q ← rd o "parser"; let f ← rd q "splitext"; let p ← rd o "name"; let r ← app f [p] []; lift (itemAt r n) >>= fun r => return r
def PtyExt (n : Nat) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "parser" w s y fun q s => ReadP q "splitext" w s y fun f s => ReadP o "name" w s y fun p s => Called f [p] [] w s y fun r s => ItemAt r n w s y fun r s => y = (.ok (r), s)
theorem ptyExt_iff {n o w s y} : PtyExt n o w s y ↔ Gives (ptyExt n o) w s y := by
  unfold PtyExt ptyExt; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure
/-- suffix (:124-130) -/
def ptySuffix (o : V) : L V := ptyExt 1 o
def PtySuffix (o : V) (w : World) (s : S) (y : R V) : Prop := PtyExt 1 o w s y
theorem ptySuffix_iff {o w s y} : PtySuffix o w s y ↔ Gives (ptySuffix o) w s y := by
  unfold PtySuffix ptySuffix; exact ptyExt_iff
/-- stem (:148-150) -/
def ptyStem (o : V) : L V := ptyExt 0 o
def PtyStem (o : V) (w : World) (s : S) (y : R V) : Prop := PtyExt 0 o w s y
theorem ptyStem_iff {o w s y} : PtyStem o w s y ↔ Gives (ptyStem o) w s y := by
  unfold PtyStem ptyStem; exact ptyExt_iff
structure PtySuf where
  stem : V
  suffix : V
  found : List V
/-- One turn of the loop (:142-144) -/
def ptyNextSuf (split : V) (a : PtySuf) : L (PtySuf ⊕ List V) := do let b ← lift (truthM a.suffix); if b = true then do let r ← app split [a.stem] []; let r ← lift (unpackS 2 r); return .inl ⟨nthV r 0, nthV r 1, a.found ++ [a.suffix]⟩ else return .inr a.found
def PtyNextSuf (split : V) (w : World) (a : PtySuf) (s : S) (y : R (PtySuf ⊕ List V)) : Prop := Truth a.suffix w s y fun b s => (b = true → Called split [a.stem] [] w s y fun r s => UnpackS 2 r w s y fun r s => y = (.ok (.inl ⟨nthV r 0, nthV r 1, a.found ++ [a.suffix]⟩), s)) ∧ (¬b = true → y = (.ok (.inr a.found), s))
theorem ptyNextSuf_iff {split w a s y} : PtyNextSuf split w a s y ↔ Gives (ptyNextSuf split a) w s y := by
  unfold PtyNextSuf ptyNextSuf; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_pure) (gives_pure)
/-- suffixes (:133-145) -/
def ptySuffixes (o : V) : L V := do let q ← rd o "parser"; let f ← rd q "splitext"; let n ← rd o "name"; let r ← app f [n] []; let r ← lift (unpackS 2 r); let l ← loop (ptyNextSuf f) ⟨nthV r 0, nthV r 1, []⟩; lift (newOf l.reverse) >>= fun v => return v
def PtySuffixes (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "parser" w s y fun q s => ReadP q "splitext" w s y fun f s => ReadP o "name" w s y fun n s => Called f [n] [] w s y fun r s => UnpackS 2 r w s y fun r s => Behind (Runs (PtyNextSuf f w) ⟨nthV r 0, nthV r 1, []⟩ s) y fun l s => NewOf l.reverse s y fun v s => y = (.ok (v), s)
theorem ptySuffixes_iff {o w s y} : PtySuffixes o w s y ↔ Gives (ptySuffixes o) w s y := by
  unfold PtySuffixes ptySuffixes; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := PtyNextSuf _ w) (step := ptyNextSuf _) fun _ _ _ => ptyNextSuf_iff) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure
/-- `p.removesuffix(s)`, for texts -/
def ptyLess (p sv : V) : L T := optL (strOf p) (fun t => (optL (strOf sv) (fun u => (do let r := ptyCut t u; return r)) (fail badShape))) (fail badShape)
def PtyLess (p sv : V) (_ : World) (s : S) (y : R T) : Prop := (∀ t, (strOf p) = some t → (∀ u, (strOf sv) = some u → ∀ r, PtyCut t u r → y = (.ok (r), s)) ∧ ((strOf sv) = none → y = (.error badShape, s))) ∧ ((strOf p) = none → y = (.error badShape, s))
theorem ptyLess_iff {p sv w s y} : PtyLess p sv w s y ↔ Gives (ptyLess p sv) w s y := by
  unfold PtyLess ptyLess; exact optL_iff (fun _ => optL_iff (fun _ => (one_iff fun _ => ptyCut_iff).trans (gives_pure)) (gives_raise)) (gives_raise)
/-- with_name(name) (:152-159) -/
def ptyWithName (a : V × V) : L V := do let q ← rd a.1 "parser"; let f ← rd q "split"; let r ← app f [a.2] []; let r ← lift (itemAt r 0); let b ← lift (truthM r); if b = true then do let n ← lift (repA a.2); fail (valueX (cs "Invalid name " ++ n)) else do let p ← fn "vfspath" [a.1] []; let r ← app f [p] []; let r ← lift (itemAt r 1); let t ← ptyLess p r; let t ← lift (plusM "+" (.str t) a.2); me a.1 "with_segments" [t] [] >>= fun r => return r
def PtyWithName (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "parser" w s y fun q s => ReadP q "split" w s y fun f s => Called f [a.2] [] w s y fun r s => ItemAt r 0 w s y fun r s => Truth r w s y fun b s => (b = true → RepW w y .whole a.2 s fun n s => y = (.error (valueX (cs "Invalid name " ++ n)), s)) ∧ (¬b = true → On (w.ask "vfspath" [a.1] s []) y fun p s => Called f [p] [] w s y fun r s => ItemAt r 1 w s y fun r s => Behind (PtyLess p r w s) y fun t s => PlusAt "+" (.str t) a.2 w s y fun t s => MethK a.1 "with_segments" [t] [] w s y fun r s => y = (.ok (r), s))
theorem ptyWithName_iff {a w s y} : PtyWithName a w s y ↔ Gives (ptyWithName a) w s y := by
  unfold PtyWithName ptyWithName; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => behind_iff (fun _ => ptyLess_iff) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- with_stem(stem) (:161-170) -/
def ptyWithStem (a : V × V) : L V := do let sv ← rd a.1 "suffix"; let b ← lift (truthM sv); if b = true then do let b ← lift (truthM a.2); if b = true then do let f ← rd a.1 "with_name"; let t ← lift (plusM "+" a.2 sv); app f [t] [] >>= fun r => return r else do let n ← lift (repA a.1); fail (valueX (n ++ cs " has a non-empty suffix")) else me a.1 "with_name" [a.2] [] >>= fun r => return r
def PtyWithStem (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "suffix" w s y fun sv s => Truth sv w s y fun b s => (b = true → Truth a.2 w s y fun b s => (b = true → ReadP a.1 "with_name" w s y fun f s => PlusAt "+" a.2 sv w s y fun t s => Called f [t] [] w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → RepW w y .whole a.1 s fun n s => y = (.error (valueX (n ++ cs " has a non-empty suffix")), s))) ∧ (¬b = true → MethK a.1 "with_name" [a.2] [] w s y fun r s => y = (.ok (r), s))
theorem ptyWithStem_iff {a w s y} : PtyWithStem a w s y ↔ Gives (ptyWithStem a) w s y := by
  unfold PtyWithStem ptyWithStem; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- `not (suffix and not suffix.startswith('.'))` -/
def ptyGoodSuf (v : V) : L Bool := do let b ← lift (truthM v); if b = true then ptyDotted v >>= fun b => return b else return true
def PtyGoodSuf (v : V) (w : World) (s : S) (y : R Bool) : Prop := Truth v w s y fun b s => (b = true → Behind (PtyDotted v w s) y fun b s => y = (.ok (b), s)) ∧ (¬b = true → y = (.ok (true), s))
theorem ptyGoodSuf_iff {v w s y} : PtyGoodSuf v w s y ↔ Gives (ptyGoodSuf v) w s y := by
  unfold PtyGoodSuf ptyGoodSuf; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => ptyDotted_iff) fun _ _ => gives_pure) (gives_pure)
/-- with_suffix(suffix) (:172-184) -/
def ptyWithSuffix (a : V × V) : L V := do let sv ← rd a.1 "stem"; let b ← lift (truthM sv); if b = true then do let b ← ptyGoodSuf a.2; if b = true then do let f ← rd a.1 "with_name"; let t ← lift (plusM "+" sv a.2); app f [t] [] >>= fun r => return r else do let n ← lift (repA a.2); fail (valueX (cs "Invalid suffix " ++ n)) else do let n ← lift (repA a.1); fail (valueX (n ++ cs " has an empty name"))
def PtyWithSuffix (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "stem" w s y fun sv s => Truth sv w s y fun b s => (b = true → Behind (PtyGoodSuf a.2 w s) y fun b s => (b = true → ReadP a.1 "with_name" w s y fun f s => PlusAt "+" sv a.2 w s y fun t s => Called f [t] [] w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → RepW w y .whole a.2 s fun n s => y = (.error (valueX (cs "Invalid suffix " ++ n)), s))) ∧ (¬b = true → RepW w y .whole a.1 s fun n s => y = (.error (valueX (n ++ cs " has an empty name")), s))
theorem ptyWithSuffix_iff {a w s y} : PtyWithSuffix a w s y ↔ Gives (ptyWithSuffix a) w s y := by
  unfold PtyWithSuffix ptyWithSuffix; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => ptyGoodSuf_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- parts (:187-193) -/
def ptyPartsOf (o : V) : L V := do let r ← ptyAll o; let b ← lift (truthM r.1); return V.list (if b = true then r.1 :: r.2.reverse else r.2.reverse)
def PtyPartsOf (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (PtyAll o w s) y fun r s => Truth r.1 w s y fun b s => y = (.ok (V.list (if b = true then r.1 :: r.2.reverse else r.2.reverse)), s)
theorem ptyPartsOf_iff {o w s y} : PtyPartsOf o w s y ↔ Gives (ptyPartsOf o) w s y := by
  unfold PtyPartsOf ptyPartsOf; exact behind_iff (fun _ => ptyAll_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- joinpath(*pathsegments) (:195-201) -/
def ptyJoin (a : V × List V) : L V := do let f ← rd a.1 "with_segments"; let p ← fn "vfspath" [a.1] []; app f (p :: a.2) [] >>= fun r => return r
def PtyJoin (a : V × List V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "with_segments" w s y fun f s => On (w.ask "vfspath" [a.1] s []) y fun p s => Called f (p :: a.2) [] w s y fun r s => y = (.ok (r), s)
theorem ptyJoin_iff {a w s y} : PtyJoin a w s y ↔ Gives (ptyJoin a) w s y := by
  unfold PtyJoin ptyJoin; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- self / key (:203-207) -/
def ptyDiv (a : V × V) : L V := do match ← tryL (α := V) (do let f ← rd a.1 "with_segments"; let p ← fn "vfspath" [a.1] []; app f [p, a.2] [] >>= fun r => return r) ["TypeError"] with | .inl _e => (return cls "NotImplemented") | .inr v => (return v)
def PtyDiv (a : V × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP a.1 "with_segments" w s z' fun f s => On (w.ask "vfspath" [a.1] s []) z' fun p s => Called f [p, a.2] [] w s z' fun r s => z' = (.ok (r), s)) ["TypeError"] y (fun _e s => y = (.ok (cls "NotImplemented"), s)) (fun v s => y = (.ok (v), s))
theorem ptyDiv_iff {a w s y} : PtyDiv a w s y ↔ Gives (ptyDiv a) w s y := by
  unfold PtyDiv ptyDiv; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- key / self (:209-213) -/
def ptyRDiv (a : V × V) : L V := do match ← tryL (α := V) (do let f ← rd a.1 "with_segments"; let p ← fn "vfspath" [a.1] []; app f [a.2, p] [] >>= fun r => return r) ["TypeError"] with | .inl _e => (return cls "NotImplemented") | .inr v => (return v)
def PtyRDiv (a : V × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP a.1 "with_segments" w s z' fun f s => On (w.ask "vfspath" [a.1] s []) z' fun p s => Called f [a.2, p] [] w s z' fun r s => z' = (.ok (r), s)) ["TypeError"] y (fun _e s => y = (.ok (cls "NotImplemented"), s)) (fun v s => y = (.ok (v), s))
theorem ptyRDiv_iff {a w s y} : PtyRDiv a w s y ↔ Gives (ptyRDiv a) w s y := by
  unfold PtyRDiv ptyRDiv; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- parent (:216-222) -/
def ptyParent (o : V) : L V := do let p ← fn "vfspath" [o] []; let q ← rd o "parser"; let r ← me q "split" [p] []; let r ← lift (itemAt r 0); let b ← lift (neAny p r); let b ← lift (truthM b); if b = true then me o "with_segments" [r] [] >>= fun r => return r else return o
def PtyParent (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "vfspath" [o] s []) y fun p s => ReadP o "parser" w s y fun q s => MethK q "split" [p] [] w s y fun r s => ItemAt r 0 w s y fun r s => NeAny p r w s y fun b s => Truth b w s y fun b s => (b = true → MethK o "with_segments" [r] [] w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.ok (o), s))
theorem ptyParent_iff {o w s y} : PtyParent o w s y ↔ Gives (ptyParent o) w s y := by
  unfold PtyParent ptyParent; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => neAny_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
structure PtyOver where
  path : V
  parent : V
  found : List V
/-- One turn of the loop (:231-234) -/
def ptyNextUp (o split : V) (a : PtyOver) : L (PtyOver ⊕ List V) := do let b ← lift (neAny a.path a.parent); let b ← lift (truthM b); if b = true then do let q ← me o "with_segments" [a.parent] []; let r ← app split [a.parent] []; let r ← lift (itemAt r 0); return .inl ⟨a.parent, r, a.found ++ [q]⟩ else return .inr a.found
def PtyNextUp (o split : V) (w : World) (a : PtyOver) (s : S) (y : R (PtyOver ⊕ List V)) : Prop := NeAny a.path a.parent w s y fun b s => Truth b w s y fun b s => (b = true → MethK o "with_segments" [a.parent] [] w s y fun q s => Called split [a.parent] [] w s y fun r s => ItemAt r 0 w s y fun r s => y = (.ok (.inl ⟨a.parent, r, a.found ++ [q]⟩), s)) ∧ (¬b = true → y = (.ok (.inr a.found), s))
theorem ptyNextUp_iff {o split w a s y} : PtyNextUp o split w a s y ↔ Gives (ptyNextUp o split a) w s y := by
  unfold PtyNextUp ptyNextUp; exact step_iff (fun _ h => neAny_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure) (gives_pure)
/-- parents (:225-235) -/
def ptyParents (o : V) : L V := do let q ← rd o "parser"; let f ← rd q "split"; let p ← fn "vfspath" [o] []; let r ← app f [p] []; let r ← lift (itemAt r 0); let l ← loop (ptyNextUp o f) ⟨p, r, []⟩; return V.list l
def PtyParents (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "parser" w s y fun q s => ReadP q "split" w s y fun f s => On (w.ask "vfspath" [o] s []) y fun p s => Called f [p] [] w s y fun r s => ItemAt r 0 w s y fun r s => Behind (Runs (PtyNextUp o f w) ⟨p, r, []⟩ s) y fun l s => y = (.ok (V.list l), s)
theorem ptyParents_iff {o w s y} : PtyParents o w s y ↔ Gives (ptyParents o) w s y := by
  unfold PtyParents ptyParents; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := PtyNextUp _ _ w) (step := ptyNextUp _ _) fun _ _ _ => ptyNextUp_iff) fun _ _ => gives_pure
/-- The members of a tuple; parents and parts are tuples in each class that does not write them anew. -/
def ptyTuple (v : V) : L (List V) := do if isTuple v = true then optL (itemsU v) (fun l => (return l)) (fail badShape) else fail badShape
def PtyTuple (v : V) (_ : World) (s : S) (y : R (List V)) : Prop := (isTuple v = true → (∀ l, (itemsU v) = some l → y = (.ok (l), s)) ∧ ((itemsU v) = none → y = (.error badShape, s))) ∧ (¬(isTuple v = true) → y = (.error badShape, s))
theorem ptyTuple_iff {v w s y} : PtyTuple v w s y ↔ Gives (ptyTuple v) w s y := by
  unfold PtyTuple ptyTuple; exact gives_if (optL_iff (fun _ => gives_pure) (gives_raise)) (gives_raise)
/-- `v in p`: the members of a tuple are asked in their order, as x is v or x == v. -/
def ptyAmong (v p : V) : L Bool := do if isTuple p = true then do let l ← ptyTuple p; let r ← forB (V.list l) fun x => (do if x = v then return some () else do let b ← lift (eqZ x v); let b ← lift (truthM b); return (if b = true then some () else none)); return r.isSome else lift (inM v p) >>= fun b => return b
def PtyAmong (v p : V) (w : World) (s : S) (y : R Bool) : Prop := (isTuple p = true → Behind (PtyTuple p w s) y fun l s => ForB (V.list l) (fun x s z' => (x = v → z' = (.ok (some ()), s)) ∧ (¬x = v → EqZ w z' x v s fun b s => Truth b w s z' fun b s => z' = (.ok ((if b = true then some () else none)), s))) w s y fun r s => y = (.ok (r.isSome), s)) ∧ (¬(isTuple p = true) → InAt v p w s y fun b s => y = (.ok (b), s))
theorem ptyAmong_iff {v p w s y} : PtyAmong v p w s y ↔ Gives (ptyAmong v p) w s y := by
  unfold PtyAmong ptyAmong; exact gives_if (behind_iff (fun _ => ptyTuple_iff) fun _ _ => forB_iff (fun _ _ _ => gives_if (gives_pure) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)) fun _ _ => gives_pure) (step_iff (fun _ h => in_iff h) fun _ _ => gives_pure)
/-- is_relative_to(other) (:259-262) -/
def ptyWithin (a : V × V) : L V := do let v ← lift (eqZ a.2 a.1); let b ← lift (truthM v); if b = true then return v else do let p ← rd a.1 "parents"; let b ← ptyAmong a.2 p; return .bool b
def PtyWithin (a : V × V) (w : World) (s : S) (y : R V) : Prop := EqZ w y a.2 a.1 s fun v s => Truth v w s y fun b s => (b = true → y = (.ok (v), s)) ∧ (¬b = true → ReadP a.1 "parents" w s y fun p s => Behind (PtyAmong a.2 p w s) y fun b s => y = (.ok (.bool b), s))
theorem ptyWithin_iff {a w s y} : PtyWithin a w s y ↔ Gives (ptyWithin a) w s y := by
  unfold PtyWithin ptyWithin; exact step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => ptyAmong_iff) fun _ _ => gives_pure)
/-- The members of v in `(other,) + v`: what is no tuple is refused by the name of its type, and k is that of an object. -/
def ptyBehind (v : V) (k : T) : L (List V) := do if isTuple v = true then optL (itemsU v) (fun l => (return l)) (fail badShape) else do if isObj v = true then fail (typeX (cs "can only concatenate tuple (not \"" ++ (cut200 k ++ cs "\") to tuple"))) else fail (typeX (cs "can only concatenate tuple (not \"" ++ (cut200 (kindName v) ++ cs "\") to tuple")))
def PtyBehind (v : V) (k : T) (_ : World) (s : S) (y : R (List V)) : Prop := (isTuple v = true → (∀ l, (itemsU v) = some l → y = (.ok (l), s)) ∧ ((itemsU v) = none → y = (.error badShape, s))) ∧ (¬(isTuple v = true) → (isObj v = true → y = (.error (typeX (cs "can only concatenate tuple (not \"" ++ (cut200 k ++ cs "\") to tuple"))), s)) ∧ (¬(isObj v = true) → y = (.error (typeX (cs "can only concatenate tuple (not \"" ++ (cut200 (kindName v) ++ cs "\") to tuple"))), s)))
theorem ptyBehind_iff {v k w s y} : PtyBehind v k w s y ↔ Gives (ptyBehind v k) w s y := by
  unfold PtyBehind ptyBehind; exact gives_if (optL_iff (fun _ => gives_pure) (gives_raise)) (gives_if (gives_raise) (gives_raise))
/-- kind is the name of the type of other.parents, when this is an object, as the "_PathParents" of a PurePath. -/
structure PtyRelBy where
  self : V
  other : V
  up : Option V
  kind : T := cs "_PathParents"
abbrev PtyRest := List V × List V
/-- One turn of the loop (:246-256): what is left of other and its parents, and the '..' that were found -/
def ptyRelStep (o other up : V) (a : PtyRest) : L (PtyRest ⊕ PtyUpTo) := optL a.1.head? (fun p => (do let b ← askB o "is_relative_to" [p] []; if b = true then return .inr (p, a.2) else do let b ← lift (truthM up); if b = true then do let n ← rd p "name"; let b ← lift (eqZ n (st "..")); let b ← lift (truthM b); if b = true then do let t ← lift (repA other); fail (valueX (cs "'..' segment in " ++ (t ++ cs " cannot be walked"))) else return .inl (a.1.tail, a.2 ++ [st ".."]) else do let r ← lift (repA o); let t ← lift (repA other); fail (valueX (r ++ (cs " is not in the subpath of " ++ t))))) (do let r ← lift (repA o); let t ← lift (repA other); fail (valueX (r ++ (cs " and " ++ (t ++ cs " have different anchors")))))
def PtyRelStep (o other up : V) (w : World) (a : PtyRest) (s : S) (y : R (PtyRest ⊕ PtyUpTo)) : Prop := (∀ p, a.1.head? = some p → Behind (AskB o "is_relative_to" [p] [] w s) y fun b s => (b = true → y = (.ok (.inr (p, a.2)), s)) ∧ (¬b = true → Truth up w s y fun b s => (b = true → ReadP p "name" w s y fun n s => EqZ w y n (st "..") s fun b s => Truth b w s y fun b s => (b = true → RepW w y .whole other s fun t s => y = (.error (valueX (cs "'..' segment in " ++ (t ++ cs " cannot be walked"))), s)) ∧ (¬b = true → y = (.ok (.inl (a.1.tail, a.2 ++ [st ".."])), s))) ∧ (¬b = true → RepW w y .whole o s fun r s => RepW w y .whole other s fun t s => y = (.error (valueX (r ++ (cs " is not in the subpath of " ++ t))), s)))) ∧ (a.1.head? = none → RepW w y .whole o s fun r s => RepW w y .whole other s fun t s => y = (.error (valueX (r ++ (cs " and " ++ (t ++ cs " have different anchors")))), s))
theorem ptyRelStep_iff {o other up w a s y} : PtyRelStep o other up w a s y ↔ Gives (ptyRelStep o other up a) w s y := by
  unfold PtyRelStep ptyRelStep; exact optL_iff (fun _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (gives_pure)) (step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise))) (step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- relative_to(other, *, walk_up=False) (:237-257) -/
def ptyRel (a : PtyRelBy) : L V := do let u := dflt a.up (.bool false); let p ← rd a.other "parents"; let l ← ptyBehind p a.kind; let r ← loop (ptyRelStep a.self a.other u) (a.other :: l, []); let f ← rd a.self "with_segments"; let p ← rd a.self "parts"; let p ← ptyTuple p; let q ← rd r.1 "parts"; let n ← lift (lenZ q); app f (r.2 ++ p.drop n.toNat) [] >>= fun v => return v
def PtyRel (a : PtyRelBy) (w : World) (s : S) (y : R V) : Prop := ∀ u, Arg a.up (.bool false) u → ReadP a.other "parents" w s y fun p s => Behind (PtyBehind p a.kind w s) y fun l s => Behind (Runs (PtyRelStep a.self a.other u w) (a.other :: l, []) s) y fun r s => ReadP a.self "with_segments" w s y fun f s => ReadP a.self "parts" w s y fun p s => Behind (PtyTuple p w s) y fun p s => ReadP r.1 "parts" w s y fun q s => LenZ q w s y fun n s => Called f (r.2 ++ p.drop n.toNat) [] w s y fun v s => y = (.ok (v), s)
theorem ptyRel_iff {a w s y} : PtyRel a w s y ↔ Gives (ptyRel a) w s y := by
  unfold PtyRel ptyRel; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => ptyBehind_iff) fun _ _ => behind_iff (fun _ => gives_loop (At := PtyRelStep _ _ _ w) (step := ptyRelStep _ _ _) fun _ _ _ => ptyRelStep_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => ptyTuple_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- (:269-270), (:338-339): `_PathGlobber(self.parser.sep, case_sensitive, recursive=True)` -/
def ptyGlobber (o : V) : L V := do let q ← rd o "parser"; let c ← me q "normcase" [st "Aa"] []; let c ← lift (eqZ c (st "Aa")); let q ← rd o "parser"; let sv ← rd q "sep"; fn "_PathGlobber" [sv, c] [(cs "recursive", .bool true)] >>= fun g => return g
def PtyGlobber (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "parser" w s y fun q s => MethK q "normcase" [st "Aa"] [] w s y fun c s => EqZ w y c (st "Aa") s fun c s => ReadP o "parser" w s y fun q s => ReadP q "sep" w s y fun sv s => On (w.ask "_PathGlobber" [sv, c] s [(cs "recursive", .bool true)]) y fun g s => y = (.ok (g), s)
theorem ptyGlobber_iff {o w s y} : PtyGlobber o w s y ↔ Gives (ptyGlobber o) w s y := by
  unfold PtyGlobber ptyGlobber; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- full_match(pattern) (:264-272) -/
def ptyMatch (a : V × V) : L V := do let g ← ptyGlobber a.1; let f ← rd g "compile"; let q ← rd a.1 "parser"; let sv ← rd q "altsep"; let m ← app f [a.2] [(cs "altsep", sv)]; let p ← fn "vfspath" [a.1] []; let r ← app m [p] []; return .bool (!decide (r = V.none))
def PtyMatch (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (PtyGlobber a.1 w s) y fun g s => ReadP g "compile" w s y fun f s => ReadP a.1 "parser" w s y fun q s => ReadP q "altsep" w s y fun sv s => Called f [a.2] [(cs "altsep", sv)] w s y fun m s => On (w.ask "vfspath" [a.1] s []) y fun p s => Called m [p] [] w s y fun r s => y = (.ok (.bool (!decide (r = V.none))), s)
theorem ptyMatch_iff {a w s y} : PtyMatch a w s y ↔ Gives (ptyMatch a) w s y := by
  unfold PtyMatch ptyMatch; exact behind_iff (fun _ => ptyGlobber_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure

/-! ### _ReadablePath -/
/-- read_bytes() (:301-306) -/
def ptyReadB (o : V) : L V := do let f ← fn "vfsopen" [o] [(cs "mode", st "rb")]; Cs.withV f (fun g => (me g "read" [] [] >>= fun v => return v : L V)) >>= fun v => return v
def PtyReadB (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "vfsopen" [o] s [(cs "mode", st "rb")]) y fun f s => Behind (fun z => Cs.WithV f (fun g s z' => MethK g "read" [] [] w s z' fun v s => z' = (.ok (v), s)) w s z) y fun v s => y = (.ok (v), s)
theorem ptyReadB_iff {o w s y} : PtyReadB o w s y ↔ Gives (ptyReadB o) w s y := by
  unfold PtyReadB ptyReadB; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure
structure PtyTextBy where
  self : V
  encoding : Option V
  errors : Option V
  newline : Option V
/-- read_text(encoding=None, errors=None, newline=None) (:308-316) -/
def ptyReadT (a : PtyTextBy) : L V := do let e := dflt a.encoding .none; let r := dflt a.errors .none; let n := dflt a.newline .none; let e ← fn "text_encoding" [e] []; let f ← fn "vfsopen" [a.self] [(cs "mode", st "r"), (cs "encoding", e), (cs "errors", r), (cs "newline", n)]; Cs.withV f (fun g => (me g "read" [] [] >>= fun v => return v : L V)) >>= fun v => return v
def PtyReadT (a : PtyTextBy) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.encoding .none e → ∀ r, Arg a.errors .none r → ∀ n, Arg a.newline .none n → On (w.ask "text_encoding" [e] s []) y fun e s => On (w.ask "vfsopen" [a.self] s [(cs "mode", st "r"), (cs "encoding", e), (cs "errors", r), (cs "newline", n)]) y fun f s => Behind (fun z => Cs.WithV f (fun g s z' => MethK g "read" [] [] w s z' fun v s => z' = (.ok (v), s)) w s z) y fun v s => y = (.ok (v), s)
theorem ptyReadT_iff {a w s y} : PtyReadT a w s y ↔ Gives (ptyReadT a) w s y := by
  unfold PtyReadT ptyReadT; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure)))
structure PtyGlobBy where
  self : V
  pattern : V
  links : Option V
/-- glob(pattern, *, recurse_symlinks=True) (:327-341) -/
def ptyGlob (a : PtyGlobBy) : L V := do let l := dflt a.links (.bool true); let q ← rd a.self "parser"; let f ← rd q "split"; let r ← ptyParts a.pattern f; let b ← lift (truthM r.1); if b = true then fail (builtinX "NotImplementedError" ["RuntimeError"] (cs "Non-relative patterns are unsupported")) else do if r.2 = [] then do let t ← lift (repA a.pattern); fail (valueX (cs "Unacceptable pattern: " ++ t)) else do let b ← lift (truthM l); if b = true then do let g ← ptyGlobber a.self; let h ← rd g "selector"; let p ← lift (newOf r.2); let sv ← app h [p] []; let p ← me a.self "joinpath" [st ""] []; app sv [p] [] >>= fun r => return r else fail (builtinX "NotImplementedError" ["RuntimeError"] (cs "recurse_symlinks=False is unsupported"))
def PtyGlob (a : PtyGlobBy) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.links (.bool true) l → ReadP a.self "parser" w s y fun q s => ReadP q "split" w s y fun f s => Behind (PtyParts a.pattern f w s) y fun r s => Truth r.1 w s y fun b s => (b = true → y = (.error (builtinX "NotImplementedError" ["RuntimeError"] (cs "Non-relative patterns are unsupported")), s)) ∧ (¬b = true → (r.2 = [] → RepW w y .whole a.pattern s fun t s => y = (.error (valueX (cs "Unacceptable pattern: " ++ t)), s)) ∧ (¬(r.2 = []) → Truth l w s y fun b s => (b = true → Behind (PtyGlobber a.self w s) y fun g s => ReadP g "selector" w s y fun h s => NewOf r.2 s y fun p s => Called h [p] [] w s y fun sv s => MethK a.self "joinpath" [st ""] [] w s y fun p s => Called sv [p] [] w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.error (builtinX "NotImplementedError" ["RuntimeError"] (cs "recurse_symlinks=False is unsupported")), s))))
theorem ptyGlob_iff {a w s y} : PtyGlob a w s y ↔ Gives (ptyGlob a) w s y := by
  unfold PtyGlob ptyGlob; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => ptyParts_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => ptyGlobber_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_raise))))

abbrev PtyPairs := List (V × V)
/-- A member of the list of walk(): a path whose directory is still to be read, or one with the names that were found in it -/
abbrev PtyTodo := V × Option (List V × List V)
/-- The paths of the directories that were found, their names, and the names of the rest -/
abbrev PtySeen := List PtyTodo × List V × List V
structure PtyWalkBy where
  self : V
  top : Option V
  onerr : Option V
  follow : Option V
/-- One child (:357-362) -/
def ptyChild (top follow c : V) (a : PtySeen) : L PtySeen := do let i ← rd c "info"; let b ← askB i "is_dir" [] [(cs "follow_symlinks", follow)]; if b = true then do let b ← lift (truthM top); let n ← rd c "name"; return (if b = true then a.1 else a.1 ++ [(c, none)], a.2.1 ++ [n], a.2.2) else do let n ← rd c "name"; return (a.1, a.2.1, a.2.2 ++ [n])
def PtyChild (top follow c : V) (a : PtySeen) (w : World) (s : S) (y : R PtySeen) : Prop := ReadP c "info" w s y fun i s => Behind (AskB i "is_dir" [] [(cs "follow_symlinks", follow)] w s) y fun b s => (b = true → Truth top w s y fun b s => ReadP c "name" w s y fun n s => y = (.ok ((if b = true then a.1 else a.1 ++ [(c, none)], a.2.1 ++ [n], a.2.2)), s)) ∧ (¬b = true → ReadP c "name" w s y fun n s => y = (.ok ((a.1, a.2.1, a.2.2 ++ [n])), s))
theorem ptyChild_iff {top follow c a w s y} : PtyChild top follow c a w s y ↔ Gives (ptyChild top follow c a) w s y := by
  unfold PtyChild ptyChild; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)
/-- All children (:356-362) -/
def ptyRead (top follow p : V) : L PtySeen := do let l ← me p "iterdir" [] []; (forL l (([], [], []) : PtySeen) fun a c => (ptyChild top follow c a >>= fun a => return a)) >>= fun a => return a
def PtyRead (top follow p : V) (w : World) (s : S) (y : R PtySeen) : Prop := MethK p "iterdir" [] [] w s y fun l s => For l (([], [], []) : PtySeen) (fun a c s z' => Behind (PtyChild top follow c a w s) z' fun a s => z' = (.ok (a), s)) w s y fun a s => y = (.ok (a), s)
theorem ptyRead_iff {top follow p w s y} : PtyRead top follow p w s y ↔ Gives (ptyRead top follow p) w s y := by
  unfold PtyRead ptyRead; exact step_iff (fun _ h => methK_iff' h) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => ptyChild_iff) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- `[path.joinpath(d) for d in reversed(dirnames)]` -/
def ptyUnder (p l : V) : L (List PtyTodo) := do let l ← listL l; (forL (V.list l.reverse) ([] : List PtyTodo) fun r d => (do let q ← me p "joinpath" [d] []; return r ++ [(q, none)])) >>= fun r => return r
def PtyUnder (p l : V) (w : World) (s : S) (y : R (List PtyTodo)) : Prop := ListOf l w s y fun l s => For (V.list l.reverse) ([] : List PtyTodo) (fun r d s z' => MethK p "joinpath" [d] [] w s z' fun q s => z' = (.ok (r ++ [(q, none)]), s)) w s y fun r s => y = (.ok (r), s)
theorem ptyUnder_iff {p l w s y} : PtyUnder p l w s y ↔ Gives (ptyUnder p l) w s y := by
  unfold PtyUnder ptyUnder; exact listOf_iff fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- (:363-369) -/
def ptyMissed (top onerr : V) (e : X) : L V := do if onerr = .none then do let b ← lift (truthM top); return V.none else do let _ ← app onerr [excObj e] (handling e); let b ← lift (truthM top); return V.none
def PtyMissed (top onerr : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (onerr = .none → Truth top w s y fun b s => y = (.ok (V.none), s)) ∧ (¬onerr = .none → Called onerr [excObj e] (handling e) w s y fun _ s => Truth top w s y fun b s => y = (.ok (V.none), s))
theorem ptyMissed_iff {top onerr e w s y} : PtyMissed top onerr e w s y ↔ Gives (ptyMissed top onerr e) w s y := by
  unfold PtyMissed ptyMissed; exact gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)
/-- One directory (:353-372); l is the rest of the list. -/
def ptyOpen (top onerr follow p : V) (l : List PtyTodo) : L (List PtyTodo) := do let b ← lift (truthM top); match ← tryL (α := PtySeen) (ptyRead top follow p >>= fun a => return a) ["OSError"] with | .inl e => (do let _ ← ptyMissed top onerr e; return l) | .inr a => (do let b ← lift (truthM top); if b = true then do let d ← fn "yield" [p, V.list a.2.1, V.list a.2.2] []; let q ← ptyUnder p d; return l ++ q else return l ++ ((p, some a.2) :: a.1))
def PtyOpen (top onerr follow p : V) (l : List PtyTodo) (w : World) (s : S) (y : R (List PtyTodo)) : Prop := Truth top w s y fun b s => Caught (fun z' : R PtySeen => Behind (PtyRead top follow p w s) z' fun a s => z' = (.ok (a), s)) ["OSError"] y (fun e s => Behind (PtyMissed top onerr e w s) y fun _ s => y = (.ok (l), s)) (fun a s => Truth top w s y fun b s => (b = true → On (w.ask "yield" [p, V.list a.2.1, V.list a.2.2] s []) y fun d s => Behind (PtyUnder p d w s) y fun q s => y = (.ok (l ++ q), s)) ∧ (¬b = true → y = (.ok (l ++ ((p, some a.2) :: a.1)), s)))
theorem ptyOpen_iff {top onerr follow p l w s y} : PtyOpen top onerr follow p l w s y ↔ Gives (ptyOpen top onerr follow p l) w s y := by
  unfold PtyOpen ptyOpen; exact step_iff (fun _ h => truth_iff h) fun _ _ => caught_iff (fun _ => behind_iff (fun _ => ptyRead_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => ptyMissed_iff) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => ptyUnder_iff) fun _ _ => gives_pure) (gives_pure))
/-- One turn of the loop (:346-372), for the last member of the list -/
def ptyWalkStep (top onerr follow : V) (l : List PtyTodo) : L (List PtyTodo ⊕ V) := optL l.getLast? (fun p => (optL p.2 (fun a => (do let _ ← fn "yield" [p.1, V.list a.1, V.list a.2] []; return .inl l.dropLast)) (do let r ← ptyOpen top onerr follow p.1 l.dropLast; return .inl r))) (return .inr .none)
def PtyWalkStep (top onerr follow : V) (w : World) (l : List PtyTodo) (s : S) (y : R (List PtyTodo ⊕ V)) : Prop := (∀ p, l.getLast? = some p → (∀ a, p.2 = some a → On (w.ask "yield" [p.1, V.list a.1, V.list a.2] s []) y fun _ s => y = (.ok (.inl l.dropLast), s)) ∧ (p.2 = none → Behind (PtyOpen top onerr follow p.1 l.dropLast w s) y fun r s => y = (.ok (.inl r), s))) ∧ (l.getLast? = none → y = (.ok (.inr .none), s))
theorem ptyWalkStep_iff {top onerr follow w l s y} : PtyWalkStep top onerr follow w l s y ↔ Gives (ptyWalkStep top onerr follow l) w s y := by
  unfold PtyWalkStep ptyWalkStep; exact optL_iff (fun _ => optL_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => ptyOpen_iff) fun _ _ => gives_pure)) (gives_pure)
/-- walk(top_down=True, on_error=None, follow_symlinks=False) (:343-372), run to its end -/
def ptyWalk (a : PtyWalkBy) : L V := do let t := dflt a.top (.bool true); let e := dflt a.onerr .none; let f := dflt a.follow (.bool false); if isObj t = true then fail badShape else do match ← tryL (α := V) (loop (ptyWalkStep t e f) [(a.self, none)] >>= fun v => return v) ["StopIteration"] with | .inl _e => (fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))) | .inr v => (return v)
def PtyWalk (a : PtyWalkBy) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.top (.bool true) t → ∀ e, Arg a.onerr .none e → ∀ f, Arg a.follow (.bool false) f → (isObj t = true → y = (.error badShape, s)) ∧ (¬(isObj t = true) → Caught (fun z' : R V => Behind (Runs (PtyWalkStep t e f w) [(a.self, none)] s) z' fun v s => z' = (.ok (v), s)) ["StopIteration"] y (fun _e s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) (fun v s => y = (.ok (v), s)))
theorem ptyWalk_iff {a w s y} : PtyWalk a w s y ↔ Gives (ptyWalk a) w s y := by
  unfold PtyWalk ptyWalk; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (gives_if (gives_raise) (caught_iff (fun _ => behind_iff (fun _ => gives_loop (At := PtyWalkStep _ _ _ w) (step := ptyWalkStep _ _ _) fun _ _ _ => ptyWalkStep_iff) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)))))
structure PtyCopyBy where
  self : V
  target : V
  kw : Names
/-- copy(target, **kwargs) (:381-387) -/
def ptyCopy (a : PtyCopyBy) : L V := do let _ ← fn "ensure_distinct_paths" [a.self, a.target] []; let _ ← me a.target "_copy_from" [a.self] a.kw; me a.target "joinpath" [] [] >>= fun r => return r
def PtyCopy (a : PtyCopyBy) (w : World) (s : S) (y : R V) : Prop := On (w.ask "ensure_distinct_paths" [a.self, a.target] s []) y fun _ s => MethK a.target "_copy_from" [a.self] a.kw w s y fun _ s => MethK a.target "joinpath" [] [] w s y fun r s => y = (.ok (r), s)
theorem ptyCopy_iff {a w s y} : PtyCopy a w s y ↔ Gives (ptyCopy a) w s y := by
  unfold PtyCopy ptyCopy; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- `a / b` -/
def ptyOverDiv (a b : V) : L V := do if (isObj a || isObj b) = true then fn "/" [a, b] [] >>= fun r => return r else fail (typeX (cs "unsupported operand type(s) for /: '" ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'")))))
def PtyOverDiv (a b : V) (w : World) (s : S) (y : R V) : Prop := ((isObj a || isObj b) = true → On (w.ask "/" [a, b] s []) y fun r s => y = (.ok (r), s)) ∧ (¬((isObj a || isObj b) = true) → y = (.error (typeX (cs "unsupported operand type(s) for /: '" ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'"))))), s))
theorem ptyOverDiv_iff {a b w s y} : PtyOverDiv a b w s y ↔ Gives (ptyOverDiv a b) w s y := by
  unfold PtyOverDiv ptyOverDiv; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_raise)
/-- copy_into(target_dir, **kwargs) (:389-396) -/
def ptyCopyInto (a : PtyCopyBy) : L V := do let n ← rd a.self "name"; let b ← lift (truthM n); if b = true then do let f ← rd a.self "copy"; let t ← ptyOverDiv a.target n; app f [t] a.kw >>= fun r => return r else do let t ← lift (repA a.self); fail (valueX (t ++ cs " has an empty name"))
def PtyCopyInto (a : PtyCopyBy) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "name" w s y fun n s => Truth n w s y fun b s => (b = true → ReadP a.self "copy" w s y fun f s => Behind (PtyOverDiv a.target n w s) y fun t s => Called f [t] a.kw w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → RepW w y .whole a.self s fun t s => y = (.error (valueX (t ++ cs " has an empty name")), s))
theorem ptyCopyInto_iff {a w s y} : PtyCopyInto a w s y ↔ Gives (ptyCopyInto a) w s y := by
  unfold PtyCopyInto ptyCopyInto; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => ptyOverDiv_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)

/-! ### _WritablePath -/
/-- write_bytes(data) (:431-438) -/
def ptyWriteB (a : V × V) : L V := do let m ← fn "memoryview" [a.2] []; let f ← fn "vfsopen" [a.1] [(cs "mode", st "wb")]; Cs.withV f (fun g => (me g "write" [m] [] >>= fun v => return v : L V)) >>= fun v => return v
def PtyWriteB (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "memoryview" [a.2] s []) y fun m s => On (w.ask "vfsopen" [a.1] s [(cs "mode", st "wb")]) y fun f s => Behind (fun z => Cs.WithV f (fun g s z' => MethK g "write" [m] [] w s z' fun v s => z' = (.ok (v), s)) w s z) y fun v s => y = (.ok (v), s)
theorem ptyWriteB_iff {a w s y} : PtyWriteB a w s y ↔ Gives (ptyWriteB a) w s y := by
  unfold PtyWriteB ptyWriteB; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure
structure PtyPutBy where
  self : V
  data : V
  encoding : Option V
  errors : Option V
  newline : Option V
  /-- The name of the class of data, when it is an object -/
  cls : T
/-- write_text(data, encoding=None, errors=None, newline=None) (:440-451) -/
def ptyWriteT (a : PtyPutBy) : L V := do let e := dflt a.encoding .none; let r := dflt a.errors .none; let n := dflt a.newline .none; let e ← fn "text_encoding" [e] []; if (strOf a.data).isSome = true then do let f ← fn "vfsopen" [a.self] [(cs "mode", st "w"), (cs "encoding", e), (cs "errors", r), (cs "newline", n)]; Cs.withV f (fun g => (me g "write" [a.data] [] >>= fun v => return v : L V)) >>= fun v => return v else fail (typeX (cs "data must be str, not " ++ typeBy (fun _ => a.cls) a.data))
def PtyWriteT (a : PtyPutBy) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.encoding .none e → ∀ r, Arg a.errors .none r → ∀ n, Arg a.newline .none n → On (w.ask "text_encoding" [e] s []) y fun e s => ((strOf a.data).isSome = true → On (w.ask "vfsopen" [a.self] s [(cs "mode", st "w"), (cs "encoding", e), (cs "errors", r), (cs "newline", n)]) y fun f s => Behind (fun z => Cs.WithV f (fun g s z' => MethK g "write" [a.data] [] w s z' fun v s => z' = (.ok (v), s)) w s z) y fun v s => y = (.ok (v), s)) ∧ (¬((strOf a.data).isSome = true) → y = (.error (typeX (cs "data must be str, not " ++ typeBy (fun _ => a.cls) a.data)), s))
theorem ptyWriteT_iff {a w s y} : PtyWriteT a w s y ↔ Gives (ptyWriteT a) w s y := by
  unfold PtyWriteT ptyWriteT; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure) (gives_raise))))
/-- `dst.symlink_to(vfspath(src.readlink()), src.info.is_dir())` -/
def ptyLink (src dst : V) : L V := do let f ← rd dst "symlink_to"; let l ← me src "readlink" [] []; let p ← fn "vfspath" [l] []; let i ← rd src "info"; let b ← me i "is_dir" [] []; let _ ← app f [p, b] []; return V.none
def PtyLink (src dst : V) (w : World) (s : S) (y : R V) : Prop := ReadP dst "symlink_to" w s y fun f s => MethK src "readlink" [] [] w s y fun l s => On (w.ask "vfspath" [l] s []) y fun p s => ReadP src "info" w s y fun i s => MethK i "is_dir" [] [] w s y fun b s => Called f [p, b] [] w s y fun _ s => y = (.ok (V.none), s)
theorem ptyLink_iff {src dst w s y} : PtyLink src dst w s y ↔ Gives (ptyLink src dst) w s y := by
  unfold PtyLink ptyLink; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- `not follow_symlinks and src.info.is_symlink()` -/
def ptyIsLink (follow src : V) : L Bool := do let b ← lift (truthM follow); if b = true then return false else do let i ← rd src "info"; askB i "is_symlink" [] [] >>= fun b => return b
def PtyIsLink (follow src : V) (w : World) (s : S) (y : R Bool) : Prop := Truth follow w s y fun b s => (b = true → y = (.ok (false), s)) ∧ (¬b = true → ReadP src "info" w s y fun i s => Behind (AskB i "is_symlink" [] [] w s) y fun b s => y = (.ok (b), s))
theorem ptyIsLink_iff {follow src w s y} : PtyIsLink follow src w s y ↔ Gives (ptyIsLink follow src) w s y := by
  unfold PtyIsLink ptyIsLink; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_pure)
/-- (:463-466) -/
def ptyTree (src dst : V) (l : PtyPairs) : L PtyPairs := do let c ← me src "iterdir" [] []; let _ ← me dst "mkdir" [] []; (forL c l fun r d => (do let f ← rd dst "joinpath"; let n ← rd d "name"; let q ← app f [n] []; return r ++ [(d, q)])) >>= fun r => return r
def PtyTree (src dst : V) (l : PtyPairs) (w : World) (s : S) (y : R PtyPairs) : Prop := MethK src "iterdir" [] [] w s y fun c s => MethK dst "mkdir" [] [] w s y fun _ s => For c l (fun r d s z' => ReadP dst "joinpath" w s z' fun f s => ReadP d "name" w s z' fun n s => Called f [n] [] w s z' fun q s => z' = (.ok (r ++ [(d, q)]), s)) w s y fun r s => y = (.ok (r), s)
theorem ptyTree_iff {src dst l w s y} : PtyTree src dst l w s y ↔ Gives (ptyTree src dst l) w s y := by
  unfold PtyTree ptyTree; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- (:468-471) -/
def ptyFile (src dst : V) : L V := do let _ ← fn "ensure_different_files" [src, dst] []; let f ← fn "vfsopen" [src, st "rb"] []; Cs.withV f (fun a => (do let g ← fn "vfsopen" [dst, st "wb"] []; Cs.withV g (fun b => (do let _ ← fn "copyfileobj" [a, b] []; return V.none : L V)) >>= fun v => return v : L V)) >>= fun v => return v
def PtyFile (src dst : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "ensure_different_files" [src, dst] s []) y fun _ s => On (w.ask "vfsopen" [src, st "rb"] s []) y fun f s => Behind (fun z => Cs.WithV f (fun a s z' => On (w.ask "vfsopen" [dst, st "wb"] s []) z' fun g s => Behind (fun z => Cs.WithV g (fun b s z' => On (w.ask "copyfileobj" [a, b] s []) z' fun _ s => z' = (.ok (V.none), s)) w s z) z' fun v s => z' = (.ok (v), s)) w s z) y fun v s => y = (.ok (v), s)
theorem ptyFile_iff {src dst w s y} : PtyFile src dst w s y ↔ Gives (ptyFile src dst) w s y := by
  unfold PtyFile ptyFile; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- One turn of the loop (:458-471), for the last pair -/
def ptyFrom (follow : V) (l : PtyPairs) : L (PtyPairs ⊕ V) := optL l.getLast? (fun p => (do let b ← ptyIsLink follow p.1; if b = true then do let _ ← ptyLink p.1 p.2; return .inl l.dropLast else do let i ← rd p.1 "info"; let b ← askB i "is_dir" [] []; if b = true then do let r ← ptyTree p.1 p.2 l.dropLast; return .inl r else do let _ ← ptyFile p.1 p.2; return .inl l.dropLast)) (return .inr .none)
def PtyFrom (follow : V) (w : World) (l : PtyPairs) (s : S) (y : R (PtyPairs ⊕ V)) : Prop := (∀ p, l.getLast? = some p → Behind (PtyIsLink follow p.1 w s) y fun b s => (b = true → Behind (PtyLink p.1 p.2 w s) y fun _ s => y = (.ok (.inl l.dropLast), s)) ∧ (¬b = true → ReadP p.1 "info" w s y fun i s => Behind (AskB i "is_dir" [] [] w s) y fun b s => (b = true → Behind (PtyTree p.1 p.2 l.dropLast w s) y fun r s => y = (.ok (.inl r), s)) ∧ (¬b = true → Behind (PtyFile p.1 p.2 w s) y fun _ s => y = (.ok (.inl l.dropLast), s)))) ∧ (l.getLast? = none → y = (.ok (.inr .none), s))
theorem ptyFrom_iff {follow w l s y} : PtyFrom follow w l s y ↔ Gives (ptyFrom follow l) w s y := by
  unfold PtyFrom ptyFrom; exact optL_iff (fun _ => behind_iff (fun _ => ptyIsLink_iff) fun _ _ => gives_if (behind_iff (fun _ => ptyLink_iff) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (behind_iff (fun _ => ptyTree_iff) fun _ _ => gives_pure) (behind_iff (fun _ => ptyFile_iff) fun _ _ => gives_pure))) (gives_pure)
/-- _copy_from(source, follow_symlinks=True) (:453-471) -/
def ptyCopyFrom (a : V × V × Option V) : L V := do let f := dflt a.2.2 (.bool true); loop (ptyFrom f) [(a.2.1, a.1)] >>= fun v => return v
def PtyCopyFrom (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2.2 (.bool true) f → Behind (Runs (PtyFrom f w) [(a.2.1, a.1)] s) y fun v s => y = (.ok (v), s)
theorem ptyCopyFrom_iff {a w s y} : PtyCopyFrom a w s y ↔ Gives (ptyCopyFrom a) w s y := by
  unfold PtyCopyFrom ptyCopyFrom; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => gives_loop (At := PtyFrom _ w) (step := ptyFrom _) fun _ _ _ => ptyFrom_iff) fun _ _ => gives_pure)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

