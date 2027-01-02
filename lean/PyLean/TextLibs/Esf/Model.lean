import PyLean.TextLibs.Cpr.Model

/-! Lib/encodings/__init__.py, CPython 3.15.2: search_function(), the mirror with its law. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The two dicts of the module -/
def esfCache : V := cls "_cache"
def esfAliases : V := cls "_aliases"
/-- _unknown, the text that the lookup in the cache gives for a name that is not in it -/
def esfUnknown : V := st "--unknown--"
/-- `norm_encoding.replace('.', '_')` -/
def esfUnder (n : V) : L V := optL (hmaText n) (fun t => (return .str (t.map fun c => if c = 46 then 95 else c))) (me n "replace" [st ".", st "_"] [] >>= fun r => return r)
def EsfUnder (n : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText n) = some t → y = (.ok (.str (t.map fun c => if c = 46 then 95 else c)), s)) ∧ ((hmaText n) = none → MethK n "replace" [st ".", st "_"] [] w s y fun r s => y = (.ok (r), s))
theorem esfUnder_iff {n w s y} : EsfUnder n w s y ↔ Gives (esfUnder n) w s y := by
  unfold EsfUnder esfUnder; exact optL_iff (fun _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- `_aliases.get(norm_encoding) or _aliases.get(norm_encoding.replace('.', '_'))` (:83-84) -/
def esfAlias (n : V) : L V := do let a ← me esfAliases "get" [n] []; let b ← lift (truthM a); if b = true then return a else do let r ← esfUnder n; me esfAliases "get" [r] [] >>= fun a => return a
def EsfAlias (n : V) (w : World) (s : S) (y : R V) : Prop := MethK esfAliases "get" [n] [] w s y fun a s => Truth a w s y fun b s => (b = true → y = (.ok (a), s)) ∧ (¬b = true → Behind (EsfUnder n w s) y fun r s => MethK esfAliases "get" [r] [] w s y fun a s => y = (.ok (a), s))
theorem esfAlias_iff {n w s y} : EsfAlias n w s y ↔ Gives (esfAlias n) w s y := by
  unfold EsfAlias esfAlias; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => esfUnder_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- One turn of the loop over modnames (:91-105): the module that was imported, with its modname, or none, for which the loop goes on -/
def esfTurn (m : V) : L (Option (V × V)) := do let b ← lift (truthM m); if b = true then do let b ← lift (inM (st ".") m); if b = true then return none else do let n ← lift (plusM "+" (st "encodings.") m); match ← tryL (α := V) (fn "__import__" [n] [(cs "fromlist", listV [st "*"]), (cs "level", .int 0)] >>= fun x => return x) ["ImportError"] with | .inl _e => (return none) | .inr x => (return some (x, m)) else return none
def EsfTurn (m : V) (w : World) (s : S) (y : R (Option (V × V))) : Prop := Truth m w s y fun b s => (b = true → InAt (st ".") m w s y fun b s => (b = true → y = (.ok (none), s)) ∧ (¬b = true → PlusAt "+" (st "encodings.") m w s y fun n s => Caught (fun z' : R V => On (w.ask "__import__" [n] s [(cs "fromlist", listV [st "*"]), (cs "level", .int 0)]) z' fun x s => z' = (.ok (x), s)) ["ImportError"] y (fun _e s => y = (.ok (none), s)) (fun x s => y = (.ok (some (x, m)), s)))) ∧ (¬b = true → y = (.ok (none), s))
theorem esfTurn_iff {m w s y} : EsfTurn m w s y ↔ Gives (esfTurn m) w s y := by
  unfold EsfTurn esfTurn; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => in_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => plusAt_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure))) (gives_pure)
/-- mod and modname (:82-105) -/
def esfFind (e : V) : L (Option (V × V)) := do let n ← fn "normalize_encoding" [e] []; let a ← esfAlias n; forB (V.list (if a = .none then [n] else [a, n])) (fun x => (esfTurn x >>= fun r => return r)) >>= fun r => return r
def EsfFind (e : V) (w : World) (s : S) (y : R (Option (V × V))) : Prop := On (w.ask "normalize_encoding" [e] s []) y fun n s => Behind (EsfAlias n w s) y fun a s => ForB (V.list (if a = .none then [n] else [a, n])) (fun x s z' => Behind (EsfTurn x w s) z' fun r s => z' = (.ok (r), s)) w s y fun r s => y = (.ok (r), s)
theorem esfFind_iff {e w s y} : EsfFind e w s y ↔ Gives (esfFind e) w s y := by
  unfold EsfFind esfFind; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => esfAlias_iff) fun _ _ => forB_iff (fun _ _ _ => behind_iff (fun _ => esfTurn_iff) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- getregentry (:107-111): none stands for a mod of None, also for a module without this name -/
def esfReg (r : Option (V × V)) : L (Option V) := optL r (fun p => (tryA p.1 "getregentry" >>= fun g => return g)) (return none)
def EsfReg (r : Option (V × V)) (w : World) (s : S) (y : R (Option V)) : Prop := (∀ p, r = some p → Behind (TryA p.1 "getregentry" w s) y fun g s => y = (.ok (g), s)) ∧ (r = none → y = (.ok (none), s))
theorem esfReg_iff {r w s y} : EsfReg r w s y ↔ Gives (esfReg r) w s y := by
  unfold EsfReg esfReg; exact optL_iff (fun _ => behind_iff (fun _ => tryA_iff) fun _ _ => gives_pure) (gives_pure)
/-- :115-117 and :138-140 -/
def esfStore (e v : V) : L V := do let n ← lift (lenZ esfCache); if 500 ≤ n then do let _ ← me esfCache "clear" [] []; let _ ← lift (itemSet esfCache e v); return V.none else do let _ ← lift (itemSet esfCache e v); return V.none
def EsfStore (e v : V) (w : World) (s : S) (y : R V) : Prop := LenZ esfCache w s y fun n s => (500 ≤ n → MethK esfCache "clear" [] [] w s y fun _ s => ItemSet esfCache e v w s y fun s => y = (.ok (V.none), s)) ∧ (¬(500 ≤ n) → ItemSet esfCache e v w s y fun s => y = (.ok (V.none), s))
theorem esfStore_iff {e v w s y} : EsfStore e v w s y ↔ Gives (esfStore e v) w s y := by
  unfold EsfStore esfStore; exact step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure)
/-- `entry[i] is not None and not callable(entry[i])` -/
def esfSlot (e : V) (i : Nat) : L Bool := do let x ← lift (itemAt e i); if x = .none then return false else do let x ← lift (itemAt e i); let b ← hmaCallable x; return !b
def EsfSlot (e : V) (i : Nat) (w : World) (s : S) (y : R Bool) : Prop := ItemAt e i w s y fun x s => (x = .none → y = (.ok (false), s)) ∧ (¬x = .none → ItemAt e i w s y fun x s => Behind (HmaCallable x w s) y fun b s => y = (.ok (!b), s))
theorem esfSlot_iff {e i w s y} : EsfSlot e i w s y ↔ Gives (esfSlot e i) w s y := by
  unfold EsfSlot esfSlot; exact step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => itemAt_iff h) fun _ _ => behind_iff (fun _ => hmaCallable_iff) fun _ _ => gives_pure)
/-- `len(entry) > i and entry[i] is not None and not callable(entry[i])` -/
def esfLong (e : V) (i : Nat) : L Bool := do let n ← lift (lenZ e); if (i : Int) < n then esfSlot e i >>= fun b => return b else return false
def EsfLong (e : V) (i : Nat) (w : World) (s : S) (y : R Bool) : Prop := LenZ e w s y fun n s => ((i : Int) < n → Behind (EsfSlot e i w s) y fun b s => y = (.ok (b), s)) ∧ (¬((i : Int) < n) → y = (.ok (false), s))
theorem esfLong_iff {e i w s y} : EsfLong e i w s y ↔ Gives (esfLong e i) w s y := by
  unfold EsfLong esfLong; exact step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (behind_iff (fun _ => esfSlot_iff) fun _ _ => gives_pure) (gives_pure)
/-- The condition of :126-130 -/
def esfBad (e : V) : L Bool := do let x ← lift (itemAt e 0); let b ← hmaCallable x; if b = true then do let x ← lift (itemAt e 1); let b ← hmaCallable x; if b = true then do let b ← esfSlot e 2; if b = true then return true else do let b ← esfSlot e 3; if b = true then return true else do let b ← esfLong e 4; if b = true then return true else esfLong e 5 >>= fun b => return b else return true else return true
def EsfBad (e : V) (w : World) (s : S) (y : R Bool) : Prop := ItemAt e 0 w s y fun x s => Behind (HmaCallable x w s) y fun b s => (b = true → ItemAt e 1 w s y fun x s => Behind (HmaCallable x w s) y fun b s => (b = true → Behind (EsfSlot e 2 w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Behind (EsfSlot e 3 w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Behind (EsfLong e 4 w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Behind (EsfLong e 5 w s) y fun b s => y = (.ok (b), s))))) ∧ (¬b = true → y = (.ok (true), s))) ∧ (¬b = true → y = (.ok (true), s))
theorem esfBad_iff {e w s y} : EsfBad e w s y ↔ Gives (esfBad e) w s y := by
  unfold EsfBad esfBad; exact step_iff (fun _ h => itemAt_iff h) fun _ _ => behind_iff (fun _ => hmaCallable_iff) fun _ _ => gives_if (step_iff (fun _ h => itemAt_iff h) fun _ _ => behind_iff (fun _ => hmaCallable_iff) fun _ _ => gives_if (behind_iff (fun _ => esfSlot_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => esfSlot_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => esfLong_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => esfLong_iff) fun _ _ => gives_pure)))) (gives_pure)) (gives_pure)
/-- `raise CodecRegistryError(...)`, whose text names the module and its file; the text of the first is made before the second is read -/
def esfRefuse (a b : String) (m : V) : L V := do let n ← rd m "__name__"; let n ← lift (strA n); let f ← rd m "__file__"; let f ← lift (strA f); fail (builtinX "CodecRegistryError" ["LookupError", "SystemError"] (cs a ++ (n ++ (cs "\" (" ++ (f ++ cs b)))))
def EsfRefuse (a b : String) (m : V) (w : World) (s : S) (y : R V) : Prop := ReadP m "__name__" w s y fun n s => StrA n w s y fun n s => ReadP m "__file__" w s y fun f s => StrA f w s y fun f s => y = (.error (builtinX "CodecRegistryError" ["LookupError", "SystemError"] (cs a ++ (n ++ (cs "\" (" ++ (f ++ cs b))))), s)
theorem esfRefuse_iff {a b m w s y} : EsfRefuse a b m w s y ↔ Gives (esfRefuse a b m) w s y := by
  unfold EsfRefuse esfRefuse; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => gives_raise
/-- What stands behind the first dot of a text: t.split(".", 1)[1], and none when there is no dot -/
def esfTail (t : T) : Option T := if 46 ∈ t then some ((t.dropWhile (· ≠ 46)).drop 1) else none
/-- `len(entry)<7 or entry[6] is None` (:133) -/
def esfShort (e : V) : L Bool := do let n ← lift (lenZ e); if n < 7 then return true else do let x ← lift (itemAt e 6); return decide (x = .none)
def EsfShort (e : V) (w : World) (s : S) (y : R Bool) : Prop := LenZ e w s y fun n s => (n < 7 → y = (.ok (true), s)) ∧ (¬(n < 7) → ItemAt e 6 w s y fun x s => y = (.ok (decide (x = .none)), s))
theorem esfShort_iff {e w s y} : EsfShort e w s y ↔ Gives (esfShort e) w s y := by
  unfold EsfShort esfShort; exact step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure)
/-- `mod.__name__.split(".", 1)[1]`, where q is mod.__name__ -/
def esfLast (q : V) : L V := optL (hmaText q) (fun t => (optL (esfTail t) (fun r => (return .str r)) (fail (builtinX "IndexError" ["LookupError"] (cs "list index out of range"))))) (do let l ← me q "split" [st ".", .int 1] []; lift (itemAt l 1) >>= fun x => return x)
def EsfLast (q : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText q) = some t → (∀ r, (esfTail t) = some r → y = (.ok (.str r), s)) ∧ ((esfTail t) = none → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s))) ∧ ((hmaText q) = none → MethK q "split" [st ".", .int 1] [] w s y fun l s => ItemAt l 1 w s y fun x s => y = (.ok (x), s))
theorem esfLast_iff {q w s y} : EsfLast q w s y ↔ Gives (esfLast q) w s y := by
  unfold EsfLast esfLast; exact optL_iff (fun _ => optL_iff (fun _ => gives_pure) (gives_raise)) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure)
/-- entry (:133-134) -/
def esfNamed (m e : V) : L V := do let b ← esfShort e; if b = true then do let n ← lift (lenZ e); let q ← rd m "__name__"; let q ← esfLast q; lift (plusM "+=" e (V.list (List.replicate (6 - n).toNat V.none ++ [q]))) >>= fun e => return e else return e
def EsfNamed (m e : V) (w : World) (s : S) (y : R V) : Prop := Behind (EsfShort e w s) y fun b s => (b = true → LenZ e w s y fun n s => ReadP m "__name__" w s y fun q s => Behind (EsfLast q w s) y fun q s => PlusAt "+=" e (V.list (List.replicate (6 - n).toNat V.none ++ [q])) w s y fun e s => y = (.ok (e), s)) ∧ (¬b = true → y = (.ok (e), s))
theorem esfNamed_iff {m e w s y} : EsfNamed m e w s y ↔ Gives (esfNamed m e) w s y := by
  unfold EsfNamed esfNamed; exact behind_iff (fun _ => esfShort_iff) fun _ _ => gives_if (step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => esfLast_iff) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure) (gives_pure)
/-- The arguments that `*entry` gives -/
def esfSpread (e : V) : L (List V) := do if Cs.noStar e = true then fail (typeX (cs "Value after * must be an iterable, not " ++ kindName e)) else listL e >>= fun l => return l
def EsfSpread (e : V) (w : World) (s : S) (y : R (List V)) : Prop := (Cs.noStar e = true → y = (.error (typeX (cs "Value after * must be an iterable, not " ++ kindName e)), s)) ∧ (¬(Cs.noStar e = true) → ListOf e w s y fun l s => y = (.ok (l), s))
theorem esfSpread_iff {e w s y} : EsfSpread e w s y ↔ Gives (esfSpread e) w s y := by
  unfold EsfSpread esfSpread; exact gives_if (gives_raise) (listOf_iff fun _ _ => gives_pure)
/-- entry (:121-135) -/
def esfMade (m e : V) : L V := do let b ← askF "isinstance" [e, cls "codecs.CodecInfo"] []; if b = true then return e else do let n ← lift (lenZ e); if 4 ≤ n ∧ n ≤ 7 then do let b ← esfBad e; if b = true then esfRefuse "incompatible codecs in module \"" ")" m >>= fun r => return r else do let e ← esfNamed m e; let l ← esfSpread e; fn "codecs.CodecInfo" l [] >>= fun o => return o else esfRefuse "module \"" ") failed to register" m >>= fun r => return r
def EsfMade (m e : V) (w : World) (s : S) (y : R V) : Prop := Behind (AskF "isinstance" [e, cls "codecs.CodecInfo"] [] w s) y fun b s => (b = true → y = (.ok (e), s)) ∧ (¬b = true → LenZ e w s y fun n s => (4 ≤ n ∧ n ≤ 7 → Behind (EsfBad e w s) y fun b s => (b = true → Behind (EsfRefuse "incompatible codecs in module \"" ")" m w s) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → Behind (EsfNamed m e w s) y fun e s => Behind (EsfSpread e w s) y fun l s => On (w.ask "codecs.CodecInfo" l s []) y fun o s => y = (.ok (o), s))) ∧ (¬(4 ≤ n ∧ n ≤ 7) → Behind (EsfRefuse "module \"" ") failed to register" m w s) y fun r s => y = (.ok (r), s)))
theorem esfMade_iff {m e w s y} : EsfMade m e w s y ↔ Gives (esfMade m e) w s y := by
  unfold EsfMade esfMade; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (behind_iff (fun _ => esfBad_iff) fun _ _ => gives_if (behind_iff (fun _ => esfRefuse_iff) fun _ _ => gives_pure) (behind_iff (fun _ => esfNamed_iff) fun _ _ => behind_iff (fun _ => esfSpread_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)) (behind_iff (fun _ => esfRefuse_iff) fun _ _ => gives_pure))
/-- One turn of :149-151 -/
def esfAliasOne (n x : V) : L Unit := do let b ← lift (inM x esfAliases); if b = true then return () else do let _ ← lift (itemSet esfAliases x n); return ()
def EsfAliasOne (n x : V) (w : World) (s : S) (y : R Unit) : Prop := InAt x esfAliases w s y fun b s => (b = true → y = (.ok (()), s)) ∧ (¬b = true → ItemSet esfAliases x n w s y fun s => y = (.ok (()), s))
theorem esfAliasOne_iff {n x w s y} : EsfAliasOne n x w s y ↔ Gives (esfAliasOne n x) w s y := by
  unfold EsfAliasOne esfAliasOne; exact step_iff (fun _ h => in_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure)
/-- :144-151, where n is modname -/
def esfMore (m n : V) : L V := do match ← tryL (α := V) (me m "getaliases" [] [] >>= fun l => return l) ["AttributeError"] with | .inl _e => (return V.none) | .inr l => (do let _ ← forL l () fun _ x => (do let _ ← esfAliasOne n x; return () : L Unit); return V.none)
def EsfMore (m n : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK m "getaliases" [] [] w s z' fun l s => z' = (.ok (l), s)) ["AttributeError"] y (fun _e s => y = (.ok (V.none), s)) (fun l s => For l () (fun _ x s z' => Behind (EsfAliasOne n x w s) z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (V.none), s))
theorem esfMore_iff {m n w s y} : EsfMore m n w s y ↔ Gives (esfMore m n) w s y := by
  unfold EsfMore esfMore; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => esfAliasOne_iff) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- search_function(encoding) (:68-154) -/
def esfSearch (e : V) : L V := do let c ← me esfCache "get" [e, esfUnknown] []; if c = esfUnknown then do let r ← esfFind e; let g ← esfReg r; optL (r.bind fun p => g.map fun g => (p, g)) (fun p => (do let x ← app p.2 [] []; let x ← esfMade p.1.1 x; let _ ← esfStore e x; let _ ← esfMore p.1.1 p.1.2; return x)) (do let _ ← esfStore e .none; return V.none) else return c
def EsfSearch (e : V) (w : World) (s : S) (y : R V) : Prop := MethK esfCache "get" [e, esfUnknown] [] w s y fun c s => (c = esfUnknown → Behind (EsfFind e w s) y fun r s => Behind (EsfReg r w s) y fun g s => (∀ p, (r.bind fun p => g.map fun g => (p, g)) = some p → Called p.2 [] [] w s y fun x s => Behind (EsfMade p.1.1 x w s) y fun x s => Behind (EsfStore e x w s) y fun _ s => Behind (EsfMore p.1.1 p.1.2 w s) y fun _ s => y = (.ok (x), s)) ∧ ((r.bind fun p => g.map fun g => (p, g)) = none → Behind (EsfStore e .none w s) y fun _ s => y = (.ok (V.none), s))) ∧ (¬c = esfUnknown → y = (.ok (c), s))
theorem esfSearch_iff {e w s y} : EsfSearch e w s y ↔ Gives (esfSearch e) w s y := by
  unfold EsfSearch esfSearch; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (behind_iff (fun _ => esfFind_iff) fun _ _ => behind_iff (fun _ => esfReg_iff) fun _ _ => optL_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => esfMade_iff) fun _ _ => behind_iff (fun _ => esfStore_iff) fun _ _ => behind_iff (fun _ => esfMore_iff) fun _ _ => gives_pure) (behind_iff (fun _ => esfStore_iff) fun _ _ => gives_pure)) (gives_pure)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

