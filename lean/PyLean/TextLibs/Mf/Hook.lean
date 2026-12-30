import PyLean.TextLibs.Mf.Load

/-! Lib/modulefinder.py: _safe_import_hook and determine_parent, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf

open PyLean PyLean.CoreLibs.Cli PyLean.Binary64
open PyLean.TextLibs.Bd (T)

/-! ### _safe_import_hook (:371-395) -/
/-- What follows an exception e: `self.msg(2, t, str(e))` and `self._add_badmodule(n, caller)` -/
def badly (o : V) (t : String) (e : X) (n c : V) : M Unit := do tell o "msg" 2 t [.str e.text]; let _ ← meth o "_add_badmodule" [n, c]; return ()
def Badly {β : Type} (o : V) (t : String) (e : X) (n c : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Tell o "msg" 2 t [.str e.text] w s y fun s => Meth o "_add_badmodule" [n, c] w s y fun _ s => K s
theorem badly_iff {β : Type} {o t e n c w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Badly o t e n c w s y K ↔ y = Then (badly o t e n c w s) k := by
  unfold Badly badly; simp only [bind_run, then_then, pure_run, then_ok]; exact tell_iff fun _ => meth_iff fun _ _ => h _
/-- One name of fromlist -/
def safeOne (o n c l sub : V) : M Unit := do
  let full ← plusM "+" (← plusM "+" n (st ".")) sub
  if (← inM full (← readP o "badmodules")) = true then do let _ ← meth o "_add_badmodule" [full, c]; return ()
  else do
    let f ← readP o "import_hook"; let one ← newM 0 (V.list [sub])
    match ← tryE (callV f [n, c, one] [(cs "level", l)]) ["ImportError"] with
    | .inl e => badly o "ImportError:" e full c
    | .inr _ => return ()
def SafeOne (o n c l : V) (w : World) (y : R V) (sub : V) (s : S) (K : S → Prop) : Prop := PlusAt "+" n (.str (cs ".")) w s y fun v s => PlusAt "+" v sub w s y fun full s => ReadP o "badmodules" w s y fun d s => InAt full d w s y fun b s =>
  (b = true → Meth o "_add_badmodule" [full, c] w s y fun _ s => K s) ∧ (¬b = true → ReadP o "import_hook" w s y fun f s =>
    Attempt (fun r : R V => Called f [n, c, newV s 0 (V.list [sub])] [(cs "level", l)] w s r fun v s => r = (.ok v, s)) ["ImportError"] y (fun e s => Badly o "ImportError:" e full c w s y K) fun _ s => K s)
theorem safeOne_iff {o n c l w} {y : R V} (sub s K) (k : Unit → S → R V) (h : ∀ s, K s ↔ y = k () s) : SafeOne o n c l w y sub s K ↔ y = Then (safeOne o n c l sub w s) k := by
  unfold SafeOne safeOne; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, newM_run]
  exact plusAt_iff fun _ _ => plusAt_iff fun _ _ => readP_iff fun _ _ => in_iff fun _ _ => if_iff (meth_iff fun _ _ => h _) (readP_iff fun _ _ => by
    rw [tryE_run]; exact attempt_iff (fun _ => (called_iff fun _ _ => Iff.rfl).trans (by rw [then_pure])) (fun _ _ => badly_iff h) fun _ _ => h _)
structure SafeArgs where
  name : V
  caller : V
  fromlist : V
  level : Option V := none
/-- a is self and the arguments. -/
def safeHook (a : V × SafeArgs) : M V := do
  let o := a.1; let n := a.2.name; let c := a.2.caller; let l := dflt a.2.level (.int (-1))
  if (← inM n (← readP o "badmodules")) = true then do let _ ← meth o "_add_badmodule" [n, c]; return .none
  else match ← tryE (tryE (methK o "import_hook" [n, c] [(cs "level", l)]) ["ImportError"]) ["SyntaxError"] with
    | .inl e => do badly o "SyntaxError:" e n c; return .none
    | .inr (.inl e) => do badly o "ImportError:" e n c; return .none
    | .inr (.inr _) => if (← truthM a.2.fromlist) = true then do let m ← iterM a.2.fromlist; Ut.eachM (safeOne o n c l) m; return .none else return .none
def SafeHookAt (a : V × SafeArgs) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.2.level (.int (-1)) l →
  let o := a.1; let n := a.2.name; let c := a.2.caller; let End : S → Prop := fun s => y = (.ok .none, s)
  ReadP o "badmodules" w s y fun d s => InAt n d w s y fun b s => (b = true → Meth o "_add_badmodule" [n, c] w s y fun _ s => End s) ∧ (¬b = true →
    Attempt (fun r : R (X ⊕ V) => Attempt (fun r : R V => MethK o "import_hook" [n, c] [(cs "level", l)] w s r fun v s => r = (.ok v, s)) ["ImportError"] r (fun e s => r = (.ok (.inl e), s)) fun v s => r = (.ok (.inr v), s)) ["SyntaxError"] y
      (fun e s => Badly o "SyntaxError:" e n c w s y End) fun v s => (∀ e, v = .inl e → Badly o "ImportError:" e n c w s y End) ∧ (∀ u, v = .inr u → Truth a.2.fromlist w s y fun b s => (b = true → Iter a.2.fromlist w s y fun m s => Ut.Each (SafeOne o n c l w y) m s End) ∧ (¬b = true → End s)))
theorem safeHook_iff {a w s y} : SafeHookAt a w s y ↔ y = safeHook a w s := by
  unfold SafeHookAt safeHook; rw [arg_all]; dsimp only; simp only [bind_run, ite_run]
  refine readP_iff fun _ _ => in_iff fun _ _ => if_iff (meth_iff fun _ _ => Iff.rfl) ?_
  rw [tryE_run]
  refine attempt_iff (fun r => (attempt_iff (fun _ => (methK_iff fun _ _ => Iff.rfl).trans (by rw [then_pure])) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).trans (by rw [← then_pure (r := tryE _ _ w _), tryE_run])) (fun _ _ => ?_) fun v s => ?_
  · simp only [bind_run]; exact badly_iff fun _ => Iff.rfl
  · cases v with
    | inl e => refine Iff.trans ⟨fun g => g.1 e rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun _ q => by cases q⟩⟩ ?_; simp only [bind_run]; exact badly_iff fun _ => Iff.rfl
    | inr u =>
      refine Iff.trans ⟨fun g => g.2 u rfl, fun g => ⟨fun _ q => (by cases q), fun _ q => (by cases q; exact g)⟩⟩ ?_; simp only [bind_run, ite_run]
      exact truth_iff fun _ _ => if_iff (iter_iff fun _ _ => Ut.each_iff (fun v s K k h => safeOne_iff v s K k h) fun _ => Iff.rfl) Iff.rfl

/-! ### determine_parent (:183-216) -/
/-- What is before the last '.' -/
def upLast : T → Option T | [] => none | c :: r => match upLast r with | some h => some (c :: h) | none => if c = 46 then some [] else none
theorem upLast_none {t} : upLast t = none ↔ ¬(46 : Nat) ∈ t := by
  induction t with
  | nil => simp [upLast]
  | cons c r ih =>
    unfold upLast; cases q : upLast r with
    | some h => simp only [reduceCtorEq, false_iff]; exact fun n => n (List.mem_cons_of_mem _ (Classical.not_not.1 fun m => by rw [ih.2 m] at q; cases q))
    | none =>
      have m := ih.1 q
      by_cases e : c = 46
      · simp [e]
      · simp only [if_neg e, true_iff, List.mem_cons, not_or]; exact ⟨fun f => e f.symm, m⟩
theorem upLast_dot {h r : T} (n : ¬(46 : Nat) ∈ r) : upLast (h ++ 46 :: r) = some h := by
  induction h with
  | nil => simp only [List.nil_append, upLast, upLast_none.2 n, if_true]
  | cons c h ih => simp only [List.cons_append, upLast, ih]
theorem upLast_some {t h : T} (e : upLast t = some h) : ∃ r, t = h ++ 46 :: r ∧ ¬(46 : Nat) ∈ r := by
  induction t generalizing h with
  | nil => cases e
  | cons c r ih =>
    unfold upLast at e; cases q : upLast r with
    | some g => rw [q] at e; cases e; obtain ⟨u, a, b⟩ := ih q; exact ⟨u, by rw [a]; rfl, b⟩
    | none =>
      rw [q] at e; dsimp only at e; split at e
      · next f => cases e; exact ⟨r, by rw [f]; rfl, upLast_none.1 q⟩
      · cases e
/-- Without the last k parts of a dotted name; there have to be k points. -/
def cutParts : Nat → T → Option T | 0, t => some t | k + 1, t => match upLast t with | some h => cutParts k h | none => none
inductive CutParts : Nat → T → T → Prop
  | zero (t : T) : CutParts 0 t t
  | step (k : Nat) (h r u : T) : ¬(46 : Nat) ∈ r → CutParts k h u → CutParts (k + 1) (h ++ 46 :: r) u
theorem cutParts_iff {k t u} : CutParts k t u ↔ cutParts k t = some u := by
  constructor
  · intro h; induction h with
    | zero => rfl
    | step k h r u n _ ih => simp only [cutParts, upLast_dot n]; exact ih
  · induction k generalizing t with
    | zero => intro e; cases e; exact .zero _
    | succ k ih =>
      intro e; simp only [cutParts] at e; cases q : upLast t with
      | none => rw [q] at e; cases e
      | some h => rw [q] at e; obtain ⟨r, a, b⟩ := upLast_some q; rw [a]; exact .step k h r u b (ih e)
/-- `assert`; the text is empty. -/
def assertX : X := builtinX "AssertionError" [] []
def deepX : X := builtinX "ImportError" [] (cs "relative importpath too deep")
def noParent (o : V) : M V := do tell o "msgout" 4 "determine_parent -> None" []; return .none
def giveParent (o p : V) : M V := do tell o "msgout" 4 "determine_parent ->" [p]; return p
def ownParent (o c n : V) : M V := do let p ← itemGet (← readP o "modules") n; if p = c then giveParent o p else raise assertX
/-- b: the caller is a package; n is its name and i, not 0, the level. -/
def parentOf (o c n : V) (b : Bool) (i : Int) : M V :=
  if 1 ≤ i then
    (if (if b = true then i - 1 else i) = 0 then ownParent o c n else textOr n (fun t => match cutParts (if b = true then i - 1 else i).toNat t with
      | none => raise deepX
      | some u => do giveParent o (← itemGet (← readP o "modules") (.str u))) (if plain n = true then raise (noAttrOf n "count") else raise badShape))
  else if b = true then ownParent o c n
  else textOr n (fun t => match upLast t with
      | none => noParent o
      | some u => do let p ← itemGet (← readP o "modules") (.str u); if (← isName (← readP p "__name__") u) = true then giveParent o p else raise assertX)
    (if plain n = true then raise (typeX (cs "argument of type '" ++ (typeName n ++ cs "' is not a container or iterable"))) else raise badShape)
def sliceX : X := typeX (cs "slice indices must be integers or have an __index__ method")
def noGeX (l : V) : X := typeX (cs "'>=' not supported between instances of '" ++ (kindName l ++ cs "' and 'int'"))
/-- The same for a level that is a float x, not 0.0: it can be too deep, and no slice takes it. -/
def parentFlt (o c n : V) (b : Bool) (x : F64) : M V :=
  if F64.le d1 x = true then
    (if F64.eq (if b = true then F64.sub x d1 else x) d0 = true then ownParent o c n else textOr n (fun t =>
      if float_richcompare (if b = true then F64.sub x d1 else x) (.int (t.count 46)) .gt = some true then raise deepX else raise sliceX) (if plain n = true then raise (noAttrOf n "count") else raise badShape))
  else parentOf o c n b (-1)
/-- a is self, caller and level; a level that is an object, and a __name__ that is no text, None or number, are outside of the law. -/
def determineParent (a : V × V × Option V) : M V := do
  let l := dflt a.2.2 (.int (-1))
  tell a.1 "msgin" 4 "determine_parent" [a.2.1, l]
  if (← truthM a.2.1) = true then match numOf l with
    | none => (match fltOf l with
      | some x => if F64.eq x d0 = true then noParent a.1 else do let n ← readP a.2.1 "__name__"; let b ← truthM (← readP a.2.1 "__path__"); parentFlt a.1 a.2.1 n b x
      | none => if isObj l = true then raise badShape else do let _ ← readP a.2.1 "__name__"; raise (noGeX l))
    | some i => if i = 0 then noParent a.1 else do let n ← readP a.2.1 "__name__"; let b ← truthM (← readP a.2.1 "__path__"); parentOf a.1 a.2.1 n b i
  else noParent a.1
def NoParent (o : V) (w : World) (y : R V) (s : S) : Prop := Tell o "msgout" 4 "determine_parent -> None" [] w s y fun s => y = (.ok .none, s)
def GiveParent (o : V) (w : World) (y : R V) (p : V) (s : S) : Prop := Tell o "msgout" 4 "determine_parent ->" [p] w s y fun s => y = (.ok p, s)
def OwnParent (o c n : V) (w : World) (y : R V) (s : S) : Prop := ReadP o "modules" w s y fun d s => ItemGet d n w s y fun p s => (p = c → GiveParent o w y p s) ∧ (¬p = c → y = (.error (builtinX "AssertionError" [] []), s))
theorem noParent_iff {o w s y} : NoParent o w y s ↔ y = noParent o w s := by unfold NoParent noParent; rw [bind_run]; exact tell_iff fun _ => Iff.rfl
theorem giveParent_iff {o w s y p} : GiveParent o w y p s ↔ y = giveParent o p w s := by unfold GiveParent giveParent; rw [bind_run]; exact tell_iff fun _ => Iff.rfl
theorem ownParent_iff {o c n w s y} : OwnParent o c n w y s ↔ y = ownParent o c n w s := by unfold OwnParent ownParent; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => itemGet_iff fun _ _ => if_iff giveParent_iff Iff.rfl
/-- A name that is no text has no count(). -/
def Counted (n : V) (s : S) (y : R V) (K : T → Prop) : Prop := TextOr n K ((plain n = true → y = (.error (noAttrOf n "count"), s)) ∧ (¬plain n = true → y = (.error badShape, s)))
/-- A relative import from k packages up -/
def Upward (o c n : V) (k : Int) (w : World) (y : R V) (s : S) : Prop := (k = 0 → OwnParent o c n w y s) ∧ (¬k = 0 → Counted n s y fun t =>
  ((¬∃ u, CutParts k.toNat t u) → y = (.error (builtinX "ImportError" [] (cs "relative importpath too deep")), s)) ∧ ∀ u, CutParts k.toNat t u → ReadP o "modules" w s y fun d s => ItemGet d (.str u) w s y (GiveParent o w y))
/-- An import that is neither absolute nor relative: b says that the caller is a package. -/
def Implicit (o c n : V) (b : Bool) (w : World) (y : R V) (s : S) : Prop := (b = true → OwnParent o c n w y s) ∧ (¬b = true → TextOr n
  (fun t => (¬(46 : Nat) ∈ t → NoParent o w y s) ∧ ∀ u r, t = u ++ 46 :: r → ¬(46 : Nat) ∈ r → ReadP o "modules" w s y fun d s => ItemGet d (.str u) w s y fun p s => ReadP p "__name__" w s y fun m s => IsName m u w s y fun b s =>
    (b = true → GiveParent o w y p s) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] []), s)))
  ((plain n = true → y = (.error (typeX (cs "argument of type '" ++ (typeName n ++ cs "' is not a container or iterable"))), s)) ∧ (¬plain n = true → y = (.error badShape, s))))
def DetermineParentAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.2.2 (.int (-1)) l →
  let o := a.1; let c := a.2.1
  let Named : (V → Bool → S → Prop) → S → Prop := fun K s => ReadP c "__name__" w s y fun n s => ReadP c "__path__" w s y fun v s => Truth v w s y fun b s => K n b s
  Tell o "msgin" 4 "determine_parent" [c, l] w s y fun s => Truth c w s y fun b s => (b = true →
    (∀ i, numOf l = some i → (i = 0 → NoParent o w y s) ∧ (¬i = 0 → Named (fun n b s => (1 ≤ i → Upward o c n (if b = true then i - 1 else i) w y s) ∧ (¬1 ≤ i → Implicit o c n b w y s)) s)) ∧
    (numOf l = none → (∀ x, fltOf l = some x → (F64.eq x d0 = true → NoParent o w y s) ∧ (¬F64.eq x d0 = true → Named (fun n b s =>
        (F64.le d1 x = true → ∀ z, z = (if b = true then F64.sub x d1 else x) → (F64.eq z d0 = true → OwnParent o c n w y s) ∧ (¬F64.eq z d0 = true → Counted n s y fun t =>
          (float_richcompare z (.int (t.count 46)) .gt = some true → y = (.error (builtinX "ImportError" [] (cs "relative importpath too deep")), s)) ∧
          (¬float_richcompare z (.int (t.count 46)) .gt = some true → y = (.error (typeX (cs "slice indices must be integers or have an __index__ method")), s)))) ∧
        (¬F64.le d1 x = true → Implicit o c n b w y s)) s)) ∧
      (fltOf l = none → (isObj l = true → y = (.error badShape, s)) ∧ (¬isObj l = true → ReadP c "__name__" w s y fun _ s => y = (.error (typeX (cs "'>=' not supported between instances of '" ++ (kindName l ++ cs "' and 'int'"))), s))))) ∧
    (¬b = true → NoParent o w y s)
theorem implicit_iff {o c n b w y s} : Implicit o c n b w y s ↔ y = parentOf o c n b (-1) w s := by
  unfold Implicit parentOf; rw [if_neg (by decide), ite_run]
  refine if_iff ownParent_iff (textOr_iff (fun t => ?_) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl))
  cases q : upLast t with
  | none => exact Iff.trans ⟨fun g => g.1 (upLast_none.1 q), fun g => ⟨fun _ => g, fun u r e n => by rw [e, upLast_dot n] at q; cases q⟩⟩ noParent_iff
  | some u =>
    obtain ⟨r, e, n⟩ := upLast_some q
    refine Iff.trans ⟨fun g => g.2 u r e n, fun g => ⟨fun m => (by rw [upLast_none.2 m] at q; cases q), fun v r e n => (by rw [e, upLast_dot n] at q; cases q; exact g)⟩⟩ ?_
    dsimp only; simp only [bind_run, ite_run]
    exact readP_iff fun _ _ => itemGet_iff fun _ _ => readP_iff fun _ _ => isName_iff fun _ _ => if_iff giveParent_iff Iff.rfl
theorem upward_iff {o c n b i w y s} (h : 1 ≤ i) : Upward o c n (if b = true then i - 1 else i) w y s ↔ y = parentOf o c n b i w s := by
  unfold Upward Counted parentOf; rw [if_pos h, ite_run]
  refine if_iff ownParent_iff (textOr_iff (fun t => ?_) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl))
  cases q : cutParts (if b = true then i - 1 else i).toNat t with
  | none => exact ⟨fun g => g.1 fun ⟨u, h⟩ => (by rw [cutParts_iff.1 h] at q; cases q), fun g => ⟨fun _ => g, fun u h => by rw [cutParts_iff.1 h] at q; cases q⟩⟩
  | some u =>
    refine Iff.trans ⟨fun g => g.2 u (cutParts_iff.2 q), fun g => ⟨fun n => absurd ⟨u, cutParts_iff.2 q⟩ n, fun v h => (by rw [cutParts_iff.1 h] at q; cases q; exact g)⟩⟩ ?_
    dsimp only; simp only [bind_run]; exact readP_iff fun _ _ => itemGet_iff fun _ _ => giveParent_iff
theorem parentOf_neg {o c n b i} (h : ¬1 ≤ i) : parentOf o c n b i = parentOf o c n b (-1) := by unfold parentOf; rw [if_neg h, if_neg (show ¬(1 : Int) ≤ -1 by decide)]
theorem determineParent_iff {a w s y} : DetermineParentAt a w s y ↔ y = determineParent a w s := by
  unfold DetermineParentAt determineParent; rw [arg_all]; dsimp only; simp only [bind_run, ite_run]
  refine tell_iff fun _ => truth_iff fun _ s => if_iff ?_ noParent_iff
  cases numOf (dflt a.2.2 (.int (-1))) with
  | some i =>
    refine Iff.trans ⟨fun g => g.1 i rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ ?_
    dsimp only; simp only [bind_run, ite_run]
    refine if_iff noParent_iff (readP_iff fun n _ => readP_iff fun _ _ => truth_iff fun b s => ?_)
    by_cases h : 1 ≤ i
    · exact Iff.trans ⟨fun g => g.1 h, fun g => ⟨fun _ => g, fun n => absurd h n⟩⟩ (upward_iff h)
    · rw [parentOf_neg h]; exact Iff.trans ⟨fun g => g.2 h, fun g => ⟨fun n => absurd n h, fun _ => g⟩⟩ implicit_iff
  | none =>
    refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ ?_
    dsimp only
    cases fltOf (dflt a.2.2 (.int (-1))) with
    | none => refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ ?_; dsimp only; simp only [bind_run, ite_run]; exact if_iff Iff.rfl (readP_iff fun _ _ => Iff.rfl)
    | some x =>
      refine Iff.trans ⟨fun g => g.1 x rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ ?_
      dsimp only; simp only [bind_run, ite_run]
      refine if_iff noParent_iff (readP_iff fun n _ => readP_iff fun _ _ => truth_iff fun b s => ?_)
      unfold parentFlt Counted; rw [ite_run]
      refine if_iff (Iff.trans ⟨fun g => g _ rfl, fun g z e => by subst e; exact g⟩ ?_) implicit_iff
      rw [ite_run]; exact if_iff ownParent_iff (textOr_iff (fun t => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf
