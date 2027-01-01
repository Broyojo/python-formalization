import PyLean.TextLibs.Dbm.Dumb

/-! Lib/dbm/sqlite3.py, CPython 3.15.2: the database that is a table of SQLite, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- `dbm.sqlite3.error`, a class of its own under OSError -/
def dmsX (t : T) : X := builtinX "error" ["OSError"] t
def dmsTable : String := "\n  CREATE TABLE IF NOT EXISTS Dict (\n    key BLOB UNIQUE NOT NULL,\n    value BLOB NOT NULL\n  )\n"
def dmsSize : String := "SELECT COUNT (key) FROM Dict"
def dmsLook : String := "SELECT value FROM Dict WHERE key = CAST(? AS BLOB)"
def dmsStore : String := "REPLACE INTO Dict (key, value) VALUES (CAST(? AS BLOB), CAST(? AS BLOB))"
def dmsDrop : String := "DELETE FROM Dict WHERE key = CAST(? AS BLOB)"
def dmsAll : String := "SELECT key FROM Dict"

/-! ### `while "//" in uri: uri = uri.replace("//", "/")`; 47 is a slash. -/
/-- `t.replace("//", "/")`, from the left, each pair once -/
def dmsPairs : T → T
  | [] => []
  | [c] => [c]
  | c :: d :: r => if c = 47 ∧ d = 47 then 47 :: dmsPairs r else c :: dmsPairs (d :: r)
/-- `"//" in t` -/
def dmsTwo : T → Bool
  | [] => false
  | [_] => false
  | c :: d :: r => decide (c = 47 ∧ d = 47) || dmsTwo (d :: r)
def dmsOnce : Nat → T → T | 0, t => t | n + 1, t => if dmsTwo t = true then dmsOnce n (dmsPairs t) else t
/-- Each run of slashes is one slash. -/
def dmsRuns : T → T
  | [] => []
  | [c] => [c]
  | c :: d :: r => if c = 47 ∧ d = 47 then dmsRuns (d :: r) else c :: dmsRuns (d :: r)
theorem dmsRuns_both (t : T) : dmsRuns (dmsPairs t) = dmsRuns t ∧ ∀ c, dmsRuns (c :: dmsPairs t) = dmsRuns (c :: t) := by
  induction t using dmsPairs.induct with
  | case1 => exact ⟨rfl, fun _ => rfl⟩
  | case2 c => exact ⟨rfl, fun _ => rfl⟩
  | case3 c d r h ih =>
    obtain ⟨rfl, rfl⟩ := h
    have e : dmsPairs (47 :: 47 :: r) = 47 :: dmsPairs r := by simp [dmsPairs]
    rw [e]
    have k : dmsRuns (47 :: dmsPairs r) = dmsRuns (47 :: 47 :: r) := by rw [ih.2 47]; conv => rhs; unfold dmsRuns
                                                                        simp
    refine ⟨k, fun c => ?_⟩
    by_cases g : c = 47
    · subst g; have a : ∀ l, dmsRuns (47 :: 47 :: l) = dmsRuns (47 :: l) := fun l => by conv => lhs; unfold dmsRuns
                                                                                        simp
      rw [a, k, a (47 :: r)]
    · have a : ∀ l, dmsRuns (c :: 47 :: l) = c :: dmsRuns (47 :: l) := fun l => by conv => lhs; unfold dmsRuns
                                                                                   simp [g]
      rw [a, k, a]
  | case4 c d r h ih =>
    have e : dmsPairs (c :: d :: r) = c :: dmsPairs (d :: r) := by conv => lhs; unfold dmsPairs
                                                                   simp [h]
    rw [e]
    refine ⟨ih.2 c, fun b => ?_⟩
    have a : ∀ l, dmsRuns (b :: c :: l) = if b = 47 ∧ c = 47 then dmsRuns (c :: l) else b :: dmsRuns (c :: l) := fun l => by conv => lhs; unfold dmsRuns
    rw [a, a, ih.2 c]
theorem dmsRuns_none (t : T) (h : ¬dmsTwo t = true) : dmsRuns t = t := by
  induction t using dmsTwo.induct with
  | case1 => rfl
  | case2 c => rfl
  | case3 c d r ih =>
    unfold dmsTwo at h; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
    unfold dmsRuns; rw [if_neg h.1, ih h.2]
theorem dmsPairs_short (t : T) : (dmsPairs t).length ≤ t.length ∧ (dmsTwo t = true → (dmsPairs t).length < t.length) := by
  induction t using dmsPairs.induct with
  | case1 => exact ⟨Nat.le_refl _, fun h => by cases h⟩
  | case2 c => exact ⟨Nat.le_refl _, fun h => by cases h⟩
  | case3 c d r h ih =>
    have e : dmsPairs (c :: d :: r) = 47 :: dmsPairs r := by conv => lhs; unfold dmsPairs
                                                             simp [h]
    rw [e]; simp only [List.length_cons]; omega
  | case4 c d r h ih =>
    have e : dmsPairs (c :: d :: r) = c :: dmsPairs (d :: r) := by conv => lhs; unfold dmsPairs
                                                                   simp [h]
    rw [e]; simp only [List.length_cons] at ih ⊢
    refine ⟨by omega, fun g => ?_⟩
    unfold dmsTwo at g; simp only [h, decide_false, Bool.false_or] at g
    have := ih.2 g; omega
theorem dmsOnce_runs : ∀ n t, t.length ≤ n → dmsOnce n t = dmsRuns t
  | 0, t, h => by cases t with | nil => rfl | cons _ _ => simp at h
  | n + 1, t, h => by
    unfold dmsOnce; by_cases g : dmsTwo t = true
    · rw [if_pos g, dmsOnce_runs n _ (by have := (dmsPairs_short t).2 g; omega)]; exact (dmsRuns_both t).1
    · rw [if_neg g]; exact (dmsRuns_none t g).symm
/-- The text after the loop -/
def dmsLess (t : T) : T := dmsOnce t.length t
def DmsLess (t r : T) : Prop := r = dmsRuns t
theorem dmsLess_iff {t r} : DmsLess t r ↔ r = dmsLess t := by unfold DmsLess dmsLess; rw [dmsOnce_runs _ _ (Nat.le_refl _)]

/-- _normalize_uri(path) (:29-34) -/
def dmsUri (p : V) : L V := do let p ← fn "Path" [p] []; let a ← me p "absolute" [] []; let u ← me a "as_uri" [] []; optL (strOf u) (fun t => (do let r := dmsLess t; return .str r)) (fail badShape)
def DmsUri (p : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Path" [p] s []) y fun p s => MethK p "absolute" [] [] w s y fun a s => MethK a "as_uri" [] [] w s y fun u s => (∀ t, (strOf u) = some t → ∀ r, DmsLess t r → y = (.ok (.str r), s)) ∧ ((strOf u) = none → y = (.error badShape, s))
theorem dmsUri_iff {p w s y} : DmsUri p w s y ↔ Gives (dmsUri p) w s y := by
  unfold DmsUri dmsUri; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => optL_iff (fun _ => (one_iff fun _ => dmsLess_iff).trans (gives_pure)) (gives_raise)
/-- `raise error(str(exc))` -/
def dmsFail (e : X) : L V := fail (dmsX e.text)
def DmsFail (e : X) (_ : World) (s : S) (y : R V) : Prop := y = (.error (dmsX e.text), s)
theorem dmsFail_iff {e w s y} : DmsFail e w s y ↔ Gives (dmsFail e) w s y := by
  unfold DmsFail dmsFail; exact gives_raise
/-- `with suppress(sqlite3.OperationalError): self._cx.execute("PRAGMA journal_mode = wal")` -/
def dmsWal (o : V) : L V := do match ← tryL (α := V) (do let c ← rd o "_cx"; let _ ← me c "execute" [st "PRAGMA journal_mode = wal"] []; return V.none) ["OperationalError"] with | .inl _e => (return V.none) | .inr _v => (return V.none)
def DmsWal (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_cx" w s z' fun c s => MethK c "execute" [st "PRAGMA journal_mode = wal"] [] w s z' fun _ s => z' = (.ok (V.none), s)) ["OperationalError"] y (fun _e s => y = (.ok (V.none), s)) (fun _v s => y = (.ok (V.none), s))
theorem dmsWal_iff {o w s y} : DmsWal o w s y ↔ Gives (dmsWal o) w s y := by
  unfold DmsWal dmsWal; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- The connection, in the mode m (:61-78) -/
def dmsConnect (o p : V) (m : String) : L V := do let u ← fn "_normalize_uri" [p] []; let t ← lift (fmtA u); match ← tryL (α := V) (do let c ← fn "sqlite3.connect" [.str (t ++ (cs "?mode=" ++ (cs m ++ cs (if m = "ro" then "&immutable=1" else ""))))] [(cs "autocommit", .bool true), (cs "uri", .bool true)]; let _ ← sets o "_cx" c; return V.none) ["Error"] with | .inl e => (dmsFail e) | .inr _v => (do if m = "ro" then return V.none else do let _ ← dmsWal o; if m = "rwc" then do let _ ← me o "_execute" [st dmsTable] []; return V.none else return V.none)
def DmsConnect (o p : V) (m : String) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_normalize_uri" [p] s []) y fun u s => FmtA u w s y fun t s => Caught (fun z' : R V => On (w.ask "sqlite3.connect" [.str (t ++ (cs "?mode=" ++ (cs m ++ cs (if m = "ro" then "&immutable=1" else ""))))] s [(cs "autocommit", .bool true), (cs "uri", .bool true)]) z' fun c s => Put o "_cx" c w s z' fun s => z' = (.ok (V.none), s)) ["Error"] y (fun e s => DmsFail e w s y) (fun _v s => (m = "ro" → y = (.ok (V.none), s)) ∧ (¬(m = "ro") → Behind (DmsWal o w s) y fun _ s => (m = "rwc" → MethK o "_execute" [st dmsTable] [] w s y fun _ s => y = (.ok (V.none), s)) ∧ (¬(m = "rwc") → y = (.ok (V.none), s))))
theorem dmsConnect_iff {o p m w s y} : DmsConnect o p m w s y ↔ Gives (dmsConnect o p m) w s y := by
  unfold DmsConnect dmsConnect; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (fun _ _ => dmsFail_iff) (fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => dmsWal_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)))
structure DmsMakeBy where
  self : V
  path : V
  flag : V
  mode : V
/-- `case "t":` -/
def dmsIs (v : V) (t : String) : L Bool := do let b ← lift (eqZ v (st t)); lift (truthM b) >>= fun b => return b
def DmsIs (v : V) (t : String) (w : World) (s : S) (y : R Bool) : Prop := EqZ w y v (st t) s fun b s => Truth b w s y fun b s => y = (.ok (b), s)
theorem dmsIs_iff {v t w s y} : DmsIs v t w s y ↔ Gives (dmsIs v t) w s y := by
  unfold DmsIs dmsIs; exact step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- The match statement (:44-58), and what follows it -/
def dmsPick (a : DmsMakeBy) (p : V) : L V := do let r ← dmsIs a.flag "r"; if r = true then dmsConnect a.self p "ro" else do let r ← dmsIs a.flag "w"; if r = true then dmsConnect a.self p "rw" else do let r ← dmsIs a.flag "c"; if r = true then do let q ← fn "Path" [p] []; let _ ← me q "touch" [] [(cs "mode", a.mode), (cs "exist_ok", .bool true)]; dmsConnect a.self p "rwc" else do let r ← dmsIs a.flag "n"; if r = true then do let q ← fn "Path" [p] []; let _ ← me q "unlink" [] [(cs "missing_ok", .bool true)]; let q ← fn "Path" [p] []; let _ ← me q "touch" [] [(cs "mode", a.mode)]; dmsConnect a.self p "rwc" else do let r ← lift (repA a.flag); fail (valueX (cs "Flag must be one of 'r', 'w', 'c', or 'n', not " ++ r))
def DmsPick (a : DmsMakeBy) (p : V) (w : World) (s : S) (y : R V) : Prop := Behind (DmsIs a.flag "r" w s) y fun r s => (r = true → DmsConnect a.self p "ro" w s y) ∧ (¬r = true → Behind (DmsIs a.flag "w" w s) y fun r s => (r = true → DmsConnect a.self p "rw" w s y) ∧ (¬r = true → Behind (DmsIs a.flag "c" w s) y fun r s => (r = true → On (w.ask "Path" [p] s []) y fun q s => MethK q "touch" [] [(cs "mode", a.mode), (cs "exist_ok", .bool true)] w s y fun _ s => DmsConnect a.self p "rwc" w s y) ∧ (¬r = true → Behind (DmsIs a.flag "n" w s) y fun r s => (r = true → On (w.ask "Path" [p] s []) y fun q s => MethK q "unlink" [] [(cs "missing_ok", .bool true)] w s y fun _ s => On (w.ask "Path" [p] s []) y fun q s => MethK q "touch" [] [(cs "mode", a.mode)] w s y fun _ s => DmsConnect a.self p "rwc" w s y) ∧ (¬r = true → RepW w y .whole a.flag s fun r s => y = (.error (valueX (cs "Flag must be one of 'r', 'w', 'c', or 'n', not " ++ r)), s)))))
theorem dmsPick_iff {a p w s y} : DmsPick a p w s y ↔ Gives (dmsPick a p) w s y := by
  unfold DmsPick dmsPick; exact behind_iff (fun _ => dmsIs_iff) fun _ _ => gives_if (dmsConnect_iff) (behind_iff (fun _ => dmsIs_iff) fun _ _ => gives_if (dmsConnect_iff) (behind_iff (fun _ => dmsIs_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => dmsConnect_iff) (behind_iff (fun _ => dmsIs_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => dmsConnect_iff) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise))))
/-- __init__(path, /, *, flag, mode) (:39-78) -/
def dmsMake (a : DmsMakeBy) : L V := do let b ← askF "hasattr" [a.self, st "_cx"] []; if b = true then fail (dmsX (cs "DBM object does not support reinitialization")) else do let p ← fn "os.fsdecode" [a.path] []; dmsPick a p
def DmsMake (a : DmsMakeBy) (w : World) (s : S) (y : R V) : Prop := Behind (AskF "hasattr" [a.self, st "_cx"] [] w s) y fun b s => (b = true → y = (.error (dmsX (cs "DBM object does not support reinitialization")), s)) ∧ (¬b = true → On (w.ask "os.fsdecode" [a.path] s []) y fun p s => DmsPick a p w s y)
theorem dmsMake_iff {a w s y} : DmsMake a w s y ↔ Gives (dmsMake a) w s y := by
  unfold DmsMake dmsMake; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => on_iff h) fun _ _ => dmsPick_iff)
structure DmsExecBy where
  self : V
  args : List V
  kw : Names
/-- _execute(*args, **kwargs) (:80-86) -/
def dmsExec (a : DmsExecBy) : L V := do let c ← rd a.self "_cx"; let b ← lift (truthM c); if b = true then do match ← tryL (α := V) (do let c ← rd a.self "_cx"; let r ← me c "execute" a.args a.kw; fn "closing" [r] [] >>= fun v => return v) ["Error"] with | .inl e => (dmsFail e) | .inr v => (return v) else fail (dmsX (cs "DBM object has already been closed"))
def DmsExec (a : DmsExecBy) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "_cx" w s y fun c s => Truth c w s y fun b s => (b = true → Caught (fun z' : R V => ReadP a.self "_cx" w s z' fun c s => MethK c "execute" a.args a.kw w s z' fun r s => On (w.ask "closing" [r] s []) z' fun v s => z' = (.ok (v), s)) ["Error"] y (fun e s => DmsFail e w s y) (fun v s => y = (.ok (v), s))) ∧ (¬b = true → y = (.error (dmsX (cs "DBM object has already been closed")), s))
theorem dmsExec_iff {a w s y} : DmsExec a w s y ↔ Gives (dmsExec a) w s y := by
  unfold DmsExec dmsExec; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => dmsFail_iff) (fun _ _ => gives_pure)) (gives_raise)
/-- __len__() (:88-91) -/
def dmsLen (o : V) : L V := do let x ← me o "_execute" [st dmsSize] []; let r ← Cs.withV x (fun c => (me c "fetchone" [] [] >>= fun r => return r : L V)); lift (itemAt r 0) >>= fun v => return v
def DmsLen (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_execute" [st dmsSize] [] w s y fun x s => Behind (fun z => Cs.WithV x (fun c s z' => MethK c "fetchone" [] [] w s z' fun r s => z' = (.ok (r), s)) w s z) y fun r s => ItemAt r 0 w s y fun v s => y = (.ok (v), s)
theorem dmsLen_iff {o w s y} : DmsLen o w s y ↔ Gives (dmsLen o) w s y := by
  unfold DmsLen dmsLen; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure
/-- `raise KeyError(key)` -/
def dmsLacks (k : V) : L V := do let r ← lift (repA k); fail (builtinX "KeyError" ["LookupError"] r)
def DmsLacks (k : V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole k s fun r s => y = (.error (builtinX "KeyError" ["LookupError"] r), s)
theorem dmsLacks_iff {k w s y} : DmsLacks k w s y ↔ Gives (dmsLacks k) w s y := by
  unfold DmsLacks dmsLacks; exact step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise
/-- __getitem__(key) (:93-98) -/
def dmsGet (a : V × V) : L V := do let x ← me a.1 "_execute" [st dmsLook, V.list [a.2]] []; let r ← Cs.withV x (fun c => (me c "fetchone" [] [] >>= fun r => return r : L V)); let b ← lift (truthM r); if b = true then lift (itemAt r 0) >>= fun v => return v else dmsLacks a.2
def DmsGet (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_execute" [st dmsLook, V.list [a.2]] [] w s y fun x s => Behind (fun z => Cs.WithV x (fun c s z' => MethK c "fetchone" [] [] w s z' fun r s => z' = (.ok (r), s)) w s z) y fun r s => Truth r w s y fun b s => (b = true → ItemAt r 0 w s y fun v s => y = (.ok (v), s)) ∧ (¬b = true → DmsLacks a.2 w s y)
theorem dmsGet_iff {a w s y} : DmsGet a w s y ↔ Gives (dmsGet a) w s y := by
  unfold DmsGet dmsGet; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure) (dmsLacks_iff)
/-- __setitem__(key, value) (:100-101) -/
def dmsSet (a : V × V × V) : L V := do let _ ← me a.1 "_execute" [st dmsStore, V.list [a.2.1, a.2.2]] []; return V.none
def DmsSet (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_execute" [st dmsStore, V.list [a.2.1, a.2.2]] [] w s y fun _ s => y = (.ok (V.none), s)
theorem dmsSet_iff {a w s y} : DmsSet a w s y ↔ Gives (dmsSet a) w s y := by
  unfold DmsSet dmsSet; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- __delitem__(key) (:103-106) -/
def dmsDel (a : V × V) : L V := do let x ← me a.1 "_execute" [st dmsDrop, V.list [a.2]] []; let _v ← Cs.withV x (fun c => (do let n ← rd c "rowcount"; let b ← lift (truthM n); if b = true then return V.none else dmsLacks a.2 : L V)); return V.none
def DmsDel (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_execute" [st dmsDrop, V.list [a.2]] [] w s y fun x s => Behind (fun z => Cs.WithV x (fun c s z' => ReadP c "rowcount" w s z' fun n s => Truth n w s z' fun b s => (b = true → z' = (.ok (V.none), s)) ∧ (¬b = true → DmsLacks a.2 w s z')) w s z) y fun _v s => y = (.ok (V.none), s)
theorem dmsDel_iff {a w s y} : DmsDel a w s y ↔ Gives (dmsDel a) w s y := by
  unfold DmsDel dmsDel; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (dmsLacks_iff)) fun _ _ => gives_pure
/-- The body of __iter__() (:109-114); "yield" is a yield: whoever runs the generator does what he wants there, and may throw an exception into it. -/
def dmsRows (o : V) : L V := do match ← tryL (α := V) (do let x ← me o "_execute" [st dmsAll] []; let _v ← Cs.withV x (fun c => (do let _ ← forL c () fun _ r => (do let v ← lift (itemAt r 0); let _ ← fn "yield" [v] []; return () : L Unit); return V.none : L V)); return V.none) ["Error"] with | .inl e => (dmsFail e) | .inr _v => (return V.none)
def DmsRows (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK o "_execute" [st dmsAll] [] w s z' fun x s => Behind (fun z => Cs.WithV x (fun c s z' => For c () (fun _ r s z' => ItemAt r 0 w s z' fun v s => On (w.ask "yield" [v] s []) z' fun _ s => z' = (.ok (()), s)) w s z' fun _ s => z' = (.ok (V.none), s)) w s z) z' fun _v s => z' = (.ok (V.none), s)) ["Error"] y (fun e s => DmsFail e w s y) (fun _v s => y = (.ok (V.none), s))
theorem dmsRows_iff {o w s y} : DmsRows o w s y ↔ Gives (dmsRows o) w s y := by
  unfold DmsRows dmsRows; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) fun _ _ => gives_pure) (fun _ _ => dmsFail_iff) (fun _ _ => gives_pure)
/-- __iter__() (:108-114), run to its end: a StopIteration does not come out of a generator. -/
def dmsIter (o : V) : L V := do match ← tryL (α := V) (dmsRows o >>= fun v => return v) ["StopIteration"] with | .inl _e => (fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))) | .inr v => (return v)
def DmsIter (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (DmsRows o w s) z' fun v s => z' = (.ok (v), s)) ["StopIteration"] y (fun _e s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) (fun v s => y = (.ok (v), s))
theorem dmsIter_iff {o w s y} : DmsIter o w s y ↔ Gives (dmsIter o) w s y := by
  unfold DmsIter dmsIter; exact caught_iff (fun _ => behind_iff (fun _ => dmsRows_iff) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- close() (:116-119) -/
def dmsClose (o : V) : L V := do let c ← rd o "_cx"; let b ← lift (truthM c); if b = true then do let c ← rd o "_cx"; let _ ← me c "close" [] []; let _ ← sets o "_cx" .none; return V.none else return V.none
def DmsClose (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_cx" w s y fun c s => Truth c w s y fun b s => (b = true → ReadP o "_cx" w s y fun c s => MethK c "close" [] [] w s y fun _ s => Put o "_cx" .none w s y fun s => y = (.ok (V.none), s)) ∧ (¬b = true → y = (.ok (V.none), s))
theorem dmsClose_iff {o w s y} : DmsClose o w s y ↔ Gives (dmsClose o) w s y := by
  unfold DmsClose dmsClose; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure)
/-! ### `list(v)`, with the question for the length (Objects/listobject.c:1300-1315, Objects/abstract.c:95-117) -/
/-- len(v) as a hint for the room of the list: its number changes nothing, and a TypeError is passed over. -/
def hintL (v : V) : L V := do match ← tryL (α := V) (do let n ← lift (lenZ v); return .int n) ["TypeError"] with | .inl _e => (return V.none) | .inr x => (return x)
def HintL (v : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => LenZ v w s z' fun n s => z' = (.ok (.int n), s)) ["TypeError"] y (fun _e s => y = (.ok (V.none), s)) (fun x s => y = (.ok (x), s))
theorem hintL_iff {v w s y} : HintL v w s y ↔ Gives (hintL v) w s y := by
  unfold HintL hintL; exact caught_iff (fun _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- `list(v)`: the iterator of v is made, then v is asked for its length, and then the iterator for one member after the other. -/
def listH (v : V) : L (List V) := do let q ← lift (srcM v); let _ ← hintL v; loop (forTurn fun l x => return l ++ [x]) (q, [])
def ListH {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := Source v w s y fun q s => Behind (HintL v w s) y fun _ s => Behind (Runs (ForTurn (fun l x s r => r = (.ok (l ++ [x]), s)) w) (q, []) s) y K
theorem listH_iff {β : Type} {v} {k : List V → L β} {w s y K} (h : ∀ v s, K v s ↔ Gives (k v) w s y) : ListH v w s y K ↔ Gives (listH v >>= k) w s y := by
  unfold ListH listH; rw [bind_bind]; refine step_iff (fun _ h => source_iff h) fun q s => ?_
  rw [bind_bind]; exact behind_iff (fun _ => hintL_iff) fun _ _ => behind_iff (fun _ => gives_loop (forTurn_iff (b := fun (l : List V) x => return l ++ [x]) fun _ _ _ _ => gives_pure)) h
/-- keys() (:121-122) -/
def dmsKeys (o : V) : L V := do let k ← fn "MutableMapping.keys" [o] []; let l ← listH k; lift (newOf l) >>= fun v => return v
def DmsKeys (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "MutableMapping.keys" [o] s []) y fun k s => ListH k w s y fun l s => NewOf l s y fun v s => y = (.ok (v), s)
theorem dmsKeys_iff {o w s y} : DmsKeys o w s y ↔ Gives (dmsKeys o) w s y := by
  unfold DmsKeys dmsKeys; exact step_iff (fun _ h => on_iff h) fun _ _ => listH_iff fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure
/-- __enter__() (:124-125), whose body is constant -/
def dmsEnter (o : V) : L V := return o
def DmsEnter (o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (o), s)
theorem dmsEnter_iff {o w s y} : DmsEnter o w s y ↔ Gives (dmsEnter o) w s y := by
  unfold DmsEnter dmsEnter; exact gives_pure
/-- __exit__(*args) (:127-128) -/
def dmsExit (a : V × List V) : L V := do let _ ← me a.1 "close" [] []; return V.none
def DmsExit (a : V × List V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "close" [] [] w s y fun _ s => y = (.ok (V.none), s)
theorem dmsExit_iff {a w s y} : DmsExit a w s y ↔ Gives (dmsExit a) w s y := by
  unfold DmsExit dmsExit; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- reorganize() (:130-131) -/
def dmsPack (o : V) : L V := do let _ ← me o "_execute" [st "VACUUM"] []; return V.none
def DmsPack (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_execute" [st "VACUUM"] [] w s y fun _ s => y = (.ok (V.none), s)
theorem dmsPack_iff {o w s y} : DmsPack o w s y ↔ Gives (dmsPack o) w s y := by
  unfold DmsPack dmsPack; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- open(filename, /, flag='r', mode=0o666) (:134-148) -/
def dmsOpen (a : V × Option V × Option V) : L V := do let f := dflt a.2.1 (st "r"); let m := dflt a.2.2 (.int 438); fn "_Database" [a.1] [(cs "flag", f), (cs "mode", m)] >>= fun v => return v
def DmsOpen (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2.1 (st "r") f → ∀ m, Arg a.2.2 (.int 438) m → On (w.ask "_Database" [a.1] s [(cs "flag", f), (cs "mode", m)]) y fun v s => y = (.ok (v), s)
theorem dmsOpen_iff {a w s y} : DmsOpen a w s y ↔ Gives (dmsOpen a) w s y := by
  unfold DmsOpen dmsOpen; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

