import PyLean.TextLibs.Fs.Walk

/-! `_rmtree_safe_fd` removes a tree, all of it and nothing else. -/

namespace PyLean.TextLibs.Fs

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX finallyX bind_run pure_run raise_run)

/-- `t` is `s` without the paths in `P`; the descriptors may differ. -/
structure After (s t : FS) (P : Path → Bool) : Prop where
  nodes : t.nodes = s.nodes.filter fun x => !P x.1
  data : t.data = s.data
  next : t.next = s.next
  cwd : t.cwd = s.cwd
  mount : t.mount = s.mount
theorem After.get {s t : FS} {P : Path → Bool} (h : After s t P) (q : Path) : t.get q = if P q = true then none else s.get q := by
  unfold FS.get; rw [h.nodes, get_filter _ (fun q => !P q)]; cases P q <;> rfl
theorem After.refl (s : FS) {P : Path → Bool} (h : ∀ q n, s.get q = some n → P q = false) (hk : (s.nodes.map Prod.fst).Nodup) : After s s P :=
  ⟨(List.filter_eq_self.2 fun x hx => by rw [h x.1 x.2 ((mem_get hk).1 hx)]; rfl).symm, rfl, rfl, rfl, rfl⟩
theorem After.trans {s t u : FS} {P Q : Path → Bool} (h : After s t P) (h' : After t u Q) : After s u fun q => P q || Q q :=
  ⟨by rw [h'.nodes, h.nodes, List.filter_filter]; congr 1; funext x; cases P x.1 <;> cases Q x.1 <;> rfl, h'.data.trans h.data, h'.next.trans h.next, h'.cwd.trans h.cwd, h'.mount.trans h.mount⟩
theorem After.congr {s t : FS} {P Q : Path → Bool} (h : After s t P) (e : ∀ q n, s.get q = some n → P q = Q q) (hk : (s.nodes.map Prod.fst).Nodup) : After s t Q :=
  { h with nodes := h.nodes.trans (List.filter_congr fun x hx => by rw [e x.1 x.2 ((mem_get hk).1 hx)]) }
theorem After.wf {s t : FS} {P : Path → Bool} (h : After s t P) (hw : Wf s) (h0 : P [] = false) (hc : ∀ p c n, s.get (p ++ [c]) = some n → P p = true → P (p ++ [c]) = true) : Wf t := by
  have G {p : Path} {n : Node} (e : t.get p = some n) : P p = false ∧ s.get p = some n := by
    rw [h.get] at e; split at e
    · cases e
    · exact ⟨by simpa using ‹¬P p = true›, e⟩
  refine ⟨?_, ?_, fun p c n e => ?_, fun p q n m a b => hw.inos p q n m (G a).2 (G b).2, fun p n e => h.next ▸ hw.fresh p n (G e).2, fun p c n e => hw.names p c n (G e).2⟩
  · unfold FS.isDir; rw [h.get, h0]; exact hw.root
  · rw [h.nodes]; exact (List.filter_sublist.map _).nodup hw.keys
  · have : P p = false := by
      rcases x : P p with _ | _
      · rfl
      · rw [hc p c n (G e).2 x] at G; exact nomatch (G e).1
    unfold FS.isDir; rw [h.get, this]; exact hw.up p c n (G e).2
theorem After.kids {s t : FS} {P : Path → Bool} (h : After s t P) (hw : Wf s) (hw' : Wf t) (p : Path) (hP : ∀ c, P (p ++ [c]) = false) : t.kids p = s.kids p := by
  unfold FS.kids; rw [h.nodes, List.filterMap_filter]; congr 1; funext x
  rcases List.eq_nil_or_concat x.1 with e | ⟨a, c, e⟩
  · simp [e]
  · rw [List.concat_eq_append] at e
    by_cases ha : a = p
    · subst ha; simp [e, hP c]
    · simp [e, ha]

theorem fd_alloc (s : FS) (d : Desc) (k : Nat) : (s.alloc d).2.fd k = if k = (s.alloc d).1 then some d else s.fd k := by
  unfold FS.alloc FS.fd; dsimp only
  have F (l : List (Option Desc)) : freeIn l ≤ l.length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih => cases x <;> simp [freeIn]; exact ih
  split
  · rw [List.getElem?_set]; by_cases e : k = freeIn s.fds
    · subst e; simp [‹freeIn s.fds < _›]
    · simp [e, Ne.symm e]
  · have := F s.fds; have e : freeIn s.fds = s.fds.length := by omega
    rw [e, List.getElem?_append]; by_cases h : k < s.fds.length
    · simp [h, Nat.ne_of_lt h]
    · by_cases h' : k = s.fds.length
      · subst h'; simp
      · rw [ite_eq_right h, ite_eq_right h', List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem fd_free (s : FS) (d : Desc) : s.fd (s.alloc d).1 = none := by
  unfold FS.alloc FS.fd; dsimp only
  generalize s.fds = l
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp [freeIn]; simpa using ih
theorem fd_close {s : FS} {k : Nat} {d : Desc} (h : s.fd k = some d) : ∃ t, s.close k = .ok t ∧ t.nodes = s.nodes ∧ t.data = s.data ∧ t.next = s.next ∧ t.cwd = s.cwd ∧ t.mount = s.mount ∧ ∀ j, t.fd j = if j = k then none else s.fd j := by
  refine ⟨_, by unfold FS.close; rw [h], rfl, rfl, rfl, rfl, rfl, fun j => ?_⟩
  unfold FS.fd; dsimp only; rw [List.getElem?_set]
  by_cases e : j = k
  · subst e; simp; split <;> rfl
  · simp [e, Ne.symm e]

section
variable (cb : List O → F O) (ox : O)
abbrev RW : World FS O := fsW { cb }
abbrev KS := FS × Keep O
/-- The loop of `_rmtree_safe_fd` -/
def rmLoop (n : Nat) (s : KS) : Res KS O Unit := whileX ((RW cb).with (Keep O)) (fun (_ : Unit) => do if (← getC).1.isEmpty = true then return .inr () else step (RW cb) ox; return .inl ()) n () s
theorem rmLoop_nil (n : Nat) (s : FS) (f : String) : rmLoop cb ox (n + 1) (s, ([], f)) = (.ok (), (s, ([], f))) := rfl
theorem rmLoop_step {n : Nat} {s t : FS} {j : Job O} {l l' : List (Job O)} {f f' : String} (h : step (RW cb) ox (s, (j :: l, f)) = (.ok (), (t, (l', f')))) : rmLoop cb ox (n + 1) (s, (j :: l, f)) = rmLoop cb ox n (t, (l', f')) := by
  unfold rmLoop whileX; rw [bind_run, bind_run]
  show (match (match (step (RW cb) ox (s, (j :: l, f))) with | (.error e, s) => (.error e, s) | (.ok a, s) => _) with | (.error e, s) => _ | (.ok a, s) => _) = _
  rw [h]; rfl
/-- What `name` is in a pass of the step -/
inductive Named (p : O) : Option O → O → Prop
  | path : Named p none p
  | entry (d n k) : Named p (some (.ent d n k)) (.str n)

theorem close_run {s t : FS} {d : Nat} {p nm : O} {e : Option O} {l : List (Job O)} {f : String} (hn : Named p e nm) (h : s.close d = .ok t) :
    step (RW cb) ox (s, (⟨.close, .int d, p, e⟩ :: l, f)) = (.ok (), (t, (l, "os.close"))) := by
  cases hn <;> simp [step, bind_run, pure_run, getC, setC, World.with, low, fsW, call, callCp, callRm, tryX, on2, on, do_, upd, asFd, h, fnName, Pure.pure, Bind.bind]
theorem rmdir_run {s t : FS} {d p nm : O} {e : Option O} {l : List (Job O)} {f : String} (hn : Named p e nm) (h : s.rmdir (asFd d) (asTxt nm) = .ok t) :
    step (RW cb) ox (s, (⟨.rmdir, d, p, e⟩ :: l, f)) = (.ok (), (t, (l, "os.rmdir"))) := by
  cases hn <;> simp [step, bind_run, pure_run, getC, setC, World.with, low, fsW, call, callCp, callRm, tryX, on2, on, do_, upd, h, fnName, Pure.pure, Bind.bind] at h ⊢ <;> simp [h]
end
end PyLean.TextLibs.Fs
