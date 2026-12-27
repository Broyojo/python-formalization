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
  refine ⟨?_, ?_, fun p c n e => ?_, fun p q n m a b => hw.inos p q n m (G a).2 (G b).2, fun p n e => h.next ▸ hw.fresh p n (G e).2, fun p c n e => hw.names p c n (G e).2, fun p i t e => hw.links p i t (G e).2⟩
  · unfold FS.isDir; rw [h.get, h0]; exact hw.root
  · rw [h.nodes]; exact (List.filter_sublist.map _).nodup hw.keys
  · have : P p = false := by
      rcases x : P p with _ | _
      · rfl
      · have := (G e).1; rw [hc p c n (G e).2 x] at this; cases this
    unfold FS.isDir; rw [h.get, this]; exact hw.up p c n (G e).2
theorem After.kids {s t : FS} {P : Path → Bool} (h : After s t P) (p : Path) (hP : ∀ c, P (p ++ [c]) = false) : t.kids p = s.kids p := by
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
  refine ⟨{ s with fds := s.fds.set k none }, by unfold FS.close; rw [h], rfl, rfl, rfl, rfl, rfl, fun j => ?_⟩
  unfold FS.fd; rw [List.getElem?_set]
  by_cases e : j = k
  · subst e; simp; split <;> rfl
  · simp [e, Ne.symm e]

theorem kids_nodup {s : FS} (hw : Wf s) (D : Path) : ((s.kids D).map Prod.fst).Nodup := by
  have : ((s.kids D).map fun y => D ++ [y.1]).Nodup := by
    have K : (s.kids D).map (fun y => D ++ [y.1]) = (s.nodes.filter fun x => x.1 ≠ [] ∧ x.1.dropLast = D).map Prod.fst := by
      unfold FS.kids; generalize s.nodes = l
      induction l with
      | nil => rfl
      | cons x l ih =>
        by_cases h : x.1 ≠ [] ∧ x.1.dropLast = D
        · obtain ⟨h1, h2⟩ := h
          have : x.1 = D ++ [x.1.getLast h1] := by rw [← h2, List.dropLast_concat_getLast]
          simp only [List.filterMap_cons, h1, h2, ne_eq, not_false_eq_true, and_self, ite_true, List.getLast?_eq_some_getLast h1, Option.map_some, List.map_cons, List.filter_cons, decide_true, ih, ← this]
        · simp only [List.filterMap_cons, List.filter_cons, h, ite_false, decide_false, Bool.false_eq_true, ih]
    rw [K]; exact (List.filter_sublist.map _).nodup hw.keys
  rw [show (fun y : Name × Node => D ++ [y.1]) = (fun c => D ++ [c]) ∘ Prod.fst from rfl, ← List.map_map] at this
  exact List.Pairwise.of_map _ (fun a b h e => h (by rw [e])) this
section
variable (cb : List O → F O) (ox : O)
/-- The world of `_rmtree_safe_fd` with `cb` for what `onexc` does -/
def RW : World FS O := fsW { cb }
abbrev KS := FS × Keep O
variable {cb ox}
theorem with_call {C : Type} (W : World FS O) (n : String) (a : List O) : (W.with C).call n a = low (W.call n a) := rfl
theorem with_attr {C : Type} (W : World FS O) (n : String) (a : O) : (W.with C).attr n a = low (W.attr n a) := rfl
theorem with_truth {C : Type} (W : World FS O) (a : O) : (W.with C).truth a = low (W.truth a) := rfl
theorem with_items {C : Type} (W : World FS O) (a : O) : (W.with C).items a = low (W.items a) := rfl
theorem with_isExc' {C : Type} (W : World FS O) : (W.with C).isExc = W.isExc := rfl
theorem with_bool' {C : Type} (W : World FS O) : (W.with C).bool = W.bool := rfl
theorem with_glob' {C : Type} (W : World FS O) : (W.with C).glob = W.glob := rfl
set_option maxRecDepth 20000 in
theorem r_bool (b : Bool) : (RW cb).bool b = .bool b := rfl
set_option maxRecDepth 20000 in
theorem r_name (d n k) : (RW cb).attr "name" (.ent d n k) = pure (.str n) := rfl
set_option maxRecDepth 20000 in
theorem r_truth (a : O) : (RW cb).truth a = pure (truthy a) := rfl
set_option maxRecDepth 20000 in
theorem r_items (a : O) : (RW cb).items a = pure (unl a) := rfl
set_option maxRecDepth 20000 in
theorem r_close (a : O) : (RW cb).call "os.close(_)" [a] = upd fun s => s.close ((asFd a).getD 0) := rfl
set_option maxRecDepth 20000 in
theorem r_rmdir (a b : O) : (RW cb).call "os.rmdir(_, dir_fd=_)" [a, b] = upd fun s => s.rmdir (asFd b) (asTxt a) := rfl
set_option maxRecDepth 20000 in
theorem r_unlink (a b : O) : (RW cb).call "os.unlink(_, dir_fd=_)" [a, b] = upd fun s => s.unlink (asFd b) (asTxt a) := rfl
set_option maxRecDepth 20000 in
theorem r_open (a b c : O) : (RW cb).call "os.open(_, _, dir_fd=_)" [a, b, c] = updG (fun s => s.openR (asFd c) (asTxt a)) (fun n => .int n) := rfl
set_option maxRecDepth 20000 in
theorem r_fstat (a : O) : (RW cb).call "os.fstat(_)" [a] = ask (fun s => s.fstat ((asFd a).getD 0)) .stat := rfl
set_option maxRecDepth 20000 in
theorem r_lstat (a b : O) : (RW cb).call "os.lstat(_, dir_fd=_)" [a, b] = ask (fun s => s.stat (asFd b) (asTxt a) false) .stat := rfl
set_option maxRecDepth 20000 in
theorem r_stat (d n k b) : (RW cb).call "_.stat(follow_symlinks=_)" [.ent d n k, .bool b] = ask (fun s => s.stat (entAt d n).1 (entAt d n).2 b) .stat := rfl
set_option maxRecDepth 20000 in
theorem r_same (a b : Node) : (RW cb).call "os.path.samestat(_, _)" [.stat a, .stat b] = pure (.bool (a.ino == b.ino)) := rfl
set_option maxRecDepth 20000 in
theorem r_isdir (d n k b) : (RW cb).call "_.is_dir(follow_symlinks=_)" [.ent d n k, b] = pure (.bool (isDirK k.kind)) := rfl
set_option maxRecDepth 20000 in
theorem r_join (a n) : (RW cb).call "os.path.join(_, _)" [a, .str n] = pure (.path ((asTxt a).join n)) := rfl
set_option maxRecDepth 20000 in
theorem r_scan (d : Int) : (RW cb).call "os.scandir(_)" [.int d] = ask (fun s => s.scanfd d.toNat) fun l => .lst (l.map fun x => .ent (.inr d.toNat) x.1 x.2) := rfl
set_option maxRecDepth 20000 in
theorem r_enter (a : O) : (RW cb).call "_.__enter__()" [a] = pure a := rfl
set_option maxRecDepth 20000 in
theorem r_exit (a : O) : (RW cb).call "_.__exit__()" [a] = pure .none := rfl
set_option maxRecDepth 20000 in
theorem r_list (a : O) : (RW cb).call "list(_)" [a] = pure a := rfl
set_option maxRecDepth 20000 in
theorem asFd_int (x : Nat) : asFd (.int x) = some x := rfl
theorem r_path (n : String) (a : List O) : (RW cb).call n a = call { cb } n a := rfl
variable (cb ox)
/-- The loop of `_rmtree_safe_fd` -/
def rmBody (_ : Unit) : M KS O (Unit ⊕ Unit) := do if (← getC).1.isEmpty = true then return .inr () else step (RW cb) ox; return .inl ()
def rmLoop (n : Nat) (s : KS) : Res KS O Unit := whileX ((RW cb).with (Keep O)) (rmBody cb ox) n () s
theorem rmBody_eq : rmBody cb ox = fun (_ : Unit) => do if (← getC).1.isEmpty = true then return .inr () else step (RW cb) ox; return .inl () := by
  funext _ s; unfold rmBody; rfl
theorem rmLoop_nil (n : Nat) (s : FS) (f : String) : rmLoop cb ox (n + 1) (s, ([], f)) = (.ok (), (s, ([], f))) := rfl
theorem rmLoop_step {n : Nat} {s t : FS} {j : Job O} {l l' : List (Job O)} {f f' : String} (h : step (RW cb) ox (s, (j :: l, f)) = (.ok (), (t, (l', f')))) : rmLoop cb ox (n + 1) (s, (j :: l, f)) = rmLoop cb ox n (t, (l', f')) := by
  have : rmBody cb ox () (s, (j :: l, f)) = (.ok (.inl ()), (t, (l', f'))) := by
    unfold rmBody; simp only [bind_run, getC, List.isEmpty_cons, Bool.false_eq_true, ite_false, h, pure_run]
  unfold rmLoop; conv => lhs; unfold whileX
  rw [bind_run, this]
/-- What `name` is in a pass of the step -/
inductive Named (p : O) : Option O → O → Prop
  | path : Named p none p
  | entry (d n k) : Named p (some (.ent d n k)) (.str n)

theorem close_run {s t : FS} {d : Nat} {p nm : O} {e : Option O} {l : List (Job O)} {f : String} (hn : Named p e nm) (h : s.close d = .ok t) :
    step (RW cb) ox (s, (⟨.close, .int d, p, e⟩ :: l, f)) = (.ok (), (t, (l, "os.close"))) := by
  cases hn <;> simp [step, bind_run, pure_run, getC, setC, low, with_call, with_attr, r_close, r_name, tryX, do_, upd, asFd, h, fnName]
theorem rmdir_run {s t : FS} {d p nm : O} {e : Option O} {l : List (Job O)} {f : String} (hn : Named p e nm) (h : s.rmdir (asFd d) (asTxt nm) = .ok t) :
    step (RW cb) ox (s, (⟨.rmdir, d, p, e⟩ :: l, f)) = (.ok (), (t, (l, "os.rmdir"))) := by
  cases hn <;> simp [step, bind_run, pure_run, getC, setC, low, with_call, with_attr, r_rmdir, r_name, tryX, do_, upd, h, fnName]

/-- The jobs for the directories among the entries of the directory that is open as `x` -/
def jobs (x : Nat) (p : O) (l : List (Name × Node)) (st : List (Job O)) : List (Job O) :=
  l.foldl (fun st y => if isDirK y.2.kind = true then ⟨.lstat, .int x, .path ((asTxt p).join y.1), some (.ent (.inr x) y.1 y.2)⟩ :: st else st) st
def fileIn (D : Path) (l : List (Name × Node)) (q : Path) : Bool := l.any fun y => !isDirK y.2.kind && q == D ++ [y.1]
theorem unlink_name {s : FS} {x i : Nat} {D : Path} {c : Name} {n : Node} (hx : s.fd x = some (.dir D i)) (hD : s.get D = some ⟨i, .dir⟩) (hc : Plain c) (hn : s.get (D ++ [c]) = some n) (hf : isDirK n.kind = false) :
    s.unlink (some x) { comps := [c] } = .ok (s.erase (D ++ [c])) := by
  have hl : s.locate (some x) { comps := [c] } false = .ok (D ++ [c]) := by
    unfold FS.locate FS.start; rw [ite_eq_right (by simp)]; simp only [Bool.false_eq_true, ite_false, hx, hD, ite_true]
    exact walk_one (isDir_iff.2 ⟨i, hD⟩) hc (.inl rfl)
  unfold FS.unlink; rw [hl]
  show (if _ then _ else _) = _
  rw [ite_eq_right (by simp [Txt.special, Txt.last, hc.1, hc.2.1, hc.2.2]), hn]
  rcases n with ⟨j, _ | _ | _⟩
  · rfl
  · rfl
  · cases hf
theorem erase_after {s : FS} (p : Path) : After s (s.erase p) (· == p) := ⟨by unfold FS.erase; dsimp only; congr 1; funext x; by_cases h : x.1 = p <;> simp [h], rfl, rfl, rfl, rfl⟩
theorem entries_run (x i : Nat) (p : O) (D : Path) : ∀ (l : List (Name × Node)) (s : FS) (st : List (Job O)) (f : String), s.fd x = some (.dir D i) → s.get D = some ⟨i, .dir⟩ → (l.map Prod.fst).Nodup →
    (∀ y ∈ l, Plain y.1 ∧ s.get (D ++ [y.1]) = some y.2) → (s.nodes.map Prod.fst).Nodup →
    ∃ t, After s t (fileIn D l) ∧ t.fd = s.fd ∧ eachX (unlinkPass (RW cb) ox (.int x) p) (l.map fun y => .ent (.inr x) y.1 y.2) () (s, (st, f)) = (.ok (), (t, (jobs x p l st, f))) := by
  intro l
  induction l with
  | nil => intro s st f _ _ _ _ hk; exact ⟨s, .refl s (fun _ _ _ => rfl) hk, rfl, rfl⟩
  | cons y l ih =>
    intro s st f hx hD hnd hl hk
    obtain ⟨c, n⟩ := y
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hc, hn⟩ := hl (c, n) List.mem_cons_self
    by_cases hd : isDirK n.kind = true
    · obtain ⟨t, h1, h2, h3⟩ := ih s (⟨.lstat, .int x, .path ((asTxt p).join c), some (.ent (.inr x) c n)⟩ :: st) f hx hD hnd.2 (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hk
      refine ⟨t, h1.congr (fun q _ _ => by simp [fileIn, hd]) hk, h2, ?_⟩
      have : unlinkPass (RW cb) ox (.int x) p () (.ent (.inr x) c n) (s, (st, f)) = (.ok (), (s, (⟨.lstat, .int x, .path ((asTxt p).join c), some (.ent (.inr x) c n)⟩ :: st, f))) := by
        simp [unlinkPass, bind_run, pure_run, getC, setC, push, low, with_call, with_attr, with_truth, with_bool', r_bool, r_name, r_join, r_isdir, r_truth, asks, tryX, truthy, hd]
      simp only [List.map_cons, eachX, bind_run, this, h3, jobs, List.foldl_cons, hd, ite_true]
    · have hd : isDirK n.kind = false := by simpa using hd
      have hu := unlink_name hx hD hc hn hd
      have hA := erase_after (s := s) (D ++ [c])
      have ne (y : Name × Node) (hy : y ∈ l) : D ++ [y.1] ≠ D ++ [c] := fun e => by
        have : y.1 = c := by simpa using e
        exact hnd.1 (this ▸ List.mem_map_of_mem hy)
      obtain ⟨t, h1, h2, h3⟩ := ih (s.erase (D ++ [c])) st f hx (by rw [hA.get]; simp [hD]) hnd.2 (fun y hy => ⟨(hl y (List.mem_cons_of_mem _ hy)).1, by rw [hA.get, ite_eq_right (by simpa using ne y hy)]; exact (hl y (List.mem_cons_of_mem _ hy)).2⟩)
        (by rw [hA.nodes]; exact (List.filter_sublist.map _).nodup hk)
      refine ⟨t, (hA.trans h1).congr (fun q _ _ => by simp [fileIn, hd]) hk, h2, ?_⟩
      have : unlinkPass (RW cb) ox (.int x) p () (.ent (.inr x) c n) (s, (st, f)) = (.ok (), (s.erase (D ++ [c]), (st, f))) := by
        simp [unlinkPass, bind_run, pure_run, low, with_call, with_attr, with_truth, with_bool', r_bool, r_name, r_join, r_isdir, r_truth, r_unlink, asks, tryX, truthy, hd, do_, upd, asFd, asTxt, hu]
      simp only [List.map_cons, eachX, bind_run, this, h3, jobs, List.foldl_cons, hd, Bool.false_eq_true, ite_false]
/-- The first pass for a directory: its files are gone, and its directories are on the stack over its own two items. -/
theorem open_run {s : FS} {d p nm : O} {e : Option O} {l : List (Job O)} {f : String} {D : Path} {i : Nat} (hn : Named p e nm) (hw : Wf s) (hD : s.get D = some ⟨i, .dir⟩)
    (hs : s.stat (asFd d) (asTxt nm) false = .ok ⟨i, .dir⟩) (he : ∀ a n k, e = some (.ent a n k) → entAt a n = (asFd d, asTxt nm)) (ho : s.openR (asFd d) (asTxt nm) = .ok (s.alloc (.dir D i))) :
    ∃ t, After s t (fileIn D (s.kids D)) ∧ (∀ k, t.fd k = if k = (s.alloc (.dir D i)).1 then some (.dir D i) else s.fd k) ∧
      step (RW cb) ox (s, (⟨.lstat, d, p, e⟩ :: l, f)) = (.ok (), (t, (jobs (s.alloc (.dir D i)).1 p (s.kids D) (⟨.close, .int (s.alloc (.dir D i)).1, p, e⟩ :: ⟨.rmdir, d, p, e⟩ :: l), "os.scandir"))) := by
  generalize hx : (s.alloc (.dir D i)).1 = x
  have hfd := fd_alloc s (.dir D i); rw [hx] at hfd
  have hfx : (s.alloc (.dir D i)).2.fd x = some (.dir D i) := by rw [hfd, ite_eq_left rfl]
  have hgD : (s.alloc (.dir D i)).2.get D = some ⟨i, .dir⟩ := hD
  obtain ⟨t, h1, h2, h3⟩ := entries_run cb ox x i p D (s.kids D) (s.alloc (.dir D i)).2 (⟨.close, .int x, p, e⟩ :: ⟨.rmdir, d, p, e⟩ :: l) "os.scandir" hfx hgD
    (kids_nodup hw D)
    (fun y hy => by
      have := (mem_get hw.keys).1 (mem_kids.1 hy)
      exact ⟨hw.names _ _ _ this, this⟩) hw.keys
  refine ⟨t, ⟨h1.nodes, h1.data, h1.next, h1.cwd, h1.mount⟩, fun k => by rw [h2, hfd], ?_⟩
  have hsc : (s.alloc (.dir D i)).2.scanfd x = .ok (s.kids D) := by unfold FS.scanfd; rw [hfx]; dsimp only; rw [ite_eq_left hgD]; rfl
  have hfs : (s.alloc (.dir D i)).2.fstat x = .ok ⟨i, .dir⟩ := by unfold FS.fstat; rw [hfx]
  have ho' : s.openR (asFd d) (asTxt nm) = .ok (x, (s.alloc (.dir D i)).2) := by rw [ho, ← hx]
  have R (st : KS) (hst : st = (s, (l, "os.lstat"))) : openRest (RW cb) ox nm ⟨.lstat, d, p, e⟩ (.stat ⟨i, .dir⟩) st = (.ok (), (t, (jobs x p (s.kids D) (⟨.close, .int x, p, e⟩ :: ⟨.rmdir, d, p, e⟩ :: l), "os.scandir"))) := by
    subst hst
    simp [openRest, now, bind_run, pure_run, getC, setC, push, low, with_call, with_truth, with_items, with_glob', r_open, r_fstat, r_same, r_truth, r_scan, r_enter, r_exit, r_list, r_items, asks, finallyX, truthy, updG, ask, asFd_int, unl, withX, do_, ho', hsc, hfs, h3]
  cases hn with
  | path =>
    simp only [step, bind_run, getC, setC, fnName, pure_run, openDir, with_call, low, r_lstat, ask, hs, tryX]
    rw [R _ rfl]
  | entry a n k =>
    have := he a n k rfl
    simp only [step, bind_run, getC, setC, fnName, pure_run, openDir, with_call, with_attr, r_name, low, with_bool', r_bool, r_stat, ask, this, hs, tryX]
    rw [R _ rfl]

/-- `q` is below `D`, not `D` itself -/
def below (D q : Path) : Bool := D.isPrefixOf q && q != D
theorem under_kid {D : Path} {c : Name} {q : Path} (h : (D ++ [c]).isPrefixOf q = true) : below D q = true := by
  obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 h
  simp [below, List.isPrefixOf_iff_prefix, List.append_assoc]
theorem below_kid {D q : Path} (h : below D q = true) : ∃ c r, q = D ++ [c] ++ r := by
  simp only [below, Bool.and_eq_true, List.isPrefixOf_iff_prefix, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨r, rfl⟩, h⟩ := h
  cases r with
  | nil => simp at h
  | cons c r => exact ⟨c, r, by simp⟩
theorem rmdir_of {t : FS} {at_ : Option Nat} {x : Txt} {D : Path} {i : Nat} (hl : t.locate at_ x false = .ok D) (hx : x.special = false) (hD : t.get D = some ⟨i, .dir⟩) (hm : t.isMount D = false) (hk : t.kids D = []) :
    t.rmdir at_ x = .ok (t.erase D) := by
  have R : t.rmdirAt at_ x = .ok (t.erase D) := by
    simp only [Txt.special, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hx
    unfold FS.rmdirAt; rw [hl]
    show (if _ then _ else if _ then _ else if _ then _ else _) = _
    rw [ite_eq_right hx.1.2, ite_eq_right hx.2, ite_eq_right hx.1.1, hD]; simp [hm, hk]
  unfold FS.rmdir; rw [R]
/-- Nothing of `s` is longer than `B`. -/
def Short (s : FS) (B : Nat) : Prop := ∀ q n, s.get q = some n → q.length ≤ B
theorem After.mono {s t : FS} {P : Path → Bool} (h : After s t P) {q : Path} {n : Node} (e : t.get q = some n) : s.get q = some n := by rw [h.get] at e; split at e; cases e; exact e
theorem Wf.anc {s : FS} (hw : Wf s) (p : Path) : ∀ (r : List Name) (n : Node), s.get (p ++ r) = some n → r ≠ [] → s.isDir p = true := by
  intro r
  induction h : r.length generalizing r with
  | zero => intro n _ h'; exact (h' (List.length_eq_zero_iff.1 h)).elim
  | succ k ih =>
    intro n e h'
    obtain ⟨a, c, rfl⟩ := (List.eq_nil_or_concat r).resolve_left h'
    rw [List.concat_eq_append, ← List.append_assoc] at e
    have hd := hw.up _ _ _ e
    by_cases ha : a = []
    · subst ha; simpa using hd
    · obtain ⟨i, e⟩ := isDir_iff.1 hd; exact ih a (by simpa using h) _ e ha
/-- A directory that is on the stack and can be reached without going through what is in it: after some passes it is gone with all that is in it, the descriptors are as they were, and the rest of the stack is next. -/
def Clears (k : Nat) : Prop := ∀ (s : FS) (d p nm : O) (e : Option O) (l : List (Job O)) (f : String) (D : Path) (i B : Nat), Named p e nm → Wf s → Short s B → B ≤ D.length + k → s.get D = some ⟨i, .dir⟩ → s.isMount D = false →
  (∀ q n, s.get q = some n → D.isPrefixOf q = true → q ≠ D → s.isMount q = false) → (asTxt nm).special = false → (∀ a n k, e = some (.ent a n k) → entAt a n = (asFd d, asTxt nm)) →
  (∀ t : FS, t.fd = s.fd → t.cwd = s.cwd → (∀ q, below D q = false → t.get q = s.get q) → t.locate (asFd d) (asTxt nm) false = .ok D ∧ t.locate (asFd d) (asTxt nm) true = .ok D) →
  ∃ m t g, After s t D.isPrefixOf ∧ t.fd = s.fd ∧ ∀ n, rmLoop cb ox (n + m) (s, (⟨.lstat, d, p, e⟩ :: l, f)) = rmLoop cb ox n (t, (l, g))
theorem clears : ∀ k, Clears cb ox k := by
  intro k
  induction k with
  | zero => ?_
  | succ k ih => ?_
  all_goals
    intro s d p nm e l f D i B hn hw hB hk hD hm hm' hsp he hloc
    obtain ⟨hl1, hl2⟩ := hloc s rfl rfl fun _ _ => rfl
    have hs : s.stat (asFd d) (asTxt nm) false = .ok ⟨i, .dir⟩ := by
      have : s.look (asFd d) (asTxt nm) false = .ok (D, ⟨i, .dir⟩) := by
        unfold FS.look; rw [show s.locate (asFd d) (asTxt nm) (false || (asTxt nm).slash) = .ok D by cases (asTxt nm).slash <;> assumption]
        show (match s.get D with | none => _ | some n => _) = _
        rw [hD]; simp
      unfold FS.stat; rw [this]; rfl
    have ho : s.openR (asFd d) (asTxt nm) = .ok (s.alloc (.dir D i)) := by
      have : s.look (asFd d) (asTxt nm) true = .ok (D, ⟨i, .dir⟩) := by
        unfold FS.look; rw [Bool.true_or, hl2]
        show (match s.get D with | none => _ | some n => _) = _
        rw [hD]; simp
      unfold FS.openR; rw [this]; rfl
    obtain ⟨t, h1, h2, h3⟩ := open_run cb ox (l := l) (f := f) hn hw hD hs he ho
    have hfree := fd_free s (.dir D i)
    generalize (s.alloc (.dir D i)).1 = x at h2 h3 hfree
    have hroot : D ≠ [] := by rintro rfl; simp [FS.isMount] at hm
    have F0 (q : Path) (h : fileIn D (s.kids D) q = true) : ∃ c n, q = D ++ [c] ∧ s.get q = some n ∧ isDirK n.kind = false := by
      obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      exact ⟨y.1, y.2, h.2, by rw [h.2]; exact (mem_get hw.keys).1 (mem_kids.1 hy), h.1⟩
    have wt : Wf t := h1.wf hw (by rcases x : fileIn D (s.kids D) [] with _ | _; rfl; obtain ⟨c, n, e, _⟩ := F0 _ x; simp at e) fun p c n e hp => by
      obtain ⟨c', n', rfl, e', hf⟩ := F0 _ hp
      have := hw.up _ _ _ e; obtain ⟨j, e''⟩ := isDir_iff.1 this; rw [e'] at e''; cases e''; cases hf
    -- the end: with nothing below `D` its descriptor is closed and it is removed
    have fin (u : FS) (g : String) (P : Path → Bool) (hA : After t u P) (hP : ∀ q n, t.get q = some n → P q = below D q) (hfu : u.fd = t.fd) :
        ∃ v g', After s v D.isPrefixOf ∧ v.fd = s.fd ∧ ∀ n, rmLoop cb ox (n + 2) (u, (⟨.close, .int x, p, e⟩ :: ⟨.rmdir, d, p, e⟩ :: l, g)) = rmLoop cb ox n (v, (l, g')) := by
      have hux : u.fd x = some (.dir D i) := by rw [hfu, h2, ite_eq_left rfl]
      obtain ⟨w, hw1, a1, a2, a3, a4, a5, a6⟩ := fd_close hux
      have hG : After s w (fun q => fileIn D (s.kids D) q || P q) := let H := h1.trans hA; ⟨a1.trans H.nodes, a2.trans H.data, a3.trans H.next, a4.trans H.cwd, a5.trans H.mount⟩
      have hG : After s w (below D) := hG.congr (fun q n e => by
        rcases x : fileIn D (s.kids D) q with _ | _
        · rw [Bool.false_or]; exact hP q n (by rw [h1.get, x]; exact e)
        · obtain ⟨c, _, rfl, _⟩ := F0 _ x; rw [Bool.true_or]; exact (under_kid (List.isPrefixOf_iff_prefix.2 (List.prefix_refl _))).symm) hw.keys
      have hfw : w.fd = s.fd := by funext j; rw [a6, hfu, h2]; by_cases hj : j = x <;> simp [hj, hfree]
      have hwD : w.get D = some ⟨i, .dir⟩ := by rw [hG.get]; simp [below, hD]
      have hkids : w.kids D = [] := by
        rcases x : w.kids D with _ | ⟨y, r⟩
        · rfl
        · have hy : y ∈ w.kids D := by rw [x]; exact List.mem_cons_self
          have hy := mem_kids.1 (show (y.1, y.2) ∈ w.kids D from hy)
          rw [hG.nodes, List.mem_filter] at hy
          have := hy.2; rw [under_kid (List.isPrefixOf_iff_prefix.2 (List.prefix_refl _))] at this; cases this
      have hr := rmdir_of (hloc w hfw hG.cwd fun q h => by rw [hG.get, h]; rfl).1 hsp hwD (by unfold FS.isMount at hm ⊢; rw [hG.mount]; exact hm) hkids
      refine ⟨w.erase D, "os.rmdir", (hG.trans (erase_after D)).congr (fun q _ _ => ?_) hw.keys, hfw, fun n => ?_⟩
      · by_cases hq : q = D
        · subst hq; simp [List.isPrefixOf_iff_prefix]
        · simp only [below, beq_eq_false_iff_ne.2 hq, bne, Bool.or_false]; cases D.isPrefixOf q <;> rfl
      · rw [rmLoop_step cb ox (close_run cb ox hn (by simpa [asFd] using hw1)), rmLoop_step cb ox (rmdir_run cb ox hn hr)]
    have kid (y : Name × Node) (hy : y ∈ s.kids D) : s.get (D ++ [y.1]) = some y.2 := (mem_get hw.keys).1 (mem_kids.1 hy)
  · have nok : s.kids D = [] := by
      rcases x : s.kids D with _ | ⟨y, r⟩
      · rfl
      · have := hB _ _ (kid y (by rw [x]; exact List.mem_cons_self)); simp at this; omega
    rw [nok] at h3
    obtain ⟨v, g', H1, H2, H3⟩ := fin t _ (fun _ => false) (.refl t (fun _ _ _ => rfl) wt.keys) (fun q n e => by
      rcases x : below D q with _ | _
      · rfl
      · obtain ⟨c, r, rfl⟩ := below_kid x
        have := hB _ _ (h1.mono e); simp at this; omega) rfl
    exact ⟨3, v, g', H1, H2, fun n => by rw [show n + 3 = (n + 2) + 1 from rfl, rmLoop_step cb ox h3]; exact H3 n⟩
  · -- the directories in it, one after the other
    have loop : ∀ (r : List (Name × Node)) (u : FS) (P : Path → Bool) (st : List (Job O)) (g : String), (∀ y ∈ r, y ∈ s.kids D) → (r.map Prod.fst).Nodup → After t u P → Wf u → u.fd = t.fd →
        (∀ q, P q = true → below D q = true) → (∀ y ∈ r, ∀ q, (D ++ [y.1]).isPrefixOf q = true → P q = false) → 
        ∃ m v g' Q, After t v Q ∧ Wf v ∧ v.fd = t.fd ∧ (∀ q, Q q = (P q || r.any fun y => isDirK y.2.kind && (D ++ [y.1]).isPrefixOf q)) ∧ ∀ n, rmLoop cb ox (n + m) (u, (jobs x p r st, g)) = rmLoop cb ox n (v, (st, g')) := by
      intro r
      induction r with
      | nil => intro u P st g _ _ hA hu hf _ _; exact ⟨0, u, g, P, hA, hu, hf, fun q => by simp, fun _ => rfl⟩
      | cons y r ihr =>
        intro u P st g hr hnd hA hu hf hP hd
        obtain ⟨c, nd⟩ := y
        simp only [List.map_cons, List.nodup_cons] at hnd
        by_cases hy : isDirK nd.kind = true
        · obtain ⟨m, v, g', Q, q1, q2, q3, q4, q5⟩ := ihr u P (⟨.lstat, .int x, .path ((asTxt p).join c), some (.ent (.inr x) c nd)⟩ :: st) g (fun y h => hr y (List.mem_cons_of_mem _ h)) hnd.2 hA hu hf hP fun y h => hd y (List.mem_cons_of_mem _ h)
          have hc := kid (c, nd) (hr _ List.mem_cons_self)
          obtain ⟨j, kd⟩ := nd; cases kd <;> try cases hy
          have hF : fileIn D (s.kids D) (D ++ [c]) = false := by
            rcases x : fileIn D (s.kids D) (D ++ [c]) with _ | _
            · rfl
            · obtain ⟨_, n', _, e', hf⟩ := F0 _ x; rw [hc] at e'; cases e'; cases hf
          have hQ : Q (D ++ [c]) = false := by
            rw [q4, hd _ List.mem_cons_self _ (List.isPrefixOf_iff_prefix.2 (List.prefix_refl _)), Bool.false_or, List.any_eq_false]
            intro y hy h; simp only [Bool.and_eq_true, List.isPrefixOf_iff_prefix, List.prefix_append_right_inj, List.cons_prefix_cons, List.nil_prefix, and_true] at h
            exact hnd.1 (h.2 ▸ List.mem_map_of_mem hy)
          have hcv : v.get (D ++ [c]) = some ⟨j, .dir⟩ := by rw [q1.get, hQ, h1.get, hF]; exact hc
          have hQD : Q D = false := by
            rcases x : Q D with _ | _
            · rfl
            · rw [q4, Bool.or_eq_true] at x; rcases x with x | x
              · have := hP _ x; simp [below] at this
              · obtain ⟨y, _, h⟩ := List.any_eq_true.1 x
                simp only [Bool.and_eq_true, List.isPrefixOf_iff_prefix] at h; have := h.2.length_le; simp at this; omega
          have hDt : t.get D = some ⟨i, .dir⟩ := by
            rw [h1.get]; rcases x : fileIn D (s.kids D) D with _ | _
            · exact hD
            · obtain ⟨c', _, e', _⟩ := F0 _ x; have := congrArg List.length e'; simp at this
          have hDv : v.get D = some ⟨i, .dir⟩ := by rw [q1.get, hQD]; exact hDt
          have hvs {q n} (e : v.get q = some n) : s.get q = some n := h1.mono (q1.mono e)
          have hmv (q : Path) : v.isMount q = s.isMount q := by unfold FS.isMount; rw [q1.mount, h1.mount]
          have pc := hw.names _ _ _ hc
          obtain ⟨m', w, g'', w1, w2, w3⟩ := ih v (.int x) (.path ((asTxt p).join c)) (.str c) (some (.ent (.inr x) c ⟨j, .dir⟩)) st g' (D ++ [c]) j B (.entry _ _ _) q2 (fun q n e => hB q n (hvs e)) (by simp; omega) hcv
            (by rw [hmv]; exact hm' _ _ hc (by simp [List.isPrefixOf_iff_prefix]) (by simp))
            (fun q n e h h' => by
              rw [hmv]; refine hm' _ _ (hvs e) (List.isPrefixOf_iff_prefix.2 ((List.prefix_append D [c]).trans (List.isPrefixOf_iff_prefix.1 h))) ?_
              rintro rfl; have := (List.isPrefixOf_iff_prefix.1 h).length_le; simp at this; omega)
            (by simp [asTxt, Txt.special, Txt.last, pc.2.1, pc.2.2]) (fun a n k h => by cases h; rfl)
            (fun t' ht hcw hg => by
              have hD' : t'.get D = some ⟨i, .dir⟩ := by
                rw [hg D (by rcases x : below (D ++ [c]) D with _ | _; rfl; simp only [below, Bool.and_eq_true, List.isPrefixOf_iff_prefix] at x; have := x.1.length_le; simp at this; omega)]; exact hDv
              have hc' : t'.get (D ++ [c]) = some ⟨j, .dir⟩ := by rw [hg _ (by simp [below])]; exact hcv
              have hfx : t'.fd x = some (.dir D i) := by rw [ht, q3, h2, ite_eq_left rfl]
              have L (b : Bool) : t'.locate (some x) { comps := [c] } b = .ok (D ++ [c]) := by
                unfold FS.locate FS.start; rw [ite_eq_right (by simp)]; simp only [Bool.false_eq_true, ite_false, hfx, hD', ite_true]
                exact walk_one (isDir_iff.2 ⟨i, hD'⟩) pc (.inr fun _ _ e => by rw [hc'] at e; cases e)
              exact ⟨L _, L _⟩)
          refine ⟨m' + m, w, g'', _, q1.trans w1, ?_, w2.trans q3, fun q => ?_, fun n => ?_⟩
          · exact w1.wf q2 (by simp [List.isPrefixOf]) fun p c n _ h => List.isPrefixOf_iff_prefix.2 ((List.isPrefixOf_iff_prefix.1 h).trans (List.prefix_append _ _))
          · rw [q4]; simp only [List.any_cons, isDirK, Bool.true_and]
            cases P q <;> cases (D ++ [c]).isPrefixOf q <;> simp
          · rw [← Nat.add_assoc]; exact (q5 (n + m')).trans (w3 n)
        · obtain ⟨m, v, g', Q, q1, q2, q3, q4, q5⟩ := ihr u P st g (fun y h => hr y (List.mem_cons_of_mem _ h)) hnd.2 hA hu hf hP fun y h => hd y (List.mem_cons_of_mem _ h)
          refine ⟨m, v, g', Q, q1, q2, q3, fun q => by rw [q4]; simp [hy], fun n => ?_⟩
          simp only [jobs, List.foldl_cons, hy, Bool.false_eq_true, ite_false]; exact q5 n
    have nd0 : ((s.kids D).map Prod.fst).Nodup := kids_nodup hw D
    obtain ⟨m, v, g', Q, q1, _, q3, q4, q5⟩ := loop (s.kids D) t (fun _ => false) (⟨.close, .int x, p, e⟩ :: ⟨.rmdir, d, p, e⟩ :: l) "os.scandir" (fun _ h => h) nd0 (.refl t (fun _ _ _ => rfl) wt.keys) wt rfl (fun _ h => nomatch h) fun _ _ _ _ => rfl
    obtain ⟨w, g'', H1, H2, H3⟩ := fin v g' Q q1 (fun q n e => by
      rw [q4, Bool.false_or]
      rcases x : below D q with _ | _
      · rw [List.any_eq_false]; intro y _ h
        simp only [Bool.and_eq_true] at h
        rw [under_kid h.2] at x; cases x
      · obtain ⟨c, r, rfl⟩ := below_kid x
        have hs := h1.mono e
        have hc : ∃ nd, s.get (D ++ [c]) = some nd ∧ (isDirK nd.kind = false → r = []) := by
          by_cases hr : r = []
          · subst hr; rw [List.append_nil] at hs; exact ⟨n, hs, fun _ => rfl⟩
          · obtain ⟨j, e'⟩ := isDir_iff.1 (hw.anc _ r n hs hr); exact ⟨_, e', fun h => nomatch h⟩
        obtain ⟨nd, hc, hr⟩ := hc
        have hk : (c, nd) ∈ s.kids D := mem_kids.2 ((mem_get hw.keys).2 hc)
        rw [List.any_eq_true]; refine ⟨_, hk, ?_⟩
        rcases y : isDirK nd.kind with _ | _
        · have := hr y; subst this
          rw [List.append_nil, h1.get, ite_eq_left (show fileIn D (s.kids D) (D ++ [c]) = true from List.any_eq_true.2 ⟨_, hk, by simp only [y, beq_self_eq_true]; rfl⟩)] at e; cases e
        · simp [List.isPrefixOf_iff_prefix, List.append_assoc]) q3
    exact ⟨2 + m + 1, w, g'', H1, H2, fun n => by rw [← Nat.add_assoc, rmLoop_step cb ox h3, ← Nat.add_assoc, q5]; exact H3 n⟩

/-- `s` without what is in `D`; `D` itself is there -/
def FS.bare (s : FS) (D : Path) : FS := { s with nodes := s.nodes.filter fun x => !below D x.1 }
theorem bare_get (s : FS) (D q : Path) : (s.bare D).get q = if (!below D q) = true then s.get q else none := get_filter s.nodes (fun q => !below D q) q
/-- The path leads to `D` without going through anything in it. -/
def Direct (s : FS) (at_ : Option Nat) (t : Txt) (D : Path) : Prop := (s.bare D).locate at_ t false = .ok D
theorem locate_mono {s s' : FS} (hg : ∀ q n, s.get q = some n → s'.get q = some n) (hf : s'.fd = s.fd) (hc : s'.cwd = s.cwd) {f f' : Bool} (h1 : f = f' ∨ f' = true) {at_ : Option Nat} {t : Txt} {D : Path}
    (hD : (∃ n, s.get D = some n ∧ (f = f' ∨ ∀ t, n.kind ≠ .link t)) ∨ f' = false ∨ ∀ i t, s'.get D ≠ some ⟨i, .link t⟩) (h : s.locate at_ t f = .ok D) : s'.locate at_ t f' = .ok D := by
  unfold FS.locate at h ⊢
  split at h
  · cases h
  · rename_i c; rw [ite_eq_right c]
    rcases e : s.start at_ t with x | p
    · rw [e] at h; cases h
    · rw [e] at h
      have : s'.start at_ t = .ok p := by
        unfold FS.start at e ⊢
        by_cases ha : t.abs = true
        · rw [ite_eq_left ha] at e ⊢; exact e
        · rw [ite_eq_right ha] at e ⊢
          cases at_ with
          | none =>
            dsimp only at e ⊢; split at e
            · rename_i g; rw [hc, ite_eq_left (hg _ _ g)]; exact e
            · cases e
          | some k =>
            dsimp only at e ⊢; rw [hf]
            rcases g : s.fd k with _ | ⟨_ | _⟩ <;> rw [g] at e
            · cases e
            · cases e
            · dsimp only at e ⊢; split at e
              · rename_i g'; rw [ite_eq_left (hg _ _ g')]; exact e
              · cases e
      rw [this]; exact walk_mono hg h1 hD _ _ _ h
theorem direct_all {s : FS} {at_ : Option Nat} {t : Txt} {D : Path} (h : Direct s at_ t D) (hD : s.isDir D = true) (s' : FS) (hf : s'.fd = s.fd) (hc : s'.cwd = s.cwd) (hg : ∀ q, below D q = false → s'.get q = s.get q) :
    s'.locate at_ t false = .ok D ∧ s'.locate at_ t true = .ok D := by
  have G (q : Path) (n : Node) (e : (s.bare D).get q = some n) : s'.get q = some n := by
    rw [bare_get] at e
    split at e
    · rename_i h; rw [hg q (by simpa using h)]; exact e
    · cases e
  have hD' : s'.isDir D = true := by unfold FS.isDir at hD ⊢; rw [hg D (by simp [below])]; exact hD
  exact ⟨locate_mono (s := s.bare D) G hf hc (.inl rfl) (.inr (.inl rfl)) h, locate_mono (s := s.bare D) G hf hc (.inr rfl) (.inr (.inr (dir_nolink hD'))) h⟩
theorem short_all (s : FS) (hk : (s.nodes.map Prod.fst).Nodup) : ∃ B, Short s B := by
  suffices H : ∀ l : List (Path × Node), ∃ B, ∀ x ∈ l, x.1.length ≤ B by
    obtain ⟨B, h⟩ := H s.nodes; exact ⟨B, fun q n e => h _ ((mem_get hk).2 e)⟩
  intro l
  induction l with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons x l ih => obtain ⟨B, h⟩ := ih; exact ⟨max x.1.length B, fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; exact Nat.le_max_left _ _; exact Nat.le_trans (h y hy) (Nat.le_max_right _ _)⟩
theorem safe_eq (n : Nat) (t : Txt) (fd : O) (s : FS) : rmtreeSafe (RW cb) n (.path t) fd ox s = match rmLoop cb ox n (s, ([⟨.lstat, fd, .path t, none⟩], "")) with
    | (.ok a, (s, c)) => finallyX (pure a) (eachX (closeAll (RW cb) ox) c.1 ()) s
    | (.error e, (s, c)) => finallyX (raise e) (eachX (closeAll (RW cb) ox) c.1 ()) s := by
  have h : ((RW cb).test "isinstance(_, bytes)" [.path t] >>= fun b => if b = true then (RW cb).call "os.fsdecode(_)" [.path t] else pure (.path t)) s = (.ok (.path t), s) := rfl
  unfold rmtreeSafe; rw [bind_run, h]; dsimp only; unfold within
  unfold rmLoop; rw [rmBody_eq]
  rcases whileX _ _ _ _ _ with ⟨_ | _, s, c⟩ <;> rfl
/-- A directory is removed with all that is in it; all else, the descriptors too, is as it was, and `onexc` is not called. -/
theorem rmtree_tree {s : FS} (hw : Wf s) {t : Txt} {fd : O} {D : Path} (hd : s.isDir D = true) (hp : Direct s (asFd fd) t D) (hs : t.special = false) (hm : ∀ q n, s.get q = some n → D.isPrefixOf q = true → s.isMount q = false) :
    ∃ s', After s s' D.isPrefixOf ∧ s'.fd = s.fd ∧ ∃ N, ∀ n, N ≤ n → rmtreeSafe (RW cb) n (.path t) fd ox s = (.ok (), s') := by
  obtain ⟨i, hD⟩ := isDir_iff.1 hd
  obtain ⟨B, hB⟩ := short_all s hw.keys
  obtain ⟨m, s', g, h1, h2, h3⟩ := clears cb ox B s fd (.path t) (.path t) none [] "" D i B .path hw hB (Nat.le_add_left _ _) hD (hm _ _ hD (by simp [List.isPrefixOf_iff_prefix])) (fun q n e h _ => hm q n e h) hs (fun _ _ _ h => nomatch h)
    (direct_all hp hd)
  refine ⟨s', h1, h2, m + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [safe_eq, show m + 1 + k = (k + 1) + m by omega, h3, rmLoop_nil]; rfl
end
end PyLean.TextLibs.Fs
