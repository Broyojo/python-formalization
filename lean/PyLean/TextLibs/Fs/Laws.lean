import PyLean.TextLibs.Fs.Fail
import PyLean.TextLibs.Fs.Copy
import Lean.Elab.Tactic

/-! The laws of `copyfileobj`, `_fastcopy_sendfile`, `copytree`, `rmtree` by descriptor and `move` as statements about any function, with proofs for the bodies and wrong functions that fail -/

namespace PyLean.TextLibs.Fs

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX finallyX bind_run pure_run raise_run)

set_option maxRecDepth 20000

/-- `rfl` that only the kernel checks -/
elab "krfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, a, _) := (← Lean.instantiateMVars (← g.getType)).eq? | throwError "no equation"
  g.assign (← Lean.Meta.mkEqRefl a)
  Lean.Elab.Tactic.replaceMainGoal []

/-- From the position of `x` all bytes go to the position of `y`; both positions are after them, and nothing else changes. -/
def CopyLaw (copy : Nat → Nat → Nat → Option Int → F Unit) : Prop :=
  ∀ (s : FS) (x y i j p1 p2 : Nat) (length : Option Int), s.fd x = some (.file i p1 false) → s.fd y = some (.file j p2 true) → i ≠ j →
    let D := (s.data i).drop p1
    ∃ N, ∀ n, N ≤ n → copy n x y length s = (.ok (), { s with
      data := fun k => if k = j then splice (s.data j) p2 D else s.data k
      fds := (s.fds.set x (some (.file i (p1 + D.length) false))).set y (some (.file j (p2 + D.length) true)) })
/-- All bytes of the file of `x`, from its beginning, go to the position of `y`; the position of `x` stays. -/
def SendLaw (send : Nat → Nat → Nat → F Unit) : Prop :=
  ∀ (s : FS) (x y i j p1 p2 : Nat), s.fd x = some (.file i p1 false) → s.fd y = some (.file j p2 true) → i ≠ j →
    ∃ N, ∀ n, N ≤ n → send n x y s = (.ok (), { s with
      data := fun k => if k = j then splice (s.data j) p2 (s.data i) else s.data k
      fds := s.fds.set y (some (.file j (p2 + (s.data i).length) true)) })
def TreeLaw (ct : Nat → Txt → Txt → F O) : Prop :=
  ∀ (s : FS) (a b : Txt) (A T : Path), Wf s → s.locate none a true = .ok A → s.isDir A = true → b.Ok → b.special = false → s.locate none b false = .ok T →
    (s.get T = none → A.isPrefixOf T = false → ∃ N, ∀ n, N ≤ n → ∃ u, ct n a b s = (.ok (.path b), u) ∧ u.fd = s.fd ∧
      ∀ q, u.view q = if T.isPrefixOf q = true then s.view (A ++ q.drop T.length) else s.view q) ∧
    (s.get T ≠ none → ∀ n, ct n a b s = (.error (.err .EEXIST), s))
def fdO : Option Nat → O | none => .none | some n => .int n
def RemoveLaw (rm : Nat → (List O → F O) → Txt → Option Nat → F Unit) : Prop :=
  (∀ (s : FS) (onexc : List O → F O) (t : Txt) (fd : Option Nat) (D : Path), Wf s → s.isDir D = true → t.special = false → Direct s fd t D → (∀ q n, s.get q = some n → D.isPrefixOf q = true → s.isMount q = false) →
    ∃ s', (∃ N, ∀ n, N ≤ n → rm n onexc t fd s = (.ok (), s')) ∧ (∀ q, s'.get q = if D.isPrefixOf q = true then none else s.get q) ∧ s'.data = s.data ∧ s'.fd = s.fd) ∧
  ∀ (s : FS) (t : Txt) (fd : Option Nat), Wf s → (∀ m, s.stat fd t false = .ok m → m.kind ≠ .dir) → ∀ n, ∃ e s', rm (n + 1) loud t fd s = (.error e, s') ∧ s'.nodes = s.nodes ∧ s'.data = s.data ∧ s'.fd = s.fd
def MoveLaw (mv : Nat → Nat → Txt → Txt → F O) : Prop :=
  ∀ (s : FS) (a b : Txt) (A : Path) (m : Node), Wf s → a.Ok → s.locate none a false = .ok A → a.special = false → a.slash = false → s.get A = some m → s.isMount A = false → (m.kind = .dir → Direct s none a A) → b.Ok →
    (∀ r T, Goes s a b r T → s.get T = none →
      (A.isPrefixOf T = false → ∃ N, ∀ n, N ≤ n → ∃ K, ∀ k, K ≤ k → ∃ u, mv n k a b s = (.ok (.path r), u) ∧ ∀ q, u.view q = if A.isPrefixOf q = true then none else if T.isPrefixOf q = true then s.view (A ++ q.drop T.length) else s.view q) ∧
      (A.isPrefixOf T = true → s.locate none b true ≠ .ok A → m.kind = .dir → ∀ n k, ∃ l, mv n k a b s = (.error (.exc "Error" l), s))) ∧
    ∀ B c x, s.locate none b true = .ok B → s.isDir B = true → A ≠ B → a.last = some c → s.get (B ++ [c]) = some x → (∀ t, x.kind ≠ .link t) → ∀ n k, ∃ l, mv n k a b s = (.error (.exc "Error" l), s)

def copyB (n x y : Nat) (length : Option Int) : F Unit := copyfileobj (fsW {}) n (.file x) (.file y) (length.map .int)
def sendB (n x y : Nat) : F Unit := sendfile (fsW {}) n (.file x) (.file y)
def treeB (n : Nat) (a b : Txt) : F O := copytree (treeW n) (.path a) (.path b) keep
def rmB (n : Nat) (cb : List O → F O) (t : Txt) (fd : Option Nat) : F Unit := rmtreeSafe (fsW { cb }) n (.path t) (fdO fd) (.glob "onexc")
def mvB (n k : Nat) (a b : Txt) : F O := move (mvW n k) (.path a) (.path b) none

theorem fds_ne {s : FS} {x y i j p1 p2 : Nat} (hx : s.fd x = some (.file i p1 false)) (hy : s.fd y = some (.file j p2 true)) : x ≠ y := by rintro rfl; rw [hx] at hy; cases hy
theorem copy_law : CopyLaw copyB := by
  intro s x y i j p1 p2 length hx hy hij
  obtain ⟨N, h⟩ := copy_all (fds_ne hx hy) hij hx hy length
  exact ⟨N, fun n hn => (h n hn).trans (by unfold cop at1; rw [List.take_length])⟩
theorem send_law : SendLaw sendB := by
  intro s x y i j p1 p2 hx hy hij
  obtain ⟨N, h⟩ := send_all (fds_ne hx hy) hij hx hy
  exact ⟨N, fun n hn => (h n hn).trans (by unfold cop; rw [List.take_length])⟩
theorem tree_law : TreeLaw treeB := by
  intro s a b A T hw ha hA ob hs hb
  refine ⟨fun hT hAT => ?_, fun hT n => ?_⟩
  · obtain ⟨N, h⟩ := copytree_tree hw (x := .path a) (fun _ h => nomatch h) ha hA ob hs hb hT hAT
    exact ⟨N, fun n hn => by obtain ⟨u, h1, h2, h3⟩ := h n hn; exact ⟨u, h1, h2.fd, h3⟩⟩
  · obtain ⟨i, eA⟩ := isDir_iff.1 hA
    have M : FS.makedirs false (b.comps.length + 1) s b = (.error .EEXIST, s) := by
      obtain ⟨D, c, _, _, _, hD, hh⟩ := locate_split ob hs hb
      have A : ¬(b.head.comps ≠ [] ∧ kindIs s none b.head true (fun _ => true) = false) := by
        rintro ⟨h1, h2⟩
        have hh := hh.resolve_left h1
        obtain ⟨i, e⟩ := isDir_iff.1 hD
        unfold kindIs at h2; rw [stat_of (look_of (by rw [Bool.true_or]; exact hh) e (.inl rfl))] at h2; cases h2
      have mk : s.mkdir b = .error .EEXIST := by
        unfold FS.mkdir; rw [hb]; show (if _ then _ else _) = _
        exact ite_eq_left (.inr (by cases x : s.get T; exact (hT x).elim; rfl))
      have M (P : Prop) [Decidable P] (h : ¬P) : FS.makedirs.make false s P b = (.error .EEXIST, s) := by
        unfold FS.makedirs.make; rw [ite_eq_right (fun x => h x.1), mk]; dsimp only; rw [ite_eq_right (by simp)]
      unfold FS.makedirs
      show (match (if b.head.comps ≠ [] ∧ kindIs s none b.head true (fun _ => true) = false then _ else _ : R Unit × FS) with | (.error e, s) => _ | (.ok _, s) => _) = _
      rw [ite_eq_right A]; exact M _ A
    have G (ct : List O → F O) : copytree (fsW { ct, inner := innerOf ct }) (.path a) (.path b) keep s = (.error (.err .EEXIST), s) := by
      have R1 : (fsW { ct, inner := innerOf ct }).call "os.scandir(_)" [.path a] s = (.ok (.lst ((s.kids A).map (entry a))), s) := by
        have : (fsW { ct, inner := innerOf ct }).call "os.scandir(_)" [.path a] = ask (fun s => s.scandir a) fun l => .lst (l.map (entry a)) := rfl
        have hC : s.scandir a = .ok (s.kids A) := by
          unfold FS.scandir; rw [look_of (by rw [Bool.true_or]; exact ha) eA (.inr rfl)]; rfl
        rw [this]; unfold ask; dsimp only; rw [hC]
      have R2 : innerOf ct [.lst ((s.kids A).map (entry a)), .path a, .path b, .bool true, .none, .glob "copy2", .bool false, .bool false] s = (.error (.err .EEXIST), s) := by
        show copytree_ (CW ct) ((s.kids A).map (entry a)) (.path a) (.path b) keep s = _
        unfold copytree_
        have N : (CW ct).isNone keep.ignore = true := rfl
        have M' : (CW ct).call "os.makedirs(_, exist_ok=_)" [.path b, keep.exist] s = (.error (.err .EEXIST), s) := by
          rw [c_mkdirs]; show (match FS.makedirs false (b.comps.length + 1) s b with | (.ok _, s) => _ | (.error e, s) => _) = _; rw [M]
        simp only [N, bind_run, pure_run, ite_true, do_, M']
      unfold copytree withX
      have Q (n : String) (a : List O) (h : (fsW { ct, inner := innerOf ct }).call n a = pure .none) : do_ (fsW { ct, inner := innerOf ct }) n a s = (.ok (), s) := by unfold do_; rw [bind_run, h]; rfl
      simp only [bind_run, Q "sys.audit(_, _, _)" _ rfl, R1, finallyX]
      exact R2
    cases n <;> exact G _
theorem asFd_fdO (fd : Option Nat) : asFd (fdO fd) = fd := by cases fd <;> rfl
theorem remove_law : RemoveLaw rmB := by
  refine ⟨fun s cb t fd D hw hD hs hp hm => ?_, fun s t fd hw h n => ?_⟩
  · obtain ⟨s', h1, h2, h3⟩ := rmtree_tree cb (.glob "onexc") hw (fd := fdO fd) hD (by rw [asFd_fdO]; exact hp) hs hm
    exact ⟨s', h3, h1.get, h1.data, h2⟩
  · exact rmtree_else hw (by rw [asFd_fdO]; exact h) n
theorem move_law : MoveLaw mvB := by
  intro s a b A m hw oa ha hsa hla hA hm hD ob
  refine ⟨fun r T hg hT => ⟨fun hAT => move_tree hw oa ha hsa hla hA hm hD ob hg hT hAT, fun hAT hAB hk n k => ?_⟩, fun B c x hb hB hAB hc hx hl n k => move_exists hw oa ha hsa hla hA hb hB hAB hc hx hl n k⟩
  obtain ⟨i, kd⟩ := m; cases hk
  exact move_inside hw oa ha hsa hla hA hg hT hAT hAB n k

/-! ### Wrong functions -/

instance exceptEq {α β : Type} [DecidableEq α] [DecidableEq β] : DecidableEq (Except α β)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => .isFalse fun e => nomatch e
  | .error _, .ok _ => .isFalse fun e => nomatch e

/-- The root with `/a/f` with the bytes 7 and 8, the directory `/b`, on which another file system is mounted, and the link `/l` to `a` -/
def base : FS := { data := fun i => if i = 2 then [7, 8] else [], mount := some [98] }
def tx (l : List Name) : Txt := { comps := l }
def d1 : FS := base.add [[97]] .dir
def d2 : FS := d1.add [[97], [102]] .file
def d3 : FS := d2.add [[98]] .dir
def demo : FS := d3.add [[108]] (.link (tx [[97]]))
theorem base_wf : Wf base := by
  have G (q : Path) (n : Node) (e : base.get q = some n) : q = [] ∧ n = ⟨0, .dir⟩ := by
    have := (mem_get (s := base) (by decide)).2 e; simpa [base] using this
  exact ⟨by decide, by decide, fun p c n e => by simpa using (G _ _ e).1, fun p q n m a b _ => (G _ _ a).1.trans (G _ _ b).1.symm, fun p n e => by rw [(G _ _ e).2]; decide, fun p c n e => by simpa using (G _ _ e).1, fun p i t e => by simpa using (G _ _ e).2⟩
theorem demo_wf : Wf demo :=
  add_wf (D := []) (add_wf (D := []) (k := .dir) (add_wf (D := [[97]]) (k := .file) (add_wf (D := []) (k := .dir) base_wf (by decide) (by unfold Plain; decide) (by decide) fun _ h => nomatch h) (by decide) (by unfold Plain; decide) (by decide) fun _ h => nomatch h)
    (by decide) (by unfold Plain; decide) (by decide) fun _ h => nomatch h) (by decide) (by unfold Plain; decide) (by decide) fun t h => by cases h; decide
def isOk {α : Type} (r : Res FS O α) : Bool := match r.1 with | .ok _ => true | .error _ => false

/-- `s` with two files open: 0 for reading that of `/a/f`, and 1 a new one for writing -/
def open2 : FS := { demo with fds := [some (.file 2 0 false), some (.file 9 0 true)] }
theorem CopyLaw.at_ {copy : Nat → Nat → Nat → Option Int → F Unit} (h : CopyLaw copy) : ∃ N, (copy (N + 9) 0 1 (some 1) open2).2.data 9 = [7, 8] := by
  obtain ⟨N, h⟩ := h open2 0 1 2 9 0 0 (some 1) rfl rfl (by decide)
  exact ⟨N, by rw [h _ (Nat.le_add_right _ _)]; decide⟩
theorem copy_wrong1 : ¬CopyLaw fun n x y l => copyB n y x l := fun h => by obtain ⟨N, h⟩ := h.at_; rw [show ((copyB (N + 9) 1 0 (some 1) open2).2.data 9) = [] by krfl] at h; cases h
/-- One read and one write -/
theorem copy_wrong2 : ¬CopyLaw fun _ x y l => ((fsW {}).call "_(_)" [.clo "read" [.file x], .int (l.getD 262144)] >>= fun b => do_ (fsW {}) "_(_)" [.clo "write" [.file y], b]) := fun h => by
  obtain ⟨N, h⟩ := h.at_; exact absurd h (by decide +kernel)
theorem copy_wrong3 : ¬CopyLaw fun _ _ _ _ => pure () := fun h => by obtain ⟨N, h⟩ := h.at_; exact absurd h (by decide +kernel)
theorem SendLaw.at_ {send : Nat → Nat → Nat → F Unit} (h : SendLaw send) : ∃ N, (send (N + 9) 0 1 open2).2.data 9 = [7, 8] := by
  obtain ⟨N, h⟩ := h open2 0 1 2 9 0 0 rfl rfl (by decide)
  exact ⟨N, by rw [h _ (Nat.le_add_right _ _)]; decide⟩
theorem send_wrong1 : ¬SendLaw fun n x y => sendB n y x := fun h => by obtain ⟨N, h⟩ := h.at_; rw [show ((sendB (N + 9) 1 0 open2).2.data 9) = [] by krfl] at h; cases h
/-- Each block from one byte later -/
def later (a : List O) : List O := match a with | [p, q, .int o, z] => [p, q, .int (o + 1), z] | _ => a
theorem send_wrong2 : ¬SendLaw fun n x y => sendfile { fsW {} with num := fun m a => (fsW {}).num m (later a) } n (.file x) (.file y) := fun h => by
  obtain ⟨N, h⟩ := h.at_
  rw [show ((sendfile { fsW {} with num := fun m a => (fsW {}).num m (later a) } (N + 9) (.file 0) (.file 1) open2).2.data 9) = [8] by krfl] at h; cases h
theorem send_wrong3 : ¬SendLaw fun _ _ _ => pure () := fun h => by obtain ⟨N, h⟩ := h.at_; exact absurd h (by decide +kernel)

theorem TreeLaw.at_ {ct : Nat → Txt → Txt → F O} (h : TreeLaw ct) : ∃ N, (ct (N + 3) (tx [[97]]) (tx [[99]]) demo).2.view [[99], [102]] = some (.file [7, 8]) := by
  obtain ⟨N, h⟩ := (h demo (tx [[97]]) (tx [[99]]) [[97]] [[99]] demo_wf (by decide) (by decide) (by unfold Txt.Ok; decide) (by decide) (by decide)).1 (by decide) (by decide)
  obtain ⟨u, h1, _, h2⟩ := h (N + 3) (Nat.le_add_right _ _)
  exact ⟨N, by rw [h1, h2]; decide⟩
/-- `copytree` in a world where some calls are others -/
def treeM (g : World FS O → World FS O) : Nat → World FS O
  | 0 => g (fsW { inner := fun a => copytree_ (g (fsW {})) (unl (a.getD 0 .none)) (a.getD 1 .none) (a.getD 2 .none) (opts a 3) })
  | n + 1 => let ct := fun a => copytree (treeM g n) (a.getD 0 .none) (a.getD 1 .none) (opts a 2); g (fsW { ct, inner := fun a => copytree_ (g (fsW { ct })) (unl (a.getD 0 .none)) (a.getD 1 .none) (a.getD 2 .none) (opts a 3) })
/-- Without the call `n` -/
def drop (n : String) (W : World FS O) : World FS O := { W with call := fun m a => if m = n then pure .none else W.call m a }
/-- The files are not copied. -/
theorem tree_wrong1 : ¬TreeLaw fun n a b => copytree (treeM (drop "_(_, _)") n) (.path a) (.path b) keep := fun h => by
  obtain ⟨N, h⟩ := h.at_
  rw [show ((copytree (treeM (drop "_(_, _)") (N + 3)) (.path (tx [[97]])) (.path (tx [[99]])) keep demo).2.view [[99], [102]]) = none by krfl] at h; cases h
/-- Into a directory that is there -/
theorem tree_wrong2 : ¬TreeLaw fun n a b => copytree (treeW n) (.path a) (.path b) { keep with exist := .bool true } := fun h => by
  have := (h demo (tx [[97]]) (tx [[98]]) [[97]] [[98]] demo_wf (by decide) (by decide) (by unfold Txt.Ok; decide) (by decide) (by decide)).2 (by decide) 0
  have := congrArg isOk this
  exact absurd this (by decide +kernel)
theorem tree_wrong3 : ¬TreeLaw fun n a b => treeB n b a := fun h => by
  obtain ⟨N, h⟩ := h.at_
  rw [show ((treeB (N + 3) (tx [[99]]) (tx [[97]]) demo).2.view [[99], [102]]) = none by krfl] at h; cases h
/-- The links are followed: a file where the source has a link. -/
theorem tree_wrong4 : ¬TreeLaw fun n a b => copytree (treeW n) (.path a) (.path b) { keep with symlinks := .bool false } := fun h => by
  let s : FS := demo.add [[97], [107]] (.link (tx [[102]]))
  have hs : Wf s := add_wf (D := [[97]]) demo_wf (by decide) (by unfold Plain; decide) (by decide) fun t h => by cases h; decide
  obtain ⟨N, h⟩ := (h s (tx [[97]]) (tx [[99]]) [[97]] [[99]] hs (by decide) (by decide) (by unfold Txt.Ok; decide) (by decide) (by decide)).1 (by decide) (by decide)
  obtain ⟨u, h1, _, h2⟩ := h (N + 3) (Nat.le_add_right _ _)
  have h2 := h2 [[99], [107]]
  have e : ((copytree (treeW (N + 3)) (.path (tx [[97]])) (.path (tx [[99]])) { keep with symlinks := .bool false } s).2.view [[99], [107]]) = some (.file [7, 8]) := by krfl
  rw [show copytree (treeW (N + 3)) (.path (tx [[97]])) (.path (tx [[99]])) { keep with symlinks := .bool false } s = _ from h1, h2] at e; exact absurd e (by decide)

theorem RemoveLaw.at_ {rm : Nat → (List O → F O) → Txt → Option Nat → F Unit} (h : RemoveLaw rm) : ∃ N, isOk (rm (N + 9) loud (tx [[97]]) none demo) = true ∧ ((rm (N + 9) loud (tx [[97]]) none demo).2.get [[97]]) = none := by
  obtain ⟨s', ⟨N, h⟩, h2, _⟩ := h.1 demo loud (tx [[97]]) none [[97]] demo_wf (by decide) (by decide) (by unfold Direct; decide) (fun q n e h => by
    obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 h; rfl)
  exact ⟨N, by rw [h _ (Nat.le_add_right _ _)]; rfl, by rw [h _ (Nat.le_add_right _ _)]; exact h2 _⟩
/-- `rmtree` in a world where a call has other arguments -/
def rmM (g : String → List O → List O) (n : Nat) (cb : List O → F O) (t : Txt) (fd : Option Nat) : F Unit := rmtreeSafe { fsW { cb } with call := fun m a => (fsW { cb }).call m (g m a) } n (.path t) (fdO fd) (.glob "onexc")
/-- `os.unlink(name)`, without `dir_fd` -/
def noFd (m : String) (a : List O) : List O := if m = "os.unlink(_, dir_fd=_)" then [a.getD 0 .none, .none] else a
theorem remove_wrong1 : ¬RemoveLaw (rmM noFd) := fun h => by
  obtain ⟨N, h, _⟩ := h.at_
  rw [show isOk (rmM noFd (N + 9) loud (tx [[97]]) none demo) = false by krfl] at h; cases h
/-- `os.unlink(fullname, dir_fd=topfd)`, here for the files in the tree itself -/
def fullPath (t : Txt) (m : String) (a : List O) : List O := if m = "os.unlink(_, dir_fd=_)" then [.path (t.join (match a.getD 0 .none with | .str c => c | _ => [])), a.getD 1 .none] else a
theorem remove_wrong2 : ¬RemoveLaw fun n cb t fd => rmM (fullPath t) n cb t fd := fun h => by
  obtain ⟨N, h, _⟩ := h.at_
  rw [show isOk (rmM (fullPath (tx [[97]])) (N + 9) loud (tx [[97]]) none demo) = false by krfl] at h; cases h
/-- `os.unlink(fullname)`: right for a path, but not with `dir_fd`: here the tree is `f`'s directory `a`, by a descriptor of `/`, and the working directory is `/b`. -/
def fullNoFd (t : Txt) (m : String) (a : List O) : List O := if m = "os.unlink(_, dir_fd=_)" then [.path (t.join (match a.getD 0 .none with | .str c => c | _ => [])), .none] else a
def away : FS := { demo with fds := [some (.dir [] 0)], cwd := ([[98]], 3) }
theorem remove_wrong3 : ¬RemoveLaw fun n cb t fd => rmM (fullNoFd t) n cb t fd := fun h => by
  have w : Wf away := ⟨demo_wf.1, demo_wf.2, demo_wf.3, demo_wf.4, demo_wf.5, demo_wf.6, demo_wf.7⟩
  obtain ⟨s', ⟨N, h⟩, _⟩ := h.1 away loud (tx [[97]]) (some 0) [[97]] w (by decide) (by decide) (by unfold Direct; decide) (fun q n e h => by
    obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 h; rfl)
  have h := congrArg isOk (h (N + 9) (Nat.le_add_right _ _))
  rw [show isOk (rmM (fullNoFd (tx [[97]])) (N + 9) loud (tx [[97]]) (some 0) away) = false by krfl] at h; cases h
/-- The first `os.lstat` follows a link: what is in the directory that it leads to is removed. -/
def rmFollow (n : Nat) (cb : List O → F O) (t : Txt) (fd : Option Nat) : F Unit :=
  rmtreeSafe { fsW { cb } with call := fun m a => if m = "os.lstat(_, dir_fd=_)" then ask (fun s => s.stat (asFd (a.getD 1 .none)) (asTxt (a.getD 0 .none)) true) .stat else (fsW { cb }).call m a } n (.path t) (fdO fd) (.glob "onexc")
theorem remove_wrong4 : ¬RemoveLaw rmFollow := fun h => by
  obtain ⟨e, s', h1, h2, _⟩ := h.2 demo (tx [[108]]) none demo_wf (by intro m h; have : demo.stat none (tx [[108]]) false = .ok ⟨4, .link (tx [[97]])⟩ := by decide
                                                                      rw [this] at h; cases h; decide) 9
  have h3 : ((rmFollow 10 loud (tx [[108]]) none demo).2.get [[97], [102]]) = none := by decide +kernel
  rw [show rmFollow 10 loud (tx [[108]]) none demo = (.error e, s') from h1, FS.get, h2] at h3
  exact absurd h3 (by decide)

/-- From `/a` to `/c`, and into the other file system at `/b` -/
theorem MoveLaw.at_ {mv : Nat → Nat → Txt → Txt → F O} (h : MoveLaw mv) : (∃ N K, isOk (mv (N + 3) (K + 9) (tx [[97]]) (tx [[99]]) demo) = true) ∧
    ∃ N K, (mv (N + 3) (K + 9) (tx [[97]]) (tx [[98]]) demo).2.view [[97]] = none ∧ (mv (N + 3) (K + 9) (tx [[97]]) (tx [[98]]) demo).2.view [[98], [97], [102]] = some (.file [7, 8]) := by
  have h := h demo (tx [[97]]) 
  constructor
  · obtain ⟨N, h⟩ := ((h (tx [[99]]) [[97]] ⟨1, .dir⟩ demo_wf (by unfold Txt.Ok; decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => by unfold Direct; decide) (by unfold Txt.Ok; decide)).1 (tx [[99]]) [[99]] (.inl ⟨rfl, by decide, by decide, by decide⟩) (by decide)).1 (by decide)
    obtain ⟨K, h⟩ := h (N + 3) (Nat.le_add_right _ _)
    obtain ⟨u, h, _⟩ := h (K + 9) (Nat.le_add_right _ _)
    exact ⟨N, K, by rw [h]; rfl⟩
  · obtain ⟨N, h⟩ := ((h (tx [[98]]) [[97]] ⟨1, .dir⟩ demo_wf (by unfold Txt.Ok; decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => by unfold Direct; decide) (by unfold Txt.Ok; decide)).1 _ [[98], [97]] (.inr ⟨[[98]], [97], by decide, by decide, by decide, rfl, by decide⟩) (by decide)).1 (by decide)
    obtain ⟨K, h⟩ := h (N + 3) (Nat.le_add_right _ _)
    obtain ⟨u, h, h2⟩ := h (K + 9) (Nat.le_add_right _ _)
    exact ⟨N, K, by rw [h, h2]; decide, by rw [h, h2]; decide⟩
theorem move_wrong1 : ¬MoveLaw fun n k a b => mvB n k b a := fun h => by
  obtain ⟨⟨N, K, h⟩, _⟩ := h.at_
  rw [show isOk (mvB (N + 3) (K + 9) (tx [[99]]) (tx [[97]]) demo) = false by krfl] at h; cases h
/-- The source stays after a copy. -/
theorem move_wrong2 : ¬MoveLaw fun n k a b => move (drop "rmtree(_)" (mvW n k)) (.path a) (.path b) none := fun h => by
  obtain ⟨_, N, K, h, _⟩ := h.at_
  rw [show ((move (drop "rmtree(_)" (mvW (N + 3) (K + 9))) (.path (tx [[97]])) (.path (tx [[98]])) none demo).2.view [[97]]) = some .dir by krfl] at h; cases h
/-- The source goes, but nothing is copied. -/
theorem move_wrong3 : ¬MoveLaw fun n k a b => move (drop "copytree(_, _, copy_function=_, symlinks=_)" (mvW n k)) (.path a) (.path b) none := fun h => by
  obtain ⟨_, N, K, _, h⟩ := h.at_
  rw [show ((move (drop "copytree(_, _, copy_function=_, symlinks=_)" (mvW (N + 3) (K + 9))) (.path (tx [[97]])) (.path (tx [[98]])) none demo).2.view [[98], [97], [102]]) = none by krfl] at h; cases h
end PyLean.TextLibs.Fs
