import PyLean.TextLibs.Fs.Move

set_option maxRecDepth 20000

/-! `rmtree` for what is no directory, and `move` to a place that is taken or inside of the source: an exception, and nothing changes. -/

namespace PyLean.TextLibs.Fs

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX finallyX bind_run pure_run raise_run cs)

/-- `onexc` as `rmtree` has it without arguments: it raises. -/
def loud (a : List O) : F O := raise (a.getD 3 .none)
section
set_option maxRecDepth 20000
theorem r_cb (a : List O) : (RW loud).call "_(_, _, _, direntry=_, dir_fd=_)" a = raise (a.getD 3 .none) := rfl
theorem r_oserr (e : Errno) : (RW loud).isExc "OSError" (.err e) = true := rfl
theorem r_osexc (l) : (RW loud).isExc "OSError" (.exc "OSError" l) = true := rfl
theorem r_noent (l) : (RW loud).isExc "FileNotFoundError" (.exc "OSError" l) = false := rfl
end
theorem with_isExc (n e) : ((RW loud).with (Keep O)).isExc n e = (RW loud).isExc n e := rfl
/-- An exception of the first step ends it, and what is on the stack is closed. -/
theorem safe_fails {n : Nat} {t : Txt} {fd ox : O} {s s1 : FS} {e : O} {l : List (Job O)} {f : String} (h : step (RW loud) ox (s, ([⟨.lstat, fd, .path t, none⟩], "")) = (.error e, (s1, (l, f)))) :
    rmtreeSafe (RW loud) (n + 1) (.path t) fd ox s = finallyX (raise e) (eachX (closeAll (RW loud) ox) l ()) s1 := by
  rw [safe_eq]
  have : rmLoop loud ox (n + 1) (s, ([⟨.lstat, fd, .path t, none⟩], "")) = (.error e, (s1, (l, f))) := by
    unfold rmLoop whileX rmBody; simp only [bind_run, getC, List.isEmpty_cons, Bool.false_eq_true, ite_false, h]
  rw [this]
/-- What names no directory, and a link to one too: an exception, and all is as it was. -/
theorem rmtree_else {s : FS} (hw : Wf s) {t : Txt} {fd ox : O} (h : ∀ m, s.stat (asFd fd) t false = .ok m → m.kind ≠ .dir) (n : Nat) :
    ∃ e s', rmtreeSafe (RW loud) (n + 1) (.path t) fd ox s = (.error e, s') ∧ s'.nodes = s.nodes ∧ s'.data = s.data ∧ s'.fd = s.fd := by
  rcases x : s.stat (asFd fd) t false with e | m
  · have : step (RW loud) ox (s, ([⟨.lstat, fd, .path t, none⟩], "")) = (.error (.err e), (s, ([], "os.lstat"))) := by
      simp only [step, bind_run, getC, setC, fnName, pure_run, openDir, with_call, low, r_lstat, ask, asTxt, x, tryX, on2, with_isExc, r_oserr, Option.isNone_none, true_or, ite_true]
      cases e <;> rfl
    exact ⟨_, s, (safe_fails this).trans rfl, rfl, rfl, rfl⟩
  · have hm := h m x
    rcases y : s.openR (asFd fd) t with e | ⟨d, s1⟩
    · have : step (RW loud) ox (s, ([⟨.lstat, fd, .path t, none⟩], "")) = (.error (.err e), (s, ([], "os.open"))) := by
        simp only [step, bind_run, getC, setC, fnName, pure_run, openDir, openRest, now, with_call, low, r_lstat, r_open, updG, ask, asTxt, x, y, tryX, on2, with_isExc, r_oserr, Option.isNone_none, true_or, ite_true]
        cases e <;> rfl
      exact ⟨_, s, (safe_fails this).trans rfl, rfl, rfl, rfl⟩
    · -- it was opened: another file, or a file that cannot be listed
      obtain ⟨p, m', hl, hd⟩ : ∃ p m', s.look (asFd fd) t true = .ok (p, m') ∧ s.alloc (match m'.kind with | .dir => .dir p m'.ino | _ => .file m'.ino 0 false) = (d, s1) := by
        unfold FS.openR at y; rcases z : s.look (asFd fd) t true with e | ⟨p, m'⟩ <;> rw [z] at y
        · cases y
        · exact ⟨p, m', rfl, by injection y⟩
      have gp : s.get p = some m' := by
        unfold FS.look at hl; rcases z : s.locate (asFd fd) t (true || t.slash) with e | p' <;> rw [z] at hl
        · cases hl
        · change (match s.get p' with | none => _ | some n => _) = _ at hl
          rcases z' : s.get p' with _ | m2 <;> rw [z'] at hl
          · cases hl
          · dsimp only at hl; split at hl
            · cases hl
            · cases hl; exact z'
      obtain ⟨q, gq⟩ : ∃ q, s.get q = some m := by
        unfold FS.stat FS.look at x; rcases z : s.locate (asFd fd) t (false || t.slash) with e | p' <;> rw [z] at x
        · cases x
        · refine ⟨p', ?_⟩
          simp only [bind, Except.bind, pure, Except.pure] at x
          rcases z' : s.get p' with _ | m2 <;> rw [z'] at x
          · cases x
          · dsimp only at x; by_cases hh : t.slash = true ∧ m2.kind ≠ .dir
            · rw [ite_eq_left hh] at x; cases x
            · rw [ite_eq_right hh] at x; cases x; rfl
      generalize hdd : (match m'.kind with | .dir => Desc.dir p m'.ino | _ => .file m'.ino 0 false) = dd at hd
      have A := fd_alloc s dd; have Fr := fd_free s dd; rw [hd] at A Fr; dsimp only at A Fr
      have sn : s1.nodes = s.nodes ∧ s1.data = s.data := by have := congrArg Prod.snd hd; dsimp only at this; rw [← this]; exact ⟨rfl, rfl⟩
      have fdd : s1.fd d = some dd := by rw [A, ite_eq_left rfl]
      obtain ⟨mk, hf, hmk⟩ : ∃ k, s1.fstat d = .ok ⟨m'.ino, k⟩ ∧ True := by
        unfold FS.fstat; rw [fdd, ← hdd]; obtain ⟨i, k⟩ := m'; cases k <;> exact ⟨_, rfl, trivial⟩
      obtain ⟨w, hw1, a1, a2, _, _, _, a6⟩ := fd_close fdd
      have back : w.fd = s.fd := by funext j; rw [a6, A]; by_cases hj : j = d <;> simp [hj, Fr]
      have cl (l : List (Job O)) (hl : ∀ j ∈ l, j.func ≠ .close) (e : O) : finallyX (raise e : F Unit) (eachX (closeAll (RW loud) ox) (⟨.close, .int d, .path t, none⟩ :: l) ()) s1 = (.error e, w) := by
        have r (l : List (Job O)) (hl : ∀ j ∈ l, j.func ≠ .close) : eachX (closeAll (RW loud) ox) l () w = (.ok (), w) := by
          induction l with
          | nil => rfl
          | cons j l ih => unfold eachX closeAll; rw [ite_eq_right (hl j List.mem_cons_self)]; exact ih fun j h => hl j (List.mem_cons_of_mem _ h)
        have c : closeAll (RW loud) ox () ⟨.close, .int d, .path t, none⟩ s1 = (.ok (), w) := by
          unfold closeAll; simp only [ite_true, tryX, bind_run, do_, r_close, upd, asFd_int, Option.getD_some, hw1, pure_run]
        unfold finallyX eachX; simp only [raise_run, bind_run, c, r l hl]
      by_cases hi : m.ino = m'.ino
      · -- the same file: no directory, so `scandir` fails
        have : m = m' := by have := hw.inos _ _ _ _ gq gp hi; subst this; rw [gq] at gp; cases gp; rfl
        subst this
        have sc : s1.scanfd d = .error .ENOTDIR := by
          unfold FS.scanfd; rw [fdd, ← hdd]; obtain ⟨i, k⟩ := m; cases k <;> first | rfl | exact (hm rfl).elim
        have : step (RW loud) ox (s, ([⟨.lstat, fd, .path t, none⟩], "")) = (.error (.err .ENOTDIR), (s1, ([⟨.close, .int d, .path t, none⟩, ⟨.rmdir, fd, .path t, none⟩], "os.scandir"))) := by
          have ex : (RW loud).isExc "FileNotFoundError" (.err .ENOTDIR) = false := by decide +kernel
          have hf' := hf; rw [show (⟨m.ino, mk⟩ : Node) = ⟨m.ino, mk⟩ from rfl] at hf'
          simp [step, bind_run, getC, setC, fnName, pure_run, openDir, openRest, now, push, with_call, with_truth, with_glob', low, r_lstat, r_open, r_fstat, r_same, r_truth, r_scan, truthy, asks, finallyX, updG, ask, asFd_int, asTxt, x, y, hf, sc, tryX, on2, with_isExc, r_oserr, ex, tellFd, do_, r_cb, raise_run]
          rfl
        exact ⟨_, w, (safe_fails this).trans (cl _ (by simp) _), a1.trans sn.1, a2.trans sn.2, back⟩
      · have ne : (m.ino == m'.ino) = false := beq_eq_false_iff_ne.2 hi
        obtain ⟨e, he⟩ : ∃ e, step (RW loud) ox (s, ([⟨.lstat, fd, .path t, none⟩], "")) = (.error e, (s1, ([⟨.close, .int d, .path t, none⟩], "os.path.islink"))) := by
          refine ⟨.exc "OSError" [.str (cs "Cannot call rmtree on a symbolic link")], ?_⟩
          simp [step, bind_run, getC, setC, fnName, pure_run, openDir, openRest, now, push, with_call, with_truth, with_glob', low, r_lstat, r_open, r_fstat, r_same, r_truth, truthy, asks, finallyX, updG, ask, asFd_int, asTxt, x, y, hf, ne, tryX, on2, with_isExc, r_oserr, fail, raise_run, tellFd, do_, r_cb]
          rfl
        exact ⟨_, w, (safe_fails he).trans (cl _ (by simp) _), a1.trans sn.1, a2.trans sn.2, back⟩

/-! ### move -/

/-- The name is taken in the directory that is the target: an exception, and nothing changes. -/
theorem move_exists {s : FS} (hw : Wf s) {a b : Txt} {A B : Path} {m x : Node} {c : Name} (oa : a.Ok) (ha : s.locate none a false = .ok A) (hsa : a.special = false) (hla : a.slash = false) (hA : s.get A = some m) (hb : s.locate none b true = .ok B) (hB : s.isDir B = true)
    (hAB : A ≠ B) (hc : a.last = some c) (hx : s.get (B ++ [c]) = some x) (hl : ∀ t, x.kind ≠ .link t) (n k : Nat) : ∃ l, move (mvW n k) (.path a) (.path b) none s = (.error (.exc "Error" l), s) := by
  obtain ⟨c', r', e, hl', x1, x2⟩ := special_last hsa
  rw [hc] at hl'; cases hl'
  have pc : Plain c := ⟨oa c (by rw [e]; simp), x1, x2⟩
  have sl : (b.join c).slash = false := by rw [join_plain b pc]
  have hr : s.locate none (b.join c) true = .ok (B ++ [c]) := locate_join hb hB pc (.inr fun i t e => by rw [hx] at e; cases e; exact hl t rfl)
  obtain ⟨j, hBj⟩ := isDir_iff.1 hB
  have LB := stat_of (look_of (f := true) (by rw [Bool.true_or]; exact hb) hBj (.inr rfl))
  have K1 : kindIs s none b true isDirK = true := by unfold kindIs; rw [LB]; rfl
  have K2 : kindIs s none (b.join c) true (fun _ => true) = true := by unfold kindIs; rw [stat_of (look_of (by rw [Bool.true_or]; exact hr) hx (.inl sl))]
  have same := not_same (n := n) (k := k) hw (b := b) ha hla hA hb hBj hAB
  apply Exists.intro
  unfold move
  simp only [bind_run, do_, m_audit, pure_run, m_isdir, asTxt, K1, Bool.true_eq_false, ite_false]
  simp only [bind_run] at same
  rw [same]
  simp only [Bool.false_eq_true, ite_false, ite_true, bind_run, m_base, m_join, pure_run, asTxt, hc, Option.getD_some, m_exists, K2]
  rfl
/-- A directory into itself: an exception, and nothing changes. -/
theorem move_inside {s : FS} (hw : Wf s) {a b r : Txt} {A T : Path} {i : Nat} (oa : a.Ok) (ha : s.locate none a false = .ok A) (hsa : a.special = false) (hla : a.slash = false) (hA : s.get A = some ⟨i, .dir⟩)
    (hg : Goes s a b r T) (hT : s.get T = none) (hAT : A.isPrefixOf T = true) (hAB : s.locate none b true ≠ .ok A) (n k : Nat) : ∃ l, move (mvW n k) (.path a) (.path b) none s = (.error (.exc "Error" l), s) := by
  have hAd : s.isDir A = true := isDir_iff.2 ⟨i, hA⟩
  have hne : A ≠ T := by rintro rfl; rw [hT] at hA; cases hA
  have ha' : s.locate none a true = .ok A := locate_mono (s := s) (fun _ _ h => h) rfl rfl (.inr rfl) (.inr (.inr (dir_nolink hAd))) ha
  have L' := look_of (f := true) (by rw [Bool.true_or]; exact ha') hA (.inl hla)
  have L := look_of (f := false) (by rw [hla]; exact ha) hA (.inl hla)
  have K1 : kindIs s none a false isLinkK = false := by unfold kindIs; rw [stat_of L]; rfl
  have K2 : kindIs s none a true isDirK = true := by unfold kindIs; rw [stat_of L']; rfl
  have G (r : Txt) (hr : s.locate none r false = .ok T) (hsr : r.special = false) (hin : s.inside a b = true) : ∃ l, (do tryX (do_ (mvW n k) "os.rename(_, _)" [.path a, .path r]) (on (mvW n k) "OSError" fun _ => byCopy (mvW n k) (.path a) (.path b) (.path r) (.glob "copy2")); return O.path r : F O) s = (.error (.exc "Error" l), s) := by
    obtain ⟨e, he⟩ : ∃ e, s.rename a r = .error e := by
      unfold FS.rename; rw [ha, hr]
      change ∃ e, (if s.dev A.dropLast ≠ s.dev T.dropLast then _ else _) = _
      by_cases d : s.dev A.dropLast ≠ s.dev T.dropLast
      · exact ⟨_, ite_eq_left d⟩
      · rw [ite_eq_right d, ite_eq_right (by simp [hsa, hsr]), hA]; dsimp only
        exact ⟨_, ite_eq_left ⟨hne, hAT⟩⟩
    apply Exists.intro
    simp only [bind_run, do_, tryX, m_rename, upd, asTxt, he, on, m_exc, ite_true, byCopy, m_islink, m_isdir, K1, K2, m_inside, hin, Bool.false_eq_true, ite_false]
    rfl
  rcases hg with ⟨rfl, hsb, hlb, hb⟩ | ⟨B, c, hb, hB, hc, rfl, rfl⟩
  · have hb' : s.locate none r true = .ok T := locate_mono (s := s) (fun _ _ h => h) rfl rfl (.inr rfl) (.inr (.inr (free_nolink hT))) hb
    obtain ⟨l, H⟩ := G r hb hsb (by rw [inside_of ha' hb', hAT])
    refine ⟨l, ?_⟩
    have K1 : kindIs s none r true isDirK = false := kindIs_none hb' (.inl rfl) hT
    unfold move
    simp only [bind_run, do_, m_audit, pure_run, m_isdir, asTxt, K1, ite_true]
    exact H
  · obtain ⟨c', r', e, hl, x1, x2⟩ := special_last hsa
    rw [hc] at hl; cases hl
    have pc : Plain c := ⟨oa c (by rw [e]; simp), x1, x2⟩
    have hr (f : Bool) : s.locate none (b.join c) f = .ok (B ++ [c]) := locate_join hb hB pc (.inr (free_nolink hT))
    have hB' : A ≠ B := by rintro rfl; exact hAB hb
    have hin : A.isPrefixOf B = true := by
      obtain ⟨x, hx⟩ := List.isPrefixOf_iff_prefix.1 hAT
      rcases List.eq_nil_or_concat x with rfl | ⟨x, z, rfl⟩
      · rw [List.append_nil] at hx; exact (hne hx).elim
      · rw [List.concat_eq_append, ← List.append_assoc] at hx; exact List.isPrefixOf_iff_prefix.2 ⟨x, (List.append_inj' hx rfl).1⟩
    obtain ⟨l, H⟩ := G (b.join c) (hr false) (join_special b pc) (by rw [inside_of ha' hb, hin])
    refine ⟨l, ?_⟩
    obtain ⟨j, hBj⟩ := isDir_iff.1 hB
    have LB := stat_of (look_of (f := true) (by rw [Bool.true_or]; exact hb) hBj (.inr rfl))
    have K3 : kindIs s none b true isDirK = true := by unfold kindIs; rw [LB]; rfl
    have K4 : kindIs s none (b.join c) true (fun _ => true) = false := kindIs_none (hr true) (.inl rfl) hT
    have same := not_same (n := n) (k := k) hw (b := b) ha hla hA hb hBj hB'
    unfold move
    simp only [bind_run, do_, m_audit, pure_run, m_isdir, asTxt, K3, Bool.true_eq_false, ite_false]
    simp only [bind_run] at same
    rw [same]
    simp only [Bool.false_eq_true, ite_false, bind_run, m_base, m_join, pure_run, asTxt, hc, Option.getD_some, m_exists, K4]
    exact H
end PyLean.TextLibs.Fs
