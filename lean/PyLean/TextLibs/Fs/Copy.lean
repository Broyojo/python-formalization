import PyLean.TextLibs.Fs.Rm

/-! `copyfileobj` and `_fastcopy_sendfile` with files of the file system copy all bytes. -/

namespace PyLean.TextLibs.Fs

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX finallyX bind_run pure_run raise_run)

theorem splice_nil (o : List Nat) (p : Nat) : splice o p [] = o := by unfold splice; rw [ite_eq_left rfl]
theorem splice_splice (o : List Nat) (p : Nat) (a b : List Nat) : splice (splice o p a) (p + a.length) b = splice o p (a ++ b) := by
  by_cases ha : a = []
  · subst ha; rw [splice_nil]; simp
  by_cases hb : b = []
  · subst hb; rw [splice_nil, List.append_nil]
  unfold splice
  rw [ite_eq_right hb, ite_eq_right ha, ite_eq_right (by simp [ha])]
  generalize hX : o.take p ++ List.replicate (p - o.length) 0 = X
  have lX : X.length = p := by rw [← hX]; simp; omega
  have h1 : (X ++ a ++ o.drop (p + a.length)).take (p + a.length) = X ++ a := by rw [List.take_append_of_le_length (by simp [lX]), List.take_of_length_le (by simp [lX])]
  have h2 : (X ++ a ++ o.drop (p + a.length)).drop (p + a.length + b.length) = o.drop (p + (a ++ b).length) := by
    rw [List.drop_append, List.drop_of_length_le (by simp [lX]), List.nil_append, List.drop_drop]; congr 1; simp [lX]; omega
  have h3 : p + a.length - (X ++ a ++ o.drop (p + a.length)).length = 0 := by simp [lX]
  rw [h1, h2, h3]; simp
/-- `s` after `w` of the bytes `D` have gone from `x` to `y` -/
def cop (s : FS) (y j p2 : Nat) (D : List Nat) (w : Nat) (fds : List (Option Desc)) : FS := { s with data := fun k => if k = j then splice (s.data j) p2 (D.take w) else s.data k, fds := fds.set y (some (.file j (p2 + w) true)) }
theorem fd_lt {s : FS} {x : Nat} {d : Desc} (h : s.fd x = some d) : x < s.fds.length ∧ s.fds[x]? = some (some d) := by
  unfold FS.fd at h
  rcases e : s.fds[x]? with _ | v
  · rw [e] at h; cases h
  · rw [e] at h; exact ⟨(List.getElem?_eq_some_iff.1 e).1, by rw [show v = some d from h]⟩
theorem set_same {l : List (Option Desc)} {x : Nat} {d : Option Desc} (h : l[x]? = some d) : l.set x d = l := by
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_set]; split
  · rename_i e; subst e; rw [h]; simp [(List.getElem?_eq_some_iff.1 h).1]
  · rfl
theorem cop_zero {s : FS} {y j p2 : Nat} {D : List Nat} (h : s.fd y = some (.file j p2 true)) : cop s y j p2 D 0 s.fds = s := by
  unfold cop; rw [List.take_zero, splice_nil, Nat.add_zero, set_same (fd_lt h).2]
  have : (fun k => if k = j then s.data j else s.data k) = s.data := by funext k; split; rename_i e; rw [e]; rfl
  rw [this]
section
variable {s : FS} {x y i j p1 p2 : Nat} (hxy : x ≠ y) (hij : i ≠ j) (hx : s.fd x = some (.file i p1 false)) (hy : s.fd y = some (.file j p2 true))
include hxy hij hx hy
def at1 (s : FS) (x i p : Nat) : List (Option Desc) := s.fds.set x (some (.file i p false))
theorem cop_write {D : List Nat} {w n p : Nat} (hw : w ≤ D.length) :
    (cop s y j p2 D w (at1 s x i p)).write y ((D.drop w).take n) = .ok (((D.drop w).take n).length, cop s y j p2 D (w + ((D.drop w).take n).length) (at1 s x i p)) := by
  have ly := (fd_lt hy).1
  have : (cop s y j p2 D w (at1 s x i p)).fd y = some (.file j (p2 + w) true) := by unfold FS.fd cop at1; simp [ly]
  unfold FS.write; rw [this]; dsimp only
  congr 2
  unfold cop FS.setData at1; dsimp only
  have e : (D.take w).length = w := by simp; omega
  have := splice_splice (s.data j) p2 (D.take w) ((D.drop w).take n)
  rw [e] at this
  have t : D.take (w + ((D.drop w).take n).length) = D.take w ++ (D.drop w).take n := by
    rw [List.take_add]; congr 1; rw [List.length_take]
    by_cases h : n ≤ (D.drop w).length
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]
  rw [t, ← this]
  congr 1
  · funext k; by_cases h : k = j <;> simp [h]
  · rw [List.set_set, Nat.add_assoc]
theorem cop_read {w n : Nat} : (cop s y j p2 ((s.data i).drop p1) w (at1 s x i (p1 + w))).read x n = .ok ((((s.data i).drop p1).drop w).take n, cop s y j p2 ((s.data i).drop p1) w (at1 s x i (p1 + (w + ((((s.data i).drop p1).drop w).take n).length)))) := by
  have lx := (fd_lt hx).1
  have : (cop s y j p2 ((s.data i).drop p1) w (at1 s x i (p1 + w))).fd x = some (.file i (p1 + w) false) := by unfold FS.fd cop at1; simp [lx, hxy.symm]
  unfold FS.read; rw [this]; dsimp only
  have d : (cop s y j p2 ((s.data i).drop p1) w (at1 s x i (p1 + w))).data i = s.data i := by unfold cop; simp [hij]
  rw [d, List.drop_drop]
  congr 2; unfold cop at1; dsimp only
  rw [List.set_comm _ _ hxy.symm, List.set_set, Nat.add_assoc, List.set_comm _ _ hxy]
/-- The end: all bytes from the position of the source are at the position of the target. -/
theorem copy_all (length : Option Int) : ∃ N, ∀ n, N ≤ n → copyfileobj (fsW {}) n (.file x) (.file y) (length.map .int) s = (.ok (), cop s y j p2 ((s.data i).drop p1) ((s.data i).drop p1).length (at1 s x i (p1 + ((s.data i).drop p1).length))) := by
  generalize hD : (s.data i).drop p1 = D
  have R := fun w n => cop_read (w := w) (n := n) hxy hij hx hy
  have Wr := fun w n p => cop_write (D := D) (w := w) (n := n) (p := p) hxy hij hx hy
  rw [hD] at R
  -- one length for all passes: the given one, or the default
  obtain ⟨z, hz⟩ : ∃ z : Int, z ≠ 0 ∧ ∀ n, copyfileobj (fsW {}) n (.file x) (.file y) (length.map .int) s = whileX (fsW {}) (bufPass (fsW {}) (.clo "read" [.file x]) (.clo "write" [.file y]) (.int z)) n () s := by
    rcases length with _ | z
    · exact ⟨262144, by decide, fun _ => rfl⟩
    · by_cases h : z = 0
      · subst h; exact ⟨262144, by decide, fun _ => rfl⟩
      · refine ⟨z, h, fun n => ?_⟩
        have t : (fsW {}).truth (((some z).map O.int).getD ((fsW {}).int 0)) s = (.ok true, s) := by
          show (Except.ok (decide (z ≠ 0)), s) = _; rw [decide_eq_true h]
        unfold copyfileobj; rw [bind_run, t]; rfl
  -- a pass
  have P (w : Nat) (hw : w ≤ D.length) : ∃ k, w + k ≤ D.length ∧ (k = 0 → w = D.length) ∧ bufPass (fsW {}) (.clo "read" [.file x]) (.clo "write" [.file y]) (.int z) () (cop s y j p2 D w (at1 s x i (p1 + w))) =
      (.ok (if k = 0 then .inr () else .inl ()), cop s y j p2 D (w + k) (at1 s x i (p1 + (w + k)))) := by
    have : ∃ m, (m = 0 → D = []) ∧ (fsW {}).call "_(_)" [.clo "read" [.file x], .int z] (cop s y j p2 D w (at1 s x i (p1 + w))) = (.ok (.str ((D.drop w).take m)), cop s y j p2 D w (at1 s x i (p1 + (w + ((D.drop w).take m).length)))) := by
      by_cases hn : z < 0
      · refine ⟨(s.data i).length, fun h => by rw [← hD, List.length_eq_zero_iff.1 h, List.drop_nil], ?_⟩
        show updG (fun s => s.read x (if z < 0 then _ else _)) .str _ = _
        have lx := (fd_lt hx).1
        have f : (cop s y j p2 D w (at1 s x i (p1 + w))).fd x = some (.file i (p1 + w) false) := by unfold FS.fd cop at1; simp [lx, hxy.symm]
        have d : (cop s y j p2 D w (at1 s x i (p1 + w))).data i = s.data i := by unfold cop; simp [hij]
        rw [ite_eq_left hn, f]; dsimp only; rw [d]; unfold updG; dsimp only; rw [R]
      · refine ⟨z.toNat, fun h => by omega, ?_⟩
        show updG (fun s => s.read x (if z < 0 then _ else _)) .str _ = _
        rw [ite_eq_right hn]; unfold updG; dsimp only; rw [R]
    obtain ⟨m, hm, h1⟩ := this
    have lk : ((D.drop w).take m).length ≤ D.length - w := by simp; omega
    refine ⟨((D.drop w).take m).length, by omega, fun h => ?_, ?_⟩
    · rw [List.length_take, List.length_drop] at h
      by_cases h0 : m = 0
      · rw [hm h0] at hw ⊢; simpa using hw
      · omega
    · unfold bufPass; simp only [bind_run, h1]
      have t (u : FS) : (fsW {}).truth (.str ((D.drop w).take m)) u = (.ok (decide ((D.drop w).take m ≠ [])), u) := rfl
      rw [t]
      by_cases h : (D.drop w).take m = []
      · rw [h]; rfl
      · rw [decide_eq_true h, ite_eq_right (mt List.length_eq_zero_iff.1 h)]
        simp only [ite_true, bind_run, do_]
        have : (fsW {}).call "_(_)" [.clo "write" [.file y], .str ((D.drop w).take m)] = updG (fun s => s.write y ((D.drop w).take m)) (fun n => .int n) := rfl
        rw [this]; unfold updG; dsimp only; rw [Wr _ _ _ hw]; rfl
  have L : ∀ (g w n : Nat), D.length - w ≤ g → w ≤ D.length → g + 2 ≤ n → whileX (fsW {}) (bufPass (fsW {}) (.clo "read" [.file x]) (.clo "write" [.file y]) (.int z)) n () (cop s y j p2 D w (at1 s x i (p1 + w))) = (.ok (), cop s y j p2 D D.length (at1 s x i (p1 + D.length))) := by
    intro g
    induction g with
    | zero =>
      intro w n h1 h2 h3
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨k, k1, k2, k3⟩ := P w h2
      have : k = 0 := by omega
      subst this; unfold whileX; rw [bind_run, k3, ← k2 rfl]; rfl
    | succ g ih =>
      intro w n h1 h2 h3
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨k, k1, k2, k3⟩ := P w h2
      unfold whileX; rw [bind_run, k3]
      by_cases hk : k = 0
      · subst hk; rw [← k2 rfl]; rfl
      · rw [ite_eq_right hk]; exact ih (w + k) n (by omega) k1 (by omega)
  refine ⟨D.length + 2, fun n hn => ?_⟩
  rw [hz.2]
  have := L D.length 0 n (by omega) (by omega) (by omega)
  rw [Nat.add_zero, at1, set_same (fd_lt hx).2, cop_zero hy] at this
  exact this
/-- `os.sendfile` in a loop: the whole file, from its beginning; the position of the source stays. -/
theorem send_all : ∃ N, ∀ n, N ≤ n → sendfile (fsW {}) n (.file x) (.file y) s = (.ok (), cop s y j p2 (s.data i) (s.data i).length s.fds) := by
  generalize hD : s.data i = D
  have e1 : at1 s x i p1 = s.fds := set_same (fd_lt hx).2
  have Wr := fun w n => cop_write (D := D) (w := w) (n := n) (p := p1) hxy hij hx hy
  rw [e1] at Wr
  obtain ⟨z, hz, H⟩ : ∃ z : Int, 0 < z ∧ ∀ n, sendfile (fsW {}) n (.file x) (.file y) s = whileX (fsW {}) (sendPass (fsW {}) (.file x) (.file y) (.int x) (.int y) z) n 0 s := by
    refine ⟨max ((s.data i).length : Int) (2 ^ 23), by omega, fun n => ?_⟩
    unfold sendfile
    have a : filenos (fsW {}) (.file x) (.file y) s = (.ok (.int x, .int y), s) := rfl
    have b : (fsW {}).num "_determine_linux_fastcopy_blocksize(_)" [.int x] s = (.ok (max ((s.data i).length : Int) (2 ^ 23)), s) := by
      show (Except.ok (match s.fd x with | some (.file i ..) => _ | _ => _), s) = _; rw [hx]
    rw [bind_run, a]; dsimp only; rw [bind_run, b]
  have P (w : Nat) (hw : w ≤ D.length) : ∃ k, w + k ≤ D.length ∧ (k = 0 → w = D.length) ∧ sendPass (fsW {}) (.file x) (.file y) (.int x) (.int y) z (w : Int) (cop s y j p2 D w s.fds) = (.ok (if k = 0 then .inr () else .inl ((w + k : Nat) : Int)), cop s y j p2 D (w + k) s.fds) := by
    have lk (m : Nat) : ((D.drop w).take m).length ≤ D.length - w := by simp; omega
    refine ⟨((D.drop w).take (min z.toNat 2147479552)).length, by have := lk (min z.toNat 2147479552); omega, fun h => by simp at h; omega, ?_⟩
    have lx := (fd_lt hx).1; have ly := (fd_lt hy).1
    have fx : (cop s y j p2 D w s.fds).fd x = some (.file i p1 false) := by unfold FS.fd cop; have := (fd_lt hx).2; simp [hxy.symm, this]
    have fy : (cop s y j p2 D w s.fds).fd y = some (.file j (p2 + w) true) := by unfold FS.fd cop; simp [ly]
    have d : (cop s y j p2 D w s.fds).data i = D := by unfold cop; simp [hij, hD]
    have N : (fsW {}).num "os.sendfile(_, _, _, _)" [.int y, .int x, (fsW {}).int (w : Int), (fsW {}).int z] (cop s y j p2 D w s.fds) = (.ok ((((D.drop w).take (min z.toNat 2147479552)).length : Nat) : Int), cop s y j p2 D (w + ((D.drop w).take (min z.toNat 2147479552)).length) s.fds) := by
      show (match (cop s y j p2 D w s.fds).sendfile y x (Int.toNat w) z.toNat with | .ok (k, s') => _ | .error e => _) = _
      unfold FS.sendfile; rw [fx, fy]; dsimp only; rw [d, Int.toNat_natCast, Wr _ _ hw]
    unfold sendPass; rw [bind_run]; unfold tryX; rw [N]; dsimp only
    generalize ((D.drop w).take (min z.toNat 2147479552)).length = k
    by_cases hk : k = 0
    · subst hk; rfl
    · rw [ite_eq_right hk, ite_eq_right (by omega)]; rfl
  have L : ∀ (g w n : Nat), D.length - w ≤ g → w ≤ D.length → g + 2 ≤ n → whileX (fsW {}) (sendPass (fsW {}) (.file x) (.file y) (.int x) (.int y) z) n (w : Int) (cop s y j p2 D w s.fds) = (.ok (), cop s y j p2 D D.length s.fds) := by
    intro g
    induction g with
    | zero =>
      intro w n h1 h2 h3
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨k, k1, k2, k3⟩ := P w h2
      have : k = 0 := by omega
      subst this; unfold whileX; rw [bind_run, k3, ← k2 rfl]; rfl
    | succ g ih =>
      intro w n h1 h2 h3
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨k, k1, k2, k3⟩ := P w h2
      unfold whileX; rw [bind_run, k3]
      by_cases hk : k = 0
      · subst hk; rw [← k2 rfl]; rfl
      · rw [ite_eq_right hk]; exact ih (w + k) n (by omega) k1 (by omega)
  refine ⟨D.length + 2, fun n hn => ?_⟩
  rw [H]
  have := L D.length 0 n (by omega) (by omega) (by omega)
  rw [cop_zero hy] at this
  exact this
end
end PyLean.TextLibs.Fs
