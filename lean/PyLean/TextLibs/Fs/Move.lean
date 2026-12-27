import PyLean.TextLibs.Fs.Tree

/-! `move` moves. -/

namespace PyLean.TextLibs.Fs

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX finallyX bind_run pure_run raise_run)

/-! ### `realpath` agrees with the kernel -/

theorem real_walk (s : FS) {D : Path} : ∀ (k : Nat) (r : List Name) (p : Path), walk s true k p r = .ok D → real s (k + 1) p r = D := by
  intro k
  have inner (deep : Path → List Name → R Path) (deep' : Path → List Name → Path) (H : ∀ r p, deep p r = .ok D → deep' p r = D) : ∀ (r : List Name) (p : Path), walkIn s true deep p r = .ok D → realIn s (some deep') p r = D := by
    intro r
    induction r with
    | nil => intro p h; rw [walkIn_nil] at h; cases h; unfold realIn; rfl
    | cons x r ih =>
      intro p h
      unfold walkIn at h; unfold realIn
      by_cases h0 : s.isDir p = false
      · rw [ite_eq_left h0] at h; cases h
      rw [ite_eq_right h0] at h
      by_cases h1 : x = dot
      · rw [ite_eq_left h1] at h ⊢; exact ih p h
      rw [ite_eq_right h1] at h ⊢
      by_cases h2 : x = dotdot
      · rw [ite_eq_left h2] at h ⊢; exact ih _ h
      rw [ite_eq_right h2] at h ⊢
      rcases e : s.get (p ++ [x]) with _ | ⟨i, _ | t | _⟩ <;> rw [e] at h <;> dsimp only at h ⊢
      · split at h
        · rename_i hr; subst hr; cases h; unfold realIn; rfl
        · cases h
      · exact ih _ h
      · rw [ite_eq_right (by simp)] at h; exact H _ _ h
      · exact ih _ h
  induction k with
  | zero => exact inner _ _ fun _ _ h => nomatch h
  | succ k ih => exact inner _ _ ih
theorem realpath_of {s : FS} {t : Txt} {D : Path} (h : s.locate none t true = .ok D) : s.realpath t = .ok D := by
  unfold FS.locate at h; unfold FS.realpath
  split at h
  · cases h
  · rcases e : s.start none t with x | p <;> rw [e] at h
    · cases h
    · show Except.ok (real s 41 p t.comps) = _; rw [real_walk s 40 _ _ h]
theorem inside_of {s : FS} {a b : Txt} {A B : Path} (ha : s.locate none a true = .ok A) (hb : s.locate none b true = .ok B) : s.inside a b = A.isPrefixOf B := by
  unfold FS.inside; rw [realpath_of ha, realpath_of hb]

/-! ### `rename` -/

/-- What is at `A` has gone to `T`. -/
def moved (s : FS) (A T q : Path) : Option Seen := if A.isPrefixOf q = true then none else grafted s A T q
theorem free_below {s : FS} (hw : Wf s) {T q : Path} (hT : s.get T = none) (h : T.isPrefixOf q = true) : s.get q = none := by
  obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 h
  by_cases hr : r = []
  · subst hr; rw [List.append_nil]; exact hT
  · rcases e : s.get (T ++ r) with _ | n
    · rfl
    · obtain ⟨i, e'⟩ := isDir_iff.1 (hw.anc T r n e hr); rw [hT] at e'; cases e'
theorem apart {s : FS} (hw : Wf s) {A T q : Path} {n : Node} (hA : s.get A = some n) (hT : s.get T = none) (hAT : A.isPrefixOf T = false) (h : A.isPrefixOf q = true) : T.isPrefixOf q = false := by
  rcases e : T.isPrefixOf q with _ | _
  · rfl
  · rcases List.prefix_or_prefix_of_prefix (List.isPrefixOf_iff_prefix.1 h) (List.isPrefixOf_iff_prefix.1 e) with x | x
    · rw [List.isPrefixOf_iff_prefix.2 x] at hAT; cases hAT
    · rw [free_below hw hT (List.isPrefixOf_iff_prefix.2 x)] at hA; cases hA
theorem lookup_nodup {l : List (Path × Node)} (hk : (l.map Prod.fst).Nodup) {p : Path} {n : Node} : (p, n) ∈ l ↔ l.lookup p = some n := mem_get (s := { nodes := l }) hk
theorem rename_view {s : FS} (hw : Wf s) {A T : Path} {n : Node} (hA : s.get A = some n) (hT : s.get T = none) (hAT : A.isPrefixOf T = false) (q : Path) :
    ((s.nodes.filter fun x => x.1 ≠ T).map fun x => (reroot A T x.1, x.2)).lookup q = if A.isPrefixOf q = true then none else if T.isPrefixOf q = true then s.get (A ++ q.drop T.length) else s.get q := by
  have hf : (s.nodes.filter fun x => decide (x.1 ≠ T)) = s.nodes := List.filter_eq_self.2 fun x hx => by
    have := (mem_get hw.keys).1 (show (x.1, x.2) ∈ s.nodes from hx)
    simp only [ne_eq, decide_eq_true_eq]; intro e; rw [e, hT] at this; cases this
  have inj (x y : Path × Node) (hx : x ∈ s.nodes) (hy : y ∈ s.nodes) (h : reroot A T x.1 = reroot A T y.1) : x.1 = y.1 := by
    have no (z : Path × Node) (hz : z ∈ s.nodes) (h : T.isPrefixOf z.1 = true) : False := by
      have := (mem_get hw.keys).1 (show (z.1, z.2) ∈ s.nodes from hz); rw [free_below hw hT h] at this; cases this
    unfold reroot at h
    split at h <;> split at h
    · rename_i h1 h2
      obtain ⟨r1, e1⟩ := List.isPrefixOf_iff_prefix.1 h1; obtain ⟨r2, e2⟩ := List.isPrefixOf_iff_prefix.1 h2
      rw [← e1, ← e2, List.drop_left, List.drop_left] at h; rw [← e1, ← e2, List.append_cancel_left h]
    · exact (no y hy (List.isPrefixOf_iff_prefix.2 ⟨_, h⟩)).elim
    · exact (no x hx (List.isPrefixOf_iff_prefix.2 ⟨_, h.symm⟩)).elim
    · exact h
  have hk : (((s.nodes.filter fun x => decide (x.1 ≠ T)).map fun x => (reroot A T x.1, x.2)).map Prod.fst).Nodup := by
    rw [hf, List.map_map]
    refine List.pairwise_map.2 ((List.pairwise_map.1 hw.keys).imp_of_mem fun {x y} hx hy h e => h (inj x y hx hy e))
  have M (m : Node) : ((s.nodes.filter fun x => decide (x.1 ≠ T)).map fun x => (reroot A T x.1, x.2)).lookup q = some m ↔ ∃ p, s.get p = some m ∧ reroot A T p = q := by
    rw [← lookup_nodup hk, hf, List.mem_map]
    constructor
    · rintro ⟨⟨p, m'⟩, h, e⟩; cases e; exact ⟨p, (mem_get hw.keys).1 h, rfl⟩
    · rintro ⟨p, h, e⟩; exact ⟨(p, m), (mem_get hw.keys).2 h, by rw [e]⟩
  refine Option.ext fun m => ?_
  rw [M]
  constructor
  · rintro ⟨p, h, e⟩
    unfold reroot at e; split at e
    · rename_i h1
      obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 h1
      rw [List.drop_left] at e; subst e
      rw [ite_eq_right, ite_eq_left (List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)), List.drop_left]
      · exact h
      · intro x; have := apart hw hA hT hAT x; rw [List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)] at this; cases this
    · rename_i h1; subst e
      rw [ite_eq_right h1, ite_eq_right]
      · exact h
      · intro x; rw [free_below hw hT x] at h; cases h
  · intro h
    split at h
    · cases h
    · rename_i h1; split at h
      · rename_i h2
        obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 h2
        rw [List.drop_left] at h
        exact ⟨_, h, by unfold reroot; rw [ite_eq_left (List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)), List.drop_left]⟩
      · exact ⟨q, h, by unfold reroot; rw [ite_eq_right h1]⟩
/-- In one file system, to a free place that is not in it -/
theorem rename_of {s : FS} (hw : Wf s) {a r : Txt} {A T : Path} {n : Node} (ha : s.locate none a false = .ok A) (hsa : a.special = false) (hla : a.slash = false) (hA : s.get A = some n) (hm : s.isMount A = false) (hr : s.locate none r false = .ok T)
    (hsr : r.special = false) (hlr : r.slash = false) (hT : s.get T = none) (hAT : A.isPrefixOf T = false) :
    (∃ u, s.rename a r = .ok u ∧ ∀ q, u.view q = moved s A T q) ∨ s.rename a r = .error .EXDEV := by
  unfold FS.rename; rw [ha, hr]
  change (∃ u, (if s.dev A.dropLast ≠ s.dev T.dropLast then _ else _) = _ ∧ _) ∨ (if s.dev A.dropLast ≠ s.dev T.dropLast then _ else _) = _
  by_cases d : s.dev A.dropLast ≠ s.dev T.dropLast
  · right; rw [ite_eq_left d]
  · left
    have hne : A ≠ T := by rintro rfl; rw [hT] at hA; cases hA
    have hTA : T.isPrefixOf A = false := apart hw hA hT hAT (List.isPrefixOf_iff_prefix.2 (List.prefix_refl _))
    rw [ite_eq_right d, ite_eq_right (by simp [hsa, hsr]), hA]; dsimp only
    rw [ite_eq_right (by simp [hAT]), ite_eq_right (by simp [hTA]), ite_eq_right (by simp [hla, hlr]), ite_eq_right hne, hT]; dsimp only
    rw [ite_eq_right (by simp [hm])]
    refine ⟨_, rfl, fun q => ?_⟩
    unfold FS.view; show (List.lookup q _).map _ = _
    rw [rename_view hw hA hT hAT q]; unfold moved grafted FS.view
    split
    · rfl
    · split <;> rfl

/-! ### The body -/

/-- `n` bounds the depth of `copytree` and `k` the passes of `rmtree`. -/
def mvW (n k : Nat) : World FS O := fsW { cpt := fun a => copytree (treeW n) (a.getD 0 .none) (a.getD 1 .none) keep, rm := fun a => do rmtreeSafe (fsW { cb := fun a => raise (a.getD 3 .none) }) k (a.getD 0 .none) .none (.glob "onexc"); pure .none }
section
variable {n k : Nat}
set_option maxRecDepth 20000
theorem m_audit (a : List O) : (mvW n k).call "sys.audit(_, _, _)" a = pure .none := rfl
theorem m_isdir (a : O) (s : FS) : asks (mvW n k) "os.path.isdir(_)" [a] s = (.ok (kindIs s none (asTxt a) true isDirK), s) := rfl
theorem m_islink (a : O) (s : FS) : asks (mvW n k) "os.path.islink(_)" [a] s = (.ok (kindIs s none (asTxt a) false isLinkK), s) := rfl
theorem m_same (a b : O) (s : FS) : asks (mvW n k) "_samefile(_, _)" [a, b] s = (.ok (match s.stat none (asTxt a) true, s.stat none (asTxt b) true with | .ok a, .ok b => a.ino == b.ino | _, _ => false), s) := rfl
theorem m_exists (a : O) (s : FS) : asks (mvW n k) "os.path.exists(_)" [a] s = (.ok (kindIs s none (asTxt a) true fun _ => true), s) := rfl
theorem m_inside (a b : O) (s : FS) : asks (mvW n k) "_destinsrc(_, _)" [a, b] s = (.ok (s.inside (asTxt a) (asTxt b)), s) := rfl
theorem m_immutable (a : O) (s : FS) : asks (mvW n k) "_is_immutable(_)" [a] s = (.ok false, s) := rfl
theorem m_access (a b : O) (s : FS) : asks (mvW n k) "os.access(_, _)" [a, b] s = (.ok true, s) := rfl
theorem m_rename (a b : O) : (mvW n k).call "os.rename(_, _)" [a, b] = upd fun s => s.rename (asTxt a) (asTxt b) := rfl
theorem m_base (a : O) : (mvW n k).call "_basename(_)" [a] = pure (.str ((asTxt a).last.getD [])) := rfl
theorem m_join (a m) : (mvW n k).call "os.path.join(_, _)" [a, .str m] = pure (.path ((asTxt a).join m)) := rfl
theorem m_readlink (a : O) : (mvW n k).call "os.readlink(_)" [a] = ask (fun s => s.readlink (asTxt a)) .path := rfl
theorem m_symlink (a b : O) : (mvW n k).call "os.symlink(_, _)" [a, b] = upd fun s => s.symlink (asTxt a) (asTxt b) := rfl
theorem m_unlink (a : O) : (mvW n k).call "os.unlink(_)" [a] = upd fun s => s.unlink none (asTxt a) := rfl
theorem m_copy (a b c : O) : (mvW n k).call "_(_, _)" [a, b, c] = cpStep (asTxt b) (asTxt c) := rfl
theorem m_tree (a b c d : O) : (mvW n k).call "copytree(_, _, copy_function=_, symlinks=_)" [a, b, c, d] = copytree (treeW n) a b keep := rfl
theorem m_rm (a : O) : (mvW n k).call "rmtree(_)" [a] = (do rmtreeSafe (RW fun a => raise (a.getD 3 .none)) k a .none (.glob "onexc"); pure .none) := rfl
theorem m_exc (e : Errno) : (mvW n k).isExc "OSError" (.err e) = true := rfl
end
theorem erase_view (s : FS) (A q : Path) : (s.erase A).view q = if q = A then none else s.view q := by
  unfold FS.view; rw [show (s.erase A).get q = if (decide (q ≠ A)) = true then s.get q else none from get_filter s.nodes (fun q => decide (q ≠ A)) q]
  by_cases e : q = A
  · simp [e]
  · simp [e]; rfl
/-- After a copy of a file or a link the source goes. -/
theorem unlink_after {s u : FS} (hw : Wf s) {a : Txt} {A T : Path} {m : Node} {v : Seen} (P : Put s u T v) (ha : s.locate none a false = .ok A) (hsa : a.special = false) (hla : a.slash = false) (hA : s.get A = some m) (hd : m.kind ≠ .dir) (hv : s.seen m = v)
    (hT : s.get T = none) (hAT : A.isPrefixOf T = false) : ∃ w, u.unlink none a = .ok w ∧ ∀ q, w.view q = moved s A T q := by
  have leaf (q : Path) (h : A.isPrefixOf q = true) (hq : q ≠ A) : s.view q = none := by
    obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 h
    rcases e : s.get (A ++ r) with _ | n
    · exact view_none.2 e
    · obtain ⟨i, e'⟩ := isDir_iff.1 (hw.anc A r n e fun h => hq (by simp [h])); rw [hA] at e'; cases e'; exact (hd rfl).elim
  refine ⟨u.erase A, ?_, fun q => ?_⟩
  · unfold FS.unlink; rw [P.toExt.locate (.inr (.inl rfl)) ha]
    show (if _ then _ else _) = _
    rw [ite_eq_right (by simp [hsa]), P.get _ _ hA]
    obtain ⟨i, k⟩ := m
    cases k <;> first | exact (hd rfl).elim | (dsimp only; rw [ite_eq_right (by simp [hla])])
  · rw [erase_view, P.new]; unfold moved grafted
    by_cases h1 : q = A
    · subst h1; rw [ite_eq_left rfl, ite_eq_left (List.isPrefixOf_iff_prefix.2 (List.prefix_refl _))]
    · rw [ite_eq_right h1]
      by_cases h2 : q = T
      · subst h2; rw [ite_eq_left rfl, ite_eq_right (by simp [hAT]), ite_eq_left (List.isPrefixOf_iff_prefix.2 (List.prefix_refl _)), List.drop_length, List.append_nil, view_some hA, hv]
      · rw [ite_eq_right h2]
        rcases h3 : A.isPrefixOf q with _ | _
        · rw [ite_eq_right (by decide)]; split
          · rename_i h4; rw [view_none.2 (free_below hw hT h4)]
            obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 h4
            rw [List.drop_left]; symm; exact leaf _ (List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)) (by simpa using h2)
          · rfl
        · rw [ite_eq_left rfl]; exact leaf q h3 h1
/-- `rename`, or the copy and the removal after EXDEV -/
theorem go_ok {s : FS} (hw : Wf s) {a b r : Txt} {A T : Path} {m : Node} (ha : s.locate none a false = .ok A) (hsa : a.special = false) (hla : a.slash = false) (hA : s.get A = some m) (hm : s.isMount A = false) (hD : m.kind = .dir → Direct s none a A)
    (or : r.Ok) (hr : s.locate none r false = .ok T) (hsr : r.special = false) (hlr : r.slash = false) (hT : s.get T = none) (hAT : A.isPrefixOf T = false) (hin : m.kind = .dir → s.inside a b = false) :
    ∃ N, ∀ n, N ≤ n → ∃ K, ∀ k, K ≤ k → ∃ u, (do tryX (do_ (mvW n k) "os.rename(_, _)" [.path a, .path r]) (on (mvW n k) "OSError" fun _ => byCopy (mvW n k) (.path a) (.path b) (.path r) (.glob "copy2")); return O.path r : F O) s = (.ok (.path r), u) ∧ ∀ q, u.view q = moved s A T q := by
  rcases rename_of hw ha hsa hla hA hm hr hsr hlr hT hAT with ⟨u, h1, h2⟩ | h1
  · exact ⟨0, fun n _ => ⟨0, fun k _ => ⟨u, by simp only [bind_run, do_, tryX, m_rename, upd, asTxt, h1, pure_run], h2⟩⟩⟩
  suffices H : ∃ N, ∀ n, N ≤ n → ∃ K, ∀ k, K ≤ k → ∃ u, byCopy (mvW n k) (.path a) (.path b) (.path r) (.glob "copy2") s = (.ok (), u) ∧ ∀ q, u.view q = moved s A T q by
    obtain ⟨N, H⟩ := H
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨K, H⟩ := H n hn
    refine ⟨K, fun k hk => ?_⟩
    obtain ⟨u, h2, h3⟩ := H k hk
    exact ⟨u, by simp only [bind_run, do_, tryX, m_rename, upd, asTxt, h1, on, m_exc, ite_true, h2, pure_run], h3⟩
  obtain ⟨D, c, _, pc, e, hd, _⟩ := locate_split or hsr hr
  have hr' (f : Bool) : s.locate none r f = .ok T := locate_mono (s := s) (fun _ _ h => h) rfl rfl (by cases f; exact .inl rfl; exact .inr rfl) (.inr (.inr (free_nolink hT))) hr
  have L (f : Bool) (h : f = false ∨ ∀ t, m.kind ≠ .link t) : s.look none a f = .ok (A, m) :=
    look_of (by rw [hla, Bool.or_false]; exact locate_mono (s := s) (fun _ _ h => h) rfl rfl (by cases f; exact .inl rfl; exact .inr rfl) (h.elim (fun h => .inr (.inl h)) fun h => .inl ⟨m, hA, .inr h⟩) ha) hA (.inl hla)
  have K1 : kindIs s none a false isLinkK = isLinkK m.kind := by unfold kindIs; rw [stat_of (L _ (.inl rfl))]
  obtain ⟨i, k⟩ := m
  cases k with
  | link t =>
    have wl := hw.links _ _ _ hA
    have R : s.readlink a = .ok t := by unfold FS.readlink; rw [L false (.inl rfl)]; rfl
    have P := add_put (k := .link t) hw hd pc (e ▸ hT) (fun t' h => by cases h; exact wl) (by simp)
    rw [← e] at P
    obtain ⟨w, w1, w2⟩ := unlink_after hw P ha hsa hla hA (by simp) rfl hT hAT
    exact ⟨0, fun n _ => ⟨0, fun k _ => ⟨w, by simp only [byCopy, bind_run, m_islink, asTxt, K1, isLinkK, ite_true, do_, m_readlink, ask, R, m_symlink, upd, symlink_of wl hr hsr hlr hT, pure_run, m_unlink, w1], w2⟩⟩⟩
  | file =>
    have L' := L true (.inr fun _ h => nomatch h)
    have K2 : kindIs s none a true isDirK = false := by unfold kindIs; rw [stat_of L']; rfl
    have P := file_put hw (s.data i) hd pc (e ▸ hT)
    rw [← e] at P
    obtain ⟨w, w1, w2⟩ := unlink_after hw P ha hsa hla hA (by simp) rfl hT hAT
    exact ⟨0, fun n _ => ⟨0, fun k _ => ⟨w, by simp only [byCopy, bind_run, m_islink, m_isdir, asTxt, K1, K2, isLinkK, Bool.false_eq_true, ite_false, do_, m_copy, cpStep, cp_of L' (by simp) (hr' true) hlr hT, upd, pure_run, m_unlink, w1], w2⟩⟩⟩
  | dir =>
    have L' := L true (.inr fun _ h => nomatch h)
    have K2 : kindIs s none a true isDirK = true := by unfold kindIs; rw [stat_of L']; rfl
    have hAd : s.isDir A = true := isDir_iff.2 ⟨i, hA⟩
    have ha' : s.locate none a true = .ok A := locate_mono (s := s) (fun _ _ h => h) rfl rfl (.inr rfl) (.inr (.inr (dir_nolink hAd))) ha
    obtain ⟨N, hN⟩ := copytree_tree hw (x := .path a) (fun _ h => nomatch h) ha' hAd or hsr hr hT hAT
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨u, c1, E, V⟩ := hN n hn
    have mt (q : Path) (h : A.isPrefixOf q = true) : u.isMount q = false := by
      have hA0 : A ≠ [] := by rintro rfl; simp [FS.isMount] at hm
      obtain ⟨x, rfl⟩ := List.isPrefixOf_iff_prefix.1 h
      unfold FS.isMount at hm ⊢; rw [E.mount]
      cases hmm : s.mount with
      | none => simp [hA0]
      | some m =>
        rw [hmm] at hm
        rcases A with _ | ⟨y, _ | ⟨z, A⟩⟩
        · exact (hA0 rfl).elim
        · rcases x with _ | ⟨w, x⟩
          · simpa using hm
          · simp
        · simp
    have dir : Direct u none a A := by
      show (u.bare A).locate none a false = _
      refine locate_mono (s := s.bare A) (s' := u.bare A) (fun q n e => ?_) E.fd E.cwd (.inl rfl) (.inr (.inl rfl)) (hD rfl)
      rw [bare_get] at e ⊢; split at e
      · rename_i h; rw [ite_eq_left h]; exact E.get _ _ e
      · cases e
    obtain ⟨w, w1, _, K, w3⟩ := rmtree_tree (fun a => raise (a.getD 3 .none)) (.glob "onexc") E.wf (fd := .none) (E.dir hAd) dir hsa (fun q _ _ h => mt q h)
    refine ⟨K, fun k hk => ⟨w, ?_, fun q => ?_⟩⟩
    · simp only [byCopy, bind_run, m_islink, m_isdir, m_inside, m_immutable, m_access, asTxt, K1, K2, hin rfl, isLinkK, Bool.false_eq_true, ite_false, ite_true, do_, m_tree, c1, m_rm, w3 k hk, pure_run]
    · unfold moved; rw [← V]
      show (w.get q).map w.seen = _
      have sn : w.seen = u.seen := by funext n; unfold FS.seen; rw [w1.data]
      rw [w1.get, sn]; split <;> rfl
/-- The source is not the directory that is the target, or it is a link to it: no plain `rename`. -/
theorem not_same {n k : Nat} {s : FS} (hw : Wf s) {a b : Txt} {A B : Path} {m : Node} {j : Nat} (ha : s.locate none a false = .ok A) (hla : a.slash = false) (hA : s.get A = some m) (hb : s.locate none b true = .ok B) (hBj : s.get B = some ⟨j, .dir⟩) (hAB : A ≠ B) :
    (do if (← asks (mvW n k) "_samefile(_, _)" [.path a, .path b]) = true then return !(← asks (mvW n k) "os.path.islink(_)" [.path a]) else return false : F Bool) s = (.ok false, s) := by
  have LB := stat_of (look_of (f := true) (by rw [Bool.true_or]; exact hb) hBj (.inr rfl))
  by_cases hk : ∀ t, m.kind ≠ .link t
  · have L : s.stat none a true = .ok m := stat_of (look_of (by rw [Bool.true_or]; exact locate_mono (s := s) (fun _ _ h => h) rfl rfl (.inr rfl) (.inl ⟨m, hA, .inr hk⟩) ha) hA (.inl hla))
    have : (m.ino == j) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have := hw.inos _ _ _ _ hA hBj h; exact hAB this
    simp only [bind_run, m_same, asTxt, L, LB, this, Bool.false_eq_true, ite_false, pure_run]
  · have L : s.stat none a false = .ok m := stat_of (look_of (by rw [hla]; exact ha) hA (.inl hla))
    have : isLinkK m.kind = true := by obtain ⟨i, k⟩ := m; cases k <;> first | rfl | exact (hk (fun _ h => nomatch h)).elim
    have K : kindIs s none a false isLinkK = true := by unfold kindIs; rw [L]; exact this
    obtain ⟨g, X⟩ : ∃ g, asks (mvW n k) "_samefile(_, _)" [.path a, .path b] s = (.ok g, s) := ⟨_, m_same _ _ _⟩
    cases g <;> simp only [bind_run, X, m_islink, asTxt, K, Bool.false_eq_true, ite_false, ite_true, pure_run, Bool.not_true]
/-- Where the text that `rename` gets leads: to the free place `T`. It is the target itself, or the name of the source in it if it names a directory. -/
def Goes (s : FS) (a b r : Txt) (T : Path) : Prop :=
  (r = b ∧ b.special = false ∧ b.slash = false ∧ s.locate none b false = .ok T) ∨ ∃ B c, s.locate none b true = .ok B ∧ s.isDir B = true ∧ a.last = some c ∧ r = b.join c ∧ T = B ++ [c]
theorem move_tree {s : FS} (hw : Wf s) {a b r : Txt} {A T : Path} {m : Node} (oa : a.Ok) (ha : s.locate none a false = .ok A) (hsa : a.special = false) (hla : a.slash = false) (hA : s.get A = some m) (hm : s.isMount A = false) (hD : m.kind = .dir → Direct s none a A)
    (ob : b.Ok) (hg : Goes s a b r T) (hT : s.get T = none) (hAT : A.isPrefixOf T = false) :
    ∃ N, ∀ n, N ≤ n → ∃ K, ∀ k, K ≤ k → ∃ u, move (mvW n k) (.path a) (.path b) none s = (.ok (.path r), u) ∧ ∀ q, u.view q = moved s A T q := by
  have ha' (h : m.kind = .dir) : s.locate none a true = .ok A := locate_mono (s := s) (fun _ _ h => h) rfl rfl (.inr rfl) (.inr (.inr (by intro i t e; rw [hA] at e; cases e; cases h))) ha
  rcases hg with ⟨rfl, hsb, hlb, hb⟩ | ⟨B, c, hb, hB, hc, rfl, rfl⟩
  · have hb' : s.locate none r true = .ok T := locate_mono (s := s) (fun _ _ h => h) rfl rfl (.inr rfl) (.inr (.inr (free_nolink hT))) hb
    obtain ⟨N, H⟩ := go_ok (b := r) hw ha hsa hla hA hm hD ob hb hsb hlb hT hAT fun h => by rw [inside_of (ha' h) hb', hAT]
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨K, H⟩ := H n hn
    refine ⟨K, fun k hk => ?_⟩
    obtain ⟨u, h1, h2⟩ := H k hk
    refine ⟨u, ?_, h2⟩
    unfold move
    have K1 : kindIs s none r true isDirK = false := kindIs_none hb' (.inl rfl) hT
    simp only [bind_run, do_, m_audit, pure_run, m_isdir, asTxt, K1, ite_true]
    exact h1
  · obtain ⟨c', r', e, hl, x1, x2⟩ := special_last hsa
    rw [hc] at hl; cases hl
    have pc : Plain c := ⟨oa c (by rw [e]; simp), x1, x2⟩
    have or : (b.join c).Ok := by rw [join_plain b pc]; intro x hx; rcases List.mem_append.1 hx with hx | hx; exact ob x hx; rw [List.mem_singleton.1 hx]; exact pc.1
    have sl : (b.join c).slash = false := by rw [join_plain b pc]
    have hr (f : Bool) : s.locate none (b.join c) f = .ok (B ++ [c]) := locate_join hb hB pc (.inr (free_nolink hT))
    have hAB : A.isPrefixOf B = false := by
      rcases x : A.isPrefixOf B with _ | _
      · rfl
      · rw [List.isPrefixOf_iff_prefix.2 ((List.isPrefixOf_iff_prefix.1 x).trans (List.prefix_append B [c]))] at hAT; cases hAT
    obtain ⟨N, H⟩ := go_ok (b := b) hw ha hsa hla hA hm hD or (hr false) (join_special b pc) sl hT hAT fun h => by rw [inside_of (ha' h) hb, hAB]
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨K, H⟩ := H n hn
    refine ⟨K, fun k hk => ?_⟩
    obtain ⟨u, h1, h2⟩ := H k hk
    refine ⟨u, ?_, h2⟩
    obtain ⟨j, hBj⟩ := isDir_iff.1 hB
    have LB := stat_of (look_of (f := true) (by rw [Bool.true_or]; exact hb) hBj (.inr rfl))
    have K1 : kindIs s none b true isDirK = true := by unfold kindIs; rw [LB]; rfl
    have K2 : kindIs s none (b.join c) true (fun _ => true) = false := kindIs_none (hr true) (.inl rfl) hT
    have same := not_same (n := n) (k := k) hw (b := b) ha hla hA hb hBj fun h => by rw [h, List.isPrefixOf_iff_prefix.2 (List.prefix_refl _)] at hAB; cases hAB
    unfold move
    simp only [bind_run, do_, m_audit, pure_run, m_isdir, asTxt, K1, Bool.true_eq_false, ite_false]
    simp only [bind_run] at same
    rw [same]
    simp only [Bool.false_eq_true, ite_false, bind_run, m_base, m_join, pure_run, asTxt, hc, Option.getD_some, m_exists, K2]
    exact h1
end PyLean.TextLibs.Fs
