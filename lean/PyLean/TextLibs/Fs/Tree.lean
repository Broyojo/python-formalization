import PyLean.TextLibs.Fs.Grow

/-! `copytree` makes an equal tree. -/

namespace PyLean.TextLibs.Fs

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX finallyX bind_run pure_run raise_run)

/-- The world of `_copytree`, with `ct` for a nested `copytree` -/
def CW (ct : List O → F O) : World FS O := fsW { ct }
/-- What happens to the target: it has what the source had at the same place under it. -/
def grafted (s : FS) (A D q : Path) : Option Seen := if D.isPrefixOf q = true then s.view (A ++ q.drop D.length) else s.view q
/-- `symlinks=True`, no `ignore`, `copy2`, `ignore_dangling_symlinks=False`, `dirs_exist_ok=False` -/
def keep : Opts O := ⟨.bool true, .none, .glob "copy2", .bool false, .bool false⟩
section
variable {ct : List O → F O}
set_option maxRecDepth 20000
theorem c_name (d n k) : (CW ct).attr "name" (.ent d n k) = pure (.str n) := rfl
theorem c_truth (a : O) : (CW ct).truth a = pure (truthy a) := rfl
theorem c_join (a n) : (CW ct).call "os.path.join(_, _)" [a, .str n] = pure (.path ((asTxt a).join n)) := rfl
theorem c_link (d n k) : (CW ct).call "_.is_symlink()" [.ent d n k] = pure (.bool (isLinkK k.kind)) := rfl
theorem c_dir (d n k) : (CW ct).call "_.is_dir()" [.ent d n k] = fun s => (.ok (.bool (isDirK k.kind || kindIs s (entAt d n).1 (entAt d n).2 true isDirK)), s) := rfl
theorem t_dir (d n k) (s : FS) : asks (CW ct) "_.is_dir()" [.ent d n k] s = (.ok (isDirK k.kind || kindIs s (entAt d n).1 (entAt d n).2 true isDirK), s) := rfl
theorem c_nt : (CW ct).test "os.name == 'nt'" [] = pure false := rfl
theorem c_readlink (a : O) : (CW ct).call "os.readlink(_)" [a] = ask (fun s => s.readlink (asTxt a)) .path := rfl
theorem c_symlink (a b : O) : (CW ct).call "os.symlink(_, _)" [a, b] = upd fun s => s.symlink (asTxt a) (asTxt b) := rfl
theorem c_copy (a b c : O) : (CW ct).call "_(_, _)" [a, b, c] = cpStep (asTxt b) (asTxt c) := rfl
theorem c_nested (a b c d e f g : O) : (CW ct).call "copytree(_, _, _, _, _, _, _)" [a, b, c, d, e, f, g] = ct [a, b, c, d, e, f, g] := rfl
theorem c_stat (a b : O) : (CW ct).call "copystat(_, _)" [a, b] = ask (fun s => s.stat none (asTxt b) true) (fun _ => .none) := rfl
theorem c_statl (a b c : O) : (CW ct).call "copystat(_, _, follow_symlinks=_)" [a, b, c] = ask (fun s => s.stat none (asTxt b) false) (fun _ => .none) := rfl
theorem c_mkdirs (a b : O) : (CW ct).call "os.makedirs(_, exist_ok=_)" [a, b] = fun s => (match FS.makedirs (truthy b) ((asTxt a).comps.length + 1) s (asTxt a) with | (.ok _, s) => (.ok .none, s) | (.error e, s) => (.error (.err e), s)) := rfl
theorem c_bool (b : Bool) : (CW ct).bool b = .bool b := rfl
end

variable {ct : List O → F O}
/-- The entry of a directory that `scandir` has read by its path -/
def entry (a : Txt) (y : Name × Node) : O := .ent (.inl a) y.1 y.2
/-- What a nested `copytree` has to do: from the directory at `A`, which `a` leads to and which has at most `k` levels, to the free place `T`. -/
def CopyOk (ct : List O → F O) (k : Nat) : Prop := ∀ (s : FS) (x : O) (b : Txt) (A T : Path), Wf s → (∀ r n, s.get (A ++ r) = some n → r.length ≤ k) → s.locate none (asTxt x) true = .ok A → s.isDir A = true →
  (∀ d, x ≠ .int d) → b.Ok → s.locate none b false = .ok T → b.special = false → s.get T = none → A.isPrefixOf T = false →
  ∃ u, ct [x, .path b, .bool true, .none, .glob "copy2", .bool false, .bool false] s = (.ok (.path b), u) ∧ Ext s u ∧ ∀ q, u.view q = grafted s A T q

theorem symlink_of {s : FS} {t b : Txt} {p : Path} (ht : ¬(t.abs = false ∧ t.comps = [])) (hb : s.locate none b false = .ok p) (hs : b.special = false) (hsl : b.slash = false) (hn : s.get p = none) : s.symlink t b = .ok (s.add p (.link t)) := by
  unfold FS.symlink; rw [ite_eq_right ht, hb]; show (if _ then _ else _) = _
  rw [ite_eq_right (by simp [hs, hn]), ite_eq_right (by simp [hsl])]
theorem mkdir_of {s : FS} {b : Txt} {p : Path} (hb : s.locate none b false = .ok p) (hs : b.special = false) (hn : s.get p = none) : s.mkdir b = .ok (s.add p .dir) := by
  unfold FS.mkdir; rw [hb]; show (if _ then _ else _) = _
  rw [ite_eq_right (by simp [hs, hn])]
theorem kindIs_none {s : FS} {b : Txt} {p : Path} {f : Bool} {P : Kind → Bool} (hb : s.locate none b f = .ok p) (hb' : f = true ∨ b.slash = false) (hn : s.get p = none) : kindIs s none b f P = false := by
  have : s.look none b f = .error .ENOENT := by
    unfold FS.look; rw [show (f || b.slash) = f by rcases hb' with h | h <;> simp [h], hb]; show (match s.get p with | none => _ | some n => _) = _
    rw [hn]
  unfold kindIs FS.stat; rw [this]; rfl
theorem stat_of {s : FS} {at_ : Option Nat} {t : Txt} {p : Path} {n : Node} {f : Bool} (h : s.look at_ t f = .ok (p, n)) : s.stat at_ t f = .ok n := by unfold FS.stat; rw [h]; rfl
/-- A regular file to a free place -/
theorem cp_of {s : FS} {a b : Txt} {p q : Path} {n : Node} (ha : s.look none a true = .ok (q, n)) (hn : n.kind ≠ .dir) (hb : s.locate none b true = .ok p) (hsl : b.slash = false) (hp : s.get p = none) :
    s.cp a b = .ok ((s.add p .file).setData s.next (s.data n.ino)) := by
  have hk (P) := kindIs_none (P := P) hb (.inl rfl) hp
  have hs : s.stat none b true = .error .ENOENT := by
    have : s.look none b true = .error .ENOENT := by
      unfold FS.look; rw [Bool.true_or, hb]; show (match s.get p with | none => _ | some n => _) = _
      rw [hp]
    unfold FS.stat; rw [this]; rfl
  unfold FS.cp; simp only [hk, Bool.false_eq_true, ite_false, hs, stat_of ha, ha, hsl, Bool.not_false, hb, hp, hn]
theorem free_nolink {s : FS} {p : Path} (h : s.get p = none) : ∀ i t, s.get p ≠ some ⟨i, .link t⟩ := fun _ _ e => by rw [h] at e; cases e

/-- One entry: the target has it, and the rest is as it was. `s` is the file system before the copy began, `u` that of now. -/
theorem entry_copied {k : Nat} (hct : CopyOk ct k) {s u : FS} (hw : Wf s) (E : Ext s u) {a b : Txt} (ob : b.Ok) {A T : Path} (hk : ∀ r n, u.get (A ++ r) = some n → r.length ≤ k + 1) (ha : s.locate none a true = .ok A) (hA : s.isDir A = true)
    (hb : u.locate none b true = .ok T) (hT : u.isDir T = true) (hAT : A.isPrefixOf T = false) {y : Name × Node} (hy : y ∈ s.kids A) (hf : u.get (T ++ [y.1]) = none) :
    ∃ v, copyEntry (CW ct) (entry a y) (.path (a.join y.1)) (.path (b.join y.1)) (entry a y) keep u = (.ok (), v) ∧ Ext u v ∧ ∀ q, v.view q = if (T ++ [y.1]).isPrefixOf q = true then u.view (A ++ [y.1] ++ q.drop (T ++ [y.1]).length) else u.view q := by
  obtain ⟨c, n⟩ := y
  have hc : s.get (A ++ [c]) = some n := (mem_get hw.keys).1 (mem_kids.1 hy)
  have pc : Plain c := hw.names _ _ _ hc
  have hcu := E.get _ _ hc
  have hau : u.locate none a true = .ok A := E.locate (.inr (.inr (dir_nolink (E.dir hA)))) ha
  have hAu := E.dir hA
  have hbc (f : Bool) : u.locate none (b.join c) f = .ok (T ++ [c]) := locate_join hb hT pc (.inr (free_nolink hf))
  have sl (t : Txt) : (t.join c).slash = false := by rw [join_plain t pc]
  have empty (q : Path) (h : (T ++ [c]).isPrefixOf q = true) (hq : q ≠ T ++ [c]) : u.get q = none := by
    rcases x : u.get q with _ | m
    · rfl
    · obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 h
      obtain ⟨i, e⟩ := isDir_iff.1 (E.wf.anc _ r m x fun h => hq (by simp [h])); rw [hf] at e; cases e
  -- a file or a link: only its own place is new
  have single {v : FS} {w : Seen} (P : Put u v (T ++ [c]) w) (hv : u.view (A ++ [c]) = some w) (hnd : n.kind ≠ .dir) (q : Path) :
      v.view q = if (T ++ [c]).isPrefixOf q = true then u.view (A ++ [c] ++ q.drop (T ++ [c]).length) else u.view q := by
    rw [P.new]
    by_cases e : q = T ++ [c]
    · subst e; simp [List.isPrefixOf_iff_prefix, ← hv]
    · rw [ite_eq_right e]; split
      · rename_i h; rw [view_none.2 (empty q h e)]; symm; rw [view_none]
        rcases x : u.get (A ++ [c] ++ q.drop (T ++ [c]).length) with _ | m
        · rfl
        · obtain ⟨i, e'⟩ := isDir_iff.1 (E.wf.anc _ _ m x fun h' => e (by
            obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 h
            rw [List.drop_left] at h'; simp [h']))
          rw [hcu] at e'; cases e'; exact (hnd rfl).elim
      · rfl
  have lk (f : Bool) (h : f = false ∨ ∀ i t, u.get (A ++ [c]) ≠ some ⟨i, .link t⟩) : u.look none (a.join c) f = .ok (A ++ [c], n) := look_of (by rw [sl, Bool.or_false]; exact locate_join hau hAu pc h) hcu (.inl (sl a))
  obtain ⟨i, kd⟩ := n
  cases kd with
  | file =>
    have L := lk true (.inr fun _ _ e => by rw [hcu] at e; cases e)
    have K : kindIs u none (a.join c) true isDirK = false := by unfold kindIs; rw [stat_of L]; rfl
    have C := cp_of L (by simp) (hbc true) (sl b) hf
    have P := file_put E.wf (u.data i) hT pc hf
    refine ⟨_, ?_, P.toExt, single P (view_some hcu) (by simp)⟩
    simp only [entry, copyEntry, bind_run, c_link, pure_run, c_truth, t_dir, isLinkK, isDirK, truthy, entAt, K, Bool.or_self, Bool.false_eq_true, ite_false, ite_true, do_, c_copy, asTxt, cpStep, C]
  | link t =>
    have L := lk false (.inl rfl)
    have R : u.readlink (a.join c) = .ok t := by unfold FS.readlink; rw [L]; rfl
    have P := add_put (k := .link t) E.wf hT pc hf (fun t' h => by cases h; exact E.wf.links _ _ _ hcu) (by simp)
    have Y := symlink_of (E.wf.links _ _ _ hcu) (hbc false) (join_special b pc) (sl b) hf
    have G : (u.add (T ++ [c]) (.link t)).get (T ++ [c]) = some ⟨u.next, .link t⟩ := by rw [get_add, hf]; simp
    have Z := stat_of (look_of (f := false) (by rw [sl, Bool.or_false]; exact P.toExt.locate (.inr (.inl rfl)) (hbc false)) G (.inl (sl b)))
    refine ⟨_, ?_, P.toExt, single P (view_some hcu) (by simp)⟩
    simp only [entry, copyEntry, bind_run, c_link, pure_run, c_truth, isLinkK, truthy, Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true, c_nt, c_readlink, asTxt, ask, R, keep, do_, c_symlink, upd, Y, c_statl, Z]
  | dir =>
    have L := lk true (.inr fun _ _ e => by rw [hcu] at e; cases e)
    have hk (r : Path) (n : Node) (h : u.get (A ++ [c] ++ r) = some n) : r.length ≤ k := by
      have := hk ([c] ++ r) n (by rw [← List.append_assoc]; exact h); simpa using this
    have ob' : (b.join c).Ok := by rw [join_plain b pc]; intro x hx; rcases List.mem_append.1 hx with hx | hx; exact ob x hx; rw [List.mem_singleton.1 hx]; exact pc.1
    obtain ⟨v, h1, h2, h3⟩ := hct u (entry a (c, ⟨i, .dir⟩)) (b.join c) (A ++ [c]) (T ++ [c]) E.wf hk (locate_join hau hAu pc (.inr fun _ _ e => by rw [hcu] at e; cases e)) (isDir_iff.2 ⟨i, hcu⟩) (fun d h => nomatch h) ob' (hbc false) (join_special b pc) hf (by
      rcases x : (A ++ [c]).isPrefixOf (T ++ [c]) with _ | _
      · rfl
      · obtain ⟨r, e⟩ := List.isPrefixOf_iff_prefix.1 x
        rcases List.eq_nil_or_concat r with rfl | ⟨r, z, rfl⟩
        · rw [List.append_nil] at e; rw [(List.append_inj' e rfl).1] at hAT; rw [List.isPrefixOf_iff_prefix.2 (List.prefix_refl _)] at hAT; cases hAT
        · rw [List.concat_eq_append, ← List.append_assoc] at e; rw [← (List.append_inj' e rfl).1] at hAT; rw [List.append_assoc, List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)] at hAT; cases hAT)
    refine ⟨v, ?_, h2, h3⟩
    simp only [entry] at h1
    simp only [entry, copyEntry, bind_run, c_link, pure_run, c_truth, t_dir, isLinkK, isDirK, truthy, Bool.true_or, Bool.false_eq_true, ite_false, ite_true, nested, keep, do_, c_nested, h1]

/-! ### The loop and the whole -/
set_option maxRecDepth 20000

theorem makedirs_of {s : FS} {b : Txt} {T : Path} (ok : Bool) (n : Nat) (ob : b.Ok) (hb : s.locate none b false = .ok T) (hs : b.special = false) (hn : s.get T = none) : FS.makedirs ok (n + 1) s b = (.ok (), s.add T .dir) := by
  obtain ⟨D, c, _, _, _, hD, hh⟩ := locate_split ob hs hb
  have A : ¬(b.head.comps ≠ [] ∧ kindIs s none b.head true (fun _ => true) = false) := by
    rintro ⟨h1, h2⟩
    have hh := hh.resolve_left h1
    obtain ⟨i, e⟩ := isDir_iff.1 hD
    unfold kindIs at h2; rw [stat_of (look_of (by rw [Bool.true_or]; exact hh) e (.inl rfl))] at h2; cases h2
  have M (P : Prop) [Decidable P] (h : ¬P) : FS.makedirs.make ok s P b = (.ok (), s.add T .dir) := by
    unfold FS.makedirs.make; rw [ite_eq_right (fun x => h x.1), mkdir_of hb hs hn]
  unfold FS.makedirs
  show (match (if b.head.comps ≠ [] ∧ kindIs s none b.head true (fun _ => true) = false then _ else _ : R Unit × FS) with | (.error e, s) => _ | (.ok _, s) => _) = _
  rw [ite_eq_right A]; exact M _ A
/-- The names that are done are there, and nothing else. -/
def sofar (s : FS) (A T : Path) (l : List Name) (q : Path) : Option Seen :=
  if T.isPrefixOf q = true then (match q.drop T.length with | [] => some .dir | c :: r => if c ∈ l then s.view (A ++ c :: r) else none) else s.view q
theorem loop_copied {k : Nat} (hct : CopyOk ct k) {s : FS} (hw : Wf s) {a b : Txt} (ob : b.Ok) {A T : Path} (hk : ∀ r n, s.get (A ++ r) = some n → r.length ≤ k + 1) (ha : s.locate none a true = .ok A) (hA : s.isDir A = true)
    (hAT : A.isPrefixOf T = false) (hT : s.get T = none) : ∀ (r : List (Name × Node)) (l : List Name) (u : FS), (∀ y ∈ r, y ∈ s.kids A) → (l ++ r.map Prod.fst).Nodup → Ext s u → u.locate none b true = .ok T → (∀ q, u.view q = sofar s A T l q) →
      ∃ v, eachX (copyPass (CW ct) (.path a) (.path b) none true keep) (r.map (entry a)) [] u = (.ok [], v) ∧ Ext u v ∧ ∀ q, v.view q = sofar s A T (l ++ r.map Prod.fst) q := by
  intro r
  -- nothing of the source is below the target
  have apart (x : Path) : T.isPrefixOf (A ++ x) = true → s.get (A ++ x) = none := by
    intro h; rcases e : s.get (A ++ x) with _ | n
    · rfl
    · obtain ⟨y, h⟩ := List.isPrefixOf_iff_prefix.1 h
      by_cases hy : y = []
      · subst hy; rw [List.append_nil] at h; rw [← h, hT] at e; cases e
      · obtain ⟨i, e'⟩ := isDir_iff.1 (hw.anc T y n (by rw [h]; exact e) hy); rw [hT] at e'; cases e'
  induction r with
  | nil => intro l u _ _ E _ h; exact ⟨u, rfl, .refl E.wf, by simpa using h⟩
  | cons y r ih =>
    intro l u hr hn E hb h
    have hy := hr y List.mem_cons_self
    have hnl : y.1 ∉ l := fun x => by rw [List.map_cons, List.nodup_append] at hn; exact hn.2.2 _ x _ List.mem_cons_self rfl
    have hTd : u.isDir T = true := by
      have := h T; unfold sofar at this; rw [ite_eq_left (List.isPrefixOf_iff_prefix.2 (List.prefix_refl _)), List.drop_length] at this
      unfold FS.view at this; rcases e : u.get T with _ | ⟨i, _ | _ | _⟩ <;> rw [e] at this <;> first | cases this | skip
      exact isDir_iff.2 ⟨i, e⟩
    have vA (x : Path) : u.view (A ++ x) = s.view (A ++ x) := by
      rw [h]; unfold sofar
      rcases e : T.isPrefixOf (A ++ x) with _ | _
      · rfl
      · rw [ite_eq_left rfl, view_none.2 (apart x e)]
        obtain ⟨z, e'⟩ := List.isPrefixOf_iff_prefix.1 e
        rw [← e', List.drop_left]
        rcases z with _ | ⟨c, z⟩
        · rw [List.append_nil] at e'; rw [e', List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)] at hAT; cases hAT
        · rcases List.append_eq_append_iff.1 e' with ⟨w, h1, _⟩ | ⟨w, h1, _⟩
          · obtain ⟨i, e2⟩ := isDir_iff.1 hA
            by_cases hw' : w = []
            · rw [hw', List.append_nil] at h1; rw [h1, List.isPrefixOf_iff_prefix.2 (List.prefix_refl _)] at hAT; cases hAT
            · obtain ⟨i, e3⟩ := isDir_iff.1 (hw.anc T w _ (by rw [← h1]; exact e2) hw'); rw [hT] at e3; cases e3
          · rw [h1, List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)] at hAT; cases hAT
    have hku (x : Path) (n : Node) (e : u.get (A ++ x) = some n) : x.length ≤ k + 1 := by
      have := vA x; rw [view_some e] at this
      rcases e' : s.get (A ++ x) with _ | n'
      · rw [view_none.2 e'] at this; cases this
      · exact hk _ _ e'
    have free : u.get (T ++ [y.1]) = none := by
      rw [← view_none, h]; unfold sofar; rw [ite_eq_left (List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)), List.drop_left]; simp [hnl]
    obtain ⟨v, h1, h2, h3⟩ := entry_copied hct hw E ob hku ha hA hb hTd hAT hy free
    have hv (q : Path) : v.view q = sofar s A T (l ++ [y.1]) q := by
      rw [h3]
      rcases e : (T ++ [y.1]).isPrefixOf q with _ | _
      · rw [ite_eq_right (by decide), h]; unfold sofar
        rcases e' : T.isPrefixOf q with _ | _
        · rfl
        · obtain ⟨z, rfl⟩ := List.isPrefixOf_iff_prefix.1 e'
          rw [ite_eq_left rfl, ite_eq_left rfl, List.drop_left]
          rcases z with _ | ⟨c, z⟩
          · rfl
          · have : c ≠ y.1 := by rintro rfl; rw [List.isPrefixOf_iff_prefix.2 ⟨z, by simp⟩] at e; cases e
            simp [this]
      · obtain ⟨z, rfl⟩ := List.isPrefixOf_iff_prefix.1 e
        rw [ite_eq_left rfl, List.drop_left, List.append_assoc, vA]; unfold sofar
        rw [List.append_assoc, ite_eq_left (List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)), List.drop_left]; simp
    obtain ⟨w, g1, g2, g3⟩ := ih (l ++ [y.1]) v (fun z hz => hr z (List.mem_cons_of_mem _ hz)) (by simpa using hn) (E.trans h2) (h2.locate (.inr (.inr (dir_nolink (h2.dir hTd)))) hb) hv
    refine ⟨w, ?_, h2.trans g2, fun q => by rw [g3]; simp⟩
    have P : copyPass (CW ct) (.path a) (.path b) none true keep [] (entry a y) u = (.ok [], v) := by
      unfold copyPass
      have := h1; simp only [entry] at this
      simp only [entry, bind_run, pure_run, c_name, c_join, asTxt, Bool.false_eq_true, ite_false, ite_true, tryX, this]
    simp only [List.map_cons, eachX, bind_run, P]; exact g1
theorem copytree_ok {k : Nat} (hct : ∀ j, k = j + 1 → CopyOk ct j) : CopyOk (fun a => copytree (fsW { ct, inner := innerOf ct }) (a.getD 0 .none) (a.getD 1 .none) (opts a 2)) k := by
  intro s x b A T hw hk ha hA hx ob hb hs hT hAT
  obtain ⟨i, eA⟩ := isDir_iff.1 hA
  obtain ⟨D, c, _, pc, rfl, hD, _⟩ := locate_split ob hs hb
  have P := add_put (k := .dir) hw hD pc hT (fun _ h => nomatch h) (by simp)
  have hTd : (s.add (D ++ [c]) .dir).isDir (D ++ [c]) = true := isDir_iff.2 ⟨s.next, by rw [get_add, hT]; simp⟩
  have hb1 : (s.add (D ++ [c]) .dir).locate none b true = .ok (D ++ [c]) := locate_mono (s := s) P.get rfl rfl (.inr rfl) (.inr (.inr (dir_nolink hTd))) hb
  have hv (q : Path) : (s.add (D ++ [c]) .dir).view q = sofar s A (D ++ [c]) [] q := by
    rw [P.new]; unfold sofar
    by_cases e : q = D ++ [c]
    · subst e; rw [ite_eq_left rfl, ite_eq_left (List.isPrefixOf_iff_prefix.2 (List.prefix_refl _)), List.drop_length]
    · rw [ite_eq_right e]
      rcases e' : (D ++ [c]).isPrefixOf q with _ | _
      · rfl
      · obtain ⟨z, rfl⟩ := List.isPrefixOf_iff_prefix.1 e'
        rw [ite_eq_left rfl, List.drop_left]
        rcases z with _ | ⟨c', z⟩
        · simp at e
        · simp only [List.not_mem_nil, ite_false]; rw [view_none]
          rcases e2 : s.get (D ++ [c] ++ c' :: z) with _ | n
          · rfl
          · obtain ⟨i, e3⟩ := isDir_iff.1 (hw.anc _ _ n e2 (by simp)); rw [hT] at e3; cases e3
  have loop : ∃ v, eachX (copyPass (CW ct) x (.path b) none true keep) ((s.kids A).map (entry (asTxt x))) [] (s.add (D ++ [c]) .dir) = (.ok [], v) ∧ Ext (s.add (D ++ [c]) .dir) v ∧ ∀ q, v.view q = sofar s A (D ++ [c]) ((s.kids A).map Prod.fst) q := by
    cases k with
    | zero =>
      have : s.kids A = [] := by
        rcases e : s.kids A with _ | ⟨y, r⟩
        · rfl
        · have := hk [y.1] y.2 ((mem_get hw.keys).1 (mem_kids.1 (by rw [e]; exact List.mem_cons_self))); simp at this
      rw [this]; exact ⟨_, rfl, .refl P.wf, hv⟩
    | succ k =>
      have := loop_copied (hct k rfl) hw ob hk ha hA hAT hT (s.kids A) [] _ (fun _ h => h) (by simpa using kids_nodup hw A) P.toExt hb1 hv
      exact this
  obtain ⟨v, h1, h2, h3⟩ := loop
  have hS : v.stat none b true = .ok ⟨s.next, .dir⟩ := stat_of (look_of (by rw [Bool.true_or]; exact h2.locate (.inr (.inr (dir_nolink (h2.dir hTd)))) hb1) (h2.get _ _ (by rw [get_add, hT]; simp)) (.inr rfl))
  have hC : s.scandir (asTxt x) = .ok (s.kids A) := by
    unfold FS.scandir; rw [look_of (by rw [Bool.true_or]; exact ha) eA (.inr rfl)]; rfl
  refine ⟨v, ?_, P.toExt.trans h2, fun q => ?_⟩
  · have hM := makedirs_of false b.comps.length ob hb hs hT
    have R1 : (fsW { ct, inner := innerOf ct }).call "os.scandir(_)" [x] s = (.ok (.lst ((s.kids A).map (entry (asTxt x)))), s) := by
      have : (fsW { ct, inner := innerOf ct }).call "os.scandir(_)" [x] = ask (fun s => s.scandir (asTxt x)) fun l => .lst (l.map (entry (asTxt x))) := by
        cases x <;> first | rfl | exact (hx _ rfl).elim
      rw [this]; unfold ask; dsimp only; rw [hC]
    have R2 : innerOf ct [.lst ((s.kids A).map (entry (asTxt x))), x, .path b, .bool true, .none, .glob "copy2", .bool false, .bool false] s = (.ok (.path b), v) := by
      show copytree_ (CW ct) ((s.kids A).map (entry (asTxt x))) x (.path b) keep s = _
      unfold copytree_
      have N : (CW ct).isNone keep.ignore = true := rfl
      have U : ((CW ct).same keep.copy ((CW ct).glob "copy2") || (CW ct).same keep.copy ((CW ct).glob "copy")) = true := rfl
      have M : (CW ct).call "os.makedirs(_, exist_ok=_)" [.path b, keep.exist] s = (.ok .none, s.add (D ++ [c]) .dir) := by
        rw [c_mkdirs]; show (match FS.makedirs false (b.comps.length + 1) s b with | (.ok _, s) => _ | (.error e, s) => _) = _; rw [hM]
      have Z : (CW ct).call "copystat(_, _)" [x, .path b] v = (.ok .none, v) := by rw [c_stat]; show ask (fun s => s.stat none b true) _ v = _; unfold ask; dsimp only; rw [hS]
      simp only [N, U, bind_run, pure_run, ite_true, do_, M, h1, tryX, Z]
    show copytree (fsW { ct, inner := innerOf ct }) x (.path b) keep s = _
    unfold copytree withX
    have Q (n : String) (a : List O) (h : (fsW { ct, inner := innerOf ct }).call n a = pure .none) : do_ (fsW { ct, inner := innerOf ct }) n a s = (.ok (), s) := by unfold do_; rw [bind_run, h]; rfl
    simp only [bind_run, Q "sys.audit(_, _, _)" _ rfl, R1, finallyX]
    exact R2
  · rw [h3]; unfold sofar grafted
    rcases e : (D ++ [c]).isPrefixOf q with _ | _
    · rfl
    · obtain ⟨z, rfl⟩ := List.isPrefixOf_iff_prefix.1 e
      rw [ite_eq_left rfl, ite_eq_left rfl, List.drop_left]
      rcases z with _ | ⟨c', z⟩
      · rw [List.append_nil, view_some eA]; rfl
      · dsimp only; split
        · rfl
        · rename_i hn; symm; rw [view_none]
          rcases e2 : s.get (A ++ c' :: z) with _ | n
          · rfl
          · have : ∃ m, s.get (A ++ [c']) = some m := by
              by_cases hz : z = []
              · subst hz; exact ⟨n, e2⟩
              · obtain ⟨i, e3⟩ := isDir_iff.1 (hw.anc (A ++ [c']) z n (by simpa using e2) hz); exact ⟨_, e3⟩
            obtain ⟨m, e3⟩ := this
            exact (hn (List.mem_map.2 ⟨(c', m), mem_kids.2 ((mem_get hw.keys).2 e3), rfl⟩)).elim
theorem treeW_ok : ∀ k, CopyOk (fun a => copytree (treeW k) (a.getD 0 .none) (a.getD 1 .none) (opts a 2)) k
  | 0 => copytree_ok (ct := fun _ => pure .none) fun _ h => nomatch h
  | k + 1 => copytree_ok (ct := fun a => copytree (treeW k) (a.getD 0 .none) (a.getD 1 .none) (opts a 2)) fun j h => by cases h; exact treeW_ok k
/-- `copytree(a, b, symlinks=True)` of a directory to a free place that is not in it: no exception, `b` comes back, the target has what the source has at the same place, and all else is as it was. -/
theorem copytree_tree {s : FS} (hw : Wf s) {x : O} {b : Txt} {A T : Path} (hx : ∀ d, x ≠ .int d) (ha : s.locate none (asTxt x) true = .ok A) (hA : s.isDir A = true) (ob : b.Ok) (hs : b.special = false) (hb : s.locate none b false = .ok T) (hT : s.get T = none) (hAT : A.isPrefixOf T = false) :
    ∃ N, ∀ n, N ≤ n → ∃ u, copytree (treeW n) x (.path b) keep s = (.ok (.path b), u) ∧ Ext s u ∧ ∀ q, u.view q = grafted s A T q := by
  obtain ⟨B, hB⟩ := short_all s hw.keys
  exact ⟨B, fun n hn => treeW_ok n s x b A T hw (fun r m e => by have := hB _ _ e; simp at this; omega) ha hA hx ob hb hs hT hAT⟩
end PyLean.TextLibs.Fs
