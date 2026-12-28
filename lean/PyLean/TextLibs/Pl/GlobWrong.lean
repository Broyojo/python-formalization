import PyLean.TextLibs.Pl.GlobLaw

/-! `Path.glob`: two findings, and wrong functions that the law excludes -/

namespace PyLean.TextLibs.PlGlob

open PyLean PyLean.CoreLibs.Cli

/-! ### A tree given by its list of nodes -/
def treeOf (l : List Kind) (cwd : Nat) : FS := ⟨fun i => l.getD i .file, 0, cwd⟩
def rankOf (r : List Nat) (n : Nat) : Nat := r.getD n 0
def okAt (l : List Kind) (r : List Nat) (h i : Nat) : Bool := decide (rankOf r i < h) && match l.getD i .file with
  | .dir _ _ kids _ => decide (kids.map (·.1)).Nodup && kids.all fun k => decide (k.1 ≠ [] ∧ 47 ∉ k.1 ∧ k.1 ≠ [46] ∧ k.1 ≠ [46, 46]) &&
      (match l.getD k.2 .file with | .dir .. => decide (rankOf r k.2 < rankOf r i) | .link (some t) => !isDirK (l.getD t .file) || decide (rankOf r t < rankOf r i) | _ => true)
  | _ => true
theorem tree_ok {l r h cwd} (hh : 0 < h) (hr : r.length ≤ l.length) (a : (List.range l.length).all (okAt l r h) = true) (links : Bool) : NamesOk (treeOf l cwd) ∧ Height (treeOf l cwd) links (rankOf r) h := by
  have at_ : ∀ i, okAt l r h i = true := fun i => by
    by_cases hi : i < l.length
    · exact List.all_eq_true.1 a i (List.mem_range.2 hi)
    · have : l.getD i .file = .file := by simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      have z : rankOf r i = 0 := by simp [rankOf, List.getD, List.getElem?_eq_none (Nat.le_trans hr (Nat.le_of_not_lt hi))]
      simp only [okAt, this, z, Bool.and_true, decide_eq_true_eq]; exact hh
  have kid : ∀ n li e kids up, (treeOf l cwd).node n = .dir li e kids up → (kids.map (·.1)).Nodup ∧ ∀ k ∈ kids, (k.1 ≠ [] ∧ 47 ∉ k.1 ∧ k.1 ≠ [46] ∧ k.1 ≠ [46, 46]) ∧
      (match l.getD k.2 .file with | .dir .. => decide (rankOf r k.2 < rankOf r n) | .link (some t) => !isDirK (l.getD t .file) || decide (rankOf r t < rankOf r n) | _ => true) = true := fun n li e kids up q => by
    have := at_ n
    have q : l.getD n .file = .dir li e kids up := q
    unfold okAt at this; rw [q] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨fun n li e kids up q => ⟨(kid n _ _ _ _ q).1, fun k hk => ((kid n _ _ _ _ q).2 k hk).1⟩, fun n => ?_, fun n li e kids up q k hk d => ?_, fun _ n li e kids up q k hk t ht d => ?_⟩
  · have := at_ n; unfold okAt at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  · have := ((kid n _ _ _ _ q).2 k hk).2
    have d : isDirK (l.getD k.2 .file) = true := d
    cases e : l.getD k.2 .file with
    | file => rw [e] at d; cases d
    | link t => rw [e] at d; cases d
    | dir _ _ _ _ => rw [e] at this; exact of_decide_eq_true this
  · have := ((kid n _ _ _ _ q).2 k hk).2
    have ht : l.getD k.2 .file = .link (some t) := ht
    have d : isDirK (l.getD t .file) = true := d
    rw [ht] at this; dsimp only at this; rw [d] at this; simpa using this

/-! ### Findings -/
def gave (r : Except Exc (Option (List T))) (l : List T) : Bool := match r with | .ok (some x) => x == l | _ => false
theorem gave_eq {r l} (h : gave r l = true) : r = .ok (some l) := by
  unfold gave at h; split at h
  · rw [eq_of_beq h]
  · cases h
/-- Path('/').glob(pattern) gives absolute paths only. -/
def RootStays : Prop := ∀ n fs pat case_ links out, NamesOk fs → pathGlob n fs [47] pat case_ links = .ok (some out) → ∀ q ∈ out, q.head? = some 47
/-- An empty disk: `Path('/').glob('**/')` gives '.'. -/
theorem rootStays_refuted : ¬ RootStays := fun R => by
  have := R 5 (treeOf [.dir true true [] 0] 0) (cs "**/") none false [cs "."] (tree_ok (r := [0]) (h := 1) (by decide) (by decide) (by decide +kernel) false).1 (gave_eq (by decide +kernel)) (cs ".") (by simp)
  revert this; decide
/-- Where there are no symbolic links and every directory may be read and entered, recurse_symlinks makes no difference to what is found. -/
def LinksOnly : Prop := ∀ n fs root pat case_ out out', NamesOk fs → (∀ i, match fs.node i with | .link _ => False | .dir l e _ _ => l = true ∧ e = true | .file => True) →
  pathGlob n fs root pat case_ false = .ok (some out) → pathGlob n fs root pat case_ true = .ok (some out') → ∀ q, q ∈ out ↔ q ∈ out'
/-- A directory a with a file c: `glob('**/a[!b]c', recurse_symlinks=True)` gives a/c, as [!b] matches the slash. -/
theorem linksOnly_refuted : ¬ LinksOnly := fun R => by
  have := (R 5 (treeOf [.dir true true [(cs "a", 1)] 0, .dir true true [(cs "c", 2)] 0, .file] 0) (cs ".") (cs "**/a[!b]c") none [] [cs "a/c"] (tree_ok (r := [1, 0, 0]) (h := 2) (by decide) (by decide) (by decide +kernel) false).1
    (fun i => match i with | 0 => ⟨rfl, rfl⟩ | 1 => ⟨rfl, rfl⟩ | 2 => trivial | _ + 3 => trivial) (gave_eq (by decide +kernel)) (gave_eq (by decide +kernel)) (cs "a/c")).2 (by simp)
  cases this

/-! ### Wrong functions -/
/-- The working directory has a directory a with a directory a with a file x in it, a file b, a link l to the first a, and a directory p that may not be listed. -/
def treeL : List Kind := [.dir true true [(cs "t", 1)] 0, .dir true true [(cs "a", 2), (cs "b", 3), (cs "l", 4), (cs "p", 7)] 0, .dir true true [(cs "a", 5)] 1, .file, .link (some 2), .dir true true [(cs "x", 6)] 2, .file, .dir false true [(cs "z", 8)] 1, .file]
def treeR : List Nat := [4, 3, 2, 0, 0, 1, 0, 0, 0]
def treeW : FS := treeOf treeL 1
theorem treeW_ok (links) : NamesOk treeW ∧ Height treeW links (rankOf treeR) 5 := tree_ok (by decide) (by decide) (by decide +kernel) links
/-- What the law says for this tree -/
def right (root pat : T) (case_ : Option Bool) (links : Bool) : List T :=
  let parts := partsOf pat ++ if pat.getLast? = some 47 then [[]] else []
  (gives treeW (optsOf case_ links) 5 parts (joinPF root []) false).map (shown root parts.getLast?)
def Good (pat : T) : Prop := pat.head? ≠ some 47 ∧ partsOf pat ≠ []
instance (pat) : Decidable (Good pat) := inferInstanceAs (Decidable (_ ∧ _))
theorem by_law {f} (L : GlobLaw f) (root pat case_ links) (g : Good pat) : ∃ N, ∀ n ≥ N, f n treeW root pat case_ links = .ok (some (right root pat case_ links)) :=
  (L treeW root pat case_ links (rankOf treeR) 5 (treeW_ok links).1 (treeW_ok links).2).2.2 g.1 g.2
/-- f asks the function itself for something else, and changes what it gives by w. -/
theorem wrong_at {f : GlobFn} {w : List T → List T} (root pat case_ links root' pat' case' links') (g : Good pat) (g' : Good pat')
    (e : ∀ n, f n treeW root pat case_ links = match pathGlob n treeW root' pat' case' links' with | .ok (some l) => .ok (some (w l)) | r => r)
    (ne : w (right root' pat' case' links') ≠ right root pat case_ links) : ¬ GlobLaw f := fun L => by
  obtain ⟨N, a⟩ := by_law L root pat case_ links g
  obtain ⟨M, b⟩ := by_law globLaw_proven root' pat' case' links' g'
  have a := a (max N M) (Nat.le_max_left _ _)
  rw [e, b _ (Nat.le_max_right _ _)] at a
  simp only [Except.ok.injEq, Option.some.injEq] at a; exact ne a
def after (w : List T → List T) : GlobFn := fun n fs root pat c l => match pathGlob n fs root pat c l with | .ok (some x) => .ok (some (w x)) | r => r
theorem id_after (r : Except Exc (Option (List T))) : r = match r with | .ok (some l) => .ok (some (id l)) | r => r := by
  rcases r with _ | _ | _ <;> rfl
/-- ** without the directory itself -/
theorem glob_wrong1 : ¬ GlobLaw (after (·.drop 1)) := wrong_at (cs ".") (cs "**") none false _ _ _ _ (by decide +kernel) (by decide +kernel) (fun _ => rfl) (by decide +kernel)
/-- case_sensitive is not looked at. -/
theorem glob_wrong2 : ¬ GlobLaw fun n fs root pat _ l => pathGlob n fs root pat none l := wrong_at (cs ".") (cs "A") (some false) false (cs ".") (cs "A") none false (by decide +kernel) (by decide +kernel) (fun _ => id_after _) (by decide +kernel)
/-- ** goes down into links always. -/
theorem glob_wrong3 : ¬ GlobLaw fun n fs root pat c _ => pathGlob n fs root pat c true := wrong_at (cs ".") (cs "**") none false (cs ".") (cs "**") none true (by decide +kernel) (by decide +kernel) (fun _ => id_after _) (by decide +kernel)
/-- The slash at the end of the pattern is not looked at: files too -/
theorem glob_wrong4 : ¬ GlobLaw fun n fs root pat c l => pathGlob n fs root (if pat.getLast? = some 47 then pat.dropLast else pat) c l :=
  wrong_at (cs ".") (cs "*/") none false (cs ".") (cs "*") none false (by decide +kernel) (by decide +kernel) (fun _ => id_after _) (by decide +kernel)
/-- Another order -/
theorem glob_wrong5 : ¬ GlobLaw (after List.reverse) := wrong_at (cs ".") (cs "*") none false _ _ _ _ (by decide +kernel) (by decide +kernel) (fun _ => rfl) (by decide +kernel)
/-- Each path once: **/a/** finds what is in a/a twice. -/
theorem glob_wrong6 : ¬ GlobLaw (after List.eraseDups) := wrong_at (cs ".") (cs "**/a/**") none false _ _ _ _ (by decide +kernel) (by decide +kernel) (fun _ => rfl) (by decide +kernel)
/-- '..' as a name that is not there -/
theorem glob_wrong7 : ¬ GlobLaw (after fun l => l.filter fun p => !(comps p).contains (cs "..")) := wrong_at (cs ".") (cs "a/..") none false _ _ _ _ (by decide +kernel) (by decide +kernel) (fun _ => rfl) (by decide +kernel)
/-- A part without wildcards is looked for in the list of the directory also if case_sensitive is not given: p/z is not found, as p cannot be listed. -/
theorem glob_wrong8 : ¬ GlobLaw fun n fs root pat c l => pathGlob n fs root pat (some (c.getD true)) l := wrong_at (cs ".") (cs "p/z") none false (cs ".") (cs "p/z") (some true) false (by decide +kernel) (by decide +kernel) (fun _ => id_after _) (by decide +kernel)
/-- ./ stays in front. -/
theorem glob_wrong9 : ¬ GlobLaw (after fun l => l.map (cs "./" ++ ·)) := wrong_at (cs ".") (cs "a") none false _ _ _ _ (by decide +kernel) (by decide +kernel) (fun _ => rfl) (by decide +kernel)
/-- A pattern without parts gives the path itself. -/
theorem glob_wrong10 : ¬ GlobLaw fun n fs root pat c l => match pathGlob n fs root pat c l with | .error ("ValueError", _) => .ok (some [root]) | r => r := fun L => by
  have := (L treeW (cs ".") [] none false (rankOf treeR) 5 (treeW_ok false).1 (treeW_ok false).2).2.1 (by decide) (by decide) 0
  revert this; show ¬ (Except.ok _ = Except.error _); intro h; cases h
def GlobHere : Prop := GlobLaw pathGlob ∧ MatchLaw rmatch
theorem globHere : GlobHere := ⟨globLaw_proven, matchLaw_proven⟩
end PyLean.TextLibs.PlGlob
