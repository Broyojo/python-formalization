import PyLean.TextLibs.Sh.TreeSpec
import PyLean.TextLibs.Sh.Laws

/-! `copytree` makes a tree that is equal to the source. -/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_ok tries_error tries_congr cs)

/-- A tree of a file system; a file and a link have their contents, a directory its names with what they are -/
inductive Tree where
  | file (c : Nat)
  | link (c : Nat)
  | dir (l : List (Nat × Tree))
inductive Node where
  | file (c : Nat)
  | link (c : Nat)
  | dir
abbrev Path := List Nat
def Tree.top : Tree → Node | .file c => .file c | .link c => .link c | .dir _ => .dir
/-- What is at a path of the tree -/
def Tree.at : Tree → Path → Option Node
  | t, [] => some t.top
  | .dir l, n :: q => match l.lookup n with | some t => t.at q | none => none
  | _, _ :: _ => none
/-- At most `n` levels of directories, and in each all names are different -/
inductive Fits : Nat → Tree → Prop
  | file (n c) : Fits n (.file c)
  | link (n c) : Fits n (.link c)
  | dir (n l) : (l.map Prod.fst).Nodup → (∀ x ∈ l, Fits n x.2) → Fits (n + 1) (.dir l)
/-- The file system `v` with the tree `t` at `p`, and all else as it was -/
def graft (v : Path → Option Node) (p : Path) (t : Tree) : Path → Option Node := fun q => if p <+: q then t.at (q.drop p.length) else v q

theorem lookup_mid {l1 r : List (Nat × Tree)} {n : Nat} {t : Tree} (h : n ∉ l1.map Prod.fst) (m : Nat) : (l1 ++ (n, t) :: r).lookup m = if m = n then some t else (l1 ++ r).lookup m := by
  induction l1 with
  | nil => simp only [List.nil_append, List.lookup_cons]; by_cases e : m = n
           · simp [e]
           · simp [beq_eq_false_iff_ne.2 e, e]
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.cons_append, List.lookup_cons, ih h.2]
    by_cases e : m = a
    · subst e; simp [Ne.symm h.1]
    · simp [beq_eq_false_iff_ne.2 e]
theorem graft_snoc (v : Path → Option Node) (p : Path) (l1 : List (Nat × Tree)) (n : Nat) (t : Tree) (h : n ∉ l1.map Prod.fst) : graft (graft v p (.dir l1)) (p ++ [n]) t = graft v p (.dir (l1 ++ [(n, t)])) := by
  funext q; unfold graft
  by_cases hp : p <+: q
  · obtain ⟨r, rfl⟩ := hp
    simp only [List.prefix_append_right_inj, List.prefix_append, ite_true, List.drop_left]
    rcases r with _ | ⟨m, r⟩
    · simp [Tree.at, Tree.top]
    · simp only [List.cons_prefix_cons, List.nil_prefix, and_true, Tree.at, lookup_mid h, List.append_nil]
      by_cases e : n = m
      · subst e; simp [List.length_append]
      · simp [e, Ne.symm e]
  · have : ¬(p ++ [n] <+: q) := fun x => hp ((List.prefix_append p [n]).trans x)
    simp [hp, this]

theorem graft_free (v : Path → Option Node) (p : Path) (l : List (Nat × Tree)) (n : Nat) (h : n ∉ l.map Prod.fst) (q : Path) (hq : p ++ [n] <+: q) : graft v p (.dir l) q = none := by
  obtain ⟨r, rfl⟩ := hq
  have : l.lookup n = none := by simpa [List.lookup_eq_none_iff] using fun a b hab e => h (List.mem_map.2 ⟨(a, b), hab, e.symm⟩)
  simp [graft, List.append_assoc, Tree.at, this]

section
variable {U O : Type}
def Tree.isLink : Tree → Bool | .link _ => true | _ => false
def Tree.isDir : Tree → Bool | .dir _ => true | _ => false
/-- A file system as a world sees it. `S x t`: the object `x`, a path or a DirEntry, stands for the tree `t` of the source, which does not change. `E e n t`: `e` is a DirEntry with the name `n` that stands for `t`. `D x p`: `x` is the path `p`
of the target. `L x c`: `x` is the text of a link. `view` is what there is at the paths of the target. Each step does what it is for, and none fails. -/
structure Files (W : World U O) (copy yes no : O) (S : O → Tree → Prop) (E : O → Nat → Tree → Prop) (D : O → Path → Prop) (L : O → Nat → Prop) (view : U → Path → Option Node) : Prop where
  audit : ∀ a s, ∃ x s', W.call "sys.audit(_, _, _)" a s = (.ok x, s') ∧ view s' = view s
  list : ∀ x l s, S x (.dir l) → ∃ d f o y s1 s2 s3 s4 ent, W.call "os.scandir(_)" [x] s = (.ok d, s1) ∧ W.call "_.__enter__()" [d] s1 = (.ok f, s2) ∧ W.call "list(_)" [f] s2 = (.ok o, s3) ∧ W.call "_.__exit__()" [d] s3 = (.ok y, s4) ∧
    view s4 = view s ∧ (∀ y ∈ l, E (ent y) y.1 y.2) ∧
    ∀ b (p : Opts O) s, W.call "_copytree(entries=_, src=_, dst=_, symlinks=_, ignore=_, copy_function=_, ignore_dangling_symlinks=_, dirs_exist_ok=_)" [o, x, b, p.symlinks, p.ignore, p.copy, p.dangling, p.exist] s = copytree_ W (l.map ent) x b p s
  entry : ∀ e n t, E e n t → S e t
  name : ∀ e n t s, E e n t → ∃ nm, W.attr "name" e s = (.ok nm, s) ∧ (∀ x l, S x (.dir l) → (n, t) ∈ l → ∃ r, W.call "os.path.join(_, _)" [x, nm] s = (.ok r, s) ∧ S r t) ∧ ∀ b p, D b p → ∃ r, W.call "os.path.join(_, _)" [b, nm] s = (.ok r, s) ∧ D r (p ++ [n])
  yes : ∀ s, W.truth yes s = (.ok true, s)
  nt : ∀ s, W.test "os.name == 'nt'" [] s = (.ok false, s)
  islink : ∀ e m t s, E e m t → ∃ x, W.call "_.is_symlink()" [e] s = (.ok x, s) ∧ W.truth x s = (.ok t.isLink, s)
  isdir : ∀ e m t s, E e m t → ∃ x, W.call "_.is_dir()" [e] s = (.ok x, s) ∧ W.truth x s = (.ok t.isDir, s)
  readlink : ∀ x c s, S x (.link c) → ∃ o, W.call "os.readlink(_)" [x] s = (.ok o, s) ∧ L o c
  symlink : ∀ o c b p s, L o c → D b p → ∃ x s', W.call "os.symlink(_, _)" [o, b] s = (.ok x, s') ∧ view s' = graft (view s) p (.link c)
  copy : ∀ x c b p s, S x (.file c) → D b p → ∃ y s', W.call "_(_, _)" [copy, x, b] s = (.ok y, s') ∧ view s' = graft (view s) p (.file c)
  stat : ∀ a s, ∃ x s', W.call "copystat(_, _)" a s = (.ok x, s') ∧ view s' = view s
  statLink : ∀ a s, ∃ x s', W.call "copystat(_, _, follow_symlinks=_)" a s = (.ok x, s') ∧ view s' = view s
  mkdir : ∀ b p s, D b p → (∀ q, p <+: q → view s q = none) → ∃ x s', W.call "os.makedirs(_, exist_ok=_)" [b, no] s = (.ok x, s') ∧ view s' = graft (view s) p (.dir [])

variable {copy yes no : O} {S : O → Tree → Prop} {E : O → Nat → Tree → Prop} {D : O → Path → Prop} {L : O → Nat → Prop} {view : U → Path → Option Node}
/-- What a call of `copytree` for `x` and `b` has to do -/
def Copies (S : O → Tree → Prop) (D : O → Path → Prop) (view : U → Path → Option Node) (m : O → O → M U O α) (l : List (Nat × Tree)) : Prop :=
  ∀ x b p s, S x (.dir l) → D b p → (∀ q, p <+: q → view s q = none) → Tries (m x b s) (fun _ s' => view s' = graft (view s) p (.dir l)) fun _ _ => False
theorem entry_copied {W : World U O} (F : Files W copy yes no S E D L view) (none dangling : O) (l : List (Nat × Tree)) (sub : ∀ m l', (m, Tree.dir l') ∈ l → Copies S D view (fun a b => nested W a b ⟨yes, none, copy, dangling, no⟩) l')
    (use : Bool) (x b e : O) (p : Path) (m : Nat) (t : Tree) (hx : S x (.dir l)) (hb : D b p) (ht : (m, t) ∈ l) (he : E e m t) (s : U) (free : ∀ q, p ++ [m] <+: q → view s q = Option.none) (errs : List O) :
    Tries (copyPass W x b Option.none use ⟨yes, none, copy, dangling, no⟩ errs e s) (fun r s' => r = errs ∧ view s' = graft (view s) (p ++ [m]) t) fun _ _ => False := by
  obtain ⟨nm, h1, h2, h3⟩ := F.name e m t s he
  obtain ⟨a, h4, ha⟩ := h2 x l hx ht
  obtain ⟨c, h5, hc⟩ := h3 b p hb
  have ho : S (if use = true then e else a) t := by
    split
    · exact F.entry e m t he
    · exact ha
  unfold copyPass; push [Bool.false_eq_true, ite_false]
  refine tries_step h1 (tries_step h1 (tries_step h4 (tries_step h1 (tries_step h5 ?_))))
  generalize (if use = true then e else a) = o at ho
  suffices X : Tries (copyEntry W e a c o ⟨yes, none, copy, dangling, no⟩ s) (fun _ s' => view s' = graft (view s) (p ++ [m]) t) fun _ _ => False from tries_of (fun u s' e => by rw [e, tries_ok] at X; exact ⟨trivial, X⟩) fun u s' e => by rw [e, tries_error] at X; exact X.elim
  obtain ⟨y, h6, h7⟩ := F.islink e m t s he
  obtain ⟨z, h8, h9⟩ := F.isdir e m t s he
  unfold copyEntry; push []
  refine tries_step h6 (tries_step h7 ?_)
  cases t with
  | link k =>
    simp only [Tree.isLink, Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true]
    obtain ⟨to, h10, h11⟩ := F.readlink a k s ha
    refine tries_step (F.nt s) ?_
    simp only [Bool.false_eq_true, ite_false]
    refine tries_step h10 (tries_step (F.yes s) ?_)
    simp only [ite_true]
    obtain ⟨_, s', h12, h13⟩ := F.symlink to k c _ s h11 hc
    refine tries_step h12 (tries_step (F.yes s') ?_)
    obtain ⟨_, s'', h14, h15⟩ := F.statLink [o, c, W.bool (!true)] s'
    exact tries_step h14 (h15.trans h13)
  | file k =>
    simp only [Tree.isLink, Bool.false_eq_true, ite_false, ite_true]
    refine tries_step h8 (tries_step h9 ?_)
    simp only [Tree.isDir, Bool.false_eq_true, ite_false]
    obtain ⟨_, s', h12, h13⟩ := F.copy o k c _ s ho hc
    exact tries_step h12 h13
  | dir k =>
    simp only [Tree.isLink, Bool.false_eq_true, ite_false, ite_true]
    refine tries_step h8 (tries_step h9 ?_)
    simp only [Tree.isDir, ite_true]
    exact sub m k ht o c _ s ho hc free
theorem copytree_one {W : World U O} (F : Files W copy yes no S E D L view) (none dangling : O) (hn : W.isNone none = true) (l : List (Nat × Tree)) (hl : (l.map Prod.fst).Nodup)
    (sub : ∀ m l', (m, Tree.dir l') ∈ l → Copies S D view (fun a b => nested W a b ⟨yes, none, copy, dangling, no⟩) l') (x b : O) (p : Path) (s : U) (hx : S x (.dir l)) (hb : D b p) (free : ∀ q, p <+: q → view s q = Option.none) :
    Tries (copytree W x b ⟨yes, none, copy, dangling, no⟩ s) (fun r s' => r = b ∧ view s' = graft (view s) p (.dir l)) fun _ _ => False := by
  unfold copytree; push []
  obtain ⟨_, s0, h0, v0⟩ := F.audit [W.str (cs "shutil.copytree"), x, b] s
  obtain ⟨d, f, o, y, s1, s2, s3, s4, ent, h1, h2, h3, h4, v4, he, h5⟩ := F.list x l s0 hx
  refine tries_step h0 (tries_step h1 (tries_step h2 (tries_step h3 (tries_step h4 ?_))))
  have := h5 b ⟨yes, none, copy, dangling, no⟩ s4
  dsimp only at this; rw [this]
  unfold copytree_; push [hn, ite_true]
  rw [v0] at v4
  obtain ⟨_, s5, h6, v5⟩ := F.mkdir b p s4 hb (by rw [v4]; exact free)
  refine tries_step h6 ?_
  generalize (W.same copy (W.glob "copy2") || W.same copy (W.glob "copy")) = use
  have loop : ∀ (r l1 : List (Nat × Tree)) (s' : U), l = l1 ++ r → view s' = graft (view s) p (.dir l1) → ∀ k : List O → U → Prop, (∀ s'', view s'' = graft (view s) p (.dir l) → k [] s'') →
      Tries (eachX (copyPass W x b Option.none use ⟨yes, none, copy, dangling, no⟩) (r.map ent) [] s') k fun _ _ => False := by
    intro r
    induction r with
    | nil => intro l1 s' e v k K; simp only [List.map_nil, eachX]; rw [tries_pure]; exact K _ (by rw [v, e, List.append_nil])
    | cons z r ih =>
      intro l1 s' e v k K
      obtain ⟨m, t⟩ := z
      have hm : (m, t) ∈ l := by rw [e]; simp
      have nm : m ∉ l1.map Prod.fst := by
        rw [e, List.map_append, List.nodup_append] at hl
        exact fun h => hl.2.2 m h m (by simp) rfl
      have X := entry_copied F none dangling l sub use x b (ent (m, t)) p m t hx hb hm (he _ hm) s' (by rw [v]; exact graft_free _ _ _ _ nm) []
      simp only [List.map_cons, eachX]; rw [tries_bind]
      refine tries_of (fun u s'' e' => ?_) fun u s'' e' => by rw [e', tries_error] at X; exact X
      rw [e', tries_ok] at X
      rw [X.1]
      exact ih (l1 ++ [(m, t)]) s'' (by rw [e]; simp) (by rw [X.2, v, graft_snoc _ _ _ _ _ nm]) k K
  refine loop l [] s5 rfl (by rw [v5, v4]) _ fun s6 v6 => ?_
  obtain ⟨_, s7, h7, v7⟩ := F.stat [x, b] s6
  refine tries_step h7 ?_
  simp only [ite_true]
  exact ⟨trivial, v7.trans v6⟩

/-- With `symlinks=True`, no `ignore`, for a source of any shape and a target where there is nothing: the target is given back, everything of the source is at it, file by file, link by link and directory by directory, and all else is as it was.
`W n` is the world of a call that may go `n` levels down; `copytree` in it is the function itself in `W (n - 1)`. -/
theorem copytree_equal (W : Nat → World U O) (none dangling : O) (F : ∀ n, Files (W n) copy yes no S E D L view) (hn : ∀ n, (W n).isNone none = true)
    (again : ∀ n a b s, (W (n + 1)).call "copytree(_, _, _, _, _, _, _)" [a, b, yes, none, copy, dangling, no] s = copytree (W n) a b ⟨yes, none, copy, dangling, no⟩ s) :
    ∀ (n : Nat) (l : List (Nat × Tree)), Fits (n + 1) (.dir l) → ∀ x b p s, S x (.dir l) → D b p → (∀ q, p <+: q → view s q = Option.none) →
    ∃ s', copytree (W n) x b ⟨yes, none, copy, dangling, no⟩ s = (.ok b, s') ∧ view s' = graft (view s) p (.dir l) := by
  intro n l hl x b p s hx hb free
  suffices H : ∀ (n : Nat) l, Fits (n + 1) (.dir l) → ∀ x b p s, S x (.dir l) → D b p → (∀ q, p <+: q → view s q = Option.none) →
      Tries (copytree (W n) x b ⟨yes, none, copy, dangling, no⟩ s) (fun r s' => r = b ∧ view s' = graft (view s) p (.dir l)) fun _ _ => False by
    have H := H n l hl x b p s hx hb free
    rcases e : copytree (W n) x b ⟨yes, none, copy, dangling, no⟩ s with ⟨y | r, s'⟩ <;> rw [e] at H
    · rw [tries_error] at H; exact H.elim
    · rw [tries_ok] at H; exact ⟨s', by rw [H.1], H.2⟩
  intro n
  induction n with
  | zero =>
    intro l hl x b p s hx hb free
    cases hl with | dir _ _ nd ch =>
    exact copytree_one (F 0) none dangling (hn 0) l nd (fun m l' h => nomatch ch _ h) x b p s hx hb free
  | succ n ih =>
    intro l hl x b p s hx hb free
    cases hl with | dir _ _ nd ch =>
    refine copytree_one (F (n + 1)) none dangling (hn _) l nd (fun m l' h a b p s ha hb hf => ?_) x b p s hx hb free
    have X := ih l' (ch _ h) a b p s ha hb hf
    unfold nested; push [again]
    exact tries_of (fun u s' e => by rw [e, tries_ok] at X; exact X.2) fun u s' e => by rw [e, tries_error] at X; exact X
end
end PyLean.TextLibs.Sh
