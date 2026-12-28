import PyLean.TextLibs.Rt.Norm
import PyLean.TextLibs.Tar.Walk

/-!
Places in the tree of files: a root and the parts that name something. `norm` gives the same text for two paths exactly if they have the same place. With this, `TarFile._find_link_target` (Lib/tarfile.py:3055-3072) on actual names.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Path PyLean.CoreLibs.Cli
open PyLean.TextLibs.Zm (splitAt joinWith)
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (low)

theorem tw_mem {α : Type} {f : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l.takeWhile f → f x = true
  | [], _, h => by simp at h
  | a :: l, x, h => by
    rw [List.takeWhile_cons] at h; split at h
    · rcases List.mem_cons.1 h with rfl | h; assumption; exact tw_mem h
    · simp at h
/-- The parts that are not empty -/
def clean (p : T) : List T := (splitAt 47 p).filter (· ≠ [])
/-- The normal path with the root `q` and the parts `l` -/
def place (q : T) (l : List T) : T :=
  let t := q ++ joinWith 47 ((if q = [] then List.replicate (fromRight l).1 dots else []) ++ (fromRight l).2)
  if t = [] then [46] else t

theorem right_clean : ∀ l : List T, fromRight (l.filter (· ≠ [])) = fromRight l
  | [] => rfl
  | c :: r => by
    have ih := right_clean r
    by_cases h : c = []
    · subst h; rw [List.filter_cons_of_neg (by simp), ih]; simp [fromRight]
    · rw [List.filter_cons_of_pos (by simpa using h)]; simp only [fromRight, ih]
theorem clean_app (a b : T) : clean (a ++ 47 :: b) = clean a ++ clean b := by unfold clean; rw [split_app, List.filter_append]
theorem clean_nil : clean [] = [] := rfl
theorem clean_slash (p : T) : clean (47 :: p) = clean p := by have := clean_app [] p; simpa [clean_nil] using this
theorem clean_end (p : T) : clean (p ++ [47]) = clean p := by have := clean_app p []; simpa [clean_nil] using this
theorem root_rest (p : T) : ∃ k, p = List.replicate k 47 ++ restOf p := by
  unfold restOf splitrootP
  split
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
theorem clean_slashes (k : Nat) (p : T) : clean (List.replicate k 47 ++ p) = clean p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, clean_slash, ih]
theorem clean_rest (p : T) : clean (restOf p) = clean p := by
  obtain ⟨k, h⟩ := root_rest p
  conv => rhs; rw [h, clean_slashes]
/-- `norm` is a function of the root and the parts that are not empty. -/
theorem norm_place (p : T) : norm p = place (rootOf p) (clean p) := by
  unfold norm place normParts
  rw [← clean_rest p, clean, right_clean]

/-- All characters are slashes. -/
def Slashes (p : T) : Prop := ∀ c ∈ p, c = 47
instance (p : T) : Decidable (Slashes p) := inferInstanceAs (Decidable (∀ c ∈ p, c = 47))
theorem clean_of_slashes : ∀ {p : T}, Slashes p → clean p = []
  | [], _ => rfl
  | c :: p, h => by rw [h c List.mem_cons_self, clean_slash]; exact clean_of_slashes fun c m => h c (List.mem_cons_of_mem _ m)
/-- The root of a text with a character that is no slash does not depend on what is behind it. -/
theorem root_app : ∀ {p : T} (x : T), ¬Slashes p → rootOf (p ++ x) = rootOf p
  | [], x, h => absurd (fun c m => by simp at m) h
  | a :: p, x, h => by
    by_cases ha : a = 47
    · subst ha
      cases p with
      | nil => exact absurd (fun c m => by simpa using m) h
      | cons b p =>
        by_cases hb : b = 47
        · subst hb
          cases p with
          | nil => exact absurd (fun c m => by simpa using m) h
          | cons d p =>
            by_cases hd : d = 47
            · subst hd; rfl
            · have : ∀ y : T, rootOf (47 :: 47 :: d :: y) = [47, 47] := by
                intro y; unfold rootOf splitrootP; split <;> rename_i e <;> first | (simp_all; done) | (rename_i hh; simp only [List.cons.injEq, true_and] at e; exact absurd e.symm (hh _))
              simp only [List.cons_append, this]
        · unfold rootOf splitrootP; simp only [List.cons_append]
          split <;> rename_i e <;> simp_all
    · unfold rootOf splitrootP; simp only [List.cons_append]
      split <;> rename_i e <;> simp_all
theorem root_many (k : Nat) (x : T) : rootOf (List.replicate (k + 3) 47 ++ x) = [47] := rfl

/-! ### The folder of a name -/

/-- What stands before the last slash, that slash included -/
def upto (p : T) : T := (p.reverse.dropWhile (· ≠ 47)).reverse
/-- The parts of the folder in which the name is -/
def folder (p : T) : List T := clean (upto p)
theorem upto_app (p : T) : ∃ t, p = upto p ++ t ∧ 47 ∉ t := by
  refine ⟨(p.reverse.takeWhile (· ≠ 47)).reverse, ?_, ?_⟩
  · unfold upto; rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · intro h; simp only [List.mem_reverse] at h; have := tw_mem h; simp at this
theorem upto_end (p : T) : upto p = [] ∨ ∃ q, upto p = q ++ [47] := by
  have key : ∀ q : T, (∀ h : q ≠ [], q.head h = 47) → q.reverse = [] ∨ ∃ r, q.reverse = r ++ [47]
    | [], _ => .inl rfl
    | c :: r, h => .inr ⟨r.reverse, by rw [show c = 47 from h (by simp)]; simp⟩
  exact key _ fun h => by have := List.head_dropWhile_not (p := (· ≠ 47)) (l := p.reverse) h; simpa using this
open PyLean.TextLibs.Mb.Md (psplit)
/-- `posixpath.dirname` by the model of `posixpath.split` -/
def dirOf (p : T) : T := (psplit p).1
theorem dir_upto (p : T) : dirOf p = if Slashes (upto p) then upto p else ((upto p).reverse.dropWhile (· = 47)).reverse := by
  have e : p.take (p.length - (p.reverse.takeWhile (· ≠ 47)).reverse.length) = upto p := by
    obtain ⟨t, h1, h2⟩ := upto_app p
    have h3 : (p.reverse.takeWhile (· ≠ 47)).reverse.length = p.length - (upto p).length := by
      have := congrArg List.length (List.takeWhile_append_dropWhile (p := (· ≠ 47)) (l := p.reverse))
      simp only [List.length_append, List.length_reverse] at this
      unfold upto; simp only [List.length_reverse]; omega
    have h4 : (upto p).length ≤ p.length := by have := congrArg List.length h1; simp at this; omega
    rw [h3, show p.length - (p.length - (upto p).length) = (upto p).length by omega]
    have := List.take_left (l₁ := upto p) (l₂ := t); rw [← h1] at this; exact this
  unfold dirOf psplit
  dsimp only
  rw [e]
  by_cases h : Slashes (upto p)
  · rw [if_pos h, if_pos (by rw [List.all_eq_true]; intro c m; simp [h c m])]
  · rw [if_neg h, if_neg (by rw [List.all_eq_true]; intro x; exact h fun c m => by simpa using x c m)]
theorem strip_slashes (p : T) : ∃ k, p = (p.reverse.dropWhile (· = 47)).reverse ++ List.replicate k 47 := by
  refine ⟨(p.reverse.takeWhile (· = 47)).length, ?_⟩
  have h1 : p.reverse.takeWhile (· = 47) = List.replicate (p.reverse.takeWhile (· = 47)).length 47 := by
    rw [List.eq_replicate_iff]; exact ⟨rfl, fun c m => by simpa using tw_mem m⟩
  have h2 := congrArg List.reverse (List.takeWhile_append_dropWhile (p := (· = 47)) (l := p.reverse))
  rw [List.reverse_append, List.reverse_reverse] at h2
  conv => lhs; rw [← h2, h1]
  simp
theorem clean_back (p : T) : ∀ k, clean (p ++ List.replicate k 47) = clean p
  | 0 => by simp
  | k + 1 => by rw [List.replicate_succ', ← List.append_assoc, clean_end, clean_back p k]

/-- What `posixpath.dirname(name)`, a slash and `link` lead to: for a name in a folder, the parts of the folder and those of `link` behind the root of the name. -/
theorem dir_place {name link : T} (h : folder name ≠ []) : norm (dirOf name ++ 47 :: link) = place (rootOf name) (folder name ++ clean link) := by
  have hs : ¬Slashes (upto name) := fun hs => h (clean_of_slashes hs)
  obtain ⟨k, hk⟩ := strip_slashes (upto name)
  obtain ⟨t, h1, _⟩ := upto_app name
  rw [dir_upto, if_neg hs]
  generalize ((upto name).reverse.dropWhile (· = 47)).reverse = d at hk ⊢
  have hd : ¬Slashes d := fun hd => hs (by rw [hk]; intro c m; rcases List.mem_append.1 m with m | m; exact hd c m; exact (List.mem_replicate.1 m).2)
  rw [norm_place, clean_app, root_app _ hd]
  have e1 : rootOf name = rootOf d := by rw [h1, hk, List.append_assoc]; exact root_app _ hd
  have e2 : folder name = clean d := by unfold folder; rw [hk, clean_back]
  rw [e1, e2]

/-! ### `TarFile._find_link_target` -/

open PyLean.TextLibs.Ta PyLean.TextLibs.Taf
/-- The outside, with `os.path.normpath` as the function of Lib/posixpath.py:345-371 and `os.path.dirname` as that of :177-185 -/
def realPaths {U F : Type} (W : WalkW U F) : WalkW U F := { W with normpath := fun p => pure (normpathPy p), dirname := fun p => pure (dirOf p) }

/-- `m` is the last of `l` whose name leads to the place `t`. -/
def LastAt (t : T) (l : List Mem) (m : Mem) : Prop := ∃ a b, l = a ++ m :: b ∧ norm m.ti.name = t ∧ ∀ x ∈ b, norm x.ti.name ≠ t
/-- None of `l` leads to `t`. -/
def NoneAt (t : T) (l : List Mem) : Prop := ∀ x ∈ l, norm x.ti.name ≠ t
theorem last_or_none (t : T) (l : List Mem) : (∃ m, LastAt t l m) ∨ NoneAt t l := by
  induction l with
  | nil => exact .inr fun x m => by simp at m
  | cons x l ih =>
    rcases ih with ⟨m, a, b, h1, h2, h3⟩ | ih
    · exact .inl ⟨m, x :: a, b, by rw [h1]; rfl, h2, h3⟩
    · by_cases h : norm x.ti.name = t
      · exact .inl ⟨x, [], l, rfl, h, ih⟩
      · exact .inr fun y m => by rcases List.mem_cons.1 m with rfl | m; exact h; exact ih y m
/-- The members before `t`: before it itself, or, if it is not in the list, before the last one with its place in the file -/
def Before (t : Mem) (L l : List Mem) : Prop :=
  (∃ x r, L = l ++ x :: r ∧ x.id = t.id ∧ ∀ y ∈ l, y.id ≠ t.id) ∨ ((∀ y ∈ L, y.id ≠ t.id) ∧ ∃ x r, L = l ++ x :: r ∧ x.ti.offset = t.ti.offset ∧ ∀ y ∈ r, y.ti.offset ≠ t.ti.offset)
def missing (link : T) : PyExc := keyE (cs "linkname " ++ UnicodeObj.unicodeRepr link ++ cs " not found")

section
variable {U F : Type} (W : WalkW U F)
theorem find_go (name : T) (o : Option Mem) : ∀ (l : List Mem) (s : TF F × U),
    findGo (realPaths W) true (norm name) o l false s = (.ok (l.find? fun m => decide (norm m.ti.name = norm name)), s)
  | [], s => by cases o <;> simp [findGo, pure_run]
  | m :: l, s => by
    unfold findGo
    simp only [Bool.false_eq_true, if_false, if_true, bind_run]
    have : (low ((realPaths W).normpath m.ti.name) : AM U F T) s = (.ok (norm m.ti.name), s) := by simp [Wv.low, realPaths, pure_run, norm_is]
    rw [this]; dsimp only
    by_cases h : norm name = norm m.ti.name
    · rw [if_pos h, List.find?_cons_of_pos (by simp [h]), pure_run]
    · rw [if_neg h, find_go name o l s, List.find?_cons_of_neg (by simpa using fun e => h e.symm)]
theorem find_rev {l : List Mem} {t : T} : (∀ m, LastAt t l m → l.reverse.find? (fun m => decide (norm m.ti.name = t)) = some m) ∧ (NoneAt t l → l.reverse.find? (fun m => decide (norm m.ti.name = t)) = none) := by
  constructor
  · rintro m ⟨a, b, rfl, h1, h2⟩
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.find?_append, List.find?_eq_none.2 (by simpa using h2)]
    simp [h1]
  · intro h; rw [List.find?_eq_none]; intro x m; simpa using h x (by simpa using m)
end
/-- A member that is given: only what stands before it is looked at. The two ways to find it: by the object, then by the place in the file. -/
theorem find_before {U F : Type} (W : WalkW U F) (t : Mem) (L : List Mem) (name : T) (s : TF F × U) :
    (∀ l, Before t L l → findGo (realPaths W) true (norm name) (some t) (limits L (some t)).1.reverse (limits L (some t)).2 s = (.ok (l.reverse.find? fun m => decide (norm m.ti.name = norm name)), s)) ∧
    ((∀ y ∈ L, y.id ≠ t.id ∧ y.ti.offset ≠ t.ti.offset) → findGo (realPaths W) true (norm name) (some t) (limits L (some t)).1.reverse (limits L (some t)).2 s = (.error (notHere t), s)) := by
  have skipAll : ∀ (r : List Mem) (l : List Mem), (∀ y ∈ r, y.ti.offset ≠ t.ti.offset) → findGo (realPaths W) true (norm name) (some t) (r ++ l) true s = findGo (realPaths W) true (norm name) (some t) l true s := by
    intro r; induction r with
    | nil => intro l _; rfl
    | cons y r ih =>
      intro l h
      have hy : ¬t.ti.offset = y.ti.offset := fun e => h y List.mem_cons_self e.symm
      rw [List.cons_append, findGo]; simp only [if_true, hy, decide_false, Bool.not_false]
      exact ih l fun y m => h y (List.mem_cons_of_mem _ m)
  constructor
  · rintro l (⟨x, r, rfl, h1, h2⟩ | ⟨h0, x, r, rfl, h1, h2⟩)
    · have : (l ++ x :: r).findIdx? (fun m : Mem => decide (m.id = t.id)) = some l.length := by
        rw [List.findIdx?_append, List.findIdx?_eq_none_iff.2 (by simpa using h2)]; simp [List.findIdx?_cons, h1]
      simp only [limits, this, List.take_left]; exact find_go W name (some t) l.reverse s
    · have : (l ++ x :: r).findIdx? (fun m : Mem => decide (m.id = t.id)) = none := List.findIdx?_eq_none_iff.2 (by simpa using h0)
      simp only [limits, this]
      rw [List.reverse_append, List.reverse_cons, List.append_assoc, skipAll _ _ (by simpa using h2), List.singleton_append, findGo]
      simp only [if_true, h1, decide_true, Bool.not_true]; exact find_go W name (some t) l.reverse s
  · intro h
    have : L.findIdx? (fun m : Mem => decide (m.id = t.id)) = none := List.findIdx?_eq_none_iff.2 (by simpa using fun y m => (h y m).1)
    simp only [limits, this]
    have := skipAll L.reverse [] (by simpa using fun y m => (h y m).2)
    rw [List.append_nil] at this; rw [this]; simp [findGo, raise_run]

/-- The place that a symbolic link means: an absolute link names its place itself, any other starts from the folder of the link. -/
def meant (name link : T) : T := if link.head? = some 47 then norm link else place (rootOf name) (folder name ++ clean link)
/-- The text that the KeyError tells -/
def told (t : Mem) : T := if issym t.ti = true then joinFull [dirOf t.ti.name, t.ti.linkname] else t.ti.linkname
abbrev Finder := ∀ {U F : Type}, WalkW U F → Nat → Mem → AM U F Mem
/-- For an archive whose members are `L`: a symbolic link that satisfies `C` leads to the last member at the place that it means, a hard link to the last one before the link itself whose name has the place of its linkname; if there is none, that is a KeyError with the name, and a hard link that is not of the archive is a ValueError. -/
def TargetLaw (C : T → T → Prop) (f : Finder) : Prop := ∀ (U F : Type) (W : WalkW U F) (n : Nat) (t : Mem) (s s' : TF F × U) (L : List Mem), getmembers (realPaths W) n s = (.ok L, s') →
  (issym t.ti = true → C t.ti.name t.ti.linkname →
    (∀ m, LastAt (meant t.ti.name t.ti.linkname) L m → f (realPaths W) n t s = (.ok m, s')) ∧ (NoneAt (meant t.ti.name t.ti.linkname) L → f (realPaths W) n t s = (.error (missing (told t)), s'))) ∧
  (issym t.ti = false →
    (∀ l, Before t L l → (∀ m, LastAt (norm t.ti.linkname) l m → f (realPaths W) n t s = (.ok m, s')) ∧ (NoneAt (norm t.ti.linkname) l → f (realPaths W) n t s = (.error (missing (told t)), s'))) ∧
    ((∀ y ∈ L, y.id ≠ t.id ∧ y.ti.offset ≠ t.ti.offset) → f (realPaths W) n t s = (.error (notHere t), s')))
/-- A link that is relative and not empty, in a folder or at the top of an archive whose names have no root -/
def Inside (name link : T) : Prop := link ≠ [] ∧ link.head? ≠ some 47 ∧ (folder name ≠ [] ∨ 47 ∉ name)
def TargetInside : Prop := TargetLaw Inside linkTarget
/-- The same for every link that is not empty -/
def TargetEvery : Prop := TargetLaw (fun _ link => link ≠ []) linkTarget

theorem upto_none {p : T} (h : 47 ∉ p) : upto p = [] := by
  obtain ⟨t, h1, _⟩ := upto_app p
  rcases upto_end p with e | ⟨q, e⟩
  · exact e
  · rw [h1, e] at h; exact absurd (by simp) h
theorem root_none {p : T} (h : p.head? ≠ some 47) : rootOf p = [] := by
  unfold rootOf splitrootP; split <;> simp_all
theorem told_place {t : Mem} (hs : issym t.ti = true) (h : Inside t.ti.name t.ti.linkname) : norm (told t) = meant t.ti.name t.ti.linkname := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold told meant; rw [if_pos hs, if_neg h2]
  by_cases hf : folder t.ti.name = []
  · have hn : 47 ∉ t.ti.name := h3.elim (absurd hf) id
    have hu := upto_none hn
    have : dirOf t.ti.name = [] := by rw [dir_upto, hu]; simp [Slashes]
    have hr : t.ti.name.head? ≠ some 47 := fun e => hn (List.mem_of_mem_head? e)
    rw [this, hf, root_none hr, norm_place]
    simp [joinFull, joinSl, h1, root_none h2]
  · have hd : dirOf t.ti.name ≠ [] := by
      intro e
      have hs : ¬Slashes (upto t.ti.name) := fun hs => hf (clean_of_slashes hs)
      obtain ⟨k, hk⟩ := strip_slashes (upto t.ti.name)
      rw [dir_upto, if_neg hs] at e
      rw [e] at hk; exact hs (by rw [hk]; intro c m; exact (List.mem_replicate.1 (by simpa using m)).2)
    rw [← dir_place hf]; simp [joinFull, joinSl, h1, hd]
theorem targetInside_proven : TargetInside := by
  intro U F W n t s s' L hg
  show (_ → _ → (∀ m, _ → linkTarget (realPaths W) n t s = _) ∧ (_ → linkTarget (realPaths W) n t s = _)) ∧ (_ → (∀ l, _ → (∀ m, _ → linkTarget (realPaths W) n t s = _) ∧ (_ → linkTarget (realPaths W) n t s = _)) ∧ (_ → linkTarget (realPaths W) n t s = _))
  have one : ∀ (o : Option Mem) (x : T), getOne (realPaths W) n x o true s = findGo (realPaths W) true (norm x) o (limits L o).1.reverse (limits L o).2 s' := by
    intro o x
    unfold getOne; rw [bind_run, hg]; dsimp only
    simp only [if_true, bind_run]
    have : (low ((realPaths W).normpath x) : AM U F T) s' = (.ok (norm x), s') := by simp [Wv.low, realPaths, pure_run, norm_is]
    rw [this]
  have fin : ∀ (o : Option Mem) (x : T) (r : Except PyExc (Option Mem)), getOne (realPaths W) n x o true s = (r, s') → ∀ (hx : linkTarget (realPaths W) n t s = (do
        match ← getOne (realPaths W) n x o true with
        | none => raise (missing x)
        | some m => return m : AM U F Mem) s), linkTarget (realPaths W) n t s = (match r with | .error e => .error e | .ok none => .error (missing x) | .ok (some m) => .ok m, s') := by
    intro o x r h1 h2
    rw [h2, bind_run, h1]; rcases r with e | _ | m <;> simp [raise_run, pure_run]
  constructor
  · intro hs hc
    have e : linkTarget (realPaths W) n t s = (do
        match ← getOne (realPaths W) n (told t) none true with
        | none => raise (missing (told t))
        | some m => return m : AM U F Mem) s := by
      unfold linkTarget told; simp only [hs, if_true, bind_run, pure_run]
      have : (low ((realPaths W).dirname t.ti.name) : AM U F T) s = (.ok (dirOf t.ti.name), s) := by simp [Wv.low, realPaths, pure_run]
      rw [this]; rfl
    have g := (one none (told t)).trans (find_go W (told t) none L.reverse s')
    rw [told_place hs hc] at g
    constructor
    · intro m hm; rw [fin none _ _ g e, find_rev.1 m hm]
    · intro hm; rw [fin none _ _ g e, find_rev.2 hm]
  · intro hs
    have e : linkTarget (realPaths W) n t s = (do
        match ← getOne (realPaths W) n (told t) (some t) true with
        | none => raise (missing (told t))
        | some m => return m : AM U F Mem) s := by
      unfold linkTarget told; simp only [hs, Bool.false_eq_true, if_false, bind_run, pure_run]; rfl
    have ht : told t = t.ti.linkname := by unfold told; simp [hs]
    constructor
    · intro l hl
      have g := (one (some t) (told t)).trans ((find_before W t L (told t) s').1 l hl)
      rw [ht] at g e ⊢
      constructor
      · intro m hm; rw [fin _ _ _ g e, find_rev.1 m hm]
      · intro hm; rw [fin _ _ _ g e, find_rev.2 hm]
    · intro hl
      have g := (one (some t) (told t)).trans ((find_before W t L (told t) s').2 hl)
      rw [fin _ _ _ g e]
end PyLean.TextLibs.Rt
