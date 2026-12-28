import PyLean.TextLibs.Rt.Norm
import PyLean.TextLibs.Mb.Mh
import PyLean.TextLibs.Mb.BabylRead

/-!
Mailboxes on actual directories and labels (Lib/mailbox.py): `list_folders` of `Maildir` (:493-500) and `MH` (:1194-1200), `Babyl.get_labels` (:1406-1413) and `Babyl._pre_mailbox_hook` (:1445-1453).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Rt

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Mb PyLean.TextLibs.Ta
open PyLean.TextLibs.Zm (splitAt joinWith)
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_)

/-! ### Folders -/

/-- A tree of directories: the names in the directory at a path, or none if there is no directory -/
abbrev Tree := T → Option (List T)
def noDir : PyExc := .named "FileNotFoundError" "[Errno 2] No such file or directory"
def onTree {U F : Type} (W : Md.MdW U F) (d : Tree) : Md.MdW U F :=
  { W with listdir := fun p => match d p with | some l => pure l | none => raise noDir, isdir := fun p => pure (d p).isSome }
/-- `r` are the names `x` of which `file x` is a directory in the mailbox, each once, in the order in which the directory has them. -/
def Folders (d : Tree) (path : T) (names : List T) (ok : T → Prop) (file : T → T) (r : List T) : Prop :=
  (∀ x, x ∈ r ↔ ok x ∧ file x ∈ names ∧ (d (Md.pj path (file x))).isSome = true) ∧ (r.map file).Sublist names
/-- Only one list is that, if no name is there twice. -/
theorem sub_eq {α : Type} [DecidableEq α] : ∀ {l a b : List α}, l.Nodup → a.Sublist l → b.Sublist l → (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], a, b, _, h1, h2, _ => by rw [List.sublist_nil.1 h1, List.sublist_nil.1 h2]
  | c :: l, a, b, h, h1, h2, e => by
    have hc := (List.nodup_cons.1 h).1
    cases h1 with
    | cons _ h1 => cases h2 with
      | cons _ h2 => exact sub_eq (List.nodup_cons.1 h).2 h1 h2 e
      | cons_cons _ h2 => exact absurd (h1.subset ((e c).2 List.mem_cons_self)) hc
    | cons_cons _ h1 => cases h2 with
      | cons _ h2 => exact absurd (h2.subset ((e c).1 List.mem_cons_self)) hc
      | cons_cons _ h2 =>
        rename_i a b
        rw [sub_eq (a := a) (b := b) (List.nodup_cons.1 h).2 h1 h2 fun x => ?_]
        have := e x
        by_cases hx : x = c
        · subst hx; exact ⟨fun m => absurd (h1.subset m) hc, fun m => absurd (h2.subset m) hc⟩
        · simpa [hx] using this
theorem folders_one {d : Tree} {path : T} {names : List T} {ok : T → Prop} {file : T → T} (inj : ∀ x y, file x = file y → x = y) (h : names.Nodup) {r r' : List T} (h1 : Folders d path names ok file r) (h2 : Folders d path names ok file r') : r = r' := by
  have e := sub_eq h h1.2 h2.2 fun x => by
    simp only [List.mem_map]
    constructor <;> rintro ⟨y, m, rfl⟩
    · exact ⟨y, (h2.1 y).2 ((h1.1 y).1 m), rfl⟩
    · exact ⟨y, (h1.1 y).2 ((h2.1 y).1 m), rfl⟩
  have inj' : ∀ (a b : List T), a.map file = b.map file → a = b := by
    intro a; induction a with
    | nil => intro b h; cases b with | nil => rfl | cons _ _ => simp at h
    | cons x a ih => intro b h; cases b with | nil => simp at h | cons y b => simp at h; rw [inj x y h.1, ih b h.2]
  exact inj' r r' e

abbrev Lister := ∀ {U F : Type}, Md.MdW U F → Md.DM U (List T)
/-- `Maildir.list_folders()`: the names behind the dot, for the names in the directory of the mailbox that are a dot and more and are directories. Without that directory it is the exception of `os.listdir`. Nothing changes. -/
def MaildirFolders (f : Lister) : Prop := ∀ (U F : Type) (W : Md.MdW U F) (d : Tree) (s : Md.Mdir) (u : U), match d s.path with
  | some names => ∃ r, f (onTree W d) (s, u) = (.ok r, s, u) ∧ Folders d s.path names (· ≠ []) (46 :: ·) r
  | none => f (onTree W d) (s, u) = (.error noDir, s, u)
abbrev HLister := ∀ {U F : Type}, Mh.MhW U F → Mh.HM U F (List T)
/-- `MH.list_folders()`: the names in the directory of the mailbox that are directories -/
def MhFolders (f : HLister) : Prop := ∀ (U F : Type) (W : Mh.MhW U F) (d : Tree) (s : Mh.Mbx F) (u : U), match d s.path with
  | some names => ∃ r, f { W with toMdW := onTree W.toMdW d } (s, u) = (.ok r, s, u) ∧ Folders d s.path names (fun _ => True) id r
  | none => f { W with toMdW := onTree W.toMdW d } (s, u) = (.error noDir, s, u)
def FoldersReal : Prop := MaildirFolders (@Md.listFolders) ∧ MhFolders (@Mh.listFolders)

theorem md_folders {U F : Type} (W : Md.MdW U F) (d : Tree) (s : Md.Mdir) (u : U) : ∀ l : List T, ∃ r, Md.folders (onTree W d) l (s, u) = (.ok r, s, u) ∧ Folders d s.path l (· ≠ []) (46 :: ·) r
  | [] => ⟨[], rfl, by simp, by simp⟩
  | e :: l => by
    obtain ⟨r, h1, h2, h3⟩ := md_folders W d s u l
    have q : (low ((onTree W d).isdir (Md.pj s.path e)) : Md.DM U Bool) (s, u) = (.ok (d (Md.pj s.path e)).isSome, s, u) := rfl
    by_cases c : (e.length > 1 ∧ e.head? = some 46) ∧ (d (Md.pj s.path e)).isSome = true
    · obtain ⟨⟨c1, c2⟩, c3⟩ := c
      obtain ⟨x, rfl⟩ : ∃ x, e = 46 :: x := by cases e with | nil => simp at c1 | cons a x => simp at c2; exact ⟨x, by rw [c2]⟩
      refine ⟨x :: r, ?_, fun y => ?_, by simpa using h3⟩
      · unfold Md.folders; rw [if_pos ⟨c1, c2⟩]; simp only [bind_run, self_, q, c3, if_true, h1, pure_run]; rfl
      · rw [List.mem_cons, h2]; constructor
        · rintro (rfl | ⟨a, b, c⟩); exact ⟨fun h => by subst h; simp at c1, List.mem_cons_self, c3⟩; exact ⟨a, List.mem_cons_of_mem _ b, c⟩
        · rintro ⟨a, b, c⟩; rcases List.mem_cons.1 b with b | b; exact .inl (by simpa using b); exact .inr ⟨a, b, c⟩
    · refine ⟨r, ?_, fun y => ?_, h3.trans (List.sublist_cons_self _ _)⟩
      · unfold Md.folders
        by_cases c1 : e.length > 1 ∧ e.head? = some 46
        · have : (d (Md.pj s.path e)).isSome = false := by simpa [c1] using c
          rw [if_pos c1]; simp only [bind_run, self_, q, this, Bool.false_eq_true, if_false, h1]
        · rw [if_neg c1]; exact h1
      · rw [h2]; constructor
        · rintro ⟨a, b, c⟩; exact ⟨a, List.mem_cons_of_mem _ b, c⟩
        · rintro ⟨a, b, c'⟩; rcases List.mem_cons.1 b with b | b
          · subst b; exact absurd ⟨⟨by cases y with | nil => exact absurd rfl a | cons _ _ => simp, rfl⟩, c'⟩ c
          · exact ⟨a, b, c'⟩
theorem mh_folders {U F : Type} (W : Mh.MhW U F) (d : Tree) (s : Mh.Mbx F) (u : U) : ∀ l : List T, ∃ r, Mh.folders { W with toMdW := onTree W.toMdW d } l (s, u) = (.ok r, s, u) ∧ Folders d s.path l (fun _ => True) id r
  | [] => ⟨[], rfl, by simp, by simp⟩
  | e :: l => by
    obtain ⟨r, h1, h2, h3⟩ := mh_folders W d s u l
    have q : (low ((onTree W.toMdW d).isdir (Md.pj s.path e)) : Mh.HM U F Bool) (s, u) = (.ok (d (Md.pj s.path e)).isSome, s, u) := rfl
    have q := q
    by_cases c : (d (Md.pj s.path e)).isSome = true
    · refine ⟨e :: r, ?_, fun y => ?_, by simpa using h3⟩
      · unfold Mh.folders; simp only [bind_run, self_]; erw [q]; simp only [c, if_true, bind_run, h1, pure_run]
      · rw [List.mem_cons, h2]; constructor
        · rintro (rfl | ⟨a, b, c⟩); exact ⟨trivial, List.mem_cons_self, c⟩; exact ⟨a, List.mem_cons_of_mem _ b, c⟩
        · rintro ⟨a, b, c⟩; rcases List.mem_cons.1 b with b | b; exact .inl b; exact .inr ⟨a, b, c⟩
    · refine ⟨r, ?_, fun y => ?_, h3.trans (List.sublist_cons_self _ _)⟩
      · unfold Mh.folders; simp only [bind_run, self_]; erw [q]; simp only [c, if_false, Bool.false_eq_true]; exact h1
      · rw [h2]; constructor
        · rintro ⟨a, b, c⟩; exact ⟨a, List.mem_cons_of_mem _ b, c⟩
        · rintro ⟨a, b, c'⟩; rcases List.mem_cons.1 b with b | b
          · subst b; exact absurd c' c
          · exact ⟨a, b, c'⟩
theorem foldersReal_proven : FoldersReal := by
  constructor
  · intro U F W d s u
    cases h : d s.path with
    | some names =>
      obtain ⟨r, h1, h2⟩ := md_folders W d s u names
      refine ⟨r, ?_, h2⟩
      show Md.listFolders (onTree W d) (s, u) = _
      unfold Md.listFolders
      have : (low ((onTree W d).listdir s.path) : Md.DM U (List T)) (s, u) = (.ok names, s, u) := by simp [low, onTree, h, pure_run]
      simp only [bind_run, self_, this, h1]
    | none =>
      show Md.listFolders (onTree W d) (s, u) = _
      unfold Md.listFolders
      have : (low ((onTree W d).listdir s.path) : Md.DM U (List T)) (s, u) = (.error noDir, s, u) := by simp [low, onTree, h, raise_run]
      simp only [bind_run, self_, this]
  · intro U F W d s u
    cases h : d s.path with
    | some names =>
      obtain ⟨r, h1, h2⟩ := mh_folders W d s u names
      refine ⟨r, ?_, h2⟩
      show Mh.listFolders _ (s, u) = _
      unfold Mh.listFolders
      have : (low ((onTree W.toMdW d).listdir s.path) : Mh.HM U F (List T)) (s, u) = (.ok names, s, u) := by simp [low, onTree, h, pure_run]
      simp only [bind_run, self_]; erw [this]; exact h1
    | none =>
      show Mh.listFolders _ (s, u) = _
      unfold Mh.listFolders
      have : (low ((onTree W.toMdW d).listdir s.path) : Mh.HM U F (List T)) (s, u) = (.error noDir, s, u) := by simp [low, onTree, h, raise_run]
      simp only [bind_run, self_]; erw [this]

/-! ### Labels -/

/-- An order of a set: any function that gives the same items in some order -/
def Orders (o : List Item → List Item) : Prop := ∀ l, (o l).Perm l
abbrev Labeler := ∀ {U F : Type}, SfW U F → SM U F Unit → SM U F (List Item)
/-- `Babyl.get_labels()` of a mailbox whose table is there: the labels that some message has and that are none of the seven special ones, each once, in the order that the set has. Nothing changes. -/
def LabelsLaw (f : Labeler) : Prop := ∀ (U F : Type) (W : SfW U F) (gen : SM U F Unit) (s : Sf F) (u : U), Orders W.order → s.toc ≠ none →
  ∃ l, f W gen (s, u) = (.ok l, s, u) ∧ l.Nodup ∧ ∀ x, x ∈ l ↔ (∃ p ∈ s.labels, x ∈ p.2) ∧ x ∉ special
def LabelsReal : Prop := LabelsLaw (@babLabels)
theorem dups_nodup {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | _ n ih => cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp, ih _ ?_ _ rfl⟩
      have := List.length_filter_le (fun b => !b == a) l
      subst hn; simp only [List.length_cons]; omega
theorem labels_run {U F : Type} (W : SfW U F) (gen : SM U F Unit) (s : Sf F) (u : U) (h : s.toc ≠ none) : babLabels W gen (s, u) = (.ok (W.order ((s.labels.flatMap (·.2)).eraseDups.filter (· ∉ special))), s, u) := by
  unfold babLabels lookup; simp only [bind_run, self_, h, if_false, if_true, pure_run]
theorem labelsReal_proven : LabelsReal := by
  intro U F W gen s u ho ht
  refine ⟨_, labels_run W gen s u ht, (ho _).nodup_iff.2 ((dups_nodup _).filter _), fun x => ?_⟩
  rw [(ho _).mem_iff, List.mem_filter, List.mem_eraseDups, List.mem_flatMap]; simp

/-! ### The header of a Babyl file -/

section
open PyLean.TextLibs.Mb.Law
abbrev PreHook := Env → BoxW Mem Nat Nat → (List Item → List Item) → SM Mem (Nat × T) Unit → Nat × T → SM Mem (Nat × T) Unit
/-- The files of `memW`, where the sets have the order `o` -/
def babW (E : Env) (X : BoxW Mem Nat Nat) (o : List Item → List Item) : SfW Mem (Nat × T) := { memW E X with order := o }
def line (ls : B) (t : B) : B := t ++ ls
/-- `Babyl._pre_mailbox_hook(f)` of a mailbox whose table is there, for labels that are texts with the bytes `enc` in UTF-8, writes three lines and ^_ at the end of the new file: BABYL OPTIONS:, Version: 5, and Labels: with the labels of `get_labels` with commas between. If no label has a line feed, what stands before ^_ are whole lines none of which starts a message (`Head`, with which `mb-babyl-read` finds the messages behind it, and no other one); and if none has a comma, the line cut at its commas gives the labels again. Nothing else changes. -/
def HeaderLaw (f : PreHook) : Prop := ∀ (E : Env) (X : BoxW Mem Nat Nat) (o : List Item → List Item) (gen : SM Mem (Nat × T) Unit) (s : Sf (Nat × T)) (u : Mem) (i : Nat) (p : T) (enc : T → B),
  Sep E.ls → Orders o → s.toc ≠ none → End u i → (∀ q ∈ s.labels, ∀ x ∈ q.2, ∃ t, x = .s t ∧ Zf.encUtf8 t = .ok (enc t)) →
  ∃ (l : List T) (y : B), l.Nodup ∧ (∀ t, t ∈ l ↔ (∃ q ∈ s.labels, .s t ∈ q.2) ∧ .s t ∉ special) ∧
    y = line E.ls (cs "BABYL OPTIONS:") ++ line E.ls (cs "Version: 5") ++ line E.ls (cs "Labels:" ++ joinWith 44 (l.map enc)) ∧
    f E X o gen (i, p) (s, u) = (.ok (), s, app u i (y ++ [31])) ∧
    ((∀ t ∈ l, 10 ∉ enc t) → Head E.ls y) ∧ ((∀ t ∈ l, 44 ∉ enc t) → l ≠ [] → Zm.splitAt 44 (joinWith 44 (l.map enc)) = l.map enc)
def HeaderReal : Prop := HeaderLaw fun E X o gen f => babPre (babW E X o) gen f

theorem encode_all {W : SfW Mem (Nat × T)} (enc : T → B) : ∀ (l : List Item) (u : Mem), (∀ x ∈ l, ∃ t, x = .s t ∧ Zf.encUtf8 t = .ok (enc t)) → ∃ ts : List T, l = ts.map .s ∧ encodeAll W l u = (.ok (ts.map enc), u)
  | [], u, _ => ⟨[], rfl, rfl⟩
  | x :: l, u, h => by
    obtain ⟨t, rfl, ht⟩ := h x List.mem_cons_self
    obtain ⟨ts, rfl, e⟩ := encode_all (W := W) enc l u fun y m => h y (List.mem_cons_of_mem _ m)
    refine ⟨t :: ts, rfl, ?_⟩
    have : encodeL W (.s t) u = (.ok (enc t), u) := by unfold encodeL; simp only [ht]; rfl
    unfold encodeAll; simp only [bind_run, this, e, pure_run]; rfl
theorem mem_join {c : Nat} {s : Nat} : ∀ {l : List B}, c ∈ joinWith s l → c = s ∨ ∃ x ∈ l, c ∈ x
  | [], h => by simp [joinWith] at h
  | [p], h => .inr ⟨p, by simp, h⟩
  | p :: q :: l, h => by
    unfold joinWith at h; rcases List.mem_append.1 h with h | h
    · exact .inr ⟨p, by simp, h⟩
    · rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · rcases mem_join h with h | ⟨x, m, h⟩; exact .inl h; exact .inr ⟨x, List.mem_cons_of_mem _ m, h⟩
theorem headerReal_proven : HeaderReal := by
  intro E X o gen s u i p enc hs ho ht hu he
  obtain ⟨L, h1, h2, h3⟩ := labelsReal_proven Mem (Nat × T) (babW E X o) gen s u ho ht
  have h1 : babLabels (babW E X o) gen (s, u) = (.ok L, s, u) := h1
  obtain ⟨l, rfl, h4⟩ := encode_all (W := babW E X o) enc L u fun x m => by
    obtain ⟨⟨q, m1, m2⟩, _⟩ := (h3 x).1 m; exact he q m1 x m2
  have ew : (babW E X o).linesep = E.ls := rfl
  have hj : List.intercalate [44] (l.map enc) = joinWith 44 (l.map enc) := join_eq 44 _
  refine ⟨l, _, ?_, fun t => ?_, rfl, ?_, fun hn => ⟨?_, ?_⟩, fun hc hl => split_join 44 (by simpa using hl) fun x m => by obtain ⟨t, m1, rfl⟩ := List.mem_map.1 m; exact hc t m1⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at h2; exact h2.imp fun h e => h (by rw [e])
  · rw [← h3]; simp
  · show babPre (babW E X o) gen (i, p) (s, u) = _
    unfold babPre; simp only [bind_run, h1, low, h4]
    have hw := fun b => write_end (E := E) (X := X) (p := p) hu b
    have : ∀ b, (babW E X o).write (i, p) b u = (.ok (), app u i b) := hw
    rw [this, ew, hj]; simp [line]
  · unfold line; rw [← List.append_assoc]; exact whole_sep hs _
  · obtain ⟨a, ea, an⟩ := hs.split
    have hx : ∀ {b : B}, 10 ∉ b → lines (b ++ E.ls) = [b ++ E.ls] := by
      intro b hb; rw [ea, ← List.append_assoc]; exact lines_ln (by simp [hb, an])
    have n3 : 10 ∉ cs "Labels:" ++ joinWith 44 (l.map enc) := by
      intro m; rcases List.mem_append.1 m with m | m
      · exact absurd m (by decide)
      · rcases mem_join m with m | ⟨x, m1, m2⟩
        · exact absurd m (by decide)
        · obtain ⟨t, m3, rfl⟩ := List.mem_map.1 m1; exact hn t m3 m2
    unfold line
    rw [List.append_assoc, Whole.app (whole_sep hs _), Whole.app (whole_sep hs _), hx (b := cs "BABYL OPTIONS:") (by decide), hx (b := cs "Version: 5") (by decide), hx n3]
    intro x m; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> intro h <;> simp [cs] at h
end
end PyLean.TextLibs.Rt
