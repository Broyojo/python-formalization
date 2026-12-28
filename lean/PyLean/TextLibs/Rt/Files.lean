import PyLean.TextLibs.Rt.Names
import PyLean.TextLibs.Rt.Boxes
import PyLean.TextLibs.Tar.ReadWrong
import PyLean.TextLibs.Zm.Toy
import PyLean.TextLibs.Mb.MhWrong
import PyLean.TextLibs.Mb.BabylBad

/-! Wrong functions for the laws of `Places`, `Names` and `Boxes`, and the case of a symbolic link that the code does not find. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option autoImplicit false
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Path PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T M)
open PyLean.TextLibs.Wv (low self_ B)

/-! ### tarfile -/
section
open PyLean.TextLibs.Taf PyLean.TextLibs.Taf.Rw
/-- An archive with these members, read to its end -/
def arch (l : List Mem) : TF Nat × Wd := st { full with members := l }
theorem arch_get (l : List Mem) : getmembers (realPaths V) 9 (arch l) = (.ok l, arch l) := rfl
def l1 : List Mem := [mk 0 "a", mk 1 "d/a", mk 2 "d/l" 50 "a", mk 3 "d/a", mk 4 "a"]
/-- What the law says for the link `d/l` to `a` -/
theorem sym_at {C : T → T → Prop} {f : Finder} (h : TargetLaw C f) (c : C (cs "d/l") (cs "a")) : (f (realPaths V) 9 (mk 2 "d/l" 50 "a") (arch l1)).1 = .ok (mk 3 "d/a") :=
  congrArg Prod.fst (((h _ _ V 9 (mk 2 "d/l" 50 "a") _ _ l1 (arch_get l1)).1 (by decide) c).1 (mk 3 "d/a") ⟨l1.take 3, [mk 4 "a"], rfl, by decide +kernel, by decide +kernel⟩)
theorem in_dl : Inside (cs "d/l") (cs "a") := by unfold Inside; decide +kernel
def l2 : List Mem := [mk 0 "a", mk 1 "b", mk 2 "a" 49 "a", mk 3 "a"]
/-- and for the hard link `a` to `a` -/
theorem hard_at {C : T → T → Prop} {f : Finder} (h : TargetLaw C f) : (f (realPaths V) 9 (mk 2 "a" 49 "a") (arch l2)).1 = .ok (mk 0 "a") :=
  congrArg Prod.fst ((((h _ _ V 9 (mk 2 "a" 49 "a") _ _ l2 (arch_get l2)).2 (by decide)).1 (l2.take 2) (.inl ⟨mk 2 "a" 49 "a", [mk 3 "a"], rfl, rfl, by decide⟩)).1 (mk 0 "a") ⟨[], [mk 1 "b"], rfl, by decide +kernel, by decide +kernel⟩)
/-- The name of the link is not looked at; the first member instead of the last; a hard link finds what comes after it; the link itself. -/
theorem target_wrong : ¬TargetLaw Inside (fun W n t => linkTarget W n { t with ti := { t.ti with name := t.ti.name.filter (· ≠ 47) } }) ∧
    ¬TargetLaw Inside (fun W n t => do let l ← getmembers W n; match l.find? (fun m => m.ti.name = t.ti.linkname) with | some m => return m | none => linkTarget W n t) ∧
    ¬TargetLaw Inside (fun W n t => do match ← getOne W n t.ti.linkname none true with | some m => return m | none => linkTarget W n t) ∧
    ¬TargetLaw Inside (fun _ _ t => return t) :=
  ⟨fun h => absurd (sym_at h in_dl) (by decide +kernel), fun h => absurd (sym_at h in_dl) (by decide +kernel), fun h => absurd (hard_at h) (by decide +kernel), fun h => absurd (hard_at h) (by decide +kernel)⟩
/-- The link `/l` to `a`, in an archive that has `/a`: the code looks for `//a`, which is another place for `normpath`, and raises KeyError. -/
theorem targetEvery_refuted : ¬TargetEvery := by
  intro h
  have := ((h _ _ V 9 (mk 1 "/l" 50 "a") _ _ [mk 0 "/a", mk 1 "/l" 50 "a"] (arch_get _)).1 (by decide) (by decide)).1 (mk 0 "/a") ⟨[], [mk 1 "/l" 50 "a"], rfl, by decide +kernel, by decide +kernel⟩
  exact absurd (congrArg Prod.fst this) (by decide +kernel)
end

/-! ### zipfile -/
section
open PyLean.TextLibs.Zf PyLean.TextLibs.Zm
def fw : FromW Nat T Nat := ⟨fun _ => false, pure, fun p => pure (if p = cs "d" then 0o40755 else 0o100644, 5, 7), fun _ => pure [2020, 1, 2, 3, 4, 6, 0, 0, 0], id, pure, pure⟩
/-- The name of the entry for `p` -/
def nameAt (f : Maker) (p : T) (a : Option T) : Py T := ((f posix (realNames fw) p a true 0).1).map (·.name)
theorem entry_at {f : Maker} (h : EntryLaw f) (p : T) (a : Option T) : nameAt f p a = match entryName (a.getD p) (isDirMode (if p = cs "d" then 0o40755 else 0o100644)) with | some n => .ok (n.takeWhile (· ≠ 0)) | none => .error (.indexError "string index out of range") := by
  have := h _ _ _ fw p a true 0 0 0 _ 5 7 2020 [1, 2, 3, 4, 6, 0, 0, 0] rfl rfl rfl (by decide)
  unfold nameAt
  revert this
  show (match entryName (a.getD p) _ with | some n => _ | none => _) → _
  cases entryName (a.getD p) (isDirMode (if p = cs "d" then 0o40755 else 0o100644)) with
  | some n => rintro ⟨z, e, _, e2⟩; rw [e]; simp [Except.map, e2]
  | none => intro e; rw [e]; rfl
/-- No slash for a directory; the name without `normpath`; always the name of the file; `..` left out -/
theorem entry_wrong : ¬EntryLaw (fun o W p a s => do let z ← fromFile o W p a s; return { z with name := if z.name.getLast? = some 47 then z.name.dropLast else z.name }) ∧
    ¬EntryLaw (fun o W p a s => fromFile o { W with normpath := pure } p a s) ∧ ¬EntryLaw (fun o W p _ s => fromFile o W p none s) ∧
    ¬EntryLaw (fun o W p a s => do let z ← fromFile o W p a s; return { z with name := joinWith 47 (nameParts z.name) ++ if z.name.getLast? = some 47 then [47] else [] }) :=
  ⟨fun h => absurd (entry_at h (cs "d") none) (by decide +kernel), fun h => absurd (entry_at h (cs "x//y") none) (by decide +kernel), fun h => absurd (entry_at h (cs "x") (some (cs "y"))) (by decide +kernel),
    fun h => absurd (entry_at h (cs "../x") none) (by decide +kernel)⟩
def anyDisk (l : List T) : ZW Fl Nat T Nat := zw { dirs := l }
def one (n : T) (skip : Bool) : Zip := { (ao).1 with objs := [{ name := n }], skipBad := skip }
theorem yes_at (l : List T) (q : T) (h : l.contains q = true) {n : String} {s : Fl} : lt n q (yes (l.contains q)) [] s = (.ok true, s.1, s.2 ++ [(n, q)]) := by rw [h]; rfl
theorem extract_at {f : Extractor} (h : ExtractLaw f) (n t : T) (dir : n.getLast? = some 47) (q d : T) (e1 : rooted (rootOf t) (normParts t ++ nameParts n) = q) (e2 : dirOf q = d) : (f (realOs (anyDisk [q, d])) 9 (.info 0) t .none_ (one n false, fl [])).1 = .ok (some q) := by
  have a := ((h _ _ _ _ (anyDisk [q, d]) 9 0 t .none_ (one n false) (fl [])).2.2 (by simp [one]) (.inr (by simpa [one] using dir))).2 (by simpa [one] using dir)
  have : (one n false).objs.getD 0 {} = { name := n } := rfl
  rw [this] at a; dsimp only at a; rw [e1, e2] at a
  refine congrArg Prod.fst (a (if d = [] then fl [] else ((fl []).1, (fl []).2 ++ [("exists", d)])) _ ?_ (yes_at _ q (by simp)))
  split
  · rfl
  · exact yes_at [q, d] d (by simp)
/-- The two answers for the law in this world: a name with a root or `..` when they are to be left out, and a directory -/
theorem extract_none {f : Extractor} (h : ExtractLaw f) (n t : T) (c : n.head? = some 47 ∨ dots ∈ Zm.splitAt 47 n) : (f (realOs (anyDisk [])) 9 (.info 0) t .none_ (one n true, fl [])).1 = .ok none :=
  congrArg Prod.fst ((h _ _ _ _ (anyDisk []) 9 0 t .none_ (one n true) (fl [])).1 ⟨rfl, c⟩)
theorem extract_empty {f : Extractor} (h : ExtractLaw f) (n t : T) (c : nameParts n = []) (d : n.getLast? ≠ some 47) : (f (realOs (anyDisk [])) 9 (.info 0) t .none_ (one n false, fl [])).1 = .error (.valueError "Empty filename.") :=
  congrArg Prod.fst ((h _ _ _ _ (anyDisk []) 9 0 t .none_ (one n false) (fl [])).2.1 (by simp [one]) c d)
/-- The name of the archive as it is; `..` only left out where it should give None; the directory without the entry; an empty name taken for the directory. -/
theorem extract_wrong : ¬ExtractLaw (fun W n m t p => do let r ← extractMember W n m t p; let z ← self_; return r.map fun _ => W.paths.join t (z.objs.getD 0 {}).name) ∧
    ¬ExtractLaw (fun W n m t p => do Wv.set_ fun z => { z with skipBad := false }; extractMember W n m t p) ∧
    ¬ExtractLaw (fun W n m t p => do let _ ← extractMember W n m t p; return some t) ∧
    ¬ExtractLaw (fun W n m t p => tryX (extractMember W n m t p) fun _ => some (pure (some t))) :=
  ⟨fun h => absurd (extract_at h (cs "a//b/") (cs "t") rfl (cs "t/a/b") (cs "t/a") (by decide +kernel) (by decide +kernel)) (by decide +kernel), fun h => absurd (extract_none h (cs "../a/") (cs "t") (by decide +kernel)) (by decide +kernel),
    fun h => absurd (extract_at h (cs "a//b/") (cs "t") rfl (cs "t/a/b") (cs "t/a") (by decide +kernel) (by decide +kernel)) (by decide +kernel), fun h => absurd (extract_empty h (cs ".") (cs "t") (by decide +kernel) (by decide)) (by decide +kernel)⟩
end

/-! ### mailbox -/
section
open PyLean.TextLibs.Mb
def tr : Tree := fun p => if p = cs "p" then some [cs ".a", cs "b", cs ".", cs ".c", cs ".f", cs "cur"] else if p = cs "p/.a" ∨ p = cs "p/.c" ∨ p = cs "p/b" ∨ p = cs "p/cur" ∨ p = cs "p/." then some [] else none
theorem md_at {f : Lister} (h : MaildirFolders f) : (f (onTree Md.mw tr) (Md.m2, Md.w0)).1 = .ok [cs "a", cs "c"] := by
  have a := h _ _ Md.mw tr Md.m2 Md.w0
  have b := foldersReal_proven.1 _ _ Md.mw tr Md.m2 Md.w0
  rw [show tr Md.m2.path = some [cs ".a", cs "b", cs ".", cs ".c", cs ".f", cs "cur"] from by decide +kernel] at a b
  obtain ⟨r, a1, a2⟩ := a; obtain ⟨q, b1, b2⟩ := b
  refine (congrArg Prod.fst a1).trans ?_
  rw [folders_one (fun x y e => by simpa using e) (by decide +kernel) a2 b2]
  have : (Md.listFolders (onTree Md.mw tr) (Md.m2, Md.w0)).1 = .ok [cs "a", cs "c"] := by decide +kernel
  rwa [b1] at this
theorem mh_at {f : HLister} (h : MhFolders f) : (f { Mh.hw with toMdW := onTree Mh.hw.toMdW tr } (Mh.h0, Mh.w0)).1 = .ok [cs ".a", cs "b", cs ".", cs ".c", cs "cur"] := by
  have a := h _ _ Mh.hw tr Mh.h0 Mh.w0
  have b := foldersReal_proven.2 _ _ Mh.hw tr Mh.h0 Mh.w0
  rw [show tr Mh.h0.path = some [cs ".a", cs "b", cs ".", cs ".c", cs ".f", cs "cur"] from by decide +kernel] at a b
  obtain ⟨r, a1, a2⟩ := a; obtain ⟨q, b1, b2⟩ := b
  refine (congrArg Prod.fst a1).trans ?_
  rw [folders_one (fun x y e => e) (by decide +kernel) a2 b2]
  have : (Mh.listFolders { Mh.hw with toMdW := onTree Mh.hw.toMdW tr } (Mh.h0, Mh.w0)).1 = .ok [cs ".a", cs "b", cs ".", cs ".c", cs "cur"] := by decide +kernel
  rwa [b1] at this
/-- With the dot; also what is no directory; the last one missing -/
theorem md_wrong : ¬MaildirFolders (fun W => do return (← Md.listFolders W).map (46 :: ·)) ∧ ¬MaildirFolders (fun W => Md.listFolders { W with isdir := fun _ => pure true }) ∧ ¬MaildirFolders (fun W => do return (← Md.listFolders W).dropLast) :=
  ⟨fun h => absurd (md_at h) (by decide +kernel), fun h => absurd (md_at h) (by decide +kernel), fun h => absurd (md_at h) (by decide +kernel)⟩
/-- Without the hidden ones; also what is no directory; in the other order -/
theorem mh_wrong : ¬MhFolders (fun W => do return (← Mh.listFolders W).filter (fun x => decide (x.head? ≠ some 46))) ∧ ¬MhFolders (fun W => Mh.listFolders { W with isdir := fun _ => pure true }) ∧ ¬MhFolders (fun W => do return (← Mh.listFolders W).reverse) :=
  ⟨fun h => absurd (mh_at h) (by decide +kernel), fun h => absurd (mh_at h) (by decide +kernel), fun h => absurd (mh_at h) (by decide +kernel)⟩

open PyLean.TextLibs.Mb.Law in
section
abbrev LW : SfW Mem (Nat × T) := babW {} X0 id
def lb : Sf (Nat × T) := { bs0 with toc := some [], labels := [(.n 0, [.s (cs "foo"), .s (cs "unseen")]), (.n 1, [.s (cs "foo"), .s (cs "bar")])] }
theorem labels_at {f : Labeler} (h : LabelsLaw f) : ∃ l, (f LW (raise .modelFuel) (lb, bu [])).1 = .ok l ∧ l.Nodup ∧ .s (cs "foo") ∈ l ∧ .s (cs "bar") ∈ l ∧ .s (cs "unseen") ∉ l := by
  obtain ⟨l, h1, h2, h3⟩ := h _ _ LW (raise .modelFuel) lb (bu []) (fun l => List.Perm.refl l) (by decide)
  exact ⟨l, congrArg Prod.fst h1, h2, (h3 _).2 (by decide +kernel), (h3 _).2 (by decide +kernel), fun m => absurd ((h3 _).1 m) (by decide +kernel)⟩
/-- With the special ones; one label twice; only the labels of the first message -/
theorem labels_wrong : ¬LabelsLaw (fun W gen => do let _ ← lookup W gen .none_; return W.order ((← self_).labels.flatMap (·.2)).eraseDups) ∧ ¬LabelsLaw (fun W gen => do let _ ← lookup W gen .none_; return ((← self_).labels.flatMap (·.2)).filter (· ∉ special)) ∧
    ¬LabelsLaw (fun W gen => do let _ ← lookup W gen .none_; return W.order ((((← self_).labels.take 1).flatMap (·.2)).eraseDups.filter (· ∉ special))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> obtain ⟨l, h1, h2, h3, h4, h5⟩ := labels_at h
  · have : l = [.s (cs "foo"), .s (cs "unseen"), .s (cs "bar")] := by have q := h1.symm.trans (by decide +kernel : _ = (Except.ok [.s (cs "foo"), .s (cs "unseen"), .s (cs "bar")] : Py (List Item))); exact Except.ok.inj q
    subst this; exact absurd h5 (by decide +kernel)
  · have : l = [.s (cs "foo"), .s (cs "foo"), .s (cs "bar")] := by have q := h1.symm.trans (by decide +kernel : _ = (Except.ok [.s (cs "foo"), .s (cs "foo"), .s (cs "bar")] : Py (List Item))); exact Except.ok.inj q
    subst this; exact absurd h2 (by decide +kernel)
  · have : l = [.s (cs "foo")] := by have q := h1.symm.trans (by decide +kernel : _ = (Except.ok [.s (cs "foo")] : Py (List Item))); exact Except.ok.inj q
    subst this; exact absurd h4 (by decide +kernel)
def lh : Sf (Nat × T) := { bs0 with toc := some [], labels := [(.n 0, [.s (cs "foo"), .s (cs "unseen")])] }
def encA (t : T) : B := t
theorem header_at {f : PreHook} (h : HeaderLaw f) : (fun r : Py Unit × Sf (Nat × T) × Mem => (r.1, r.2.2.files 0)) (f {} X0 id (raise .modelFuel) (0, P) (lh, bu [])) = (.ok (), cs "BABYL OPTIONS:\nVersion: 5\nLabels:foo\n" ++ [31]) := by
  obtain ⟨l, y, h1, h2, h3, h4, _⟩ := h {} X0 id (raise .modelFuel) lh (bu []) 0 P encA (.inl rfl) (fun l => List.Perm.refl l) (by decide) rfl (by
    intro q m x mx; simp [lh] at m; subst m; simp at mx; rcases mx with rfl | rfl <;> exact ⟨_, rfl, by decide +kernel⟩)
  have : l = [cs "foo"] := by
    have m : cs "foo" ∈ l := (h2 _).2 (by decide +kernel)
    have o : ∀ t ∈ l, t = cs "foo" := fun t m => by
      obtain ⟨⟨q, a, b⟩, c⟩ := (h2 t).1 m
      simp [lh] at a; subst a; simp at b; rcases b with rfl | rfl; rfl; exact absurd c (by decide +kernel)
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at m
    · rw [o a (by simp)]
    · rw [o a (by simp), o b (by simp)] at h1; simp at h1
  subst this; subst h3; exact (congrArg (fun r : Py Unit × Sf (Nat × T) × Mem => (r.1, r.2.2.files 0)) h4).trans (by decide +kernel)
/-- Without ^_; the labels without a line end; the special ones too; a space behind the colon -/
theorem header_wrong : ¬HeaderLaw (fun E X o gen f => do babPre (babW E X o) gen f; low fun u => (.ok (), { u with files := fun n => (u.files n).dropLast })) ∧
    ¬HeaderLaw (fun E X o gen f => babPre { babW E X o with linesep := [13, 10] } gen f) ∧
    ¬HeaderLaw (fun E X o gen f => babPre { babW E X o with order := fun l => l ++ [.s (cs "unseen")] } gen f) ∧
    ¬HeaderLaw (fun E X o gen f => low ((memW E X).write f (cs "BABYL OPTIONS:" ++ E.ls ++ cs "Version: 5" ++ E.ls ++ cs "Labels:" ++ E.ls ++ [31]))) :=
  ⟨fun h => absurd (header_at h) (by decide +kernel), fun h => absurd (header_at h) (by decide +kernel), fun h => absurd (header_at h) (by decide +kernel), fun h => absurd (header_at h) (by decide +kernel)⟩
end
end
end PyLean.TextLibs.Rt
