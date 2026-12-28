import PyLean.TextLibs.Mb.BabylKeep

/-! Wrong functions for the laws of `Babyl` on real bytes, and what is not true. -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Mb.Law

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)

def bs0 : Sf (Nat × T) := { path := P, factory := none, file := (0, P), toc := none, next := 0, pending := false, sync := false, locked := false, length := none }
def bu (b : B) : Mem := { files := fun _ => b, pos := fun _ => b.length, dir := fun _ => none, next := 1 }
/-- `add` gives back the bytes that it got, for any bytes; what `get_bytes` of a mailbox says that has only this message -/
def back (b : B) : Py B :=
  let u := (babInstall (memW {} X0) 60 (.bytes b) (bs0, bu [])).2.2
  let c := u.files 0
  (babBytes (memW {} X0) (babToc (memW {} X0) 60) 60 (.n 0) (bs0, bu (cs "BABYL OPTIONS:\n" ++ tail [10] [c]))).1
/-- Each message of bytes is given back as it was. -/
def BabBack : Prop := ∀ b : B, b.length < 8 → (∀ l ∈ lines (b ++ [10]), l ≠ [31, 10] ∧ l ≠ [31, 12, 10]) → back b = .ok b
/-- Bytes without headers: "\na\n\nb\n" comes back as "\na\n\na\n\nb\n". -/
theorem babBack_refuted : ¬BabBack := fun h => absurd (h (cs "\na\n\nb\n") (by decide) (by decide)) (by decide +kernel)
abbrev Inst := (E : Env) → BoxW Mem Nat Nat → Nat → In → SM Mem (Nat × T) Ent
def inst0 : Inst := fun E X => babInstall (memW E X)
def toc0 : Toc1 := fun E X => babToc (memW E X)
theorem ok_b (b : B) (h : blank2 b = none ∨ (b.head? ≠ some 10 ∧ (lines b).all (· ≠ eooh ++ [10]) = true)) (g : (lines (b ++ [10])).all (fun l => l ≠ [31, 10] ∧ l ≠ [31, 12, 10]) = true) : OkB b := by
  refine ⟨fun k e => ?_, fun l m => by simpa using (List.all_eq_true.1 g l m)⟩
  rcases h with h | ⟨h1, h2⟩
  · rw [h] at e; cases e
  · refine ⟨h1, fun l m => ?_⟩
    obtain ⟨x, x1, _⟩ := blank_split _ (Nat.le_refl _) e h1
    have : l ∈ lines b := by rw [← List.take_append_drop (k + 2) b, Whole.app (.inr ⟨_, x1⟩)]; exact List.mem_append_left _ m
    simpa using List.all_eq_true.1 h2 l this
/-- What the law says of one message written at the end of an empty file -/
theorem inst_at {f : Inst} {t : Toc1} (H : BabylReadLaw f t) (b : B) : (match f {} X0 60 (.bytes b) (bs0, bu []) with | (.ok e, _, u) => (e.1, u.files 0) == (0, btext [10] b) | _ => false) = true := by
  have := (H {} X0 0 P 60 bs0 (bu []) (.inl rfl) rfl).1 (.bytes b) b rfl (.inl rfl)
  rw [this]; simp [bu, upd]
/-- What it says of a file with two messages -/
theorem toc_at {f : Inst} {t : Toc1} (H : BabylReadLaw f t) (l : List B) (ho : ∀ b ∈ l, OkB b) (hn : (cs "x\n" ++ tail [10] (l.map (btext [10]))).length + 1 < 100) :
    ∃ s' u', t {} X0 100 (bs0, bu (cs "x\n" ++ tail [10] (l.map (btext [10])))) = (.ok (), s', u') ∧ BabShows {} X0 100 (s', u') l := by
  obtain ⟨s', u', a, _, b⟩ := (H {} X0 0 P 100 bs0 (bu (cs "x\n" ++ tail [10] (l.map (btext [10])))) (.inl rfl) rfl).2 (cs "x\n") l rfl ⟨.inr ⟨cs "x", rfl⟩, by decide⟩ ho hn
  exact ⟨s', u', a, b⟩
def seen (t : Toc1) (l : List B) : Bool :=
  let r := t {} X0 100 (bs0, bu (cs "x\n" ++ tail [10] (l.map (btext [10]))))
  let w := memW {} X0
  match r.1, sfKeys w (babToc w 100) r.2 with
  | .ok _, (.ok k, _) => k == (List.range l.length).map (fun k : Nat => Key.n (k : Int)) && r.2.1.labels == enumK (l.map fun _ => []) && (List.range l.length).all fun k => match (babBytes w (babToc w 100) 100 (.n k) r.2).1 with | .ok b => some b == l[k]? | _ => false
  | _, _ => false
theorem seen_at {f : Inst} {t : Toc1} (H : BabylReadLaw f t) (l : List B) (ho : ∀ b ∈ l, OkB b) (hn : (cs "x\n" ++ tail [10] (l.map (btext [10]))).length + 1 < 100) : seen t l = true := by
  obtain ⟨s', u', a, b1, b2, b3⟩ := toc_at H l ho hn
  unfold seen; dsimp only; rw [a]; dsimp only
  rcases e : sfKeys (memW {} X0) (babToc (memW {} X0) 100) (s', u') with ⟨_ | k, v⟩ <;> rw [e] at b1 <;> dsimp only at b1 ⊢
  · cases b1
  · cases b1
    have b2 : s'.labels = enumK (l.map fun _ => []) := b2
    simp only [b2, beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range]
    intro k hk; have := (b3 k l[k] (by simp [hk])).2.1; rw [this]; simp [hk]
def two : List B := [cs "A: b\n\nc", cs "d"]
theorem two_ok : ∀ b ∈ two, OkB b := by
  intro b m; simp only [two, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact ok_b _ (.inr (by decide)) (by decide)
  · exact ok_b _ (.inl (by decide)) (by decide)
def tocW (g : SfW Mem (Nat × T) → SfW Mem (Nat × T)) : Toc1 := fun E X => babToc (g (memW E X))
/-- `_install_message` leaves the first byte out; writes the bytes as `mbox` does, without labels and headers; gives a start one byte off. `_generate_toc` finds nothing; its stops are one byte too small; its starts are two bytes too small; the labels of the first message are missing. -/
theorem babylRead_wrong :
    (¬BabylReadLaw (fun E X n m => match m with | .bytes b => babInstall (memW E X) n (.bytes (b.drop 1)) | m => babInstall (memW E X) n m) toc0) ∧
    (¬BabylReadLaw (fun E X n m => do let a ← low ((memW E X).tell (← self_).file); low (dumpTo (memW E X) (← self_).file false n m false); return (a, ← low ((memW E X).tell (← self_).file))) toc0) ∧
    (¬BabylReadLaw (fun E X n m => do let r ← babInstall (memW E X) n m; return (r.1 + 1, r.2)) toc0) ∧
    (¬BabylReadLaw inst0 fun E X n => set_ fun s => { s with toc := some [] }) ∧
    (¬BabylReadLaw inst0 fun E X n => do babToc (memW E X) n; set_ fun s => { s with toc := s.toc.map (·.map fun e => (e.1, e.2.1, e.2.2 - 1)) }) ∧
    (¬BabylReadLaw inst0 fun E X n => do babToc (memW E X) n; set_ fun s => { s with toc := s.toc.map (·.map fun e => (e.1, e.2.1 - 2, e.2.2)) }) ∧
    ¬BabylReadLaw inst0 fun E X n => (do babToc (memW E X) n; set_ fun s => { s with labels := s.labels.drop 1 }) := by
  refine ⟨fun H => absurd (inst_at H (cs "ab")) (by decide +kernel), fun H => absurd (inst_at H (cs "ab")) (by decide +kernel), fun H => absurd (inst_at H (cs "ab")) (by decide +kernel),
    fun H => absurd (seen_at H two two_ok (by decide +kernel)) (by decide +kernel), fun H => absurd (seen_at H two two_ok (by decide +kernel)) (by decide +kernel), fun H => absurd (seen_at H two two_ok (by decide +kernel)) (by decide +kernel), fun H => absurd (seen_at H two two_ok (by decide +kernel)) (by decide +kernel)⟩

/-! ### Labels -/

def enc0 : Item → B | .s t => t | _ => []
abbrev Line := (E : Env) → BoxW Mem Nat Nat → Nat × T → Option (List Item) → M Mem Unit
def lab0 : List Item := [.s (cs "a b"), .s (cs "filed"), .s (cs "c")]
theorem lab_at {f : Line} {r : B → List Item} (H : LabelLaw f r) : (match f {} X0 (0, P) (some lab0) (bu []) with | (.ok _, u) => r (u.files 0) == [cs "filed", cs "a b", cs "c"].map bytesItem | _ => false) = true := by
  obtain ⟨b, e, h⟩ := H {} X0 0 P (bu []) lab0 enc0 (.inl rfl) rfl (by
    intro x m; simp only [lab0, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> exact ⟨⟨_, rfl, by decide⟩, by decide, by decide, by decide⟩)
  rw [e]; dsimp only; rw [show upd (bu []).files 0 ((bu []).files 0 ++ b) 0 = b by simp [bu, upd], h]; decide +kernel
/-- The special labels are not written; the line is cut at blanks too; the parts are not stripped; the first character is taken for a part of a label -/
theorem label_wrong :
    (¬LabelLaw (fun E X f l => babLine (memW E X) f (l.map (·.filter (· ∉ special)))) labelsOf) ∧
    (¬LabelLaw (fun E X => babLine (memW E X)) fun l => labelsOf (l.map fun c => if c = 32 then 44 else c)) ∧
    (¬LabelLaw (fun E X => babLine (memW E X)) fun l => ((commas (l.drop 1)).filter (· ≠ [])).map bytesItem) ∧
    ¬LabelLaw (fun E X => babLine (memW E X)) fun l => (((commas l).map strip).filter (· ≠ [])).map bytesItem :=
  ⟨fun H => absurd (lab_at H) (by decide +kernel), fun H => absurd (lab_at H) (by decide +kernel), fun H => absurd (lab_at H) (by decide +kernel), fun H => absurd (lab_at H) (by decide +kernel)⟩
/-- A mailbox that was read has labels that are bytes; the line that `_install_message` would write for them needs `encode`. -/
def LabelsAgain : Prop := ∀ (E : Env) (X : BoxW Mem Nat Nat) (l : B), ∃ u, babLine (memW E X) (0, P) (some (labelsOf l)) (bu []) = (.ok (), u)
theorem labelsAgain_refuted : ¬LabelsAgain := fun h => by
  obtain ⟨u, e⟩ := h {} X0 (cs "1,, a,\n")
  have : (match (babLine (memW {} X0) (0, P) (some (labelsOf (cs "1,, a,\n"))) (bu [])).1 with | .ok _ => true | .error _ => false) = true := by rw [e]
  exact absurd this (by decide +kernel)
end PyLean.TextLibs.Mb.Law

namespace PyLean.TextLibs.Mb.Law
open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B)
open PyLean.TextLibs.Taf (catch_)
/-- What `_dump_message` with mangling makes of the lines of bytes -/
def MangleLaw (f : B → B) : Prop := ∀ b : B, lines (f b) = match lines b with | [] => [] | l :: r => l :: r.map quote
theorem mangle_law : MangleLaw mangle := mangle_lines
/-- Bytes as they are; the first line quoted too; lines with "From" and no blank quoted too -/
theorem mangleLaw_wrong : (¬MangleLaw fun b => b) ∧ (¬MangleLaw fun b => quote (mangle b)) ∧ ¬MangleLaw fun b => ((lines b).map fun l => if (cs "From").isPrefixOf l = true then 62 :: l else l).flatten :=
  ⟨fun H => absurd (H (cs "a\nFrom b")) (by decide +kernel), fun H => absurd (H (cs "From b")) (by decide +kernel), fun H => absurd (H (cs "a\nFromb")) (by decide +kernel)⟩
def bytesOf : In → B | .bytes b => b | _ => []
/-- What a dict of bytes does with a call -/
def stepB : Op → Dict × Nat → Py Unit × Dict × Nat
  | .add m, (l, nx) => (.ok (), l ++ [(nx, bytesOf m)], nx + 1)
  | .set k m, (l, nx) => if (l.find? fun x => x.1 = k).isSome = true then (.ok (), l.map (fun x => if x.1 = k then (k, bytesOf m) else x), nx) else (.error (missing k), l, nx)
  | .remove k, (l, nx) => if (l.find? fun x => x.1 = k).isSome = true then (.ok (), l.filter (fun x => x.1 ≠ k), nx) else (.error (missing k), l, nx)
  | .discard k, (l, nx) => (.ok (), l.filter (fun x => x.1 ≠ k), nx)
  | .flush, d => (.ok (), d)
def callB (E : Env) (X : BoxW Mem Nat Nat) (n : Nat) (o : Op) : SM Mem (Nat × T) Unit :=
  let W := memW E X
  let H := babHooks W n
  match o with
  | .add m => do let _ ← babAdd W H m
  | .set k m => babSet W H (.n k) m
  | .remove k => babRemove W H.gen (.n k)
  | .discard k => catch_ (W.isA "KeyError") (babRemove W H.gen (.n k)) fun _ => return ()
  | .flush => sfFlush W H n
def FitB : Op → Prop | .add m | .set _ m => ∃ b, m = .bytes b ∧ OkB b | _ => True
/-- A new Babyl mailbox in an empty file, any calls with bytes that the law of `_install_message` allows, a flush, and a new mailbox for the file, which shows the bytes in their order. Only tested. -/
def BabKeep : Prop := ∀ (E : Env) (X : BoxW Mem Nat Nat) (p : T) (i n : Nat) (u : Mem) (ops : List Op),
  Sep E.ls → u.dir p = some i → i < u.next → u.dir (tmpName E p) = none → u.files i = [] → (∀ o ∈ ops, FitB o) →
  100 + (ops.map fun o => match o with | .add m | .set _ m => 6 * (bytesOf m).length + 100 | _ => 0).sum < n →
  let D := run stepB ops ([], 0)
  let R := run (callB E X n) ops ({ path := p, factory := none, file := (i, p), toc := none, next := 0, pending := false, sync := false, locked := false, length := none }, u)
  R.1 = D.1 ∧ ∃ s2 v2, callB E X n .flush R.2 = (.ok (), s2, v2) ∧ ∃ j, v2.dir p = some j ∧
    ∃ s3 v3, babToc (memW E X) n ({ s2 with file := (j, p), toc := none, labels := [] }, v2) = (.ok (), s3, v3) ∧ BabShows E X n (s3, v3) (D.2.1.map (·.2))
end PyLean.TextLibs.Mb.Law
