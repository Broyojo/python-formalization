import PyLean.CoreLibs.Syw.Model

/-! What the functions of Syw give (Python/sysmodule.c, CPython 3.15.2), the proof, that the laws leave one answer, and functions that they refuse -/

namespace PyLean.CoreLibs.Syw
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

structure Fns where
  pyWriteUnicode : ∀ {O A S : Type}, World O A S → O → Option O → St S → Int × St S
  pyWrite : ∀ {O A S : Type}, World O A S → List Nat → Option O → St S → Int × St S
  sysWrite : ∀ {O A S : Type}, World O A S → T → Stream → A → St S → Option (St S)
  writeStdout : ∀ {O A S : Type}, World O A S → A → St S → Option (St S)
  writeStderr : ∀ {O A S : Type}, World O A S → A → St S → Option (St S)
  sysFormat : ∀ {O A S : Type}, World O A S → T → Stream → A → St S → St S
  formatStdout : ∀ {O A S : Type}, World O A S → A → St S → St S
  formatStderr : ∀ {O A S : Type}, World O A S → A → St S → St S
def fns : Fns := ⟨fun W => pyWriteUnicode_ W, fun W => pyWrite_ W, fun W => sysWrite_ W, fun W => writeStdout_ W, fun W => writeStderr_ W, fun W => sysFormat_ W, fun W => formatStdout_ W, fun W => formatStderr_ W⟩

section
variable {O A S : Type} (W : World O A S)
/-- The file is the attribute of sys, and NULL when PySys_GetAttr() raises. -/
def Found (key : T) (x : S) (file : Option O) (y : S) : Prop := (∃ e, W.attr none key x = (.error e, y) ∧ file = none) ∨ ∃ f, W.attr none key x = (.ok f, y) ∧ file = some f
/-- The str u goes to file.write(); `bad` is how it goes on when this raises or there is no file. -/
def Sent (u : O) (file : Option O) (x : S) (bad good : S → Prop) : Prop :=
  (file = none → bad x) ∧ ∀ f, file = some f → (∀ e y, W.write none f u x = (.error e, y) → bad y) ∧ ∀ y, W.write none f u x = (.ok (), y) → good y
/-- These bytes go to the file as a str, or to the stream of C when there is no file, when they are no UTF-8 or when write() raises. -/
def Goes (b : List Nat) (fp : Stream) (file : Option O) (x z : S) : Prop :=
  (file = none → z = W.puts b fp x) ∧ ∀ f, file = some f → (∀ e y, W.str none b x = (.error e, y) → z = W.puts b fp y) ∧
    ∀ u y, W.str none b x = (.ok u, y) → Sent W u (some f) y (fun y => z = W.puts b fp y) fun y => z = y
/-- '... truncated' -/
def truncated : List Nat := [46, 46, 46, 32, 116, 114, 117, 110, 99, 97, 116, 101, 100]
end

structure Law (F : Fns) : Prop where
  pyWriteUnicode : ∀ {O A S : Type} (W : World O A S) u file s, let r := F.pyWriteUnicode W u file s
    (file = none → r = (-1, s)) ∧
    ∀ f, file = some f → (∀ e x, W.write s.exc f u s.out = (.error e, x) → r = (-1, ⟨some e, x⟩)) ∧ ∀ x, W.write s.exc f u s.out = (.ok (), x) → r = (0, ⟨s.exc, x⟩)
  pyWrite : ∀ {O A S : Type} (W : World O A S) b file s, let r := F.pyWrite W b file s
    (file = none → r = (-1, s)) ∧
    ∀ f, file = some f → (∀ e x, W.str s.exc b s.out = (.error e, x) → r = (-1, ⟨some e, x⟩)) ∧
      ∀ u x, W.str s.exc b s.out = (.ok u, x) → (∀ e y, W.write s.exc f u x = (.error e, y) → r = (-1, ⟨some e, y⟩)) ∧ ∀ y, W.write s.exc f u x = (.ok (), y) → r = (0, ⟨s.exc, y⟩)
  sysWrite : ∀ {O A S : Type} (W : World O A S) key fp a s, let r := F.sysWrite W key fp a s
    (W.printf a = none → r = none) ∧
    ∀ all, W.printf a = some all → ∀ file x, Found W key s.out file x → ∃ y z, Goes W ((all.take 1000).takeWhile (· ≠ 0)) fp file x y ∧
      (all.length ≤ 1000 → z = y) ∧ (1000 < all.length → Goes W truncated fp file y z) ∧ r = some ⟨s.exc, z⟩
  writeStdout : ∀ {O A S : Type} (W : World O A S) a s, F.writeStdout W a s = F.sysWrite W (cs "stdout") .stdout a s
  writeStderr : ∀ {O A S : Type} (W : World O A S) a s, F.writeStderr W a s = F.sysWrite W (cs "stderr") .stderr a s
  sysFormat : ∀ {O A S : Type} (W : World O A S) key fp a s, let r := F.sysFormat W key fp a s
    (∀ e x, W.format none a s.out = (.error e, x) → r = ⟨s.exc, x⟩) ∧
    ∀ u x, W.format none a s.out = (.ok u, x) → ∀ file y, Found W key x file y → Sent W u file y
      (fun y => (∀ e z, W.utf8 none u y = (.error e, z) → r = ⟨s.exc, z⟩) ∧ ∀ b z, W.utf8 none u y = (.ok b, z) → r = ⟨s.exc, W.puts (b.takeWhile (· ≠ 0)) fp z⟩) fun y => r = ⟨s.exc, y⟩
  formatStdout : ∀ {O A S : Type} (W : World O A S) a s, F.formatStdout W a s = F.sysFormat W (cs "stdout") .stdout a s
  formatStderr : ∀ {O A S : Type} (W : World O A S) a s, F.formatStderr W a s = F.sysFormat W (cs "stderr") .stderr a s

section
variable {O A S : Type} (W : World O A S)
/-- Where the text b goes, as it is written: the file, else the stream of C -/
def part (b : List Nat) (fp : Stream) (file : Option O) (x : S) : S := let r := pyWrite_ W b file ⟨none, x⟩; if r.1 ≠ 0 then W.puts b fp r.2.out else r.2.out
theorem part_ok (b : List Nat) (fp : Stream) (file : Option O) (x : S) : Goes W b fp file x (part W b fp file x) := by
  unfold Goes Sent part pyWrite_
  cases file with
  | none => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  | some f =>
    refine ⟨fun h => by (cases h), fun _ h => ?_⟩
    cases h; dsimp only
    rcases W.str none b x with ⟨e | u, y⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
    cases h
    refine ⟨fun h => by (cases h), fun _ h => ?_⟩
    cases h; unfold pyWriteUnicode_; dsimp only
    refine ⟨fun e z h => ?_, fun z h => ?_⟩ <;> simp only [h] <;> rfl
/-- After a success the exception is the one of before. -/
theorem pyWrite_keeps (b : List Nat) (file : Option O) (e : Option Err) (x : S) (h : (pyWrite_ W b file ⟨e, x⟩).1 = 0) : (pyWrite_ W b file ⟨e, x⟩).2.exc = e := by
  unfold pyWrite_ at h ⊢
  cases file with
  | none => rfl
  | some f =>
    dsimp only at h ⊢
    rcases q : W.str e b x with ⟨_ | u, y⟩
    · simp only [q] at h; exact absurd h (show ¬(-1 : Int) = 0 by decide)
    · simp only [q] at h ⊢; unfold pyWriteUnicode_ at h ⊢; dsimp only at h ⊢
      rcases q2 : W.write e f u y with ⟨_ | _, z⟩
      · simp only [q2] at h; exact absurd h (show ¬(-1 : Int) = 0 by decide)
      · simp only [q2]
/-- One text of sys_write(), where no exception is set, or there is no file: where it goes, and that no exception is set after it. -/
theorem part_eq (b : List Nat) (fp : Stream) (file : Option O) (e : Option Err) (x : S) (d : Option Err) (h : file = none ∨ e = none) :
    (if (pyWrite_ W b file ⟨e, x⟩).1 ≠ 0 then (⟨d, W.puts b fp (pyWrite_ W b file ⟨e, x⟩).2.out⟩ : St S) else (pyWrite_ W b file ⟨e, x⟩).2).out = part W b fp file x := by
  rcases h with rfl | rfl
  · rfl
  · unfold part; dsimp only; split <;> rfl
theorem part_exc (b : List Nat) (fp : Stream) (file : Option O) (e : Option Err) (x : S) (h : file = none ∨ e = none) :
    (if (pyWrite_ W b file ⟨e, x⟩).1 ≠ 0 then (⟨none, W.puts b fp (pyWrite_ W b file ⟨e, x⟩).2.out⟩ : St S) else (pyWrite_ W b file ⟨e, x⟩).2).exc = none := by
  rcases h with rfl | rfl
  · rfl
  · split
    · rfl
    · next n => exact pyWrite_keeps W b file none x (Decidable.not_not.1 n)
/-- sys_write() is one part, or two. -/
theorem sysWrite_eq (key : T) (fp : Stream) (a : A) (s : St S) (all : List Nat) (h : W.printf a = some all) (file : Option O) (x : S) (q : Found W key s.out file x) :
    sysWrite_ W key fp a s = some ⟨s.exc, if 1001 ≤ all.length then part W truncated fp file (part W ((all.take 1000).takeWhile (· ≠ 0)) fp file x) else part W ((all.take 1000).takeWhile (· ≠ 0)) fp file x⟩ := by
  have hf : ∃ e, file_ W key { s with exc := none } = (file, ⟨e, x⟩) ∧ (file = none ∨ e = none) := by
    unfold file_
    rcases q with ⟨e, q, rfl⟩ | ⟨f, q, rfl⟩
    · exact ⟨some e, by dsimp only; rw [q], .inl rfl⟩
    · exact ⟨none, by dsimp only; rw [q], .inr rfl⟩
  obtain ⟨e, hf, no⟩ := hf
  unfold sysWrite_
  rw [h]; dsimp only; rw [hf]; dsimp only
  have t : (cs "... truncated").map Char.toNat = truncated := by decide
  rw [t]
  unfold cstr
  congr 1
  have one := part_eq W ((all.take 1000).takeWhile (· ≠ 0)) fp file e x none no
  have clean := part_exc W ((all.take 1000).takeWhile (· ≠ 0)) fp file e x no
  generalize (if (pyWrite_ W ((all.take 1000).takeWhile (· ≠ 0)) file ⟨e, x⟩).1 ≠ 0 then (⟨none, W.puts ((all.take 1000).takeWhile (· ≠ 0)) fp (pyWrite_ W ((all.take 1000).takeWhile (· ≠ 0)) file ⟨e, x⟩).2.out⟩ : St S) else (pyWrite_ W ((all.take 1000).takeWhile (· ≠ 0)) file ⟨e, x⟩).2) = s2 at one clean
  obtain ⟨e2, x2⟩ := s2
  dsimp only at one clean
  subst one clean
  congr 1
  by_cases l : 1001 ≤ all.length
  · rw [if_pos l, if_pos l]; exact part_eq W truncated fp file none _ _ (.inr rfl)
  · rw [if_neg l, if_neg l]
theorem law : Law fns where
  pyWriteUnicode W u file s := by
    dsimp only [fns]; unfold pyWriteUnicode_
    cases file with
    | none => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    | some f =>
      refine ⟨fun h => by (cases h), fun _ h => ?_⟩
      cases h; dsimp only
      rcases W.write s.exc f u s.out with ⟨e | _, x⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ h => by cases h⟩
      · exact ⟨fun _ _ h => by (cases h), fun _ h => by cases h; rfl⟩
  pyWrite W b file s := by
    dsimp only [fns]; unfold pyWrite_
    cases file with
    | none => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    | some f =>
      refine ⟨fun h => by (cases h), fun _ h => ?_⟩
      cases h; dsimp only
      rcases W.str s.exc b s.out with ⟨e | u, x⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
      cases h; unfold pyWriteUnicode_; dsimp only
      rcases W.write s.exc f u x with ⟨e | _, y⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ h => by cases h⟩
      · exact ⟨fun _ _ h => by (cases h), fun _ h => by cases h; rfl⟩
  sysWrite W key fp a s := by
    dsimp only [fns]
    refine ⟨fun h => by unfold sysWrite_; rw [h], fun all h file x q => ?_⟩
    rw [sysWrite_eq W key fp a s all h file x q]
    by_cases l : 1001 ≤ all.length
    · rw [if_pos l]; exact ⟨_, _, part_ok .., fun n => by omega, fun _ => part_ok .., rfl⟩
    · rw [if_neg l]; exact ⟨_, _, part_ok .., fun _ => rfl, fun n => by omega, rfl⟩
  writeStdout _ _ _ := rfl
  writeStderr _ _ _ := rfl
  sysFormat W key fp a s := by
    dsimp only [fns]; unfold sysFormat_ file_
    rcases W.format none a s.out with ⟨e | u, x⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ _ h => by (cases h), fun _ _ h file y q => ?_⟩
    cases h; dsimp only
    unfold Sent
    rcases q with ⟨e, q, rfl⟩ | ⟨f, q, rfl⟩
    · refine ⟨fun _ => ?_, fun _ h => by cases h⟩
      rw [q]; unfold pyWriteUnicode_; dsimp only
      rcases W.utf8 none u y with ⟨e | b, z⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      · exact ⟨fun _ _ h => by (cases h), fun _ _ h => by cases h; rfl⟩
    · refine ⟨fun h => by (cases h), fun _ h => ?_⟩
      cases h; rw [q]; unfold pyWriteUnicode_; dsimp only
      refine ⟨fun e z h => ⟨fun _ _ g => ?_, fun _ _ g => ?_⟩, fun z h => ?_⟩
      · simp only [h]; simp only [g]; rfl
      · simp only [h]; simp only [g]; rfl
      · simp only [h]; rfl
  formatStdout _ _ _ := rfl
  formatStderr _ _ _ := rfl

/-! ### One answer -/
theorem goes_one {b : List Nat} {fp : Stream} {file : Option O} {x y z : S} (p : Goes W b fp file x y) (q : Goes W b fp file x z) : y = z := by
  cases file with
  | none => exact (p.1 rfl).trans (q.1 rfl).symm
  | some f =>
    have p := p.2 f rfl; have q := q.2 f rfl
    rcases h : W.str none b x with ⟨e | u, t⟩
    · exact (p.1 e t h).trans (q.1 e t h).symm
    have p := (p.2 u t h).2 f rfl; have q := (q.2 u t h).2 f rfl
    rcases h : W.write none f u t with ⟨e | _, v⟩
    · exact (p.1 e v h).trans (q.1 e v h).symm
    · exact (p.2 v h).trans (q.2 v h).symm
theorem found (key : T) (x : S) : ∃ file y, Found W key x file y := by
  rcases h : W.attr none key x with ⟨e | f, y⟩
  · exact ⟨none, y, .inl ⟨e, h, rfl⟩⟩
  · exact ⟨some f, y, .inr ⟨f, h, rfl⟩⟩
theorem pyWriteUnicode_det {F : Fns} (q : Law F) (u : O) (file : Option O) (s : St S) : F.pyWriteUnicode W u file s = pyWriteUnicode_ W u file s := by
  have a := q.pyWriteUnicode W u file s; have b := law.pyWriteUnicode W u file s
  cases file with
  | none => exact (a.1 rfl).trans (b.1 rfl).symm
  | some f =>
    have a := a.2 f rfl; have b := b.2 f rfl
    rcases h : W.write s.exc f u s.out with ⟨e | _, x⟩
    · exact (a.1 e x h).trans (b.1 e x h).symm
    · exact (a.2 x h).trans (b.2 x h).symm
theorem pyWrite_det {F : Fns} (q : Law F) (t : List Nat) (file : Option O) (s : St S) : F.pyWrite W t file s = pyWrite_ W t file s := by
  have a := q.pyWrite W t file s; have b := law.pyWrite W t file s
  cases file with
  | none => exact (a.1 rfl).trans (b.1 rfl).symm
  | some f =>
    have a := a.2 f rfl; have b := b.2 f rfl
    rcases h : W.str s.exc t s.out with ⟨e | u, x⟩
    · exact (a.1 e x h).trans (b.1 e x h).symm
    have a := a.2 u x h; have b := b.2 u x h
    rcases h : W.write s.exc f u x with ⟨e | _, y⟩
    · exact (a.1 e y h).trans (b.1 e y h).symm
    · exact (a.2 y h).trans (b.2 y h).symm
theorem sysWrite_det {F : Fns} (q : Law F) (key : T) (fp : Stream) (a : A) (s : St S) : F.sysWrite W key fp a s = sysWrite_ W key fp a s := by
  have p := q.sysWrite W key fp a s; have r := law.sysWrite W key fp a s
  cases h : W.printf a with
  | none => exact (p.1 h).trans (r.1 h).symm
  | some all =>
    obtain ⟨file, x, fd⟩ := found W key s.out
    obtain ⟨y, z, g, l, m, e⟩ := p.2 all h file x fd
    obtain ⟨y', z', g', l', m', e'⟩ := r.2 all h file x fd
    have hy := goes_one W g g'
    subst hy
    have hz : z = z' := by
      by_cases n : all.length ≤ 1000
      · exact (l n).trans (l' n).symm
      · exact goes_one W (m (by omega)) (m' (by omega))
    subst hz
    exact e.trans e'.symm
theorem sysFormat_det {F : Fns} (q : Law F) (key : T) (fp : Stream) (a : A) (s : St S) : F.sysFormat W key fp a s = sysFormat_ W key fp a s := by
  have p := q.sysFormat W key fp a s; have r := law.sysFormat W key fp a s
  rcases h : W.format none a s.out with ⟨e | u, x⟩
  · exact (p.1 e x h).trans (r.1 e x h).symm
  obtain ⟨file, y, fd⟩ := found W key x
  have p := p.2 u x h file y fd; have r := r.2 u x h file y fd
  have last : ∀ y, ((∀ e z, W.utf8 none u y = (.error e, z) → F.sysFormat W key fp a s = ⟨s.exc, z⟩) ∧ ∀ b z, W.utf8 none u y = (.ok b, z) → F.sysFormat W key fp a s = ⟨s.exc, W.puts (b.takeWhile (· ≠ 0)) fp z⟩) →
      ((∀ e z, W.utf8 none u y = (.error e, z) → sysFormat_ W key fp a s = ⟨s.exc, z⟩) ∧ ∀ b z, W.utf8 none u y = (.ok b, z) → sysFormat_ W key fp a s = ⟨s.exc, W.puts (b.takeWhile (· ≠ 0)) fp z⟩) → F.sysFormat W key fp a s = sysFormat_ W key fp a s := by
    intro y p r
    rcases h : W.utf8 none u y with ⟨e | b, z⟩
    · exact (p.1 e z h).trans (r.1 e z h).symm
    · exact (p.2 b z h).trans (r.2 b z h).symm
  cases file with
  | none => exact last y (p.1 rfl) (r.1 rfl)
  | some f =>
    have p := p.2 f rfl; have r := r.2 f rfl
    rcases h : W.write none f u y with ⟨e | _, z⟩
    · exact last z (p.1 e z h) (r.1 e z h)
    · exact (p.2 z h).trans (r.2 z h).symm
end

/-! ### Wrong functions. Objects are lists of bytes, a format is its text, and the state is what each call was told. The file [1] takes everything, [2] raises, [3] raises the first time, and a write() while an exception is set is a SystemError; sys.stderr is not there. 300 is a byte that is no UTF-8. -/
namespace Wrong
abbrev S0 := List (Nat × List Nat)
def W0 (file : List Nat) : World (List Nat) (List Nat) S0 where
  attr _ k x := (if k = cs "stdout" then .ok file else .error ("RuntimeError", []), x)
  write e f u x := (if e.isSome then .error ("SystemError", []) else if f = [2] ∨ f = [3] ∧ x = [] then .error ("OSError", []) else .ok (), x ++ [(1, u)])
  str _ b x := (if 300 ∈ b then .error ("UnicodeDecodeError", []) else .ok b, x)
  printf a := if a = [7] then none else some a
  format _ a x := (if a = [7] then .error ("ValueError", []) else .ok a, x ++ [(0, [])])
  utf8 _ u x := (if 300 ∈ u then .error ("UnicodeEncodeError", []) else .ok u, x)
  puts b fp x := x ++ [(if fp = .stdout then 2 else 3, b)]
def see (s : St S0) : Option Err × S0 := (s.exc, s.out)
def old : St S0 := ⟨some ("KeyError", []), []⟩
def long : List Nat := List.replicate 1001 97
theorem write_use : (writeStdout_ (W0 [1]) [104, 105] old).map see = some (some ("KeyError", []), [(1, [104, 105])]) := by decide +kernel

/-! A missing file is no failure; the exception of write() is dropped; the str is not handed on -/
theorem pyWriteUnicode_wrong1 : ¬Law { fns with pyWriteUnicode := fun W u f s => match f with | none => (0, s) | f => pyWriteUnicode_ W u f s } := fun q => absurd (congrArg (·.1) (pyWriteUnicode_det (W0 [1]) q [5] none old)) (by decide +kernel)
theorem pyWriteUnicode_wrong2 : ¬Law { fns with pyWriteUnicode := fun W u f s => ((pyWriteUnicode_ W u f s).1, { (pyWriteUnicode_ W u f s).2 with exc := s.exc }) } := fun q => absurd (congrArg (see ·.2) (pyWriteUnicode_det (W0 [1]) q [5] (some [2]) old)) (by decide +kernel)
theorem pyWriteUnicode_wrong3 : ¬Law { fns with pyWriteUnicode := fun W u f s => pyWriteUnicode_ W (f.getD u) f s } := fun q => absurd (congrArg (see ·.2) (pyWriteUnicode_det (W0 [1]) q [5] (some [1]) old)) (by decide +kernel)
theorem pyWrite_wrong1 : ¬Law { fns with pyWrite := fun W b f s => match f with | none => (0, s) | f => pyWrite_ W b f s } := fun q => absurd (congrArg (·.1) (pyWrite_det (W0 [1]) q [5] none old)) (by decide +kernel)
theorem pyWrite_wrong2 : ¬Law { fns with pyWrite := fun W b f s => if (pyWrite_ W b f s).1 = 0 then pyWrite_ W b f s else (-1, s) } := fun q => absurd (congrArg (see ·.2) (pyWrite_det (W0 [1]) q [300] (some [1]) old)) (by decide +kernel)
theorem pyWrite_wrong3 : ¬Law { fns with pyWrite := fun W b f s => pyWrite_ W (b.take 2) f s } := fun q => absurd (congrArg (see ·.2) (pyWrite_det (W0 [1]) q [5, 6, 7] (some [1]) old)) (by decide +kernel)
/-! 999 bytes; no mark behind a long text; the mark is not asked for the stream of C; the exception of before is lost; nothing goes to the stream of C; the other stream -/
theorem sysWrite_wrong1 : ¬Law { fns with sysWrite := fun W k p a s => sysWrite_ { W with printf := fun a => (W.printf a).map fun l => if l.length ≤ 1000 then l.take 999 else l } k p a s } := fun q => absurd (congrArg (Option.map see) (sysWrite_det (W0 [1]) q (cs "stdout") .stdout (long.take 1000) old)) (by decide +kernel)
theorem sysWrite_wrong2 : ¬Law { fns with sysWrite := fun W k p a s => sysWrite_ { W with printf := fun a => (W.printf a).map (·.take 1000) } k p a s } := fun q => absurd (congrArg (Option.map see) (sysWrite_det (W0 [1]) q (cs "stdout") .stdout long old)) (by decide +kernel)
theorem sysWrite_wrong3 : ¬Law { fns with sysWrite := fun W k p a s => (sysWrite_ W k p a s).map fun r => { r with exc := none } } := fun q => absurd (congrArg (Option.map see) (sysWrite_det (W0 [1]) q (cs "stdout") .stdout [5] old)) (by decide +kernel)
theorem sysWrite_wrong4 : ¬Law { fns with sysWrite := fun W k p a s => sysWrite_ { W with puts := fun _ _ x => x } k p a s } := fun q => absurd (congrArg (Option.map see) (sysWrite_det (W0 [2]) q (cs "stdout") .stdout [5] old)) (by decide +kernel)
/-- sys_write() without _PyErr_Clear() (:4654) -/
def uncleared_ {O A S : Type} (W : World O A S) (key : T) (fp : Stream) (a : A) (s : St S) : Option (St S) := match W.printf a with
  | none => none
  | some all =>
    let buffer := cstr (all.take 1000)
    let (file, s1) := file_ W key { s with exc := none }
    let r := pyWrite_ W buffer file s1
    let s2 := if r.1 ≠ 0 then { r.2 with out := W.puts buffer fp r.2.out } else r.2
    let s3 := if all.length ≥ 1001 then let r := pyWrite_ W truncated file s2; if r.1 ≠ 0 then { r.2 with out := W.puts truncated fp r.2.out } else r.2 else s2
    some { s3 with exc := s.exc }
/-- The first write() raises and the second one does not: '... truncated' goes to the file only. -/
theorem write_use2 : (writeStdout_ (W0 [3]) long old).map (fun s => s.out.map fun p => (p.1, p.2.length)) = some [(1, 1000), (2, 1000), (1, 13)] := by decide +kernel
theorem sysWrite_wrong5 : ¬Law { fns with sysWrite := fun W => uncleared_ W } := fun q => absurd (congrArg (Option.map see) (sysWrite_det (W0 [3]) q (cs "stdout") .stdout long old)) (by decide +kernel)
theorem writeStdout_wrong1 : ¬Law { fns with writeStdout := fun W => writeStderr_ W } := fun q => absurd (congrArg (Option.map see) (q.writeStdout (W0 [1]) [5] old)) (by decide +kernel)
theorem writeStdout_wrong2 : ¬Law { fns with writeStdout := fun W => sysWrite_ W (cs "stdout") .stderr } := fun q => absurd (congrArg (Option.map see) (q.writeStdout (W0 [2]) [5] old)) (by decide +kernel)
theorem writeStdout_wrong3 : ¬Law { fns with writeStdout := fun _ _ s => some s } := fun q => absurd (congrArg (Option.map see) (q.writeStdout (W0 [1]) [5] old)) (by decide +kernel)
theorem writeStderr_wrong1 : ¬Law { fns with writeStderr := fun W => writeStdout_ W } := fun q => absurd (congrArg (Option.map see) (q.writeStderr (W0 [1]) [5] old)) (by decide +kernel)
theorem writeStderr_wrong2 : ¬Law { fns with writeStderr := fun W => sysWrite_ W (cs "stderr") .stdout } := fun q => absurd (congrArg (Option.map see) (q.writeStderr (W0 [1]) [5] old)) (by decide +kernel)
theorem writeStderr_wrong3 : ¬Law { fns with writeStderr := fun _ _ s => some s } := fun q => absurd (congrArg (Option.map see) (q.writeStderr (W0 [1]) [5] old)) (by decide +kernel)
/-! The exception of the format comes out; the text is cut like that of sys_write(); nothing goes to the stream of C -/
theorem sysFormat_wrong1 : ¬Law { fns with sysFormat := fun W k p a s => match W.format none a s.out with | (.error e, x) => ⟨some e, x⟩ | _ => sysFormat_ W k p a s } := fun q => absurd (congrArg see (sysFormat_det (W0 [1]) q (cs "stdout") .stdout [7] old)) (by decide +kernel)
theorem sysFormat_wrong2 : ¬Law { fns with sysFormat := fun W k p a s => sysFormat_ { W with puts := fun b => W.puts (b.take 1000) } k p a s } := fun q => absurd (congrArg see (sysFormat_det (W0 [2]) q (cs "stdout") .stdout long old)) (by decide +kernel)
theorem sysFormat_wrong3 : ¬Law { fns with sysFormat := fun W k p a s => sysFormat_ { W with puts := fun _ _ x => x } k p a s } := fun q => absurd (congrArg see (sysFormat_det (W0 [2]) q (cs "stdout") .stdout [5] old)) (by decide +kernel)
theorem formatStdout_wrong1 : ¬Law { fns with formatStdout := fun W => formatStderr_ W } := fun q => absurd (congrArg see (q.formatStdout (W0 [1]) [5] old)) (by decide +kernel)
theorem formatStdout_wrong2 : ¬Law { fns with formatStdout := fun W => sysFormat_ W (cs "stdout") .stderr } := fun q => absurd (congrArg see (q.formatStdout (W0 [2]) [5] old)) (by decide +kernel)
theorem formatStdout_wrong3 : ¬Law { fns with formatStdout := fun _ _ s => s } := fun q => absurd (congrArg see (q.formatStdout (W0 [1]) [5] old)) (by decide +kernel)
theorem formatStderr_wrong1 : ¬Law { fns with formatStderr := fun W => formatStdout_ W } := fun q => absurd (congrArg see (q.formatStderr (W0 [1]) [5] old)) (by decide +kernel)
theorem formatStderr_wrong2 : ¬Law { fns with formatStderr := fun W => sysFormat_ W (cs "stderr") .stdout } := fun q => absurd (congrArg see (q.formatStderr (W0 [1]) [5] old)) (by decide +kernel)
theorem formatStderr_wrong3 : ¬Law { fns with formatStderr := fun _ _ s => s } := fun q => absurd (congrArg see (q.formatStderr (W0 [1]) [5] old)) (by decide +kernel)
end Wrong
end PyLean.CoreLibs.Syw
