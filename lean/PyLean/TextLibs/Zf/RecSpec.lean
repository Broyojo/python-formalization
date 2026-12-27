import PyLean.TextLibs.Zf.Rec
import PyLean.TextLibs.Zf.ZipInfoSpec

/-! What the functions of Rec.lean do, step by step. `num d i k` is the number in the `k` bytes from the place `i`, the lowest first. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle num)

section
variable {U : Type}

/-- The fields of a record of 22 bytes, at their places in the format -/
def EndOfSpec (f : B → B → Int → End) : Prop := ∀ d c l, f d c l = ⟨d.take 4, num d 4 2, num d 6 2, num d 8 2, num d 10 2, num d 12 4, num d 16 4, num d 20 2, c, l⟩
theorem endOf_proven : EndOfSpec endOf := by intro d c l; simp [endOf, fmtEnd, unpack, F.size, num, List.drop_drop]
theorem loc64_fields (d : B) : unpack fmtLoc64 (d.drop 4) = [num d 4 4, num d 8 8, num d 16 4] := by simp [fmtLoc64, unpack, F.size, num, List.drop_drop]
theorem end64_fields (d : B) : unpack fmtEnd64 (d.drop 4) = [num d 4 8, num d 12 2, num d 14 2, num d 16 4, num d 20 4, num d 24 8, num d 32 8, num d 40 8, num d 48 8] := by simp [fmtEnd64, unpack, F.size, num, List.drop_drop]

/-- What follows when the 56 bytes `d` are read, that lie `x` bytes before the place where they are if nothing is between them and the locator -/
def End64Tail (R : Res U End) (e : End) (reloff offset x : Int) (d : B) (u : U) : Prop :=
  if d.take 4 ≠ [80, 75, 6, 6] then Err R no64 u
  else if (num d 48 8 : Int) + num d 40 8 ≠ reloff ∨ (num d 4 8 : Int) + 12 ≠ 56 + x then Err R bad64 u
  else Ret R { e with sig := d.take 4, disk := num d 16 4, start := num d 20 4, here := num d 24 8, total := num d 32 8, size := num d 40 8, offset := num d 48 8, loc := offset - x } u
def End64Steps (W : Fp U) : Int × End → U → Res U End → Prop := fun a u R =>
  let e := a.2
  if a.1 - 20 < 0 then Ret R e u else
  Then (W.seek (a.1 - 20) none u) R fun _ u => Then (W.read 20 u) R fun d u => if (d.length : Int) ≠ 20 then Err R ioErr u else
  if d.take 4 ≠ [80, 75, 6, 7] then Ret R e u else
  if num d 4 4 ≠ 0 ∨ num d 16 4 > 1 then Err R noDisks u else
  let reloff : Int := num d 8 8; let offset := a.1 - 76
  if reloff > offset then Err R badLoc u else
  Then (W.seek reloff none u) R fun _ u => Then (W.read 56 u) R fun d u => if (d.length : Int) ≠ 56 then Err R ioErr u else
  if d.take 4 ≠ [80, 75, 6, 6] ∧ reloff ≠ offset then
    Then (W.seek offset none u) R fun _ u => Then (W.read 56 u) R fun d u => if (d.length : Int) ≠ 56 then Err R ioErr u else End64Tail R e reloff offset 0 d u
  else End64Tail R e reloff offset (offset - reloff) d u
theorem then_readFull {β : Type} (W : Fp U) (n : Int) (u : U) (R : Res U β) (k : B → U → Prop) : Then (readFull W n u) R k ↔ Then (W.read n u) R fun d u => if (d.length : Int) ≠ n then Err R ioErr u else k d u := by
  unfold readFull; ways []
theorem not_starts (d : B) (p : B) : (startsWith d p = false) ↔ d.take p.length ≠ p := by simp [startsWith]
theorem end64_only (W : Fp U) : Only (End64Steps W) fun a => endRec64 W a.1 a.2 := by
  intro a u R
  rw [then_run]
  simp only [endRec64, End64Steps, End64Tail, loc64_fields, end64_fields, List.getD_cons_zero, List.getD_cons_succ, not_starts, sigLoc64, sigEnd64, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, show a.1 - 20 - 56 = a.1 - 76 from by omega]
  ways [then_readFull]
/-- `rfind`: the last place where the bytes are, or none if they are nowhere -/
def LastAt (sig d : B) (i : Nat) : Prop := (d.drop i).take sig.length = sig ∧ ∀ j, i < j → (d.drop j).take sig.length ≠ sig
def RfindSpec (f : B → B → Option Nat) : Prop := ∀ sig d, sig ≠ [] → (∀ i, f sig d = some i ↔ LastAt sig d i) ∧ (f sig d = none ↔ ∀ i, (d.drop i).take sig.length ≠ sig)
theorem rfind_go (sig : B) (hs : sig ≠ []) : ∀ (d : B) (k : Nat), (∀ i, rfindAt sig k d = some i ↔ ∃ j, i = k + j ∧ LastAt sig d j) ∧ (rfindAt sig k d = none ↔ ∀ i, (d.drop i).take sig.length ≠ sig) := by
  intro d
  induction d with
  | nil =>
    intro k
    have h : ∀ i, (([] : B).drop i).take sig.length ≠ sig := fun i h => hs (by simpa using h.symm)
    have h0 : startsWith [] sig = false := (not_starts _ _).2 (h 0)
    simp only [rfindAt, h0, Bool.false_eq_true, if_false, reduceCtorEq, false_iff]
    exact ⟨fun i ⟨j, _, hj⟩ => h j hj.1, iff_of_true trivial h⟩
  | cons c r ih =>
    intro k
    have ih := ih (k + 1)
    rcases hr : rfindAt sig (k + 1) r with _ | m
    · have hn := ih.2.1 hr
      by_cases h : (c :: r).take sig.length = sig
      · have h0 : startsWith (c :: r) sig = true := by simp only [startsWith, h, decide_true]
        simp only [rfindAt, hr, h0, if_true, Option.some.injEq, reduceCtorEq, false_iff]
        refine ⟨fun i => ⟨fun e => ⟨0, e.symm, h, fun j hj => ?_⟩, fun ⟨j, e, hj⟩ => ?_⟩, fun hh => hh 0 h⟩
        · obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
          exact hn j
        · rcases j with _ | j
          · exact e.symm
          · exact absurd hj.1 (hn j)
      · have h0 : startsWith (c :: r) sig = false := (not_starts _ _).2 h
        simp only [rfindAt, hr, h0, Bool.false_eq_true, if_false, reduceCtorEq, false_iff]
        have ha : ∀ i, ((c :: r).drop i).take sig.length ≠ sig := fun i => by cases i with | zero => exact h | succ i => exact hn i
        exact ⟨fun i ⟨j, _, hj⟩ => ha j hj.1, iff_of_true trivial ha⟩
    · obtain ⟨j, hm, hj⟩ := (ih.1 m).1 hr
      have hL : LastAt sig (c :: r) (j + 1) := ⟨hj.1, fun i hi => by obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩; exact hj.2 i (by omega)⟩
      simp only [rfindAt, hr, Option.some.injEq, reduceCtorEq, false_iff]
      refine ⟨fun i => ⟨fun e => ⟨j + 1, by omega, hL⟩, fun ⟨l, e, hl⟩ => ?_⟩, fun hh => hh (j + 1) hL.1⟩
      have : l = j + 1 := by
        rcases Nat.lt_trichotomy l (j + 1) with h | h | h
        · exact absurd hL.1 (hl.2 _ h)
        · exact h
        · exact absurd hl.1 (hL.2 _ h)
      omega
theorem rfind_proven : RfindSpec fun sig d => rfindAt sig 0 d := fun sig d hs => ⟨fun i => by rw [(rfind_go sig hs d 0).1]; simp, (rfind_go sig hs d 0).2⟩

/-- The steps of `_EndRecData`. First the last 22 bytes are taken for a record without a comment; an OSError of the seek is None. Else the record is at the last signature in the last 65557 bytes, and the comment is what follows it, up to the length in the record. -/
def RecSteps (W : Fp U) : Unit → U → Res U (Option End) → Prop := fun _ u R =>
  Then (W.seek 0 (some 2) u) R fun _ u => Then (W.tell u) R fun size u =>
  Tries (W.seek (-22) (some 2) u) (fun _ u => Then (W.read 22 u) R fun d u =>
    if d.length = 22 ∧ d.take 4 = [80, 75, 5, 6] ∧ d.drop 20 = [0, 0] then Then (endRec64 W (size - 22) ⟨d.take 4, num d 4 2, num d 6 2, num d 8 2, num d 10 2, num d 12 4, num d 16 4, num d 20 2, [], size - 22⟩ u) R fun e u => Ret R (some e) u
    else let first := max (size - 65557) 0
      Then (W.seek first (some 0) u) R fun _ u => Then (W.read 65557 u) R fun d u => match rfindAt [80, 75, 5, 6] 0 d with
        | none => Ret R none u
        | some i => let r := (d.drop i).take 22
          if r.length ≠ 22 then Ret R none u
          else Then (endRec64 W (first + i) ⟨r.take 4, num r 4 2, num r 6 2, num r 8 2, num r 10 2, num r 12 4, num r 16 4, num r 20 2, (d.drop (i + 22)).take (num r 20 2), first + i⟩ u) R fun e u => Ret R (some e) u)
    fun e u => if W.isOS e = true then Ret R none u else Err R e u
theorem rec_only (W : Fp U) : Only (RecSteps W) fun _ => endRecData W := by
  intro a u R
  rw [then_run]
  simp only [endRecData, RecSteps, endOf_proven _ _ _, sigEnd]
  have e1 : ∀ size : Int, max (size - 65535 - 22) 0 = max (size - 65557) 0 := fun size => by omega
  ways [then_try, tries_bind, tries_pure, e1, Int.toNat_natCast, show (65535 : Int) + 22 = 65557 from rfl]
  refine then_congr fun _ u => then_congr fun size u => tries_congr (fun _ u => ?_) (fun e u => ?_)
  · rw [if_neg (by simp)]
    same
    rename_i d u
    cases rfindAt [80, 75, 5, 6] 0 d with
    | none => dsimp only; rw [then_pure]
    | some i => dsimp only; ways []
  · by_cases h : W.isOS e = true
    · simp only [h, if_true]; rw [then_pure, if_pos rfl]
    · simp only [h, if_false, Bool.false_eq_true]
/-- The numbers of `_handle_prepended_data`; a line is printed for a `debug` above 2. -/
def PrepSteps (print : T → List Int → M U Unit) : End × Int → U → Res U (Int × Int) → Prop := fun a u R =>
  let e := a.1; let concat := e.loc - e.size - e.offset
  if a.2 > 2 then Then (print (cs "given, inferred, offset") [e.offset, e.loc - e.size, concat] u) R fun _ u => Ret R (e.offset, concat) u else Ret R (e.offset, concat) u
theorem prep_only (print : T → List Int → M U Unit) : Only (PrepSteps print) fun a => handlePrepended print a.1 a.2 := by
  intro a u R
  rw [then_run]
  have : a.1.loc - a.1.size - a.1.offset + a.1.offset = a.1.loc - a.1.size := by omega
  simp only [handlePrepended, PrepSteps, this]
  ways []
theorem tries_try {α : Type} (m : M U α) (h : PyExc → Option (M U α)) (s : U) (k : α → U → Prop) (h' : PyExc → U → Prop) :
    Tries (tryX m h s) k h' ↔ Tries (m s) k fun e s => (h e).elim (h' e s) fun c => Tries (c s) k h' := by
  unfold tryX
  rcases m s with ⟨e | a, s1⟩
  · dsimp only; rw [tries_error]
    cases h e with
    | none => exact tries_error _ _ _ _
    | some c => rfl
  · dsimp only; rw [tries_ok, tries_ok]
theorem then_catch {α β : Type} (m : M U α) (h : PyExc → Option (M U α)) (s : U) (R : Res U β) (k : α → U → Prop) :
    Then (tryX m h s) R k ↔ Tries (m s) k fun e s => (h e).elim (R = (.error e, s)) fun c => Then (c s) R k := by
  rw [then_try]
  exact tries_congr (fun _ _ => Iff.rfl) fun e s => by cases h e <;> rfl
/-- The steps of `_check_zipfile`: an OSError anywhere is False, other exceptions go on. An empty archive is one; else both disks must be the same and the directory must start with its signature, in 46 bytes at the place where it is expected. -/
def CheckSteps (W : Fp U) : Unit → U → Res U Bool → Prop := fun _ u R =>
  let no : PyExc → U → Prop := fun e u => if W.isOS e = true then Ret R false u else Err R e u
  Tries (endRecData W u) (fun r u => match r with
    | none => Ret R false u
    | some e =>
      if e.total = 0 ∧ e.size = 0 ∧ e.offset = 0 then Ret R true u
      else if e.disk ≠ e.start then Ret R false u
      else Tries (W.seek (e.loc - e.size) none u) (fun _ u =>
        if e.size < 46 then Ret R false u
        else Tries (W.read 46 u) (fun d u => Ret R (decide (d.length = 46 ∧ d.take 4 = [80, 75, 1, 2])) u) no) no) no
theorem check_only (print : T → List Int → M U Unit) (W : Fp U) : Only (CheckSteps W) fun _ => checkZip print W := by
  intro a u R
  rw [then_run]
  simp only [checkZip, CheckSteps]
  rw [then_catch, tries_bind]
  have hno : ∀ (e : PyExc) (u : U), ((if W.isOS e = true then some (return false) else none : Option (M U Bool)).elim (R = (.error e, u)) fun c => Then (c u) R fun a s => R = (.ok a, s)) ↔ if W.isOS e = true then Ret R false u else Err R e u := by
    intro e u
    by_cases h : W.isOS e = true
    · simp only [h, if_true]; exact then_ok _ _ _ _
    · simp only [h, if_false, Bool.false_eq_true]; rfl
  refine tries_congr (fun r u => ?_) (fun e u => (hno e u).symm)
  rcases r with _ | e
  · rw [tries_pure]; rfl
  · dsimp only
    by_cases h1 : e.total = 0 ∧ e.size = 0 ∧ e.offset = 0
    · rw [if_pos h1, if_pos h1, tries_pure]; rfl
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : e.disk = e.start
      · rw [if_neg (fun h => h h2), if_pos h2, tries_bind]
        have hp : handlePrepended print e 0 u = (.ok (e.offset, e.loc - e.size - e.offset), u) := by
          simp only [handlePrepended]; rw [if_neg (by omega)]; rfl
        rw [hp, tries_ok, tries_bind, show e.offset + (e.loc - e.size - e.offset) = e.loc - e.size from by omega]
        refine tries_congr (fun _ u => ?_) (fun e u => (hno e u).symm)
        by_cases h3 : e.size < 46
        · rw [if_pos h3, if_neg (by omega), tries_pure]; rfl
        · rw [if_neg h3, if_pos (by omega), tries_bind]
          refine tries_congr (fun d u => ?_) (fun e u => (hno e u).symm)
          by_cases h4 : d.length = 46
          · rw [if_pos h4, tries_pure, show decide (d.length = 46 ∧ d.take 4 = [80, 75, 1, 2]) = decide (d.take 4 = sigCentral) from decide_eq_decide.2 ⟨fun h => h.2, fun h => ⟨h4, h⟩⟩]; rfl
          · rw [if_neg h4, tries_pure]; simp [h4, Ret]
      · rw [if_pos h2, if_neg h2, tries_pure]; rfl
/-- The steps of `is_zipfile`. An object with `read` is put back to its place after the check, but not if the check raised; what is raised after the check and caught leaves its answer. A file that is opened is closed. OSError and BadZipFile are caught, other exceptions go on. -/
def IsSteps (print : T → List Int → M U Unit) (W : ZipArg U) : Unit → U → Res U Bool → Prop := fun _ u R =>
  let caught : Bool → PyExc → U → Prop := fun r e u => if W.isOS e = true ∨ W.isBad e = true then Ret R r u else Err R e u
  Tries (W.hasRead u) (fun b u => if b = true then
      Tries (W.tell u) (fun pos u => Tries (checkZip print W.toFp u) (fun r u => Tries (W.seek pos none u) (fun _ u => Ret R r u) (caught r)) (caught false)) (caught false)
    else Tries (W.openRb u) (fun _ u => Tries (checkZip print W.toFp u) (fun r u => Tries (W.close u) (fun _ u => Ret R r u) (caught r))
      (fun e u => Tries (W.close u) (fun _ u => caught false e u) (caught false))) (caught false)) (caught false)
theorem is_only (print : T → List Int → M U Unit) (W : ZipArg U) : Only (IsSteps print W) fun _ => isZipfile print W := by
  intro a u R
  rw [then_run]
  simp only [isZipfile, IsSteps]
  have hc : ∀ (r : Bool) (e : PyExc) (u : U) (Q : Prop) (F : M U Bool → Prop), (F (return r) ↔ Ret R r u) → (Q ↔ if W.isOS e = true ∨ W.isBad e = true then Ret R false u else Err R e u) →
      (((if (W.isOS e || W.isBad e) = true then some (return r) else none : Option (M U Bool)).elim Q F) ↔ if W.isOS e = true ∨ W.isBad e = true then Ret R r u else Err R e u) := by
    intro r e u Q F h1 h2
    by_cases h : W.isOS e = true ∨ W.isBad e = true
    · rw [if_pos h, if_pos (by simpa using h)]; exact h1
    · rw [if_neg h, if_neg (by simpa using h)]; exact h2.trans (by rw [if_neg h])
  have h0 : ∀ (e : PyExc) (u : U), ((if (W.isOS e || W.isBad e) = true then some (return false) else none : Option (M U Bool)).elim (R = (.error e, u)) fun c => Then (c u) R fun a s => R = (.ok a, s)) ↔ if W.isOS e = true ∨ W.isBad e = true then Ret R false u else Err R e u := by
    intro e u
    by_cases h : W.isOS e = true ∨ W.isBad e = true
    · rw [if_pos h, if_pos (by simpa using h)]; exact then_ok _ _ _ _
    · rw [if_neg h, if_neg (by simpa using h)]; rfl
  rw [then_catch, tries_bind]
  refine tries_congr (fun b u => ?_) (fun e u => (h0 e u).symm)
  cases b with
  | true =>
    simp only [if_true]
    rw [tries_bind]
    refine tries_congr (fun pos u => ?_) (fun e u => (h0 e u).symm)
    rw [tries_bind]
    refine tries_congr (fun r u => ?_) (fun e u => (h0 e u).symm)
    rw [tries_try, tries_bind]
    refine tries_congr (fun _ u => (tries_pure _ _ _ _).symm) (fun e u => ?_)
    exact Iff.symm <| hc r e u _ (fun c => Tries (c u) _ _) (tries_pure _ _ _ _) (h0 e u)
  | false =>
    simp only [if_false, Bool.false_eq_true]
    rw [tries_bind]
    refine tries_congr (fun _ u => ?_) (fun e u => (h0 e u).symm)
    rw [tries_bind]; unfold closeOnErr
    rcases checkZip print W.toFp u with ⟨e | r, u⟩
    · dsimp only; rw [tries_error]
      rcases W.close u with ⟨e' | _, u⟩
      · dsimp only; rw [tries_error, tries_error]; exact (h0 _ _).symm
      · dsimp only; rw [tries_error, tries_ok]; exact (h0 _ _).symm
    · dsimp only; rw [tries_ok, tries_ok, tries_try, tries_bind]
      refine tries_congr (fun _ u => (tries_pure _ _ _ _).symm) (fun e u => ?_)
      exact Iff.symm <| hc r e u _ (fun c => Tries (c u) _ _) (tries_pure _ _ _ _) (h0 e u)
end
end PyLean.TextLibs.Zf
