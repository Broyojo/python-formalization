import PyLean.TextLibs.Ta.Num

/-!
What `copyfileobj`, `_safe_read` and `_safe_print` of Lib/tarfile.py do, step by step, and what the first two do with files in memory.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite)

section
variable {U E : Type}

/-- `n` bytes are asked for; fewer are the exception, else what was read is written, also if it is more. -/
def OneIs (W : CopyW U) (exc : String → PyExc) (n : Int) (s : U) (k : Unit → U → Prop) (h : PyExc → U → Prop) : Prop :=
  Go h (W.read n) s fun b s => if (b.length : Int) < n then h (exc "unexpected end of data") s else Go h (W.write b) s k
theorem one_is {W : CopyW U} {exc : String → PyExc} {n : Int} {s : U} {k : Unit → U → Prop} {h : PyExc → U → Prop} : Tries (copyOne W exc n s) k h ↔ OneIs W exc n s k h := by
  unfold copyOne OneIs; simp only [tries_bind, tries_ite, tries_raise, Go]
/-- The step `n` times -/
def Times (step : U → (Unit → U → Prop) → Prop) : Nat → U → (Unit → U → Prop) → Prop
  | 0, s, k => k () s
  | n + 1, s, k => step s fun _ s => Times step n s k
theorem times_is {m : M U Unit} {step : U → (Unit → U → Prop) → Prop} {h : PyExc → U → Prop} (H : ∀ s k, step s k ↔ Tries (m s) k h) : ∀ n s k, Times step n s k ↔ Tries (times m n s) k h
  | 0, s, k => by simp only [Times, times, tries_pure]
  | n + 1, s, k => by unfold Times times; rw [tries_bind, H]; exact tries_congr (fun _ s => times_is H n s k) fun _ _ => Iff.rfl
theorem times_congr {step : U → (Unit → U → Prop) → Prop} {n : Nat} {s : U} {k k' : Unit → U → Prop} (h : ∀ a s, k a s ↔ k' a s) : Times step n s k ↔ Times step n s k' := by
  have : k = k' := by funext a s; exact propext (h a s)
  rw [this]
/-- The size of a block is 16384 for None and 0. Without a length `shutil.copyfileobj` gets both files and the size of a block. Length 0 does nothing. Else as many blocks as go into the length, and one of what is left over, each read and written before the next. -/
def CopyIs (W : CopyW U) (exc : String → PyExc) (a : Option Int × Option Int) (s : U) (k : Unit → U → Prop) (h : PyExc → U → Prop) : Prop :=
  let size : Int := if a.2 = none ∨ a.2 = some 0 then 16384 else a.2.getD 0
  match a.1 with
  | none => Go h (W.copyAll size) s k
  | some n => if n = 0 then k () s else Times (fun s k => OneIs W exc size s k h) (n.fdiv size).toNat s fun _ s => if n.fmod size = 0 then k () s else OneIs W exc (n.fmod size) s k h
def CopySpec (f : ∀ {U : Type}, CopyW U → (String → PyExc) → Option Int → Option Int → M U Unit) : Prop := ∀ (U : Type) (W : CopyW U) (exc : String → PyExc), Only (fun a s R => CopyIs W exc a s (Ret R) (Err R)) fun a => f W exc a.1 a.2
theorem copy_spec : CopySpec copyfileobj := by
  intro U W exc ⟨length, bufsize⟩ s R
  have e : orSize bufsize = if bufsize = none ∨ bufsize = some 0 then 16384 else bufsize.getD 0 := by
    cases bufsize with
    | none => rfl
    | some n => simp [orSize]
  rw [run_iff]; unfold CopyIs copyfileobj; simp only [e]
  cases length with
  | none => rfl
  | some n =>
    dsimp only; rw [tries_ite]; refine ite_iff ?_ ?_
    · rw [tries_pure]
    · rw [tries_bind, ← times_is (fun s k => one_is.symm)]
      refine times_congr fun _ s => ?_
      rw [tries_ite]; by_cases h : n.fmod (if bufsize = none ∨ bufsize = some 0 then 16384 else bufsize.getD 0) = 0
      · rw [if_pos h, if_neg (by simpa using h), tries_pure]
      · rw [if_neg h, if_pos h, one_is]

/-- Up to 2^20 bytes are one read. For more, at most 2^20 are asked for at a time, and never more than are missing; an empty read ends it; what was read is joined. `f` is the number of reads that are left. -/
def Chunks (read : Int → M U B) (h : PyExc → U → Prop) (k : B → U → Prop) : Nat → Int → B → U → Prop
  | 0, _, _, s => h .modelFuel s
  | f + 1, size, done, s => if size ≤ 0 then k done s else Go h (read (min size 1048576)) s fun c s => if c = [] then k done s else Chunks read h k f (size - c.length) (done ++ c) s
def SafeReadSpec (f : ∀ {U : Type}, (Int → M U B) → Int → M U B) : Prop := ∀ (U : Type) (read : Int → M U B),
  Only (fun a s R => if a ≤ 1048576 then Go (Err R) (read a) s (Ret R) else Chunks read (Err R) (Ret R) (a.toNat + 1) a [] s) (f read)
theorem chunks_is {read : Int → M U B} {k : B → U → Prop} {h : PyExc → U → Prop} : ∀ f size done s, Chunks read h k f size done s ↔ Tries (chunksGo read f size done s) k h
  | 0, _, _, _ => by simp only [Chunks, chunksGo, tries_raise]
  | f + 1, size, done, s => by
    unfold Chunks chunksGo; rw [tries_ite]
    by_cases h0 : size ≤ 0
    · rw [if_pos h0, if_neg (by omega), tries_pure]
    · rw [if_neg h0, if_pos (by omega), tries_bind]; refine tries_congr (fun c s => ?_) fun _ _ => Iff.rfl
      rw [tries_ite, tries_pure]; exact ite_iff Iff.rfl (chunks_is f _ _ s)
theorem safeRead_spec : SafeReadSpec safeRead := by
  intro U read a s R; rw [run_iff]; unfold safeRead; rw [tries_ite]; exact ite_iff Iff.rfl (chunks_is _ _ _ _)

/-- Without an encoding of the output the text is printed as it is; else encoded with it and `backslashreplace` and decoded with it. The end is a space. -/
def PrintIs (W : OutW U E) (t : T) (s : U) (k : Unit → U → Prop) (h : PyExc → U → Prop) : Prop :=
  Go h W.encoding s fun e s => match e with
    | none => Go h (W.print t " ") s k
    | some e => Go h (W.encode t e "backslashreplace") s fun b s => Go h (W.decode b e) s fun t s => Go h (W.print t " ") s k
def PrintSpec (f : ∀ {U E : Type}, OutW U E → T → M U Unit) : Prop := ∀ (U E : Type) (W : OutW U E), Only (fun a s R => PrintIs W a s (Ret R) (Err R)) (f W)
theorem print_spec : PrintSpec safePrint := by
  intro U E W t s R; rw [run_iff]; unfold PrintIs safePrint
  simp only [tries_bind]; refine tries_congr (fun e s => ?_) fun _ _ => Iff.rfl
  cases e with
  | none => simp only [tries_bind, tries_pure]
  | some e => simp only [tries_bind]
end

/-! ### Files in memory -/

/-- Two files: what is still to be read of the first, and what the second has. A read gives as much as it is asked for if that is there, and everything for a negative number. -/
def memRead (n : Int) : M (B × B) B := fun s => let a := if n < 0 then s.1 else s.1.take n.toNat; (.ok a, (s.1.drop a.length, s.2))
def memCopy : CopyW (B × B) := { read := memRead, write := fun b s => (.ok (), (s.1, s.2 ++ b)), copyAll := fun _ s => (.ok (), ([], s.2 ++ s.1)) }
/-- With any size of a block, the first `n` bytes of the source are copied, or all without a length. If there are fewer than `n`, it is the exception, after all blocks that were whole. -/
def CopyLaw (f : ∀ {U : Type}, CopyW U → (String → PyExc) → Option Int → Option Int → M U Unit) : Prop := ∀ (exc : String → PyExc) (src dst : B) (size : Option Int), (∀ n, size = some n → 0 ≤ n) →
  f memCopy exc none size (src, dst) = (.ok (), ([], dst ++ src)) ∧
  ∀ n : Nat, (n ≤ src.length → f memCopy exc (some n) size (src, dst) = (.ok (), (src.drop n, dst ++ src.take n))) ∧
    (src.length < n → ∃ m, m ≤ src.length ∧ f memCopy exc (some n) size (src, dst) = (.error (exc "unexpected end of data"), ([], dst ++ src.take m)))
theorem memRead_nat (n : Nat) (s : B × B) : memRead n s = (.ok (s.1.take n), (s.1.drop n, s.2)) := by
  unfold memRead; rw [if_neg (by omega)]; simp only [Int.toNat_natCast, List.length_take]
  congr 2; rcases Nat.le_total n s.1.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.drop_length, List.drop_of_length_le h]
theorem one_mem (exc : String → PyExc) (n : Nat) (src dst : B) : copyOne memCopy exc n (src, dst) = if n ≤ src.length then (.ok (), (src.drop n, dst ++ src.take n)) else (.error (exc "unexpected end of data"), ([], dst)) := by
  unfold copyOne; rw [bind_run, show memCopy.read n (src, dst) = _ from memRead_nat n (src, dst)]; dsimp only
  by_cases h : n ≤ src.length
  · rw [if_neg (by rw [List.length_take]; omega), if_pos h]; rfl
  · rw [if_pos (by rw [List.length_take]; omega), if_neg h]; show (_, (_, _)) = _; rw [List.drop_of_length_le (by omega)]
theorem times_mem (exc : String → PyExc) (n : Nat) (hn : 0 < n) : ∀ (k : Nat) (src dst : B), (k * n ≤ src.length → times (copyOne memCopy exc n) k (src, dst) = (.ok (), (src.drop (k * n), dst ++ src.take (k * n)))) ∧
    (src.length < k * n → ∃ m, m ≤ src.length ∧ times (copyOne memCopy exc n) k (src, dst) = (.error (exc "unexpected end of data"), ([], dst ++ src.take m)))
  | 0, src, dst => ⟨fun _ => by simp [times, pure_run], fun h => by omega⟩
  | k + 1, src, dst => by
    unfold times; rw [bind_run, one_mem]
    have e : (k + 1) * n = n + k * n := by rw [Nat.succ_mul, Nat.add_comm]
    have ih := times_mem exc n hn k (src.drop n) (dst ++ src.take n)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [if_pos (by omega)]; dsimp only; rw [ih.1 (by simp; omega), List.drop_drop, List.append_assoc, e, List.take_add]
    · by_cases hs : n ≤ src.length
      · rw [if_pos hs]; dsimp only; obtain ⟨m, hm, h1⟩ := ih.2 (by simp; omega)
        exact ⟨n + m, by simp at hm; omega, by rw [h1, List.append_assoc, List.take_add]⟩
      · rw [if_neg hs]; exact ⟨0, by omega, by simp⟩
theorem copy_law : CopyLaw copyfileobj := by
  intro exc src dst size hs
  obtain ⟨z, hz, e⟩ : ∃ z : Nat, 0 < z ∧ orSize size = z := by
    cases size with
    | none => exact ⟨16384, by decide, rfl⟩
    | some n => have := hs n rfl; by_cases h : n = 0
                · exact ⟨16384, by decide, by simp [h, orSize]⟩
                · exact ⟨n.toNat, by omega, by simp [h, orSize]; omega⟩
  unfold copyfileobj; simp only [e]
  refine ⟨rfl, fun n => ?_⟩
  by_cases h0 : n = 0
  · subst h0; exact ⟨fun _ => by simp [pure_run], fun h => by omega⟩
  rw [if_neg (by omega)]
  have d1 : ((n : Int).fdiv z).toNat = n / z := by rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; rfl
  have d2 : (n : Int).fmod z = ((n % z : Nat) : Int) := by rw [Int.fmod_eq_emod_of_nonneg _ (by omega)]; rfl
  rw [d1, d2]
  have dm := Nat.div_add_mod n z
  rw [Nat.mul_comm] at dm
  obtain ⟨t1, t2⟩ := times_mem exc z hz (n / z) src dst
  simp only [bind_run]
  by_cases hb : n / z * z ≤ src.length
  · rw [t1 hb]; dsimp only
    by_cases hr : n % z = 0
    · rw [hr] at dm ⊢; simp only [Int.natCast_zero, ne_eq, not_true, if_false, pure_run]
      exact ⟨fun _ => by rw [show n / z * z = n from by omega], fun h => by omega⟩
    · rw [if_pos (by omega), one_mem]
      have hl : (src.drop (n / z * z)).length = src.length - n / z * z := by simp
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [if_pos (by omega), List.drop_drop, List.append_assoc, dm]; congr 3
        conv => rhs; rw [← dm]
        rw [List.take_add]
      · rw [if_neg (by omega)]; exact ⟨n / z * z, hb, rfl⟩
  · obtain ⟨m, hm, h1⟩ := t2 (by omega)
    rw [h1]; exact ⟨fun h => by omega, fun _ => ⟨m, hm, rfl⟩⟩
/-- `_safe_read` gives what one `read` of the file would give, leaves the file at the same place, and never asks for more than 2^20 bytes: with a file that gives what it is asked for as far as it is there and fails for more than 2^20. -/
def SafeReadLaw (f : ∀ {U : Type}, (Int → M U B) → Int → M U B) : Prop := ∀ (n : Nat) (d : B × B), f memRead n d = memRead n d ∧
  f (fun k => if 1048576 < k then raise (.named "MemoryError" "") else memRead k) n d = memRead n d
theorem chunks_mem (read : Int → M (B × B) B) (hr : ∀ k : Nat, k ≤ 1048576 → read k = memRead k) (x : B) : ∀ (f n : Nat) (done src : B), n < f → chunksGo read f n done (src, x) = (.ok (done ++ src.take n), (src.drop n, x))
  | 0, _, _, _, h => by omega
  | f + 1, n, done, src, h => by
    unfold chunksGo
    by_cases h0 : n = 0
    · subst h0; rw [if_neg (by omega)]; simp [pure_run]
    rw [if_pos (by omega), bind_run, show min (n : Int) 1048576 = ((min n 1048576 : Nat) : Int) by omega, hr _ (Nat.min_le_right _ _), memRead_nat]
    dsimp only
    generalize hm : min n 1048576 = m
    have hm0 : 0 < m := by omega
    by_cases he : src.take m = []
    · have : src = [] := by cases src with
        | nil => rfl
        | cons a l => cases m with
          | zero => omega
          | succ m => simp at he
      subst this; rw [if_pos he]; simp [pure_run]
    · rw [if_neg he]
      have hl : 0 < src.length := by cases src with
        | nil => simp at he
        | cons a l => simp
      rw [show (n : Int) - ((src.take m).length : Nat) = ((n - min m src.length : Nat) : Int) by rw [List.length_take]; omega, chunks_mem read hr x f _ _ _ (by omega)]
      rcases Nat.le_total m src.length with hs | hs
      · rw [Nat.min_eq_left hs, List.append_assoc, List.drop_drop, show m + (n - m) = n by omega]; congr 3
        conv => rhs; rw [show n = m + (n - m) by omega, List.take_add]
      · rw [List.take_of_length_le hs, List.drop_of_length_le hs, List.take_of_length_le (by omega : src.length ≤ n), List.drop_of_length_le (by omega : src.length ≤ n)]; simp
theorem safeRead_law : SafeReadLaw safeRead := by
  intro n d
  have key : ∀ read : Int → M (B × B) B, (∀ k : Nat, k ≤ 1048576 → read k = memRead k) → safeRead read n d = memRead n d := by
    intro read hr
    unfold safeRead
    split
    · rw [hr n (by omega)]
    · rw [Int.toNat_natCast, show d = (d.1, d.2) from rfl, chunks_mem read hr d.2 _ n [] d.1 (by omega), memRead_nat]; rfl
  exact ⟨key _ fun _ _ => rfl, key _ fun k hk => by rw [if_neg (by omega)]⟩
end PyLean.TextLibs.Ta
