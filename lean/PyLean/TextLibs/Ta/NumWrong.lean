import PyLean.TextLibs.Ta.NumSpec
import PyLean.TextLibs.Ta.CopySpec

/-! Wrong functions for the helpers of Lib/tarfile.py: none fulfils the statement. -/

set_option linter.deprecated false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B)
open PyLean.TextLibs.Sh (Only)
local macro "no" h:term : term => `(absurd $h (by decide +kernel))

/-- None as the empty text; no zeros; zeros also behind a text that is too long; an error of the encoder as no bytes -/
theorem stn_wrong : (¬StnSpec fun C s n => stn C (some (s.getD [])) n) ∧ (¬StnSpec fun C s n => (stn C s n).map fun b => b.takeWhile (· ≠ 0)) ∧ (¬StnSpec fun C s n => (stn C s n).map (· ++ [0])) ∧
    ¬StnSpec fun C s n => match s with | none => stn C none n | some s => match C.enc s with | .ok _ => stn C (some s) n | .error _ => .ok (List.replicate n 0) :=
  ⟨fun h => no h.1 ascii 2, fun h => no h.2.2 ascii [65] 2 [65] rfl, fun h => no h.2.2 ascii [65] 2 [65] rfl, fun h => no h.2.1 ascii [200] 2 _ rfl⟩
/-- All bytes; what stands before the last 0; the 0 kept -/
theorem nts_wrong : (¬NtsSpec fun C s => C.dec s) ∧ (¬NtsSpec fun C s => C.dec (s.reverse.dropWhile (· ≠ 0)).tail.reverse) ∧ (¬NtsSpec fun C s => C.dec (s.takeWhile (· ≠ 0) ++ (s.dropWhile (· ≠ 0)).take 1)) :=
  ⟨fun h => no h.2 ascii [65] [66] (by decide), fun h => no h.2 ascii [65] [66, 0] (by decide), fun h => no h.2 ascii [65] [66] (by decide)⟩
/-- 0o377 as a number that is not negative; no 0 for an empty text; white space not taken away; a wrong digit read as 0; an empty field as 0 -/
theorem nti_wrong : (¬NtiSpec fun s => if s.head? = some 255 then nti (128 :: s.tail) else nti s) ∧ (¬NtiSpec fun s => if s = [0] then .error (hdrErr "invalid header") else nti s) ∧
    (¬NtiSpec fun s => if s.head? = some 32 then .error (hdrErr "invalid header") else nti s) ∧ (¬NtiSpec fun s => match nti s with | .error (.named _ _) => .ok 0 | r => r) ∧ (¬NtiSpec fun s => if s = [] then .ok 0 else nti s) := by
  refine ⟨fun h => no h.2.2.1 [1], fun h => ?_, fun h => ?_, fun h => ?_, fun h => no h.1⟩
  · exact no (h.2.2.2.2 [] [] [] [0] (by simp) (by simp [Trim]) (by simp) (by simp) (.inr ⟨[], rfl⟩) (by simp)).1 rfl
  · exact no ((h.2.2.2.2 [32] [55] [] [] (by decide) (by simp [Trim]; decide) (by simp) (by simp) (.inl rfl) (by simp)).2 (by simp)).1 7 ⟨[], [], [55], [55], by simp, by simp, rfl, .one (by decide), by decide⟩
  · exact no h.2.2.2.1 200 [] [] (by decide) (by decide) (by decide) ⟨200, by simp, by decide⟩ (.inl rfl)
/-- 8^(d-1) as octal; the GNU bytes with the lowest first; GNU numbers in every format; a negative number behind 0o200 -/
theorem itn_wrong : (¬ItnSpec fun n d f => if n = .int 8 then .ok [49, 48] else itn n d f) ∧ (¬ItnSpec fun n d f => (itn n d f).map fun b => if b.head? = some 128 then 128 :: b.tail.reverse else b) ∧
    (¬ItnSpec fun n d _ => itn n d 1) ∧ (¬ItnSpec fun n d f => (itn n d f).map fun b => if b.head? = some 255 then 128 :: b.tail else b) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact no ((h (.int 8) 2 0 (by decide)).2 8 rfl).2.2 (by decide) (by decide)
  · obtain ⟨r, a, b, c, e⟩ := ((h (.int 256) 3 1 (by decide)).2 256 rfl).2.1 (by decide) (by decide)
    have : (Except.ok (128 :: r) : Py B) = .ok (128 :: [0, 1]) := a.symm.trans (by decide +kernel)
    injection this with this; injection this with _ this; subst this; exact absurd e (by decide +kernel)
  · exact no ((h (.int 8) 2 0 (by decide)).2 8 rfl).2.2 (by decide) (by decide)
  · obtain ⟨r, a, _⟩ := ((h (.int (-1)) 2 1 (by decide)).2 (-1) rfl).2.1 (by decide) (by decide)
    have : (Except.ok (255 :: r) : Py B) = .ok [128, 255] := a.symm.trans (by decide +kernel)
    injection this with this; injection this with this _; exact absurd this (by decide)
/-- No signed bytes; the field counted; not from 256; a short block taken -/
theorem chksum_wrong : (¬ChksumSpec fun b => (calcChksums b).map fun x => (x.1, x.1)) ∧ (¬ChksumSpec fun b => if b.length < 512 then calcChksums b else .ok ((256 + (b.take 512).sum : Nat), (calcChksums b).toOption.elim 0 (·.2))) ∧
    (¬ChksumSpec fun b => (calcChksums b).map fun x => (x.1 - 256, x.2 - 256)) ∧ (¬ChksumSpec fun b => calcChksums (b ++ List.replicate (512 - b.length) 0)) :=
  ⟨fun h => no h.1 (List.replicate 148 200) (List.replicate 8 0) (List.replicate 356 0) [] (by decide +kernel) (by decide) (by decide +kernel), fun h => no h.1 (List.replicate 148 0) (List.replicate 8 1) (List.replicate 356 0) [] (by decide +kernel) (by decide) (by decide +kernel),
    fun h => no h.1 (List.replicate 148 0) (List.replicate 8 1) (List.replicate 356 0) [] (by decide +kernel) (by decide) (by decide +kernel), fun h => no h.2 [] (by decide)⟩

/-- A copy that notes its steps; a read gives as many bytes as it is asked for, but three at most, and `bad` steps fail. -/
def cw (bad : List String) : CopyW T where
  read n := fun s => if "read" ∈ bad then (.error (.named "OSError" ""), s) else (.ok (List.replicate (min n 3).toNat 7), s ++ [1, n.toNat])
  write b := fun s => if "write" ∈ bad then (.error (.named "OSError" ""), s) else (.ok (), s ++ [2, b.length])
  copyAll n := fun s => (.ok (), s ++ [3, n.toNat])
/-- The rest before the blocks; no check of the length; length 0 as no length; a rest of 0 also copied; None as another size -/
theorem copy_wrong : (¬CopySpec fun W exc l b => match l with | none => copyfileobj W exc none b | some n => if n = 0 then pure () else do copyfileobj W exc (some (n.fmod (orSize b))) b; copyfileobj W exc (some (n - n.fmod (orSize b))) b) ∧
    (¬CopySpec fun W exc l b => copyfileobj { W with read := fun n => do let d ← W.read n; return d ++ List.replicate (n.toNat - d.length) 0 } exc l b) ∧
    (¬CopySpec fun W exc l b => copyfileobj W exc (if l = some 0 then none else l) b) ∧ (¬CopySpec fun W exc l b => copyfileobj W exc l (if b = none then some 512 else b)) :=
  ⟨fun h => Only.wrong (copy_spec T (cw []) .valueError) (some 5, some 3) [] (by decide +kernel) (h T (cw []) .valueError), fun h => Only.wrong (copy_spec T (cw []) .valueError) (some 5, some 9) [] (by decide +kernel) (h T (cw []) .valueError),
    fun h => Only.wrong (copy_spec T (cw []) .valueError) (some 0, some 9) [] (by decide +kernel) (h T (cw []) .valueError), fun h => Only.wrong (copy_spec T (cw []) .valueError) (none, none) [] (by decide +kernel) (h T (cw []) .valueError)⟩
/-- The first read gives a byte and the others none. -/
def once (n : Int) : M T B := fun s => (.ok (if s = [] ∧ n ≠ 0 then [7] else []), s ++ [n.toNat])
/-- One read for every size; the size of a read not cut to what is missing; a first empty read as an error -/
theorem safeRead_wrong : (¬SafeReadSpec fun read n => read n) ∧ (¬SafeReadSpec fun read n => safeRead (fun k => read (if k < 1048576 then 1048576 else k)) n) ∧ (¬SafeReadSpec fun read n => do let b ← safeRead read n; if b = [] then raise (.named "EOFError" "") else return b) ∧
    (¬SafeReadLaw fun read n => read n) :=
  ⟨fun h => Only.wrong (safeRead_spec T once) 1048577 [] (by decide +kernel) (h T once), fun h => Only.wrong (safeRead_spec T once) 5 [] (by decide +kernel) (h T once), fun h => Only.wrong (safeRead_spec T once) 0 [] (by decide +kernel) (h T once),
    fun h => no (h 1048577 ([], [])).2⟩
def ow (e : Option Nat) : OutW T Nat where
  encoding := fun s => (.ok e, s ++ [1])
  encode t e h := fun s => (.ok (t ++ [e]), s ++ [2])
  decode b e := fun s => (.ok (b ++ [e]), s ++ [3])
  print t e := fun s => (.ok (), s ++ [4] ++ t ++ cs e)
/-- The end is a line; not encoded; encoded also without an encoding of the output (with what `print` gets) -/
theorem print_wrong : (¬PrintSpec fun W t => safePrint { W with print := fun t _ => W.print t "\n" } t) ∧ (¬PrintSpec fun W t => do let _ ← W.encoding; W.print t " ") ∧ (¬PrintSpec fun W t => W.print t " ") ∧
    ¬PrintSpec fun W t => safePrint { W with encode := fun t e _ => W.encode t e "strict", decode := fun b e => do let _ ← W.decode b e; W.decode b e } t :=
  ⟨fun h => Only.wrong (print_spec T Nat (ow none)) [65] [] (by decide +kernel) (h T Nat (ow none)), fun h => Only.wrong (print_spec T Nat (ow (some 9))) [65] [] (by decide +kernel) (h T Nat (ow (some 9))), fun h => Only.wrong (print_spec T Nat (ow none)) [65] [] (by decide +kernel) (h T Nat (ow none)),
    fun h => Only.wrong (print_spec T Nat (ow (some 9))) [65] [] (by decide +kernel) (h T Nat (ow (some 9)))⟩

/-- For the laws: the sign lost in reading; a writer that cuts what does not fit; the field counted; a copy that writes what a short read gives and ends without the exception -/
theorem number_wrong : (¬NumberLaw itn fun s => if s.head? = some 255 then nti (128 :: s.tail) else nti s) ∧ (¬NumberLaw (fun n d f => match itn n d f with | .error _ => .ok (List.replicate d 55) | r => r) nti) :=
  ⟨fun h => by obtain ⟨b, a, _, c⟩ := (h (-1) 2 1 (by decide)).1 (by decide); have : (Except.ok b : Py B) = .ok [255, 255] := a.symm.trans (by decide +kernel); injection this with this; subst this; exact absurd c (by decide +kernel),
    fun h => no (h 8 2 0 (by decide)).2 (by decide)⟩
theorem field_wrong : ¬FieldLaw fun b => .ok ((b.take 512).sum, 0) := fun h => no h (List.replicate 148 0) (List.replicate 8 1) (List.replicate 8 2) [] (by decide +kernel) (by decide) (by decide)
theorem copyLaw_wrong : ¬CopyLaw fun W exc l b => copyfileobj { W with read := fun n => do let d ← W.read n; W.write d; return List.replicate n.toNat 0, write := fun _ => pure () } exc l b := fun h => by
  obtain ⟨m, _, a⟩ := ((h .valueError [1] [] (some 4) (by simp)).2 2).2 (by decide)
  have : (Except.error _ : Except PyExc Unit) = .ok () := (congrArg Prod.fst a).symm.trans (by decide +kernel)
  cases this
end PyLean.TextLibs.Ta
