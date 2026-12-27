import PyLean.TextLibs.Zm.DirSpec

/-! What `close` and `_write_end_record` do (Lib/zipfile/__init__.py:2114-2230), with the exact bytes of the records. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within Within num le unle)

/-! ### The record of an entry -/

theorem lim_eq : ZIP64_LIMIT = 2147483647 := rfl

/-- What goes to the 64-bit field: both sizes if one of them is above 2^31-1, and the place if it is -/
def wide (i : Info) (h : Int) : List Int := (if i.fsize > 2147483647 ∨ i.csize > 2147483647 then [i.fsize, i.csize] else []) ++ if h > 2147483647 then [h] else []
def quads (l : List Int) : B := l.flatMap fun n => le 8 n.toNat
def leastVersion (i : Info) (h : Int) : Int := max (if wide i h ≠ [] then 45 else 0) (if i.ctype = 12 then 46 else if i.ctype = 14 ∨ i.ctype = 93 then 63 else 0)
/-- The 18 numbers of a record behind its signature, with the width of each: both versions are at least `least`, the disk number is 0. -/
def entryFields (i : Info) (least flags time date crc csize fsize names extras off : Int) : List (F × Int) :=
  [(.b, max least i.cver), (.b, i.csys), (.b, max least i.ever), (.b, i.reserved), (.h, flags), (.h, i.ctype), (.h, time), (.h, date), (.l, crc), (.l, csize), (.l, fsize), (.h, names), (.h, extras), (.h, i.comment.length), (.h, 0), (.h, i.iattr), (.l, i.eattr), (.l, off)]
/-- The failures in the order of the body: a date of less than six numbers, no place, a number that is too large for 64 bits, a name that cannot be encoded, no crc. Otherwise the record, the name, the extra field, which is led by a new 64-bit field in place of an old one if there is something for it, and the comment; a number that
does not fit its field is the error of `struct.pack`. -/
theorem noOffset : noSlot "header_offset" = .named "AttributeError" "'zipfile.ZipInfo' object has no attribute 'header_offset'" := by simp [noSlot]; decide
theorem noCrc : noSlot "CRC" = .named "AttributeError" "'zipfile.ZipInfo' object has no attribute 'CRC'" := by simp [noSlot]; decide
def EntrySpec (f : Info → Py (B × B × B × B)) : Prop := ∀ i,
  (i.date.length < 6 → f i = .error shortTuple) ∧
  ∀ y mo d h mi s r, i.date = y :: mo :: d :: h :: mi :: s :: r →
    (i.headerOffset = none → f i = .error (.named "AttributeError" "'zipfile.ZipInfo' object has no attribute 'header_offset'")) ∧
    ∀ off, i.headerOffset = some off →
      (¬(∀ n ∈ wide i off, F.q.fits n) → f i = .error (structErr "'Q' format requires 0 <= number <= 18446744073709551615")) ∧
      ((∀ n ∈ wide i off, F.q.fits n) →
        (∀ e, encodeName i = .error e → f i = .error e) ∧
        ∀ name flags, encodeName i = .ok (name, flags) →
          (i.crc = none → f i = .error (.named "AttributeError" "'zipfile.ZipInfo' object has no attribute 'CRC'")) ∧
          ∀ crc, i.crc = some crc →
            let extra := if wide i off ≠ [] then [1, 0, 8 * (wide i off).length, 0] ++ quads (wide i off) ++ strip i.extra [1] else i.extra
            let size := fun n : Int => if i.fsize > 2147483647 ∨ i.csize > 2147483647 then 0xffffffff else n
            f i = (pack (entryFields i (leastVersion i off) flags (orI (orI (h * 2048) (mi * 32)) (s / 2)) (orI (orI ((y - 1980) * 512) (mo * 32)) d) crc (size i.csize) (size i.fsize) name.length extra.length (if off > 2147483647 then 0xffffffff else off))).map
                fun head => ([80, 75, 1, 2] ++ head, name, extra, i.comment))
theorem packWide (l : List Int) (h : 8 * (l.length : Int) < 65536) : pack ([(F.h, 1), (F.h, 8 * (l.length : Int))] ++ l.map fun n => (F.q, n)) =
    if (∀ n ∈ l, F.q.fits n) then .ok (le 2 1 ++ (le 2 (8 * l.length) ++ quads l)) else .error (structErr "'Q' format requires 0 <= number <= 18446744073709551615") := by
  have hq : ∀ l : List Int, pack (l.map fun n => (F.q, n)) = if (∀ n ∈ l, F.q.fits n) then .ok (quads l) else .error (structErr "'Q' format requires 0 <= number <= 18446744073709551615") := by
    intro l
    induction l with
    | nil => simp [pack, quads] <;> rfl
    | cons a l ih =>
      simp only [List.map_cons, pack, ih]
      by_cases ha : F.q.fits a
      · by_cases hl : ∀ n ∈ l, F.q.fits n
        · rw [if_pos ha, if_pos hl, if_pos (by simpa using ⟨ha, hl⟩)]; rfl
        · rw [if_pos ha, if_neg hl, if_neg (fun h => hl fun n hn => h n (List.mem_cons_of_mem _ hn))]; rfl
      · rw [if_neg ha, if_neg (fun h => ha (h a (List.mem_cons_self ..)))]; rfl
  have h8 : F.h.fits (8 * (l.length : Int)) := by simp only [F.fits, F.size]; omega
  simp only [List.cons_append, List.nil_append, pack, hq, if_pos (show F.h.fits 1 by decide), if_pos h8]
  by_cases hl : ∀ n ∈ l, F.q.fits n
  · rw [if_pos hl, if_pos hl]; rfl
  · rw [if_neg hl, if_neg hl]; rfl
set_option maxRecDepth 100000 in
theorem entry_proven : EntrySpec dirEntry := by
  intro i
  refine ⟨fun h => by unfold dirEntry; rw [short_date h]; rfl, fun y mo d h mi s r hd => ?_⟩
  have hs : dosStamp i.date = .ok (orI (orI ((y - 1980) * 512) (mo * 32)) d, orI (orI (h * 2048) (mi * 32)) (s / 2)) := by rw [hd]; rfl
  refine ⟨fun hn => by unfold dirEntry; rw [hs, hn, ← noOffset]; rfl, fun off ho => ?_⟩
  have hw : dirSizes i off = (if i.fsize > 2147483647 ∨ i.csize > 2147483647 then 0xffffffff else i.fsize, if i.fsize > 2147483647 ∨ i.csize > 2147483647 then 0xffffffff else i.csize, if off > 2147483647 then 0xffffffff else off, wide i off) := by
    unfold dirSizes wide; rw [lim_eq]
  have hlen : (wide i off).length ≤ 3 := by unfold wide; split <;> split <;> simp
  have hp := packWide (wide i off) (by omega)
  have hm : minVersion i.ctype (if wide i off ≠ [] then 45 else 0) = leastVersion i off := minVersion_eq _ _ (by split <;> omega) (by split <;> omega)
  have hb : ∀ h0 : wide i off ≠ [], pack ([(F.h, 1), (F.h, 8 * ((wide i off).length : Int))] ++ (wide i off).map fun n => (F.q, n)) = if (∀ n ∈ wide i off, F.q.fits n) then .ok ([1, 0, 8 * (wide i off).length, 0] ++ quads (wide i off)) else .error (structErr "'Q' format requires 0 <= number <= 18446744073709551615") := by
    intro h0
    rw [hp]
    have : le 2 (8 * (wide i off).length) = [8 * (wide i off).length, 0] := by simp only [le, List.cons.injEq, and_true]; omega
    rw [this]; rfl
  have key : dirEntry i = (if (∀ n ∈ wide i off, F.q.fits n) then .ok (if wide i off ≠ [] then [1, 0, 8 * (wide i off).length, 0] ++ quads (wide i off) ++ strip i.extra [1] else i.extra)
        else .error (structErr "'Q' format requires 0 <= number <= 18446744073709551615") : Py B).bind fun extra => (encodeName i).bind fun p => (match i.crc with | some c => .ok c | none => .error (noSlot "CRC") : Py Int).bind fun crc =>
      (pack (entryFields i (leastVersion i off) p.2 (orI (orI (h * 2048) (mi * 32)) (s / 2)) (orI (orI ((y - 1980) * 512) (mo * 32)) d) crc (if i.fsize > 2147483647 ∨ i.csize > 2147483647 then 0xffffffff else i.csize) (if i.fsize > 2147483647 ∨ i.csize > 2147483647 then 0xffffffff else i.fsize) p.1.length extra.length (if off > 2147483647 then 0xffffffff else off))).bind
        fun head => .ok (sigCentral ++ head, p.1, extra, i.comment) := by
    rw [← hm]
    unfold dirEntry
    simp only [hs, ho, hw, bind, Except.bind, pure, Except.pure]
    by_cases h0 : wide i off = []
    · simp only [h0, ne_eq, not_true_eq_false, if_false, List.not_mem_nil, false_implies, implies_true, if_true]
      rcases encodeName i with e | ⟨n, f⟩ <;> dsimp only
      cases i.crc <;> simp only [entryFields]
    · have h0' : wide i off ≠ [] := h0
      simp only [hb h0', if_pos h0']
      by_cases hf : ∀ n ∈ wide i off, F.q.fits n
      · simp only [if_pos hf]
        rcases encodeName i with e | ⟨n, f⟩ <;> dsimp only
        cases i.crc <;> simp only [entryFields]
      · simp only [if_neg hf]
  refine ⟨fun hf => by rw [key, if_neg hf]; rfl, fun hf => ⟨fun e he => by rw [key, if_pos hf, he]; rfl, fun name flags he => ⟨fun hc => by rw [key, if_pos hf, he, hc, ← noCrc]; rfl, fun crc hc => ?_⟩⟩⟩
  rw [key, if_pos hf, he, hc]
  dsimp only [Except.bind]
  cases pack _ <;> rfl

/-! ### The end -/

section
variable {U O P Mt α β : Type} (W : ZW U O P Mt)

/-- For each member in turn the four parts are written one by one. -/
def DirectorySteps : List Nat → Zip × U → ZR U β → (Zip × U → Prop) → Prop
  | [], s, _, k => k s
  | r :: l, s, R, k => Val (dirEntry (s.1.objs.getD r {})) s R fun p =>
      FpWrite W p.1 s R fun s => FpWrite W p.2.1 s R fun s => FpWrite W p.2.2.1 s R fun s => FpWrite W p.2.2.2 s R fun s => DirectorySteps l s R k
theorem directory_iff : ∀ (l : List Nat) (s : Zip × U) (R : ZR U β) (k : Unit → Zip × U → Prop), Then (writeEntries W l s) R k ↔ DirectorySteps W l s R (k ())
  | [], s, R, k => by simp only [writeEntries, DirectorySteps]; exact then_pure _ _ _ _
  | r :: l, s, R, k => by
    simp only [writeEntries, DirectorySteps, writeEntry, Val]
    ways [Wv.lift_iff, fpWrite_iff]
    refine and_congr Iff.rfl (forall_congr' fun p => forall_congr' fun _ => ?_)
    exact fpWrite_congr W fun s => fpWrite_congr W fun s => fpWrite_congr W fun s => fpWrite_congr W fun s => directory_iff l s R k
/-- The first of the three numbers that needs the 64-bit records, by the words of the error: more than 65535 members, a directory that begins above 2^31-1, or one that is longer -/
def firstWide (count size off : Int) : Option String := if count > 65535 then some "Files count" else if off > 2147483647 then some "Central directory offset" else if size > 2147483647 then some "Central directory size" else none
/-- The end record: the numbers, which are cut to the largest value of their field only if there are 64-bit records, and the comment behind it. An archive that was opened to append is cut there. Then the file is flushed. -/
def EndSteps (wide : Bool) (count size : Int) (s : Zip × U) (off : Int) (comment : B) (mode : T) (R : ZR U Unit) : Prop :=
  let m := fun (n k : Int) => if wide = true then min n k else n
  Val (pack [(.h, 0), (.h, 0), (.h, m count 65535), (.h, m count 65535), (.l, m size 4294967295), (.l, m off 4294967295), (.h, comment.length)]) s R fun e =>
  FpWrite W ([80, 75, 5, 6] ++ e) s R fun s => FpWrite W comment s R fun s =>
  let fin := fun s => FpFlush W s R fun s => Ret R () s
  if mode = cs "a" then FpTrunc W s R fin else fin s
theorem end64_eq (a b c : Int) : end64 a b c = firstWide a b c := by unfold end64 firstWide; rw [lim_eq]
theorem endRecord_iff (w : Bool) (count size off : Int) (c : B) (m : T) (s : Zip × U) (R : ZR U Unit) : Then (endRecord W w count size off c m s) R (fun a s => R = (.ok a, s)) ↔ EndSteps W w count size s off c m R := by
  unfold endRecord EndSteps
  simp only [Val, sigEnd]
  ways [Wv.lift_iff, fpWrite_iff, fpTrunc_iff, fpFlush_iff]
/-- Where 64 bits are needed, an archive without them raises; else the 64-bit record (56 bytes, version 45, one disk) and its locator come before the end record. -/
def TailSteps (z : Zip) (pos count size : Int) (w : Option String) (s : Zip × U) (R : ZR U Unit) : Prop := match w with
  | none => EndSteps W false count size s z.startDir z.comment z.mode R
  | some w => if z.allow64 = false then Err R (.named "LargeZipFile" (w ++ " would require ZIP64 extensions")) s
    else Val (pack [(.q, 44), (.h, 45), (.h, 45), (.l, 0), (.l, 0), (.q, count), (.q, count), (.q, size), (.q, z.startDir)]) s R fun e =>
    FpWrite W ([80, 75, 6, 6] ++ e) s R fun s => Val (pack [(.l, 0), (.q, pos), (.l, 1)]) s R fun l =>
    FpWrite W ([80, 75, 6, 7] ++ l) s R fun s => EndSteps W true count size s z.startDir z.comment z.mode R
/-- The whole directory at the present place, and after it, with the numbers of the archive as they are then, the records of the end -/
def WriteEndSteps (s : Zip × U) (R : ZR U Unit) : Prop :=
  DirectorySteps W s.1.files s R fun s => FpTell W s R fun pos s => TailSteps W s.1 pos s.1.files.length (pos - s.1.startDir) (firstWide s.1.files.length (pos - s.1.startDir) s.1.startDir) s R
theorem tailAt_iff (z : Zip) (pos count size : Int) (w : Option String) (s : Zip × U) (R : ZR U Unit) : Then (tailAt W z pos count size w s) R (fun a s => R = (.ok a, s)) ↔ TailSteps W z pos count size w s R := by
  rcases w with _ | w <;> simp only [tailAt, TailSteps]
  · exact endRecord_iff W false _ _ _ _ _ _ _
  · simp only [Val, large, sigEnd64, sigLoc64, Option.isSome_some]
    ways [endRecord_iff, Wv.lift_iff, fpWrite_iff]
theorem tail_iff (pos : Int) (s : Zip × U) (R : ZR U Unit) : Then (writeTail W pos s) R (fun a s => R = (.ok a, s)) ↔ TailSteps W s.1 pos s.1.files.length (pos - s.1.startDir) (firstWide s.1.files.length (pos - s.1.startDir) s.1.startDir) s R := by
  unfold writeTail
  rw [then_bind, Wv.self_iff, end64_eq, tailAt_iff]
theorem writeEnd_only : Only (fun (_ : Unit) => WriteEndSteps W) fun _ => writeEnd W := by
  intro a s R
  rw [then_run]
  simp only [writeEnd, WriteEndSteps]
  ways [directory_iff, fpTell_iff]
  have hd : ∀ (l : List Nat) (s : Zip × U) (k k' : Zip × U → Prop), (∀ s, k s ↔ k' s) → (DirectorySteps W l s R k ↔ DirectorySteps W l s R k') := by
    intro l s k k' h; rw [show k = k' from funext fun s => propext (h s)]
  refine hd _ _ _ _ fun s => fpTell_congr W fun pos s => ?_
  exact (tail_iff W pos s R).symm
/-- A closed archive stays as it is. One that is being written is a ValueError. Otherwise, if it was opened to write and something was changed, the directory is written with the lock, where the last member ends. After that, whatever the outcome is, the archive has no file any more and gives the file back by `_fpclose`, whose exception
takes the place of the outcome. -/
def CloseSteps (s : Zip × U) (R : ZR U Unit) : Prop :=
  if s.1.fp = none then Ret R () s
  else if s.1.writing = true then Err R (.valueError "Can't close the ZIP file while there is an open writing handle on it. Close the writing handle before closing the zip.") s
  else ∃ R1, (if s.1.mode ∈ [cs "w", cs "x", cs "a"] ∧ s.1.didModify = true then Locked W (fun s R => ToStart W s R fun s => WriteEndSteps W s R) s R1 else Ret R1 () s) ∧
    let z := R1.2.1
    match z.fp with
    | none => R = (R1.1, { z with fp := none }, R1.2.2)
    | some f => Then (fpclose W f ({ z with fp := none }, R1.2.2)) R fun _ s => R = (R1.1, s)
theorem close_only : Only (fun (_ : Unit) => CloseSteps W) fun _ => zClose W := by
  intro a s R
  rw [then_run]
  simp only [zClose, CloseSteps]
  ways []
  refine ite_iff Iff.rfl (ite_iff Iff.rfl ?_)
  rw [then_finally]
  have hb : ∀ R1 : ZR U Unit, (if s.1.mode ∈ [cs "w", cs "x", cs "a"] ∧ s.1.didModify = true then Locked W (fun s R => ToStart W s R fun s => WriteEndSteps W s R) s R1 else Ret R1 () s) ↔
      R1 = (if s.1.mode ∈ [cs "w", cs "x", cs "a"] ∧ s.1.didModify = true then withLock W (do
        let z ← self_
        if z.seekable = true then fpSeek W z.startDir none
        writeEnd W) else return () : Z U Unit) s := by
    intro R1
    by_cases h : s.1.mode ∈ [cs "w", cs "x", cs "a"] ∧ s.1.didModify = true
    · rw [if_pos h, if_pos h]
      refine locked_iff W _ _ (fun s R => ?_) s R1
      rw [then_run]
      unfold ToStart
      ways [fpSeek_iff]
      exact ite_iff (fpSeek_congr W fun s => (writeEnd_only W () s R).trans then_run) ((writeEnd_only W () s R).trans then_run)
    · rw [if_neg h, if_neg h]; exact Iff.rfl
  refine Iff.trans (exists_congr fun R1 => and_congr (hb R1) Iff.rfl) ?_
  rw [exists_eq_left]
  rcases ((if s.1.mode ∈ [cs "w", cs "x", cs "a"] ∧ s.1.didModify = true then withLock W (do
        let z ← self_
        if z.seekable = true then fpSeek W z.startDir none
        writeEnd W) else return () : Z U Unit) s) with ⟨r, z, u⟩
  dsimp only
  rcases hf : z.fp with _ | f <;> dsimp only <;> rw [then_bind, Wv.self_iff, then_bind, Wv.set_iff] <;> dsimp only <;> rw [hf] <;> dsimp only
  · rw [then_pure]; exact (then_last _ _).symm
  · exact then_congr fun _ s => (then_last _ _).symm
end
end PyLean.TextLibs.Zm
