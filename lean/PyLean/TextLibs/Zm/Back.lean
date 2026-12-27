import PyLean.TextLibs.Zm.Laws

/-! What is written is read again. The mirrored bodies run on one file in memory, or on one file of a disk; the crc and the clock are any. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within)

/-- `write` at the place of the file; a gap before it is filled with zeros -/
def memWrite (d : B) : M Mem Int := fun s => (.ok d.length, ⟨s.data.take s.pos ++ List.replicate (s.pos - s.data.length) 0 ++ d ++ s.data.drop (s.pos + d.length), s.pos + d.length⟩)
def noMod {U α : Type} : M U α := raise (.named "ModuleNotFoundError" "not here")
def osErr {U α : Type} (t : String) : M U α := raise (.named "OSError" t)
/-- What a file may be used for -/
structure Perm where
  read : Bool := true
  write : Bool := true
/-- `io.open(t, m)` of the one file that there is: the permissions that the mode needs are checked, and a mode with `w` empties it. An `x` is refused, since the file is there. -/
def openAs (p : Perm) (m : T) : M Mem Nat := fun s =>
  if m.contains 120 = true then (.error (.named "OSError" "[Errno 17] File exists"), s)
  else if ((m.contains 114 || m.contains 43) && !p.read) || ((m.contains 119 || m.contains 43) && !p.write) then (.error (.named "OSError" "[Errno 13] Permission denied"), s)
  else (.ok 0, if m.contains 119 = true then ⟨[], 0⟩ else ⟨s.data, 0⟩)
/-- One file, a crc and a clock. A file that may not be read refuses `read`. No path, no compressor and no environment variable is there. -/
def disk1 (crc : B → Int → Int) (now : List Int) (p : Perm := {}) : ZW Mem Unit Unit Unit where
  write _ d := memWrite d
  read _ n := if p.read = true then (mem false).read n else osErr "not readable"
  seek _ q w := (mem false).seek q w
  tell _ := (mem false).tell
  flush _ := pure ()
  truncate _ := fun s => (.ok (), ⟨s.data.take s.pos, s.pos⟩)
  close _ := pure ()
  canSeek _ := pure true
  look _ := pure 0
  nameOf _ := pure none
  reprF _ := pure []
  openF _ m := openAs p m
  fspath _ := pure []
  openP _ := noMod
  paths := { getcwd := pure [], splitroot := fun t => ([], [], t), join := fun a b => a ++ b, normpath := id, dirname := id, exists_ := fun _ => pure true, isdir := fun _ => pure true, makedirs := fun _ => pure (), mkdir := fun _ => pure (), isExists := fun _ => false }
  bufsize := 64
  enter := pure ()
  exit := pure ()
  isOS e := e.className == "OSError"
  isAttr e := e.className == "AttributeError"
  isBad e := e.className == "BadZipFile"
  isType e := e.className == "TypeError"
  os_os _ := rfl
  bad_os _ := (by decide : ("BadZipFile" == "OSError") = false)
  bad_bad _ := (by decide : ("BadZipFile" == "BadZipFile") = true)
  mods := {}
  make _ := noMod
  compress _ _ := noMod
  cflush _ := noMod
  crc := crc
  tail _ := noMod
  decompress _ _ _ := noMod
  deof _ := noMod
  dflush _ := noMod
  needs _ := noMod
  warn _ := pure ()
  print _ _ := pure ()
  decode _ _ := noMod
  os := posix
  filemode _ := []
  date := { epoch := pure none, int := fun _ => noMod, gmtime := fun _ => noMod, now := pure (), localtime := fun _ => pure now }
  from_ := { isPathLike := fun _ => false, fspath := fun p => pure p, stat := fun _ => noMod, localtime := fun _ => pure now, text := fun _ => [], dropDrive := fun t => pure t, normpath := fun t => pure t }
/-- `for name, data in members: z.writestr(name, data)` -/
def addEach {U O P Mt : Type} (W : ZW U O P Mt) : List (T × B) → Z U Unit
  | [] => pure ()
  | (n, d) :: r => do writestr W (.inl n) (.inr d) none none; addEach W r
/-- `with ZipFile(f, mode) as z: ...` with a file object, on the bytes `d` -/
def saved (W : ZW Mem Unit Unit Unit) (mode : T) (ms : List (T × B)) (d : B) : Py Unit × (Zip × Mem) :=
  (do zInit W { file := .obj 0, mode }; addEach W ms; zClose W : Z Mem Unit) ({}, ⟨d, 0⟩)
def loaded (W : ZW Mem Unit Unit Unit) (d : B) : Py Unit × (Zip × Mem) := zInit W { file := .obj 0, mode := cs "r" } ({}, ⟨d, 0⟩)
/-- What `z.read(i)` gives for each entry of the list -/
def contents (W : ZW Mem Unit Unit Unit) (s : Zip × Mem) : List (Py B) := s.1.files.map fun r => (zRead W (s.2.data.length + 2) (.info r) .none_ s).1
/-- The four bytes where each entry says that its header is -/
def marks (s : Zip × Mem) : List B := s.1.files.map fun r => ((s.2.data.drop (offsetOf s.1 r).toNat).take 4)
/-- A crc goes on over pieces, as `zlib.crc32` does, and fits in its field. -/
def CrcOk (crc : B → Int → Int) : Prop := (∀ a b x, crc (a ++ b) x = crc b (crc a x)) ∧ (∀ x, crc [] x = x) ∧ ∀ d, 0 ≤ crc d 0 ∧ crc d 0 < 2 ^ 32
/-- A date that the format has -/
def ClockOk (now : List Int) : Prop := ∃ y mo d h mi s, now = [y, mo, d, h, mi, s] ∧ 1980 ≤ y ∧ y ≤ 2107 ∧ 1 ≤ mo ∧ mo ≤ 12 ∧ 1 ≤ d ∧ d ≤ 31 ∧ 0 ≤ h ∧ h < 24 ∧ 0 ≤ mi ∧ mi < 60 ∧ 0 ≤ s ∧ s < 60
/-- A name that is a text without surrogates, that `ZipInfo` keeps as it is, and that has a length for its field -/
def NameOk (n : T) : Prop := (∀ c ∈ n, c ≤ 0x10FFFF ∧ UnicodeObj.isSurrogate c = false) ∧ sanitize posix n = n ∧ (n.flatMap UnicodeObj.utf8EncodeChar).length < 65536
/-- The archive has 64-bit records: too many members, or a directory that is or begins too far. -/
def Wide (s : Zip × Mem) : Prop := s.1.files.length > 65535 ∨ s.1.startDir > ZIP64_LIMIT ∨ (s.2.data.length : Int) - 22 - s.1.startDir > ZIP64_LIMIT
/-- An archive without 64-bit records has not the four bytes of a locator 20 bytes before its end record, in its directory or in the front. If there are 64-bit records and bytes in front, the place that the locator names has not by chance the four bytes of such a record. -/
def Clear (front : B) (s : Zip × Mem) : Prop := (¬Wide s → ((front ++ s.2.data).drop (front.length + s.2.data.length - 42)).take 4 ≠ sigLoc64) ∧ (Wide s → front ≠ [] → ((front ++ s.2.data).drop (s.2.data.length - 98)).take 4 ≠ sigEnd64)
/-- Members written with `writestr`, then read: the names in the order in which they were written, also names that are there twice, the contents of each, and each entry points at a local header, also when bytes are put in front of the archive. Only stored members; the members can have any size, so that this is also about archives with 64-bit records. `extra` is what the law asks of the front and the archive. -/
def BackLaw (extra : B → Zip × Mem → Prop) : Prop := ∀ (crc : B → Int → Int) (now : List Int) (ms : List (T × B)) (front : B), CrcOk crc → ClockOk now → (∀ p ∈ ms, NameOk p.1 ∧ ∀ x ∈ p.2, x < 256) → (∀ x ∈ front, x < 256) →
  let a := saved (disk1 crc now) (cs "w") ms []
  front.length + a.2.2.data.length < 2 ^ 63 → extra front a.2 → a.1 = .ok () ∧
  let s := loaded (disk1 crc now) (front ++ a.2.2.data)
  s.1 = .ok () ∧ namesOf s.2.1 = ms.map (·.1) ∧ contents (disk1 crc now) s.2 = ms.map (fun p => .ok p.2) ∧ marks s.2 = ms.map fun _ => sigFile
/-- Members that are appended: the archive has the earlier ones and then the new ones. -/
def AppendLaw (extra : B → Zip × Mem → Prop) : Prop := ∀ (crc : B → Int → Int) (now : List Int) (ms ns : List (T × B)), CrcOk crc → ClockOk now → (∀ p ∈ ms ++ ns, NameOk p.1 ∧ ∀ x ∈ p.2, x < 256) →
  let a := saved (disk1 crc now) (cs "w") ms []
  let b := saved (disk1 crc now) (cs "a") ns a.2.2.data
  b.2.2.data.length < 2 ^ 63 → extra [] a.2 → extra [] b.2 → a.1 = .ok () ∧ b.1 = .ok () ∧
  let s := loaded (disk1 crc now) b.2.2.data
  s.1 = .ok () ∧ namesOf s.2.1 = (ms ++ ns).map (·.1) ∧ contents (disk1 crc now) s.2 = (ms ++ ns).map fun p => .ok p.2
def BackAll : Prop := BackLaw fun _ _ => True
def BackClear : Prop := BackLaw Clear
def AppendClear : Prop := AppendLaw Clear
/-- `ZipFile(path, 'a')`, whatever may be done with the file: if it opens the file, the file has the bytes that it had. -/
def KeepLaw : Prop := ∀ (crc : B → Int → Int) (now : List Int) (p : Perm) (d : B), let r := zInit (disk1 crc now p) { file := .name (cs "z"), mode := cs "a" } ({}, ⟨d, 0⟩); r.1 = .ok () → r.2.2.data = d

theorem small_crc : CrcOk (fun d x => if d = [] then x else 0) := by
  refine ⟨fun a b x => ?_, fun x => rfl, fun d => ?_⟩
  · by_cases ha : a = [] <;> by_cases hb : b = [] <;> simp [ha, hb]
  · by_cases hd : d = [] <;> simp [hd]
/-- The name is the four bytes of a locator and 16 more, and nothing is behind it in the directory. -/
def trap : T := [80, 75, 6, 7] ++ List.replicate 16 97
theorem back_not : ¬BackAll := by
  intro h
  have := h (fun d x => if d = [] then x else 0) [2020, 1, 2, 3, 4, 6] [(trap, [120])] [] small_crc ⟨2020, 1, 2, 3, 4, 6, rfl, by decide⟩
    (by intro p hp; rw [List.mem_singleton] at hp; subst hp; exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide⟩) (by simp) (by decide +kernel) trivial
  exact absurd this.2.1 (by decide +kernel)
/-- The file may be written and not be read: the modes `r+b` and `w+b` are refused, and `wb` empties it. -/
theorem keep_not : ¬KeepLaw := fun h => absurd (h (fun _ _ => 0) [] { read := false } [1] (by decide +kernel)) (by decide +kernel)
/-- With a file that may be read, nothing is lost. -/
example : (saved (disk1 (fun _ _ => 0) [2020, 1, 2, 3, 4, 6]) (cs "a") [([98], [2])] (saved (disk1 (fun _ _ => 0) [2020, 1, 2, 3, 4, 6]) (cs "w") [([97], [1])] []).2.2.data).1 = .ok () := by decide +kernel
/-- Two members, one with the name of the other, and bytes in front: the outcome of the law for one input, run in Lean -/
example : let W := disk1 (fun d x => if d = [] then x else 0) [2020, 1, 2, 3, 4, 6]
    let s := loaded W ([1, 2, 3] ++ (saved W (cs "a") [([97], [2, 2])] (saved W (cs "w") [([97], [1]), ([98], [])] []).2.2.data).2.2.data)
    s.1 = .ok () ∧ namesOf s.2.1 = [[97], [98], [97]] ∧ contents W s.2 = [.ok [1], .ok [], .ok [2, 2]] ∧ marks s.2 = [sigFile, sigFile, sigFile] := by decide +kernel
end PyLean.TextLibs.Zm
