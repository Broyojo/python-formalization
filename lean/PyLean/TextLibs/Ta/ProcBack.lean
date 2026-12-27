import PyLean.TextLibs.Ta.ProcSteps

/-!
The statements about reading the next member, each as the only function with these steps, and the way back through long names and pax, which has no proof.
-/

namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Ret Err run_iff)

section
variable {U F : Type} (W : RW U)
def BuiltinSpec (f : TI F → TM U (TI F)) : Prop := Only (fun t s R => BuiltinIs W t s (Ret R) (Err R)) f
def LongNameSpec (f : TM U (TI F) × TI F → TM U (TI F)) : Prop := Only (fun a s R => LongIs W a.1 a.2 s (Ret R) (Err R)) f
def SparseSpec (f : Nat × TI F → TM U (TI F)) : Prop := Only (fun a s R => SparseIs W a.1 a.2 s (Ret R) (Err R)) f
def ProcPaxSpec (f : TM U (TI F) × TI F → TM U (TI F)) : Prop := Only (fun a s R => PaxIs W a.1 a.2 s (Ret R) (Err R)) f
def S10Spec (f : TI F → TM U (TI F)) : Prop := Only (fun n s R => S10Is W n s (Ret R) (Err R)) f
def MemberSpec (f : Nat × TM U (TI F) × TI F → TM U (TI F)) : Prop := Only (fun a s R => MemberIs W a.1 a.2.1 a.2.2 s (Ret R) (Err R)) f
def FromSpec (f : Nat × Nat × Bool → TM U (TI F)) : Prop := Only (fun a s R => FromIs W a.1 a.2.1 a.2.2 s (Ret R) (Err R)) f
def FromTopSpec (f : Nat × Nat → TM U (TI F)) : Prop := Only (fun a s R => FromIs W a.1 a.2 true s (Ret R) (Err R)) f
theorem builtin_spec : BuiltinSpec (F := F) W (procBuiltin W) := fun _ _ _ => by rw [run_iff]; exact builtin_iff W
theorem longName_spec : LongNameSpec (F := F) W fun a => procLong W a.1 a.2 := fun _ _ _ => by rw [run_iff]; exact procLong_iff W
theorem sparse_spec : SparseSpec (F := F) W fun a => procSparse W a.1 a.2 := fun _ _ _ => by rw [run_iff]; exact procSparse_iff W
theorem procPax_spec : ProcPaxSpec (F := F) W fun a => procPax W a.1 a.2 := fun _ _ _ => by rw [run_iff]; exact procPax_iff W
theorem s10_spec : S10Spec (F := F) W (sparse10 W) := fun _ _ _ => by rw [run_iff]; exact s10_iff W
theorem member_spec : MemberSpec (F := F) W fun a => procMember W a.1 a.2.1 a.2.2 := fun _ _ _ => by rw [run_iff]; exact member_iff W
theorem from_spec : FromSpec (F := F) W fun a => fromTar W a.1 (a.2.1 + 1) a.2.2 := fun _ _ _ => by rw [run_iff]; exact from_iff W
theorem fromTop_spec : FromTopSpec (F := F) W fun a => fromtarfile W a.1 (a.2 + 1) := fun _ _ _ => by rw [run_iff]; exact from_iff W
end

/-! ### There and back, with long names and pax -/

/-- A file with these bytes; the state is its position. -/
def byteFile (txt : Txt) (b : B) : RW Nat where
  read n p := let r := if n < 0 then b.drop p else (b.drop p).take n.toNat; (.ok r, p + r.length)
  tell p := (.ok (p : Int), p)
  txt := txt
  intB _ := .error (.valueError "")
/-- What is used of the codecs of CPython and of int and str -/
structure RealText (W : Txt) (e er : T) : Prop where
  bytes : (W.codec e er).Bytes
  /-- the encoding of the archive agrees with ASCII -/
  low : ∀ b : B, (∀ c ∈ b, c < 128) → W.dec e er b = .ok b
  encLow : ∀ s : T, (∀ c ∈ s, c < 128) → W.enc e er s = .ok s
  ascii : ∀ s, W.enc asciiT strictT s = if s.all (· < 128) = true then .ok s else .error (.named "UnicodeEncodeError" "")
  replace : ∀ s, ∃ b, W.enc asciiT replaceT s = .ok b ∧ (∀ c ∈ b, c < 128) ∧ (s.all (· < 128) = true → b = s) ∧ (0 ∉ s → 0 ∉ b)
  utf8 : ∀ s b, W.enc utf8T strictT s = .ok b → (∀ c ∈ b, c < 256) ∧ W.dec utf8T strictT b = .ok s
  utf8low : ∀ s : T, s.all (· < 128) = true → W.enc utf8T strictT s = .ok s
  /-- up to 4300 digits, the limit that CPython has by default -/
  str : ∀ n : Nat, n < 10 ^ 4300 → W.str (.int n) = .ok (dec10 n)
  int : ∀ n : Nat, n < 10 ^ 4300 → W.int (dec10 n) = .ok (n : Int)
/-- A text that can be written and read: no character 0; in the GNU format with the encoding of the archive, in pax with UTF-8; at most 2^30 bytes, so that the length of a long name or of all records fits into the eleven octal digits of their own header -/
def TextOk (W : Txt) (e er : T) (fmt : Int) (s : T) : Prop := 0 ∉ s ∧ if fmt = 1 then ∃ b, W.enc e er s = .ok b ∧ 0 ∉ b ∧ W.dec e er b = .ok s ∧ b.length ≤ 2 ^ 30 else ∃ b, W.enc utf8T strictT s = .ok b ∧ b.length ≤ 2 ^ 30
/-- A member without pax_headers of its own, written by tobuf in the GNU format or in pax and read by fromtarfile, is the same but for its checksum, the low bits of its mode, the pax_headers and where it stands; the offset of the archive is behind its data. In the GNU format the first 100 bytes of a long name must be text by themselves (gh-162741). -/
def LongBack (F : Type) : Prop := ∀ (W : Txt) (e er : T) (fmt : Int) (t : TI F) (mode uid gid mtime : Int) (uname gname : T), fmt = 1 ∨ fmt = 2 → RealText W e er →
  t.mode = some mode → t.uid = some uid → t.gid = some gid → t.mtime = .int mtime → t.uname = some uname → t.gname = some gname → t.pax = [] →
  TextOk W e er fmt (nameOut t.type t.name) → TextOk W e er fmt t.linkname → TextOk W e er fmt uname → TextOk W e er fmt gname → (fmt = 1 → ∀ x ∈ [uname, gname], ∃ b, W.enc e er x = .ok b ∧ b.length ≤ 32) →
  (fmt = 1 → ∀ x ∈ [nameOut t.type t.name, t.linkname], ∀ b, W.enc e er x = .ok b → ∃ s, W.dec e er (b.take 100) = .ok s) →
  0 ≤ t.size → (if fmt = 1 then InField 8 1 uid ∧ InField 8 1 gid ∧ InField 12 1 t.size ∧ InField 12 1 mtime else 0 ≤ uid ∧ 0 ≤ gid ∧ t.size < 10 ^ 4300 ∧ uid < 10 ^ 4300 ∧ gid < 10 ^ 4300 ∧ InField 12 0 mtime) → (isDevB t.type = true → InField 8 fmt t.devmajor ∧ InField 8 fmt t.devminor) →
  t.type.length = 1 → (∀ c ∈ t.type, c < 256) → t.type ∉ ([[83], [76], [75], [120], [103], [88]] : List B) → (t.type ≠ [53] → t.name.getLast? ≠ some 47) →
  ∃ b, tobuf W t fmt e er = .ok b ∧ ∃ (n : TI F) (p : Nat), fromtarfile (byteFile W b) 1 3 (⟨0, [], e, er⟩, 0) = (.ok n, ⟨b.length + (if DataType t.type then (t.size + 511) / 512 * 512 else 0), [], e, er⟩, p) ∧
    (if t.type = [53] then bare n.name = bare t.name else n.name = t.name) ∧ n = { n with mode := some (mode % 4096), uid := some uid, gid := some gid, size := t.size, mtime := .int mtime, type := t.type, linkname := t.linkname, uname := some uname, gname := some gname, devmajor := if isDevB t.type = true then t.devmajor else 0, devminor := if isDevB t.type = true then t.devminor else 0, offset := 0, offsetData := b.length, sparse := none, tarfile := none, structs := none, linkTarget := none }
end PyLean.TextLibs.Ta
