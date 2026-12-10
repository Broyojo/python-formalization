import PyLean.ImportSys.ZipProps

/-!
Refuted properties of `_read_directory`'s zip64 handling (`Lib/zipimport.py:448-491`,
CPython 3.15.2). Reproducers: `bugs/importsys-zip64-extra-trailing-data.yaml`,
`bugs/importsys-zip64-extra-missing-value.yaml`.
-/

namespace PyLean.ImportSys.Zip

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-- A zip64 extended-information block (APPNOTE 4.5.3): header id `0x0001`, data size `8 * k`,
then `k` little-endian 8-byte values. -/
def z64Block (vals : List Nat) : Bytes :=
  [1, 0] ++ Pyc.toLE 2 (8 * vals.length) ++ vals.flatMap (Pyc.toLE 8)

/-- The zip64 block is read on its own: whatever follows it in the central-directory record (a
further extra block, or the file comment, which `:421-422` reads together with the extra field)
does not change the sizes and offset `_read_directory` takes from it. The extra field is a
sequence of self-sized blocks (APPNOTE 4.5.1) and the comment is a separate field (4.3.12);
`zipfile` reads such records. -/
def Zip64ExtraLocal : Prop :=
  ∀ (a : UStr) (fs ds fo fuel : Nat) (vals : List Nat) (rest : Bytes),
    vals.length ≤ 3 → (∀ v ∈ vals, v < 2 ^ 64) →
    zip64Extra a fs ds fo (fuel + 1) (z64Block vals ++ rest) =
      zip64Extra a fs ds fo (fuel + 1) (z64Block vals)

/-- A one-value zip64 block for the file size, followed by the two-byte comment `cm`: rejected
with `can't read header extra`, while the block alone gives size 6. `:463` measures
`len(extra_data)`, all the data left, instead of the block's `size`. -/
theorem zip64ExtraLocal_refuted : ¬ Zip64ExtraLocal := by
  intro h
  have := h (u "a") MAX_UINT32 0 0 1 [6] [99, 109] (by decide) (by decide)
  have h1 : zip64Extra (u "a") MAX_UINT32 0 0 (1 + 1) (z64Block [6] ++ [99, 109]) =
      .error (hdrErr (u "a")) := by rfl
  have h2 : zip64Extra (u "a") MAX_UINT32 0 0 (1 + 1) (z64Block [6]) = .ok (6, 0, 0) := by rfl
  rw [h1, h2] at this
  cases this

/-- The 116-byte archive of `bugs/importsys-zip64-extra-missing-value.yaml`: one stored entry
`m.py`, whose central-directory size is `0xffffffff` and whose zip64 block holds no value. -/
def emptyZip64Archive : Bytes :=
  [80, 75, 3, 4, 20, 0, 0, 0, 0, 0, 0, 0, 33, 0, 59, 137, 246, 139, 6, 0, 0, 0, 6, 0, 0, 0, 4, 0,
   0, 0, 109, 46, 112, 121, 120, 32, 61, 32, 49, 10, 80, 75, 1, 2, 45, 0, 45, 0, 0, 0, 0, 0, 0, 0,
   33, 0, 59, 137, 246, 139, 6, 0, 0, 0, 255, 255, 255, 255, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 109, 46, 112, 121, 1, 0, 0, 0, 80, 75, 5, 6, 0, 0, 0, 0, 1, 0, 1, 0, 54, 0, 0, 0,
   40, 0, 0, 0, 0, 0]

/-- For an archive that is a regular file, `_read_directory` fails only with `ZipImportError`
(every malformation check of `:296-523` raises it) or the `EOFError` of a truncated
central-directory header (`:387`, `:397`): no internal error leaks out of the parser. (The
caller `zipimporter._get_files` catches exactly `ZipImportError`, `:223`.) Fuel: the loop reads
at least 46 bytes a step, so `len(data) + 1` steps are enough. -/
def ReadDirErrors : Prop :=
  ∀ (d : Bytes) (a : UStr) (st : UStr → PyE Ext.Stat) (e : Exc), (∀ b ∈ d, b < 256) →
    readDirectory ⟨fun _ => .ok (ZFile.ofBytes d), st, d.length + 1⟩ a = .error e →
    e.cls = "ZipImportError" ∨ e.cls = "EOFError"

set_option maxRecDepth 100000 in
/-- The archive above: `values.pop(0)` on the empty value list raises
`IndexError('pop from empty list')` (`:476`). -/
theorem readDirErrors_refuted : ¬ ReadDirErrors := by
  intro h
  have := h emptyZip64Archive (u "a") (fun _ => .error Exc.fuel) IndexErr (by decide) (by rfl)
  revert this
  decide

end PyLean.ImportSys.Zip
