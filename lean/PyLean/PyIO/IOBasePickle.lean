import PyLean.PyIO.Deleg

/-!
`_PyIOBase_cannot_pickle` (iobase.c:249-255), the `__getstate__` of the C `FileIO`
(fileio.c:1274), `BufferedReader`/`BufferedWriter`/`BufferedRandom` (bufferedio.c:2572, :2631,
:2748) and `TextIOWrapper` (textio.c:3504), over every class name. The name is the type's
`tp_name` as code points (`UnicodeObj.Str`): a heap type's `__name__`, or `_io.<Name>`.
-/

namespace PyLean.PyIO.IOBP

open PyLean

/-- `_PyType_Name`, Objects/typeobject.c:1542-1554: the part after the last `.` of `tp_name`
(`strrchr`; in UTF-8 the byte `0x2E` is only ever `.`). -/
def lastSeg : List Nat → List Nat
  | [] => []
  | c :: cs => if 46 ∈ cs then lastSeg cs else if c = 46 then cs else c :: cs

/-- UTF-8 length of a code point. -/
def utf8Len (c : Nat) : Nat :=
  if c < 0x80 then 1 else if c < 0x800 then 2 else if c < 0x10000 then 3 else 4

def utf8Size (s : List Nat) : Nat := (s.map utf8Len).sum

/-- `%.100s` of a valid UTF-8 string with no NUL (`unicode_fromformat_write_utf8`,
Objects/unicodeobject.c:2623-2653): at most `p` bytes, and a character cut by the limit is
dropped (the decoder runs with `consumed` when the limit is reached, :2637-2644). -/
def truncUtf8 : List Nat → Nat → List Nat
  | [], _ => []
  | c :: cs, p => if utf8Len c ≤ p then c :: truncUtf8 cs (p - utf8Len c) else []

/-- The message of `_PyIOBase_cannot_pickle` for a type named `tp`. -/
def cMsg (tp : List Nat) : String :=
  "cannot pickle '" ++ FIO.strOf (truncUtf8 (lastSeg tp) 100) ++ "' instances"

/-- `_PyIOBase_cannot_pickle(self, args)`, iobase.c:249-255: always `TypeError`. -/
def cannotPickle (tp : List Nat) : Py Val := .error (.typeError (cMsg tp))

theorem lastSeg_noDot : ∀ s : List Nat, 46 ∉ lastSeg s := by
  intro s
  induction s with
  | nil => simp [lastSeg]
  | cons c cs ih =>
    simp only [lastSeg]
    split
    · exact ih
    · rename_i h
      split
      · exact h
      · rename_i hc; simp only [List.mem_cons, not_or]; exact ⟨fun e => hc e.symm, h⟩

theorem lastSeg_suffix : ∀ s : List Nat, lastSeg s <:+ s := by
  intro s
  induction s with
  | nil => simp [lastSeg]
  | cons c cs ih =>
    simp only [lastSeg]
    split
    · exact ih.trans (List.suffix_cons c cs)
    · split
      · exact List.suffix_cons c cs
      · exact List.suffix_refl _

theorem lastSeg_of_noDot : ∀ s : List Nat, 46 ∉ s → lastSeg s = s := by
  intro s
  induction s with
  | nil => simp [lastSeg]
  | cons c cs ih =>
    intro h
    simp only [List.mem_cons, not_or] at h
    simp [lastSeg, h.2, Ne.symm h.1]

/-- After the last `.`: a name `pre ++ "." ++ seg` with no `.` in `seg` gives `seg`, whatever
`pre` is (dots included). -/
theorem lastSeg_dotted (s : List Nat) (hs : 46 ∉ s) : ∀ pre : List Nat, lastSeg (pre ++ 46 :: s) = s := by
  intro pre
  induction pre with
  | nil => simp [lastSeg, hs]
  | cons c cs ih =>
    simp only [List.cons_append, lastSeg]
    rw [if_pos (by simp), ih]

theorem truncUtf8_spec : ∀ (s : List Nat) (p : Nat),
    truncUtf8 s p <+: s ∧ utf8Size (truncUtf8 s p) ≤ p ∧ (utf8Size s ≤ p → truncUtf8 s p = s) ∧
    (∀ c rest, s = truncUtf8 s p ++ c :: rest → p < utf8Size (truncUtf8 s p) + utf8Len c) := by
  intro s
  induction s with
  | nil => intro p; simp [truncUtf8, utf8Size]
  | cons c cs ih =>
    intro p
    simp only [truncUtf8]
    by_cases hc : utf8Len c ≤ p
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := ih (p - utf8Len c)
      refine ⟨List.cons_prefix_cons.mpr ⟨rfl, h1⟩, ?_, ?_, ?_⟩
      · simp [utf8Size] at h2 ⊢; omega
      · intro hs; simp [utf8Size] at hs; rw [h3 (by simp [utf8Size]; omega)]
      · intro d rest hs
        simp only [List.cons_append, List.cons.injEq, true_and] at hs
        have := h4 d rest hs
        simp [utf8Size] at this ⊢; omega
    · simp only [hc, ↓reduceIte]
      refine ⟨List.nil_prefix, by simp [utf8Size], ?_, ?_⟩
      · intro hs; simp [utf8Size] at hs; omega
      · intro d rest hs
        simp only [List.nil_append, List.cons.injEq] at hs
        obtain ⟨rfl, -⟩ := hs
        simp [utf8Size]; omega

/-- `__getstate__` of every C `FileIO`, `Buffered*` and `TextIOWrapper` and their subclasses
(`_PyIOBase_cannot_pickle`, iobase.c:249-255) raises `TypeError("cannot pickle 'N' instances")`
for every type name `tp`, where `N` is the `%.100s` of `_PyType_Name`, the part `seg` of
`tp` after its last `.` (all of `tp` when it has none):
* for every name `pre ++ "." ++ seg` with no `.` in `seg` (any `pre`, dots included), the
  message is exactly `"cannot pickle '" ++ truncUtf8 seg 100 ++ "' instances"`, and for a
  name with no `.` it is that of the whole name;
* `N` is a prefix of that part, and is all of it when it is at most 100 bytes of UTF-8;
* is at most 100 bytes, and stops before the first character that would not fit (a character
  is never cut);
`_pyio`'s `_BufferedIOMixin.__getstate__` (_pyio.py:850-851) raises `TypeError` too, with
`f"cannot pickle {name!r} object"` (no truncation, no `.` stripping). -/
def IOBasePickleC : Prop := ∀ tp : List Nat,
  let seg := lastSeg tp
  let n := truncUtf8 seg 100
  cannotPickle tp = .error (.typeError ("cannot pickle '" ++ FIO.strOf n ++ "' instances")) ∧
  seg <:+ tp ∧ 46 ∉ seg ∧ (46 ∉ tp → seg = tp) ∧
  n <+: seg ∧ utf8Size n ≤ 100 ∧ (utf8Size seg ≤ 100 → n = seg) ∧
  (∀ c rest, seg = n ++ c :: rest → 100 < utf8Size n + utf8Len c) ∧
  (∃ e, Dlg.Mix.getstate tp = .error e ∧ e.cls = "TypeError") ∧
  (∀ pre s, 46 ∉ s → cannotPickle (pre ++ 46 :: s) =
    .error (.typeError ("cannot pickle '" ++ FIO.strOf (truncUtf8 s 100) ++ "' instances"))) ∧
  (46 ∉ tp → cannotPickle tp = .error (.typeError ("cannot pickle '" ++ FIO.strOf (truncUtf8 tp 100) ++ "' instances")))

theorem iobasePickleC_proven : IOBasePickleC := by
  intro tp
  obtain ⟨h1, h2, h3, h4⟩ := truncUtf8_spec (lastSeg tp) 100
  refine ⟨rfl, lastSeg_suffix tp, lastSeg_noDot tp, lastSeg_of_noDot tp, h1, h2, h3, h4,
    ⟨_, rfl, rfl⟩, fun pre s hs => ?_, fun h => ?_⟩
  · simp only [cannotPickle, cMsg, lastSeg_dotted s hs pre]
  · simp only [cannotPickle, cMsg, lastSeg_of_noDot tp h]

end PyLean.PyIO.IOBP
