import PyLean.TextLibs.Os.Paths

/-! What is made by _fscodec and _create_environ_mapping, and then used: by the laws of Os/Paths.lean this is the same for every function -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- fsencode or fsdecode, of a pair that is just made -/
def useCodec (p : M ((V → M V) × (V → M V))) (encode : Bool) (x : V) : M V := do let q ← p; if encode = true then q.1 x else q.2 x
theorem useCodec_only {p} (L : FscodecLaw p) (b x w s) : useCodec p b x w s = useCodec fscodec b x w s := by
  have h1 := L w s; have h2 := fscodec_here w s
  unfold useCodec; simp only [bind_run]
  rcases hr : w.ask "sys.getfilesystemencoding" [] s with ⟨e | a, s1⟩
  · rw [h1.1 _ _ hr, h2.1 _ _ hr]
  · have h1 := h1.2 _ _ hr; have h2 := h2.2 _ _ hr
    rcases hq : w.ask "sys.getfilesystemencodeerrors" [] s1 with ⟨e | c, s2⟩
    · rw [h1.1 _ _ hq, h2.1 _ _ hq]
    · obtain ⟨f, g, q, a1, a2⟩ := h1.2 _ _ hq; obtain ⟨f', g', q', b1, b2⟩ := h2.2 _ _ hq
      rw [q, q']; simp only [then_ok, ite_run]
      rw [fsencode_iff.1 (a1 x w s2), fsencode_iff.1 (b1 x w s2), fsdecode_iff.1 (a2 x w s2), fsdecode_iff.1 (b2 x w s2)]
/-- One of the five things that _Environ gets: the table, or what one of the functions gives for x -/
def useMapping (p : M Env5) (i : Nat) (x : V) : M V := do let m ← p; match i with | 0 => pure m.data | 1 => m.encodekey x | 2 => m.decodekey x | 3 => m.encodevalue x | _ => m.decodevalue x
theorem useMapping_only {p} (L : CreateMappingLaw p) (i x w s) : useMapping p i x w s = useMapping createMapping i x w s := by
  have h1 := L w s; have h2 := createMapping_here w s
  unfold useMapping; simp only [bind_run]
  cases hn : s.attrs (cs ("os." ++ "name")) with
  | none => rw [h1.1 hn, h2.1 hn]
  | some n =>
    have h1 := h1.2 _ hn; have h2 := h2.2 _ hn
    by_cases c : n = .str (cs "nt")
    · have h1 := h1.1 c; have h2 := h2.1 c
      cases he : s.attrs (cs ("os." ++ "environ")) with
      | none => rw [h1.1 he, h2.1 he]
      | some e =>
        have h1 := h1.2 _ he; have h2 := h2.2 _ he
        rcases hr : w.ask "items" [e] s with ⟨x | l, s1⟩
        · rw [h1.1 _ _ hr, h2.1 _ _ hr]
        · have h1 := h1.2 _ _ hr; have h2 := h2.2 _ _ hr
          cases hl : l.members with
          | none => rw [h1.2 hl, h2.2 hl]
          | some l =>
            have h1 := h1.1 _ hl _ ((pairsOf_iff (Key := fun k s z => UpperKey k w s z) (key := upperKey) (fun _ _ _ => upperKey_iff) _ _ _).2 rfl); have h2 := h2.1 _ hl _ ((pairsOf_iff (Key := fun k s z => UpperKey k w s z) (key := upperKey) (fun _ _ _ => upperKey_iff) _ _ _).2 rfl)
            rcases hp : pairsOf upperKey l [] w s1 with ⟨x | d, s2⟩
            · rw [h1.1 _ _ hp, h2.1 _ _ hp]
            · obtain ⟨m, q, a0, a⟩ := h1.2 _ _ hp; obtain ⟨m', q', b0, b⟩ := h2.2 _ _ hp
              rw [q, q']; simp only [then_ok]
              obtain ⟨a1, a2, a3, a4⟩ := a x w s2; obtain ⟨b1, b2, b3, b4⟩ := b x w s2
              split
              · rw [a0, b0]
              · rw [upperKey_iff.1 a1, upperKey_iff.1 b1]
              · rw [a2, b2]
              · rw [checkStr_iff.1 a3, checkStr_iff.1 b3]
              · rw [a4, b4]
    · have h1 := h1.2 c; have h2 := h2.2 c
      rcases hr : w.ask "sys.getfilesystemencoding" [] s with ⟨x | c, s1⟩
      · rw [h1.1 _ _ hr, h2.1 _ _ hr]
      · have h1 := h1.2 _ _ hr; have h2 := h2.2 _ _ hr
        cases he : s1.attrs (cs ("os." ++ "environ")) with
        | none => rw [h1.1 he, h2.1 he]
        | some e =>
          obtain ⟨m, q, a0, a⟩ := h1.2 _ he; obtain ⟨m', q', b0, b⟩ := h2.2 _ he
          rw [q, q']; simp only [then_ok]
          obtain ⟨a1, a2, a3, a4⟩ := a x w s1; obtain ⟨b1, b2, b3, b4⟩ := b x w s1
          split
          · rw [a0, b0]
          · rw [encodeStr_iff.1 a1, encodeStr_iff.1 b1]
          · rw [a2, b2]
          · rw [encodeStr_iff.1 a3, encodeStr_iff.1 b3]
          · rw [a4, b4]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
