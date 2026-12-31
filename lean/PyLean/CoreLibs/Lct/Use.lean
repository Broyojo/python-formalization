import PyLean.CoreLibs.Lct.Proofs

/-! The laws of Lct leave one answer: on a table, a function that has the law gives what the mirror gives. For the two iterators this is said of what the calls answer, one after another. -/

namespace PyLean.CoreLibs.Lct
variable {F : Fns} (q : Law F)
include q
theorem removeColumns_det {m : Mem} {fuel : Nat} {first : Int} {t : Table} (L : Laid m fuel first t) : F.removeColumns m fuel (bytes t).length = removeColumns_ m fuel (bytes t).length := (q.removeColumns m fuel first t L).trans (law.removeColumns m fuel first t L).symm
theorem noLine_det (b : Nat) : F.noLine b = noLine_ b := Bool.eq_iff_iff.2 ((q.noLine b).trans (law.noLine b).symm)
theorem atEnd_det (r : Range) : F.atEnd r = atEnd_ r := Bool.eq_iff_iff.2 ((q.atEnd r).trans (law.atEnd r).symm)
theorem codeRange_det (c : Code) : F.codeRange c = codeRange_ c := by rw [q.codeRange, q.initRange]; rfl
theorem newLines_det (c : Code) : F.newLines c = newLines_ c := by rw [q.newLines, codeRange_det q]; rfl
theorem newPositions_det (c : Code) : F.newPositions c = newPositions_ c := by rw [q.newPositions, codeRange_det q]; rfl
theorem previous_det {m : Mem} {fuel : Nat} {first : Int} {done rest : Table} (L : Laid m fuel first (done ++ rest)) : F.previous m fuel (at_ first (size (done ++ rest)) done) = previous_ m fuel (at_ first (size (done ++ rest)) done) := by
  rcases Nat.lt_or_ge 1 done.length with h | h
  · have nz : done ≠ [] := by intro z; simp [z] at h
    have e : done = done.dropLast ++ [done.getLast nz] := (List.dropLast_concat_getLast nz).symm
    have b : done.dropLast ≠ [] := by intro z; rw [z] at e; rw [e] at h; simp at h
    exact ((q.previous m fuel first done rest L).2 _ _ b e).trans ((law.previous m fuel first done rest L).2 _ _ b e).symm
  · exact ((q.previous m fuel first done rest L).1 h).trans ((law.previous m fuel first done rest L).1 h).symm
theorem next_det {m : Mem} {fuel : Nat} {first : Int} {done rest : Table} (L : Laid m fuel first (done ++ rest)) : F.next m fuel (at_ first (size (done ++ rest)) done) = next_ m fuel (at_ first (size (done ++ rest)) done) := by
  cases rest with
  | nil => exact ((q.next m fuel first done [] L).1 rfl).trans ((law.next m fuel first done [] L).1 rfl).symm
  | cons c r => exact ((q.next m fuel first done _ L).2 c r rfl).trans ((law.next m fuel first done _ L).2 c r rfl).symm
omit q in
/-- Each byte of the code has its entry. -/
theorem find : ∀ (t before : Table) (a : Int), width before ≤ a → a < width (before ++ t) → ∃ done c rest, before ++ t = done ++ c :: rest ∧ width done ≤ a ∧ a < width (done ++ [c])
  | [], before, a, h, h' => by simp at h'; omega
  | c :: t, before, a, h, h' => by
    by_cases k : a < width (before ++ [c])
    · exact ⟨before, c, t, rfl, h, k⟩
    · obtain ⟨d, x, r, e, g⟩ := find t (before ++ [c]) a (by omega) (by simpa using h')
      exact ⟨d, x, r, by rw [← e]; simp, g⟩
omit q in
theorem isLine_one {first : Int} {t : Table} {a x y : Int} (h : 0 ≤ a) (hx : IsLine first t a x) (hy : IsLine first t a y) : x = y := by
  by_cases k : width t ≤ a
  · rw [hx.2 k, hy.2 k]
  · obtain ⟨d, c, r, e, g1, g2⟩ := find t [] a h (by simpa using Int.not_le.1 k)
    rw [hx.1 d c r e g1 g2, hy.1 d c r e g1 g2]
theorem check_det {m : Mem} {fuel : Nat} {first : Int} {t from_ to_ : Table} (a : Int) (L : Laid m fuel first t) (e : t = from_ ++ to_) : F.check m fuel a (at_ first (size t) from_) = check_ m fuel a (at_ first (size t) from_) := by
  obtain ⟨x1, x2, x3⟩ := q.check m fuel first t from_ to_ a L e; obtain ⟨y1, y2, y3⟩ := law.check m fuel first t from_ to_ a L e
  by_cases h : a < 0
  · exact (x1 h).trans (y1 h).symm
  by_cases k : width t ≤ a
  · exact (x3 (by omega) k).trans (y3 (by omega) k).symm
  · obtain ⟨d, c, r, e', g1, g2⟩ := find t [] a (by show (0 : Int) ≤ a; omega) (by simpa using Int.not_le.1 k)
    exact (x2 d c r e' g1 g2).trans (y2 d c r e' g1 g2).symm
theorem addr2Line_det {fuel : Nat} {c : Code} {t : Table} (a : Int) (h : Has c fuel t) : F.addr2Line fuel c a = addr2Line_ fuel c a := by
  obtain ⟨x1, x2, x3⟩ := q.addr2Line fuel c t a h; obtain ⟨y1, y2, y3⟩ := law.addr2Line fuel c t a h
  by_cases k : a < 0
  · exact (x1 k).trans (y1 k).symm
  cases e : c.lines with
  | some g => exact (x2 g (by omega) e).trans (y2 g (by omega) e).symm
  | none => exact isLine_one (by omega) (x3 (by omega) e) (y3 (by omega) e)
theorem safeAddr2Line_det {fuel : Nat} {c : Code} {t : Table} (a : Int) (h : Has c fuel t) : F.safeAddr2Line fuel c a = safeAddr2Line_ fuel c a := by
  obtain ⟨x1, x2, x3⟩ := q.safeAddr2Line fuel c t a h; obtain ⟨y1, y2, y3⟩ := law.safeAddr2Line fuel c t a h
  by_cases k : a < 0
  · exact (x1 k).trans (y1 k).symm
  cases e : c.lines with
  | some g => exact (x2 g (by omega) e).trans (y2 g (by omega) e).symm
  | none =>
    by_cases n : c.nbytes ≤ a
    · exact ((x3 (by omega) e).1 n).trans ((y3 (by omega) e).1 n).symm
    · exact isLine_one (by omega) ((x3 (by omega) e).2 (by omega)) ((y3 (by omega) e).2 (by omega))
theorem addr2Location_det {fuel : Nat} {c : Code} {t : Table} (a : Int) (h : Has c fuel t) (nz : t ≠ [] ∨ a < 0) : F.addr2Location fuel c a = addr2Location_ fuel c a := by
  obtain ⟨x1, x2, x3⟩ := q.addr2Location fuel c t a h; obtain ⟨y1, y2, y3⟩ := law.addr2Location fuel c t a h
  by_cases k : a < 0
  · exact (x1 k).trans (y1 k).symm
  have nz : t ≠ [] := nz.resolve_right k
  by_cases w : width t ≤ a
  · exact (x3 (by omega) nz w).trans (y3 (by omega) nz w).symm
  · obtain ⟨d, e, r, e', g1, g2⟩ := find t [] a (by show (0 : Int) ≤ a; omega) (by simpa using Int.not_le.1 w)
    exact (x2 d e r e' g1 g2).trans (y2 d e r e' g1 g2).symm
theorem lineNext_det {fuel : Nat} {c : Code} {t : Table} (j : Nat) (h : Has c fuel t) : (F.lineNext fuel c (after (F.lineNext fuel c) (F.newLines c) j)).1 = (lineNext_ fuel c (after (lineNext_ fuel c) (newLines_ c) j)).1 := (q.lineNext fuel c t j h).trans (law.lineNext fuel c t j h).symm
theorem posNext_det {fuel : Nat} {c : Code} {t : Table} (j : Nat) (h : Has c fuel t) : (F.posNext fuel c (after (F.posNext fuel c) (F.newPositions c) j)).1 = (posNext_ fuel c (after (posNext_ fuel c) (newPositions_ c) j)).1 := (q.posNext fuel c t j h).trans (law.posNext fuel c t j h).symm
end PyLean.CoreLibs.Lct
