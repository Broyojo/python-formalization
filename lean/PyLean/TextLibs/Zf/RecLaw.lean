import PyLean.TextLibs.Zf.RecSpec

/-! The end record is found behind any comment and behind any bytes that were put in front of the archive. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle num)

/-! ### A file in memory -/

theorem mem_read (k : Bool) (n : Nat) (d : B) (p : Nat) : (mem k).read n ⟨d, p⟩ = (.ok ((d.drop p).take n), ⟨d, p + ((d.drop p).take n).length⟩) := by
  simp only [mem]; rw [if_neg (by omega)]; rfl
theorem mem_seek (k : Bool) (q : Int) (hq : 0 ≤ q) (w : Option Int) (hw : w = none ∨ w = some 0) (d : B) (p : Nat) : (mem k).seek q w ⟨d, p⟩ = (.ok (), ⟨d, q.toNat⟩) := by
  rcases hw with rfl | rfl <;> simp only [mem, Int.zero_add, if_pos hq]
theorem mem_tell (k : Bool) (d : B) (p : Nat) : (mem k).tell ⟨d, p⟩ = (.ok (p : Int), ⟨d, p⟩) := rfl
theorem mem_seek_end (k : Bool) (n : Nat) (d : B) (p : Nat) (h : n ≤ d.length) : (mem k).seek (-(n : Int)) (some 2) ⟨d, p⟩ = (.ok (), ⟨d, d.length - n⟩) := by
  have e : ((d.length : Int) + -(n : Int)).toNat = d.length - n := by omega
  simp only [mem]; rw [if_pos (by omega), e]
theorem mem_full (k : Bool) (n : Nat) (d : B) (p : Nat) (h : p + n ≤ d.length) : readFull (mem k) n ⟨d, p⟩ = (.ok ((d.drop p).take n), ⟨d, p + n⟩) := by
  have e : ((d.drop p).take n).length = n := by rw [List.length_take, List.length_drop]; omega
  unfold readFull; rw [bind_run, mem_read, e]; dsimp only; rw [if_neg (by rw [e]; simp)]; rfl

/-! ### Fields of a record that has been written -/

theorem num_at (a x r : B) (i k n : Nat) (hi : a.length = i) (hx : x = le k n) (hn : n < 256 ^ k) : num (a ++ x ++ r) i k = n := by
  subst hx
  rw [num, List.append_assoc, List.drop_left' hi, List.take_left' (Wv.le_length k n), Wv.unle_le k n hn]
theorem num_app (d r : B) (i k : Nat) (h : i + k ≤ d.length) : num (d ++ r) i k = num d i k := by
  rw [num, num, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- The end record: its numbers, and the length of the comment -/
structure Plain where
  disk : Nat
  start : Nat
  here : Nat
  total : Nat
  size : Nat
  offset : Nat
def Plain.ok (p : Plain) : Prop := p.disk < 65536 ∧ p.start < 65536 ∧ p.here < 65536 ∧ p.total < 65536 ∧ p.size < 4294967296 ∧ p.offset < 4294967296
def Plain.bytes (p : Plain) (clen : Nat) : B := sigEnd ++ le 2 p.disk ++ le 2 p.start ++ le 2 p.here ++ le 2 p.total ++ le 4 p.size ++ le 4 p.offset ++ le 2 clen
theorem plain_length (p : Plain) (n : Nat) : (p.bytes n).length = 22 := by simp [Plain.bytes, Wv.le_length, sigEnd]
theorem plain_fields (p : Plain) (h : p.ok) (n : Nat) (hn : n < 65536) (c : B) (l : Int) : endOf (p.bytes n) c l = ⟨sigEnd, p.disk, p.start, p.here, p.total, p.size, p.offset, n, c, l⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have L := Wv.le_length
  rw [endOf_proven]
  have e0 : (p.bytes n).take 4 = sigEnd := by simp only [Plain.bytes, List.append_assoc]; exact List.take_left' rfl
  have e1 : num (p.bytes n) 4 2 = p.disk := by simpa only [Plain.bytes, List.append_assoc] using num_at sigEnd _ (le 2 p.start ++ le 2 p.here ++ le 2 p.total ++ le 4 p.size ++ le 4 p.offset ++ le 2 n) 4 2 p.disk rfl rfl h1
  have e2 : num (p.bytes n) 6 2 = p.start := by simpa only [Plain.bytes, List.append_assoc] using num_at (sigEnd ++ le 2 p.disk) _ (le 2 p.here ++ le 2 p.total ++ le 4 p.size ++ le 4 p.offset ++ le 2 n) 6 2 p.start rfl rfl h2
  have e3 : num (p.bytes n) 8 2 = p.here := by simpa only [Plain.bytes, List.append_assoc] using num_at (sigEnd ++ le 2 p.disk ++ le 2 p.start) _ (le 2 p.total ++ le 4 p.size ++ le 4 p.offset ++ le 2 n) 8 2 p.here rfl rfl h3
  have e4 : num (p.bytes n) 10 2 = p.total := by simpa only [Plain.bytes, List.append_assoc] using num_at (sigEnd ++ le 2 p.disk ++ le 2 p.start ++ le 2 p.here) _ (le 4 p.size ++ le 4 p.offset ++ le 2 n) 10 2 p.total rfl rfl h4
  have e5 : num (p.bytes n) 12 4 = p.size := by simpa only [Plain.bytes, List.append_assoc] using num_at (sigEnd ++ le 2 p.disk ++ le 2 p.start ++ le 2 p.here ++ le 2 p.total) _ (le 4 p.offset ++ le 2 n) 12 4 p.size rfl rfl h5
  have e6 : num (p.bytes n) 16 4 = p.offset := by simpa only [Plain.bytes, List.append_assoc] using num_at (sigEnd ++ le 2 p.disk ++ le 2 p.start ++ le 2 p.here ++ le 2 p.total ++ le 4 p.size) _ (le 2 n) 16 4 p.offset rfl rfl h6
  have e7 : num (p.bytes n) 20 2 = n := by simpa only [Plain.bytes, List.append_assoc, List.append_nil] using num_at (sigEnd ++ le 2 p.disk ++ le 2 p.start ++ le 2 p.here ++ le 2 p.total ++ le 4 p.size ++ le 4 p.offset) _ [] 20 2 n rfl rfl hn
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

/-- The 64-bit record and its locator, as `_write_end_record` writes them after `at` bytes -/
structure Big where
  made : Nat
  need : Nat
  disk : Nat
  start : Nat
  here : Nat
  total : Nat
  size : Nat
  offset : Nat
def Big.ok (p : Big) : Prop := p.made < 65536 ∧ p.need < 65536 ∧ p.disk < 4294967296 ∧ p.start < 4294967296 ∧ p.here < 2 ^ 64 ∧ p.total < 2 ^ 64 ∧ p.size < 2 ^ 64 ∧ p.offset < 2 ^ 64
def Big.bytes (p : Big) : B := sigEnd64 ++ le 8 44 ++ le 2 p.made ++ le 2 p.need ++ le 4 p.disk ++ le 4 p.start ++ le 8 p.here ++ le 8 p.total ++ le 8 p.size ++ le 8 p.offset
def locator (at_ : Nat) : B := sigLoc64 ++ le 4 0 ++ le 8 at_ ++ le 4 1
theorem big_length (p : Big) : p.bytes.length = 56 := by simp [Big.bytes, Wv.le_length, sigEnd64]
theorem locator_length (n : Nat) : (locator n).length = 20 := by simp [locator, Wv.le_length, sigLoc64]

theorem locator_fields (n : Nat) (hlen : n < 2 ^ 64) : (locator n).take 4 = sigLoc64 ∧ num (locator n) 4 4 = 0 ∧ num (locator n) 8 8 = n ∧ num (locator n) 16 4 = 1 := by
  have l0 : (locator n).take 4 = sigLoc64 := by simp only [locator, List.append_assoc]; exact List.take_left' rfl
  have l1 : num (locator n) 4 4 = 0 := by simpa only [locator, List.append_assoc] using num_at sigLoc64 _ (le 8 n ++ le 4 1) 4 4 0 rfl rfl (by decide)
  have l2 : num (locator n) 8 8 = n := by simpa only [locator, List.append_assoc] using num_at (sigLoc64 ++ le 4 0) _ (le 4 1) 8 8 n rfl rfl hlen
  have l3 : num (locator n) 16 4 = 1 := by simpa only [locator, List.append_assoc, List.append_nil] using num_at (sigLoc64 ++ le 4 0 ++ le 8 n) _ [] 16 4 1 rfl rfl (by decide)
  exact ⟨l0, l1, l2, l3⟩
theorem big_fields (g : Big) (hg : g.ok) : g.bytes.take 4 = sigEnd64 ∧ num g.bytes 4 8 = 44 ∧ num g.bytes 16 4 = g.disk ∧ num g.bytes 20 4 = g.start ∧ num g.bytes 24 8 = g.here ∧
    num g.bytes 32 8 = g.total ∧ num g.bytes 40 8 = g.size ∧ num g.bytes 48 8 = g.offset := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hg
  have g0 : g.bytes.take 4 = sigEnd64 := by simp only [Big.bytes, List.append_assoc]; exact List.take_left' rfl
  have r0 : num g.bytes 4 8 = 44 := by simpa only [Big.bytes, List.append_assoc] using num_at sigEnd64 _ (le 2 g.made ++ le 2 g.need ++ le 4 g.disk ++ le 4 g.start ++ le 8 g.here ++ le 8 g.total ++ le 8 g.size ++ le 8 g.offset) 4 8 44 rfl rfl (by decide)
  have r3 : num g.bytes 16 4 = g.disk := by simpa only [Big.bytes, List.append_assoc] using num_at (sigEnd64 ++ le 8 44 ++ le 2 g.made ++ le 2 g.need) _ (le 4 g.start ++ le 8 g.here ++ le 8 g.total ++ le 8 g.size ++ le 8 g.offset) 16 4 g.disk rfl rfl h3
  have r4 : num g.bytes 20 4 = g.start := by simpa only [Big.bytes, List.append_assoc] using num_at (sigEnd64 ++ le 8 44 ++ le 2 g.made ++ le 2 g.need ++ le 4 g.disk) _ (le 8 g.here ++ le 8 g.total ++ le 8 g.size ++ le 8 g.offset) 20 4 g.start rfl rfl h4
  have r5 : num g.bytes 24 8 = g.here := by simpa only [Big.bytes, List.append_assoc] using num_at (sigEnd64 ++ le 8 44 ++ le 2 g.made ++ le 2 g.need ++ le 4 g.disk ++ le 4 g.start) _ (le 8 g.total ++ le 8 g.size ++ le 8 g.offset) 24 8 g.here rfl rfl h5
  have r6 : num g.bytes 32 8 = g.total := by simpa only [Big.bytes, List.append_assoc] using num_at (sigEnd64 ++ le 8 44 ++ le 2 g.made ++ le 2 g.need ++ le 4 g.disk ++ le 4 g.start ++ le 8 g.here) _ (le 8 g.size ++ le 8 g.offset) 32 8 g.total rfl rfl h6
  have r7 : num g.bytes 40 8 = g.size := by simpa only [Big.bytes, List.append_assoc] using num_at (sigEnd64 ++ le 8 44 ++ le 2 g.made ++ le 2 g.need ++ le 4 g.disk ++ le 4 g.start ++ le 8 g.here ++ le 8 g.total) _ (le 8 g.offset) 40 8 g.size rfl rfl h7
  have r8 : num g.bytes 48 8 = g.offset := by simpa only [Big.bytes, List.append_assoc, List.append_nil] using num_at (sigEnd64 ++ le 8 44 ++ le 2 g.made ++ le 2 g.need ++ le 4 g.disk ++ le 4 g.start ++ le 8 g.here ++ le 8 g.total ++ le 8 g.size) _ [] 48 8 g.offset rfl rfl h8
  exact ⟨g0, r0, r3, r4, r5, r6, r7, r8⟩
section
variable {k : Bool}
/-- Without a locator before the record, the record stays as it is. -/
theorem end64_none (front rest : B) (e : End) (p : Nat) (h : front.length < 20 ∨ (front.drop (front.length - 20)).take 4 ≠ sigLoc64) :
    ∃ q, endRec64 (mem k) front.length e ⟨front ++ rest, p⟩ = (.ok e, ⟨front ++ rest, q⟩) := by
  unfold endRec64
  by_cases hl : front.length < 20
  · exact ⟨p, by dsimp only; rw [if_pos (by omega)]; rfl⟩
  · have h := h.resolve_left hl
    refine ⟨front.length - 20 + 20, ?_⟩
    dsimp only
    rw [if_neg (by omega), bind_run, mem_seek k _ (by omega) _ (.inl rfl)]
    dsimp only
    rw [bind_run, show ((front.length : Int) - 20).toNat = front.length - 20 by omega, show (20 : Int) = ((20 : Nat) : Int) from rfl, mem_full k 20 _ _ (by rw [List.length_append]; omega)]
    dsimp only
    rw [if_pos (by
      rw [List.drop_append_of_le_length (by omega), List.take_take, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      exact h)]; rfl
theorem same_place (n : Nat) : ((n + 76 : Nat) : Int) - 76 - n = 0 := by omega
section
attribute [local irreducible] End64Tail
theorem end64_big (pre body rest : B) (g : Big) (hg : g.ok) (e : End) (p : Nat) (hb : g.offset + g.size = body.length) (hlen : body.length < 2 ^ 64)
    (hpre : pre = [] ∨ ((pre ++ body ++ (g.bytes ++ locator body.length ++ rest)).drop body.length).take 4 ≠ sigEnd64) :
    ∃ q, endRec64 (mem k) (pre ++ body ++ (g.bytes ++ locator body.length) : B).length e ⟨pre ++ body ++ (g.bytes ++ locator body.length ++ rest), p⟩ =
      (.ok ⟨sigEnd64, g.disk, g.start, g.here, g.total, g.size, g.offset, e.clen, e.comment, (pre ++ body).length⟩, ⟨pre ++ body ++ (g.bytes ++ locator body.length ++ rest), q⟩) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hg
  have L := Wv.le_length
  generalize hF : pre ++ body = F
  have hFl : F.length = pre.length + body.length := by rw [← hF, List.length_append]
  have hl1 := big_length g
  have hl2 := locator_length body.length
  generalize hD : F ++ (g.bytes ++ locator body.length ++ rest) = D
  have hDl : D.length = F.length + 76 + rest.length := by rw [← hD]; simp only [List.length_append, hl1, hl2]; omega
  have tl : (F ++ (g.bytes ++ locator body.length) : B).length = F.length + 76 := by simp only [List.length_append, hl1, hl2]
  have dl : (D.drop (F.length + 56)).take 20 = locator body.length := by
    rw [← hD, ← List.drop_drop, List.drop_left, List.append_assoc, List.drop_left' hl1, List.take_left' hl2]
  have dg : (D.drop F.length).take 56 = g.bytes := by rw [← hD, List.drop_left, List.append_assoc, List.take_left' hl1]
  obtain ⟨l0, l1, l2, l3⟩ := locator_fields body.length hlen
  obtain ⟨g0, r0, r3, r4, r5, r6, r7, r8⟩ := big_fields g ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [hF, hD] at hpre
  rw [tl]
  refine ⟨F.length + 56, ?_⟩
  -- the steps, read off the statement of the function
  have S := end64_only (mem k) (((F.length + 76 : Nat) : Int), e) ⟨D, p⟩ (.ok ⟨sigEnd64, g.disk, g.start, g.here, g.total, g.size, g.offset, e.clen, e.comment, F.length⟩, ⟨D, F.length + 56⟩)
  refine (S.1 ?_).symm
  simp only [End64Steps]
  rw [if_neg (by omega), mem_seek k _ (by omega) _ (.inl rfl), then_ok, show (((F.length + 76 : Nat) : Int) - 20).toNat = F.length + 56 by omega, show (20 : Int) = ((20 : Nat) : Int) from rfl, mem_read, then_ok, dl, hl2,
    if_neg (by simp), l0, if_neg (by simp [sigLoc64]), l1, l3, if_neg (by omega), l2, if_neg (by omega), mem_seek k _ (by omega) _ (.inl rfl), then_ok, Int.toNat_natCast, show (56 : Int) = ((56 : Nat) : Int) from rfl, mem_read, then_ok]
  have h56 : ((D.drop body.length).take 56).length = 56 := by rw [List.length_take, List.length_drop]; omega
  rw [h56, if_neg (by simp)]
  have fin : ∀ x : Int, x = 0 → End64Tail (.ok ⟨sigEnd64, g.disk, g.start, g.here, g.total, g.size, g.offset, e.clen, e.comment, F.length⟩, ⟨D, F.length + 56⟩) e body.length (((F.length + 76 : Nat) : Int) - 76) x g.bytes (⟨D, F.length + 56⟩ : Mem) := by
    intro x hx
    subst hx
    simp only [End64Tail]
    rw [g0, if_neg (by simp [sigEnd64]), r8, r7, r0, if_neg (by omega), r3, r4, r5, r6]
    simp only [Ret]
    rw [show ((F.length + 76 : Nat) : Int) - 76 - 0 = F.length by omega]
  by_cases hp : pre = []
  · have hfb : F.length = body.length := by rw [hFl, hp]; simp
    rw [← hfb, dg, if_neg (by rw [g0]; simp [sigEnd64])]
    rw [← hfb] at fin
    exact fin (((F.length + 76 : Nat) : Int) - 76 - (F.length : Nat)) (same_place F.length)
  · have hpl : 0 < pre.length := by cases pre with | nil => exact absurd rfl hp | cons => simp
    have hs := hpre.resolve_left hp
    rw [List.take_take, show min 4 56 = 4 from rfl]
    rw [if_pos ⟨by exact hs, by omega⟩, mem_seek k _ (by omega) _ (.inl rfl), then_ok, show (((F.length + 76 : Nat) : Int) - 76).toNat = F.length by omega, mem_read, then_ok, dg, hl1, if_neg (by simp)]
    exact fin 0 rfl
end
/-- The search, for whatever `_EndRecData64` makes of the record -/
theorem found (front c : B) (p : Plain) (hp : p.ok) (hc : c.length < 65536) (hn : ∀ j, 0 < j → ((p.bytes c.length ++ c).drop j).take 4 ≠ sigEnd) (r : End) (pos : Nat)
    (h64 : ∀ q, ∃ q', endRec64 (mem k) front.length ⟨sigEnd, p.disk, p.start, p.here, p.total, p.size, p.offset, c.length, c, front.length⟩ ⟨front ++ (p.bytes c.length ++ c), q⟩ = (.ok r, ⟨front ++ (p.bytes c.length ++ c), q'⟩)) :
    ∃ q, endRecData (mem k) ⟨front ++ (p.bytes c.length ++ c), pos⟩ = (.ok (some r), ⟨front ++ (p.bytes c.length ++ c), q⟩) := by
  have hl := plain_length p c.length
  have hrl : (p.bytes c.length ++ c).length = 22 + c.length := by rw [List.length_append, hl]
  have h0 : (p.bytes c.length).take 4 = sigEnd := by simp only [Plain.bytes, List.append_assoc]; exact List.take_left' rfl
  have hf := plain_fields p hp c.length hc
  generalize hrec : p.bytes c.length = R at *
  generalize hD : front ++ (R ++ c) = D at *
  have hDl : D.length = front.length + 22 + c.length := by rw [← hD, List.length_append, hrl]; omega
  have key : ∀ r', (∃ q, r' = (.ok (some r), (⟨D, q⟩ : Mem)) ∧ RecSteps (mem k) () ⟨D, pos⟩ r') → ∃ q, endRecData (mem k) ⟨D, pos⟩ = (.ok (some r), ⟨D, q⟩) :=
    fun r' ⟨q, e, h⟩ => ⟨q, by rw [← e]; exact ((rec_only (mem k) () _ _).1 h).symm⟩
  have s2 : (mem k).seek 0 (some 2) ⟨D, pos⟩ = (.ok (), ⟨D, D.length⟩) := by simpa using mem_seek_end k 0 D pos (by omega)
  have s22 : (mem k).seek (-22) (some 2) ⟨D, D.length⟩ = (.ok (), ⟨D, D.length - 22⟩) := mem_seek_end k 22 D _ (by omega)
  have r22 := mem_read k 22 D (D.length - 22)
  have hfin : ∀ q, ∃ q', ∀ R', R' = ((.ok (some r), ⟨D, q'⟩) : Res Mem (Option End)) → Then (endRec64 (mem k) front.length ⟨sigEnd, p.disk, p.start, p.here, p.total, p.size, p.offset, c.length, c, front.length⟩ ⟨D, q⟩) R' fun e u => Ret R' (some e) u := by
    intro q
    obtain ⟨q', h⟩ := h64 q
    exact ⟨q', fun R' e => by rw [h, then_ok]; exact e⟩
  by_cases hce : c = []
  · subst hce
    have e22 : D.length - 22 = front.length := by rw [hDl]; simp
    have dr : (D.drop front.length).take 22 = R := by rw [← hD, List.drop_left, List.append_nil, List.take_of_length_le (by omega)]
    obtain ⟨q', h⟩ := hfin (front.length + 22)
    refine key _ ⟨q', rfl, ?_⟩
    simp only [RecSteps]
    rw [s2, then_ok, mem_tell, then_ok, s22, tries_ok, show (22 : Int) = ((22 : Nat) : Int) from rfl, r22, then_ok, e22, dr, hl]
    have h20 : R.drop 20 = [0, 0] := by rw [← hrec]; rfl
    rw [if_pos ⟨rfl, h0, h20⟩]
    have hf := hf [] ((D.length : Int) - 22)
    rw [endOf_proven] at hf
    rw [show (((22 : Nat) : Int)) = 22 from rfl, hf, show (D.length : Int) - 22 = front.length by omega]
    exact h _ rfl
  · have hcl : 0 < c.length := by cases c with | nil => exact absurd rfl hce | cons => simp
    generalize hm : (max ((D.length : Int) - 65557) 0).toNat = m
    have hm' : max ((D.length : Int) - 65557) 0 = (m : Int) := by omega
    have hmf : m ≤ front.length := by omega
    have dall : (D.drop m).take 65557 = D.drop m := List.take_of_length_le (by rw [List.length_drop]; omega)
    obtain ⟨q', h⟩ := hfin (m + (D.drop m).length)
    refine key _ ⟨q', rfl, ?_⟩
    simp only [RecSteps]
    rw [s2, then_ok, mem_tell, then_ok, s22, tries_ok, show (22 : Int) = ((22 : Nat) : Int) from rfl, r22, then_ok]
    have no22 : ((D.drop (D.length - 22)).take 22).take 4 ≠ [80, 75, 5, 6] := by
      rw [List.take_take, show D.length - 22 = front.length + c.length by omega, ← List.drop_drop, ← hD, List.drop_left]
      exact hn _ hcl
    rw [if_neg (fun hh => no22 hh.2.1), hm', mem_seek k _ (by omega) _ (.inr rfl), then_ok, Int.toNat_natCast, show (65557 : Int) = ((65557 : Nat) : Int) from rfl, mem_read, then_ok, dall]
    have hdr : (D.drop m).drop (front.length - m) = R ++ c := by rw [List.drop_drop, show m + (front.length - m) = front.length by omega, ← hD, List.drop_left]
    have hr : rfindAt [80, 75, 5, 6] 0 (D.drop m) = some (front.length - m) := by
      refine ((rfind_proven [80, 75, 5, 6] _ (by simp)).1 _).2 ⟨?_, fun j hj => ?_⟩
      · rw [hdr, List.take_append_of_le_length (by rw [hl]; decide)]; exact h0
      · rw [show j = (front.length - m) + (j - (front.length - m)) by omega, ← List.drop_drop, hdr]
        exact hn _ (by omega)
    rw [hr]
    have hr22 : ((D.drop m).drop (front.length - m)).take 22 = R := by rw [hdr, List.take_left' hl]
    dsimp only
    rw [hr22, hl, if_neg (by simp)]
    have hcom : ((D.drop m).drop (front.length - m + 22)).take (num R 20 2) = c := by
      have hf := hf [] 0
      rw [endOf_proven] at hf
      have : (num R 20 2 : Int) = c.length := by injection hf
      rw [← List.drop_drop, hdr, List.drop_left' hl, show num R 20 2 = c.length by omega, List.take_length]
    have hf := hf c ((m : Int) + (front.length - m : Nat))
    rw [endOf_proven] at hf
    rw [hcom, hf, show (m : Int) + (front.length - m : Nat) = front.length by omega]
    exact h _ rfl
end

/-- The laws. The archive is `front`, an end record with a comment `c`, and `c`; `c` is as long as the record says, and the signature of an end record is nowhere after the start of the record. -/
def FoundLaw (f : Fp Mem → M Mem (Option End)) : Prop := ∀ (k : Bool) (front c : B) (p : Plain) (pos : Nat), p.ok → c.length < 65536 → (∀ j, 0 < j → ((p.bytes c.length ++ c).drop j).take 4 ≠ sigEnd) →
  (front.length < 20 ∨ (front.drop (front.length - 20)).take 4 ≠ sigLoc64) →
  ∃ q, f (mem k) ⟨front ++ (p.bytes c.length ++ c), pos⟩ = (.ok (some ⟨sigEnd, p.disk, p.start, p.here, p.total, p.size, p.offset, c.length, c, front.length⟩), ⟨front ++ (p.bytes c.length ++ c), q⟩)
theorem found_law : FoundLaw endRecData := fun _ front c p pos hp hc hn hf => found front c p hp hc hn _ pos fun q => end64_none front _ _ q hf
/-- With 64-bit records: `body` is the members and the directory, `pre` what was put in front. -/
def Found64Law (f : Fp Mem → M Mem (Option End)) : Prop := ∀ (k : Bool) (pre body c : B) (g : Big) (p : Plain) (pos : Nat), g.ok → p.ok → g.offset + g.size = body.length → body.length < 2 ^ 64 → c.length < 65536 →
  (∀ j, 0 < j → ((p.bytes c.length ++ c).drop j).take 4 ≠ sigEnd) →
  let d := pre ++ body ++ (g.bytes ++ locator body.length ++ (p.bytes c.length ++ c))
  (pre = [] ∨ (d.drop body.length).take 4 ≠ sigEnd64) →
  ∃ q, f (mem k) ⟨d, pos⟩ = (.ok (some ⟨sigEnd64, g.disk, g.start, g.here, g.total, g.size, g.offset, c.length, c, (pre ++ body).length⟩), ⟨d, q⟩)
theorem found64_law : Found64Law endRecData := by
  intro k pre body c g p pos hg hp hb hbl hc hn d hpre
  have := found (k := k) (pre ++ body ++ (g.bytes ++ locator body.length)) c p hp hc hn ⟨sigEnd64, g.disk, g.start, g.here, g.total, g.size, g.offset, c.length, c, (pre ++ body).length⟩ pos fun q => by
    have h := end64_big (k := k) pre body (p.bytes c.length ++ c) g hg ⟨sigEnd, p.disk, p.start, p.here, p.total, p.size, p.offset, c.length, c, (pre ++ body ++ (g.bytes ++ locator body.length) : B).length⟩ q hb hbl hpre
    simpa only [List.append_assoc] using h
  simpa only [d, List.append_assoc] using this
end PyLean.TextLibs.Zf
