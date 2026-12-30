import PyLean.TextLibs.Sm.List

/-! What a ShareableList is on the bytes of its block: cells, one for each item, and what the reads of the class give there -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Struct (twos signedOf)
open PyLean.Binary64 (F64)

/-! ### Bytes and texts -/
theorem le8_length (i : Int) : (le8 i).length = 8 := Struct.twos_length _ _
theorem de8_le8 {i : Int} (h : fits i) : de8 (le8 i) = i := Struct.nativeSignedRoundTrip_proven 8 i (by decide) (by simpa using h.1) (by have := h.2; simp; omega)
theorem num_nat (n : Nat) : Bd.num (n : Int) = (Nat.toDigits 10 n).map Char.toNat := by
  show cs (toString (n : Int)) = _
  rw [show toString (n : Int) = toString n from rfl]; unfold cs; simp [Nat.toString_eq_repr, Nat.repr]
theorem digit_range {n c : Nat} (h : c ∈ Bd.num (n : Int)) : 48 ≤ c ∧ c ≤ 57 := by
  rw [num_nat] at h; obtain ⟨d, m, rfl⟩ := List.mem_map.1 h
  have := Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by decide) (by decide) m
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1, this.2⟩
theorem num_ne (n : Nat) : Bd.num (n : Int) ≠ [] := by
  rw [num_nat]; intro h; exact Nat.toDigits_ne_nil (List.map_eq_nil_iff.1 h)
theorem digitsOf_num (n : Nat) : digitsOf (Bd.num (n : Int)) = n := by
  rw [num_nat]; unfold digitsOf; rw [List.foldl_map]
  exact Nat.ofDigitChars_toDigits (b := 10) (n := n) (by decide) (by decide)
theorem of_text (f : Fmt) : Fmt.of f.text = some f := by
  cases f with
  | s n =>
    have e : (Fmt.s n).text = Bd.num n ++ [115] := rfl
    have l : (Bd.num (n : Int)).length ≠ 0 := fun h => num_ne n (List.length_eq_zero_iff.1 h)
    have hd : ∀ t : T, t = cs "q" ∨ t = cs "d" ∨ t = cs "xxxxxxx?" ∨ t = cs "xxxxxx?x" → Bd.num (n : Int) ++ [115] ≠ t := by
      intro t h q
      have := congrArg List.getLast? q
      rcases h with rfl | rfl | rfl | rfl <;> simp [List.getLast?_append] at this <;> revert this <;> decide
    unfold Fmt.of; rw [e, if_neg (hd _ (.inl rfl)), if_neg (hd _ (.inr (.inl rfl))), if_neg (hd _ (.inr (.inr (.inl rfl)))), if_neg (hd _ (.inr (.inr (.inr rfl))))]
    rw [if_pos]
    · simp [digitsOf_num]
    · refine ⟨by simp [List.getLast?_append], by simpa using l, ?_⟩
      simp only [List.dropLast_concat, List.all_eq_true, decide_eq_true_eq]; exact fun c h => digit_range h
  | _ => decide +kernel
theorem text_ne (f : Fmt) : f.text ≠ [] := by cases f <;> first | decide +kernel | simp [Fmt.text, cs]
/-- The characters of a format -/
theorem text_ascii (f : Fmt) : ∀ c ∈ f.text, 0 < c ∧ c < 128 := by
  cases f with
  | s n => intro c h; rcases List.mem_append.1 h with h | h
           · have := digit_range h; omega
           · have : c = 115 := by simpa [cs] using h
             omega
  | _ => decide +kernel
theorem rstrip0_pad {b : Bytes} {n : Nat} (h : ∀ c ∈ b, 0 < c) (l : b.length ≤ n) : rstrip0 (padTo n b) = b := by
  unfold rstrip0 padTo; rw [List.take_of_length_le l, List.reverse_append, List.reverse_replicate, List.dropWhile_append_of_pos (by simp)]
  have : ∀ r : Bytes, (∀ c ∈ r, 0 < c) → r.dropWhile (fun c => decide (c = 0)) = r := fun r h => by
    cases r with
    | nil => rfl
    | cons a r => rw [List.dropWhile_cons_of_neg]; have := h a (by simp); simp; omega
  rw [this _ fun c hc => h c (List.mem_reverse.1 hc), List.reverse_reverse]
theorem decoded_text (f : Fmt) : decoded f.text = .ok (.str f.text) := by
  unfold decoded; rw [PyLean.TextLibs.Url.utf8Decode_ascii _ _ fun c h => (text_ascii f c h).2]

/-! ### Cells -/
/-- One item: its format, the key of its back transform, and all bytes of its place -/
structure Cell where
  f : Fmt
  code : Nat
  data : Bytes
deriving DecidableEq
structure Cell.Ok (c : Cell) : Prop where
  room : c.f.size ≤ c.data.length
  short : c.f.text.length ≤ 8
  key : c.code < 4
  /-- a text or bytes has the format of all its place -/
  whole : ∀ n, c.f = .s n → n = c.data.length
  small : (Bd.num c.data.length).length ≤ 7
/-- What the item is -/
def Cell.read (c : Cell) : Except X V := backTo c.code (unpacked c.f (c.data.take c.f.size))
/-- Where each item begins, from o on, and where the last one ends -/
def ends (o : Int) : List Cell → List Int | [] => [o] | c :: l => o :: ends (o + c.data.length) l
def datas (l : List Cell) : Bytes := l.flatMap Cell.data
def fmts (l : List Cell) : Bytes := l.flatMap fun c => padTo 8 c.f.text
def codes (l : List Cell) : Bytes := l.map Cell.code
def heads (l : List Cell) : Bytes := le8 l.length ++ (ends 0 l).flatMap le8
/-- All bytes of the block -/
def bytesOf (l : List Cell) (rest : Bytes) : Bytes := heads l ++ (datas l ++ (fmts l ++ (codes l ++ rest)))
/-- The list has these cells: this is what the class writes, and what it keeps. -/
structure Holds (l : SL) (c : List Cell) : Prop where
  len : l.len = c.length
  offs : l.offs = ends 0 c
  bytes : ∃ rest, l.shm.buf = some (bytesOf c rest)
  ok : ∀ x ∈ c, x.Ok
  small : fits c.length ∧ fits (datas c).length

theorem ends_length (o l) : (ends o l).length = l.length + 1 := by induction l generalizing o with | nil => rfl | cons c l ih => simp [ends, ih]
theorem heads_length (l) : (heads l).length = (l.length + 2) * 8 := by
  have : ∀ r : List Int, (r.flatMap le8).length = r.length * 8 := fun r => by induction r with | nil => rfl | cons a r ih => simp [le8_length, ih]; omega
  unfold heads; rw [List.length_append, this, le8_length, ends_length]; omega
theorem fmts_length (l) : (fmts l).length = l.length * 8 := by
  have : ∀ t : T, (padTo 8 t).length = 8 := fun t => by unfold padTo; simp; omega
  induction l with | nil => rfl | cons c l ih => unfold fmts at *; simp [this, ih]; omega
theorem codes_length (l) : (codes l).length = l.length := by simp [codes]
theorem ends_at (o : Int) (a : List Cell) (b : List Cell) : (ends o (a ++ b))[a.length]? = some (o + (datas a).length) := by
  induction a generalizing o with
  | nil => cases b <;> simp [ends, datas]
  | cons c a ih => simp [ends, ih, datas]; omega
theorem ends_last (o : Int) (l : List Cell) : (ends o l)[l.length]? = some (o + (datas l).length) := by simpa using ends_at o l []
theorem pick_nat {α : Type} (l : List α) (n : Nat) : pick l n = l[n]? := by unfold pick; rw [if_pos (by omega)]; simp
theorem pick_last (o : Int) (l : List Cell) : pick (ends o l) (-1) = some (o + (datas l).length) := by
  unfold pick; rw [if_neg (by omega), ends_length, if_pos (by omega)]; have : ((-1 : Int) + (l.length + 1 : Nat)).toNat = l.length := by omega
  rw [this, ends_last]
theorem pick_none {α : Type} {l : List α} {i : Int} (h : (l.length : Int) ≤ i ∨ i < -l.length) : pick l i = none := by
  unfold pick; split
  · exact List.getElem?_eq_none (by omega)
  · rw [if_neg (by omega)]

/-! ### Reading and writing in the middle -/
theorem read_mid (a s b : Bytes) (n : Nat) (h : s.length = n) : readAt (some (a ++ (s ++ b))) a.length n = .ok s := by
  subst h; unfold readAt; dsimp only; rw [if_neg (by omega), if_neg (by simp; omega)]; simp
theorem write_mid (a s b d : Bytes) (h : s.length = d.length) : writeAt (some (a ++ (s ++ b))) a.length d = .ok (a ++ (d ++ b)) := by
  unfold writeAt; dsimp only; rw [if_neg (by omega), if_neg (by simp; omega)]; congr 1
  rw [Int.toNat_natCast, List.take_left, ← h, ← List.drop_drop, List.drop_left, List.drop_left]
theorem read_at {b : Bytes} {off : Int} {n : Nat} (a s c : Bytes) (e : b = a ++ (s ++ c)) (o : off = a.length) (h : s.length = n) : readAt (some b) off n = .ok s := by subst e; subst o; exact read_mid a s c n h
theorem write_at {b d : Bytes} {off : Int} (a s c : Bytes) (e : b = a ++ (s ++ c)) (o : off = a.length) (h : s.length = d.length) : writeAt (some b) off d = .ok (a ++ (d ++ c)) := by subst e; subst o; exact write_mid a s c d h

theorem starts {l c} (h : Holds l c) : dataStart l = (heads c).length := by unfold dataStart; rw [h.len, heads_length]; omega
theorem fmtsAt_eq {l c} (h : Holds l c) : fmtsAt l = (heads c ++ datas c).length := by unfold fmtsAt; rw [starts h, h.offs, pick_last]; simp
theorem codesAt_eq {l c} (h : Holds l c) : codesAt l = (heads c ++ (datas c ++ fmts c)).length := by unfold codesAt; rw [fmtsAt_eq h, h.len]; simp [fmts_length]; omega

/-- The format of an item, by its number from the start -/
theorem getFmt_mid {l a x b} (h : Holds l (a ++ x :: b)) : getFmt l a.length = .ok x.f.text := by
  obtain ⟨rest, e⟩ := h.bytes
  unfold getFmt; dsimp only; rw [show (if (0 : Int) ≤ (a.length : Int) then (a.length : Int) else a.length + l.len) = a.length from if_pos (by omega), if_neg (by rw [h.len]; simp; omega), e]
  rw [read_at (heads (a ++ x :: b) ++ (datas (a ++ x :: b) ++ fmts a)) (padTo 8 x.f.text) (fmts b ++ (codes (a ++ x :: b) ++ rest))]
  · dsimp only; rw [rstrip0_pad (fun c hc => (text_ascii _ c hc).1) (h.ok x (by simp)).short, decoded_text]
  · simp [bytesOf, fmts]
  · rw [fmtsAt_eq h]; simp [fmts_length]; omega
  · unfold padTo; simp; omega
theorem getBack_mid {l a x b} (h : Holds l (a ++ x :: b)) : getBack l a.length = .ok x.code := by
  obtain ⟨rest, e⟩ := h.bytes
  unfold getBack; rw [if_neg (by rw [h.len]; simp; omega), e]
  rw [read_at (heads (a ++ x :: b) ++ (datas (a ++ x :: b) ++ (fmts (a ++ x :: b) ++ codes a))) [x.code] (codes b ++ rest)]
  · dsimp only; rw [if_pos (by simpa using (h.ok x (by simp)).key)]; rfl
  · simp [bytesOf, codes]
  · rw [codesAt_eq h]; simp [codes_length]; omega
  · rfl
theorem data_mid {l a x b} (h : Holds l (a ++ x :: b)) {n : Nat} (hn : n ≤ x.data.length) : readAt l.shm.buf (dataStart l + (0 + (datas a).length : Int)) n = .ok (x.data.take n) := by
  obtain ⟨rest, e⟩ := h.bytes
  rw [e, read_at (heads (a ++ x :: b) ++ datas a) (x.data.take n) (x.data.drop n ++ (datas b ++ (fmts (a ++ x :: b) ++ (codes (a ++ x :: b) ++ rest))))]
  · simp only [bytesOf, datas, List.flatMap_append, List.flatMap_cons, List.append_assoc]; congr 2; rw [← List.append_assoc (x.data.take n), List.take_append_drop]
  · rw [starts h]; simp
  · simp; omega
theorem getItem_mid {l a x b} (h : Holds l (a ++ x :: b)) {i : Int} (hi : within l i = a.length) : getItem l (.num i) = x.read := by
  have ok := h.ok x (by simp)
  unfold getItem; dsimp only; rw [hi, pick_nat, h.offs, ends_at]; dsimp only
  rw [getFmt_mid h]; simp only [Except.bind, bind, pure, Except.pure]
  rw [if_neg (text_ne _), of_text]; dsimp only; rw [data_mid h ok.room]; simp only [instead, getBack_mid h]; rfl

/-- The items, by number -/
theorem split_at {α : Type} {l : List α} {k : Nat} (h : k < l.length) : l = l.take k ++ l[k] :: l.drop (k + 1) ∧ (l.take k).length = k := ⟨by simp, by simp; omega⟩

/-- `l[i]`: the item for an i from -n to n - 1; an IndexError from n on, and for an i below -2n - 1. What lies between is read from other parts of the block (negative_index_refuted). -/
theorem getItem_holds {l c} (h : Holds l c) : (∀ k (hk : k < c.length), getItem l (.num k) = c[k].read ∧ getItem l (.num ((k : Int) - c.length)) = c[k].read) ∧
    ∀ i : Int, (c.length : Int) ≤ i ∨ i < -(2 * c.length + 1) → getItem l (.num i) = .error (builtinX "IndexError" ["LookupError"] (cs "index out of range")) := by
  constructor
  · intro k hk
    obtain ⟨e, e2⟩ := split_at hk
    have h' := h; rw [e] at h'
    exact ⟨getItem_mid h' (by unfold within; rw [if_pos (by omega), e2]), getItem_mid h' (by unfold within; rw [if_neg (by omega), e2, h.len]; omega)⟩
  · intro i hi
    unfold getItem; dsimp only; unfold within
    by_cases p : 0 ≤ i
    · rw [if_pos p, h.offs]
      by_cases q : (c.length : Int) = i
      · subst q; rw [pick_nat, ends_last]; dsimp only
        have : getFmt l c.length = .error (indexX "Requested position out of range.") := by unfold getFmt; dsimp only; rw [show (if (0 : Int) ≤ (c.length : Int) then (c.length : Int) else c.length + l.len) = c.length from if_pos (by omega), if_pos (by rw [h.len]; omega)]
        rw [this]; rfl
      · rw [pick_none (.inl (by rw [ends_length]; omega))]; rfl
    · rw [if_neg p, h.offs, h.len, pick_none (.inr (by rw [ends_length]; omega))]; rfl

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm
