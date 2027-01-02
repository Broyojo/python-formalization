import PyLean.CoreLibs.Una.Proofs

/-! A small packed table for which the facts of the laws hold, and wrong functions that the laws refute. -/

namespace PyLean.CoreLibs.Una
open PyLean.CoreLibs PyLean.CoreLibs.Loop
set_option maxRecDepth 40000

/-- SOLIDUS and SPACE: a node with 2 names, the edge S, a node with 2 names, the edges OLIDUS and PACE, and the node at the end -/
def small : List Nat := [4, 11, 83, 4, 56, 6, 79, 76, 73, 68, 85, 83, 1, 4, 80, 65, 67, 69, 3, 0]
def smallB : Bytes := fun i => small.getD i 0
def solidus : List Nat := [83, 79, 76, 73, 68, 85, 83]
def space : List Nat := [83, 80, 65, 67, 69]
def two : List (List Nat) := [solidus, space]
/-- A number in one byte -/
theorem one_byte (i n : Nat) (h : byte smallB i = n) (l : n < 128) : Number smallB i n (i + 1) := by subst h; exact ⟨.last l, by omega⟩
theorem small_end : Spells smallB (.node 18) [[]] :=
  .node (num := 3) (e := 19) (rest := []) (one_byte 18 3 rfl (by decide)) rfl (.none (j := 20) (one_byte 19 0 rfl (by decide)))
theorem small_last : Spells smallB (.edges false 18 12) [[80, 65, 67, 69]] :=
  .last (num := 1) (j := 13) (lo := 14) (s := [80, 65, 67, 69]) (sub := [[]]) (one_byte 12 1 rfl (by decide)) rfl (by unfold Label; decide +kernel) small_end
theorem small_more : Spells smallB (.edges true 4 4) [solidus.tail, space.tail] :=
  .more (num := 56) (j := 5) (lo := 6) (s := [79, 76, 73, 68, 85, 83]) (sub := [[]]) (rest := [[80, 65, 67, 69]]) (one_byte 4 56 rfl (by decide)) rfl (by decide) (by unfold Label; decide +kernel) small_end small_last (by decide)
theorem small_spells : Spells smallB (.node 0) two :=
  .node (num := 4) (e := 1) (rest := two) (one_byte 0 4 rfl (by decide)) rfl
    (.last (num := 11) (j := 2) (lo := 2) (s := [83]) (sub := [solidus.tail, space.tail]) (one_byte 1 11 rfl (by decide)) rfl (by unfold Label; decide +kernel)
      (.node (off := 3) (num := 4) (e := 4) (rest := [solidus.tail, space.tail]) (one_byte 3 4 rfl (by decide)) rfl small_more))
/-- The table with the codes a and b for the two; the codes of Unicode are 0x2F and 0x20 -/
def table (a b : Nat) : Tables where
  B := smallB
  pos1 := id
  pos2 := fun i => if i = a then 0 else if i = b then 1 else NOTFOUND
  code := fun p => if p = 0 then a else b
  alias := fun i => i + 0x22
  seqs := fun i => [0x23 + i, 0xFE0F, 0x20E3]
theorem together (a b : Nat) (n : a ≠ b) (ha : a < 0x110000 ∧ findPrefix a ranges = -1) (hb : b < 0x110000 ∧ findPrefix b ranges = -1) : Together (table a b) two where
  spells := small_spells
  small := by decide
  code p h := by
    have e (c : Nat) : c / 256 * 256 + c % 256 = c := by omega
    have h : p = 0 ∨ p = 1 := by have : p < 2 := h; omega
    rcases h with rfl | rfl
    · refine ⟨ha.1, ha.2, ?_⟩; show (if a / 256 * 256 + a % 256 = a then 0 else _) = 0; rw [if_pos (e a)]
    · refine ⟨hb.1, hb.2, ?_⟩; show (if b / 256 * 256 + b % 256 = a then 0 else if b / 256 * 256 + b % 256 = b then 1 else NOTFOUND) = 1; rw [e, if_neg (Ne.symm n), if_pos rfl]
  pos c _ _ := by
    show (if c / 256 * 256 + c % 256 = a then 0 else if c / 256 * 256 + c % 256 = b then 1 else NOTFOUND) = NOTFOUND ∨ ((if c / 256 * 256 + c % 256 = a then 0 else if c / 256 * 256 + c % 256 = b then 1 else NOTFOUND) < 2 ∧ (if (if c / 256 * 256 + c % 256 = a then 0 else if c / 256 * 256 + c % 256 = b then 1 else NOTFOUND) = 0 then a else b) = c)
    rw [show c / 256 * 256 + c % 256 = c by omega]
    by_cases x : c = a
    · simp [x]
    · by_cases y : c = b
      · subst y; simp [x]
      · simp [x, y]
  plain := by decide +kernel
/-- The two with their codes -/
theorem real_two : Together (table 0x2F 0x20) two := together _ _ (by decide) (by decide +kernel) (by decide +kernel)
/-- An alias and a named sequence in their place -/
theorem other_two : Together (table 0xf0000 0xf0200) two := together _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem first_name (a b : Nat) : Named (table a b) two a solidus := .table (T := table a b) (names := two) (p := 0) (by decide)
theorem second_name (a b : Nat) : Named (table a b) two b space := .table (T := table a b) (names := two) (p := 1) (by decide)
/-- HANGUL SYLLABLE GA, and CJK UNIFIED IDEOGRAPH-4E00 -/
def ga : List Nat := prefixes.getD 0 [] ++ [71, 65]
def han : List Nat := prefixes.getD 1 [] ++ [52, 69, 48, 48]
theorem ga_name (a b : Nat) : Named (table a b) two 0xAC00 ga := .hangul (l := 0) (v := 0) (t := 0) (by decide) (by decide) (by decide)
theorem han_name (a b : Nat) : Named (table a b) two 0x4E00 han := .derived (i := 1) (by decide) (by decide +kernel)

abbrev F0 : Fns := fns
instance : DecidablePred Hex := fun c => by unfold Hex; infer_instance
def mem (s : List Nat) : Nat → Nat := fun i => s.getD i 0
theorem ends_eq {α : Type} {f : Nat → Option α} {r q : α} (h : Ends' f r) (k : Ends' f q) : r = q := by
  obtain ⟨n, a⟩ := h; obtain ⟨m, b⟩ := k
  have := a m; rw [Nat.add_comm, b n] at this; injection this with this; exact this.symm
theorem ends_g {α β : Type} {f : Nat → Option α} {r : α} (g : α → β) (h : Ends' f r) : Ends' (fun n => (f n).map g) (g r) := ends_map h fun n e => by rw [e]; rfl

theorem findPrefix_wrong1 : ¬ Law { F0 with findPrefix := fun _ => -1 } := fun q => absurd ((q.findPrefix 0x4DBF 1).2 (.inl ⟨(0x3400, 0x4DBF, 1), by decide +kernel, by decide, by decide, rfl⟩)) (by decide +kernel)
theorem findPrefix_wrong2 : ¬ Law { F0 with findPrefix := fun c => findPrefix (c + 1) ranges } := fun q => absurd ((q.findPrefix 0x4DBF 1).2 (.inl ⟨(0x3400, 0x4DBF, 1), by decide +kernel, by decide, by decide, rfl⟩)) (by decide +kernel)
theorem findPrefix_wrong3 : ¬ Law { F0 with findPrefix := fun c => if findPrefix c ranges = 3 then 1 else findPrefix c ranges } := fun q => absurd ((q.findPrefix 0xF900 3).2 (.inl ⟨(0xF900, 0xFA6D, 3), by decide +kernel, by decide, by decide, rfl⟩)) (by decide +kernel)
theorem findPrefix_wrong4 : ¬ Law { F0 with findPrefix := fun c => match ranges.find? (fun r => c ≤ r.2.1) with | some r => r.2.2 | none => -1 } := fun q => absurd ((q.findPrefix 0x41 (-1)).2 (.inr ⟨rfl, by decide +kernel⟩)) (by decide +kernel)
/-- 261 in two bytes -/
def longB : Bytes := mem [0x85, 2, 9]
theorem long_num : Number longB 0 261 2 := ⟨.more (by decide) (.last (by decide)), by decide⟩
theorem varint_wrong1 : ¬ Law { F0 with varint := fun B i => (i + 1, byte B i % 128) } := fun q => absurd (q.varint longB 0 261 2 long_num) (by decide +kernel)
theorem varint_wrong2 : ¬ Law { F0 with varint := fun B i => let r := Una.varint B i; if r.1 = i + 2 then (r.1, byte B i % 128 * 128 + byte B (i + 1)) else r } := fun q => absurd (q.varint longB 0 261 2 long_num) (by decide +kernel)
theorem varint_wrong3 : ¬ Law { F0 with varint := fun B i => ((Una.varint B i).1 - 1, (Una.varint B i).2) } := fun q => absurd (q.varint longB 0 261 2 long_num) (by decide +kernel)
theorem matchEdge_wrong1 : ¬ Law { F0 with matchEdge := fun _ _ _ _ _ _ => 1 } := fun q => absurd (q.matchEdge smallB (mem [83, 81, 65]) 3 [80, 65] 14 1 (by decide) (by decide) (by decide +kernel)) (by decide +kernel)
theorem matchEdge_wrong2 : ¬ Law { F0 with matchEdge := fun B m n s l p => max 0 (Una.matchEdge B m n s l p) } := fun q => absurd (q.matchEdge smallB (mem [83, 80, 66]) 3 [80, 65] 14 1 (by decide) (by decide) (by decide +kernel)) (by decide +kernel)
theorem matchEdge_wrong3 : ¬ Law { F0 with matchEdge := fun B m n s l p => if (List.range s).all fun i => byte B (l + i) = m (p + i) then 1 else 0 } := fun q => absurd (q.matchEdge smallB (mem [83, 112, 97]) 3 [80, 65] 14 1 (by decide) (by decide) (by decide +kernel)) (by decide +kernel)
theorem matchEdge_wrong4 : ¬ Law { F0 with matchEdge := fun B m _ s l p => matchLoop B l m p s 0 } := fun q => absurd (q.matchEdge smallB (mem [83, 80, 65]) 2 [80, 65] 14 1 (by decide) (by decide) (by decide +kernel)) (by decide +kernel)
theorem matchEdge_wrong5 : ¬ Law { F0 with matchEdge := fun B m n s l _ => Una.matchEdge B m n s l 0 } := fun q => absurd (q.matchEdge smallB (mem [83, 80, 65]) 3 [80, 65] 14 1 (by decide) (by decide) (by decide +kernel)) (by decide +kernel)
theorem decodeNode_wrong1 : ¬ Law { F0 with decodeNode := fun B i => ((decodeNode B i).1, false) } := fun q => absurd (q.decodeNode longB 0 261 2 long_num) (by decide +kernel)
theorem decodeNode_wrong2 : ¬ Law { F0 with decodeNode := fun B i => (i + 1, (decodeNode B i).2) } := fun q => absurd (q.decodeNode longB 0 261 2 long_num) (by decide +kernel)
theorem decodeNode_wrong3 : ¬ Law { F0 with decodeNode := fun B i => ((decodeNode B i).1, true) } := fun q => absurd (q.decodeNode smallB 0 4 1 (one_byte 0 4 rfl (by decide))) (by decide +kernel)
theorem isFinal_wrong1 : ¬ Law { F0 with isFinal := fun _ _ => false } := fun q => absurd (q.isFinal longB 0 261 2 long_num) (by decide +kernel)
theorem isFinal_wrong2 : ¬ Law { F0 with isFinal := fun _ _ => true } := fun q => absurd (q.isFinal smallB 0 4 1 (one_byte 0 4 rfl (by decide))) (by decide +kernel)
theorem isFinal_wrong3 : ¬ Law { F0 with isFinal := fun B i => (varint B i).2 ≠ 0 } := fun q => absurd (q.isFinal smallB 0 4 1 (one_byte 0 4 rfl (by decide))) (by decide +kernel)
theorem descendants_wrong1 : ¬ Law { F0 with descendants := fun B i => (varint B i).2 } := fun q => absurd (q.descendants longB 0 261 2 long_num) (by decide +kernel)
theorem descendants_wrong2 : ¬ Law { F0 with descendants := fun B i => byte B i / 2 } := fun q => absurd (q.descendants longB 0 261 2 long_num) (by decide +kernel)
theorem descendants_wrong3 : ¬ Law { F0 with descendants := fun B i => (varint B i).2 / 2 + 1 } := fun q => absurd (q.descendants longB 0 261 2 long_num) (by decide +kernel)
theorem decodeEdge_wrong1 : ¬ Law { F0 with decodeEdge := fun B f p i => (decodeEdge B f p i).map fun e => { e with target := e.target - p } } := fun q => absurd (q.decodeEdge smallB true 7 4 56 5 [79, 76, 73, 68, 85, 83] 6 (one_byte 4 56 rfl (by decide)) (by decide) (by unfold Label; decide +kernel)) (by decide +kernel)
theorem decodeEdge_wrong2 : ¬ Law { F0 with decodeEdge := fun B f p i => (decodeEdge B f p i).map fun e => { e with last := !e.last } } := fun q => absurd (q.decodeEdge smallB true 7 4 56 5 [79, 76, 73, 68, 85, 83] 6 (one_byte 4 56 rfl (by decide)) (by decide) (by unfold Label; decide +kernel)) (by decide +kernel)
theorem decodeEdge_wrong3 : ¬ Law { F0 with decodeEdge := fun B f p i => (decodeEdge B f p i).map fun e => { e with size := byte B (e.label - 1), label := e.label } } := fun q => absurd (q.decodeEdge smallB true 7 1 11 2 [83] 2 (one_byte 1 11 rfl (by decide)) (by decide) (by unfold Label; decide +kernel)) (by decide +kernel)
theorem decodeEdge_wrong4 : ¬ Law { F0 with decodeEdge := fun B _ p i => decodeEdge B false p i } := fun q => absurd (q.noEdge smallB 0 19 20 (one_byte 19 0 rfl (by decide))) (by decide +kernel)

theorem dawg_true (s : List Nat) (n : Nat) : Ends' (fun f => lookupDawg smallB f (mem s) n) (match two.findIdx? (· == text (mem s) n) with | some p => (p : Int) | none => -1) := lookup_law smallB (mem s) n small_spells
theorem lookupDawg_wrong1 : ¬ Law { F0 with lookupDawg := fun _ _ _ _ => some (-1) } := fun q => absurd (ends_eq (q.lookupDawg smallB two (mem space) 5 small_spells) (ends_const (-1))) (by decide +kernel)
theorem lookupDawg_wrong2 : ¬ Law { F0 with lookupDawg := fun B f m n => (Una.lookupDawg B f m n).map fun r => if (List.range n).all fun i => up (m i) = m i then r else -1 } := fun q =>
  absurd (ends_eq (q.lookupDawg smallB two (mem [115, 80, 65, 67, 69]) 5 small_spells) (ends_g (fun r => if (List.range 5).all fun i => up (mem [115, 80, 65, 67, 69] i) = mem [115, 80, 65, 67, 69] i then r else -1) (dawg_true [115, 80, 65, 67, 69] 5))) (by decide +kernel)
theorem lookupDawg_wrong3 : ¬ Law { F0 with lookupDawg := fun B f m n => (Una.lookupDawg B f m n).map (min 0) } := fun q => absurd (ends_eq (q.lookupDawg smallB two (mem space) 5 small_spells) (ends_g (min 0) (dawg_true space 5))) (by decide +kernel)
theorem lookupDawg_wrong4 : ¬ Law { F0 with lookupDawg := fun B f m n => (Una.lookupDawg B f m n).map (max 0) } := fun q => absurd (ends_eq (q.lookupDawg smallB two (mem space) 4 small_spells) (ends_g (max 0) (dawg_true space 4))) (by decide +kernel)
/-- What the law says of a wrong search for the name at a place, when it ends with w -/
theorem inverse_no {F : Fns} (q : Law F) (b p : Nat) (w : Bool × List Nat) (hb : 1 ≤ b) (s : List Nat) (hs : two[p]? = some s) (h : Ends' (fun n => F.inverseDawg smallB n b p) w)
    (n : ¬ (w.2.length ≤ b ∧ (if s.length + 1 < b then w = (true, s ++ [0]) else w.1 = false))) : False := by
  obtain ⟨r, a, k⟩ := q.inverseDawg smallB two b p small_spells hb
  rw [ends_eq a h, hs] at k; exact n k
theorem inverse_true (b p : Nat) (r : Bool × List Nat) (n : Nat) (h : inverseDawg smallB n b p = some r) : Ends' (fun n => inverseDawg smallB n b p) r := turns_ends ((turns_iff _ _ _).1 ⟨n, h⟩)
theorem inverseDawg_wrong1 : ¬ Law { F0 with inverseDawg := fun _ _ _ _ => some (false, []) } := fun q => inverse_no q 7 1 _ (by decide) space rfl (ends_const _) (by decide +kernel)
theorem inverseDawg_wrong2 : ¬ Law { F0 with inverseDawg := fun B n b p => Una.inverseDawg B n b (p - 1) } := fun q => inverse_no q 20 1 _ (by decide) space rfl (inverse_true 20 0 (true, solidus ++ [0]) 20 (by decide +kernel)) (by decide +kernel)
theorem inverseDawg_wrong3 : ¬ Law { F0 with inverseDawg := fun B n b p => (Una.inverseDawg B n b p).map fun r => (r.1, r.2.dropLast) } := fun q => inverse_no q 20 1 _ (by decide) space rfl (ends_g (fun r => (r.1, r.2.dropLast)) (inverse_true 20 1 (true, space ++ [0]) 20 (by decide +kernel))) (by decide +kernel)
theorem inverseDawg_wrong4 : ¬ Law { F0 with inverseDawg := fun B n _ p => Una.inverseDawg B n 256 p } := fun q => inverse_no q 4 1 _ (by decide) space rfl (inverse_true 256 1 (true, space ++ [0]) 20 (by decide +kernel)) (by decide +kernel)

/-- GGA: the longest leading consonant is GG, the second one. -/
theorem findSyllable_wrong1 : ¬ Law { F0 with findSyllable := fun m n c p => match (List.range n).find? fun i => same m (syl c i) with | some i => ((syl c i).length, i) | none => (0, p) } := fun q => absurd ((q.findSyllable (mem [71, 71, 65]) 0 (-1)).1 1 (by decide) (by decide +kernel)) (by decide +kernel)
theorem findSyllable_wrong2 : ¬ Law { F0 with findSyllable := fun _ _ _ p => (0, p) } := fun q => absurd ((q.findSyllable (mem [71, 71, 65]) 0 (-1)).1 1 (by decide) (by decide +kernel)) (by decide +kernel)
theorem findSyllable_wrong3 : ¬ Law { F0 with findSyllable := fun m n c p => ((Una.findSyllable m n c p).1, (Una.findSyllable m n c p).2 + 1) } := fun q => by
  rcases (q.findSyllable (mem [71, 65]) 0 (-1)).2 with ⟨i, _, a, b, d, _⟩ | ⟨a, _⟩
  · have e : i = 1 := by have : ((Una.findSyllable (mem [71, 65]) 19 0 (-1)).2 + 1 = (i : Int)) := a; rw [show (Una.findSyllable (mem [71, 65]) 19 0 (-1)).2 = 0 by decide +kernel] at this; omega
    subst e; exact absurd b (by decide +kernel)
  · exact absurd a (by decide +kernel)
theorem findSyllable_wrong4 : ¬ Law { F0 with findSyllable := fun m n c _ => Una.findSyllable m n c 0 } := fun q => by
  rcases (q.findSyllable (mem [88]) 1 (-1)).2 with ⟨i, a, _, b, _⟩ | ⟨a, _⟩
  · have : ∀ i, i < 21 → same (mem [88]) (syl 1 i) = false := by decide +kernel
    rw [this i a] at b; simp at b
  · exact absurd a (by decide +kernel)
theorem parseHex_wrong1 : ¬ Law { F0 with parseHex := fun m n => hexLoop m n.toNat 0 0 } := fun q => absurd ((q.parseHex (mem [52, 69, 48]) 3 0x4E0).1 (by decide +kernel)).1 (by decide)
theorem parseHex_wrong2 : ¬ Law { F0 with parseHex := fun m n => if m 0 = 48 then parseHex (fun i => m (i + 1)) (n - 1) else parseHex m n } := fun q => absurd ((q.parseHex (mem [48, 52, 69, 48, 48]) 5 0x4E00).1 (by decide +kernel)).2.2.1 (by decide)
theorem parseHex_wrong3 : ¬ Law { F0 with parseHex := fun m n => if (List.range n.toNat).all fun i => up (m i) = m i then parseHex m n else none } := fun q => absurd ((q.parseHex (mem [52, 101, 48, 48]) 4 0x4E00).2 (by decide +kernel)) (by decide +kernel)
theorem parseHex_wrong4 : ¬ Law { F0 with parseHex := fun m n => if n < 4 ∨ n > 6 ∨ m 0 = 48 then none else hexLoop m n.toNat 0 0 } := fun q => absurd ((q.parseHex (mem [49, 49, 48, 48, 48, 48]) 6 0x110000).1 (by decide +kernel)).2.2.2.2.2 (by decide)
theorem parseHex_wrong5 : ¬ Law { F0 with parseHex := fun m n => parseHex m (if n < 0 then 4 else n) } := fun q => absurd (q.parseNone (mem [52, 69, 48, 48]) (-1) (by decide)) (by decide +kernel)

/-- What the law says of a wrong getname() for a character with the name s -/
theorem getname_no {F : Fns} (q : Law F) (self : Self) (c b : Nat) (k : Bool) (s : List Nat) (w : Bool × List Nat) (nm : Named (table 0x2F 0x20) two c s) (hb : s.length + 1 < b ∧ 27 ≤ b) (hd : ¬ Hidden self k c)
    (h : Ends' (fun n => F.getucname (table 0x2F 0x20) self n c b k) w) (n : w ≠ (true, s ++ [0])) : False := by
  obtain ⟨r, a, _, t, _⟩ := q.getucname _ two self c b k real_two (by omega)
  exact n (by rw [← ends_eq a h]; exact t s nm hd hb.1 fun _ => hb.2)
theorem getname_hidden {F : Fns} (q : Law F) (self : Self) (c : Nat) (k : Bool) (w : Bool × List Nat) (hd : Hidden self k c) (h : Ends' (fun n => F.getucname (table 0xf0000 0xf0200) self n c 256 k) w) (n : w.1 = true) : False := by
  obtain ⟨r, a, _, _, t⟩ := q.getucname _ two self c 256 k other_two (by decide)
  rw [ends_eq a h] at t; obtain ⟨_, _, x, _⟩ := t n; exact x hd
theorem shown (c : Nat) (k : Bool) (h : isAlias c = false ∧ isSeq c = false) : ¬ Hidden none k c := by unfold Hidden; simp [h.1, h.2]
theorem getucname_wrong1 : ¬ Law { F0 with getucname := fun _ _ _ _ _ _ => some (false, []) } := fun q => getname_no q none 0x20 256 false space _ (second_name _ _) (by decide) (shown _ _ (by decide)) (ends_const _) (by decide)
theorem getucname_wrong2 : ¬ Law { F0 with getucname := fun T s n c b k => (Una.getucname T s n c b k).map fun r => (r.1, r.2.map low) } := fun q => getname_no q none 0x4E00 256 false han (true, (han ++ [0]).map low) (han_name _ _) (by decide +kernel) (shown _ _ (by decide)) (ends_g (fun r => (r.1, r.2.map low)) (f := fun n => Una.getucname (table 0x2F 0x20) none n 0x4E00 256 false) (r := (true, han ++ [0])) ⟨0, fun _ => rfl⟩) (by decide +kernel)
/-- The older database is not asked. -/
theorem getucname_wrong3 : ¬ Law { F0 with getucname := fun T _ n c b k => Una.getucname T none n c b k } := fun q => getname_hidden q (some fun _ => 0) 0xAC00 false (true, ga ++ [0]) (.inr ⟨_, rfl, rfl⟩) ⟨0, fun _ => rfl⟩ rfl
/-- An alias is told when it was not asked for. -/
theorem getucname_wrong4 : ¬ Law { F0 with getucname := fun T s n c b _ => Una.getucname T s n c b true } := fun q => by
  obtain ⟨r, a, _, t, _⟩ := getucname_law other_two none 0xf0000 256 true (by decide)
  have e := t solidus (first_name _ _) (by unfold Hidden; simp) (by decide) (by decide)
  exact getname_hidden q none 0xf0000 false r (.inl ⟨by decide, .inl rfl⟩) a (by rw [e])
/-- The place in the buffer is not looked at. -/
theorem getucname_wrong5 : ¬ Law { F0 with getucname := fun T s n c _ k => Una.getucname T s n c 256 k } := fun q => by
  obtain ⟨r, a, b, _⟩ := q.getucname (table 0x2F 0x20) two none 0xAC00 5 false real_two (by decide)
  rw [ends_eq a (q := (true, ga ++ [0])) ⟨0, fun _ => rfl⟩] at b; exact absurd b (by decide +kernel)
theorem capiGetucname_wrong1 : ¬ Law { F0 with capiGetucname := fun T n c b _ => Una.getucname T none n c b false } := fun q => by
  obtain ⟨r, a, _, t, _⟩ := q.capiGetucname _ two 0xf0000 256 true other_two (by decide)
  have e := t solidus (first_name _ _) (by unfold Hidden; simp) (by decide) (by decide)
  rw [ends_eq a (q := (false, [])) ⟨0, fun _ => rfl⟩] at e; exact absurd e (by decide)
theorem capiGetucname_wrong2 : ¬ Law { F0 with capiGetucname := fun T n c b k => Una.getucname T (some fun _ => 0) n c b k } := fun q => by
  obtain ⟨r, a, _, t, _⟩ := q.capiGetucname _ two 0xAC00 256 true real_two (by decide)
  have e := t ga (ga_name _ _) (shown _ _ (by decide)) (by decide +kernel) (by decide)
  rw [ends_eq a (q := (false, [])) ⟨0, fun _ => rfl⟩] at e; exact absurd e (by decide)
theorem capiGetucname_wrong3 : ¬ Law { F0 with capiGetucname := fun T n c _ k => Una.getucname T none n c 256 k } := fun q => by
  obtain ⟨r, a, b, _⟩ := q.capiGetucname (table 0x2F 0x20) two 0xAC00 5 false real_two (by decide)
  rw [ends_eq a (q := (true, ga ++ [0])) ⟨0, fun _ => rfl⟩] at b; exact absurd b (by decide +kernel)

/-- What the law says of a wrong getcode() for a text, when it ends with w -/
theorem getcode_no {F : Fns} (q : Law F) (s : List Nat) (c : Nat) (w : Option Nat) (e : Ends (mem s s.length)) (h : Ends' (fun n => F.getcode (table 0x2F 0x20) n (mem s) s.length) w) (n : ¬ (w = some c ↔ Named (table 0x2F 0x20) two c (text (mem s) s.length))) : False := by
  obtain ⟨r, a, b⟩ := q.getcode _ two (mem s) s.length real_two e
  rw [ends_eq a h] at b; exact n (b c)
theorem getcode_wrong1 : ¬ Law { F0 with getcode := fun _ _ _ _ => some none } := fun q => getcode_no q ga 0xAC00 none (.inl (by decide +kernel)) (ends_const _) (by rw [show text (mem ga) ga.length = ga by decide +kernel]; simp [ga_name])
/-- Small letters are not taken. -/
theorem getcode_wrong2 : ¬ Law { F0 with getcode := fun T n m l => (Una.getcode T n m l).map fun r => if (List.range l).all fun i => up (m i) = m i then r else none } := fun q =>
  getcode_no q (ga.map low) 0xAC00 none (.inl (by decide +kernel)) ⟨0, fun _ => rfl⟩ (by rw [show text (mem (ga.map low)) (ga.map low).length = ga by decide +kernel]; simp [ga_name])
/-- More may come after a syllable. -/
theorem getcode_wrong3 : ¬ Law { F0 with getcode := fun T n m _ => Una.getcode T n m 18 } := fun q => by
  refine getcode_no q (ga ++ [33]) 0xAC00 (some 0xAC00) (.inl (by decide +kernel)) ⟨0, fun _ => rfl⟩ fun h => ?_
  have := (back_law real_two (ga_name 0x2F 0x20)).1 _ (h.1 rfl)
  exact absurd this (by decide +kernel)
/-- The prefix is not compared with the range. -/
theorem getcode_wrong4 : ¬ Law { F0 with getcode := fun T n m l => if same m (prefixes.getD 2 []) then some (parseHex (fun j => m (17 + j)) ((l : Int) - 17)) else Una.getcode T n m l } := fun q => by
  have t : text (mem (prefixes.getD 2 [] ++ [52, 69, 48, 48])) (prefixes.getD 2 [] ++ [52, 69, 48, 48]).length = prefixes.getD 2 [] ++ [52, 69, 48, 48] := by decide +kernel
  refine getcode_no q (prefixes.getD 2 [] ++ [52, 69, 48, 48]) 0x4E00 (some 0x4E00) (.inl (by decide +kernel)) ⟨0, fun _ => (if_pos (by decide +kernel)).trans (by decide +kernel)⟩ fun h => ?_
  have := (back_law real_two (han_name 0x2F 0x20)).1 _ (h.1 rfl)
  rw [t] at this; exact absurd this (by decide +kernel)
theorem checkAlias_wrong1 : ¬ Law { F0 with checkAlias := fun _ c _ => (true, c) } := fun q => absurd (q.checkAlias (table 0x2F 0x20) 0xf0200 false) (by decide +kernel)
theorem checkAlias_wrong2 : ¬ Law { F0 with checkAlias := fun T c k => ((Una.checkAlias T c k).1, c) } := fun q => absurd (q.checkAlias (table 0x2F 0x20) 0xf0000 false) (by decide +kernel)
theorem checkAlias_wrong3 : ¬ Law { F0 with checkAlias := fun T c _ => Una.checkAlias T c false } := fun q => absurd (q.checkAlias (table 0x2F 0x20) 0xf0200 true) (by decide +kernel)
/-- What getcode() of the capsule gives for SOLIDUS as an alias and SPACE as a named sequence -/
theorem capi_true (s : List Nat) (c : Nat) (k : Bool) (e : Ends (mem s s.length)) (nm : Named (table 0xf0000 0xf0200) two c (text (mem s) s.length)) :
    Ends' (fun n => capiGetcode (table 0xf0000 0xf0200) n (mem s) s.length k) (!(isSeq c && !k), some (if isAlias c then c - 0xf0000 + 0x22 else c)) := by
  obtain ⟨r, a, b, _⟩ := capi_law other_two (mem s) s.length k e
  rw [b c nm] at a; exact a
theorem capi_no {F : Fns} (q : Law F) (s : List Nat) (c : Nat) (k : Bool) (w : Bool × Option Nat) (e : Ends (mem s s.length)) (nm : Named (table 0xf0000 0xf0200) two c (text (mem s) s.length)) (h : Ends' (fun n => F.capiGetcode (table 0xf0000 0xf0200) n (mem s) s.length k) w)
    (n : w ≠ (!(isSeq c && !k), some (if isAlias c then c - 0xf0000 + 0x22 else c))) : False := by
  obtain ⟨r, a, b, _⟩ := q.capiGetcode _ two (mem s) s.length k other_two e
  exact n (by rw [← ends_eq a h]; exact b c nm)
theorem solidus_text : Named (table 0xf0000 0xf0200) two 0xf0000 (text (mem solidus) solidus.length) := by rw [show text (mem solidus) solidus.length = solidus by decide +kernel]; exact first_name _ _
theorem space_text : Named (table 0xf0000 0xf0200) two 0xf0200 (text (mem space) space.length) := by rw [show text (mem space) space.length = space by decide +kernel]; exact second_name _ _
theorem capiGetcode_wrong1 : ¬ Law { F0 with capiGetcode := fun T n m l k => (Una.capiGetcode T n m l k).map fun r => (true, r.2) } := fun q => capi_no q space 0xf0200 false _ (.inl (by decide)) space_text (ends_g (fun r => (true, r.2)) (capi_true space 0xf0200 false (.inl (by decide)) space_text)) (by decide +kernel)
theorem capiGetcode_wrong2 : ¬ Law { F0 with capiGetcode := fun T n m l _ => Una.capiGetcode T n m l false } := fun q => capi_no q space 0xf0200 true _ (.inl (by decide)) space_text (capi_true space 0xf0200 false (.inl (by decide)) space_text) (by decide +kernel)
theorem capiGetcode_wrong3 : ¬ Law { F0 with capiGetcode := fun T n m l k => (Una.capiGetcode T n m l k).map fun r => (r.1, r.2.map fun c => if c = 0x22 then 0xf0000 else c) } := fun q => capi_no q solidus 0xf0000 true _ (.inl (by decide)) solidus_text (ends_g (fun r => (r.1, r.2.map fun c => if c = 0x22 then 0xf0000 else c)) (capi_true solidus 0xf0000 true (.inl (by decide)) solidus_text)) (by decide +kernel)

theorem small_names : ∀ n ∈ two, n.length < 255 ∧ 0 ∉ n := by decide +kernel
theorem name_wrong1 : ¬ Law { F0 with name := fun _ _ _ _ d => some (if d then .default else .valueError "no such name") } := fun q => by
  obtain ⟨r, a, b, _⟩ := q.name _ two none 0xAC00 true real_two small_names
  have := b ga (ga_name _ _) (shown _ _ (by decide)); rw [ends_eq a (ends_const _)] at this; simp at this
theorem name_wrong2 : ¬ Law { F0 with name := fun T _ n c d => Una.name T none n c d } := fun q => by
  obtain ⟨r, a, _, b⟩ := q.name _ two (some fun _ => 0) 0xAC00 true real_two small_names
  have := b fun _ _ => .inr ⟨_, rfl, rfl⟩
  rw [ends_eq a (q := .bytes ga) ⟨0, fun _ => rfl⟩] at this; simp at this
theorem name_wrong3 : ¬ Law { F0 with name := fun T s n c _ => Una.name T s n c false } := fun q => by
  obtain ⟨r, a, _, b⟩ := q.name _ two none 0xf0000 true other_two small_names
  have := b fun _ _ => .inl ⟨by decide, .inl rfl⟩
  rw [ends_eq a (q := .valueError "no such name") ⟨0, fun _ => rfl⟩] at this; simp at this
theorem lookup_true (a b : Nat) (t : Together (table a b) two) (self : Self) (s : List Nat) (hs : s.length ≤ 256) (c : Nat) (nm : Named (table a b) two c (s.map up)) :
    Ends' (fun n => lookup (table a b) self n s) (if isSeq c then (if self.isSome then .keyError "undefined character name '%s'" (s.takeWhile (· ≠ 0)) else .chars [0x23 + (c - 0xf0200), 0xFE0F, 0x20E3])
      else if isAlias c then (if self.isSome then .keyError "undefined character name '%s'" (s.takeWhile (· ≠ 0)) else .chars [c - 0xf0000 + 0x22]) else .chars [c]) := by
  obtain ⟨r, x, y, _⟩ := lookup_all t self s hs
  rw [y c nm] at x; exact x
theorem lookup_wrong1 : ¬ Law { F0 with lookup := fun T _ n s => Una.lookup T none n s } := fun q => by
  obtain ⟨r, a, b, _⟩ := q.lookup _ two (some fun _ => 255) solidus other_two (by decide)
  have := b 0xf0000 (first_name _ _)
  rw [ends_eq a (lookup_true _ _ other_two none solidus (by decide) 0xf0000 (first_name _ _))] at this; exact absurd this (by decide +kernel)
/-- An alias is not taken for its character. -/
theorem lookup_wrong2 : ¬ Law { F0 with lookup := fun T o n s => (Una.lookup T o n s).map fun r => if r = .chars [0x22] then .chars [0xf0000] else r } := fun q => by
  obtain ⟨r, a, b, _⟩ := q.lookup _ two none solidus other_two (by decide)
  have := b 0xf0000 (first_name _ _)
  rw [ends_eq a (ends_g (fun r => if r = .chars [0x22] then .chars [0xf0000] else r) (lookup_true _ _ other_two none solidus (by decide) 0xf0000 (first_name _ _)))] at this; exact absurd this (by decide +kernel)
theorem lookup_wrong3 : ¬ Law { F0 with lookup := fun T o n s => Una.lookup T o n (s.take 256) } := fun q => absurd (q.lookupLong (table 0x2F 0x20) none (ga ++ List.replicate 300 33) 0 (by decide +kernel)) (by decide +kernel)
/-- The text has the whole name, with what comes after a 0. -/
theorem lookup_wrong4 : ¬ Law { F0 with lookup := fun T o n s => (Una.lookup T o n s).map fun r : Out => match r with | .keyError t _ => .keyError t s | r => r } := fun q => by
  obtain ⟨r, a, _, b⟩ := q.lookup _ two none (ga ++ [0, 33]) real_two (by decide +kernel)
  have := b fun c h => by
    have e : (ga ++ [0, 33]).map up = ga ++ [0, 33] := by decide +kernel
    rw [e] at h
    have n := (named_bytes small_names h).2
    exact n (by simp)
  rw [ends_eq a (q := .keyError "undefined character name '%s'" (ga ++ [0, 33])) ⟨0, fun _ => rfl⟩] at this; exact absurd this (by decide +kernel)
theorem lookup_wrong5 : ¬ Law { F0 with lookup := fun T o n s => (Una.lookup T o n s).map fun r : Out => match r with | .keyError t _ => .keyError t [] | r => r } := fun q => by
  obtain ⟨r, a, b, _⟩ := q.lookup _ two (some fun _ => 255) solidus other_two (by decide)
  have := b 0xf0000 (first_name _ _)
  rw [ends_eq a (ends_g (β := Out) (fun r : Out => match r with | .keyError t _ => .keyError t [] | r => r) (lookup_true _ _ other_two (some fun _ => 255) solidus (by decide) 0xf0000 (first_name _ _)))] at this; exact absurd this (by decide +kernel)

end PyLean.CoreLibs.Una
