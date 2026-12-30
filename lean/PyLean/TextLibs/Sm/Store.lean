import PyLean.TextLibs.Sm.Layout

/-! What the writes of the class do to the cells of a ShareableList, and what a value is when it is read again -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Struct (twos signedOf)
open PyLean.Binary64 (F64)

theorem padTo_length (n : Nat) (b : Bytes) : (padTo n b).length = n := by unfold padTo; simp; omega
theorem packed_length {f v d} (h : packed f v = .ok d) : d.length = f.size := by
  unfold packed at h; split at h
  · split at h <;> cases h; exact le8_length _
  · split at h <;> cases h; exact le8_length _
  · cases h; rfl
  · cases h; rfl
  · split at h <;> cases h; exact padTo_length _ _
  · cases h
theorem packed_s (n : Nat) (t : T) : packed (.s n) (bytesV t) = .ok (padTo n t) := by
  show (match bytesIn (bytesV t) with | some b => (Except.ok (padTo n b) : Except X Bytes) | none => .error badShape) = _
  rw [show bytesIn (bytesV t) = some t from bytesIn_some.2 rfl]
/-- One pack_into() on a place inside the block: the bytes of the value, or zeros when it cannot be packed -/
theorem packInto_at {b : Bytes} {off : Int} {f : Fmt} {v : V} (a s c : Bytes) (e : b = a ++ (s ++ c)) (o : off = a.length) (h : s.length = f.size) :
    packInto (some b) off f v = match packed f v with | .ok d => (.ok (), some (a ++ (d ++ c))) | .error x => (.error x, some (a ++ (List.replicate f.size 0 ++ c))) := by
  unfold packInto; rw [write_at a s c e o (by simpa using h)]; dsimp only
  cases p : packed f v with
  | error x => rfl
  | ok d => dsimp only; rw [write_at a s c e o (by rw [h, packed_length p])]

/-! ### One item is written -/
theorem ends_same (o : Int) (a : List Cell) {x y : Cell} (b) (h : y.data.length = x.data.length) : ends o (a ++ y :: b) = ends o (a ++ x :: b) := by
  induction a generalizing o with | nil => simp [ends, h] | cons c a ih => simp [ends, ih]
theorem heads_same (a : List Cell) {x y : Cell} (b) (h : y.data.length = x.data.length) : heads (a ++ y :: b) = heads (a ++ x :: b) := by
  unfold heads; rw [ends_same 0 a b h]; simp
/-- l' is l with the cell y in the place of x: everything else of the block is as it was. -/
theorem holds_put {l a x b y} (h : Holds l (a ++ x :: b)) {rest} (e : l.shm.buf = some (bytesOf (a ++ x :: b) rest)) (ok : y.Ok) (s : y.data.length = x.data.length) :
    Holds { l with shm.buf := some (bytesOf (a ++ y :: b) rest) } (a ++ y :: b) := by
  refine ⟨by simpa using h.len, by rw [ends_same 0 a b s]; exact h.offs, ⟨rest, rfl⟩, fun z hz => ?_, by simpa using h.small.1, by have := h.small.2; simpa [datas, s] using this⟩
  rcases List.mem_append.1 hz with q | q
  · exact h.ok z (by simp [q])
  · rcases List.mem_cons.1 q with rfl | q
    · exact ok
    · exact h.ok z (by simp [q])
/-- The two writes of _set_packing_format_and_transform() -/
theorem setFmt_mid {l a x b rest} (h : Holds l (a ++ x :: b)) (e : l.shm.buf = some (bytesOf (a ++ x :: b) rest)) (t : T) (v : Val) (y : Cell) (hy : padTo 8 y.f.text = padTo 8 t) (hc : y.code = codeOf v) (hd : y.data = x.data) :
    setFmt l a.length t v = (.ok (), { l with shm.buf := some (bytesOf (a ++ y :: b) rest) }) := by
  unfold setFmt; rw [if_neg (by rw [h.len]; simp; omega), e]
  rw [packInto_at (heads (a ++ x :: b) ++ (datas (a ++ x :: b) ++ fmts a)) (padTo 8 x.f.text) (fmts b ++ (codes (a ++ x :: b) ++ rest))]
  · have p : packed (.s 8) (bytesV t) = .ok (padTo 8 t) := packed_s 8 t
    rw [p]; dsimp only
    rw [write_at (heads (a ++ x :: b) ++ (datas (a ++ x :: b) ++ (fmts a ++ (padTo 8 t ++ (fmts b ++ codes a))))) [x.code] (codes b ++ rest)]
    · dsimp only; congr 4
      simp [bytesOf, heads_same a b (show y.data.length = x.data.length by rw [hd]), fmts, codes, datas, hy, hc, hd]
    · simp [codes]
    · rw [codesAt_eq h]; simp [codes_length, fmts_length, padTo_length]; omega
    · rfl
  · simp [bytesOf, fmts]
  · rw [fmtsAt_eq h]; simp [fmts_length]; omega
  · exact padTo_length _ _
/-- Both parts of a store: the format with the back transform, then the value, or zeros when it cannot be packed -/
theorem put_mid {l a x b rest} (h : Holds l (a ++ x :: b)) (e : l.shm.buf = some (bytesOf (a ++ x :: b) rest)) (f : Fmt) (v : Val) (w : V) (hf : f.size ≤ x.data.length) :
    ∃ l1, setFmt l a.length f.text v = (.ok (), l1) ∧ l1 = { l with shm.buf := l1.shm.buf } ∧ ∃ d, packInto l1.shm.buf (dataStart l + (0 + (datas a).length : Int)) f w = ((packed f w).map fun _ => (), some (bytesOf (a ++ ⟨f, codeOf v, d ++ x.data.drop f.size⟩ :: b) rest)) ∧
      d.length = f.size ∧ (∀ q, packed f w = .ok q → d = q) ∧ ∀ q, packed f w = .error q → d = List.replicate f.size 0 := by
  let y : Cell := ⟨f, codeOf v, x.data⟩
  refine ⟨_, setFmt_mid h e f.text v y rfl rfl rfl, rfl, ?_⟩
  have key : ∀ d : Bytes, d.length = f.size → heads (a ++ x :: b) ++ datas a ++ (d ++ (x.data.drop f.size ++ (datas b ++ (fmts (a ++ y :: b) ++ (codes (a ++ y :: b) ++ rest))))) = bytesOf (a ++ ⟨f, codeOf v, d ++ x.data.drop f.size⟩ :: b) rest := fun d hd => by
    have s : (⟨f, codeOf v, d ++ x.data.drop f.size⟩ : Cell).data.length = x.data.length := by simp [hd]; omega
    unfold bytesOf; rw [heads_same a b s]; simp [datas, fmts, codes, y]
  have P := packInto_at (v := w) (f := f) (off := dataStart l + (0 + (datas a).length : Int)) (heads (a ++ x :: b) ++ datas a) (x.data.take f.size) (x.data.drop f.size ++ (datas b ++ (fmts (a ++ y :: b) ++ (codes (a ++ y :: b) ++ rest))))
    (b := bytesOf (a ++ y :: b) rest) (by
      unfold bytesOf; rw [heads_same a b (show y.data.length = x.data.length from rfl)]; simp only [datas, List.flatMap_append, List.flatMap_cons, List.append_assoc]; congr 2; rw [← List.append_assoc (x.data.take f.size), List.take_append_drop])
    (by rw [starts h]; simp) (by simp; omega)
  cases q : packed f w with
  | ok d => rw [q] at P; exact ⟨d, P.trans (by dsimp only; rw [key d (packed_length q)]; rfl), packed_length q, fun _ g => (by cases g; rfl), fun _ g => by cases g⟩
  | error z => rw [q] at P; exact ⟨_, P.trans (by dsimp only; rw [key _ (by simp)]; rfl), by simp, fun _ g => (by cases g), fun _ _ => rfl⟩

/-! ### Reading what was written -/
theorem read_int {i : Int} (h : fits i) (r : Bytes) : (⟨.int, 0, le8 i ++ r⟩ : Cell).read = .ok (.int i) := by
  unfold Cell.read; dsimp only [Fmt.size]; rw [List.take_append_of_le_length (by rw [le8_length]; omega), List.take_of_length_le (by rw [le8_length]; omega)]; simp only [unpacked, backTo, de8_le8 h]
theorem read_zero (r : Bytes) : (⟨.int, 0, List.replicate 8 0 ++ r⟩ : Cell).read = .ok (.int 0) := by rfl
theorem read_float (x : F64) (r : Bytes) : (⟨.float, 0, le8 x.bits ++ r⟩ : Cell).read = .ok (fltV x) := by
  unfold Cell.read; dsimp only [Fmt.size]; rw [List.take_append_of_le_length (by rw [le8_length]; omega), List.take_of_length_le (by rw [le8_length]; omega)]; simp only [unpacked, backTo]
  have : leVal (le8 x.bits) = x.bits := by
    have := Struct.twos_unsigned 8 x.bits (by omega) (by show (x.bits : Int) < 18446744073709551616; have : x.bits < 18446744073709551616 := x.isLt; omega)
    exact Int.ofNat.inj this
  rw [this, F64.ofBits_bits]
theorem read_bool (b : Bool) (r : Bytes) : (⟨.bool, 0, List.replicate 7 0 ++ [if b = true then 1 else 0] ++ r⟩ : Cell).read = .ok (.bool b) := by cases b <;> rfl
theorem read_none (r : Bytes) : (⟨.none, 3, List.replicate 8 0 ++ r⟩ : Cell).read = .ok .none := rfl
theorem rstrip0_padded (n : Nat) (b : Bytes) : rstrip0 (padTo n b) = rstrip0 (b.take n) := by
  unfold rstrip0 padTo; rw [List.reverse_append, List.reverse_replicate, List.dropWhile_append_of_pos (by simp)]
theorem read_bytes (n : Nat) (b : Bytes) : (⟨.s n, 2, padTo n b⟩ : Cell).read = .ok (bytesV (rstrip0 (b.take n))) := by
  unfold Cell.read; rw [List.take_of_length_le (by rw [padTo_length]; exact Nat.le_refl _)]; simp only [unpacked, backTo]
  rw [show bytesIn (bytesV (padTo n b)) = some (padTo n b) from bytesIn_some.2 rfl]; dsimp only; rw [rstrip0_padded]
theorem read_str (n : Nat) (b : Bytes) : (⟨.s n, 1, padTo n b⟩ : Cell).read = decoded (rstrip0 (b.take n)) := by
  unfold Cell.read; rw [List.take_of_length_le (by rw [padTo_length]; exact Nat.le_refl _)]; simp only [unpacked, backTo]
  rw [show bytesIn (bytesV (padTo n b)) = some (padTo n b) from bytesIn_some.2 rfl]; dsimp only; rw [rstrip0_padded]
/-- Without its zeros at the end -/
theorem rstrip0_of {b : Bytes} (k : Nat) (h : ∀ c, b.getLast? = some c → c ≠ 0) : rstrip0 (b ++ List.replicate k 0) = b := by
  unfold rstrip0; rw [List.reverse_append, List.reverse_replicate, List.dropWhile_append_of_pos (by simp)]
  have : b.reverse.dropWhile (fun c => decide (c = 0)) = b.reverse := by
    cases q : b.reverse with
    | nil => rfl
    | cons c r => rw [List.dropWhile_cons_of_neg]; have := h c (by rw [← List.head?_reverse, q]; rfl); simpa using this
  rw [this, List.reverse_reverse]
theorem utf8_ok {t : T} (h : ∀ c ∈ t, noSur c = true) : utf8 t = .ok (t.flatMap UnicodeObj.utf8EncodeChar) := (encodeBy_iff.1 ⟨fun _ => rfl, fun a c m b e _ n _ _ => by rw [h c (by simp [e])] at n; cases n⟩).symm
theorem encode_last {c : Nat} (h : c ≠ 0) : ∀ d, (UnicodeObj.utf8EncodeChar c).getLast? = some d → d ≠ 0 := by
  intro d; unfold UnicodeObj.utf8EncodeChar; split
  · intro e; cases e; exact h
  · split
    · intro e; simp at e; omega
    · split <;> (intro e; simp at e; omega)
/-- A text without a NUL at its end, with k NULs behind it, whose UTF-8 has room, is read as the text. -/
theorem str_back {t : T} {k n : Nat} (v : ∀ c ∈ t, c ≤ UnicodeObj.maxUnicode ∧ UnicodeObj.isSurrogate c = false) (l : ∀ c, t.getLast? = some c → c ≠ 0) (r : ((t ++ List.replicate k 0).flatMap UnicodeObj.utf8EncodeChar).length ≤ n) :
    decoded (rstrip0 (((t ++ List.replicate k 0).flatMap UnicodeObj.utf8EncodeChar).take n)) = .ok (.str t) := by
  rw [List.take_of_length_le r, List.flatMap_append]
  have z : (List.replicate k 0).flatMap UnicodeObj.utf8EncodeChar = List.replicate k 0 := by induction k with | zero => rfl | succ k ih => simp only [List.replicate_succ, List.flatMap_cons]; rw [ih (Nat.le_trans (by simp [List.replicate_succ]) r)]; rfl
  rw [z, rstrip0_of]
  · unfold decoded; rw [PyLean.TextLibs.Url.utf8Decode_flatMap _ _ v]
  · intro c hc
    rcases List.eq_nil_or_concat t with rfl | ⟨a, d, rfl⟩
    · cases hc
    · have ld := l d (by simp)
      rw [List.concat_eq_append, List.flatMap_append, List.flatMap_singleton, List.getLast?_append] at hc
      cases q : (UnicodeObj.utf8EncodeChar d).getLast? with
      | some e => rw [q] at hc; cases hc; exact encode_last ld _ q
      | none => exact absurd (List.getLast?_eq_none_iff.1 q) (by unfold UnicodeObj.utf8EncodeChar; split <;> (try split) <;> (try split) <;> simp)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm
