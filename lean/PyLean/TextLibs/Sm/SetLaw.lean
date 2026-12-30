import PyLean.TextLibs.Sm.Store

/-! ShareableList.__setitem__ on the cells of a list -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

theorem codeOf_lt (v : Val) : codeOf v < 4 := by unfold codeOf; split <;> (try split) <;> omega
theorem short_of {f : Fmt} {n : Nat} (hf : (∀ m, f = .s m → m = n)) (s : (Bd.num (n : Int)).length ≤ 7) : f.text.length ≤ 8 := by
  cases f with
  | s m => cases hf m rfl; show (Bd.num (n : Int) ++ cs "s").length ≤ 8; rw [List.length_append]; exact Nat.add_le_add s (Nat.le_refl 1)
  | _ => decide +kernel
/-- `l[i] = v` with the outcome r leaves the list with one other cell, of the format f and with what the read gives; the place keeps its size, and the object is the same but for the bytes of its block. -/
def Puts (g : SL → Pos → Val → Except X Unit × SL) (l : SL) (c : List Cell) (k : Nat) (i : Int) (v : Val) (r : Except X Unit) (f : Fmt) (val : Except X V) : Prop :=
  ∃ l' y, g l (.num i) v = (r, l') ∧ l' = { l with shm.buf := l'.shm.buf } ∧ Holds l' (c.set k y) ∧ y.f = f ∧ y.data.length = (c.getD k y).data.length ∧ y.read = val
theorem set_mid {α : Type} (a : List α) (x y : α) (b : List α) : (a ++ x :: b).set a.length y = a ++ y :: b := by rw [List.set_append_right _ _ (Nat.le_refl _)]; simp
theorem next_at (o : Int) (a : List Cell) (x : Cell) (b : List Cell) : (ends o (a ++ x :: b))[a.length + 1]? = some (o + (datas a).length + x.data.length) := by
  have := ends_at o (a ++ [x]) b; simp [datas] at this; simp [datas, this]; omega
/-- What setItem() does behind its checks -/
theorem put_holds {l a x b} (h : Holds l (a ++ x :: b)) (f : Fmt) (v : Val) (w : V) (hf : f.size ≤ x.data.length) (whole : ∀ m, f = .s m → m = x.data.length) :
    ∃ l1 l2 d, setFmt l a.length f.text v = (.ok (), l1) ∧ packInto l1.shm.buf (dataStart l + (0 + (datas a).length : Int)) f w = ((packed f w).map fun _ => (), l2.shm.buf) ∧ l2 = { l1 with shm.buf := l2.shm.buf } ∧ l2 = { l with shm.buf := l2.shm.buf } ∧ l1 = { l with shm.buf := l1.shm.buf } ∧
      Holds l2 (a ++ ⟨f, codeOf v, d ++ x.data.drop f.size⟩ :: b) ∧ (d ++ x.data.drop f.size).length = x.data.length ∧ (∀ q, packed f w = .ok q → d = q) ∧ ∀ q, packed f w = .error q → d = List.replicate f.size 0 := by
  obtain ⟨rest, e⟩ := h.bytes
  obtain ⟨l1, h1, h2, d, h3, h4, h5, h6⟩ := put_mid h e f v w hf
  have s : (d ++ x.data.drop f.size).length = x.data.length := by simp [h4]; omega
  have sm := (h.ok x (by simp)).small
  refine ⟨l1, { l with shm.buf := some (bytesOf (a ++ ⟨f, codeOf v, d ++ x.data.drop f.size⟩ :: b) rest) }, d, h1, h3, by rw [h2], rfl, h2, holds_put h e ⟨by rw [s]; exact hf, short_of whole sm, codeOf_lt v, fun n q => by rw [s]; exact whole n q, by rw [s]; exact sm⟩ s, s, h5, h6⟩
theorem setItem_num {l a x b} (h : Holds l (a ++ x :: b)) {i : Int} (hi : within l i = a.length) (v : Val) (f : Fmt) (w : V)
    (c : (lenOf v.v = none ∧ fmtOf v = .ok f ∧ w = v.v ∧ f.size = 8 ∧ ∀ m, f ≠ .s m) ∨ ((lenOf v.v).isNone = false ∧ f = .s x.data.length ∧ encoded v.v = .ok w ∧ ((bytesIn w).getD []).length ≤ x.data.length)) (r : 8 ≤ x.data.length) :
    ∃ l' d, setItem l (.num i) v = ((packed f w).map fun _ => (), l') ∧ l' = { l with shm.buf := l'.shm.buf } ∧ Holds l' (a ++ ⟨f, codeOf v, d ++ x.data.drop f.size⟩ :: b) ∧ (d ++ x.data.drop f.size).length = x.data.length ∧ (∀ q, packed f w = .ok q → d = q) ∧ ∀ q, packed f w = .error q → d = List.replicate f.size 0 := by
  have hs : f.size ≤ x.data.length := by
    rcases c with c | c
    · rw [c.2.2.2.1]; exact r
    · rw [c.2.1]; exact Nat.le_refl _
  have whole : ∀ m, f = .s m → m = x.data.length := fun m q => by
    rcases c with c | c
    · exact absurd q (c.2.2.2.2 m)
    · rw [c.2.1] at q; cases q; rfl
  obtain ⟨l1, l2, d, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := put_holds h f v w hs whole
  refine ⟨l2, d, ?_, h4, h6, h7, h8, h9⟩
  unfold setItem; dsimp only; rw [hi, pick_nat, h.offs, ends_at]; dsimp only
  rw [getFmt_mid h]; simp only [instead]
  have fin : (match setFmt l a.length f.text v with
      | (.error e, l) => ((.error e, l) : Except X Unit × SL)
      | (.ok _, l1) => match Fmt.of f.text with | none => (.error badShape, l1) | some f => match packInto l1.shm.buf (dataStart l1 + (0 + (datas a).length : Int)) f w with | (r, b) => (r, { l1 with shm.buf := b })) = ((packed f w).map fun _ => (), l2) := by
    have hd : dataStart l1 = dataStart l := by rw [h5]; rfl
    rw [h1]; dsimp only; rw [of_text]; dsimp only; rw [hd, h2]; exact congrArg _ h3.symm
  rcases c with ⟨c1, c2, c3, c4, _⟩ | ⟨c1, c2, c3, c4⟩
  · rw [if_pos (by rw [c1]; rfl), c2]; subst c3; exact fin
  · rw [if_neg (by rw [c1]; decide), show ((a.length : Int) + 1) = ((a.length + 1 : Nat) : Int) by omega, pick_nat, next_at]; dsimp only; rw [c3]; dsimp only
    rw [if_neg (by omega)]
    have t : (0 + ((datas a).length : Int) + x.data.length - (0 + (datas a).length)) = x.data.length := by omega
    cases q : x.f.text.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 q) (text_ne _)
    | some z =>
      dsimp only; rw [t]
      have : (if z = 115 then x.f.text else Bd.num (x.data.length : Int) ++ cs "s") = f.text := by
        split
        · next hz =>
          subst hz; rw [c2]; cases g : x.f with
          | s n => rw [(h.ok x (by simp)).whole n g]
          | _ => rw [g] at q; exact absurd q (by decide +kernel)
        · rw [c2]; rfl
      rw [this]; exact fin

/-- What `l[i] = v` does, for a list with the cells c -/
structure Sets (g : SL → Pos → Val → Except X Unit × SL) (l : SL) (c : List Cell) (k : Nat) (cap : Nat) (i : Int) (v : Val) : Prop where
  int : ∀ j, v = ⟨.int j, none⟩ → fits j → Puts g l c k i v (.ok ()) .int (.ok (.int j))
  /-- an int that needs more than 64 bits: struct.error, and the item is 0 from then on -/
  wide : ∀ j, v = ⟨.int j, none⟩ → ¬fits j → Puts g l c k i v (.error (structX (cs "'q' format requires -9223372036854775808 <= number <= 9223372036854775807"))) .int (.ok (.int 0))
  float : ∀ x, v = ⟨fltV x, none⟩ → Puts g l c k i v (.ok ()) .float (.ok (fltV x))
  bool : ∀ b, v = ⟨.bool b, none⟩ → Puts g l c k i v (.ok ()) .bool (.ok (.bool b))
  none : v = ⟨.none, none⟩ → Puts g l c k i v (.ok ()) .none (.ok .none)
  str : ∀ t b, v.v = .str t → utf8 t = .ok b → b.length ≤ cap → Puts g l c k i v (.ok ()) (.s cap) (decoded (rstrip0 b))
  bytes : ∀ b, v.v = bytesV b → b.length ≤ cap → Puts g l c k i v (.ok ()) (.s cap) (.ok (bytesV (rstrip0 b)))
  long : ∀ b, (v.v = bytesV b ∨ ∃ t, v.v = .str t ∧ utf8 t = .ok b) → cap < b.length → g l (.num i) v = (.error (builtinX "ValueError" [] (cs "bytes/str item exceeds available storage")), l)
  code : ∀ t e, v.v = .str t → utf8 t = .error e → g l (.num i) v = (.error e, l)
  other : lenOf v.v = Option.none → tyOf v = Option.none → g l (.num i) v = (.error (builtinX "KeyError" ["LookupError"] (tyText v)), l)
theorem puts_of {l a x b} {k i v r f val} (hk : k = a.length) (d : Bytes) {l'} (h1 : setItem l (.num i) v = (r, l')) (h2 : l' = { l with shm.buf := l'.shm.buf }) (h3 : Holds l' (a ++ ⟨f, codeOf v, d⟩ :: b)) (h4 : d.length = x.data.length) (h5 : (⟨f, codeOf v, d⟩ : Cell).read = val) :
    Puts setItem l (a ++ x :: b) k i v r f val := by
  subst hk; exact ⟨l', ⟨f, codeOf v, d⟩, h1, h2, by rw [set_mid]; exact h3, rfl, by simp [h4], h5⟩
theorem bytes_ne_str (b : T) (t : T) : bytesV b ≠ .str t := by intro h; cases h
theorem len_bytes (b : T) : lenOf (bytesV b) = some b.length := by show (bytesIn (bytesV b)).map List.length = _; rw [bytesIn_some.2 rfl]; rfl
theorem enc_bytes (b : T) : encoded (bytesV b) = .ok (bytesV b) := rfl
theorem code_bytes (b : T) (s) : codeOf ⟨bytesV b, s⟩ = 2 := by unfold codeOf; dsimp only; rw [len_bytes]; rfl
theorem flt_in (x : F64) : fltOf (fltV x) = some x := by show (if cs "float" = cs "float" then some (F64.ofBits x.bits) else none) = _; rw [if_pos rfl, F64.ofBits_bits]
theorem setItem_sets {l a x b} (h : Holds l (a ++ x :: b)) (r : 8 ≤ x.data.length) {i : Int} (hi : within l i = a.length) (v : Val) : Sets setItem l (a ++ x :: b) a.length x.data.length i v := by
  have nb : ∀ {d : Bytes} {n : Nat}, d.length = n → (d ++ x.data.drop x.data.length) = d := fun _ => by simp
  constructor
  · rintro j rfl f
    obtain ⟨l', d, h1, h2, h3, h4, h5, -⟩ := setItem_num h hi ⟨.int j, none⟩ .int (.int j) (.inl ⟨rfl, rfl, rfl, rfl, fun _ => nofun⟩) r
    have p : packed .int (.int j) = .ok (le8 j) := if_pos f
    rw [p] at h1; cases h5 _ p; exact puts_of rfl _ h1 h2 h3 h4 (read_int f _)
  · rintro j rfl f
    obtain ⟨l', d, h1, h2, h3, h4, -, h5⟩ := setItem_num h hi ⟨.int j, none⟩ .int (.int j) (.inl ⟨rfl, rfl, rfl, rfl, fun _ => nofun⟩) r
    have p : packed .int (.int j) = .error wideX := if_neg f
    rw [p] at h1; cases h5 _ p; exact puts_of rfl _ h1 h2 h3 h4 (read_zero _)
  · rintro z rfl
    obtain ⟨l', d, h1, h2, h3, h4, h5, -⟩ := setItem_num h hi ⟨fltV z, none⟩ .float (fltV z) (.inl ⟨rfl, by unfold fmtOf tyOf; simp [flt_in, fltV]; rfl, rfl, rfl, fun _ => nofun⟩) r
    have p : packed .float (fltV z) = .ok (le8 z.bits) := by show (match fltOf (fltV z) with | some x => (Except.ok (le8 x.bits) : Except X Bytes) | none => .error badShape) = _; rw [flt_in]
    rw [p] at h1; cases h5 _ p; exact puts_of rfl _ h1 h2 h3 h4 (read_float z _)
  · rintro z rfl
    obtain ⟨l', d, h1, h2, h3, h4, h5, -⟩ := setItem_num h hi ⟨.bool z, none⟩ .bool (.bool z) (.inl ⟨rfl, rfl, rfl, rfl, fun _ => nofun⟩) r
    cases h5 _ rfl; exact puts_of rfl _ h1 h2 h3 h4 (read_bool z _)
  · rintro rfl
    obtain ⟨l', d, h1, h2, h3, h4, h5, -⟩ := setItem_num h hi ⟨.none, none⟩ .none .none (.inl ⟨rfl, rfl, rfl, rfl, fun _ => nofun⟩) r
    cases h5 _ rfl; exact puts_of rfl _ h1 h2 h3 h4 (read_none _)
  · obtain ⟨w, sub⟩ := v; rintro t c rfl u z
    obtain ⟨l', d, h1, h2, h3, h4, h5, -⟩ := setItem_num h hi ⟨.str t, sub⟩ (.s x.data.length) (bytesV c) (.inr ⟨rfl, rfl, by show (utf8 t).map bytesV = _; rw [u]; rfl, by rw [bytesIn_some.2 rfl]; exact z⟩) r
    rw [packed_s] at h1; cases h5 _ (packed_s _ _); refine puts_of rfl _ h1 h2 h3 h4 ?_
    show (⟨.s x.data.length, 1, padTo x.data.length c ++ x.data.drop x.data.length⟩ : Cell).read = _
    rw [nb (padTo_length _ _), read_str, List.take_of_length_le z]
  · obtain ⟨w, sub⟩ := v; rintro c rfl z
    obtain ⟨l', d, h1, h2, h3, h4, h5, -⟩ := setItem_num h hi ⟨bytesV c, sub⟩ (.s x.data.length) (bytesV c) (.inr ⟨by rw [len_bytes]; rfl, rfl, rfl, by rw [bytesIn_some.2 rfl]; exact z⟩) r
    rw [packed_s] at h1; cases h5 _ (packed_s _ _); refine puts_of rfl _ h1 h2 h3 h4 ?_
    rw [code_bytes]; show (⟨.s x.data.length, 2, padTo x.data.length c ++ x.data.drop x.data.length⟩ : Cell).read = _
    rw [nb (padTo_length _ _), read_bytes, List.take_of_length_le z]
  · intro c hc z
    have e1 : (lenOf v.v).isNone = false := by
      rcases hc with q | ⟨t, q, _⟩
      · rw [q, len_bytes]; rfl
      · rw [q]; rfl
    have e2 : encoded v.v = .ok (bytesV c) := by
      rcases hc with q | ⟨t, q, u⟩
      · rw [q]; rfl
      · rw [q]; show (utf8 t).map bytesV = _; rw [u]; rfl
    unfold setItem; dsimp only; rw [hi, pick_nat, h.offs, ends_at]; dsimp only; rw [getFmt_mid h]; simp only [instead]
    rw [if_neg (by rw [e1]; decide), show ((a.length : Int) + 1) = ((a.length + 1 : Nat) : Int) by omega, pick_nat, next_at]; dsimp only; rw [e2]; dsimp only
    rw [bytesIn_some.2 rfl, if_pos (by simp; omega)]; rfl
  · intro t e hv u
    have e1 : (lenOf v.v).isNone = false := by rw [hv]; rfl
    have e2 : encoded v.v = .error e := by rw [hv]; show (utf8 t).map bytesV = _; rw [u]; rfl
    unfold setItem; dsimp only; rw [hi, pick_nat, h.offs, ends_at]; dsimp only; rw [getFmt_mid h]; simp only [instead]
    rw [if_neg (by rw [e1]; decide), show ((a.length : Int) + 1) = ((a.length + 1 : Nat) : Int) by omega, pick_nat, next_at]; dsimp only; rw [e2]
  · intro e1 e2
    unfold setItem; dsimp only; rw [hi, pick_nat, h.offs, ends_at]; dsimp only; rw [getFmt_mid h]; simp only [instead]
    rw [if_pos (by rw [e1]; rfl)]; unfold fmtOf; rw [e2]; rfl
theorem setItem_out {l c} (h : Holds l c) {i : Int} (hi : (c.length : Int) ≤ i ∨ i < -(2 * c.length + 1)) (v : Val) : setItem l (.num i) v = (.error (builtinX "IndexError" ["LookupError"] (cs "assignment index out of range")), l) := by
  unfold setItem; dsimp only; unfold within
  by_cases p : 0 ≤ i
  · rw [if_pos p, h.offs]
    by_cases q : (c.length : Int) = i
    · subst q; rw [pick_nat, ends_last]; dsimp only
      have : getFmt l c.length = .error (indexX "Requested position out of range.") := by unfold getFmt; dsimp only; rw [show (if (0 : Int) ≤ (c.length : Int) then (c.length : Int) else c.length + l.len) = c.length from if_pos (by omega), if_pos (by rw [h.len]; omega)]
      rw [this]; rfl
    · rw [pick_none (.inl (by rw [ends_length]; omega))]; rfl
  · rw [if_neg p, h.offs, h.len, pick_none (.inr (by rw [ends_length]; omega))]; rfl

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm
