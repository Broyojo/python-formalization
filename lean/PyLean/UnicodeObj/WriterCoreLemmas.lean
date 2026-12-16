import PyLean.UnicodeObj.WriterCore
import PyLean.UnicodeObj.ObjectWriterProps

/-!
Lemmas for `WriterCoreProps.lean`: the arithmetic of kinds, the helpers of `WriterCore.lean`
(`PyUnicode_New`, the copies, `_PyUnicode_ResizeCompact`), and the writer's invariant `Inv`.
-/

namespace PyLean.UnicodeObj.WCore

open PyLean PyLean.UnicodeObj

/-! ## Kinds -/

/-- A `PyUnicode_MAX_CHAR_VALUE`. -/
def LimitVal (m : Nat) : Prop := m = 127 ∨ m = 255 ∨ m = 65535 ∨ m = 0x10ffff

theorem limitOf_eq (m : Nat) : limitOf m =
    if m < 128 then 127 else if m < 256 then 255 else if m < 65536 then 65535 else 0x10ffff := by
  unfold limitOf kindOfMax
  by_cases h1 : m < 128 <;> by_cases h2 : m < 256 <;> by_cases h3 : m < 65536 <;>
    simp [h1, h2, h3, capOf]

theorem limitOf_lim (m : Nat) : LimitVal (limitOf m) := by
  rw [limitOf_eq]; unfold LimitVal; repeat' split
  all_goals omega

theorem le_limitOf {m : Nat} (h : m ≤ maxUnicode) : m ≤ limitOf m := by
  rw [limitOf_eq]; unfold maxUnicode at h; repeat' split
  all_goals omega

theorem limitOf_ge (m : Nat) : 127 ≤ limitOf m := by
  rw [limitOf_eq]; repeat' split
  all_goals omega

theorem limitOf_le {v m : Nat} (hv : LimitVal v) (h : m ≤ v) : limitOf m ≤ v := by
  rw [limitOf_eq]; unfold LimitVal at hv; repeat' split
  all_goals omega

theorem limitOf_id {v : Nat} (hv : LimitVal v) : limitOf v = v := by
  rw [limitOf_eq]; unfold LimitVal at hv; repeat' split
  all_goals omega

theorem limitOf_max (a b : Nat) : limitOf (max a b) = max (limitOf a) (limitOf b) := by
  rw [limitOf_eq, limitOf_eq a, limitOf_eq b]
  repeat' split
  all_goals omega

theorem limitOf_mono {a b : Nat} (h : a ≤ b) : limitOf a ≤ limitOf b := by
  rw [limitOf_eq, limitOf_eq b]
  repeat' split
  all_goals omega

theorem limitOf_max127 (m : Nat) : limitOf (max m 127) = limitOf m := by
  rw [limitOf_eq, limitOf_eq m]
  repeat' split
  all_goals omega

theorem limitOf_max_small (m c : Nat) (hc : c ≤ 127) : limitOf (max m c) = limitOf m := by
  rw [limitOf_eq, limitOf_eq m]
  repeat' split
  all_goals omega

theorem LimitVal.ge {v : Nat} (hv : LimitVal v) : 127 ≤ v := by unfold LimitVal at hv; omega

theorem LimitVal.le {v : Nat} (hv : LimitVal v) : v ≤ maxUnicode := by
  unfold LimitVal at hv; unfold maxUnicode; omega

theorem LimitVal.max {a b : Nat} (ha : LimitVal a) (hb : LimitVal b) : LimitVal (max a b) := by
  unfold LimitVal at *; omega

theorem kindOf_mono {a b : Nat} (h : a ≤ b) : kindOf a ≤ kindOf b := by
  unfold kindOf; repeat' split
  all_goals omega

theorem kindOf_cases (v : Nat) : kindOf v = 1 ∨ kindOf v = 2 ∨ kindOf v = 4 := by
  unfold kindOf; repeat' split
  all_goals omega

/-- `capOf ∘ kindOfMax` is `limitOf`. -/
theorem kindOfMax_limitOf (m : Nat) : kindOfMax (limitOf m) = kindOfMax m := by
  rw [limitOf_eq]; unfold kindOfMax; repeat' split
  all_goals first | rfl | omega

theorem le_maxCharOf {s : Str} {c : Nat} (h : c ∈ s) : c ≤ maxCharOf s := foldl_max_mem s 0 c h

theorem maxCharOf_le {s : Str} {m : Nat} (h : ∀ c ∈ s, c ≤ m) : maxCharOf s ≤ m :=
  foldl_max_le s 0 m (Nat.zero_le _) h

theorem maxCharOf_nil : maxCharOf [] = 0 := rfl

theorem maxCharOf_valid {s : Str} (h : ∀ c ∈ s, c ≤ maxUnicode) : maxCharOf s ≤ maxUnicode :=
  maxCharOf_le h

theorem strMaxv_lim (s : Str) : LimitVal (strMaxv s) := limitOf_lim _

theorem mem_le_strMaxv {s : Str} (hs : ∀ c ∈ s, c ≤ maxUnicode) {c : Nat} (h : c ∈ s) :
    c ≤ strMaxv s :=
  Nat.le_trans (le_maxCharOf h) (le_limitOf (maxCharOf_valid hs))

/-! ## Lists -/

theorem take_store (l s : List Nat) (i : Nat) (h : i + s.length ≤ l.length) :
    (l.take i ++ s ++ l.drop (i + s.length)).take (i + s.length) = l.take i ++ s := by
  have hi : (l.take i).length = i := by simp; omega
  rw [List.append_assoc, List.take_append, hi]
  simp only [Nat.add_sub_cancel_left]
  rw [List.take_append]
  simp only [Nat.sub_self, List.take_zero, List.append_nil, List.take_length]
  rw [List.take_of_length_le (by omega)]

theorem length_store (l s : List Nat) (i : Nat) (h : i + s.length ≤ l.length) :
    (l.take i ++ s ++ l.drop (i + s.length)).length = l.length := by
  simp; omega

theorem mem_store {l s : List Nat} {i m : Nat} (hl : ∀ c ∈ l, c ≤ m) (hs : ∀ c ∈ s, c ≤ m) :
    ∀ c ∈ l.take i ++ s ++ l.drop (i + s.length), c ≤ m := by
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · exact hl c (List.mem_of_mem_take hc)
  · exact hs c hc
  · exact hl c (List.mem_of_mem_drop hc)

theorem take_take_le (l : List Nat) {i j : Nat} (h : j ≤ i) : (l.take i).take j = l.take j := by
  rw [List.take_take]; congr 1; omega

/-! ## Objects -/

/-- The type invariant of a str object: its kind's limit, every character within it, and a
`Py_ssize_t` length. -/
structure BufOK (b : SObj) : Prop where
  lim : LimitVal b.maxv
  chars : ∀ c ∈ b.chars, c ≤ b.maxv
  len : (b.chars.length : Int) ≤ ssizeMax

theorem ssizeMax_eq : ssizeMax = 9223372036854775807 := by decide

theorem pyNew_cases (A : Alloc) {n : Int} {m : Nat} (hn : 0 ≤ n) (hm : m ≤ maxUnicode) :
    (n = 0 ∧ pyNew A n m = .ok emptyObj) ∨ pyNew A n m = .error noMem ∨
    (0 < n ∧ pyNew A n m = .ok ⟨List.replicate n.toNat 0, limitOf m, .fresh⟩) := by
  unfold pyNew
  by_cases h0 : n = 0
  · left; simp [h0]
  · right
    have hm' : ¬ m > maxUnicode := by omega
    have hneg : ¬ n < 0 := by omega
    simp only [h0, hm', hneg, ↓reduceIte]
    split
    · left; rfl
    · split
      · left; rfl
      · right; exact ⟨by omega, rfl⟩

theorem emptyObj_ok : BufOK emptyObj :=
  ⟨Or.inl rfl, by simp [emptyObj], by simp [emptyObj, ssizeMax_eq]⟩

theorem fresh_ok {n : Int} (hn : 0 ≤ n) (hn' : n ≤ ssizeMax) (m : Nat) :
    BufOK ⟨List.replicate n.toNat 0, limitOf m, .fresh⟩ := by
  refine ⟨limitOf_lim m, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_replicate] at hc
    omega
  · simp only [List.length_replicate]; omega

theorem store_some {b : SObj} {i : Nat} {s : Str} (hf : b.origin = .fresh)
    (hl : i + s.length ≤ b.chars.length) (hc : ∀ c ∈ s, c ≤ b.maxv) :
    store b i s = some { b with chars := b.chars.take i ++ s ++ b.chars.drop (i + s.length) } := by
  unfold store SObj.modifiable
  have h1 : (b.origin == .fresh) = true := by rw [hf]; rfl
  have h2 : s.all (· ≤ b.maxv) = true := by
    rw [List.all_eq_true]; intro c hcs; exact decide_eq_true (hc c hcs)
  simp [h1, h2, hl]

/-- A copy of the first `i` characters of `old` into a new str of the writer's. -/
theorem fastCopy_ok {nb old : SObj} {i : Nat} (hnb : nb.origin = .fresh ∨ i = 0)
    (hi : i ≤ nb.chars.length) (hi2 : i ≤ old.chars.length)
    (hc : ∀ c ∈ old.chars, c ≤ nb.maxv) (hn : ∀ c ∈ nb.chars, c ≤ nb.maxv) :
    ∃ nb', fastCopy nb old i = some nb' ∧ nb'.maxv = nb.maxv ∧ nb'.origin = nb.origin ∧
      nb'.chars.length = nb.chars.length ∧ nb'.chars.take i = old.chars.take i ∧
      ∀ c ∈ nb'.chars, c ≤ nb'.maxv := by
  unfold fastCopy
  by_cases h0 : i = 0
  · subst h0
    exact ⟨nb, by simp, rfl, rfl, rfl, by simp, hn⟩
  · have hf : nb.origin = .fresh := hnb.resolve_right h0
    have hlen : (old.chars.take i).length = i := by simp; omega
    have hl : 0 + (old.chars.take i).length ≤ nb.chars.length := by omega
    have hcs : ∀ c ∈ old.chars.take i, c ≤ nb.maxv := fun c h => hc c (List.mem_of_mem_take h)
    let cs := nb.chars.take 0 ++ old.chars.take i ++ nb.chars.drop (0 + (old.chars.take i).length)
    refine ⟨{ nb with chars := cs },
      by simp only [h0, ↓reduceIte]; exact store_some hf hl hcs, rfl, rfl, ?_, ?_, ?_⟩
    · exact length_store _ _ _ hl
    · have := take_store nb.chars (old.chars.take i) 0 hl
      simp only [hlen, Nat.zero_add] at this
      simp only [cs, hlen, Nat.zero_add]
      simpa using this
    · exact mem_store hn hcs

theorem resizeCompact_cases (A : Alloc) {u : SObj} (hu : BufOK u) {n : Int} (hn : 0 < n)
    (hn' : n ≤ ssizeMax) :
    resizeCompact A u n = .error noMem ∨ ∃ u', resizeCompact A u n = .ok u' ∧ BufOK u' ∧
      u'.maxv = u.maxv ∧ u'.origin = .fresh ∧ (u'.chars.length : Int) = n ∧
      ∀ j : Nat, (j : Int) ≤ n → j ≤ u.chars.length → u'.chars.take j = u.chars.take j := by
  have hnn : (n.toNat : Int) = n := Int.toNat_of_nonneg (by omega)
  unfold resizeCompact
  by_cases hm : u.modifiable
  · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · left; rfl
    · split
      · left; rfl
      · right
        refine ⟨_, rfl, ⟨hu.lim, ?_, ?_⟩, rfl, ?_, ?_, ?_⟩
        · intro c hc
          simp only [List.mem_append, List.mem_replicate] at hc
          rcases hc with hc | hc
          · exact hu.chars c (List.mem_of_mem_take hc)
          · have := hu.lim.ge; omega
        · simp only [List.length_append, List.length_take, List.length_replicate]; omega
        · unfold SObj.modifiable at hm; simpa [beq_iff_eq] using hm
        · simp only [List.length_append, List.length_take, List.length_replicate]; omega
        · intro j hj hj2
          rw [List.take_append_of_le_length (by simp; omega), List.take_take,
            Nat.min_eq_left (by omega)]
  · simp only [hm, Bool.not_false, ↓reduceIte]
    unfold resizeCopy
    rcases pyNew_cases A (m := u.maxv) (n := n) (by omega) hu.lim.le with ⟨h0, _⟩ | he | ⟨_, he⟩
    · omega
    · left; rw [he]
    · right
      rw [he]
      simp only
      have hmv : limitOf u.maxv = u.maxv := limitOf_id hu.lim
      obtain ⟨nb', hc, hmx, hor, hlen, htake, hch⟩ :=
        fastCopy_ok (nb := ⟨List.replicate n.toNat 0, limitOf u.maxv, .fresh⟩) (old := u)
          (i := min n.toNat u.chars.length) (Or.inl rfl) (by simp; omega) (by omega)
          (by simpa [hmv] using hu.chars) (by intro c hc; simp at hc; have := limitOf_ge u.maxv; omega)
      rw [hc]
      refine ⟨nb', rfl, ⟨?_, hch, ?_⟩, ?_, hor, ?_, ?_⟩
      · rw [hmx]; exact limitOf_lim _
      · rw [hlen]; simp; omega
      · rw [hmx, hmv]
      · rw [hlen]; simp; omega
      · intro j hj hj2
        have h1 : j ≤ min n.toNat u.chars.length := by omega
        rw [← take_take_le nb'.chars h1, htake, take_take_le _ h1]

/-! ## The writer's invariant -/

/-- A readonly writer: `buffer` is a str it may not write to, and `size` is 0 so that the next
`Prepare` copies it (unicode_writer.c:75-84). It is a str, so its kind is canonical. -/
def RO (w : CW) (b : SObj) : Prop :=
  w.readonly = true ∧ w.kind = 0 ∧ w.size = 0 ∧ w.pos = b.chars.length ∧ 0 < w.pos ∧
    b.maxv = limitOf (maxCharOf b.chars)

/-- A writable writer: `kind` and `size` are the buffer's, `pos` within it, and the buffer is its
own, or the empty singleton, which nothing is ever written to. -/
def RW (w : CW) (b : SObj) : Prop :=
  w.readonly = false ∧ w.kind = kindOf b.maxv ∧ w.size = b.chars.length ∧ w.pos ≤ w.size ∧
    (b.origin = .fresh ∨ b.chars = [])

structure Inv (w : CW) : Prop where
  pos : 0 ≤ w.pos
  minLen : 0 ≤ w.minLength
  minLen' : w.minLength ≤ ssizeMax
  minChar : w.minChar ≤ 127
  buf : (w.buffer = none ∧ w.pos = 0 ∧ w.size = 0 ∧ w.maxchar = 0 ∧ w.kind = 0 ∧
      w.readonly = false) ∨
    ∃ b, w.buffer = some b ∧ BufOK b ∧ w.maxchar = b.maxv ∧ (RO w b ∨ RW w b)

theorem update_rw {w : CW} {b : SObj} (h : w.buffer = some b) (hr : w.readonly = false) :
    update w = { w with maxchar := b.maxv, kind := kindOf b.maxv, size := b.chars.length } := by
  unfold update; rw [h]; simp [hr]

theorem update_ro {w : CW} {b : SObj} (h : w.buffer = some b) (hr : w.readonly = true) :
    update w = { w with maxchar := b.maxv, kind := 0, size := 0 } := by
  unfold update; rw [h]; simp [hr]

/-- `update` of a writer holding a writable buffer. -/
theorem inv_update_rw {w : CW} {b : SObj} (h : w.buffer = some b) (hr : w.readonly = false)
    (hb : BufOK b) (hp : 0 ≤ w.pos) (hp' : w.pos ≤ b.chars.length)
    (ho : b.origin = .fresh ∨ b.chars = []) (hm : 0 ≤ w.minLength) (hm' : w.minLength ≤ ssizeMax)
    (hc : w.minChar ≤ 127) : Inv (update w) := by
  rw [update_rw h hr]
  exact ⟨hp, hm, hm', hc, Or.inr ⟨b, h, hb, rfl, Or.inr ⟨hr, rfl, rfl, hp', ho⟩⟩⟩

/-- `text` is what the buffer holds below `pos`. -/
theorem text_some {w : CW} {b : SObj} (h : w.buffer = some b) : text w = b.chars.take w.pos.toNat := by
  unfold text; rw [h]

theorem text_none {w : CW} (h : w.buffer = none) : text w = [] := by
  unfold text; rw [h]

theorem Inv.maxchar_le {w : CW} (hw : Inv w) : w.maxchar ≤ maxUnicode := by
  rcases hw.buf with ⟨_, _, _, h, _⟩ | ⟨b, _, hb, h, _⟩
  · rw [h]; exact Nat.zero_le _
  · rw [h]; exact hb.lim.le

theorem Inv.size_le {w : CW} (hw : Inv w) : w.size ≤ ssizeMax := by
  rcases hw.buf with ⟨_, _, h, _⟩ | ⟨b, _, hb, _, ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩⟩
  · rw [h, ssizeMax_eq]; omega
  · rw [h, ssizeMax_eq]; omega
  · rw [h]; exact hb.len

theorem Inv.pos_le {w : CW} (hw : Inv w) : w.pos ≤ ssizeMax := by
  rcases hw.buf with ⟨_, h, _⟩ | ⟨b, _, hb, _, ⟨_, _, _, h, _⟩ | ⟨_, _, h, h2, _⟩⟩
  · rw [h, ssizeMax_eq]; omega
  · rw [h]; exact hb.len
  · have := hb.len; omega

/-- The chars of the buffer up to `pos`: every one within `maxchar`. -/
theorem Inv.text_le {w : CW} (hw : Inv w) : ∀ c ∈ text w, c ≤ w.maxchar := by
  rcases hw.buf with ⟨h, _⟩ | ⟨b, h, hb, hm, _⟩
  · rw [text_none h]; simp
  · rw [text_some h, hm]; intro c hc; exact hb.chars c (List.mem_of_mem_take hc)

/-- `text` has `pos` characters. -/
theorem Inv.text_length {w : CW} (hw : Inv w) : ((text w).length : Int) = w.pos := by
  rcases hw.buf with ⟨h, hp, _⟩ | ⟨b, h, hb, _, ⟨_, _, _, hp, _⟩ | ⟨_, _, hs, hp, _⟩⟩
  · rw [text_none h, hp]; rfl
  · have := hw.pos; rw [text_some h]; simp; omega
  · have := hw.pos; rw [text_some h]; simp; omega

/-! ## `_PyUnicodeWriter_PrepareInternal` -/

/-- The size `PrepareInternal` allocates for `n` characters: 25% more when `overallocate` is set
and that fits in `Py_ssize_t`, and at least `min_length`. -/
def wantSize (w : CW) (n : Int) : Int :=
  max w.minLength (if w.overallocate = true ∧ n + n / 4 ≤ ssizeMax then n + n / 4 else n)

theorem atLeastMin_overalloc (w : CW) (n : Int) : atLeastMin w (overalloc w n) = wantSize w n := by
  unfold atLeastMin overalloc wantSize
  have e : (n ≤ ssizeMax - n / 4) ↔ (n + n / 4 ≤ ssizeMax) := by omega
  cases w.overallocate <;> simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true,
    decide_eq_true_eq, e, true_and, false_and, ↓reduceIte] <;> (try split) <;> (try split) <;> omega

theorem wantSize_bounds {w : CW} (hw : Inv w) {n : Int} (h0 : 0 ≤ n) (h1 : n ≤ ssizeMax) :
    0 ≤ wantSize w n ∧ wantSize w n ≤ ssizeMax ∧ n ≤ wantSize w n := by
  have := hw.minLen; have := hw.minLen'
  unfold wantSize; split <;> omega

/-- What a successful `PrepareInternal(writer, length, maxchar)` guarantees. -/
structure PrepOK (w w' : CW) (length : Int) (maxchar : Nat) : Prop where
  inv : Inv w'
  text : text w' = text w
  pos : w'.pos = w.pos
  ro : w'.readonly = false
  room : w.pos + length ≤ w'.size
  wide : 0 < w'.size → w'.maxchar = max w.maxchar (limitOf (max maxchar w.minChar))
  size : w'.size = if w.buffer = none ∨ w.size < w.pos + length then wantSize w (w.pos + length)
    else w.size
  over : w'.overallocate = w.overallocate
  minLength : w'.minLength = w.minLength
  minChar : w'.minChar = w.minChar
  fresh : ∃ b, w'.buffer = some b ∧ (0 < w'.size → b.origin = .fresh)

theorem prepOK_of {w w1 : CW} {b : SObj} {length : Int} {maxchar : Nat} (hw : Inv w)
    (h1 : w1.buffer = some b) (hr1 : w1.readonly = false) (hpos : w1.pos = w.pos)
    (hov : w1.overallocate = w.overallocate) (hml : w1.minLength = w.minLength)
    (hmc : w1.minChar = w.minChar) (hb : BufOK b) (hpl : w.pos ≤ b.chars.length)
    (ho : b.origin = .fresh ∨ b.chars = []) (htext : b.chars.take w.pos.toNat = text w)
    (hroom : w.pos + length ≤ b.chars.length)
    (hwide : 0 < b.chars.length → b.maxv = max w.maxchar (limitOf (max maxchar w.minChar)))
    (hsize : (b.chars.length : Int) = if w.buffer = none ∨ w.size < w.pos + length
      then wantSize w (w.pos + length) else w.size) :
    PrepOK w (update w1) length maxchar := by
  rw [update_rw h1 hr1]
  have hp := hw.pos
  refine ⟨?_, ?_, hpos, hr1, ?_, ?_, ?_, hov, hml, hmc, ⟨b, h1, ?_⟩⟩
  · refine ⟨by simp only; omega, by simp only [hml]; exact hw.minLen,
      by simp only [hml]; exact hw.minLen', by simp only [hmc]; exact hw.minChar,
      Or.inr ⟨b, h1, hb, rfl, Or.inr ⟨hr1, rfl, rfl, by simp only; omega, ho⟩⟩⟩
  · rw [← htext]; simp only [text, h1, hpos]
  · simp only; omega
  · intro h; exact hwide (by simpa using h)
  · exact hsize
  · intro h
    rcases ho with ho | ho
    · exact ho
    · simp [ho] at h

theorem prep_overflow (A : Alloc) (w : CW) {length : Int} {maxchar : Nat}
    (h : length > ssizeMax - w.pos) : prepareInternalB update A w length maxchar = (w, .error noMem) := by
  unfold prepareInternalB; simp [h]

theorem prep_spec (A : Alloc) {w : CW} (hw : Inv w) {length : Int} {maxchar : Nat}
    (hl : 0 ≤ length) (hm : maxchar ≤ maxUnicode) :
    ((prepareInternalB update A w length maxchar).2 = .ok () ∧
        PrepOK w (prepareInternalB update A w length maxchar).1 length maxchar) ∨
      prepareInternalB update A w length maxchar = (w, .error noMem) := by
  by_cases hov : length > ssizeMax - w.pos
  · right; exact prep_overflow A w hov
  have hp := hw.pos
  have hnl : 0 ≤ w.pos + length := by omega
  have hnl' : w.pos + length ≤ ssizeMax := by omega
  have hmc := hw.minChar
  have hM : max maxchar w.minChar ≤ maxUnicode := by unfold maxUnicode at *; omega
  obtain ⟨hw0, hw1, hw2⟩ := wantSize_bounds hw hnl hnl'
  have hws := atLeastMin_overalloc w (w.pos + length)
  unfold prepareInternalB
  simp only [hov, ↓reduceIte]
  rcases hw.buf with ⟨hb, hp0, hs0, hm0, hk0, hr0⟩ | ⟨b, hb, hbok, hmx, hro | hrw⟩
  · -- :181-194, no buffer yet
    simp only [hb]
    rw [hws]
    rcases pyNew_cases A hw0 hM with ⟨h0, he⟩ | he | ⟨hpos, he⟩
    · rw [he];try dsimp only
      left
      refine ⟨by first | rfl | trivial, prepOK_of hw rfl hr0 rfl rfl rfl rfl emptyObj_ok (by simp [emptyObj]; omega)
        (Or.inr rfl) (by rw [text_none hb]; simp [emptyObj]) (by simp [emptyObj]; omega)
        (by simp [emptyObj]) (by simp [hb, emptyObj, h0])⟩
    · rw [he]; right; try dsimp only
      rcases w with ⟨buf, _, _, _, _, _, _, _, _⟩
      simp only at hb ⊢; rw [hb]
    · rw [he];try dsimp only
      left
      have hn : (wantSize w (w.pos + length)).toNat = wantSize w (w.pos + length) :=
        Int.toNat_of_nonneg hw0
      refine ⟨by first | rfl | trivial, prepOK_of hw rfl hr0 rfl rfl rfl rfl (fresh_ok hw0 hw1 _) (by simp; omega)
        (Or.inl rfl) (by rw [text_none hb, hp0]; simp) (by simp; omega) ?_ (by simp [hb]; omega)⟩
      intro _; rw [hm0]; simp
  · -- readonly: `size` is 0 and `pos` positive, so this is the resize + widen branch
    obtain ⟨hr, hk, hs, hpe, hpp, _⟩ := hro
    simp only [hb, hr, Bool.or_true, ↓reduceIte]
    have hgrow : w.pos + length > w.size := by omega
    simp only [hgrow, ↓reduceIte]
    rw [hws]
    have hMM : max (max maxchar w.minChar) w.maxchar ≤ maxUnicode := by
      have := hbok.lim.le; rw [← hmx] at this; omega
    rcases pyNew_cases A hw0 hMM with ⟨h0, _⟩ | he | ⟨hpos, he⟩
    · omega
    · rw [he]; right; rfl
    · rw [he]
      have hn : ((wantSize w (w.pos + length)).toNat : Int) = wantSize w (w.pos + length) :=
        Int.toNat_of_nonneg hw0
      have hpn : ((w.pos.toNat : Nat) : Int) = w.pos := Int.toNat_of_nonneg hp
      obtain ⟨nb', hc, hmxv, hor, hlen, htake, hch⟩ :=
        fastCopy_ok (nb := ⟨List.replicate (wantSize w (w.pos + length)).toNat 0,
            limitOf (max (max maxchar w.minChar) w.maxchar), .fresh⟩) (old := b) (i := w.pos.toNat)
          (Or.inl rfl) (by simp; omega) (by omega)
          (by intro c hc; have := hbok.chars c hc
              have := le_limitOf hMM
              simp only; omega)
          (by intro c hc; simp at hc; have := limitOf_ge (max (max maxchar w.minChar) w.maxchar); omega)
      simp only [hc]
      try dsimp only
      left
      refine ⟨by first | rfl | trivial, prepOK_of hw rfl rfl rfl rfl rfl rfl ⟨?_, hch, ?_⟩ ?_ (Or.inl hor) ?_ ?_ ?_ ?_⟩
      · rw [hmxv]; exact limitOf_lim _
      · rw [hlen]; simp; omega
      · rw [hlen]; simp; omega
      · rw [htake, text_some hb]
      · rw [hlen]; simp; omega
      · intro _
        have hl : LimitVal w.maxchar := by rw [hmx]; exact hbok.lim
        rw [hmxv, limitOf_max, limitOf_id hl, Nat.max_comm]
      · rw [hlen]; simp [hb, hgrow]; omega
  · obtain ⟨hr, hk, hs, hpl, ho⟩ := hrw
    simp only [hb, hr, Bool.or_false]
    by_cases hgrow : w.pos + length > w.size
    · -- :195-220
      simp only [hgrow, ↓reduceIte]
      rw [hws]
      by_cases hwid : max maxchar w.minChar > w.maxchar
      · -- resize + widen
        simp only [hwid, decide_true, ↓reduceIte]
        have hMM : max (max maxchar w.minChar) w.maxchar ≤ maxUnicode := by
          have := hbok.lim.le; rw [← hmx] at this; omega
        rcases pyNew_cases A hw0 hMM with ⟨h0, _⟩ | he | ⟨hpos, he⟩
        · omega
        · rw [he]; right; rfl
        · rw [he]
          have hpn : ((w.pos.toNat : Nat) : Int) = w.pos := Int.toNat_of_nonneg hp
          obtain ⟨nb', hc, hmxv, hor, hlen, htake, hch⟩ :=
            fastCopy_ok (nb := ⟨List.replicate (wantSize w (w.pos + length)).toNat 0,
                limitOf (max (max maxchar w.minChar) w.maxchar), .fresh⟩) (old := b)
              (i := w.pos.toNat) (Or.inl rfl) (by simp; omega) (by omega)
              (by intro c hc; have := hbok.chars c hc
                  have := le_limitOf hMM
                  simp only; omega)
              (by intro c hc; simp at hc
                  have := limitOf_ge (max (max maxchar w.minChar) w.maxchar); omega)
          simp only [hc]
          try dsimp only
          left
          refine ⟨by first | rfl | trivial, prepOK_of hw rfl rfl rfl rfl rfl rfl ⟨?_, hch, ?_⟩ ?_ (Or.inl hor) ?_ ?_ ?_ ?_⟩
          · rw [hmxv]; exact limitOf_lim _
          · rw [hlen]; simp; omega
          · rw [hlen]; simp; omega
          · rw [htake, text_some hb]
          · rw [hlen]; simp; omega
          · intro _
            have hl : LimitVal w.maxchar := by rw [hmx]; exact hbok.lim
            rw [hmxv, limitOf_max, limitOf_id hl, Nat.max_comm]
          · rw [hlen]; simp [hb, hgrow]; omega
      · -- :215-220, resize in place
        simp only [hwid, decide_false, Bool.false_eq_true, ↓reduceIte]
        rcases resizeCompact_cases A hbok (n := wantSize w (w.pos + length)) (by omega) hw1 with
          he | ⟨u', he, hu', humx, huo, hul, hut⟩
        · rw [he]; right; rfl
        · rw [he]
          try dsimp only
          left
          have hpn : ((w.pos.toNat : Nat) : Int) = w.pos := Int.toNat_of_nonneg hp
          refine ⟨by first | rfl | trivial, prepOK_of hw rfl rfl rfl rfl rfl rfl hu' (by omega) (Or.inl huo) ?_ (by omega)
            ?_ ?_⟩
          · rw [hut _ (by omega) (by omega), text_some hb]
          · intro _
            rw [humx, ← hmx]
            have hl : LimitVal w.maxchar := by rw [hmx]; exact hbok.lim
            have := limitOf_le hl (Nat.le_of_not_gt hwid)
            omega
          · rw [hul]; simp [hb, hgrow]
    · simp only [hgrow, ↓reduceIte]
      by_cases hwid : max maxchar w.minChar > w.maxchar
      · -- :222-230, widen in place
        simp only [hwid, ↓reduceIte, hr, Bool.false_eq_true]
        have hs0 : 0 ≤ w.size := by omega
        rcases pyNew_cases A (m := max maxchar w.minChar) hs0 hM with ⟨h0, he⟩ | he | ⟨hpos, he⟩
        · rw [he]
          have hp0 : w.pos = 0 := by omega
          have hpn : w.pos.toNat = 0 := by omega
          obtain ⟨nb', hc, hmxv, hor, hlen, htake, hch⟩ :=
            fastCopy_ok (nb := emptyObj) (old := b) (i := w.pos.toNat) (Or.inr hpn) (by omega)
              (by omega) (by intro c hc
                             have : b.chars = [] := List.eq_nil_of_length_eq_zero (by omega)
                             simp [this] at hc)
              (by simp [emptyObj])
          simp only [hc]
          try dsimp only
          left
          have hnil : nb'.chars = [] := by
            apply List.eq_nil_of_length_eq_zero; rw [hlen]; rfl
          refine ⟨by first | rfl | trivial, prepOK_of hw rfl rfl rfl rfl rfl rfl ⟨?_, hch, ?_⟩ ?_ (Or.inr hnil) ?_ ?_ ?_ ?_⟩
          · rw [hmxv]; exact Or.inl rfl
          · rw [hnil, ssizeMax_eq]; simp
          · rw [hnil]; simp; omega
          · rw [hpn, text_some hb, hpn]; simp
          · rw [hnil]; simp; omega
          · intro h; rw [hnil] at h; simp at h
          · rw [hnil]; simp [hb, hgrow]; omega
        · rw [he]; right; rfl
        · rw [he]
          have hpn : ((w.pos.toNat : Nat) : Int) = w.pos := Int.toNat_of_nonneg hp
          obtain ⟨nb', hc, hmxv, hor, hlen, htake, hch⟩ :=
            fastCopy_ok (nb := ⟨List.replicate w.size.toNat 0, limitOf (max maxchar w.minChar), .fresh⟩)
              (old := b) (i := w.pos.toNat) (Or.inl rfl) (by simp; omega) (by omega)
              (by intro c hc; have := hbok.chars c hc
                  have := limitOf_mono (Nat.le_of_lt hwid)
                  have := limitOf_id (v := w.maxchar) (by rw [hmx]; exact hbok.lim)
                  simp only; omega)
              (by intro c hc; simp at hc; have := limitOf_ge (max maxchar w.minChar); omega)
          simp only [hc]
          try dsimp only
          left
          refine ⟨by first | rfl | trivial, prepOK_of hw rfl rfl rfl rfl rfl rfl ⟨?_, hch, ?_⟩ ?_ (Or.inl hor) ?_ ?_ ?_ ?_⟩
          · rw [hmxv]; exact limitOf_lim _
          · rw [hlen]; simp; have := hbok.len; omega
          · rw [hlen]; simp; omega
          · rw [htake, text_some hb]
          · rw [hlen]; simp; omega
          · intro _
            rw [hmxv]; dsimp only
            have := limitOf_mono (Nat.le_of_lt hwid)
            have := limitOf_id (v := w.maxchar) (by rw [hmx]; exact hbok.lim)
            omega
          · rw [hlen]; simp [hb, hgrow]; omega
      · -- :231-232, nothing to do
        simp only [hwid, ↓reduceIte]
        try dsimp only
        left
        refine ⟨by first | rfl | trivial, ?_⟩
        have hl : LimitVal w.maxchar := by rw [hmx]; exact hbok.lim
        have hpn : ((w.pos.toNat : Nat) : Int) = w.pos := Int.toNat_of_nonneg hp
        refine prepOK_of (w1 := w) hw hb hr rfl rfl rfl rfl hbok (by omega) ho (text_some hb).symm
          (by omega) ?_ (by simp [hb, hgrow]; omega)
        intro _
        have := limitOf_le hl (Nat.le_of_not_gt hwid)
        omega

/-! ## The `_PyUnicodeWriter_Prepare` macro and the writes -/

/-- What a successful `_PyUnicodeWriter_Prepare(writer, length, maxchar)` guarantees. -/
structure MOK (w w' : CW) (length : Int) (maxchar : Nat) : Prop where
  inv : Inv w'
  text : text w' = text w
  pos : w'.pos = w.pos
  over : w'.overallocate = w.overallocate
  minLength : w'.minLength = w.minLength
  minChar : w'.minChar = w.minChar
  ready : 0 < length → w'.readonly = false ∧ w.pos + length ≤ w'.size ∧
    w'.maxchar = max w.maxchar (limitOf maxchar)

/-- A write that fits needs no `Prepare`: the writer is writable and has a buffer. -/
theorem fits_rw {w : CW} (hw : Inv w) {length : Int} (h : 0 < length)
    (h2 : length ≤ w.size - w.pos) :
    ∃ b, w.buffer = some b ∧ BufOK b ∧ w.maxchar = b.maxv ∧ RW w b := by
  rcases hw.buf with ⟨_, hp, hs, _⟩ | ⟨b, hb, hbok, hmx, ⟨_, _, hs, hp, _⟩ | hrw⟩
  · omega
  · omega
  · exact ⟨b, hb, hbok, hmx, hrw⟩

theorem prepM_spec (A : Alloc) {w : CW} (hw : Inv w) {length : Int} {maxchar : Nat}
    (hl : 0 ≤ length) (hm : maxchar ≤ maxUnicode) :
    ((prepareM (prepareInternalB update) A w length maxchar).2 = .ok () ∧
        MOK w (prepareM (prepareInternalB update) A w length maxchar).1 length maxchar) ∨
      prepareM (prepareInternalB update) A w length maxchar = (w, .error noMem) := by
  unfold prepareM
  by_cases hc : maxchar ≤ w.maxchar ∧ length ≤ w.size - w.pos
  · simp only [hc, and_self, ↓reduceIte]
    left
    refine ⟨by first | rfl | trivial, hw, rfl, rfl, rfl, rfl, rfl, fun hpos => ?_⟩
    obtain ⟨b, _, hbok, hmx, hr, _⟩ := fits_rw hw hpos hc.2
    refine ⟨hr, by omega, ?_⟩
    have hl : LimitVal w.maxchar := by rw [hmx]; exact hbok.lim
    have := limitOf_le hl hc.1
    omega
  · simp only [hc, ↓reduceIte]
    by_cases h0 : length = 0
    · simp only [h0, ↓reduceIte]
      left
      exact ⟨by first | rfl | trivial, hw, rfl, rfl, rfl, rfl, rfl, fun h => by omega⟩
    · simp only [h0, ↓reduceIte]
      rcases prep_spec A hw hl hm with ⟨hok, hp⟩ | he
      · left
        refine ⟨hok, hp.inv, hp.text, hp.pos, hp.over, hp.minLength, hp.minChar, fun hpos => ?_⟩
        refine ⟨hp.ro, hp.room, ?_⟩
        rw [hp.wide (by have := hp.room; have := hw.pos; omega),
          limitOf_max_small _ _ hw.minChar]
      · right; exact he

/-- `put`: a write into a writable buffer with room, of characters its kind holds. -/
theorem put_spec {w : CW} (hw : Inv w) (hr : w.readonly = false) {s : Str} (hs : s ≠ [])
    (hroom : w.pos + s.length ≤ w.size) (hc : ∀ c ∈ s, c ≤ w.maxchar) :
    ∃ w', put w s = (w', .ok ()) ∧ Inv w' ∧ text w' = text w ++ s ∧ w'.maxchar = w.maxchar ∧
      w'.size = w.size ∧ w'.readonly = false ∧ w'.overallocate = w.overallocate ∧
      w'.minLength = w.minLength ∧ w'.minChar = w.minChar ∧ w'.kind = w.kind ∧
      w'.pos = w.pos + s.length := by
  have hsl : 0 < s.length := List.length_pos_iff.2 hs
  have hp := hw.pos
  rcases hw.buf with ⟨_, hp0, hs0, _⟩ | ⟨b, hb, hbok, hmx, ⟨hr', _⟩ | ⟨_, hk, hsz, hpl, ho⟩⟩
  · omega
  · rw [hr] at hr'; cases hr'
  · have hpn : ((w.pos.toNat : Nat) : Int) = w.pos := Int.toNat_of_nonneg hp
    have hf : b.origin = .fresh := by
      rcases ho with ho | ho
      · exact ho
      · rw [ho] at hsz; simp at hsz; omega
    have hl : w.pos.toNat + s.length ≤ b.chars.length := by omega
    have hcs : ∀ c ∈ s, c ≤ b.maxv := by rw [← hmx]; exact hc
    unfold put
    rw [hb]
    dsimp only
    rw [if_pos hk, store_some hf hl hcs]
    dsimp only
    refine ⟨_, rfl, ⟨by simp only; omega, hw.minLen, hw.minLen', hw.minChar, Or.inr ⟨_, rfl,
      ⟨hbok.lim, mem_store hbok.chars hcs, by rw [length_store _ _ _ hl]; exact hbok.len⟩, hmx,
      Or.inr ⟨hr, hk, by rw [hsz, length_store _ _ _ hl], ?_, Or.inl hf⟩⟩⟩, ?_, hmx ▸ rfl,
      rfl, hr, rfl, rfl, rfl, rfl, rfl⟩
    · omega
    · rw [text_some hb]
      simp only [text]
      have : (w.pos + (s.length : Int)).toNat = w.pos.toNat + s.length := by omega
      rw [this, take_store _ _ _ hl]

/-! ## Valid operations -/

/-- The documented preconditions of each call (the asserts of its body), and the `Py_ssize_t`
range of every length. -/
def CwOp.ok : CwOp → Bool
  | .prepare n m => decide ((n : Int) ≤ ssizeMax) && decide (m ≤ maxUnicode)
  | .prepareKind k => k == 1 || k == 2 || k == 4
  | .char c => decide (c ≤ maxUnicode)
  | .str s => s.all (· ≤ maxUnicode) && decide ((s.length : Int) ≤ ssizeMax)
  | .sub s a b => s.all (· ≤ maxUnicode) && decide ((s.length : Int) ≤ ssizeMax) &&
      decide (a ≤ b) && decide (b ≤ s.length)
  | .ascii b n => (decide (n = -1) || (decide (0 ≤ n) && decide (n ≤ b.length))) &&
      (written (.ascii b n)).all (· < 128) && decide ((b.length : Int) ≤ ssizeMax)
  | .latin1 b n => decide (n ≤ b.length) && b.all (· < 256) && decide ((b.length : Int) ≤ ssizeMax)
  | .setOverallocate _ => true
  | .setMinLength n => decide ((n : Int) ≤ ssizeMax)

/-- The calls that write text, or set a field, as opposed to `Prepare` and `PrepareKind`, which
reserve room and a kind for later writes. -/
def CwOp.isWrite : CwOp → Bool
  | .prepare _ _ | .prepareKind _ => false
  | _ => true

/-- The kind is the one the text needs (`_PyUnicode_CheckConsistency`), or there is no buffer. -/
def Canon (w : CW) : Prop := w.buffer = none ∨ w.maxchar = limitOf (maxCharOf (text w))

theorem canon_extend {w w' : CW} (hw : Inv w) (hc : Canon w) {s : Str}
    (ht : text w' = text w ++ s) (hm : w'.maxchar = max w.maxchar (limitOf (maxCharOf s))) :
    Canon w' := by
  right
  rw [ht, hm, maxCharOf_append, limitOf_max]
  rcases hc with hc | hc
  · rcases hw.buf with ⟨_, _, _, h0, _⟩ | ⟨b, hb, _⟩
    · rw [h0, text_none hc, maxCharOf_nil, Nat.zero_max, limitOf_eq 0]
      simp only [show (0 : Nat) < 128 from by decide, ↓reduceIte]
      have := limitOf_ge (maxCharOf s)
      omega
    · rw [hb] at hc; cases hc
  · rw [hc]

/-- What one valid call does: on success it appends `written op` to the text, and a write keeps
the kind canonical; on failure it raises `MemoryError` and changes nothing. -/
def StepOK (w : CW) (op : CwOp) (p : CW × Py Unit) : Prop :=
  (p.2 = .ok () ∧ Inv p.1 ∧ text p.1 = text w ++ written op ∧
      (op.isWrite = true → Canon w → Canon p.1)) ∨
    (p.2 = .error noMem ∧ p.1 = w)

/-! ## One call at a time -/

theorem prepOK_mok {w w1 : CW} {len : Int} {m : Nat} (hw : Inv w) (h : PrepOK w w1 len m)
    (hpos : 0 < len) : MOK w w1 len m := by
  refine ⟨h.inv, h.text, h.pos, h.over, h.minLength, h.minChar, fun _ => ⟨h.ro, h.room, ?_⟩⟩
  rw [h.wide (by have := h.room; have := hw.pos; omega), limitOf_max_small _ _ hw.minChar]

theorem mok_fit {w : CW} {len : Int} {m : Nat} (hw : Inv w) (hpos : 0 < len)
    (hfit : len ≤ w.size - w.pos) (hm : m ≤ w.maxchar) : MOK w w len m := by
  refine ⟨hw, rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩
  obtain ⟨b, _, hbok, hmx, hr, _⟩ := fits_rw hw hpos hfit
  refine ⟨hr, by omega, ?_⟩
  have hl : LimitVal w.maxchar := by rw [hmx]; exact hbok.lim
  have := limitOf_le hl hm
  omega

theorem mok_put {w w1 : CW} {len : Int} {m : Nat} (hw : Inv w) (hm : MOK w w1 len m) {s : Str}
    (hs : s ≠ []) (hl : (s.length : Int) = len) (hc : ∀ x ∈ s, x ≤ max w.maxchar (limitOf m)) :
    ∃ w', put w1 s = (w', .ok ()) ∧ Inv w' ∧ text w' = text w ++ s ∧
      w'.maxchar = max w.maxchar (limitOf m) ∧ w'.kind = w1.kind := by
  have hpos : 0 < len := by rw [← hl]; have := List.length_pos_iff.2 hs; omega
  obtain ⟨hr, hroom, hmx⟩ := hm.ready hpos
  obtain ⟨w', hput, hinv, ht, hmx', _, _, _, _, _, hk, _⟩ :=
    put_spec hm.inv hr hs (by rw [hm.pos, hl]; exact hroom) (by rw [hmx]; exact hc)
  exact ⟨w', hput, hinv, by rw [ht, hm.text], by rw [hmx', hmx], hk⟩

theorem stepOK_ok {w w' : CW} {op : CwOp} (hw : Inv w) (hinv : Inv w')
    (ht : text w' = text w ++ written op)
    (hmx : w'.maxchar = max w.maxchar (limitOf (maxCharOf (written op)))) :
    StepOK w op (w', .ok ()) :=
  Or.inl ⟨rfl, hinv, ht, fun _ hc => canon_extend hw hc ht hmx⟩

theorem stepOK_same {w : CW} {op : CwOp} (hw : Inv w) (hwr : written op = []) :
    StepOK w op (w, .ok ()) :=
  Or.inl ⟨rfl, hw, by rw [hwr, List.append_nil], fun _ hc => hc⟩

theorem stepOK_err {w : CW} {op : CwOp} : StepOK w op (w, .error noMem) := Or.inr ⟨rfl, rfl⟩

/-- After a `Prepare` for `s`, the write of `s`, and what it does to the text. -/
theorem step_after_prep {w : CW} (hw : Inv w) {len : Int} {m : Nat} {op : CwOp}
    {p : CW × Py Unit}
    (hp : (p.2 = .ok () ∧ MOK w p.1 len m) ∨ p = (w, .error noMem))
    (hs : written op ≠ []) (hl : ((written op).length : Int) = len)
    (hc : ∀ x ∈ written op, x ≤ max w.maxchar (limitOf m))
    (hmx : max w.maxchar (limitOf m) = max w.maxchar (limitOf (maxCharOf (written op)))) :
    StepOK w op (match (generalizing := false) p with
      | (w, .error e) => (w, .error e)
      | (w, .ok ()) => put w (written op)) := by
  rcases hp with ⟨hok, hm⟩ | he
  · obtain ⟨w1, r1⟩ := p
    simp only at hok hm; subst hok
    obtain ⟨w', hput, hinv, ht, hmx', _⟩ := mok_put hw hm hs hl hc
    dsimp only; rw [hput]
    exact stepOK_ok hw hinv ht (by rw [hmx', hmx])
  · rw [he]; exact stepOK_err

/-- The same, for a write that checks `writer->kind` first. -/
theorem step_after_prep_kind {w : CW} (hw : Inv w) {len : Int} {m : Nat} {op : CwOp}
    {p : CW × Py Unit}
    (hp : (p.2 = .ok () ∧ MOK w p.1 len m) ∨ p = (w, .error noMem))
    (hs : written op ≠ []) (hl : ((written op).length : Int) = len)
    (hc : ∀ x ∈ written op, x ≤ max w.maxchar (limitOf m))
    (hmx : max w.maxchar (limitOf m) = max w.maxchar (limitOf (maxCharOf (written op)))) :
    StepOK w op (match (generalizing := false) p with
      | (w, .error e) => (w, .error e)
      | (w, .ok ()) =>
        if w.kind = 1 ∨ w.kind = 2 ∨ w.kind = 4 then put w (written op) else (w, .error ub)) := by
  rcases hp with ⟨hok, hm⟩ | he
  · obtain ⟨w1, r1⟩ := p
    simp only at hok hm; subst hok
    have hpos : 0 < len := by rw [← hl]; have := List.length_pos_iff.2 hs; omega
    have hk : w1.kind = 1 ∨ w1.kind = 2 ∨ w1.kind = 4 := by
      rcases hm.inv.buf with ⟨_, _, hsz, _⟩ | ⟨b, _, _, _, ⟨hr, _⟩ | ⟨_, hk, _⟩⟩
      · have := (hm.ready hpos).2.1; have := hw.pos; rw [hm.pos] at *; omega
      · rw [(hm.ready hpos).1] at hr; cases hr
      · rw [hk]; exact kindOf_cases _
    obtain ⟨w', hput, hinv, ht, hmx', _⟩ := mok_put hw hm hs hl hc
    dsimp only; rw [if_pos hk, hput]
    exact stepOK_ok hw hinv ht (by rw [hmx', hmx])
  · rw [he]; exact stepOK_err

theorem maxCharOf_single (c : Nat) : maxCharOf [c] = c := by simp [maxCharOf]

theorem limitOf_limitOf (m : Nat) : limitOf (limitOf m) = limitOf m := limitOf_id (limitOf_lim m)

theorem step_char (A : Alloc) {w : CW} (hw : Inv w) {c : Nat} (hc : c ≤ maxUnicode) :
    StepOK w (.char c) (writeCharB (prepareInternalB update) A w c) := by
  unfold writeCharB
  exact step_after_prep (op := .char c) hw (prepM_spec A hw (length := 1) (by omega) hc) (by simp [written])
    (by simp [written]) (by intro x hx; simp [written] at hx; have := le_limitOf hc; omega)
    (by simp [written, maxCharOf_single])

/-- `Prepare` changes no text; it is not a write, so the kind may grow past what the text needs. -/
theorem step_prepare (A : Alloc) {w : CW} (hw : Inv w) {n m : Nat} (hn : (n : Int) ≤ ssizeMax)
    (hm : m ≤ maxUnicode) : StepOK w (.prepare n m) (prepareM (prepareInternalB update) A w n m) := by
  rcases prepM_spec A hw (length := n) (by omega) hm with ⟨hok, hp⟩ | he
  · left
    exact ⟨hok, hp.inv, by rw [hp.text]; simp [written], by intro h; simp [CwOp.isWrite] at h⟩
  · rw [he]; exact stepOK_err

theorem step_prepareKind (A : Alloc) {w : CW} (hw : Inv w) {k : Nat} (hk : k = 1 ∨ k = 2 ∨ k = 4) :
    StepOK w (.prepareKind k) (prepareKindM (prepareKindInternalB (prepareInternalB update)) A w k) := by
  unfold prepareKindM
  split
  · exact stepOK_same hw rfl
  · have key : ∀ m, m ≤ maxUnicode → StepOK w (.prepareKind k) (prepareInternalB update A w 0 m) := by
      intro m hm
      rcases prep_spec A hw (length := 0) (by omega) hm with ⟨hok, hp⟩ | he
      · left
        exact ⟨hok, hp.inv, by rw [hp.text]; simp [written],
          by intro h; simp [CwOp.isWrite] at h⟩
      · rw [he]; exact stepOK_err
    rcases hk with rfl | rfl | rfl
    · exact key _ (by decide)
    · exact key _ (by decide)
    · exact key _ (by decide)

theorem step_str (A : Alloc) {w : CW} (hw : Inv w) {s : Str} (hv : ∀ c ∈ s, c ≤ maxUnicode)
    (hl : (s.length : Int) ≤ ssizeMax) : StepOK w (.str s) (writeStrB update (prepareInternalB update) A w s) := by
  have hwr : written (.str s) = s := rfl
  have hsm : strMaxv s ≤ maxUnicode := (strMaxv_lim s).le
  have hmx : max w.maxchar (limitOf (strMaxv s)) = max w.maxchar (limitOf (maxCharOf s)) := by
    simp only [strMaxv, limitOf_limitOf]
  have hc : ∀ x ∈ s, x ≤ max w.maxchar (limitOf (strMaxv s)) := by
    intro x hx; have := mem_le_strMaxv hv hx; have := le_limitOf hsm; omega
  unfold writeStrB
  dsimp only
  by_cases h0 : (s.length : Int) = 0
  · have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [h0, ↓reduceIte]
    exact stepOK_same hw rfl
  have hs : s ≠ [] := fun h => by subst h; simp at h0
  simp only [h0, ↓reduceIte]
  by_cases hcond : strMaxv s > w.maxchar ∨ (s.length : Int) > w.size - w.pos
  · simp only [hcond, ↓reduceIte]
    by_cases hro : (w.buffer.isNone && !w.overallocate) = true
    · -- :292-298, keep the str itself
      simp only [hro, ↓reduceIte]
      have hb : w.buffer = none := by
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hro; exact hro.1
      have hz : w.pos = 0 ∧ w.size = 0 ∧ w.maxchar = 0 := by
        rcases hw.buf with ⟨_, h1, h2, h3, _⟩ | ⟨b, hb', _⟩
        · exact ⟨h1, h2, h3⟩
        · rw [hb] at hb'; cases hb'
      rw [update_ro (b := ⟨s, strMaxv s, .arg⟩) rfl rfl]
      refine stepOK_ok hw ⟨by simp only; omega, hw.minLen, hw.minLen', hw.minChar,
        Or.inr ⟨_, rfl, ⟨strMaxv_lim s, fun c hc => mem_le_strMaxv hv hc, hl⟩, rfl,
          Or.inl ⟨rfl, rfl, rfl, by simp only; omega, by simp only; omega, rfl⟩⟩⟩ ?_ ?_
      · rw [text_none hb, hwr]; simp only [text, List.nil_append]
        rw [show (w.pos + (s.length : Int)).toNat = s.length by omega, List.take_length]
      · simp only; rw [hz.2.2, Nat.zero_max, hwr]; simp only [strMaxv, limitOf_limitOf]
    · -- :300-307
      simp only [hro, Bool.false_eq_true, ↓reduceIte]
      have hp : ((prepareInternalB update A w s.length (strMaxv s)).2 = .ok () ∧ MOK w (prepareInternalB update A w s.length (strMaxv s)).1
          s.length (strMaxv s)) ∨ prepareInternalB update A w s.length (strMaxv s) = (w, .error noMem) := by
        rcases prep_spec A hw (length := s.length) (by omega) hsm with ⟨hok, hp⟩ | he
        · exact Or.inl ⟨hok, prepOK_mok hw hp (by omega)⟩
        · exact Or.inr he
      exact step_after_prep (op := .str s) hw hp hs rfl hc hmx
  · -- :304-307, it fits
    simp only [hcond, ↓reduceIte]
    have hfit : (s.length : Int) ≤ w.size - w.pos := by omega
    have hm : strMaxv s ≤ w.maxchar := by omega
    exact step_after_prep (op := .str s) (p := (w, .ok ())) hw
      (Or.inl ⟨rfl, mok_fit hw (by omega) hfit hm⟩) hs rfl hc hmx

theorem stepOK_congr {w : CW} {op op' : CwOp} {p : CW × Py Unit} (h1 : written op = written op')
    (h2 : op.isWrite = op'.isWrite) (h : StepOK w op' p) : StepOK w op p := by
  unfold StepOK at *; rw [h1, h2]; exact h

theorem findMax_spec {s : Str} (hv : ∀ c ∈ s, c ≤ maxUnicode) {a b : Nat}
    (hne : ¬(a = 0 ∧ b = s.length)) (hlt : a < b) :
    limitOf (findMaxChar s a b) = limitOf (maxCharOf ((s.drop a).take (b - a))) ∧
      maxCharOf ((s.drop a).take (b - a)) ≤ findMaxChar s a b := by
  have hsub : maxCharOf ((s.drop a).take (b - a)) ≤ maxCharOf s :=
    maxCharOf_le fun c hc => le_maxCharOf (take_drop_mem hc)
  have hsv : maxCharOf s ≤ maxUnicode := maxCharOf_valid hv
  unfold findMaxChar
  simp only [hne, ↓reduceIte, show a ≠ b by omega]
  by_cases h127 : strMaxv s = 127
  · simp only [h127, ↓reduceIte]
    have : maxCharOf s < 128 := by
      unfold strMaxv at h127; rw [limitOf_eq] at h127; repeat' split at h127
      all_goals omega
    have hp : maxCharOf ((s.drop a).take (b - a)) < 128 := by omega
    refine ⟨?_, by omega⟩
    rw [limitOf_eq 127, limitOf_eq (maxCharOf _)]
    simp [hp]
  · simp only [h127, ↓reduceIte]
    exact ⟨limitOf_limitOf _, le_limitOf (by omega)⟩

theorem step_sub (A : Alloc) {w : CW} (hw : Inv w) {s : Str} (hv : ∀ c ∈ s, c ≤ maxUnicode)
    (hl : (s.length : Int) ≤ ssizeMax) {a b : Nat} (hab : a ≤ b) (hb : b ≤ s.length) :
    StepOK w (.sub s a b) (writeSubstringB (writeStrB update (prepareInternalB update))
      (prepareInternalB update) A w s a b) := by
  unfold writeSubstringB
  by_cases hfull : a = 0 ∧ b = s.length
  · simp only [hfull, and_self, ↓reduceIte]
    refine stepOK_congr (op' := .str s) ?_ rfl (step_str A hw hv hl)
    simp [written, hfull.1, hfull.2]
  simp only [hfull, ↓reduceIte]
  by_cases h0 : ((b : Int) - a) = 0
  · simp only [h0, ↓reduceIte]
    exact stepOK_same hw (by simp [written]; omega)
  simp only [h0, ↓reduceIte]
  have hlt : a < b := by omega
  have hpl : (((s.drop a).take (b - a)).length : Int) = (b : Int) - a := by simp; omega
  have hne : (s.drop a).take (b - a) ≠ [] := by
    intro h; rw [h] at hpl; simp at hpl; omega
  obtain ⟨hfl, hfg⟩ := findMax_spec hv hfull hlt
  have hsm : strMaxv s ≤ maxUnicode := (strMaxv_lim s).le
  have hpart : ∀ x ∈ (s.drop a).take (b - a), x ≤ strMaxv s :=
    fun x hx => mem_le_strMaxv hv (take_drop_mem hx)
  by_cases hw' : strMaxv s > w.maxchar
  · simp only [hw', ↓reduceIte]
    have hfm : findMaxChar s a b ≤ maxUnicode := by
      have := limitOf_lim (findMaxChar s a b)
      have h2 := le_limitOf (m := maxCharOf ((s.drop a).take (b - a))) (by
        have := maxCharOf_le hpart; omega)
      unfold findMaxChar; simp only [hfull, ↓reduceIte, show a ≠ b by omega]
      split
      · unfold maxUnicode; omega
      · exact (limitOf_lim _).le
    exact step_after_prep (op := .sub s a b) hw (prepM_spec A hw (length := (b : Int) - a) (by omega) hfm) hne hpl
      (by intro x hx
          simp only [written] at hx ⊢
          have := le_maxCharOf hx
          have := le_limitOf hfm
          omega)
      (by simp only [written]; rw [hfl])
  · simp only [hw', ↓reduceIte]
    have hb' : ∃ bf, w.buffer = some bf ∧ LimitVal w.maxchar := by
      rcases hw.buf with ⟨_, _, _, h0', _⟩ | ⟨bf, hbf, hbok, hmx, _⟩
      · have := (strMaxv_lim s).ge; omega
      · exact ⟨bf, hbf, by rw [hmx]; exact hbok.lim⟩
    obtain ⟨_, _, hlv⟩ := hb'
    exact step_after_prep (op := .sub s a b) hw (prepM_spec A hw (length := (b : Int) - a) (by omega) hw.maxchar_le) hne hpl
      (by intro x hx; simp only [written] at hx; have := hpart x hx; omega)
      (by simp only [written]
          rw [limitOf_id hlv]
          have := limitOf_le hlv (Nat.le_trans (maxCharOf_le hpart) (Nat.le_of_not_gt hw'))
          omega)

theorem ascii_len {b : Bytes} {n : Int} (hn : n = -1 ∨ 0 ≤ n ∧ n ≤ b.length) :
    ((written (.ascii b n)).length : Int) = if n = -1 then ((b.takeWhile (· != 0)).length : Int)
      else n := by
  unfold written
  rcases hn with rfl | ⟨h1, h2⟩
  · simp
  · have : n ≠ -1 := by omega
    simp only [this, ↓reduceIte, List.length_take]; omega

theorem fromASCII_cases (A : Alloc) {s : Bytes} (hs : s ≠ []) (ha : ∀ c ∈ s, c < 128)
    (hl : (s.length : Int) ≤ ssizeMax) :
    fromASCII A s = .error noMem ∨ ∃ u, fromASCII A s = .ok u ∧ u.chars = s ∧ u.maxv = 127 := by
  unfold fromASCII
  by_cases h1 : s.length = 1
  · simp only [h1, ↓reduceIte]
    right
    obtain ⟨c, rfl⟩ : ∃ c, s = [c] := by
      match s, h1 with
      | [c], _ => exact ⟨c, rfl⟩
    refine ⟨_, rfl, rfl, ?_⟩
    have := ha c (by simp)
    simp only [latin1Obj, List.headD]; rw [limitOf_eq]; simp [this]
  · simp only [h1, ↓reduceIte]
    rcases pyNew_cases A (n := s.length) (m := 127) (by omega) (by decide) with ⟨h0, _⟩ | he | ⟨_, he⟩
    · simp at h0; exact absurd h0 hs
    · rw [he]; left; rfl
    · rw [he]; right
      dsimp only
      have hl' : 0 + s.length ≤ (List.replicate (s.length : Int).toNat 0).length := by simp
      rw [store_some rfl hl' (by intro c hc; have := ha c hc; rw [limitOf_eq]; simp; omega)]
      refine ⟨_, rfl, ?_, ?_⟩
      · simp
      · simp [limitOf_eq]

theorem step_ascii (A : Alloc) {w : CW} (hw : Inv w) {b : Bytes} {n : Int}
    (hn : n = -1 ∨ 0 ≤ n ∧ n ≤ b.length) (ha : ∀ c ∈ written (.ascii b n), c < 128)
    (hbl : (b.length : Int) ≤ ssizeMax) :
    StepOK w (.ascii b n) (writeASCIIB update (prepareInternalB update) A w b n) := by
  have hlen := ascii_len hn
  have hwl : ((written (.ascii b n)).length : Int) ≤ ssizeMax := by
    have : (written (.ascii b n)).length ≤ b.length := by
      simp only [written]; split
      · exact (List.takeWhile_sublist _).length_le
      · simp only [List.length_take]; omega
    omega
  have hlim : limitOf (maxCharOf (written (.ascii b n))) = 127 := by
    have : maxCharOf (written (.ascii b n)) < 128 := by
      have := maxCharOf_le (m := 127) (fun c hc => by have := ha c hc; omega); omega
    rw [limitOf_eq]; simp [this]
  have hmx : ∀ (m : Nat), m = 127 → written (.ascii b n) ≠ [] →
      max w.maxchar (limitOf m) = max w.maxchar (limitOf (maxCharOf (written (.ascii b n)))) := by
    intro m hm _
    subst hm
    rw [hlim]; rfl
  unfold writeASCIIB
  dsimp only
  -- `bytes` and `len` of :418-419 are `written` and its length
  have hbytes : (if n = -1 then b.takeWhile (· != 0) else b.take n.toNat) = written (.ascii b n) := rfl
  rw [hbytes]
  have hL0 : (if n = -1 then (((written (.ascii b n)).length : Nat) : Int) else n) =
      ((written (.ascii b n)).length : Int) := by
    by_cases hn1 : n = -1
    · simp only [hn1, ↓reduceIte]
    · simp only [hn1, ↓reduceIte] at hlen ⊢; omega
  rw [hL0]
  by_cases h0 : (written (.ascii b n)) = []
  · have : (((written (.ascii b n)).length : Nat) : Int) = 0 := by rw [h0]; rfl
    rw [if_pos this]
    exact stepOK_same hw h0
  have hpos : 0 < ((written (.ascii b n)).length : Int) := by
    have := List.length_pos_iff.2 h0; omega
  simp only [show ((written (.ascii b n)).length : Int) ≠ 0 by omega, ↓reduceIte]
  by_cases hro : (w.buffer.isNone && !w.overallocate) = true
  · simp only [hro, ↓reduceIte]
    have hb : w.buffer = none := by
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hro; exact hro.1
    have hz : w.pos = 0 ∧ w.size = 0 ∧ w.maxchar = 0 := by
      rcases hw.buf with ⟨_, h1, h2, h3, _⟩ | ⟨bf, hb', _⟩
      · exact ⟨h1, h2, h3⟩
      · rw [hb] at hb'; cases hb'
    rcases fromASCII_cases A h0 ha hwl with he | ⟨u, he, huc, hum⟩
    · rw [he]; exact stepOK_err
    · rw [he]
      dsimp only
      rw [update_ro (b := u) rfl rfl]
      refine stepOK_ok hw ⟨by simp only; omega, hw.minLen, hw.minLen', hw.minChar,
        Or.inr ⟨_, rfl, ⟨by rw [hum]; exact Or.inl rfl,
          by intro c hc; rw [huc] at hc; have := ha c hc; omega,
          by rw [huc]; exact hwl⟩, rfl,
          Or.inl ⟨rfl, rfl, rfl, by simp only; rw [huc]; omega, by simp only; omega,
            by rw [hum, huc, hlim]⟩⟩⟩ ?_ ?_
      · rw [text_none hb]; simp only [text, List.nil_append]
        rw [show (w.pos + ((written (.ascii b n)).length : Int)).toNat = u.chars.length by
          rw [huc]; omega, List.take_length, huc]
      · simp only; rw [hz.2.2, Nat.zero_max, hum, hlim]
  · simp only [hro, Bool.false_eq_true, ↓reduceIte]
    exact step_after_prep_kind (op := .ascii b n) hw (prepM_spec A hw (by omega) (by decide)) h0
      rfl (by intro x hx; have := ha x hx; have := limitOf_ge 127; omega) (hmx 127 rfl h0)

theorem ucs1FindMax_eq {s : Bytes} (hs : s ≠ []) (hb : ∀ c ∈ s, c < 256) :
    ucs1FindMax s = limitOf (maxCharOf s) := by
  have hm := maxCharOf_le (m := 255) (fun c hc => by have := hb c hc; omega)
  unfold ucs1FindMax
  rw [limitOf_eq]
  by_cases h : s.any (· ≥ 128) = true
  · simp only [h, ↓reduceIte]
    obtain ⟨c, hc, hc2⟩ := List.any_eq_true.1 h
    have := le_maxCharOf hc
    simp at hc2
    simp only [show ¬ maxCharOf s < 128 by omega, show maxCharOf s < 256 by omega, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have : maxCharOf s < 128 := by
      have := maxCharOf_le (s := s) (m := 127) (fun c hc => by
        have : ¬ (c ≥ 128) := fun hc2 => h (List.any_eq_true.2 ⟨c, hc, by simpa using hc2⟩)
        omega)
      omega
    simp [this]

theorem step_latin1 (A : Alloc) {w : CW} (hw : Inv w) {b : Bytes} {n : Nat} (hn : n ≤ b.length)
    (hb : ∀ c ∈ b, c < 256) (hbl : (b.length : Int) ≤ ssizeMax) :
    StepOK w (.latin1 b n) (writeLatin1B (prepareInternalB update) A w b n) := by
  unfold writeLatin1B
  by_cases h0 : n = 0
  · simp only [h0, ↓reduceIte]
    exact stepOK_same hw (by simp [written])
  simp only [h0, ↓reduceIte]
  have hne : b.take n ≠ [] := by
    intro h; have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this; omega
  have hbt : ∀ c ∈ b.take n, c < 256 := fun c hc => hb c (List.mem_of_mem_take hc)
  have hf := ucs1FindMax_eq hne hbt
  have hfm : ucs1FindMax (b.take n) ≤ maxUnicode := by
    unfold ucs1FindMax maxUnicode; split <;> omega
  exact step_after_prep_kind (op := .latin1 b n) hw (prepM_spec A hw (by omega) hfm) hne
    (by simp only [written, List.length_take]; omega)
    (by intro x hx
        simp only [written] at hx
        have h1 := le_maxCharOf hx
        have h2 := maxCharOf_le (m := 255) (fun c hc => by have := hbt c hc; omega)
        have h3 := le_limitOf (m := maxCharOf (b.take n)) (by unfold maxUnicode; omega)
        rw [hf, limitOf_limitOf]
        omega)
    (by simp only [written]; rw [hf, limitOf_limitOf])

/-- A writer that differs only in fields the invariant does not look at. -/
theorem inv_congr {w w' : CW} (hw : Inv w) (hb : w'.buffer = w.buffer) (hp : w'.pos = w.pos)
    (hs : w'.size = w.size) (hm : w'.maxchar = w.maxchar) (hk : w'.kind = w.kind)
    (hr : w'.readonly = w.readonly) (hc : w'.minChar = w.minChar) (hl : 0 ≤ w'.minLength)
    (hl' : w'.minLength ≤ ssizeMax) : Inv w' := by
  refine ⟨by rw [hp]; exact hw.pos, hl, hl', by rw [hc]; exact hw.minChar, ?_⟩
  rcases hw.buf with ⟨h1, h2, h3, h4, h5, h6⟩ |
    ⟨b, h1, h2, h3, ⟨r1, r2, r3, r4, r5, r6⟩ | ⟨r1, r2, r3, r4, r5⟩⟩
  · exact Or.inl ⟨by rw [hb, h1], by rw [hp, h2], by rw [hs, h3], by rw [hm, h4], by rw [hk, h5],
      by rw [hr, h6]⟩
  · exact Or.inr ⟨b, by rw [hb, h1], h2, by rw [hm, h3],
      Or.inl ⟨by rw [hr, r1], by rw [hk, r2], by rw [hs, r3], by rw [hp, r4], by rw [hp]; exact r5,
        r6⟩⟩
  · exact Or.inr ⟨b, by rw [hb, h1], h2, by rw [hm, h3],
      Or.inr ⟨by rw [hr, r1], by rw [hk, r2], by rw [hs, r3], by rw [hp, hs]; exact r4, r5⟩⟩

theorem text_congr {w w' : CW} (hb : w'.buffer = w.buffer) (hp : w'.pos = w.pos) :
    text w' = text w := by
  unfold text; rw [hb, hp]

theorem step_set {w w' : CW} {op : CwOp} (hw : Inv w) (hwr : written op = []) (hb : w'.buffer = w.buffer)
    (hp : w'.pos = w.pos) (hs : w'.size = w.size) (hm : w'.maxchar = w.maxchar) (hk : w'.kind = w.kind)
    (hr : w'.readonly = w.readonly) (hc : w'.minChar = w.minChar) (hl : 0 ≤ w'.minLength)
    (hl' : w'.minLength ≤ ssizeMax) : StepOK w op (w', .ok ()) := by
  have ht := text_congr hb hp
  refine Or.inl ⟨rfl, inv_congr hw hb hp hs hm hk hr hc hl hl', by rw [ht, hwr, List.append_nil],
    fun _ hcan => ?_⟩
  rcases hcan with h | h
  · left; rw [hb, h]
  · right; rw [hm, ht, h]

/-- Every valid call of the real bodies. -/
theorem step_ok (A : Alloc) {w : CW} (hw : Inv w) {op : CwOp} (hv : op.ok = true) :
    StepOK w op (Bodies.real.link.step A w op) := by
  cases op with
  | prepare n m =>
    simp only [CwOp.ok, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact step_prepare A hw hv.1 hv.2
  | prepareKind k =>
    simp only [CwOp.ok, Bool.or_eq_true, beq_iff_eq] at hv
    exact step_prepareKind A hw (by omega)
  | char c =>
    simp only [CwOp.ok, decide_eq_true_eq] at hv
    exact step_char A hw hv
  | str s =>
    simp only [CwOp.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    exact step_str A hw hv.1 hv.2
  | sub s a b =>
    simp only [CwOp.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    exact step_sub A hw hv.1.1.1 hv.1.1.2 hv.1.2 hv.2
  | ascii b n =>
    simp only [CwOp.ok, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    exact step_ascii A hw hv.1.1 hv.1.2 hv.2
  | latin1 b n =>
    simp only [CwOp.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    exact step_latin1 A hw hv.1.1 hv.1.2 hv.2
  | setOverallocate v =>
    exact step_set hw rfl rfl rfl rfl rfl rfl rfl rfl hw.minLen hw.minLen'
  | setMinLength n =>
    simp only [CwOp.ok, decide_eq_true_eq] at hv
    exact step_set hw rfl rfl rfl rfl rfl rfl rfl rfl (by simp only; omega) hv

theorem run_inv (A : Alloc) : ∀ (ops : List CwOp) (w : CW), Inv w → (∀ op ∈ ops, op.ok = true) →
    Inv (Bodies.real.link.run A w ops).1 ∧
      ((∀ op ∈ ops, op.isWrite = true) → Canon w → Canon (Bodies.real.link.run A w ops).1) := by
  intro ops
  induction ops with
  | nil => intro w hw _; exact ⟨hw, fun _ h => h⟩
  | cons op t ih =>
    intro w hw hv
    have hs := step_ok A hw (hv op List.mem_cons_self)
    have ht : ∀ o ∈ t, o.ok = true := fun o h => hv o (List.mem_cons_of_mem _ h)
    simp only [Fns.run]
    rcases hs with ⟨_, hinv, _, hcan⟩ | ⟨_, heq⟩
    · obtain ⟨i1, i2⟩ := ih _ hinv ht
      exact ⟨i1, fun hw' hc => i2 (fun o h => hw' o (List.mem_cons_of_mem _ h))
        (hcan (hw' op List.mem_cons_self) hc)⟩
    · rw [heq]
      obtain ⟨i1, i2⟩ := ih w hw ht
      exact ⟨i1, fun hw' hc => i2 (fun o h => hw' o (List.mem_cons_of_mem _ h)) hc⟩

/-! ## `_PyUnicodeWriter_Finish` -/

theorem result_spec {u : SObj} (hne : u.chars ≠ []) (hlim : LimitVal u.maxv)
    (ho : u.origin = .fresh) :
    ((unicodeResult u).chars, kindOfMax (unicodeResult u).maxv) =
        (⟨u.chars, u.maxv⟩ : UWriter).finish ∧ (unicodeResult u).origin ≠ .arg := by
  obtain ⟨cs, m, o⟩ := u
  simp only at hne hlim ho ⊢
  subst ho
  match cs, hne with
  | [c], _ =>
    by_cases hk : m ≤ 255
    · have hk1 : kindOf m = 1 := by unfold kindOf; simp only [show m < 256 by omega, ↓reduceIte]
      simp [unicodeResult, UWriter.finish, hk, hk1, latin1Obj, kindOfMax_limitOf]
    · have hk1 : kindOf m ≠ 1 := by unfold kindOf; split <;> (try split) <;> omega
      simp [unicodeResult, UWriter.finish, hk, hk1]
  | c :: d :: t, _ =>
    simp [unicodeResult, UWriter.finish]

/-- What `Finish` returns: the text, with the kind `PyUnicodeWriter_Finish`'s model `UWriter.finish`
gives it, and the very str a readonly writer holds. -/
def FinishOK (w : CW) (p : CW × Py SObj) : Prop :=
  p.1.buffer = none ∧ (p.2 = .error noMem ∨ ∃ o, p.2 = .ok o ∧
    (o.chars, kindOfMax o.maxv) = (⟨text w, w.maxchar⟩ : UWriter).finish ∧
    (w.readonly = true → w.buffer = some o) ∧ (w.readonly = false → o.origin ≠ .arg))

theorem finish_spec (A : Alloc) {w : CW} (hw : Inv w) : FinishOK w (finish A w) := by
  unfold finish
  by_cases h0 : w.pos = 0
  · simp only [h0, ↓reduceIte]
    refine ⟨rfl, Or.inr ⟨_, rfl, ?_, ?_, ?_⟩⟩
    · have : text w = [] := by
        unfold text; split
        · rfl
        · rw [h0]; rfl
      rw [this]; rfl
    · intro hr
      rcases hw.buf with ⟨_, _, _, _, _, h⟩ | ⟨b, _, _, _, ⟨_, _, _, _, hp, _⟩ | ⟨h, _⟩⟩
      · rw [h] at hr; cases hr
      · omega
      · rw [h] at hr; cases hr
    · intro _; simp [emptyObj]
  simp only [h0, ↓reduceIte]
  have hp := hw.pos
  rcases hw.buf with ⟨_, hp0, _⟩ | ⟨b, hb, hbok, hmx, ⟨hr, _, _, hpe, hpp, hcan⟩ | ⟨hr, _, hs, hpl, ho⟩⟩
  · omega
  · rw [hb]
    simp only [hr, ↓reduceIte]
    refine ⟨rfl, Or.inr ⟨b, rfl, ?_, fun _ => hb, fun h => (by rw [hr] at h; cases h)⟩⟩
    have ht : text w = b.chars := by
      rw [text_some hb, show w.pos.toNat = b.chars.length by omega, List.take_length]
    rw [ht, hmx, hcan]
    unfold UWriter.finish
    match hc : b.chars with
    | [] => simp [hc] at hpe; omega
    | [c] =>
      simp only [maxCharOf_single, kindOfMax_limitOf]
      split <;> rfl
    | c :: d :: t => rfl
  · rw [hb]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    have hpn : ((w.pos.toNat : Nat) : Int) = w.pos := Int.toNat_of_nonneg hp
    have hf : b.origin = .fresh := by
      rcases ho with ho | ho
      · exact ho
      · rw [ho] at hs; simp at hs; omega
    by_cases hlen : (b.chars.length : Int) ≠ w.pos
    · rw [if_pos hlen]
      rcases resizeCompact_cases A hbok (n := w.pos) (by omega) (by have := hw.pos_le; omega) with
        he | ⟨u', he, hu', humx, huo, hul, hut⟩
      · rw [he]; exact ⟨rfl, Or.inl rfl⟩
      · rw [he]
        have hut' : u'.chars = text w := by
          rw [text_some hb, ← hut w.pos.toNat (by omega) (by omega)]
          rw [List.take_of_length_le (by omega)]
        have hne : u'.chars ≠ [] := by
          intro h; rw [h] at hul; simp at hul; omega
        obtain ⟨r1, r2⟩ := result_spec hne hu'.lim huo
        refine ⟨rfl, Or.inr ⟨unicodeResult u', rfl, ?_, fun h => (by rw [hr] at h; cases h), fun _ => r2⟩⟩
        rw [r1, hut', humx, hmx]
    · rw [if_neg hlen]
      have hne : b.chars ≠ [] := by
        intro h; rw [h] at hlen; simp at hlen; omega
      obtain ⟨r1, r2⟩ := result_spec hne hbok.lim hf
      refine ⟨rfl, Or.inr ⟨unicodeResult b, rfl, ?_, fun h => (by rw [hr] at h; cases h), fun _ => r2⟩⟩
      have ht : text w = b.chars := by
        rw [text_some hb, show w.pos.toNat = b.chars.length by omega, List.take_length]
      rw [r1, ht, hmx]

/-! ## How a writer starts -/

def Start.ok : Start → Bool
  | .init | .create _ => true
  | .buffer cs m => (m == 127 || m == 255 || m == 65535 || m == 0x10ffff) && cs.all (· ≤ m) &&
      decide ((cs.length : Int) ≤ ssizeMax)

/-- A start whose buffer, if any, is ASCII, as `PyUnicode_DecodeASCII` makes it. -/
def Start.narrow : Start → Bool
  | .buffer _ m => m == 127
  | _ => true

theorem inv_init : Inv init :=
  ⟨Int.le_refl _, Int.le_refl _, by rw [ssizeMax_eq]; decide, by decide, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem start_ok (A : Alloc) {st : Start} {w0 : CW} (hv : st.ok = true)
    (h : Bodies.real.link.start A st = .ok w0) :
    Inv w0 ∧ text w0 = [] ∧ (st.narrow = true → Canon w0) := by
  cases st with
  | init =>
    simp only [Fns.start, Bodies.link, Bodies.real, Except.ok.injEq] at h
    subst h
    exact ⟨inv_init, rfl, fun _ => Or.inl rfl⟩
  | create n =>
    simp only [Fns.start, Bodies.link, Bodies.real] at h
    unfold createB at h
    by_cases hn : n < 0
    · simp [hn] at h
    simp only [hn, ↓reduceIte] at h
    by_cases hA : A .writer = true
    · simp [hA] at h
    simp only [hA, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hn0 : n = 0
    · subst hn0
      have e : prepareM (prepareInternalB update) A init 0 127 = (init, .ok ()) := by
        unfold prepareM; simp [init]
      rw [e] at h; simp only [Except.ok.injEq] at h; subst h
      exact ⟨inv_congr inv_init rfl rfl rfl rfl rfl rfl rfl (Int.le_refl _) (by rw [ssizeMax_eq]; decide),
        rfl, fun _ => Or.inl rfl⟩
    rcases prepM_spec A inv_init (length := n) (maxchar := 127) (by omega) (by decide) with ⟨hok, hm⟩ | he
    · generalize prepareM (prepareInternalB update) A init n 127 = p at hok hm h
      obtain ⟨w1, r1⟩ := p
      simp only at hok hm; subst hok
      simp only [Except.ok.injEq] at h
      subst h
      refine ⟨inv_congr hm.inv rfl rfl rfl rfl rfl rfl rfl hm.inv.minLen hm.inv.minLen', ?_, ?_⟩
      · rw [text_congr (w' := { w1 with overallocate := true }) (w := w1) rfl rfl, hm.text]; rfl
      · intro _
        obtain ⟨_, _, hmx⟩ := hm.ready (by omega)
        right
        simp only
        rw [text_congr (w' := { w1 with overallocate := true }) (w := w1) rfl rfl, hm.text, hmx]
        simp [init, text, maxCharOf_nil, limitOf_eq]
    · rw [he] at h; simp at h
  | buffer cs m =>
    simp only [Start.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at hv
    obtain ⟨⟨hm, hc⟩, hl⟩ := hv
    simp only [Fns.start, Bodies.link, Bodies.real, Except.ok.injEq] at h
    subst h
    unfold initWithBufferB
    rw [update_rw (b := ⟨cs, m, .fresh⟩) rfl rfl]
    dsimp only
    refine ⟨⟨Int.le_refl _, by simp, by simpa using hl, by simp, Or.inr ⟨_, rfl, ⟨by show LimitVal m; unfold LimitVal; omega, hc, hl⟩,
      rfl, Or.inr ⟨rfl, rfl, rfl, by simp, Or.inl rfl⟩⟩⟩, by simp [text], ?_⟩
    intro hn
    simp only [Start.narrow, beq_iff_eq] at hn
    right
    simp [text, hn, maxCharOf_nil, limitOf_eq]

end PyLean.UnicodeObj.WCore
