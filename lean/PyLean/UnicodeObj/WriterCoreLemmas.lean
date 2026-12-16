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
`Prepare` copies it (unicode_writer.c:75-84). -/
def RO (w : CW) (b : SObj) : Prop :=
  w.readonly = true ∧ w.kind = 0 ∧ w.size = 0 ∧ w.pos = b.chars.length ∧ 0 < w.pos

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
    obtain ⟨hr, hk, hs, hpe, hpp⟩ := hro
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

end PyLean.UnicodeObj.WCore
