import PyLean.Datetime.ZoneTzif

/-!
`load_data` and `_TZifHeader` (Lib/zoneinfo/_common.py, CPython 3.15.2) on a well-formed file: the values, from
an encoder that writes the file as RFC 8536 lays it out.
-/

namespace PyLean.Datetime.Zone.Mend

open PyLean PyLean.Datetime PyLean.Datetime.Zone

/-! ## The encoder -/

/-- The low `size` bytes of `n`, the most significant first. -/
def encN : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => encN k (n / 256) ++ [UInt8.ofNat (n % 256)]

/-- Two's complement in `size` bytes. -/
def enc (size : Nat) (x : Int) : Bytes := encN size (x % (256 ^ size : Nat)).toNat

/-- The 44 bytes of a header: magic, version byte, 15 reserved bytes, six counts in the order isutcnt,
isstdcnt, leapcnt, timecnt, typecnt, charcnt. -/
def header (version : UInt8) (reserved : Bytes) (counts : List Int) : Bytes :=
  [84, 90, 105, 102] ++ ([version] ++ (reserved ++ counts.flatMap (enc 4)))

/-- What `x` must satisfy to be written in `size` bytes. -/
def Fits (size : Nat) (x : Int) : Prop := -(2 ^ (8 * size - 1) : Int) ≤ x ∧ x < 2 ^ (8 * size - 1)

/-! ## Reading -/

/-- The unread bytes of `f` are `r` (and `f` holds no more than `PY_SSIZE_T_MAX` bytes, as every object). -/
def At (f : BIO) (r : Bytes) : Prop :=
  f.data.drop f.pos = r ∧ f.pos ≤ f.data.length ∧ (f.data.length : Int) ≤ ssizeMax

theorem read_at {f : BIO} {a r : Bytes} (n : Int) (h : At f (a ++ r)) (hn : n = a.length) :
    ∃ f', f.read n = (a, f') ∧ At f' r := by
  obtain ⟨h1, h2, hs⟩ := h
  have hl := congrArg List.length h1
  simp only [List.length_drop, List.length_append] at hl
  refine ⟨{ f with pos := f.pos + a.length }, ?_, ?_, ?_, hs⟩
  · unfold BIO.read
    have hc : ¬ (n < 0 ∨ n > (f.data.length : Int) - f.pos) := by omega
    subst hn
    simp only [if_neg hc, h1, Int.toNat_natCast]
    simp
  · show f.data.drop (f.pos + a.length) = r
    rw [← List.drop_drop, h1]; simp
  · show f.pos + a.length ≤ f.data.length
    omega

theorem beNat_append (a : Bytes) (b : UInt8) : beNat (a ++ [b]) = beNat a * 256 + b.toNat := by
  simp [beNat, List.foldl_append]

theorem encN_length : ∀ k n, (encN k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [encN, encN_length k]

theorem beNat_encN : ∀ k n, beNat (encN k n) = n % 256 ^ k
  | 0, n => by simp [encN, beNat, Nat.mod_one]
  | k + 1, n => by
    rw [encN, beNat_append, beNat_encN k]
    have : (UInt8.ofNat (n % 256)).toNat = n % 256 := by simp
    rw [this, Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]
    omega

theorem enc_length (s : Nat) (x : Int) : (enc s x).length = s := encN_length _ _

theorem beInt_enc (s : Nat) (hs : s = 1 ∨ s = 4 ∨ s = 8) (x : Int) (h : Fits s x) : beInt (enc s x) = x := by
  unfold beInt
  simp only [enc_length]
  rw [enc, beNat_encN]
  unfold Fits at h
  rcases hs with rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Int.reducePow] at h ⊢ <;>
    split <;> omega

theorem beNat_enc1 (n : Nat) (h : n < 256) : beNat (enc 1 n) = n := by
  rw [enc, beNat_encN]; omega

theorem chunks_enc (s : Nat) : ∀ xs : List Int, chunks s xs.length (xs.flatMap (enc s)) = xs.map (enc s)
  | [] => rfl
  | x :: xs => by
    have h := enc_length s x
    have h1 : (enc s x ++ xs.flatMap (enc s)).take s = enc s x := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have h2 : (enc s x ++ xs.flatMap (enc s)).drop s = xs.flatMap (enc s) := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; rfl
    simp only [List.length_cons, List.flatMap_cons, chunks, List.map_cons, h1, h2, chunks_enc s xs]

theorem flatMap_enc_length (s : Nat) : ∀ xs : List Int, (xs.flatMap (enc s)).length = xs.length * s
  | [] => by simp
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, enc_length, flatMap_enc_length s xs, List.length_cons, Nat.add_mul]
    omega

theorem unpack_enc (s : Nat) (hs : s = 1 ∨ s = 4 ∨ s = 8) (xs : List Int) (h : ∀ x ∈ xs, Fits s x) (n : Int)
    (hn : n = xs.length) : unpackN n s true (xs.flatMap (enc s)) = .ok xs := by
  subst hn
  unfold unpackN
  rw [if_neg (by omega), if_neg (by rw [flatMap_enc_length]; simp)]
  simp only [Int.toNat_natCast, chunks_enc, List.map_map, if_true]
  congr 1
  conv => rhs; rw [← List.map_id xs]
  exact List.map_congr_left fun x hx => beInt_enc s hs x (h x hx)

theorem unpack_idx (xs : List Nat) (h : ∀ x ∈ xs, x < 256) (n : Int) (hn : n = xs.length) :
    unpackN n 1 false ((xs.map Int.ofNat).flatMap (enc 1)) = .ok (xs.map Int.ofNat) := by
  subst hn
  unfold unpackN
  rw [if_neg (by omega), if_neg (by rw [flatMap_enc_length]; simp)]
  have := chunks_enc 1 (xs.map Int.ofNat)
  rw [List.length_map] at this
  simp only [Int.toNat_natCast, this, List.map_map, Bool.false_eq_true, if_false]
  congr 1
  exact List.map_congr_left fun x hx => by
    show ((beNat (enc 1 (x : Int)) : Nat) : Int) = x
    rw [beNat_enc1 x (h x hx)]

/-! ## The header -/

/-- `_TZifHeader.from_file(stream)` (:151-168) with `__init__` (:146-148): the seven fields from 44 bytes, each
count big-endian and signed, and the stream after them; version byte NUL is version 1, a digit is its
value. Fewer than 4 bytes or another magic are the ValueError; 20 to 43 bytes a struct.error. -/
def HeaderOf (read : BIO → Py (Header × BIO)) : Prop :=
  (∀ (f : BIO) (v : UInt8) (reserved rest : Bytes) (a b c d e g : Int), reserved.length = 15 →
    (∀ x ∈ [a, b, c, d, e, g], Fits 4 x) → (v = 0 ∨ 48 ≤ v.toNat ∧ v.toNat ≤ 57) →
    At f (header v reserved [a, b, c, d, e, g] ++ rest) →
    ∃ f', read f = .ok (⟨if v = 0 then 1 else (v.toNat : Int) - 48, a, b, c, d, e, g⟩, f') ∧ At f' rest) ∧
  (∀ f : BIO, (f.data.drop f.pos).take 4 ≠ [84, 90, 105, 102] →
    read f = .error (.valueError "Invalid TZif file: magic not found")) ∧
  (∀ (v : UInt8) (tail : Bytes), (v = 0 ∨ 48 ≤ v.toNat ∧ v.toNat ≤ 57) → tail.length < 39 →
    read ⟨[84, 90, 105, 102, v] ++ tail, 0⟩ = .error (.named "error" "unpack requires a buffer of 24 bytes"))

def HeaderRead : Prop := HeaderOf headerFromFile

theorem version_ok (v : UInt8) (h : v = 0 ∨ 48 ≤ v.toNat ∧ v.toNat ≤ 57) :
    (if [v] = [0] then pure 1 else intOfVersionByte [v] : Py Int) = .ok (if v = 0 then 1 else (v.toNat : Int) - 48) := by
  by_cases hv : v = 0
  · subst hv; rfl
  · have h1 : 48 ≤ v.toNat ∧ v.toNat ≤ 57 := h.resolve_left hv
    rw [if_neg (by simpa using hv), if_neg hv]
    simp only [intOfVersionByte, if_pos h1]
    congr 1
    omega

theorem read_take (f : BIO) : (f.read 4).1 = (f.data.drop f.pos).take 4 := by
  unfold BIO.read
  simp only
  split
  · split
    · simp [List.drop_of_length_le (show f.data.length ≤ f.pos by omega)]
    · rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]
  · rfl

theorem headerRead_proven : HeaderRead := by
  refine ⟨fun f v rs rest a b c d e g hr hf hv h => ?_, fun f h => ?_, fun v tail hv ht => ?_⟩
  · unfold header at h
    simp only [List.append_assoc] at h
    obtain ⟨f1, r1, h1⟩ := read_at 4 h rfl
    obtain ⟨f2, r2, h2⟩ := read_at 1 h1 rfl
    obtain ⟨f3, r3, h3⟩ := read_at 15 h2 (by rw [hr]; rfl)
    obtain ⟨f4, r4, h4⟩ := read_at 24 h3 (by rw [flatMap_enc_length]; rfl)
    have hu := unpack_enc 4 (.inr (.inl rfl)) [a, b, c, d, e, g] hf 6 rfl
    refine ⟨f4, ?_, h4⟩
    have hver := version_ok v hv
    unfold headerFromFile
    simp only [r1, r2, r3, r4]
    simp only [ne_eq, not_true, if_false, hu]
    by_cases hz : v = 0
    · subst hz; rfl
    · rw [if_neg (by simpa using hz), if_neg hz] at hver
      simp only [List.cons.injEq, and_true, hz, if_false, hver]
      rfl
  · have h1 := read_take f
    unfold headerFromFile
    generalize f.read 4 = p at h1
    obtain ⟨m, f1⟩ := p
    simp only at h1
    subst h1
    simp only [if_pos h]
    rfl
  · have h0 : At ⟨[84, 90, 105, 102, v] ++ tail, 0⟩ ([84, 90, 105, 102] ++ ([v] ++ tail)) :=
      ⟨rfl, Nat.zero_le _, by simp only [List.length_append, List.length_cons, List.length_nil]; unfold ssizeMax; omega⟩
    obtain ⟨f1, r1, h1⟩ := read_at 4 h0 rfl
    obtain ⟨f2, r2, h2⟩ := read_at 1 h1 rfl
    have hver := version_ok v hv
    have hlen : ∀ f3 q, f2.read 15 = (q, f3) → ((f3.read 24).1).length ≠ 24 := by
      intro f3 q hq
      have hl : f2.data.length = f2.pos + tail.length := by
        have := congrArg List.length h2.1
        simp only [List.length_drop] at this
        have := h2.2.1
        omega
      unfold BIO.read at hq
      simp only [Prod.mk.injEq] at hq
      obtain ⟨_, rfl⟩ := hq
      unfold BIO.read
      simp only [List.length_take, List.length_drop, hl]
      split <;> (try split) <;> (try split) <;> (try split) <;> omega
    unfold headerFromFile
    simp only [r1, r2]
    have hx := hlen (f2.read 15).2 (f2.read 15).1 rfl
    have hu : unpackN 6 4 true ((f2.read 15).2.read 24).1 = .error (.named "error" "unpack requires a buffer of 24 bytes") := by
      unfold unpackN
      rw [if_neg (by decide), if_pos (by simpa using hx)]
      rfl
    simp only [ne_eq, not_true, if_false, hu]
    by_cases hz : v = 0
    · subst hz; rfl
    · rw [if_neg (by simpa using hz), if_neg hz] at hver
      simp only [List.cons.injEq, and_true, hz, if_false, hver]
      rfl

/-! ## The file -/

theorem At.drop {f : BIO} {a r : Bytes} (h : At f (a ++ r)) (n : Int) (hn : n = a.length) :
    ∃ f', f.seekCur n = .ok f' ∧ At f' r := by
  obtain ⟨h1, h2, hs⟩ := h
  have hl := congrArg List.length h1
  simp only [List.length_drop, List.length_append] at hl
  have hm : ssizeMin ≤ 0 := by decide
  refine ⟨{ f with pos := f.pos + a.length }, ?_, ?_, ?_, hs⟩
  · unfold BIO.seekCur
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [if_neg (show ¬ n + (f.pos : Int) < 0 by omega)]
    congr 2; omega
  · show f.data.drop (f.pos + a.length) = r
    rw [← List.drop_drop, h1]; simp
  · show f.pos + a.length ≤ f.data.length
    omega

/-- One local time type: the offset, the DST byte, the designation `name` and its place `at` in the
designation bytes. -/
structure Ty where
  utoff : Int
  dst : Int
  idx : Nat
  name : Bytes

/-- The 6 bytes of a ttinfo record. -/
def Ty.enc (t : Ty) : Bytes := Mend.enc 4 t.utoff ++ (Mend.enc 1 t.dst ++ Mend.enc 1 t.idx)

/-- The record is right for the designation bytes `chars`: the numbers fit, and `name`, UTF-8 text without a
NUL, stands at `idx` with a NUL after it. -/
def Ty.Good (chars : Bytes) (t : Ty) : Prop :=
  Fits 4 t.utoff ∧ Fits 1 t.dst ∧ t.idx < 128 ∧ (∀ b ∈ t.name, b ≠ 0) ∧ utf8Valid t.name = true ∧
  ∃ pre post, chars = pre ++ t.name ++ 0 :: post ∧ pre.length = t.idx

theorem unpackType_enc (chars : Bytes) (t : Ty) (h : t.Good chars) : unpackType t.enc = .ok (t.utoff, t.dst, t.idx) := by
  obtain ⟨h1, h2, h3, _⟩ := h
  have f3 : Fits 1 (t.idx : Int) := by unfold Fits; simp only [Nat.reduceMul, Nat.reduceSub, Int.reducePow]; omega
  have l4 := enc_length 4 t.utoff
  have one : ∀ x, ∃ b, Mend.enc 1 x = [b] := fun x => List.length_eq_one_iff.1 (enc_length 1 x)
  obtain ⟨b, hb⟩ := one t.dst
  obtain ⟨c, hc⟩ := one (t.idx : Int)
  have e1 := beInt_enc 4 (.inr (.inl rfl)) _ h1
  have e2 := beInt_enc 1 (.inl rfl) _ h2
  have e3 := beInt_enc 1 (.inl rfl) _ f3
  rw [hb] at e2; rw [hc] at e3
  unfold unpackType Ty.enc
  rw [hb, hc]
  generalize Mend.enc 4 t.utoff = a at l4 e1
  match a, l4 with
  | [x0, x1, x2, x3], _ => simp [e1, e2, e3]

theorem readTypes_enc (chars : Bytes) : ∀ (ts : List Ty) (f : BIO) (r : Bytes), (∀ t ∈ ts, t.Good chars) →
    At f (ts.flatMap Ty.enc ++ r) →
    ∃ f', readTypes ts.length f = .ok (ts.map fun t => (t.utoff, t.dst, (t.idx : Int)), f') ∧ At f' r
  | [], f, r, _, h => ⟨f, rfl, h⟩
  | t :: ts, f, r, hg, h => by
    rw [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨f1, r1, h1⟩ := read_at 6 h (by simp [Ty.enc, enc_length])
    obtain ⟨f2, r2, h2⟩ := readTypes_enc chars ts f1 r (fun x hx => hg x (List.mem_cons_of_mem _ hx)) h1
    refine ⟨f2, ?_, h2⟩
    simp only [List.length_cons, readTypes, r1, unpackType_enc chars t (hg t List.mem_cons_self), r2, bind, Except.bind,
      pure, Except.pure, List.map_cons]

theorem getAbbr_enc (chars : Bytes) (t : Ty) (h : t.Good chars) : getAbbr chars t.idx = .ok t.name := by
  obtain ⟨_, _, _, h0, hu, pre, post, hc, hp⟩ := h
  have hd : chars.drop t.idx = t.name ++ 0 :: post := by rw [hc, ← hp]; simp
  have hl : chars.length = t.idx + t.name.length + 1 + post.length := by rw [hc]; simp; omega
  have hf : (t.name ++ 0 :: post).findIdx? (· == 0) = some t.name.length := by
    rw [List.findIdx?_append]
    have : t.name.findIdx? (· == 0) = none := by
      rw [List.findIdx?_eq_none_iff]; intro x hx; simpa using h0 x hx
    simp [this, List.findIdx?_cons]
  have hn : findNul chars t.idx = (t.idx + t.name.length : Nat) := by
    unfold findNul
    simp only [if_neg (show ¬ (t.idx : Int) < 0 by omega), if_neg (show ¬ (chars.length : Int) - t.idx < 1 by omega),
      Int.toNat_natCast, hd, hf]
    push_cast; rfl
  have hs : pySlice chars t.idx (t.idx + t.name.length : Nat) = t.name := by
    unfold pySlice sliceIdx
    simp only [if_neg (show ¬ (t.idx : Int) < 0 by omega), if_neg (show ¬ ((t.idx + t.name.length : Nat) : Int) < 0 by omega),
      Int.toNat_natCast]
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), hd]
    simp
  unfold getAbbr
  simp only [hn, hs, hu, if_true]

theorem abbrs_enc (chars : Bytes) : ∀ ts : List Ty, (∀ t ∈ ts, t.Good chars) →
    (ts.map fun t => (t.idx : Int)).mapM (getAbbr chars) = (.ok (ts.map Ty.name) : Py (List Bytes))
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.map_cons, List.mapM_cons, getAbbr_enc chars t (h t List.mem_cons_self),
      abbrs_enc chars ts (fun x hx => h x (List.mem_cons_of_mem _ hx)), bind, Except.bind, pure, Except.pure]

theorem foldl_max_lt (n : Int) : ∀ (xs : List Int) (a : Int), a < n → (∀ x ∈ xs, x < n) → xs.foldl max a < n
  | [], _, h, _ => h
  | x :: xs, a, h, hx => foldl_max_lt n xs (max a x)
      (by have := hx x List.mem_cons_self; omega) (fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem readTrans_enc (s : Nat) (hs : s = 4 ∨ s = 8) (times : List Int) (idx : List Nat) (n : Nat) (f : BIO) (r : Bytes)
    (h1 : ∀ x ∈ times, Fits s x) (h2 : idx.length = times.length) (h3 : ∀ i ∈ idx, i < n) (h4 : n ≤ 256)
    (h : At f (times.flatMap (enc s) ++ ((idx.map Int.ofNat).flatMap (enc 1) ++ r))) :
    ∃ f', readTrans times.length n s f = .ok (times, idx.map Int.ofNat, f') ∧ At f' r := by
  unfold readTrans
  by_cases h0 : times = []
  · subst h0
    have : idx = [] := List.length_eq_zero_iff.1 h2
    subst this
    exact ⟨f, rfl, h⟩
  · have hl : times.length ≠ 0 := fun e => h0 (List.length_eq_zero_iff.1 e)
    obtain ⟨f1, r1, a1⟩ := read_at (times.length * s : Int) h (by rw [flatMap_enc_length]; push_cast; rfl)
    obtain ⟨f2, r2, a2⟩ := read_at (times.length : Int) a1 (by rw [flatMap_enc_length]; simp [h2])
    refine ⟨f2, ?_, a2⟩
    have u1 := unpack_enc s (.inr hs) times h1 times.length rfl
    have u2 := unpack_idx idx (fun x hx => by have := h3 x hx; omega) times.length (by rw [h2])
    have hm : ¬ (idx.map Int.ofNat).foldl max ((idx.map Int.ofNat).headD 0) ≥ (n : Int) := by
      have all : ∀ x ∈ idx.map Int.ofNat, x < (n : Int) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        have := h3 i hi
        show (i : Int) < n; omega
      have := foldl_max_lt n (idx.map Int.ofNat) ((idx.map Int.ofNat).headD 0) (by
        cases hi : idx.map Int.ofNat with
        | nil => simp at hi; rw [hi] at h2; simp at h2; omega
        | cons y ys => rw [hi] at all; exact all y List.mem_cons_self) all
      omega
    rw [if_pos (by omega)]
    simp only [r1, r2, u1, u2, if_neg hm, bind, Except.bind, pure, Except.pure]

theorem readTypesStage_enc (chars : Bytes) (ts : List Ty) (f : BIO) (r : Bytes) (hg : ∀ t ∈ ts, t.Good chars)
    (h : At f (ts.flatMap Ty.enc ++ r)) :
    ∃ f', readTypesStage ts.length f = .ok (ts.map fun t => (t.utoff, t.dst, (t.idx : Int)), f') ∧ At f' r := by
  obtain ⟨f', h1, h2⟩ := readTypes_enc chars ts f r hg h
  refine ⟨f', ?_, h2⟩
  unfold readTypesStage
  cases ts with
  | nil => simp [readTypes] at h1; simp [h1]; rfl
  | cons t ts =>
    rw [if_pos (by simp; omega)]
    simp only [Int.toNat_natCast, h1, bind, Except.bind, pure, Except.pure]
    simp

/-- The data of one block, in the order of the file: transition times in `s` bytes, their type indices, the
local time types, the designations. -/
def block (s : Nat) (times : List Int) (idx : List Nat) (ts : List Ty) (chars : Bytes) : Bytes :=
  times.flatMap (enc s) ++ ((idx.map Int.ofNat).flatMap (enc 1) ++ (ts.flatMap Ty.enc ++ chars))

/-- What a block must satisfy (RFC 8536, 3.2): one index for each time, of a type that exists. -/
def Good (s : Nat) (times : List Int) (idx : List Nat) (ts : List Ty) (chars : Bytes) : Prop :=
  (∀ x ∈ times, Fits s x) ∧ idx.length = times.length ∧ (∀ i ∈ idx, i < ts.length) ∧ ts.length ≤ 256 ∧
  (∀ t ∈ ts, t.Good chars) ∧ times.length < 2 ^ 31 ∧ chars.length < 2 ^ 31

def result (times : List Int) (idx : List Nat) (ts : List Ty) (tz : Option Bytes) : TzifData :=
  ⟨idx.map Int.ofNat, times, ts.map Ty.utoff, ts.map Ty.dst, ts.map Ty.name, tz⟩

/-- `load_data(fobj)` (:32-132). A version 1 file: the times in 4 bytes, and `tz_str` None, whatever
follows the designations. A version 2 to 4 file: the first header and the block that it announces are
skipped, whatever they hold; the values come from the second header and its block with 8-byte
times, and `tz_str` is the line between the two newlines after the leap seconds (12 bytes each) and the
two lists of indicators. -/
def LoadOf (load : Bytes → Py TzifData) : Prop :=
  ∀ (res1 res2 : Bytes) (times : List Int) (idx : List Nat) (ts : List Ty) (chars : Bytes),
    res1.length = 15 → res2.length = 15 →
    (∀ (isut isstd leap : Int) (rest : Bytes), Fits 4 isut → Fits 4 isstd → Fits 4 leap → Good 4 times idx ts chars →
      let file := header 0 res1 [isut, isstd, leap, times.length, ts.length, chars.length] ++
        (block 4 times idx ts chars ++ rest)
      (file.length : Int) ≤ ssizeMax → load file = .ok (result times idx ts none)) ∧
    (∀ (v v2 : UInt8) (isut isstd leap timecnt typecnt charcnt : Nat) (old leaps stds uts tz rest : Bytes),
      (50 ≤ v.toNat ∧ v.toNat ≤ 57) → (50 ≤ v2.toNat ∧ v2.toNat ≤ 57) →
      (∀ n ∈ [isut, isstd, leap, timecnt, typecnt, charcnt], n < 2 ^ 31) →
      old.length = timecnt * 5 + typecnt * 6 + charcnt + leap * 8 + isstd + isut →
      (∀ n ∈ [leaps.length, stds.length, uts.length], n < 2 ^ 31) → 
      Good 8 times idx ts chars → (∀ b ∈ tz, b ≠ 10) →
      ∀ n, leaps.length = n * 12 →
      let file := header v res1 [isut, isstd, leap, timecnt, typecnt, charcnt] ++ (old ++
        (header v2 res2 [uts.length, stds.length, n, times.length, ts.length, chars.length] ++
          (block 8 times idx ts chars ++ (leaps ++ stds ++ uts ++ ([10] ++ (tz ++ 10 :: rest))))))
      (file.length : Int) ≤ ssizeMax → load file = .ok (result times idx ts (some tz)))

def Load : Prop := LoadOf loadData

/-- From the header on: the shared part of the two versions. -/
theorem body_enc (s : Nat) (hs : s = 4 ∨ s = 8) (times : List Int) (idx : List Nat) (ts : List Ty) (chars r : Bytes)
    (hg : Good s times idx ts chars) (f : BIO) (h : At f (block s times idx ts chars ++ r)) :
    ∃ f1 f2 f3, readTrans times.length ts.length s f = .ok (times, idx.map Int.ofNat, f1) ∧
      readTypesStage ts.length f1 = .ok (ts.map fun t => (t.utoff, t.dst, (t.idx : Int)), f2) ∧
      f2.read chars.length = (chars, f3) ∧ At f3 r := by
  obtain ⟨g1, g2, g3, g4, g5, _⟩ := hg
  unfold block at h
  simp only [List.append_assoc] at h
  obtain ⟨f1, a1, b1⟩ := readTrans_enc s hs times idx ts.length f _ g1 g2 g3 g4 h
  obtain ⟨f2, a2, b2⟩ := readTypesStage_enc chars ts f1 _ g5 b1
  obtain ⟨f3, a3, b3⟩ := read_at (chars.length : Int) b2 rfl
  exact ⟨f1, f2, f3, a1, a2, a3, b3⟩

theorem fits4 (n : Nat) (h : n < 2 ^ 31) : Fits 4 (n : Int) := by
  unfold Fits; simp only [Nat.reduceMul, Nat.reduceSub, Int.reducePow]; omega

theorem read_data (f : BIO) (n : Int) : (f.read n).2.data = f.data := rfl

theorem readFooter_enc (hd : Header) (hv : hd.version ≥ 2) (a tz rest : Bytes) (f : BIO)
    (hn : hd.isutcnt + hd.isstdcnt + hd.leapcnt * 12 = a.length) (ht : ∀ b ∈ tz, b ≠ 10)
    (h : At f (a ++ ([10] ++ (tz ++ 10 :: rest)))) :
    readFooter hd f = .ok (some tz) := by
  obtain ⟨f1, r1, h1⟩ := At.drop h _ hn
  obtain ⟨f2, r2, h2⟩ := read_at 1 h1 rfl
  have hl : f2.readline.1 = tz ++ [10] := by
    unfold BIO.readline
    have hf : (tz ++ 10 :: rest).findIdx? (· == 10) = some tz.length := by
      rw [List.findIdx?_append]
      have : tz.findIdx? (· == 10) = none := by
        rw [List.findIdx?_eq_none_iff]; intro x hx; simpa using ht x hx
      simp [this, List.findIdx?_cons]
    simp only [h2.1, hf]
    rw [show tz ++ 10 :: rest = (tz ++ [10]) ++ rest by simp]
    exact List.take_left' (by simp)
  have hr : rstripNL (tz ++ [10]) = tz := by
    unfold rstripNL
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons_of_pos (by rfl)]
    have : tz.reverse.dropWhile (· == 10) = tz.reverse := by
      cases hq : tz.reverse with
      | nil => rfl
      | cons x xs =>
        have : x ∈ tz := by rw [← List.mem_reverse, hq]; exact List.mem_cons_self
        exact List.dropWhile_cons_of_neg (by simpa using ht x this)
    rw [this, List.reverse_reverse]
  unfold readFooter
  rw [if_pos hv]
  simp only [r1, r2, bind, Except.bind, pure, Except.pure]
  generalize f2.readline = p at hl
  obtain ⟨l, f3⟩ := p
  simp only at hl
  subst hl
  simp [hr]

theorem load_proven : Load := by
  intro res1 res2 times idx ts chars hr1 hr2
  constructor
  · intro isut isstd leap rest a1 a2 a3 hg file hsize
    have hg' := hg
    obtain ⟨_, _, _, g4, g5, g6, g7⟩ := hg'
    obtain ⟨f1, e1, h1⟩ := headerRead_proven.1 ⟨file, 0⟩ 0 res1 _ isut isstd leap times.length ts.length chars.length hr1
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨a1, a2, a3, fits4 _ g6, fits4 _ (by omega), fits4 _ g7⟩) (.inl rfl) ⟨rfl, Nat.zero_le _, hsize⟩
    obtain ⟨f2, f3, f4, e2, e3, e4, _⟩ := body_enc 4 (.inl rfl) times idx ts chars rest hg f1 h1
    have ab := abbrs_enc chars ts g5
    unfold loadData
    simp only [e1, bind, Except.bind, pure, Except.pure, if_true, e2, e3, e4, List.map_map, readFooter]
    have ab' : (ts.map ((fun x : Int × Int × Int => x.2.2) ∘ fun t => (t.utoff, t.dst, (t.idx : Int)))).mapM (getAbbr chars) =
      (.ok (ts.map Ty.name) : Py (List Bytes)) := ab
    simp only [ab']
    rfl
  · intro v v2 isut isstd leap timecnt typecnt charcnt old leaps stds uts tz rest hv hv2 hn hold hn2 hg ht n hln file hsize
    have hg' := hg
    obtain ⟨_, _, _, g4, g5, g6, g7⟩ := hg'
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn hn2
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hn
    obtain ⟨m1, m2, m3⟩ := hn2
    obtain ⟨f1, e1, h1⟩ := headerRead_proven.1 ⟨file, 0⟩ v res1 _ isut isstd leap timecnt typecnt charcnt hr1
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨fits4 _ n1, fits4 _ n2, fits4 _ n3, fits4 _ n4, fits4 _ n5, fits4 _ n6⟩)
      (.inr ⟨by omega, hv.2⟩) ⟨rfl, Nat.zero_le _, hsize⟩
    obtain ⟨f2, e2, h2⟩ := At.drop h1 (timecnt * 5 + typecnt * 6 + charcnt + leap * 8 + isstd + isut) (by rw [hold]; push_cast; rfl)
    obtain ⟨f3, e3, h3⟩ := headerRead_proven.1 f2 v2 res2 _ uts.length stds.length n times.length ts.length chars.length hr2
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨fits4 _ m3, fits4 _ m2, fits4 _ (by omega), fits4 _ g6, fits4 _ (by omega), fits4 _ g7⟩)
      (.inr ⟨by omega, hv2.2⟩) h2
    obtain ⟨f4, f5, f6, e4, e5, e6, h6⟩ := body_enc 8 (.inr rfl) times idx ts chars _ hg f3 h3
    have ab := abbrs_enc chars ts g5
    have ab' : (ts.map ((fun x : Int × Int × Int => x.2.2) ∘ fun t => (t.utoff, t.dst, (t.idx : Int)))).mapM (getAbbr chars) =
      (.ok (ts.map Ty.name) : Py (List Bytes)) := ab
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have hv20 : v2 ≠ 0 := by rintro rfl; simp at hv2
    have hv1 : ¬ ((v.toNat : Int) - 48 = 1) := by omega
    have foot := readFooter_enc ⟨(v2.toNat : Int) - 48, uts.length, stds.length, n, times.length, ts.length, chars.length⟩
      (by show (v2.toNat : Int) - 48 ≥ 2; omega) (leaps ++ stds ++ uts) tz rest f6
      (by simp [hln]; omega) ht h6
    unfold loadData
    simp only [e1, if_neg hv0, if_neg hv1, e2, e3, if_neg hv20, bind, Except.bind, pure, Except.pure, e4, e5, e6, List.map_map,
      ab', foot]
    rfl

/-! ## Wrong functions -/

def r15 : Bytes := List.replicate 15 0

theorem header_at {read : BIO → Py (Header × BIO)} (h : HeaderOf read) (v : UInt8) (hv : v = 0 ∨ 48 ≤ v.toNat ∧ v.toNat ≤ 57) :
    (read ⟨header v r15 [1, 2, 3, 4, 5, 6], 0⟩).toOption.map (·.1) =
      some ⟨if v = 0 then 1 else (v.toNat : Int) - 48, 1, 2, 3, 4, 5, 6⟩ := by
  obtain ⟨f', h1, _⟩ := h.1 ⟨header v r15 [1, 2, 3, 4, 5, 6], 0⟩ v r15 [] 1 2 3 4 5 6 rfl
    (by unfold Fits; decide) hv ⟨by simp, Nat.zero_le _, by simp [header, enc_length, r15]; unfold ssizeMax; omega⟩
  rw [h1]; rfl

/-- Always struct.error (the review's), isutcnt and isstdcnt exchanged, version 0 for the NUL, no test of
the magic. -/
theorem headerFails_wrong : ¬ HeaderOf (fun _ => .error (structError "unpack requires a buffer of 24 bytes")) :=
  fun h => absurd (header_at h 0 (.inl rfl)) (by decide)
theorem headerSwap_wrong : ¬ HeaderOf (fun f => (headerFromFile f).map fun p =>
    ({ p.1 with isutcnt := p.1.isstdcnt, isstdcnt := p.1.isutcnt }, p.2)) :=
  fun h => absurd (header_at h 0 (.inl rfl)) (by decide +kernel)
theorem headerZero_wrong : ¬ HeaderOf (fun f => (headerFromFile f).map fun p =>
    ({ p.1 with version := if p.1.version = 1 then 0 else p.1.version }, p.2)) :=
  fun h => absurd (header_at h 0 (.inl rfl)) (by decide +kernel)
theorem noMagic_wrong : ¬ HeaderOf (fun f => headerFromFile { f with data := [84, 90, 105, 102] ++ f.data.drop 4 }) :=
  fun h => absurd (congrArg (fun r : Py (Header × BIO) => r.toOption.isSome) (h.2.1 ⟨header 0 r15 [1, 2, 3, 4, 5, 6] |>.set 0 85, 0⟩
    (by decide +kernel))) (by decide +kernel)

/-- UTC and CET: one transition at 5 to type 1. -/
def types : List Ty := [⟨0, 0, 0, [85, 84, 67]⟩, ⟨3600, 1, 4, [67, 69, 84]⟩]
def chars8 : Bytes := [85, 84, 67, 0, 67, 69, 84, 0]

theorem good (s : Nat) (hs : s = 4 ∨ s = 8) : Good s [5] [1] types chars8 := by
  refine ⟨?_, rfl, by decide, by decide, ?_, by decide, by decide⟩
  · rcases hs with rfl | rfl <;> unfold Fits <;> decide
  · intro t ht
    simp only [types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨by unfold Fits; decide, by unfold Fits; decide, by decide, by decide, by decide, [], [67, 69, 84, 0], rfl, rfl⟩
    · exact ⟨by unfold Fits; decide, by unfold Fits; decide, by decide, by decide, by decide, [85, 84, 67, 0], [], rfl, rfl⟩

def file1 : Bytes := header 0 r15 [0, 0, 0, 1, 2, 8] ++ (block 4 [5] [1] types chars8 ++ [])
/-- Version 2, an empty first block, tz_str `X`. -/
def file2 : Bytes := header 50 r15 [0, 0, 0, 0, 0, 0] ++ ([] ++ (header 50 r15 [0, 0, 0, 1, 2, 8] ++
  (block 8 [5] [1] types chars8 ++ ([] ++ [] ++ [] ++ ([10] ++ ([88] ++ 10 :: []))))))

theorem at1 {load : Bytes → Py TzifData} (h : LoadOf load) : (load file1).toOption = some (result [5] [1] types none) :=
  congrArg Except.toOption ((h r15 r15 [5] [1] types chars8 rfl rfl).1 0 0 0 [] (by unfold Fits; decide) (by unfold Fits; decide)
    (by unfold Fits; decide) (good 4 (.inl rfl)) (by decide +kernel))
theorem at2 {load : Bytes → Py TzifData} (h : LoadOf load) : (load file2).toOption = some (result [5] [1] types (some [88])) :=
  congrArg Except.toOption ((h r15 r15 [5] [1] types chars8 rfl rfl).2 50 50 0 0 0 0 0 0 [] [] [] [] [88] [] (by decide) (by decide)
    (by decide) rfl (by decide) (good 8 (.inr rfl)) (by decide) 0 rfl (by decide +kernel))

/-- Always a failure, wrong transition times (the review's two); the first block of a version 2 file; no
tz_str; the DST byte and the offset of another type. -/
theorem fails_wrong : ¬ LoadOf (fun _ => .error (.valueError "Invalid TZif file: magic not found")) :=
  fun h => absurd (at1 h) (by decide)
theorem times_wrong : ¬ LoadOf (fun b => (loadData b).map fun r => { r with transUtc := r.transUtc.map (· + 1) }) :=
  fun h => absurd (at1 h) (by decide +kernel)
theorem firstBlock_wrong : ¬ LoadOf (fun b => loadData (b.set 4 0)) := fun h => absurd (at2 h) (by decide +kernel)
theorem noTz_wrong : ¬ LoadOf (fun b => (loadData b).map fun r => { r with tzStr := none }) :=
  fun h => absurd (at2 h) (by decide +kernel)
theorem typesReversed_wrong : ¬ LoadOf (fun b => (loadData b).map fun r => { r with utcoff := r.utcoff.reverse, isdst := r.isdst.reverse }) :=
  fun h => absurd (at1 h) (by decide +kernel)

end PyLean.Datetime.Zone.Mend
