import PyLean.TextLibs.Zf.Comp
import PyLean.TextLibs.Zf.ZipInfoSpec

/-! What the functions of Comp.lean do. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle low self_ set_ num)

/-! ### The old encryption -/

/-- One division by the polynomial of CRC-32, with the lowest bit first -/
def halve (c : Nat) : Nat := if c.testBit 0 = true then (c >>> 1) ^^^ 0xEDB88320 else c >>> 1
def GenCrcSpec (f : Nat → Nat) : Prop := ∀ c, f c = halve (halve (halve (halve (halve (halve (halve (halve c)))))))
theorem halve_eq (c : Nat) : (if c % 2 = 1 then (c / 2) ^^^ 0xEDB88320 else c / 2) = halve c := by
  unfold halve; rw [Nat.shiftRight_eq_div_pow, Nat.testBit_zero]; simp
theorem genCrc_proven : GenCrcSpec genCrc := by intro c; simp only [genCrc, crcBits, halve_eq]

theorem xor_left_comm (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]
theorem xor_twice (a b : Nat) : a ^^^ (b ^^^ a) = b := by rw [xor_left_comm, Nat.xor_self, Nat.xor_zero]
theorem halve_xor (a b : Nat) : halve (a ^^^ b) = halve a ^^^ halve b := by
  unfold halve
  rw [Nat.testBit_xor, Nat.shiftRight_xor_distrib]
  cases a.testBit 0 <;> cases b.testBit 0 <;> simp [Nat.xor_assoc, Nat.xor_comm, xor_left_comm, xor_twice]
theorem halve_double (m : Nat) : halve (2 * m) = m := by
  unfold halve
  rw [Nat.testBit_zero, Nat.shiftRight_eq_div_pow]
  rw [if_neg (by simp)]; omega
theorem genCrc_high (h l : Nat) (hl : l < 256) : genCrc (256 * h + l) = h ^^^ genCrc l := by
  have e : 256 * h + l = (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * h)))))))) ^^^ l := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * h))))))) = 2 ^ 8 * h by omega, Nat.testBit_xor, show 256 * h + l = 2 ^ 8 * h + l from rfl, Nat.testBit_two_pow_mul_add h hl, Nat.testBit_two_pow_mul]
    by_cases hi : i < 8
    · rw [if_pos hi]; simp [show ¬ 8 ≤ i by omega]
    · rw [if_neg hi]
      have : l.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ i by omega)))
      simp [this, show 8 ≤ i by omega]
  rw [e, genCrc_proven, genCrc_proven]
  simp only [halve_xor, halve_double]
/-- The table makes of a crc and a byte what eight divisions make of them, one for each bit. -/
def TableLaw (byte : List Nat → Nat → Nat → Nat) : Prop := ∀ ch crc, ch < 256 → byte crcTable ch crc = genCrc (crc ^^^ ch)
theorem table_law : TableLaw crcByte := by
  intro ch crc h
  have hl : (crc ^^^ ch) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hh : (crc ^^^ ch) / 256 = crc / 256 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow ch, Nat.div_eq_of_lt h, Nat.xor_zero]
  have := genCrc_high ((crc ^^^ ch) / 256) ((crc ^^^ ch) % 256) hl
  rw [Nat.div_add_mod, hh] at this
  rw [this, crcByte, crcTable, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl]; rfl

/-- The key byte that the next byte is xored with, from the third key (section 6.1.6 of the format's description) -/
def keyByte (k : Keys) : Nat := let t := k.k2 ||| 2; t * (t ^^^ 1) / 256 % 256
/-- The keys after a plain byte (6.1.5) -/
def nextKeys (k : Keys) (c : Nat) : Keys :=
  let k0 := genCrc (k.k0 ^^^ c)
  let k1 := ((k.k1 + k0 % 256) * 134775813 + 1) % 2 ^ 32
  ⟨k0, k1, genCrc (k.k2 ^^^ (k1 / 2 ^ 24))⟩
def startKeys : Keys := ⟨0x12345678, 0x23456789, 0x34567890⟩
/-- The table of the module is made once and used again. A new decrypter has the keys after the password; each call gives the plain bytes and keeps the keys after them. -/
def DecrypterSpec (new : Option (List Nat) → B → (List Nat × Keys) × Option (List Nat)) (dec : List Nat → Keys → B → B × Keys) : Prop :=
  (∀ pwd : B, (∀ c ∈ pwd, c < 256) → ∀ g, g = none ∨ g = some crcTable → new g pwd = ((crcTable, pwd.foldl nextKeys startKeys), some crcTable)) ∧
  ∀ k, dec crcTable k [] = ([], k) ∧ ∀ c r, c < 256 → dec crcTable k (c :: r) =
    let p := c ^^^ keyByte k; (p :: (dec crcTable (nextKeys k p) r).1, (dec crcTable (nextKeys k p) r).2)
theorem update_next (k : Keys) (c : Nat) (hc : c < 256) : updateKeys crcTable k c = nextKeys k c := by
  have e : ((k.k1 + genCrc (k.k0 ^^^ c) % 256) % 2 ^ 32 * 134775813 + 1) % 2 ^ 32 = ((k.k1 + genCrc (k.k0 ^^^ c) % 256) * 134775813 + 1) % 2 ^ 32 := by
    rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
  simp only [updateKeys, nextKeys, table_law c k.k0 hc, e]
  rw [table_law _ _ (by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 32)) (by decide))]
theorem xor_byte {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 := Nat.xor_lt_two_pow (n := 8) ha hb
theorem keyByte_lt (k : Keys) : keyByte k < 256 := Nat.mod_lt _ (by decide)
theorem decrypter_proven : DecrypterSpec newDecrypter decrypt := by
  refine ⟨fun pwd hp g hg => ?_, fun k => ⟨rfl, fun c r hc => ?_⟩⟩
  · have e : g.getD crcTable = crcTable := by rcases hg with rfl | rfl <;> rfl
    simp only [newDecrypter, e]
    have : ∀ (l : B) (k : Keys), (∀ c ∈ l, c < 256) → l.foldl (updateKeys crcTable) k = l.foldl nextKeys k := by
      intro l
      induction l with
      | nil => intros; rfl
      | cons a l ih => intro k h; rw [List.foldl_cons, List.foldl_cons, update_next k a (h a List.mem_cons_self), ih _ fun c hc => h c (List.mem_cons_of_mem _ hc)]
    rw [this pwd _ hp]; rfl
  · have := update_next k _ (xor_byte hc (keyByte_lt k))
    simp only [keyByte] at this
    simp only [decrypt, keyByte, this]
/-- An encrypter, written from the description of the format: each plain byte is xored with the key byte, and the keys go on with the plain byte. -/
def encrypt : Keys → B → B
  | _, [] => []
  | k, p :: r => (p ^^^ keyByte k) :: encrypt (nextKeys k p) r
/-- Decrypting in any pieces gives back what was encrypted with the same password. -/
def decPieces (dec : B → Keys → B × Keys) : Keys → List B → B
  | _, [] => []
  | k, d :: r => (dec d k).1 ++ decPieces dec (dec d k).2 r
def CryptLaw (new : Option (List Nat) → B → (List Nat × Keys) × Option (List Nat)) (dec : List Nat → Keys → B → B × Keys) : Prop := ∀ (pwd text : B) (ds : List B), (∀ c ∈ pwd, c < 256) → (∀ c ∈ text, c < 256) →
  ds.flatten = encrypt (pwd.foldl nextKeys startKeys) text → decPieces (fun d k => dec (new none pwd).1.1 k d) (new none pwd).1.2 ds = text
theorem decrypt_encrypt : ∀ (d rest text : B) (k : Keys), (∀ c ∈ text, c < 256) → d ++ rest = encrypt k text →
    ∃ a b, text = a ++ b ∧ (decrypt crcTable k d).1 = a ∧ rest = encrypt (decrypt crcTable k d).2 b := by
  intro d
  induction d with
  | nil => intro rest text k _ h; exact ⟨[], text, rfl, rfl, h⟩
  | cons c d ih =>
    intro rest text k ht h
    cases text with
    | nil => simp [encrypt] at h
    | cons p t =>
      simp only [encrypt, List.cons_append, List.cons.injEq] at h
      obtain ⟨hc, h⟩ := h
      have hp := ht p List.mem_cons_self
      have hcl : c < 256 := hc ▸ xor_byte hp (keyByte_lt k)
      have hback : c ^^^ keyByte k = p := by rw [hc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      obtain ⟨a, b, e1, e2, e3⟩ := ih rest t (nextKeys k p) (fun x hx => ht x (List.mem_cons_of_mem _ hx)) h
      have hd := (decrypter_proven.2 k).2 c d hcl
      simp only [hback] at hd
      refine ⟨p :: a, b, by rw [e1]; rfl, by rw [hd, e2], by rw [hd]; exact e3⟩
theorem crypt_law : CryptLaw newDecrypter decrypt := by
  intro pwd text ds hp ht hd
  rw [decrypter_proven.1 pwd hp none (.inl rfl)]
  dsimp only
  generalize pwd.foldl nextKeys startKeys = k at *
  induction ds generalizing k text with
  | nil =>
    cases text with
    | nil => rfl
    | cons => simp [encrypt] at hd
  | cons d ds ih =>
    obtain ⟨a, b, e1, e2, e3⟩ := decrypt_encrypt d ds.flatten text k ht (by simpa using hd)
    rw [decPieces, e2, ih b (fun c hc => ht c (by rw [e1]; exact List.mem_append_right _ hc)) _ e3, e1]

/-! ### The choice of a method -/

/-- 0 needs no module; 8, 12, 14 and 93 each need theirs, a RuntimeError; any other number is a NotImplementedError. -/
def CheckCompSpec (f : Mods → Int → Py Unit) : Prop := ∀ m, f m 0 = .ok () ∧
  f m 8 = (if m.zlib then .ok () else .error (.named "RuntimeError" "Compression requires the (missing) zlib module")) ∧
  f m 12 = (if m.bz2 then .ok () else .error (.named "RuntimeError" "Compression requires the (missing) bz2 module")) ∧
  f m 14 = (if m.lzma then .ok () else .error (.named "RuntimeError" "Compression requires the (missing) lzma module")) ∧
  f m 93 = (if m.zstd then .ok () else .error (.named "RuntimeError" "Compression requires the (missing) compression.zstd module")) ∧
  ∀ c, c ∉ [0, 8, 12, 14, 93] → f m c = .error (.named "NotImplementedError" "That compression method is not supported")
theorem checkComp_proven : CheckCompSpec checkCompression := by
  intro ⟨a, b, c, d⟩
  refine ⟨rfl, by cases a <;> rfl, by cases b <;> rfl, by cases c <;> rfl, by cases d <;> rfl, fun n h => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  simp only [checkCompression, h0, h1, h2, h3, h4, if_false]; rfl
section
variable {U O : Type}
/-- The one object that is made, or that none is -/
def Makes (m : M U (Option O)) (make : Make → M U O) (a : Option Make) : Prop := ∀ u, m u = match a with
  | none => (.ok none, u)
  | some a => match make a u with | (.ok o, v) => (.ok (some o), v) | (.error e, v) => (.error e, v)
/-- With its module there, each method gives one call with the level that was given: 15 bits of window and no header for zlib, whose level is -1 if none was given. An unknown method gives None here, and a missing module is an attribute of None. -/
def CompressorSpec (f : Mods → (Make → M U O) → Int → Option Int → M U (Option O)) : Prop := ∀ m make l,
  (m.zlib = true → Makes (f m make 8 l) make (some (.compressobj (l.getD (-1)) (-15)))) ∧ (m.zlib = false → ∀ u, f m make 8 l u = (.error (noAttr "compressobj"), u)) ∧
  (m.bz2 = true → Makes (f m make 12 l) make (some (.bz2Comp l))) ∧ (m.bz2 = false → ∀ u, f m make 12 l u = (.error (noAttr "BZ2Compressor"), u)) ∧
  Makes (f m make 14 l) make (some .lzmaComp) ∧
  (m.zstd = true → Makes (f m make 93 l) make (some (.zstdComp l))) ∧ (m.zstd = false → ∀ u, f m make 93 l u = (.error (noAttr "ZstdCompressor"), u)) ∧
  ∀ c, c ∉ [8, 12, 14, 93] → Makes (f m make c l) make none
theorem some_make (make : Make → M U O) (a : Make) : Makes (do return some (← make a)) make (some a) := by
  intro u; rw [bind_run]; dsimp only; rcases make a u with ⟨e | o, v⟩ <;> rfl
theorem compressor_proven : CompressorSpec (U := U) (O := O) getCompressor := by
  intro ⟨a, b, c, d⟩ make l
  refine ⟨?_, ?_, ?_, ?_, some_make make _, ?_, ?_, fun n h => ?_⟩
  · rintro rfl; cases l <;> exact some_make make _
  · rintro rfl u; rfl
  · rintro rfl; cases l <;> exact some_make make _
  · rintro rfl u; rfl
  · rintro rfl; exact some_make make _
  · rintro rfl u; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [getCompressor, h1, h2, h3, h4, if_false]; intro u; rfl
/-- What `_check_compression` refuses is refused with its exception; else the object for the method, and None for stored. The two exceptions at the end of the body are never raised. -/
def DecompressorSpec (f : List (Int × String) → Mods → (Make → M U O) → Int → M U (Option O)) : Prop := ∀ names m make c,
  (∀ e, checkCompression m c = .error e → ∀ u, f names m make c u = (.error e, u)) ∧
  (checkCompression m c = .ok () → Makes (f names m make c) make (([(8, .decompressobj (-15)), (12, .bz2Decomp), (14, .lzmaDecomp), (93, .zstdDecomp)] : List (Int × Make)).lookup c))
theorem decompressor_proven : DecompressorSpec (U := U) (O := O) getDecompressor := by
  intro names m make c
  refine ⟨fun e h u => by unfold getDecompressor; rw [bind_run, h]; rfl, fun h u => ?_⟩
  have run : ∀ u, getDecompressor names m make c u = _ := fun u => by unfold getDecompressor; rw [bind_run, h]
  rw [run]
  by_cases h0 : c = 0
  · subst h0; rfl
  by_cases h1 : c = 8
  · subst h1; exact some_make make _ u
  by_cases h2 : c = 12
  · subst h2; exact some_make make _ u
  by_cases h3 : c = 14
  · subst h3; exact some_make make _ u
  by_cases h4 : c = 93
  · subst h4; exact some_make make _ u
  · rw [(checkComp_proven m).2.2.2.2.2 c (by simp [h0, h1, h2, h3, h4])] at h; cases h

/-! ### LZMA -/

variable {L : Type}
def LzInitSpec (f : M (Option O × U) Unit) : Prop := ∀ o u, f (o, u) = (.ok (), none, u)
theorem lzInit_proven : LzInitSpec (U := U) (O := O) lzInit := fun _ _ => rfl
/-- The steps of `_init`: 0x09 0x04, the length of the properties in two bytes, and the properties; the new compressor is kept before that is made. -/
def StartSteps (W : Lzma U O L) : Unit → Option O × U → Res (Option O × U) (B × O) → Prop := fun _ s R =>
  Wv.Sub W.encProps s.1 s.2 R fun p u => Wv.Sub (W.decProps p) s.1 u R fun f u => Wv.Sub (W.comp f) s.1 u R fun o u =>
    if p.length < 65536 then Ret R ([9, 4] ++ le 2 p.length ++ p, o) (some o, u) else Err R (.named "error" "'H' format requires 0 <= number <= 65535") (some o, u)
theorem head_ok (n : Nat) (h : n < 65536) : pack [(.b, 9), (.b, 4), (.h, n)] = .ok ([9, 4] ++ le 2 n) := by
  have f1 : F.b.fits 9 := by decide
  have f2 : F.b.fits 4 := by decide
  have f3 : F.h.fits n := ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 h⟩
  rw [pack, if_pos f1, pack, if_pos f2, pack, if_pos f3, pack]; rfl
theorem head_err (n : Nat) (h : ¬n < 65536) : pack [(.b, 9), (.b, 4), (.h, n)] = .error (.named "error" "'H' format requires 0 <= number <= 65535") := by
  have f1 : F.b.fits 9 := by decide
  have f2 : F.b.fits 4 := by decide
  have f3 : ¬F.h.fits n := fun x => h (Int.ofNat_lt.1 x.2)
  rw [pack, if_pos f1, pack, if_pos f2, pack, if_neg f3]; rfl
theorem start_only (W : Lzma U O L) : Only (StartSteps W) fun _ => lzStart W := by
  intro a s R
  rw [then_run]
  simp only [lzStart, StartSteps]
  ways []
  refine Wv.sub_congr fun p u => Wv.sub_congr fun f u => Wv.sub_congr fun o u => ?_
  by_cases h : p.length < 65536
  · rw [head_ok _ h, if_pos h]; unfold Wv.lift; rw [then_ok]
  · rw [head_err _ h, if_neg h]; unfold Wv.lift; rw [then_error]
/-- `compress` and `flush`: the first call of the two puts the header in front of what the compressor gives. -/
def OutSteps (W : Lzma U O L) (step : O → M U B) : Unit → Option O × U → Res (Option O × U) B → Prop := fun _ s R => match s.1 with
  | none => Then (lzStart W s) R fun p s => Wv.Sub (step p.2) s.1 s.2 R fun d u => Ret R (p.1 ++ d) (s.1, u)
  | some o => Wv.Sub (step o) s.1 s.2 R fun d u => Ret R d (s.1, u)
theorem compress_only (W : Lzma U O L) (d : B) : Only (OutSteps W fun o => W.compress o d) fun _ => lzCompress W d := by
  intro a s R
  obtain ⟨o, u⟩ := s
  rw [then_run]
  simp only [lzCompress, OutSteps]
  ways []
  cases o <;> dsimp only <;> ways []
theorem flush_only (W : Lzma U O L) : Only (OutSteps W W.flush) fun _ => lzFlush W := by
  intro a s R
  obtain ⟨o, u⟩ := s
  rw [then_run]
  simp only [lzFlush, OutSteps]
  ways []
  cases o <;> dsimp only <;> ways []

def DecInitSpec (f : M (Dec O × U) Unit) : Prop := ∀ d u, f (d, u) = (.ok (), ⟨none, some [], false⟩, u)
theorem decInit_proven : DecInitSpec (U := U) (O := O) decInit := fun _ _ => rfl
/-- Input is needed as long as there is no decompressor; then its own answer is given. -/
def NeedsSpec (W : Lzma U O L) (f : M (Dec O × U) Bool) : Prop := (∀ d u, d.obj = none → f (d, u) = (.ok true, d, u)) ∧
  ∀ d o u, d.obj = some o → f (d, u) = ((W.needsInput o u).1, d, (W.needsInput o u).2)
theorem needs_proven (W : Lzma U O L) : NeedsSpec W (decNeeds W) := by
  refine ⟨fun d u h => ?_, fun d o u h => ?_⟩ <;> obtain ⟨_, _, _⟩ := d <;> simp only at h <;> subst h <;> rfl
/-- The inner call: `eof` is asked for after it and kept. -/
def Inner (W : Lzma U O L) (o : O) (data : B) (max : Int) (d : Dec O) (u : U) (R : Res (Dec O × U) B) : Prop :=
  Wv.Sub (W.decompress o data max) d u R fun r u => Wv.Sub (W.eof o) d u R fun e u => Ret R r ({ d with eof := e }, u)
/-- The steps of `decompress(data, max_length)`. Before there is a decompressor the bytes are put together; it is made when the whole header is there and at least one byte more, and gets what follows the header. -/
def DecSteps (W : Lzma U O L) : B × Int → Dec O × U → Res (Dec O × U) B → Prop := fun a s R =>
  let d := s.1
  match d.obj, d.rest with
  | some o, _ => Inner W o a.1 a.2 d s.2 R
  | none, none => Err R noRest s
  | none, some old =>
    let all := old ++ a.1; let kept : Dec O := { d with rest := some all }; let size := num all 2 2
    if all.length ≤ 4 ∨ all.length ≤ 4 + size then Ret R [] (kept, s.2)
    else Wv.Sub (W.decProps ((all.drop 4).take size)) kept s.2 R fun f u => Wv.Sub (W.decomp f) kept u R fun o u =>
      Inner W o (all.drop (4 + size)) a.2 { d with obj := some o, rest := none } u R
theorem dec_only (W : Lzma U O L) : Only (DecSteps W) fun a => decDecompress W a.1 a.2 := by
  intro a s R
  obtain ⟨⟨o, r, e⟩, u⟩ := s
  rw [then_run]
  simp only [decDecompress, DecSteps]
  ways []
  rcases o with _ | o
  · rcases r with _ | old
    · dsimp only; ways []
    · dsimp only
      generalize old ++ a.1 = all
      have e1 : (all.take 4).drop 2 = (all.drop 2).take 2 := by rw [List.drop_take]
      have e2 : (all.take (4 + num all 2 2)).drop 4 = (all.drop 4).take (num all 2 2) := by rw [List.drop_take, Nat.add_sub_cancel_left]
      ways [e1, decInner, Inner, show unle ((all.drop 2).take 2) = num all 2 2 from rfl, e2]
      by_cases h : all.length ≤ 4
      · rw [if_pos h, if_pos (.inl h)]
      · rw [if_neg h]
        by_cases h' : all.length ≤ 4 + num all 2 2
        · rw [if_pos h', if_pos (.inr h')]
        · rw [if_neg h', if_neg (by omega)]
  · dsimp only
    ways [decInner, Inner]
end
end PyLean.TextLibs.Zf
