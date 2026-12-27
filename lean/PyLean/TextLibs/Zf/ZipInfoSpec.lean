import PyLean.TextLibs.Zf.InfoSpec

/-! What the methods of ZipInfo do, one by one. `u` is what is outside; a method that calls nothing outside leaves it. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle low self_ set_ num)

/-- Two statements with the same steps -/
macro "same" : tactic => `(tactic| repeat' first
  | exact Iff.rfl
  | refine Wv.sub_congr fun _ _ => ?_
  | refine then_congr fun _ _ => ?_
  | refine ite_iff ?_ ?_
  | refine and_congr ?_ ?_
  | refine forall_congr' fun _ => ?_)

section
variable {U : Type}
/-- Runs a method step by step -/
macro "run" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [bind_run, pure_run, raise_run, Wv.self_, Wv.set_, Wv.low, Wv.lift, $l,*])

def InitSpec (f : Os → T → List Int → M (Info × U) Unit) : Prop := ∀ o n d z u,
  (d = [] → f o n d (z, u) = (.error shortTuple, { z with orig := n, name := sanitize o n, date := d }, u)) ∧
  (∀ y r, d = y :: r → y < 1980 → f o n d (z, u) = (.error before1980, { z with orig := n, name := sanitize o n, date := d }, u)) ∧
  ∀ y r, d = y :: r → 1980 ≤ y → f o n d (z, u) = (.ok (), { orig := n, name := sanitize o n, date := d, ctype := 0, level := none, comment := [], extra := [], csys := (if o.win = true then 0 else 3), cver := 20, ever := 20, reserved := 0, flags := 0, volume := 0, iattr := 0, eattr := 0, headerOffset := z.headerOffset, crc := z.crc, csize := 0, fsize := 0, rawTime := z.rawTime, endOffset := none }, u)
theorem init_proven : InitSpec (U := U) initInfo := by
  intro o n d z u
  refine ⟨fun h => ?_, fun y r h hy => ?_, fun y r h hy => ?_⟩
  · subst h; rfl
  · subst h; run [initInfo, if_pos hy]
  · subst h
    have : ¬y < 1980 := by omega
    by_cases hw : o.win = true <;> run [initInfo, if_neg this, hw, if_true, if_false, Bool.false_eq_true]
def LevelSpec (g : M (Info × U) (Option Int)) (s : Option Int → M (Info × U) Unit) : Prop := ∀ z u, g (z, u) = (.ok z.level, z, u) ∧ ∀ v, s v (z, u) = (.ok (), { z with level := v }, u)
theorem level_proven : LevelSpec (U := U) getLevel setLevel := fun _ _ => ⟨rfl, fun _ => rfl⟩

/-- The parts of the text, each only under its condition -/
def ReprSpec (f : Os → T → (Int → T) → Info → T) : Prop := ∀ o cls mode z, f o cls mode z =
  cs "<" ++ cls ++ cs " filename=" ++ UnicodeObj.unicodeRepr z.name ++ (if z.ctype = 0 then [] else cs " compress_type=" ++ methodName z.ctype) ++
  (if z.eattr / 65536 = 0 then [] else cs " filemode=" ++ UnicodeObj.unicodeRepr (mode (z.eattr / 65536))) ++ (if andI z.eattr 0xFFFF = 0 then [] else cs " external_attr=" ++ hexX (andI z.eattr 0xFFFF)) ++
  (if isDir o z = true ∧ z.fsize = 0 then [] else cs " file_size=" ++ dec z.fsize) ++
  (if isDir o z = true ∧ z.csize = 0 ∨ z.ctype = 0 ∧ z.fsize = z.csize then [] else cs " compress_size=" ++ dec z.csize) ++ cs ">"
theorem flatten_add (c : Prop) [Decidable c] (r : List T) (x : T) : (if c then r ++ [x] else r).flatten = r.flatten ++ if c then x else [] := by split <;> simp
theorem ite_flip (c d : Prop) [Decidable c] [Decidable d] (x : T) (h : c ↔ ¬d) : (if c then x else []) = if d then [] else x := by by_cases hd : d <;> simp [hd, h]
theorem repr_proven : ReprSpec reprInfo := by
  intro o cls mode z
  simp only [reprInfo, List.flatten_append, flatten_add, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [ite_flip (z.ctype ≠ 0) (z.ctype = 0) _ (by simp), ite_flip (z.eattr / 65536 ≠ 0) (z.eattr / 65536 = 0) _ (by simp), ite_flip (andI z.eattr 0xFFFF ≠ 0) (andI z.eattr 0xFFFF = 0) _ (by simp),
    ite_flip (isDir o z = false ∨ z.fsize ≠ 0) (isDir o z = true ∧ z.fsize = 0) _ (by cases isDir o z <;> simp),
    ite_flip ((isDir o z = false ∨ z.csize ≠ 0) ∧ (z.ctype ≠ 0 ∨ z.fsize ≠ z.csize)) (isDir o z = true ∧ z.csize = 0 ∨ z.ctype = 0 ∧ z.fsize = z.csize) _ (by
      by_cases h1 : z.csize = 0 <;> by_cases h2 : z.ctype = 0 <;> by_cases h3 : z.fsize = z.csize <;> cases isDir o z <;> simp [h1, h2, h3])]

/-! ### Names in bytes -/

/-- With the flag 0x800 the name is written in ASCII if it can be, without it in cp437 if it can be, and the flag is taken away. Else it is written in UTF-8 with the flag, and what the encoder raises goes on. -/
def EncodeSpec (f : Info → Py (B × Int)) : Prop := ∀ z, let utf8 : Py (B × Int) := (encUtf8 z.name).map fun b => (b, orI z.flags 0x800)
  (bit z.flags 11 = true → f z = if ∀ c ∈ z.name, c < 128 then .ok (z.name, andI z.flags (-0x801)) else utf8) ∧
  (bit z.flags 11 = false → (∀ b, encCp437 z.name = some b → f z = .ok (b, andI z.flags (-0x801))) ∧ (encCp437 z.name = none → f z = utf8))
theorem encode_proven : EncodeSpec encodeName := by
  intro z
  have hu : (do let b ← encUtf8 z.name; return (b, orI z.flags (2 ^ 11)) : Py (B × Int)) = (encUtf8 z.name).map fun b => (b, orI z.flags 0x800) := by cases encUtf8 z.name <;> rfl
  refine ⟨fun h => ?_, fun h => ⟨fun b hb => ?_, fun hb => ?_⟩⟩
  · simp only [encodeName, h, if_true, encAscii, List.all_eq_true, decide_eq_true_eq]
    split <;> rename_i h2
    · split at h2
      · next h3 => cases h2; rw [if_pos h3]; rfl
      · cases h2
    · split at h2
      · cases h2
      · next h3 => rw [if_neg h3]; exact hu
  · simp only [encodeName, h, Bool.false_eq_true, if_false, hb]; rfl
  · simp only [encodeName, h, Bool.false_eq_true, if_false, hb]; exact hu
/-- A name without surrogates is always written, and the reader (:1590-1595) gets it back: as UTF-8 if the flag is set in what is written, else as cp437. -/
def NameLaw (f : Info → Py (B × Int)) : Prop := ∀ z, (∀ c ∈ z.name, c ≤ 0x10FFFF ∧ UnicodeObj.isSurrogate c = false) → 0 ≤ z.flags →
  ∃ b fl, f z = .ok (b, fl) ∧ (bit fl 11 = true → decUtf8 b = .ok z.name) ∧ (bit fl 11 = false → decCp437 b = z.name)
theorem bit_nat (n k : Nat) : bit (n : Int) k = n.testBit k := by
  have e : ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  rw [bit, e]
  show decide (((n &&& 2 ^ k : Nat) : Int) ≠ 0) = _
  have h : n &&& 2 ^ k = if n.testBit k = true then 2 ^ k else 0 := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : k = i
    · subst hi; cases h : n.testBit k <;> simp [h, Nat.testBit_two_pow_self]
    · cases h : n.testBit k <;> simp [hi, Nat.testBit_two_pow]
  rw [h]
  cases n.testBit k
  · rfl
  · simp only [if_true, decide_eq_true_eq]
    have := Nat.two_pow_pos k
    omega
theorem bit_clear (n : Nat) : bit (andI (n : Int) (-0x801)) 11 = false := by
  show bit ((n ^^^ (n &&& 2048) : Nat) : Int) 11 = false
  rw [bit_nat, Nat.testBit_xor, Nat.testBit_and, show (2048 : Nat).testBit 11 = true from by decide]; simp
theorem bit_set (n : Nat) : bit (orI (n : Int) 0x800) 11 = true := by
  show bit ((n ||| 2048 : Nat) : Int) 11 = true
  rw [bit_nat, Nat.testBit_or, show (2048 : Nat).testBit 11 = true from by decide]; simp
theorem ascii_cp437 {s : T} (h : ∀ c ∈ s, c < 128) : decCp437 s = s := (List.map_congr_left fun c hc => by rw [ImportSys.Zip.cp437, if_pos (h c hc)]).trans (List.map_id' s)
theorem name_law : NameLaw encodeName := by
  intro z hs hf
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hf
  have hu : (encUtf8 z.name).map (fun b => (b, orI z.flags 0x800)) = .ok (z.name.flatMap UnicodeObj.utf8EncodeChar, orI z.flags 0x800) := by rw [encUtf8, Url.utf8Encode_plain _ _ fun c hc => (hs c hc).2]; rfl
  have hd : decUtf8 (z.name.flatMap UnicodeObj.utf8EncodeChar) = .ok z.name := Url.utf8Decode_flatMap _ _ hs
  have h := encode_proven z
  have c0 : bit (andI z.flags (-0x801)) 11 = false := by rw [hn]; exact bit_clear n
  have c1 : bit (orI z.flags 0x800) 11 = true := by rw [hn]; exact bit_set n
  by_cases hb : bit z.flags 11 = true
  · have h := h.1 hb
    split at h
    · next ha => exact ⟨_, _, h, fun x => (by rw [c0] at x; cases x), fun _ => ascii_cp437 ha⟩
    · exact ⟨_, _, h.trans hu, fun _ => hd, fun x => (by rw [c1] at x; cases x)⟩
  · have h := h.2 (Bool.eq_false_iff.2 hb)
    rcases he : encCp437 z.name with _ | b
    · exact ⟨_, _, (h.2 he).trans hu, fun _ => hd, fun x => (by rw [c1] at x; cases x)⟩
    · exact ⟨_, _, h.1 b he, fun x => (by rw [c0] at x; cases x), fun _ => decCp437_enc he⟩

/-! ### `FileHeader` -/

/-- `extract_version` and `create_version` after the call -/
def raised (z : Info) (big : Bool) : Info :=
  let m := max (if big = true then 45 else 0) (if z.ctype = 12 then 46 else if z.ctype = 14 ∨ z.ctype = 93 then 63 else 0)
  { z with ever := max m z.ever, cver := max m z.cver }
/-- The crc and the two sizes that are written: zeros with the flag 8, else those of the object -/
def written (z : Info) (c : Int) : Int × Int × Int := if bit z.flags 3 = true then (0, 0, 0) else (c, z.csize, z.fsize)
def HeaderSpec (f : Option Bool → M (Info × U) B) : Prop := ∀ a z u,
  (z.date.length < 6 → f a (z, u) = (.error shortTuple, z, u)) ∧
  ∀ y mo d h mi s r, z.date = y :: mo :: d :: h :: mi :: s :: r →
    (bit z.flags 3 = false → z.crc = none → f a (z, u) = (.error (noSlot "CRC"), z, u)) ∧
    ∀ c, (bit z.flags 3 = true ∨ z.crc = some c) → ∀ crc csize fsize, written z c = (crc, csize, fsize) → ∀ big, big = a.getD (decide (fsize > 2147483647 ∨ csize > 2147483647)) →
      (big = true → ¬(F.q.fits fsize ∧ F.q.fits csize) → f a (z, u) = (.error (structErr "'Q' format requires 0 <= number <= 18446744073709551615"), z, u)) ∧
      ((big = true → F.q.fits fsize ∧ F.q.fits csize) →
        (∀ e, encodeName z = .error e → f a (z, u) = (.error e, raised z big, u)) ∧
        ∀ name flags, encodeName z = .ok (name, flags) →
          let extra := z.extra ++ if big = true then [1, 0, 16, 0] ++ le 8 fsize.toNat ++ le 8 csize.toNat else []
          let size := fun n : Int => if big = true then 0xffffffff else n
          f a (z, u) = ((pack [(.b, (raised z big).ever), (.b, z.reserved), (.h, flags), (.h, z.ctype), (.h, orI (orI (h * 2048) (mi * 32)) (s / 2)), (.h, orI (orI ((y - 1980) * 512) (mo * 32)) d), (.l, crc), (.l, size csize), (.l, size fsize),
            (.h, name.length), (.h, extra.length)]).map fun head => [80, 75, 3, 4] ++ head ++ name ++ extra, raised z big, u))
theorem minVersion_eq (t : Int) (m : Int) (hm : 0 ≤ m) (h45 : m ≤ 45) : minVersion t m = max m (if t = 12 then 46 else if t = 14 ∨ t = 93 then 63 else 0) := by
  unfold minVersion
  by_cases h1 : t = 12
  · rw [if_pos h1, if_pos h1]; omega
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : t = 14
    · rw [if_pos h2, if_pos (.inl h2)]; omega
    · rw [if_neg h2]
      by_cases h3 : t = 93
      · rw [if_pos h3, if_pos (.inr h3)]; omega
      · rw [if_neg h3, if_neg (by rintro (h | h) <;> contradiction)]; omega
theorem short_date {l : List Int} (h : l.length < 6) : dosStamp l = .error shortTuple := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> first | rfl | (simp only [List.length_cons] at h; omega)
theorem packQ (a b : Int) : pack [(.h, 1), (.h, 16), (.q, a), (.q, b)] = if F.q.fits a ∧ F.q.fits b then .ok ([1, 0, 16, 0] ++ le 8 a.toNat ++ le 8 b.toNat) else .error (structErr "'Q' format requires 0 <= number <= 18446744073709551615") := by
  simp only [pack, if_pos (show F.h.fits 1 by decide), if_pos (show F.h.fits 16 by decide)]
  by_cases ha : F.q.fits a
  · by_cases hb : F.q.fits b
    · rw [if_pos ha, if_pos hb, if_pos ⟨ha, hb⟩]; simp only [bind, Except.bind, pure, Except.pure, List.append_nil]; rfl
    · rw [if_pos ha, if_neg hb, if_neg fun h => hb h.2]; rfl
  · rw [if_neg ha, if_neg fun h => ha h.1]; rfl
theorem encodeName_raised (z : Info) (b : Bool) : encodeName (raised z b) = encodeName z := rfl
theorem header_proven : HeaderSpec (U := U) fileHeader := by
  intro a z u
  refine ⟨fun h => ?_, fun y mo d h mi s r hd => ?_⟩
  · unfold fileHeader; run [short_date h]
  have hs : dosStamp z.date = .ok (orI (orI ((y - 1980) * 512) (mo * 32)) d, orI (orI (h * 2048) (mi * 32)) (s / 2)) := by rw [hd]; rfl
  refine ⟨fun h3 hc => ?_, fun c hc crc csize fsize hw big hb => ?_⟩
  · unfold fileHeader; run [hs, headerSizes, h3, hc, Bool.false_eq_true, if_false]
  have hv : headerSizes z = .ok (crc, csize, fsize) := by
    rw [← hw]; unfold written headerSizes
    by_cases h3 : bit z.flags 3 = true
    · rw [if_pos h3, if_pos h3]
    · rw [if_neg h3, if_neg h3, hc.resolve_left h3]
  have hb' : a.getD (decide (fsize > ZIP64_LIMIT ∨ csize > ZIP64_LIMIT)) = big := by rw [hb]; rfl
  refine ⟨fun h1 h2 => ?_, fun h2 => ?_⟩
  · unfold fileHeader; run [hs, hv, hb', h1, if_true, zip64Extra, packQ, if_neg h2, Except.map]
  have hx : zip64Extra big z.extra csize fsize = .ok (z.extra ++ (if big = true then [1, 0, 16, 0] ++ le 8 fsize.toNat ++ le 8 csize.toNat else []), (if big = true then 0xffffffff else csize), (if big = true then 0xffffffff else fsize), if big = true then 45 else 0) := by
    cases big with
    | false => simp [zip64Extra]
    | true => simp only [zip64Extra, if_true, packQ, if_pos (h2 rfl), Except.map]
  have hm : minVersion z.ctype (if big = true then 45 else 0) = max (if big = true then 45 else 0) (if z.ctype = 12 then 46 else if z.ctype = 14 ∨ z.ctype = 93 then 63 else 0) := minVersion_eq _ _ (by split <;> omega) (by split <;> omega)
  have he : ∀ v w, encodeName { z with ever := v, cver := w } = encodeName z := fun _ _ => rfl
  refine ⟨fun e hn => ?_, fun name flags hn => ?_⟩
  · unfold fileHeader; run [hs, hv, hb', hx, he, hn, raised, hm]
  · unfold fileHeader; run [hs, hv, hb', hx, he, hn, raised, hm]
    simp only [sigLocal, List.append_assoc]
    generalize pack _ = p
    cases p <;> rfl

/-! ### `_decodeExtra` -/

/-- The three places of the field 1, in order; each takes 8 bytes only if the header had no room for it. Too few bytes are BadZipFile, with the numbers before it set. -/
def Zip64Spec (f : B → M (Info × U) Unit) : Prop := ∀ d z u,
  let a : Bool := decide (z.fsize = 0xFFFFFFFFFFFFFFFF ∨ z.fsize = 0xFFFFFFFF); let b : Bool := decide (z.csize = 0xFFFFFFFF)
  let k1 := if a = true then 8 else 0; let k2 := k1 + if b = true then 8 else 0
  let z1 := if a = true then { z with fsize := num d 0 8 } else z; let z2 := if b = true then { z1 with csize := num d k1 8 } else z1
  (d.length < k1 → f d (z, u) = (.error (badZip "Corrupt zip64 extra field. File size not found."), z, u)) ∧
  (k1 ≤ d.length → d.length < k2 → f d (z, u) = (.error (badZip "Corrupt zip64 extra field. Compress size not found."), z1, u)) ∧
  (k2 ≤ d.length → (z.headerOffset = none → f d (z, u) = (.error (noSlot "header_offset"), z2, u)) ∧
    (∀ h, z.headerOffset = some h → h ≠ 0xFFFFFFFF → f d (z, u) = (.ok (), z2, u)) ∧
    (z.headerOffset = some 0xFFFFFFFF → d.length < k2 + 8 → f d (z, u) = (.error (badZip "Corrupt zip64 extra field. Header offset not found."), z2, u)) ∧
    (z.headerOffset = some 0xFFFFFFFF → k2 + 8 ≤ d.length → f d (z, u) = (.ok (), { z2 with headerOffset := some ((num d k2 8 : Nat) : Int) }, u)))
theorem take64_ok {d : B} (h : 8 ≤ d.length) (n : String) (s : Info × U) : take64 d n s = (.ok ((num d 0 8 : Nat), d.drop 8), s) := by
  unfold take64; rw [if_pos (by rw [List.length_take]; omega)]; rfl
theorem take64_err {d : B} (h : d.length < 8) (n : String) (s : Info × U) : take64 d n s = (.error (noField n), s) := by
  unfold take64; rw [if_neg (by rw [List.length_take]; omega)]; rfl
theorem num_drop (d : B) (i k n : Nat) : num (d.drop i) k n = num d (i + k) n := by simp [num, List.drop_drop]
theorem lastPlace_run (d : B) (z : Info) (u : U) : lastPlace d (z, u) = if z.headerOffset = none then (.error (noSlot "header_offset"), z, u) else if z.headerOffset = some 0xFFFFFFFF then
    if d.length < 8 then (.error (noField "Header offset"), z, u) else (.ok (), { z with headerOffset := some ((num d 0 8 : Nat) : Int) }, u) else (.ok (), z, u) := by
  unfold lastPlace
  run []
  rcases hz : z.headerOffset with _ | h
  · rfl
  · by_cases hh : h = 0xFFFFFFFF
    · subst hh
      by_cases hl : d.length < 8
      · simp only [if_true, hl, reduceCtorEq, if_false, bind_run, take64_err hl]
      · simp only [if_true, hl, reduceCtorEq, if_false, bind_run, take64_ok (Nat.le_of_not_lt hl)]; rfl
    · simp [hh, pure_run]
theorem place_run (need : Info → Bool) (set : Info → Int → Info) (n : String) (d : B) (z : Info) (u : U) : place need set n d (z, u) =
    if need z = true then if d.length < 8 then (.error (noField n), z, u) else (.ok (d.drop 8), set z (num d 0 8 : Nat), u) else (.ok d, z, u) := by
  unfold place
  by_cases h : need z = true
  · by_cases hl : d.length < 8
    · run [h, hl, if_true, take64_err hl]
    · run [h, hl, if_true, if_false, take64_ok (Nat.le_of_not_lt hl)]
  · run [h, if_false, Bool.false_eq_true]
theorem zip64_proven : Zip64Spec (U := U) zip64Field := by
  intro d z u
  by_cases a : z.fsize = 0xFFFFFFFFFFFFFFFF ∨ z.fsize = 0xFFFFFFFF <;> by_cases b : z.csize = 0xFFFFFFFF
  all_goals
    have a' := a; have b' := b
    first | have da := decide_eq_false a | have da := decide_eq_true a
    first | have db := decide_eq_false b | have db := decide_eq_true b
    simp only [da, db, if_true, if_false, Bool.false_eq_true, Nat.add_zero, Nat.zero_add]
    refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h2 => ⟨fun h => ?_, fun v h hv => ?_, fun h h3 => ?_, fun h h3 => ?_⟩⟩
    all_goals first
      | (exfalso; omega)
      | (unfold zip64Field
         rw [bind_run]
         repeat first
           | rw [place_run]
           | rw [bind_run]
           | rw [if_pos (by first | exact decide_eq_true a' | exact decide_eq_true b' | ((try simp only [List.length_drop]); omega))]
           | rw [if_neg (by first | exact fun h => a' (of_decide_eq_true h) | exact fun h => b' (of_decide_eq_true h) | ((try simp only [List.length_drop]); omega))]
           | dsimp only
         first
           | rfl
           | (rw [lastPlace_run]
              try dsimp only
              rw [h]
              first
                | rfl
                | (rw [if_pos rfl] <;> (try simp only [num_drop, List.drop_drop, Nat.add_zero, noField]) <;> (try rfl); done)
                | (rw [if_neg (by simp), if_neg (by simpa using hv)] <;> (try simp only [num_drop, List.drop_drop, Nat.add_zero, noField]) <;> (try rfl))
                | (rw [if_neg (by simp), if_pos rfl, if_pos (by (try simp only [List.length_drop]); omega)] <;> (try simp only [num_drop, List.drop_drop, Nat.add_zero, noField]) <;> (try rfl))
                | (rw [if_neg (by simp), if_pos rfl, if_neg (by (try simp only [List.length_drop]); omega)] <;> (try simp only [num_drop, List.drop_drop, Nat.add_zero, noField]) <;> (try rfl))))
/-- The field 0x7075: a version, the crc of the name in the header, and a name in UTF-8 that takes its place if the version is 1 and the crc is that of the name -/
def PathSpec (f : Os → (T → M U Unit) → Int → B → M (Info × U) Unit) : Prop := ∀ o warn crc d z u,
  (d.length < 5 → f o warn crc d (z, u) = (.error (badZip "Corrupt unicode path extra field (0x7075)"), z, u)) ∧
  ∀ v a b c e n, d = v :: a :: b :: c :: e :: n → let sum : Int := (a + 256 * b + 65536 * c + 16777216 * e : Nat)
    (v ≠ 1 ∨ sum ≠ crc → f o warn crc d (z, u) = (.ok (), z, u)) ∧
    (v = 1 → sum = crc → (∀ x, decUtf8 n = .error x → f o warn crc d (z, u) = (.error (badZip "Corrupt unicode path extra field (0x7075): invalid utf-8 bytes"), z, u)) ∧
      (∀ t, decUtf8 n = .ok t → t ≠ [] → f o warn crc d (z, u) = (.ok (), { z with name := sanitize o t }, u)) ∧
      (decUtf8 n = .ok [] → f o warn crc d (z, u) = ((warn (cs "Empty unicode path extra field (0x7075)") u).1, z, (warn (cs "Empty unicode path extra field (0x7075)") u).2)))
theorem path_proven : PathSpec (U := U) pathField := by
  intro o warn crc d z u
  refine ⟨fun h => ?_, fun v a b c e n hd => ?_⟩
  · unfold pathField; rw [if_neg (by rw [List.length_take]; omega)]; rfl
  · subst hd
    have h1 : unle [v] = v := by simp [unle]
    have h2 : unle [a, b, c, e] = a + 256 * b + 65536 * c + 16777216 * e := by simp only [unle]; omega
    have h : pathField o warn crc (v :: a :: b :: c :: e :: n) = if v = 1 ∧ ((a + 256 * b + 65536 * c + 16777216 * e : Nat) : Int) = crc then
        match decUtf8 n with
        | .ok n => if n ≠ [] then set_ fun z => { z with name := sanitize o n } else low (warn emptyPath)
        | .error _ => raise (badZip "Corrupt unicode path extra field (0x7075): invalid utf-8 bytes")
      else pure () := by
      unfold pathField
      rw [if_pos (by simp)]
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, h1, h2]
      rfl
    refine ⟨fun hn => ?_, fun hv hs => ⟨fun x hx => ?_, fun t ht hne => ?_, fun ht => ?_⟩⟩
    · rw [h, if_neg (by rintro ⟨h1, h2⟩; rcases hn with h | h <;> contradiction)]; rfl
    · rw [h, if_pos ⟨hv, hs⟩, hx]; rfl
    · rw [h, if_pos ⟨hv, hs⟩, ht]; dsimp only; rw [if_pos hne]; rfl
    · rw [h, if_pos ⟨hv, hs⟩, ht]; rfl
/-- What is done for a field, and for the fields one after the other, then `k` -/
def act (o : Os) (warn : T → M U Unit) (crc : Int) (p : Nat × B) : M (Info × U) Unit := if p.1 = 1 then zip64Field p.2 else if p.1 = 0x7075 then pathField o warn crc p.2 else pure ()
def acts (o : Os) (warn : T → M U Unit) (crc : Int) (k : M (Info × U) Unit) : List (Nat × B) → M (Info × U) Unit
  | [] => k
  | p :: l => do act o warn crc p; acts o warn crc k l
/-- The fields 1 and 0x7075 are done in their order and all others passed over; less than four bytes at the end do nothing, and a field with fewer bytes than its length says is BadZipFile after all before it. `extra` is read once, at the start. -/
def DecodeSpec (f : Os → (T → M U Unit) → Int → M (Info × U) Unit) : Prop := ∀ o warn crc (l : List (Nat × B)) z u, (∀ p ∈ l, Field p) →
  (∀ t : B, t.length < 4 → z.extra = l.flatMap field ++ t → f o warn crc (z, u) = acts o warn crc (pure ()) l (z, u)) ∧
  ∀ i n t, i < 65536 → n < 65536 → t.length < n → z.extra = l.flatMap field ++ (le 2 i ++ le 2 n ++ t) →
    f o warn crc (z, u) = acts o warn crc (raise (badZip (str (cs "Corrupt extra field " ++ hex4 i ++ cs " (size=" ++ dec n ++ cs ")")))) l (z, u)
theorem unle_le2 {n : Nat} (h : n < 65536) : unle (le 2 n) = n := Wv.unle_le 2 n h
theorem loop_field (o : Os) (warn : T → M U Unit) (crc : Int) (i n k : Nat) (hi : i < 65536) (hn : n < 65536) (r : B) :
    decodeLoop o warn crc (k + 1) (le 2 i ++ le 2 n ++ r) = (if r.length < n then raise (corruptExtra i n) else (act o warn crc (i, r.take n) >>= fun _ => decodeLoop o warn crc k (r.drop n))) := by
  have e1 : (le 2 i ++ le 2 n ++ r).take 2 = le 2 i := by rw [List.append_assoc]; exact List.take_left' (Wv.le_length 2 i)
  have e2 : (le 2 i ++ le 2 n ++ r).drop 2 = le 2 n ++ r := by rw [List.append_assoc]; exact List.drop_left' (Wv.le_length 2 i)
  have e3 : (le 2 n ++ r).take 2 = le 2 n := List.take_left' (Wv.le_length 2 n)
  have hl : (le 2 i ++ le 2 n).length = 4 := by simp [Wv.le_length]
  have e4 : ((le 2 i ++ le 2 n ++ r).take (n + 4)).drop 4 = r.take n := by rw [List.drop_take, List.drop_left' hl, Nat.add_sub_cancel]
  have e5 : (le 2 i ++ le 2 n ++ r).drop (n + 4) = r.drop n := by rw [Nat.add_comm, ← List.drop_drop, List.drop_left' hl]
  have hl2 : (le 2 i ++ le 2 n ++ r).length = r.length + 4 := by rw [List.length_append, hl]; omega
  funext s
  simp only [decodeLoop, e1, e2, e3, e4, e5, hl2, unle_le2 hi, unle_le2 hn, if_pos (Nat.le_add_left 4 r.length)]
  by_cases h : r.length < n
  · rw [if_pos h, if_pos (by omega)]; rfl
  · rw [if_neg h, if_neg (by omega)]; simp only [act]
    by_cases h1 : i = 1
    · simp only [h1, if_true]
    · by_cases h2 : i = 0x7075
      · simp only [h2, if_true]; rfl
      · simp only [h1, h2, if_false]; rfl
theorem decode_proven : DecodeSpec (U := U) decodeExtra := by
  have key : ∀ (o : Os) (warn : T → M U Unit) (crc : Int) (l : List (Nat × B)) (k : Nat) (t : B), (∀ p ∈ l, Field p) → (l.flatMap field ++ t).length < k →
      ∃ j, t.length < j ∧ decodeLoop o warn crc k (l.flatMap field ++ t) = acts o warn crc (decodeLoop o warn crc j t) l := by
    intro o warn crc l
    induction l with
    | nil => intro k t _ hk; exact ⟨k, hk, rfl⟩
    | cons p l ih =>
      intro k t hl hk
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hp := hl p List.mem_cons_self
      have e : (p :: l).flatMap field ++ t = le 2 p.1 ++ le 2 p.2.length ++ (p.2 ++ (l.flatMap field ++ t)) := by simp only [List.flatMap_cons, field, List.append_assoc]
      rw [e] at hk ⊢
      simp only [List.length_append, Wv.le_length] at hk
      obtain ⟨j, hj, h⟩ := ih k t (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (by simp only [List.length_append]; omega)
      refine ⟨j, hj, ?_⟩
      rw [loop_field _ _ _ _ _ _ hp.1 hp.2, if_neg (by simp), List.take_left, List.drop_left, h]; rfl
  intro o warn crc l z u hl
  refine ⟨fun t ht he => ?_, fun i n t hi hn ht he => ?_⟩
  · obtain ⟨j, hj, h⟩ := key o warn crc l (z.extra.length + 1) t hl (by rw [← he]; omega)
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have : decodeLoop o warn crc (j + 1) t = pure () := by simp only [decodeLoop, if_neg (Nat.not_le_of_lt ht)]
    unfold decodeExtra; run []; rw [this] at h; rw [← h, ← he]
  · obtain ⟨j, hj, h⟩ := key o warn crc l (z.extra.length + 1) (le 2 i ++ le 2 n ++ t) hl (by rw [← he]; omega)
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [loop_field _ _ _ _ _ _ hi hn, if_pos ht] at h
    unfold decodeExtra; run []; rw [← he] at h; rw [h]; rfl

/-! ### `from_file` and `_for_archive` -/

/-- With `strict_timestamps` false a year before 1980 or after 2107 gives the first or the last moment there is; else the six numbers stay. -/
def ClampSpec (f : Bool → List Int → Py (List Int)) : Prop := (∀ d, f true d = .ok d) ∧ f false [] = .error shortTuple ∧
  ∀ y r, f false (y :: r) = .ok (if y < 1980 then [1980, 1, 1, 0, 0, 0] else if 2107 < y then [2107, 12, 31, 23, 59, 59] else y :: r)
theorem clamp_proven : ClampSpec clampDate := by
  refine ⟨fun _ => rfl, rfl, fun y r => ?_⟩
  simp only [clampDate, Bool.false_eq_true, if_false]
  by_cases h : y < 1980
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases h' : 2107 < y
    · rw [if_pos h', if_pos h']
    · rw [if_neg h', if_neg h']
/-- The name from its first character that is no separator; IndexError if it has none -/
def DropSpec (f : Os → T → Py T) : Prop := ∀ o p, (∀ c ∈ p, c = o.sep ∨ some c = o.alt) → f o p = .error (.indexError "string index out of range") ∧
  ∀ c r, ¬(c = o.sep ∨ some c = o.alt) → f o (p ++ c :: r) = .ok (c :: r)
theorem dropSeps_proven : DropSpec dropSeps := by
  intro o p
  induction p with
  | nil => exact fun _ => ⟨rfl, fun c r h => by simp only [List.nil_append, dropSeps, if_neg h]⟩
  | cons a p ih =>
    intro h
    have ih := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    have ha := h a List.mem_cons_self
    exact ⟨by simp only [dropSeps, if_pos ha, ih.1], fun c r hc => by simp only [List.cons_append, dropSeps, if_pos ha, ih.2 c r hc]⟩
variable {P Mt : Type}
/-- The steps of `from_file`, in their order. `arcname` is looked at only after the file; the name is that of the file if it is None. -/
def FromSteps (o : Os) (W : FromW U P Mt) : P × Option T × Bool → U → Res U Info → Prop := fun a u R =>
  let rest : P → U → Prop := fun p u => Then (W.stat p u) R fun st u => Then (W.localtime st.2.1 u) R fun d u =>
    (∀ e, clampDate a.2.2 (d.take 6) = .error e → Err R e u) ∧ ∀ date, clampDate a.2.2 (d.take 6) = .ok date →
      Then (W.dropDrive (a.2.1.getD (W.text p)) u) R fun n u => Then (W.normpath n u) R fun n u =>
        (∀ e, dropSeps o n = .error e → Err R e u) ∧ ∀ m, dropSeps o n = .ok m →
          let dir := isDirMode st.1; let name := if dir = true then m ++ [47] else m
          (date = [] → Err R shortTuple u) ∧ ∀ y r, date = y :: r → if y < 1980 then Err R before1980 u else
            Ret R { orig := name, name := sanitize o name, date := date, csys := if o.win = true then 0 else 3, cver := 20, ever := 20, eattr := if dir = true then orI ((st.1 &&& 0xFFFF : Nat) * 65536) 16 else (st.1 &&& 0xFFFF : Nat) * 65536, fsize := if dir = true then 0 else st.2.2 } u
  if W.isPathLike a.1 = true then Then (W.fspath a.1 u) R rest else rest a.1 u
theorem init_file (o : Os) (n : T) (d : List Int) (u : U) (R : Res U α) (k : Unit × Info → U → Prop) : Then (Wv.within ({} : Info) (initInfo o n d) u) R k ↔
    (d = [] → Err R shortTuple u) ∧ ∀ y r, d = y :: r → if y < 1980 then Err R before1980 u else k ((), { orig := n, name := sanitize o n, date := d, csys := if o.win = true then 0 else 3, cver := 20, ever := 20 }) u := by
  have h := init_proven o n d {} u
  rcases d with _ | ⟨y, r⟩
  · unfold Wv.within; rw [h.1 rfl]; dsimp only; rw [then_error]; simp [Err]
  · by_cases hy : y < 1980
    · unfold Wv.within; rw [h.2.1 y r rfl hy]; dsimp only; rw [then_error]
      refine ⟨fun hR => ⟨fun e => (by cases e), fun y' r' e => (by cases e; rw [if_pos hy]; exact hR)⟩, fun hR => ?_⟩
      have := hR.2 y r rfl; rw [if_pos hy] at this; exact this
    · unfold Wv.within; rw [h.2.2 y r rfl (by omega)]; dsimp only; rw [then_ok]
      refine ⟨fun hR => ⟨fun e => (by cases e), fun y' r' e => (by cases e; rw [if_neg hy]; exact hR)⟩, fun hR => ?_⟩
      have := hR.2 y r rfl; rw [if_neg hy] at this; exact this
theorem from_only (o : Os) (W : FromW U P Mt) : Only (FromSteps o W) fun a => fromFile o W a.1 a.2.1 a.2.2 := by
  intro a u R
  rw [then_run]
  simp only [fromFile, FromSteps, then_bind, then_ite, then_pure, Wv.lift_iff, init_file]
  same
  all_goals
    split <;> exact Iff.rfl
/-- The steps of `_for_archive`: the date is that of SOURCE_DATE_EPOCH if that is set and not empty, else the local time of now; nothing is changed before the date is known. -/
def ForSteps (W : DateW U Mt) : Int × Option Int → Info × U → Res (Info × U) Unit → Prop := fun a s R =>
  let z := s.1
  let fin : List Int → U → Prop := fun d u => Ret R () ({ z with date := d.take 6, ctype := a.1, level := a.2, eattr := if z.name.getLast? = some 47 then 0o40775 * 65536 + 16 else 0o600 * 65536 }, u)
  Wv.Sub W.epoch z s.2 R fun e u => match e with
    | some (c :: r) => Wv.Sub (W.int (c :: r)) z u R fun n u => Wv.Sub (W.gmtime n) z u R fin
    | _ => Wv.Sub W.now z u R fun t u => Wv.Sub (W.localtime t) z u R fin
theorem for_only (W : DateW U Mt) : Only (ForSteps W) fun a => forArchive W a.1 a.2 := by
  intro a s R
  obtain ⟨z, u⟩ := s
  have he : (endsWith z.name 47 = true) ↔ (z.name.getLast? = some 47) := by simp [endsWith]
  rw [then_run]
  simp only [forArchive, ForSteps]
  ways []
  refine Wv.sub_congr fun e u => ?_
  rcases e with _ | _ | ⟨c, r⟩
  all_goals
    simp only [Option.getD_none, Option.getD_some, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true, if_true, if_false]
    refine Wv.sub_congr fun x u => Wv.sub_congr fun d u => ?_
    by_cases h : z.name.getLast? = some 47
    · simp only [if_pos (he.2 h), if_pos h]; rfl
    · simp only [if_neg (fun x => h (he.1 x)), if_neg h]
end
end PyLean.TextLibs.Zf
