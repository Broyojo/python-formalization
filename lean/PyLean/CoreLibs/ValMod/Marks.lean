import PyLean.CoreLibs.ValMod.HostLaws
import PyLean.CoreLibs.EmailRest.Mime

/-!
The rules of Lib/email/mime/image.py and Lib/email/mime/audio.py on actual bytes: each gives the name of its format exactly for the data that have the marks of the format.
-/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailRest
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

variable {U : Type}

/-- The constants of bytes in the bodies -/
def marksG : List (String × V) := [
  ("b'FORM'", .byt (cs "FORM")), ("b'.snd'", .byt (cs ".snd")), ("b'RIFF'", .byt (cs "RIFF")), ("b'WAVE'", .byt (cs "WAVE")), ("b'fmt '", .byt (cs "fmt ")),
  ("b'JFIF'", .byt (cs "JFIF")), ("b'Exif'", .byt (cs "Exif")), ("b'\\xff\\xd8\\xff\\xdb'", .byt [255, 216, 255, 219]), ("b'\\x89PNG\\r\\n\\x1a\\n'", .byt [137, 80, 78, 71, 13, 10, 26, 10]),
  ("b'GIF87a'", .byt (cs "GIF87a")), ("b'GIF89a'", .byt (cs "GIF89a")), ("b'MM'", .byt (cs "MM")), ("b'II'", .byt (cs "II")), ("b'\\x01\\xda'", .byt [1, 218]),
  ("b'14'", .byt (cs "14")), ("b'25'", .byt (cs "25")), ("b'36'", .byt (cs "36")), ("b' \\t\\n\\r'", .byt [32, 9, 10, 13]), ("b'Y\\xa6j\\x95'", .byt [89, 166, 106, 149]),
  ("b'#define '", .byt (cs "#define ")), ("b'BM'", .byt (cs "BM")), ("b'WEBP'", .byt (cs "WEBP")), ("b'v/1\\x01'", .byt [118, 47, 49, 1])]
def slice (t : T) (i j : Nat) : T := (t.take j).drop i
def bytT (n : String) (a : List V) : Option (M U V V) := match n, a with
  | "_[_:_]", [.byt h, .int i, .int j] => some (pure (.byt (slice h i.toNat j.toNat)))
  | "_[:_]", [.byt h, .int j] => some (pure (.byt (h.take j.toNat)))
  | "_[_]", [.byt h, .int i] => some (match h[i.toNat]? with | some c => pure (.int c) | none => raise (bad "IndexError" "index out of range"))
  | _, _ => none
table bytT
def bytC (n : String) (a : List V) : Option Bool := match n, a with
  | "_ in {b'AIFC', b'AIFF'}", [.byt x] => some (x == cs "AIFC" || x == cs "AIFF")
  | "_ in _", [.int c, .byt t] => some (t.contains c.toNat)
  | _, _ => none
table bytC
abbrev Wb : World U V := vW (also bytT txt) (alsoT bytC cmps) marksG

/-! ### Marks -/

/-- `m` stands in `h` at the place `i`. -/
def MarkAt (m : T) (i : Nat) (h : T) : Prop := ∃ a b, h = a ++ m ++ b ∧ a.length = i
theorem slice_iff (h m : T) (i : Nat) (hm : m ≠ []) : slice h i (i + m.length) = m ↔ MarkAt m i h := by
  unfold slice MarkAt
  constructor
  · intro e
    have hl : i + m.length ≤ h.length := by
      have := congrArg List.length e
      rw [List.length_drop, List.length_take] at this
      have : 0 < m.length := List.length_pos_iff.2 hm
      omega
    refine ⟨h.take i, h.drop (i + m.length), ?_, by rw [List.length_take]; omega⟩
    have e1 := List.take_append_drop (i + m.length) h
    have e2 := List.take_append_drop i (h.take (i + m.length))
    rw [e, List.take_take, Nat.min_eq_left (by omega)] at e2
    rw [e2]; exact e1.symm
  · rintro ⟨a, b, rfl, rfl⟩
    rw [← List.length_append, List.take_left', List.drop_left'] <;> rfl
theorem take_iff (h m : T) (hm : m ≠ []) : h.take m.length = m ↔ MarkAt m 0 h := by
  have := slice_iff h m 0 hm
  simpa [slice] using this
theorem prefix_iff (h m : T) : m.isPrefixOf h = true ↔ MarkAt m 0 h := by
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨[], b, rfl, rfl⟩
  · rintro ⟨a, b, rfl, h⟩; have := List.length_eq_zero_iff.1 h; subst this; exact ⟨b, rfl⟩

def Aiff (h : T) : Prop := MarkAt (cs "FORM") 0 h ∧ (MarkAt (cs "AIFC") 8 h ∨ MarkAt (cs "AIFF") 8 h)
def Au (h : T) : Prop := MarkAt (cs ".snd") 0 h
def Wav (h : T) : Prop := MarkAt (cs "RIFF") 0 h ∧ MarkAt (cs "WAVEfmt ") 8 h
def Jpeg (h : T) : Prop := MarkAt (cs "JFIF") 6 h ∨ MarkAt (cs "Exif") 6 h ∨ MarkAt [0xff, 0xd8, 0xff, 0xdb] 0 h
def Png (h : T) : Prop := MarkAt [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a] 0 h
def Gif (h : T) : Prop := MarkAt (cs "GIF87a") 0 h ∨ MarkAt (cs "GIF89a") 0 h
def Tiff (h : T) : Prop := MarkAt (cs "MM") 0 h ∨ MarkAt (cs "II") 0 h
def Rgb (h : T) : Prop := MarkAt [0o1, 0o332] 0 h
/-- `P`, the digit of the plain or of the raw form, and a blank, tab, line feed or carriage return -/
def Portable (plain raw : Nat) (h : T) : Prop := ∃ d w b, h = 80 :: d :: w :: b ∧ (d = plain ∨ d = raw) ∧ w ∈ [32, 9, 10, 13]
def Rast (h : T) : Prop := MarkAt [0x59, 0xa6, 0x6a, 0x95] 0 h
def Xbm (h : T) : Prop := MarkAt (cs "#define ") 0 h
def Bmp (h : T) : Prop := MarkAt (cs "BM") 0 h
def Webp (h : T) : Prop := MarkAt (cs "RIFF") 0 h ∧ MarkAt (cs "WEBP") 8 h
def Exr (h : T) : Prop := MarkAt [0x76, 0x2f, 0x31, 0x01] 0 h
/-- The name `v` exactly for the data `P`, else None; nothing raises and nothing changes. -/
def Tells (P : T → Prop) (v : String) (f : V → M U V V) : Prop := ∀ s h, (P h → f (.byt h) s = (.ok (.str (cs v)), s)) ∧ (¬P h → f (.byt h) s = (.ok .none, s))
theorem tells {P : T → Prop} {v : String} {f : V → M U V V} (g : T → Bool) (hg : ∀ h, g h = true ↔ P h) (hf : ∀ s h, f (.byt h) s = (.ok (if g h then .str (cs v) else .none), s)) : Tells P v f := by
  intro s h
  constructor
  · intro hp; rw [hf, (hg h).2 hp]; rfl
  · intro hp; rw [hf, ite_eq_right (fun hh => hp ((hg h).1 hh))]

theorem starts_v {m : T} {t v : String} (e : look t marksG = some (.byt m)) : Tells (U := U) (MarkAt m 0) v (starts Wb t v) :=
  tells (fun h => m.isPrefixOf h) (fun h => prefix_iff h m) fun s h => by
    unfold starts
    simp only [asks]
    run [e]
    cases m.isPrefixOf h <;> run [] <;> simp
theorem wav_join (h : T) : MarkAt (cs "WAVEfmt ") 8 h ↔ slice h 8 12 = cs "WAVE" ∧ slice h 12 16 = cs "fmt " := by
  rw [← slice_iff h _ 8 (by decide)]
  show slice h 8 16 = cs "WAVE" ++ cs "fmt " ↔ _
  have e : slice h 8 16 = slice h 8 12 ++ slice h 12 16 := by
    unfold slice
    have := List.take_append_drop 4 ((h.take 16).drop 8)
    rw [List.take_drop, List.drop_drop, List.take_take] at this
    exact this.symm
  rw [e]
  constructor
  · intro h2
    have hl : (slice h 8 12).length = 4 := by
      have := congrArg List.length h2
      simp only [slice, List.length_append, List.length_drop, List.length_take, (by decide : (cs "WAVE").length = 4), (by decide : (cs "fmt ").length = 4)] at this ⊢; omega
    exact List.append_inj h2 hl
  · rintro ⟨h1, h2⟩; rw [h1, h2]
theorem tn0 : Int.toNat 0 = 0 := rfl
theorem tn1 : Int.toNat 1 = 1 := rfl
theorem tn2 : Int.toNat 2 = 2 := rfl
theorem portable_v {p r : Nat} {digits v : String} (e : look digits marksG = some (.byt [p, r])) : Tells (U := U) (Portable p r) v (portable Wb digits v) :=
  tells (fun h => match h with | 80 :: d :: w :: _ => (d == p || d == r) && [32, 9, 10, 13].contains w | _ => false)
    (fun h => by
      unfold Portable
      constructor
      · intro hh
        split at hh
        · rename_i d w b; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hh; exact ⟨d, w, b, rfl, hh.1, hh.2⟩
        · cases hh
      · rintro ⟨d, w, b, rfl, h1, h2⟩; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq]; exact ⟨h1, h2⟩)
    fun s h => by
      unfold portable
      simp only [idx]
      match h with
      | [] => run []; simp
      | [_] => run []; simp
      | [_, _] => run []; simp
      | a :: d :: w :: b =>
        have h0 : ¬(((a :: d :: w :: b).length : Int) < 3) := by simp only [List.length_cons]; omega
        have h9 : look "b' \\t\\n\\r'" marksG = some (.byt [32, 9, 10, 13]) := rfl
        simp only [List.length_cons] at h0
        run [e, h0, h9, List.getElem?_cons_zero, List.getElem?_cons_succ, tn0, tn1, tn2]
        by_cases h1 : a = 80
        · subst h1
          by_cases h2 : d = p ∨ d = r <;> by_cases h3 : w ∈ [32, 9, 10, 13] <;> simp_all [pure_run]
        · have h2 : ¬((a : Int) = 80) := by omega
          simp_all [pure_run]
theorem aiff_v : Tells (U := U) Aiff "x-aiff" (aiff Wb) :=
  tells (fun h => (cs "FORM").isPrefixOf h && (slice h 8 12 == cs "AIFC" || slice h 8 12 == cs "AIFF"))
    (fun h => by unfold Aiff; rw [← prefix_iff, ← slice_iff h (cs "AIFC") 8 (by decide), ← slice_iff h (cs "AIFF") 8 (by decide)]; simp [cs])
    fun s h => by
      unfold aiff
      simp only [asks]
      run [marksG]
      cases (cs "FORM").isPrefixOf h <;> run [] <;> simp
      split <;> rfl
theorem wav_v : Tells (U := U) Wav "x-wav" (wav Wb) :=
  tells (fun h => (cs "RIFF").isPrefixOf h && (slice h 8 12 == cs "WAVE" && slice h 12 16 == cs "fmt ")) (fun h => by unfold Wav; rw [← prefix_iff, wav_join]; simp)
    fun s h => by
      unfold wav
      simp only [asks]
      run [marksG]
      cases (cs "RIFF").isPrefixOf h <;> run [] <;> simp
      by_cases h1 : slice h 8 12 = cs "WAVE" <;> by_cases h2 : slice h 12 16 = cs "fmt " <;> simp [h1, h2, pure_run]
theorem webp_v : Tells (U := U) Webp "webp" (webp Wb) :=
  tells (fun h => (cs "RIFF").isPrefixOf h && slice h 8 12 == cs "WEBP") (fun h => by unfold Webp; rw [← prefix_iff, ← slice_iff h (cs "WEBP") 8 (by decide)]; simp [cs])
    fun s h => by
      unfold webp
      simp only [asks]
      run [marksG]
      cases (cs "RIFF").isPrefixOf h <;> run [] <;> simp
      by_cases h1 : slice h 8 12 = cs "WEBP" <;> simp [h1, pure_run]
theorem jpeg_v : Tells (U := U) Jpeg "jpeg" (jpeg Wb) :=
  tells (fun h => slice h 6 10 == cs "JFIF" || (slice h 6 10 == cs "Exif" || h.take 4 == [255, 216, 255, 219]))
    (fun h => by unfold Jpeg; rw [← take_iff h [0xff, 0xd8, 0xff, 0xdb] (by decide), ← slice_iff h (cs "JFIF") 6 (by decide), ← slice_iff h (cs "Exif") 6 (by decide)]; simp [cs])
    fun s h => by
      unfold jpeg
      simp only [either, orB]
      run [marksG]
      by_cases h1 : slice h 6 10 = cs "JFIF" <;> by_cases h2 : slice h 6 10 = cs "Exif" <;> by_cases h3 : h.take 4 = [255, 216, 255, 219] <;> simp [h1, h2, h3, pure_run, (by decide : ¬cs "Exif" = cs "JFIF")]
theorem two_v {a b : String} {x y : T} {k : Nat} {v : String} (e1 : look a marksG = some (.byt x)) (e2 : look b marksG = some (.byt y)) (hx : x.length = k) (hy : y.length = k) (h0 : 0 < k) (s : U) (h : T) :
    (do if (← either Wb (← (Wb (U := U)).call "_[:_]" [.byt h, .int k]) a b) = true then return V.str (cs v) else return V.none : M U V V) s = (.ok (if (h.take k == x || h.take k == y) then .str (cs v) else .none), s) := by
  simp only [either, orB]
  run [e1, e2, Int.toNat_natCast]
  by_cases h1 : h.take k = x <;> by_cases h2 : h.take k = y <;> simp [h1, h2, pure_run]
  all_goals (split <;> rfl)
theorem gif_v : Tells (U := U) Gif "gif" (gif Wb) :=
  tells (fun h => h.take 6 == cs "GIF87a" || h.take 6 == cs "GIF89a") (fun h => by unfold Gif; rw [← take_iff h (cs "GIF87a") (by decide), ← take_iff h (cs "GIF89a") (by decide)]; simp [cs])
    fun s h => two_v (k := 6) rfl rfl rfl rfl (by decide) s h
theorem tiff_v : Tells (U := U) Tiff "tiff" (tiff Wb) :=
  tells (fun h => h.take 2 == cs "MM" || h.take 2 == cs "II") (fun h => by unfold Tiff; rw [← take_iff h (cs "MM") (by decide), ← take_iff h (cs "II") (by decide)]; simp [cs])
    fun s h => two_v (k := 2) rfl rfl rfl rfl (by decide) s h

def MarkValues : Prop := ∀ {U : Type},
  Tells (U := U) Aiff "x-aiff" (aiff Wb) ∧ Tells (U := U) Au "basic" (au Wb) ∧ Tells (U := U) Wav "x-wav" (wav Wb) ∧ Tells (U := U) Jpeg "jpeg" (jpeg Wb) ∧ Tells (U := U) Png "png" (png Wb) ∧
  Tells (U := U) Gif "gif" (gif Wb) ∧ Tells (U := U) Tiff "tiff" (tiff Wb) ∧ Tells (U := U) Rgb "rgb" (rgb Wb) ∧ Tells (U := U) (Portable 49 52) "pbm" (pbm Wb) ∧ Tells (U := U) (Portable 50 53) "pgm" (pgm Wb) ∧
  Tells (U := U) (Portable 51 54) "ppm" (ppm Wb) ∧ Tells (U := U) Rast "rast" (rast Wb) ∧ Tells (U := U) Xbm "xbm" (xbm Wb) ∧ Tells (U := U) Bmp "bmp" (bmp Wb) ∧ Tells (U := U) Webp "webp" (webp Wb) ∧ Tells (U := U) Exr "exr" (exr Wb)
theorem markValues_proven : MarkValues := fun {U} =>
  ⟨aiff_v, starts_v rfl, wav_v, jpeg_v, starts_v rfl, gif_v, tiff_v, starts_v rfl, portable_v rfl, portable_v rfl, portable_v rfl, starts_v rfl, starts_v rfl, starts_v rfl, webp_v, starts_v rfl⟩

/-! ### Wrong functions -/

/-- The name for the data with `g`, else None -/
def says (v : String) (g : T → Bool) : V → M Unit V V := fun x => match x with | .byt h => pure (if g h then .str (cs v) else .none) | _ => unmodelled
theorem says_no {P : T → Prop} {v : String} {g : T → Bool} (h : T) (hd : (g h = true ∧ ¬P h) ∨ (g h = false ∧ P h)) : ¬Tells P v (says v g) := by
  intro hl
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := (hl () h).2 h2; simp [says, h1, pure_run] at this
  · have := (hl () h).1 h2; simp [says, h1, pure_run] at this
theorem not_at {m h : T} {i : Nat} (hm : m ≠ []) (e : slice h i (i + m.length) ≠ m) : ¬MarkAt m i h := fun hh => e ((slice_iff h m i hm).2 hh)
def begins (m : T) (h : T) : Bool := m.isPrefixOf h
/-- For a format with one mark `m`, wrong functions: the first byte is enough; the mark can be anywhere; the last byte is not looked at -/
def MarkW (v : String) (m : T) (c : Nat) : Prop := ¬Tells (MarkAt m 0) v (says v fun h => h.head? == some c) ∧ ¬Tells (MarkAt m 0) v (says v fun h => hasSub m h) ∧ ¬Tells (MarkAt m 0) v (says v (begins m.dropLast))
theorem mark_w (v : String) (m : T) (c x : Nat) (r : T) (e : m = c :: r) (hr : r ≠ []) (h1 : slice [c, x] 0 m.length ≠ m) (h2 : slice (x :: m) 0 m.length ≠ m) (h3 : slice (m.dropLast ++ [x]) 0 m.length ≠ m) :
    MarkW v m c := by
  have hm : m ≠ [] := by rw [e]; simp
  refine ⟨says_no [c, x] (.inl ⟨by simp, not_at hm (by simpa using h1)⟩), says_no (x :: m) (.inl ⟨?_, not_at hm (by simpa using h2)⟩), says_no (m.dropLast ++ [x]) (.inl ⟨by simp [begins], not_at hm (by simpa using h3)⟩)⟩
  unfold hasSub; rw [List.any_eq_true]
  exact ⟨1, by simp, by simp [NetMod.At]⟩
/-- The mark `m1` without its mate, the two in the other place, and one kind only -/
theorem aiff_w : ¬Tells Aiff "x-aiff" (says "x-aiff" (begins (cs "FORM"))) ∧ ¬Tells Aiff "x-aiff" (says "x-aiff" fun h => begins (cs "FORM") h && slice h 8 12 == cs "AIFF") ∧ ¬Tells Aiff "x-aiff" (says "x-aiff" fun h => begins (cs "FORM") h && slice h 4 8 == cs "AIFF") :=
  ⟨says_no (cs "FORM") (.inl ⟨by decide, fun h => h.2.elim (not_at (by decide) (by decide)) (not_at (by decide) (by decide))⟩),
   says_no (cs "FORM0000AIFC") (.inr ⟨by decide, ⟨[], cs "0000AIFC", rfl, rfl⟩, .inl ⟨cs "FORM0000", [], rfl, rfl⟩⟩),
   says_no (cs "FORMAIFF") (.inl ⟨by decide, fun h => h.2.elim (not_at (by decide) (by decide)) (not_at (by decide) (by decide))⟩)⟩
theorem wav_w : ¬Tells Wav "x-wav" (says "x-wav" (begins (cs "RIFF"))) ∧ ¬Tells Wav "x-wav" (says "x-wav" fun h => begins (cs "RIFF") h && slice h 8 12 == cs "WAVE") ∧ ¬Tells Wav "x-wav" (says "x-wav" fun h => slice h 8 16 == cs "WAVEfmt ") :=
  ⟨says_no (cs "RIFF") (.inl ⟨by decide, fun h => not_at (by decide) (by decide) h.2⟩), says_no (cs "RIFF0000WAVEJUNK") (.inl ⟨by decide, fun h => not_at (by decide) (by decide) h.2⟩), says_no (cs "RIFX0000WAVEfmt ") (.inl ⟨by decide, fun h => not_at (by decide) (by decide) h.1⟩)⟩
theorem webp_w : ¬Tells Webp "webp" (says "webp" (begins (cs "RIFF"))) ∧ ¬Tells Webp "webp" (says "webp" fun h => slice h 8 12 == cs "WEBP") ∧ ¬Tells Webp "webp" (says "webp" fun h => begins (cs "RIFF") h && slice h 4 8 == cs "WEBP") :=
  ⟨says_no (cs "RIFF0000WAVE") (.inl ⟨by decide, fun h => not_at (by decide) (by decide) h.2⟩), says_no (cs "RIFX0000WEBP") (.inl ⟨by decide, fun h => not_at (by decide) (by decide) h.1⟩), says_no (cs "RIFFWEBP") (.inl ⟨by decide, fun h => not_at (by decide) (by decide) h.2⟩)⟩
theorem jpeg_w : ¬Tells Jpeg "jpeg" (says "jpeg" fun h => slice h 6 10 == cs "JFIF") ∧ ¬Tells Jpeg "jpeg" (says "jpeg" (begins [255, 216, 255])) ∧ ¬Tells Jpeg "jpeg" (says "jpeg" fun h => slice h 6 10 == cs "JFIF" || slice h 6 10 == cs "Exif") :=
  ⟨says_no (cs "000000Exif") (.inr ⟨by decide, .inr (.inl ⟨cs "000000", [], rfl, rfl⟩)⟩),
   says_no [255, 216, 255, 0] (.inl ⟨by decide, fun h => h.elim (not_at (by decide) (by decide)) fun h => h.elim (not_at (by decide) (by decide)) (not_at (by decide) (by decide))⟩),
   says_no [255, 216, 255, 219] (.inr ⟨by decide, .inr (.inr ⟨[], [], rfl, rfl⟩)⟩)⟩
theorem gif_w : ¬Tells Gif "gif" (says "gif" (begins (cs "GIF"))) ∧ ¬Tells Gif "gif" (says "gif" (begins (cs "GIF89a"))) ∧ ¬Tells Gif "gif" (says "gif" (begins (cs "GIF87a"))) :=
  ⟨says_no (cs "GIF88a") (.inl ⟨by decide, fun h => h.elim (not_at (by decide) (by decide)) (not_at (by decide) (by decide))⟩), says_no (cs "GIF87a") (.inr ⟨by decide, .inl ⟨[], [], rfl, rfl⟩⟩), says_no (cs "GIF89a") (.inr ⟨by decide, .inr ⟨[], [], rfl, rfl⟩⟩)⟩
theorem tiff_w : ¬Tells Tiff "tiff" (says "tiff" (begins (cs "MM"))) ∧ ¬Tells Tiff "tiff" (says "tiff" (begins (cs "II"))) ∧ ¬Tells Tiff "tiff" (says "tiff" fun h => h.head? == some 77 || h.head? == some 73) :=
  ⟨says_no (cs "II") (.inr ⟨by decide, .inr ⟨[], [], rfl, rfl⟩⟩), says_no (cs "MM") (.inr ⟨by decide, .inl ⟨[], [], rfl, rfl⟩⟩), says_no (cs "IM") (.inl ⟨by decide, fun h => h.elim (not_at (by decide) (by decide)) (not_at (by decide) (by decide))⟩)⟩
/-- One form only; without the blank after it; any digit -/
def PortableW (p r : Nat) (v : String) : Prop := ¬Tells (Portable p r) v (says v (begins [80, p, 10])) ∧ ¬Tells (Portable p r) v (says v (begins [80, p])) ∧ ¬Tells (Portable p r) v (says v fun h => begins [80] h && digit (h.getD 1 0))
theorem portable_w {p r : Nat} {v : String} (h1 : p ≠ r) (h2 : p ≠ 55 ∧ r ≠ 55) : PortableW p r v := by
  refine ⟨says_no [80, r, 10] (.inr ⟨by simp [begins, List.isPrefixOf, h1], r, 10, [], rfl, .inr rfl, by decide⟩), says_no [80, p, 0] (.inl ⟨by simp [begins], ?_⟩), says_no [80, 55, 10] (.inl ⟨by decide, ?_⟩)⟩
  · rintro ⟨d, w, b, e, _, hw⟩; cases e; exact absurd hw (by decide)
  · rintro ⟨d, w, b, e, hd, _⟩; cases e; rcases hd with e | e
    · exact h2.1 e.symm
    · exact h2.2 e.symm
theorem pbm_w : PortableW 49 52 "pbm" := portable_w (by decide) (by decide)
theorem pgm_w : PortableW 50 53 "pgm" := portable_w (by decide) (by decide)
theorem ppm_w : PortableW 51 54 "ppm" := portable_w (by decide) (by decide)
theorem au_w : MarkW "basic" (cs ".snd") 46 := mark_w "basic" (cs ".snd") 46 0 _ rfl (by decide) (by decide) (by decide) (by decide)
theorem png_w : MarkW "png" [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a] 0x89 := mark_w "png" [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a] 0x89 0 _ rfl (by decide) (by decide) (by decide) (by decide)
theorem rgb_w : MarkW "rgb" [0o1, 0o332] 1 := mark_w "rgb" [0o1, 0o332] 1 0 _ rfl (by decide) (by decide) (by decide) (by decide)
theorem rast_w : MarkW "rast" [0x59, 0xa6, 0x6a, 0x95] 0x59 := mark_w "rast" [0x59, 0xa6, 0x6a, 0x95] 0x59 0 _ rfl (by decide) (by decide) (by decide) (by decide)
theorem xbm_w : MarkW "xbm" (cs "#define ") 35 := mark_w "xbm" (cs "#define ") 35 0 _ rfl (by decide) (by decide) (by decide) (by decide)
theorem bmp_w : MarkW "bmp" (cs "BM") 66 := mark_w "bmp" (cs "BM") 66 0 _ rfl (by decide) (by decide) (by decide) (by decide)
theorem exr_w : MarkW "exr" [0x76, 0x2f, 0x31, 0x01] 0x76 := mark_w "exr" [0x76, 0x2f, 0x31, 0x01] 0x76 0 _ rfl (by decide) (by decide) (by decide) (by decide)
end PyLean.CoreLibs.ValMod
