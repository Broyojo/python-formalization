import PyLean.TextLibs.Em.DecHead

/-! What `Charset.header_encode` writes is read back by `decode_header`, and wrong functions -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Em.Dec

open PyLean PyLean.TextLibs.Em PyLean.TextLibs.Binascii
open PyLean.UnicodeObj (isSpace isLinebreak)

/-- An encoded word of the bytes d: q is quoprimime.header_encode, else base64mime.header_encode -/
def payOf (q : Bool) (d : List Nat) : Str := if q then transT headCh d else one64 d
def wordOf (q : Bool) (c : Str) (d : List Nat) : Str := 61 :: 63 :: (c ++ 63 :: (if q then 113 else 98) :: 63 :: (payOf q d ++ [63, 61]))
/-- A charset name that stands for itself: no `?`, no line break, in lower case -/
def CsOk (c : Str) : Prop := 63 ∉ c ∧ (∀ x ∈ c, isLinebreak x = false ∧ x ≠ 13) ∧ Email.lower c = c
/-- White space between two encoded words that are on the same line, or on two: then with blanks behind the line break -/
inductive Sep : Str → Prop
  | same (b : Str) : b ≠ [] → (∀ x ∈ b, isSpace x = true ∧ isLinebreak x = false ∧ x ≠ 13) → Sep b
  | nl (b : Str) : (∀ x ∈ b, isSpace x = true ∧ isLinebreak x = false ∧ x ≠ 13) → Sep (10 :: b)
/-- An encoded word: the white space in front of it, its form, charset and bytes -/
abbrev Item := Str × Bool × Str × List Nat
def itemsText : List Item → Str
  | [] => []
  | (b, q, c, d) :: r => b ++ wordOf q c d ++ itemsText r
/-- Encoded words with white space between them, each in one of the two forms: decode_header gives back the bytes and charsets, those of neighbours with the same charset as one pair. This is the form of each header that Header.encode makes of chunks whose charsets are all encoded. -/
def ReadBack (f : Fn) : Prop := ∀ codec (q0 : Bool) (c0 : Str) (d0 : List Nat) (l : List Item) R, Oct d0 → CsOk c0 → (∀ i ∈ l, Sep i.1 ∧ CsOk i.2.2.1 ∧ Oct i.2.2.2) →
  Runs ((d0, some c0) :: l.map fun i => (i.2.2.2, some i.2.2.1)) R →
  f codec (.text (wordOf q0 c0 d0 ++ itemsText l)) = .ok (R.map fun q => (.bytes (some q.1), q.2))

theorem head_plain : ∀ c < 256, ∀ x ∈ headCh c, x < 128 ∧ x ≠ 63 ∧ isSpace x = false ∧ isLinebreak x = false ∧ x ≠ 13 ∧ x ≠ 10 := by decide +kernel
theorem alpha_plain' : ∀ x ∈ b64Alpha, x < 128 ∧ x ≠ 63 ∧ isSpace x = false := by decide +kernel
theorem pay_plain (q : Bool) {d : List Nat} (h : Oct d) : ∀ x ∈ payOf q d, x < 128 ∧ x ≠ 63 ∧ isSpace x = false ∧ isLinebreak x = false ∧ x ≠ 13 ∧ x ≠ 10 := by
  intro x hx
  cases q with
  | true =>
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    rw [if_pos (h c hc)] at hx; exact head_plain c (h c hc) x hx
  | false =>
    have hx : x ∈ one64 d := hx
    obtain ⟨a, b, c, e⟩ := one_plain d h x hx
    have : x ≠ 63 ∧ isSpace x = false := by
      rw [← unwrap_one d h] at hx
      rcases unwrapped64_mem b64Alpha (by decide +kernel) d true x hx with h | ⟨rfl, -⟩
      · exact (alpha_plain' x h).2
      · decide +kernel
    exact ⟨a, this.1, this.2, e, c, b⟩
theorem word_ew (q : Bool) {c : Str} (hc : CsOk c) {d : List Nat} (hd : Oct d) (r : Str) : EW (wordOf q c d ++ r) c (if q then 113 else 98) (payOf q d) r := by
  have e : wordOf q c d ++ r = 61 :: 63 :: (c ++ 63 :: (if q then 113 else 98) :: 63 :: (payOf q d ++ 63 :: 61 :: r)) := by simp [wordOf]
  have pp := pay_plain q hd
  rw [e]
  refine .mk c _ _ r hc.1 (by cases q <;> rfl) (fun h => (pp 10 h).2.2.2.2.2 rfl) fun a b h => ?_
  have := congrArg List.dropLast h
  rw [List.dropLast_concat, List.dropLast_append_of_ne_nil (by simp)] at this
  exact (pp 63 (by rw [this]; simp [List.dropLast])).2.1 rfl
theorem word_plain (q : Bool) {c : Str} (hc : CsOk c) {d : List Nat} (hd : Oct d) : ∀ x ∈ wordOf q c d, isLinebreak x = false ∧ x ≠ 13 := by
  have k : ∀ x ∈ ([61, 63, 113, 98] : Str), isLinebreak x = false ∧ x ≠ 13 := by decide +kernel
  intro x hx
  simp only [wordOf, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h | h | h | h
  · exact k x (by simp [h])
  · exact k x (by simp [h])
  · exact hc.2.1 x h
  · exact k x (by simp [h])
  · exact k x (by rw [h]; cases q <;> simp)
  · exact k x (by simp [h])
  · have := pay_plain q hd x h; exact ⟨this.2.2.2.1, this.2.2.2.2.1⟩
  · exact k x (by simp [h])
  · exact k x (by simp [h])
theorem lines_put (t : Str) : ∀ x : Str, x ≠ [] → (∀ c ∈ x, isLinebreak c = false ∧ c ≠ 13) → linesT (x ++ t) = (x ++ (linesT t).headD []) :: (linesT t).tail := by
  have one : ∀ c t, isLinebreak c = false → c ≠ 13 → linesT (c :: t) = (c :: (linesT t).headD []) :: (linesT t).tail := by
    intro c t h1 h2
    rw [linesT.eq_3 _ _ (fun t' h => absurd h h2), if_neg (by simp [h1])]
    cases linesT t <;> rfl
  intro x
  induction x with
  | nil => intro h; exact absurd rfl h
  | cons c x ih =>
    intro _ h
    have hc := h c (.head _)
    rw [List.cons_append, one c _ hc.1 hc.2]
    by_cases e : x = []
    · subst e; rfl
    · rw [ih e fun y hy => h y (.tail _ hy)]; rfl
def ewW (q : Bool) (c : Str) (d : List Nat) : W := ⟨payOf q d, some (Email.lower [if q then 113 else 98]), some c⟩
def itemW (i : Item) : List W := (match i.1 with | 10 :: _ => [] | b => [⟨b, none, none⟩]) ++ [ewW i.2.1 i.2.2.1 i.2.2.2]
def Good (i : Item) : Prop := Sep i.1 ∧ CsOk i.2.2.1 ∧ Oct i.2.2.2
theorem ew_61 {t c p r : Str} {e : Nat} (h : EW t c e p r) : t.head? = some 61 := by cases h; rfl
theorem blank_clear {b : Str} (h : ∀ x ∈ b, isSpace x = true) (r : Str) : Clear b r := by
  rintro a t rfl n ⟨c, e, p, u, w⟩
  cases t with
  | nil => exact n rfl
  | cons x t =>
    have := h x (by simp)
    have : x ≠ 61 := by rintro rfl; exact absurd this (by decide +kernel)
    have := ew_61 w; simp at this; contradiction
theorem dw_nil {p : Nat → Bool} : ∀ l : List Nat, (∀ x ∈ l, p x = true) → l.dropWhile p = []
  | [], _ => rfl
  | x :: l, h => by rw [List.dropWhile_cons, if_pos (h x (.head _))]; exact dw_nil l fun y hy => h y (.tail _ hy)
theorem items_read : ∀ l : List Item, (∀ i ∈ l, Good i) → ∃ a b, Line false ((linesT (itemsText l)).headD []) a ∧ Lines (linesT (itemsText l)).tail b ∧ a ++ b = l.flatMap itemW
  | [], _ => ⟨[], [], .last false [] (fun a b e n => absurd (List.append_eq_nil_iff.1 e.symm).2 n), .nil, rfl⟩
  | (b, q, c, d) :: l, H => by
    obtain ⟨a', b', h1, h2, h3⟩ := items_read l fun i hi => H i (.tail _ hi)
    obtain ⟨sp, hc, hd⟩ := H _ (.head _)
    have hc : CsOk c := hc
    have hd : Oct d := hd
    have sp : Sep b := sp
    have E := word_ew q hc hd ((linesT (itemsText l)).headD [])
    have wp := word_plain q hc hd
    have wn : wordOf q c d ≠ [] := by simp [wordOf]
    have low : ({ text := payOf q d, enc := some (Email.lower [if q = true then 113 else 98]), cs := some (Email.lower c) } : W) = ewW q c d := by rw [hc.2.2]; rfl
    cases sp with
    | same _ hb hs =>
      have ln := lines_put (itemsText l) (b ++ wordOf q c d) (by simp [hb]) (fun x hx => by
        rcases List.mem_append.1 hx with h | h
        · exact (hs x h).2
        · exact wp x h)
      have L := Line.word false b _ c _ _ _ a' (blank_clear (fun x hx => (hs x hx).1) _) E h1
      rw [low] at L
      refine ⟨plainW b ++ ewW q c d :: a', b', ?_, by rw [itemsText, ln]; exact h2, ?_⟩
      · rw [itemsText, ln]; simp only [List.headD_cons, List.append_assoc]; exact L
      · have : itemW (b, q, c, d) = [⟨b, none, none⟩, ewW q c d] := by
          unfold itemW; dsimp only
          split
          · exact absurd (hs 10 (by first | exact .head _ | simp_all)).2.1 (by decide +kernel)
          · rfl
        rw [List.flatMap_cons, this, ← h3]; simp [plainW, hb]
    | nl b0 hs =>
      have ln := lines_put (itemsText l) (b0 ++ wordOf q c d) (by simp [wn]) (fun x hx => by
        rcases List.mem_append.1 hx with h | h
        · exact (hs x h).2
        · exact wp x h)
      have ls : linesT (itemsText ((10 :: b0, q, c, d) :: l)) = [] :: linesT ((b0 ++ wordOf q c d) ++ itemsText l) := by
        show linesT (10 :: ((b0 ++ wordOf q c d) ++ itemsText l)) = _
        rw [linesT.eq_3 _ _ (fun t' h => absurd h (by decide)), if_pos (by decide +kernel)]
      have L := Line.word true b0 _ c _ _ _ a' (blank_clear (fun x hx => (hs x hx).1) _) E h1
      rw [low] at L
      have st : Email.lstrip b0 = [] := by
        unfold Email.lstrip; exact dw_nil _ fun x hx => (hs x hx).1
      refine ⟨[], (ewW q c d :: a') ++ b', ?_, ?_, ?_⟩
      · rw [ls]; exact .last false [] (fun a b e n => absurd (List.append_eq_nil_iff.1 e.symm).2 n)
      · rw [ls, ln]; simp only [List.tail_cons]
        refine .cons _ _ _ _ ?_ h2
        simp only [List.append_assoc]; simpa [st, plainW] using L
      · rw [List.flatMap_cons, ← h3]; rfl
theorem pay_space (q : Bool) {d : List Nat} (h : Oct d) : isSpaceT (payOf q d) = false := by
  unfold isSpaceT
  cases e : payOf q d with
  | nil => rfl
  | cons x t => have := (pay_plain q h x (by rw [e]; exact .head _)).2.2.1; simp [this]
theorem kept_items : ∀ l : List Item, (∀ i ∈ l, Good i) → kept true (l.flatMap itemW) = l.map fun i => ewW i.2.1 i.2.2.1 i.2.2.2
  | [], _ => rfl
  | (b, q, c, d) :: l, H => by
    have ih := kept_items l fun i hi => H i (.tail _ hi)
    obtain ⟨sp, hc, hd⟩ := H _ (.head _)
    have hc : CsOk c := hc
    have hd : Oct d := hd
    have sp : Sep b := sp
    have ps := pay_space q hd
    have en : (ewW q c d).enc.isSome = true := rfl
    have tx : (ewW q c d).text = payOf q d := rfl
    cases sp with
    | same _ hb hs =>
      have : itemW (b, q, c, d) = [⟨b, none, none⟩, ewW q c d] := by
        unfold itemW; dsimp only
        split
        · exact absurd (hs 10 (by first | exact .head _ | simp_all)).2.1 (by decide +kernel)
        · rfl
      have bs : isSpaceT b = true := by unfold isSpaceT; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]; exact ⟨hb, fun x hx => (hs x hx).1⟩
      rw [List.flatMap_cons, this]
      simp only [List.cons_append, List.nil_append]
      rw [kept, if_pos ⟨rfl, bs, by rfl⟩, kept, if_neg (by simp), en, ih]; rfl
    | nl b0 hs =>
      have : itemW (10 :: b0, q, c, d) = [ewW q c d] := rfl
      rw [List.flatMap_cons, this]; simp only [List.cons_append, List.nil_append]
      rw [kept, if_neg (by rw [tx, ps]; simp), en, ih]; rfl
theorem raw256 (t : List Nat) (h : Oct t) : rawEsc t = t := by
  induction t with
  | nil => rfl
  | cons a t ih => have := h a (.head _); simp only [rawEsc, List.flatMap_cons] at ih ⊢
                   rw [ih fun x hx => h x (.tail _ hx), if_pos this]; rfl
theorem dec_item (q : Bool) (c : Str) {d : List Nat} (h : Oct d) : decodeW (ewW q c d) = .ok (d, some c) := by
  cases q with
  | true =>
    have : (Email.lower [if true = true then 113 else 98]) = [113] := by decide +kernel
    unfold decodeW ewW; dsimp only; rw [this, if_pos rfl]
    show Except.ok (rawEsc (qText (transT headCh d)), some c) = _
    unfold qText; rw [repl_under _ _ (Nat.le_refl _), sub_back d h, raw256 d h]
  | false =>
    have e : (Email.lower [if false = true then 113 else 98]) = [98] := by decide +kernel
    have pd : padded (one64 d) = one64 d := by
      unfold padded; rw [if_neg]
      have : (one64 d).length % 4 = 0 := by rw [one64, b2aLength_proven d h]; omega
      omega
    unfold decodeW ewW; dsimp only; rw [e, if_neg (by decide), if_pos rfl, show payOf false d = one64 d from rfl, pd]
    by_cases d0 : d = []
    · subst d0; rfl
    · rw [if_neg (fun h' => d0 ((one_nil d h).1 h')), raw256 _ (fun x hx => by have := (one_plain d h x hx).1; omega), one_back d h]
theorem dec_items : ∀ l : List Item, (∀ i ∈ l, Good i) → decodeAll (l.map fun i => ewW i.2.1 i.2.2.1 i.2.2.2) = .ok (l.map fun i => (i.2.2.2, some i.2.2.1))
  | [], _ => rfl
  | i :: l, H => by rw [List.map_cons, decodeAll, dec_item _ _ (H i (.head _)).2.2]; simp only [dec_items l fun i hi => H i (.tail _ hi)]; rfl
theorem read_back {f : Fn} (H : DecodeLaw f) : ReadBack f := by
  intro codec q c d l R hd hc hl hR
  obtain ⟨a, b, h1, h2, h3⟩ := items_read l hl
  have E := word_ew q hc hd ((linesT (itemsText l)).headD [])
  have ln := lines_put (itemsText l) (wordOf q c d) (by simp [wordOf]) (word_plain q hc hd)
  have L := Line.word true [] _ c _ _ _ a (fun a b e n => absurd (List.append_eq_nil_iff.1 e.symm).2 n) E h1
  rw [hc.2.2] at L
  refine ((H codec).1 _).2 _ (.ok ((ewW q c d :: a) ++ b) _ R ⟨[], _, _, _, _, _, rfl, word_ew q hc hd (itemsText l)⟩ ?_ ?_ hR)
  · rw [ln]; exact .cons _ _ _ _ L h2
  · rw [List.cons_append, h3, kept, if_neg (by simp)]
    show decodeAll (ewW q c d :: kept true _) = _
    rw [kept_items l hl, decodeAll, dec_item q c hd]; simp only [dec_items l hl]; rfl

/-! ### Wrong functions -/
theorem decode_eq {f : Fn} (H : DecodeLaw f) (codec) (h : Str) : f codec (.text h) = decodeHeader codec (.text h) := by
  obtain ⟨R, r⟩ := ((H codec).1 h).1; rw [((H codec).1 h).2 R r, read_ok codec r]
def noC : Str → Str → Except PyExc (List Nat) := fun _ _ => .error (.valueError "")
def upC : Str → Str → Except PyExc (List Nat) := fun s _ => .ok s
theorem refuteD {f : Fn} (h : String) (n : f noC (.text (h.toList.map Char.toNat)) ≠ decodeHeader noC (.text (h.toList.map Char.toNat))) : ¬ DecodeLaw f := fun H => n (decode_eq H _ _)
instance : DecidableEq (Except Err (List (Word × Option Str)))
  | .ok a, .ok b => if h : a = b then .isTrue (by rw [h]) else .isFalse (by simpa using h)
  | .error a, .error b => if h : a = b then .isTrue (by rw [h]) else .isFalse (by simpa using h)
  | .ok _, .error _ => .isFalse (by simp)
  | .error _, .ok _ => .isFalse (by simp)
/-- the body with another way to drop words and another way to put pairs together -/
def variant (drop : List W → List W) (put : List (List Nat × Option Str) → List (Option (List Nat) × Option Str)) (dec : List W → Except Err (List (List Nat × Option Str))) : Fn := fun codec a => match a with
  | .header cs => encodeAll codec cs
  | .text h => if ecreIn h = false then .ok [(.str h, none)] else
    (dec (drop ((linesT h).flatMap fun l => lineWords true (ecreSplit (l.length + 1) l)))).map fun ds => (put ds).map fun q => (.bytes q.1, q.2)
/-- white space between encoded words is kept -/
theorem dh_wrong1 : ¬ DecodeLaw (variant id (collapse none none) decodeAll) := refuteD "=?u?q?a?= =?u?q?b?=" (by decide +kernel)
/-- each word is a pair of its own -/
theorem dh_wrong2 : ¬ DecodeLaw (variant dropAll (fun ds => ds.map fun q => (some q.1, q.2)) decodeAll) := refuteD "=?u?q?a?= =?u?q?b?=" (by decide +kernel)
/-- no blank between two lines of text that is not encoded -/
theorem dh_wrong3 : ¬ DecodeLaw (variant dropAll (fun ds => (collapse none none (ds.map fun q => (q.1, some (q.2.getD [0])))).map fun q => (q.1, if q.2 = some [0] then none else q.2)) decodeAll) := refuteD "a\nb =?u?q?c?=" (by decide +kernel)
/-- base64 text without its padding is an error -/
theorem dh_wrong4 : ¬ DecodeLaw (variant dropAll (collapse none none) fun ws => if ws.any (fun w => w.enc = some [98] && w.text.length % 4 != 0) then .error (.parse "Base64 decoding error") else decodeAll ws) := refuteD "=?u?b?YQ?=" (by decide +kernel)
/-- a word that cannot be decoded stays as it is -/
theorem dh_wrong5 : ¬ DecodeLaw (variant dropAll (collapse none none) fun ws => decodeAll (ws.map fun w => match decodeW w with | .ok _ => w | .error _ => ⟨w.text, none, none⟩)) := refuteD "=?u?b?a?=" (by decide +kernel)
/-- the chunks of a Header without their charsets -/
theorem dh_wrong6 : ¬ DecodeLaw (fun codec a => match a with | .header _ => (decodeHeader codec a).map fun l => l.map fun q => (q.1, none) | a => decodeHeader codec a) := fun H => by
  have := (H upC).2.1 [([97], [98])] [[97]] rfl
  exact absurd this (by decide +kernel)

def DecodeLawHere : Prop := DecodeLaw decodeHeader ∧ ReadBack decodeHeader
theorem decodeLawHere : DecodeLawHere := ⟨decodeLaw_proven, read_back decodeLaw_proven⟩
end PyLean.TextLibs.Em.Dec
