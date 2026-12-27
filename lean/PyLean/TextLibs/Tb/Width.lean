import PyLean.TextLibs.Tb.World
import PyLean.UnicodeObj.CodecProps
import PyLean.UnicodeObj.ObjectUtf8Props
import PyLean.UnicodeObj.ObjectChunksUtf8

/-!
Widths and offsets of Lib/traceback.py: `_byte_offset_to_character_offset`, `_str_width`, `_wlen`, `_display_width`, `_zip_display_width`. A text is a list of code points.
The codecs are the ones of `PyLean.UnicodeObj`; what `unicodedata` says is a parameter.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.UnicodeObj

/-- `x[:i]` for an int. -/
def before {α : Type} (l : List α) (i : Int) : List α := if 0 ≤ i then l.take i.toNat else l.take (l.length - (-i).toNat)
/-- `_byte_offset_to_character_offset(str, offset)`, :841-843; `offset` None is the whole text. -/
def byteOffset (t : T) (offset : Option Int) : Py Nat := do
  let b ← utf8Encode t .strict
  let d ← utf8Decode (match offset with | none => b | some i => before b i) .replace
  return d.length

/-- What `unicodedata` says about a character: `combining(c)` is not 0, `category(c)`, `east_asian_width(c)`; and the graphemes of a text. -/
structure Uni where
  combining : Nat → Bool
  category : Nat → String
  width : Nat → String
  graphemes : T → List T
/-- `_str_width(c)`, :1021-1036 -/
def strWidth (u : Uni) (c : Nat) : Nat :=
  if c < 128 then 1
  else if u.combining c = true then 0
  else if u.category c = "Cf" ∧ c ≠ 0xad then 0
  else if u.width c ∈ ["N", "Na", "H", "A"] then 1 else 2
/-- What follows a match of `[ -@]*[A-~]` at the start of the text. -/
def escTail : T → Option T
  | [] => none
  | c :: r => if 32 ≤ c ∧ c ≤ 64 then escTail r else if 65 ≤ c ∧ c ≤ 126 then some r else none
/-- What follows a match of `_ANSI_ESCAPE_SEQUENCE`, :1039. -/
def escAt : T → Option T
  | 27 :: 91 :: r => escTail r
  | _ => none
theorem escTail_lt : ∀ t r, escTail t = some r → r.length < t.length
  | [], _, h => by cases h
  | c :: t, r, h => by
    unfold escTail at h
    split at h
    · have := escTail_lt t r h; simp only [List.length_cons]; omega
    · split at h
      · cases h; simp
      · cases h
theorem escAt_lt {t r : T} (h : escAt t = some r) : r.length < t.length := by
  unfold escAt at h
  split at h
  · have := escTail_lt _ _ h; simp only [List.length_cons]; omega
  · cases h
/-- The lengths of `_ANSI_ESCAPE_SEQUENCE.findall(s)`. -/
def escapes (t : T) : List Nat :=
  match h : escAt t with
  | some r => (t.length - r.length) :: escapes r
  | none => match t with
    | [] => []
    | _ :: r => escapes r
termination_by t.length
decreasing_by
  · exact escAt_lt h
  · simp
/-- `_wlen(s)`, :1042-1051; an int, since it takes a length from another. -/
def wlen (u : Uni) (t : T) : Int :=
  match t with
  | [c] => if c ≠ 0x1a then strWidth u c else whole
  | _ => whole
where whole : Int := ((t.map (strWidth u)).sum : Nat) - ((escapes t).sum : Nat) + (t.count 0x1a : Nat)
/-- `_display_width(line, offset=None)`, :1054-1062 -/
def displayWidth (u : Uni) (line : T) (offset : Option Int) : Int := match offset with
  | none => wlen u line
  | some i => wlen u (before line i)
/-- `zip` of the characters with `next(carets, "")`. -/
def zipAscii : T → List T → List (T × T)
  | [], _ => []
  | c :: r, [] => ([c], []) :: zipAscii r []
  | c :: r, x :: xs => ([c], x) :: zipAscii r xs
/-- For each grapheme the next carets, as many as it is wide. -/
def zipWide (u : Uni) : List T → List T → List (T × T)
  | [], _ => []
  | g :: r, xs => let n := (displayWidth u g none).toNat; (g, (xs.take n).flatten) :: zipWide u r (xs.drop n)
/-- `_zip_display_width(line, carets)`, :1006-1017: the pairs in their order. -/
def zipWidth (u : Uni) (line : T) (carets : List T) : List (T × T) := if (∀ c ∈ line, c < 128) ∧ 0x1a ∉ line then zipAscii line carets else zipWide u (u.graphemes line) carets

/-! ### Laws -/

/-- The characters that begin before the byte `k`. -/
def begun : T → Nat → Nat
  | [], _ => 0
  | c :: r, k => if k = 0 then 0 else 1 + begun r (k - (utf8EncodeChar c).length)
def Scalars (t : T) : Prop := ∀ c ∈ t, c ≤ maxUnicode ∧ isSurrogate c = false
/-- A character counts as soon as one of its bytes does; the whole text for no offset; a negative one counts from the end; a text with a surrogate has no such bytes. -/
def ByteSpec (f : T → Option Int → Py Nat) : Prop := ∀ t, (Scalars t → f t none = .ok t.length ∧ ∀ i : Int, f t (some i) =
    .ok (begun t (if 0 ≤ i then i.toNat else (t.flatMap utf8EncodeChar).length - (-i).toNat))) ∧ ((∃ c ∈ t, isSurrogate c = true) → ∀ i, ∃ e, f t i = .error e)

theorem encodeChar_pos (c : Nat) : 0 < (utf8EncodeChar c).length := List.length_pos_iff.2 (utf8EncodeChar_ne c)
theorem cut_stop {c k : Nat} (hc : c ≤ maxUnicode) (hs : isSurrogate c = false) (hk : k < (utf8EncodeChar c).length) : utf8Step ((utf8EncodeChar c).take k) = .stop := by
  rcases step_app ((utf8EncodeChar c).take k) ((utf8EncodeChar c).drop k) with h | h
  · exact h
  · rw [List.take_append_drop] at h
    have h2 := utf8Step_char c [] hc hs
    rw [List.append_nil] at h2
    rw [h2] at h
    have := step_char_len h.symm
    simp only [List.length_take] at this
    omega
theorem begun_zero : ∀ t, begun t 0 = 0
  | [] => rfl
  | _ :: _ => by simp [begun]
theorem decode_cut (input : Bytes) : ∀ (t : T), Scalars t → ∀ k fuel pos (out : Str), k < fuel → input.length = pos + ((t.flatMap utf8EncodeChar).take k).length → ∃ s n, utf8DecodeLoop input .replace false fuel pos ((t.flatMap utf8EncodeChar).take k) out = .ok (s, n) ∧
    s.length = out.length + begun t k
  | [], _, k, fuel + 1, pos, out, _, _ => ⟨out, pos, by simp [utf8DecodeLoop], by simp [begun]⟩
  | c :: t, ht, k, fuel + 1, pos, out, hf, hi => by
    have hc := ht c List.mem_cons_self
    have hp := encodeChar_pos c
    unfold begun
    by_cases h0 : k = 0
    · subst h0; exact ⟨out, pos, by simp [utf8DecodeLoop], by simp⟩
    · rw [if_neg h0, List.flatMap_cons, List.take_append]
      by_cases hk : k < (utf8EncodeChar c).length
      · have e : k - (utf8EncodeChar c).length = 0 := by omega
        rw [List.flatMap_cons, List.take_append, e, List.take_zero, List.append_nil] at hi
        rw [e, List.take_zero, List.append_nil, begun_zero]
        have hs := cut_stop hc.1 hc.2 hk
        have hne : (utf8EncodeChar c).take k ≠ [] := by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
        obtain ⟨b, r, hb⟩ := List.exists_cons_of_ne_nil hne
        rw [hb] at hs hi ⊢
        have hd : (b :: r).drop (input.length - pos) = [] := List.drop_eq_nil_of_le (by omega)
        simp only [utf8DecodeLoop, hs, Bool.false_eq_true, if_false, hd]
        cases fuel with
        | zero => omega
        | succ fuel => exact ⟨_, _, rfl, by simp⟩
      · rw [List.flatMap_cons, List.take_append, List.take_of_length_le (by omega), List.length_append] at hi
        rw [List.take_of_length_le (by omega)]
        obtain ⟨b, r, hb⟩ := List.exists_cons_of_ne_nil (utf8EncodeChar_ne c)
        have hs := utf8Step_char c ((t.flatMap utf8EncodeChar).take (k - (utf8EncodeChar c).length)) hc.1 hc.2
        obtain ⟨s, n, h1, h2⟩ := decode_cut input t (fun x hx => ht x (List.mem_cons_of_mem _ hx)) (k - (utf8EncodeChar c).length) fuel (pos + (utf8EncodeChar c).length) (out ++ [c]) (by omega) (by omega)
        refine ⟨s, n, ?_, by rw [h2]; simp only [List.length_append, List.length_singleton]; omega⟩
        have hl : ∀ q, utf8DecodeLoop input .replace false (fuel + 1) pos (utf8EncodeChar c ++ q) out = match utf8Step (utf8EncodeChar c ++ q) with
            | .char c n => utf8DecodeLoop input .replace false fuel (pos + n) ((utf8EncodeChar c ++ q).drop n) (out ++ [c])
            | _ => utf8DecodeLoop input .replace false (fuel + 1) pos (utf8EncodeChar c ++ q) out := fun q => by
          rw [utf8Step_char c q hc.1 hc.2]
          dsimp only
          have := utf8Step_char c q hc.1 hc.2
          rw [hb] at this ⊢
          rw [List.cons_append] at this ⊢
          simp only [utf8DecodeLoop, this]
        rw [hl, hs]
        dsimp only
        rw [List.drop_left']
        · exact h1
        · rfl
theorem encode_bad : ∀ (input t : T) (fuel pos : Nat) (out : List Nat), t.length < fuel → (∃ c ∈ t, isSurrogate c = true) → ∃ e, utf8EncodeLoop input .strict fuel pos t out = .error e
  | _, [], _, _, _, _, ⟨_, h, _⟩ => by cases h
  | input, c :: t, fuel + 1, pos, out, hf, h => by
    unfold utf8EncodeLoop
    by_cases hc : isSurrogate c = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, if_false]; exact ⟨_, rfl⟩
    · have hc' : isSurrogate c = false := Bool.eq_false_iff.2 hc
      simp only [hc', Bool.not_false, if_true]
      obtain ⟨x, hx, hs⟩ := h
      refine encode_bad input t fuel _ _ (by simpa using hf) ⟨x, ?_, hs⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hs hc
      · exact hx
theorem byteLaw_proven : ByteSpec byteOffset := fun t => by
  constructor
  · intro ht
    have he := (utf8RoundTrip_proven t ht).1
    have cut : ∀ k, ∃ s, utf8Decode ((t.flatMap utf8EncodeChar).take k) .replace = .ok s ∧ s.length = begun t (min k (t.flatMap utf8EncodeChar).length) := fun k => by
      have h := decode_cut ((t.flatMap utf8EncodeChar).take k) t ht (min k (t.flatMap utf8EncodeChar).length) (((t.flatMap utf8EncodeChar).take k).length + 1) 0 [] (by rw [List.length_take]; omega)
        (by simp only [List.length_take]; omega)
      obtain ⟨s, n, h1, h2⟩ := h
      have e : (t.flatMap utf8EncodeChar).take (min k (t.flatMap utf8EncodeChar).length) = (t.flatMap utf8EncodeChar).take k := by
        by_cases hk : k ≤ (t.flatMap utf8EncodeChar).length
        · rw [Nat.min_eq_left hk]
        · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]
      rw [e] at h1
      exact ⟨s, by unfold utf8Decode; rw [h1]; rfl, by simpa using h2⟩
    have full : ∀ k, begun t (min k (t.flatMap utf8EncodeChar).length) = begun t k := fun k => by
      clear cut he ht
      induction t generalizing k with
      | nil => rfl
      | cons c t ih =>
        have := encodeChar_pos c
        simp only [begun, List.flatMap_cons, List.length_append]
        by_cases h0 : k = 0
        · simp [h0]
        · rw [if_neg h0, if_neg (by omega), ← ih (k - (utf8EncodeChar c).length)]
          congr 2
          omega
    have all : begun t (t.flatMap utf8EncodeChar).length = t.length := by
      clear cut he ht full
      induction t with
      | nil => rfl
      | cons c t ih =>
        have := encodeChar_pos c
        simp only [begun, List.flatMap_cons, List.length_append, List.length_cons]
        rw [if_neg (by omega), Nat.add_sub_cancel_left, ih, Nat.add_comm]
    constructor
    · obtain ⟨s, h1, h2⟩ := cut (t.flatMap utf8EncodeChar).length
      rw [List.take_length] at h1
      unfold byteOffset
      simp only [he, h1, bind, Except.bind, pure, Except.pure]
      rw [h2, full, all]
    · intro i
      unfold byteOffset before
      by_cases hi : 0 ≤ i
      · obtain ⟨s, h1, h2⟩ := cut i.toNat
        simp only [he, hi, if_true, h1, bind, Except.bind, pure, Except.pure]
        rw [h2, full]
      · obtain ⟨s, h1, h2⟩ := cut ((t.flatMap utf8EncodeChar).length - (-i).toNat)
        simp only [he, hi, if_false, h1, bind, Except.bind, pure, Except.pure]
        rw [h2, full]
  · intro h i
    obtain ⟨e, he⟩ := encode_bad t t (t.length + 1) 0 [] (by omega) h
    exact ⟨e, by unfold byteOffset utf8Encode; rw [he]; rfl⟩

/-- The text without the escape sequences. -/
def bare (t : T) : T :=
  match h : escAt t with
  | some r => bare r
  | none => match t with
    | [] => []
    | c :: r => c :: bare r
termination_by t.length
decreasing_by
  · exact escAt_lt h
  · simp
/-- The columns of a character: two for Ctrl-Z, which is shown as `^Z`, one for another ASCII character, none for a combining one or a format character other than the soft
hyphen, one for the narrow and ambiguous ones, two for the rest. -/
def columns (u : Uni) (c : Nat) : Nat := if c = 0x1a then 2 else strWidth u c
/-- The width of a text is the sum of the columns of its characters, where an escape sequence has none. -/
def WidthLaw (f : Uni → T → Option Int → Int) : Prop := ∀ (u : Uni) (t : T), f u t none = ((bare t).map (columns u)).sum ∧ ∀ i, f u t (some i) = ((bare (before t i)).map (columns u)).sum

theorem ascii_sum (u : Uni) : ∀ t : T, (∀ c ∈ t, c < 128) → 26 ∉ t → (t.map (strWidth u)).sum = t.length ∧ t.count 0x1a = 0
  | [], _, _ => ⟨rfl, rfl⟩
  | c :: t, h, h' => by
    have := ascii_sum u t (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun hx => h' (List.mem_cons_of_mem _ hx))
    have hc := h c List.mem_cons_self
    have hc' : c ≠ 26 := fun e => h' (e ▸ List.mem_cons_self)
    constructor
    · rw [List.map_cons, List.sum_cons, this.1, List.length_cons, strWidth, if_pos hc]; omega
    · rw [List.count_cons, this.2]; simp [hc']
theorem escTail_split : ∀ t r, escTail t = some r → ∃ p, t = p ++ r ∧ (∀ c ∈ p, c < 128) ∧ 26 ∉ p
  | [], _, h => by cases h
  | c :: t, r, h => by
    unfold escTail at h
    split at h
    · obtain ⟨p, h1, h2, h3⟩ := escTail_split t r h
      exact ⟨c :: p, by rw [h1]; rfl, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; omega; exact h2 x hx, fun hx => by rcases List.mem_cons.1 hx with e | hx; omega; exact h3 hx⟩
    · split at h
      · cases h; exact ⟨[c], rfl, fun x hx => by rw [List.mem_singleton.1 hx]; omega, fun hx => by have := List.mem_singleton.1 hx; omega⟩
      · cases h
theorem escAt_split {t r : T} (h : escAt t = some r) : ∃ p, t = p ++ r ∧ (∀ c ∈ p, c < 128) ∧ 26 ∉ p := by
  unfold escAt at h
  split at h
  · obtain ⟨p, h1, h2, h3⟩ := escTail_split _ _ h
    exact ⟨27 :: 91 :: p, by rw [h1]; rfl, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; omega; rcases List.mem_cons.1 hx with rfl | hx; omega; exact h2 x hx,
      fun hx => by rcases List.mem_cons.1 hx with e | hx; omega; rcases List.mem_cons.1 hx with e | hx; omega; exact h3 hx⟩
  · cases h
theorem whole_bare (u : Uni) (t : T) : (t.map (strWidth u)).sum + t.count 0x1a = ((bare t).map (columns u)).sum + (escapes t).sum := by
  rw [bare, escapes]
  split
  · next r h =>
    have ih := whole_bare u r
    obtain ⟨p, h1, h2, h3⟩ := escAt_split h
    obtain ⟨h4, h5⟩ := ascii_sum u p h2 h3
    rw [List.sum_cons]
    have hl : t.length - r.length = p.length := by rw [h1, List.length_append]; omega
    rw [hl, h1, List.map_append, List.sum_append, List.count_append, h4, h5]; omega
  · cases t with
    | nil => rfl
    | cons c r =>
      have ih := whole_bare u r
      dsimp only
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.count_cons, columns]
      by_cases hc : c = 0x1a
      · subst hc; have : strWidth u 26 = 1 := by simp [strWidth]
        rw [this]; simp only [beq_self_eq_true, if_true]; omega
      · simp only [hc, beq_iff_eq, if_false]; omega
termination_by t.length
decreasing_by
  · exact escAt_lt (by assumption)
  · simp
theorem wlen_bare (u : Uni) (t : T) : wlen u t = ((bare t).map (columns u)).sum := by
  have w : wlen.whole u t = ((bare t).map (columns u)).sum := by have := whole_bare u t; unfold wlen.whole; omega
  unfold wlen
  split
  · next c =>
    split
    · next hc =>
      have e : escAt [c] = none := by unfold escAt; split <;> simp_all
      rw [bare]; split
      · next h => rw [e] at h; cases h
      · simp [bare, escAt, columns, hc]
    · exact w
  · exact w
theorem widthLaw_proven : WidthLaw displayWidth := fun u t => ⟨wlen_bare u t, fun i => wlen_bare u _⟩

/-- Each caret goes to the character whose column it is in: the texts put together are the line, and those of the carets are the carets for all columns of the line. A line of ASCII
characters without a Ctrl-Z has one caret for each character. -/
def ZipLaw (f : Uni → T → List T → List (T × T)) : Prop := ∀ (u : Uni) (line : T) (carets : List T), (u.graphemes line).flatten = line →
  ((f u line carets).map (·.1)).flatten = line ∧
  (((∀ c ∈ line, c < 128) ∧ 0x1a ∉ line) → f u line carets = (List.range line.length).map fun i => ((line.drop i).take 1, carets[i]?.getD [])) ∧
  (¬((∀ c ∈ line, c < 128) ∧ 0x1a ∉ line) → (f u line carets).map (·.1) = u.graphemes line ∧
    ∀ i, i < (u.graphemes line).length → ((f u line carets).map (·.2))[i]? = some (((carets.drop (((u.graphemes line).take i).map fun g => (displayWidth u g none).toNat).sum).take
      (displayWidth u ((u.graphemes line).getD i []) none).toNat).flatten))
theorem zipAscii_eq : ∀ (l : T) (x : List T), zipAscii l x = (List.range l.length).map fun i => ((l.drop i).take 1, x[i]?.getD [])
  | [], _ => rfl
  | c :: r, [] => by rw [zipAscii, zipAscii_eq r, List.length_cons, List.range_succ_eq_map]; simp [Function.comp_def]
  | c :: r, x :: xs => by rw [zipAscii, zipAscii_eq r, List.length_cons, List.range_succ_eq_map]; simp [Function.comp_def]
theorem zipAscii_fst : ∀ (l : T) (x : List T), ((zipAscii l x).map (·.1)).flatten = l
  | [], _ => rfl
  | c :: r, [] => by simp [zipAscii, zipAscii_fst r]
  | c :: r, x :: xs => by simp [zipAscii, zipAscii_fst r]
theorem zipWide_fst (u : Uni) : ∀ (l x : List T), (zipWide u l x).map (·.1) = l
  | [], _ => rfl
  | g :: r, xs => by simp [zipWide, zipWide_fst u r]
theorem zipWide_snd (u : Uni) : ∀ (l x : List T) i, i < l.length → ((zipWide u l x).map (·.2))[i]? = some (((x.drop ((l.take i).map fun g => (displayWidth u g none).toNat).sum).take
      (displayWidth u (l.getD i []) none).toNat).flatten)
  | g :: r, xs, 0, _ => by simp [zipWide]
  | g :: r, xs, i + 1, h => by
    have := zipWide_snd u r (xs.drop (displayWidth u g none).toNat) i (by simpa using h)
    simp only [zipWide, List.map_cons, List.getElem?_cons_succ, this, List.take_succ_cons, List.sum_cons, List.drop_drop, List.getD_cons_succ]
theorem zipLaw_proven : ZipLaw zipWidth := fun u line carets hg => by
  unfold zipWidth
  by_cases h : (∀ c ∈ line, c < 128) ∧ 0x1a ∉ line
  · rw [if_pos h]; exact ⟨zipAscii_fst _ _, fun _ => zipAscii_eq _ _, fun h' => absurd h h'⟩
  · rw [if_neg h]; exact ⟨by rw [zipWide_fst, hg], fun h' => absurd h' h, fun _ => ⟨zipWide_fst _ _ _, zipWide_snd _ _ _⟩⟩

/-! ### Wrong functions -/

def u0 : Uni := { combining := fun c => c == 0x301, category := fun c => if c = 0x200d ∨ c = 0xad then "Cf" else "Lo", width := fun c => if c = 0x4e00 then "W" else "N", graphemes := fun t => t.map fun c => [c] }
/-- The offset itself; the characters that end before it; no error for a surrogate. -/
theorem byteOffset_wrong : ¬ByteSpec (fun t i => .ok (match i with | none => t.length | some i => i.toNat)) ∧
    ¬ByteSpec (fun t i => match i with | none => byteOffset t none | some i => byteOffset t (some (i - 1))) ∧ ¬ByteSpec (fun t i => .ok ((byteOffset t i).toOption.getD 0)) :=
  ⟨fun h => absurd (((h [233]).1 (by unfold Scalars; decide)).2 2) (by decide), fun h => absurd ((((h [97]).1 (by unfold Scalars; decide)).2 1).symm.trans (((byteLaw_proven [97]).1 (by unfold Scalars; decide)).2 0)) (by decide),
    fun h => by obtain ⟨e, he⟩ := (h [0xd800]).2 (by decide) none; cases he⟩
/-- `_str_width` as a table. -/
def StrWidthSpec (f : Uni → Nat → Nat) : Prop := ∀ u c, (c < 128 → f u c = 1) ∧ (128 ≤ c → (u.combining c = true ∨ (u.category c = "Cf" ∧ c ≠ 0xad) → f u c = 0) ∧
  (u.combining c = false → (u.category c ≠ "Cf" ∨ c = 0xad) → (u.width c = "N" ∨ u.width c = "Na" ∨ u.width c = "H" ∨ u.width c = "A" → f u c = 1) ∧
    (u.width c ≠ "N" → u.width c ≠ "Na" → u.width c ≠ "H" → u.width c ≠ "A" → f u c = 2)))
theorem strWidth_spec : StrWidthSpec strWidth := fun u c => by
  refine ⟨fun h => by simp [strWidth, h], fun h => ⟨fun h1 => ?_, fun h1 h2 => ⟨fun h3 => ?_, fun a b c' d => ?_⟩⟩⟩
  · rcases h1 with h1 | h1 <;> simp [strWidth, Nat.not_lt.2 h, h1]
  · have : ¬(u.category c = "Cf" ∧ c ≠ 0xad) := by rcases h2 with h2 | h2 <;> simp [h2]
    simp only [strWidth, Nat.not_lt.2 h, h1, this, if_false, Bool.false_eq_true]
    rcases h3 with h3 | h3 | h3 | h3 <;> simp [h3]
  · have : ¬(u.category c = "Cf" ∧ c ≠ 0xad) := by rcases h2 with h2 | h2 <;> simp [h2]
    simp only [strWidth, Nat.not_lt.2 h, h1, this, if_false, Bool.false_eq_true]
    simp [a, b, c', d]
/-- Always one; none for a soft hyphen; one for a wide character. -/
theorem strWidth_wrong : ¬StrWidthSpec (fun _ _ => 1) ∧ ¬StrWidthSpec (fun u c => if c = 0xad then 0 else strWidth u c) ∧ ¬StrWidthSpec (fun u c => min 1 (strWidth u c)) :=
  ⟨fun h => absurd (((h u0 0x301).2 (by decide)).1 (.inl rfl)) (by decide), fun h => absurd ((((h u0 0xad).2 (by decide)).2 rfl (.inr rfl)).1 (.inl rfl)) (by decide),
    fun h => absurd ((((h u0 0x4e00).2 (by decide)).2 rfl (.inl (by decide))).2 (by decide) (by decide) (by decide) (by decide)) (by decide)⟩
def WlenSpec (f : Uni → T → Int) : Prop := ∀ u t, f u t = ((bare t).map (columns u)).sum
/-- The number of characters; the escape sequences counted; one column for Ctrl-Z. -/
theorem wlen_wrong : ¬WlenSpec (fun _ t => t.length) ∧ ¬WlenSpec (fun u t => ((t.map (columns u)).sum : Nat)) ∧ ¬WlenSpec (fun u t => wlen u t - (t.count 0x1a : Nat)) :=
  ⟨fun h => absurd ((h u0 [0x4e00]).trans (wlen_bare u0 [0x4e00]).symm) (by decide +kernel), fun h => absurd ((h u0 [27, 91, 109]).trans (wlen_bare u0 [27, 91, 109]).symm) (by decide +kernel),
    fun h => absurd ((h u0 [26]).trans (wlen_bare u0 [26]).symm) (by decide +kernel)⟩
/-- The offset not used; the offset as the width; the rest of the line. -/
theorem displayWidth_wrong : ¬WidthLaw (fun u t _ => wlen u t) ∧ ¬WidthLaw (fun u t i => match i with | none => wlen u t | some i => i) ∧ ¬WidthLaw (fun u t i => match i with | none => wlen u t | some i => wlen u (t.drop i.toNat)) :=
  ⟨fun h => absurd (((h u0 [97]).2 0).trans ((widthLaw_proven u0 [97]).2 0).symm) (by decide +kernel), fun h => absurd (((h u0 [0x4e00]).2 1).trans ((widthLaw_proven u0 [0x4e00]).2 1).symm) (by decide +kernel),
    fun h => absurd (((h u0 [97]).2 0).trans ((widthLaw_proven u0 [97]).2 0).symm) (by decide +kernel)⟩
/-- One caret for each character; the carets that are left over; no carets. -/
theorem zipWidth_wrong : ¬ZipLaw (fun _ l x => zipAscii l x) ∧ ¬ZipLaw (fun u l x => zipWidth u l x ++ [([], x.flatten)]) ∧ ¬ZipLaw (fun u l _ => zipWidth u l []) :=
  ⟨fun h => absurd (((h u0 [0x4e00] [[94], [94]] rfl).2.2 (by decide)).2 0 (by decide)) (by decide +kernel), fun h => absurd ((h u0 [97] [] rfl).2.1 (by decide)) (by decide +kernel),
    fun h => absurd ((h u0 [97] [[94]] rfl).2.1 (by decide)) (by decide +kernel)⟩
end PyLean.TextLibs.Tb
