import PyLean.TextLibs.EmailEw2
import PyLean.TextLibs.EmailFoldEw

/-! Reading a folded text again: what `get_unstructured` (Lib/email/_header_value_parser.py:1129-1194) makes of words, blanks and the encoded words that `_ew.encode` writes, one behind the other. Used by Em/FoldText.lean -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Fr

open PyLean.UnicodeObj PyLean.TextLibs.Email

/-- A word of a text: at least one character, no blank or tab in it, no other white space in front (`str.isspace`: `get_fws` would take it to the blanks), no `=?`, no CR or LF, and no lone surrogate -/
def Word (w : Str) : Prop :=
  w ≠ [] ∧ (∀ c ∈ w, isWsp c = false) ∧ headIs isSpace w = false ∧ ¬ Occurs w [61, 63] ∧ ∀ c ∈ w, c ≠ 10 ∧ c ≠ 13 ∧ isSurr c = false ∧ c < 0x110000
/-- What is between two words: blanks and tabs, at least one -/
def Blank (b : Str) : Prop := b ≠ [] ∧ ∀ c ∈ b, isWsp c = true
/-- `E` is `_ew.encode(x)` with utf-8, and `_ew.decode` reads it back -/
def Enc (cfg : Cfg) (x E : Str) : Prop := ewEncode (S "utf-8") x = .ok E ∧ (∀ c ∈ x, c < 0x110000 ∧ isSurr c = false) ∧ ∃ cs l ds, cfg.dec E = .ok x cs l ds

theorem bytes_all (p : Nat → Bool) (h : (List.range 256).all p = true) : ∀ b < 256, p b = true := fun b hb => List.all_eq_true.mp h b (List.mem_range.mpr hb)
theorem q_ok : ∀ b < 256, ((qByte b).all fun c => c != 63 && decide (33 ≤ c) && decide (c < 127)) = true := bytes_all _ (by decide +kernel)
def hx2 : Str → Bool | 61 :: a :: b :: _ => isHexDigit a && isHexDigit b | 61 :: _ => false | _ => true
theorem q_start : ∀ b < 256, hx2 (qByte b) = true := bytes_all _ (by decide +kernel)
theorem q_ne : ∀ b < 256, (qByte b).isEmpty = false := by intro b hb; simpa using bytes_all (fun b => !(qByte b).isEmpty) (by decide +kernel) b hb
theorem b64Char_ok (v : Nat) : b64Char v ≠ 63 ∧ b64Char v ≠ 61 ∧ 33 ≤ b64Char v ∧ b64Char v < 127 := by
  unfold b64Char; simp only [beq_iff_eq]; repeat' split
  all_goals omega
theorem b64_ok : ∀ bs : List Nat, ∀ c ∈ b64 bs, c ≠ 63 ∧ 33 ≤ c ∧ c < 127
  | [], c, h => by simp [b64] at h
  | [a], c, h => by
    simp only [b64, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | (have := b64Char_ok (a / 4); omega) | (have := b64Char_ok (a % 4 * 16); omega) | omega
  | [a, b], c, h => by
    simp only [b64, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | (have := b64Char_ok (a / 4); omega) | (have := b64Char_ok (a % 4 * 16 + b / 16); omega) | (have := b64Char_ok (b % 16 * 4); omega) | omega
  | a :: b :: d :: r, c, h => by
    simp only [b64, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl | rfl | rfl) | h
    · have := b64Char_ok (a / 4); omega
    · have := b64Char_ok (a % 4 * 16 + b / 16); omega
    · have := b64Char_ok (b % 16 * 4 + d / 64); omega
    · have := b64Char_ok (d % 64); omega
    · exact b64_ok r c h
theorem b64_head : ∀ bs : List Nat, (b64 bs).head? ≠ some 61
  | [] => by simp [b64]
  | [a] => by simp [b64, (b64Char_ok (a / 4)).2.1]
  | [a, b] => by simp [b64, (b64Char_ok (a / 4)).2.1]
  | a :: b :: d :: r => by simp [b64, (b64Char_ok (a / 4)).2.1]
theorem utf8Of_lt (c : Nat) (h : c < 0x110000) : ∀ b ∈ utf8Of c, b < 256 := by
  intro b hb; unfold utf8Of at hb
  repeat' split at hb
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  all_goals omega
theorem encodeQ_start (bs : List Nat) (h : ∀ b ∈ bs, b < 256) : TxtStart (encodeQ bs) := by
  cases bs with
  | nil => exact .inl (by simp [encodeQ])
  | cons b r =>
    have a := q_start b (h b (.head _)); have ne := q_ne b (h b (.head _))
    unfold encodeQ; rw [List.flatMap_cons]
    match e : qByte b with
    | [] => simp [e] at ne
    | 61 :: x :: y :: z => rw [e] at a; simp [hx2] at a; exact .inr ⟨x, y, z ++ r.flatMap qByte, by simp, a.1, a.2⟩
    | [61] => rw [e] at a; simp [hx2] at a
    | [61, _] => rw [e] at a; simp [hx2] at a
    | c :: z =>
      by_cases hc : c = 61
      · subst hc; match z, e with
        | [], e => rw [e] at a; simp [hx2] at a
        | [_], e => rw [e] at a; simp [hx2] at a
        | x :: y :: z, e => rw [e] at a; simp [hx2] at a; exact .inr ⟨x, y, z ++ r.flatMap qByte, by simp, a.1, a.2⟩
      · exact .inl (by simp [hc])
/-- The form of what `_ew.encode` writes: `=?utf-8?q?...?=` or `=?utf-8?b?...?=`, of printable ASCII characters without a blank, and no `?` in the text -/
theorem enc_word {x E : Str} (h : ewEncode (S "utf-8") x = .ok E) (hx : ∀ c ∈ x, c < 0x110000 ∧ isSurr c = false) :
    ∃ e txt, E = ewWord (S "utf-8") e txt ∧ mem "qQbB" e = true ∧ 63 ∉ txt ∧ TxtStart txt ∧ ∀ c ∈ E, 33 ≤ c ∧ c < 127 := by
  have hs : x.all (fun c => !isSurr c) = true := by rw [List.all_eq_true]; intro c hc; simp [(hx c hc).2]
  simp only [ewEncode, encodeUtf8, encodeUtf8_go_ok _ x x (x.length + 1) 0 (by omega) hs, bind, Except.bind, pure, Except.pure] at h
  have hb : ∀ b ∈ x.flatMap utf8Of, b < 256 := by
    intro b hb; rw [List.mem_flatMap] at hb; obtain ⟨c, hc, hb⟩ := hb; exact utf8Of_lt c (hx c hc).1 b hb
  have q : ∀ c ∈ encodeQ (x.flatMap utf8Of), c ≠ 63 ∧ 33 ≤ c ∧ c < 127 := by
    intro c hc; unfold encodeQ at hc; rw [List.mem_flatMap] at hc; obtain ⟨b, hb', hc⟩ := hc
    have := List.all_eq_true.mp (q_ok b (hb b hb')) c hc
    simp at this; omega
  have b := b64_ok (x.flatMap utf8Of)
  generalize e1 : decide ((lenQ (x.flatMap utf8Of) : Int) - lenB (x.flatMap utf8Of) < 5) = d at h
  have cc : ∀ c ∈ S "utf-8", 33 ≤ c ∧ c < 127 := by decide
  cases d with
  | true =>
    simp only [if_true, Except.ok.injEq] at h
    refine ⟨113, encodeQ (x.flatMap utf8Of), by rw [← h]; simp [ewWord, S], by decide, fun hh => (q _ hh).1 rfl, encodeQ_start _ hb, ?_⟩
    rw [← h]; intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, show S "=?" = [61, 63] from rfl, show S "?=" = [63, 61] from rfl] at hc
    rcases hc with (((((h | h) | h) | h) | h) | h) | h
    all_goals first | (exact cc c h) | (exact (q c h).2) | omega
  | false =>
    simp only [Bool.false_eq_true, if_false, Except.ok.injEq] at h
    refine ⟨98, b64 (x.flatMap utf8Of), by rw [← h]; simp [ewWord, S, encodeB], by decide, fun hh => (b _ hh).1 rfl, .inl (b64_head _), ?_⟩
    rw [← h]; intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, show S "=?" = [61, 63] from rfl, show S "?=" = [63, 61] from rfl, encodeB] at hc
    rcases hc with (((((h | h) | h) | h) | h) | h) | h
    all_goals first | (exact cc c h) | (exact (b c h).2) | omega

/-! ### Steps of the loop -/
def nod (K : List Tok) : Tok := .node .unstructured "unstructured" K [] []
def lastTy (K : List Tok) : Option String := K.getLast?.map Tok.ty
def Next (r : Str) : Prop := r = [] ∨ headIs isWsp r = true
theorem next_blank {b : Str} (h : Blank b) (r : Str) : Next (b ++ r) := by
  obtain ⟨n, a⟩ := h
  cases b with
  | nil => exact absurd rfl n
  | cons c t => exact .inr (a c (.head _))
theorem step_blank (cfg : Cfg) (n : Nat) (K : List Tok) {b r : Str} (hb : Blank b) (hr : headIs isSpace r = false) :
    unstructLoop cfg (n + 1) (b ++ r) (nod K) = unstructLoop cfg n r (nod (K ++ [WT b "fws"])) := by
  obtain ⟨n0, a⟩ := hb
  have al : ∀ c ∈ b, isSpace c = true := fun c hc => isSpace_of_wsp (a c hc)
  have t1 : r.takeWhile isSpace = [] := by cases r <;> simp_all [headIs]
  have t2 : r.dropWhile isSpace = r := by cases r <;> simp_all [headIs]
  have f1 : (getFws (b ++ r)).1 = WT b "fws" := by rw [getFws_fst, takeWhile_append_all r al, t1, List.append_nil]
  have f2 : (getFws (b ++ r)).2 = r := by rw [getFws_snd, dropWhile_append_all r al, t2]
  obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil n0
  rw [List.cons_append] at f1 f2 ⊢
  rw [unstructLoop]
  simp only [a c (.head _), if_true, f1, f2]; rfl
theorem step_word (cfg : Cfg) (n : Nat) (K : List Tok) {w r : Str} (hw : Word w) (hr : Next r) :
    unstructLoop cfg (n + 1) (w ++ r) (nod K) = unstructLoop cfg n r (nod (K ++ [validateXtext (VT w "utext")])) := by
  obtain ⟨n0, a, _, oc, _⟩ := hw
  have ep : ewAttempt cfg (w ++ r) = .ok (none, true) := by
    unfold ewAttempt
    rw [startsWith_word n0 oc (by rcases hr with rfl | h; · simp
                                  · cases r <;> simp_all [headIs]; rintro rfl; revert h; decide)]
    rfl
  have al : ∀ c ∈ w, (!isWsp c) = true := fun c hc => by rw [a c hc]; rfl
  have t1 : r.takeWhile (fun c => !isWsp c) = [] := by rcases hr with rfl | h; · rfl
                                                       · cases r <;> simp_all [headIs]
  have t2 : r.dropWhile (fun c => !isWsp c) = r := by rcases hr with rfl | h; · rfl
                                                      · cases r <;> simp_all [headIs]
  have ws : wspSplit (w ++ r) = (w, r) := by unfold wspSplit; rw [takeWhile_append_all r al, dropWhile_append_all r al, t1, t2, List.append_nil]
  have sp : wordSplit true (w ++ r) = (w, r) := by
    unfold wordSplit; rw [ws]
    have : rfcSearch w = false := by
      cases h : rfcSearch w with
      | false => rfl
      | true => exact absurd (rfcSearch_start h) oc
    simp [this]
  obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil n0
  rw [List.cons_append] at ep sp ⊢
  rw [unstructLoop]
  simp only [a c (.head _), Bool.false_eq_true, if_false, ep, sp]; rfl
theorem step_enc (cfg : Cfg) {x E r : Str} (he : Enc cfg x E) (hr : Next r) :
    ∃ ew, ew.str = x ∧ ew.ty = "encoded-word" ∧ ∀ n K, unstructLoop cfg (n + 1) (E ++ r) (nod K) = unstructLoop cfg n r (ewAppend (nod K) ew) := by
  obtain ⟨h1, h2, cs, l, ds, hd⟩ := he
  obtain ⟨e, txt, rfl, he, nt, ts, _⟩ := enc_word h1 h2
  have he63 : e ≠ 63 := by rintro rfl; revert he; decide
  have he61 : e ≠ 61 := by rintro rfl; revert he; decide
  have hspec := encodedWordSpec_proven.2.2 cfg (S "utf-8") txt r e "utext" (by decide) nt he63 he61 ts
  rw [hd] at hspec
  obtain ⟨ew, g, s, ty, _⟩ := hspec
  refine ⟨ew, s, ty, fun n K => ?_⟩
  have ea : ewAttempt cfg (ewWord (S "utf-8") e txt ++ r) = .ok (some (ew, r), true) := by
    have hst : startsWith (ewWord (S "utf-8") e txt ++ r) (S "=?") = true := by simp [startsWith, ewWord, S]
    simp [ewAttempt, hst, g]; rfl
  have shp : ewWord (S "utf-8") e txt ++ r = 61 :: (63 :: (S "utf-8" ++ [63, e, 63] ++ txt ++ [63, 61] ++ r)) := by simp [ewWord]
  rw [shp] at ea ⊢
  rw [unstructLoop]
  simp only [show isWsp 61 = false from rfl, Bool.false_eq_true, if_false, ea]

/-! ### Texts that are read -/
/-- `v` is read as the text `s`, with an encoded word (`e`) or a word at the end, whatever blank comes next -/
def Reads (cfg : Cfg) (v s : Str) (e : Bool) : Prop := ∀ r, Next r → ∃ K c, strs K = s ∧ lastTy K = some (if e = true then "encoded-word" else "utext") ∧ c ≤ v.length ∧
  ∀ n, unstructLoop cfg (n + c) (v ++ r) (nod []) = unstructLoop cfg n r (nod K)
theorem reads_done {cfg : Cfg} {v s : Str} {e : Bool} (h : Reads cfg v s e) (n : Nat) (hn : v.length < n) : ∃ u, getUnstructured cfg n v = .ok u ∧ u.str = s := by
  obtain ⟨K, c, a, _, le, st⟩ := h [] (.inl rfl)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + c := ⟨n - c - 1, by omega⟩
  refine ⟨nod K, ?_, a⟩
  have := st (m + 1)
  rw [List.append_nil] at this
  show unstructLoop cfg _ v (nod []) = _
  rw [this]; rfl
theorem xt_str (w : Str) : (validateXtext (VT w "utext")).str = w ∧ (validateXtext (VT w "utext")).ty = "utext" := by
  obtain ⟨d, h⟩ := validateXtext_term .val w "utext" []
  unfold VT; rw [h]; exact ⟨rfl, rfl⟩
theorem word_head {w : Str} (hw : Word w) (r : Str) : headIs isSpace (w ++ r) = false := by
  have := hw.2.2.1; have n := hw.1
  cases w with
  | nil => exact absurd rfl n
  | cons c t => exact this
theorem enc_head {cfg : Cfg} {x E : Str} (he : Enc cfg x E) (r : Str) : headIs isSpace (E ++ r) = false := by
  obtain ⟨e, txt, rfl, _⟩ := enc_word he.1 he.2.1; exact (show isSpace 61 = false by decide)
theorem reads_word0 (cfg : Cfg) {w : Str} (hw : Word w) : Reads cfg w w false := fun r hr =>
  ⟨[validateXtext (VT w "utext")], 1, by simp [strs, xt_str], by simp [lastTy, xt_str], List.length_pos_iff.mpr hw.1, fun n => step_word cfg n [] hw hr⟩
theorem enc_len {cfg : Cfg} {x E : Str} (he : Enc cfg x E) : 1 ≤ E.length := by
  obtain ⟨e, txt, rfl, _⟩ := enc_word he.1 he.2.1; simp [ewWord]
theorem reads_enc0 (cfg : Cfg) {x E : Str} (he : Enc cfg x E) : Reads cfg E x true := fun r hr => by
  obtain ⟨ew, s, t, st⟩ := step_enc cfg he hr
  exact ⟨[ew], 1, by simp [strs, s], by simp [lastTy, t], enc_len he, fun n => by rw [st]; unfold nod; rw [ewAppend_first]⟩
theorem last_split {K : List Tok} {t : String} (h : lastTy K = some t) : ∃ K0 y, K = K0 ++ [y] ∧ y.ty = t := by
  rcases List.eq_nil_or_concat K with rfl | ⟨K0, y, rfl⟩
  · simp [lastTy] at h
  · exact ⟨K0, y, by simp, by simpa [lastTy] using h⟩
theorem reads_word {cfg : Cfg} {v s b w : Str} {e : Bool} (h : Reads cfg v s e) (hb : Blank b) (hw : Word w) : Reads cfg (v ++ b ++ w) (s ++ b ++ w) false := fun r hr => by
  obtain ⟨K, c, a, _, le, st⟩ := h (b ++ (w ++ r)) (next_blank hb _)
  have hl := List.length_pos_iff.mpr hw.1; have hl' := List.length_pos_iff.mpr hb.1
  refine ⟨K ++ [WT b "fws"] ++ [validateXtext (VT w "utext")], c + 2, ?_, by simp [lastTy, xt_str], by simp only [List.length_append]; omega, fun n => ?_⟩
  · rw [strs_append, strs_append, a]; simp [strs, xt_str, WT, Tok.str]
  · rw [show v ++ b ++ w ++ r = v ++ (b ++ (w ++ r)) by simp, show n + (c + 2) = n + 1 + 1 + c by omega, st, step_blank cfg _ K hb (word_head hw r), step_word cfg _ _ hw hr]
theorem append_plain (K0 : List Tok) (y f ew : Tok) (hf : f.ty = "fws") (hy : y.ty ≠ "encoded-word") : ewAppend (nod (K0 ++ [y] ++ [f])) ew = nod (K0 ++ [y] ++ [f] ++ [ew]) := by
  have hlast : (K0 ++ [y] ++ [f]).getLast? = some f := by simp
  have hd : (K0 ++ [y] ++ [f]).getD ((K0 ++ [y] ++ [f]).length - 2) default = y := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  unfold nod
  simp only [ewAppend, Tok.kids, hlast, hf, bne_self_eq_false, Bool.false_eq_true, if_false, hd, beq_eq_false_iff_ne.mpr hy, Bool.and_false]
  simp [Tok.push]
theorem reads_enc {cfg : Cfg} {v s b x E : Str} (h : Reads cfg v s false) (hb : Blank b) (he : Enc cfg x E) : Reads cfg (v ++ b ++ E) (s ++ b ++ x) true := fun r hr => by
  obtain ⟨K, c, a, l, le, st⟩ := h (b ++ (E ++ r)) (next_blank hb _)
  obtain ⟨ew, q, t, sw⟩ := step_enc cfg he hr
  obtain ⟨K0, y, rfl, ty⟩ := last_split l
  have hl := enc_len he; have hl' := List.length_pos_iff.mpr hb.1
  refine ⟨K0 ++ [y] ++ [WT b "fws"] ++ [ew], c + 2, ?_, by simp [lastTy, t], by simp only [List.length_append]; omega, fun n => ?_⟩
  · rw [strs_append, strs_append, a]; simp [strs, q, WT, Tok.str]
  · rw [show v ++ b ++ E ++ r = v ++ (b ++ (E ++ r)) by simp, show n + (c + 2) = n + 1 + 1 + c by omega, st, step_blank cfg _ _ hb (enc_head he r), sw, append_plain K0 y _ ew rfl (by rw [ty]; decide)]
/-- The blanks between two encoded words are left out -/
theorem reads_enc2 {cfg : Cfg} {v s b x E : Str} (h : Reads cfg v s true) (hb : Blank b) (he : Enc cfg x E) : Reads cfg (v ++ b ++ E) (s ++ x) true := fun r hr => by
  obtain ⟨K, c, a, l, le, st⟩ := h (b ++ (E ++ r)) (next_blank hb _)
  obtain ⟨ew, q, t, sw⟩ := step_enc cfg he hr
  obtain ⟨K0, y, rfl, ty⟩ := last_split l
  have hl := enc_len he; have hl' := List.length_pos_iff.mpr hb.1
  refine ⟨K0 ++ [y, ewws (WT b "fws"), ew], c + 2, ?_, by simp [lastTy, t], by simp only [List.length_append]; omega, fun n => ?_⟩
  · rw [← a, strs_append, strs_append]; simp [strs, q, ewws, Tok.str]
  · rw [show v ++ b ++ E ++ r = v ++ (b ++ (E ++ r)) by simp, show n + (c + 2) = n + 1 + 1 + c by omega, st, step_blank cfg _ _ hb (enc_head he r), sw, show K0 ++ [y] ++ [WT b "fws"] = K0 ++ [y, WT b "fws"] by simp]
    unfold nod; rw [ewAppend_after K0 y _ ew ty rfl]
end PyLean.TextLibs.Email.Fr
