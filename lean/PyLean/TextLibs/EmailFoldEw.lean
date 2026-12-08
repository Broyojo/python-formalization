import PyLean.TextLibs.EmailFoldSpec

/-!
`_fold_as_ew` (Lib/email/_header_value_parser.py:3065-3141, CPython 3.15.2) over all inputs.

Its docstring (:3066-3074): "If there is already an encoded word in the last line of lines
(indicated by a non-None value for last_ew) and ew_combine_allowed is true, decode the existing
ew, combine it with to_encode, and re-encode. Otherwise, encode to_encode. In either case, split
to_encode as necessary so that the encoded segments fit within maxlen." and "Return the new value
for last_ew, or None if ew_combine_allowed is False."

`Words` and `LoopOut` say what the chunk loop (:3116-3139) writes, without running it: the text
is cut into consecutive pieces, each piece is written as `_ew.encode(piece)`, the first on the
current line (or on a new line when the current one has no room for the chrome), every later one
on a new line `' '`, and each piece is the longest prefix of what is left, of at most
`text_space` characters, whose encoded word fits the room left on its line (the shrink loop,
:3128-3133).
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ## What the chunk loop writes -/

/-- The piece `w` (encoded as `e`) the shrink loop takes from `rest` with `room` columns left
and `space = room - chrome` (:3125-3133): a prefix of `rest` of at most `space` characters whose
encoded word fits, and every longer prefix within `space` has an encoded word that does not fit. -/
def Picks (cs : Str) (space room : Nat) (rest w e : Str) : Prop :=
  w = rest.take w.length ∧ w.length ≤ space ∧ ewEncode cs w = .ok e ∧ e.length ≤ room ∧
  ∀ j, w.length < j → j ≤ space → j ≤ rest.length →
    ∃ e', ewEncode cs (rest.take j) = .ok e' ∧ room < e'.length

/-- `Words cs maxlen chrome room rest es`: the encoded words `es` the loop writes for `rest`, the
first with `room` columns left on its line, each later one on a new line `' '` (so with
`maxlen - 1` columns left). -/
def Words (cs : Str) (maxlen chrome : Nat) : Nat → Str → List Str → Prop
  | _, _, [] => False
  | room, rest, [e] => Picks cs (room - chrome) room rest rest e
  | room, rest, e :: e' :: es => ∃ w, w.length < rest.length ∧ Picks cs (room - chrome) room rest w e ∧
      Words cs maxlen chrome (maxlen - 1) (rest.drop w.length) (e' :: es)

/-- What the `while to_encode:` loop (:3116-3139) does to `lines` for the text `toEnc`, with
`new_last_ew = nle` on entry: nothing for an empty text; otherwise, when the last line has no room
beyond the chrome (`text_space <= 0`, :3119-3123) a new line starts with the blank stolen from
the last line, or `' '`; the encoded words `e :: es` are written, the first after the last line,
each later one on a new line `' '` (:3137-3139); `new_last_ew` is the start of the last of them. -/
def LoopOut (maxlen chrome : Nat) (cs : Str) (lines : List Str) (nle : Nat) (toEnc : Str)
    (out : List Str) (nle' : Nat) : Prop :=
  if toEnc = [] then out = lines ∧ nle' = nle else
  let last := lines.getLast?.getD []
  let full := decide (maxlen ≤ last.length + chrome)
  let start := if full then (steal lines).2 else lines.dropLast
  let l := if full then (if (steal lines).1 = [] then [32] else (steal lines).1) else last
  let n0 := if full then l.length else nle
  ∃ e es, Words cs maxlen chrome (maxlen - l.length) toEnc (e :: es) ∧
    out = start ++ [l ++ e] ++ es.map (fun x => [32] ++ x) ∧ nle' = (if es = [] then n0 else 1)

/-- What `_fold_as_ew` does after its first `if`/`elif` chain, from the lines `ls` and the text
`t` that chain leaves: `t[-1]` raises `IndexError` on an empty text (so `t` is not empty); a
trailing blank is kept out of the encoded words and written after them (:3099-3103); the chrome
check passed (:3112-3114); the chunk loop wrote `LoopOut`; `last_ew` is returned only when
combining is allowed (:3141). -/
def AfterPrelude (maxlen : Nat) (charset : Str) (lastEw : Option Nat) (combine : Bool)
    (ls : List Str) (t : Str) (out : List Str) (r : Option Nat) : Prop :=
  t ≠ [] ∧
  let c := t.getLast?.getD 0
  let body := if isWsp c then t.dropLast else t
  let trail := if isWsp c then [c] else []
  let encAs := if charset = S "us-ascii" then S "utf-8" else charset
  encAs.length + 8 < maxlen ∧
  ∃ out0 nle', LoopOut maxlen (encAs.length + 7) encAs ls (lastEw.getD (ls.getLast?.getD []).length)
      body out0 nle' ∧
    out = out0.dropLast ++ [(out0.getLast?.getD []) ++ trail] ∧ r = (if combine then some nle' else none)

/-! ## The shrink loop -/

theorem take_take_le {α} (l : List α) {i j : Nat} (h : i ≤ j) : (l.take j).take i = l.take i := by
  rw [List.take_take]; congr 1; omega

theorem shrinkWord_spec (cs : Str) (room : Nat) : ∀ (k : Nat) (w w' e : Str),
    shrinkWord cs room k w = .ok (w', e) →
    w' = w.take w'.length ∧ ewEncode cs w' = .ok e ∧ e.length ≤ room ∧
    ∀ j, w'.length < j → j ≤ w.length → ∃ e', ewEncode cs (w.take j) = .ok e' ∧ room < e'.length
  | 0, _, _, _, h => by simp [shrinkWord] at h
  | k + 1, w, w', e, h => by
    unfold shrinkWord at h
    cases hE : ewEncode cs w with
    | error x => simp [hE, bind, Except.bind] at h
    | ok ew =>
      simp only [hE, bind, Except.bind] at h
      by_cases hl : ew.length > room
      · simp only [hl, ↓reduceIte] at h
        obtain ⟨h1, h2, h3, h4⟩ := shrinkWord_spec cs room k w.dropLast w' e h
        have hlen : w'.length ≤ w.length - 1 := by
          have := congrArg List.length h1
          simp only [List.length_take, List.length_dropLast] at this
          omega
        have hdl : ∀ i, i ≤ w.length - 1 → w.dropLast.take i = w.take i := by
          intro i hi
          rw [List.dropLast_eq_take, take_take_le _ hi]
        refine ⟨?_, h2, h3, ?_⟩
        · rw [← hdl _ hlen]; exact h1
        · intro j hj hjw
          by_cases hj' : j ≤ w.length - 1
          · have := h4 j hj (by simp [List.length_dropLast]; omega)
            rwa [hdl _ hj'] at this
          · have : j = w.length := by omega
            subst this
            exact ⟨ew, by simpa using hE, hl⟩
      · simp only [hl, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp, hE, by omega, ?_⟩
        intro j hj hjw
        omega

/-! ## The chunk loop -/

theorem steal_fst_len (lines : List Str) : (steal lines).1.length ≤ 1 := by
  unfold steal
  split
  · split
    · split <;> simp
    · simp
  · simp

theorem steal_snd_ne (lines : List Str) (l : Str) : (steal lines).2 ++ [l] ≠ [] := by simp

/-- The loop when the last line has room beyond the chrome. -/
theorem ewLoop_room (maxlen chrome : Nat) (cs : Str) (hc : chrome + 1 < maxlen) :
    ∀ (fuel : Nat) (toEnc : Str) (lines : List Str) (nle : Nat) (out : List Str) (nle' : Nat),
    toEnc ≠ [] → lines ≠ [] → (lines.getLast?.getD []).length + chrome < maxlen →
    ewLoop maxlen chrome cs fuel toEnc lines nle = .ok (out, nle') →
    ∃ e es, Words cs maxlen chrome (maxlen - (lines.getLast?.getD []).length) toEnc (e :: es) ∧
      out = lines.dropLast ++ [(lines.getLast?.getD []) ++ e] ++ es.map (fun x => [32] ++ x) ∧
      nle' = (if es = [] then nle else 1)
  | 0, _, _, _, _, _, _, _, _, h => by simp [ewLoop] at h
  | f + 1, toEnc, lines, nle, out, nle', hte, hne, hroom, h => by
    obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hte
    generalize hlast : lines.getLast?.getD [] = last at hroom ⊢
    unfold ewLoop at h
    simp only [lastLine_ok hne, hlast, bind, Except.bind] at h
    have hts : ¬ ((maxlen : Int) - (last.length : Int) - (chrome : Int) ≤ 0) := by omega
    simp only [hts, ↓reduceIte] at h
    generalize hw0 : List.take ((maxlen : Int) - (last.length : Int) - (chrome : Int)).toNat (c :: cs') = w0 at h
    have hw0' : List.take (maxlen - last.length - chrome) (c :: cs') = w0 := by
      rw [← hw0]; try (congr 1; omega)
    clear hw0
    split at h
    · cases h
    · rename_i p hsw
      obtain ⟨w, ew⟩ := p
      obtain ⟨s1, s2, s3, s4⟩ := shrinkWord_spec cs _ _ w0 w ew hsw
      have hwlen : w.length ≤ w0.length := by
        have := congrArg List.length s1; simp at this; omega
      have hw0len : w0.length = min (maxlen - last.length - chrome) (cs'.length + 1) := by
        rw [← hw0']; simp
      have hle : w.length ≤ maxlen - last.length - chrome := by omega
      have hpre : w = (c :: cs').take w.length :=
        s1.trans (by rw [← hw0', take_take_le _ hle])
      have hpick : Picks cs (maxlen - last.length - chrome) (maxlen - last.length) (c :: cs') w ew := by
        refine ⟨hpre, hle, s2, ?_, ?_⟩
        · omega
        · intro j hj hjs hjr
          have := s4 j hj (by rw [hw0len]; simp at hjr; omega)
          rw [← hw0', take_take_le _ hjs] at this
          obtain ⟨e', he', hl'⟩ := this
          exact ⟨e', he', by omega⟩
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · rename_i hemp
        simp only [setLast_ok hne] at h
        split at h
        · rename_i hdone
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hweq : w = c :: cs' := by
            rw [hpre]; exact List.take_of_length_le (by simpa using hdone)
          refine ⟨ew, [], ?_, by simp, by simp⟩
          simp only [Words]
          rw [hweq] at hpick; exact hpick
        · rename_i hdone
          have hne' : (c :: cs').drop w.length ≠ [] := by simp at hdone ⊢; omega
          obtain ⟨e2, es2, hW, hout, hn⟩ := ewLoop_room maxlen chrome cs hc f _ _ 1 out nle' hne'
            (by simp) (by simp; omega) h
          refine ⟨ew, e2 :: es2, ?_, ?_, ?_⟩
          · simp only [Words]
            refine ⟨w, by simp at hdone ⊢; omega, hpick, ?_⟩
            simpa using hW
          · rw [hout]; simp
          · simp [hn]

/-- Every run of the loop that returns, from non-empty lines, wrote `LoopOut`. -/
theorem ewLoop_spec (maxlen chrome : Nat) (cs : Str) (hc : chrome + 1 < maxlen) (fuel : Nat)
    (toEnc : Str) (lines : List Str) (nle : Nat) (out : List Str) (nle' : Nat) (hne : lines ≠ [])
    (h : ewLoop maxlen chrome cs fuel toEnc lines nle = .ok (out, nle')) :
    LoopOut maxlen chrome cs lines nle toEnc out nle' := by
  unfold LoopOut
  by_cases hte : toEnc = []
  · subst hte
    cases fuel with
    | zero => simp [ewLoop] at h
    | succ f =>
      simp only [ewLoop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      simp [h.1, h.2]
  · simp only [hte, ↓reduceIte]
    generalize hlast : lines.getLast?.getD [] = last
    by_cases hfull : maxlen ≤ last.length + chrome
    · simp only [hfull, decide_true, ↓reduceIte]
      cases fuel with
      | zero => simp [ewLoop] at h
      | succ f =>
        obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hte
        unfold ewLoop at h
        simp only [lastLine_ok hne, hlast, bind, Except.bind] at h
        have hts : ((maxlen : Int) - (last.length : Int) - (chrome : Int) ≤ 0) := by omega
        simp only [hts, ↓reduceIte] at h
        rcases hst : steal lines with ⟨nl, ls⟩
        have hnl := steal_fst_len lines
        rw [hst] at hnl
        simp only [hst] at h ⊢
        have hl : (if nl = [] then [32] else nl).length ≤ 1 := by split <;> simp_all
        have hlsimp : (if nl.isEmpty = true then [32] else nl) = (if nl = [] then [32] else nl) := by
          simp [List.isEmpty_iff]
        rw [hlsimp] at h
        obtain ⟨e, es, hW, hout, hn⟩ := ewLoop_room maxlen chrome cs hc f _ _ _ out nle' hte
          (by simp) (by simp; omega) h
        refine ⟨e, es, by simpa using hW, by rw [hout]; simp, by simpa using hn⟩
    · simp only [hfull, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨e, es, hW, hout, hn⟩ := ewLoop_room maxlen chrome cs hc fuel _ _ _ out nle' hte hne
        (by rw [hlast]; omega) h
      rw [hlast] at hW hout
      exact ⟨e, es, hW, hout, hn⟩

theorem loopOut_ne {maxlen chrome : Nat} {cs : Str} {lines : List Str} {nle : Nat} {toEnc : Str}
    {out : List Str} {nle' : Nat} (hne : lines ≠ []) (h : LoopOut maxlen chrome cs lines nle toEnc out nle') :
    out ≠ [] := by
  unfold LoopOut at h
  split at h
  · rw [h.1]; exact hne
  · obtain ⟨e, es, _, hout, _⟩ := h
    rw [hout]; simp

/-! ## After the prelude -/

theorem foldAsEwTail_spec (fuel maxlen : Nat) (lastEw : Option Nat) (combine : Bool) (charset t : Str)
    (ls out : List Str) (r : Option Nat) (hne : ls ≠ [])
    (h : foldAsEwTail fuel maxlen lastEw combine charset t ls = .ok (out, r)) :
    AfterPrelude maxlen charset lastEw combine ls t out r := by
  unfold foldAsEwTail at h
  cases hl : t.getLast? with
  | none => simp [hl, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | some c =>
    have ht : t ≠ [] := by rintro rfl; simp at hl
    refine ⟨ht, ?_⟩
    have hE' : (if (charset == S "us-ascii") = true then S "utf-8" else charset) =
        (if charset = S "us-ascii" then S "utf-8" else charset) := by simp
    cases lastEw <;>
      simp only [hl, Option.getD_some, Option.getD_none, lastLine_ok hne, bind, Except.bind, pure,
        Except.pure, hE'] at h ⊢
    all_goals
      generalize (if charset = S "us-ascii" then S "utf-8" else charset) = encAs at h ⊢
      by_cases hch : encAs.length + 7 + 1 ≥ maxlen
      · simp [hch, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [hch, ↓reduceIte] at h
        refine ⟨by omega, ?_⟩
        have hc1 : encAs.length + 7 + 1 < maxlen := by omega
        split at h
        · cases h
        · rename_i p hloop
          obtain ⟨out0, nle'⟩ := p
          have hlo := ewLoop_spec maxlen _ _ hc1 fuel _ ls _ out0 nle' hne hloop
          have hne0 := loopOut_ne hne hlo
          refine ⟨out0, nle', ?_, ?_⟩
          · by_cases hw : isWsp c = true <;> simpa [hw] using hlo
          · by_cases hw : isWsp c = true <;>
              simp [hw, addLast, lastLine_ok hne0, setLast_ok hne0, bind, Except.bind] at h <;>
              exact ⟨by simp [hw, ← h.1], by simp [← h.2]⟩

/-! ## Encoding succeeds without surrogates, and one character fits in 12 -/

theorem encodeUtf8_go_ok (esc : Bool) (s : Str) : ∀ (cs : Str) (f i : Nat), cs.length < f →
    cs.all (fun c => !isSurr c) = true → encodeUtf8.go esc s f i cs = .ok (cs.flatMap utf8Of)
  | [], f + 1, _, _, _ => rfl
  | c :: cs, f + 1, i, hf, h => by
    have hc : isSurr c = false := by simp at h; simpa using h.1
    have hcs : cs.all (fun c => !isSurr c) = true := by simp at h ⊢; exact h.2
    unfold encodeUtf8.go
    simp only [hc, Bool.false_eq_true, ↓reduceIte,
      encodeUtf8_go_ok esc s cs f (i + 1) (by simp at hf; omega) hcs, bind, Except.bind, pure,
      Except.pure, List.flatMap_cons]
  | _ :: _, 0, _, hf, _ => by simp at hf

theorem ewEncode_ok (cs s : Str) (h : s.all (fun c => !isSurr c) = true) :
    ∃ e, ewEncode cs s = .ok e := by
  simp only [ewEncode, encodeUtf8, encodeUtf8_go_ok _ s s (s.length + 1) 0 (by omega) h, bind, Except.bind, pure,
    Except.pure]
  exact ⟨_, rfl⟩

theorem ewEncode_nil (cs : Str) : ∃ e, ewEncode cs [] = .ok e ∧ e.length = cs.length + 7 := by
  refine ⟨_, rfl, ?_⟩
  simp [ewEncode, encodeUtf8, encodeUtf8.go, lenQ, lenB, encodeQ, S]

theorem qByte_len (b : Nat) : (qByte b).length ≤ 3 := by
  unfold qByte; split
  · simp
  · split <;> simp

theorem encodeQ_len : ∀ bs : List Nat, (encodeQ bs).length ≤ 3 * bs.length
  | [] => by simp [encodeQ]
  | b :: bs => by
    have := encodeQ_len bs
    have := qByte_len b
    simp only [encodeQ, List.flatMap_cons, List.length_append, List.length_cons] at *
    omega

theorem b64_len : ∀ bs : List Nat, (b64 bs).length ≤ 4 * ((bs.length + 2) / 3)
  | a :: b :: c :: rest => by
    have := b64_len rest
    simp only [b64, List.length_append, List.length_cons, List.length_nil] at *
    omega
  | [a, b] => by simp [b64]
  | [a] => by simp [b64]
  | [] => by simp [b64]

theorem utf8Of_len (c : Nat) : (utf8Of c).length ≤ 4 := by
  unfold utf8Of; split
  · simp
  · split
    · simp
    · split <;> simp

/-- A single character other than a surrogate encodes to at most chrome + 12 characters. -/
theorem ewEncode_one (cs : Str) (c : Nat) (hc : isSurr c = false) :
    ∃ e, ewEncode cs [c] = .ok e ∧ e.length ≤ cs.length + 7 + 12 := by
  have hg := encodeUtf8_go_ok (cs == S "unknown-8bit") [c] [c] 2 0 (by simp) (by simp [hc])
  refine ⟨_, by simp only [ewEncode, encodeUtf8, List.length_singleton, hg, bind, Except.bind]; rfl, ?_⟩
  have hu := utf8Of_len c
  have hq := encodeQ_len (utf8Of c)
  have hb := b64_len (utf8Of c)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeB, S] at hq hb ⊢
  split
  · simp; omega
  · simp
    have : (b64 (utf8Of c)).length ≤ 8 := by
      have : (utf8Of c).length + 2 ≤ 6 := by omega
      have : ((utf8Of c).length + 2) / 3 ≤ 2 := by omega
      omega
    omega

/-! ## The loop returns -/

theorem all_take {p : Nat → Bool} {s : Str} (h : s.all p = true) (n : Nat) : (s.take n).all p = true := by
  rw [List.all_eq_true] at h ⊢
  exact fun x hx => h x (List.mem_of_mem_take hx)

theorem all_drop {p : Nat → Bool} {s : Str} (h : s.all p = true) (n : Nat) : (s.drop n).all p = true := by
  rw [List.all_eq_true] at h ⊢
  exact fun x hx => h x (List.mem_of_mem_drop hx)

theorem shrinkWord_ok (cs : Str) (room : Nat) (hroom : cs.length + 7 ≤ room) :
    ∀ (k : Nat) (w : Str), w.length < k → w.all (fun c => !isSurr c) = true →
      ∃ r, shrinkWord cs room k w = .ok r
  | 0, _, hk, _ => absurd hk (by omega)
  | k + 1, w, hk, hs => by
    obtain ⟨e, he⟩ := ewEncode_ok cs w hs
    unfold shrinkWord
    simp only [he, bind, Except.bind]
    by_cases hl : e.length > room
    · simp only [hl, ↓reduceIte]
      have hw : w ≠ [] := by
        rintro rfl
        obtain ⟨e0, he0, hl0⟩ := ewEncode_nil cs
        rw [he0] at he; simp only [Except.ok.injEq] at he; rw [← he] at hl; omega
      have hpos : 0 < w.length := by
        cases w with
        | nil => exact absurd rfl hw
        | cons _ _ => simp
      refine shrinkWord_ok cs room hroom k w.dropLast (by simp; omega) ?_
      rw [List.dropLast_eq_take]; exact all_take hs _
    · simp only [hl, ↓reduceIte]; exact ⟨_, rfl⟩

/-- With room for the chrome and 13 more columns after a `' '`, the loop returns for every text
without surrogates, given one step per character and two more. -/
theorem ewLoop_ok_room (maxlen : Nat) (cs : Str) (hc : cs.length + 7 + 13 ≤ maxlen) :
    ∀ (fuel : Nat) (toEnc : Str) (lines : List Str) (nle : Nat), lines ≠ [] →
      toEnc.all (fun c => !isSurr c) = true →
      (lines.getLast?.getD []).length + cs.length + 7 < maxlen →
      toEnc.length + (if lines.getLast?.getD [] = [32] then 1 else 2) ≤ fuel →
      ∃ res, ewLoop maxlen (cs.length + 7) cs fuel toEnc lines nle = .ok res
  | 0, _, _, _, _, _, _, hf => by split at hf <;> omega
  | f + 1, [], lines, nle, _, _, _, _ => ⟨_, rfl⟩
  | f + 1, c :: cs', lines, nle, hne, hs, hroom, hf => by
    generalize hlast : lines.getLast?.getD [] = last at hroom hf
    unfold ewLoop
    simp only [lastLine_ok hne, hlast, bind, Except.bind]
    have hts : ¬ ((maxlen : Int) - (last.length : Int) - ((cs.length + 7 : Nat) : Int) ≤ 0) := by omega
    simp only [hts, ↓reduceIte]
    generalize hw0 : List.take ((maxlen : Int) - (last.length : Int) - ((cs.length + 7 : Nat) : Int)).toNat (c :: cs') = w0
    have hw0' : List.take (maxlen - last.length - (cs.length + 7)) (c :: cs') = w0 := by
      rw [← hw0]; try (congr 1; omega)
    have hs0 : w0.all (fun c => !isSurr c) = true := by rw [← hw0']; exact all_take hs _
    obtain ⟨p, hp⟩ := shrinkWord_ok cs ((maxlen : Int) - (last.length : Int)).toNat (by omega)
      (w0.length + 1) w0 (by omega) hs0
    obtain ⟨w, ew⟩ := p
    obtain ⟨s1, s2, s3, s4⟩ := shrinkWord_spec cs _ _ w0 w ew hp
    have hw0len : w0.length = min (maxlen - last.length - (cs.length + 7)) (cs'.length + 1) := by
      rw [← hw0']; simp
    -- after a lone ' ' the first character always fits, so the piece is not empty
    have hprog : last = [32] → w ≠ [] := by
      rintro rfl rfl
      have hc0 : isSurr c = false := by simp at hs; simpa using hs.1
      obtain ⟨e1, he1, hl1⟩ := ewEncode_one cs c hc0
      obtain ⟨e', he', hl'⟩ := s4 1 (by simp) (by rw [hw0len]; simp; omega)
      have : w0.take 1 = [c] := by rw [← hw0', take_take_le _ (by simp; omega)]; simp
      rw [this, he1] at he'; cases he'
      simp at hl'; omega
    rw [hp]
    simp only
    split
    · rename_i hemp
      simp at hemp
      exact absurd hemp.1 (hprog hemp.2)
    · simp only [setLast_ok hne]
      split
      · exact ⟨_, rfl⟩
      · rename_i hdone
        have hwlen : w.length ≤ cs'.length + 1 := by
          have := congrArg List.length s1; simp at this; omega
        refine ewLoop_ok_room maxlen cs hc f _ _ 1 (by simp) (all_drop hs _) (by simp; omega) ?_
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some,
          ↓reduceIte, List.length_drop, List.length_cons]
        by_cases hl : last = [32]
        · have hw := hprog hl
          have hpos : 0 < w.length := by
            cases w with
            | nil => exact absurd rfl hw
            | cons _ _ => simp
          simp [hl] at hf; omega
        · simp [hl] at hf; omega

theorem ewLoop_ok (maxlen : Nat) (cs : Str) (hc : cs.length + 7 + 13 ≤ maxlen) (fuel : Nat)
    (toEnc : Str) (lines : List Str) (nle : Nat) (hne : lines ≠ [])
    (hs : toEnc.all (fun c => !isSurr c) = true) (hf : toEnc.length + 3 ≤ fuel) :
    ∃ res, ewLoop maxlen (cs.length + 7) cs fuel toEnc lines nle = .ok res := by
  generalize hlast : lines.getLast?.getD [] = last
  by_cases hroom : last.length + cs.length + 7 < maxlen
  · exact ewLoop_ok_room maxlen cs hc fuel toEnc lines nle hne hs (by rw [hlast]; omega)
      (by rw [hlast]; split <;> omega)
  · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases toEnc with
    | nil => exact ⟨_, rfl⟩
    | cons c cs' =>
      unfold ewLoop
      simp only [lastLine_ok hne, hlast, bind, Except.bind]
      have hts : ((maxlen : Int) - (last.length : Int) - ((cs.length + 7 : Nat) : Int) ≤ 0) := by omega
      simp only [hts, ↓reduceIte]
      rcases hst : steal lines with ⟨nl, ls⟩
      have hnl := steal_fst_len lines
      rw [hst] at hnl
      simp only [hst]
      refine ewLoop_ok_room maxlen cs hc f _ _ _ (by simp) hs ?_ ?_
      · by_cases hn : nl.isEmpty = true <;> simp_all <;> omega
      · by_cases hn : nl.isEmpty = true <;> simp_all <;> (try split) <;> omega

/-! ## A character `_ew.encode` cannot write: `UnicodeEncodeError` -/

/-- A character `s.encode('utf-8', eh)` cannot write: a surrogate, unless the handler is
`surrogateescape` (`esc`) and it is in U+DC80..U+DCFF (Objects/stringlib/codecs.h). -/
def badC (esc : Bool) (c : Nat) : Bool := isSurr c && !(esc && (0xDC80 ≤ c && c ≤ 0xDCFF))

theorem badC_wsp {esc : Bool} {c : Nat} (h : badC esc c = true) : isWsp c = false := by
  simp only [badC, isSurr, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [isWsp, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

theorem any_drop_of {p : Nat → Bool} {l : Str} (m : Nat) (h : l.any p = true)
    (ht : (l.take m).any p = false) : (l.drop m).any p = true := by
  rw [← List.take_append_drop m l, List.any_append, ht] at h
  simpa using h

/-- The surrogate run of `encodeUtf8.go` starts with `c`, so it is not empty. -/
theorem takeWhile_surr_len {c : Nat} {cs : Str} (h : isSurr c = true) :
    1 ≤ ((c :: cs).takeWhile isSurr).length := by
  simp [List.takeWhile_cons, h]

theorem take_takeWhile_len {p : Nat → Bool} (l : Str) : l.take (l.takeWhile p).length = l.takeWhile p := by
  calc l.take (l.takeWhile p).length
      = (l.takeWhile p ++ l.dropWhile p).take (l.takeWhile p).length := by
        rw [List.takeWhile_append_dropWhile]
    _ = l.takeWhile p := List.take_left

theorem surr_mem_takeWhile {p : Nat → Bool} : ∀ {l : Str} {x : Nat}, x ∈ l.takeWhile p → p x = true ∧ x ∈ l
  | [], _, h => by simp at h
  | a :: l, x, h => by
    by_cases ha : p a = true
    · simp only [List.takeWhile_cons, ha, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨ha, by simp⟩
      · have := surr_mem_takeWhile h; exact ⟨this.1, by simp [this.2]⟩
    · simp [List.takeWhile_cons, ha] at h

theorem surr_length_takeWhile_le (p : Nat → Bool) : ∀ l : Str, (l.takeWhile p).length ≤ l.length
  | [] => by simp
  | a :: l => by
    have := surr_length_takeWhile_le p l
    by_cases ha : p a = true <;> simp [List.takeWhile_cons, ha] <;> omega

/-- `encodeUtf8.go` on a text holding a character it cannot write raises `UnicodeEncodeError`
with reason `surrogates not allowed`. -/
theorem encodeUtf8_go_bad (esc : Bool) (s : Str) : ∀ (f : Nat) (cs : Str) (i : Nat), cs.length < f →
    cs.any (badC esc) = true →
    ∃ j k, encodeUtf8.go esc s f i cs = .error (.uee (ueeMsg "utf-8" s j k "surrogates not allowed"))
  | 0, _, _, hf, _ => absurd hf (by omega)
  | _ + 1, [], _, _, h => by simp at h
  | f + 1, c :: cs, i, hf, h => by
    unfold encodeUtf8.go
    by_cases hs : isSurr c = true
    · simp only [hs, ↓reduceIte]
      cases esc with
      | false => exact ⟨_, _, rfl⟩
      | true =>
        simp only [↓reduceIte]
        split
        · exact ⟨_, _, rfl⟩
        · rename_i hn
          have hrun : ((c :: cs).takeWhile isSurr).any (badC true) = false := by
            rw [List.any_eq_false]
            intro x hx
            have h1 := List.findIdx?_eq_none_iff.mp hn x hx
            simp only [Bool.not_eq_false'] at h1
            simp [badC, h1]
          have hd := any_drop_of ((c :: cs).takeWhile isSurr).length h (by
            rw [take_takeWhile_len]; exact hrun)
          have hl := takeWhile_surr_len (cs := cs) hs
          obtain ⟨j, k, hjk⟩ := encodeUtf8_go_bad true s f _ (i + ((c :: cs).takeWhile isSurr).length)
            (by simp only [List.length_drop, List.length_cons] at hf ⊢; omega) hd
          simp only [hjk, bind, Except.bind]
          exact ⟨j, k, rfl⟩
    · have hs' : isSurr c = false := by simpa using hs
      have hcs : cs.any (badC esc) = true := by
        simp only [List.any_cons, badC, hs', Bool.false_and, Bool.false_or] at h; exact h
      obtain ⟨j, k, hjk⟩ := encodeUtf8_go_bad esc s f cs (i + 1) (by simp at hf; omega) hcs
      simp only [hs', Bool.false_eq_true, ↓reduceIte, hjk, bind, Except.bind]
      exact ⟨j, k, rfl⟩

/-- `encodeUtf8.go` on a text holding no such character returns at most 4 bytes a character. -/
theorem encodeUtf8_go_okb (esc : Bool) (s : Str) : ∀ (f : Nat) (cs : Str) (i : Nat), cs.length < f →
    cs.any (badC esc) = false → ∃ bs, encodeUtf8.go esc s f i cs = .ok bs ∧ bs.length ≤ 4 * cs.length
  | 0, _, _, hf, _ => absurd hf (by omega)
  | _ + 1, [], _, _, _ => ⟨[], rfl, by simp⟩
  | f + 1, c :: cs, i, hf, h => by
    unfold encodeUtf8.go
    by_cases hs : isSurr c = true
    · have hesc : esc = true := by
        cases esc
        · simp [badC, hs] at h
        · rfl
      subst hesc
      simp only [hs, ↓reduceIte]
      have hn : ((c :: cs).takeWhile isSurr).findIdx? (fun x => !(0xDC80 ≤ x && x ≤ 0xDCFF)) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro x hx
        have hxs : isSurr x = true := (surr_mem_takeWhile hx).1
        have hxm : x ∈ c :: cs := (surr_mem_takeWhile hx).2
        rw [List.any_eq_false] at h
        have := h x hxm
        simp only [badC, hxs, Bool.true_and] at this
        simpa using this
      simp only [hn]
      have hl := takeWhile_surr_len (cs := cs) hs
      have hd : ((c :: cs).drop ((c :: cs).takeWhile isSurr).length).any (badC true) = false := by
        rw [List.any_eq_false] at h ⊢
        intro x hx; exact h x (List.mem_of_mem_drop hx)
      obtain ⟨bs, hbs, hlen⟩ := encodeUtf8_go_okb true s f _ (i + ((c :: cs).takeWhile isSurr).length)
        (by simp only [List.length_drop, List.length_cons] at hf ⊢; omega) hd
      simp only [hbs, bind, Except.bind, pure, Except.pure]
      refine ⟨_, rfl, ?_⟩
      have hle := surr_length_takeWhile_le isSurr (c :: cs)
      simp only [List.length_append, List.length_map, List.length_drop, List.length_cons] at hlen hle ⊢
      omega
    · have hs' : isSurr c = false := by simpa using hs
      have hcs : cs.any (badC esc) = false := by
        simp only [List.any_cons, Bool.or_eq_false_iff] at h; exact h.2
      obtain ⟨bs, hbs, hlen⟩ := encodeUtf8_go_okb esc s f cs (i + 1) (by simp at hf; omega) hcs
      simp only [hs', Bool.false_eq_true, ↓reduceIte, hbs, bind, Except.bind, pure, Except.pure]
      refine ⟨_, rfl, ?_⟩
      have := utf8Of_len c
      simp only [List.length_append, List.length_cons] at hlen ⊢
      omega

/-- The charset `_fold_as_ew` encodes with (:3107) uses `surrogateescape` exactly when `charset`
is `unknown-8bit` (Lib/email/_encoded_words.py:221-224). -/
theorem encAs_esc (charset : Str) :
    ((if charset = S "us-ascii" then S "utf-8" else charset) == S "unknown-8bit") =
      (charset == S "unknown-8bit") := by
  by_cases h : charset = S "us-ascii"
  · subst h; decide
  · simp [h]

theorem ewEncode_bad (cs s : Str) (h : s.any (badC (cs == S "unknown-8bit")) = true) :
    ∃ j k, ewEncode cs s = .error (.uee (ueeMsg "utf-8" s j k "surrogates not allowed")) := by
  obtain ⟨j, k, hjk⟩ := encodeUtf8_go_bad _ s (s.length + 1) s 0 (by omega) h
  exact ⟨j, k, by simp only [ewEncode, encodeUtf8, hjk, bind, Except.bind]⟩

theorem ewEncode_okb (cs s : Str) (h : s.any (badC (cs == S "unknown-8bit")) = false) :
    ∃ e, ewEncode cs s = .ok e := by
  obtain ⟨bs, hbs, _⟩ := encodeUtf8_go_okb _ s (s.length + 1) s 0 (by omega) h
  exact ⟨_, by simp only [ewEncode, encodeUtf8, hbs, bind, Except.bind]; rfl⟩

/-- One character `_ew.encode` can write encodes to at most chrome + 12 characters. -/
theorem ewEncode_one' (cs : Str) (c : Nat) (hc : badC (cs == S "unknown-8bit") c = false) :
    ∃ e, ewEncode cs [c] = .ok e ∧ e.length ≤ cs.length + 7 + 12 := by
  obtain ⟨bs, hg, hlen⟩ := encodeUtf8_go_okb (cs == S "unknown-8bit") [c] 2 [c] 0 (by simp)
    (by simp [hc])
  refine ⟨_, by simp only [ewEncode, encodeUtf8, List.length_singleton, hg, bind, Except.bind]; rfl, ?_⟩
  have hq := encodeQ_len bs
  have hb := b64_len bs
  simp only [List.length_singleton] at hlen
  simp only [encodeB, S] at hb ⊢
  split
  · simp; omega
  · simp
    have : (b64 bs).length ≤ 8 := by
      have : (bs.length + 2) / 3 ≤ 2 := by omega
      omega
    omega

theorem shrinkWord_okb (cs : Str) (room : Nat) (hroom : cs.length + 7 ≤ room) :
    ∀ (k : Nat) (w : Str), w.length < k → w.any (badC (cs == S "unknown-8bit")) = false →
      ∃ r, shrinkWord cs room k w = .ok r
  | 0, _, hk, _ => absurd hk (by omega)
  | k + 1, w, hk, hs => by
    obtain ⟨e, he⟩ := ewEncode_okb cs w hs
    unfold shrinkWord
    simp only [he, bind, Except.bind]
    by_cases hl : e.length > room
    · simp only [hl, ↓reduceIte]
      have hw : w ≠ [] := by
        rintro rfl
        obtain ⟨e0, he0, hl0⟩ := ewEncode_nil cs
        rw [he0] at he; simp only [Except.ok.injEq] at he; rw [← he] at hl; omega
      have hpos : 0 < w.length := by
        cases w with
        | nil => exact absurd rfl hw
        | cons _ _ => simp
      refine shrinkWord_okb cs room hroom k w.dropLast (by simp; omega) ?_
      rw [List.dropLast_eq_take]
      rw [List.any_eq_false] at hs ⊢
      intro x hx; exact hs x (List.mem_of_mem_take hx)
    · simp only [hl, ↓reduceIte]; exact ⟨_, rfl⟩

theorem shrinkWord_bad (cs : Str) (room k : Nat) (w : Str)
    (h : w.any (badC (cs == S "unknown-8bit")) = true) :
    ∃ j l, shrinkWord cs room (k + 1) w = .error (.uee (ueeMsg "utf-8" w j l "surrogates not allowed")) := by
  obtain ⟨j, l, hjl⟩ := ewEncode_bad cs w h
  exact ⟨j, l, by unfold shrinkWord; simp only [hjl, bind, Except.bind]⟩

/-- With room for the chrome and 13 more columns after a `' '`, the loop raises
`UnicodeEncodeError` for every text holding a character `_ew.encode` cannot write: every piece
before it is written, and the piece that holds it is encoded before it is shrunk. -/
theorem ewLoop_err_room (maxlen : Nat) (cs : Str) (hc : cs.length + 7 + 13 ≤ maxlen) :
    ∀ (fuel : Nat) (toEnc : Str) (lines : List Str) (nle : Nat), lines ≠ [] →
      toEnc.any (badC (cs == S "unknown-8bit")) = true →
      (lines.getLast?.getD []).length + cs.length + 7 < maxlen →
      toEnc.length + (if lines.getLast?.getD [] = [32] then 1 else 2) ≤ fuel →
      ∃ w j k, ewLoop maxlen (cs.length + 7) cs fuel toEnc lines nle =
        .error (.uee (ueeMsg "utf-8" w j k "surrogates not allowed"))
  | 0, _, _, _, _, _, _, hf => by split at hf <;> omega
  | f + 1, [], lines, nle, _, hs, _, _ => by simp at hs
  | f + 1, c :: cs', lines, nle, hne, hs, hroom, hf => by
    generalize hlast : lines.getLast?.getD [] = last at hroom hf
    unfold ewLoop
    simp only [lastLine_ok hne, hlast, bind, Except.bind]
    have hts : ¬ ((maxlen : Int) - (last.length : Int) - ((cs.length + 7 : Nat) : Int) ≤ 0) := by omega
    simp only [hts, ↓reduceIte]
    generalize hw0 : List.take ((maxlen : Int) - (last.length : Int) - ((cs.length + 7 : Nat) : Int)).toNat (c :: cs') = w0
    have hw0' : List.take (maxlen - last.length - (cs.length + 7)) (c :: cs') = w0 := by
      rw [← hw0]; try (congr 1; omega)
    by_cases hb : w0.any (badC (cs == S "unknown-8bit")) = true
    · obtain ⟨j, l, hjl⟩ := shrinkWord_bad cs ((maxlen : Int) - (last.length : Int)).toNat w0.length w0 hb
      rw [hjl]
      exact ⟨w0, j, l, rfl⟩
    have hb' : w0.any (badC (cs == S "unknown-8bit")) = false := by simpa using hb
    obtain ⟨p, hp⟩ := shrinkWord_okb cs ((maxlen : Int) - (last.length : Int)).toNat (by omega)
      (w0.length + 1) w0 (by omega) hb'
    obtain ⟨w, ew⟩ := p
    obtain ⟨s1, s2, s3, s4⟩ := shrinkWord_spec cs _ _ w0 w ew hp
    have hw0len : w0.length = min (maxlen - last.length - (cs.length + 7)) (cs'.length + 1) := by
      rw [← hw0']; simp
    have hprog : last = [32] → w ≠ [] := by
      rintro rfl rfl
      have h0 : w0.take 1 = [c] := by rw [← hw0', take_take_le _ (by simp; omega)]; simp
      have hc0 : badC (cs == S "unknown-8bit") c = false := by
        have hm : c ∈ w0 := by
          have : c ∈ w0.take 1 := by rw [h0]; simp
          exact List.mem_of_mem_take this
        rw [List.any_eq_false] at hb'
        simpa using hb' c hm
      obtain ⟨e1, he1, hl1⟩ := ewEncode_one' cs c hc0
      obtain ⟨e', he', hl'⟩ := s4 1 (by simp) (by rw [hw0len]; simp; omega)
      rw [h0, he1] at he'; cases he'
      simp at hl'; omega
    have hwl : w.length ≤ w0.length := by
      have := congrArg List.length s1; simp at this; omega
    have hwt : (c :: cs').take w.length = w := by
      have e1 : w = (c :: cs').take (min w.length (maxlen - last.length - (cs.length + 7))) := by
        conv => lhs; rw [s1, ← hw0']
        rw [List.take_take]
      have e2 : min w.length (maxlen - last.length - (cs.length + 7)) = w.length := by
        rw [hw0len] at hwl; omega
      rw [e2] at e1; exact e1.symm
    have hrest : ((c :: cs').drop w.length).any (badC (cs == S "unknown-8bit")) = true := by
      refine any_drop_of _ hs ?_
      rw [hwt, s1]
      rw [List.any_eq_false] at hb' ⊢
      intro x hx; exact hb' x (List.mem_of_mem_take hx)
    rw [hp]
    simp only
    split
    · rename_i hemp
      simp at hemp
      exact absurd hemp.1 (hprog hemp.2)
    · simp only [setLast_ok hne]
      split
      · rename_i hdone
        have : (c :: cs').drop w.length ≠ [] := by intro h; rw [h] at hrest; simp at hrest
        simp only [List.isEmpty_iff] at hdone
        exact absurd hdone this
      · rename_i hdone
        have hwlen : w.length ≤ cs'.length + 1 := by
          have := congrArg List.length s1; simp at this; omega
        refine ewLoop_err_room maxlen cs hc f _ _ 1 (by simp) hrest (by simp; omega) ?_
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some,
          ↓reduceIte, List.length_drop, List.length_cons]
        by_cases hl : last = [32]
        · have hw := hprog hl
          have hpos : 0 < w.length := by
            cases w with
            | nil => exact absurd rfl hw
            | cons _ _ => simp
          simp [hl] at hf; omega
        · simp [hl] at hf; omega

theorem ewLoop_err (maxlen : Nat) (cs : Str) (hc : cs.length + 7 + 13 ≤ maxlen) (fuel : Nat)
    (toEnc : Str) (lines : List Str) (nle : Nat) (hne : lines ≠ [])
    (hs : toEnc.any (badC (cs == S "unknown-8bit")) = true) (hf : toEnc.length + 3 ≤ fuel) :
    ∃ w j k, ewLoop maxlen (cs.length + 7) cs fuel toEnc lines nle =
      .error (.uee (ueeMsg "utf-8" w j k "surrogates not allowed")) := by
  generalize hlast : lines.getLast?.getD [] = last
  by_cases hroom : last.length + cs.length + 7 < maxlen
  · exact ewLoop_err_room maxlen cs hc fuel toEnc lines nle hne hs (by rw [hlast]; omega)
      (by rw [hlast]; split <;> omega)
  · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases toEnc with
    | nil => simp at hs
    | cons c cs' =>
      unfold ewLoop
      simp only [lastLine_ok hne, hlast, bind, Except.bind]
      have hts : ((maxlen : Int) - (last.length : Int) - ((cs.length + 7 : Nat) : Int) ≤ 0) := by omega
      simp only [hts, ↓reduceIte]
      rcases hst : steal lines with ⟨nl, ls⟩
      have hnl := steal_fst_len lines
      rw [hst] at hnl
      simp only [hst]
      refine ewLoop_err_room maxlen cs hc f _ _ _ (by simp) hs ?_ ?_
      · by_cases hn : nl.isEmpty = true <;> simp_all <;> omega
      · by_cases hn : nl.isEmpty = true <;> simp_all <;> (try split) <;> omega

/-! ## The prelude -/

theorem lead_wsp (last : Str) : ∀ c ∈ last.drop (rstripWsp last).length, isWsp c = true := by
  intro c hc
  have e : last = (last.reverse.dropWhile isWsp).reverse ++ (last.reverse.takeWhile isWsp).reverse := by
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  have hr : rstripWsp last = (last.reverse.dropWhile isWsp).reverse := rfl
  have hB : ∀ x ∈ (last.reverse.takeWhile isWsp).reverse, isWsp x = true := by
    intro x hx; exact List.all_eq_true.mp List.all_takeWhile x (List.mem_reverse.mp hx)
  rw [hr] at hc
  generalize (last.reverse.dropWhile isWsp).reverse = A at e hc
  generalize (last.reverse.takeWhile isWsp).reverse = B at e hB
  subst e
  rw [List.drop_left] at hc
  exact hB c hc

theorem plain_lwe (maxlen : Nat) (toEnc : Str) (lines : List Str) (hne : lines ≠ []) :
    foldAsEwPlain maxlen true toEnc lines =
      let last := lines.getLast?.getD []
      let keep := rstripWsp last
      let lead := last.drop keep.length
      .ok (lead ++ toEnc, lines.dropLast ++ [keep ++ (if lead = [] then [] else [32])]) := by
  simp [foldAsEwPlain, lastLine_ok hne, setLast_ok hne, bind, Except.bind, pure, Except.pure]

theorem plain_wsp (maxlen : Nat) (c : Nat) (rest : Str) (lines : List Str) (hne : lines ≠ [])
    (hc : isWsp c = true) :
    foldAsEwPlain maxlen false (c :: rest) lines =
      let last := lines.getLast?.getD []
      let ls1 := if last.length = maxlen then (steal lines).2 ++ [(steal lines).1] else lines
      .ok (rest, ls1.dropLast ++ [(ls1.getLast?.getD []) ++ [c]]) := by
  simp only [foldAsEwPlain, hc, Bool.false_eq_true, ↓reduceIte, lastLine_ok hne, bind, Except.bind,
    beq_iff_eq]
  by_cases hm : (lines.getLast?.getD []).length = maxlen
  · simp only [hm, ↓reduceIte, pure, Except.pure, addLast]
    rcases hst : steal lines with ⟨nl, ls⟩
    simp [lastLine_ok (show ls ++ [nl] ≠ [] by simp), setLast_ok (show ls ++ [nl] ≠ [] by simp),
      bind, Except.bind]
  · simp [hm, pure, Except.pure, addLast, lastLine_ok hne, setLast_ok hne, bind, Except.bind]

theorem plain_other (maxlen : Nat) (c : Nat) (rest : Str) (lines : List Str) (hc : isWsp c = false) :
    foldAsEwPlain maxlen false (c :: rest) lines = .ok (c :: rest, lines) := by
  simp [foldAsEwPlain, hc, pure, Except.pure]

/-! ## The statement -/

/-- The text `_fold_as_ew`'s first `if`/`elif` chain works on: with `last_ew = k` and combining
allowed, `str(get_unstructured(lines[-1][k:] + to_encode))` (:3076-3079); otherwise `to_encode`. -/
def CombText (cfg : Cfg) (fuel : Nat) (toEnc : Str) (lines : List Str) (lastEw : Option Nat)
    (combine : Bool) (t : Str) : Prop :=
  (∃ k u, lastEw = some k ∧ combine = true ∧
    getUnstructured cfg fuel ((lines.getLast?.getD []).drop k ++ toEnc) = .ok u ∧ u.str = t) ∨
  ((lastEw = none ∨ combine = false) ∧ t = toEnc)

/-- `_ew.decode` for the one encoded word of `combineRun`: `=?utf-8?q?=C3=A9?=` is `é`. -/
def cfgE : Cfg :=
  { dec := fun s => if s = S "=?utf-8?q?=C3=A9?=" then .ok [0xE9] (S "utf-8") [] [] else .caught }

/-- `_fold_as_ew(to_encode, lines, maxlen, last_ew, ew_combine_allowed, charset,
last_word_is_ew)` over all inputs, `lines` not empty (`_refold_parse_tree` starts it as `['']`,
:2851, and nothing removes the last line):

1. Combining (:3076-3079): with `last_ew = k` and combining allowed, the text from column `k` of
   the last line (the previous encoded word) and `to_encode` are decoded together by
   `get_unstructured` and written again as encoded words starting at column `k`.
2. After an encoded word (:3080-3089): the blanks ending the last line are moved into the text to
   encode, and one `' '` stays when there were any (white space between two encoded words is
   dropped when decoding).
3. A leading blank (:3090-3097) stays unencoded on the current line; on a full line
   (`len(lines[-1]) == maxlen`) it starts a new line, after the blank stolen from the old one.
4. Otherwise `to_encode` is encoded as it is.
In 1-4, `AfterPrelude`: a trailing blank stays unencoded after the encoded words, and the words
are `LoopOut`: consecutive pieces of the text, each the longest that fits its line, the first on
the current line when it has room beyond the chrome, every later one on a new line `' '`.
5. `to_encode[0]` and `to_encode[-1]` raise `IndexError` on an empty text (:3090, :3100), and a
   `maxlen` with no room for the chrome and one character raises
   `HeaderParseError("max_line_length is too small to fit an encoded word")` (:3112-3114).
   With combining, an exception of `get_unstructured` propagates, and an empty decoded text
   raises `IndexError` (:3100).
6. For every run, combining or not, whose text (`CombText`: the decoded old word and new text
   when combining, else `to_encode`) has a character other than a blank: with no room for the
   chrome and one character it raises the `HeaderParseError` above; with no surrogate, room for
   the chrome and 13 more columns, and fuel for one step per character (the model's loops;
   CPython has none), it returns.
7. For every such run whose text holds a character `_ew.encode` cannot write (`badC`: a surrogate
   under charset `us-ascii` or `utf-8`, encoded strictly as `utf-8`; one outside U+DC80..U+DCFF
   under `unknown-8bit`, encoded with `surrogateescape`; Lib/email/_encoded_words.py:221-224),
   with room for the chrome and 13 more columns and the same fuel: the `UnicodeEncodeError`
   (`'utf-8' codec can't encode ...: surrogates not allowed`) of `_ew.encode` at :3126 or :3132
   propagates. It is neither caught nor taken for "does not fit": the pieces before the
   character are written, and the piece holding it is encoded before any shrinking.
8. A combining run: `'ü'` after `Subject: =?utf-8?q?=C3=A9?=` with `last_ew = 9` rewrites the
   old word as `=?utf-8?q?=C3=A9=C3=BC?=` and returns 9 (checked on 3.15.2). -/
def FoldAsEwSpec : Prop :=
  (∀ (cfg : Cfg) (fuel : Nat) (toEnc : Str) (lines : List Str) (maxlen k : Nat) (charset : Str)
      (lwe : Bool) (out : List Str) (r : Option Nat),
    lines ≠ [] → foldAsEw cfg fuel toEnc lines maxlen (some k) true charset lwe = .ok (out, r) →
    ∃ u, getUnstructured cfg fuel ((lines.getLast?.getD []).drop k ++ toEnc) = .ok u ∧
      AfterPrelude maxlen charset (some k) true
        (lines.dropLast ++ [(lines.getLast?.getD []).take k]) u.str out r) ∧
  (∀ (cfg : Cfg) (fuel : Nat) (toEnc : Str) (lines : List Str) (maxlen : Nat) (lastEw : Option Nat)
      (combine : Bool) (charset : Str) (out : List Str) (r : Option Nat),
    lines ≠ [] → (lastEw = none ∨ combine = false) →
    foldAsEw cfg fuel toEnc lines maxlen lastEw combine charset true = .ok (out, r) →
    let last := lines.getLast?.getD []
    let lead := last.drop (rstripWsp last).length
    AfterPrelude maxlen charset lastEw combine
      (lines.dropLast ++ [rstripWsp last ++ (if lead = [] then [] else [32])]) (lead ++ toEnc) out r) ∧
  (∀ (cfg : Cfg) (fuel : Nat) (c : Nat) (rest : Str) (lines : List Str) (maxlen : Nat)
      (lastEw : Option Nat) (combine : Bool) (charset : Str) (out : List Str) (r : Option Nat),
    lines ≠ [] → (lastEw = none ∨ combine = false) → isWsp c = true →
    foldAsEw cfg fuel (c :: rest) lines maxlen lastEw combine charset false = .ok (out, r) →
    let last := lines.getLast?.getD []
    let ls1 := if last.length = maxlen then (steal lines).2 ++ [(steal lines).1] else lines
    AfterPrelude maxlen charset lastEw combine (ls1.dropLast ++ [(ls1.getLast?.getD []) ++ [c]])
      rest out r) ∧
  (∀ (cfg : Cfg) (fuel : Nat) (c : Nat) (rest : Str) (lines : List Str) (maxlen : Nat)
      (lastEw : Option Nat) (combine : Bool) (charset : Str) (out : List Str) (r : Option Nat),
    lines ≠ [] → (lastEw = none ∨ combine = false) → isWsp c = false →
    foldAsEw cfg fuel (c :: rest) lines maxlen lastEw combine charset false = .ok (out, r) →
    AfterPrelude maxlen charset lastEw combine lines (c :: rest) out r) ∧
  (∀ (cfg : Cfg) (fuel : Nat) (lines : List Str) (maxlen : Nat) (lastEw : Option Nat)
      (combine : Bool) (charset : Str),
    (lastEw = none ∨ combine = false) →
    foldAsEw cfg fuel [] lines maxlen lastEw combine charset false = .error (.base strIndexError)) ∧
  (∀ (cfg : Cfg) (fuel : Nat) (c : Nat) (lines : List Str) (maxlen : Nat) (lastEw : Option Nat)
      (combine : Bool) (charset : Str),
    lines ≠ [] → (lastEw = none ∨ combine = false) → isWsp c = true →
    foldAsEw cfg fuel [c] lines maxlen lastEw combine charset false = .error (.base strIndexError)) ∧
  (∀ (cfg : Cfg) (fuel : Nat) (toEnc : Str) (lines : List Str) (maxlen k : Nat) (charset : Str)
      (lwe : Bool) (e : EExc),
    lines ≠ [] → getUnstructured cfg fuel ((lines.getLast?.getD []).drop k ++ toEnc) = .error e →
    foldAsEw cfg fuel toEnc lines maxlen (some k) true charset lwe = .error (.base e)) ∧
  (∀ (cfg : Cfg) (fuel : Nat) (toEnc : Str) (lines : List Str) (maxlen k : Nat) (charset : Str)
      (lwe : Bool) (u : Tok),
    lines ≠ [] → getUnstructured cfg fuel ((lines.getLast?.getD []).drop k ++ toEnc) = .ok u →
    u.str = [] →
    foldAsEw cfg fuel toEnc lines maxlen (some k) true charset lwe = .error (.base strIndexError)) ∧
  (∀ (cfg : Cfg) (fuel : Nat) (toEnc t : Str) (lines : List Str) (maxlen : Nat)
      (lastEw : Option Nat) (combine : Bool) (charset : Str) (lwe : Bool),
    lines ≠ [] → CombText cfg fuel toEnc lines lastEw combine t → t.any (fun c => !isWsp c) = true →
    (maxlen ≤ (if charset = S "us-ascii" then S "utf-8" else charset).length + 8 →
      foldAsEw cfg fuel toEnc lines maxlen lastEw combine charset lwe =
        .error (.base (.hpe (S "max_line_length is too small to fit an encoded word")))) ∧
    (t.all (fun c => !isSurr c) = true →
      (if charset = S "us-ascii" then S "utf-8" else charset).length + 20 ≤ maxlen →
      (lines.getLast?.getD []).length + t.length + 3 ≤ fuel →
      ∃ res, foldAsEw cfg fuel toEnc lines maxlen lastEw combine charset lwe = .ok res)) ∧
  (∀ (cfg : Cfg) (fuel : Nat) (toEnc t : Str) (lines : List Str) (maxlen : Nat)
      (lastEw : Option Nat) (combine : Bool) (charset : Str) (lwe : Bool),
    lines ≠ [] → CombText cfg fuel toEnc lines lastEw combine t →
    t.any (badC (charset == S "unknown-8bit")) = true →
    (if charset = S "us-ascii" then S "utf-8" else charset).length + 20 ≤ maxlen →
    (lines.getLast?.getD []).length + t.length + 3 ≤ fuel →
    ∃ w j k, foldAsEw cfg fuel toEnc lines maxlen lastEw combine charset lwe =
      .error (.uee (ueeMsg "utf-8" w j k "surrogates not allowed"))) ∧
  foldAsEw cfgE 100 [0xFC] [S "Subject: =?utf-8?q?=C3=A9?="] 78 (some 9) true (S "utf-8") false =
    .ok ([S "Subject: =?utf-8?q?=C3=A9=C3=BC?="], some 9)

/-- Without combining, `_fold_as_ew` is its plain prelude followed by the tail. -/
theorem foldAsEw_plain (cfg : Cfg) (fuel : Nat) (toEnc : Str) (lines : List Str) (maxlen : Nat)
    (lastEw : Option Nat) (combine : Bool) (charset : Str) (lwe : Bool)
    (h : lastEw = none ∨ combine = false) :
    foldAsEw cfg fuel toEnc lines maxlen lastEw combine charset lwe =
      (do let (t, ls) ← foldAsEwPlain maxlen lwe toEnc lines
          foldAsEwTail fuel maxlen lastEw combine charset t ls) := by
  rcases h with rfl | rfl
  · rfl
  · cases lastEw <;> rfl

theorem tail_hpe (fuel maxlen : Nat) (lastEw : Option Nat) (combine : Bool) (charset t : Str)
    (ls : List Str) (hne : ls ≠ []) (ht : t ≠ [])
    (hm : maxlen ≤ (if charset = S "us-ascii" then S "utf-8" else charset).length + 8) :
    foldAsEwTail fuel maxlen lastEw combine charset t ls =
      .error (.base (.hpe (S "max_line_length is too small to fit an encoded word"))) := by
  obtain ⟨c, hc⟩ : ∃ c, t.getLast? = some c := by
    cases h : t.getLast? with
    | none => simp at h; exact absurd h ht
    | some c => exact ⟨c, rfl⟩
  have hE' : (if (charset == S "us-ascii") = true then S "utf-8" else charset) =
      (if charset = S "us-ascii" then S "utf-8" else charset) := by simp
  unfold foldAsEwTail
  cases lastEw <;>
    simp only [hc, lastLine_ok hne, bind, Except.bind, pure, Except.pure, hE'] <;>
    simp [show (if charset = S "us-ascii" then S "utf-8" else charset).length + 7 + 1 ≥ maxlen by omega,
      throw, throwThe, MonadExceptOf.throw]

theorem tail_ok (fuel maxlen : Nat) (lastEw : Option Nat) (combine : Bool) (charset t : Str)
    (ls : List Str) (hne : ls ≠ []) (ht : t ≠ []) (hs : t.all (fun c => !isSurr c) = true)
    (hm : (if charset = S "us-ascii" then S "utf-8" else charset).length + 20 ≤ maxlen)
    (hf : t.length + 3 ≤ fuel) :
    ∃ res, foldAsEwTail fuel maxlen lastEw combine charset t ls = .ok res := by
  obtain ⟨c, hc⟩ : ∃ c, t.getLast? = some c := by
    cases h : t.getLast? with
    | none => simp at h; exact absurd h ht
    | some c => exact ⟨c, rfl⟩
  have hE' : (if (charset == S "us-ascii") = true then S "utf-8" else charset) =
      (if charset = S "us-ascii" then S "utf-8" else charset) := by simp
  have hbody : ∀ b : Str, (b = t ∨ b = t.dropLast) → ∀ nle,
      ∃ res, ewLoop maxlen ((if charset = S "us-ascii" then S "utf-8" else charset).length + 7)
        (if charset = S "us-ascii" then S "utf-8" else charset) fuel b ls nle = .ok res := by
    intro b hb nle
    have hbs : b.all (fun c => !isSurr c) = true := by
      rcases hb with rfl | rfl
      · exact hs
      · rw [List.dropLast_eq_take]; exact all_take hs _
    have hbl : b.length ≤ t.length := by rcases hb with rfl | rfl <;> simp
    exact ewLoop_ok maxlen _ (by omega) fuel b ls nle hne hbs (by omega)
  unfold foldAsEwTail
  cases lastEw <;>
    simp only [hc, lastLine_ok hne, bind, Except.bind, pure, Except.pure, hE']
  all_goals
    generalize hE : (if charset = S "us-ascii" then S "utf-8" else charset) = encAs at hbody hm
    have hch : ¬ (encAs.length + 7 + 1 ≥ maxlen) := by omega
    simp only [hch, ↓reduceIte]
    by_cases hw : isWsp c = true
    · simp only [hw, ↓reduceIte]
      split
      · rename_i e heq
        obtain ⟨res, hres⟩ := hbody t.dropLast (Or.inr rfl) _
        rw [hres] at heq; cases heq
      · rename_i p heq
        obtain ⟨out0, n0⟩ := p
        have hne0 := loopOut_ne hne (ewLoop_spec maxlen _ _ (by omega) _ _ _ _ out0 n0 hne heq)
        simp [addLast, lastLine_ok hne0, setLast_ok hne0, bind, Except.bind]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i e heq
        obtain ⟨res, hres⟩ := hbody t (Or.inl rfl) _
        rw [hres] at heq; cases heq
      · rename_i p heq
        obtain ⟨out0, n0⟩ := p
        have hne0 := loopOut_ne hne (ewLoop_spec maxlen _ _ (by omega) _ _ _ _ out0 n0 hne heq)
        simp [addLast, lastLine_ok hne0, setLast_ok hne0, bind, Except.bind]

theorem any_ne {p : Nat → Bool} {s : Str} (h : s.any p = true) : s ≠ [] := by
  rintro rfl; simp at h

/-- With combining, `_fold_as_ew` is `get_unstructured` on the old word and the new text, then the
tail on its `str()` from column `k`. -/
theorem foldAsEw_comb (cfg : Cfg) (fuel : Nat) (toEnc : Str) (lines : List Str) (maxlen k : Nat)
    (charset : Str) (lwe : Bool) (hne : lines ≠ []) :
    foldAsEw cfg fuel toEnc lines maxlen (some k) true charset lwe =
      match getUnstructured cfg fuel ((lines.getLast?.getD []).drop k ++ toEnc) with
      | .error e => .error (.base e)
      | .ok u => foldAsEwTail fuel maxlen (some k) true charset u.str
          (lines.dropLast ++ [(lines.getLast?.getD []).take k]) := by
  simp only [foldAsEw, ↓reduceIte, lastLine_ok hne, bind, Except.bind, lift]
  cases hu : getUnstructured cfg fuel ((lines.getLast?.getD []).drop k ++ toEnc) with
  | error e => rfl
  | ok u => simp only [Except.mapError, setLast_ok hne, pure, Except.pure]

/-- The plain arms' part of 6, as before: the text is `to_encode`. -/
theorem foldAsEw_plain_hpe (cfg : Cfg) (fuel : Nat) (toEnc : Str) (lines : List Str) (maxlen : Nat)
    (lastEw : Option Nat) (combine : Bool) (charset : Str) (lwe : Bool)
    (hne : lines ≠ []) (hc : lastEw = none ∨ combine = false) (ha : toEnc.any (fun c => !isWsp c) = true)
    (hm : maxlen ≤ (if charset = S "us-ascii" then S "utf-8" else charset).length + 8) :
    foldAsEw cfg fuel toEnc lines maxlen lastEw combine charset lwe =
      .error (.base (.hpe (S "max_line_length is too small to fit an encoded word"))) := by
  have hte := any_ne ha
  rw [foldAsEw_plain _ _ _ _ _ _ _ _ _ hc]
  cases lwe with
  | true =>
    rw [plain_lwe _ _ _ hne]
    exact tail_hpe _ _ _ _ _ _ _ (by simp) (by simp [hte]) hm
  | false =>
    obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hte
    by_cases hw : isWsp c = true
    · rw [plain_wsp _ _ _ _ hne hw]
      have : rest ≠ [] := by rintro rfl; simp [hw] at ha
      exact tail_hpe _ _ _ _ _ _ _ (by simp) this hm
    · rw [plain_other _ _ _ _ (by simpa using hw)]
      exact tail_hpe _ _ _ _ _ (c :: rest) _ hne (by simp) hm

theorem foldAsEw_plain_ok (cfg : Cfg) (fuel : Nat) (toEnc : Str) (lines : List Str) (maxlen : Nat)
    (lastEw : Option Nat) (combine : Bool) (charset : Str) (lwe : Bool)
    (hne : lines ≠ []) (hc : lastEw = none ∨ combine = false) (ha : toEnc.any (fun c => !isWsp c) = true)
    (hs : toEnc.all (fun c => !isSurr c) = true)
    (hm : (if charset = S "us-ascii" then S "utf-8" else charset).length + 20 ≤ maxlen)
    (hf : (lines.getLast?.getD []).length + toEnc.length + 3 ≤ fuel) :
    ∃ res, foldAsEw cfg fuel toEnc lines maxlen lastEw combine charset lwe = .ok res := by
  have hte := any_ne ha
  rw [foldAsEw_plain _ _ _ _ _ _ _ _ _ hc]
  cases lwe with
  | true =>
    rw [plain_lwe _ _ _ hne]
    have hlead := lead_wsp (lines.getLast?.getD [])
    refine tail_ok _ _ _ _ _ _ _ (by simp) (by simp [hte]) ?_ hm ?_
    · simp only [List.all_append, hs, Bool.and_true, List.all_eq_true]
      intro x hx
      have := hlead x hx
      simp only [isWsp] at this
      simp only [isSurr]
      revert this; cases x <;> simp <;> omega
    · simp; omega
  | false =>
    obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hte
    by_cases hw : isWsp c = true
    · rw [plain_wsp _ _ _ _ hne hw]
      have : rest ≠ [] := by rintro rfl; simp [hw] at ha
      refine tail_ok _ _ _ _ _ _ _ (by simp) this ?_ hm (by simp at hf; omega)
      simp at hs ⊢; exact hs.2
    · rw [plain_other _ _ _ _ (by simpa using hw)]
      exact tail_ok _ _ _ _ _ (c :: rest) _ hne (by simp) hs hm (by omega)

theorem badC_of_wsp {esc : Bool} {c : Nat} (hw : isWsp c = true) : badC esc c = false := by
  cases h : badC esc c
  · rfl
  · have := badC_wsp h; rw [hw] at this; cases this

theorem ewTail_err (fuel maxlen : Nat) (lastEw : Option Nat) (combine : Bool) (charset t : Str)
    (ls : List Str) (hne : ls ≠ []) (hb : t.any (badC (charset == S "unknown-8bit")) = true)
    (hm : (if charset = S "us-ascii" then S "utf-8" else charset).length + 20 ≤ maxlen)
    (hf : t.length + 3 ≤ fuel) :
    ∃ w j k, foldAsEwTail fuel maxlen lastEw combine charset t ls =
      .error (.uee (ueeMsg "utf-8" w j k "surrogates not allowed")) := by
  have ht := any_ne hb
  obtain ⟨c, hc⟩ : ∃ c, t.getLast? = some c := by
    cases h : t.getLast? with
    | none => simp at h; exact absurd h ht
    | some c => exact ⟨c, rfl⟩
  have hE' : (if (charset == S "us-ascii") = true then S "utf-8" else charset) =
      (if charset = S "us-ascii" then S "utf-8" else charset) := by simp
  have hesc := encAs_esc charset
  have hbody : ∀ b : Str, (b = t ∨ b = t.dropLast) → b.any (badC (charset == S "unknown-8bit")) = true →
      ∀ nle, ∃ w j k, ewLoop maxlen ((if charset = S "us-ascii" then S "utf-8" else charset).length + 7)
        (if charset = S "us-ascii" then S "utf-8" else charset) fuel b ls nle =
          .error (.uee (ueeMsg "utf-8" w j k "surrogates not allowed")) := by
    intro b hb' hbb nle
    have hbl : b.length ≤ t.length := by rcases hb' with rfl | rfl <;> simp
    exact ewLoop_err maxlen _ (by omega) fuel b ls nle hne (by rw [hesc]; exact hbb) (by omega)
  have hdl : isWsp c = true → t.dropLast.any (badC (charset == S "unknown-8bit")) = true := by
    intro hw
    have e : t = t.dropLast ++ [c] := by
      have h1 := List.dropLast_concat_getLast ht
      rw [List.getLast?_eq_getLast ht] at hc
      simp only [Option.some.injEq] at hc
      rw [hc] at h1
      exact h1.symm
    have hb2 := hb
    rw [e, List.any_append] at hb2
    simpa [badC_of_wsp hw] using hb2
  unfold foldAsEwTail
  cases lastEw <;>
    simp only [hc, lastLine_ok hne, bind, Except.bind, pure, Except.pure, hE']
  all_goals
    generalize hE : (if charset = S "us-ascii" then S "utf-8" else charset) = encAs at hbody hm
    have hch : ¬ (encAs.length + 7 + 1 ≥ maxlen) := by omega
    simp only [hch, ↓reduceIte]
    by_cases hw : isWsp c = true
    · simp only [hw, ↓reduceIte]
      obtain ⟨w, j, k, h⟩ := hbody t.dropLast (Or.inr rfl) (hdl hw) _
      rw [h]; exact ⟨w, j, k, rfl⟩
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w, j, k, h⟩ := hbody t (Or.inl rfl) hb _
      rw [h]; exact ⟨w, j, k, rfl⟩

theorem foldAsEw_plain_err (cfg : Cfg) (fuel : Nat) (toEnc : Str) (lines : List Str) (maxlen : Nat)
    (lastEw : Option Nat) (combine : Bool) (charset : Str) (lwe : Bool)
    (hne : lines ≠ []) (hc : lastEw = none ∨ combine = false)
    (hb : toEnc.any (badC (charset == S "unknown-8bit")) = true)
    (hm : (if charset = S "us-ascii" then S "utf-8" else charset).length + 20 ≤ maxlen)
    (hf : (lines.getLast?.getD []).length + toEnc.length + 3 ≤ fuel) :
    ∃ w j k, foldAsEw cfg fuel toEnc lines maxlen lastEw combine charset lwe =
      .error (.uee (ueeMsg "utf-8" w j k "surrogates not allowed")) := by
  have hte := any_ne hb
  rw [foldAsEw_plain _ _ _ _ _ _ _ _ _ hc]
  cases lwe with
  | true =>
    rw [plain_lwe _ _ _ hne]
    exact ewTail_err _ _ _ _ _ _ _ (by simp) (by simp [List.any_append, hb]) hm (by simp; omega)
  | false =>
    obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hte
    by_cases hw : isWsp c = true
    · rw [plain_wsp _ _ _ _ hne hw]
      have hr : rest.any (badC (charset == S "unknown-8bit")) = true := by
        simpa [badC_of_wsp hw] using hb
      exact ewTail_err _ _ _ _ _ _ _ (by simp) hr hm (by simp at hf; omega)
    · rw [plain_other _ _ _ _ (by simpa using hw)]
      exact ewTail_err _ _ _ _ _ (c :: rest) _ hne hb hm (by omega)

theorem combineRun :
    foldAsEw cfgE 100 [0xFC] [S "Subject: =?utf-8?q?=C3=A9?="] 78 (some 9) true (S "utf-8") false =
      .ok ([S "Subject: =?utf-8?q?=C3=A9=C3=BC?="], some 9) := by
  have h : (foldAsEw cfgE 100 [0xFC] [S "Subject: =?utf-8?q?=C3=A9?="] 78 (some 9) true (S "utf-8")
      false).toOption = some ([S "Subject: =?utf-8?q?=C3=A9=C3=BC?="], some 9) := by
    decide +kernel
  revert h
  cases foldAsEw cfgE 100 [0xFC] [S "Subject: =?utf-8?q?=C3=A9?="] 78 (some 9) true (S "utf-8") false <;>
    simp [Except.toOption]

theorem foldAsEwSpec_proven : FoldAsEwSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, combineRun⟩
  · intro cfg fuel toEnc lines maxlen k charset lwe out r hne h
    simp only [foldAsEw, ↓reduceIte, lastLine_ok hne, bind, Except.bind, lift] at h
    cases hu : getUnstructured cfg fuel ((lines.getLast?.getD []).drop k ++ toEnc) with
    | error e => simp [hu, Except.mapError] at h
    | ok u =>
      simp only [hu, Except.mapError, setLast_ok hne, pure, Except.pure] at h
      exact ⟨u, rfl, foldAsEwTail_spec _ _ _ _ _ _ _ _ _ (by simp) h⟩
  · intro cfg fuel toEnc lines maxlen lastEw combine charset out r hne hc h
    rw [foldAsEw_plain _ _ _ _ _ _ _ _ _ hc, plain_lwe _ _ _ hne] at h
    exact foldAsEwTail_spec _ _ _ _ _ _ _ _ _ (by simp) h
  · intro cfg fuel c rest lines maxlen lastEw combine charset out r hne hc hw h
    rw [foldAsEw_plain _ _ _ _ _ _ _ _ _ hc, plain_wsp _ _ _ _ hne hw] at h
    exact foldAsEwTail_spec _ _ _ _ _ _ _ _ _ (by simp) h
  · intro cfg fuel c rest lines maxlen lastEw combine charset out r hne hc hw h
    rw [foldAsEw_plain _ _ _ _ _ _ _ _ _ hc, plain_other _ _ _ _ hw] at h
    exact foldAsEwTail_spec _ _ _ _ _ _ _ _ _ hne h
  · intro cfg fuel lines maxlen lastEw combine charset hc
    rw [foldAsEw_plain _ _ _ _ _ _ _ _ _ hc]
    simp [foldAsEwPlain, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · intro cfg fuel c lines maxlen lastEw combine charset hne hc hw
    rw [foldAsEw_plain _ _ _ _ _ _ _ _ _ hc, plain_wsp _ _ _ _ hne hw]
    simp only [bind, Except.bind]
    unfold foldAsEwTail
    simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · intro cfg fuel toEnc lines maxlen k charset lwe e hne hu
    rw [foldAsEw_comb _ _ _ _ _ _ _ _ hne, hu]
  · intro cfg fuel toEnc lines maxlen k charset lwe u hne hu he
    rw [foldAsEw_comb _ _ _ _ _ _ _ _ hne, hu]
    simp only [he]
    unfold foldAsEwTail
    simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · intro cfg fuel toEnc t lines maxlen lastEw combine charset lwe hne hT ha
    rcases hT with ⟨k, u, rfl, rfl, hu, rfl⟩ | ⟨hc, rfl⟩
    · have hte := any_ne ha
      refine ⟨fun hm => ?_, fun hs hm hf => ?_⟩
      · rw [foldAsEw_comb _ _ _ _ _ _ _ _ hne, hu]
        exact tail_hpe _ _ _ _ _ _ _ (by simp) hte hm
      · rw [foldAsEw_comb _ _ _ _ _ _ _ _ hne, hu]
        exact tail_ok _ _ _ _ _ _ _ (by simp) hte hs hm (by omega)
    · exact ⟨foldAsEw_plain_hpe _ _ _ _ _ _ _ _ _ hne hc ha,
        foldAsEw_plain_ok _ _ _ _ _ _ _ _ _ hne hc ha⟩
  · intro cfg fuel toEnc t lines maxlen lastEw combine charset lwe hne hT hb hm hf
    rcases hT with ⟨k, u, rfl, rfl, hu, rfl⟩ | ⟨hc, rfl⟩
    · rw [foldAsEw_comb _ _ _ _ _ _ _ _ hne, hu]
      exact ewTail_err _ _ _ _ _ _ _ (by simp) hb hm (by omega)
    · exact foldAsEw_plain_err _ _ _ _ _ _ _ _ _ hne hc hb hm hf

end PyLean.TextLibs.Email
