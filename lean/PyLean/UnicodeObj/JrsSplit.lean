import PyLean.UnicodeObj.JrsModel
import PyLean.UnicodeObj.JrsReplace
import PyLean.StrSearch.Replace

/-!
`str.split`, `str.rsplit`, `str.splitlines` and their C-API twins `PyUnicode_Split`,
`PyUnicode_RSplit`, `PyUnicode_Splitlines` (Objects/unicodeobject.c, Objects/stringlib/split.h)
against the documented reading:

* `sep=None`: runs of whitespace (`str.isspace`, `Py_UNICODE_ISSPACE`) are one separator and the
  result has no empty strings; at most `maxsplit` splits, the rest (leading whitespace removed,
  trailing kept) is the last piece; `rsplit` does the same from the right.
* a separator: the pieces between the first (`rsplit`: last) `maxsplit` non-overlapping
  occurrences, all of them for a negative `maxsplit`; an empty separator is
  `ValueError('empty separator')`.
* `splitlines`: lines cut at the documented line boundaries (\n \r \r\n \v \f \x1c \x1d \x1e \x85
  \u2028 \u2029), `\r\n` one boundary, the boundary kept with `keepends`.
* the list holds exact `str` pieces of their canonical kind, `''` and one Latin-1 character as the
  shared singletons, except that a piece covering all of an exact `self` is `self` itself; a `str`
  subclass instance comes back itself only from the shortcut of :10385-10391 (separator longer
  than `self` or of a wider kind), as CPython does (`SplitSubclassNoSelf` is refuted).
-/

namespace PyLean.UnicodeObj.Jrs

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.RepTab PyLean.UnicodeObj.CatFill
open PyLean.StrSearch (splitN findL rfindL rounds Occ findL_eq_none rfindL_eq_none
  not_occ_of_long splitN_ne_nil splitN_noocc splitN_sat splitWs rsplitWs splitWs_sat
  wsBound wsBound_le wsBound_reverse_le wsBound_le_half splitLoop splitChar rsplitLoop
  rsplitCharLoop splitLoop_eq splitChar_eq rsplitCharLoop_eq rsplitLoop_sat rfindL_le
  lineBreak lineBreak_snd_len)

/-! ## The documented reading -/

/-- An object of the result list, read from the docs: the empty singleton for `''`, the cached
`LATIN1` singleton for one character below 256, otherwise a new exact `str` stored in the
canonical kind of its characters. -/
def pieceDoc : Str → TRes
  | [] => .empty
  | [c] => if c < 256 then .latin1 c else .fresh (canonicalKind [c]) [c]
  | u => .fresh (canonicalKind u) u

/-- The whitespace split with at most `n` splits: the leading whitespace is skipped; nothing is
left, no piece; no split left, the rest (trailing whitespace kept) is the last piece; otherwise
the word up to the next whitespace is a piece and the split goes on after it. -/
def wsSplitN (isSp : Nat → Bool) : Nat → Str → List Str
  | 0, s => let t := s.dropWhile isSp; if t = [] then [] else [t]
  | n + 1, s =>
    let t := s.dropWhile isSp
    if t = [] then [] else
      t.takeWhile (fun x => !isSp x) :: wsSplitN isSp n (t.dropWhile (fun x => !isSp x))

/-- The same from the right ("except for splitting from the right, `rsplit()` behaves like
`split()`"): the split of the reversed string, each piece and the list reversed back. -/
def rwsSplitN (isSp : Nat → Bool) (n : Nat) (s : Str) : List Str :=
  ((wsSplitN isSp n s.reverse).map List.reverse).reverse

/-- The split at the last `k` occurrences of `p`, right to left, in string order. -/
def rsplitN (p : Str) : Nat → Str → List Str
  | 0, s => [s]
  | k + 1, s =>
    match rfindL p s with
    | none => [s]
    | some i => rsplitN p k (s.take i) ++ [s.drop (i + p.length)]

/-- The documented outcome of `split(self, sep, maxsplit)` (`rsplit` for `rev`), `sep` already
a `str` or absent. `rounds` reads a negative `maxsplit` as "no limit". The list holds `self`
itself when it is an exact `str` that makes the only piece (no whitespace and at least one split
allowed for `sep=None`; no cut for a separator), or, whatever its type, when a separator longer
than `self` or of a wider kind than `self` makes no cut. -/
def splitDoc (rev : Bool) (sid : Nat) (stp : String) (s : Str) (sep : Option Str) (m : Int) :
    Py (List TRes) :=
  match sep with
  | Option.none =>
    let n := rounds m s
    if stp = "str" ∧ 0 < n ∧ s ≠ [] ∧ (∀ x ∈ s, isSpace x = false) then .ok [.same sid]
    else .ok ((if rev then rwsSplitN isSpace n s else wsSplitN isSpace n s).map pieceDoc)
  | some t =>
    if t = [] then .error (.valueError "empty separator")
    else
      let ps := if rev then rsplitN t (rounds m s) s else splitN t (rounds m s) s
      if ps = [s] ∧ (stp = "str" ∨ s.length < t.length ∨
          (canonicalKind s).width < (canonicalKind t).width) then .ok [.same sid]
      else .ok (ps.map pieceDoc)

/-- The line boundaries of the `str.splitlines` docs table. -/
def docLinebreak (c : Nat) : Bool := [10, 11, 12, 13, 28, 29, 30, 0x85, 0x2028, 0x2029].contains c

/-- The documented outcome of `splitlines(keepends)`: the lines, cut at the documented boundaries
(`\r\n` one boundary, kept with `keepends`), `self` itself when it is an exact `str` that is its
only line. -/
def splitlinesDoc (sid : Nat) (stp : String) (s : Str) (keepends : Bool) : List TRes :=
  let ps := StrSearch.splitlines docLinebreak keepends s
  if stp = "str" ∧ ps = [s] then [.same sid] else ps.map pieceDoc

/-! ## Pieces -/

theorem strNew_eq (u : Str) : strNew u = pieceDoc u := by
  match u with
  | [] => rfl
  | [c] =>
    simp only [strNew, pieceDoc]
    split
    · rfl
    · simp [canonicalKind, maxCharOf]
  | _ :: _ :: _ => rfl

theorem pieceObjs_sub (sid : Nat) (ps : List Str) :
    pieceObjs sid (ps.map Piece.sub) = ps.map pieceDoc := by
  simp only [pieceObjs, List.map_map]
  congr 1; funext u; exact strNew_eq u

/-! ## Whitespace -/

theorem head_not_sp {isSp : Nat → Bool} {s cs : Str} {c : Nat} (h : s.dropWhile isSp = c :: cs) :
    isSp c = false := by
  have := List.head_dropWhile_not isSp (l := s) (by rw [h]; simp)
  simp only [h, List.head_cons] at this
  simpa using this

theorem splitWs_eq_N (isSp : Nat → Bool) : ∀ (n : Nat) (s : Str),
    splitWs isSp (n : Int) s = wsSplitN isSp n s := by
  intro n
  induction n with
  | zero =>
    intro s
    rw [splitWs]; simp [wsSplitN]
  | succ n ih =>
    intro s
    rw [splitWs]
    simp only [show ((n + 1 : Nat) : Int) > 0 by omega, ↓reduceIte, wsSplitN]
    split
    · next h => simp [h]
    · next c cs h =>
      have hc := head_not_sp h
      rw [h, if_neg (by simp)]
      simp only [List.takeWhile_cons, List.dropWhile_cons, hc, Bool.not_false, ↓reduceIte]
      congr 1
      rw [show ((n + 1 : Nat) : Int) - 1 = (n : Int) by omega]
      exact ih _

theorem dw_nil_iff (p : Nat → Bool) : ∀ l : Str, l.dropWhile p = [] ↔ ∀ x ∈ l, p x = true
  | [] => by simp
  | y :: ys => by
    by_cases hy : p y = true
    · rw [List.dropWhile_cons_of_pos hy, dw_nil_iff p ys]
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hy
        · exact h x hx
      · intro h x hx; exact h x (List.mem_cons_of_mem y hx)
    · rw [List.dropWhile_cons_of_neg hy]
      constructor
      · intro h; cases h
      · intro h; exact absurd (h y (by simp)) hy

theorem splitWs_pos_nil {isSp : Nat → Bool} {mc : Int} {rest : Str} (hm : mc > 0)
    (h : rest.dropWhile isSp = []) : splitWs isSp mc rest = [] := by
  rw [splitWs, if_pos hm]
  split
  · rfl
  · next c cs h' => rw [h] at h'; cases h'

theorem splitWs_pos_cons {isSp : Nat → Bool} {mc : Int} {rest cs : Str} {c : Nat} (hm : mc > 0)
    (h : rest.dropWhile isSp = c :: cs) : splitWs isSp mc rest =
      (c :: cs.takeWhile (fun x => !isSp x)) :: splitWs isSp (mc - 1) (cs.dropWhile (fun x => !isSp x)) := by
  rw [splitWs, if_pos hm]
  split
  · next h' => rw [h] at h'; cases h'
  · next c' cs' h' => rw [h] at h'; obtain ⟨rfl, rfl⟩ := List.cons.inj h'; rfl

theorem splitWs_nonpos {isSp : Nat → Bool} {mc : Int} {rest : Str} (hm : ¬ mc > 0) :
    splitWs isSp mc rest = if rest.dropWhile isSp = [] then [] else [rest.dropWhile isSp] := by
  rw [splitWs, if_neg hm]

theorem splitWsM_pos_nil {isSp : Nat → Bool} {exact : Bool} {len : Nat} {mc : Int} {i : Nat}
    {rest : Str} (hm : mc > 0) (h : rest.dropWhile isSp = []) :
    splitWsM isSp exact len mc i rest = [] := by
  rw [splitWsM, if_pos hm]
  split
  · rfl
  · next c cs h' => rw [h] at h'; cases h'

theorem splitWsM_pos_cons {isSp : Nat → Bool} {exact : Bool} {len : Nat} {mc : Int} {i : Nat}
    {rest cs : Str} {c : Nat} (hm : mc > 0) (h : rest.dropWhile isSp = c :: cs) :
    splitWsM isSp exact len mc i rest =
      if i + (rest.length - (c :: cs).length) = 0 ∧ cs.dropWhile (fun x => !isSp x) = [] ∧
          exact = true then [Piece.whole]
      else .sub (c :: cs.takeWhile (fun x => !isSp x)) :: splitWsM isSp exact len (mc - 1)
        (i + (rest.length - (c :: cs).length) + (c :: cs.takeWhile (fun x => !isSp x)).length)
        (cs.dropWhile (fun x => !isSp x)) := by
  rw [splitWsM, if_pos hm]
  split
  · next h' => rw [h] at h'; cases h'
  · next c' cs' h' => rw [h] at h'; obtain ⟨rfl, rfl⟩ := List.cons.inj h'; rfl

theorem splitWsM_nonpos {isSp : Nat → Bool} {exact : Bool} {len : Nat} {mc : Int} {i : Nat}
    {rest : Str} (hm : ¬ mc > 0) :
    splitWsM isSp exact len mc i rest =
      if rest.dropWhile isSp = [] then [] else [.sub (rest.dropWhile isSp)] := by
  rw [splitWsM, if_neg hm]

/-- The whole-object test of `split_whitespace` (`j == 0 && i == str_len`, split.h:74) holds
exactly at the start of a non-empty `self` with no whitespace, when a split is allowed. -/
theorem splitWsM_eq (isSp : Nat → Bool) (exact : Bool) (len : Nat) :
    ∀ (rest : Str) (mc : Int) (i : Nat), splitWsM isSp exact len mc i rest =
      if exact = true ∧ i = 0 ∧ 0 < mc ∧ rest ≠ [] ∧ (∀ x ∈ rest, isSp x = false) then
        [Piece.whole]
      else (splitWs isSp mc rest).map Piece.sub := by
  intro rest
  induction rest using (measure List.length).wf.induction with
  | _ rest ih =>
    intro mc i
    by_cases hm : mc > 0
    · rcases hd : rest.dropWhile isSp with _ | ⟨c, cs⟩
      · rw [splitWsM_pos_nil hm hd, splitWs_pos_nil hm hd]
        have : ¬ (rest ≠ [] ∧ ∀ x ∈ rest, isSp x = false) := by
          rintro ⟨hne, hall⟩
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil rest hne
          have := (dw_nil_iff isSp rest).mp hd x hx
          rw [hall x hx] at this; cases this
        rw [if_neg (fun h => this ⟨h.2.2.2.1, h.2.2.2.2⟩)]; rfl
      · rw [splitWsM_pos_cons hm hd, splitWs_pos_cons hm hd]
        have hc := head_not_sp hd
        have hsuf := List.dropWhile_suffix (l := rest) isSp
        rw [hd] at hsuf
        have hlen := hsuf.length_le
        simp only [List.length_cons] at hlen
        have hrec : splitWsM isSp exact len (mc - 1)
            (i + (rest.length - (c :: cs).length) + (c :: cs.takeWhile (fun x => !isSp x)).length)
            (cs.dropWhile (fun x => !isSp x)) =
            (splitWs isSp (mc - 1) (cs.dropWhile (fun x => !isSp x))).map Piece.sub := by
          rw [ih _ (show (cs.dropWhile (fun x => !isSp x)).length < rest.length by
            have := StrSearch.dropWhile_length_le (fun x => !isSp x) cs; omega)]
          rw [if_neg]
          rintro ⟨-, h0, -⟩
          simp only [List.length_cons] at h0
          omega
        rw [hrec]
        -- the two whole-object tests agree
        have key : (i + (rest.length - (c :: cs).length) = 0 ∧
            cs.dropWhile (fun x => !isSp x) = [] ∧ exact = true) ↔
            (exact = true ∧ i = 0 ∧ 0 < mc ∧ rest ≠ [] ∧ ∀ x ∈ rest, isSp x = false) := by
          constructor
          · rintro ⟨h0, hdw, he⟩
            have hrest : rest = c :: cs :=
              (hsuf.eq_of_length (by simp only [List.length_cons] at h0 ⊢; omega)).symm
            refine ⟨he, by simp only [List.length_cons] at h0; omega, hm, by rw [hrest]; simp, ?_⟩
            rw [hrest]
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hc
            · have := (dw_nil_iff _ cs).mp hdw x hx
              simpa using this
          · rintro ⟨he, hi, -, hne, hall⟩
            have hrest : rest.dropWhile isSp = rest := by
              cases rest with
              | nil => exact absurd rfl hne
              | cons y ys => exact List.dropWhile_cons_of_neg (by rw [hall y (by simp)]; simp)
            rw [hd] at hrest
            subst hrest
            refine ⟨by simp [hi], ?_, he⟩
            rw [dw_nil_iff]
            intro x hx
            have := hall x (by simp [hx])
            simp [this]
        by_cases hk : exact = true ∧ i = 0 ∧ 0 < mc ∧ rest ≠ [] ∧ ∀ x ∈ rest, isSp x = false
        · rw [if_pos (key.mpr hk), if_pos hk]
        · rw [if_neg (fun h => hk (key.mp h)), if_neg hk]
          simp
    · rw [splitWsM_nonpos hm, splitWs_nonpos hm,
        if_neg (show ¬ (exact = true ∧ i = 0 ∧ 0 < mc ∧ rest ≠ [] ∧ ∀ x ∈ rest, isSp x = false) from
          fun h => absurd h.2.2.1 (by omega))]
      by_cases hr : rest.dropWhile isSp = [] <;> simp [hr]

theorem wsMaxcount_eq (len : Nat) (m : Int) : wsMaxcount len m = StrSearch.strWsMaxcount len m := rfl

/-- The default `maxcount` of a whitespace split covers every word, from either end. -/
theorem wsMaxcount_bound (isSp : Nat → Bool) (s : Str) {m : Int} (hm : m < 0) :
    (wsBound isSp s : Int) ≤ wsMaxcount s.length m ∧
      (wsBound isSp s.reverse : Int) ≤ wsMaxcount s.length m := by
  have h1 := wsBound_le_half isSp s
  have h2 := wsBound_reverse_le isSp s
  have hd : ((s.length + 1) / 2 : Nat) ≤ wsMaxcount s.length m := by
    simp only [wsMaxcount, hm, ↓reduceIte]
    rcases hl : s.length with _ | n
    · decide
    · rw [show ((n + 1 : Nat) : Int) - 1 = (n : Int) by omega, Int.tdiv_eq_ediv_of_nonneg (by omega)]
      omega
  omega

theorem wsMaxcount_pos (s : Str) (m : Int) (hm : m < 0) : 0 < wsMaxcount s.length m := by
  simp only [wsMaxcount, hm, ↓reduceIte]
  rcases s.length with _ | n
  · decide
  · rw [show ((n + 1 : Nat) : Int) - 1 = (n : Int) by omega, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega

/-- `splitWs` with the computed `maxcount` is the documented split with `rounds` splits. -/
theorem splitWs_rounds (isSp : Nat → Bool) (s t : Str) (ht : t.length = s.length)
    (hb : ∀ m : Int, m < 0 → (wsBound isSp t : Int) ≤ wsMaxcount s.length m) (m : Int) :
    splitWs isSp (wsMaxcount s.length m) t = wsSplitN isSp (rounds m s) t := by
  unfold rounds
  by_cases hm : m < 0
  · rw [if_pos hm, ← splitWs_eq_N]
    apply splitWs_sat isSp t _ _ (hb m hm)
    have := wsBound_le isSp t; omega
  · rw [if_neg hm, ← splitWs_eq_N]
    simp only [wsMaxcount, hm, ↓reduceIte]
    congr 1; omega

theorem rounds_pos_iff (s : Str) (m : Int) (hs : s ≠ []) :
    0 < wsMaxcount s.length m ↔ 0 < rounds m s := by
  unfold rounds
  by_cases hm : m < 0
  · simp only [hm, ↓reduceIte]
    exact ⟨fun _ => by omega, fun _ => wsMaxcount_pos s m hm⟩
  · simp only [wsMaxcount, hm, ↓reduceIte]; omega

theorem splitCore_none (rev : Bool) (sid : Nat) (stp : String) (s : Str) (m : Int) :
    splitCore rev sid stp s Option.none m = splitDoc rev sid stp s Option.none m := by
  simp only [splitCore, splitDoc, pure, Except.pure]
  congr 1
  have hcond : (stp == "str") = true ∧ 0 < wsMaxcount s.length m ∧ s ≠ [] ∧
      (∀ x ∈ s, isSpace x = false) ↔
      stp = "str" ∧ 0 < rounds m s ∧ s ≠ [] ∧ (∀ x ∈ s, isSpace x = false) := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨by simpa using h1, (rounds_pos_iff s m h3).mp h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨by simpa using h1, (rounds_pos_iff s m h3).mpr h2, h3, h4⟩
  cases rev with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [splitWsM_eq]
    have hb := splitWs_rounds isSpace s s rfl (fun m hm => (wsMaxcount_bound isSpace s hm).1) m
    by_cases hc : stp = "str" ∧ 0 < rounds m s ∧ s ≠ [] ∧ (∀ x ∈ s, isSpace x = false)
    · have := hcond.mpr hc
      rw [if_pos ⟨this.1, rfl, this.2.1, this.2.2⟩, if_pos hc]; rfl
    · rw [if_neg (fun h => hc (hcond.mp ⟨h.1, h.2.2.1, h.2.2.2⟩)), if_neg hc, pieceObjs_sub, hb]
  | true =>
    simp only [↓reduceIte, rsplitWsM]
    rw [splitWsM_eq]
    have hb := splitWs_rounds isSpace s s.reverse (by simp)
      (fun m hm => (wsMaxcount_bound isSpace s hm).2) m
    have hrev : (s.reverse ≠ [] ∧ ∀ x ∈ s.reverse, isSpace x = false) ↔
        (s ≠ [] ∧ ∀ x ∈ s, isSpace x = false) := by
      simp [List.mem_reverse]
    by_cases hc : stp = "str" ∧ 0 < rounds m s ∧ s ≠ [] ∧ (∀ x ∈ s, isSpace x = false)
    · have := hcond.mpr hc
      rw [if_pos ⟨this.1, rfl, this.2.1, hrev.mpr this.2.2⟩, if_pos hc]; rfl
    · rw [if_neg (fun h => hc (hcond.mp ⟨h.1, h.2.2.1, hrev.mp h.2.2.2⟩)), if_neg hc, hb]
      simp only [List.map_map, rwsSplitN, List.map_reverse, pieceObjs, Function.comp_def]
      try apply congrArg Except.ok
      apply congrArg List.reverse
      apply List.map_congr_left
      intro u _
      exact strNew_eq _

/-! ## A separator -/

theorem width_pos (k : Kind) : 1 ≤ k.width := by cases k <;> decide

theorem canonicalKind_nil : canonicalKind ([] : Str) = .ascii := rfl

theorem noocc_of_width {s t : Str} (h : (canonicalKind s).width < (canonicalKind t).width) :
    ∀ j, ¬ Occ s t j := by
  apply mcv_noocc
  unfold maxCharValue
  revert h
  cases canonicalKind s <;> cases canonicalKind t <;> decide

theorem rsplitN_noocc {p s : Str} (h : ∀ j, ¬ Occ s p j) (k : Nat) : rsplitN p k s = [s] := by
  cases k with
  | zero => rfl
  | succ k => simp [rsplitN, rfindL_eq_none.mpr h]

theorem rsplitLoop_eqN {sep : Str} (hp : sep ≠ []) :
    ∀ (mc : Int) (s : Str), (rsplitLoop sep mc s).reverse = rsplitN sep mc.toNat s := by
  intro mc s
  induction s using (measure List.length).wf.induction generalizing mc with
  | _ s ih =>
    rw [rsplitLoop]
    by_cases hm : mc > 0
    · simp only [hm, hp, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      obtain ⟨k, hk⟩ : ∃ k, mc.toNat = k + 1 := ⟨mc.toNat - 1, by omega⟩
      rw [hk, rsplitN]
      split
      · next pos hf =>
        try simp only [hf]
        rw [List.reverse_cons, ih _ (show (s.take pos).length < s.length by
          have := rfindL_le hf
          have : sep.length ≥ 1 := List.length_pos_iff.mpr hp
          simp; omega), show (mc - 1).toNat = k by omega]
      · next hf => simp [hf]
    · simp only [hm, false_and, ↓reduceIte]
      rw [show mc.toNat = 0 by omega]; rfl

theorem rsplitN_ne_nil (p : Str) (k : Nat) (s : Str) : rsplitN p k s ≠ [] := by
  cases k with
  | zero => simp [rsplitN]
  | succ k =>
    cases hf : rfindL p s with
    | none => simp [rsplitN, hf]
    | some i => simp [rsplitN, hf]

theorem rsplitN_len1 {p s : Str} {k : Nat} : (rsplitN p k s).length = 1 ↔ rsplitN p k s = [s] := by
  constructor
  · intro h
    cases k with
    | zero => rfl
    | succ k =>
      cases hf : rfindL p s with
      | none => simp [rsplitN, hf]
      | some i =>
        exfalso
        simp only [rsplitN, hf, List.length_append, List.length_cons, List.length_nil] at h
        have := List.length_pos_iff.mpr (rsplitN_ne_nil p k (s.take i))
        omega
  · intro h; rw [h]; rfl

theorem splitN_len1 {p s : Str} {k : Nat} : (splitN p k s).length = 1 ↔ splitN p k s = [s] := by
  constructor
  · intro h
    cases k with
    | zero => rfl
    | succ k =>
      cases hf : findL p s with
      | none => simp [splitN, hf]
      | some i =>
        exfalso
        simp only [splitN, hf, List.length_cons] at h
        have := List.length_pos_iff.mpr (splitN_ne_nil p k (s.drop (i + p.length)))
        omega
  · intro h; rw [h]; rfl

theorem sepMaxcount_neg {sl tl : Nat} {m : Int} (hm : m < 0) (ht : tl ≠ 0) :
    sepMaxcount sl tl m = ((sl / tl + 1 : Nat) : Int) := by
  unfold sepMaxcount
  rw [if_pos hm]
  dsimp only
  rw [if_neg ht]
  generalize sl / tl = q
  rw [if_neg (by omega)]
  omega

/-- The separator `maxcount` (:10379-10384) and `rounds` give the same pieces, left to right. -/
theorem splitLoop_rounds {t : Str} (ht : t ≠ []) (s : Str) (m : Int) :
    splitLoop t (sepMaxcount s.length t.length m) s = splitN t (rounds m s) s := by
  have hpl : t.length ≥ 1 := List.length_pos_iff.mpr ht
  rw [splitLoop_eq ht]
  unfold rounds
  by_cases hm : m < 0
  · rw [sepMaxcount_neg hm (by omega), if_pos hm, Int.toNat_natCast]
    have hd := StrSearch.div_succ_le (a := s.length) hpl
    rw [splitN_sat ht _ s (by omega), splitN_sat ht (s.length + 1) s (by omega)]
  · simp only [sepMaxcount, hm, ↓reduceIte]

/-- The same from the right. -/
theorem rsplitLoop_rounds {t : Str} (ht : t ≠ []) (s : Str) (m : Int) :
    (rsplitLoop t (sepMaxcount s.length t.length m) s).reverse = rsplitN t (rounds m s) s := by
  have hpl : t.length ≥ 1 := List.length_pos_iff.mpr ht
  unfold rounds
  by_cases hm : m < 0
  · have hd := StrSearch.div_succ_le (a := s.length) hpl
    rw [if_pos hm, show s.length + 1 = ((s.length + 1 : Nat) : Int).toNat by omega,
      ← rsplitLoop_eqN ht, sepMaxcount_neg hm (by omega)]
    congr 1
    apply rsplitLoop_sat ht <;> omega
  · rw [if_neg hm, ← rsplitLoop_eqN ht]
    simp only [sepMaxcount, hm, ↓reduceIte]

theorem withWhole_map (exact : Bool) (s : Str) (L : List Str) (h : L.length = 1 ↔ L = [s]) (sid : Nat) :
    pieceObjs sid (withWhole exact L) =
      if L = [s] ∧ exact = true then [.same sid] else L.map pieceDoc := by
  unfold withWhole
  by_cases hc : L = [s] ∧ exact = true
  · rw [if_pos ⟨h.mpr hc.1, hc.2⟩, if_pos hc]; rfl
  · rw [if_neg (fun h' => hc ⟨h.mp h'.1, h'.2⟩), if_neg hc, pieceObjs_sub]

theorem stringlibSplitM_eq {t : Str} (ht : t ≠ []) (exact : Bool) (s : Str) (m : Int) :
    stringlibSplitM exact s t (sepMaxcount s.length t.length m) =
      .ok (withWhole exact (splitN t (rounds m s) s)) := by
  have hlen : t.length ≠ 0 := by simpa using ht
  unfold stringlibSplitM
  rw [if_neg hlen]
  by_cases h1 : t.length = 1
  · rw [if_pos h1]
    obtain ⟨c, rfl⟩ : ∃ c, t = [c] := by
      match t, h1 with
      | [c], _ => exact ⟨c, rfl⟩
    simp only [List.getD_cons_zero, splitChar_eq, splitLoop_rounds ht s m]
  · rw [if_neg h1, splitLoop_rounds ht s m]

theorem stringlibRSplitM_eq {t : Str} (ht : t ≠ []) (exact : Bool) (s : Str) (m : Int) :
    stringlibRSplitM exact s t (sepMaxcount s.length t.length m) =
      .ok (withWhole exact (rsplitN t (rounds m s) s).reverse).reverse := by
  have hlen : t.length ≠ 0 := by simpa using ht
  unfold stringlibRSplitM
  rw [if_neg hlen]
  by_cases h1 : t.length = 1
  · rw [if_pos h1]
    obtain ⟨c, rfl⟩ : ∃ c, t = [c] := by
      match t, h1 with
      | [c], _ => exact ⟨c, rfl⟩
    simp only [List.getD_cons_zero, rsplitCharLoop_eq, ← rsplitLoop_rounds ht s m, List.reverse_reverse]
  · rw [if_neg h1, ← rsplitLoop_rounds ht s m, List.reverse_reverse]

theorem splitCore_some (rev : Bool) (sid : Nat) (stp : String) (s t : Str) (m : Int) :
    splitCore rev sid stp s (some t) m = splitDoc rev sid stp s (some t) m := by
  simp only [splitCore, splitDoc]
  by_cases ht : t = []
  · subst ht
    have h1 := width_pos (canonicalKind s)
    have hn : ¬ ((canonicalKind s).width < (canonicalKind ([] : Str)).width ∨
        s.length < ([] : Str).length) := by
      rw [canonicalKind_nil]
      rintro (h | h)
      · have hw : Kind.width .ascii = 1 := rfl
        rw [hw] at h; omega
      · simp at h
    rw [if_neg hn, if_pos rfl]
    cases rev <;> simp [stringlibSplitM, stringlibRSplitM, bind, Except.bind]
  rw [if_neg ht]
  by_cases hsc : (canonicalKind s).width < (canonicalKind t).width ∨ s.length < t.length
  · rw [if_pos hsc]
    have hno : ∀ j, ¬ Occ s t j := by
      rcases hsc with h | h
      · exact noocc_of_width h
      · exact not_occ_of_long h
    have hps : (if rev then rsplitN t (rounds m s) s else splitN t (rounds m s) s) = [s] := by
      cases rev
      · exact splitN_noocc hno _
      · exact rsplitN_noocc hno _
    rw [if_pos ⟨hps, by rcases hsc with h | h <;> simp [h]⟩]; rfl
  rw [if_neg hsc]
  have hex : ∀ L : List Str, (L = [s] ∧ (stp == "str") = true) ↔
      (L = [s] ∧ (stp = "str" ∨ s.length < t.length ∨
        (canonicalKind s).width < (canonicalKind t).width)) := by
    intro L
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl (by simpa using h2)⟩
    · rintro ⟨h1, h2 | h2 | h2⟩
      · exact ⟨h1, by simpa using h2⟩
      · exact absurd (Or.inr h2) hsc
      · exact absurd (Or.inl h2) hsc
  cases rev with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, stringlibSplitM_eq ht, bind, Except.bind, pure,
      Except.pure]
    rw [withWhole_map (stp == "str") s _ splitN_len1 sid]
    by_cases hc : splitN t (rounds m s) s = [s] ∧ (stp == "str") = true
    · rw [if_pos hc, if_pos ((hex _).mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc ((hex _).mpr h))]
  | true =>
    simp only [↓reduceIte, stringlibRSplitM_eq ht, bind, Except.bind, pure, Except.pure]
    have hrev : ∀ L : List Str,
        (withWhole (stp == "str") L.reverse).reverse = withWhole (stp == "str") L := by
      intro L
      unfold withWhole
      by_cases hc : L.length = 1 ∧ (stp == "str") = true
      · rw [if_pos (by simpa using hc), if_pos hc]; rfl
      · rw [if_neg (by simpa using hc), if_neg hc, List.map_reverse, List.reverse_reverse]
    rw [hrev, withWhole_map (stp == "str") s _ rsplitN_len1 sid]
    by_cases hc : rsplitN t (rounds m s) s = [s] ∧ (stp == "str") = true
    · rw [if_pos hc, if_pos ((hex _).mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc ((hex _).mpr h))]

theorem splitCore_doc (rev : Bool) (sid : Nat) (stp : String) (s : Str) (sep : Option Str) (m : Int) :
    splitCore rev sid stp s sep m = splitDoc rev sid stp s sep m := by
  cases sep with
  | none => exact splitCore_none rev sid stp s m
  | some t => exact splitCore_some rev sid stp s t m

/-! ## Line boundaries -/

/-- `BLOOM_LINEBREAK` (the ASCII table below 128, the bloom mask and `_PyUnicode_IsLinebreak`
above) accepts exactly the documented boundaries. -/
theorem bloomLinebreak_eq : bloomLinebreak = docLinebreak := by
  funext ch
  unfold bloomLinebreak docLinebreak
  by_cases h : ch < 128
  · simp only [h, ↓reduceIte, asciiLinebreak]
    rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · simp only [h, ↓reduceIte]
    by_cases hc : ch = 133 ∨ ch = 8232 ∨ ch = 8233
    · rcases hc with rfl | rfl | rfl <;> decide
    · have h1 : isLinebreak ch = false := by
        rw [Bool.eq_false_iff]
        simp only [isLinebreak, Tables.linebreak, ne_eq, List.contains_iff_mem, List.mem_cons,
          List.not_mem_nil, or_false]
        omega
      have h2 : [10, 11, 12, 13, 28, 29, 30, 0x85, 0x2028, 0x2029].contains ch = false := by
        rw [Bool.eq_false_iff]
        simp only [ne_eq, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
        omega
      rw [h1, h2, Bool.and_false]

theorem lineBreak_parts (f : Nat → Bool) (k : Bool) (s : Str) :
    ∃ mid, s = (lineBreak f k s).1 ++ mid ++ (lineBreak f k s).2 := by
  have hs := List.takeWhile_append_dropWhile (p := fun x => !f x) (l := s)
  unfold lineBreak
  split
  · next h => exact ⟨[], by rw [h] at hs; simpa using hs.symm⟩
  · next c cs h =>
    rw [h] at hs
    split
    · next hc =>
      obtain ⟨h13, h10⟩ := hc
      obtain ⟨cs', rfl⟩ : ∃ cs', cs = 10 :: cs' := by
        match cs, h10 with
        | 10 :: cs', _ => exact ⟨cs', rfl⟩
      subst h13
      cases k
      · exact ⟨[13, 10], by simpa using hs.symm⟩
      · exact ⟨[], by simpa using hs.symm⟩
    · cases k
      · exact ⟨[c], by simpa using hs.symm⟩
      · exact ⟨[], by simpa using hs.symm⟩

theorem splitlinesM_eq (exact keepends : Bool) (len : Nat) :
    ∀ (rest : Str) (j : Nat), splitlinesM exact keepends len j rest =
      if exact = true ∧ j = 0 ∧ rest ≠ [] ∧ (lineBreak bloomLinebreak keepends rest).1.length = len
      then [Piece.whole]
      else (StrSearch.splitlines bloomLinebreak keepends rest).map Piece.sub := by
  intro rest
  induction rest using (measure List.length).wf.induction with
  | _ rest ih =>
    intro j
    rw [splitlinesM, StrSearch.splitlines]
    by_cases hr : rest = []
    · subst hr; simp
    rw [dif_neg hr, dif_neg hr]
    dsimp only
    have hl := lineBreak_snd_len bloomLinebreak keepends hr
    rw [ih _ hl]
    rw [if_neg (show ¬ (exact = true ∧ j + (rest.length - (lineBreak bloomLinebreak keepends rest).2.length) = 0 ∧ _) by
      rintro ⟨-, h0, -⟩; omega)]
    by_cases hc : j = 0 ∧ (lineBreak bloomLinebreak keepends rest).1.length = len ∧ exact = true
    · rw [if_pos hc, if_pos ⟨hc.2.2, hc.1, hr, hc.2.1⟩]
    · rw [if_neg hc, if_neg (fun h => hc ⟨h.2.1, h.2.2.2, h.1⟩)]
      rfl

theorem splitlines_one (f : Nat → Bool) (k : Bool) (s : Str) :
    (s ≠ [] ∧ (lineBreak f k s).1.length = s.length) ↔ StrSearch.splitlines f k s = [s] := by
  constructor
  · rintro ⟨hs, hl⟩
    obtain ⟨mid, hm⟩ := lineBreak_parts f k s
    have hlen := congrArg List.length hm
    simp only [List.length_append] at hlen
    have h2 : (lineBreak f k s).2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hmid : mid = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h2, hmid] at hm
    simp only [List.append_nil] at hm
    rw [StrSearch.splitlines, dif_neg hs, h2, ← hm, StrSearch.splitlines]
    simp
  · intro h
    by_cases hs : s = []
    · subst hs; rw [StrSearch.splitlines] at h; simp at h
    rw [StrSearch.splitlines, dif_neg hs] at h
    obtain ⟨h1, -⟩ := List.cons.inj h
    exact ⟨hs, by rw [h1]⟩

theorem splitlinesCore_doc (sid : Nat) (stp : String) (s : Str) (keepends : Bool) :
    splitlinesCore sid stp s keepends = splitlinesDoc sid stp s keepends := by
  unfold splitlinesCore splitlinesDoc
  rw [splitlinesM_eq, ← bloomLinebreak_eq]
  by_cases hc : stp = "str" ∧ StrSearch.splitlines bloomLinebreak keepends s = [s]
  · have := (splitlines_one bloomLinebreak keepends s).mpr hc.2
    rw [if_pos ⟨by simpa using hc.1, rfl, this.1, this.2⟩, if_pos hc]; rfl
  · rw [if_neg (fun h => hc ⟨by simpa using h.1,
      (splitlines_one bloomLinebreak keepends s).mp ⟨h.2.2.1, h.2.2.2⟩⟩), if_neg hc, pieceObjs_sub]

/-! ## The rows -/

/-- The documented outcome of `str.split` (`rsplit` for `rev`). -/
def unicodeSplitDoc (rev : Bool) (sid : Nat) (stp : String) (s : Str) (sep : MArg)
    (maxsplit : Option Arg) : Py (List TRes) :=
  match (match maxsplit with | Option.none => (.ok (-1) : Py Int) | some a => argSsizeObj a) with
  | .error e => .error e
  | .ok m =>
    match sep with
    | .none => splitDoc rev sid stp s Option.none m
    | .str _ _ t => splitDoc rev sid stp s (some t) m
    | .other tp => .error (.typeError s!"must be str or None, not {tpCut 100 tp}")

theorem unicodeSplitCore_doc (rev : Bool) (sid : Nat) (stp : String) (s : Str) (sep : MArg)
    (maxsplit : Option Arg) :
    unicodeSplitCore rev sid stp s sep maxsplit = unicodeSplitDoc rev sid stp s sep maxsplit := by
  unfold unicodeSplitCore unicodeSplitDoc
  cases maxsplit with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure]
    cases sep <;> simp [splitCore_doc] <;> rfl
  | some a =>
    simp only [bind, Except.bind, pure, Except.pure]
    cases argSsizeObj a with
    | error e => rfl
    | ok m => cases sep <;> simp [splitCore_doc] <;> rfl

/-- `str.split(sep=None, maxsplit=-1)` (`unicode_split_impl`, :12901-12913, its clinic wrapper,
clinic/unicodeobject.c.h:1264-1331, and `split`, :10335-10424, with the loops of
stringlib/split.h), for every `self` (exact or a subclass instance, of any kind), every `sep` and
every `maxsplit`: `maxsplit` goes through `__index__` and `PyLong_AsSsize_t` first (their
exception); then a `sep` that is neither `None` nor a `str` is `TypeError('must be str or None, not
T')` (`%.100s` of its type name); otherwise `splitDoc`: for `None` the whitespace split (runs of
`str.isspace` characters are one separator, no empty strings, at most `maxsplit` splits and the
rest with its leading whitespace removed as the last piece; all for a negative `maxsplit`); an
empty `sep` is `ValueError('empty separator')`; else the pieces between the first `maxsplit`
non-overlapping occurrences of `sep`. Pieces are new exact `str` of their canonical kind (`''` and
one Latin-1 character the singletons); an exact `self` that is the only piece comes back itself
(for `None` only if a split was allowed: `'ab'.split(None, 0)[0]` is a copy); a subclass instance
comes back itself exactly when `sep` is longer than it or of a wider kind (:10385-10391), and as
an exact copy otherwise.

No hypothesis. Wrong functions this rejects, each checked on 3.15.2 (`jrs_split` difftest and
scratch probe): copying an exact `self` that is not cut (`'ab'.split('x')[0] is s`); returning a
subclass instance on a no-cut search (`type(S('ab').split('x')[0]) is str`) or copying it on the
shortcut (`type(S('ab').split('abc')[0]) is S`); returning `self` for `split(None, 0)`
(`'ab'.split(None, 0)[0] is not s`); reading `maxsplit=0` as no limit
(`'a,b'.split(',', 0) == ['a,b']`); returning `[s]` for an empty separator (`ValueError`); checking
`sep` before `maxsplit` (`'a'.split(1, 'x')` raises the `__index__` TypeError). -/
def UnicodeSplitExact : Prop :=
  ∀ (sid : Nat) (stp : String) (s : Str) (sep : MArg) (maxsplit : Option Arg),
    unicodeSplit sid stp s sep maxsplit = unicodeSplitDoc false sid stp s sep maxsplit

theorem unicodeSplitExact_proven : UnicodeSplitExact :=
  fun sid stp s sep m => unicodeSplitCore_doc false sid stp s sep m

/-- `str.rsplit(sep=None, maxsplit=-1)` (`unicode_rsplit_impl`, :13081-13093, its clinic wrapper,
clinic/unicodeobject.c.h:1390-1457, and `rsplit`, :10427-10516), for every `self`, `sep` and
`maxsplit`: as `str.split`, but splitting from the right: for `None` the whitespace split of the
reversed string read back (`rwsSplitN`: the rest keeps its leading whitespace and loses its
trailing whitespace), for a separator the pieces between the last `maxsplit`
non-overlapping occurrences found right to left (`rsplitN`, by `rfindL`), in string order; the
same identity rules (an exact `self` that is the only piece is itself; a subclass instance is
itself only on the shortcut of :10477-10483).

No hypothesis. Wrong functions this rejects, each checked on 3.15.2: splitting at the first
occurrences (`'a,b,c'.rsplit(',', 1) == ['a,b', 'c']`; `'aaa'.rsplit('aa') == ['a', '']`);
stripping the rest on both sides (`' a b '.rsplit(None, 1) == [' a', 'b']`); returning a subclass
instance on a no-cut search (`type(S('ab').rsplit('x')[0]) is str`) or copying it on the shortcut
(`type(S('ab').rsplit('abc')[0]) is S`); copying an exact `self` (`'ab'.rsplit()[0] is s`). -/
def UnicodeRSplitExact : Prop :=
  ∀ (sid : Nat) (stp : String) (s : Str) (sep : MArg) (maxsplit : Option Arg),
    unicodeRSplit sid stp s sep maxsplit = unicodeSplitDoc true sid stp s sep maxsplit

theorem unicodeRSplitExact_proven : UnicodeRSplitExact :=
  fun sid stp s sep m => unicodeSplitCore_doc true sid stp s sep m

/-- The documented outcome of `PyUnicode_Split(s, sep, maxsplit)` (`PyUnicode_RSplit` for `rev`):
`s`, then `sep` unless it is `NULL`, must be `str` (any subclass); `NULL` splits on whitespace. -/
def pyUnicodeSplitDoc (rev : Bool) (s : CmpApi.CObj) (sep : Option CmpApi.CObj) (maxsplit : Int) :
    Py (List TRes) :=
  match s, sep with
  | .other _ _ fq, _ => .error (.typeError s!"must be str, not {fq}")
  | .str .., some (.other _ _ fq) => .error (.typeError s!"must be str, not {fq}")
  | .str sid stp v, Option.none => splitDoc rev sid stp v Option.none maxsplit
  | .str sid stp v, some (.str _ _ t) => splitDoc rev sid stp v (some t) maxsplit

theorem pyUnicodeSplitCore_doc (rev : Bool) (s : CmpApi.CObj) (sep : Option CmpApi.CObj) (n : Int) :
    pyUnicodeSplitCore rev s sep n = pyUnicodeSplitDoc rev s sep n := by
  cases s with
  | other i tp fq => rfl
  | str sid stp v =>
    cases sep with
    | none =>
      simp only [pyUnicodeSplitCore, pyUnicodeSplitDoc, ensureUnicodeC, ensureSep, bind,
        Except.bind]
      exact splitCore_doc rev sid stp v Option.none n
    | some o =>
      cases o with
      | other i tp fq => rfl
      | str i tp t =>
        simp only [pyUnicodeSplitCore, pyUnicodeSplitDoc, ensureUnicodeC, ensureSep, bind,
          Except.bind, pure, Except.pure]
        exact splitCore_doc rev sid stp v (some t) n

/-- `PyUnicode_Split(s, sep, maxsplit)` (:12868-12874, then `split`, :10335-10424), for every two
objects (or `NULL` for `sep`) and every `Py_ssize_t`: a non-`str` `s`, then a non-`str` `sep`, is
`TypeError('must be str, not T')` (`%T`, the fully qualified name; `None` is such an object, not
`NULL`); otherwise `splitDoc` as for `str.split`, with `maxsplit` as given (negative: no limit) and
`str` subclass instances accepted for both.

No hypothesis. Wrong functions this rejects (`jrs_capi_split` difftest through ctypes): reading
`Py_None` as `NULL` (`TypeError('must be str, not NoneType')`); accepting only exact `str`; checking
`sep` before `s` (`PyUnicode_Split(1, None-object)` names `int`); and the identity rules of
`str.split`. -/
def PyUnicodeSplitExact : Prop :=
  ∀ (s : CmpApi.CObj) (sep : Option CmpApi.CObj) (maxsplit : Int),
    pyUnicodeSplit s sep maxsplit = pyUnicodeSplitDoc false s sep maxsplit

theorem pyUnicodeSplitExact_proven : PyUnicodeSplitExact :=
  fun s sep n => pyUnicodeSplitCore_doc false s sep n

/-- `PyUnicode_RSplit(s, sep, maxsplit)` (:13063-13069, then `rsplit`, :10427-10516): as
`PyUnicode_Split`, splitting from the right (`rwsSplitN`, `rsplitN`).

No hypothesis. Wrong functions this rejects (`jrs_capi_split` with `rev`): splitting at the first
occurrences, reading `Py_None` as `NULL`, checking `sep` before `s`. -/
def PyUnicodeRSplitExact : Prop :=
  ∀ (s : CmpApi.CObj) (sep : Option CmpApi.CObj) (maxsplit : Int),
    pyUnicodeRSplit s sep maxsplit = pyUnicodeSplitDoc true s sep maxsplit

theorem pyUnicodeRSplitExact_proven : PyUnicodeRSplitExact :=
  fun s sep n => pyUnicodeSplitCore_doc true s sep n

/-- The documented outcome of `PyUnicode_Splitlines(string, keepends)`. -/
def pyUnicodeSplitlinesDoc (string : CmpApi.CObj) (keepends : Int) : Py (List TRes) :=
  match string with
  | .other _ _ fq => .error (.typeError s!"must be str, not {fq}")
  | .str sid stp s => .ok (splitlinesDoc sid stp s (keepends != 0))

/-- `PyUnicode_Splitlines(string, keepends)` (:10300-10332, with `STRINGLIB(splitlines)`,
split.h:336-389, and `BLOOM_LINEBREAK`, :917-919), for every object and every `int`: a non-`str`
is `TypeError('must be str, not T')`; otherwise the lines of `string` cut at the documented line
boundaries `\n \r \r\n \v \f \x1c \x1d \x1e \x85 \u2028 \u2029` (`\r\n` one boundary), each with
its boundary when `keepends` is non-zero; `[]` for `''`; pieces are new exact `str` of their
canonical kind (`''` and one Latin-1 character the singletons), except that an exact `str` that is
its own only line (no boundary, or one final boundary kept) comes back itself; a subclass instance
never does.

No hypothesis. Wrong functions this rejects (`jrs_splitlines` and `jrs_capi_splitlines` difftests;
every boundary alone, doubled and next to `\r\n` is a fixed case): two boundaries for `\r\n`
(`'a\r\nb'.splitlines() == ['a', 'b']`); missing `\x1c` or `\x85` (`'a\x1cb'.splitlines() == ['a',
'b']`); treating `\x1f` or `\u2027` as a boundary (`'a\x1fb'.splitlines() == ['a\x1fb']`); keeping
an exact one-line `self` when its final boundary is dropped (`'ab\n'.splitlines()[0]` is a copy,
`'ab\n'.splitlines(True)[0] is s`); returning a subclass instance (`type(S('ab').splitlines()[0])
is str`); `['']` for `''`. -/
def PyUnicodeSplitlinesExact : Prop :=
  ∀ (string : CmpApi.CObj) (keepends : Int),
    pyUnicodeSplitlines string keepends = pyUnicodeSplitlinesDoc string keepends

theorem pyUnicodeSplitlinesExact_proven : PyUnicodeSplitlinesExact := by
  intro string k
  cases string with
  | other i tp fq => rfl
  | str sid stp s =>
    simp only [pyUnicodeSplitlines, pyUnicodeSplitlinesDoc, ensureUnicodeC, bind, Except.bind,
      pure, Except.pure]
    rw [splitlinesCore_doc]

/-- The documented outcome of `str.splitlines(keepends=False)`; `truth` is the outcome of
`PyObject_IsTrue(keepends)` when it is given. -/
def unicodeSplitlinesDoc (sid : Nat) (stp : String) (s : Str) (truth : Option (Py Bool)) :
    Py (List TRes) :=
  match truth with
  | Option.none => .ok (splitlinesDoc sid stp s false)
  | some (.error e) => .error e
  | some (.ok k) => .ok (splitlinesDoc sid stp s k)

/-- `str.splitlines(keepends=False)` (`unicode_splitlines_impl`, :13108-13112, its clinic wrapper,
clinic/unicodeobject.c.h:1474-1526, then `PyUnicode_Splitlines`), for every `self` and every
`keepends` object: the exception of its truth test (`__bool__` or `__len__` raising or returning a
non-bool) is raised; otherwise `splitlinesDoc` with its truth value, as for
`PyUnicode_Splitlines`.

No hypothesis. Wrong functions this rejects: those of `PyUnicodeSplitlinesExact`, and ignoring a
raising `__bool__` (`'a'.splitlines(X())` raises its ValueError). -/
def UnicodeSplitlinesExact : Prop :=
  ∀ (sid : Nat) (stp : String) (s : Str) (truth : Option (Py Bool)),
    unicodeSplitlines sid stp s truth = unicodeSplitlinesDoc sid stp s truth

theorem unicodeSplitlinesExact_proven : UnicodeSplitlinesExact := by
  intro sid stp s truth
  unfold unicodeSplitlines unicodeSplitlinesDoc
  rcases truth with _ | (e | k) <;>
    simp only [bind, Except.bind, pure, Except.pure, splitlinesCore_doc]

/-! ## The subclass finding -/

/-- "A `str` subclass instance never comes back itself from `str.split`": what every other path
of `split` does (`STRINGLIB_CHECK_EXACT`, split.h:74, :126, :174) and what `bytes.split` and
`bytearray.split` do on every path. Refuted: the shortcut of :10385-10391 returns `self` with no
exactness check when `sep` is longer than `self` (or of a wider kind), so `S('ab').split('abc')` holds
the `S` instance while `S('ab').split('x')` and `S('ab').split()` hold exact `str` copies. Bug record
`unicodeobj-split-subclass-identity`. -/
def SplitSubclassNoSelf : Prop :=
  ∀ (sid : Nat) (stp : String) (s : Str) (sep : MArg) (maxsplit : Option Arg) (r : List TRes),
    stp ≠ "str" → unicodeSplit sid stp s sep maxsplit = .ok r → TRes.same sid ∉ r

theorem splitSubclassNoSelf_refuted : ¬ SplitSubclassNoSelf := by
  intro h
  exact h 1 "S" [97, 98] (.str 2 "str" [97, 98, 99]) Option.none [.same 1] (by decide) (by decide)
    (by simp)

end PyLean.UnicodeObj.Jrs
