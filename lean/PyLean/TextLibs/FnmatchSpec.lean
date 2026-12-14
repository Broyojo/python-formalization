import PyLean.TextLibs.FnmatchModel

/-!
A structural description of what `fnmatch.translate` produces, over lists rather than indices: the
pattern read as tokens, each token's regex part, the bracket's chunks and their right-to-left merge,
and the parts joined at the stars. The theorems in `FnmatchTranslate` say the index-based mirrors
in `FnmatchModel` compute exactly this, for every pattern.
-/

namespace PyLean.TextLibs.Fnmatch

open PyLean

/-! ### Tokens -/

/-- A token of a shell pattern: a run of `*`, a `?`, a closed bracket (its `stuff`, the text
between `[` and `]`), or one character taken literally (an unclosed `[` included). -/
inductive Tok where
  | star
  | qm
  | set (stuff : S)
  | lit (c : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- How many characters after `[` the closing-`]` search skips: a leading `!`, then a `]`. -/
def skipLen (r : S) : Nat :=
  let a := if r.head? = some 33 then 1 else 0
  if (r.drop a).head? = some 93 then a + 1 else a

/-- The bracket that opens just before `r`: `some (stuff, rest)` when a `]` follows the skipped
characters (`stuff` is everything before the first such `]`, `rest` what follows it), `none` when
there is none (the `[` is literal). -/
def closeBr (r : S) : Option (S × S) :=
  let a := skipLen r
  let body := (r.drop a).takeWhile (· ≠ 93)
  let rest := (r.drop a).dropWhile (· ≠ 93)
  if rest = [] then none else some (r.take a ++ body, rest.drop 1)

theorem closeBr_rest_lt (r st rest : S) (h : closeBr r = some (st, rest)) :
    rest.length < r.length := by
  unfold closeBr at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have h1 : ((r.drop (skipLen r)).dropWhile (· ≠ 93)).length ≤ (r.drop (skipLen r)).length :=
      (List.dropWhile_suffix _).length_le
    have h2 : (r.drop (skipLen r)).length ≤ r.length := by simp
    rename_i hne
    have : 0 < ((r.drop (skipLen r)).dropWhile (· ≠ 93)).length := List.length_pos_iff.mpr hne
    simp only [List.length_drop]
    omega

/-- The tokens of a pattern, read left to right. -/
def tokens (s : S) : List Tok :=
  match s with
  | [] => []
  | c :: r =>
    if c = 42 then .star :: tokens (r.dropWhile (· = 42))
    else if c = 63 then .qm :: tokens r
    else if c = 91 then
      match h : closeBr r with
      | some (st, rest) =>
        have : rest.length < r.length := closeBr_rest_lt r st rest h
        .set st :: tokens rest
      | none => .lit 91 :: tokens r
    else .lit c :: tokens r
termination_by s.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := (List.dropWhile_suffix (p := fun x => decide (x = 42)) (l := r)).length_le; omega)

/-- The indices of the `star` tokens, counted from `n`. -/
def starPosFrom : List Tok → Nat → List Nat
  | [], _ => []
  | t :: ts, n => (if t = .star then [n] else []) ++ starPosFrom ts (n + 1)

/-! ### A bracket -/

theorem firstIdx_some (x : Nat) : ∀ (l : S) (d : Nat), firstIdx x l = some d →
    d < l.length ∧ l[d]? = some x ∧ ∀ e, e < d → l[e]? ≠ some x
  | [], d, h => by simp [firstIdx] at h
  | c :: r, d, h => by
    unfold firstIdx at h
    by_cases hc : c = x
    · simp only [hc, if_true, Option.some.injEq] at h
      subst h
      simp [hc]
    · simp only [hc, if_false] at h
      cases h' : firstIdx x r with
      | none => simp [h'] at h
      | some d' =>
        simp only [h', Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2, h3⟩ := firstIdx_some x r d' h'
        refine ⟨by simp; omega, by simpa using h2, ?_⟩
        intro e he
        cases e with
        | zero => simp [hc]
        | succ e => simpa using h3 e (by omega)

theorem firstIdx_none (x : Nat) : ∀ (l : S), firstIdx x l = none → x ∉ l
  | [], _ => by simp
  | c :: r, h => by
    unfold firstIdx at h
    by_cases hc : c = x
    · simp [hc] at h
    · simp only [hc, if_false] at h
      cases h' : firstIdx x r with
      | none =>
        have := firstIdx_none x r h'
        simp only [List.mem_cons, not_or]
        exact ⟨fun e => hc e.symm, this⟩
      | some d' => simp [h'] at h

/-- The chunks of a bracket's `stuff`: it is cut at each `-` that stands at least `m` characters
into the current chunk (`m` is 1 for the first chunk, 2 after a leading `!`, and 2 for every later
chunk, so a range's end is never a cut); the cut `-` is dropped. Returns the finished chunks and the
text after the last cut. -/
def chunkSplit (m : Nat) (t : S) : List S × S :=
  match h : firstIdx 45 (t.drop m) with
  | none => ([], t)
  | some d =>
    have : d < (t.drop m).length := (firstIdx_some 45 _ d h).1
    let r := chunkSplit 2 (t.drop (m + d + 1))
    (t.take (m + d) :: r.1, r.2)
termination_by t.length
decreasing_by simp only [List.length_drop] at this ⊢; omega

/-- The chunks with the text after the last cut: appended when it is not empty, else a `-` goes on
the end of the last chunk. -/
def fixLast (cs : List S) (last : S) : List S :=
  if last ≠ [] then cs ++ [last] else cs.dropLast ++ [cs.getLast?.getD [] ++ [45]]

/-- Merging chunk `c` into the merged rest: when `c`'s last character is greater than the first of
the next chunk, the empty range they bound is removed (both characters go). -/
def combine (c : S) : List S → List S
  | [] => [c]
  | d :: ds => if c.getLast?.getD 0 > d.head?.getD 0 then (c.dropLast ++ d.drop 1) :: ds
    else c :: d :: ds

/-- The chunks merged from the right. -/
def mergeR : List S → List S
  | [] => []
  | c :: cs => combine c (mergeR cs)

/-- The `stuff` of a bracket with a `-`: the chunks, merged, each with `\` doubled and `-` escaped,
joined with `-`. -/
def hyphenSpec (st : S) : S :=
  let m := if st.head? = some 33 then 2 else 1
  let r := chunkSplit m st
  ([45] : S).intercalate ((mergeR (fixLast r.1 r.2)).map escChunk)

/-- The regex part of a closed bracket. -/
def setPart (st : S) : S :=
  stuffPart (if ¬ st.contains 45 then replace1 st 92 [92, 92] else hyphenSpec st)

/-- The part `_translate` adds for a token. -/
def partOf (star qm : S) : Tok → S
  | .star => star
  | .qm => qm
  | .set st => setPart st
  | .lit c => reEscape1 c

/-! ### The whole regex -/

/-- The tokens between the stars: `k + 1` segments for `k` stars. -/
def splitStars : List Tok → List (List Tok)
  | [] => [[]]
  | t :: ts =>
    if t = .star then [] :: splitStars ts
    else match splitStars ts with
      | g :: gs => (t :: g) :: gs
      | [] => [[t]]

/-- The regex of a segment. -/
def segRe (g : List Tok) : S := (g.map (partOf [42] [46])).flatten

/-- The regex of the segments after the first: an atomic minimal `(?>.*?seg)` for each but the
last, then `.*` and the last. -/
def tailRe : List (List Tok) → S
  | [] => []
  | [g] => dotStar ++ segRe g
  | g :: gs => atomOpen ++ segRe g ++ [41] ++ tailRe gs

/-- What `translate(pat)` returns for a `str` `pat`: `(?s:`, the first segment, the rest, `)\z`. -/
def globRe (s : S) : S :=
  match splitStars (tokens s) with
  | [] => reOpen ++ reClose
  | g :: gs => reOpen ++ segRe g ++ tailRe gs ++ reClose

end PyLean.TextLibs.Fnmatch
