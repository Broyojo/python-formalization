import PyLean.TextLibs.UrlFinishQuery

/-!
`urljoin`, Lib/urllib/parse.py:697-766, stated in primitive terms: each component's source per
branch, and the path merge as a declarative `str.split`, a filter of the empty interior segments
and a stack.
-/

namespace PyLean.TextLibs.Url

open PyLean

set_option linter.unusedSimpArgs false

/-- `s.split('/') == L`, declaratively: `L` is not empty, joins back to `s` with `'/'`, and no
element holds a `'/'`. -/
def SlashSplit (s : Str) (L : List Str) : Prop := L ≠ [] ∧ List.intercalate [47] L = s ∧ ∀ x ∈ L, 47 ∉ x

/-- The `for seg in segments` loop of :745-756 as a stack: no segment leaves it empty; `'..'`
pops the last element (nothing when it is empty, the `except IndexError: pass`); `'.'` leaves it
as it is; any other segment is pushed. -/
def StackSpec (res : List Str → List Str) : Prop :=
  res [] = [] ∧ ∀ (l : List Str) (x : Str), res (l ++ [x]) =
    if x = cs ".." then (res l).dropLast else if x = cs "." then res l else res l ++ [x]

/-- The path :730-766 builds from the base path's split `BP`, the path's split `PP`, whether the
path starts with `'/'`, and the stack `res`: the base's last segment dropped unless it is empty;
an absolute path's own segments, otherwise the base's then the path's with every empty segment
strictly between the first and the last removed; the stack run over them, then `''` pushed when
the last segment is `'.'` or `'..'`; joined with `'/'`, and `'/'` for an empty join. -/
def MergedPath (BP PP : List Str) (abs : Bool) (res : List Str → List Str) : Str :=
  let baseParts := if BP.getLast? = some [] then BP else BP.dropLast
  let L := baseParts ++ PP
  let segs := if abs then PP
    else L.take 1 ++ ((L.drop 1).dropLast).filter (fun x => !x.isEmpty) ++ (L.drop 1).getLast?.toList
  let R := if segs.getLast? = some (cs ".") ∨ segs.getLast? = some (cs "..") then res segs ++ [[]] else res segs
  let j := List.intercalate [47] R
  if j = [] then [47] else j

theorem joinWith_intercalate (sep : Str) : ∀ l : List Str, joinWith sep l = List.intercalate sep l
  | [] => rfl
  | [x] => by simp [joinWith, List.intercalate]
  | x :: y :: r => by
    show x ++ sep ++ joinWith sep (y :: r) = _
    rw [joinWith_intercalate sep (y :: r)]
    simp [List.intercalate, List.intersperse]

theorem slashSplit_iff (s : Str) (L : List Str) : SlashSplit s L ↔ splitOn [47] s = L := by
  rw [splitOn_iff]; unfold SlashSplit; rw [joinWith_intercalate]

theorem resolveSegs_snoc : ∀ (acc l : List Str) (x : Str), resolveSegs acc (l ++ [x]) =
    if x = cs ".." then (resolveSegs acc l).dropLast else if x = cs "." then resolveSegs acc l
    else resolveSegs acc l ++ [x]
  | acc, [], x => by
    simp only [List.nil_append, resolveSegs]
    by_cases h1 : x = cs ".."
    · simp [h1]
    · by_cases h2 : x = cs "." <;> simp [h1, h2]
  | acc, seg :: l, x => by
    simp only [List.cons_append, resolveSegs]
    by_cases h1 : (seg == cs "..") = true
    · simp only [h1, ite_true]; exact resolveSegs_snoc _ l x
    · by_cases h2 : (seg == cs ".") = true
      · simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true]; exact resolveSegs_snoc _ l x
      · simp only [h1, h2, ite_false, Bool.false_eq_true]; exact resolveSegs_snoc _ l x

theorem stackSpec_eq (res : List Str → List Str) (h : StackSpec res) : ∀ l, res l = resolveSegs [] l := by
  have key : ∀ r : List Str, res r.reverse = resolveSegs [] r.reverse := by
    intro r
    induction r with
    | nil => rw [List.reverse_nil, h.1]; rfl
    | cons x r ih => rw [List.reverse_cons, h.2, resolveSegs_snoc, ih]
  intro l
  have := key l.reverse
  rwa [List.reverse_reverse] at this

theorem filterMid_eq (L : List Str) : filterMid L =
    L.take 1 ++ ((L.drop 1).dropLast).filter (fun x => !x.isEmpty) ++ (L.drop 1).getLast?.toList := by
  unfold filterMid
  split
  · next a b r =>
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.getLast?_eq_getLast (by simp : (b :: r) ≠ []), Option.toList_some, List.cons_append, List.nil_append]
  · next h =>
    match L, h with
    | [], _ => rfl
    | [a], _ => rfl
    | a :: b :: r, h => exact absurd rfl (h a b r)

theorem resolvePath_merged (bp p : Str) (BP PP : List Str) (res : List Str → List Str)
    (hB : SlashSplit bp BP) (hP : SlashSplit p PP) (hr : StackSpec res) :
    resolvePath bp p = MergedPath BP PP (decide (p.take 1 = [47])) res := by
  rw [slashSplit_iff] at hB hP
  unfold resolvePath MergedPath
  subst hB hP
  simp only [stackSpec_eq res hr, joinWith_intercalate, ← filterMid_eq]
  by_cases hl : (splitOn [47] bp).getLast? = some []
  · have : ((splitOn [47] bp).getLast? != some []) = false := by simp [hl]
    by_cases hp : p.take 1 = [47] <;> simp [this, hl, hp, List.isEmpty_iff]
  · have : ((splitOn [47] bp).getLast? != some []) = true := by simp [hl]
    by_cases hp : p.take 1 = [47] <;> simp [this, hl, hp, List.isEmpty_iff]

/-- `urljoin(base, url)` for every pair of non-empty `str`s, every `allow_fragments` and every
pair of library oracles, in primitive terms. The two splits are `_urlsplit`'s (`splitPure`,
pinned by `UrlsplitSpec`) and every result is `_urlunsplit` of five components (`unsplitPure`,
pinned by `UnsplitSpec`), once the base's netloc and then the url's pass `_urlsplit`'s checks
(the first failing check's error otherwise). With `S` the url's scheme, or the base's when it
has none (:711-712), the components come from:
* a scheme other than the base's, or a non-empty one outside `uses_relative`: the url as given
  (:713-714);
* otherwise a scheme that is empty or in `uses_netloc` with a non-empty url netloc: `S` and the
  url's netloc, path, query and fragment (:715-718);
* otherwise the netloc is the base's when `S` is empty or in `uses_netloc`, else the url's
  (:719); then an empty url path takes the base's path, the base's query when the url has none,
  and the base's fragment only when the url has neither query nor fragment (:721-728);
* otherwise the path is `MergedPath` of `bpath.split('/')` and `path.split('/')` (as
  `SlashSplit` lists) under the stack `StackSpec` (:730-766), with the url's query and fragment.
Both `SlashSplit` and `StackSpec` have a solution, so no clause is vacuous. -/
def UrljoinPrim : Prop :=
  (∀ s : Str, ∃ L, SlashSplit s L) ∧ (∃ res, StackSpec res) ∧
  ∀ (nfkc : Str → Str) (ipk : Str → Option Bool) (b u : Str) (frag : Bool)
    (bs bn : Option Str) (bp : Str) (bq bf : Option Str) (s0 n : Option Str) (p : Str) (q f : Option Str),
    b ≠ [] → u ≠ [] → splitPure b frag = (bs, bn, bp, bq, bf) → splitPure u frag = (s0, n, p, q, f) →
    let S := if s0 = none then bs else s0
    let other := S ≠ bs ∨ (S.getD [] ≠ [] ∧ S.getD [] ∉ usesRelative)
    let nl := S.getD [] = [] ∨ S.getD [] ∈ usesNetloc
    let N := if nl then bn else n
    let out := fun (J : Str) => urljoin nfkc ipk (.str b) (.str u) frag =
      (netlocChk nfkc ipk bn).bind (fun _ => (netlocChk nfkc ipk n).map (fun _ => Arg.str J))
    (other → out u) ∧
    (¬other → nl → n.getD [] ≠ [] → out (unsplitPure S n p q f)) ∧
    (¬other → ¬(nl ∧ n.getD [] ≠ []) → p = [] →
      out (unsplitPure S N bp (if q = none then bq else q) (if q = none ∧ f = none then bf else f))) ∧
    (¬other → ¬(nl ∧ n.getD [] ≠ []) → p ≠ [] → ∀ (BP PP : List Str) (res : List Str → List Str),
      SlashSplit bp BP → SlashSplit p PP → StackSpec res →
      out (unsplitPure S N (MergedPath BP PP (decide (p.take 1 = [47])) res) q f))

theorem urljoinPrim_proven : UrljoinPrim := by
  refine ⟨fun s => ⟨splitOn [47] s, (slashSplit_iff _ _).2 rfl⟩, ⟨resolveSegs [], ⟨rfl, resolveSegs_snoc []⟩⟩, ?_⟩
  intro nfkc ipk b u frag bs bn bp bq bf s0 n p q f hb hu hsb hsu S other nl N out
  have hout : ∀ J, joinPure b u frag = J → out J := by
    intro J hJ
    show urljoin nfkc ipk (.str b) (.str u) frag = _
    rw [urljoinWhole_proven.2.2.2.1 nfkc ipk b u frag hb hu]
    unfold joinChecked
    rw [hsb, hsu]
    cases netlocChk nfkc ipk bn with
    | error e => rfl
    | ok v =>
      cases netlocChk nfkc ipk n with
      | error e => rfl
      | ok w => simp only [Except.bind, Except.map, hJ]
  have hS : (if s0.isNone = true then bs else s0) = S := by cases s0 <;> rfl
  have bc1 : ∀ (T : Option Str), ((T != bs) || (!(T.getD []).isEmpty && !usesRelative.contains (T.getD []))) =
      decide (T ≠ bs ∨ (T.getD [] ≠ [] ∧ T.getD [] ∉ usesRelative)) := by
    intro T
    generalize T.getD [] = x
    by_cases h1 : T = bs <;> by_cases h2 : x = [] <;> by_cases h3 : x ∈ usesRelative <;>
      simp [h1, h2, h3, List.isEmpty_iff]
  have bnl : ∀ (T : Option Str), ((T.getD []).isEmpty || usesNetloc.contains (T.getD [])) =
      decide (T.getD [] = [] ∨ T.getD [] ∈ usesNetloc) := by
    intro T
    generalize T.getD [] = x
    by_cases h2 : x = [] <;> by_cases h3 : x ∈ usesNetloc <;> simp [h2, h3, List.isEmpty_iff]
  have hnn : (!(n.getD []).isEmpty) = decide (n.getD [] ≠ []) := by
    by_cases h : n.getD [] = [] <;> simp [h, List.isEmpty_iff]
  have hjp : joinPure b u frag =
      if decide other = true then u
      else if (decide nl && decide (n.getD [] ≠ [])) = true then unsplitPure S n p q f
      else if p.isEmpty then unsplitPure S (if decide nl = true then bn else n) bp
        (if q.isNone then bq else q) (if q.isNone && f.isNone then bf else f)
      else unsplitPure S (if decide nl = true then bn else n) (resolvePath bp p) q f := by
    unfold joinPure
    rw [hsb, hsu]
    simp only [hS, bc1 S, bnl S, hnn]
    rfl
  have hN : (if decide nl = true then bn else n) = N := by simp only [decide_eq_true_eq]; rfl
  refine ⟨fun h => hout _ ?_, fun h1 h2 h3 => hout _ ?_, fun h1 h2 h3 => hout _ ?_,
    fun h1 h2 h3 BP PP res hB hP hr => hout _ ?_⟩
  · rw [hjp, if_pos (decide_eq_true h)]
  · rw [hjp, if_neg (by rw [decide_eq_false h1]; simp), if_pos (by rw [decide_eq_true h2, decide_eq_true h3]; rfl)]
  · rw [hjp, if_neg (by rw [decide_eq_false h1]; simp), if_neg (by rw [← Bool.decide_and]; exact fun hc => h2 (of_decide_eq_true hc)),
      if_pos (by simp [h3]), hN]
    have e1 : (if q.isNone = true then bq else q) = (if q = none then bq else q) := by cases q <;> rfl
    have e2 : (if (q.isNone && f.isNone) = true then bf else f) = (if q = none ∧ f = none then bf else f) := by
      cases q <;> cases f <;> rfl
    rw [e1, e2]
  · rw [hjp, if_neg (by rw [decide_eq_false h1]; simp), if_neg (by rw [← Bool.decide_and]; exact fun hc => h2 (of_decide_eq_true hc)),
      if_neg (by simpa [List.isEmpty_iff] using h3), hN, resolvePath_merged bp p BP PP res hB hP hr]

/-- `urljoin` on every argument: `UrljoinWhole` (the early returns, the type checks, the `bytes`
path and the RFC 3986 section 5.4 runs), `UrljoinPrim`, and runs on 3.15.2 that each pin one
rule: an empty segment between two others is dropped (`'g//h'` against `http://a/b/c/d` gives
`http://a/b/c/g/h`, `'d'` against `http://a/b//c/` gives `http://a/b/c/d`) but not in an
absolute path (`'/g//h'` gives `http://a/g//h`); the base's fragment is taken only when the url
has no query (`'?y'` against `http://h/p?q#f` gives `http://h/p?y`, `'#g'` gives
`http://h/p?q#g`, `'//g'` gives `http://g`); an empty join is `'/'` (`'..'` against `http://a/b`
gives `http://a/`). -/
def UrljoinFull : Prop :=
  UrljoinWhole ∧ UrljoinPrim ∧
  urljoin id (fun _ => none) (.str (cs "http://a/b/c/d")) (.str (cs "g//h")) true = .ok (.str (cs "http://a/b/c/g/h")) ∧
  urljoin id (fun _ => none) (.str (cs "http://a/b//c/")) (.str (cs "d")) true = .ok (.str (cs "http://a/b/c/d")) ∧
  urljoin id (fun _ => none) (.str (cs "http://a/b/c/d")) (.str (cs "/g//h")) true = .ok (.str (cs "http://a/g//h")) ∧
  urljoin id (fun _ => none) (.str (cs "http://h/p?q#f")) (.str (cs "?y")) true = .ok (.str (cs "http://h/p?y")) ∧
  urljoin id (fun _ => none) (.str (cs "http://h/p?q#f")) (.str (cs "#g")) true = .ok (.str (cs "http://h/p?q#g")) ∧
  urljoin id (fun _ => none) (.str (cs "http://h/p?q#f")) (.str (cs "//g")) true = .ok (.str (cs "http://g")) ∧
  urljoin id (fun _ => none) (.str (cs "http://a/b")) (.str (cs "..")) true = .ok (.str (cs "http://a/"))

theorem urljoinFull_proven : UrljoinFull :=
  ⟨urljoinWhole_proven, urljoinPrim_proven, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end PyLean.TextLibs.Url
