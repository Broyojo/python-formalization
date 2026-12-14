import PyLean.TextLibs.UrlFinishGeturl

/-!
`urljoin`, Lib/urllib/parse.py:697-766, on every pair of arguments: the early returns, the
`bytes` path through `_coerce_args`, both `_urlsplit` calls with their checks, the scheme and
netloc branches, and the RFC 3986 path resolution.
-/

namespace PyLean.TextLibs.Url

open PyLean

set_option linter.unusedSimpArgs false

/-- What `urljoin(base, url)` returns once both `_urlsplit` calls succeed, on the pure splits
(`splitPure`, which `UrlsplitSpec` pins) and the pure `_urlunsplit` (`unsplitPure`, pinned by
`UnsplitSpec`). The URL's scheme defaults to the base's (:711-712). A different scheme, or a
scheme not in `uses_relative`, gives the URL unchanged (:713-714). With no scheme or one in
`uses_netloc`, a non-empty netloc gives the URL's own parts rebuilt (:715-718), and otherwise the
base's netloc is used (:719). An empty path takes the base's path, and the base's query when the
URL has none, and then the base's fragment when it has neither (:721-728). Otherwise the path is
resolved against the base's (`resolvePath`, :730-766). -/
def joinPure (b u : Str) (frag : Bool) : Str :=
  let (bscheme, bnetloc, bpath, bquery, bfragment) := splitPure b frag
  let (scheme, netloc, path, query, fragment) := splitPure u frag
  let scheme := if scheme.isNone then bscheme else scheme
  if scheme != bscheme || (!(scheme.getD []).isEmpty && !usesRelative.contains (scheme.getD [])) then u
  else if ((scheme.getD []).isEmpty || usesNetloc.contains (scheme.getD [])) && !(netloc.getD []).isEmpty then
    unsplitPure scheme netloc path query fragment
  else
    let netloc := if (scheme.getD []).isEmpty || usesNetloc.contains (scheme.getD []) then bnetloc else netloc
    if path.isEmpty then
      unsplitPure scheme netloc bpath (if query.isNone then bquery else query)
        (if query.isNone && fragment.isNone then bfragment else fragment)
    else unsplitPure scheme netloc (resolvePath bpath path) query fragment

/-- `urljoin` after both splits, as a `Py`: the base's checks first, then the URL's. -/
def joinChecked (nfkc : Str → Str) (ipk : Str → Option Bool) (b u : Str) (frag : Bool) : Py Str :=
  (netlocChk nfkc ipk (splitPure b frag).2.1).bind (fun _ =>
    (netlocChk nfkc ipk (splitPure u frag).2.1).map (fun _ => joinPure b u frag))

theorem urljoin_coerced (nfkc : Str → Str) (ipk : Str → Option Bool) (base url : Arg) (b u : Str) (isB frag : Bool)
    (hb : base.truthy = true) (hu : url.truthy = true)
    (hc : coerceArgs [base, url] = .ok ([some (.s b), some (.s u)], isB)) :
    urljoin nfkc ipk base url frag = (joinChecked nfkc ipk b u frag).bind (fun r => coerceStr isB (some (.s r))) := by
  unfold urljoin joinChecked
  simp only [hb, hu, Bool.not_true, Bool.false_eq_true, ite_false, hc, bind, Except.bind, List.headD_cons,
    Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
  have e1 := urlsplitCore_eq nfkc ipk b none frag
  have e2 := urlsplitCore_eq nfkc ipk u none frag
  simp only [Option.map_none, schemeWith_none] at e1 e2
  rw [e1, e2]
  cases netlocChk nfkc ipk (splitPure b frag).2.1 with
  | error e => rfl
  | ok v1 =>
    cases netlocChk nfkc ipk (splitPure u frag).2.1 with
    | error e => rfl
    | ok v2 =>
      simp only [Except.map, Except.bind, joinPure]
      generalize splitPure b frag = B
      generalize splitPure u frag = U
      obtain ⟨bs, bn, bp, bq, bf⟩ := B
      obtain ⟨s, n, p, q, f⟩ := U
      simp only
      generalize (if s.isNone = true then bs else s) = S
      cases h1 : (S != bs || (!(S.getD []).isEmpty && !usesRelative.contains (S.getD []))) <;>
        cases h2 : ((S.getD []).isEmpty || usesNetloc.contains (S.getD [])) <;>
        cases h3 : (!(n.getD []).isEmpty) <;> cases h4 : p.isEmpty <;>
        simp only [h1, h2, h3, h4, Bool.false_eq_true, ite_false, ite_true, Bool.true_and, Bool.false_and,
          Bool.and_true, Bool.and_false, urlunsplitCore_lift, pure, Except.pure] <;> rfl

/-! ## The path resolution, :730-766 -/

theorem splitOn_sub (d : Nat) (s : Str) : ∀ x ∈ splitOn [d] s, ∀ c ∈ x, c ∈ s := by
  induction s with
  | nil => simp [splitOn_nil]
  | cons c r ih =>
    by_cases hc : c = d
    · subst hc
      rw [splitOn_one_hit]
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · intro e he; exact List.mem_cons_of_mem _ (ih x hx e he)
    · rw [splitOn_one_miss d c r hc]
      have hne := splitOn_ne_nil [d] r
      revert ih
      generalize splitOn [d] r = l at hne ⊢
      intro ih
      match l, hne with
      | y :: t, _ =>
        intro x hx
        simp only [consHead, List.mem_cons] at hx
        rcases hx with rfl | hx
        · intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih y (by simp) e he)
        · intro e he; exact List.mem_cons_of_mem _ (ih x (by simp [hx]) e he)

theorem filterMid_sub (l : List Str) : ∀ x ∈ filterMid l, x ∈ l := by
  unfold filterMid
  split
  · next a b r =>
    intro x hx
    simp only [List.mem_cons, List.mem_append, List.mem_filter, List.mem_singleton] at hx
    rcases hx with (rfl | ⟨hx, _⟩) | (rfl | hx)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.dropLast_subset _ hx)
    · exact List.mem_cons_of_mem _ (List.getLast_mem _)
    · simp at hx
  · intro x hx; exact hx

/-- The `for seg in segments` loop keeps only segments of its input, never `'.'` nor `'..'`. -/
theorem resolveSegs_sub : ∀ (acc l : List Str), ∀ x ∈ resolveSegs acc l,
    x ∈ acc ∨ (x ∈ l ∧ x ≠ cs "." ∧ x ≠ cs "..")
  | acc, [] => by intro x hx; exact Or.inl hx
  | acc, seg :: r => by
    intro x hx
    unfold resolveSegs at hx
    by_cases h1 : seg = cs ".."
    · rw [if_pos (by simpa using h1)] at hx
      rcases resolveSegs_sub _ r x hx with h | h
      · exact Or.inl (List.dropLast_subset _ h)
      · exact Or.inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    · rw [if_neg (by simpa using h1)] at hx
      by_cases h2 : seg = cs "."
      · rw [if_pos (by simpa using h2)] at hx
        rcases resolveSegs_sub _ r x hx with h | h
        · exact Or.inl h
        · exact Or.inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      · rw [if_neg (by simpa using h2)] at hx
        rcases resolveSegs_sub _ r x hx with h | h
        · rcases List.mem_append.1 h with h | h
          · exact Or.inl h
          · simp only [List.mem_singleton] at h
            subst h
            exact Or.inr ⟨List.mem_cons_self, h2, h1⟩
        · exact Or.inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩

theorem joinWith_sub (d : Nat) : ∀ (l : List Str), ∀ c ∈ joinWith [d] l, c = d ∨ ∃ x ∈ l, c ∈ x
  | [] => by simp [joinWith]
  | [x] => by intro c hc; exact Or.inr ⟨x, by simp, by simpa [joinWith] using hc⟩
  | x :: y :: r => by
    intro c hc
    simp only [joinWith, List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | hc
    · exact Or.inr ⟨x, by simp, hc⟩
    · exact Or.inl hc
    · rcases joinWith_sub d (y :: r) c hc with h | ⟨z, hz, hcz⟩
      · exact Or.inl h
      · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hcz⟩

/-- The segments `resolvePath` joins, :730-763. -/
theorem resolvePath_eq (bpath path : Str) :
    ∃ segs : List Str, (∀ x ∈ segs, (x ∈ splitOn [47] bpath ∨ x ∈ splitOn [47] path)) ∧
      ∃ res : List Str, (∀ x ∈ res, x = [] ∨ (x ∈ segs ∧ x ≠ cs "." ∧ x ≠ cs "..")) ∧
        resolvePath bpath path = if joinWith [47] res = [] then [47] else joinWith [47] res := by
  unfold resolvePath
  simp only
  generalize hbp : (if (splitOn [47] bpath).getLast? != some [] then (splitOn [47] bpath).dropLast
    else splitOn [47] bpath) = bparts
  have hbsub : ∀ x ∈ bparts, x ∈ splitOn [47] bpath := by
    intro x hx; rw [← hbp] at hx; split at hx
    · exact List.dropLast_subset _ hx
    · exact hx
  generalize hsg : (if path.take 1 == [47] then splitOn [47] path else filterMid (bparts ++ splitOn [47] path)) = segs
  have hssub : ∀ x ∈ segs, x ∈ splitOn [47] bpath ∨ x ∈ splitOn [47] path := by
    intro x hx; rw [← hsg] at hx; split at hx
    · exact Or.inr hx
    · rcases List.mem_append.1 (filterMid_sub _ x hx) with h | h
      · exact Or.inl (hbsub x h)
      · exact Or.inr h
  refine ⟨segs, hssub, ?_⟩
  refine ⟨if (segs.getLast? == some (cs ".") || segs.getLast? == some (cs "..")) = true then
    resolveSegs [] segs ++ [[]] else resolveSegs [] segs, ?_, ?_⟩
  · intro x hx
    have hr : ∀ x ∈ resolveSegs [] segs, x ∈ segs ∧ x ≠ cs "." ∧ x ≠ cs ".." := by
      intro x hx; rcases resolveSegs_sub [] segs x hx with h | h
      · simp at h
      · exact h
    split at hx
    · rcases List.mem_append.1 hx with h | h
      · exact Or.inr (hr x h)
      · simp at h; exact Or.inl h
    · exact Or.inr (hr x hx)
  · simp only [List.isEmpty_iff]

/-- For every base path and path, the resolved path has no `'.'` and no `'..'` segment (RFC 3986
section 5.2.4, "Remove Dot Segments"), and is ASCII when both inputs are. -/
theorem resolvePath_props (bpath path : Str) :
    (∀ seg ∈ splitOn [47] (resolvePath bpath path), seg ≠ cs "." ∧ seg ≠ cs "..") ∧
    ((∀ c ∈ bpath, c < 128) → (∀ c ∈ path, c < 128) → ∀ c ∈ resolvePath bpath path, c < 128) := by
  obtain ⟨segs, hsegs, res, hres, heq⟩ := resolvePath_eq bpath path
  rw [heq]
  have hno47 : ∀ x ∈ res, 47 ∉ x := by
    intro x hx
    rcases hres x hx with rfl | ⟨hx, _⟩
    · simp
    · rcases hsegs x hx with h | h
      · exact splitOn_parts 47 _ x h
      · exact splitOn_parts 47 _ x h
  constructor
  · split
    · intro seg hseg
      have : splitOn [47] [47] = [[], []] := by decide +kernel
      rw [this] at hseg
      simp at hseg; subst hseg; decide
    · next hne =>
      have hres_ne : res ≠ [] := by rintro rfl; exact hne rfl
      rw [splitOn_joinWith 47 res hres_ne hno47]
      intro seg hseg
      rcases hres seg hseg with rfl | ⟨_, h1, h2⟩
      · decide
      · exact ⟨h1, h2⟩
  · intro hb hp
    split
    · intro c hc; simp at hc; omega
    · intro c hc
      rcases joinWith_sub 47 res c hc with rfl | ⟨x, hx, hcx⟩
      · omega
      · rcases hres x hx with rfl | ⟨hx, _⟩
        · simp at hcx
        · rcases hsegs x hx with h | h
          · exact hb c (splitOn_sub 47 _ x h c hcx)
          · exact hp c (splitOn_sub 47 _ x h c hcx)

theorem joinPure_ascii (b u : Str) (frag : Bool) (hb : ∀ c ∈ b, c < 128) (hu : ∀ c ∈ u, c < 128) :
    ∀ c ∈ joinPure b u frag, c < 128 := by
  have sb := splitPure_ascii b frag hb
  have su := splitPure_ascii u frag hu
  unfold joinPure
  generalize splitPure b frag = B at sb
  generalize splitPure u frag = U at su
  obtain ⟨bs, bn, bp, bq, bf⟩ := B
  obtain ⟨s, n, p, q, f⟩ := U
  simp only at sb su ⊢
  have hbs := sb bs (by simp); have hbn := sb bn (by simp); have hbp := sb (some bp) (by simp) bp rfl
  have hbq := sb bq (by simp); have hbf := sb bf (by simp)
  have hs := su s (by simp); have hn := su n (by simp); have hp := su (some p) (by simp) p rfl
  have hq := su q (by simp); have hf := su f (by simp)
  have hS : ∀ t, (if s.isNone = true then bs else s) = some t → ∀ c ∈ t, c < 128 := by
    intro t ht; split at ht
    · exact hbs t ht
    · exact hs t ht
  generalize (if s.isNone = true then bs else s) = S at hS
  have mk : ∀ (x y : Option Str) (z : Str) (w v : Option Str), (∀ t, x = some t → ∀ c ∈ t, c < 128) →
      (∀ t, y = some t → ∀ c ∈ t, c < 128) → (∀ c ∈ z, c < 128) → (∀ t, w = some t → ∀ c ∈ t, c < 128) →
      (∀ t, v = some t → ∀ c ∈ t, c < 128) → ∀ c ∈ unsplitPure x y z w v, c < 128 := by
    intro x y z w v h1 h2 h3 h4 h5
    apply unsplitPure_ascii
    intro e he t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact h1 t ht
    · exact h2 t ht
    · cases ht; exact h3
    · exact h4 t ht
    · exact h5 t ht
  have hN : ∀ (c : Bool), ∀ t, (if c = true then bn else n) = some t → ∀ x ∈ t, x < 128 := by
    intro c t ht; split at ht
    · exact hbn t ht
    · exact hn t ht
  have hQ : ∀ t, (if q.isNone = true then bq else q) = some t → ∀ x ∈ t, x < 128 := by
    intro t ht; split at ht
    · exact hbq t ht
    · exact hq t ht
  have hF : ∀ t, (if (q.isNone && f.isNone) = true then bf else f) = some t → ∀ x ∈ t, x < 128 := by
    intro t ht; split at ht
    · exact hbf t ht
    · exact hf t ht
  split
  · exact hu
  · split
    · exact mk _ _ _ _ _ hS hn hp hq hf
    · split
      · exact mk _ _ _ _ _ hS (hN _) hbp hQ hF
      · exact mk _ _ _ _ _ hS (hN _) ((resolvePath_props bp p).2 hbp hp) hq hf

/-! ## The property -/

/-- `http://a/b/c/d;p?q`, the base of RFC 3986 section 5.4. -/
def rfcBase : Str := cs "http://a/b/c/d;p?q"

/-- `urljoin(rfcBase, r) == t` on 3.15.2. -/
def JoinRun (r t : String) : Prop :=
  urljoin id (fun _ => none) (.str rfcBase) (.str (cs r)) true = .ok (.str (cs t))

/-- For every pair of arguments (`None`, `str`, `bytes`, `bytearray`), every `allow_fragments`
and every pair of library oracles (NFKC, `ipaddress` kind): a false base gives the URL as it is,
and then a false URL the base (before any type check, :700-703); a true `str` with a true
non-`str` raises `Cannot mix`, and `bytes` with a byte from 128 raise `UnicodeDecodeError`
(`_coerce_args`, :705); two `str`s give `joinPure` of them once the base's and then the URL's
netloc pass `_urlsplit`'s checks, and the failing check's error otherwise; two ASCII
`bytes`/`bytearray`s give the `bytes` of what their `str`s give. The resolved path never has a
`'.'` or `'..'` segment, and the RFC 3986 section 5.4 examples (normal and abnormal, against
`http://a/b/c/d;p?q`) resolve as the RFC says, except `http:g`, which `urljoin` reads as the
relative `g` (the RFC's "for backward compatibility" reading). Source: the docstring ("Join a
base URL and a possibly relative URL to form an absolute interpretation of the latter"), the
docs, RFC 3986 sections 5.2 and 5.4. -/
def UrljoinWhole : Prop :=
  (∀ (nfkc : Str → Str) (ipk : Str → Option Bool) (base url : Arg) (frag : Bool), base.truthy = false →
    urljoin nfkc ipk base url frag = .ok url) ∧
  (∀ (nfkc : Str → Str) (ipk : Str → Option Bool) (base url : Arg) (frag : Bool), base.truthy = true →
    url.truthy = false → urljoin nfkc ipk base url frag = .ok base) ∧
  (∀ (nfkc : Str → Str) (ipk : Str → Option Bool) (base url : Arg) (frag : Bool), base.truthy = true →
    url.truthy = true → base.isStr ≠ url.isStr →
    urljoin nfkc ipk base url frag = .error (.typeError "Cannot mix str and non-str arguments")) ∧
  (∀ (nfkc : Str → Str) (ipk : Str → Option Bool) (b u : Str) (frag : Bool), b ≠ [] → u ≠ [] →
    urljoin nfkc ipk (.str b) (.str u) frag = (joinChecked nfkc ipk b u frag).map .str) ∧
  (∀ (nfkc : Str → Str) (ipk : Str → Option Bool) (b u : Str) (ba ua frag : Bool), b ≠ [] → u ≠ [] →
    (∀ c ∈ b, c < 128) → (∀ c ∈ u, c < 128) →
    urljoin nfkc ipk (.bytes b ba) (.bytes u ua) frag = (urljoin nfkc ipk (.str b) (.str u) frag).map encArg) ∧
  (∀ (nfkc : Str → Str) (ipk : Str → Option Bool) (b u : Str) (ba ua frag : Bool), b ≠ [] → u ≠ [] →
    ((∃ c ∈ b, 128 ≤ c) ∨ (∃ c ∈ u, 128 ≤ c)) →
    (urljoin nfkc ipk (.bytes b ba) (.bytes u ua) frag).raises "UnicodeDecodeError") ∧
  (∀ bpath path : Str, ∀ seg ∈ splitOn [47] (resolvePath bpath path), seg ≠ cs "." ∧ seg ≠ cs "..") ∧
  (JoinRun "g:h" "g:h" ∧ JoinRun "g" "http://a/b/c/g" ∧ JoinRun "./g" "http://a/b/c/g" ∧
  JoinRun "g/" "http://a/b/c/g/" ∧ JoinRun "/g" "http://a/g" ∧ JoinRun "//g" "http://g" ∧
  JoinRun "?y" "http://a/b/c/d;p?y" ∧ JoinRun "g?y" "http://a/b/c/g?y" ∧ JoinRun "#s" "http://a/b/c/d;p?q#s" ∧
  JoinRun "g#s" "http://a/b/c/g#s" ∧ JoinRun "g?y#s" "http://a/b/c/g?y#s" ∧ JoinRun ";x" "http://a/b/c/;x" ∧
  JoinRun "g;x" "http://a/b/c/g;x" ∧ JoinRun "g;x?y#s" "http://a/b/c/g;x?y#s" ∧
  JoinRun "." "http://a/b/c/" ∧ JoinRun "./" "http://a/b/c/" ∧ JoinRun ".." "http://a/b/" ∧
  JoinRun "../" "http://a/b/" ∧ JoinRun "../g" "http://a/b/g" ∧ JoinRun "../.." "http://a/" ∧
  JoinRun "../../" "http://a/" ∧ JoinRun "../../g" "http://a/g" ∧
  JoinRun "../../../g" "http://a/g" ∧ JoinRun "../../../../g" "http://a/g" ∧ JoinRun "/./g" "http://a/g" ∧
  JoinRun "/../g" "http://a/g" ∧ JoinRun "g." "http://a/b/c/g." ∧ JoinRun ".g" "http://a/b/c/.g" ∧
  JoinRun "g.." "http://a/b/c/g.." ∧ JoinRun "..g" "http://a/b/c/..g" ∧ JoinRun "./../g" "http://a/b/g" ∧
  JoinRun "./g/." "http://a/b/c/g/" ∧ JoinRun "g/./h" "http://a/b/c/g/h" ∧ JoinRun "g/../h" "http://a/b/c/h" ∧
  JoinRun "g;x=1/./y" "http://a/b/c/g;x=1/y" ∧ JoinRun "g;x=1/../y" "http://a/b/c/y" ∧
  JoinRun "g?y/./x" "http://a/b/c/g?y/./x" ∧ JoinRun "g?y/../x" "http://a/b/c/g?y/../x" ∧
  JoinRun "g#s/./x" "http://a/b/c/g#s/./x" ∧ JoinRun "g#s/../x" "http://a/b/c/g#s/../x" ∧
  JoinRun "http:g" "http://a/b/c/g" ∧
  urljoin id (fun _ => none) (.str (cs "")) (.bytes (cs "x") false) true = .ok (.bytes (cs "x") false) ∧
  urljoin id (fun _ => none) (.str (cs "mailto:a@b")) (.str (cs "c")) true = .ok (.str (cs "c")) ∧
  urljoin id (fun _ => none) (.str (cs "x:/a/b")) (.str (cs "x:c")) true = .ok (.str (cs "x:c")) ∧
  urljoin id (fun _ => none) (.str (cs "svn://h/a/b")) (.str (cs "//g/x")) true = .ok (.str (cs "svn://g/x")) ∧
  urljoin id (fun _ => none) (.str (cs "//h/a/b")) (.str (cs "//g/x")) true = .ok (.str (cs "//g/x")) ∧
  urljoin id (fun _ => none) (.str (cs "http://h/a/b#f")) (.str (cs "#")) true = .ok (.str (cs "http://h/a/b#")) ∧
  urljoin id (fun _ => none) (.bytes (cs "http://a/b/c") false) (.bytes (cs "../d") true) true =
    .ok (.bytes (cs "http://a/d") false))

theorem urljoinWhole_proven : UrljoinWhole := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun bp p => (resolvePath_props bp p).1, ?_⟩
  · intro nfkc ipk base url frag hb
    unfold urljoin; simp [hb]; rfl
  · intro nfkc ipk base url frag hb hu
    unfold urljoin; simp [hb, hu]; rfl
  · intro nfkc ipk base url frag hb hu hne
    have hmix : coerceArgs [base, url] = .error (.typeError "Cannot mix str and non-str arguments") := by
      apply coerceSpec_proven.1
      · cases hs : base.isStr
        · have : url.isStr = true := by rw [hs] at hne; cases h : url.isStr <;> simp_all
          exact ⟨url, by simp, hu, this⟩
        · exact ⟨base, by simp, hb, hs⟩
      · cases hs : base.isStr
        · exact ⟨base, by simp, hb, hs⟩
        · have : url.isStr = false := by rw [hs] at hne; cases h : url.isStr <;> simp_all
          exact ⟨url, by simp, hu, this⟩
    unfold urljoin
    simp only [hb, hu, Bool.not_true, Bool.false_eq_true, ite_false, hmix, bind, Except.bind]
  · intro nfkc ipk b u frag hb hu
    have htb : (Arg.str b).truthy = true := by cases b <;> simp_all [Arg.truthy]
    have htu : (Arg.str u).truthy = true := by cases u <;> simp_all [Arg.truthy]
    have hc : coerceArgs [.str b, .str u] = .ok ([some (.s b), some (.s u)], false) :=
      coerceArgs_str [some b, some u] ⟨b, by simp⟩
    rw [urljoin_coerced nfkc ipk _ _ b u false frag htb htu hc]
    cases joinChecked nfkc ipk b u frag <;> rfl
  · intro nfkc ipk b u ba ua frag hb hu hab hau
    have htb : (Arg.str b).truthy = true := by cases b <;> simp_all [Arg.truthy]
    have htu : (Arg.str u).truthy = true := by cases u <;> simp_all [Arg.truthy]
    have hbt : (Arg.bytes b ba).truthy = true := by cases b <;> simp_all [Arg.truthy]
    have hut : (Arg.bytes u ua).truthy = true := by cases u <;> simp_all [Arg.truthy]
    have hc : coerceArgs [.str b, .str u] = .ok ([some (.s b), some (.s u)], false) :=
      coerceArgs_str [some b, some u] ⟨b, by simp⟩
    have hcb : coerceArgs [.bytes b ba, .bytes u ua] = .ok ([some (.s b), some (.s u)], true) := by
      rw [coerceSpec_proven.2.2.1 _ ⟨_, by simp, hbt⟩ (by
        intro a ha _; simp at ha; rcases ha with rfl | rfl <;> rfl) (by
        intro a ha x xa hx; simp at ha; rcases ha with rfl | rfl <;> cases hx
        · exact hab
        · exact hau)]
      rfl
    rw [urljoin_coerced nfkc ipk _ _ b u true frag hbt hut hcb, urljoin_coerced nfkc ipk _ _ b u false frag htb htu hc]
    unfold joinChecked
    cases netlocChk nfkc ipk (splitPure b frag).2.1 with
    | error e => rfl
    | ok v =>
      cases netlocChk nfkc ipk (splitPure u frag).2.1 with
      | error e => rfl
      | ok w =>
        simp only [Except.bind, Except.map]
        rw [coerceStr_ascii _ (joinPure_ascii b u frag hab hau)]
        rfl
  · intro nfkc ipk b u ba ua frag hb hu hbad
    have hbt : (Arg.bytes b ba).truthy = true := by cases b <;> simp_all [Arg.truthy]
    have hut : (Arg.bytes u ua).truthy = true := by cases u <;> simp_all [Arg.truthy]
    have hs : ∀ a ∈ [Arg.bytes b ba, .bytes u ua], a.truthy = true → a.isStr = false := by
      intro a ha _; simp at ha; rcases ha with rfl | rfl <;> rfl
    have hco := coerce_decode [Arg.bytes b ba, .bytes u ua] ⟨_, by simp, hbt⟩ hs
    obtain ⟨e, he, hcl⟩ := decodeArgs_raises _ hs (by
      rcases hbad with h | h
      · exact ⟨_, by simp, b, ba, rfl, h⟩
      · exact ⟨_, by simp, u, ua, rfl, h⟩)
    refine ⟨e, ?_, hcl⟩
    unfold urljoin
    simp only [hbt, hut, Bool.not_true, Bool.false_eq_true, ite_false, hco, he, bind, Except.bind]
  · unfold JoinRun
    and_intros <;> decide +kernel

end PyLean.TextLibs.Url
