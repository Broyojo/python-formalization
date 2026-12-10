import PyLean.ImportSys.MetaTextProps

/-!
Properties of `Prepared.normalize`/`legacy_normalize`, `_name_from_stem`, `FileHash`, `Pair.parse`,
`Sectioned`, `findall(r'\w+')` and the requirement conversion (CPython 3.15.2), over all strings.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

/-! ### One-character `partition` -/

theorem findSub_absent (c : Nat) : ∀ (s : UStr) (i : Nat), c ∉ s → findSub [c] s i = none
  | [], _, _ => by simp [findSub]
  | x :: xs, i, h => by
    have hx : (c == x) = false := by simp; exact fun e => h (by simp [e])
    simp only [findSub, List.isPrefixOf, hx, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact findSub_absent c xs (i + 1) (fun e => h (by simp [e]))

theorem findSub_at (c : Nat) : ∀ (a b : UStr) (i : Nat), c ∉ a → findSub [c] (a ++ c :: b) i = some (i + a.length)
  | [], b, i, _ => by simp [findSub, List.isPrefixOf]
  | x :: xs, b, i, h => by
    have hx : (c == x) = false := by simp; exact fun e => h (by simp [e])
    simp only [List.cons_append, findSub, List.isPrefixOf, hx, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    rw [findSub_at c xs b (i + 1) (fun e => h (by simp [e]))]; simp; omega

theorem partition_absent (c : Nat) (s : UStr) (h : c ∉ s) : partitionS s [c] = (s, false, []) := by
  simp [partitionS, findSub_absent c s 0 h]

theorem partition_at (c : Nat) (a b : UStr) (h : c ∉ a) : partitionS (a ++ c :: b) [c] = (a, true, b) := by
  simp [partitionS, findSub_at c a b 0 h, List.drop_append]

/-! ### `Prepared.normalize`, `legacy_normalize` -/

/-- Runs of `_` merged into one. -/
def collapseU : UStr → UStr
  | [] => []
  | c :: r => if c = 95 ∧ r.head? = some 95 then collapseU r else c :: collapseU r

theorem replUU_head : ∀ v : UStr, (replUU v).head? = v.head?
  | [] => by simp [replUU]
  | c :: r => by unfold replUU; split <;> simp_all

theorem collapseU_uu (t : UStr) : collapseU (95 :: 95 :: t) = collapseU (95 :: t) := by
  rw [collapseU]; simp

theorem collapseU_ne (c : Nat) (r : UStr) (h : ¬(c = 95 ∧ r.head? = some 95)) :
    collapseU (c :: r) = c :: collapseU r := by
  rw [collapseU]; simp only [h, ↓reduceIte]

theorem collapse_repl : ∀ n (v : UStr), v.length ≤ n →
    collapseU (replUU v) = collapseU v ∧ collapseU (95 :: replUU v) = collapseU (95 :: v)
  | 0, v, h => by
    cases v with
    | nil => simp [replUU, collapseU]
    | cons _ _ => simp at h
  | n + 1, [], _ => by simp [replUU, collapseU]
  | n + 1, c :: r, h => by
    by_cases hc : c = 95 ∧ r.head? = some 95
    · obtain ⟨rfl, hr⟩ := hc
      cases r with
      | nil => simp at hr
      | cons y t =>
        simp at hr; subst hr
        have ih := collapse_repl n t (by simp at h; omega)
        have e1 : replUU (95 :: 95 :: t) = 95 :: replUU t := by
          rw [replUU]; simp
        rw [e1]
        constructor
        · rw [ih.2, collapseU_uu]
        · rw [collapseU_uu, collapseU_uu, collapseU_uu, ih.2]
    · have e1 : replUU (c :: r) = c :: replUU r := by rw [replUU]; simp [hc]
      have ih := collapse_repl n r (by simp at h; omega)
      have hc' : ¬(c = 95 ∧ (replUU r).head? = some 95) := by rw [replUU_head]; exact hc
      have p1 : collapseU (c :: replUU r) = collapseU (c :: r) := by
        rw [collapseU_ne c _ hc', collapseU_ne c _ hc, ih.1]
      rw [e1]
      refine ⟨p1, ?_⟩
      by_cases h95 : c = 95
      · subst h95
        rw [collapseU_uu, collapseU_uu, ih.2]
      · have hn : ∀ w : UStr, ¬((95 : Nat) = 95 ∧ (c :: w).head? = some 95) := by
          intro w; simp [h95]
        rw [collapseU_ne 95 _ (hn _), collapseU_ne 95 _ (hn _), p1]

theorem collapse_id : ∀ v : UStr, hasUU v = false → collapseU v = v
  | [] => fun _ => rfl
  | c :: r => by
    intro h
    simp only [hasUU, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    simp [collapseU, h.1, collapse_id r h.2]

theorem replUU_len : ∀ v : UStr, (replUU v).length ≤ v.length ∧ (hasUU v = true → (replUU v).length < v.length)
  | [] => by simp [replUU, hasUU]
  | c :: r => by
    have ih := replUU_len r
    unfold replUU
    split
    · rename_i hc
      obtain ⟨_, hr⟩ := hc
      cases r with
      | nil => simp at hr
      | cons y t =>
        have := (replUU_len t).1
        simp; omega
    · rename_i hc
      simp only [hasUU, List.length_cons, Bool.or_eq_true, decide_eq_true_eq, hc, false_or]
      exact ⟨by omega, fun h => by have := ih.2 h; omega⟩

theorem condense_eq : ∀ n (v : UStr), v.length < n → condense n v = collapseU v
  | 0, _, h => by simp at h
  | n + 1, v, h => by
    unfold condense
    split
    · rename_i hu
      have hl := (replUU_len v).2 hu
      rw [condense_eq n (replUU v) (by omega), (collapse_repl _ v (Nat.le_refl _)).1]
    · rename_i hu
      rw [collapse_id v (by simpa using hu)]

theorem hasUU_collapse : ∀ v : UStr, hasUU (collapseU v) = false
  | [] => rfl
  | c :: r => by
    unfold collapseU
    split
    · exact hasUU_collapse r
    · rename_i hc
      simp only [hasUU, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨?_, hasUU_collapse r⟩
      intro ⟨h1, h2⟩
      apply hc; refine ⟨h1, ?_⟩
      -- the head of `collapseU r` is the head of `r`
      have hh : ∀ w : UStr, (collapseU w).head? = some 95 → w.head? = some 95 := by
        intro w; induction w with
        | nil => simp [collapseU]
        | cons x xs ihx =>
          unfold collapseU; split
          · rename_i hx; intro _; simp [hx.1]
          · simp
      exact hh r h2

theorem mem_collapse : ∀ (v : UStr) (c : Nat), c ∈ collapseU v → c ∈ v
  | [] => by simp [collapseU]
  | x :: r => by
    intro c hc
    unfold collapseU at hc
    split at hc
    · exact List.mem_cons_of_mem _ (mem_collapse r c hc)
    · simp at hc; rcases hc with h | h
      · simp [h]
      · exact List.mem_cons_of_mem _ (mem_collapse r c h)

theorem mem_replaceCh (a b : Nat) (s : UStr) (c : Nat) (hc : c ∈ replaceCh a b s) (hb : c ≠ b) : c ∈ s ∧ c ≠ a := by
  simp only [replaceCh, List.mem_map] at hc
  obtain ⟨x, hx, e⟩ := hc
  split at e
  · exact absurd e.symm hb
  · subst e; exact ⟨hx, by assumption⟩

/-- `Prepared.normalize(name)` (`__init__.py:957-969`) and `legacy_normalize` (`:971-977`), for
every `str`: the `while "__" in value` loop ends within the model's bound and leaves `value`
with every run of `_` merged into one (1: so `a___b` gives `a_b`, which one replacement pass would
not); after `lower()` and `-`/`.` to `_` (1); the result has no `__` (2), no `-` and no `.` (3);
`legacy_normalize` is `lower()` with `-` as `_` and keeps `.` (4). -/
def NormalizeRules : Prop :=
  (∀ n : UStr, normalize n = collapseU (replaceCh 46 95 (replaceCh 45 95 (lowerS n)))) ∧
  (∀ n : UStr, hasUU (normalize n) = false) ∧
  (∀ n : UStr, 45 ∉ normalize n ∧ 46 ∉ normalize n) ∧
  (∀ n : UStr, legacyNormalize n = (lowerS n).map fun c => if c = 45 then 95 else c)

theorem normalizeRules_proven : NormalizeRules := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ⟨fun h => ?_, fun h => ?_⟩, fun n => rfl⟩
  · unfold normalize; simp only; exact condense_eq _ _ (by omega)
  · unfold normalize; simp only; rw [condense_eq _ _ (by omega)]; exact hasUU_collapse _
  · unfold normalize at h; simp only at h; rw [condense_eq _ _ (by omega)] at h
    have h1 := mem_collapse _ _ h
    have h2 := mem_replaceCh 46 95 _ 45 h1 (by decide)
    have h3 := mem_replaceCh 45 95 _ 45 h2.1 (by decide)
    exact h3.2 rfl
  · unfold normalize at h; simp only at h; rw [condense_eq _ _ (by omega)] at h
    have h1 := mem_collapse _ _ h
    have h2 := mem_replaceCh 46 95 _ 46 h1 (by decide)
    exact h2.2 rfl

/-! ### `_name_from_stem` -/

theorem rfindAux_absent (c : Nat) : ∀ (p : UStr) (i : Nat) (b : Int), c ∉ p → rfindAux c p i b = b
  | [], _, _, _ => rfl
  | x :: xs, i, b, h => by
    have hx : x ≠ c := fun e => h (by simp [e])
    simp only [rfindAux, hx, ↓reduceIte]
    exact rfindAux_absent c xs (i + 1) b (fun e => h (by simp [e]))

theorem rfindAux_last (c : Nat) : ∀ (a e : UStr) (i : Nat) (b : Int), c ∉ e →
    rfindAux c (a ++ c :: e) i b = i + a.length
  | [], e, i, b, h => by simp [rfindAux, rfindAux_absent c e (i + 1) i h]
  | x :: xs, e, i, b, h => by
    simp only [List.cons_append, rfindAux]
    rw [rfindAux_last c xs e (i + 1) _ h]; simp; omega

/-- `_name_from_stem(stem)` (`__init__.py:1049-1064`) with `os.path.splitext`
(`genericpath._splitext`): a stem `n.dist-info` or `n.egg-info` (`n` non-empty, not starting
with `.`, no `/`) gives the part of `n` before its first `-` (1, 2), all of `n` without a `-`
(3); a stem with no `.` (4) or whose only `.` is the leading one (5: `.dist-info` has no
extension) gives `None`; an extension other than those two exactly (6: case matters) gives
`None`. -/
def NameFromStemRules : Prop :=
  (∀ n : UStr, n ≠ [] → n.head? ≠ some 46 → 47 ∉ n →
    nameFromStem (n ++ u ".dist-info") = some (partitionS n [45]).1 ∧
    nameFromStem (n ++ u ".egg-info") = some (partitionS n [45]).1) ∧
  (∀ a b : UStr, 45 ∉ a → (partitionS (a ++ 45 :: b) [45]).1 = a) ∧
  (∀ n : UStr, 45 ∉ n → (partitionS n [45]).1 = n) ∧
  (∀ s : UStr, 46 ∉ s → nameFromStem s = none) ∧
  (∀ e : UStr, 46 ∉ e → 47 ∉ e → nameFromStem (46 :: e) = none) ∧
  (∀ s : UStr, (splitext s).2 ≠ u ".dist-info" → (splitext s).2 ≠ u ".egg-info" → nameFromStem s = none)

theorem splitext_ext (n e : UStr) (hn : n ≠ []) (hh : n.head? ≠ some 46) (h47 : 47 ∉ n)
    (he46 : 46 ∉ e) (he47 : 47 ∉ e) : splitext (n ++ 46 :: e) = (n, 46 :: e) := by
  have hs : rfindCh 47 (n ++ 46 :: e) = -1 := by
    unfold rfindCh; apply rfindAux_absent; simp; exact ⟨h47, he47⟩
  have hd : rfindCh 46 (n ++ 46 :: e) = n.length := by
    unfold rfindCh; rw [rfindAux_last 46 n e 0 _ he46]; simp
  obtain ⟨x, xs, rfl⟩ : ∃ x xs, n = x :: xs := by cases n with | nil => exact absurd rfl hn | cons x xs => exact ⟨x, xs, rfl⟩
  have hx : x ≠ 46 := by simpa using hh
  unfold splitext
  simp only [hs, hd]
  have hlt : ((x :: xs).length : Int) > -1 := by omega
  simp only [hlt, ↓reduceIte]
  have hl : leadDots ((x :: xs) ++ 46 :: e) ((x :: xs).length : Int).toNat
      ((x :: xs) ++ 46 :: e).length ((-1 : Int) + 1).toNat = true := by
    simp [leadDots, hx]
  simp only [hl, ↓reduceIte]
  simp [List.drop_append]

theorem splitext_nodot (s : UStr) (h : 46 ∉ s) : splitext s = (s, []) := by
  unfold splitext
  have hd : rfindCh 46 s = -1 := by unfold rfindCh; exact rfindAux_absent 46 s 0 _ h
  have hs : rfindCh 47 s ≥ -1 := by
    unfold rfindCh
    suffices ∀ (p : UStr) (i : Nat) (b : Int), b ≥ -1 → rfindAux 47 p i b ≥ -1 from this s 0 (-1) (Int.le_refl _)
    intro p; induction p with
    | nil => intro i b hb; simpa [rfindAux] using hb
    | cons y ys ih => intro i b hb; simp only [rfindAux]; apply ih; split <;> omega
  simp only [hd]
  have : ¬ ((-1 : Int) > rfindCh 47 s) := by omega
  simp [this]

theorem nameFromStemRules_proven : NameFromStemRules := by
  refine ⟨fun n hn hh h47 => ?_, fun a b h => by rw [partition_at 45 a b h],
    fun n h => by rw [partition_absent 45 n h], fun s h => ?_, fun e h46 h47 => ?_, fun s h1 h2 => ?_⟩
  · have hd : u ".dist-info" = 46 :: u "dist-info" := rfl
    have hg : u ".egg-info" = 46 :: u "egg-info" := rfl
    have hd1 : 46 ∉ u "dist-info" := by decide
    have hd2 : 47 ∉ u "dist-info" := by decide
    have hg1 : 46 ∉ u "egg-info" := by decide
    have hg2 : 47 ∉ u "egg-info" := by decide
    constructor
    · rw [hd]; unfold nameFromStem; rw [splitext_ext n _ hn hh h47 hd1 hd2]; simp [← hd]; rfl
    · rw [hg]; unfold nameFromStem; rw [splitext_ext n _ hn hh h47 hg1 hg2]
      simp only [← hg]
      have : u ".egg-info" ≠ u ".dist-info" := by decide
      simp [this]; rfl
  · unfold nameFromStem; rw [splitext_nodot s h]
    have : ([] : UStr) ≠ u ".dist-info" ∧ ([] : UStr) ≠ u ".egg-info" := by decide
    simp [this]
  · unfold nameFromStem
    have : splitext (46 :: e) = (46 :: e, []) := by
      unfold splitext
      have hs : rfindCh 47 (46 :: e) = -1 := by
        unfold rfindCh; apply rfindAux_absent; simp; exact h47
      have hd : rfindCh 46 (46 :: e) = 0 := by
        unfold rfindCh; have := rfindAux_last 46 [] e 0 (-1) h46; simpa using this
      simp [hs, hd, leadDots]
    rw [this]
    have : ([] : UStr) ≠ u ".dist-info" ∧ ([] : UStr) ≠ u ".egg-info" := by decide
    simp [this]
  · unfold nameFromStem; simp [h1, h2]

/-! ### `FileHash`, `Pair.parse`, the requirement conversion -/

theorem strip_def (s : UStr) : stripS s = ((s.dropWhile isSp).reverse.dropWhile isSp).reverse := rfl

/-- `FileHash(spec)` (`__init__.py:392-393`): the part before the first `=` is the mode and the
rest (with any later `=`) the value (1); without `=` the mode is the whole spec and the value
empty (2); `__repr__` (`:395-396`) is `<FileHash mode: M value: V>` (3).
`Pair.parse(text)` (`_collections.py:32-34`): with an `=`, the stripped parts before the first one
and after it (4); without, `TypeError` from the namedtuple (5). -/
def FileHashPairRules : Prop :=
  (∀ a b : UStr, 61 ∉ a → fileHash (a ++ 61 :: b) = (a, b)) ∧
  (∀ s : UStr, 61 ∉ s → fileHash s = (s, [])) ∧
  (∀ m v : UStr, fileHashRepr m v = u "<FileHash mode: " ++ m ++ u " value: " ++ v ++ u ">") ∧
  (∀ {O : Type} (a b : UStr), 61 ∉ a → pairParse (O := O) (a ++ 61 :: b) = .ok (stripS a, stripS b)) ∧
  (∀ {O : Type} (s : UStr), 61 ∉ s →
    pairParse (O := O) s = .error (mkE "TypeError" "Pair.__new__() missing 1 required positional argument: 'value'"))

theorem fileHashPairRules_proven : FileHashPairRules := by
  refine ⟨fun a b h => ?_, fun s h => ?_, fun m v => rfl, fun a b h => ?_, fun s h => ?_⟩
  · have : u "=" = [61] := rfl
    simp [fileHash, this, partition_at 61 a b h]
  · have : u "=" = [61] := rfl
    simp [fileHash, this, partition_absent 61 s h]
  · have : u "=" = [61] := rfl
    simp [pairParse, split1, this, partition_at 61 a b h]
  · have : u "=" = [61] := rfl
    simp [pairParse, split1, this, partition_absent 61 s h]

/-- `quoted_marker(section)` and `url_req_space` of `_convert_egg_info_reqs_to_simple_reqs`
(`__init__.py:705-725`): no section or an empty one gives no marker (1, 2); an extra alone
(no `:`) gives `; extra == "x"` (3); `:m` (no extra) gives `; m` (4); `x:m` with both non-empty
gives `; (m) and extra == "x"` (5); `x:` gives `; extra == "x"` (6); each requirement is its
text, one space when it holds `@`, then the marker of its section (7). -/
def QuotedMarkerRules : Prop :=
  quotedMarker none = [] ∧ quotedMarker (some []) = [] ∧
  (∀ x : UStr, x ≠ [] → 58 ∉ x → quotedMarker (some x) = u "; extra == \"" ++ x ++ u "\"") ∧
  (∀ m : UStr, m ≠ [] → quotedMarker (some (58 :: m)) = u "; " ++ m) ∧
  (∀ x m : UStr, x ≠ [] → m ≠ [] → 58 ∉ x →
    quotedMarker (some (x ++ 58 :: m)) = u "; (" ++ m ++ u ") and extra == \"" ++ x ++ u "\"") ∧
  (∀ x : UStr, x ≠ [] → 58 ∉ x → quotedMarker (some (x ++ [58])) = u "; extra == \"" ++ x ++ u "\"") ∧
  (∀ ps : List Pair, convertReqs ps =
    ps.map fun p => p.value ++ (if p.value.contains 64 then [32] else []) ++ quotedMarker p.name)

theorem quotedMarkerRules_proven : QuotedMarkerRules := by
  have hc : u ":" = [58] := rfl
  have a1 : ∀ y : UStr, u "; " ++ (u "extra == \"" ++ y) = u "; extra == \"" ++ y := by
    intro y; rw [← List.append_assoc]; rfl
  have a2 : ∀ y z : UStr, u "; " ++ (u "(" ++ (y ++ (u ")" ++ (u " and " ++ (u "extra == \"" ++ z))))) =
      u "; (" ++ (y ++ (u ") and extra == \"" ++ z)) := by
    intro y z; rw [← List.append_assoc]
    have : u ")" ++ (u " and " ++ (u "extra == \"" ++ z)) = u ") and extra == \"" ++ z := by
      rw [← List.append_assoc, ← List.append_assoc]; rfl
    rw [this]; rfl
  refine ⟨by decide, by decide, fun x hx h => ?_, fun m hm => ?_, fun x m hx hm h => ?_,
    fun x hx h => ?_, fun ps => rfl⟩
  · simp [quotedMarker, hc, partition_absent 58 x h, makeCondition, hx, a1]
  · have := partition_at 58 [] m (by simp)
    simp at this
    simp [quotedMarker, hc, this, makeCondition, hm]
  · simp [quotedMarker, hc, partition_at 58 x m h, makeCondition, hx, hm, a2]
  · have := partition_at 58 x [] h
    simp [quotedMarker, hc, this, makeCondition, hx, a1]

end PyLean.ImportSys.Meta
