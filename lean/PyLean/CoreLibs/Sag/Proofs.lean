import PyLean.CoreLibs.Sag.Laws

/-! Sag: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Sag
open PyLean.CoreLibs.Flp (T cs)

theorem link_is : ∀ (l : List Wide) (e : Wide), link_ l e = l ++ [e]
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, e => by rw [link_, link_is (b :: l) e]; rfl
theorem wcschr_none {d : Nat} : ∀ {p : Wide}, d ∉ p → wcschr_ d p = none
  | [], _ => rfl
  | c :: p, h => by
    rw [wcschr_, if_neg (fun e : c = d => h (by rw [e]; exact List.mem_cons_self)), wcschr_none fun q => h (List.mem_cons_of_mem _ q)]
theorem wcschr_some {d : Nat} : ∀ {p : Wide} (r : Wide), d ∉ p → wcschr_ d (p ++ d :: r) = some (d :: r)
  | [], r, _ => if_pos rfl
  | c :: p, r, h => by
    rw [List.cons_append, wcschr_, if_neg (fun e : c = d => h (by rw [e]; exact List.mem_cons_self)), wcschr_some r fun q => h (List.mem_cons_of_mem _ q)]
theorem count_is {d : Nat} : ∀ (ps : List Wide), ps ≠ [] → (∀ p ∈ ps, d ∉ p) → ∀ (k : Nat) (n : Int), (join d ps).length < k → count_ d k (join d ps) n = n + ps.length - 1
  | [], h, _, _, _, _ => absurd rfl h
  | [p], _, h, k + 1, n, _ => by
    rw [join, count_, wcschr_none (h p List.mem_cons_self)]
    simp
  | p :: q :: l, _, h, k + 1, n, b => by
    rw [join] at b ⊢
    rw [count_, wcschr_some _ (h p List.mem_cons_self)]
    have := count_is (q :: l) (by simp) (fun x m => h x (List.mem_cons_of_mem _ m)) k (n + 1) (by simp at b; omega)
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [this]; simp; omega

section
variable {O Q S : Type} (W : World O Q S)
theorem free_is : ∀ (l : List Wide) (s : S), free_ W l s = freed W l s
  | [], _ => rfl
  | _ :: l, _ => free_is l _
theorem copy_is (to : Target) : ∀ (l : List Wide) (s : S), Copied W to l s (copy_ W to l s).1 (copy_ W to l s).2
  | [], _ => .over
  | v :: l, s => by
    unfold copy_
    rcases h : W.append to v s with ⟨_ | q, t⟩
    · exact .next h (copy_is to l t)
    · exact .fails h
theorem copied_one {to : Target} {l : List Wide} {s t u : S} {q r : Option Q} (h : Copied W to l s q t) (k : Copied W to l s r u) : q = r ∧ t = u := by
  induction h with
  | over => cases k; exact ⟨rfl, rfl⟩
  | fails p => cases k with
    | fails p' => rw [p] at p'; cases p'; exact ⟨rfl, rfl⟩
    | next p' => rw [p] at p'; cases p'
  | next p _ ih => cases k with
    | fails p' => rw [p] at p'; cases p'
    | next p' k => rw [p] at p'; cases p'; exact ih k
theorem fills_one {v : O} {i : Nat} {l : List Wide} {s : St O S} {a b : Option O × St O S} (h : Fills W v i l s a) (k : Fills W v i l s b) : a = b := by
  induction h with
  | over => cases k; rfl
  | fails q => cases k with
    | fails p => rw [q] at p; cases p; rfl
    | next p => rw [q] at p; cases p
  | next q _ ih => cases k with
    | fails p => rw [q] at p; cases p
    | next p h => rw [q] at p; cases p; exact ih h
theorem listed_one {n : Int} {l : List Wide} {s : St O S} {a b : Option O × St O S} (h : Listed W n l s a) (k : Listed W n l s b) : a = b := by
  cases o : (W.newList n s).1 with
  | none => exact (h.1 o).trans (k.1 o).symm
  | some v => exact fills_one W (h.2 v o) (k.2 v o)
theorem parts_is {d : Nat} (v : O) : ∀ (ps : List Wide), ps ≠ [] → (∀ p ∈ ps, d ∉ p) → ∀ (k i : Nat) (s : St O S), (join d ps).length < k → Fills W v i ps s (parts_ W d v k i (join d ps) s)
  | [], h, _, _, _, _, _ => absurd rfl h
  | [p], _, h, k + 1, i, s, _ => by
    rw [join, parts_, wcschr_none (h p List.mem_cons_self)]
    simp only [Option.getD_none, List.length_nil, Nat.sub_zero, List.take_length, if_pos]
    rcases c : W.str p s with ⟨_ | w, t⟩
    · exact .fails c
    · exact .next c .over
  | p :: q :: l, _, h, k + 1, i, s, b => by
    rw [join] at b ⊢
    rw [parts_, wcschr_some _ (h p List.mem_cons_self)]
    have e : (p ++ d :: join d (q :: l)).take ((p ++ d :: join d (q :: l)).length - (d :: join d (q :: l)).length) = p := by
      rw [List.length_append, Nat.add_sub_cancel, List.take_left']; rfl
    simp only [Option.getD_some, e]
    rcases c : W.str p s with ⟨_ | w, t⟩
    · exact .fails c
    · refine .next c ?_
      simp only [List.drop_succ_cons, List.drop_zero, reduceCtorEq, ite_false]
      exact parts_is v (q :: l) (by simp) (fun x m => h x (List.mem_cons_of_mem _ m)) k (i + 1) _ (by simp at b; omega)
theorem argvLoop_is (v : O) (argv : Nat → Wide) : ∀ (k i : Nat) (s : St O S), Fills W v i ((List.range' i k).map argv) s (argvLoop_ W v argv k i s)
  | 0, _, _ => .over
  | k + 1, i, s => by
    rw [List.range'_succ, List.map_cons, argvLoop_]
    rcases c : W.str (argv i) s with ⟨_ | w, t⟩
    · exact .fails c
    · exact .next c (argvLoop_is v argv k (i + 1) _)
theorem makeArgv_is (argc : Int) (argv : Nat → Wide) (s : St O S) : Listed W argc ((List.range argc.toNat).map argv) s (makeArgv_ W argc argv s) := by
  unfold Listed makeArgv_
  rcases W.newList argc s with ⟨_ | v, t⟩
  · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  · exact ⟨fun h => by (cases h), fun _ h => by cases h; rw [List.range_eq_range']; exact argvLoop_is W _ argv _ 0 _⟩
theorem makepath_is (parts : List Wide) (d : Nat) (s : St O S) (h : parts ≠ []) (k : ∀ p ∈ parts, d ∉ p) : Listed W parts.length parts s (makepath_ W (join d parts) d s) := by
  unfold Listed makepath_
  rw [count_is parts h k _ 1 (Nat.lt_succ_self _), show (1 : Int) + parts.length - 1 = parts.length by omega]
  dsimp only
  rcases W.newList parts.length s with ⟨_ | v, t⟩
  · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  · exact ⟨fun h => by (cases h), fun _ e => by cases e; exact parts_is W _ parts h k _ 0 _ (Nat.lt_succ_self _)⟩
end
/-- Each text is joined of parts without delim. -/
theorem parts_of (d : Nat) : ∀ path : Wide, ∃ ps : List Wide, ps ≠ [] ∧ (∀ p ∈ ps, d ∉ p) ∧ join d ps = path
  | [] => ⟨[[]], by simp, by simp, rfl⟩
  | c :: path => by
    obtain ⟨ps, a, b, e⟩ := parts_of d path
    by_cases h : c = d
    · refine ⟨[] :: ps, by simp, fun p m => ?_, ?_⟩
      · rcases List.mem_cons.1 m with q | q
        · rw [q]; simp
        · exact b p q
      · cases ps with
        | nil => exact absurd rfl a
        | cons q l => rw [join, e, h]; rfl
    · cases ps with
      | nil => exact absurd rfl a
      | cons q l =>
        refine ⟨(c :: q) :: l, by simp, fun p m => ?_, ?_⟩
        · rcases List.mem_cons.1 m with r | r
          · rw [r]; intro z
            rcases List.mem_cons.1 z with y | y
            · exact h y.symm
            · exact b q List.mem_cons_self y
          · exact b p (List.mem_cons_of_mem _ r)
        · cases l with
          | nil => rw [join] at e ⊢; rw [e]
          | cons r l => rw [join] at e ⊢; rw [← e]; rfl

theorem law : Law fns where
  alloc W v s := by
    dsimp only [fns, alloc_]
    refine ⟨fun h => by simp [h], fun h => ⟨fun k => by simp [h, k], fun k => by simp [h, k]⟩⟩
  append W l v s := by
    dsimp only [fns, append_]
    rcases alloc_ W v s with ⟨_ | x, t⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    · exact ⟨fun h => by (cases h), fun _ h => by cases h; dsimp only; rw [link_is]⟩
  clear W l s := by dsimp only [fns, clear_]; rw [free_is]
  readWarn W l x s q t h := by
    obtain ⟨a, b⟩ := copied_one W h (copy_is W .options l s)
    dsimp only [fns, readWarn_]
    rcases e : copy_ W .options l s with ⟨_ | x, u⟩ <;> rw [e] at a b <;> cases a <;> cases b
    · exact ⟨fun _ => by simp only [clear_, free_is], fun k => absurd rfl k⟩
    · exact ⟨fun k => by (cases k), fun _ => rfl⟩
  readX W x l s q t h := by
    obtain ⟨a, b⟩ := copied_one W h (copy_is W .xoptions l s)
    dsimp only [fns, readX_]
    rcases e : copy_ W .xoptions l s with ⟨_ | x, u⟩ <;> rw [e] at a b <;> cases a <;> cases b
    · exact ⟨fun _ => by simp only [clear_, free_is], fun k => absurd rfl k⟩
    · exact ⟨fun k => by (cases k), fun _ => rfl⟩
  makepath W parts d s _ h k := makepath_is W parts d s h k
  setPath W path s := by
    dsimp only [fns, setPath_, DELIM]
    rcases makepath_ W path 58 s with ⟨_ | v, t⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    · exact ⟨fun h => by (cases h), fun _ h => by cases h; exact ⟨fun p => if_pos p, fun p => if_neg fun n => n p⟩⟩
  makeArgv W argc argv s := makeArgv_is W argc argv s
  setArgvEx W argc argv update s n a h k := by
    obtain ⟨runtime, calloc, wcsdup, freeValue, freeNode, append, newList, str, setItem, setObject, setObjectStr, path0, getAttr, insert, isolated⟩ := W
    have e : atLeastOne_ argc argv = (n, a) := by
      cases argv with
      | none => obtain ⟨p, q⟩ := h (.inr rfl); subst p; subst q; rfl
      | some b =>
        by_cases c : argc < 1
        · obtain ⟨p, q⟩ := h (.inl c); subst p; subst q; exact if_pos c
        · obtain ⟨p, q⟩ := k b (by omega) rfl; subst p; subst q; exact if_neg c
    dsimp only [fns]
    unfold setArgvEx_
    rw [e]
    dsimp only
    rcases makeArgv_ _ n a s with ⟨_ | av, t⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    refine ⟨fun h => by (cases h), fun _ h => ?_⟩
    cases h
    dsimp only
    refine ⟨fun p => if_pos p, fun p => ?_⟩
    rw [if_neg (fun n => n p)]
    refine ⟨fun u => if_neg fun n => n u, fun u => ?_⟩
    rw [if_pos u]
    refine ⟨fun z => if_neg fun n => n z, fun z => ?_⟩
    rw [if_pos z]
    rcases path0 ((List.range n.toNat).map a) (setObjectStr (cs "argv") av t).2 with ⟨r, _ | p0, u⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    refine ⟨fun h => by (cases h), fun _ h => ?_⟩
    cases h
    dsimp only
    refine ⟨fun g => if_pos g, fun g => ?_⟩
    rw [if_neg (Int.not_lt.2 g)]
    rcases getAttr (cs "path") u with ⟨r, _ | l, w⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    refine ⟨fun h => by (cases h), fun _ h => ?_⟩
    cases h
    exact ⟨fun i => if_pos i, fun i => if_neg (Int.not_lt.2 i)⟩
  setArgv W argc argv s := by
    dsimp only [fns, setArgv_]
    exact ⟨fun h => by rw [if_pos h], fun h => by rw [if_neg h]⟩

/-! What has the laws gives the answers of the functions as they are written. -/
section
variable {F : Fns} (q : Law F) {O Q S : Type} (W : World O Q S)
include q
theorem alloc_det (v : Wide) (s : S) : F.alloc W v s = alloc_ W v s := by
  have h := q.alloc W v s
  have k := law.alloc W v s
  cases c : (W.calloc (W.runtime s)).1 with
  | false => exact (h.1 c).trans (k.1 c).symm
  | true => cases d : (W.wcsdup v (W.calloc (W.runtime s)).2).1 with
    | false => exact ((h.2 c).1 d).trans ((k.2 c).1 d).symm
    | true => exact ((h.2 c).2 d).trans ((k.2 c).2 d).symm
theorem append_det (l : List Wide) (v : Wide) (s : S) : F.append W l v s = append_ W l v s := by
  have h := q.append W l v s
  have k := law.append W l v s
  rw [alloc_det q W v s] at h
  cases c : (alloc_ W v s).1 with
  | none => exact (h.1 c).trans (k.1 c).symm
  | some x => exact (h.2 x c).trans (k.2 x c).symm
theorem clear_det (l : List Wide) (s : S) : F.clear W l s = clear_ W l s := (q.clear W l s).trans (law.clear W l s).symm
theorem readWarn_det (l : Kept) (s : S) : F.readWarn W l s = readWarn_ W l s := by
  have h := q.readWarn W l.warn l.xopt s _ _ (copy_is W .options l.warn s)
  have k := law.readWarn W l.warn l.xopt s _ _ (copy_is W .options l.warn s)
  by_cases c : (copy_ W .options l.warn s).1 = none
  · exact (h.1 c).trans (k.1 c).symm
  · exact (h.2 c).trans (k.2 c).symm
theorem readX_det (l : Kept) (s : S) : F.readX W l s = readX_ W l s := by
  have h := q.readX W l.warn l.xopt s _ _ (copy_is W .xoptions l.xopt s)
  have k := law.readX W l.warn l.xopt s _ _ (copy_is W .xoptions l.xopt s)
  by_cases c : (copy_ W .xoptions l.xopt s).1 = none
  · exact (h.1 c).trans (k.1 c).symm
  · exact (h.2 c).trans (k.2 c).symm
theorem makepath_det (path : Wide) (d : Nat) (s : St O S) (z : d ≠ 0) : F.makepath W path d s = makepath_ W path d s := by
  obtain ⟨ps, a, b, e⟩ := parts_of d path
  rw [← e]
  exact listed_one W (q.makepath W ps d s z a b) (makepath_is W ps d s a b)
theorem setPath_det (path : Wide) (s : St O S) : F.setPath W path s = setPath_ W path s := by
  have h := q.setPath W path s
  have k := law.setPath W path s
  rw [makepath_det q W path 58 s (by decide)] at h
  cases c : (makepath_ W path 58 s).1 with
  | none => exact (h.1 c).trans (k.1 c).symm
  | some v =>
    by_cases d : (W.setObject (cs "path") v (makepath_ W path 58 s).2).1 = 0
    · exact ((h.2 v c).2 d).trans ((k.2 v c).2 d).symm
    · exact ((h.2 v c).1 d).trans ((k.2 v c).1 d).symm
theorem makeArgv_det (argc : Int) (argv : Nat → Wide) (s : St O S) : F.makeArgv W argc argv s = makeArgv_ W argc argv s := listed_one W (q.makeArgv W argc argv s) (makeArgv_is W argc argv s)
theorem setArgvEx_det (argc : Int) (argv : Option (Nat → Wide)) (update : Int) (s : St O S) : F.setArgvEx W argc argv update s = setArgvEx_ W argc argv update s := by
  obtain ⟨n, a, x, y⟩ : ∃ (n : Int) (a : Nat → Wide), (argc < 1 ∨ argv = none → n = 1 ∧ a = fun _ => []) ∧ (∀ b, 1 ≤ argc → argv = some b → n = argc ∧ a = b) := by
    cases argv with
    | none => exact ⟨1, fun _ => [], fun _ => ⟨rfl, rfl⟩, fun _ _ h => by cases h⟩
    | some b =>
      by_cases c : argc < 1
      · exact ⟨1, fun _ => [], fun _ => ⟨rfl, rfl⟩, fun _ h => absurd h (by omega)⟩
      · exact ⟨argc, b, fun h => h.elim (fun h => absurd h c) fun h => (by cases h), fun _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
  have h := q.setArgvEx W argc argv update s n a x y
  have k := law.setArgvEx W argc argv update s n a x y
  rw [makeArgv_det q W n a s] at h
  cases c : (makeArgv_ W n a s).1 with
  | none => exact (h.1 c).trans (k.1 c).symm
  | some v =>
    replace h := h.2 v c
    replace k := k.2 v c
    by_cases d : (W.setObjectStr (cs "argv") v (makeArgv_ W n a s).2).1 = 0
    · replace h := h.2 d
      replace k := k.2 d
      by_cases u : update = 0
      · exact (h.1 u).trans (k.1 u).symm
      · replace h := h.2 u
        replace k := k.2 u
        by_cases z : (W.path0 ((List.range n.toNat).map a) (W.setObjectStr (cs "argv") v (makeArgv_ W n a s).2).2).1 = 0
        · exact (h.1 z).trans (k.1 z).symm
        · replace h := h.2 z
          replace k := k.2 z
          cases p : (W.path0 ((List.range n.toNat).map a) (W.setObjectStr (cs "argv") v (makeArgv_ W n a s).2).2).2.1 with
          | none => exact (h.1 p).trans (k.1 p).symm
          | some p0 =>
            replace h := h.2 p0 p
            replace k := k.2 p0 p
            rcases Int.lt_or_le (W.getAttr (cs "path") (W.path0 ((List.range n.toNat).map a) (W.setObjectStr (cs "argv") v (makeArgv_ W n a s).2).2).2.2).1 0 with g | g
            · exact (h.1 g).trans (k.1 g).symm
            · replace h := h.2 g
              replace k := k.2 g
              cases l : (W.getAttr (cs "path") (W.path0 ((List.range n.toNat).map a) (W.setObjectStr (cs "argv") v (makeArgv_ W n a s).2).2).2.2).2.1 with
              | none => exact (h.1 l).trans (k.1 l).symm
              | some l' =>
                replace h := h.2 l' l
                replace k := k.2 l' l
                rcases Int.lt_or_le (W.insert l' 0 p0 (W.getAttr (cs "path") (W.path0 ((List.range n.toNat).map a) (W.setObjectStr (cs "argv") v (makeArgv_ W n a s).2).2).2.2).2.2).1 0 with i | i
                · exact (h.1 i).trans (k.1 i).symm
                · exact (h.2 i).trans (k.2 i).symm
    · exact (h.1 d).trans (k.1 d).symm
theorem setArgv_det (argc : Int) (argv : Option (Nat → Wide)) (s : St O S) : F.setArgv W argc argv s = setArgv_ W argc argv s := by
  by_cases c : W.isolated s.out = 0
  · exact ((q.setArgv W argc argv s).1 c).trans ((setArgvEx_det q W _ _ _ _).trans ((law.setArgv W argc argv s).1 c).symm)
  · exact ((q.setArgv W argc argv s).2 c).trans ((setArgvEx_det q W _ _ _ _).trans ((law.setArgv W argc argv s).2 c).symm)
end
end PyLean.CoreLibs.Sag
