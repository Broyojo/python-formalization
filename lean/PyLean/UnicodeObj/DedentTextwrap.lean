import PyLean.UnicodeObj.DedentObj

/-!
`_PyUnicode_Dedent` against `textwrap.dedent` (Lib/textwrap.py:416-444), as the 3.15.2 comment
above the C function (Objects/unicodeobject.c:13645-13649) describes them:

    Dedent a string.
    Intended to dedent Python source. Unlike `textwrap.dedent`, this
    only supports spaces and tabs and doesn't normalize empty lines.

(3.14.7 said "Behaviour is expected to be an exact match of `textwrap.dedent`"; that reading is
`dedentMatchesTextwrap_firstReading_false` in `TextProps2.lean`, false on 3.15.2 as well.)

Both sides work on code points here: `pyUnicodeDedent` (`TextDedent.lean`) runs the C loops on the
units it is given, and `textwrapDedent` is the Python function. The C code walks the UTF-8 bytes;
it only compares units with `'\n'`, `' '` and `'\t'`, which no byte of a multi-byte character
equals, so the result is the same up to encoding (the byte-level model is `DedentObj.pyDedent`,
whose loops are these).
-/

namespace PyLean.UnicodeObj.DedentTextwrap

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.DedentObj

/-! ## Definitions -/

/-- The only `str.isspace` characters of `src` are `' '`, `'\t'` and `'\n'`: the case where the
comment's "only supports spaces and tabs" makes no difference. -/
def OnlySpTab (src : Str) : Prop := ∀ c ∈ src, isSpace c = true → c = 32 ∨ c = 9 ∨ c = 10

/-- `src` with every line of only spaces and tabs made empty: what `textwrap.dedent` does to blank
lines ("Entirely blank lines are normalized to a newline character", textwrap.py:427). -/
def normBlank (src : Str) : Str :=
  ((splitLines (src.length + 1) src).map fun p =>
    (if blankC p.1 then [] else p.1) ++ (if p.2 then [10] else [])).flatten

/-- The length of the common prefix of `a` and `b` made of spaces and tabs. -/
def cw : List Nat → List Nat → Nat
  | a :: as, b :: bs => if a = b ∧ isWs a = true then cw as bs + 1 else 0
  | _, _ => 0

/-! ## Lines -/

theorem nextLine_spec : ∀ src : List Nat,
    src = (nextLine src).1 ++ (if (nextLine src).2.1 then 10 :: (nextLine src).2.2 else []) ∧
    10 ∉ (nextLine src).1 ∧ ((nextLine src).2.1 = false → (nextLine src).2.2 = [])
  | [] => by simp [nextLine]
  | c :: rest => by
    by_cases hc : c = 10
    · subst hc; simp [nextLine]
    · rw [nextLine_cons c rest hc]
      obtain ⟨h1, h2, h3⟩ := nextLine_spec rest
      refine ⟨?_, ?_, h3⟩
      · rw [List.cons_append]; exact congrArg (List.cons c) h1
      · simp only [List.mem_cons, not_or]; exact ⟨fun h => hc h.symm, h2⟩

theorem gl_cons (x : Nat) : ∀ m : List Nat, m ≠ [] → (x :: m).getLast? = m.getLast?
  | [], h => absurd rfl h
  | _ :: _, _ => by simp

theorem gl_append_cons : ∀ (l : List Nat) (a : Nat) (r : List Nat), r ≠ [] →
    (l ++ a :: r).getLast? = r.getLast?
  | [], a, r, h => gl_cons a r h
  | x :: l, a, r, h => by
    rw [List.cons_append, gl_cons x _ (by simp), gl_append_cons l a r h]

theorem mem_of_gl : ∀ (l : List Nat) (a : Nat), l.getLast? = some a → a ∈ l
  | [], _, h => by simp at h
  | [x], a, h => by simp at h; simp [h]
  | x :: y :: l, a, h => by
    rw [gl_cons x (y :: l) (by simp)] at h
    exact List.mem_cons_of_mem _ (mem_of_gl (y :: l) a h)

/-- For a buffer that is empty or ends in `'\n'`: `text.split('\n')` is the lines of the C walk
and one empty string, every line of the walk is ended by `'\n'`, holds no `'\n'`, and is made of
units of the buffer. -/
theorem split_facts : ∀ (f : Nat) (src : List Nat), src.length < f →
    (src = [] ∨ src.getLast? = some 10) →
    splitNl f src = (splitLines f src).map Prod.fst ++ [[]] ∧
    ∀ p ∈ splitLines f src, p.2 = true ∧ 10 ∉ p.1 ∧ ∀ c ∈ p.1, c ∈ src
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, [], _, _ => by simp [splitNl, splitLines, nextLine]
  | f + 1, c :: rest, hf, he => by
    have hl := nextLine_len (c :: rest) (by simp)
    have hsp := nextLine_spec (c :: rest)
    generalize hn : nextLine (c :: rest) = q at hl hsp
    obtain ⟨line, nl, r⟩ := q
    obtain ⟨hd, hn10, hr⟩ := hsp
    simp only at hl hd hn10 hr
    have hsplit : splitLines (f + 1) (c :: rest) = (line, nl) :: splitLines f r := by
      simp [splitLines, hn]
    have hsnl : splitNl (f + 1) (c :: rest) = if nl then line :: splitNl f r else [line] := by
      simp [splitNl, hn]
    rw [hsplit, hsnl]
    cases nl with
    | false =>
      exfalso
      simp only [Bool.false_eq_true, if_false, List.append_nil] at hd
      rcases he with h | h
      · cases h
      · exact hn10 (hd ▸ mem_of_gl _ _ h)
    | true =>
      simp only [if_true] at hd ⊢
      have hr' : r = [] ∨ r.getLast? = some 10 := by
        by_cases h0 : r = []
        · exact .inl h0
        · rcases he with h | h
          · cases h
          · rw [hd, gl_append_cons line 10 r h0] at h; exact .inr h
      obtain ⟨ih1, ih2⟩ := split_facts f r (by simp only [List.length_cons] at hf hl; omega) hr'
      refine ⟨by rw [ih1]; simp, ?_⟩
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · refine ⟨rfl, hn10, fun x hx => ?_⟩
        rw [hd]; exact List.mem_append_left _ hx
      · obtain ⟨a, b, d⟩ := ih2 p hp
        refine ⟨a, b, fun x hx => ?_⟩
        rw [hd]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (d x hx))

/-! ## Whitespace classes -/

theorem isSpace_line (src : Str) (hs : OnlySpTab src) (l : List Nat) (h10 : 10 ∉ l)
    (hm : ∀ c ∈ l, c ∈ src) : ∀ c ∈ l, isSpace c = isWs c := by
  intro c hc
  cases hsp : isSpace c with
  | true =>
    rcases hs c (hm c hc) hsp with rfl | rfl | rfl
    · rfl
    · rfl
    · exact absurd hc h10
  | false =>
    cases hw : isWs c with
    | false => rfl
    | true =>
      exfalso
      simp only [isWs, Bool.or_eq_true, beq_iff_eq] at hw
      rcases hw with rfl | rfl <;> revert hsp <;> decide

theorem all_congr' (p q : Nat → Bool) : ∀ l : List Nat, (∀ c ∈ l, p c = q c) → l.all p = l.all q
  | [], _ => rfl
  | c :: cs, h => by
    simp only [List.all_cons, h c (by simp), all_congr' p q cs (fun x hx => h x (by simp [hx]))]

theorem strIsSpace_line (src : Str) (hs : OnlySpTab src) (l : List Nat) (h10 : 10 ∉ l)
    (hm : ∀ c ∈ l, c ∈ src) (hne : l ≠ []) : strIsSpace l = blankC l := by
  have h := all_congr' isSpace isWs l (isSpace_line src hs l h10 hm)
  unfold strIsSpace unicodeIsSpace blankC
  match l, hne with
  | [c], _ => simpa [allShape] using h
  | c :: d :: cs, _ => exact h

/-- The line class of `textwrap.dedent` (`l and not l.isspace()`) is the C one (not only spaces
and tabs), on a line of the buffer. -/
theorem nonblank_line (src : Str) (hs : OnlySpTab src) (l : List Nat) (h10 : 10 ∉ l)
    (hm : ∀ c ∈ l, c ∈ src) : (l.length != 0 && !strIsSpace l) = !blankC l := by
  by_cases hne : l = []
  · subst hne; rfl
  · rw [strIsSpace_line src hs l h10 hm hne]
    have : l.length ≠ 0 := by simpa using hne
    simp [this]

/-- The output rule of `textwrap.dedent` for a line of the buffer. -/
theorem out_line (src : Str) (hs : OnlySpTab src) (l : List Nat) (h10 : 10 ∉ l)
    (hm : ∀ c ∈ l, c ∈ src) (m : Nat) :
    (if !strIsSpace l then l.drop m else []) = (if blankC l then [] else l.drop m) := by
  by_cases hne : l = []
  · subst hne; simp
  · rw [strIsSpace_line src hs l h10 hm hne]
    cases blankC l <;> rfl

/-! ## `'\n'.join` -/

theorem inter_cons (sep x : List Nat) : ∀ xs : List (List Nat),
    ((x :: xs).intersperse sep).flatten = x ++ (xs.map (sep ++ ·)).flatten
  | [] => by simp [List.intersperse]
  | y :: ys => by
    have : (x :: y :: ys).intersperse sep = x :: sep :: (y :: ys).intersperse sep := rfl
    rw [this, List.flatten_cons, List.flatten_cons, inter_cons sep y ys]
    simp [List.append_assoc]

theorem shift_nl : ∀ t : List (List Nat),
    (t.map ([10] ++ ·)).flatten ++ [10] = [10] ++ (t.map (· ++ [10])).flatten
  | [] => rfl
  | a :: t => by
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [shift_nl t]

theorem flat_inter : ∀ xs : List (List Nat),
    ((xs ++ [[]]).intersperse [10]).flatten = (xs.map (· ++ [10])).flatten
  | [] => by simp [List.intersperse]
  | x :: t => by
    rw [List.cons_append, inter_cons, List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [List.append_assoc, shift_nl t]

theorem mapM_some {α β : Type} (f : α → Option β) (h : α → β) : ∀ ps : List α,
    (∀ p ∈ ps, f p = some (h p)) → ps.mapM f = some (ps.map h)
  | [], _ => rfl
  | p :: ps, hp => by
    rw [List.mapM_cons, hp p (by simp), mapM_some f h ps (fun q hq => hp q (by simp [hq]))]
    rfl

/-! ## Lexicographic order of `str` -/

theorem strLt_irrefl : ∀ a : Str, strLt a a = false
  | [] => rfl
  | x :: as => by simp [strLt, strLt_irrefl as]

theorem strLt_trans : ∀ a b c : Str, strLt a b = true → strLt b c = true → strLt a c = true
  | [], [], _, h, _ => by simp [strLt] at h
  | [], _ :: _, [], _, h => by simp [strLt] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [strLt] at h
  | _ :: _, _ :: _, [], _, h => by simp [strLt] at h
  | x :: as, y :: bs, z :: cs, h1, h2 => by
    simp only [strLt, beq_iff_eq] at h1 h2 ⊢
    by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · subst hxz; simp only [if_true] at h1 h2 ⊢; exact strLt_trans as bs cs h1 h2
      · simp only [if_true, hxz, if_false] at h1 h2 ⊢; exact h2
    · simp only [hxy, if_false, decide_eq_true_eq] at h1
      by_cases hyz : y = z
      · subst hyz; simp only [hxy, if_false, decide_eq_true_eq]; exact h1
      · simp only [hyz, if_false, decide_eq_true_eq] at h2
        have : x ≠ z := by omega
        simp only [this, if_false, decide_eq_true_eq]; omega

theorem strLt_total : ∀ a b : Str, strLt a b = false → strLt b a = false → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [strLt] at h
  | _ :: _, [], _, h => by simp [strLt] at h
  | x :: as, y :: bs, h1, h2 => by
    simp only [strLt, beq_iff_eq] at h1 h2
    by_cases hxy : x = y
    · subst hxy
      simp only [if_true] at h1 h2
      rw [strLt_total as bs h1 h2]
    · have hyx : y ≠ x := fun h => hxy h.symm
      simp only [hxy, hyx, if_false, decide_eq_false_iff_not] at h1 h2
      omega

/-- `min(...)`: a member, and nothing is below it. -/
theorem minFold (ls : List Str) : ∀ m : Str,
    let r := ls.foldl (fun m x => if strLt x m then x else m) m
    r ∈ m :: ls ∧ ∀ y ∈ m :: ls, strLt y r = false := by
  induction ls with
  | nil => intro m; simp [strLt_irrefl]
  | cons x ls ih =>
    intro m
    simp only [List.foldl_cons]
    by_cases hxm : strLt x m = true
    · rw [if_pos hxm]
      obtain ⟨hmem, hlo⟩ := ih x
      generalize List.foldl (fun m x => if strLt x m then x else m) x ls = r at hmem hlo ⊢
      refine ⟨List.mem_cons_of_mem _ hmem, fun y hy => ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with h | h | h
      · rw [h]
        cases hyr : strLt m r with
        | false => rfl
        | true =>
          have := hlo x (by simp)
          rw [strLt_trans x m r hxm hyr] at this; cases this
      · rw [h]; exact hlo x (by simp)
      · exact hlo y (by simp [h])
    · rw [if_neg hxm]
      obtain ⟨hmem, hlo⟩ := ih m
      generalize List.foldl (fun m x => if strLt x m then x else m) m ls = r at hmem hlo ⊢
      refine ⟨?_, fun y hy => ?_⟩
      · simp only [List.mem_cons] at hmem ⊢
        rcases hmem with h | h
        · exact .inl h
        · exact .inr (.inr h)
      simp only [List.mem_cons] at hy
      rcases hy with h | h | h
      · rw [h]; exact hlo m (by simp)
      · rw [h]
        cases hxr : strLt x r with
        | false => rfl
        | true =>
          have hmr := hlo m (by simp)
          have hxm' : strLt x m = false := by simpa using hxm
          cases hmx : strLt m x with
          | true => rw [strLt_trans m x r hmx hxr] at hmr; cases hmr
          | false => rw [strLt_total x m hxm' hmx] at hxr; rw [hxr] at hmr; cases hmr
      · exact hlo y (by simp [h])

/-- `max(...)`: a member, and nothing is above it. -/
theorem maxFold (ls : List Str) : ∀ m : Str,
    let r := ls.foldl (fun m x => if strLt m x then x else m) m
    r ∈ m :: ls ∧ ∀ y ∈ m :: ls, strLt r y = false := by
  induction ls with
  | nil => intro m; simp [strLt_irrefl]
  | cons x ls ih =>
    intro m
    simp only [List.foldl_cons]
    by_cases hmx : strLt m x = true
    · rw [if_pos hmx]
      obtain ⟨hmem, hhi⟩ := ih x
      generalize List.foldl (fun m x => if strLt m x then x else m) x ls = r at hmem hhi ⊢
      refine ⟨List.mem_cons_of_mem _ hmem, fun y hy => ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with h | h | h
      · rw [h]
        cases hry : strLt r m with
        | false => rfl
        | true =>
          have := hhi x (by simp)
          rw [strLt_trans r m x hry hmx] at this; cases this
      · rw [h]; exact hhi x (by simp)
      · exact hhi y (by simp [h])
    · rw [if_neg hmx]
      obtain ⟨hmem, hhi⟩ := ih m
      generalize List.foldl (fun m x => if strLt m x then x else m) m ls = r at hmem hhi ⊢
      refine ⟨?_, fun y hy => ?_⟩
      · simp only [List.mem_cons] at hmem ⊢
        rcases hmem with h | h
        · exact .inl h
        · exact .inr (.inr h)
      simp only [List.mem_cons] at hy
      rcases hy with h | h | h
      · rw [h]; exact hhi m (by simp)
      · rw [h]
        cases hrx : strLt r x with
        | false => rfl
        | true =>
          have hrm := hhi m (by simp)
          have hmx' : strLt m x = false := by simpa using hmx
          cases hxm : strLt x m with
          | true => rw [strLt_trans r x m hrx hxm] at hrm; cases hrm
          | false => rw [strLt_total m x hmx' hxm] at hrm; rw [hrm] at hrx; cases hrx
      · exact hhi y (by simp [h])

/-- A common prefix of `a` and `b` is a prefix of every `x` between them. -/
theorem sandwich : ∀ (q a b x : List Nat), q <+: a → q <+: b → strLt x a = false →
    strLt b x = false → q <+: x
  | [], _, _, _, _, _, _, _ => List.nil_prefix
  | r :: q, a, b, x, ha, hb, hxa, hbx => by
    match a, b, x, ha, hb with
    | [], _, _, ha, _ => simp at ha
    | _ :: _, [], _, _, hb => simp at hb
    | a0 :: as, b0 :: bs, [], ha, hb =>
      simp only [List.cons_prefix_cons] at ha
      simp [strLt] at hxa
    | a0 :: as, b0 :: bs, y :: xs, ha, hb =>
      simp only [List.cons_prefix_cons] at ha hb
      obtain ⟨rfl, ha'⟩ := ha
      obtain ⟨rfl, hb'⟩ := hb
      simp only [strLt, beq_iff_eq] at hxa hbx
      by_cases hy : y = r
      · subst hy
        simp only [if_true] at hxa hbx
        simp only [List.cons_prefix_cons, true_and]
        exact sandwich q as bs xs ha' hb' hxa hbx
      · have hr : r ≠ y := fun h => hy h.symm
        simp only [hy, hr, if_false, decide_eq_false_iff_not] at hxa hbx
        omega

/-! ## Common prefixes -/

theorem lcp_prefix : ∀ a b : List Nat, lcp a b <+: a ∧ lcp a b <+: b
  | [], b => by cases b <;> simp [lcp]
  | _ :: _, [] => by simp [lcp]
  | x :: xs, y :: ys => by
    by_cases h : x = y
    · subst h
      have := lcp_prefix xs ys
      simp [lcp, this]
    · simp [lcp, h]

theorem prefix_lcp : ∀ q a b : List Nat, q <+: a → q <+: b → q <+: lcp a b
  | [], _, _, _, _ => List.nil_prefix
  | r :: q, a, b, ha, hb => by
    match a, b, ha, hb with
    | [], _, ha, _ => simp at ha
    | _ :: _, [], _, hb => simp at hb
    | x :: as, y :: bs, ha, hb =>
      simp only [List.cons_prefix_cons] at ha hb
      obtain ⟨rfl, ha⟩ := ha
      obtain ⟨rfl, hb⟩ := hb
      simp only [lcp, if_true, List.cons_prefix_cons, true_and]
      exact prefix_lcp q as bs ha hb

theorem fold_prefix : ∀ (ws : List (List Nat)) (init : List Nat),
    ws.foldl lcp init <+: init ∧ ∀ x ∈ ws, ws.foldl lcp init <+: x
  | [], init => ⟨List.prefix_refl _, by simp⟩
  | y :: ys, init => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := fold_prefix ys (lcp init y)
    obtain ⟨l1, l2⟩ := lcp_prefix init y
    refine ⟨h1.trans l1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1.trans l2
    · exact h2 x hx

theorem prefix_fold : ∀ (ws : List (List Nat)) (init q : List Nat), q <+: init →
    (∀ x ∈ ws, q <+: x) → q <+: ws.foldl lcp init
  | [], _, _, h, _ => h
  | y :: ys, init, q, h, hw => by
    simp only [List.foldl_cons]
    exact prefix_fold ys _ q (prefix_lcp q init y h (hw y (by simp)))
      (fun x hx => hw x (by simp [hx]))

theorem prefix_wsOf : ∀ q x : List Nat, q <+: x → q.all isWs = true → q <+: wsOf x
  | [], _, _, _ => List.nil_prefix
  | r :: q, x, hx, hq => by
    match x, hx with
    | [], hx => simp at hx
    | y :: xs, hx =>
      simp only [List.cons_prefix_cons] at hx
      obtain ⟨rfl, hx⟩ := hx
      simp only [List.all_cons, Bool.and_eq_true] at hq
      have e : wsOf (r :: xs) = r :: wsOf xs := by simp [wsOf, List.takeWhile_cons, hq.1]
      rw [e, List.cons_prefix_cons]
      exact ⟨rfl, prefix_wsOf q xs hx hq.2⟩

theorem all_of_prefix (q r : List Nat) (h : q <+: r) (hr : r.all isWs = true) :
    q.all isWs = true := by
  obtain ⟨t, rfl⟩ := h
  rw [List.all_append, Bool.and_eq_true] at hr
  exact hr.1

theorem wsOf_all : ∀ x : List Nat, (wsOf x).all isWs = true
  | [] => rfl
  | c :: cs => by
    unfold wsOf
    rw [List.takeWhile_cons]
    split
    · next h => simp only [List.all_cons, h, Bool.true_and]; exact wsOf_all cs
    · rfl

theorem wsOf_lt : ∀ x : List Nat, blankC x = false → (wsOf x).length < x.length
  | [], h => by simp [blankC] at h
  | c :: cs, h => by
    unfold wsOf
    rw [List.takeWhile_cons]
    split
    · next hc =>
      have : blankC cs = false := by simpa [blankC, hc] using h
      have := wsOf_lt cs this
      simp only [List.length_cons]
      unfold wsOf at this
      omega
    · simp

theorem len_le_cw : ∀ q a b : List Nat, q <+: a → q <+: b → q.all isWs = true → q.length ≤ cw a b
  | [], _, _, _, _, _ => Nat.zero_le _
  | r :: q, a, b, ha, hb, hq => by
    match a, b, ha, hb with
    | [], _, ha, _ => simp at ha
    | _ :: _, [], _, hb => simp at hb
    | x :: as, y :: bs, ha, hb =>
      simp only [List.cons_prefix_cons] at ha hb
      obtain ⟨rfl, ha⟩ := ha
      obtain ⟨rfl, hb⟩ := hb
      simp only [List.all_cons, Bool.and_eq_true] at hq
      have := len_le_cw q as bs ha hb hq.2
      simp only [cw, hq.1, and_self, if_true, List.length_cons]
      omega

theorem cw_take : ∀ a b : List Nat,
    a.take (cw a b) = b.take (cw a b) ∧ (a.take (cw a b)).all isWs = true ∧ cw a b ≤ a.length
  | [], b => by cases b <;> simp [cw]
  | _ :: _, [] => by simp [cw]
  | x :: xs, y :: ys => by
    by_cases h : x = y ∧ isWs x = true
    · obtain ⟨rfl, hw⟩ := h
      obtain ⟨h1, h2, h3⟩ := cw_take xs ys
      simp only [cw, hw, and_self, if_true, List.take_succ_cons, List.all_cons, Bool.true_and,
        List.length_cons]
      exact ⟨by rw [h1], h2, by omega⟩
    · simp [cw, h]

/-- `textwrap.dedent`'s loop (textwrap.py:440-442) on a line with a character other than a space
or a tab: the number of leading characters that equal those of `l2` and are spaces or tabs. -/
theorem marginLoop_eq (l2 : Str) : ∀ (l1 : Str) (i : Nat), l1.all isWs = false →
    marginLoop l2 i l1 = i + cw l1 (l2.drop i)
  | [], _, h => by simp at h
  | [c], i, h => by
    have hc : isWs c = false := by simpa using h
    have : cw [c] (l2.drop i) = 0 := by
      cases l2.drop i <;> simp [cw, hc]
    rw [this]
    simp [marginLoop]
  | c :: d :: cs, i, h => by
    have hhd : l2[i]? = (l2.drop i).head? := by simp
    have htl : l2.drop (i + 1) = (l2.drop i).tail := by simp [List.tail_drop]
    have e : marginLoop l2 i (c :: d :: cs) =
        if some c != l2[i]? || !(c == 32 || c == 9) then i else marginLoop l2 (i + 1) (d :: cs) := by
      rfl
    rw [e, hhd]
    generalize hl : l2.drop i = t at htl
    cases t with
    | nil => simp [cw]
    | cons b bs =>
      simp only [List.head?_cons, List.tail_cons] at htl ⊢
      by_cases hcb : c = b ∧ isWs c = true
      · obtain ⟨rfl, hw⟩ := hcb
        have hw' : (c == 32 || c == 9) = true := hw
        have hrest : (d :: cs).all isWs = false := by
          simpa [List.all_cons, hw] using h
        simp only [bne_self_eq_false, hw', Bool.not_true, Bool.or_false, Bool.false_eq_true,
          if_false]
        rw [marginLoop_eq l2 (d :: cs) (i + 1) hrest, htl]
        simp only [cw, hw, and_self, if_true]
        omega
      · have : cw (c :: d :: cs) (b :: bs) = 0 := by simp [cw, hcb]
        rw [this]
        have hcond : (some c != some b || !(c == 32 || c == 9)) = true := by
          by_cases hcb' : c = b
          · subst hcb'
            have : isWs c = false := by simpa using hcb
            simp only [isWs] at this
            simp [this]
          · simp [hcb']
        simp only [hcond, ite_true, Nat.add_zero]

/-- `textwrap.dedent`'s margin (the common prefix of `min` and `max` of the non-blank lines, cut at
the first character that is not a space or a tab) is the length of the longest common prefix of
the leading whitespace of those lines, the C margin. -/
theorem margin_eq (NB : List Str) (hNB : ∀ x ∈ NB, blankC x = false) :
    marginLoop (strMax NB) 0 (strMin NB) = marginFrom none (NB.map wsOf) := by
  match NB, hNB with
  | [], _ => rfl
  | w :: ws, hNB =>
    obtain ⟨hmin, hlo⟩ := minFold ws w
    obtain ⟨hmax, hhi⟩ := maxFold ws w
    have e1 : strMin (w :: ws) = ws.foldl (fun m x => if strLt x m then x else m) w := rfl
    have e2 : strMax (w :: ws) = ws.foldl (fun m x => if strLt m x then x else m) w := rfl
    rw [← e1] at hmin hlo
    rw [← e2] at hmax hhi
    generalize strMin (w :: ws) = l1 at hmin hlo
    generalize strMax (w :: ws) = l2 at hmax hhi
    have hb1 : l1.all isWs = false := hNB l1 hmin
    rw [marginLoop_eq l2 l1 0 hb1, List.drop_zero, Nat.zero_add]
    simp only [List.map_cons, marginFrom]
    generalize hP : (ws.map wsOf).foldl lcp (wsOf w) = P
    have hPall : ∀ x ∈ w :: ws, P <+: wsOf x := by
      obtain ⟨p1, p2⟩ := fold_prefix (ws.map wsOf) (wsOf w)
      rw [hP] at p1 p2
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact p1
      · exact p2 _ (List.mem_map_of_mem hx)
    have hPws : P.all isWs = true := all_of_prefix P (wsOf w) (hPall w (by simp)) (wsOf_all w)
    apply Nat.le_antisymm
    · -- the textwrap margin is a common prefix of every non-blank line's whitespace
      obtain ⟨t1, t2, t3⟩ := cw_take l1 l2
      have hR1 : l1.take (cw l1 l2) <+: l1 := List.take_prefix _ _
      have hR2 : l1.take (cw l1 l2) <+: l2 := by rw [t1]; exact List.take_prefix _ _
      have hRx : ∀ x ∈ w :: ws, l1.take (cw l1 l2) <+: wsOf x := fun x hx =>
        prefix_wsOf _ x (sandwich _ l1 l2 x hR1 hR2 (hlo x hx) (hhi x hx)) t2
      have hRP : l1.take (cw l1 l2) <+: P := by
        rw [← hP]
        exact prefix_fold _ _ _ (hRx w (by simp))
          (fun x hx => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
            exact hRx y (by simp [hy]))
      have := hRP.length_le
      rw [List.length_take] at this
      omega
    · exact len_le_cw P l1 l2
        ((hPall l1 hmin).trans (List.takeWhile_prefix _))
        ((hPall l2 hmax).trans (List.takeWhile_prefix _)) hPws

theorem margin_le : ∀ (ws : List (List Nat)), ∀ x ∈ ws, marginFrom none ws ≤ x.length
  | [], _, h => by simp at h
  | w :: ws, x, hx => by
    obtain ⟨p1, p2⟩ := fold_prefix ws w
    simp only [marginFrom]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact p1.length_le
    · exact (p2 x hx).length_le

theorem filt_map : ∀ S : List (List Nat × Bool),
    (S.filter (fun p => !blankC p.1)).map (fun p => wsOf p.1) =
      ((S.map Prod.fst).filter (fun l => !blankC l)).map wsOf
  | [] => rfl
  | p :: S => by
    simp only [List.filter_cons, List.map_cons]
    split <;> simp [filt_map S]

/-! ## `textwrap.dedent` on a buffer of the C kind -/

theorem tw_eq (src : Str) (hs : OnlySpTab src) (he : src.getLast? = some 10) :
    textwrapDedent src = ((splitLines (src.length + 1) src).map fun p =>
      (if blankC p.1 then [] else p.1.drop (marginSpec src)) ++ [10]).flatten := by
  obtain ⟨hsn, hfacts⟩ := split_facts (src.length + 1) src (Nat.lt_succ_self _) (.inr he)
  unfold textwrapDedent marginSpec
  simp only [hsn]
  generalize splitLines (src.length + 1) src = S at hfacts
  have hnb : (S.map Prod.fst ++ [[]]).filter (fun l => l.length != 0 && !strIsSpace l) =
      (S.map Prod.fst).filter (fun l => !blankC l) := by
    rw [List.filter_append]
    have : ([[]] : List Str).filter (fun l => l.length != 0 && !strIsSpace l) = [] := rfl
    rw [this, List.append_nil]
    apply List.filter_congr
    intro l hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    obtain ⟨_, h10, hm⟩ := hfacts p hp
    exact nonblank_line src hs p.1 h10 hm
  rw [hnb, margin_eq _ (fun x hx => by simpa using (List.mem_filter.1 hx).2), filt_map]
  generalize marginFrom none (((S.map Prod.fst).filter (fun l => !blankC l)).map wsOf) = m
  rw [List.map_append]
  simp only [List.map_cons, List.map_nil, List.drop_nil, ite_self]
  rw [flat_inter, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨_, h10, hm⟩ := hfacts p hp
  simp only [Function.comp_apply]
  rw [out_line src hs p.1 h10 hm m]

/-! ## The property -/

/-- The witnesses, each a `python -c` command (the parser appends the final `'\n'`). -/
def w1 : Str := lit "  x=r'''\n\x0c\n  ''';print(list(map(ord,x)))\n"
def w2 : Str := lit "    x=r'''\n    \x0c\n    ''';print(list(map(ord,x)))\n"
def r2 : Str := lit "x=r'''\n\x0c\n''';print(list(map(ord,x)))\n"
def w3 : Str := lit "x=r'''\n  \n''';print(list(map(ord,x)))\n"
/-- What `textwrap.dedent` gives for all three. -/
def tw : Str := lit "x=r'''\n\n''';print(list(map(ord,x)))\n"

theorem dedent_textwrap_witnesses :
    (pyUnicodeDedent w1 = some w1 ∧ textwrapDedent w1 = tw) ∧
    (pyUnicodeDedent w2 = some r2 ∧ textwrapDedent w2 = tw) ∧
    (pyUnicodeDedent w3 = some w3 ∧ textwrapDedent w3 = tw ∧ tw ≠ w3) := by
  decide

/-- `_PyUnicode_Dedent` against `textwrap.dedent`, as the 3.15.2 comment states their difference
("Unlike `textwrap.dedent`, this only supports spaces and tabs and doesn't normalize empty lines",
unicodeobject.c:13646-13647), on input ending in `'\n'` (what `pymain_run_command` passes,
Modules/main.c:260):

* where the input holds no `str.isspace` character but `' '`, `'\t'` and `'\n'` (so "only spaces
  and tabs" changes nothing), the two agree whenever the C margin is positive, and when it is 0 the
  C function returns its input untouched while `textwrap.dedent` returns it with every line of only
  spaces and tabs made empty (`normBlank`): blank-line normalisation is the only difference;
* "only supports spaces and tabs": a line holding a form feed is blank to `textwrap.dedent`
  (`str.isspace`) but not to the C code, which with `w1` finds a line with no indent and returns
  the command unchanged (on 3.15.2 the command fails with `IndentationError`; `textwrap.dedent`
  would give a runnable program printing `[10, 10]`), and with `w2` keeps the form feed
  (`[10, 12, 10]`, `textwrap.dedent`: `[10, 10]`);
* "doesn't normalize empty lines": `w3`, margin 0 with a line of two spaces, runs unchanged
  (`[10, 32, 32, 10]`), where `textwrap.dedent` empties the line (`[10, 10]`).

Rejected: the C function equal to `textwrap.dedent` (the 3.14.7 comment; fails `w1`, `w3`), the
identity (fails the agreement at a positive margin), blank lines normalised at margin 0 (fails
the second clause and `w3`), a form feed counted as indentation or as blank (fails `w1`, `w2`). -/
def DedentVsTextwrap : Prop :=
  (∀ src : Str, src.getLast? = some 10 → OnlySpTab src →
    (0 < marginSpec src → pyUnicodeDedent src = some (textwrapDedent src)) ∧
    (marginSpec src = 0 → pyUnicodeDedent src = some src ∧ textwrapDedent src = normBlank src)) ∧
  (pyUnicodeDedent w1 = some w1 ∧ textwrapDedent w1 = tw) ∧
  (pyUnicodeDedent w2 = some r2 ∧ textwrapDedent w2 = tw) ∧
  (pyUnicodeDedent w3 = some w3 ∧ textwrapDedent w3 = tw ∧ tw ≠ w3)

theorem dedentVsTextwrap_proven : DedentVsTextwrap := by
  refine ⟨fun src he hs => ?_, dedent_textwrap_witnesses⟩
  have hne : src.length ≠ 0 := by
    intro h; rw [List.length_eq_zero_iff.1 h] at he; simp at he
  obtain ⟨hsearch, hloop⟩ := dedentSpec_proven src
  obtain ⟨_, hfacts⟩ := split_facts (src.length + 1) src (Nat.lt_succ_self _) (.inr he)
  refine ⟨fun hpos => ?_, fun h0 => ⟨?_, ?_⟩⟩
  · have hm0 : marginSpec src ≠ 0 := by omega
    simp only [pyUnicodeDedent, hne, if_false, hsearch, hm0, hloop]
    rw [tw_eq src hs he]
    unfold outSpec
    rw [mapM_some (outLine (marginSpec src))
      (fun p => (if blankC p.1 then [] else p.1.drop (marginSpec src)) ++ [10]) _ ?_]
    · rfl
    · intro p hp
      obtain ⟨hnl, _, _⟩ := hfacts p hp
      obtain ⟨l, nl⟩ := p
      simp only at hnl
      subst hnl
      unfold outLine
      cases hb : blankC l
      · have hlt := wsOf_lt l hb
        have hle : marginSpec src ≤ (wsOf l).length := by
          unfold marginSpec
          apply margin_le
          exact List.mem_map.2 ⟨(l, true), List.mem_filter.2 ⟨hp, by simp [hb]⟩, rfl⟩
        have : ¬ l.length < marginSpec src := by omega
        simp [this]
      · simp
  · simp [pyUnicodeDedent, hne, hsearch, h0]
  · rw [tw_eq src hs he, h0]
    unfold normBlank
    congr 1
    apply List.map_congr_left
    intro p hp
    obtain ⟨hnl, _, _⟩ := hfacts p hp
    simp [hnl]

end PyLean.UnicodeObj.DedentTextwrap
