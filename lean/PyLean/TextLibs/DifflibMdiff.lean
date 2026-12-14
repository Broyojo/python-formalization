import PyLean.TextLibs.DifflibHtml

/-!
`_mdiff(fromlines, tolines, context, linejunk, charjunk)` (`Lib/difflib.py:1361-1628`), stated in primitive
terms over the output of `ndiff` (`compareO`, whose own entries are reviewed).

* The lines `ndiff` yields are a sequence of *units*: a lone `'  '`, `'- '` or `'+ '` line, or the pair of
  `_qformat` (`Lib/difflib.py:1002-1027`), `'- '` `['? ']` `'+ '` `['? ']` with at least one `'? '`
  (`units_compareO`). This is what keeps `_line_iterator` out of its fall-through, which would yield a
  stale pair forever.
* `_line_iterator` (`Lib/difflib.py:1459-1545`) is `liU`, one step per unit, the four-line look-ahead
  given by the heads of the following lines (`'X'` past the end) and the step refused (the exception of
  `ndiff`) when fewer than four lines are left and `ndiff` raised; `_make_line` (`:1403-1457`) is
  `wholeMark`, `intraMark` and the plain `[2:]`, with the line counters.
* `_line_pair_iterator` (`:1547-1576`) pairs the k-th from-line with the k-th to-line (`zipP`).
* The context branch (`:1585-1628`) yields exactly the pairs within `context` lines of a changed pair,
  with `None, None, None` before every run of them that does not start the list or follow one directly
  (`winOut`).
-/

namespace PyLean.TextLibs.Difflib

open PyLean

/-! ### The units of `ndiff` output -/

/-- `line[0]` of a line of `ndiff` (`0` for an empty line, which `ndiff` never yields). -/
def hd (t : Str) : Nat := t.headD 0

/-- A unit: a lone `'  '`, `'- '` or `'+ '` line; or `'- '`, `'? '`, `'+ '`, `'? '`; `'- '`, `'? '`, `'+ '`;
`'- '`, `'+ '`, `'? '`. -/
def unitOK : List Str → Bool
  | [a] => hd a == 32 || hd a == 45 || hd a == 43
  | [a, q, b] => hd a == 45 && ((hd q == 63 && hd b == 43) || (hd q == 43 && hd b == 63))
  | [a, q, b, r] => hd a == 45 && hd q == 63 && hd b == 43 && hd r == 63
  | _ => false

/-- A list of lines that is a sequence of units. -/
def Units (s : List Str) : Prop := ∃ us : List (List Str), (∀ u ∈ us, unitOK u = true) ∧ us.flatten = s

theorem units_nil : Units [] := ⟨[], by simp, rfl⟩

theorem units_append {x y : List Str} (hx : Units x) (hy : Units y) : Units (x ++ y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨u ++ v, ?_, by simp⟩
  intro w hw
  rcases List.mem_append.1 hw with h | h
  · exact hu w h
  · exact hv w h

theorem units_lone (l : List Str) (h : ∀ t ∈ l, hd t = 32 ∨ hd t = 45 ∨ hd t = 43) : Units l := by
  refine ⟨l.map (fun t => [t]), ?_, ?_⟩
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    rcases h t ht with e | e | e <;> simp [unitOK, e]
  · induction l with
    | nil => rfl
    | cons x r ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append]; rw [ih (fun t ht => h t (by simp [ht]))]

theorem units_dump (tag : Nat) (htag : tag = 32 ∨ tag = 45 ∨ tag = 43) (x : List Str) (lo hi : Nat) :
    Units (dump tag x lo hi) := by
  apply units_lone
  intro t ht
  unfold dump at ht
  obtain ⟨l, _, rfl⟩ := List.mem_map.1 ht
  simpa [hd] using htag

theorem units_plain (a : List Str) (alo ahi : Nat) (b : List Str) (blo bhi : Nat) :
    Units (plainReplace a alo ahi b blo bhi) := by
  unfold plainReplace
  split
  · exact units_append (units_dump 43 (by simp) _ _ _) (units_dump 45 (by simp) _ _ _)
  · exact units_append (units_dump 45 (by simp) _ _ _) (units_dump 43 (by simp) _ _ _)

theorem units_helper (a : List Str) (alo ahi : Nat) (b : List Str) (blo bhi : Nat) :
    Units (fancyHelper a alo ahi b blo bhi) := by
  unfold fancyHelper
  split
  · split
    · exact units_plain _ _ _ _ _ _
    · exact units_dump 45 (by simp) _ _ _
  · split
    · exact units_dump 43 (by simp) _ _ _
    · exact units_nil

theorem units_qformat (x y s t : Str) : Units (qformat x y s t) := by
  unfold qformat
  dsimp only
  generalize rstripS (keepWs x s) = p
  generalize rstripS (keepWs y t) = q
  cases p <;> cases q <;> simp only [List.isEmpty_nil, List.isEmpty_cons, ite_true, ite_false,
    Bool.false_eq_true, List.append_nil, List.nil_append, List.cons_append, List.singleton_append]
  · exact units_lone _ (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> simp [hd])
  · exact ⟨[[_, _, _]], by simp [unitOK, hd], rfl⟩
  · exact ⟨[[_, _, _]], by simp [unitOK, hd], rfl⟩
  · exact ⟨[[_, _, _, _]], by simp [unitOK, hd], rfl⟩

theorem units_fancyLoop (a b : List Str) (alo ahi blo : Nat) :
    ∀ fuel j s di dj, Units (fancyLoop a b alo ahi blo fuel j s di dj).1 := by
  intro fuel
  induction fuel with
  | zero => intro j s di dj; exact units_nil
  | succ n ih =>
    intro j s di dj
    unfold fancyLoop
    split
    · exact units_nil
    · dsimp only
      split
      · exact units_nil
      · split
        · exact units_nil
        · exact ih _ _ _ _
        · try dsimp only
          split
          · split
            · exact units_helper _ _ _ _ _ _
            · split
              · exact units_helper _ _ _ _ _ _
              · exact units_append (units_append (units_helper _ _ _ _ _ _) (units_qformat _ _ _ _)) (ih _ _ _ _)
          · exact units_append (units_append (units_helper _ _ _ _ _ _)
              (units_lone _ (by intro u hu; simp at hu; subst hu; simp [hd]))) (ih _ _ _ _)

theorem units_fancyReplace (cj : Option (Nat → Py Bool)) (a : List Str) (alo ahi : Nat) (b : List Str)
    (blo bhi : Nat) : Units (fancyReplace cj a alo ahi b blo bhi).1 := by
  unfold fancyReplace
  split
  · exact units_nil
  · try dsimp only
    split
    · exact units_fancyLoop _ _ _ _ _ _ _ _ _ _
    · exact units_append (units_fancyLoop _ _ _ _ _ _ _ _ _ _) (units_helper _ _ _ _ _ _)

theorem units_emitAnd {x y : Emit} (hx : Units x.1) (hy : Units y.1) : Units (Emit.and x y).1 := by
  unfold Emit.and
  split
  · exact hx
  · exact units_append hx hy

theorem units_compareOps (cj : Option (Nat → Py Bool)) (a b : List Str) :
    ∀ ops, Units (compareOps cj a b ops).1 := by
  intro ops
  induction ops with
  | nil => exact units_nil
  | cons o r ih =>
    obtain ⟨t, alo, ahi, blo, bhi⟩ := o
    unfold compareOps
    apply units_emitAnd _ ih
    cases t
    · exact units_fancyReplace _ _ _ _ _ _ _
    · exact units_dump 45 (by simp) _ _ _
    · exact units_dump 43 (by simp) _ _ _
    · exact units_dump 32 (by simp) _ _ _

/-- What `ndiff` yields before it ends or raises is a sequence of units. -/
theorem units_compareO (lj : Option (Str → Py Bool)) (cj : Option (Nat → Py Bool)) (a b : List Str) :
    Units (compareO lj cj a b).1 := by
  unfold compareO
  split
  · exact units_nil
  · split
    · exact units_nil
    · exact units_compareOps _ _ _ _

/-! ### `_line_iterator` and `_make_line` over the units -/

/-- What is left of `ndiff`, then `'X'` (`next(diff_lines_iterator, 'X')`) four times. -/
def look (s : List Str) : List Str := s ++ List.replicate 4 [88]

/-- The first characters of the next `k` lines (`k <= 4`), `'X'` past the end. -/
def heads (k : Nat) (s : List Str) : List Nat := ((look s).take k).map hd

/-- `_make_line(lines, '-' or '+', side)`, `Lib/difflib.py:1446-1457`: the text after the two-character tag,
a space for an empty one, between `'\0' + key` and `'\1'`. -/
def wholeMark (k : Nat) (t : Str) : Str :=
  [0, k] ++ (if (t.drop 2).isEmpty then [32] else t.drop 2) ++ [1]

/-- `_make_line(lines, '?', side)`, `Lib/difflib.py:1432-1444`: each run of the markers line `m` (`runsGo`, the
matches of `change_re`) wraps the same span of `t` in `'\0' + key` and `'\1'`, the last run first, then the
two-character tag goes. -/
def intraMark (t m : Str) : Str := ((runsGo m 0 none).reverse.foldl markOne t).drop 2

/-- Whether `ndiff` raised. -/
def isErr : Py Unit → Bool
  | .error _ => true
  | .ok () => false

/-- `_line_iterator()` (`Lib/difflib.py:1459-1545`) over the units `us` of what is left of `ndiff`, which
ended with `fin`: `pend` is `num_blanks_pending` and `nf`, `nt` the line counters. Each step loads four lines
(the `ndiff` exception when fewer are left and it raised), then by the unit and the heads after it:
* none left: the blank lines for `pend` (`num_blanks_to_yield = num_blanks_pending`), and the end;
* a lone `'- '` line, the from-line `'\0-'...'\1'`: before `'-', '+', '+'` it is yielded and `pend` drops by
  one (:1494-1499); before `'-', '?', '+'`, `'-', '+'` or `'  '` the blanks for `pend - 1` come first and
  `pend` becomes 0 (:1500-1504); otherwise it is yielded and `pend` drops (:1513-1517);
* a lone `'+ '` line, the to-line `'\0+'...'\1'`: before `'-', '-'` yielded, `pend` up by one (:1518-1523);
  before `'  '` or `'-'` the blanks for `pend + 1` first, `pend` 0 (:1524-1527); otherwise yielded, `pend` up
  (:1528-1532);
* a `'  '` line: the same text on both sides, flag `False` (:1533-1536);
* `'-', '?', '+', '?'`: both with intraline marks (:1490-1493); `'-', '?', '+'`: the from-line marked, the
  to-line plain (:1509-1512); `'-', '+', '?'`: the from-line plain, the to-line marked (:1505-1508).
The blank lines are `(None, ('', '\n'), True)` for a negative count, `(('', '\n'), None, True)` for a positive
one (`blanks`, :1538-1543). -/
def liU (fin : Py Unit) : List (List Str) → Int → Nat → Nat → Gen LItem
  | [], pend, _, _ =>
    match fin with
    | .ok () => (blanks pend, .ok ())
    | .error e => ([], .error e)
  | u :: us, pend, nf, nt =>
    if isErr fin && decide ((u ++ us.flatten).length < 4) then ([], fin)
    else
      let s := heads 3 us.flatten
      match u with
      | [a] =>
        if hd a = 45 then
          let x : LItem := (some (.int ((nf + 1 : Nat) : Int), wholeMark 45 a), none, true)
          if sw (45 :: s) "--++" then Gen.and ([x], .ok ()) (liU fin us (pend - 1) (nf + 1) nt)
          else if sw (45 :: s) "--?+" || sw (45 :: s) "--+" || sw (45 :: s) "- " then
            Gen.and (blanks (pend - 1) ++ [x], .ok ()) (liU fin us 0 (nf + 1) nt)
          else Gen.and ([x], .ok ()) (liU fin us (pend - 1) (nf + 1) nt)
        else if hd a = 43 then
          let y : LItem := (none, some (.int ((nt + 1 : Nat) : Int), wholeMark 43 a), true)
          if sw (43 :: s) "+--" then Gen.and ([y], .ok ()) (liU fin us (pend + 1) nf (nt + 1))
          else if sw (43 :: s) "+ " || sw (43 :: s) "+-" then
            Gen.and (blanks (pend + 1) ++ [y], .ok ()) (liU fin us 0 nf (nt + 1))
          else Gen.and ([y], .ok ()) (liU fin us (pend + 1) nf (nt + 1))
        else
          Gen.and ([(some (.int ((nf + 1 : Nat) : Int), a.drop 2), some (.int ((nt + 1 : Nat) : Int), a.drop 2), false)], .ok ())
            (liU fin us pend (nf + 1) (nt + 1))
      | [a, q, b] =>
        if hd q = 63 then
          Gen.and ([(some (.int ((nf + 1 : Nat) : Int), intraMark a q), some (.int ((nt + 1 : Nat) : Int), b.drop 2), true)], .ok ())
            (liU fin us pend (nf + 1) (nt + 1))
        else
          Gen.and ([(some (.int ((nf + 1 : Nat) : Int), a.drop 2), some (.int ((nt + 1 : Nat) : Int), intraMark q b), true)], .ok ())
            (liU fin us pend (nf + 1) (nt + 1))
      | [a, q, b, r] =>
        Gen.and ([(some (.int ((nf + 1 : Nat) : Int), intraMark a q), some (.int ((nt + 1 : Nat) : Int), intraMark b r), true)], .ok ())
          (liU fin us pend (nf + 1) (nt + 1))
      | _ => ([], .ok ())

/-! #### `fill` -/

theorem take_rep_pad (S : List Str) :
    ((S ++ [[88]]) ++ List.replicate 4 [88]).take 4 = (S ++ List.replicate 4 [88]).take 4 := by
  have : (S ++ [[88]]) ++ List.replicate 4 [88] = S ++ List.replicate 5 [88] := by
    simp [List.append_assoc, List.replicate_succ]
  rw [this]
  rw [List.take_append, List.take_append]
  congr 1
  have h1 : 4 - S.length ≤ 4 := Nat.sub_le _ _
  rw [List.take_replicate, List.take_replicate]
  congr 1
  omega

theorem fill_eq (fin : Py Unit) : ∀ (k : Nat) (lines rest : List Str), 4 - lines.length ≤ k → lines.length ≤ 4 →
    fill fin k lines rest =
      if isErr fin && decide ((lines ++ rest).length < 4) then
        (match fin with | .error e => .error e | .ok () => .ok ([], []))
      else .ok ((look (lines ++ rest)).take 4, (lines ++ rest).drop 4) := by
  intro k
  induction k with
  | zero =>
    intro lines rest h1 h2
    have h4 : lines.length = 4 := by omega
    have hn : ¬ (lines ++ rest).length < 4 := by simp; omega
    simp only [fill, hn, decide_false, Bool.and_false, Bool.false_eq_true, if_false, look]
    rw [List.append_assoc, List.take_left' h4, List.drop_left' h4]
  | succ k ih =>
    intro lines rest h1 h2
    by_cases h4 : lines.length < 4
    · simp only [fill, h4, if_true]
      cases rest with
      | cons x r =>
        simp only [pull]
        rw [ih (lines ++ [x]) r (by simp; omega) (by simp; omega)]
        simp
      | nil =>
        cases fin with
        | error e => simp [pull, isErr, h4]
        | ok u =>
          cases u
          simp only [pull]
          rw [ih (lines ++ [[88]]) [] (by simp; omega) (by simp; omega)]
          simp only [isErr, Bool.false_and, Bool.false_eq_true, if_false, List.append_nil, look]
          rw [take_rep_pad lines]
          have : lines.length + 1 ≤ 4 := h4
          rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by omega)]
    · have h4' : lines.length = 4 := by omega
      have hn : ¬ (lines ++ rest).length < 4 := by simp; omega
      simp only [fill, h4, if_false, hn, decide_false, Bool.and_false, Bool.false_eq_true, look]
      rw [List.append_assoc, List.take_left' h4', List.drop_left' h4']

/-! #### The look-ahead -/

theorem look3 (S : List Str) : ∃ t0 t1 t2 r, look S = t0 :: t1 :: t2 :: r := by
  unfold look
  match S with
  | [] => exact ⟨[88], [88], [88], [[88]], rfl⟩
  | [x] => exact ⟨x, [88], [88], [[88], [88]], rfl⟩
  | [x, y] => exact ⟨x, y, [88], [[88], [88], [88]], rfl⟩
  | x :: y :: z :: r => exact ⟨x, y, z, r ++ List.replicate 4 [88], rfl⟩

theorem look_pad (S : List Str) (k : Nat) : (look (S ++ List.replicate k [88])).take 4 = (look S).take 4 := by
  unfold look
  rw [List.append_assoc, List.replicate_append_replicate, List.take_append, List.take_append, List.take_replicate,
    List.take_replicate]
  congr 2
  omega

theorem look_append (u V : List Str) : look (u ++ V) = u ++ look V := by
  simp [look, List.append_assoc]

/-- The line after a unit boundary is not a `'? '` line, and after a lone `'+ '` line neither is the next. -/
theorem look_facts (us : List (List Str)) (hu : ∀ u ∈ us, unitOK u = true) :
    hd ((look us.flatten).headD []) ≠ 63 ∧
    (hd ((look us.flatten).headD []) = 43 → hd (((look us.flatten).drop 1).headD []) ≠ 63) := by
  induction us with
  | nil => simp [look, hd]
  | cons v vs ih =>
    have hv := hu v (by simp)
    have ih' := ih (fun u h => hu u (by simp [h]))
    match v, hv with
    | [a], hv =>
      have e : look ([a] :: vs).flatten = a :: look vs.flatten := by simp [look]
      rw [e]
      simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero]
      simp only [unitOK, Bool.or_eq_true, beq_iff_eq] at hv
      refine ⟨by omega, fun _ => ih'.1⟩
    | [a, q, b], hv =>
      have e : look ([a, q, b] :: vs).flatten = a :: q :: b :: look vs.flatten := by simp [look]
      rw [e]
      simp only [List.headD_cons]
      simp only [unitOK, Bool.and_eq_true, beq_iff_eq] at hv
      refine ⟨by omega, fun h => by omega⟩
    | [a, q, b, r], hv =>
      have e : look ([a, q, b, r] :: vs).flatten = a :: q :: b :: r :: look vs.flatten := by simp [look]
      rw [e]
      simp only [List.headD_cons]
      simp only [unitOK, Bool.and_eq_true, beq_iff_eq] at hv
      refine ⟨by omega, fun h => by omega⟩
    | [], hv => simp [unitOK] at hv
    | _ :: _ :: _ :: _ :: _ :: _, hv => simp [unitOK] at hv

/-- The state of `_line_iterator` after it took a unit `u` off the four lines it loaded. -/
theorem next_state (fin : Py Unit) (u V lines rest : List Str) (k : Nat) (hl : lines.length ≤ 4)
    (hu : u.length ≤ 4) (he : lines ++ rest = u ++ V ++ List.replicate k [88])
    (hk : k = 0 ∨ (rest = [] ∧ fin = .ok ()))
    (hE : (isErr fin && decide ((lines ++ rest).length < 4)) = false) :
    ∃ k', ((look (lines ++ rest)).take 4).drop u.length ++ (lines ++ rest).drop 4 = V ++ List.replicate k' [88] ∧
      (k' = 0 ∨ ((lines ++ rest).drop 4 = [] ∧ fin = .ok ())) := by
  generalize hT : lines ++ rest = T at he hE
  by_cases hlong : 4 ≤ T.length
  · refine ⟨k, ?_, ?_⟩
    · unfold look
      rw [List.take_append_of_le_length hlong, List.drop_take]
      rw [show 4 - u.length = 4 - u.length from rfl]
      have : (T.drop u.length).take (4 - u.length) ++ T.drop 4 = T.drop u.length := by
        have h := List.take_append_drop (4 - u.length) (T.drop u.length)
        rw [List.drop_drop] at h
        rw [show u.length + (4 - u.length) = 4 by omega] at h
        exact h
      rw [this, he, List.append_assoc, List.drop_left]
    · rcases hk with h | ⟨h1, h2⟩
      · exact Or.inl h
      · right
        refine ⟨?_, h2⟩
        subst h1
        rw [← hT]
        simp only [List.append_nil]
        exact List.drop_eq_nil_of_le hl
  · have hshort : T.length < 4 := by omega
    have hfin : fin = .ok () := by
      cases fin with
      | ok u => cases u; rfl
      | error e => simp [isErr, hshort] at hE
    refine ⟨k + (4 - T.length), ?_, Or.inr ⟨List.drop_eq_nil_of_le (by omega), hfin⟩⟩
    unfold look
    rw [List.drop_eq_nil_of_le (by omega : T.length ≤ 4), List.append_nil]
    rw [List.take_append, List.take_of_length_le (by omega), List.take_replicate,
      show min (4 - T.length) 4 = 4 - T.length by omega]
    conv => lhs; rw [he]
    rw [List.append_assoc, List.append_assoc, List.drop_left, List.replicate_append_replicate, ← he]

/-! #### `_line_iterator` is `liU` -/

theorem toStr_pats : toStr "X" = [88] ∧ toStr "-?+?" = [45, 63, 43, 63] ∧ toStr "--++" = [45, 45, 43, 43] ∧
    toStr "--?+" = [45, 45, 63, 43] ∧ toStr "--+" = [45, 45, 43] ∧ toStr "- " = [45, 32] ∧
    toStr "-+?" = [45, 43, 63] ∧ toStr "-?+" = [45, 63, 43] ∧ toStr "-" = [45] ∧ toStr "+--" = [43, 45, 45] ∧
    toStr "+ " = [43, 32] ∧ toStr "+-" = [43, 45] ∧ toStr "+" = [43] ∧ toStr " " = [32] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sw_cons (x : Nat) (r : Str) (c : Nat) (p : Str) :
    (c :: p).isPrefixOf (x :: r) = (c == x && p.isPrefixOf r) := rfl

theorem lineIter_liU (fin : Py Unit) : ∀ (us : List (List Str)), (∀ u ∈ us, unitOK u = true) →
    ∀ (fuel : Nat) (lines rest : List Str) (k : Nat) (pend : Int) (nf nt : Nat)
      (prev : Option (Option Side × Option Side)),
    us.length < fuel → lines.length ≤ 4 → lines ++ rest = us.flatten ++ List.replicate k [88] →
    (k = 0 ∨ (rest = [] ∧ fin = .ok ())) →
    lineIter fin fuel lines rest pend 0 (nf, nt) prev = liU fin us pend nf nt := by
  obtain ⟨pX, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := toStr_pats
  intro us
  induction us with
  | nil =>
    intro _ fuel lines rest k pend nf nt prev hf hl he hk
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    unfold lineIter
    rw [fill_eq fin 4 lines rest (by omega) hl]
    cases fin with
    | error e =>
      have hk0 : k = 0 := by
        rcases hk with h | ⟨_, h⟩
        · exact h
        · cases h
      subst hk0
      simp only [List.flatten_nil, List.replicate_zero, List.append_nil] at he
      simp [he, isErr, liU]
    | ok u =>
      cases u
      have h4 : (look (lines ++ rest)).take 4 = [[88], [88], [88], [88]] := by
        rw [he, List.flatten_nil, List.nil_append]
        have := look_pad [] k
        simp only [List.nil_append] at this
        rw [this]; rfl
      simp only [isErr, Bool.false_and, Bool.false_eq_true, if_false, h4, List.map_cons, List.map_nil, sw, pX,
        List.headD_cons, sw_cons, List.isPrefixOf_nil_left, BEq.rfl, Bool.and_true, if_true, liU]
  | cons u us ih =>
    intro hus fuel lines rest k pend nf nt prev hf hl he hk
    have hu : unitOK u = true := hus u (by simp)
    have hus' : ∀ v ∈ us, unitOK v = true := fun v h => hus v (by simp [h])
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hf' : us.length < f := by simp at hf; omega
    have hulen : u.length ≤ 4 := by
      match u, hu with
      | [_], _ => simp
      | [_, _, _], _ => simp
      | [_, _, _, _], _ => simp
      | [], h => simp [unitOK] at h
      | _ :: _ :: _ :: _ :: _ :: _, h => simp [unitOK] at h
    rw [List.flatten_cons] at he
    have hchk : (isErr fin && decide ((lines ++ rest).length < 4)) =
        (isErr fin && decide ((u ++ us.flatten).length < 4)) := by
      cases fin with
      | ok _ => simp [isErr]
      | error e =>
        have hk0 : k = 0 := by
          rcases hk with h | ⟨_, h⟩
          · exact h
          · cases h
        subst hk0
        simp only [List.replicate_zero, List.append_nil] at he
        rw [he]
    unfold lineIter
    rw [fill_eq fin 4 lines rest (by omega) hl, hchk]
    unfold liU
    by_cases hE : (isErr fin && decide ((u ++ us.flatten).length < 4)) = true
    · rw [if_pos hE, if_pos hE]
      cases fin with
      | ok _ => simp [isErr] at hE
      | error e => rfl
    · rw [if_neg hE, if_neg hE]
      obtain ⟨k', hst, hk'⟩ := next_state fin u us.flatten lines rest k hl hulen he hk
        (by rw [hchk]; simpa using hE)
      have hL4 : (look (lines ++ rest)).take 4 = (look (u ++ us.flatten)).take 4 := by rw [he, look_pad]
      rw [hL4] at hst ⊢
      generalize (lines ++ rest).drop 4 = R4 at hst hk' ⊢
      obtain ⟨t0, t1, t2, r, hlk⟩ := look3 us.flatten
      have hF := look_facts us hus'
      rw [hlk] at hF
      simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, hd] at hF
      have hh : heads 3 us.flatten = [t0.headD 0, t1.headD 0, t2.headD 0] := by simp [heads, hlk, hd]
      rw [hh]
      have IH := fun lines' (hl' : lines'.length ≤ 4) (he' : lines' ++ R4 = us.flatten ++ List.replicate k' [88])
        pend nf nt prev => ih hus' f lines' R4 k' pend nf nt prev hf' hl' he' hk'
      rw [look_append, hlk] at hst ⊢
      generalize ht0 : t0.headD 0 = h0 at hF
      generalize ht1 : t1.headD 0 = h1 at hF
      generalize ht2 : t2.headD 0 = h2
      match u, hu with
      | [a], hu =>
        simp only [List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero, List.length_singleton,
          List.drop_succ_cons, List.drop_zero] at hst ⊢
        have IH' := fun pend nf nt prev => IH [t0, t1, t2] (by simp) hst pend nf nt prev
        simp only [unitOK, Bool.or_eq_true, beq_iff_eq, hd] at hu
        simp only [List.map_cons, List.map_nil, ht0, ht1, ht2, makeLine, bump, numOf, if_true, if_false,
          Bool.false_eq_true, List.headD_cons, List.tail_cons, wholeMark, hd]
        rcases hu with (h | h) | h <;> simp only [h, reduceIte, Nat.reduceEqDiff, sw, sw_cons, pX, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11,
          p12, p13, List.isPrefixOf_nil_left, BEq.rfl, Bool.true_and, Bool.false_and, Nat.reduceBEq, IH', Bool.false_eq_true, ite_false, ite_true, Bool.or_false, Bool.false_or]
        all_goals
          have n0 : (63 == h0) = false := by simp; omega
          try simp only [n0, Bool.false_and, Bool.false_eq_true, ite_false]
          by_cases e : h0 = 43
          · subst e
            have n1 : (63 == h1) = false := by have := hF.2 rfl; simp; omega
            try simp only [n1, BEq.rfl, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, Nat.reduceBEq]
            try rfl
          · have n1 : (43 == h0) = false := by simp; omega
            try simp only [n1, Bool.false_and, Bool.false_eq_true, ite_false]
            try rfl
      | [a, q, b], hu =>
        simp only [List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero, List.length_cons,
          List.length_nil, List.drop_succ_cons, List.drop_zero] at hst ⊢
        have IH' := fun pend nf nt prev => IH [t0] (by simp) hst pend nf nt prev
        simp only [unitOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hd] at hu
        have n0 : (63 == h0) = false := by simp; omega
        obtain ⟨ha, (⟨hq, hb⟩ | ⟨hq, hb⟩)⟩ := hu <;>
        simp only [List.map_cons, List.map_nil, ht0, ha, hq, hb, makeLine, bump, numOf, reduceIte, Nat.reduceEqDiff,
          List.headD_cons, List.tail_cons, intraMark, hd, sw, sw_cons, pX, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10,
          p11, p12, p13, List.isPrefixOf_nil_left, BEq.rfl, Bool.true_and, Bool.false_and, Nat.reduceBEq, IH', n0,
          Bool.false_eq_true, ite_false, ite_true, Bool.or_false, Bool.false_or, Bool.and_false, Bool.and_true]
      | [a, q, b, r], hu =>
        simp only [List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero, List.length_cons,
          List.length_nil, List.drop_succ_cons, List.drop_zero] at hst ⊢
        have IH' := fun pend nf nt prev => IH [] (by simp) hst pend nf nt prev
        simp only [unitOK, Bool.and_eq_true, beq_iff_eq, hd] at hu
        obtain ⟨⟨⟨ha, hq⟩, hb⟩, hr⟩ := hu
        simp only [List.map_cons, List.map_nil, ha, hq, hb, hr, makeLine, bump, numOf, reduceIte, Nat.reduceEqDiff,
          List.headD_cons, List.tail_cons, intraMark, hd, sw, sw_cons, pX, p1, List.isPrefixOf_nil_left, BEq.rfl,
          Bool.true_and, Bool.false_and, Nat.reduceBEq, IH', Bool.false_eq_true, ite_false, ite_true]
      | [], h => simp [unitOK] at h
      | _ :: _ :: _ :: _ :: _ :: _, h => simp [unitOK] at h

/-! ### `_line_pair_iterator`: the k-th from-line with the k-th to-line -/

/-- The from-lines `_line_iterator` yields, each with its flag. -/
def sideF (L : List LItem) : List (Side × Bool) := L.filterMap fun x => x.1.map fun s => (s, x.2.2)

/-- The to-lines, each with its flag. -/
def sideT (L : List LItem) : List (Side × Bool) := L.filterMap fun x => x.2.1.map fun s => (s, x.2.2)

/-- The k-th from-line with the k-th to-line, flagged when either is, as long as both last. -/
def zipP : List (Side × Bool) → List (Side × Bool) → List PItem
  | f :: fs, t :: ts => (f.1, t.1, f.2 || t.2) :: zipP fs ts
  | _, _ => []

theorem pairDrain_eq : ∀ (fs ts : List (Side × Bool)),
    pairDrain fs ts = (zipP fs ts, fs.drop (min fs.length ts.length), ts.drop (min fs.length ts.length))
  | f :: fs, t :: ts => by
    simp only [pairDrain, zipP, pairDrain_eq fs ts, List.length_cons, Nat.add_min_add_right, List.drop_succ_cons]
  | [], ts => by simp [pairDrain, zipP]
  | f :: fs, [] => by simp [pairDrain, zipP]

theorem zipP_append : ∀ (A C B D : List (Side × Bool)),
    zipP (A ++ B) (C ++ D) =
      zipP A C ++ zipP (A.drop (min A.length C.length) ++ B) (C.drop (min A.length C.length) ++ D)
  | a :: A, c :: C, B, D => by
    simp only [List.cons_append, zipP, List.length_cons, Nat.add_min_add_right, List.drop_succ_cons,
      zipP_append A C B D]
  | [], C, B, D => by simp [zipP]
  | a :: A, [], B, D => by simp [zipP]

theorem zipP_nil_left (ts : List (Side × Bool)) : zipP [] ts = [] := by cases ts <;> rfl
theorem zipP_nil_right (fs : List (Side × Bool)) : zipP fs [] = [] := by cases fs <;> rfl

def qAdd (q : List (Side × Bool)) (o : Option Side) (d : Bool) : List (Side × Bool) :=
  match o with
  | some x => q ++ [(x, d)]
  | none => q

theorem pairGo_cons (f t : Option Side) (d : Bool) (r : List LItem) (fq tq : List (Side × Bool)) :
    pairGo ((f, t, d) :: r) fq tq =
      (pairDrain (qAdd fq f d) (qAdd tq t d)).1 ++
        pairGo r (pairDrain (qAdd fq f d) (qAdd tq t d)).2.1 (pairDrain (qAdd fq f d) (qAdd tq t d)).2.2 := by
  cases f <;> cases t <;> rfl

theorem pairGo_eq : ∀ (L : List LItem) (fq tq : List (Side × Bool)), (fq = [] ∨ tq = []) →
    pairGo L fq tq = zipP (fq ++ sideF L) (tq ++ sideT L)
  | [], fq, tq, h => by
    rcases h with rfl | rfl <;> simp [pairGo, sideF, sideT, zipP_nil_left, zipP_nil_right]
  | (f, t, d) :: r, fq, tq, _ => by
    rw [pairGo_cons]
    have e1 : fq ++ sideF ((f, t, d) :: r) = qAdd fq f d ++ sideF r := by
      cases f <;> simp [sideF, qAdd]
    have e2 : tq ++ sideT ((f, t, d) :: r) = qAdd tq t d ++ sideT r := by
      cases t <;> simp [sideT, qAdd]
    rw [e1, e2, pairDrain_eq, zipP_append]
    generalize qAdd fq f d = A
    generalize qAdd tq t d = C
    dsimp only
    rw [pairGo_eq r _ _ (by
      rcases Nat.le_total A.length C.length with h | h
      · left; simp [Nat.min_eq_left h]
      · right; simp [Nat.min_eq_right h])]

/-- `_line_pair_iterator`, `Lib/difflib.py:1547-1576`, on what `_line_iterator` yields and how it ends. -/
theorem pairIter_eq (g : Gen LItem) : pairIter g = (zipP (sideF g.1) (sideT g.1), g.2) := by
  unfold pairIter
  rw [pairGo_eq g.1 [] [] (Or.inl rfl)]
  rfl

/-! ### The context branch: the pairs within `context` lines of a change -/

/-- Whether pair `j` is a change (`found_diff`). -/
def flagAt (P : List PItem) (j : Nat) : Bool :=
  match P[j]? with
  | some p => p.2.2
  | none => false

/-- Whether pair `i` is within `c` pairs of a changed pair, before or after it. -/
def near (c : Nat) (P : List PItem) (i : Nat) : Bool :=
  (List.range P.length).any fun j => flagAt P j && decide (i ≤ j + c) && decide (j ≤ i + c)

/-- What the context branch yields for pair `i`: nothing when it is not near a change; else the pair, after
the separator `None, None, None` when `i > 0` and pair `i - 1` was not yielded. -/
def cell (c : Nat) (P : List PItem) (i : Nat) : List Item :=
  match P[i]? with
  | some p =>
    if near c P i then (if i > 0 && !near c P (i - 1) then [(none, none, none)] else []) ++ [ofP p] else []
  | none => []

/-- The context branch, `Lib/difflib.py:1585-1628`, with `K = context + 1`, on the pairs `P`. -/
def winOut (K : Nat) (P : List PItem) : List Item := (List.range P.length).flatMap (cell (K - 1) P)

def winFrom (c : Nat) (P : List PItem) (p : Nat) : List Item := (List.range' p (P.length - p)).flatMap (cell c P)

theorem flagAt_lt {P : List PItem} {j : Nat} (h : flagAt P j = true) : j < P.length := by
  unfold flagAt at h
  cases hj : P[j]? with
  | none => simp [hj] at h
  | some x => exact (List.getElem?_eq_some_iff.1 hj).1

theorem near_iff (c : Nat) (P : List PItem) (i : Nat) :
    near c P i = true ↔ ∃ j, flagAt P j = true ∧ i ≤ j + c ∧ j ≤ i + c := by
  unfold near
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, _, ⟨h1, h2⟩, h3⟩
    exact ⟨j, h1, h2, h3⟩
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨j, flagAt_lt h1, ⟨h1, h2⟩, h3⟩

theorem winFrom_end (c : Nat) (P : List PItem) (p : Nat) (h : P.length ≤ p) : winFrom c P p = [] := by
  simp [winFrom, Nat.sub_eq_zero_of_le h]

theorem winFrom_split (c : Nat) (P : List PItem) (p q : Nat) (h1 : p ≤ q) (h2 : q ≤ P.length) :
    winFrom c P p = (List.range' p (q - p)).flatMap (cell c P) ++ winFrom c P q := by
  unfold winFrom
  rw [← List.flatMap_append]
  have e : List.range' p (q - p) ++ List.range' q (P.length - q) = List.range' p (P.length - p) := by
    have := @List.range'_append p (q - p) (P.length - q) 1
    rw [show p + 1 * (q - p) = q by omega, show q - p + (P.length - q) = P.length - p by omega] at this
    exact this
  rw [e]

theorem flatMap_rows (c : Nat) (P : List PItem) : ∀ (len a : Nat),
    (∀ i, a ≤ i → i < a + len → cell c P i = (P[i]?).toList.map ofP) →
    (List.range' a len).flatMap (cell c P) = ((P.drop a).take len).map ofP
  | 0, a, _ => by simp
  | len + 1, a, h => by
    rw [List.range'_succ, List.flatMap_cons, h a (by omega) (by omega),
      flatMap_rows c P len (a + 1) (fun i h1 h2 => h i (by omega) (by omega))]
    by_cases ha : a < P.length
    · rw [List.drop_eq_getElem_cons ha, List.getElem?_eq_getElem ha]
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.take_succ_cons, List.cons_append,
        List.nil_append]
    · have h1 : P.drop a = [] := List.drop_eq_nil_of_le (by omega)
      have h2 : P.drop (a + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [h1, h2, List.getElem?_eq_none (by omega)]
      simp

theorem flatMap_empty (c : Nat) (P : List PItem) (len a : Nat) (h : ∀ i, a ≤ i → i < a + len → near c P i = false) :
    (List.range' a len).flatMap (cell c P) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro i hi
  rw [List.mem_range'_1] at hi
  unfold cell
  cases P[i]? with
  | none => rfl
  | some p => simp [h i hi.1 hi.2]

/-- A round of the context loop starts at `p`: the pair before it was yielded (or there is none), and every
change before it is more than `c` pairs back. -/
def Hp (c : Nat) (P : List PItem) (p : Nat) : Prop :=
  (p = 0 ∨ near c P (p - 1) = true) ∧ ∀ g, g < p → flagAt P g = true → g + c < p

/-- The after-context at `m`, `lines_to_write = ltw`: the last change `f` is `c - ltw` pairs before `m - 1`. -/
def InvA (c : Nat) (P : List PItem) (m ltw : Nat) : Prop :=
  ∃ f, f < m ∧ flagAt P f = true ∧ f + c = m - 1 + ltw ∧ (∀ g, f < g → g < m → flagAt P g = false) ∧ ltw ≤ c

/-! #### The circular buffer -/

/-- `contextLines[index % context] = ...` for each pair in turn. -/
def storeAll (K : Nat) : List (Option PItem) → Nat → List PItem → List (Option PItem)
  | buf, _, [] => buf
  | buf, idx, q :: r => storeAll K (buf.set (idx % K) (some q)) (idx + 1) r

theorem storeAll_length (K : Nat) : ∀ (L : List PItem) (buf : List (Option PItem)) (idx : Nat),
    (storeAll K buf idx L).length = buf.length
  | [], _, _ => rfl
  | q :: r, buf, idx => by simp [storeAll, storeAll_length K r]

theorem mod_ne (a d K : Nat) (hd : 0 < d) (hK : d < K) : (a + d) % K ≠ a % K := by
  intro h
  have := Nat.sub_mod_eq_zero_of_mod_eq h
  rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hK] at this
  omega

theorem storeAll_other (K : Nat) : ∀ (L : List PItem) (buf : List (Option PItem)) (idx x : Nat),
    (∀ t, t < L.length → (idx + t) % K ≠ x) → (storeAll K buf idx L)[x]? = buf[x]?
  | [], _, _, _, _ => rfl
  | q :: r, buf, idx, x, h => by
    simp only [storeAll]
    rw [storeAll_other K r _ (idx + 1) x (fun t ht => by
      have := h (t + 1) (by simp; omega)
      rwa [show idx + (t + 1) = idx + 1 + t by omega] at this)]
    exact List.getElem?_set_ne (by have := h 0 (by simp); simpa using this)

theorem storeAll_get (K : Nat) (hK : 0 < K) : ∀ (L : List PItem) (buf : List (Option PItem)) (idx : Nat),
    buf.length = K → ∀ i, i < L.length → L.length ≤ i + K →
    (storeAll K buf idx L)[(idx + i) % K]? = some L[i]?
  | [], _, _, _, i, hi, _ => by simp at hi
  | q :: r, buf, idx, hb, i, hi, hl => by
    simp only [storeAll]
    cases i with
    | zero =>
      rw [storeAll_other K r _ (idx + 1) _ (fun t ht => by
        rw [show idx + 1 + t = idx + (t + 1) by omega, Nat.add_zero]
        exact mod_ne _ _ _ (by omega) (by simp at hl; omega))]
      simp [hb, Nat.mod_lt _ hK]
    | succ i =>
      have := storeAll_get K hK r (buf.set (idx % K) (some q)) (idx + 1) (by simp [hb]) i
        (by simp at hi; omega) (by simp at hl; omega)
      rw [show idx + 1 + i = idx + (i + 1) by omega] at this
      simpa using this

theorem ctxWrite_eq (K : Nat) (buf : List (Option PItem)) : ∀ (cnt idx : Nat) (Q : List PItem),
    cnt ≤ Q.length → (∀ t, t < cnt → buf[(idx + t) % K]? = some Q[t]?) →
    ctxWrite K buf cnt idx = ((Q.take cnt).map ofP, .ok ())
  | 0, _, _, _, _ => by simp [ctxWrite]
  | cnt + 1, idx, Q, hQ, h => by
    match Q, hQ with
    | q :: Q', hQ =>
      have h0 : buf[idx % K]? = some (some q) := by simpa using h 0 (by omega)
      simp only [ctxWrite, Int.toNat_natCast, h0]
      rw [ctxWrite_eq K buf cnt (idx + 1) Q' (by simp at hQ; omega) (fun t ht => by
        rw [show idx + 1 + t = idx + (t + 1) by omega]
        simpa using h (t + 1) (by omega))]
      simp [Gen.and]

/-! #### The collecting loop -/

theorem ctxStore_pos (K : Nat) (hK : 0 < K) (buf : List (Option PItem)) (index : Nat) (p : PItem) :
    ctxStore (K : Int) buf index p = .ok (buf.set (index % K) (some p)) := by
  unfold ctxStore
  have h1 : (K : Int) ≠ 0 := by omega
  have h2 : ¬ (K : Int) < 0 := by omega
  have h3 : K ≠ 0 := by omega
  simp [h2, h3]

theorem flagAt_get (P : List PItem) (i : Nat) (h : i < P.length) : flagAt P i = P[i].2.2 := by
  simp [flagAt, List.getElem?_eq_getElem h]

theorem collect_none (K : Nat) (hK : 0 < K) (fin : Py Unit) (P : List PItem) : ∀ (N p : Nat), P.length - p = N →
    (∀ i, p ≤ i → flagAt P i = false) → ∀ buf idx,
    ctxCollect K fin (P.drop p) buf idx = (match fin with | .error e => .error e | .ok () => .ok none) := by
  intro N
  induction N with
  | zero =>
    intro p hN _ buf idx
    rw [List.drop_eq_nil_of_le (by omega)]
    cases fin <;> rfl
  | succ N ih =>
    intro p hN hf buf idx
    have hp : p < P.length := by omega
    rw [List.drop_eq_getElem_cons hp]
    unfold ctxCollect
    simp only [ctxStore_pos K hK]
    have := hf p (Nat.le_refl _)
    rw [flagAt_get P p hp] at this
    simp only [this, Bool.false_eq_true, if_false]
    exact ih (p + 1) (by omega) (fun i hi => hf i (by omega)) _ _

theorem collect_found (K : Nat) (hK : 0 < K) (fin : Py Unit) (P : List PItem) (j : Nat) (hj : j < P.length)
    (hfj : flagAt P j = true) : ∀ (N p : Nat), j - p = N → p ≤ j → (∀ i, p ≤ i → i < j → flagAt P i = false) →
    ∀ buf idx, ctxCollect K fin (P.drop p) buf idx =
      .ok (some (storeAll K buf idx ((P.drop p).take (j - p + 1)), idx + (j - p + 1), P.drop (j + 1))) := by
  intro N
  induction N with
  | zero =>
    intro p hN hpj _ buf idx
    have e : j = p := by omega
    subst e
    have e2 : (P.drop j).take (j - j + 1) = [P[j]] := by
      rw [show j - j + 1 = 1 by omega, List.take_one, List.head?_drop, List.getElem?_eq_getElem hj]; rfl
    rw [e2, List.drop_eq_getElem_cons hj]
    unfold ctxCollect
    simp only [ctxStore_pos K hK]
    rw [flagAt_get P j hj] at hfj
    simp [hfj, storeAll]
  | succ N ih =>
    intro p hN hpj hf buf idx
    have hp : p < P.length := by omega
    rw [List.drop_eq_getElem_cons hp]
    unfold ctxCollect
    simp only [ctxStore_pos K hK]
    have := hf p (Nat.le_refl _) (by omega)
    rw [flagAt_get P p hp] at this
    simp only [this, Bool.false_eq_true, if_false]
    rw [ih (p + 1) (by omega) (by omega) (fun i h1 h2 => hf i (by omega) h2)]
    rw [show j - p + 1 = (j - (p + 1) + 1) + 1 by omega, List.take_succ_cons]
    simp only [storeAll]
    rw [show idx + 1 + (j - (p + 1) + 1) = idx + (j - (p + 1) + 1 + 1) by omega]

/-! #### Rounds of the context loop -/

theorem first_flag (P : List PItem) : ∀ (N m : Nat), P.length - m = N → (∃ j, m ≤ j ∧ flagAt P j = true) →
    ∃ j, m ≤ j ∧ flagAt P j = true ∧ ∀ i, m ≤ i → i < j → flagAt P i = false := by
  intro N
  induction N with
  | zero =>
    intro m hN ⟨j, h1, h2⟩
    have := flagAt_lt h2
    omega
  | succ N ih =>
    intro m hN ⟨j, h1, h2⟩
    cases hm : flagAt P m with
    | true => exact ⟨m, Nat.le_refl _, hm, fun i h1 h2 => by omega⟩
    | false =>
      have hjm : j ≠ m := by intro e; subst e; rw [hm] at h2; cases h2
      obtain ⟨j', h1', h2', h3'⟩ := ih (m + 1) (by omega) ⟨j, by omega, h2⟩
      refine ⟨j', by omega, h2', fun i hi1 hi2 => ?_⟩
      by_cases e : i = m
      · subst e; exact hm
      · exact h3' i (by omega) hi2

/-- `ctxAfter` followed, when it stops at `lines_to_write == 0`, by the next round. -/
def aft (K : Nat) (fin : Py Unit) (fa fl : Nat) (R : List PItem) (ltw : Int) : Gen Item :=
  match (ctxAfter K fin fa R ltw).2 with
  | none => (ctxAfter K fin fa R ltw).1
  | some ps => Gen.and (ctxAfter K fin fa R ltw).1 (ctxLoop K fin fl ps)

theorem gen_and_pre (h : List Item) (x y : Gen Item) :
    Gen.and (h ++ x.1, x.2) y = (h ++ (Gen.and x y).1, (Gen.and x y).2) := by
  obtain ⟨a, b⟩ := x
  cases b <;> simp [Gen.and]

theorem winFrom_cons (c : Nat) (P : List PItem) (m : Nat) (hm : m < P.length) :
    winFrom c P m = cell c P m ++ winFrom c P (m + 1) := by
  rw [winFrom_split c P m (m + 1) (by omega) hm, show m + 1 - m = 1 by omega]
  simp

theorem near_false (c : Nat) (P : List PItem) (i : Nat) (h : ∀ g, flagAt P g = true → g + c < i ∨ i + c < g) :
    near c P i = false := by
  cases hn : near c P i with
  | false => rfl
  | true =>
    obtain ⟨g, h1, h2, h3⟩ := (near_iff c P i).1 hn
    rcases h g h1 with h4 | h4 <;> omega

theorem near_true (c : Nat) (P : List PItem) (i g : Nat) (hg : flagAt P g = true) (h1 : i ≤ g + c) (h2 : g ≤ i + c) :
    near c P i = true := (near_iff c P i).2 ⟨g, hg, h1, h2⟩

theorem cell_row (c : Nat) (P : List PItem) (i : Nat) (hn : near c P i = true) (hs : i = 0 ∨ near c P (i - 1) = true) :
    cell c P i = (P[i]?).toList.map ofP := by
  unfold cell
  cases P[i]? with
  | none => rfl
  | some p =>
    rcases hs with rfl | hs
    · simp [hn]
    · simp [hn, hs]

theorem ctx_main (c : Nat) (fin : Py Unit) (P : List PItem) : ∀ (N m : Nat), P.length - m = N →
    (Hp c P m → ∀ fuel, P.length - m < fuel →
      ctxLoop ((c + 1 : Nat) : Int) fin fuel (P.drop m) = (winFrom c P m, fin)) ∧
    (∀ ltw : Nat, InvA c P m ltw → ∀ fa fl, P.length - m < fa → P.length - m < fl →
      aft (c + 1) fin fa fl (P.drop m) ltw = (winFrom c P m, fin)) := by
  have hK : 0 < c + 1 := Nat.succ_pos c
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro m hN
  have L2 : Hp c P m → ∀ fuel, P.length - m < fuel →
      ctxLoop ((c + 1 : Nat) : Int) fin fuel (P.drop m) = (winFrom c P m, fin) := by
    intro hp fuel hfuel
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    by_cases hex : ∃ j, m ≤ j ∧ flagAt P j = true
    · obtain ⟨j, hmj, hfj, hmin⟩ := first_flag P _ m rfl hex
      have hjn : j < P.length := flagAt_lt hfj
      unfold ctxLoop
      rw [collect_found (c + 1) hK fin P j hjn hfj _ m rfl hmj hmin]
      simp only [Int.toNat_natCast]
      generalize hM : j - m + 1 = M
      have hbuf := storeAll_get (c + 1) hK ((P.drop m).take M) (List.replicate (c + 1) none) 0 (by simp)
      have hLlen : ((P.drop m).take M).length = M := by simp; omega
      have hhead : (if ((0 + M : Nat) : Int) > ((c + 1 : Nat) : Int) then
            Gen.and ([(none, none, none)], .ok ())
              (ctxWrite ((c + 1 : Nat) : Int) (storeAll (c + 1) (List.replicate (c + 1) none) 0 ((P.drop m).take M))
                (c + 1) (0 + M))
          else ctxWrite ((c + 1 : Nat) : Int) (storeAll (c + 1) (List.replicate (c + 1) none) 0 ((P.drop m).take M))
            (0 + M) 0) =
          ((List.range' m M).flatMap (cell c P), .ok ()) := by
        rw [Nat.zero_add]
        by_cases hgt : M > c + 1
        · have hc : ((M : Nat) : Int) > ((c + 1 : Nat) : Int) := by omega
          rw [if_pos hc]
          rw [ctxWrite_eq (c + 1) _ (c + 1) M (((P.drop m).take M).drop (M - (c + 1))) (by simp; omega)
            (fun t ht => by
              rw [show (M + t) % (c + 1) = (0 + (M - (c + 1) + t)) % (c + 1) by
                rw [Nat.zero_add, show M + t = (M - (c + 1) + t) + (c + 1) by omega, Nat.add_mod_right]]
              rw [hbuf (M - (c + 1) + t) (by omega) (by omega), List.getElem?_drop])]
          simp only [Gen.and, List.singleton_append]
          have eL : (((P.drop m).take M).drop (M - (c + 1))).take (c + 1) =
              P[j - c] :: (P.drop (j - c + 1)).take c := by
            rw [List.drop_take, List.drop_drop, List.take_take, show m + (M - (c + 1)) = j - c by omega,
              show min (c + 1) (M - (M - (c + 1))) = c + 1 by omega,
              List.drop_eq_getElem_cons (by omega : j - c < P.length), List.take_succ_cons]
          have eR : List.range' m M = List.range' m (M - (c + 1)) ++ ((j - c) :: List.range' (j - c + 1) c) := by
            have := @List.range'_append m (M - (c + 1)) (c + 1) 1
            rw [show m + 1 * (M - (c + 1)) = j - c by omega, show M - (c + 1) + (c + 1) = M by omega,
              List.range'_succ] at this
            exact this.symm
          rw [eL, eR, List.flatMap_append]
          rw [flatMap_empty c P (M - (c + 1)) m (fun i h1 h2 => near_false _ _ _ (fun g hg => by
            by_cases hgm : g < m
            · have := hp.2 g hgm hg; omega
            · by_cases hgj : g < j
              · rw [hmin g (by omega) hgj] at hg; cases hg
              · right; omega)), List.nil_append, List.flatMap_cons]
          have hs : cell c P (j - c) = [(none, none, none), ofP P[j - c]] := by
            unfold cell
            rw [List.getElem?_eq_getElem (by omega)]
            have n1 : near c P (j - c) = true := near_true _ _ _ j hfj (by omega) (by omega)
            have n2 : near c P (j - c - 1) = false := near_false _ _ _ (fun g hg => by
              by_cases hgm : g < m
              · have := hp.2 g hgm hg; omega
              · by_cases hgj : g < j
                · rw [hmin g (by omega) hgj] at hg; cases hg
                · right; omega)
            have n3 : j - c > 0 := by omega
            simp [n1, n2, n3]
          rw [hs, flatMap_rows c P c (j - c + 1) (fun i h1 h2 => cell_row _ _ _
            (near_true _ _ _ j hfj (by omega) (by omega)) (Or.inr (near_true _ _ _ j hfj (by omega) (by omega))))]
          simp only [List.map_cons, List.cons_append, List.nil_append]
        · have hc : ¬ ((M : Nat) : Int) > ((c + 1 : Nat) : Int) := by omega
          rw [if_neg hc]
          rw [ctxWrite_eq (c + 1) _ M 0 ((P.drop m).take M) (by simp; omega) (fun t ht => by
            rw [hbuf t (by omega) (by omega)])]
          rw [flatMap_rows c P M m (fun i h1 h2 => cell_row _ _ _ (near_true _ _ _ j hfj (by omega) (by omega))
            (by
              by_cases him : i = m
              · subst him
                rcases hp.1 with h | h
                · left; exact h
                · right; exact h
              · right; exact near_true _ _ _ j hfj (by omega) (by omega)))]
          simp only [List.take_take, Nat.min_self]
      rw [hhead]
      dsimp only
      have hafter := (ih (P.length - (j + 1)) (by omega) (j + 1) rfl).2 c
        ⟨j, by omega, hfj, by omega, fun g h1 h2 => by omega, Nat.le_refl _⟩
        ((P.drop (j + 1)).length + 1) fuel (by simp) (by omega)
      have hK1 : (((c + 1 : Nat) : Int) - 1) = ((c : Nat) : Int) := by omega
      rw [hK1]
      unfold aft at hafter
      revert hafter
      cases hr : (ctxAfter ((c + 1 : Nat) : Int) fin ((P.drop (j + 1)).length + 1) (P.drop (j + 1))
          ((c : Nat) : Int)).2 with
      | none =>
        intro hafter
        dsimp only at hafter ⊢
        rw [hafter, winFrom_split c P m (j + 1) (by omega) (by omega), show j + 1 - m = M by omega]
      | some ps =>
        intro hafter
        dsimp only at hafter ⊢
        rw [gen_and_pre, hafter, winFrom_split c P m (j + 1) (by omega) (by omega),
          show j + 1 - m = M by omega]
    · have hnone : ∀ i, m ≤ i → flagAt P i = false := by
        intro i hi
        cases h : flagAt P i with
        | false => rfl
        | true => exact absurd ⟨i, hi, h⟩ hex
      unfold ctxLoop
      rw [collect_none (c + 1) hK fin P _ m rfl hnone]
      have hw : winFrom c P m = [] := by
        unfold winFrom
        rw [flatMap_empty c P _ m (fun i h1 h2 => near_false _ _ _ (fun g hg => by
          by_cases hgm : g < m
          · have := hp.2 g hgm hg; omega
          · rw [hnone g (by omega)] at hg; cases hg))]
      rw [hw]
      cases fin with
      | error e => rfl
      | ok u => cases u; rfl
  refine ⟨L2, ?_⟩
  intro ltw hinv fa fl hfa hfl
  obtain ⟨fa, rfl⟩ : ∃ f, fa = f + 1 := ⟨fa - 1, by omega⟩
  obtain ⟨f, hfm, hff, hfc, hfg, hlc⟩ := hinv
  cases ltw with
  | zero =>
    unfold aft
    simp only [ctxAfter]
    rw [if_pos (by rfl)]
    show Gen.and ([], .ok ()) (ctxLoop ((c + 1 : Nat) : Int) fin fl (P.drop m)) = _
    rw [L2 ⟨Or.inr (near_true _ _ _ f hff (by omega) (by omega)), fun g hg1 hg2 => by
      by_cases hgf : g ≤ f
      · omega
      · rw [hfg g (by omega) hg1] at hg2; cases hg2⟩ fl hfl]
    rfl
  | succ l =>
    by_cases hm : m < P.length
    · unfold aft
      rw [List.drop_eq_getElem_cons hm]
      simp only [ctxAfter, pullP]
      have hne : ((l + 1 : Nat) : Int) ≠ 0 := by omega
      rw [if_neg hne]
      have hl' : (if P[m].2.2 = true then ((c + 1 : Nat) : Int) - 1 else ((l + 1 : Nat) : Int) - 1) =
          (((if P[m].2.2 = true then c else l : Nat)) : Int) := by
        split <;> omega
      simp only [hl']
      have hnext := (ih (P.length - (m + 1)) (by omega) (m + 1) rfl).2
        (if P[m].2.2 = true then c else l) (by
          by_cases hb : P[m].2.2 = true
          · rw [if_pos hb]
            exact ⟨m, by omega, by rw [flagAt_get P m hm]; exact hb, by omega, fun g h1 h2 => by omega,
              Nat.le_refl _⟩
          · rw [if_neg hb]
            exact ⟨f, by omega, hff, by omega, fun g h1 h2 => by
              by_cases e : g = m
              · subst e; rw [flagAt_get P g hm]; simpa using hb
              · exact hfg g h1 (by omega), by omega⟩) fa fl (by omega) (by omega)
      unfold aft at hnext
      revert hnext
      cases hr : (ctxAfter ((c + 1 : Nat) : Int) fin fa (P.drop (m + 1))
          (((if P[m].2.2 = true then c else l : Nat)) : Int)).2 with
      | none =>
        intro hnext
        dsimp only at hnext ⊢
        rw [winFrom_cons c P m hm, cell_row c P m (near_true _ _ _ f hff (by omega) (by omega))
          (Or.inr (near_true _ _ _ f hff (by omega) (by omega))), List.getElem?_eq_getElem hm]
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.singleton_append]
        rw [hnext]
      | some ps =>
        intro hnext
        dsimp only at hnext ⊢
        rw [winFrom_cons c P m hm, cell_row c P m (near_true _ _ _ f hff (by omega) (by omega))
          (Or.inr (near_true _ _ _ f hff (by omega) (by omega))), List.getElem?_eq_getElem hm]
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.singleton_append]
        have := gen_and_pre [ofP P[m]] (ctxAfter ((c + 1 : Nat) : Int) fin fa (P.drop (m + 1))
          (((if P[m].2.2 = true then c else l : Nat)) : Int)).1 (ctxLoop ((c + 1 : Nat) : Int) fin fl ps)
        simp only [List.singleton_append] at this
        rw [this, hnext]
    · unfold aft
      rw [List.drop_eq_nil_of_le (by omega), winFrom_end c P m (by omega)]
      have hne : ((l + 1 : Nat) : Int) ≠ 0 := by omega
      simp only [ctxAfter]
      rw [if_neg hne]
      simp only [pullP]
      cases fin with
      | error e => rfl
      | ok u => cases u; rfl

/-! ### `_mdiff` -/

/-- `_mdiff(fromlines, tolines, context, linejunk, charjunk)` (`Lib/difflib.py:1361-1628`) when `ndiff`
yields the units `us` and then ends with `fin`: `L` is what `_line_iterator` yields (`liU`), `P` the pairs of
`_line_pair_iterator` (the k-th from-line with the k-th to-line, `zipP`). With `context=None` every pair, then
how `L` ended. Else `[None]*(context + 1)` is made before anything is pulled: a float is the `TypeError` of
`sequence_repeat`, a count outside `Py_ssize_t` its `OverflowError`, one past `PY_SSIZE_T_MAX / 8` the
`MemoryError` of `list_repeat`; a count `<= 0` raises at the first pair stored (`ZeroDivisionError` of
`index % 0`, `IndexError` of the empty list), or ends as `L` did when there is none; otherwise the pairs within
`context` pairs of a changed one, with `None, None, None` before each run of them that neither starts the list
nor follows the last pair yielded (`winOut`), then how `L` ended. -/
def mdiffSpec (us : List (List Str)) (fin : Py Unit) (context : Option NumL) : Gen Item :=
  let L := liU fin us 0 0 0
  let P := zipP (sideF L.1) (sideT L.1)
  match context with
  | none => (P.map ofP, L.2)
  | some (.float _) => ([], .error (.typeError "can't multiply sequence by non-int of type 'float'"))
  | some (.int c) =>
    if c + 1 > 9223372036854775807 ∨ c + 1 < -9223372036854775808 then
      ([], .error (.overflowError "cannot fit 'int' into an index-sized integer"))
    else if c + 1 > 1152921504606846975 then ([], .error (.named "MemoryError" ""))
    else if c + 1 ≤ 0 then
      match P with
      | [] => ([], L.2)
      | _ :: _ => ([], .error (if c + 1 = 0 then .zeroDivisionError "division by zero"
          else .indexError "list assignment index out of range"))
    else (winOut (c + 1).toNat P, L.2)

theorem units_length : ∀ (us : List (List Str)), (∀ u ∈ us, unitOK u = true) → us.length ≤ us.flatten.length
  | [], _ => by simp
  | u :: us, h => by
    have hu := h u (by simp)
    have := units_length us (fun v hv => h v (by simp [hv]))
    have hne : 0 < u.length := by
      match u, hu with
      | [_], _ => simp
      | [_, _, _], _ => simp
      | [_, _, _, _], _ => simp
      | [], h => simp [unitOK] at h
      | _ :: _ :: _ :: _ :: _ :: _, h => simp [unitOK] at h
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

theorem ctxLoop_nonpos (ctx : Int) (h : ctx ≤ 0) (fin : Py Unit) (fuel : Nat) (P : List PItem) :
    ctxLoop ctx fin (fuel + 1) P =
      match P with
      | [] => ([], fin)
      | _ :: _ => ([], .error (if ctx = 0 then .zeroDivisionError "division by zero"
          else .indexError "list assignment index out of range")) := by
  unfold ctxLoop
  cases P with
  | nil =>
    simp only [ctxCollect]
    cases fin with
    | error e => rfl
    | ok u => cases u; rfl
  | cons p r =>
    simp only [ctxCollect, ctxStore]
    by_cases h0 : ctx = 0
    · simp [h0]
    · have h1 : ctx < 0 := by omega
      simp [h0, h1]

/-- `_mdiff` on any decomposition of what `ndiff` yields into units. -/
theorem mdiff_units (fromlines tolines : List Str) (context : Option NumL) (lj : Option (Str → Py Bool))
    (cj : Option (Nat → Py Bool)) (us : List (List Str)) (hus : ∀ u ∈ us, unitOK u = true)
    (hflat : us.flatten = (compareO lj cj fromlines tolines).1) :
    mdiffN fromlines tolines context lj cj = mdiffSpec us (compareO lj cj fromlines tolines).2 context := by
  generalize hnd : compareO lj cj fromlines tolines = nd at hflat
  have hli : lineIter nd.2 (nd.1.length + 2) [] nd.1 0 0 (0, 0) none = liU nd.2 us 0 0 0 := by
    have := units_length us hus
    rw [hflat] at this
    exact lineIter_liU nd.2 us hus (nd.1.length + 2) [] nd.1 0 0 0 0 none (by omega) (by simp)
      (by rw [hflat]; simp) (Or.inl rfl)
  have hmd : ∀ c, mdiff fromlines tolines c lj cj =
      let pi := pairIter (liU nd.2 us 0 0 0)
      match c with
      | none => (pi.1.map ofP, pi.2)
      | some c =>
        match ctxAlloc (c + 1) with
        | .error e => ([], .error e)
        | .ok () => ctxLoop (c + 1) pi.2 (pi.1.length + 1) pi.1 := by
    intro c
    unfold mdiff
    rw [hnd]
    dsimp only
    rw [hli]
    cases c <;> rfl
  unfold mdiffSpec
  cases context with
  | none =>
    simp only [mdiffN, hmd, pairIter_eq]
  | some n =>
    cases n with
    | float x => rfl
    | int c =>
      simp only [mdiffN, hmd, pairIter_eq]
      unfold ctxAlloc
      by_cases h1 : c + 1 > 9223372036854775807 ∨ c + 1 < -9223372036854775808
      · simp only [h1, if_true]
      · simp only [h1, if_false]
        by_cases h2 : c + 1 > 1152921504606846975
        · simp only [h2, if_true]
        · simp only [h2, if_false]
          by_cases h3 : c + 1 ≤ 0
          · simp only [h3, if_true]
            rw [ctxLoop_nonpos (c + 1) h3]
          · simp only [h3, if_false]
            obtain ⟨k, hk⟩ : ∃ k : Nat, c + 1 = ((k + 1 : Nat) : Int) := ⟨(c + 1).toNat - 1, by omega⟩
            rw [hk, Int.toNat_natCast]
            generalize zipP (sideF (liU nd.2 us 0 0 0).1) (sideT (liU nd.2 us 0 0 0).1) = P
            have := (ctx_main k (liU nd.2 us 0 0 0).2 P (P.length - 0) 0 rfl).1
              ⟨Or.inl rfl, fun g hg => absurd hg (Nat.not_lt_zero g)⟩ (P.length + 1) (by omega)
            rw [List.drop_zero] at this
            rw [this]
            simp [winOut, winFrom, List.range_eq_range']

/-! ### The units, read off the lines -/

/-- The units of a list of lines, left to right: `'- '`, `'? '`, `'+ '` then an optional `'? '`; `'- '`, `'+ '`,
`'? '`; else one line. -/
def unitsOf : List Str → List (List Str)
  | [] => []
  | [a] => [[a]]
  | [a, q] => [[a], [q]]
  | a :: q :: b :: rest =>
    if hd a = 45 ∧ hd q = 63 ∧ hd b = 43 then
      match rest with
      | r :: rest' => if hd r = 63 then [a, q, b, r] :: unitsOf rest' else [a, q, b] :: unitsOf (r :: rest')
      | [] => [[a, q, b]]
    else if hd a = 45 ∧ hd q = 43 ∧ hd b = 63 then [a, q, b] :: unitsOf rest
    else [a] :: unitsOf (q :: b :: rest)

theorem flatten_nil_units {us : List (List Str)} (hu : ∀ u ∈ us, unitOK u = true) (h : us.flatten = []) : us = [] := by
  cases us with
  | nil => rfl
  | cons u r =>
    have := hu u (by simp)
    simp only [List.flatten_cons, List.append_eq_nil_iff] at h
    rw [h.1] at this
    simp [unitOK] at this

theorem head_facts (us : List (List Str)) (hu : ∀ u ∈ us, unitOK u = true) :
    (∀ q R, us.flatten = q :: R → hd q ≠ 63) ∧ (∀ q b R, us.flatten = q :: b :: R → hd q = 43 → hd b ≠ 63) := by
  have h := look_facts us hu
  refine ⟨fun q R e => ?_, fun q b R e hq => ?_⟩
  · have := h.1
    rw [show look us.flatten = q :: (R ++ List.replicate 4 [88]) by simp [look, e]] at this
    exact this
  · have := h.2
    rw [show look us.flatten = q :: b :: (R ++ List.replicate 4 [88]) by simp [look, e]] at this
    exact this hq

/-- On a sequence of units, `unitsOf` gives them back. -/
theorem unitsOf_flatten : ∀ (us : List (List Str)), (∀ u ∈ us, unitOK u = true) → unitsOf us.flatten = us
  | [], _ => rfl
  | u :: us, hus => by
    have hu := hus u (by simp)
    have hus' : ∀ v ∈ us, unitOK v = true := fun v h => hus v (by simp [h])
    have ih := unitsOf_flatten us hus'
    obtain ⟨F1, F2⟩ := head_facts us hus'
    match u, hu with
    | [a], hu =>
      simp only [unitOK, Bool.or_eq_true, beq_iff_eq] at hu
      simp only [List.flatten_cons, List.singleton_append]
      generalize hR : us.flatten = R at ih F1 F2 ⊢
      match R, hR with
      | [], hR => rw [flatten_nil_units hus' hR]; rfl
      | [q], hR => rw [← ih]; rfl
      | q :: b :: rest, hR =>
        have n1 := F1 q (b :: rest) rfl
        have c1 : ¬ (hd a = 45 ∧ hd q = 63 ∧ hd b = 43) := by omega
        have c2 : ¬ (hd a = 45 ∧ hd q = 43 ∧ hd b = 63) := by
          intro ⟨_, h2, h3⟩
          exact F2 q b rest rfl h2 h3
        cases rest <;> simp only [unitsOf, c1, c2, if_false] <;>
          first | rw [ih] | (rw [← ih]; simp [unitsOf])
    | [a, q, b], hu =>
      simp only [unitOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hu
      simp only [List.flatten_cons, List.cons_append, List.nil_append]
      generalize hR : us.flatten = R at ih F1 F2 ⊢
      rcases hu with ⟨ha, (⟨hq, hb⟩ | ⟨hq, hb⟩)⟩
      · have c1 : hd a = 45 ∧ hd q = 63 ∧ hd b = 43 := ⟨ha, hq, hb⟩
        match R, hR with
        | [], hR => rw [flatten_nil_units hus' hR]; simp [unitsOf, c1]
        | r :: rest', hR =>
          have n1 := F1 r rest' rfl
          simp only [unitsOf, c1, and_self, if_true, n1, if_false]
          rw [ih]
      · have c1 : ¬ (hd a = 45 ∧ hd q = 63 ∧ hd b = 43) := by omega
        have c2 : hd a = 45 ∧ hd q = 43 ∧ hd b = 63 := ⟨ha, hq, hb⟩
        cases R <;> simp only [unitsOf, c1, c2, and_self, if_true, if_false, Nat.reduceEqDiff, and_false,
          false_and, reduceIte] <;>
          first | rw [ih] | (rw [← ih]; simp [unitsOf])
    | [a, q, b, r], hu =>
      simp only [unitOK, Bool.and_eq_true, beq_iff_eq] at hu
      obtain ⟨⟨⟨ha, hq⟩, hb⟩, hr⟩ := hu
      simp only [List.flatten_cons, List.cons_append, List.nil_append]
      have c1 : hd a = 45 ∧ hd q = 63 ∧ hd b = 43 := ⟨ha, hq, hb⟩
      simp only [unitsOf, c1, and_self, if_true, hr]
      rw [ih]
    | [], h => simp [unitOK] at h
    | _ :: _ :: _ :: _ :: _ :: _, h => simp [unitOK] at h

/-- `_mdiff` on what `ndiff` yields (`S`) and how it ends (`fin`). -/
def mdiffOf (S : List Str) (fin : Py Unit) (context : Option NumL) : Gen Item := mdiffSpec (unitsOf S) fin context

/-- **`_mdiff` (`Lib/difflib.py:1361-1628`), for every pair of line lists, every `context` (`None`, an int or a
float) and every `linejunk`/`charjunk` (absent, or a function that may raise)**: what `ndiff` yields before it
ends or raises (`compareO`, `Differ.compare` and its callees, `ndiff` at `Lib/difflib.py:1324-1359`) is a
sequence of units (`'  '`, `'- '` or `'+ '` alone, or the `'- '` `['? ']` `'+ '` `['? ']` of `_qformat`), and
the generator yields exactly `mdiffSpec` of those units and ends as it says: the lines of `_line_iterator`
(`liU`: `_make_line`'s markup and line numbers, the four-line look-ahead with `'X'` past the end,
`num_blanks_pending` and the blank lines), paired by `_line_pair_iterator` (`zipP`), all of them for
`context=None`, else the context window (`winOut`, with the `None, None, None` separators) after the checks
of `[None]*(context + 1)`. An exception of `ndiff` (the two callbacks' included) surfaces when the look-ahead
first needs a line it cannot get, after everything yielded before it; nothing is yielded after it. -/
def MdiffBody : Prop :=
  ∀ (fromlines tolines : List Str) (context : Option NumL) (lj : Option (Str → Py Bool))
    (cj : Option (Nat → Py Bool)),
    Units (compareO lj cj fromlines tolines).1 ∧
    mdiffN fromlines tolines context lj cj =
      mdiffOf (compareO lj cj fromlines tolines).1 (compareO lj cj fromlines tolines).2 context

theorem mdiffBody_proven : MdiffBody := by
  intro fromlines tolines context lj cj
  obtain ⟨us, hus, hflat⟩ := units_compareO lj cj fromlines tolines
  refine ⟨⟨us, hus, hflat⟩, ?_⟩
  unfold mdiffOf
  rw [← hflat, unitsOf_flatten us hus]
  exact mdiff_units fromlines tolines context lj cj us hus hflat

end PyLean.TextLibs.Difflib
