import PyLean.TextLibs.TextwrapFull

/-!
`TextWrapper.__init__`, `_munge_whitespace` and `_fix_sentence_endings`, each for every input.
-/

namespace PyLean.TextLibs.Textwrap

open PyLean

/-! ## `__init__` -/

def selWidth : Kw → Option Int | .width v => some v | _ => none
def selInitial : Kw → Option (List Nat) | .initialIndent v => some v | _ => none
def selSubsequent : Kw → Option (List Nat) | .subsequentIndent v => some v | _ => none
def selExpand : Kw → Option Bool | .expandTabs v => some v | _ => none
def selReplace : Kw → Option Bool | .replaceWhitespace v => some v | _ => none
def selFix : Kw → Option Bool | .fixSentenceEndings v => some v | _ => none
def selBreakLong : Kw → Option Bool | .breakLongWords v => some v | _ => none
def selDrop : Kw → Option Bool | .dropWhitespace v => some v | _ => none
def selBoh : Kw → Option Flag | .breakOnHyphens v => some v | _ => none
def selTabsize : Kw → Option Int | .tabsize v => some v | _ => none
def selMax : Kw → Option (Option Int) | .maxLines v => some v | _ => none
def selPlaceholder : Kw → Option (List Nat) | .placeholder v => some v | _ => none

/-- The value of the last keyword of one name, or the default. -/
def lastOr {α : Type} (sel : Kw → Option α) (kws : List Kw) (d : α) : α := ((kws.filterMap sel).getLast?).getD d

theorem foldl_sel {α : Type} (g : α → Kw → α) (sel : Kw → Option α) (hg : ∀ a k, g a k = (sel k).getD a) :
    ∀ (kws : List Kw) (d : α), kws.foldl g d = lastOr sel kws d := by
  intro kws
  induction kws with
  | nil => intro d; rfl
  | cons k ks ih =>
    intro d
    simp only [List.foldl_cons, ih, lastOr, hg, List.filterMap_cons]
    cases hk : sel k with
    | none => simp
    | some v =>
      simp only [Option.getD_some]
      cases h : (ks.filterMap sel).getLast? with
      | none =>
        have : ks.filterMap sel = [] := List.getLast?_eq_none_iff.mp h
        simp [this]
      | some w =>
        have : ((v :: ks.filterMap sel)).getLast? = some w := by
          rw [List.getLast?_cons]; simp [h]
        simp [this]

theorem firstOther_app (pre post : List Kw) (n : String) (h : ∀ k ∈ pre, ∀ m, k ≠ .other m) :
    firstOther (pre ++ .other n :: post) = some n := by
  induction pre with
  | nil => rfl
  | cons k ks ih =>
    have h1 := h k (by simp)
    have ih' := ih (fun k' hk' => h k' (by simp [hk']))
    cases k <;> first | (exact absurd rfl (h1 _)) | (simp only [List.cons_append, firstOther]; exact ih')

theorem firstOther_none (kws : List Kw) (h : ∀ k ∈ kws, ∀ m, k ≠ .other m) : firstOther kws = none := by
  induction kws with
  | nil => rfl
  | cons k ks ih =>
    have h1 := h k (by simp)
    have ih' := ih (fun k' hk' => h k' (by simp [hk']))
    cases k <;> first | (exact absurd rfl (h1 _)) | (simp only [firstOther]; exact ih')

/-- `TextWrapper(**kws)`, `Lib/textwrap.py:112-137`: a keyword that names no parameter is a `TypeError`
that names the first one; otherwise each of the twelve attributes is its keyword's value, or the
default of the signature. -/
def TwInitStores : Prop :=
  ∀ kws : List Kw,
    (∀ pre n post, kws = pre ++ .other n :: post → (∀ k ∈ pre, ∀ m, k ≠ .other m) →
      construct kws = .error (.typeError s!"~TextWrapper.__init__() got an unexpected keyword argument '{n}'")) ∧
    ((∀ k ∈ kws, ∀ m, k ≠ .other m) → ∃ c, construct kws = .ok c ∧
      c.width = lastOr selWidth kws 70 ∧ c.initial = lastOr selInitial kws [] ∧
      c.subsequent = lastOr selSubsequent kws [] ∧ c.expandTabs = lastOr selExpand kws true ∧
      c.replaceWs = lastOr selReplace kws true ∧ c.fixSE = lastOr selFix kws false ∧
      c.breakLong = lastOr selBreakLong kws true ∧ c.dropWs = lastOr selDrop kws true ∧
      c.breakHyph = (lastOr selBoh kws ⟨true, true⟩).truthy ∧ c.bohIsTrue = (lastOr selBoh kws ⟨true, true⟩).isTrue ∧
      c.tabsize = lastOr selTabsize kws 8 ∧ c.maxLines = lastOr selMax kws none ∧
      c.placeholder = lastOr selPlaceholder kws [32, 91, 46, 46, 46, 93])

theorem twInitStores_proven : TwInitStores := by
  intro kws
  refine ⟨?_, ?_⟩
  · intro pre n post h hp
    subst h
    simp [construct, firstOther_app pre post n hp]
  · intro h
    refine ⟨twInit (kwWidth kws) (kwInitial kws) (kwSubsequent kws) (kwExpand kws) (kwReplace kws)
      (kwFix kws) (kwBreakLong kws) (kwDrop kws) (kwBoh kws) (kwTabsize kws) (kwMax kws) (kwPlaceholder kws),
      by simp [construct, firstOther_none kws h], ?_⟩
    simp only [twInit]
    have hb : kwBoh kws = lastOr selBoh kws ⟨true, true⟩ := foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _
    refine ⟨foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _,
      foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _,
      by rw [hb], by rw [hb],
      foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _⟩ <;>
    intro a k <;> cases k <;> rfl

/-! ## `_munge_whitespace` -/

/-- The column after `out`: the characters since the last `\n` or `\r`. -/
def colOf (out : List Nat) : Nat := (out.reverse.takeWhile (fun c => !(c == 10 || c == 13))).length

/-- `str.expandtabs` as its documentation says it: each tab becomes the spaces up to the next multiple
of `tabsize` counted from the start of its line (none for `tabsize ≤ 0`); `\n` and `\r` start a line. -/
def expSpec (ts : Int) : List Nat → List Nat → List Nat
  | out, [] => out
  | out, c :: r =>
    expSpec ts (out ++ if c = 9 then (if ts > 0 then List.replicate (ts - (colOf out : Int) % ts).toNat 32 else [])
      else [c]) r

theorem colOf_spaces (out : List Nat) (n : Nat) : colOf (out ++ List.replicate n 32) = colOf out + n := by
  unfold colOf
  rw [List.reverse_append, List.reverse_replicate, List.takeWhile_append_of_pos (by simp)]
  simp; omega

theorem colOf_char (out : List Nat) (c : Nat) :
    colOf (out ++ [c]) = if c = 10 ∨ c = 13 then 0 else colOf out + 1 := by
  unfold colOf
  by_cases h : c = 10 ∨ c = 13
  · rcases h with rfl | rfl <;> simp [List.takeWhile_cons]
  · have h1 : c ≠ 10 := fun e => h (.inl e)
    have h2 : c ≠ 13 := fun e => h (.inr e)
    simp [List.takeWhile_cons, h1, h2]

theorem incr_bounds (ts lp : Int) (h : ts > 0) : 0 < ts - lp % ts ∧ ts - lp % ts ≤ ts := by
  have := Int.emod_nonneg lp (by omega : ts ≠ 0)
  have := Int.emod_lt_of_pos lp h
  omega

theorem expSpec_pass2 (ts : Int) : ∀ (s out : List Nat), expSpec ts out s = out ++ expPass2 ts s (colOf out) := by
  intro s
  induction s with
  | nil => intro out; simp [expSpec, expPass2]
  | cons c r ih =>
    intro out
    by_cases hc : c = 9
    · subst hc
      by_cases ht : ts > 0
      · simp only [expSpec, expPass2, ht, ite_true]
        rw [ih, colOf_spaces]
        have := incr_bounds ts (colOf out) ht
        have e : ((colOf out + (ts - (colOf out : Int) % ts).toNat : Nat) : Int) = (colOf out : Int) + (ts - (colOf out : Int) % ts) := by
          push_cast; omega
        rw [e]; simp
      · simp only [expSpec, expPass2, ht, if_false, ite_true, ite_false, List.append_nil]
        exact ih out
    · simp only [expSpec, expPass2, hc, ite_false]
      rw [ih, colOf_char]
      by_cases h : c = 10 ∨ c = 13
      · simp [h]
      · simp [h]

theorem expSpec_len_ge (ts : Int) (s out : List Nat) : out.length ≤ (expSpec ts out s).length := by
  rw [expSpec_pass2]; simp

theorem expPass1_spec' (ts : Int) : ∀ (s out : List Nat) (found : Bool), (out.length : Int) ≤ ssizeMax →
    expPass1 ts s out.length (colOf out) found =
      if ((expSpec ts out s).length : Int) > ssizeMax then .error (.overflowError "new string is too long")
      else .ok ((expSpec ts out s).length, found || s.any (· == 9)) := by
  intro s
  induction s with
  | nil => intro out found h; simp [expPass1, expSpec]; omega
  | cons c r ih =>
    intro out found h
    by_cases hc : c = 9
    · subst hc
      by_cases ht : ts > 0
      · have hb := incr_bounds ts (colOf out) ht
        have e : ((out ++ List.replicate (ts - (colOf out : Int) % ts).toNat 32).length : Int) =
            out.length + (ts - (colOf out : Int) % ts) := by simp; omega
        by_cases ho : (out.length : Int) > ssizeMax - (ts - (colOf out : Int) % ts)
        · have hge := expSpec_len_ge ts r (out ++ List.replicate (ts - (colOf out : Int) % ts).toNat 32)
          have : ((expSpec ts out (9 :: r)).length : Int) > ssizeMax := by
            simp only [expSpec, ht, ite_true]; omega
          simp only [expPass1, ht, ite_true, ho, this]
        · have ih' := ih (out ++ List.replicate (ts - (colOf out : Int) % ts).toNat 32) true (by omega)
          rw [colOf_spaces] at ih'
          have e2 : ((colOf out + (ts - (colOf out : Int) % ts).toNat : Nat) : Int) = (colOf out : Int) + (ts - (colOf out : Int) % ts) := by
            push_cast; omega
          rw [e2] at ih'
          rw [e] at ih'
          simp only [expPass1, ht, ite_true, ho, ite_false, expSpec]
          rw [ih']; simp
      · have ih' := ih out true h
        simp only [expPass1, ht, ite_false, expSpec, ite_true, List.append_nil]
        rw [ih']; simp
    · by_cases ho : (out.length : Int) > ssizeMax - 1
      · have hge := expSpec_len_ge ts r (out ++ [c])
        have : ((expSpec ts out (c :: r)).length : Int) > ssizeMax := by
          simp only [expSpec, hc, ite_false]; simp at hge; omega
        simp only [expPass1, hc, ite_false, ho, ite_true, this]
      · have ih' := ih (out ++ [c]) found (by simp; omega)
        rw [colOf_char] at ih'
        have e : ((out ++ [c]).length : Int) = out.length + 1 := by simp
        rw [e] at ih'
        have e3 : ((if c = 10 ∨ c = 13 then 0 else colOf out + 1 : Nat) : Int) =
            if c = 10 ∨ c = 13 then 0 else (colOf out : Int) + 1 := by split <;> simp
        rw [e3] at ih'
        simp only [expPass1, hc, ite_false, ho, expSpec]
        rw [ih']
        have : (c == 9) = false := by simp [hc]
        simp [this]

theorem expPass1_spec (ts : Int) (s out : List Nat) (found : Bool) (j lp : Int) (hj : j = out.length)
    (hl : lp = colOf out) (h : (out.length : Int) ≤ ssizeMax) :
    expPass1 ts s j lp found =
      if ((expSpec ts out s).length : Int) > ssizeMax then .error (.overflowError "new string is too long")
      else .ok ((expSpec ts out s).length, found || s.any (· == 9)) := by
  subst hj hl; exact expPass1_spec' ts s out found h

theorem expSpec_noTab (ts : Int) : ∀ (s out : List Nat), s.any (· == 9) = false → expSpec ts out s = out ++ s := by
  intro s
  induction s with
  | nil => intro out _; simp [expSpec]
  | cons c r ih =>
    intro out h
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [expSpec, h.1, ite_false]
    rw [ih _ h.2]; simp

/-- `_munge_whitespace`, `Lib/textwrap.py:143-154`, for every text and every attribute: tabs expanded
from each line's start (`str.expandtabs`, Objects/unicodeobject.c:11609-11682, with its two errors),
then each of `\t\n\x0b\x0c\r ` made a space. -/
def MungeExact : Prop :=
  ∀ (c : Cfg) (s : List Nat),
    munge c s =
      if c.expandTabs then
        if c.tabsize < -2 ^ 31 ∨ c.tabsize > 2 ^ 31 - 1 then
          .error (.overflowError "Python int too large to convert to C int")
        else if ((expSpec c.tabsize [] s).length : Int) > ssizeMax then
          .error (.overflowError "new string is too long")
        else .ok (if c.replaceWs then (expSpec c.tabsize [] s).map (fun x => if x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 32 then 32 else x)
          else expSpec c.tabsize [] s)
      else .ok (if c.replaceWs then s.map (fun x => if x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 32 then 32 else x) else s)

theorem isTwWs_iff (x : Nat) : isTwWs x = true ↔ (x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 32) := by
  unfold isTwWs; simp only [Bool.or_eq_true, beq_iff_eq]
  constructor <;> intro h <;> omega

theorem transWs_eq (s : List Nat) : transWs s = s.map (fun x => if x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 32 then 32 else x) := by
  unfold transWs; congr 1; funext x
  by_cases h : x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 32
  · rw [if_pos ((isTwWs_iff x).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((isTwWs_iff x).mp h')), if_neg h]

theorem expandtabs_spec (s : List Nat) (ts : Int) :
    expandtabs s ts =
      if ts < -2 ^ 31 ∨ ts > 2 ^ 31 - 1 then .error (.overflowError "Python int too large to convert to C int")
      else if ((expSpec ts [] s).length : Int) > ssizeMax then .error (.overflowError "new string is too long")
      else .ok (expSpec ts [] s) := by
  have p1 := expPass1_spec ts s [] false 0 0 (by simp) rfl (by simp [ssizeMax])
  by_cases hr : ts < -2 ^ 31 ∨ ts > 2 ^ 31 - 1
  · rw [if_pos hr]; unfold expandtabs
    rw [show asCInt ts = .error (.overflowError "Python int too large to convert to C int") from if_pos hr]; rfl
  · rw [if_neg hr]
    have e : expandtabs s ts = (expPass1 ts s 0 0 false >>= fun r => if !r.2 then pure s else pure (expPass2 ts s 0)) := by
      unfold expandtabs; rw [show asCInt ts = .ok ts from if_neg hr]; rfl
    rw [e, p1]
    by_cases hb : ((expSpec ts [] s).length : Int) > ssizeMax
    · rw [if_pos hb, if_pos hb]; rfl
    · rw [if_neg hb, if_neg hb]
      cases hf : s.any (· == 9) with
      | false =>
        have := expSpec_noTab ts s [] hf
        simp only [List.nil_append] at this
        rw [this]; rfl
      | true =>
        have := expSpec_pass2 ts s []
        simp only [List.nil_append] at this
        rw [this]; rfl

theorem mungeExact_proven : MungeExact := by
  intro c s
  by_cases he : c.expandTabs = true
  · rw [if_pos he]
    have e : munge c s = (expandtabs s c.tabsize >>= fun t => pure (if c.replaceWs then transWs t else t)) := by
      unfold munge; rw [if_pos he]
    rw [e, expandtabs_spec]
    by_cases hr : c.tabsize < -2 ^ 31 ∨ c.tabsize > 2 ^ 31 - 1
    · rw [if_pos hr, if_pos hr]; rfl
    · rw [if_neg hr, if_neg hr]
      by_cases hb : ((expSpec c.tabsize [] s).length : Int) > ssizeMax
      · rw [if_pos hb, if_pos hb]; rfl
      · rw [if_neg hb, if_neg hb]
        cases c.replaceWs <;> simp [transWs_eq] <;> rfl
  · rw [if_neg he]
    have e : munge c s = .ok (if c.replaceWs then transWs s else s) := by
      unfold munge; rw [if_neg he]; rfl
    rw [e]
    cases c.replaceWs <;> simp [transWs_eq]

/-! ## `_fix_sentence_endings` -/

/-- The loop with the pair it looks at next. -/
def fixList : L → L
  | x :: y :: r => if y == [32] && sentEnd x then x :: [32, 32] :: fixList r else x :: fixList (y :: r)
  | l => l
termination_by l => l.length

theorem fixLoop_app : ∀ (f : Nat) (A rest : L), rest.length ≤ f → fixLoop f A.length (A ++ rest) = A ++ fixList rest := by
  intro f
  induction f with
  | zero =>
    intro A rest h
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [fixLoop, fixList]
  | succ f ih =>
    intro A rest h
    match rest, h with
    | [], _ =>
      simp only [fixLoop, List.append_nil]
      rw [if_neg (by omega)]; simp [fixList]
    | [x], _ => simp [fixLoop, fixList]
    | x :: y :: r, h =>
      have hlt : A.length + 1 < (A ++ x :: y :: r).length := by simp
      have gx : (A ++ x :: y :: r).getD A.length [] = x := by simp [List.getD_eq_getElem?_getD]
      have gy : (A ++ x :: y :: r).getD (A.length + 1) [] = y := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
      simp only [fixLoop, hlt, if_true, gx, gy]
      by_cases hc : (y == [32] && sentEnd x) = true
      · simp only [hc, if_true]
        have hset : (A ++ x :: y :: r).set (A.length + 1) [32, 32] = (A ++ [x, [32, 32]]) ++ r := by
          simp [List.set_append]
        have hl : A.length + 2 = (A ++ [x, [32, 32]]).length := by simp
        rw [hset, hl, ih _ r (by simp at h; omega)]
        rw [fixList]; simp [hc]
      · simp only [hc, Bool.false_eq_true, if_false]
        have hl : A.length + 1 = (A ++ [x]).length := by simp
        have ha : A ++ x :: y :: r = (A ++ [x]) ++ (y :: r) := by simp
        rw [hl, ha, ih _ (y :: r) (by simp at h ⊢; omega)]
        rw [show fixList (x :: y :: r) = x :: fixList (y :: r) by rw [fixList]; simp [hc]]
        simp

/-- The rule the loop applies, read off each chunk and the one before it. -/
def fixFrom : Option (List Nat) → L → L
  | _, [] => []
  | p, x :: r => (if x = [32] ∧ p.map sentEnd = some true then [32, 32] else x) :: fixFrom (some x) r

theorem fixFrom_not (p : Option (List Nat)) (h : p.map sentEnd ≠ some true) (l : L) : fixFrom p l = fixFrom none l := by
  cases l with
  | nil => rfl
  | cons x r => simp [fixFrom, h]

theorem sentEnd_space : sentEnd [32] = false := by decide

theorem fixList_eq : ∀ (n : Nat) (x : List Nat) (r : L), r.length ≤ n → fixList (x :: r) = x :: fixFrom (some x) r := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro x r hn
    cases r with
    | nil => simp [fixList, fixFrom]
    | cons y r =>
      rw [fixList]
      by_cases hc : (y == [32] && sentEnd x) = true
      · simp only [hc, ite_true]
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hx⟩ := hc
        simp only [fixFrom, hx, Option.map_some, and_self, ite_true, List.cons.injEq, true_and]
        rw [fixFrom_not (some [32]) (by simp [sentEnd_space])]
        cases r with
        | nil => simp [fixList, fixFrom]
        | cons z r' =>
          rw [ih r'.length (by simp at hn; omega) z r' (Nat.le_refl _)]
          simp [fixFrom]
      · simp only [hc, Bool.false_eq_true, ite_false]
        rw [ih r.length (by simp at hn; omega) y r (Nat.le_refl _)]
        simp only [fixFrom, List.cons.injEq, true_and]
        constructor
        · simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hc
          split
          · rename_i h; simp at h; exact absurd h.2 (hc h.1)
          · rfl
        · trivial

/-- `_fix_sentence_endings`, `Lib/textwrap.py:179-195`, for every list of chunks: a chunk becomes two
spaces exactly when it is one space and the chunk before it ends a sentence (`sentence_end_re`,
`:106-109`: a lowercase ASCII letter, `.`, `!` or `?`, and an optional quote, at the end). -/
def FixSentences : Prop :=
  ∀ ch : L, (fixSentenceEndings ch).length = ch.length ∧
    ∀ i (h : i < ch.length), (fixSentenceEndings ch)[i]? =
      some (if ch[i] = [32] ∧ 0 < i ∧ sentEnd (ch.getD (i - 1) []) = true then [32, 32] else ch[i])

theorem fixFrom_get : ∀ (l : L) (p : Option (List Nat)), (fixFrom p l).length = l.length ∧
    ∀ i (h : i < l.length), (fixFrom p l)[i]? =
      some (if l[i] = [32] ∧ (if i = 0 then p else l[i - 1]?).map sentEnd = some true then [32, 32] else l[i]) := by
  intro l
  induction l with
  | nil => intro p; simp [fixFrom]
  | cons x r ih =>
    intro p
    obtain ⟨h1, h2⟩ := ih (some x)
    refine ⟨by simp [fixFrom, h1], ?_⟩
    intro i hi
    cases i with
    | zero => simp [fixFrom]
    | succ j =>
      simp only [fixFrom, List.getElem?_cons_succ]
      rw [h2 j (by simpa using hi)]
      cases j with
      | zero => simp
      | succ k => simp

theorem fixSE_eq (ch : L) : fixSentenceEndings ch = fixFrom none ch := by
  unfold fixSentenceEndings
  have := fixLoop_app ch.length [] ch (Nat.le_refl _)
  simp only [List.length_nil, List.nil_append] at this
  rw [this]
  cases ch with
  | nil => simp [fixList, fixFrom]
  | cons x r => simp [fixList_eq r.length x r (Nat.le_refl _), fixFrom]

theorem fixSentences_proven : FixSentences := by
  intro ch
  rw [fixSE_eq]
  obtain ⟨h1, h2⟩ := fixFrom_get ch none
  refine ⟨h1, ?_⟩
  intro i hi
  rw [h2 i hi]
  congr 1
  by_cases h0 : i = 0
  · subst h0; simp
  · have : ch[i - 1]? = some (ch.getD (i - 1) []) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp
    have hp : 0 < i := by omega
    rw [if_neg h0, this]
    simp only [Option.map_some, Option.some.injEq, hp, true_and]

example : fixSentenceEndings [[102, 111, 111, 46], [32], [66, 97, 114]] = [[102, 111, 111, 46], [32, 32], [66, 97, 114]] := by
  decide +kernel

end PyLean.TextLibs.Textwrap
