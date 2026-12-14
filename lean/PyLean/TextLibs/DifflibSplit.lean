import PyLean.TextLibs.DifflibHtml

/-!
`HtmlDiff._split_line` (`Lib/difflib.py:1807-1860`): the scan for the wrap point read declaratively over
the marker tokens of the text, and the whole call as a recursion on that split point, with no fuel.
-/

namespace PyLean.TextLibs.Difflib

open PyLean

/-- How the scan reads the text: `\0` and the character after it open a mark, `\1` closes it, anything
else is a visible character; a `\0` that ends the text has no mark character after it. -/
inductive Tok where
  | vis (c : Nat)
  | start (m : Nat)
  | stop
  | bad
  deriving DecidableEq

def toks : Str → List Tok
  | [] => []
  | c :: r =>
    if c = 0 then
      match r with
      | [] => [.bad]
      | m :: r' => .start m :: toks r'
    else if c = 1 then .stop :: toks r
    else .vis c :: toks r

def Tok.len : Tok → Nat
  | .start _ => 2
  | _ => 1

def Tok.isVis : Tok → Bool
  | .vis _ => true
  | _ => false

/-- Visible characters among some tokens. -/
def visCnt (ts : List Tok) : Nat := (ts.filter Tok.isVis).length

/-- Whether the first `k` tokens bring the count from `n` to `max`. -/
def reach (max : Int) (ts : List Tok) (n k : Nat) : Bool := decide (max ≤ ((n + visCnt (ts.take k) : Nat) : Int))

/-- How many tokens the scan takes, starting with `n` visible characters already counted: the fewest
whose visible characters bring the count to `max`, or all of them. -/
def takeN (max : Int) (ts : List Tok) (n : Nat) : Nat :=
  min ((List.range (ts.length + 1)).findIdx (reach max ts n)) ts.length

/-- The mark open after some tokens, `mark` being the one open before them. -/
def stepMark (mk : Option Nat) : Tok → Option Nat
  | .start m => some m
  | .stop => none
  | _ => mk

def markAfter (mark : Option Nat) (ts : List Tok) : Option Nat := ts.foldl stepMark mark

/-- The wrap point: the characters of the tokens taken and the mark open after them; reaching the
lone final `\0` is the `IndexError` of `text[i]`. -/
def scanSpecG (max : Int) (ts : List Tok) (n : Nat) (mark : Option Nat) : Py (Nat × Option Nat) :=
  let pre := ts.take (takeN max ts n)
  if Tok.bad ∈ pre then .error (.indexError "string index out of range")
  else .ok ((pre.map Tok.len).sum, markAfter mark pre)

def scanSpec (max : Int) (text : Str) : Py (Nat × Option Nat) := scanSpecG max (toks text) 0 none

/-- `_split_line(data_list, line_num, text)`, `Lib/difflib.py:1807-1860`, for every line number, text and
int or `None` wrap column (`self._wrapcolumn`):
* the scan of `Lib/difflib.py:1830-1843` takes the fewest marker tokens (`\0` with its mark character,
  `\1`, a visible character) whose visible characters reach `max`, or all; its wrap point is their length
  and the mark open after them; reaching a `\0` that ends the text is the `IndexError`;
* the call is a recursion on that split point with nothing else: a falsy line number or a text that fits
  (`size <= max` or `size - 3 * count('\0') <= max`) is appended as it is; `None` fails the `<=`;
  otherwise `(line_num, text[:i])` (with `\1` added when a mark is open) is appended and the rest
  (`'\0' + mark` in front when open) is split again with the line number `'>'`; with no progress (`i == 0`
  and no mark) the same call repeats until the recursion limit, which ends the run in `RecursionError`
  after the first entry (scope limit: the entries appended at the deeper levels are not kept);
* so the fuel of the model never runs out.
The `wrapcolumn` is an int or `None` (scope limit: the documented "column number"). -/
def SplitLineBody : Prop :=
  (∀ (max : Int) (text : Str), scanL max text 0 none = scanSpec max text) ∧
  (∀ (wc : Option Int) (ln : LN) (text : Str),
    splitTop wc ln text =
      if !ln.truthy then ([(ln, text)], .ok ())
      else
        match wc with
        | none => ([], .error (.typeError "'<=' not supported between instances of 'int' and 'NoneType'"))
        | some max =>
          if (text.length : Int) ≤ max ∨ (text.length : Int) - (text.count 0 : Int) * 3 ≤ max then ([(ln, text)], .ok ())
          else
            match scanSpec max text with
            | .error e => ([], .error e)
            | .ok (i, mark) =>
              let line1 := match mark with | some _ => text.take i ++ [1] | none => text.take i
              let line2 := match mark with | some m => 0 :: m :: text.drop i | none => text.drop i
              if i = 0 ∧ mark = none then ([(ln, line1)], .error (.named "RecursionError" "maximum recursion depth exceeded"))
              else Gen.and ([(ln, line1)], .ok ()) (splitTop wc (.str [62]) line2)) ∧
  (∀ (wc : Option Int) (ln : LN) (text : Str), (splitTop wc ln text).2 ≠ .error .modelFuel)

/-! ### The scan -/

theorem scanL_nil (max : Int) (n : Nat) (mark : Option Nat) : scanL max [] n mark = .ok (0, mark) := by
  unfold scanL; rfl

theorem scanL_stop (max : Int) (c : Nat) (r : Str) (n : Nat) (mark : Option Nat) (hn : ¬ (n : Int) < max) :
    scanL max (c :: r) n mark = .ok (0, mark) := by
  unfold scanL; simp [hn]

theorem scanL_bad (max : Int) (n : Nat) (mark : Option Nat) (hn : (n : Int) < max) :
    scanL max [0] n mark = .error (.indexError "string index out of range") := by
  unfold scanL; simp [hn]

theorem scanL_start (max : Int) (m : Nat) (r : Str) (n : Nat) (mark : Option Nat) (hn : (n : Int) < max) :
    scanL max (0 :: m :: r) n mark =
      match scanL max r n (some m) with | .error e => .error e | .ok p => .ok (p.1 + 2, p.2) := by
  conv => lhs; unfold scanL
  simp only [hn, if_true]
  rfl

theorem scanL_close (max : Int) (r : Str) (n : Nat) (mark : Option Nat) (hn : (n : Int) < max) :
    scanL max (1 :: r) n mark =
      match scanL max r n none with | .error e => .error e | .ok p => .ok (p.1 + 1, p.2) := by
  conv => lhs; unfold scanL
  simp only [hn, if_true]
  rfl

theorem scanL_vis (max : Int) (c : Nat) (r : Str) (n : Nat) (mark : Option Nat) (hn : (n : Int) < max)
    (h0 : c ≠ 0) (h1 : c ≠ 1) :
    scanL max (c :: r) n mark =
      match scanL max r (n + 1) mark with | .error e => .error e | .ok p => .ok (p.1 + 1, p.2) := by
  conv => lhs; unfold scanL
  simp only [hn, if_true, h0, h1, if_false]
  rfl

theorem toks_start (m : Nat) (r : Str) : toks (0 :: m :: r) = .start m :: toks r := by
  conv => lhs; unfold toks
  simp
theorem toks_bad : toks [0] = [.bad] := by unfold toks; simp
theorem toks_close (r : Str) : toks (1 :: r) = .stop :: toks r := by
  conv => lhs; unfold toks
  simp
theorem toks_vis (c : Nat) (r : Str) (h0 : c ≠ 0) (h1 : c ≠ 1) : toks (c :: r) = .vis c :: toks r := by
  conv => lhs; unfold toks
  simp [h0, h1]

theorem reach_zero (max : Int) (ts : List Tok) (n : Nat) : reach max ts n 0 = decide (max ≤ (n : Int)) := by
  unfold reach visCnt
  simp only [List.take_zero, List.filter_nil, List.length_nil, Nat.add_zero]
  rfl

theorem reach_succ (max : Int) (t : Tok) (ts : List Tok) (n k : Nat) :
    reach max (t :: ts) n (k + 1) = reach max ts (n + if t.isVis then 1 else 0) k := by
  unfold reach visCnt
  rw [List.take_succ_cons, List.filter_cons]
  generalize hL : (List.filter Tok.isVis (List.take k ts)).length = L
  cases t.isVis with
  | false => simp [hL]
  | true =>
    simp only [if_true, List.length_cons, hL]
    rw [show n + (L + 1) = n + 1 + L by omega]

theorem takeN_nil (max : Int) (n : Nat) : takeN max [] n = 0 := by simp [takeN]

theorem takeN_cons (max : Int) (t : Tok) (ts : List Tok) (n : Nat) :
    takeN max (t :: ts) n = if max ≤ (n : Int) then 0 else takeN max ts (n + if t.isVis then 1 else 0) + 1 := by
  unfold takeN
  rw [List.length_cons, List.range_succ_eq_map, List.findIdx_cons, reach_zero, List.findIdx_map]
  have hf : reach max (t :: ts) n ∘ Nat.succ = reach max ts (n + if t.isVis then 1 else 0) := by
    funext k; exact reach_succ max t ts n k
  rw [hf]
  by_cases h : max ≤ (n : Int)
  · simp [h]
  · simp [h] <;> omega

theorem spec_cons (max : Int) (t : Tok) (ts : List Tok) (n : Nat) (mark : Option Nat) (h : ¬ max ≤ (n : Int)) :
    scanSpecG max (t :: ts) n mark =
      if t = .bad then .error (.indexError "string index out of range")
      else match scanSpecG max ts (n + if t.isVis then 1 else 0) (stepMark mark t) with
        | .error e => .error e
        | .ok p => .ok (p.1 + t.len, p.2) := by
  unfold scanSpecG
  rw [takeN_cons, if_neg h, List.take_succ_cons]
  by_cases hb : t = .bad
  · subst hb; simp
  · rw [if_neg hb]
    by_cases hin : Tok.bad ∈ List.take (takeN max ts (n + if t.isVis then 1 else 0)) ts
    · have : Tok.bad ∈ t :: List.take (takeN max ts (n + if t.isVis then 1 else 0)) ts := List.mem_cons_of_mem _ hin
      rw [if_pos this, if_pos hin]
    · have : Tok.bad ∉ t :: List.take (takeN max ts (n + if t.isVis then 1 else 0)) ts := by
        intro hm
        rcases List.mem_cons.1 hm with e | e
        · exact hb e.symm
        · exact hin e
      rw [if_neg this, if_neg hin]
      simp only [List.map_cons, List.sum_cons, markAfter, List.foldl_cons, Nat.add_comm]

theorem spec_stop (max : Int) (ts : List Tok) (n : Nat) (mark : Option Nat) (h : max ≤ (n : Int)) :
    scanSpecG max ts n mark = .ok (0, mark) := by
  cases ts with
  | nil => simp [scanSpecG, takeN_nil, markAfter]
  | cons t ts => simp [scanSpecG, takeN_cons, h, markAfter]

theorem scanL_eq (max : Int) : ∀ (text : Str) (n : Nat) (mark : Option Nat),
    scanL max text n mark = scanSpecG max (toks text) n mark
  | [], n, mark => by rw [scanL_nil]; simp [toks, scanSpecG, takeN_nil, markAfter]
  | c :: r, n, mark => by
    by_cases hn : (n : Int) < max
    · have hn' : ¬ max ≤ (n : Int) := by omega
      by_cases h0 : c = 0
      · subst h0
        cases r with
        | nil => rw [scanL_bad _ _ _ hn, toks_bad, spec_cons _ _ _ _ _ hn']; simp
        | cons m r' =>
          rw [scanL_start _ _ _ _ _ hn, scanL_eq max r' n (some m), toks_start, spec_cons _ _ _ _ _ hn']
          simp [Tok.isVis, Tok.len, stepMark]
      · by_cases h1 : c = 1
        · subst h1
          rw [scanL_close _ _ _ _ hn, scanL_eq max r n none, toks_close, spec_cons _ _ _ _ _ hn']
          simp [Tok.isVis, Tok.len, stepMark]
        · rw [scanL_vis _ _ _ _ _ hn h0 h1, scanL_eq max r (n + 1) mark, toks_vis _ _ h0 h1, spec_cons _ _ _ _ _ hn']
          simp [Tok.isVis, Tok.len, stepMark]
    · rw [scanL_stop _ _ _ _ _ hn, spec_stop _ _ _ _ (by omega)]

/-! ### Progress, so the fuel never runs out -/

theorem ok_shift {p : Py (Nat × Option Nat)} {d i : Nat} {mk : Option Nat}
    (h : (match p with | .error e => .error e | .ok q => .ok (q.1 + d, q.2)) = (.ok (i, mk) : Py (Nat × Option Nat))) :
    ∃ q : Nat × Option Nat, p = .ok q ∧ i = q.1 + d ∧ mk = q.2 := by
  cases p with
  | error e => cases h
  | ok q =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨q, rfl, h.1.symm, h.2.symm⟩

theorem scanL_le (max : Int) : ∀ (text : Str) (n : Nat) (mark : Option Nat) (i : Nat) (mk : Option Nat),
    scanL max text n mark = .ok (i, mk) → i ≤ text.length
  | [], n, mark, i, mk, h => by
    rw [scanL_nil] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h; simp; omega
  | c :: r, n, mark, i, mk, h => by
    by_cases hn : (n : Int) < max
    · by_cases h0 : c = 0
      · subst h0
        cases r with
        | nil => rw [scanL_bad _ _ _ hn] at h; cases h
        | cons m r' =>
          rw [scanL_start _ _ _ _ _ hn] at h
          obtain ⟨q, hs, rfl, rfl⟩ := ok_shift h
          have := scanL_le max r' n (some m) q.1 q.2 hs
          simp; omega
      · by_cases h1 : c = 1
        · subst h1
          rw [scanL_close _ _ _ _ hn] at h
          obtain ⟨q, hs, rfl, rfl⟩ := ok_shift h
          have := scanL_le max r n none q.1 q.2 hs
          simp; omega
        · rw [scanL_vis _ _ _ _ _ hn h0 h1] at h
          obtain ⟨q, hs, rfl, rfl⟩ := ok_shift h
          have := scanL_le max r (n + 1) mark q.1 q.2 hs
          simp; omega
    · rw [scanL_stop _ _ _ _ _ hn] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h; simp; omega

/-- From no mark, an open mark at the end means the two characters of a `\0` pair were read. -/
theorem scanL_mark (max : Int) : ∀ (text : Str) (n : Nat) (i m : Nat),
    scanL max text n none = .ok (i, some m) → 2 ≤ i
  | [], n, i, m, h => by rw [scanL_nil] at h; simp at h
  | c :: r, n, i, m, h => by
    by_cases hn : (n : Int) < max
    · by_cases h0 : c = 0
      · subst h0
        cases r with
        | nil => rw [scanL_bad _ _ _ hn] at h; cases h
        | cons m' r' =>
          rw [scanL_start _ _ _ _ _ hn] at h
          obtain ⟨q, _, rfl, _⟩ := ok_shift h
          omega
      · by_cases h1 : c = 1
        · subst h1
          rw [scanL_close _ _ _ _ hn] at h
          obtain ⟨q, hs, rfl, hq⟩ := ok_shift h
          have := scanL_mark max r n q.1 m (by rw [hs, hq])
          omega
        · rw [scanL_vis _ _ _ _ _ hn h0 h1] at h
          obtain ⟨q, hs, rfl, hq⟩ := ok_shift h
          have := scanL_mark max r (n + 1) q.1 m (by rw [hs, hq])
          omega
    · rw [scanL_stop _ _ _ _ _ hn] at h; simp at h

/-- With `n < max` the scan reads at least one character of a non-empty text. -/
theorem scanL_pos (max : Int) (c : Nat) (r : Str) (n : Nat) (mark : Option Nat) (i : Nat) (mk : Option Nat)
    (hn : (n : Int) < max) (h : scanL max (c :: r) n mark = .ok (i, mk)) : 1 ≤ i := by
  by_cases h0 : c = 0
  · subst h0
    cases r with
    | nil => rw [scanL_bad _ _ _ hn] at h; cases h
    | cons m r' =>
      rw [scanL_start _ _ _ _ _ hn] at h
      obtain ⟨q, _, rfl, _⟩ := ok_shift h
      omega
  · by_cases h1 : c = 1
    · subst h1
      rw [scanL_close _ _ _ _ hn] at h
      obtain ⟨q, _, rfl, _⟩ := ok_shift h
      omega
    · rw [scanL_vis _ _ _ _ _ hn h0 h1] at h
      obtain ⟨q, _, rfl, _⟩ := ok_shift h
      omega

/-- Reading one `\0` pair and stopping there means the text was that pair. -/
theorem scanL_two (max : Int) (text : Str) (m : Nat) (h : scanL max text 0 none = .ok (2, some m)) (hm : 0 < max) :
    text.length = 2 ∧ text.count 0 ≥ 1 := by
  have hn : ((0 : Nat) : Int) < max := by simpa using hm
  cases text with
  | nil => rw [scanL_nil] at h; simp at h
  | cons c r =>
    by_cases h0 : c = 0
    · subst h0
      cases r with
      | nil => rw [scanL_bad _ _ _ hn] at h; cases h
      | cons m' r' =>
        rw [scanL_start _ _ _ _ _ hn] at h
        obtain ⟨q, hs, hq, _⟩ := ok_shift h
        cases r' with
        | nil => simp
        | cons x y =>
          have := scanL_pos max x y 0 (some m') q.1 q.2 hn (by rw [hs])
          omega
    · by_cases h1 : c = 1
      · subst h1
        rw [scanL_close _ _ _ _ hn] at h
        obtain ⟨q, hs, hq, hq2⟩ := ok_shift h
        have := scanL_mark max r 0 q.1 m (by rw [hs, hq2])
        omega
      · rw [scanL_vis _ _ _ _ _ hn h0 h1] at h
        obtain ⟨q, hs, hq, hq2⟩ := ok_shift h
        have := scanL_mark max r (0 + 1) q.1 m (by rw [hs, hq2])
        omega

/-- Where the call recurses, the rest is shorter than the text. -/
theorem split_progress (max : Int) (text : Str) (i : Nat) (mark : Option Nat)
    (hfit : ¬ ((text.length : Int) ≤ max ∨ (text.length : Int) - (text.count 0 : Int) * 3 ≤ max))
    (hs : scanL max text 0 none = .ok (i, mark)) (hp : ¬ (i = 0 ∧ mark = none)) :
    (match mark with | some m => 0 :: m :: text.drop i | none => text.drop i).length < text.length := by
  have hle := scanL_le max text 0 none i mark hs
  cases mark with
  | none =>
    have : i ≠ 0 := fun h => hp ⟨h, rfl⟩
    simp only [List.length_drop]; omega
  | some m =>
    have h2 := scanL_mark max text 0 i m hs
    have hmax : 0 < max := by
      apply Classical.byContradiction
      intro hc
      cases text with
      | nil => rw [scanL_nil] at hs; simp at hs
      | cons c r => rw [scanL_stop _ _ _ _ _ (by omega)] at hs; simp at hs
    by_cases hi : i = 2
    · subst hi
      obtain ⟨hl, hc⟩ := scanL_two max text m hs hmax
      exfalso; apply hfit; right; omega
    · simp only [List.length_cons, List.length_drop]; omega

/-! ### The call -/

/-- One level of `_split_line`, `k` doing the recursive call. -/
def stepS (wc : Option Int) (k : LN → Str → Gen Side) (ln : LN) (text : Str) : Gen Side :=
  if !ln.truthy then ([(ln, text)], .ok ())
  else
    match wc with
    | none => ([], .error (.typeError "'<=' not supported between instances of 'int' and 'NoneType'"))
    | some max =>
      if (text.length : Int) ≤ max ∨ (text.length : Int) - (text.count 0 : Int) * 3 ≤ max then ([(ln, text)], .ok ())
      else
        match scanL max text 0 none with
        | .error e => ([], .error e)
        | .ok (i, mark) =>
          let line1 := match mark with | some _ => text.take i ++ [1] | none => text.take i
          let line2 := match mark with | some m => 0 :: m :: text.drop i | none => text.drop i
          if i = 0 ∧ mark = none then ([(ln, line1)], .error recursionErr)
          else Gen.and ([(ln, line1)], .ok ()) (k (.str [62]) line2)

theorem splitLine_succ (wc : Option Int) (f : Nat) (ln : LN) (text : Str) :
    splitLine wc (f + 1) ln text = stepS wc (splitLine wc f) ln text := by
  rfl

theorem stepS_congr (wc : Option Int) (k1 k2 : LN → Str → Gen Side) (ln : LN) (text : Str)
    (hk : ∀ l2 : Str, l2.length < text.length → k1 (.str [62]) l2 = k2 (.str [62]) l2) :
    stepS wc k1 ln text = stepS wc k2 ln text := by
  unfold stepS
  by_cases h1 : ln.truthy = true
  · simp only [h1, Bool.not_true, Bool.false_eq_true, if_false]
    cases wc with
    | none => rfl
    | some max =>
      dsimp only
      by_cases h2 : (text.length : Int) ≤ max ∨ (text.length : Int) - (text.count 0 : Int) * 3 ≤ max
      · rw [if_pos h2, if_pos h2]
      · rw [if_neg h2, if_neg h2]
        cases hs : scanL max text 0 none with
        | error e => rfl
        | ok p =>
          obtain ⟨i, mark⟩ := p
          dsimp only
          by_cases h3 : i = 0 ∧ mark = none
          · rw [if_pos h3, if_pos h3]
          · rw [if_neg h3, if_neg h3, hk _ (split_progress max text i mark h2 hs h3)]
  · simp [h1]

theorem splitLine_fuel (wc : Option Int) : ∀ (f g : Nat) (ln : LN) (text : Str),
    text.length + 2 ≤ f → text.length + 2 ≤ g → splitLine wc f ln text = splitLine wc g ln text := by
  intro f
  induction f with
  | zero => intro g ln text hf; omega
  | succ f ih =>
    intro g ln text hf hg
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [splitLine_succ, splitLine_succ]
    exact stepS_congr wc _ _ ln text fun l2 hl => ih g' _ l2 (by omega) (by omega)

theorem splitTop_step (wc : Option Int) (ln : LN) (text : Str) :
    splitTop wc ln text = stepS wc (splitTop wc) ln text := by
  unfold splitTop
  rw [show text.length + 2 = (text.length + 1) + 1 by omega, splitLine_succ]
  exact stepS_congr wc _ _ ln text fun l2 hl => splitLine_fuel wc _ _ _ l2 (by omega) (by omega)

theorem splitTop_noFuel (wc : Option Int) : ∀ (n : Nat) (ln : LN) (text : Str), text.length ≤ n →
    (splitTop wc ln text).2 ≠ .error .modelFuel := by
  intro n
  induction n with
  | zero =>
    intro ln text hn
    have : text = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [splitTop_step]
    unfold stepS
    split
    · simp
    · split
      · simp
      · split
        · simp
        · rw [scanL_nil]; simp [recursionErr]
  | succ n ih =>
    intro ln text hn
    rw [splitTop_step]
    unfold stepS
    split
    · simp
    · split
      · simp
      · rename_i max
        split
        · simp
        · rename_i hfit
          cases hs : scanL max text 0 none with
          | error e =>
            have he : e = .indexError "string index out of range" := by
              rw [scanL_eq] at hs
              unfold scanSpecG at hs
              dsimp only at hs
              split at hs
              · cases hs; rfl
              · cases hs
            subst he
            simp
          | ok p =>
            obtain ⟨i, mark⟩ := p
            dsimp only
            split
            · simp [recursionErr]
            · rename_i hp
              have hpr := split_progress max text i mark hfit hs hp
              simp only [Gen.and]
              exact ih _ _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hpr hn))

theorem splitLineBody_proven : SplitLineBody := by
  refine ⟨fun max text => scanL_eq max text 0 none, fun wc ln text => ?_,
    fun wc ln text => splitTop_noFuel wc text.length ln text (Nat.le_refl _)⟩
  rw [splitTop_step]
  unfold stepS scanSpec recursionErr
  simp only [scanL_eq]

/-! ### Witnesses against wrong functions, each run on CPython 3.15.2 -/

/-- Plain text is cut every `max` characters, the rest under the line number `'>'` (keeping the line
number, or `n <= max`, would not). -/
theorem slW_plain : splitTop (some 3) (.int 1) [97, 98, 99, 100, 101, 102, 103] =
    ([(.int 1, [97, 98, 99]), (.str [62], [100, 101, 102]), (.str [62], [103])], .ok ()) := by decide +kernel

/-- A cut inside a mark closes it with `\1` and reopens it with `\0+` (skipping the mark character as
visible, or not placing markers, would not). -/
theorem slW_marks : splitTop (some 3) (.int 1) [0, 43, 97, 98, 99, 100, 1, 101, 102] =
    ([(.int 1, [0, 43, 97, 98, 99, 1]), (.str [62], [0, 43, 100, 1, 101, 102])], .ok ()) := by decide +kernel

/-- `\1` closes the mark, so a cut after it adds no markers (not resetting `mark` would). -/
theorem slW_close : splitTop (some 2) (.int 1) [0, 45, 97, 1, 98, 99, 100] =
    ([(.int 1, [0, 45, 97, 1, 98]), (.str [62], [99, 100])], .ok ()) := by decide +kernel

/-- Each `\0` lets the text be 3 longer (testing `size <= max` only would cut it). -/
theorem slW_nulfit : splitTop (some 3) (.int 1) [97, 98, 0, 43, 99, 100] =
    ([(.int 1, [97, 98, 0, 43, 99, 100])], .ok ()) := by decide +kernel

/-- A `\0` that ends the text, reached by the scan, is the `IndexError` of `text[i]`. -/
theorem slW_trail : splitTop (some 3) (.int 1) [97, 98, 1, 1, 1, 1, 0] =
    ([], .error (.indexError "string index out of range")) := by decide +kernel

/-- With `max <= 0` nothing is consumed and the call repeats until the recursion limit. -/
theorem slW_norep : splitTop (some 0) (.int 1) [97, 98] =
    ([(.int 1, [])], .error (.named "RecursionError" "maximum recursion depth exceeded")) := by decide +kernel

end PyLean.TextLibs.Difflib
