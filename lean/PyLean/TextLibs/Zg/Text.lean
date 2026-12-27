import PyLean.TextLibs.Ck.Tape

/-!
The text that the steps of `Translator('/').translate` make, on texts: the four calls of `re` with their patterns, `str.replace`, and the same text
described segment by segment.
-/

namespace PyLean.TextLibs.Zg

open PyLean PyLean.JsonMod

/-! ### The calls -/

def notSl (c : Nat) : Bool := c != 47

/-- `re.escape(t)`, Lib/re/__init__.py:305-312. -/
def escC (c : Nat) : PStr := if (cs "()[]{}?*+-|^$\\.&~# \t\n\r" ++ [11, 12]).contains c then [92, c] else [c]
def escT (t : PStr) : PStr := t.flatMap escC

/-- `re.split('[/]+', t)`; `n` is more than the length. -/
def splitRuns : Nat → PStr → List PStr
  | 0, t => [t]
  | n + 1, t => match t.dropWhile notSl with
    | [] => [t.takeWhile notSl]
    | r => t.takeWhile notSl :: splitRuns n (r.dropWhile (· == 47))

/-- `handle_segment`. -/
def handleT (s : PStr) : PStr := if s = [42] then [63, 42] else s

/-- `re.sub('[^/]+', handle_segment, t)`. -/
def starT : Nat → PStr → PStr
  | 0, t => t
  | n + 1, t => match t with
    | [] => []
    | c :: u => if notSl c then handleT ((c :: u).takeWhile notSl) ++ starT n ((c :: u).dropWhile notSl) else c :: starT n u

/-- The closing bracket of `[\[].*?[\]]`: the text between, and what is left. `.` is not a newline. -/
def setEnd : PStr → Option (PStr × PStr)
  | [] => none
  | 93 :: u => some ([], u)
  | c :: u => if c = 10 then none else (setEnd u).map fun (a, r) => (c :: a, r)

/-- `re.finditer(sepText, t)`: the group `set` and the whole match. A `[` that no way matches is passed over. -/
def findT : Nat → PStr → List (Option PStr × PStr)
  | 0, _ => []
  | n + 1, t => match t with
    | [] => []
    | c :: u =>
      if c = 91 then match setEnd u with
        | some (a, r) => let w := 91 :: (a ++ [93]); (some w, w) :: findT n r
        | none => if u.contains 93 then findT n u else [(none, c :: u)]
      else (none, (c :: u).takeWhile (· != 91)) :: findT n ((c :: u).dropWhile (· != 91))

/-- `t.replace(old, new)` for an `old` that is not empty. -/
def replT (old new : PStr) : Nat → PStr → PStr
  | 0, t => t
  | n + 1, t => match t with
    | [] => []
    | c :: u => if old.isPrefixOf (c :: u) then new ++ replT old new n ((c :: u).drop old.length) else c :: replT old new n u

/-- `Translator('/').replace(match)`. -/
def pieceT (m : Option PStr × PStr) : PStr :=
  match m.1 with
  | some w => w
  | none =>
    let a := escT m.2
    let a := replT (cs "\\*\\*") (cs ".*") a.length a
    let a := replT (cs "\\*") (cs "[^/]*") a.length a
    replT (cs "\\?") (cs "[^/]") a.length a

def hasStars : PStr → Bool
  | 42 :: 42 :: _ => true
  | _ :: t => hasStars t
  | [] => false
def badSeg (s : PStr) : Bool := hasStars s && s != [42, 42]

/-- The whole text, or `none` for the `ValueError`. -/
def globT (t : PStr) : Option PStr :=
  if (splitRuns (t.length + 1) t).any badSeg then none
  else let u := starT t.length t; some (cs "(?s:" ++ (findT u.length u).flatMap pieceT ++ cs "[/]?)\\z")

/-! ### Segment by segment -/

/-- The segments of a path: `t.split('/')`. -/
def segs : PStr → List PStr
  | [] => [[]]
  | c :: t => if c = 47 then [] :: segs t else match segs t with
    | s :: l => (c :: s) :: l
    | [] => [[c]]

/-- A character: `*` is any number of characters but `/`, `?` one of them, any other one is itself. -/
def charText (c : Nat) : PStr := if c = 42 then cs "[^/]*" else if c = 63 then cs "[^/]" else escC c
/-- A segment: `*` alone needs one character at least, `**` alone is any text. -/
def segText (s : PStr) : PStr := if s = cs "*" then cs "[^/][^/]*" else if s = cs "**" then cs ".*" else s.flatMap charText
def joinSl : List PStr → PStr
  | [] => []
  | [s] => s
  | s :: l => s ++ 47 :: joinSl l

/-! ### `str.replace` on an escaped text -/

/-- Text after `\*\*` was replaced: `**` as `.*`. -/
def twoT (f : Nat → PStr) : PStr → PStr
  | 42 :: 42 :: t => cs ".*" ++ twoT f t
  | c :: t => f c ++ twoT f t
  | [] => []

theorem two_cons (f : Nat → PStr) (c : Nat) (t : PStr) (h : ¬∃ u, c = 42 ∧ t = 42 :: u) : twoT f (c :: t) = f c ++ twoT f t := by
  rw [twoT]
  intro u h1 h2; exact h ⟨u, h1, h2⟩

/-- A character is itself, and no backslash, or it follows a backslash. -/
theorem escC_or (c : Nat) : escC c = [92, c] ∨ (escC c = [c] ∧ c ≠ 92 ∧ c ≠ 42 ∧ c ≠ 63) := by
  unfold escC
  split
  · exact .inl rfl
  · rename_i h
    refine .inr ⟨rfl, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact h (by decide)
theorem escC_star : escC 42 = [92, 42] := by decide
theorem escC_q : escC 63 = [92, 63] := by decide

/-- The first character of what is made of an escaped text is not a `*` or `?`. -/
def Calm (t : PStr) : Prop := ∀ u, t ≠ 42 :: u ∧ t ≠ 63 :: u

theorem calm_esc (c : Nat) (t : PStr) : Calm (escC c ++ t) := by
  rcases escC_or c with h | ⟨h, _, h1, h2⟩ <;> rw [h] <;> intro u <;> constructor <;> intro e <;> cases e
  · exact h1 rfl
  · exact h2 rfl

theorem repl_zero (old new t : PStr) (n : Nat) (h : t = []) : replT old new n t = [] := by subst h; cases n <;> rfl
theorem repl_no (old new : PStr) (n c : Nat) (u : PStr) (h : old.isPrefixOf (c :: u) = false) : replT old new (n + 1) (c :: u) = c :: replT old new n u := by
  simp [replT, h]

theorem escT_cons (c : Nat) (t : PStr) : escT (c :: t) = escC c ++ escT t := rfl
theorem escT_calm (t : PStr) : Calm (escT t) := by
  cases t with
  | nil => intro u; constructor <;> intro e <;> cases e
  | cons c t => exact calm_esc c _

/-- `.replace('\\*\\*', '.*')` -/
theorem repl_two : ∀ (m : Nat) (t : PStr) (n : Nat), t.length ≤ m → (escT t).length ≤ n → replT [92, 42, 92, 42] (cs ".*") n (escT t) = twoT escC t
  | _, [], n, _, _ => repl_zero _ _ _ n rfl
  | 0, _ :: _, _, h, _ => by simp at h
  | m + 1, c :: t, n, hm, hn => by
    have hm' : t.length ≤ m := by simpa using hm
    by_cases hc : ∃ u, c = 42 ∧ t = 42 :: u
    · obtain ⟨u, rfl, rfl⟩ := hc
      have e : escT (42 :: 42 :: u) = 92 :: 42 :: 92 :: 42 :: escT u := by rw [escT_cons, escT_cons, escC_star]; rfl
      rw [e] at hn ⊢
      cases n with
      | zero => simp at hn
      | succ n =>
        have : replT [92, 42, 92, 42] (cs ".*") (n + 1) (92 :: 42 :: 92 :: 42 :: escT u) = cs ".*" ++ replT [92, 42, 92, 42] (cs ".*") n (escT u) := by
          simp [replT]
        rw [this, repl_two m u n (by simp at hm'; omega) (by simp at hn; omega)]
        rfl
    · rw [two_cons _ _ _ hc, escT_cons]
      rw [escT_cons, List.length_append] at hn
      rcases escC_or c with h | ⟨h, h92, _, _⟩
      · rw [h] at hn ⊢
        cases n with
        | zero => simp at hn
        | succ n => cases n with
          | zero => simp at hn; omega
          | succ n =>
            have hp : List.isPrefixOf [92, 42, 92, 42] (92 :: c :: escT t) = false := by
              rw [Bool.eq_false_iff]
              intro hp
              simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at hp
              obtain ⟨_, hc42, hp⟩ := hp
              -- the text begins with an escaped `*`
              cases t with
              | nil => simp [escT] at hp
              | cons d t =>
                rw [escT_cons] at hp
                rcases escC_or d with hd | ⟨hd, hd92, _, _⟩ <;> rw [hd] at hp <;> simp at hp
                · exact hc ⟨t, hc42.symm, by rw [← hp]⟩
                · exact hd92 hp.1.symm
            have hq : List.isPrefixOf [92, 42, 92, 42] (c :: escT t) = false := by
              rw [Bool.eq_false_iff]
              intro hp
              have hcalm := escT_calm t
              cases he : escT t with
              | nil => rw [he] at hp; simp at hp
              | cons d u =>
                rw [he] at hp hcalm
                simp at hp
                exact (hcalm u).1 (by rw [← hp.2.1])
            show replT _ _ (n + 2) (92 :: c :: escT t) = 92 :: c :: twoT escC t
            rw [repl_no _ _ _ _ _ hp, repl_no _ _ _ _ _ hq, repl_two m t n hm' (by simp at hn; omega)]
      · rw [h] at hn ⊢
        cases n with
        | zero => simp at hn
        | succ n =>
          have hp : List.isPrefixOf [92, 42, 92, 42] (c :: escT t) = false := by
            have : (92 == c) = false := by simpa using Ne.symm h92
            simp [List.isPrefixOf, this]
          show replT _ _ (n + 1) (c :: escT t) = c :: twoT escC t
          rw [repl_no _ _ _ _ _ hp, repl_two m t n hm' (by simp at hn; omega)]

/-- `f` with the text `new` for the character `x`. -/
def upd (f : Nat → PStr) (x : Nat) (new : PStr) (c : Nat) : PStr := if c = x then new else f c

/-- What a character may have become: a text without a backslash that does not begin with `*` or `?`, or what `re.escape` made. -/
def Good (f : Nat → PStr) : Prop := ∀ c, f c = escC c ∨ (f c ≠ [] ∧ 92 ∉ f c ∧ Calm (f c))

theorem calm_app {a : PStr} (h : Calm a) (hne : a ≠ []) (b : PStr) : Calm (a ++ b) := by
  obtain ⟨d, a, rfl⟩ := List.exists_cons_of_ne_nil hne
  intro u
  constructor <;> intro e <;> cases e
  · exact (h a).1 rfl
  · exact (h a).2 rfl

theorem two_calm (f : Nat → PStr) (hf : Good f) (t : PStr) : Calm (twoT f t) := by
  cases t with
  | nil => intro u; constructor <;> intro e <;> cases e
  | cons c t =>
    by_cases hc : ∃ u, c = 42 ∧ t = 42 :: u
    · obtain ⟨u, rfl, rfl⟩ := hc
      intro v; constructor <;> intro e <;> cases e
    · rw [two_cons _ _ _ hc]
      rcases hf c with h | ⟨h1, _, h3⟩
      · rw [h]; exact calm_esc c _
      · exact calm_app h3 h1 _

/-- A text without a backslash is passed over. -/
theorem repl_pass (x : Nat) (new : PStr) : ∀ (a b : PStr) (n : Nat), 92 ∉ a → replT [92, x] new (a.length + n) (a ++ b) = a ++ replT [92, x] new n b
  | [], b, n, _ => by simp
  | c :: a, b, n, h => by
    have h1 : c ≠ 92 := by rintro rfl; exact h (by simp)
    have : (c :: a).length + n = (a.length + n) + 1 := by simp; omega
    rw [this, List.cons_append, repl_no _ _ _ _ _ (by
      have : (92 == c) = false := by simpa using Ne.symm h1
      simp [List.isPrefixOf, this]), repl_pass x new a b n fun h' => h (List.mem_cons_of_mem _ h')]
    rfl

/-- `.replace('\\' + x, new)` for `x` a `*` or `?`. -/
theorem repl_one (x : Nat) (hx : x = 42 ∨ x = 63) (new : PStr) (f : Nat → PStr) (hf : Good f) (hfx : f x = escC x) :
    ∀ (m : Nat) (t : PStr) (n : Nat), t.length ≤ m → (twoT f t).length ≤ n → replT [92, x] new n (twoT f t) = twoT (upd f x new) t
  | _, [], n, _, _ => repl_zero _ _ _ n rfl
  | 0, _ :: _, _, h, _ => by simp at h
  | m + 1, c :: t, n, hm, hn => by
    have hm' : t.length ≤ m := by simpa using hm
    by_cases hc : ∃ u, c = 42 ∧ t = 42 :: u
    · obtain ⟨u, rfl, rfl⟩ := hc
      have e (f : Nat → PStr) : twoT f (42 :: 42 :: u) = cs ".*" ++ twoT f u := rfl
      rw [e] at hn ⊢
      rw [e]
      obtain ⟨k, rfl⟩ : ∃ k, n = (cs ".*").length + k := ⟨n - (cs ".*").length, by rw [List.length_append] at hn; omega⟩
      rw [repl_pass x new _ _ k (by decide), repl_one x hx new f hf hfx m u k (by simp at hm'; omega) (by rw [List.length_append] at hn; omega)]
    · rw [two_cons _ _ _ hc] at hn ⊢
      rw [two_cons _ _ _ hc]
      have hcalm := two_calm f hf t
      by_cases hcx : c = x
      · subst hcx
        have hu : upd f c new c = new := by simp [upd]
        have he : f c = [92, c] := by rw [hfx]; rcases hx with rfl | rfl <;> decide
        rw [he] at hn
        rw [hu, he]
        cases n with
        | zero => simp at hn
        | succ n =>
          have : replT [92, c] new (n + 1) (92 :: c :: twoT f t) = new ++ replT [92, c] new n (twoT f t) := by simp [replT]
          show replT [92, c] new (n + 1) (92 :: c :: twoT f t) = _
          rw [this, repl_one c hx new f hf hfx m t n hm' (by simp at hn; omega)]
      · have hu : upd f x new c = f c := by simp [upd, hcx]
        rw [hu]
        rcases hf c with h | ⟨_, h2, _⟩
        · rcases escC_or c with he | ⟨he, h92, _, _⟩
          · rw [h, he] at hn ⊢
            cases n with
            | zero => simp at hn
            | succ n => cases n with
              | zero => simp at hn
              | succ n =>
                have hp : List.isPrefixOf [92, x] (92 :: c :: twoT f t) = false := by
                  have : (x == c) = false := by simpa using Ne.symm hcx
                  simp [List.isPrefixOf, this]
                have hq : List.isPrefixOf [92, x] (c :: twoT f t) = false := by
                  rw [Bool.eq_false_iff]
                  intro hp
                  cases ht : twoT f t with
                  | nil => rw [ht] at hp; simp at hp
                  | cons d u =>
                    rw [ht] at hp hcalm
                    simp at hp
                    rcases hx with rfl | rfl
                    · exact (hcalm u).1 (by rw [← hp.2])
                    · exact (hcalm u).2 (by rw [← hp.2])
                show replT _ _ (n + 2) (92 :: c :: twoT f t) = 92 :: c :: twoT (upd f x new) t
                rw [repl_no _ _ _ _ _ hp, repl_no _ _ _ _ _ hq, repl_one x hx new f hf hfx m t n hm' (by simp at hn; omega)]
          · have h2 : 92 ∉ f c := by rw [h, he]; simp [Ne.symm h92]
            obtain ⟨k, rfl⟩ : ∃ k, n = (f c).length + k := ⟨n - (f c).length, by rw [List.length_append] at hn; omega⟩
            rw [repl_pass x new _ _ k h2, repl_one x hx new f hf hfx m t k hm' (by rw [List.length_append] at hn; omega)]
        · obtain ⟨k, rfl⟩ : ∃ k, n = (f c).length + k := ⟨n - (f c).length, by rw [List.length_append] at hn; omega⟩
          rw [repl_pass x new _ _ k h2, repl_one x hx new f hf hfx m t k hm' (by rw [List.length_append] at hn; omega)]

theorem piece_eq (t : PStr) : pieceT (none, t) = twoT charText t := by
  have g1 : Good escC := fun c => .inl rfl
  have g2 : Good (upd escC 42 (cs "[^/]*")) := by
    intro c
    unfold upd
    split
    · refine .inr ⟨by decide, by decide, fun u => ⟨?_, ?_⟩⟩ <;> intro e <;> cases e
    · exact .inl rfl
  have a1 : replT (cs "\\*\\*") (cs ".*") (escT t).length (escT t) = twoT escC t := repl_two _ t _ (Nat.le_refl _) (Nat.le_refl _)
  have a2 : replT (cs "\\*") (cs "[^/]*") (twoT escC t).length (twoT escC t) = twoT (upd escC 42 (cs "[^/]*")) t :=
    repl_one 42 (.inl rfl) _ escC g1 rfl _ t _ (Nat.le_refl _) (Nat.le_refl _)
  have a3 := repl_one 63 (.inr rfl) (cs "[^/]") _ g2 (by simp [upd]) _ t _ (Nat.le_refl _) (Nat.le_refl _)
  simp only [pieceT, a1, a2]
  refine (show _ = _ from a3).trans ?_
  congr 1
  funext c
  simp only [upd, charText]
  by_cases h1 : c = 42
  · subst h1; simp
  · simp [h1]

/-! ### Segments -/

theorem segs_ne (t : PStr) : segs t ≠ [] := by
  cases t with
  | nil => simp [segs]
  | cons c t => simp only [segs]; split
                · simp
                · split <;> simp

theorem segs_run : ∀ (w : PStr), (∀ c ∈ w, c ≠ 47) → segs w = [w] ∧ ∀ r, segs (w ++ 47 :: r) = w :: segs r
  | [], _ => ⟨rfl, fun r => by simp [segs]⟩
  | c :: w, h => by
    have hc := h c (by simp)
    obtain ⟨h1, h2⟩ := segs_run w fun d hd => h d (List.mem_cons_of_mem _ hd)
    exact ⟨by simp [segs, hc, h1], fun r => by simp [segs, hc, h2 r]⟩

theorem run_ne (t : PStr) : ∀ c ∈ t.takeWhile notSl, c ≠ 47 := by
  intro c hc
  have := List.all_takeWhile (p := notSl) (l := t)
  rw [List.all_eq_true] at this
  simpa [notSl] using this c hc

theorem drop_head (t : PStr) {a : Nat} {u : PStr} (h : t.dropWhile notSl = a :: u) : a = 47 := by
  have := List.head_dropWhile_not notSl (l := t) (by simp [h])
  simpa [h, notSl] using this

theorem segs_split (t : PStr) : segs t = match t.dropWhile notSl with
    | [] => [t.takeWhile notSl]
    | _ :: r => t.takeWhile notSl :: segs r := by
  have h := (List.takeWhile_append_dropWhile (p := notSl) (l := t)).symm
  obtain ⟨h1, h2⟩ := segs_run _ (run_ne t)
  cases hd : t.dropWhile notSl with
  | nil => rw [hd, List.append_nil] at h; conv => lhs; rw [h]
           exact h1
  | cons a u =>
    have ha := drop_head t hd; subst ha
    rw [hd] at h; conv => lhs; rw [h]
    exact h2 u

theorem segs_sl (P : PStr → Bool) (hP : P [] = false) : ∀ r : PStr, (segs (47 :: r)).any P = (segs ((47 :: r).dropWhile (· == 47))).any P := by
  intro r
  have h1 : (segs (47 :: r)).any P = (segs r).any P := by simp [segs, hP]
  have h2 : (47 :: r).dropWhile (· == 47) = r.dropWhile (· == 47) := by simp
  rw [h1, h2]
  induction r with
  | nil => rfl
  | cons c r ih =>
    by_cases hc : c = 47
    · subst hc
      have h3 : (segs (47 :: r)).any P = (segs r).any P := by simp [segs, hP]
      rw [h3]; simpa using ih (by simp [segs, hP]) (by simp)
    · simp [hc]

theorem any_runs (P : PStr → Bool) (hP : P [] = false) : ∀ (n : Nat) (t : PStr), t.length < n → (splitRuns n t).any P = (segs t).any P
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, t, h => by
    have hl := (List.dropWhile_sublist (l := t) notSl).length_le
    rw [segs_split t, splitRuns]
    cases hd : t.dropWhile notSl with
    | nil => rfl
    | cons a r =>
      have ha := drop_head t hd; subst ha
      have h2 : ((47 :: r).dropWhile (· == 47)).length ≤ r.length := by
        simpa using (List.dropWhile_sublist (l := r) (· == 47)).length_le
      rw [hd] at hl
      simp only [List.any_cons]
      rw [any_runs P hP n _ (by simp at hl h2 ⊢; omega), ← segs_sl P hP r]
      simp [segs, hP]

theorem star_segs : ∀ (n : Nat) (t : PStr), t.length ≤ n → starT n t = joinSl ((segs t).map handleT)
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, [], _ => rfl
  | n + 1, c :: u, h => by
    by_cases hc : c = 47
    · subst hc
      have h1 : starT (n + 1) (47 :: u) = 47 :: starT n u := rfl
      have h2 : segs (47 :: u) = [] :: segs u := by simp [segs]
      rw [h1, h2, star_segs n u (by simpa using h)]
      obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil (segs_ne u)
      rw [e]; rfl
    · have hn : notSl c = true := by simp [notSl, hc]
      have h1 : starT (n + 1) (c :: u) = handleT ((c :: u).takeWhile notSl) ++ starT n ((c :: u).dropWhile notSl) := by
        show (if notSl c then _ else _) = _
        rw [if_pos hn]
      have hl : ((c :: u).dropWhile notSl).length ≤ n := by
        rw [List.dropWhile_cons, hn]
        have := (List.dropWhile_sublist (l := u) notSl).length_le
        simp at h ⊢; omega
      rw [h1, segs_split (c :: u)]
      cases hd : (c :: u).dropWhile notSl with
      | nil => cases n <;> simp [starT, joinSl]
      | cons a r =>
        have ha := drop_head _ hd; subst ha
        rw [hd] at hl
        rw [star_segs n _ hl]
        have h2 : segs (47 :: r) = [] :: segs r := by simp [segs]
        rw [h2]
        obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil (segs_ne r)
        simp only [e]; rfl

theorem two_sl (b : PStr) : ∀ (n : Nat) (a : PStr), a.length ≤ n → twoT charText (a ++ 47 :: b) = twoT charText a ++ 47 :: twoT charText b
  | _, [], _ => by
    have : twoT charText (47 :: b) = charText 47 ++ twoT charText b := two_cons _ _ _ (by rintro ⟨u, h, _⟩; cases h)
    rw [List.nil_append, this]; rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, c :: a, h => by
    have h' : a.length ≤ n := by simpa using h
    by_cases hc : ∃ u, c = 42 ∧ a = 42 :: u
    · obtain ⟨u, rfl, rfl⟩ := hc
      show cs ".*" ++ twoT charText (u ++ 47 :: b) = (cs ".*" ++ twoT charText u) ++ _
      rw [two_sl b n u (by simp at h'; omega), List.append_assoc]
    · have hc' : ¬∃ u, c = 42 ∧ a ++ 47 :: b = 42 :: u := by
        rintro ⟨u, h1, h2⟩
        cases a with
        | nil => cases h2
        | cons d a => cases h2; exact hc ⟨a, h1, rfl⟩
      rw [List.cons_append, two_cons _ _ _ hc', two_cons _ _ _ hc, two_sl b n a h', List.append_assoc]

theorem two_plain : ∀ (s : PStr), hasStars s = false → twoT charText s = s.flatMap charText
  | [], _ => rfl
  | c :: s, h => by
    have hc : ¬∃ u, c = 42 ∧ s = 42 :: u := by
      rintro ⟨u, rfl, rfl⟩; cases h
    have h2 : hasStars s = false := by
      rw [hasStars] at h
      · exact h
      · intro u h1 h2; exact hc ⟨u, h1, h2⟩
    rw [two_cons _ _ _ hc, two_plain s h2]; rfl

theorem seg_two (s : PStr) (h : badSeg s = false) : twoT charText (handleT s) = segText s := by
  unfold segText handleT
  by_cases h1 : s = [42]
  · subst h1; decide
  · by_cases h2 : s = [42, 42]
    · subst h2; decide
    · have h3 : hasStars s = false := by simpa [badSeg, h2] using h
      have e1 : cs "*" = [42] := rfl
      have e2 : cs "**" = [42, 42] := rfl
      rw [if_neg h1, e1, if_neg h1, e2, if_neg h2, two_plain s h3]

theorem two_join : ∀ l : List PStr, l.any badSeg = false → twoT charText (joinSl (l.map handleT)) = joinSl (l.map segText)
  | [], _ => rfl
  | [s], h => seg_two s (by simpa using h)
  | s :: a :: l, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    have ih := two_join (a :: l) (by simp [h.2])
    show twoT charText (handleT s ++ 47 :: joinSl ((a :: l).map handleT)) = segText s ++ 47 :: joinSl ((a :: l).map segText)
    rw [two_sl _ _ _ (Nat.le_refl _), seg_two s h.1, ih]

theorem find_plain (t : PStr) (h : 91 ∉ t) : (findT t.length t).flatMap pieceT = twoT charText t := by
  cases t with
  | nil => rfl
  | cons c u =>
    have hc : c ≠ 91 := by rintro rfl; exact h (by simp)
    have h1 : (c :: u).takeWhile (· != 91) = c :: u ∧ (c :: u).dropWhile (· != 91) = [] := by
      have : ∀ v : PStr, 91 ∉ v → v.takeWhile (· != 91) = v ∧ v.dropWhile (· != 91) = [] := by
        intro v hv; induction v with
        | nil => exact ⟨rfl, rfl⟩
        | cons a v ih =>
          have ha : a ≠ 91 := by rintro rfl; exact hv (by simp)
          obtain ⟨i1, i2⟩ := ih fun h => hv (List.mem_cons_of_mem _ h)
          simp [ha, i1, i2]
      exact this _ h
    have : findT (c :: u).length (c :: u) = [(none, c :: u)] := by
      show (if c = 91 then _ else _) = _
      rw [if_neg hc, h1.1, h1.2]
      cases u <;> rfl
    rw [this, List.flatMap_singleton, piece_eq]

theorem star_mem (t : PStr) (h : 91 ∉ t) : 91 ∉ starT t.length t := by
  have key : ∀ (n : Nat) (t : PStr), 91 ∉ t → 91 ∉ starT n t := by
    intro n; induction n with
    | zero => intro t h; exact h
    | succ n ih =>
      intro t h
      cases t with
      | nil => exact h
      | cons c u =>
        show 91 ∉ if notSl c then handleT ((c :: u).takeWhile notSl) ++ starT n ((c :: u).dropWhile notSl) else c :: starT n u
        split
        · rw [List.mem_append]
          rintro (hm | hm)
          · unfold handleT at hm; split at hm
            · simp at hm
            · exact h ((List.takeWhile_sublist _).subset hm)
          · exact ih _ (fun h' => h ((List.dropWhile_sublist _).subset h')) hm
        · intro hm
          rcases List.mem_cons.1 hm with rfl | hm
          · exact h (by simp)
          · exact ih u (fun h' => h (List.mem_cons_of_mem _ h')) hm
  exact key _ t h

/-- The text, segment by segment, for a pattern without `[`. -/
theorem glob_text (t : PStr) (h : 91 ∉ t) : globT t = if (segs t).any badSeg then none
    else some (cs "(?s:" ++ joinSl ((segs t).map segText) ++ cs "[/]?)\\z") := by
  unfold globT
  rw [any_runs badSeg rfl _ t (Nat.lt_succ_self _)]
  split
  · rfl
  · rename_i hb
    simp only [find_plain _ (star_mem t h)]
    rw [star_segs _ t (Nat.le_refl _), two_join _ (by simpa using hb)]

end PyLean.TextLibs.Zg
