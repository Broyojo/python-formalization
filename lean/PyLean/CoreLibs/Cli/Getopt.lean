import PyLean.CoreLibs.Cli.Steps

/-!
`getopt.getopt(args, shortopts)` of Lib/getopt.py:49-92 without long options, as `main` of Lib/base64.py and Lib/quopri.py
calls it, and what it gives for letters without arguments.
-/

namespace PyLean.CoreLibs.Cli.Getopt

open PyLean PyLean.CoreLibs.Cli

/-- `short_has_arg`, Lib/getopt.py:220-228: `none` for an unknown letter. -/
inductive HasArg where
  | no | yes | maybe
  deriving DecidableEq

def shortHasArg (opt : Nat) : PStr → Option HasArg
  | [] => none
  | c :: rest =>
    if opt = c ∧ c ≠ 58 then
      some (match rest with
        | 58 :: 58 :: _ => .maybe
        | 58 :: _ => .yes
        | _ => .no)
    else shortHasArg opt rest

abbrev Opts := List (PStr × PStr)

/-- `do_shorts`, Lib/getopt.py:204-218. The error is the text of the `GetoptError`. -/
def doShorts (shortopts : PStr) : Opts → PStr → List PStr → Except PStr (Opts × List PStr)
  | opts, [], args => .ok (opts, args)
  | opts, opt :: optstring, args =>
    match shortHasArg opt shortopts with
    | none => .error (cs "option -" ++ [opt] ++ cs " not recognized")
    | some .no => doShorts shortopts (opts ++ [([45, opt], [])]) optstring args
    | some h =>
      if optstring = [] ∧ h ≠ .maybe then
        match args with
        | [] => .error (cs "option -" ++ [opt] ++ cs " requires argument")
        | a :: args => .ok (opts ++ [([45, opt], a)], args)
      else .ok (opts ++ [([45, opt], optstring)], args)

/-- The text before the first `=`. -/
def beforeEq : PStr → PStr
  | [] => []
  | c :: l => if c = 61 then [] else c :: beforeEq l

/-- `getopt`, Lib/getopt.py:75-92, with `longopts = []`: `do_longs` (:155-171) then always ends in `long_has_args`'s error,
:178-180. `fuel` bounds the arguments; each pass takes one. -/
def loop (shortopts : PStr) : Nat → Opts → List PStr → Except PStr (Opts × List PStr)
  | 0, opts, args => .ok (opts, args)
  | n + 1, opts, args =>
    match args with
    | [] => .ok (opts, [])
    | a :: rest =>
      if a.head? = some 45 ∧ a ≠ [45] then
        if a = [45, 45] then .ok (opts, rest)
        else if a.take 2 = [45, 45] then .error (cs "option --" ++ beforeEq (a.drop 2) ++ cs " not recognized")
        else
          match doShorts shortopts opts (a.drop 1) rest with
          | .error m => .error m
          | .ok (opts, rest) => loop shortopts n opts rest
      else .ok (opts, args)

def getopt (args : List PStr) (shortopts : PStr) : Except PStr (Opts × List PStr) := loop shortopts (args.length + 1) [] args

/-! ### Letters without arguments -/

/-- A word of options: a dash and letters of `flags`, at least one. -/
def Word (flags w : PStr) : Prop := ∃ l, w = 45 :: l ∧ l ≠ [] ∧ ∀ c ∈ l, c ∈ flags

/-- The arguments that follow the options `pre` of `args`: after a `--`, which is dropped, or from the first argument that is
`-` or does not start with a dash. -/
def Rest (args : List PStr) (pre rest : List PStr) : Prop :=
  args = pre ++ [45, 45] :: rest ∨ (args = pre ++ rest ∧ ∀ a, rest.head? = some a → a.head? ≠ some 45 ∨ a = [45])

/-- `f` is `getopt` for the letters `flags`, none of them a dash or a colon: the letters of all words before the rest, in order,
each with an empty argument; or the error of the first word that is wrong, a long option or a letter not in `flags`. -/
def GetoptIs (f : List PStr → PStr → Except PStr (Opts × List PStr)) : Prop :=
  ∀ (args : List PStr) (flags : PStr), 45 ∉ flags → 58 ∉ flags →
    (∀ pre rest, (∀ w ∈ pre, Word flags w) → Rest args pre rest →
      f args flags = .ok ((pre.flatMap (·.drop 1)).map fun c => ([45, c], []), rest)) ∧
    (∀ pre long rest, (∀ w ∈ pre, Word flags w) → args = pre ++ (45 :: 45 :: long) :: rest → long ≠ [] →
      f args flags = .error (cs "option --" ++ long.takeWhile (· ≠ 61) ++ cs " not recognized")) ∧
    (∀ pre good c bad rest, (∀ w ∈ pre, Word flags w) → args = pre ++ (45 :: (good ++ c :: bad)) :: rest →
      (∀ d ∈ good, d ∈ flags) → c ∉ flags → (good = [] → c ≠ 45) →
      f args flags = .error (cs "option -" ++ [c] ++ cs " not recognized"))

theorem hasArg_mem {c : Nat} : ∀ {flags : PStr}, 58 ∉ flags → c ∈ flags → shortHasArg c flags = some .no
  | [], _, h => by simp at h
  | d :: l, h58, h => by
    simp only [List.mem_cons, not_or] at h58 h
    unfold shortHasArg
    by_cases hc : c = d
    · rw [if_pos ⟨hc, fun h => h58.1 h.symm⟩]
      cases l with
      | nil => rfl
      | cons e l =>
        simp only [List.mem_cons, not_or] at h58
        have : e ≠ 58 := fun h => h58.2.1 h.symm
        split <;> simp_all
    · rw [if_neg (fun h => hc h.1)]
      exact hasArg_mem h58.2 (h.resolve_left hc)

theorem hasArg_not {c : Nat} : ∀ {flags : PStr}, c ∉ flags → shortHasArg c flags = none
  | [], _ => rfl
  | d :: l, h => by
    simp only [List.mem_cons, not_or] at h
    unfold shortHasArg
    rw [if_neg (fun h' => h.1 h'.1)]
    exact hasArg_not h.2

def optsOf (l : PStr) : Opts := l.map fun c => ([45, c], [])

theorem shorts_good {flags : PStr} (h58 : 58 ∉ flags) (args : List PStr) :
    ∀ (l : PStr) (opts : Opts) (tail : PStr), (∀ c ∈ l, c ∈ flags) →
      doShorts flags opts (l ++ tail) args = doShorts flags (opts ++ optsOf l) tail args
  | [], opts, tail, _ => by simp [optsOf]
  | c :: l, opts, tail, h => by
    simp only [List.cons_append, doShorts, hasArg_mem h58 (h c (by simp))]
    rw [shorts_good h58 args l _ tail fun d hd => h d (by simp [hd])]
    simp [optsOf]

theorem beforeEq_eq (l : PStr) : beforeEq l = l.takeWhile (· ≠ 61) := by
  induction l with
  | nil => rfl
  | cons c l ih => by_cases h : c = 61 <;> simp [beforeEq, h, ih]

/-- The words of `pre` are taken one by one. -/
theorem loop_pre {flags : PStr} (h45 : 45 ∉ flags) (h58 : 58 ∉ flags) (tail : List PStr) :
    ∀ (pre : List PStr) (n : Nat) (opts : Opts), (∀ w ∈ pre, Word flags w) →
      loop flags (pre.length + n) opts (pre ++ tail) = loop flags n (opts ++ optsOf (pre.flatMap (·.drop 1))) tail
  | [], n, opts, _ => by simp [optsOf]
  | w :: pre, n, opts, h => by
    obtain ⟨l, rfl, hne, hl⟩ := h w (by simp)
    obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hc : c ≠ 45 := fun hc => h45 (hc ▸ hl c (by simp))
    rw [show ((45 :: c :: l) :: pre).length + n = (pre.length + n) + 1 by simp; omega, List.cons_append]
    have hs := shorts_good h58 (pre ++ tail) (c :: l) opts [] hl
    simp only [List.append_nil] at hs
    simp only [loop, List.head?_cons, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, hs, doShorts]
    simp only [ne_eq, List.cons.injEq, reduceCtorEq, and_false, not_false_eq_true, and_self, ite_true, hc, false_and, ite_false,
      true_and]
    rw [loop_pre h45 h58 tail pre n _ fun w hw => h w (by simp [hw])]
    simp [optsOf, List.append_assoc]

theorem getopt_is : GetoptIs getopt := by
  intro args flags h45 h58
  refine ⟨fun pre rest hw hr => ?_, fun pre long rest hw ha hne => ?_, fun pre good c bad rest hw ha hg hc h0 => ?_⟩
  · rcases hr with rfl | ⟨rfl, hh⟩
    · rw [getopt, show (pre ++ [45, 45] :: rest).length + 1 = pre.length + (rest.length + 2) by simp; omega,
        loop_pre h45 h58 _ pre _ _ hw]
      simp [loop, optsOf]
    · rw [getopt, show (pre ++ rest).length + 1 = pre.length + (rest.length + 1) by simp; omega, loop_pre h45 h58 _ pre _ _ hw]
      cases rest with
      | nil => simp [loop, optsOf]
      | cons a rest =>
        have := hh a rfl
        simp only [loop]
        rw [if_neg (by rintro ⟨h1, h2⟩; exact this.elim (· h1) h2)]
        simp [optsOf]
  · subst ha
    rw [getopt, show (pre ++ (45 :: 45 :: long) :: rest).length + 1 = pre.length + (rest.length + 2) by simp; omega,
      loop_pre h45 h58 _ pre _ _ hw]
    simp [loop, hne, beforeEq_eq]
  · subst ha
    rw [getopt, show (pre ++ (45 :: (good ++ c :: bad)) :: rest).length + 1 = pre.length + (rest.length + 2) by simp; omega,
      loop_pre h45 h58 _ pre _ _ hw]
    have hs := shorts_good h58 rest good ([] ++ optsOf (pre.flatMap (·.drop 1))) (c :: bad) hg
    have hfst : ∀ x l, good ++ c :: bad = x :: l → x ≠ 45 := by
      intro x l h
      cases good with
      | nil => simp only [List.nil_append, List.cons.injEq] at h; exact h.1 ▸ h0 rfl
      | cons d g =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact fun hx => h45 (hx ▸ h.1 ▸ hg d (by simp))
    obtain ⟨x, l, hxl⟩ : ∃ x l, good ++ c :: bad = x :: l := by cases good <;> simp
    have hx := hfst x l hxl
    simp only [loop, List.head?_cons, List.take_succ_cons, List.drop_succ_cons, List.drop_zero, hs, doShorts, hasArg_not hc]
    simp [hxl, hx]

/-- The cases of `GetoptIs`. -/
def Cases (flags : PStr) (args : List PStr) : Prop :=
    (∃ pre rest, (∀ w ∈ pre, Word flags w) ∧ Rest args pre rest) ∨
    (∃ pre long rest, (∀ w ∈ pre, Word flags w) ∧ args = pre ++ (45 :: 45 :: long) :: rest ∧ long ≠ []) ∨
    (∃ pre good c bad rest, (∀ w ∈ pre, Word flags w) ∧ args = pre ++ (45 :: (good ++ c :: bad)) :: rest ∧
      (∀ d ∈ good, d ∈ flags) ∧ c ∉ flags ∧ (good = [] → c ≠ 45))

/-- Every list of arguments is in one of the cases, so `GetoptIs` leaves one function. -/
theorem getopt_cases (flags : PStr) : ∀ args : List PStr, Cases flags args
  | [] => .inl ⟨[], [], by simp, .inr ⟨rfl, by simp⟩⟩
  | a :: args => by
    have firstBad : ∀ l : PStr, (∀ c ∈ l, c ∈ flags) ∨ ∃ good c bad, l = good ++ c :: bad ∧ (∀ d ∈ good, d ∈ flags) ∧ c ∉ flags := by
      intro l
      induction l with
      | nil => exact .inl (by simp)
      | cons c l ih =>
        by_cases hc : c ∈ flags
        · rcases ih with h | ⟨g, d, b, rfl, hg, hd⟩
          · exact .inl (by simp only [List.mem_cons]; rintro x (rfl | hx) <;> first | exact hc | exact h x hx)
          · exact .inr ⟨c :: g, d, b, rfl, by simp only [List.mem_cons]; rintro x (rfl | hx) <;> first | exact hc | exact hg x hx, hd⟩
        · exact .inr ⟨[], c, l, rfl, by simp, hc⟩
    have more : ∀ w, Word flags w → a = w → Cases flags (a :: args) := fun w hw (e : a = w) => by
      subst e
      have cons {pre : List PStr} (h : ∀ w ∈ pre, Word flags w) : ∀ w ∈ a :: pre, Word flags w := by
        simp only [List.mem_cons]; rintro x (rfl | hx) <;> first | exact hw | exact h x hx
      rcases getopt_cases flags args with ⟨p, r, hp, hr⟩ | ⟨p, l, r, hp, he, hn⟩ | ⟨p, g, c, b, r, hp, he, h1, h2, h3⟩
      · refine Or.inl ⟨a :: p, r, cons hp, ?_⟩
        rcases hr with rfl | ⟨rfl, h⟩
        · exact .inl rfl
        · exact .inr ⟨rfl, h⟩
      · exact Or.inr (.inl ⟨a :: p, l, r, cons hp, by rw [he]; rfl, hn⟩)
      · exact Or.inr (.inr ⟨a :: p, g, c, b, r, cons hp, by rw [he]; rfl, h1, h2, h3⟩)
    match a, more with
    | [], _ => exact .inl ⟨[], [] :: args, by simp, .inr ⟨rfl, by simp⟩⟩
    | [d], _ =>
      refine .inl ⟨[], [d] :: args, by simp, .inr ⟨rfl, ?_⟩⟩
      simp only [List.head?_cons, Option.some.injEq, ne_eq, forall_eq', List.cons.injEq, and_true]
      exact (Decidable.em (d = 45)).symm
    | d :: e :: l, more =>
      by_cases hd : d = 45
      · subst hd
        by_cases he : e = 45
        · subst he
          cases l with
          | nil => exact .inl ⟨[], args, by simp, .inl rfl⟩
          | cons x l => exact .inr (.inl ⟨[], x :: l, args, by simp, rfl, by simp⟩)
        · rcases firstBad (e :: l) with h | ⟨g, c, b, hh, hg, hc⟩
          · exact more _ ⟨e :: l, rfl, by simp, h⟩ rfl
          · refine .inr (.inr ⟨[], g, c, b, args, by simp, by rw [hh]; rfl, hg, hc, ?_⟩)
            rintro rfl
            simp only [List.nil_append, List.cons.injEq] at hh
            exact hh.1 ▸ he
      · exact .inl ⟨[], (d :: e :: l) :: args, by simp, .inr ⟨rfl, by simp [hd]⟩⟩

theorem getopt_unique {f : List PStr → PStr → Except PStr (Opts × List PStr)} (h : GetoptIs f) (args : List PStr) (flags : PStr)
    (h45 : 45 ∉ flags) (h58 : 58 ∉ flags) : f args flags = getopt args flags := by
  obtain ⟨a1, a2, a3⟩ := h args flags h45 h58
  obtain ⟨b1, b2, b3⟩ := getopt_is args flags h45 h58
  rcases getopt_cases flags args with ⟨p, r, hp, hr⟩ | ⟨p, l, r, hp, he, hn⟩ | ⟨p, g, c, b, r, hp, he, h1, h2, h3⟩
  · rw [a1 p r hp hr, b1 p r hp hr]
  · rw [a2 p l r hp he hn, b2 p l r hp he hn]
  · rw [a3 p g c b r hp he h1 h2 h3, b3 p g c b r hp he h1 h2 h3]

end PyLean.CoreLibs.Cli.Getopt
