import PyLean.CoreLibs.TraceMod.Source

/-! Lib/trace.py: every case of the laws of Source.lean comes up, and wrong functions. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.TraceMod
open PyLean.CoreLibs.PstatsMod

section
variable {ω : Type} (W : Files ω)
theorem source_all (name : Txt) (w : ω) : ∃ r v, ReadSource W name w r v := by
  rcases h : W.source name w with ⟨e | f, v⟩
  · exact ⟨_, _, .noOpen e v h⟩
  · rcases h2 : W.close f (W.read f v).2 with ⟨_ | e, z⟩
    · exact ⟨_, _, .read f v _ _ z h rfl h2⟩
    · exact ⟨_, _, .noClose f v _ _ e z h rfl h2⟩
theorem mark_all (lnotab : Lines) (hit : Dict Int Int) (n : Int) (t : Txt) : ∃ m, IsMark lnotab hit n t m := by
  by_cases h : n ∈ hit.keys
  · obtain ⟨c, hc⟩ := get_mem _ _ h; exact ⟨.ran c, hc⟩
  · by_cases h2 : some n ∈ lnotab.keys ∧ ¬∃ a b, t = a ++ pragma ++ b
    · exact ⟨.missed, h, h2⟩
    · refine ⟨.other, h, ?_⟩
      by_cases h3 : some n ∈ lnotab.keys
      · exact .inr (Classical.byContradiction fun h4 => h2 ⟨h3, h4⟩)
      · exact .inl h3
theorem marks_from (lnotab : Lines) (hit : Dict Int Int) (source : List Txt) (n : Int) : ∃ l : List (Txt × Mark), l.map (·.1) = source ∧ ∀ i (h : i < l.length), IsMark lnotab hit ((i : Int) + n) l[i].1 l[i].2 := by
  induction source generalizing n with
  | nil => exact ⟨[], rfl, fun i h => by simp at h⟩
  | cons t s ih =>
    obtain ⟨m, hm⟩ := mark_all lnotab hit n t
    obtain ⟨l, h1, h2⟩ := ih (n + 1)
    refine ⟨(t, m) :: l, by simp [h1], fun i h => ?_⟩
    cases i with
    | zero => simpa using hm
    | succ i => have := h2 i (by simpa using h); simp only [List.getElem_cons_succ, Int.natCast_add, Int.natCast_one]; rw [Int.add_assoc, Int.add_comm 1 n]; exact this
theorem body_all (f : Nat) (l : List (Txt × Mark)) (w : ω) : ∃ r v, Body W f l w r v := by
  have : (∀ p ∈ l, ¬p.2.long) ∨ ∃ a p b, l = a ++ p :: b ∧ (∀ p ∈ a, ¬p.2.long) ∧ p.2.long := by
    induction l with
    | nil => exact .inl (by simp)
    | cons p l ih =>
      by_cases h : p.2.long
      · exact .inr ⟨[], p, l, rfl, by simp, h⟩
      · rcases ih with ih | ⟨a, q, b, rfl, h1, h2⟩
        · exact .inl fun q hq => by rcases List.mem_cons.1 hq with rfl | hq
                                    · exact h
                                    · exact ih q hq
        · exact .inr ⟨p :: a, q, b, rfl, fun q hq => by rcases List.mem_cons.1 hq with rfl | hq
                                                        · exact h
                                                        · exact h1 q hq, h2⟩
  rcases this with h | ⟨a, p, b, h, h1, h2⟩
  · obtain ⟨_ | e, v, hs⟩ := steps_all ω ((rows l).map (W.write f)) w
    · exact ⟨_, _, .all v h hs⟩
    · exact ⟨_, _, .raised l [] e v (by simp) h hs⟩
  · obtain ⟨_ | e, v, hs⟩ := steps_all ω ((rows a).map (W.write f)) w
    · exact ⟨_, _, .long a p b v h h1 h2 hs⟩
    · exact ⟨_, _, .raised a (p :: b) e v h h1 hs⟩
end
/-- The law has one solution. -/
theorem file_one {f : FileFn} (h : FileLaw @f) {ω : Type} (W : Files ω) (p s l t enc w) : f W p s l t enc w = writeFile W p s l t enc w := by
  obtain ⟨h1, h2⟩ := h ω W p s l t enc w
  obtain ⟨g1, g2⟩ := file_law ω W p s l t enc w
  rcases ho : W.create p enc w with ⟨e | k, v⟩
  · obtain ⟨h3, h4⟩ := h1 _ _ ho; obtain ⟨g3, g4⟩ := g1 _ _ ho
    cases hi : W.isOS e with
    | false => rw [h3 hi, g3 hi]
    | true =>
      obtain ⟨h5, h6⟩ := h4 hi; obtain ⟨g5, g6⟩ := g4 hi
      rcases hs : W.str e v with ⟨x | q, u⟩
      · rw [h5 _ _ hs, g5 _ _ hs]
      · obtain ⟨x, z, hx⟩ := steps_all ω [W.stderr (tx "trace: Could not open " ++ W.repr p ++ tx " for writing: " ++ q ++ tx " - skipping"), W.stderr [10]] u
        rw [h6 _ _ hs _ _ hx, g6 _ _ hs _ _ hx]
  · obtain ⟨m, m1, m2⟩ := marks_from l t s 1
    obtain ⟨r, u, hb⟩ := body_all W k m v
    obtain ⟨h3, h4⟩ := h2 _ _ ho m m1 m2 r u hb
    obtain ⟨g3, g4⟩ := g2 _ _ ho m m1 m2 r u hb
    rcases hc : W.close k u with ⟨_ | e, z⟩
    · rw [h4 _ hc, g4 _ hc]
    · rw [h3 _ _ hc, g3 _ _ hc]
theorem exec_one {f : ExecFn} (h : ExecLaw @f) {ω : Type} (W : Files ω) (n w) : f W n w = executable W n w := by
  obtain ⟨r, v, hr⟩ := source_all W n w
  obtain ⟨h1, h2, h3⟩ := h ω W n w r v hr
  obtain ⟨g1, g2, g3⟩ := exec_law ω W n w r v hr
  rcases r with e | ⟨prog, enc⟩
  · cases hi : W.isOS e with
    | false => rw [h1 _ rfl hi, g1 _ rfl hi]
    | true =>
      obtain ⟨h5, h6⟩ := h2 _ rfl hi; obtain ⟨g5, g6⟩ := g2 _ rfl hi
      rcases hs : W.str e v with ⟨x | q, u⟩
      · rw [h5 _ _ hs, g5 _ _ hs]
      · obtain ⟨x, z, hx⟩ := steps_all ω [W.stderr (tx "Not printing coverage data for " ++ W.repr n ++ tx ": " ++ q), W.stderr [10]] u
        rw [h6 _ _ hs _ _ hx, g6 _ _ hs _ _ hx]
  · obtain ⟨h5, h6⟩ := h3 _ _ rfl; obtain ⟨g5, g6⟩ := g3 _ _ rfl
    rcases hc : W.compile prog n v with ⟨e | ⟨ls, cs⟩, u⟩
    · rw [h5 _ _ hc, g5 _ _ hc]
    · obtain ⟨h7, h8⟩ := h6 _ _ _ hc; obtain ⟨g7, g8⟩ := g6 _ _ _ hc
      rcases hs : findStrings W n (some enc) u with ⟨e | d, z⟩
      · rw [h7 _ _ hs, g7 _ _ hs]
      · rw [h8 _ _ hs, g8 _ _ hs]

/-! ### Wrong functions -/

/-- A log. The file "a" opens, "b" gives an OSError (10), "c" another exception (12). Its tokens are `l`; its code has the lines 1, 2, 3. `write` raises for "!". -/
def FW (l : List Tok) (x : Option Exc := none) : Files (List Nat) where
  opens n e w := (if n = [97] then .ok 1 else if n = [98] then .error (.ext 10) else .error (.ext 12), w ++ [100, (e.getD [0]).length])
  source n w := (if n = [97] then .ok 1 else if n = [98] then .error (.ext 10) else .error (.ext 12), w ++ [101])
  create n _ w := (if n = [97] then .ok 1 else if n = [98] then .error (.ext 10) else .error (.ext 12), w ++ [102])
  tokens _ w := ((l, x), w ++ [103])
  read _ w := (.ok [], w ++ [104])
  encoding _ := [1, 2, 3]
  write _ t w := (if t = [33] then some (.ext 12) else none, w ++ t)
  close _ w := (none, w ++ [105])
  compile _ _ w := (.ok ([some 1, some 2, some 3], []), w ++ [106])
  isOS e := e = .ext 10
  str _ w := (.ok [83], w)
  repr t := t
  stderr t w := (none, w ++ t)
def toks : List Tok := [⟨3, 1, 2⟩, ⟨4, 2, 2⟩, ⟨3, 3, 3⟩, ⟨5, 4, 4⟩, ⟨3, 4, 4⟩]
section
variable {ω : Type} (W : Files ω)
/-- Every string; only the first line of one; not the first token; not closed after an exception -/
def wSt1 (n : Txt) (e : Option Txt) (w : ω) : R (Dict Int Int) × ω := findStrings { W with tokens := fun f w => (((W.tokens f w).1.1.flatMap fun t => [⟨5, 0, 0⟩, t], (W.tokens f w).1.2), (W.tokens f w).2) } n e w
def wSt2 (n : Txt) (e : Option Txt) (w : ω) : R (Dict Int Int) × ω := findStrings { W with tokens := fun f w => (((W.tokens f w).1.1.map fun t => { t with last := t.first }, (W.tokens f w).1.2), (W.tokens f w).2) } n e w
def wSt3 (n : Txt) (e : Option Txt) (w : ω) : R (Dict Int Int) × ω := findStrings { W with tokens := fun f w => ((⟨0, 0, 0⟩ :: (W.tokens f w).1.1, (W.tokens f w).1.2), (W.tokens f w).2) } n e w
def wSt4 (n : Txt) (e : Option Txt) (w : ω) : R (Dict Int Int) × ω := match W.opens n e w with | (.ok f, v) => (match W.tokens f v with | ((_, some x), u) => (.error x, u) | _ => findStrings W n e w) | _ => findStrings W n e w
/-- The strings not taken out; every exception told and skipped; an OSError goes out; the encoding not handed on -/
def wEx1 (n : Txt) (w : ω) : R Lines × ω := executable { W with tokens := fun f w => (([], (W.tokens f w).1.2), (W.tokens f w).2) } n w
def wEx2 (n : Txt) (w : ω) : R Lines × ω := executable { W with isOS := fun _ => true } n w
def wEx3 (n : Txt) (w : ω) : R Lines × ω := executable { W with isOS := fun _ => false } n w
def wEx4 (n : Txt) (w : ω) : R Lines × ω := executable { W with opens := fun n _ w => W.opens n none w } n w
/-- The pragma not looked for; lines counted from 0; the tabs left; a file that cannot be opened is an exception; the numbers of the answer exchanged; not closed after an exception -/
def wWf1 (p : Txt) (s : List Txt) (l : Lines) (h : Dict Int Int) (e : Option Txt) (w : ω) : R (Int × Int) × ω := writeFile W p (s.map fun t => if contains pragma t then [] else t) l h e w
def wWf2 (p : Txt) (s : List Txt) (l : Lines) (h : Dict Int Int) (e : Option Txt) (w : ω) : R (Int × Int) × ω := writeFile W p s (l.map fun q => (q.1.map (· + 1), q.2)) (h.map fun q => (q.1 + 1, q.2)) e w
def wWf3 (p : Txt) (s : List Txt) (l : Lines) (h : Dict Int Int) (e : Option Txt) (w : ω) : R (Int × Int) × ω := writeFile W p (s.map fun t => t.map fun c => if c = 9 then 32 else c) l h e w
def wWf4 (p : Txt) (s : List Txt) (l : Lines) (h : Dict Int Int) (e : Option Txt) (w : ω) : R (Int × Int) × ω := writeFile { W with isOS := fun _ => false } p s l h e w
def wWf5 (p : Txt) (s : List Txt) (l : Lines) (h : Dict Int Int) (e : Option Txt) (w : ω) : R (Int × Int) × ω := ((writeFile W p s l h e w).1.map fun q => (q.2, q.1), (writeFile W p s l h e w).2)
def wWf6 (p : Txt) (s : List Txt) (l : Lines) (h : Dict Int Int) (e : Option Txt) (w : ω) : R (Int × Int) × ω := match W.create p e w with | (.ok f, v) => (match writeLines W f l h s 1 0 0 v with | (.error x, u) => (.error x, u) | _ => writeFile W p s l h e w) | _ => writeFile W p s l h e w
end
def okD (r : R (Dict Int Int)) : Dict Int Int := match r with | .ok d => d | .error _ => []
theorem strings_mem {f : StringsFn} (h : StringsLaw @f) (l : List Tok) (i : Int) (d d' : Dict Int Int) (h1 : (f (FW l) [97] none []).1 = .ok d) (h2 : (findStrings (FW l) [97] none []).1 = .ok d') : i ∈ d.keys ↔ i ∈ d'.keys :=
  (((strings_one h (FW l) [97] none []).2.2 d d' h1 h2).1 i)
theorem wSt1_no : ¬StringsLaw @wSt1 := fun h => absurd (strings_mem h toks 3 _ _ rfl rfl) (by decide +kernel)
theorem wSt2_no : ¬StringsLaw @wSt2 := fun h => absurd (strings_mem h toks 2 _ _ rfl rfl) (by decide +kernel)
theorem wSt3_no : ¬StringsLaw @wSt3 := fun h => absurd (strings_mem h toks 1 _ _ rfl rfl) (by decide +kernel)
theorem wSt4_no : ¬StringsLaw @wSt4 := fun h => absurd (strings_one h (FW toks (some (.ext 1))) [97] none []).1 (by decide +kernel)
theorem exec_val (l : List Tok) : (executable (FW l) [97] []).1 = .ok (once ((stringLines 5 l []).keys.map some) [some 1, some 2, some 3]) := by
  show Except.ok (findLines [some 1, some 2, some 3] [] _) = _
  rw [find_law]; simp [allLines, below]
theorem wEx1_no : ¬ExecLaw @wEx1 := fun h => by
  have h1 : (executable (FW []) [97] []).1 = (executable (FW toks) [97] []).1 := congrArg Prod.fst (exec_one h (FW toks) [97] [])
  rw [exec_val, exec_val] at h1
  exact absurd h1 (by decide +kernel)
theorem wEx2_no : ¬ExecLaw @wEx2 := fun h => absurd (exec_one h (FW toks) [99] []) (by decide +kernel)
theorem wEx3_no : ¬ExecLaw @wEx3 := fun h => absurd (exec_one h (FW toks) [98] []) (by decide +kernel)
theorem wEx4_no : ¬ExecLaw @wEx4 := fun h => absurd (congrArg Prod.snd (exec_one h (FW toks) [97] [])) (by decide +kernel)
theorem wWf1_no : ¬FileLaw @wWf1 := fun h => absurd (file_one h (FW toks) [97] [pragma] [(some 1, 1)] [] none []) (by decide +kernel)
theorem wWf2_no : ¬FileLaw @wWf2 := fun h => absurd (file_one h (FW toks) [97] [[120]] [(some 1, 1)] [] none []) (by decide +kernel)
theorem wWf3_no : ¬FileLaw @wWf3 := fun h => absurd (file_one h (FW toks) [97] [[120, 9]] [] [] none []) (by decide +kernel)
theorem wWf4_no : ¬FileLaw @wWf4 := fun h => absurd (file_one h (FW toks) [98] [[120]] [] [] none []) (by decide +kernel)
theorem wWf5_no : ¬FileLaw @wWf5 := fun h => absurd (file_one h (FW toks) [97] [[120]] [(some 1, 1)] [] none []) (by decide +kernel)
theorem wWf6_no : ¬FileLaw @wWf6 := fun h => absurd (file_one h (FW toks) [97] [[33]] [] [] none []) (by decide +kernel)
end PyLean.CoreLibs.TraceMod
