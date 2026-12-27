import PyLean.CoreLibs.EmailMod.LawWorld
import PyLean.CoreLibs.EmailMod.Gen
import Std.Data.String.ToNat

/-!
`_make_boundary` gives a text that is no boundary line of the message, and its search ends. The world: texts are joined; `re.escape(b)`, and what is joined to it, is kept as an object, so that the pattern `^--`, escaped b, `(--)?\r?$`, compiled with `re.MULTILINE`, is known by its b; its `search` finds something exactly if a line of the text is `--b` or `--b--`, with or without a `\r` after it.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX bind_run pure_run raise_run cs)

/-- The pieces between the `\n` of a text -/
def between : T → List T
  | [] => [[]]
  | c :: r => if c = 10 then [] :: between r else match between r with | l :: ls => (c :: l) :: ls | [] => [[c]]
/-- The four lines that the parser takes for a boundary line of b -/
def boundaryLines (b : T) : List T := [cs "--" ++ b, cs "--" ++ b ++ cs "--", cs "--" ++ b ++ cs "\r", cs "--" ++ b ++ cs "--\r"]
def hit (b text : T) : Bool := (between text).any fun l => (boundaryLines b).contains l
def boundOut (token : T) : Out' Unit where
  attr n _ _ := .obj n
  setattr _ _ _ s := s
  call n a s := match n, a with
    | "_ % _", _ => (.ok (.str token), s)
    | "_ + _", [.str a, .str b] => (.ok (.str (a ++ b)), s)
    | "_ + _", [.str a, .clo "escaped" [.str b]] => (.ok (if a = cs "^--" then .clo "--" [.str b] else .none), s)
    | "_ + _", [.clo "--" [.str b], .str e] => (.ok (if e = cs "(--)?\r?$" then .clo "pattern" [.str b] else .none), s)
    | "re.escape(_)", [.str b] => (.ok (.clo "escaped" [.str b]), s)
    | "_._compile_re(_, _)", [_, .clo "pattern" [.str b], .obj f] => (.ok (if f = "re.MULTILINE" then .clo "re" [.str b] else .none), s)
    | "_.search(_)", [.clo "re" [.str b], .str t] => (.ok (.bool (hit b t)), s)
    | _, _ => (.ok .none, s)
  num _ _ _ := 0
  test _ _ _ := false
  same _ _ := false
  isExc _ _ := false
  view _ _ := none
/-- The first candidate, and those with `.0`, `.1`, … after it -/
def firstBound (token : T) : T := cs "===============" ++ token ++ cs "=="
def candidate (token : T) : Nat → T
  | 0 => firstBound token
  | i + 1 => firstBound token ++ cs "." ++ cs (toString i)

section
variable (tk : T) (u : Store Unit)
abbrev BW (tk : T) : World (Store Unit) Val := (boundOut tk).W
theorem b_call {n : String} (h : n ≠ "iter(_)") (a : List Val) : (BW tk).call n a u = (((boundOut tk).call n a ()).1, u) := by
  rcases u with ⟨s, b⟩; rw [call_eq _ h]
theorem b_add (a b : T) : add (BW tk) (.str a) (.str b) u = (.ok (.str (a ++ b)), u) := by unfold add; rw [b_call _ _ (by decide)]; rfl
theorem b_rand (a : List Val) : (BW tk).call "random.randrange(_)" a u = (.ok .none, u) := by rw [b_call _ _ (by decide)]; simp [boundOut]
theorem b_fmt (a : List Val) : (BW tk).call "_ % _" a u = (.ok (.str tk), u) := by rw [b_call _ _ (by decide)]; simp [boundOut]
theorem b_esc (b : T) : (BW tk).call "re.escape(_)" [.str b] u = (.ok (.clo "escaped" [.str b]), u) := by rw [b_call _ _ (by decide)]; simp [boundOut]
theorem b_from (b : T) : add (BW tk) (.str (cs "^--")) (.clo "escaped" [.str b]) u = (.ok (.clo "--" [.str b]), u) := by unfold add; rw [b_call _ _ (by decide)]; simp [boundOut]
theorem b_to (b : T) : add (BW tk) (.clo "--" [.str b]) (.str (cs "(--)?\r?$")) u = (.ok (.clo "pattern" [.str b]), u) := by unfold add; rw [b_call _ _ (by decide)]; simp [boundOut]
theorem b_comp (o : Val) (b : T) : (BW tk).call "_._compile_re(_, _)" [o, .clo "pattern" [.str b], .obj "re.MULTILINE"] u = (.ok (.clo "re" [.str b]), u) := by rw [b_call _ _ (by decide)]; simp [boundOut]
theorem b_search (b t : T) : (BW tk).call "_.search(_)" [.clo "re" [.str b], .str t] u = (.ok (.bool (hit b t)), u) := by rw [b_call _ _ (by decide)]; simp [boundOut]
theorem b_s (x : String) : (BW tk).s x = .str (cs x) := rfl
theorem b_glob (x : String) : (BW tk).glob x = .obj x := rfl
theorem b_truth (x : Bool) : (BW tk).truth (.bool x) u = (.ok x, u) := rfl
end
/-- The first candidate from the i-th on that is no boundary line, within n passes -/
def search (tk text : T) : Nat → Nat → Option T
  | 0, _ => none
  | n + 1, i => if hit (candidate tk i) text = true then search tk text n (i + 1) else some (candidate tk i)
theorem search_some {tk text b : T} : ∀ {n i : Nat}, search tk text n i = some b → hit b text = false ∧ ∃ k, b = candidate tk (i + k) ∧ ∀ j < k, hit (candidate tk (i + j)) text = true
  | 0, _, h => by simp [search] at h
  | n + 1, i, h => by
    unfold search at h
    by_cases hc : hit (candidate tk i) text = true
    · rw [if_pos hc] at h
      obtain ⟨h1, k, h2, h3⟩ := search_some h
      refine ⟨h1, k + 1, by rw [h2]; congr 1; omega, fun j hj => ?_⟩
      cases j with
      | zero => exact hc
      | succ j => have := h3 j (by omega); rwa [show i + 1 + j = i + (j + 1) from by omega] at this
    · rw [if_neg hc] at h; simp at h; subst h; exact ⟨by simpa using hc, 0, rfl, by simp⟩
theorem search_none {tk text : T} : ∀ {n i : Nat}, search tk text n i = none → ∀ j < n, hit (candidate tk (i + j)) text = true
  | 0, _, _ => by simp
  | n + 1, i, h => by
    unfold search at h
    by_cases hc : hit (candidate tk i) text = true
    · rw [if_pos hc] at h
      intro j hj
      cases j with
      | zero => exact hc
      | succ j => have := search_none h j (by omega); rwa [show i + 1 + j = i + (j + 1) from by omega] at this
    · rw [if_neg hc] at h; simp at h
theorem cs_inj {a b : String} (h : cs a = cs b) : a = b := by
  unfold cs at h
  have := List.map_inj_right (f := Char.toNat) (fun x y h => Char.toNat_inj.1 h) |>.1 h
  exact String.toList_inj.1 this
theorem candidate_inj {tk : T} {i j : Nat} (h : candidate tk i = candidate tk j) : i = j := by
  cases i <;> cases j
  · rfl
  · simp [candidate, cs] at h
  · simp [candidate, cs] at h
  · unfold candidate at h; rw [List.append_cancel_left_eq] at h
    have := Nat.repr_injective (cs_inj h); omega
/-- All texts of which a line of the message is a boundary line -/
def taken (text : T) : List T := (between text).flatMap fun l => [l.drop 2, (l.drop 2).dropLast.dropLast, (l.drop 2).dropLast, (l.drop 2).dropLast.dropLast.dropLast]
theorem hit_taken {b text : T} (h : hit b text = true) : b ∈ taken text := by
  unfold hit at h; rw [List.any_eq_true] at h; obtain ⟨l, h1, h2⟩ := h
  unfold taken; rw [List.mem_flatMap]; refine ⟨l, h1, ?_⟩
  simp only [boundaryLines, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h2
  have d2 : ∀ x : T, (cs "--" ++ x).drop 2 = x := fun _ => rfl
  have e1 : ∀ x : T, (x ++ cs "\r").dropLast = x := fun x => by rw [show cs "\r" = [13] from rfl]; simp
  have e2 : ∀ x : T, (x ++ cs "--").dropLast.dropLast = x := fun x => by rw [show cs "--" = [45] ++ [45] from rfl, ← List.append_assoc]; simp only [List.dropLast_concat]
  have e3 : ∀ x : T, (x ++ cs "--\r").dropLast.dropLast.dropLast = x := fun x => by rw [show cs "--\r" = [45] ++ [45] ++ [13] from rfl, ← List.append_assoc, ← List.append_assoc]; simp only [List.dropLast_concat]
  rcases h2 with rfl | rfl | rfl | rfl <;> simp only [List.append_assoc, d2, e1, e2, e3, List.mem_cons, true_or, or_true]
theorem search_ends (tk text : T) {n : Nat} (hn : (taken text).length < n) : ∃ b, search tk text n 0 = some b := by
  cases h : search tk text n 0 with
  | some b => exact ⟨b, rfl⟩
  | none =>
    have h1 := search_none h
    have h2 : ((List.range n).map (candidate tk)).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.1 List.nodup_range).imp fun h e => h (candidate_inj e)
    have := h2.length_le_of_subset (l₂ := taken text) (by
      intro b hb; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
      exact hit_taken (by simpa using h1 j (List.mem_range.1 hj)))
    simp at this; omega
theorem boundary_computes (tk text : T) (cls : Val) (n : Nat) (u : Store Unit) :
    makeBoundary (BW tk) n (cls, some (.str text)) u = (match search tk text n 0 with | some b => .ok (.str b) | none => .error (.exc "out of fuel" []), u) := by
  unfold makeBoundary
  simp only [bind_run, b_rand, b_fmt, b_s, b_add, b_glob]
  rw [if_neg (show ¬(BW tk).isNone ((some (Val.str text)).getD (BW tk).none) = true from by simp [Out'.W, Val.isNone])]
  generalize hG : (fun x : Val × Nat => _) = G
  have hG' : ∀ (i : Nat) u, G (.str (candidate tk i), i) u = (.ok (if hit (candidate tk i) text = true then .inl (.str (candidate tk (i + 1)), i + 1) else .inr (.str (candidate tk i))), u) := by
    intro i u; rw [← hG]
    simp only [bind_run, b_esc, b_from, b_to, b_comp, b_search, asks, b_truth, Option.getD]
    cases hit (candidate tk i) text
    · rfl
    · simp only [Bool.true_eq_false, ite_false, ite_true, bind_run, b_add, pure_run]; rfl
  suffices ∀ (n i : Nat), whileX (BW tk) G n (.str (candidate tk i), i) u = (match search tk text n i with | some b => .ok (.str b) | none => .error (.exc "out of fuel" []), u) from this n 0
  intro n; induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i; unfold whileX search; rw [bind_run, hG']; dsimp only
    split
    · rename_i h; simp only [h, ite_true]; exact ih (i + 1)
    · rename_i h; simp only [h]; rfl
/-- For every message and token: with more passes than four times the lines of the message, `_make_boundary` gives a text; no line of the message is a boundary line of it; and it is the first such one of the token between `=` signs, and then that with `.0`, `.1` and so on after it. -/
def BoundaryIsNoLine : Prop := ∀ (token text : T) (cls : Val) (n : Nat) (u : Store Unit), (taken text).length < n →
  ∃ k, makeBoundary (BW token) n (cls, some (.str text)) u = (.ok (.str (candidate token k)), u) ∧
    (∀ l ∈ between text, l ∉ boundaryLines (candidate token k)) ∧ ∀ j < k, ∃ l ∈ between text, l ∈ boundaryLines (candidate token j)
theorem boundaryIsNoLine_proven : BoundaryIsNoLine := by
  intro tk text cls n u hn
  obtain ⟨b, hb⟩ := search_ends tk text hn
  obtain ⟨h1, k, h2, h3⟩ := search_some hb
  rw [Nat.zero_add] at h2; subst h2
  refine ⟨k, by rw [boundary_computes, hb], ?_, fun j hj => ?_⟩
  · intro l hl h; have : hit (candidate tk k) text = true := List.any_eq_true.2 ⟨l, hl, by simpa using h⟩
    rw [h1] at this; simp at this
  · have := h3 j hj; rw [Nat.zero_add] at this
    obtain ⟨l, h4, h5⟩ := List.any_eq_true.1 this; exact ⟨l, h4, by simpa using h5⟩
end PyLean.CoreLibs.EmailMod
