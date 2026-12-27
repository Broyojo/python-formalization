import PyLean.CoreLibs.EmailMod.LawWorld
import PyLean.CoreLibs.EmailMod.Feed

/-!
A text may be fed in any pieces: the lines that `BufferedSubFile` puts on its list for the parser are the lines of the whole text, wherever it is cut. The world: `_partial` is a `StringIO(newline='')` with its text and its place, `_lines` is a list, and what `readlines()` gives is a list object of its own, which `pop()` changes.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX bind_run pure_run raise_run cs)

/-- The lines of a text, each with its end: `\r\n`, `\n` or `\r`; what comes after the last end is a line without one. -/
def linesOf : T → List T
  | [] => []
  | 10 :: r => [10] :: linesOf r
  | 13 :: 10 :: r => [13, 10] :: linesOf r
  | 13 :: r => [13] :: linesOf r
  | c :: r => match linesOf r with
    | [] => [[c]]
    | l :: ls => (c :: l) :: ls
theorem linesOf_other {c : Nat} (r : T) (h1 : c ≠ 10) (h2 : c ≠ 13) : linesOf (c :: r) = match linesOf r with | [] => [[c]] | l :: ls => (c :: l) :: ls := by
  rw [linesOf]
  · exact fun h => h1 h
  · intro r' h _; exact h2 h
  · exact fun h => h2 h
theorem linesOf_cr {r : T} (h : ∀ r', r ≠ 10 :: r') : linesOf (13 :: r) = [13] :: linesOf r := by
  cases r with
  | nil => rfl
  | cons c r => rw [linesOf]; intro r' h'; exact h r' h'
theorem linesOf_flat (q : T) : (linesOf q).flatten = q := by
  induction q using linesOf.induct with
  | case1 => rfl
  | case2 r ih => simp [linesOf, ih]
  | case3 r ih => simp [linesOf, ih]
  | case4 r h ih => rw [linesOf_cr (fun r' => h r')]; simp [ih]
  | case5 c r h1 h2 h3 hr ih => rw [linesOf_other r (fun h => h1 h) (fun h => h3 h), hr]; rw [hr] at ih; simp at ih; simp [← ih]
  | case6 c r h1 h2 h3 l ls hr ih => rw [linesOf_other r (fun h => h1 h) (fun h => h3 h), hr]; rw [hr] at ih; simpa using ih
theorem linesOf_nil {q : T} (h : linesOf q = []) : q = [] := by have := linesOf_flat q; rw [h] at this; exact this.symm
theorem linesOf_one {q l : T} (h : linesOf q = [l]) : l = q := by have := linesOf_flat q; rw [h] at this; simpa using this
/-- Only the last line can still change. -/
theorem linesOf_last (q : T) : ∀ (i : List T) (l : T), linesOf q = i ++ [l] → ∀ e, linesOf (q ++ e) = i ++ linesOf (l ++ e) := by
  induction q using linesOf.induct with
  | case1 => intro i l h; simp [linesOf] at h
  | case2 r ih =>
    intro i l h e
    cases i with
    | nil => rw [linesOf_one h]; rfl
    | cons a i => simp [linesOf] at h; obtain ⟨rfl, h⟩ := h; simp [linesOf, ih i l h e]
  | case3 r ih =>
    intro i l h e
    cases i with
    | nil => rw [linesOf_one h]; rfl
    | cons a i => simp [linesOf] at h; obtain ⟨rfl, h⟩ := h; simp [linesOf, ih i l h e]
  | case4 r hr ih =>
    intro i l h e
    cases i with
    | nil => rw [linesOf_one h]; rfl
    | cons a i =>
      rw [linesOf_cr (fun r' => hr r')] at h; simp at h; obtain ⟨rfl, h⟩ := h
      cases r with
      | nil => simp [linesOf] at h
      | cons c r =>
        rw [List.cons_append, linesOf_cr (by intro r' h'; simp at h'; exact hr r (by rw [h'.1])), ih i l h e]; rfl
  | case5 c r h1 h2 h3 hr ih =>
    intro i l h e
    rw [linesOf_other r (fun h => h1 h) (fun h => h3 h), hr] at h
    have := linesOf_nil hr; subst this
    cases i with
    | nil => simp at h; subst h; rfl
    | cons a i => simp at h
  | case6 c r h1 h2 h3 a ls hr ih =>
    intro i l h e
    have h' := h
    rw [linesOf_other r (fun h => h1 h) (fun h => h3 h), hr] at h
    cases i with
    | nil => rw [linesOf_one h']; rfl
    | cons b i =>
      simp at h; obtain ⟨rfl, h⟩ := h
      have := ih (a :: i) l (by rw [hr, h]; rfl) e
      rw [List.cons_append, linesOf_other _ (fun h => h1 h) (fun h => h3 h), this]; rfl
/-- A line that ends with `\n` is ended. -/
theorem linesOf_ended (l : T) : linesOf l = [l] → l.getLast? = some 10 → ∀ e, linesOf (l ++ e) = l :: linesOf e := by
  induction l using linesOf.induct with
  | case1 => intro _ h; simp at h
  | case2 r ih => intro h _ e; simp [linesOf] at h; rw [linesOf_nil h.2]; simp [linesOf]
  | case3 r ih => intro h _ e; simp [linesOf] at h; rw [linesOf_nil h.2]; simp [linesOf]
  | case4 r hr ih => intro h h2 e; rw [linesOf_cr (fun r' => hr r')] at h; simp at h; rw [linesOf_nil h.2] at h2; simp at h2
  | case5 c r h1 h2 h3 hr ih => intro h h4 e; rw [linesOf_nil hr] at h4; simp at h4; exact absurd h4 h1
  | case6 c r h1 h2 h3 a ls hr ih =>
    intro h h4 e
    rw [linesOf_other r (fun h => h1 h) (fun h => h3 h), hr] at h
    simp at h; obtain ⟨rfl, rfl⟩ := h
    have hne : a ≠ [] := by intro h0; subst h0; simp [linesOf] at hr
    rw [List.getLast?_cons_of_ne_nil hne] at h4
    rw [List.cons_append, linesOf_other _ (fun h => h1 h) (fun h => h3 h), ih hr h4 e]

/-- What a piece `d` adds to the lines after what was left, and what is left then -/
def cut (left d : T) : List T × T :=
  if (d.contains 10 || d.contains 13) = false then ([], left ++ d) else
  let l := linesOf (left ++ d)
  if (l.getLast?.getD []).getLast? = some 10 then (l, []) else (l.dropLast, l.getLast?.getD [])
theorem cut_lines (left d e : T) : linesOf (left ++ d ++ e) = (cut left d).1 ++ linesOf ((cut left d).2 ++ e) := by
  unfold cut
  split
  · rfl
  · rename_i hd
    dsimp only
    have hne : linesOf (left ++ d) ≠ [] := by intro h; have := linesOf_nil h; simp at this; rw [this.2] at hd; simp at hd
    obtain ⟨i, l, hl⟩ : ∃ i l, linesOf (left ++ d) = i ++ [l] := ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
    have h1 := linesOf_last _ i l hl
    rw [hl]
    have h2 := h1 []; rw [List.append_nil, List.append_nil, hl] at h2
    have h3 : linesOf l = [l] := (List.append_cancel_left h2).symm
    split
    · rename_i h4; simp at h4; rw [h1 e, linesOf_ended l h3 h4 e]; simp
    · rw [h1 e]; simp
def cuts (left : T) : List T → List (List T) × T
  | [] => ([], left)
  | d :: r => let c := cut left d; let k := cuts c.2 r; (c.1 :: k.1, k.2)
theorem cuts_lines : ∀ (ds : List T) (left : T), linesOf (left ++ ds.flatten) = (cuts left ds).1.flatten ++ linesOf (cuts left ds).2
  | [], left => by simp [cuts]
  | d :: r, left => by
    have := cuts_lines r (cut left d).2
    simp only [cuts, List.flatten_cons, List.append_assoc]
    rw [← this, ← cut_lines, List.append_assoc]

/-! ### The bodies -/

structure Sub where
  pos : Nat
  part : T
  /-- The list of the last `readlines()` -/
  got : List T
  lines : List T
  closed : Bool
def subOut : Out' Sub where
  attr n _ s := if n = "_closed" then .bool s.closed else .obj n
  setattr n _ v s := match n, v with | "_closed", .bool b => { s with closed := b } | _, _ => s
  call n a s := match n, a with
    | "_.write(_)", [_, .str d] => (.ok .none, { s with part := s.part.take s.pos ++ d ++ s.part.drop (s.pos + d.length), pos := s.pos + d.length })
    | "_.seek(_)", [_, .int i] => (.ok .none, { s with pos := i.toNat })
    | "_.truncate()", _ => (.ok .none, { s with part := s.part.take s.pos })
    | "_.readlines()", _ => (.ok (.obj "parts"), { s with got := linesOf (s.part.drop s.pos), pos := s.part.length })
    | "_[_]", _ => (match s.got.getLast? with | some l => .ok (.str l) | none => .error (.exc "IndexError" []), s)
    | "_.pop()", _ => (match s.got.getLast? with | some l => .ok (.str l) | none => .error (.exc "IndexError" []), { s with got := s.got.dropLast })
    | "_.endswith(_)", [.str a, .str [c]] => (.ok (.bool (a.getLast? == some c)), s)
    | "_.pushlines(_)", _ => (.ok .none, { s with lines := s.lines ++ s.got })
    | "_.extend(_)", _ => (.ok .none, { s with lines := s.lines ++ s.got })
    | _, _ => (.ok .none, s)
  num _ _ _ := 0
  test n a _ := match n, a with | "_ in _", [.str [c], .str t] => t.contains c | _, _ => false
  same _ _ := false
  isExc _ _ := false
  view _ _ := none
abbrev SW : World (Store Sub) Val := subOut.W

section
variable (s : Sub) (b : List (List Val)) (o : Val)
theorem u_attr {n : String} (h : n ≠ "_closed") (u : Store Sub) : SW.attr n o u = (.ok (.obj n), u) := by show (_, _) = _; simp [subOut, h]
theorem u_write (d : T) : SW.call "_.write(_)" [o, .str d] ⟨s, b⟩ = (.ok .none, ⟨{ s with part := s.part.take s.pos ++ d ++ s.part.drop (s.pos + d.length), pos := s.pos + d.length }, b⟩) := by rw [call_eq _ (by decide)]; simp [subOut]
theorem u_seek : SW.call "_.seek(_)" [o, SW.int 0] ⟨s, b⟩ = (.ok .none, ⟨{ s with pos := 0 }, b⟩) := by rw [call_eq _ (by decide)]; simp [subOut, Out'.W]
theorem u_trunc : SW.call "_.truncate()" [o] ⟨s, b⟩ = (.ok .none, ⟨{ s with part := s.part.take s.pos }, b⟩) := by rw [call_eq _ (by decide)]; simp [subOut]
theorem u_read : SW.call "_.readlines()" [o] ⟨s, b⟩ = (.ok (.obj "parts"), ⟨{ s with got := linesOf (s.part.drop s.pos), pos := s.part.length }, b⟩) := by rw [call_eq _ (by decide)]; simp [subOut]
theorem u_last {l : T} (h : s.got.getLast? = some l) (i : Val) : SW.call "_[_]" [o, i] ⟨s, b⟩ = (.ok (.str l), ⟨s, b⟩) := by rw [call_eq _ (by decide)]; simp [subOut, h]
theorem u_pop {l : T} (h : s.got.getLast? = some l) : SW.call "_.pop()" [o] ⟨s, b⟩ = (.ok (.str l), ⟨{ s with got := s.got.dropLast }, b⟩) := by rw [call_eq _ (by decide)]; simp [subOut, h]
theorem u_ends (a : T) : SW.call "_.endswith(_)" [.str a, SW.s "\n"] ⟨s, b⟩ = (.ok (.bool (a.getLast? == some 10)), ⟨s, b⟩) := by rw [call_eq _ (by decide)]; rfl
theorem u_push : SW.call "_.pushlines(_)" [o, .obj "parts"] ⟨s, b⟩ = (.ok .none, ⟨{ s with lines := s.lines ++ s.got }, b⟩) := by rw [call_eq _ (by decide)]; simp [subOut]
theorem u_nl (t : T) (u : Store Sub) : SW.test "_ in _" [SW.s "\n", .str t] u = (.ok (t.contains 10), u) := rfl
theorem u_cr (t : T) (u : Store Sub) : SW.test "_ in _" [SW.s "\r", .str t] u = (.ok (t.contains 13), u) := rfl

/-- `push` puts the lines of `cut` on the list, and keeps the rest. -/
theorem push_computes (self : Val) (d : T) (hp : s.pos = s.part.length) :
    ∃ g, subPush SW (self, .str d) ⟨s, b⟩ = (.ok (), ⟨{ s with part := (cut s.part d).2, pos := (cut s.part d).2.length, lines := s.lines ++ (cut s.part d).1, got := g }, b⟩) := by
  rcases s with ⟨pos, part, got, lines, closed⟩
  simp only at hp; subst hp
  unfold subPush do_
  dsimp only
  have hin : ∀ u, orB (isIn SW (SW.s "\n") (.str d)) (isIn SW (SW.s "\r") (.str d)) u = (.ok (d.contains 10 || d.contains 13), u) := by
    intro u; unfold orB isIn; rw [bind_run, u_nl]; dsimp only
    cases d.contains 10
    · simp only [Bool.false_eq_true, ite_false, u_cr, Bool.false_or]
    · rfl
  have ht : part.take part.length ++ d ++ part.drop (part.length + d.length) = part ++ d := by simp
  simp only [bind_run, u_attr _ (show "_partial" ≠ "_closed" by decide), u_write, pure_run, hin, ht]
  unfold cut
  by_cases hd : (d.contains 10 || d.contains 13) = false
  · rw [if_pos hd, if_pos hd]; exact ⟨got, by simp [pure_run]⟩
  · rw [if_neg hd, if_neg hd]
    have hne : linesOf (part ++ d) ≠ [] := by intro h; have := linesOf_nil h; simp at this; rw [this.2] at hd; simp at hd
    obtain ⟨l, hl⟩ : ∃ l, (linesOf (part ++ d)).getLast? = some l := ⟨_, List.getLast?_eq_some_getLast hne⟩
    simp only [bind_run, u_attr _ (show "_partial" ≠ "_closed" by decide), u_seek, u_read, u_trunc, pure_run, idx, asks, List.drop_zero, List.take_zero]
    rw [u_last _ _ _ (by simpa using hl)]; dsimp only
    rw [u_ends]; dsimp only
    rw [show SW.truth (.bool (l.getLast? == some 10)) = pure (l.getLast? == some 10) from rfl, pure_run]; dsimp only
    rw [hl]; dsimp only [Option.getD]
    by_cases h : l.getLast? = some 10
    · rw [if_neg (by simp [h]), if_pos h]
      simp only [bind_run, pure_run, u_push]
      exact ⟨linesOf (part ++ d), by simp⟩
    · rw [if_pos (by simp [h]), if_neg h]
      simp only [bind_run, u_attr _ (show "_partial" ≠ "_closed" by decide)]
      rw [u_pop _ _ _ (by simpa using hl)]; dsimp only
      simp only [bind_run, pure_run, u_push, u_write]
      exact ⟨(linesOf (part ++ d)).dropLast, by simp⟩
theorem close_computes (self : Val) : ∃ g, subClose SW self ⟨s, b⟩ = (.ok (), ⟨{ pos := 0, part := [], got := g, lines := s.lines ++ linesOf s.part, closed := true }, b⟩) := by
  rcases s with ⟨pos, part, got, lines, closed⟩
  unfold subClose do_
  simp only [bind_run, u_attr _ (show "_partial" ≠ "_closed" by decide), u_seek, u_read, u_push, u_trunc, pure_run, List.drop_zero, List.take_zero]
  exact ⟨linesOf part, rfl⟩
/-- `pushlines` itself is the step that the world has for it. -/
theorem pushLines_computes (self x : Val) : pushLines SW (self, x) ⟨s, b⟩ = (.ok (), ⟨{ s with lines := s.lines ++ s.got }, b⟩) := by
  unfold pushLines do_; dsimp only
  rw [bind_run, u_attr _ (by decide)]; dsimp only
  rw [bind_run, show SW.call "_.extend(_)" [Val.obj "_lines", x] ⟨s, b⟩ = (.ok .none, ⟨{ s with lines := s.lines ++ s.got }, b⟩) from by rw [call_eq _ (by decide)]; simp [subOut]]
  rfl
end

/-- A reader changes the list of lines. -/
def reader (g : List T → List T) : LM Sub Unit := fun u => (.ok (), { u with s := { u.s with lines := g u.s.lines } })
theorem reader_run (g : List T → List T) (u : Store Sub) : reader g u = (.ok (), { u with s := { u.s with lines := g u.s.lines } }) := rfl
/-- Pieces fed one after the other; before each one a reader does anything to the list of lines. -/
def feedAll (self : Val) : List ((List T → List T) × T) → LM Sub Unit
  | [] => subClose SW self
  | (g, d) :: r => do
    reader g
    subPush SW (self, .str d)
    feedAll self r
/-- The list after readers `g` and added lines `a` in turn -/
def listed : List (List T → List T) → List (List T) → List T → List T
  | g :: gs, a :: ps, l => listed gs ps (g l ++ a)
  | _, _, l => l
/-- Feeding in pieces: for every way to cut a text and every reader between the pieces there are lines that each piece adds and lines that `close` adds, which depend only on the pieces, not on the reader or on what was on the list; all of them together, in order, are the lines of the whole text. Nothing is left at the end. -/
def PiecesGiveTheLines : Prop := ∀ (self : Val) (ds : List T), ∃ (added : List (List T)) (last : List T), added.length = ds.length ∧ added.flatten ++ last = linesOf ds.flatten ∧
  ∀ (gs : List (List T → List T)) (got l : List T) (closed : Bool), gs.length = ds.length →
    ∃ got', feedAll self (gs.zip ds) ⟨⟨0, [], got, l, closed⟩, []⟩ = (.ok (), ⟨⟨0, [], got', listed gs added l ++ last, true⟩, []⟩)
theorem piecesGiveTheLines_proven : PiecesGiveTheLines := by
  intro self ds
  refine ⟨(cuts [] ds).1, linesOf (cuts [] ds).2, ?_, by rw [← cuts_lines]; rfl, ?_⟩
  · generalize ([] : T) = p; induction ds generalizing p with
    | nil => rfl
    | cons d r ih => simp [cuts, ih]
  · intro gs got l closed hl
    suffices ∀ (ds : List T) (gs : List (List T → List T)) (p : T) (got l : List T) (closed : Bool), gs.length = ds.length → ∃ got', feedAll self (gs.zip ds) ⟨⟨p.length, p, got, l, closed⟩, []⟩ = (.ok (), ⟨⟨0, [], got', listed gs (cuts p ds).1 l ++ linesOf (cuts p ds).2, true⟩, []⟩) from this ds gs [] got l closed hl
    intro ds; induction ds with
    | nil =>
      intro gs p got l closed h
      cases gs with
      | nil => exact close_computes _ _ _
      | cons => simp at h
    | cons d r ih =>
      intro gs p got l closed h
      cases gs with
      | nil => simp at h
      | cons g gs =>
        simp only [List.zip_cons_cons, feedAll, bind_run, reader_run]
        obtain ⟨x, hx⟩ := push_computes ⟨p.length, p, got, g l, closed⟩ [] self d rfl
        rw [hx]
        exact ih gs (cut p d).2 x (g l ++ (cut p d).1) closed (by simpa using h)
/-- `linesOf` loses nothing. -/
theorem lines_whole (t : T) : (linesOf t).flatten = t := linesOf_flat t
end PyLean.CoreLibs.EmailMod
