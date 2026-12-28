import PyLean.CoreLibs.PstatsMod.Wrong

/-! Lib/pstats.py: wrong versions of the reports, each refused by the law of its function. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.PstatsMod
open PyLean.Binary64

/-- A stream that keeps everything -/
def W0 : Stream (List Txt) := fun t l => (none, l ++ [t])
/-- One that refuses the second write -/
def W1 : Stream (List Txt) := fun t l => if l.length = 1 then (some 7, l) else (none, l ++ [t])
theorem small {o : Obj} (h : (listed o).length < 100) : Small o := fun l hl => by rw [inOrder_fun hl (listed_law o)]; exact Nat.lt_trans h (by decide)

section
variable {σ : Type} (W : Stream σ)
/-- The title of a sampled profile is the ordinary one. -/
def wTi1 : P σ Unit := do pr W [tx "   ncalls  tottime  percall  cumtime  percall"] [32]; pr W [tx "filename:lineno(function)"]
/-- Two lines -/
def wTi2 : P σ Unit := do pr W [tx (if (← self).sampled then " nsamples  tottime persample cumtime persample" else "   ncalls  tottime  percall  cumtime  percall")]; pr W [tx "filename:lineno(function)"]
/-- Nothing -/
def wTi3 : P σ Unit := wrs W []
/-- The primitive calls are left out. -/
def wLi1 (f : Func) : P σ Unit := do match (← self).stats.get f with | some e => (fun s => let r := printLine W f ({ s.1 with stats := [(f, { e with cc := e.nc })] }, s.2); (r.1, s.1, r.2.2)) | none => printLine W f
/-- The time with the callees is divided by all calls. -/
def wLi2 (f : Func) : P σ Unit := do
  let e ← entryOf f
  let c := if e.nc ≠ e.cc then dec e.nc ++ [47] ++ dec e.cc else dec e.nc
  pr W [rjust 9 c] [32]; pr W [f8 e.tt] [32]
  (if e.nc = 0 then pr W [spaces 8] [32] else pr W [f8 (.f (e.tt.div e.nc))] [32])
  pr W [f8 e.ct] [32]
  (if e.nc = 0 then pr W [spaces 8] [32] else pr W [f8 (.f (e.ct.div e.nc))] [32])
  pr W [stdString f]
/-- A function that is missing is passed over. -/
def wLi3 (f : Func) : P σ Unit := do if ((← self).stats.get f).isSome then printLine W f else pure ()
/-- Without the 2 more -/
def wPl1 (X : Outside) (s : List Sel) : P σ (Nat × List Func) := do let r ← getPrintList W X s; pure (r.1 - 2, r.2)
/-- The restrictions from right to left -/
def wPl2 (X : Outside) (s : List Sel) : P σ (Nat × List Func) := getPrintList W X s.reverse
/-- The message for an empty list too -/
def wPl3 (X : Outside) (s : List Sel) : P σ (Nat × List Func) := do let r ← getPrintList W X s; if r.2.isEmpty then pr W [orderText (← self)]; pure r else pure r
/-- The width is always the longest name of the object. -/
def wPl4 (X : Outside) (s : List Sel) : P σ (Nat × List Func) := do let r ← getPrintList W X s; if r.2.isEmpty then pure r else pure ((← self).maxNameLen + 2, r.2)
/-- One empty line more -/
def wPs1 (X : Outside) (s : List Sel) : P σ Unit := do printStats W X s; pr W []
/-- The primitive calls are never named. -/
def wPs2 (X : Outside) (s : List Sel) : P σ Unit := fun u => let r := printStats W X s ({ u.1 with primCalls := u.1.totalCalls }, u.2); (r.1, u.1, r.2.2)
/-- An exception of the stream is dropped. -/
def wPs3 (X : Outside) (s : List Sel) : P σ Unit := fun u => (.ok (), (printStats W X s u).2)
/-- The top-level functions are left out. -/
def wPs4 (X : Outside) (s : List Sel) : P σ Unit := fun u => let r := printStats W X s ({ u.1 with topLevel := [] }, u.2); (r.1, u.1, r.2.2)
def wSu1 (n : Nat) : P σ Unit := pr W [spaces n ++ tx "    ncalls  tottime  cumtime"]
def wSu2 (n : Nat) : P σ Unit := printCallSubheading W 0
def wSu3 (n : Nat) : P σ Unit := do printCallSubheading W n; pr W []
/-- The columns are always named. -/
def wHe1 (n : Nat) (t : Txt) : P σ Unit := do pr W [ljust n (tx "Function ") ++ t]; printCallSubheading W n
/-- Only the first function is looked at. -/
def wHe2 (n : Nat) (t : Txt) : P σ Unit := do pr W [ljust n (tx "Function ") ++ t]; if newStyle ((← self).stats.take 1) then printCallSubheading W n else pure ()
/-- Not padded -/
def wHe3 (n : Nat) (t : Txt) : P σ Unit := printCallHeading W 0 t
/-- Without callers nothing at all -/
def wCl1 (n : Nat) (f : Func) (d : Callers) (a : Txt) : P σ Unit := if d.isEmpty then pure () else printCallLine W n f d a
/-- The other arrow -/
def wCl2 (n : Nat) (f : Func) (d : Callers) (a : Txt) : P σ Unit := printCallLine W n f d (tx "->")
/-- In the order of the dict -/
def wCl3 (n : Nat) (f : Func) (d : Callers) (a : Txt) : P σ Unit := do pr W [ljust n (stdString f) ++ a] [32]; if d.isEmpty then pr W [] else callRows W n d true d.keys
/-- No row is moved under the first. -/
def wCl4 (n : Nat) (f : Func) (d : Callers) (a : Txt) : P σ Unit := do pr W [ljust n (stdString f) ++ a] [32]; if d.isEmpty then pr W [] else each (sortedKeys d) (callRow W n d true)
/-- The callees in place of the callers -/
def wPr1 (X : Outside) (s : List Sel) : P σ Unit := printCallees W X s
/-- No heading -/
def wPr2 (X : Outside) (s : List Sel) : P σ Unit := do
  let r ← getPrintList W X s
  if r.2.isEmpty then return ()
  each r.2 fun f => do let e ← entryOf f; printCallLine W r.1 f e.callers (tx "<-")
  pr W []; pr W []
/-- The restrictions are not used. -/
def wPr3 (X : Outside) (s : List Sel) : P σ Unit := printCallers W X []
/-- The callers in place of the callees -/
def wPe1 (X : Outside) (s : List Sel) : P σ Unit := printCallers W X s
/-- The callees are not kept. -/
def wPe2 (X : Outside) (s : List Sel) : P σ Unit := fun u => let r := printCallees W X s u; (r.1, u.1, r.2.2)
/-- They are worked out before the message. -/
def wPe3 (X : Outside) (s : List Sel) : P σ Unit := do setSelf (calcCallees (← self)); printCallees W X s
end

def o3 : Obj := { stats := [(fa, en 3 1 []), (fc, ⟨5, 6, .i 3, .i 6, []⟩)], maxNameLen := 90, totalCalls := 9, primCalls := 8, topLevel := [fa] }
theorem wTi1_no : ¬TitleLaw @wTi1 := fun h => absurd (title_one h W0 { sampled := true } []) (by decide +kernel)
theorem wTi2_no : ¬TitleLaw @wTi2 := fun h => absurd (title_one h W0 {} []) (by decide +kernel)
theorem wTi3_no : ¬TitleLaw @wTi3 := fun h => absurd (title_one h W0 {} []) (by decide +kernel)
theorem wLi1_no : ¬LineLaw @wLi1 := fun h => absurd (line_one h W0 o3 fc []) (by decide +kernel)
theorem wLi2_no : ¬LineLaw @wLi2 := fun h => absurd (line_one h W0 o3 fc []) (by decide +kernel)
theorem wLi3_no : ¬LineLaw @wLi3 := fun h => absurd (line_one h W0 o3 fb []) (by decide +kernel)
theorem wPl1_no : ¬PrintListLaw @wPl1 := fun h => absurd (printList_one h W0 X0 [] o3 [] (small (by decide))) (by decide +kernel)
theorem wPl2_no : ¬PrintListLaw @wPl2 := fun h => absurd (printList_one h W0 X0 [.int false 1, .text (stdString fc)] o3 [] (small (by decide))) (by decide +kernel)
theorem wPl3_no : ¬PrintListLaw @wPl3 := fun h => absurd (printList_one h W0 X0 [.int false 0] o3 [] (small (by decide))) (by decide +kernel)
theorem wPl4_no : ¬PrintListLaw @wPl4 := fun h => absurd (printList_one h W0 X0 [.int false 1] o3 [] (small (by decide))) (by decide +kernel)
theorem wPs1_no : ¬PrintStatsLaw @wPs1 := fun h => absurd (printStats_one h W0 X0 [] o3 [] (small (by decide))) (by decide +kernel)
theorem wPs2_no : ¬PrintStatsLaw @wPs2 := fun h => absurd (printStats_one h W0 X0 [] o3 [] (small (by decide))) (by decide +kernel)
theorem wPs3_no : ¬PrintStatsLaw @wPs3 := fun h => absurd (printStats_one h W1 X0 [] o3 [] (small (by decide))) (by decide +kernel)
theorem wPs4_no : ¬PrintStatsLaw @wPs4 := fun h => absurd (printStats_one h W0 X0 [] o3 [] (small (by decide))) (by decide +kernel)
theorem wSu1_no : ¬SubLaw @wSu1 := fun h => absurd (sub_one h W0 { sampled := true } 3 []) (by decide +kernel)
theorem wSu2_no : ¬SubLaw @wSu2 := fun h => absurd (sub_one h W0 {} 3 []) (by decide +kernel)
theorem wSu3_no : ¬SubLaw @wSu3 := fun h => absurd (sub_one h W0 {} 3 []) (by decide +kernel)
def o4 : Obj := { stats := [(fa, en 3 1 []), (fc, en 5 3 [(fa, .prof 2 1 (.i 1) (.i 2))])], maxNameLen := 12 }
theorem wHe1_no : ¬HeadingLaw @wHe1 := fun h => absurd (heading_one h W0 o3 20 [] []) (by decide +kernel)
theorem wHe2_no : ¬HeadingLaw @wHe2 := fun h => absurd (heading_one h W0 o4 20 [] []) (by decide +kernel)
theorem wHe3_no : ¬HeadingLaw @wHe3 := fun h => absurd (heading_one h W0 o4 20 [] []) (by decide +kernel)
/-- Two callers against their order -/
def d2 : Callers := [(fc, .prof 1 1 (.i 1) (.i 1)), (fa, .prof 2 1 (.i 1) (.i 2))]
theorem sorted_d2 : sortedKeys d2 = [fa, fc] := by
  obtain ⟨l, ⟨h1, h2⟩, h3, _⟩ := inKeyOrder_exists d2 (by decide)
  rw [← h3]
  have : InKeyOrder d2 d2.reverse := ⟨List.reverse_perm _, by
    refine List.pairwise_cons.2 ⟨fun q hq => ?_, List.pairwise_cons.2 ⟨by simp, List.Pairwise.nil⟩⟩
    rw [← before_iff]; rw [List.mem_singleton] at hq; subst hq; decide⟩
  rw [inKeyOrder_fun (by decide) ⟨h1, h2⟩ this]; rfl
theorem call_d2 (W : Stream (List Txt)) (n f a u) : printCallLine W n f d2 a u = (do pr W [ljust n (stdString f) ++ a] [32]; callRows W n d2 true [fa, fc] : P (List Txt) Unit) u := by
  unfold printCallLine; rw [sorted_d2]; rfl
theorem wCl1_no : ¬CallLineLaw @wCl1 := fun h => absurd (callLine_one h W0 {} 3 fa [] [] [] (by decide)) (by decide +kernel)
theorem wCl2_no : ¬CallLineLaw @wCl2 := fun h => absurd (callLine_one h W0 {} 3 fa [] [] [] (by decide)) (by decide +kernel)
theorem wCl3_no : ¬CallLineLaw @wCl3 := fun h => absurd ((callLine_one h W0 {} 3 fa d2 [] [] (by decide)).trans (call_d2 ..)) (by decide +kernel)
theorem wCl4_no : ¬CallLineLaw @wCl4 := fun h => by
  have := (callLine_one h W0 {} 3 fa d2 [] [] (by decide)).trans (call_d2 ..)
  unfold wCl4 at this; rw [sorted_d2] at this; revert this; decide +kernel
theorem wPr1_no : ¬PrintCallersLaw @wPr1 := fun h => absurd (printCallers_one h W0 X0 [] o3 [] (small (by decide)) (by decide)) (by decide +kernel)
theorem wPr2_no : ¬PrintCallersLaw @wPr2 := fun h => absurd (printCallers_one h W0 X0 [] o3 [] (small (by decide)) (by decide)) (by decide +kernel)
theorem wPr3_no : ¬PrintCallersLaw @wPr3 := fun h => absurd (printCallers_one h W0 X0 [.int false 0] o3 [] (small (by decide)) (by decide)) (by decide +kernel)
theorem wPe1_no : ¬PrintCalleesLaw @wPe1 := fun h => absurd (printCallees_one h W0 X0 [] o3 [] (small (by decide)) (by decide)) (by decide +kernel)
theorem wPe2_no : ¬PrintCalleesLaw @wPe2 := fun h => absurd (printCallees_one h W0 X0 [] o3 [] (small (by decide)) (by decide)) (by decide +kernel)
theorem wPe3_no : ¬PrintCalleesLaw @wPe3 := fun h => absurd (printCallees_one h W0 X0 [.int false 0] o3 [] (small (by decide)) (by decide)) (by decide +kernel)
end PyLean.CoreLibs.PstatsMod
