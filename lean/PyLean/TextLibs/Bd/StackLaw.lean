import PyLean.TextLibs.Bd.StepLaw

/-! get_stack, format_stack_entry, the texts of a Breakpoint, and the constant functions of Lib/bdb.py -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Bd

open PyLean PyLean.CoreLibs.Cli

/-! ### get_stack -/
/-- The frames from o up to the bottom frame, or to the last one, with their lines; `b` says that it ended at the bottom frame. -/
inductive Climb (w : W) : Option Nat → List (Nat × Int) → Bool → Prop
  | out : Climb w none [] false
  | bot (f) : some f = w.bot → Climb w (some f) [(f, (w.fr f).line)] true
  | up (f l b) : some f ≠ w.bot → Climb w (w.fr f).back l b → Climb w (some f) ((f, (w.fr f).line) :: l) b
/-- The oldest frame first, then the entries of the traceback, without its first one when that is the frame itself. The index is that of the frame itself; but when the bottom frame was not met it is that of the last entry of all. -/
def StackLaw (p : Option Nat → List (Nat × Int) → W → List (Nat × Int) × Nat) : Prop := ∀ (o : Option Nat) (t : List (Nat × Int)) (w : W), Older w → ∃ l b t', Climb w o l b ∧
  ((∃ f m, o = some f ∧ t = (f, m) :: t') ∨ (∀ f m r, t = (f, m) :: r → o ≠ some f) ∧ t' = t) ∧ p o t w = (l.reverse ++ t', if b = true then l.length - 1 else (l.length + t'.length) - 1)
theorem climb_ok : ∀ (n : Nat) (o : Option Nat) (w : W), Older w → fuel o ≤ n → ∃ b, Climb w o (upFrames n o w).1 b ∧ ((upFrames n o w).2 = none ↔ b = false)
  | n, none, w, _, _ => by
    have : upFrames n none w = ([], none) := by cases n <;> rfl
    rw [this]; exact ⟨false, .out, by simp⟩
  | 0, some f, w, _, h => by simp [fuel] at h
  | n + 1, some f, w, O, h => by
    unfold upFrames
    by_cases hb : some f = w.bot
    · rw [if_pos hb]; exact ⟨true, .bot f hb, by simp⟩
    · rw [if_neg hb]
      obtain ⟨b, C, e⟩ := climb_ok n (w.fr f).back w O (fuel_back O h)
      exact ⟨b, .up f _ b hb C, e⟩
theorem stackLaw_proven : StackLaw getStack := by
  intro o t w O
  obtain ⟨b, C, e⟩ := climb_ok (fuel o) o w O (Nat.le_refl _)
  unfold getStack
  generalize upFrames (fuel o) o w = z at *
  obtain ⟨l, x⟩ := z
  have fin : ∀ t' : List (Nat × Int), (l.reverse ++ t', if x = none then (l.reverse ++ t').length - 1 else l.reverse.length - 1) = (l.reverse ++ t', if b = true then l.length - 1 else (l.length + t'.length) - 1) := fun t' => by
    have e : x = none ↔ b = false := e
    cases b with
    | true => rw [if_neg (by simp [e]), if_pos rfl, List.length_reverse]
    | false => rw [if_pos (e.2 rfl), if_neg (by simp), List.length_append, List.length_reverse]
  cases t with
  | nil => exact ⟨l, b, [], C, .inr ⟨fun _ _ _ h => (by cases h), rfl⟩, fin []⟩
  | cons p r =>
    obtain ⟨g, m⟩ := p
    dsimp only
    by_cases h : some g = o
    · rw [if_pos h]; exact ⟨l, b, r, C, .inl ⟨g, m, h.symm, rfl⟩, fin r⟩
    · rw [if_neg h]; exact ⟨l, b, _, C, .inr ⟨fun f m r h1 => by cases h1; exact fun e => h e.symm, rfl⟩, fin _⟩

/-! ### format_stack_entry -/
/-- u is t without the white space around it. -/
def Stripped (t u : T) : Prop := ∃ a b, t = a ++ u ++ b ∧ (∀ c ∈ a ++ b, UnicodeObj.isSpace c = true) ∧ (∀ c, u.head? = some c ∨ u.getLast? = some c → UnicodeObj.isSpace c = false)
theorem dropWhile_split (p : Nat → Bool) : ∀ l : T, ∃ a, l = a ++ l.dropWhile p ∧ (∀ c ∈ a, p c = true) ∧ ∀ c, (l.dropWhile p).head? = some c → p c = false
  | [] => ⟨[], rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | x :: r => by
    by_cases h : p x = true
    · obtain ⟨a, h1, h2, h3⟩ := dropWhile_split p r
      rw [List.dropWhile_cons_of_pos h]
      exact ⟨x :: a, by rw [List.cons_append, ← h1], fun c hc => by rcases List.mem_cons.1 hc with rfl | hc; exact h; exact h2 c hc, h3⟩
    · rw [List.dropWhile_cons_of_neg h]
      exact ⟨[], rfl, fun _ h => (by cases h), fun c hc => by simp at hc; subst hc; simpa using h⟩
theorem strip_ok (t : T) : Stripped t (strip t) := by
  unfold strip
  obtain ⟨a, h1, h2, h3⟩ := dropWhile_split UnicodeObj.isSpace t
  obtain ⟨b, g1, g2, g3⟩ := dropWhile_split UnicodeObj.isSpace (t.dropWhile UnicodeObj.isSpace).reverse
  generalize t.dropWhile UnicodeObj.isSpace = m at *
  generalize m.reverse.dropWhile UnicodeObj.isSpace = u at *
  have hm : m = u.reverse ++ b.reverse := by rw [← List.reverse_append, ← g1, List.reverse_reverse]
  refine ⟨a, b.reverse, by rw [List.append_assoc, ← hm]; exact h1, fun c hc => ?_, fun c hc => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact h2 c hc
    · exact g2 c (List.mem_reverse.1 hc)
  · rcases hc with hc | hc
    · refine h3 c ?_
      rw [hm]; cases hu : u.reverse with
      | nil => rw [hu] at hc; cases hc
      | cons x y => rw [hu] at hc; simpa using hc
    · rw [List.getLast?_reverse] at hc; exact g3 c hc
/-- `file(line)name()`, `->` and the value that is returned, and then the source line without the white space around it, if there is one; for no line, a warning -/
def EntryLaw (p : Nat → Option Int → Option T → T → W → R T) : Prop := ∀ (f : Nat) (l : Option Int) (rv : Option T) (pre : T) (w : W), ∃ w1 nm ret, Named w w1 ∧
  ((w.fr f).code.name = [] ∧ nm = cs "<lambda>" ∨ (w.fr f).code.name ≠ [] ∧ nm = (w.fr f).code.name) ∧ (rv = none ∧ ret = [] ∨ ∃ r, rv = some r ∧ ret = cs "->" ++ r) ∧
  let head := fun n : T => name w (w.fr f).code.file ++ cs "(" ++ n ++ cs ")" ++ nm ++ cs "()" ++ ret
  (l = none → p f l rv pre w = (.ok (head (cs "None") ++ pre ++ cs "Warning: lineno is None"), w1)) ∧
  (∀ n, l = some n → Long n → p f l rv pre w = (.error limitE, w1)) ∧
  (∀ n, l = some n → ¬Long n → (∀ x, 1 ≤ n → (w.files (name w (w.fr f).code.file))[n.toNat - 1]? = some x → x ≠ [] → ∃ u, Stripped x u ∧ p f l rv pre w = (.ok (head (num n) ++ pre ++ u), w1)) ∧
    ((¬∃ x, 1 ≤ n ∧ (w.files (name w (w.fr f).code.file))[n.toNat - 1]? = some x ∧ x ≠ []) → p f l rv pre w = (.ok (head (num n)), w1)))
theorem getline_at {f : T} {l : Int} {w : W} {x : T} (h1 : 1 ≤ l) (h2 : (w.files f)[l.toNat - 1]? = some x) : getline f l w = x := by
  have := (List.getElem?_eq_some_iff.1 h2).1
  unfold getline; rw [if_pos (by omega), List.getD_eq_getElem?_getD, h2]; rfl
theorem entryLaw_proven : EntryLaw formatEntry := by
  intro f l rv pre w
  obtain ⟨hn, N⟩ := canonic_ok (w.fr f).code.file w
  have hf : (canonic (w.fr f).code.file w).2.files = w.files := by obtain ⟨c, h, _⟩ := N; rw [h]
  refine ⟨_, (if (w.fr f).code.name ≠ [] then (w.fr f).code.name else cs "<lambda>"), (match rv with | some r => cs "->" ++ r | none => []), N, ?_, ?_, ?_⟩
  · by_cases h : (w.fr f).code.name = [] <;> simp [h]
  · cases rv <;> simp
  · refine ⟨fun h => ?_, fun n h hl => ?_, fun n h hl => ⟨fun x h1 h2 h3 => ⟨strip x, strip_ok x, ?_⟩, fun h1 => ?_⟩⟩
    · subst h; unfold formatEntry; dsimp only [bnd]; rw [hn]
      cases rv <;> simp only [List.append_assoc, List.append_nil]
    · subst h; unfold formatEntry numE; dsimp only; rw [if_pos hl]; rfl
    · subst h; unfold formatEntry numE; dsimp only; rw [if_neg hl]; dsimp only [bnd]; rw [hn, getline_at h1 (by rw [hf]; exact h2), if_pos h3]
      cases rv <;> simp only [List.append_assoc, List.append_nil]
    · subst h; unfold formatEntry numE; dsimp only; rw [if_neg hl]; dsimp only [bnd]; rw [hn, if_neg]
      · cases rv <;> simp only [List.append_assoc, List.append_nil]
      · intro h; obtain ⟨a, x, b, c⟩ := (getline_iff _ _ _).1 h
        rw [hf] at b; exact h1 ⟨x, a, b, c⟩

/-! ### The texts of a Breakpoint -/
def joinNl : List T → T | [] => [] | [a] => a | a :: r => a ++ 10 :: joinNl r
/-- Some int of the text has more than 4300 digits; the ignore count and the hits are in it when they are not 0. -/
def TooLong (b : BP) : Prop := Long b.number ∨ Long b.line ∨ b.ignore ≠ 0 ∧ Long b.ignore ∨ b.hits ≠ 0 ∧ Long b.hits
/-- An int that is too long: ValueError. Else the lines: number, whether it stays and is enabled, the place; the condition, if there is one; the ignore count, if it is not 0; the hits, if there were any -/
def FormatLaw (p q : BP → Except E T) : Prop := ∀ b : BP, (TooLong b → p b = .error limitE) ∧ (¬TooLong b → ∃ pad l1 l2 l3, (∀ c ∈ pad, c = 32) ∧ pad.length = 4 - (num b.number).length ∧
    ((b.cond = none ∨ b.cond = some []) ∧ l1 = [] ∨ ∃ c, b.cond = some c ∧ c ≠ [] ∧ l1 = [cs "\tstop only if " ++ c]) ∧
    (b.ignore = 0 ∧ l2 = [] ∨ b.ignore ≠ 0 ∧ l2 = [cs "\tignore next " ++ num b.ignore ++ cs " hits"]) ∧
    (b.hits = 0 ∧ l3 = [] ∨ b.hits = 1 ∧ l3 = [cs "\tbreakpoint already hit 1 time"] ∨ 1 < b.hits ∧ l3 = [cs "\tbreakpoint already hit " ++ num b.hits ++ cs " times"]) ∧
    p b = .ok (joinNl ((num b.number ++ pad ++ cs "breakpoint   " ++ (if b.temp = true then cs "del  " else cs "keep ") ++ (if b.enabled = true then cs "yes  " else cs "no   ") ++ cs " at " ++ b.file ++ cs ":" ++ num b.line) :: (l1 ++ l2 ++ l3)))) ∧
  q b = if Long b.number ∨ Long b.line then .error limitE else .ok (cs "breakpoint " ++ num b.number ++ cs " at " ++ b.file ++ cs ":" ++ num b.line)
theorem joinNl_snoc : ∀ (l : List T) (a x : T), joinNl (a :: (l ++ [x])) = joinNl (a :: l) ++ 10 :: x
  | [], _, _ => rfl
  | b :: r, a, x => by
    show a ++ 10 :: joinNl (b :: (r ++ [x])) = a ++ 10 :: joinNl (b :: r) ++ 10 :: x
    rw [joinNl_snoc r b x]; simp
/-- The text when no int is too long -/
def bpText (b : BP) : T :=
  let ret := left4 (num b.number) ++ cs "breakpoint   " ++ ((if b.temp = true then cs "del  " else cs "keep ") ++ (if b.enabled = true then cs "yes  " else cs "no   ")) ++ cs " at " ++ b.file ++ cs ":" ++ num b.line
  let ret := if truthy b.cond = true then ret ++ cs "\n\tstop only if " ++ b.cond.getD [] else ret
  let ret := if b.ignore ≠ 0 then ret ++ cs "\n\tignore next " ++ num b.ignore ++ cs " hits" else ret
  if b.hits ≠ 0 then ret ++ cs "\n\tbreakpoint already hit " ++ num b.hits ++ cs " time" ++ (if b.hits > 1 then cs "s" else []) else ret
theorem bpformat_eq (b : BP) : (TooLong b → bpformat b = .error limitE) ∧ (¬TooLong b → bpformat b = .ok (bpText b)) := by
  unfold TooLong bpformat bpText numE
  by_cases h1 : Long b.number
  · simp [h1, bind, Except.bind]
  by_cases h2 : Long b.line
  · simp [h1, h2, bind, Except.bind]
  by_cases h3 : b.ignore = 0 <;> by_cases h4 : Long b.ignore <;> by_cases h5 : b.hits = 0 <;> by_cases h6 : Long (b.hits : Int) <;>
    cases b.temp <;> cases b.enabled <;> simp [h1, h2, h3, h4, h5, h6, bind, Except.bind, Except.map]
theorem formatLaw_proven : FormatLaw bpformat bpstr := by
  refine fun b => ⟨(bpformat_eq b).1, fun hb => ⟨List.replicate (4 - (num b.number).length) 32, (if truthy b.cond = true then [cs "\tstop only if " ++ b.cond.getD []] else []), (if b.ignore ≠ 0 then [cs "\tignore next " ++ num b.ignore ++ cs " hits"] else []),
    (if b.hits ≠ 0 then [cs "\tbreakpoint already hit " ++ num b.hits ++ cs " time" ++ (if b.hits > 1 then cs "s" else [])] else []), fun c hc => (List.mem_replicate.1 hc).2, List.length_replicate, ?_, ?_, ?_, ?_⟩, by
      unfold bpstr numE; by_cases h1 : Long b.number <;> by_cases h2 : Long b.line <;> simp [h1, h2, bind, Except.bind, pure, Except.pure]⟩
  · cases b.cond with
    | none => simp [truthy]
    | some c => cases c <;> simp [truthy]
  · by_cases h : b.ignore = 0 <;> simp [h]
  · by_cases h : b.hits = 0
    · simp [h]
    · by_cases h1 : b.hits = 1
      · rw [h1]; right; left; exact ⟨rfl, by decide +kernel⟩
      · right; right; refine ⟨by omega, ?_⟩
        rw [if_pos h, if_pos (by omega)]; simp [show cs " times" = cs " time" ++ cs "s" by decide]
  · rw [(bpformat_eq b).2 hb]; congr 1; unfold bpText left4
    have n1 : ∀ s : String, cs ("\n" ++ s) = 10 :: cs s := fun s => by unfold cs; simp
    rw [show cs "\n\tstop only if " = 10 :: cs "\tstop only if " by decide, show cs "\n\tignore next " = 10 :: cs "\tignore next " by decide, show cs "\n\tbreakpoint already hit " = 10 :: cs "\tbreakpoint already hit " by decide]
    by_cases h1 : truthy b.cond = true <;> by_cases h2 : b.ignore = 0 <;> by_cases h3 : b.hits = 0 <;> cases b.temp <;> cases b.enabled <;> simp [h1, h2, h3, joinNl]

/-! ### Constant functions -/
/-- user_call, user_line, user_return, user_exception and user_opcode of Bdb do nothing. do_clear raises. enable, disable and clearBreakpoints set what they are named for, and nothing else. -/
def user0 (_ : Call) (w : W) : R Unit := (.ok (), w)
def PlainLaw (u : Call → W → R Unit) (dc : T → W → R Unit) (en dis : Nat → W → W) (cl : W → W) : Prop := ∀ w : W,
  (∀ c, u c w = (.ok (), w)) ∧ (∀ a, dc a w = (.error ⟨"NotImplementedError", [.s (cs "subclass of bdb must implement do_clear()")]⟩, w)) ∧
  (∀ i, (∃ B, en i w = { w with bp := B } ∧ B i = { w.bp i with enabled := true } ∧ ∀ j, j ≠ i → B j = w.bp j) ∧ ∃ B, dis i w = { w with bp := B } ∧ B i = { w.bp i with enabled := false } ∧ ∀ j, j ≠ i → B j = w.bp j) ∧
  cl w = { w with next := 1, bplist := [], bynum := [none] }
theorem plainLaw_proven : PlainLaw user0 doClear0 enable disable clearBreakpoints :=
  fun w => ⟨fun _ => rfl, fun _ => rfl, fun i => ⟨⟨_, rfl, by simp [updN], fun j h => by simp [updN, h]⟩, ⟨_, rfl, by simp [updN], fun j h => by simp [updN, h]⟩⟩, rfl⟩
/-- A new Breakpoint has the next number, no hits, no ignore count, is enabled, and stands at the end of both lists. deleteMe takes out just this one. -/
def MakeLaw (mk : T → Int → Bool → Option T → Option T → W → Nat × W) (del : Nat → W → R Unit) : Prop := ∀ w, Cls w →
  (∀ f l t c u, ∃ d w1, mk f l t c u w = (w.top, w1) ∧ w1 = { w with bp := updN w.bp w.top fun _ => fresh w f l t c u, top := w.top + 1, next := w.next + 1, bynum := w.bynum ++ [some w.top], bplist := d } ∧ Cls w1 ∧
    ∀ k, atKey w1 k = if k = (f, l) then atKey w k ++ [w.top] else atKey w k) ∧
  ∀ i ∈ live w, ∃ w1, del i w = (.ok (), w1) ∧ Killed (fun j => j == i) w w1
theorem makeLaw_proven : MakeLaw mkBp deleteMe := by
  refine fun w C => ⟨fun f l t c u => ?_, fun i h => delete_ok C h⟩
  obtain ⟨d, e, C1, A⟩ := mkBp_ok C f l t c u
  exact ⟨d, _, e, rfl, by rw [e] at C1; exact C1, by rw [e] at A; exact A⟩
end PyLean.TextLibs.Bd
