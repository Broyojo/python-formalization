import PyLean.TextLibs.Pdb.ShowLaw

/-! The laws of Pdb/Show.lean: source lines -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset ddel strip)

/-- `_getsourcelines`: what inspect says, with a line number of 1 for 0 or less -/
def SourcelinesLaw (p : Env → Nat ⊕ Nat → P → Except SrcErr (List T × Int) × P) : Prop := ∀ env x s,
  (∀ l n, env.source s.tick x = .ok (l, n) → (n < 1 → p env x s = (.ok (l, 1), tock s)) ∧ (1 ≤ n → p env x s = (.ok (l, n), tock s))) ∧
  ∀ e, env.source s.tick x = .error e → p env x s = (.error e, tock s)
theorem sourcelines_proven : SourcelinesLaw sourcelines := fun env x s =>
  ⟨fun l n h => ⟨fun h1 => by simp only [sourcelines, h, show max 1 n = 1 by omega], fun h1 => by simp only [sourcelines, h, show max 1 n = n by omega]⟩, fun e h => by simp only [sourcelines, h]⟩
theorem sourcelines_only {p : Env → Nat ⊕ Nat → P → Except SrcErr (List T × Int) × P} (L : SourcelinesLaw p) : p = sourcelines := by
  funext env x s
  have l := L env x s; have m := sourcelines_proven env x s
  match h : env.source s.tick x with
  | .error e => rw [l.2 e h, m.2 e h]
  | .ok (a, n) =>
    by_cases h1 : n < 1
    · rw [(l.1 a n h).1 h1, (m.1 a n h).1 h1]
    · rw [(l.1 a n h).2 (by omega), (m.1 a n h).2 (by omega)]
/-- `_validate_file_mtime`: a warning, and the new time in the table, when the file of the current frame has another time than there -/
def ValidateLaw (p : Env → C Unit) : Prop := ∀ env s, (s.cur = none → p env s = (.ok (), s)) ∧
  ∀ f, s.cur = some f → let file := (s.w.fr f).code.file
    (∀ r, env.mtime s.tick file = .error r → (r.exc = true → p env s = (.ok (), tock s)) ∧ (r.exc = false → p env s = (.error r.e, tock s))) ∧
    ∀ m, env.mtime s.tick file = .ok m → (dget file s.mtimes = none ∨ dget file s.mtimes = some m → p env s = (.ok (), tock s)) ∧
      ∀ o, dget file s.mtimes = some o → m ≠ o → p env s = (.ok (), say (cs "*** WARNING: file '" ++ file ++ cs "' was edited, running stale code until the program is rerun") { tock s with mtimes := dset file m s.mtimes })
theorem validate_proven : ValidateLaw validate := fun env s => by
  refine ⟨fun h => by simp only [validate, h], fun f h => ⟨fun r h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩, fun m h1 => ⟨fun h2 => ?_, fun o h2 h3 => ?_⟩⟩⟩
  · simp only [validate, h, h1, h2, if_true]
  · simp only [validate, h, h1, h2, Bool.false_eq_true, if_false]
  · rcases h2 with h2 | h2 <;> simp only [validate, h, h1, h2, if_true]
  · simp only [validate, h, h1, h2, if_neg h3]
theorem validate_only {p : Env → C Unit} (L : ValidateLaw p) : p = validate := by
  funext env s
  have l := L env s; have m := validate_proven env s
  cases h : s.cur with
  | none => rw [l.1 h, m.1 h]
  | some f => cases h1 : env.mtime s.tick (s.w.fr f).code.file with
    | error r => cases h2 : r.exc with
      | true => rw [((l.2 f h).1 r h1).1 h2, ((m.2 f h).1 r h1).1 h2]
      | false => rw [((l.2 f h).1 r h1).2 h2, ((m.2 f h).1 r h1).2 h2]
    | ok a => cases h2 : dget (s.w.fr f).code.file s.mtimes with
      | none => rw [((l.2 f h).2 a h1).1 (.inl h2), ((m.2 f h).2 a h1).1 (.inl h2)]
      | some o =>
        by_cases h3 : a = o
        · subst h3; rw [((l.2 f h).2 a h1).1 (.inr h2), ((m.2 f h).2 a h1).1 (.inr h2)]
        · rw [((l.2 f h).2 a h1).2 o h2 h3, ((m.2 f h).2 a h1).2 o h2 h3]

/-! ### _print_lines -/
/-- What stands before the tab: the number, at the right of three places, and a blank when there are not four; B for a breakpoint, else a blank; '->' for the current line, '>>' for the line of the exception, if it is another. No line is None. -/
def Mark (breaks : List Int) (current exc : Option Int) (n : Int) (d m : T) : Prop := ∃ a b c, m = a ++ b ++ c ∧
  (d.length ≤ 3 → a = List.replicate (3 - d.length) 32 ++ d ++ cs " ") ∧ (4 ≤ d.length → a = d) ∧
  (n ∈ breaks → b = cs "B") ∧ (n ∉ breaks → b = cs " ") ∧ (some n = current → c = cs "->") ∧ (some n ≠ current → some n = exc → c = cs ">>") ∧ (some n ≠ current → some n ≠ exc → c = [])
def LineLaw (p : Env → List Int → Option Int → Option Int → Int × T → C Unit) : Prop := ∀ env breaks current exc n line s,
  (∀ e, numE n = .error e → p env breaks current exc (n, line) s = (.error e, s)) ∧
  ∀ d m, numE n = .ok d → Mark breaks current exc n d m →
    (s.colorize = false → p env breaks current exc (n, line) s = (.ok (), say (m ++ [9] ++ rstrip line) s)) ∧ (s.colorize = true → p env breaks current exc (n, line) s = (.ok (), say (m ++ [9] ++ env.color (rstrip line)) s))
def markOf (breaks : List Int) (current exc : Option Int) (n : Int) (d : T) : T := margin d ++ (if n ∈ breaks then cs "B" else cs " ") ++ if some n = current then cs "->" else if some n = exc then cs ">>" else []
theorem margin_eq (d : T) : (d.length ≤ 3 → margin d = List.replicate (3 - d.length) 32 ++ d ++ cs " ") ∧ (4 ≤ d.length → margin d = d) := by
  constructor <;> intro h <;> unfold margin <;> simp only [List.length_append, List.length_replicate]
  · rw [if_pos (by omega)]; rfl
  · rw [if_neg (by omega), show 3 - d.length = 0 by omega]; rfl
theorem mark_iff {breaks : List Int} {current exc : Option Int} {n : Int} {d m : T} : Mark breaks current exc n d m ↔ m = markOf breaks current exc n d := by
  constructor
  · rintro ⟨a, b, c, h, h1, h2, h3, h4, h5, h6, h7⟩
    rw [h, markOf]
    congr 1
    · congr 1
      · by_cases k : d.length ≤ 3
        · rw [h1 k, (margin_eq d).1 k]
        · rw [h2 (by omega), (margin_eq d).2 (by omega)]
      · by_cases k : n ∈ breaks
        · rw [h3 k, if_pos k]
        · rw [h4 k, if_neg k]
    · by_cases k : some n = current
      · rw [h5 k, if_pos k]
      · by_cases k' : some n = exc
        · rw [h6 k k', if_neg k, if_pos k']
        · rw [h7 k k', if_neg k, if_neg k']
  · intro h
    exact ⟨_, _, _, h, (margin_eq d).1, (margin_eq d).2, fun k => if_pos k, fun k => if_neg k, fun k => if_pos k, fun k k' => by rw [if_neg k, if_pos k'], fun k k' => by rw [if_neg k, if_neg k']⟩
theorem line_eq (env : Env) (breaks : List Int) (current exc : Option Int) (n : Int) (line : T) (s : P) : printLine env breaks current exc (n, line) s = match numE n with
    | .error e => (.error e, s)
    | .ok d => (.ok (), say (markOf breaks current exc n d ++ [9] ++ if s.colorize = true then env.color (rstrip line) else rstrip line) s) := by
  unfold printLine
  simp only [bind_eq]
  cases numE n with
  | error e => rfl
  | ok d => rfl
theorem line_proven : LineLaw printLine := fun env breaks current exc n line s => by
  refine ⟨fun e h => by rw [line_eq, h], fun d m h h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩ <;> rw [line_eq, h, mark_iff.1 h1, h2]
  · rfl
  · rfl
theorem line_only {p : Env → List Int → Option Int → Option Int → Int × T → C Unit} (L : LineLaw p) : p = printLine := by
  funext env breaks current exc x s
  have l := L env breaks current exc x.1 x.2 s; have m := line_proven env breaks current exc x.1 x.2 s
  show p env breaks current exc (x.1, x.2) s = printLine env breaks current exc (x.1, x.2) s
  cases h : numE x.1 with
  | error e => rw [l.1 e h, m.1 e h]
  | ok d => cases h2 : s.colorize with
    | false => rw [(l.2 d _ h (mark_iff.2 rfl)).1 h2, (m.2 d _ h (mark_iff.2 rfl)).1 h2]
    | true => rw [(l.2 d _ h (mark_iff.2 rfl)).2 h2, (m.2 d _ h (mark_iff.2 rfl)).2 h2]
/-- The lines with their numbers, from start on -/
def Numbered (start : Int) (l : List T) (r : List (Int × T)) : Prop := r.length = l.length ∧ ∀ (i : Nat) x, l[i]? = some x → r[i]? = some (start + i, x)
theorem enum_numbered : ∀ (l : List T) start, Numbered start l (enum start l)
  | [], _ => ⟨rfl, fun _ _ h => by simp at h⟩
  | x :: l, start => by
    have ih := enum_numbered l (start + 1)
    refine ⟨congrArg (· + 1) ih.1, fun i y h => ?_⟩
    cases i with
    | zero => simp at h; subst h; simp [enum]
    | succ i =>
      have := ih.2 i y (by simpa using h)
      show (enum (start + 1) l)[i]? = _
      rw [this, show start + 1 + (i : Int) = start + ((i + 1 : Nat) : Int) by omega]
theorem numbered_eq {start : Int} {l r} (h : Numbered start l r) : r = enum start l := by
  apply List.ext_getElem?
  intro i
  cases hx : l[i]? with
  | some x => rw [h.2 i x hx, (enum_numbered l start).2 i x hx]
  | none =>
    have := List.getElem?_eq_none_iff.1 hx
    rw [List.getElem?_eq_none (by rw [h.1]; exact this), List.getElem?_eq_none (by rw [(enum_numbered l start).1]; exact this)]
/-- `_print_lines`, with breaks and frame left out (none, () and None) or given: with a frame its line, which may be None, and the line that tb_lineno has for it or -1; without one -1 for both. The lines go out one by one, up to the first number that cannot be written. -/
def PrintedLaw (p : Env → List T → Int → Option (List Int) → Option Nat → C Unit) : Prop := ∀ env lines start breaks frame s numbered y, Numbered start lines numbered →
  (frame = none → Goes (printLine env (breaks.getD []) (some (-1)) (some (-1))) numbered s y → p env lines start breaks frame s = y) ∧
  ∀ f, frame = some f →
    (∀ exc, dget f s.tbLines = some exc → Goes (printLine env (breaks.getD []) (lineOf env f s) exc) numbered s y → p env lines start breaks frame s = y) ∧
    (dget f s.tbLines = none → Goes (printLine env (breaks.getD []) (lineOf env f s) (some (-1))) numbered s y → p env lines start breaks frame s = y)
def linesO (env : Env) (lines : List T) (start : Int) (breaks : Option (List Int)) (frame : Option Nat) : C Unit := match breaks with
  | none => (match frame with | none => printLines env lines start | some f => printLines env lines start (frame := some f))
  | some b => printLines env lines start b frame
theorem linesO_eq (env lines start breaks frame) : linesO env lines start breaks frame = printLines env lines start (breaks.getD []) frame := by cases breaks <;> cases frame <;> rfl
theorem printed_proven : PrintedLaw linesO := fun env lines start breaks frame s numbered y hn => by
  cases numbered_eq hn
  rw [linesO_eq]
  refine ⟨fun h g => ?_, fun f h => ⟨fun exc h1 g => ?_, fun h1 g => ?_⟩⟩ <;> rw [← goes_eq g] <;> simp only [printLines, h]
  · rw [h1]; rfl
  · rw [h1]; rfl
theorem printed_only {p : Env → List T → Int → Option (List Int) → Option Nat → C Unit} (L : PrintedLaw p) : p = linesO := by
  funext env lines start breaks frame s
  have l := fun y => L env lines start breaks frame s _ y (enum_numbered lines start)
  have m := fun y => printed_proven env lines start breaks frame s _ y (enum_numbered lines start)
  cases frame with
  | none => rw [(l _).1 rfl (goes_each _ _ _), (m _).1 rfl (goes_each _ _ _)]
  | some f => cases h : dget f s.tbLines with
    | some exc => rw [((l _).2 f rfl).1 exc h (goes_each _ _ _), ((m _).2 f rfl).1 exc h (goes_each _ _ _)]
    | none => rw [((l _).2 f rfl).2 h (goes_each _ _ _), ((m _).2 f rfl).2 h (goes_each _ _ _)]

/-! ### list, longlist, source -/
/-- Where an index of a slice is in a list of n: a negative one counts from the end, and it is never outside. -/
def At (n : Nat) (i : Int) (k : Nat) : Prop := (0 ≤ i → i ≤ n → k = i.toNat) ∧ (n < i → k = n) ∧ (i < 0 → 0 ≤ i + n → k = (i + n).toNat) ∧ (i + n < 0 → k = 0)
theorem at_cut (n : Nat) (i : Int) (k : Nat) : At n i k ↔ k = cutAt n i := by
  unfold At cutAt
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    split
    · by_cases h : 0 ≤ i + n
      · exact h3 (by omega) h
      · rw [h4 (by omega)]; omega
    · by_cases h : i ≤ n
      · rw [h1 (by omega) h]; omega
      · rw [h2 (by omega)]; omega
  · intro h; subst h
    refine ⟨fun a b => ?_, fun a => ?_, fun a b => ?_, fun a => ?_⟩ <;> split <;> omega
/-- `l[a:b]`: the members from one place to before the other -/
def Sliced (l : List T) (a b : Int) (r : List T) : Prop := ∀ x y, At l.length a x → At l.length b y → (y ≤ x → r = []) ∧ (x ≤ y → ∃ u v, l = u ++ r ++ v ∧ u.length = x ∧ (u ++ r).length = y)
theorem cutAt_le (n : Nat) (i : Int) : cutAt n i ≤ n := by unfold cutAt; split <;> omega
theorem slice_sliced (l : List T) (a b : Int) : Sliced l a b (slice l a b) := fun x y hx hy => by
  rw [(at_cut ..).1 hx, (at_cut ..).1 hy]
  have hb := cutAt_le l.length b
  unfold slice
  refine ⟨fun h => List.drop_of_length_le (by rw [List.length_take]; omega), fun h => ⟨l.take (cutAt l.length a), l.drop (cutAt l.length b), ?_, by rw [List.length_take]; omega, ?_⟩⟩
  all_goals
    have e : l.take (cutAt l.length a) ++ (l.take (cutAt l.length b)).drop (cutAt l.length a) = l.take (cutAt l.length b) := by
      have := List.take_append_drop (cutAt l.length a) (l.take (cutAt l.length b))
      rwa [List.take_take, Nat.min_eq_left h] at this
    rw [e]
  · exact (List.take_append_drop ..).symm
  · rw [List.length_take]; omega
theorem sliced_eq {l : List T} {a b : Int} {r : List T} (h : Sliced l a b r) : r = slice l a b := by
  have h := h _ _ ((at_cut ..).2 rfl) ((at_cut ..).2 rfl)
  have k := slice_sliced l a b _ _ ((at_cut ..).2 rfl) ((at_cut ..).2 rfl)
  rcases Nat.le_total (cutAt l.length b) (cutAt l.length a) with c | c
  · rw [h.1 c, k.1 c]
  · obtain ⟨u, v, e, e1, e2⟩ := h.2 c
    obtain ⟨u', v', e', e1', e2'⟩ := k.2 c
    have q := List.append_inj (e.symm.trans e') (e2.trans e2'.symm)
    exact (List.append_inj q.1 (e1.trans e1'.symm)).2
/-- FirstLast arg r: what the argument says, a first line and perhaps a last one; none when it says nothing. One number is the middle; a second number that is less than the first is a count. -/
inductive FirstLast (arg : T) : Option (Int × Option Int) → Prop
  | one {n} : 44 ∉ arg → int (strip arg) = some n → FirstLast arg (some (if n < 6 then 1 else n - 5, none))
  | bad : 44 ∉ arg → int (strip arg) = none → FirstLast arg none
  | two {a b m n} : arg = a ++ 44 :: b → 44 ∉ a → 44 ∉ b → int (strip a) = some m → int (strip b) = some n → FirstLast arg (some (m, some (if n < m then m + n else n)))
  | badFirst {a b} : arg = a ++ 44 :: b → 44 ∉ a → 44 ∉ b → int (strip a) = none → FirstLast arg none
  | badLast {a b} : arg = a ++ 44 :: b → 44 ∉ a → 44 ∉ b → int (strip b) = none → FirstLast arg none
  | many {a b} : arg = a ++ 44 :: b → 44 ∉ a → 44 ∈ b → FirstLast arg none
theorem split_two {a b : T} (h : 44 ∉ a) (h' : 44 ∉ b) : splitC 44 (a ++ 44 :: b) = [a, b] := splitC_iff.2 ⟨by simp, rfl, by simp [h, h']⟩
theorem split_many {a b : T} (h : 44 ∉ a) (h' : 44 ∈ b) : ∀ x y, splitC 44 (a ++ 44 :: b) ≠ [x, y] := fun x y e => by
  obtain ⟨_, e1, e2⟩ := splitC_iff.1 e
  have e1 : x ++ 44 :: y = a ++ 44 :: b := e1
  have k1 := (cutL_iff (c := 44)).2 ⟨e1.symm, e2 x (by simp)⟩
  have k2 := (cutL_iff (c := 44) (t := a ++ 44 :: b)).2 ⟨rfl, h⟩
  rw [k1] at k2; cases k2
  exact e2 b (by simp) h'
theorem firstLast_iff {arg : T} {r} : FirstLast arg r ↔ listArg arg = r := by
  have mp : ∀ {r}, FirstLast arg r → listArg arg = r := by
    intro r h
    cases h with
    | one h h1 => unfold listArg; rename_i n; rw [if_neg h, h1]; show some (max 1 (n - 5), none) = _; rw [show max 1 (n - 5) = (if n < 6 then 1 else n - 5) by split <;> omega]
    | bad h h1 => unfold listArg; rw [if_neg h, h1]; rfl
    | two e h h' h1 h2 => subst e; unfold listArg; rw [if_pos (by simp), split_two h h']; simp only [h1, h2]
    | badFirst e h h' h1 => subst e; unfold listArg; rw [if_pos (by simp), split_two h h']; simp only [h1]
    | @badLast a b e h h' h1 => subst e; unfold listArg; rw [if_pos (by simp), split_two h h']; simp only [h1]; cases int (strip a) <;> rfl
    | many e h h' =>
      subst e; unfold listArg; rw [if_pos (by simp)]
      split
      · rename_i x y hs; exact absurd hs (split_many h h' x y)
      · rfl
  refine ⟨mp, fun h => ?_⟩
  have ex : ∃ r, FirstLast arg r := by
    by_cases hc : 44 ∈ arg
    · cases hq : cutL 44 arg with
      | none => exact absurd hc (cutL_none.1 hq)
      | some q =>
        obtain ⟨e, h1⟩ := cutL_iff.1 (show cutL 44 arg = some (q.1, q.2) from hq)
        by_cases h2 : 44 ∈ q.2
        · exact ⟨_, .many e h1 h2⟩
        · cases h3 : int (strip q.1) with
          | none => exact ⟨_, .badFirst e h1 h2 h3⟩
          | some m => cases h4 : int (strip q.2) with
            | none => exact ⟨_, .badLast e h1 h2 h4⟩
            | some n => exact ⟨_, .two e h1 h2 h3 h4⟩
    · cases h1 : int (strip arg) with
      | none => exact ⟨_, .bad hc h1⟩
      | some n => exact ⟨_, .one hc h1⟩
  obtain ⟨r', k⟩ := ex
  rw [← h, mp k]; exact k
/-- From first to last: the lines are asked with the globals of the frame, printed, and self.lineno becomes last or the number of lines, whichever is less; '[EOF]' when there are fewer lines than last. A KeyboardInterrupt ends that, and the file is looked at in any case but another exception. -/
def FromLaw (p : Env → Int → Int → C Unit) : Prop := ∀ env first last s,
  (s.cur = none → p env first last s = (.error (noneAttr "f_code"), s)) ∧
  ∀ f, s.cur = some f → let file := (s.w.fr f).code.file; let b := Bd.getFileBreaks file s.w; let s1 := { s with w := b.2 }
    let over (e : E) (s : P) : Res := if e.cls = "KeyboardInterrupt" then validate env s else (.error e, s)
    (∀ e, env.getlines s.tick file (env.globals f) = .error e → p env first last s = over e (tock s1)) ∧
    ∀ lines part, env.getlines s.tick file (env.globals f) = .ok lines → Sliced lines (first - 1) last part → ∀ r s2, linesO env part first (some b.1) (some f) (tock s1) = (r, s2) →
      (∀ e, r = .error e → p env first last s = over e s2) ∧
      (r = .ok () → (last ≤ lines.length → p env first last s = validate env { s2 with lineno := some last }) ∧
        (lines.length < last → p env first last s = validate env (say (cs "[EOF]") { s2 with lineno := some lines.length })))
theorem from_proven : FromLaw listFrom := fun env first last s => by
  refine ⟨fun h => by unfold listFrom; rw [h], fun f h => ?_⟩
  intro file b s1 over
  refine ⟨fun e h1 => ?_, fun lines part h1 h2 r s2 h3 => ?_⟩
  · unfold listFrom; rw [h]; simp only [fileBreaks, bd1]
    rw [show env.getlines s.tick (s.w.fr f).code.file (env.globals f) = .error e from h1]
  · cases sliced_eq h2
    rw [linesO_eq] at h3
    have h3 : printLines env (slice lines (first - 1) last) first (Bd.getFileBreaks (s.w.fr f).code.file s.w).1 (some f) (tock { s with w := (Bd.getFileBreaks (s.w.fr f).code.file s.w).2 }) = (r, s2) := h3
    refine ⟨fun e h4 => ?_, fun h4 => ⟨fun h5 => ?_, fun h5 => ?_⟩⟩ <;> subst h4 <;> unfold listFrom <;> rw [h] <;> simp only [fileBreaks, bd1] <;>
      rw [show env.getlines s.tick (s.w.fr f).code.file (env.globals f) = .ok lines from h1] <;> simp only [h3]
    · rfl
    · rw [if_neg (by omega), show min last (lines.length : Int) = last by omega]
    · rw [if_pos (by omega), show min last (lines.length : Int) = lines.length by omega]; rfl
theorem from_only {p : Env → Int → Int → C Unit} (L : FromLaw p) : p = listFrom := by
  funext env first last s
  have l := L env first last s; have m := from_proven env first last s
  cases h : s.cur with
  | none => rw [l.1 h, m.1 h]
  | some f =>
    have l := l.2 f h; have m := m.2 f h
    cases h1 : env.getlines s.tick (s.w.fr f).code.file (env.globals f) with
    | error e => rw [l.1 e h1, m.1 e h1]
    | ok lines =>
      rcases h3 : linesO env (slice lines (first - 1) last) first (some (Bd.getFileBreaks (s.w.fr f).code.file s.w).1) (some f) (tock { s with w := (Bd.getFileBreaks (s.w.fr f).code.file s.w).2 }) with ⟨r, s2⟩
      have l := l.2 lines _ h1 (slice_sliced lines (first - 1) last) r s2 h3; have m := m.2 lines _ h1 (slice_sliced lines (first - 1) last) r s2 h3
      cases r with
      | error e => rw [l.1 e rfl, m.1 e rfl]
      | ok u =>
        by_cases h5 : last ≤ lines.length
        · rw [(l.2 rfl).1 h5, (m.2 rfl).1 h5]
        · rw [(l.2 rfl).2 (by omega), (m.2 rfl).2 (by omega)]
/-- `do_list`: lastcmd is 'list' first. Without an argument it goes on behind self.lineno, or, like '.', begins five lines before the current one, which is a TypeError when f_lineno is None. -/
def ListLaw (p : Env → T → C Unit) : Prop := ∀ env arg s, let s1 := { s with lastcmd := cs "list" }
  (arg ≠ [] → arg ≠ cs "." → ∀ r, FirstLast arg r →
    (r = none → p env arg s = (.ok (), complain (cs "Error in argument: " ++ quoted arg) s1)) ∧
    (∀ first, r = some (first, none) → p env arg s = listFrom env first (first + 10) s1) ∧ ∀ first last, r = some (first, some last) → p env arg s = listFrom env first last s1) ∧
  (arg = cs "." ∨ (arg = [] ∧ s.lineno = none) → (s.cur = none → p env arg s = (.error (noneAttr "f_lineno"), s1)) ∧
    ∀ f, s.cur = some f → (lineOf env f s = none → p env arg s = (.error (err "TypeError" (cs "unsupported operand type(s) for -: 'NoneType' and 'int'")), s1)) ∧
      ∀ l, lineOf env f s = some l → (l < 6 → p env arg s = listFrom env 1 11 s1) ∧ (6 ≤ l → p env arg s = listFrom env (l - 5) (l + 5) s1)) ∧
  ∀ n, arg = [] → s.lineno = some n → p env arg s = listFrom env (n + 1) (n + 11) s1
theorem dot_ne : cs "." ≠ [] := by decide +kernel
def listed (s : P) : P := { s with lastcmd := cs "list" }
theorem list_here {env : Env} {arg s} (h : arg = cs "." ∨ (arg = [] ∧ s.lineno = none)) : doList env arg s = match s.cur with
    | none => (.error (noneAttr "f_lineno"), listed s)
    | some f => match lineOf env f s with
      | none => (.error (err "TypeError" (cs "unsupported operand type(s) for -: 'NoneType' and 'int'")), listed s)
      | some l => listFrom env (max 1 (l - 5)) (max 1 (l - 5) + 10) (listed s) := by
  have c1 : ¬(arg ≠ [] ∧ arg ≠ cs ".") := by rcases h with h | h; exact fun k => k.2 h; exact fun k => k.1 h.1
  have c2 : s.lineno = none ∨ arg = cs "." := h.elim .inr fun h => .inl h.2
  simp only [doList, if_neg c1, if_pos c2]; rfl
theorem list_proven : ListLaw doList := fun env arg s => by
  refine ⟨fun h h1 r hr => ?_, fun h => ⟨fun h1 => ?_, fun f h1 => ⟨fun h2 => ?_, fun l h2 => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩⟩, fun n h h1 => ?_⟩
  · have hr := firstLast_iff.1 hr
    refine ⟨fun h2 => ?_, fun a h2 => ?_, fun a b h2 => ?_⟩ <;> subst h2 <;> simp only [doList, if_pos (And.intro h h1), hr]
    · exact error_eq _ _
    · rfl
    · rfl
  · have e := list_here (env := env) h; rw [h1] at e; exact e
  · have e := list_here (env := env) h; rw [h1] at e; simp only [h2] at e; exact e
  · have e := list_here (env := env) h; rw [h1] at e; simp only [h2] at e; rw [show max 1 (l - 5) = 1 by omega] at e; exact e
  · have e := list_here (env := env) h; rw [h1] at e; simp only [h2] at e; rw [show max 1 (l - 5) = l - 5 by omega, show l - 5 + 10 = l + 5 by omega] at e; exact e
  · have c1 : ¬(arg ≠ [] ∧ arg ≠ cs ".") := fun k => k.1 h
    have c2 : ¬(s.lineno = none ∨ arg = cs ".") := by rw [h1, h]; rintro (k | k); cases k; exact dot_ne k.symm
    have : doList env arg s = listFrom env (s.lineno.getD 0 + 1) (s.lineno.getD 0 + 1 + 10) (listed s) := by simp only [doList, if_neg c1, if_neg c2]; rfl
    rw [h1, Option.getD_some, show n + 1 + 10 = n + 11 by omega] at this; exact this
theorem list_only {p : Env → T → C Unit} (L : ListLaw p) : p = doList := by
  funext env arg s
  have l := L env arg s; have m := list_proven env arg s
  have key : arg = cs "." ∨ (arg = [] ∧ s.lineno = none) → p env arg s = doList env arg s := fun h => by
    have l := l.2.1 h; have m := m.2.1 h
    cases h1 : s.cur with
    | none => rw [l.1 h1, m.1 h1]
    | some f =>
      cases h2 : lineOf env f s with
      | none => rw [(l.2 f h1).1 h2, (m.2 f h1).1 h2]
      | some n =>
        by_cases h3 : n < 6
        · rw [((l.2 f h1).2 n h2).1 h3, ((m.2 f h1).2 n h2).1 h3]
        · rw [((l.2 f h1).2 n h2).2 (by omega), ((m.2 f h1).2 n h2).2 (by omega)]
  by_cases h : arg = cs "."
  · exact key (.inl h)
  · by_cases h' : arg = []
    · cases h1 : s.lineno with
      | none => exact key (.inr ⟨h', h1⟩)
      | some n => rw [l.2.2 n h' h1, m.2.2 n h' h1]
    · have l := l.1 h' h _ (firstLast_iff.2 rfl); have m := m.1 h' h _ (firstLast_iff.2 rfl)
      match h1 : listArg arg with
      | none => rw [l.1 h1, m.1 h1]
      | some (a, none) => rw [l.2.1 a h1, m.2.1 a h1]
      | some (a, some b) => rw [l.2.2 a b h1, m.2.2 a b h1]
/-- `do_longlist`: the lines of the frame; only an OSError of inspect is told. -/
def LonglistLaw (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (arg ≠ [] → p env arg s = invalidArg env (cs "do_longlist") arg s) ∧
  (arg = [] → (s.cur = none → p env arg s = (.error (noneAttr "f_code"), s)) ∧
    ∀ f, s.cur = some f → let b := Bd.getFileBreaks (s.w.fr f).code.file s.w
      ∀ r s1, sourcelines env (.inr f) { s with w := b.2 } = (r, s1) →
        (∀ e, r = .error e → (e.os = true → p env arg s = (.ok (), complain e.text s1)) ∧ (e.os = false → p env arg s = (.error e.e, s1))) ∧
        ∀ lines n, r = .ok (lines, n) → p env arg s = Then (linesO env lines n (some b.1) (some f) s1) fun _ => validate env)
def aside (s : P) (w : W) : P := { s with w := w }
theorem longlist_eq (env : Env) (s : P) : doLonglist env [] s = match s.cur with
    | none => (.error (noneAttr "f_code"), s)
    | some f => match sourcelines env (.inr f) (aside s (Bd.getFileBreaks (s.w.fr f).code.file s.w).2) with
      | (.error e, s) => if e.os = true then error e.text s else (.error e.e, s)
      | (.ok (lines, n), t) => (do printLines env lines n (Bd.getFileBreaks (s.w.fr f).code.file s.w).1 (some f); validate env : C Unit) t := by
  unfold doLonglist; rw [if_neg (by simp)]; rfl
theorem longlist_proven : LonglistLaw doLonglist := fun env arg s => by
  refine ⟨fun h => by simp only [doLonglist, if_pos h], fun h => ⟨fun h1 => ?_, fun f h1 => ?_⟩⟩
  · have e := longlist_eq env s; rw [h1] at e; rw [h]; exact e
  · intro b r s1 h2
    have e := longlist_eq env s; rw [h1] at e; simp only at e
    rw [show sourcelines env (.inr f) (aside s (Bd.getFileBreaks (s.w.fr f).code.file s.w).2) = _ from h2] at e
    rw [h, e]
    refine ⟨fun e h3 => ⟨fun h4 => ?_, fun h4 => ?_⟩, fun lines n h3 => ?_⟩ <;> subst h3
    · simp only [if_pos h4]; exact error_eq _ _
    · simp only [h4]; rfl
    · rfl
theorem longlist_only {p : Env → T → C Unit} (L : LonglistLaw p) : p = doLonglist := by
  funext env arg s
  have l := L env arg s; have m := longlist_proven env arg s
  by_cases h : arg = []
  · cases h1 : s.cur with
    | none => rw [(l.2 h).1 h1, (m.2 h).1 h1]
    | some f =>
      rcases h2 : sourcelines env (.inr f) { s with w := (Bd.getFileBreaks (s.w.fr f).code.file s.w).2 } with ⟨r, s1⟩
      have l := (l.2 h).2 f h1 r s1 h2; have m := (m.2 h).2 f h1 r s1 h2
      match r with
      | .ok (a, n) => rw [l.2 a n rfl, m.2 a n rfl]
      | .error e => cases h3 : e.os with
        | true => rw [(l.1 e rfl).1 h3, (m.1 e rfl).1 h3]
        | false => rw [(l.1 e rfl).2 h3, (m.1 e rfl).2 h3]
  · rw [l.1 h, m.1 h]
/-- `do_source`: the lines of a value, without breakpoints and without a frame; an OSError and a TypeError of inspect are told. -/
def SourceLaw (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (arg = [] → p env arg s = invalidArg env (cs "do_source") [] s) ∧
  (arg ≠ [] → ∀ r s1, getval env arg s = (r, s1) → (∀ e, r = .error e → p env arg s = (.ok (), s1)) ∧
    ∀ v, r = .ok v → ∀ q s2, sourcelines env (.inl v) s1 = (q, s2) →
      (∀ e, q = .error e → (e.os = true ∨ e.type_ = true → p env arg s = (.ok (), complain e.text s2)) ∧ (e.os = false → e.type_ = false → p env arg s = (.error e.e, s2))) ∧
      ∀ lines n, q = .ok (lines, n) → p env arg s = linesO env lines n none none s2)
theorem source_proven : SourceLaw doSource := fun env arg s => by
  refine ⟨fun h => by simp only [doSource, if_pos h]; rw [h], fun h r s1 h1 => ⟨fun e h2 => ?_, fun v h2 q s2 h3 => ⟨fun e h4 => ⟨fun h5 => ?_, fun h5 h6 => ?_⟩, fun lines n h4 => ?_⟩⟩⟩
  · subst h2; simp only [doSource, if_neg h, h1]
  all_goals subst h2; subst h4; simp only [doSource, if_neg h, h1, h3]
  · rw [if_pos h5]; exact error_eq _ _
  · rw [h5, h6]; rfl
  · rfl
theorem source_only {p : Env → T → C Unit} (L : SourceLaw p) : p = doSource := by
  funext env arg s
  have l := L env arg s; have m := source_proven env arg s
  by_cases h : arg = []
  · rw [l.1 h, m.1 h]
  · rcases h1 : getval env arg s with ⟨r, s1⟩
    have l := l.2 h r s1 h1; have m := m.2 h r s1 h1
    cases r with
    | error e => rw [l.1 e rfl, m.1 e rfl]
    | ok v =>
      rcases h2 : sourcelines env (.inl v) s1 with ⟨q, s2⟩
      have l := l.2 v rfl q s2 h2; have m := m.2 v rfl q s2 h2
      match q with
      | .ok (a, n) => rw [l.2 a n rfl, m.2 a n rfl]
      | .error e => match h3 : e.os, h4 : e.type_ with
        | true, _ => rw [(l.1 e rfl).1 (.inl h3), (m.1 e rfl).1 (.inl h3)]
        | false, true => rw [(l.1 e rfl).1 (.inr h4), (m.1 e rfl).1 (.inr h4)]
        | false, false => rw [(l.1 e rfl).2 h3 h4, (m.1 e rfl).2 h3 h4]
end PyLean.TextLibs.Pdb
