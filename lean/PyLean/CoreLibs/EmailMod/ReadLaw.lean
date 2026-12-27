import PyLean.CoreLibs.EmailMod.PushLaws

/-!
What the parser reads does not depend on the pieces. Each read of `_parsegen` asks for a line until it is not NeedMoreData, and gives `yield NeedMoreData` to the caller, who then feeds the next piece, or closes the parser if there is none. So the next line is always that of the whole text.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX bind_run pure_run raise_run cs)

structure Reads where
  lines : List T
  part : T
  closed : Bool
  /-- The matchers of `_eofstack` -/
  stops : List (T → Bool)
  /-- The pieces that the caller has still to feed -/
  later : List T
/-- What the caller does when the parser yields: `push` of the next piece (`push_computes`), or `close` (`close_computes`) -/
def Reads.more (s : Reads) : Reads :=
  if s.closed = true then s else match s.later with
  | d :: r => { s with lines := s.lines ++ (cut s.part d).1, part := (cut s.part d).2, later := r }
  | [] => { s with lines := s.lines ++ linesOf s.part, part := [], closed := true }
/-- One `readline()` -/
def Reads.line (s : Reads) : Val × Reads := match s.lines with
  | [] => (if s.closed = true then .str [] else .obj "NeedMoreData", s)
  | l :: r => if s.stops.reverse.any (· l) = true then (.str [], s) else (.str l, { s with lines := r })
def stopVals (n : Nat) : List Val := (List.range n).map fun i => .clo "stop" [.int (i : Nat)]
def readOut : Out' Reads where
  attr n _ s := match n with
    | "_lines" => .lst (s.lines.map .str)
    | "_closed" => .bool s.closed
    | "_eofstack" => .lst (stopVals s.stops.length)
    | n => .obj n
  setattr _ _ _ s := s
  call n a s := match n, a with
    | "_.popleft()", _ => match s.lines with | l :: r => (.ok (.str l), { s with lines := r }) | [] => (.error (.exc "IndexError" []), s)
    | "_.appendleft(_)", [_, .str l] => (.ok .none, { s with lines := l :: s.lines })
    | "reversed(_)", [.lst l] => (.ok (.lst l.reverse), s)
    | "_(_)", [.clo "stop" [.int i], .str l] => (.ok (.bool (((s.stops[i.toNat]?).map (· l)).getD false)), s)
    | "_.readline()", _ => (.ok s.line.1, s.line.2)
    | "yield _", _ => (.ok .none, s.more)
    | _, _ => (.ok .none, s)
  num _ _ _ := 0
  test _ _ _ := false
  same a b := match a, b with | .obj a, .obj b => a == b | _, _ => false
  isExc _ _ := false
  view _ _ := none
abbrev RW : World (Store Reads) Val := readOut.W

section
variable (self : Val) (s : Reads) (b : List (List Val))
theorem r_call {n : String} (h : n ≠ "iter(_)") (a : List Val) : RW.call n a ⟨s, b⟩ = ((readOut.call n a s).1, ⟨(readOut.call n a s).2, b⟩) := call_eq _ h a s b
theorem r_attr (n : String) (u : Store Reads) : RW.attr n self u = (.ok (readOut.attr n self u.s), u) := rfl
theorem a_lines (u : Store Reads) : RW.attr "_lines" self u = (.ok (.lst (u.s.lines.map .str)), u) := rfl
theorem a_closed (u : Store Reads) : RW.attr "_closed" self u = (.ok (.bool u.s.closed), u) := rfl
theorem a_eof (u : Store Reads) : RW.attr "_eofstack" self u = (.ok (.lst (stopVals u.s.stops.length)), u) := rfl
theorem a_input (u : Store Reads) : RW.attr "_input" self u = (.ok (.obj "_input"), u) := rfl
theorem r_bool (x : Bool) (u : Store Reads) : RW.truth (.bool x) u = (.ok x, u) := rfl
theorem r_nil (u : Store Reads) : RW.truth (.lst (([] : List T).map .str)) u = (.ok false, u) := rfl
theorem r_cons (l : T) (r : List T) (u : Store Reads) : RW.truth (.lst ((l :: r).map .str)) u = (.ok true, u) := rfl
theorem r_pop (o : Val) (l : T) (r : List T) (p : T) (c : Bool) (st : List (T → Bool)) (la : List T) : RW.call "_.popleft()" [o] ⟨⟨l :: r, p, c, st, la⟩, b⟩ = (.ok (.str l), ⟨⟨r, p, c, st, la⟩, b⟩) := by rw [r_call _ _ (by decide)]; simp [readOut]
theorem r_push (o : Val) (l : T) : RW.call "_.appendleft(_)" [o, .str l] ⟨s, b⟩ = (.ok .none, ⟨{ s with lines := l :: s.lines }, b⟩) := by rw [r_call _ _ (by decide)]; simp [readOut]
theorem r_rev (l : List Val) : RW.call "reversed(_)" [.lst l] ⟨s, b⟩ = (.ok (.lst l.reverse), ⟨s, b⟩) := by rw [r_call _ _ (by decide)]; simp [readOut]
theorem r_stop (i : Nat) (l : T) : RW.call "_(_)" [.clo "stop" [.int (i : Nat)], .str l] ⟨s, b⟩ = (.ok (.bool (((s.stops[i]?).map (· l)).getD false)), ⟨s, b⟩) := by rw [r_call _ _ (by decide)]; simp [readOut]
theorem r_line (o : Val) : RW.call "_.readline()" [o] ⟨s, b⟩ = (.ok s.line.1, ⟨s.line.2, b⟩) := by rw [r_call _ _ (by decide)]; simp [readOut]
theorem r_yield (o : Val) : RW.call "yield _" [o] ⟨s, b⟩ = (.ok .none, ⟨s.more, b⟩) := by rw [r_call _ _ (by decide)]; simp [readOut]
/-- The body of `readline` is the step `Reads.line`. -/
theorem readline_computes (n : Nat) (hn : s.stops.length < n) : ∃ b', subReadline RW n self ⟨s, b⟩ = (.ok s.line.1, ⟨s.line.2, b'⟩) := by
  rcases s with ⟨lines, part, closed, stops, later⟩
  unfold subReadline Reads.line
  cases lines with
  | nil =>
    simp only [bind_run, a_lines, a_closed, r_nil, r_bool, ite_true]
    cases closed <;> exact ⟨b, rfl⟩
  | cons l r =>
    simp only [bind_run, a_lines, a_eof, r_cons, r_pop, r_rev, Bool.true_eq_false, ite_false]
    -- the loop
    have loop : ∀ (is : List Nat) (n : Nat) (b : List (List Val)), is.length < n → ∃ b', overE RW n (.lst (is.map fun i => .clo "stop" [.int (i : Nat)])) () (fun _ ateof => do
        if (← asks RW "_(_)" [ateof, .str l]) = true then
          do_ RW "_.appendleft(_)" [← RW.attr "_lines" self, .str l]
          return .inr (RW.s "")
        else return .inl ()) (fun _ => .str l) ⟨⟨r, part, closed, stops, later⟩, b⟩ =
        (.ok (if is.any (fun i => ((stops[i]?).map (· l)).getD false) = true then .str [] else .str l), ⟨if is.any (fun i => ((stops[i]?).map (· l)).getD false) = true then ⟨l :: r, part, closed, stops, later⟩ else ⟨r, part, closed, stops, later⟩, b'⟩) := by
      intro is n b hn
      unfold overE
      rw [bind_run, iter_lst]; dsimp only
      generalize hG : (fun v : Unit => _) = G
      have key : ∀ (is : List Nat) (n : Nat), is.length < n → ∃ b', whileX RW G n () ⟨⟨r, part, closed, stops, later⟩, b ++ [is.map fun i => .clo "stop" [.int (i : Nat)]]⟩ =
          (.ok (if is.any (fun i => ((stops[i]?).map (· l)).getD false) = true then .str [] else .str l), ⟨if is.any (fun i => ((stops[i]?).map (· l)).getD false) = true then ⟨l :: r, part, closed, stops, later⟩ else ⟨r, part, closed, stops, later⟩, b'⟩) := by
        intro is; induction is with
        | nil =>
          intro n hn; obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
          unfold whileX; rw [bind_run, ← hG]; dsimp only; rw [bind_run]
          simp only [List.map_nil, next_nil]; exact ⟨_, rfl⟩
        | cons i is ih =>
          intro n hn; obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
          obtain ⟨b', h⟩ := ih n (by simp at hn; omega)
          unfold whileX
          have hstep : G () ⟨⟨r, part, closed, stops, later⟩, b ++ [(i :: is).map fun i => .clo "stop" [.int (i : Nat)]]⟩ =
              (.ok (if ((stops[i]?).map (· l)).getD false = true then .inr (.str []) else .inl ()), ⟨if ((stops[i]?).map (· l)).getD false = true then ⟨l :: r, part, closed, stops, later⟩ else ⟨r, part, closed, stops, later⟩, b ++ [is.map fun i => .clo "stop" [.int (i : Nat)]]⟩) := by
            rw [← hG]; dsimp only; rw [bind_run]
            simp only [List.map_cons, next_cons]
            simp only [asks, bind_run, r_stop, r_bool]
            cases ((stops[i]?).map (· l)).getD false with
            | false => rfl
            | true => simp only [ite_true, bind_run, do_, a_lines, r_push]; rfl
          rw [bind_run, hstep]
          simp only [List.any_cons]
          rcases Bool.eq_false_or_eq_true (((stops[i]?).map (· l)).getD false) with hc | hc
          · simp only [hc, ite_true, Bool.true_or]; exact ⟨_, rfl⟩
          · simp only [hc, Bool.false_eq_true, ite_false, Bool.false_or]; exact ⟨b', h⟩
      exact key is n hn
    obtain ⟨b', h⟩ := loop (List.range stops.length).reverse n b (by simpa using hn)
    have e : (List.range stops.length).reverse.any (fun i => ((stops[i]?).map (· l)).getD false) = stops.reverse.any (· l) := by
      rw [List.any_reverse, List.any_reverse, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨i, hi, h⟩; rw [List.mem_range] at hi; rw [List.getElem?_eq_getElem hi] at h; exact ⟨_, List.getElem_mem hi, h⟩
      · rintro ⟨f, hf, h⟩; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf; exact ⟨i, List.mem_range.2 hi, by rw [List.getElem?_eq_getElem hi]; exact h⟩
    rw [e] at h
    rw [List.map_reverse] at h
    refine ⟨b', h.trans ?_⟩
    split <;> rfl
end

/-- All that is still to be read: the lines on the list, and those of the rest of the text, fed or not -/
def Reads.rest (s : Reads) : List T := s.lines ++ linesOf (s.part ++ s.later.flatten)
/-- After `close` nothing is kept back. -/
def Reads.Fine (s : Reads) : Prop := s.closed = true → s.part = [] ∧ s.later = []
theorem more_rest (s : Reads) : s.more.rest = s.rest ∧ (s.Fine → s.more.Fine) ∧ s.more.stops = s.stops := by
  rcases s with ⟨lines, part, closed, stops, later⟩
  cases closed with
  | true => exact ⟨rfl, id, rfl⟩
  | false => cases later with
    | nil => exact ⟨by simp [Reads.more, Reads.rest, linesOf], fun _ _ => ⟨rfl, rfl⟩, rfl⟩
    | cons d r =>
      refine ⟨?_, fun _ h => by simp [Reads.more] at h, rfl⟩
      simp only [Reads.more, Reads.rest, Bool.false_eq_true, ite_false, List.flatten_cons, List.append_assoc]
      rw [← cut_lines, List.append_assoc]
/-- One read of the parser. For every state of the buffer, every text fed so far and every way to cut the rest of the text into pieces: it gives the next line of the whole text, and exactly this line is gone; at the end of the text, or if a matcher of `_eofstack` takes the line, it gives '' and nothing is gone. -/
def ReadIsOfTheText : Prop := ∀ (self : Val) (s : Reads) (n : Nat) (b : List (List Val)), s.Fine → s.later.length + 2 < n →
  ∃ (l : T) (s' : Reads), readOn RW n self ⟨s, b⟩ = (.ok (.str l), ⟨s', b⟩) ∧ s'.Fine ∧ s'.stops = s.stops ∧
    match s.rest with
    | [] => l = [] ∧ s'.rest = []
    | x :: r => if s.stops.any (· x) = true then l = [] ∧ s'.rest = x :: r else l = x ∧ s'.rest = r
theorem readIsOfTheText_proven : ReadIsOfTheText := by
  intro self s n b hf hn
  unfold readOn
  generalize hG : (fun _ : Unit => _) = G
  have step : ∀ (s : Reads), G () ⟨s, b⟩ = if s.lines = [] ∧ s.closed = false then (.ok (.inl ()), ⟨s.more, b⟩) else (.ok (.inr s.line.1), ⟨s.line.2, b⟩) := by
    intro s; rw [← hG]; dsimp only
    simp only [bind_run, a_input, r_line]
    rcases s with ⟨lines, part, closed, stops, later⟩
    cases lines with
    | nil =>
      cases closed with
      | true => rfl
      | false =>
        have hs : RW.same (Reads.line ⟨[], part, false, stops, later⟩).1 (need RW) = true := rfl
        rw [if_pos hs, if_pos (show ([] : List T) = [] ∧ false = false from ⟨rfl, rfl⟩)]
        simp only [bind_run, do_, Reads.line, r_yield]; rfl
    | cons l r =>
      have hs : RW.same (Reads.line ⟨l :: r, part, closed, stops, later⟩).1 (need RW) = false := by unfold Reads.line; dsimp only; split <;> rfl
      rw [if_neg (by rw [hs]; simp), if_neg (show ¬((l :: r) = [] ∧ closed = false) by simp)]; rfl
  have main : ∀ (k n : Nat) (s : Reads), s.later.length + (if s.closed = true then 0 else 1) ≤ k → k < n → s.Fine → ∃ (l : T) (s' : Reads), whileX RW G n () ⟨s, b⟩ = (.ok (.str l), ⟨s', b⟩) ∧ s'.Fine ∧ s'.stops = s.stops ∧
      match s.rest with
      | [] => l = [] ∧ s'.rest = []
      | x :: r => if s.stops.any (· x) = true then l = [] ∧ s'.rest = x :: r else l = x ∧ s'.rest = r := by
    have done : ∀ (s : Reads), ¬(s.lines = [] ∧ s.closed = false) → s.Fine → ∃ l, s.line.1 = .str l ∧ s.line.2.Fine ∧ s.line.2.stops = s.stops ∧
        match s.rest with
        | [] => l = [] ∧ s.line.2.rest = []
        | x :: r => if s.stops.any (· x) = true then l = [] ∧ s.line.2.rest = x :: r else l = x ∧ s.line.2.rest = r := by
      intro s h hf
      rcases s with ⟨lines, part, closed, stops, later⟩
      cases lines with
      | nil =>
        have hc : closed = true := by simpa using h
        subst hc
        obtain ⟨h1, h2⟩ := hf rfl
        simp only at h1 h2; subst h1; subst h2
        exact ⟨[], rfl, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      | cons x r =>
        unfold Reads.line; dsimp only [Reads.rest, List.cons_append]
        rw [List.any_reverse]
        cases stops.any (· x) with
        | true => exact ⟨[], rfl, hf, rfl, rfl, rfl⟩
        | false => exact ⟨x, rfl, hf, rfl, rfl, rfl⟩
    intro k; induction k with
    | zero =>
      intro n s hk hn hf; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h : ¬(s.lines = [] ∧ s.closed = false) := by intro h; rw [h.2] at hk; simp at hk
      obtain ⟨l, h1, h2, h3, h4⟩ := done s h hf
      exact ⟨l, s.line.2, by unfold whileX; rw [bind_run, step, if_neg h, h1]; rfl, h2, h3, h4⟩
    | succ k ih =>
      intro n s hk hn hf; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      by_cases h : s.lines = [] ∧ s.closed = false
      · obtain ⟨m1, m2, m3⟩ := more_rest s
        obtain ⟨l, s', h1, h2, h3, h4⟩ := ih n s.more (by
          rw [h.2] at hk
          rcases s with ⟨lines, part, closed, stops, later⟩
          simp only at h hk; obtain ⟨rfl, rfl⟩ := h
          cases later with
          | nil => simp [Reads.more]
          | cons d r => simp [Reads.more] at hk ⊢; omega) (by omega) (m2 hf)
        rw [m1, m3] at h4
        exact ⟨l, s', by unfold whileX; rw [bind_run, step, if_pos h]; exact h1, h2, h3.trans m3, h4⟩
      · obtain ⟨l, h1, h2, h3, h4⟩ := done s h hf
        exact ⟨l, s.line.2, by unfold whileX; rw [bind_run, step, if_neg h, h1]; rfl, h2, h3, h4⟩
  exact main (s.later.length + 1) n s (by split <;> omega) (by omega) hf
/-- The body of `readline` does what the step `Reads.line` says, and with this step each read is of the whole text. -/
def ReadLaw : Prop := (∀ (self : Val) (s : Reads) (b : List (List Val)) (n : Nat), s.stops.length < n → ∃ b', subReadline RW n self ⟨s, b⟩ = (.ok s.line.1, ⟨s.line.2, b'⟩)) ∧ ReadIsOfTheText
theorem readLaw_proven : ReadLaw := ⟨readline_computes, readIsOfTheText_proven⟩
end PyLean.CoreLibs.EmailMod
