import PyLean.CoreLibs.SubprocMod.FlagsSpec
import PyLean.CoreLibs.EmailMod.LawWorld

/-!
`list2cmdline` is undone by the rules that its docstring names, those of the C runtime of Microsoft. The parser here is written from the five rules, not from the body.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SubprocMod

/-- What the parser has: the arguments that are done, the one that it is in, whether it is in one, whether a quotation mark is open, and the backslashes that it has just read -/
structure PS where
  done : List Txt
  cur : Txt
  on : Bool
  q : Bool
  bs : Nat
  deriving DecidableEq, Repr
/-- One character. Rule 1: a blank or a tab outside of quotation marks ends an argument. Rule 2: a quotation mark opens and closes, and is no part of the text. Rule 3 and 5: before a quotation mark two backslashes are one, and a single one that is left makes the mark a part of the text. Rule 4: any other backslash is a part of the text. -/
def PS.step (p : PS) (c : Nat) : PS :=
  if c = 92 then { p with bs := p.bs + 1, on := true }
  else if c = 34 then
    if p.bs % 2 = 1 then { p with cur := p.cur ++ List.replicate (p.bs / 2) 92 ++ [34], on := true, bs := 0 }
    else { p with cur := p.cur ++ List.replicate (p.bs / 2) 92, on := true, q := !p.q, bs := 0 }
  else if (c = 32 ∨ c = 9) ∧ p.q = false then
    if p.on = true then { done := p.done ++ [p.cur ++ List.replicate p.bs 92], cur := [], on := false, q := false, bs := 0 } else p
  else { p with cur := p.cur ++ List.replicate p.bs 92 ++ [c], on := true, bs := 0 }
def PS.finish (p : PS) : List Txt := if p.on = true then p.done ++ [p.cur ++ List.replicate p.bs 92] else p.done
/-- The arguments of a command line by the five rules -/
def msParse (line : Txt) : List Txt := (line.foldl PS.step ⟨[], [], false, false, 0⟩).finish

theorem step_bs (m : Nat) (p : PS) : (List.replicate m 92).foldl PS.step p = { p with bs := p.bs + m, on := p.on || decide (0 < m) } := by
  induction m generalizing p with
  | zero => cases p; simp
  | succ m ih => rw [List.replicate_succ, List.foldl_cons, ih]; simp [PS.step]; omega
/-- What holds after the characters `t` of an argument: `x` is `result` and `bs_buf` -/
structure Mid (done : List Txt) (q : Bool) (s0 : PS) (t : Txt) (x : Txt × Txt) : Prop where
  run : ∃ cur on, x.1.foldl PS.step s0 = ⟨done, cur, on, q, 0⟩ ∧ t = cur ++ x.2 ∧ (on = true ∨ (cur = [] ∧ q = false))
  buf : x.2 = List.replicate x.2.length 92
theorem mid_step {done : List Txt} {q : Bool} {s0 : PS} {t : Txt} {x : Txt × Txt} (I : Mid done q s0 t x) {c : Nat} (hc : q = true ∨ (c ≠ 32 ∧ c ≠ 9)) : Mid done q s0 (t ++ [c]) (cmdChar x c) := by
  obtain ⟨⟨cur, on, h1, h2, h3⟩, hb⟩ := I
  obtain ⟨r, b⟩ := x
  dsimp only at h1 h2 hb
  unfold cmdChar; dsimp only
  by_cases c1 : c = 92
  · rw [ite_eq_left c1]; refine ⟨⟨cur, on, h1, by rw [h2, List.append_assoc], h3⟩, ?_⟩
    dsimp only; subst c1; rw [List.length_append, List.length_singleton, List.replicate_succ', ← hb]
  · rw [ite_eq_right c1]
    by_cases c2 : c = 34
    · rw [ite_eq_left c2]; subst c2
      refine ⟨⟨t ++ [34], true, ?_, by simp, Or.inl rfl⟩, rfl⟩
      have e : r ++ List.replicate (b.length * 2) 92 ++ [92, 34] = r ++ List.replicate (b.length * 2 + 1) 92 ++ [34] := by
        rw [List.replicate_succ']; simp
      rw [e, List.foldl_append, List.foldl_append, h1, step_bs]
      simp only [List.foldl_cons, List.foldl_nil, PS.step, Nat.zero_add]
      rw [ite_eq_right (by decide), ite_eq_left trivial, ite_eq_left (by omega)]
      have : (b.length * 2 + 1) / 2 = b.length := by omega
      rw [this, ← hb, h2]
    · rw [ite_eq_right c2]
      refine ⟨⟨t ++ [c], true, ?_, by simp, Or.inl rfl⟩, rfl⟩
      dsimp only
      rw [List.foldl_append, List.foldl_append, h1]
      conv => lhs; rw [hb, step_bs]
      simp only [List.foldl_cons, List.foldl_nil, PS.step, Nat.zero_add]
      have w : ¬((c = 32 ∨ c = 9) ∧ q = false) := by
        rintro ⟨a, b⟩; rcases hc with h | h
        · rw [h] at b; cases b
        · exact a.elim h.1 h.2
      rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right w, ← hb, h2]
theorem mid_all {done : List Txt} {q : Bool} {s0 : PS} (u : Txt) {t : Txt} {x : Txt × Txt} (I : Mid done q s0 t x) (hc : q = true ∨ (∀ c ∈ u, c ≠ 32 ∧ c ≠ 9)) : Mid done q s0 (t ++ u) (u.foldl cmdChar x) := by
  induction u generalizing t x with
  | nil => simpa using I
  | cons c u ih =>
    have := ih (mid_step I (c := c) (hc.imp id fun h => h c (by simp))) (hc.imp id fun h d hd => h d (by simp [hd]))
    simpa using this
theorem cmdChar_pre (u : Txt) (r r' b : Txt) : u.foldl cmdChar (r ++ r', b) = (r ++ (u.foldl cmdChar (r', b)).1, (u.foldl cmdChar (r', b)).2) := by
  induction u generalizing r' b with
  | nil => rfl
  | cons c u ih =>
    simp only [List.foldl_cons]
    have : cmdChar (r ++ r', b) c = (r ++ (cmdChar (r', b) c).1, (cmdChar (r', b) c).2) := by
      unfold cmdChar; dsimp only
      by_cases c1 : c = 92
      · simp [c1]
      · by_cases c2 : c = 34 <;> simp [c1, c2]
    rw [this, ih]
/-- The text that one argument adds, without the blank -/
def enc (t : Txt) : Txt :=
  let p := t.foldl cmdChar ([], [])
  if needQuote t = true then 34 :: (p.1 ++ p.2 ++ p.2 ++ [34]) else p.1 ++ p.2
theorem cmdArg_eq (r t : Txt) : cmdArg r t = (if r = [] then [] else r ++ [32]) ++ enc t := by
  unfold cmdArg enc; dsimp only
  have h (y : Txt) := cmdChar_pre t y [] []
  simp only [List.append_nil] at h
  have e : (if r = [] then r else r ++ [32]) = (if r = [] then [] else r ++ [32]) := by split <;> simp_all
  by_cases n : needQuote t = true
  · rw [ite_eq_left n, ite_eq_left n, ite_eq_left n, e, h]; simp
  · rw [ite_eq_right n, ite_eq_right n, ite_eq_right n, e, h]; simp
theorem enc_ne (t : Txt) : enc t ≠ [] := by
  unfold enc; dsimp only; split
  · simp
  · rename_i n
    intro h
    have I : Mid [] false ⟨[], [], false, false, 0⟩ t (t.foldl cmdChar ([], [])) := by
      have := mid_all (done := []) (q := false) (s0 := ⟨[], [], false, false, 0⟩) t (t := []) (x := ([], [])) ⟨⟨[], false, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩, rfl⟩ (Or.inr (by
        intro c hc; simp only [needQuote, Bool.or_eq_true, List.contains_iff_mem, not_or] at n
        exact ⟨fun e => n.1.1 (e ▸ hc), fun e => n.1.2 (e ▸ hc)⟩))
      simpa using this
    obtain ⟨⟨cur, on, h1, h2, -⟩, -⟩ := I
    rw [List.append_eq_nil_iff] at h
    rw [h.1] at h1; rw [h.2] at h2
    have : cur = [] := by simpa using (congrArg PS.cur h1).symm
    rw [this] at h2
    simp [needQuote, h2] at n
/-- An argument is read back: with the state between two arguments, the text for `t` leaves the parser in or at the end of an argument with the text `t`. -/
theorem enc_read (done : List Txt) (t : Txt) : ∃ cur bs, (enc t).foldl PS.step ⟨done, [], false, false, 0⟩ = ⟨done, cur, true, false, bs⟩ ∧ cur ++ List.replicate bs 92 = t := by
  by_cases n : needQuote t = true
  · have I := mid_all (done := done) (q := true) (s0 := ⟨done, [], true, true, 0⟩) t (t := []) (x := ([], [])) ⟨⟨[], true, rfl, rfl, Or.inl rfl⟩, rfl⟩ (Or.inl rfl)
    obtain ⟨⟨cur, on, h1, h2, h3⟩, hb⟩ := I
    have on1 : on = true := h3.elim id fun h => by cases h.2
    subst on1
    refine ⟨t, 0, ?_, by simp⟩
    unfold enc; dsimp only; rw [ite_eq_left n, List.foldl_cons]
    have : PS.step ⟨done, [], false, false, 0⟩ 34 = ⟨done, [], true, true, 0⟩ := by simp [PS.step]
    rw [this]
    generalize List.foldl cmdChar ([], []) t = x at *
    obtain ⟨r, b⟩ := x
    dsimp only at *
    have e : r ++ b ++ b ++ [34] = r ++ List.replicate (b.length + b.length) 92 ++ [34] := by rw [← List.replicate_append_replicate, ← hb]; simp
    rw [e, List.foldl_append, List.foldl_append, h1, step_bs]
    simp only [List.foldl_cons, List.foldl_nil, PS.step, Nat.zero_add]
    rw [ite_eq_right (by decide), ite_eq_left trivial, ite_eq_right (by omega)]
    have : (b.length + b.length) / 2 = b.length := by omega
    rw [this, ← hb, ← h2]; simp
  · have I := mid_all (done := done) (q := false) (s0 := ⟨done, [], false, false, 0⟩) t (t := []) (x := ([], [])) ⟨⟨[], false, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩, rfl⟩ (Or.inr (by
      intro c hc; simp only [needQuote, Bool.or_eq_true, List.contains_iff_mem, not_or] at n
      exact ⟨fun e => n.1.1 (e ▸ hc), fun e => n.1.2 (e ▸ hc)⟩))
    obtain ⟨⟨cur, on, h1, h2, h3⟩, hb⟩ := I
    have ne := enc_ne t
    unfold enc at ne ⊢; dsimp only at ne ⊢; rw [ite_eq_right n] at ne ⊢
    have tne : t ≠ [] := by intro h; simp [needQuote, h] at n
    generalize List.foldl cmdChar ([], []) t = x at *
    obtain ⟨r, b⟩ := x
    dsimp only at *
    simp only [List.nil_append] at h2
    refine ⟨cur, b.length, ?_, by rw [← hb, h2]⟩
    rw [List.foldl_append, h1]
    conv => lhs; rw [hb, step_bs]
    simp only [Nat.zero_add, PS.mk.injEq, true_and, and_true]
    rcases h3 with h3 | h3
    · simp [h3]
    · have : b ≠ [] := by intro h; rw [h3.1, h] at h2; exact tne h2
      simp [List.length_pos_iff.mpr this]
theorem cmdLine_read (l : List Txt) : ∀ (r : Txt) (d : List Txt), (r = [] ∧ d = []) ∨ (r ≠ [] ∧ ∃ d' cur bs, r.foldl PS.step ⟨[], [], false, false, 0⟩ = ⟨d', cur, true, false, bs⟩ ∧ d' ++ [cur ++ List.replicate bs 92] = d) →
    msParse (l.foldl cmdArg r) = d ++ l := by
  induction l with
  | nil =>
    intro r d h
    rcases h with ⟨h, h'⟩ | ⟨-, d', cur, bs, h1, h2⟩
    · subst h h'; rfl
    · simp only [List.foldl_nil, msParse, h1, PS.finish, if_true, h2, List.append_nil]
  | cons t l ih =>
    intro r d h
    rw [List.foldl_cons, ih (cmdArg r t) (d ++ [t]) ?_]
    · simp
    refine Or.inr ⟨by rw [cmdArg_eq]; intro e; exact enc_ne t (List.append_eq_nil_iff.mp e).2, ?_⟩
    obtain ⟨cur', bs', g1, g2⟩ := enc_read d t
    refine ⟨d, cur', bs', ?_, by rw [g2]⟩
    rw [cmdArg_eq, List.foldl_append, ← g1]
    congr 1
    rcases h with ⟨h, h'⟩ | ⟨h, d', cur, bs, h1, h2⟩
    · subst h h'; rfl
    · rw [ite_eq_right h, List.foldl_append, h1]; simp only [List.foldl_cons, List.foldl_nil, PS.step]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by simp), ite_eq_left trivial, h2]
/-- For all lists of texts -/
theorem msParse_cmdLine (l : List Txt) : msParse (cmdLine l) = l := by
  have := cmdLine_read l [] [] (Or.inl ⟨rfl, rfl⟩)
  simpa [cmdLine] using this

open PyLean PyLean.TextLibs.Sh PyLean.CoreLibs.EmailMod
/-- The body of `list2cmdline` gives `cmdLine`, where `os.fsdecode` gives each text as it is. -/
theorem listToCmdline_eq {S : Type} (E : Out' S) (hf : ∀ (t : Txt) (s : S), E.call "os.fsdecode(_)" [.str t] s = (.ok (.str t), s)) (l : List Txt) {n : Nat} (hn : l.length < n) (s : S) :
    (listToCmdline E.W n (.lst (l.map .str)) ⟨s, []⟩).1 = .ok (.str (cmdLine l)) := by
  have hb : ∀ (b : Txt) (x : Val) (u : Store S), x ∈ l.map Val.str → (do let x ← E.W.call "os.fsdecode(_)" [x]; let t ← E.W.text x; return cmdArg b t : LM S Txt) u = (.ok (match x with | .str t => cmdArg b t | _ => b), u) := by
    intro b x u hx
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨s, i⟩ := u
    simp only [PyLean.CoreLibs.Cli.bind_run, call_eq E (by decide : "os.fsdecode(_)" ≠ "iter(_)"), hf]
    rfl
  have := over_pure (E := E) hb (by simpa using hn) (iter_lst E (l.map .str) s []) ([] : Txt)
  unfold listToCmdline
  rw [PyLean.CoreLibs.Cli.bind_run, this]
  simp only [List.foldl_map]
  rfl
/-- `list2cmdline` is undone by the five rules of its docstring. -/
def ListToCmdlineBack : Prop := ∀ {S : Type} (E : Out' S), (∀ (t : Txt) (s : S), E.call "os.fsdecode(_)" [.str t] s = (.ok (.str t), s)) → ∀ (l : List Txt) (n : Nat) (s : S), l.length < n →
  ∃ line, (listToCmdline E.W n (.lst (l.map .str)) ⟨s, []⟩).1 = .ok (.str line) ∧ msParse line = l
theorem listToCmdlineBack_proven : ListToCmdlineBack := fun E hf l _ s hn => ⟨cmdLine l, listToCmdline_eq E hf l hn s, msParse_cmdLine l⟩
/-- An encoder that leaves the backslashes at the end of a quoted text as they are does not have this. -/
def cmdArgBad (r t : Txt) : Txt := (if r = [] then [] else r ++ [32]) ++ (let p := t.foldl cmdChar ([], []); if needQuote t = true then 34 :: (p.1 ++ p.2 ++ [34]) else p.1 ++ p.2)
theorem listToCmdlineBack_wrong1 : ¬∀ l : List Txt, msParse (l.foldl cmdArgBad []) = l := fun h => absurd (h [[32, 92], [97]]) (by decide)
/-- Nor one that puts quotation marks only round texts with a blank -/
def cmdArgBare (r t : Txt) : Txt := (if r = [] then [] else r ++ [32]) ++ (let p := t.foldl cmdChar ([], []); if t.contains 32 = true then 34 :: (p.1 ++ p.2 ++ p.2 ++ [34]) else p.1 ++ p.2)
theorem listToCmdlineBack_wrong2 : ¬∀ l : List Txt, msParse (l.foldl cmdArgBare []) = l := fun h => absurd (h [[]]) (by decide)
end PyLean.CoreLibs.SubprocMod
