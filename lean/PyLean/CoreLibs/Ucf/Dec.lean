import PyLean.CoreLibs.Ucf.Order
import PyLean.CoreLibs.Ucd.Proofs

/-! nfd_nfkd(): the stack gives the full decomposition, the runs are put in order, and the memory is tidy. -/

namespace PyLean.CoreLibs.Ucf
open PyLean.CoreLibs PyLean.CoreLibs.Loop

/-! The log -/
def Honest (W : Env) (log : List Ev) : Prop := ∀ p e q b, log = p ++ e :: q → e.answer = some b → b = W p e.granted
/-- What is known of a log while all was granted, and at the end -/
structure Logs (W : Env) (log : List Ev) (h : Held) (b : Bool) : Prop where
  held : heldAfter ⟨false, false, false⟩ log = some h
  honest : Honest W log
  asked : ∃ n, log.filterMap Ev.answer = List.replicate n true ++ (if b then [] else [false])
theorem honest_add {W : Env} {log : List Ev} {e : Ev} (h : Honest W log) (k : ∀ b, e.answer = some b → b = W log e.granted) : Honest W (log ++ [e]) := by
  intro p x q b eq a
  rcases List.eq_nil_or_concat q with r | ⟨q', y, r⟩
  · subst r
    have := List.append_inj' eq (by simp)
    obtain ⟨c, d⟩ := this; injection d with d; subst c d; exact k b a
  · rw [List.concat_eq_append] at r; subst r
    have : log ++ [e] = (p ++ x :: q') ++ [y] := by rw [eq]; simp
    exact h p x q' b (List.append_inj' this (by simp)).1 a
theorem holding_add {log : List Ev} {h a b : Held} {e : Ev} (x : heldAfter h log = some a) (y : a.after e = some b) : heldAfter h (log ++ [e]) = some b := by
  unfold heldAfter at *; rw [List.foldlM_append, x]; simp [y]
/-- Something is given back. -/
theorem Logs.give {W : Env} {log : List Ev} {h h' : Held} {b : Bool} (x : Logs W log h b) (e : Ev) (n : e.answer = none) (y : h.after e = some h') : Logs W (log ++ [e]) h' b :=
  ⟨holding_add x.held y, honest_add x.honest (by rw [n]; simp), by obtain ⟨m, k⟩ := x.asked; exact ⟨m, by rw [List.filterMap_append, k]; simp [n]⟩⟩
/-- Something is asked for. -/
theorem Logs.ask {W : Env} {log : List Ev} {h : Held} (x : Logs W log h true) (e : Bool → Ev) (n : ∀ b, (e b).answer = some b) (g : ∀ b, (e b).granted = e true) (h' : Held) (y : h.after (e (W log (e true))) = some h') : Logs W (ask W log e).2 h' (ask W log e).1 := by
  refine ⟨holding_add x.held y, honest_add x.honest ?_, ?_⟩
  · intro b a; rw [n] at a; injection a with a; rw [g]; exact a.symm
  · obtain ⟨m, k⟩ := x.asked
    show ∃ n, (log ++ [e (W log (e true))]).filterMap Ev.answer = List.replicate n true ++ (if W log (e true) then [] else [false])
    rw [List.filterMap_append, k]
    cases W log (e true)
    · exact ⟨m, by simp [n]⟩
    · exact ⟨m + 1, by simp [n, List.replicate_succ']⟩
def NoStr (log : List Ev) : Prop := ∀ s, Ev.str s false ∉ log
theorem NoStr.add {log : List Ev} (h : NoStr log) {e : Ev} (k : ∀ s, e ≠ .str s false) : NoStr (log ++ [e]) := by
  intro s m; rw [List.mem_append, List.mem_singleton] at m; exact m.elim (h s) fun z => k s z.symm
/-- A failure -/
def Failed (W : Env) (e : Fail) (log : List Ev) : Prop := Logs W log ⟨false, false, false⟩ false ∧ (e = .str ↔ ∃ s, Ev.str s false ∈ log)

/-! One code -/
variable (D : Db) (self : Self) (k : Bool)
theorem record_eq (c : Nat) : Ucd.decompRecord D.T (changesOf self) c = (let i := if Ucd.older (changesOf self) c (fun _ => 255) 1 = 0 then 0 else Ucd.place D.T.decompIndex1 D.T.decompIndex2 c; (i + 1, D.T.decompData i % 256, D.T.decompData i / 256)) := Ucd.law.decompRecord D.T (changesOf self) c
theorem push_eq (index n : Nat) (st : List Nat) : pushAll D index n st = ((List.range n).map fun j => D.T.decompData (index + j)) ++ st := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => rw [pushAll, ih, List.range_succ]; simp
theorem code_hangul (s : St) (l v t : Nat) (hl : l < 19) (hv : v < 21) (ht : t < 28) : decCode D self k s (syllable l v t) = (jamo l v t).foldl St.write s := by
  have e : syllable l v t - 0xAC00 = (l * 21 + v) * 28 + t := by unfold syllable; omega
  unfold decCode
  rw [if_pos (by unfold syllable; omega), e]
  have a : ((l * 21 + v) * 28 + t) / 588 = l := by omega
  have b : ((l * 21 + v) * 28 + t) % 588 / 28 = v := by omega
  have c : ((l * 21 + v) * 28 + t) % 28 = t := by omega
  simp only [a, b, c]
  unfold jamo
  by_cases z : t = 0
  · simp [z]
  · rw [if_pos (by omega), if_neg z]; rfl
theorem code_other (s : St) (c : Nat) (h : ¬ Hangul c) : decCode D self k s c =
    if corrected self c ≠ 0 then { s with stack := corrected self c :: s.stack }
    else match mapping D self k c with | none => s.write c | some m => { s with stack := m ++ s.stack } := by
  unfold decCode
  rw [if_neg (by unfold Hangul at h; omega)]
  show (if corrected self c ≠ 0 then _ else _) = _
  by_cases z : corrected self c = 0
  · simp only [z, ne_eq, not_true_eq_false, if_false]
    rw [record_eq]
    unfold mapping
    generalize (if Ucd.older (changesOf self) c (fun _ => 255) 1 = 0 then 0 else Ucd.place D.T.decompIndex1 D.T.decompIndex2 c) = i
    dsimp only
    by_cases q : D.T.decompData i / 256 = 0 ∨ (D.T.decompData i % 256 ≠ 0 ∧ k = false)
    · rw [if_pos q, if_pos q]
    · rw [if_neg q, if_neg q, push_eq]
  · simp only [ne_eq, z, not_false_eq_true, if_true]; rfl
theorem hangul_form {c : Nat} (h : Hangul c) : ∃ l v t, l < 19 ∧ v < 21 ∧ t < 28 ∧ c = syllable l v t := by
  unfold Hangul at h
  exact ⟨(c - 0xAC00) / 588, (c - 0xAC00) % 588 / 28, (c - 0xAC00) % 28, by omega, by omega, by omega, by unfold syllable; omega⟩
theorem write_data (l : List Nat) (s : St) : (l.foldl St.write s).data = s.data ++ l ∧ (l.foldl St.write s).stack = s.stack ∧ (l.foldl St.write s).rest = s.rest ∧ (l.foldl St.write s).log = s.log ∧ (l.foldl St.write s).size = s.size ∧ (l.foldl St.write s).space = s.space - l.length := by
  induction l generalizing s with
  | nil => simp
  | cons c l ih =>
    obtain ⟨a, b, c', d, e, f⟩ := ih (s.write c)
    rw [List.foldl_cons]
    refine ⟨by rw [a]; simp [St.write], b, c', d, e, ?_⟩
    rw [f]; simp [St.write]; omega
theorem write_over (l : List Nat) (s : St) (h : s.over = false) (k : s.data.length + l.length ≤ s.size) : (l.foldl St.write s).over = false := by
  induction l generalizing s with
  | nil => exact h
  | cons c l ih =>
    rw [List.foldl_cons]
    rw [List.length_cons] at k
    exact ih (s.write c) (by simp [St.write, h]; omega) (by simp [St.write]; omega)

/-! The loop -/
/-- While the loop runs: the buffer has room for what is in it, and nothing was written beyond it. -/
structure Running (W : Env) (s : St) : Prop where
  over : s.over = false
  room : (s.data.length : Int) + s.space = s.size
  space : 0 ≤ s.space
  logs : Logs W s.log ⟨true, false, false⟩ true
  noStr : NoStr s.log
variable (W : Env)
/-- A turn with a code on the stack: no memory, or what decCode makes of the same text with room for three -/
theorem turn_code (s : St) (c : Nat) (st : List Nat) (h : s.stack = c :: st) :
    (∃ e, decTurn W D self k s = .inr (false, e) ∧ (Running W s → e.over = false ∧ Failed W .memory e.log)) ∨
    ∃ s', decTurn W D self k s = .inl (decCode D self k s' c) ∧ s'.stack = st ∧ s'.rest = s.rest ∧ s'.data = s.data ∧ (Running W s → Running W s' ∧ 3 ≤ s'.space) := by
  unfold decTurn
  rw [h]
  dsimp only
  by_cases q : s.space < 3
  · rw [if_pos q]
    have l (r : Running W s) := r.logs.ask (.grow (s.size + 10)) (fun _ => rfl) (fun _ => rfl) ⟨true, false, false⟩ rfl
    have n (r : Running W s) : NoStr (ask W s.log (.grow (s.size + 10))).2 := r.noStr.add (by simp)
    cases a : ask W s.log (.grow (s.size + 10)) with
    | mk ok log' =>
      rw [a] at l n
      dsimp only at l n ⊢
      cases ok with
      | false =>
        left
        refine ⟨_, rfl, fun r => ⟨r.over, (l r).give .freeOut rfl rfl, ?_⟩⟩
        have := (n r).add (e := .freeOut) (by simp)
        exact ⟨fun h => by simp at h, fun ⟨x, h⟩ => absurd h (this x)⟩
      | true =>
        right
        refine ⟨_, rfl, rfl, rfl, rfl, fun r => ⟨⟨r.over, ?_, ?_, l r, n r⟩, ?_⟩⟩
        · have := r.room; simp; omega
        · have := r.space; simp; omega
        · have := r.space; simp; omega
  · rw [if_neg q]
    exact .inr ⟨_, rfl, rfl, rfl, rfl, fun r => ⟨⟨r.over, r.room, r.space, r.logs, r.noStr⟩, by simp; omega⟩⟩
theorem running_code (s : St) (c : Nat) (r : Running W s) (h : 3 ≤ s.space) : Running W (decCode D self k s c) := by
  have w (l : List Nat) (n : l.length ≤ 3) : Running W (l.foldl St.write s) := by
    obtain ⟨a, _, _, d, e, f⟩ := write_data l s
    have := r.room
    exact ⟨write_over l s r.over (by omega), by rw [a, e, f, List.length_append]; omega, by rw [f]; omega, by rw [d]; exact r.logs, by rw [d]; exact r.noStr⟩
  by_cases q : Hangul c
  · obtain ⟨l, v, t, a, b, d, rfl⟩ := hangul_form q
    rw [code_hangul D self k s l v t a b d]; exact w _ (by unfold jamo; split <;> simp)
  · rw [code_other D self k s c q]
    split
    · exact ⟨r.over, r.room, r.space, r.logs, r.noStr⟩
    · split
      · exact w [c] (by simp)
      · exact ⟨r.over, r.room, r.space, r.logs, r.noStr⟩
/-- The end of the loop -/
theorem dec_law (s : St) (b : Bool) (e : St) (h : Runs (decTurn W D self k) s (b, e)) (r : Running W s) :
    (b = true ∧ Running W e ∧ ∃ l, Full D self k (s.stack ++ s.rest) l ∧ e.data = s.data ++ l) ∨ (b = false ∧ e.over = false ∧ Failed W .memory e.log) := by
  generalize x : (b, e) = y at h
  induction h with
  | @stop s y h =>
    subst x
    cases q : s.stack with
    | nil =>
      unfold decTurn at h; rw [q] at h; dsimp only at h
      cases p : s.rest with
      | nil => rw [p] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨rfl, r, [], .nil, by simp⟩
      | cons c l => rw [p] at h; simp at h
    | cons c st =>
      rcases turn_code D self k W s c st q with ⟨e', a, f⟩ | ⟨s', a, _⟩
      · rw [a] at h; injection h with h; injection h with h1 h2; subst h1 h2; exact .inr ⟨rfl, f r⟩
      · rw [a] at h; simp at h
  | @again s t y h g ih =>
    cases q : s.stack with
    | nil =>
      unfold decTurn at h; rw [q] at h; dsimp only at h
      cases p : s.rest with
      | nil => rw [p] at h; simp at h
      | cons c l =>
        rw [p] at h; simp at h; subst h
        exact ih ⟨r.over, r.room, r.space, r.logs, r.noStr⟩ x
    | cons c st =>
      rcases turn_code D self k W s c st q with ⟨e', a, f⟩ | ⟨s', a, h1, h2, h3, h4⟩
      · rw [a] at h; simp at h
      · rw [a] at h; injection h with h; subst h
        obtain ⟨r1, r2⟩ := h4 r
        rcases ih (running_code D self k W s' c r1 r2) x with ⟨u1, u2, l, u3, u4⟩ | u
        · left
          refine ⟨u1, u2, ?_⟩
          by_cases z : Hangul c
          · obtain ⟨a', b', t', ha, hb, ht, rfl⟩ := hangul_form z
            rw [code_hangul D self k s' _ _ _ ha hb ht] at u3 u4
            obtain ⟨w1, w2, w3, _⟩ := write_data (jamo a' b' t') s'
            rw [w2, w3, h1, h2] at u3; rw [w1, h3] at u4
            exact ⟨_, .hangul ha hb ht u3, by rw [u4]; simp⟩
          · rw [code_other D self k s' c z] at u3 u4
            by_cases w : corrected self c = 0
            · simp only [w, ne_eq, not_true_eq_false, if_false] at u3 u4
              cases m : mapping D self k c with
              | none => rw [m] at u3 u4; simp only [St.write, h1, h2, h3] at u3 u4; exact ⟨_, .stays z w m u3, by rw [u4]; simp⟩
              | some m' => rw [m] at u3 u4; simp only [h1, h2, h3, List.append_assoc] at u3 u4; exact ⟨_, .maps z w m u3, u4⟩
            · simp only [ne_eq, w, not_false_eq_true, if_true, h1, h2, h3] at u3 u4
              exact ⟨_, .change z w u3, u4⟩
        · exact .inr u
theorem dec_ends {x l : List Nat} (h : Full D self k x l) : ∀ s : St, s.stack ++ s.rest = x → ∃ r, Runs (decTurn W D self k) s r := by
  -- a first character on the stack or in the input
  have first (c : Nat) (rest : List Nat) (go : ∀ s' : St, s'.stack ++ s'.rest = rest → ∃ r, Runs (decTurn W D self k) (decCode D self k s' c) r) (s : St) (e : s.stack ++ s.rest = c :: rest) : ∃ r, Runs (decTurn W D self k) s r := by
    have on (s : St) (st : List Nat) (q : s.stack = c :: st) (e : st ++ s.rest = rest) : ∃ r, Runs (decTurn W D self k) s r := by
      rcases turn_code D self k W s c st q with ⟨e', a, _⟩ | ⟨s', a, h1, h2, _⟩
      · exact ⟨_, .stop a⟩
      · obtain ⟨r, g⟩ := go s' (by rw [h1, h2, e]); exact ⟨r, .again a g⟩
    cases q : s.stack with
    | cons d st => rw [q] at e; injection e with e1 e2; subst e1; exact on s st q e2
    | nil =>
      rw [q] at e
      obtain ⟨r, g⟩ := on { s with rest := rest, stack := [c] } [] rfl rfl
      refine ⟨r, .again ?_ g⟩
      unfold decTurn; rw [q]; dsimp only; rw [show s.rest = c :: rest from e]
  induction h with
  | nil =>
    intro s e
    rw [List.append_eq_nil_iff] at e
    exact ⟨(true, s), .stop (by unfold decTurn; rw [e.1]; dsimp only; rw [e.2])⟩
  | @hangul l v t rest s' a b c _ ih =>
    refine first _ rest fun s e => ?_
    rw [code_hangul D self k s l v t a b c]
    obtain ⟨_, w2, w3, _⟩ := write_data (jamo l v t) s
    exact ih _ (by rw [w2, w3, e])
  | change a b _ ih =>
    refine first _ _ fun s e => ?_
    rw [code_other D self k s _ a, if_pos b]; exact ih _ (by simp [e])
  | maps a b c _ ih =>
    refine first _ _ fun s e => ?_
    rw [code_other D self k s _ a, if_neg (by simp [b]), c]; exact ih _ (by simp [e])
  | stays a b c _ ih =>
    refine first _ _ fun s e => ?_
    rw [code_other D self k s _ a, if_neg (by simp [b]), c]; exact ih _ (by simp [St.write, e])

/-! The runs -/
theorem scan_law (l : List Nat) (i prev : Nat) (needs : Bool) : ∃ run t, l = run ++ t ∧ (∀ x ∈ run, 0 < D.ccc x) ∧ Front D t ∧ (scan D l i prev needs).1 = i + run.length ∧
    ((scan D l i prev needs).2 = false → needs = false ∧ ∀ c, D.ccc c = prev → Steady D (c :: run)) := by
  induction l generalizing i prev needs with
  | nil => exact ⟨[], [], rfl, by simp, by intro z l e; simp at e, rfl, fun h => ⟨h, fun _ _ => trivial⟩⟩
  | cons x l ih =>
    by_cases q : D.ccc x = 0
    · refine ⟨[], x :: l, rfl, by simp, ?_, by simp [scan, q], fun h => ⟨by simpa [scan, q] using h, fun _ _ => trivial⟩⟩
      intro z l' e; injection e with e _; rw [← e]; exact q
    · obtain ⟨run, t, a, b, c, d, e⟩ := ih (i + 1) (D.ccc x) (needs || decide (prev > D.ccc x))
      have u : scan D (x :: l) i prev needs = scan D l (i + 1) (D.ccc x) (needs || decide (prev > D.ccc x)) := by simp [scan, q]
      refine ⟨x :: run, t, by rw [a]; rfl, ?_, c, by rw [u, d]; simp; omega, ?_⟩
      · intro y hy; rw [List.mem_cons] at hy; rcases hy with rfl | hy
        · omega
        · exact b y hy
      · rw [u]; intro h
        obtain ⟨f, g⟩ := e h
        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not] at f
        exact ⟨f.1, fun c hc => ⟨fun r => f.2 (by rw [← hc]; exact r.2), g x rfl⟩⟩
theorem canon_length (l : List Nat) : (canon D l).length = l.length := by
  have i (c : Nat) (l : List Nat) : (ins D c l).length = l.length + 1 := by
    induction l with
    | nil => rfl
    | cons y l ih => unfold ins; split <;> simp [ih]
  induction l with
  | nil => rfl
  | cons c l ih => rw [canon_cons, i, ih]; rfl
theorem sort_law (n : Nat) : ∀ (pre suf : List Nat) (buflen : Nat) (log : List Ev), suf.length ≤ n → ∃ r lg, Runs (sortTurn W D) (pre.length, pre ++ suf, buflen, log) (r, lg) ∧
    (∀ b, Logs W log ⟨false, b, true⟩ true → NoStr log → (r = .ok (pre ++ canon D suf) ∧ Logs W lg ⟨false, false, true⟩ true ∧ NoStr lg) ∨ (r = .error .memory ∧ Failed W .memory lg)) := by
  induction n with
  | zero =>
    intro pre suf buflen log h
    have : suf = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    refine ⟨.ok pre, log ++ [.freeSort], .stop (by simp [sortTurn]), fun b l n => .inl ⟨by simp, l.give .freeSort rfl rfl, n.add (by simp)⟩⟩
  | succ n ih =>
    intro pre suf buflen log h
    cases suf with
    | nil => exact ⟨.ok pre, log ++ [.freeSort], .stop (by simp [sortTurn]), fun b l n => .inl ⟨by simp, l.give .freeSort rfl rfl, n.add (by simp)⟩⟩
    | cons c l =>
      rw [List.length_cons] at h
      have lt : pre.length < (pre ++ c :: l).length := by simp
      have g : (pre ++ c :: l).getD pre.length 0 = c := Ucn.getD_mid _ _ _ _ _ rfl
      have dr : (pre ++ c :: l).drop (pre.length + 1) = l := by rw [← List.drop_drop, List.drop_left]; rfl
      by_cases z : D.ccc c = 0
      · obtain ⟨r, lg, a, b⟩ := ih (pre ++ [c]) l buflen log (by omega)
        refine ⟨r, lg, .again (t := (pre.length + 1, pre ++ c :: l, buflen, log)) ?_ (by simpa using a), ?_⟩
        · unfold sortTurn; dsimp only; rw [if_pos lt, g, if_pos z]
        · have : canon D (c :: l) = c :: canon D l := by
            rw [canon_cons]; cases canon D l with
            | nil => rfl
            | cons y m => simp [ins, z]
          rw [this]; simpa using b
      · obtain ⟨run, t, e1, e2, e3, e4, e5⟩ := scan_law D l (pre.length + 1) (D.ccc c) false
        have all : ∀ x ∈ c :: run, 0 < D.ccc x := by
          intro y hy; rw [List.mem_cons] at hy; rcases hy with rfl | hy
          · omega
          · exact e2 y hy
        have spl : canon D (c :: l) = canon D (c :: run) ++ canon D t := by rw [e1, show c :: (run ++ t) = (c :: run) ++ t from rfl, canon_split D _ _ e3]
        have stop : pre.length + 1 + run.length = (pre ++ canon D (c :: run)).length := by rw [List.length_append, canon_length]; simp; omega
        have runlen : pre.length + 1 + run.length = pre.length + (c :: run).length := by simp; omega
        have form : pre ++ c :: l = pre ++ (c :: run) ++ t := by rw [e1]; simp
        have small : t.length ≤ n := by rw [e1, List.length_append] at h; omega
        -- the next turn begins behind the run
        have next (bl : Nat) (lo : List Ev) (st : sortTurn W D (pre.length, pre ++ c :: l, buflen, log) = .inl (pre.length + 1 + run.length, pre ++ canon D (c :: run) ++ t, bl, lo))
            (keep : ∀ b, Logs W log ⟨false, b, true⟩ true → NoStr log → ∃ b', Logs W lo ⟨false, b', true⟩ true ∧ NoStr lo) : ∃ r lg, Runs (sortTurn W D) (pre.length, pre ++ c :: l, buflen, log) (r, lg) ∧
            (∀ b, Logs W log ⟨false, b, true⟩ true → NoStr log → (r = .ok (pre ++ canon D (c :: l)) ∧ Logs W lg ⟨false, false, true⟩ true ∧ NoStr lg) ∨ (r = .error .memory ∧ Failed W .memory lg)) := by
          obtain ⟨r, lg, a, b⟩ := ih (pre ++ canon D (c :: run)) t bl lo small
          rw [← stop] at a
          refine ⟨r, lg, .again st a, fun b0 l0 n0 => ?_⟩
          obtain ⟨b1, l1, n1⟩ := keep b0 l0 n0
          rw [spl, ← List.append_assoc]; exact b b1 l1 n1
        have open' : sortTurn W D (pre.length, pre ++ c :: l, buflen, log) = (let (stop, needs) := scan D l (pre.length + 1) (D.ccc c) false
            if !needs then .inl (stop, pre ++ c :: l, buflen, log)
            else if stop - pre.length < 20 then .inl (stop, Ucn.insertion D.classes (pre ++ c :: l) pre.length stop, buflen, log)
            else if buflen < stop - pre.length then
              let (ok, log) := ask W log (.resize (stop - pre.length))
              if ok then .inl (stop, counting D (pre ++ c :: l) pre.length stop (List.replicate (stop - pre.length) 0), stop - pre.length, log)
              else .inr (.error .memory, log ++ [.freeSort, .drop])
            else .inl (stop, counting D (pre ++ c :: l) pre.length stop (List.replicate buflen 0), buflen, log)) := by
          rw [sortTurn.eq_def]; dsimp only; rw [if_pos lt, g, if_neg z, dr]
        cases q : scan D l (pre.length + 1) (D.ccc c) false with
        | mk stop' needs =>
          rw [q] at e4 e5 open'
          dsimp only at e4 e5 open'
          subst e4
          cases needs with
          | false =>
            have : canon D (c :: run) = c :: run := canon_steady D _ ((e5 rfl).2 c rfl)
            exact next buflen log (by rw [open', this, form]; rfl) fun b l0 n0 => ⟨b, l0, n0⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, if_false] at open'
            have ord := ordered_canon D (c :: run) all
            have cnt (buf : List Nat) (hb : (c :: run).length ≤ buf.length) : counting D (pre ++ c :: l) pre.length (pre.length + 1 + run.length) buf = pre ++ canon D (c :: run) ++ t := by rw [runlen, form, counting_law D pre (c :: run) t buf hb, ord]
            by_cases s1 : pre.length + 1 + run.length - pre.length < 20
            · rw [if_pos s1] at open'
              exact next buflen log (by rw [open', runlen, form, Ucn.insertion_law, ord]) fun b l0 n0 => ⟨b, l0, n0⟩
            · rw [if_neg s1] at open'
              by_cases s2 : buflen < pre.length + 1 + run.length - pre.length
              · rw [if_pos s2] at open'
                have lo (b : Bool) (l0 : Logs W log ⟨false, b, true⟩ true) := l0.ask (.resize (pre.length + 1 + run.length - pre.length)) (fun _ => rfl) (fun _ => rfl) ⟨false, b || (W log (.resize (pre.length + 1 + run.length - pre.length) true)), true⟩ rfl
                have no (n0 : NoStr log) : NoStr (ask W log (.resize (pre.length + 1 + run.length - pre.length))).2 := n0.add (by simp)
                cases a : ask W log (.resize (pre.length + 1 + run.length - pre.length)) with
                | mk ok log' =>
                  rw [a] at open' lo no
                  dsimp only at open' lo no
                  cases ok with
                  | true => exact next _ log' (by rw [open', if_pos rfl, cnt _ (by simp; omega)]) fun b l0 n0 => ⟨_, lo b l0, no n0⟩
                  | false =>
                    refine ⟨_, _, .stop (by rw [open']; rfl), fun b l0 n0 => .inr ⟨rfl, ?_, ?_⟩⟩
                    · have := ((lo b l0).give .freeSort rfl rfl).give .drop rfl rfl; simpa using this
                    · simp only [reduceCtorEq, false_iff, not_exists]
                      have := ((no n0).add (e := .freeSort) (by simp)).add (e := .drop) (by simp); rw [List.append_assoc] at this; exact this
              · rw [if_neg s2] at open'
                exact next buflen log (by rw [open', cnt _ (by simp; omega)]) fun b l0 n0 => ⟨b, l0, n0⟩

/-! nfd_nfkd() -/
theorem turns_more {σ ρ : Type} {step : σ → σ ⊕ ρ} {n : Nat} {s : σ} {r : ρ} (h : turns step n s = some r) (m : Nat) : turns step (n + m) s = some r := by
  induction n generalizing s with
  | zero => simp [turns] at h
  | succ n ih =>
    rw [Nat.add_right_comm]; unfold turns at h ⊢
    cases e : step s with
    | inl t => rw [e] at h; exact ih h
    | inr q => rw [e] at h; exact h
theorem first_ask (n : Nat) : Logs W (ask W [] (.new n)).2 ⟨(ask W [] (.new n)).1, false, false⟩ (ask W [] (.new n)).1 :=
  Logs.ask ⟨rfl, by intro p e q b h; simp at h, ⟨0, rfl⟩⟩ (.new n) (fun _ => rfl) (fun _ => rfl) _ rfl
theorem tidy_ok {W : Env} {r : List Nat} {log : List Ev} (l : Logs W log ⟨false, false, true⟩ true) (h : ∃ n b, log.filterMap Ev.answer = List.replicate n true ++ [b]) : Tidy W (.ok r, false, log) := by
  refine ⟨rfl, l.held, l.honest, ?_, by simp⟩
  obtain ⟨n, b, e⟩ := h
  obtain ⟨m, f⟩ := l.asked
  simp only [if_true, List.append_nil] at f
  have : b = true := by have : b ∈ List.replicate m true := by rw [← f, e]; simp
                        exact (List.mem_replicate.1 this).2
  exact ⟨n, by rw [e, this]; rfl⟩
theorem tidy_fail {W : Env} {e : Fail} {log : List Ev} (l : Failed W e log) : Tidy W (.error e, false, log) := by
  refine ⟨rfl, l.1.held, l.1.honest, ?_, ?_⟩
  · obtain ⟨n, h⟩ := l.1.asked; exact ⟨n, h⟩
  · intro e' h; injection h with h; subst h; exact l.2
/-- Each outcome -/
theorem nfd_cases (n : Nat) (s : List Nat) (r : Except Fail (List Nat)) (o : Bool) (log : List Ev) (h : nfd W D self k n s = some (r, o, log)) :
    o = false ∧ ((∃ l, Full D self k s l ∧ r = .ok (canon D l) ∧ Logs W log ⟨false, false, true⟩ true ∧ NoStr log ∧ log ≠ [] ∧ ∃ m, log.filterMap Ev.answer = List.replicate (m + 1) true) ∨ ∃ e, r = .error e ∧ Failed W e log) := by
  unfold nfd at h
  dsimp only at h
  generalize (if s.length > 10 then (if s.length ≤ 2 ^ 63 - 1 - 10 then s.length + 10 else s.length) else s.length * 2) = space at h
  have f := first_ask W space
  have n0 : NoStr (ask W [] (.new space)).2 := by intro s m; simp [ask] at m
  cases a : ask W [] (.new space) with
  | mk ok log0 =>
    rw [a] at h f n0
    dsimp only at h f n0
    cases ok with
    | false =>
      simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, .inr ⟨_, rfl, f, by simp only [reduceCtorEq, false_iff, not_exists]; exact n0⟩⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, if_false] at h
      have run : Running W ⟨s, [], [], space, (space : Int), false, log0⟩ := ⟨rfl, by simp, by simp, f, n0⟩
      cases t : turns (decTurn W D self k) n ⟨s, [], [], space, (space : Int), false, log0⟩ with
      | none => rw [t] at h; simp at h
      | some q =>
        obtain ⟨b, e⟩ := q
        rw [t] at h
        rcases dec_law D self k W _ b e ((turns_iff _ _ _).1 ⟨n, t⟩) run with ⟨rfl, re, l, fl, dl⟩ | ⟨rfl, oe, fe⟩
        · simp only [List.nil_append] at dl fl
          dsimp only at h
          have l1 := re.logs.ask (.str e.data) (fun _ => rfl) (fun _ => rfl) ⟨true, false, W e.log (.str e.data true)⟩ rfl
          cases c : ask W e.log (.str e.data) with
          | mk ok log1 =>
            rw [c] at h l1
            have o1 : W e.log (.str e.data true) = ok := congrArg Prod.fst c
            have o2 : e.log ++ [.str e.data ok] = log1 := by rw [← o1]; exact congrArg Prod.snd c
            rw [o1] at l1
            dsimp only at h l1
            have l2 := l1.give .freeOut rfl rfl
            cases ok with
            | false =>
              simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨re.over, .inr ⟨_, rfl, l2, by simp only [true_iff]; exact ⟨e.data, by rw [← o2]; simp⟩⟩⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, if_false, Option.map_eq_some_iff] at h
              obtain ⟨⟨r', lg⟩, h1, h2⟩ := h
              simp at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
              obtain ⟨r2, lg2, h3, h4⟩ := sort_law D W e.data.length [] e.data 0 (log1 ++ [.freeOut]) (Nat.le_refl _)
              have := runs_det ((turns_iff _ _ _).1 ⟨n, h1⟩) h3
              injection this with q1 q2; subst q1 q2
              have n2 : NoStr (log1 ++ [.freeOut]) := by rw [← o2]; exact (re.noStr.add (by simp)).add (by simp)
              rcases h4 false l2 n2 with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
              · refine ⟨re.over, .inl ⟨l, fl, by rw [a1, dl]; rfl, a2, a3, ?_, ?_⟩⟩
                · rintro rfl; have := a2.held; simp [heldAfter] at this
                · obtain ⟨m, hm⟩ := a2.asked
                  cases m with
                  | succ m => exact ⟨m, by simpa using hm⟩
                  | zero =>
                    exfalso
                    have h' : heldAfter ⟨false, false, false⟩ lg = some ⟨false, false, true⟩ := a2.held
                    have none' : ∀ (l : List Ev) (h : Held), l.filterMap Ev.answer = [] → h.str = false → ∀ x, heldAfter h l = some x → x.str = false := by
                      intro l
                      induction l with
                      | nil => intro h _ b x e; simp [heldAfter] at e; rw [← e]; exact b
                      | cons v l ih =>
                        intro h a b x e
                        unfold heldAfter at e
                        rw [List.foldlM_cons] at e
                        cases w : h.after v with
                        | none => rw [w] at e; simp at e
                        | some u =>
                          rw [w] at e
                          have ua : u.str = false := by
                            cases v with
                            | freeOut => simp [Held.after] at w; rw [← w.2]; exact b
                            | freeSort => simp [Held.after] at w; rw [← w]; exact b
                            | drop => simp [Held.after] at w; rw [← w.2]
                            | _ => simp [Ev.answer] at a
                          exact ih u (by cases v <;> simp_all [Ev.answer]) ua x e
                    have := none' lg _ (by simpa using hm) rfl _ h'
                    simp at this
              · exact ⟨re.over, .inr ⟨_, a1, a2⟩⟩
        · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨oe, .inr ⟨_, rfl, fe⟩⟩
theorem nfd_tidy (n : Nat) (s : List Nat) (r : Result) (h : nfd W D self k n s = some r) : Tidy W r := by
  obtain ⟨r, o, log⟩ := r
  obtain ⟨rfl, ⟨l, _, rfl, a, _, _, m, b⟩ | ⟨e, rfl, a⟩⟩ := nfd_cases D self k W n s r o log h
  · exact tidy_ok a ⟨m, true, by rw [b, List.replicate_succ']⟩
  · exact tidy_fail a
theorem nfd_ok (s r : List Nat) (h : Gives nfd W D self k s r) : ∃ l, Full D self k s l ∧ r = canon D l := by
  obtain ⟨n, o, log, h⟩ := h
  obtain ⟨_, ⟨l, a, b, _⟩ | ⟨e, a, _⟩⟩ := nfd_cases D self k W n s _ o log h
  · injection b with b; exact ⟨l, a, b⟩
  · simp at a
theorem nfd_ends (s l : List Nat) (h : Full D self k s l) : ∃ n r, nfd W D self k n s = some r := by
  generalize sp : (if s.length > 10 then (if s.length ≤ 2 ^ 63 - 1 - 10 then s.length + 10 else s.length) else s.length * 2) = space
  cases a : ask W [] (.new space) with
  | mk ok log0 =>
    cases ok with
    | false => exact ⟨0, _, by unfold nfd; dsimp only; rw [sp, a]; rfl⟩
    | true =>
      obtain ⟨⟨b, e⟩, r1⟩ := dec_ends D self k W h ⟨s, [], [], space, (space : Int), false, log0⟩ rfl
      obtain ⟨n1, t1⟩ := (turns_iff _ _ _).2 r1
      cases b with
      | false => exact ⟨n1, _, by unfold nfd; dsimp only; rw [sp, a]; dsimp only; rw [if_neg (by simp), t1]⟩
      | true =>
        cases c : ask W e.log (.str e.data) with
        | mk ok log1 =>
          cases ok with
          | false => exact ⟨n1, _, by unfold nfd; dsimp only; rw [sp, a]; dsimp only; rw [if_neg (by simp), t1]; dsimp only; rw [c]; rfl⟩
          | true =>
            obtain ⟨r2, lg2, h3, _⟩ := sort_law D W e.data.length [] e.data 0 (log1 ++ [.freeOut]) (Nat.le_refl _)
            obtain ⟨n2, t2⟩ := (turns_iff _ _ _).2 h3
            refine ⟨n1 + n2, (r2, e.over, lg2), ?_⟩
            unfold nfd; dsimp only; rw [sp, a]; dsimp only; rw [if_neg (by simp), turns_more t1 n2]; dsimp only; rw [c]; dsimp only
            rw [if_neg (by simp), Nat.add_comm n1 n2]
            have := turns_more t2 n1
            simp only [List.length_nil, List.nil_append] at this
            rw [this]; rfl
/-- The full decomposition is one. -/
theorem full_det {x a b : List Nat} (h : Full D self k x a) (g : Full D self k x b) : a = b := by
  have hs {l v t : Nat} (hl : l < 19) (hv : v < 21) (ht : t < 28) : Hangul (syllable l v t) := by unfold Hangul syllable; omega
  induction h generalizing b with
  | nil => cases g; rfl
  | @hangul l v t rest s hl hv ht _ ih =>
    generalize e : syllable l v t :: rest = y at g
    cases g with
    | nil => simp at e
    | @hangul l' v' t' rest' s' hl' hv' ht' g =>
      injection e with e1 e2; subst e2
      unfold syllable at e1
      have : l = l' := by omega
      have : v = v' := by omega
      have : t = t' := by omega
      subst l v t; rw [ih g]
    | change n => injection e with e1 _; rw [← e1] at n; exact absurd (hs hl hv ht) n
    | maps n => injection e with e1 _; rw [← e1] at n; exact absurd (hs hl hv ht) n
    | stays n => injection e with e1 _; rw [← e1] at n; exact absurd (hs hl hv ht) n
  | @change c rest s n q _ ih =>
    generalize e : c :: rest = y at g
    cases g with
    | nil => simp at e
    | hangul hl hv ht => injection e with e1 _; rw [e1] at n; exact absurd (hs hl hv ht) n
    | change _ _ g => injection e with e1 e2; subst e1 e2; exact ih g
    | maps _ q' => injection e with e1 _; subst e1; exact absurd q' q
    | stays _ q' => injection e with e1 _; subst e1; exact absurd q' q
  | @maps c m rest s n q r _ ih =>
    generalize e : c :: rest = y at g
    cases g with
    | nil => simp at e
    | hangul hl hv ht => injection e with e1 _; rw [e1] at n; exact absurd (hs hl hv ht) n
    | change _ q' => injection e with e1 _; subst e1; exact absurd q q'
    | maps _ _ r' g => injection e with e1 e2; subst e1 e2; rw [r] at r'; injection r' with r'; subst r'; exact ih g
    | stays _ _ r' => injection e with e1 _; subst e1; rw [r] at r'; simp at r'
  | @stays c rest s n q r _ ih =>
    generalize e : c :: rest = y at g
    cases g with
    | nil => simp at e
    | hangul hl hv ht => injection e with e1 _; rw [e1] at n; exact absurd (hs hl hv ht) n
    | change _ q' => injection e with e1 _; subst e1; exact absurd q q'
    | maps _ _ r' => injection e with e1 _; subst e1; rw [r] at r'; simp at r'
    | stays _ _ _ g => injection e with e1 e2; subst e1 e2; rw [ih g]
theorem formD_iff (s t : List Nat) : FormD D self k s t ↔ ∃ l, Full D self k s l ∧ t = canon D l := by
  constructor
  · rintro ⟨l, a, b⟩; exact ⟨l, a, (order_iff D l t).1 b⟩
  · rintro ⟨l, a, b⟩; exact ⟨l, a, (order_iff D l t).2 b⟩

end PyLean.CoreLibs.Ucf
