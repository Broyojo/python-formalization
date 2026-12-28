import PyLean.TextLibs.Pdb.Run

/-! The laws of Pdb/Run.lean -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset strip)

/-! ### print_stack_entry, print_stack_trace, do_where -/
/-- sep is in t, for the first time behind a, and b follows it. -/
def First (sep t a b : T) : Prop := t = a ++ sep ++ b ∧ ∀ a' b', t = a' ++ sep ++ b' → a.length ≤ a'.length
theorem cutSub_none {sep : T} (h : sep ≠ []) : ∀ {t : T}, cutSub sep t = none ↔ ∀ a b, t ≠ a ++ sep ++ b
  | [] => by
    constructor
    · intro _ a b e
      have := congrArg List.length e
      cases sep with
      | nil => exact h rfl
      | cons => simp at this
    · intro _; unfold cutSub; rw [if_neg h]
  | c :: r => by
    unfold cutSub
    by_cases hp : sep.isPrefixOf (c :: r) = true
    · rw [if_pos hp]
      obtain ⟨b, hb⟩ := List.isPrefixOf_iff_prefix.1 hp
      exact ⟨fun e => (nomatch e), fun k => absurd hb.symm (k [] b)⟩
    · rw [if_neg hp, Option.map_eq_none_iff, cutSub_none h]
      constructor
      · intro k a b e
        cases a with
        | nil => exact hp (List.isPrefixOf_iff_prefix.2 ⟨b, e.symm⟩)
        | cons x a => cases e; exact k a b rfl
      · intro k a b e; exact k (c :: a) b (by rw [e]; rfl)
theorem cutSub_some {sep : T} (h : sep ≠ []) : ∀ {t a b : T}, cutSub sep t = some (a, b) → First sep t a b
  | [], a, b, e => by unfold cutSub at e; rw [if_neg h] at e; cases e
  | c :: r, a, b, e => by
    unfold cutSub at e
    by_cases hp : sep.isPrefixOf (c :: r) = true
    · rw [if_pos hp] at e; cases e
      obtain ⟨b, hb⟩ := List.isPrefixOf_iff_prefix.1 hp
      refine ⟨?_, fun _ _ _ => Nat.zero_le _⟩
      rw [← hb, List.drop_left]; rfl
    · rw [if_neg hp] at e
      obtain ⟨⟨a', b'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 e
      cases h2
      obtain ⟨h3, h4⟩ := cutSub_some h h1
      refine ⟨by rw [h3]; rfl, fun x y k => ?_⟩
      cases x with
      | nil => exact absurd (List.isPrefixOf_iff_prefix.2 ⟨y, k.symm⟩) hp
      | cons z x => cases k; exact Nat.succ_le_succ (h4 x y rfl)
theorem first_unique {sep t a b a' b' : T} (h : First sep t a b) (h' : First sep t a' b') : a = a' ∧ b = b' := by
  have hl : a.length = a'.length := Nat.le_antisymm (h.2 _ _ h'.1) (h'.2 _ _ h.1)
  have e := h.1.symm.trans h'.1
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := List.append_inj e hl
  exact ⟨e1, List.append_cancel_left e2⟩
theorem cutSub_of {sep t a b : T} (h : sep ≠ []) (k : First sep t a b) : cutSub sep t = some (a, b) := by
  cases hc : cutSub sep t with
  | none => exact absurd k.1 ((cutSub_none h).1 hc a b)
  | some x => obtain ⟨h1, h2⟩ := first_unique (cutSub_some h (show cutSub sep t = some (x.1, x.2) from hc)) k; rw [← h1, ← h2]

/-- format_stack_entry of the Bdb, in the state of the Pdb. When the repr of `__return__` raises, that is behind the text of the line number, which can raise first. -/
def TextLaw (p : Env → Nat → Option Int → T → C T) : Prop := ∀ env f l pre s,
  (∀ rv, env.rv f = .ok rv → ∀ r w, Bd.formatEntry f l rv pre s.w = (r, w) → p env f l pre s = (r, { s with w := w })) ∧
  ∀ e, env.rv f = .error e → ∀ r w, Bd.formatEntry f l none pre s.w = (r, w) → (∀ e', r = .error e' → p env f l pre s = (.error e', { s with w := w })) ∧ ∀ t, r = .ok t → p env f l pre s = (.error e, { s with w := w })
theorem text_proven : TextLaw entryText := fun env f l pre s => by
  refine ⟨fun rv h r w hr => by simp only [entryText, h, bd, hr], fun e h r w hr => ⟨fun e' h' => ?_, fun t h' => ?_⟩⟩ <;> simp only [entryText, h, bd, hr, h']
/-- The prefix: that of the module when none is given -/
def prefixOr (env : Env) : Option T → T | none => env.linePrefix | some q => q
/-- `print_stack_entry`, with prompt_prefix left out or None (none), or given: '> ' before the entry of curframe, two blanks before another. With colors, the text behind the first prefix goes through _colorize_code. -/
def EntryLaw (p : Env → Nat × Option Int → Option T → C Unit) : Prop := ∀ env x pre s,
  let q := prefixOr env pre
  let mark := if some x.1 = s.cur then cs "> " else cs "  "
  ∀ r s', entryText env x.1 x.2 q s = (r, s') →
    (∀ e, r = .error e → p env x pre s = (.error e, s')) ∧
    ∀ t, r = .ok t →
      (s'.colorize = false → p env x pre s = (.ok (), say (mark ++ t) s')) ∧
      (s'.colorize = true → (q = [] → p env x pre s = (.error (err "ValueError" (cs "empty separator")), s')) ∧
        (q ≠ [] → (∀ a b, First q t a b → p env x pre s = (.ok (), say (mark ++ (a ++ q ++ env.color b)) s')) ∧
          ((∀ a b, t ≠ a ++ q ++ b) → p env x pre s = (.ok (), say (mark ++ t) s'))))
theorem entry_eq (env : Env) (x : Nat × Option Int) (pre : Option T) (s : P) : printEntry env x pre s =
    let q := prefixOr env pre
    let mark := if some x.1 = s.cur then cs "> " else cs "  "
    match entryText env x.1 x.2 q s with
    | (.error e, s) => (.error e, s)
    | (.ok t, s) => if s.colorize = true then (if q = [] then (.error (err "ValueError" (cs "empty separator")), s) else
        (.ok (), say (mark ++ match cutSub q t with | some (a, b) => a ++ q ++ env.color b | none => t) s)) else (.ok (), say (mark ++ t) s) := by
  have hq : pre.getD env.linePrefix = prefixOr env pre := by cases pre <;> rfl
  unfold printEntry
  simp only [bind_eq, get_eq, hq]
  generalize prefixOr env pre = q
  generalize entryText env x.1 x.2 q s = y
  match y with
  | (.error e, s) => rfl
  | (.ok t, s') =>
    simp only
    by_cases h : s'.colorize = true
    · rw [if_pos h, if_pos h]
      by_cases h' : q = []
      · rw [if_pos h', if_pos h']; rfl
      · rw [if_neg h', if_neg h']; rfl
    · rw [if_neg h, if_neg h]; rfl
def entryO (env : Env) (x : Nat × Option Int) (pre : Option T) : C Unit := printEntry env x pre
theorem entry_proven : EntryLaw entryO := fun env x pre s => by
  intro q mark r s' h
  refine ⟨fun e h1 => ?_, fun t h1 => ⟨fun h2 => ?_, fun h2 => ⟨fun h3 => ?_, fun h3 => ⟨fun a b h4 => ?_, fun h4 => ?_⟩⟩⟩⟩ <;> show printEntry env x pre s = _ <;> rw [entry_eq] <;> simp only <;> rw [h, h1]
  · simp only [h2, Bool.false_eq_true, if_false]; rfl
  · simp only [h2, if_true]; exact if_pos h3
  · simp only [h2, if_true]; rw [if_neg h3, cutSub_of h3 h4]
  · simp only [h2, if_true]; rw [if_neg h3, (cutSub_none h3).2 h4]
theorem entry_only {p : Env → Nat × Option Int → Option T → C Unit} (L : EntryLaw p) : p = entryO := by
  funext env x pre s
  rcases h : entryText env x.1 x.2 (prefixOr env pre) s with ⟨r, s'⟩
  have l := L env x pre s r s' h; have m := entry_proven env x pre s r s' h
  cases r with
  | error e => rw [l.1 e rfl, m.1 e rfl]
  | ok t =>
    have l := l.2 t rfl; have m := m.2 t rfl
    cases hc : s'.colorize with
    | false => rw [l.1 hc, m.1 hc]
    | true =>
      by_cases hq : (prefixOr env pre) = []
      · rw [(l.2 hc).1 hq, (m.2 hc).1 hq]
      · have l := (l.2 hc).2 hq; have m := (m.2 hc).2 hq
        cases hs : cutSub (prefixOr env pre) t with
        | none => rw [l.2 ((cutSub_none hq).1 hs), m.2 ((cutSub_none hq).1 hs)]
        | some y => rw [l.1 _ _ (cutSub_some hq (show _ = some (y.1, y.2) from hs)), m.1 _ _ (cutSub_some hq (show _ = some (y.1, y.2) from hs))]

/-- The entries that a count stands for: all of the stack; the current one for 0; the last n; for -n the first n; all when there are fewer -/
inductive Chosen (s : P) : Option Int → List (Nat × Option Int) → Prop
  | all : Chosen s none s.stack
  | here {x} : s.stack[s.index]? = some x → Chosen s (some 0) [x]
  | first {n : Nat} {a b} : 0 < n → s.stack = a ++ b → a.length = n ∨ (b = [] ∧ a.length < n) → Chosen s (some (-n)) a
  | last {n : Nat} {a b} : 0 < n → s.stack = a ++ b → b.length = n ∨ (a = [] ∧ b.length < n) → Chosen s (some n) b
/-- `print_stack_trace`, with count left out (none) or given: the entries in order, up to the first that raises; a KeyboardInterrupt ends it without a word. -/
def TraceLaw (p : Env → Option (Option Int) → C Unit) : Prop := ∀ env c s,
  (c.getD none = some 0 → s.stack[s.index]? = none → p env c s = (.error (err "IndexError" (cs "list index out of range")), s)) ∧
  ∀ l, Chosen s (c.getD none) l → ∀ r s', printEntries env l s = (r, s') →
    (r = .ok () → p env c s = (.ok (), s')) ∧ ∀ e, r = .error e → (e.cls = "KeyboardInterrupt" → p env c s = (.ok (), s')) ∧ (e.cls ≠ "KeyboardInterrupt" → p env c s = (.error e, s'))
def traceO (env : Env) (c : Option (Option Int)) : C Unit := match c with | none => printTrace env | some n => printTrace env n
theorem traceO_eq (env : Env) (c : Option (Option Int)) : traceO env c = printTrace env (c.getD none) := by cases c <;> rfl
/-- What printTrace does with its list -/
def caught (env : Env) (l : List (Nat × Option Int)) (s : P) : Res := match printEntries env l s with
  | (.error e, s) => if e.cls = "KeyboardInterrupt" then (.ok (), s) else (.error e, s)
  | r => r
theorem chosen_trace {env : Env} {c l} {s : P} (h : Chosen s c l) : printTrace env c s = caught env l s := by
  cases h with
  | all => rfl
  | here h => unfold printTrace; simp only [bind_eq, get_eq, if_true, h]; rfl
  | @first n a b h1 h2 h3 =>
    have : s.stack.take (- -(n : Int)).toNat = l := by
      rw [show (- -(n : Int)).toNat = n by omega, h2]
      rcases h3 with h3 | ⟨h3, h4⟩
      · rw [← h3, List.take_left]
      · rw [h3, List.append_nil, List.take_of_length_le (by omega)]
    unfold printTrace; simp only [bind_eq, get_eq]
    rw [if_neg (by omega), if_pos (by omega)]; simp only [pure_eq, this]; rfl
  | @last n a b h1 h2 h3 =>
    have : s.stack.drop (s.stack.length - (n : Int).toNat) = l := by
      rw [Int.toNat_natCast, h2, List.length_append]
      rcases h3 with h3 | ⟨h3, h4⟩
      · rw [show a.length + l.length - n = a.length by omega, List.drop_left]
      · rw [h3, show ([] : List (Nat × Option Int)).length + l.length - n = 0 by simp; omega]; rfl
    unfold printTrace; simp only [bind_eq, get_eq]
    rw [if_neg (by omega), if_neg (by omega)]; simp only [pure_eq, this]; rfl
theorem chosen_or (s : P) (c : Option Int) : (c = some 0 ∧ s.stack[s.index]? = none) ∨ ∃ l, Chosen s c l := by
  match c with
  | none => exact .inr ⟨_, .all⟩
  | some n =>
    by_cases h : n = 0
    · subst h
      cases hx : s.stack[s.index]? with
      | none => exact .inl ⟨rfl, rfl⟩
      | some x => exact .inr ⟨_, .here hx⟩
    · by_cases h1 : n < 0
      · refine .inr ⟨s.stack.take (-n).toNat, ?_⟩
        have := Chosen.first (s := s) (n := (-n).toNat) (a := s.stack.take (-n).toNat) (b := s.stack.drop (-n).toNat) (by omega) (List.take_append_drop ..).symm (by
          rw [List.length_take]
          by_cases h2 : (-n).toNat ≤ s.stack.length
          · exact .inl (by omega)
          · exact .inr ⟨List.drop_of_length_le (by omega), by omega⟩)
        rwa [show (-(((-n).toNat : Nat) : Int)) = n by omega] at this
      · refine .inr ⟨s.stack.drop (s.stack.length - n.toNat), ?_⟩
        have := Chosen.last (s := s) (n := n.toNat) (a := s.stack.take (s.stack.length - n.toNat)) (b := s.stack.drop (s.stack.length - n.toNat)) (by omega) (List.take_append_drop ..).symm (by
          rw [List.length_drop]
          by_cases h2 : n.toNat ≤ s.stack.length
          · exact .inl (by omega)
          · exact .inr ⟨by rw [show s.stack.length - n.toNat = 0 by omega]; rfl, by omega⟩)
        rwa [show ((n.toNat : Nat) : Int) = n by omega] at this
theorem trace_proven : TraceLaw traceO := fun env c s => by
  rw [traceO_eq]
  refine ⟨fun h h' => ?_, fun l h r s' hr => ⟨fun h1 => ?_, fun e h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩⟩
  · rw [h]; unfold printTrace; simp only [bind_eq, get_eq, if_true, h']; rfl
  all_goals rw [chosen_trace h, caught, hr, h1]
  · simp only [if_pos h2]
  · simp only [if_neg h2]
theorem trace_only {p : Env → Option (Option Int) → C Unit} (L : TraceLaw p) : p = traceO := by
  funext env c s
  have l := L env c s; have m := trace_proven env c s
  rcases chosen_or s (c.getD none) with ⟨h, h'⟩ | ⟨k, h⟩
  · rw [l.1 h h', m.1 h h']
  · rcases hr : printEntries env k s with ⟨r, s'⟩
    have l := l.2 k h r s' hr; have m := m.2 k h r s' hr
    cases r with
    | ok u => rw [l.1 rfl, m.1 rfl]
    | error e =>
      by_cases hk : e.cls = "KeyboardInterrupt"
      · rw [(l.2 e rfl).1 hk, (m.2 e rfl).1 hk]
      · rw [(l.2 e rfl).2 hk, (m.2 e rfl).2 hk]
def WhereLaw (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (arg = [] → p env arg s = traceO env none s) ∧
  (arg ≠ [] → (int arg = none → p env arg s = (.ok (), complain (cs "Invalid count (" ++ arg ++ cs ")") s)) ∧ ∀ n, int arg = some n → p env arg s = traceO env (some (some n)) s)
theorem where_proven : WhereLaw doWhere := fun env arg s =>
  ⟨fun h => by unfold doWhere; rw [if_pos h]; rfl, fun h => ⟨fun h' => by unfold doWhere; rw [if_neg h, h']; exact error_eq _ _, fun n h' => by unfold doWhere; rw [if_neg h, h']; rfl⟩⟩
theorem where_only {p : Env → T → C Unit} (L : WhereLaw p) : p = doWhere := by
  funext env arg s
  have l := L env arg s; have m := where_proven env arg s
  by_cases h : arg = []
  · rw [l.1 h, m.1 h]
  · cases hi : int arg with
    | none => rw [(l.2 h).1 hi, (m.2 h).1 hi]
    | some n => rw [(l.2 h).2 n hi, (m.2 h).2 n hi]

/-! ### Moving -/
/-- `set_convenience_variable`: the dict of the frame's globals is made when it is not there. -/
def ConvLaw (p : Env → Nat → T → Nat → C Unit) : Prop := ∀ env f name v s,
  (dget (env.globals f) s.conv = none → p env f name v s = (.ok (), { s with conv := dset (env.globals f) [(name, v)] s.conv })) ∧
  ∀ d, dget (env.globals f) s.conv = some d → p env f name v s = (.ok (), { s with conv := dset (env.globals f) (dset name v d) s.conv })
theorem conv_proven : ConvLaw setConv := fun env f name v s =>
  ⟨fun h => by simp only [setConv, modify_eq, h]; rfl, fun d h => by simp only [setConv, modify_eq, h]; rfl⟩
theorem conv_only {p : Env → Nat → T → Nat → C Unit} (L : ConvLaw p) : p = setConv := by
  funext env f name v s
  cases h : dget (env.globals f) s.conv with
  | none => rw [(L env f name v s).1 h, (conv_proven env f name v s).1 h]
  | some d => rw [(L env f name v s).2 d h, (conv_proven env f name v s).2 d h]
/-- `_select_frame`: the frame becomes the current one and `$_frame`, and its entry is printed; then self.lineno is None. -/
def SelectLaw (p : Env → Int → C Unit) : Prop := ∀ env n s,
  (n < 0 ∨ s.stack.length ≤ n → p env n s = (.error ⟨"AssertionError", []⟩, s)) ∧
  ∀ (k : Nat) x, n = k → s.stack[k]? = some x → ∀ q s1, setConv env x.1 (cs "_frame") x.1 { s with index := k, cur := some x.1 } = (q, s1) → ∀ r s', printEntry env x none s1 = (r, s') →
    (r = .ok () → p env n s = (.ok (), { s' with lineno := none })) ∧ ∀ e, r = .error e → p env n s = (.error e, s')
theorem select_proven : SelectLaw selectFrame := fun env n s => by
  refine ⟨fun h => ?_, fun k x h hx q s1 h1 r s' h2 => ?_⟩
  · unfold selectFrame; simp only [bind_eq, get_eq]; rw [if_pos (by omega)]; rfl
  · subst h
    have hk := (List.getElem?_eq_some_iff.1 hx).1
    have e : selectFrame env k s = match printEntry env x none s1 with | (.ok _, s) => (.ok (), { s with lineno := none }) | (.error e, s) => (.error e, s) := by
      unfold selectFrame
      simp only [bind_eq, get_eq]
      rw [if_neg (by omega), Int.toNat_natCast, hx]
      simp only [bind_eq, modify_eq]
      have hq : q = .ok () := by simp only [setConv, modify_eq] at h1; cases h1; rfl
      subst hq
      simp only [h1]
      generalize printEntry env x none s1 = y
      match y with
      | (.ok _, _) => rfl
      | (.error _, _) => rfl
    rw [e, h2]
    exact ⟨fun h => by rw [h], fun e h => by rw [h]⟩
theorem select_only {p : Env → Int → C Unit} (L : SelectLaw p) : p = selectFrame := by
  funext env n s
  have l := L env n s; have m := select_proven env n s
  by_cases h : n < 0 ∨ s.stack.length ≤ n
  · rw [l.1 h, m.1 h]
  · have hk : n.toNat < s.stack.length := by omega
    have hx := List.getElem?_eq_getElem hk
    have hn : n = (n.toNat : Nat) := by omega
    rcases h1 : setConv env s.stack[n.toNat].1 (cs "_frame") s.stack[n.toNat].1 { s with index := n.toNat, cur := some s.stack[n.toNat].1 } with ⟨q, s1⟩
    rcases h2 : printEntry env s.stack[n.toNat] none s1 with ⟨r, s'⟩
    have l := l.2 _ _ hn hx q s1 h1 r s' h2; have m := m.2 _ _ hn hx q s1 h1 r s' h2
    cases r with
    | ok u => rw [l.1 rfl, m.1 rfl]
    | error e => rw [l.2 e rfl, m.2 e rfl]
/-- The count of an argument: 1 for an empty one -/
def Count (arg : T) (n : Int) : Prop := (arg = [] ∧ n = 1) ∨ (arg ≠ [] ∧ int arg = some n)
def UpLaw (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (s.index = 0 → p env arg s = (.ok (), complain (cs "Oldest frame") s)) ∧
  (s.index ≠ 0 → (arg ≠ [] → int arg = none → p env arg s = (.ok (), complain (cs "Invalid frame count (" ++ arg ++ cs ")") s)) ∧
    ∀ n, Count arg n → (n < 0 ∨ s.index ≤ n → p env arg s = selectFrame env 0 s) ∧ (0 ≤ n → n < s.index → p env arg s = selectFrame env (s.index - n) s))
def DownLaw (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (s.index + 1 = s.stack.length → p env arg s = (.ok (), complain (cs "Newest frame") s)) ∧
  (s.index + 1 ≠ s.stack.length → (arg ≠ [] → int arg = none → p env arg s = (.ok (), complain (cs "Invalid frame count (" ++ arg ++ cs ")") s)) ∧
    ∀ n, Count arg n → (n < 0 ∨ s.stack.length - 1 ≤ s.index + n → p env arg s = selectFrame env (s.stack.length - 1) s) ∧ (0 ≤ n → s.index + n < s.stack.length - 1 → p env arg s = selectFrame env (s.index + n) s))
theorem count_eq {arg : T} {n : Int} (h : Count arg n) : (if arg = [] then some 1 else int arg) = some n := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [if_pos h, h']
  · rw [if_neg h, h']
theorem up_proven : UpLaw doUp := fun env arg s => by
  refine ⟨fun h => ?_, fun h => ⟨fun h1 h2 => ?_, fun n h1 => ⟨fun h2 => ?_, fun h2 h3 => ?_⟩⟩⟩ <;> unfold doUp <;> simp only [bind_eq, get_eq]
  · rw [if_pos h]; exact error_eq _ _
  · rw [if_neg h, if_neg h1, h2]; exact error_eq _ _
  · rw [if_neg h, count_eq h1]; simp only
    by_cases h3 : n < 0
    · rw [if_pos h3]
    · rw [if_neg h3, show max 0 ((s.index : Int) - n) = 0 by omega]
  · rw [if_neg h, count_eq h1]; simp only
    rw [if_neg (by omega), show max 0 ((s.index : Int) - n) = s.index - n by omega]
theorem down_proven : DownLaw doDown := fun env arg s => by
  refine ⟨fun h => ?_, fun h => ⟨fun h1 h2 => ?_, fun n h1 => ⟨fun h2 => ?_, fun h2 h3 => ?_⟩⟩⟩ <;> unfold doDown <;> simp only [bind_eq, get_eq]
  · rw [if_pos h]; exact error_eq _ _
  · rw [if_neg h, if_neg h1, h2]; exact error_eq _ _
  · rw [if_neg h, count_eq h1]; simp only
    by_cases h3 : n < 0
    · rw [if_pos h3]
    · rw [if_neg h3, show min ((s.stack.length : Int) - 1) (s.index + n) = s.stack.length - 1 by omega]
  · rw [if_neg h, count_eq h1]; simp only
    rw [if_neg (by omega), show min ((s.stack.length : Int) - 1) (s.index + n) = s.index + n by omega]
theorem count_or (arg : T) : (arg ≠ [] ∧ int arg = none) ∨ ∃ n, Count arg n := by
  by_cases h : arg = []
  · exact .inr ⟨1, .inl ⟨h, rfl⟩⟩
  · cases hi : int arg with
    | none => exact .inl ⟨h, rfl⟩
    | some n => exact .inr ⟨n, .inr ⟨h, hi⟩⟩
theorem up_only {p : Env → T → C Unit} (L : UpLaw p) : p = doUp := by
  funext env arg s
  have l := L env arg s; have m := up_proven env arg s
  by_cases h : s.index = 0
  · rw [l.1 h, m.1 h]
  · rcases count_or arg with ⟨h1, h2⟩ | ⟨n, h1⟩
    · rw [(l.2 h).1 h1 h2, (m.2 h).1 h1 h2]
    · by_cases h2 : n < 0 ∨ s.index ≤ n
      · rw [((l.2 h).2 n h1).1 h2, ((m.2 h).2 n h1).1 h2]
      · rw [((l.2 h).2 n h1).2 (by omega) (by omega), ((m.2 h).2 n h1).2 (by omega) (by omega)]
theorem down_only {p : Env → T → C Unit} (L : DownLaw p) : p = doDown := by
  funext env arg s
  have l := L env arg s; have m := down_proven env arg s
  by_cases h : s.index + 1 = s.stack.length
  · rw [l.1 h, m.1 h]
  · rcases count_or arg with ⟨h1, h2⟩ | ⟨n, h1⟩
    · rw [(l.2 h).1 h1 h2, (m.2 h).1 h1 h2]
    · by_cases h2 : n < 0 ∨ s.stack.length - 1 ≤ s.index + n
      · rw [((l.2 h).2 n h1).1 h2, ((m.2 h).2 n h1).1 h2]
      · rw [((l.2 h).2 n h1).2 (by omega) (by omega), ((m.2 h).2 n h1).2 (by omega) (by omega)]
end PyLean.TextLibs.Pdb
