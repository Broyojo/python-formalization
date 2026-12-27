import PyLean.CoreLibs.NetrcMod.Model

/-! The exact outcomes of the functions of Lib/netrc.py. -/

namespace PyLean.CoreLibs.NetrcMod

open PyLean PyLean.CoreLibs.Cli

section
variable {ω V F α β : Type} (W : World ω V F)

/-- The end of a statement about a step with the outcome `R`: what follows, for a token, the lexer and the state. -/
abbrev Next (ω : Type) := Option PStr → Lex → St ω → Prop

/-- A character is read; a newline raises `lineno`. -/
def ReadIs (fp : F) (lx : Lex) (s : St ω) (R : Out (Exc V) (St ω) α) (k : Option Nat → Lex → St ω → Prop) : Prop :=
  Then (W.read1 fp s) R fun c s => (c = some 10 → k c ⟨lx.lineno + 1, lx.pushback⟩ s) ∧ (c ≠ some 10 → k c lx s)
/-- The rest of a token that has `token` by now: up to a character of `ends`, which is taken and lost, or the end of the text. After a backslash the next
character, whatever it is, belongs to the token; at the end of the text there is none. -/
def RestIs (fp : F) (ends : List Nat) (R : Out (Exc V) (St ω) α) (k : Next ω) : Nat → PStr → Lex → St ω → Prop
  | 0, _, _, s => R = (.error (.py .modelFuel), s)
  | n + 1, token, lx, s => ReadIs W fp lx s R fun c lx s =>
    (c = none → k (some token) lx s) ∧
    ∀ x, c = some x → (x ∈ ends → k (some token) lx s) ∧
      (x ∉ ends → x = 92 → ReadIs W fp lx s R fun d lx s => RestIs fp ends R k n (token ++ d.toList) lx s) ∧
      (x ∉ ends → x ≠ 92 → RestIs fp ends R k n (token ++ [x]) lx s)
/-- White space is skipped; without anything else there is no token. A quote begins a token that ends at the next quote; any other character is the first
one of a token that ends at white space. -/
def ScanIs (fp : F) (n : Nat) (R : Out (Exc V) (St ω) α) (k : Next ω) : Nat → Lex → St ω → Prop
  | 0, _, s => R = (.error (.py .modelFuel), s)
  | m + 1, lx, s => ReadIs W fp lx s R fun c lx s =>
    (c = none → k none lx s) ∧
    ∀ x, c = some x → (x ∈ [10, 9, 13, 32] → ScanIs fp n R k m lx s) ∧ (x = 34 → RestIs W fp [34] R k n [] lx s) ∧
      (x = 92 → ReadIs W fp lx s R fun d lx s => RestIs W fp [10, 9, 13, 32] R k n d.toList lx s) ∧
      (x ∉ [10, 9, 13, 32] → x ≠ 34 → x ≠ 92 → RestIs W fp [10, 9, 13, 32] R k n [x] lx s)
/-- `get_token`: the first token that was pushed back, and nothing is read; else as `ScanIs`. -/
def TokenIs (fp : F) (n : Nat) (lx : Lex) (s : St ω) (R : Out (Exc V) (St ω) α) (k : Next ω) : Prop :=
  (∀ t l, lx.pushback = t :: l → k t ⟨lx.lineno, l⟩ s) ∧ (lx.pushback = [] → ScanIs W fp n R k n lx s)

theorem read_iff (fp : F) (lx : Lex) (s : St ω) (R : Out (Exc V) (St ω) α) (k : Option Nat → Lex → St ω → Prop) :
    ReadIs W fp lx s R k ↔ Then (readChar W fp lx s) R fun p s => k p.1 p.2 s := by
  unfold ReadIs readChar
  simp only [then_bind, then_pure]
  refine then_congr fun c s => ?_
  by_cases h : c = some 10 <;> simp [h]
theorem white : ∀ x : Nat, x ∈ [10, 9, 13, 32] → x ≠ 34 ∧ x ≠ 92 := by decide
theorem quoted_iff (fp : F) (R : Out (Exc V) (St ω) α) (k : Next ω) : ∀ (n : Nat) (token : PStr) (lx : Lex) (s : St ω),
    RestIs W fp [34] R k n token lx s ↔ Then (quoted W fp n token lx s) R fun p s => k p.1 p.2 s
  | 0, _, _, s => (then_raise _ _ _ _).symm
  | n + 1, token, lx, s => by
    unfold RestIs quoted
    simp only [read_iff, then_bind]
    refine then_congr fun p s => ?_
    obtain ⟨c, lx⟩ := p
    cases c with
    | none => simp [then_pure]
    | some x =>
      simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', List.mem_singleton]
      by_cases h : x = 34
      · simp [h, then_pure]
      · by_cases g : x = 92
        · simp only [h, g, false_implies, not_false_eq_true, true_implies, true_and, ne_eq, not_true_eq_false, implies_true, and_true, ite_false, ite_true, then_bind,
            show ¬ (92 : Nat) = 34 by decide]
          exact then_congr fun p s => quoted_iff fp R k n _ _ s
        · simp only [h, g, false_implies, not_false_eq_true, true_implies, true_and, ne_eq, implies_true, ite_false]
          exact quoted_iff fp R k n _ _ s
theorem bare_iff (fp : F) (R : Out (Exc V) (St ω) α) (k : Next ω) : ∀ (n : Nat) (token : PStr) (lx : Lex) (s : St ω),
    RestIs W fp [10, 9, 13, 32] R k n token lx s ↔ Then (bare W fp n token lx s) R fun p s => k p.1 p.2 s
  | 0, _, _, s => (then_raise _ _ _ _).symm
  | n + 1, token, lx, s => by
    unfold RestIs bare whitespace
    simp only [read_iff, then_bind]
    refine then_congr fun p s => ?_
    obtain ⟨c, lx⟩ := p
    cases c with
    | none => simp [then_pure]
    | some x =>
      simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
      by_cases h : x ∈ [10, 9, 13, 32]
      · rw [if_pos h]; simp only [h, true_implies, not_true_eq_false, false_implies, and_true, then_pure]
      · rw [if_neg h]
        by_cases g : x = 92
        · simp only [h, g, false_implies, not_false_eq_true, true_implies, true_and, ne_eq, not_true_eq_false, implies_true, and_true, ite_true, then_bind,
            show (92 : Nat) ∉ [10, 9, 13, 32] by decide]
          exact then_congr fun p s => bare_iff fp R k n _ _ s
        · simp only [h, g, false_implies, not_false_eq_true, true_implies, true_and, ne_eq, implies_true, ite_false]
          exact bare_iff fp R k n _ _ s
theorem scan_iff (fp : F) (n : Nat) (R : Out (Exc V) (St ω) α) (k : Next ω) : ∀ (m : Nat) (lx : Lex) (s : St ω),
    ScanIs W fp n R k m lx s ↔ Then (scan W fp n m lx s) R fun p s => k p.1 p.2 s
  | 0, _, s => (then_raise _ _ _ _).symm
  | m + 1, lx, s => by
    unfold ScanIs scan whitespace
    simp only [read_iff, then_bind]
    refine then_congr fun p s => ?_
    obtain ⟨c, lx⟩ := p
    cases c with
    | none => simp [then_pure]
    | some x =>
      simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
      by_cases h : x ∈ [10, 9, 13, 32]
      · rw [if_pos h]; obtain ⟨h1, h2⟩ := white x h
        simp only [h, h1, h2, true_implies, not_true_eq_false, false_implies, and_true]
        exact scan_iff fp n R k m _ _
      · rw [if_neg h]
        by_cases g : x = 34
        · subst g
          simp only [show (34 : Nat) ∉ [10, 9, 13, 32] by decide, show ¬ (34 : Nat) = 92 by decide, false_implies, true_implies, true_and, ite_true, ne_eq, not_true_eq_false, implies_true,
            and_true]
          exact quoted_iff W fp R k n _ _ s
        · by_cases g : x = 92
          · subst g
            simp only [show (92 : Nat) ∉ [10, 9, 13, 32] by decide, show ¬ (92 : Nat) = 34 by decide, false_implies, true_implies, true_and, ite_true, ite_false, ne_eq, not_true_eq_false,
              implies_true, and_true, then_bind]
            exact then_congr fun p s => bare_iff W fp R k n _ _ s
          · rename_i g'
            simp only [h, g, g', false_implies, not_false_eq_true, true_implies, true_and, ne_eq, ite_false]
            exact bare_iff W fp R k n _ _ s
theorem token_iff (fp : F) (n : Nat) (lx : Lex) (s : St ω) (R : Out (Exc V) (St ω) α) (k : Next ω) :
    TokenIs W fp n lx s R k ↔ Then (getToken W fp n lx s) R fun p s => k p.1 p.2 s := by
  unfold TokenIs getToken
  obtain ⟨line, push⟩ := lx
  cases push with
  | nil => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]; exact scan_iff W fp n R k n _ s
  | cons t l =>
    simp only [List.cons.injEq, and_imp, reduceCtorEq, false_implies, and_true, then_pure]
    exact ⟨fun h => h t l rfl rfl, by rintro h _ _ rfl rfl; exact h⟩

/-! ### The parser -/

/-- `raise NetrcParseError(msg, file, lineno)`. -/
def BadIs (msg : PStr) (file lineno : V) (s : St ω) (R : Out (Exc V) (St ω) α) : Prop :=
  R = (.error (.parse { filename := file, lineno := lineno, msg := W.str msg, args := [W.str msg] }), s)
/-- The lines of a macro, up to an empty one. The end of the text before it is an error, with the line that the lexer has counted. If a call has taken the
macro out of the dict, a line for it is a `KeyError`. -/
def MacroIs (file : V) (fp : F) (name : Option PStr) (lineno : Nat) (R : Out (Exc V) (St ω) α) (k : St ω → Prop) : Nat → St ω → Prop
  | 0, s => R = (.error (.py .modelFuel), s)
  | n + 1, s => Then (W.readline fp s) R fun line s =>
    (line = [] → BadIs W (cs "Macro definition missing null line terminator.") file (W.int lineno) s R) ∧ (line = [10] → k s) ∧
    (line ≠ [] → line ≠ [10] →
      (∀ l, s.macros.lookup name = some l → MacroIs file fp name lineno R k n { s with macros := put name (l ++ [line]) s.macros }) ∧
      (s.macros.lookup name = none → R = (.error (.py (keyErr name)), s)))
/-- The tokens of an entry. One that begins with `#` is skipped, with the rest of the line, unless a newline was counted since the token before.
`login` or `user`, `account` and `password` take the next token, whatever it is, the empty text at the end. The end of the text and the words
`machine`, `default` and `macdef` store the entry and are given back to the lexer. Any other token is an error. -/
def FollowIs (file : V) (fp : F) (n : Nat) (name : PStr) (R : Out (Exc V) (St ω) α) (k : Lex → St ω → Prop) :
    Nat → Lex → PStr → PStr → PStr → St ω → Prop
  | 0, _, _, _, _, s => R = (.error (.py .modelFuel), s)
  | m + 1, lx0, login, account, password, s => TokenIs W fp n lx0 s R fun tt lx s =>
    (∀ t, tt = some (35 :: t) →
      (lx.lineno = lx0.lineno → Then (W.readline fp s) R fun _ s => FollowIs file fp n name R k m lx login account password s) ∧
      (lx.lineno ≠ lx0.lineno → FollowIs file fp n name R k m lx login account password s)) ∧
    (tt = none ∨ tt = some (cs "machine") ∨ tt = some (cs "default") ∨ tt = some (cs "macdef") →
      k ⟨lx.lineno, lx.pushback ++ [tt]⟩ { s with hosts := put name (.auth login account password) s.hosts }) ∧
    (tt = some (cs "login") ∨ tt = some (cs "user") →
      TokenIs W fp n lx s R fun t lx s => FollowIs file fp n name R k m lx (t.getD []) account password s) ∧
    (tt = some (cs "account") → TokenIs W fp n lx s R fun t lx s => FollowIs file fp n name R k m lx login (t.getD []) password s) ∧
    (tt = some (cs "password") → TokenIs W fp n lx s R fun t lx s => FollowIs file fp n name R k m lx login account (t.getD []) s) ∧
    (∀ t, tt = some t → t.head? ≠ some 35 → t ∉ [cs "machine", cs "default", cs "macdef", cs "login", cs "user", cs "account", cs "password"] →
      BadIs W (cs "bad follower token " ++ repr t) file (W.int lx.lineno) s R)
/-- An entry for the name: an error if there is none or it is empty. `hosts` has the empty dict for it while its tokens are read. -/
def HostIs (file : V) (fp : F) (n : Nat) (tt : PStr) (name : Option PStr) (lx : Lex) (s : St ω) (R : Out (Exc V) (St ω) α) (k : Lex → St ω → Prop) : Prop :=
  (name = none ∨ name = some [] → BadIs W (cs "missing " ++ repr tt ++ cs " name") file (W.int lx.lineno) s R) ∧
  ∀ x, name = some x → x ≠ [] → FollowIs W file fp n x R k n lx [] [] [] { s with hosts := put x .empty s.hosts }
/-- The tokens outside of the entries. One that begins with `#` is skipped, and the rest of the line only if it is `#` alone and no newline was counted
since the token before. -/
def TopIs (file : V) (fp : F) (n : Nat) (R : Out (Exc V) (St ω) α) (k : St ω → Prop) : Nat → Lex → St ω → Prop
  | 0, _, s => R = (.error (.py .modelFuel), s)
  | m + 1, lx0, s => TokenIs W fp n lx0 s R fun tt lx s =>
    (tt = none → k s) ∧
    (∀ t, tt = some (35 :: t) →
      (lx.lineno = lx0.lineno ∧ t = [] → Then (W.readline fp s) R fun _ s => TopIs file fp n R k m lx s) ∧
      (¬ (lx.lineno = lx0.lineno ∧ t = []) → TopIs file fp n R k m lx s)) ∧
    (tt = some (cs "machine") → TokenIs W fp n lx s R fun name lx s => HostIs W file fp n (cs "machine") name lx s R fun lx s => TopIs file fp n R k m lx s) ∧
    (tt = some (cs "default") → HostIs W file fp n (cs "default") (some (cs "default")) lx s R fun lx s => TopIs file fp n R k m lx s) ∧
    (tt = some (cs "macdef") → TokenIs W fp n lx s R fun name lx s =>
      MacroIs W file fp name lx.lineno R (fun s => TopIs file fp n R k m lx s) n { s with macros := put name [] s.macros }) ∧
    (∀ t, tt = some t → t.head? ≠ some 35 → t ∉ [cs "machine", cs "default", cs "macdef"] → BadIs W (cs "bad toplevel token " ++ repr t) file (W.int lx.lineno) s R)

theorem bad_iff (msg : PStr) (file lineno : V) (s : St ω) (R : Out (Exc V) (St ω) α) (k : β → St ω → Prop) :
    BadIs W msg file lineno s R ↔ Then (bad W msg file lineno s) R k := (then_raise _ _ _ _).symm
theorem macro_iff (file : V) (fp : F) (name : Option PStr) (lineno : Nat) (R : Out (Exc V) (St ω) α) (k : St ω → Prop) : ∀ (n : Nat) (s : St ω),
    MacroIs W file fp name lineno R k n s ↔ Then (macroLines W file fp name lineno n s) R fun _ s => k s
  | 0, s => (then_raise _ _ _ _).symm
  | n + 1, s => by
    unfold MacroIs macroLines
    simp only [then_bind]
    refine then_congr fun line s => ?_
    by_cases h : line = []
    · subst h; simp [← bad_iff]
    · by_cases g : line = [10]
      · subst g; simp [then_pure]
      · simp only [h, g, false_implies, true_and, ne_eq, not_false_eq_true, true_implies, ite_false]
        rw [bind_run]
        unfold addLine
        cases hl : s.macros.lookup name with
        | none => simp [then_error]
        | some l =>
          simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]
          exact macro_iff file fp name lineno R k n _
theorem hash_iff (tt : PStr) : tt.head? = some 35 ↔ ∃ t, tt = 35 :: t := by cases tt <;> simp
theorem follow_iff (file : V) (fp : F) (n : Nat) (name : PStr) (R : Out (Exc V) (St ω) α) (k : Lex → St ω → Prop) :
    ∀ (m : Nat) (lx : Lex) (login account password : PStr) (s : St ω),
    FollowIs W file fp n name R k m lx login account password s ↔ Then (follow W file fp n name m lx login account password s) R k
  | 0, _, _, _, _, s => (then_raise _ _ _ _).symm
  | m + 1, lx0, login, account, password, s => by
    unfold FollowIs follow
    simp only [token_iff, then_bind]
    refine then_congr fun p s => ?_
    obtain ⟨tt, lx⟩ := p
    dsimp only
    cases tt with
    | none =>
      simp only [reduceCtorEq, false_implies, implies_true, true_and, true_or, true_implies, or_self, and_true, Option.any_none, Bool.false_eq_true, ite_false]
      rw [if_pos (by simp)]
      exact (then_ok (pushToken none lx) _ R k).symm
    | some t =>
      by_cases h : t.head? = some 35
      · obtain ⟨t, rfl⟩ := (hash_iff t).1 h
        have ne : ∀ c w, (c :: w : PStr) = 35 :: t → c = 35 := fun c w e => (List.cons.inj e).1
        have kw : ∀ w ∈ [cs "machine", cs "default", cs "macdef", cs "login", cs "user", cs "account", cs "password"], (35 :: t) ≠ w := by
          intro w hw e; subst e; revert hw; simp [cs]
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at kw
        obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := kw
        simp only [Option.some.injEq, List.cons.injEq, true_and, forall_eq', reduceCtorEq, k1, k2, k3, k4, k5, k6, k7, or_self, false_implies, List.head?_cons, ne_eq,
          not_true_eq_false, implies_true, and_true, Option.any_some, decide_true, ite_true]
        by_cases g : lx.lineno = lx0.lineno
        · simp only [g, true_implies, not_true_eq_false, false_implies, and_true, ite_true, then_bind]
          exact then_congr fun _ s => follow_iff file fp n name R k m _ _ _ _ s
        · simp only [g, false_implies, not_false_eq_true, true_implies, true_and, ite_false]
          exact follow_iff file fp n name R k m _ _ _ _ s
      · have nh : ∀ u, t ≠ 35 :: u := fun u e => h (by rw [e]; rfl)
        have d : (Option.any (fun x : PStr => decide (x.head? = some 35)) (some t)) = false := by simpa using h
        simp only [Option.some.injEq, nh, false_implies, implies_true, true_and, reduceCtorEq, false_or, forall_eq', h, ne_eq, not_false_eq_true, true_implies, d, Bool.false_eq_true,
          ite_false, List.mem_cons, List.not_mem_nil, or_false, not_or]
        by_cases a1 : t = cs "machine" ∨ t = cs "default" ∨ t = cs "macdef"
        · rw [if_pos a1]
          have : (t = cs "login" ∨ t = cs "user") = False ∧ (t = cs "account") = False ∧ (t = cs "password") = False := by
            rcases a1 with rfl | rfl | rfl <;> decide
          obtain ⟨q1, q2, q3⟩ := this
          have q4 : ¬ (¬ t = cs "machine" ∧ ¬ t = cs "default" ∧ ¬ t = cs "macdef" ∧ ¬ t = cs "login" ∧ ¬ t = cs "user" ∧ ¬ t = cs "account" ∧ ¬ t = cs "password") := by
            rintro ⟨x, y, z, _⟩; rcases a1 with h | h | h <;> contradiction
          have q5 : ¬ (¬ t = cs "machine" ∧ ¬ t = cs "default" ∧ ¬ t = cs "macdef" ∧ ¬ t = cs "login" ∧ ¬ t = cs "user") := by
            rintro ⟨x, y, z, _⟩; rcases a1 with h | h | h <;> contradiction
          simp only [not_false_eq_true, and_true, and_assoc, a1, q1, q2, q3, q5, true_implies, false_implies]
          exact (then_ok (pushToken (some t) lx) _ R k).symm
        · rw [if_neg a1]
          simp only [a1, false_implies, true_and]
          by_cases a2 : t = cs "login" ∨ t = cs "user"
          · rw [if_pos a2]
            have : (t = cs "account") = False ∧ (t = cs "password") = False := by rcases a2 with rfl | rfl <;> decide
            obtain ⟨q2, q3⟩ := this
            have q4 : ¬ (¬ t = cs "machine" ∧ ¬ t = cs "default" ∧ ¬ t = cs "macdef" ∧ ¬ t = cs "login" ∧ ¬ t = cs "user" ∧ ¬ t = cs "account" ∧ ¬ t = cs "password") := by
              rintro ⟨_, _, _, x, y, _⟩; rcases a2 with h | h <;> contradiction
            have q5 : ¬ (¬ t = cs "machine" ∧ ¬ t = cs "default" ∧ ¬ t = cs "macdef" ∧ ¬ t = cs "login" ∧ ¬ t = cs "user") := by
              rintro ⟨_, _, _, x, y⟩; rcases a2 with h | h <;> contradiction
            simp only [not_false_eq_true, and_true, a2, q2, q3, q5, true_implies, false_implies, then_bind]
            exact then_congr fun p s => follow_iff file fp n name R k m _ _ _ _ s
          · rw [if_neg a2]
            simp only [a2, false_implies, true_and]
            by_cases a3 : t = cs "account"
            · subst a3
              simp only [true_implies, ite_true, then_bind, show ¬ cs "account" = cs "password" by decide, false_implies, true_and, not_true_eq_false, false_and, and_false, and_true]
              exact then_congr fun p s => follow_iff file fp n name R k m _ _ _ _ s
            · simp only [a3, false_implies, true_and, ite_false, not_false_eq_true]
              by_cases a4 : t = cs "password"
              · subst a4
                simp only [true_implies, ite_true, then_bind, not_true_eq_false, and_false, false_implies, and_true]
                exact then_congr fun p s => follow_iff file fp n name R k m _ _ _ _ s
              · rw [not_or, not_or] at a1; rw [not_or] at a2
                simp only [a4, a1, a2, false_implies, true_and, not_false_eq_true, and_self, true_implies, ite_false]
                exact bad_iff W _ _ _ s R _
theorem host_iff (file : V) (fp : F) (n : Nat) (tt : PStr) (name : Option PStr) (lx : Lex) (s : St ω) (R : Out (Exc V) (St ω) α) (k : Lex → St ω → Prop) :
    HostIs W file fp n tt name lx s R k ↔ Then (host W file fp n tt name lx s) R k := by
  unfold HostIs host
  rcases name with _ | _ | ⟨c, x⟩
  · simp [bad_iff W _ _ _ s R k]
  · simp [bad_iff W _ _ _ s R k]
  · simp only [reduceCtorEq, Option.some.injEq, or_self, false_implies, true_and, forall_eq', ne_eq, not_false_eq_true, true_implies, then_bind]
    rw [show setHost (ω := ω) (V := V) (c :: x) .empty s = (.ok (), { s with hosts := put (c :: x) .empty s.hosts }) from rfl, then_ok]
    exact follow_iff W file fp n _ R k n _ _ _ _ _
theorem top_iff (file : V) (fp : F) (n : Nat) (R : Out (Exc V) (St ω) α) (k : St ω → Prop) : ∀ (m : Nat) (lx : Lex) (s : St ω),
    TopIs W file fp n R k m lx s ↔ Then (top W file fp n m lx s) R fun _ s => k s
  | 0, _, s => (then_raise _ _ _ _).symm
  | m + 1, lx0, s => by
    unfold TopIs top
    simp only [token_iff, host_iff, macro_iff, then_bind]
    refine then_congr fun p s => ?_
    obtain ⟨tt, lx⟩ := p
    dsimp only
    cases tt with
    | none => simp [then_pure]
    | some t =>
      by_cases h : t.head? = some 35
      · obtain ⟨t, rfl⟩ := (hash_iff t).1 h
        have kw : ∀ w ∈ [cs "machine", cs "default", cs "macdef"], (35 :: t) ≠ w := by intro w hw e; subst e; revert hw; simp [cs]
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at kw
        obtain ⟨k1, k2, k3⟩ := kw
        dsimp only; rw [if_pos h]
        simp only [Option.some.injEq, List.cons.injEq, true_and, forall_eq', reduceCtorEq, k1, k2, k3, false_implies, List.head?_cons, ne_eq,
          not_true_eq_false, implies_true, and_true, ite_true, ite_false, eq_self, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff]
        by_cases g : lx.lineno = lx0.lineno ∧ t = []
        · rw [if_pos g]
          simp only [g, true_implies, not_true_eq_false, false_implies, and_true, then_bind, and_self]
          exact then_congr fun _ s => top_iff file fp n R k m _ s
        · rw [if_neg g]
          simp only [g, false_implies, not_false_eq_true, true_implies, true_and]
          exact top_iff file fp n R k m _ s
      · have nh : ∀ u, t ≠ 35 :: u := fun u e => h (by rw [e]; rfl)
        simp only [Option.some.injEq, nh, false_implies, implies_true, true_and, reduceCtorEq, forall_eq', h, ne_eq, not_false_eq_true, true_implies,
          ite_false, List.mem_cons, List.not_mem_nil, or_false, not_or]
        by_cases a1 : t = cs "machine"
        · subst a1
          simp only [true_implies, ite_true, then_bind, show ¬ cs "machine" = cs "default" by decide, show ¬ cs "machine" = cs "macdef" by decide, false_implies, not_true_eq_false,
            false_and, and_true]
          exact then_congr fun p s => then_congr fun lx s => top_iff file fp n R k m _ s
        · simp only [a1, false_implies, true_and, ite_false, not_false_eq_true]
          by_cases a2 : t = cs "default"
          · subst a2
            simp only [true_implies, ite_true, then_bind, show ¬ cs "default" = cs "macdef" by decide, false_implies, not_true_eq_false, false_and, and_true]
            exact then_congr fun lx s => top_iff file fp n R k m _ s
          · simp only [a2, false_implies, true_and, ite_false, not_false_eq_true]
            by_cases a3 : t = cs "macdef"
            · subst a3
              simp only [true_implies, ite_true, then_bind, false_implies, not_true_eq_false, and_true]
              refine then_congr fun p s => ?_
              rw [show setMacro (ω := ω) (V := V) p.1 [] s = (.ok (), { s with macros := put p.1 [] s.macros }) from rfl, then_ok]
              exact then_congr fun _ s => top_iff file fp n R k m _ s
            · simp only [a3, false_implies, true_and, ite_false, not_false_eq_true, true_implies]
              exact bad_iff W _ _ _ s R _
end
end PyLean.CoreLibs.NetrcMod
