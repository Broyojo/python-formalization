import PyLean.CoreLibs.SubprocMod.ExecPlan

/-! `Popen._execute_child`: the exception that the parent makes from what the child said (:2125-2159), and the order of the calls with every way out. -/

set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SubprocMod.Exec

/-! ### What the child said -/

/-- The digits that `_posixsubprocess` writes for an errno (Modules/_posixsubprocess.c:851-855). -/
def hexOf (n : Nat) : Bs := if h : n = 0 then [] else hexOf (n / 16) ++ [hexDigit (n % 16)]
termination_by n
decreasing_by omega

/-- `d` is `name:hex:m`. -/
def Says (d name hex m : Bs) : Prop := d = name ++ 58 :: (hex ++ 58 :: m) ∧ 58 ∉ name ∧ 58 ∉ hex
def Ascii (l : Bs) : Prop := ∀ c ∈ l, c < 128
/-- `raise name(n, t, file)`, or `raise name(n, t)` if the file is None -/
def osExc (name : Bs) (n : Int) (t : Txt) (file : Obj) : Exc := .py name ([.int n, .text t] ++ if file = .none then [] else [file])

structure ChildLaw (f : (Txt → Builtin) → (Int → R Txt) → Bs → Obj → Obj → Exc) : Prop where
  /-- An errno with its text; the file is `cwd` if the child said that `chdir` failed, no file if it failed before exec, else the program as it was given. -/
  os : ∀ b st d name hex m u cwd exe n t, Says d name hex m → decode m = some u → Ascii name → b name = .cls true → hexInt hex = some n →
    (n ≠ 0 ∧ st n = .ok t ∨ n = 0 ∧ t = if u = tx "noexec:chdir" ∨ u = tx "noexec" then [] else u) →
    f b st d cwd exe = osExc name n t (if u = tx "noexec:chdir" then cwd else if u = tx "noexec" then .none else exe)
  /-- `os.strerror` fails -/
  noText : ∀ b st d name hex m u cwd exe n e, Says d name hex m → decode m = some u → Ascii name → b name = .cls true → hexInt hex = some n → n ≠ 0 →
    st n = .error e → f b st d cwd exe = e
  noInt : ∀ b st d name hex m u cwd exe, Says d name hex m → decode m = some u → Ascii name → b name = .cls true → hex ≠ [] → hexInt hex = none →
    f b st d cwd exe = .py (tx "ValueError") [.text (tx "invalid literal for int() with base 16: " ++ (reprB (hex.take 200)).take 200)]
  /-- No errno, or a class that is not under OSError: the text of the child -/
  plain : ∀ b st d name hex m u cwd exe, Says d name hex m → decode m = some u → Ascii name → (b name = .cls false ∨ b name = .cls true ∧ hex = []) →
    f b st d cwd exe = .py name [.text u]
  /-- A name that `builtins` has not, as `SubprocessError` -/
  sub : ∀ b st d name hex m u cwd exe, Says d name hex m → decode m = some u → Ascii name → b name = .missing → f b st d cwd exe = .py subErr [.text u]
  object : ∀ b st d name hex m u cwd exe, Says d name hex m → decode m = some u → Ascii name → b name = .object →
    f b st d cwd exe = .py (tx "TypeError") [.text (tx "issubclass() arg 1 must be a class")]
  name : ∀ b st d a c r hex m u cwd exe, Says d (a ++ c :: r) hex m → decode m = some u → Ascii a → 128 ≤ c →
    f b st d cwd exe = .py (tx "UnicodeDecodeError") [.text (tx "ascii"), .bytes (a ++ c :: r), .int a.length, .int (a.length + 1), .text (tx "ordinal not in range(128)")]
  /-- Fewer than two colons, or a text that is not UTF-8 -/
  bad : ∀ b st d cwd exe, (∀ name hex m, Says d name hex m → decode m = none) → b subErr = .missing →
    f b st d cwd exe = .py subErr [.text (tx "Bad exception data from child: " ++ reprB d)]
/-- `int(_, 16)` reads the digits of the child back. -/
def HexLaw : Prop := ∀ n, 0 < n → hexInt (hexOf n) = some (n : Int) ∧ 58 ∉ hexOf n

theorem take_not {l r : Bs} (h : 58 ∉ l) : (l ++ 58 :: r).takeWhile (· != 58) = l ∧ (l ++ 58 :: r).dropWhile (· != 58) = 58 :: r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    have : (a != 58) = true := by simpa using fun e => h.1 e.symm
    simp [this, ih h.2]
theorem split3_of {d name hex m} (h : Says d name hex m) : split3 d = some (name, hex, m) := by
  obtain ⟨rfl, h1, h2⟩ := h
  simp [split3, take_not h1, take_not h2]
theorem drop_split (d : Bs) : d.dropWhile (· != 58) = [] ∨ ∃ a r, d = a ++ 58 :: r ∧ 58 ∉ a := by
  induction d with
  | nil => simp
  | cons c d ih =>
    by_cases hc : c = 58
    · right; exact ⟨[], d, by simp [hc], by simp⟩
    · have : (c != 58) = true := by simpa using hc
      rcases ih with h | ⟨a, r, h, ha⟩
      · left; simp [this, h]
      · right; exact ⟨c :: a, r, by simp [h], by simp only [List.mem_cons, not_or]; exact ⟨fun e => hc e.symm, ha⟩⟩
theorem split3_some {d p} (h : split3 d = some p) : Says d p.1 p.2.1 p.2.2 := by
  rcases drop_split d with h1 | ⟨a, r, rfl, ha⟩
  · simp [split3, h1] at h
  rcases drop_split r with h1 | ⟨a', r', rfl, ha'⟩
  · simp [split3, take_not ha, h1] at h
  · have : Says (a ++ 58 :: (a' ++ 58 :: r')) a a' r' := ⟨rfl, ha, ha'⟩
    rw [split3_of this] at h; cases h; exact this
theorem parts_of {d name hex m u} (h : Says d name hex m) (hu : decode m = some u) : parts d = (name, hex, u) := by simp [parts, split3_of h, hu]
theorem ascii_none {l : Bs} (h : Ascii l) : l.findIdx? (fun c => decide (128 ≤ c)) = none := by
  rw [List.findIdx?_eq_none_iff]; intro c hc; have := h c hc; simp; omega

theorem child_law : ChildLaw childExc := by
  constructor
  case os =>
    intro b st d name hex m u cwd exe n t h hu ha hb hn ht
    have h0 : hex.isEmpty = false := by cases hex with
      | nil => rw [show hexInt [] = none from by decide] at hn; cases hn
      | cons => rfl
    simp only [childExc, parts_of h hu, ascii_none ha, hb, h0, hn, osExc, Bool.false_eq_true, ite_false]
    by_cases h1 : u = tx "noexec:chdir"
    · rcases ht with ⟨h2, h3⟩ | ⟨rfl, rfl⟩
      · by_cases hc : cwd = .none <;> simp [h1, h2, h3, hc]
      · by_cases hc : cwd = .none <;> simp [h1, hc]
    · by_cases h1' : u = tx "noexec"
      · have hh : ¬(tx "noexec" = tx "noexec:chdir") := by decide
        rcases ht with ⟨h2, h3⟩ | ⟨rfl, rfl⟩
        · simp [hh, h1', h2, h3]
        · simp [hh, h1']
      · rcases ht with ⟨h2, h3⟩ | ⟨rfl, rfl⟩
        · by_cases hc : exe = .none <;> simp [h1, h1', h2, h3, hc]
        · by_cases hc : exe = .none <;> simp [h1, h1', hc]
  case noText =>
    intro b st d name hex m u cwd exe n e h hu ha hb hn hz ht
    have h0 : hex.isEmpty = false := by cases hex with
      | nil => rw [show hexInt [] = none from by decide] at hn; cases hn
      | cons => rfl
    simp only [childExc, parts_of h hu, ascii_none ha, hb, h0, hn, hz, Bool.false_eq_true, ite_false, ne_eq, not_false_eq_true, ite_true, ht]
  case noInt =>
    intro b st d name hex m u cwd exe h hu ha hb hh hn
    have h0 : hex.isEmpty = false := by simpa using hh
    simp only [childExc, parts_of h hu, ascii_none ha, hb, h0, hn, Bool.false_eq_true, ite_false]
  case plain =>
    intro b st d name hex m u cwd exe h hu ha hb
    rcases hb with hb | ⟨hb, rfl⟩ <;> simp [childExc, parts_of h hu, ascii_none ha, hb]
  case sub => intro b st d name hex m u cwd exe h hu ha hb; simp [childExc, parts_of h hu, ascii_none ha, hb]
  case object => intro b st d name hex m u cwd exe h hu ha hb; simp [childExc, parts_of h hu, ascii_none ha, hb, typeErr]
  case name =>
    intro b st d a c r hex m u cwd exe h hu ha hc
    have : (a ++ c :: r).findIdx? (fun c => decide (128 ≤ c)) = some a.length := by
      rw [List.findIdx?_append, ascii_none ha]; simp [List.findIdx?_cons, hc]
    simp only [childExc, parts_of h hu, this]
  case bad =>
    intro b st d cwd exe h hb
    have : parts d = (subErr, [48], tx "Bad exception data from child: " ++ reprB d) := by
      unfold parts
      rcases hs : split3 d with _ | ⟨n, x, m⟩
      · rfl
      · have := h _ _ _ (split3_some hs); simp only at this; simp [this]
    have ha : subErr.findIdx? (fun c => decide (128 ≤ c)) = none := by decide
    simp only [childExc, this, ha, hb]

theorem digit_val {k : Nat} (h : k < 16) : digitVal (hexDigit k) = some k ∧ hexDigit k ≠ 95 ∧ hexDigit k ≠ 58 ∧ isSpace (hexDigit k) = false ∧ hexDigit k ≠ 43 ∧ hexDigit k ≠ 45 ∧
    hexDigit k ≠ 120 ∧ hexDigit k ≠ 88 := by
  have : ∀ k < 16, digitVal (hexDigit k) = some k ∧ hexDigit k ≠ 95 ∧ hexDigit k ≠ 58 ∧ isSpace (hexDigit k) = false ∧ hexDigit k ≠ 43 ∧ hexDigit k ≠ 45 ∧
    hexDigit k ≠ 120 ∧ hexDigit k ≠ 88 := by decide
  exact this k h
theorem hexOf_mem (n : Nat) : ∀ c ∈ hexOf n, ∃ k < 16, c = hexDigit k := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    rw [hexOf] at hc
    split at hc
    · cases hc
    · rcases List.mem_append.1 hc with hc | hc
      · exact ih (n / 16) (by omega) c hc
      · simp at hc; exact ⟨n % 16, by omega, hc⟩
theorem hexDigits_of (n : Nat) (hn : 0 < n) : ∀ u r, hexDigits u 0 (hexOf n ++ r) = hexDigits true n r := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro u r
    obtain ⟨h1, h2, _⟩ := digit_val (k := n % 16) (by omega)
    rw [hexOf, dif_neg (by omega)]
    by_cases h0 : n / 16 = 0
    · have : hexOf 0 = [] := by rw [hexOf]; rfl
      rw [h0, this]
      simp only [List.nil_append, List.cons_append, hexDigits, h1, h2, ite_false]
      congr 1; omega
    · rw [List.append_assoc, ih (n / 16) (by omega) (by omega)]
      simp only [List.nil_append, List.cons_append, hexDigits, h1, h2, ite_false]
      congr 1; omega
theorem drop_none {l : Bs} (h : ∀ c ∈ l, isSpace c = false) : l.dropWhile isSpace = l := by
  cases l with | nil => rfl | cons a l => simp [h a (by simp)]
theorem hex_law : HexLaw := by
  intro n hn
  have hm := hexOf_mem n
  refine ⟨?_, fun h => by obtain ⟨k, hk, h⟩ := hm _ h; exact (digit_val hk).2.2.1 h.symm⟩
  have hs : ∀ c ∈ hexOf n, isSpace c = false := fun c hc => by obtain ⟨k, hk, rfl⟩ := hm c hc; exact (digit_val hk).2.2.2.1
  have hd := hexDigits_of n hn false []
  rw [List.append_nil] at hd
  have hd : hexDigits false 0 (hexOf n) = some n := hd
  unfold hexInt
  rw [drop_none hs, drop_none (fun c hc => hs c (List.mem_reverse.1 hc)), List.reverse_reverse]
  generalize hexOf n = l at hm hd
  have h1 : ∀ c ∈ l, c ≠ 43 ∧ c ≠ 45 ∧ c ≠ 120 ∧ c ≠ 88 := fun c hc => by
    obtain ⟨k, hk, rfl⟩ := hm c hc; exact (digit_val hk).2.2.2.2
  have h2 : signOf l = (false, l) := by
    unfold signOf; split
    · exact absurd rfl (h1 43 (by simp)).1
    · exact absurd rfl (h1 45 (by simp)).2.1
    · rfl
  have h3 : unsigned l = some n := by
    unfold unsigned; split
    · rename_i x b
      have := h1 x (by simp)
      rw [if_neg (by rintro (h | h); exact this.2.2.1 h; exact this.2.2.2 h), hd]
    · exact hd
  rw [h2]; simp only [h3]; rfl

/-! ### The calls in order -/

section
variable {σ : Type} (S : Sys σ)

/-- While the write end is under 3 it is duplicated; `low` are the numbers under 3 that came up, `x` the end that is not, or what `os.dup` raised. -/
inductive Dups : Int → St σ → List Int → R Int → St σ → Prop
  | done {w s} : 3 ≤ w → Dups w s [] (.ok w) s
  | fail {w s e s'} : w < 3 → lift (S.dup w) s = (.error e, s') → Dups w s [w] (.error e) s'
  | next {w s w' s' l x t} : w < 3 → lift (S.dup w) s = (.ok w', s') → Dups w' s' l x t → Dups w s (w :: l) x t
/-- They are closed in this order, up to the first that fails. -/
inductive Shut : List Int → St σ → R Unit → St σ → Prop
  | done {s} : Shut [] s (.ok ()) s
  | fail {x l s e s'} : lift (S.close x) s = (.error e, s') → Shut (x :: l) s (.error e) s'
  | next {x l s s' r t} : lift (S.close x) s = (.ok (), s') → Shut l s' r t → Shut (x :: l) s r t
/-- Parts of at most 50000 bytes are read and joined to `d`, up to an empty one, or until there are more than 50000 bytes, or until a read fails. -/
inductive Reads (fd : Int) : Bs → St σ → R Bs → St σ → Prop
  | fail {d s e s'} : lift (S.read fd 50000) s = (.error e, s') → Reads fd d s (.error e) s'
  | last {d s p s'} : lift (S.read fd 50000) s = (.ok p, s') → p = [] ∨ 50000 < (d ++ p).length → Reads fd d s (.ok (d ++ p)) s'
  | more {d s p s' r t} : lift (S.read fd 50000) s = (.ok p, s') → p ≠ [] → (d ++ p).length ≤ 50000 → Reads fd (d ++ p) s' r t → Reads fd d s r t
/-- `e` goes out and each descriptor of the list is closed on the way, also if a close before it failed; the exception of a close takes the place of the one before. -/
def leave (e : Exc) : List Int → St σ → R Unit × St σ
  | [], s => (.error e, s)
  | x :: l, s => match lift (S.close x) s with
    | (.ok _, s) => leave e l s
    | (.error e, s) => leave e l s

/-- The start went well: the values are made, the audit hook agrees, posix_spawn cannot be used, and the error pipe is open, with its write end above 2. `os.dup` gives a descriptor that is not open, so at most three numbers under 3 come up. -/
def Opened (c : In) (s : St σ) (l : List Obj) (x : Obj) (r w : Int) (s' : St σ) : Prop :=
  ∃ s1 s2 w0 s3 low, prep S.android c = .ok (l, x) ∧ lift (S.audit x l c.cwd c.env) s = (.ok (), s1) ∧ canSpawn S.posixSpawn S.closeFrom c x = .ok false ∧
    lift S.pipe s1 = (.ok (r, w0), s2) ∧ Dups S w0 s2 low (.ok w) s3 ∧ low.length ≤ 3 ∧ Shut S low s3 (.ok ()) s'
/-- The child runs, or has failed: `_fork_exec` gave the pid `pid`. -/
def Forked (c : In) (s : St σ) (r w : Int) (x : Obj) (s' : St σ) : Prop :=
  ∃ l s1 k pid s2, Opened S c s l x r w s1 ∧ plan S.environPath c l x r w = .ok k ∧ lift (S.fork k) s1 = (.ok pid, s2) ∧
    s' = { s2 with pid := some pid, created := true }
/-- ... and all that the child said is read, and the pipe is closed. -/
def Heard (c : In) (s : St σ) (x : Obj) (d : Bs) (s' : St σ) : Prop :=
  ∃ r w s1 s2 s3 s4, Forked S c s r w x s1 ∧ lift (S.close w) s1 = (.ok (), s2) ∧ lift (S.closeEnds c.ends) s2 = (.ok (), s3) ∧ Reads S r [] s3 (.ok d) s4 ∧
    lift (S.close r) s4 = (.ok (), s')
end

/-- Every way through `_execute_child`. -/
structure WaysLaw (f : {σ : Type} → Sys σ → In → St σ → R Unit × St σ) : Prop where
  args : ∀ {σ} (S : Sys σ) c s e, prep S.android c = .error e → f S c s = (.error e, s)
  audit : ∀ {σ} (S : Sys σ) c s l x e s', prep S.android c = .ok (l, x) → lift (S.audit x l c.cwd c.env) s = (.error e, s') → f S c s = (.error e, s')
  choice : ∀ {σ} (S : Sys σ) c s l x s' e, prep S.android c = .ok (l, x) → lift (S.audit x l c.cwd c.env) s = (.ok (), s') → canSpawn S.posixSpawn S.closeFrom c x = .error e →
    f S c s = (.error e, s')
  /-- `_posix_spawn` is all that is left: it stores the pid that it made. -/
  spawn : ∀ {σ} (S : Sys σ) c s l x s' pid r o, prep S.android c = .ok (l, x) → lift (S.audit x l c.cwd c.env) s = (.ok (), s') → canSpawn S.posixSpawn S.closeFrom c x = .ok true →
    S.spawn ⟨l, x, c.env, c.restore, c.closeFds, c.ends⟩ s'.out = ((pid, r), o) →
    f S c s = (r, ⟨pid <|> s'.pid, pid.isSome || s'.created, s'.returncode, o⟩)
  pipe : ∀ {σ} (S : Sys σ) c s l x s' e s2, prep S.android c = .ok (l, x) → lift (S.audit x l c.cwd c.env) s = (.ok (), s') → canSpawn S.posixSpawn S.closeFrom c x = .ok false →
    lift S.pipe s' = (.error e, s2) → f S c s = (.error e, s2)
  /-- If a dup fails, or a close of a number under 3, nothing more is closed. -/
  dup : ∀ {σ} (S : Sys σ) c s l x s' r w s2 low e s3, prep S.android c = .ok (l, x) → lift (S.audit x l c.cwd c.env) s = (.ok (), s') → canSpawn S.posixSpawn S.closeFrom c x = .ok false →
    lift S.pipe s' = (.ok (r, w), s2) → Dups S w s2 low (.error e) s3 → low.length ≤ 3 → f S c s = (.error e, s3)
  low : ∀ {σ} (S : Sys σ) c s l x s' r w s2 low w' s3 e s4, prep S.android c = .ok (l, x) → lift (S.audit x l c.cwd c.env) s = (.ok (), s') → canSpawn S.posixSpawn S.closeFrom c x = .ok false →
    lift S.pipe s' = (.ok (r, w), s2) → Dups S w s2 low (.ok w') s3 → low.length ≤ 3 → Shut S low s3 (.error e) s4 → f S c s = (.error e, s4)
  /-- The arguments of `_fork_exec` cannot be made: both ends of the pipe are closed. -/
  plan : ∀ {σ} (S : Sys σ) c s l x r w s' e, Opened S c s l x r w s' → plan S.environPath c l x r w = .error e → f S c s = leave S e [w, r] s'
  fork : ∀ {σ} (S : Sys σ) c s l x r w s' k e s2, Opened S c s l x r w s' → Exec.plan S.environPath c l x r w = .ok k → lift (S.fork k) s' = (.error e, s2) →
    f S c s = leave S e [w, r] s2
  /-- The write end cannot be closed, `_close_pipe_fds` fails or a read fails: the read end is closed, nobody waits for the child. -/
  closeW : ∀ {σ} (S : Sys σ) c s r w x s1 e s2, Forked S c s r w x s1 → lift (S.close w) s1 = (.error e, s2) → f S c s = leave S e [r] s2
  ends : ∀ {σ} (S : Sys σ) c s r w x s1 s2 e s3, Forked S c s r w x s1 → lift (S.close w) s1 = (.ok (), s2) → lift (S.closeEnds c.ends) s2 = (.error e, s3) →
    f S c s = leave S e [r] s3
  read : ∀ {σ} (S : Sys σ) c s r w x s1 s2 s3 e s4, Forked S c s r w x s1 → lift (S.close w) s1 = (.ok (), s2) → lift (S.closeEnds c.ends) s2 = (.ok (), s3) →
    Reads S r [] s3 (.error e) s4 → f S c s = leave S e [r] s4
  closeR : ∀ {σ} (S : Sys σ) c s r w x s1 s2 s3 d s4 e s5, Forked S c s r w x s1 → lift (S.close w) s1 = (.ok (), s2) → lift (S.closeEnds c.ends) s2 = (.ok (), s3) →
    Reads S r [] s3 (.ok d) s4 → lift (S.close r) s4 = (.error e, s5) → f S c s = (.error e, s5)
  /-- The child said nothing: exec has worked. -/
  good : ∀ {σ} (S : Sys σ) c s x s', Heard S c s x [] s' → f S c s = (.ok (), s')
  /-- The child said something: it is waited for once, `returncode` is its exit code, or sys.maxsize if the answer is about another one, or stays if there is no such child; then the exception is raised. -/
  bad : ∀ {σ} (S : Sys σ) c s x d s' p sts s2, Heard S c s x d s' → d ≠ [] → lift (S.waitpid (s'.pid.getD 0)) s' = (.ok (p, sts), s2) →
    f S c s = (.error (childExc S.builtin S.strerror d c.cwd x), { s2 with returncode := some (if some p = s'.pid then S.exitcode sts else 9223372036854775807) })
  noChild : ∀ {σ} (S : Sys σ) c s x d s' i s2, Heard S c s x d s' → d ≠ [] → lift (S.waitpid (s'.pid.getD 0)) s' = (.error (.ext i true), s2) →
    f S c s = (.error (childExc S.builtin S.strerror d c.cwd x), s2)
  waitFails : ∀ {σ} (S : Sys σ) c s x d s' e s2, Heard S c s x d s' → d ≠ [] → lift (S.waitpid (s'.pid.getD 0)) s' = (.error e, s2) → (∀ i, e ≠ .ext i true) →
    f S c s = (.error e, s2)

/-! ### Proofs -/

section
variable {σ : Type} {S : Sys σ}
theorem dups_eq {w s l x t} (h : Dups S w s l x t) : ∀ n low, l.length < n → highEnd S n w low s = (x.map fun w => (w, low ++ l), t) := by
  induction h with
  | @done w s h =>
    intro n low hn
    have : ¬w < 3 := by omega
    cases n with | zero => cases hn | succ n => simp [highEnd, this, Except.map]
  | fail h h1 =>
    intro n low hn
    cases n with | zero => cases hn | succ n => simp [highEnd, h, h1, Res.bind, Except.map]
  | next h h1 _ ih =>
    intro n low hn
    cases n with
    | zero => cases hn
    | succ n => simp only [highEnd, h, h1, Res.bind, ite_true]; rw [ih n _ (by simpa using hn)]; simp
theorem shut_eq {l s r t} (h : Shut S l s r t) : closeAll S l s = (r, t) := by
  induction h with
  | done => rfl
  | fail h => simp [closeAll, h, Res.bind]
  | next h _ ih => simp [closeAll, h, Res.bind, ih]
theorem reads_eq {fd d s r t} (h : Reads S fd d s r t) : ∀ n, d.length ≤ 50000 → 50001 ≤ n + d.length → readErr S fd n d s = (r, t) := by
  induction h with
  | fail h => intro n h1 h2; cases n with | zero => omega | succ n => simp [readErr, h, Res.bind]
  | last h hp =>
    intro n h1 h2; cases n with
    | zero => omega
    | succ n =>
      simp only [readErr, h, Res.bind]
      rw [if_pos (by simpa using hp)]
  | @more d s p s' r t h hp hl _ ih =>
    intro n h1 h2; cases n with
    | zero => omega
    | succ n =>
      simp only [readErr, h, Res.bind]
      rw [if_neg (by simp only [Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq, not_or]; exact ⟨hp, by omega⟩)]
      have : 0 < p.length := List.length_pos_iff.2 hp
      exact ih n hl (by rw [List.length_append]; omega)

/-- What follows once the pipe is open -/
def after (S : Sys σ) (c : In) (args : List Obj) (exe : Obj) (r w : Int) (s : St σ) : Res σ Unit :=
  (Res.closing S (Res.bind (Res.closing S (match plan S.environPath c args exe r w with
      | .error e => (.error e, s)
      | .ok f => (lift (S.fork f) s).bind fun pid s => (.ok (), { s with pid := some pid, created := true })) w) fun _ s =>
    (lift (S.closeEnds c.ends) s).bind fun _ s => readErr S r 50002 [] s) r).bind fun d s =>
  if d.isEmpty then (.ok (), s) else (reap S s).bind fun _ s => (.error (childExc S.builtin S.strerror d c.cwd exe), s)
theorem opened_eq {c s l x r w s'} (h : Opened S c s l x r w s') : executeChild S c s = after S c l x r w s' := by
  obtain ⟨s1, s2, w0, s3, low, h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [executeChild, h1, h2, h3, h4, Res.bind, dups_eq h5 4 [] (by omega), Except.map, List.nil_append, shut_eq h7]
  rfl
/-- The part after the fork -/
theorem forked_eq {c s r w x s'} (h : Forked S c s r w x s') : executeChild S c s =
    (Res.closing S (Res.bind (Res.closing S ((.ok (), s') : Res σ Unit) w) fun _ s =>
      (lift (S.closeEnds c.ends) s).bind fun _ s => readErr S r 50002 [] s) r).bind fun d s =>
    if d.isEmpty then (.ok (), s) else (reap S s).bind fun _ s => (.error (childExc S.builtin S.strerror d c.cwd x), s) := by
  obtain ⟨l, s1, k, pid, s2, h1, h2, h3, rfl⟩ := h
  rw [opened_eq h1]; simp only [after, h2, h3, Res.bind]
theorem heard_eq {c s x d s'} (h : Heard S c s x d s') : executeChild S c s =
    if d.isEmpty then (.ok (), s') else (reap S s').bind fun _ s => (.error (childExc S.builtin S.strerror d c.cwd x), s) := by
  obtain ⟨r, w, s1, s2, s3, s4, h1, h2, h3, h4, h5⟩ := h
  rw [forked_eq h1]
  simp only [Res.closing, h2, Res.bind, h3, reads_eq h4 50002 (by simp) (by simp), h5]
end
theorem ways_law : WaysLaw executeChild := by
  constructor
  case args => intro σ S c s e h; simp only [executeChild, h]
  case audit => intro σ S c s l x e s' h h1; simp only [executeChild, h, h1, Res.bind]
  case choice => intro σ S c s l x s' e h h1 h2; simp only [executeChild, h, h1, h2, Res.bind]
  case spawn => intro σ S c s l x s' pid r o h h1 h2 h3; simp only [executeChild, h, h1, h2, h3, Res.bind]
  case pipe => intro σ S c s l x s' e s2 h h1 h2 h3; simp only [executeChild, h, h1, h2, h3, Res.bind]
  case dup =>
    intro σ S c s l x s' r w s2 low e s3 h h1 h2 h3 h4 h5
    simp only [executeChild, h, h1, h2, h3, Res.bind, dups_eq h4 4 [] (by omega), Except.map]
  case low =>
    intro σ S c s l x s' r w s2 low w' s3 e s4 h h1 h2 h3 h4 h5 h6
    simp only [executeChild, h, h1, h2, h3, Res.bind, dups_eq h4 4 [] (by omega), Except.map, List.nil_append, shut_eq h6]
  case plan =>
    intro σ S c s l x r w s' e h h1
    rw [opened_eq h]
    simp only [after, h1, Res.closing, leave]
    rcases lift (S.close w) s' with ⟨e1 | u, s1⟩ <;> simp only [Res.bind] <;> rcases lift (S.close r) s1 with ⟨e2 | u, s2⟩ <;> rfl
  case fork =>
    intro σ S c s l x r w s' k e s2 h h1 h2
    rw [opened_eq h]
    simp only [after, h1, h2, Res.closing, leave, Res.bind]
    rcases lift (S.close w) s2 with ⟨e1 | u, s1⟩ <;> simp only [Res.bind] <;> rcases lift (S.close r) s1 with ⟨e2 | u, s2⟩ <;> rfl
  case closeW =>
    intro σ S c s r w x s1 e s2 h h1
    rw [forked_eq h]
    simp only [Res.closing, h1, leave, Res.bind]
    rcases lift (S.close r) s2 with ⟨e2 | u, s3⟩ <;> rfl
  case ends =>
    intro σ S c s r w x s1 s2 e s3 h h1 h2
    rw [forked_eq h]
    simp only [Res.closing, h1, h2, leave, Res.bind]
    rcases lift (S.close r) s3 with ⟨e2 | u, s3⟩ <;> rfl
  case read =>
    intro σ S c s r w x s1 s2 s3 e s4 h h1 h2 h3
    rw [forked_eq h]
    simp only [Res.closing, h1, h2, leave, Res.bind, reads_eq h3 50002 (by simp) (by simp)]
    rcases lift (S.close r) s4 with ⟨e2 | u, s3⟩ <;> rfl
  case closeR =>
    intro σ S c s r w x s1 s2 s3 d s4 e s5 h h1 h2 h3 h4
    rw [forked_eq h]
    simp only [Res.closing, h1, h2, leave, Res.bind, reads_eq h3 50002 (by simp) (by simp), h4]
  case good => intro σ S c s x s' h; rw [heard_eq h]; rfl
  case bad =>
    intro σ S c s x d s' p sts s2 h hd h1
    rw [heard_eq h, if_neg (by simpa using hd)]
    have h2 : s2.pid = s'.pid := by unfold lift at h1; injection h1 with _ h1; rw [← h1]
    simp only [reap, h1, Res.bind, h2]; rfl
  case noChild =>
    intro σ S c s x d s' i s2 h hd h1
    rw [heard_eq h, if_neg (by simpa using hd)]
    simp only [reap, h1, Res.bind]
  case waitFails =>
    intro σ S c s x d s' e s2 h hd h1 he
    rw [heard_eq h, if_neg (by simpa using hd)]
    have : reap S s' = (.error e, s2) := by
      unfold reap; rw [h1]
      match e, he with
      | .ext i true, he => exact absurd rfl (he i)
      | .ext i false, _ => rfl
      | .py _ _, _ => rfl
      | .fuel, _ => rfl
    rw [this]; rfl

/-- The whole of `_execute_child`: the arguments and the program, the choice of posix_spawn, what `_fork_exec` gets, the exception for what the child said, and the order of the calls with every way out. -/
def ExecLaw : Prop := ArgsLaw prep ∧ SpawnLaw canSpawn ∧ PlanLaw plan ∧ ChildLaw childExc ∧ HexLaw ∧ WaysLaw executeChild
theorem execLaw_proven : ExecLaw := ⟨args_law, spawn_law, plan_law, child_law, hex_law, ways_law⟩
end PyLean.CoreLibs.SubprocMod.Exec
