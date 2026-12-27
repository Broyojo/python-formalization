import PyLean.CoreLibs.NetrcMod.Spec

/-! The rows of Lib/netrc.py: the outcome of each function, and that there is no other one. -/

namespace PyLean.CoreLibs.NetrcMod

open PyLean PyLean.CoreLibs.Cli

section
variable {ω V F α β : Type} (W : World ω V F)

/-! ### `_can_security_check`, `_getpwuid`, `_security_check` -/

/-- `os.name` is asked first, `hasattr` only for "posix". -/
def CanIs (s : St ω) (R : Out (Exc V) (St ω) α) (k : Bool → St ω → Prop) : Prop :=
  Then (W.osName s) R fun name s => (name ≠ cs "posix" → k false s) ∧ (name = cs "posix" → Then (W.hasGetuid s) R k)
theorem can_iff (s : St ω) (R : Out (Exc V) (St ω) α) (k : Bool → St ω → Prop) : CanIs W s R k ↔ Then (canCheck W s) R k := by
  unfold CanIs canCheck
  simp only [then_bind]
  refine then_congr fun name s => ?_
  by_cases h : name = cs "posix" <;> simp [h, then_pure]
/-- The name that `pwd` has for the number; `uid N` if the import or the lookup raises an ImportError or a LookupError. Any other exception passes. -/
def PwIs (uid : Int) (s : St ω) (R : Out (Exc V) (St ω) α) (k : PStr → St ω → Prop) : Prop :=
  let other (e : Exc V) (s : St ω) : Prop := (W.isLookup e = true → k (cs ("uid " ++ toString uid)) s) ∧ (W.isLookup e = false → R = (.error e, s))
  Tries (W.importPwd s) (fun _ s => Tries (W.pwName uid s) k other) other
theorem pw_iff (uid : Int) (s : St ω) (R : Out (Exc V) (St ω) α) (k : PStr → St ω → Prop) : PwIs W uid s R k ↔ Then (getpw W uid s) R k := by
  unfold PwIs getpw
  rw [then_try, bind_run]
  rcases W.importPwd s with ⟨e | u, s1⟩
  · simp only [tries_error]; cases h : W.isLookup e <;> simp [then_pure]
  · simp only [tries_ok]; refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
    cases h : W.isLookup e <;> simp [then_pure]
/-- An owner that is not the current user is an error with both names, that of the owner looked up first; else any permission for the group or for others is
an error. Both errors have neither file nor line. -/
def SecurityIs (fp : F) (s : St ω) (R : Out (Exc V) (St ω) Unit) : Prop :=
  let error (msg : PStr) (s : St ω) : Prop := R = (.error (.parse { filename := W.none, lineno := W.none, msg := W.str msg, args := [W.str msg] }), s)
  Then (W.fileno fp s) R fun fd s => Then (W.fstat fd s) R fun st s => Then (W.getuid s) R fun me s =>
    (st.1 ≠ me → PwIs W st.1 s R fun owner s => PwIs W me s R fun user s =>
      error (cs "~/.netrc file owner (" ++ owner ++ cs ") does not match current user (" ++ user ++ cs ")") s) ∧
    (st.1 = me → st.2 &&& 0o77 ≠ 0 → error (cs "~/.netrc access too permissive: access permissions must restrict access to only the owner") s) ∧
    (st.1 = me → st.2 &&& 0o77 = 0 → R = (.ok (), s))
theorem security_iff (fp : F) (s : St ω) (R : Out (Exc V) (St ω) Unit) : SecurityIs W fp s R ↔ R = security W fp s := by
  rw [← then_last]
  unfold SecurityIs security
  simp only [pw_iff, then_bind]
  refine then_congr fun fd s => then_congr fun st s => then_congr fun me s => ?_
  by_cases h : st.1 = me
  · by_cases g : st.2 &&& 0o77 = 0
    · simp [h, g, then_pure]
    · simp [h, g, then_raise, errInit]
  · simp only [h, ne_eq, not_false_eq_true, true_implies, false_implies, and_true, ite_true, then_bind, then_raise, errInit, Option.getD_none]

/-! ### `_parse`, `__init__` -/

/-- The entries in their order: those with the login "anonymous" need no check; the first other one has the security check made, whose outcome is the
outcome. The empty dict of an unfinished entry has no `[0]`. -/
def CheckIs (fp : F) (l : List Entry) (s : St ω) (R : Out (Exc V) (St ω) Unit) : Prop :=
  let anonymous (e : Entry) : Prop := ∃ a p, e = .auth (cs "anonymous") a p
  ((∀ e ∈ l, anonymous e) → R = (.ok (), s)) ∧
  ∀ before e after, l = before ++ e :: after → (∀ x ∈ before, anonymous x) →
    (∀ u a p, e = .auth u a p → u ≠ cs "anonymous" → SecurityIs W fp s R) ∧ (e = .empty → R = (.error (.py (.keyError "0")), s))
theorem check_iff (fp : F) (s : St ω) (R : Out (Exc V) (St ω) Unit) : ∀ l, CheckIs W fp l s R ↔ R = checkHosts W fp l s
  | [] => by simp [CheckIs, checkHosts, pure_run]
  | e :: l => by
    have ih := check_iff fp s R l
    unfold CheckIs at ih ⊢
    unfold checkHosts login0
    cases e with
    | empty =>
      rw [bind_run]; dsimp only [raise]
      constructor
      · rintro ⟨_, h⟩; exact (h [] .empty l rfl (by simp)).2 rfl
      · rintro rfl
        refine ⟨fun h => ?_, fun b x a hb ho => ?_⟩
        · obtain ⟨a, p, h⟩ := h .empty (by simp); cases h
        · cases b with
          | nil => cases hb; exact ⟨fun _ _ _ h => by simp at h, fun _ => rfl⟩
          | cons y b => obtain ⟨rfl, _⟩ := List.cons.inj hb; obtain ⟨a, p, h⟩ := ho .empty (by simp); cases h
    | auth u a p =>
      rw [bind_run]; dsimp only [pure]
      by_cases h : u = cs "anonymous"
      · subst h
        rw [if_neg (by simp), ← ih]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun g => h1 (by simpa using g), fun b x a' hb ho => h2 (.auth (cs "anonymous") a p :: b) x a' (by rw [hb]; rfl) (by simpa using ho)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨fun g => h1 fun e he => g e (by simp [he]), fun b x a' hb ho => ?_⟩
          cases b with
          | nil => cases hb; exact ⟨fun u _ _ h g => by cases h; exact absurd rfl g, fun h => by cases h⟩
          | cons y b => obtain ⟨rfl, hb⟩ := List.cons.inj hb; exact h2 b x a' (List.cons.inj hb).2 fun z hz => ho z (by simp [hz])
      · rw [if_pos h, ← security_iff]
        constructor
        · rintro ⟨_, h2⟩; exact (h2 [] _ l rfl (by simp)).1 u a p rfl h
        · intro hs
          refine ⟨fun g => ?_, fun b x a' hb ho => ?_⟩
          · obtain ⟨a, p, g⟩ := g (.auth u a p) (by simp); cases g; exact absurd rfl h
          · cases b with
            | nil => cases hb; exact ⟨fun _ _ _ _ _ => hs, fun h => by cases h⟩
            | cons y b => obtain ⟨rfl, _⟩ := List.cons.inj hb; obtain ⟨a, p, g⟩ := ho (.auth u a p) (by simp); cases g; exact absurd rfl h
/-- The whole text is read first, with a new lexer; then, only for the default file and where the check is possible, the entries are checked. -/
def ParseIs (n : Nat) (file : V) (fp : F) (dflt : Bool) (s : St ω) (R : Out (Exc V) (St ω) Unit) : Prop :=
  TopIs W file fp n R (fun s => CanIs W s R fun can s =>
    (can = true ∧ dflt = true → CheckIs W fp (s.hosts.map (·.2)) s R) ∧ (¬ (can = true ∧ dflt = true) → R = (.ok (), s))) n ⟨1, []⟩ s
theorem parse_iff (n : Nat) (file : V) (fp : F) (dflt : Bool) (s : St ω) (R : Out (Exc V) (St ω) Unit) :
    ParseIs W n file fp dflt s R ↔ R = parse W n file fp dflt s := by
  rw [← then_last]
  unfold ParseIs parse lexInit
  simp only [top_iff, can_iff, then_bind]
  refine then_congr fun _ s => then_congr fun can s => ?_
  cases can <;> cases dflt <;> simp [then_pure, check_iff, then_last, pure_run]
/-- `with open(file, encoding=enc) as fp`: the file is closed after the parsing, whatever its outcome is, and an exception of that is the outcome. -/
def WithIs (n : Nat) (file : V) (dflt : Bool) (enc : PStr) (s : St ω) (R : Out (Exc V) (St ω) Unit) : Prop :=
  Then (W.open_ file enc s) R fun fp s => ∃ R1, ParseIs W n file fp dflt s R1 ∧ Then (W.exit fp R1.2) R fun _ s => R = (R1.1, s)
theorem with_iff (n : Nat) (file : V) (dflt : Bool) (enc : PStr) (s : St ω) (R : Out (Exc V) (St ω) Unit) :
    WithIs W n file dflt enc s R ↔ R = readWith W n file dflt enc s := by
  rw [← then_last]
  unfold WithIs readWith
  rw [then_bind]
  refine then_congr fun fp s => ?_
  rw [then_last]
  exact finally_ex fun R1 => parse_iff W n file fp dflt s R1
/-- None stands for `.netrc` in the home directory, and asks for the check. `hosts` and `macros` are new and empty. The file is read as UTF-8; after a
UnicodeDecodeError, from wherever it comes, it is read once more with the encoding of the locale, into the same dicts as they are then. -/
def InitIs (n : Nat) (file : Option V) (s : St ω) (R : Out (Exc V) (St ω) Unit) : Prop :=
  let read (f : V) (s : St ω) : Prop := ∃ R1, WithIs W n f (decide (file = none)) (cs "utf-8") { s with hosts := [], macros := [] } R1 ∧
    (∀ e s1, R1 = (.error e, s1) → W.isDecode e = true → WithIs W n f (decide (file = none)) (cs "locale") s1 R) ∧
    ((∀ e s1, R1 = (.error e, s1) → W.isDecode e = false) → R = R1)
  (∀ f, file = some f → read f s) ∧ (file = none → Then (W.home s) R fun h s => Then (W.join h s) R read)
end

section
variable {ω V F α β : Type} (W : World ω V F)
theorem retry_iff (m g : M ω V Unit) (s : St ω) (R : Out (Exc V) (St ω) Unit) {P : Out (Exc V) (St ω) Unit → Prop} {Q : St ω → Prop}
    (hP : ∀ R1, P R1 ↔ R1 = m s) (hQ : ∀ s1, Q s1 ↔ R = g s1) :
    (∃ R1, P R1 ∧ (∀ e s1, R1 = (.error e, s1) → W.isDecode e = true → Q s1) ∧ ((∀ e s1, R1 = (.error e, s1) → W.isDecode e = false) → R = R1)) ↔
    R = tryX m (fun e => if W.isDecode e then some g else none) s := by
  simp only [hP, hQ, exists_eq_left]
  unfold tryX
  rcases m s with ⟨e | u, s1⟩
  · cases h : W.isDecode e <;> simp [h, and_imp]
  · simp
theorem init_iff (n : Nat) (file : Option V) (s : St ω) (R : Out (Exc V) (St ω) Unit) : InitIs W n file s R ↔ R = init W n file s := by
  have key : ∀ (f : V) (d : Bool) (s : St ω), (∃ R1, WithIs W n f d (cs "utf-8") { s with hosts := [], macros := [] } R1 ∧
      (∀ e s1, R1 = (.error e, s1) → W.isDecode e = true → WithIs W n f d (cs "locale") s1 R) ∧
      ((∀ e s1, R1 = (.error e, s1) → W.isDecode e = false) → R = R1)) ↔
      R = tryX (readWith W n f d (cs "utf-8")) (fun e => if W.isDecode e then some (readWith W n f d (cs "locale")) else none) { s with hosts := [], macros := [] } :=
    fun f d s => retry_iff W _ _ _ R (with_iff W n f d _ _) (fun s1 => with_iff W n f d _ s1 R)
  unfold InitIs
  simp only [key]
  cases file with
  | some f => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]; rfl
  | none =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]
    rw [← then_last (init W n none s)]
    unfold init
    simp only [then_bind]
    refine then_congr fun h s => then_congr fun f s => ?_
    rw [then_last]; rfl
end
end PyLean.CoreLibs.NetrcMod
