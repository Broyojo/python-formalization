import PyLean.CoreLibs.NetrcMod.Demo

/-! The statements of the entries. -/

namespace PyLean.CoreLibs.NetrcMod

open PyLean PyLean.CoreLibs.Cli

def ErrorInitIs {V : Type} (none msg : V) (filename lineno : Option V) (e : ParseError V) : Prop :=
  e.msg = msg ∧ e.args = [msg] ∧ (∀ v, filename = some v → e.filename = v) ∧ (filename = Option.none → e.filename = none) ∧
  (∀ v, lineno = some v → e.lineno = v) ∧ (lineno = Option.none → e.lineno = none)
def IsErrorInit (f : ∀ {V : Type}, V → V → Option V → Option V → ParseError V) : Prop :=
  ∀ {V : Type} (none msg : V) (filename lineno : Option V) (e : ParseError V), ErrorInitIs none msg filename lineno e ↔ e = f none msg filename lineno
/-- All three arguments in `args`; file and line exchanged; an exception without the message. -/
def allArgs {V : Type} (none msg : V) (f l : Option V) : ParseError V := ⟨f.getD none, l.getD none, msg, [msg, f.getD none, l.getD none]⟩
def exchanged {V : Type} (none msg : V) (f l : Option V) : ParseError V := ⟨l.getD none, f.getD none, msg, [msg]⟩
def noArgs {V : Type} (none msg : V) (f l : Option V) : ParseError V := ⟨f.getD none, l.getD none, msg, []⟩
/-- `"%s (%s, line %s)"` of the attributes as they are now; `args` is not used. -/
def ErrorStrIs {ω V F : Type} (W : World ω V F) (e : ParseError V) (s : St ω) (R : Out (Exc V) (St ω) PStr) : Prop :=
  Then (W.text e.msg s) R fun m s => Then (W.text e.filename s) R fun f s => Then (W.text e.lineno s) R fun l s =>
    R = (.ok (m ++ cs " (" ++ f ++ cs ", line " ++ l ++ cs ")"), s)
def ErrorRow : Prop := IsErrorInit @errInit ∧ ¬ IsErrorInit @allArgs ∧ ¬ IsErrorInit @exchanged ∧ ¬ IsErrorInit @noArgs ∧
  ∀ {ω V F : Type} (W : World ω V F) (e : ParseError V) (s : St ω) (R : Out (Exc V) (St ω) PStr), ErrorStrIs W e s R ↔ R = errStr W e s
theorem errInit_is : IsErrorInit @errInit := by
  intro V none msg f l e
  unfold ErrorInitIs errInit
  obtain ⟨a, b, c, d⟩ := e
  cases f <;> cases l <;> simp <;> constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> simp [*]
theorem errorRow_proven : ErrorRow := by
  refine ⟨errInit_is, fun h => ?_, fun h => ?_, fun h => ?_, fun W e s R => ?_⟩
  · exact absurd ((errInit_is 0 1 none none _).1 ((h 0 1 none none _).2 rfl)) (by decide)
  · exact absurd ((errInit_is 0 1 (some 2) none _).1 ((h 0 1 (some 2) none _).2 rfl)) (by decide)
  · exact absurd ((errInit_is 0 1 none none _).1 ((h 0 1 none none _).2 rfl)) (by decide)
  · rw [← then_last]
    unfold ErrorStrIs errStr
    simp only [then_bind, then_pure]

/-- The lexer: how it begins, a character, a token, and what pushing back does. -/
def LexerRow : Prop := ∀ {ω V F : Type} (W : World ω V F) (fp : F),
  newLexer fp = { lineno := 1, instream := fp, whitespace := [10, 9, 13, 32], pushback := [] } ∧ lexInit = ⟨1, []⟩ ∧
  (∀ lx (s : St ω) R, ReadIs W fp lx s R (fun c lx s => R = (.ok (c, lx), s)) ↔ R = readChar W fp lx s) ∧
  (∀ n lx (s : St ω) R, TokenIs W fp n lx s R (fun t lx s => R = (.ok (t, lx), s)) ↔ R = getToken W fp n lx s) ∧
  (∀ t lx, (pushToken t lx).lineno = lx.lineno ∧ (pushToken t lx).pushback = lx.pushback ++ [t]) ∧
  ∀ n t t' lx (s : St ω), lx.pushback = [] → getToken W fp n (pushToken t' (pushToken t lx)) s = (.ok (t, pushToken t' lx), s)
theorem lexerRow_proven : LexerRow := by
  intro ω V F W fp
  refine ⟨rfl, rfl, fun lx s R => ?_, fun n lx s R => ?_, fun _ _ => ⟨rfl, rfl⟩, fun n t t' lx s h => ?_⟩
  · rw [read_iff, ← then_last]
  · rw [token_iff, ← then_last]
  · obtain ⟨l, p⟩ := lx; dsimp only at h; subst h; rfl

def SystemRow : Prop := ∀ {ω V F : Type} (W : World ω V F) (s : St ω),
  (∀ R, CanIs W s R (fun b s => R = (.ok b, s)) ↔ R = canCheck W s) ∧
  (∀ uid R, PwIs W uid s R (fun name s => R = (.ok name, s)) ↔ R = getpw W uid s) ∧
  ∀ fp R, SecurityIs W fp s R ↔ R = security W fp s
theorem systemRow_proven : SystemRow := by
  intro ω V F W s
  refine ⟨fun R => ?_, fun uid R => ?_, fun fp R => security_iff W fp s R⟩
  · rw [can_iff, ← then_last]
  · rw [pw_iff, ← then_last]
def ParseRow : Prop := ∀ {ω V F : Type} (W : World ω V F) (n : Nat) (file : V) (fp : F) (dflt : Bool) (s : St ω) (R : Out (Exc V) (St ω) Unit),
  ParseIs W n file fp dflt s R ↔ R = parse W n file fp dflt s
theorem parseRow_proven : ParseRow := parse_iff
def InitRow : Prop := ∀ {ω V F : Type} (W : World ω V F) (n : Nat) (file : Option V) (s : St ω) (R : Out (Exc V) (St ω) Unit),
  InitIs W n file s R ↔ R = init W n file s
theorem initRow_proven : InitRow := init_iff

/-- The entry of the host, else that of the pseudo host "default", else None. -/
def AuthRow : Prop := ∀ (hosts : List (PStr × Entry)) (host : PStr) (r : Option Entry),
  ((∀ e, hosts.lookup host = some e → r = some e) ∧ (hosts.lookup host = none → r = hosts.lookup (cs "default"))) ↔ r = authenticators hosts host
theorem authRow_proven : AuthRow := by
  intro hosts host r
  unfold authenticators
  cases hosts.lookup host <;> simp

/-- The lines for an entry; there is one for the account only if it is not empty. The values stand there as they are. -/
def entryLines (h l a p : PStr) : List PStr :=
  [cs "machine " ++ h, cs "\tlogin " ++ l] ++ (if a = [] then [] else [cs "\taccount " ++ a]) ++ [cs "\tpassword " ++ p]
def withNewlines (l : List PStr) : PStr := (l.map (· ++ [10])).flatten
/-- The entries in the order of the dict, then the macros with their lines, each with an empty line after it; an unfinished entry is a KeyError. -/
def ReprIs (hosts : List (PStr × Entry)) (macros : List (Option PStr × List PStr)) (r : Except PyExc PStr) : Prop :=
  ((∃ h, (h, Entry.empty) ∈ hosts) → r = .error (.keyError "0")) ∧
  ∀ es : List (PStr × PStr × PStr × PStr), hosts = es.map (fun e => (e.1, .auth e.2.1 e.2.2.1 e.2.2.2)) →
    r = .ok ((es.map fun e => withNewlines (entryLines e.1 e.2.1 e.2.2.1 e.2.2.2)).flatten ++
      (macros.map fun m => cs "macdef " ++ m.1.getD (cs "None") ++ [10] ++ m.2.flatten ++ [10]).flatten)
def ReprRow : Prop := ∀ hosts macros r, ReprIs hosts macros r ↔ r = reprOf hosts macros
theorem host_lines (h l a p : PStr) : hostText (h, .auth l a p) = .ok (withNewlines (entryLines h l a p)) := by
  simp only [hostText, entryLines, withNewlines, show cs "\n\tlogin " = 10 :: cs "\tlogin " by decide, show cs "\n" = [10] by decide]
  by_cases g : a = [] <;> simp [g]
theorem hostTexts_eq : ∀ es : List (PStr × PStr × PStr × PStr), hostTexts (es.map fun e => (e.1, .auth e.2.1 e.2.2.1 e.2.2.2)) =
    .ok (es.map fun e => withNewlines (entryLines e.1 e.2.1 e.2.2.1 e.2.2.2)).flatten
  | [] => rfl
  | e :: es => by simp only [List.map_cons, hostTexts, host_lines, hostTexts_eq es, bind, Except.bind, List.flatten_cons]; rfl
theorem hostTexts_empty : ∀ hs : List (PStr × Entry), (∃ h, (h, Entry.empty) ∈ hs) → hostTexts hs = .error (.keyError "0")
  | [], h => by simp at h
  | (n, .empty) :: hs, _ => rfl
  | (n, .auth l a p) :: hs, h => by
    have : ∃ h, (h, Entry.empty) ∈ hs := by simpa using h
    simp only [hostTexts, host_lines, hostTexts_empty hs this, bind, Except.bind]
theorem split_hosts : ∀ hs : List (PStr × Entry), (∃ h, (h, Entry.empty) ∈ hs) ∨ ∃ es : List (PStr × PStr × PStr × PStr), hs = es.map fun e => (e.1, .auth e.2.1 e.2.2.1 e.2.2.2)
  | [] => .inr ⟨[], rfl⟩
  | (n, .empty) :: hs => .inl ⟨n, by simp⟩
  | (n, .auth l a p) :: hs => by
    rcases split_hosts hs with ⟨h, hh⟩ | ⟨es, rfl⟩
    · exact .inl ⟨h, by simp [hh]⟩
    · exact .inr ⟨(n, l, a, p) :: es, rfl⟩
theorem reprRow_proven : ReprRow := by
  have key : ∀ hosts macros, ReprIs hosts macros (reprOf hosts macros) := by
    intro hosts macros
    refine ⟨fun h => by simp only [reprOf, hostTexts_empty hosts h, bind, Except.bind], ?_⟩
    rintro es rfl
    simp only [reprOf, hostTexts_eq, bind, Except.bind]
    show Except.ok _ = _
    congr 3
  intro hosts macros r
  refine ⟨fun h => ?_, fun h => h ▸ key hosts macros⟩
  rcases split_hosts hosts with g | ⟨es, g⟩
  · rw [h.1 g, (key hosts macros).1 g]
  · rw [h.2 es g, (key hosts macros).2 es g]
end PyLean.CoreLibs.NetrcMod
