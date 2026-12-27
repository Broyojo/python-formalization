import PyLean.TextLibs.Op.Laws

/-! The laws of `parse_args` in one statement for any function, wrong functions that do not fulfil it, and a help text that is blank -/

namespace PyLean.TextLibs.Op

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- `parse_args` of a parser: the arguments and the values before, and the pair that it gives and the values after -/
abbrev Parses (S : Type) := List T → S → Except Ob (Ob × S)
/-- A function gives exactly what the grammar gives. -/
def Reads {S : Type} (E : Env S) (f : Parses S) : Prop :=
  ∀ args out v v', f args v = .ok (.tup [.vals, .strs out], v') ↔ ∃ ev left rest, Cmd E args ev left rest ∧ play E ev v = .ok v' ∧ out = left ++ rest
/-- `parse_args`, whatever is left in the lists of the parser from before -/
def GrammarLaw : Prop := ∀ {S : Type} (E : Env S), E.keys.Nodup → ∀ its top ra la, Reads E fun args v => parseArgsRun E args v its top ra la
theorem grammarLaw_proven : GrammarLaw := fun E hE its top ra la args out v v' => parse_args_grammar E hE args out v v' its top ra la
/-- A line without a reading, or with an option that raises, raises. The error that `parseT` (Op/Cmd.lean) finds first ends the program with its text, also where an option has too few arguments or a value that it does not take. No line has two
readings. -/
def ErrorLaw : Prop := ∀ {S : Type} (E : Env S), E.keys.Nodup →
  (∀ args v its top ra la, (¬∃ ev left rest v', Cmd E args ev left rest ∧ play E ev v = .ok v') → ∃ e, parseArgsRun E args v its top ra la = .error e) ∧
  (∀ args v its top ra la e t, parseT E (size args + 1) args [] v = .error e → errText e = some t → parseArgsRun E args v its top ra la = .error (.exc "SystemExit" [.str t])) ∧
  (∀ args v its top ra la t, parseT E (size args + 1) args [] v = .error (.exc "SystemExit" [.str t]) → parseArgsRun E args v its top ra la = .error (.exc "SystemExit" [.str t])) ∧
  ∀ args ev l rest ev' l' rest', Cmd E args ev l rest → Cmd E args ev' l' rest' → ev = ev' ∧ l = l' ∧ rest = rest'
theorem errorLaw_proven : ErrorLaw := by
  intro S E hE
  refine ⟨fun args v its top ra la h => ?_, fun args v its top ra la e t h ht => parse_error E args v its top ra la h ht, fun args v its top ra la t h => parse_exit E args v its top ra la h, fun args ev l rest ev' l' rest' h h' => cmd_unique hE h h'⟩
  have k := parse_run E args v its top ra la
  cases hp : parseT E (size args + 1) args [] v with
  | error e => rw [hp] at k; exact k
  | ok p => obtain ⟨rest, left, w⟩ := p
            obtain ⟨ev, l, _, hc, hpl⟩ := (parseT_iff hE _ (Nat.lt_succ_self _)).1 hp
            exact absurd ⟨ev, l, rest, w, hc, hpl⟩ h
/-- An abbreviation -/
def AbbrevOf {S : Type} (E : Env S) (f : T → CS S → Except Ob Ob × CS S) : Prop := ∀ t w s, (∃ s', f t s = (.ok (.str w), s')) ↔ Names E t w
def AbbrevLaw : Prop := ∀ {S : Type} (E : Env S), E.keys.Nodup → AbbrevOf E fun t => matchAbbrev (prim E) (E.long.length + 1) (.str t, .long)
theorem abbrevLaw_proven : AbbrevLaw := fun E hE t w s => match_abbrev_law E hE t w s
/-- Options written out, and the plain form of every line -/
def WriteLaw : Prop := ∀ {S : Type} (E : Env S),
  (E.keys.Nodup → ∀ evs, (∀ e ∈ evs, Fits E e) → ∀ pos v v', play E evs v = .ok v' → ∀ its top ra la, parseArgsRun E (evs.flatMap write ++ dd :: pos) v its top ra la = .ok (.tup [.vals, .strs pos], v')) ∧
  (Good E → ∀ args out v v' its top ra la, parseArgsRun E args v its top ra la = .ok (.tup [.vals, .strs out], v') →
    ∃ evs, (∀ e ∈ evs, Fits E e) ∧ play E evs v = .ok v' ∧ ∀ b, parseArgsRun { E with inter := b } (evs.flatMap write ++ dd :: out) v its top ra la = .ok (.tup [.vals, .strs out], v'))
theorem writeLaw_proven : WriteLaw := fun E =>
  ⟨fun hE evs h pos v v' hp its top ra la => parse_args_written E hE evs h pos v v' hp its top ra la, fun hG args out v v' its top ra la h => parse_args_plain E hG args out v v' its top ra la h⟩

/-! ### Wrong functions -/

/-- `--foo` with a value, `--foobar`, `-x` with a value, `-y`; the values are the options one after the other. -/
def EX : Env (List Ev) := { short := [(cs "-x", 2), (cs "-y", 3)], long := [(cs "--foo", 0), (cs "--foobar", 1)], nargs := fun i => if i = 0 ∨ i = 2 then some 1 else none, inter := true, act := fun i w v s => .ok (s ++ [(i, w, v)]) }
theorem ex_keys : EX.keys.Nodup := by decide +kernel
def runX (E : Env (List Ev)) : Parses (List Ev) := fun args v => parseArgsRun E args v (fun _ => []) 0 [] []
theorem run_ok {E : Env (List Ev)} {args r l : List T} {v w : List Ev} (h : parseT E (size args + 1) args [] v = .ok (r, l, w)) : runX E args v = .ok (.tup [.vals, .strs (l ++ r)], w) := by
  have k := parse_run E args v (fun _ => []) 0 [] []; rw [h] at k; exact k
theorem run_err {E : Env (List Ev)} {args : List T} {v : List Ev} {e : Ob} (h : parseT E (size args + 1) args [] v = .error e) : ∃ e, runX E args v = .error e := by
  have k := parse_run E args v (fun _ => []) 0 [] []; rw [h] at k; exact k
/-- A function that differs from `parse_args` for one line does not read the grammar. -/
theorem not_reads {f : Parses (List Ev)} {args r l : List T} {w : List Ev} (h1 : parseT EX (size args + 1) args [] [] = .ok (r, l, w)) (h2 : f args [] ≠ .ok (.tup [.vals, .strs (l ++ r)], w)) : ¬Reads EX f :=
  fun h => h2 ((h _ _ _ _).2 ((grammarLaw_proven EX ex_keys (fun _ => []) 0 [] [] _ _ _ _).1 (run_ok h1)))
/-- It stops at the first argument, also where options may follow. -/
theorem reads_wrong1 : ¬Reads EX (runX { EX with inter := false }) :=
  not_reads (args := [cs "a", cs "-y"]) (r := []) (l := [cs "a"]) (w := [(3, cs "-y", .none)]) rfl (by rw [run_ok (r := [cs "a", cs "-y"]) (l := []) (w := []) rfl]; intro h; injection h with h; injection h with _ h; cases h)
/-- `--` is dropped and does not end the options. -/
theorem reads_wrong2 : ¬Reads EX fun args => runX EX (args.filter (· ≠ dd)) :=
  not_reads (args := [cs "--", cs "-y"]) (r := [cs "-y"]) (l := []) (w := []) rfl (by
    show runX EX [cs "-y"] [] ≠ _
    rw [run_ok (r := []) (l := []) (w := [(3, cs "-y", .none)]) rfl]; intro h; injection h with h; injection h with _ h; cases h)
/-- The options are done from the last to the first. -/
theorem reads_wrong3 : ¬Reads EX fun args v => (runX EX args v).map fun p => (p.1, p.2.reverse) :=
  not_reads (args := [cs "-y", cs "-x1"]) (r := []) (l := []) (w := [(3, cs "-y", .none), (2, cs "-x", .one (cs "1"))]) rfl (by
    rw [run_ok (r := []) (l := []) (w := [(3, cs "-y", .none), (2, cs "-x", .one (cs "1"))]) rfl]; intro h; injection h with h; injection h with _ h; injection h with h; injection h with h; cases h)
/-- Without the option string `--foobar` in the table, `--foob` is unknown. -/
theorem reads_wrong4 : ¬Reads EX (runX { EX with long := [(cs "--foo", 0)] }) :=
  not_reads (args := [cs "--foob"]) (r := []) (l := []) (w := [(1, cs "--foobar", .none)]) rfl (by obtain ⟨e, h⟩ := run_err (E := { EX with long := [(cs "--foo", 0)] }) (args := [cs "--foob"]) (v := []) (e := .exc "BadOptionError" [.str (cs "--foob")]) rfl; rw [h]; intro h; cases h)
/-- The first key that begins with the text, also where there are more -/
theorem abbrev_wrong1 : ¬AbbrevOf EX fun t s => match EX.keys.find? (t.isPrefixOf ·) with | some w => (.ok (.str w), s) | none => (.error .none, s) := fun h => by
  have := (h (cs "--fo") (cs "--foo") ⟨[], [], [], fun _ => [], 0⟩).1 ⟨_, rfl⟩
  exact absurd ((names_iff ex_keys).2 this) (by intro h; cases h)
/-- Only full option strings -/
theorem abbrev_wrong2 : ¬AbbrevOf EX fun t s => if t ∈ EX.keys then (.ok (.str t), s) else (.error .none, s) := fun h => by
  obtain ⟨_, h⟩ := (h (cs "--foob") (cs "--foobar") ⟨[], [], [], fun _ => [], 0⟩).2 ((names_iff ex_keys).1 rfl); cases h
/-- A text is refused if two keys begin with it, also where it is one of them. -/
theorem abbrev_wrong3 : ¬AbbrevOf EX fun t s => match EX.keys.filter (t.isPrefixOf ·) with | [w] => (.ok (.str w), s) | _ => (.error .none, s) := fun h => by
  obtain ⟨_, h⟩ := (h (cs "--foo") (cs "--foo") ⟨[], [], [], fun _ => [], 0⟩).2 ((names_iff ex_keys).1 rfl); cases h

/-! ### A blank help text -/

def blank (t : T) : Prop := ∀ c ∈ t, c = 32 ∨ (9 ≤ c ∧ c ≤ 13)
instance (t : T) : Decidable (blank t) := by unfold blank; infer_instance
/-- One option whose strings are `-x X` and whose help is `help`, which stays `help` when its default is put in; `wrap` is `textwrap.wrap`. The text that `%` makes is left out. -/
def helpW (wrap : T → List T) (help : T) : World (CS (List Ev)) Ob := { prim EX with
  attr := fun n _ => pure (match n with | "help" => .str help | _ => .int 24)
  call := fun n a => match n, a with
    | "_[_]", [.strs l, .int 0] => match l with | [] => raise (.exc "IndexError" [.str (cs "list index out of range")]) | t :: _ => return .str t
    | "_[_:]", [.strs l, .int 1] => return .strs l.tail
    | "_[_]", _ => return .str (cs "-x X")
    | "_.expand_default(_)", _ => return .str help
    | "textwrap.wrap(_, _)", [.str t, _] => return .strs (wrap t)
    | "iter(_)", [.strs l] => do let s ← get_; put_ { s with its := fun k => if k = s.top then l else s.its k, top := s.top + 1 }; return .it s.top
    | "_ - _", _ => return .int 20
    | _, _ => return .str []
  test := fun _ _ => pure false
  num := fun _ _ => pure 4 }
/-- An option with any help text can be shown. (`textwrap.wrap` gives no line exactly for a blank text.) -/
def HelpShown : Prop := ∀ wrap : T → List T, (∀ t, wrap t = [] ↔ blank t) → ∀ help s, ∃ r s', formatOption (helpW wrap help) ((wrap help).length + 1) (.self, .opt 0) s = (.ok r, s')
def oneLine (t : T) : List T := if blank t then [] else [t]
theorem oneLine_nil (t : T) : oneLine t = [] ↔ blank t := by unfold oneLine; split <;> simp_all
theorem helpShown_refuted : ¬HelpShown := fun h => by obtain ⟨r, s', h⟩ := h oneLine oneLine_nil (cs " ") ⟨[], [], [], fun _ => [], 0⟩; cases h
end PyLean.TextLibs.Op
