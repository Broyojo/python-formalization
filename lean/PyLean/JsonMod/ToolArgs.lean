import PyLean.CoreLibs.ArgMod.Cmd
import PyLean.JsonMod.ToolMain

/-! `main()` of Lib/json/tool.py (:44-116) from the command line. -/

namespace PyLean.JsonMod.ToolArgs

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.CoreLibs.ArgMod (Act Parser NS Exc Op Val St Seen Tok Take SUPPRESS classify startNs takeOne put parseOptional plan takesOf actionName)
open PyLean.CoreLibs.ArgMod.Cmd
open PyLean.CoreLibs.Cli (foldX raise bind_run)

/-- The parser, Lib/json/tool.py:45-74, after the `-h` of `ArgumentParser`. -/
def toolParser {E : Type} : Parser (CObj E) := mkParser [
    { dest := cs "infile", nargs := .opt, dflt := .str (cs "-"), help := some (cs "a JSON file to be validated or pretty-printed; defaults to `stdin`") },
    { dest := cs "outfile", nargs := .opt, help := some (cs "write the output of `infile` to `outfile`") },
    { kind := .storeConst, opts := [cs "--sort-keys"], dest := cs "sort_keys", nargs := .num 0, const := .bool true, dflt := .bool false
      help := some (cs "sort the output of dictionaries alphabetically by key") },
    { kind := .storeConst, opts := [cs "--no-ensure-ascii"], dest := cs "ensure_ascii", nargs := .num 0, const := .bool false, dflt := .bool true
      help := some (cs "disable escaping of non-ASCII characters") },
    { kind := .storeConst, opts := [cs "--json-lines"], dest := cs "json_lines", nargs := .num 0, const := .bool true, dflt := .bool false
      help := some (cs "parse input using the JSON Lines format. Use with `--no-indent` or `--compact` to produce valid JSON Lines output.") },
    { opts := [cs "--indent"], dest := cs "indent", dflt := .int 4, type := some .int
      help := some (cs "separate items with newlines and use this number of spaces for indentation") },
    { kind := .storeConst, opts := [cs "--tab"], dest := cs "indent", nargs := .num 0, const := .str (cs "\t")
      help := some (cs "separate items with newlines and use tabs for indentation") },
    { kind := .storeConst, opts := [cs "--no-indent"], dest := cs "indent", nargs := .num 0
      help := some (cs "separate items with spaces rather than newlines") },
    { kind := .storeConst, opts := [cs "--compact"], dest := cs "compact", nargs := .num 0, const := .bool true, dflt := .bool false
      help := some (cs "suppress all whitespace separation (most compact)") }] [6, 7, 8, 9]

/-- What the body reads of the namespace. -/
def optionsOf {E : Type} (ns : NS (CObj E)) : Options where
  infile := text ns "infile"
  outfile := optText ns "outfile"
  opts := { sortKeys := flag ns "sort_keys", ensureAscii := flag ns "ensure_ascii", jsonLines := flag ns "json_lines", compact := flag ns "compact"
            indent := match ns.lookup (cs "indent") with | some (.int n) => .num n | some (.str _) => .tab | _ => .none }

/-! ### What the options mean -/

section
variable {σ E : Type} [DecidableEq E]

/-- The options that are flags, with what each does to the options of a call without arguments. -/
def flags : List (String × ToolOpts) :=
  [("--sort-keys", { sortKeys := true }), ("--no-ensure-ascii", { ensureAscii := false }), ("--json-lines", { jsonLines := true }),
   ("--tab", { indent := .tab }), ("--no-indent", { indent := .none }), ("--compact", { compact := true })]
/-- The flags that exclude each other. -/
def exclusive : List String := ["--tab", "--no-indent", "--compact"]

/-- **The command line of `json.tool`.** Without arguments: standard input, no output file, an indent of 4, the characters outside ASCII escaped, keys in their order, one document.
One word is the input file, a second one the output file, a third is refused. Each flag has its one effect, before and after a file. `--indent N` and `--indent=N` set the indent to
`int(N)`, or are refused. Two of `--indent`, `--tab`, `--no-indent` and `--compact` are refused. `-h` prints the help and exits with 0. -/
def TableLaw : Prop :=
  ∀ (σ E : Type) [DecidableEq E] (S : Shell σ E),
    Gives S toolParser optionsOf [] {} ∧
    (∀ f, Word f → Gives S toolParser optionsOf [f] { infile := f }) ∧
    (∀ f g, Word f → Word g → Gives S toolParser optionsOf [f, g] { infile := f, outfile := some g }) ∧
    (∀ f g h, Word f → Word g → Dashless h → Refuses S toolParser [f, g, h] (cs "unrecognized arguments: " ++ h)) ∧
    (∀ p ∈ flags, Gives S toolParser optionsOf [cs p.1] { opts := p.2 }) ∧
    (∀ p ∈ flags, ∀ f, Word f → Gives S toolParser optionsOf [cs p.1, f] { infile := f, opts := p.2 } ∧ Gives S toolParser optionsOf [f, cs p.1] { infile := f, opts := p.2 }) ∧
    (∀ v n, S.toInt v = some n → (Dashless v → Gives S toolParser optionsOf [cs "--indent", v] { opts := { indent := .num n } }) ∧
      Gives S toolParser optionsOf [cs "--indent=" ++ v] { opts := { indent := .num n } }) ∧
    (∀ v, S.toInt v = none → (Dashless v → Refuses S toolParser [cs "--indent", v] (cs "argument --indent: invalid int value: " ++ CoreLibs.ArgMod.repr v)) ∧
      Refuses S toolParser [cs "--indent=" ++ v] (cs "argument --indent: invalid int value: " ++ CoreLibs.ArgMod.repr v)) ∧
    (∀ a ∈ exclusive, ∀ b ∈ exclusive, a ≠ b → Refuses S toolParser [cs a, cs b] (cs ("argument " ++ b ++ ": not allowed with argument " ++ a))) ∧
    (∀ a ∈ exclusive, ∀ v n, S.toInt v = some n → Refuses S toolParser [cs "--indent=" ++ v, cs a] (cs ("argument " ++ a ++ ": not allowed with argument --indent"))) ∧
    (∀ o ∈ ["-h", "--help"], ∀ s, readArgs S toolParser (some [cs o]) s = thenExit (S.printHelp toolParser) 0 s)

variable (S : Shell σ E)
/-- The action with this place. -/
def act (n : Nat) : Act (CObj E) := toolParser.acts.getD n {}
def tw (f : PStr) : Tok (CObj E) := ⟨f, .A, []⟩
theorem gives {args : List PStr} {l : List (Tok (CObj E))} (h : classify (S.world toolParser) toolParser args = .ok l) {ns : NS (CObj E)} {o : Options} (ho : optionsOf ns = o)
    (hr : ∀ s, onToks S toolParser l (begin_ toolParser s) = (.ok [], { ns := ns, ext := s })) : Gives S toolParser optionsOf args o := fun s => by
  rw [parse_fine rfl rfl h (hr s)]; rw [← ho]; rfl
theorem cw {f : PStr} (h : Dashless f) (l : List PStr) {ts : List (Tok (CObj E))} (hl : classify (S.world toolParser) toolParser l = .ok ts) :
    classify (S.world toolParser) toolParser (f :: l) = .ok (tw f :: ts) := by
  rw [classify_word rfl (by krfl) h, hl]; rfl
theorem word_ns {f : PStr} (h : Word f) : (Val.str f : Val (CObj E)) ≠ .str SUPPRESS := fun e => h.2 (by injection e)

theorem in_ (f : PStr) (h : Word f) (r : Seen) :
    takeOne (S.world toolParser) toolParser (fun _ _ => Shell.world.no) r ⟨act 1, [f], none⟩ =
      fun st => (.ok { all := 1 :: r.all, nonDefault := 1 :: r.nonDefault, warned := r.warned }, { st with ns := put (cs "infile") (.str f) st.ns }) :=
  take_store (value_str (by krfl) (by krfl) (fun _ => by krfl) (.inr (by krfl))) (word_ns h) (by krfl) (by krfl) (by krfl)
theorem out_ (f : PStr) (h : Word f) (r : Seen) :
    takeOne (S.world toolParser) toolParser (fun _ _ => Shell.world.no) r ⟨act 2, [f], none⟩ =
      fun st => (.ok { all := 2 :: r.all, nonDefault := 2 :: r.nonDefault, warned := r.warned }, { st with ns := put (cs "outfile") (.str f) st.ns }) :=
  take_store (value_str (by krfl) (by krfl) (fun _ => by krfl) (.inr (by krfl))) (word_ns h) (by krfl) (by krfl) (by krfl)
theorem indent_ (v : PStr) (n : Int) (h : S.toInt v = some n) :
    takeOne (S.world toolParser) toolParser (fun _ _ => Shell.world.no) {} ⟨act 6, [v], some (cs "--indent")⟩ =
      fun st => (.ok { all := [6], nonDefault := [6] }, { st with ns := put (cs "indent") (.int n) st.ns }) :=
  take_store (value_int (by krfl) (by krfl) (by krfl) (.inl (by krfl)) h) (by intro e; cases e) (by krfl) (by krfl) (by krfl)

theorem table_words : Gives S toolParser optionsOf [] {} ∧
    (∀ f, Word f → Gives S toolParser optionsOf [f] { infile := f }) ∧
    (∀ f g, Word f → Word g → Gives S toolParser optionsOf [f, g] { infile := f, outfile := some g }) ∧
    (∀ f g h, Word f → Word g → Dashless h → Refuses S toolParser [f, g, h] (cs "unrecognized arguments: " ++ h)) := by
  refine ⟨fun s => by krfl, fun f hf => ?_, fun f g hf hg => ?_, fun f g h hf hg hh s => ?_⟩
  · refine gives S (cw S hf.1 [] rfl) (ns := put (cs "infile") (.str f) (startNs toolParser [])) (by krfl) fun s => ?_
    rw [onToks_takes [⟨act 1, [f], none⟩, ⟨act 2, [], none⟩] (by krfl)]; simp only [CoreLibs.Cli.foldX, in_ S f hf]; krfl
  · refine gives S (cw S hf.1 [g] (cw S hg.1 [] rfl)) (ns := put (cs "outfile") (.str g) (put (cs "infile") (.str f) (startNs toolParser []))) (by krfl) fun s => ?_
    rw [onToks_takes [⟨act 1, [f], none⟩, ⟨act 2, [g], none⟩] (by krfl)]; simp only [CoreLibs.Cli.foldX, in_ S f hf, out_ S g hg]; krfl
  · refine (parse_extras (x := h) (xs := []) (ns := put (cs "outfile") (.str g) (put (cs "infile") (.str f) (startNs toolParser []))) rfl rfl (cw S hf.1 _ (cw S hg.1 _ (cw S hh [] rfl))) ?_)
    rw [onToks_takes [⟨act 1, [f], none⟩, ⟨act 2, [g], none⟩] (by krfl)]; simp only [CoreLibs.Cli.foldX, in_ S f hf, out_ S g hg]; krfl

/-- An option string of the parser. -/
def topt (w : String) (n : Nat) : Tok (CObj E) := ⟨cs w, .O, [⟨some (act n), cs w, none, none⟩]⟩
theorem co {w : String} (n : Nat) (h1 : cs w ≠ [45, 45]) (h : parseOptional (S.world toolParser) toolParser (cs w) = .ok (some [⟨some (act n), cs w, none, none⟩])) (l : List PStr) {ts : List (Tok (CObj E))}
    (hl : classify (S.world toolParser) toolParser l = .ok ts) : classify (S.world toolParser) toolParser (cs w :: l) = .ok (topt w n :: ts) := by
  rw [classify_opt h1 h, hl]; rfl
theorem table_flags : (∀ p ∈ flags, Gives S toolParser optionsOf [cs p.1] { opts := p.2 }) ∧
    (∀ p ∈ flags, ∀ f, Word f → Gives S toolParser optionsOf [cs p.1, f] { infile := f, opts := p.2 } ∧ Gives S toolParser optionsOf [f, cs p.1] { infile := f, opts := p.2 }) := by
  constructor
  · intro p hp s
    simp only [flags, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> krfl
  · intro p hp f hf
    simp only [flags, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · have c := fun l ts hl => co S (w := "--sort-keys") 3 (by decide +kernel) (by krfl) l (ts := ts) hl
      constructor
      · refine gives S (c [f] _ (cw S hf.1 [] rfl)) (ns := put (cs "sort_keys") (.bool true) (put (cs "infile") (.str f) (startNs toolParser []))) (by krfl) fun s => ?_
        rw [onToks_takes [⟨act 3, [], some (cs "--sort-keys")⟩, ⟨act 1, [f], none⟩, ⟨act 2, [], none⟩] (by krfl)]; simp only [foldX, in_ S f hf]; krfl
      · refine gives S (cw S hf.1 [cs "--sort-keys"] (c [] [] rfl)) (ns := put (cs "sort_keys") (.bool true) (put (cs "infile") (.str f) (startNs toolParser []))) (by krfl) fun s => ?_
        rw [onToks_takes [⟨act 1, [f], none⟩, ⟨act 3, [], some (cs "--sort-keys")⟩, ⟨act 2, [], none⟩] (by krfl)]; simp only [foldX, in_ S f hf]; krfl
    · have c := fun l ts hl => co S (w := "--no-ensure-ascii") 4 (by decide +kernel) (by krfl) l (ts := ts) hl
      constructor
      · refine gives S (c [f] _ (cw S hf.1 [] rfl)) (ns := put (cs "ensure_ascii") (.bool false) (put (cs "infile") (.str f) (startNs toolParser []))) (by krfl) fun s => ?_
        rw [onToks_takes [⟨act 4, [], some (cs "--no-ensure-ascii")⟩, ⟨act 1, [f], none⟩, ⟨act 2, [], none⟩] (by krfl)]; simp only [foldX, in_ S f hf]; krfl
      · refine gives S (cw S hf.1 [cs "--no-ensure-ascii"] (c [] [] rfl)) (ns := put (cs "ensure_ascii") (.bool false) (put (cs "infile") (.str f) (startNs toolParser []))) (by krfl) fun s => ?_
        rw [onToks_takes [⟨act 1, [f], none⟩, ⟨act 4, [], some (cs "--no-ensure-ascii")⟩, ⟨act 2, [], none⟩] (by krfl)]; simp only [foldX, in_ S f hf]; krfl
    · have c := fun l ts hl => co S (w := "--json-lines") 5 (by decide +kernel) (by krfl) l (ts := ts) hl
      constructor
      · refine gives S (c [f] _ (cw S hf.1 [] rfl)) (ns := put (cs "json_lines") (.bool true) (put (cs "infile") (.str f) (startNs toolParser []))) (by krfl) fun s => ?_
        rw [onToks_takes [⟨act 5, [], some (cs "--json-lines")⟩, ⟨act 1, [f], none⟩, ⟨act 2, [], none⟩] (by krfl)]; simp only [foldX, in_ S f hf]; krfl
      · refine gives S (cw S hf.1 [cs "--json-lines"] (c [] [] rfl)) (ns := put (cs "json_lines") (.bool true) (put (cs "infile") (.str f) (startNs toolParser []))) (by krfl) fun s => ?_
        rw [onToks_takes [⟨act 1, [f], none⟩, ⟨act 5, [], some (cs "--json-lines")⟩, ⟨act 2, [], none⟩] (by krfl)]; simp only [foldX, in_ S f hf]; krfl
    · have c := fun l ts hl => co S (w := "--tab") 7 (by decide +kernel) (by krfl) l (ts := ts) hl
      constructor
      · refine gives S (c [f] _ (cw S hf.1 [] rfl)) (ns := put (cs "indent") (.str (cs "\t")) (put (cs "infile") (.str f) (startNs toolParser []))) (by krfl) fun s => ?_
        rw [onToks_takes [⟨act 7, [], some (cs "--tab")⟩, ⟨act 1, [f], none⟩, ⟨act 2, [], none⟩] (by krfl)]; simp only [foldX, in_ S f hf]; krfl
      · refine gives S (cw S hf.1 [cs "--tab"] (c [] [] rfl)) (ns := put (cs "indent") (.str (cs "\t")) (put (cs "infile") (.str f) (startNs toolParser []))) (by krfl) fun s => ?_
        rw [onToks_takes [⟨act 1, [f], none⟩, ⟨act 7, [], some (cs "--tab")⟩, ⟨act 2, [], none⟩] (by krfl)]; simp only [foldX, in_ S f hf]; krfl
    · have c := fun l ts hl => co S (w := "--no-indent") 8 (by decide +kernel) (by krfl) l (ts := ts) hl
      constructor
      · refine gives S (c [f] _ (cw S hf.1 [] rfl)) (ns := put (cs "indent") (.none) (put (cs "infile") (.str f) (startNs toolParser []))) (by krfl) fun s => ?_
        rw [onToks_takes [⟨act 8, [], some (cs "--no-indent")⟩, ⟨act 1, [f], none⟩, ⟨act 2, [], none⟩] (by krfl)]; simp only [foldX, in_ S f hf]; krfl
      · refine gives S (cw S hf.1 [cs "--no-indent"] (c [] [] rfl)) (ns := put (cs "indent") (.none) (put (cs "infile") (.str f) (startNs toolParser []))) (by krfl) fun s => ?_
        rw [onToks_takes [⟨act 1, [f], none⟩, ⟨act 8, [], some (cs "--no-indent")⟩, ⟨act 2, [], none⟩] (by krfl)]; simp only [foldX, in_ S f hf]; krfl
    · have c := fun l ts hl => co S (w := "--compact") 9 (by decide +kernel) (by krfl) l (ts := ts) hl
      constructor
      · refine gives S (c [f] _ (cw S hf.1 [] rfl)) (ns := put (cs "compact") (.bool true) (put (cs "infile") (.str f) (startNs toolParser []))) (by krfl) fun s => ?_
        rw [onToks_takes [⟨act 9, [], some (cs "--compact")⟩, ⟨act 1, [f], none⟩, ⟨act 2, [], none⟩] (by krfl)]; simp only [foldX, in_ S f hf]; krfl
      · refine gives S (cw S hf.1 [cs "--compact"] (c [] [] rfl)) (ns := put (cs "compact") (.bool true) (put (cs "infile") (.str f) (startNs toolParser []))) (by krfl) fun s => ?_
        rw [onToks_takes [⟨act 1, [f], none⟩, ⟨act 9, [], some (cs "--compact")⟩, ⟨act 2, [], none⟩] (by krfl)]; simp only [foldX, in_ S f hf]; krfl

/-- What `--indent=v` begins with. -/
def iv (v : PStr) : Tok (CObj E) := ⟨cs "--indent=" ++ v, .O, [⟨some (act 6), cs "--indent", some [61], some v⟩]⟩
theorem ci (v : PStr) (l : List PStr) {ts : List (Tok (CObj E))} (hl : classify (S.world toolParser) toolParser l = .ok ts) :
    classify (S.world toolParser) toolParser ((cs "--indent=" ++ v) :: l) = .ok (iv v :: ts) := by
  rw [classify_opt (t := [⟨some (act 6), cs "--indent", some [61], some v⟩]) (by intro h; cases h) (by krfl), hl]; rfl
theorem name_i : actionName (S.world toolParser) (act 6) = pure (some (cs "--indent")) := by krfl
theorem indent_bad (v : PStr) (h : S.toInt v = none) (r : Seen) :
    takeOne (S.world toolParser) toolParser (fun _ _ => Shell.world.no) r ⟨act 6, [v], some (cs "--indent")⟩ =
      raise (.arg (some (cs "--indent")) (cs "invalid int value: " ++ CoreLibs.ArgMod.repr v)) :=
  take_bad (value_noInt (by krfl) (by krfl) (.inl (by krfl)) h (name_i S)) (by krfl)

theorem table_indent : (∀ v n, S.toInt v = some n → (Dashless v → Gives S toolParser optionsOf [cs "--indent", v] { opts := { indent := .num n } }) ∧
      Gives S toolParser optionsOf [cs "--indent=" ++ v] { opts := { indent := .num n } }) ∧
    (∀ v, S.toInt v = none → (Dashless v → Refuses S toolParser [cs "--indent", v] (cs "argument --indent: invalid int value: " ++ CoreLibs.ArgMod.repr v)) ∧
      Refuses S toolParser [cs "--indent=" ++ v] (cs "argument --indent: invalid int value: " ++ CoreLibs.ArgMod.repr v)) := by
  have c := fun l ts hl => co S (w := "--indent") 6 (by decide +kernel) (by krfl) l (ts := ts) hl
  have t1 (v : PStr) : takesOf (plan toolParser false [topt (E := E) "--indent" 6, tw v]).1.1 = [⟨act 6, [v], some (cs "--indent")⟩, ⟨act 1, [], none⟩, ⟨act 2, [], none⟩] := by krfl
  have p2 (v : PStr) : plan (toolParser (E := E)) false [iv v] = _ := plan_eq (P := toolParser (E := E)) (a := act 6) (w := cs "--indent=" ++ v) (os := cs "--indent") (e := v) (rest := []) (sep := some [61]) (by krfl)
  refine ⟨fun v n h => ⟨fun hv => ?_, ?_⟩, fun v h => ⟨fun hv s => ?_, fun s => ?_⟩⟩
  · refine gives S (c [v] _ (cw S hv [] rfl)) (ns := put (cs "indent") (.int n) (startNs toolParser [])) (by krfl) fun s => ?_
    rw [onToks_takes _ (t1 v)]; simp only [foldX, indent_ S v n h]; krfl
  · refine gives S (ci S v [] rfl) (ns := put (cs "indent") (.int n) (startNs toolParser [])) (by krfl) fun s => ?_
    rw [onToks_plan _ [⟨act 6, [v], some (cs "--indent")⟩, ⟨act 1, [], none⟩, ⟨act 2, [], none⟩] (p2 v) (by krfl)]; simp only [foldX, indent_ S v n h]; krfl
  · refine (parse_arg (st := begin_ toolParser s) (n := some (cs "--indent")) (m := cs "invalid int value: " ++ CoreLibs.ArgMod.repr v) rfl rfl (c [v] _ (cw S hv [] rfl)) ?_ rfl).trans (by krfl)
    rw [onToks_takes _ (t1 v)]; simp only [foldX, indent_bad S v h]; krfl
  · refine (parse_arg (st := begin_ toolParser s) (n := some (cs "--indent")) (m := cs "invalid int value: " ++ CoreLibs.ArgMod.repr v) rfl rfl (ci S v [] rfl) ?_ rfl).trans (by krfl)
    rw [onToks_plan _ [⟨act 6, [v], some (cs "--indent")⟩, ⟨act 1, [], none⟩, ⟨act 2, [], none⟩] (p2 v) (by krfl)]; simp only [foldX, indent_bad S v h]; krfl

theorem table_excl : (∀ a ∈ exclusive, ∀ b ∈ exclusive, a ≠ b → Refuses S toolParser [cs a, cs b] (cs ("argument " ++ b ++ ": not allowed with argument " ++ a))) ∧
    (∀ a ∈ exclusive, ∀ v n, S.toInt v = some n → Refuses S toolParser [cs "--indent=" ++ v, cs a] (cs ("argument " ++ a ++ ": not allowed with argument --indent"))) := by
  have p2 (v : PStr) (w : String) (n : Nat) : plan (toolParser (E := E)) false [iv v, topt w n] = _ := plan_eq (P := toolParser (E := E)) (a := act 6) (w := cs "--indent=" ++ v) (os := cs "--indent") (e := v) (rest := [topt w n]) (sep := some [61]) (by krfl)
  constructor
  · intro a ha b hb hab s
    simp only [exclusive, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first | exact absurd rfl hab | skip
    · refine (parse_arg (st := ({ ns := put (cs "indent") (.str (cs "\t")) (startNs toolParser []), ext := s } : St σ (CObj E))) (n := some (cs "--no-indent")) (m := cs "not allowed with argument --tab") rfl rfl
        (co S (w := "--tab") 7 (by decide +kernel) (by krfl) _ (co S (w := "--no-indent") 8 (by decide +kernel) (by krfl) [] rfl)) ?_ rfl).trans (by krfl)
      krfl
    · refine (parse_arg (st := ({ ns := put (cs "indent") (.str (cs "\t")) (startNs toolParser []), ext := s } : St σ (CObj E))) (n := some (cs "--compact")) (m := cs "not allowed with argument --tab") rfl rfl
        (co S (w := "--tab") 7 (by decide +kernel) (by krfl) _ (co S (w := "--compact") 9 (by decide +kernel) (by krfl) [] rfl)) ?_ rfl).trans (by krfl)
      krfl
    · refine (parse_arg (st := ({ ns := put (cs "indent") (.none) (startNs toolParser []), ext := s } : St σ (CObj E))) (n := some (cs "--tab")) (m := cs "not allowed with argument --no-indent") rfl rfl
        (co S (w := "--no-indent") 8 (by decide +kernel) (by krfl) _ (co S (w := "--tab") 7 (by decide +kernel) (by krfl) [] rfl)) ?_ rfl).trans (by krfl)
      krfl
    · refine (parse_arg (st := ({ ns := put (cs "indent") (.none) (startNs toolParser []), ext := s } : St σ (CObj E))) (n := some (cs "--compact")) (m := cs "not allowed with argument --no-indent") rfl rfl
        (co S (w := "--no-indent") 8 (by decide +kernel) (by krfl) _ (co S (w := "--compact") 9 (by decide +kernel) (by krfl) [] rfl)) ?_ rfl).trans (by krfl)
      krfl
    · refine (parse_arg (st := ({ ns := put (cs "compact") (.bool true) (startNs toolParser []), ext := s } : St σ (CObj E))) (n := some (cs "--tab")) (m := cs "not allowed with argument --compact") rfl rfl
        (co S (w := "--compact") 9 (by decide +kernel) (by krfl) _ (co S (w := "--tab") 7 (by decide +kernel) (by krfl) [] rfl)) ?_ rfl).trans (by krfl)
      krfl
    · refine (parse_arg (st := ({ ns := put (cs "compact") (.bool true) (startNs toolParser []), ext := s } : St σ (CObj E))) (n := some (cs "--no-indent")) (m := cs "not allowed with argument --compact") rfl rfl
        (co S (w := "--compact") 9 (by decide +kernel) (by krfl) _ (co S (w := "--no-indent") 8 (by decide +kernel) (by krfl) [] rfl)) ?_ rfl).trans (by krfl)
      krfl
  · intro a ha v n h s
    simp only [exclusive, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · refine (parse_arg (st := ({ ns := put (cs "indent") (.int n) (startNs toolParser []), ext := s } : St σ (CObj E))) (n := some (cs "--tab")) (m := cs "not allowed with argument --indent") rfl rfl
        (ci S v _ (co S (w := "--tab") 7 (by decide +kernel) (by krfl) [] rfl)) ?_ rfl).trans (by krfl)
      rw [onToks_plan _ [⟨act 6, [v], some (cs "--indent")⟩, ⟨act 7, [], some (cs "--tab")⟩, ⟨act 1, [], none⟩, ⟨act 2, [], none⟩] (p2 v "--tab" 7) (by krfl)]; simp only [foldX, indent_ S v n h]; krfl
    · refine (parse_arg (st := ({ ns := put (cs "indent") (.int n) (startNs toolParser []), ext := s } : St σ (CObj E))) (n := some (cs "--no-indent")) (m := cs "not allowed with argument --indent") rfl rfl
        (ci S v _ (co S (w := "--no-indent") 8 (by decide +kernel) (by krfl) [] rfl)) ?_ rfl).trans (by krfl)
      rw [onToks_plan _ [⟨act 6, [v], some (cs "--indent")⟩, ⟨act 8, [], some (cs "--no-indent")⟩, ⟨act 1, [], none⟩, ⟨act 2, [], none⟩] (p2 v "--no-indent" 8) (by krfl)]; simp only [foldX, indent_ S v n h]; krfl
    · refine (parse_arg (st := ({ ns := put (cs "indent") (.int n) (startNs toolParser []), ext := s } : St σ (CObj E))) (n := some (cs "--compact")) (m := cs "not allowed with argument --indent") rfl rfl
        (ci S v _ (co S (w := "--compact") 9 (by decide +kernel) (by krfl) [] rfl)) ?_ rfl).trans (by krfl)
      rw [onToks_plan _ [⟨act 6, [v], some (cs "--indent")⟩, ⟨act 9, [], some (cs "--compact")⟩, ⟨act 1, [], none⟩, ⟨act 2, [], none⟩] (p2 v "--compact" 9) (by krfl)]; simp only [foldX, indent_ S v n h]; krfl

theorem table_help : ∀ o ∈ ["-h", "--help"], ∀ s, readArgs S toolParser (some [cs o]) s = thenExit (S.printHelp toolParser) 0 s := by
  intro o ho s
  have hc : ∀ (w : String), classify (S.world toolParser) toolParser [cs w] = .ok [topt w 0] →
      takesOf (plan (toolParser (E := E)) false [topt w 0]).1.1 = [⟨act 0, [], some (cs w)⟩, ⟨act 1, [], none⟩, ⟨act 2, [], none⟩] →
      readArgs S toolParser (some [cs w]) s = thenExit (S.printHelp toolParser) 0 s := by
    intro w h1 h2
    have ht := take_help (S := S) (P := toolParser) (a := act 0) (sub := fun _ _ => Shell.world.no) (os := cs w) (r := {}) (v := .list []) (by krfl) (by krfl) (by rw [show (act (E := E) 0).opts = [cs "-h", cs "--help"] by krfl]; simp) (by krfl) (by intro e; cases e) (by krfl) (begin_ toolParser s)
    have hx : (begin_ (toolParser (E := E)) s).ext = s := rfl
    rw [hx] at ht
    have hr : ∃ st e, onToks S toolParser [topt w 0] (begin_ toolParser s) = (.error e, st) ∧ (∀ n m, e ≠ .arg n m) ∧ (thenExit (S.printHelp toolParser) 0 s : Except _ (NS (CObj E)) × σ) = (.error e, st.ext) := by
      rw [onToks_takes _ h2, bind_run]; unfold foldX
      rw [bind_run, ht]
      unfold thenExit ext
      rcases S.printHelp toolParser s with ⟨a | a, b⟩
      · exact ⟨_, _, rfl, (by intro n m h; cases h), rfl⟩
      · exact ⟨_, _, rfl, (by intro n m h; cases h), rfl⟩
    obtain ⟨st, e, h3, h4, h5⟩ := hr
    rw [parse_exc rfl rfl h1 h3 h4, h5]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact hc _ (by krfl) (by krfl)
  · exact hc _ (by krfl) (by krfl)

theorem tableLaw_proven : TableLaw := fun _ _ _ S =>
  ⟨(table_words S).1, (table_words S).2.1, (table_words S).2.2.1, (table_words S).2.2.2, (table_flags S).1, (table_flags S).2, (table_indent S).1, (table_indent S).2,
    (table_excl S).1, (table_excl S).2, table_help S⟩
end
end PyLean.JsonMod.ToolArgs
