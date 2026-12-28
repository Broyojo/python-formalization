import PyLean.CoreLibs.TraceMod.Main

/-! The command line of Lib/trace.py: what the options of `main()` mean, and `main()` from the command line on. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.TraceArgs
open PyLean PyLean.CoreLibs
open PyLean.CoreLibs.PstatsMod (tx Txt)
open PyLean.CoreLibs.TraceMod (Opts optsOf traceParser)
open PyLean.CoreLibs.ArgMod.Cmd
open PyLean.CoreLibs.ArgMod (Act Parser NS Exc Op St Seen Tok Take SUPPRESS classify Val startNs takeOne takeAction callAction put parseOptional plan takesOf getValues checkValue)
open PyLean.CoreLibs.Cli (foldX raise bind_run pure_run PStr)

/-- The options without a value, and what each sets -/
def flagOpts : List (String × Opts) := [("-c", { count := true }), ("--count", { count := true }), ("-t", { trace := true }), ("--trace", { trace := true }), ("-l", { listfuncs := true }), ("--listfuncs", { listfuncs := true }),
  ("-T", { trackcalls := true }), ("--trackcalls", { trackcalls := true }), ("-r", { report := true }), ("--report", { report := true }), ("-R", { noReport := true }), ("--no-report", { noReport := true }),
  ("-m", { missing := true }), ("--missing", { missing := true }), ("-s", { summary := true }), ("--summary", { summary := true }), ("-g", { timing := true }), ("--timing", { timing := true }), ("--module", { module := true })]
/-- The options with a text -/
def textOpts : List (String × (Txt → Opts)) := [("-f", fun v => { file := some v }), ("--file", fun v => { file := some v }), ("-C", fun v => { coverdir := some v }), ("--coverdir", fun v => { coverdir := some v }),
  ("--ignore-module", fun v => { ignoreModule := [v] }), ("--ignore-dir", fun v => { ignoreDir := [v] })]
/-- Without arguments nothing is set. Each option sets its one value; the two for ignoring collect theirs. The first word is the program; what follows it are its arguments, options too. `-r` and `-R` do not go together, in either order. `--version` prints its text and exits with 0. -/
def TableLaw (P : ∀ {E : Type}, Parser (CObj E)) : Prop := ∀ (σ E : Type) [DecidableEq E] (S : Shell σ E),
  Gives S P optsOf [] {} ∧
  (∀ p ∈ flagOpts, Gives S P optsOf [tx p.1] p.2) ∧
  (∀ p ∈ textOpts, ∀ v, v ≠ SUPPRESS → Dashless v → Gives S P optsOf [tx p.1, v] (p.2 v)) ∧
  (∀ v, v ≠ SUPPRESS → Dashless v → Gives S P optsOf [v] { progname := some v }) ∧
  (∀ v a, v ≠ SUPPRESS → Dashless v → Dashless a → Gives S P optsOf [v, a] { progname := some v, arguments := [a] }) ∧
  (∀ p ∈ flagOpts, ∀ v, v ≠ SUPPRESS → Dashless v → Gives S P optsOf [v, tx p.1] { progname := some v, arguments := [tx p.1] }) ∧
  Refuses S P [tx "-r", tx "-R"] (tx "argument -R/--no-report: not allowed with argument -r/--report") ∧
  Refuses S P [tx "-R", tx "-r"] (tx "argument -r/--report: not allowed with argument -R/--no-report") ∧
  ∀ s, readArgs S P (some [tx "--version"]) s = thenExit (S.printText (tx "trace 2.0")) 0 s

section
variable {σ E : Type} [DecidableEq E] (S : Shell σ E)
def act (n : Nat) : Act (CObj E) := traceParser.acts.getD n {}
def tw (f : PStr) : Tok (CObj E) := ⟨f, .A, []⟩
theorem gives {args : List PStr} {l : List (Tok (CObj E))} (h : classify (S.world traceParser) traceParser args = .ok l) {ns : NS (CObj E)} {o : Opts} (ho : optsOf ns = o)
    (hr : ∀ s, onToks S traceParser l (begin_ traceParser s) = (.ok [], { ns := ns, ext := s })) : Gives S traceParser optsOf args o := fun s => by
  rw [parse_fine rfl rfl h (hr s)]; rw [← ho]; rfl
theorem cw {f : PStr} (h : Dashless f) (l : List PStr) {ts : List (Tok (CObj E))} (hl : classify (S.world traceParser) traceParser l = .ok ts) :
    classify (S.world traceParser) traceParser (f :: l) = .ok (tw f :: ts) := by
  rw [classify_word rfl (by krfl) h, hl]; rfl
def topt (w : String) (n : Nat) : Tok (CObj E) := ⟨tx w, .O, [⟨some (act n), tx w, none, none⟩]⟩
theorem co {w : String} (n : Nat) (h1 : tx w ≠ [45, 45]) (h : parseOptional (S.world traceParser) traceParser (tx w) = .ok (some [⟨some (act n), tx w, none, none⟩])) (l : List PStr) {ts : List (Tok (CObj E))}
    (hl : classify (S.world traceParser) traceParser l = .ok ts) : classify (S.world traceParser) traceParser (tx w :: l) = .ok (topt w n :: ts) := by
  rw [classify_opt h1 h, hl]; rfl
/-- The actions, one after another, when the first is known -/
theorem one_ok {args : List PStr} {l : List (Tok (CObj E))} {t : Take (CObj E)} {rest : List (Take (CObj E))} {ns ns1 : NS (CObj E)} {o : Opts} {r : Seen}
    (h : classify (S.world traceParser) traceParser args = .ok l) {q} (hq : plan traceParser false l = q) (ht : takesOf q.1.1 = t :: rest)
    (hk : ∀ s, takeOne (S.world traceParser) traceParser (fun _ _ => Shell.world.no) {} t (begin_ traceParser s) = (.ok r, { ns := ns1, ext := s })) (ho : optsOf ns = o)
    (hr : ∀ s, (foldX (takeOne (S.world traceParser) traceParser fun _ _ => Shell.world.no) r rest >>= finish S traceParser q) { ns := ns1, ext := s } = (.ok [], { ns := ns, ext := s })) :
    Gives S traceParser optsOf args o := by
  refine gives S h ho fun s => ?_
  rw [onToks_plan q _ hq ht, ← hr s, foldX, bind_run, bind_run, hk]; krfl
theorem text_ (n : Nat) {v : PStr} (os : Option PStr) (h : v ≠ SUPPRESS) {d : PStr} (hd : (act (E := E) n).dest = d) (hi : (act (E := E) n).id = n)
    (h1 : (act (E := E) n).type = none) (h2 : (act (E := E) n).choices = .none) (h3 : (act (E := E) n).nargs = .one ∨ (act (E := E) n).nargs = .opt) (h4 : (act (E := E) n).kind = .store) (h5 : (act (E := E) n).deprecated = false)
    (h6 : ((ArgMod.conflicts traceParser (act (E := E) n)).find? fun c => decide (c.id ∈ (act (E := E) n).id :: ({} : Seen).nonDefault)) = none) (s : σ) :
    takeOne (S.world traceParser) traceParser (fun _ _ => Shell.world.no) {} ⟨act n, [v], os⟩ (begin_ traceParser s) =
      (.ok { all := [n], nonDefault := [n], warned := [] }, { ns := put d (.str v) (startNs traceParser []), ext := s }) := by
  rw [take_store (value_str h1 rfl (fun w => by unfold checkValue; rw [h2]; rfl) h3) (by intro e; exact h (Val.str.inj e)) h4 h5 h6, hd, hi]; krfl
theorem append_ (n : Nat) {v : PStr} (os : Option PStr) (h : v ≠ SUPPRESS) {d : PStr} (hd : (act (E := E) n).dest = d) (hi : (act (E := E) n).id = n)
    (h1 : (act (E := E) n).type = none) (h2 : (act (E := E) n).choices = .none) (h3 : (act (E := E) n).nargs = .one) (h4 : (act (E := E) n).kind = .append) (h5 : (act (E := E) n).deprecated = false)
    (h6 : ((ArgMod.conflicts traceParser (act (E := E) n)).find? fun c => decide (c.id ∈ (act (E := E) n).id :: ({} : Seen).nonDefault)) = none) (s : σ)
    (h7 : ∀ s, callAction (S.world traceParser) traceParser (fun _ _ => Shell.world.no) (act n) (.str v) os (begin_ traceParser s) = (.ok (), { ns := put d (.list [.str v]) (startNs traceParser []), ext := s })) :
    takeOne (S.world traceParser) traceParser (fun _ _ => Shell.world.no) {} ⟨act n, [v], os⟩ (begin_ traceParser s) =
      (.ok { all := [n], nonDefault := [n], warned := [] }, { ns := put d (.list [.str v]) (startNs traceParser []), ext := s }) := by
  have pb : ∀ {α β : Type} (a : α) (f : α → ArgMod.M σ (CObj E) β), ((pure a : ArgMod.M σ (CObj E) α) >>= f) = f a := fun _ _ => rfl
  have hv : getValues (S.world traceParser) traceParser (act n) [v] = pure (.str v) := value_str h1 rfl (fun w => by unfold checkValue; rw [h2]; rfl) (.inl h3)
  unfold takeOne takeAction
  simp only [h5, hv, pb, h6, Bool.false_eq_true, false_and, and_false, ite_false, ne_eq, List.cons_ne_nil, not_false_eq_true, or_true, ite_true, h]
  rw [bind_run, h7, hi]; rfl
theorem rem_ {a : PStr} (r : Seen) (st : St σ (CObj E)) : takeOne (S.world traceParser) traceParser (fun _ _ => Shell.world.no) r ⟨act 17, [a], none⟩ st =
    (.ok { all := 17 :: r.all, nonDefault := 17 :: r.nonDefault, warned := r.warned }, { st with ns := put (tx "arguments") (.list [.str a]) st.ns }) := by krfl
abbrev noPos : List (Take (CObj E)) := [⟨act 16, [], none⟩, ⟨act 17, [], none⟩]
theorem prog_ {v : PStr} (h : v ≠ SUPPRESS) (s : σ) : takeOne (S.world traceParser) traceParser (fun _ _ => Shell.world.no) {} ⟨act 16, [v], none⟩ (begin_ traceParser s) =
    (.ok { all := [16], nonDefault := [16], warned := [] }, { ns := put (tx "progname") (.str v) (startNs traceParser []), ext := s }) :=
  text_ S 16 none h (by krfl) (by krfl) (by krfl) (by krfl) (.inr (by krfl)) (by krfl) (by krfl) (by krfl) s
theorem table_flags : ∀ p ∈ flagOpts, Gives S traceParser optsOf [tx p.1] p.2 := by
  intro p hp s
  simp only [flagOpts, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> krfl
theorem table_text : ∀ p ∈ textOpts, ∀ v, v ≠ SUPPRESS → Dashless v → Gives S traceParser optsOf [tx p.1, v] (p.2 v) := by
  intro p hp v h hv
  simp only [textOpts, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_ok S (co S (w := "-f") 8 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (text_ S 8 (some (tx "-f")) h (d := tx "file") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl) (by krfl)) (ns := put (tx "arguments") (.list []) (put (tx "file") (.str v) (startNs traceParser []))) (by krfl) (fun s => by krfl)
  · exact one_ok S (co S (w := "--file") 8 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (text_ S 8 (some (tx "--file")) h (d := tx "file") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl) (by krfl)) (ns := put (tx "arguments") (.list []) (put (tx "file") (.str v) (startNs traceParser []))) (by krfl) (fun s => by krfl)
  · exact one_ok S (co S (w := "-C") 9 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (text_ S 9 (some (tx "-C")) h (d := tx "coverdir") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl) (by krfl)) (ns := put (tx "arguments") (.list []) (put (tx "coverdir") (.str v) (startNs traceParser []))) (by krfl) (fun s => by krfl)
  · exact one_ok S (co S (w := "--coverdir") 9 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (text_ S 9 (some (tx "--coverdir")) h (d := tx "coverdir") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl) (by krfl)) (ns := put (tx "arguments") (.list []) (put (tx "coverdir") (.str v) (startNs traceParser []))) (by krfl) (fun s => by krfl)
  · exact one_ok S (co S (w := "--ignore-module") 13 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (fun s => append_ S 13 (some (tx "--ignore-module")) h (d := tx "ignore_module") (by krfl) (by krfl) (by krfl) (by krfl) (by krfl) (by krfl) (by krfl) (by krfl) s (fun s => by krfl)) (ns := put (tx "arguments") (.list []) (put (tx "ignore_module") (.list [.str v]) (startNs traceParser []))) (by krfl) (fun s => by krfl)
  · exact one_ok S (co S (w := "--ignore-dir") 14 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (fun s => append_ S 14 (some (tx "--ignore-dir")) h (d := tx "ignore_dir") (by krfl) (by krfl) (by krfl) (by krfl) (by krfl) (by krfl) (by krfl) (by krfl) s (fun s => by krfl)) (ns := put (tx "arguments") (.list []) (put (tx "ignore_dir") (.list [.str v]) (startNs traceParser []))) (by krfl) (fun s => by krfl)
theorem table_words : (∀ v, v ≠ SUPPRESS → Dashless v → Gives S traceParser optsOf [v] { progname := some v }) ∧
    (∀ v a, v ≠ SUPPRESS → Dashless v → Dashless a → Gives S traceParser optsOf [v, a] { progname := some v, arguments := [a] }) := by
  refine ⟨fun v h hv => ?_, fun v a h hv ha => ?_⟩
  · exact one_ok S (cw S hv [] rfl) rfl (rest := [⟨act 17, [], none⟩]) (by krfl) (prog_ S h) (ns := put (tx "arguments") (.list []) (put (tx "progname") (.str v) (startNs traceParser []))) (by krfl) (fun s => by krfl)
  · exact one_ok S (cw S hv [a] (cw S ha [] rfl)) rfl (rest := [⟨act 17, [a], none⟩]) (by krfl) (prog_ S h) (ns := put (tx "arguments") (.list [.str a]) (put (tx "progname") (.str v) (startNs traceParser []))) (by krfl) (fun s => by krfl)
theorem table_after : ∀ p ∈ flagOpts, ∀ v, v ≠ SUPPRESS → Dashless v → Gives S traceParser optsOf [v, tx p.1] { progname := some v, arguments := [tx p.1] } := by
  intro p hp v h hv
  have key : ∀ (w : String) (n : Nat), classify (S.world traceParser) traceParser [tx w] = .ok [topt w n] → takesOf (plan (traceParser (E := E)) false [tw v, topt w n]).1.1 = [⟨act 16, [v], none⟩, ⟨act 17, [tx w], none⟩] →
      (∀ s, (foldX (takeOne (S.world traceParser) traceParser fun _ _ => Shell.world.no) { all := [16], nonDefault := [16], warned := [] } [⟨act 17, [tx w], none⟩] >>= finish S traceParser (plan traceParser false [tw v, topt w n])) { ns := put (tx "progname") (.str v) (startNs traceParser []), ext := s } =
        (.ok [], { ns := put (tx "arguments") (.list [.str (tx w)]) (put (tx "progname") (.str v) (startNs traceParser [])), ext := s })) → Gives S traceParser optsOf [v, tx w] { progname := some v, arguments := [tx w] } :=
    fun w n h1 h2 h3 => one_ok S (cw S hv [tx w] h1) rfl h2 (prog_ S h) (ns := put (tx "arguments") (.list [.str (tx w)]) (put (tx "progname") (.str v) (startNs traceParser []))) (by krfl) h3
  simp only [flagOpts, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key "-c" 2 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "--count" 2 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "-t" 3 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "--trace" 3 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "-l" 4 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "--listfuncs" 4 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "-T" 5 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "--trackcalls" 5 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "-r" 6 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "--report" 6 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "-R" 7 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "--no-report" 7 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "-m" 10 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "--missing" 10 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "-s" 11 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "--summary" 11 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "-g" 12 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "--timing" 12 (by krfl) (by krfl) (fun s => by krfl)
  · exact key "--module" 15 (by krfl) (by krfl) (fun s => by krfl)
theorem table_both : Refuses S traceParser [tx "-r", tx "-R"] (tx "argument -R/--no-report: not allowed with argument -r/--report") ∧
    Refuses S traceParser [tx "-R", tx "-r"] (tx "argument -r/--report: not allowed with argument -R/--no-report") :=
  ⟨fun s => (parse_arg (l := [topt "-r" 6, topt "-R" 7]) (st := { ns := put (tx "report") (.bool true) (startNs traceParser []), ext := s }) (n := some (tx "-R/--no-report")) (m := tx "not allowed with argument -r/--report") rfl rfl (by krfl) (by krfl) rfl).trans (by krfl),
   fun s => (parse_arg (l := [topt "-R" 7, topt "-r" 6]) (st := { ns := put (tx "no_report") (.bool true) (startNs traceParser []), ext := s }) (n := some (tx "-r/--report")) (m := tx "not allowed with argument -R/--no-report") rfl rfl (by krfl) (by krfl) rfl).trans (by krfl)⟩
theorem table_version (s : σ) : readArgs S traceParser (some [tx "--version"]) s = thenExit (S.printText (tx "trace 2.0")) 0 s := by
  have h1 : classify (S.world traceParser) traceParser [tx "--version"] = .ok [topt "--version" 1] := by krfl
  have ht : takeOne (S.world traceParser) traceParser (fun _ _ => Shell.world.no) {} ⟨act 1, [], some (tx "--version")⟩ (begin_ traceParser s) =
      ((thenExit (α := Seen) (S.printText (tx "trace 2.0")) 0 s).1, { ns := startNs traceParser [], ext := (thenExit (α := Seen) (S.printText (tx "trace 2.0")) 0 s).2 }) := by
    have e : takeOne (S.world traceParser) traceParser (fun _ _ => Shell.world.no) {} ⟨act 1, [], some (tx "--version")⟩ (begin_ traceParser s) =
        (((ArgMod.run ((S.world traceParser).printText 0 (tx "trace 2.0")) >>= fun _ => ArgMod.run ((S.world traceParser).exit 0) : ArgMod.M σ (CObj E) Unit) >>= fun _ => (pure { all := [1], nonDefault := [1], warned := [] } : ArgMod.M σ (CObj E) Seen)) (begin_ traceParser s)) := by krfl
    rw [e]
    rw [bind_run, bind_run]
    have hp : (ArgMod.run ((S.world traceParser).printText 0 (tx "trace 2.0")) : ArgMod.M σ (CObj E) Unit) (begin_ traceParser s) =
        ((ext (S.printText (tx "trace 2.0")) s).1, { ns := startNs traceParser [], ext := (ext (S.printText (tx "trace 2.0")) s).2 }) := by krfl
    rw [hp]
    have hq : ∀ (st : St σ (CObj E)), (ArgMod.run ((S.world traceParser).exit 0) : ArgMod.M σ (CObj E) Unit) st = (.error (.exit 0), st) := fun st => by krfl
    unfold thenExit
    rcases ext (S.printText (tx "trace 2.0")) s with ⟨a | a, b⟩
    · rfl
    · dsimp only; rw [hq]
  have hr : ∃ st e, onToks S traceParser [topt "--version" 1] (begin_ traceParser s) = (.error e, st) ∧ (∀ n m, e ≠ .arg n m) ∧ (thenExit (S.printText (tx "trace 2.0")) 0 s : Except _ (NS (CObj E)) × σ) = (.error e, st.ext) := by
    rw [onToks_takes (⟨act 1, [], some (tx "--version")⟩ :: noPos) (by krfl), bind_run]; unfold foldX
    rw [bind_run, ht]
    unfold thenExit ext
    rcases S.printText (tx "trace 2.0") s with ⟨a | a, b⟩
    · exact ⟨_, _, rfl, (by intro n m h; cases h), rfl⟩
    · exact ⟨_, _, rfl, (by intro n m h; cases h), rfl⟩
  obtain ⟨st, e, h3, h4, h5⟩ := hr
  rw [parse_exc rfl rfl h1 h3 h4, h5]
end
theorem tableLaw_proven : TableLaw @traceParser := fun _ _ _ S =>
  ⟨fun s => by krfl, table_flags S, table_text S, (table_words S).1, (table_words S).2, table_after S, (table_both S).1, (table_both S).2, table_version S⟩
end PyLean.CoreLibs.TraceArgs
