import PyLean.CoreLibs.ArgMod.Cmd
import PyLean.CoreLibs.CalStat.CalMain

/-! `calendar.main(args)`, Lib/calendar.py:879-993, from the command line. -/

namespace PyLean.CoreLibs.CalStat.CalArgs

open PyLean PyLean.CoreLibs.CalStat PyLean.CoreLibs.ArgMod.Cmd
open PyLean.CoreLibs.ArgMod (Act Parser NS Exc Op St Seen Tok Take SUPPRESS classify startNs takeOne put parseOptional plan takesOf actionName checkValue)
open PyLean.CoreLibs.Cli (foldX raise bind_run pure_run PStr cs)
abbrev AV (E : Type) := PyLean.CoreLibs.ArgMod.Val (CObj E)

/-- The parser, Lib/calendar.py:881-941, after the `-h` of `ArgumentParser`. -/
def calParser {E : Type} : Parser (CObj E) := mkParser [
    { opts := [cs "-w", cs "--width"], dest := cs "width", dflt := .int 2, type := some .int, help := some (cs "width of date column") },
    { opts := [cs "-l", cs "--lines"], dest := cs "lines", dflt := .int 1, type := some .int, help := some (cs "number of lines for each week") },
    { opts := [cs "-s", cs "--spacing"], dest := cs "spacing", dflt := .int 6, type := some .int, help := some (cs "spacing between months") },
    { opts := [cs "-m", cs "--months"], dest := cs "months", dflt := .int 3, type := some .int, help := some (cs "months per row") },
    { opts := [cs "-c", cs "--css"], dest := cs "css", dflt := .str (cs "calendar.css"), help := some (cs "CSS to use for page") },
    { opts := [cs "-L", cs "--locale"], dest := cs "locale", help := some (cs "locale to use for month and weekday names") },
    { opts := [cs "-e", cs "--encoding"], dest := cs "encoding", help := some (cs "encoding to use for output") },
    { opts := [cs "-t", cs "--type"], dest := cs "type", dflt := .str (cs "text"), choices := .list [.str (cs "text"), .str (cs "html")], help := some (cs "output type (`text` or `html`)") },
    { opts := [cs "-f", cs "--first-weekday"], dest := cs "first_weekday", dflt := .int 0, type := some .int, help := some (cs "weekday (0 is Monday, 6 is Sunday) to start each week") },
    { dest := cs "year", nargs := .opt, type := some .int, help := some (cs "year number") },
    { dest := cs "month", nargs := .opt, type := some .int, help := some (cs "month number (1-12)") }] []

/-- The strings of this model are lists of characters. -/
def toStr (s : PStr) : Str := s.map Char.ofNat
/-- What `main` reads of the namespace. -/
def optionsOf {E : Type} (ns : NS (CObj E)) : Options where
  width := number ns "width"
  lines := number ns "lines"
  spacing := number ns "spacing"
  months := number ns "months"
  css := toStr (text ns "css")
  locale := (optText ns "locale").map toStr
  encoding := (optText ns "encoding").map toStr
  type := toStr (text ns "type")
  firstWeekday := number ns "first_weekday"
  year := optNumber ns "year"
  month := optNumber ns "month"

/-! ### What the options mean -/

/-- What an option that takes an int does. -/
def intOpts : List (String × String × (Int → Options)) := [
  ("-w", "--width", fun n => { width := n }),
  ("-l", "--lines", fun n => { lines := n }),
  ("-s", "--spacing", fun n => { spacing := n }),
  ("-m", "--months", fun n => { months := n }),
  ("-f", "--first-weekday", fun n => { firstWeekday := n })]
/-- What an option that takes a text does. -/
def textOpts : List (String × String × (Str → Options)) := [
  ("-c", "--css", fun s => { css := s }), ("-L", "--locale", fun s => { locale := some s }), ("-e", "--encoding", fun s => { encoding := some s })]
/-- The refusal of a word that is no int. -/
def noInt (name : String) (v : PStr) : PStr := cs ("argument " ++ name ++ ": invalid int value: ") ++ CoreLibs.ArgMod.repr v
/-- The refusal of another type. `hint` is what `difflib` finds near it. -/
def noType (v : PStr) (hint : Option PStr) : PStr :=
  cs "argument -t/--type: invalid choice: " ++ CoreLibs.ArgMod.repr v ++ (match hint with | some h => cs ", maybe you meant " ++ CoreLibs.ArgMod.repr h ++ cs "?" | none => []) ++
    cs " (choose from 'text', 'html')"

/-- **The command line of `calendar`.** Without arguments: this year as text, 2 columns for a day, 1 line for a week, 6 spaces between months, 3 months in a row, weeks from Monday,
`calendar.css`, no locale and no encoding. The first word is the year, the second the month, both as `int()` reads them; a third is refused. Each option sets its one value, by either name
and after a `=`. The type is `text` or `html`. `-h` prints the help and exits with 0. -/
def TableLaw : Prop :=
  ∀ (σ E : Type) [DecidableEq E] (S : Shell σ E),
    Gives S calParser optionsOf [] {} ∧
    (∀ v n, S.toInt v = some n → Dashless v → Gives S calParser optionsOf [v] { year := some n }) ∧
    (∀ v n w k, S.toInt v = some n → S.toInt w = some k → Dashless v → Dashless w → Gives S calParser optionsOf [v, w] { year := some n, month := some k }) ∧
    (∀ v, S.toInt v = none → Dashless v → Refuses S calParser [v] (noInt "year" v)) ∧
    (∀ v n w, S.toInt v = some n → S.toInt w = none → Dashless v → Dashless w → Refuses S calParser [v, w] (noInt "month" w)) ∧
    (∀ v n w k x, S.toInt v = some n → S.toInt w = some k → Dashless v → Dashless w → Dashless x → Refuses S calParser [v, w, x] (cs "unrecognized arguments: " ++ x)) ∧
    (∀ p ∈ intOpts, ∀ v n, S.toInt v = some n → (Dashless v → Gives S calParser optionsOf [cs p.1, v] (p.2.2 n) ∧ Gives S calParser optionsOf [cs p.2.1, v] (p.2.2 n)) ∧
      Gives S calParser optionsOf [cs p.2.1 ++ 61 :: v] (p.2.2 n)) ∧
    (∀ p ∈ intOpts, ∀ v, S.toInt v = none → (Dashless v → Refuses S calParser [cs p.1, v] (noInt (p.1 ++ "/" ++ p.2.1) v)) ∧
      Refuses S calParser [cs p.2.1 ++ 61 :: v] (noInt (p.1 ++ "/" ++ p.2.1) v)) ∧
    (∀ p ∈ textOpts, ∀ v, v ≠ SUPPRESS → (Dashless v → Gives S calParser optionsOf [cs p.1, v] (p.2.2 (toStr v)) ∧ Gives S calParser optionsOf [cs p.2.1, v] (p.2.2 (toStr v))) ∧
      Gives S calParser optionsOf [cs p.2.1 ++ 61 :: v] (p.2.2 (toStr v))) ∧
    (∀ o ∈ ["-t", "--type"], ∀ v ∈ ["text", "html"], Gives S calParser optionsOf [cs o, cs v] { type := lit v }) ∧
    (∀ o ∈ ["-t", "--type"], ∀ v, v ≠ cs "text" → v ≠ cs "html" → Dashless v → Refuses S calParser [cs o, v] (noType v (S.closest v [cs "text", cs "html"]))) ∧
    (∀ o ∈ ["-h", "--help"], ∀ s, readArgs S calParser (some [cs o]) s = thenExit (S.printHelp calParser) 0 s)

section
variable {σ E : Type} [DecidableEq E] (S : Shell σ E)
/-- The action with this place. -/
def act (n : Nat) : Act (CObj E) := calParser.acts.getD n {}
def tw (f : PStr) : Tok (CObj E) := ⟨f, .A, []⟩
theorem gives {args : List PStr} {l : List (Tok (CObj E))} (h : classify (S.world calParser) calParser args = .ok l) {ns : NS (CObj E)} {o : Options} (ho : optionsOf ns = o)
    (hr : ∀ s, onToks S calParser l (begin_ calParser s) = (.ok [], { ns := ns, ext := s })) : Gives S calParser optionsOf args o := fun s => by
  rw [parse_fine rfl rfl h (hr s)]; rw [← ho]; rfl
theorem cw {f : PStr} (h : Dashless f) (l : List PStr) {ts : List (Tok (CObj E))} (hl : classify (S.world calParser) calParser l = .ok ts) :
    classify (S.world calParser) calParser (f :: l) = .ok (tw f :: ts) := by
  rw [classify_word rfl (by krfl) h, hl]; rfl
/-- An option string of the parser. -/
def topt (w : String) (n : Nat) : Tok (CObj E) := ⟨cs w, .O, [⟨some (act n), cs w, none, none⟩]⟩
theorem co {w : String} (n : Nat) (h1 : cs w ≠ [45, 45]) (h : parseOptional (S.world calParser) calParser (cs w) = .ok (some [⟨some (act n), cs w, none, none⟩])) (l : List PStr) {ts : List (Tok (CObj E))}
    (hl : classify (S.world calParser) calParser l = .ok ts) : classify (S.world calParser) calParser (cs w :: l) = .ok (topt w n :: ts) := by
  rw [classify_opt h1 h, hl]; rfl
/-- `--option=v`. -/
def tval (w : String) (n : Nat) (v : PStr) : Tok (CObj E) := ⟨cs w ++ 61 :: v, .O, [⟨some (act n), cs w, some [61], some v⟩]⟩
theorem cval {w : String} (n : Nat) (v : PStr) (h1 : cs w ++ 61 :: v ≠ [45, 45]) (h : parseOptional (S.world calParser) calParser (cs w ++ 61 :: v) = .ok (some [⟨some (act n), cs w, some [61], some v⟩])) :
    classify (S.world calParser) calParser [cs w ++ 61 :: v] = .ok [tval w n v] := by
  rw [classify_opt h1 h]; rfl

/-- One option or positional with a value `x`, all others absent. -/
theorem one_ok {args : List PStr} {l : List (Tok (CObj E))} {t : Take (CObj E)} {rest : List (Take (CObj E))} {ns : NS (CObj E)} {o : Options} {r : Seen} {d : PStr} {x : AV E}
    (h : classify (S.world calParser) calParser args = .ok l) {q} (hq : plan calParser false l = q) (ht : takesOf q.1.1 = t :: rest)
    (hk : takeOne (S.world calParser) calParser (fun _ _ => Shell.world.no) {} t = fun st => (.ok r, { st with ns := put d x st.ns })) (ho : optionsOf ns = o)
    (hr : ∀ s, (foldX (takeOne (S.world calParser) calParser fun _ _ => Shell.world.no) r rest >>= finish S calParser q) { ns := put d x (startNs calParser []), ext := s } = (.ok [], { ns := ns, ext := s })) :
    Gives S calParser optionsOf args o := by
  refine gives S h ho fun s => ?_
  rw [onToks_plan q _ hq ht, ← hr s, foldX, hk]; krfl
theorem one_bad {args : List PStr} {l : List (Tok (CObj E))} {t : Take (CObj E)} {rest : List (Take (CObj E))} {name m msg : PStr}
    (h : classify (S.world calParser) calParser args = .ok l) {q} (hq : plan calParser false l = q) (ht : takesOf q.1.1 = t :: rest)
    (hk : takeOne (S.world calParser) calParser (fun _ _ => Shell.world.no) {} t = raise (.arg (some name) m)) (hm : CoreLibs.ArgMod.argText (some name) m = msg) : Refuses S calParser args msg := fun s => by
  rw [← hm]
  refine parse_arg (st := begin_ calParser s) rfl rfl h ?_ rfl
  rw [onToks_plan q _ hq ht, foldX, hk]; rfl

theorem int_ (n : Nat) {v : PStr} {k : Int} (os : Option PStr) (r : Seen) (h : S.toInt v = some k) {d : PStr} (hd : (act (E := E) n).dest = d) (hi : (act (E := E) n).id = n)
    (h1 : (act (E := E) n).type = some .int) (h2 : (act (E := E) n).choices = .none) (h3 : (act (E := E) n).nargs = .one ∨ (act (E := E) n).nargs = .opt) (h4 : (act (E := E) n).kind = .store) (h5 : (act (E := E) n).deprecated = false) :
    takeOne (S.world calParser) calParser (fun _ _ => Shell.world.no) r ⟨act n, [v], os⟩ =
      fun st => (.ok { all := n :: r.all, nonDefault := n :: r.nonDefault, warned := r.warned }, { st with ns := put d (.int k) st.ns }) := by
  rw [take_store (value_int h1 rfl h2 h3 h) (by intro e; cases e) h4 h5 (by krfl), hd, hi]
theorem text_ (n : Nat) {v : PStr} (os : Option PStr) (r : Seen) (h : v ≠ SUPPRESS) {d : PStr} (hd : (act (E := E) n).dest = d) (hi : (act (E := E) n).id = n)
    (h1 : (act (E := E) n).type = none) (h2 : (act (E := E) n).choices = .none) (h3 : (act (E := E) n).nargs = .one ∨ (act (E := E) n).nargs = .opt) (h4 : (act (E := E) n).kind = .store) (h5 : (act (E := E) n).deprecated = false) :
    takeOne (S.world calParser) calParser (fun _ _ => Shell.world.no) r ⟨act n, [v], os⟩ =
      fun st => (.ok { all := n :: r.all, nonDefault := n :: r.nonDefault, warned := r.warned }, { st with ns := put d (.str v) st.ns }) := by
  rw [take_store (value_str h1 rfl (fun w => by unfold checkValue; rw [h2]; rfl) h3) (fun e => h (by injection e)) h4 h5 (by krfl), hd, hi]
theorem badInt_ (n : Nat) {v : PStr} (os : Option PStr) (r : Seen) (h : S.toInt v = none) {name : PStr} (hn : actionName (S.world calParser) (act n) = pure (some name))
    (h1 : (act (E := E) n).type = some .int) (h3 : (act (E := E) n).nargs = .one ∨ (act (E := E) n).nargs = .opt) (h5 : (act (E := E) n).deprecated = false) :
    takeOne (S.world calParser) calParser (fun _ _ => Shell.world.no) r ⟨act n, [v], os⟩ = raise (.arg (some name) (cs "invalid int value: " ++ CoreLibs.ArgMod.repr v)) :=
  take_bad (value_noInt h1 rfl h3 h hn) h5

theorem year_ {v : PStr} {k : Int} (r : Seen) (h : S.toInt v = some k) : takeOne (S.world calParser) calParser (fun _ _ => Shell.world.no) r ⟨act 10, [v], none⟩ =
      fun st => (.ok { all := 10 :: r.all, nonDefault := 10 :: r.nonDefault, warned := r.warned }, { st with ns := put (cs "year") (.int k) st.ns }) :=
  int_ S 10 none r h (by krfl) (by krfl) (by krfl) (by krfl) (.inr (by krfl)) (by krfl) (by krfl)
theorem month_ {v : PStr} {k : Int} (r : Seen) (h : S.toInt v = some k) : takeOne (S.world calParser) calParser (fun _ _ => Shell.world.no) r ⟨act 11, [v], none⟩ =
      fun st => (.ok { all := 11 :: r.all, nonDefault := 11 :: r.nonDefault, warned := r.warned }, { st with ns := put (cs "month") (.int k) st.ns }) :=
  int_ S 11 none r h (by krfl) (by krfl) (by krfl) (by krfl) (.inr (by krfl)) (by krfl) (by krfl)
theorem badMonth_ {v : PStr} (r : Seen) (h : S.toInt v = none) : takeOne (S.world calParser) calParser (fun _ _ => Shell.world.no) r ⟨act 11, [v], none⟩ =
    raise (.arg (some (cs "month")) (cs "invalid int value: " ++ CoreLibs.ArgMod.repr v)) :=
  badInt_ S 11 none r h (by krfl) (by krfl) (.inr (by krfl)) (by krfl)

theorem table_words : Gives S calParser optionsOf [] {} ∧
    (∀ v n, S.toInt v = some n → Dashless v → Gives S calParser optionsOf [v] { year := some n }) ∧
    (∀ v n w k, S.toInt v = some n → S.toInt w = some k → Dashless v → Dashless w → Gives S calParser optionsOf [v, w] { year := some n, month := some k }) ∧
    (∀ v, S.toInt v = none → Dashless v → Refuses S calParser [v] (noInt "year" v)) ∧
    (∀ v n w, S.toInt v = some n → S.toInt w = none → Dashless v → Dashless w → Refuses S calParser [v, w] (noInt "month" w)) ∧
    (∀ v n w k x, S.toInt v = some n → S.toInt w = some k → Dashless v → Dashless w → Dashless x → Refuses S calParser [v, w, x] (cs "unrecognized arguments: " ++ x)) := by
  refine ⟨fun s => by krfl, fun v n h hv => ?_, fun v n w k h h' hv hw => ?_, fun v h hv => ?_, fun v n w h h' hv hw s => ?_, fun v n w k x h h' hv hw hx s => ?_⟩
  · exact one_ok S (cw S hv [] rfl) rfl (rest := [⟨act 11, [], none⟩]) (by krfl) (year_ S {} h) (ns := put (cs "year") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl)
  · refine gives S (cw S hv [w] (cw S hw [] rfl)) (ns := put (cs "month") (.int k) (put (cs "year") (.int n) (startNs calParser []))) (by krfl) fun s => ?_
    rw [onToks_takes [⟨act 10, [v], none⟩, ⟨act 11, [w], none⟩] (by krfl)]; simp only [foldX, year_ S _ h, month_ S _ h']; krfl
  · exact one_bad S (cw S hv [] rfl) rfl (t := ⟨act 10, [v], none⟩) (rest := [⟨act 11, [], none⟩]) (by krfl) (badInt_ S 10 none {} h (name := cs "year") (by krfl) (by krfl) (.inr (by krfl)) (by krfl)) (by krfl)
  · refine (parse_arg (st := ({ ns := put (cs "year") (.int n) (startNs calParser []), ext := s } : St σ (CObj E))) (n := some (cs "month")) (m := cs "invalid int value: " ++ CoreLibs.ArgMod.repr w) rfl rfl
      (cw S hv [w] (cw S hw [] rfl)) ?_ rfl).trans (by krfl)
    rw [onToks_takes [⟨act 10, [v], none⟩, ⟨act 11, [w], none⟩] (by krfl)]; simp only [foldX, year_ S _ h, badMonth_ S _ h']; krfl
  · refine parse_extras (x := x) (xs := []) (ns := put (cs "month") (.int k) (put (cs "year") (.int n) (startNs calParser []))) rfl rfl (cw S hv _ (cw S hw _ (cw S hx [] rfl))) ?_
    rw [onToks_takes [⟨act 10, [v], none⟩, ⟨act 11, [w], none⟩] (by krfl)]; simp only [foldX, year_ S _ h, month_ S _ h']; krfl

/-- What is absent after an option. -/
abbrev noPos : List (Take (CObj E)) := [⟨act 10, [], none⟩, ⟨act 11, [], none⟩]

theorem table_int : (∀ p ∈ intOpts, ∀ v n, S.toInt v = some n → (Dashless v → Gives S calParser optionsOf [cs p.1, v] (p.2.2 n) ∧ Gives S calParser optionsOf [cs p.2.1, v] (p.2.2 n)) ∧
      Gives S calParser optionsOf [cs p.2.1 ++ 61 :: v] (p.2.2 n)) ∧
    (∀ p ∈ intOpts, ∀ v, S.toInt v = none → (Dashless v → Refuses S calParser [cs p.1, v] (noInt (p.1 ++ "/" ++ p.2.1) v)) ∧
      Refuses S calParser [cs p.2.1 ++ 61 :: v] (noInt (p.1 ++ "/" ++ p.2.1) v)) := by
  constructor
  · intro p hp v n h
    simp only [intOpts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun hv => ⟨one_ok S (co S (w := "-w") 1 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (int_ S 1 (some (cs "-w")) {} h (d := cs "width") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "width") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl),
          one_ok S (co S (w := "--width") 1 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (int_ S 1 (some (cs "--width")) {} h (d := cs "width") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "width") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩,
        one_ok S (cval S (w := "--width") 1 v (by intro h; cases h) (by krfl)) (plan_eq (by krfl)) (rest := noPos) (by krfl) (int_ S 1 (some (cs "--width")) {} h (d := cs "width") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "width") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩
    · exact ⟨fun hv => ⟨one_ok S (co S (w := "-l") 2 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (int_ S 2 (some (cs "-l")) {} h (d := cs "lines") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "lines") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl),
          one_ok S (co S (w := "--lines") 2 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (int_ S 2 (some (cs "--lines")) {} h (d := cs "lines") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "lines") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩,
        one_ok S (cval S (w := "--lines") 2 v (by intro h; cases h) (by krfl)) (plan_eq (by krfl)) (rest := noPos) (by krfl) (int_ S 2 (some (cs "--lines")) {} h (d := cs "lines") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "lines") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩
    · exact ⟨fun hv => ⟨one_ok S (co S (w := "-s") 3 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (int_ S 3 (some (cs "-s")) {} h (d := cs "spacing") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "spacing") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl),
          one_ok S (co S (w := "--spacing") 3 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (int_ S 3 (some (cs "--spacing")) {} h (d := cs "spacing") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "spacing") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩,
        one_ok S (cval S (w := "--spacing") 3 v (by intro h; cases h) (by krfl)) (plan_eq (by krfl)) (rest := noPos) (by krfl) (int_ S 3 (some (cs "--spacing")) {} h (d := cs "spacing") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "spacing") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩
    · exact ⟨fun hv => ⟨one_ok S (co S (w := "-m") 4 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (int_ S 4 (some (cs "-m")) {} h (d := cs "months") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "months") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl),
          one_ok S (co S (w := "--months") 4 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (int_ S 4 (some (cs "--months")) {} h (d := cs "months") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "months") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩,
        one_ok S (cval S (w := "--months") 4 v (by intro h; cases h) (by krfl)) (plan_eq (by krfl)) (rest := noPos) (by krfl) (int_ S 4 (some (cs "--months")) {} h (d := cs "months") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "months") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩
    · exact ⟨fun hv => ⟨one_ok S (co S (w := "-f") 9 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (int_ S 9 (some (cs "-f")) {} h (d := cs "first_weekday") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "first_weekday") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl),
          one_ok S (co S (w := "--first-weekday") 9 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (int_ S 9 (some (cs "--first-weekday")) {} h (d := cs "first_weekday") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "first_weekday") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩,
        one_ok S (cval S (w := "--first-weekday") 9 v (by intro h; cases h) (by krfl)) (plan_eq (by krfl)) (rest := noPos) (by krfl) (int_ S 9 (some (cs "--first-weekday")) {} h (d := cs "first_weekday") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "first_weekday") (.int n) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩
  · intro p hp v h
    simp only [intOpts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun hv => one_bad S (co S (w := "-w") 1 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (badInt_ S 1 (some (cs "-w")) {} h (name := cs "-w/--width") (by krfl) (by krfl) (.inl (by krfl)) (by krfl)) (by krfl),
        one_bad S (cval S (w := "--width") 1 v (by intro h; cases h) (by krfl)) (plan_eq (by krfl)) (rest := noPos) (by krfl) (badInt_ S 1 (some (cs "--width")) {} h (name := cs "-w/--width") (by krfl) (by krfl) (.inl (by krfl)) (by krfl)) (by krfl)⟩
    · exact ⟨fun hv => one_bad S (co S (w := "-l") 2 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (badInt_ S 2 (some (cs "-l")) {} h (name := cs "-l/--lines") (by krfl) (by krfl) (.inl (by krfl)) (by krfl)) (by krfl),
        one_bad S (cval S (w := "--lines") 2 v (by intro h; cases h) (by krfl)) (plan_eq (by krfl)) (rest := noPos) (by krfl) (badInt_ S 2 (some (cs "--lines")) {} h (name := cs "-l/--lines") (by krfl) (by krfl) (.inl (by krfl)) (by krfl)) (by krfl)⟩
    · exact ⟨fun hv => one_bad S (co S (w := "-s") 3 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (badInt_ S 3 (some (cs "-s")) {} h (name := cs "-s/--spacing") (by krfl) (by krfl) (.inl (by krfl)) (by krfl)) (by krfl),
        one_bad S (cval S (w := "--spacing") 3 v (by intro h; cases h) (by krfl)) (plan_eq (by krfl)) (rest := noPos) (by krfl) (badInt_ S 3 (some (cs "--spacing")) {} h (name := cs "-s/--spacing") (by krfl) (by krfl) (.inl (by krfl)) (by krfl)) (by krfl)⟩
    · exact ⟨fun hv => one_bad S (co S (w := "-m") 4 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (badInt_ S 4 (some (cs "-m")) {} h (name := cs "-m/--months") (by krfl) (by krfl) (.inl (by krfl)) (by krfl)) (by krfl),
        one_bad S (cval S (w := "--months") 4 v (by intro h; cases h) (by krfl)) (plan_eq (by krfl)) (rest := noPos) (by krfl) (badInt_ S 4 (some (cs "--months")) {} h (name := cs "-m/--months") (by krfl) (by krfl) (.inl (by krfl)) (by krfl)) (by krfl)⟩
    · exact ⟨fun hv => one_bad S (co S (w := "-f") 9 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (badInt_ S 9 (some (cs "-f")) {} h (name := cs "-f/--first-weekday") (by krfl) (by krfl) (.inl (by krfl)) (by krfl)) (by krfl),
        one_bad S (cval S (w := "--first-weekday") 9 v (by intro h; cases h) (by krfl)) (plan_eq (by krfl)) (rest := noPos) (by krfl) (badInt_ S 9 (some (cs "--first-weekday")) {} h (name := cs "-f/--first-weekday") (by krfl) (by krfl) (.inl (by krfl)) (by krfl)) (by krfl)⟩

theorem table_text : ∀ p ∈ textOpts, ∀ v, v ≠ SUPPRESS → (Dashless v → Gives S calParser optionsOf [cs p.1, v] (p.2.2 (toStr v)) ∧ Gives S calParser optionsOf [cs p.2.1, v] (p.2.2 (toStr v))) ∧
      Gives S calParser optionsOf [cs p.2.1 ++ 61 :: v] (p.2.2 (toStr v)) := by
  intro p hp v h
  simp only [textOpts, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨fun hv => ⟨one_ok S (co S (w := "-c") 5 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (text_ S 5 (some (cs "-c")) {} h (d := cs "css") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "css") (.str v) (startNs calParser [])) (by krfl) (fun s => by krfl),
          one_ok S (co S (w := "--css") 5 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (text_ S 5 (some (cs "--css")) {} h (d := cs "css") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "css") (.str v) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩,
        one_ok S (cval S (w := "--css") 5 v (by intro h; cases h) (by krfl)) (plan_eq (by krfl)) (rest := noPos) (by krfl) (text_ S 5 (some (cs "--css")) {} h (d := cs "css") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "css") (.str v) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩
  · exact ⟨fun hv => ⟨one_ok S (co S (w := "-L") 6 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (text_ S 6 (some (cs "-L")) {} h (d := cs "locale") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "locale") (.str v) (startNs calParser [])) (by krfl) (fun s => by krfl),
          one_ok S (co S (w := "--locale") 6 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (text_ S 6 (some (cs "--locale")) {} h (d := cs "locale") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "locale") (.str v) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩,
        one_ok S (cval S (w := "--locale") 6 v (by intro h; cases h) (by krfl)) (plan_eq (by krfl)) (rest := noPos) (by krfl) (text_ S 6 (some (cs "--locale")) {} h (d := cs "locale") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "locale") (.str v) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩
  · exact ⟨fun hv => ⟨one_ok S (co S (w := "-e") 7 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (text_ S 7 (some (cs "-e")) {} h (d := cs "encoding") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "encoding") (.str v) (startNs calParser [])) (by krfl) (fun s => by krfl),
          one_ok S (co S (w := "--encoding") 7 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (text_ S 7 (some (cs "--encoding")) {} h (d := cs "encoding") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "encoding") (.str v) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩,
        one_ok S (cval S (w := "--encoding") 7 v (by intro h; cases h) (by krfl)) (plan_eq (by krfl)) (rest := noPos) (by krfl) (text_ S 7 (some (cs "--encoding")) {} h (d := cs "encoding") (by krfl) (by krfl) (by krfl) (by krfl) (.inl (by krfl)) (by krfl) (by krfl)) (ns := put (cs "encoding") (.str v) (startNs calParser [])) (by krfl) (fun s => by krfl)⟩

theorem type_bad {v : PStr} (h1 : v ≠ cs "text") (h2 : v ≠ cs "html") (os : Option PStr) : takeOne (S.world calParser) calParser (fun _ _ => Shell.world.no) {} ⟨act 8, [v], os⟩ =
    raise (.arg (some (cs "-t/--type")) (cs "invalid choice: " ++ CoreLibs.ArgMod.repr v ++ (match S.closest v [cs "text", cs "html"] with
      | some h => cs ", maybe you meant " ++ CoreLibs.ArgMod.repr h ++ cs "?" | none => []) ++ cs " (choose from 'text', 'html')")) := by
  refine take_bad ?_ (by krfl)
  have b1 : (v == cs "text") = false := by simpa using h1
  have b2 : (v == cs "html") = false := by simpa using h2
  have hc : ∀ (st : St σ (CObj E)), checkValue (S.world calParser) calParser (act 8) (.str v) st = raise (.arg (some (cs "-t/--type")) (cs "invalid choice: " ++ CoreLibs.ArgMod.repr v ++ (match S.closest v [cs "text", cs "html"] with
      | some h => cs ", maybe you meant " ++ CoreLibs.ArgMod.repr h ++ cs "?" | none => []) ++ cs " (choose from 'text', 'html')")) st := by
    intro st
    have hm : CoreLibs.ArgMod.inChoices (S.world calParser) (.str v) (act (E := E) 8).choices = (pure false : CoreLibs.ArgMod.M σ (CObj E) Bool) := by
      rw [show (act (E := E) 8).choices = .list [.str (cs "text"), .str (cs "html")] by krfl]
      unfold CoreLibs.ArgMod.inChoices CoreLibs.ArgMod.memM CoreLibs.ArgMod.memM CoreLibs.ArgMod.memM CoreLibs.ArgMod.eqM
      simp only [CoreLibs.ArgMod.Val.plain, and_self, ite_true, CoreLibs.ArgMod.Val.same, b1, b2]; rfl
    have ass : ∀ x : PStr, x ++ cs " (choose from 'text', 'html')" = x ++ cs " (choose from " ++ CoreLibs.ArgMod.join (cs ", ") ([cs "text", cs "html"].map CoreLibs.ArgMod.repr) ++ cs ")" := fun x => by
      rw [List.append_assoc, List.append_assoc]; exact congrArg (x ++ ·) (by decide +kernel)
    unfold checkValue
    rw [hm, ass]
    krfl
  unfold CoreLibs.ArgMod.getValues
  rw [if_neg (by simp), if_neg (by simp), if_pos ⟨rfl, .inl (by krfl)⟩, show [v].headD [] = v from rfl]
  rw [show CoreLibs.ArgMod.getValue (S.world calParser) calParser (act 8) v = pure (.str v) by krfl]
  funext st
  show (checkValue (S.world calParser) calParser (act 8) (.str v) >>= fun _ => (pure (.str v) : CoreLibs.ArgMod.M σ (CObj E) (AV E))) st = _
  rw [bind_run, hc]; rfl
theorem table_type : (∀ o ∈ ["-t", "--type"], ∀ v ∈ ["text", "html"], Gives S calParser optionsOf [cs o, cs v] { type := lit v }) ∧
    (∀ o ∈ ["-t", "--type"], ∀ v, v ≠ cs "text" → v ≠ cs "html" → Dashless v → Refuses S calParser [cs o, v] (noType v (S.closest v [cs "text", cs "html"]))) := by
  constructor
  · intro o ho v hv s
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho hv
    rcases ho with rfl | rfl <;> rcases hv with rfl | rfl <;> krfl
  · intro o ho v h1 h2 hv
    have hm : CoreLibs.ArgMod.argText (some (cs "-t/--type")) (cs "invalid choice: " ++ CoreLibs.ArgMod.repr v ++ (match S.closest v [cs "text", cs "html"] with
      | some h => cs ", maybe you meant " ++ CoreLibs.ArgMod.repr h ++ cs "?" | none => []) ++ cs " (choose from 'text', 'html')") = noType v (S.closest v [cs "text", cs "html"]) := by
      unfold noType; rcases S.closest v [cs "text", cs "html"] with _ | x <;> krfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact one_bad S (co S (w := "-t") 8 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (type_bad S h1 h2 (some (cs "-t"))) hm
    · exact one_bad S (co S (w := "--type") 8 (by decide +kernel) (by krfl) [v] (cw S hv [] rfl)) rfl (rest := noPos) (by krfl) (type_bad S h1 h2 (some (cs "--type"))) hm

theorem table_help : ∀ o ∈ ["-h", "--help"], ∀ s, readArgs S calParser (some [cs o]) s = thenExit (S.printHelp calParser) 0 s := by
  intro o ho s
  have hc : ∀ (w : String), classify (S.world calParser) calParser [cs w] = .ok [topt w 0] →
      takesOf (plan (calParser (E := E)) false [topt w 0]).1.1 = ⟨act 0, [], some (cs w)⟩ :: noPos →
      readArgs S calParser (some [cs w]) s = thenExit (S.printHelp calParser) 0 s := by
    intro w h1 h2
    have ht := take_help (S := S) (P := calParser) (a := act 0) (sub := fun _ _ => Shell.world.no) (os := cs w) (r := {}) (v := .list []) (by krfl) (by krfl) (by rw [show (act (E := E) 0).opts = [cs "-h", cs "--help"] by krfl]; simp)
      (by krfl) (by intro e; cases e) (by krfl) (begin_ calParser s)
    have hx : (begin_ (calParser (E := E)) s).ext = s := rfl
    rw [hx] at ht
    have hr : ∃ st e, onToks S calParser [topt w 0] (begin_ calParser s) = (.error e, st) ∧ (∀ n m, e ≠ .arg n m) ∧ (thenExit (S.printHelp calParser) 0 s : Except _ (NS (CObj E)) × σ) = (.error e, st.ext) := by
      rw [onToks_takes _ h2, bind_run]; unfold foldX
      rw [bind_run, ht]
      unfold thenExit ext
      rcases S.printHelp calParser s with ⟨a | a, b⟩
      · exact ⟨_, _, rfl, (by intro n m h; cases h), rfl⟩
      · exact ⟨_, _, rfl, (by intro n m h; cases h), rfl⟩
    obtain ⟨st, e, h3, h4, h5⟩ := hr
    rw [parse_exc rfl rfl h1 h3 h4, h5]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact hc _ (by krfl) (by krfl)
  · exact hc _ (by krfl) (by krfl)

theorem tableLaw_proven : TableLaw := fun _ _ _ S =>
  ⟨(table_words S).1, (table_words S).2.1, (table_words S).2.2.1, (table_words S).2.2.2.1, (table_words S).2.2.2.2.1, (table_words S).2.2.2.2.2, (table_int S).1, (table_int S).2, table_text S,
    (table_type S).1, (table_type S).2, table_help S⟩
end
end PyLean.CoreLibs.CalStat.CalArgs
