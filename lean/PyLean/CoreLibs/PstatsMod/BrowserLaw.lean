import PyLean.CoreLibs.PstatsMod.LoadLaw

/-! Lib/pstats.py: the commands of `ProfileBrowser`: what goes to the stream, what is returned, and the browser afterwards. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.PstatsMod
open PyLean.Binary64
variable {ω : Type} (W : World ω)

/-- `m` writes these texts to the browser's stream, one after another up to the first that is refused, and returns `r`; the browser stays as it is. -/
def Tells (m : B ω) (s : Browser × ω) (texts : List Txt) (r : Option Int) : Prop := ∃ x v, Sent (W.write 0) texts s.2 x v ∧ m s = (outcome x (.ok r), (s.1, v))
/-- Each line with a line end after it -/
def lines (l : List String) : List Txt := l.flatMap fun t => [tx t, nl]
theorem tells_fun {m m' : B ω} {s l r} (h : Tells W m s l r) (h' : Tells W m' s l r) : m s = m' s := by
  obtain ⟨x, v, h1, h2⟩ := h
  obtain ⟨y, w, g1, g2⟩ := h'
  obtain ⟨rfl, rfl⟩ := sent_fun h1 g1
  rw [h2, g2]
theorem say_tells (l : List (List Txt)) (r : Option Int) (s : Browser × ω) (t : List Txt) (h : (l.flatMap fun a => piece a) = t) : Tells W (say W l r) s t r := by
  subst h
  obtain ⟨x, v, h⟩ := sent_total (W.write 0) (l.flatMap fun a => piece a) s.2
  refine ⟨x, v, h, ?_⟩
  unfold say
  rw [wrs_sent h]; cases x <;> rfl

/-! ### Fixed texts -/

def noneLoaded : List Txt := lines ["No statistics object is loaded."]
def argumentLines : List String := ["Arguments may be:", "* An integer maximum number of entries to print.", "* A decimal fractional number between 0 and 1, controlling",
  "  what fraction of selected entries to print.", "* A regular expression; only entries with function names", "  that match it are printed."]
/-- The texts of the commands that only print, and what they return -/
def helpText : String → List String
  | "help_add" => ["Add profile info from given file to current statistics object."]
  | "help_EOF" | "help_quit" => ["Leave the profile browser."]
  | "help_read" => ["Read in profile data from a specified file.", "Without argument, reload the current file."]
  | "help_reverse" => ["Reverse the sort order of the profiling report."]
  | "help_sort" => ["Sort profile data according to specified keys.", "(Typing `sort' without arguments lists valid keys.)"]
  | "help_strip" => ["Strip leading path information from filenames in the report."]
  | "help_help" => ["Show help for a given command."]
  | "generic_help" => argumentLines
  | "help_stats" => "Print statistics from the current stat object." :: argumentLines
  | "help_callees" => "Print callees statistics from the current stat object." :: argumentLines
  | "help_callers" => "Print callers statistics from the current stat object." :: argumentLines
  | _ => []
def helpNames : List String := ["help_add", "help_EOF", "help_quit", "help_read", "help_reverse", "help_sort", "help_strip", "help_help", "generic_help", "help_stats", "help_callees", "help_callers"]
/-- Which method -/
def method (W : World ω) : String → B ω
  | "generic_help" => genericHelp W | "help_stats" => helpReport W .stats | "help_callees" => helpReport W .callees | "help_callers" => helpReport W .callers
  | n => help W (n.drop 5).toString
def HelpLaw (f : ∀ {ω : Type}, World ω → String → B ω) : Prop := ∀ (ω : Type) (W : World ω) s, ∀ n ∈ helpNames, Tells W (f W n) s (lines (helpText n)) none
/-- `do_EOF` ends the line and returns 1, `do_quit` only returns 1; the argument is not looked at. -/
def EndLaw (eof : ∀ {ω : Type}, World ω → Txt → B ω) (quit : ∀ {ω : Type}, Txt → B ω) : Prop := ∀ (ω : Type) (W : World ω) line s, Tells W (eof W line) s [[], nl] (some 1) ∧ quit line s = (.ok (some 1), s)
theorem report_tells (r : Report) (s : Browser × ω) (t : String) (h : reportText r = t) :
    Tells W (helpReport W r) s (lines (t :: argumentLines)) none := by
  subst h
  obtain ⟨x, v, h1, h2⟩ := say_tells W [[tx (reportText r)]] none s _ rfl
  unfold helpReport; unfold Tells
  cases x with
  | some e => exact ⟨some e, v, sent_fail (m := lines argumentLines) h1, by dsimp only; rw [h2]; rfl⟩
  | none =>
    obtain ⟨y, u, h3, h4⟩ := say_tells W genericLines none (s.1, v) (lines argumentLines) rfl
    exact ⟨y, u, sent_append h1 h3, by dsimp only; rw [h2]; exact h4⟩
theorem help_law : HelpLaw @method := by
  intro ω W s n hn
  simp only [helpNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact say_tells W _ _ s _ (by decide +kernel)
  · exact say_tells W _ _ s _ (by decide +kernel)
  · exact say_tells W _ _ s _ (by decide +kernel)
  · exact say_tells W _ _ s _ (by decide +kernel)
  · exact say_tells W _ _ s _ (by decide +kernel)
  · exact say_tells W _ _ s _ (by decide +kernel)
  · exact say_tells W _ _ s _ (by decide +kernel)
  · exact say_tells W _ _ s _ (by decide +kernel)
  · exact say_tells W genericLines none s _ rfl
  · exact report_tells W .stats s _ rfl
  · exact report_tells W .callees s _ rfl
  · exact report_tells W .callers s _ rfl
theorem end_law : EndLaw @doEOF @doQuit := fun ω W line s => ⟨say_tells W [[[]]] (some 1) s _ rfl, rfl⟩

/-! ### generic -/

/-- Each word becomes an int if `int` takes it, else a float if `float` does and it is not above 1 or below 0 (a NaN is kept), else a text; for a float outside a line is written and it is left out. -/
inductive Argued : List Txt → List Sel → List Txt → Prop
  | nil : Argued [] [] []
  | int (t n l s m) : W.toInt t = some n → Argued l s m → Argued (t :: l) (.int false n :: s) m
  | frac (t x l s m) : W.toInt t = none → W.toFloat t = some x → F64.lt F64.one x = false → F64.lt x (F64.zero false) = false → Argued l s m → Argued (t :: l) (.float x :: s) m
  | out (t x l s m) : W.toInt t = none → W.toFloat t = some x → (F64.lt F64.one x = true ∨ F64.lt x (F64.zero false) = true) → Argued l s m → Argued (t :: l) s (tx "Fraction argument must be in [0, 1]" :: nl :: m)
  | text (t l s m) : W.toInt t = none → W.toFloat t = none → Argued l s m → Argued (t :: l) (.text t :: s) m
/-- `do_stats`, `do_callees`, `do_callers`: all lines about fractions first; then the report with the other arguments, and 0; or the line that no object is there. The exceptions of a report go out. -/
def GenericLaw (f : ∀ {ω : Type}, World ω → Outside → Report → Txt → B ω) : Prop := ∀ (ω : Type) (W : World ω) X fn line s, ∃ sel msgs, Argued W (W.split line) sel msgs ∧
  (s.1.stats = none → Tells W (f W X fn line) s (msgs ++ noneLoaded) (some 0)) ∧
  ∀ o, s.1.stats = some o → ∃ x v, Sent (W.write 0) msgs s.2 x v ∧ (∀ e, x = some e → f W X fn line s = (.error (.ext e), (s.1, v))) ∧
    (x = none → ∀ r o' u, (match fn with | .stats => printStats (W.write 0) X sel (o, v) | .callees => printCallees (W.write 0) X sel (o, v) | .callers => printCallers (W.write 0) X sel (o, v)) = (r, (o', u)) →
      f W X fn line s = (r.map (fun _ => some 0), ({ s.1 with stats := some o' }, u)))
theorem terms_argued (l : List Txt) : Argued W l (terms W l).1 ((terms W l).2.flatMap fun a => piece a) := by
  induction l with
  | nil => exact .nil
  | cons t l ih =>
    unfold terms; dsimp only
    rcases h : W.toInt t with _ | n <;> dsimp only
    · rcases h1 : W.toFloat t with _ | x <;> dsimp only
      · exact .text _ _ _ _ h h1 ih
      · split
        · rename_i h2; exact .out _ _ _ _ _ h h1 (by simpa [F64.gt] using h2) ih
        · rename_i h2; simp only [F64.gt, Bool.or_eq_true, not_or, Bool.not_eq_true] at h2; exact .frac _ _ _ _ _ h h1 h2.1 h2.2 ih
    · exact .int _ _ _ _ _ h ih
theorem argued_fun {l s m s' m'} (h : Argued W l s m) (h' : Argued W l s' m') : s = s' ∧ m = m' := by
  induction h generalizing s' m' with
  | nil => cases h'; exact ⟨rfl, rfl⟩
  | int t n l s m h _ ih => cases h' with
    | int _ _ _ _ _ g g' => rw [h] at g; cases g; obtain ⟨rfl, rfl⟩ := ih g'; exact ⟨rfl, rfl⟩
    | frac _ _ _ _ _ g => rw [h] at g; cases g
    | out _ _ _ _ _ g => rw [h] at g; cases g
    | text _ _ _ _ g => rw [h] at g; cases g
  | frac t x l s m h h1 h2 h3 _ ih => cases h' with
    | int _ _ _ _ _ g => rw [h] at g; cases g
    | frac _ _ _ _ _ g g1 g2 g3 g' => rw [h1] at g1; cases g1; obtain ⟨rfl, rfl⟩ := ih g'; exact ⟨rfl, rfl⟩
    | out _ _ _ _ _ g g1 g2 => rw [h1] at g1; cases g1; rw [h2, h3] at g2; simp at g2
    | text _ _ _ _ g g1 => rw [h1] at g1; cases g1
  | out t x l s m h h1 h2 _ ih => cases h' with
    | int _ _ _ _ _ g => rw [h] at g; cases g
    | frac _ _ _ _ _ g g1 g2 g3 => rw [h1] at g1; cases g1; rw [g2, g3] at h2; simp at h2
    | out _ _ _ _ _ g g1 g2 g' => obtain ⟨rfl, rfl⟩ := ih g'; exact ⟨rfl, rfl⟩
    | text _ _ _ _ g g1 => rw [h1] at g1; cases g1
  | text t l s m h h1 _ ih => cases h' with
    | int _ _ _ _ _ g => rw [h] at g; cases g
    | frac _ _ _ _ _ g g1 => rw [h1] at g1; cases g1
    | out _ _ _ _ _ g g1 => rw [h1] at g1; cases g1
    | text _ _ _ _ g g1 g' => obtain ⟨rfl, rfl⟩ := ih g'; exact ⟨rfl, rfl⟩
theorem generic_law : GenericLaw @generic := by
  intro ω W X fn line s
  refine ⟨_, _, terms_argued W _, fun h => ?_, fun o h => ?_⟩
  · obtain ⟨x, v, h1, h2⟩ := say_tells W (terms W (W.split line)).2 none s _ rfl
    unfold Tells generic
    cases x with
    | some e => exact ⟨some e, v, sent_fail (m := noneLoaded) h1, by dsimp only; rw [h2]; rfl⟩
    | none =>
      obtain ⟨y, u, h3, h4⟩ := say_tells W noObject (some 0) (s.1, v) noneLoaded rfl
      exact ⟨y, u, sent_append h1 h3, by dsimp only; rw [h2]; dsimp only [outcome]; rw [h]; exact h4⟩
  · obtain ⟨x, v, h1, h2⟩ := say_tells W (terms W (W.split line)).2 none s _ rfl
    refine ⟨x, v, h1, fun e he => ?_, fun he r o' u hr => ?_⟩
    · subst he; unfold generic; dsimp only; rw [h2]; rfl
    · subst he; unfold generic; dsimp only; rw [h2]; dsimp only [outcome]; rw [h]; dsimp only
      have : fn.run W X (terms W (W.split line)).1 (o, v) = (r, (o', u)) := by rw [← hr]; cases fn <;> rfl
      rw [this]; cases r <;> rfl

/-! ### add, read, the start -/

/-- `do_add`: the file goes through `add`; for an OSError (also one of the stream, or after some change) a line names the file and the error, and 0 is returned; any other exception goes out. -/
inductive AddCmd (line : Txt) (b : Browser) (w : ω) : R (Option Int) → Browser → ω → Prop
  | noObject (x v) : b.stats = none → Sent (W.write 0) noneLoaded w x v → AddCmd line b w (outcome x (.ok (some 0))) b v
  | added (o o' v) : b.stats = some o → AddWay W o [some (.arg (.file line))] w (.ok ()) o' v → AddCmd line b w (.ok (some 0)) { b with stats := some o' } v
  | failed (o o' e v x u) : b.stats = some o → AddWay W o [some (.arg (.file line))] w (.error e) o' v → W.isOS e = true →
      Sent (W.write 0) [tx "Failed to load statistics for " ++ line ++ tx ": " ++ W.str e, nl] v x u → AddCmd line b w (outcome x (.ok (some 0))) { b with stats := some o' } u
  | raised (o o' e v) : b.stats = some o → AddWay W o [some (.arg (.file line))] w (.error e) o' v → W.isOS e = false → AddCmd line b w (.error e) { b with stats := some o' } v
def AddCmdLaw (f : ∀ {ω : Type}, World ω → Txt → B ω) : Prop := ∀ (ω : Type) (W : World ω) line s, AddCmd W line s.1 s.2 (f W line s).1 (f W line s).2.1 (f W line s).2.2
theorem addCmd_law : AddCmdLaw @doAdd := by
  intro ω W line ⟨b, w⟩
  unfold doAdd; dsimp only
  rcases h : b.stats with _ | o <;> dsimp only
  · obtain ⟨x, v, h1, h2⟩ := say_tells W noObject (some 0) (b, w) noneLoaded rfl
    rw [h2]; exact .noObject _ _ h h1
  · have h1 := addLoop_way W [some (.arg (.file line))] o w
    unfold addItems
    rw [show [some (Item.arg (.file line))].reverse = [some (.arg (.file line))] from rfl]
    rcases h2 : addLoop' W o [some (.arg (.file line))] w with ⟨e | _, o', v⟩ <;> rw [h2] at h1 <;> dsimp only at h1 ⊢
    · rcases h3 : W.isOS e with _ | _
      · exact .raised _ _ _ _ h h1 h3
      · obtain ⟨x, u, h4, h5⟩ := say_tells W [[tx "Failed to load statistics for " ++ line ++ tx ": " ++ W.str e]] (some 0) ({ b with stats := some o' }, v) _ rfl
        rw [if_pos rfl, h5]; exact .failed _ _ _ _ _ _ h h1 h3 h4
    · exact .added _ _ _ h h1
theorem addCmd_eq {line b w r b' v} (h : AddCmd W line b w r b' v) : doAdd W line (b, w) = (r, (b', v)) := by
  unfold doAdd; dsimp only
  cases h with
  | noObject x _ h h1 =>
    rw [h]
    obtain ⟨y, u, g1, g2⟩ := say_tells W noObject (some 0) (b, w) noneLoaded rfl
    obtain ⟨rfl, rfl⟩ := sent_fun h1 g1; exact g2
  | added o o' _ h h1 => rw [h]; dsimp only; unfold addItems; rw [show [some (Item.arg (.file line))].reverse = [some (.arg (.file line))] from rfl, addLoop_way_eq W h1]
  | failed o o' e v x _ h h1 h2 h3 =>
    rw [h]; dsimp only; unfold addItems; rw [show [some (Item.arg (.file line))].reverse = [some (.arg (.file line))] from rfl, addLoop_way_eq W h1]; dsimp only; rw [if_pos h2]
    obtain ⟨y, u, g1, g2⟩ := say_tells W [[tx "Failed to load statistics for " ++ line ++ tx ": " ++ W.str e]] (some 0) ({ b with stats := some o' }, v) _ rfl
    obtain ⟨rfl, rfl⟩ := sent_fun h3 g1; exact g2
  | raised o o' e _ h h1 h2 => rw [h]; dsimp only; unfold addItems; rw [show [some (Item.arg (.file line))].reverse = [some (.arg (.file line))] from rfl, addLoop_way_eq W h1]; dsimp only; rw [if_neg (by simp [h2])]

/-- What a file gives: an object of `stats_factory`, or an exception of reading or of the factory -/
inductive Fetched (line : Txt) (w : ω) : R Obj → ω → Prop
  | noRead (e v) : With W line false W.load w (.error e) v → Fetched line w (.error e) v
  | read (raw v r u) : With W line false W.load w (.ok raw) v → FactoryWay W raw v r u → Fetched line w r u
/-- `do_read(line)` with a name: the new object, whose only file is the name with its time, and the prompt are set together; None is returned after a line about an exception, and the browser is as before. The line for an OSError is its second argument; one without it is an IndexError. What is no `Exception` goes out. -/
inductive ReadWay (line : Txt) (b : Browser) (w : ω) : R (Option Int) → Browser → ω → Prop
  | read (o v d u) : Fetched W line w (.ok o) v → W.stamp line v = (d, u) → ReadWay line b w (.ok (some 0)) ⟨line ++ tx "% ", some { o with files := [named d line] }⟩ u
  | os (e v t x u) : Fetched W line w (.error e) v → W.isOS e = true → W.arg1 e = some t → Sent (W.write 0) [t, nl] v x u → ReadWay line b w (outcome x (.ok none)) b u
  | osBare (e v) : Fetched W line w (.error e) v → W.isOS e = true → W.arg1 e = none → ReadWay line b w (.error (.indexError (tx "tuple index out of range"))) b v
  | exc (e v x u) : Fetched W line w (.error e) v → W.isOS e = false → W.isExc e = true → Sent (W.write 0) [W.cls e ++ tx ":", sp, W.str e, nl] v x u → ReadWay line b w (outcome x (.ok none)) b u
  | base (e v) : Fetched W line w (.error e) v → W.isOS e = false → W.isExc e = false → ReadWay line b w (.error e) b v
def fetch (line : Txt) (w : ω) : R Obj × ω := match withFile W line false W.load w with
  | (.error e, w) => (.error e, w)
  | (.ok raw, w) => factory W raw w
theorem fetch_law (line w) : Fetched W line w (fetch W line w).1 (fetch W line w).2 := by
  have h := with_law W line false W.load w
  unfold fetch
  rcases h1 : withFile W line false W.load w with ⟨e | raw, v⟩ <;> rw [h1] at h <;> dsimp only at h ⊢
  · exact .noRead _ _ h
  · exact .read _ _ _ _ h (factory_law W raw v)
theorem fetch_eq {line w r v} (h : Fetched W line w r v) : fetch W line w = (r, v) := by
  unfold fetch
  cases h with
  | noRead e _ h => rw [with_eq W h]
  | read raw v _ _ h h1 => rw [with_eq W h]; exact factory_eq W h1
theorem readFile_def (line : Txt) (s : Browser × ω) : readFile W line s = match fetch W line s.2 with
  | (.ok o, w) =>
    let d := W.stamp line w
    let arg := match d.1 with | some t => t ++ tx "    " ++ line | none => line
    (.ok (some 0), ({ prompt := line ++ tx "% ", stats := some { o with files := [arg] } }, d.2))
  | (.error e, w) =>
    if W.isOS e then match W.arg1 e with
      | some t => say W [[t]] none (s.1, w)
      | none => (.error (.indexError (tx "tuple index out of range")), (s.1, w))
    else if W.isExc e then say W [[W.cls e ++ tx ":", W.str e]] none (s.1, w)
    else (.error e, (s.1, w)) := rfl
theorem readFile_law (line b) (w : ω) : ReadWay W line b w (readFile W line (b, w)).1 (readFile W line (b, w)).2.1 (readFile W line (b, w)).2.2 := by
  have h := fetch_law W line w
  rw [readFile_def]
  rcases h1 : fetch W line w with ⟨e | o, v⟩ <;> rw [h1] at h <;> dsimp only at h ⊢
  · rcases h2 : W.isOS e with _ | _
    · rw [if_neg (by simp)]
      rcases h3 : W.isExc e with _ | _
      · exact .base _ _ h h2 h3
      · obtain ⟨x, u, h4, h5⟩ := say_tells W [[W.cls e ++ tx ":", W.str e]] none (b, v) [W.cls e ++ tx ":", sp, W.str e, nl] rfl
        rw [if_pos rfl, h5]; exact .exc _ _ _ _ h h2 h3 h4
    · rw [if_pos rfl]
      rcases h3 : W.arg1 e with _ | t <;> dsimp only
      · exact .osBare _ _ h h2 h3
      · obtain ⟨x, u, h4, h5⟩ := say_tells W [[t]] none (b, v) [t, nl] rfl
        rw [h5]; exact .os _ _ _ _ _ h h2 h3 h4
  · exact .read _ _ _ _ h rfl
theorem readFile_eq {line b w r b' v} (h : ReadWay W line b w r b' v) : readFile W line (b, w) = (r, (b', v)) := by
  rw [readFile_def]
  cases h with
  | read o v d _ h h1 => rw [fetch_eq W h]; dsimp only; rw [h1]; rfl
  | os e v t x _ h h1 h2 h3 =>
    rw [fetch_eq W h]; dsimp only; rw [if_pos h1, h2]; dsimp only
    obtain ⟨y, u, g1, g2⟩ := say_tells W [[t]] none (b, v) [t, nl] rfl
    obtain ⟨rfl, rfl⟩ := sent_fun h3 g1; exact g2
  | osBare e _ h h1 h2 => rw [fetch_eq W h]; dsimp only; rw [if_pos h1, h2]
  | exc e v x _ h h1 h2 h3 =>
    rw [fetch_eq W h]; dsimp only; rw [if_neg (by simp [h1]), if_pos h2]
    obtain ⟨y, u, g1, g2⟩ := say_tells W [[W.cls e ++ tx ":", W.str e]] none (b, v) [W.cls e ++ tx ":", sp, W.str e, nl] rfl
    obtain ⟨rfl, rfl⟩ := sent_fun h3 g1; exact g2
  | base e _ h h1 h2 => rw [fetch_eq W h]; dsimp only; rw [if_neg (by simp [h1]), if_neg (by simp [h2])]
/-- `do_read`: without a name the one that the prompt has before its last two characters is read again, and 0 is returned also if that fails; a prompt of two characters or fewer has none. -/
inductive ReadCmd (line : Txt) (b : Browser) (w : ω) : R (Option Int) → Browser → ω → Prop
  | named (r b' v) : line ≠ [] → ReadWay W line b w r b' v → ReadCmd line b w r b' v
  | again (p c d r b' v) : line = [] → b.prompt = p ++ [c, d] → p ≠ [] → ReadWay W p b w r b' v → ReadCmd line b w (r.map fun _ => some 0) b' v
  | nothing (x v) : line = [] → b.prompt.length ≤ 2 → Sent (W.write 0) (lines ["No statistics object is current -- cannot reload."]) w x v → ReadCmd line b w (outcome x (.ok (some 0))) b v
def ReadCmdLaw (f : ∀ {ω : Type}, World ω → Txt → B ω) : Prop := ∀ (ω : Type) (W : World ω) line s, ReadCmd W line s.1 s.2 (f W line s).1 (f W line s).2.1 (f W line s).2.2
theorem readCmd_law : ReadCmdLaw @doRead := by
  intro ω W line ⟨b, w⟩
  unfold doRead
  by_cases h : line = []
  · rw [if_neg (by simp [h])]
    split
    · rename_i hp
      dsimp only at hp
      have h1 := readFile_law W (b.prompt.take (b.prompt.length - 2)) b w
      have hs : ∃ c d, b.prompt = b.prompt.take (b.prompt.length - 2) ++ [c, d] := by
        have hl : (b.prompt.drop (b.prompt.length - 2)).length = 2 := by rw [List.length_drop]; omega
        rcases hd : b.prompt.drop (b.prompt.length - 2) with _ | ⟨c, _ | ⟨d, _ | _⟩⟩ <;> rw [hd] at hl <;> simp at hl
        exact ⟨c, d, by rw [← hd, List.take_append_drop]⟩
      obtain ⟨c, d, hs⟩ := hs
      have hn : b.prompt.take (b.prompt.length - 2) ≠ [] := by
        intro e; have := congrArg List.length e; rw [List.length_take] at this; simp at this; omega
      have key := ReadCmd.again (W := W) (line := line) _ c d _ _ _ h hs hn h1
      dsimp only
      rcases hr : readFile W (b.prompt.take (b.prompt.length - 2)) (b, w) with ⟨e | n, b', v⟩ <;> rw [hr] at key <;> exact key
    · rename_i hp
      obtain ⟨x, u, h4, h5⟩ := say_tells W [[tx "No statistics object is current -- cannot reload."]] (some 0) (b, w) (lines ["No statistics object is current -- cannot reload."]) rfl
      rw [h5]; exact .nothing _ _ h (by simpa using hp) h4
  · rw [if_pos h]; exact .named _ _ _ h (readFile_law W line b w)
theorem readCmd_eq {line b w r b' v} (h : ReadCmd W line b w r b' v) : doRead W line (b, w) = (r, (b', v)) := by
  unfold doRead
  cases h with
  | named _ _ _ h h1 => rw [if_pos h]; exact readFile_eq W h1
  | again p c d r _ _ h h1 h2 h3 =>
    have hp := List.length_pos_iff.2 h2
    rw [if_neg (by simp [h]), if_pos (by dsimp only; rw [h1]; simp; omega)]
    dsimp only
    rw [h1, show (p ++ [c, d]).take ((p ++ [c, d]).length - 2) = p by simp, readFile_eq W h3]
    cases r <;> rfl
  | nothing x _ h h1 h2 =>
    rw [if_neg (by simp [h]), if_neg (by simpa using h1)]
    obtain ⟨y, u, g1, g2⟩ := say_tells W [[tx "No statistics object is current -- cannot reload."]] (some 0) (b, w) (lines ["No statistics object is current -- cannot reload."]) rfl
    obtain ⟨rfl, rfl⟩ := sent_fun h2 g1; exact g2
/-- `ProfileBrowser(profile)`: the prompt `% ` and no object; then `do_read`, if a profile is given. -/
inductive StartWay (w : ω) : Option Txt → R Browser → ω → Prop
  | plain : StartWay w none (.ok ⟨tx "% ", none⟩) w
  | read (p r b v) : ReadCmd W p ⟨tx "% ", none⟩ w r b v → StartWay w (some p) (r.map fun _ => b) v
def StartLaw (f : ∀ {ω : Type}, World ω → Option Txt → ω → R Browser × ω) : Prop := ∀ (ω : Type) (W : World ω) p w, StartWay W w p (f W p w).1 (f W p w).2
theorem start_law : StartLaw @newBrowser := by
  intro ω W p w
  cases p with
  | none => exact .plain
  | some p =>
    have h := StartWay.read p _ _ _ (readCmd_law ω W p (⟨tx "% ", none⟩, w))
    unfold newBrowser; dsimp only
    rcases hr : doRead W p ({}, w) with ⟨e | n, b, v⟩ <;> rw [show doRead W p (⟨tx "% ", none⟩, w) = _ from hr] at h <;> exact h
theorem start_eq {w p r v} (h : StartWay W w p r v) : newBrowser W p w = (r, v) := by
  cases h with
  | plain => rfl
  | read p r b _ h => unfold newBrowser; dsimp only; rw [show doRead W p ({}, w) = _ from readCmd_eq W h]; cases r <;> rfl

/-! ### reverse, strip, sort -/

def ReverseCmdLaw (f : ∀ {ω : Type}, World ω → Txt → B ω) : Prop := ∀ (ω : Type) (W : World ω) line s, (s.1.stats = none → Tells W (f W line) s noneLoaded (some 0)) ∧
  ∀ o, s.1.stats = some o → f W line s = (.ok (some 0), ({ s.1 with stats := some (reverseOrder o) }, s.2))
/-- `do_strip` returns None in both cases; an exception of `strip_dirs` goes out. -/
def StripCmdLaw (f : ∀ {ω : Type}, World ω → Txt → B ω) : Prop := ∀ (ω : Type) (W : World ω) line s, (s.1.stats = none → Tells W (f W line) s noneLoaded none) ∧
  ∀ o o' r, s.1.stats = some o → stripDirs o = (o', r) → f W line s = (r.map (fun _ => none), ({ s.1 with stats := some o' }, s.2))
def sortLines : List String := ["Valid sort keys (unique prefixes are accepted):", "calls -- call count", "ncalls -- call count", "cumtime -- cumulative time", "cumulative -- cumulative time", "filename -- file name",
  "line -- line number", "module -- file name", "name -- function name", "nfl -- name/file/line", "pcalls -- primitive call count", "stdname -- standard name", "time -- internal time", "tottime -- internal time"]
/-- `do_sort`: without an object None and a line. Else the table of words is made; if the line is not empty and all its words are in it, they go to `sort_stats`, which can only fail for a function whose line has more than 4300 digits (a line of blanks has no words, so it asks for no order); if not, the words of the class are listed. -/
def SortCmdLaw (f : ∀ {ω : Type}, World ω → Txt → B ω) : Prop := ∀ (ω : Type) (W : World ω) line s, (s.1.stats = none → Tells W (f W line) s noneLoaded none) ∧
  ∀ o, s.1.stats = some o →
    ((line ≠ [] ∧ ∀ t ∈ W.split line, t ∈ (sortArgDefs sortDefault o).sortArg.keys) → ∃ o' r, sortStats sortDefault o ((W.split line).map .text) = (o', r) ∧ (r = .ok () ∨ r = .error tooLong) ∧
      f W line s = (r.map (fun _ => some 0), ({ s.1 with stats := some (if W.split line = [] then { o' with sortArg := (sortArgDefs sortDefault o).sortArg } else o') }, s.2))) ∧
    (¬(line ≠ [] ∧ ∀ t ∈ W.split line, t ∈ (sortArgDefs sortDefault o).sortArg.keys) →
      ∃ x v, Sent (W.write 0) (lines sortLines) s.2 x v ∧ f W line s = (outcome x (.ok (some 0)), ({ s.1 with stats := some (sortArgDefs sortDefault o) }, v)))
/-- The words of the class that begin with the text, in the order of the table -/
def CompleteLaw (f : Txt → List Txt) : Prop := ∀ t, (f t).Sublist (sortDefault.map (·.1)) ∧ ∀ a, a ∈ f t ↔ (∃ b, a = t ++ b) ∧ a ∈ sortDefault.map (·.1)
def PostLaw (f : ∀ {α : Type}, (α → Bool) → α → Txt → Option α) : Prop := ∀ (α : Type) (truth : α → Bool) stop line, (truth stop = true → f truth stop line = some stop) ∧ (truth stop = false → f truth stop line = none)
theorem reverseCmd_law : ReverseCmdLaw @doReverse := fun ω W line s =>
  ⟨fun h => by unfold Tells doReverse; dsimp only; rw [h]; exact say_tells W noObject (some 0) s noneLoaded rfl, fun o h => by unfold doReverse; dsimp only; rw [h]⟩
theorem stripCmd_law : StripCmdLaw @doStrip := fun ω W line s =>
  ⟨fun h => by unfold Tells doStrip; dsimp only; rw [h]; exact say_tells W noObject none s noneLoaded rfl, fun o o' r h h1 => by unfold doStrip; dsimp only; rw [h]; dsimp only; rw [h1]; cases r <;> rfl⟩
theorem defs_again (o : Obj) : sortArgDefs sortDefault (sortArgDefs sortDefault o) = sortArgDefs sortDefault o := by
  refine (sortDefs_law _).1 ?_
  by_cases h : o.sortArg = []
  · obtain ⟨d, h1, h2, _⟩ := (sortDefs_law o).2 h; rw [h1]; exact h2
  · rw [(sortDefs_law o).1 h]; exact h
theorem loop_all {defs : Dict Txt SortDef} (l : List Txt) (h : ∀ t ∈ l, t ∈ defs.keys) (sel ty conn) : ∃ r, fieldLoop defs (l.map .text) sel ty conn = (r, .ok ()) := by
  induction l generalizing sel ty conn with
  | nil => exact ⟨_, rfl⟩
  | cons t l ih =>
    obtain ⟨⟨s, d⟩, h1⟩ := get_of_mem (h t (by simp))
    simp only [List.map_cons, fieldLoop, h1]
    exact ih (fun a ha => h a (by simp [ha])) _ _ _
theorem sort_texts (o : Obj) (l : List Txt) (hl : l ≠ []) : sortStats sortDefault o (l.map .text) = run o (l.map .text) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => exact run_words (.inr ⟨by simp, by simp [Field.ty], rfl⟩)
theorem sortCmd_law : SortCmdLaw @doSort := by
  intro ω W line s
  refine ⟨fun h => by unfold Tells doSort; dsimp only; rw [h]; exact say_tells W noObject none s noneLoaded rfl, fun o h => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · unfold doSort; dsimp only; rw [h]; dsimp only
    rw [if_pos ⟨hv.1, by simpa using hv.2⟩]
    by_cases hl : W.split line = []
    · rw [hl]; exact ⟨{ o with fcnList := .zero }, .ok (), rfl, .inl rfl, by rw [if_pos rfl]; simp only [List.map_nil, sortStats]; rw [defs_stats o]; rfl⟩
    · rw [sort_texts _ _ hl, sort_texts _ _ hl]
      have he : PstatsMod.run (sortArgDefs sortDefault o) ((W.split line).map .text) = PstatsMod.run o ((W.split line).map .text) := by unfold PstatsMod.run; rw [defs_again]
      obtain ⟨r, hr⟩ := loop_all (W.split line) hv.2 [] [] []
      have : ∃ o' r, PstatsMod.run o ((W.split line).map .text) = (o', r) ∧ (r = .ok () ∨ r = .error tooLong) := by
        unfold PstatsMod.run; dsimp only; rw [hr]; dsimp only
        by_cases hn : ∃ p ∈ (sortArgDefs sortDefault o).stats, Long p.1.line
        · rw [nameAll_long hn]; exact ⟨_, _, rfl, .inr rfl⟩
        · rw [nameAll_ok (fun p hp h => hn ⟨p, hp, h⟩)]; exact ⟨_, _, rfl, .inl rfl⟩
      obtain ⟨o', r, ho, h'⟩ := this
      exact ⟨o', r, ho, h', by rw [he, ho]; rcases h' with rfl | rfl <;> simp [hl, Except.map]⟩
  · obtain ⟨x, v, h1, h2⟩ := say_tells W ([tx "Valid sort keys (unique prefixes are accepted):"] :: sortDefault.map fun p => [p.1 ++ tx " -- " ++ p.2.2]) (some 0) ({ s.1 with stats := some (sortArgDefs sortDefault o) }, s.2) (lines sortLines) (by decide +kernel)
    refine ⟨x, v, h1, ?_⟩
    unfold doSort; dsimp only; rw [h]; dsimp only
    rw [if_neg (by simpa using hv)]; exact h2
theorem complete_law : CompleteLaw completeSort := by
  intro t
  refine ⟨List.filter_sublist, fun a => ?_⟩
  unfold completeSort
  rw [List.mem_filter, List.isPrefixOf_iff_prefix, and_comm]
  exact and_congr ⟨fun ⟨b, h⟩ => ⟨b, h.symm⟩, fun ⟨b, h⟩ => ⟨b, h.symm⟩⟩ Iff.rfl
theorem post_law : PostLaw @postcmd := fun α truth stop line => ⟨fun h => by simp [postcmd, h], fun h => by simp [postcmd, h]⟩
end PyLean.CoreLibs.PstatsMod
