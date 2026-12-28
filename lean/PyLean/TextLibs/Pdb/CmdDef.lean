import PyLean.TextLibs.Pdb.CmdLaw

/-! The laws of commands and of the lines given to it, and two properties that do not hold -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W BP Num num numE bnd dget dset ddel canonic getByNumber strip)

/-! ### handle_command_def -/
/-- What the line stands for: '?' at its head is 'help '. An empty line and one with '!' at its head stand for nothing. -/
inductive Stands (l : T) : T → Prop
  | help {r} : strip l = cs "?" ++ r → Stands l (cs "help " ++ r)
  | line {c r} : strip l = c :: r → c ≠ 63 → c ≠ 33 → Stands l (c :: r)
/-- `handle_command_def`: with the first word w of the line, of the characters in identchars, and what is behind it, r. True ends the list. -/
def DefLaw (p : Env → T → C Bool) : Prop := ∀ env l s,
  (strip l = [] ∨ (∃ r, strip l = cs "!" ++ r) → p env l s = (.ok false, s)) ∧
  ∀ t w r, Stands l t → t = w ++ r → (∀ c ∈ w, c ∈ identchars) → (∀ c, r.head? = some c → c ∉ identchars) →
    (w = [] → p env l s = (.ok false, s)) ∧
    (w = cs "end" → p env l s = (.ok true, s)) ∧
    (w = cs "EOF" → p env l s = (.ok true, say [] s)) ∧
    (w ≠ [] → w ≠ cs "end" → w ≠ cs "EOF" →
      (s.bnum = none ∨ (∃ b, s.bnum = some b ∧ dget b s.cmds = none) → p env l s = (.error ⟨"KeyError", []⟩, s)) ∧
      ∀ b old, s.bnum = some b → dget b s.cmds = some old →
        let with_ (x : T) : P := { s with cmds := dset b (old ++ [x]) s.cmds }
        (w = cs "silent" → p env l s = (.ok false, with_ (cs "_pdbcmd_silence_frame_status"))) ∧
        (w ≠ cs "silent" → ∀ name, (env.method (cs "do_" ++ w) = some name ∨ (env.method (cs "do_" ++ w) = none ∧ name = cs "default")) →
          p env l s = (.ok (decide (name ∈ [cs "do_continue", cs "do_step", cs "do_next", cs "do_return", cs "do_until", cs "do_quit", cs "do_jump"])),
            with_ (if strip r = [] then w else w ++ cs " " ++ strip r))))
theorem bang : cs "!" = [33] := by decide +kernel
theorem quest : cs "?" = [63] := by decide +kernel
theorem parse_none {l : T} (h : strip l = [] ∨ ∃ r, strip l = cs "!" ++ r) : parseline l = none := by
  unfold parseline
  rcases h with h | ⟨r, h⟩
  · rw [h]
  · rw [h, bang]; rfl
theorem parse_some {l t w r : T} (h : Stands l t) (h1 : t = w ++ r) (h2 : ∀ c ∈ w, c ∈ identchars) (h3 : ∀ c, r.head? = some c → c ∉ identchars) : parseline l = some (w, strip r) := by
  have k := takeWhile_stop (p := (identchars.contains ·)) (w := w) (r := r) (fun c hc => by simpa using h2 c hc) (fun c hc => by simpa using h3 c hc)
  unfold parseline
  cases h with
  | @help q h =>
    rw [h, quest]
    show some ((cs "help " ++ q).takeWhile (identchars.contains ·), strip ((cs "help " ++ q).dropWhile (identchars.contains ·))) = _
    rw [h1, k.1, k.2]
  | @line c q h a b => rw [h]; simp only [if_neg a, if_neg b]; rw [h1, k.1, k.2]
theorem stands_or (l : T) : (strip l = [] ∨ ∃ r, strip l = cs "!" ++ r) ∨ ∃ t, Stands l t := by
  cases h : strip l with
  | nil => exact .inl (.inl rfl)
  | cons c r =>
    by_cases h1 : c = 63
    · exact .inr ⟨_, .help (r := r) (by rw [h, h1, quest]; rfl)⟩
    · by_cases h2 : c = 33
      · exact .inl (.inr ⟨r, by rw [h2, bang]; rfl⟩)
      · exact .inr ⟨_, .line h h1 h2⟩
theorem def_none {env : Env} {l : T} {s : P} (h : parseline l = none) : defLine env l s = (.ok false, s) := by unfold defLine; rw [h]; rfl
theorem def_some {env : Env} {l w a : T} {s : P} (h : parseline l = some (w, a)) : defLine env l s =
    if w = [] then (.ok false, s) else if w = cs "end" then (.ok true, s) else if w = cs "EOF" then (.ok true, say [] s) else
    match s.bnum.bind fun b => (dget b s.cmds).map fun l => (b, l) with
    | none => (.error ⟨"KeyError", []⟩, s)
    | some (b, l) => if w = cs "silent" then (.ok false, { s with cmds := dset b (l ++ [cs "_pdbcmd_silence_frame_status"]) s.cmds }) else
      (.ok (decide (((env.method (cs "do_" ++ w)).getD (cs "default")) ∈ resuming)), { s with cmds := dset b (l ++ [if a = [] then w else w ++ cs " " ++ a]) s.cmds }) := by
  unfold defLine
  rw [h]
  cases w with
  | nil => rfl
  | cons c w =>
    simp only [if_neg (List.cons_ne_nil c w)]
    by_cases h1 : c :: w = cs "end"
    · rw [if_pos h1, if_pos h1]; rfl
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : c :: w = cs "EOF"
      · rw [if_pos h2, if_pos h2]; rfl
      · rw [if_neg h2, if_neg h2]
        simp only [bind_eq, get_eq]
        cases s.bnum.bind fun b => (dget b s.cmds).map fun l => (b, l) with
        | none => rfl
        | some x =>
          simp only
          by_cases h3 : c :: w = cs "silent"
          · rw [if_pos h3, if_pos h3]; rfl
          · rw [if_neg h3, if_neg h3]
            by_cases h4 : a = []
            · simp only [h4, ne_eq, not_true_eq_false, if_false, if_true]; rfl
            · simp only [h4, ne_eq, not_false_eq_true, if_false, if_true]; rfl
theorem def_proven : DefLaw defLine := fun env l s => by
  refine ⟨fun h => def_none (parse_none h), fun t w r h h1 h2 h3 => ?_⟩
  have e := def_some (env := env) (s := s) (parse_some h h1 h2 h3)
  rw [e]
  refine ⟨fun h => by rw [if_pos h], fun h => ?_, fun h => ?_, fun a b c => ⟨fun h => ?_, fun k old h4 h5 => ⟨fun h => ?_, fun h name hn => ?_⟩⟩⟩
  · rw [h, if_neg (by decide +kernel), if_pos rfl]
  · rw [h, if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos rfl]
  all_goals rw [if_neg a, if_neg b, if_neg c]
  · rcases h with h | ⟨k, h, h'⟩
    · rw [h]; rfl
    · rw [h]; simp only [Option.bind_some, h', Option.map_none]
  · rw [h4]; simp only [Option.bind_some, h5, Option.map_some, if_pos h]
  · rw [h4]; simp only [Option.bind_some, h5, Option.map_some, if_neg h]
    have : (env.method (cs "do_" ++ w)).getD (cs "default") = name := by rcases hn with hn | ⟨hn, hd⟩ <;> rw [hn] <;> first | rfl | exact hd.symm
    rw [this]; rfl
theorem def_only {p : Env → T → C Bool} (L : DefLaw p) : p = defLine := by
  funext env l s
  have a := L env l s; have b := def_proven env l s
  rcases stands_or l with h | ⟨t, h⟩
  · rw [a.1 h, b.1 h]
  · have e : t = t.takeWhile (identchars.contains ·) ++ t.dropWhile (identchars.contains ·) := List.takeWhile_append_dropWhile.symm
    have a := a.2 t _ _ h e (fun c hc => by simpa using mem_takeWhile hc) (fun c hc => by simpa using head_dropWhile hc)
    have b := b.2 t _ _ h e (fun c hc => by simpa using mem_takeWhile hc) (fun c hc => by simpa using head_dropWhile hc)
    revert a b
    generalize t.takeWhile (identchars.contains ·) = w
    generalize t.dropWhile (identchars.contains ·) = r
    intro a b
    by_cases h0 : w = []
    · rw [a.1 h0, b.1 h0]
    · by_cases h1 : w = cs "end"
      · rw [a.2.1 h1, b.2.1 h1]
      · by_cases h2 : w = cs "EOF"
        · rw [a.2.2.1 h2, b.2.2.1 h2]
        · have a := a.2.2.2 h0 h1 h2; have b := b.2.2.2 h0 h1 h2
          cases h3 : s.bnum with
          | none => rw [a.1 (.inl h3), b.1 (.inl h3)]
          | some k => cases h4 : dget k s.cmds with
            | none => rw [a.1 (.inr ⟨k, h3, h4⟩), b.1 (.inr ⟨k, h3, h4⟩)]
            | some old =>
              have a := a.2 k old h3 h4; have b := b.2 k old h3 h4
              by_cases h5 : w = cs "silent"
              · rw [a.1 h5, b.1 h5]
              · cases h6 : env.method (cs "do_" ++ w) with
                | none => rw [a.2 h5 _ (.inr ⟨h6, rfl⟩), b.2 h5 _ (.inr ⟨h6, rfl⟩)]
                | some n => rw [a.2 h5 _ (.inl h6), b.2 h5 _ (.inl h6)]

/-! ### do_commands -/
/-- The last breakpoint that was not deleted -/
def LastBp (s : P) (i : Nat) : Prop := ∃ as bs, s.w.bynum = as ++ some i :: bs ∧ ∀ b ∈ bs, b = none
/-- do_commands once the number k is known. The commands are set to an empty list and read by `loop`, which is self.cmdloop(); then the flag and the prompt are as they have to be, whatever ended the loop. A KeyboardInterrupt gives the old commands back, and drops the entry when there were none or an empty list; when the loop has taken the entry out already, that is a KeyError, and nothing is written. -/
def Reads (loop : C Unit) (k : Int) (s : P) (x : Res) : Prop :=
  (∀ m, getByNumber (.int k) s.w = .error m → x = (.ok (), complain (cs "cannot set commands: " ++ m) s)) ∧
  ∀ b, getByNumber (.int k) s.w = .ok b → ∀ r s', loop { s with bnum := some k, cmds := dset k [] s.cmds, prompt := cs "(com) ", defining := true } = (r, s') →
    let back (s' : P) : P := { s' with defining := false, prompt := s.prompt }
    (r = .ok () → x = (.ok (), back s')) ∧
    ∀ e, r = .error e → (e.cls ≠ "KeyboardInterrupt" → x = (.error e, back s')) ∧
      (e.cls = "KeyboardInterrupt" →
        let told (s : P) := complain (cs "command definition aborted, old commands restored") s
        (∀ old, dget k s.cmds = some old → old ≠ [] → x = (.ok (), back (told { s' with cmds := dset k old s'.cmds }))) ∧
        (dget k s.cmds = none ∨ dget k s.cmds = some [] →
          (dget k s'.cmds ≠ none → x = (.ok (), back (told { s' with cmds := ddel k s'.cmds }))) ∧
          (dget k s'.cmds = none → x = (.error ⟨"KeyError", []⟩, back s'))))
def CommandsLaw (p : Env → C Unit → T → C Unit) : Prop := ∀ env loop arg s,
  (arg = [] → ((∀ b ∈ s.w.bynum, b = none) → p env loop arg s = (.ok (), complain (cs "cannot set commands: no existing breakpoint") s)) ∧
    ∀ i, LastBp s i → Reads loop (s.w.bp i).number s (p env loop arg s)) ∧
  (arg ≠ [] → (int arg = none → p env loop arg s = invalidArg env (cs "do_commands") arg s) ∧ ∀ k, int arg = some k → Reads loop k s (p env loop arg s))
theorem reads_only {loop k s x y} (h : Reads loop k s x) (h' : Reads loop k s y) : x = y := by
  cases hg : getByNumber (.int k) s.w with
  | error m => rw [h.1 m hg, h'.1 m hg]
  | ok b =>
    rcases hl : loop { s with bnum := some k, cmds := dset k [] s.cmds, prompt := cs "(com) ", defining := true } with ⟨r, s'⟩
    have h := h.2 b hg r s' hl; have h' := h'.2 b hg r s' hl
    cases r with
    | ok u => rw [h.1 rfl, h'.1 rfl]
    | error e =>
      have h := h.2 e rfl; have h' := h'.2 e rfl
      by_cases hk : e.cls = "KeyboardInterrupt"
      · have h := h.2 hk; have h' := h'.2 hk
        have key : dget k s.cmds = none ∨ dget k s.cmds = some [] → x = y := fun hd => by
          by_cases hn : dget k s'.cmds = none
          · rw [(h.2 hd).2 hn, (h'.2 hd).2 hn]
          · rw [(h.2 hd).1 hn, (h'.2 hd).1 hn]
        match hd : dget k s.cmds with
        | none => exact key (.inl hd)
        | some [] => exact key (.inr hd)
        | some (a :: b) => rw [h.1 _ hd (by simp), h'.1 _ hd (by simp)]
      · rw [h.1 hk, h'.1 hk]
/-- The part of doCommands behind the number (:1504-1532) -/
def readIn (loop : C Unit) (bnum : Int) : C Unit := do
    match getByNumber (.int bnum) (← get).w with
    | .error m => error (cs "cannot set commands: " ++ m)
    | .ok _ =>
      let old := dget bnum (← get).cmds
      let back := (← get).prompt
      modify fun p => { p with bnum := some bnum, cmds := dset bnum [] p.cmds, prompt := cs "(com) ", defining := true }
      fun p => match (match loop p with
        | (.error e, p) => if e.cls = "KeyboardInterrupt" then
            restoreCmds old bnum p
          else (.error e, p)
        | r => r) with
        | (r, p) => (r, { p with defining := false, prompt := back })
theorem reads_model (loop : C Unit) (k : Int) (s : P) : Reads loop k s (readIn loop k s) := by
  refine ⟨fun m h => by simp only [readIn, bind_eq, get_eq, h, error_eq], fun b h r s' hl => ?_⟩
  simp only [readIn, bind_eq, get_eq, h, modify_eq, hl]
  refine ⟨fun h => by rw [h], fun e h => ⟨fun hk => ?_, fun hk => ⟨fun old ho hn => ?_, fun ho => ?_⟩⟩⟩
  · rw [h]; simp only [if_neg hk]
  · rw [h]; simp only [if_pos hk, ho]
    cases old with
    | nil => exact absurd rfl hn
    | cons a b => simp only [restoreCmds, error_eq]
  · rw [h]
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · obtain ⟨l, hl⟩ : ∃ l, dget k s'.cmds = some l := by
        cases hd : dget k s'.cmds with | none => exact absurd hd hn | some l => exact ⟨l, rfl⟩
      rcases ho with ho | ho <;> simp only [if_pos hk, restoreCmds, ho, hl, error_eq]
    · rcases ho with ho | ho <;> simp only [if_pos hk, restoreCmds, ho, hn]
theorem commands_arg {env : Env} {loop : C Unit} {arg : T} {s : P} (h : arg ≠ []) : doCommands env loop arg s = match int arg with
    | some n => readIn loop n s
    | none => invalidArg env (cs "do_commands") arg s := by
  unfold doCommands
  rw [if_neg h]
  cases int arg with
  | some n => rfl
  | none =>
    simp only [bind_eq]
    generalize hx : invalidArg env (cs "do_commands") arg s = x
    match x with
    | (.ok (), p) => rfl
    | (.error e, p) => rfl
theorem commands_nil {env : Env} {loop : C Unit} {s : P} : doCommands env loop [] s = match s.w.bynum.reverse.filterMap id with
    | i :: _ => readIn loop (s.w.bp i).number s
    | [] => (.ok (), complain (cs "cannot set commands: no existing breakpoint") s) := by
  unfold doCommands
  rw [if_pos rfl]
  simp only [bind_eq, get_eq]
  cases s.w.bynum.reverse.filterMap id with
  | nil => simp only [bind_eq, error_eq]; rfl
  | cons i r => rfl
theorem commands_proven : CommandsLaw doCommands := fun env loop arg s => by
  refine ⟨fun h => ⟨fun h1 => ?_, fun i ⟨as, bs, h1, h2⟩ => ?_⟩, fun h => ⟨fun h1 => ?_, fun k h1 => ?_⟩⟩
  · have : s.w.bynum.reverse.filterMap id = [] := List.filterMap_eq_nil_iff.2 fun b hb => h1 b (List.mem_reverse.1 hb)
    rw [h, commands_nil, this]
  · have : s.w.bynum.reverse.filterMap id = i :: as.reverse.filterMap id := by
      have hb : bs.reverse.filterMap id = [] := List.filterMap_eq_nil_iff.2 fun b hb => h2 b (List.mem_reverse.1 hb)
      rw [h1, List.reverse_append, List.reverse_cons, List.filterMap_append, List.filterMap_append, hb]; rfl
    rw [h, commands_nil, this]; exact reads_model _ _ _
  · rw [commands_arg h, h1]
  · rw [commands_arg h, h1]; exact reads_model _ _ _
theorem last_or (s : P) : (∀ b ∈ s.w.bynum, b = none) ∨ ∃ i, LastBp s i := by
  suffices ∀ l : List (Option Nat), (∀ b ∈ l, b = none) ∨ ∃ i as bs, l = as ++ some i :: bs ∧ ∀ b ∈ bs, b = none by
    rcases this s.w.bynum with h | ⟨i, as, bs, h⟩
    · exact .inl h
    · exact .inr ⟨i, as, bs, h⟩
  intro l
  induction l with
  | nil => exact .inl (by simp)
  | cons a l ih =>
    rcases ih with h | ⟨i, as, bs, h, h'⟩
    · cases a with
      | none => exact .inl (by simpa using h)
      | some i => exact .inr ⟨i, [], l, rfl, h⟩
    · exact .inr ⟨i, a :: as, bs, by rw [h]; rfl, h'⟩
theorem commands_only {p : Env → C Unit → T → C Unit} (L : CommandsLaw p) : p = doCommands := by
  funext env loop arg s
  have l := L env loop arg s; have m := commands_proven env loop arg s
  by_cases h : arg = []
  · rcases last_or s with h1 | ⟨i, h1⟩
    · rw [(l.1 h).1 h1, (m.1 h).1 h1]
    · exact reads_only ((l.1 h).2 i h1) ((m.1 h).2 i h1)
  · cases hi : int arg with
    | none => rw [(l.2 h).1 hi, (m.2 h).1 hi]
    | some k => exact reads_only ((l.2 h).2 k hi) ((m.2 h).2 k hi)

/-! ### Two properties that do not hold -/
/-- What do_commands stores for a line is the line. Said only of lines with nothing between the first word and the rest that could be left out, and of lines with '!', which is for statements that look like a command. -/
def TextKept : Prop := ∀ env l s b old, s.bnum = some b → dget b s.cmds = some old → strip l = l → l ≠ [] →
  (∀ w r, l = w ++ r → w ≠ [] → (∀ c ∈ w, c ∈ identchars) → (∀ c, r.head? = some c → c ∉ identchars ∧ UnicodeObj.isSpace c = false) → w ∉ [cs "end", cs "EOF", cs "silent"] → w.head? ≠ some 63 →
    (defLine env l s).2.cmds = dset b (old ++ [l]) s.cmds) ∧
  (∀ r, l = cs "!" ++ r → (defLine env l s).2.cmds = dset b (old ++ [l]) s.cmds)
def ioNone : Io := ⟨fun _ => .os, fun _ => [], fun _ _ _ => .exc⟩
def defS : P := { bnum := some 1, cmds := [(1, [])] }
/-- `print(f'{x}')` is stored as `print(f' {x}')`. -/
theorem kept_blank : (defLine { io := ioNone } (cs "print(f'{x}')") defS).2.cmds = [(1, [cs "print(f' {x}')"])] := by decide +kernel
/-- `!c = 1` is dropped. -/
theorem kept_bang : (defLine { io := ioNone } (cs "!c = 1") defS).2.cmds = [(1, [])] := by decide +kernel
theorem textKept_refuted : ¬TextKept := fun h => by
  have := (h { io := ioNone } (cs "!c = 1") defS 1 [] rfl rfl (by decide +kernel) (by decide +kernel)).2 (cs "c = 1") (by decide +kernel)
  rw [kept_bang] at this; revert this; decide +kernel
theorem textKept_refuted' : ¬∀ env l s b old, s.bnum = some b → dget b s.cmds = some old → strip l = l → l ≠ [] → ∀ w r, l = w ++ r → w ≠ [] → (∀ c ∈ w, c ∈ identchars) → (∀ c, r.head? = some c → c ∉ identchars ∧ UnicodeObj.isSpace c = false) → w ∉ [cs "end", cs "EOF", cs "silent"] → w.head? ≠ some 63 →
    (defLine env l s).2.cmds = dset b (old ++ [l]) s.cmds := fun h => by
  have := h { io := ioNone } (cs "print(f'{x}')") defS 1 [] rfl rfl (by decide +kernel) (by decide +kernel) (cs "print(f'") (cs "{x}')") (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun c hc => by have e : (cs "{x}')").head? = some 123 := by decide +kernel
                    rw [e] at hc; cases hc; decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [kept_blank] at this; revert this; decide +kernel
/-- A file in the directory to which a relative link in sys.path leads, is found there: the link in the directory a leads to a/r. -/
def LinkFollowed : Prop := ∀ env n a b r name, env.path = [a ++ cs "/" ++ b] → env.link (a ++ cs "/" ++ b) = some r → r ≠ [] → r.head? ≠ some 47 → env.link (a ++ cs "/" ++ r) = none →
  (fileName name).head? ≠ some 47 → env.exists_ (PyLean.TextLibs.Path.glue (a ++ cs "/" ++ r) (fileName name)) = true → 1 ≤ n → lookup env n name = some (PyLean.TextLibs.Path.glue (a ++ cs "/" ++ r) (fileName name))
def linkE : Env := { io := ioNone, path := [cs "/d/rel"], link := fun t => if t = cs "/d/rel" then some (cs "pkg") else none, exists_ := fun t => t = cs "/d/pkg/b.py" }
theorem link_missed : lookup linkE 9 (cs "b") = none := by decide +kernel
theorem linkFollowed_refuted : ¬LinkFollowed := fun h => by
  have := h linkE 9 (cs "/d") (cs "rel") (cs "pkg") (cs "b") (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  rw [link_missed] at this; cases this
end PyLean.TextLibs.Pdb
