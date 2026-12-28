import PyLean.TextLibs.Pdb.RunLaw

/-! The laws of the commands that let the program run, and of the lines -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset strip)

abbrev Ans1 := Except E Answer × P
/-- The answer 1, which ends the loop of commands, with the Bdb changed by f -/
def go (f : W → W) (s : P) : Ans1 := (.ok (some 1), { s with w := f s.w })
/-- The answer None, with an error line -/
def no (m : T) (s : P) : Ans1 := (.ok none, complain m s)
/-- The usage, and the answer None -/
def usage (env : Env) (name arg : T) (s : P) : Ans1 := match invalidArg env name arg s with | (.ok (), s) => (.ok none, s) | (.error e, s) => (.error e, s)
theorem step_eq (f : W → W) (s : P) : step f s = go f s := rfl
theorem saying_error (m : T) (s : P) : saying (error m) s = no m s := by simp only [saying, bind_eq, error_eq]; rfl
theorem saying_usage (env : Env) (name arg : T) (s : P) : saying (invalidArg env name arg) s = usage env name arg s := by
  simp only [saying, bind_eq, usage]
  generalize invalidArg env name arg s = y
  match y with
  | (.ok (), _) => rfl
  | (.error _, _) => rfl

/-- `do_until`. Without a frame each way that needs one is an AttributeError, and with a frame whose f_lineno is None a TypeError. -/
def UntilLaw (p : Env → T → C Answer) : Prop := ∀ env arg s,
  (arg = [] → (s.cur = none → p env arg s = (.error (noneAttr "f_lineno"), s)) ∧ ∀ f, s.cur = some f →
    (lineOf env f s = none → p env arg s = (.error (err "TypeError" (cs "unsupported operand type(s) for +: 'NoneType' and 'int'")), s)) ∧ ∀ n, lineOf env f s = some n → p env arg s = go (Bd.setUntil f none) s) ∧
  (arg ≠ [] → (int arg = none → p env arg s = no (cs "Error in argument: " ++ quoted arg) s) ∧
    ∀ l, int arg = some l → (s.cur = none → p env arg s = (.error (noneAttr "f_lineno"), s)) ∧
      ∀ f, s.cur = some f → (lineOf env f s = none → p env arg s = (.error (err "TypeError" (cs "'<=' not supported between instances of 'int' and 'NoneType'")), s)) ∧
        ∀ n, lineOf env f s = some n → (l ≤ n → p env arg s = no (cs "\"until\" line number is smaller than current line number") s) ∧ (n < l → p env arg s = go (Bd.setUntil f (some l)) s))
theorem until_proven : UntilLaw doUntil := fun env arg s => by
  refine ⟨fun h => ⟨fun h1 => ?_, fun f h1 => ⟨fun h2 => ?_, fun n h2 => ?_⟩⟩, fun h => ⟨fun h1 => ?_, fun l h1 => ⟨fun h2 => ?_, fun f h2 => ⟨fun h4 => ?_, fun n h4 => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩⟩⟩⟩
  · simp only [doUntil, if_pos h, h1]; rfl
  · simp only [doUntil, if_pos h, h1, h2]
  · simp only [doUntil, if_pos h, h1, h2]; rfl
  · simp only [doUntil, if_neg h, h1, saying_error]
  · simp only [doUntil, if_neg h, h1, h2]; rfl
  · simp only [doUntil, if_neg h, h1, h2, h4]
  · simp only [doUntil, if_neg h, h1, h2, h4, if_pos h3, saying_error]
  · simp only [doUntil, if_neg h, h1, h2, h4]; rw [if_neg (by omega)]; rfl
theorem until_only {p : Env → T → C Answer} (L : UntilLaw p) : p = doUntil := by
  funext env arg s
  have l := L env arg s; have m := until_proven env arg s
  by_cases h : arg = []
  · cases hc : s.cur with
    | none => rw [(l.1 h).1 hc, (m.1 h).1 hc]
    | some f => cases hl : lineOf env f s with
      | none => rw [((l.1 h).2 f hc).1 hl, ((m.1 h).2 f hc).1 hl]
      | some n => rw [((l.1 h).2 f hc).2 n hl, ((m.1 h).2 f hc).2 n hl]
  · cases hi : int arg with
    | none => rw [(l.2 h).1 hi, (m.2 h).1 hi]
    | some k =>
      have l := (l.2 h).2 k hi; have m := (m.2 h).2 k hi
      cases hc : s.cur with
      | none => rw [l.1 hc, m.1 hc]
      | some f =>
        cases hl : lineOf env f s with
        | none => rw [(l.2 f hc).1 hl, (m.2 f hc).1 hl]
        | some n =>
          by_cases hk : k ≤ n
          · rw [((l.2 f hc).2 n hl).1 hk, ((m.2 f hc).2 n hl).1 hk]
          · rw [((l.2 f hc).2 n hl).2 (by omega), ((m.2 f hc).2 n hl).2 (by omega)]

/-- `do_step`, `do_next`, `do_return`: the usage for any argument, else the method of the Bdb -/
def StepLaw (p : Env → T → C Answer) : Prop := ∀ env arg s, (arg ≠ [] → p env arg s = usage env (cs "do_step") arg s) ∧ (arg = [] → p env arg s = go Bd.setStep s)
def NextLaw (p : Env → T → C Answer) : Prop := ∀ env arg s, (arg ≠ [] → p env arg s = usage env (cs "do_next") arg s) ∧
  (arg = [] → (s.cur = none → p env arg s = (.error (noneAttr "f_lineno"), s)) ∧ ∀ f, s.cur = some f → p env arg s = go (Bd.setNext f) s)
def ReturnLaw (p : Env → T → C Answer) : Prop := ∀ env arg s, (arg ≠ [] → p env arg s = usage env (cs "do_return") arg s) ∧
  (arg = [] → (s.cur = none → p env arg s = (.error (noneAttr "f_code"), s)) ∧ ∀ f, s.cur = some f → p env arg s = go (Bd.setReturn f) s)
theorem step_proven : StepLaw doStep := fun env arg s => ⟨fun h => by simp only [doStep, if_pos h, saying_usage], fun h => by simp only [doStep, h, ne_eq, not_true_eq_false, if_false]; rfl⟩
theorem next_proven : NextLaw doNext := fun env arg s =>
  ⟨fun h => by simp only [doNext, if_pos h, saying_usage], fun h => ⟨fun h' => by simp only [doNext, h, h', ne_eq, not_true_eq_false, if_false]; rfl, fun f h' => by simp only [doNext, h, h', ne_eq, not_true_eq_false, if_false]; rfl⟩⟩
theorem return_proven : ReturnLaw doReturn := fun env arg s =>
  ⟨fun h => by simp only [doReturn, if_pos h, saying_usage], fun h => ⟨fun h' => by simp only [doReturn, h, h', ne_eq, not_true_eq_false, if_false]; rfl, fun f h' => by simp only [doReturn, h, h', ne_eq, not_true_eq_false, if_false]; rfl⟩⟩
theorem step_only {p : Env → T → C Answer} (L : StepLaw p) : p = doStep := by
  funext env arg s
  by_cases h : arg = []
  · rw [(L env arg s).2 h, (step_proven env arg s).2 h]
  · rw [(L env arg s).1 h, (step_proven env arg s).1 h]
theorem next_only {p : Env → T → C Answer} (L : NextLaw p) : p = doNext := by
  funext env arg s
  by_cases h : arg = []
  · cases hc : s.cur with
    | none => rw [((L env arg s).2 h).1 hc, ((next_proven env arg s).2 h).1 hc]
    | some f => rw [((L env arg s).2 h).2 f hc, ((next_proven env arg s).2 h).2 f hc]
  · rw [(L env arg s).1 h, (next_proven env arg s).1 h]
theorem return_only {p : Env → T → C Answer} (L : ReturnLaw p) : p = doReturn := by
  funext env arg s
  by_cases h : arg = []
  · cases hc : s.cur with
    | none => rw [((L env arg s).2 h).1 hc, ((return_proven env arg s).2 h).1 hc]
    | some f => rw [((L env arg s).2 h).2 f hc, ((return_proven env arg s).2 h).2 f hc]
  · rw [(L env arg s).1 h, (return_proven env arg s).1 h]

/-- `do_continue`: with nosigint false the handler of SIGINT becomes that of the debugger, and the one before is kept in Pdb._previous_sigint_handler; a ValueError of signal.signal is passed over, another exception goes on, before set_continue. -/
def ContinueLaw (p : Env → T → C Answer) : Prop := ∀ env arg s,
  (arg ≠ [] → p env arg s = usage env (cs "do_continue") arg s) ∧
  (arg = [] →
    (s.nosigint = true → p env arg s = go (Bd.setContinue env.caller) s) ∧
    (s.nosigint = false → (env.sigErr = none → p env arg s = go (Bd.setContinue env.caller) { s with previous := some s.handler, handler := 0 }) ∧
      ∀ e, env.sigErr = some e → (e.cls = "ValueError" → p env arg s = go (Bd.setContinue env.caller) s) ∧ (e.cls ≠ "ValueError" → p env arg s = (.error e, s))))
theorem continue_proven : ContinueLaw doContinue := fun env arg s => by
  refine ⟨fun h => by simp only [doContinue, if_pos h, saying_usage], fun h => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun e h2 => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩⟩⟩
  · simp only [doContinue, h, h1, ne_eq, not_true_eq_false, if_false, if_true]; rfl
  · simp only [doContinue, h, h1, h2, ne_eq, not_true_eq_false, if_false, Bool.false_eq_true]; rfl
  · simp only [doContinue, h, h1, h2, h3, ne_eq, not_true_eq_false, if_false, Bool.false_eq_true, if_true]; rfl
  · simp only [doContinue, h, h1, h2, h3, ne_eq, not_true_eq_false, if_false, Bool.false_eq_true]; rfl
theorem continue_only {p : Env → T → C Answer} (L : ContinueLaw p) : p = doContinue := by
  funext env arg s
  have l := L env arg s; have m := continue_proven env arg s
  by_cases h : arg = []
  · have l := l.2 h; have m := m.2 h
    cases hn : s.nosigint with
    | true => rw [l.1 hn, m.1 hn]
    | false =>
      have l := l.2 hn; have m := m.2 hn
      cases he : env.sigErr with
      | none => rw [l.1 he, m.1 he]
      | some e =>
        by_cases hv : e.cls = "ValueError"
        · rw [(l.2 e he).1 hv, (m.2 e he).1 hv]
        · rw [(l.2 e he).2 hv, (m.2 e he).2 hv]
  · rw [l.1 h, m.1 h]

/-- `do_run`: refused inline; else Restart is raised, for an argument with sys.argv set to its first entry, if it has one, and the words of shlex.split. When that fails, sys.argv stays and nothing is raised. -/
def RunLaw (p : T → C Answer) : Prop := ∀ arg s,
  (s.mode = some (cs "inline") → p arg s = no (cs "run/restart command is disabled when pdb is running in inline mode.\nUse the command line interface to enable restarting your program\ne.g. \"python -m pdb myscript.py\"") s) ∧
  (s.mode ≠ some (cs "inline") → (arg = [] → p arg s = (.error ⟨"Restart", []⟩, s)) ∧
    (arg ≠ [] → (∀ m, shlexSplit arg = .error m → p arg s = no (cs "Cannot run " ++ arg ++ cs ": " ++ m) s) ∧
      ∀ l, shlexSplit arg = .ok l → (s.argv = [] → p arg s = (.error ⟨"Restart", []⟩, { s with argv := l })) ∧ ∀ a r, s.argv = a :: r → p arg s = (.error ⟨"Restart", []⟩, { s with argv := a :: l })))
theorem run_proven : RunLaw doRun := fun arg s => by
  refine ⟨fun h => by simp only [doRun, if_pos h, saying_error], fun h => ⟨fun h1 => ?_, fun h1 => ⟨fun m h2 => ?_, fun l h2 => ⟨fun h3 => ?_, fun a r h3 => ?_⟩⟩⟩⟩
  · simp only [doRun, if_neg h, if_pos h1]; rfl
  · simp only [doRun, if_neg h, if_neg h1, h2, saying_error]
  · simp only [doRun, if_neg h, if_neg h1, h2, h3]; rfl
  · simp only [doRun, if_neg h, if_neg h1, h2, h3]; rfl
theorem run_only {p : T → C Answer} (L : RunLaw p) : p = doRun := by
  funext arg s
  have l := L arg s; have m := run_proven arg s
  by_cases h : s.mode = some (cs "inline")
  · rw [l.1 h, m.1 h]
  · by_cases h1 : arg = []
    · rw [(l.2 h).1 h1, (m.2 h).1 h1]
    · have l := (l.2 h).2 h1; have m := (m.2 h).2 h1
      cases h2 : shlexSplit arg with
      | error e => rw [l.1 e h2, m.1 e h2]
      | ok k => cases h3 : s.argv with
        | nil => rw [(l.2 k h2).1 h3, (m.2 k h2).1 h3]
        | cons a r => rw [(l.2 k h2).2 a r h3, (m.2 k h2).2 a r h3]

/-- `do_jump`, only with the last entry of the stack as the current one. f_lineno of the frame is set; the entry of the stack gets the number that was asked for, and is printed. A ValueError of either is told, and what was done before it stays. -/
def JumpLaw (p : Env → T → C Answer) : Prop := ∀ env arg s,
  (arg = [] → p env arg s = usage env (cs "do_jump") [] s) ∧
  (arg ≠ [] → (s.stack.length ≠ s.index + 1 → p env arg s = no (cs "You can only jump within the bottom frame") s) ∧
    ∀ q x, s.stack = q ++ [x] → s.index = q.length → (int arg = none → p env arg s = no (cs "The 'jump' command requires a line number") s) ∧
      ∀ n, int arg = some n →
        let failed (e : E) (s : P) : Ans1 := if e.cls = "ValueError" then no (cs "Jump failed: " ++ E.str e) s else (.error e, s)
        (s.cur = none → p env arg s = (.error (err "AttributeError" (cs "'NoneType' object has no attribute 'f_lineno' and no __dict__ for setting new attributes")), s)) ∧
        ∀ f, s.cur = some f → (∀ e, env.setline f n = .error e → p env arg s = failed e s) ∧
          ∀ l, env.setline f n = .ok l → ∀ r s', entryO env (x.1, some n) none { s with w := s.w.setFr f fun y => { y with line := l }, stack := q ++ [(x.1, some n)] } = (r, s') →
            (r = .ok () → p env arg s = (.ok none, s')) ∧ ∀ e, r = .error e → p env arg s = failed e s')
theorem jump_eq {env : Env} {arg : T} {s : P} {q x n} (h : arg ≠ []) (h1 : s.stack = q ++ [x]) (h2 : s.index = q.length) (h3 : int arg = some n) : doJump env arg s = match jumpTo env n s with
    | (.error e, s) => if e.cls = "ValueError" then no (cs "Jump failed: " ++ E.str e) s else (.error e, s)
    | (.ok _, s) => (.ok none, s) := by
  have : ¬(s.index + 1 ≠ s.stack.length) := by rw [h1, h2]; simp
  simp only [doJump, if_neg h, if_neg this, h3, saying_error]
  generalize jumpTo env n s = y
  match y with
  | (.ok _, _) => rfl
  | (.error _, _) => rfl
theorem jump_proven : JumpLaw doJump := fun env arg s => by
  refine ⟨fun h => by simp only [doJump, if_pos h, saying_usage]; rw [h], fun h => ⟨fun h1 => ?_, fun q x h1 h2 => ⟨fun h3 => ?_, fun n h3 => ?_⟩⟩⟩
  · simp only [doJump, if_neg h, if_pos (Ne.symm h1), saying_error]
  · have : ¬(s.index + 1 ≠ s.stack.length) := by rw [h1, h2]; simp
    simp only [doJump, if_neg h, if_neg this, h3, saying_error]
  · intro failed
    rw [jump_eq h h1 h2 h3]
    refine ⟨fun h4 => ?_, fun f h4 => ⟨fun e h5 => ?_, fun l h5 r s' h6 => ?_⟩⟩
    · simp only [jumpTo, h4, raise_eq]; rfl
    · simp only [jumpTo, h4, h5]; rfl
    · have hx : (q ++ [x])[q.length]? = some x := by simp
      have hs : (q ++ [x]).set q.length (x.1, some n) = q ++ [(x.1, some n)] := by simp
      have : jumpTo env n s = (r, s') := by rw [← h6]; simp only [jumpTo, h4, h5, h1, h2, hx, hs]; rfl
      rw [this]
      exact ⟨fun h => by rw [h], fun e h => by rw [h]⟩
theorem jump_only {p : Env → T → C Answer} (L : JumpLaw p) : p = doJump := by
  funext env arg s
  have l := L env arg s; have m := jump_proven env arg s
  by_cases h : arg = []
  · rw [l.1 h, m.1 h]
  · by_cases h1 : s.stack.length ≠ s.index + 1
    · rw [(l.2 h).1 h1, (m.2 h).1 h1]
    · rcases List.eq_nil_or_concat s.stack with h2 | ⟨q, x, h2⟩
      · rw [h2] at h1; simp at h1
      · rw [List.concat_eq_append] at h2
        have h3 : s.index = q.length := by rw [h2] at h1; simp at h1; omega
        have l := (l.2 h).2 q x h2 h3; have m := (m.2 h).2 q x h2 h3
        cases hi : int arg with
        | none => rw [l.1 hi, m.1 hi]
        | some n =>
          have l := l.2 n hi; have m := m.2 n hi
          cases hc : s.cur with
          | none => rw [l.1 hc, m.1 hc]
          | some f =>
            have l := l.2 f hc; have m := m.2 f hc
            cases hl : env.setline f n with
            | error e => rw [l.1 e hl, m.1 e hl]
            | ok k =>
              rcases hr : entryO env (x.1, some n) none { s with w := s.w.setFr f fun y => { y with line := k }, stack := q ++ [(x.1, some n)] } with ⟨r, s'⟩
              have l := l.2 k hl r s' hr; have m := m.2 k hl r s' hr
              cases r with
              | ok u => rw [l.1 rfl, m.1 rfl]
              | error e => rw [l.2 e rfl, m.2 e rfl]

/-- The reply that counts: in lower case and stripped -/
def said (t : T) : T := strip (CoreLibs.HttpMod.lower t)
/-- Asked is the state after the question was put as often as it takes, and the answer: refused is 'n'. SystemExit(1) for 'y', for an empty reply and at the end of the input, there with a line end; another reply is passed over. -/
inductive Asked (s : P) : List (Except E T) → Ans1 → Prop
  | over : Asked s [] (.error exit1, say [] { s with replies := [] })
  | eof {e r} : e.cls = "EOFError" → Asked s (.error e :: r) (.error exit1, say [] { s with replies := r })
  | exc {e r} : e.cls ≠ "EOFError" → Asked s (.error e :: r) (.error e, { s with replies := r })
  | yes {t r} : said t = cs "y" ∨ said t = [] → Asked s (.ok t :: r) (.error exit1, { s with replies := r })
  | no {t r} : said t ≠ cs "y" → said t ≠ [] → CoreLibs.HttpMod.lower (said t) = cs "n" → Asked s (.ok t :: r) (.ok none, { s with replies := r })
  | other {t r x} : said t ≠ cs "y" → said t ≠ [] → CoreLibs.HttpMod.lower (said t) ≠ cs "n" → Asked s r x → Asked s (.ok t :: r) x
def QuitLaw (p : Env → T → C Answer) : Prop := ∀ env arg s,
  (s.mode = some (cs "inline") → env.ps1 = false → Asked s s.replies (p env arg s)) ∧
  (s.mode ≠ some (cs "inline") ∨ env.ps1 = true → p env arg s = (.ok (some 1), { s with userQuit := true, w := Bd.setQuit s.w }))
theorem asked_unique {s l x} (h : Asked s l x) : ∀ {y}, Asked s l y → x = y := by
  induction h with
  | over => intro y h; cases h; rfl
  | eof a => intro y h; cases h with | eof => rfl | exc b => exact absurd a b
  | exc a => intro y h; cases h with | eof b => exact absurd b a | exc => rfl
  | yes a => intro y h; cases h with | yes => rfl | no b c => exact absurd a (not_or.2 ⟨b, c⟩) | other b c => exact absurd a (not_or.2 ⟨b, c⟩)
  | no a b c => intro y h; cases h with | yes d => exact absurd d (not_or.2 ⟨a, b⟩) | no => rfl | other _ _ d => exact absurd c d
  | other a b c _ ih => intro y h; cases h with | yes d => exact absurd d (not_or.2 ⟨a, b⟩) | no _ _ d => exact absurd d c | other _ _ _ d => exact ih d
theorem asked_model (s : P) : ∀ l, Asked s l (saying (askQuit l) s)
  | [] => .over
  | .error e :: r => by
    simp only [saying, bind_eq, askQuit]
    by_cases h : e.cls = "EOFError"
    · rw [if_pos h]; exact .eof h
    · rw [if_neg h]; exact .exc h
  | .ok t :: r => by
    have ih := asked_model s r
    simp only [saying, bind_eq, askQuit] at ih ⊢
    by_cases h : strip (CoreLibs.HttpMod.lower t) = cs "y" ∨ strip (CoreLibs.HttpMod.lower t) = []
    · rw [if_pos h]; exact .yes h
    · rw [if_neg h]
      have h := not_or.1 h
      by_cases h' : CoreLibs.HttpMod.lower (strip (CoreLibs.HttpMod.lower t)) = cs "n"
      · rw [if_pos h']; exact .no h.1 h.2 h'
      · rw [if_neg h']; exact .other h.1 h.2 h' ih
theorem quit_proven : QuitLaw doQuit := fun env arg s =>
  ⟨fun h h' => by simp only [doQuit, if_pos (And.intro h h')]; exact asked_model s _, fun h => by
    simp only [doQuit]; rw [if_neg]
    rintro ⟨a, b⟩; rcases h with h | h
    · exact h a
    · rw [b] at h; cases h⟩
theorem quit_only {p : Env → T → C Answer} (L : QuitLaw p) : p = doQuit := by
  funext env arg s
  have l := L env arg s; have m := quit_proven env arg s
  by_cases h : s.mode = some (cs "inline")
  · cases h' : env.ps1 with
    | false => exact asked_unique (l.1 h h') (m.1 h h')
    | true => rw [l.2 (.inr h'), m.2 (.inr h')]
  · rw [l.2 (.inl h), m.2 (.inl h)]
/-- `do_EOF`: a line end, and then do_quit -/
def EofLaw (p : Env → T → C Answer) : Prop := ∀ env arg s, p env arg s = doQuit env arg (say [] s)
theorem eof_proven : EofLaw doEOF := fun _ _ _ => rfl

/-! ### Lines -/
/-- `bp_commands`: when the breakpoint that was hit has commands, currentbp becomes 0, and they go behind the queue, and behind them the command that gives lastcmd back; its text is lastcmd of that moment. The commands may be an empty list. Else nothing changes. -/
def HitsLaw (p : C Unit) : Prop := ∀ s,
  (s.w.current = none ∨ s.w.current = some 0 ∨ (∃ b : Nat, s.w.current = some b ∧ dget (b : Int) s.cmds = none) → p s = (.ok (), s)) ∧
  ∀ (b : Nat) l, s.w.current = some b → b ≠ 0 → dget (b : Int) s.cmds = some l →
    p s = (.ok (), { s with w := { s.w with current := some 0 }, queue := s.queue ++ (l ++ [cs "_pdbcmd_restore_lastcmd " ++ s.lastcmd]) })
theorem hits_proven : HitsLaw bpCommands := fun s => by
  refine ⟨fun h => ?_, fun b l h1 h2 h3 => ?_⟩
  · unfold bpCommands
    rw [modify_eq]
    rcases h with h | h | ⟨b, h, h'⟩
    · rw [h]
    · rw [h]; rfl
    · rw [h]; cases b with
      | zero => rfl
      | succ b => simp only [h']
  · unfold bpCommands
    rw [modify_eq, h1]
    cases b with
    | zero => exact absurd rfl h2
    | succ b => simp only [h3, List.append_assoc]
theorem hits_only {p : C Unit} (L : HitsLaw p) : p = bpCommands := by
  funext s
  have l := L s; have m := hits_proven s
  match hc : s.w.current with
  | none => rw [l.1 (.inl hc), m.1 (.inl hc)]
  | some 0 => rw [l.1 (.inr (.inl hc)), m.1 (.inr (.inl hc))]
  | some (b + 1) => cases hd : dget ((b + 1 : Nat) : Int) s.cmds with
    | none => rw [l.1 (.inr (.inr ⟨_, hc, hd⟩)), m.1 (.inr (.inr ⟨_, hc, hd⟩))]
    | some k => rw [l.2 _ k hc (by omega) hd, m.2 _ k hc (by omega) hd]
theorem strip_head {c : Nat} {r : T} (h : UnicodeObj.isSpace c = false) : ∃ q, strip (c :: r) = c :: q := by
  unfold strip
  rw [List.dropWhile_cons_of_neg (by simp [h]), List.reverse_cons]
  have : ∀ l : T, ∃ q, (l ++ [c]).dropWhile UnicodeObj.isSpace = q ++ [c] := by
    intro l
    induction l with
    | nil => exact ⟨[], by simp [h]⟩
    | cons x l ih =>
      by_cases hx : UnicodeObj.isSpace x = true
      · rw [List.cons_append, List.dropWhile_cons_of_pos hx]; exact ih
      · exact ⟨x :: l, by rw [List.cons_append, List.dropWhile_cons_of_neg hx]⟩
  obtain ⟨q, hq⟩ := this r.reverse
  exact ⟨q.reverse, by rw [hq]; simp⟩
/-- `onecmd`: while commands are defined, handle_command_def; else a line that begins with '_pdbcmd' is read by parseline, and the method of the whole word called with the rest; without such a method, and for each other line, cmd.Cmd.onecmd, which gets the stripped line in the first case. What they give or raise is given or goes on. -/
def OnecmdLaw (β : Type) (p : Env → (T → C β) → (T → Option (T → C β)) → T → C (β ⊕ Bool)) : Prop := ∀ env (base : T → C β) attr line s,
  let left (x : Except E β × P) : Except E (β ⊕ Bool) × P := match x with | (.ok a, s) => (.ok (.inl a), s) | (.error e, s) => (.error e, s)
  (s.defining = true → p env base attr line s = match defLine env line s with | (.ok b, s) => (.ok (.inr b), s) | (.error e, s) => (.error e, s)) ∧
  (s.defining = false →
    ((∀ r, line ≠ cs "_pdbcmd" ++ r) → p env base attr line s = left (base line s)) ∧
    ∀ r w a, line = cs "_pdbcmd" ++ r → parseline line = some (w, a) → (∀ f, attr w = some f → p env base attr line s = left (f a s)) ∧ (attr w = none → p env base attr line s = left (base (strip line) s)))
theorem onecmd_proven {β : Type} : OnecmdLaw β onecmd := fun env base attr line s => by
  have fin : ∀ x : Except E β × P, (match x with | (.ok a, s) => (pure (.inl a) : C (β ⊕ Bool)) s | (.error e, s) => (.error e, s)) = match x with | (.ok a, s) => (.ok (.inl a), s) | (.error e, s) => (.error e, s) := by
    intro x; match x with
    | (.ok _, _) => rfl
    | (.error _, _) => rfl
  refine ⟨fun h => ?_, fun h => ⟨fun h1 => ?_, fun r w a h1 h2 => ⟨fun f h3 => ?_, fun h3 => ?_⟩⟩⟩ <;> unfold onecmd <;> simp only [bind_eq, get_eq]
  · rw [if_pos h]; simp only [bind_eq]
    generalize defLine env line s = y
    match y with
    | (.ok _, _) => rfl
    | (.error _, _) => rfl
  · rw [if_neg (by simp [h]), if_neg fun h' => by obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 h'; exact h1 r hr.symm]
    exact fin _
  · rw [if_neg (by simp [h]), if_pos (List.isPrefixOf_iff_prefix.2 ⟨r, h1.symm⟩), h2]; simp only [h3]; exact fin _
  · rw [if_neg (by simp [h]), if_pos (List.isPrefixOf_iff_prefix.2 ⟨r, h1.symm⟩), h2]; simp only [h3]; exact fin _
theorem onecmd_only {β : Type} {p : Env → (T → C β) → (T → Option (T → C β)) → T → C (β ⊕ Bool)} (L : OnecmdLaw β p) : p = onecmd := by
  funext env base attr line s
  have l := L env base attr line s; have m := onecmd_proven env base attr line s
  cases h : s.defining with
  | true => rw [l.1 h, m.1 h]
  | false =>
    have l := l.2 h; have m := m.2 h
    by_cases h1 : ∃ r, line = cs "_pdbcmd" ++ r
    · obtain ⟨r, h1⟩ := h1
      have hp : ∃ w a, parseline line = some (w, a) := by
        have e : cs "_pdbcmd" = 95 :: cs "pdbcmd" := by decide +kernel
        obtain ⟨q, hq⟩ := strip_head (c := 95) (r := cs "pdbcmd" ++ r) (by decide +kernel)
        unfold parseline
        rw [h1, e, List.cons_append, hq]
        exact ⟨_, _, rfl⟩
      obtain ⟨w, a, hp⟩ := hp
      cases ha : attr w with
      | none => rw [(l.2 r w a h1 hp).2 ha, (m.2 r w a h1 hp).2 ha]
      | some f => rw [(l.2 r w a h1 hp).1 f ha, (m.2 r w a h1 hp).1 f ha]
    · rw [l.1 fun r h => h1 ⟨r, h⟩, m.1 fun r h => h1 ⟨r, h⟩]

/-! ### A property that does not hold -/
/-- After a jump that succeeds the entry that is shown, and kept in the stack, has the line at which the frame is. -/
def JumpShows : Prop := ∀ env arg s f s', s.cur = some f → arg ≠ [] → s.index + 1 = s.stack.length → doJump env arg s = (.ok none, s') → env.setline f ((int arg).getD 0) = .ok (s'.w.fr f).line →
  s'.stack.getLast? = some (f, some (s'.w.fr f).line)
/-- Line 3 is empty; the frame goes to line 5. -/
def jumpE : Env := { io := ioNone, setline := fun _ n => .ok (if n = 3 then 5 else n) }
def jumpS : P := { cur := some 0, stack := [(0, some 2)] }
theorem jump_told : ((doJump jumpE (cs "3") jumpS).2.w.fr 0).line = 5 ∧ (doJump jumpE (cs "3") jumpS).2.stack = [(0, some 3)] := by decide +kernel
theorem jumpShows_refuted : ¬JumpShows := fun h => by
  have e : doJump jumpE (cs "3") jumpS = (.ok none, (doJump jumpE (cs "3") jumpS).2) := by
    have : (match (doJump jumpE (cs "3") jumpS).1 with | .ok none => true | _ => false) = true := by decide +kernel
    revert this
    generalize doJump jumpE (cs "3") jumpS = y
    match y with
    | (.ok none, _) => intro _; rfl
    | (.ok (some _), _) => intro h; cases h
    | (.error _, _) => intro h; cases h
  have := h jumpE (cs "3") jumpS 0 _ rfl (by decide +kernel) (by decide +kernel) e (by
    have h3 : int (cs "3") = some 3 := by decide +kernel
    rw [jump_told.1, h3]; rfl)
  rw [jump_told.1, jump_told.2] at this
  exact absurd this (by decide)
end PyLean.TextLibs.Pdb
