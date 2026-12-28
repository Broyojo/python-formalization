import PyLean.TextLibs.Pdb.CmdPlace

/-! The laws of enable, disable, condition, ignore, clear and commands -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W BP Num num numE bnd dget dset ddel canonic getByNumber strip)

/-! ### A list of numbers -/
/-- For each word in order: `good` for the breakpoint of the number; the text of the ValueError for a word without one, and on with the next word. An exception of `good` ends it. -/
inductive Each (good : T → Nat → P → Res) : List T → P → Res → Prop
  | nil {s} : Each good [] s (.ok (), s)
  | bad {i r s m x} : getByNumber (.text i) s.w = .error m → Each good r (complain m s) x → Each good (i :: r) s x
  | step {i r s b s' x} : getByNumber (.text i) s.w = .ok b → good i b s = (.ok (), s') → Each good r s' x → Each good (i :: r) s x
  | stop {i r s b s' e} : getByNumber (.text i) s.w = .ok b → good i b s = (.error e, s') → Each good (i :: r) s (.error e, s')
theorem each_model {f : T → Nat → C Unit} {good} (h : ∀ i b s, f i b s = good i b s) : ∀ l s, Each good l s (eachNum f l s)
  | [], s => .nil
  | i :: r, s => by
    unfold eachNum
    simp only [bind_eq, get_eq]
    cases hg : getByNumber (.text i) s.w with
    | error m => simp only [bind_eq, error_eq]; exact .bad hg (each_model h r _)
    | ok b =>
      simp only [bind_eq]
      rcases hf : f i b s with ⟨x, s'⟩
      have hf' := (h i b s).symm.trans hf
      cases x with
      | error e => exact .stop hg hf'
      | ok u => exact .step hg hf' (each_model h r s')
theorem each_unique {good} {l s x} (h : Each good l s x) : ∀ {y}, Each good l s y → x = y := by
  induction h with
  | nil => intro y h; cases h; rfl
  | bad h1 _ ih =>
    intro y h; cases h with
    | bad h1' h2' => rw [h1] at h1'; cases h1'; exact ih h2'
    | step h1' => rw [h1] at h1'; cases h1'
    | stop h1' => rw [h1] at h1'; cases h1'
  | step h1 h2 _ ih =>
    intro y h; cases h with
    | bad h1' => rw [h1] at h1'; cases h1'
    | step h1' h2' h3' => rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'; exact ih h3'
    | stop h1' h2' => rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
  | stop h1 h2 =>
    intro y h; cases h with
    | bad h1' => rw [h1] at h1'; cases h1'
    | step h1' h2' => rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
    | stop h1' h2' => rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'; rfl

/-- The breakpoint b with one change, in the state s -/
def withBp (s : P) (b : Nat) (f : BP → BP) : P := { s with w := s.w.setBp b f }
theorem withBp_bp (s : P) (b : Nat) (f : BP → BP) : (withBp s b f).w.bp b = f (s.w.bp b) := by simp [withBp, Bd.W.setBp, Bd.updN]
/-- `do_enable` and `do_disable`: `on` is what the flag gets. -/
def SwitchLaw (name : T) (on : Bool) (word : T) (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (arg = [] → p env arg s = invalidArg env name [] s) ∧
  (arg ≠ [] → ∀ ws, Words arg ws → Each (fun _ b s => Says ((Bd.bpstr { s.w.bp b with enabled := on }).map (word ++ ·)) (withBp s b fun x => { x with enabled := on })) ws s (p env arg s))
def EnableLaw := SwitchLaw (cs "do_enable") true (cs "Enabled ")
def DisableLaw := SwitchLaw (cs "do_disable") false (cs "Disabled ")
theorem onBp_eq (word : String) (i : Nat) (s : P) : onBp word i s = Says ((Bd.bpstr (s.w.bp i)).map (cs word ++ ·)) s := by
  unfold onBp; simp only [bind_eq, get_eq]; cases Bd.bpstr (s.w.bp i) <;> rfl
theorem enable_proven : EnableLaw doEnable := fun env arg s => ⟨fun h => by unfold doEnable; rw [if_pos h, h], fun h ws hw => by
  unfold doEnable; rw [if_neg h, words_iff.1 hw]
  exact each_model (fun i b s => by
    simp only [bind_eq, modify_eq]
    have e : ({ s with w := Bd.enable b s.w } : P) = withBp s b fun x => { x with enabled := true } := rfl
    rw [e, onBp_eq, withBp_bp]) _ _⟩
theorem disable_proven : DisableLaw doDisable := fun env arg s => ⟨fun h => by unfold doDisable; rw [if_pos h, h], fun h ws hw => by
  unfold doDisable; rw [if_neg h, words_iff.1 hw]
  exact each_model (fun i b s => by
    simp only [bind_eq, modify_eq]
    have e : ({ s with w := Bd.disable b s.w } : P) = withBp s b fun x => { x with enabled := false } := rfl
    rw [e, onBp_eq, withBp_bp]) _ _⟩
theorem switch_only {name on word} {p q : Env → T → C Unit} (L : SwitchLaw name on word p) (M : SwitchLaw name on word q) : p = q := by
  funext env arg s
  by_cases h : arg = []
  · rw [(L env arg s).1 h, (M env arg s).1 h]
  · exact each_unique ((L env arg s).2 h _ (words_words arg)) ((M env arg s).2 h _ (words_words arg))

/-! ### condition -/
/-- The condition c for the breakpoint that the text n names -/
def SetCond (n : T) (c : Option T) (s : P) (x : Res) : Prop :=
  (∀ m, getByNumber (.text n) s.w = .error m → x = (.ok (), complain m s)) ∧
  ∀ b, getByNumber (.text n) s.w = .ok b → x = Says ((numE (s.w.bp b).number).map fun k =>
    if c = none ∨ c = some [] then cs "Breakpoint " ++ k ++ cs " is now unconditional." else cs "New condition set for breakpoint " ++ k ++ cs ".") (withBp s b fun x => { x with cond := c })
/-- `do_condition`. The first blank ends the number; what is behind it, blanks included, is the condition. It is compiled before the number is looked at. -/
def ConditionLaw (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (arg = [] → p env arg s = invalidArg env (cs "do_condition") [] s) ∧
  (∀ n c, arg = n ++ cs " " ++ c → 32 ∉ n →
    (∀ e, compileE env c = .error e → p env arg s = (.error e, s)) ∧
    (∀ m, compileE env c = .ok m → m ≠ [] → p env arg s = (.ok (), complain (cs "Invalid condition " ++ c ++ cs ": " ++ m) s)) ∧
    (compileE env c = .ok [] → SetCond (strip n) (some c) s (p env arg s))) ∧
  (arg ≠ [] → 32 ∉ arg → SetCond (strip arg) none s (p env arg s))
theorem setCond_only {n c s x y} (h : SetCond n c s x) (h' : SetCond n c s y) : x = y := by
  cases hg : getByNumber (.text n) s.w with
  | error m => rw [h.1 m hg, h'.1 m hg]
  | ok b => rw [h.2 b hg, h'.2 b hg]
theorem truthy_iff (c : Option T) : Bd.truthy c = false ↔ c = none ∨ c = some [] := by
  match c with
  | none => simp [Bd.truthy]
  | some [] => simp [Bd.truthy]
  | some (a :: b) => simp [Bd.truthy]
theorem setCond_model (n : T) (c : Option T) (s : P) : SetCond n c s ((do
    match getByNumber (.text n) (← get).w with
    | .error m => error m
    | .ok i =>
      modify fun p => { p with w := p.w.setBp i fun b => { b with cond := c } }
      let n ← lift (numE ((← get).w.bp i).number)
      if Bd.truthy c = false then message (cs "Breakpoint " ++ n ++ cs " is now unconditional.")
      else message (cs "New condition set for breakpoint " ++ n ++ cs ".") : C Unit) s) := by
  refine ⟨fun m h => ?_, fun b h => ?_⟩
  · simp only [bind_eq, get_eq, h, error_eq]
  · simp only [bind_eq, get_eq, h, modify_eq]
    have e : (s.w.setBp b fun x => { x with cond := c }).bp b = { s.w.bp b with cond := c } := by simp [Bd.W.setBp, Bd.updN]
    rw [e]
    cases numE (s.w.bp b).number with
    | error e => rfl
    | ok k =>
      by_cases ht : Bd.truthy c = false
      · simp only [lift_ok, if_pos ht, Except.map, if_pos ((truthy_iff c).1 ht)]; rfl
      · simp only [lift_ok, if_neg ht, Except.map, if_neg (fun h => ht ((truthy_iff c).2 h))]; rfl
theorem blank : cs " " = [32] := by decide +kernel
theorem condition_proven : ConditionLaw doCondition := fun env arg s => by
  refine ⟨fun h => by unfold doCondition; rw [if_pos h, h], fun n c h h' => ?_, fun h h' => ?_⟩
  · have hc : cutL 32 arg = some (n, c) := cutL_iff.2 ⟨by rw [h, blank]; simp, h'⟩
    have hn : arg ≠ [] := by rw [h, blank]; simp
    have e : doCondition env arg s = match compileE env c with
        | .error e => (.error e, s)
        | .ok m => if m ≠ [] then (.ok (), complain (cs "Invalid condition " ++ c ++ cs ": " ++ m) s) else doCondition { env with compile := fun _ _ _ => none } arg s := by
      unfold doCondition
      rw [if_neg hn, if_neg hn, hc]
      simp only [bind_eq, compileMsg]
      cases compileE env c with
      | error e => rfl
      | ok m =>
        simp only [lift_ok]
        by_cases hm : m ≠ []
        · rw [if_pos hm, if_pos hm]; simp only [error_eq, Option.getD_some]
        · rw [if_neg hm, if_neg hm]; rfl
    rw [e]
    refine ⟨fun e h => by rw [h], fun m h hm => by rw [h]; simp only [if_pos hm], fun h => ?_⟩
    rw [h]
    unfold doCondition
    rw [if_neg hn, hc]
    exact setCond_model _ _ _
  · unfold doCondition
    rw [if_neg h, cutL_none.2 h']
    exact setCond_model _ _ _
theorem condition_only {p : Env → T → C Unit} (L : ConditionLaw p) : p = doCondition := by
  funext env arg s
  have l := L env arg s; have m := condition_proven env arg s
  by_cases h : arg = []
  · rw [l.1 h, m.1 h]
  · cases hc : cutL 32 arg with
    | none => exact setCond_only (l.2.2 h (cutL_none.1 hc)) (m.2.2 h (cutL_none.1 hc))
    | some x =>
      obtain ⟨e, h2⟩ := cutL_iff.1 (show cutL 32 arg = some (x.1, x.2) from hc)
      have e : arg = x.1 ++ cs " " ++ x.2 := by rw [e, blank]; simp
      have l := l.2.1 _ _ e h2; have m := m.2.1 _ _ e h2
      cases hk : compileE env x.2 with
      | error e => rw [l.1 e hk, m.1 e hk]
      | ok q =>
        by_cases hq : q = []
        · subst hq; exact setCond_only (l.2.2 hk) (m.2.2 hk)
        · rw [l.2.1 q hk hq, m.2.1 q hk hq]

/-! ### ignore -/
/-- The count for the breakpoint that the text n names; a negative one is kept as it is. -/
def SetIgnore (n : T) (c : Int) (s : P) (x : Res) : Prop :=
  (∀ m, getByNumber (.text n) s.w = .error m → x = (.ok (), complain m s)) ∧
  ∀ b, getByNumber (.text n) s.w = .ok b →
    let s' := withBp s b fun x => { x with ignore := c }
    let k := numE (s.w.bp b).number
    (c ≤ 0 → x = Says (k.map fun k => cs "Will stop next time breakpoint " ++ k ++ cs " is reached.") s') ∧
    (c = 1 → x = Says (k.map fun k => cs "Will ignore next 1 crossing of breakpoint " ++ k ++ cs ".") s') ∧
    (1 < c → x = Says (do return cs "Will ignore next " ++ (← numE c) ++ cs " crossings of breakpoint " ++ (← k) ++ cs ".") s')
def IgnoreLaw (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (arg = [] → p env arg s = invalidArg env (cs "do_ignore") [] s) ∧
  (arg ≠ [] → ∀ ws, Words arg ws →
    (ws = [] → p env arg s = (.ok (), complain (cs "Breakpoint number expected") s)) ∧
    (∀ n, ws = [n] → SetIgnore (strip n) 0 s (p env arg s)) ∧
    (∀ n c, ws = [n, c] → (int c = none → p env arg s = invalidArg env (cs "do_ignore") arg s) ∧ ∀ k, int c = some k → SetIgnore (strip n) k s (p env arg s)) ∧
    (2 < ws.length → p env arg s = invalidArg env (cs "do_ignore") arg s))
theorem setIgnore_only {n c s x y} (h : SetIgnore n c s x) (h' : SetIgnore n c s y) : x = y := by
  cases hg : getByNumber (.text n) s.w with
  | error m => rw [h.1 m hg, h'.1 m hg]
  | ok b =>
    have h := h.2 b hg; have h' := h'.2 b hg
    by_cases h1 : c ≤ 0
    · rw [h.1 h1, h'.1 h1]
    · by_cases h2 : c = 1
      · rw [h.2.1 h2, h'.2.1 h2]
      · rw [h.2.2 (by omega), h'.2.2 (by omega)]
/-- What do_ignore does once it has the two texts (:1816-1838) -/
def ignoreGo (a : T) (count : Int) : C Unit := do
    match getByNumber (.text (strip a)) (← get).w with
    | .error m => error m
    | .ok i =>
      modify fun p => { p with w := p.w.setBp i fun b => { b with ignore := count } }
      let number := ((← get).w.bp i).number
      if count > 0 then
        let text ← if count > 1 then (do return (← lift (numE count)) ++ cs " crossings") else pure (cs "1 crossing")
        message (cs "Will ignore next " ++ text ++ cs " of breakpoint " ++ (← lift (numE number)) ++ cs ".")
      else message (cs "Will stop next time breakpoint " ++ (← lift (numE number)) ++ cs " is reached.")
theorem setIgnore_model (a : T) (c : Int) (s : P) : SetIgnore (strip a) c s (ignoreGo a c s) := by
  refine ⟨fun m h => ?_, fun b h => ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩⟩
  · simp only [ignoreGo, bind_eq, get_eq, h, error_eq]
  all_goals
    have e : (s.w.setBp b fun x => { x with ignore := c }).bp b = { s.w.bp b with ignore := c } := by simp [Bd.W.setBp, Bd.updN]
    simp only [ignoreGo, bind_eq, get_eq, h, modify_eq, e]
  · rw [if_neg (by omega)]
    cases numE (s.w.bp b).number <;> rfl
  · subst h1
    rw [if_pos (by omega), if_neg (by omega)]
    have t : cs "Will ignore next 1 crossing of breakpoint " = cs "Will ignore next " ++ cs "1 crossing" ++ cs " of breakpoint " := by decide +kernel
    rw [t]
    cases numE (s.w.bp b).number <;> rfl
  · rw [if_pos (by omega), if_pos h1]
    have t : cs " crossings of breakpoint " = cs " crossings" ++ cs " of breakpoint " := by decide +kernel
    rw [t]
    cases numE c with
    | error e => rfl
    | ok x => cases numE (s.w.bp b).number with
      | error e => rfl
      | ok k =>
        show (Except.ok (), say (cs "Will ignore next " ++ (x ++ cs " crossings") ++ cs " of breakpoint " ++ k ++ cs ".") _) = (Except.ok (), say (cs "Will ignore next " ++ x ++ (cs " crossings" ++ cs " of breakpoint ") ++ k ++ cs ".") _)
        simp only [List.append_assoc]; rfl
theorem ignore_eq {env : Env} {arg : T} (h : arg ≠ []) : doIgnore env arg = match words arg with
    | [] => error (cs "Breakpoint number expected")
    | [a] => ignoreGo a 0
    | [a, b] => match int b with | some count => ignoreGo a count | none => invalidArg env (cs "do_ignore") arg
    | _ => invalidArg env (cs "do_ignore") arg := by unfold doIgnore; simp only [if_neg h]; rfl
theorem ignore_proven : IgnoreLaw doIgnore := fun env arg s => by
  refine ⟨fun h => by unfold doIgnore; simp only [if_pos h]; rw [h], fun h ws hw => ⟨fun h1 => ?_, fun n h1 => ?_, fun n c h1 => ⟨fun h2 => ?_, fun k h2 => ?_⟩, fun h1 => ?_⟩⟩
  all_goals rw [ignore_eq h, words_iff.1 hw]
  · rw [h1]; exact error_eq _ _
  · rw [h1]; exact setIgnore_model _ _ _
  · rw [h1]; simp only [h2]
  · rw [h1]; simp only [h2]; exact setIgnore_model _ _ _
  · match ws, h1 with
    | a :: b :: c :: r, _ => rfl
theorem ignore_only {p : Env → T → C Unit} (L : IgnoreLaw p) : p = doIgnore := by
  funext env arg s
  have l := L env arg s; have m := ignore_proven env arg s
  by_cases h : arg = []
  · rw [l.1 h, m.1 h]
  · have l := l.2 h _ (words_words arg); have m := m.2 h _ (words_words arg)
    match hw : words arg with
    | [] => rw [l.1 hw, m.1 hw]
    | [a] => exact setIgnore_only (l.2.1 a hw) (m.2.1 a hw)
    | [a, b] => cases hi : int b with
      | none => rw [(l.2.2.1 a b hw).1 hi, (m.2.2.1 a b hw).1 hi]
      | some k => exact setIgnore_only ((l.2.2.1 a b hw).2 k hi) ((m.2.2.1 a b hw).2 k hi)
    | a :: b :: c :: r => rw [l.2.2.2 (by rw [hw]; simp), m.2.2.2 (by rw [hw]; simp)]

/-! ### clear -/
/-- `_prompt_for_confirmation`: the reply, or the default at the end of the input, stripped and in lower case; another exception goes on. -/
def ConfirmLaw (p : Env → T → T → C T) : Prop := ∀ env q d s,
  (∀ r, env.input q = .ok r → p env q d s = (.ok (CoreLibs.HttpMod.lower (strip r)), s)) ∧
  ∀ e, env.input q = .error e → (e.cls = "EOFError" → p env q d s = (.ok (CoreLibs.HttpMod.lower (strip d)), s)) ∧ (e.cls ≠ "EOFError" → p env q d s = (.error e, s))
theorem confirm_proven : ConfirmLaw confirm := fun env q d s =>
  ⟨fun r h => by simp only [confirm, h]; rfl, fun e h => ⟨fun h' => by simp only [confirm, h, if_pos h']; rfl, fun h' => by simp only [confirm, h, if_neg h']; rfl⟩⟩
theorem confirm_only {p : Env → T → T → C T} (L : ConfirmLaw p) : p = confirm := by
  funext env q d s
  cases h : env.input q with
  | ok r => rw [(L env q d s).1 r h, (confirm_proven env q d s).1 r h]
  | error e =>
    by_cases h' : e.cls = "EOFError"
    · rw [((L env q d s).2 e h).1 h', ((confirm_proven env q d s).2 e h).1 h']
    · rw [((L env q d s).2 e h).2 h', ((confirm_proven env q d s).2 e h).2 h']
/-- 'Deleted ...' for the breakpoints of the list, as they are in the state -/
def Deleted (l : List Nat) (s : P) : Res := saysAll (l.map fun i => (Bd.bpstr (s.w.bp i)).map (cs "Deleted " ++ ·)) s
/-- `do_clear`: all breakpoints, after a question; those of one line of a file; or those of the numbers. The breakpoints to be told are taken before they are cleared. -/
def ClearLaw (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (arg = [] → ∀ r s', confirm env (cs "Clear all breaks? ") (cs "no") s = (r, s') →
    (∀ e, r = .error e → p env arg s = (.error e, s')) ∧
    (∀ a, r = .ok a → a ≠ cs "y" → a ≠ cs "yes" → p env arg s = (.ok (), s')) ∧
    (r = .ok (cs "y") ∨ r = .ok (cs "yes") → ∀ q w, Bd.clearAll s'.w = (q, w) →
      (∀ e, q = .error e → p env arg s = (.error e, { s' with w := w })) ∧ ∀ o, q = .ok o → p env arg s = Deleted (s'.w.bynum.filterMap id) { s' with w := w })) ∧
  (∀ f n, arg = f ++ cs ":" ++ n → 58 ∉ n →
    (int n = none → p env arg s = (.ok (), complain (cs "Invalid line number (" ++ n ++ cs ")") s)) ∧
    ∀ l, int n = some l → ∀ g w1, Bd.getBreaks f l s.w = (g, w1) →
      (∀ e, g = .error e → p env arg s = (.error e, { s with w := w1 })) ∧
      ∀ bs, g = .ok bs → ∀ q w2, Bd.clearBreak f l w1 = (q, w2) →
        (∀ e, q = .error e → p env arg s = (.error e, { s with w := w2 })) ∧
        (∀ m, q = .ok (some m) → m ≠ [] → p env arg s = (.ok (), complain m { s with w := w2 })) ∧
        (q = .ok none ∨ q = .ok (some []) → p env arg s = Deleted bs { s with w := w2 })) ∧
  (arg ≠ [] → 58 ∉ arg → ∀ ws, Words arg ws → Each (fun i b s => match Bd.clearByNumber (.text i) s.w with
    | (.error e, w) => (.error e, { s with w := w })
    | (.ok _, w) => Says ((Bd.bpstr (w.bp b)).map (cs "Deleted " ++ ·)) { s with w := w }) ws s (p env arg s))
theorem told_eq (s : P) : ∀ l s', s'.w = s.w → told l s' = saysAll (l.map fun i => (Bd.bpstr (s.w.bp i)).map (cs "Deleted " ++ ·)) s'
  | [], _, _ => rfl
  | i :: r, s', h => by
    unfold told
    simp only [bind_eq, onBp_eq, h, List.map_cons]
    cases Bd.bpstr (s.w.bp i) with
    | error e => rfl
    | ok m => exact told_eq s r (say _ s') h
theorem clear_nil (env : Env) (s : P) : doClear env [] s = match confirm env (cs "Clear all breaks? ") (cs "no") s with
    | (.error e, s) => (.error e, s)
    | (.ok a, s) => if a = cs "y" ∨ a = cs "yes" then match Bd.clearAll s.w with
        | (.error e, w) => (.error e, { s with w := w })
        | (.ok _, w) => Deleted (s.w.bynum.filterMap id) { s with w := w }
      else (.ok (), s) := by
  unfold doClear
  rw [if_pos rfl]
  simp only [bind_eq]
  generalize confirm env (cs "Clear all breaks? ") (cs "no") s = x
  match x with
  | (.error e, s) => rfl
  | (.ok a, s) =>
    simp only
    by_cases h : a = cs "y" ∨ a = cs "yes"
    · rw [if_pos h, if_pos h]
      simp only [bind_eq, get_eq, bd]
      generalize Bd.clearAll s.w = y
      match y with
      | (.error e, w) => rfl
      | (.ok o, w) =>
        simp only [told_eq { s with w := w } _ { s with w := w } rfl]
        show _ = Deleted _ _
        unfold Deleted
        generalize saysAll _ _ = z
        match z with
        | (.ok (), _) => rfl
        | (.error _, _) => rfl
    · rw [if_neg h, if_neg h]; rfl
theorem clear_line {env : Env} {f n : T} {s : P} (h : 58 ∉ n) : doClear env (f ++ cs ":" ++ n) s = match int n with
    | none => (.ok (), complain (cs "Invalid line number (" ++ n ++ cs ")") s)
    | some l => match Bd.getBreaks f l s.w with
      | (.error e, w) => (.error e, { s with w := w })
      | (.ok bs, w) => match Bd.clearBreak f l w with
        | (.error e, w) => (.error e, { s with w := w })
        | (.ok (some (c :: r)), w) => (.ok (), complain (c :: r) { s with w := w })
        | (.ok _, w) => Deleted bs { s with w := w } := by
  have hc : cutR 58 (f ++ cs ":" ++ n) = some (f, n) := cutR_iff.2 ⟨by rw [colon]; simp, h⟩
  have hn : f ++ cs ":" ++ n ≠ [] := by rw [colon]; simp
  unfold doClear
  rw [if_neg hn]; simp only [hc]
  cases int n with
  | none => exact error_eq _ _
  | some l =>
    simp only [bind_eq, bd]
    generalize Bd.getBreaks f l s.w = x
    match x with
    | (.error e, w) => rfl
    | (.ok bs, w) =>
      simp only
      generalize Bd.clearBreak f l w = y
      match y with
      | (.error e, w) => rfl
      | (.ok (some (c :: r)), w) => exact error_eq _ _
      | (.ok none, w) => exact told_eq { s with w := w } _ _ rfl
      | (.ok (some []), w) => exact told_eq { s with w := w } _ _ rfl
theorem clear_proven : ClearLaw doClear := fun env arg s => by
  refine ⟨fun h r s' hr => ⟨fun e h1 => ?_, fun a h1 h2 h3 => ?_, fun h1 q w hq => ⟨fun e h2 => ?_, fun o h2 => ?_⟩⟩,
    fun f n h h' => ⟨fun h1 => ?_, fun l h1 g w1 hg => ⟨fun e h2 => ?_, fun bs h2 q w2 hq => ⟨fun e h3 => ?_, fun m h3 h4 => ?_, fun h3 => ?_⟩⟩⟩, fun h h' ws hw => ?_⟩
  · rw [h, clear_nil, hr, h1]
  · rw [h, clear_nil, hr, h1]; simp only [if_neg (not_or.2 ⟨h2, h3⟩)]
  · rw [h, clear_nil, hr]; rcases h1 with h1 | h1 <;> rw [h1] <;> simp only [true_or, or_true, if_true, hq, h2]
  · rw [h, clear_nil, hr]; rcases h1 with h1 | h1 <;> rw [h1] <;> simp only [true_or, or_true, if_true, hq, h2]
  · rw [h, clear_line h', h1]
  · rw [h, clear_line h', h1]; simp only [hg, h2]
  · rw [h, clear_line h', h1]; simp only [hg, h2, hq, h3]
  · rw [h, clear_line h', h1]; simp only [hg, h2, hq, h3]
    cases m with
    | nil => exact absurd rfl h4
    | cons a b => rfl
  · rw [h, clear_line h', h1]; rcases h3 with h3 | h3 <;> simp only [hg, h2, hq, h3]
  · unfold doClear
    rw [if_neg h]; simp only [cutR_none.2 h']; rw [words_iff.1 hw]
    refine each_model (fun i b s => ?_) _ _
    simp only [bind_eq, bd]
    generalize Bd.clearByNumber (.text i) s.w = x
    match x with
    | (.error e, w) => rfl
    | (.ok o, w) => exact onBp_eq _ _ _
theorem clear_only {p : Env → T → C Unit} (L : ClearLaw p) : p = doClear := by
  funext env arg s
  have l := L env arg s; have m := clear_proven env arg s
  by_cases h : arg = []
  · rcases hr : confirm env (cs "Clear all breaks? ") (cs "no") s with ⟨r, s'⟩
    have l := l.1 h r s' hr; have m := m.1 h r s' hr
    cases r with
    | error e => rw [l.1 e rfl, m.1 e rfl]
    | ok a =>
      by_cases h1 : a = cs "y" ∨ a = cs "yes"
      · have h1 : (Except.ok a : Except E T) = .ok (cs "y") ∨ (Except.ok a : Except E T) = .ok (cs "yes") := h1.imp (congrArg _) (congrArg _)
        rcases hq : Bd.clearAll s'.w with ⟨q, w⟩
        have l := l.2.2 h1 q w hq; have m := m.2.2 h1 q w hq
        cases q with
        | error e => rw [l.1 e rfl, m.1 e rfl]
        | ok o => rw [l.2 o rfl, m.2 o rfl]
      · have h1 := not_or.1 h1; rw [l.2.1 a rfl h1.1 h1.2, m.2.1 a rfl h1.1 h1.2]
  · cases hc : cutR 58 arg with
    | none => exact each_unique (l.2.2 h (cutR_none.1 hc) _ (words_words arg)) (m.2.2 h (cutR_none.1 hc) _ (words_words arg))
    | some x =>
      obtain ⟨e, h2⟩ := cutR_iff.1 (show cutR 58 arg = some (x.1, x.2) from hc)
      have e : arg = x.1 ++ cs ":" ++ x.2 := by rw [e, colon]; simp
      have l := l.2.1 _ _ e h2; have m := m.2.1 _ _ e h2
      cases hi : int x.2 with
      | none => rw [l.1 hi, m.1 hi]
      | some k =>
        rcases hg : Bd.getBreaks x.1 k s.w with ⟨g, w1⟩
        have l := l.2 k hi g w1 hg; have m := m.2 k hi g w1 hg
        cases g with
        | error e => rw [l.1 e rfl, m.1 e rfl]
        | ok bs =>
          rcases hq : Bd.clearBreak x.1 k w1 with ⟨q, w2⟩
          have l := l.2 bs rfl q w2 hq; have m := m.2 bs rfl q w2 hq
          match q with
          | .error e => rw [l.1 e rfl, m.1 e rfl]
          | .ok none => rw [l.2.2 (.inl rfl), m.2.2 (.inl rfl)]
          | .ok (some []) => rw [l.2.2 (.inr rfl), m.2.2 (.inr rfl)]
          | .ok (some (a :: b)) => rw [l.2.1 _ rfl (by simp), m.2.1 _ rfl (by simp)]
end PyLean.TextLibs.Pdb
