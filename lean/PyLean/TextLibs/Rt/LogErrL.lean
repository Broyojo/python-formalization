import PyLean.TextLibs.Rt.LogErr

/-! When `_install_loggers` (Lib/logging/config.py:202-285) returns, and what it raises else -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Li

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)

/-- The option handlers of a section: it must be there, and then each name in it, in their order, unless it is empty -/
def hsErrs (hs : List (T × Nat)) (sec : List (T × T)) : List E := match get (cs "handlers") sec with
  | none => [keyE (cs "handlers")]
  | some t => if t = [] then [] else (names t).flatMap fun n => lack n (get n hs)
/-- What is wrong with the section of the logger n, in the order of the look-ups: the section, qualname, int(propagate), the level, the handlers -/
def lErrs (c : Cfg) (hs : List (T × Nat)) (n : T) : List E := match c.sect (cs "logger_" ++ n) with
  | none => [keyE (cs "logger_" ++ n)]
  | some sec => match get (cs "qualname") sec with
    | none => [keyE (cs "qualname")]
    | some _ => (match get (cs "propagate") sec with
        | none => []
        | some t => bad (c.int t)) ++ badLevel c sec ++ hsErrs hs sec
/-- What comes before the first change: the section loggers, its keys, root among them, the section logger_root, its level -/
def headErrs (c : Cfg) : List E := match c.sect (cs "loggers") with
  | none => [keyE (cs "loggers")]
  | some sec => match get (cs "keys") sec with
    | none => [keyE (cs "keys")]
    | some t => if cs "root" ∉ names t then [⟨"ValueError", cs "list.remove(x): x not in list"⟩] else match c.sect (cs "logger_root") with
      | none => [keyE (cs "logger_root")]
      | some rs => badLevel c rs
/-- Then the handlers of the root, and the other loggers one after the other -/
def restErrs (c : Cfg) (hs : List (T × Nat)) : List E :=
  (match c.sect (cs "logger_root") with | some rs => hsErrs hs rs | none => []) ++
  (match (c.sect (cs "loggers")).bind (get (cs "keys")) with | some t => ((names t).erase (cs "root")).flatMap (lErrs c hs) | none => [])
abbrev InstL := Cfg → List (T × Nat) → Int → Reg → Rn Unit
open Classical in
/-- `_install_loggers`: the first thing that is wrong is raised, and what is wrong before the root is changed leaves all loggers as they were; if nothing is wrong the call returns, and the loggers are as in `InstallLoggersIs`. -/
def LoggersLaw (f : InstL) : Prop := (∀ c hs de s e, (f c hs de s).1 = .error e ↔ (headErrs c ++ restErrs c hs).head? = some e) ∧
  (∀ c hs de s e, (headErrs c).head? = some e → f c hs de s = (.error e, s)) ∧
  ∀ (c : Cfg) (hs : List (T × Nat)) (de : Int) (s s' : Reg), (s.dict.map (·.1)).Nodup → f c hs de s = (.ok (), s') →
  ∃ (sec : List (T × T)) (t : T) (rt : Sec) (secs : List Sec), c.sect (cs "loggers") = some sec ∧ get (cs "keys") sec = some t ∧ cs "root" ∈ names t ∧
    (∃ rs h, c.sect (cs "logger_root") = some rs ∧ get (cs "handlers") rs = some h ∧
      (match get (cs "level") rs with | none => rt.level = none | some t => rt.level = c.lvl t ∧ rt.level ≠ none) ∧
      (if h = [] then rt.hands = [] else (names h).map (get · hs) = rt.hands.map some)) ∧
    All2 (Reads c hs) ((names t).erase (cs "root")) secs ∧
    ((∀ x ∈ secs, who x.qual = some x.qual) →
    s'.root = ⟨rt.level.getD s.root.level, once rt.hands, s.root.propagate, s.root.disabled⟩ ∧
    (∀ x ∈ secs, get x.qual s'.dict = some (some (((secs.filter fun y => y.qual = x.qual).foldl (fun l y => y.on l)) (((get x.qual s.dict).getD none).getD {})))) ∧
    (∀ n o, (∀ x ∈ secs, x.qual ≠ n) → get n s.dict = some o →
      get n s'.dict = some (o.map fun l =>
        if (∃ x ∈ secs, x.qual ∈ s.dict.map (·.1) ∧ Below x.qual n) then ⟨0, [], 1, l.disabled⟩ else { l with disabled := de })) ∧
    (∀ n, (∀ x ∈ secs, x.qual ≠ n) → n ∉ s.dict.map (·.1) → get n s'.dict = none ∨ (get n s'.dict = some none ∧ ∃ x ∈ secs, Below n x.qual)))

/-! ### Proof -/
theorem out_bnd {r : Rn α} {f : α → Reg → Rn β} {l m : List E} (h : Out1 r.1 l) (g : ∀ a s, r = (.ok a, s) → Out1 (f a s).1 m) : Out1 (bnd r f).1 (l ++ m) := by
  obtain ⟨x, s⟩ := r
  cases l with
  | cons e r => have h : x = .error e := h; subst h; exact rfl
  | nil => obtain ⟨a, h⟩ := h; have h : x = .ok a := h; subst h; exact g a s rfl
theorem out_setLvl (c : Cfg) (q : Option T) (sec : List (T × T)) (s : Reg) : Out1 (setLvl c q sec s).1 (badLevel c sec) := by
  unfold setLvl badLevel checkLevel
  cases get (cs "level") sec with
  | none => exact ⟨_, rfl⟩
  | some t => dsimp only; cases c.lvl t; exact rfl; exact ⟨_, rfl⟩
theorem out_addAll (hs : List (T × Nat)) (q : Option T) (l : List T) (s : Reg) : Out1 (addAll hs q l s).1 (l.flatMap fun n => lack n (get n hs)) := by
  induction l generalizing s with
  | nil => exact ⟨_, rfl⟩
  | cons n r ih =>
    rw [List.flatMap_cons]; unfold addAll
    cases get n hs with
    | none => exact rfl
    | some h => exact ih _
theorem out_setHs (hs : List (T × Nat)) (q : Option T) (sec : List (T × T)) (s : Reg) : Out1 (setHs hs q sec s).1 (hsErrs hs sec) := by
  unfold setHs hsErrs
  cases get (cs "handlers") sec with
  | none => exact rfl
  | some t =>
    show Out1 (if t.length ≠ 0 then addAll hs q (names t) s else (.ok (), s)).1 (if t = [] then [] else _)
    by_cases h : t = []
    · subst h; exact ⟨_, rfl⟩
    · rw [if_pos (by simpa using h), if_neg h]; exact out_addAll hs q _ s
theorem out_one (c : Cfg) (hs : List (T × Nat)) (log : T) (ex ch : List T) (s : Reg) : Out1 (one c hs log ex ch s).1 (lErrs c hs log) := by
  unfold one lErrs
  generalize c.sect (cs "logger_" ++ log) = g
  cases g with
  | none => exact rfl
  | some sec =>
  simp only [key, lft, bnd_ok]
  generalize get (cs "qualname") sec = g
  cases g with
  | none => exact rfl
  | some qn =>
  simp only [key, lft, bnd_ok, List.append_assoc]
  refine out_bnd ?_ fun pr s1 _ => out_bnd (out_setLvl c _ sec _) fun _ s2 _ => ?_
  · generalize get (cs "propagate") sec = g
    cases g with
    | none => exact ⟨_, rfl⟩
    | some t => exact out_bad _
  · have := out_bnd (out_setHs hs (who qn) sec (upd (who qn) (fun l => { l with disabled := 0 }) (upd (who qn) (fun l => { l with propagate := pr }) (clear (who qn) s2)))) (m := []) (f := fun _ s => ((.ok (if qn ∈ ex then ex.erase qn else ex, if qn ∈ ex then ch ++ kidsFrom (qn ++ [46]) (ex.drop (ex.idxOf qn + 1)) else ch), s) : Rn (List T × List T))) fun _ _ _ => ⟨_, rfl⟩
    rw [List.append_nil] at this; exact this
theorem out_each (c : Cfg) (hs : List (T × Nat)) (l : List T) (ex ch : List T) (s : Reg) : Out1 (each c hs l ex ch s).1 (l.flatMap (lErrs c hs)) := by
  induction l generalizing ex ch s with
  | nil => exact ⟨_, rfl⟩
  | cons n r ih => rw [List.flatMap_cons]; exact out_bnd (out_one c hs n ex ch s) fun p s1 _ => ih _ _ _
theorem who_or (q : T) : who q = none ∨ who q = some q := by unfold who; split; exact .inl rfl; exact .inr rfl
theorem upd_keeps (q : Option T) (f : Lgr → Lgr) (s : Reg) (n : T) (h : get n s.dict ≠ none) : get n (upd q f s).dict ≠ none := by
  cases q with
  | none => exact h
  | some q => rw [upd_get]; split; · cases e : get n s.dict with
                                    | none => exact absurd e h
                                    | some _ => simp
              exact h
theorem getLogger_keeps (q : T) (s : Reg) (n : T) (h : get n s.dict ≠ none) : get n (getLogger q s).dict ≠ none := by
  rcases who_or q with w | w
  · unfold getLogger; rw [if_pos w]; exact h
  · have g := getLogger_get q w s n
    by_cases e : q = n
    · rw [g.1 e]; simp
    · rcases g.2 e with x | ⟨x, _⟩
      · rw [x]; exact h
      · exact absurd x h
theorem act_keeps (secs : List Sec) (p : (List T × List T) × Reg) (h : ∀ n ∈ p.1.1, get n p.2.dict ≠ none) : ∀ n ∈ (secs.foldl act p).1.1, get n (secs.foldl act p).2.dict ≠ none := by
  induction secs generalizing p with
  | nil => exact h
  | cons x r ih =>
    rw [List.foldl_cons]
    exact ih _ fun n hn => upd_keeps _ _ _ _ (getLogger_keeps _ _ _ (h n (List.mem_of_mem_erase hn)))
theorem out_handle (ch : List T) (de : Int) (ex : List T) (s : Reg) (h : ∀ n ∈ ex, get n s.dict ≠ none) : Out1 (handleExisting ch de ex s).1 [] := by
  induction ex generalizing s with
  | nil => exact ⟨_, rfl⟩
  | cons a r ih =>
    unfold handleExisting
    cases e : get a s.dict with
    | none => exact absurd e (h a (.head _))
    | some o => dsimp only; exact ih _ fun n hn => by split <;> exact upd_keeps _ _ _ _ (h n (.tail _ hn))
theorem head_part (c : Cfg) (hs : List (T × Nat)) (de : Int) (s : Reg) (e : E) (h : (headErrs c).head? = some e) : installLoggers c hs de s = (.error e, s) := by
  unfold headErrs at h; unfold installLoggers
  generalize c.sect (cs "loggers") = g at h
  cases g with
  | none => cases h; rfl
  | some sec =>
  simp only [key, lft, bnd_ok] at h ⊢
  generalize get (cs "keys") sec = g at h
  cases g with
  | none => cases h; rfl
  | some t =>
  simp only [key, lft, bnd_ok] at h ⊢
  by_cases r : cs "root" ∉ names t
  · rw [if_pos r] at h ⊢; cases h; rfl
  · rw [if_neg r] at h ⊢
    generalize c.sect (cs "logger_root") = g at h
    cases g with
    | none => cases h; rfl
    | some rs =>
    simp only [key, lft, bnd_ok] at h ⊢
    unfold badLevel at h; unfold setLvl checkLevel
    cases l : get (cs "level") rs with
    | none => rw [l] at h; cases h
    | some t =>
      rw [l] at h; dsimp only at h ⊢
      cases l2 : c.lvl t with
      | none => rw [l2] at h; cases h; rfl
      | some v => rw [l2] at h; cases h
theorem installL_out (c : Cfg) (hs : List (T × Nat)) (de : Int) (s : Reg) : Out1 (installLoggers c hs de s).1 (headErrs c ++ restErrs c hs) := by
  cases q : (headErrs c).head? with
  | some e =>
    rw [head_part c hs de s e q]
    cases w : headErrs c with
    | nil => rw [w] at q; cases q
    | cons a r => rw [w] at q; cases q; exact rfl
  | none =>
    have w : headErrs c = [] := List.head?_eq_none_iff.1 q
    rw [w, List.nil_append]
    unfold headErrs at w; unfold installLoggers restErrs
    generalize c.sect (cs "loggers") = g at w
    cases g with
    | none => cases w
    | some sec =>
    simp only [key, lft, bnd_ok, Option.bind_some] at w ⊢
    generalize get (cs "keys") sec = g at w
    cases g with
    | none => cases w
    | some t =>
    simp only [key, lft, bnd_ok] at w ⊢
    by_cases r : cs "root" ∉ names t
    · rw [if_pos r] at w; cases w
    · rw [if_neg r] at w ⊢
      generalize c.sect (cs "logger_root") = g at w
      cases g with
      | none => cases w
      | some rs =>
      simp only [key, lft, bnd_ok] at w ⊢
      have o1 := out_setLvl c none rs s
      rw [w] at o1
      refine out_bnd (l := []) o1 fun _ s1 e1 => out_bnd (out_setHs hs none rs _) fun _ s2 e2 => ?_
      have := out_bnd (out_each c hs ((names t).erase (cs "root")) (sorted (s2.dict.map (·.1))) [] s2) (m := []) (f := fun p s => handleExisting p.2 de p.1 s) fun p s3 e3 => by
        obtain ⟨secs, _, h4⟩ := each_ok _ _ _ _ _ _ _ _ e3
        have mem : ∀ n, n ∈ sorted (s2.dict.map (·.1)) → n ∈ s2.dict.map (·.1) := fun n h => (List.mergeSort_perm _ _).mem_iff.1 h
        have k := act_keeps secs ((sorted (s2.dict.map (·.1)), []), s2) fun n hn => fun z => (get_none n _).1 z (mem n hn)
        rw [← h4] at k
        exact out_handle _ _ _ _ k
      rw [List.append_nil] at this; exact this
theorem loggersLaw_proven : LoggersLaw installLoggers := by
  refine ⟨fun c hs de s e => ?_, head_part, installLoggersIs_proven⟩
  have h := installL_out c hs de s
  unfold Out1 at h
  cases q : (headErrs c ++ restErrs c hs).head? with
  | some x => rw [q] at h; rw [show (installLoggers c hs de s).1 = .error x from h]; simp
  | none => rw [q] at h; obtain ⟨a, h⟩ := h; rw [h]; simp

/-! ### Wrong functions -/
/-- keys=root,a; a has neither level nor propagate; the root has the handler x -/
def plainCfg : Cfg := oneCfg [(cs "loggers", [(cs "keys", cs "root, a")]), (cs "logger_root", [(cs "handlers", cs "x")]), (cs "logger_a", [(cs "qualname", cs "p"), (cs "handlers", [])])]
theorem plain_ok {f : InstL} (H : LoggersLaw f) : (f plainCfg [(cs "x", 0)] 1 ⟨{}, []⟩).1.toOption ≠ none := fun q => by
  cases e : (f plainCfg [(cs "x", 0)] 1 ⟨{}, []⟩).1 with
  | ok a => rw [e] at q; cases q
  | error x => have := (H.1 plainCfg [(cs "x", 0)] 1 ⟨{}, []⟩ x).1 e; rw [show headErrs plainCfg ++ restErrs plainCfg [(cs "x", 0)] = [] by decide] at this; cases this
/-- it always raises -/
theorem instL_wrong1 (e : E) : ¬ LoggersLaw fun _ _ _ s => (.error e, s) := fun H => plain_ok H rfl
/-- an option level that is missing raises KeyError -/
theorem instL_wrong2 : ¬ LoggersLaw fun c hs de s => match c.sect (cs "logger_a") with
    | some sec => bnd (lft (key (cs "level") (get (cs "level") sec)) s) fun _ s => installLoggers c hs de s
    | none => installLoggers c hs de s := fun H => plain_ok H (by decide)
/-- an option propagate that is missing raises KeyError -/
theorem instL_wrong3 : ¬ LoggersLaw fun c hs de s => match c.sect (cs "logger_a") with
    | some sec => bnd (lft (key (cs "propagate") (get (cs "propagate") sec)) s) fun _ s => installLoggers c hs de s
    | none => installLoggers c hs de s := fun H => plain_ok H (by decide)
/-- the handlers of the root are removed before its section is read -/
theorem instL_wrong4 : ¬ LoggersLaw fun c hs de s => installLoggers c hs de (clear none s) := fun H => by
  have := congrArg (·.2) (H.2.1 (oneCfg []) [] 1 ⟨{ handlers := [3] }, []⟩ (keyE (cs "loggers")) (by decide)); revert this; decide
/-- a handler that is not known is passed over -/
theorem instL_wrong5 : ¬ LoggersLaw fun c hs de s => match installLoggers c hs de s with | (.error e, s) => if e.cls = "KeyError" then (.ok (), s) else (.error e, s) | r => r := fun H => by
  have := congrArg (·.toOption) ((H.1 plainCfg [] 1 ⟨{}, []⟩ (keyE (cs "x"))).2 (by decide)); revert this; decide
/-- int() refuses the text q with e -/
def intCfg (q : T) (e : E) : Cfg := { oneCfg [(cs "loggers", [(cs "keys", cs "root, a")]), (cs "logger_root", [(cs "handlers", [])]), (cs "logger_a", [(cs "qualname", cs "p"), (cs "propagate", q), (cs "handlers", [])])] with int := fun _ => .error e }
/-- the whole repr of a propagate that is no number, for every text (the function of the note) -/
theorem instL_wrong6 : ¬ LoggersLaw fun c hs de s => match installLoggers c hs de s, (c.sect (cs "logger_a")).bind (get (cs "propagate")) with
    | (.error e, s), some t => if e.cls = "ValueError" then (.error ⟨"ValueError", cs "invalid literal for int() with base 10: " ++ UnicodeObj.unicodeRepr t⟩, s) else (.error e, s)
    | r, _ => r := fun H => by
  have := congrArg (fun x => match x with | .error e => e.arg | .ok _ => []) ((H.1 (intCfg (cs "11") ⟨"ValueError", cs "Exceeds the limit"⟩) [] 1 ⟨{}, []⟩ ⟨"ValueError", cs "Exceeds the limit"⟩).2 (by decide))
  revert this; decide
end PyLean.TextLibs.Rt.Li
