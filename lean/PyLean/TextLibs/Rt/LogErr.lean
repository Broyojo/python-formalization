import PyLean.TextLibs.Rt.LogHand

/-! When `_install_handlers` (Lib/logging/config.py:141-177) returns, and what it raises else -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Li

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)

def keyE (k : T) : E := ⟨"KeyError", k⟩
def lack (k : T) (o : Option α) : List E := match o with | none => [keyE k] | some _ => []
def bad (x : Except E α) : List E := match x with | .error e => [e] | .ok _ => []
def badLevel (c : Cfg) (sec : List (T × T)) : List E := match get (cs "level") sec with
  | none => []
  | some t => match c.lvl t with | none => [⟨"ValueError", cs "Unknown level: " ++ UnicodeObj.unicodeRepr t⟩] | some _ => []
/-- What is wrong with the section of the handler n, in the order of the look-ups: the section, the option class, the value of the class, of args and of kwargs, the call of the class, the level, the formatter if the option is not empty -/
def hErrs (c : Cfg) (o : Out) (fs : List (T × Nat)) (n : T) : List E := match c.sect (cs "handler_" ++ n) with
  | none => [keyE (cs "handler_" ++ n)]
  | some sec => match get (cs "class") sec with
    | none => [keyE (cs "class")]
    | some k => bad (o.klass k) ++ bad (o.eval ((get (cs "args") sec).getD (cs "()"))) ++ bad (o.eval ((get (cs "kwargs") sec).getD (cs "{}"))) ++
      (match o.klass k, o.eval ((get (cs "args") sec).getD (cs "()")), o.eval ((get (cs "kwargs") sec).getD (cs "{}")) with | .ok k, .ok a, .ok w => bad (o.make k a w) | _, _, _ => []) ++
      badLevel c sec ++ (if (get (cs "formatter") sec).getD [] = [] then [] else lack ((get (cs "formatter") sec).getD []) (get ((get (cs "formatter") sec).getD []) fs))
/-- A target that no handler of the list has as its name; only for a MemoryHandler, and not for an empty option -/
def tErrs (c : Cfg) (o : Out) (all : List T) (n : T) : List E := match c.sect (cs "handler_" ++ n) with
  | none => []
  | some sec => match get (cs "class") sec, get (cs "target") sec with
    | some k, some t => if (match o.klass k with | .ok k => o.mem k | _ => false) = true ∧ t ≠ [] ∧ t ∉ all then [keyE t] else []
    | _, _ => []
/-- All that is wrong with a configuration, in the order in which the function comes to it: the sections of the handlers one after the other, and then the targets -/
def allErrs (c : Cfg) (o : Out) (fs : List (T × Nat)) : List E := match c.sect (cs "handlers") with
  | none => [keyE (cs "handlers")]
  | some sec => match get (cs "keys") sec with
    | none => [keyE (cs "keys")]
    | some t => if t = [] then [] else (names t).flatMap (hErrs c o fs) ++ (names t).flatMap (tErrs c o (names t))
abbrev InstH := Cfg → Out → List (T × Nat) → Except E (List (T × Nat) × List Hd)
/-- `_install_handlers`: the first thing that is wrong is raised; if nothing is, the call returns the handlers as in `InstallHandlersIs`. -/
def HandlersLaw (f : InstH) : Prop := (∀ c o fs e, f c o fs = .error e ↔ (allErrs c o fs).head? = some e) ∧
  ∀ (c : Cfg) (o : Out) (fs d : List (T × Nat)) (hp : List Hd), f c o fs = .ok (d, hp) →
  ∃ sec t, c.sect (cs "handlers") = some sec ∧ get (cs "keys") sec = some t ∧ (t = [] → d = [] ∧ hp = []) ∧
    (t ≠ [] → ∃ ss, All2 (ReadsH c o fs) (names t) ss ∧ hp = made d (names t) ss ∧ (∀ x ∈ ss, ∀ u, x.target = some u → get u d ≠ none) ∧ ∀ n, get n d = lastAt n 0 (names t))

/-! ### Proof -/
/-- `x` raises the first of l, and returns if l is empty. -/
def Out1 (x : Except E α) (l : List E) : Prop := match l.head? with | some e => x = .error e | none => ∃ a, x = .ok a
theorem out_ok (a : α) : Out1 (.ok a : Except E α) [] := ⟨a, rfl⟩
theorem out_bind {x : Except E α} {f : α → Except E β} {l m : List E} (h : Out1 x l) (g : ∀ a, x = .ok a → Out1 (f a) m) : Out1 (x >>= f) (l ++ m) := by
  cases l with
  | cons e r => have h : x = .error e := h; subst h; exact rfl
  | nil => obtain ⟨a, rfl⟩ := h; exact g a rfl
theorem out_key (k : T) (o : Option α) : Out1 (key k o) (lack k o) := by cases o; exact rfl; exact ⟨_, rfl⟩
theorem out_bad (x : Except E α) : Out1 x (bad x) := by cases x; exact rfl; exact ⟨_, rfl⟩
theorem out_level (c : Cfg) (sec : List (T × T)) : Out1 (levelOf c sec) (badLevel c sec) := by
  unfold levelOf badLevel checkLevel
  cases get (cs "level") sec with
  | none => exact ⟨_, rfl⟩
  | some t => simp only []; cases c.lvl t; exact rfl; exact ⟨_, rfl⟩
theorem out_fmt (fs : List (T × Nat)) (t : T) : Out1 (fmtOf fs t) (if t = [] then [] else lack t (get t fs)) := by
  unfold fmtOf
  by_cases h : t = []
  · subst h; exact ⟨_, rfl⟩
  · rw [if_pos (by simpa using h), if_neg h]; cases get t fs; exact rfl; exact ⟨_, rfl⟩
theorem key_bind (k : T) (v : α) (f : α → Except E β) : (key k (some v) >>= f) = f v := rfl
theorem oneH_out (c : Cfg) (o : Out) (fs : List (T × Nat)) (n : T) (s : Loop) : Out1 (oneH c o fs n s) (hErrs c o fs n) := by
  unfold oneH hErrs
  cases h1 : c.sect (cs "handler_" ++ n) with
  | none => exact rfl
  | some sec =>
  rw [key_bind]; dsimp only
  generalize h2 : get (cs "class") sec = g
  cases g with
  | none => exact rfl
  | some k =>
  simp only [List.append_assoc]
  rw [key_bind]
  refine out_bind (out_bad (o.klass k)) fun a ha => out_bind (out_bad _) fun b hb => out_bind (out_bad _) fun w hw => ?_
  simp only [ha, hb, hw]
  refine out_bind (out_bad (o.make a b w)) fun _ _ => out_bind (out_level c sec) fun l _ => ?_
  have := out_bind (out_fmt fs ((get (cs "formatter") sec).getD [])) (m := []) (f := fun f => (pure (s.1 ++ [⟨a, b, w, n, l, f, none⟩], (if o.mem a = true then (if ((get (cs "target") sec).getD []).length ≠ 0 then s.2.1 ++ [(s.1.length, (get (cs "target") sec).getD [])] else s.2.1) else s.2.1), dput n s.1.length s.2.2) : Except E Loop)) fun f _ => ⟨_, rfl⟩
  rw [List.append_nil] at this; exact this
theorem allH_out (c : Cfg) (o : Out) (fs : List (T × Nat)) (l : List T) (s : Loop) : Out1 (allH c o fs l s) (l.flatMap (hErrs c o fs)) := by
  induction l generalizing s with
  | nil => exact ⟨_, rfl⟩
  | cons n r ih =>
    rw [List.flatMap_cons]
    have := out_bind (oneH_out c o fs n s) (f := allH c o fs r) fun a _ => ih a
    have e : allH c o fs (n :: r) s = (oneH c o fs n s >>= allH c o fs r) := by
      rw [allH]; cases oneH c o fs n s <;> rfl
    rw [e]; exact this
theorem fix_out (c : Cfg) (o : Out) (fs d : List (T × Nat)) (all : List T) (hd : ∀ t, get t d = none ↔ t ∉ all) (l : List T) (ss : List HSec) (hl : All2 (ReadsH c o fs) l ss) (k : Nat) (hp : List Hd) :
    Out1 (fix d (fixes k ss) hp) (l.flatMap (tErrs c o all)) := by
  induction hl generalizing k hp with
  | nil => exact ⟨_, rfl⟩
  | @cons n x r l' hx _ ih =>
    rw [List.flatMap_cons]
    obtain ⟨sec, kl, h1, h2, h3, _, _, _, _, _, _, h4⟩ := hx
    have te : tErrs c o all n = match x.target with | some t => (if t ∈ all then [] else [keyE t]) | none => [] := by
      unfold tErrs; rw [h1, h4]; simp only [h2, h3]
      cases ht : get (cs "target") sec with
      | none => simp
      | some t =>
        simp only [Option.getD_some]
        by_cases m : o.mem x.cls = true <;> by_cases e : t = [] <;> by_cases i : t ∈ all <;> simp [m, e, i, h3]
    rw [te]
    unfold fixes
    cases ht : x.target with
    | none => exact ih (k + 1) hp
    | some t =>
      simp only [List.singleton_append, fix]
      by_cases i : t ∈ all
      · rw [if_pos i]
        cases g : get t d with
        | none => exact absurd i ((hd t).1 g)
        | some v => exact ih (k + 1) _
      · rw [if_neg i, (hd t).2 i]; exact rfl
theorem lastAt_none (n : T) (k : Nat) (l : List T) : lastAt n k l = none ↔ n ∉ l := by
  induction l generalizing k with
  | nil => simp [lastAt]
  | cons m r ih =>
    unfold lastAt
    cases h : lastAt n (k + 1) r with
    | some i => have : n ∈ r := Decidable.by_contra fun q => by rw [(ih (k + 1)).2 q] at h; cases h
                simp [this]
    | none => have := (ih (k + 1)).1 h
              by_cases e : m = n
              · simp [e]
              · simp [e, this, Ne.symm e]
theorem install_out (c : Cfg) (o : Out) (fs : List (T × Nat)) : Out1 (installHandlers c o fs) (allErrs c o fs) := by
  unfold installHandlers allErrs
  cases h1 : c.sect (cs "handlers") with
  | none => exact rfl
  | some sec =>
  rw [key_bind]; dsimp only
  generalize h2 : get (cs "keys") sec = g
  cases g with
  | none => exact rfl
  | some t =>
  rw [key_bind]; dsimp only
  by_cases ht : t = []
  · subst ht; exact ⟨_, rfl⟩
  · rw [if_neg (by simpa using ht), if_neg ht]
    refine out_bind (allH_out c o fs (names t) ([], [], [])) fun s hs => ?_
    obtain ⟨ss, h5, rfl⟩ := allH_ok _ _ _ _ _ _ hs
    have := out_bind (fix_out c o fs (puts 0 (names t) []) (names t) (fun u => by rw [puts_get]; rw [← lastAt_none u 0 (names t)]; cases lastAt u 0 (names t) <;> simp [get]) (names t) ss h5 0 (raw (names t) ss)) (m := []) (f := fun hp => (pure (puts 0 (names t) [], hp) : Except E _)) fun hp _ => ⟨_, rfl⟩
    rw [List.append_nil] at this; exact this
theorem handlersLaw_proven : HandlersLaw installHandlers := by
  refine ⟨fun c o fs e => ?_, installHandlersIs_proven⟩
  have h := install_out c o fs
  unfold Out1 at h
  cases q : (allErrs c o fs).head? with
  | some x => rw [q] at h; rw [show installHandlers c o fs = .error x from h]; simp
  | none => rw [q] at h; obtain ⟨a, h⟩ := h; rw [h]; simp

/-! ### Wrong functions -/
def oneCfg (sects : List (T × List (T × T))) : Cfg := ⟨fun n => get n sects, fun t => if t = cs "INFO" then some 20 else none, fun _ => .error ⟨"ValueError", cs "no int"⟩⟩
/-- Class k is a MemoryHandler; everything has the value 0. -/
def outAll (m : Bool) : Out := ⟨fun _ => .ok 0, fun _ => .ok 0, fun _ _ _ => .ok (), fun _ => m⟩
/-- keys=x,y; x has the target y and an empty formatter -/
def twoHands : Cfg := oneCfg [(cs "handlers", [(cs "keys", cs "x,y")]), (cs "handler_x", [(cs "class", cs "C"), (cs "target", cs "y"), (cs "formatter", [])]), (cs "handler_y", [(cs "class", cs "C")])]
theorem hands_part {f : InstH} (H : HandlersLaw f) (m : Bool) : (f twoHands (outAll m) []).toOption ≠ none := fun q => by
  cases e : f twoHands (outAll m) [] with
  | ok a => rw [e] at q; cases q
  | error x => have := (H.1 twoHands (outAll m) [] x).1 e; rw [show allErrs twoHands (outAll m) [] = [] by cases m <;> decide] at this; cases this
/-- it always raises -/
theorem instH_wrong1 (e : E) : ¬ HandlersLaw fun _ _ _ => .error e := fun H => hands_part H false rfl
/-- a target that comes later raises KeyError: the handlers so far are asked -/
def earlyTarget : InstH := fun c o fs => do
  let sec ← key (cs "handlers") (c.sect (cs "handlers"))
  let hlist ← key (cs "keys") (get (cs "keys") sec)
  if hlist.length = 0 then return ([], [])
  let s ← (names hlist).foldlM (fun (s : Loop) h => do let s ← oneH c o fs h s; let hp ← fix s.2.2 s.2.1 s.1; return (hp, [], s.2.2)) ([], [], [])
  return (s.2.2, s.1)
theorem instH_wrong2 : ¬ HandlersLaw earlyTarget := fun H => hands_part H true (by decide)
/-- an empty formatter is looked up too -/
theorem instH_wrong3 : ¬ HandlersLaw fun c o fs => match c.sect (cs "handler_x") with
    | some sec => (match get (cs "formatter") sec with | some t => key t (get t fs) >>= fun _ => installHandlers c o fs | none => installHandlers c o fs)
    | none => installHandlers c o fs := fun H => hands_part H false (by decide)
/-- the target is set, and asked for, whatever the class is -/
theorem instH_wrong4 : ¬ HandlersLaw fun c o fs => installHandlers c { o with mem := fun _ => true } fs := fun H => by
  have e : ∃ x, installHandlers (oneCfg [(cs "handlers", [(cs "keys", cs "x")]), (cs "handler_x", [(cs "class", cs "C"), (cs "target", cs "q")])]) { outAll false with mem := fun _ => true } [] = .error x := ⟨_, rfl⟩
  obtain ⟨x, e⟩ := e
  have := (H.1 _ (outAll false) [] x).1 e; rw [show allErrs _ (outAll false) [] = [] by decide] at this; cases this
/-- the formatter is looked up before the class -/
theorem instH_wrong5 : ¬ HandlersLaw fun c o fs => match c.sect (cs "handler_x") with
    | some sec => fmtOf fs ((get (cs "formatter") sec).getD []) >>= fun _ => installHandlers c o fs
    | none => installHandlers c o fs := fun H => by
  have := (H.1 (oneCfg [(cs "handlers", [(cs "keys", cs "x")]), (cs "handler_x", [(cs "formatter", cs "q")])]) (outAll false) [] (keyE (cs "q"))).1 rfl
  revert this; decide
end PyLean.TextLibs.Rt.Li
