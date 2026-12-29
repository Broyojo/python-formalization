import PyLean.TextLibs.Ut.Raises

/-! Lib/unittest/case.py: the contexts of assertWarns and _assertNotWarns (:288-380), with their laws. `c` is the name of the class of the context. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### __enter__ (:296-305) -/
/-- `for v in ...: if getattr(v, '__warningregistry__', None): v.__warningregistry__ = {}` -/
def pristine : List V → M V
  | [] => return .none
  | v :: l => do if (← truthM (← getOr v "__warningregistry__" .none)) = true then do let _ ← setV v "__warningregistry__" (← newM 0 (.dict .nil)); pristine l else pristine l
def warnsEnter (c : T) : M V := do
  let l ← listU (← call "sys.modules.values")
  let _ ← pristine l
  set "self.warnings_manager" (← call "warnings.catch_warnings" [] [(cs "record", .bool true)])
  set "self.warnings" (← callV (← readP (← sf c "warnings_manager") "__enter__"))
  let _ ← call "warnings.simplefilter" [st "always"]
  return me
def Pristine {β : Type} (w : World) (y : R β) (K : S → Prop) : List V → S → Prop
  | [], s => K s
  | v :: l, s => GetOr v "__warningregistry__" .none w s y fun r s => Truth r w s y fun b s => (b = true → Put v "__warningregistry__" (newV s 0 (.dict .nil)) w s y fun s => Pristine w y K l s) ∧ (¬b = true → Pristine w y K l s)
theorem pristine_iff {β : Type} {w} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : ∀ l s, Pristine w y K l s ↔ y = Then (pristine l w s) k
  | [], s => h _ s
  | v :: l, s => by
    unfold Pristine pristine; simp only [bind_run, ite_run, newM_run, then_ok, then_then, then_ite]
    exact getOr_iff fun _ _ => truth_iff fun _ _ => if_iff (put_iff fun _ _ => pristine_iff h l _) (pristine_iff h l _)
def WarnsEnterAt (c : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sys.modules.values" [] s) y fun v s => IsList v s y fun l => Pristine w y (fun s => On (w.ask "warnings.catch_warnings" [] s [(cs "record", .bool true)]) y fun m s =>
  Self (s.put [(cs "self.warnings_manager", m)]) c "warnings_manager" y fun m' => ReadP m' "__enter__" w (s.put [(cs "self.warnings_manager", m)]) y fun f s => Called f [] [] w s y fun l s =>
    On (w.ask "warnings.simplefilter" [.str (cs "always")] (s.put [(cs "self.warnings", l)])) y fun _ s => y = (.ok (.meth (cs "self")), s)) l s
theorem warnsEnter_iff {c w s y} : WarnsEnterAt c w s y ↔ y = warnsEnter c w s := by
  unfold warnsEnter WarnsEnterAt; simp only [bind_run, then_then, pure_run, ask_run, set_run, then_ok, st, me]
  exact on_iff fun _ _ => list_iff fun _ => pristine_iff (fun _ _ => on_iff fun _ _ => self_iff fun _ => readP_iff fun _ _ => called_iff fun _ _ => on_iff fun _ _ => Iff.rfl) _ _

/-! ### __exit__ (:307-364) -/
def matchesText (c : T) (v : V) : M Bool := do
  if (← sf c "expected_regex") = .none then return true
  else do
    let f ← readP (← sf c "expected_regex") "search"
    let t ← strM v
    truthM (← callV f [.str t])
/-- The first loop (:320-339): the first warning of the class, whether one matched, and those that did not. The one that matched first is kept with its place. -/
def scan (c : T) : List V → V → Bool → List V → M (V × Bool × List V)
  | [], first, matched, non => return (first, matched, non)
  | m :: l, first, matched, non => do
    let v ← readP m "message"
    if (← truthM (← call "isinstance" [v, ← sf c "expected"])) = false then scan c l first matched (non ++ [m])
    else if (← matchesText c v) = false then scan c l (if first = .none then v else first) matched (non ++ [m])
    else if matched = true then scan c l (if first = .none then v else first) matched non
    else do
      set "self.warning" v
      set "self.filename" (← readP m "filename")
      set "self.lineno" (← readP m "lineno")
      scan c l (if first = .none then v else first) true non
/-- The two dicts for a warning (:341-352): that of the module, if this is known, and its registry -/
def registryOf (module : V) : M (V × V) := do
  if module = .none then return (.none, .none)
  else do
    match ← tryO (do call "vars" [← call "sys.modules[]" [module]]) ["KeyError", "TypeError"] with
    | none => return (.none, .none)
    | some g => do return (g, ← callV (← readP g "setdefault") [st "__warningregistry__", .dict .nil])
/-- The second loop (:340-357): each of the others is given once more. -/
def again : List V → M V
  | [] => return .none
  | m :: l => do
    let module ← readP m "module"
    let (g, r) ← registryOf module
    let a ← readP m "message"
    let b ← readP m "category"
    let d ← readP m "filename"
    let e ← readP m "lineno"
    let _ ← call "warnings.warn_explicit" [a, b, d, e] [(cs "module", module), (cs "registry", r), (cs "module_globals", g), (cs "source", ← readP m "source")]
    again l
/-- The failure (:360-370) -/
def notWarned (c : T) (name first : V) : M V := do
  let _ ← (if first = .none then return .none else do noMatch (← sf c "expected_regex") first : M V)
  let _ ← notDone c "not triggered" name
  return .none
def managerExit (c : T) (type value tb : V) : M V := do callV (← readP (← sf c "warnings_manager") "__exit__") [type, value, tb]
def warnsExit (c : T) (type value tb : V) : M V := do
  let _ ← managerExit c type value tb
  if type ≠ .none then return .none
  else do
    let name ← expectedName c
    let l ← listU (← sf c "warnings")
    let (first, matched, non) ← scan c l .none false []
    let _ ← again non
    if matched = true then return .none else notWarned c name first
def anyTriggered (c : T) (name : V) : List V → M V
  | [] => return .none
  | m :: l => do
    let v ← readP m "message"
    if (← truthM (← call "isinstance" [v, ← sf c "expected"])) = true then do
      let _ ← call "self._raiseFailure" [.str ((← shown name) ++ cs " triggered")]
      anyTriggered c name l
    else anyTriggered c name l
def notWarnsExit (c : T) (type value tb : V) : M V := do
  let _ ← managerExit c type value tb
  if type ≠ .none then return .none
  else do
    let name ← expectedName c
    let l ← listU (← sf c "warnings")
    anyTriggered c name l

def MatchesText {β : Type} (c : T) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Self s c "expected_regex" y fun r => (r = .none → K true s) ∧ (¬r = .none → Self s c "expected_regex" y fun r => ReadP r "search" w s y fun f s => Str v w s y fun t s => Called f [.str t] [] w s y fun m s => Truth m w s y K)
theorem matchesText_iff {β : Type} {c v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : MatchesText c v w s y K ↔ y = Then (matchesText c v w s) k := by
  unfold matchesText MatchesText; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact self_iff fun _ => if_iff (h _ _) (self_iff fun _ => readP_iff fun _ _ => str_iff fun _ _ => called_iff fun _ _ => truth_iff h)
/-- `first` is the first of the class whose message is not None, `non` those of another class or with another text, in their order. -/
def Scan {β : Type} (c : T) (w : World) (y : R β) (K : V → Bool → List V → S → Prop) : List V → V → Bool → List V → S → Prop
  | [], first, matched, non, s => K first matched non s
  | m :: l, first, matched, non, s => ReadP m "message" w s y fun v s => Self s c "expected" y fun e => On (w.ask "isinstance" [v, e] s) y fun b s => Truth b w s y fun b s =>
    (b = false → Scan c w y K l first matched (non ++ [m]) s) ∧ (¬b = false → MatchesText c v w s y fun b s =>
      (b = false → Scan c w y K l (if first = .none then v else first) matched (non ++ [m]) s) ∧ (¬b = false →
        (matched = true → Scan c w y K l (if first = .none then v else first) matched non s) ∧
        (¬matched = true → ReadP m "filename" w (s.put [(cs "self.warning", v)]) y fun f s => ReadP m "lineno" w (s.put [(cs "self.filename", f)]) y fun n s => Scan c w y K l (if first = .none then v else first) true non (s.put [(cs "self.lineno", n)]))))
theorem scan_iff {β : Type} {c w} {y : R β} {K} {k : V × Bool × List V → S → R β} (h : ∀ a b l s, K a b l s ↔ y = k (a, b, l) s) : ∀ l a b n s, Scan c w y K l a b n s ↔ y = Then (scan c l a b n w s) k
  | [], _, _, _, _ => h _ _ _ _
  | m :: l, a, b, n, s => by
    unfold Scan scan; simp only [bind_run, ite_run, then_then, then_ite, ask_run, set_run, then_ok]
    exact readP_iff fun _ _ => self_iff fun _ => on_iff fun _ _ => truth_iff fun _ _ => if_iff (scan_iff h l _ _ _ _) (matchesText_iff fun _ _ => if_iff (scan_iff h l _ _ _ _) (if_iff (scan_iff h l _ _ _ _) (readP_iff fun _ _ => readP_iff fun _ _ => scan_iff h l _ _ _ _)))
/-- K gets the globals of the module and its registry, None and None when the module is None, not in sys.modules, or None there. -/
def RegistryOf {β : Type} (module : V) (w : World) (s : S) (y : R β) (K : V → V → S → Prop) : Prop := (module = .none → K .none .none s) ∧ (¬module = .none → Or (w.ask "sys.modules[]" [module] s) ["KeyError", "TypeError"] y (fun _ s => K .none .none s) fun x s =>
  Or (w.ask "vars" [x] s) ["KeyError", "TypeError"] y (fun _ s => K .none .none s) fun g s => ReadP g "setdefault" w s y fun f s => Called f [.str (cs "__warningregistry__"), .dict .nil] [] w s y fun r s => K g r s)
theorem else_then {α β γ : Type} {r : R α} {c} {f : α → S → R β} {g : X → S → R γ} {k : β → S → R γ} : Else (Then r f) c g k = Else r c g fun a s => Else (f a s) c g k := by unfold Else; rcases r with ⟨_ | _, _⟩ <;> rfl
theorem registryOf_iff {β : Type} {m w s} {y : R β} {K} {k : V × V → S → R β} (h : ∀ a b s, K a b s ↔ y = k (a, b) s) : RegistryOf m w s y K ↔ y = Then (registryOf m w s) k := by
  unfold RegistryOf registryOf; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, ask_run, tryO_run, then_else, else_then, st]
  exact if_iff (h _ _ _) (or_iff (fun _ _ => h _ _ _) fun _ _ => or_iff (fun _ _ => h _ _ _) fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => h _ _ _)
def Again {β : Type} (w : World) (y : R β) (K : S → Prop) : List V → S → Prop
  | [], s => K s
  | m :: l, s => ReadP m "module" w s y fun module s => RegistryOf module w s y fun g r s => ReadP m "message" w s y fun a s => ReadP m "category" w s y fun b s => ReadP m "filename" w s y fun d s => ReadP m "lineno" w s y fun e s => ReadP m "source" w s y fun o s =>
    On (w.ask "warnings.warn_explicit" [a, b, d, e] s [(cs "module", module), (cs "registry", r), (cs "module_globals", g), (cs "source", o)]) y fun _ s => Again w y K l s
theorem again_iff {β : Type} {w} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : ∀ l s, Again w y K l s ↔ y = Then (again l w s) k
  | [], s => h _ s
  | m :: l, s => by
    unfold Again again; simp only [bind_run, then_then, ask_run]
    exact readP_iff fun _ _ => registryOf_iff fun _ _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => again_iff h l _
def NotWarnedAt (c : T) (name first : V) (w : World) (s : S) (y : R V) : Prop :=
  (first = .none → NotDone c " not triggered by " " not triggered" name w s y fun _ s => y = (.ok .none, s)) ∧
  (¬first = .none → Self s c "expected_regex" y fun r => NoMatch r first w s y fun _ s => NotDone c " not triggered by " " not triggered" name w s y fun _ s => y = (.ok .none, s))
theorem notWarned_iff {c n f w s y} : NotWarnedAt c n f w s y ↔ y = notWarned c n f w s := by
  unfold notWarned NotWarnedAt; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact if_iff (notDone_iff (n := "not triggered") fun _ _ => Iff.rfl) (self_iff fun _ => noMatch_iff fun _ _ => notDone_iff (n := "not triggered") fun _ _ => Iff.rfl)
def ManagerExit {β : Type} (c : T) (type value tb : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Self s c "warnings_manager" y fun m => ReadP m "__exit__" w s y fun f s => Called f [type, value, tb] [] w s y fun _ s => K s
theorem managerExit_iff {β : Type} {c a b d w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : ManagerExit c a b d w s y K ↔ y = Then (managerExit c a b d w s) k := by
  unfold managerExit ManagerExit; simp only [bind_run, then_then]; exact self_iff fun _ => readP_iff fun _ _ => called_iff h
def WarnsExitAt (c : T) (type value tb : V) (w : World) (s : S) (y : R V) : Prop := ManagerExit c type value tb w s y fun s => (type ≠ .none → y = (.ok .none, s)) ∧ (¬type ≠ .none → ExpectedName c w s y fun name s =>
  Self s c "warnings" y fun v => IsList v s y fun l => Scan c w y (fun first matched non s => Again w y (fun s => (matched = true → y = (.ok .none, s)) ∧ (¬matched = true → NotWarnedAt c name first w s y)) non s) l .none false [] s)
theorem warnsExit_iff {c a b d w s y} : WarnsExitAt c a b d w s y ↔ y = warnsExit c a b d w s := by
  unfold warnsExit WarnsExitAt; simp only [bind_run, ite_run, pure_run]
  exact managerExit_iff fun _ _ => if_iff Iff.rfl (expectedName_iff fun _ _ => self_iff fun _ => list_iff fun _ => scan_iff (fun f m n s => again_iff (K := fun s => (m = true → y = (.ok .none, s)) ∧ (¬m = true → NotWarnedAt c _ f w s y)) (k := fun _ s => if m = true then (.ok .none, s) else notWarned c _ f w s) (fun _ _ => if_iff Iff.rfl notWarned_iff) n s) _ _ _ _ _)
def AnyTriggered (c : T) (name : V) (w : World) (y : R V) : List V → S → Prop
  | [], s => y = (.ok .none, s)
  | m :: l, s => ReadP m "message" w s y fun v s => Self s c "expected" y fun e => On (w.ask "isinstance" [v, e] s) y fun b s => Truth b w s y fun b s =>
    (b = true → Shown name w s y fun n s => On (w.ask "self._raiseFailure" [.str (n ++ cs " triggered")] s) y fun _ s => AnyTriggered c name w y l s) ∧ (¬b = true → AnyTriggered c name w y l s)
theorem anyTriggered_iff {c n w y} : ∀ l s, AnyTriggered c n w y l s ↔ y = anyTriggered c n l w s
  | [], _ => Iff.rfl
  | m :: l, s => by
    unfold AnyTriggered anyTriggered; simp only [bind_run, ite_run, then_then, ask_run]
    exact readP_iff fun _ _ => self_iff fun _ => on_iff fun _ _ => truth_iff fun _ _ => if_iff (shown_iff fun _ _ => on_iff fun _ _ => anyTriggered_iff l _) (anyTriggered_iff l _)
def NotWarnsExitAt (c : T) (type value tb : V) (w : World) (s : S) (y : R V) : Prop := ManagerExit c type value tb w s y fun s => (type ≠ .none → y = (.ok .none, s)) ∧ (¬type ≠ .none → ExpectedName c w s y fun name s =>
  Self s c "warnings" y fun v => IsList v s y fun l => AnyTriggered c name w y l s)
theorem notWarnsExit_iff {c a b d w s y} : NotWarnsExitAt c a b d w s y ↔ y = notWarnsExit c a b d w s := by
  unfold notWarnsExit NotWarnsExitAt; simp only [bind_run, ite_run, pure_run]
  exact managerExit_iff fun _ _ => if_iff Iff.rfl (expectedName_iff fun _ _ => self_iff fun _ => list_iff fun _ => anyTriggered_iff _ _)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
