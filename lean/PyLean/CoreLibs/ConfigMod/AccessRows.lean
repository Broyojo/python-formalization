import PyLean.CoreLibs.ConfigMod.FileRows

/-! Access and change: each function on a parser with any contents, over any outside. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U F I α β : Type} [DecidableEq U] (W : World ω U F I) (C : Conf U)

theorem then_notYet {γ : Type} (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : γ → St ω U → Prop) :
    Then ((notYet W : M ω U γ) s) R k ↔ R = (.error (excOf "AttributeError" ("'" ++ W.className ++ "' object has no attribute '_allow_unnamed_section'")), s) := then_error _ s R k

/-! ### Sections -/

/-- `add_section`: the default section is a ValueError; UNNAMED_SECTION, unless it is allowed, and a section that is there are errors; else a new empty dict
with a proxy. If the making of the proxy fails, the section stays without one. -/
def AddIs (sec : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  if sec = C.dflt then Then (reprM W sec s) R fun r s => R = (.error (excOf "ValueError" (ofStr (cs "Invalid section name: " ++ r))), s)
  else if sec = .unnamed ∧ ¬ C.ready then R = (.error (excOf "AttributeError" ("'" ++ W.className ++ "' object has no attribute '_allow_unnamed_section'")), s)
  else if sec = .unnamed ∧ ¬ C.allowUnnamed then R = (.error (.cfg unnamedDisabledError), s)
  else if (s.sections.lookup sec).isSome then Then (dupSectionError W sec .none .none s) R fun e s => R = (.error (.cfg e), s)
  else ProxyIs W sec { s with sections := put sec [] s.sections } R fun p s => k { s with proxies := put sec p s.proxies }
theorem add_iff (sec : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : AddIs W C sec s R k ↔ Then (addSection W C sec s) R fun _ s => k s := by
  unfold AddIs addSection setSection setProxy; steps; simp only [proxy_iff, then_notYet]
/-- `options`: the names in the section in their order, then those of the defaults that are not in it. -/
def OptionsAre (sec : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List PStr → St ω U → Prop) : Prop :=
  match s.sections.lookup sec with
  | none => Then (noSectionError W sec s) R fun e s => R = (.error (.cfg e), s)
  | some d => k ((update d s.defaults).map (·.1)) s
theorem options_iff (sec : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List PStr → St ω U → Prop) : OptionsAre W sec s R k ↔ Then (options W sec s) R k := by
  unfold OptionsAre options; steps
  cases s.sections.lookup sec <;> dsimp only <;> steps
/-- The dict that `set` and `remove_option` change: the defaults if the section is false or the default one. -/
def WhichIs (sec : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Loc U → St ω U → Prop) : Prop :=
  Then (truth W sec s) R fun b s => if b = false ∨ sec = C.dflt then k .dflt s
    else if (s.sections.lookup sec).isSome then k (.sect sec) s else Then (noSectionError W sec s) R fun e s => R = (.error (.cfg e), s)
theorem isDefault_iff (sec : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (P Q : St ω U → Prop) :
    (Then (truth W sec s) R fun b s => if b = false ∨ sec = C.dflt then P s else Q s) ↔ Then (isDefault W C sec s) R fun b s => if b = true then P s else Q s := by
  unfold isDefault; steps
  refine then_congr fun b s => ?_
  cases b <;> simp
theorem which_iff (sec : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Loc U → St ω U → Prop) : WhichIs W C sec s R k ↔ Then (sectDict W C sec s) R k := by
  unfold WhichIs sectDict; rw [isDefault_iff]; steps

/-! ### Options -/

/-- `set`: a true value goes through `before_set` first, before anything is checked; then the section; then `optionxform`. -/
def SetIs (sec opt value : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  let k1 : Obj U → St ω U → Prop := fun v s => WhichIs W C sec s R fun l s => Then (run (W.xform opt) s) R fun o s => k (setSt l o v s)
  Then (truth W value s) R fun b s => if b then Then (beforeSet W sec opt value s) R k1 else k1 value s
theorem set_iff (sec opt value : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) :
    SetIs W C sec opt value s R k ↔ Then (set W C sec opt value s) R fun _ s => k s := by
  unfold SetIs set; simp only [which_iff]; steps
/-- The option is gone from the dict that `l` stands for. -/
def without (l : Loc U) (o : PStr) (s : St ω U) : St ω U := match l with
  | .dflt => { s with defaults := del o s.defaults }
  | .sect k => { s with sections := put k (del o ((s.sections.lookup k).getD [])) s.sections }
def RemoveOptionIs (sec opt : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Bool → St ω U → Prop) : Prop :=
  WhichIs W C sec s R fun l s => Then (run (W.xform opt) s) R fun o s => if ((dictAt l s).lookup o).isSome then k true (without l o s) else k false s
theorem removeOption_iff (sec opt : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Bool → St ω U → Prop) :
    RemoveOptionIs W C sec opt s R k ↔ Then (removeOption W C sec opt s) R k := by
  unfold RemoveOptionIs removeOption; rw [which_iff]; steps
  refine then_congr fun l s => then_congr fun o s => ?_
  by_cases h : ((dictAt l s).lookup o).isSome = true
  · simp only [h, ite_true]; cases l <;> exact Iff.rfl
  · simp only [h, ite_false, Bool.false_eq_true]
/-- `has_option`: in the section or in the defaults; a section that is not there has none, and then `optionxform` is not called. -/
def HasOptionIs (sec opt : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Bool → St ω U → Prop) : Prop :=
  Then (truth W sec s) R fun b s => if b = false ∨ sec = C.dflt then Then (run (W.xform opt) s) R fun o s => k (s.defaults.lookup o).isSome s
    else if (s.sections.lookup sec).isNone then k false s
    else Then (run (W.xform opt) s) R fun o s => k (((dictAt (.sect sec) s).lookup o).isSome || (s.defaults.lookup o).isSome) s
theorem hasOption_iff (sec opt : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Bool → St ω U → Prop) :
    HasOptionIs W C sec opt s R k ↔ Then (hasOption W C sec opt s) R k := by
  unfold HasOptionIs hasOption; rw [isDefault_iff]; steps
  refine then_congr fun b s => then_if (fun _ => Iff.rfl) fun _ => ?_
  cases s.sections.lookup sec <;> dsimp only <;> steps <;> simp

/-! ### `get` and `items` -/

/-- The dict of `vars`: `str(value)` unless it is None, then `optionxform(key)`, for each item. -/
def VarsAre (it : I) : Nat → Dict U → St ω U → Out (Exc U) (St ω U) β → (Dict U → St ω U → Prop) → Prop
  | 0, _, s, R, _ => R = (.error (.py .modelFuel), s)
  | n + 1, d, s, R, k => Then (run (W.nextPair it) s) R fun o s => match o with
    | none => k d s
    | some (key, v) =>
      let k1 : Obj U → St ω U → Prop := fun v s => Then (run (W.xform key) s) R fun o s => VarsAre it n (put o v d) s R k
      if v = .none then k1 .none s else Then (strM W v s) R fun t s => k1 (.str t) s
theorem vars_iff (it : I) : ∀ (n : Nat) (d : Dict U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Dict U → St ω U → Prop), VarsAre W it n d s R k ↔ Then (varItems W it n d s) R k
  | 0, _, _, _, _ => by unfold VarsAre varItems; steps
  | n + 1, d, s, R, k => by
    unfold VarsAre varItems; steps
    refine then_congr fun o s => ?_
    rcases o with _ | ⟨key, v⟩
    · dsimp only; steps
    · dsimp only; steps
      by_cases h : v = .none
      · subst h; simp only [ne_eq, not_true, ite_true, ite_false]; exact then_congr fun o s => vars_iff it n _ s R k
      · simp only [ne_eq, h, not_false_eq_true, ite_true, ite_false]; exact then_congr fun t s => then_congr fun o s => vars_iff it n _ s R k
/-- `_unify_values`: the three dicts in the order in which they are searched: `vars`, the section, the defaults. The default section has no dict of its own. -/
def UnifyIs (n : Nat) (sec vars : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List (Dict U) → St ω U → Prop) : Prop :=
  if s.sections.lookup sec = none ∧ sec ≠ C.dflt then Then (noSectionError W sec s) R fun e s => R = (.error (.cfg e), s)
  else Then (truth W vars s) R fun b s' => if b then Then (run (W.items vars) s') R fun it s' => VarsAre W it n [] s' R fun vd s' => k [vd, (s.sections.lookup sec).getD [], s.defaults] s'
    else k [[], (s.sections.lookup sec).getD [], s.defaults] s'
theorem unify_iff (n : Nat) (sec vars : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List (Dict U) → St ω U → Prop) :
    UnifyIs W C n sec vars s R k ↔ Then (unifyValues W C n sec vars s) R k := by
  unfold UnifyIs unifyValues; steps
  simp only [vars_iff]
  cases h : s.sections.lookup sec with
  | some d => simp only [reduceCtorEq, false_and, ite_false, Option.getD_some]; steps
  | none =>
    by_cases g : sec = C.dflt
    · simp only [g, ne_eq, not_true, and_false, ite_false, Option.getD_none]; steps
    · simp only [g, ne_eq, not_false_eq_true, and_true, ite_true]; steps
/-- `get`: a section that is not there gives the fallback, if there is one. The name goes through `optionxform`; the first of the dicts that has it gives the
value; none is the fallback or an error. The value is interpolated unless `raw` is true or it is None. A fallback is never interpolated. -/
def GetIs (before : Obj U → Obj U → Obj U → List (Dict U) → M ω U (Obj U)) (n : Nat) (sec opt : Obj U) (raw : Bool) (vars : Obj U) (fallback : Option (Obj U))
    (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U)) : Prop :=
  ∃ r : Out (Exc U) (St ω U) (List (Dict U)), (UnifyIs W C n sec vars s r fun d s => r = (.ok d, s)) ∧ match r with
    | (.error e, s) => (match fallback with
      | some f => if isA W "NoSectionError" e then R = (.ok f, s) else R = (.error e, s)
      | none => R = (.error e, s))
    | (.ok d, s) => Then (run (W.xform opt) s) R fun o s => match getKey d o with
      | none => (match fallback with
        | some f => R = (.ok f, s)
        | none => Then (noOptionError W (.str o) sec s) R fun e s => R = (.error (.cfg e), s))
      | some v => if raw ∨ v = .none then R = (.ok v, s) else R = before sec (.str o) v d s
theorem get_iff (before : Obj U → Obj U → Obj U → List (Dict U) → M ω U (Obj U)) (n : Nat) (sec opt : Obj U) (raw : Bool) (vars : Obj U) (fallback : Option (Obj U))
    (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U)) : GetIs W C before n sec opt raw vars fallback s R ↔ R = getWith W C before n sec opt raw vars fallback s := by
  unfold GetIs getWith
  simp only [unify_iff, then_last, exists_eq_left]
  rw [← then_last, then_bind, then_try, tries_bind]
  generalize unifyValues W C n sec vars s = r
  obtain ⟨e | d, s⟩ := r
  · rw [tries_error]
    cases fallback with
    | none => simp
    | some f =>
      by_cases h : isA W "NoSectionError" e = true
      · simp [h, then_pure]
      · simp [h]
  · rw [tries_ok, tries_pure]; dsimp only; steps
    refine then_congr fun o s => ?_
    cases getKey d o with
    | none => cases fallback <;> dsimp only <;> steps
    | some v => dsimp only; steps; exact then_if (fun _ => Iff.rfl) fun _ => (then_last ..).symm
/-- The dict of `items`: the defaults, then the section over them, in the order of the defaults and then of the section; `vars` over both, and the names from
before that. -/
def ItemVarsAre (it : I) : Nat → Dict U → St ω U → Out (Exc U) (St ω U) β → (Dict U → St ω U → Prop) → Prop
  | 0, _, s, R, _ => R = (.error (.py .modelFuel), s)
  | n + 1, d, s, R, k => Then (run (W.nextPair it) s) R fun o s => match o with
    | none => k d s
    | some (key, v) => Then (run (W.xform key) s) R fun o s => ItemVarsAre it n (put o v d) s R k
theorem itemVars_iff (it : I) : ∀ (n : Nat) (d : Dict U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Dict U → St ω U → Prop), ItemVarsAre W it n d s R k ↔ Then (itemDict.go W it n d s) R k
  | 0, _, _, _, _ => by unfold ItemVarsAre itemDict.go; steps
  | n + 1, d, s, R, k => by
    unfold ItemVarsAre itemDict.go; steps
    refine then_congr fun o s => ?_
    rcases o with _ | ⟨key, v⟩
    · dsimp only; steps
    · dsimp only; steps
      exact then_congr fun o s => itemVars_iff it n _ s R k
def ItemValuesAre (before : Obj U → Obj U → Obj U → List (Dict U) → M ω U (Obj U)) (sec : Obj U) (raw : Bool) (d : Dict U) : List PStr → St ω U → Out (Exc U) (St ω U) β → (Dict U → St ω U → Prop) → Prop
  | [], s, _, k => k [] s
  | o :: os, s, R, k => match d.lookup o with
    | none => R = (.error (.key (.str o)), s)
    | some v => let k1 : Obj U → St ω U → Prop := fun v s => ItemValuesAre before sec raw d os s R fun l s => k ((o, v) :: l) s
      if raw then k1 v s else Then (before sec (.str o) v [d] s) R k1
theorem itemValues_iff (before : Obj U → Obj U → Obj U → List (Dict U) → M ω U (Obj U)) (sec : Obj U) (raw : Bool) (d : Dict U) : ∀ (os : List PStr) (s : St ω U)
    (R : Out (Exc U) (St ω U) β) (k : Dict U → St ω U → Prop), ItemValuesAre before sec raw d os s R k ↔ Then (itemValues before sec raw d os s) R k
  | [], _, _, _ => by unfold ItemValuesAre itemValues; steps
  | o :: os, s, R, k => by
    unfold ItemValuesAre itemValues; steps
    cases d.lookup o with
    | none => dsimp only; steps
    | some v => dsimp only; steps; exact then_if (fun _ => itemValues_iff before sec raw d os s R _) fun _ => then_congr fun v s => itemValues_iff before sec raw d os s R _
/-- `items` of a section: unlike in `get`, a value None is interpolated too, and the values of `vars` are not made to str. -/
def ItemsAre (before : Obj U → Obj U → Obj U → List (Dict U) → M ω U (Obj U)) (n : Nat) (sec : Obj U) (raw : Bool) (vars : Obj U) (s : St ω U)
    (R : Out (Exc U) (St ω U) β) (k : Dict U → St ω U → Prop) : Prop :=
  if s.sections.lookup sec = none ∧ sec ≠ C.dflt then Then (noSectionError W sec s) R fun e s => R = (.error (.cfg e), s)
  else
    let d := update s.defaults ((s.sections.lookup sec).getD [])
    Then (truth W vars s) R fun b s => if b then Then (run (W.items vars) s) R fun it s => ItemVarsAre W it n d s R fun d' s => ItemValuesAre before sec raw d' (d.map (·.1)) s R k
      else ItemValuesAre before sec raw d (d.map (·.1)) s R k
theorem items_iff (before : Obj U → Obj U → Obj U → List (Dict U) → M ω U (Obj U)) (n : Nat) (sec : Obj U) (raw : Bool) (vars : Obj U) (s : St ω U)
    (R : Out (Exc U) (St ω U) β) (k : Dict U → St ω U → Prop) : ItemsAre W C before n sec raw vars s R k ↔ Then (itemsWith W C before n sec raw vars s) R k := by
  unfold ItemsAre itemsWith itemDict; steps
  simp only [itemVars_iff, itemValues_iff]
  cases h : s.sections.lookup sec with
  | some d => simp only [reduceCtorEq, false_and, ite_false, Option.getD_some]; steps
  | none =>
    by_cases g : sec = C.dflt
    · simp only [g, ne_eq, not_true, and_false, ite_false, Option.getD_none]; steps; exact Iff.rfl
    · simp only [g, ne_eq, not_false_eq_true, and_true, ite_true]; steps

/-! ### The converters -/

/-- `_get_conv`: a NoSectionError or NoOptionError, of `get` or of the converter, gives the fallback if there is one. -/
def ConvIs (get : Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U)) (conv : Obj U → M ω U (Obj U)) (sec opt : Obj U) (raw : Bool) (vars : Obj U)
    (fallback : Option (Obj U)) (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U)) : Prop :=
  let err : Exc U → St ω U → Prop := fun e s => match fallback with
    | some f => if isA W "NoSectionError" e ∨ isA W "NoOptionError" e then R = (.ok f, s) else R = (.error e, s)
    | none => R = (.error e, s)
  Tries (get sec opt raw vars none s) (fun v s => Tries (conv v s) (fun v s => R = (.ok v, s)) err) err
theorem conv_iff (get : Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U)) (conv : Obj U → M ω U (Obj U)) (sec opt : Obj U) (raw : Bool) (vars : Obj U)
    (fallback : Option (Obj U)) (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U)) :
    ConvIs W get conv sec opt raw vars fallback s R ↔ R = getConv W get sec opt conv raw vars fallback s := by
  unfold ConvIs getConv getConverted; rw [← then_last, then_try, tries_bind]
  refine tries_iff (fun v s => tries_iff (fun _ _ => Iff.rfl) fun e s => by
    cases fallback with
    | none => simp
    | some f => dsimp only; split
                · exact (then_pure f s R fun a s => R = (.ok a, s)).symm
                · exact Iff.rfl) fun e s => by
    cases fallback with
    | none => simp
    | some f => dsimp only; split
                · exact (then_pure f s R fun a s => R = (.ok a, s)).symm
                · exact Iff.rfl
/-- `_convert_to_boolean`: the table is asked for `value.lower()`; a value that is no str has no `lower`. -/
def BooleanIs (v : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U)) : Prop := match v with
  | .str t => (match C.booleans.lookup (lower t) with
    | some b => R = (.ok b, s)
    | none => R = (.error (excOf "ValueError" (ofStr (cs "Not a boolean: " ++ t))), s))
  | o => R = (.error (attrExc W o "lower"), s)
theorem boolean_iff (v : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U)) : BooleanIs W C v s R ↔ R = convertToBoolean W C v s := by
  unfold BooleanIs convertToBoolean
  cases v with
  | str t => dsimp only; cases C.booleans.lookup (lower t) <;> exact Iff.rfl
  | _ => exact Iff.rfl

/-! ### The mapping methods -/

/-- `parser[key]`: the proxy that was made with the section, the same object each time. -/
def GetItemIs (key : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Proxy U → St ω U → Prop) : Prop :=
  if key ≠ C.dflt ∧ (s.sections.lookup key).isNone then R = (.error (.key key), s)
  else match s.proxies.lookup key with
    | some p => k p s
    | none => R = (.error (.key key), s)
theorem getItem_iff (key : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Proxy U → St ω U → Prop) : GetItemIs C key s R k ↔ Then (getItem C key s) R k := by
  unfold GetItemIs getItem; steps
  refine then_if (fun _ => Iff.rfl) fun _ => ?_
  cases s.proxies.lookup key <;> dsimp only <;> steps
/-- The section and its proxy are gone. -/
def drop (key : Obj U) (s : St ω U) : St ω U := { s with sections := del key s.sections, proxies := del key s.proxies }
theorem removeSection_eq (sec : Obj U) (s : St ω U) : removeSection sec s = if (s.sections.lookup sec).isSome then (.ok true, drop sec s) else (.ok false, s) := by
  symm; rw [← then_last]; unfold removeSection hasSection; steps
  by_cases h : (s.sections.lookup sec).isSome = true
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false, Bool.false_eq_true]
theorem delItem_eq (key : Obj U) (s : St ω U) : delItem C key s = if key = C.dflt then (.error (excOf "ValueError" "Cannot remove the default section."), s)
    else if (s.sections.lookup key).isSome then (.ok (), drop key s) else (.error (.key key), s) := by
  symm; rw [← then_last]; unfold delItem hasSection; steps
  by_cases h : key = C.dflt
  · simp only [h, ite_true]
  · by_cases g : (s.sections.lookup key).isSome = true
    · simp only [h, g, ite_true, ite_false, not_true, removeSection_eq, then_ok]
    · simp only [h, g, ite_true, ite_false, not_false_eq_true, Bool.false_eq_true]
/-- `popitem`: the first section with its proxy, which are removed; without a section `KeyError()`. -/
def PopIs (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U × Proxy U)) : Prop := match s.sections with
  | [] => R = (.error (.py (.keyError "")), s)
  | (key, _) :: _ => GetItemIs C key s R fun p s => if key = C.dflt then R = (.error (excOf "ValueError" "Cannot remove the default section."), s)
      else R = (.ok (key, p), drop key s)
theorem pop_iff (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U × Proxy U)) : PopIs C s R ↔ R = popItem C s := by
  unfold PopIs popItem; refine Iff.trans ?_ (then_last ..); rw [then_bind, show sections s = (.ok (s.sections.map (·.1)), s) from rfl, then_ok]
  rcases h : s.sections with _ | ⟨⟨key, d⟩, l⟩
  · simp only [List.map_nil]; exact (then_raise _ _ _ _).symm
  · simp only [List.map_cons]
    rw [then_bind, getItem_iff]
    unfold getItem
    steps
    refine then_if (fun _ => Iff.rfl) fun _ => ?_
    cases s.proxies.lookup key with
    | none => dsimp only; steps
    | some p =>
      dsimp only; steps; rw [delItem_eq]
      by_cases g : key = C.dflt
      · simp only [g, ite_true, then_error]
      · have : (s.sections.lookup key).isSome = true := by rw [h]; simp
        simp only [g, this, ite_true, ite_false, then_ok]
/-- `parser[key] = value`: nothing if the value is the proxy of that section itself; else the options of the section, if it is there, are dropped, and
`read_dict` reads the value into it. -/
def SetItemIs (readDict1 : Obj U → Obj U → M ω U Unit) (key value : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) : Prop :=
  let rest : St ω U → Prop := fun s => R = readDict1 key value (if key = C.dflt then { s with defaults := [] }
    else if (s.sections.lookup key).isSome then { s with sections := put key [] s.sections } else s)
  if key = C.dflt ∨ (s.sections.lookup key).isSome then GetItemIs C key s R fun p s => if value = .proxy p.id then R = (.ok (), s) else rest s
  else rest s
theorem contains_eq (key : Obj U) (s : St ω U) : containsKey C key s = (.ok (decide (key = C.dflt) || (s.sections.lookup key).isSome), s) := by
  unfold containsKey hasSection; by_cases h : key = C.dflt <;> simp [h] <;> rfl
theorem setItem_iff (readDict1 : Obj U → Obj U → M ω U Unit) (key value : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) :
    SetItemIs C readDict1 key value s R ↔ R = setItem C readDict1 key value s := by
  obtain ⟨Q, hQ⟩ : ∃ Q : M ω U Unit, Q = (do
        let s ← peek
        (if key = C.dflt then change fun s => { s with defaults := [] }
          else if (s.sections.lookup key).isSome then setSection key [] else return () : M ω U Unit)
        readDict1 key value) := ⟨_, rfl⟩
  have rest : ∀ s : St ω U, (R = readDict1 key value (if key = C.dflt then { s with defaults := [] }
      else if (s.sections.lookup key).isSome then { s with sections := put key [] s.sections } else s)) ↔ Then (Q s) R fun a s => R = (.ok a, s) := by
    intro s; subst hQ; unfold setSection; steps
    split
    · exact (then_last ..).symm
    · split <;> exact (then_last ..).symm
  have e : setItem C readDict1 key value = containsKey C key >>= fun b => (if b then getItem C key >>= fun p => pure (decide (value = .proxy p.id)) else pure false) >>=
      fun same => if same then pure () else Q := by subst hQ; rfl
  rw [e]; refine Iff.trans ?_ (then_last ..); rw [then_bind, contains_eq, then_ok, then_bind]
  unfold SetItemIs
  simp only [rest, getItem_iff]
  by_cases h : key = C.dflt ∨ (s.sections.lookup key).isSome = true
  · rw [if_pos h, if_pos (by simpa using h), then_bind]
    refine then_congr fun p s => ?_
    rw [then_pure]
    by_cases g : value = .proxy p.id
    · simp only [g, decide_true, ite_true, then_pure]
    · simp only [g, decide_false, ite_false, Bool.false_eq_true]
  · rw [if_neg h, if_neg (by simpa using h), then_pure]; simp only [ite_false, Bool.false_eq_true]

/-! ### ConfigParser -/

instance (o : Obj U) : Decidable (∃ t, o = .str t) := match o with
  | .str t => .isTrue ⟨t, rfl⟩
  | .none => .isFalse (by rintro ⟨t, h⟩; cases h) | .bool _ => .isFalse (by rintro ⟨t, h⟩; cases h) | .int _ => .isFalse (by rintro ⟨t, h⟩; cases h)
  | .unnamed => .isFalse (by rintro ⟨t, h⟩; cases h) | .list _ => .isFalse (by rintro ⟨t, h⟩; cases h) | .getter _ => .isFalse (by rintro ⟨t, h⟩; cases h)
  | .proxy _ => .isFalse (by rintro ⟨t, h⟩; cases h) | .other _ => .isFalse (by rintro ⟨t, h⟩; cases h)
/-- `_validate_value_types`: the section, the option and the value are looked at in this order. A value that is no str passes only if `allow_no_value` is
true and it is false; its truth is asked for only then. -/
def TypesIs (sec opt value : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  if sec = .unnamed ∧ ¬ C.ready then R = (.error (excOf "AttributeError" ("'" ++ W.className ++ "' object has no attribute '_allow_unnamed_section'")), s)
  else if sec = .unnamed ∧ ¬ C.allowUnnamed then R = (.error (.cfg unnamedDisabledError), s)
  else if sec ≠ .unnamed ∧ ¬ (∃ t, sec = .str t) then R = (.error (excOf "TypeError" "section names must be strings or UNNAMED_SECTION"), s)
  else if ¬ (∃ t, opt = .str t) then R = (.error (excOf "TypeError" "option keys must be strings"), s)
  else
    let k1 : St ω U → Prop := fun s => if ∃ t, value = .str t then k s else R = (.error (excOf "TypeError" "option values must be strings"), s)
    if C.allowNoValue then Then (truth W value s) R fun b s => if b then k1 s else k s else k1 s
theorem types_iff (sec opt value : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) :
    TypesIs W C sec opt value s R k ↔ Then (validateTypes W C sec opt value s) R fun _ s => k s := by
  unfold TypesIs validateTypes; rw [then_bind]
  have hv : ∀ s : St ω U, (if ∃ t, value = .str t then k s else R = (.error (excOf "TypeError" "option values must be strings"), s)) ↔
      Then ((match value with
        | .str _ => return ()
        | _ => fail "TypeError" "option values must be strings" : M ω U Unit) s) R fun _ s => k s := by
    intro s; cases value <;> simp <;> steps
  cases sec with
  | unnamed =>
    by_cases h0 : C.ready = true <;> by_cases h : C.allowUnnamed = true <;> simp only [h0, h, true_and, not_true, not_false_eq_true, ne_eq, false_and, ite_true, ite_false, Bool.false_eq_true] <;> steps
    any_goals (rw [then_notYet])
    simp only [hv]
    cases opt <;> simp only [reduceCtorEq, exists_false, not_false_eq_true, ite_true, Obj.str.injEq, exists_eq', not_true, ite_false] <;> steps
    cases C.allowNoValue <;> simp only [ite_true, ite_false, Bool.false_eq_true, not_true, not_false_eq_true] <;> cases value <;> exact Iff.rfl
  | str t =>
    simp only [reduceCtorEq, false_and, ite_false, ne_eq, not_false_eq_true, true_and, Obj.str.injEq, exists_eq', not_true]; steps
    simp only [hv]
    cases opt <;> simp only [reduceCtorEq, exists_false, not_false_eq_true, ite_true, Obj.str.injEq, exists_eq', not_true, ite_false] <;> steps
    cases C.allowNoValue <;> simp only [ite_true, ite_false, Bool.false_eq_true, not_true, not_false_eq_true] <;> cases value <;> exact Iff.rfl
  | _ => simp only [reduceCtorEq, false_and, ite_false, ne_eq, not_false_eq_true, true_and, exists_false, ite_true]; steps
/-- `ConfigParser.set` and `ConfigParser.add_section`: the types, then the method of RawConfigParser. -/
theorem cpSet_iff (sec opt value : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) :
    (TypesIs W C (.str []) opt value s R fun s => SetIs W C sec opt value s R fun s => R = (.ok (), s)) ↔ R = cpSet W C sec opt value s := by
  rw [types_iff, ← then_last]; unfold cpSet; rw [then_bind]; exact then_congr fun _ s => set_iff W C sec opt value s R fun s => R = (.ok (), s)
theorem cpAdd_iff (sec : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) :
    (TypesIs W C sec (.str []) (.str []) s R fun s => AddIs W C sec s R fun s => R = (.ok (), s)) ↔ R = cpAddSection W C sec s := by
  rw [types_iff, ← then_last]; unfold cpAddSection; rw [then_bind]; exact then_congr fun _ s => add_iff W C sec s R fun s => R = (.ok (), s)
end
end PyLean.CoreLibs.ConfigMod
