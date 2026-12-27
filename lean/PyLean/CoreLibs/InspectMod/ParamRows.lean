import PyLean.CoreLibs.InspectMod.Param

/-! What each method of `Parameter` does, for every state of its slots and every outside. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U σ A α β γ : Type} (W : World ω U)

theorem then_err (c : String) (m : PStr) (s : σ) (R : Out (Exc U) σ β) (k : γ → σ → Prop) : Then ((err c m : XM (Exc U) σ γ) s) R k ↔ R = (.error (.py c m), s) := then_error _ s R k
theorem then_out (m : M ω U α) (s : Slots U × ω) (R : Out (Exc U) (Slots U × ω) β) (k : α → Slots U × ω → Prop) :
    Then (out m s) R k ↔ Then (m s.2 : Out (Exc U) ω α) ((match R.1 with | .ok _ => .ok () | .error e => .error e : Except (Exc U) Unit), R.2.2) (fun a w => k a (s.1, w)) ∧ (∀ e w, m s.2 = (.error e, w) → R = (.error e, s.1, w)) := by
  unfold out
  rcases h : m s.2 with ⟨e | a, w⟩
  · simp only [then_error]
    constructor
    · intro h; subst h; exact ⟨rfl, by simp⟩
    · intro h; exact h.2 e w rfl
  · simp only [then_ok]; simp
theorem then_upd (f : Slots U → Slots U) (s : Slots U × ω) (R : Out (Exc U) (Slots U × ω) β) (k : Unit → Slots U × ω → Prop) : Then ((upd f : PM ω U Unit) s) R k ↔ k () (f s.1, s.2) := then_ok _ _ R k

/-- A slot that is not set is an AttributeError with its name. -/
def SlotIs (n : String) (o : Option A) (s : σ) (R : Out (Exc U) σ β) (k : A → σ → Prop) : Prop :=
  (∀ a, o = some a → k a s) ∧ (o = none → R = (.error (.py "AttributeError" (cs ("'inspect.Parameter' object has no attribute '" ++ n ++ "'"))), s))
theorem slot_iff (n : String) (o : Option A) (s : σ) (R : Out (Exc U) σ β) (k : A → σ → Prop) : SlotIs n o s R k ↔ Then ((slot n o : XM (Exc U) σ A) s) R k := by
  unfold SlotIs slot
  cases o with
  | none => rw [then_err]; simp
  | some a => rw [then_pure]; simp

/-! ### `__init__` -/

/-- An outside step of a body that also changes the object: the object stays, and an exception ends the body. -/
def Ask (m : M ω U α) (s : Slots U × ω) (R : Out (Exc U) (Slots U × ω) β) (k : α → Slots U × ω → Prop) : Prop :=
  (∀ e w, m s.2 = (.error e, w) → R = (.error e, s.1, w)) ∧ ∀ a w, m s.2 = (.ok a, w) → k a (s.1, w)
theorem ask_iff (m : M ω U α) (s : Slots U × ω) (R : Out (Exc U) (Slots U × ω) β) (k : α → Slots U × ω → Prop) : Ask m s R k ↔ Then (out m s) R k := by
  unfold Ask out
  rcases h : m s.2 with ⟨e | a, w⟩
  · rw [then_error]; simp
  · rw [then_ok]; simp

/-- What `_ParameterKind(kind)` in its `try` does: a member is itself; for another object the enum is asked; a ValueError of it becomes the one that shows the repr of the object, and any other
exception passes. -/
def KindIs (v : KindV U) (s : ω) (R : Out (Exc U) ω β) (k : Kind → ω → Prop) : Prop := match v with
  | .mem m => k m s
  | .other u => Tries (W.toKind u s) k fun e s =>
    if W.isValueError e then Then (W.repr u s) R fun r s => R = (.error (.py "ValueError" (cs "value " ++ r ++ cs " is not a valid Parameter.kind")), s) else R = (.error e, s)
theorem kind_iff (v : KindV U) (s : ω) (R : Out (Exc U) ω β) (k : Kind → ω → Prop) : KindIs W v s R k ↔ Then (getKind W v s) R k := by
  unfold KindIs getKind
  cases v with
  | mem m => rw [then_pure]
  | other u =>
    dsimp only
    rw [then_try]
    refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
    by_cases h : W.isValueError e = true
    · simp only [h, if_true, then_bind, then_err]
    · simp only [h, if_false]; rfl

/-- The rules for a name, in the order in which they are applied, and what is stored: `.0` and the like, as a comprehension names its argument, need the kind POSITIONAL_OR_KEYWORD, and become
`implicit0`, positional-only; `.format` becomes `format`; after that the name must be an identifier, and no keyword unless it is positional-only. -/
inductive NameRule : Kind → PStr → Kind → Except (Exc U) PStr → Prop
  | noText (k) : NameRule k [] k (.error (.py "IndexError" (cs "string index out of range")))
  | implicitKind (k r) : isDigits r = true → k ≠ .posKw →
      NameRule k (46 :: r) k (.error (.py "ValueError" (cs "implicit arguments must be passed as positional or keyword arguments, not " ++ k.desc)))
  | implicitGood (r) : isDigits r = true → isIdent (cs "implicit" ++ r) = true → NameRule .posKw (46 :: r) .posOnly (.ok (cs "implicit" ++ r))
  | implicitBad (r) : isDigits r = true → isIdent (cs "implicit" ++ r) = false → NameRule .posKw (46 :: r) .posOnly (.error (.py "ValueError" (repr (cs "implicit" ++ r) ++ cs " is not a valid parameter name")))
  | format (k) : NameRule k (cs ".format") k (.ok (cs "format"))
  | good (k s) : isIdent s = true → (k = .posOnly ∨ isKeyword s = false) → NameRule k s k (.ok s)
  | bad (k s) : s ≠ [] → s ≠ cs ".format" → ¬ (s.head? = some 46 ∧ isDigits s.tail = true) → (isIdent s = false ∨ k ≠ .posOnly ∧ isKeyword s = true) →
      NameRule k s k (.error (.py "ValueError" (repr s ++ cs " is not a valid parameter name")))

/-- The kind after the check of the name, whatever it gives. -/
def kindAfter (k : Kind) (s : PStr) : Kind := if s.head? = some 46 ∧ isDigits s.tail ∧ k = .posKw then .posOnly else k
theorem ident_dot (r : PStr) : isIdent (46 :: r) = false := by
  have h : UnicodeObj.isXidStart 46 = false := by decide +kernel
  unfold isIdent UnicodeObj.pyUnicodeIsIdentifier UnicodeObj.scanIdentifier
  simp [h]
theorem ident_nil : isIdent [] = false := by decide +kernel
theorem format_facts : isDigits (cs "format") = false ∧ isIdent (cs "format") = true ∧ isKeyword (cs "format") = false := by decide +kernel
theorem nameRule_iff (k : Kind) (s : PStr) (k' : Kind) (r : Except (Exc U) PStr) :
    NameRule k s k' r ↔ k' = kindAfter k s ∧ r = (match (checkName k s : Except (Exc U) _) with | .ok x => .ok x.2 | .error e => .error e) := by
  obtain ⟨f1, f2, f3⟩ := format_facts
  have fmt : cs ".format" = 46 :: cs "format" := by decide
  constructor
  · intro h
    cases h with
    | noText => exact ⟨by simp [kindAfter], rfl⟩
    | implicitKind _ r h1 h2 => exact ⟨by simp only [kindAfter]; rw [if_neg (fun h => h2 h.2.2)], by unfold checkName; dsimp only; rw [if_pos ⟨rfl, h1⟩, if_pos h2]⟩
    | implicitGood r h1 h2 => exact ⟨by simp [kindAfter, h1], by simp [checkName, checkName.valid, h1, h2]⟩
    | implicitBad r h1 h2 => exact ⟨by simp [kindAfter, h1], by simp [checkName, checkName.valid, h1, h2]⟩
    | format => exact ⟨by rw [fmt]; simp [kindAfter, f1], by rw [fmt]; simp [checkName, checkName.valid, f1, f2, f3, fmt]⟩
    | good _ _ h1 h2 =>
      cases s with
      | nil => rw [ident_nil] at h1; simp at h1
      | cons c r =>
        have hc : c ≠ 46 := fun e => by subst e; rw [ident_dot] at h1; simp at h1
        refine ⟨by simp [kindAfter, hc], ?_⟩
        have : ¬ (c :: r = cs ".format") := fun e => hc (by rw [fmt] at e; simp at e; exact e.1)
        rcases h2 with h2 | h2 <;> simp [checkName, checkName.valid, hc, this, h1, h2]
    | bad _ _ h0 h1 h2 h3 =>
      cases s with
      | nil => exact absurd rfl h0
      | cons c r =>
        have h2 : ¬ (c = 46 ∧ isDigits r = true) := by simpa using h2
        refine ⟨by simp only [kindAfter, List.head?_cons, Option.some.injEq, List.tail_cons]; rw [if_neg (fun h => h2 ⟨h.1, h.2.1⟩)], ?_⟩
        unfold checkName; dsimp only; rw [if_neg h2, if_neg h1]; unfold checkName.valid
        rw [if_pos (h3.symm.imp And.symm id)]
  · rintro ⟨rfl, rfl⟩
    cases s with
    | nil => exact .noText k
    | cons c r =>
      by_cases h : c = 46 ∧ isDigits r = true
      · obtain ⟨rfl, h⟩ := h
        by_cases hk : k = .posKw
        · subst hk
          have e : kindAfter .posKw (46 :: r) = .posOnly := by simp [kindAfter, h]
          rw [e]
          cases hi : isIdent (cs "implicit" ++ r) with
          | true => simp only [checkName, h, checkName.valid, hi]; exact .implicitGood r h hi
          | false => simp only [checkName, h, checkName.valid, hi]; exact .implicitBad r h hi
        · have e : kindAfter k (46 :: r) = k := by simp [kindAfter, hk]
          rw [e]; unfold checkName; dsimp only; rw [if_pos ⟨rfl, h⟩, if_pos hk]; exact .implicitKind k r h hk
      · have e : kindAfter k (c :: r) = k := by simp only [kindAfter, List.head?_cons, Option.some.injEq, List.tail_cons]; rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
        rw [e]
        by_cases hf : c :: r = cs ".format"
        · rw [hf, fmt]; simp only [checkName, f1, checkName.valid, fmt, f2, f3]; exact .format k
        · unfold checkName; dsimp only; rw [if_neg h, if_neg hf]; unfold checkName.valid
          by_cases hb : (isKeyword (c :: r) = true ∧ k ≠ .posOnly) ∨ isIdent (c :: r) = false
          · rw [if_pos hb]; exact .bad k _ (by simp) hf (by simpa using h) (hb.symm.imp id And.symm)
          · rw [if_neg hb]
            simp only [not_or, not_and, Bool.not_eq_false] at hb
            refine .good k _ hb.2 ?_
            by_cases hk : k = .posOnly
            · exact .inl hk
            · exact .inr (Classical.byContradiction fun h' => hb.1 (by simpa using h') hk)

/-- `Parameter.__init__`: the kind first, which is stored; a default for a variadic kind is a ValueError before anything else is stored; then default and annotation are stored, and only then the name
is looked at. -/
def InitIs (i : NameV U × KindV U × Option U × Option U) (s : Slots U × ω) (R : Out (Exc U) (Slots U × ω) β) (k : Unit → Slots U × ω → Prop) : Prop :=
  Ask (getKind W i.2.1) s R fun kd s =>
    if i.2.2.1 ≠ none ∧ (kd = .varPos ∨ kd = .varKw) then R = (.error (.py "ValueError" (kd.desc ++ cs " parameters cannot have default values")), { s.1 with kind := some kd }, s.2)
    else match i.1 with
      | .empty => R = (.error (.py "ValueError" (cs "name is a required attribute for Parameter")), ⟨s.1.name, some kd, some i.2.2.1, some i.2.2.2⟩, s.2)
      | .other u => R = (.error (.py "TypeError" (cs "name must be a str, not a " ++ W.typeName u)), ⟨s.1.name, some kd, some i.2.2.1, some i.2.2.2⟩, s.2)
      | .str t => ∃ kd' r, NameRule kd t kd' r ∧
        (∀ n, r = .ok n → k () (⟨some n, some kd', some i.2.2.1, some i.2.2.2⟩, s.2)) ∧ ∀ e, r = .error e → R = (.error e, ⟨s.1.name, some kd', some i.2.2.1, some i.2.2.2⟩, s.2)
theorem init_iff (i : NameV U × KindV U × Option U × Option U) (s : Slots U × ω) (R : Out (Exc U) (Slots U × ω) β) (k : Unit → Slots U × ω → Prop) : InitIs W i s R k ↔ Then (pInit W i s) R k := by
  unfold InitIs pInit
  rw [then_bind, ← ask_iff]
  have congr : ∀ {k k' : Kind → Slots U × ω → Prop}, (∀ a s, k a s ↔ k' a s) → (Ask (getKind W i.2.1) s R k ↔ Ask (getKind W i.2.1) s R k') := fun h => by
    rename_i k k'; have : k = k' := by funext a s; exact propext (h a s)
    rw [this]
  refine congr fun kd s => ?_
  rw [then_bind, then_upd, then_ite]
  refine ite_iff (by rw [then_err]) ?_
  rw [then_bind, then_upd]
  cases i.1 with
  | empty => dsimp only; rw [then_err]
  | other u => dsimp only; rw [then_err]
  | str t =>
    dsimp only
    simp only [nameRule_iff]
    have hk : ∀ x, (checkName kd t : Except (Exc U) _) = .ok x → x.1 = kindAfter kd t := by
      intro x hx
      unfold checkName at hx; unfold kindAfter
      cases t with
      | nil => simp at hx
      | cons c r =>
        dsimp only at hx
        by_cases h : c = 46 ∧ isDigits r = true
        · by_cases h' : kd = .posKw
          · rw [if_pos h, if_neg (by simp [h'])] at hx; unfold checkName.valid at hx; split at hx <;> simp at hx
            subst hx; simp [h, h']
          · rw [if_pos h, if_pos h'] at hx; simp at hx
        · rw [if_neg h] at hx
          rw [if_neg (by simpa using fun a b => absurd ⟨a, b⟩ h)]
          split at hx <;> · unfold checkName.valid at hx; split at hx <;> simp at hx
                            subst hx; rfl
    cases hc : (checkName kd t : Except (Exc U) _) with
    | ok x =>
      have := hk x hc
      obtain ⟨k1, n⟩ := x
      dsimp only at this ⊢; subst this
      rw [then_upd]
      constructor
      · rintro ⟨_, _, ⟨rfl, rfl⟩, h, _⟩; exact h n rfl
      · exact fun h => ⟨_, _, ⟨rfl, rfl⟩, fun n' hn => by cases hn; exact h, by simp⟩
    | error e =>
      dsimp only
      rw [then_bind, then_upd, then_raise]
      have : (if t.head? = some 46 ∧ isDigits t.tail = true ∧ kd = .posKw then ⟨s.1.name, some .posOnly, some i.2.2.1, some i.2.2.2⟩ else ⟨s.1.name, some kd, some i.2.2.1, some i.2.2.2⟩ : Slots U) =
          ⟨s.1.name, some (kindAfter kd t), some i.2.2.1, some i.2.2.2⟩ := by unfold kindAfter; split <;> rfl
      dsimp only
      rw [this]
      constructor
      · rintro ⟨_, _, ⟨rfl, rfl⟩, _, h⟩; exact h e rfl
      · exact fun h => ⟨_, _, ⟨rfl, rfl⟩, by simp, fun e' he => by cases he; exact h⟩

/-! ### The other methods -/

/-- `name`, `default`, `annotation`, `kind`: the slot, or the AttributeError that names it; the outside is not asked. -/
theorem nameE : Only (fun (p : Slots U) => SlotIs (σ := ω) (β := PStr) (U := U) "_name" p.name) pName := only fun _ _ _ _ => slot_iff ..
theorem defaultE : Only (fun (p : Slots U) => SlotIs (σ := ω) (β := Option U) (U := U) "_default" p.dflt) pDefault := only fun _ _ _ _ => slot_iff ..
theorem annotationE : Only (fun (p : Slots U) => SlotIs (σ := ω) (β := Option U) (U := U) "_annotation" p.ann) pAnnotation := only fun _ _ _ _ => slot_iff ..
theorem kindE : Only (fun (p : Slots U) => SlotIs (σ := ω) (β := Kind) (U := U) "_kind" p.kind) pKind := only fun _ _ _ _ => slot_iff ..

/-- `__reduce__`: the name and the kind as arguments, and default and annotation as the state. -/
def ReduceIs (p : Slots U) (s : ω) (R : Out (Exc U) ω β) (k : (PStr × Kind) × List (PStr × Option U) → ω → Prop) : Prop :=
  SlotIs "_name" p.name s R fun n s => SlotIs "_kind" p.kind s R fun kd s => SlotIs "_default" p.dflt s R fun d s => SlotIs "_annotation" p.ann s R fun a s =>
    k ((n, kd), [(cs "_default", d), (cs "_annotation", a)]) s
theorem reduceE : Only (ReduceIs (ω := ω) (U := U)) pReduce := only fun i s R k => by unfold ReduceIs pReduce; simp only [then_bind, then_pure, slot_iff]
/-- `__setstate__`: default, then annotation, each stored at once; a missing key is a KeyError, and no other slot changes. -/
def SetIs (d : List (PStr × Option U)) (s : Slots U × ω) (R : Out (Exc U) (Slots U × ω) β) (k : Unit → Slots U × ω → Prop) : Prop :=
  (d.lookup (cs "_default") = none → R = (.error (.py "KeyError" (repr (cs "_default"))), s)) ∧ ∀ a, d.lookup (cs "_default") = some a →
    (d.lookup (cs "_annotation") = none → R = (.error (.py "KeyError" (repr (cs "_annotation"))), { s.1 with dflt := some a }, s.2)) ∧ ∀ b, d.lookup (cs "_annotation") = some b →
      k () ({ s.1 with dflt := some a, ann := some b }, s.2)
theorem setE : Only (SetIs (ω := ω) (U := U)) pSetstate := only fun d s R k => by
  unfold SetIs pSetstate item
  cases h1 : d.lookup (cs "_default") <;> cases h2 : d.lookup (cs "_annotation") <;> simp [then_bind, then_err, then_pure, then_upd]

/-- `Parameter(...)`: a new object, whose slots are lost if `__init__` raises. -/
def NewIs (i : NameV U × KindV U × Option U × Option U) (s : ω) (R : Out (Exc U) ω β) (k : Slots U → ω → Prop) : Prop :=
  ∃ R1 : Out (Exc U) (Slots U × ω) Unit, (InitIs W i ({}, s) R1 fun v s => R1 = (.ok v, s)) ∧ (R1.1 = .ok () → k R1.2.1 R1.2.2) ∧ ∀ e, R1.1 = .error e → R = (.error e, R1.2.2)
theorem new_iff (i : NameV U × KindV U × Option U × Option U) (s : ω) (R : Out (Exc U) ω β) (k : Slots U → ω → Prop) : NewIs W i s R k ↔ Then (pNew W i s) R k := by
  have h : ∀ R1, (InitIs W i ({}, s) R1 fun v s => R1 = (.ok v, s)) ↔ R1 = pInit W i ({}, s) := fun R1 => (init_iff W i ({}, s) R1 _).trans (then_last ..)
  unfold NewIs pNew
  simp only [h, exists_eq_left]
  rcases pInit W i ({}, s) with ⟨e | a, p, w⟩
  · dsimp only; rw [then_error]; simp
  · dsimp only; rw [then_ok]; simp
/-- `replace`: what is not given is taken from the slots, in the order name, kind, annotation, default; the rest is the constructor. -/
def ReplaceIs (i : Slots U × Option (NameV U) × Option (KindV U) × Option (Option U) × Option (Option U)) (s : ω) (R : Out (Exc U) ω β) (k : Slots U → ω → Prop) : Prop :=
  let or_ {A : Type} (o : Option A) (n : String) (sl : Option A) (k : A → Prop) : Prop := match o with | some a => k a | none => SlotIs n sl s R fun a _ => k a
  or_ i.2.1 "_name" (i.1.name.map .str) fun n => or_ i.2.2.1 "_kind" (i.1.kind.map .mem) fun kd => or_ i.2.2.2.1 "_annotation" i.1.ann fun a => or_ i.2.2.2.2 "_default" i.1.dflt fun d =>
    NewIs W (n, kd, d, a) s R k
theorem replaceE : Only (ReplaceIs W) (pReplace W) := only fun i s R k => by
  obtain ⟨p, n, kd, a, d⟩ := i
  unfold ReplaceIs pReplace
  dsimp only
  simp only [new_iff]
  have h : ∀ {A : Type} (x : String) (sl o : Option A) (s : ω) (k' : A → ω → Prop), Then ((orSlot x sl o : M ω U A) s) R k' ↔ match o with | some a => k' a s | none => SlotIs x sl s R fun a _ => k' a s := fun x sl o s k' => by
    cases o with
    | some a => exact then_pure ..
    | none => dsimp only [orSlot]; rw [slot_iff]; cases sl <;> simp [slot, then_pure, then_err]
  simp only [then_bind, h]

/-- `_format`: `name`, `name: ann`, `name=default` or `name: ann = default`, after `*` for `*args` and `**` for `**kwargs`; the annotation is formatted before the default. -/
def FormatIs (i : Slots U × Bool) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : Prop :=
  SlotIs "_kind" i.1.kind s R fun kd s => SlotIs "_name" i.1.name s R fun n s => SlotIs "_annotation" i.1.ann s R fun a s =>
    let star := match kd with | .varPos => cs "*" | .varKw => cs "**" | _ => []
    let rest (t : PStr) (eq : PStr) (s : ω) : Prop := SlotIs "_default" i.1.dflt s R fun d s => match d with
      | none => k (star ++ n ++ t) s
      | some d => Then (W.repr d s) R fun r s => k (star ++ n ++ t ++ eq ++ r) s
    match a with
    | none => rest [] (cs "=") s
    | some a => Then (W.fmtAnn i.2 a s) R fun t s => rest (cs ": " ++ t) (cs " = ") s
theorem format_iff (i : Slots U × Bool) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : FormatIs W i s R k ↔ Then (pFormat W i s) R k := by
  unfold FormatIs pFormat
  simp only [then_bind, slot_iff]
  refine then_congr fun kd s => then_congr fun n s => then_congr fun a s => ?_
  have e1 : cs "*" = [42] := by decide
  have e2 : cs "**" = [42, 42] := by decide
  cases a with
  | none =>
    simp only [annPart, then_pure]
    refine then_congr fun d s => ?_
    cases d with
    | none => simp only [dfltPart, then_pure]; cases kd <;> simp [e1, e2, starred]
    | some d => simp only [dfltPart, then_bind, then_pure]; refine then_congr fun r s => ?_; cases kd <;> simp [e1, e2, starred]
  | some a =>
    simp only [annPart, then_bind, then_pure]
    refine then_congr fun t s => then_congr fun d s => ?_
    cases d with
    | none => simp only [dfltPart, then_pure]; cases kd <;> simp [e1, e2, starred]
    | some d => simp only [dfltPart, then_bind, then_pure]; refine then_congr fun r s => ?_; cases kd <;> simp [e1, e2, starred]
theorem formatE : Only (FormatIs W) (pFormat W) := only (format_iff W)
/-- `__str__` is `_format()`, with quotes around annotations that are strings; `__repr__` puts it in `<Class "...">`. -/
theorem strE : Only (fun p => FormatIs W (p, true)) (pStr W) := only fun p s R k => format_iff W (p, true) s R k
def ReprIs (i : Slots U × PStr) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : Prop := FormatIs W (i.1, true) s R fun t s => k (cs "<" ++ i.2 ++ cs " \"" ++ t ++ cs "\">") s
theorem reprE : Only (ReprIs W) (pRepr W) := only fun i s R k => by unfold ReprIs pRepr pStr; simp only [format_iff, then_bind, then_pure]

/-- `hash(x)` of the class `_empty` or of an object. -/
def HashOf (o : Option U) (s : ω) (R : Out (Exc U) ω β) (k : Int → ω → Prop) : Prop := match o with | none => k W.emptyHash s | some u => Then (W.hash u s) R k
/-- `__hash__`: that of the tuple of name, kind, annotation and default; the annotation is hashed first. -/
def HashIs (p : Slots U) (s : ω) (R : Out (Exc U) ω β) (k : Int → ω → Prop) : Prop :=
  SlotIs "_name" p.name s R fun n s => SlotIs "_kind" p.kind s R fun kd s => SlotIs "_annotation" p.ann s R fun a s => SlotIs "_default" p.dflt s R fun d s =>
    HashOf W a s R fun ha s => HashOf W d s R fun hd s => k (W.tupHash [W.strHash n, kd.num, ha, hd]) s
theorem hashOf_iff (o : Option U) (s : ω) (R : Out (Exc U) ω β) (k : Int → ω → Prop) : HashOf W o s R k ↔ Then (hashO W o s) R k := by
  unfold HashOf hashO; cases o <;> simp only [then_pure]
theorem hash_iff (p : Slots U) (s : ω) (R : Out (Exc U) ω β) (k : Int → ω → Prop) : HashIs W p s R k ↔ Then (pHash W p s) R k := by
  unfold HashIs pHash; simp only [then_bind, then_pure, slot_iff, hashOf_iff]
theorem hashE : Only (HashIs W) (pHash W) := only (hash_iff W)

/-- `a == b` for two slots: `_empty` equals itself; else the objects are asked. -/
def EqOf (a b : Option U) (s : ω) (R : Out (Exc U) ω β) (k : Res U → ω → Prop) : Prop := if a = none ∧ b = none then k (.bool true) s else Then (W.eq a b s) R k
theorem eqOf_iff [DecidableEq U] (a b : Option U) (s : ω) (R : Out (Exc U) ω β) (k : Res U → ω → Prop) : EqOf W a b s R k ↔ Then (eqO W a b s) R k := by
  unfold EqOf eqO; cases a <;> cases b <;> simp [then_pure]
/-- `__eq__`: True for itself, NotImplemented for what is no Parameter. Else False if the names or the kinds differ, without a look at the rest. Else what the comparison of the defaults gives, if that is
false; and else what the comparison of the annotations gives, whatever it is. -/
def EqIs [DecidableEq U] (i : Slots U × Other (Slots U)) (s : ω) (R : Out (Exc U) ω β) (k : Res U → ω → Prop) : Prop := match i.2 with
  | .self => k (.bool true) s
  | .foreign => k .notImpl s
  | .of q => SlotIs "_name" i.1.name s R fun n s => SlotIs "_name" q.name s R fun m s => if n ≠ m then k (.bool false) s else
    SlotIs "_kind" i.1.kind s R fun x s => SlotIs "_kind" q.kind s R fun y s => if x ≠ y then k (.bool false) s else
    SlotIs "_default" i.1.dflt s R fun d s => SlotIs "_default" q.dflt s R fun e s => EqOf W d e s R fun r s => Then (truthR W r s) R fun t s => if t then
      SlotIs "_annotation" i.1.ann s R fun a s => SlotIs "_annotation" q.ann s R fun b s => EqOf W a b s R k
    else k r s
theorem eq_iff [DecidableEq U] (i : Slots U × Other (Slots U)) (s : ω) (R : Out (Exc U) ω β) (k : Res U → ω → Prop) : EqIs W i s R k ↔ Then (pEq W i s) R k := by
  unfold EqIs pEq
  cases i.2 with
  | self => dsimp only; rw [then_pure]
  | foreign => dsimp only; rw [then_pure]
  | of q => simp only [then_bind, then_ite, then_pure, slot_iff, eqOf_iff]
theorem eqE [DecidableEq U] : Only (EqIs W) (pEq W) := only (eq_iff W)
end

/-! ### Wrong functions -/

def ka : NameV Nat := .str (cs "a")
def full1 : Slots Nat := ⟨some (cs "a"), some .posKw, some (some 8), some (some 6)⟩
abbrev At := NameV Nat × KindV Nat × Option Nat × Option Nat

/-- Wrong: the name is checked before the kind; a default for `*args` passes; the default is stored although the kind has none; a keyword passes; a keyword as a positional-only name is refused; `.0` is refused;
`.format` is refused; an empty name is a ValueError. -/
theorem initWrong :
    ¬ Only (InitIs T) (fun i => do match i.1 with | .empty => err "ValueError" (cs "name is a required attribute for Parameter") | _ => pInit T i) ∧
    ¬ Only (InitIs T) (fun i => do pInit T (i.1, i.2.1, none, i.2.2.2); upd fun p => { p with dflt := some i.2.2.1 }) ∧
    ¬ Only (InitIs T) (fun i => do upd (fun p => { p with dflt := some i.2.2.1 }); pInit T i) ∧
    ¬ Only (InitIs T) (fun i => match i with | (.str s, .mem k, d, a) => upd fun _ => ⟨some s, some k, some d, some a⟩ | i => pInit T i) ∧
    ¬ Only (InitIs T) (fun i => match i.1 with | .str s => if isKeyword s then err "ValueError" (repr s ++ cs " is not a valid parameter name") else pInit T i | _ => pInit T i) ∧
    ¬ Only (InitIs T) (fun i => match i.1 with | .str (46 :: s) => err "ValueError" (repr (46 :: s) ++ cs " is not a valid parameter name") | _ => pInit T i) ∧
    ¬ Only (InitIs T) (fun i => match i.1 with | .str [] => err "ValueError" (repr [] ++ cs " is not a valid parameter name") | _ => pInit T i) := by
  have h := only (S := InitIs T (β := Unit)) (m := pInit T) (init_iff T)
  exact ⟨notOnly h (.empty, .other 5, none, none) ({}, {}) (by decide +kernel), notOnly h (ka, .mem .varPos, some 1, none) ({}, {}) (by decide +kernel),
    notOnly h (ka, .mem .varPos, some 1, none) ({}, {}) (by decide +kernel), notOnly h (.str (cs "if"), .mem .posKw, none, none) ({}, {}) (by decide +kernel),
    notOnly h (.str (cs "if"), .mem .posOnly, none, none) ({}, {}) (by decide +kernel), notOnly h (.str (cs ".0"), .mem .posKw, none, none) ({}, {}) (by decide +kernel),
    notOnly h (.str [], .mem .posKw, none, none) ({}, {}) (by decide +kernel)⟩
/-- Wrong: None for a slot that is not set. -/
theorem gettersWrong : ¬ Only (fun (p : Slots Nat) => SlotIs (σ := Sm) (β := PStr) (U := Nat) "_name" p.name) (fun p => pure (p.name.getD [])) ∧
    ¬ Only (fun (p : Slots Nat) => SlotIs (σ := Sm) (β := Option Nat) (U := Nat) "_default" p.dflt) (fun p => pure (p.dflt.getD none)) ∧
    ¬ Only (fun (p : Slots Nat) => SlotIs (σ := Sm) (β := Option Nat) (U := Nat) "_annotation" p.ann) (fun p => pDefault p) ∧
    ¬ Only (fun (p : Slots Nat) => SlotIs (σ := Sm) (β := Kind) (U := Nat) "_kind" p.kind) (fun p => pure (p.kind.getD .posKw)) :=
  ⟨notOnly nameE {} {} (by decide +kernel), notOnly defaultE {} {} (by decide +kernel), notOnly annotationE full1 {} (by decide +kernel), notOnly kindE {} {} (by decide +kernel)⟩
/-- Wrong: `__reduce__` without the default; with the default among the arguments' place of the annotation; with an unset slot as empty. `__setstate__`: the annotation is not stored; both or none are stored;
a missing key leaves the slot. -/
theorem pickleWrong : ¬ Only (ReduceIs (ω := Sm) (U := Nat)) (fun p => do let r ← pReduce p; pure (r.1, r.2.drop 1)) ∧
    ¬ Only (ReduceIs (ω := Sm) (U := Nat)) (fun p => pReduce { p with dflt := p.ann, ann := p.dflt }) ∧ ¬ Only (ReduceIs (ω := Sm) (U := Nat)) (fun p => pReduce { p with ann := some (p.ann.getD none) }) ∧
    ¬ Only (SetIs (ω := Sm) (U := Nat)) (fun d => do let a ← item "_default" d; let _ ← item "_annotation" d; upd fun p => { p with dflt := some a }) ∧
    ¬ Only (SetIs (ω := Sm) (U := Nat)) (fun d => do let a ← item "_default" d; let b ← item "_annotation" d; upd fun p => { p with dflt := some a, ann := some b }) ∧
    ¬ Only (SetIs (ω := Sm) (U := Nat)) (fun d => upd fun p => { p with dflt := (d.lookup (cs "_default")).orElse fun _ => p.dflt, ann := (d.lookup (cs "_annotation")).orElse fun _ => p.ann }) :=
  ⟨notOnly reduceE full1 {} (by decide +kernel), notOnly reduceE full1 {} (by decide +kernel), notOnly reduceE { full1 with ann := none } {} (by decide +kernel),
    notOnly setE [(cs "_default", some 1), (cs "_annotation", some 2)] (full1, {}) (by decide +kernel), notOnly setE [(cs "_default", some 1)] (full1, {}) (by decide +kernel), notOnly setE [] (full1, {}) (by decide +kernel)⟩
/-- Wrong: a name that is given is not checked; `default=Parameter.empty` keeps the default; the kind is not kept. -/
theorem replaceWrong : ¬ Only (ReplaceIs T) (fun i => match i.2.1 with | some (.str s) => do let p ← pReplace T (i.1, none, i.2.2); pure { p with name := some s } | _ => pReplace T i) ∧
    ¬ Only (ReplaceIs T) (fun i => pReplace T (i.1, i.2.1, i.2.2.1, i.2.2.2.1, match i.2.2.2.2 with | some none => none | d => d)) ∧
    ¬ Only (ReplaceIs T) (fun i => pReplace T (i.1, i.2.1, some (i.2.2.1.getD (.mem .posKw)), i.2.2.2)) :=
  ⟨notOnly (replaceE T) (full1, some (.str (cs "1")), none, none, none) {} (by decide +kernel), notOnly (replaceE T) (full1, none, none, none, some none) {} (by decide +kernel),
    notOnly (replaceE T) ({ full1 with kind := some .kwOnly }, none, none, none, none) {} (by decide +kernel)⟩
/-- Wrong: `name=default` also with an annotation; one star for `**kwargs`; the default is asked first; the flag of quotes is not passed on. -/
theorem formatWrong : ¬ Only (FormatIs T) (fun i => do let t ← pFormat T i; pure (t.filter (· ≠ 32))) ∧ ¬ Only (FormatIs T) (fun i => do let t ← pFormat T i; pure (if i.1.kind = some .varKw then t.drop 1 else t)) ∧
    ¬ Only (FormatIs T) (fun i => do let _ ← T.repr 8; pFormat T i) ∧ ¬ Only (FormatIs T) (fun i => pFormat T (i.1, true)) :=
  ⟨notOnly (formatE T) (full1, true) {} (by decide +kernel), notOnly (formatE T) ({ full1 with kind := some .varKw }, true) {} (by decide +kernel), notOnly (formatE T) (full1, true) {} (by decide +kernel),
    notOnly (formatE T) (full1, false) {} (by decide +kernel)⟩
/-- Wrong `__str__`: no quotes; only the name; without the default. Wrong `__repr__`: the class is always Parameter; no quotation marks; the bare text. -/
theorem strWrong : ¬ Only (fun p => FormatIs T (p, true)) (fun p => pFormat T (p, false)) ∧ ¬ Only (fun p => FormatIs T (p, true)) (fun p => pure (p.name.getD [])) ∧
    ¬ Only (fun p => FormatIs T (p, true)) (fun p => pFormat T ({ p with dflt := some none }, true)) ∧
    ¬ Only (ReprIs T) (fun i => pRepr T (i.1, cs "Parameter")) ∧ ¬ Only (ReprIs T) (fun i => do let t ← pRepr T i; pure (t.filter (· ≠ 34))) ∧ ¬ Only (ReprIs T) (fun i => pStr T i.1) :=
  ⟨notOnly (strE T) full1 {} (by decide +kernel), notOnly (strE T) full1 {} (by decide +kernel), notOnly (strE T) full1 {} (by decide +kernel), notOnly (reprE T) (full1, cs "P") {} (by decide +kernel),
    notOnly (reprE T) (full1, cs "P") {} (by decide +kernel), notOnly (reprE T) (full1, cs "P") {} (by decide +kernel)⟩
/-- Wrong: the default is left out; it is hashed first; a value that cannot be hashed is passed over. -/
theorem hashWrong : ¬ Only (HashIs T) (fun p => pHash T { p with dflt := some none }) ∧ ¬ Only (HashIs T) (fun p => do let _ ← hashO T (p.dflt.getD none); pHash T p) ∧
    ¬ Only (HashIs T) (fun p => tryX (pHash T p) fun _ => some (pure 0)) :=
  ⟨notOnly (hashE T) full1 {} (by decide +kernel), notOnly (hashE T) full1 {} (by decide +kernel), notOnly (hashE T) full1 { fail := [7] } (by decide +kernel)⟩
/-- Wrong: always a bool; False for what is no Parameter; the annotations are not compared; the kinds are not compared; the defaults are compared although the names differ. -/
theorem eqWrong : ¬ Only (EqIs T) (fun i => do let r ← pEq T i; match r with | .obj u => pure (.bool (← T.truth u)) | r => pure r) ∧
    ¬ Only (EqIs T) (fun i => match i.2 with | .foreign => pure (.bool false) | _ => pEq T i) ∧
    ¬ Only (EqIs T) (fun i => match i.2 with | .of q => pEq T ({ i.1 with ann := some none }, .of { q with ann := some none }) | _ => pEq T i) ∧
    ¬ Only (EqIs T) (fun i => match i.2 with | .of q => pEq T (i.1, .of { q with kind := i.1.kind }) | _ => pEq T i) ∧
    ¬ Only (EqIs T) (fun i => match i.2 with | .of q => do let _ ← eqO T (i.1.dflt.getD none) (q.dflt.getD none); pEq T i | _ => pEq T i) :=
  ⟨notOnly (eqE T) (full1, .of full1) {} (by decide +kernel), notOnly (eqE T) (full1, .foreign) {} (by decide +kernel), notOnly (eqE T) ({ full1 with dflt := some none }, .of { full1 with dflt := some none, ann := some (some 1) }) {} (by decide +kernel),
    notOnly (eqE T) (full1, .of { full1 with kind := some .kwOnly }) {} (by decide +kernel), notOnly (eqE T) (full1, .of { full1 with name := some (cs "b") }) {} (by decide +kernel)⟩
end PyLean.CoreLibs.InspectMod
