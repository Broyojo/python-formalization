import PyLean.CoreLibs.InspectMod.DocsReg

/-! Lib/inspect.py, CPython 3.15.2: `classify_class_attrs`, :548-660. -/

namespace PyLean.CoreLibs.InspectMod.Cmd

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod
set_option linter.unusedSimpArgs false

/-- More questions: `isinstance(o, (staticmethod, types.BuiltinMethodType))`, `isinstance(o, (classmethod, types.ClassMethodDescriptorType))`; `f(cls, name)`; whether an exception is an `Exception`. -/
structure K (ω U : Type) extends D ω U where
  isStat : U → M ω U Bool
  isClsm : U → M ω U Bool
  ask : U → U → PStr → M ω U U
  isExc : Exc U → Bool
inductive AK where
  | classm | static | property | method | data
  deriving DecidableEq, Repr
/-- An `Attribute`: name, kind, defining class, object. -/
structure Attribute (U : Type) where
  name : PStr
  kind : AK
  home : U
  obj : U
  deriving DecidableEq, Repr

section
variable {ω U β : Type} [DecidableEq U] (W : K ω U)

/-- `getattr(o, name, None)`. -/
def getND (o : U) (n : PStr) : M ω U U := tryX (W.getN o n) fun e => if W.isAttr e then some (pure W.none) else none
/-- :584-587. -/
def dynOf : List (PStr × U) → M ω U (List PStr)
  | [] => pure []
  | (n, v) :: l => do
    let b ← and_ (W.isDyn v) (do pure (decide ((← W.get v "fget") ≠ W.none)))
    let r ← dynOf l
    pure (if b then n :: r else r)
def dynNames : List U → M ω U (List PStr)
  | [] => pure []
  | c :: l => do let a ← dynOf W (← W.items (← W.get c "__dict__")); let r ← dynNames l; pure (a ++ r)
/-- :620-623. -/
def sameIn (g : U) (n : PStr) : List U → Option U → M ω U (Option U)
  | [], last => pure last
  | c :: l, last => do let x ← getND W c n; sameIn g n l (if x = g then some c else last)
/-- :625-631. -/
def sameMeta (cls g : U) (n : PStr) : List U → Option U → M ω U (Option U)
  | [], last => pure last
  | c :: l, last => do
    let x ← tryX (do let x ← W.ask (← W.get c "__getattr__") cls n; pure (some x)) fun e => if W.isAttr e then some (pure none) else none
    sameMeta cls g n l (if x = some g then some c else last)
/-- :613-633. -/
def homeOf (cls : U) (bases metas : List U) (g : U) (n : PStr) : M ω U (Option U) := do
  let h ← getD W.toI g "__objclass__" W.none
  if h ∈ bases then pure (some h) else sameMeta W cls g n metas (← sameIn W g n bases none)
/-- :634-639: the defining class and the object in the dict. -/
def inDicts (metas : List U) (n : PStr) (h : Option U) : List U → M ω U (Option U × U)
  | [] => pure (h, W.none)
  | c :: l => do
    if ← W.inN (← W.get c "__dict__") n then
      let d ← W.itemN (← W.get c "__dict__") n
      pure (if h.any (· ∈ metas) then h else some c, d)
    else inDicts metas n h l
/-- :646-658. -/
def kindOf (d o : U) : M ω U (AK × U) := do
  if ← W.isStat d then pure (.static, d) else if ← W.isClsm d then pure (.classm, d) else if ← W.isProp d then pure (.property, d) else if ← isRoutine W.toI o then pure (.method, o) else pure (.data, o)
/-- The body of the loop, :603-659; `old` if the name was processed. -/
def oneName (cls : U) (bases metas : List U) (old : Bool) (n : PStr) : M ω U (Option (Attribute U)) := do
  let g ← (if old ∨ n = cs "__dict__" then pure none else tryX (do let x ← W.getN cls n; pure (some x)) fun e => if W.isExc e then some (pure none) else none : M ω U (Option U))
  let h ← (match g with | none => pure none | some g => homeOf W cls bases metas g n : M ω U (Option U))
  let r ← inDicts W metas n h (bases ++ metas)
  match r.1 with
  | none => pure none
  | some h => do let k ← kindOf W r.2 (if g.getD W.none ≠ W.none then g.getD W.none else r.2); pure (some ⟨n, k.1, h, k.2⟩)
def allNames (cls : U) (bases metas : List U) : List PStr → List PStr → M ω U (List (Attribute U))
  | _, [] => pure []
  | done, n :: l => do
    let a ← oneName W cls bases metas (decide (n ∈ done)) n
    let r ← allNames cls bases metas (if a.isSome then n :: done else done) l
    pure (a.toList ++ r)
/-- `classify_class_attrs(cls)`, :576-660. -/
def classify (cls : U) : M ω U (List (Attribute U)) := do
  let m ← W.get cls "__mro__"
  let mm ← W.iter (← W.get (W.typeOf cls) "__mro__")
  let metas := mm.filter fun c => c ≠ W.typeObj ∧ c ≠ W.objectObj
  let mro ← W.iter m
  let names ← W.dir cls
  allNames W cls (cls :: mro) metas [] (names ++ (← dynNames W mro))

/-! ### The outcome -/

def DynOf (R : Out (Exc U) ω β) : List (PStr × U) → (List PStr → ω → Prop) → ω → Prop
  | [], k, s => k [] s
  | (n, v) :: l, k, s => Then (W.isDyn v s) R fun b s => if b then Then (W.get v "fget" s) R fun f s => DynOf R l (fun r s => k (if f = W.none then r else n :: r) s) s else DynOf R l k s
/-- The names of the DynamicClassAttributes with an `fget` in the dicts of these classes, in order. -/
def DynNames (R : Out (Exc U) ω β) : List U → (List PStr → ω → Prop) → ω → Prop
  | [], k, s => k [] s
  | c :: l, k, s => Then (W.get c "__dict__" s) R fun d s => Then (W.items d s) R fun i s => DynOf W R i (fun a s => DynNames R l (fun r s => k (a ++ r) s) s) s
/-- The last of these classes whose attribute, or None if it has none, is the object `g`; or `last`. -/
def SameIn (R : Out (Exc U) ω β) (g : U) (n : PStr) (k : Option U → ω → Prop) : List U → Option U → ω → Prop
  | [], last, s => k last s
  | c :: l, last, s => Tries (W.getN c n s) (fun x s => SameIn R g n k l (if x = g then some c else last) s) fun e s => if W.isAttr e then SameIn R g n k l (if W.none = g then some c else last) s else R = (.error e, s)
/-- The last of these metaclasses whose `__getattr__(cls, name)` gives `g`; an AttributeError, also of the look-up of `__getattr__`, passes it over. -/
def SameMeta (R : Out (Exc U) ω β) (cls g : U) (n : PStr) (k : Option U → ω → Prop) : List U → Option U → ω → Prop
  | [], last, s => k last s
  | c :: l, last, s =>
    let no (e : Exc U) (s : ω) : Prop := if W.isAttr e then SameMeta R cls g n k l last s else R = (.error e, s)
    Tries (W.get c "__getattr__" s) (fun f s => Tries (W.ask f cls n s) (fun x s => SameMeta R cls g n k l (if x = g then some c else last) s) no) no
/-- `__objclass__` of the object if that is the class or in its mro; else the last class in the mro, or after that the last metaclass, that gives this object. -/
def HomeOf (R : Out (Exc U) ω β) (cls : U) (bases metas : List U) (g : U) (n : PStr) (k : Option U → ω → Prop) (s : ω) : Prop :=
  Get W.toI R g "__objclass__" W.none (fun h s => if h ∈ bases then k (some h) s else SameIn W R g n (SameMeta W R cls g n k metas) bases none s) s
/-- The first class with the name in its `__dict__`, which is read again for the object there; it is the home, unless a metaclass is that already. -/
def InDicts (R : Out (Exc U) ω β) (metas : List U) (n : PStr) (h : Option U) (k : Option U → U → ω → Prop) : List U → ω → Prop
  | [], s => k h W.none s
  | c :: l, s => Then (W.get c "__dict__" s) R fun d s => Then (W.inN d n s) R fun b s => if b then Then (W.get c "__dict__" s) R fun d s => Then (W.itemN d n s) R fun x s => k (if ∃ m ∈ metas, h = some m then h else some c) x s else InDicts R metas n h k l s
/-- By the object in the dict: static method, class method or property, and then this object; else by `isroutine` of the object: method or data. -/
def KindOf (R : Out (Exc U) ω β) (d o : U) (k : AK → U → ω → Prop) (s : ω) : Prop :=
  Then (W.isStat d s) R fun b s => if b then k .static d s else Then (W.isClsm d s) R fun b s => if b then k .classm d s else Then (W.isProp d s) R fun b s => if b then k .property d s else Then (isRoutine W.toI o s) R fun b s => k (if b then .method else .data) o s
/-- One name: `getattr(cls, name)`, but not for `__dict__` and not for a name that is in the result already, where an `Exception` counts as nothing; its home; the object in the dicts. Without a home there is no entry. The object is that of `getattr`, unless there is none or it is None; then that of the dict. -/
def OneName (R : Out (Exc U) ω β) (cls : U) (bases metas : List U) (old : Prop) (n : PStr) (k : Option (Attribute U) → ω → Prop) (s : ω) : Prop :=
  let rest (g : U) (h : Option U) (s : ω) : Prop := InDicts W R metas n h (fun h d s => match h with
    | none => k none s
    | some h => KindOf W R d (if g = W.none then d else g) (fun a o s => k (some ⟨n, a, h, o⟩) s) s) (bases ++ metas) s
  (old ∨ n = cs "__dict__" → rest W.none none s) ∧ (¬ (old ∨ n = cs "__dict__") → Tries (W.getN cls n s) (fun g s => HomeOf W R cls bases metas g n (rest g) s) fun e s => if W.isExc e then rest W.none none s else R = (.error e, s))
def AllNames (R : Out (Exc U) ω β) (cls : U) (bases metas : List U) : List PStr → List PStr → (List (Attribute U) → ω → Prop) → ω → Prop
  | _, [], k, s => k [] s
  | done, n :: l, k, s => OneName W R cls bases metas (n ∈ done) n (fun a s => AllNames R cls bases metas (match a with | some _ => n :: done | none => done) l (fun r s => k (match a with | some a => a :: r | none => r) s) s) s
/-- The names of `dir(cls)`, and then those of the DynamicClassAttributes in the mro; the class stands in front of its mro, and `type` and `object` do not count as metaclasses. -/
def ClassifyIs (cls : U) (s : ω) (R : Out (Exc U) ω β) (k : List (Attribute U) → ω → Prop) : Prop :=
  Then (W.get cls "__mro__" s) R fun m s => Then (W.get (W.typeOf cls) "__mro__" s) R fun mm s => Then (W.iter mm s) R fun mm s => Then (W.iter m s) R fun mro s => Then (W.dir cls s) R fun names s =>
    DynNames W R mro (fun more s => AllNames W R cls (cls :: mro) (mm.filter fun c => ¬ (c = W.typeObj ∨ c = W.objectObj)) [] (names ++ more) k s) s

theorem dynOf_iff (R : Out (Exc U) ω β) : ∀ (l : List (PStr × U)) (k : List PStr → ω → Prop) (s : ω), DynOf W R l k s ↔ Then (dynOf W l s) R k
  | [], k, s => by unfold DynOf dynOf; rw [then_pure]
  | (n, v) :: l, k, s => by
    unfold DynOf dynOf
    simp only [then_bind, and_iff', then_pure, dynOf_iff R l]
    refine then_congr fun b s => ?_
    cases b
    · simp
    · simp only [if_true, then_bind, then_pure]
      refine then_congr fun f s => then_congr fun r s => ?_
      by_cases h : f = W.none <;> simp [h]
theorem dynNames_iff (R : Out (Exc U) ω β) : ∀ (l : List U) (k : List PStr → ω → Prop) (s : ω), DynNames W R l k s ↔ Then (dynNames W l s) R k
  | [], k, s => by unfold DynNames dynNames; rw [then_pure]
  | c :: l, k, s => by unfold DynNames dynNames; simp only [then_bind, then_pure, dynOf_iff, dynNames_iff R l]
theorem sameIn_iff (R : Out (Exc U) ω β) (g : U) (n : PStr) (k : Option U → ω → Prop) : ∀ (l : List U) (o : Option U) (s : ω), SameIn W R g n k l o s ↔ Then (sameIn W g n l o s) R k
  | [], o, s => by unfold SameIn sameIn; rw [then_pure]
  | c :: l, o, s => by
    unfold SameIn sameIn getND
    rw [then_bind, then_try]
    refine tries_congr (fun x s => sameIn_iff R g n k l _ s) fun e s => ?_
    cases W.isAttr e
    · simp
    · simp only [if_true, then_pure]; exact sameIn_iff R g n k l _ s
theorem sameMeta_iff (R : Out (Exc U) ω β) (cls g : U) (n : PStr) (k : Option U → ω → Prop) : ∀ (l : List U) (o : Option U) (s : ω), SameMeta W R cls g n k l o s ↔ Then (sameMeta W cls g n l o s) R k
  | [], o, s => by unfold SameMeta sameMeta; rw [then_pure]
  | c :: l, o, s => by
    unfold SameMeta sameMeta
    have no : ∀ (e : Exc U) (s : ω), (if W.isAttr e then SameMeta W R cls g n k l o s else R = (.error e, s)) ↔ (match (if W.isAttr e then some (pure none) else none : Option (M ω U (Option U))) with
        | some c' => Then (c' s) R fun x s => Then (sameMeta W cls g n l (if x = some g then some c else o) s) R k | none => R = (.error e, s)) := fun e s => by
      cases W.isAttr e
      · simp
      · simp only [if_true, then_pure, reduceCtorEq, if_false]; exact sameMeta_iff R cls g n k l _ s
    rw [then_bind, then_try]
    dsimp only
    simp only [no]
    rw [← tries_bind2]
    refine tries_congr (fun f s => ?_) fun e s => by cases W.isAttr e <;> exact Iff.rfl
    rw [← tries_bind2]
    refine tries_congr (fun x s => ?_) fun e s => by cases W.isAttr e <;> exact Iff.rfl
    rw [tries_pure']
    simp only [Option.some.injEq]; exact sameMeta_iff R cls g n k l _ s
where
  tries_bind2 {A B : Type} {m : M ω U A} {f : A → M ω U B} {s : ω} {k : B → ω → Prop} {h : Exc U → ω → Prop} : Tries (m s) (fun a s => Tries (f a s) k h) h ↔ Tries ((m >>= f) s) k h := by
    rw [bind_run]; rcases m s with ⟨e | a, s⟩
    · simp only [tries_error]
    · simp only [tries_ok]
  tries_pure' {A : Type} {a : A} {s : ω} {k : A → ω → Prop} {h : Exc U → ω → Prop} : Tries ((pure a : M ω U A) s) k h ↔ k a s := tries_ok ..
theorem homeOf_iff (R : Out (Exc U) ω β) (cls : U) (bases metas : List U) (g : U) (n : PStr) (k : Option U → ω → Prop) (s : ω) : HomeOf W R cls bases metas g n k s ↔ Then (homeOf W cls bases metas g n s) R k := by
  unfold HomeOf homeOf
  have e : SameMeta W R cls g n k metas = fun o s => Then (sameMeta W cls g n metas o s) R k := funext fun o => funext fun s => propext (sameMeta_iff W R cls g n k metas o s)
  simp only [then_bind, getD_iff, then_ite, then_pure, e, sameIn_iff]
theorem inDicts_iff (R : Out (Exc U) ω β) (metas : List U) (n : PStr) (h : Option U) (k : Option U → U → ω → Prop) : ∀ (l : List U) (s : ω), InDicts W R metas n h k l s ↔ Then (inDicts W metas n h l s) R fun r s => k r.1 r.2 s
  | [], s => by unfold InDicts inDicts; rw [then_pure]
  | c :: l, s => by
    unfold InDicts inDicts
    have e : (∃ m ∈ metas, h = some m) ↔ h.any (· ∈ metas) = true := by cases h <;> simp
    simp only [then_bind, then_ite, then_pure, inDicts_iff R metas n h k l, e]
theorem kindOf_iff (R : Out (Exc U) ω β) (d o : U) (k : AK → U → ω → Prop) (s : ω) : KindOf W R d o k s ↔ Then (kindOf W d o s) R fun r s => k r.1 r.2 s := by
  unfold KindOf kindOf
  simp only [then_bind, then_ite, then_pure]
  refine then_congr fun _ _ => ite_iff Iff.rfl (then_congr fun _ _ => ite_iff Iff.rfl (then_congr fun _ _ => ite_iff Iff.rfl (then_congr fun b _ => ?_)))
  cases b <;> simp
theorem oneName_iff (R : Out (Exc U) ω β) (cls : U) (bases metas : List U) (old : Prop) [Decidable old] (n : PStr) (k : Option (Attribute U) → ω → Prop) (s : ω) :
    OneName W R cls bases metas old n k s ↔ Then (oneName W cls bases metas (decide old) n s) R k := by
  have rest : ∀ (g : Option U) (h : Option U) (s : ω), InDicts W R metas n h (fun h d s => match h with
        | none => k none s
        | some h => KindOf W R d (if g.getD W.none = W.none then d else g.getD W.none) (fun a o s => k (some ⟨n, a, h, o⟩) s) s) (bases ++ metas) s ↔
      Then ((do
        let r ← inDicts W metas n h (bases ++ metas)
        match r.1 with
        | none => pure none
        | some h => do let k ← kindOf W r.2 (if g.getD W.none ≠ W.none then g.getD W.none else r.2); pure (some ⟨n, k.1, h, k.2⟩) : M ω U (Option (Attribute U))) s) R k := fun g h s => by
    rw [inDicts_iff, then_bind]; refine then_congr fun r s => ?_
    cases r.1 with
    | none => dsimp only; rw [then_pure]
    | some h => dsimp only; rw [kindOf_iff, then_bind]; simp only [then_pure, ne_eq, ite_not]
  unfold OneName oneName
  dsimp only
  rw [then_bind]
  by_cases c : old ∨ n = cs "__dict__"
  · have c' : (decide old = true ∨ n = cs "__dict__") := by simpa using c
    refine (and_iff_left fun h => absurd c h).trans ((forall_prop_of_true c).trans ?_)
    rw [if_pos c', then_pure, then_bind, then_pure]
    exact rest none none s
  · have c' : ¬ (decide old = true ∨ n = cs "__dict__") := by simpa using c
    refine (and_iff_right fun h => absurd h c).trans ((forall_prop_of_true c).trans ?_)
    rw [if_neg c']
    rw [then_caught]
    refine tries_congr (fun g s => ?_) fun e s => ?_
    · dsimp only; rw [homeOf_iff, then_bind]; exact then_congr fun h s => rest (some g) h s
    · cases W.isExc e
      · simp
      · rw [if_pos rfl, if_pos rfl]; dsimp only; rw [then_bind, then_pure]; exact rest none none s
theorem allNames_iff (R : Out (Exc U) ω β) (cls : U) (bases metas : List U) : ∀ (l done : List PStr) (k : List (Attribute U) → ω → Prop) (s : ω), AllNames W R cls bases metas done l k s ↔ Then (allNames W cls bases metas done l s) R k
  | [], done, k, s => by unfold AllNames allNames; rw [then_pure]
  | n :: l, done, k, s => by
    unfold AllNames allNames
    rw [oneName_iff, then_bind]; refine then_congr fun a s => ?_
    rw [allNames_iff R cls bases metas l, then_bind]
    cases a <;> simp [then_pure]
theorem classifyE : Only (ClassifyIs W) (classify W) := only fun cls s R k => by
  unfold ClassifyIs classify
  simp only [then_bind, dynNames_iff, allNames_iff, not_or, ne_eq]
end

/-! ### A small outside -/

/-- 500 is a class with the bases 501 and `object`; its metaclass 502 has 503 and `type` behind it. The dict 510 of 500 has `s` (a staticmethod), `p` (a property), `m` (a function), `e` (whose `getattr` raises); that of 501, 511, has `m`, `c` (a classmethod), `d` (a plain value) and the DynamicClassAttribute 526 as `y`;
that of 502, 512, has `t`, which the metaclass gives by `__getattr__`. `g` is in `dir` alone. 505 has `__objclass__` 501. -/
def Kv : K Sm Nat := { Dv with
  typeOf := fun o => if o = 500 then 502 else 100 + o
  get := fun o n => look 11 [o, nameNum n] (([((500, "__mro__"), 530), ((502, "__mro__"), 531), ((500, "__dict__"), 510), ((501, "__dict__"), 511), ((502, "__dict__"), 512), ((503, "__dict__"), 513), ((2, "__dict__"), 514), ((526, "fget"), 527), ((505, "__objclass__"), 501), ((502, "__getattr__"), 540)] : List ((Nat × String) × Nat)).lookup (o, n))
  iter := fun o => op 20 [o] (if o = 530 then [500, 501, 2] else [502, 503, 1, 2])
  dir := fun o => op 43 [o] [cs "s", cs "p", cs "m", cs "e", cs "c", cs "d", cs "h", cs "t", cs "g", cs "y"]
  items := fun o => op 44 [o] (if o = 511 then [(cs "d", 525), (cs "y", 526)] else [])
  isDyn := fun o => op 35 [o] (o = 526)
  getN := fun o n => if n = cs "e" ∨ n = cs "g" then err "ValueError" [] else look 32 (o :: n) (if n = cs "h" then some 505 else if n = cs "t" then (if o = 500 then some 550 else none) else if n = cs "y" then some 551 else if n = cs "c" then some 552 else if n = cs "d" then some 525 else if n = cs "s" ∨ n = cs "m" then (if o = 500 then some 210 else some 211) else some 520)
  inN := fun d n => op 39 (d :: n) (d = 510 ∧ n ∈ [cs "s", cs "p", cs "m", cs "e"] ∨ d = 511 ∧ n ∈ [cs "m", cs "c", cs "d", cs "y", cs "h"] ∨ d = 512 ∧ n = cs "t")
  itemN := fun d n => op 40 (d :: n) (if n = cs "s" then 521 else if n = cs "p" then 520 else if n = cs "m" then 210 else if n = cs "c" then 522 else if n = cs "y" then 526 else 525)
  isProp := fun o => op 33 [o] (o = 520)
  isStat := fun o => op 70 [o] (o = 521)
  isClsm := fun o => op 71 [o] (o = 522)
  ask := fun f c n => if n = cs "t" then op 72 (f :: c :: n) 550 else err "AttributeError" []
  isExc := fun e => match e with | .py _ _ => true | _ => false }
/-- Wrong `classify_class_attrs`: an exception of `getattr` passes; the metaclasses are not looked at; the object of a static method is that of `getattr`; a DynamicClassAttribute is not looked for; the class that is asked is always the home; a name without a home is there, with the class. -/
theorem classifyWrong : ¬ Only (ClassifyIs Kv) (classify { Kv with isExc := fun _ => false }) ∧ ¬ Only (ClassifyIs Kv) (classify { Kv with typeOf := fun o => o }) ∧ ¬ Only (ClassifyIs Kv) (classify { Kv with isStat := fun _ => pure false }) ∧
    ¬ Only (ClassifyIs Kv) (classify { Kv with isDyn := fun _ => pure false }) ∧ ¬ Only (ClassifyIs Kv) (fun c => do pure ((← classify Kv c).map fun a => { a with home := c })) ∧ ¬ Only (ClassifyIs Kv) (fun c => do pure ((← classify Kv c) ++ [⟨cs "g", .data, c, 550⟩])) :=
  ⟨notOnly (classifyE Kv) 500 s0 (by decide +kernel), notOnly (classifyE Kv) 500 s0 (by decide +kernel), notOnly (classifyE Kv) 500 s0 (by decide +kernel), notOnly (classifyE Kv) 500 s0 (by decide +kernel), notOnly (classifyE Kv) 500 s0 (by decide +kernel), notOnly (classifyE Kv) 500 s0 (by decide +kernel)⟩
/-- All of it for the class 500: `g` is found nowhere; `h` has an `__objclass__`, but the dict decides; `t` is of the metaclass; the DynamicClassAttribute is once in the result. -/
theorem classifyExample : (classify Kv 500 s0).1 = .ok [⟨cs "s", .static, 500, 521⟩, ⟨cs "p", .property, 500, 520⟩, ⟨cs "m", .method, 500, 210⟩, ⟨cs "e", .data, 500, 525⟩, ⟨cs "c", .classm, 501, 522⟩, ⟨cs "d", .data, 501, 525⟩, ⟨cs "h", .data, 501, 505⟩, ⟨cs "t", .data, 502, 550⟩,
    ⟨cs "y", .data, 501, 551⟩, ⟨cs "y", .data, 501, 526⟩] := by decide +kernel
def ClassifyRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : K ω U), Only (ClassifyIs W) (classify W)) ∧ (type_of% classifyWrong) ∧ (type_of% classifyExample)
theorem classifyRow_proven : ClassifyRow := ⟨fun _ _ _ W => classifyE W, classifyWrong, classifyExample⟩

end PyLean.CoreLibs.InspectMod.Cmd
