import PyLean.CoreLibs.InspectMod.SigWrong

/-! What the registry names: for each function its exact statement, and that wrong functions do not have it. `type_of%` stands for the statement of the theorem after it. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

/-- The five members of `_ParameterKind`, :2657-2661, made one after the other: the int, `_value_` and the description. -/
def kinds : List (Nat × Nat × PStr) := (["positional-only", "positional or keyword", "variadic positional", "keyword-only", "variadic keyword"].map cs).foldl (fun l d => l ++ [kindNew l.length d]) []
def allKinds : List Kind := [.posOnly, .posKw, .varPos, .kwOnly, .varKw]
def KindRow : Prop :=
  (∀ (D : Type) (n : Nat) (d : D), kindNew n d = (n, n, d)) ∧ kinds = allKinds.map (fun k => (k.num, k.num, k.desc)) ∧
  allKinds.map kindStr = ["POSITIONAL_ONLY", "POSITIONAL_OR_KEYWORD", "VAR_POSITIONAL", "KEYWORD_ONLY", "VAR_KEYWORD"].map cs ∧
  -- Wrong: numbers from 1, as `enum.auto` has them; the description as the value; the description as the text.
  (¬ ∀ (D : Type) (n : Nat) (d : D), (n + 1, n + 1, d) = (n, n, d)) ∧ (¬ ∀ (n d : Nat), (n, d, d) = (n, n, d)) ∧ allKinds.map Kind.desc ≠ allKinds.map kindStr
theorem kindRow_proven : KindRow := ⟨fun _ _ _ => rfl, by decide +kernel, by decide +kernel, fun h => absurd (h Nat 0 0) (by decide), fun h => absurd (h 0 1) (by decide), by decide +kernel⟩

def ParamInitRow : Prop := (∀ (ω U : Type) (W : World ω U), Only (InitIs W) (pInit W)) ∧ (type_of% initWrong)
theorem paramInitRow_proven : ParamInitRow := ⟨fun _ _ W => only (init_iff W), initWrong⟩
def ParamGetRow : Prop :=
  (∀ (ω U : Type), Only (fun (p : Slots U) => SlotIs (σ := ω) (β := PStr) (U := U) "_name" p.name) pName ∧ Only (fun (p : Slots U) => SlotIs (σ := ω) (β := Option U) (U := U) "_default" p.dflt) pDefault ∧
    Only (fun (p : Slots U) => SlotIs (σ := ω) (β := Option U) (U := U) "_annotation" p.ann) pAnnotation ∧ Only (fun (p : Slots U) => SlotIs (σ := ω) (β := Kind) (U := U) "_kind" p.kind) pKind) ∧ (type_of% gettersWrong)
theorem paramGetRow_proven : ParamGetRow := ⟨fun _ _ => ⟨nameE, defaultE, annotationE, kindE⟩, gettersWrong⟩
/-- The pickle of an object with all slots, loaded into the object that the constructor makes of the arguments, gives the same slots. -/
def ParamPickleRow : Prop :=
  (∀ (ω U : Type), Only (ReduceIs (ω := ω) (U := U)) pReduce ∧ Only (SetIs (ω := ω) (U := U)) pSetstate) ∧
  (∀ (ω U : Type) (p : Param U) (q : Slots U) (w : ω), ∃ st, pReduce p.slots w = (.ok ((p.name, p.kind), st), w) ∧
    pSetstate st ({ q with name := some p.name, kind := some p.kind }, w) = (.ok (), p.slots, w)) ∧ (type_of% pickleWrong)
theorem paramPickleRow_proven : ParamPickleRow := ⟨fun _ _ => ⟨reduceE, setE⟩, fun _ _ _ _ _ => ⟨_, rfl, rfl⟩, pickleWrong⟩
/-- A plain name: an identifier that is no keyword. -/
def ParamReplaceRow : Prop :=
  (∀ (ω U : Type) (W : World ω U), Only (ReplaceIs W) (pReplace W)) ∧
  (∀ (ω U : Type) (W : World ω U) (p : Param U) (w : ω), isIdent p.name = true → (p.kind = .posOnly ∨ isKeyword p.name = false) → (p.kind = .varPos ∨ p.kind = .varKw → p.dflt = none) →
    pReplace W (p.slots, none, none, none, none) w = (.ok p.slots, w)) ∧ (type_of% replaceWrong)
theorem replace_same {ω U : Type} (W : World ω U) (p : Param U) (w : ω) (h1 : isIdent p.name = true) (h2 : p.kind = .posOnly ∨ isKeyword p.name = false) (h3 : p.kind = .varPos ∨ p.kind = .varKw → p.dflt = none) :
    pReplace W (p.slots, none, none, none, none) w = (.ok p.slots, w) := by
  refine ((replaceE W _ _ _).1 ?_).symm
  unfold ReplaceIs Param.slots
  simp only [SlotIs, Option.map_some, Option.some.injEq, reduceCtorEq, false_implies, and_true, forall_eq']
  refine ⟨(.ok (), p.slots, w), ?_, fun _ => rfl, by simp⟩
  unfold InitIs Ask getKind
  simp only [pure_run, Prod.mk.injEq, reduceCtorEq, false_and, false_implies, implies_true, true_and, Except.ok.injEq]
  rintro a w' ⟨rfl, rfl⟩
  rw [if_neg (fun h => h.1 (h3 h.2))]
  exact ⟨_, _, .good _ _ h1 h2, fun n hn => by cases hn; exact ⟨rfl, rfl⟩, by simp⟩
theorem paramReplaceRow_proven : ParamReplaceRow := ⟨fun _ _ W => replaceE W, fun _ _ W p w h1 h2 h3 => replace_same W p w h1 h2 h3, replaceWrong⟩
def ParamTextRow : Prop := (∀ (ω U : Type) (W : World ω U), Only (FormatIs W) (pFormat W) ∧ Only (fun p => FormatIs W (p, true)) (pStr W) ∧ Only (ReprIs W) (pRepr W)) ∧ (type_of% formatWrong) ∧ (type_of% strWrong)
theorem paramTextRow_proven : ParamTextRow := ⟨fun _ _ W => ⟨formatE W, strE W, reprE W⟩, formatWrong, strWrong⟩
def ParamHashRow : Prop := (∀ (ω U : Type) (W : World ω U), Only (HashIs W) (pHash W)) ∧ (type_of% hashWrong)
theorem paramHashRow_proven : ParamHashRow := ⟨fun _ _ W => hashE W, hashWrong⟩
def ParamEqRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : World ω U), Only (EqIs W) (pEq W)) ∧ (type_of% eqWrong)
theorem paramEqRow_proven : ParamEqRow := ⟨fun _ _ _ W => eqE W, eqWrong⟩

def SigInitRow : Prop :=
  (∀ (U : Type), Only (SInitIs (U := U)) sInit) ∧
  (∀ (U : Type) (l : Items U) (a : Option U) (s : SigS U) (ps : List (Param U)), (sInit (some l, a, true) s : Out (Exc U) (SigS U) Unit) = (.ok (), ⟨some ps, some a⟩) →
    (∀ p ∈ ps, p.kind = .varPos ∨ p.kind = .varKw → p.dflt = none) → ps = l.items ∧ Valid ps) ∧ (type_of% sInitWrong)
theorem sigInitRow_proven : SigInitRow := ⟨fun _ => sInitE, fun _ _ _ _ _ h h0 => init_valid h h0, sInitWrong⟩
def SigSlotRow : Prop :=
  (∀ (σ U : Type), Only (fun s => SlotIsC (σ := σ) (β := List (Param U)) (U := U) "Signature" "_parameters" (SigS.params s)) sParams ∧
    Only (fun s => SlotIsC (σ := σ) (β := Option U) (U := U) "Signature" "_return_annotation" (SigS.ret s)) sRet ∧ Only (SReduceIs (σ := σ) (U := U)) sReduce ∧ Only (SSetIs (U := U)) sSetstate) ∧
  (∀ (σ U : Type) (s : Sig U) (r : Option (Option U)) (w : σ), ∃ st, (sReduce ⟨some s.params, some s.ret⟩ w : Out (Exc U) σ _) = (.ok (s.params, st), w) ∧
    (sSetstate st ⟨some s.params, r⟩ : Out (Exc U) (SigS U) Unit) = (.ok (), ⟨some s.params, some s.ret⟩)) ∧ (type_of% sSlotsWrong)
theorem sigSlotRow_proven : SigSlotRow := ⟨fun _ _ => ⟨sParamsE, sRetE, sReduceE, sSetE⟩, fun _ _ _ _ _ => ⟨_, rfl, rfl⟩, sSlotsWrong⟩
def SigReplaceRow : Prop := (∀ (σ U : Type), Only (SReplaceIs (σ := σ) (U := U)) sReplace) ∧ (type_of% sReplaceWrong)
theorem sigReplaceRow_proven : SigReplaceRow := ⟨fun _ _ => sReplaceE, sReplaceWrong⟩
def SigEqRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : World ω U), Only (SEqIs W) (sEq W)) ∧ (type_of% sEqWrong)
theorem sigEqRow_proven : SigEqRow := ⟨fun _ _ _ W => sEqE W, sEqWrong⟩
def SigHashRow : Prop := (∀ (ω U : Type) (W : World ω U), Only (SHashIs W) (sHash W)) ∧ (type_of% sHashWrong)
theorem sigHashRow_proven : SigHashRow := ⟨fun _ _ W => sHashE W, sHashWrong⟩
def SigFormatRow : Prop := (∀ (ω U : Type) (W : World ω U), Only (SFormatIs W) (sFormat W)) ∧ (type_of% sFormatWrong)
theorem sigFormatRow_proven : SigFormatRow := ⟨fun _ _ W => sFormatE W, sFormatWrong⟩
def SigTextRow : Prop := (∀ (ω U : Type) (W : World ω U), Only (fun s => SFormatIs W (s, none, true)) (sStr W) ∧ Only (SReprIs W) (sRepr W)) ∧ (type_of% sStrWrong)
theorem sigTextRow_proven : SigTextRow := ⟨fun _ _ W => ⟨sStrE W, sReprE W⟩, sStrWrong⟩

def BindRow : Prop := (∀ (U : Type), IsBind (U := U) bind) ∧ (type_of% bindWrong)
theorem bindRow_proven : BindRow := ⟨fun _ => isBind, bindWrong⟩
def Bind1Row : Prop := (∀ (U : Type), IsBind1 (U := U) false (bind false) ∧ IsBind1 (U := U) true (bind true)) ∧ (type_of% bind1Wrong)
theorem bind1Row_proven : Bind1Row := ⟨fun _ => ⟨isBind1 false, isBind1 true⟩, bind1Wrong⟩
def BArgsRow : Prop :=
  (∀ (U : Type), OnlyP (ArgsIs (U := U)) (fun i => argsOf i.1 i.2) ∧ OnlyP (KwargsIs (U := U)) (fun i => kwargsAll i.1 i.2 false [])) ∧ (type_of% argsWrong)
theorem bArgsRow_proven : BArgsRow := ⟨fun _ => ⟨argsE, kwargsE⟩, argsWrong⟩
def BDefaultsRow : Prop := (∀ (U : Type), IsDefaults (U := U) withDefaults) ∧ (type_of% defaultsWrong)
theorem bDefaultsRow_proven : BDefaultsRow := ⟨fun _ => isDefaults, defaultsWrong⟩
def BSlotRow : Prop :=
  (∀ (σ U G : Type), Only (BInitIs (U := U) (G := G)) bInit ∧ Only (fun b => SlotIsC (σ := σ) (β := G) (U := U) "BoundArguments" "_signature" (BA.sig b)) bSig ∧
    Only (BGetIs (U := U) (G := G) (σ := σ)) bGetstate ∧ Only (BSetIs (U := U) (G := G)) bSetstate) ∧ (type_of% bSlotsWrong)
theorem bSlotRow_proven : BSlotRow := ⟨fun _ _ _ => ⟨bInitE, bSigE, bGetE, bSetE⟩, bSlotsWrong⟩
def BEqRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : World ω U), Only (BEqIs W) (bEq W) ∧ Only (BReprIs W) (bRepr W)) ∧ (type_of% bEqWrong) ∧ (type_of% bReprWrong)
theorem bEqRow_proven : BEqRow := ⟨fun _ _ _ W => ⟨bEqE W, bReprE W⟩, bEqWrong, bReprWrong⟩
end PyLean.CoreLibs.InspectMod
