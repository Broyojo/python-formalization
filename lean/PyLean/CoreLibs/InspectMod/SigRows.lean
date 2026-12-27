import PyLean.CoreLibs.InspectMod.Sig

/-! What the methods of `Signature` do, for every list of parameters and every outside. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U σ A α β γ : Type} (W : World ω U)

/-- An attribute that is not set is an AttributeError with the name of its slot. -/
def SlotIsC (c n : String) (o : Option A) (s : σ) (R : Out (Exc U) σ β) (k : A → σ → Prop) : Prop :=
  (∀ a, o = some a → k a s) ∧ (o = none → R = (.error (.py "AttributeError" (cs ("'inspect." ++ c ++ "' object has no attribute '" ++ n ++ "'"))), s))
theorem slotC_iff (c n : String) (o : Option A) (s : σ) (R : Out (Exc U) σ β) (k : A → σ → Prop) : SlotIsC c n o s R k ↔ Then ((slotC c n o : XM (Exc U) σ A) s) R k := by
  unfold SlotIsC slotC
  cases o with
  | none => rw [then_err]; simp
  | some a => rw [then_pure]; simp

/-! ### `__init__` -/

def plain (p : Param U) : Prop := p.kind = .posOnly ∨ p.kind = .posKw
instance (p : Param U) : Decidable (plain p) := inferInstanceAs (Decidable (_ ∨ _))
/-- The kind of the last parameter, POSITIONAL_ONLY if there is none. -/
def lastKind (pre : List (Param U)) : Kind := (pre.getLast?.map (·.kind)).getD .posOnly
/-- The first rule that `p` breaks after the parameters `pre`, which break none: a second `*args` or `**kwargs`; a kind that belongs before one that is there; a positional parameter without default after
one with a default; a name that is there. -/
def broken (pre : List (Param U)) (p : Param U) : Option PStr :=
  if (p.kind = .varPos ∨ p.kind = .varKw) ∧ ∃ q ∈ pre, q.kind = p.kind then some (cs "more than one " ++ p.kind.desc ++ cs " parameter")
  else if ∃ q ∈ pre, p.kind.num < q.kind.num then some (cs "wrong parameter order: " ++ (lastKind pre).desc ++ cs " parameter before " ++ p.kind.desc ++ cs " parameter")
  else if plain p ∧ p.dflt = none ∧ ∃ q ∈ pre, plain q ∧ q.dflt ≠ none then some (cs "non-default argument follows default argument")
  else if p.name ∈ pre.map (·.name) then some (cs "duplicate parameter name: " ++ repr p.name)
  else none
/-- No parameter breaks a rule. -/
def Fine (ps : List (Param U)) : Prop := ∀ pre p post, ps = pre ++ p :: post → broken pre p = none
/-- The first parameter that breaks a rule is a ValueError, also if the iterable would raise later; if there is none, the exception of the iterable, or the parameters. -/
def BuildIs (ps : List (Param U)) (stop : Option (Exc U)) (r : Except (Exc U) (List (Param U))) : Prop :=
  (∃ pre p post m, ps = pre ++ p :: post ∧ Fine pre ∧ broken pre p = some m ∧ r = .error (.py "ValueError" m)) ∨ Fine ps ∧ (∀ e, stop = some e → r = .error e) ∧ (stop = none → r = .ok ps)

/-- One parameter after the other. -/
def go (stop : Option (Exc U)) (pre : List (Param U)) : List (Param U) → Except (Exc U) (List (Param U))
  | [] => match stop with | none => .ok pre | some e => .error e
  | p :: ps => match broken pre p with
    | some m => .error (.py "ValueError" m)
    | none => go stop (pre ++ [p]) ps
/-- The variables of the loop after the parameters `pre`. -/
structure Inv (pre : List (Param U)) (top : Kind) (sd : Bool) (sv : List Kind) : Prop where
  top_ : top = lastKind pre
  max : ∀ q ∈ pre, q.kind.num ≤ top.num
  sd_ : sd = true ↔ ∃ q ∈ pre, plain q ∧ q.dflt ≠ none
  sv_ : ∀ k, k = .varPos ∨ k = .varKw → (k ∈ sv ↔ ∃ q ∈ pre, q.kind = k)
theorem top_lt {pre : List (Param U)} {top : Kind} {sd : Bool} {sv : List Kind} (h : Inv pre top sd sv) (p : Param U) : p.kind.num < top.num ↔ ∃ q ∈ pre, p.kind.num < q.kind.num := by
  constructor
  · intro hl
    have ht := h.top_
    unfold lastKind at ht
    cases hg : pre.getLast? with
    | none => rw [hg] at ht; simp at ht; subst ht; simp [Kind.num] at hl
    | some q => rw [hg] at ht; simp at ht; exact ⟨q, List.mem_of_getLast? hg, by rw [← ht]; exact hl⟩
  · rintro ⟨q, hq, hl⟩; exact Nat.lt_of_lt_of_le hl (h.max q hq)
theorem build_go (stop : Option (Exc U)) : ∀ (ps pre : List (Param U)) (top : Kind) (sd : Bool) (sv : List Kind), Inv pre top sd sv → build stop ps top sd sv pre = go stop pre ps
  | [], pre, _, _, _, _ => by unfold build go; rfl
  | p :: ps, pre, top, sd, sv, h => by
    unfold build go broken
    by_cases h1 : (p.kind = .varPos ∨ p.kind = .varKw) ∧ p.kind ∈ sv
    · rw [if_pos h1, if_pos ⟨h1.1, (h.sv_ _ h1.1).1 h1.2⟩]; rfl
    · have n1 : ¬ ((p.kind = .varPos ∨ p.kind = .varKw) ∧ ∃ q ∈ pre, q.kind = p.kind) := fun h' => h1 ⟨h'.1, (h.sv_ _ h'.1).2 h'.2⟩
      rw [if_neg h1, if_neg n1]
      dsimp only
      by_cases h2 : p.kind.num < top.num
      · rw [if_pos h2, if_pos ((top_lt h p).1 h2), h.top_]; rfl
      · have n2 : ¬ ∃ q ∈ pre, p.kind.num < q.kind.num := fun h' => h2 ((top_lt h p).2 h')
        rw [if_neg h2, if_neg n2]
        by_cases h3 : (p.kind = .posOnly ∨ p.kind = .posKw) ∧ p.dflt = none ∧ sd = true
        · rw [if_pos h3, if_pos ⟨h3.1, h3.2.1, h.sd_.1 h3.2.2⟩]; rfl
        · have n3 : ¬ (plain p ∧ p.dflt = none ∧ ∃ q ∈ pre, plain q ∧ q.dflt ≠ none) := fun h' => h3 ⟨h'.1, h'.2.1, h.sd_.2 h'.2.2⟩
          rw [if_neg h3, if_neg n3]
          by_cases h4 : p.name ∈ pre.map (·.name)
          · rw [if_pos h4, if_pos h4]; rfl
          · rw [if_neg h4, if_neg h4]
            refine build_go stop ps (pre ++ [p]) _ _ _ ⟨?_, ?_, ?_, ?_⟩
            · have : (if p.kind.num > top.num then p.kind else top) = p.kind := by
                split
                · rfl
                · have : p.kind.num = top.num := by omega
                  cases hp : p.kind <;> cases ht : top <;> simp [hp, ht, Kind.num] at this ⊢
              rw [this]; simp [lastKind]
            · intro q hq
              have hle : top.num ≤ (if p.kind.num > top.num then p.kind else top).num ∧ p.kind.num ≤ (if p.kind.num > top.num then p.kind else top).num := by split <;> constructor <;> omega
              rcases List.mem_append.1 hq with hq | hq
              · exact Nat.le_trans (h.max q hq) hle.1
              · rw [List.mem_singleton.1 hq]; exact hle.2
            · have : (sd || ((decide (p.kind = .posOnly) || decide (p.kind = .posKw)) && p.dflt.isSome)) = true ↔ sd = true ∨ (plain p ∧ p.dflt ≠ none) := by
                cases p.dflt <;> simp [plain]
              rw [this, h.sd_]; simp only [List.mem_append, List.mem_singleton]
              constructor
              · rintro (⟨q, hq, h⟩ | h)
                · exact ⟨q, .inl hq, h⟩
                · exact ⟨p, .inr rfl, h⟩
              · rintro ⟨q, hq | rfl, h⟩
                · exact .inl ⟨q, hq, h⟩
                · exact .inr h
            · intro k hk
              have : k ∈ (if p.kind = .varPos ∨ p.kind = .varKw then p.kind :: sv else sv) ↔ k = p.kind ∨ k ∈ sv := by
                split
                · simp
                · rename_i hn; exact ⟨.inr, fun h => h.resolve_left fun e => hn (e ▸ hk)⟩
              rw [this, h.sv_ k hk]; simp only [List.mem_append, List.mem_singleton]
              constructor
              · rintro (rfl | ⟨q, hq, h⟩)
                · exact ⟨p, .inr rfl, rfl⟩
                · exact ⟨q, .inl hq, h⟩
              · rintro ⟨q, hq | rfl, h⟩
                · exact .inr ⟨q, hq, h⟩
                · exact .inl h.symm
theorem fine_snoc {pre : List (Param U)} {p : Param U} (h : Fine pre) (hb : broken pre p = none) : Fine (pre ++ [p]) := by
  intro a q post e
  rcases List.eq_nil_or_concat post with rfl | ⟨post, x, rfl⟩
  · have := List.append_inj' e rfl
    obtain ⟨rfl, h2⟩ := this
    simp at h2; subst h2; exact hb
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
    exact h a q post (List.append_inj' e rfl).1
theorem go_iff (stop : Option (Exc U)) : ∀ (ps pre : List (Param U)) (r : Except (Exc U) (List (Param U))), Fine pre →
    (((∃ a p post m, pre ++ ps = a ++ p :: post ∧ Fine a ∧ broken a p = some m ∧ r = .error (.py "ValueError" m)) ∨ Fine (pre ++ ps) ∧ (∀ e, stop = some e → r = .error e) ∧ (stop = none → r = .ok (pre ++ ps))) ↔
      r = go stop pre ps)
  | [], pre, r, h => by
    rw [List.append_nil]
    have h1 : ¬ ∃ a p post m, pre = a ++ p :: post ∧ Fine a ∧ broken a p = some m ∧ r = .error (.py "ValueError" m) := by
      rintro ⟨a, p, post, m, e, _, hb, _⟩; rw [h a p post e] at hb; simp at hb
    simp only [h1, h, true_and, false_or]
    unfold go; cases stop <;> simp
  | p :: ps, pre, r, h => by
    unfold go
    cases hb : broken pre p with
    | none =>
      have := go_iff stop ps (pre ++ [p]) r (fine_snoc h hb)
      rw [List.append_assoc, List.singleton_append] at this; exact this
    | some m =>
      dsimp only
      constructor
      · rintro (⟨a, q, post, m', e, ha, hq, rfl⟩ | ⟨hf, _⟩)
        · rcases List.append_eq_append_iff.1 e with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
          · cases c with
            | nil => simp at h1 h2; obtain ⟨rfl, rfl⟩ := h2; subst h1; rw [hb] at hq; simp at hq; rw [hq]
            | cons x c => simp at h2; obtain ⟨rfl, _⟩ := h2; rw [ha pre p c h1] at hb; simp at hb
          · cases c with
            | nil => simp at h1 h2; obtain ⟨rfl, rfl⟩ := h2; subst h1; rw [hb] at hq; simp at hq; rw [hq]
            | cons x c => simp at h2; obtain ⟨rfl, _⟩ := h2; rw [h a q c h1] at hq; simp at hq
        · rw [hf pre p ps rfl] at hb; simp at hb
      · rintro rfl; exact .inl ⟨pre, p, ps, m, rfl, h, hb, rfl⟩
theorem build_iff (ps : List (Param U)) (stop : Option (Exc U)) (r : Except (Exc U) (List (Param U))) : BuildIs ps stop r ↔ r = build stop ps .posOnly false [] [] := by
  rw [build_go stop ps [] .posOnly false [] ⟨rfl, by simp, by simp, by simp⟩]
  exact go_iff stop ps [] r (by intro a p post e; simp at e)

/-- `Signature.__init__`: no parameters for None; with validation the rules above; without it the parameters by name, where the last one of a name takes the place of the first. The object gets both slots
at the end, or stays as it is if there is an exception. -/
def SInitIs (i : Option (Items U) × Option U × Bool) (s : SigS U) (R : Out (Exc U) (SigS U) β) (k : Unit → SigS U → Prop) : Prop :=
  ∃ r, (match i.1 with
      | none => r = .ok []
      | some l => if i.2.2 then BuildIs l.items l.stop r else (∀ e, l.stop = some e → r = .error e) ∧ (l.stop = none → r = .ok (byNameD l.items))) ∧
    (∀ l, r = .ok l → k () ⟨some l, some i.2.1⟩) ∧ ∀ e, r = .error e → R = (.error e, s)
theorem sInit_iff (i : Option (Items U) × Option U × Bool) (s : SigS U) (R : Out (Exc U) (SigS U) β) (k : Unit → SigS U → Prop) : SInitIs i s R k ↔ Then (sInit i s) R k := by
  obtain ⟨l, a, v⟩ := i
  have key : ∀ r : Except (Exc U) (List (Param U)), (∃ r', r' = r ∧ (∀ l, r' = .ok l → k () ⟨some l, some a⟩) ∧ ∀ e, r' = .error e → R = (.error e, s)) ↔
      Then (match r with | .ok l => (.ok (), ⟨some l, some a⟩) | .error e => (.error e, s) : Out (Exc U) (SigS U) Unit) R k := by
    intro r
    simp only [exists_eq_left]
    cases r with
    | ok l => dsimp only; rw [then_ok]; simp
    | error e => dsimp only; rw [then_error]; simp
  unfold SInitIs sInit
  dsimp only
  cases l with
  | none => exact key _
  | some l =>
    cases v with
    | true => simp only [if_true, build_iff]; exact key _
    | false =>
      simp only [Bool.false_eq_true, if_false]
      cases h : l.stop with
      | none => simpa using key (.ok (byNameD l.items))
      | some e => simpa using key (.error e)
theorem sInitE : Only (SInitIs (U := U)) sInit := only sInit_iff

/-- What the constructor lets pass is what a call can work with, as no `Parameter` for `*args` or `**kwargs` has a default. -/
theorem fine_valid : ∀ (ps : List (Param U)), Fine ps → (∀ p ∈ ps, p.kind = .varPos ∨ p.kind = .varKw → p.dflt = none) → Valid ps := by
  intro ps h h0
  suffices H : ∀ (n : Nat) (ps : List (Param U)), ps.length = n → Fine ps → ps.Pairwise (fun p q => p.kind.num ≤ q.kind.num ∧ (p.kind = q.kind → p.kind ≠ .varPos ∧ p.kind ≠ .varKw)) ∧ (ps.map (·.name)).Nodup from
    ⟨(H _ ps rfl h).1, (H _ ps rfl h).2, h0⟩
  intro n
  induction n with
  | zero => intro ps hl _; simp at hl; subst hl; simp
  | succ n ih =>
    intro ps hl h
    rcases List.eq_nil_or_concat ps with rfl | ⟨pre, p, rfl⟩
    · simp
    · rw [List.concat_eq_append] at h hl ⊢
      have hf : Fine pre := fun a q post e => h a q (post ++ [p]) (by rw [e]; simp)
      obtain ⟨i1, i2⟩ := ih pre (by simpa using hl) hf
      have hb := h pre p [] rfl
      unfold broken at hb
      split at hb; · simp at hb
      rename_i b1
      split at hb; · simp at hb
      rename_i b2
      split at hb; · simp at hb
      split at hb; · simp at hb
      rename_i b4
      refine ⟨List.pairwise_append.2 ⟨i1, by simp, fun q hq x hx => ?_⟩, ?_⟩
      · obtain rfl := List.mem_singleton.1 hx
        refine ⟨Nat.le_of_not_lt fun hlt => b2 ⟨q, hq, hlt⟩, fun e => ?_⟩
        rw [e]; exact ⟨fun e' => b1 ⟨.inl e', q, hq, e⟩, fun e' => b1 ⟨.inr e', q, hq, e⟩⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨i2, by simp, fun a ha b hb e => ?_⟩
        simp at hb; subst hb; subst e; exact b4 ha
theorem init_valid {l : Items U} {a : Option U} {s : SigS U} {ps : List (Param U)} (h : (sInit (some l, a, true) s : Out (Exc U) (SigS U) Unit) = (.ok (), ⟨some ps, some a⟩))
    (h0 : ∀ p ∈ ps, p.kind = .varPos ∨ p.kind = .varKw → p.dflt = none) : ps = l.items ∧ Valid ps := by
  unfold sInit at h
  dsimp only at h
  rw [if_pos rfl] at h
  cases hb : build l.stop l.items .posOnly false [] [] with
  | error e => rw [hb] at h; simp at h
  | ok qs =>
    rw [hb] at h; simp at h; subst h
    rcases (build_iff _ _ _).2 hb.symm with ⟨_, _, _, _, _, _, _, h⟩ | ⟨h1, h2, h3⟩
    · simp at h
    · cases hs : l.stop with
      | some e => have := h2 e hs; simp at this
      | none => have := h3 hs; simp at this; subst this; exact ⟨rfl, fine_valid _ h1 h0⟩

/-! ### Slots, pickling, `replace` -/

theorem sParamsE : Only (fun s => SlotIsC (σ := σ) (β := List (Param U)) (U := U) "Signature" "_parameters" (SigS.params s)) sParams := only fun _ _ _ _ => slotC_iff ..
theorem sRetE : Only (fun s => SlotIsC (σ := σ) (β := Option U) (U := U) "Signature" "_return_annotation" (SigS.ret s)) sRet := only fun _ _ _ _ => slotC_iff ..
def SReduceIs (s : SigS U) (w : σ) (R : Out (Exc U) σ β) (k : List (Param U) × List (PStr × Option U) → σ → Prop) : Prop :=
  SlotIsC "Signature" "_parameters" s.params w R fun p w => SlotIsC "Signature" "_return_annotation" s.ret w R fun r w => k (p, [(cs "_return_annotation", r)]) w
theorem sReduceE : Only (SReduceIs (σ := σ) (U := U)) sReduce := only fun s w R k => by unfold SReduceIs sReduce sParams sRet; simp only [then_bind, then_pure, slotC_iff]
def SSetIs (d : List (PStr × Option U)) (s : SigS U) (R : Out (Exc U) (SigS U) β) (k : Unit → SigS U → Prop) : Prop :=
  (d.lookup (cs "_return_annotation") = none → R = (.error (.py "KeyError" (repr (cs "_return_annotation"))), s)) ∧ ∀ r, d.lookup (cs "_return_annotation") = some r → k () ⟨s.params, some r⟩
theorem sSetE : Only (SSetIs (U := U)) sSetstate := only fun d s R k => by
  unfold SSetIs sSetstate item
  rw [then_bind]
  cases d.lookup (cs "_return_annotation") with
  | none => rw [then_err]; simp
  | some r => rw [then_pure]; unfold setRet; rw [then_ok]; simp

/-- `replace`: what is not given is taken from the object, the parameters first; then the constructor with validation, for a new object. `parameters=None` gives a signature without parameters. -/
def SReplaceIs (i : SigS U × Option (Option (Items U)) × Option (Option U)) (w : σ) (R : Out (Exc U) σ β) (k : SigS U → σ → Prop) : Prop :=
  let next (p : Option (Items U)) (w : σ) : Prop :=
    let make (r : Option U) (w : σ) : Prop := ∃ R1 : Out (Exc U) (SigS U) Unit, (SInitIs (p, r, true) {} R1 fun v s => R1 = (.ok v, s)) ∧ (R1.1 = .ok () → k R1.2 w) ∧ ∀ e, R1.1 = .error e → R = (.error e, w)
    match i.2.2 with | some r => make r w | none => SlotIsC "Signature" "_return_annotation" i.1.ret w R make
  match i.2.1 with | some p => next p w | none => SlotIsC "Signature" "_parameters" i.1.params w R fun l w => next (some ⟨l, none⟩) w
theorem sReplaceE : Only (SReplaceIs (σ := σ) (U := U)) sReplace := only fun i w R k => by
  obtain ⟨s, p, r⟩ := i
  have h : ∀ (p : Option (Items U)) (r : Option U) (w : σ), (∃ R1 : Out (Exc U) (SigS U) Unit, (SInitIs (p, r, true) {} R1 fun v s => R1 = (.ok v, s)) ∧ (R1.1 = .ok () → k R1.2 w) ∧ ∀ e, R1.1 = .error e → R = (.error e, w)) ↔
      Then ((sNew p r : XM (Exc U) σ (SigS U)) w) R k := by
    intro p r w
    unfold sNew
    have e : ∀ R1 : Out (Exc U) (SigS U) Unit, (SInitIs (p, r, true) {} R1 fun v s => R1 = (.ok v, s)) ↔ R1 = sInit (p, r, true) {} := fun R1 => (sInit_iff _ _ _ _).trans (then_last ..)
    simp only [e, exists_eq_left]
    rcases sInit (p, r, true) ({} : SigS U) with ⟨e | a, x⟩
    · dsimp only; rw [then_error]; simp
    · dsimp only; rw [then_ok]; simp
  unfold SReplaceIs sReplace
  dsimp only
  cases p <;> cases r <;> simp only [then_bind, then_pure, slotC_iff, h, sParams, sRet, sGiven, sGivenRet]

/-! ### Equality and hash -/

/-- `a is b or a == b`, as a bool. -/
def SameO [DecidableEq U] (a b : Option U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Prop := if a = b then k true s else EqOf W a b s R fun r s => Then (truthR W r s) R k
def SameP [DecidableEq U] (p q : Param U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Prop :=
  if p.id = q.id then k true s else EqIs W (p.slots, .of q.slots) s R fun r s => Then (truthR W r s) R k
/-- Two tuples: the first pair that differs ends it, before the lengths are compared. -/
def TupEq [DecidableEq U] (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : List (Param U) → List (Param U) → ω → Prop
  | p :: ps, q :: qs, s => SameP W p q s R fun b s => if b then TupEq R k ps qs s else k false s
  | [], [], s => k true s
  | [], _ :: _, s => k false s
  | _ :: _, [], s => k false s
/-- Two dicts of one size: for each name of the first, the parameter of the second. -/
def DictEq [DecidableEq U] (b : List (Param U)) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : List (Param U) → ω → Prop
  | [], s => k true s
  | p :: ps, s => (b.find? (fun q => q.name = p.name) = none → k false s) ∧ ∀ q, b.find? (fun q => q.name = p.name) = some q → SameP W p q s R fun t s => if t then DictEq b R k ps s else k false s
/-- `__eq__`: True for itself, NotImplemented for what is no Signature; else the parameters that are not keyword-only, in order, then the keyword-only ones by name, in any order, then the return
annotations; the first difference gives False. -/
def SEqIs [DecidableEq U] (i : Sig U × Other (Sig U)) (s : ω) (R : Out (Exc U) ω β) (k : Res U → ω → Prop) : Prop := match i.2 with
  | .self => k (.bool true) s
  | .foreign => k .notImpl s
  | .of t => TupEq W R (fun b s => if b then
      if (kwOnly i.1.params).length = (kwOnly t.params).length then DictEq W (kwOnly t.params) R (fun b s => if b then SameO W i.1.ret t.ret s R fun b s => k (.bool b) s else k (.bool false) s) (kwOnly i.1.params) s
      else k (.bool false) s
    else k (.bool false) s) (notKwOnly i.1.params) (notKwOnly t.params) s
theorem sameO_iff [DecidableEq U] (a b : Option U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : SameO W a b s R k ↔ Then (sameO W a b s) R k := by
  unfold SameO sameO; rw [then_ite]; simp only [then_pure, then_bind, eqOf_iff]
theorem sameP_iff [DecidableEq U] (p q : Param U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : SameP W p q s R k ↔ Then (sameP W p q s) R k := by
  unfold SameP sameP; rw [then_ite]; simp only [then_pure, then_bind, eq_iff]
theorem tupEq_iff [DecidableEq U] (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : ∀ (ps qs : List (Param U)) (s : ω), TupEq W R k ps qs s ↔ Then (tupEq W ps qs s) R k
  | p :: ps, q :: qs, s => by
    unfold TupEq tupEq; simp only [sameP_iff, then_bind, then_ite, then_pure, tupEq_iff R k ps qs]
  | [], [], s => by unfold TupEq tupEq; rw [then_pure]
  | [], _ :: _, s => by unfold TupEq tupEq; rw [then_pure]
  | _ :: _, [], s => by unfold TupEq tupEq; rw [then_pure]
theorem dictEq_iff [DecidableEq U] (b : List (Param U)) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : ∀ (ps : List (Param U)) (s : ω), DictEq W b R k ps s ↔ Then (dictEq W b ps s) R k
  | [], s => by unfold DictEq dictEq; rw [then_pure]
  | p :: ps, s => by
    unfold DictEq dictEq
    cases b.find? (fun q => q.name = p.name) with
    | none => dsimp only; rw [then_pure]; simp
    | some q => simp only [then_bind, sameP_iff, then_ite, then_pure, dictEq_iff b R k ps]; simp
theorem basisEq_iff [DecidableEq U] (a b : Sig U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) :
    TupEq W R (fun x s => if x then
      if (kwOnly a.params).length = (kwOnly b.params).length then DictEq W (kwOnly b.params) R (fun x s => if x then SameO W a.ret b.ret s R k else k false s) (kwOnly a.params) s
      else k false s
    else k false s) (notKwOnly a.params) (notKwOnly b.params) s ↔ Then (basisEq W (basis a) (basis b) s) R k := by
  unfold basisEq basis
  simp only [tupEq_iff, dictEq_iff, then_bind, then_ite, then_pure, sameO_iff]
  refine then_congr fun x s => ite_iff ?_ Iff.rfl
  split
  · exact Iff.rfl
  · simp
theorem sEq_iff [DecidableEq U] (i : Sig U × Other (Sig U)) (s : ω) (R : Out (Exc U) ω β) (k : Res U → ω → Prop) : SEqIs W i s R k ↔ Then (sEq W i s) R k := by
  unfold SEqIs sEq
  cases i.2 with
  | self => dsimp only; rw [then_pure]
  | foreign => dsimp only; rw [then_pure]
  | of t => dsimp only; rw [then_bind]; simp only [then_pure]; exact basisEq_iff W i.1 t s R fun b s => k (.bool b) s
theorem sEqE [DecidableEq U] : Only (SEqIs W) (sEq W) := only (sEq_iff W)

/-- The hashes of parameters, one after the other. -/
def HashesIs (R : Out (Exc U) ω β) : List (Param U) → (List Int → ω → Prop) → ω → Prop
  | [], k, s => k [] s
  | p :: ps, k, s => HashIs W p.slots s R fun h s => HashesIs R ps (fun t s => k (h :: t) s) s
theorem hashes_iff (R : Out (Exc U) ω β) : ∀ (ps : List (Param U)) (k : List Int → ω → Prop) (s : ω), HashesIs W R ps k s ↔ Then (hashAll W ps s) R k
  | [], k, s => by unfold HashesIs hashAll; rw [then_pure]
  | p :: ps, k, s => by unfold HashesIs hashAll; simp only [hash_iff, then_bind, then_pure, hashes_iff R ps]
/-- `__hash__`: that of a tuple of the tuple of the parameters that are not keyword-only, the frozenset of those that are, and the return annotation; the items of the frozenset are hashed first. -/
def SHashIs (i : Sig U) (s : ω) (R : Out (Exc U) ω β) (k : Int → ω → Prop) : Prop :=
  HashesIs W R (kwOnly i.params) (fun a s => HashesIs W R (notKwOnly i.params) (fun b s => HashOf W i.ret s R fun r s => k (W.tupHash [W.tupHash b, W.setHash a, r]) s) s) s
theorem sHashE : Only (SHashIs W) (sHash W) := only fun i s R k => by unfold SHashIs sHash basis; simp only [hashes_iff, hashOf_iff, then_bind, then_pure]

/-! ### `format` -/

/-- What stands before a parameter after the parameters `pre`: `/` if the one before is positional-only and this one is not; `*` before the first keyword-only one, if there is no `*args`. -/
def seps (pre : List (Param U)) (p : Param U) : List PStr :=
  (if pre.getLast?.map (·.kind) = some .posOnly ∧ p.kind ≠ .posOnly then [cs "/"] else []) ++ if p.kind = .kwOnly ∧ ¬ ∃ q ∈ pre, q.kind = .kwOnly ∨ q.kind = .varPos then [cs "*"] else []
/-- The parts of the list, for the texts of the parameters; a `/` at the end if the last one is positional-only. -/
def layout (pre : List (Param U)) : List (Param U × PStr) → List PStr
  | [] => if pre.getLast?.map (·.kind) = some .posOnly then [cs "/"] else []
  | (p, t) :: l => seps pre p ++ t :: layout (pre ++ [p]) l
/-- The texts of the parameters, one after the other. -/
def TextsIs (q : Bool) (R : Out (Exc U) ω β) : List (Param U) → (List PStr → ω → Prop) → ω → Prop
  | [], k, s => k [] s
  | p :: ps, k, s => FormatIs W (p.slots, q) s R fun t s => TextsIs q R ps (fun l s => k (t :: l) s) s
/-- `format`: the parts in parentheses with `, ` between them; if that is longer than `max_width`, each on its own line, with four spaces before it. Then ` -> ` and the return annotation, if there is one. -/
def SFormatIs (i : Sig U × Option Int × Bool) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : Prop :=
  TextsIs W i.2.2 R i.1.params (fun ts s =>
    let parts := layout [] (i.1.params.zip ts)
    let one := cs "(" ++ join (cs ", ") parts ++ cs ")"
    let r := if (∃ w, i.2.1 = some w ∧ w < one.length) then cs "(\n    " ++ join (cs ",\n    ") parts ++ cs "\n)" else one
    match i.1.ret with | none => k r s | some a => Then (W.fmtAnn i.2.2 a s) R fun t s => k (r ++ cs " -> " ++ t) s) s
theorem fmtLoop_iff (q : Bool) (R : Out (Exc U) ω β) : ∀ (ps pre : List (Param U)) (res : List PStr) (po kw : Bool) (k : List PStr × Bool → ω → Prop) (s : ω),
    (po = true ↔ pre.getLast?.map (·.kind) = some .posOnly) → (kw = true ↔ ¬ ∃ q ∈ pre, q.kind = .kwOnly ∨ q.kind = .varPos) →
    ((∀ r s, k r s ↔ k (if r.2 then r.1 ++ [cs "/"] else r.1, false) s) → (TextsIs W q R ps (fun ts s => k (res ++ layout pre (ps.zip ts), false) s) s ↔ Then (fmtLoop W q ps res po kw s) R k))
  | [], pre, res, po, kw, k, s, h1, h2, hk => by
    unfold TextsIs fmtLoop
    rw [then_pure, hk (res, po)]
    cases po with
    | true => simp [layout, h1.1 rfl]
    | false => have : ¬ (pre.getLast?.map (·.kind) = some .posOnly) := fun h => by simpa using h1.2 h
               simp only [List.zip_nil_right, layout, if_neg this]; simp
  | p :: ps, pre, res, po, kw, k, s, h1, h2, hk => by
    unfold TextsIs fmtLoop
    rw [then_bind]
    simp only [format_iff]
    refine then_congr fun t s => ?_
    have hl : (pre ++ [p]).getLast?.map (·.kind) = some p.kind := by simp
    rw [← fmtLoop_iff q R ps (pre ++ [p]) _ _ _ k s ?_ ?_ hk]
    · have : (if (decide (p.kind ≠ .varPos) && decide (p.kind = .kwOnly) && kw) = true then (if (decide (p.kind ≠ .posOnly) && po) = true then res ++ [cs "/"] else res) ++ [cs "*"]
          else (if (decide (p.kind ≠ .posOnly) && po) = true then res ++ [cs "/"] else res)) = res ++ seps pre p := by
        unfold seps
        have e1 : (decide (p.kind ≠ .posOnly) && po) = true ↔ pre.getLast?.map (·.kind) = some .posOnly ∧ p.kind ≠ .posOnly := by rw [Bool.and_eq_true, h1]; simp [and_comm]
        have e2 : (decide (p.kind ≠ .varPos) && decide (p.kind = .kwOnly) && kw) = true ↔ p.kind = .kwOnly ∧ ¬ ∃ q ∈ pre, q.kind = .kwOnly ∨ q.kind = .varPos := by
          rw [Bool.and_eq_true, h2, Bool.and_eq_true]
          constructor
          · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨by simpa using h, h'⟩
          · rintro ⟨h, h'⟩; exact ⟨⟨by simp [h], by simp [h]⟩, h'⟩
        simp only [e1, e2]
        split <;> split <;> simp
      rw [this]; simp [layout]
    · rw [hl]
      cases hp : p.kind <;> cases po <;> simp [hp]
    · have : (∃ q ∈ pre ++ [p], q.kind = .kwOnly ∨ q.kind = .varPos) ↔ (∃ q ∈ pre, q.kind = .kwOnly ∨ q.kind = .varPos) ∨ p.kind = .kwOnly ∨ p.kind = .varPos := by
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨q, hq | rfl, h⟩
          · exact .inl ⟨q, hq, h⟩
          · exact .inr h
        · rintro (⟨q, hq, h⟩ | h)
          · exact ⟨q, .inl hq, h⟩
          · exact ⟨p, .inr rfl, h⟩
      rw [this, not_or, ← h2]
      cases hp : p.kind <;> cases kw <;> simp [hp]
theorem sFormat_iff (i : Sig U × Option Int × Bool) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : SFormatIs W i s R k ↔ Then (sFormat W i s) R k := by
  unfold SFormatIs sFormat
  rw [then_bind]
  have := fmtLoop_iff W i.2.2 R i.1.params [] [] false true (fun r s =>
    let parts := if r.2 then r.1 ++ [cs "/"] else r.1
    let one := cs "(" ++ join (cs ", ") parts ++ cs ")"
    let r := if (∃ w, i.2.1 = some w ∧ w < one.length) then cs "(\n    " ++ join (cs ",\n    ") parts ++ cs "\n)" else one
    match i.1.ret with | none => k r s | some a => Then (W.fmtAnn i.2.2 a s) R fun t s => k (r ++ cs " -> " ++ t) s) s (by simp) (by simp) (fun r s => by dsimp only; simp)
  simp only [List.nil_append, Bool.false_eq_true, if_false] at this
  rw [this]
  refine then_congr fun r s => ?_
  dsimp only
  have e : ∀ parts : List PStr, (if (∃ w, i.2.1 = some w ∧ w < (cs "(" ++ join (cs ", ") parts ++ cs ")").length) then cs "(\n    " ++ join (cs ",\n    ") parts ++ cs "\n)" else cs "(" ++ join (cs ", ") parts ++ cs ")") =
      (match i.2.1 with
        | some w => if ((cs "(" ++ join (cs ", ") parts ++ cs ")").length : Int) > w then cs "(\n    " ++ join (cs ",\n    ") parts ++ cs "\n)" else cs "(" ++ join (cs ", ") parts ++ cs ")"
        | none => cs "(" ++ join (cs ", ") parts ++ cs ")") := by
    intro parts
    cases i.2.1 with
    | none => rw [if_neg (by simp)]
    | some w => simp only [Option.some.injEq, exists_eq_left']
  simp only [e]
  cases i.1.ret with
  | none => dsimp only; rw [then_pure]; exact Iff.rfl
  | some a => dsimp only; simp only [then_bind, then_pure]; exact Iff.rfl
theorem sFormatE : Only (SFormatIs W) (sFormat W) := only (sFormat_iff W)
theorem sStrE : Only (fun s => SFormatIs W (s, none, true)) (sStr W) := only fun i s R k => sFormat_iff W (i, none, true) s R k
def SReprIs (i : Sig U × PStr) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : Prop := SFormatIs W (i.1, none, true) s R fun t s => k (cs "<" ++ i.2 ++ cs " " ++ t ++ cs ">") s
theorem sReprE : Only (SReprIs W) (sRepr W) := only fun i s R k => by unfold SReprIs sRepr sStr; simp only [sFormat_iff, then_bind, then_pure]
end
end PyLean.CoreLibs.InspectMod
