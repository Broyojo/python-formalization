import PyLean.CoreLibs.SymMod.Model
import PyLean.CoreLibs.PstatsMod.Laws

/-! The laws of the memo, the children, lookup, the queries of a Function, get_methods and symtable(). -/

set_option linter.unusedSectionVars false

namespace PyLean.CoreLibs.SymMod
open PyLean.CoreLibs.PstatsMod

/-! ### Function -/

def InDict (r : Raw) : Prop := r.symbols.keys.Nodup
/-- The names whose flags have `P`, in the order of the table -/
def Named (r : Raw) (P : Nat → Prop) [DecidablePred P] : List Txt := (r.symbols.filter fun p => P p.2).map Prod.fst
abbrev QueryFn := ∀ {F : Type}, Tab F → R (List Txt) × Tab F
/-- What was kept is given back; else the answer is computed and kept, and nothing else changes. -/
def QueryLaw (get : ∀ {F : Type}, Tab F → Option (List Txt)) (set : ∀ {F : Type}, Tab F → List Txt → Tab F) (P : Nat → Prop) [DecidablePred P] (f : QueryFn) : Prop :=
  ∀ (F : Type) (t : Tab F), InDict t.raw → (∀ v, get t = some v → f t = (.ok v, t)) ∧ (get t = none → f t = (.ok (Named t.raw P), set t (Named t.raw P)))
def scopeOf (flags : Nat) : Nat := flags / 4096 % 16
def ParamsLaw (f : QueryFn) : Prop := QueryLaw (fun t => t.params) (fun t v => { t with params := some v }) (fun x => x.testBit 2 = true) f
def LocalsLaw (f : QueryFn) : Prop := QueryLaw (fun t => t.locals) (fun t v => { t with locals := some v }) (fun x => scopeOf x = 1 ∨ scopeOf x = 5) f
def GlobalsLaw (f : QueryFn) : Prop := QueryLaw (fun t => t.globals) (fun t v => { t with globals := some v }) (fun x => scopeOf x = 2 ∨ scopeOf x = 3) f
def NonlocalsLaw (f : QueryFn) : Prop := QueryLaw (fun t => t.nonlocals) (fun t v => { t with nonlocals := some v }) (fun x => x.testBit 3 = true) f
def FreesLaw (f : QueryFn) : Prop := QueryLaw (fun t => t.frees) (fun t v => { t with frees := some v }) (fun x => scopeOf x = 4) f
def CellsLaw (f : QueryFn) : Prop := QueryLaw (fun t => t.cells) (fun t v => { t with cells := some v }) (fun x => scopeOf x = 5) f
/-- `__idents_matching` for any test, and `_get_scope` -/
def MatchLaw (f : ∀ {F : Type}, Tab F → (Nat → Nat) → R (List Txt)) : Prop := ∀ (F : Type) (t : Tab F) (test : Nat → Nat), InDict t.raw → f t test = .ok (Named t.raw fun x => test x ≠ 0)
def ScopeLaw (f : Nat → Nat) : Prop := ∀ x, f x = scopeOf x

theorem getScope_eq : ScopeLaw getScope := by
  intro n; unfold getScope SCOPE_OFF SCOPE_MASK scopeOf
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
theorem and_ne (n i : Nat) : n &&& 2 ^ i ≠ 0 ↔ n.testBit i = true := by
  have : (n &&& 2 ^ i) = (n.testBit i).toNat * 2 ^ i := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases h : i = j
    · subst h; cases n.testBit i <;> simp
    · cases n.testBit i <;> simp [h]
  rw [this]; cases n.testBit i <;> simp
theorem go_eq {F : Type} (t : Tab F) (test : Nat → Nat) (hd : InDict t.raw) : ∀ l : Dict Txt Nat, (∀ p ∈ l, p ∈ t.raw.symbols) →
    identsMatching.go t test (l.map Prod.fst) = .ok ((l.filter fun p => test p.2 ≠ 0).map Prod.fst) := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons p l ih =>
    intro h
    have hg : t.raw.symbols.get p.1 = some p.2 := (PstatsMod.get_mem hd).2 (h p (.head _))
    simp only [List.map_cons, identsMatching.go, hg, ih fun q hq => h q (.tail _ hq), List.filter_cons]
    by_cases c : test p.2 = 0 <;> simp [c]
theorem match_law : MatchLaw @identsMatching := fun _ t test hd => go_eq t test hd t.raw.symbols fun _ h => h
theorem kept_law {get : ∀ {F : Type}, Tab F → Option (List Txt)} {set : ∀ {F : Type}, Tab F → List Txt → Tab F} {P : Nat → Prop} [DecidablePred P] {test : Nat → Nat} (h : ∀ x, test x ≠ 0 ↔ P x) :
    QueryLaw get set P (fun {F} => kept (F := F) get set test) := by
  intro F t hd
  refine ⟨fun v hv => by simp only [kept, hv], fun hn => ?_⟩
  have : Named t.raw (fun x => test x ≠ 0) = Named t.raw P := by unfold Named; congr 1; apply List.filter_congr; intro p _; exact decide_eq_decide.2 (h p.2)
  simp only [kept, hn, match_law F t test hd, this]
theorem b2n_ne (b : Bool) : b2n b ≠ 0 ↔ b = true := by cases b <;> simp [b2n]
theorem params_law : ParamsLaw @getParameters := kept_law fun x => and_ne x 2
theorem locals_law : LocalsLaw @getLocals := kept_law fun x => by rw [b2n_ne, getScope_eq x]; simp [LOCAL, CELL]
theorem globals_law : GlobalsLaw @getGlobals := kept_law fun x => by rw [b2n_ne, getScope_eq x]; simp [GLOBAL_IMPLICIT, GLOBAL_EXPLICIT]; exact Or.comm
theorem nonlocals_law : NonlocalsLaw @getNonlocals := kept_law fun x => and_ne x 3
theorem frees_law : FreesLaw @getFrees := kept_law fun x => by rw [b2n_ne, getScope_eq x]; simp [FREE]
theorem cells_law : CellsLaw @getCells := kept_law fun x => by rw [b2n_ne, getScope_eq x]; simp [CELL]

/-! ### Class -/

/-- The first of each name -/
def firsts : List Txt → List Txt
  | [] => []
  | a :: l => a :: (firsts l).filter (· ≠ a)
/-- A child that counts: its name is a name of the class with the scope LOCAL; it is a function, or it holds type parameters and has a function with its own name as a child. -/
def Method (r st : Raw) : Prop := (∃ x, r.symbols.get st.name = some x ∧ scopeOf x = 1) ∧ (st.type = 0 ∨ st.type = 5 ∧ ∃ c ∈ st.children, c.name = st.name ∧ c.type = 0)
abbrev MethodsFn := ∀ {F ω : Type}, (Txt → Txt → Nat → ω → R Unit × ω) → Tab F → ω → R (List Txt) × Tab F × ω
/-- First the warning, every time; its exception ends the call. -/
def MethodsLaw (f : MethodsFn) : Prop := ∀ (F ω : Type) (warn : Txt → Txt → Nat → ω → R Unit × ω) (t : Tab F) (w : ω),
  let told := warn ([t.cls.mod, tx ".", t.cls.name, tx ".get_methods() is deprecated and will be removed in Python 3.16."].flatten) (tx "DeprecationWarning") 2 w
  (∀ e v, told = (.error e, v) → f warn t w = (.error e, t, v)) ∧
  (∀ v, told = (.ok (), v) → (∀ m, t.methods = some m → f warn t w = (.ok m, t, v)) ∧
    (t.methods = none → ∀ keep : Raw → Bool, (∀ st, keep st = true ↔ Method t.raw st) → let names := firsts ((t.raw.children.filter keep).map Raw.name)
      f warn t w = (.ok names, { t with methods := some names }, v)))

theorem anyFunction_iff (n : Txt) (l : List Raw) : anyFunction n l = true ↔ ∃ c ∈ l, c.name = n ∧ c.type = 0 := by
  induction l with
  | nil => simp [anyFunction]
  | cons c l ih => unfold anyFunction; split <;> simp_all
def isMethod (t : Raw) (st : Raw) : Bool := ((((t.symbols.get st.name).getD 0) >>> SCOPE_OFF) &&& SCOPE_MASK) == LOCAL && (st.type == 0 || (st.type == 5 && anyFunction st.name st.children))
theorem isMethod_iff (r st : Raw) : isMethod r st = true ↔ Method r st := by
  have e : ((((r.symbols.get st.name).getD 0) >>> SCOPE_OFF) &&& SCOPE_MASK) = scopeOf ((r.symbols.get st.name).getD 0) := getScope_eq _
  unfold isMethod Method; rw [e]
  have : scopeOf ((r.symbols.get st.name).getD 0) = 1 ↔ ∃ x, r.symbols.get st.name = some x ∧ scopeOf x = 1 := by
    cases r.symbols.get st.name with
    | none => simp [scopeOf]
    | some x => simp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, LOCAL, this, anyFunction_iff]
theorem step_eq {F : Type} (t : Tab F) (d : List Txt) (st : Raw) : methodStep t d st = if isMethod t.raw st then addTo d st.name else d := by
  unfold methodStep isMethod isLocalSymbol
  by_cases a : ((((t.raw.symbols.get st.name).getD 0) >>> SCOPE_OFF) &&& SCOPE_MASK) = LOCAL <;> by_cases b : st.type = 0 <;> by_cases c : st.type = 5 <;> simp [a, b, c]
theorem fold_eq {F : Type} (t : Tab F) (l : List Raw) (d : List Txt) : l.foldl (methodStep t) d = ((l.filter (isMethod t.raw)).map Raw.name).foldl addTo d := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, step_eq, List.filter_cons]; split <;> rfl
theorem firsts_eq (l d : List Txt) : l.foldl addTo d = d ++ (firsts l).filter (fun a => a ∉ d) := by
  induction l generalizing d with
  | nil => simp [firsts]
  | cons a l ih =>
    have hf : firsts (a :: l) = a :: (firsts l).filter (· ≠ a) := rfl
    rw [List.foldl_cons, ih, hf]; unfold addTo
    by_cases h : a ∈ d
    · rw [if_pos h, List.filter_cons, if_neg (by simpa using h), List.filter_filter]
      congr 1; apply List.filter_congr; intro b _
      by_cases c : b = a
      · subst c; simp [h]
      · simp [c]
    · rw [if_neg h, List.filter_cons, if_pos (by simpa using h), List.filter_filter, List.append_assoc]
      congr 1; show a :: _ = _; congr 1; show List.filter _ _ = _; apply List.filter_congr; intro b _
      by_cases c : b ∈ d <;> by_cases e : b = a <;> simp [c, e]
theorem methods_law : MethodsLaw @getMethods := by
  intro F ω warn t w told
  have e : told = warn (methodsText t.cls) (tx "DeprecationWarning") 2 w := by
    show warn _ _ 2 w = _
    congr 1; simp [methodsText]; rfl
  refine ⟨fun x v h => ?_, fun v h => ⟨fun m hm => ?_, fun hn keep hk => ?_⟩⟩
  · rw [e] at h; simp only [getMethods, h]
  · rw [e] at h; simp only [getMethods, h, hm]
  · rw [e] at h; simp only [getMethods, h, hn]
    have : keep = isMethod t.raw := funext fun st => Bool.eq_iff_iff.2 ((hk st).trans (isMethod_iff t.raw st).symm)
    show _ = (Except.ok (firsts _), { t with methods := some (firsts _) }, v)
    rw [this, fold_eq, firsts_eq]; simp

/-! ### The memo -/

section
variable {F : Type} [DecidableEq F]
def fresh (c : Cls) (raw : Raw) (file : F) : Tab F := ⟨c, raw, file, [], none, none, none, none, none, none, none⟩
end
def NewLaw (f : ∀ {F : Type}, Raw → F → Tab F) : Prop := ∀ (F : Type) (raw : Raw) (file : F), (raw.type = 0 → f raw file = fresh ⟨tx "symtable", tx "Function", false⟩ raw file) ∧
  (raw.type = 1 → f raw file = fresh ⟨tx "symtable", tx "Class", false⟩ raw file) ∧ (raw.type ≠ 0 → raw.type ≠ 1 → f raw file = fresh ⟨tx "symtable", tx "SymbolTable", true⟩ raw file)
/-- The memo of a new factory is empty and holds its objects weakly: an object that it was asked for goes when nobody else has it (`release`), and the next call for the same table and file name makes another one. -/
def FactoryLaw (f : ∀ {F : Type}, Heap F → Heap F) : Prop := ∀ (F : Type) (h : Heap F), (f h).tabs = h.tabs ∧ (f h).syms = h.syms ∧ (∀ k, k ∉ (f h).memo.keys) ∧
  ∀ [DecidableEq F] (N : Names F) raw file i v, make N raw file (f h) = (.ok i, v) → (make N raw file v).1 = .ok i ∧ (release v i).memo.get (raw.key, file) = none ∧ ∃ j u, make N raw file (release v i) = (.ok j, u) ∧ j ≠ i
abbrev MakeFn := ∀ {F : Type} [DecidableEq F], Names F → Raw → F → Heap F → R Nat × Heap F
/-- The object that the memo has, or a new one that goes into it. -/
def MakeLaw (f : MakeFn) : Prop := ∀ (F : Type) [DecidableEq F] (N : Names F) (raw : Raw) (file : F) (h : Heap F),
  (∀ e, N.hash file = some e → (∀ s, e = .typeError s → f N raw file h = (.error (.typeError (tx "cannot use 'tuple' as a dict key (" ++ s ++ tx ")")), h)) ∧ ((∀ s, e ≠ .typeError s) → f N raw file h = (.error e, h))) ∧
  (N.hash file = none → (∀ i, h.memo.get (raw.key, file) = some i → f N raw file h = (.ok i, h)) ∧
    (h.memo.get (raw.key, file) = none → ∃ h', f N raw file h = (.ok h.tabs.length, h') ∧ h'.tabs = h.tabs ++ [new raw file] ∧ h'.syms = h.syms ∧ h'.weak = h.weak ∧
      ∀ k, h'.memo.get k = if k = (raw.key, file) then some h.tabs.length else h.memo.get k))
/-- One after the other, up to the first exception -/
inductive Made {F : Type} [DecidableEq F] (N : Names F) (file : F) : List Raw → Heap F → R (List Nat) → Heap F → Prop where
  | done (h) : Made N file [] h (.ok []) h
  | stop (r l h e v) : make N r file h = (.error e, v) → Made N file (r :: l) h (.error e) v
  | next (r l h i v is u) : make N r file h = (.ok i, v) → Made N file l v (.ok is) u → Made N file (r :: l) h (.ok (i :: is)) u
  | later (r l h i v e u) : make N r file h = (.ok i, v) → Made N file l v (.error e) u → Made N file (r :: l) h (.error e) u
abbrev KidsFn := ∀ {F : Type} [DecidableEq F], Names F → Tab F → Heap F → R (List Nat) × Heap F
def KidsLaw (f : KidsFn) : Prop := ∀ (F : Type) [DecidableEq F] (N : Names F) (t : Tab F) h r v, Made N t.file t.raw.children h r v → f N t h = (r, v)
abbrev CheckFn := ∀ {F : Type} [DecidableEq F], Names F → Tab F → Txt → Heap F → R (List Nat) × Heap F
def CheckLaw (f : CheckFn) : Prop := ∀ (F : Type) [DecidableEq F] (N : Names F) (t : Tab F) n h r v, Made N t.file (t.raw.children.filter fun c => c.name = n) h r v → f N t n h = (r, v)
abbrev LookupFn := ∀ {F : Type} [DecidableEq F], Names F → Tab F → Arg → Heap F → R Nat × Tab F × Heap F
/-- The symbol that the table keeps for the name; a KeyError; or a new symbol, kept from then on, with the tables of the children of this name. -/
def LookupLaw (f : LookupFn) : Prop := ∀ (F : Type) [DecidableEq F] (N : Names F) (t : Tab F) (h : Heap F),
  (∀ ty s, f N t (.bad ty (.typeError s)) h = (.error (.typeError ([tx "cannot use '", ty, tx "' as a dict key (", s, tx ")"].flatten)), t, h)) ∧ (∀ ty e, (∀ s, e ≠ .typeError s) → f N t (.bad ty e) h = (.error e, t, h)) ∧ (∀ n, f N t (.obj n) h = (.error (.keyObj n), t, h)) ∧
  ∀ n, (∀ s, t.symbols.get n = some s → f N t (.txt n) h = (.ok s, t, h)) ∧
    (t.symbols.get n = none → (t.raw.symbols.get n = none → f N t (.txt n) h = (.error (.keyError (.inl n)), t, h)) ∧
      ∀ x, t.raw.symbols.get n = some x → ∀ r v, Made N t.file (t.raw.children.filter fun c => c.name = n) h r v →
        (∀ e, r = .error e → f N t (.txt n) h = (.error e, t, v)) ∧
        (∀ l, r = .ok l → ∃ d, f N t (.txt n) h = (.ok v.syms.length, { t with symbols := d }, { v with syms := v.syms ++ [symInit n x (some l) (decide (t.raw.name = tx "top"))] }) ∧
          ∀ k, d.get k = if k = n then some v.syms.length else t.symbols.get k))
/-- `lookup` of each name, up to the first exception -/
inductive Looked {F : Type} [DecidableEq F] (N : Names F) : List Txt → Tab F → Heap F → R (List Nat) → Tab F → Heap F → Prop where
  | done (t h) : Looked N [] t h (.ok []) t h
  | stop (n l t h e t' v) : lookup N t (.txt n) h = (.error e, t', v) → Looked N (n :: l) t h (.error e) t' v
  | next (n l t h s t' v r t'' u) : lookup N t (.txt n) h = (.ok s, t', v) → Looked N l t' v (.ok r) t'' u → Looked N (n :: l) t h (.ok (s :: r)) t'' u
  | later (n l t h s t' v e t'' u) : lookup N t (.txt n) h = (.ok s, t', v) → Looked N l t' v (.error e) t'' u → Looked N (n :: l) t h (.error e) t'' u
abbrev SymbolsFn := ∀ {F : Type} [DecidableEq F], Names F → Tab F → Heap F → R (List Nat) × Tab F × Heap F
def SymbolsLaw (f : SymbolsFn) : Prop := ∀ (F : Type) [DecidableEq F] (N : Names F) (t : Tab F) h r t' v, Looked N (t.raw.symbols.map Prod.fst) t h r t' v → f N t h = (r, t', v)
abbrev SymtableFn := ∀ {F A B D ω : Type} [DecidableEq F], Names F → (A → F → B → Option D → ω → R Raw × ω) → A → F → B → Option D → Heap F × ω → R Nat × Heap F × ω
abbrev SymtableDefaultFn := ∀ {F A B ω : Type} [DecidableEq F], Names F → (A → F → B → Option Txt → ω → R Raw × ω) → A → F → B → Heap F × ω → R Nat × Heap F × ω
/-- `symtable(code, filename, compile_type)`: the call without module hands on None. -/
def SymtableDefaultLaw (f : SymtableDefaultFn) : Prop := ∀ (F A B ω : Type) [DecidableEq F] (N : Names F) (csym : A → F → B → Option Txt → ω → R Raw × ω) code file mode h w,
  (∀ e v, csym code file mode none w = (.error e, v) → f N csym code file mode (h, w) = (.error e, h, v)) ∧
  (∀ top v, csym code file mode none w = (.ok top, v) → ∀ r h', make N top file h = (r, h') → f N csym code file mode (h, w) = (r, h', v))
/-- The compiler gets the four arguments as they are; its exception goes out; its table becomes the object of `_newSymbolTable`. -/
def SymtableLaw (f : SymtableFn) : Prop := ∀ (F A B D ω : Type) [DecidableEq F] (N : Names F) (csym : A → F → B → Option D → ω → R Raw × ω) code file mode module h w,
  (∀ e v, csym code file mode module w = (.error e, v) → f N csym code file mode module (h, w) = (.error e, h, v)) ∧
  (∀ top v, csym code file mode module w = (.ok top, v) → ∀ r h', make N top file h = (r, h') → f N csym code file mode module (h, w) = (r, h', v))

theorem new_law : NewLaw @new := by
  intro F raw file
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · unfold new; rw [if_pos h]; rfl
  · unfold new; rw [if_neg (by omega), if_pos h]; rfl
  · unfold new; rw [if_neg h, if_neg h']; rfl
theorem asKey_other {ty : Txt} {e : Exc} (h : ∀ s, e ≠ .typeError s) : asKey ty e = e := by
  cases e <;> first | rfl | exact absurd rfl (h _)
theorem make_law : MakeLaw @make := by
  intro F _ N raw file h
  refine ⟨fun e he => ⟨fun s hs => by subst hs; simp only [make, he, asKey]; rfl, fun hs => by simp only [make, he, asKey_other hs]⟩, fun hn => ⟨fun i hi => by simp only [make, hn, hi], fun hi =>
    ⟨{ h with tabs := h.tabs ++ [new raw file], memo := h.memo.set (raw.key, file) h.tabs.length }, by simp only [make, hn, hi], rfl, rfl, rfl, fun k => ?_⟩⟩⟩
  show Dict.get (Dict.set _ _ _) k = _
  rw [PstatsMod.get_set]
  by_cases c : k = (raw.key, file)
  · rw [if_pos c, if_pos c.symm]
  · rw [if_neg c, if_neg (Ne.symm c)]
theorem factory_law : FactoryLaw @factoryInit := by
  intro F h
  refine ⟨rfl, rfl, (fun k (hk : k ∈ ([] : List (Nat × F))) => by cases hk), ?_⟩
  intro _ N raw file i v m
  have hn : N.hash file = none := by
    rcases c : N.hash file with _ | e
    · rfl
    · simp only [make, c] at m; cases m
  have e : make N raw file (factoryInit h) = (.ok h.tabs.length, { tabs := h.tabs ++ [new raw file], syms := h.syms, memo := [((raw.key, file), h.tabs.length)], weak := true }) := by simp only [make, hn]; rfl
  rw [e] at m; cases m
  refine ⟨?_, ?_, h.tabs.length + 1, ?_⟩
  · simp [make, hn, Dict.get]
  · simp [release, Dict.get]
  · refine ⟨{ tabs := h.tabs ++ [new raw file] ++ [new raw file], syms := h.syms, memo := [((raw.key, file), h.tabs.length + 1)], weak := true }, ?_, by omega⟩
    simp [make, hn, release, Dict.get, Dict.set]
theorem made_eq {F : Type} [DecidableEq F] {N : Names F} {file l h r v} (m : Made N file l h r v) : makeAll N file l h = (r, v) := by
  induction m with
  | done => rfl
  | stop r l h e v a => simp only [makeAll, a]
  | next r l h i v is u a _ ih => simp only [makeAll, a, ih]
  | later r l h i v e u a _ ih => simp only [makeAll, a, ih]
theorem made_all {F : Type} [DecidableEq F] (N : Names F) (file : F) (l : List Raw) (h : Heap F) : Made N file l h (makeAll N file l h).1 (makeAll N file l h).2 := by
  induction l generalizing h with
  | nil => exact .done h
  | cons r l ih =>
    rcases a : make N r file h with ⟨e | i, v⟩
    · have : makeAll N file (r :: l) h = (.error e, v) := by simp only [makeAll, a]
      rw [this]; exact .stop _ _ _ _ _ a
    · have := ih v
      rcases b : makeAll N file l v with ⟨e | is, u⟩ <;> rw [b] at this
      · have c : makeAll N file (r :: l) h = (.error e, u) := by simp only [makeAll, a, b]
        rw [c]; exact .later _ _ _ _ _ _ _ a this
      · have c : makeAll N file (r :: l) h = (.ok (i :: is), u) := by simp only [makeAll, a, b]
        rw [c]; exact .next _ _ _ _ _ _ _ a this
theorem kids_law : KidsLaw @getChildren := fun _ _ _ _ _ _ _ m => made_eq m
theorem check_law : CheckLaw @checkChildren := fun _ _ _ _ _ _ _ _ m => made_eq m
theorem lookup_law : LookupLaw @lookup := by
  intro F _ N t h
  refine ⟨fun ty s => by simp [lookup, asKey], fun ty e he => by simp only [lookup, asKey_other he], fun _ => rfl, fun n => ⟨fun s hs => by simp only [lookup, hs], fun hn => ⟨fun hr => by simp only [lookup, hn, hr], fun x hx r v m => ?_⟩⟩⟩
  have hc : checkChildren N t n h = (r, v) := made_eq m
  refine ⟨fun e he => ?_, fun l hl => ⟨t.symbols.set n v.syms.length, ?_, fun k => ?_⟩⟩
  · subst he; simp only [lookup, hn, hx, hc]
  · subst hl; simp only [lookup, hn, hx, hc]
  · rw [PstatsMod.get_set]
    by_cases c : k = n
    · rw [if_pos c, if_pos c.symm]
    · rw [if_neg c, if_neg (Ne.symm c)]
theorem looked_eq {F : Type} [DecidableEq F] {N : Names F} {l t h r t' v} (m : Looked N l t h r t' v) : getSymbols.go N l t h = (r, t', v) := by
  induction m with
  | done => rfl
  | stop n l t h e t' v a => simp only [getSymbols.go, a]
  | next n l t h s t' v r t'' u a _ ih => simp only [getSymbols.go, a, ih]
  | later n l t h s t' v e t'' u a _ ih => simp only [getSymbols.go, a, ih]
theorem symbols_law : SymbolsLaw @getSymbols := fun _ _ _ _ _ _ _ _ m => looked_eq m
theorem symtable_law : SymtableLaw (fun N c a f b d s => symtable N c a f b d s) := by
  intro F A B D ω _ N csym code file mode module h w
  refine ⟨fun e v c => by simp only [symtable, c], fun top v c r h' m => by simp only [symtable, c, m]⟩
theorem symtable_default_law : SymtableDefaultLaw (fun N c a f b s => symtable N c a f b (s := s)) := fun F A B ω _ N csym code file mode h w => symtable_law F A B Txt ω N csym code file mode none h w
end PyLean.CoreLibs.SymMod
