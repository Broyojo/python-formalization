import PyLean.CoreLibs.SymMod.Flags
import PyLean.CoreLibs.SymMod.Memo

/-! Wrong functions that the laws of Flags.lean and Memo.lean refuse. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.SymMod
open PyLean.CoreLibs.PstatsMod

/-! ### Symbol -/

/-- Two sets of queries with the law agree on every symbol. -/
theorem sym_same {Q : Queries} (h : SymLaw @symInit Q) (n f sp t) : let s := symInit n f sp t
    Q.getName s = s.getName ∧ Q.isReferenced s = s.isReferenced ∧ Q.isParameter s = s.isParameter ∧ Q.isTypeParameter s = s.isTypeParameter ∧ Q.isNonlocal s = s.isNonlocal ∧ Q.isAnnotated s = s.isAnnotated ∧
    Q.isFreeClass s = s.isFreeClass ∧ Q.isImported s = s.isImported ∧ Q.isAssigned s = s.isAssigned ∧ Q.isCompIter s = s.isCompIter ∧ Q.isCompCell s = s.isCompCell ∧ Q.isGlobal s = s.isGlobal ∧ Q.isLocal s = s.isLocal ∧
    Q.isDeclaredGlobal s = s.isDeclaredGlobal ∧ Q.isFree s = s.isFree ∧ Q.isCell s = s.isCell ∧ Q.flagsStr s = s.flagsStr ∧ Q.isNamespace s = s.isNamespace := by
  intro s
  obtain ⟨-, a0, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, a11, a12, a13, a14, a15, -, a16, -, a17, -⟩ := h n f sp t
  obtain ⟨-, b0, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩, b11, b12, b13, b14, b15, -, b16, -, b17, -⟩ := sym_law n f sp t
  have e {a b : Bool} {p : Prop} (x : a = true ↔ p) (y : b = true ↔ p) : a = b := Bool.eq_iff_iff.2 (x.trans y.symm)
  exact ⟨a0.trans b0.symm, a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm, a5.trans b5.symm, a6.trans b6.symm, a7.trans b7.symm, a8.trans b8.symm, a9.trans b9.symm, a10.trans b10.symm,
    e a11 b11, e a12 b12, e a13 b13, e a14 b14, e a15 b15, a16.trans b16.symm, e a17 b17⟩
theorem same_no {Q : Queries} (n f sp t) (d : ¬(let s := symInit n f sp t
    Q.getName s = s.getName ∧ Q.isReferenced s = s.isReferenced ∧ Q.isParameter s = s.isParameter ∧ Q.isTypeParameter s = s.isTypeParameter ∧ Q.isNonlocal s = s.isNonlocal ∧ Q.isAnnotated s = s.isAnnotated ∧
    Q.isFreeClass s = s.isFreeClass ∧ Q.isImported s = s.isImported ∧ Q.isAssigned s = s.isAssigned ∧ Q.isCompIter s = s.isCompIter ∧ Q.isCompCell s = s.isCompCell ∧ Q.isGlobal s = s.isGlobal ∧ Q.isLocal s = s.isLocal ∧
    Q.isDeclaredGlobal s = s.isDeclaredGlobal ∧ Q.isFree s = s.isFree ∧ Q.isCell s = s.isCell ∧ Q.flagsStr s = s.flagsStr ∧ Q.isNamespace s = s.isNamespace)) : ¬SymLaw @symInit Q := fun h => d (sym_same h n f sp t)
/-- Global only by its scope -/
def wSy1 : Queries := { isGlobal := fun s => s.scope == 3 || s.scope == 2 }
/-- Local without the cells -/
def wSy2 : Queries := { isLocal := fun s => s.scope == 1 || (s.moduleScope && Sym.bool (s.flags &&& DEF_BOUND)) }
/-- Local by the scope only -/
def wSy3 : Queries := { isLocal := fun s => s.scope == 1 || s.scope == 5 }
/-- Assigned: any binding -/
def wSy4 : Queries := { isAssigned := fun s => Sym.bool (s.flags &&& DEF_BOUND) }
/-- A word for a flag with any of its bits -/
def wSy5 : Queries := { flagsStr := fun s => (flagTable.filter fun p => s.flags &&& p.2 != 0).map (·.1) }
/-- Declared global: any global -/
def wSy6 : Queries := { isDeclaredGlobal := fun s => s.scope == 2 || s.scope == 3 }
/-- FREE and CELL exchanged -/
def wSy7 : Queries := { isFree := Sym.isCell, isCell := Sym.isFree }
/-- Referenced: any flag -/
def wSy8 : Queries := { isReferenced := fun s => s.flags != 0 }
/-- A namespace only if there is one alone -/
def wSy9 : Queries := { isNamespace := fun s => s.spaces.items.length == 1 }
/-- Parameters of a type taken for parameters -/
def wSy10 : Queries := { isParameter := fun s => Sym.bool (s.flags &&& (DEF_PARAM + DEF_TYPE_PARAM)) }
/-- The first of more namespaces -/
def wSy11 : Queries := { getNamespace := fun s => match s.spaces.items with | [] => .error (Sym.value "name is not bound to any namespaces") | a :: _ => .ok a }
/-- An unknown scope without a text -/
def wSy12 : Queries := { scopeStr := fun s => (scopeNames.get s.scope).getD [] }
/-- An empty list is kept as it is. -/
def wSy13 : InitFn := fun n f sp t => { symInit n f sp t with spaces := match sp with | none => .unit | some l => .list l }
/-- The scope with all higher bits -/
def wSy14 : InitFn := fun n f sp t => { symInit n f sp t with scope := f >>> 12 }
/-- Bits without a use: nonlocal, annotated, class, import and comprehension bits read one place off -/
def wSy15 : Queries := { isTypeParameter := Sym.isCompCell, isCompCell := Sym.isTypeParameter }
def wSy16 : Queries := { isNonlocal := Sym.isParameter }
def wSy17 : Queries := { isAnnotated := Sym.isCompIter, isCompIter := Sym.isAnnotated }
def wSy18 : Queries := { isFreeClass := Sym.isImported, isImported := Sym.isFreeClass }
/-- The repr with the name as it is -/
def wSy19 : Queries := { repr := fun s => tx "<symbol " ++ s.name ++ tx ": " ++ s.scopeStr ++ tx ", " ++ joinT (tx "|") s.flagsStr ++ tx ">" }
theorem wSy1_no : ¬SymLaw @symInit wSy1 := same_no [] 4098 none true (by decide)
theorem wSy2_no : ¬SymLaw @symInit wSy2 := same_no [] (5 * 4096) none false (by decide)
theorem wSy3_no : ¬SymLaw @symInit wSy3 := same_no [] (3 * 4096 + 2) none true (by decide)
theorem wSy4_no : ¬SymLaw @symInit wSy4 := same_no [] 4 none false (by decide)
theorem wSy5_no : ¬SymLaw @symInit wSy5 := same_no [] 2 none false (by decide)
theorem wSy6_no : ¬SymLaw @symInit wSy6 := same_no [] (3 * 4096) none false (by decide)
theorem wSy7_no : ¬SymLaw @symInit wSy7 := same_no [] (4 * 4096) none false (by decide)
theorem wSy8_no : ¬SymLaw @symInit wSy8 := same_no [] 2 none false (by decide)
theorem wSy9_no : ¬SymLaw @symInit wSy9 := same_no [] 2 (some [1, 2]) false (by decide)
theorem wSy10_no : ¬SymLaw @symInit wSy10 := same_no [] 1024 none false (by decide)
theorem wSy11_no : ¬SymLaw @symInit wSy11 := fun h => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a⟩ := h [] 0 (some [1, 2]) false
  have := a 1 2 [] rfl; revert this; decide
theorem wSy12_no : ¬SymLaw @symInit wSy12 := fun h => by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, -, -, -, -, a⟩, -⟩ := h [] 0 none false
  have := a (.inl rfl); revert this; decide
theorem wSy13_no : ¬SymLaw @wSy13 {} := fun h => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, a, -⟩ := h [] 0 (some []) false
  have := a rfl; revert this; decide
theorem wSy14_no : ¬SymLaw @wSy14 {} := fun h => absurd (h [] 65536 none false).1.2.2.1 (by decide)
theorem wSy15_no : ¬SymLaw @symInit wSy15 := same_no [] 1024 none false (by decide)
theorem wSy16_no : ¬SymLaw @symInit wSy16 := same_no [] 8 none false (by decide)
theorem wSy17_no : ¬SymLaw @symInit wSy17 := same_no [] 256 none false (by decide)
theorem wSy18_no : ¬SymLaw @symInit wSy18 := same_no [] 64 none false (by decide)
theorem wSy19_no : ¬SymLaw @symInit wSy19 := fun h => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a, -⟩ := h (tx "a") 0 none false
  revert a; decide +kernel

/-! ### Table -/

def raw0 (name : Txt) (type : Int) (nested : Int := 0) (symbols : Dict Txt Nat := []) (children : List Raw := []) (key : Nat := 0) : Raw := .mk key name type 0 0 nested symbols children
/-- Type parameters and type variables exchanged -/
def wTa1 : TabQueries := { getType := fun r => if r.type = 5 then .ok .typeVariable else if r.type = 6 then .ok .typeParameters else getType r }
/-- Any other number is a module. -/
def wTa2 : TabQueries := { getType := fun r => match getType r with | .error _ => .ok .module | x => x }
/-- 'module' by the type, not by the name -/
def wTa3 : TabQueries := { repr := fun N t => tabRepr N { t with raw := raw0 (if t.raw.type = 2 then tx "top" else tx "x") 2 } }
/-- The class of the object left out -/
def wTa4 : TabQueries := { repr := fun N t => tabRepr N { t with cls := cTable } }
/-- Children: whether there are names -/
def wTa5 : TabQueries := { hasChildren := fun t => !t.raw.symbols.isEmpty }
/-- Optimized: a function or a class -/
def wTa6 : TabQueries := { isOptimized := fun t => t.raw.type == 0 || t.raw.type == 1 }
/-- The names in the other order -/
def wTa7 : TabQueries := { getIdentifiers := fun t => (getIdentifiers t).reverse }
/-- Nested only for a function -/
def wTa8 : TabQueries := { isNested := fun t => t.raw.type == 0 && isNested t }
/-- The number of the line for the id -/
def wTa9 : TabQueries := { getId := getLineno }
def nm : Names Nat := ⟨fun _ => none, fun _ => .ok (tx "f")⟩
def tab0 (r : Raw) : Tab Nat := fresh cTable r 0
theorem wTa1_no : ¬TabLaw wTa1 := fun h => absurd ((h.2.1 (raw0 [] 5)).1 (5, .typeParameters, tx "type parameters") (by decide) rfl).1 (by decide)
theorem wTa2_no : ¬TabLaw wTa2 := fun h => absurd (((h.2.1 (raw0 [] 7)).2 (.inr (by decide))).2 (by decide +kernel)) (by decide +kernel)
theorem wTa3_no : ¬TabLaw wTa3 := fun h => by
  obtain ⟨k, a, -, b, -⟩ := (h.2.2 Nat nm (tab0 (raw0 (tx "top") 0))).2.1 (tx "f") rfl
  have := b rfl; rw [a rfl] at this; revert this; decide
theorem wTa4_no : ¬TabLaw wTa4 := fun h => by
  obtain ⟨k, -, a, b, -⟩ := (h.2.2 Nat nm (fresh cClass (raw0 (tx "top") 0) 0)).2.1 (tx "f") rfl
  have := b rfl; rw [a rfl] at this; revert this; decide
theorem wTa5_no : ¬TabLaw wTa5 := fun h => absurd ((h.2.2 Nat nm (tab0 (raw0 [] 0 0 [] [raw0 [] 0]))).2.2.2.2.2.2.2.1.2 ⟨_, .head _⟩) (by decide)
theorem wTa6_no : ¬TabLaw wTa6 := fun h => absurd ((h.2.2 Nat nm (tab0 (raw0 [] 1))).2.2.2.2.2.1.1 rfl) (by decide)
theorem wTa7_no : ¬TabLaw wTa7 := fun h => absurd (h.2.2 Nat nm (tab0 (raw0 [] 0 0 [(tx "a", 0), (tx "b", 0)]))).2.2.2.2.2.2.2.2 (by decide)
theorem wTa8_no : ¬TabLaw wTa8 := fun h => absurd ((h.2.2 Nat nm (tab0 (raw0 [] 1 1))).2.2.2.2.2.2.1.2 (by decide)) (by decide)
theorem wTa9_no : ¬TabLaw wTa9 := fun h => absurd (h.2.2 Nat nm (tab0 (.mk 0 [] 0 7 1 0 [] []))).2.2.1 (by decide)

/-! ### Function -/

instance (r : Raw) : Decidable (InDict r) := inferInstanceAs (Decidable (List.Nodup _))

def rf : Raw := raw0 (tx "f") 0 0 [(tx "l", 4098), (tx "p", 4100), (tx "c", 5 * 4096 + 2), (tx "i", 3 * 4096 + 16), (tx "e", 2 * 4096 + 1), (tx "fr", 4 * 4096 + 16), (tx "n", 4 * 4096 + 8)]
/-- What a query gives and keeps -/
def seen (r : R (List Txt) × Tab Nat) : R (List Txt) × List (Option (List Txt)) := (r.1, [r.2.params, r.2.locals, r.2.globals, r.2.nonlocals, r.2.frees, r.2.cells, r.2.methods])
theorem query_no {get : ∀ {F : Type}, Tab F → Option (List Txt)} {set : ∀ {F : Type}, Tab F → List Txt → Tab F} {P : Nat → Prop} [DecidablePred P] {f g : QueryFn} (hf : QueryLaw @get @set P @f) (hg : QueryLaw @get @set P @g)
    (n : get (tab0 rf) = none) : seen (f (tab0 rf)) = seen (g (tab0 rf)) := congrArg seen (((hf Nat (tab0 rf) (by decide)).2 n).trans ((hg Nat (tab0 rf) (by decide)).2 n).symm)
/-- The answer is not kept. -/
def wQu1 : QueryFn := fun t => ((getParameters t).1, t)
/-- Every local name is a parameter. -/
def wQu2 : QueryFn := kept (·.params) (fun t v => { t with params := some v }) (· &&& DEF_LOCAL)
/-- Locals without cells -/
def wQu3 : QueryFn := kept (·.locals) (fun t v => { t with locals := some v }) fun x => b2n (getScope x == LOCAL)
/-- Globals without the declared ones -/
def wQu4 : QueryFn := kept (·.globals) (fun t v => { t with globals := some v }) fun x => b2n (getScope x == GLOBAL_IMPLICIT)
/-- Nonlocals: all that is free -/
def wQu5 : QueryFn := kept (·.nonlocals) (fun t v => { t with nonlocals := some v }) fun x => b2n (getScope x == FREE)
/-- Free: without the declared nonlocals -/
def wQu6 : QueryFn := kept (·.frees) (fun t v => { t with frees := some v }) fun x => b2n (getScope x == FREE && x &&& DEF_NONLOCAL == 0)
/-- Cells kept as frees -/
def wQu7 : QueryFn := kept (·.cells) (fun t v => { t with frees := some v }) fun x => b2n (getScope x == CELL)
/-- Computed again in spite of an answer that is there -/
def wQu8 : QueryFn := fun t => getLocals { t with locals := none }
theorem wQu1_no : ¬ParamsLaw @wQu1 := fun h => absurd (query_no h params_law rfl) (by decide)
theorem wQu2_no : ¬ParamsLaw @wQu2 := fun h => absurd (query_no h params_law rfl) (by decide)
theorem wQu3_no : ¬LocalsLaw @wQu3 := fun h => absurd (query_no h locals_law rfl) (by decide)
theorem wQu4_no : ¬GlobalsLaw @wQu4 := fun h => absurd (query_no h globals_law rfl) (by decide)
theorem wQu5_no : ¬NonlocalsLaw @wQu5 := fun h => absurd (query_no h nonlocals_law rfl) (by decide)
theorem wQu6_no : ¬FreesLaw @wQu6 := fun h => absurd (query_no h frees_law rfl) (by decide)
theorem wQu7_no : ¬CellsLaw @wQu7 := fun h => absurd (query_no h cells_law rfl) (by decide)
theorem wQu8_no : ¬LocalsLaw @wQu8 := fun h => absurd (congrArg seen ((h Nat { tab0 rf with locals := some [] } (by decide)).1 [] rfl)) (by decide)

/-! ### get_methods -/

abbrev Log := List (Txt × Txt × Nat)
def warnW : Txt → Txt → Nat → Log → R Unit × Log := fun a b c w => (.ok (), w ++ [(a, b, c)])
def warnE : Txt → Txt → Nat → Log → R Unit × Log := fun a b c w => (.error (.ext 1), w ++ [(a, b, c)])
/-- m: a function; g: a generic one; k: a class; e: a function that is free; m again; u: a function without a symbol -/
def rc : Raw := raw0 (tx "K") 1 0 [(tx "m", 4098), (tx "g", 4098), (tx "k", 4098), (tx "e", 2 * 4096 + 3)]
  [raw0 (tx "m") 0, raw0 (tx "g") 5 0 [] [raw0 (tx "T") 6, raw0 (tx "g") 0], raw0 (tx "k") 1, raw0 (tx "e") 0, raw0 (tx "m") 0, raw0 (tx "u") 0]
def tc : Tab Nat := fresh cClass rc 0
def seenM (r : R (List Txt) × Tab Nat × Log) := (seen (r.1, r.2.1), r.2.2)
theorem methods_no {f : MethodsFn} (h : MethodsLaw @f) : seenM (f warnW tc []) = seenM (getMethods warnW tc []) := by
  have a := ((h Nat Log warnW tc []).2 _ rfl).2 rfl (isMethod tc.raw) (isMethod_iff _)
  have b := ((methods_law Nat Log warnW tc []).2 _ rfl).2 rfl (isMethod tc.raw) (isMethod_iff _)
  exact congrArg seenM (a.trans b.symm)
/-- No warning -/
def wMe1 : MethodsFn := fun warn t w => let r := getMethods (fun _ _ _ u => (.ok (), u)) t (); (r.1, r.2.1, w)
/-- Every local name of a child, a class too -/
def wMe2 : MethodsFn := fun warn t w => match warn (methodsText t.cls) (tx "DeprecationWarning") 2 w with
  | (.error e, w) => (.error e, t, w)
  | (.ok _, w) => let m := t.raw.children.foldl (fun d st => if isLocalSymbol t st.name then addTo d st.name else d) []; (.ok m, { t with methods := some m }, w)
/-- Generic functions left out -/
def wMe3 : MethodsFn := fun warn t w => match warn (methodsText t.cls) (tx "DeprecationWarning") 2 w with
  | (.error e, w) => (.error e, t, w)
  | (.ok _, w) => let m := t.raw.children.foldl (fun d st => if isLocalSymbol t st.name && st.type == 0 then addTo d st.name else d) []; (.ok m, { t with methods := some m }, w)
/-- Functions that are not local names too -/
def wMe4 : MethodsFn := fun warn t w => match warn (methodsText t.cls) (tx "DeprecationWarning") 2 w with
  | (.error e, w) => (.error e, t, w)
  | (.ok _, w) => let m := t.raw.children.foldl (fun d st => if st.type == 0 || (st.type == 5 && anyFunction st.name st.children) then addTo d st.name else d) []; (.ok m, { t with methods := some m }, w)
/-- A name once for each definition -/
def wMe5 : MethodsFn := fun warn t w => match warn (methodsText t.cls) (tx "DeprecationWarning") 2 w with
  | (.error e, w) => (.error e, t, w)
  | (.ok _, w) => let m := (t.raw.children.filter (isMethod t.raw)).map Raw.name; (.ok m, { t with methods := some m }, w)
/-- The answer in spite of an exception of the warning -/
def wMe6 : MethodsFn := fun warn t w => let r := getMethods (fun _ _ _ u => (.ok (), u)) t (); (r.1, r.2.1, (warn (methodsText t.cls) (tx "DeprecationWarning") 2 w).2)
theorem wMe1_no : ¬MethodsLaw @wMe1 := fun h => absurd (methods_no h) (by decide +kernel)
theorem wMe2_no : ¬MethodsLaw @wMe2 := fun h => absurd (methods_no h) (by decide +kernel)
theorem wMe3_no : ¬MethodsLaw @wMe3 := fun h => absurd (methods_no h) (by decide +kernel)
theorem wMe4_no : ¬MethodsLaw @wMe4 := fun h => absurd (methods_no h) (by decide +kernel)
theorem wMe5_no : ¬MethodsLaw @wMe5 := fun h => absurd (methods_no h) (by decide +kernel)
theorem wMe6_no : ¬MethodsLaw @wMe6 := fun h => absurd (congrArg seenM ((h Nat Log warnE tc []).1 _ _ rfl)) (by decide +kernel)

/-! ### Memo, children, lookup -/

/-- What can be seen of a heap: class, key and file of each table; the symbols; what the memo has for (1, 0), (2, 0) and (2, 1) -/
def sight (h : Heap Nat) := (h.tabs.map fun t => (t.cls, t.raw.key, t.file), h.syms, [(1, 0), (2, 0), (2, 1)].map h.memo.get)
def k1 : Raw := raw0 (tx "a") 0 (key := 1)
def k2 : Raw := raw0 (tx "b") 1 (key := 2)
def rt : Raw := raw0 (tx "top") 2 0 [(tx "a", 4098), (tx "b", 4098)] [k1, k2]
def h0 : Heap Nat := {}
/-- Always a new object -/
def wMk1 : MakeFn := fun N r f h => make N r f { h with memo := [] }
/-- The memo has the table alone as its key. -/
def wMk2 : MakeFn := fun N r f h => match N.hash f with
  | some e => (.error (asKey (tx "tuple") e), h)
  | none => match h.memo.find? (·.1.1 = r.key) with | some p => (.ok p.2, h) | none => make N r f h
/-- The hash of the name does not matter. -/
def wMk3 : MakeFn := fun N r f h => make ⟨fun _ => none, N.fmt⟩ r f h
/-- An exception of the hash as it is -/
def wMk5 : MakeFn := fun N r f h => match N.hash f with | some e => (.error e, h) | none => make N r f h
def nmT : Names Nat := ⟨fun _ => some (.typeError (tx "x")), fun _ => .ok []⟩
theorem wMk5_no : ¬MakeLaw @wMk5 := fun h => absurd (congrArg Prod.fst (((h Nat nmT k2 0 h0).1 _ rfl).1 _ rfl)) (by decide)
/-- The new object is not kept. -/
def wMk4 : MakeFn := fun N r f h => ((make N r f h).1, { (make N r f h).2 with memo := h.memo })
def h1 : Heap Nat := { tabs := [new k2 1], memo := [((2, 1), 0)] }
def nmE : Names Nat := ⟨fun _ => some (.ext 3), fun _ => .ok []⟩
theorem wMk1_no : ¬MakeLaw @wMk1 := fun h => absurd (congrArg Prod.fst (((h Nat nm k2 1 h1).2 rfl).1 0 (by decide))) (by decide)
theorem wMk2_no : ¬MakeLaw @wMk2 := fun h => by
  obtain ⟨_, a, -⟩ := ((h Nat nm k2 0 h1).2 rfl).2 (by decide)
  have b : (wMk2 nm k2 0 h1).1 = .ok h1.tabs.length := congrArg Prod.fst a
  revert b; decide
theorem wMk3_no : ¬MakeLaw @wMk3 := fun h => absurd (congrArg Prod.fst (((h Nat nmE k2 0 h0).1 _ rfl).2 (fun _ c => by cases c))) (by decide)
theorem wMk4_no : ¬MakeLaw @wMk4 := fun h => by
  obtain ⟨u, a, -, -, -, b⟩ := ((h Nat nm k2 0 h0).2 rfl).2 (by decide)
  have c := b (2, 0); have d : (wMk4 nm k2 0 h0).2 = u := congrArg Prod.snd a
  rw [← d] at c; revert c; decide
/-- A class is made a Function. -/
def wNe1 : ∀ {F : Type}, Raw → F → Tab F := fun r f => if r.type = 0 ∨ r.type = 1 then tabInit cFunction r f else tabInit cTable r f
/-- Every table is a plain one. -/
def wNe2 : ∀ {F : Type}, Raw → F → Tab F := fun r f => tabInit cTable r f
theorem wNe1_no : ¬NewLaw @wNe1 := fun h => absurd (congrArg Tab.cls ((h Nat k2 0).2.1 rfl)) (by decide)
theorem wNe2_no : ¬NewLaw @wNe2 := fun h => absurd (congrArg Tab.cls ((h Nat k1 0).1 rfl)) (by decide)
/-- The memo is left as it is. -/
def wFa1 : ∀ {F : Type}, Heap F → Heap F := fun h => h
theorem wFa1_no : ¬FactoryLaw @wFa1 := fun h => (h Nat h1).2.2.1 (2, 1) (by decide)
/-- The memo is a dict, which keeps every table alive. -/
def wFa2 : ∀ {F : Type}, Heap F → Heap F := fun h => { h with memo := [], weak := false }
theorem wFa2_no : ¬FactoryLaw @wFa2 := fun h => absurd ((h Nat h0).2.2.2 nm k2 0 _ _ rfl).2.1 (by decide)
/-- The last child first -/
def wKi1 : KidsFn := fun N t h => makeAll N t.file t.raw.children.reverse h
/-- Functions only -/
def wKi2 : KidsFn := fun N t h => makeAll N t.file (t.raw.children.filter (·.type = 0)) h
theorem kids_no {f : KidsFn} (h : KidsLaw @f) : ((f nm (tab0 rt) h0).1, sight (f nm (tab0 rt) h0).2) = ((getChildren nm (tab0 rt) h0).1, sight (getChildren nm (tab0 rt) h0).2) := by
  rw [h Nat nm (tab0 rt) h0 _ _ (made_all nm 0 rt.children h0)]; rfl
theorem wKi1_no : ¬KidsLaw @wKi1 := fun h => absurd (kids_no h) (by decide)
theorem wKi2_no : ¬KidsLaw @wKi2 := fun h => absurd (kids_no h) (by decide)
/-- All children, of any name -/
def wCh1 : CheckFn := fun N t _ h => getChildren N t h
/-- The first of the name only -/
def wCh2 : CheckFn := fun N t n h => makeAll N t.file ((t.raw.children.filter (·.name = n)).take 1) h
def rt2 : Raw := raw0 (tx "top") 2 0 [(tx "a", 4098)] [k1, raw0 (tx "a") 1 (key := 2)]
theorem check_no {f : CheckFn} (h : CheckLaw @f) (r : Raw) : (f nm (tab0 r) (tx "a") h0).1 = (checkChildren nm (tab0 r) (tx "a") h0).1 := by
  rw [h Nat nm (tab0 r) (tx "a") h0 _ _ (made_all nm 0 _ h0)]; rfl
theorem wCh1_no : ¬CheckLaw @wCh1 := fun h => absurd (check_no h rt) (by decide)
theorem wCh2_no : ¬CheckLaw @wCh2 := fun h => absurd (check_no h rt2) (by decide)
/-- The symbol is not kept. -/
def wLo1 : LookupFn := fun N t n h => let r := lookup N t n h; (r.1, t, r.2.2)
/-- The module by its type -/
def wLo2 : LookupFn := fun N t n h => let r := lookup N t n h; (r.1, r.2.1, { r.2.2 with syms := r.2.2.syms.map fun s => { s with moduleScope := decide (t.raw.type = 2) } })
/-- A name that is not there gives a symbol without flags. -/
def wLo3 : LookupFn := fun N t n h => match lookup N t n h with
  | (.error (.keyError (.inl m)), t, h) => (.ok h.syms.length, t, { h with syms := h.syms ++ [symInit m 0] })
  | r => r
/-- Without its namespaces -/
def wLo4 : LookupFn := fun N t n h => let r := lookup N t n h; (r.1, r.2.1, { r.2.2 with syms := r.2.2.syms.map fun s => { s with spaces := .unit } })
def tf : Tab Nat := tab0 (raw0 (tx "top") 0 0 [(tx "a", 4098)] [k1])
theorem lookup_no {f : LookupFn} (h : LookupLaw @f) : let r := f nm tf (.txt (tx "a")) h0; let q := lookup nm tf (.txt (tx "a")) h0; (r.1, r.2.1.symbols.get (tx "a"), r.2.2.syms) = (q.1, q.2.1.symbols.get (tx "a"), q.2.2.syms) := by
  obtain ⟨d, e, a⟩ := ((((h Nat nm tf h0).2.2.2 (tx "a")).2 rfl).2 4098 rfl _ _ (made_all nm 0 _ h0)).2 [0] rfl
  dsimp only; rw [e]; dsimp only; rw [a, if_pos rfl]; decide
theorem wLo1_no : ¬LookupLaw @wLo1 := fun h => absurd (lookup_no h) (by decide)
theorem wLo2_no : ¬LookupLaw @wLo2 := fun h => absurd (lookup_no h) (by decide)
theorem wLo3_no : ¬LookupLaw @wLo3 := fun h => absurd (congrArg Prod.fst ((((h Nat nm tf h0).2.2.2 (tx "b")).2 rfl).1 rfl)) (by decide)
theorem wLo4_no : ¬LookupLaw @wLo4 := fun h => absurd (lookup_no h) (by decide)
/-- Only names that are bound -/
def wGs1 : SymbolsFn := fun N t h => getSymbols.go N ((t.raw.symbols.filter fun p => p.2 &&& DEF_BOUND != 0).map (·.1)) t h
/-- The symbols are not kept. -/
def wGs2 : SymbolsFn := fun N t h => let r := getSymbols N t h; (r.1, t, r.2.2)
def tg : Tab Nat := tab0 (raw0 (tx "f") 0 0 [(tx "a", 4098), (tx "b", 3 * 4096 + 16)])
theorem symbols_no {f : SymbolsFn} (h : SymbolsLaw @f) : ((f nm tg h0).1, (f nm tg h0).2.1.symbols) = ((getSymbols nm tg h0).1, (getSymbols nm tg h0).2.1.symbols) := by
  have : Looked nm (tg.raw.symbols.map Prod.fst) tg h0 (getSymbols nm tg h0).1 (getSymbols nm tg h0).2.1 (getSymbols nm tg h0).2.2 := .next _ _ _ _ _ _ _ _ _ _ rfl (.next _ _ _ _ _ _ _ _ _ _ rfl (.done _ _))
  rw [h Nat nm tg h0 _ _ _ this]
theorem wGs1_no : ¬SymbolsLaw @wGs1 := fun h => absurd (symbols_no h) (by decide)
theorem wGs2_no : ¬SymbolsLaw @wGs2 := fun h => absurd (symbols_no h) (by decide)
/-- The module is not handed on. -/
def wSt1 : SymtableFn := fun N c a f b _ s => symtable N c a f b none s
/-- An exception of the compiler: the table of nothing -/
def wSt2 : SymtableFn := fun N c a f b d s => match symtable N c a f b d s with | (.error _, r) => (.ok 0, r) | x => x
theorem wSt1_no : ¬SymtableLaw (fun N c a f b d s => wSt1 N c a f b d s) := fun h => by
  have := congrArg (fun r => r.2.2) ((h Nat Unit Unit Unit Bool nm (fun _ _ _ d _ => (.ok k1, d.isSome)) () 0 () (some ()) h0 false).2 k1 true rfl _ _ rfl)
  revert this; decide
theorem wSt2_no : ¬SymtableLaw (fun N c a f b d s => wSt2 N c a f b d s) := fun h =>
  absurd (congrArg Prod.fst ((h Nat Unit Unit Unit Unit nm (fun _ _ _ _ _ => (.error (.ext 1), ())) () 0 () none h0 ()).1 _ _ rfl)) (by decide)
/-- '__main__' as the module of a call without one -/
def wSt3 : SymtableDefaultFn := fun N c a f b s => symtable N c a f b (some (tx "__main__")) s
/-- The empty text as the module of a call without one -/
def wSt4 : SymtableDefaultFn := fun N c a f b s => symtable N c a f b (some []) s
def tells : Unit → Nat → Unit → Option Txt → Option Txt → R Raw × Option Txt := fun _ _ _ d _ => (.ok k1, d)
theorem wSt3_no : ¬SymtableDefaultLaw @wSt3 := fun h => by
  have := congrArg (fun r => r.2.2) ((h Nat Unit Unit (Option Txt) nm tells () 0 () h0 none).2 k1 none rfl _ _ rfl)
  revert this; decide
theorem wSt4_no : ¬SymtableDefaultLaw @wSt4 := fun h => by
  have := congrArg (fun r => r.2.2) ((h Nat Unit Unit (Option Txt) nm tells () 0 () h0 none).2 k1 none rfl _ _ rfl)
  revert this; decide
/-- No mask -/
def wGe1 (n : Nat) : Nat := n >>> 12
theorem wGe1_no : ¬ScopeLaw wGe1 := fun h => absurd (h 65536) (by decide)
/-- The names that do not match -/
def wIm1 : ∀ {F : Type}, Tab F → (Nat → Nat) → R (List Txt) := fun t f => identsMatching t fun x => b2n (f x == 0)
theorem wIm1_no : ¬MatchLaw @wIm1 := fun h => absurd (h Nat (tab0 rf) (fun x => x) (by decide)) (by decide)
end PyLean.CoreLibs.SymMod
