import PyLean.CoreLibs.SymMod.Main
import PyLean.CoreLibs.SymMod.Wrong

/-! Wrong functions that MainLaw refuses, and two properties that are false. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.SymMod
open PyLean.CoreLibs.PstatsMod
open PyLean.CoreLibs.TraceMod (M Steps steps_fun)

theorem source_fun {ω : Type} {P : Prog ω} {a w r v r' v'} (x : Source P a w r v) (y : Source P a w r' v') : r = r' ∧ v = v' := by
  cases x <;> cases y <;> simp_all
theorem prints_fun {ω : Type} {P : Prog ω} {l w r v r' v'} (x : Prints P l w r v) (y : Prints P l w r' v') : r = r' ∧ v = v' := by
  induction x generalizing r' v' with
  | done w => cases y; exact ⟨rfl, rfl⟩
  | noSource a l w e v s => cases y <;> (rename_i s' _ _ _; obtain ⟨p, q⟩ := source_fun s (by assumption); simp_all)
  | noTable a l w s n v e u s1 t1 => cases y <;> (obtain ⟨p, q⟩ := source_fun s1 (by assumption); simp_all)
  | broken a l w s n v r u e x s1 t1 st => 
    cases y with
    | noSource _ _ _ _ _ s2 => obtain ⟨p, q⟩ := source_fun s1 s2; simp_all
    | noTable _ _ _ _ _ _ _ _ s2 t2 => obtain ⟨p, q⟩ := source_fun s1 s2; simp_all
    | broken _ _ _ _ _ _ _ _ _ _ s2 t2 st2 =>
      obtain ⟨p, q⟩ := source_fun s1 s2; cases p; cases q; rw [t1] at t2; cases t2; obtain ⟨p, q⟩ := steps_fun st st2; cases p; exact ⟨rfl, q⟩
    | next _ _ _ _ _ _ _ _ _ _ _ s2 t2 st2 _ =>
      obtain ⟨p, q⟩ := source_fun s1 s2; cases p; cases q; rw [t1] at t2; cases t2; obtain ⟨p, q⟩ := steps_fun st st2; cases p
  | next a l w s n v r u x q y' s1 t1 st _ ih =>
    cases y with
    | noSource _ _ _ _ _ s2 => obtain ⟨p, q⟩ := source_fun s1 s2; simp_all
    | noTable _ _ _ _ _ _ _ _ s2 t2 => obtain ⟨p, q⟩ := source_fun s1 s2; simp_all
    | broken _ _ _ _ _ _ _ _ _ _ s2 t2 st2 =>
      obtain ⟨p, q⟩ := source_fun s1 s2; cases p; cases q; rw [t1] at t2; cases t2; obtain ⟨p, q⟩ := steps_fun st st2; cases p
    | next _ _ _ _ _ _ _ _ _ _ _ s2 t2 st2 z =>
      obtain ⟨p, q⟩ := source_fun s1 s2; cases p; cases q; rw [t1] at t2; cases t2; obtain ⟨p, q⟩ := steps_fun st st2; cases q; exact ih z

/-- A world that writes down what happens, with one table: a module with a function in it that has a nested class -/
abbrev Lg := List (Txt × Txt)
def kid2 : Raw := .mk 2 (tx "K") 1 0 3 1 [] []
def kid1 : Raw := .mk 1 (tx "f") 0 0 2 0 [(tx "a", 4100), (tx "g", 3 * 4096 + 16)] [kid2]
def modR : Raw := .mk 0 (tx "top") 2 0 0 0 [(tx "f", 4098)] [kid1]
def ids : Nat → Raw | 0 => modR | 1 => kid1 | _ => kid2
def wr {α : Type} (a : String) (b : Txt) (v : α) (w : Lg) : R α × Lg := (.ok v, w ++ [(tx a, b)])
def PW : Prog Lg := ⟨wr "stdin" [] 1, fun n m => wr "open" (n ++ [32] ++ m) 2, fun _ => wr "read" [] 3, fun _ => wr "close" [] (), fun s n m _ => wr "table" (n ++ [32] ++ m) modR, fun t => wr "out" t ()⟩
/-- The same with files that cannot be read -/
def PE : Prog Lg := { PW with read := fun _ w => (.error (.ext 1), w) }
theorem real_mod : Real ids modR := ⟨rfl, by decide, by decide, ⟨rfl, by decide, by decide, ⟨rfl, by decide, by decide, trivial⟩, trivial⟩, trivial⟩
theorem sound0 : Sound ids ({} : Heap Txt) := ⟨fun _ _ _ h => (by cases h), fun i _ h => (by rw [show ({} : Heap Txt).tabs[i]? = none from rfl] at h; cases h)⟩
def outcome (r : R Unit × Heap Txt × Lg) : R Unit × Lg := (r.1, r.2.2)
theorem main_same {f : MainFn} (h : MainLaw @f) {P : Prog Lg} (hP : ∀ s n m o w r v, P.csym s n m o w = (.ok r, v) → Real ids r) (args) : outcome (f P args ({}, [])) = outcome (main P args ({}, [])) := by
  obtain ⟨r, h1, v, a, b⟩ := h Lg P ids hP args {} [] sound0
  obtain ⟨r', h1', v', a', b'⟩ := main_law Lg P ids hP args {} [] sound0
  obtain ⟨p, q⟩ := prints_fun a a'
  rw [b, b']; exact Prod.ext p q
theorem pw_real : ∀ s n m o w r v, PW.csym s n m o w = (.ok r, v) → Real ids r := fun _ _ _ _ _ _ _ h => by cases h; exact real_mod
theorem pe_real : ∀ s n m o w r v, PE.csym s n m o w = (.ok r, v) → Real ids r := fun _ _ _ _ _ _ _ h => by cases h; exact real_mod
/-- Without an argument nothing is done. -/
def wMn1 : MainFn := fun P args => mainAll P args
/-- `-` is a file like others. -/
def wMn2 : MainFn := fun P args => mainAll { P with stdin := readFile P (tx "-") } (if args.isEmpty then [tx "-"] else args)
/-- The children are not printed. -/
def wMn3 : MainFn := fun P args => main { P with csym := fun s n m o w => match P.csym s n m o w with | (.ok (.mk k a t i l e y _), w) => (.ok (.mk k a t i l e y []), w) | x => x } args
/-- No empty line -/
def wMn4 : MainFn := fun P args => main { P with out := fun t w => if t = [] then (.ok (), w) else P.out t w } args
/-- Compiled as an expression -/
def wMn5 : MainFn := fun P args => main { P with csym := fun s n _ o w => P.csym s n (tx "eval") o w } args
/-- The file is not closed if reading fails. -/
def wMn6 : MainFn := fun P args => main { P with openF := fun n m w => match P.openF n m w with | (.ok f, w) => (match P.read f w with | (.error e, w) => (.error e, w) | (.ok _, _) => (.ok f, w)) | x => x } args
/-- The first argument only -/
def wMn7 : MainFn := fun P args => main P (args.take 1)
/-- Nested tables are not marked. -/
def wMn8 : MainFn := fun P args => main { P with out := fun t => P.out (if t = titleLine (tx "a") kid2 2 then titleLine (tx "a") (.mk 2 (tx "K") 1 0 3 0 [] []) 2 else t) } args
/-- The file opened as text -/
def wMn9 : MainFn := fun P args => main { P with openF := fun n _ => P.openF n (tx "r") } args
theorem wMn9_no : ¬MainLaw @wMn9 := fun h => absurd (main_same h pw_real [tx "a"]) (by decide +kernel)
theorem wMn1_no : ¬MainLaw @wMn1 := fun h => absurd (main_same h pw_real []) (by decide +kernel)
theorem wMn2_no : ¬MainLaw @wMn2 := fun h => absurd (main_same h pw_real [tx "-"]) (by decide +kernel)
theorem wMn3_no : ¬MainLaw @wMn3 := fun h => absurd (main_same h pw_real [tx "a"]) (by decide +kernel)
theorem wMn4_no : ¬MainLaw @wMn4 := fun h => absurd (main_same h pw_real [tx "a"]) (by decide +kernel)
theorem wMn5_no : ¬MainLaw @wMn5 := fun h => absurd (main_same h pw_real [tx "a"]) (by decide +kernel)
theorem wMn6_no : ¬MainLaw @wMn6 := fun h => absurd (main_same h pe_real [tx "a"]) (by decide +kernel)
theorem wMn7_no : ¬MainLaw @wMn7 := fun h => absurd (main_same h pw_real [tx "a", tx "b"]) (by decide +kernel)
theorem wMn8_no : ¬MainLaw @wMn8 := fun h => absurd (main_same h pw_real [tx "a"]) (by decide +kernel)
/-- The children of a table, made anew every time -/
def wCa1 : KidsFn := fun N t h => getChildren N t { h with memo := [] }
theorem wCa1_no : ¬ChildrenAre @wCa1 := fun h => by
  let C : Nat → Raw := fun k => if k = 1 then k1 else k2
  obtain ⟨is, u, e, -, -, -, again⟩ := h Nat nm C (tab0 rt) h0 rfl (by intro r hr; simp only [tab0, fresh, rt, raw0, Raw.children, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> rfl) ⟨fun _ _ _ h => (by cases h), fun i _ h => (by rw [show h0.tabs[i]? = none from rfl] at h; cases h)⟩
  have a := again u (.refl u)
  have e1 : is = [0, 1] := by
    have : (wCa1 nm (tab0 rt) h0).1 = .ok [0, 1] := by decide
    rw [e] at this; cases this; rfl
  have e2 : u = (wCa1 nm (tab0 rt) h0).2 := by rw [e]
  have b := congrArg Prod.fst a
  rw [e1, e2] at b; revert b; decide

/-! ### Two properties that are false -/

/-- A name of a function is global (`is_global()`) only if its scope is global. -/
def GlobalByScope : Prop := ∀ (F : Type) [DecidableEq F] (N : Names F) (t : Tab F) n h s t' h' y, t.raw.type = 0 → t.symbols = [] → lookup N t (.txt n) h = (.ok s, t', h') → h'.syms[s]? = some y → y.isGlobal = true → y.scope = 2 ∨ y.scope = 3
theorem globalByScope_refuted : ¬GlobalByScope := fun h => by
  have := h Nat nm (tab0 (raw0 (tx "top") 0 0 [(tx "x", 4098)])) (tx "x") h0 0 _ _ (symInit (tx "x") 4098 (some []) true) rfl rfl rfl rfl (by decide)
  revert this; decide
/-- `_Py_Mangle`, Python/symtable.c: the name that the class gives to a private name in it -/
def mangle (cls name : Txt) : Txt :=
  let c := cls.dropWhile (· = 95)
  if name.take 2 = [95, 95] ∧ (name.reverse.take 2 ≠ [95, 95]) ∧ 46 ∉ name ∧ c ≠ [] then 95 :: (c ++ name) else name
/-- A function in a class body whose symbol, as the compiler names it, is a local name of the class, is a method; its symbol is a namespace. -/
def PrivateMethods : Prop := ∀ (t : Tab Nat) (st : Raw) (x : Nat), t.raw.type = 1 → t.symbols = [] → t.methods = none → st ∈ t.raw.children → st.type = 0 → t.raw.symbols.get (mangle t.raw.name st.name) = some x → scopeOf x = 1 →
  (∀ l t' w, getMethods (fun _ _ _ u => (.ok (), u)) t () = (.ok l, t', w) → mangle t.raw.name st.name ∈ l) ∧
  ∀ s t' h' y, lookup nm t (.txt (mangle t.raw.name st.name)) h0 = (.ok s, t', h') → h'.syms[s]? = some y → y.isNamespace = true
theorem privateMethods_refuted : ¬PrivateMethods := fun h => by
  have := (h (fresh cClass (raw0 (tx "C") 1 0 [(tx "_C__m", 4098)] [raw0 (tx "__m") 0]) 0) (raw0 (tx "__m") 0) 4098 rfl rfl rfl (.head _) rfl (by decide) (by decide)).1 [] _ () rfl
  exact absurd this (by decide)
end PyLean.CoreLibs.SymMod
