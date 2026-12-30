import PyLean.TextLibs.Pf.Popen

/-! Lib/multiprocessing/spawn.py: steps that the files before do not have, with a proof for each that its relation leaves one outcome -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sn

open PyLean PyLean.CoreLibs.Cli Cn Ct Rs Rd Pf
open PyLean.TextLibs.Bd (T)

/-! ### `t.split('=')` -/
def parts (c : Nat) : T → List T | [] => [[]] | a :: t => if a = c then [] :: parts c t else match parts c t with | p :: r => (a :: p) :: r | [] => [[a]]
/-- l are the pieces of t between the signs c: none of them has the sign, and with the sign between them they are t. -/
def Parts (c : Nat) (t : T) (l : List T) : Prop := l ≠ [] ∧ (∀ p ∈ l, c ∉ p) ∧ List.intercalate [c] l = t
theorem parts_some {c t} : ∃ p r, parts c t = p :: r := by
  cases t with
  | nil => exact ⟨_, _, rfl⟩
  | cons a t => unfold parts; split; exact ⟨_, _, rfl⟩; split <;> exact ⟨_, _, rfl⟩
theorem inter_cons {c : Nat} {p q : T} {r : List T} : List.intercalate [c] (p :: q :: r) = p ++ c :: List.intercalate [c] (q :: r) := by simp [List.intercalate, List.intersperse]
theorem inter_one {c : Nat} {p : T} : List.intercalate [c] [p] = p := by simp [List.intercalate, List.intersperse]
theorem inter_head {c a : Nat} {p : T} {r : List T} : List.intercalate [c] ((a :: p) :: r) = a :: List.intercalate [c] (p :: r) := by
  cases r with
  | nil => rw [inter_one, inter_one]
  | cons q r => rw [inter_cons, inter_cons]; rfl
theorem parts_ok {c} : ∀ {t}, Parts c t (parts c t)
  | [] => ⟨by simp [parts], by simp [parts], by simp [parts, inter_one]⟩
  | a :: t => by
    have ⟨_, h2, h3⟩ := parts_ok (c := c) (t := t)
    have ⟨p, r, e⟩ := parts_some (c := c) (t := t)
    rw [e] at h2 h3; unfold parts; rw [e]; by_cases h : a = c
    · rw [if_pos h]; exact ⟨by simp, by intro q m; rcases List.mem_cons.1 m with rfl | m; simp; exact h2 q m, by rw [inter_cons, h3, h]; rfl⟩
    · rw [if_neg h]; refine ⟨by simp, ?_, by rw [inter_head, h3]⟩
      intro q m; rcases List.mem_cons.1 m with rfl | m
      · intro k; rcases List.mem_cons.1 k with k | k; exact h k.symm; exact h2 p (by simp) k
      · exact h2 q (by simp [m])
theorem parts_only {c} : ∀ {l : List T} {t}, Parts c t l → l = parts c t
  | [], _, h => (h.1 rfl).elim
  | [p], t, ⟨_, h2, h3⟩ => by
    rw [inter_one] at h3; subst h3; have h := h2 p (by simp); clear h2
    induction p with
    | nil => rfl
    | cons a p ih => unfold parts; rw [if_neg fun e => h (by simp [e]), ← ih (by simp) fun m => h (by simp [m])]
  | p :: q :: r, t, ⟨_, h2, h3⟩ => by
    have ih := parts_only (c := c) (l := q :: r) ⟨by simp, fun x m => h2 x (List.mem_cons_of_mem _ m), rfl⟩
    rw [inter_cons] at h3; subst h3; have h := h2 p (by simp); clear h2
    induction p with
    | nil => show _ = parts c (c :: _); unfold parts; rw [if_pos rfl, ← ih]
    | cons a p k => show _ = parts c (a :: (p ++ _)); unfold parts; rw [if_neg fun e => h (by simp [e]), ← k (by simp) fun m => h (by simp [m])]
theorem parts_iff {c t l} : Parts c t l ↔ l = parts c t := ⟨parts_only, fun e => e ▸ parts_ok⟩

/-! ### `kwds[name] = v` for a dict with texts as its keys -/
def putKw (n : T) (v : V) : Names → Names | [] => [(n, v)] | p :: l => if p.1 = n then (n, v) :: l else p :: putKw n v l
/-- A key that is there keeps its place; a new one comes last. -/
def PutKw (n : T) (v : V) (l r : Names) : Prop := (∀ a x b, l = a ++ (n, x) :: b → n ∉ a.map (·.1) → r = a ++ (n, v) :: b) ∧ (n ∉ l.map (·.1) → r = l ++ [(n, v)])
theorem putKw_at {n v x} {b : Names} : ∀ {a : Names}, n ∉ a.map (·.1) → putKw n v (a ++ (n, x) :: b) = a ++ (n, v) :: b
  | [], _ => by simp [putKw]
  | p :: a, h => by
    have h1 : ¬p.1 = n := fun e => h (by simp [e])
    show putKw n v (p :: (a ++ _)) = _; unfold putKw; rw [if_neg h1, putKw_at fun m => h (List.mem_cons_of_mem _ m)]; rfl
theorem putKw_new {n v} : ∀ {l : Names}, n ∉ l.map (·.1) → putKw n v l = l ++ [(n, v)]
  | [], _ => rfl
  | p :: l, h => by unfold putKw; rw [if_neg fun e => h (by simp [e]), putKw_new fun m => h (List.mem_cons_of_mem _ m)]; rfl
theorem has_key {n : T} : ∀ {l : Names}, n ∈ l.map (·.1) → ∃ a x b, l = a ++ (n, x) :: b ∧ n ∉ a.map (·.1)
  | [], h => nomatch h
  | p :: l, h => by
    by_cases e : p.1 = n
    · exact ⟨[], p.2, l, by rw [← e]; rfl, by simp⟩
    · have h' : n ∈ l.map (·.1) := (List.mem_cons.1 h).resolve_left fun q => e q.symm
      obtain ⟨a, x, b, h1, h2⟩ := has_key h'
      exact ⟨p :: a, x, b, by rw [h1]; rfl, fun m => by rcases List.mem_cons.1 m with m | m; exact e m.symm; exact h2 m⟩
theorem putKw_iff {n v l r} : PutKw n v l r ↔ r = putKw n v l := by
  constructor
  · intro h; by_cases m : n ∈ l.map (fun q => q.1)
    · obtain ⟨a, x, b, h1, h2⟩ := has_key m; rw [h.1 a x b h1 h2, h1, putKw_at h2]
    · rw [h.2 m, putKw_new m]
  · intro e; subst e; exact ⟨fun a x b h1 h2 => (by rw [h1]; exact putKw_at h2), fun m => putKw_new m⟩

/-! ### Lists that the outside gives -/
/-- `v[2:]` for a list or tuple v, and the error of None and an int; for the rest there is no rule. -/
def restM (v : V) : M (List V) := match kdOf v with | .tup l | .lst l => return l.drop 2 | _ => if v = .none ∨ (numOf v).isSome = true then raise (typeX (cs "'" ++ (typeName v ++ cs "' object is not subscriptable"))) else raise badShape
def Rest {β : Type} (v : V) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (∀ l, kdOf v = .tup l ∨ kdOf v = .lst l → K (l.drop 2) s) ∧ ((∀ l, ¬(kdOf v = .tup l ∨ kdOf v = .lst l)) →
  (v = .none ∨ (numOf v).isSome = true → y = (.error (typeX (cs "'" ++ (typeName v ++ cs "' object is not subscriptable"))), s)) ∧ (¬(v = .none ∨ (numOf v).isSome = true) → y = (.error badShape, s)))
theorem rest_iff {β : Type} {v} {w : World} {s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Rest v s y K ↔ y = Then (restM v w s) k := by
  unfold Rest restM
  have other : (∀ l, ¬(kdOf v = .tup l ∨ kdOf v = .lst l)) → (((∀ l, kdOf v = .tup l ∨ kdOf v = .lst l → K (l.drop 2) s) ∧ ((∀ l, ¬(kdOf v = .tup l ∨ kdOf v = .lst l)) → (v = .none ∨ (numOf v).isSome = true → y = (.error (typeX (cs "'" ++ (typeName v ++ cs "' object is not subscriptable"))), s)) ∧ (¬(v = .none ∨ (numOf v).isSome = true) → y = (.error badShape, s)))) ↔
      y = Then ((if v = .none ∨ (numOf v).isSome = true then raise (typeX (cs "'" ++ (typeName v ++ cs "' object is not subscriptable"))) else raise badShape : M (List V)) w s) k) := by
    intro n; rw [ite_run, then_ite]; exact Iff.trans ⟨fun g => g.2 n, fun g => ⟨fun l e => (n l e).elim, fun _ => g⟩⟩ (if_iff Iff.rfl Iff.rfl)
  cases e : kdOf v with
  | tup l => exact Iff.trans ⟨fun g => g.1 l (.inl rfl), fun g => ⟨fun _ e => (by rcases e with e | e <;> cases e; exact g), fun n => (n l (.inl rfl)).elim⟩⟩ (h _ _)
  | lst l => exact Iff.trans ⟨fun g => g.1 l (.inr rfl), fun g => ⟨fun _ e => (by rcases e with e | e <;> cases e; exact g), fun n => (n l (.inr rfl)).elim⟩⟩ (h _ _)
  | _ => have a := other (by intro l q; rw [e] at q; rcases q with q | q <;> cases q); rw [e] at a; exact a
/-- The members of a list; for anything else there is no rule. -/
def listOnly (v : V) : M (List V) := match kdOf v with | .lst l => return l | _ => raise badShape
def ListOnly {β : Type} (v : V) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (∀ l, kdOf v = .lst l → K l s) ∧ ((∀ l, ¬kdOf v = .lst l) → y = (.error badShape, s))
theorem listOnly_iff {β : Type} {v} {w : World} {s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ListOnly v s y K ↔ y = Then (listOnly v w s) k := by
  unfold ListOnly listOnly; cases kdOf v with
  | lst l => exact Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun n => (n l rfl).elim⟩⟩ (h _ _)
  | _ => exact ⟨fun g => g.2 (by intro l e; cases e), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩
/-- `[...] + v`: the members of the list v; an object has no rule. -/
def addedM (v : V) : M (List V) := match kdOf v with | .lst l => return l | _ => if isObj v = true then raise badShape else raise (typeX (cs "can only concatenate list (not \"" ++ (cut200 (kindName v) ++ cs "\") to list")))
def Added {β : Type} (v : V) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (∀ l, kdOf v = .lst l → K l s) ∧ ((∀ l, ¬kdOf v = .lst l) → (isObj v = true → y = (.error badShape, s)) ∧ (¬isObj v = true → y = (.error (builtinX "TypeError" [] (cs "can only concatenate list (not \"" ++ (cut200 (kindName v) ++ cs "\") to list"))), s)))
theorem added_iff {β : Type} {v} {w : World} {s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Added v s y K ↔ y = Then (addedM v w s) k := by
  unfold Added addedM
  have other : (∀ l, ¬kdOf v = .lst l) → (((∀ l, kdOf v = .lst l → K l s) ∧ ((∀ l, ¬kdOf v = .lst l) → (isObj v = true → y = (.error badShape, s)) ∧ (¬isObj v = true → y = (.error (builtinX "TypeError" [] (cs "can only concatenate list (not \"" ++ (cut200 (kindName v) ++ cs "\") to list"))), s)))) ↔ y = Then ((if isObj v = true then raise badShape else raise (typeX (cs "can only concatenate list (not \"" ++ (cut200 (kindName v) ++ cs "\") to list"))) : M (List V)) w s) k) := by
    intro n; rw [ite_run, then_ite]; exact Iff.trans ⟨fun g => g.2 n, fun g => ⟨fun l e => (n l e).elim, fun _ => g⟩⟩ (if_iff Iff.rfl Iff.rfl)
  cases e : kdOf v with
  | lst l => exact Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun n => (n l rfl).elim⟩⟩ (h _ _)
  | _ => have a := other (by intro l q; rw [e] at q; cases q); rw [e] at a; exact a

/-- `l.index('')`: the place of the first member that is equal to the empty text. An object is asked; no other value than the empty text is equal to it. -/
def blankM : List V → M (Option Nat)
  | [] => return none
  | m :: l => if isObj m = true then do if (← truthM (← call "==" [m, .str []])) = true then return some 0 else return (← blankM l).map (· + 1)
    else if m = .str [] then return some 0 else do return (← blankM l).map (· + 1)
def Blank {β : Type} (w : World) (y : R β) : List V → (Option Nat → S → Prop) → S → Prop
  | [], K, s => K none s
  | m :: l, K, s => (isObj m = true → On (w.ask "==" [m, .str []] s) y fun e s => Truth e w s y fun b s => (b = true → K (some 0) s) ∧ (¬b = true → Blank w y l (fun i s => K (i.map (· + 1)) s) s)) ∧
    (¬isObj m = true → (m = .str [] → K (some 0) s) ∧ (¬m = .str [] → Blank w y l (fun i s => K (i.map (· + 1)) s) s))
theorem blank_iff {β : Type} {w} {y : R β} : ∀ {l s K} {k : Option Nat → S → R β}, (∀ v s, K v s ↔ y = k v s) → (Blank w y l K s ↔ y = Then (blankM l w s) k)
  | [], _, _, _, h => h _ _
  | m :: l, _, _, _, h => by
    unfold Blank blankM; rw [ite_run, then_ite]; refine if_iff ?_ ?_
    · simp only [bind_run, then_then]; refine on_iff fun _ _ => truth_iff fun _ _ => ?_
      rw [ite_run, then_ite]; refine if_iff (h _ _) ?_
      simp only [bind_run, then_then, pure_run, then_ok]; exact blank_iff fun _ _ => h _ _
    · rw [ite_run, then_ite]; refine if_iff (h _ _) ?_
      simp only [bind_run, then_then, pure_run, then_ok]; exact blank_iff fun _ _ => h _ _

/-- `m.endswith(t)`: of a text at once, everything else is asked. -/
def endsL (m : V) (t : T) : L V := match m with | .str u => return .bool (decide (t <:+ u)) | m => me m "endswith" [.str t] []
def EndsAt (m : V) (t : T) (w : World) (s : S) (y : R V) : Prop := (∀ u, m = .str u → (t <:+ u → y = (.ok (.bool true), s)) ∧ (¬t <:+ u → y = (.ok (.bool false), s))) ∧ ((∀ u, m ≠ .str u) → MethK m "endswith" [.str t] [] w s y fun v s => y = (.ok v, s))
theorem ends_iff {m t w s y} : EndsAt m t w s y ↔ Gives (endsL m t) w s y := by
  unfold EndsAt endsL; cases m with
  | str u =>
    refine Iff.trans ⟨fun g => g.1 u rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun n => (n u rfl).elim⟩⟩ ?_
    dsimp only; by_cases h : t <:+ u
    · rw [decide_eq_true h]; exact ⟨fun g => gives_pure.1 (g.1 h), fun g => ⟨fun _ => gives_pure.2 g, fun n => (n h).elim⟩⟩
    · rw [decide_eq_false h]; exact ⟨fun g => gives_pure.1 (g.2 h), fun g => ⟨fun n => (h n).elim, fun _ => gives_pure.2 g⟩⟩
  | _ => exact Iff.trans ⟨fun g => g.2 (by intro u e; cases e), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ (by cz)
/-- The key s of a dict and its value -/
def kv (n : String) (v : V) : V := V.list [.str (cs n), v]
macro_rules | `(tactic| cz1) => `(tactic| first
  | with_reducible refine step_iff (fun _ h => rest_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => listOnly_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => added_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => blank_iff h) fun _ _ => ?_
  | with_reducible refine behind_iff (fun _ => ends_iff) fun _ _ => ?_
  | fail "no step")
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sn
