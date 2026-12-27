import PyLean.CoreLibs.InspectMod.FromReg
import PyLean.CoreLibs.InspectMod.BindLaws

/-! Lib/inspect.py, CPython 3.15.2: `_signature_from_builtin`, :2307-2320, and `getclosurevars`, :1520-1573. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

section
variable {ω U β : Type} [DecidableEq U] (W : Q ω U)
/-- `_signature_from_builtin`; `skip_bound_arg` and the class go on to `_signature_fromstr`. -/
def fromBuiltin (o : U) : M ω U U := do
  if ← not_ (sigIsBuiltin W.toI o) then err "TypeError" ((← W.repr o) ++ cs " is not a Python builtin function")
  else
    let s ← getD W.toI o "__text_signature__" W.none
    if ← not_ (W.truth s) then err "ValueError" (cs "no signature found for builtin " ++ (← W.repr o)) else W.fromStr o s
/-- A TypeError for what is no builtin; a ValueError without a true text; else the signature of the text. -/
def FromBuiltinIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Prop :=
  SigBuiltinIs W.toI o s R fun b s => if b then Get W.toI R o "__text_signature__" W.none (fun t s => Then (W.truth t s) R fun b s => if b then Then (W.fromStr o t s) R k else Bad W R o "ValueError" "no signature found for builtin " "" s) s
    else Bad W R o "TypeError" "" " is not a Python builtin function" s
theorem fromBuiltinE : Only (FromBuiltinIs W) (fromBuiltin W) := only fun o s R k => by
  unfold FromBuiltinIs fromBuiltin Bad
  rw [then_bind, not_iff', sigBuiltin_iff]
  refine then_congr fun b s => ?_
  cases b
  · simp [then_bind, then_err, cs]
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, then_bind, getD_iff, not_iff', then_ite, then_err]
    refine tries_congr (fun t s => ?_) fun e s => ofRest_iff.iteD ?_ Iff.rfl
    all_goals
      refine then_congr fun b s => ?_
      cases b <;> simp [cs]
end

/-! ### `getclosurevars` -/

inductive Op where
  | attr | glob | other
  deriving DecidableEq
/-- What a function has: `co_freevars`, the cells of `__closure__` (none is None, and an empty cell is none), the instructions with their `argval`, and `__globals__`. -/
structure Clo (U : Type) where
  freevars : List PStr
  closure : Option (List (Option U))
  code : List (Op × PStr)
  globals : List (PStr × U)
structure CVars (U : Type) where
  nonlocals : List (PStr × U)
  globals : List (PStr × U) := []
  builtins : List (PStr × U) := []
  unbound : List PStr := []
  deriving DecidableEq
section
variable {U : Type}
def cells : List (PStr × Option U) → List (PStr × U) → Except (Exc U) (List (PStr × U))
  | [], acc => .ok acc
  | (_, none) :: _, _ => .error (.py "ValueError" (cs "Cell is empty"))
  | (n, some v) :: l, acc => cells l (put n v acc)
def addSet (n : PStr) (l : List PStr) : List PStr := if n ∈ l then l else l ++ [n]
/-- :1556-1562. -/
def scan (s : List PStr × List PStr) (i : Op × PStr) : List PStr × List PStr := match i.1 with
  | .attr => (addSet i.2 s.1, s.2)
  | .glob => (s.1, addSet i.2 s.2)
  | .other => s
/-- :1563-1570. -/
def resolve (g b : List (PStr × U)) (r : CVars U) (n : PStr) : CVars U := match g.lookup n with
  | some v => { r with globals := put n v r.globals }
  | none => match b.lookup n with
    | some v => { r with builtins := put n v r.builtins }
    | none => { r with unbound := addSet n r.unbound }
/-- :1535-1573; `std` is `builtins.__dict__`, and `ns` the dict that a value of `__builtins__` is or, as a module, has. -/
def closureOf (std : List (PStr × U)) (ns : U → List (PStr × U)) (f : Clo U) : Except (Exc U) (CVars U) := do
  let nl ← (match f.closure with | none => .ok [] | some c => cells (f.freevars.zip c) [])
  let b := match f.globals.lookup (cs "__builtins__") with | some x => ns x | none => std
  let s := f.code.foldl scan ([], [])
  return s.2.foldl (resolve f.globals b) { nonlocals := nl, unbound := s.1 }

/-- The free variables with their cells. -/
def pairs (f : Clo U) : List (PStr × Option U) := match f.closure with | none => [] | some c => f.freevars.zip c
def held (l : List (PStr × Option U)) : List (PStr × U) := l.filterMap fun x => x.2.map fun v => (x.1, v)
/-- The free variables with the values of their cells, where an empty one is a ValueError. A name that some LOAD_GLOBAL loads is in the globals with its value, or else in the builtins with its value there, or else unbound; so is each name of a LOAD_ATTR. The builtins are those that the globals name, or the
module of that name. Dicts are equal if they give the same values, and sets if they have the same members. -/
def ClosureIs (std : List (PStr × U)) (ns : U → List (PStr × U)) (f : Clo U) (r : Except (Exc U) (CVars U)) : Prop :=
  let b := match f.globals.lookup (cs "__builtins__") with | some x => ns x | none => std
  if ∃ x ∈ pairs f, x.2 = none then r = .error (.py "ValueError" (cs "Cell is empty")) else ∃ c, r = .ok c ∧
    c.nonlocals = held (pairs f) ∧
    (∀ n, c.globals.lookup n = if (Op.glob, n) ∈ f.code then f.globals.lookup n else none) ∧
    (∀ n, c.builtins.lookup n = if (Op.glob, n) ∈ f.code ∧ f.globals.lookup n = none then b.lookup n else none) ∧
    ∀ n, n ∈ c.unbound ↔ (Op.attr, n) ∈ f.code ∨ (Op.glob, n) ∈ f.code ∧ f.globals.lookup n = none ∧ b.lookup n = none
theorem mem_addSet (n m : PStr) (l : List PStr) : m ∈ addSet n l ↔ m ∈ l ∨ m = n := by
  unfold addSet; split
  · exact ⟨Or.inl, fun h => h.elim id fun e => e ▸ ‹n ∈ l›⟩
  · simp
theorem lookup_put {A : Type} (n m : PStr) (v : A) : ∀ d : List (PStr × A), (put n v d).lookup m = if m = n then some v else d.lookup m
  | [] => by
    unfold put; rw [List.lookup_cons]
    by_cases h : m = n
    · simp [h]
    · have : (m == n) = false := by simpa using h
      simp [h, this]
  | (k, w) :: d => by
    unfold put
    by_cases hk : k = n
    · subst hk; rw [if_pos rfl, List.lookup_cons, List.lookup_cons]
      by_cases h : m = k
      · simp [h]
      · have : (m == k) = false := by simpa using h
        simp [h, this]
    · rw [if_neg hk, List.lookup_cons, List.lookup_cons, lookup_put n m v d]
      by_cases h : m = k
      · subst h; simp [hk]
      · have : (m == k) = false := by simpa using h
        rw [this]
theorem scan_mem : ∀ (l : List (Op × PStr)) (s : List PStr × List PStr) (n : PStr), (n ∈ (l.foldl scan s).1 ↔ n ∈ s.1 ∨ (Op.attr, n) ∈ l) ∧ (n ∈ (l.foldl scan s).2 ↔ n ∈ s.2 ∨ (Op.glob, n) ∈ l)
  | [], s, n => by simp
  | (o, m) :: l, s, n => by
    have ih := scan_mem l (scan s (o, m)) n
    rw [List.foldl_cons]
    cases o <;> simp only [scan, mem_addSet] at ih ⊢ <;> simp [ih, or_assoc]
theorem resolve_all (g b : List (PStr × U)) : ∀ (l : List PStr) (r : CVars U), (l.foldl (resolve g b) r).nonlocals = r.nonlocals ∧ ∀ n,
    ((l.foldl (resolve g b) r).globals.lookup n = if n ∈ l ∧ (g.lookup n).isSome then g.lookup n else r.globals.lookup n) ∧
    ((l.foldl (resolve g b) r).builtins.lookup n = if n ∈ l ∧ g.lookup n = none ∧ (b.lookup n).isSome then b.lookup n else r.builtins.lookup n) ∧
    (n ∈ (l.foldl (resolve g b) r).unbound ↔ n ∈ r.unbound ∨ n ∈ l ∧ g.lookup n = none ∧ b.lookup n = none)
  | [], r => by simp
  | m :: l, r => by
    rw [List.foldl_cons]
    obtain ⟨h0, ih⟩ := resolve_all g b l (resolve g b r m)
    have hk : (resolve g b r m).nonlocals = r.nonlocals := by
      unfold resolve
      cases g.lookup m with
      | some _ => rfl
      | none => cases b.lookup m <;> rfl
    refine ⟨h0.trans hk, fun n => ?_⟩
    obtain ⟨h1, h2, h3⟩ := ih n
    rw [h1, h2, h3]
    by_cases hn : n = m
    · subst hn
      cases hg : g.lookup n with
      | some v => by_cases hl : n ∈ l <;> simp [resolve, hg, lookup_put, hl]
      | none => cases hb : b.lookup n with
        | some v => by_cases hl : n ∈ l <;> simp [resolve, hg, hb, lookup_put, hl]
        | none => by_cases hl : n ∈ l <;> simp [resolve, hg, hb, mem_addSet, hl]
    · have hm : n ∈ m :: l ↔ n ∈ l := by simp [hn]
      simp only [hm]
      unfold resolve
      cases hg : g.lookup m with
      | some v => simp [lookup_put, hn]
      | none => cases hb : b.lookup m with
        | some v => simp [lookup_put, hn]
        | none => simp [mem_addSet, hn]
theorem cells_ok : ∀ (l : List (PStr × Option U)) (acc : List (PStr × U)), (l.map (·.1)).Nodup → (∀ n ∈ l.map (·.1), n ∉ acc.map (·.1)) →
    cells l acc = if ∃ x ∈ l, x.2 = none then .error (.py "ValueError" (cs "Cell is empty")) else .ok (acc ++ l.filterMap fun x => x.2.map fun v => (x.1, v))
  | [], acc, _, _ => by simp [cells]
  | (n, none) :: l, acc, _, _ => by simp [cells]
  | (n, some v) :: l, acc, h, h' => by
    simp only [List.map_cons, List.nodup_cons] at h
    unfold cells
    rw [put_new (h' n (by simp)), cells_ok l _ h.2 fun m hm => by
      rw [List.map_append, List.mem_append]
      exact fun h2 => h2.elim (h' m (List.mem_cons_of_mem _ hm)) fun h2 => h.1 (by simp at h2; rw [← h2]; exact hm)]
    have e : (∃ x ∈ (n, some v) :: l, x.2 = none) ↔ ∃ x ∈ l, x.2 = none := by simp
    by_cases h : ∃ x ∈ l, x.2 = none
    · rw [if_pos h, if_pos (e.2 h)]
    · rw [if_neg h, if_neg (fun h2 => h (e.1 h2))]; simp
theorem zip_nodup {A : Type} : ∀ (l : List PStr) (c : List A), l.Nodup → ((l.zip c).map (·.1)).Nodup
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | n :: l, a :: c, h => by
    have h := List.nodup_cons.1 h
    rw [List.zip_cons_cons, List.map_cons, List.nodup_cons]
    exact ⟨fun hm => h.1 (by obtain ⟨x, hx, e⟩ := List.mem_map.1 hm; have e : x.1 = n := e; rw [← e]; exact (List.of_mem_zip (show (x.1, x.2) ∈ _ from hx)).1), zip_nodup l c h.2⟩
/-- The names in `co_freevars` are different, as in every code object. -/
theorem closure_is (std : List (PStr × U)) (ns : U → List (PStr × U)) (f : Clo U) (hf : f.freevars.Nodup) : ClosureIs std ns f (closureOf std ns f) := by
  unfold ClosureIs closureOf
  dsimp only
  have hc : (match f.closure with | none => .ok [] | some c => cells (f.freevars.zip c) [] : Except (Exc U) (List (PStr × U))) =
      if ∃ x ∈ pairs f, x.2 = none then .error (.py "ValueError" (cs "Cell is empty")) else .ok (held (pairs f)) := by
    unfold pairs held
    cases f.closure with
    | none => simp
    | some c => dsimp only; rw [cells_ok _ _ (zip_nodup _ c hf) (by simp), List.nil_append]
  rw [hc]
  split
  · rfl
  · refine ⟨_, rfl, ?_⟩
    generalize (match f.globals.lookup (cs "__builtins__") with | some x => ns x | none => std) = b
    have r := resolve_all f.globals b (f.code.foldl scan ([], [])).2 { nonlocals := held (pairs f), unbound := (f.code.foldl scan ([], [])).1 }
    refine ⟨r.1, fun n => ?_, fun n => ?_, fun n => ?_⟩
    all_goals
      have s := scan_mem f.code ([], []) n
      simp only [List.not_mem_nil, false_or] at s
      obtain ⟨h1, h2, h3⟩ := r.2 n
    · simp only [h1, s.2]; by_cases h : (Op.glob, n) ∈ f.code <;> cases f.globals.lookup n <;> simp [h]
    · simp only [h2, s.2]; by_cases h : (Op.glob, n) ∈ f.code <;> cases f.globals.lookup n <;> cases b.lookup n <;> simp [h]
    · rw [h3, s.1, s.2]
end
/-- `getclosurevars`; the answer to `clo` is what the function has. -/
def getclosurevars {ω U : Type} [DecidableEq U] (W : I ω U) (std : List (PStr × U)) (ns : U → List (PStr × U)) (clo : U → M ω U (Clo U)) (o : U) : M ω U (CVars U) := do
  let o ← (do if ← isA W .method o then W.get o "__func__" else pure o : M ω U U)
  if ← not_ (isA W .function o) then err "TypeError" ((← W.repr o) ++ cs " is not a Python function")
  else
    let f ← clo o
    fun s => (closureOf std ns f, s)
/-- A method is its function; what is no function then is a TypeError. -/
def ClosurevarsIs {ω U β : Type} [DecidableEq U] (W : I ω U) (std : List (PStr × U)) (ns : U → List (PStr × U)) (clo : U → M ω U (Clo U)) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : CVars U → ω → Prop) : Prop :=
  let f (o : U) (s : ω) : Prop := Inst W R o .function (fun b s => if b then Then (clo o s) R fun f s => match closureOf std ns f with | .ok c => k c s | .error e => R = (.error e, s) else Then (W.repr o s) R fun r s => R = (.error (.py "TypeError" (r ++ cs " is not a Python function")), s)) s
  Inst W R o .method (fun b s => if b then Then (W.get o "__func__" s) R f else f o s) s
theorem closurevarsE {ω U : Type} [DecidableEq U] (W : I ω U) (std : List (PStr × U)) (ns : U → List (PStr × U)) (clo : U → M ω U (Clo U)) : Only (ClosurevarsIs W std ns clo) (getclosurevars W std ns clo) := only fun o s R k => by
  unfold ClosurevarsIs getclosurevars Inst isA
  have tail : ∀ o s, Then ((do if ← not_ (W.isinst o .function) then err "TypeError" ((← W.repr o) ++ cs " is not a Python function") else let f ← clo o; fun s => (closureOf std ns f, s) : M ω U (CVars U)) s) R k ↔
      Then (W.isinst o .function s) R fun b s => if b then Then (clo o s) R fun f s => match closureOf std ns f with | .ok c => k c s | .error e => R = (.error e, s) else Then (W.repr o s) R fun r s => R = (.error (.py "TypeError" (r ++ cs " is not a Python function")), s) := fun o s => by
    rw [then_bind, not_iff']; refine then_congr fun b s => ?_
    cases b
    · simp [then_bind, then_err]
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
      refine (then_bind (clo o) (fun f s => ((closureOf std ns f, s) : Out (Exc U) ω (CVars U))) s R k).trans (then_congr fun f s => ?_)
      cases closureOf std ns f with
      | ok c => exact then_ok ..
      | error e => exact then_error ..
  dsimp only
  rw [then_bind, then_bind]; refine then_congr fun b s => ?_
  rw [then_ite, then_pure]
  cases b
  · simp only [Bool.false_eq_true, if_false]; exact (tail o s).symm
  · simp only [if_true]; exact then_congr fun o s => (tail o s).symm

/-! ### Rows -/

/-- What a caller sees of a result, for the name `n`. -/
def view {U : Type} (n : PStr) : Except (Exc U) (CVars U) → Except (Exc U) (List (PStr × U) × Option U × Option U × Bool)
  | .ok c => .ok (c.nonlocals, c.globals.lookup n, c.builtins.lookup n, decide (n ∈ c.unbound))
  | .error e => .error e
theorem closure_unique {U : Type} (std : List (PStr × U)) (ns : U → List (PStr × U)) (f : Clo U) (r r' : Except (Exc U) (CVars U)) (h : ClosureIs std ns f r) (h' : ClosureIs std ns f r') (n : PStr) : view n r = view n r' := by
  unfold ClosureIs at h h'
  dsimp only at h h'
  split at h
  · rw [if_pos ‹_›] at h'; rw [h, h']
  · rw [if_neg ‹_›] at h'
    obtain ⟨c, rfl, h1, h2, h3, h4⟩ := h
    obtain ⟨c', rfl, h1', h2', h3', h4'⟩ := h'
    have h2 := (h2 n).trans (h2' n).symm
    have h3 := (h3 n).trans (h3' n).symm
    have h4 := (h4 n).trans (h4' n).symm
    unfold view; dsimp only; rw [h1, h1', h2, h3]; simp only [h4]
abbrev CF := List (PStr × Nat) → (Nat → List (PStr × Nat)) → Clo Nat → Except (Exc Nat) (CVars Nat)
def IsClosure (f : CF) : Prop := ∀ std ns g, g.freevars.Nodup → ClosureIs std ns g (f std ns g)
/-- The free variable `v` with the value 1; `g` in the globals, `g` and `b` in the builtins, `u` nowhere; `a` is the name of an attribute, and `s` that of a local variable. The value 9 in the globals is another module of builtins, with `u`. -/
def clo1 : Clo Nat := ⟨[cs "v"], some [some 1], [(.glob, cs "g"), (.other, cs "s"), (.glob, cs "b"), (.attr, cs "a"), (.glob, cs "u"), (.glob, cs "g")], [(cs "g", 2)]⟩
def std1 : List (PStr × Nat) := [(cs "g", 3), (cs "b", 4), (cs "s", 5)]
def ns1 : Nat → List (PStr × Nat) := fun _ => [(cs "u", 6)]
theorem notClosure {f : CF} (g : Clo Nat) (n : PStr) (hg : g.freevars.Nodup) (h : view n (f std1 ns1 g) ≠ view n (closureOf std1 ns1 g)) : ¬ IsClosure f := fun h' => h (closure_unique _ _ _ _ _ (h' std1 ns1 g hg) (closure_is std1 ns1 g hg) n)
/-- Wrong: the builtins go before the globals; a name that is nowhere is left out; names of attributes are left out; every name of the code counts; `__builtins__` of the globals does not matter; an empty cell is passed over. -/
theorem closureWrong : ¬ IsClosure (fun std ns f => closureOf std ns { f with globals := std }) ∧ ¬ IsClosure (fun std ns f => (closureOf std ns f).map fun c => { c with unbound := c.unbound.filter fun n => (Op.attr, n) ∈ f.code }) ∧
    ¬ IsClosure (fun std ns f => closureOf std ns { f with code := f.code.filter (·.1 ≠ .attr) }) ∧ ¬ IsClosure (fun std ns f => closureOf std ns { f with code := f.code.map fun x => (.glob, x.2) }) ∧ ¬ IsClosure (fun std _ f => closureOf std (fun _ => std) f) ∧
    ¬ IsClosure (fun std ns f => closureOf std ns { f with closure := f.closure.map (·.filter (·.isSome)) }) :=
  ⟨notClosure clo1 (cs "g") (by decide +kernel) (by decide +kernel), notClosure clo1 (cs "u") (by decide +kernel) (by decide +kernel), notClosure clo1 (cs "a") (by decide +kernel) (by decide +kernel), notClosure clo1 (cs "s") (by decide +kernel) (by decide +kernel),
    notClosure { clo1 with globals := [(cs "__builtins__", 9)] } (cs "u") (by decide +kernel) (by decide +kernel), notClosure { clo1 with closure := some [none] } (cs "g") (by decide +kernel) (by decide +kernel)⟩
/-- Wrong `getclosurevars`: a method is refused; every object is taken; the error does not say which object. -/
theorem closurevarsWrong : let S := fun (o : Nat) (s : Sm) (R : Out (Exc Nat) Sm (CVars Nat)) k => ClosurevarsIs V std1 ns1 (fun o => op 80 [o] clo1) o s R k
    ¬ Only S (getclosurevars { V with isinst := fun o c => op 10 [o, c.num] (o = c.num ∧ c ≠ .method) } std1 ns1 fun o => op 80 [o] clo1) ∧ ¬ Only S (getclosurevars { V with isinst := fun o c => op 10 [o, c.num] (o = c.num ∨ c = .function) } std1 ns1 fun o => op 80 [o] clo1) ∧
    ¬ Only S (getclosurevars { V with repr := fun o => op 14 [o] [] } std1 ns1 fun o => op 80 [o] clo1) :=
  ⟨notOnly (closurevarsE V std1 ns1 _) 12 s0 (by decide +kernel), notOnly (closurevarsE V std1 ns1 _) 10 s0 (by decide +kernel), notOnly (closurevarsE V std1 ns1 _) 10 s0 (by decide +kernel)⟩
def ClosureRow : Prop := (∀ (U : Type) (std : List (PStr × U)) (ns : U → List (PStr × U)) (f : Clo U), (f.freevars.Nodup → ClosureIs std ns f (closureOf std ns f)) ∧ ∀ r r', ClosureIs std ns f r → ClosureIs std ns f r' → ∀ n, view n r = view n r') ∧
  (∀ (ω U : Type) (_ : DecidableEq U) (W : I ω U) (std : List (PStr × U)) (ns : U → List (PStr × U)) (clo : U → M ω U (Clo U)), Only (ClosurevarsIs W std ns clo) (getclosurevars W std ns clo)) ∧ (type_of% closureWrong) ∧ (type_of% closurevarsWrong)
theorem closureRow_proven : ClosureRow := ⟨fun _ std ns f => ⟨closure_is std ns f, closure_unique std ns f⟩, fun _ _ _ W std ns clo => closurevarsE W std ns clo, closureWrong, closurevarsWrong⟩
/-- 20 is a builtin with a text, 21 one without. -/
def Q2 : Q Sm Nat := { Qv with get := fun o n => look 11 [o, nameNum n] (if o = 20 ∧ n = "__text_signature__" then some 450 else none) }
/-- Wrong `_signature_from_builtin`: any object with a text passes; without a text the text None is read; the truth is asked once more; no signature is None. -/
theorem fromBuiltinWrong : ¬ Only (FromBuiltinIs Q2) (fun o => do let _ ← sigIsBuiltin Q2.toI o; Q2.fromStr o (← getD Q2.toI o "__text_signature__" 0)) ∧ ¬ Only (FromBuiltinIs Q2) (fromBuiltin { Q2 with truth := fun o => op 13 [o] true }) ∧
    ¬ Only (FromBuiltinIs Q2) (fun o => do let r ← fromBuiltin Q2 o; let _ ← Q2.truth 0; pure r) ∧ ¬ Only (FromBuiltinIs Q2) (fun o => tryX (fromBuiltin Q2 o) fun _ => some (pure 0)) :=
  ⟨notOnly (fromBuiltinE Q2) 72 s0 (by decide +kernel), notOnly (fromBuiltinE Q2) 21 s0 (by decide +kernel), notOnly (fromBuiltinE Q2) 20 s0 (by decide +kernel), notOnly (fromBuiltinE Q2) 21 s0 (by decide +kernel)⟩
def FromBuiltinRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : Q ω U), Only (FromBuiltinIs W) (fromBuiltin W)) ∧ (type_of% fromBuiltinWrong)
theorem fromBuiltinRow_proven : FromBuiltinRow := ⟨fun _ _ _ W => fromBuiltinE W, fromBuiltinWrong⟩
end PyLean.CoreLibs.InspectMod
