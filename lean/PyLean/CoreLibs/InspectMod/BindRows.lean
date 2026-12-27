import PyLean.CoreLibs.InspectMod.SigRows
import PyLean.CoreLibs.InspectMod.Kwargs

/-! `Signature._bind`, `bind`, `bind_partial` and the methods of `BoundArguments`: the exact outcome, with every text, for every signature. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U σ β G : Type}

theorem filterMap_congr' {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x (List.mem_cons_self ..), filterMap_congr' fun y hy => h y (List.mem_cons_of_mem _ hy)]
theorem front_kind (p : Param U) : (decide (plain p) || decide (p.kind = .varPos)) = decide (p.kind ≠ .varKw ∧ p.kind ≠ .kwOnly) := by
  rw [← Bool.decide_or]; refine decide_eq_decide.2 ?_
  unfold plain; cases p.kind <;> simp

/-! ### `_bind` -/

def isVar (p : Param U) : Bool := p.kind = .varPos ∨ p.kind = .varKw
/-- Neither the keywords nor a default give it a value. -/
def lacks (kw : List (PStr × U)) (p : Param U) : Bool := !isVar p && !has p.name kw && p.dflt.isNone
/-- An omitted positional-only parameter whose name is a keyword, and that has a default. -/
def shadow (kw : List (PStr × U)) (p : Param U) : Bool := decide (p.kind = .posOnly) && has p.name kw && p.dflt.isSome
/-- The keywords for the parameters `left`, which got no positional argument; `ar` are the values of those before; `po` the positional-only parameters that were passed over. A parameter that lacks a value
is an error. Each other plain one, also a positional-only one, takes the keyword of its name. The keywords that stay over go to `**kwargs`; without that they are an error. -/
def named (part : Bool) (kw : List (PStr × U)) (left : List (Param U)) (ar : Args U) (po : List PStr) : Except PStr (Args U) :=
  match if part then none else left.find? (lacks kw) with
  | some p => .error (cs "missing a required argument: " ++ repr p.name)
  | none =>
    let plain := left.filter fun p => !isVar p
    let ar := ar ++ plain.filterMap fun p => (kw.lookup p.name).map fun v => (p.name, .one v)
    match kw.filter fun x => x.1 ∉ plain.map (·.name) with
    | [] => .ok ar
    | (n, v) :: over => match (left.filter fun p => p.kind = .varKw).getLast? with
      | some k => .ok (put k.name (.dict ((n, v) :: over)) ar)
      | none =>
        if po ≠ [] then .error (cs "got some positional-only arguments passed as keyword arguments: " ++ repr (join (cs ", ") po))
        else .error (cs "got an unexpected keyword argument " ++ repr n)
/-- The parameters in front that take a positional argument, one each. The first of them that a keyword may name, and does, is an error. Then come the arguments left over, which need a `*args` at this place;
or, if there are none, the parameters left over: those of `shadow` are passed over, and the next one is an error if it lacks a value, or is positional-only and named by a keyword. -/
def bindSpec (part : Bool) (ps : List (Param U)) (args : List U) (kw : List (PStr × U)) : Except PStr (Args U) :=
  let front := ps.takeWhile fun p => decide (plain p)
  let pos := front.zip args
  match pos.find? fun x => decide (x.1.kind = .posKw) && has x.1.name kw with
  | some x => .error (cs "multiple values for argument " ++ repr x.1.name)
  | none =>
    let ar : Args U := pos.map fun x => (x.1.name, .one x.2)
    if front.length < args.length then match ps.drop front.length with
      | [] => .error tooMany
      | p :: ps => if p.kind = .varPos then named part kw ps (ar ++ [(p.name, .tup (args.drop front.length))]) [] else .error tooMany
    else
      let left := (ps.drop args.length).dropWhile (shadow kw)
      let po := ((ps.drop args.length).takeWhile (shadow kw)).map (·.name)
      match left with
      | [] => named part kw [] ar po
      | p :: _ =>
        if p.kind = .posOnly ∧ has p.name kw then .error (cs "missing a required positional-only argument: " ++ repr p.name)
        else if part = false ∧ lacks kw p then .error (cs "missing a required" ++ (if p.kind = .kwOnly then cs " keyword-only" else []) ++ cs " argument: " ++ repr p.name)
        else named part kw left ar po

theorem phase2_eq (part : Bool) : ∀ (ps : List (Param U)) (kw : List (PStr × U)) (ar : Args U) (k : Option PStr), (ps.map (·.name)).Nodup → (∀ n ∈ ps.map (·.name), n ∉ ar.map (·.1)) →
    phase2 part ps kw ar k = match if part then none else ps.find? (lacks kw) with
      | some p => .error (cs "missing a required argument: " ++ repr p.name)
      | none => .ok (kw.filter (fun x => x.1 ∉ (ps.filter fun p => !isVar p).map (·.name)), ar ++ (ps.filter fun p => !isVar p).filterMap (fun p => (kw.lookup p.name).map fun v => (p.name, .one v)),
          (((ps.filter fun p => p.kind = .varKw).getLast?).map (·.name)).or k)
  | [], kw, ar, k, _, _ => by
    unfold phase2; cases part <;> simp <;> exact (List.filter_eq_self.2 (by simp)).symm
  | p :: ps, kw, ar, k, hn, hf => by
    have hn2 := List.nodup_cons.1 (by simpa using hn : (p.name :: ps.map (·.name)).Nodup)
    have hf' : ∀ n ∈ ps.map (·.name), n ∉ ar.map (·.1) := fun n h => hf n (List.mem_cons_of_mem _ h)
    have hp := hf p.name (List.mem_cons_self ..)
    unfold phase2
    by_cases h1 : p.kind = .varKw
    · have hv : isVar p = true := by simp [isVar, h1]
      have hl : lacks kw p = false := by simp [lacks, hv]
      rw [if_pos h1, phase2_eq part ps kw ar (some p.name) hn2.2 hf']
      simp only [List.find?_cons, hl, List.filter_cons, hv, h1]
      simp only [Bool.not_true, Bool.false_eq_true, if_false, decide_true, if_true]
      have : ((p :: ps.filter fun p => decide (p.kind = .varKw)).getLast?).map (·.name) = (((ps.filter fun p => decide (p.kind = .varKw)).getLast?).map (·.name)).or (some p.name) := by
        rw [List.getLast?_cons]; cases (ps.filter fun p => decide (p.kind = .varKw)).getLast? <;> rfl
      rw [this]
      cases (if part = true then none else ps.find? (lacks kw)) with
      | some q => rfl
      | none => simp [Option.or_assoc]
    · rw [if_neg h1]
      by_cases h2 : p.kind = .varPos
      · have hv : isVar p = true := by simp [isVar, h2]
        have hl : lacks kw p = false := by simp [lacks, hv]
        rw [if_pos h2, phase2_eq part ps kw ar k hn2.2 hf']
        simp only [List.find?_cons, hl, List.filter_cons, hv, h1]
        simp only [Bool.not_true, Bool.false_eq_true, if_false, decide_false]
      · have hv : isVar p = false := by simp [isVar, h1, h2]
        rw [if_neg h2]
        cases hk : kw.lookup p.name with
        | some v =>
          have hh : has p.name kw = true := by simp [has, hk]
          have hl : lacks kw p = false := by simp [lacks, hh]
          dsimp only
          rw [put_new hp, phase2_eq part ps (del p.name kw) (ar ++ [(p.name, Arg.one v)]) k hn2.2 (fun n h => by
            simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
            exact ⟨hf' n h, fun e => hn2.1 (e ▸ h)⟩)]
          have e : ∀ q ∈ ps, (del p.name kw).lookup q.name = kw.lookup q.name := fun q hq => lookup_del (show q.name ≠ p.name from fun e => hn2.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)) kw
          have e1 : ps.find? (lacks (del p.name kw)) = ps.find? (lacks kw) := by
            have : ∀ l : List (Param U), (∀ q ∈ l, q ∈ ps) → l.find? (lacks (del p.name kw)) = l.find? (lacks kw) := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons q l ih =>
                intro h
                have : lacks (del p.name kw) q = lacks kw q := by unfold lacks has; rw [e q (h q (List.mem_cons_self ..))]
                rw [List.find?_cons, List.find?_cons, this, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
            exact this ps fun _ h => h
          have e2 : (ps.filter fun p => !isVar p).filterMap (fun q => ((del p.name kw).lookup q.name).map fun v => (q.name, Arg.one v)) =
              (ps.filter fun p => !isVar p).filterMap (fun q => (kw.lookup q.name).map fun v => (q.name, Arg.one v)) :=
            filterMap_congr' fun q hq => by rw [e q (List.mem_filter.1 hq).1]
          have e3 : (del p.name kw).filter (fun x => x.1 ∉ (ps.filter fun p => !isVar p).map (·.name)) = kw.filter fun x => x.1 ∉ p.name :: (ps.filter fun p => !isVar p).map (·.name) := by
            unfold del; rw [List.filter_filter]; exact List.filter_congr fun x _ => by simp [Bool.and_comm]
          rw [e1, e2, e3]
          simp only [List.find?_cons, hl, List.filter_cons, hv, h1]
          simp only [Bool.not_false, Bool.false_eq_true, if_false, decide_false, if_true, List.map_cons, List.filterMap_cons, hk, Option.map_some]
          cases (if part = true then none else ps.find? (lacks kw)) with
          | some q => rfl
          | none => simp
        | none =>
          have hh : has p.name kw = false := by simp [has, hk]
          have hl : lacks kw p = p.dflt.isNone := by simp [lacks, hh, hv]
          have e3 : kw.filter (fun x => x.1 ∉ p.name :: (ps.filter fun p => !isVar p).map (·.name)) = kw.filter fun x => x.1 ∉ (ps.filter fun p => !isVar p).map (·.name) :=
            List.filter_congr fun x hx => by
              have : x.1 ≠ p.name := fun e => lookup_none.1 hk (List.mem_map.2 ⟨x, hx, e⟩)
              simp [this]
          dsimp only
          simp only [List.find?_cons, hl, List.filter_cons, hv, h1]
          simp only [Bool.not_false, Bool.false_eq_true, if_false, decide_false, if_true, List.map_cons, List.filterMap_cons, hk, Option.map_none]
          rw [e3]
          cases hd : p.dflt with
          | some d => rw [if_neg (by simp), phase2_eq part ps kw ar k hn2.2 hf']; simp
          | none =>
            cases part with
            | false => rw [if_pos ⟨rfl, rfl⟩]; simp
            | true => rw [if_neg (by simp), phase2_eq true ps kw ar k hn2.2 hf']; simp
theorem rest2_named (part : Bool) (ps : List (Param U)) (kw : List (PStr × U)) (ar : Args U) (po : List PStr) (hn : (ps.map (·.name)).Nodup) (hf : ∀ n ∈ ps.map (·.name), n ∉ ar.map (·.1)) :
    rest2 part ps kw ar po = named part kw ps ar po := by
  unfold rest2 named
  rw [phase2_eq part ps kw ar none hn hf]
  cases (if part = true then none else ps.find? (lacks kw)) with
  | some q => rfl
  | none =>
    dsimp only
    unfold finish
    cases (kw.filter fun x => x.1 ∉ (ps.filter fun p => !isVar p).map (·.name)) with
    | nil => rfl
    | cons x l =>
      obtain ⟨n, v⟩ := x
      dsimp only
      cases (ps.filter fun p => decide (p.kind = .varKw)).getLast? <;> rfl
/-- The parameters that are left when no positional argument is. -/
def openSpec (part : Bool) (ps : List (Param U)) (kw : List (PStr × U)) (ar : Args U) (po : List PStr) : Except PStr (Args U) :=
  match ps.dropWhile (shadow kw) with
  | [] => named part kw [] ar (po ++ (ps.takeWhile (shadow kw)).map (·.name))
  | p :: l =>
    if p.kind = .posOnly ∧ has p.name kw then .error (cs "missing a required positional-only argument: " ++ repr p.name)
    else if part = false ∧ lacks kw p then .error (cs "missing a required" ++ (if p.kind = .kwOnly then cs " keyword-only" else []) ++ cs " argument: " ++ repr p.name)
    else named part kw (p :: l) ar (po ++ (ps.takeWhile (shadow kw)).map (·.name))
theorem rest1_open (part : Bool) (kw : List (PStr × U)) (ar : Args U) : ∀ (ps : List (Param U)) (po : List PStr), (ps.map (·.name)).Nodup → (∀ n ∈ ps.map (·.name), n ∉ ar.map (·.1)) →
    rest1 part ps [] kw ar po = openSpec part ps kw ar po
  | [], po, _, _ => by
    unfold rest1 phase1 openSpec; simpa using rest2_named part [] kw ar po (by simp) (by simp)
  | p :: ps, po, hn, hf => by
    have hn2 := List.nodup_cons.1 (by simpa using hn : (p.name :: ps.map (·.name)).Nodup)
    have hf' : ∀ n ∈ ps.map (·.name), n ∉ ar.map (·.1) := fun n h => hf n (List.mem_cons_of_mem _ h)
    by_cases hs : shadow kw p = true
    · have ih := rest1_open part kw ar ps (po ++ [p.name]) hn2.2 hf'
      have e : openSpec part (p :: ps) kw ar po = openSpec part ps kw ar (po ++ [p.name]) := by unfold openSpec; simp [hs]
      rw [e, ← ih]
      simp only [shadow, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨h1, h2⟩, h3⟩ := hs
      have h3' : p.dflt ≠ none := by intro e; rw [e] at h3; simp at h3
      unfold rest1; conv => lhs; unfold phase1
      simp [h1, h2, h3']
    · have hs' : shadow kw p = false := by simpa using hs
      have hr := rest2_named part (p :: ps) kw ar po hn hf
      unfold openSpec
      rw [List.dropWhile_cons, List.takeWhile_cons, hs']
      simp only [Bool.false_eq_true, if_false, List.map_nil, List.append_nil]
      unfold rest1 phase1
      by_cases h1 : p.kind = .varPos
      · have hl : lacks kw p = false := by simp [lacks, isVar, h1]
        rw [if_pos h1, if_neg (by simp [h1]), if_neg (by simp [hl]), ← hr]
        dsimp only; unfold rest2; conv => rhs; unfold phase2
        simp [h1]
      · rw [if_neg h1]
        by_cases h2 : has p.name kw = true
        · have hl : lacks kw p = false := by simp [lacks, h2]
          rw [if_pos h2]
          by_cases h3 : p.kind = .posOnly
          · have hd : p.dflt = none := by
              simp only [shadow, h3, h2, decide_true, Bool.true_and] at hs'; simpa using hs'
            rw [if_pos h3, if_pos hd, if_pos ⟨h3, h2⟩]
          · rw [if_neg h3, if_neg (fun h => h3 h.1), if_neg (by simp [hl])]; exact hr
        · have h2' : has p.name kw = false := by simpa using h2
          have n2 : ¬ (p.kind = .posOnly ∧ has p.name kw = true) := fun h => h2 h.2
          rw [if_neg h2, if_neg n2]
          by_cases h3 : p.kind = .varKw ∨ p.dflt ≠ none
          · have hl : lacks kw p = false := by
              rcases h3 with h | h
              · simp [lacks, isVar, h]
              · cases hd : p.dflt with
                | none => exact absurd hd h
                | some => simp [lacks, hd]
            rw [if_pos h3, if_neg (by simp [hl])]; exact hr
          · rw [if_neg h3]
            have hl : lacks kw p = true := by
              simp only [not_or, ne_eq, Decidable.not_not] at h3; simp [lacks, isVar, h1, h2', h3]
            cases part with
            | true => rw [if_pos rfl, if_neg (by simp)]; exact hr
            | false =>
              have : false = false ∧ lacks kw p = true := ⟨rfl, hl⟩
              rw [if_neg (by simp), if_pos this]
theorem rest1_spec (part : Bool) (kw : List (PStr × U)) : ∀ (ps : List (Param U)) (args : List U) (ar : Args U), (ps.map (·.name)).Nodup → (∀ n ∈ ps.map (·.name), n ∉ ar.map (·.1)) →
    rest1 part ps args kw ar [] =
      match ((ps.takeWhile fun p => decide (plain p)).zip args).find? fun x => decide (x.1.kind = .posKw) && has x.1.name kw with
      | some x => .error (cs "multiple values for argument " ++ repr x.1.name)
      | none =>
        let ar := ar ++ ((ps.takeWhile fun p => decide (plain p)).zip args).map fun x => (x.1.name, .one x.2)
        if (ps.takeWhile fun p => decide (plain p)).length < args.length then match ps.drop (ps.takeWhile fun p => decide (plain p)).length with
          | [] => .error tooMany
          | p :: l => if p.kind = .varPos then named part kw l (ar ++ [(p.name, .tup (args.drop (ps.takeWhile fun p => decide (plain p)).length))]) [] else .error tooMany
        else openSpec part (ps.drop args.length) kw ar []
  | ps, [], ar, hn, hf => by
    rw [rest1_open part kw ar ps [] hn hf]; simp
  | [], a :: as, ar, _, _ => by unfold rest1 phase1; simp
  | p :: ps, a :: as, ar, hn, hf => by
    have hn2 := List.nodup_cons.1 (by simpa using hn : (p.name :: ps.map (·.name)).Nodup)
    have hf' : ∀ n ∈ ps.map (·.name), n ∉ ar.map (·.1) := fun n h => hf n (List.mem_cons_of_mem _ h)
    have hp := hf p.name (List.mem_cons_self ..)
    have hf2 : ∀ x : Arg U, ∀ n ∈ ps.map (·.name), n ∉ (ar ++ [(p.name, x)]).map (·.1) := fun x n h => by
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
      exact ⟨hf' n h, fun e => hn2.1 (e ▸ h)⟩
    by_cases hpl : plain p
    · have h1 : ¬ (p.kind = .varKw ∨ p.kind = .kwOnly) := by rcases hpl with h | h <;> simp [h]
      have h2 : p.kind ≠ .varPos := by rcases hpl with h | h <;> simp [h]
      rw [List.takeWhile_cons, if_pos (by simpa using hpl)]
      simp only [List.zip_cons_cons, List.find?_cons]
      have e1 : phase1 part kw (p :: ps) (a :: as) ar [] = if has p.name kw ∧ p.kind ≠ .posOnly then .error (cs "multiple values for argument " ++ repr p.name) else phase1 part kw ps as (put p.name (.one a) ar) [] := by
        conv => lhs; unfold phase1
        rw [if_neg h1, if_neg h2]
      unfold rest1; rw [e1]
      by_cases h3 : p.kind = .posKw ∧ has p.name kw = true
      · rw [if_pos ⟨h3.2, by simp [h3.1]⟩]; simp [h3.1, h3.2]
      · have h3' : (decide (p.kind = .posKw) && has p.name kw) = false := by simpa using h3
        have h4 : ¬ (has p.name kw = true ∧ p.kind ≠ .posOnly) := fun h => h3 ⟨hpl.resolve_left h.2, h.1⟩
        rw [if_neg h4, h3', put_new hp]
        have ih := rest1_spec part kw ps as (ar ++ [(p.name, .one a)]) hn2.2 (hf2 _)
        unfold rest1 at ih
        rw [ih]
        simp
    · have hpl' : decide (plain p) = false := by simpa using hpl
      rw [List.takeWhile_cons, hpl']
      simp only [Bool.false_eq_true, if_false, List.zip_nil_left, List.find?_nil, List.map_nil, List.append_nil, List.length_nil, List.length_cons, Nat.zero_lt_succ, if_true, List.drop_zero]
      unfold rest1 phase1
      by_cases h2 : p.kind = .varPos
      · rw [if_neg (by simp [h2]), if_pos h2, if_pos h2, put_new hp]
        exact rest2_named part ps kw _ [] hn2.2 (hf2 _)
      · have h1 : p.kind = .varKw ∨ p.kind = .kwOnly := by unfold plain at hpl; cases hk : p.kind <;> simp [hk] at hpl h2 ⊢
        rw [if_pos h1, if_neg h2]
/-- The names of a signature are different, as they are the keys of a mapping. -/
theorem bind_spec (part : Bool) (ps : List (Param U)) (args : List U) (kw : List (PStr × U)) (hn : (ps.map (·.name)).Nodup) : bind part ps args kw = bindSpec part ps args kw := by
  have := rest1_spec part kw ps args [] hn (by simp)
  have e : bind part ps args kw = rest1 part ps args kw [] [] := by
    unfold bind rest1 rest2
    cases phase1 part kw ps args [] [] <;> rfl
  rw [e, this]
  unfold bindSpec
  dsimp only
  simp only [List.nil_append]
  cases (((ps.takeWhile fun p => decide (plain p)).zip args).find? fun x => decide (x.1.kind = .posKw) && has x.1.name kw) with
  | some x => rfl
  | none =>
    dsimp only
    split
    · cases ps.drop (ps.takeWhile fun p => decide (plain p)).length <;> rfl
    · unfold openSpec
      cases (ps.drop args.length).dropWhile (shadow kw) <;> simp

/-! ### `args` and `kwargs` -/

/-- A positional parameter that has a value, of those in front. -/
def inFront (ar : Args U) (p : Param U) : Bool := (decide (plain p) || decide (p.kind = .varPos)) && has p.name ar
def spread : Option (Arg U) → List U | some (.one u) => [u] | some (.tup l) => l | _ => []
def addKw (kw : List (PStr × Arg U)) (n : PStr) : Option (Arg U) → List (PStr × Arg U) | none => kw | some (.dict d) => d.foldl (fun kw x => put x.1 (.one x.2) kw) kw | some a => put n a kw
/-- `args`: the values of the parameters in front, up to the first positional one without a value; the tuple of `*args` item by item. -/
def ArgsIs (i : Args U × List (Param U)) (r : List U) : Prop := r = (i.2.takeWhile (inFront i.1)).flatMap fun p => spread (i.1.lookup p.name)
/-- `kwargs`: the values of all others, by name, in order, the tuple of `*args` too; the dict of `**kwargs` item by item. -/
def KwargsIs (i : Args U × List (Param U)) (r : List (PStr × Arg U)) : Prop := r = (i.2.dropWhile (inFront i.1)).foldl (fun kw p => addKw kw p.name (i.1.lookup p.name)) []
theorem args_eq (ar : Args U) : ∀ ps : List (Param U), argsOf ar ps = (ps.takeWhile (inFront ar)).flatMap fun p => spread (ar.lookup p.name)
  | [] => rfl
  | p :: ps => by
    unfold argsOf
    have ih := args_eq ar ps
    by_cases h : p.kind = .varKw ∨ p.kind = .kwOnly
    · have : inFront ar p = false := by unfold inFront; rw [front_kind]; rcases h with h | h <;> simp [h]
      rw [if_pos h, List.takeWhile_cons, this]; rfl
    · rw [if_neg h, List.takeWhile_cons]
      have hk : (decide (plain p) || decide (p.kind = .varPos)) = true := by rw [front_kind]; simpa using h
      cases hl : ar.lookup p.name with
      | none => have : inFront ar p = false := by simp [inFront, has, hl]
                rw [this]; rfl
      | some a =>
        have : inFront ar p = true := by simp only [inFront, has, hl, hk]; rfl
        rw [this]; cases a <;> simp [spread, hl, ih]
theorem kwargs_started (ar : Args U) : ∀ (ps : List (Param U)) (kw : List (PStr × Arg U)), kwargsAll ar ps true kw = ps.foldl (fun kw p => addKw kw p.name (ar.lookup p.name)) kw
  | [], _ => rfl
  | p :: ps, kw => by
    unfold kwargsAll; rw [if_neg (by simp), List.foldl_cons]
    cases hl : ar.lookup p.name with
    | none => simp [addKw, kwargs_started ar ps]
    | some a => cases a <;> simp [addKw, kwargs_started ar ps]
theorem kwargs_front (ar : Args U) : ∀ ps : List (Param U), kwargsAll ar ps false [] = (ps.dropWhile (inFront ar)).foldl (fun kw p => addKw kw p.name (ar.lookup p.name)) []
  | [] => rfl
  | p :: ps => by
    rw [List.dropWhile_cons]
    by_cases h : p.kind ≠ .varKw ∧ p.kind ≠ .kwOnly
    · have hk : (decide (plain p) || decide (p.kind = .varPos)) = true := by rw [front_kind]; simpa using h
      unfold kwargsAll; rw [if_pos ⟨rfl, h⟩]
      cases hh : has p.name ar with
      | true => have : inFront ar p = true := by simp only [inFront, hh, hk]; rfl
                rw [this]; exact kwargs_front ar ps
      | false =>
        have : inFront ar p = false := by simp [inFront, hh]
        rw [this]; simp only [Bool.not_false, Bool.false_eq_true, if_false]
        rw [kwargs_started, List.foldl_cons]
        have hl : ar.lookup p.name = none := by unfold has at hh; cases h : ar.lookup p.name <;> simp_all
        rw [hl]; rfl
    · have : inFront ar p = false := by unfold inFront; rw [front_kind, decide_eq_false h]; rfl
      rw [this]; simp only [Bool.false_eq_true, if_false]
      have : kwargsAll ar (p :: ps) false [] = kwargsAll ar (p :: ps) true [] := by
        unfold kwargsAll; rw [if_neg (fun h' => h h'.2), if_neg (by simp)]
      rw [this, kwargs_started]
theorem argsE : OnlyP (ArgsIs (U := U)) (fun i => argsOf i.1 i.2) := fun i r => by unfold ArgsIs; dsimp only; rw [args_eq]
theorem kwargsE : OnlyP (KwargsIs (U := U)) (fun i => kwargsAll i.1 i.2 false []) := fun i r => by unfold KwargsIs; dsimp only; rw [kwargs_front]

/-! ### `apply_defaults` -/

/-- The value of a parameter afterwards: what it has; else its default; else `()` for `*args` and `{}` for `**kwargs`; else none. -/
def after (ar : Args U) (p : Param U) : Option (Arg U) :=
  ((ar.lookup p.name).or (p.dflt.map .one)).or (if p.kind = .varPos then some (.tup []) else if p.kind = .varKw then some (.dict []) else none)
/-- The new arguments have a key for each parameter with such a value, in the order of the signature, and no others, and these values. -/
def DefaultsIs (ar : Args U) (ps : List (Param U)) (r : Args U) : Prop :=
  r.map (·.1) = (ps.filter fun p => (after ar p).isSome).map (·.name) ∧ ∀ p ∈ ps, r.lookup p.name = after ar p
theorem withDefaults_eq (ar : Args U) (ps : List (Param U)) : withDefaults ar ps = ps.filterMap fun p => (after ar p).map fun a => (p.name, a) := by
  unfold withDefaults
  refine filterMap_congr' fun p _ => ?_
  unfold after
  cases hl : ar.lookup p.name with
  | some a => simp
  | none => cases p.dflt with
    | some d => simp
    | none => cases hk : p.kind <;> simp
theorem lookups_unique {A : Type} : ∀ (r s : List (PStr × A)), r.map (·.1) = s.map (·.1) → (r.map (·.1)).Nodup → (∀ n ∈ r.map (·.1), r.lookup n = s.lookup n) → r = s
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | (n, a) :: r, (m, b) :: s, h, hn, hl => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have hn2 := List.nodup_cons.1 (by simpa using hn : (n :: r.map (·.1)).Nodup)
    have h1 := hl n (by simp)
    simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h1; subst h1
    rw [lookups_unique r s h hn2.2 fun m hm => by
      have := hl m (List.mem_cons_of_mem _ hm)
      have e : (m == n) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hn2.1 (e ▸ hm)
      simpa [List.lookup_cons, e] using this]
theorem fm_keys (ar : Args U) : ∀ ps : List (Param U), (ps.filterMap fun p => (after ar p).map fun a => (p.name, a)).map (·.1) = (ps.filter fun p => (after ar p).isSome).map (·.name)
  | [] => rfl
  | p :: ps => by
    have ih := fm_keys ar ps
    cases h : after ar p <;> simp [h] at ih ⊢ <;> exact ih
theorem fm_lookup (ar : Args U) : ∀ ps : List (Param U), (ps.map (·.name)).Nodup → ∀ p ∈ ps, (ps.filterMap fun p => (after ar p).map fun a => (p.name, a)).lookup p.name = after ar p
  | [], _, _, h => by simp at h
  | q :: ps, hn, p, hp => by
    have hn2 := List.nodup_cons.1 (by simpa using hn : (q.name :: ps.map (·.name)).Nodup)
    rcases List.mem_cons.1 hp with rfl | hp
    · cases h : after ar p with
      | some a => simp [h]
      | none =>
        rw [List.filterMap_cons, h]; dsimp only [Option.map_none]
        refine lookup_none.2 fun hm => hn2.1 ?_
        rw [fm_keys] at hm
        obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
        exact List.mem_map.2 ⟨x, (List.mem_filter.1 hx).1, e⟩
    · have ih := fm_lookup ar ps hn2.2 p hp
      have e : (p.name == q.name) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hn2.1 (e ▸ List.mem_map.2 ⟨p, hp, rfl⟩)
      cases h : after ar q <;> simp [h, List.lookup_cons, e] <;> simpa using ih
theorem defaults_iff (ar : Args U) (ps : List (Param U)) (hn : (ps.map (·.name)).Nodup) (r : Args U) : DefaultsIs ar ps r ↔ r = withDefaults ar ps := by
  rw [withDefaults_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine lookups_unique _ _ (h1.trans (fm_keys ar ps).symm) (h1 ▸ hn.sublist (List.filter_sublist.map _)) fun n h => ?_
    rw [h1] at h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    have hp := (List.mem_filter.1 hp).1
    rw [h2 p hp, fm_lookup ar ps hn p hp]
  · rintro rfl; exact ⟨fm_keys ar ps, fm_lookup ar ps hn⟩

/-! ### The object -/

variable (W : World ω U)
/-- `__init__`: both attributes, as they are given. -/
def BInitIs (i : G × Args U) (_ : BA U G) (_ : Out (Exc U) (BA U G) β) (k : Unit → BA U G → Prop) : Prop := k () ⟨some i.2, some i.1⟩
theorem bInitE : Only (BInitIs (U := U) (G := G)) bInit := only fun _ _ R k => (then_ok () _ R k).symm
theorem bSigE : Only (fun b => SlotIsC (σ := σ) (β := G) (U := U) "BoundArguments" "_signature" (BA.sig b)) bSig := only fun _ _ _ _ => slotC_iff ..
/-- `__getstate__`: the dict of both, the signature first; an attribute that is not set is an AttributeError. -/
def BGetIs (b : BA U G) (s : σ) (R : Out (Exc U) σ β) (k : G × Args U → σ → Prop) : Prop :=
  SlotIsC "BoundArguments" "_signature" b.sig s R fun g s => SlotIsC "BoundArguments" "arguments" b.args s R fun a s => k (g, a) s
theorem bGetE : Only (BGetIs (U := U) (G := G) (σ := σ)) bGetstate := only fun b s R k => by unfold BGetIs bGetstate; simp only [then_bind, then_pure, slotC_iff]
/-- `__setstate__`: the signature first; a key that is missing is a KeyError, and what was set before it stays. -/
def BSetIs (d : Option G × Option (Args U)) (s : BA U G) (R : Out (Exc U) (BA U G) β) (k : Unit → BA U G → Prop) : Prop :=
  (d.1 = none → R = (.error (.py "KeyError" (repr (cs "_signature"))), s)) ∧ ∀ g, d.1 = some g → (d.2 = none → R = (.error (.py "KeyError" (repr (cs "arguments"))), ⟨s.args, some g⟩)) ∧ ∀ a, d.2 = some a → k () ⟨some a, some g⟩
theorem bSetE : Only (BSetIs (U := U) (G := G)) bSetstate := only fun d s R k => by
  obtain ⟨g, a⟩ := d
  unfold BSetIs bSetstate
  cases g <;> cases a <;> simp [then_ok, then_error]

/-- Two dicts of one size: each value of the first with that of the second. -/
def ArgsEq (b : Args U) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Args U → ω → Prop
  | [], s => k true s
  | (n, v) :: l, s => (b.lookup n = none → k false s) ∧ ∀ w, b.lookup n = some w → Then (W.same v w s) R fun t s => if t then ArgsEq b R k l s else k false s
theorem argsEq_iff (b : Args U) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : ∀ (l : Args U) (s : ω), ArgsEq W b R k l s ↔ Then (argsEq W b l s) R k
  | [], s => by unfold ArgsEq argsEq; rw [then_pure]
  | (n, v) :: l, s => by
    unfold ArgsEq argsEq
    cases b.lookup n with
    | none => dsimp only; rw [then_pure]; simp
    | some w => simp only [then_bind, then_ite, then_pure, argsEq_iff b R k l]; simp
/-- `__eq__`: True for itself, NotImplemented for what is no BoundArguments; else the signatures, as `Signature.__eq__` compares them, and only if they are equal the arguments, as dicts. -/
def BEqIs [DecidableEq U] (i : (Sig U × Args U) × Other (Sig U × Args U)) (s : ω) (R : Out (Exc U) ω β) (k : Res U → ω → Prop) : Prop := match i.2 with
  | .self => k (.bool true) s
  | .foreign => k .notImpl s
  | .of t => SEqIs W (i.1.1, .of t.1) s R fun r s => if r = .bool true then
      if i.1.2.length = t.2.length then ArgsEq W t.2 R (fun b s => k (.bool b) s) i.1.2 s else k (.bool false) s
    else k (.bool false) s
theorem bEqE [DecidableEq U] : Only (BEqIs W) (bEq W) := only fun i s R k => by
  unfold BEqIs bEq
  cases i.2 with
  | self => dsimp only; rw [then_pure]
  | foreign => dsimp only; rw [then_pure]
  | of t =>
    dsimp only; rw [sEq_iff]; unfold sEq; dsimp only
    simp only [then_bind, then_pure, then_ite, argsEq_iff]
    refine then_congr fun b s => ?_
    cases b <;> simp
/-- `__repr__`: `name=value` for each argument, in order, in `<Class (...)>`. -/
def BReprIs (i : Args U × PStr) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : Prop := go i.1 (fun l s => k (cs "<" ++ i.2 ++ cs " (" ++ join (cs ", ") l ++ cs ")>") s) s
where
  go : Args U → (List PStr → ω → Prop) → ω → Prop
    | [], k, s => k [] s
    | (n, v) :: l, k, s => Then (W.reprArg v s) R fun t s => go l (fun r s => k ((n ++ cs "=" ++ t) :: r) s) s
theorem bRepr_go (R : Out (Exc U) ω β) : ∀ (l : Args U) (k : List PStr → ω → Prop) (s : ω), BReprIs.go W R l k s ↔ Then (reprItems W l s) R k
  | [], k, s => by unfold BReprIs.go reprItems; rw [then_pure]
  | (n, v) :: l, k, s => by unfold BReprIs.go reprItems; simp only [then_bind, then_pure, bRepr_go R l]
theorem bReprE : Only (BReprIs W) (bRepr W) := only fun i s R k => by unfold BReprIs bRepr; simp only [bRepr_go, then_bind, then_pure]
end
end PyLean.CoreLibs.InspectMod
