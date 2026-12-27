import PyLean.CoreLibs.InspectMod.Module

/-! Lib/inspect.py, CPython 3.15.2: the command line: `_get_details_for_cli`, :3370-3426, `_render_details_for_cli`, :3428-3456, `_main`, :3459-3507. -/

namespace PyLean.CoreLibs.InspectMod.Cmd

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.Cli.Argparse
set_option linter.unusedSimpArgs false

section
variable {ω U β : Type} [DecidableEq U] (W : G ω U)

/-- The text of a `__file__` or of a file name; `none` for None. -/
def fileText (u : U) : Option PStr := if u = W.none then none else some (W.text u)
/-- `s.partition(':')[2]`. -/
def afterColon (s : PStr) : PStr := (s.dropWhile (· ≠ 58)).drop 1
/-- `try: getsourcefile(target) except Exception: try: getsourcefile(module) except Exception: None`, :3382-3388. -/
def sourceOf (target m : U) : M ω U (Option PStr) :=
  tryX (getsourcefile W.toF target) fun e => if W.isException e then some (tryX (getsourcefile W.toF m) fun e => if W.isException e then some (pure none) else none) else none
/-- :3390-3399: what is reported as the target, and the source file. -/
def reported (m target : U) (nominal : PStr) (name : PStr) (src : Option PStr) : M ω U (PStr × Option PStr) := do
  if target = m then pure (name, src)
  else
    let q ← getD W.toI target "__qualname__" W.none
    let q := if (fileText W q).getD [] = [] then afterColon nominal else W.text q
    let src ← (if src = some (cs "<frozen " ++ name ++ cs ">") then (do pure (fileText W (← W.get m "__file__"))) else pure src)
    pure (name ++ cs ":" ++ q, src)
/-- :3409-3426: the error, or the line; a loader and paths for a module. -/
def finishD (m target : U) (src : Option PStr) (d : Details U) : M ω U (Details U) := do
  let noSrc := src.getD [] = []
  let error ← (if noSrc then (do
    if ← W.isBuiltin (← W.get m "__name__") then pure (some (cs "No source code available for builtin module")) else pure (some (cs "No source code available for defining module"))) else pure none : M ω U (Option PStr))
  if target = m then
    let l ← W.repr (← W.get (← W.get m "__spec__") "loader")
    let d := d ++ [(cs "loader", .str l)]
    let d ← (do if ← hasA W.toI m "__path__" then do let p ← W.str (← W.get m "__path__"); pure (d ++ [(cs "submodule_paths", .str p)]) else pure d : M ω U (Details U))
    pure (d ++ (error.map fun e => (cs "error", DV.str e)).toList)
  else if noSrc then pure (d ++ (error.map fun e => (cs "error", DV.str e)).toList)
  else
    let r ← tryX (do let r ← findsource W.toF target; pure (some r.2)) fun e => if W.isException e then some (pure none) else none
    match r with
    | some n => pure (d ++ [(cs "lineno", .int n)])
    | none => pure (d ++ [(cs "error", .str (cs "Failed to retrieve source code for given target"))])
def dvOpt (o : Option PStr) : DV U := match o with | some s => .str s | none => .obj W.none
/-- `_get_details_for_cli(module, nominal_target, resolved_target)`, :3373-3426, as the items of the dict. -/
def getDetails (i : U × PStr × U) : M ω U (Details U) := do
  let r ← getmodule W (i.2.2, none)
  let m := if r ≠ W.none ∧ r ≠ i.1 then r else i.1
  let name := W.text (← W.get m "__name__")
  let src ← sourceOf W i.2.2 m
  let t ← reported W m i.2.2 i.2.1 name src
  let origin ← W.get (← W.get m "__spec__") "origin"
  let cached ← W.get (← W.get m "__spec__") "cached"
  finishD W m i.2.2 t.2 ([(cs "target", .str t.1), (cs "origin", .obj origin), (cs "cached", .obj cached), (cs "source", dvOpt W t.2)] ++ if t.1 ≠ i.2.1 then [(cs "alias", .str i.2.1)] else [])

/-- A piece of code with several ways out: the outcome of the first part is `r`, and what follows is said of it. -/
def Part {A : Type} (S : Out (Exc U) ω A → (A → ω → Prop) → Prop) (k : Out (Exc U) ω A → Prop) : Prop := ∃ r, S r (fun a s => r = (.ok a, s)) ∧ k r
/-- The source file of the target; if that raises an `Exception`, that of the module; if this does too, None. -/
def SourceOf (R : Out (Exc U) ω β) (target m : U) (k : Option PStr → ω → Prop) (s : ω) : Prop :=
  Part (SourcefileIs W.toF target s) fun r => Tries r k fun e s => if W.isException e then Part (SourcefileIs W.toF m s) (fun r => Tries r k fun e s => if W.isException e then k none s else R = (.error e, s)) else R = (.error e, s)
/-- The name of the module for the module itself; else the name, ':' and the `__qualname__`, or, if that is missing or empty, what the caller wrote after the first ':'. For a source file `<frozen name>` the `__file__` of the module is taken. -/
def Reported (R : Out (Exc U) ω β) (m target : U) (nominal name : PStr) (src : Option PStr) (k : PStr → Option PStr → ω → Prop) (s : ω) : Prop :=
  if target = m then k name src s else Get W.toI R target "__qualname__" W.none (fun q s =>
    let t := name ++ cs ":" ++ (if q = W.none ∨ W.text q = [] then (nominal.dropWhile (· ≠ 58)).tail else W.text q)
    if src = some (cs "<frozen " ++ name ++ cs ">") then Then (W.get m "__file__" s) R fun f s => k t (if f = W.none then none else some (W.text f)) s else k t src s) s
/-- Without a source file an error, by whether the module is a builtin one. A module then has the repr of its loader and, if there is one, the text of its `__path__`, before the error; for another object the error, or, if there is a source file, the number that
`findsource` gives, or an error if that raises an `Exception`. -/
def Finish (R : Out (Exc U) ω β) (m target : U) (src : Option PStr) (d : Details U) (k : Details U → ω → Prop) (s : ω) : Prop :=
  let last (e : List (PStr × DV U)) (s : ω) : Prop :=
    if target = m then Then (W.get m "__spec__" s) R fun c s => Then (W.get c "loader" s) R fun l s => Then (W.repr l s) R fun l s => Has W.toI R m "__path__" (fun b s =>
      if b then Then (W.get m "__path__" s) R fun p s => Then (W.str p s) R fun p s => k (d ++ [(cs "loader", .str l), (cs "submodule_paths", .str p)] ++ e) s else k (d ++ [(cs "loader", .str l)] ++ e) s) s
    else if src = none ∨ src = some [] then k (d ++ e) s
    else Part (FindIs W.toF target s) fun r => Tries r (fun r s => k (d ++ [(cs "lineno", .int r.2)]) s) fun e s =>
      if W.isException e then k (d ++ [(cs "error", .str (cs "Failed to retrieve source code for given target"))]) s else R = (.error e, s)
  if src = none ∨ src = some [] then Then (W.get m "__name__" s) R fun n s => Then (W.isBuiltin n s) R fun b s =>
    last [(cs "error", .str (if b then cs "No source code available for builtin module" else cs "No source code available for defining module"))] s
  else last [] s
/-- The module that `getmodule` finds for the target takes the place of the one the name was looked up in. Then its `__name__`, the source file, the reported target, `origin` and `cached` of its `__spec__`, which is read for each; the items target, origin, cached, source, and
alias with the name of the caller if that is another; then `Finish`. -/
def DetailsIs (i : U × PStr × U) (s : ω) (R : Out (Exc U) ω β) (k : Details U → ω → Prop) : Prop :=
  GetmoduleIs W (i.2.2, none) s R fun r s =>
    let m := if r = W.none ∨ r = i.1 then i.1 else r
    Then (W.get m "__name__" s) R fun n s => SourceOf W R i.2.2 m (fun src s => Reported W R m i.2.2 i.2.1 (W.text n) src (fun t src s =>
      Then (W.get m "__spec__" s) R fun c s => Then (W.get c "origin" s) R fun origin s => Then (W.get m "__spec__" s) R fun c s => Then (W.get c "cached" s) R fun cached s =>
        Finish W R m i.2.2 src ([(cs "target", .str t), (cs "origin", .obj origin), (cs "cached", .obj cached), (cs "source", match src with | none => .obj W.none | some p => .str p)] ++ if t = i.2.1 then [] else [(cs "alias", .str i.2.1)]) k s) s) s

theorem part_iff {A : Type} {S : Out (Exc U) ω A → (A → ω → Prop) → Prop} {m : Out (Exc U) ω A} (h : ∀ r (k : A → ω → Prop), S r k ↔ Then m r k) (k : Out (Exc U) ω A → Prop) : Part S k ↔ k m := by
  unfold Part; simp only [h, then_last, exists_eq_left]
theorem noText (o : Option PStr) : (o.getD [] = []) ↔ (o = none ∨ o = some []) := by cases o <;> simp
theorem sourceOf_iff (R : Out (Exc U) ω β) (target m : U) (k : Option PStr → ω → Prop) (s : ω) : SourceOf W R target m k s ↔ Then (sourceOf W target m s) R k := by
  unfold SourceOf sourceOf
  rw [part_iff (fun r k => sourcefile_iff W.toF target s r k), then_try]
  refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
  cases W.isException e
  · simp
  · simp only [if_true]
    rw [part_iff (fun r k => sourcefile_iff W.toF m s r k), then_try]
    refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
    cases W.isException e <;> simp [then_pure]
theorem reported_iff (R : Out (Exc U) ω β) (m target : U) (nominal name : PStr) (src : Option PStr) (k : PStr → Option PStr → ω → Prop) (s : ω) :
    Reported W R m target nominal name src k s ↔ Then (reported W m target nominal name src s) R fun r s => k r.1 r.2 s := by
  unfold Reported reported
  rw [then_ite, then_pure]; refine iteC Iff.rfl ?_
  rw [then_bind, getD_iff]
  refine Iff.of_eq (congrArg (fun k => Get W.toI R target "__qualname__" W.none k s) (funext fun q => funext fun s => propext ?_))
  dsimp only
  have e : (if (fileText W q).getD [] = [] then afterColon nominal else W.text q) = if q = W.none ∨ W.text q = [] then (nominal.dropWhile (· ≠ 58)).tail else W.text q := by
    unfold fileText afterColon; by_cases h : q = W.none <;> simp [h]
  rw [e, then_bind, then_ite]
  simp only [then_bind, then_pure, fileText]
theorem finish_iff (R : Out (Exc U) ω β) (m target : U) (src : Option PStr) (d : Details U) (k : Details U → ω → Prop) (s : ω) : Finish W R m target src d k s ↔ Then (finishD W m target src d s) R k := by
  unfold Finish finishD
  have last : ∀ (o : Option PStr) (s : ω),
      ((if target = m then Then (W.get m "__spec__" s) R fun c s => Then (W.get c "loader" s) R fun l s => Then (W.repr l s) R fun l s => Has W.toI R m "__path__" (fun b s =>
          if b then Then (W.get m "__path__" s) R fun p s => Then (W.str p s) R fun p s => k (d ++ [(cs "loader", .str l), (cs "submodule_paths", .str p)] ++ (o.map fun e => (cs "error", DV.str e)).toList) s else k (d ++ [(cs "loader", .str l)] ++ (o.map fun e => (cs "error", DV.str e)).toList) s) s
        else if src = none ∨ src = some [] then k (d ++ (o.map fun e => (cs "error", DV.str e)).toList) s
        else Part (FindIs W.toF target s) fun r => Tries r (fun r s => k (d ++ [(cs "lineno", .int r.2)]) s) fun e s =>
          if W.isException e then k (d ++ [(cs "error", .str (cs "Failed to retrieve source code for given target"))]) s else R = (.error e, s)) ↔
      Then ((if target = m then do
          let l ← W.repr (← W.get (← W.get m "__spec__") "loader")
          let d := d ++ [(cs "loader", .str l)]
          let d ← (do if ← hasA W.toI m "__path__" then do let p ← W.str (← W.get m "__path__"); pure (d ++ [(cs "submodule_paths", .str p)]) else pure d : M ω U (Details U))
          pure (d ++ (o.map fun e => (cs "error", DV.str e)).toList)
        else if src.getD [] = [] then pure (d ++ (o.map fun e => (cs "error", DV.str e)).toList)
        else do
          let r ← tryX (do let r ← findsource W.toF target; pure (some r.2)) fun e => if W.isException e then some (pure none) else none
          match r with
          | some n => pure (d ++ [(cs "lineno", .int n)])
          | none => pure (d ++ [(cs "error", .str (cs "Failed to retrieve source code for given target"))]) : M ω U (Details U)) s) R k) := by
    intro o s
    rw [then_ite]; refine iteC ?_ ?_
    · simp only [then_bind, then_ite, then_pure, has_iff, List.append_assoc, List.cons_append, List.nil_append]
    · rw [then_ite, then_pure]; simp only [← noText]; refine iteC Iff.rfl ?_
      rw [part_iff (fun r k => find_iff W.toF target s r k), then_bind, then_caught]
      refine tries_congr (fun r s => ?_) fun e s => ?_
      · dsimp only; rw [then_pure]
      · cases W.isException e <;> simp [then_pure]
  dsimp only
  rw [then_bind, then_ite]; simp only [← noText]
  refine iteC ?_ ?_
  · rw [then_bind]; refine then_congr fun n s => ?_
    rw [then_bind]; refine then_congr fun b s => ?_
    rw [then_ite, then_pure, then_pure]
    cases b
    · have := last (some (cs "No source code available for defining module")) s; simp only [← noText] at this; exact this
    · have := last (some (cs "No source code available for builtin module")) s; simp only [← noText] at this; exact this
  · rw [then_pure]; have := last none s; simp only [← noText] at this; exact this
theorem details_iff (i : U × PStr × U) (s : ω) (R : Out (Exc U) ω β) (k : Details U → ω → Prop) : DetailsIs W i s R k ↔ Then (getDetails W i s) R k := by
  unfold DetailsIs getDetails
  rw [getmodule_iff, then_bind]; refine then_congr fun r s => ?_
  have e : (if r ≠ W.none ∧ r ≠ i.1 then r else i.1) = if r = W.none ∨ r = i.1 then i.1 else r := by by_cases h1 : r = W.none <;> by_cases h2 : r = i.1 <;> simp [h1, h2]
  dsimp only
  rw [e, then_bind]; refine then_congr fun n s => ?_
  rw [then_bind, sourceOf_iff]; refine then_congr fun src s => ?_
  rw [then_bind, reported_iff]; refine then_congr fun t s => ?_
  simp only [then_bind, finish_iff, dvOpt, ne_eq, ite_not]
  refine then_congr fun _ _ => then_congr fun _ _ => then_congr fun _ _ => then_congr fun _ _ => ?_
  cases t.2 <;> exact Iff.rfl
theorem detailsE : Only (DetailsIs W) (getDetails W) := only (details_iff W)

/-! ### `_render_details_for_cli` -/

/-- `d[k]`: a KeyError with the key; `f'{v}'` and `bool(v)` of a value. -/
def itemD (d : Details U) (k : String) : M ω U (DV U) := match d.lookup (cs k) with | some v => pure v | none => err "KeyError" (cs k)
variable (dec : Int → PStr)
def shown : DV U → M ω U PStr | .obj u => W.str u | .str s => pure s | .int n => pure (dec n)
def true_ : DV U → M ω U Bool | .obj u => W.truth u | .str s => pure (decide (s ≠ [])) | .int n => pure (decide (n ≠ 0))
/-- A line that is not formatted, as `join` takes it at the place 4. A str in the dict is a text here, not an object. -/
def asLine : DV U → M ω U PStr | .str s => pure s | .obj u => err "TypeError" (cs "sequence item 4: expected str instance, " ++ W.typeName u ++ cs " found") | .int _ => err "TypeError" (cs "sequence item 4: expected str instance, int found")
/-- `d.get(k)`, and whether it is true. -/
def getT (d : Details U) (k : String) : M ω U (Option (DV U)) := match d.lookup (cs k) with | some v => do if ← true_ W v then pure (some v) else pure none | none => pure none
/-- `_render_details_for_cli(details)`, :3429-3456. `f'{resolved_target}'` of the text of the target itself is done once, for the first line. -/
def render (d : Details U) : M ω U PStr := do
  let t ← itemD d "target"
  let first ← (do match ← getT W d "alias" with
    | some a => do let x ← shown W dec t; let y ← shown W dec a; pure (x ++ cs " (looked up as \"" ++ y ++ cs "\")")
    | none => shown W dec t : M ω U PStr)
  let o ← shown W dec (← itemD d "origin")
  let src ← shown W dec (← itemD d "source")
  let c ← shown W dec (← itemD d "cached")
  let more ← (do match ← getT W d "loader" with
    | some l => do
      let l ← shown W dec l
      match ← getT W d "submodule_paths" with
      | some p => do let p ← shown W dec p; pure [cs "Loader: " ++ l, cs "Submodule search paths: " ++ p]
      | none => pure [cs "Loader: " ++ l]
    | none => do match ← getT W d "error" with
      | some e => do let e ← asLine W e; pure [e]
      | none => do let n ← shown W dec (← itemD d "lineno"); pure [cs "Line: " ++ n] : M ω U (List PStr))
  pure (join (cs "\n") ([cs "Target: " ++ first, cs "Origin: " ++ o, cs "Source: " ++ src, cs "Cached: " ++ c] ++ more ++ [[]]))

/-- `d[k]` as a step. -/
def Item (R : Out (Exc U) ω β) (d : Details U) (n : String) (k : DV U → ω → Prop) (s : ω) : Prop := match d.lookup (cs n) with | some v => k v s | none => R = (.error (.py "KeyError" (cs n)), s)
/-- A true value for the key, `yes`; else `no`. -/
def IfTrue (R : Out (Exc U) ω β) (d : Details U) (n : String) (yes : DV U → ω → Prop) (no : ω → Prop) (s : ω) : Prop := match d.lookup (cs n) with | some v => Then (true_ W v s) R fun b s => if b then yes v s else no s | none => no s
/-- Lines, each ended by a line feed: the target, with the alias if there is one; origin, source and cached; then for a module the loader and the search paths if there are some; else the error, or the number of the line. A missing key is a KeyError. -/
def RenderIs (d : Details U) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : Prop :=
  let fin (l : List PStr) (s : ω) : Prop := k (l.flatMap fun x => x ++ [10]) s
  let show_ (n : String) (k : PStr → ω → Prop) (s : ω) : Prop := Item R d n (fun v s => Then (shown W dec v s) R k) s
  let body (first : PStr) (s : ω) : Prop := show_ "origin" (fun o s => show_ "source" (fun src s => show_ "cached" (fun c s =>
    let l := [cs "Target: " ++ first, cs "Origin: " ++ o, cs "Source: " ++ src, cs "Cached: " ++ c]
    IfTrue W R d "loader" (fun v s => Then (shown W dec v s) R fun x s => IfTrue W R d "submodule_paths" (fun p s => Then (shown W dec p s) R fun p s => fin (l ++ [cs "Loader: " ++ x, cs "Submodule search paths: " ++ p]) s) (fin (l ++ [cs "Loader: " ++ x])) s)
      (IfTrue W R d "error" (fun v s => Then (asLine W v s) R fun e s => fin (l ++ [e]) s) (show_ "lineno" fun n s => fin (l ++ [cs "Line: " ++ n]) s)) s) s) s) s
  Item R d "target" (fun t s => IfTrue W R d "alias" (fun a s => Then (shown W dec t s) R fun x s => Then (shown W dec a s) R fun y s => body (x ++ cs " (looked up as \"" ++ y ++ cs "\")") s) (fun s => Then (shown W dec t s) R body) s) s
theorem item_iff (R : Out (Exc U) ω β) (d : Details U) (n : String) (k : DV U → ω → Prop) (s : ω) : Item R d n k s ↔ Then ((itemD d n : M ω U (DV U)) s) R k := by
  unfold Item itemD; cases d.lookup (cs n) <;> simp [then_pure, then_err]
theorem ifTrue_iff (R : Out (Exc U) ω β) (d : Details U) (n : String) (yes : DV U → ω → Prop) (no : ω → Prop) (s : ω) :
    IfTrue W R d n yes no s ↔ Then (getT W d n s) R fun o s => match o with | some v => yes v s | none => no s := by
  unfold IfTrue getT; cases d.lookup (cs n) with
  | none => simp only [then_pure]
  | some v => simp only [then_bind, then_ite, then_pure]
theorem join_lines : ∀ l : List PStr, join (cs "\n") (l ++ [[]]) = l.flatMap fun x => x ++ [10]
  | [] => rfl
  | [a] => by simp [join, cs]
  | a :: b :: l => by
    have := join_lines (b :: l)
    simp only [List.cons_append] at this ⊢
    unfold join; rw [this]; simp [cs]
theorem body_iff (d : Details U) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) (first : PStr) (s : ω) :
    (let fin (l : List PStr) (s : ω) : Prop := k (l.flatMap fun x => x ++ [10]) s
     let show_ (n : String) (k : PStr → ω → Prop) (s : ω) : Prop := Item R d n (fun v s => Then (shown W dec v s) R k) s
     show_ "origin" (fun o s => show_ "source" (fun src s => show_ "cached" (fun c s =>
      let l := [cs "Target: " ++ first, cs "Origin: " ++ o, cs "Source: " ++ src, cs "Cached: " ++ c]
      IfTrue W R d "loader" (fun v s => Then (shown W dec v s) R fun x s => IfTrue W R d "submodule_paths" (fun p s => Then (shown W dec p s) R fun p s => fin (l ++ [cs "Loader: " ++ x, cs "Submodule search paths: " ++ p]) s) (fin (l ++ [cs "Loader: " ++ x])) s)
        (IfTrue W R d "error" (fun v s => Then (asLine W v s) R fun e s => fin (l ++ [e]) s) (show_ "lineno" fun n s => fin (l ++ [cs "Line: " ++ n]) s)) s) s) s) s) ↔
    Then ((do
      let o ← shown W dec (← itemD d "origin")
      let src ← shown W dec (← itemD d "source")
      let c ← shown W dec (← itemD d "cached")
      let more ← (do match ← getT W d "loader" with
        | some l => do
          let l ← shown W dec l
          match ← getT W d "submodule_paths" with
          | some p => do let p ← shown W dec p; pure [cs "Loader: " ++ l, cs "Submodule search paths: " ++ p]
          | none => pure [cs "Loader: " ++ l]
        | none => do match ← getT W d "error" with
          | some e => do let e ← asLine W e; pure [e]
          | none => do let n ← shown W dec (← itemD d "lineno"); pure [cs "Line: " ++ n] : M ω U (List PStr))
      pure (join (cs "\n") ([cs "Target: " ++ first, cs "Origin: " ++ o, cs "Source: " ++ src, cs "Cached: " ++ c] ++ more ++ [[]])) : M ω U PStr) s) R k := by
  dsimp only
  simp only [item_iff, ifTrue_iff, then_bind, then_pure, join_lines]
  refine then_congr fun _ _ => then_congr fun _ _ => then_congr fun _ _ => then_congr fun _ _ => then_congr fun _ _ => then_congr fun _ _ => then_congr fun l s => ?_
  cases l with
  | some l =>
    dsimp only; simp only [then_bind, then_pure]
    refine then_congr fun _ _ => then_congr fun p s => ?_
    cases p <;> dsimp only <;> simp only [then_bind, then_pure]
  | none =>
    dsimp only; simp only [then_bind]
    refine then_congr fun e s => ?_
    cases e <;> dsimp only <;> simp only [then_bind, then_pure]
theorem render_iff (d : Details U) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : RenderIs W dec d s R k ↔ Then (render W dec d s) R k := by
  unfold RenderIs render
  dsimp only
  simp only [item_iff, ifTrue_iff]
  rw [then_bind]; refine then_congr fun t s => ?_
  have body (first : PStr) (s : ω) := body_iff W dec d R k first s
  dsimp only at body
  simp only [item_iff, ifTrue_iff] at body
  rw [then_bind, then_bind]
  refine then_congr fun a s => ?_
  cases a with
  | none => dsimp only; exact then_congr fun x s => body x s
  | some a => dsimp only; rw [then_bind]; refine then_congr fun x s => ?_; rw [then_bind]; refine then_congr fun y s => ?_; rw [then_pure]; exact body _ s
theorem renderE : Only (RenderIs W dec) (render W dec) := only (render_iff W dec)
end
end PyLean.CoreLibs.InspectMod.Cmd
