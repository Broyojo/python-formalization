import PyLean.PyGrammar.Unparse.CVis.Body

/-! What each function of Python/ast_unparse.c writes, as a list of actions, and that its body does just that. -/

namespace PyLean.PyGrammar.Unparse.CVis

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise bind_run pure_run raise_run)

section
variable {σ R E S α β : Type}

/-! ### The actions -/

/-- In parentheses if `c` holds. -/
def paren (c : Prop) [Decidable c] (as : List (Act E S)) : List (Act E S) := if c then .text "(" :: as ++ [.text ")"] else as
/-- The parts with the text `t` between them. -/
def sepBy (t : String) (xs : List (List (Act E S))) : List (Act E S) := List.intercalate [.text t] xs
/-- `t` and `e` at `level`, if there is an `e`. -/
def optActs (t : List (Act E S)) (level : Int) : Option E → List (Act E S)
  | some e => t ++ [.expr e level]
  | none => []

/-- The text and the level of `and` and of any other operator; every operand is one level higher. -/
def boolopActs (op : Int) (values : List E) (level : Int) : List (Act E S) :=
  if op = 1 then paren (level > prAnd) (sepBy " and " (values.map fun e => [.expr e prNot]))
  else paren (level > prOr) (sepBy " or " (values.map fun e => [.expr e prAnd]))

/-- By operator: the text, the level, and the levels of the left and of the right operand. -/
def binTable : List (Int × String × Int × Int × Int) := [(1, " + ", prArith, prArith, prTerm), (2, " - ", prArith, prArith, prTerm),
  (3, " * ", prTerm, prTerm, prFactor), (4, " @ ", prTerm, prTerm, prFactor), (5, " / ", prTerm, prTerm, prFactor),
  (6, " % ", prTerm, prTerm, prFactor), (7, " ** ", prPower, prAwait, prPower), (8, " << ", prShift, prShift, prArith),
  (9, " >> ", prShift, prShift, prArith), (10, " | ", prBor, prBor, prBxor), (11, " ^ ", prBxor, prBxor, prBand),
  (12, " & ", prBand, prBand, prShift), (13, " // ", prTerm, prTerm, prFactor)]
def binopActs (left : E) (op : Int) (right : E) (level : Int) : List (Act E S) :=
  match binTable.lookup op with
  | some (t, p, l, r) => paren (level > p) [.expr left l, .text t, .expr right r]
  | none => [.sysErr "unknown binary operator"]

def unTable : List (Int × String × Int) := [(1, "~", prFactor), (2, "not ", prNot), (3, "+", prFactor), (4, "-", prFactor)]
def unaryopActs (op : Int) (operand : E) (level : Int) : List (Act E S) :=
  match unTable.lookup op with
  | some (t, p) => paren (level > p) [.text t, .expr operand p]
  | none => [.sysErr "unknown unary operator"]

def argActs (a : Arg E S) : List (Act E S) := .str a.arg :: optActs [.text ": "] prTest a.annotation
/-- `=` and the default. -/
def dfltActs (d : Option E) : List (Act E S) := optActs [.chr 61] prTest d
/-- The defaults of `n` arguments: they are those of the last ones. -/
def dflt (ds : List α) (n i : Nat) : Option α := if n ≤ i + ds.length then ds[i + ds.length - n]? else none
/-- `*` and the vararg, or alone before keyword-only arguments without one. -/
def starActs (a : Args E S) : List (List (Act E S)) :=
  match a.vararg, a.kwonlyargs with
  | some v, _ => [.text "*" :: argActs v]
  | none, _ :: _ => [[.text "*"]]
  | none, [] => []
/-- The parts that have a comma between them: each normal argument with its default, the last positional-only one with `, /`;
`*` with the vararg, if there is one or a keyword-only argument; these with their defaults; and `**` with the kwarg. -/
def argParts (a : Args E S) : List (List (Act E S)) :=
  let all := a.posonlyargs ++ a.args
  (all.zipIdx.map fun (x, i) => argActs x ++ dfltActs (dflt a.defaults all.length i) ++
    if i + 1 = a.posonlyargs.length then [.text ", /"] else []) ++
  starActs a ++
  (a.kwonlyargs.zipIdx.map fun (x, i) => argActs x ++ dfltActs (dflt a.kwDefaults a.kwonlyargs.length i).join) ++
  (match a.kwarg with | some k => [.text "**" :: argActs k] | none => [])
def argsActs (a : Args E S) : List (Act E S) := sepBy ", " (argParts a)

/-- There is a space after `lambda` only for normal arguments: `lambda*a: 0` and `lambda**k: 0`. -/
def lambdaActs (args : Args E S) (body : E) (level : Int) : List (Act E S) :=
  paren (level > prTest) (.text (if args.args = [] ∧ args.posonlyargs = [] then "lambda" else "lambda ") :: argsActs args ++
    [.text ": ", .expr body prTest])
def ifexpActs (test body orelse : E) (level : Int) : List (Act E S) :=
  paren (level > prTest) [.expr body prOr, .text " if ", .expr test prOr, .text " else ", .expr orelse prTest]

def dictItem : Option E × E → List (Act E S)
  | (some k, v) => [.expr k prTest, .text ": ", .expr v prTest]
  | (none, v) => [.text "**", .expr v prExpr]
def dictActs (keys : List (Option E)) (values : List E) : List (Act E S) := .chr 123 :: sepBy ", " ((keys.zip values).map dictItem) ++ [.chr 125]
def eltsActs (xs : List E) : List (Act E S) := sepBy ", " (xs.map fun e => [.expr e prTest])
def tupleActs (xs : List E) (level : Int) : List (Act E S) :=
  match xs with
  | [] => [.text "()"]
  | [x] => paren (level > prTuple) [.expr x prTest, .text ","]
  | xs => paren (level > prTuple) (eltsActs xs)

def compActs (g : Comp E) : List (Act E S) :=
  [.text (if g.isAsync then " async for " else " for "), .expr g.target prTuple, .text " in ", .expr g.iter prOr] ++
    g.ifs.flatMap fun e => [.text " if ", .expr e prOr]
def dictcompActs (key : E) (value : Option E) (gs : List (Comp E)) : List (Act E S) :=
  .chr 123 :: (match value with
    | some v => [.expr key prTest, .text ": ", .expr v prTest]
    | none => [.text "**", .expr key prTest]) ++ gs.flatMap compActs ++ [.chr 125]
def genActs (a : Nat) (b : Nat) (elt : E) (gs : List (Comp E)) : List (Act E S) := .chr a :: .expr elt prTest :: gs.flatMap compActs ++ [.chr b]

def cmpTable : List (Int × String) := [(1, " == "), (2, " != "), (3, " < "), (4, " <= "), (5, " > "), (6, " >= "), (7, " is "),
  (8, " is not "), (9, " in "), (10, " not in ")]
def cmpItem (x : Int × E) : List (Act E S) := match CVis.cmpTable.lookup x.1 with
  | some t => [.text t, .expr x.2 prExpr]
  | none => [.sysErr "unexpected comparison kind"]
def compareActs (left : E) (ops : List Int) (cs : List E) (level : Int) : List (Act E S) :=
  paren (level > prCmp) (.expr left prExpr :: (ops.zip cs).flatMap cmpItem)

def kwActs (k : Kw E S) : List (Act E S) := (match k.arg with | some a => [.str a, .chr 61] | none => [.text "**"]) ++ [.expr k.value prTest]
def callGeneral (args : List E) (kws : List (Kw E S)) : List (Act E S) :=
  .chr 40 :: sepBy ", " (args.map (fun e => [.expr e prTest]) ++ kws.map kwActs) ++ [.chr 41]
/-- A single generator expression has only its own parentheses, and is written without `append_ast_expr`. -/
def callActs (W : World σ R E S) (func : E) (args : List E) (kws : List (Kw E S)) : List (Act E S) :=
  .expr func prAtom :: match args, kws with
    | [x], [] => match W.node x with
      | .generatorExp elt gs => genActs 40 41 elt gs
      | _ => callGeneral [x] []
    | args, kws => callGeneral args kws

def convActs (c : Int) : List (Act E S) :=
  if c < 0 then [] else if c = 97 then [.text "!a"] else if c = 114 then [.text "!r"] else if c = 115 then [.text "!s"]
  else [.sysErr "unknown f-value conversion kind"]
def specActs : Option E → List (Act E S)
  | some e => [.chr 58, .elem e true]
  | none => []

def attributeActs (W : World σ R E S) (value : E) (attr : S) : List (Act E S) :=
  [.expr value prAtom, .text (match W.node value with | .constant v _ => if W.isLong v then " ." else "." | _ => "."), .str attr]
def sliceActs (lower upper step : Option E) : List (Act E S) :=
  optActs [] prTest lower ++ [.chr 58] ++ optActs [] prTest upper ++ optActs [.chr 58] prTest step
def yieldActs : Option E → List (Act E S)
  | none => [.text "(yield)"]
  | some v => [.text "(yield ", .expr v prTest, .chr 41]

/-! ### `run` -/

variable (W : World σ R E S) (w : R)

theorem jm_pure_bind (a : α) (f : α → JM σ S β) : (pure a >>= f) = f a := rfl
theorem jm_assoc {γ : Type} (m : JM σ S α) (f : α → JM σ S β) (g : β → JM σ S γ) : (m >>= f >>= g) = (m >>= fun a => f a >>= g) := by
  funext s; simp only [bind_run]; rcases m s with ⟨e | a, s⟩ <;> rfl
theorem jm_bind_pure (m : JM σ S α) : (m >>= fun a => pure a) = m := by
  funext s; simp only [bind_run]; rcases m s with ⟨e | a, s⟩ <;> rfl
theorem raise_bind (e : Exn S) (f : α → JM σ S β) : (raise e >>= f) = raise e := rfl

theorem run_append (a b : List (Act E S)) : run W w (a ++ b) = (run W w a >>= fun _ => run W w b) := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append, run, ih, jm_assoc]
theorem run_one (a : Act E S) : run W w [a] = step W w a := by simp only [run]; exact jm_bind_pure _
theorem run_nil : run W w [] = pure () := rfl
theorem run_cons (a : Act E S) (as : List (Act E S)) : run W w (a :: as) = (step W w a >>= fun _ => run W w as) := rfl

/-- Each primitive call is the run of one action. -/
theorem wchar_run (c : Nat) : W.wchar w c = run W w [.chr c] := (run_one W w (.chr c)).symm
theorem wutf8_run (t : String) : W.wutf8 w t = run W w [.text t] := (run_one W w (.text t)).symm
theorem wstr_run (o : S) : W.wstr w o = run W w [.str o] := (run_one W w (.str o)).symm
theorem expr_run (e : E) (l : Int) : W.expr w e l = run W w [.expr e l] := (run_one W w (.expr e l)).symm
theorem elem_run (e : E) (b : Bool) : W.elem w e b = run W w [.elem e b] := (run_one W w (.elem e b)).symm
theorem const_run (o : S) : W.const w o = run W w [.const o] := (run_one W w (.const o)).symm
theorem sysError_run (m : String) : (sysError m : JM σ S Unit) = run W w [.sysErr m] := (run_one W w (.sysErr m)).symm
theorem strIf_run (c : Bool) (t : String) : strIf W w c t = run W w (if c then [.text t] else []) := by
  cases c
  · rfl
  · exact wutf8_run W w t
theorem run_bind (a b : List (Act E S)) : (run W w a >>= fun _ => run W w b) = run W w (a ++ b) := (run_append W w a b).symm
theorem run_bind' (a b : List (Act E S)) (f : Unit → JM σ S α) :
    (run W w a >>= fun _ => run W w b >>= f) = (run W w (a ++ b) >>= f) := by rw [run_append, jm_assoc]
theorem run_pure (a : List (Act E S)) : (run W w a >>= fun _ => pure ()) = run W w a := jm_bind_pure _
theorem run_ite (c : Prop) [Decidable c] (a b : List (Act E S)) : (if c then run W w a else run W w b) = run W w (if c then a else b) := by
  split <;> rfl

/-! ### Loops -/

theorem loop_unit (f : Nat → JM σ S Unit) (g : Nat → List (Act E S)) : ∀ (n i : Nat), (∀ j, i ≤ j → j < i + n → f j = run W w (g j)) →
    loopFrom (fun i _ => f i) i n () = run W w ((List.range' i n).flatMap g)
  | 0, _, _ => rfl
  | n + 1, i, h => by
    rw [loopFrom, h i (by omega) (by omega), List.range'_succ, List.flatMap_cons, run_append]
    congr 1; funext _
    exact loop_unit f g n (i + 1) fun j a b => h j (by omega) (by omega)

theorem flatMap_index (xs : List α) (g : Nat → α → List β) : ∀ i, (xs.zipIdx i).flatMap (fun x => g x.2 x.1) =
    (List.range' i xs.length).flatMap fun j => (xs[j - i]?.map (g j)).getD [] := by
  induction xs with
  | nil => intro i; rfl
  | cons x xs ih =>
    intro i
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_cons, List.range'_succ, List.flatMap_cons, ih]
    congr 1
    · simp
    · rw [List.flatMap_def, List.flatMap_def]
      refine congrArg List.flatten (List.map_congr_left fun j hj => ?_)
      have : i + 1 ≤ j := (List.mem_range'_1.1 hj).1
      rw [show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ]

theorem get_eq (xs : List α) (i : Nat) (h : i < xs.length) : (get xs i : JM σ S α) = pure xs[i] := by
  simp only [get, List.getElem?_eq_getElem h]

/-- A loop over the items of a list. -/
theorem cfor_items (xs : List α) (f : Nat → JM σ S Unit) (g : Nat → α → List (Act E S))
    (h : ∀ i (hi : i < xs.length), f i = run W w (g i xs[i])) :
    cfor xs.length f = run W w (xs.zipIdx.flatMap fun x => g x.2 x.1) := by
  rw [flatMap_index xs g 0, cfor]
  refine loop_unit W w f _ _ _ fun j _ hj => ?_
  have hj : j < xs.length := by omega
  rw [h j hj]; simp [List.getElem?_eq_getElem hj]

theorem zipIdx_const (xs : List α) (g : α → List β) (i : Nat) : (xs.zipIdx i).flatMap (fun x => g x.1) = xs.flatMap g := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons, ih]

/-- The separator before every item but the first. -/
theorem sep_index (t : String) (xs : List α) (g : α → List (Act E S)) :
    xs.zipIdx.flatMap (fun x => (if decide (x.2 > 0) = true then [Act.text t] else []) ++ g x.1) = sepBy t (xs.map g) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [List.zipIdx_cons, List.flatMap_cons]
    simp only [gt_iff_lt, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ite_false, List.nil_append, List.map_cons, sepBy]
    have : ∀ (xs : List α) (i : Nat) (a : List (Act E S)), 0 < i →
        a ++ (xs.zipIdx i).flatMap (fun x => (if decide (0 < x.2) = true then [Act.text t] else []) ++ g x.1) =
          List.intercalate [Act.text t] (a :: xs.map g) := by
      intro xs
      induction xs with
      | nil => intro i a _; simp [List.intercalate]
      | cons y ys ih =>
        intro i a hi
        rw [List.zipIdx_cons, List.flatMap_cons, List.map_cons, List.intercalate_cons_cons, ← ih (i + 1) (g y) (by omega)]
        simp [hi, List.append_assoc]
    exact this xs 1 (g x) (by omega)

theorem cfor_sep (t : String) (xs : List α) (f : Nat → JM σ S Unit) (g : α → List (Act E S))
    (h : ∀ i (hi : i < xs.length), f i = run W w (g xs[i])) :
    cfor xs.length (fun i => do strIf W w (decide (i > 0)) t; f i) = run W w (sepBy t (xs.map g)) := by
  rw [cfor_items W w xs _ (fun i x => (if decide (i > 0) = true then [Act.text t] else []) ++ g x), sep_index]
  intro i hi
  rw [h i hi, strIf_run, run_bind]
theorem cfor_flat (xs : List α) (f : Nat → JM σ S Unit) (g : α → List (Act E S))
    (h : ∀ i (hi : i < xs.length), f i = run W w (g xs[i])) : cfor xs.length f = run W w (xs.flatMap g) := by
  rw [cfor_items W w xs f (fun _ x => g x) h, zipIdx_const]

/-- The parts with the separator before each of them but the first of all; `first` says whether none has been written. -/
def commas (t : String) : Bool → List (List (Act E S)) → List (Act E S)
  | _, [] => []
  | first, x :: xs => (if first then [] else [.text t]) ++ x ++ commas t false xs
theorem commas_append (t : String) (b : Bool) (xs ys : List (List (Act E S))) :
    commas t b (xs ++ ys) = commas t b xs ++ commas t (b && xs.isEmpty) ys := by
  induction xs generalizing b with
  | nil => simp [commas]
  | cons x xs ih => simp only [List.cons_append, commas, ih, List.append_assoc, List.isEmpty_cons, Bool.and_false, Bool.false_and]
theorem commas_sepBy (t : String) (xs : List (List (Act E S))) : commas t true xs = sepBy t xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [commas, ite_true, List.nil_append, sepBy]
    induction xs generalizing x with
    | nil => simp [commas, List.intercalate]
    | cons y ys ih => rw [List.intercalate_cons_cons, ← ih y]; simp [commas]

/-- A loop with the variable `first`. -/
theorem cforB_run (t : String) (n : Nat) (f : Nat → JM σ S Unit) (g : Nat → List (Act E S)) :
    ∀ (b : Bool) (i : Nat), (∀ j, i ≤ j → j < i + n → f j = run W w (g j)) →
    loopFrom (fun i (first : Bool) => do strIf W w (!first) t; f i; return false) i n b =
      (run W w (commas t b ((List.range' i n).map g)) >>= fun _ => pure (b && n == 0)) := by
  induction n with
  | zero => intro b i _; simp [loopFrom, commas, run_nil, jm_pure_bind]
  | succ n ih =>
    intro b i h
    rw [loopFrom, h i (by omega) (by omega), List.range'_succ, List.map_cons, commas, run_append, run_append, strIf_run]
    simp only [jm_assoc, jm_pure_bind]
    rw [ih false (i + 1) fun j a c => h j (by omega) (by omega)]
    cases b <;> simp

theorem map_index (xs : List α) (g : Nat → α → β) (d : β) : ∀ i, (xs.zipIdx i).map (fun x => g x.2 x.1) =
    (List.range' i xs.length).map fun j => (xs[j - i]?.map (g j)).getD d := by
  induction xs with
  | nil => intro i; rfl
  | cons x xs ih =>
    intro i
    rw [List.zipIdx_cons, List.map_cons, List.length_cons, List.range'_succ, List.map_cons, ih]
    congr 1
    · simp
    · refine List.map_congr_left fun j hj => ?_
      have : i + 1 ≤ j := (List.mem_range'_1.1 hj).1
      rw [show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ]
theorem cforB_items (t : String) (xs : List α) (f : Nat → JM σ S Unit) (g : Nat → α → List (Act E S)) (b : Bool)
    (h : ∀ i (hi : i < xs.length), f i = run W w (g i xs[i])) :
    cforB xs.length b (fun i first => do strIf W w (!first) t; f i; return false) =
      (run W w (commas t b (xs.zipIdx.map fun x => g x.2 x.1)) >>= fun _ => pure (b && xs.isEmpty)) := by
  rw [map_index xs g [] 0, cforB, cforB_run W w t xs.length f (fun j => (xs[j - 0]?.map (g j)).getD [])]
  · cases xs <;> simp
  · intro j _ hj
    have hj : j < xs.length := by omega
    rw [h j hj]; simp [List.getElem?_eq_getElem hj]
theorem cforB_flat (t : String) (xs : List α) (f : Nat → JM σ S Unit) (g : α → List (Act E S)) (b : Bool)
    (h : ∀ i (hi : i < xs.length), f i = run W w (g xs[i])) :
    cforB xs.length b (fun i first => do strIf W w (!first) t; f i; return false) =
      (run W w (commas t b (xs.map g)) >>= fun _ => pure (b && xs.isEmpty)) := by
  rw [cforB_items W w t xs f (fun _ => g) b h]
  congr 3
  exact (List.map_map (l := xs.zipIdx) (f := Prod.fst) (g := g)).symm.trans (by rw [List.zipIdx_map_fst])

end
end PyLean.PyGrammar.Unparse.CVis
