import PyLean.CoreLibs.DisMod.Small
import PyLean.CoreLibs.DisMod.PureReg

/-! Lib/dis.py, CPython 3.15.2: the meaning of an argument, `ArgResolver` and what it calls, :556-657 and :710-734. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

variable {U : Type}
def dec (n : Int) : PStr := cs (toString n)
/-- `co._varname_from_oparg(i)` for the names of all local variables: a C int, and no number from the end. -/
def varname (l : List PStr) (i : Int) : R PStr :=
  if i < -2 ^ 31 ∨ 2 ^ 31 ≤ i then .error ("OverflowError", "Python int too large to convert to C int")
  else if i < 0 then .error ("IndexError", "tuple index out of range") else match l[i.toNat]? with | some s => .ok s | none => .error ("IndexError", "tuple index out of range")
/-- `ArgResolver`: each of the first three may be None. The map of labels is a dict, given by its items. -/
structure Res (U : Type) where
  consts : Option (List U) := none
  names : Option (List PStr) := none
  vars : Option (List PStr) := none
  labels : List (Int × Int) := []
/-- `_get_const_info`, :710-720; `rep` is `repr` of a constant, which can raise. The constants 7 to 11 have the repr of the table. -/
def constInfo (rep : U → R PStr) (i : Int × Int × Option (List U)) : R (Val U × PStr) := do
  let v ← constValue i
  match v with
  | .int n => pure (v, dec n)
  | .common n => pure (v, cs (Tab.common.getD n (false, "")).2)
  | .const u => do pure (v, ← rep u)
  | _ => pure (v, [])
/-- `_get_name_info`, :722-734: the name, both as the value and as the text; without a function UNKNOWN and no text. -/
def nameInfo (get : Option (Int → R PStr)) (i : Int) : R (Val U × PStr) := match get with
  | some g => match g i with | .ok s => .ok (.str s, s) | .error e => .error e
  | none => .ok (.unknown, [])
def Res.name (c : Res U) : Option (Int → R PStr) := c.names.map fun l => pyIdx "tuple" l
def Res.var (c : Res U) : Option (Int → R PStr) := c.vars.map varname
/-- `if (arg & 2^k) and argrepr: argrepr = argrepr + s`. -/
def tag (b : Bool) (s : String) (r : PStr) : PStr := if b ∧ r ≠ [] then r ++ cs s else r
def attrFlags : List String := ["defaults", "kwdefaults", "annotations", "closure", "annotate"]
/-- `offset_from_jump_arg`, :563-573. -/
def offsetFrom (op : Int) (arg : Int) (offset : Int) : R (Option Int) := jumpTarget op (some arg) offset
def Res.label (c : Res U) (x : Option Int) : Option Int := x.bind fun x => c.labels.lookup x
/-- `get_argval_argrepr` for an argument that is there, :588-656, by the base `d`. -/
def resolveD (rep : U → R PStr) (c : Res U) (op d a offset : Int) : R (Val U × PStr) :=
  let has (l : List Nat) : Prop := d ∈ l.map Int.ofNat
  if d ∈ Tab.hasconst.map Int.ofNat then constInfo rep (d, a, c.consts)
  else if d ∈ Tab.hasname.map Int.ofNat then
    if d = Tab.LOAD_GLOBAL then do let (v, r) ← nameInfo c.name (a / 2); pure (v, tag (bit a 0) " + NULL" r)
    else if d = Tab.LOAD_ATTR then do let (v, r) ← nameInfo c.name (a / 2); pure (v, tag (bit a 0) " + NULL|self" r)
    else if d = Tab.LOAD_SUPER_ATTR then do let (v, r) ← nameInfo c.name (a / 4); pure (v, tag (bit a 0) " + NULL|self" r)
    else if d = Tab.IMPORT_NAME then do let (v, r) ← nameInfo c.name (a / 4); pure (v, if bit a 0 ∧ r ≠ [] then r ++ cs " + lazy" else if bit a 1 ∧ r ≠ [] then r ++ cs " + eager" else r)
    else nameInfo c.name a
  else if d ∈ Tab.hasjump.map Int.ofNat ∨ d ∈ Tab.hasexc.map Int.ofNat then do
    let v ← offsetFrom op a offset
    match c.label v with
    | none => .error ("AssertionError", "")
    | some l => pure (match v with | some v => .int v | none => .none, cs (if d = Tab.END_ASYNC_FOR then "from" else "to") ++ cs " L" ++ dec l)
  else if d ∈ [Tab.LOAD_FAST_LOAD_FAST, Tab.LOAD_FAST_BORROW_LOAD_FAST_BORROW, Tab.STORE_FAST_LOAD_FAST, Tab.STORE_FAST_STORE_FAST].map Int.ofNat then do
    let (v1, r1) ← nameInfo c.var (a / 16)
    let (v2, r2) ← nameInfo c.var (a % 16)
    pure (.pair v1 v2, r1 ++ cs ", " ++ r2)
  else if d ∈ Tab.haslocal.map Int.ofNat ∨ d ∈ Tab.hasfree.map Int.ofNat then nameInfo c.var a
  else if d ∈ Tab.hascompare.map Int.ofNat then do
    let s ← pyIdx "tuple" Tab.cmpOp (a / 32)
    pure (.str (cs s), if bit a 4 then cs "bool(" ++ cs s ++ cs ")" else cs s)
  else if d = Tab.CONVERT_VALUE then do
    let n ← pyIdx "tuple" [0, 1, 2, 3] a
    let s ← pyIdx "tuple" ["", "str", "repr", "ascii"] a
    pure (if n = 0 then .none else .conv n, cs s)
  else if d = Tab.SET_FUNCTION_ATTRIBUTE then pure (.int a, join (cs ", ") (((attrFlags.zipIdx).filter fun p => bit a p.2).map fun p => cs p.1))
  else if d = Tab.BINARY_OP then do pure (.int a, cs (← pyIdx "list" Tab.nbOps a))
  else if d = Tab.CALL_INTRINSIC_1 then do pure (.int a, cs (← pyIdx "list" Tab.intrinsic1 a))
  else if d = Tab.CALL_INTRINSIC_2 then do pure (.int a, cs (← pyIdx "list" Tab.intrinsic2 a))
  else if d = Tab.LOAD_COMMON_CONSTANT then do
    let n ← pyIdx "list" (List.range 12) a
    pure (.common n, cs (Tab.common.getD n (false, "")).2)
  else if d = Tab.LOAD_SPECIAL then do pure (.int a, cs (← pyIdx "list" Tab.specialMethods a))
  else if d = Tab.IS_OP then pure (.int a, cs (if a ≠ 0 then "is not" else "is"))
  else if d = Tab.CONTAINS_OP then pure (.int a, cs (if a ≠ 0 then "not in" else "in"))
  else pure (.int a, [])
/-- `get_argval_argrepr`, :578-657. -/
def resolve (rep : U → R PStr) (c : Res U) (i : Int × Option Int × Int) : R (Val U × PStr) := do
  let d ← deoptop i.1
  match i.2.1 with
  | none => pure (.none, [])
  | some a => resolveD rep c i.1 d a i.2.2

/-! ### Statements -/

def okV (v : Val U) (s : PStr) : R (Val U × PStr) := .ok (v, s)
/-- The constant and its repr; the repr is not asked for UNKNOWN; what it raises passes. -/
def ConstInfoIs (rep : U → R PStr) (i : Int × Int × Option (List U)) (r : R (Val U × PStr)) : Prop :=
  (∀ e, ConstIs i (.error e) → r = .error e) ∧ (∀ v, ConstIs i (.ok v) → (v = .unknown → r = okV v []) ∧ (∀ n, v = .int n → r = okV v (dec n)) ∧
    (∀ n, v = .common n → r = okV v (cs (Tab.common.getD n (false, "")).2)) ∧ ∀ u, v = .const u → (∀ s, rep u = .ok s → r = okV v s) ∧ ∀ e, rep u = .error e → r = .error e)
theorem const_kinds (i : Int × Int × Option (List U)) (v : Val U) (h : constValue i = .ok v) : v = .unknown ∨ (∃ n, v = .int n) ∨ (∃ n, v = .common n) ∨ ∃ u, v = .const u := by
  unfold constValue at h
  split at h
  · cases h
  split at h
  · cases h; exact .inr (.inl ⟨_, rfl⟩)
  split at h
  · split at h
    · cases h; exact .inr (.inr (.inl ⟨_, rfl⟩))
    · cases h; exact .inl rfl
  split at h
  · cases h; exact .inl rfl
  · split at h
    · cases h; exact .inr (.inr (.inr ⟨_, rfl⟩))
    · cases h
theorem constInfoE (rep : U → R PStr) : OnlyP (ConstInfoIs rep) (constInfo rep) := by
  intro i r
  unfold ConstInfoIs constInfo
  have hE := constE i
  cases hv : constValue i with
  | error e =>
    refine ⟨fun h => h.1 e ((hE _).2 hv.symm), fun h => ⟨fun e' h' => ?_, fun v h' => ?_⟩⟩
    · have := (hE _).1 h'; rw [hv] at this; cases this; exact h
    · have := (hE _).1 h'; rw [hv] at this; cases this
  | ok v =>
    have h1 : ∀ e, ¬ ConstIs i (.error e) := fun e h => by have := (hE _).1 h; rw [hv] at this; cases this
    have h2 : ∀ v', ConstIs i (.ok v') → v' = v := fun v' h => by have := (hE _).1 h; rw [hv] at this; exact Except.ok.inj this
    have h3 := (hE _).2 hv.symm
    refine Iff.trans (b := _) ⟨fun h => h.2 v h3, fun h => ⟨fun e h' => absurd h' (h1 e), fun v' h' => by rw [h2 v' h']; exact h⟩⟩ ?_
    rcases const_kinds i v hv with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨u, rfl⟩
    · simp [okV, pure, Except.pure, Bind.bind, Except.bind]
    · simp [okV, pure, Except.pure, Bind.bind, Except.bind]
    · simp [okV, pure, Except.pure, Bind.bind, Except.bind]
    · cases hr : rep u with
      | error e => obtain ⟨a, b⟩ := e; simp [hr, okV, pure, Except.pure, Bind.bind, Except.bind]
      | ok s => simp [hr, okV, pure, Except.pure, Bind.bind, Except.bind]
/-- With `get_name` its answer twice, or its exception; else UNKNOWN and no text. -/
def NameInfoIs (i : Option (Int → R PStr) × Int) (r : R (Val U × PStr)) : Prop :=
  (i.1 = none → r = okV .unknown []) ∧ ∀ g, i.1 = some g → (∀ s, g i.2 = .ok s → r = okV (.str s) s) ∧ ∀ e, g i.2 = .error e → r = .error e
theorem nameInfoE : OnlyP (NameInfoIs (U := U)) fun i => nameInfo i.1 i.2 := by
  rintro ⟨g, i⟩ r
  unfold NameInfoIs nameInfo okV
  cases g with
  | none => simp
  | some g => simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']; cases g i <;> simp
/-- The same with a suffix on a text that is not empty. -/
def Named (g : Option (Int → R PStr)) (i : Int) (suffix : PStr) (r : R (Val U × PStr)) : Prop :=
  (g = none → r = okV .unknown []) ∧ ∀ g', g = some g' → (∀ s, g' i = .ok s → r = okV (.str s) (if s = [] then [] else s ++ suffix)) ∧ ∀ e, g' i = .error e → r = .error e
/-- An item of a table by its number: its text, with the argument as the value. -/
def Listed (what : String) (l : List String) (a : Int) (r : R (Val U × PStr)) : Prop := (∀ s, pyIdx what l a = .ok s → r = okV (.int a) (cs s)) ∧ ∀ e, pyIdx what l a = .error e → r = .error e
/-- What `d`, the base of the opcode, makes of the argument `a`. -/
def ArgIs (rep : U → R PStr) (c : Res U) (i : Int × Option Int × Int) (r : R (Val U × PStr)) : Prop := (∀ e, DeoptIs i.1 (.error e) → r = .error e) ∧ ∀ d, DeoptIs i.1 (.ok d) → (i.2.1 = none → r = okV .none []) ∧ ∀ a, i.2.1 = some a →
  (d ∈ [81] → ConstInfoIs rep (d, a, c.consts) r) ∧
  (d ∈ [91] → Named c.name (a / 2) (cs (if a % 2 = 1 then " + NULL" else "")) r) ∧
  (d ∈ [79] → Named c.name (a / 2) (cs (if a % 2 = 1 then " + NULL|self" else "")) r) ∧
  (d ∈ [95] → Named c.name (a / 4) (cs (if a % 2 = 1 then " + NULL|self" else "")) r) ∧
  (d ∈ [72] → Named c.name (a / 4) (cs (if a % 2 = 1 then " + lazy" else if a / 2 % 2 = 1 then " + eager" else "")) r) ∧
  (d ∈ [59, 62, 63, 71, 90, 92, 109, 114, 115, 248] → NameInfoIs (c.name, a) r) ∧
  (d ∈ [66, 68, 74, 75, 76, 99, 100, 101, 102, 105, 236, 247, 257, 258, 259, 260] → ∀ x, TargetIs (i.1, some a, i.2.2) (.ok (some x)) → (∀ l, c.labels.lookup x = some l → r = okV (.int x) (cs (if d = 66 then "from L" else "to L") ++ dec l)) ∧ (c.labels.lookup x = none → r = .error ("AssertionError", ""))) ∧
  (d ∈ [263, 264, 265] → r = .error ("AssertionError", "")) ∧
  (d ∈ [86, 88, 112, 113] → (∀ e, NameInfoIs (U := U) (c.var, a / 16) (.error e) → r = .error e) ∧ ∀ v s, NameInfoIs (U := U) (c.var, a / 16) (.ok (v, s)) →
    (∀ e, NameInfoIs (U := U) (c.var, a % 16) (.error e) → r = .error e) ∧ ∀ v' s', NameInfoIs (U := U) (c.var, a % 16) (.ok (v', s')) → r = okV (.pair v v') (s ++ cs ", " ++ s')) ∧
  (d ∈ [60, 61, 82, 83, 84, 85, 87, 89, 96, 110, 111, 261, 266] → NameInfoIs (c.var, a) r) ∧
  (d ∈ [54] → (∀ s, pyIdx "tuple" ["<", "<=", "==", "!=", ">", ">="] (a / 32) = .ok s → r = okV (.str (cs s)) (if a / 16 % 2 = 1 then cs "bool(" ++ cs s ++ cs ")" else cs s)) ∧ ∀ e, pyIdx "tuple" ["<", "<=", "==", "!=", ">", ">="] (a / 32) = .error e → r = .error e) ∧
  (d ∈ [56] → (a = 0 ∨ a = -4 → r = okV .none []) ∧ (a = 1 ∨ a = -3 → r = okV (.conv 1) (cs "str")) ∧ (a = 2 ∨ a = -2 → r = okV (.conv 2) (cs "repr")) ∧ (a = 3 ∨ a = -1 → r = okV (.conv 3) (cs "ascii")) ∧
    (a < -4 ∨ 3 < a → r = .error ("IndexError", if -2 ^ 63 ≤ a ∧ a < 2 ^ 63 then "tuple index out of range" else "cannot fit 'int' into an index-sized integer"))) ∧
  (d ∈ [107] → r = okV (.int a) (join (cs ", ") ((if a % 2 = 1 then [cs "defaults"] else []) ++ (if a / 2 % 2 = 1 then [cs "kwdefaults"] else []) ++ (if a / 4 % 2 = 1 then [cs "annotations"] else []) ++ (if a / 8 % 2 = 1 then [cs "closure"] else []) ++ (if a / 16 % 2 = 1 then [cs "annotate"] else [])))) ∧
  (d ∈ [42] → Listed "list" Tab.nbOps a r) ∧ (d ∈ [51] → Listed "list" Tab.intrinsic1 a r) ∧ (d ∈ [52] → Listed "list" Tab.intrinsic2 a r) ∧ (d ∈ [94] → Listed "list" Tab.specialMethods a r) ∧
  (d ∈ [80] → (∀ n, pyIdx "list" (List.range 12) a = .ok n → r = okV (.common n) (cs (Tab.common.getD n (false, "")).2)) ∧ ∀ e, pyIdx "list" (List.range 12) a = .error e → r = .error e) ∧
  (d ∈ [73] → r = okV (.int a) (cs (if a = 0 then "is" else "is not"))) ∧ (d ∈ [55] → r = okV (.int a) (cs (if a = 0 then "in" else "not in"))) ∧
  (d ∉ [81, 91, 79, 95, 72, 59, 62, 63, 71, 90, 92, 109, 114, 115, 248, 66, 68, 74, 75, 76, 99, 100, 101, 102, 105, 236, 247, 257, 258, 259, 260, 263, 264, 265, 86, 88, 112, 113, 60, 61, 82, 83, 84, 85, 87, 89, 96, 110, 111, 261, 266, 54, 56, 107, 42, 51, 52, 94, 80, 73, 55] → r = okV (.int a) [])
theorem deopt_err (op : Int) (e : String × String) : DeoptIs op (.error e) ↔ deoptop op = .error e := (deoptE op _).trans eq_comm
theorem deopt_ok (op d : Int) : DeoptIs op (.ok d) ↔ deoptop op = .ok d := (deoptE op _).trans eq_comm
theorem named_iff (g : Option (Int → R PStr)) (i : Int) (s : PStr) (r : R (Val U × PStr)) (f : PStr → PStr) (hf : ∀ t, f t = if t = [] then [] else t ++ s) :
    Named g i s r ↔ r = (do let (v, r) ← nameInfo g i; pure (v, f r)) := by
  unfold Named nameInfo okV
  cases g with
  | none => simp [pure, Except.pure, Bind.bind, Except.bind, hf]
  | some g => simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']; cases g i <;> simp [pure, Except.pure, Bind.bind, Except.bind, hf]
theorem listed_iff (what : String) (l : List String) (a : Int) (r : R (Val U × PStr)) : Listed what l a r ↔ r = (do pure (.int a, cs (← pyIdx what l a))) := by
  unfold Listed okV; cases pyIdx what l a <;> simp [pure, Except.pure, Bind.bind, Except.bind]
theorem resolveE (rep : U → R PStr) (c : Res U) : OnlyP (ArgIs rep c) (resolve rep c) := by
  rintro ⟨op, arg, o⟩ r
  unfold ArgIs resolve; dsimp only
  simp only [deopt_err, deopt_ok]
  cases hd : deoptop op with
  | error e => simp [Bind.bind, Except.bind]
  | ok d =>
  simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq']
  cases arg with
  | none => simp [okV, pure, Except.pure, Bind.bind, Except.bind]
  | some a =>
  simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
  show _ ↔ r = resolveD rep c op d a o
  have F1 : ∀ d ∈ ([81] : List Int), (ConstInfoIs rep (d, a, c.consts) r ↔ r = resolveD rep c op d a o) := by
    simp only [List.mem_singleton, forall_eq]; exact constInfoE rep _ r
  have F2 : ∀ d ∈ ([91] : List Int), (Named c.name (a / 2) (cs (if a % 2 = 1 then " + NULL" else "")) r ↔ r = resolveD rep c op d a o) := by
    simp only [List.mem_singleton, forall_eq]
    refine named_iff _ _ _ r (tag (bit a 0) " + NULL") fun t => ?_
    by_cases h : a % 2 = 1 <;> by_cases h1 : t = [] <;> simp [tag, bit, h, h1, cs]
  have F3 : ∀ d ∈ ([79] : List Int), (Named c.name (a / 2) (cs (if a % 2 = 1 then " + NULL|self" else "")) r ↔ r = resolveD rep c op d a o) := by
    simp only [List.mem_singleton, forall_eq]
    refine named_iff _ _ _ r (tag (bit a 0) " + NULL|self") fun t => ?_
    by_cases h : a % 2 = 1 <;> by_cases h1 : t = [] <;> simp [tag, bit, h, h1, cs]
  have F4 : ∀ d ∈ ([95] : List Int), (Named c.name (a / 4) (cs (if a % 2 = 1 then " + NULL|self" else "")) r ↔ r = resolveD rep c op d a o) := by
    simp only [List.mem_singleton, forall_eq]
    refine named_iff _ _ _ r (tag (bit a 0) " + NULL|self") fun t => ?_
    by_cases h : a % 2 = 1 <;> by_cases h1 : t = [] <;> simp [tag, bit, h, h1, cs]
  have F5 : ∀ d ∈ ([72] : List Int), (Named c.name (a / 4) (cs (if a % 2 = 1 then " + lazy" else if a / 2 % 2 = 1 then " + eager" else "")) r ↔ r = resolveD rep c op d a o) := by
    simp only [List.mem_singleton, forall_eq]
    refine named_iff _ _ _ r (fun r => if bit a 0 ∧ r ≠ [] then r ++ cs " + lazy" else if bit a 1 ∧ r ≠ [] then r ++ cs " + eager" else r) fun t => ?_
    by_cases h : a % 2 = 1 <;> by_cases h2 : a / 2 % 2 = 1 <;> by_cases h1 : t = [] <;> simp [bit, h, h1, h2, cs]
  have F6 : ∀ d ∈ ([59, 62, 63, 71, 90, 92, 109, 114, 115, 248] : List Int), (NameInfoIs (c.name, a) r ↔ r = resolveD rep c op d a o) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact nameInfoE (c.name, a) r
  have F7 : ∀ d ∈ ([66, 68, 74, 75, 76, 99, 100, 101, 102, 105, 236, 247, 257, 258, 259, 260] : List Int), deoptop op = .ok d → ((∀ x, TargetIs (op, some a, o) (.ok (some x)) → (∀ l, c.labels.lookup x = some l → r = okV (.int x) (cs (if d = 66 then "from L" else "to L") ++ dec l)) ∧ (c.labels.lookup x = none → r = .error ("AssertionError", ""))) ↔ r = resolveD rep c op d a o) := by
    intro d hm hd
    have hb : ∃ b ∈ Tab.hasjrel, d = (b : Int) := by
      have : d ∈ Tab.hasjrel.map Int.ofNat := hm
      obtain ⟨b, h1, h2⟩ := List.mem_map.1 this; exact ⟨b, h1, h2.symm⟩
    obtain ⟨b, h1, rfl⟩ := hb
    have hj : ∃ x, offsetFrom op a o = .ok (some x) := ⟨_, jump_yes op b hd h1 (some a) o⟩
    obtain ⟨x, hx⟩ := hj
    have ht : ∀ y, TargetIs (op, some a, o) (.ok (some y)) ↔ y = x := fun y => by
      rw [targetE]; show _ = offsetFrom op a o ↔ _; rw [hx]; simp
    simp only [ht, forall_eq]
    have e : resolveD rep c op (b : Int) a o = match c.labels.lookup x with | none => .error ("AssertionError", "") | some l => okV (.int x) (cs (if (b : Int) = 66 then "from L" else "to L") ++ dec l) := by
      have e0 : resolveD rep c op (b : Int) a o = (do
          let v ← offsetFrom op a o
          match c.label v with
          | none => .error ("AssertionError", "")
          | some l => pure (match v with | some v => .int v | none => .none, cs (if (b : Int) = Tab.END_ASYNC_FOR then "from" else "to") ++ cs " L" ++ dec l)) := by
        revert hm
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> rw [h] <;> rfl
      rw [e0, hx]; show (match c.labels.lookup x with | none => _ | some l => _) = _
      cases c.labels.lookup x with
      | none => rfl
      | some l => show Except.ok _ = Except.ok _
                  by_cases h : (b : Int) = 66 <;> simp [h, Tab.END_ASYNC_FOR, cs]
    rw [e]; cases c.labels.lookup x <;> simp
  have F8 : ∀ d ∈ ([263, 264, 265] : List Int), deoptop op = .ok d → (r = .error ("AssertionError", "") ↔ r = resolveD rep c op d a o) := by
    intro d hm hd
    have hj : offsetFrom op a o = .ok none := jump_no op d hd (fun b hb h => by
      rw [h] at hm; clear h; revert hm; revert hb; revert b; decide) (some a) o
    have e : resolveD rep c op d a o = .error ("AssertionError", "") := by
      have e0 : resolveD rep c op d a o = (do
          let v ← offsetFrom op a o
          match c.label v with
          | none => .error ("AssertionError", "")
          | some l => pure (match v with | some v => .int v | none => .none, cs (if d = Tab.END_ASYNC_FOR then "from" else "to") ++ cs " L" ++ dec l)) := by
        revert hm
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h) <;> rw [h] <;> rfl
      rw [e0, hj]; rfl
    rw [e]
  have F9 : ∀ d ∈ ([86, 88, 112, 113] : List Int), (((∀ e, NameInfoIs (U := U) (c.var, a / 16) (.error e) → r = .error e) ∧ ∀ v s, NameInfoIs (U := U) (c.var, a / 16) (.ok (v, s)) →
    (∀ e, NameInfoIs (U := U) (c.var, a % 16) (.error e) → r = .error e) ∧ ∀ v' s', NameInfoIs (U := U) (c.var, a % 16) (.ok (v', s')) → r = okV (.pair v v') (s ++ cs ", " ++ s')) ↔ r = resolveD rep c op d a o) := by
    have k : ∀ d ∈ ([86, 88, 112, 113] : List Int), resolveD rep c op d a o = (do
        let (v1, r1) ← nameInfo c.var (a / 16)
        let (v2, r2) ← nameInfo c.var (a % 16)
        pure (.pair v1 v2, r1 ++ cs ", " ++ r2)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
    intro d hm; rw [k d hm]
    simp only [nameInfoE _ _]
    cases nameInfo (U := U) c.var (a / 16) with
    | error e => simp [Bind.bind, Except.bind]
    | ok p => obtain ⟨v, s⟩ := p
              cases nameInfo (U := U) c.var (a % 16) with
              | error e => simp [Bind.bind, Except.bind]
              | ok p => obtain ⟨v', s'⟩ := p; simp [Bind.bind, Except.bind, okV, pure, Except.pure]
  have F10 : ∀ d ∈ ([60, 61, 82, 83, 84, 85, 87, 89, 96, 110, 111, 261, 266] : List Int), (NameInfoIs (c.var, a) r ↔ r = resolveD rep c op d a o) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact nameInfoE (c.var, a) r
  have F11 : ∀ d ∈ ([54] : List Int), (((∀ s, pyIdx "tuple" ["<", "<=", "==", "!=", ">", ">="] (a / 32) = .ok s → r = okV (.str (cs s)) (if a / 16 % 2 = 1 then cs "bool(" ++ cs s ++ cs ")" else cs s)) ∧ ∀ e, pyIdx "tuple" ["<", "<=", "==", "!=", ">", ">="] (a / 32) = .error e → r = .error e) ↔ r = resolveD rep c op d a o) := by
    simp only [List.mem_singleton, forall_eq]
    show _ ↔ r = (do let s ← pyIdx "tuple" ["<", "<=", "==", "!=", ">", ">="] (a / 32); pure (.str (cs s), if bit a 4 then cs "bool(" ++ cs s ++ cs ")" else cs s))
    cases pyIdx "tuple" ["<", "<=", "==", "!=", ">", ">="] (a / 32) <;> simp [Bind.bind, Except.bind, okV, pure, Except.pure, bit]
  have F12 : ∀ d ∈ ([56] : List Int), (((a = 0 ∨ a = -4 → r = okV .none []) ∧ (a = 1 ∨ a = -3 → r = okV (.conv 1) (cs "str")) ∧ (a = 2 ∨ a = -2 → r = okV (.conv 2) (cs "repr")) ∧ (a = 3 ∨ a = -1 → r = okV (.conv 3) (cs "ascii")) ∧
    (a < -4 ∨ 3 < a → r = .error ("IndexError", if -2 ^ 63 ≤ a ∧ a < 2 ^ 63 then "tuple index out of range" else "cannot fit 'int' into an index-sized integer"))) ↔ r = resolveD rep c op d a o) := by
    simp only [List.mem_singleton, forall_eq]
    show _ ↔ r = (do let n ← pyIdx "tuple" [0, 1, 2, 3] a; let s ← pyIdx "tuple" ["", "str", "repr", "ascii"] a; pure (if n = 0 then .none else .conv n, cs s))
    by_cases h : a < -4 ∨ 3 < a
    · rw [idx_err "tuple" [0, 1, 2, 3] a (by simp; omega)]
      refine ⟨fun k => k.2.2.2.2 h, fun e => ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => e⟩⟩
    · have : a = 0 ∨ a = -4 ∨ a = 1 ∨ a = -3 ∨ a = 2 ∨ a = -2 ∨ a = 3 ∨ a = -1 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> rfl
  have F13 : ∀ d ∈ ([107] : List Int), (r = okV (.int a) (join (cs ", ") ((if a % 2 = 1 then [cs "defaults"] else []) ++ (if a / 2 % 2 = 1 then [cs "kwdefaults"] else []) ++ (if a / 4 % 2 = 1 then [cs "annotations"] else []) ++ (if a / 8 % 2 = 1 then [cs "closure"] else []) ++ (if a / 16 % 2 = 1 then [cs "annotate"] else []))) ↔ r = resolveD rep c op d a o) := by
    simp only [List.mem_singleton, forall_eq]
    have e : ((attrFlags.zipIdx).filter fun p => bit a p.2).map (fun p => cs p.1) = (if a % 2 = 1 then [cs "defaults"] else []) ++ (if a / 2 % 2 = 1 then [cs "kwdefaults"] else []) ++ (if a / 4 % 2 = 1 then [cs "annotations"] else []) ++ (if a / 8 % 2 = 1 then [cs "closure"] else []) ++ (if a / 16 % 2 = 1 then [cs "annotate"] else []) := by
      by_cases h0 : a % 2 = 1 <;> by_cases h1 : a / 2 % 2 = 1 <;> by_cases h2 : a / 4 % 2 = 1 <;> by_cases h3 : a / 8 % 2 = 1 <;> by_cases h4 : a / 16 % 2 = 1 <;> simp [attrFlags, bit, h0, h1, h2, h3, h4]
    rw [← e]; exact Iff.rfl
  have F14 : ∀ d ∈ ([42] : List Int), (Listed "list" Tab.nbOps a r ↔ r = resolveD rep c op d a o) := by simp only [List.mem_singleton, forall_eq]; exact listed_iff _ _ _ _
  have F15 : ∀ d ∈ ([51] : List Int), (Listed "list" Tab.intrinsic1 a r ↔ r = resolveD rep c op d a o) := by simp only [List.mem_singleton, forall_eq]; exact listed_iff _ _ _ _
  have F16 : ∀ d ∈ ([52] : List Int), (Listed "list" Tab.intrinsic2 a r ↔ r = resolveD rep c op d a o) := by simp only [List.mem_singleton, forall_eq]; exact listed_iff _ _ _ _
  have F17 : ∀ d ∈ ([94] : List Int), (Listed "list" Tab.specialMethods a r ↔ r = resolveD rep c op d a o) := by simp only [List.mem_singleton, forall_eq]; exact listed_iff _ _ _ _
  have F18 : ∀ d ∈ ([80] : List Int), (((∀ n, pyIdx "list" (List.range 12) a = .ok n → r = okV (.common n) (cs (Tab.common.getD n (false, "")).2)) ∧ ∀ e, pyIdx "list" (List.range 12) a = .error e → r = .error e) ↔ r = resolveD rep c op d a o) := by
    simp only [List.mem_singleton, forall_eq]
    show _ ↔ r = (do let n ← pyIdx "list" (List.range 12) a; pure (.common n, cs (Tab.common.getD n (false, "")).2))
    cases pyIdx "list" (List.range 12) a <;> simp [Bind.bind, Except.bind, okV, pure, Except.pure]
  have F19 : ∀ d ∈ ([73] : List Int), (r = okV (.int a) (cs (if a = 0 then "is" else "is not")) ↔ r = resolveD rep c op d a o) := by
    simp only [List.mem_singleton, forall_eq]; show _ ↔ r = okV (.int a) (cs (if a ≠ 0 then "is not" else "is")); by_cases h : a = 0 <;> simp [h]
  have F20 : ∀ d ∈ ([55] : List Int), (r = okV (.int a) (cs (if a = 0 then "in" else "not in")) ↔ r = resolveD rep c op d a o) := by
    simp only [List.mem_singleton, forall_eq]; show _ ↔ r = okV (.int a) (cs (if a ≠ 0 then "not in" else "in")); by_cases h : a = 0 <;> simp [h]
  have F21 : d ∉ ([81, 91, 79, 95, 72, 59, 62, 63, 71, 90, 92, 109, 114, 115, 248, 66, 68, 74, 75, 76, 99, 100, 101, 102, 105, 236, 247, 257, 258, 259, 260, 263, 264, 265, 86, 88, 112, 113, 60, 61, 82, 83, 84, 85, 87, 89, 96, 110, 111, 261, 266, 54, 56, 107, 42, 51, 52, 94, 80, 73, 55] : List Int) → (r = okV (.int a) [] ↔ r = resolveD rep c op d a o) := by
    intro h
    have n : ∀ l : List Nat, (∀ x ∈ l.map Int.ofNat, x ∈ ([81, 91, 79, 95, 72, 59, 62, 63, 71, 90, 92, 109, 114, 115, 248, 66, 68, 74, 75, 76, 99, 100, 101, 102, 105, 236, 247, 257, 258, 259, 260, 263, 264, 265, 86, 88, 112, 113, 60, 61, 82, 83, 84, 85, 87, 89, 96, 110, 111, 261, 266, 54, 56, 107, 42, 51, 52, 94, 80, 73, 55] : List Int)) → d ∉ l.map Int.ofNat := fun l hl hx => h (hl d hx)
    have m : ∀ x : Nat, (x : Int) ∈ ([81, 91, 79, 95, 72, 59, 62, 63, 71, 90, 92, 109, 114, 115, 248, 66, 68, 74, 75, 76, 99, 100, 101, 102, 105, 236, 247, 257, 258, 259, 260, 263, 264, 265, 86, 88, 112, 113, 60, 61, 82, 83, 84, 85, 87, 89, 96, 110, 111, 261, 266, 54, 56, 107, 42, 51, 52, 94, 80, 73, 55] : List Int) → d ≠ (x : Int) := fun x hx he => h (he ▸ hx)
    unfold resolveD
    simp only [n Tab.hasconst (by decide), n Tab.hasname (by decide), n Tab.hasjump (by decide), n Tab.hasexc (by decide), n [Tab.LOAD_FAST_LOAD_FAST, Tab.LOAD_FAST_BORROW_LOAD_FAST_BORROW, Tab.STORE_FAST_LOAD_FAST, Tab.STORE_FAST_STORE_FAST] (by decide), n Tab.haslocal (by decide), n Tab.hasfree (by decide), n Tab.hascompare (by decide),
      m Tab.CONVERT_VALUE (by decide), m Tab.SET_FUNCTION_ATTRIBUTE (by decide), m Tab.BINARY_OP (by decide), m Tab.CALL_INTRINSIC_1 (by decide), m Tab.CALL_INTRINSIC_2 (by decide), m Tab.LOAD_COMMON_CONSTANT (by decide), m Tab.LOAD_SPECIAL (by decide), m Tab.IS_OP (by decide), m Tab.CONTAINS_OP (by decide), or_self, ite_false]
    exact Iff.rfl
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩
    by_cases hx : d ∈ ([81, 91, 79, 95, 72, 59, 62, 63, 71, 90, 92, 109, 114, 115, 248, 66, 68, 74, 75, 76, 99, 100, 101, 102, 105, 236, 247, 257, 258, 259, 260, 263, 264, 265, 86, 88, 112, 113, 60, 61, 82, 83, 84, 85, 87, 89, 96, 110, 111, 261, 266, 54, 56, 107, 42, 51, 52, 94, 80, 73, 55] : List Int)
    · have hx : d ∈ (([81] : List Int) ++ ([91] ++ ([79] ++ ([95] ++ ([72] ++ ([59, 62, 63, 71, 90, 92, 109, 114, 115, 248] ++ ([66, 68, 74, 75, 76, 99, 100, 101, 102, 105, 236, 247, 257, 258, 259, 260] ++ ([263, 264, 265] ++ ([86, 88, 112, 113] ++ ([60, 61, 82, 83, 84, 85, 87, 89, 96, 110, 111, 261, 266] ++ ([54] ++ ([56] ++ ([107] ++ ([42] ++ ([51] ++ ([52] ++ ([94] ++ ([80] ++ ([73] ++ [55]))))))))))))))))))) := hx
      rcases List.mem_append.1 hx with hx | hx
      · exact (F1 d hx).1 (h1 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F2 d hx).1 (h2 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F3 d hx).1 (h3 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F4 d hx).1 (h4 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F5 d hx).1 (h5 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F6 d hx).1 (h6 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F7 d hx hd).1 (h7 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F8 d hx hd).1 (h8 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F9 d hx).1 (h9 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F10 d hx).1 (h10 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F11 d hx).1 (h11 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F12 d hx).1 (h12 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F13 d hx).1 (h13 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F14 d hx).1 (h14 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F15 d hx).1 (h15 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F16 d hx).1 (h16 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F17 d hx).1 (h17 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F18 d hx).1 (h18 hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact (F19 d hx).1 (h19 hx)
      · exact (F20 d hx).1 (h20 hx)
    · exact (F21 hx).1 (h21 hx)
  · intro e
    exact ⟨fun h => (F1 d h).2 e, fun h => (F2 d h).2 e, fun h => (F3 d h).2 e, fun h => (F4 d h).2 e, fun h => (F5 d h).2 e, fun h => (F6 d h).2 e, fun h => (F7 d h hd).2 e, fun h => (F8 d h hd).2 e, fun h => (F9 d h).2 e, fun h => (F10 d h).2 e, fun h => (F11 d h).2 e,
      fun h => (F12 d h).2 e, fun h => (F13 d h).2 e, fun h => (F14 d h).2 e, fun h => (F15 d h).2 e, fun h => (F16 d h).2 e, fun h => (F17 d h).2 e, fun h => (F18 d h).2 e, fun h => (F19 d h).2 e, fun h => (F20 d h).2 e, fun h => (F21 h).2 e⟩
end PyLean.CoreLibs.DisMod
