import PyLean.CoreLibs.TypingMod.Rows18

/-! The objects of Lib/annotationlib.py: values, syntax trees, and the shared slots of ForwardRef and _Stringifier. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)
export PyLean.CoreLibs.TypingMod (Er R Dict dset tErr okB After after_iff)

/-- A constant: None, a bool, an int, a float or a complex by its repr, a str, bytes, `...`. -/
inductive K where
  | none | bool (b : Bool) | int (i : Int) | num (text : PStr) | str (s : PStr) | bytes (l : List Nat) | ell
  deriving DecidableEq, Repr
/-- `other is None or type(other) in (str, int, float, bool, complex)`, :409-410. -/
def K.simple : K → Bool
  | .bytes _ | .ell => false
  | _ => true
/-- A value. `st n` is the object `n` of the heap, a _Stringifier or a ForwardRef; `itp` a string.templatelib.Interpolation with its value, its expression, its conversion (a character) and its format; `tmpl` a Template, whose items are texts and interpolations; `obj n` any other object. -/
inductive V where
  | k (c : K)
  | st (n : Nat)
  | dict (l : List (V × V))
  | list (l : List V)
  | tup (l : List V)
  | set (l : List V)
  | slice (a b c : V)
  | itp (value : V) (expr : PStr) (conv : Option Nat) (spec : PStr)
  | tmpl (l : List V)
  | obj (n : Nat)
/-- A syntax tree. A node has the class and the fields in the order of `_fields`; a field that is left out is None, an empty list or Load(), as the constructors of ast do it. -/
inductive A where
  | node (c : String) (fs : List A)
  | seq (l : List A)
  | id (s : PStr)
  | lit (v : V)
  | int (i : Int)
  | nul

mutual
def decV : (a b : V) → Decidable (a = b)
  | .k a, .k b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (V.k.inj e)
  | .st a, .st b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (V.st.inj e)
  | .obj a, .obj b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (V.obj.inj e)
  | .dict a, .dict b => match decD a b with | isTrue h => isTrue (by rw [h]) | isFalse h => isFalse fun e => h (V.dict.inj e)
  | .list a, .list b => match decVs a b with | isTrue h => isTrue (by rw [h]) | isFalse h => isFalse fun e => h (V.list.inj e)
  | .tup a, .tup b => match decVs a b with | isTrue h => isTrue (by rw [h]) | isFalse h => isFalse fun e => h (V.tup.inj e)
  | .set a, .set b => match decVs a b with | isTrue h => isTrue (by rw [h]) | isFalse h => isFalse fun e => h (V.set.inj e)
  | .tmpl a, .tmpl b => match decVs a b with | isTrue h => isTrue (by rw [h]) | isFalse h => isFalse fun e => h (V.tmpl.inj e)
  | .slice a b c, .slice a' b' c' => match decV a a', decV b b', decV c c' with
    | isTrue h, isTrue h', isTrue h'' => isTrue (by rw [h, h', h''])
    | isFalse h, _, _ => isFalse fun e => h (V.slice.inj e).1
    | _, isFalse h, _ => isFalse fun e => h (V.slice.inj e).2.1
    | _, _, isFalse h => isFalse fun e => h (V.slice.inj e).2.2
  | .itp v e c s, .itp v' e' c' s' => match decV v v' with
    | isFalse h => isFalse fun e => h (V.itp.inj e).1
    | isTrue h => if h' : e = e' ∧ c = c' ∧ s = s' then isTrue (by rw [h, h'.1, h'.2.1, h'.2.2]) else isFalse fun e => h' (V.itp.inj e).2
  | .k _, .st _ | .k _, .dict _ | .k _, .list _ | .k _, .tup _ | .k _, .set _ | .k _, .slice .. | .k _, .itp .. | .k _, .tmpl _ | .k _, .obj _ => isFalse nofun
  | .st _, .k _ | .st _, .dict _ | .st _, .list _ | .st _, .tup _ | .st _, .set _ | .st _, .slice .. | .st _, .itp .. | .st _, .tmpl _ | .st _, .obj _ => isFalse nofun
  | .dict _, .k _ | .dict _, .st _ | .dict _, .list _ | .dict _, .tup _ | .dict _, .set _ | .dict _, .slice .. | .dict _, .itp .. | .dict _, .tmpl _ | .dict _, .obj _ => isFalse nofun
  | .list _, .k _ | .list _, .st _ | .list _, .dict _ | .list _, .tup _ | .list _, .set _ | .list _, .slice .. | .list _, .itp .. | .list _, .tmpl _ | .list _, .obj _ => isFalse nofun
  | .tup _, .k _ | .tup _, .st _ | .tup _, .dict _ | .tup _, .list _ | .tup _, .set _ | .tup _, .slice .. | .tup _, .itp .. | .tup _, .tmpl _ | .tup _, .obj _ => isFalse nofun
  | .set _, .k _ | .set _, .st _ | .set _, .dict _ | .set _, .list _ | .set _, .tup _ | .set _, .slice .. | .set _, .itp .. | .set _, .tmpl _ | .set _, .obj _ => isFalse nofun
  | .slice .., .k _ | .slice .., .st _ | .slice .., .dict _ | .slice .., .list _ | .slice .., .tup _ | .slice .., .set _ | .slice .., .itp .. | .slice .., .tmpl _ | .slice .., .obj _ => isFalse nofun
  | .itp .., .k _ | .itp .., .st _ | .itp .., .dict _ | .itp .., .list _ | .itp .., .tup _ | .itp .., .set _ | .itp .., .slice .. | .itp .., .tmpl _ | .itp .., .obj _ => isFalse nofun
  | .tmpl _, .k _ | .tmpl _, .st _ | .tmpl _, .dict _ | .tmpl _, .list _ | .tmpl _, .tup _ | .tmpl _, .set _ | .tmpl _, .slice .. | .tmpl _, .itp .. | .tmpl _, .obj _ => isFalse nofun
  | .obj _, .k _ | .obj _, .st _ | .obj _, .dict _ | .obj _, .list _ | .obj _, .tup _ | .obj _, .set _ | .obj _, .slice .. | .obj _, .itp .. | .obj _, .tmpl _ => isFalse nofun
def decVs : (a b : List V) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse nofun
  | a :: l, b :: m => match decV a b, decVs l m with
    | isTrue h, isTrue h' => isTrue (by rw [h, h'])
    | isFalse h, _ => isFalse fun e => h (List.cons.inj e).1
    | _, isFalse h => isFalse fun e => h (List.cons.inj e).2
def decD : (a b : List (V × V)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse nofun
  | (a, a') :: l, (b, b') :: m => match decV a b, decV a' b', decD l m with
    | isTrue h, isTrue h', isTrue h'' => isTrue (by rw [h, h', h''])
    | isFalse h, _, _ => isFalse fun e => h (Prod.mk.inj (List.cons.inj e).1).1
    | _, isFalse h, _ => isFalse fun e => h (Prod.mk.inj (List.cons.inj e).1).2
    | _, _, isFalse h => isFalse fun e => h (List.cons.inj e).2
end
instance : DecidableEq V := decV
mutual
def decA : (a b : A) → Decidable (a = b)
  | .node c l, .node c' l' => if h : c = c' then match decAs l l' with
      | isTrue h' => isTrue (by rw [h, h'])
      | isFalse h' => isFalse fun e => h' (A.node.inj e).2
    else isFalse fun e => h (A.node.inj e).1
  | .seq a, .seq b => match decAs a b with | isTrue h => isTrue (by rw [h]) | isFalse h => isFalse fun e => h (A.seq.inj e)
  | .id a, .id b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (A.id.inj e)
  | .lit a, .lit b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (A.lit.inj e)
  | .int a, .int b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (A.int.inj e)
  | .nul, .nul => isTrue rfl
  | .node .., .seq _ | .node .., .id _ | .node .., .lit _ | .node .., .int _ | .node .., .nul => isFalse nofun
  | .seq _, .node .. | .seq _, .id _ | .seq _, .lit _ | .seq _, .int _ | .seq _, .nul => isFalse nofun
  | .id _, .node .. | .id _, .seq _ | .id _, .lit _ | .id _, .int _ | .id _, .nul => isFalse nofun
  | .lit _, .node .. | .lit _, .seq _ | .lit _, .id _ | .lit _, .int _ | .lit _, .nul => isFalse nofun
  | .int _, .node .. | .int _, .seq _ | .int _, .id _ | .int _, .lit _ | .int _, .nul => isFalse nofun
  | .nul, .node .. | .nul, .seq _ | .nul, .id _ | .nul, .lit _ | .nul, .int _ => isFalse nofun
def decAs : (a b : List A) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse nofun
  | a :: l, b :: m => match decA a b, decAs l m with
    | isTrue h, isTrue h' => isTrue (by rw [h, h'])
    | isFalse h, _ => isFalse fun e => h (List.cons.inj e).1
    | _, isFalse h => isFalse fun e => h (List.cons.inj e).2
end
instance : DecidableEq A := decA

/-! ### Nodes -/

abbrev load : A := .node "Load" []
abbrev aName (s : PStr) : A := .node "Name" [.id s, load]
abbrev aConst (v : V) : A := .node "Constant" [.lit v, .nul]
abbrev aStr (s : PStr) : A := aConst (.k (.str s))
abbrev aCall (f : A) (args kws : List A) : A := .node "Call" [f, .seq args, .seq kws]
abbrev aKw (k : PStr) (v : A) : A := .node "keyword" [.id k, v]
abbrev aAttr (v : A) (a : PStr) : A := .node "Attribute" [v, .id a, load]
abbrev aSub (v i : A) : A := .node "Subscript" [v, i, load]
abbrev aStar (v : A) : A := .node "Starred" [v, load]
abbrev aBin (l : A) (op : String) (r : A) : A := .node "BinOp" [l, .node op [], r]
abbrev aUn (op : String) (v : A) : A := .node "UnaryOp" [.node op [], v]
abbrev aCmp (l : A) (op : String) (r : A) : A := .node "Compare" [l, .seq [.node op []], .seq [r]]
abbrev aList (l : List A) : A := .node "List" [.seq l, load]
abbrev aTup (l : List A) : A := .node "Tuple" [.seq l, load]
abbrev aSet (l : List A) : A := .node "Set" [.seq l]
abbrev aDict (k v : List A) : A := .node "Dict" [.seq k, .seq v]
abbrev aSlice (a b c : A) : A := .node "Slice" [a, b, c]

/-! ### ForwardRef and _Stringifier -/

/-- `__ast_node__`: None, a str for a single name, or a tree. -/
inductive Nd where
  | none | name (s : PStr) | ast (a : A)
  deriving DecidableEq
/-- `__cell__`: None, a cell, or a dict of cells; a cell by its identity. -/
inductive Cell where
  | none | cell (n : Nat) | dict (l : List (PStr × Nat))
  deriving DecidableEq
abbrev Names := List (PStr × V)
/-- The slots `_SLOTS` but `__weakref__`, and the class. A dict, an owner and a `_StringifierDict` are numbers. `code` is the number of a code object. -/
structure Fr where
  /-- `__class__` is ForwardRef, and else _Stringifier. -/
  isRef : Bool
  arg : Option PStr := none
  isArg : V := .k (.bool false)
  isClass : V := .k (.bool false)
  module : V := .k .none
  code : Option Nat := none
  node : Nd := .none
  globals : Option Nat := none
  extra : Option Names := none
  cell : Cell := .none
  owner : Option Nat := none
  sd : Option Nat := none
  cache : Option PStr := none
  deriving DecidableEq
/-- `_StringifierDict`: its own items, `namespace`, the arguments, the stringifiers that were made, and `next_id`. -/
structure SD where
  items : Names
  ns : Names
  globals : Option Nat
  owner : Option Nat
  isClass : V
  made : List Nat
  nextId : Nat
  format : Nat
  deriving DecidableEq
/-- The heap: the objects `V.st`, and the objects `_StringifierDict`. -/
structure St where
  frs : List Fr
  sds : List SD
  deriving DecidableEq
def St.fr (s : St) (i : Nat) : Fr := s.frs.getD i { isRef := false }
def St.sd (s : St) (i : Nat) : SD := s.sds.getD i ⟨[], [], none, none, .k .none, [], 1, 1⟩
def St.setFr (s : St) (i : Nat) (f : Fr) : St := { s with frs := s.frs.set i f }
def St.setSd (s : St) (i : Nat) (d : SD) : St := { s with sds := s.sds.set i d }
/-- One more object, with the next number. -/
def St.add (s : St) (f : Fr) : St := { s with frs := s.frs ++ [f] }
/-- The `_StringifierDict` of the object `i`. -/
def St.dictOf (s : St) (i : Nat) : Nat := (s.fr i).sd.getD 0

/-- What is outside: `ast.parse('(' + text + ')', mode='eval').body`, without locations; `ast.unparse`, which writes a constant by its repr; `repr`. The heap is that of the call. -/
structure Env where
  parse : PStr → R A
  unparse : St → A → R PStr
  repr : St → V → R PStr

instance {α : Type} [DecidableEq α] : DecidableEq (R α)
  | .ok a, .ok b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ | .error _, .ok _ => isFalse nofun

/-! ### Steps: an outcome and the state after it -/

def M (σ α : Type) : Type := σ → R α × σ
instance {σ : Type} : Monad (M σ) where
  pure a s := (.ok a, s)
  bind m f s := match m s with
    | (.ok a, s') => f a s'
    | (.error e, s') => (.error e, s')
theorem bind_eq {σ α β : Type} (m : M σ α) (f : α → M σ β) (s : σ) : (m >>= f) s = match m s with | (.ok a, s') => f a s' | (.error e, s') => (.error e, s') := rfl
theorem bind_ok {σ α β : Type} {m : M σ α} {f : α → M σ β} {s s' : σ} {a : α} (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by rw [bind_eq, h]
theorem bind_err {σ α β : Type} {m : M σ α} {f : α → M σ β} {s s' : σ} {e : Er} (h : m s = (.error e, s')) : (m >>= f) s = (.error e, s') := by rw [bind_eq, h]
theorem bindA {σ α β γ : Type} (m : M σ α) (f : α → M σ β) (g : β → M σ γ) : ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s; rw [bind_eq, bind_eq, bind_eq]; rcases m s with ⟨e | a, s'⟩ <;> dsimp only; rw [bind_eq]
theorem pureB {σ α β : Type} (a : α) (f : α → M σ β) : (pure a >>= f) = f a := rfl
def lift {σ α : Type} (r : R α) : M σ α := fun s => (r, s)
/-- An exception is the outcome, with the state it leaves; or else `k` holds of the value and the state. -/
def Then {σ α β : Type} (m : R α × σ) (r : R β × σ) (k : α → σ → Prop) : Prop := (∀ e, m.1 = .error e → r = (.error e, m.2)) ∧ ∀ a, m.1 = .ok a → k a m.2
theorem then_iff {σ α β : Type} (m : M σ α) (f : α → M σ β) (s : σ) (r : R β × σ) : Then (m s) r (fun a s' => r = f a s') ↔ r = (m >>= f) s := by
  show _ ↔ r = match m s with | (.ok a, s') => f a s' | (.error e, s') => (.error e, s')
  unfold Then; rcases m s with ⟨a | a, s'⟩ <;> simp
theorem then_congr {σ α β : Type} {m : R α × σ} {r : R β × σ} {k k' : α → σ → Prop} (h : ∀ a s, k a s ↔ k' a s) : Then m r k ↔ Then m r k' := and_congr_right fun _ => forall_congr' fun a => imp_congr_right fun _ => h a _
end PyLean.CoreLibs.AnnotLib
