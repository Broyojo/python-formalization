import PyLean.TextLibs.Pm.WebWrong

/-! Lib/sysconfig/__init__.py: what the functions share, attributes of sys, dicts with a number, the format of a path, and the first functions -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
/-! ### The module sys, and names that a system may not have -/
def noAttr (m n : String) : X := builtinX "AttributeError" [] (cs ("module '" ++ m ++ "' has no attribute '" ++ n ++ "'"))
/-- `sys.n` -/
def sysA (n : String) : M V := fun _ s => match s.attrs (cs ("sys." ++ n)) with | some v => (.ok v, s) | none => (.error (noAttr "sys" n), s)
def SysA {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := OnSome (s.attrs (cs ("sys." ++ n))) K (y = (.error (builtinX "AttributeError" [] (cs ("module '" ++ "sys" ++ "' has no attribute '" ++ n ++ "'"))), s))
theorem sysA_iff {β : Type} {n : String} {w : World} {s : S} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : SysA s n y K ↔ y = Then (sysA n w s) k := by
  refine (optR_iff (p := fun v => k v s) (q := (.error (noAttr "sys" n), s)) h Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold sysA; cases s.attrs (cs ("sys." ++ n)) <;> rfl
/-- `getattr(o, n, d)` for a name of the state -/
def attrOr (n : String) (d : V) : M V := fun _ s => (.ok ((s.attrs (cs n)).getD d), s)
def AttrOr (n : String) (d : V) (_ : World) (s : S) (y : R V) : Prop := OnSome (s.attrs (cs n)) (fun v => y = (.ok v, s)) (y = (.ok d, s))
theorem attrOr_iff {n d w s y} : AttrOr n d w s y ↔ y = attrOr n d w s := by
  unfold AttrOr attrOr; cases s.attrs (cs n) with
  | some v => exact ⟨fun q => q.1 v rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- `hasattr(o, n)` for a name of the state -/
def hasA (n : String) : M V := fun _ s => (.ok (.bool (s.attrs (cs n)).isSome), s)
def HasA (n : String) (_ : World) (s : S) (y : R V) : Prop := ((∃ v, s.attrs (cs n) = some v) → y = (.ok (.bool true), s)) ∧ (s.attrs (cs n) = none → y = (.ok (.bool false), s))
theorem hasA_iff {n w s y} : HasA n w s y ↔ y = hasA n w s := by unfold HasA hasA; cases s.attrs (cs n) <;> simp
/-- `a != b`; an object on one side is asked. -/
def neV (a b : V) : M V := if known a = true ∧ known b = true then return .bool (!Dt.Ut.keyEq a b) else call "!=" [a, b]
def NeV (a b : V) (w : World) (s : S) (y : R V) : Prop := (known a = true ∧ known b = true → (Dt.Ut.KeyEq a b → y = (.ok (.bool false), s)) ∧ (¬Dt.Ut.KeyEq a b → y = (.ok (.bool true), s))) ∧ (¬(known a = true ∧ known b = true) → y = w.ask "!=" [a, b] s)
theorem neV_iff {a b w s y} : NeV a b w s y ↔ y = neV a b w s := by
  unfold neV; rw [ite_run]
  refine if_iff ?_ Iff.rfl
  simp only [Dt.Ut.keyEq_iff]
  cases Dt.Ut.keyEq a b <;> simp [pure_run]

/-! ### Dicts. One that is changed, or whose identity counts, has a number (Sx/Xml.lean), and the state what it holds; another is a value. -/
def pairsAt (d : V) (s : S) : Option (List (V × V)) := match refOf d with | some i => (s.attrs (place i)).bind pairsOf | none => pairsOf d
def onPairs {β : Type} (d : V) (f : List (V × V) → M β) (g : M β) : M β := fun w s => match pairsAt d s with | some l => f l w s | none => g w s
def OnPairs (d : V) (s : S) (F : List (V × V) → Prop) (G : Prop) : Prop := OnSome (pairsAt d s) F G
theorem onPairs_iff {β : Type} {d w s} {y : R β} {F : List (V × V) → Prop} {G : Prop} {f : List (V × V) → M β} {g : M β} (h1 : ∀ l, F l ↔ y = f l w s) (h2 : G ↔ y = g w s) : OnPairs d s F G ↔ y = onPairs d f g w s := by
  refine (optR_iff (p := fun l => f l w s) (q := g w s) h1 h2).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold onPairs; cases pairsAt d s <;> rfl
/-- What a dict has under k, or d; or a KeyError; or whether it has k; and k with v put into it -/
def lookD (k : V) (l : List (V × V)) (d : V) : M V := fun _ s => (.ok ((findBy (sameKey s k) l).getD d), s)
def LookD (k : V) (l : List (V × V)) (d : V) (_ : World) (s : S) (y : R V) : Prop := FindBy (SameKey s k) l (fun v => y = (.ok v, s)) (y = (.ok d, s))
theorem lookD_iff {k l d w s y} : LookD k l d w s y ↔ y = lookD k l d w s := by
  refine (findBy_iff sameKey_iff (p := fun v => (.ok v, s)) (q := (.ok d, s)) (fun _ => Iff.rfl) Iff.rfl l).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold lookD; cases findBy (sameKey s k) l <;> rfl
def lookK (k : V) (l : List (V × V)) : M V := fun w s => match findBy (sameKey s k) l with | some v => (.ok v, s) | none => noKey k w s
def LookK (k : V) (l : List (V × V)) (_ : World) (s : S) (y : R V) : Prop := FindBy (SameKey s k) l (fun v => y = (.ok v, s)) (NoKey k s y)
theorem lookK_iff {k l w s y} : LookK k l w s y ↔ y = lookK k l w s := (findBy_iff sameKey_iff (p := fun v => (.ok v, s)) (q := noKey k w s) (fun _ => Iff.rfl) Iff.rfl l).trans (iff_of_eq (congrArg (y = ·) (by unfold lookK; cases findBy (sameKey s k) l <;> rfl)))
def inK (k : V) (l : List (V × V)) : M V := fun _ s => (.ok (.bool (findBy (sameKey s k) l).isSome), s)
def InK (k : V) (l : List (V × V)) (_ : World) (s : S) (y : R V) : Prop := FindBy (SameKey s k) l (fun _ => y = (.ok (.bool true), s)) (y = (.ok (.bool false), s))
theorem inK_iff {k l w s y} : InK k l w s y ↔ y = inK k l w s := by
  refine (findBy_iff sameKey_iff (p := fun _ => (.ok (.bool true), s)) (q := (.ok (.bool false), s)) (fun _ => Iff.rfl) Iff.rfl l).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold inK; cases findBy (sameKey s k) l <;> rfl
def storeK (d k v : V) (l : List (V × V)) : M V := fun w s => writeTo d (dictV (storeBy (sameKey s k) k v l)) w s
def StoreK (d k v : V) (l : List (V × V)) (_ : World) (s : S) (y : R V) : Prop := ∀ r, StoreBy (SameKey s k) l k v r → WriteTo d (dictV r) s y
theorem storeK_iff {d k v l w s y} : StoreK d k v l w s y ↔ y = storeK d k v l w s := by unfold StoreK; rw [all_storeBy]; exact writeTo_iff
/-- `d[k]` of a text, bytes or a bytearray, and `Xr.itemOf` for the others -/
def noTextX (k : V) : X := typeX (cs "string indices must be integers, not '" ++ (kindOf k ++ cs "'"))
def bytesWord (d : V) : Option String := if kindOf d = cs "bytes" then some "byte" else if kindOf d = cs "bytearray" then some "bytearray" else none
def seqItem (d k : V) : M V := match textOf d with
  | some t => (match numOf k with
    | some n => fun _ s => (pick "string" (t.map fun c => .str [c]) n, s)
    | none => if known k = true then raise (noTextX k) else call "[]" [d, k])
  | none => match bytesWord d with
    | some b => if known k = true ∧ numOf k = none then raise (noIndexX b k) else itemOf d k
    | none => itemOf d k
def SeqAt (d k : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf d)
  (fun t => OnSome (numOf k) (fun n => PickAt "string" (t.map fun c => .str [c]) n s y) ((known k = true → y = (.error (noTextX k), s)) ∧ (¬known k = true → y = w.ask "[]" [d, k] s)))
  (OnSome (bytesWord d) (fun b => (known k = true ∧ numOf k = none → y = (.error (noIndexX b k), s)) ∧ (¬(known k = true ∧ numOf k = none) → ItemOfAt d k w s y)) (ItemOfAt d k w s y))
theorem seq_iff {d k w s y} : SeqAt d k w s y ↔ y = seqItem d k w s := by
  unfold SeqAt seqItem
  refine (optR_iff (p := fun t => (match numOf k with
    | some n => fun _ s => (pick "string" (t.map fun c => .str [c]) n, s)
    | none => if known k = true then raise (noTextX k) else call "[]" [d, k] : M V) w s) (q := (match bytesWord d with
    | some b => if known k = true ∧ numOf k = none then raise (noIndexX b k) else itemOf d k
    | none => itemOf d k : M V) w s) (fun t => ?_) ?_).trans (iff_of_eq (congrArg (y = ·) (by cases textOf d <;> rfl)))
  · exact (optR_iff (p := fun n => (pick "string" (t.map fun c => .str [c]) n, s)) (q := (if known k = true then raise (noTextX k) else call "[]" [d, k] : M V) w s) (fun _ => pick_iff) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)).trans (iff_of_eq (congrArg (y = ·) (by cases numOf k <;> rfl)))
  · exact (optR_iff (p := fun b => (if known k = true ∧ numOf k = none then raise (noIndexX b k) else itemOf d k : M V) w s) (q := itemOf d k w s) (fun _ => by rw [ite_run]; exact if_iff Iff.rfl itemOf_iff) itemOf_iff).trans (iff_of_eq (congrArg (y = ·) (by cases bytesWord d <;> rfl)))
open Lean Elab Tactic Meta in
/-- One step of a proof as `wb1`, with the clauses of this file -/
elab "sc1" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some (l, _) := t.consumeMData.iff? | throwError "no iff"
  let some c := l.headBeta.getAppFn.constName? | throwError "no head"
  if c == ``SysA then evalTactic (← `(tactic| ((try simp only [bind_run]); refine sysA_iff fun _ => ?_)))
  else if c == ``OnPairs then evalTactic (← `(tactic| refine onPairs_iff (fun _ => ?_) ?_))
  else if c == ``StrN then evalTactic (← `(tactic| ((try simp only [bind_run]); refine strN_iff fun _ _ => ?_)))
  else if c == ``Unpack2 then evalTactic (← `(tactic| ((try simp only [bind_run]); refine unpack2_iff fun _ _ _ => ?_)))
  else if c == ``Unpack3 then evalTactic (← `(tactic| ((try simp only [bind_run]); refine unpack3_iff fun _ _ _ _ => ?_)))
  else if c == ``Unpack5 then evalTactic (← `(tactic| ((try simp only [bind_run]); refine unpack5_iff fun _ _ => ?_)))
  else if c == ``SeqAt then evalTactic (← `(tactic| exact seq_iff))
  else if c == ``AddAt then evalTactic (← `(tactic| exact add_iff))
  else if c == ``EnvHas then evalTactic (← `(tactic| exact envHas_iff))
  else evalTactic (← `(tactic| wb1))
macro "sc" : tactic => `(tactic| repeat' sc1)
/-- `d.get(k, *rest)`; a dict is looked at after the hash of k was asked. -/
def getOf (d k : V) (rest : List V) : M V := do
  onPairs d (fun _ => (do let _ ← hashK k; onPairs d (fun l => lookD k l (rest.headD .none)) (raise badShape))) (method "get" d (k :: rest))
def GetOf  (d k : V) (rest : List V) (w : World) (s : S) (y : R V) : Prop := OnPairs d s (fun _ => Got (HashK k w s) y fun _ s =>
  OnPairs d s (fun l => LookD k l (rest.headD .none) w s y) (y = (.error badShape, s))) (Method "get" d (k :: rest) [] w s y)
theorem getOf_iff {d k : V} {rest : List V} {w s y} : GetOf  d k rest w s y ↔ y = getOf d k rest w s := by
  unfold GetOf  getOf
  sc
/-- `d[k]` -/
def itemAt (d k : V) : M V := do
  onPairs d (fun _ => (do let _ ← hashK k; onPairs d (fun l => lookK k l) (raise badShape))) (seqItem d k)
def ItemAt  (d k : V) (w : World) (s : S) (y : R V) : Prop := OnPairs d s (fun _ => Got (HashK k w s) y fun _ s =>
  OnPairs d s (fun l => LookK k l w s y) (y = (.error badShape, s))) (SeqAt d k w s y)
theorem itemAt_iff {d k : V} {w s y} : ItemAt  d k w s y ↔ y = itemAt d k w s := by
  unfold ItemAt  itemAt
  sc
/-- `k in d` -/
def hasIn (k d : V) : M V := do
  onPairs d (fun _ => (do let _ ← hashK k; onPairs d (fun l => inK k l) (raise badShape))) (Xs.inM k d)
def HasIn  (k d : V) (w : World) (s : S) (y : R V) : Prop := OnPairs d s (fun _ => Got (HashK k w s) y fun _ s =>
  OnPairs d s (fun l => InK k l w s y) (y = (.error badShape, s))) (Xs.InAt k d w s y)
theorem hasIn_iff {k d : V} {w s y} : HasIn  k d w s y ↔ y = hasIn k d w s := by
  unfold HasIn  hasIn
  sc
def noSet (d k : V) : X := if (listOf d).isSome = true ∨ kindOf d = cs "bytearray" then noIndexX ((if (listOf d).isSome = true then "list" else "bytearray")) k else typeX (cs "'" ++ (kindOf d ++ cs "' object does not support item assignment"))
/-- `d[k] = v` for a text k -/
def setAt (d k v : V) : M V := do
  onPairs d (fun _ => (do let _ ← hashK k; onPairs d (fun l => storeK d k v l) (raise badShape))) (if known d = true then raise (noSet d k) else call "[]=" [d, k, v])
def SetAt  (d k v : V) (w : World) (s : S) (y : R V) : Prop := OnPairs d s (fun _ => Got (HashK k w s) y fun _ s =>
  OnPairs d s (fun l => StoreK d k v l w s y) (y = (.error badShape, s))) ((known d = true → y = (.error (noSet d k), s)) ∧ (¬(known d = true) → y = w.ask "[]=" [d, k, v] s))
theorem setAt_iff {d k v : V} {w s y} : SetAt  d k v w s y ↔ y = setAt d k v w s := by
  unfold SetAt  setAt
  sc
/-- `for k, v in m: d[k] = v` for the pairs of a dict m, whose keys have their hashes -/
def mergeK (s : S) : List (V × V) → List (V × V) → List (V × V) | [], l => l | p :: m, l => mergeK s m (storeBy (sameKey s p.1) p.1 p.2 l)
def MergeK (s : S) : List (V × V) → List (V × V) → List (V × V) → Prop | [], l, r => r = l | p :: m, l, r => ∀ q, StoreBy (SameKey s p.1) l p.1 p.2 q → MergeK s m q r
theorem mergeK_iff {s r} : ∀ m l, MergeK s m l r ↔ r = mergeK s m l
  | [], _ => Iff.rfl
  | p :: m, l => by unfold MergeK mergeK; rw [all_storeBy]; exact mergeK_iff m _
def noOr (a b : V) : X := typeX (cs "unsupported operand type(s) for |: '" ++ (kindOf a ++ (cs "' and '" ++ (kindOf b ++ cs "'"))))
/-- `a | b` for two dicts, which is a new one; an object is asked. -/
def orDicts (a b : V) : M V := onPairs a (fun l => onPairs b (fun m _ s => (.ok (dictV (mergeK s m l)), s)) (if known b = true then raise (noOr (dictV []) b) else call "|" [a, b]))
  (if known a = true ∧ (known b = true ∨ (refOf b).isSome = true) then raise (noOr a (if (refOf b).isSome = true then dictV [] else b)) else call "|" [a, b])
def OrDicts (a b : V) (w : World) (s : S) (y : R V) : Prop := OnPairs a s (fun l => OnPairs b s (fun m => ∀ r, MergeK s m l r → y = (.ok (dictV r), s)) ((known b = true → y = (.error (noOr (dictV []) b), s)) ∧ (¬known b = true → y = w.ask "|" [a, b] s)))
  ((known a = true ∧ (known b = true ∨ (refOf b).isSome = true) → y = (.error (noOr a (if (refOf b).isSome = true then dictV [] else b)), s)) ∧ (¬(known a = true ∧ (known b = true ∨ (refOf b).isSome = true)) → y = w.ask "|" [a, b] s))
theorem orDicts_iff {a b w s y} : OrDicts a b w s y ↔ y = orDicts a b w s :=
  onPairs_iff (fun _ => onPairs_iff (fun _ => by simp only [mergeK_iff, forall_eq]) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
/-- `d.update(e)` for a dict e -/
def updateAt (d e : V) : M V := onPairs d (fun l => onPairs e (fun m w s => writeTo d (dictV (mergeK s m l)) w s) (raise badShape)) (method "update" d [e])
def UpdateAt (d e : V) (w : World) (s : S) (y : R V) : Prop := OnPairs d s (fun l => OnPairs e s (fun m => ∀ r, MergeK s m l r → WriteTo d (dictV r) s y) (y = (.error badShape, s))) (Method "update" d [e] [] w s y)
theorem updateAt_iff {d e w s y} : UpdateAt d e w s y ↔ y = updateAt d e w s := onPairs_iff (fun _ => onPairs_iff (fun _ => by simp only [mergeK_iff, forall_eq]; exact writeTo_iff) Iff.rfl) method_iff

/-! ### `s.format(**d)` for a text s with fields of a name alone -/
inductive Piece | lit (c : Nat) | field (n : T) | bad (t : String) | odd
  deriving DecidableEq
def special (c : Nat) : Bool := c = 46 || c = 91 || c = 33 || c = 58
/-- The text from the left; in a field, a is its name up to here. -/
def pieces : Option T → T → List Piece
  | none, [] => []
  | some _, [] => [.bad "expected '}' before end of string"]
  | none, c :: t =>
    if c = 123 then match t with | [] => [.bad "Single '{' encountered in format string"] | d :: u => if d = 123 then .lit 123 :: pieces none u else if d = 125 then .field [] :: pieces none u else if special d = true then [.odd] else pieces (some [d]) u
    else if c = 125 then match t with | d :: u => if d = 125 then .lit 125 :: pieces none u else [.bad "Single '}' encountered in format string"] | [] => [.bad "Single '}' encountered in format string"]
    else .lit c :: pieces none t
  | some a, c :: t => if c = 125 then .field a :: pieces none t else if c = 123 then [.bad "unexpected '{' in field name"] else if special c = true then [.odd] else pieces (some (a ++ [c])) t
/-- A character of a name -/
def Inner (c : Nat) : Prop := c ≠ 123 ∧ c ≠ 125 ∧ c ≠ 46 ∧ c ≠ 91 ∧ c ≠ 33 ∧ c ≠ 58
/-- t is made of these pieces: characters, each brace twice, `{name}`; or it ends with what is no format, or with a field that has more than a name (odd). -/
inductive Cut : T → List Piece → Prop
  | done : Cut [] []
  | char {c t l} : c ≠ 123 → c ≠ 125 → Cut t l → Cut (c :: t) (.lit c :: l)
  | twice {c t l} : c = 123 ∨ c = 125 → Cut t l → Cut (c :: c :: t) (.lit c :: l)
  | field {n t l} : (∀ c ∈ n, Inner c) → Cut t l → Cut (123 :: (n ++ 125 :: t)) (.field n :: l)
  | openEnd : Cut [123] [.bad "Single '{' encountered in format string"]
  | closed {t} : (∀ u, t ≠ 125 :: u) → Cut (125 :: t) [.bad "Single '}' encountered in format string"]
  | noEnd {n} : n ≠ [] → (∀ c ∈ n, Inner c) → Cut (123 :: n) [.bad "expected '}' before end of string"]
  | nested {n t} : n ≠ [] → (∀ c ∈ n, Inner c) → Cut (123 :: (n ++ 123 :: t)) [.bad "unexpected '{' in field name"]
  | odd {n c t} : (∀ c ∈ n, Inner c) → special c = true → Cut (123 :: (n ++ c :: t)) [.odd]
theorem special_iff {c} : special c = true ↔ c = 46 ∨ c = 91 ∨ c = 33 ∨ c = 58 := by unfold special; simp [or_assoc]
theorem inner_plain {c} (h : Inner c) : ¬special c = true := by rw [special_iff]; unfold Inner at h; omega
theorem pieces_name : ∀ n a t, (∀ c ∈ n, Inner c) → pieces (some a) (n ++ t) = pieces (some (a ++ n)) t
  | [], a, t, _ => by rw [List.nil_append, List.append_nil]
  | c :: n, a, t, h => by
    have hc := h c (List.mem_cons_self ..)
    rw [List.cons_append]; conv => lhs; unfold pieces
    rw [if_neg hc.2.1, if_neg hc.1, if_neg (inner_plain hc), pieces_name n _ t fun d m => h d (List.mem_cons_of_mem _ m), List.append_assoc]; rfl
/-- After the first `{` the name is read on, when it is not `{` again. -/
theorem pieces_open : ∀ n t, (∀ c ∈ n, Inner c) → (n = [] → ∀ u, t ≠ 123 :: u) → (n = [] → t ≠ []) → pieces none (123 :: (n ++ t)) = pieces (some n) t
  | [], [], _, _, h => absurd rfl (h rfl)
  | [], d :: u, _, h, _ => by
    have hd : d ≠ 123 := fun e => h rfl u (by rw [e])
    rw [List.nil_append]; unfold pieces
    rw [if_pos rfl]; dsimp only; rw [if_neg hd]
    by_cases h5 : d = 125
    · rw [if_pos h5, if_pos h5]
    · rw [if_neg h5, if_neg h5, if_neg hd]; rfl
  | c :: n, t, h, _, _ => by
    have hc := h c (List.mem_cons_self ..)
    rw [List.cons_append]; conv => lhs; unfold pieces
    rw [if_pos rfl]; dsimp only; rw [if_neg hc.1, if_neg hc.2.1, if_neg (inner_plain hc), pieces_name n _ t fun d m => h d (List.mem_cons_of_mem _ m)]; rfl
theorem cut_pieces {t l} (h : Cut t l) : l = pieces none t := by
  induction h with
  | done => rfl
  | char h1 h2 _ ih => unfold pieces; rw [if_neg h1, if_neg h2, ih]
  | twice h _ ih => rcases h with rfl | rfl <;> (unfold pieces; simp [ih])
  | field h _ ih => rw [pieces_open _ _ h (fun _ _ e => by cases e) (fun _ e => by cases e)]; unfold pieces; rw [if_pos rfl, ih]
  | openEnd => rfl
  | @closed t h => cases t with
    | nil => rfl
    | cons d u => unfold pieces; rw [if_neg (by decide), if_pos rfl]; dsimp only; rw [if_neg fun e => h u (by rw [e])]
  | @noEnd n h1 h => have := pieces_open n [] h (fun e => absurd e h1) (fun e => absurd e h1); rw [List.append_nil] at this; rw [this]; rfl
  | nested h1 h => rw [pieces_open _ _ h (fun e => absurd e h1) (fun e => absurd e h1)]; rfl
  | @odd n c t h hc =>
    have k := special_iff.1 hc
    rw [pieces_open _ _ h (fun _ _ e => by cases e; omega) (fun _ e => by cases e)]; unfold pieces; rw [if_neg (by omega), if_neg (by omega), if_pos hc]
theorem name_split : ∀ t : T, (∀ c ∈ t, Inner c) ∨ ∃ n c u, t = n ++ c :: u ∧ (∀ c ∈ n, Inner c) ∧ ¬Inner c
  | [] => .inl fun _ m => by cases m
  | c :: t => by
    by_cases h : Inner c
    · rcases name_split t with k | ⟨n, d, u, rfl, k, hd⟩
      · exact .inl fun d m => by rcases List.mem_cons.1 m with rfl | m; exact h; exact k d m
      · exact .inr ⟨c :: n, d, u, rfl, fun e m => (by rcases List.mem_cons.1 m with rfl | m; exact h; exact k e m), hd⟩
    · exact .inr ⟨[], c, t, rfl, fun _ m => (by cases m), h⟩
theorem cut_has : ∀ k (t : T), t.length ≤ k → ∃ l, Cut t l
  | _, [], _ => ⟨_, .done⟩
  | k + 1, c :: t, h => by
    have ht : t.length ≤ k := by simpa using h
    by_cases h1 : c = 123
    · subst h1
      rcases name_split t with q | ⟨n, d, u, rfl, q, hd⟩
      · cases t with
        | nil => exact ⟨_, .openEnd⟩
        | cons d u => exact ⟨_, .noEnd (by simp) q⟩
      · have hu : u.length ≤ k := by simp at ht; omega
        by_cases h2 : d = 125
        · subst h2; obtain ⟨l, r⟩ := cut_has k u hu; exact ⟨_, .field q r⟩
        · by_cases h3 : d = 123
          · subst h3
            cases n with
            | nil => obtain ⟨l, r⟩ := cut_has k u hu; exact ⟨_, .twice (.inl rfl) r⟩
            | cons e n => exact ⟨_, .nested (by simp) q⟩
          · refine ⟨_, .odd q (special_iff.2 ?_)⟩
            unfold Inner at hd; omega
    · by_cases h2 : c = 125
      · subst h2
        by_cases e : ∃ u, t = 125 :: u
        · obtain ⟨u, rfl⟩ := e; obtain ⟨l, r⟩ := cut_has k u (by simp at ht; omega); exact ⟨_, .twice (.inr rfl) r⟩
        · exact ⟨_, .closed fun u q => e ⟨u, q⟩⟩
      · obtain ⟨l, r⟩ := cut_has k t ht; exact ⟨_, .char h1 h2 r⟩
theorem cut_iff {t l} : Cut t l ↔ l = pieces none t := ⟨cut_pieces, fun h => by obtain ⟨m, r⟩ := cut_has _ t (Nat.le_refl _); rw [h, ← cut_pieces r]; exact r⟩
def valueX (t : String) : X := builtinX "ValueError" [] (cs t)
def digitC (c : Nat) : Bool := decide (0 ≤ UnicodeObj.toDecimalDigit c)
/-- The number that a text of decimal digits, of any script, is -/
def decV (t : T) : Nat := t.foldl (fun a c => 10 * a + (UnicodeObj.toDecimalDigit c).toNat) 0
def placeX (i : Nat) : X := builtinX "IndexError" ["LookupError"] (cs ("Replacement index " ++ toString i ++ " out of range for positional args tuple"))
def manyX : X := builtinX "ValueError" [] (cs "Too many decimal digits in format string")
/-- What a field that is a place among the arguments comes to, as format gets none of them (Objects/stringlib/unicode_format.h:112-141, 349-454): the first one for an empty name, the number for a name of digits alone. The digits in front are read before it is known that others follow, and a number that no Py_ssize_t holds is a ValueError at once. -/
def placed (n : T) : Option X := if n = [] then some (placeX 0) else if 9223372036854775807 < decV (n.takeWhile digitC) then some manyX else if n.dropWhile digitC = [] then some (placeX (decV (n.takeWhile digitC))) else none
def Placed (n : T) (s : S) (y : R V) (K : Prop) : Prop := (n = [] → y = (.error (placeX 0), s)) ∧ (¬n = [] → ∀ a b, n = a ++ b → (∀ c ∈ a, 0 ≤ UnicodeObj.toDecimalDigit c) → (∀ c, b.head? = some c → ¬0 ≤ UnicodeObj.toDecimalDigit c) →
  (9223372036854775807 < decV a → y = (.error manyX, s)) ∧ (¬9223372036854775807 < decV a → (b = [] → y = (.error (placeX (decV a)), s)) ∧ (¬b = [] → K)))
theorem placed_iff {n w s y K} {k : M V} (h : K ↔ y = k w s) : Placed n s y K ↔ y = (match placed n with | some e => raise e | none => k : M V) w s := by
  unfold Placed placed
  by_cases e : n = []
  · rw [if_pos e]; exact ⟨fun q => q.1 e, fun q => ⟨fun _ => q, fun g => absurd e g⟩⟩
  rw [if_neg e]
  refine Iff.trans ⟨fun q => q.2 e, fun q => ⟨fun g => absurd g e, fun _ => q⟩⟩ ?_
  have dg : ∀ c, digitC c = true ↔ 0 ≤ UnicodeObj.toDecimalDigit c := fun c => by unfold digitC; simp
  obtain ⟨a, b, hn, h1, h2⟩ := run_has digitC n
  have k' := run_split digitC (a := a) (b := b) h1 h2
  rw [hn, k'.1, k'.2]
  have one : (∀ a' b', a ++ b = a' ++ b' → (∀ c ∈ a', 0 ≤ UnicodeObj.toDecimalDigit c) → (∀ c, b'.head? = some c → ¬0 ≤ UnicodeObj.toDecimalDigit c) →
      (9223372036854775807 < decV a' → y = (.error manyX, s)) ∧ (¬9223372036854775807 < decV a' → (b' = [] → y = (.error (placeX (decV a')), s)) ∧ (¬b' = [] → K))) ↔
      ((9223372036854775807 < decV a → y = (.error manyX, s)) ∧ (¬9223372036854775807 < decV a → (b = [] → y = (.error (placeX (decV a)), s)) ∧ (¬b = [] → K))) := by
    constructor
    · intro q; exact q a b rfl (fun c m => (dg c).1 (h1 c m)) fun c m g => by have := h2 c m; rw [(dg c).2 g] at this; cases this
    · intro q a' b' e' h1' h2'
      have k2 := run_split digitC (a := a') (b := b') (fun c m => (dg c).2 (h1' c m)) (fun c m => by have := h2' c m; rw [← dg c] at this; simpa using this)
      rw [← e'] at k2
      have ha : a' = a := k2.1.symm.trans k'.1
      have hb : b' = b := k2.2.symm.trans k'.2
      rw [ha, hb]; exact q
  rw [one]
  by_cases c1 : 9223372036854775807 < decV a
  · rw [if_pos c1]; exact ⟨fun q => q.1 c1, fun q => ⟨fun _ => q, fun g => absurd c1 g⟩⟩
  · rw [if_neg c1]
    refine Iff.trans ⟨fun q => q.2 c1, fun q => ⟨fun g => absurd g c1, fun _ => q⟩⟩ ?_
    by_cases c2 : b = []
    · rw [if_pos c2]; exact ⟨fun q => q.1 c2, fun q => ⟨fun _ => q, fun g => absurd c2 g⟩⟩
    · rw [if_neg c2]; exact Iff.trans ⟨fun q => q.2 c2, fun q => ⟨fun g => absurd g c2, fun _ => q⟩⟩ h
/-- Piece by piece: a field is the format of its value, and a KeyError with the repr of the name when there is none. -/
def render (d : List (V × V)) : List Piece → T → M V
  | [], a => return .str a
  | .lit c :: l, a => render d l (a ++ [c])
  | .bad t :: _, _ => raise (valueX t)
  | .odd :: _, _ => raise badShape
  | .field n :: l, a => match placed n with | some e => raise e | none => fun w s => match findBy (sameKey s (.str n)) d with
    | some v => (do let t ← fmt v; render d l (a ++ t) : M V) w s
    | none => (do let r ← reprV (.str n); raise (builtinX "KeyError" ["LookupError"] r) : M V) w s
def Render (d : List (V × V)) (w : World) (y : R V) : List Piece → T → S → Prop
  | [], a, s => y = (.ok (.str a), s)
  | .lit c :: l, a, s => Render d w y l (a ++ [c]) s
  | .bad t :: _, _, s => y = (.error (builtinX "ValueError" [] (cs t)), s)
  | .odd :: _, _, s => y = (.error badShape, s)
  | .field n :: l, a, s => Placed n s y (FindBy (SameKey s (.str n)) d (fun v => Fmt v w s y fun t s => Render d w y l (a ++ t) s) (ReprV w y (.str n) s fun r s => y = (.error (builtinX "KeyError" ["LookupError"] r), s)))
theorem render_iff {d w y} : ∀ l a s, Render d w y l a s ↔ y = render d l a w s
  | [], _, _ => Iff.rfl
  | .lit c :: l, _, _ => render_iff l _ _
  | .bad _ :: _, _, _ => Iff.rfl
  | .odd :: _, _, _ => Iff.rfl
  | .field n :: l, a, s => by
    unfold Render render
    refine placed_iff (findBy_iff sameKey_iff (p := fun v => (do let t ← fmt v; render d l (a ++ t) : M V) w s) (q := (do let r ← reprV (.str n); raise (builtinX "KeyError" ["LookupError"] r) : M V) w s) (fun v => ?_) ?_ d)
    · rw [bind_run]; exact fmt_iff fun _ _ => render_iff l _ _
    · rw [bind_run]; exact reprV_iff _ _ _ _ fun _ _ => Iff.rfl
def noMap (d : V) : X := typeX (cs "Value after ** must be a mapping, not " ++ kindOf d)
/-- `{**d}`: the pairs of a dict; an object is asked by one call for all of them (its keys() and then its [] for each key, Objects/dictobject.c:4278-4342), and gives a dict. -/
def mapOf (d : V) : M V := onPairs d (fun l => return dictV l) (if known d = true then raise (noMap d) else call "**" [d])
def MapOf (d : V) (w : World) (s : S) (y : R V) : Prop := OnPairs d s (fun l => y = (.ok (dictV l), s)) ((known d = true → y = (.error (noMap d), s)) ∧ (¬known d = true → y = w.ask "**" [d] s))
theorem mapOf_iff {d w s y} : MapOf d w s y ↔ y = mapOf d w s := onPairs_iff (fun _ => Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
/-- `v.format(**d)` for a text v, or an instance of a subclass of str, which is taken by its text; without a brace, and not empty, v itself is the answer (_PyUnicodeWriter_WriteStr keeps the one text that is written). -/
def formatM (v d : V) : M V := fun w s => onSome (textOf (keyText s v)) (fun t => do let m ← mapOf d; onSome (pairsOf m) (fun l => if t ≠ [] ∧ 123 ∉ t ∧ 125 ∉ t then return v else render l (pieces none t) []) (raise badShape)) (if known v = true then raise (attrX v "format") else raise badShape) w s
def FormatM (v d : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf (keyText s v)) (fun t => Got (MapOf d w s) y fun m s => OnSome (pairsOf m) (fun l => (t ≠ [] ∧ 123 ∉ t ∧ 125 ∉ t → y = (.ok v, s)) ∧ (¬(t ≠ [] ∧ 123 ∉ t ∧ 125 ∉ t) → ∀ p, Cut t p → Render l w y p [] s)) (y = (.error badShape, s))) ((known v = true → y = (.error (attrX v "format"), s)) ∧ (¬known v = true → y = (.error badShape, s)))
theorem formatM_iff {v d w s y} : FormatM v d w s y ↔ y = formatM v d w s :=
  onSome_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => mapOf_iff) fun _ _ => onSome_iff (fun _ => by rw [ite_run]; exact if_iff Iff.rfl (by simp only [cut_iff, forall_eq]; exact render_iff _ _ _)) Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)

/-! ### _get_implementation (:109-110), _getuserbase (:114-136), _safe_realpath (:188-192), is_python_build (:222-226) -/
/-- The body is the constant 'Python'. -/
def implementation : M V := return st "Python"
def ImplementationAt (_ : World) (s : S) (y : R V) : Prop := y = (.ok (st "Python"), s)
theorem implementation_iff {w s y} : ImplementationAt w s y ↔ y = implementation w s := Iff.rfl
/-- `v.split(c)[0]`: the text before the first c -/
def headBy (c : Nat) (v : V) : M V := onSome (textOf v) (fun t => return .str (t.takeWhile (· != c))) (raise badShape)
def HeadBy (c : Nat) (v : V) (_ : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun t => ∀ a, (∃ r, t = a ++ r ∧ c ∉ a ∧ (r = [] ∨ ∃ u, r = c :: u)) → y = (.ok (.str a), s)) (y = (.error badShape, s))
theorem before_iff {c : Nat} : ∀ {t a : T}, (∃ r, t = a ++ r ∧ c ∉ a ∧ (r = [] ∨ ∃ u, r = c :: u)) ↔ a = t.takeWhile (· != c)
  | [], a => ⟨fun ⟨r, e, _, _⟩ => (List.append_eq_nil_iff.1 e.symm).1, fun h => ⟨[], by rw [h]; rfl, by rw [h]; exact List.not_mem_nil, .inl rfl⟩⟩
  | d :: t, a => by
    by_cases h : d = c
    · subst h
      rw [List.takeWhile_cons_of_neg (by simp)]
      constructor
      · rintro ⟨r, e, n, _⟩
        cases a with
        | nil => rfl
        | cons x a => cases e; exact absurd (List.mem_cons_self ..) n
      · rintro rfl; exact ⟨_, rfl, List.not_mem_nil, .inr ⟨t, rfl⟩⟩
    · rw [List.takeWhile_cons_of_pos (by simpa using h)]
      constructor
      · rintro ⟨r, e, n, q⟩
        cases a with
        | nil => rcases q with rfl | ⟨u, rfl⟩
                 · cases e
                 · cases e; exact absurd rfl h
        | cons x a => cases e; exact congrArg (d :: ·) (before_iff.1 ⟨r, rfl, fun m => n (List.mem_cons_of_mem _ m), q⟩)
      · rintro rfl
        obtain ⟨r, e, n, q⟩ := (before_iff (t := t)).2 rfl
        refine ⟨r, by rw [List.cons_append, ← e], fun m => ?_, q⟩
        rcases List.mem_cons.1 m with e | m
        · exact h e.symm
        · exact n m
theorem headBy_iff {c v w s y} : HeadBy c v w s y ↔ y = headBy c v w s := onSome_iff (fun _ => by simp only [before_iff, forall_eq]; exact Iff.rfl) Iff.rfl
/-- joinuser(*args), the function in _getuserbase -/
def joinUser (args : List V) : M V := do
  let r ← call "os.path.join" args
  call "os.path.expanduser" [r]
def JoinUser  (args : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.join" args s) y fun r s =>
  y = w.ask "os.path.expanduser" [r] s
theorem joinUser_iff {args : List V} {w s y} : JoinUser  args w s y ↔ y = joinUser args w s := by
  unfold JoinUser  joinUser
  sc
/-- f'{sys.version_info[0]}.{sys.version_info[1]}' -/
def shortVersion : M V := do
  let i ← sysA "version_info"
  let a ← nthM i 0
  let a ← fmt a
  let i ← sysA "version_info"
  let b ← nthM i 1
  let b ← fmt b
  return .str (a ++ 46 :: b)
def ShortVersion   (w : World) (s : S) (y : R V) : Prop := SysA s "version_info" y fun i =>
  Got (NthAt i 0 w s) y fun a s =>
  Fmt a w s y fun a s =>
  SysA s "version_info" y fun i =>
  Got (NthAt i 1 w s) y fun b s =>
  Fmt b w s y fun b s =>
  y = (.ok (.str (a ++ 46 :: b)), s)
theorem shortVersion_iff  {w s y} : ShortVersion   w s y ↔ y = shortVersion  w s := by
  unfold ShortVersion  shortVersion
  sc
/-- PYTHONUSERBASE when it is not empty; None for a host without home directories; else a directory by the system -/
def userBase : M V := do
  let e ← envGet "PYTHONUSERBASE" .none
  ifV e (return e) (do let p ← sysA "platform"; let h ← envGet "_PYTHON_HOST_PLATFORM" p; let h ← headBy 45 h; if h ∈ [st "emscripten", st "ios", st "tvos", st "vxworks", st "wasi", st "watchos"] then return .none else (do let n ← glob "os.name"; if n = st "nt" then (do let a ← envGet "APPDATA" .none; let b ← ifV a (return a) (return st "~"); let i ← call "_get_implementation" []; joinUser [b, i]) else (do let p ← sysA "platform"; if p = st "darwin" then (do let f ← sysA "_framework"; ifV f (do let f ← sysA "_framework"; let t ← shortVersion; joinUser [st "~", st "Library", f, t]) (joinUser [st "~", st ".local"])) else joinUser [st "~", st ".local"])))
def UserBaseAt  (w : World) (s : S) (y : R V) : Prop := Got (EnvGet "PYTHONUSERBASE" .none s) y fun e s =>
  IfV e w s y (fun s => y = (.ok e, s)) fun s => SysA s "platform" y fun p =>
  Got (EnvGet "_PYTHON_HOST_PLATFORM" p s) y fun h s =>
  Got (HeadBy 45 h w s) y fun h s =>
  (h ∈ [st "emscripten", st "ios", st "tvos", st "vxworks", st "wasi", st "watchos"] → y = (.ok .none, s)) ∧ (¬(h ∈ [st "emscripten", st "ios", st "tvos", st "vxworks", st "wasi", st "watchos"]) → Glob s "os.name" y fun n =>
  (n = st "nt" → Got (EnvGet "APPDATA" .none s) y fun a s =>
  Got (fun z => IfV a w s z (fun s => z = (.ok a, s)) fun s => z = (.ok (st "~"), s)) y fun b s =>
  On (w.ask "_get_implementation" [] s) y fun i s =>
  JoinUser [b, i] w s y) ∧ (¬(n = st "nt") → SysA s "platform" y fun p =>
  (p = st "darwin" → SysA s "_framework" y fun f =>
  IfV f w s y (fun s => SysA s "_framework" y fun f =>
  Got (ShortVersion w s) y fun t s =>
  JoinUser [st "~", st "Library", f, t] w s y) fun s => JoinUser [st "~", st ".local"] w s y) ∧ (¬(p = st "darwin") → JoinUser [st "~", st ".local"] w s y)))
theorem userBase_iff  {w s y} : UserBaseAt  w s y ↔ y = userBase  w s := by
  unfold UserBaseAt userBase
  sc
/-- realpath(path), or for an OSError the path itself -/
def safeReal (path : V) : M V := do
  tryX (call "realpath" [path]) ["OSError"] (fun _ => return path)
def SafeRealAt (path : V) (w : World) (s : S) (y : R V) : Prop := Tried (fun x : R V => x = w.ask "realpath" [path] s) ["OSError"] y (fun _ s => y = (.ok path, s)) fun v s => y = (.ok v, s)
theorem safeReal_iff {path : V} {w s y} : SafeRealAt path w s y ↔ y = safeReal path w s := by
  unfold SafeRealAt safeReal
  sc
/-- `for fn in l: if isfile(join(_PROJECT_BASE, 'Modules', fn)): return True`, and False at the end -/
def anyFile : List String → M V
  | [] => return .bool false
  | n :: l => do
    let b ← glob "_PROJECT_BASE"
    let p ← call "os.path.join" [b, st "Modules", st n]
    let q ← call "os.path.isfile" [p]
    ifV q (return .bool true) (anyFile l)
def AnyFile (w : World) (y : R V) : List String → S → Prop
  | [], s => y = (.ok (.bool false), s)
  | n :: l, s => Glob s "_PROJECT_BASE" y fun b => On (w.ask "os.path.join" [b, st "Modules", st n] s) y fun p s => On (w.ask "os.path.isfile" [p] s) y fun q s => IfV q w s y (fun s => y = (.ok (.bool true), s)) (AnyFile w y l)
theorem anyFile_iff {w y} : ∀ l s, AnyFile w y l s ↔ y = anyFile l w s
  | [], _ => Iff.rfl
  | _ :: l, _ => by
    unfold AnyFile anyFile; simp only [bind_run]
    exact glob_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => ifV_iff (fun _ => Iff.rfl) (anyFile_iff l)
def isBuild : M V := anyFile ["Setup", "Setup.local"]
/-- True when Modules/Setup or, looked for behind it, Modules/Setup.local is a file under _PROJECT_BASE -/
def IsBuildAt (w : World) (s : S) (y : R V) : Prop := AnyFile w y ["Setup", "Setup.local"] s
theorem isBuild_iff {w s y} : IsBuildAt w s y ↔ y = isBuild w s := anyFile_iff _ _

/-! ### _subst_vars (:243-250), _extend_dict (:252-257), _expand_vars (:260-275) -/
/-- The fields of v from d; when one is missing, all of them from os.environ; when one is missing there, an AttributeError with the text of the first KeyError -/
def substVars (v d : V) : M V := do
  tryX (formatM v d) ["KeyError"] (fun e => tryX (do let env ← glob "os.environ"; formatM v env) ["KeyError"] (fun _ => raise (builtinX "AttributeError" [] e.text)))
def SubstVarsAt (v d : V) (w : World) (s : S) (y : R V) : Prop := Tried (fun x : R V => FormatM v d w s x) ["KeyError"] y (fun e s => Tried (fun x : R V => Glob s "os.environ" x fun env =>
  FormatM v env w s x) ["KeyError"] y (fun _ s => y = (.error (builtinX "AttributeError" [] e.text), s)) fun v s => y = (.ok v, s)) fun v s => y = (.ok v, s)
theorem substVars_iff {v d : V} {w s y} : SubstVarsAt v d w s y ↔ y = substVars v d w s := by
  unfold SubstVarsAt substVars
  sc
/-- `d.keys()`. The view of a dict sees what the dict has later on, so it stands for the dict itself; what an object gives is what `in` is asked of. -/
def viewOf (d : V) : M V := onPairs d (fun _ => return d) (method "keys" d [])
def ViewOf (d : V) (w : World) (s : S) (y : R V) : Prop := OnPairs d s (fun _ => y = (.ok d, s)) (Method "keys" d [] [] w s y)
theorem viewOf_iff {d w s y} : ViewOf d w s y ↔ y = viewOf d w s := onPairs_iff (fun _ => Iff.rfl) method_iff
/-- `d.items()` for a dict, or an object that is asked -/
def itemsV (d : V) : M V := onPairs d (fun l => return V.list (l.map fun p => Dt.tupleV [p.1, p.2])) (method "items" d [])
def ItemsV (d : V) (w : World) (s : S) (y : R V) : Prop := OnPairs d s (fun l => y = (.ok (V.list (l.map fun p => Dt.tupleV [p.1, p.2])), s)) (Method "items" d [] [] w s y)
theorem itemsV_iff {d w s y} : ItemsV d w s y ↔ y = itemsV d w s := onPairs_iff (fun _ => Iff.rfl) method_iff
/-- `d.items()` -/
def itemsOf (d : V) : M (List (V × V)) := do
  onPairs d (fun l => return l) (if known d = true then raise (attrX d "items") else raise badShape)
def ItemsOf  (d : V) (w : World) (s : S) (y : R (List (V × V))) : Prop := OnPairs d s (fun l => y = (.ok l, s)) ((known d = true → y = (.error (attrX d "items"), s)) ∧ (¬(known d = true) → y = (.error badShape, s)))
theorem itemsOf_iff {d : V} {w s y} : ItemsOf  d w s y ↔ y = itemsOf d w s := by
  unfold ItemsOf  itemsOf
  sc
/-- One turn: `key, value = x`, and value is put under key unless `key in target_keys`. -/
def extendOne (target keys x : V) : M V := do
  let p ← unpack2 x
  let b ← hasIn p.1 keys
  ifV b (return .none) (do let _ ← setAt target p.1 p.2; return .none)
def ExtendOne (target keys x : V) (w : World) (s : S) (y : R V) : Prop := Unpack2 x w s y fun k v s => Got (HasIn k keys w s) y fun b s => IfV b w s y (fun s => y = (.ok .none, s)) fun s => Got (SetAt target k v w s) y fun _ s => y = (.ok .none, s)
theorem extendOne_iff {t k x w s y} : ExtendOne t k x w s y ↔ y = extendOne t k x w s := by
  unfold extendOne; rw [bind_run]
  exact unpack2_iff fun _ _ _ => by rw [bind_run]; exact got_iff (fun _ => hasIn_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by rw [bind_run]; exact got_iff (fun _ => setAt_iff) fun _ _ => Iff.rfl
/-- Each pair of other, one at a time, whose key target does not have is put into target itself, in order; None. n is a number of turns for the iterator of an object. -/
def extendDict (n : Nat) (target other : V) : M V := do
  let ks ← viewOf target
  let it ← itemsV other
  let _ ← forA it (fun x _ => extendOne target ks x) n V.none
  return .none
def ExtendDictAt (n : Nat) (target other : V) (w : World) (s : S) (y : R V) : Prop := Got (ViewOf target w s) y fun ks s =>
  Got (ItemsV other w s) y fun it s =>
  Got (ForA it (fun x _ s z => ExtendOne target ks x w s z) n V.none w s) y fun _ s =>
  y = (.ok .none, s)
theorem extendDict_iff {n : Nat} {target other : V} {w s y} : ExtendDictAt n target other w s y ↔ y = extendDict n target other w s := by
  unfold extendDict; simp only [bind_run]
  exact got_iff (fun _ => viewOf_iff) fun _ _ => got_iff (fun _ => itemsV_iff) fun _ _ => got_iff (fun _ => forA_iff fun _ _ _ _ => extendOne_iff) fun _ _ => Iff.rfl
theorem extendDict_settled (a b : V) : Settled fun n => extendDict n a b := settled fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (forA_le fun _ _ => le_refl _) fun _ => le_refl _
/-- `for key, value in l: ...` of _expand_vars -/
def expandAll (vars res : V) : List (V × V) → M V
  | [] => return res
  | p :: l => do
    let n ← glob "os.name"
    let v ← (if n = st "posix" ∨ n = st "nt" then call "os.path.expanduser" [p.2] else return p.2)
    let x ← call "_subst_vars" [v, vars]
    let x ← call "os.path.normpath" [x]
    let _ ← setAt res p.1 x
    expandAll vars res l
def ExpandAll (vars res : V) (w : World) (y : R V) : List (V × V) → S → Prop
  | [], s => y = (.ok res, s)
  | p :: l, s => Glob s "os.name" y fun n => Got (fun z => (n = st "posix" ∨ n = st "nt" → z = w.ask "os.path.expanduser" [p.2] s) ∧ (¬(n = st "posix" ∨ n = st "nt") → z = (.ok p.2, s))) y fun v s =>
    On (w.ask "_subst_vars" [v, vars] s) y fun x s => On (w.ask "os.path.normpath" [x] s) y fun x s => Got (SetAt res p.1 x w s) y fun _ s => ExpandAll vars res w y l s
theorem expandAll_iff {a r w y} : ∀ l s, ExpandAll a r w y l s ↔ y = expandAll a r l w s
  | [], _ => Iff.rfl
  | _ :: l, _ => by
    unfold ExpandAll expandAll; simp only [bind_run]
    exact glob_iff fun _ => got_iff (fun _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => setAt_iff) fun _ _ => expandAll_iff l _
def expandBy (vars res : V) (l : List (V × V)) : M V := expandAll vars res l
def ExpandBy (vars res : V) (l : List (V × V)) (w : World) (s : S) (y : R V) : Prop := ExpandAll vars res w y l s
theorem expandBy_iff {a r l w s y} : ExpandBy a r l w s y ↔ y = expandBy a r l w s := expandAll_iff _ _
def newDict (l : List (V × V)) : M V := fresh (dictV l)
def NewDict (l : List (V × V)) (_ : World) (s : S) (y : R V) : Prop := Fresh (dictV l) s y fun r s => y = (.ok r, s)
theorem newDict_iff {l w s y} : NewDict l w s y ↔ y = newDict l w s := by
  refine (fresh_iff (w := w) (k := fun r s => (.ok r, s)) fun _ _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold newDict; rcases fresh (dictV l) w s with ⟨_ | _, _⟩ <;> rfl
/-- A dict that `|` has just made gets a number; what an object gave instead goes on as it is. -/
def numbered (v : V) : M V := onSome (pairsOf v) newDict (return v)
def Numbered (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (pairsOf v) (fun l => NewDict l w s y) (y = (.ok v, s))
theorem numbered_iff {v w s y} : Numbered v w s y ↔ y = numbered v w s := onSome_iff (fun _ => newDict_iff) Iff.rfl
/-- The configuration is put into vars itself, or into a new dict; on Windows a copy has 'lib' as platlibdir. Each path of the scheme goes through expanduser (posix, nt), _subst_vars and normpath into a new dict. -/
def expandVars (scheme vars : V) : M V := do
  let res ← newDict []
  let vars ← (if vars = .none then newDict [] else return vars)
  let c ← call "get_config_vars" []
  let _ ← call "_extend_dict" [vars, c]
  let n ← glob "os.name"
  let vars ← (if n = st "nt" then (do let e ← orDicts vars (dictV [(st "platlibdir", st "lib")]); numbered e) else return vars)
  let i ← glob "_INSTALL_SCHEMES"
  let d ← itemAt i scheme
  let l ← itemsOf d
  expandBy vars res l
def ExpandVarsAt (scheme vars : V) (w : World) (s : S) (y : R V) : Prop := Got (NewDict [] w s) y fun res s =>
  Got (fun z => (vars = .none → NewDict [] w s z) ∧ (¬(vars = .none) → z = (.ok vars, s))) y fun vars s =>
  On (w.ask "get_config_vars" [] s) y fun c s =>
  On (w.ask "_extend_dict" [vars, c] s) y fun _ s =>
  Glob s "os.name" y fun n =>
  Got (fun z => (n = st "nt" → Got (OrDicts vars (dictV [(st "platlibdir", st "lib")]) w s) z fun e s =>
  Numbered e w s z) ∧ (¬(n = st "nt") → z = (.ok vars, s))) y fun vars s =>
  Glob s "_INSTALL_SCHEMES" y fun i =>
  Got (ItemAt i scheme w s) y fun d s =>
  Got (ItemsOf d w s) y fun l s =>
  ExpandBy vars res l w s y
theorem expandVars_iff {scheme vars : V} {w s y} : ExpandVarsAt scheme vars w s y ↔ y = expandVars scheme vars w s := by
  unfold ExpandVarsAt expandVars
  sc
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc
