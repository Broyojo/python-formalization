import PyLean.TextLibs.Xr.Packet

/-! Lib/xmlrpc/client.py: _MultiCallMethod, MultiCallIterator, MultiCall (:807-866) and _Method (:1087-1096), with the laws, in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-- A private attribute, which __init__ sets. These classes have a __getattr__, and what it does for an attribute that is not there yet is not said. -/
def priv (n : String) : M V := fun _ s => match s.attrs (cs n) with | some v => (.ok v, s) | none => (.error badShape, s)
def Priv {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := (∀ v, s.attrs (cs n) = some v → K v) ∧ (s.attrs (cs n) = none → y = (.error badShape, s))
theorem priv_iff {β : Type} {n w s} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Priv s n y K ↔ y = Then (priv n w s) k := by
  unfold Priv priv
  cases s.attrs (cs n) with
  | some v => exact ⟨fun q => (h v).1 (q.1 v rfl), fun q => ⟨fun _ e => (by cases e; exact (h v).2 q), fun e => by cases e⟩⟩
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- A new object of the class c with these two attributes -/
def madeTwo (c : String) (a b : V) : V := V.list [cls c, a, b]

/-! ### `C(self.__a, "%s.%s" % (self.__name, name))` (:813-814, :1093-1094) and the inits -/
def dotted (c a : String) (name : V) : M V := do
  let x ← priv ("self._" ++ c ++ a)
  let n ← strM (← priv ("self._" ++ c ++ "__name"))
  let m ← strM name
  return madeTwo ("_" ++ c) x (.str (n ++ (46 :: m)))
/-- A new object with the same first attribute, whose name is that of self, a dot and the name asked for -/
def DottedAt (c a : String) (name : V) (w : World) (s : S) (y : R V) : Prop := Priv s ("self._" ++ c ++ a) y fun x => Priv s ("self._" ++ c ++ "__name") y fun n => Str n w s y fun n s => Str name w s y fun m s =>
  y = (.ok (madeTwo ("_" ++ c) x (.str (n ++ (46 :: m)))), s)
theorem dotted_iff {c a v w s y} : DottedAt c a v w s y ↔ y = dotted c a v w s := by
  unfold dotted; simp only [bind_run]
  exact priv_iff fun _ => priv_iff fun _ => str_iff fun _ _ => str_iff fun _ _ => Iff.rfl
def initTwo (a b : String) (x y : V) : M V := fun _ s => (.ok .none, s.put [(cs a, x), (cs b, y)])

/-! ### _MultiCallMethod.__call__ (:815-816) and _Method.__call__ (:1095-1096) -/
def keepCall (args : List V) : M V := do
  let l ← priv "self._MultiCallMethod__call_list"
  let n ← priv "self._MultiCallMethod__name"
  match listOf l with
  | some m => putA "self._MultiCallMethod__call_list" (V.list (m ++ [Dt.tupleV [n, Dt.tupleV args]]))
  | none => if (rawOf l).isSome = true then raise badShape else do let _ ← method "append" l [Dt.tupleV [n, Dt.tupleV args]]; return .none
/-- The pair of the name and the tuple of the arguments is put at the end of the list, which stays the same list; nothing is sent. An object is asked to append. -/
def KeepCallAt (args : List V) (w : World) (s : S) (y : R V) : Prop := Priv s "self._MultiCallMethod__call_list" y fun l => Priv s "self._MultiCallMethod__name" y fun n =>
  (∀ m, listOf l = some m → y = (.ok .none, s.put [(cs "self._MultiCallMethod__call_list", V.list (m ++ [Dt.tupleV [n, Dt.tupleV args]]))])) ∧
  (listOf l = none → ((rawOf l).isSome = true → y = (.error badShape, s)) ∧ (¬(rawOf l).isSome = true → Got (Method "append" l [Dt.tupleV [n, Dt.tupleV args]] [] w s) y fun _ s => y = (.ok .none, s)))
theorem keepCall_iff {a w s y} : KeepCallAt a w s y ↔ y = keepCall a w s := by
  unfold keepCall; simp only [bind_run]
  refine priv_iff fun l => priv_iff fun n => ?_
  refine (optR_iff (p := fun m => (.ok .none, s.put [(cs "self._MultiCallMethod__call_list", V.list (m ++ [Dt.tupleV [n, Dt.tupleV a]]))])) (q := (if (rawOf l).isSome = true then raise badShape else do let _ ← method "append" l [Dt.tupleV [n, Dt.tupleV a]]; return .none : M V) w s) (fun _ => Iff.rfl) ?_).trans (iff_of_eq (congrArg (y = ·) ?_))
  · rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => Iff.rfl)
  · cases listOf l <;> rfl
def sendCall (args : List V) : M V := do applyV (← priv "self._Method__send") [← priv "self._Method__name", Dt.tupleV args]
/-- The answer is that of send(name, args), with the arguments in one tuple. -/
def SendCallAt (args : List V) (w : World) (s : S) (y : R V) : Prop := Priv s "self._Method__send" y fun f => Priv s "self._Method__name" y fun n => ApplyAt f [n, Dt.tupleV args] w s y
theorem sendCall_iff {a w s y} : SendCallAt a w s y ↔ y = sendCall a w s := by
  unfold sendCall; simp only [bind_run]; exact priv_iff fun _ => priv_iff fun _ => apply_iff

/-! ### MultiCallIterator.__getitem__ (:825-832) -/
def rangeX (k : String) : X := builtinX "IndexError" ["LookupError"] (cs (k ++ " index out of range"))
def fitX : X := builtinX "IndexError" ["LookupError"] (cs "cannot fit 'int' into an index-sized integer")
def noKeyX (k : String) : X := builtinX "KeyError" ["LookupError"] (cs ("'" ++ k ++ "'"))
/-- `l[i]` for a list or tuple with the members l -/
def pick (kind : String) (l : List V) (i : Int) : Except X V :=
  if i < -2 ^ 63 ∨ 2 ^ 63 ≤ i then .error fitX else match (if i < 0 then (if 0 ≤ i + l.length then l[(i + l.length).toNat]? else none) else l[i.toNat]?) with | some v => .ok v | none => .error (rangeX kind)
/-- A number from 0 on counts from the first member, a negative one from behind the last. -/
def PickAt (kind : String) (l : List V) (i : Int) (s : S) (y : R V) : Prop := ((i < -2 ^ 63 ∨ 2 ^ 63 ≤ i) → y = (.error fitX, s)) ∧ (¬(i < -2 ^ 63 ∨ 2 ^ 63 ≤ i) →
  (∀ a v b, l = a ++ v :: b → (i = a.length ∨ i = -((b.length : Int) + 1)) → y = (.ok v, s)) ∧ ((i < -(l.length : Int) ∨ (l.length : Int) ≤ i) → y = (.error (rangeX kind), s)))
theorem at_mid (a : List V) (v b) : (a ++ v :: b)[a.length]? = some v := by simp
theorem split_at : ∀ (l : List V) (n : Nat), n < l.length → ∃ a v b, l = a ++ v :: b ∧ a.length = n
  | [], _, h => by simp at h
  | c :: l, 0, _ => ⟨[], c, l, rfl, rfl⟩
  | c :: l, n + 1, h => by obtain ⟨a, v, b, e, k⟩ := split_at l n (by simpa using h); exact ⟨c :: a, v, b, by rw [e]; rfl, by simp [k]⟩
theorem pick_iff {k l i s y} : PickAt k l i s y ↔ y = ((pick k l i, s) : R V) := by
  unfold PickAt pick
  by_cases f : i < -2 ^ 63 ∨ 2 ^ 63 ≤ i
  · rw [if_pos f]; exact ⟨fun q => q.1 f, fun q => ⟨fun _ => q, fun n => absurd f n⟩⟩
  rw [if_neg f]
  refine Iff.trans ⟨fun q => q.2 f, fun q => ⟨fun n => absurd n f, fun _ => q⟩⟩ ?_
  by_cases o : i < -(l.length : Int) ∨ (l.length : Int) ≤ i
  · have e : (if i < 0 then (if 0 ≤ i + l.length then l[(i + l.length).toNat]? else none) else l[i.toNat]?) = none := by
      by_cases h : i < 0
      · rw [if_pos h, if_neg (by omega)]
      · rw [if_neg h]; exact List.getElem?_eq_none (by omega)
    rw [e]
    refine ⟨fun q => q.2 o, fun q => ⟨fun a v b h m => ?_, fun _ => q⟩⟩
    rw [h] at o; simp only [List.length_append, List.length_cons] at o; omega
  · obtain ⟨a, v, b, e, n⟩ := split_at l (if i < 0 then (i + l.length).toNat else i.toNat) (by split <;> omega)
    have g : (if i < 0 then (if 0 ≤ i + l.length then l[(i + l.length).toNat]? else none) else l[i.toNat]?) = some v := by
      by_cases h : i < 0
      · rw [if_pos h, if_pos (by omega)]; rw [if_pos h] at n; rw [← n]; rw [e]; exact at_mid a v b
      · rw [if_neg h]; rw [if_neg h] at n; rw [← n]; rw [e]; exact at_mid a v b
    rw [g]
    have len : l.length = a.length + (b.length + 1) := by rw [e]; simp
    constructor
    · intro q; refine q.1 a v b e ?_
      by_cases h : i < 0
      · rw [if_pos h] at n; right; omega
      · rw [if_neg h] at n; left; omega
    · intro q
      refine ⟨fun a' v' b' e' m => ?_, fun h => absurd h o⟩
      have len' : l.length = a'.length + (b'.length + 1) := by rw [e']; simp
      have : a'.length = a.length := by
        by_cases h : i < 0
        · rw [if_pos h] at n; omega
        · rw [if_neg h] at n; omega
      have t : l[a.length]? = some v := by rw [e]; exact at_mid a v b
      rw [← this, e', at_mid] at t
      cases t; exact q
def noIndexX (kind : String) (i : V) : X := typeX (cs (kind ++ " indices must be integers or slices, not ") ++ kindOf i)
/-- `v[i]`: of a list or tuple; None and a number, a float among them, have no members; anything else is asked, and so is an object as i. -/
def itemOf (v i : V) : M V :=
  let go (k : String) (l : List V) : M V := match numOf i with
    | some n => fun _ s => (pick k l n, s)
    | none => if known i = true then raise (noIndexX k i) else call "[]" [v, i]
  match listOf v with
  | some l => go "list" l
  | none => match tupleOf v with
    | some l => go "tuple" l
    | none => if v = .none ∨ (numOf v).isSome = true ∨ (Dt.Ut.fltOf v).isSome = true then raise (typeX (cs "'" ++ (kindOf v ++ cs "' object is not subscriptable"))) else call "[]" [v, i]
def ItemOfAt (v i : V) (w : World) (s : S) (y : R V) : Prop :=
  let Go (k : String) (l : List V) : Prop := (∀ n, numOf i = some n → PickAt k l n s y) ∧ (numOf i = none → (known i = true → y = (.error (noIndexX k i), s)) ∧ (¬known i = true → y = w.ask "[]" [v, i] s))
  (∀ l, listOf v = some l → Go "list" l) ∧ (listOf v = none → (∀ l, tupleOf v = some l → Go "tuple" l) ∧ (tupleOf v = none →
    (v = .none ∨ (numOf v).isSome = true ∨ (Dt.Ut.fltOf v).isSome = true → y = (.error (typeX (cs "'" ++ (kindOf v ++ cs "' object is not subscriptable"))), s)) ∧ (¬(v = .none ∨ (numOf v).isSome = true ∨ (Dt.Ut.fltOf v).isSome = true) → y = w.ask "[]" [v, i] s)))
theorem itemOf_iff {v i w s y} : ItemOfAt v i w s y ↔ y = itemOf v i w s := by
  have go : ∀ (k : String) (l : List V), ((∀ n, numOf i = some n → PickAt k l n s y) ∧ (numOf i = none → (known i = true → y = (.error (noIndexX k i), s)) ∧ (¬known i = true → y = w.ask "[]" [v, i] s))) ↔
      y = (match numOf i with | some n => fun _ s => (pick k l n, s) | none => if known i = true then raise (noIndexX k i) else call "[]" [v, i] : M V) w s := fun k l =>
    (optR_iff (p := fun n => (pick k l n, s)) (q := (if known i = true then raise (noIndexX k i) else call "[]" [v, i] : M V) w s) (fun _ => pick_iff) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)).trans (iff_of_eq (congrArg (y = ·) (by cases numOf i <;> rfl)))
  unfold ItemOfAt itemOf; dsimp only
  cases listOf v with
  | some l => exact ⟨fun q => (go _ _).1 (q.1 l rfl), fun q => ⟨fun _ e => (by cases e; exact (go _ _).2 q), fun e => by cases e⟩⟩
  | none =>
    refine Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ ?_
    cases tupleOf v with
    | some l => exact ⟨fun q => (go _ _).1 (q.1 l rfl), fun q => ⟨fun _ e => (by cases e; exact (go _ _).2 q), fun e => by cases e⟩⟩
    | none =>
      refine Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ ?_
      dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
def isDict : V → Bool | .dict _ => true | _ => false
/-- `item['k']` of a dict, where a key of a subclass of str is found by its text; an object is asked. -/
def keyOf (item : V) (k : String) : M V := match item with
  | .dict m => match pairsOf (.dict m) with | some l => (fun w s => (match (textKeys s l).lookup (st k) with | some v => return v | none => raise (noKeyX k) : M V) w s) | none => raise badShape
  | v => call "[]" [v, st k]
def KeyAt (item : V) (k : String) (w : World) (s : S) (y : R V) : Prop := (isDict item = true → (∀ l, pairsOf item = some l → (∀ v, (textKeys s l).lookup (st k) = some v → y = (.ok v, s)) ∧ ((textKeys s l).lookup (st k) = none → y = (.error (noKeyX k), s))) ∧
  (pairsOf item = none → y = (.error badShape, s))) ∧ (¬isDict item = true → y = w.ask "[]" [item, st k] s)
theorem key_iff {v k w s y} : KeyAt v k w s y ↔ y = keyOf v k w s := by
  cases v with
  | dict m =>
    refine Iff.trans ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun n => absurd rfl n⟩⟩ ?_
    unfold keyOf; dsimp only
    cases pairsOf (.dict m) with
    | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
    | some l =>
      refine Iff.trans ⟨fun q => q.1 l rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩ ?_
      dsimp only
      cases (textKeys s l).lookup (st k) with
      | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
      | some x => exact ⟨fun q => q.1 x rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  | _ => exact ⟨fun q => q.2 (fun e => by cases e), fun q => ⟨fun e => (by cases e), fun _ => q⟩⟩
/-- `raise Fault(code, text)`: the two are in the state as in Unm.lean. -/
def faultRaised (c t : V) : M V := fun _ s => (.error (errorX "Fault" []), s.put [(cs "raised.faultCode", c), (cs "raised.faultString", t)])
def resultAt (i : V) : M V := do
  let item ← itemOf (← ownA "self.results" "MultiCallIterator") i
  isA (isDict item) item (cls "dict") (do let c ← keyOf item "faultCode"; let t ← keyOf item "faultString"; faultRaised c t)
    (isA (listOf item).isSome item (cls "list") (itemOf item (.int 0)) (raise (valueX "unexpected type in multicall result")))
/-- A dict is a fault, which is raised; of a list the first member is the answer; anything else is an error. -/
def ResultAt (i : V) (w : World) (s : S) (y : R V) : Prop := Own s "self.results" "MultiCallIterator" y fun r => Got (ItemOfAt r i w s) y fun item s => IsA (isDict item) item (cls "dict") w s y
  (fun s => Got (KeyAt item "faultCode" w s) y fun c s => Got (KeyAt item "faultString" w s) y fun t s => y = (.error (errorX "Fault" []), s.put [(cs "raised.faultCode", c), (cs "raised.faultString", t)]))
  fun s => IsA (listOf item).isSome item (cls "list") w s y (fun s => ItemOfAt item (.int 0) w s y) fun s => y = (.error (valueX "unexpected type in multicall result"), s)
theorem result_iff {i w s y} : ResultAt i w s y ↔ y = resultAt i w s := by
  unfold resultAt; simp only [bind_run]
  exact own_iff fun _ => got_iff (fun _ => itemOf_iff) fun _ _ => isA_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => key_iff) fun _ _ => got_iff (fun _ => key_iff) fun _ _ => Iff.rfl) fun _ => isA_iff (fun _ => itemOf_iff) fun _ => Iff.rfl

/-! ### MultiCall (:851-866) -/
/-- `%#x` -/
def hexId (i : Int) : T := (if i < 0 then [45] else []) ++ (48 :: 120 :: (Nat.toDigits 16 i.natAbs).map Char.toNat)
def multiRepr : M V := do
  let c ← classA "MultiCall"
  let i ← call "id" [cls "self"]
  match numOf i with | some i => do return .str (cs "<" ++ ((← strM c) ++ (cs " at " ++ (hexId i ++ cs ">")))) | none => raise badShape
/-- The name of the class of self, which may be a subclass, and id(self) with 0x and small letters -/
def MultiReprAt (w : World) (s : S) (y : R V) : Prop := Get s "self.__class__.__name__" "MultiCall" y fun c => On (w.ask "id" [cls "self"] s) y fun i s =>
  (∀ n, numOf i = some n → Str c w s y fun c s => y = (.ok (.str (cs "<" ++ (c ++ (cs " at " ++ (((if n < 0 then [45] else []) ++ (48 :: 120 :: (Nat.toDigits 16 n.natAbs).map Char.toNat)) ++ cs ">"))))), s)) ∧ (numOf i = none → y = (.error badShape, s))
theorem multiRepr_iff {w s y} : MultiReprAt w s y ↔ y = multiRepr w s := by
  unfold multiRepr classA; simp only [bind_run]
  refine get_iff fun c => on_iff fun i s => ?_
  refine (optR_iff (p := fun i => (do return .str (cs "<" ++ ((← strM c) ++ (cs " at " ++ (hexId i ++ cs ">")))) : M V) w s) (q := (.error badShape, s)) (fun _ => by rw [bind_run]; exact str_iff fun _ _ => Iff.rfl) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  cases numOf i <;> rfl
/-- The pairs of a list of 2-tuples -/
def duos : List V → Option (List (V × V))
  | [] => some []
  | v :: l => match tupleOf v with | some [a, b] => (duos l).map ((a, b) :: ·) | _ => none
/-- `_MultiCallMethod(self.__call_list, name)` (:858-859) -/
def multiAttr (name : V) : M V := do return madeTwo "_MultiCallMethod" (← priv "self._MultiCall__call_list") name
def MultiAttrAt (name : V) (s : S) (y : R V) : Prop := Priv s "self._MultiCall__call_list" y fun l => y = (.ok (madeTwo "_MultiCallMethod" l name), s)
theorem multiAttr_iff {n w s y} : MultiAttrAt n s y ↔ y = multiAttr n w s := by unfold multiAttr; rw [bind_run]; exact priv_iff fun _ => Iff.rfl
def multiCall : M V := do
  let l ← priv "self._MultiCall__call_list"
  match (listOf l).bind duos with
  | some ps => do
    let system ← method ".system" (← priv "self._MultiCall__server") []
    return made "MultiCallIterator" (← method "multicall" system [V.list (ps.map fun p => dictV [(st "methodName", p.1), (st "params", p.2)])])
  | none => raise badShape
def duo (p : V × V) : V := Dt.tupleV [p.1, p.2]
/-- One request for all calls: for each pair of the list, in its order, a new dict with methodName and params. The answer is a new MultiCallIterator of what comes back. The list of the calls stays, so that a second call sends all of them again. -/
def MultiCallAt (w : World) (s : S) (y : R V) : Prop := Priv s "self._MultiCall__call_list" y fun l => (∀ ps : List (V × V), listOf l = some (ps.map duo) → Priv s "self._MultiCall__server" y fun server =>
    Got (Method ".system" server [] [] w s) y fun system s => Got (Method "multicall" system [V.list (ps.map fun p => dictV [(st "methodName", p.1), (st "params", p.2)])] [] w s) y fun r s => y = (.ok (made "MultiCallIterator" r), s)) ∧
  ((∀ ps : List (V × V), listOf l ≠ some (ps.map duo)) → y = (.error badShape, s))
theorem duos_iff : ∀ {l : List V} {ps}, duos l = some ps ↔ l = ps.map duo
  | [], ps => by cases ps <;> simp [duos]
  | v :: l, ps => by
    constructor
    · intro h; unfold duos at h; split at h
      · rename_i a b e
        cases k : duos l with
        | none => rw [k] at h; cases h
        | some qs => rw [k] at h; cases h; rw [List.map_cons, ← duos_iff.1 k, tupleOf_iff.1 e]; rfl
      · cases h
    · intro h; cases ps with
      | nil => cases h
      | cons p ps =>
        cases h; unfold duos
        rw [show tupleOf (duo p) = some [p.1, p.2] from tupleOf_iff.2 rfl]; dsimp only; rw [duos_iff.2 rfl]; rfl
theorem multiCall_iff {w s y} : MultiCallAt w s y ↔ y = multiCall w s := by
  unfold multiCall; rw [bind_run]
  refine priv_iff fun l => ?_
  have z : ∀ ps, listOf l = some (ps.map duo) ↔ (listOf l).bind duos = some ps := fun ps => by cases listOf l <;> simp [duos_iff]
  simp only [z, ne_eq]
  cases (listOf l).bind duos with
  | none => exact ⟨fun q => q.2 (by simp), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
  | some ps =>
    refine Iff.trans ⟨fun q => q.1 ps rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun n => absurd rfl (n ps)⟩⟩ ?_
    simp only [bind_run]
    exact priv_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
