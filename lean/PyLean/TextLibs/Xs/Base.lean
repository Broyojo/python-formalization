import PyLean.TextLibs.Xr.Proxy

/-! For Lib/xmlrpc/server.py: a dict that is an attribute of self, a loop that keeps a value, and `f(*args)`, in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-! ### Loops -/
def overA {A : Type} (body : V → A → M A) : List V → A → M A | [], a => return a | x :: l, a => do overA body l (← body x a)
/-- `for x in v: a = body(x, a)`. An object is asked for an iterator and this for the next one, n times at most. -/
def forA {A : Type} (v : V) (body : V → A → M A) (n : Nat) (a : A) : M A := match seqOf v with
  | some l => overA body l a
  | none => if known v = true then raise (noIter v) else do forNext (← call "iter" [v]) body n a
def OverA {A : Type} (Body : V → A → S → R A → Prop) (y : R A) : List V → A → S → Prop | [], a, s => y = (.ok a, s) | x :: l, a, s => Got (Body x a s) y fun a s => OverA Body y l a s
def ForA {A : Type} (v : V) (Body : V → A → S → R A → Prop) (n : Nat) (a : A) (w : World) (s : S) (y : R A) : Prop := (∀ l, seqOf v = some l → OverA Body y l a s) ∧ (seqOf v = none →
  (known v = true → y = (.error (noIter v), s)) ∧ (¬known v = true → On (w.ask "iter" [v] s) y fun it s => ForNext it Body w n a s y))
theorem overA_iff {A : Type} {Body : V → A → S → R A → Prop} {body w y} (h : ∀ x a s z, Body x a s z ↔ z = body x a w s) : ∀ l a s, OverA Body y l a s ↔ y = overA body l a w s
  | [], _, _ => Iff.rfl
  | x :: l, a, s => by unfold OverA overA; rw [bind_run]; exact got_iff (h x a s) fun _ _ => overA_iff h l _ _
theorem forA_iff {A : Type} {v} {Body : V → A → S → R A → Prop} {body n a w s y} (h : ∀ x a s z, Body x a s z ↔ z = body x a w s) : ForA v Body n a w s y ↔ y = forA v body n a w s := by
  refine (optR_iff (overA_iff h · a s) (if_iff Iff.rfl (on_iff fun it _ => forNext_iff (body := body) h n _ _ _))).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold forA; cases seqOf v with
  | some l => rfl
  | none => dsimp only; rw [ite_run]; rfl
theorem overA_le {A : Type} {b b' : V → A → M A} (h : ∀ x a, Le (b x a) (b' x a)) : ∀ l a, Le (overA b l a) (overA b' l a)
  | [], _ => le_refl _
  | _ :: l, _ => le_bind (h _ _) fun _ => overA_le h l _
theorem forA_le {A : Type} {v} {b b' : V → A → M A} {n a} (h : ∀ x a, Le (b x a) (b' x a)) : Le (forA v b n a) (forA v b' (n + 1) a) := by
  unfold forA; cases seqOf v with
  | some l => exact overA_le h l a
  | none => exact le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_trans (forNext_le n _) (forNext_le2 h _ _))

/-! ### Keys -/
def noHashAs (what : String) (k : V) : X := typeX (cs "cannot use '" ++ (kindOf k ++ (cs "' as a " ++ (cs what ++ (cs " (unhashable type: '" ++ (kindOf k ++ cs "')"))))))
def toldAgain (what : String) (n t : T) : X := typeX (cs "cannot use '" ++ (n ++ (cs "' as a " ++ (cs what ++ (cs " (" ++ (t ++ cs ")"))))))
/-- A key that has a hash and asks no object for it: None, a number, a float, a text, bytes, and a tuple of such members, of any depth. With true: the rest of a tuple. -/
def easyIn : Bool → V → Bool
  | true, .cons h t => easyIn false h && easyIn true t
  | false, .cons (.meth n) r => if n = cs "tuple" then easyIn true r else decide (n = cs "bytes")
  | false, .cons _ _ | false, .nil | false, .obj _ | false, .meth _ => false
  | false, .dict l => (Dt.Ut.fltOf (.dict l)).isSome
  | _, _ => true
def easy (k : V) : Bool := easyIn false k
/-- The hash of k, which a dict or a set (what: "dict key", "set element") takes. A list, a dict and a bytearray have none; an object is asked, and a TypeError of it, but not one of a subclass, is told again (Objects/dictobject.c:2441-2460, Objects/setobject.c:340-360), where `%T`, the full name of its type, is asked of the outside. A tuple with an object, a list, a dict or a bytearray in it has the mark of a missing shape. -/
def hashAs (what : String) (k : V) : M V :=
  if known k = false then fun w s => match (call "hash" [k] : M V) w s with
    | (.ok v, s) => (.ok v, s)
    | (.error e, s) => (if e.mro.head? = some (cs "TypeError") then do raise (toldAgain what (← text (← call "%T" [k])) e.text) else raise e : M V) w s
  else if easy k = true then return .none else if (tupleOf k).isSome = true then raise badShape else if plain k = true ∨ kindOf k = cs "bytes" then return .none else raise (noHashAs what k)
def HashAs (what : String) (k : V) (w : World) (s : S) (x : R V) : Prop :=
  (known k = false → (∀ v s', w.ask "hash" [k] s = (.ok v, s') → x = (.ok v, s')) ∧ ∀ e s', w.ask "hash" [k] s = (.error e, s') →
    (e.mro.head? = some (cs "TypeError") → On (w.ask "%T" [k] s') x fun n s => IsText n s x fun n => x = (.error (toldAgain what n e.text), s)) ∧ (¬e.mro.head? = some (cs "TypeError") → x = (.error e, s'))) ∧
  (¬known k = false → (easy k = true → x = (.ok .none, s)) ∧ (¬easy k = true → ((tupleOf k).isSome = true → x = (.error badShape, s)) ∧ (¬(tupleOf k).isSome = true →
    (plain k = true ∨ kindOf k = cs "bytes" → x = (.ok .none, s)) ∧ (¬(plain k = true ∨ kindOf k = cs "bytes") → x = (.error (noHashAs what k), s)))))
theorem hashAs_iff {what k w s x} : HashAs what k w s x ↔ x = hashAs what k w s := by
  unfold hashAs; simp only [ite_run]
  refine if_iff ?_ (if_iff Iff.rfl (if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)))
  rw [ask_run]
  rcases w.ask "hash" [k] s with ⟨e | v, s'⟩
  · refine Iff.trans ⟨fun q => q.2 e s' rfl, fun q => ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h; exact q)⟩⟩ ?_
    dsimp only; simp only [bind_run, ask_run]
    exact if_iff (on_iff fun _ _ => isText_iff fun _ => Iff.rfl) Iff.rfl
  · exact ⟨fun q => q.1 v s' rfl, fun q => ⟨fun _ _ h => (by cases h; exact q), fun _ _ h => by cases h⟩⟩
/-- What a dict with the pairs l has for the key k: True and 1 are one key, and an instance of a subclass of str is found by its text. -/
def findIn (s : S) (k : V) (l : List (V × V)) : Option V := (l.find? fun p => Dt.Ut.keyEq (keyText s p.1) (keyText s k)).map Prod.snd
def FindIn (s : S) (k : V) (l : List (V × V)) (Yes : V → Prop) (No : Prop) : Prop := (∀ a p b, l = a ++ p :: b → (∀ q ∈ a, ¬Dt.Ut.KeyEq (keyText s q.1) (keyText s k)) → Dt.Ut.KeyEq (keyText s p.1) (keyText s k) → Yes p.2) ∧ ((∀ q ∈ l, ¬Dt.Ut.KeyEq (keyText s q.1) (keyText s k)) → No)
theorem findIn_iff {β : Type} {s k l} {y : R β} {Yes : V → Prop} {No : Prop} {p : V → R β} {q : R β} (h1 : ∀ v, Yes v ↔ y = p v) (h2 : No ↔ y = q) : FindIn s k l Yes No ↔ y = match findIn s k l with | some v => p v | none => q := by
  have hit : ∀ a c b, l = a ++ c :: b → (∀ q ∈ a, ¬Dt.Ut.KeyEq (keyText s q.1) (keyText s k)) → Dt.Ut.KeyEq (keyText s c.1) (keyText s k) → findIn s k l = some c.2 := fun a c b e n m => by
    unfold findIn; rw [e, List.find?_append, List.find?_eq_none.2 fun q hq => by rw [← same_k]; exact n q hq]
    simp only [Option.none_or, List.find?_cons, same_k.1 m]; rfl
  have mis : (∀ q ∈ l, ¬Dt.Ut.KeyEq (keyText s q.1) (keyText s k)) → findIn s k l = none := fun n => by unfold findIn; rw [List.find?_eq_none.2 fun q hq => by rw [← same_k]; exact n q hq]; rfl
  rcases first_or (keyText s) k l with ⟨a, c, b, e, n, m⟩ | n
  · rw [hit a c b e n m]
    refine ⟨fun g => (h1 _).1 (g.1 a c b e n m), fun g => ⟨fun a' c' b' e' n' m' => ?_, fun n' => absurd m (n' c (by rw [e]; simp))⟩⟩
    have := (hit a c b e n m).symm.trans (hit a' c' b' e' n' m'); injection this with this; rw [← this]; exact (h1 _).2 g
  · rw [mis n]
    exact ⟨fun g => h2.1 (g.2 n), fun g => ⟨fun a c b e _ m => absurd m (n c (by rw [e]; simp)), fun _ => h2.2 g⟩⟩
/-- The pairs of the dict that the attribute n of self is, as __init__ makes it one; the mark of a missing shape for anything else. The class is c. -/
def dictA (n c : String) : M (List (V × V)) := do match pairsOf (← ownA n c) with | some l => return l | none => raise badShape
def DictOf {β : Type} (n c : String) (s : S) (y : R β) (K : List (V × V) → Prop) : Prop := Own s n c y fun d => (∀ l, pairsOf d = some l → K l) ∧ (pairsOf d = none → y = (.error badShape, s))
theorem dictA_iff {β : Type} {n c w s} {y : R β} {K : List (V × V) → Prop} {k : List (V × V) → S → R β} (h : ∀ l, K l ↔ y = k l s) : DictOf n c s y K ↔ y = Then (dictA n c w s) k := by
  unfold dictA; rw [bind_run, then_then]
  refine own_iff fun v => (optR_iff (p := fun l => k l s) (q := (.error badShape, s)) h Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  cases pairsOf v <;> rfl

/-! ### Which dict an expression has loaded
`self.n[k] = v` loads the dict first, then it hashes the key. This call can put another dict under self.n, and the one that was loaded is read and written all the same. The state has the pairs of the dict that self.n is under this name, and which dict it is under "the dict self.n". A call that puts another dict there changes both, and leaves the pairs of the one that was there under the name `former`; a call that changes the dict in place changes the pairs alone. -/
def whichD (p : String) (s : S) : V := (s.attrs (cs ("the dict " ++ p))).getD .none
def whichM (p : String) : M V := fun _ s => (.ok (whichD p s), s)
theorem which_run {p w s} : whichM p w s = (.ok (whichD p s), s) := rfl
def former (p : String) (i : V) : T := cs ("the former " ++ (p ++ " ")) ++ (match i with | .int i => Bd.num i | _ => [])
/-- Where the state has the pairs of the dict i that was loaded from p -/
def placeD (p : String) (i : V) (s : S) : T := if whichD p s = i then cs p else former p i
def pairsD (p : String) (i : V) : M (List (V × V)) := fun _ s => match (s.attrs (placeD p i s)).bind pairsOf with | some l => (.ok l, s) | none => (.error badShape, s)
def PairsD {β : Type} (p : String) (i : V) (s : S) (y : R β) (K : List (V × V) → Prop) : Prop := ∀ t, (whichD p s = i → t = cs p) → (¬whichD p s = i → t = former p i) →
  (∀ l, (s.attrs t).bind pairsOf = some l → K l) ∧ ((s.attrs t).bind pairsOf = none → y = (.error badShape, s))
theorem pairsD_iff {β : Type} {p i w s} {y : R β} {K : List (V × V) → Prop} {k : List (V × V) → S → R β} (h : ∀ l, K l ↔ y = k l s) : PairsD p i s y K ↔ y = Then (pairsD p i w s) k := by
  have e : PairsD p i s y K ↔ ((∀ l, (s.attrs (placeD p i s)).bind pairsOf = some l → K l) ∧ ((s.attrs (placeD p i s)).bind pairsOf = none → y = (.error badShape, s))) := by
    unfold PairsD placeD
    by_cases q : whichD p s = i
    · rw [if_pos q]; exact ⟨fun f => f _ (fun _ => rfl) fun n => absurd q n, fun f t a _ => by rw [a q]; exact f⟩
    · rw [if_neg q]; exact ⟨fun f => f _ (fun n => absurd n q) fun _ => rfl, fun f t _ a => by rw [a q]; exact f⟩
  rw [e]
  refine (optR_iff (p := fun l => k l s) (q := (.error badShape, s)) h Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold pairsD; cases (s.attrs (placeD p i s)).bind pairsOf <;> rfl
/-- The dict i that was loaded from p has the pairs l now. -/
def writeD (p : String) (i : V) (l : List (V × V)) : M V := fun _ s => (.ok .none, s.put [(placeD p i s, dictV l)])
def WriteD (p : String) (i : V) (l : List (V × V)) (s : S) (y : R V) : Prop := (whichD p s = i → y = (.ok .none, s.put [(cs p, dictV l)])) ∧ (¬whichD p s = i → y = (.ok .none, s.put [(former p i, dictV l)]))
theorem writeD_iff {p i l w s y} : WriteD p i l s y ↔ y = writeD p i l w s := by
  unfold WriteD writeD placeD
  by_cases q : whichD p s = i <;> simp only [q, not_true, not_false_eq_true, false_implies, true_implies, and_true, true_and, if_true, if_false]
/-- `self.n[k]`, or none for a KeyError. The dict is loaded before the key is hashed. -/
def getIn (n c : String) (k : V) : M (Option V) := do
  let _ ← ownA n c
  let i ← whichM n
  let _ ← hashAs "dict key" k
  let l ← pairsD n i
  fun _ s => (.ok (findIn s k l), s)
def GetIn (n c : String) (k : V) (w : World) (s : S) (y : R (Option V)) : Prop := Own s n c y fun _ => Got (HashAs "dict key" k w s) y fun _ s' => PairsD n (whichD n s) s' y fun l => FindIn s' k l (fun v => y = (.ok (some v), s')) (y = (.ok none, s'))
theorem getIn_iff {n c k w s y} : GetIn n c k w s y ↔ y = getIn n c k w s := by
  unfold getIn; simp only [bind_run, which_run, then_ok]
  refine own_iff fun _ => got_iff (fun _ => hashAs_iff) fun _ s => pairsD_iff fun l => (findIn_iff (p := fun v => (.ok (some v), s)) (q := (.ok none, s)) (fun _ => Iff.rfl) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  cases findIn s k l <;> rfl
/-- `self.n[k] = v` -/
def putIn (n c : String) (k v : V) : M V := do
  let _ ← ownA n c
  let i ← whichM n
  let _ ← hashAs "dict key" k
  let l ← pairsD n i
  fun w s => writeD n i (store (keyText s) k v l) w s
def PutIn (n c : String) (k v : V) (w : World) (s : S) (y : R V) : Prop := Own s n c y fun _ => Got (HashAs "dict key" k w s) y fun _ s' => PairsD n (whichD n s) s' y fun l => ∀ r, StoreAt (keyText s') l k v r → WriteD n (whichD n s) r s' y
theorem all_store {f k v l} {P : List (V × V) → Prop} : (∀ r, StoreAt f l k v r → P r) ↔ P (store f k v l) := ⟨fun h => h _ (store_iff.2 rfl), fun h _ q => by rw [store_iff.1 q]; exact h⟩
theorem putIn_iff {n c k v w s y} : PutIn n c k v w s y ↔ y = putIn n c k v w s := by
  unfold putIn; simp only [bind_run, which_run, then_ok]; exact own_iff fun _ => got_iff (fun _ => hashAs_iff) fun _ s => pairsD_iff fun l => all_store.trans writeD_iff

/-! ### `f(*args)` -/
def noStar (v : V) : X := typeX (cs "Value after * must be an iterable, not " ++ kindOf v)
/-- `f(*args)`: the members of args are taken before f is called or found not to be callable. -/
def starCall (n : Nat) (f args : V) : M V := do
  let l ← (match seqOf args with
    | some l => return l
    | none => if known args = true then raise (noStar args) else do forNext (← call "iter" [args]) (fun x a => return a ++ [x]) n [] : M (List V))
  applyV f l
def StarCall (n : Nat) (f args : V) (w : World) (s : S) (y : R V) : Prop := (∀ l, seqOf args = some l → ApplyAt f l w s y) ∧ (seqOf args = none → (known args = true → y = (.error (noStar args), s)) ∧
  (¬known args = true → On (w.ask "iter" [args] s) y fun it s => Got (ForNext it (fun x a s z => z = (.ok (a ++ [x]), s)) w n [] s) y fun l s => ApplyAt f l w s y))
theorem starCall_iff {n f a w s y} : StarCall n f a w s y ↔ y = starCall n f a w s := by
  refine (optR_iff (p := fun l => applyV f l w s) (q := if known a = true then (.error (noStar a), s) else Then (w.ask "iter" [a] s) fun it s => Then (forNext it (fun x a => return a ++ [x]) n [] w s) fun l s => applyV f l w s) (fun _ => apply_iff)
    (if_iff Iff.rfl (on_iff fun _ _ => got_iff (fun _ => forNext_iff (body := fun x a => return a ++ [x]) (fun _ _ _ _ => Iff.rfl) _ _ _ _) fun _ _ => apply_iff))).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold starCall; rw [bind_run]
  cases seqOf a with
  | some l => rfl
  | none => dsimp only; rw [ite_run, then_ite, bind_run, then_then]; rfl
theorem starCall_le {n f a} : Le (starCall n f a) (starCall (n + 1) f a) := by
  unfold starCall
  refine le_bind ?_ fun _ => le_refl _
  cases seqOf a with
  | some l => exact le_refl _
  | none => exact le_ite (le_refl _) (le_bind (le_refl _) fun _ => forNext_le n _)

/-! ### The text of an exception -/
/-- `str(e)`: the text of an exception whose class is of the standard library. The mark in the names of the bases says that the class has its own __str__, which is asked. -/
def strE (e : X) : M T := if e.is "own __str__" = true then do text (← call "str" [excObj e]) else return e.text
def StrE {β : Type} (e : X) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (e.is "own __str__" = true → On (w.ask "str" [excObj e] s) y fun t s => IsText t s y fun t => K t s) ∧ (¬e.is "own __str__" = true → K e.text s)
theorem strE_iff {β : Type} {e w s} {y : R β} {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : StrE e w s y K ↔ y = Then (strE e w s) k := by
  unfold strE; rw [ite_run, then_ite]
  exact if_iff (by rw [bind_run, then_then]; exact on_iff fun _ _ => isText_iff fun _ => h _ _) (h _ _)
/-- `"%s:%s" % (type(e), e)`: type(e) is asked, and so is its text, such as "<class 'ValueError'>". -/
def twoTexts (e : X) : M T := do
  let c ← strM (← call "type" [excObj e])
  let t ← strE e
  return c ++ (58 :: t)
def TwoTexts {β : Type} (e : X) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := On (w.ask "type" [excObj e] s) y fun c s => Str c w s y fun c s => StrE e w s y fun t s => K (c ++ (cs ":" ++ t)) s
theorem twoTexts_iff {β : Type} {e w s} {y : R β} {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : TwoTexts e w s y K ↔ y = Then (twoTexts e w s) k := by
  unfold twoTexts; simp only [bind_run, then_then]
  exact on_iff fun _ _ => str_iff fun _ _ => strE_iff fun _ _ => h _ _
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
