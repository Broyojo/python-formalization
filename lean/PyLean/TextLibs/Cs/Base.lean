import PyLean.TextLibs.Cn.Conn

/-! Lib/multiprocessing/managers.py: the steps that its functions are made of and that Cp/Base.lean does not have. Each has a relation, which says what happens, and a function, with a proof that they agree. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp

open PyLean PyLean.CoreLibs.Cli

/-! ### `list(v)`, with the question for the length (Objects/listobject.c:1300-1364, Objects/abstract.c:94-148; PySequence_Tuple, which is tuple(v) and f(*v), does not ask it, Objects/abstract.c:2004-2080) -/
/-- len(v) as a hint for the room of the list: its number changes nothing, and a TypeError is passed over. -/
def hintL (v : V) : L V := do match ← tryL (α := V) (do let n ← lift (lenZ v); return .int n) ["TypeError"] with | .inl _e => (return V.none) | .inr x => (return x)
def HintL (v : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => LenZ v w s z' fun n s => z' = (.ok (.int n), s)) ["TypeError"] y (fun _e s => y = (.ok (V.none), s)) (fun x s => y = (.ok (x), s))
theorem hintL_iff {v w s y} : HintL v w s y ↔ Gives (hintL v) w s y := by
  unfold HintL hintL; exact caught_iff (fun _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- `list(v)`: the iterator of v is made, then v is asked for its length, and then the iterator for one member after the other. -/
def listH (v : V) : L (List V) := do let q ← lift (srcM v); let _ ← hintL v; loop (forTurn fun l x => return l ++ [x]) (q, [])
def ListH {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := Source v w s y fun q s => Behind (HintL v w s) y fun _ s => Behind (Runs (ForTurn (fun l x s r => r = (.ok (l ++ [x]), s)) w) (q, []) s) y K
theorem listH_iff {β : Type} {v} {k : List V → L β} {w s y K} (h : ∀ v s, K v s ↔ Gives (k v) w s y) : ListH v w s y K ↔ Gives (listH v >>= k) w s y := by
  unfold ListH listH; rw [bind_bind]; refine step_iff (fun _ h => source_iff h) fun q s => ?_
  rw [bind_bind]; exact behind_iff (fun _ => hintL_iff) fun _ _ => behind_iff (fun _ => gives_loop (forTurn_iff (b := fun (l : List V) x => return l ++ [x]) fun _ _ _ _ => gives_pure)) h
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)

/-! ### isinstance, type(v) and its text -/
/-- `isinstance(v, c)` for a class c of the interpreter: an object is asked. -/
def isInst (v : V) (c : String) : M Bool := if isObj v = true then do truthM (← call "isinstance" [v, cls c]) else if kindName v = cs c then return true else return false
def IsInst {β : Type} (v : V) (c : String) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true → On (w.ask "isinstance" [v, .meth (cs c)] s) y fun b s => Truth b w s y K) ∧ (¬isObj v = true → (kindName v = cs c → K true s) ∧ (¬kindName v = cs c → K false s))
theorem isInst_iff {β : Type} {v c w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IsInst v c w s y K ↔ y = Then (isInst v c w s) k := by
  unfold IsInst isInst; rw [ite_run, then_ite, bind_run, then_then]; refine if_iff (on_iff fun _ _ => truth_iff h) ?_
  rw [ite_run, then_ite]; exact if_iff (h _ _) (h _ _)
/-- `type(v)`: of a value that is no object the class itself, whose text is known -/
def typeVal (v : V) : M V := if isObj v = true then call "type" [v] else return .meth (cs "<class '" ++ (kindName v ++ cs "'>"))
def TypeVal {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "type" [v] s) y K) ∧ (¬isObj v = true → K (.meth (cs "<class '" ++ (kindName v ++ cs "'>"))) s)
theorem typeVal_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : TypeVal v w s y K ↔ y = Then (typeVal v w s) k := by
  unfold TypeVal typeVal; rw [ite_run, then_ite]; exact if_iff (on_iff h) (h _ _)
/-- str(t) or repr(t) for `t = type(v)`: the class of an object is an object, which is asked. -/
def typeText (v t : V) (r : Bool) : M T := if isObj v = true then (if r = true then repA t else strA t) else return cs "<class '" ++ (kindName v ++ cs "'>")
def TypeText {β : Type} (v t : V) (r : Bool) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (isObj v = true → (r = true → RepW w y .whole t s K) ∧ (¬r = true → StrA t w s y K)) ∧ (¬isObj v = true → K (cs "<class '" ++ (kindName v ++ cs "'>")) s)
theorem typeText_iff {β : Type} {v t r w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : TypeText v t r w s y K ↔ y = Then (typeText v t r w s) k := by
  unfold TypeText typeText; rw [ite_run, then_ite]; refine if_iff ?_ (h _ _); rw [ite_run, then_ite]; exact if_iff (repW_iff h) (strA_iff h)

/-! ### `getattr(o, n)` with a name that the program has not written down -/
def isText : V → Bool | .str _ => true | _ => false
def noNameX (n : V) : X := typeX (cs "attribute name must be string, not '" ++ (kindName n ++ cs "'"))
def getDyn (o n : V) : M V := if isText n = true ∨ isObj n = true then call "getattr" [o, n] else raise (noNameX n)
def GetDyn {β : Type} (o n : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isText n = true ∨ isObj n = true → On (w.ask "getattr" [o, n] s) y K) ∧
  (¬(isText n = true ∨ isObj n = true) → y = (.error (builtinX "TypeError" [] (cs "attribute name must be string, not '" ++ (kindName n ++ cs "'"))), s))
theorem getDyn_iff {β : Type} {o n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GetDyn o n w s y K ↔ y = Then (getDyn o n w s) k := by
  unfold GetDyn getDyn; rw [ite_run, then_ite]; exact if_iff (on_iff h) Iff.rfl

/-! ### `f(*p, *a, **k)` where p are values that the program writes down -/
/-- What is no iterable has no members for `*a`. -/
def noStar (a : V) : Prop := isObj a = false ∧ itemsU a = none ∧ rawIn a = none
instance {a} : Decidable (noStar a) := inferInstanceAs (Decidable (_ ∧ _))
/-- The members of a for `*a`, one after the other -/
def spread (a : V) : L (List V) := if noStar a then fail (typeX (cs "Value after * must be an iterable, not " ++ kindName a)) else listL a
def SpreadAt (a : V) (w : World) (s : S) (y : R (List V)) : Prop := (noStar a → y = (.error (builtinX "TypeError" [] (cs "Value after * must be an iterable, not " ++ kindName a)), s)) ∧ (¬noStar a → ListOf a w s y fun l s => y = (.ok l, s))
theorem listL_last {v w s} {y : R (List V)} : ListOf v w s y (fun l s => y = (.ok l, s)) ↔ Gives (listL v) w s y := gives_ret (listOf_iff fun _ _ => gives_pure)
theorem spread_iff {a w s y} : SpreadAt a w s y ↔ Gives (spread a) w s y := by unfold SpreadAt spread; exact gives_if gives_raise listL_last
/-- The members of a for `*a` behind other arguments, which are put to a list: an object is asked for its length, as by list(a). -/
def spreadH (a : V) : L (List V) := if noStar a then fail (typeX (cs "Value after * must be an iterable, not " ++ kindName a)) else listH a
def SpreadHAt (a : V) (w : World) (s : S) (y : R (List V)) : Prop := (noStar a → y = (.error (builtinX "TypeError" [] (cs "Value after * must be an iterable, not " ++ kindName a)), s)) ∧ (¬noStar a → ListH a w s y fun l s => y = (.ok l, s))
theorem listH_last {v w s} {y : R (List V)} : ListH v w s y (fun l s => y = (.ok l, s)) ↔ Gives (listH v) w s y := gives_ret (listH_iff fun _ _ => gives_pure)
theorem spreadH_iff {a w s y} : SpreadHAt a w s y ↔ Gives (spreadH a) w s y := by unfold SpreadHAt spreadH; exact gives_if gives_raise listH_last
/-- The call, with the positional arguments and the members of the mapping at hand; h is the handled exception. -/
def callWith (f : V) (a : List V) (l : List (V × V)) (h : Names) : M V :=
  if plain f = true then raise (notCallable f) else match textKeys l with | none => raise (typeX (cs "keywords must be strings")) | some n => call "()" (f :: a) (n ++ h)
def CallWith (f : V) (a : List V) (l : List (V × V)) (h : Names) (w : World) (s : S) (y : R V) : Prop :=
  (plain f = true → y = (.error (builtinX "TypeError" [] (cs "'" ++ (typeName f ++ cs "' object is not callable"))), s)) ∧ (¬plain f = true → (∀ n : Names, l = n.map (fun x => (.str x.1, x.2)) → On (w.ask "()" (f :: a) s (n ++ h)) y fun v s => y = (.ok v, s)) ∧
    ((¬∃ n : Names, l = n.map (fun x => (.str x.1, x.2))) → y = (.error (builtinX "TypeError" [] (cs "keywords must be strings")), s)))
theorem callWith_iff {f a l g w s y} : CallWith f a l g w s y ↔ Gives (lift (callWith f a l g)) w s y := by
  refine last_iff ?_; unfold CallWith callWith; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_
  cases e : textKeys l with
  | none => exact ⟨fun g => g.2 fun ⟨n, q⟩ => (by rw [textKeys_iff.2 q] at e; cases e), fun g => ⟨fun n q => (by rw [textKeys_iff.2 q] at e; cases e), fun _ => g⟩⟩
  | some n => exact Iff.trans ⟨fun g => g.1 n (textKeys_iff.1 e), fun g => ⟨fun n' q => (by rw [textKeys_iff.2 q] at e; cases e; exact g), fun q => absurd ⟨n, textKeys_iff.1 e⟩ q⟩⟩ (on_iff fun _ _ => Iff.rfl)
/-- `f(p, *a, **k)`: a is gone through by list(a), then k is looked at. -/
def starPre (f : V) (p : List V) (a k : V) (h : Names) : L V := do let a ← spreadH a; let l ← lift (namesM k); lift (callWith f (p ++ a) l h)
def StarPre (f : V) (p : List V) (a k : V) (h : Names) (w : World) (s : S) (y : R V) : Prop := Behind (SpreadHAt a w s) y fun a s => NamesAt k s y fun l s => CallWith f (p ++ a) l h w s y
theorem starPre_iff {f p a c g w s y} : StarPre f p a c g w s y ↔ Gives (starPre f p a c g) w s y := behind_iff (fun _ => spreadH_iff) fun _ _ => step_iff (fun _ h => namesM_iff h) fun _ _ => callWith_iff
/-- `f(*a, **k)`: k is looked at first, then a is gone through. -/
def starOnly (f a k : V) (h : Names) : L V := do let l ← lift (namesM k); let a ← spread a; lift (callWith f a l h)
def StarOnly (f a k : V) (h : Names) (w : World) (s : S) (y : R V) : Prop := NamesAt k s y fun l s => Behind (SpreadAt a w s) y fun a s => CallWith f a l h w s y
theorem starOnly_iff {f a c g w s y} : StarOnly f a c g w s y ↔ Gives (starOnly f a c g) w s y := step_iff (fun _ h => namesM_iff h) fun _ _ => behind_iff (fun _ => spread_iff) fun _ _ => callWith_iff

/-! ### `a, b = v`, one member at a time -/
/-- r more members are asked of the iterator i, behind those of l, and then its end; m are wanted. -/
def takeL (i : V) (m : Nat) : Nat → List V → L (List V)
  | 0, l => do match ← tryL (fn "next" [i]) ["StopIteration"] with | .inl _ => return l | .inr _ => fail (builtinX "ValueError" [] (cs "too many values to unpack (expected " ++ (Bd.num m ++ cs ")")))
  | r + 1, l => do match ← tryL (fn "next" [i]) ["StopIteration"] with | .inl _ => fail (builtinX "ValueError" [] (cs "not enough values to unpack (expected " ++ (Bd.num m ++ (cs ", got " ++ (Bd.num l.length ++ cs ")"))))) | .inr x => takeL i m r (l ++ [x])
def TakeL (i : V) (m : Nat) (w : World) (y : R (List V)) : Nat → List V → S → Prop
  | 0, l, s => Or (w.ask "next" [i] s) ["StopIteration"] y (fun _ s => y = (.ok l, s)) fun _ s => y = (.error (builtinX "ValueError" [] (cs "too many values to unpack (expected " ++ (Bd.num m ++ cs ")"))), s)
  | r + 1, l, s => Or (w.ask "next" [i] s) ["StopIteration"] y (fun _ s => y = (.error (builtinX "ValueError" [] (cs "not enough values to unpack (expected " ++ (Bd.num m ++ (cs ", got " ++ (Bd.num l.length ++ cs ")"))))), s)) fun x s => TakeL i m w y r (l ++ [x]) s
theorem ask_or {α : Type} {i : V} {w s} {y : R α} {H K} {k : X ⊕ V → L α} (g : ∀ e s, H e s ↔ Gives (k (.inl e)) w s y) (h : ∀ v s, K v s ↔ Gives (k (.inr v)) w s y) : Or (w.ask "next" [i] s) ["StopIteration"] y H K ↔ Gives (tryL (fn "next" [i]) ["StopIteration"] >>= k) w s y :=
  Iff.trans ⟨fun a => ⟨_, rfl, a⟩, fun ⟨_, e, a⟩ => e ▸ a⟩ (caught_iff (A := fun r => r = w.ask "next" [i] s) (fun _ => gives_lift (m := call "next" [i])) g h)
theorem takeL_iff {i m w} {y : R (List V)} : ∀ {r l s}, TakeL i m w y r l s ↔ Gives (takeL i m r l) w s y
  | 0, _, _ => ask_or (fun _ _ => gives_pure) fun _ _ => gives_raise
  | _ + 1, _, _ => ask_or (fun _ _ => gives_raise) fun _ _ => takeL_iff
/-- The m members of v -/
def unpackL (m : Nat) (v : V) : L (List V) := if isObj v = true then do let i ← fn "iter" [v]; takeL i m m [] else lift (unpackZ m v)
def UnpackL (m : Nat) (v : V) (w : World) (s : S) (y : R (List V)) : Prop := (isObj v = true → On (w.ask "iter" [v] s) y fun i s => TakeL i m w y m [] s) ∧ (¬isObj v = true → UnpackZ m v w s y fun l s => y = (.ok l, s))
theorem unpackL_iff {m v w s y} : UnpackL m v w s y ↔ Gives (unpackL m v) w s y := by
  unfold UnpackL unpackL; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => takeL_iff) (last_iff (unpackZ_iff fun _ _ => Iff.rfl))
/-- `a, b = v` with something behind it -/
def Unpacks {β : Type} (m : Nat) (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := Behind (UnpackL m v w s) y K
theorem unpacks_iff {β : Type} {m v w s} {y : R β} {K} {k : List V → L β} (h : ∀ l s, K l s ↔ Gives (k l) w s y) : Unpacks m v w s y K ↔ Gives (unpackL m v >>= k) w s y := behind_iff (fun _ => unpackL_iff) h
theorem unpacks_last {m v w s} {y : R (List V)} : Unpacks m v w s y (fun l s => y = (.ok l, s)) ↔ Gives (unpackL m v) w s y := gives_ret (unpacks_iff fun _ _ => gives_pure)

/-! ### `v[i]` with a number i that the program writes down -/
def noItemX (k : String) : X := builtinX "IndexError" ["LookupError"] (cs (k ++ " index out of range"))
def elemM (v : V) (i : Nat) : M V := match kdOf v with
  | .tup l => (match l[i]? with | some x => return x | none => raise (noItemX "tuple")) | .lst l => (match l[i]? with | some x => return x | none => raise (noItemX "list")) | _ => itemGet v (.int i)
def ElemAt {β : Type} (v : V) (i : Nat) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (∀ l, kdOf v = .tup l → (∀ x, l[i]? = some x → K x s) ∧ (l.length ≤ i → y = (.error (builtinX "IndexError" ["LookupError"] (cs "tuple index out of range")), s))) ∧
  (∀ l, kdOf v = .lst l → (∀ x, l[i]? = some x → K x s) ∧ (l.length ≤ i → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s))) ∧
  ((∀ l, kdOf v ≠ .tup l) → (∀ l, kdOf v ≠ .lst l) → ItemGet v (.int i) w s y K)
theorem elemOpt {β : Type} {l : List V} {i : Nat} {e : X} {w : World} {s} {y : R β} {K : V → S → Prop} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ((∀ x, l[i]? = some x → K x s) ∧ (l.length ≤ i → y = (.error e, s))) ↔ y = Then ((match l[i]? with | some x => return x | none => raise e : M V) w s) k := by
  rw [← List.getElem?_eq_none_iff]; cases l[i]? with
  | none => exact ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩
  | some x => exact Iff.trans ⟨fun g => g.1 x rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩ (h _ _)
theorem elemM_iff {β : Type} {v i w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ElemAt v i w s y K ↔ y = Then (elemM v i w s) k := by
  unfold ElemAt elemM; cases kdOf v with
  | tup l => exact Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ e => (by cases e), fun n => absurd rfl (n l)⟩⟩ (elemOpt h)
  | lst l => exact Iff.trans ⟨fun g => g.2.1 l rfl, fun g => ⟨fun _ e => (by cases e), fun _ e => (by cases e; exact g), fun _ n => absurd rfl (n l)⟩⟩ (elemOpt h)
  | _ => exact Iff.trans ⟨fun g => g.2.2 (fun _ e => by cases e) (fun _ e => by cases e), fun g => ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ => g⟩⟩ (itemGet_iff h)

/-! ### `'... %r ...' % v`: what stands in the place of `%r`, when v may be a tuple -/
def noArgsX : X := typeX (cs "not enough arguments for format string (got 0)")
def manyArgsX (n : Nat) : X := typeX (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num n ++ cs ")"))
def pctA (v : V) : M T := match kdOf v with
  | .tup [] => raise noArgsX | .tup (a :: l) => do let t ← repA a; if l = [] then return t else raise (manyArgsX (l.length + 1)) | _ => repA v
def PctA {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (kdOf v = .tup [] → y = (.error (builtinX "TypeError" [] (cs "not enough arguments for format string (got 0)")), s)) ∧
  (∀ a l, kdOf v = .tup (a :: l) → RepW w y .whole a s fun t s => (l = [] → K t s) ∧ (¬l = [] → y = (.error (builtinX "TypeError" [] (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num (l.length + 1) ++ cs ")"))), s))) ∧
  ((∀ l, kdOf v ≠ .tup l) → RepW w y .whole v s K)
theorem pctA_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PctA v w s y K ↔ y = Then (pctA v w s) k := by
  unfold PctA pctA; cases kdOf v with
  | tup l => cases l with
    | nil => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ _ e => (by cases e), fun n => absurd rfl (n [])⟩⟩
    | cons a l =>
      refine Iff.trans ⟨fun g => g.2.1 a l rfl, fun g => ⟨fun e => (by cases e), fun _ _ e => (by cases e; exact g), fun n => absurd rfl (n _)⟩⟩ ?_
      dsimp only; rw [bind_run, then_then]; exact repW_iff fun _ _ => by rw [ite_run, then_ite]; exact if_iff (h _ _) Iff.rfl
  | _ => exact Iff.trans ⟨fun g => g.2.2 fun _ e => (by cases e), fun g => ⟨fun e => (by cases e), fun _ _ e => (by cases e), fun _ => g⟩⟩ (repW_iff h)

/-! ### `x in v` for a list or tuple of texts and numbers, and `g.get(m, None)` for a dict -/
/-- x is a tuple, list or dict. It is none of the members of v when these are texts, numbers and None. -/
def strange (x : V) : Prop := plain x = false ∧ isObj x = false ∧ rawIn x = none ∧ fltOf x = none
instance {x} : Decidable (strange x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
/-- x is a value other than None, a bool, an int, a text or an object. -/
def solid (x : V) : Prop := plain x = false ∧ isObj x = false
instance {x} : Decidable (solid x) := inferInstanceAs (Decidable (_ ∧ _))
/-- An object is compared with one member after the other. -/
def amongM (x : V) : List V → M Bool | [] => return false | m :: l => do if (← truthM (← call "==" [x, m])) = true then return true else amongM x l
def Among {β : Type} (x : V) (w : World) (y : R β) (K : Bool → S → Prop) : List V → S → Prop
  | [], s => K false s | m :: l, s => On (w.ask "==" [x, m] s) y fun e s => Truth e w s y fun b s => (b = true → K true s) ∧ (¬b = true → Among x w y K l s)
theorem amongM_iff {β : Type} {x w} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l s}, Among x w y K l s ↔ y = Then (amongM x l w s) k
  | [], _ => h _ _
  | _ :: _, _ => by
    unfold Among amongM; simp only [bind_run, then_then]; refine on_iff fun _ _ => truth_iff fun _ _ => ?_
    rw [ite_run, then_ite]; exact if_iff (h _ _) (amongM_iff h)
def inN (x v : V) : M Bool :=
  if strange x ∧ (flat .none v).isSome = true then return false else if solid x ∧ isText v = true then raise (typeX (cs "'in <string>' requires string as left operand, not " ++ kindName x))
  else if isObj x = true ∧ (flat .none v).isSome = true then amongM x ((flat .none v).getD []) else inC x v
def InN {β : Type} (x v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (strange x ∧ (flat .none v).isSome = true → K false s) ∧ (¬(strange x ∧ (flat .none v).isSome = true) →
  (solid x ∧ isText v = true → y = (.error (builtinX "TypeError" [] (cs "'in <string>' requires string as left operand, not " ++ kindName x)), s)) ∧ (¬(solid x ∧ isText v = true) →
  (isObj x = true ∧ (flat .none v).isSome = true → Among x w y K ((flat .none v).getD []) s) ∧ (¬(isObj x = true ∧ (flat .none v).isSome = true) → InC x v w s y K)))
theorem inN_iff {β : Type} {x v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : InN x v w s y K ↔ y = Then (inN x v w s) k := by
  unfold InN inN; rw [ite_run, then_ite]; refine if_iff (h _ _) ?_; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_; rw [ite_run, then_ite]; exact if_iff (amongM_iff h) (inC_iff h)
/-- `g.get(m, None)`: the value of a text in a dict, or None; another thing is asked for its get. -/
def getNone (g m : V) : L V := match pairsIn g, m with
  | some l, .str t => return (l.find? fun p => p.1 = .str t).elim .none (·.2)
  | _, _ => me g "get" [m, .none]
def GetNone (g m : V) (w : World) (s : S) (y : R V) : Prop :=
  (∀ l t, pairsIn g = some l → m = .str t → y = (.ok ((l.find? fun p => p.1 = .str t).elim .none (·.2)), s)) ∧ (pairsIn g = none ∨ (∀ t, m ≠ .str t) → MethK g "get" [m, .none] [] w s y fun v s => y = (.ok v, s))
theorem getNone_iff {g m w s y} : GetNone g m w s y ↔ Gives (getNone g m) w s y := by
  unfold GetNone getNone; cases pairsIn g with
  | none => exact Iff.trans ⟨fun g => g.2 (.inl rfl), fun g => ⟨fun _ _ e => (by cases e), fun _ => g⟩⟩ (last_iff (methK_iff' fun _ _ => Iff.rfl))
  | some l => cases m with
    | str t => exact Iff.trans ⟨fun g => g.1 l t rfl rfl, fun g => ⟨fun _ _ e f => (by cases e; cases f; exact g), fun n => n.elim (fun e => by cases e) fun n => absurd rfl (n t)⟩⟩ gives_pure
    | _ => exact Iff.trans ⟨fun g => g.2 (.inr fun _ e => by cases e), fun g => ⟨fun _ _ _ f => (by cases f), fun _ => g⟩⟩ (last_iff (methK_iff' fun _ _ => Iff.rfl))

/-! ### New dicts and lists, `'%x' % n`, a sorted list of texts, `v -= 1`, `{:n}` -/
def NewIs {β : Type} (l : V) (s : S) (_ : R β) (K : V → S → Prop) : Prop := K (newV s 0 l) s
theorem newIs_iff {β : Type} {l} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NewIs l s y K ↔ y = Then (newM 0 l w s) k := h _ _
/-- `{'0': (None, ())}` -/
abbrev zeroD : V := .dict (V.list [V.list [.str (cs "0"), V.list [.none, V.list []]]])
/-- The digits of n to the base 16, in small letters -/
def hexT (n : Int) : T := (if n < 0 then cs "-" else []) ++ (Nat.toDigits 16 n.natAbs).map Char.toNat
def textL (l : List V) : Option (List T) := l.mapM fun v => match v with | .str t => some t | _ => none
theorem textL_iff {l : List V} : ∀ {r}, textL l = some r ↔ l = r.map .str := by
  unfold textL; induction l with
  | nil => intro r; cases r <;> simp
  | cons v l ih =>
    intro r; rw [List.mapM_cons]; cases v with
    | str t =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
      constructor
      · rintro ⟨q, h, rfl⟩; rw [ih.1 h]; rfl
      · intro h; cases r with
        | nil => cases h
        | cons a r => rw [List.map_cons] at h; injection h with h1 h2; injection h1 with h1; subst h1; exact ⟨r, ih.2 h2, rfl⟩
    | _ => exact ⟨fun h => (by cases h), fun h => by cases r <;> cases h⟩
/-- `l.sort()` for a list of texts -/
def sortK (l : List V) : M (List T) := match textL l with | some r => return Ut.sortNames r | none => raise badShape
def SortK {β : Type} (l : List V) (s : S) (y : R β) (K : List T → S → Prop) : Prop := (∀ r, l = r.map .str → ∀ q, Ut.Sorted r q → K q s) ∧ ((¬∃ r : List T, l = r.map .str) → y = (.error badShape, s))
theorem sortK_iff {β : Type} {l} {w : World} {s} {y : R β} {K} {k : List T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : SortK l s y K ↔ y = Then (sortK l w s) k := by
  unfold SortK sortK; cases e : textL l with
  | none => exact ⟨fun g => g.2 fun ⟨r, q⟩ => (by rw [textL_iff.2 q] at e; cases e), fun g => ⟨fun r q => (by rw [textL_iff.2 q] at e; cases e), fun _ => g⟩⟩
  | some r => exact Iff.trans ⟨fun g => g.1 r (textL_iff.1 e) _ (Ut.sorted_iff.2 rfl), fun g => ⟨fun r' q => (by rw [textL_iff.2 q] at e; cases e; exact fun _ z => by rw [Ut.sorted_iff.1 z]; exact g), fun q => absurd ⟨r, textL_iff.1 e⟩ q⟩⟩ (h _ _)
/-- What `v -= b` puts there: an object on the left is asked for `-=`. -/
def lessM (a b : V) : M V := if isObj a = true then call "-=" [a, b] else subM a b
def LessAt {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj a = true → On (w.ask "-=" [a, b] s) y K) ∧ (¬isObj a = true → SubAt a b w s y K)
theorem lessM_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LessAt a b w s y K ↔ y = Then (lessM a b w s) k := by
  unfold LessAt lessM; rw [ite_run, then_ite]; exact if_iff (on_iff h) (subAt_iff h)
/-- `format(v, 'n')`: of an int, or of a bool, the digits (no grouping is set in the locale); an object is asked. -/
def fmtN (v : V) : M T := match numOf v with | some i => strB (.int i) | none => if isObj v = true then do text (← call "format" [v, st "n"]) else raise badShape
def FmtN {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (∀ i, numOf v = some i → StrB (.int i) w s y K) ∧ (numOf v = none → (isObj v = true → On (w.ask "format" [v, .str (cs "n")] s) y fun t s => IsText t s y fun t => K t s) ∧ (¬isObj v = true → y = (.error badShape, s)))
theorem fmtN_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FmtN v w s y K ↔ y = Then (fmtN v w s) k := by
  unfold FmtN fmtN; rw [opt_two]; cases numOf v with
  | some i => exact strB_iff h
  | none => dsimp only; rw [ite_run, then_ite, bind_run, then_then]; exact if_iff (on_iff fun _ _ => isText_iff fun _ => h _ _) Iff.rfl

/-- `with f: ...` with nothing behind it -/
theorem withL_last {α : Type} {f : V} {A : S → R α → Prop} {m : L α} {w s y} (hA : ∀ s r, A s r ↔ Gives m w s r) : WithL f A w s y (fun v s => y = (.ok v, s)) ↔ Gives (withL f m) w s y := gives_ret (withL_iff hA fun _ _ => gives_pure)
/-- The steps of managers.py -/
macro "cz1" : tactic => `(tactic| first
  | with_reducible exact starPre_iff
  | with_reducible exact starOnly_iff
  | with_reducible exact spread_iff
  | with_reducible exact listL_last
  | with_reducible exact listH_last
  | with_reducible exact spreadH_iff
  | with_reducible refine listH_iff fun _ _ => ?_
  | with_reducible exact unpacks_last
  | with_reducible refine unpacks_iff fun _ _ => ?_
  | with_reducible exact last_iff (strA_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (getDyn_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (newIs_iff fun _ _ => Iff.rfl)
  | cp1
  | with_reducible refine step_iff (fun _ h => isInst_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => typeVal_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => typeText_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => getDyn_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => elemM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => inN_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => pctA_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => newIs_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => sortK_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => lessM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => fmtN_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => intL_iff h) fun _ _ => ?_
  | with_reducible refine withL_last fun _ _ => ?_)
macro "cz" : tactic => `(tactic| repeat' cz1)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs
