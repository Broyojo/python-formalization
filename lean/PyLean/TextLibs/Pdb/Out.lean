import PyLean.TextLibs.Pdb.Cmd

/-! A frame for the parts of Lib/pdb.py that mostly call others: each call of the outside is written down with its arguments, may give or raise anything, and may change the attributes; its answer may depend on all that was called before. -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- A value: `cons` and `nil` make lists and tuples, `dict` has a list of pairs, `obj` is any other object, by identity, and `meth` a method or a function of the module that is named, not called. -/
inductive V | none | bool (b : Bool) | int (i : Int) | str (t : T) | obj (n : Nat) | meth (name : T) | nil | cons (h t : V) | dict (l : V)
  deriving DecidableEq
def V.list : List V → V | [] => .nil | v :: r => .cons v (V.list r)
/-- The members of a list; None for what is no list -/
def V.members : V → Option (List V) | .nil => some [] | .cons h t => (t.members).map (h :: ·) | _ => Option.none
/-- `bool(v)`; an object that is known by identity only is true. A bytes object is a list of the name of its type and a text (Pdb/Server.lean, bytesV); b'' is false. A float is a dict of its name and its 64 bits (Ut/Nums.lean, fltV); 0.0 and -0.0 are false. -/
def V.truth : V → Bool
  | .none | .nil => false
  | .bool b => b
  | .int i => i != 0
  | .str t => t != []
  | .dict (.cons (.meth _) (.cons (.int n) .nil)) => n != 0 && n != 9223372036854775808
  | .dict l => l != .nil
  | .cons (.meth n) (.cons (.str []) .nil) => n != cs "bytes" && n != cs "bytearray"
  | .cons (.meth n) .nil => n != cs "tuple"
  | _ => true
def st (s : String) : V := .str (cs s)
/-- An exception: the names of its class and of the bases of this, and its text -/
structure X where
  mro : List T
  text : T := []
  deriving DecidableEq
def X.is (e : X) (c : String) : Bool := e.mro.contains (cs c)
structure Call where
  fn : T
  args : List V := []
  kw : List (T × V) := []
  deriving DecidableEq
/-- attrs has self.x, and names of modules, by their full names. -/
structure S where
  attrs : T → Option V
  log : List Call := []
/-- What the outside does; `lines` is what the reading of a file by lines gives, and the exception that ends it. -/
structure World where
  run : Call → S → Except X V × (T → Option V)
  lines : V → S → List T × Option X := fun _ _ => ([], none)
abbrev R (α : Type) := Except X α × S
def World.call (w : World) (c : Call) (s : S) : R V := ((w.run c s).1, ⟨(w.run c s).2, s.log ++ [c]⟩)
/-- Attributes set one after the other -/
def S.put (s : S) (l : List (T × V)) : S := { s with attrs := l.foldl (fun a x n => if n = x.1 then some x.2 else a n) s.attrs }

abbrev M (α : Type) := World → S → R α
def Then {α β : Type} (r : R α) (k : α → S → R β) : R β := match r with | (.ok a, s) => k a s | (.error e, s) => (.error e, s)
instance : Monad M where
  pure a := fun _ s => (.ok a, s)
  bind m k := fun w s => Then (m w s) fun a s => k a w s
def raise {α : Type} (e : X) : M α := fun _ s => (.error e, s)
def call (fn : String) (args : List V := []) (kw : List (T × V) := []) : M V := fun w s => w.call ⟨cs fn, args, kw⟩ s
def callT (fn : T) (args : List V := []) : M V := fun w s => w.call ⟨fn, args, []⟩ s
def set (n : String) (v : V) : M Unit := fun _ s => (.ok (), s.put [(cs n, v)])
def attr (n : T) : M (Option V) := fun _ s => (.ok (s.attrs n), s)
def builtinX (c : String) (bases : List String) (t : T := []) : X := ⟨cs c :: bases.map cs ++ [cs "Exception", cs "BaseException", cs "object"], t⟩
/-- The error for an attribute that is not there: of self, or, for a name that does not begin with self, of the class c -/
def noAttr (n : T) (c : String := "Pdb") : X := builtinX "AttributeError" [] (if n.take 5 = cs "self." then cs "'" ++ cs c ++ cs "' object has no attribute '" ++ n.drop 5 ++ cs "'" else cs "type object '" ++ cs c ++ cs "' has no attribute '" ++ n.drop ((cs c).length + 1) ++ cs "'")
/-- `self.x`; c is the class of self. -/
def getA (n : T) (c : String := "Pdb") : M V := fun _ s => match s.attrs n with | some v => (.ok v, s) | none => (.error (noAttr n c), s)
/-- An exception as a value -/
def excObj (e : X) : V := V.list [V.list (e.mro.map .str), .str e.text]
/-- What a call that asks for the handled exception by itself gets: with the call stands what sys.exception() is then. -/
def handling (e : X) : List (T × V) := [(cs "sys.exception()", excObj e)]
/-- `self._error_exc()` in an except clause that handles e -/
def errorExc (e : X) : M V := call "self._error_exc" [] (handling e)
/-- What a parameter with the default d is, for an argument x: this when it is given, d when it is left out -/
def Arg {α : Type} (x : Option α) (d v : α) : Prop := (∀ a, x = some a → v = a) ∧ (x = none → v = d)
def dflt {α : Type} (x : Option α) (d : α) : α := match x with | some a => a | none => d
theorem arg_iff {α : Type} {x : Option α} {d v : α} : Arg x d v ↔ v = dflt x d := by
  cases x with
  | none => exact ⟨fun h => h.2 rfl, fun h => ⟨fun _ q => (by cases q), fun _ => h⟩⟩
  | some a => exact ⟨fun h => h.1 a rfl, fun h => ⟨fun _ q => (by cases q; exact h), fun q => by cases q⟩⟩
theorem arg_all {α : Type} {x : Option α} {d : α} {P : α → Prop} : (∀ v, Arg x d v → P v) ↔ P (dflt x d) := ⟨fun h => h _ (arg_iff.2 rfl), fun h _ q => by rw [arg_iff.1 q]; exact h⟩
/-- `try: m except c: h` -/
def tryX {α : Type} (m : M α) (c : List String) (h : X → M α) : M α := fun w s => match m w s with
  | (.error e, s) => if c.any e.is = true then h e w s else (.error e, s)
  | r => r
/-- `try: m finally: f` -/
def finally_ {α : Type} (m : M α) (f : M Unit) : M α := fun w s => match m w s with | (r, s) => Then (f w s) fun _ s => (r, s)

/-! ### What the laws say it with -/
/-- r is what a step gives: its exception goes on, else K holds of its answer and the state behind it; y is the result of the whole. -/
def On {α β : Type} (r : R α) (y : R β) (K : α → S → Prop) : Prop := (∀ e s, r = (.error e, s) → y = (.error e, s)) ∧ ∀ a s, r = (.ok a, s) → K a s
/-- The same, but H holds for an exception of one of the classes -/
def Or {α β : Type} (r : R α) (c : List String) (y : R β) (H : X → S → Prop) (K : α → S → Prop) : Prop :=
  (∀ e s, r = (.error e, s) → (c.any e.is = true → H e s) ∧ (c.any e.is = false → y = (.error e, s))) ∧ ∀ a s, r = (.ok a, s) → K a s
theorem on_iff {α β : Type} {r : R α} {y : R β} {K} {k : α → S → R β} (h : ∀ a s, K a s ↔ y = k a s) : On r y K ↔ y = Then r k := by
  rcases r with ⟨e | a, s⟩
  · exact ⟨fun l => l.1 e s rfl, fun l => ⟨fun _ _ q => by cases q; exact l, fun _ _ q => by cases q⟩⟩
  · exact ⟨fun l => (h a s).1 (l.2 a s rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (h a s).2 l⟩⟩
def Else {α β : Type} (r : R α) (c : List String) (g : X → S → R β) (k : α → S → R β) : R β := match r with
  | (.ok a, s) => k a s
  | (.error e, s) => if c.any e.is = true then g e s else (.error e, s)
theorem or_iff {α β : Type} {r : R α} {c} {y : R β} {H K} {g : X → S → R β} {k : α → S → R β} (h1 : ∀ e s, H e s ↔ y = g e s) (h : ∀ a s, K a s ↔ y = k a s) : Or r c y H K ↔ y = Else r c g k := by
  rcases r with ⟨e | a, s⟩
  · unfold Else; simp only
    cases hc : c.any e.is with
    | true => exact ⟨fun l => (h1 e s).1 ((l.1 e s rfl).1 hc), fun l => ⟨fun _ _ q => (by cases q; exact ⟨fun _ => (h1 e s).2 l, fun q => by rw [hc] at q; cases q⟩), fun _ _ q => by cases q⟩⟩
    | false => exact ⟨fun l => (l.1 e s rfl).2 hc, fun l => ⟨fun _ _ q => (by cases q; exact ⟨fun q => absurd (hc.symm.trans q) (by decide), fun _ => l⟩), fun _ _ q => by cases q⟩⟩
  · exact ⟨fun l => (h a s).1 (l.2 a s rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (h a s).2 l⟩⟩
/-- One of two clauses -/
theorem if_iff {β : Type} {c : Prop} [Decidable c] {y a b : R β} {A B : Prop} (h1 : A ↔ y = a) (h2 : B ↔ y = b) : ((c → A) ∧ (¬c → B)) ↔ y = if c then a else b := by
  by_cases h : c
  · rw [if_pos h]; exact ⟨fun l => h1.1 (l.1 h), fun l => ⟨fun _ => h1.2 l, fun k => absurd h k⟩⟩
  · rw [if_neg h]; exact ⟨fun l => h2.1 (l.2 h), fun l => ⟨fun k => absurd k h, fun _ => h2.2 l⟩⟩
theorem if_iff2 {β : Type} {c : Prop} [Decidable c] {y a b : R β} {A B : Prop} (h1 : c → (A ↔ y = a)) (h2 : ¬c → (B ↔ y = b)) : ((c → A) ∧ (¬c → B)) ↔ y = if c then a else b := by
  by_cases h : c
  · rw [if_pos h]; exact ⟨fun l => (h1 h).1 (l.1 h), fun l => ⟨fun _ => (h1 h).2 l, fun k => absurd h k⟩⟩
  · rw [if_neg h]; exact ⟨fun l => (h2 h).1 (l.2 h), fun l => ⟨fun k => absurd k h, fun _ => (h2 h).2 l⟩⟩
theorem bind_run {α β : Type} (m : M α) (k : α → M β) (w s) : (m >>= k) w s = Then (m w s) fun a s => k a w s := rfl
theorem pure_run {α : Type} (a : α) (w : World) (s) : (pure a : M α) w s = (.ok a, s) := rfl
theorem raise_run {α : Type} (e) (w : World) (s) : (raise e : M α) w s = (.error e, s) := rfl
theorem call_run (f a k) (w : World) (s) : call f a k w s = w.call ⟨cs f, a, k⟩ s := rfl
theorem callT_run (f a) (w : World) (s) : callT f a w s = w.call ⟨f, a, []⟩ s := rfl
theorem set_run (n v) (w : World) (s) : set n v w s = (.ok (), s.put [(cs n, v)]) := rfl
theorem attr_run (n) (w : World) (s) : attr n w s = (.ok (s.attrs n), s) := rfl
theorem then_ok {α β : Type} (a : α) (s) (k : α → S → R β) : Then (.ok a, s) k = k a s := rfl
theorem then_error {α β : Type} (e) (s) (k : α → S → R β) : Then (.error e, s) k = (.error e, s) := rfl
theorem then_then {α β γ : Type} (r : R α) (k : α → S → R β) (l : β → S → R γ) : Then (Then r k) l = Then r fun a s => Then (k a s) l := by rcases r with ⟨_ | _, _⟩ <;> rfl
theorem try_run {α : Type} (m : M α) (c) (h : X → M α) (w s) : tryX m c h w s = Else (m w s) c (fun e s => h e w s) fun a s => (.ok a, s) := by
  unfold tryX Else; rcases m w s with ⟨_ | _, _⟩ <;> rfl
theorem put_put (s : S) (a b) : (s.put a).put b = s.put (a ++ b) := by simp only [S.put, List.foldl_append]
theorem ite_run {α : Type} {c : Prop} [Decidable c] (a b : M α) (w s) : (if c then a else b) w s = if c then a w s else b w s := by split <;> rfl
theorem then_ite {α β : Type} {c : Prop} [Decidable c] (a b : R α) (k : α → S → R β) : Then (if c then a else b) k = if c then Then a k else Then b k := by split <;> rfl
end PyLean.TextLibs.Pdb.Out
