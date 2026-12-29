import PyLean.TextLibs.Ut.Awaits
import PyLean.TextLibs.Ut.LoaderFind

/-! What the laws of Lib/unittest/mock.py need of an object beside its identity: the name of its type, for the messages of C, and the text or tuple in it when it is an instance of a subclass of one of these. `str.startswith` (Objects/unicodeobject.c:13383-13421), and `getattr` and `hasattr` with a name that is a value (Objects/object.c:1340-1358). -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- name: tp_name of the type of an object, a class or a function; base: the text or the tuple that object n is equal to, when its class is a subclass of str or tuple; full: the name with the module before it, as %T writes it; buf: the bytes that object n gives as a buffer (a memoryview, an array, an instance of a subclass of bytes); noHash: what hash() of object n raises. Each law is for all Kinds. -/
structure Kinds where
  name : V → T
  base : Nat → Option V := fun _ => none
  full : V → T := name
  buf : Nat → Option T := fun _ => none
  noHash : Nat → Option X := fun _ => none
/-- An instance of a subclass of str or tuple as the text or tuple in it; another value as it is -/
def Kinds.see (k : Kinds) : V → V | .obj n => (k.base n).getD (.obj n) | v => v
/-- The same for the members of a tuple, too -/
def Kinds.seeIn (k : Kinds) : V → V | .cons a l => .cons (k.seeIn a) (k.seeIn l) | .obj n => (k.base n).getD (.obj n) | v => v
/-- A key as its hash and its == take it: an instance of a subclass of str or tuple is the text or tuple in it, and so are the members of a tuple. -/
def Kinds.key (k : Kinds) (v : V) : V := k.seeIn (k.see v)
/-- A bytes or a bytearray object: the name of its type and what is in it -/
def bytesKind : V → Option T | .dict (.cons (.meth b) (.cons (.str _) .nil)) => some b | _ => none
/-- `type(v)` by its name, for an object as f gives it: a list is no dict, and a new list or dict is what is in it. -/
def typeBy (f : V → T) : V → T
  | .none => cs "NoneType" | .bool _ => cs "bool" | .int _ => cs "int" | .str _ => cs "str"
  | .nil => cs "tuple"
  | .cons _ _ => cs "tuple"
  | .dict (.cons (.meth b) (.cons (.str _) .nil)) | .dict (.cons (.meth b) (.cons (.int _) .nil)) => b
  | .dict (.dict _) => cs "list"
  | .dict .nil | .dict (.cons (.cons _ _) _) => cs "dict"
  | .dict (.cons (.int _) (.cons (.int _) (.cons (.dict _) .nil))) => cs "dict"
  | .dict (.cons (.int _) (.cons (.int _) (.cons .nil .nil))) | .dict (.cons (.int _) (.cons (.int _) (.cons (.cons _ _) .nil))) => cs "list"
  | v => f v
def Kinds.of (k : Kinds) : V → T := typeBy k.name
/-- The name that %T writes -/
def Kinds.fullOf (k : Kinds) : V → T := typeBy k.full
/-- An object, a class or a function: its type may have methods of its own, such as __abs__ and __index__. -/
def isObj : V → Bool | .obj _ | .meth _ => true | _ => false
/-- The name of the class of a value that is no object -/
def kindName (v : V) : T := typeBy (fun _ => cs "object") v
def cut80 (c : T) : T := (UnicodeObj.CodecsPy.cutUtf8 80 (c.map Char.ofNat)).map Char.toNat
def cut200 (c : T) : T := (UnicodeObj.CodecsPy.cutUtf8 200 (c.map Char.ofNat)).map Char.toNat
def tupled (v : V) : Bool := isTuple v

/-! ### `t.startswith(p)` for a text t -/
def startX (k : T) : X := typeX (cs "startswith first arg must be str or a tuple of str, not " ++ cut100 k)
def startMemberX (k : T) : X := typeX (cs "tuple for startswith must only contain str, not " ++ cut100 k)
def prefixAny (k : Kinds) (t : T) : V → M Bool
  | .cons a l => match k.see a with | .str q => if q.isPrefixOf t = true then return true else prefixAny k t l | _ => raise (startMemberX (k.of a))
  | _ => return false
def prefixM (k : Kinds) (t : T) (p : V) : M Bool := match k.see p with
  | .str q => return q.isPrefixOf t
  | v => if tupled v = true then prefixAny k t v else raise (startX (k.of p))
/-- t begins with q. -/
def Begins (q t : T) : Prop := ∃ r, q ++ r = t
theorem begins_iff {q t : T} : Begins q t ↔ q.isPrefixOf t = true := List.isPrefixOf_iff_prefix.symm
def PrefixAny {β : Type} (k : Kinds) (t : T) (s : S) (y : R β) (K : Bool → S → Prop) : V → Prop
  | .cons a l => (∀ q, k.see a = .str q → (Begins q t → K true s) ∧ (¬Begins q t → PrefixAny k t s y K l)) ∧
    ((∀ q, k.see a ≠ .str q) → y = (.error (builtinX "TypeError" [] (cs "tuple for startswith must only contain str, not " ++ cut100 (k.of a))), s))
  | _ => K false s
def PrefixAt {β : Type} (k : Kinds) (t : T) (p : V) (s : S) (y : R β) (K : Bool → S → Prop) : Prop :=
  (∀ q, k.see p = .str q → (Begins q t → K true s) ∧ (¬Begins q t → K false s)) ∧
  ((∀ q, k.see p ≠ .str q) → (tupled (k.see p) = true → PrefixAny k t s y K (k.see p)) ∧ (¬tupled (k.see p) = true → y = (.error (builtinX "TypeError" [] (cs "startswith first arg must be str or a tuple of str, not " ++ cut100 (k.of p))), s)))
theorem isText_cases {A : T → Prop} {B : Prop} {β : Type} {n : V} {y : β} {a : T → β} {b : V → β} (h : ∀ t, A t ↔ y = a t) (g : B ↔ y = b n) : ((∀ t, n = .str t → A t) ∧ ((∀ t, n ≠ .str t) → B)) ↔ y = (match n with | .str t => a t | n => b n) := by
  cases n with
  | str t => exact ⟨fun l => (h t).1 (l.1 t rfl), fun l => ⟨fun _ q => (by cases q; exact (h _).2 l), fun q => absurd rfl (q t)⟩⟩
  | _ => exact ⟨fun l => g.1 (l.2 fun _ q => by cases q), fun l => ⟨fun _ q => (by cases q), fun _ => g.2 l⟩⟩
theorem prefixAny_iff {β : Type} {c t s} {w : World} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : ∀ {v}, PrefixAny c t s y K v ↔ y = Then (prefixAny c t v w s) k
  | .cons a l => by
    unfold PrefixAny prefixAny
    refine (isText_cases (n := c.see a) (a := fun q => if q.isPrefixOf t = true then k true s else Then (prefixAny c t l w s) k) (b := fun _ => (.error (startMemberX (c.of a)), s)) (fun q => ?_) Iff.rfl).trans ?_
    · simp only [begins_iff]; exact if_iff (h _ _) (prefixAny_iff h)
    · cases c.see a <;> simp only [ite_run, then_ite] <;> rfl
  | .none | .bool _ | .int _ | .str _ | .obj _ | .meth _ | .nil | .dict _ => h _ _
theorem prefixAt_iff {β : Type} {c t p s} {w : World} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : PrefixAt c t p s y K ↔ y = Then (prefixM c t p w s) k := by
  unfold PrefixAt
  refine (isText_cases (n := c.see p) (a := fun q => k (q.isPrefixOf t) s) (b := fun v => if tupled v = true then Then (prefixAny c t v w s) k else (.error (startX (c.of p)), s)) (fun q => ?_) (if_iff (prefixAny_iff h) Iff.rfl)).trans ?_
  · rw [begins_iff]; cases q.isPrefixOf t
    · exact ⟨fun l => (h _ _).1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => (h _ _).2 l⟩⟩
    · exact ⟨fun l => (h _ _).1 (l.1 rfl), fun l => ⟨fun _ => (h _ _).2 l, fun q => absurd rfl q⟩⟩
  · unfold prefixM; cases c.see p <;> simp only [ite_run, then_ite] <;> rfl

/-! ### `getattr(o, n, DEFAULT)` and `hasattr(o, n)` for a value n -/
def badNameX (k : T) : X := typeX (cs "attribute name must be string, not '" ++ (cut200 k ++ cs "'"))
def attrD (k : Kinds) (o n : V) : M V := match k.see n with
  | .str _ => if plain o = true then return .meth (cs "DEFAULT") else tryX (call "getattr" [o, n]) ["AttributeError"] fun _ => return .meth (cs "DEFAULT")
  | _ => raise (badNameX (k.of n))
def AttrD {β : Type} (k : Kinds) (o n : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (∀ t, k.see n = .str t → (plain o = true → K (.meth (cs "DEFAULT")) s) ∧ (¬plain o = true → Or (w.ask "getattr" [o, n] s) ["AttributeError"] y (fun _ s => K (.meth (cs "DEFAULT")) s) K)) ∧
  ((∀ t, k.see n ≠ .str t) → y = (.error (builtinX "TypeError" [] (cs "attribute name must be string, not '" ++ (cut200 (k.of n) ++ cs "'"))), s))
theorem attrD_iff {β : Type} {c o n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : AttrD c o n w s y K ↔ y = Then (attrD c o n w s) k := by
  unfold AttrD
  refine (isText_cases (n := c.see n) (a := fun _ => if plain o = true then k (.meth (cs "DEFAULT")) s else Else (w.ask "getattr" [o, n] s) ["AttributeError"] (fun _ s => k (.meth (cs "DEFAULT")) s) k)
    (b := fun _ => (.error (badNameX (c.of n)), s)) (fun _ => if_iff (h _ _) (or_iff (fun _ _ => h _ _) h)) Iff.rfl).trans ?_
  unfold attrD; cases c.see n <;> simp only [ite_run, then_ite, try_run, then_else, pure_run, then_ok, ask_run] <;> rfl
def hasV (k : Kinds) (o n : V) : M Bool := match k.see n with
  | .str _ => if plain o = true then return false else tryX (do let _ ← call "getattr" [o, n]; return true) ["AttributeError"] fun _ => return false
  | _ => raise (badNameX (k.of n))
def HasV {β : Type} (k : Kinds) (o n : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop :=
  (∀ t, k.see n = .str t → (plain o = true → K false s) ∧ (¬plain o = true → Or (w.ask "getattr" [o, n] s) ["AttributeError"] y (fun _ s => K false s) fun _ s => K true s)) ∧
  ((∀ t, k.see n ≠ .str t) → y = (.error (builtinX "TypeError" [] (cs "attribute name must be string, not '" ++ (cut200 (k.of n) ++ cs "'"))), s))
theorem hasV_iff {β : Type} {c o n w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : HasV c o n w s y K ↔ y = Then (hasV c o n w s) k := by
  have e : tryX (do let _ ← call "getattr" [o, n]; return true : M Bool) ["AttributeError"] (fun _ => return false) w s = Else (w.ask "getattr" [o, n] s) ["AttributeError"] (fun _ s => (.ok false, s)) fun _ s => (.ok true, s) := by
    rw [try_run, bind_run, ask_run]; unfold Else; rcases w.ask "getattr" [o, n] s with ⟨_ | _, _⟩ <;> rfl
  unfold HasV
  refine (isText_cases (n := c.see n) (a := fun _ => if plain o = true then k false s else Else (w.ask "getattr" [o, n] s) ["AttributeError"] (fun _ s => k false s) fun _ s => k true s)
    (b := fun _ => (.error (badNameX (c.of n)), s)) (fun _ => if_iff (h _ _) (or_iff (fun _ _ => h _ _) fun _ _ => h _ _)) Iff.rfl).trans ?_
  unfold hasV; cases c.see n <;> simp only [ite_run, then_ite, e, then_else, pure_run, then_ok] <;> rfl

/-! ### Keys of a dict -/
def unhashX (n : T) : X := typeX (cs "unhashable type: '" ++ (cut200 n ++ cs "'"))
/-- What `hash(v)` raises: of a list, a dict and a bytearray, of a tuple what the first member with an exception raises, and of an object what it says -/
def hashOf (k : Kinds) : V → Option X
  | .cons a l => (hashOf k a).orElse fun _ => hashOf k l
  | .dict l => if k.of (.dict l) = cs "list" ∨ k.of (.dict l) = cs "dict" ∨ k.of (.dict l) = cs "bytearray" then some (unhashX (k.of (.dict l))) else none
  | .obj n => k.noHash n
  | _ => none
/-- The exception for v as a key of a dict: a TypeError of hash() gets another text, but not one of a subclass of TypeError. -/
def keyFail (k : Kinds) (v : V) (e : X) : X := if e.mro.head? = some (cs "TypeError") then typeX (cs "cannot use '" ++ (k.fullOf v ++ (cs "' as a dict key (" ++ (e.text ++ cs ")")))) else e
def KeyFails {β : Type} (k : Kinds) (v : V) (e : X) (s : S) (y : R β) : Prop := (e.mro.head? = some (cs "TypeError") → y = (.error (builtinX "TypeError" [] (cs "cannot use '" ++ (k.fullOf v ++ (cs "' as a dict key (" ++ (e.text ++ cs ")"))))), s)) ∧ (¬e.mro.head? = some (cs "TypeError") → y = (.error e, s))
theorem keyFails_iff {β : Type} {k v e s} {y : R β} : KeyFails k v e s y ↔ y = (.error (keyFail k v e), s) := by
  unfold KeyFails keyFail; by_cases h : e.mro.head? = some (cs "TypeError")
  · rw [if_pos h]; exact ⟨fun l => l.1 h, fun l => ⟨fun _ => l, fun n => absurd h n⟩⟩
  · rw [if_neg h]; exact ⟨fun l => l.2 h, fun l => ⟨fun n => absurd n h, fun _ => l⟩⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
