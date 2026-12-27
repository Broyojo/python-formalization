import PyLean.CoreLibs.InspectMod.From
import PyLean.CoreLibs.InspectMod.DocsReg

/-! What the registry names for From.lean, with wrong functions in a small outside. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

theorem userE {ω U : Type} [DecidableEq U] (W : Q ω U) (follow : Bool) : Only (UserIs W follow) (userMethod W follow) := only fun i s R k => user_iff W follow i s R k
theorem sigE {ω U : Type} [DecidableEq U] (W : Q ω U) (follow : Bool) (n : Nat) : Only (fun o s R k => SigIs W follow R n o k s) (sigOf W follow n) := only fun o s R k => (sig_iff W follow R n o k s).symm
/-- `Signature.from_callable`, :3054-3061, and `signature`, :3340-3345: `skip_bound_arg` is on, and the options go on unchanged. -/
def fromCallable {ω U : Type} [DecidableEq U] (W : Q ω U) (follow : Bool) (n : Nat) : U → M ω U U := sigOf { W with skip := true } follow n
def signature {ω U : Type} [DecidableEq U] (W : Q ω U) (follow : Bool) (n : Nat) : U → M ω U U := fromCallable W follow n

/-- 12 is a method of the function 13; 400 wraps 13; 401 and 402 have a `__signature__`, 402 one that is none; 403 is a partial of 13; 404 has the partialmethod 405 of 13. 70, 71 and 72 are classes: 70 has an `__init__` of its own, 71 also a `__new__`, 72 none but
a text. 410 is an object whose class has `__call__`; 20 is a builtin. The signature of the function `f` is `500 + f`, and bound it is 1000 more. -/
def qattrs : List ((Nat × String) × Nat) := [((12, "__func__"), 13), ((401, "__signature__"), 600), ((402, "__signature__"), 601), ((403, "func"), 13), ((404, "__partialmethod__"), 405), ((405, "func"), 13), ((70, "__mro__"), 370), ((70, "__new__"), 27), ((70, "__init__"), 13),
  ((71, "__mro__"), 371), ((71, "__new__"), 413), ((71, "__init__"), 13), ((72, "__mro__"), 372), ((72, "__new__"), 27), ((72, "__init__"), 27), ((72, "__text_signature__"), 450), ((70, "__dict__"), 380), ((71, "__dict__"), 381), ((72, "__dict__"), 382), ((2, "__dict__"), 383),
  ((510, "__call__"), 13), ((113, "__get__"), 460), ((74, "__new__"), 400), ((74, "__init__"), 27)]
def Qv : Q Sm Nat := { Dv with
  get := fun o n => look 11 [o, nameNum n] (qattrs.lookup (o, n))
  isinst := fun o c => op 10 [o, c.num] (if c = .type then 70 ≤ o ∧ o < 75 else if c = .function then o = 13 ∨ o = 413 else o = c.num)
  typeOf := fun o => 100 + o
  iter := fun o => op 20 [o] (if o = 370 then [70, 2] else if o = 371 then [71, 2] else if o = 372 then [72, 2] else [])
  call := fun f a => op 24 (f :: a) 413
  inN := fun d n => op 39 (d :: n) (d = 381 ∨ d = 380 ∧ n = cs "__init__" ∨ d = 383)
  skip := true
  static := fun o n => op 60 [o, nameNum n] ((qattrs.lookup (o, n)).getD 0)
  unwrapB := fun o => op 61 [o] (if o = 400 then 27 else o)
  unwrapM := fun o => op 62 [o] (if o = 400 then 13 else o)
  unwrap0 := fun o => op 63 [o] o
  isSig := fun o => op 64 [o] (o = 600)
  isPm := fun o => op 65 [o] (o = 405)
  isPartial := fun o => op 66 [o] (o = 403)
  bound := fun s => op 67 [s] (1000 + s)
  partial_ := fun s p => op 68 [s, p] 700
  partialNone := fun s p => op 69 [s, p] 701
  fromFunction := fun o => op 70 [o] (500 + o)
  fromBuiltin := fun o => op 71 [o] 702
  fromStr := fun o t => op 72 [o, t] 703
  ofObject := op 73 [] 704
  params := fun s => op 74 [s] (if s = 701 then [801] else [800, 801])
  isVar := fun p => op 75 [p] false
  hasPlace := fun p => op 76 [p] false
  posOnly := fun p => op 77 [p] (p + 50)
  withParams := fun s l => op 78 (s :: l) 705
  objInit := 27
  objNew := 27 }
/-- Wrong `_signature_get_user_defined_method`: a builtin method passes; one that wraps a builtin passes, though the option is on; `__init__` is not bound; `__new__` is bound too; `getattr` for every name; a class without the method is an AttributeError. -/
theorem userWrong : ¬ Only (UserIs Qv true) (fun i => do let m ← getD Qv.toI i.1 i.2 0; let _ ← userMethod Qv true i; pure m) ∧ ¬ Only (UserIs Qv true) (userMethod Qv false) ∧ ¬ Only (UserIs Qv true) (userMethod { Qv with call := fun f a => do let _ ← Qv.call f a; pure 13 } true) ∧
    ¬ Only (UserIs Qv true) (fun i => do let m ← userMethod Qv true i; if m = 0 then pure 0 else descrGet Qv.toI (m, i.1)) ∧ ¬ Only (UserIs Qv true) (userMethod { Qv with static := fun o n => getD Qv.toI o n 0 } true) ∧
    ¬ Only (UserIs Qv true) (fun i => do let m ← userMethod Qv true i; if m = 0 then err "AttributeError" [] else pure m) :=
  ⟨notOnly (userE Qv true) (72, "__init__") s0 (by decide +kernel), notOnly (userE Qv true) (74, "__new__") s0 (by decide +kernel), notOnly (userE Qv true) (71, "__init__") s0 (by decide +kernel), notOnly (userE Qv true) (71, "__new__") s0 (by decide +kernel),
    notOnly (userE Qv true) (71, "__init__") s0 (by decide +kernel), notOnly (userE Qv true) (13, "__call__") s0 (by decide +kernel)⟩
def UserRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : Q ω U) (follow : Bool), Only (UserIs W follow) (userMethod W follow)) ∧ (type_of% userWrong)
theorem userRow_proven : UserRow := ⟨fun _ _ _ W follow => userE W follow, userWrong⟩
/-- What the small outside answers for one object of each kind; so each branch is taken. -/
theorem sigCases : ([12, 400, 401, 403, 404, 70, 71, 72, 410, 20].map fun o => (sigOf Qv true 5 o s0).1.toOption) = [some 1513, some 513, some 600, some 700, some 705, some 913, some 1913, some 703, some 913, some 702] := by decide +kernel
/-- Wrong `_signature_from_callable`: a method is not bound; what is wrapped does not matter; any `__signature__` is given; `__signature__` is not read; a partial has the signature of its function; the first parameter of a partialmethod is lost; `__init__` decides before `__new__`; the text of a
builtin class is not read; the `__call__` of the object itself is asked and not that of its class; what cannot be called is a ValueError. -/
theorem sigWrong : let S := fun (o : Nat) (s : Sm) (R : Out (Exc Nat) Sm Nat) k => SigIs Qv true R 5 o k s
    ¬ Only S (sigOf { Qv with skip := false } true 5) ∧ ¬ Only S (sigOf Qv false 5) ∧ ¬ Only S (sigOf { Qv with isSig := fun o => op 64 [o] true } true 5) ∧ ¬ Only S (sigOf { Qv with get := fun o n => if n = "__signature__" then look 11 [o, nameNum n] none else Qv.get o n } true 5) ∧
    ¬ Only S (sigOf { Qv with partial_ := fun w p => op 68 [w, p] w } true 5) ∧ ¬ Only S (sigOf { Qv with withParams := fun w l => op 78 (w :: l) w } true 5) ∧ ¬ Only S (sigOf { Qv with inN := fun d n => op 39 (d :: n) (n = cs "__init__") } true 5) ∧
    ¬ Only S (sigOf { Qv with truth := fun o => op 13 [o] false } true 5) ∧ ¬ Only S (sigOf { Qv with static := fun o n => Qv.static (o - 100) n } true 5) ∧ ¬ Only S (fun o => do if ¬ Qv.callable o then err "ValueError" [] else sigOf Qv true 5 o) :=
  ⟨notOnly (sigE Qv true 5) 12 s0 (by decide +kernel), notOnly (sigE Qv true 5) 400 s0 (by decide +kernel), notOnly (sigE Qv true 5) 402 s0 (by decide +kernel), notOnly (sigE Qv true 5) 401 s0 (by decide +kernel), notOnly (sigE Qv true 5) 403 s0 (by decide +kernel),
    notOnly (sigE Qv true 5) 404 s0 (by decide +kernel), notOnly (sigE Qv true 5) 71 s0 (by decide +kernel), notOnly (sigE Qv true 5) 72 s0 (by decide +kernel), notOnly (sigE Qv true 5) 410 s0 (by decide +kernel), notOnly (sigE Qv true 5) 10 s0 (by decide +kernel)⟩
def SigRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : Q ω U) (follow : Bool) (n : Nat), Only (fun o s R k => SigIs W follow R n o k s) (sigOf W follow n)) ∧ (type_of% sigCases) ∧ (type_of% sigWrong)
theorem sigRow_proven : SigRow := ⟨fun _ _ _ W follow n => sigE W follow n, sigCases, sigWrong⟩
/-- Wrong `from_callable` and `signature`, where `skip_bound_arg` of the outside is off: a method keeps its first parameter; `follow_wrapped=False` does not matter; an object with a `__signature__` need not be callable; no signature is None. -/
theorem fromCallableWrong : let N : Q Sm Nat := { Qv with skip := false }
    let S := fun b (o : Nat) (s : Sm) (R : Out (Exc Nat) Sm Nat) k => SigIs { N with skip := true } b R 5 o k s
    ¬ Only (S true) (sigOf N true 5) ∧ ¬ Only (S false) (fromCallable N true 5) ∧ ¬ Only (S true) (fromCallable { N with callable := fun _ => true } true 5) ∧ ¬ Only (S true) (fun o => tryX (fromCallable N true 5 o) fun _ => some (pure 0)) :=
  ⟨notOnly (sigE Qv true 5) 12 s0 (by decide +kernel), notOnly (sigE Qv false 5) 400 s0 (by decide +kernel), notOnly (sigE Qv true 5) 10 s0 (by decide +kernel), notOnly (sigE Qv true 5) 402 s0 (by decide +kernel)⟩
def FromRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : Q ω U) (follow : Bool) (n : Nat), Only (fun o s R k => SigIs { W with skip := true } follow R n o k s) (fromCallable W follow n) ∧
    Only (fun o s R k => SigIs { W with skip := true } follow R n o k s) (signature W follow n)) ∧ (type_of% fromCallableWrong)
theorem fromRow_proven : FromRow := ⟨fun _ _ _ W follow n => ⟨sigE { W with skip := true } follow n, sigE { W with skip := true } follow n⟩, fromCallableWrong⟩
end PyLean.CoreLibs.InspectMod
