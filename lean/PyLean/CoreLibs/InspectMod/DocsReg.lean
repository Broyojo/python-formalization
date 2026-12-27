import PyLean.CoreLibs.InspectMod.Members
import PyLean.CoreLibs.InspectMod.TextReg

/-! What the registry names for Docs.lean and Members.lean, with wrong functions in a small outside. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

/-- 200 is a class with the mro 200, 201, 2, whose text is None; the text of 201 is 251, that of `object` (2) is 252. 210 is a function, `C.f` of the module 220; `f` of 201 is 211, with the text 253. 212 is a function with the same names that is not in the
class. 213 is a function whose module is not there, and 214 one of the module 221, which is no class. 215 is a function whose `__module__` is missing. 216 is an object with the text 254, which is that of its class; 217 one with a text of its own; 218 one whose text is no str; 219 an object without a text.
206 is a bound method of the class 200 of `f`, 207 of the object 216, 208 a member descriptor with a text in `__slots__`. -/
def dattrs : List ((Nat × String) × Nat) := [((200, "__mro__"), 300), ((200, "__doc__"), 0), ((201, "__doc__"), 251), ((2, "__doc__"), 252), ((210, "__module__"), 220), ((210, "__qualname__"), 230), ((210, "__name__"), 240), ((210, "__doc__"), 0), ((211, "__doc__"), 253),
  ((212, "__module__"), 220), ((212, "__qualname__"), 230), ((212, "__name__"), 240), ((212, "__doc__"), 0), ((213, "__module__"), 229), ((213, "__qualname__"), 230), ((213, "__name__"), 240), ((214, "__module__"), 220), ((214, "__qualname__"), 231), ((214, "__name__"), 240),
  ((216, "__doc__"), 254), ((316, "__doc__"), 254), ((217, "__doc__"), 255), ((317, "__doc__"), 254), ((218, "__doc__"), 200), ((206, "__func__"), 210), ((206, "__self__"), 200), ((206, "__doc__"), 0), ((207, "__func__"), 210), ((207, "__self__"), 216), ((216, "__class__"), 200),
  ((200, "__objclass__"), 200), ((308, "__set__"), 290), ((208, "__name__"), 241), ((208, "__objclass__"), 200), ((200, "__slots__"), 260), ((210, "__func__"), 210), ((200, "__bases__"), 301), ((201, "__dict__"), 270), ((200, "__dict__"), 271), ((2, "__dict__"), 271)]
def Dv : D Sm Nat := { V with
  get := fun o n => look 11 [o, nameNum n] (dattrs.lookup (o, n))
  isinst := fun o c => op 10 [o, c.num] (if c = .type then o = 200 ∨ o = 201 else if c = .function then 210 ≤ o ∧ o < 216 else if c = .method then o = 206 ∨ o = 207 else if c = .member then o = 208 else if c = .dict then o = 260 else if c = .str then 250 ≤ o ∧ o < 260 else false)
  typeOf := fun o => 100 + o
  iter := fun o => op 20 [o] (if o = 300 then [200, 201, 2] else if o = 301 then [201] else [])
  getO := fun o n => look 21 [o, n] (if n = 240 then (if o = 200 then some 210 else if o = 201 then some 211 else none) else if o = 200 ∧ n = 241 then some 208 else none)
  modGet := fun m => op 30 [m] (if m = 220 then 280 else 0)
  qual := fun q => op 31 [q] (if q = 230 then [cs "C"] else [])
  getN := fun o n => look 32 (o :: n) (if o = 280 ∧ n = cs "C" then some 200 else if o = 200 ∧ (n = cs "b" ∨ n = cs "a") then some 290 else none)
  isProp := fun o => op 33 [o] false
  isCached := fun o => op 34 [o] false
  isDyn := fun o => op 35 [o] (o = 295)
  qualEq := fun a b c => op 36 [a, b, c] false
  inO := fun d n => op 37 [d, n] (d = 260)
  itemO := fun d n => op 38 [d, n] 256
  inN := fun d n => op 39 (d :: n) (d = 270 ∧ n = cs "c")
  itemN := fun d n => op 40 (d :: n) 291
  ownDoc := fun o => look 41 [o] (dattrs.lookup (o, "__doc__"))
  eqS := fun a b => op 42 [a, b] (a = b)
  isType := fun e => match e with | .py "TypeError" _ => true | _ => false
  text := fun o => if o = 254 then cs " x" else [97, o]
  dir := fun o => op 43 [o] (if o = 200 then [cs "b", cs "c", cs "a", cs "d"] else [cs "b"])
  items := fun o => op 44 [o] (if o = 270 then [(cs "c", 295), (cs "b", 296)] else []) }

/-- Wrong `_findclass`: the last part of the name is followed too; the end need not be a class; a module that is not there is an AttributeError. -/
theorem findclassWrong : ¬ Only (FindclassIs Dv) (fun f => do let c ← findclass Dv f; Dv.getO c 240) ∧
    ¬ Only (FindclassIs Dv) (fun f => do let c ← Dv.modGet (← Dv.get f "__module__"); if c = 0 then pure 0 else walk Dv (← Dv.qual (← Dv.get f "__qualname__")) c) ∧
    ¬ Only (FindclassIs Dv) (fun f => do let c ← findclass Dv f; if c = 0 then err "AttributeError" [] else pure c) :=
  ⟨notOnly (findclassE Dv) 210 s0 (by decide +kernel), notOnly (findclassE Dv) 214 s0 (by decide +kernel), notOnly (findclassE Dv) 213 s0 (by decide +kernel)⟩
def FindclassRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : D ω U), Only (FindclassIs W) (findclass W)) ∧ (type_of% findclassWrong)
theorem findclassRow_proven : FindclassRow := ⟨fun _ _ _ W => findclassE W, findclassWrong⟩
/-- Wrong `_finddoc`: the text of `object` counts for a class; the first class ends the search even if its text is None; a function that is not the one in its class passes; `search_in_class` does not matter; the text in `__slots__` is not looked at;
an exception of the first question is None. -/
theorem finddocWrong : ¬ Only (FinddocIs Dv) (fun i => do if ← isA Dv.toI .type i.1 then inMro Dv i.1 (fun b => Dv.get b "__doc__") (· ≠ 201) else finddoc Dv i) ∧
    ¬ Only (FinddocIs Dv) (fun i => do if ← isA Dv.toI .type i.1 then inMro Dv i.1 (fun b => Dv.get b "__doc__") (· = 200) else finddoc Dv i) ∧
    ¬ Only (FinddocIs Dv) (fun i => finddoc { Dv with getO := fun o n => do let _ ← Dv.getO o n; pure i.1 } i) ∧
    ¬ Only (FinddocIs Dv) (fun i => finddoc Dv (i.1, true)) ∧ ¬ Only (FinddocIs Dv) (fun i => finddoc { Dv with inO := fun d n => op 37 [d, n] false } i) ∧
    ¬ Only (FinddocIs Dv) (fun i => tryX (finddoc Dv i) fun _ => some (pure 0)) :=
  ⟨notOnly (finddocE Dv) (200, true) s0 (by decide +kernel), notOnly (finddocE Dv) (200, true) s0 (by decide +kernel), notOnly (finddocE Dv) (212, true) s0 (by decide +kernel), notOnly (finddocE Dv) (200, false) s0 (by decide +kernel),
    notOnly (finddocE Dv) (208, true) s0 (by decide +kernel), notOnly (finddocE Dv) (215, true) s0 (by decide +kernel)⟩
def FinddocRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : D ω U), Only (FinddocIs W) (finddoc W)) ∧ (type_of% finddocWrong)
theorem finddocRow_proven : FinddocRow := ⟨fun _ _ _ W => finddocE W, finddocWrong⟩
/-- Wrong `_getowndoc`: the text of the class counts as its own; every text is that of the class; a missing text is an exception; every exception is None. -/
theorem owndocWrong : ¬ Only (OwndocIs Dv) (fun o => tryX (Dv.ownDoc o) fun e => if Dv.isAttr e then some (pure 0) else none) ∧ ¬ Only (OwndocIs Dv) (fun o => do let _ ← getowndoc Dv o; pure 0) ∧
    ¬ Only (OwndocIs Dv) (fun o => do let _ ← Dv.ownDoc o; getowndoc Dv o) ∧ ¬ Only (OwndocIs Dv) (fun o => tryX (getowndoc Dv o) fun _ => some (pure 0)) :=
  ⟨notOnly (owndocE Dv) 216 s0 (by decide +kernel), notOnly (owndocE Dv) 217 s0 (by decide +kernel), notOnly (owndocE Dv) 219 s0 (by decide +kernel), notOnly (owndocE Dv) 216 { fail := [41] } (by decide +kernel)⟩
def OwndocRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : D ω U), Only (OwndocIs W) (getowndoc W)) ∧ (type_of% owndocWrong)
theorem owndocRow_proven : OwndocRow := ⟨fun _ _ _ W => owndocE W, owndocWrong⟩
/-- Wrong `getdoc`: the text is not cleaned; `_finddoc` is not asked; `fallback_to_class_doc` does not matter; `inherit_class_doc` does not matter; a text that is no str is given. -/
theorem getdocWrong : ¬ Only (GetdocIs Dv) (fun i => do match ← rawDoc Dv i with | none => pure none | some d => if ← Dv.isinst d .str then pure (some (Dv.text d)) else pure none) ∧
    ¬ Only (GetdocIs Dv) (fun i => do let d ← Dv.get i.1 "__doc__"; if ← Dv.isinst d .str then pure (some (cleandoc (Dv.text d))) else pure none) ∧ ¬ Only (GetdocIs Dv) (fun i => getdoc Dv (i.1, true, i.2.2)) ∧
    ¬ Only (GetdocIs Dv) (fun i => getdoc Dv (i.1, i.2.1, true)) ∧ ¬ Only (GetdocIs Dv) (fun i => do match ← rawDoc Dv i with | none => pure none | some d => pure (some (cleandoc (Dv.text d)))) :=
  ⟨notOnly (getdocE Dv) (216, true, true) s0 (by decide +kernel), notOnly (getdocE Dv) (200, true, true) s0 (by decide +kernel), notOnly (getdocE Dv) (216, false, true) s0 (by decide +kernel), notOnly (getdocE Dv) (200, true, false) s0 (by decide +kernel),
    notOnly (getdocE Dv) (218, true, true) s0 (by decide +kernel)⟩
def GetdocRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : D ω U), Only (GetdocIs W) (getdoc W)) ∧ (type_of% getdocWrong)
theorem getdocRow_proven : GetdocRow := ⟨fun _ _ _ W => getdocE W, getdocWrong⟩

/-! ### Members -/

/-- Wrong `_getmembers`: the entries as they come; the names of the bases are not added; a name that the getter does not find is left out without a look at the mro; the predicate does not matter; a name that nobody finds is an error. -/
theorem membersWrong : let G := Dv.getN
    ¬ Only (MembersIs Dv G) (fun i => do let n ← memberNames Dv i.1; memberLoop Dv G i.1 i.2 n.2 n.1 [] []) ∧
    ¬ Only (MembersIs Dv G) (fun i => do let l ← Dv.dir i.1; let _ ← isA Dv.toI .type i.1; let m ← Dv.get i.1 "__mro__"; pure (byName (← memberLoop Dv G i.1 i.2 m l [] []))) ∧
    ¬ Only (MembersIs Dv G) (membersOf { Dv with inN := fun d n => op 39 (d :: n) false } G) ∧ ¬ Only (MembersIs Dv G) (fun i => membersOf Dv G (i.1, 0)) ∧
    ¬ Only (MembersIs Dv G) (fun i => do let l ← membersOf Dv G i; if l.length < 4 then err "AttributeError" [] else pure l) :=
  ⟨notOnly (membersE Dv _) (200, 0) s0 (by decide +kernel), notOnly (membersE Dv _) (200, 0) s0 (by decide +kernel), notOnly (membersE Dv _) (200, 0) s0 (by decide +kernel), notOnly (membersE Dv _) (200, 92) s0 (by decide +kernel),
    notOnly (membersE Dv _) (216, 0) s0 (by decide +kernel)⟩
/-- `getmembers` has `getattr` as the getter and `getmembers_static` has `getattr_static`; neither has the other one, and none has a getter that finds nothing. -/
def Noisy : D Sm Nat := { Dv with getN := fun o n => op 32 (o :: n) 290 }
def nothing : Nat → PStr → M Sm Nat Nat := fun _ _ => err "AttributeError" []
theorem getterWrong : ¬ Only (MembersIs Noisy Noisy.getN) (getmembersStatic Noisy Sta) ∧ ¬ Only (MembersIs Noisy Noisy.getN) (membersOf Noisy nothing) ∧ ¬ Only (MembersIs Noisy Noisy.getN) (fun _ => pure []) ∧
    ¬ Only (MembersIs Noisy fun o a s => (getattrStatic Sta o a none, s)) (getmembers Noisy) ∧ ¬ Only (MembersIs Noisy fun o a s => (getattrStatic Sta o a none, s)) (membersOf Noisy fun _ _ => pure 7) ∧
    ¬ Only (MembersIs Noisy fun o a s => (getattrStatic Sta o a none, s)) (fun _ => pure []) :=
  ⟨notOnly (membersE _ _) (216, 0) s0 (by decide +kernel), notOnly (membersE _ _) (216, 0) s0 (by decide +kernel), notOnly (membersE _ _) (216, 0) s0 (by decide +kernel), notOnly (membersE _ _) (216, 0) s0 (by decide +kernel),
    notOnly (membersE _ _) (216, 0) s0 (by decide +kernel), notOnly (membersE _ _) (216, 0) s0 (by decide +kernel)⟩
def MembersRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : D ω U), (∀ g, Only (MembersIs W g) (membersOf W g)) ∧ Only (MembersIs W W.getN) (getmembers W) ∧
    ∀ E : Stat U, Only (MembersIs W fun o a s => (getattrStatic E o a none, s)) (getmembersStatic W E)) ∧ (type_of% membersWrong) ∧ (type_of% getterWrong)
theorem membersRow_proven : MembersRow := ⟨fun _ _ _ W => ⟨membersE W, membersE W _, fun _ => membersE W _⟩, membersWrong, getterWrong⟩
end PyLean.CoreLibs.InspectMod
