import PyLean.TextLibs.Fi.Read
import PyLean.TextLibs.Hs.Log

/-! `a + b`, `a += b` and `a -= 1` for the values of these models (Objects/abstract.c:1127-1220, 1310-1350): numbers, texts, bytes, tuples and lists are computed here with their texts of a TypeError, and an object is asked. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- What kind of value v is for `+`: an int or a bool, a float, a text, bytes or a bytearray, a tuple, a list, or another one that has no `+` (None and a dict) -/
inductive Kd | num (i : Int) | flt (x : F64) | str (t : T) | raw (t : T) | tup (l : List V) | lst (l : List V) | other
/-- The members of a list, also of one that the body made -/
def lstIn : V → Option (List V) | .dict v => (inner (.dict v)).members | _ => none
def kdOf (v : V) : Kd := match numOf v with
  | some i => .num i
  | none => match fltOf v with
    | some x => .flt x
    | none => match v with
      | .str t => .str t
      | v => match rawIn v with
        | some t => .raw t
        | none => if isTuple v = true then .tup (v.members.getD []) else match lstIn v with | some l => .lst l | none => .other
def bigX : X := builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float")
/-- An int as a float; one that rounds to 2 ** 1024 or more has none (Objects/longobject.c:3570-3596). -/
def asF (i : Int) (f : F64 → F64) : Except X V := if (F64.ofInt i).isInf = true then .error bigX else .ok (fltV (f (F64.ofInt i)))
def noOpX (op : String) (a b : V) : X := typeX (cs ("unsupported operand type(s) for " ++ op ++ ": '") ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'"))))
def onlyX (k : String) (b : V) : X := typeX (cs ("can only concatenate " ++ k ++ " (not \"") ++ (kindName b ++ cs ("\") to " ++ k)))
def noConcatX (a b : V) : X := typeX (cs "can't concat " ++ (kindName b ++ (cs " to " ++ kindName a)))
def notIterK (b : V) : X := typeX (cs "'" ++ (kindName b ++ cs "' object is not iterable"))
/-- a and b are no objects; s names a new list. -/
def plusV (op : String) (a b : V) (s : S) : Except X V := match kdOf a, kdOf b with
  | .num i, .num j => .ok (.int (i + j))
  | .flt x, .flt z => .ok (fltV (F64.add x z))
  | .flt x, .num j => asF j (F64.add x)
  | .num i, .flt z => asF i fun x => F64.add x z
  | .str t, .str u => .ok (.str (t ++ u))
  | .str _, _ => .error (onlyX "str" b)
  | .raw t, .raw u => .ok (.dict (.cons (.meth (kindName a)) (.cons (.str (t ++ u)) .nil)))
  | .raw _, _ => .error (noConcatX a b)
  | .tup l, .tup m => .ok (V.list (l ++ m))
  | .tup _, _ => .error (onlyX "tuple" b)
  | .lst l, _ => if op = "+=" then (match Fi.itemsT b with | some m => .ok (refill a (V.list (l ++ m))) | none => .error (notIterK b)) else (match kdOf b with | .lst m => .ok (newV s 0 (V.list (l ++ m))) | _ => .error (onlyX "list" b))
  | _, _ => .error (noOpX op a b)
/-- `a + b` or `a += b`, by op. An object on the left is asked for op; one on the right only for its `+`. -/
def plusM (op : String) (a b : V) : M V := if isObj a = true then call op [a, b] else if isObj b = true then call "+" [a, b] else fun _ s => (plusV op a b s, s)

/-- r is `a + b` or `a += b` of two values that are no objects: a clause for each kind of a. -/
def PlusV (op : String) (a b : V) (s : S) (r : Except X V) : Prop :=
  (∀ i, kdOf a = .num i → (∀ j, kdOf b = .num j → r = .ok (.int (i + j))) ∧ (∀ z, kdOf b = .flt z → ((F64.ofInt i).isInf = true → r = .error (builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float"))) ∧ (¬(F64.ofInt i).isInf = true → r = .ok (fltV (F64.add (F64.ofInt i) z)))) ∧
    ((∀ j, kdOf b ≠ .num j) → (∀ z, kdOf b ≠ .flt z) → r = .error (typeX (cs ("unsupported operand type(s) for " ++ op ++ ": '") ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'"))))))) ∧
  (∀ x, kdOf a = .flt x → (∀ z, kdOf b = .flt z → r = .ok (fltV (F64.add x z))) ∧ (∀ j, kdOf b = .num j → ((F64.ofInt j).isInf = true → r = .error (builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float"))) ∧ (¬(F64.ofInt j).isInf = true → r = .ok (fltV (F64.add x (F64.ofInt j))))) ∧
    ((∀ j, kdOf b ≠ .num j) → (∀ z, kdOf b ≠ .flt z) → r = .error (typeX (cs ("unsupported operand type(s) for " ++ op ++ ": '") ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'"))))))) ∧
  (∀ t, kdOf a = .str t → (∀ u, kdOf b = .str u → r = .ok (.str (t ++ u))) ∧ ((∀ u, kdOf b ≠ .str u) → r = .error (typeX (cs "can only concatenate str (not \"" ++ (kindName b ++ cs "\") to str"))))) ∧
  (∀ t, kdOf a = .raw t → (∀ u, kdOf b = .raw u → r = .ok (.dict (V.list [.meth (kindName a), .str (t ++ u)]))) ∧ ((∀ u, kdOf b ≠ .raw u) → r = .error (typeX (cs "can't concat " ++ (kindName b ++ (cs " to " ++ kindName a)))))) ∧
  (∀ l, kdOf a = .tup l → (∀ m, kdOf b = .tup m → r = .ok (V.list (l ++ m))) ∧ ((∀ m, kdOf b ≠ .tup m) → r = .error (typeX (cs "can only concatenate tuple (not \"" ++ (kindName b ++ cs "\") to tuple"))))) ∧
  (∀ l, kdOf a = .lst l → (op = "+=" → (∀ m, Fi.itemsT b = some m → r = .ok (refill a (V.list (l ++ m)))) ∧ (Fi.itemsT b = none → r = .error (typeX (cs "'" ++ (kindName b ++ cs "' object is not iterable"))))) ∧
    (¬op = "+=" → (∀ m, kdOf b = .lst m → r = .ok (newV s 0 (V.list (l ++ m)))) ∧ ((∀ m, kdOf b ≠ .lst m) → r = .error (typeX (cs "can only concatenate list (not \"" ++ (kindName b ++ cs "\") to list")))))) ∧
  (kdOf a = .other → r = .error (typeX (cs ("unsupported operand type(s) for " ++ op ++ ": '") ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'"))))))
theorem items_iff {b : V} {r : Except X V} {f : List V → V} {e : X} : ((∀ m, Fi.itemsT b = some m → r = .ok (f m)) ∧ (Fi.itemsT b = none → r = .error e)) ↔ r = (match Fi.itemsT b with | some m => .ok (f m) | none => .error e) := by
  refine Fi.some_cases.trans ?_; cases Fi.itemsT b <;> exact Iff.rfl
theorem plusV_iff {op a b s r} : PlusV op a b s r ↔ r = plusV op a b s := by
  unfold PlusV plusV asF
  cases kdOf a with
  | lst l => by_cases h : op = "+="
             · simp only [h, if_true, reduceCtorEq, false_implies, implies_true, true_and, and_true, Kd.lst.injEq, forall_eq', not_true_eq_false, true_implies]; exact items_iff
             · cases kdOf b <;> simp [h, onlyX, typeX]
  | _ => cases kdOf b <;> simp [bigX, noOpX, onlyX, noConcatX, V.list, typeX] <;> split <;> simp_all
def PlusAt {β : Type} (op : String) (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj a = true → On (w.ask op [a, b] s) y K) ∧ (¬isObj a = true → (isObj b = true → On (w.ask "+" [a, b] s) y K) ∧ (¬isObj b = true →
  ∀ r, PlusV op a b s r → (∀ v, r = .ok v → K v s) ∧ ∀ e, r = .error e → y = (.error e, s)))
theorem plusAt_iff {β : Type} {op a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PlusAt op a b w s y K ↔ y = Then (plusM op a b w s) k := by
  unfold PlusAt plusM; rw [ite_run, then_ite, ite_run, then_ite]; refine if_iff (on_iff h) (if_iff (on_iff h) ?_)
  rw [one_iff fun _ => plusV_iff]; cases plusV op a b s with
  | ok v => exact Iff.trans ⟨fun g => g.1 v rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ e => by cases e⟩⟩ (h _ _)
  | error e => exact ⟨fun g => g.2 e rfl, fun g => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact g⟩⟩

/-- `v -= 1`: an object is asked for `-=`, a float goes by the subtraction of IEEE 754, and no other value but an int has a `-`. -/
def lessOne (v : V) : M V := if isObj v = true then call "-=" [v, .int 1] else match kdOf v with | .num i => return .int (i - 1) | .flt x => return fltV (F64.sub x (F64.ofInt 1)) | _ => raise (typeX (cs "unsupported operand type(s) for -=: '" ++ (kindName v ++ cs "' and 'int'")))
def LessOne {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "-=" [v, .int 1] s) y K) ∧ (¬isObj v = true →
  (∀ i, kdOf v = .num i → K (.int (i - 1)) s) ∧ (∀ x, kdOf v = .flt x → K (fltV (F64.sub x (F64.ofInt 1))) s) ∧ ((∀ i, kdOf v ≠ .num i) → (∀ x, kdOf v ≠ .flt x) → y = (.error (typeX (cs "unsupported operand type(s) for -=: '" ++ (kindName v ++ cs "' and 'int'"))), s)))
theorem lessOne_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LessOne v w s y K ↔ y = Then (lessOne v w s) k := by
  unfold LessOne lessOne; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  cases kdOf v <;> simp [pure_run, then_ok, raise_run, then_error, h]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk
