import PyLean.CoreLibs.ValMod.Run
import PyLean.CoreLibs.EmailMod.Base

/-!
The world of values with iterators, lists that a body changes and attributes that it sets: the state has the attributes that are set and the cells. `iter(x)` gives the number of a new cell with the items that are left; `[]` gives the number of a new empty list.
-/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

structure St where
  attrs : List (String × V)
  cells : List (List V)
abbrev M1 := M St V V
def cellV (i : Nat) : V := .obj "cell" [("i", .int i)]
def cellOf : V → Option Nat | .obj "cell" [("i", .int i)] => some i.toNat | _ => none
def newCell (l : List V) : M1 := fun s => (.ok (cellV s.cells.length), { s with cells := s.cells ++ [l] })
def elems : V → Option (List V) | .lst l => some l | .tup l => some l | _ => none
def iterT (n : String) (a : List V) : Option M1 := match n, a with
  | "iter(_)", [v] => (elems v).map newCell
  | "[]", [] => some (newCell [])
  | "_.append(_)", [c, v] => (cellOf c).map fun i s => (.ok .none, { s with cells := s.cells.modify i (· ++ [v]) })
  | _, _ => none
table iterT
def nextV (v : V) : M St V (Option V) := match cellOf v with
  | none => unmodelled
  | some i => fun s => match s.cells[i]? with
    | some (x :: r) => (.ok (some x), { s with cells := s.cells.set i r })
    | _ => (.ok none, s)
/-- An attribute of the object `self`, first of those that the body has set -/
def attrI (n : String) (v : V) : M1 := match v with
  | .name "self" => fun s => match look n s.attrs with | some x => (.ok x, s) | none => unmodelled s
  | v => attrV n v
def setI (n : String) (o v : V) : M St V Unit := match o with
  | .name "self" => fun s => (.ok (), { s with attrs := (n, v) :: s.attrs })
  | _ => unmodelled
def vI (l : Tbl St) (t : TTbl) (g : List (String × V) := []) : World St V := { vW (also iterT l) t g with next := nextV, attr := attrI, setattr := setI }

section
variable {l : Tbl St} {t : TTbl} {g : List (String × V)}
@[vrun] theorem i_call (n : String) (a : List V) : (vI l t g).call n a = (also iterT l n a).getD unmodelled := rfl
@[vrun] theorem i_test (n : String) (a : List V) : (vI l t g).test n a = match t n a with | some b => pure b | none => unmodelled := rfl
@[vrun] theorem i_num (n : String) (a : List V) : (vI l t g).num n a = numV n a := rfl
@[vrun] theorem i_attr (n : String) (v : V) : (vI l t g).attr n v = attrI n v := rfl
@[vrun] theorem i_setattr (n : String) (o v : V) : (vI l t g).setattr n o v = setI n o v := rfl
@[vrun] theorem i_glob (n : String) : (vI l t g).glob n = (look n g).getD (.name n) := rfl
@[vrun] theorem i_truth (v : V) : (vI l t g).truth v = pure (truthV v) := rfl
@[vrun] theorem i_items (v : V) : (vI l t g).items v = itemsV v := rfl
@[vrun] theorem i_none : (vI l t g).none = .none := rfl
@[vrun] theorem i_bool (b : Bool) : (vI l t g).bool b = .bool b := rfl
@[vrun] theorem i_int (b : Int) : (vI l t g).int b = .int b := rfl
@[vrun] theorem i_str (b : T) : (vI l t g).str b = .str b := rfl
@[vrun] theorem i_s (n : String) : World.s (vI l t g) n = .str (cs n) := rfl
@[vrun] theorem i_tup (b : List V) : (vI l t g).tup b = .tup b := rfl
@[vrun] theorem i_lst (b : List V) : (vI l t g).lst b = .lst b := rfl
@[vrun] theorem i_clo (n : String) (b : List V) : (vI l t g).clo n b = .clo n b := rfl
@[vrun] theorem i_exc (n : String) (b : List V) : (vI l t g).exc n b = .exc n b := rfl
@[vrun] theorem i_isNone (v : V) : (vI l t g).isNone v = isNoneV v := id rfl
@[vrun] theorem i_isExc (n : String) (v : V) : (vI l t g).isExc n v = isExcV n v := rfl
@[vrun] theorem i_self (n : String) (s : St) : attrI n (.name "self") s = match look n s.attrs with | some x => (.ok x, s) | none => unmodelled s := rfl
@[vrun] theorem i_obj (n c : String) (l : List (String × V)) : attrI n (.obj c l) = attrV n (.obj c l) := rfl
@[vrun] theorem i_set (n : String) (v : V) (s : St) : setI n (.name "self") v s = (.ok (), { s with attrs := (n, v) :: s.attrs }) := rfl
/-- What a loop gives: `step` for each item until one ends it, else `fin` -/
def loopR {β γ : Type} (step : β → V → β ⊕ γ) (fin : β → γ) : List V → β → γ
  | [], b => fin b
  | x :: r, b => match step b x with | .inl b => loopR step fin r b | .inr c => c
/-- The items that such a loop leaves in the iterator -/
def leftR {β γ : Type} (step : β → V → β ⊕ γ) : List V → β → List V
  | [], _ => []
  | x :: r, b => match step b x with | .inl b => leftR step r b | .inr _ => r
theorem over_run {β γ : Type} (n : Nat) (o : V) (xs : List V) (ho : elems o = some xs) (hn : xs.length < n) (b : β) (body : β → V → M St V (β ⊕ γ)) (fin : β → γ) (step : β → V → β ⊕ γ)
    (hb : ∀ b, ∀ x ∈ xs, ∀ s, body b x s = (.ok (step b x), s)) (s : St) : overE (vI l t g) n o b body fin s = (.ok (loopR step fin xs b), { s with cells := s.cells ++ [leftR step xs b] }) := by
  have key : ∀ (f : β → M St V (β ⊕ γ)), (∀ b s0 x s', (vI l t g).next (cellV s.cells.length) s0 = (.ok (some x), s') → f b s0 = body b x s') → (∀ b s0 s', (vI l t g).next (cellV s.cells.length) s0 = (.ok none, s') → f b s0 = (.ok (.inr (fin b)), s')) →
      ∀ (n : Nat) (xs : List V), (∀ b, ∀ x ∈ xs, ∀ s, body b x s = (.ok (step b x), s)) → xs.length < n → ∀ b, whileX (vI l t g) f n b { s with cells := s.cells ++ [xs] } = (.ok (loopR step fin xs b), { s with cells := s.cells ++ [leftR step xs b] }) := by
    intro f h1 h2 n
    have hnext : ∀ xs : List V, (vI l t g).next (cellV s.cells.length) { s with cells := s.cells ++ [xs] } = (match (generalizing := false) xs with | x :: r => (.ok (some x), { s with cells := s.cells ++ [r] }) | [] => (.ok none, { s with cells := s.cells ++ [xs] })) := by
      intro xs
      show nextV (cellV s.cells.length) { s with cells := s.cells ++ [xs] } = _
      unfold nextV
      simp only [cellV, cellOf, Int.toNat_natCast]
      cases xs <;> simp
    induction n with
    | zero => intro xs _ h; omega
    | succ n ih =>
      intro xs hb hn b
      unfold whileX
      rw [bind_run]
      cases xs with
      | nil => rw [h2 b _ _ (hnext [])]; rfl
      | cons x r =>
        rw [h1 b _ _ _ (hnext (x :: r)), hb b x (by simp)]
        dsimp only
        unfold loopR leftR
        cases hs : step b x with
        | inr c => rfl
        | inl b' => exact ih r (fun b x hx => hb b x (by simp [hx])) (by simp at hn; omega) b'
  unfold overE
  rw [bind_run]
  have : (vI l t g).call "iter(_)" [o] s = (.ok (cellV s.cells.length), { s with cells := s.cells ++ [xs] }) := by
    show ((also iterT l "iter(_)" [o]).getD unmodelled) s = _
    simp only [also, iterT, ho, Option.map_some, Option.getD_some]; rfl
  rw [this]
  dsimp only
  refine key _ (fun b s0 x s' h => ?_) (fun b s0 s' h => ?_) n xs hb hn b
  · rw [bind_run, h]
  · rw [bind_run, h]; rfl
end
end PyLean.CoreLibs.ValMod
