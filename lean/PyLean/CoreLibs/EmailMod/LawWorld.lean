import PyLean.CoreLibs.EmailMod.Base

/-!
Worlds in which the outside does what Python does, for the laws. A value is built from texts, numbers, tuples, lists and named objects. `Out S` says what the outside does with a state `S`: what an attribute is, what setting it changes, and what each call gives. Iterators are the same in all: `iter(x)` for a list, or for an object that `view` shows as a list, is a new
iterator over the items that are there now, and `next` takes the first item off it.
-/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX)

inductive Val where
  | none
  | bool (b : Bool)
  | int (i : Int)
  | str (t : T)
  | tup (l : List Val)
  | lst (l : List Val)
  /-- A named object -/
  | obj (n : String)
  | clo (n : String) (l : List Val)
  | exc (n : String) (l : List Val)
  | iter (i : Nat)
  deriving Inhabited
namespace Val
def isNone : Val → Bool | .none => true | _ => false
def truth : Val → Bool
  | .none => false | .bool b => b | .int i => i != 0 | .str t => !t.isEmpty | .tup l => !l.isEmpty | .lst l => !l.isEmpty | _ => true
end Val
structure Store (S : Type) where
  s : S
  its : List (List Val)
/-- What the outside does. A call gives a value or an exception, and a new state. -/
structure Out' (S : Type) where
  attr : String → Val → S → Val
  setattr : String → Val → Val → S → S
  call : String → List Val → S → Except Val Val × S
  num : String → List Val → S → Int
  test : String → List Val → S → Bool
  same : Val → Val → Bool
  isExc : String → Val → Bool
  view : Val → S → Option (List Val)
section
variable {S : Type}
abbrev LM (S : Type) := M (Store S) Val
def pairOf : Val → LM S (Val × Val)
  | .tup [a, b] => pure (a, b)
  | _ => raise (.exc "ValueError" [])
def callOf (E : Out' S) (n : String) (a : List Val) : LM S Val := fun u =>
  if n = "iter(_)" then match (a.head?.bind fun x => match x with | .lst l => some l | x => E.view x u.s) with
    | some l => (.ok (.iter u.its.length), { u with its := u.its ++ [l] })
    | none => (.error (.exc "TypeError" []), u)
  else let r := E.call n a u.s; (r.1, { u with s := r.2 })
def nextOf : Val → LM S (Option Val)
  | .iter i => fun u => match u.its[i]? with
    | some (x :: r) => (.ok (some x), { u with its := u.its.set i r })
    | _ => (.ok none, u)
  | _ => raise (.exc "TypeError" [])
def Out'.W (E : Out' S) : World (Store S) Val where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup := .tup
  lst := .lst
  glob := .obj
  clo := .clo
  exc := .exc
  isNone := Val.isNone
  isNone_none := rfl
  same := E.same
  isExc := E.isExc
  attr n o := fun u => (.ok (E.attr n o u.s), u)
  setattr n o v := fun u => (.ok (), { u with s := E.setattr n o v u.s })
  call := callOf E
  num n a := fun u => (.ok (E.num n a u.s), u)
  test n a := fun u => (.ok (E.test n a u.s), u)
  callKw _ _ _ := raise (.exc "TypeError" [])
  truth o := pure o.truth
  text o := match o with | .str t => pure t | _ => pure []
  repr _ := pure []
  items o := match o with | .tup l => pure l | .lst l => pure l | _ => raise (.exc "TypeError" [])
  pair := pairOf
  triple o := match o with | .tup [a, b, c] => pure (a, b, c) | _ => raise (.exc "ValueError" [])
  next := nextOf
  out := .exc "out of fuel" []

variable (E : Out' S) {β γ : Type}
theorem next_cons (s : S) (b : List (List Val)) (x : Val) (r : List Val) : E.W.next (.iter b.length) ⟨s, b ++ [x :: r]⟩ = (.ok (some x), ⟨s, b ++ [r]⟩) := by
  have h : (b ++ [x :: r])[b.length]? = some (x :: r) := by simp
  have h' : (b ++ [x :: r]).set b.length r = b ++ [r] := by simp
  dsimp only [Out'.W]; unfold nextOf; dsimp only; rw [h]; dsimp only; rw [h']
theorem next_nil (s : S) (b : List (List Val)) : E.W.next (.iter b.length) ⟨s, b ++ [[]]⟩ = (.ok none, ⟨s, b ++ [[]]⟩) := by
  have h : (b ++ [([] : List Val)])[b.length]? = some [] := by simp
  dsimp only [Out'.W]; unfold nextOf; dsimp only; rw [h]
theorem iter_lst (l : List Val) (s : S) (b : List (List Val)) : E.W.call "iter(_)" [.lst l] ⟨s, b⟩ = (.ok (.iter b.length), ⟨s, b ++ [l]⟩) := by
  dsimp only [Out'.W]
  simp [callOf]
theorem iter_view {x : Val} {l : List Val} {s : S} (b : List (List Val)) (h : E.view x s = some l) (hx : ∀ l, x ≠ .lst l) : E.W.call "iter(_)" [x] ⟨s, b⟩ = (.ok (.iter b.length), ⟨s, b ++ [l]⟩) := by
  dsimp only [Out'.W]
  cases x <;> simp_all [callOf]
theorem call_eq {n : String} (h : n ≠ "iter(_)") (a : List Val) (s : S) (b : List (List Val)) : E.W.call n a ⟨s, b⟩ = ((E.call n a s).1, ⟨(E.call n a s).2, b⟩) := by
  dsimp only [Out'.W]
  simp [callOf, h]

/-- A loop whose passes only compute: the fold over the items -/
theorem over_pure {n : Nat} {o : Val} {l : List Val} {body : β → Val → LM S β} {f : β → Val → β} (hb : ∀ b x u, x ∈ l → body b x u = (.ok (f b x), u)) (hn : l.length < n) {s : S} {b : List (List Val)}
    (ho : E.W.call "iter(_)" [o] ⟨s, b⟩ = (.ok (.iter b.length), ⟨s, b ++ [l]⟩)) (v : β) :
    over E.W n o v body ⟨s, b⟩ = (.ok (l.foldl f v), ⟨s, b ++ [[]]⟩) := by
  have key : ∀ (l : List Val) (n : Nat) (v : β), l.length < n → (∀ b x u, x ∈ l → body b x u = (.ok (f b x), u)) →
      forX E.W body (.iter b.length) n v ⟨s, b ++ [l]⟩ = (.ok (l.foldl f v), ⟨s, b ++ [[]]⟩) := by
    intro l; induction l with
    | nil =>
      intro n v hn _; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      simp only [forX, whileX, PyLean.CoreLibs.Cli.bind_run, next_nil]; rfl
    | cons x r ih =>
      intro n v hn hb; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      have := ih n (f v x) (by simp at hn; omega) fun b y u hy => hb b y u (List.mem_cons_of_mem _ hy)
      unfold forX at this ⊢
      unfold whileX
      simp only [PyLean.CoreLibs.Cli.bind_run, next_cons, hb v x _ (List.mem_cons_self ..), PyLean.CoreLibs.Cli.pure_run]
      exact this
  unfold over
  simp only [PyLean.CoreLibs.Cli.bind_run, ho]
  exact key l n v hn hb

/-- The first item that ends the loop, with its value, and what is left -/
def runE (f : β → Val → β ⊕ γ) (fin : β → γ) : List Val → β → γ × List Val
  | [], b => (fin b, [])
  | x :: r, b => match f b x with
    | .inl b => runE f fin r b
    | .inr c => (c, r)
theorem overE_pure {n : Nat} {o : Val} {l : List Val} {body : β → Val → LM S (β ⊕ γ)} {f : β → Val → β ⊕ γ} {fin : β → γ} (hb : ∀ b x u, x ∈ l → body b x u = (.ok (f b x), u)) (hn : l.length < n) {s : S} {b : List (List Val)}
    (ho : E.W.call "iter(_)" [o] ⟨s, b⟩ = (.ok (.iter b.length), ⟨s, b ++ [l]⟩)) (v : β) :
    overE E.W n o v body fin ⟨s, b⟩ = (.ok (runE f fin l v).1, ⟨s, b ++ [(runE f fin l v).2]⟩) := by
  unfold overE
  simp only [PyLean.CoreLibs.Cli.bind_run, ho]
  generalize hG : (fun v : β => _) = G
  have h1 : ∀ v x r, G v ⟨s, b ++ [x :: r]⟩ = body v x ⟨s, b ++ [r]⟩ := by intro v x r; rw [← hG]; simp only [PyLean.CoreLibs.Cli.bind_run, next_cons]
  have h0 : ∀ v, G v ⟨s, b ++ [[]]⟩ = (.ok (.inr (fin v)), ⟨s, b ++ [[]]⟩) := by intro v; rw [← hG]; simp only [PyLean.CoreLibs.Cli.bind_run, next_nil]; rfl
  have key : ∀ (l : List Val) (n : Nat) (v : β), l.length < n → (∀ b x u, x ∈ l → body b x u = (.ok (f b x), u)) →
      whileX E.W G n v ⟨s, b ++ [l]⟩ = (.ok (runE f fin l v).1, ⟨s, b ++ [(runE f fin l v).2]⟩) := by
    intro l; induction l with
    | nil =>
      intro n v hn _; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      simp only [whileX, PyLean.CoreLibs.Cli.bind_run, h0]; rfl
    | cons x r ih =>
      intro n v hn hb; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      unfold whileX
      simp only [PyLean.CoreLibs.Cli.bind_run, h1, hb v x _ (List.mem_cons_self ..)]
      rcases hf : f v x with w | c
      · have := ih n w (by simp at hn; omega) fun b y u hy => hb b y u (List.mem_cons_of_mem _ hy)
        simp only [runE, hf]; exact this
      · simp only [runE, hf]; rfl
  exact key l n v hn hb
end
end PyLean.CoreLibs.EmailMod
