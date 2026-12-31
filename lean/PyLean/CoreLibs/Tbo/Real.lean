import PyLean.CoreLibs.Tbo.Deep
import PyLean.CoreLibs.Exs.Real

/-! The world of the difftest: that of Exs/Real.lean with tracebacks, frames and code objects -/

namespace PyLean.CoreLibs.Tbo.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs PyLean.CoreLibs.Exs.Real PyLean.CoreLibs.Tbo
open PyLean.CoreLibs.Osv (codes u8)

/-- The class 21 is that of frames. -/
def more : Array Cls := #[{ name := "frame", base := 19 }]
/-- A code object as co_lines() shows it: its first line, and from, to and line of each range of bytes -/
structure Code where
  first : Int
  lines : List (Nat × Nat × Option Int)
  instr : Int
/-- A frame `by_ [k]` is the k-th of the case, or for k ≥ 1000 the one that the state keeps in the list k - 1000 as code and line; a traceback `tb k` is the list k with next, frame, lasti and lineno, and None for NULL. -/
def fields (t : V) (s : T) : List V := match t with | .tb k => s.out.seqs.getD k [] | _ => []
def first : List V → Option V | .tb k :: _ => some (.tb k) | _ => none
def num (v : V) : Int := match v with | .i n => n | _ => 0
def setNext (t : V) (v : Option V) (s : T) : T := match t with
  | .tb k => { s with out := { s.out with seqs := s.out.seqs.modify k fun l => v.getD .none :: l.drop 1 } }
  | _ => s
section
variable (C : Array Cls) (F : List Code)
def codeAt (f : V) (s : T) : Code := match f with
  | .by_ [k] => if k < 1000 then F.getD k ⟨0, [], 0⟩ else match s.out.seqs.getD (k - 1000) [] with
    | .t c :: _ => let n := num ((s.out.seqs.getD c []).getD 2 .none); ⟨n, [(0, 8, some n)], 1⟩
    | _ => ⟨0, [], 0⟩
  | _ => ⟨0, [], 0⟩
/-- PyCode_Addr2Line() -/
def addr (c : Code) (a : Int) : Int := if a < 0 then c.first else match c.lines.find? fun (x, y, _) => x ≤ a ∧ a < y with
  | some (_, _, some n) => n
  | _ => -1
def typeOf (v : V) (s : T) : V := match v with | .by_ _ => .c 21 | v => Exs.Real.typeOf C v s
def world : World V Out where
  toWorld := { Exs.Real.world C #[] with typeOf := typeOf C }
  valueError := .c 5
  isTb v _ := match v with | .tb _ => true | _ => false
  isFrame v _ := match v with | .by_ _ => true | _ => false
  next t s := first (fields t s)
  frame t s := (fields t s).getD 1 .none
  lasti t s := num ((fields t s).getD 2 .none)
  lineno t s := num ((fields t s).getD 3 .none)
  setNext := setNext
  newTb n f i l s := (.ok (.tb s.out.seqs.size), { s with out := { s.out with seqs := s.out.seqs.push [n.getD .none, f, .i i, .i l] } })
  lineAt f a s := addr (codeAt F f s) a
  instr f s := (codeAt F f s).instr
  int n := ret (.i n)
  strList l s := let (v, s) := newTuple (l.map fun x => .s (codes x)) s; (.ok v, s)
  newDict := ret (.by_ [])
  newCode file func line := thn (decode func) fun f s => let (v, s) := newTuple [.s (file.map fun c => if c = 255 then 0xdcff else c), f, .i line] s; (.ok v, s)
  newFrame c _ s := (.ok (.by_ [1000 + s.out.seqs.size]), { s with out := { s.out with seqs := s.out.seqs.push [c, .none] } })
  setLine f n s := match f with | .by_ [k] => { s with out := { s.out with seqs := s.out.seqs.modify (k - 1000) fun l => [l.getD 0 .none, .i n] } } | _ => s
end
/-- With a state whose tracebacks are only such: the assignment changes the one field. -/
theorem field_world {C F} : ∀ t v s, (∀ w, v = some w → ∃ k, w = .tb k) → (∀ k, t = .tb k → k < s.out.seqs.size) → (∃ k, t = .tb k) → Field (world C F) t v s := by
  rintro _ v s hv hs ⟨k, rfl⟩ a
  have hk := hs k rfl
  show first (fields a (setNext (.tb k) v s)) = if a = .tb k then v else first (fields a s)
  cases a with
  | tb j =>
    by_cases e : j = k
    · subst e
      rw [if_pos rfl]
      show first ((s.out.seqs.modify j _).getD j []) = v
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, if_pos rfl, Array.getElem?_eq_getElem hk]
      cases v with
      | none => rfl
      | some w => obtain ⟨i, rfl⟩ := hv w rfl; rfl
    · rw [if_neg fun h => e (by cases h; rfl)]
      show first ((s.out.seqs.modify k _).getD j []) = first (s.out.seqs.getD j [])
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, if_neg fun h => e h.symm, ← Array.getD_eq_getD_getElem?]
  | _ => rw [if_neg nofun]; rfl
end PyLean.CoreLibs.Tbo.Real
