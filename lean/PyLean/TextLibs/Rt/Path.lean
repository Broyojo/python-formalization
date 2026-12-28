import PyLean.TextLibs.Rt.Log2
import PyLean.TextLibs.Pl.Pure

/-! `suffixes`, `_parse_pattern` and `as_uri` of `PurePath`, Lib/pathlib/__init__.py, on actual texts, on POSIX -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- `t.split(c)` for one character -/
def cut (c : Nat) : T → List T
  | [] => [[]]
  | x :: t => if x = c then [] :: cut c t else match cut c t with
    | [] => [[x]]
    | l :: r => (x :: l) :: r
theorem cut_none (c : Nat) : ∀ w : T, c ∉ w → cut c w = [w]
  | [], _ => rfl
  | x :: w, h => by simp at h; rw [cut, if_neg (Ne.symm h.1), cut_none c w h.2]
theorem cut_app (c : Nat) (t : T) : ∀ w : T, c ∉ w → cut c (w ++ c :: t) = w :: cut c t
  | [], _ => by rw [List.nil_append, cut, if_pos rfl]
  | x :: w, h => by simp at h; rw [List.cons_append, cut, if_neg (Ne.symm h.1), cut_app c t w h.2]
/-- Pieces with the character `c` between them -/
def glued (c : Nat) (first : T) (l : List T) : T := first ++ l.flatMap (c :: ·)
theorem cut_glued (c : Nat) : ∀ (l : List T) (first : T), c ∉ first → (∀ x ∈ l, c ∉ x) → cut c (glued c first l) = first :: l
  | [], first, h, _ => by unfold glued; rw [List.flatMap_nil, List.append_nil, cut_none c first h]
  | x :: l, first, h, hl => by
    have : glued c first (x :: l) = first ++ c :: glued c x l := by simp [glued]
    rw [this, cut_app c _ first h, cut_glued c l x (hl x (by simp)) fun y hy => hl y (by simp [hy])]
/-- Each text is made of such pieces. -/
theorem glued_all (c : Nat) : ∀ t : T, ∃ first l, t = glued c first l ∧ c ∉ first ∧ ∀ x ∈ l, c ∉ x
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | x :: t => by
    obtain ⟨f, l, e, h, hl⟩ := glued_all c t
    by_cases hx : x = c
    · exact ⟨[], f :: l, by rw [e, hx]; simp [glued], by simp, by simpa using ⟨h, hl⟩⟩
    · exact ⟨x :: f, l, by rw [e]; simp [glued], by simp [Ne.symm hx, h], hl⟩

/-- `quote_from_bytes(b)` with the usual safe characters, Lib/urllib/parse.py: letters, digits and `_.-~/` stay, any other byte is `%XX`. -/
def plainB (c : Nat) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || (48 ≤ c && c ≤ 57) || c == 95 || c == 46 || c == 45 || c == 126 || c == 47
def hexU (d : Nat) : Nat := if d < 10 then 48 + d else 55 + d
def quoteB (b : T) : T := b.flatMap fun c => if plainB c = true then [c] else [37, hexU (c / 16), hexU (c % 16)]
/-- `fs` is what `os.fsencode` gives for a text; the text of the path is the attribute `str` of its object. -/
def purT (fs : T → T) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.lstrip(_)", [.str t, .str [c]] => some (pure (.str (t.dropWhile (· == c))))
  | "_.split(_)", [.str t, .str [c]] => some (pure (.lst ((cut c t).map .str)))
  | "_.splitroot(_)", [_, .str t] => some (pure (match Os.splitroot t with | (r, t) => .tup [.str [], .str r, .str t]))
  | "_.endswith(_)", [.str t, .str u] => some (pure (.bool (u.isSuffixOf t)))
  | "str(_)", [.str t] => some (pure (.str t))
  | "str(_)", [.obj k] => some (attrV "str" (.obj k))
  | "import warnings", [] => some (pure .none)
  | "warnings._deprecated(_, _, remove=_)", [_, _, _] => some (pure .none)
  | "from urllib.parse import quote_from_bytes", [] => some (pure .none)
  | "os.fsencode(_)", [.str t] => some (pure (.byt (fs t)))
  | "quote_from_bytes(_)", [.byt b] => some (pure (.str (quoteB b)))
  | _, _ => none
where Os.splitroot (t : T) : T × T := match t with
  | 47 :: 47 :: 47 :: r => ([47], 47 :: 47 :: r)
  | 47 :: 47 :: r => ([47, 47], r)
  | 47 :: r => ([47], r)
  | r => ([], r)
end PyLean.TextLibs.Rt
