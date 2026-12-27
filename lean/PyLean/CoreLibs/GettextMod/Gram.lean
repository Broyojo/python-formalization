import PyLean.CoreLibs.GettextMod.Plural

/-!
What plural expressions are and mean. `Gram` is the grammar of C for them, with its precedences, on tokens; `Reads` is the grammar of Python for
the text that `_parse` writes; both give the expression `Ex`. `Stuck` says where a text that is no expression stops being one, and which exception
that is.
-/

namespace PyLean.CoreLibs.GettextMod

open PyLean

inductive Ex where
  | n | num (k : Nat) | paren (a : Ex) | not (a : Ex) | bin (o : Op) (a b : Ex) | cond (c a b : Ex)
  deriving DecidableEq, Repr

/-- The level of the outermost operator: 0 for `c ? a : b`, 100 for an operand. -/
def Ex.lev : Ex → Nat
  | .bin o _ _ => o.level | .cond .. => 0 | _ => 100
/-- `not ` before an operand is in brackets, one pair for a row of `!`. -/
def Ex.close (e : Ex) (s : Str) : Str := match e with | .not _ => GettextMod.paren s | _ => s
/-- The text for an operand of the priority `p`: a comparison in a comparison gets brackets, and so does a condition after `?`. -/
def wrapAt (p : Int) (lev : Nat) (s : Str) : Str := if (p = 4 ∧ lev = 4) ∨ (p = 0 ∧ lev = 0) then paren s else s
/-- The Python text of an expression, but for the brackets around `not`. -/
def Ex.inner : Ex → Str
  | .n => cs "n"
  | .num k => dec k
  | .paren a => GettextMod.paren (a.close a.inner)
  | .not a => cs "not " ++ a.inner
  | .bin o a b =>
    (if (o.level = 3 ∨ o.level = 4) ∧ (a.lev = 3 ∨ a.lev = 4) then GettextMod.paren (a.close a.inner) else a.close a.inner) ++ cs " " ++ o.py ++ cs " " ++
      wrapAt (o.level + 1) b.lev (b.close b.inner)
  | .cond c a b => wrapAt 0 a.lev (a.close a.inner) ++ cs " if " ++ c.close c.inner ++ cs " else " ++ b.close b.inner
def Ex.text (e : Ex) : Str := e.close e.inner
/-- What `_parse(tokens, p)` writes for `e`. -/
def Ex.textAt (p : Int) (e : Ex) : Str := wrapAt p e.lev e.text

/-- `Gram l t e`: the tokens `t` are the C expression `e` of the level `l`: 0 is `c ? a : b`, which groups to the right; 1 to 6 are `||`, `&&`,
`== !=`, `< > <= >=`, `+ -`, `* / %`, each grouping to the left; 7 is `n`, a number, an expression in brackets, and `!`. -/
inductive Gram : Nat → List Tok → Ex → Prop
  | n : Gram 7 [.n] .n
  | num (d : Str) : Gram 7 [.num d] (.num (value d))
  | paren {t e} : Gram 0 t e → Gram 7 (.lp :: t ++ [.rp]) (.paren e)
  | not {t e} : Gram 7 t e → Gram 7 (.bang :: t) (.not e)
  | up {l t e} : l < 7 → Gram (l + 1) t e → Gram l t e
  | bin {o t u a b} : Gram o.level t a → Gram (o.level + 1) u b → Gram o.level (t ++ .op o :: u) (.bin o a b)
  | cond {t u v c a b} : Gram 1 t c → Gram 0 u a → Gram 0 v b → Gram 0 (t ++ .quest :: u ++ .colon :: v) (.cond c a b)

/-- `Reads l s e`: the text `s` is the Python expression `e`, by the rules of Grammar/python.gram, of the level `l`: 0 expression, 1 disjunction,
2 conjunction, 3 inversion, 4 comparison, 5 sum, 6 term, 7 atom. A comparison here has one operator, so there is no chain. -/
inductive Reads : Nat → Str → Ex → Prop
  | n : Reads 7 (cs "n") .n
  | num (k : Nat) : Reads 7 (dec k) (.num k)
  | paren {s e} : Reads 0 s e → Reads 7 (cs "(" ++ s ++ cs ")") e
  /-- Brackets in the expression do not count. -/
  | group {l s e} : Reads l s e → Reads l s (.paren e)
  | up {l s e} : l < 7 → Reads (l + 1) s e → Reads l s e
  | not {s e} : Reads 3 s e → Reads 3 (cs "not " ++ s) (.not e)
  | or {s u a b} : Reads 1 s a → Reads 2 u b → Reads 1 (s ++ cs " or " ++ u) (.bin .or a b)
  | and {s u a b} : Reads 2 s a → Reads 3 u b → Reads 2 (s ++ cs " and " ++ u) (.bin .and a b)
  | cmp {o : Op} {s u a b} : o.level = 3 ∨ o.level = 4 → Reads 5 s a → Reads 5 u b → Reads 4 (s ++ (cs " " ++ o.text ++ cs " ") ++ u) (.bin o a b)
  | sum {o : Op} {s u a b} : o.level = 5 → Reads 5 s a → Reads 6 u b → Reads 5 (s ++ (cs " " ++ o.text ++ cs " ") ++ u) (.bin o a b)
  | mul {s u a b} : Reads 6 s a → Reads 7 u b → Reads 6 (s ++ cs " * " ++ u) (.bin .mul a b)
  | div {s u a b} : Reads 6 s a → Reads 7 u b → Reads 6 (s ++ cs " // " ++ u) (.bin .div a b)
  | mod {s u a b} : Reads 6 s a → Reads 7 u b → Reads 6 (s ++ cs " % " ++ u) (.bin .mod a b)
  | cond {s u v a c b} : Reads 1 s a → Reads 1 u c → Reads 0 v b → Reads 0 (s ++ cs " if " ++ u ++ cs " else " ++ v) (.cond c a b)

/-- The exception for a token that cannot be there. Only the end, `''`, has no text. -/
def refused : Tok → PyExc
  | .bad v => .valueError ("invalid token in plural form: " ++ ofStr v)
  | t => if t.text = [] then .valueError "unexpected end of plural form" else .valueError ("unexpected token in plural form: " ++ ofStr t.text)

/-- A token that an operand can begin with. -/
def starts : Tok → Prop
  | .n | .num _ | .lp | .bang => True
  | _ => False
/-- A token that can go on after a whole expression. -/
def continues : Tok → Prop
  | .op _ | .quest => True
  | _ => False

/-- `Stuck l t x e`: an expression of the level `l` can begin with the tokens `t`, but the next token `x` is refused with the exception `e`. -/
inductive Stuck : Nat → List Tok → Tok → PyExc → Prop
  /-- An operand is wanted. -/
  | operand {x} : ¬ starts x → Stuck 7 [] x (refused x)
  /-- An invalid token after an expression, wherever it is. -/
  | invalid {l t e v} : Gram l t e → Stuck l t (.bad v) (refused (.bad v))
  | not {t x e} : Stuck 7 t x e → Stuck 7 (.bang :: t) x e
  | paren {t x e} : Stuck 0 t x e → Stuck 7 (.lp :: t) x e
  /-- A bracket is not closed after its expression. -/
  | close {t a x} : Gram 0 t a → ¬ continues x → x ≠ .rp → (∀ v, x ≠ .bad v) → Stuck 7 (.lp :: t) x (.valueError "unbalanced parenthesis in plural form")
  | up {l t x e} : l < 7 → Stuck (l + 1) t x e → Stuck l t x e
  | right {o t u a x e} : Gram (Op.level o) t a → Stuck (o.level + 1) u x e → Stuck o.level (t ++ .op o :: u) x e
  | yes {t u c x e} : Gram 1 t c → Stuck 0 u x e → Stuck 0 (t ++ .quest :: u) x e
  /-- There is no `:` after `c ? a`. -/
  | colon {t u c a x} : Gram 1 t c → Gram 0 u a → ¬ continues x → x ≠ .colon → Stuck 0 (t ++ .quest :: u) x (refused x)
  | no {t u v c a x e} : Gram 1 t c → Gram 0 u a → Stuck 0 v x e → Stuck 0 (t ++ .quest :: u ++ .colon :: v) x e

theorem Gram.le {l m : Nat} {t : List Tok} {e : Ex} (h : Gram m t e) (hl : l ≤ m) (hm : m ≤ 7) : Gram l t e := by
  induction hd : m - l generalizing m with
  | zero => have : m = l := by omega
            exact this ▸ h
  | succ d ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact ih (.up (by omega) h) (by omega) (by omega) (by omega)
theorem Reads.le {l m : Nat} {t : Str} {e : Ex} (h : Reads m t e) (hl : l ≤ m) (hm : m ≤ 7) : Reads l t e := by
  induction hd : m - l generalizing m with
  | zero => have : m = l := by omega
            exact this ▸ h
  | succ d ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact ih (.up (by omega) h) (by omega) (by omega) (by omega)
theorem Stuck.le {l m : Nat} {t : List Tok} {x : Tok} {e : PyExc} (h : Stuck m t x e) (hl : l ≤ m) (hm : m ≤ 7) : Stuck l t x e := by
  induction hd : m - l generalizing m with
  | zero => have : m = l := by omega
            exact this ▸ h
  | succ d ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact ih (.up (by omega) h) (by omega) (by omega) (by omega)

theorem Op.level_pos (o : Op) : 1 ≤ o.level ∧ o.level ≤ 6 := by cases o <;> decide

/-! ### Steps of the parser -/

theorem next_ok {l l' : List Tok} {t : Tok} (h : next l = .ok (t, l')) : l = t :: l' ∧ ∀ v, t ≠ .bad v := by
  rcases l with _ | ⟨x, l⟩
  · cases h
  · cases x <;> cases h <;> exact ⟨rfl, fun _ => nofun⟩
theorem next_cons {t : Tok} (l : List Tok) (h : ∀ v, t ≠ .bad v) : next (t :: l) = .ok (t, l) := by
  cases t <;> first | rfl | exact absurd rfl (h _)

theorem tokenError_eq {t : Tok} (h : ∀ v, t ≠ .bad v) : tokenError t.text = refused t := by
  have : tokenError t.text = if t.text = [] then .valueError "unexpected end of plural form" else
      .valueError ("unexpected token in plural form: " ++ ofStr t.text) := by unfold tokenError; split <;> simp_all
  rw [this]
  cases t <;> first | rfl | exact absurd rfl (h _)

end PyLean.CoreLibs.GettextMod
