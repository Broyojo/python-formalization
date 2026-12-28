import PyLean.PyGrammar.Lexer.TokPyDetect

/-!
`tokenize.detect_encoding`, `Lib/tokenize.py:359-455`, with its nested functions `check`
(:389-399) and `find_cookie` (:401-426), which `DetectEncodingSpec` only names; and wrong functions,
written by hand, that the statement excludes.
-/

namespace PyLean.PyGrammar.Lexer.TokPy

/-- `detect_encoding(readline)` whole: the body (`DetectEncodingSpec`), `find_cookie`
(`FindCookieSpec`: the regular expression, the normalized name, the registry and the BOM) and
`check` (`CheckSpec`: the NUL byte, `bytes.decode` and the `SyntaxError`). -/
def DetectWhole : Prop := DetectEncodingSpec ∧ FindCookieSpec ∧ CheckSpec

theorem detectWhole_proven : DetectWhole :=
  ⟨detectEncodingSpec_proven, findCookieSpec_proven, checkSpec_proven⟩

namespace Wrong

def bad {α : Type} : Except Exn α → Bool | .ok _ => false | .error _ => true
def ctxOf {α : Type} : Except Exn α → Option String | .ok _ => none | .error e => e.ctx

/-- `# coding: latin-1`. -/
def lat : List Nat := bs "# coding: latin-1"
theorem lat_cookie : CookieRe lat (lit "latin-1") := (cookieGroup_iff _ _).1 (by decide)

/-- No cookie is ever found. -/
def fcNever : Codecs → Option FObj → Bool → List Nat → Except Exn (Option (List Nat)) := fun _ _ _ _ =>
  .ok none
/-- The name is not normalized. -/
def fcRaw : Codecs → Option FObj → Bool → List Nat → Except Exn (Option (List Nat)) := fun C fn b l =>
  match findCookie C fn b l with
  | .ok (some _) => .ok (cookieGroup l)
  | r => r
/-- A cookie that is not UTF-8 is taken after a BOM. -/
def fcBom : Codecs → Option FObj → Bool → List Nat → Except Exn (Option (List Nat)) := fun C fn _ l =>
  findCookie C fn false l
/-- An unknown encoding is `None`. -/
def fcQuiet : Codecs → Option FObj → Bool → List Nat → Except Exn (Option (List Nat)) := fun C fn b l =>
  match findCookie C fn b l with
  | .error _ => .ok none
  | r => r

theorem fcNever_wrong : ¬ FindCookieSpecOf fcNever := fun h =>
  absurd (((h regEx none false lat).2 _ lat_cookie).2.2.1 (by decide) rfl) (by decide)
theorem fcRaw_wrong : ¬ FindCookieSpecOf fcRaw := fun h =>
  absurd (((h regEx none false lat).2 _ lat_cookie).2.2.1 (by decide) rfl) (by decide)
theorem fcBom_wrong : ¬ FindCookieSpecOf fcBom := fun h =>
  absurd (congrArg bad (((h regEx none true lat).2 _ lat_cookie).2.2.2.2 (by decide) rfl (by decide)))
    (by decide)
theorem fcQuiet_wrong : ¬ FindCookieSpecOf fcQuiet := fun h => by
  let C : Codecs := { regEx with lookup := fun n => some (lookupErr n) }
  exact absurd (congrArg bad (((h C none false lat).2 _ lat_cookie).1 _ rfl (by decide))) (by decide)

abbrev CheckT := Codecs → Option FObj → List Nat → List Nat → Except Exn Unit

/-- Nothing is checked. -/
def ckNever : CheckT := fun _ _ _ _ => .ok ()
/-- The NUL byte is let through. -/
def ckNul : CheckT := fun C fn l e => check C fn (l.map fun b => if b = 0 then 1 else b) e
/-- The `UnicodeDecodeError` itself propagates. -/
def ckRaw : CheckT := fun C fn l e => match C.decode e l with
  | some x => .error x
  | none => check C fn l e

theorem ckNever_wrong : ¬ CheckSpecOf ckNever := fun h =>
  absurd (congrArg bad ((h regEx none [0] (lit "utf-8")).1 (by simp))) (by decide)
theorem ckNul_wrong : ¬ CheckSpecOf ckNul := fun h =>
  absurd (congrArg bad ((h regEx none [0] (lit "utf-8")).1 (by simp))) (by decide)
theorem ckRaw_wrong : ¬ CheckSpecOf ckRaw := fun h =>
  absurd (congrArg ctxOf (((h regEx none [0xFF] (lit "utf-8")).2.2.2 (by decide) udErr (by decide)
    (by decide)).1 rfl)) (by decide)

end Wrong
end PyLean.PyGrammar.Lexer.TokPy
