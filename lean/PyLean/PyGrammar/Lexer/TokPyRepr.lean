import PyLean.PyGrammar.Lexer.TokPyUntokWit
import PyLean.UnicodeObj.Repr

/-!
`TokenInfo.__repr__`, `Lib/tokenize.py:49-52`, for a `TokenInfo` whose fields have the types
`tokenize` gives them: an `int` type, a `str` string, `(int, int)` positions and a `str` line
(other field types are out of scope, as in `TokPyUntok`).
-/

namespace PyLean.PyGrammar.Lexer.TokPy

open PyLean PyLean.PyGrammar

/-- `token.tok_name`, `Lib/token.py:81-83`: every module-level `int` of `Lib/token.py:7-79` by
its value. -/
def tokNameTable : List (Int × String) := [
  (0, "ENDMARKER"), (1, "NAME"), (2, "NUMBER"), (3, "STRING"), (4, "NEWLINE"), (5, "INDENT"),
  (6, "DEDENT"), (7, "LPAR"), (8, "RPAR"), (9, "LSQB"), (10, "RSQB"), (11, "COLON"), (12, "COMMA"),
  (13, "SEMI"), (14, "PLUS"), (15, "MINUS"), (16, "STAR"), (17, "SLASH"), (18, "VBAR"),
  (19, "AMPER"), (20, "LESS"), (21, "GREATER"), (22, "EQUAL"), (23, "DOT"), (24, "PERCENT"),
  (25, "LBRACE"), (26, "RBRACE"), (27, "EQEQUAL"), (28, "NOTEQUAL"), (29, "LESSEQUAL"),
  (30, "GREATEREQUAL"), (31, "TILDE"), (32, "CIRCUMFLEX"), (33, "LEFTSHIFT"), (34, "RIGHTSHIFT"),
  (35, "DOUBLESTAR"), (36, "PLUSEQUAL"), (37, "MINEQUAL"), (38, "STAREQUAL"), (39, "SLASHEQUAL"),
  (40, "PERCENTEQUAL"), (41, "AMPEREQUAL"), (42, "VBAREQUAL"), (43, "CIRCUMFLEXEQUAL"),
  (44, "LEFTSHIFTEQUAL"), (45, "RIGHTSHIFTEQUAL"), (46, "DOUBLESTAREQUAL"), (47, "DOUBLESLASH"),
  (48, "DOUBLESLASHEQUAL"), (49, "AT"), (50, "ATEQUAL"), (51, "RARROW"), (52, "ELLIPSIS"),
  (53, "COLONEQUAL"), (54, "EXCLAMATION"), (55, "OP"), (56, "TYPE_IGNORE"), (57, "TYPE_COMMENT"),
  (58, "SOFT_KEYWORD"), (59, "FSTRING_START"), (60, "FSTRING_MIDDLE"), (61, "FSTRING_END"),
  (62, "TSTRING_START"), (63, "TSTRING_MIDDLE"), (64, "TSTRING_END"), (65, "COMMENT"), (66, "NL"),
  (67, "ERRORTOKEN"), (68, "ENCODING"), (69, "N_TOKENS"), (256, "NT_OFFSET")]

/-- `tok_name[t]`: the name, or `KeyError(t)`. -/
def tokNameGet (t : Int) : Except Exn String :=
  match tokNameTable.lookup t with
  | some n => .ok n
  | none => .error { mro := ["KeyError", "LookupError", "Exception", "BaseException"], msg := toString t }

/-- `repr((a, b))` of two `int`s. -/
def pairRepr (p : Int × Int) : List Nat := lit ("(" ++ toString p.1 ++ ", " ++ toString p.2 ++ ")")

/-- `TokenInfo.__repr__`, `Lib/tokenize.py:49-52`: `'%d (%s)' % (self.type, tok_name[self.type])`
builds the tuple first, so a type missing from `tok_name` raises `KeyError` before any
formatting; `self._replace(type=annotated_type)` is the same five fields with the new type, and
`%` formats them in order (`%s` of a `str` is itself, `%r` of a `str` is `unicode_repr`, of an
`int` pair `(a, b)`). -/
def tokenInfoRepr (ty : Int) (string : List Nat) (start stop : Int × Int) (line : List Nat) :
    Except Exn (List Nat) := do
  let name ← tokNameGet ty
  let annotated := lit (toString ty) ++ lit " (" ++ lit name ++ lit ")"
  return lit "TokenInfo(type=" ++ annotated ++ lit ", string=" ++ UnicodeObj.unicodeRepr string ++
    lit ", start=" ++ pairRepr start ++ lit ", end=" ++ pairRepr stop ++ lit ", line=" ++
    UnicodeObj.unicodeRepr line ++ lit ")"

/-- `TokenInfo.__repr__`, `Lib/tokenize.py:49-52`, for every `int` type, `str` string and line and
`int`-pair positions: a type that is not a value of `Lib/token.py` raises `KeyError(type)`;
otherwise the result is `TokenInfo(type=<type> (<name>), string=<repr>, start=(a, b), end=(c, d),
line=<repr>)` with the name `Lib/token.py` gives the number. The names are pinned against
`Grammar/Tokens` (`TokKind`) for every token it lists. -/
def TokenInfoReprSpec : Prop :=
  (∀ (ty : Int) (string : List Nat) (start stop : Int × Int) (line : List Nat),
    ((∀ n, (ty, n) ∉ tokNameTable) → tokenInfoRepr ty string start stop line =
      .error { mro := ["KeyError", "LookupError", "Exception", "BaseException"], msg := toString ty }) ∧
    (∀ n, (ty, n) ∈ tokNameTable → tokenInfoRepr ty string start stop line =
      .ok (lit ("TokenInfo(type=" ++ toString ty ++ " (" ++ n ++ "), string=") ++
        UnicodeObj.unicodeRepr string ++
        lit (", start=(" ++ toString start.1 ++ ", " ++ toString start.2 ++ "), end=(" ++
          toString stop.1 ++ ", " ++ toString stop.2 ++ "), line=") ++
        UnicodeObj.unicodeRepr line ++ lit ")"))) ∧
  (tokNameTable.map Prod.fst).Nodup ∧
  (TokKind.all.all fun k => tokNameTable.lookup (k.num : Int) == some k.name) = true

theorem lit_append (a b : String) : lit (a ++ b) = lit a ++ lit b := by
  simp [lit, String.toList_append]

theorem lookup_of_mem (l : List (Int × String)) (ty : Int) (n : String) (h : (ty, n) ∈ l)
    (hd : (l.map Prod.fst).Nodup) : l.lookup ty = some n := by
  induction l with
  | nil => simp at h
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.1 h with h1 | h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; simp [List.lookup]
    · have hne : ty ≠ a := fun e => hd.1 (List.mem_map.2 ⟨(ty, n), h1, e⟩)
      have : (ty == a) = false := by simp [hne]
      simp [List.lookup, this, ih h1 hd.2]

theorem mem_of_lookup (l : List (Int × String)) (ty : Int) (n : String) (h : l.lookup ty = some n) :
    (ty, n) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    by_cases hc : ty = a
    · subst hc; simp [List.lookup] at h; simp [h]
    · have : (ty == a) = false := by simp [hc]
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem tokNameTable_nodup : (tokNameTable.map Prod.fst).Nodup := by decide +kernel

theorem tokenInfoReprSpec_proven : TokenInfoReprSpec := by
  refine ⟨fun ty string start stop line => ⟨fun hn => ?_, fun n hn => ?_⟩, tokNameTable_nodup,
    by decide +kernel⟩
  · have : tokNameTable.lookup ty = none := by
      cases h : tokNameTable.lookup ty with
      | none => rfl
      | some m => exact absurd (mem_of_lookup _ _ _ h) (hn m)
    simp [tokenInfoRepr, tokNameGet, this]
    rfl
  · have hl := lookup_of_mem _ ty n hn tokNameTable_nodup
    simp only [tokenInfoRepr, tokNameGet, hl, pairRepr, lit_append, List.append_assoc]
    rfl

theorem repr_examples :
    tokenInfoRepr 1 (lit "a") (1, 0) (1, 1) (lit "a\n") =
      .ok (lit "TokenInfo(type=1 (NAME), string='a', start=(1, 0), end=(1, 1), line='a\\n')") ∧
    tokenInfoRepr 3 (lit "'x'") (2, -1) (0, 3) (lit "\"q\"") =
      .ok (lit "TokenInfo(type=3 (STRING), string=\"'x'\", start=(2, -1), end=(0, 3), line='\"q\"')") ∧
    tokenInfoRepr 256 [] (0, 0) (0, 0) [] =
      .ok (lit "TokenInfo(type=256 (NT_OFFSET), string='', start=(0, 0), end=(0, 0), line='')") ∧
    tokenInfoRepr 70 [] (0, 0) (0, 0) [] =
      .error { mro := ["KeyError", "LookupError", "Exception", "BaseException"], msg := "70" } := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end PyLean.PyGrammar.Lexer.TokPy
