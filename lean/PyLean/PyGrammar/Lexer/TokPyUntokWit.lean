import PyLean.PyGrammar.Lexer.TokPyUntokLoop
import PyLean.PyGrammar.Lexer.TokPyDetect

/-!
Instances of the `Untokenizer` and `untokenize` statements, each checked against CPython 3.15.2
(and against mutated copies of `Lib/tokenize.py`, each of which changes at least one of them).
-/

namespace PyLean.PyGrammar.Lexer.TokPy

open PyLean PyLean.PyGrammar

/-- A 5-tuple token. -/
def tok5 (ty : Int) (s : String) (a b : Int × Int) (l : String) : UTok :=
  { len := 5, type := ty, str := lit s, start := a, stop := b, line := lit l }

/-- A 2-tuple token. -/
def tok2 (ty : Int) (s : String) : UTok := { len := 2, type := ty, str := lit s }

/-- An iterator over `l`, ending with `StopIteration`. -/
def itOf (l : List UTok) : UIterable := .ok { items := l }

/-- An object after `x \t\\\r\n`, ending at `(2, 3)`. -/
def wsS : UState :=
  { tokens := [], prevRow := 2, prevCol := 3, prevType := none, prevLine := lit "x \t\\\r\n",
    encoding := none }

/-- `str.encode('ascii')` of ASCII text. -/
def asciiE : UEnc := fun enc s =>
  if enc = lit "ascii" ∧ s.all (· < 128) then .ok s else .error (excOf "LookupError" "")

theorem escape_examples :
    escapeBrackets (lit "\\N{x}{y}") [] false = lit "\\N{x}{{y}}" ∧
    escapeBrackets (lit "\\\\N{x}") [] false = lit "\\\\N{{x}}" ∧
    escapeBrackets (lit "a{b}c}") [] false = lit "a{{b}}c}}" ∧
    escapeBrackets (lit "\\\\\\N{y}z}") [] false = lit "\\\\\\N{y}z}}" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem addWs_examples :
    addWs wsS (2, 1) = .error (valueErr "start (2,1) precedes previous end (2,3)") ∧
    addWs wsS (2, 3) = .ok wsS ∧
    addWs wsS (2, 5) = .ok { wsS with tokens := [lit "  "] } ∧
    addWs wsS (4, 2) = .ok { wsS with tokens := [lit "\t \\\r\n\\\r\n", lit "  "], prevCol := 0 } ∧
    addWs wsS (1, 9) = .error (valueErr "start (1,9) precedes previous end (2,3)") ∧
    addBackslash wsS 3 = { wsS with tokens := [lit "\t \\\r\n"], prevCol := 0 } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem untokenizeM_examples :
    untokenizeM (itOf [tok5 1 "a" (1, 0) (1, 1) "", tok5 0 "" (2, 0) (2, 0) "",
        tok5 1 "b" (1, 0) (1, 1) ""]) uInit =
      (.ok (lit "a"), ⟨[lit "a"], 1, 1, some 1, [], none⟩, 2) ∧
    untokenizeM (itOf [tok5 1 "if" (1, 0) (1, 2) "if x:\n", tok5 4 "\n" (1, 2) (1, 3) "if x:\n",
        tok5 5 "  " (2, 0) (2, 2) "  y\n", tok5 1 "y" (2, 2) (2, 3) "  y\n",
        tok5 4 "\n" (2, 3) (2, 4) "  y\n", tok5 6 "" (3, 0) (3, 0) "", tok5 1 "z" (3, 0) (3, 1) "z"])
        uInit =
      (.ok (lit "if\n  y\nz"),
        ⟨[lit "if", lit "\n", lit "  ", lit "y", lit "\n", lit "z"], 3, 1, some 1, lit "z", none⟩, 8) ∧
    untokenizeM (itOf [tok5 5 "  " (1, 0) (1, 2) "", tok5 4 "\n" (1, 0) (1, 1) "",
        tok5 1 "y" (2, 1) (2, 2) ""]) uInit =
      (.ok (lit "\n y"), ⟨[lit "\n", lit " ", lit "y"], 2, 2, some 1, [], none⟩, 4) ∧
    untokenizeM (itOf [tok5 60 "a{b" (1, 2) (1, 5) "", tok5 1 "x" (1, 6) (1, 7) ""]) uInit =
      (.ok (lit "  a{{bx"), ⟨[lit "  ", lit "a{{b", lit "x"], 1, 7, some 1, [], none⟩, 3) ∧
    untokenizeM (itOf [tok5 1 "a" (1, 0) (1, 1) "", tok5 66 "\n" (1, 1) (1, 2) "",
        tok5 1 "b" (2, 0) (2, 1) ""]) uInit =
      (.ok (lit "a\nb"), ⟨[lit "a", lit "\n", lit "b"], 2, 1, some 1, [], none⟩, 4) ∧
    untokenizeM (itOf [tok5 1 "a" (1, 0) (1, 1) "", tok5 5 " " (2, 0) (2, 1) "",
        tok5 1 "b" (2, 1) (2, 2) ""]) uInit =
      (.ok (lit "a\\\n b"), ⟨[lit "a", lit "\\\n", lit " ", lit "b"], 2, 2, some 1, [], none⟩, 4) ∧
    untokenizeM (itOf [tok5 5 "    " (1, 0) (1, 4) "", tok5 6 "" (3, 4) (3, 4) "",
        tok5 1 "x" (3, 4) (3, 5) ""]) uInit =
      (.ok (lit "x"), ⟨[lit "x"], 3, 5, some 1, [], none⟩, 4) ∧
    untokenizeM (itOf [tok5 4 "\n" (1, 0) (1, 1) "", tok5 5 "  " (2, 0) (2, 2) "",
        tok5 1 "x" (2, 4) (2, 5) "", tok5 1 "y" (2, 6) (2, 7) ""]) uInit =
      (.ok (lit "\n    x y"),
        ⟨[lit "\n", lit "  ", lit "  ", lit "x", lit " ", lit "y"], 2, 7, some 1, [], none⟩, 5) ∧
    untokenizeM (itOf [tok5 4 "\n" (1, 0) (1, 1) "", tok5 5 "\t" (2, 0) (2, 1) "",
        tok5 1 "x" (2, 1) (2, 2) ""]) uInit =
      (.ok (lit "\n\tx"), ⟨[lit "\n", lit "\t", lit "x"], 2, 2, some 1, [], none⟩, 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem compat_examples :
    untokenizeM (itOf [tok2 1 "a", tok2 2 "1", tok2 3 "'s'", tok2 3 "'t'", tok2 55 "+"]) uInit =
      (.ok (lit "a 1 's'  't'+"),
        ⟨[lit "a ", lit "1 ", lit "'s'", lit " ", lit " 't'", lit "+"], 1, 0, some 55, [], none⟩, 6) ∧
    untokenizeM (itOf [tok2 59 "f\"", tok2 55 "{", tok2 55 "{", tok2 1 "x", tok2 55 "}",
        tok2 55 "}", tok2 61 "\"", tok2 3 "'u'"]) uInit =
      (.ok (lit "f\"{ {x } }\" 'u'"),
        ⟨[lit "f\"", lit "{", lit " {", lit "x ", lit "}", lit " }", lit "\"", lit " ", lit "'u'"],
          1, 0, some 3, [], none⟩, 9) ∧
    untokenizeM (itOf [tok2 4 "\n", tok2 5 "  ", tok2 1 "x", tok2 4 "\n", tok2 6 "", tok2 1 "y"])
        uInit =
      (.ok (lit "\n  x \ny "), ⟨[lit "\n", lit "  ", lit "x ", lit "\n", lit "y "], 1, 0, some 1, [],
        none⟩, 7) ∧
    untokenizeM (itOf [tok2 55 "{", tok2 55 "{", tok2 60 "a{b"]) uInit =
      (.ok (lit "{{a{{b"), ⟨[lit "{", lit "{", lit "a{{b"], 1, 0, some 60, [], none⟩, 4) ∧
    untokenizeM (itOf [tok5 1 "a" (1, 0) (1, 1) "", tok2 3 "'s'", tok2 6 ""]) uInit =
      (.error (indexErr "pop from empty list"), ⟨[lit "a", lit "'s'"], 1, 1, some 3, [], none⟩, 3) ∧
    untokenizeM (itOf [tok2 3 "'s'", tok2 1 "x", tok2 3 "'t'"]) uInit =
      (.ok (lit "'s'x 't'"), ⟨[lit "'s'", lit "x ", lit "'t'"], 1, 0, some 3, [], none⟩, 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A token object whose `__getitem__` answers `tok[0]` with `i0` and `tok[:2]` with `hd`. -/
def objC (i0 : Except Exn Int) (hd : Except Exn (Int × List Nat)) : CTok := { item0 := i0, head := hd }

/-- `Untokenizer().compat(token, iterable)` called directly, checked against CPython 3.15.2:
`compat((), it)` and `compat([], it)` raise `IndexError` at `token[0]` (`startline = False` and a
read of `token[:1]` give the `ValueError` of the unpack instead); `compat((1,), it)` fails to
unpack; `compat(None, it)` is not subscriptable; `compat((1, 'a'), 5)` writes `'a '` before
`iter(5)` raises (an eager `iter(iterable)` raises with nothing written); an object whose
`[0]` is `NEWLINE` and whose `[:2]` is an `INDENT` writes the indent before the next token
(`startline = False` writes no indent); a later `()` fails to unpack after one `next()`; an object
whose `[:2]` raises `KeyError('sl')` raises it with nothing written. -/
theorem compatDirect_examples :
    compat ((⟨0, 0, [], (0, 0), (0, 0), []⟩ : UTok).toC "tuple") (.ok { items := [] }) uInit 0 =
      (.error (indexErr "tuple index out of range"), uInit, 0) ∧
    compat ((⟨0, 0, [], (0, 0), (0, 0), []⟩ : UTok).toC "list") (.ok { items := [] }) uInit 0 =
      (.error (indexErr "list index out of range"), uInit, 0) ∧
    compat ((⟨1, 1, [], (0, 0), (0, 0), []⟩ : UTok).toC "tuple") (.ok { items := [] }) uInit 0 =
      (.error (valueErr "not enough values to unpack (expected 2, got 1)"), uInit, 0) ∧
    compat (nonSubC "NoneType") (.ok { items := [] }) uInit 0 =
      (.error (excOf "TypeError" "'NoneType' object is not subscriptable"), uInit, 0) ∧
    compat ((tok2 1 "a").toC "tuple") (.error (excOf "TypeError" "'int' object is not iterable"))
        uInit 0 =
      (.error (excOf "TypeError" "'int' object is not iterable"),
        ⟨[lit "a "], 1, 0, some 1, [], none⟩, 0) ∧
    compat (objC (.ok 4) (.ok (5, lit "  "))) (.ok { items := [(tok2 1 "x").toC "tuple"] }) uInit 0 =
      (.ok (), ⟨[lit "  ", lit "x "], 1, 0, some 1, [], none⟩, 2) ∧
    compat ((tok2 1 "a").toC "tuple")
        (.ok { items := [(⟨0, 0, [], (0, 0), (0, 0), []⟩ : UTok).toC "tuple"] }) uInit 0 =
      (.error (valueErr "not enough values to unpack (expected 2, got 0)"),
        ⟨[lit "a "], 1, 0, some 1, [], none⟩, 1) ∧
    compat (objC (.ok 1) (.error (excOf "KeyError" "'sl'"))) (.ok { items := [] }) uInit 0 =
      (.error (excOf "KeyError" "'sl'"), uInit, 0) ∧
    compat ((tok2 4 "\n").toC "tuple") (.ok { items := [(tok2 1 "x").toC "tuple"] }) uInit 0 =
      (.ok (), ⟨[lit "\n", lit "x "], 1, 0, some 1, [], none⟩, 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem untokenize_examples :
    untokenizeMod asciiE (itOf [tok5 1 "a" (0, 0) (0, 1) ""]) =
      (.error (valueErr "start (0,0) precedes previous end (1,0)"), 1) ∧
    untokenizeMod asciiE (itOf [tok5 1 "a" (1, 2) (1, 3) ""]) = (.ok (.str (lit "  a")), 2) ∧
    untokenizeMod asciiE (itOf [tok5 1 "a" (3, 0) (3, 1) ""]) = (.ok (.str (lit "\\\n\\\na")), 2) ∧
    untokenizeMod asciiE (itOf [tok2 3 "'s'"]) = (.ok (.str (lit "'s'")), 2) ∧
    untokenizeMod asciiE (itOf [tok5 68 "ascii" (0, 0) (0, 0) "", tok5 1 "a" (1, 0) (1, 1) ""]) =
      (.ok (.bytes [97]), 3) ∧
    untokenizeMod asciiE (itOf [tok5 1 "a" (1, -1) (1, 1) ""]) =
      (.error (valueErr "start (1,-1) precedes previous end (1,0)"), 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end PyLean.PyGrammar.Lexer.TokPy
