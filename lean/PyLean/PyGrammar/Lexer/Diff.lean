import PyLean.DiffCore
import PyLean.PyGrammar.Lexer.Tokenize
import PyLean.PyGrammar.Lexer.TokPyDiff
import PyLean.PyGrammar.Lexer.TokMainDiff

/-! Difftest handler for the lexer and tokenize parts: `fn` starts with `lex.`. -/

namespace PyLean.PyGrammar.Lexer

open Lean PyLean PyLean.Diff

def optI : Option Int → String
  | some i => toString i
  | none => "None"

def encTok (t : TokInfo) : Json :=
  -- The line is sent as length and sum: it repeats for every token of a line, and in full it
  -- makes the difftest's output quadratic in the size of a multi-line token.
  Json.arr #[toJson t.type, toJson t.str, toJson t.lineno, toJson t.col, toJson t.endLineno,
             toJson t.endCol, toJson [t.line.length, t.line.foldl (· + ·) 0]]

/-- `{"ok": [tokens, error-or-null]}`: errors end the stream without hiding earlier tokens. -/
def encStream (r : List TokInfo × Option PyError) : Json :=
  let err : Json := match r.2 with
    | some e =>
      let text := match e.text with
        | some t => "[" ++ ",".intercalate (t.map toString) ++ "]"
        | none => "None"
      toJson s!"{e.cls}|{e.msg}|{optI e.lineno}|{optI e.offset}|{text}"
    | none => Json.null
  Json.mkObj [("ok", Json.arr #[Json.arr (r.1.map encTok).toArray, err])]

def handler : Handler := fun fn j =>
  if fn == "lex.tokens" then
    some do
      let text : List Nat ← fromJson? (← field j "text")
      let extra ← getBool j "extra"
      return encStream (tokenizeText text extra)
  else if fn == "lex.untokenize" then
    some do
      let text : List Nat ← fromJson? (← field j "text")
      match untokenize (tokenizeText text true).1 with
      | some out => return Json.mkObj [("ok", toJson out)]
      | none => return Json.mkObj [("ok", Json.null)]
  else if fn == "lex.untokenize_toks" then
    -- hand-built 5-tuples `[type, str, srow, scol, erow, ecol]` (line `''`), which the tokenizer
    -- itself does not make: `Untokenizer().untokenize(tokens)`
    some do
      let ts ← (← (← field j "toks").getArr?).toList.mapM fun t => do
        let int (k : Nat) : Except String Int := do fromJson? (← t.getArrVal? k)
        return (⟨← fromJson? (← t.getArrVal? 0), ← fromJson? (← t.getArrVal? 1), ← int 2, ← int 3, ← int 4, ← int 5, []⟩ : TokInfo)
      match untokenize ts with
      | some out => return Json.mkObj [("ok", toJson out)]
      | none => return Json.mkObj [("ok", Json.null)]
  else if fn == "lex.cookie" then
    some do
      let src : List Nat ← fromJson? (← field j "src")
      return Json.mkObj [("ok", toJson ((pyCookie src).getD (lit "utf-8")))]
  else TokMain.runMain fn j <|> TokPy.handler fn j

end PyLean.PyGrammar.Lexer
