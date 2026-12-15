import PyLean.DiffCore
import PyLean.TextLibs.TextwrapFull

/-! `textwrap.*` difftest cases; see `difftest/textlibs_diff.py`. -/

namespace PyLean.TextLibs.Textwrap

open Lean PyLean PyLean.Diff

def nats (j : Json) : Except String (List Nat) := do
  (← j.getArr?).toList.mapM Json.getNat?

def getFlag (j : Json) : Except String Flag := do
  return ⟨← getBool j "t", ← getBool j "is"⟩

def getOptI (j : Json) : Except String (Option Int) :=
  match j with
  | .null => .ok none
  | v => some <$> v.getInt?

/-- A keyword argument `[name, value]`. -/
def getKw (j : Json) : Except String Kw := do
  let a ← j.getArr?
  let n ← (a.getD 0 .null).getStr?
  let v := a.getD 1 .null
  match n with
  | "width" => return .width (← v.getInt?)
  | "initial_indent" => return .initialIndent (← nats v)
  | "subsequent_indent" => return .subsequentIndent (← nats v)
  | "expand_tabs" => return .expandTabs (← v.getBool?)
  | "replace_whitespace" => return .replaceWhitespace (← v.getBool?)
  | "fix_sentence_endings" => return .fixSentenceEndings (← v.getBool?)
  | "break_long_words" => return .breakLongWords (← v.getBool?)
  | "drop_whitespace" => return .dropWhitespace (← v.getBool?)
  | "break_on_hyphens" => return .breakOnHyphens (← getFlag v)
  | "tabsize" => return .tabsize (← v.getInt?)
  | "max_lines" => return .maxLines (← getOptI v)
  | "placeholder" => return .placeholder (← nats v)
  | n => return .other n

/-- A positional argument: `{"i": n}`, `{"s": codepoints}` or `{"f": {"t": .., "is": ..}}`. -/
def getPArg (j : Json) : Except String PArg :=
  match j.getObjVal? "i", j.getObjVal? "s", j.getObjVal? "f" with
  | .ok v, _, _ => PArg.int <$> v.getInt?
  | _, .ok v, _ => PArg.str <$> nats v
  | _, _, .ok v => PArg.flag <$> getFlag v
  | _, _, _ => throw "bad positional argument"

def getPos (j : Json) (k : String) : Except String (List PArg) :=
  match j.getObjVal? k with
  | .ok v => do (← v.getArr?).toList.mapM getPArg
  | .error _ => .ok []

def getExcCls (j : Json) : Except String ExcCls := do
  match ← j.getStr? with
  | "TypeError" => return .typeError
  | "AttributeError" => return .attributeError
  | n => return .other n

def hangOr {α : Type} (enc : α → Json) : Py α → Json
  | .error .modelFuel => encPy (fun (r : String) => toJson r) (.ok "hang")
  | r => encPy enc r

def encL : L → Json := fun r => toJson r

def runTw (j : Json) : Except String Json := do
  let kws ← (← (← field j "kws").getArr?).toList.mapM getKw
  let op ← getStr j "op"
  match bindInit (← getPos j "pos") kws with
  | .error e => return encPy encL (.error e)
  | .ok c =>
    let text ← nats (← field j "text")
    match op with
    | "munge" => return encPy (fun (r : List Nat) => toJson r) (munge c text)
    | "split" => return encPy encL (.ok (split c text))
    | "split_chunks" => return encPy encL (splitChunks c text)
    | "fix" =>
      let chunks ← (← (← field j "chunks").getArr?).toList.mapM nats
      return encPy encL (.ok (fixSentenceEndings chunks))
    | "wrap" => return hangOr encL (wrapM c text)
    | "fill" => return hangOr (fun (r : List Nat) => toJson r) (fillM c text)
    | _ => throw s!"unknown op {op}"

def runMod (j : Json) : Except String Json := do
  let kws ← (← (← field j "kws").getArr?).toList.mapM getKw
  let op ← getStr j "op"
  let text ← nats (← field j "text")
  match op with
  | "wrap" => return hangOr encL (modWrap text (← getPos j "wpos") kws)
  | "fill" => return hangOr (fun (r : List Nat) => toJson r) (modFill text (← getPos j "wpos") kws)
  | "shorten" => return hangOr (fun (r : List Nat) => toJson r) (shortenM text (← getInt j "width") kws)
  | _ => throw s!"unknown op {op}"

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "textwrap.chunks" =>
    let chunks ← (← (← field j "chunks").getArr?).toList.mapM nats
    let t : TW := {
      width := ← getInt j "width"
      initial := ← nats (← field j "initial")
      subsequent := ← nats (← field j "subsequent")
      dropWs := ← getBool j "drop"
      breakLong := ← getBool j "blw"
      breakHyph := ← getBool j "boh"
      maxLines := match j.getObjVal? "max" with
        | .ok v => v.getInt?.toOption
        | .error _ => none
      placeholder := ← nats (← field j "ph") }
    -- The fuel runs out exactly where CPython never returns; the driver reports that as this value.
    match wrapChunks t chunks with
    | .error .modelFuel => return encPy (fun (r : String) => toJson r) (.ok "hang")
    | r => return encPy (fun (r : List (List Nat)) => toJson r) r
  | "textwrap.hlw" =>
    let t : TW := {
      width := ← getInt j "width"
      breakLong := ← getBool j "blw"
      breakHyph := ← getBool j "boh" }
    let rc ← (← (← field j "rc").getArr?).toList.mapM nats
    let cur ← (← (← field j "cur").getArr?).toList.mapM nats
    -- `rc` is sent in reading order (its head is `reversed_chunks[-1]`), and so is the result.
    return encPy (fun (r : L × L) => toJson [r.1, r.2])
      (handleLongPy t rc cur (← getNat j "n") (← getInt j "width"))
  | "textwrap.tw" => runTw j
  | "textwrap.mod" => runMod j
  | "textwrap.dedent" => do
    let r ← match j.getObjVal? "other" with
      | .ok o => do
        let q ← getStr o "q"
        let e ← getStr o "e"
        let mro ← (← (← field o "mro").getArr?).toList.mapM getExcCls
        -- The exception raised by `split`; when it passes through, the driver compares its class
        -- and message.
        let ex : PyExc := if e == "ValueError" then .valueError "boom" else .named e "boom"
        pure (dedentM (.other q ex mro))
      | .error _ => do pure (dedentM (.str (← nats (← field j "text"))))
    return encPy (fun (r : List Nat) => toJson r) r
  | "textwrap.indent" => do
    let text ← nats (← field j "text")
    let pre ← nats (← field j "prefix")
    let pk ← getStr j "pred"
    let outs ← (← (← field j "outs").getArr?).toList.mapM fun o => do
      match o.getObjVal? "raise" with
      | .ok _ => pure (Except.error (PyExc.valueError "boom") : Py Bool)
      | .error _ => pure (.ok (← o.getBool?))
    let pred : Pred := if pk == "none" then none
      else if pk == "strip" then some (fun _ l => .ok (!(StrSearch.strStrip l none .both).isEmpty))
      else some (fun i _ => outs.getD i (.ok true))
    return encPy (fun (r : List Nat) => toJson r) (indentM text pre pred)
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Textwrap
