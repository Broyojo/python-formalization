import PyLean.DiffCore
import PyLean.PyIO.Deleg

/-! Difftest handler for the delegating members (`fn` `deleg`,
difftest/pyio_deleg_diff.py): values are token names (`"None"` is `None`, `"str:x"` a
`str`), the world is the log of requests, and the script answers them. -/

namespace PyLean.PyIO.Dlg

open Lean PyLean PyLean.Diff

abbrev DS := S String (List Json)

def getExc (j : Json) : Except String Exc := do
  let mro ← (← (← field j "mro").getArr?).toList.mapM Json.getStr?
  return ⟨← getStr j "cls", ← getStr j "msg", mro⟩

def attrErr (msg : String) : Exc := ⟨"AttributeError", msg, ["AttributeError", "Exception", "BaseException", "object"]⟩

/-- Apply a callback's changes to the wrapper's attributes. -/
def applyPatch (p : Json) (s : DS) : DS :=
  let g (k : String) : Option String := (p.getObjValAs? String k).toOption
  let w := s.w
  let w := match g "inner" with | some v => { w with inner := v } | none => w
  let w := match g "seekable" with | some v => { w with seekable := v } | none => w
  let w := match g "encoding" with | some v => { w with encoding := v } | none => w
  let w := match g "errors" with | some v => { w with errors := v } | none => w
  let w := match p.getObjVal? "mode" with
    | .ok .null => { w with mode := none }
    | .ok (.str v) => { w with mode := some v }
    | _ => w
  { s with w := w }

/-- Run a script entry: log, patch, answer or raise. -/
def runSc {α : Type} (sc : Json) (ev : Json) (conv : Json → Option α) (s : DS) : DS × R α :=
  let s := { s with world := s.world ++ [ev] }
  let s := match sc.getObjVal? "patch" with | .ok p => applyPatch p s | .error _ => s
  match sc.getObjVal? "json" with
  | .ok e => match getExc e with
    | .ok e => (s, .error e)
    | .error m => (s, .error ⟨"HarnessError", m, []⟩)
  | .error _ => match sc.getObjVal? "ans" >>= (fun a => match conv a with
      | some v => .ok v | none => .error "bad ans") with
    | .ok v => (s, .ok v)
    | .error m => (s, .error ⟨"HarnessError", m, []⟩)

def mkEnv (script : Json) : Env String (List Json) :=
  let look (k : String) : Option Json := (script.getObjVal? k).toOption
  let tokA : Json → Option String := fun a => a.getStr?.toOption
  { none := "None", isNone := (· == "None"), ofStr := ("str:" ++ ·),
    getattr := fun o a s =>
      if o == "None" then (s, .error (attrErr s!"'NoneType' object has no attribute '{a}'")) else
      let ev := Json.arr #[toJson "get", toJson o, toJson a]
      match look s!"get:{o}.{a}" with
      | some sc => runSc sc ev tokA s
      | none => ({ s with world := s.world ++ [ev] }, .error (attrErr s!"'Tok' object has no attribute '{a}'"))
    call := fun f args s =>
      if f == "None" then (s, .error ⟨"TypeError", "'NoneType' object is not callable", []⟩) else
      let ev := Json.arr #[toJson "call", toJson f, toJson args]
      match look s!"call:{f}" with
      | some sc => runSc sc ev tokA s
      | none => ({ s with world := s.world ++ [ev] }, .ok "None")
    truth := fun o s =>
      if o == "None" then (s, .ok false) else
      if o.startsWith "str:" then (s, .ok (o != "str:")) else
      let ev := Json.arr #[toJson "truth", toJson o]
      match look s!"truth:{o}" with
      | some sc => runSc sc ev (fun a => a.getBool?.toOption) s
      | none => ({ s with world := s.world ++ [ev] }, .ok true)
    repr := fun o s =>
      if o == "None" then (s, .ok "None") else
      let ev := Json.arr #[toJson "repr", toJson o]
      match look s!"repr:{o}" with
      | some sc => runSc sc ev tokA s
      | none => ({ s with world := s.world ++ [ev] }, .ok ("R" ++ o))
    getIncEnc := fun e s => match look "getenc" with
      | some sc => runSc sc (Json.arr #[toJson "getenc", toJson e]) tokA s
      | none => (s, .error ⟨"HarnessError", "no getenc", []⟩)
    importLocale := fun s => match look "import" with
      | some sc => runSc sc (Json.arr #[toJson "import"]) tokA s
      | none => (s, .error ⟨"HarnessError", "no import", []⟩) }

def encR {α : Type} (enc : α → Json) : R α → Json
  | .ok v => Json.arr #[toJson "ok", enc v]
  | .error e => Json.arr #[toJson "exc", toJson e.cls, toJson e.msg]

def tokJ (v : String) : Json := Json.arr #[toJson "tok", toJson v]

def runDeleg (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "deleg" => some do
    if (← getStr j "cls") == "sio" then
      let op ← field j "op"
      let ma ← (← field op "mod").getArr?
      let mod : SIO.ModAttr ← match ← (ma.getD 0 .null).getStr? with
        | "str" => pure (.str (← (ma.getD 1 .null).getStr?))
        | "other" => pure .other
        | _ => pure .missing
      let r := SIO.repr mod (← getStr op "qual") (← getStr op "name") 0
      return Json.mkObj [("ok", Json.mkObj [("r", Json.arr #[toJson "ok", Json.arr #[toJson "str", toJson r]]),
        ("log", Json.arr #[]), ("state", Json.null)])]
    let st ← field j "state"
    let inner ← getStr st "inner"
    let seekable ← getStr st "seekable"
    let telling ← getStr st "telling"
    let encoding ← getStr st "encoding"
    let errors ← getStr st "errors"
    let encoder ← getStr st "encoder"
    let w : W String := ⟨inner, seekable, telling, encoding, errors, encoder,
      (st.getObjValAs? String "mode").toOption⟩
    let s0 : DS := ⟨w, []⟩
    let env := mkEnv (← field j "script")
    let cls ← getStr j "cls"
    let op ← field j "op"
    let unitJ : Unit → Json := fun _ => tokJ "None"
    let (s, r) : DS × Json ← match ← getStr op "op", cls with
      | "init", _ => pure (Mix.init s0 (← getStr op "raw"), encR unitJ (.ok ()))
      | "closed", "mix" => let (s, r) := Mix.closed env s0; pure (s, encR tokJ r)
      | "closed", _ => let (s, r) := TW.closed env s0; pure (s, encR tokJ r)
      | "name", "mix" => let (s, r) := Mix.name env s0; pure (s, encR tokJ r)
      | "name", _ => let (s, r) := TW.name env s0; pure (s, encR tokJ r)
      | "mode", _ => let (s, r) := Mix.mode env s0; pure (s, encR tokJ r)
      | "fileno", _ => let (s, r) := Mix.fileno env s0; pure (s, encR tokJ r)
      | "isatty", _ => let (s, r) := Mix.isatty env s0; pure (s, encR tokJ r)
      | "getstate", _ => do
        let n ← (← (← field op "clsname").getArr?).toList.mapM Json.getNat?
        pure (s0, encR unitJ (Mix.getstate n))
      | "repr", "mix" =>
        let (s, r) := Mix.repr env "_pyio" "BufferedReader" s0
        pure (s, encR (fun x => Json.arr #[toJson "str", toJson x]) r)
      | "repr", _ =>
        let (s, r) := TW.repr env "_pyio" "TextIOWrapper" s0
        pure (s, encR (fun x => Json.arr #[toJson "str", toJson x]) r)
      | "deallocWarn", _ => let (s, r) := deallocWarn env "src" s0; pure (s, encR unitJ r)
      | "close", _ => let (s, r) := TW.close env s0; pure (s, encR unitJ r)
      | "detach", _ => let (s, r) := TW.detach env s0; pure (s, encR tokJ r)
      | "getEncoder", _ => let (s, r) := TW.getEncoder env s0; pure (s, encR tokJ r)
      | "localeEncoding", _ => let (s, r) := TW.getLocaleEncoding env s0; pure (s, encR tokJ r)
      | o, _ => throw s!"unknown op {o}"
    let w := s.w
    let stJ := Json.mkObj [("inner", toJson w.inner), ("seekable", toJson w.seekable),
      ("telling", toJson w.telling), ("encoding", toJson w.encoding), ("errors", toJson w.errors),
      ("encoder", toJson w.encoder), ("mode", match w.mode with | some m => toJson m | none => Json.null)]
    return Json.mkObj [("ok", Json.mkObj [("r", r), ("log", Json.arr s.world.toArray), ("state", stJ)])]
  | _ => none

end PyLean.PyIO.Dlg
