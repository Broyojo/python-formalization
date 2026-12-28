import PyLean.TextLibs.Rt.DiffX
import PyLean.TextLibs.Rt.AddrsMailWrong
import PyLean.TextLibs.Rt.UtilWrong
import PyLean.TextLibs.Rt.HtmlRead
import PyLean.TextLibs.Rt.TreeWrite

/-! `rty.*` difftest cases, see difftest/textlibs_values_y.py: as `rtx.*` in DiffX.lean, for the later bodies -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Rt

open Lean PyLean PyLean.Diff

/-- A call of a method of `AddrlistClass` for a field, a position and a list of comments: its value, and what is then in `pos` and `commentlist` -/
def addrRun (name : String) (field : Sh.T) (pos : Int) (com : List V) (args : List V) : Mv V := fun s =>
  match Adr.real name (2 * field.length + 9) (20 * field.length + 9) (args.map toMail) { field, pos, heap := [com.map toMail] } with
  | (.ok v, p) =>
    let v := match v with | .it k => .list (.chain (p.heap.getD k [])) | v => v
    (.ok (.tup [ofMail v, .int p.pos, .lst ((Adr.comments p).map ofMail)]), s)
  | (.error (.py e), _) => (.error (.exc e.className [.str (CoreLibs.Cli.cs e.message)]), s)
  | (.error _, _) => (.error (.exc "unmodelled" []), s)
/-- A datetime as its seconds and its offset -/
def stampOut : JsonMod.Any.V → JsonMod.Any.V
  | .cons _ (.cons (.int w) (.cons tz .nil)) => .tup (.chain [.int w, match tz with | .cons _ (.int i) => .int i | v => v])
  | v => v
def failOf : V → Except PyExc Sh.T
  | .str t => .ok t
  | .exc c [.str m] => .error (.named c (String.ofList (m.map Char.ofNat)))
  | _ => .error (.named "unmodelled" "")
def keyOf : V → Option Ht.Key | .str t => some (.str t) | .tup [.str t] => some (.qname t) | _ => none
def optS : V → Option Sh.T | .str t => some t | _ => none
instance : Inhabited Ht.H := ⟨.note none none⟩
/-- A tree: `(tag, text, tail, attributes, children)`; the tag of a comment is True, that of a processing instruction False. -/
partial def htmlTree : V → Ht.H
  | .tup [.bool true, text, tail, _, _] => .note (optS text) (optS tail)
  | .tup [.bool false, text, tail, _, _] => .pi (optS text) (optS tail)
  | .tup [tag, text, tail, .lst attrs, .lst kids] => .el (keyOf tag) (optS text) (optS tail) (attrs.map fun | .tup [k, v] => ((keyOf k).getD (.str []), keyOf v) | _ => (.str [], none)) (kids.map htmlTree)
  | _ => .note none none
def twArg {α : Type} (f : V → Option α) : V → Option (Option α) | .name "absent" => none | v => some (f v)
def twOut (v : V) (e : V) : Sh.T × Option Et.Z := (match v with | .str t => t | _ => [], match e with | .exc c [.str m] => some (.exc c [.str m]) | _ => none)
def excZ : Et.Z → V | .exc c l => .exc c (l.map fun | .str t => .str t | _ => .none) | _ => .exc "unmodelled" []
def bodiesY (fn : String) (x : List V) (a : List V) : Option (Mv V) :=
  match fn, a with
  | "rty.addr", .str f :: .int p :: .lst c :: args => match x with
    | [.str name] =>
      let name := String.ofList (name.map Char.ofNat)
      -- the default of the signature: `allowcomments=True`
      some (addrRun name f p c (if name == "getdelimited" && args.length == 2 then args ++ [.bool true] else args))
    | _ => none
  | "rty.getaddresses", [.lst l, .bool b] => some (runMail (Adr.real2 999 0 (toMail (.lst l), .bool b)) [] fun v _ => v)
  | "rty.todatetime", [t] => some (runMail (do return stampOut (← Mail.backP (toMail t))) [] fun v _ => v)
  | "rty.params", [l] => some (runMail (Par.real 99 0 (toMail l)) [] fun v _ => v)
  | "rty.collapse", [v, e, f] => match x with
    | [l, .byt raw, .str c, .str er, r] =>
      let K : Par.Codecs := ⟨fun k => if k = c then (failOf l).map fun _ => () else .error (.named "other codec" ""), fun b k e => if b = raw ∧ k = c ∧ e = er then failOf r else .error (.named "other bytes" "")⟩
      some (runMail (Par.collapseReal K (toMail v, toMail e, toMail f)) [] fun v _ => v)
    | _ => none
  | "rty.html", [t, ns] =>
    let l := match ns with | .lst l => l.filterMap (fun | .tup [.str a, .str b] => some (a, b) | _ => none) | _ => []
    some fun s => match Ht.htmReal (fun k => optS ((tableOf x k).getD .none)) 99 99 (.the "write", (htmlTree t).z, .the "qnames", if isNoneV ns then .none else Ht.nsZ l, .none) ([], []) with
      | (.ok _, r) => (.ok (.str r.1), s)
      | (.error e, _) => (.error (excZ e), s)
  | "rty.twrite", [enc, decl, dflt, method, short] => match x with
    | [d, ne, st, se, tt, .bool root] =>
      let P : Tw.Parts := ⟨fun _ => (optS d).getD [], fun _ => (twOut .none ne).2, fun _ _ _ => twOut st se, twOut tt .none⟩
      let b : V → Option Bool | .bool b => some b | _ => none
      some fun s => match Tw.twReal P (if root then .the "root" else .none) (.self, .the "file", Tw.Args.z ⟨twArg optS enc, twArg b decl, twArg optS dflt, twArg optS method, b short⟩) (([], []), []) with
        | (.ok _, r) => (.ok (.str r.1.1), s)
        | (.error e, r) => (.error (.exc "after" [.str r.1.1, excZ e]), s)
    | _ => none
  | _, _ => none
def runY := runWith bodiesY
end PyLean.TextLibs.Rt
