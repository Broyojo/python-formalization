import PyLean.TextLibs.Rt.Brace
import PyLean.TextLibs.Rt.MdSet
import PyLean.TextLibs.Rt.ZipGlob
import PyLean.TextLibs.Rt.DiffX
import PyLean.TextLibs.Rt.AddrsMailWrong
import PyLean.TextLibs.Rt.UtilWrong
import PyLean.TextLibs.Rt.HtmlRead
import PyLean.TextLibs.Rt.TreeWrite
import PyLean.TextLibs.Rt.ExcOnly
import PyLean.TextLibs.Rt.ExtMod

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
def obOf : V → Eo.Ob | .tup [a, b] => ⟨optS a, optS b⟩ | _ => ⟨none, none⟩
instance : Inhabited Eo.E := ⟨.mk none [] none .none []⟩
/-- `(type, text, pieces of a SyntaxError, notes, nested exceptions)` -/
partial def tbExcOf : V → Eo.E
  | .tup [t, s, syn, notes, .lst l] => .mk (optS t) ((optS s).getD []) (match syn with | .lst l => some (l.filterMap optS) | _ => none) (match notes with | .lst l => .seq (l.map obOf) | .none => .none | o => .other (obOf o)) (l.map tbExcOf)
  | _ => default
def fOf : Eo.F → V | .str t => .str t | _ => .exc "unmodelled" []
def themeOf : V → Eo.Theme | .tup [.str a, .str b, .str c, .str d] => ⟨a, b, c, d⟩ | _ => ⟨[], [], [], []⟩
def namesOf : V → Except PyExc (List Sh.T) | .lst l => .ok (l.filterMap optS) | .exc c _ => .error (.named c "") | _ => .error (.named "unmodelled" "")
def boOf : V → Option Bool | .bool b => some b | _ => none
def partOf : V → Bv.Part | .tup [.str l, n, f, c] => ⟨l, optS n, optS f, optS c⟩ | _ => ⟨[], none, none, none⟩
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
  | "rty.exconly", [e, group, color, .int depth] => match x with
    | [t0, t1] => some fun s => match Eo.onlyReal (fun b => themeOf (if b then t1 else t0)) 99999 99 (tbExcOf e) (boOf group) (boOf color) depth.toNat Eo.fs0 with
      | (.ok _, r) => (.ok (.lst (r.out.map fOf)), s)
      | (.error _, _) => (.error (.exc "unmodelled" []), s)
    | _ => none
  | "rty.brace", [t] => match x with
    | [.lst l, e] => some fun s => match Bv.bvReal (fun _ => (l.map partOf, optS e)) (l.length + 9) (.obj 0) (stOf [(0, "_fmt", t), (0, "field_spec", .name "field_spec"), (0, "fmt_spec", .name "fmt_spec")]) with
      | (.ok _, _) => (.ok .none, s)
      | (.error e, _) => (.error e, s)
    | _ => none
  | "rty.zipglob", [.lst names, .str at_, .str pat] => some (fun s => (match (Zgl.glReal Nat Zgl.wN ⟨0, at_⟩ pat (Zgl.zipOf (names.filterMap optS), [])).1 with
      | .ok l => .ok (.lst (l.map fun p => .str p.at_))
      | .error e => .error (.exc e.className [.str (CoreLibs.Cli.cs e.message)]), s))
  | "rty.mdadd", [.int now, .str host, .int pid, .int count, .str path, .byt b, md, .lst there] =>
    let f64 : Int → Binary64.F64 := fun n => Binary64.F64.ofBits n.toNat
    let E : Mda.Env := ⟨f64 now, host, pid, fun _ => b⟩
    let old := there.filterMap optS
    let u : Mda.Dk := fun p => if p ∈ old then some ⟨[1], f64 0, f64 0⟩ else none
    let m : Mb.Md.MIn := match md with
      | .tup [.str d, .str i, .int t] => ⟨.email ⟨0, none, none, none⟩, some (d, i, f64 t)⟩
      | .bool true => ⟨.email ⟨0, none, none, none⟩, none⟩
      | _ => ⟨.bytes b, none⟩
    let (r, s', v) := Mb.Md.add (Mda.dW E Mda.wZ) 9 m ({ Mda.s0 with path := path, count := count }, u)
    let names := [Mda.inDir path "tmp" (Mda.keyOf E count), Mda.inDir path "new" (Mda.keyOf E count)] ++ (match md with | .tup [.str d, .str i, _] => [Mb.Md.pj (Mb.Md.pj path d) (Mda.keyOf E count ++ if i = [] then [] else 58 :: i)] | _ => [])
    some fun s => (.ok (.tup [match r with | .ok k => .str k | .error e => .tup [.str (CoreLibs.Cli.cs e.className), .str (CoreLibs.Cli.cs e.message)], .int s'.count,
      .lst ((old ++ names).map fun p => match v p with | some x => .tup [.str p, .byt x.data, .int x.atime.bits, .int x.mtime.bits] | none => .str p)]), s)
  | "rty.mdset", [.int now, .str host, .int pid, .int count, .str path, .byt b, md, .lst names, .lst there, .str key, .tup [.int read, .int mc, .int mn, .int tc, .int tn, .bool opened]] =>
    let f64 : Int → Binary64.F64 := fun n => Binary64.F64.ofBits n.toNat
    let E : Mda.Env := ⟨f64 now, host, pid, fun _ => b⟩
    let old := there.filterMap optS
    let u : Mda.Dk := fun p => if p ∈ old then some ⟨[1], f64 0, f64 0⟩ else none
    let cur := Mb.Md.pj path (CoreLibs.Cli.cs "cur"); let new := Mb.Md.pj path (CoreLibs.Cli.cs "new")
    let C : Mda.Look := ⟨names.filterMap optS, fun p => if p = cur then f64 tc else f64 tn⟩
    let m : Mb.Md.MIn := match md with
      | .tup [.str d, .str i, .int t] => ⟨.email ⟨0, none, none, none⟩, some (d, i, f64 t)⟩
      | .bool true => ⟨.email ⟨0, none, none, none⟩, none⟩
      | _ => ⟨.bytes b, none⟩
    let s1 : Mb.Md.Mdir := { Mda.s0 with path := path, cur := cur, new := new, count := count, read := f64 read, mcur := f64 mc, mnew := f64 mn }
    let (r, _, v) := Mb.Md.setitem (Mda.dW E (Mda.lW C Mda.wZ)) 9 key m ({ s1 with toc := if opened then [] else Mb.Md.table (Mda.vw C u) s1 }, u)
    let seen := ["tmp", "new", "cur"].flatMap fun d => (C.names ++ [key] ++ C.names.map fun n => key ++ 58 :: Mb.Md.last 58 n).map (Mda.inDir path d)
    let files := seen.filterMap fun p => (v p).map fun x => V.tup [.str p, .byt x.data, .int x.atime.bits, .int x.mtime.bits]
    let left := (seen.filter fun p => (v p).isSome).map V.str
    let res : Except V V := match r with
      | .ok _ => .ok (.lst files)
      | .error e => .error (.exc e.className [.str (CoreLibs.Cli.cs e.message), .lst left])
    some fun s => (res, s)
  | "rty.findext", [name] => match x with
    | [.lst suf, .bool nt, .str parent, l] => some (byClass (Xm.xmReal ⟨suf.filterMap optS, nt, fun p => if p = parent then namesOf l else .error (.named "unmodelled" ""), if parent = [] then namesOf l else .error (.named "unmodelled" "")⟩ 999 name))
    | _ => none
  | _, _ => none
def runY := runWith bodiesY
end PyLean.TextLibs.Rt
