import PyLean.TextLibs.Rt.DiffV
import PyLean.TextLibs.Rt.Opt2Wrong
import PyLean.TextLibs.Rt.Path3Wrong
import PyLean.TextLibs.Rt.TarballWrong
import PyLean.TextLibs.Rt.SendWrong
import PyLean.TextLibs.Rt.ConfigWrong
import PyLean.TextLibs.Rt.LogRecWrong
import PyLean.TextLibs.Rt.QnameWrong
import PyLean.TextLibs.Rt.FlushWrong
import PyLean.TextLibs.Rt.FormattersWrong
import PyLean.TextLibs.Rt.MailWrong
import PyLean.TextLibs.Rt.MailTimeWrong
import PyLean.TextLibs.Rt.MailDateWrong
import PyLean.TextLibs.Rt.CsvRowWrong

/-! `rtx.*` difftest cases, see difftest/textlibs_values_x.py: as `rtv.*` in DiffV.lean, for the later bodies -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Rt

open Lean PyLean PyLean.Diff

/-- A value of the world of the email modules, and back -/
partial def ofMail : JsonMod.Any.V → V
  | .none => .none | .bool b => .bool b | .int i => .int i | .str t => .str t | .bytes t => .byt t
  | .tup t => .tup (t.items.map ofMail) | .list t => .lst (t.items.map ofMail) | _ => .exc "unmodelled" []
partial def toMail : V → JsonMod.Any.V
  | .none => .none | .bool b => .bool b | .int i => .int i | .str t => .str t | .byt t => .bytes t
  | .tup l => .tup (.chain (l.map toMail)) | .lst l => .list (.chain (l.map toMail)) | _ => .glob "unmodelled"
def runMail (m : JsonMod.DecObj.JM JsonMod.Any.St JsonMod.Any.V JsonMod.Any.V) (its : List (List JsonMod.Any.V)) (f : V → List V → V) : Mv V := fun s =>
  match m { tape := [], its } with
  | (.ok v, s') => (.ok (f (ofMail v) ((s'.its.getD 0 []).map ofMail)), s)
  | (.error (.py e), _) => (.error (.exc e.className [.str (CoreLibs.Cli.cs e.message)]), s)
  | (.error _, _) => (.error (.exc "unmodelled" []), s)
/-- The items of the generator of `_dict_to_list` -/
def itemsOf (O : Csv.Obj.Real.KOps Sh.T) : Nat → Csv.Obj.Real.S Sh.T → List V → Except V V
  | 0, _, _ => .error (.exc "unmodelled" [])
  | n + 1, s, acc => match Csv.Obj.genStep (Csv.Obj.Real.W0 O) .self .dict .it s with
    | (.ok none, _) => .ok (.lst acc)
    | (.ok (some (Csv.Obj.Real.V.el t)), s) => itemsOf O n s (acc ++ [.str t])
    | _ => .error (.exc "unmodelled" [])
/-- `x` as a table from texts to values -/
def tableOf (x : List V) (t : Sh.T) : Option V := x.findSome? fun | .tup [.str a, v] => if a = t then some v else none | _ => none
def homeOf (x : List V) (u : Sh.T) : Option Sh.T := match tableOf x u with | some (.str h) => some h | _ => none
/-- Which calls raise: `(name, exception)` -/
def badOf (v : V) (n : String) (_ : List V) : Option V := match v with | .lst l => tableOf l (CoreLibs.Cli.cs n) | _ => none
def orErr : V → Except V Sh.T | .str t => .ok t | e => .error e
/-- The fields of a time by its whole seconds; `nope` for one that is not there -/
def stampOf (v : V) : Stamp := match timeOf v with | some t => t | none => ⟨0, 0, 0, 0, 0, 0, 0, false⟩
def timesOf (x : List V) (n : Int) : Stamp := (x.findSome? fun | .tup [.int a, v] => if a = n then some (stampOf v) else none | _ => none).getD (stampOf .none)
def floOf : V → Option (Int × Int) | .clo "float" [.int n, .int d] => some (n, d) | _ => none
/-- `computeRollover` in the test gives a sum that shows all its arguments. -/
def rollX (l : List V) (t : Int) : Int := match l with
  | [.str w, .int i, .bool u, a, d] => t + 3 * i + (w.sum : Int) + (if u = true then 1000 else 0) + (if isNoneV a = true then 0 else 5000) + (match d with | .int d => 10000 * (d + 1) | _ => 0)
  | _ => -1
def optV (v : V) : Option V := match v with | .name "absent" => none | v => some v
/-- The import system of the test: the imports that fail, and the attributes `(object, name, after which import or None, value or exception)` -/
def impOf (raising attrs : List V) : ImpW := ⟨tableOf raising, fun u => .name (String.ofList (u.map Char.ofNat)), fun l o n => (attrs.findSome? fun
  | .tup [.name a, .str b, w, v] => if isN o a = true ∧ b = n ∧ (match w with | .str u => hasT l u | _ => true) = true then some (match v with | .exc c a => .error (.exc c a) | v => .ok v) else none
  | _ => none).getD (.error (.exc "AttributeError" [.str n]))⟩
def orErrV : V → Option (Except V V) | .none => none | .exc c a => some (.error (.exc c a)) | v => some (.ok v)
def bodiesX (fn : String) (x : List V) (a : List V) : Option (Mv V) :=
  match fn, a with
  | "rtx.titles", [k, o] => some (Op.optionStrings Ws 999 (k, o))
  | "rtx.store", [k, p] => some (unitV (Op.storeStrings (Wg 999) 999 (k, p)))
  | "rtx.parents", [k, i] => some (Pl.parentsItem Pp (k, i))
  | "rtx.absolute", [k] => match x with | [.str w] => some (Pl.absolute (Wa w fun _ => none) k) | _ => none
  | "rtx.expanduser", [k] => some (Pl.expanduser (Wa [] (homeOf x)) k)
  | "rtx.tarball", [b, d, c, y, o, g, r] => match x with
    | [.str cwd, .lst sup, .lst ex, uid, gid] => some (Sh.makeTarball (Wtar ⟨fun c => ((strs sup).getD []).contains c, fun t => ((strs ex).getD []).contains t, cwd, uid, gid⟩) b d c y o g .none r)
    | _ => none
  | "rtx.syslog", [k, r] => match x with
    | [t, .tup [a, b, .name c], d, e] => some (unitV (Lh.sysEmit (Wsys ⟨orErr t, (a, b, c), d, badOf e⟩) (k, r)))
    | _ => none
  | "rtx.smtp", [k, r] => match x with | [t, d, e] => some (unitV (Lh.mailEmit (Wmail ⟨orErr t, d, badOf e⟩) (k, r))) | _ => none
  | "rtx.http", [k, r] => match x with | [t, e] => some (unitV (Lh.httpEmit (Whttp ⟨fun _ => orErr t, badOf e⟩) (k, r))) | _ => none
  | "rtx.formattime", [k, r, d] => match x with | [t] => some (Lg.formatTime (Wfmt fun _ _ => stampOf t) (k, r, optV d)) | _ => none
  | "rtx.timedinit", [k, f, w, i, b, e, d, u, a, r] => match x with
    | [m, now, bad_, .bool u8] => (floOf now).map fun now => unitV (Lh.timedInit (Winit ⟨fun _ => floOf m, now, (CoreLibs.Cli.cs "/w/" ++ ·), rollX, badOf bad_, u8⟩) (k, { filename := f, when_ := optV w, interval := optV i, backupCount := optV b, encoding := optV e, delay := optV d, utc := optV u, atTime := optV a, errors := optV r }))
    | _ => none
  | "rtx.dorollover", [k] => match x with
    | [now, .lst loc, .lst gm, .lst there, .lst old, bad_, .str z] => (floOf now).map fun now => unitV (Lh.timedRollover (Wdo ⟨now, timesOf loc, timesOf gm, rollX, (· ++ z), fun f => ((strs there).getD []).contains f, fun l => ((strs old).getD []).take l.length, badOf bad_⟩) 99 k)
    | _ => none
  | "rtx.resolvename", [t] => match x with | [.lst a, .lst b] => some (Lf.resolveName (Wimp (impOf a b)) 99 t) | _ => none
  | "rtx.resolve", [k, t] => match x with | [.lst a, .lst b] => some (Lf.resolve (Wimp (impOf a b)) 99 (k, t)) | _ => none
  | "rtx.convert", [k, v] => some (Lf.convert (Wconv fun c t => if c = CoreLibs.Cli.cs "raise" then .error (.exc "ValueError" [.str t]) else .ok (.tup [.str c, .str t])) (k, v))
  | "rtx.record", [k, .tup [a, b, c, d, e, f, g, h, i]] => match x with
    | [.int ct, .int st, .tup [.bool f1, .bool f2, .bool f3, .bool f4], id_, tn, pn, .bool gp, pid, tk] =>
      some (unitV (Lg.recordInit (Wrec ⟨ct.toNat, st, fun l => .tup [.str (CoreLibs.Cli.cs "lvl"), l], f1, f2, f3, f4, id_, tn, orErrV pn, gp, pid, orErrV tk⟩) (k, ⟨a, b, c, d, e, f, g, optV h, optV i⟩)))
    | _ => none
  | "rtx.qname", [k, q, u] => some (Et.c14nQname Wqn 99 (k, q, optV u))
  | "rtx.flush", [k] => match x with | [.str w, e] => some (unitV (Et.c14nFlush (Wfl ⟨fun c => c != 58 && c != 10 && w.contains c, by simp, by simp, badOf e⟩) (k, none))) | _ => none
  | "rtx.formatters", [] => match x with
    | [.lst secs, .lst evs, .lst rs] =>
      let find (l : List V) (t : Sh.T) : Except V V := match tableOf l t with | some (.exc c a) => .error (.exc c a) | some v => .ok v | none => .error (.exc "unmodelled" [.str t])
      let w : CpW := ⟨fun s => (tableOf secs s).isSome, fun s o => match tableOf secs s with | some (.lst l) => (match tableOf l o with | some (.str t) => some t | _ => none) | _ => none, find evs, find rs,
        fun c a d => match c, a with | .name "bad", _ => .error (.exc "RuntimeError" [.str (CoreLibs.Cli.cs "no")]) | c, a => .ok (.tup [c, .tup a, d.getD (.name "nodefaults")])⟩
      some (do
        let r ← Lf.createFormatters (Wcp w) 99 (.name "cp")
        match r with | .obj k => attrV "[]" (.obj k) | v => pure v)
    | _ => none
  | "rtx.decode2231", [t] => some (runMail (Em.dec2231P Mail.mW (toMail t)) [] fun v _ => v)
  | "rtx.maxappend", [.lst l, p, m, e] => some (runMail (Em.maxAppendP Mail.mW (.it 0, toMail p, toMail m, toMail e)) [l.map toMail] fun v l => .tup [v, .lst l])
  | "rtx.mktimetz", [.tup l] => match x with
    | [r] =>
      let mk (a : List JsonMod.Any.V) : Except PyExc Int := if a = (l.take 8).map toMail ++ [.int (-1)] then (match r with | .int n => .ok n | _ => .error (.overflowError "mktime argument out of range")) else .error (.valueError "other tuple")
      some (runMail (Em.mktimeTzP (Mail.dW mk) (toMail (.tup l))) [] fun v _ => v)
    | _ => none
  | "rtx.formatdt", [.int t, z, g] =>
    let tz := match z with | .none => .none | .int m => Mail.zoneV m | _ => Mail.utcV
    some (runMail (Em.formatDtP (Mail.sW (fun _ => 0) Mail.sCall0) (Mail.stampV t tz, toMail g)) [] fun v _ => v)
  | "rtx.formatdate", [t, l, g] => match x with
    | [.int now, .int off] => some (runMail (Em.formatdateP (Mail.sW (fun _ => off) (Mail.sCall (fun _ => off) now)) (toMail t, toMail l, toMail g)) [] fun v _ => v)
    | _ => none
  | "rtx.dicttolist", [.lst names, .lst row, .bool strict, .str rest] => match x with
    | [.lst order, .lst reprs] =>
      let t : V → Sh.T | .str t => t | _ => []
      let O : Csv.Obj.Real.KOps Sh.T := ⟨fun a b => a == b, fun _ => none, fun _ => none, fun k => .ok (match tableOf reprs k with | some (.str r) => String.ofList (r.map Char.ofNat) | _ => "?"), fun _ => none,
        fun l => (order.map t).filter l.contains⟩
      let s : Csv.Obj.Real.S Sh.T := { names := some (names.map t), restkey := [], restval := rest, «raises» := strict, d := row.map fun | .tup [.str k, .str v] => (k, .el v) | _ => ([], .el []) }
      some fun st => (match Csv.Obj.dictToList (Csv.Obj.Real.W0 O) 99 .self .dict s with
        | (.ok _, s) => itemsOf O 99 s []
        | (.error e, _) => .error (.exc e.className [.str (CoreLibs.Cli.cs e.message)]), st)
    | _ => none
  | _, _ => none
def runX := runWith bodiesX
end PyLean.TextLibs.Rt
