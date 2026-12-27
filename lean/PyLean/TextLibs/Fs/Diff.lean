import PyLean.TextLibs.Pl.MkdirLaw
import PyLean.DiffCore
import PyLean.TextLibs.Fs.World

/-! `fs.run` difftest cases: a sequence of calls on a new file system, see difftest/textlibs_fs.py -/

namespace PyLean.TextLibs.Fs

open Lean PyLean PyLean.Diff PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise)

def fldJ (j : Json) (n : String) : Json := (j.getObjVal? n).toOption.getD .null
def arrJ (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList
def nameJ (j : Json) : Name := (j.getStr?.toOption.getD "").toList.map Char.toNat
def natJ (j : Json) : Nat := j.getNat?.toOption.getD 0
def boolJ (j : Json) : Bool := j.getBool?.toOption.getD false
/-- `[absolute, [names], slash]` -/
def txtJ (j : Json) : Txt := let l := arrJ j; { abs := boolJ (l.getD 0 .null), comps := (arrJ (l.getD 1 .null)).map nameJ, slash := boolJ (l.getD 2 .null) }
def strN (n : Name) : String := String.ofList (n.map Char.ofNat)
def jTxt (t : Txt) : Json := toJson [toJson t.abs, toJson (t.comps.map strN), toJson t.slash]
def jKind : Kind → Json | .file => "file" | .dir => "dir" | .link t => jTxt t
def errJ : O → Json
  | .err e => Json.mkObj [("e", toJson (match e with
    | .EEXIST => "EEXIST" | .ENOENT => "ENOENT" | .ENOTDIR => "ENOTDIR" | .EISDIR => "EISDIR" | .ENOTEMPTY => "ENOTEMPTY" | .ELOOP => "ELOOP" | .EXDEV => "EXDEV" | .EINVAL => "EINVAL" | .EBUSY => "EBUSY" | .EBADF => "EBADF"))]
  | .exc c _ => Json.mkObj [("e", toJson c)]
  | _ => Json.mkObj [("e", "?")]
def insertS (x : String) : List String → List String | [] => [x] | y :: r => if x < y then x :: y :: r else y :: insertS x r
def sortS (l : List String) : List String := l.foldl (fun r x => insertS x r) []
def jList' (l : List (Name × Node)) : Json := toJson (sortS (l.map fun x => strN x.1 ++ " " ++ (jKind x.2.kind).compress))
def run1 (j : Json) (s : FS) : Json × FS :=
  let t := txtJ (fldJ j "p")
  let u := txtJ (fldJ j "q")
  let at_ : Option Nat := match fldJ j "at" with | .null => none | x => some (natJ x)
  let d := natJ (fldJ j "d")
  let ok (x : Json) := Json.mkObj [("ok", x)]
  let r1 (r : R FS) : Json × FS := match r with | .ok s => (ok .null, s) | .error e => (errJ (.err e), s)
  let r2 {α : Type} (f : α → Json) (r : R α) : Json × FS := match r with | .ok a => (ok (f a), s) | .error e => (errJ (.err e), s)
  let r3 {α : Type} (f : α → Json) (r : R (α × FS)) : Json × FS := match r with | .ok (a, s) => (ok (f a), s) | .error e => (errJ (.err e), s)
  let r4 {α : Type} (f : α → Json) (r : Except O α × FS) : Json × FS := match r with | (.ok a, s) => (ok (f a), s) | (.error e, s) => (errJ e, s)
  let oat : O := match at_ with | none => .none | some n => .int n
  let null {α : Type} : α → Json := fun _ => .null
  match (fldJ j "o").getStr?.toOption.getD "" with
  | "mkdir" => r1 (s.mkdir t)
  | "makedirs" => (match FS.makedirs (boolJ (fldJ j "ok")) (t.comps.length + 1) s t with | (.ok _, s) => (ok .null, s) | (.error e, s) => (errJ (.err e), s))
  | "pmkdir" => r4 null (Pl.Mk.mkdirF t (boolJ (fldJ j "f")) (boolJ (fldJ j "ok")) (if boolJ (fldJ j "pm") then some (.int 511) else none) s)
  | "symlink" => r1 (s.symlink u t)
  | "unlink" => r1 (s.unlink at_ t)
  | "rmdir" => r1 (s.rmdir at_ t)
  | "rename" => r1 (s.rename t u)
  | "stat" => r2 (fun n => jKind (match n.kind with | .link _ => .link { comps := [] } | k => k)) (s.stat at_ t (boolJ (fldJ j "f")))
  | "same" => r2 (fun b : Bool => toJson b) (do return (← s.stat none t false).ino == (← s.stat none u true).ino)
  | "readlink" => r2 jTxt (s.readlink t)
  | "scandir" => r2 jList' (s.scandir t)
  | "scanfd" => r2 jList' (s.scanfd d)
  | "fstat" => r2 (fun n => jKind n.kind) (s.fstat d)
  | "openr" => r3 (fun n => toJson n) (s.openR at_ t)
  | "openw" => r3 (fun n => toJson n) (s.openW t)
  | "close" => r1 (s.close d)
  | "read" => r3 (fun b => toJson b) (s.read d (natJ (fldJ j "n")))
  | "write" => r3 (fun n => toJson n) (s.write d ((arrJ (fldJ j "b")).map natJ))
  | "sendfile" => r3 (fun n => toJson n) (s.sendfile d (natJ (fldJ j "i")) (natJ (fldJ j "off")) (natJ (fldJ j "n")))
  | "chdir" => match s.look none t true with
    | .ok (p, n) => if n.kind = .dir then (ok .null, { s with cwd := (p, n.ino) }) else (errJ (.err .ENOTDIR), s)
    | .error e => (errJ (.err e), s)
  | "copy2" => r4 null (cpStep t u s)
  | "copytree" => r4 null (copytreeF (.path t) (.path u) s)
  | "rmtree" => r4 null (rmtreeF (fun a => raise (a.getD 3 .none)) (.path t) oat s)
  | "rmtree-ignore" => r4 null (rmtreeF (fun _ => pure .none) (.path t) oat s)
  | "move" => r4 (fun o => match o with | .path t => jTxt t | _ => .null) (moveF (.path t) (.path u) s)
  | "copyfileobj" => r4 null (copyF (natJ (fldJ j "i")) d (match fldJ j "n" with | .null => none | x => some (.int (x.getInt?.toOption.getD 0))) s)
  | "fastcopy" => r4 null (sendF (natJ (fldJ j "i")) d s)
  | _ => (.null, s)
def dump (s : FS) : Json := toJson (sortS (s.nodes.map fun x => "/".intercalate (x.1.map strN) ++ " " ++ (jKind x.2.kind).compress ++ (if x.2.kind = .file then (toJson (s.data x.2.ino)).compress else "")))
/-- The value of each call, and the tree after it, null if that is the tree before it -/
def runAll : List Json → FS → Json → List Json → List Json
  | [], _, _, r => r.reverse
  | j :: l, s, d, r => let (x, s) := run1 j s; let d' := dump s; runAll l s d' (toJson [x, if d' == d then .null else d'] :: r)
def run (j : Json) : Except String Json :=
  let s : FS := { mount := some [109] }
  let s := s.add [[109]] .dir
  .ok (Json.mkObj [("ok", toJson (runAll (arrJ (fldJ j "ops")) s (dump s) []))])
end PyLean.TextLibs.Fs
