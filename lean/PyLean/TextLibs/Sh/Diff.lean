import PyLean.DiffCore
import PyLean.TextLibs.Sh.Tape
import PyLean.TextLibs.Sh.Copy
import PyLean.TextLibs.Sh.Tree
import PyLean.TextLibs.Sh.Arch

/-! `sh.*` difftest cases, see difftest/textlibs_shutil.py -/

namespace PyLean.TextLibs.Sh

open Lean PyLean PyLean.Diff

def fld (j : Json) (n : String) : Json := (j.getObjVal? n).toOption.getD .null
def jList (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList
def natsJ (j : Json) : List Nat := (jList j).map fun x => x.getNat?.toOption.getD 0
/-- `{"i": n}`, `{"a": [k, [..]]}`, `{"l": [k, [..], [items]]}` -/
partial def vJ (j : Json) : V :=
  match j.getObjVal? "i" with
  | .ok n => .int (n.getInt?.toOption.getD 0)
  | _ => match j.getObjVal? "a" with
    | .ok a => let l := jList a; .at ((l.getD 0 .null).getNat?.toOption.getD 0) (natsJ (l.getD 1 .null))
    | _ => let l := jList (fld j "l"); let k := (l.getD 0 .null).getNat?.toOption.getD 0
      let r := (jList (l.getD 2 .null)).map vJ
      .pr (.at k (natsJ (l.getD 1 .null))) (if k = 10 then r.headD default else .list r)
partial def jV : V → Json
  | .int n => Json.mkObj [("i", toJson n)]
  | .at k t => Json.mkObj [("a", toJson [toJson k, toJson t])]
  | .pr (.at 10 t) x => Json.mkObj [("l", toJson [toJson (10 : Nat), toJson t, toJson [jV x]])]
  | .pr (.at k t) l => Json.mkObj [("l", toJson [toJson k, toJson t, toJson (l.unlist.map jV)])]
  | _ => .null
def itemJ (j : Json) : Item :=
  match j.getObjVal? "r" with
  | .ok e => { raise := some (vJ e) }
  | _ => { o := match j.getObjVal? "o" with | .ok v => vJ v | _ => .at 0 [], b := (fld j "b").getBool?.toOption.getD false, i := (fld j "n").getInt?.toOption.getD 0, t := natsJ (fld j "t"),
           stop := (fld j "s").getBool?.toOption.getD true }
def fuel : Nat := 200
/-- The functions by their names, with the arguments of the case, None for one that is left out -/
def table (fn : String) (a : List V) : Option (M St V V) :=
  let W := tW
  let v (i : Nat) : V := a.getD i (.at 0 [])
  let o (i : Nat) : Option V := if v i = .at 12 [] then none else some (v i)
  let u (m : M St V Unit) : M St V V := do m; return W.none
  match fn with
  | "_fastcopy_fcopyfile" => u (fcopyfile W (v 0) (v 1) (v 2))
  | "_determine_linux_fastcopy_blocksize" => some do return V.int (← blocksize W (v 0))
  | "_fastcopy_copy_file_range" => u (copyRange W fuel (v 0) (v 1))
  | "_fastcopy_sendfile" => u (sendfile W fuel (v 0) (v 1))
  | "_copyfileobj_readinto" => u (readintoCopy W fuel (v 0) (v 1) (o 2))
  | "copyfileobj" => u (copyfileobj W fuel (v 0) (v 1) (o 2))
  | "_samefile" => samefile W (v 0) (v 1)
  | "_stat" => stat_ W (v 0)
  | "_islink" => islink_ W (v 0)
  | "copyfile" => copyfile W (v 0) (v 1) (o 2)
  | "copymode" => u (copymode W (v 0) (v 1) (o 2))
  | "_copyxattr" => u (copyxattr W (v 0) (v 1) (o 2))
  | "_copyxattr0" => u (noxattr a [])
  | "copystat" => u (copystat W (v 0) (v 1) (o 2))
  | "copy" => copy W (v 0) (v 1) (o 2)
  | "copy2" => copy2 W (v 0) (v 1) (o 2)
  | "ignore_patterns" => ignorePatterns W a
  | "_ignore_patterns" => ignored W (a.drop 2) (v 0) (v 1)
  | "_copytree" => copytree_ W (match v 0 with | .pr _ l => l.unlist | _ => []) (v 1) (v 2) ⟨v 3, v 4, v 5, v 6, v 7⟩
  | "copytree" => copytree W (v 0) (v 1) ⟨(o 2).getD (W.bool false), (o 3).getD W.none, (o 4).getD (W.glob "copy2"), (o 5).getD (W.bool false), (o 6).getD (W.bool false)⟩
  | "_rmtree_islink0" => islinkNt W (v 0)
  | "_rmtree_islink" => islinkSt W (v 0)
  | "onerror" => u (walkError W (v 1) (v 0))
  | "_rmtree_unsafe" => u (rmtreeUnsafe W fuel (v 0) (v 1) (v 2))
  | "_rmtree_safe_fd" => u (rmtreeSafe W fuel (v 0) (v 1) (v 2))
  | "onexc: pass" => some (pure W.none)
  | "onexc: raise" => onexcRaise W
  | "onexc: onerror" => onexcOld W (v 0) (a.drop 1)
  | "onexc: onexc" => onexcNew W (v 0) (v 1) (v 2) (v 3) []
  | "rmtree" => u (rmtree W (v 0) ((o 1).getD (W.bool false)) ((o 2).getD W.none) ((o 3).getD W.none) ((o 4).getD W.none) ((o 5).getD (W.bool false)))
  | "_basename" => basename W (v 0)
  | "move" => move W (v 0) (v 1) (o 2)
  | "_destinsrc" => destinsrc W (v 0) (v 1)
  | "_is_immutable" => some do return W.bool (← isImmutable W (v 0))
  | "_get_gid" => getGid W (v 0)
  | "_get_uid" => getUid W (v 0)
  | "_make_tarball" => makeTarball W (v 0) (v 1) (v 2) (v 4) (v 5) (v 6) (v 7) (v 8)
  | "_set_uid_gid" => setOwner W (v 1) (v 2) (v 3) (v 4) (v 0)
  | "_make_zipfile" => makeZipfile W fuel (v 0) (v 1) (v 3) (v 4) (v 7)
  | "get_archive_formats" => getArchiveFormats W keyV
  | "get_unpack_formats" => getUnpackFormats W keyV
  | "register_archive_format" => u (registerArchive W (v 0) (v 1) ((o 2).getD W.none) (o 3))
  | "unregister_archive_format" => u (unregisterArchive W (v 0))
  | "make_archive" => makeArchive W (v 0) (v 1) ((o 2).getD W.none) ((o 3).getD W.none) ((o 5).getD (.int 0)) ((o 6).getD W.none) ((o 7).getD W.none) ((o 8).getD W.none)
  | "_check_unpack_options" => u (checkUnpack W (v 0) (v 1))
  | "register_unpack_format" => u (registerUnpack W (v 0) (v 1) (v 2) ((o 3).getD W.none) (o 4))
  | "unregister_unpack_format" => u (unregisterUnpack W (v 0))
  | "_ensure_directory" => u (ensureDirectory W (v 0))
  | "_unpack_zipfile" => u (unpackZip W (v 0) (v 1))
  | "_unpack_tarfile" => u (unpackTar W (v 0) (v 1) ((o 2).getD W.none))
  | "_find_unpack_format" => findFormat W (v 0)
  | "unpack_archive" => u (unpackArchive W (v 0) ((o 1).getD W.none) ((o 2).getD W.none) ((o 3).getD W.none))
  | "disk_usage" => diskUsage W (v 0)
  | "chown" => u (chown W (v 0) ((o 1).getD W.none) ((o 2).getD W.none) ((o 3).getD W.none) ((o 4).getD (W.bool true)))
  | "get_terminal_size" => getTerminalSize W (o 0)
  | "_access_check" => accessCheck W (v 0) (v 1)
  | "_win_path_needs_curdir" => needsCurdir W (v 0) (v 1)
  | "which" => which W (v 0) ((o 1).getD (.int 1)) ((o 2).getD W.none)
  | "__getattr__" => moduleGetattr W (v 0)
  | _ => none
def runWith (table : String → List V → Option (M St V V)) (fn : String) (j : Json) : Except String Json :=
  match table ((fn.drop 3).toString) ((jList (fld j "args")).map vJ) with
  | none => throw s!"no {fn}"
  | some m =>
    let r := m { tape := (jList (fld j "tape")).map itemJ }
    return Json.mkObj [("ok", toJson [(match r.1 with | .ok v => Json.mkObj [("v", jV v)] | .error e => Json.mkObj [("r", jV e)]), toJson (r.2.log.map fun x => toJson [toJson x.1, toJson (x.2.map jV)])])]
def run : String → Json → Except String Json := runWith table
end PyLean.TextLibs.Sh
