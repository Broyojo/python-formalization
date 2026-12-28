import PyLean.TextLibs.Tar.PutWorld

/-! Wrong functions for the methods that make a file, and the error handlers: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Taf.Rw

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta PyLean.TextLibs.Taf
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only)

/-- `_handle_nonfatal_error`: raised from errorlevel 1 on; never raised; no line -/
theorem nonfatal_wrong : (¬NonfatalSpec fun W e => (do if (← self_).errorlevel > 0 then raise e else nonfatal W e)) ∧
    (¬NonfatalSpec fun W e => dbg W.toFileW 1 (cs "tarfile: " ++ cs e.message)) ∧
    (¬NonfatalSpec fun W e => (do if (← self_).errorlevel > 1 then raise e)) :=
  ⟨ka nonfatal_spec, xw, (.named "ExtractError" "x"), st tree,
   ka nonfatal_spec, xw, (.named "ExtractError" "x"), st { tree with errorlevel := 2 },
   ka nonfatal_spec, xw, (.named "ExtractError" "x"), st tree⟩
/-- `_handle_fatal_error`: as the other one; the name of the file left out; an OSError as any other -/
theorem fatal_wrong : (¬FatalSpec fun W e => nonfatal W e) ∧
    (¬FatalSpec fun W e => fatal { W with osInfo := fun e => ((W.osInfo e).1, none) } e) ∧
    (¬FatalSpec fun W e => fatal { W with isA := fun _ _ => false } e) :=
  ⟨ka fatal_spec, xw, E1, st tree,
   ka fatal_spec, xw, E1, st { tree with errorlevel := 0 },
   ka fatal_spec, xw, E1, st { tree with errorlevel := 0 }⟩
/-- `_log_no_directory_fixup`: level 1; the name without repr; without the reason -/
theorem noFixup_wrong : (¬NoFixupSpec fun W a => dbg W.toFileW 1 (cs "tarfile: Not fixing up directory " ++ UnicodeObj.unicodeRepr a.1 ++ cs " (" ++ a.2 ++ cs ")")) ∧
    (¬NoFixupSpec fun W a => dbg W.toFileW 2 (cs "tarfile: Not fixing up directory " ++ a.1 ++ cs " (" ++ a.2 ++ cs ")")) ∧
    (¬NoFixupSpec fun W a => noFixup W a.1 []) :=
  ⟨ka noFixup_spec, xw, (cs "d", cs "missing"), st { tree with debug := 1 },
   ka noFixup_spec, xw, (cs "d", cs "missing"), st tree,
   ka noFixup_spec, xw, (cs "d", cs "missing"), st tree⟩
/-- `makedir`: the mode of the member; 0o700 also without a mode; what is there always good; never good -/
theorem makedir_wrong : (¬MakedirSpec fun W a => catch_ (W.isA "FileExistsError") (low (W.mkdir a.2 a.1.mode)) fun e => (do if (← low (W.isdirP a.2)) = false then raise e)) ∧
    (¬MakedirSpec fun W a => makedir W { a.1 with mode := some 0 } a.2) ∧
    (¬MakedirSpec fun W a => catch_ (W.isA "FileExistsError") (makedir W a.1 a.2) fun _ => return ()) ∧
    (¬MakedirSpec fun W a => low (W.mkdir a.2 (a.1.mode.map fun _ => 0o700))) :=
  ⟨ka makedir_spec, xw, ((me 1 "d" 53).ti, cs "d"), st tree,
   ka makedir_spec, xw, ({ (mk 1 "d" 53).ti with mode := none }, cs "d"), st tree,
   ka makedir_spec, (xw [("mkdir", .named "FileExistsError" "x")]), ((me 1 "d" 53).ti, cs "f"), st tree,
   ka makedir_spec, (xw [("mkdir", .named "FileExistsError" "x")]), ((me 1 "d" 53).ti, cs "d"), st tree⟩
/-- `makefile`: the file read where it stands; a sparse member as a plain one; the target closed twice, also after an exception; the hole at the end left out; the size not looked at -/
theorem makefile_wrong : (¬MakefileSpec fun W a => (do let s ← self_; withNew W a.2 fun f => low (copyfileobj (pair W.toFileW s.fileobj f) readErr (some a.1.size) s.copybufsize))) ∧
    (¬MakefileSpec fun W a => makefile W { a.1 with sparse := none } a.2) ∧
    (¬MakefileSpec fun W a => makefile { W with close := fun f => (do W.close f; W.close f) } a.1 a.2) ∧
    (¬MakefileSpec fun W a => makefile { W with truncate := fun _ => pure () } a.1 a.2) ∧
    (¬MakefileSpec fun W a => makefile W { a.1 with size := 0 } a.2) :=
  ⟨ka makefile_spec, xw, ((me 0 "a").ti, cs "a"), st tree,
   ka makefile_spec, xw, ({ (me 1 "s" 83 "" 9).ti with sparse := some [(4, 2)] }, cs "s"), st tree (List.replicate 20 1),
   ka makefile_spec, (xw [("write", E1)]), ((me 0 "a" 48 "" 2).ti, cs "a"), st tree [1, 2, 3],
   ka makefile_spec, xw, ({ (me 1 "s" 83 "" 9).ti with sparse := some [(4, 2)] }, cs "s"), st tree (List.replicate 20 1),
   ka makefile_spec, xw, ((me 0 "a" 48 "" 9).ti, cs "a"), st tree [1, 2, 3]⟩
/-- `makeunknown`: no line; the line first; nothing extracted -/
theorem makeunknown_wrong : (¬MakeunknownSpec fun W a => makefile W a.1 a.2) ∧
    (¬MakeunknownSpec fun W a => (do dbg W.toFileW 1 (cs "tarfile: Unknown file type " ++ PyLean.TextLibs.Re.bytesRepr a.1.type ++ cs ", extracted as regular file."); makefile W a.1 a.2)) ∧
    (¬MakeunknownSpec fun W a => dbg W.toFileW 1 (cs "tarfile: Unknown file type " ++ PyLean.TextLibs.Re.bytesRepr a.1.type ++ cs ", extracted as regular file.")) :=
  ⟨ka makeunknown_spec, xw, ((me 0 "a" 90).ti, cs "a"), st tree,
   ka makeunknown_spec, xw, ((me 0 "a" 90).ti, cs "a"), st tree,
   ka makeunknown_spec, xw, ((me 0 "a" 90).ti, cs "a"), st tree⟩
/-- `makefifo`: never; always; nothing done without the function -/
theorem fifo_wrong : (¬FifoSpec fun W a => raise (exErr "fifo not supported by system")) ∧
    (¬FifoSpec fun W a => W.mkfifo a) ∧
    (¬FifoSpec fun W a => if W.hasMkfifo = true then W.mkfifo a else pure ()) :=
  ⟨ka fifo_spec, xw, cs "p", ({} : Wd),
   ka fifo_spec, { xw with hasMkfifo := false }, cs "p", ({} : Wd),
   ka fifo_spec, { xw with hasMkfifo := false }, cs "p", ({} : Wd)⟩
/-- `makedev`: both kinds alike; without a mode 0o600 forgotten; os.makedev not looked for; major and minor changed about -/
theorem device_wrong : (¬DeviceSpec fun W a => makedevice W { a.1 with type := [51] } a.2) ∧
    (¬DeviceSpec fun W a => makedevice W { a.1 with mode := some (a.1.mode.getD 0) } a.2) ∧
    (¬DeviceSpec fun W a => makedevice { W with hasMakedev := true } a.1 a.2) ∧
    (¬DeviceSpec fun W a => makedevice W { a.1 with devmajor := a.1.devminor, devminor := a.1.devmajor } a.2) :=
  ⟨ka device_spec, xw, ((me 0 "b" 52).ti, cs "b"), ({} : Wd),
   ka device_spec, xw, ({ (mk 0 "b" 52).ti with mode := none }, cs "b"), ({} : Wd),
   ka device_spec, { xw with hasMakedev := false }, ((me 0 "b" 52).ti, cs "b"), ({} : Wd),
   ka device_spec, xw, ({ (me 0 "b" 52).ti with devmajor := 3 }, cs "b"), ({} : Wd)⟩
/-- `chown`: always by name; without being root; an OverflowError comes out; the target of a symbolic link; user and group changed about; without a name -1 -/
theorem chown_wrong : (¬ChownSpec fun W a => chown W a.1 a.2.1 false) ∧
    (¬ChownSpec fun W a => chown { W with geteuid := (do let _ ← W.geteuid; return 0) } a.1 a.2.1 a.2.2) ∧
    (¬ChownSpec fun W a => chown { W with isA := fun c e => c != "OverflowError" && W.isA c e } a.1 a.2.1 a.2.2) ∧
    (¬ChownSpec fun W a => chown { W with hasLchown := false } a.1 a.2.1 a.2.2) ∧
    (¬ChownSpec fun W a => chown W { a.1 with uid := a.1.gid, gid := a.1.uid } a.2.1 a.2.2) ∧
    (¬ChownSpec fun W a => chown W { a.1 with uid := if a.1.uname = some [] then none else a.1.uid } a.2.1 a.2.2) :=
  ⟨ka chown_spec, xw, ((me 0 "a").ti, cs "a", true), ({} : Wd),
   ka chown_spec, { xw with geteuid := fun u => (.ok 5, u) }, ((me 0 "a").ti, cs "a", true), ({} : Wd),
   ka chown_spec, (xw [("chown", .overflowError "x")]), ((me 0 "a").ti, cs "a", true), ({} : Wd),
   ka chown_spec, xw, ((me 0 "l" 50).ti, cs "l", true), ({} : Wd),
   ka chown_spec, xw, ((me 0 "a").ti, cs "a", true), ({} : Wd),
   ka chown_spec, xw, ({ (me 0 "a").ti with uname := some [] }, cs "a", false), ({} : Wd)⟩
/-- `chmod`: 0 without a mode; the OSError comes out; the OSError taken away -/
theorem chmod_wrong : (¬ChmodSpec fun W a => chmod W { a.1 with mode := some (a.1.mode.getD 0) } a.2) ∧
    (¬ChmodSpec fun W a => chmod { W with isA := fun _ _ => false } a.1 a.2) ∧
    (¬ChmodSpec fun W a => catch_ isExtractE (chmod W a.1 a.2) fun _ => return ()) :=
  ⟨ka chmod_spec, xw, ({ (mk 0 "a").ti with mode := none }, cs "a"), ({} : Wd),
   ka chmod_spec, (xw [("chmod", E1)]), ((me 0 "a").ti, cs "a"), ({} : Wd),
   ka chmod_spec, (xw [("chmod", E1)]), ((me 0 "a").ti, cs "a"), ({} : Wd)⟩
/-- `utime`: 0 without a time; the OSError comes out; the OSError taken away; without the function called all the same -/
theorem utime_wrong : (¬UtimeSpec fun W a => utime W { a.1 with mtime := if a.1.mtime = .none then .int 0 else a.1.mtime } a.2) ∧
    (¬UtimeSpec fun W a => utime { W with isA := fun _ _ => false } a.1 a.2) ∧
    (¬UtimeSpec fun W a => catch_ isExtractE (utime W a.1 a.2) fun _ => return ()) ∧
    (¬UtimeSpec fun W a => utime { W with hasUtime := true } a.1 a.2) :=
  ⟨ka utime_spec, xw, ({ (me 0 "a").ti with mtime := .none }, cs "a"), ({} : Wd),
   ka utime_spec, (xw [("utime", E1)]), ((me 0 "a").ti, cs "a"), ({} : Wd),
   ka utime_spec, (xw [("utime", E1)]), ((me 0 "a").ti, cs "a"), ({} : Wd),
   ka utime_spec, { xw with hasUtime := false }, ((me 0 "a").ti, cs "a"), ({} : Wd)⟩
/-- `_get_filter_function`: fully_trusted without an argument; a name of `extraction_filter` good; an unknown name as data; the KeyError comes out -/
theorem getFilter_wrong : (¬GetFilterSpec fun xf a => match xf, a with | .none_, .none_ => .ok .trusted | xf, a => getFilter xf a) ∧ (¬GetFilterSpec fun xf a => getFilter (match xf with | .text _ => .none_ | x => x) a) ∧
    (¬GetFilterSpec fun xf a => match getFilter xf a with | .ok f => .ok f | .error _ => .ok .data) ∧ ¬GetFilterSpec fun xf a => match a with | .text n => (match getFilter xf (.text n) with | .ok f => .ok f | .error _ => .error (.keyError (Zf.str n))) | a => getFilter xf a := by
  have k : ∀ (g : XArg Nat → FArg Nat → Py (Flt Nat)) xf a, g xf a ≠ getFilter xf a → ¬∀ (xf : XArg Nat) (a : FArg Nat) R, GetFilterIs xf a R ↔ R = g xf a :=
    fun g xf a hne h => hne ((getFilter_spec Nat xf a _).1 ((h xf a _).2 rfl))
  exact ⟨fun h => k _ .none_ .none_ (by decide +kernel) (h Nat), fun h => k _ (.text (cs "data")) .none_ (by decide +kernel) (h Nat), fun h => k _ .none_ (.text (cs "q")) (by decide +kernel) (h Nat), fun h => k _ .none_ (.text (cs "q")) (by decide +kernel) (h Nat)⟩
end PyLean.TextLibs.Taf.Rw
