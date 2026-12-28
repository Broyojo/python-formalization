import PyLean.TextLibs.Tar.PutWorld

/-! Wrong functions for `extract`, `extractall`, `extractfile` and what they call: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Taf.Rw

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta PyLean.TextLibs.Taf
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only)

/-- `makelink_with_filter`: no filter for the member instead of the link; a KeyError always an ExtractError; what is at the target stays; the link not made; a root that is missing not noted; `/` stays on Windows -/
theorem makelink_wrong : (¬MakelinkSpec fun W a => makelinkWith W a.1 (fun m => extractMember W a.1 a.2.1 m a.2.2.2.1 true false a.2.2.2.2.1 a.2.2.2.2.2) a.2.2.1 a.2.2.2.1 none none) ∧
    (¬MakelinkSpec fun W a => catch_ (W.isA "KeyError") (makelinkWith W a.1 (fun m => extractMember W a.1 a.2.1 m a.2.2.2.1 true false a.2.2.2.2.1 a.2.2.2.2.2) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) fun _ => raise (exErr "unable to resolve link inside archive")) ∧
    (¬MakelinkSpec fun W a => makelinkWith { W with lexists := fun _ => pure false } a.1 (fun m => extractMember W a.1 a.2.1 m a.2.2.2.1 true false a.2.2.2.2.1 a.2.2.2.2.2) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) ∧
    (¬MakelinkSpec fun W a => (do let m ← linkTarget W.toWalkW a.1 a.2.2.1; fallback W (fun m => extractMember W a.1 a.2.1 m a.2.2.2.1 true false a.2.2.2.2.1 a.2.2.2.2.2) a.2.2.1.ti m a.2.2.2.2.1 a.2.2.2.2.2)) ∧
    (¬MakelinkSpec fun W a => makelinkWith W a.1 (fun m => extractMember W a.1 a.2.1 m a.2.2.2.1 true false a.2.2.2.2.1 a.2.2.2.2.2) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (some (a.2.2.2.2.2.getD []))) ∧
    (¬MakelinkSpec fun W a => makelinkWith { W with nt := false } a.1 (fun m => extractMember W a.1 a.2.1 m a.2.2.2.1 true false a.2.2.2.2.1 a.2.2.2.2.2) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  ⟨ka makelink_spec, (xw [("symlink", E1)]), (4, 2, me 3 "l" 50 "a", cs "l", some (.given 0), some (cs "r")), st tree,
   ka makelink_spec, xw, (4, 2, ⟨4, { (me 4 "h" 49 "q").ti with linkTarget := some (cs "gone") }⟩, cs "h", none, none), st tree,
   ka makelink_spec, xw, (4, 2, me 3 "l" 50 "a", cs "l", none, none), st tree,
   ka makelink_spec, xw, (4, 2, me 3 "l" 50 "a", cs "l", none, none), st tree,
   ka makelink_spec, (xw [("symlink", E1)]), (4, 2, me 3 "l" 50 "a", cs "l", some (.given 1), none), st tree,
   ka makelink_spec, { xw with nt := true, paths := { pathW [] with sep := 92 } }, (4, 2, me 3 "l" 50 "a/b", cs "l", none, none), st tree⟩
/-- `makelink`: the member instead of the link without attributes; by number; only tried as a link -/
theorem makelinkPlain_wrong : (¬MakelinkPlainSpec fun W a => makelinkWith W a.1 (fun m => extractMember W a.1 a.2.1 m a.2.2.2 false false none none) a.2.2.1 a.2.2.2 none none) ∧
    (¬MakelinkPlainSpec fun W a => makelinkWith W a.1 (fun m => extractMember W a.1 a.2.1 m a.2.2.2 true true none none) a.2.2.1 a.2.2.2 none none) ∧
    (¬MakelinkPlainSpec fun W a => makelinkWith W a.1 (fun m => return ()) a.2.2.1 a.2.2.2 none none) :=
  ⟨ka makelinkPlain_spec, (xw [("symlink", E1)]), (4, 2, me 3 "l" 50 "a", cs "l"), st tree,
   ka makelinkPlain_spec, (xw [("symlink", E1)]), (4, 2, me 3 "l" 50 "a", cs "l"), st tree,
   ka makelinkPlain_spec, (xw [("symlink", E1)]), (4, 2, me 3 "l" 50 "a", cs "l"), st tree⟩
/-- `_extract_member`: always with attributes; by name also with numeric_owner; the directory above not made; an unknown type without the line; the mode of the target of a symbolic link; the filter not kept for a link -/
theorem member_wrong : (¬MemberSpec fun W a => extractMember W a.1 a.2.1 a.2.2.1 a.2.2.2.1 true a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) ∧
    (¬MemberSpec fun W a => extractMember W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 false a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) ∧
    (¬MemberSpec fun W a => extractMember { W with exists_ := fun _ => pure true } a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) ∧
    (¬MemberSpec fun W a => extractMember W a.1 a.2.1 ⟨a.2.2.1.id, { a.2.2.1.ti with type := if a.2.2.1.ti.type ∈ supported then a.2.2.1.ti.type else [48] }⟩ a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) ∧
    (¬MemberSpec fun W a => (do extractMember W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2; low (chmod W a.2.2.1.ti a.2.2.2.1))) ∧
    (¬MemberSpec fun W a => extractMember W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 none a.2.2.2.2.2.2.2) :=
  ⟨ka member_spec, xw, (4, 2, me 0 "a", cs "a", false, false, none, none), st tree,
   ka member_spec, xw, (4, 2, me 0 "a", cs "a", true, true, none, none), st tree,
   ka member_spec, xw, (4, 2, me 0 "a", cs "gone/a", true, true, none, none), st tree,
   ka member_spec, xw, (4, 2, me 0 "a" 90, cs "a", false, true, none, none), st tree,
   ka member_spec, xw, (4, 2, me 3 "l" 50 "a", cs "l", true, true, none, none), st tree,
   ka member_spec, (xw [("symlink", E1)]), (4, 2, me 3 "l" 50 "a", cs "l", true, true, some (.given 0), some (cs "r")), st tree⟩
/-- `_get_extract_tarinfo`: no target for a hard link; the filtered member as the unfiltered; the link itself changed and no copy; no line for what is left out; an ExtractError as fatal -/
theorem getExtract_wrong : (¬GetExtractSpec fun W a => (do let r ← getExtract W a.1 a.2.1 a.2.2.1 a.2.2.2; return r.map fun p => (⟨p.1.id, { p.1.ti with linkTarget := none }⟩, p.2))) ∧
    (¬GetExtractSpec fun W a => (do let r ← getExtract W a.1 a.2.1 a.2.2.1 a.2.2.2; return r.map fun p => (p.1, p.1))) ∧
    (¬GetExtractSpec fun W a => (do let r ← getExtract W a.1 a.2.1 a.2.2.1 a.2.2.2; return r.map fun p => (⟨p.2.id, p.1.ti⟩, p.2))) ∧
    (¬GetExtractSpec fun W a => (do let d := (← self_).debug; set_ fun s => { s with debug := 0 }; let r ← getExtract W a.1 a.2.1 a.2.2.1 a.2.2.2; set_ fun s => { s with debug := d }; return r)) ∧
    (¬GetExtractSpec fun W a => (do let m ← memberOf W a.1 a.2.1; match ← tryX (runFilter W a.2.2.1 m a.2.2.2) (fun e => some (do fatal W e; return none)) with | none => (do dbg W.toFileW 2 (cs "tarfile: Excluded " ++ UnicodeObj.unicodeRepr m.ti.name); return none) | some r => return some (r, m))) :=
  ⟨ka getExtract_spec, xw, (4, .inl (cs "h"), .trusted, cs "r"), st tree,
   ka getExtract_spec, xw, (4, .inl (cs "a"), .given 2, cs "r"), st tree,
   ka getExtract_spec, xw, (4, .inl (cs "h"), .trusted, cs "r"), st tree,
   ka getExtract_spec, xw, (4, .inl (cs "a"), .given 0, cs "r"), st tree,
   ka getExtract_spec, (xw [("filter", .named "ExtractError" "x")]), (4, .inl (cs "a"), .given 0, cs "r"), st tree⟩
/-- `_extract_one`: in every mode; attributes always; into the path itself; every exception as fatal; an ExtractError as fatal; the filter not handed on -/
theorem extractOne_wrong : (¬ExtractOneSpec fun W a => (do let m := (← self_).mode; set_ fun s => { s with mode := cs "r" }; extractOne W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2; set_ fun s => { s with mode := m })) ∧
    (¬ExtractOneSpec fun W a => extractOne W a.1 a.2.1 a.2.2.1 a.2.2.2.1 true a.2.2.2.2.2.1 a.2.2.2.2.2.2) ∧
    (¬ExtractOneSpec fun W a => extractOne { W with paths := { W.paths with join := fun p _ => pure p } } a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) ∧
    (¬ExtractOneSpec fun W a => tryX (extractOne W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) fun e => some (fatal W e)) ∧
    (¬ExtractOneSpec fun W a => (do check (some (cs "r")); tryX (do extractMember W a.1 a.2.1 a.2.2.1 (← low (W.paths.join a.2.2.2.1 [a.2.2.1.ti.name])) a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2 (some a.2.2.2.1)) fun e => some (fatal W e))) ∧
    (¬ExtractOneSpec fun W a => extractOne W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 none) :=
  ⟨ka extractOne_spec, xw, (4, 2, me 0 "a", cs "r", false, false, none), st { tree with mode := cs "w" },
   ka extractOne_spec, xw, (4, 2, me 0 "a", cs "r", false, false, none), st tree,
   ka extractOne_spec, xw, (4, 2, me 0 "a", cs "r", false, false, none), st tree,
   ka extractOne_spec, (xw [("open", KI)]), (4, 2, me 0 "a", cs "r", false, false, none), st { tree with errorlevel := 0 },
   ka extractOne_spec, (xw [("chmod", E1)]), (4, 2, me 0 "a", cs "r", true, true, none), st tree,
   ka extractOne_spec, (xw [("symlink", E1)]), (4, 2, me 3 "l" 50 "a", cs "r", true, false, some (.given 0)), st tree⟩
/-- `extract`: attributes always; numeric_owner lost; every member trusted; the unfiltered member extracted; the exception of an unknown filter taken away -/
theorem extract_wrong : (¬ExtractSpec fun W a => extract W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 true a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) ∧
    (¬ExtractSpec fun W a => extract W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 false a.2.2.2.2.2.2.2) ∧
    (¬ExtractSpec fun W a => extract W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 (.text (cs "fully_trusted"))) ∧
    (¬ExtractSpec fun W a => (do let f ← lift (getFilter a.2.2.1 a.2.2.2.2.2.2.2); match ← getExtract W a.1 a.2.2.2.1 f a.2.2.2.2.1 with | none => return () | some (_, t) => extractOne W a.1 a.2.1 t a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 (some f))) ∧
    (¬ExtractSpec fun W a => catch_ (fun e => e.className == "ValueError") (extract W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) fun _ => return ()) :=
  ⟨ka extract_spec, xw, (4, 2, .none_, .inl (cs "a"), cs "r", false, false, .call 1), st tree,
   ka extract_spec, xw, (4, 2, .none_, .inl (cs "a"), cs "r", true, true, .call 1), st tree,
   ka extract_spec, xw, (4, 2, .none_, .inl (cs "a"), cs "r", true, true, .call 0), st tree,
   ka extract_spec, xw, (4, 2, .none_, .inl (cs "a"), cs "r", true, true, .call 2), st tree,
   ka extract_spec, xw, (4, 2, .none_, .inl (cs "a"), cs "r", true, true, .text (cs "q")), st tree⟩
/-- `extractall`: the directories not set at the end; set in the order of the names; set in the order of the members; the given members not looked at; numeric_owner lost; as `extract` for each member; the filter not asked again -/
theorem extractall_wrong : (¬ExtractallSpec fun W a => (do let f ← lift (getFilter a.2.2.1 a.2.2.2.2.2.2); let _ ← eachOf W.toWalkW a.1 .inr a.2.2.2.2.1 (extractPass W a.1 a.2.1 f a.2.2.2.1 a.2.2.2.2.2.1) []; return ())) ∧
    (¬ExtractallSpec fun W a => (do let f ← lift (getFilter a.2.2.1 a.2.2.2.2.2.2); let d ← eachOf W.toWalkW a.1 .inr a.2.2.2.2.1 (extractPass W a.1 a.2.1 f a.2.2.2.1 a.2.2.2.2.2.1) []; eachIn (fun d _ => fixup W f a.2.2.2.1 a.2.2.2.2.2.1 d) (sortD d).reverse ())) ∧
    (¬ExtractallSpec fun W a => (do let f ← lift (getFilter a.2.2.1 a.2.2.2.2.2.2); let d ← eachOf W.toWalkW a.1 .inr a.2.2.2.2.1 (extractPass W a.1 a.2.1 f a.2.2.2.1 a.2.2.2.2.2.1) []; eachIn (fun d _ => fixup W f a.2.2.2.1 a.2.2.2.2.2.1 d) d ())) ∧
    (¬ExtractallSpec fun W a => extractall W a.1 a.2.1 a.2.2.1 a.2.2.2.1 none a.2.2.2.2.2.1 a.2.2.2.2.2.2) ∧
    (¬ExtractallSpec fun W a => extractall W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 false a.2.2.2.2.2.2) ∧
    (¬ExtractallSpec fun W a => eachOf W.toWalkW a.1 .inr a.2.2.2.2.1 (fun m _ => extract W a.1 a.2.1 a.2.2.1 m a.2.2.2.1 true a.2.2.2.2.2.1 a.2.2.2.2.2.2) ()) ∧
    (¬ExtractallSpec fun W a => (do let f ← lift (getFilter a.2.2.1 a.2.2.2.2.2.2); let d ← eachOf W.toWalkW a.1 .inr a.2.2.2.2.1 (extractPass W a.1 a.2.1 f a.2.2.2.1 a.2.2.2.2.2.1) []; eachIn (fun d _ => fixup W .trusted a.2.2.2.1 a.2.2.2.2.2.1 d) (sortD d) ())) :=
  ⟨ka extractall_spec, xw, (4, 2, .none_, cs "r", (some [.inr (me 1 "d" 53), .inr (me 6 "d/d" 53)]), false, .call 1), st tree,
   ka extractall_spec, xw, (4, 2, .none_, cs "r", (some [.inr (me 1 "d" 53), .inr (me 6 "d/d" 53)]), false, .call 1), st tree,
   ka extractall_spec, xw, (4, 2, .none_, cs "r", (some [.inr (me 1 "d" 53), .inr (me 6 "d/d" 53)]), false, .call 1), st tree,
   ka extractall_spec, xw, (4, 2, .none_, cs "r", some [], false, .call 1), st tree,
   ka extractall_spec, xw, (4, 2, .none_, cs "r", some [.inr (me 0 "a")], true, .call 1), st tree,
   ka extractall_spec, xw, (4, 2, .none_, cs "r", (some [.inr (me 1 "d" 53), .inr (me 6 "d/d" 53)]), false, .call 1), st tree,
   ka extractall_spec, xw, (4, 2, .none_, cs "r", (some [.inr (me 1 "d" 53), .inr (me 6 "d/d" 53)]), false, .call 1), st tree⟩
/-- `extractfile`: in every mode; a link as nothing; a link also of a stream; an unknown type as nothing; the first of the name -/
theorem extractfile_wrong : (¬ExtractfileSpec fun W a => (do let m := (← self_).mode; set_ fun s => { s with mode := cs "r" }; let r ← extractfile W a.1 a.2.1 a.2.2; set_ fun s => { s with mode := m }; return r)) ∧
    (¬ExtractfileSpec fun W a => (do check (some (cs "r")); let m ← memberOf W a.1 a.2.2; if issym m.ti = true then return none else extractfile W a.1 a.2.1 a.2.2)) ∧
    (¬ExtractfileSpec fun W a => extractfile { W with isStream := fun _ => false } a.1 a.2.1 a.2.2) ∧
    (¬ExtractfileSpec fun W a => (do let r ← extractfile W a.1 a.2.1 a.2.2; return r.bind fun m => if m.ti.type ∈ supported then some m else none)) ∧
    (¬ExtractfileSpec fun W a => (do let r ← extractfile W a.1 a.2.1 a.2.2; let l := (← self_).members; return r.map fun m => (l.find? fun x => x.ti.name = m.ti.name).getD m)) :=
  ⟨ka extractfile_spec, xw, (4, 2, .inl (cs "a")), st { tree with mode := cs "a" },
   ka extractfile_spec, xw, (4, 2, .inl (cs "l")), st tree,
   ka extractfile_spec, xw, (4, 2, .inl (cs "l")), st { tree with fileobj := 9 },
   ka extractfile_spec, xw, (4, 2, .inr (me 0 "a" 90)), st tree,
   ka extractfile_spec, xw, (4, 2, .inl (cs "a")), st full⟩
/-- The archive is the number 1; 'no' is no archive. The answer of the parser is `a`. -/
def mw (a : Args') (bad : List (String × PyExc) := []) : MainW Wd Nat where
  parse d l := note bad "parse" [d, [l.length]] a
  bye n t := note bad "exit" [nn n, t] ()
  help := note bad "help" [] (cs "usage")
  say t := note bad "say" [t] ()
  sayErr t := note bad "err" [t] ()
  ext p := note bad "ext" [p] (p.dropWhile (· ≠ 46))
  isTar p := note bad "is" [p] (p ≠ cs "no")
  opened n m := note bad "open" [n, m] 1
  enter h := note bad "enter" [[h]] (h + 1)
  leave h b := note bad "leave" [[h], [if b = true then 1 else 0]] ()
  members h := note bad "members" [[h]] (cs "[]")
  list h v := note bad "list" [[h], [if v = true then 1 else 0]] ()
  extractall h p f := note bad "extractall" ([[h], p] ++ f.toList) ()
  add h n := note bad "add" [[h], n] ()
macro "km" V:term : term => `(fun x => Only.wrong (main_spec Wd Nat $V) () ({} : Wd) (by decide +kernel) (x Wd Nat $V))
/-- `main`: --filter always good; the filter not handed on; a file that is no archive opened; never verbose; the ending of the name not looked at; the archive left open after an exception; --list before --test; the directory not looked at; the object that is opened in the place of that of `__enter__` -/
theorem main_wrong : (¬MainSpec fun V => main { V with parse := fun d l => (do let a ← V.parse d l; return if a.extract = none then { a with filter := none } else a) }) ∧
    (¬MainSpec fun V => main { V with extractall := fun h p _ => V.extractall h p none }) ∧
    (¬MainSpec fun V => main { V with isTar := fun p => (do let _ ← V.isTar p; return true) }) ∧
    (¬MainSpec fun V => main { V with parse := fun d l => (do let a ← V.parse d l; return { a with verbose := false }) }) ∧
    (¬MainSpec fun V => main { V with opened := fun n m => V.opened n (if m.head? = some 119 then cs "w" else m) }) ∧
    (¬MainSpec fun V => main { V with leave := fun h b => if b = true then V.leave h b else pure () }) ∧
    (¬MainSpec fun V => main { V with parse := fun d l => (do let a ← V.parse d l; return if a.list ≠ none then { a with test := none } else a) }) ∧
    (¬MainSpec fun V => main { V with extractall := fun h _ f => V.extractall h (cs ".") f }) ∧
    (¬MainSpec fun V => main { V with enter := fun h => (do let _ ← V.enter h; return h) }) :=
  ⟨km (mw { filter := some (cs "tar"), list := some (cs "a") }),
   km (mw { filter := some (cs "tar"), extract := some [cs "a"] }),
   km (mw { test := some (cs "no") }),
   km (mw { verbose := true, extract := some [cs "a", cs "d"] }),
   km (mw { create := some [cs "a.tgz", cs "x"] }),
   km (mw { create := some [cs "a", cs "x"] } [("add", E1)]),
   km (mw { test := some (cs "a"), list := some (cs "b") }),
   km (mw { extract := some [cs "a", cs "d"] }),
   km (mw { test := some (cs "a") })⟩
end PyLean.TextLibs.Taf.Rw
