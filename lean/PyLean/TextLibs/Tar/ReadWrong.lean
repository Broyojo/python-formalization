import PyLean.TextLibs.Ta.ProcWrong
import PyLean.TextLibs.Tar.ReadSpec

/-! Wrong functions for the reading methods of TarFile: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Taf.Rw

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta PyLean.TextLibs.Taf
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Ret Err)
macro "ko" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))

/-- One file with its bytes and place, and the steps so far -/
structure Wd where
  data : B := []
  pos : Nat := 0
  log : List (List T) := []
  deriving DecidableEq
/-- A step that is noted; it raises if it is in the list. -/
def note {α : Type} (bad : List (String × PyExc)) (n : String) (a : List T) (v : α) : M Wd α := fun u =>
  let u := { u with log := u.log ++ [cs n :: a] }
  match bad.find? (·.1 == n) with | some e => (.error e.2, u) | none => (.ok v, u)
def nn (n : Int) : T := [if n < 0 then 1 else 0, n.natAbs]
def isa (c : String) (e : PyExc) : Bool := if c = "Exception" then e.className != "KeyboardInterrupt" else if c = "zlib.error" then e.className == "error" else if c = "lzma.LZMAError" then e.className == "LZMAError" else if c = "zstd.ZstdError" then e.className == "ZstdError" else e.className == c
/-- `make` gives the file 5; 'gone' does not exist; every file is true but 0. -/
def tw (bad : List (String × PyExc) := []) : CompW Wd Nat where
  read f n u := match note bad "read" [[f], nn n] () u with
    | (.ok _, u) => let r := (u.data.drop u.pos).take n.toNat; (.ok r, { u with pos := u.pos + r.length })
    | (.error e, u) => (.error e, u)
  tell f u := match note bad "tell" [[f]] () u with | (.ok _, u) => (.ok u.pos, u) | (.error e, u) => (.error e, u)
  seek f n u := match note bad "seek" [[f], nn n] () u with | (.ok _, u) => (.ok (), { u with pos := n.toNat }) | (.error e, u) => (.error e, u)
  write f b := note bad "write" [[f], [b.length]] ()
  close f := note bad "close" [[f]] ()
  err m := note bad "err" [m] ()
  txt := Pw.W2
  intB := Pw.dig
  isA := isa
  normpath p := note bad "normpath" [p] (p.filter (· ≠ 46))
  dirname p := note bad "dirname" [p] ((p.reverse.dropWhile (· ≠ 47)).reverse.dropLast)
  zlib := note bad "zlib" [] ()
  exists_ p := note bad "exists" [p.getD []] (p ≠ some (cs "gone"))
  abspath p := note bad "abspath" [p] (cs "/w/" ++ p)
  openF p m := note bad "open" [p.getD [], m] 5
  truth f := note bad "truth" [[f]] (f ≠ 0)
  nameOf f := note bad "name" [[f]] (some (cs "fn"))
  modeOf f := note bad "mode" [[f]] none
  imp m := note bad "import" [cs m] ()
  gzip p m l f t := note bad "gzip" [p.getD [], m, nn l, f.toList] 5
  bz2 s m l := note bad "bz2" [m, nn l, match s with | .inl f => [f] | .inr _ => []] 5
  xz s m l := note bad "xz" [m, nn (l.getD 0), match s with | .inl f => [f] | .inr _ => []] 5
  zst s m l o d := note bad "zst" [m, nn (l.getD 0), match s with | .inl f => [f] | .inr _ => []] 5
  stream p m c f b l r t := note bad "stream" [p.getD [], m, c, f.toList, nn b, nn l] 5
  deprecated := note bad "deprecated" [] ()
def E1 : PyExc := .named "OSError" "x"
def KI : PyExc := .named "KeyboardInterrupt" "x"
/-- An archive in the mode, with no member read -/
def ar (mode : String) : TF Nat := { cls := cs "My", name := some (cs "/w/a"), mode := cs mode, rawMode := cs "rb", fileobj := 3, ext := false, stream := false, fmt := 2, dereference := false, ignoreZeros := false, encoding := L1, errors := strictT, pax := [], debug := 2, errorlevel := 1, copybufsize := none, closed := false, members := [], loaded := false, offset := 0, inodes := [], unames := [], gnames := [], first := some none, made := 0 }
def mk (id : Nat) (n : String) (type : Nat := 48) (link : String := "") : Mem := ⟨id, { tiInit (cs n) with type := [type], linkname := cs link, offset := 512 * id }⟩
/-- An archive that is loaded, with some names twice -/
def full : TF Nat := { ar "r" with members := [mk 0 "a", mk 1 "d" 53, mk 2 "a", mk 3 "b//", mk 4 "d/l" 50 "a"], loaded := true, first := some none, made := 5 }
abbrev X := AM Wd Nat
def st (t : TF Nat) (b : B := []) : TF Nat × Wd := (t, { data := b })

/-- `_check`: open or closed not looked at; the mode as a whole; the mode first; the class always TarFile -/
theorem check_wrong : (¬CheckSpec fun m => (do set_ fun s => { s with closed := false }; check m : X Unit)) ∧ (¬CheckSpec fun m => (do let s ← self_; if m = some s.mode ∨ m = none then check none else check (some (cs "??")) : X Unit)) ∧
    (¬CheckSpec fun m => (do let s ← self_; if m.any (fun m => !inText s.mode m) then raise (osErr (cs "bad operation for mode " ++ UnicodeObj.unicodeRepr s.mode)) else check none : X Unit)) ∧ ¬CheckSpec fun m => (do let s ← self_; if s.closed = true then raise (osErr (cs "TarFile is closed")) else check m : X Unit) :=
  ⟨ko check_spec, none, st { ar "r" with closed := true }, ko check_spec, some (cs "ra"), st (ar "r"), ko check_spec, some (cs "awx"), st { ar "r" with closed := true }, ko check_spec, none, st { ar "r" with closed := true }⟩
/-- `__enter__`: nothing looked at; only for reading; closed afterwards; None for the archive; another object -/
theorem enter_wrong : (¬EnterSpec fun me => (pure me : X Nat)) ∧ (¬EnterSpec fun me => (do check (some (cs "r")); return me : X Nat)) ∧ (¬EnterSpec fun me => (do check none; set_ fun s => { s with closed := true }; return me : X Nat)) ∧
    (¬EnterSpec fun _ => (do check none; return 0 : X Nat)) ∧ ¬EnterSpec fun me => (do check none; return me + 1 : X Nat) :=
  ⟨ko enter_spec, 7, st { ar "r" with closed := true }, ko enter_spec, 7, st (ar "w"), ko enter_spec, 7, st (ar "w"), ko enter_spec, 7, st (ar "w"), ko enter_spec, 7, st (ar "w")⟩
/-- `_dbg`: below the level only; always; the exception of print taken away -/
theorem dbg_wrong : (¬DbgSpec tw.toFileW fun a => dbg tw.toFileW (a.1 + 1) a.2) ∧ (¬DbgSpec tw.toFileW fun a => (low (tw.err a.2) : X Unit)) ∧ ¬DbgSpec (tw [("err", E1)]).toFileW fun a => (catch_ (fun _ => true) (dbg (tw [("err", E1)]).toFileW a.1 a.2) fun _ => pure () : X Unit) :=
  ⟨ko dbg_spec, (2, cs "m"), st (ar "r"), ko dbg_spec, (3, cs "m"), st (ar "r"), ko dbg_spec, (1, cs "m"), st (ar "r")⟩
abbrev bw := (tw [("write", E1)]).toFileW
/-- `close`: a file that was given is closed too; the end also in mode r; the record not filled; the file left open after an exception; closed only at the end; a second close closes the file again -/
theorem close_wrong : (¬CloseSpec tw.toFileW fun _ => (do close tw.toFileW; let s ← self_; if s.ext = true then low (tw.close s.fileobj) else pure () : X Unit)) ∧ (¬CloseSpec tw.toFileW fun _ => (do let m := (← self_).mode; set_ fun s => { s with mode := cs "w" }; close tw.toFileW; set_ fun s => { s with mode := m } : X Unit)) ∧
    (¬CloseSpec tw.toFileW fun _ => (do set_ fun s => { s with closed := true, offset := s.offset + 1024 }; low (tw.write 3 (zeros 1024)); closeOwn tw.toFileW : X Unit)) ∧ (¬CloseSpec bw fun _ => (do set_ fun s => { s with closed := true }; finishFile bw; closeOwn bw : X Unit)) ∧
    (¬CloseSpec bw fun _ => (do finallyX (finishFile bw) (closeOwn bw); set_ fun s => { s with closed := true } : X Unit)) ∧ ¬CloseSpec tw.toFileW fun _ => (do set_ fun s => { s with closed := false }; close tw.toFileW : X Unit) :=
  ⟨ko close_spec, (), st { ar "r" with ext := true }, ko close_spec, (), st (ar "r"), ko close_spec, (), st (ar "w"), ko close_spec, (), st (ar "w"), ko close_spec, (), st (ar "w"), ko close_spec, (), st { ar "r" with closed := true }⟩
abbrev bc := (tw [("close", E1)]).toFileW
/-- `__exit__`: always as close; the end left out also without an exception; closed set before the file is closed; a file that was given closed -/
theorem exit_wrong : (¬ExitSpec tw.toFileW fun _ => (close tw.toFileW : X Unit)) ∧ (¬ExitSpec tw.toFileW fun _ => (exit tw.toFileW false : X Unit)) ∧ (¬ExitSpec bc fun a => (do if a = true then close bc else do set_ fun s => { s with closed := true }; closeOwn bc : X Unit)) ∧ ¬ExitSpec tw.toFileW fun a => (do set_ fun s => { s with ext := false }; exit tw.toFileW a : X Unit) :=
  ⟨ko exit_spec, false, st (ar "w"), ko exit_spec, true, st (ar "w"), ko exit_spec, false, st (ar "w"), ko exit_spec, true, st { ar "w" with ext := true }⟩

/-! ### Reading -/

abbrev V := tw.toWalkW
/-- A header of the name, with no data -/
def hdr (n : String) : B := match tobuf Pw.W2 (tiInit (F := Nat) (cs n)) 0 L1 strictT with | .ok b => b | .error _ => []
def z512 : B := List.replicate 512 0
/-- The member that is kept in firstmember given again and again; the place of the file not looked at; an empty file as an archive without members; a header that is wrong at the start as the end; a member kept in a stream; the end not noted; also for mode w -/
theorem next_wrong : (¬NextSpec V fun n => (do let f := (← self_).first; let r ← next V n; set_ fun s => { s with first := f }; return r : X _)) ∧ (¬NextSpec V fun n => (do check (some (cs "ra")); if (← self_).first = some none then nextRead V n else next V n : X _)) ∧
    (¬NextSpec V fun n => catch_ (fun e => e.message == "empty file") (next V n) fun _ => (return none : X _)) ∧ (¬NextSpec V fun n => catch_ (fun e => e.message == "invalid header") (next V n) fun _ => (return none : X _)) ∧
    (¬NextSpec V fun n => (do let b := (← self_).stream; set_ fun s => { s with stream := false }; let r ← next V n; set_ fun s => { s with stream := b }; return r : X _)) ∧ (¬NextSpec V fun n => (do let r ← next V n; set_ fun s => { s with loaded := false }; return r : X _)) ∧ ¬NextSpec V fun n => (do let s ← self_; if s.mode = cs "w" then return none else next V n : X _) :=
  ⟨ko next_spec, 2, st { ar "r" with first := some (some (mk 0 "a")) }, ko next_spec, 2, st { ar "r" with offset := 1 } [1, 2], ko next_spec, 2, st (ar "r"), ko next_spec, 2, st (ar "r") (List.replicate 512 1), ko next_spec, 2, st { ar "r" with stream := true } (hdr "f"), ko next_spec, 2, st (ar "r") z512, ko next_spec, 2, st (ar "w")⟩
/-- `_load`: also for a stream; one member only; the end not noted -/
theorem load_wrong : (¬LoadSpec V fun n => (do let b := (← self_).stream; set_ fun s => { s with stream := false }; load V n; set_ fun s => { s with stream := b } : X _)) ∧ (¬LoadSpec V fun n => (do let _ ← next V n; set_ fun s => { s with loaded := true } : X _)) ∧ ¬LoadSpec V fun n => (do load V n; set_ fun s => { s with loaded := false } : X _) :=
  ⟨ko load_spec, 3, st { ar "r" with stream := true } z512, ko load_spec, 3, st (ar "r") (hdr "f" ++ z512), ko load_spec, 3, st (ar "r") z512⟩
/-- `getmembers`: read again though it is loaded; not read; a closed archive too -/
theorem members_wrong : (¬MembersSpec V fun n => (do check none; load V n; return (← self_).members : X _)) ∧ (¬MembersSpec V fun n => (do check none; return (← self_).members : X _)) ∧ ¬MembersSpec V fun n => (do if (← self_).loaded = true then return (← self_).members else getmembers V n : X _) :=
  ⟨ko members_spec, 3, st full, ko members_spec, 3, st (ar "r") (hdr "f" ++ z512), ko members_spec, 3, st { full with closed := true }⟩
/-- `getnames`: directories with '/'; each name once; the last first; not read -/
theorem names_wrong : (¬NamesSpec V fun n => (do return (← getmembers V n).map fun m => nameOut m.ti.type m.ti.name : X _)) ∧ (¬NamesSpec V fun n => (do return (← getnames V n).eraseDups : X _)) ∧ (¬NamesSpec V fun n => (do return (← getnames V n).reverse : X _)) ∧ ¬NamesSpec V fun n => (do check none; return (← self_).members.map (·.ti.name) : X _) :=
  ⟨ko names_spec, 3, st full, ko names_spec, 3, st full, ko names_spec, 3, st full, ko names_spec, 3, st (ar "r") (hdr "f" ++ z512)⟩
/-- `_getmember`: the first of the name; the member that is given among those; a member that is not there as none; only the wanted name through normpath; a member of the archive known by its offset only -/
theorem getOne_wrong : (¬GetOneSpec V fun a => (do let l ← getmembers V a.1; return l.find? (fun m => m.ti.name = a.2.1) : X _)) ∧ (¬GetOneSpec V fun a => (getOne V a.1 a.2.1 (if a.2.2.1 = some (mk 2 "a") then some (mk 3 "b//") else a.2.2.1) a.2.2.2 : X _)) ∧
    (¬GetOneSpec V fun a => catch_ (fun e => e.className == "ValueError") (getOne V a.1 a.2.1 a.2.2.1 a.2.2.2) fun _ => (return none : X _)) ∧ (¬GetOneSpec V fun a => (do if a.2.2.2 = true then (do let n ← low (tw.normpath a.2.1); getOne V a.1 n a.2.2.1 false) else getOne V a.1 a.2.1 a.2.2.1 false : X _)) ∧
    ¬GetOneSpec V fun a => (do let l ← getmembers V a.1; findGo V a.2.2.2 a.2.1 a.2.2.1 l.reverse a.2.2.1.isSome : X _) :=
  ⟨ko getOne_spec, (3, cs "a", none, false), st full, ko getOne_spec, (3, cs "a", some (mk 2 "a"), false), st full, ko getOne_spec, (3, cs "a", some (mk 9 "a"), false), st full, ko getOne_spec, (3, cs ".a", none, true), st full, ko getOne_spec, (3, cs "a", some (mk 2 "a"), false), st { full with members := full.members ++ [⟨7, (mk 2 "a").ti⟩] }⟩
/-- `getmember`: no second search; the name without one '/' only; without '/' at once; the KeyError with the shorter name; None for a name that is not there cannot be given, so the first member -/
theorem getmember_wrong : (¬GetmemberSpec V fun a => (do match ← getOne V a.1 a.2 none false with | some m => return m | none => raise (keyE (cs "filename " ++ UnicodeObj.unicodeRepr a.2 ++ cs " not found")) : X _)) ∧ (¬GetmemberSpec V fun a => (do match ← getOne V a.1 a.2 none false with | some m => return m | none => getmember V a.1 (dropSlash a.2) : X _)) ∧
    (¬GetmemberSpec V fun a => (getmember V a.1 (rstrip [47] a.2) : X _)) ∧ ¬GetmemberSpec V fun a => catch_ (fun e => e.className == "KeyError") (getmember V a.1 a.2) fun _ => (return mk 0 "a" : X _) :=
  ⟨ko getmember_spec, (3, cs "d//"), st full, ko getmember_spec, (3, cs "q//"), st full, ko getmember_spec, (3, cs "b//"), st full, ko getmember_spec, (3, cs "q"), st full⟩
/-- `_find_link_target`: a symbolic link as a hard one; a hard link in the whole archive; dirname forgotten; '/' before the name of a link at the top -/
theorem target_wrong : (¬TargetSpec V fun a => (linkTarget V a.1 ⟨a.2.id, { a.2.ti with type := [49] }⟩ : X _)) ∧ (¬TargetSpec V fun a => (do match ← getOne V a.1 a.2.ti.linkname none true with | some m => return m | none => raise (keyE (cs "linkname " ++ UnicodeObj.unicodeRepr a.2.ti.linkname ++ cs " not found")) : X _)) ∧
    (¬TargetSpec V fun a => (linkTarget V a.1 ⟨a.2.id, { a.2.ti with name := cs "l" }⟩ : X _)) ∧ ¬TargetSpec V fun a => (linkTarget V a.1 ⟨a.2.id, { a.2.ti with linkname := if a.2.ti.type = [50] then 47 :: a.2.ti.linkname else a.2.ti.linkname }⟩ : X _) :=
  ⟨ko target_spec, (3, mk 4 "d/l" 50 "a"), st full, ko target_spec, (3, mk 0 "a" 49 "a"), st full, ko target_spec, (3, mk 4 "d/l" 50 "a"), st full, ko target_spec, (3, mk 4 "l" 50 "a"), st full⟩
def one : TF Nat := { ar "r" with first := some (some (mk 0 "a")), members := [mk 0 "a"], offset := 512, made := 1 }
/-- `__iter__`: the first member twice; the first given but the list not looked at; the end not noted; a member that another method has read left out; an archive without firstmember read from the start -/
theorem iter_wrong : (¬IterSpec V fun a => (do let r ← iterStep V a.1 a.2; return (r.1, if r.2 = .walk 1 then .walk 0 else r.2) : X _)) ∧ (¬IterSpec V fun a => (do match a.2 with | .walk i => (do match ← next V a.1 with | some m => return (some (some m), .walk (i + 1)) | none => return (none, .done)) | i => iterStep V a.1 i : X _)) ∧
    (¬IterSpec V fun a => (do let r ← iterStep V a.1 a.2; set_ fun s => { s with loaded := false }; return r : X _)) ∧ (¬IterSpec V fun a => (do let r ← iterStep V a.1 a.2; let l := (← self_).members.length; return (r.1, match r.2 with | .walk i => .walk (max i l) | i => i) : X _)) ∧
    ¬IterSpec V fun a => (do if (← self_).first = none ∧ a.2 = .start then stepWalk V a.1 0 else iterStep V a.1 a.2 : X _) :=
  ⟨ko iter_spec, (3, .start), st one, ko iter_spec, (3, .walk 0), st full, ko iter_spec, (3, .walk 5), st { full with loaded := false } z512, ko iter_spec, (3, .start), st { one with members := full.members }, ko iter_spec, (3, .start), st { full with loaded := false, first := none }⟩
end PyLean.TextLibs.Taf.Rw
