import PyLean.TextLibs.Mb.FileSpec
import PyLean.TextLibs.Tar.ReadWrong

/-! Wrong functions for the proxies and the functions for files: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Mb.W

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Taf.Rw (Wd note nn E1 KI)
open PyLean.TextLibs.Sh (Only Ret Err)

def lineOf : B → B | [] => [] | c :: r => if c = 10 then [10] else c :: lineOf r
/-- A file with its bytes and its place; the steps are noted, and those of the list raise. -/
def pw (bad : List (String × PyExc) := []) (has : Bool := true) : PxW Wd Nat Nat where
  tell f u := match note bad "tell" [[f]] () u with | (.ok _, u) => (.ok u.pos, u) | (.error e, u) => (.error e, u)
  seek f o w u := match note bad "seek" [[f], nn (o.getD 0), nn (w.getD 0)] () u with
    | (.ok _, u) => (.ok (), { u with pos := ((match w with | some 1 => (u.pos : Int) | some 2 => u.data.length | _ => 0) + o.getD 0).toNat })
    | (.error e, u) => (.error e, u)
  look k f := note bad "look" [[f], [match k with | .read => 0 | .read1 => 1 | .readline => 2]] ()
  read k f n u := match note bad "read" [[f], [match k with | .read => 0 | .read1 => 1 | .readline => 2], nn n] () u with
    | (.ok _, u) => let x := u.data.drop u.pos; let x := if k = .readline then lineOf x else x; let r := if n < 0 then x else x.take n.toNat; (.ok r, { u with pos := u.pos + r.length })
    | (.error e, u) => (.error e, u)
  has n f := note bad "has" [[f], cs n] has
  close f := note bad "close" [[f]] ()
  ask n f := note bad "ask" [[f], cs n] n.length
def d0 : Wd := { data := [97, 10, 98, 99, 10, 100], pos := 5 }
/-- The bytes 2 to 5 of the file, "bc\n", at the place 2 + k -/
def pf (k : Int := 0) : Px Nat × Wd := (⟨cs "_PartialFile", true, some 3, some (2 + k), some 2, some 5⟩, d0)
def px (k : Int := 0) : Px Nat × Wd := (⟨cs "_ProxyFile", false, some 3, some k, none, none⟩, d0)
def gone : Px Nat × Wd := (⟨cs "_ProxyFile", false, none, some 0, none, none⟩, d0)

/-- The position 0 for None; an object of the other class; the position of the file whatever is given -/
theorem proxyInit_wrong : (¬ProxyInitSpec fun W a => proxyInit W a.1 a.2.1 (some (a.2.2.getD 0))) ∧
    (¬ProxyInitSpec fun W a => (do let p ← proxyInit W a.1 a.2.1 a.2.2; return { p with part := true })) ∧
    ¬ProxyInitSpec fun W a => proxyInit W a.1 a.2.1 none :=
  ⟨fun H => (ko (proxyInit_spec _ _ _ (pw)), (cs "P", 3, none), d0) (H _ _ _ (pw)), fun H => (ko (proxyInit_spec _ _ _ (pw)), (cs "P", 3, some 1), d0) (H _ _ _ (pw)), fun H => (ko (proxyInit_spec _ _ _ (pw)), (cs "P", 3, some 1), d0) (H _ _ _ (pw))⟩
/-- Without the limits; the position at the stop; the limits exchanged -/
theorem partialInit_wrong : (¬PartialInitSpec fun W a => (do let p ← proxyInit W a.1 a.2.1 a.2.2.1; return { p with part := true })) ∧
    (¬PartialInitSpec fun W a => (do let p ← partialInit W a.1 a.2.1 a.2.2.1 a.2.2.2; return { p with pos := a.2.2.2 })) ∧
    ¬PartialInitSpec fun W a => (do let p ← partialInit W a.1 a.2.1 a.2.2.1 a.2.2.2; return { p with start := p.stop, stop := p.start }) :=
  ⟨fun H => (ko (partialInit_spec _ _ _ (pw)), (cs "P", 3, some 1, some 4), d0) (H _ _ _ (pw)), fun H => (ko (partialInit_spec _ _ _ (pw)), (cs "P", 3, some 1, some 4), d0) (H _ _ _ (pw)), fun H => (ko (partialInit_spec _ _ _ (pw)), (cs "P", 3, some 1, some 4), d0) (H _ _ _ (pw))⟩
/-- `read` for each of the three; no stop; the size is not cut; a negative size is 0; from where the file is; the position stays -/
theorem read_wrong : (¬ReadSpec fun W a => readBy W .read a.2) ∧
    (¬ReadSpec fun W a => (do let f ← fileOf; low (W.look a.1 f); proxyRead W a.2 fun _ => W.read a.1 f)) ∧
    (¬ReadSpec fun W a => (do let f ← fileOf; low (W.look a.1 f); if (← self_).part = true ∧ a.2 = some 9 then proxyRead W a.2 fun _ => W.read a.1 f else readBy W a.1 a.2)) ∧
    (¬ReadSpec fun W a => readBy W a.1 (a.2.map fun n => if n < 0 then 0 else n)) ∧
    (¬ReadSpec fun W a => (do let f ← fileOf; let p ← low (W.tell f); set_ fun s => { s with pos := some p }; readBy W a.1 a.2)) ∧
    ¬ReadSpec fun W a => (do let p := (← self_).pos; let b ← readBy W a.1 a.2; set_ fun s => { s with pos := p }; return b) :=
  ⟨fun H => (ko (read_spec _ _ _ (pw)), (.readline, none), px 0) (H _ _ _ (pw)), fun H => (ko (read_spec _ _ _ (pw)), (.read, none), pf 0) (H _ _ _ (pw)), fun H => (ko (read_spec _ _ _ (pw)), (.read, some 9), pf 0) (H _ _ _ (pw)),
   fun H => (ko (read_spec _ _ _ (pw)), (.read1, some (-1)), px 0) (H _ _ _ (pw)), fun H => (ko (read_spec _ _ _ (pw)), (.read, none), px 0) (H _ _ _ (pw)), fun H => (ko (read_spec _ _ _ (pw)), (.read, none), px 0) (H _ _ _ (pw))⟩
/-- An empty line is an item; what `read` gives; the end after a line that is only its end -/
theorem line_wrong : (¬LineSpec fun W _ => (do return some (← readBy W .readline none))) ∧
    (¬LineSpec fun W _ => (do let l ← readBy W .read none; return if l = [] then none else some l)) ∧
    ¬LineSpec fun W _ => (do let l ← readBy W .readline none; return if l = [] ∨ l = [10] then none else some l) :=
  ⟨fun H => (ko (line_spec _ _ _ (pw)), (), px 6) (H _ _ _ (pw)), fun H => (ko (line_spec _ _ _ (pw)), (), px 0) (H _ _ _ (pw)), fun H => (ko (line_spec _ _ _ (pw)), (), px 1) (H _ _ _ (pw))⟩
/-- No hint; one line only; a hint of 0 is no hint, as in `io` -/
theorem lines_wrong : (¬LinesSpec fun W a => readlines W a.1 none []) ∧
    (¬LinesSpec fun W a => readlines W a.1 (some 0) []) ∧
    ¬LinesSpec fun W a => readlines W a.1 (if a.2 = some 0 then none else a.2) [] :=
  ⟨fun H => (ko (lines_spec _ _ _ (pw)), (9, some 1), px 0) (H _ _ _ (pw)), fun H => (ko (lines_spec _ _ _ (pw)), (9, none), px 0) (H _ _ _ (pw)), fun H => (ko (lines_spec _ _ _ (pw)), (9, some 0), px 0) (H _ _ _ (pw))⟩
/-- From the start of the file; where it stands from the stop; 0 for a `_ProxyFile` -/
theorem tell_wrong : (¬TellSpec fun _ _ => (do return (← self_).pos)) ∧
    (¬TellSpec fun _ _ => (do let s ← self_; if s.part = true then return some (← lift (subI s.stop s.pos)) else return s.pos)) ∧
    ¬TellSpec fun _ _ => (do if (← self_).part = true then tell else return some 0) :=
  ⟨fun H => (ko (tell_spec _ _ _ (pw)), (), pf 1) (H _ _ _ (pw)), fun H => (ko (tell_spec _ _ _ (pw)), (), pf 0) (H _ _ _ (pw)), fun H => (ko (tell_spec _ _ _ (pw)), (), px 1) (H _ _ _ (pw))⟩
/-- That of `_ProxyFile` for both; 2 for the end of the file; 1 from where the file is; `_pos` stays after an exception -/
theorem seek_wrong : (¬SeekSpec fun W a => proxySeek W a.1 a.2) ∧
    (¬SeekSpec fun W a => if a.2 = 2 then proxySeek W a.1 2 else seek W a.1 a.2) ∧
    (¬SeekSpec fun W a => (do if a.2 = 1 then low (W.seek (← fileOf) (some 0) none); seek W a.1 a.2)) ∧
    ¬SeekSpec fun W a => (do let p := (← self_).pos; tryX (seek W a.1 a.2) fun e => some (do set_ fun s => { s with pos := p }; raise e)) :=
  ⟨fun H => (ko (seek_spec _ _ _ (pw)), (0, 0), pf 1) (H _ _ _ (pw)), fun H => (ko (seek_spec _ _ _ (pw)), (0, 2), pf 1) (H _ _ _ (pw)), fun H => (ko (seek_spec _ _ _ (pw)), (1, 1), px 1) (H _ _ _ (pw)),
   fun H => (ko (seek_spec _ _ _ (pw [("seek", E1)])), (0, 0), pf 1) (H _ _ _ (pw [("seek", E1)]))⟩
/-- The file of the mailbox is closed with a part of it; the file is never closed; it is kept after an exception -/
theorem close_wrong : (¬CloseSpec fun W _ => (do set_ fun s => { s with part := false }; close W; set_ fun s => { s with part := s.start ≠ none })) ∧
    (¬CloseSpec fun _ _ => drop) ∧
    ¬CloseSpec fun W _ => (do let s ← self_; match s.file with | none => return () | some f => do if s.part = false then (do if (← low (W.has "close" f)) = true then low (W.close f)); drop) :=
  ⟨fun H => (ko (close_spec _ _ _ (pw)), (), pf 0) (H _ _ _ (pw)), fun H => (ko (close_spec _ _ _ (pw)), (), px 0) (H _ _ _ (pw)), fun H => (ko (close_spec _ _ _ (pw [("close", E1)])), (), px 0) (H _ _ _ (pw [("close", E1)]))⟩
theorem pass_no {g : ∀ {U F O : Type}, PxW U F O → String → PM U F O} (n : String) (hn : n ∈ ["readable", "writable", "seekable", "flush"]) (s : Px Nat × Wd) (hne : g (pw) n s ≠ passOn (pw) n s) : ¬PassSpec g :=
  fun H => hne (((H _ _ _ (pw) n hn s _).1 ((pass_spec _ _ _ (pw) n hn s _).2 rfl)).symm)
/-- Each asks for another one, or is asked twice, so all four rows have these -/
theorem pass_wrong : (¬PassSpec fun W n => passOn W (if n = "readable" then "writable" else "readable")) ∧ (¬PassSpec fun W n => (do let _ ← passOn W n; passOn W n)) ∧
    (¬PassSpec fun W n => passOn W (if n = "writable" then "seekable" else n)) ∧ (¬PassSpec fun W n => passOn W (if n = "seekable" then "writable" else n)) ∧ ¬PassSpec fun W n => passOn W (if n = "flush" then "readable" else n) :=
  ⟨pass_no "readable" (by decide) (px 0) (by decide +kernel), pass_no "flush" (by decide) (px 0) (by decide +kernel), pass_no "writable" (by decide) (px 0) (by decide +kernel), pass_no "seekable" (by decide) (px 0) (by decide +kernel), pass_no "flush" (by decide) (px 0) (by decide +kernel)⟩
theorem closed_no {g : ∀ {U F O : Type}, PxW U F O → PM U F (Bool ⊕ O)} (b : Bool) (s : Px Nat × Wd) (hne : g (pw [] b) s ≠ closed (pw [] b) s) : ¬ClosedSpec g :=
  fun H => hne (((H _ _ _ (pw [] b) s _).1 ((closed_spec _ _ _ (pw [] b) s _).2 rfl)).symm)
/-- False without the file; True for a file without the attribute; whether the file was dropped only -/
theorem closed_wrong : (¬ClosedSpec fun W => (do match (← self_).file with | none => return .inl false | some _ => closed W)) ∧
    (¬ClosedSpec fun W => (do match ← closed W with | .inl _ => return .inl true | x => return x)) ∧
    ¬ClosedSpec fun W => (do return .inl ((← self_).file = none)) :=
  ⟨closed_no true gone (by decide +kernel), closed_no false (px 0) (by decide +kernel), closed_no true (px 0) (by decide +kernel)⟩
theorem exit_no {g : ∀ {U F O A : Type}, PxW U F O → A → PM U F Unit} (s : Px Nat × Wd) (hne : g (pw) () s ≠ exit (pw) () s) : ¬WithSpec enter g :=
  fun H => hne (((H.2 _ _ _ _ (pw) () s _).1 ((with_spec.2 _ _ _ _ (pw) () s _).2 rfl)).symm)
/-- `__enter__` that gives a proxy without the file; `__exit__` that does nothing, that only drops the file, and that asks first whether the file is closed -/
theorem with_wrong : (¬WithSpec (fun s => { s with file := none }) exit) ∧ (¬WithSpec enter fun _ _ => (pure () : PM _ _ Unit)) ∧ (¬WithSpec enter fun _ _ => drop) ∧ ¬WithSpec enter fun W _ => (do let _ ← closed W; close W) :=
  ⟨fun H => absurd (H.1 Nat (px 0).1) (by decide), exit_no (px 0) (by decide +kernel), exit_no (px 0) (by decide +kernel), exit_no (px 0) (by decide +kernel)⟩

/-! ### The functions -/

def isaW (c : String) (e : PyExc) : Bool := if c = "OSError" then ["OSError", "FileExistsError", "PermissionError"].contains e.className else e.className == c
def errW (n : String) (e : PyExc) : Bool := e.message == n
/-- The file 1 is the mailbox, 2 the temporary one; every lock file is there -/
def lw (bad : List (String × PyExc) := []) (fcntl : Bool := true) (there : Bool := true) : LkW Wd Nat where
  fcntl := fcntl
  hasFsync := fcntl
  isA := isaW
  errno := errW
  nameOf f := [109, f]
  lockf f b := note bad (if b then "lock" else "unlock") [[f]] ()
  openF p m := note bad "open" [p, m] 2
  time := note bad "time" [] 7
  host := note bad "host" [] [104]
  pid := note bad "pid" [] 8
  link a b := note bad "link" [a, b] ()
  rename a b := note bad "rename" [a, b] ()
  unlink a := note bad "unlink" [a] ()
  remove a := note bad "remove" [a] ()
  exists_ a := note bad "exists" [a] there
  flush f := note bad "flush" [[f]] ()
  fileno f := note bad "fileno" [[f]] 9
  fsync n := note bad "fsync" [nn n] ()
  close f := note bad "close" [[f]] ()
def u0 : Wd := {}
/-- An existing file is emptied; no reading; the name is changed -/
theorem careful_wrong : (¬CarefulSpec fun W p => W.openF p (cs "wb+")) ∧ (¬CarefulSpec fun W p => W.openF p (cs "xb")) ∧ ¬CarefulSpec fun W p => W.openF (p ++ [46]) (cs "xb+") :=
  ⟨fun H => absurd (congrFun (H _ _ (lw) [97]) u0) (by decide +kernel), fun H => absurd (congrFun (H _ _ (lw) [97]) u0) (by decide +kernel), fun H => absurd (congrFun (H _ _ (lw) [97]) u0) (by decide +kernel)⟩
/-- Without the pid; the host asked for first; an existing file is taken -/
theorem temporary_wrong : (¬TemporarySpec fun W p => (do let t ← W.time; let h ← W.host; createCarefully W (p ++ [46] ++ Zf.dec t ++ [46] ++ h))) ∧
    (¬TemporarySpec fun W p => (do let h ← W.host; let t ← W.time; let i ← W.pid; createCarefully W (p ++ [46] ++ Zf.dec t ++ [46] ++ h ++ [46] ++ Zf.dec i))) ∧
    ¬TemporarySpec fun W p => (do let t ← W.time; let h ← W.host; let i ← W.pid; W.openF (p ++ [46] ++ Zf.dec t ++ [46] ++ h ++ [46] ++ Zf.dec i) (cs "wb+")) :=
  ⟨fun H => (ko (temporary_spec _ _ (lw)), [97], u0) (H _ _ (lw)), fun H => (ko (temporary_spec _ _ (lw)), [97], u0) (H _ _ (lw)), fun H => (ko (temporary_spec _ _ (lw)), [97], u0) (H _ _ (lw))⟩
/-- Without `flush`; without `fsync`; `fsync` first; `fsync` where `os` has none -/
theorem flush_wrong : (¬FlushSpec fun W f => (do if W.hasFsync = true then W.fsync (← W.fileno f))) ∧ (¬FlushSpec fun W f => W.flush f) ∧
    (¬FlushSpec fun W f => (do if W.hasFsync = true then W.fsync (← W.fileno f); W.flush f)) ∧ ¬FlushSpec fun W f => (do W.flush f; W.fsync (← W.fileno f)) :=
  ⟨fun H => (ko (flush_spec _ _ (lw)), 1, u0) (H _ _ (lw)), fun H => (ko (flush_spec _ _ (lw)), 1, u0) (H _ _ (lw)), fun H => (ko (flush_spec _ _ (lw)), 1, u0) (H _ _ (lw)), fun H => (ko (flush_spec _ _ (lw [] false)), 1, u0) (H _ _ (lw [] false))⟩
/-- Without `close`; without the bytes on the disk; closed also after an exception of `flush` -/
theorem sclose_wrong : (¬ScloseSpec syncFlush) ∧ (¬ScloseSpec fun W f => (do W.flush f; W.close f)) ∧ ¬ScloseSpec fun W f => finallyX (syncFlush W f) (W.close f) :=
  ⟨fun H => (ko (sclose_spec _ _ (lw)), 1, u0) (H _ _ (lw)), fun H => (ko (sclose_spec _ _ (lw)), 1, u0) (H _ _ (lw)), fun H => (ko (sclose_spec _ _ (lw [("flush", E1)])), 1, u0) (H _ _ (lw [("flush", E1)]))⟩
/-- The lock file stays; it is removed without a look; the lock of `fcntl` stays -/
theorem unlock_wrong : (¬UnlockSpec fun W f => (do if W.fcntl = true then W.lockf f false)) ∧
    (¬UnlockSpec fun W f => (do if W.fcntl = true then W.lockf f false; W.remove (lockName W f))) ∧
    ¬UnlockSpec fun W f => (do if (← W.exists_ (lockName W f)) = true then W.remove (lockName W f)) :=
  ⟨fun H => (ko (unlock_spec _ _ (lw)), 1, u0) (H _ _ (lw)), fun H => (ko (unlock_spec _ _ (lw [] true false)), 1, u0) (H _ _ (lw [] true false)), fun H => (ko (unlock_spec _ _ (lw)), 1, u0) (H _ _ (lw))⟩
def FE : PyExc := .named "FileExistsError" "x"
def PE : PyExc := .named "PermissionError" "x"
/-- No lock file; one also without `dotlock`; no clash of its own for a busy file; after a clash the lock of `fcntl` stays; no renaming where a link is not permitted; an exception where the directory cannot be written -/
theorem lock_wrong : (¬LockSpec fun W a => lockFile W a.1 false) ∧ (¬LockSpec fun W a => lockFile W a.1 true) ∧
    (¬LockSpec fun W a => lockFile { W with errno := fun n e => W.errno n e && n != "EAGAIN" } a.1 a.2) ∧
    (¬LockSpec fun W a => (do if W.fcntl = true then lockF W a.1; if a.2 = true then (do match ← preLock W a.1 with | none => return () | some p => fun u => let r := dotLock W a.1 p (false, u); (r.1, r.2.2)))) ∧
    (¬LockSpec fun W a => lockFile { W with isA := fun c e => c != "PermissionError" && W.isA c e } a.1 a.2) ∧
    ¬LockSpec fun W a => lockFile { W with errno := fun n e => W.errno n e && n != "EROFS" } a.1 a.2 :=
  ⟨fun H => (ko (lock_spec _ _ (lw)), (1, true), u0) (H _ _ (lw)), fun H => (ko (lock_spec _ _ (lw)), (1, false), u0) (H _ _ (lw)),
   fun H => (ko (lock_spec _ _ (lw [("lock", .named "OSError" "EAGAIN")])), (1, true), u0) (H _ _ (lw [("lock", .named "OSError" "EAGAIN")])),
   fun H => (ko (lock_spec _ _ (lw [("link", FE)])), (1, true), u0) (H _ _ (lw [("link", FE)])), fun H => (ko (lock_spec _ _ (lw [("link", PE)])), (1, true), u0) (H _ _ (lw [("link", PE)])),
   fun H => (ko (lock_spec _ _ (lw [("open", .named "OSError" "EROFS")])), (1, true), u0) (H _ _ (lw [("open", .named "OSError" "EROFS")]))⟩
end PyLean.TextLibs.Mb.W
