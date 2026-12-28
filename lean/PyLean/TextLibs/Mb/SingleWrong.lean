import PyLean.TextLibs.Mb.SingleSpec
import PyLean.TextLibs.Mb.BoxWrong
import PyLean.TextLibs.Mb.FileWrong

/-! Wrong functions for `_singlefileMailbox`: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Mb.SF

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Taf.Rw (Wd note nn E1 KI)
open PyLean.TextLibs.Sh (Only Ret Err)
open PyLean.TextLibs.Mb.BW (bw)

/-- Every file has these bytes and one place, which a read and a write move on; the steps are noted, and those of the list raise. A new file is number 5. -/
def fw (bad : List (String × PyExc) := []) (ls : B := [10]) (lines : List B := []) (has : List T := []) : SfW Wd Nat where
  fcntl := true
  hasFsync := true
  isA c e := e.className == c
  errno n e := match e with | .named _ m => m == n | _ => false
  nameOf f := cs "f" ++ [48 + f]
  lockf f b := note bad "lockf" [[f], [if b = true then 1 else 0]] ()
  openF p m := note (bad.filter fun x => x.1 ≠ "open" ∨ m = cs "rb+") "open" [p, m] 5
  time := note bad "time" [] 7
  host := note bad "host" [] (cs "h")
  pid := note bad "pid" [] 9
  link a b := note bad "link" [a, b] ()
  rename a b := note bad "rename" [a, b] ()
  unlink a := note bad "unlink" [a] ()
  remove a := note bad "remove" [a] ()
  exists_ a := note bad "exists" [a] true
  flush f := note bad "flush" [[f]] ()
  fileno f := note bad "fileno" [[f]] 3
  fsync n := note bad "fsync" [nn n] ()
  close f := note bad "close" [[f]] ()
  box := bw bad lines ls true has
  seek f o w u := match note bad "seek" [[f], nn o, nn (w.getD 0)] () u with | (.ok _, u) => (.ok (), { u with pos := (match w with | some 2 => (u.data.length : Int) + o | _ => o).toNat }) | (.error e, u) => (.error e, u)
  tell f u := match note bad "tell" [[f]] () u with | (.ok _, u) => (.ok u.pos, u) | (.error e, u) => (.error e, u)
  read f n u := match note bad "read" [[f], nn n] () u with | (.ok _, u) => let r := if n < 0 then u.data.drop u.pos else (u.data.drop u.pos).take n.toNat; (.ok r, { u with pos := u.pos + r.length }) | (.error e, u) => (.error e, u)
  readline f u := match note bad "readline" [[f]] () u with | (.ok _, u) => let r := Mb.W.lineOf (u.data.drop u.pos); (.ok r, { u with pos := u.pos + r.length }) | (.error e, u) => (.error e, u)
  write f b u := match note bad "write" [[f], b] () u with | (.ok _, u) => (.ok (), { u with pos := u.pos + b.length }) | (.error e, u) => (.error e, u)
  truncate f n := note bad "truncate" [[f], nn n] ()
  stat p := note bad "stat" [p] (384, 5, 6)
  chmod p m := note bad "chmod" [p, nn m] ()
  chown p u g := note bad "chown" [p, nn u, nn g] ()
  gmtime := note bad "gmtime" [] 4
  asctime t := note bad "asctime" [[t]] (cs "now")
  asStr n b := note bad "asstr" [[n], [if b = true then 1 else 0]] (cs "s")
  visible n := note bad "visible" [[n]] (n + 20)
  tellIn n := note bad "tellin" [[n]] 2
  seekIn n p := note bad "seekin" [[n], nn p] ()
  encodeObj ty i := raise (.named "AttributeError" "encode")
  order l := l
  linesep := ls
/-- Hooks that are noted; the table that is made has one message. -/
def hk (bad : List (String × PyExc) := []) : Hooks Wd Nat where
  gen := do low (note bad "gen" [] ()); set_ fun s => { s with toc := some [(.n 0, (1, 3))], next := 1 }
  install m := low (note bad "install" [] (4, 6))
  pre f := low (note bad "pre" [[f]] ())
  preMsg f := low (note bad "premsg" [[f]] ())
  postMsg f := low (note bad "postmsg" [[f]] ())
/-- A mailbox in the file 1 with the messages 2, 0 and 1, of which nothing is pending; and one without a table -/
def m3 : Sf Nat := { path := cs "p", factory := none, file := 1, toc := some [(.n 2, (4, 6)), (.n 0, (0, 2)), (.n 1, (2, 4))], next := 3, pending := false, sync := false, locked := false, length := some 6 }
def d6 : Wd := { data := [97, 10, 98, 10, 99, 10] }
def s3 : Sf Nat × Wd := (m3, d6)
def sn : Sf Nat × Wd := ({ m3 with toc := none, next := 0 }, d6)
/-- With something pending, and locked -/
def sp : Sf Nat × Wd := ({ m3 with pending := true, locked := true }, d6)
def KE : PyExc := .named "KeyError" "k"
def VE : PyExc := .valueError "v"
/-- `__init__`: a file is made also without `create`; a file that cannot be written is an error; the factory is lost; always wb+; every exception as ENOENT -/
theorem sfInit_wrong : (¬SfSpec { init := fun W a => sfInit W a.1 a.2.1 true }) ∧
    (¬SfSpec { init := fun W a => sfInit { W with errno := fun n e => n = "ENOENT" && W.errno n e } a.1 a.2.1 a.2.2 }) ∧
    (¬SfSpec { init := fun W a => sfInit W a.1 none a.2.2 }) ∧
    (¬SfSpec { init := fun W a => sfInit { W with openF := fun p m => W.openF p (cs "wb+") } a.1 a.2.1 a.2.2 }) ∧
    ¬SfSpec { init := fun W a => sfInit { W with isA := fun _ _ => true, errno := fun n _ => n = "ENOENT" } a.1 a.2.1 a.2.2 } :=
  ⟨fun H => (ko (sf_spec.init _ _ (fw [("open", .named "OSError" "ENOENT")])), (cs "x", none, false), d6) (H.init _ _ (fw [("open", .named "OSError" "ENOENT")])),
   fun H => (ko (sf_spec.init _ _ (fw [("open", .named "OSError" "EROFS")])), (cs "x", none, true), d6) (H.init _ _ (fw [("open", .named "OSError" "EROFS")])),
   fun H => (ko (sf_spec.init _ _ (fw [])), (cs "x", some 3, true), d6) (H.init _ _ (fw [])),
   fun H => (ko (sf_spec.init _ _ (fw [])), (cs "x", none, true), d6) (H.init _ _ (fw [])),
   fun H => (ko (sf_spec.init _ _ (fw [("open", E1)])), (cs "x", none, true), d6) (H.init _ _ (fw [("open", E1)]))⟩
/-- `_lookup`: the table made anew each time; None looked up like a key; every exception of the hash a KeyError; a missing key gives None; the table not made -/
theorem lookup_wrong : (¬SfSpec { lookup := fun W a => (do a.1; Mb.lookup W a.1 a.2) }) ∧
    (¬SfSpec { lookup := fun W a => if a.2 = .none_ then Mb.lookup W a.1 (.o (cs "None")) else Mb.lookup W a.1 a.2 }) ∧
    (¬SfSpec { lookup := fun W a => Mb.lookup { W with isA := fun _ _ => true } a.1 a.2 }) ∧
    (¬SfSpec { lookup := fun W a => catch_ (W.isA "KeyError") (Mb.lookup W a.1 a.2) fun _ => return none }) ∧
    ¬SfSpec { lookup := fun W a => Mb.lookup W (return ()) a.2 } :=
  ⟨fun H => (ko (sf_spec.lookup _ _ (fw [])), ((hk).gen, .n 0), s3) (H.lookup _ _ (fw [])),
   fun H => (ko (sf_spec.lookup _ _ (fw [])), ((hk).gen, .none_), s3) (H.lookup _ _ (fw [])),
   fun H => (ko (sf_spec.lookup _ _ (fw [])), ((hk).gen, .bad VE (cs "t")), s3) (H.lookup _ _ (fw [])),
   fun H => (ko (sf_spec.lookup _ _ (fw [])), ((hk).gen, .n 9), s3) (H.lookup _ _ (fw [])),
   fun H => (ko (sf_spec.lookup _ _ (fw [])), ((hk).gen, .n 0), sn) (H.lookup _ _ (fw []))⟩
/-- `_append_message`: the file not cut after an exception; cut only after an OSError; `_pre_mailbox_hook` also if something is pending; `_file_length` as it was; no `_post_message_hook` -/
theorem append_wrong : (¬SfSpec { append := fun W a => appendMsg { W with truncate := fun _ _ => return () } a.1 a.2 }) ∧
    (¬SfSpec { append := fun W a => (do let f := (← self_).file; low (W.seek f 0 (some 2)); let b ← low (W.tell f); a.1.preMsg f; let r ← catch_ (W.isA "OSError") (a.1.install a.2) (fun e => do low (W.truncate f b); raise e); a.1.postMsg f; low (W.flush f); let p ← low (W.tell f); set_ fun s => { s with length := some p }; return r) }) ∧
    (¬SfSpec { append := fun W a => (do let p := (← self_).pending; set_ fun s => { s with pending := false }; let r ← appendMsg W a.1 a.2; set_ fun s => { s with pending := p }; return r) }) ∧
    (¬SfSpec { append := fun W a => (do let l := (← self_).length; let r ← appendMsg W a.1 a.2; set_ fun s => { s with length := l }; return r) }) ∧
    ¬SfSpec { append := fun W a => appendMsg W { a.1 with postMsg := noHook } a.2 } :=
  ⟨fun H => (ko (sf_spec.append _ _ (fw [])), (hk [("install", KI)], .bytes []), s3) (H.append _ _ (fw [])),
   fun H => (ko (sf_spec.append _ _ (fw [])), (hk [("install", KI)], .bytes []), s3) (H.append _ _ (fw [])),
   fun H => (ko (sf_spec.append _ _ (fw [])), (hk, .bytes []), ({ m3 with toc := some [], pending := true }, d6)) (H.append _ _ (fw [])),
   fun H => (ko (sf_spec.append _ _ (fw [])), (hk, .bytes []), ({ m3 with length := none }, d6)) (H.append _ _ (fw [])),
   fun H => (ko (sf_spec.append _ _ (fw [])), (hk, .bytes []), s3) (H.append _ _ (fw []))⟩
/-- `add`: the next key is given; a rewrite is pending; the key is used again; the table is not made first -/
theorem sfAdd_wrong : (¬SfSpec { add := fun W a => (do return (← sfAdd W a.1 a.2) + 1) }) ∧
    (¬SfSpec { add := fun W a => (do let k ← sfAdd W a.1 a.2; set_ fun s => { s with pending := true }; return k) }) ∧
    (¬SfSpec { add := fun W a => (do let k ← sfAdd W a.1 a.2; set_ fun s => { s with next := k }; return k) }) ∧
    ¬SfSpec { add := fun W a => (do (if (← self_).toc = none then set_ fun s => { s with toc := some [] } else return ()); sfAdd W a.1 a.2) } :=
  ⟨fun H => (ko (sf_spec.add _ _ (fw [])), (hk, .bytes []), s3) (H.add _ _ (fw [])),
   fun H => (ko (sf_spec.add _ _ (fw [])), (hk, .bytes []), s3) (H.add _ _ (fw [])),
   fun H => (ko (sf_spec.add _ _ (fw [])), (hk, .bytes []), s3) (H.add _ _ (fw [])),
   fun H => (ko (sf_spec.add _ _ (fw [])), (hk, .bytes []), sn) (H.add _ _ (fw []))⟩
/-- `remove`: a missing key is nothing; nothing is pending then; None is nothing; the last message goes -/
theorem sfRemove_wrong : (¬SfSpec { remove := fun W a => catch_ (W.isA "KeyError") (sfRemove W a.1 a.2) fun _ => return () }) ∧
    (¬SfSpec { remove := fun W a => (do sfRemove W a.1 a.2; set_ fun s => { s with pending := false }) }) ∧
    (¬SfSpec { remove := fun W a => if a.2 = .none_ then return () else sfRemove W a.1 a.2 }) ∧
    ¬SfSpec { remove := fun W a => (do let _ ← Mb.lookup W a.1 a.2; set_ fun s => { s with toc := s.toc.map (·.dropLast), pending := true }) } :=
  ⟨fun H => (ko (sf_spec.remove _ _ (fw [])), ((hk).gen, .n 9), s3) (H.remove _ _ (fw [])),
   fun H => (ko (sf_spec.remove _ _ (fw [])), ((hk).gen, .n 0), s3) (H.remove _ _ (fw [])),
   fun H => (ko (sf_spec.remove _ _ (fw [])), ((hk).gen, .none_), s3) (H.remove _ _ (fw [])),
   fun H => (ko (sf_spec.remove _ _ (fw [])), ((hk).gen, .n 0), s3) (H.remove _ _ (fw []))⟩
/-- `[]=`: the message goes to the end of the table; only a sync is pending; a new key is stored; None is a KeyError -/
theorem sfSet_wrong : (¬SfSpec { set := fun W a => (do sfSet W a.1 a.2.1 a.2.2; set_ fun s => { s with toc := s.toc.map fun l => delK l a.2.1 ++ l.filter (·.1 = a.2.1) }) }) ∧
    (¬SfSpec { set := fun W a => (do sfSet W a.1 a.2.1 a.2.2; set_ fun s => { s with pending := false, sync := true }) }) ∧
    (¬SfSpec { set := fun W a => (do let e ← appendMsg W a.1 a.2.2; set_ fun s => { s with toc := s.toc.map fun l => putK l a.2.1 e, pending := true }) }) ∧
    ¬SfSpec { set := fun W a => if a.2.1 = .none_ then raise (.named "KeyError" "None") else sfSet W a.1 a.2.1 a.2.2 } :=
  ⟨fun H => (ko (sf_spec.set _ _ (fw [])), (hk, .n 0, .bytes []), s3) (H.set _ _ (fw [])),
   fun H => (ko (sf_spec.set _ _ (fw [])), (hk, .n 0, .bytes []), s3) (H.set _ _ (fw [])),
   fun H => (ko (sf_spec.set _ _ (fw [])), (hk, .n 9, .bytes []), s3) (H.set _ _ (fw [])),
   fun H => (ko (sf_spec.set _ _ (fw [])), (hk, .none_, .bytes []), s3) (H.set _ _ (fw []))⟩
/-- `iterkeys`: in sorted order; the table not made; without the first -/
theorem sfKeys_wrong : (¬SfSpec { keys := fun W g => (do lift (sortKeys (← sfKeys W g))) }) ∧
    (¬SfSpec { keys := fun W g => (do return ((← self_).toc.getD []).map (·.1)) }) ∧
    ¬SfSpec { keys := fun W g => (do return (← sfKeys W g).drop 1) } :=
  ⟨fun H => (ko (sf_spec.keys _ _ (fw [])), (hk).gen, s3) (H.keys _ _ (fw [])),
   fun H => (ko (sf_spec.keys _ _ (fw [])), (hk).gen, sn) (H.keys _ _ (fw [])),
   fun H => (ko (sf_spec.keys _ _ (fw [])), (hk).gen, s3) (H.keys _ _ (fw []))⟩
/-- `in`: a KeyError for False; an exception of the hash is False; the numbers below `_next_key`; the table not made -/
theorem sfHas_wrong : (¬SfSpec { has := fun W a => (do return (← Mb.lookup W a.1 a.2).isSome) }) ∧
    (¬SfSpec { has := fun W a => catch_ (fun _ => true) (sfHas W a.1 a.2) fun _ => return false }) ∧
    (¬SfSpec { has := fun W a => (do let _ ← Mb.lookup W a.1 .none_; let m := (← self_).next; return match a.2 with | .n i => decide (0 ≤ i ∧ i < m) | _ => false) }) ∧
    ¬SfSpec { has := fun W a => sfHas W (set_ fun s => { s with toc := some [] }) a.2 } :=
  ⟨fun H => (ko (sf_spec.has _ _ (fw [])), ((hk).gen, .n 9), s3) (H.has _ _ (fw [])),
   fun H => (ko (sf_spec.has _ _ (fw [])), ((hk).gen, .bad VE (cs "t")), s3) (H.has _ _ (fw [])),
   fun H => (ko (sf_spec.has _ _ (fw [])), ((hk).gen, .n 0), ({ m3 with toc := some [] }, d6)) (H.has _ _ (fw [])),
   fun H => (ko (sf_spec.has _ _ (fw [])), ((hk).gen, .n 0), sn) (H.has _ _ (fw []))⟩
/-- `len`: `_next_key`; 0 without a table; the length of the file -/
theorem sfLen_wrong : (¬SfSpec { len := fun W g => (do let _ ← sfLen W g; return (← self_).next.toNat) }) ∧
    (¬SfSpec { len := fun W g => (do return ((← self_).toc.getD []).length) }) ∧
    ¬SfSpec { len := fun W g => (do let _ ← sfLen W g; return ((← self_).length.getD 0).toNat) } :=
  ⟨fun H => (ko (sf_spec.len _ _ (fw [])), (hk).gen, ({ m3 with next := 7 }, d6)) (H.len _ _ (fw [])),
   fun H => (ko (sf_spec.len _ _ (fw [])), (hk).gen, sn) (H.len _ _ (fw [])),
   fun H => (ko (sf_spec.len _ _ (fw [])), (hk).gen, s3) (H.len _ _ (fw []))⟩
/-- `lock`: also if it is locked; without the dot lock; `_locked` set also if it fails; never set -/
theorem sfLock_wrong : (¬SfSpec { lock := fun W _ => (do set_ fun s => { s with locked := false }; sfLock W) }) ∧
    (¬SfSpec { lock := fun W _ => (do if (← self_).locked = false then do { low (lockFile W.toLkW (← self_).file false); set_ fun s => { s with locked := true } }) }) ∧
    (¬SfSpec { lock := fun W _ => finallyX (sfLock W) (set_ fun s => { s with locked := true }) }) ∧
    ¬SfSpec { lock := fun W _ => (do sfLock W; set_ fun s => { s with locked := false }) } :=
  ⟨fun H => (ko (sf_spec.lock _ _ (fw [])), (), sp) (H.lock _ _ (fw [])),
   fun H => (ko (sf_spec.lock _ _ (fw [])), (), s3) (H.lock _ _ (fw [])),
   fun H => (ko (sf_spec.lock _ _ (fw [("lockf", E1)])), (), s3) (H.lock _ _ (fw [("lockf", E1)])),
   fun H => (ko (sf_spec.lock _ _ (fw [])), (), s3) (H.lock _ _ (fw []))⟩
/-- `unlock`: also if it is not locked; `_locked` stays; it is cleared also if the lock is not given back -/
theorem sfUnlock_wrong : (¬SfSpec { unlock := fun W _ => (do set_ fun s => { s with locked := true }; sfUnlock W) }) ∧
    (¬SfSpec { unlock := fun W _ => (do let l := (← self_).locked; sfUnlock W; set_ fun s => { s with locked := l }) }) ∧
    ¬SfSpec { unlock := fun W _ => finallyX (sfUnlock W) (set_ fun s => { s with locked := false }) } :=
  ⟨fun H => (ko (sf_spec.unlock _ _ (fw [])), (), s3) (H.unlock _ _ (fw [])),
   fun H => (ko (sf_spec.unlock _ _ (fw [])), (), sp) (H.unlock _ _ (fw [])),
   fun H => (ko (sf_spec.unlock _ _ (fw [("lockf", E1)])), (), sp) (H.unlock _ _ (fw [("lockf", E1)]))⟩
/-- `flush`: a changed length of the file is passed over; the temporary file stays after an exception; the new file is not locked; the table backwards; the old file is removed before the renaming; an exception of chown goes on; nothing synced after an `add`; the rewrite stays pending -/
theorem sfFlush_wrong : (¬SfSpec { flush := fun W a => catch_ (W.isA "ExternalClashError") (sfFlush W a.1 a.2) fun _ => return () }) ∧
    (¬SfSpec { flush := fun W a => sfFlush { W with remove := fun _ => return () } a.1 a.2 }) ∧
    (¬SfSpec { flush := fun W a => (do let l := (← self_).locked; set_ fun s => { s with locked := false }; sfFlush W a.1 a.2; set_ fun s => { s with locked := l }) }) ∧
    (¬SfSpec { flush := fun W a => (do sfFlush W a.1 a.2; set_ fun s => { s with toc := s.toc.map List.reverse }) }) ∧
    (¬SfSpec { flush := fun W a => sfFlush { W with rename := fun x y => do W.remove y; W.rename x y } a.1 a.2 }) ∧
    (¬SfSpec { flush := fun W a => sfFlush { W with isA := fun c e => c ≠ "OSError" && W.isA c e } a.1 a.2 }) ∧
    (¬SfSpec { flush := fun W a => (do if (← self_).pending = false then set_ fun s => { s with sync := false } else sfFlush W a.1 a.2) }) ∧
    ¬SfSpec { flush := fun W a => (do let p := (← self_).pending; sfFlush W a.1 a.2; set_ fun s => { s with pending := p }) } :=
  ⟨fun H => (ko (sf_spec.flush _ _ (fw [])), (hk, 9), ({ m3 with pending := true, length := some 5 }, d6)) (H.flush _ _ (fw [])),
   fun H => (ko (sf_spec.flush _ _ (fw [("read", E1)])), (hk, 9), sp) (H.flush _ _ (fw [("read", E1)])),
   fun H => (ko (sf_spec.flush _ _ (fw [])), (hk, 9), sp) (H.flush _ _ (fw [])),
   fun H => (ko (sf_spec.flush _ _ (fw [])), (hk, 9), sp) (H.flush _ _ (fw [])),
   fun H => (ko (sf_spec.flush _ _ (fw [])), (hk, 9), sp) (H.flush _ _ (fw [])),
   fun H => (ko (sf_spec.flush _ _ (fw [("chown", E1)])), (hk, 9), sp) (H.flush _ _ (fw [("chown", E1)])),
   fun H => (ko (sf_spec.flush _ _ (fw [])), (hk, 9), ({ m3 with sync := true }, d6)) (H.flush _ _ (fw [])),
   fun H => (ko (sf_spec.flush _ _ (fw [])), (hk, 9), sp) (H.flush _ _ (fw []))⟩
/-- `close`: nothing after an exception of `flush`; the lock stays; the changes are lost; the file stays open -/
theorem sfClose_wrong : (¬SfSpec { close := fun W a => (do sfFlush W a.1 a.2; (if (← self_).locked = true then sfUnlock W else return ()); low (W.close (← self_).file)) }) ∧
    (¬SfSpec { close := fun W a => finallyX (sfFlush W a.1 a.2) (do low (W.close (← self_).file)) }) ∧
    (¬SfSpec { close := fun W a => finallyX (do if (← self_).locked = true then sfUnlock W) (do low (W.close (← self_).file)) }) ∧
    ¬SfSpec { close := fun W a => finallyX (sfFlush W a.1 a.2) (do if (← self_).locked = true then sfUnlock W) } :=
  ⟨fun H => (ko (sf_spec.close _ _ (fw [("stat", E1)])), (hk, 9), sp) (H.close _ _ (fw [("stat", E1)])),
   fun H => (ko (sf_spec.close _ _ (fw [])), (hk, 9), sp) (H.close _ _ (fw [])),
   fun H => (ko (sf_spec.close _ _ (fw [])), (hk, 9), sp) (H.close _ _ (fw [])),
   fun H => (ko (sf_spec.close _ _ (fw [])), (hk, 9), s3) (H.close _ _ (fw []))⟩
/-- Each of the three hooks of the class itself, which are constant: with a change of the mailbox -/
theorem hooks_wrong : (¬SfSpec { pre := fun _ => set_ fun s => { s with pending := true } }) ∧ (¬SfSpec { preMsg := fun _ => set_ fun s => { s with pending := true } }) ∧ ¬SfSpec { postMsg := fun _ => raise (.named "NotImplementedError" "") } :=
  ⟨fun H => absurd (H.pre Wd Nat 1 s3) (by decide +kernel), fun H => absurd (H.preMsg Wd Nat 1 s3) (by decide +kernel), fun H => absurd (H.postMsg Wd Nat 1 s3) (by decide +kernel)⟩
end PyLean.TextLibs.Mb.SF
