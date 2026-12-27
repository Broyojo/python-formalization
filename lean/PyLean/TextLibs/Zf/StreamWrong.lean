import PyLean.TextLibs.Zf.Wr
import PyLean.TextLibs.Zf.ExtSeq
import PyLean.TextLibs.Zf.RecWrong

/-! Functions that the statements about the streams refute. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle low self_ set_ num)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
local macro "bad" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))
/-- A reader at a place, with the objects 1 to 5 as its attributes -/
def sh (p : Int) : Shared := ⟨some 1, p, 2, 3, 4, some 5⟩
deriving instance DecidableEq for Ext
deriving instance DecidableEq for Wr

/-- A file and a log -/
abbrev Fl := Mem × Lg
def fl (d : B) (p : Nat := 0) : Fl := (⟨d, p⟩, [])
def lf (n : String) (m : M Mem α) (fail : List String) : M Fl α := fun s => if fail.contains n = true then (.error (.named "OSError" n), s.1, s.2 ++ [(n, [])]) else let r := m s.1; (r.1, r.2, s.2 ++ [(n, [])])
def yes (a : α) : M Mem α := fun s => (.ok a, s)
/-- The file of the archive: `wr` is whether a writer is open, the calls named in `fail` raise. -/
def sw (wr : Bool := false) (fail : List String := []) : ShW Fl :=
  { read := fun n => lf "read" ((mem false).read n) fail, seek := fun p w => lf "seek" ((mem false).seek p w) fail, tell := lf "tell" (mem false).tell fail, isOS := fun e => e.className == "OSError", os_os := fun _ => rfl, bad_os := (mem false).bad_os
    enter := lf "enter" (yes ()) fail, exit := lf "exit" (yes ()) fail, writing := lf "writing" (yes wr) fail, onClose := lf "close" (yes ()) fail }

/-! ### `_SharedFile` and `_Tellable` -/

/-- Gives an object for the file, twice its number -/
def look (f : Nat) : M Fl Nat := lf "look" (yes (2 * f)) []
/-- The place is forgotten; the file is not kept; `seekable` is looked up and lost; it is not looked up; the lock and the callback `close` are exchanged; `close` and `writing` are exchanged; `seekable` is the file itself. -/
theorem shInit_wrong : ∀ f : Nat → Int → Nat → Nat → Nat → M (Shared × Fl) Unit, f ∈ [fun f _ => shInit look f 0, fun f p c l w => do shInit look f p c l w; set_ fun s => { s with file := none }, fun f p c l w => do shInit look f p c l w; set_ fun s => { s with seekable := none },
    fun f p c l w => shInit (fun _ => pure 6) f p c l w, fun f p c l w => shInit look f p l c w, fun f p c l w => shInit look f p w l c, fun f p c l w => do shInit look f p c l w; set_ fun s => { s with seekable := some f }] → ¬ShInitSpec look f := by
  intro f hf h
  have h := (h 3 4 5 6 7 (sh 0) (fl [])).1 6 _ rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide +kernel)
/-- 0; one more; the place is set back. -/
theorem shTell_wrong : ¬ShTellSpec (U := Fl) (pure 0) ∧ ¬ShTellSpec (U := Fl) (do return (← shTell) + 1) ∧ ¬ShTellSpec (U := Fl) (do let p ← shTell; set_ fun s => { s with pos := 0 }; return p) :=
  ⟨fun h => no h (sh 3, fl []), fun h => no h (sh 3, fl []), fun h => no h (sh 3, fl [])⟩
/-- A move from the place of the file; the new place is not kept; without the lock; the writer is not asked. -/
theorem shSeek_wrong : ¬Only (ShSeekSteps sw) (fun a => locked sw do let _ ← low (sw).writing; onFile "seek" ((sw).seek a.1 (some a.2)); shKeep sw; return (← self_).pos) ∧ ¬Only (ShSeekSteps sw) (fun a => do let s ← self_; let r ← shSeek sw a.1 a.2; set_ fun _ => s; return r) ∧
    ¬Only (ShSeekSteps sw) (fun a => do let s ← self_; let _ ← low (sw).writing; (if a.2 = 1 then onFile "seek" ((sw).seek (s.pos + a.1) none) else onFile "seek" ((sw).seek a.1 (some a.2)) : M (Shared × Fl) Unit); shKeep sw; return (← self_).pos) ∧
    ¬Only (ShSeekSteps (sw true)) (fun a => shSeek sw a.1 a.2) :=
  ⟨bad shSeek_only sw, (1, 1), (sh 2, fl [1, 2, 3] 0), bad shSeek_only sw, (1, 0), (sh 2, fl [1, 2, 3] 0), bad shSeek_only sw, (1, 0), (sh 2, fl [1, 2, 3] 0), bad shSeek_only (sw true), (1, 0), (sh 2, fl [1, 2, 3] 0)⟩
/-- From the place of the file; the new place is not kept; the writer is not asked; after an exception the lock is kept. -/
theorem shRead_wrong : ¬Only (ShReadSteps sw) (fun n => locked sw do let _ ← low (sw).writing; let d ← onFile "read" ((sw).read n); shKeep sw; return d) ∧ ¬Only (ShReadSteps sw) (fun n => do let s ← self_; let r ← shRead sw n; set_ fun _ => s; return r) ∧
    ¬Only (ShReadSteps (sw true)) (shRead sw) ∧ ¬Only (ShReadSteps (sw false ["read"])) (fun n => do low (sw).enter; let _ ← low (sw).writing; let s ← self_; onFile "seek" ((sw).seek s.pos none); let d ← onFile "read" ((sw false ["read"]).read n); shKeep sw; low (sw).exit; return d) :=
  ⟨bad shRead_only sw, 1, (sh 2, fl [1, 2, 3] 0), bad shRead_only sw, 1, (sh 2, fl [1, 2, 3] 0), bad shRead_only (sw true), 1, (sh 2, fl [1, 2, 3] 0), bad shRead_only (sw false ["read"]), 1, (sh 2, fl [1, 2, 3] 0)⟩
/-- The callback each time; the file is kept; the file is kept if the callback raises. -/
theorem shClose_wrong : ¬ShCloseSpec sw (do set_ fun s => { s with file := none }; low (sw).onClose) ∧ ¬ShCloseSpec sw (do if (← self_).open_ = true then low (sw).onClose) ∧
    ¬ShCloseSpec (sw false ["close"]) (do if (← self_).open_ = true then do low (sw false ["close"]).onClose; set_ fun s => { s with file := none }) :=
  ⟨fun h => no (h { sh 0 with file := none } (fl [])).1 rfl, fun h => no (h (sh 0) (fl [])).2 rfl, fun h => no (h (sh 0) (fl [])).2 rfl⟩
/-- Writes only the first byte, and logs the file -/
def one (f : Nat) (d : B) : M Fl Int := lf (if f = 7 then "write" else "other") (yes (min d.length 1)) []
def boom (_ : Nat) (_ : B) : M Fl Int := lf "write" (yes 0) ["write"]
def clo (f : Nat) : M Fl Unit := lf (if f = 7 then "close" else "other") (yes ()) []
def err (_ : Nat) : M Fl Unit := lf "close" (yes ()) ["close"]
/-- `__init__`: the place stays; the file is not kept; it is another one. `write` adds the length of the data; answers the place; counts before it writes; writes to another file. `tell`: 0; one more; sets the place back. `flush` and `close`: no call; two calls; an exception is lost; another file. -/
theorem tellable_wrong : (∀ f ∈ [fun f => set_ fun s => { s with fp := f }, fun _ => set_ fun s => { s with offset := 0 }, fun f => tlInit (f + 1)], ¬TellableSpec (U := Fl) f tlWrite tlTell tlFlush tlClose) ∧
    (∀ f : (Nat → B → M Fl Int) → B → M (Tl × Fl) Int, f ∈ [fun w d => do let n ← low (w (← self_).fp d); set_ fun s => { s with offset := s.offset + d.length }; return n, fun w d => do let _ ← tlWrite w d; tlTell, fun w d => tlWrite (fun f => w (f + 1)) d] → ¬TellableSpec (U := Fl) tlInit f tlTell tlFlush tlClose) ∧
    ¬TellableSpec (U := Fl) tlInit (fun w d => do set_ fun s => { s with offset := s.offset + d.length }; let n ← low (w (← self_).fp d); set_ fun s => { s with offset := s.offset - d.length + n }; return n) tlTell tlFlush tlClose ∧
    (∀ f ∈ [pure 0, do return (← tlTell) + 1, do let o ← tlTell; set_ fun s => { s with offset := 0 }; return o], ¬TellableSpec (U := Fl) tlInit tlWrite f tlFlush tlClose) ∧
    (∀ f ∈ [fun _ => pure (), fun m => do tlFlush m; tlFlush m, fun m => tryX (tlFlush m) fun _ => some (pure ()), fun m => tlFlush fun f => m (f + 1)], ¬TellableSpec (U := Fl) tlInit tlWrite tlTell f tlClose ∧ ¬TellableSpec (U := Fl) tlInit tlWrite tlTell tlFlush f) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_, fun h => no (h.2.1 boom [1, 2] 7 0 (fl [])).2 _ _ rfl, fun f hf => ?_, fun f hf => ?_⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  · rcases hf with rfl | rfl | rfl <;> exact fun h => no h.1 7 ⟨3, 3⟩ (fl [])
  · rcases hf with rfl | rfl | rfl <;> exact fun h => no (h.2.1 one [1, 2] 7 5 (fl [])).1 1 _ rfl
  · rcases hf with rfl | rfl | rfl <;> exact fun h => no h.2.2.1 (⟨7, 3⟩, fl [])
  · rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨fun h => no h.2.2.2.1 clo 7 0 (fl []), fun h => no h.2.2.2.2 clo 7 0 (fl [])⟩
    · exact ⟨fun h => no h.2.2.2.1 clo 7 0 (fl []), fun h => no h.2.2.2.2 clo 7 0 (fl [])⟩
    · exact ⟨fun h => no h.2.2.2.1 err 7 0 (fl []), fun h => no h.2.2.2.2 err 7 0 (fl [])⟩
    · exact ⟨fun h => no h.2.2.2.1 clo 7 0 (fl []), fun h => no h.2.2.2.2 clo 7 0 (fl [])⟩
/-- The law refutes a reader that reads where the file is. -/
theorem shared_wrong : ¬SharedLaw (fun W n => locked W do let d ← onFile "read" (W.read n); shKeep W; return d) shSeek := by
  intro h
  let W : ShW Mem := { mem false with enter := fun m => (.ok (), m), exit := fun m => (.ok (), m), writing := fun m => (.ok false, m), onClose := fun m => (.ok (), m) }
  have := h W false rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) [(0, .read 1)] (fun _ => sh 0) (fun _ => sh 0) [1, 2] 0 1 0 rfl
  exact absurd this (by decide +kernel)

/-! ### `ZipExtFile` -/

/-- How the toy decompressor behaves: what it has not used, whether it is at its end, whether it wants input, whether it knows no limit -/
structure Toy where
  tail : B := []
  eof : Bool := false
  needs : Bool := true
  noLimit : Bool := false
  fail : List String := []
  attr : Bool := false
  short : Bool := false
/-- Each byte comes out twice. The crc is the number of bytes. With `short` the file gives one byte at a time. -/
def tw (t : Toy := {}) : ExtW Fl Nat where
  read n := lf "read" ((mem false).read (if t.short = true then min n 1 else n)) t.fail
  seek p w := lf "seek" ((mem false).seek p w) t.fail
  tell := lf "tell" (mem false).tell t.fail
  seekable := lf "seekable" (yes true) t.fail
  close := lf "close" (yes ()) t.fail
  isAttr _ := t.attr
  isType e := e.className == "TypeError"
  crc d x := x + d.length
  mods := {}
  make _ := lf "make" (yes 1) t.fail
  tail _ := lf "tail" (yes t.tail) t.fail
  decompress _ d m s := match m with
    | some m => if t.noLimit = true then (.error (.typeError "limit"), s.1, s.2 ++ [("limit", [])]) else (.ok ((d.flatMap fun x => [x, x]).take m.toNat), s.1, s.2 ++ [("dec", d)])
    | none => (.ok (d.flatMap fun x => [x, x]), s.1, s.2 ++ [("dec", d)])
  deof _ := lf "eof" (yes t.eof) t.fail
  dflush _ := lf "flush" (yes [9]) t.fail
  needs _ := lf "needs" (yes t.needs) t.fail
abbrev Z := Ext Nat
/-- A stored member of `n` bytes, at its start -/
def st (n : Nat) : Z := { cleft := n, left := n, seekable := true, place := some (0, n, n), ecrc := some n, rcrc := some 0, crc0 := some (0, some n) }
def mi (n : Nat) (ct : Int := 0) : Info := { orig := [97], name := [98], date := [], ctype := ct, crc := some n, csize := n, fsize := n + 1 }
def five : Fl := fl [1, 2, 3, 4, 5]
/-- The sizes are exchanged; it can always seek; an AttributeError goes on; the password is not checked; the old crc stays; the file is not kept; it is another one; the file is closed also if that was not asked for. -/
theorem extInit_wrong : ¬Only (ExtInitSteps tw) (fun a => do extInit tw a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2; set_ fun y => { y with cleft := y.left, left := y.cleft }) ∧
    ¬Only (ExtInitSteps tw) (fun a => do extInit tw a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2; set_ fun y => { y with seekable := true }) ∧
    ¬Only (ExtInitSteps (tw { attr := true, fail := ["seekable"] })) (fun a => extInit (tw { fail := ["seekable"] }) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) ∧
    ¬Only (ExtInitSteps tw) (fun a => tryX (extInit tw a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) fun e => if e.className = "RuntimeError" then some (pure ()) else none) ∧
    ¬Only (ExtInitSteps tw) (fun a => do extInit tw a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2; set_ fun y => { y with rcrc := none }) ∧
    (∀ f ∈ [none, some 0], ¬Only (ExtInitSteps tw) (fun a => do extInit tw a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2; set_ fun y => { y with file := f })) ∧ ¬Only (ExtInitSteps tw) (fun a => extInit tw a.1 a.2.1 a.2.2.1 a.2.2.2.1 true) :=
  ⟨bad extInit_only tw, (7, [114], mi 3, none, false), ({}, five), bad extInit_only tw, (7, [114], { mi 3 with crc := none }, none, false), ({}, five), bad extInit_only _, (7, [114], mi 3, none, false), ({}, five),
    bad extInit_only tw, (7, [114], mi 3, some [1], false), ({}, fl (List.replicate 12 0)), bad extInit_only tw, (7, [114], mi 3, none, false), ({}, five),
    fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> exact bad extInit_only tw, (7, [114], mi 3, none, false), ({}, five), bad extInit_only tw, (7, [114], mi 3, none, false), ({}, five)⟩
/-- The 12 bytes are not counted; the first byte; the keys are those of the password. -/
theorem initDec_wrong : ¬Only (InitDecSteps tw) (fun _ => do let r ← initDecrypter tw; set_ fun y => { y with cleft := y.cleft + 12 }; return r) ∧
    ¬Only (InitDecSteps tw) (fun _ => do let k := (newDecrypter none ((← self_).pwd.getD [])).1; let _ ← initDecrypter tw; return (decrypt crcTable k.2 [0]).1.getD 0 0) ∧
    ¬Only (InitDecSteps tw) (fun _ => do let k := (newDecrypter none ((← self_).pwd.getD [])).1; let r ← initDecrypter tw; set_ fun y => { y with decr := some k }; return r) :=
  ⟨bad initDec_only tw, (), ({ pwd := some [7], cleft := 20 }, fl (List.replicate 12 0)), bad initDec_only tw, (), ({ pwd := some [7], cleft := 20 }, fl (List.replicate 12 0)), bad initDec_only tw, (), ({ pwd := some [7], cleft := 20 }, fl (List.replicate 12 0))⟩
/-- The state is not looked at; the method is always there; the name without quotes. -/
theorem extRepr_wrong : ¬ExtReprSpec (O := Nat) (fun c z => extRepr c { z with closed := false }) ∧ ¬ExtReprSpec (O := Nat) (fun c z => if z.closed = true then extRepr c z else cs "<" ++ c ++ cs " name=" ++ UnicodeObj.unicodeRepr z.name ++ cs " compress_type=" ++ methodName z.ctype ++ cs ">") ∧
    ¬ExtReprSpec (O := Nat) (fun c z => if z.closed = true then extRepr c z else cs "<" ++ c ++ cs " name=" ++ z.name ++ (if z.ctype = 0 then [] else cs " compress_type=" ++ methodName z.ctype) ++ cs ">") :=
  ⟨fun h => no h [97] { closed := true }, fun h => no h [97] {}, fun h => no h [97] {}⟩
def ln (n : Int) : X Fl Nat B := low (lf "line" (yes [n.toNat]) [])
def bz : Z := { buf := [7, 10, 8], off := 0 }
/-- The limit is not looked at; the line has no newline at its end; the place stays. -/
theorem readline_wrong : ¬ReadlineSpec ln (fun _ => extReadline ln (-1)) ∧ ¬ReadlineSpec ln (fun n => do let r ← extReadline ln n; return r.filter (· ≠ 10)) ∧ ¬ReadlineSpec ln (fun n => do let z ← self_; let r ← extReadline ln n; set_ fun _ => z; return r) :=
  ⟨fun h => no (h 1 bz five).2 (.inl (by decide)), fun h => no (h (-1) bz five).1 [7] [8] (by decide) (by decide) rfl, fun h => no (h (-1) bz five).1 [7] [8] (by decide) (by decide) rfl⟩
/-- The place moves; no more bytes than were asked for; what was read is lost for the next call. -/
theorem peek_wrong : ¬Only (PeekSteps tw 9) (fun n => do let r ← extPeek tw 9 n; set_ fun y => { y with off := y.off + r.length }; return r) ∧ ¬Only (PeekSteps tw 9) (fun n => do let r ← extPeek tw 9 n; return r.take n.toNat) ∧
    ¬Only (PeekSteps tw 9) (fun n => extRead tw 9 (some n)) ∧ ¬Only (PeekSteps tw 9) (fun n => do let _ ← extPeek tw 9 n; let z ← self_; return z.buf.drop z.off) :=
  ⟨bad peek_only tw 9, 1, (st 5, five), bad peek_only tw 9, 1, (st 5, five), bad peek_only tw 9, 2, (st 5, five), bad peek_only tw 9, 1, ({ buf := List.replicate 513 0 }, five)⟩
/-- `readable`: False; also of a closed object; whether it can seek. `seekable`: True; also of a closed object; False. -/
theorem ask_wrong : (∀ f ∈ [pure false, pure true, isSeekable], ¬AskSpec (U := Fl) (O := Nat) f isSeekable) ∧ ∀ f ∈ [readable, do return (← self_).seekable, pure false], ¬AskSpec (U := Fl) (O := Nat) readable f := by
  constructor <;> intro f hf <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;> rcases hf with rfl | rfl | rfl
  · exact fun h => no ((h {} five).2 rfl).1
  · exact fun h => no ((h { closed := true } five).1 rfl).1
  · exact fun h => no ((h {} five).2 rfl).1
  · exact fun h => no ((h {} five).2 rfl).2
  · exact fun h => no ((h { closed := true } five).1 rfl).2
  · exact fun h => no ((h { seekable := true } five).2 rfl).2
/-- `_update_crc`: the crc is not kept; no check; the check before the end. -/
theorem update_wrong : ¬UpdateSpec tw (fun d => do let z ← self_; updateCrc tw d; set_ fun _ => z) ∧ ¬UpdateSpec tw (fun d => tryX (updateCrc tw d) fun _ => some (pure ())) ∧
    ¬UpdateSpec tw (fun d => do let z ← self_; set_ fun y => { y with eof := true }; finallyX (updateCrc tw d) (set_ fun y => { y with eof := z.eof })) :=
  ⟨fun h => no (h [1] (st 5) five).2 5 0 rfl rfl, fun h => no (h [1] { st 5 with eof := true } five).2 5 0 rfl rfl, fun h => no (h [1] (st 5) five).2 5 0 rfl rfl⟩
/-- `_read2`: only as many as asked for; the count in the archive stays; the end of the file is no exception; the bytes stay encrypted. -/
theorem read2_wrong : ¬Only (Read2Steps tw) (fun n => do let z ← self_; let d ← low (tw.read (min n z.cleft)); set_ fun y => { y with cleft := y.cleft - d.length }; return d) ∧ ¬Only (Read2Steps tw) (fun n => do let r ← read2 tw n; set_ fun y => { y with cleft := y.cleft + r.length }; return r) ∧
    ¬Only (Read2Steps tw) (fun n => tryX (read2 tw n) fun _ => some (pure [])) ∧ ¬Only (Read2Steps tw) (fun n => do let z ← self_; set_ fun y => { y with decr := none }; let r ← read2 tw n; set_ fun y => { y with decr := z.decr }; return r) :=
  ⟨bad read2_only tw, 1, (st 5, five), bad read2_only tw, 1, (st 5, five), bad read2_only tw, 1, (st 5, fl []), bad read2_only tw, 1, ({ st 5 with decr := some (crcTable, ⟨1, 2, 3⟩) }, five)⟩
/-- `_read1`: the end is not seen; the crc is not looked at; the bytes are not cut to the size; the bytes of `flush` are lost; no second call for a method without a limit; the file is read also when no input is wanted. -/
theorem step_wrong : ¬Only (StepSteps tw) (fun n => do let r ← readStep tw n; set_ fun y => { y with eof := false }; return r) ∧ ¬Only (StepSteps tw) (fun n => do let z ← self_; set_ fun y => { y with ecrc := none }; let r ← readStep tw n; set_ fun y => { y with ecrc := z.ecrc }; return r) ∧
    ¬Only (StepSteps tw) (fun n => do let z ← self_; set_ fun y => { y with left := 99 }; let r ← readStep tw n; set_ fun y => { y with left := z.left - r.length }; return r) ∧
    ¬Only (StepSteps (tw { eof := true })) (readStep { tw { eof := true } with dflush := fun _ s => (.ok [], s) }) ∧ ¬Only (StepSteps (tw { noLimit := true })) (readStep { tw { noLimit := true } with isType := fun _ => false }) ∧ ¬Only (StepSteps (tw { needs := false })) (readStep tw) :=
  ⟨bad step_only tw, 9, (st 5, five), bad step_only tw, 9, (st 5, five), bad step_only tw, 9, ({ st 5 with left := 2, ecrc := none }, five), bad step_only (tw { eof := true }), 9, ({ st 5 with ctype := 8, dec := some 1, left := 99 }, five),
    bad step_only (tw { noLimit := true }), 9, ({ st 5 with ctype := 12, dec := some 1, left := 99 }, five), bad step_only (tw { needs := false }), 9, ({ st 5 with ctype := 12, dec := some 1, left := 99 }, five)⟩
/-- `close`: the file each time; the object stays open if the file raises; it stays open. -/
theorem extClose_wrong : ¬ExtCloseSpec tw (do low (tw).close; set_ fun y => { y with closed := true }) ∧ ¬ExtCloseSpec (tw { fail := ["close"] }) (do let z ← self_; if z.closeFile = true then low (tw { fail := ["close"] }).close; set_ fun y => { y with closed := true }) ∧
    ¬ExtCloseSpec tw (do let z ← self_; if z.closeFile = true then low (tw).close) :=
  ⟨fun h => no h (st 5) five, fun h => no h { st 5 with closeFile := true } five, fun h => no h { st 5 with closeFile := true } five⟩
/-- `tell`: the buffer is not counted; also of a closed object; how much is still to come. -/
theorem tell_wrong : ¬TellSpec (U := Fl) (O := Nat) (do let z ← self_; set_ fun y => { y with buf := [], off := 0 }; let r ← extTell; set_ fun _ => z; return r) ∧ ¬TellSpec (U := Fl) (O := Nat) (do let z ← self_; set_ fun y => { y with closed := false }; let r ← extTell; set_ fun _ => z; return r) ∧
    ¬TellSpec (U := Fl) (O := Nat) (do let _ ← extTell; return (← self_).left) :=
  ⟨fun h => no (h { st 5 with left := 2, buf := [1, 2], off := 1 } five).2.2 rfl rfl 0 5 5 rfl, fun h => no (h { st 5 with closed := true } five).1 rfl, fun h => no (h { st 5 with left := 2 } five).2.2 rfl rfl 0 5 5 rfl⟩
/-- `seek`: the check of the crc goes on after a jump; the answer is not moved into the member; a whence that does not exist is the end; the end is the start; an encrypted member jumps too. -/
theorem seek_wrong : ¬Only (SeekSteps tw 9) (fun a => do let z ← self_; let r ← extSeek tw 9 a.1 a.2; set_ fun y => { y with ecrc := z.ecrc }; return r) ∧ ¬Only (SeekSteps tw 9) (fun a => do let _ ← extSeek tw 9 a.1 a.2; return a.1) ∧
    ¬Only (SeekSteps tw 9) (fun a => extSeek tw 9 a.1 (min a.2 2)) ∧ ¬Only (SeekSteps tw 9) (fun a => extSeek tw 9 a.1 0) ∧
    ¬Only (SeekSteps tw 9) (fun a => do let z ← self_; set_ fun y => { y with decr := none }; let r ← extSeek tw 9 a.1 a.2; set_ fun y => { y with decr := z.decr }; return r) ∧
    ¬Only (SeekSteps tw 9) (fun a => do let r ← extSeek tw 9 a.1 a.2; set_ fun y => { y with eof := false }; return r) :=
  ⟨bad seek_only tw 9, (3, 0), (st 5, five), bad seek_only tw 9, (9, 0), (st 5, five), bad seek_only tw 9, (0, 3), (st 5, five), bad seek_only tw 9, (-1, 2), (st 5, five),
    bad seek_only tw 9, (3, 0), ({ st 5 with decr := some (crcTable, ⟨1, 2, 3⟩) }, five), bad seek_only tw 9, (0, 2), (st 5, five)⟩
def shorts : ExtW Fl Nat := tw { short := true }
/-- `read` refutes: a closed object is read; what the buffer has is lost; the place in the buffer stays; `read1`, which stops too early; a negative number as 0. -/
theorem read_wrong : ¬ExtReadSpec shorts (readBody shorts false) ∧ ¬ExtReadSpec shorts (fun k n => do let z ← self_; set_ fun y => if z.closed = false ∧ n = none then { y with buf := [], off := 0 } else y; extRead shorts k n) ∧
    ¬ExtReadSpec shorts (fun k n => do let z ← self_; let r ← extRead shorts k n; set_ fun y => if n = some 1 ∧ z.buf.length > 1 then { y with off := z.off } else y; return r) ∧
    ¬ExtReadSpec shorts (fun k n => do if (← self_).closed = true then extRead shorts k n else readBody shorts true k n) ∧ ¬ExtReadSpec shorts (fun k n => extRead shorts k (n.map (max 0))) := by
  refine ⟨fun ⟨h, _⟩ => no h 9 none { st 5 with closed := true } five rfl, fun ⟨_, g, hg, h⟩ => ?_, fun ⟨_, g, hg, h⟩ => ?_, fun ⟨_, g, hg, h⟩ => ?_, fun ⟨_, g, hg, h⟩ => ?_⟩
  · have := (h 9 none { st 0 with buf := [7], eof := true } five rfl).trans ((hg none { st 0 with buf := [7], eof := true } five).2 (by intro k hk; cases hk) 0 _ (.stop _ _ (.inr rfl)) 9 (by decide))
    exact absurd this (by decide +kernel)
  · have := (h 9 (some 1) { st 0 with buf := [7, 8] } five rfl).trans ((hg (some 1) { st 0 with buf := [7, 8] } five).1 1 rfl (by decide) (by decide) 9)
    exact absurd this (by decide +kernel)
  · have e1 : readStep shorts 2 (st 5, fl [1, 2]) = (.ok [1], { st 5 with cleft := 4, left := 4, rcrc := some 1 }, ⟨⟨[1, 2], 1⟩, [("read", [])]⟩) := by decide +kernel
    have e2 : readStep shorts 1 ({ st 5 with cleft := 4, left := 4, rcrc := some 1 }, (⟨⟨[1, 2], 1⟩, [("read", [])]⟩ : Fl)) = (.ok [2], { st 5 with cleft := 3, left := 3, rcrc := some 2 }, ⟨⟨[1, 2], 2⟩, [("read", []), ("read", [])]⟩) := by decide +kernel
    have l := Loop.more (W := shorts) (one := false) (some 2) _ _ _ _ _ _ (by intro k h; cases h; decide) rfl e1 (by intro k h; cases h; decide) (.inl rfl)
      (Loop.more (some 1) _ _ _ _ _ _ (by intro k h; cases h; decide) rfl e2 (by intro k h; cases h; decide) (.inl rfl) (.stop (some 0) _ (.inl ⟨0, rfl, by decide⟩)))
    have := (h 9 (some 2) (st 5) (fl [1, 2]) rfl).trans ((hg (some 2) (st 5) (fl [1, 2])).2 (by intro k h; cases h; decide) _ _ l 9 (by decide))
    exact absurd this (by decide +kernel)
  · have := (h 9 (some (-1)) { st 0 with buf := [7], eof := true } five rfl).trans ((hg (some (-1)) { st 0 with buf := [7], eof := true } five).2 (by intro k hk; cases hk; decide) 0 _ (.stop _ _ (.inr rfl)) 9 (by decide))
    exact absurd this (by decide +kernel)
/-- `read1` refutes `read`, which goes on; a loss of what the buffer has; a place in the buffer that stays. -/
theorem read1_wrong : ¬ReadSpec shorts true (readBody shorts false) ∧ ¬ReadSpec shorts true (fun k n => do set_ fun y => if n = none then { y with buf := [], off := 0 } else y; readBody shorts true k n) ∧
    ¬ReadSpec shorts true (fun k n => do let z ← self_; let r ← readBody shorts true k n; set_ fun y => if n = some 1 ∧ z.buf.length > 1 then { y with off := z.off } else y; return r) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e1 : readStep shorts 2 (st 5, fl [1, 2]) = (.ok [1], { st 5 with cleft := 4, left := 4, rcrc := some 1 }, ⟨⟨[1, 2], 1⟩, [("read", [])]⟩) := by decide +kernel
    have l := Loop.last (W := shorts) (one := true) (some 2) _ _ _ (by intro k h; cases h; decide) rfl e1 (by intro k h; cases h; decide) rfl (by decide)
    exact no (h (some 2) (st 5) (fl [1, 2])).2 (by intro k h; cases h; decide) _ _ l 9 (by decide)
  · exact no (h none { st 0 with buf := [7], eof := true } five).2 (by intro k hk; cases hk) 0 _ (.stop _ _ (.inr rfl)) 9 (by decide)
  · exact no (h (some 1) { st 0 with buf := [7, 8] } five).1 1 rfl (by decide) (by decide) 9
def len (d : B) (x : Int) : Int := x + d.length
theorem len_ok : CrcOk len := ⟨fun x => by simp [len], fun a b x => by simp only [len, List.length_append]; omega⟩
/-- The law of streams refutes: `seek` that is not moved into the contents; `peek` that moves the place; `read1` that gives one byte too few; `tell` that does not count what the buffer has. -/
theorem stream_wrong : (∀ f : ExtFns → ExtFns, f ∈ [fun M => { M with seek := fun o w => do let _ ← M.seek o w; return o }, fun M => { M with peek := fun n => M.read (some n) }, fun M => { M with read1 := fun n => do return (← M.read1 n).drop 1 }, fun M => { M with tell := do return (← M.tell) + 1 }] →
    ¬StreamLaw fun a b k => f (extM a b k)) := by
  intro f hf h
  have g := fun l hl => (h len {} [1, 2] [9] [8] { orig := [], name := [], date := [], csize := 2, fsize := 2, crc := some 2 } [] false {} l len_ok (by decide) rfl rfl rfl rfl hl 9 (by decide)).2 rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · obtain ⟨t, e, _⟩ := g [.seek 5 0] (by simp [Op.ok])
    exact absurd ((congrArg List.head? e).trans List.head?_cons) (by decide +kernel)
  · obtain ⟨t, k, e, _, _, t', e', _⟩ := g [.peek 1, .tell] (by simp [Op.ok])
    subst e'; exact absurd (congrArg (fun l => l[1]?) e) (by simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; decide +kernel)
  · obtain ⟨t, e, _⟩ := g [.read1 (some 1)] (by simp [Op.ok])
    exact absurd ((congrArg List.head? e).trans List.head?_cons) (by decide +kernel)
  · obtain ⟨t, e, _⟩ := g [.tell] (by simp [Op.ok])
    exact absurd ((congrArg List.head? e).trans List.head?_cons) (by decide +kernel)

/-! ### `_ZipWriteFile` -/

/-- The compressor gives each byte twice, and 9 at the end. -/
def ww (fail : List String := []) : WrW Fl Nat where
  write p d s := (if fail.contains "write" = true then .error (.named "OSError" "write") else .ok (), s.1, s.2 ++ [("write", p :: d)])
  seek _ q s := (.ok (), ⟨s.1.data, q.toNat⟩, s.2 ++ [("seek", [q.toNat])])
  tell _ := lf "tell" (mem false).tell fail
  mods := {}
  make _ := lf "make" (yes 1) fail
  compress _ d := lf "compress" (yes (d.flatMap fun x => [x, x])) fail
  flush _ := lf "flush" (yes [9]) fail
  crc d x := x + d.length
def wi (flags : Int := 0) : Info := { orig := [97], name := [98], date := [2020, 1, 2, 3, 4, 5], flags := flags, headerOffset := some 3 }
def w0 (flags : Int := 0) : Wr Nat := { info := wi flags, fsize := 2, crc := 2 }
/-- A new object, an archive with the number 4 and an entry with the number 6 -/
def wn : Wr Nat := { info := {}, fsize := 2, crc := 2 }
def za : Nat × Arch := (4, ⟨some 7, 5, [1], [([98], 1)], true⟩)
def zi : Nat × Info := (6, { wi with ctype := 8 })
/-- No compressor ever; the header is always one with 64-bit sizes; the size goes on from what it was; the entry is not kept; the archive is not kept; the entry is a copy of the one given. -/
theorem wrInit_wrong : ∀ f : (Nat × Arch) × (Nat × Info) × Bool → Y Fl Nat Unit, f ∈ [fun a => do wrInit ww a.1 a.2.1 a.2.2; set_ fun y => { y with comp := none }, fun a => wrInit ww a.1 a.2.1 true, fun a => do let z ← self_; wrInit ww a.1 a.2.1 a.2.2; set_ fun y => { y with fsize := z.fsize },
    fun a => do let z ← self_; wrInit ww a.1 a.2.1 a.2.2; set_ fun y => { y with ref := z.ref, info := z.info }, fun a => do let z ← self_; wrInit ww a.1 a.2.1 a.2.2; set_ fun y => { y with zf := z.zf, fp := z.fp, startDir := z.startDir, files := z.files, names := z.names, writing := z.writing },
    fun a => wrInit ww a.1 (a.2.1.1 + 1, a.2.1.2) a.2.2] → ¬Only (WrInitSteps ww) f := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact bad wrInit_only ww, (za, zi, false), (wn, five)
/-- `_fileobj`: none; always the first. `name`: the original name; empty. `mode`: 'w'. `writable()`: False. The last two bodies are constant. -/
theorem wrAsks_wrong : (∀ f ∈ [pure none, pure (some 0)], ¬WrAsksSpec (U := Fl) (O := Nat) f wrName wrMode wrWritable) ∧ (∀ f ∈ [do return (← self_).info.orig, pure []], ¬WrAsksSpec (U := Fl) (O := Nat) wrFile f wrMode wrWritable) ∧
    ¬WrAsksSpec (U := Fl) (O := Nat) wrFile wrName (pure [119]) wrWritable ∧ ¬WrAsksSpec (U := Fl) (O := Nat) wrFile wrName wrMode (pure false) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_, fun h => no (h (w0, five)).2.2.1, fun h => no (h (w0, five)).2.2.2⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;> rcases hf with rfl | rfl
  · exact fun h => no (h (w0, five)).1
  · exact fun h => no (h ({ w0 with fp := some 7 }, five)).1
  · exact fun h => no (h (w0, five)).2.1
  · exact fun h => no (h (w0, five)).2.1
def wc : Wr Nat := { w0 with comp := some 1 }
/-- A closed object writes; the answer is what was written; the size is that of what was written; the crc stays; the bytes go out as they came. -/
theorem wrWrite_wrong : ¬Only (WrWriteSteps ww) (fun d => do set_ fun y => { y with closed := false }; wrWrite ww d) ∧ ¬Only (WrWriteSteps ww) (fun d => do let z ← self_; let _ ← wrWrite ww d; return (← self_).csize - z.csize) ∧
    ¬Only (WrWriteSteps ww) (fun d => do let r ← wrWrite ww d; set_ fun y => { y with fsize := y.csize }; return r) ∧ ¬Only (WrWriteSteps ww) (fun d => do let z ← self_; let r ← wrWrite ww d; set_ fun y => { y with crc := z.crc }; return r) ∧
    ¬Only (WrWriteSteps ww) (fun d => do let z ← self_; set_ fun y => { y with comp := none }; let r ← wrWrite ww d; set_ fun y => { y with comp := z.comp }; return r) :=
  ⟨bad wrWrite_only ww, .ok [1], ({ w0 with closed := true }, five), bad wrWrite_only ww, .ok [1], (wc, five), bad wrWrite_only ww, .ok [1], (wc, five), bad wrWrite_only ww, .ok [1], (wc, five), bad wrWrite_only ww, .ok [1], (wc, five)⟩
/-- After an exception the archive is still writing; the entry has one byte less; the header is not written again; a size that is too large is let through; a second call adds the entry again. -/
theorem wrClose_wrong : ¬Only (WrCloseSteps (ww ["write"])) (fun _ => do let z ← self_; finallyX (wrClose (ww ["write"])) (set_ fun y => { y with writing := z.writing })) ∧
    ¬Only (WrCloseSteps ww) (fun _ => do wrClose ww; set_ fun y => { y with info := { y.info with csize := y.csize - 1 } }) ∧ ¬Only (WrCloseSteps ww) (fun _ => do set_ fun y => { y with info := { y.info with flags := 8 } }; wrClose ww) ∧
    ¬Only (WrCloseSteps ww) (fun _ => do set_ fun y => { y with zip64 := true }; wrClose ww) ∧ ¬Only (WrCloseSteps ww) (fun _ => do set_ fun y => { y with closed := false }; wrClose ww) :=
  ⟨bad wrClose_only (ww ["write"]), (), (w0, five), bad wrClose_only ww, (), (wc, five), bad wrClose_only ww, (), (w0, five), bad wrClose_only ww, (), ({ w0 with fsize := 2147483648 }, five), bad wrClose_only ww, (), ({ w0 with closed := true }, five)⟩
end PyLean.TextLibs.Zf
