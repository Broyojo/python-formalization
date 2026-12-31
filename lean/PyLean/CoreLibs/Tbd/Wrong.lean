import PyLean.CoreLibs.Tbd.Deep

/-! Functions that a person could write in the place of these of Python/traceback.c, and that the laws refuse -/

namespace PyLean.CoreLibs.Tbd

open PyLean.CoreLibs.Osv (u8)

theorem decimal_wrong1 : ¬Law { fns with decimal := fun _ => puts "0" } := fun q => by
  obtain ⟨d, h, w⟩ := q.decimal 7; have e : [u8 "0"] = [d] := h; cases e; exact absurd w.2.2.1 (by decide +kernel)
theorem decimal_wrong2 : ¬Law { fns with decimal := fun v => dumpHex v 0 false } := fun q => by
  obtain ⟨d, h, w⟩ := q.decimal 10; have e : dumpHex 10 0 false = [d] := h; have e : [97] = d := by injection e
  subst e; exact absurd (w.2.1 97 (by decide)) (by decide)
theorem decimal_wrong3 : ¬Law { fns with decimal := fun v => if v = 0 then [[]] else dumpDecimal v } := fun q => by
  obtain ⟨d, h, w⟩ := q.decimal 0; have e : [[]] = [d] := h; cases e; exact w.1 rfl
theorem hex_wrong1 : ¬Law { fns with hex := fun v w _ => dumpHex v w false } := fun q => by
  obtain ⟨d, h, w⟩ := (q.hex 1 2).2; have e : [[48, 49]] = [d] := h; cases e; exact absurd w.2.2.2.2 (by decide)
theorem hex_wrong2 : ¬Law { fns with hex := fun v _ z => dumpHex v 0 z } := fun q => by
  obtain ⟨d, h, w⟩ := (q.hex 1 2).1; have e : [[49]] = [d] := h; cases e; exact absurd w.2.2.2.1 (by decide)
theorem hex_wrong3 : ¬Law { fns with hex := fun v w z => dumpHex (v % 65536) w z } := fun q => by
  obtain ⟨d, h, w⟩ := (q.hex 65536 0).1; have e : [[48]] = [d] := h; cases e; exact absurd w.2.2.1 (by decide)
theorem hexadecimal_wrong1 : ¬Law { fns with hexadecimal := fun v _ => dumpHex v 0 false } := fun q => by
  obtain ⟨d, h, w⟩ := q.hexadecimal 1 2; have e : [[49]] = [d] := h; cases e; exact absurd w.2.2.2.1 (by decide)
theorem hexadecimal_wrong2 : ¬Law { fns with hexadecimal := fun v w => dumpHex v w true } := fun q => by
  obtain ⟨d, h, w⟩ := q.hexadecimal 1 2; have e : [[49]] = [d] := h; cases e; exact absurd w.2.2.2.1 (by decide)
theorem hexadecimal_wrong3 : ¬Law { fns with hexadecimal := fun v _ => dumpHex v 16 false } := fun q => by
  obtain ⟨d, h, w⟩ := q.hexadecimal 1 2; have e : [[48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 49]] = [d] := h; cases e; exact absurd w.2.2.2.2 (by decide)
theorem pointer_wrong1 : ¬Law { fns with pointer := fun p => dumpHex p 8 true } := fun q => by
  obtain ⟨d, _, h⟩ := q.pointer 1; have e : [49] = u8 "0x" ++ d := h; rw [show u8 "0x" = [48, 120] by decide +kernel] at e; cases e
theorem pointer_wrong2 : ¬Law { fns with pointer := fun p => puts "0x" ++ dumpHex p 8 false } := fun q => by
  obtain ⟨d, w, h⟩ := q.pointer 1; have e : bytes (puts "0x" ++ dumpHex 1 8 false) = u8 "0x" ++ d := h
  rw [flat, flat_puts] at e; have e := List.append_cancel_left e; have e : [48, 48, 48, 48, 48, 48, 48, 49] = d := e; subst e; exact absurd w.2.2.2.2 (by decide)
theorem pointer_wrong3 : ¬Law { fns with pointer := fun p => if p = 0 then puts "(nil)" else dumpPointer p } := fun q => by
  obtain ⟨d, _, h⟩ := q.pointer 0; have e : bytes (puts "(nil)") = u8 "0x" ++ d := h; rw [show u8 "0x" = [48, 120] by decide +kernel, show bytes (puts "(nil)") = [40, 110, 105, 108, 41] by decide +kernel] at e; cases e
theorem char_wrong1 : ¬Law { fns with char := fun _ => [] } := fun q => absurd (q.char 65) (by decide)
theorem char_wrong2 : ¬Law { fns with char := fun c => [[c % 128]] } := fun q => absurd (q.char 200) (by decide)
theorem char_wrong3 : ¬Law { fns with char := fun c => [[c], [10]] } := fun q => absurd (q.char 65) (by decide)

/-- What a law of the bytes says of a text of at most 500 printable characters, and of one character that is none -/
theorem ascii_plain {F : Fns} (q : Law F) (l : List Nat) (h : ∀ c ∈ l, 32 ≤ c ∧ c ≤ 126) : F.ascii (some ⟨l, true⟩) = l.take 500 :: if 500 < l.length then [u8 "..."] else [] :=
  ((q.ascii.2 ⟨l, true⟩ fun c m => by have := (h c m).2; omega).2 rfl).2 h
theorem ascii_wrong1 : ¬Law { fns with ascii := fun t => match t with | none => puts "???" | t => dumpASCII t } := fun q => by have h : [u8 "???"] = [] := q.ascii.1; cases h
theorem ascii_wrong2 : ¬Law { fns with ascii := fun t => match t with | none => [] | some t => [t.chars] } := fun q => by
  have h := ascii_plain q (List.replicate 501 97) (by decide +kernel); exact absurd (congrArg List.length h) (by decide +kernel)
theorem ascii_wrong3 : ¬Law { fns with ascii := fun t => match t with | none => [] | some t => t.chars.flatMap escape } := fun q => absurd (ascii_plain q [97, 98] (by decide)) (by decide +kernel)
theorem ascii_wrong4 : ¬Law { fns with ascii := fun t => match t with | none => [] | some t => [t.chars.take 500] ++ if 500 < t.chars.length then puts "..." else [] } := fun q => by
  obtain ⟨l, h1, h2, h3⟩ := ((q.ascii.2 ⟨[10], true⟩ (by decide)).2 rfl).1
  have h3 : [10] = l.flatten ++ [] := h3
  match l, h1 with
  | [p], _ =>
    obtain ⟨d, _, e⟩ := (((h2 0 10 p (by decide) rfl rfl).2 (by decide)).1 (by decide))
    rw [e, show u8 "\\x" = [92, 120] by decide +kernel] at h3; cases h3

def code : Code := ⟨some ⟨[97], true⟩, some ⟨[102], true⟩, fun _ => 7⟩
theorem frame_wrong1 : ¬Law { fns with frame := fun f => (0, (dumpFrame f).2) } := fun q => by
  have h : (0 : Int) = -1 := (((q.frame ⟨false, none, 0, 0⟩ nofun).2 rfl).1 rfl).1; cases h
theorem frame_wrong2 : ¬Law { fns with frame := fun f => if f.sentinel = true then (0, puts "  File ???\n") else dumpFrame f } := fun q => by
  have h := ((q.frame ⟨true, none, 0, 0⟩ nofun).1 rfl).2; exact absurd h (by decide +kernel)
theorem frame_wrong3 : ¬Law { fns with frame := fun f => match f.code with | none => (-1, puts "  File ???\n") | _ => dumpFrame f } := fun q => by
  have h := (((q.frame ⟨false, none, 0, 0⟩ nofun).2 rfl).1 rfl).2; exact absurd h (by decide +kernel)
theorem frame_wrong4 : ¬Law { fns with frame := fun f => ((dumpFrame { f with lasti := 0 }).1, (dumpFrame { f with lasti := 0 }).2) } := fun q => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := ((q.frame ⟨false, some code, -1, 0⟩ (by intro c t e; cases e; rintro (e | e) <;> cases e <;> decide)).2 rfl).2 code rfl
  have h : (0 : Int) = -1 := h (by rintro ⟨_, a, _⟩; exact absurd a (by decide)); cases h

/-- One thread at 1000 with the number 1, the name w and no frame, while garbage is collected; the same without a name -/
def m0 : Memory := ⟨fun _ => ⟨5000, 1, 0, 0, some [119]⟩, fun _ => ⟨true, none, 0, 2000⟩, fun _ => ⟨1000, true⟩, 1000, 5000⟩
def m1 : Memory := { m0 with thread := fun _ => ⟨5000, 1, 0, 0, none⟩ }
theorem sane0 : Sane m0 := fun _ _ _ h => by cases h
theorem alive0 : ¬ThreadFreed m0 1000 := fun h => absurd (freed_iff.2 h) (by decide +kernel)
theorem dead0 : ThreadFreed m0 0 := freed_iff.1 (by decide +kernel)
theorem threadFreed_wrong1 : ¬Law { fns with threadFreed := fun _ _ => 0 } := fun q => absurd ((q.threadFreed m0 0).1 dead0) (by decide)
theorem threadFreed_wrong2 : ¬Law { fns with threadFreed := fun _ _ => 1 } := fun q => absurd ((q.threadFreed m0 1000).2 alive0) (by decide)
theorem threadFreed_wrong3 : ¬Law { fns with threadFreed := fun M t => if ptrFreed t = true then 1 else if ptrFreed (M.thread t).interp = true then 1 else 0 } := fun q =>
  absurd ((q.threadFreed { m0 with thread := fun _ => ⟨5000, 0, 0, 0, none⟩ } 1000).1 (freed_iff.1 (by decide +kernel))) (by decide +kernel)
theorem interpFreed_wrong1 : ¬Law { fns with interpFreed := fun i => if i = 0 then 1 else 0 } := fun q => absurd ((q.interpFreed 1).1 (.inl (by decide))) (by decide)
theorem interpFreed_wrong2 : ¬Law { fns with interpFreed := fun _ => 1 } := fun q => absurd ((q.interpFreed 5000).2 fun h => absurd (ptr_iff.2 h) (by decide +kernel)) (by decide)
theorem interpFreed_wrong3 : ¬Law { fns with interpFreed := fun i => if i < 0xff then 1 else 0 } := fun q => absurd ((q.interpFreed 255).1 (.inl (by decide))) (by decide)

/-- What the law leaves for a thread without a frame -/
theorem tb0 {h : Bool} {o : List Nat} (q : TracebackAt m0 1000 h o) : o = (if h = true then u8 "Stack (most recent call first):\n" else []) ++ u8 "  <no Python frame>\n" := by
  obtain ⟨l, e, _, g⟩ := q; rw [e, (g alive0).1 rfl]
theorem traceback__wrong1 : ¬Law { fns with traceback_ := fun M t _ => dumpTraceback_ M t true } := fun q => absurd (tb0 (q.traceback_ m0 1000 false sane0)) (by decide +kernel)
theorem traceback__wrong2 : ¬Law { fns with traceback_ := fun M t _ => dumpTraceback_ M t false } := fun q => absurd (tb0 (q.traceback_ m0 1000 true sane0)) (by decide +kernel)
theorem traceback__wrong3 : ¬Law { fns with traceback_ := fun M t h => if (M.thread t).frame = 0 then [] else dumpTraceback_ M t h } := fun q => absurd (tb0 (q.traceback_ m0 1000 false sane0)) (by decide +kernel)
theorem traceback_wrong1 : ¬Law { fns with traceback := fun M t => (some "", dumpTraceback_ M t true) } := fun q => absurd (q.traceback m0 1000 sane0).1 (by decide)
theorem traceback_wrong2 : ¬Law { fns with traceback := fun M t => (none, dumpTraceback_ M t false) } := fun q => absurd (tb0 (q.traceback m0 1000 sane0).2) (by decide +kernel)
theorem traceback_wrong3 : ¬Law { fns with traceback := fun M t => (none, if (M.thread t).frame = 0 then [] else (dumpTraceback M t).2) } := fun q => absurd (tb0 (q.traceback m0 1000 sane0).2) (by decide +kernel)
theorem threadName_wrong1 : ¬Law { fns with threadName := fun _ _ => [] } := fun q => absurd (name_one (q.threadName m0 1000) (name_spec 1000)) (by decide +kernel)
theorem threadName_wrong2 : ¬Law { fns with threadName := fun M t => match (M.thread t).name with | none => puts " []" | _ => writeName M t } := fun q => absurd (name_one (q.threadName m1 1000) (name_spec 1000)) (by decide +kernel)
theorem threadName_wrong3 : ¬Law { fns with threadName := fun M t => match (M.thread t).name with | none => [] | some n => puts " [" ++ [n] ++ puts "]" } := fun q =>
  absurd (name_one (q.threadName { m0 with thread := fun _ => ⟨5000, 1, 0, 0, some []⟩ } 1000) (name_spec 1000)) (by decide +kernel)
theorem threadId_wrong1 : ¬Law { fns with threadId := fun M t _ => writeId M t false } := fun q => absurd (id_one (q.threadId m0 1000 true) (id_spec 1000 true)) (by decide +kernel)
theorem threadId_wrong2 : ¬Law { fns with threadId := fun M t c => writeId { M with thread := fun p => { M.thread p with name := none } } t c } := fun q => absurd (id_one (q.threadId m0 1000 true) (id_spec 1000 true)) (by decide +kernel)
theorem threadId_wrong3 : ¬Law { fns with threadId := fun M t c => (if c = true then puts "Current thread " else puts "Thread ") ++ dumpPointer (M.thread t).id ++ writeName M t ++ puts " (most recent call first):\n" } := fun q =>
  absurd (id_one (q.threadId m0 1000 true) (id_spec 1000 true)) (by decide +kernel)
theorem threadId_wrong4 : ¬Law { fns with threadId := fun M t c => (if c = true then puts "Current thread 0x" else puts "Thread 0x") ++ dumpHexadecimal (M.thread t).id 16 ++ writeName M t ++ puts " (most recent call first):\n" } := fun q =>
  absurd (id_one (q.threadId { m0 with thread := fun _ => ⟨5000, 0, 0, 0, some [119]⟩ } 1000 true) (id_spec 1000 true)) (by decide +kernel)
/-- What the law leaves for the one thread of m0, the calling one, when no thread is named and the limit is 0 -/
theorem all0 {r : Option String} {o : List Nat} (q : ThreadsAt m0 5000 0 0 r o) : r = none ∧ o = bytes (writeId m0 1000 true) ++ u8 "  Garbage-collecting\n" ++ u8 "  <no Python frame>\n" := by
  obtain ⟨_, q⟩ := q 1000 (fun h => absurd rfl h) fun _ => rfl
  obtain ⟨_, q⟩ := q fun h => alive0 h.2
  obtain ⟨_, q⟩ := q (fun h => absurd h.1 (by decide)) 5000 (fun _ => rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  obtain ⟨a, b⟩ := (q fun h => absurd (ptr_iff.2 h) (by decide +kernel)).2 (by decide)
  refine ⟨a, ?_⟩
  have b : Threads m0 1000 100 0 1000 o := b
  cases b with
  | full h => exact absurd h (by decide)
  | freed _ h => exact absurd h alive0
  | last _ _ h g _ => rw [id_one h (id_spec 1000 _), tb0 g, if_pos ⟨rfl, rfl⟩, if_neg (by decide)]; rfl
  | more _ _ _ _ h _ => exact absurd rfl h
theorem threads_wrong1 : ¬Law { fns with threads := fun M i c n => if n = 0 then (none, puts "...\n") else dumpThreads M i c n } := fun q => absurd (all0 (q.threads m0 5000 0 0 sane0)).2 (by decide +kernel)
theorem threads_wrong2 : ¬Law { fns with threads := fun M i c n => dumpThreads { M with interp := fun p => ⟨(M.interp p).head, false⟩ } i c n } := fun q => absurd (all0 (q.threads m0 5000 0 0 sane0)).2 (by decide +kernel)
theorem threads_wrong3 : ¬Law { fns with threads := fun M i c n => dumpThreads { M with this := 0 } i c n } := fun q => absurd (all0 (q.threads m0 5000 0 0 sane0)).2 (by decide +kernel)
theorem threads_wrong4 : ¬Law { fns with threads := fun M i c n => if c ≠ 0 ∧ threadFreed M c ≠ 0 then (none, []) else dumpThreads M i c n } := fun q => by
  have q := q.threads m0 5000 1 0 sane0 1 (fun _ => rfl) fun h => absurd h (by decide)
  have h := (q.1 ⟨by decide, .inl (.inl (by decide))⟩).1; exact absurd h (by decide +kernel)
def one : UInt64 → Info := fun _ => ⟨some [120], 4096, some [102], 4660⟩
theorem symbols_wrong1 : ¬Law { fns with symbols := fun _ l => symbols (fun _ => ⟨none, 0, none, 0⟩) l } := fun q => absurd (symbols_one (q.symbols one [4661]) (symbols_spec one [4661])) (by decide +kernel)
theorem symbols_wrong2 : ¬Law { fns with symbols := fun info l => symbols (fun p => { info p with addr := min p (info p).addr }) l } := fun q => absurd (symbols_one (q.symbols one [4659]) (symbols_spec one [4659])) (by decide +kernel)
theorem symbols_wrong3 : ¬Law { fns with symbols := fun info l => symbols info l.reverse } := fun q => absurd (symbols_one (q.symbols one [4661, 4662]) (symbols_spec one [4661, 4662])) (by decide +kernel)
theorem symbols_wrong4 : ¬Law { fns with symbols := fun info l => symbols (fun p => { info p with bias := 0 }) l } := fun q =>
  absurd (symbols_one (q.symbols (fun _ => ⟨some [120], 4096, none, 0⟩) [4661]) (symbols_spec _ [4661])) (by decide +kernel)
theorem stack_wrong1 : ¬Law { fns with stack := fun info l => puts "Current thread's C stack trace (most recent call first):\n" ++ symbols info l } := fun q => by
  obtain ⟨o, h, a, _⟩ := q.stack one []; rw [a rfl] at h; exact absurd h (by decide +kernel)
theorem stack_wrong2 : ¬Law { fns with stack := fun info l => dumpStack info (l.take 31) } := fun q => by
  obtain ⟨o, h, _, a⟩ := q.stack one (List.replicate 32 4661); obtain ⟨x, s, rfl⟩ := a (by decide)
  rw [symbols_one s (symbols_spec one _)] at h; exact absurd (congrArg List.length h) (by decide +kernel)
theorem stack_wrong3 : ¬Law { fns with stack := fun info l => puts "Current thread's C stack trace (most recent call first):\n" ++ (if l.length = 0 then puts "  <system returned no stack trace>\n" else symbols info l) } := fun q => by
  obtain ⟨o, h, _, a⟩ := q.stack one (List.replicate 32 4661); obtain ⟨x, s, rfl⟩ := a (by decide)
  rw [symbols_one s (symbols_spec one _)] at h; exact absurd (congrArg List.length h) (by decide +kernel)
theorem noStack_wrong1 : ¬Law { fns with noStack := [] } := fun q => absurd q.noStack (by decide +kernel)
theorem noStack_wrong2 : ¬Law { fns with noStack := dumpStack one [] } := fun q => absurd q.noStack (by decide +kernel)
theorem noStack_wrong3 : ¬Law { fns with noStack := puts "  <cannot get C stack on this system>\n" } := fun q => absurd q.noStack (by decide +kernel)
end PyLean.CoreLibs.Tbd
