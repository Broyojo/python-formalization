import PyLean.CoreLibs.Osv.Model

/-! Python/traceback.c, CPython 3.15.2, as it is written: what faulthandler and a fatal error write about threads, frames and the C stack.
Each function gives the calls of _Py_write_noraise() in their order, a list of bytes for each: what this call answers is not looked at. -/

namespace PyLean.CoreLibs.Tbd

open PyLean.CoreLibs.Osv (u8)

abbrev Out := List (List Nat)
/-- PUTS() (:54) -/
def puts (s : String) : Out := [u8 s]
/-- _Py_DumpDecimal() (:829-849); a size_t has 64 bits and at most 20 digits. -/
def dumpDecimal (v : UInt64) : Out := [go 20 v.toNat []]
where go : Nat → Nat → List Nat → List Nat
  | 0, _, l => l
  | k + 1, v, l => let l := (48 + v % 10) :: l; if v / 10 ≠ 0 then go k (v / 10) l else l
/-- Py_hexdigits -/
def hexDigit (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n
/-- The first loop of dump_hexadecimal() (:863-871), with k places left in the buffer -/
def hexLoop (width : Int) : Nat → Nat → List Nat → List Nat
  | 0, _, l => l
  | k + 1, v, l => let l := hexDigit (v % 16) :: l; if l.length < width ∨ v / 16 ≠ 0 then hexLoop width k (v / 16) l else l
/-- The second one (:874-879) -/
def strip : List Nat → List Nat
  | 48 :: c :: l => strip (c :: l)
  | l => l
/-- dump_hexadecimal() (:853-882) -/
def dumpHex (v : UInt64) (width : Int) (zeros : Bool) : Out :=
  let l := hexLoop (if width > 16 then 16 else width) 16 v.toNat []
  [if zeros then strip l else l]
/-- _Py_DumpHexadecimal() (:884-888) -/
def dumpHexadecimal (v : UInt64) (width : Int) : Out := dumpHex v width false
/-- dump_pointer() (:891-896) -/
def dumpPointer (p : UInt64) : Out := puts "0x" ++ dumpHex p 8 true
/-- dump_char() (:899-904) -/
def dumpChar (c : Nat) : Out := [[c]]
/-- A str: its code points; whether it has data, which only an old kind of str can lack -/
structure Text where
  chars : List Nat
  data : Bool := true
  deriving DecidableEq
def Text.ascii (t : Text) : Bool := t.chars.all (· < 128)
/-- :961-979 -/
def escape (c : Nat) : Out :=
  if 32 ≤ c ∧ c ≤ 126 then dumpChar c
  else if c ≤ 0xff then puts "\\x" ++ dumpHexadecimal (.ofNat c) 2
  else if c ≤ 0xffff then puts "\\u" ++ dumpHexadecimal (.ofNat c) 4
  else puts "\\U" ++ dumpHexadecimal (.ofNat c) 8
/-- _Py_DumpASCII() (:906-985), for an object that is no str: `none` -/
def dumpASCII : Option Text → Out
  | none => []
  | some t => if t.data = false then [] else
    let l := t.chars.take (if 500 < t.chars.length then 500 else t.chars.length)
    (if t.ascii = true ∧ l.all (fun c => 32 ≤ c ∧ c ≤ 126) = true then [l] else l.flatMap escape) ++ (if 500 < t.chars.length then puts "..." else [])
/-- A code object: co_filename and co_name, `none` for NULL and for an object that is no str, and the line that _PyCode_SafeAddr2Line() gives for a place, -1 for none -/
structure Code where
  filename : Option Text
  name : Option Text
  line : Int → Int
/-- A frame of the interpreter: whether it is one of the C code, what _PyFrame_SafeGetCode() and _PyFrame_SafeGetLasti() give, and the address of the one that called it -/
structure Frame where
  sentinel : Bool := false
  code : Option Code
  lasti : Int
  previous : UInt64
/-- dump_frame() (:1039-1090) -/
def dumpFrame (f : Frame) : Int × Out := if f.sentinel = true then (0, []) else match f.code with
  | none => (-1, [])
  | some c =>
    let (r1, a) := match c.filename with | some t => ((0 : Int), puts "\"" ++ dumpASCII (some t) ++ puts "\"") | none => (-1, puts "???")
    let n := if 0 ≤ f.lasti then c.line f.lasti else -1
    let (r2, b) := if 0 ≤ n then (r1, dumpDecimal (.ofNat n.toNat)) else (-1, puts "???")
    let (r3, d) := match c.name with | some t => (r2, dumpASCII (some t)) | none => (-1, puts "???")
    (r3, puts "  File " ++ a ++ puts ", line " ++ b ++ puts " in " ++ d ++ puts "\n")
/-- A thread: its interpreter, its number, its frame, the next thread, and the name that pthread_getname_np() gives, `none` when that fails -/
structure Thread where
  interp : UInt64
  id : UInt64
  frame : UInt64
  next : UInt64
  name : Option (List Nat)
/-- An interpreter: its first thread, and whether it collects garbage -/
structure Interp where
  head : UInt64
  collecting : Bool
/-- What is at each address; the answers of PyGILState_GetThisThreadState() and of _PyGILState_GetInterpreterStateUnsafe() -/
structure Memory where
  thread : UInt64 → Thread
  frame : UInt64 → Frame
  interp : UInt64 → Interp
  this : UInt64
  main : UInt64
/-- _PyMem_IsPtrFreed(), _PyMem_IsULongFreed() (Include/internal/pycore_pymem.h:53-92) -/
def ptrFreed (p : UInt64) : Bool := p ≤ 0xff || p = 0xCDCDCDCDCDCDCDCD || p = 0xDDDDDDDDDDDDDDDD || p = 0xFDFDFDFDFDFDFDFD || p ≥ 0xFFFFFFFFFFFFFF00
def ulongFreed (p : UInt64) : Bool := p = 0 || p = 0xCDCDCDCDCDCDCDCD || p = 0xDDDDDDDDDDDDDDDD || p = 0xFDFDFDFDFDFDFDFD || p = 0xFFFFFFFFFFFFFFFF
section
variable (M : Memory)
/-- tstate_is_freed() (:1092-1105), interp_is_freed() (:1108-1112) -/
def threadFreed (t : UInt64) : Int := if ptrFreed t = true then 1 else if ptrFreed (M.thread t).interp = true then 1 else if ulongFreed (M.thread t).id = true then 1 else 0
def interpFreed (i : UInt64) : Int := if ptrFreed i = true then 1 else 0
/-- The loop of dump_traceback() (:1133-1162), with k turns to come; the text "plus N frames" cannot come, because depth grows by one. -/
def framesLoop : Nat → UInt64 → Nat → Out
  | 0, _, _ => []
  | k + 1, f, depth =>
    if 100 ≤ depth then (if 100 < depth then puts "plus " ++ dumpDecimal (.ofNat depth) ++ puts " frames\n" else [])
    else if ptrFreed f = true then puts "  <freed frame>\n"
    else
      let (r, o) := dumpFrame (M.frame f)
      if r < 0 then o ++ puts "  <invalid frame>\n"
      else if (M.frame f).previous = 0 then o else o ++ framesLoop k (M.frame f).previous (depth + 1)
/-- dump_traceback() (:1115-1163) -/
def dumpTraceback_ (t : UInt64) (header : Bool) : Out :=
  (if header = true then puts "Stack (most recent call first):\n" else []) ++
  (if threadFreed M t ≠ 0 then puts "  <freed thread state>\n"
   else if (M.thread t).frame = 0 then puts "  <no Python frame>\n" else framesLoop M 101 (M.thread t).frame 0)
/-- PyUnstable_DumpTraceback() (:1171-1176): the message is NULL. -/
def dumpTraceback (t : UInt64) : Option String × Out := (none, dumpTraceback_ M t true)
/-- write_thread_name() (:1191-1236), on Linux -/
def writeName (t : UInt64) : Out := match (M.thread t).name with
  | none => []
  | some n => if n.length ≠ 0 then puts " [" ++ [n] ++ puts "]" else []
/-- write_thread_id() (:1244-1260) -/
def writeId (t : UInt64) (current : Bool) : Out :=
  (if current = true then puts "Current thread 0x" else puts "Thread 0x") ++ dumpHexadecimal (M.thread t).id 16 ++
  (if ulongFreed (M.thread t).id = false then writeName M t else []) ++ puts " (most recent call first):\n"
/-- The loop of PyUnstable_DumpTracebackThreads() (:1319-1345) -/
def threadsLoop (cur : UInt64) (max : Int) : Nat → UInt64 → Nat → Out
  | 0, _, _ => []
  | k + 1, t, n =>
    (if n ≠ 0 then puts "\n" else []) ++
    (if max ≤ n then puts "...\n"
     else if threadFreed M t ≠ 0 then puts "<freed thread state>\n"
     else writeId M t (t = cur) ++ (if t = cur ∧ (M.interp (M.thread t).interp).collecting = true then puts "  Garbage-collecting\n" else []) ++ dumpTraceback_ M t false ++
       (if (M.thread t).next ≠ 0 then threadsLoop cur max k (M.thread t).next (n + 1) else []))
/-- PyUnstable_DumpTracebackThreads() (:1268-1348): the message, or NULL -/
def dumpThreads (interp current : UInt64) (max : Int) : Option String × Out :=
  let max := if max = 0 then 100 else max
  let current := if current = 0 then M.this else current
  if current ≠ 0 ∧ threadFreed M current ≠ 0 then (some "tstate is freed", [])
  else
    let go (i : UInt64) : Option String × Out :=
      if interpFreed i ≠ 0 then (some "interp is freed", [])
      else if (M.interp i).head = 0 then (some "unable to get the thread head state", [])
      else (none, threadsLoop M current max (max.toNat + 1) (M.interp i).head 0)
    if interp = 0 then (if current = 0 then (if M.main = 0 then (some "unable to get the interpreter state", []) else go M.main) else go (M.thread current).interp) else go interp
end
/-- What dladdr1() tells of an address: the file, `none` for NULL or a failure, the difference between the file and the memory, the symbol, and the address of that -/
structure Info where
  file : Option (List Nat)
  bias : UInt64
  sym : Option (List Nat)
  addr : UInt64
/-- _Py_backtrace_symbols_fd() (:1352-1423), one turn of its second loop, with what the first one has found -/
def symbol (p : UInt64) (i : Info) : Out := match i.file with
  | none => puts "  Binary file '<unknown>' [" ++ dumpPointer p ++ puts "]\n"
  | some [] => puts "  Binary file '<unknown>' [" ++ dumpPointer p ++ puts "]\n"
  | some f =>
    let addr := if i.sym = none then i.bias else i.addr
    if i.sym = none ∧ addr = 0 then puts "  Binary file \"" ++ [f] ++ puts "\" [" ++ dumpPointer p ++ puts "]\n"
    else
      let (sign, off) := if addr ≤ p then (43, p - addr) else (45, addr - p)
      puts "  Binary file \"" ++ [f] ++ puts "\", at " ++ [i.sym.getD []] ++ dumpChar sign ++ puts "0x" ++ dumpHex off 8 true ++ puts " [" ++ dumpPointer p ++ puts "]\n"
def symbols (info : UInt64 → Info) (l : List UInt64) : Out := l.flatMap fun p => symbol p (info p)
/-- _Py_DumpStack() (:1425-1444), when the C compiler has backtrace(); stack is its answer, at most 32 addresses. -/
def dumpStack (info : UInt64 → Info) (stack : List UInt64) : Out :=
  puts "Current thread's C stack trace (most recent call first):\n" ++
  (if stack.length = 0 then puts "  <system returned no stack trace>\n" else symbols info stack ++ if stack.length = 32 then puts "  <truncated rest of calls>\n" else [])
/-- _Py_DumpStack() (:1446-1451), when it has none -/
def dumpNoStack : Out := puts "Current thread's C stack trace (most recent call first):\n" ++ puts "  <cannot get C stack on this system>\n"
end PyLean.CoreLibs.Tbd
