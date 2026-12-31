import PyLean.CoreLibs.Tbd.Model

/-! What each of these functions of Python/traceback.c writes (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Tbd

open PyLean.CoreLibs.Osv (u8)

structure Fns where
  decimal : UInt64 → Out
  hex : UInt64 → Int → Bool → Out
  hexadecimal : UInt64 → Int → Out
  pointer : UInt64 → Out
  char : Nat → Out
  ascii : Option Text → Out
  frame : Frame → Int × Out
  threadFreed : Memory → UInt64 → Int
  interpFreed : UInt64 → Int
  traceback_ : Memory → UInt64 → Bool → Out
  traceback : Memory → UInt64 → Option String × Out
  threadName : Memory → UInt64 → Out
  threadId : Memory → UInt64 → Bool → Out
  threads : Memory → UInt64 → UInt64 → Int → Option String × Out
  symbols : (UInt64 → Info) → List UInt64 → Out
  stack : (UInt64 → Info) → List UInt64 → Out
  noStack : Out
def fns : Fns := ⟨dumpDecimal, dumpHex, dumpHexadecimal, dumpPointer, dumpChar, dumpASCII, dumpFrame, threadFreed, interpFreed, dumpTraceback_, dumpTraceback, writeName, writeId, dumpThreads, symbols, dumpStack, dumpNoStack⟩

/-- What is in the file when each write() succeeds -/
abbrev bytes (o : Out) : List Nat := o.flatten
/-- The value of a digit, 0 to 9 or a to f; the number that digits write -/
def val (c : Nat) : Nat := if c < 58 then c - 48 else c - 87
def num (b : Nat) (l : List Nat) : Nat := l.foldl (fun a c => a * b + val c) 0
def IsDigit (b c : Nat) : Prop := (48 ≤ c ∧ c < 58 ∨ 97 ≤ c ∧ c < 103) ∧ val c < b
/-- l writes v with base b in at least w digits, and in more only when it needs them. -/
def Writes (b : Nat) (v : Nat) (w : Int) (l : List Nat) : Prop := l ≠ [] ∧ (∀ c ∈ l, IsDigit b c) ∧ num b l = v ∧ w ≤ l.length ∧ (w < l.length → l.length = 1 ∨ l.head? ≠ some 48)
/-- A character as it is, or its number with 2, 4 or 8 digits -/
def EscapeAt (c : Nat) (p : List Nat) : Prop :=
  (32 ≤ c ∧ c ≤ 126 → p = [c]) ∧ (¬(32 ≤ c ∧ c ≤ 126) →
    (c ≤ 0xff → ∃ d, Writes 16 c 2 d ∧ p = u8 "\\x" ++ d) ∧ (0xff < c → c ≤ 0xffff → ∃ d, Writes 16 c 4 d ∧ p = u8 "\\u" ++ d) ∧ (0xffff < c → ∃ d, Writes 16 c 8 d ∧ p = u8 "\\U" ++ d))
/-- The first 500 characters, and "..." when there are more; a text of printable ASCII characters is written at once. -/
def AsciiAt (t : Text) (o : Out) : Prop :=
  (t.data = false → o = []) ∧ (t.data = true →
    (∃ l : List (List Nat), l.length = min 500 t.chars.length ∧ (∀ (i : Nat) c p, i < 500 → t.chars[i]? = some c → l[i]? = some p → EscapeAt c p) ∧ bytes o = l.flatten ++ (if 500 < t.chars.length then u8 "..." else [])) ∧
    ((∀ c ∈ t.chars, 32 ≤ c ∧ c ≤ 126) → o = t.chars.take 500 :: if 500 < t.chars.length then [u8 "..."] else []))
/-- A line `  File "NAME", line N in NAME`, with ??? for what is not there; the answer is 0 only when all is there. -/
def FrameAt (f : Frame) (r : Int) (o : List Nat) : Prop :=
  (f.sentinel = true → r = 0 ∧ o = []) ∧ (f.sentinel = false → (f.code = none → r = -1 ∧ o = []) ∧ ∀ c, f.code = some c →
    ∃ a b d, o = u8 "  File " ++ a ++ u8 ", line " ++ b ++ u8 " in " ++ d ++ u8 "\n" ∧
      (c.filename = none → a = u8 "???") ∧ (∀ t, c.filename = some t → ∃ p, AsciiAt t p ∧ a = 34 :: bytes p ++ [34]) ∧
      ((f.lasti < 0 ∨ c.line f.lasti < 0) → b = u8 "???") ∧ (0 ≤ f.lasti → 0 ≤ c.line f.lasti → c.line f.lasti < 2 ^ 31 → Writes 10 (c.line f.lasti).toNat 1 b) ∧
      (c.name = none → d = u8 "???") ∧ (∀ t, c.name = some t → ∃ p, AsciiAt t p ∧ d = bytes p) ∧
      ((c.filename ≠ none ∧ 0 ≤ f.lasti ∧ 0 ≤ c.line f.lasti ∧ c.name ≠ none) → r = 0) ∧ (¬(c.filename ≠ none ∧ 0 ≤ f.lasti ∧ 0 ≤ c.line f.lasti ∧ c.name ≠ none) → r = -1))
/-- NULL and the other small addresses, those at the end of the memory, and memory that the debug hooks have filled -/
def PtrFreed (p : UInt64) : Prop := p.toNat < 256 ∨ 2 ^ 64 - 256 ≤ p.toNat ∨ p = 0xCDCDCDCDCDCDCDCD ∨ p = 0xDDDDDDDDDDDDDDDD ∨ p = 0xFDFDFDFDFDFDFDFD
def IdFreed (p : UInt64) : Prop := p = 0 ∨ p.toNat = 2 ^ 64 - 1 ∨ p = 0xCDCDCDCDCDCDCDCD ∨ p = 0xDDDDDDDDDDDDDDDD ∨ p = 0xFDFDFDFDFDFDFDFD
section
variable (M : Memory)
def ThreadFreed (t : UInt64) : Prop := PtrFreed t ∨ PtrFreed (M.thread t).interp ∨ IdFreed (M.thread t).id
/-- The frames from f on, n at most, the called one first; behind the n-th nothing tells that there are more. -/
inductive Frames : Nat → UInt64 → List Nat → Prop
  | full {f} : Frames 0 f []
  | freed {n f} : PtrFreed f → Frames (n + 1) f (u8 "  <freed frame>\n")
  | invalid {n f o} : ¬PtrFreed f → FrameAt (M.frame f) (-1) o → Frames (n + 1) f (o ++ u8 "  <invalid frame>\n")
  | last {n f o} : ¬PtrFreed f → FrameAt (M.frame f) 0 o → (M.frame f).previous = 0 → Frames (n + 1) f o
  | more {n f o l} : ¬PtrFreed f → FrameAt (M.frame f) 0 o → (M.frame f).previous ≠ 0 → Frames n (M.frame f).previous l → Frames (n + 1) f (o ++ l)
def TracebackAt (t : UInt64) (header : Bool) (o : List Nat) : Prop := ∃ l, o = (if header = true then u8 "Stack (most recent call first):\n" else []) ++ l ∧
  (ThreadFreed M t → l = u8 "  <freed thread state>\n") ∧ (¬ThreadFreed M t → ((M.thread t).frame = 0 → l = u8 "  <no Python frame>\n") ∧ ((M.thread t).frame ≠ 0 → Frames M 100 (M.thread t).frame l))
def NameAt (t : UInt64) (o : List Nat) : Prop := (((M.thread t).name = none ∨ (M.thread t).name = some []) → o = []) ∧ ∀ n, (M.thread t).name = some n → n ≠ [] → o = u8 " [" ++ n ++ u8 "]"
def IdAt (t : UInt64) (current : Bool) (o : List Nat) : Prop := ∃ d n, Writes 16 (M.thread t).id.toNat 16 d ∧ (IdFreed (M.thread t).id → n = []) ∧ (¬IdFreed (M.thread t).id → NameAt M t n) ∧
  o = (if current = true then u8 "Current thread 0x" else u8 "Thread 0x") ++ d ++ n ++ u8 " (most recent call first):\n"
/-- The threads from t on, at most max of them, the first of these with the number n; an empty line stands between two. -/
inductive Threads (cur : UInt64) (max : Int) : Nat → UInt64 → List Nat → Prop
  | full {n : Nat} {t} : max ≤ n → Threads cur max n t (u8 "...\n")
  | freed {n : Nat} {t} : n < max → ThreadFreed M t → Threads cur max n t (u8 "<freed thread state>\n")
  | last {n : Nat} {t a b} : n < max → ¬ThreadFreed M t → IdAt M t (t = cur) a → TracebackAt M t false b → (M.thread t).next = 0 →
      Threads cur max n t (a ++ (if t = cur ∧ (M.interp (M.thread t).interp).collecting = true then u8 "  Garbage-collecting\n" else []) ++ b)
  | more {n : Nat} {t a b l} : n < max → ¬ThreadFreed M t → IdAt M t (t = cur) a → TracebackAt M t false b → (M.thread t).next ≠ 0 → Threads cur max (n + 1) (M.thread t).next l →
      Threads cur max n t (a ++ (if t = cur ∧ (M.interp (M.thread t).interp).collecting = true then u8 "  Garbage-collecting\n" else []) ++ b ++ u8 "\n" ++ l)
def ThreadsAt (interp current : UInt64) (max : Int) (r : Option String) (o : List Nat) : Prop :=
  let fails (m : String) := r = some m ∧ o = []
  ∀ cur, (current ≠ 0 → cur = current) → (current = 0 → cur = M.this) →
    (cur ≠ 0 ∧ ThreadFreed M cur → fails "tstate is freed") ∧ (¬(cur ≠ 0 ∧ ThreadFreed M cur) →
      (interp = 0 ∧ cur = 0 ∧ M.main = 0 → fails "unable to get the interpreter state") ∧ (¬(interp = 0 ∧ cur = 0 ∧ M.main = 0) →
        ∀ i, (interp ≠ 0 → i = interp) → (interp = 0 → cur ≠ 0 → i = (M.thread cur).interp) → (interp = 0 → cur = 0 → i = M.main) →
          (PtrFreed i → fails "interp is freed") ∧ (¬PtrFreed i → ((M.interp i).head = 0 → fails "unable to get the thread head state") ∧
            ((M.interp i).head ≠ 0 → r = none ∧ Threads M cur (if max = 0 then 100 else max) 0 (M.interp i).head o))))
end
def PointerAt (p : UInt64) (o : List Nat) : Prop := ∃ d, Writes 16 p.toNat 1 d ∧ o = u8 "0x" ++ d
/-- The file, the symbol with the distance from it, and the address -/
def SymbolAt (p : UInt64) (i : Info) (o : List Nat) : Prop := ∃ a, PointerAt p a ∧
  ((i.file = none ∨ i.file = some []) → o = u8 "  Binary file '<unknown>' [" ++ a ++ u8 "]\n") ∧
  ∀ f, i.file = some f → f ≠ [] →
    (i.sym = none ∧ i.bias = 0 → o = u8 "  Binary file \"" ++ f ++ u8 "\" [" ++ a ++ u8 "]\n") ∧
    (¬(i.sym = none ∧ i.bias = 0) → ∀ from_ : UInt64, (i.sym = none → from_ = i.bias) → (i.sym ≠ none → from_ = i.addr) →
      ∃ d, (from_.toNat ≤ p.toNat → Writes 16 (p.toNat - from_.toNat) 1 d) ∧ (p.toNat < from_.toNat → Writes 16 (from_.toNat - p.toNat) 1 d) ∧
        o = u8 "  Binary file \"" ++ f ++ u8 "\", at " ++ i.sym.getD [] ++ (if from_.toNat ≤ p.toNat then u8 "+" else u8 "-") ++ u8 "0x" ++ d ++ u8 " [" ++ a ++ u8 "]\n")
def SymbolsAt (info : UInt64 → Info) (l : List UInt64) (o : List Nat) : Prop := ∃ q : List (List Nat), q.length = l.length ∧ o = q.flatten ∧ ∀ (k : Nat) p x, l[k]? = some p → q[k]? = some x → SymbolAt p (info p) x

/-- Each str of a code object has code points of Unicode only, as each str has. -/
def Sane (M : Memory) : Prop := ∀ a c t, (M.frame a).code = some c → c.filename = some t ∨ c.name = some t → ∀ x ∈ t.chars, x < 0x110000
/-- One field for each function -/
structure Law (F : Fns) : Prop where
  decimal : ∀ v, ∃ d, F.decimal v = [d] ∧ Writes 10 v.toNat 1 d
  hex : ∀ v w, (∃ d, F.hex v w false = [d] ∧ Writes 16 v.toNat (min w 16) d) ∧ ∃ d, F.hex v w true = [d] ∧ Writes 16 v.toNat 1 d
  hexadecimal : ∀ v w, ∃ d, F.hexadecimal v w = [d] ∧ Writes 16 v.toNat (min w 16) d
  pointer : ∀ p, PointerAt p (bytes (F.pointer p))
  char : ∀ c, F.char c = [[c]]
  ascii : F.ascii none = [] ∧ ∀ t, (∀ c ∈ t.chars, c < 0x110000) → AsciiAt t (F.ascii (some t))
  frame : ∀ f, (∀ c t, f.code = some c → c.filename = some t ∨ c.name = some t → ∀ x ∈ t.chars, x < 0x110000) → FrameAt f (F.frame f).1 (bytes (F.frame f).2)
  threadFreed : ∀ M t, (ThreadFreed M t → F.threadFreed M t = 1) ∧ (¬ThreadFreed M t → F.threadFreed M t = 0)
  interpFreed : ∀ i, (PtrFreed i → F.interpFreed i = 1) ∧ (¬PtrFreed i → F.interpFreed i = 0)
  traceback_ : ∀ M t h, Sane M → TracebackAt M t h (bytes (F.traceback_ M t h))
  traceback : ∀ M t, Sane M → (F.traceback M t).1 = none ∧ TracebackAt M t true (bytes (F.traceback M t).2)
  threadName : ∀ M t, NameAt M t (bytes (F.threadName M t))
  threadId : ∀ M t c, IdAt M t c (bytes (F.threadId M t c))
  threads : ∀ M i c n, Sane M → ThreadsAt M i c n (F.threads M i c n).1 (bytes (F.threads M i c n).2)
  symbols : ∀ info l, SymbolsAt info l (bytes (F.symbols info l))
  stack : ∀ info l, ∃ o, bytes (F.stack info l) = u8 "Current thread's C stack trace (most recent call first):\n" ++ o ∧ (l = [] → o = u8 "  <system returned no stack trace>\n") ∧
    (l ≠ [] → ∃ q, SymbolsAt info l q ∧ o = q ++ if l.length = 32 then u8 "  <truncated rest of calls>\n" else [])
  noStack : bytes F.noStack = u8 "Current thread's C stack trace (most recent call first):\n  <cannot get C stack on this system>\n"
end PyLean.CoreLibs.Tbd
