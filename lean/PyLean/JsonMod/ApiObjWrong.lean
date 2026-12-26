import PyLean.JsonMod.ApiObjLaws

/-!
Wrong functions, each refuted by the statement of the body it is a wrong version of, in the world `itape`.
-/

namespace PyLean.JsonMod.ApiObj

open PyLean PyLean.JsonMod PyLean.JsonMod.DecObj

section

local instance {ε β : Type} [DecidableEq ε] [DecidableEq β] : DecidableEq (Except ε β)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

abbrev T : IWorld St TV := itape 4300 fun _ => none
def on (t : List Act) : St := ⟨t, []⟩
abbrev N (n : Nat) : TV := .ext n
/-- The options of `dumps()`, and with a class. -/
def d0 : DumpArgs TV := dumpDefaults T
def dc : DumpArgs TV := { d0 with cls := N 9 }
def l0 : LoadArgs TV := loadDefaults T

/-! ### `dumps` -/

/-- `sort_keys` does not reach the encoder. -/
def dumpsW1 (σ O : Type) (W : IWorld σ O) (x : O) (a : DumpArgs O) : JM σ O O := dumps W x { a with sortKeys := W.glob "False" }
/-- `cls` is ignored. -/
def dumpsW2 (σ O : Type) (W : IWorld σ O) (x : O) (a : DumpArgs O) : JM σ O O := dumps W x { a with cls := W.none }
/-- `separators` goes to `default` and back. -/
def dumpsW3 (σ O : Type) (W : IWorld σ O) (x : O) (a : DumpArgs O) : JM σ O O :=
  dumps W x { a with separators := a.default, default := a.separators }
/-- The other keywords are dropped. -/
def dumpsW4 (σ O : Type) (W : IWorld σ O) (x : O) (a : DumpArgs O) : JM σ O O := dumps W x { a with kw := [] }
/-- `if separators` instead of `separators is None`: an object that is false is taken for `None`. -/
def dumpsW5 (σ O : Type) (W : IWorld σ O) (x : O) (a : DumpArgs O) : JM σ O O := do
  let b ← W.truth a.separators
  dumps W x { a with separators := if b then a.separators else W.none }
/-- The options are never asked for their truth: always a new encoder. -/
def dumpsW6 (σ O : Type) (W : IWorld σ O) (x : O) (a : DumpArgs O) : JM σ O O := do
  let e ← W.call (if W.isNone a.cls = true then W.glob "JSONEncoder" else a.cls) [] ([("skipkeys", a.skipkeys),
    ("ensure_ascii", a.ensureAscii), ("check_circular", a.checkCircular), ("allow_nan", a.allowNan), ("indent", a.indent),
    ("separators", a.separators), ("default", a.default), ("sort_keys", a.sortKeys)] ++ a.kw)
  let m ← W.getattr e "encode"
  W.call m [x] []

def ds : St := on [.ret (N 1), .ret (N 2), .ret (N 3), .ret (N 4)]

theorem dumpsW1_refuted : ¬DumpsIs dumpsW1 := fun h =>
  absurd (dumps_unique h T (N 0) { dc with sortKeys := .bool true } ds) (by decide +kernel)
theorem dumpsW2_refuted : ¬DumpsIs dumpsW2 := fun h => absurd (dumps_unique h T (N 0) dc ds) (by decide +kernel)
theorem dumpsW3_refuted : ¬DumpsIs dumpsW3 := fun h =>
  absurd (dumps_unique h T (N 0) { dc with default := N 5 } ds) (by decide +kernel)
theorem dumpsW4_refuted : ¬DumpsIs dumpsW4 := fun h =>
  absurd (dumps_unique h T (N 0) { d0 with kw := [("x", N 5)] } ds) (by decide +kernel)
theorem dumpsW5_refuted : ¬DumpsIs dumpsW5 := fun h =>
  absurd (dumps_unique h T (N 0) { d0 with separators := .str [] } ds) (by decide +kernel)
theorem dumpsW6_refuted : ¬DumpsIs dumpsW6 := fun h => absurd (dumps_unique h T (N 0) d0 ds) (by decide +kernel)

/-! ### `dump` -/

/-- `fp.write` is read once, before the loop. -/
def dumpW1 (σ O : Type) (W : IWorld σ O) (fuel : Nat) (x fp : O) (a : DumpArgs O) : JM σ O Unit := do
  let r ← encodeVia W "iterencode" x a
  let it ← W.iter r
  let m ← W.getattr fp "write"
  writeLoop { W with getattr := fun _ _ => pure m } fp it fuel
/-- An exception of the writing or of the iterator ends the loop in silence. -/
def dumpW2 (σ O : Type) (W : IWorld σ O) (fuel : Nat) (x fp : O) (a : DumpArgs O) : JM σ O Unit := do
  let r ← encodeVia W "iterencode" x a
  let it ← W.iter r
  fun s => (.ok (), (writeLoop W fp it fuel s).2)
/-- The whole text is written in one call. -/
def dumpW3 (σ O : Type) (W : IWorld σ O) (_ : Nat) (x fp : O) (a : DumpArgs O) : JM σ O Unit := do
  let r ← dumps W x a
  let m ← W.getattr fp "write"
  let _ ← W.call m [r] []
/-- Nothing is written. -/
def dumpW4 (σ O : Type) (W : IWorld σ O) (_ : Nat) (x _ : O) (a : DumpArgs O) : JM σ O Unit := do
  let r ← encodeVia W "iterencode" x a
  let _ ← W.iter r
/-- `skipkeys` does not reach the encoder. -/
def dumpW5 (σ O : Type) (W : IWorld σ O) (fuel : Nat) (x fp : O) (a : DumpArgs O) : JM σ O Unit :=
  dump W fuel x fp { a with skipkeys := W.glob "False" }

/-- Two chunks, and a third that fails. -/
def ws : St := on [.ret (N 1), .ret (N 2), .ret (N 3), .ret (.str [97]), .ret (N 4), .ret .none, .ret (.str [98]), .ret (N 5),
  .ret .none, .err 7]

theorem dumpW1_refuted : ¬DumpIs dumpW1 := fun h => absurd (dump_unique h T 9 (N 0) (N 8) d0 ws) (by decide +kernel)
theorem dumpW2_refuted : ¬DumpIs dumpW2 := fun h => absurd (dump_unique h T 9 (N 0) (N 8) d0 ws) (by decide +kernel)
theorem dumpW3_refuted : ¬DumpIs dumpW3 := fun h => absurd (dump_unique h T 9 (N 0) (N 8) d0 ws) (by decide +kernel)
theorem dumpW4_refuted : ¬DumpIs dumpW4 := fun h => absurd (dump_unique h T 9 (N 0) (N 8) d0 ws) (by decide +kernel)
theorem dumpW5_refuted : ¬DumpIs dumpW5 := fun h =>
  absurd (dump_unique h T 9 (N 0) (N 8) { dc with skipkeys := .int 1 } ws) (by decide +kernel)

/-! ### `detect_encoding` -/

/-- `b[2]` alone decides between UTF-16-LE and UTF-32-LE. -/
def detectW1 (σ O : Type) (W : IWorld σ O) (b : O) : JM σ O O :=
  detect { W with item := fun o i => if i = 3 then pure (W.int 0) else W.item o i } b
/-- The BOMs of UTF-16 are looked for first. -/
def detectW2 (σ O : Type) (W : IWorld σ O) (b : O) : JM σ O O := do
  let m ← W.getattr b "startswith"
  let t ← callTruth W m [W.tuple [W.bytes bomU16Be, W.bytes bomU16Le]]
  if t = true then pure (W.text (cs "utf-16")) else detect W b
/-- Always UTF-8. -/
def detectW3 (σ O : Type) (W : IWorld σ O) (_ : O) : JM σ O O := pure (W.text (cs "utf-8"))
/-- Three bytes are treated as two. -/
def detectW4 (σ O : Type) (W : IWorld σ O) (b : O) : JM σ O O :=
  detect { W with len := fun o => do let n ← W.len o; pure (if n = 3 then 2 else n) } b

theorem detectW1_refuted : ¬DetectIs detectW1 := fun h =>
  absurd (detect_unique h T (bytesTV [34, 0, 0, 1]) (on [])) (by decide +kernel)
theorem detectW2_refuted : ¬DetectIs detectW2 := fun h =>
  absurd (detect_unique h T (bytesTV [0xff, 0xfe, 0, 0]) (on [])) (by decide +kernel)
theorem detectW3_refuted : ¬DetectIs detectW3 := fun h =>
  absurd (detect_unique h T (bytesTV [0, 0]) (on [])) (by decide +kernel)
theorem detectW4_refuted : ¬DetectIs detectW4 := fun h =>
  absurd (detect_unique h T (bytesTV [0, 0, 0]) (on [])) (by decide +kernel)

/-! ### `loads` -/

/-- `object_hook` is dropped. -/
def loadsW1 (σ O : Type) (W : IWorld σ O) (x : O) (a : LoadArgs O) : JM σ O O := loads W x { a with objectHook := W.none }
/-- `parse_int` and `parse_float` are swapped. -/
def loadsW2 (σ O : Type) (W : IWorld σ O) (x : O) (a : LoadArgs O) : JM σ O O :=
  loads W x { a with parseInt := a.parseFloat, parseFloat := a.parseInt }
/-- `cls` is ignored. -/
def loadsW3 (σ O : Type) (W : IWorld σ O) (x : O) (a : LoadArgs O) : JM σ O O := loads W x { a with cls := W.none }
/-- `bytes` are always UTF-8. -/
def loadsW4 (σ O : Type) (W : IWorld σ O) (x : O) (a : LoadArgs O) : JM σ O O := do
  let isStr ← W.isinstance x (W.glob "str")
  if isStr = true then loads W x a else do
  let m ← W.getattr x "decode"
  let s ← W.call m [W.text (cs "utf-8"), W.text (cs "surrogatepass")] []
  decodeVia W s a
/-- `bytes` are decoded without `'surrogatepass'`. -/
def loadsW5 (σ O : Type) (W : IWorld σ O) (x : O) (a : LoadArgs O) : JM σ O O := do
  let isStr ← W.isinstance x (W.glob "str")
  if isStr = true then loads W x a else do
  let isBytes ← W.isinstance x (W.tuple [W.glob "bytes", W.glob "bytearray"])
  if isBytes = false then loads W x a else do
  let m ← W.getattr x "decode"
  let enc ← detect W x
  let s ← W.call m [enc] []
  decodeVia W s a
/-- The keywords are dropped. -/
def loadsW6 (σ O : Type) (W : IWorld σ O) (x : O) (a : LoadArgs O) : JM σ O O := loads W x { a with kw := [] }

def lx : TV := .str [49]
def lb : TV := N 6

theorem loadsW1_refuted : ¬LoadsIs loadsW1 := fun h =>
  absurd (loads_unique h T lx { l0 with objectHook := N 5 } ds) (by decide +kernel)
theorem loadsW2_refuted : ¬LoadsIs loadsW2 := fun h =>
  absurd (loads_unique h T lx { l0 with parseInt := N 5 } ds) (by decide +kernel)
theorem loadsW3_refuted : ¬LoadsIs loadsW3 := fun h =>
  absurd (loads_unique h T lx { l0 with cls := N 5 } ds) (by decide +kernel)
theorem loadsW4_refuted : ¬LoadsIs loadsW4 := fun h =>
  absurd (loads_unique h T (bytesTV [49, 0]) l0 ds) (by decide +kernel)
theorem loadsW5_refuted : ¬LoadsIs loadsW5 := fun h =>
  absurd (loads_unique h T lb l0 (on [.ret (.bool false), .ret (.bool true), .ret (N 1), .ret (N 2), .ret (.bool true),
    .ret lx])) (by decide +kernel)
theorem loadsW6_refuted : ¬LoadsIs loadsW6 := fun h =>
  absurd (loads_unique h T lx { l0 with kw := [("strict", .bool false)] } ds) (by decide +kernel)

/-! ### `load` -/

/-- `cls` does not reach `loads`. -/
def loadW1 (σ O : Type) (W : IWorld σ O) (fp : O) (a : LoadArgs O) : JM σ O O := load W fp { a with cls := W.none }
/-- `fp` itself is the document. -/
def loadW2 (σ O : Type) (W : IWorld σ O) (fp : O) (a : LoadArgs O) : JM σ O O :=
  load { W with getattr := fun _ _ => pure fp, call := fun f x k => if k.isEmpty then pure f else W.call f x k } fp a
/-- `fp.read` is called twice. -/
def loadW3 (σ O : Type) (W : IWorld σ O) (fp : O) (a : LoadArgs O) : JM σ O O := do
  let m ← W.getattr fp "read"
  let _ ← W.call m [] []
  load W fp a
/-- The other keywords are dropped. -/
def loadW4 (σ O : Type) (W : IWorld σ O) (fp : O) (a : LoadArgs O) : JM σ O O := load W fp { a with kw := [] }

theorem loadW1_refuted : ¬LoadIs loadW1 := fun h =>
  absurd (load_unique h T (N 0) { l0 with cls := N 5 } ds) (by decide +kernel)
theorem loadW2_refuted : ¬LoadIs loadW2 := fun h => absurd (load_unique h T (N 0) l0 ds) (by decide +kernel)
theorem loadW3_refuted : ¬LoadIs loadW3 := fun h => absurd (load_unique h T (N 0) l0 ds) (by decide +kernel)
theorem loadW4_refuted : ¬LoadIs loadW4 := fun h =>
  absurd (load_unique h T (N 0) { l0 with kw := [("strict", .bool false)] } ds) (by decide +kernel)

end

end PyLean.JsonMod.ApiObj
