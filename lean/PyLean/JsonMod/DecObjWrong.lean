import PyLean.JsonMod.DecObjTape

/-!
Wrong functions, each refuted by the statement of the body it is a wrong version of, in the world `tape`.
-/

namespace PyLean.JsonMod.DecObj

open PyLean PyLean.JsonMod

section
variable {σ O : Type}

local instance {ε β : Type} [DecidableEq ε] [DecidableEq β] : DecidableEq (Except ε β)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

abbrev T : JWorld St TV := tape 4300
def on (t : List Act) : St := ⟨t, []⟩
abbrev N (n : Nat) : TV := .ext n

/-! ### `JSONDecodeError.__init__` -/

/-- `__init__` with another way to count and to search. -/
def jdeInitWith (line col : PStr → Option Int → Int) (W : JWorld σ O) (self msg : O) (doc : PStr) (pos : O) : JM σ O O := do
  let e ← sliceEnd W pos
  let lineno := line doc e
  let e ← sliceEnd W pos
  let colno ← subInt W pos (col doc e)
  let m ← W.str msg
  let l ← lift (W.decInt lineno)
  let c ← percentD W 3 colno
  let p ← percentD W 4 pos
  W.valueErrorInit self (m ++ cs ": line " ++ l ++ cs " column " ++ c ++ cs " (char " ++ p ++ cs ")")
  W.setattr self "msg" msg
  W.setattr self "doc" (W.text doc)
  W.setattr self "pos" pos
  W.setattr self "lineno" (W.int lineno)
  W.setattr self "colno" colno
  return W.none

/-- The line is always 1 and the column always 1. -/
def jdeInitW1 (W : JWorld σ O) (self msg : O) (doc : PStr) (pos : O) : JM σ O O :=
  jdeInitWith (fun _ _ => 1) (fun _ => fun | some i => i - 1 | none => 0) W self msg doc pos
/-- The newlines of the whole document are counted. -/
def jdeInitW2 (W : JWorld σ O) (self msg : O) (doc : PStr) (pos : O) : JM σ O O :=
  jdeInitWith (fun d _ => countTo d none + 1) rfindTo W self msg doc pos
/-- The last newline of the whole document is used. -/
def jdeInitW3 (W : JWorld σ O) (self msg : O) (doc : PStr) (pos : O) : JM σ O O :=
  jdeInitWith (fun d e => countTo d e + 1) (fun d _ => rfindTo d none) W self msg doc pos
/-- `None` as a position is position 0. -/
def jdeInitW4 (W : JWorld σ O) (self msg : O) (doc : PStr) (pos : O) : JM σ O O :=
  jdeInit W self msg doc (if W.isNone pos then W.int 0 else pos)

theorem jdeInitW1_refuted : ¬JdeInitIs jdeInitW1 := fun h =>
  absurd (jdeInit_unique h T (N 0) (.str (cs "m")) (cs "a\nbc") (.int 3) (on [])) (by decide +kernel)
theorem jdeInitW2_refuted : ¬JdeInitIs jdeInitW2 := fun h =>
  absurd (jdeInit_unique h T (N 0) (.str (cs "m")) (cs "a\nb\n") (.int 2) (on [])) (by decide +kernel)
theorem jdeInitW3_refuted : ¬JdeInitIs jdeInitW3 := fun h =>
  absurd (jdeInit_unique h T (N 0) (.str (cs "m")) (cs "a\nb\n") (.int 2) (on [])) (by decide +kernel)
theorem jdeInitW4_refuted : ¬JdeInitIs jdeInitW4 := fun h =>
  absurd (jdeInit_unique h T (N 0) (.str (cs "m")) (cs "a") .none (on [])) (by decide +kernel)

/-! ### `JSONDecodeError.__reduce__` -/

/-- Always the class `JSONDecodeError`. -/
def jdeReduceW1 (W : JWorld σ O) (self : O) : JM σ O (O × O × O × O) := do
  let (_, m, d, p) ← jdeReduce W self
  return (W.glob "JSONDecodeError", m, d, p)
/-- The text of the error instead of its message. -/
def jdeReduceW2 (W : JWorld σ O) (self : O) : JM σ O (O × O × O × O) := do
  let c ← W.getattr self "__class__"
  let m ← W.getattr self "args"
  let d ← W.getattr self "doc"
  let p ← W.getattr self "pos"
  return (c, m, d, p)
/-- The position before the document. -/
def jdeReduceW3 (W : JWorld σ O) (self : O) : JM σ O (O × O × O × O) := do
  let (c, m, d, p) ← jdeReduce W self
  return (c, m, p, d)

def attrs : St := on [.ret (N 1), .ret (N 2), .ret (N 3), .ret (N 4)]

theorem jdeReduceW1_refuted : ¬JdeReduceIs jdeReduceW1 := fun h =>
  absurd (jdeReduce_unique h T (N 0) attrs) (by decide +kernel)
theorem jdeReduceW2_refuted : ¬JdeReduceIs jdeReduceW2 := fun h =>
  absurd (jdeReduce_unique h T (N 0) attrs) (by decide +kernel)
theorem jdeReduceW3_refuted : ¬JdeReduceIs jdeReduceW3 := fun h =>
  absurd (jdeReduce_unique h T (N 0) attrs) (by decide +kernel)

/-! ### `JSONDecoder.__init__` -/

/-- `strict` is ignored. -/
def decoderInitW1 (W : JWorld σ O) (self : O) (a : InitArgs O) : JM σ O O := decoderInit W self { a with strict := none }
/-- The `parse_*` arguments are ignored. -/
def decoderInitW2 (W : JWorld σ O) (self : O) (a : InitArgs O) : JM σ O O :=
  decoderInit W self { a with parseFloat := none, parseInt := none, parseConstant := none }
/-- `bool()` of an argument that raises counts as true. -/
def decoderInitW3 (W : JWorld σ O) (self : O) (a : InitArgs O) : JM σ O O :=
  decoderInit { W with
    truth := fun o s => if W.isNone o then W.truth o s else match W.truth o s with
      | (.error _, s) => (.ok true, s)
      | r => r
    truth_none := fun s => by
      by_cases h : W.isNone W.none = true
      · simp only [h, ite_true, W.truth_none]
      · exact absurd W.none_none h } self a
/-- `array_hook` is not stored. -/
def decoderInitW4 (W : JWorld σ O) (self : O) (a : InitArgs O) : JM σ O O := decoderInit W self { a with arrayHook := none }

theorem decoderInitW1_refuted : ¬DecoderInitIs decoderInitW1 := fun h =>
  absurd (decoderInit_unique h T (N 0) { strict := some (.bool false) } (on [])) (by decide +kernel)
theorem decoderInitW2_refuted : ¬DecoderInitIs decoderInitW2 := fun h =>
  absurd (decoderInit_unique h T (N 0) { parseInt := some (N 1) } (on [.ret .none, .ret .none, .ret (.bool true)])) (by decide +kernel)
theorem decoderInitW3_refuted : ¬DecoderInitIs decoderInitW3 := fun h =>
  absurd (decoderInit_unique h T (N 0) { parseFloat := some (N 1) } (on [.ret .none, .err 5])) (by decide +kernel)
theorem decoderInitW4_refuted : ¬DecoderInitIs decoderInitW4 := fun h =>
  absurd (decoderInit_unique h T (N 0) { arrayHook := some (N 1) } (on [])) (by decide +kernel)

/-! ### `JSONObject` and `JSONArray` -/

/-- A world where the value of a `StopIteration` that a call raises is replaced. -/
def stopWith (W : JWorld σ O) (g : O → O) : JWorld σ O :=
  { W with call := fun f a k s => match W.call f a k s with
      | (.error (.stop v), s) => (.error (.stop (g v)), s)
      | r => r }

/-- A `StopIteration` without a value is an error at position 0. -/
def jsonObjectW1 (W : JWorld σ O) (fuel : Nat) (s : PStr) (e : Int) (strict scan ohook phook : O) : JM σ O (O × Int) :=
  jsonObject (stopWith W fun v => if W.isNone v then W.int 0 else v) fuel s e strict scan ohook phook
/-- `object_hook` goes before `object_pairs_hook`. -/
def jsonObjectW2 (W : JWorld σ O) (fuel : Nat) (s : PStr) (e : Int) (strict scan ohook phook : O) : JM σ O (O × Int) :=
  jsonObject W fuel s e strict scan ohook (if W.isNone ohook then phook else W.none)
/-- A `StopIteration` of the hook of this object is caught too. -/
def jsonObjectW3 (W : JWorld σ O) (fuel : Nat) (s : PStr) (e : Int) (strict scan ohook phook : O) : JM σ O (O × Int) :=
  tryStop (jsonObject W fuel s e strict scan ohook phook) fun v => raiseJde W "Expecting value" s v true
/-- The error shows the `StopIteration` as its context: no `from None`. -/
def jsonObjectW4 (W : JWorld σ O) (fuel : Nat) (s : PStr) (e : Int) (strict scan ohook phook : O) : JM σ O (O × Int) := fun st =>
  match jsonObject W fuel s e strict scan ohook phook st with
  | (.error (.decode d _), st) => (.error (.decode d false), st)
  | r => r

/-- `scanstring` gives the key `"a"` that ends at 4, and then `scan_once` does `a`. -/
def objTape (a : Act) : St := on [.ret (.tup (.str (cs "a")) (.int 4)), a]

theorem jsonObjectW1_refuted : ¬JsonObjectIs jsonObjectW1 := fun h =>
  absurd (jsonObject_unique h T 9 (cs "{\"a\":x}") 1 (.bool true) (N 1) .none .none (objTape (.stop .none))) (by decide +kernel)
theorem jsonObjectW2_refuted : ¬JsonObjectIs jsonObjectW2 := fun h =>
  absurd (jsonObject_unique h T 9 (cs "{}") 1 (.bool true) (N 1) (N 2) (N 3) (on [])) (by decide +kernel)
theorem jsonObjectW3_refuted : ¬JsonObjectIs jsonObjectW3 := fun h =>
  absurd (jsonObject_unique h T 9 (cs "{}") 1 (.bool true) (N 1) (N 2) .none (on [.stop (.int 0)])) (by decide +kernel)
theorem jsonObjectW4_refuted : ¬JsonObjectIs jsonObjectW4 := fun h =>
  absurd (jsonObject_unique h T 9 (cs "{\"a\":x}") 1 (.bool true) (N 1) .none .none (objTape (.stop (.int 5)))) (by decide +kernel)

/-- The error is at the start of the element, not at the value of the `StopIteration`. -/
def jsonArrayW1 (W : JWorld σ O) (fuel : Nat) (s : PStr) (e : Int) (scan hook : O) : JM σ O (O × Int) :=
  jsonArray (stopWith W fun _ => W.int e) fuel s e scan hook
/-- The hook is not called for `[]`. -/
def jsonArrayW2 (W : JWorld σ O) (fuel : Nat) (s : PStr) (e : Int) (scan hook : O) : JM σ O (O × Int) := do
  let i ← skipFrom s e
  if at1 s i = [93] then return (W.list [], i + 1) else jsonArray W fuel s e scan hook
/-- A `StopIteration` of `array_hook` is caught too. -/
def jsonArrayW3 (W : JWorld σ O) (fuel : Nat) (s : PStr) (e : Int) (scan hook : O) : JM σ O (O × Int) :=
  tryStop (jsonArray W fuel s e scan hook) fun v => raiseJde W "Expecting value" s v true

theorem jsonArrayW1_refuted : ¬JsonArrayIs jsonArrayW1 := fun h =>
  absurd (jsonArray_unique h T 9 (cs "[x]") 1 (N 1) .none (on [.stop .none])) (by decide +kernel)
theorem jsonArrayW2_refuted : ¬JsonArrayIs jsonArrayW2 := fun h =>
  absurd (jsonArray_unique h T 9 (cs "[ ]") 1 (N 1) (N 2) (on [])) (by decide +kernel)
theorem jsonArrayW3_refuted : ¬JsonArrayIs jsonArrayW3 := fun h =>
  absurd (jsonArray_unique h T 9 (cs "[]") 1 (N 1) (N 2) (on [.stop (.int 0)])) (by decide +kernel)

/-! ### `raw_decode` and `decode` -/

/-- `StopIteration` is not caught. -/
def rawDecodeW1 (W : JWorld σ O) (self : O) (s : PStr) (idx : Option O) : JM σ O (O × O) := do
  let m ← W.getattr self "scan_once"
  let r ← W.call m [W.text s, idx.getD (W.int 0)] []
  W.unpack2 r
/-- The error is at `idx`. -/
def rawDecodeW2 (W : JWorld σ O) (self : O) (s : PStr) (idx : Option O) : JM σ O (O × O) :=
  rawDecode (stopWith W fun _ => idx.getD (W.int 0)) self s idx
/-- `idx` is ignored. -/
def rawDecodeW3 (W : JWorld σ O) (self : O) (s : PStr) (_ : Option O) : JM σ O (O × O) := rawDecode W self s none

theorem rawDecodeW1_refuted : ¬RawDecodeIs rawDecodeW1 := fun h =>
  absurd (rawDecode_unique h T (N 0) (cs "x") none (on [.ret (N 1), .stop (.int 0)])) (by decide +kernel)
theorem rawDecodeW2_refuted : ¬RawDecodeIs rawDecodeW2 := fun h =>
  absurd (rawDecode_unique h T (N 0) (cs "x") none (on [.ret (N 1), .stop .none])) (by decide +kernel)
theorem rawDecodeW3_refuted : ¬RawDecodeIs rawDecodeW3 := fun h =>
  absurd (rawDecode_unique h T (N 0) (cs "x") (some (.int 1)) (on [.ret (N 1)])) (by decide +kernel)

/-- No check of what follows the value. -/
def decodeW1 (W : JWorld σ O) (self : O) (s : PStr) : JM σ O O := do
  let m ← W.getattr self "raw_decode"
  let r ← W.call m [W.text s] [("idx", W.int (wsEndPy s 0))]
  let (obj, e) ← W.unpack2 r
  let _ ← toSsize W e
  return obj
/-- White space before the value is not skipped. -/
def decodeW2 (W : JWorld σ O) (self : O) (s : PStr) : JM σ O O := do
  let m ← W.getattr self "raw_decode"
  let r ← W.call m [W.text s] [("idx", W.int 0)]
  let (obj, e) ← W.unpack2 r
  let i ← toSsize W e
  let e := wsEndPy s i
  if e ≠ s.length then raiseJde W "Extra data" s (W.int e) false
  else return obj
/-- White space after the value is not skipped. -/
def decodeW3 (W : JWorld σ O) (self : O) (s : PStr) : JM σ O O := do
  let m ← W.getattr self "raw_decode"
  let r ← W.call m [W.text s] [("idx", W.int (wsEndPy s 0))]
  let (obj, e) ← W.unpack2 r
  let i ← toSsize W e
  if i ≠ s.length then raiseJde W "Extra data" s (W.int i) false
  else return obj

/-- `raw_decode` gives a value that ends at 2. -/
def decTape : St := on [.ret (N 1), .ret (.tup (N 2) (.int 2))]

theorem decodeW1_refuted : ¬DecodeIs decodeW1 := fun h =>
  absurd (decode_unique h T (N 0) (cs " 1 x") decTape) (by decide +kernel)
theorem decodeW2_refuted : ¬DecodeIs decodeW2 := fun h =>
  absurd (decode_unique h T (N 0) (cs " 1") decTape) (by decide +kernel)
theorem decodeW3_refuted : ¬DecodeIs decodeW3 := fun h =>
  absurd (decode_unique h T (N 0) (cs " 1 \n") decTape) (by decide +kernel)

end

end PyLean.JsonMod.DecObj
