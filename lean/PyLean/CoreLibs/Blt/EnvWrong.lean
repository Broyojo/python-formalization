import PyLean.CoreLibs.Blt.EnvLaws

/-! Python/bltinmodule.c, CPython 3.15.2: functions that a person could write in the place of those of Env, and that the laws refuse -/

namespace PyLean.CoreLibs.Blt

/-- An outside over numbers: every call is written to the log, 90 as an argument raises, and the answer has the call in it. -/
structure Lg where
  frame : Bool
  log : List (String × List Nat)
  deriving DecidableEq
def rec1 (f : String) (l : List Nat) (a : α) : Op Nat Lg α := fun s => let s := { s with log := s.log ++ [(f, l)] }; if 90 ∈ l then (.error 5, s) else (.ok a, s)
/-- 0 is None; 1 to 9 are ordinary; 70 is '', 71 is 'a', 72 is b'b', 73 is bytearray(b'cd'); 200 + n is the int n, 300 True, 301 False. -/
def small : Env Nat Nat Lg where
  none := 0
  ofBool b := if b then 300 else 301
  ofInt n := (200 + n).toNat
  ofStr l := 400 + l.sum
  tname _ _ := "C"
  chars x := if x = 70 then .str [] else if x = 71 then .str [97] else if x = 72 then .bytes [98] else if x = 73 then .bytearray [99, 100] else .other
  absolute x := rec1 "abs" [x] 11
  ascii x := rec1 "ascii" [x] 12
  repr x := rec1 "repr" [x] 13
  toBase x n := rec1 "base" [x, n.toNat] 14
  format x f := rec1 "format" (x :: f.toList) 15
  divmod x y := rec1 "divmod" [x, y] 16
  power x y z := rec1 "power" [x, y, z] 17
  hash x := rec1 "hash" [x] (-7)
  size x := rec1 "size" [x] 3
  isInstance x y := rec1 "isinstance" [x, y] (decide (x < y))
  isSubclass x y := rec1 "issubclass" [x, y] (decide (x < y))
  callable x := x == 9
  address x := 50 + x
  setAttr x y z := rec1 "set" [x, y, z] ()
  delAttr x y := rec1 "del" [x, y] ()
  getAttr x y := rec1 "get" [x, y] 18
  optAttr x y := rec1 "opt" [x, y] (if y = 9 then none else some 0)
  dictName := 8
  audit _ x := rec1 "audit" [x] ()
  index x s := (.ok ((x : Int) - 200), s)
  special x _ l := rec1 "round" (x :: l) (if x = 9 then none else some 20)
  dir x := rec1 "dir" x.toList 21
  frame s := s.frame
  globals := rec1 "globals" [] 22
  locals := rec1 "locals" [] 23
  mainGlobals := rec1 "main" [] (some 24)
  sys n := rec1 n [] (if n = "stdout" then 0 else 9)
  call f l _ := rec1 "call" (f :: l) 25
  writeStr t f := rec1 t [f] ()
  writeObj x f := rec1 "write" [x, f] ()
  flush f := rec1 "flush" [f] ()
abbrev s0 : Lg := ⟨true, []⟩
abbrev s1 : Lg := ⟨false, []⟩
variable {O E S : Type}

/-! ### One call: for each function another base, order, default or answer -/
macro "refuteOne" p:ident a:term:max b:term:max c:term:max : tactic => `(tactic| exact fun l => no_law (s := s0) (fun y => (onesLaw _ _ _ small s0 y $a $b $c).$p) 5 (by decide +kernel) fun y => (l _ _ _ small s0 y $a $b $c).$p)
/-- abs() gives the number as it is -/
theorem abs_wrong : ¬OnesLaw { ones with abs := fun _ x => return x } := by refuteOne abs 1 2 3
/-- ascii() is repr() -/
theorem ascii_wrong : ¬OnesLaw { ones with ascii := repr_ } := by refuteOne ascii 1 2 3
/-- repr() is ascii() -/
theorem repr_wrong : ¬OnesLaw { ones with repr := ascii_ } := by refuteOne repr 1 2 3
theorem bin_wrong : ¬OnesLaw { ones with bin := oct_ } := by refuteOne bin 1 2 3
theorem oct_wrong : ¬OnesLaw { ones with oct := hex_ } := by refuteOne oct 1 2 3
theorem hex_wrong : ¬OnesLaw { ones with hex := bin_ } := by refuteOne hex 1 2 3
/-- A spec that is left out is None -/
theorem format_wrong1 : ¬OnesLaw { ones with format := fun N x f => format_ N x (some (f.getD N.none)) } := by refuteOne format 1 2 3
/-- The spec is dropped -/
theorem format_wrong2 : ¬OnesLaw { ones with format := fun N x _ => format_ N x none } := by refuteOne format2 1 2 3
theorem divmod_wrong : ¬OnesLaw { ones with divmod := fun N x y => divmod_ N y x } := by refuteOne divmod 1 2 3
/-- mod is dropped -/
theorem pow_wrong1 : ¬OnesLaw { ones with pow := fun N x y _ => pow_ N x y none } := by refuteOne pow3 1 2 3
/-- A missing mod is 1 -/
theorem pow_wrong2 : ¬OnesLaw { ones with pow := fun N x y m => pow_ N x y (some (m.getD (N.ofInt 1))) } := by refuteOne pow 1 2 3
/-- The hash without its sign -/
theorem hash_wrong : ¬OnesLaw { ones with hash := fun N x => do let h ← op (N.hash x); return N.ofInt h.natAbs } := by refuteOne hash 1 2 3
/-- 0 when there is no length -/
theorem len_wrong : ¬OnesLaw { ones with len := fun N x => do match ← try_ (N.size x) with | .ok n => return N.ofInt n | .error _ => return N.ofInt 0 } := by refuteOne len 90 2 3
theorem callable_wrong : ¬OnesLaw { ones with callable := fun N _ => return N.ofBool true } := by refuteOne callable 1 2 3
theorem isinstance_wrong : ¬OnesLaw { ones with isinstance := issubclass_ } := by refuteOne isinstance 1 2 3
theorem issubclass_wrong : ¬OnesLaw { ones with issubclass := fun N x c => isinstance_ N c x } := by refuteOne issubclass 1 2 3
/-- The answer is the value -/
theorem setattr_wrong : ¬OnesLaw { ones with setattr := fun N x n v => do let _ ← op (N.setAttr x n v); return v } := by refuteOne setattr 1 2 3
/-- A missing attribute is no error -/
theorem delattr_wrong : ¬OnesLaw { ones with delattr := fun N x n => do let _ ← try_ (N.delAttr x n); return N.none } := by refuteOne delattr 90 2 3

/-! ### Attributes, the scope, id, round, breakpoint -/
macro "refuteAttr" s:term:max p:ident a:term:max b:term:max c:term:max : tactic => `(tactic| exact fun l => no_law (s := $s) (fun y => (attrsLaw _ _ _ small $s y $a $b $c).$p) 5 (by decide +kernel) fun y => (l _ _ _ small $s y $a $b $c).$p)
/-- The default is given for an attribute that is None too: the attribute of the small world is 0. -/
theorem getattr_wrong1 : ¬AttrsLaw { attrs with getattr := fun N l => match l with | [a, b, c] => (do match ← op (N.optAttr a b) with | none => return c | some v => if N.callable v = true then return v else return c) | l => getattr_ N l } := by refuteAttr s0 getattr3 1 2 3
/-- The default is given for each exception -/
theorem getattr_wrong2 : ¬AttrsLaw { attrs with getattr := fun N l => match l with | [a, b, c] => (do match ← try_ (N.optAttr a b) with | .ok (some v) => return v | _ => return c) | l => getattr_ N l } := by refuteAttr s0 getattr3 90 2 3
/-- A missing attribute without a default is None -/
theorem getattr_wrong3 : ¬AttrsLaw { attrs with getattr := fun N l => match l with | [a, b] => getattr_ N [a, b, N.none] | l => getattr_ N l } := by refuteAttr s0 getattr2 1 9 3
/-- The answer is the truth of the attribute: False for one that is None -/
theorem hasattr_wrong1 : ¬AttrsLaw { attrs with hasattr := fun N a b => do match ← op (N.optAttr a b) with | none => return N.ofBool false | some v => return N.ofBool (N.callable v) } := by refuteAttr s0 hasattr 1 2 3
/-- False for each exception, as in Python 2 -/
theorem hasattr_wrong2 : ¬AttrsLaw { attrs with hasattr := fun N a b => do match ← try_ (N.optAttr a b) with | .ok (some _) => return N.ofBool true | _ => return N.ofBool false } := by refuteAttr s0 hasattr 90 2 3
/-- No audit -/
theorem id_wrong1 : ¬AttrsLaw { attrs with ident := fun N a => return N.ofInt (N.address a) } := by refuteAttr s0 ident 1 2 3
/-- The audit gets the object, not its id -/
theorem id_wrong2 : ¬AttrsLaw { attrs with ident := fun N a => do let _ ← op (N.audit "builtins.id" a); return N.ofInt (N.address a) } := by refuteAttr s0 ident 1 2 3
/-- ndigits=None goes to `__round__` -/
theorem round_wrong1 : ¬AttrsLaw { attrs with round := fun N _ a d => do match ← op (N.special a "__round__" [d.getD N.none]) with | some r => return r | none => round_ N a d } := by refuteAttr s0 round1 1 2 3
/-- ndigits is dropped -/
theorem round_wrong2 : ¬AttrsLaw { attrs with round := fun N _ a _ => round_ N a none } := by refuteAttr s0 round2 1 2 3
/-- The hook without the audit -/
theorem breakpoint_wrong1 : ¬AttrsLaw { attrs with breakpoint := fun N a k => do let h ← op (N.sys "breakpointhook"); op (N.call h a k) } := fun l => no_law (s := s0) (fun y => (attrsLaw _ _ _ small s0 y 1 2 3).breakpoint [1] []) 5 (by decide +kernel) fun y => (l _ _ _ small s0 y 1 2 3).breakpoint [1] []
/-- The arguments are dropped -/
theorem breakpoint_wrong2 : ¬AttrsLaw { attrs with breakpoint := fun N _ k => breakpoint_ N [] k } := fun l => no_law (s := s0) (fun y => (attrsLaw _ _ _ small s0 y 1 2 3).breakpoint [1] []) 5 (by decide +kernel) fun y => (l _ _ _ small s0 y 1 2 3).breakpoint [1] []
/-- dir(None) is dir() -/
theorem dir_wrong : ¬AttrsLaw { attrs with dir := fun N l => dir_ N (l.filter fun x => N.callable x) } := by refuteAttr s0 dir1 1 2 3
/-- vars() is globals() -/
theorem vars_wrong1 : ¬AttrsLaw { attrs with vars := fun N l => if l.length = 0 then globals_ N else vars_ N l } := by refuteAttr s0 vars0 1 2 3
/-- An exception of the attribute is a TypeError too -/
theorem vars_wrong2 : ¬AttrsLaw { attrs with vars := fun N l => match l with | [a] => (do match ← try_ (N.optAttr a N.dictName) with | .ok (some d) => return d | _ => fail "TypeError" "vars() argument must have __dict__ attribute") | l => vars_ N l } := by refuteAttr s0 vars1 90 2 3
theorem globals_wrong1 : ¬AttrsLaw { attrs with globals := locals_ } := by refuteAttr s0 globals 1 2 3
/-- Without a frame there is None at once -/
theorem globals_wrong2 : ¬AttrsLaw { attrs with globals := fun N => withS fun s => if N.frame s = true then op N.globals else return N.none } := by refuteAttr s1 globals 1 2 3
theorem locals_wrong : ¬AttrsLaw { attrs with locals := globals_ } := by refuteAttr s0 locals 1 2 3

/-! ### chr, ord -/
/-- A surrogate is refused -/
def chr1 (N : Env O E S) (x : O) : L E S O := do let n ← op (N.index x); if 0xd800 ≤ n ∧ n < 0xe000 then fail "ValueError" "chr() arg not in range(0x110000)" else chr_ N x
/-- The int is cut to 32 bits -/
def chr2 (N : Env O E S) (x : O) : L E S O := do let n ← op (N.index x); fromOrdinal N ((n + 2 ^ 31) % 2 ^ 32 - 2 ^ 31)
/-- One less than the range -/
def chr3 (N : Env O E S) (x : O) : L E S O := do let n ← op (N.index x); if n = 0x10ffff then fail "ValueError" "chr() arg not in range(0x110000)" else chr_ N x
/-- The first character of a longer text -/
def ord1 (N : Env O E S) (x : O) : L E S O := match N.chars x with | .str (c :: _) => return N.ofInt c | .bytearray (c :: _) => return N.ofInt c | _ => ord_ N x
/-- bytes are refused as no text -/
def ord2 (N : Env O E S) (x : O) : L E S O := match N.chars x with | .bytes _ => fail "TypeError" "ord() expected string of length 1, but bytes found" | _ => ord_ N x
/-- The text of another type for a wrong length -/
def ord3 (N : Env O E S) (x : O) : L E S O := match N.chars x with | .str [] => fail "TypeError" "ord() expected string of length 1, but str found" | _ => ord_ N x
theorem chr_wrong1 : ¬ChrOrdLaw @chr1 @ord_ := fun l => no_law (s := s0) (fun y => (chrOrdLaw _ _ _ small _ s0 y).1) 5 (by decide +kernel) fun y => (l _ _ _ small (200 + 0xd800) s0 y).1
theorem chr_wrong2 : ¬ChrOrdLaw @chr2 @ord_ := fun l => no_law (s := s0) (fun y => (chrOrdLaw _ _ _ small _ s0 y).1) 5 (by decide +kernel) fun y => (l _ _ _ small (200 + 2 ^ 32 + 97) s0 y).1
theorem chr_wrong3 : ¬ChrOrdLaw @chr3 @ord_ := fun l => no_law (s := s0) (fun y => (chrOrdLaw _ _ _ small _ s0 y).1) 5 (by decide +kernel) fun y => (l _ _ _ small (200 + 0x10ffff) s0 y).1
theorem ord_wrong1 : ¬ChrOrdLaw @chr_ @ord1 := fun l => no_law (s := s0) (fun y => (chrOrdLaw _ _ _ small _ s0 y).2) 5 (by decide +kernel) fun y => (l _ _ _ small 73 s0 y).2
theorem ord_wrong2 : ¬ChrOrdLaw @chr_ @ord2 := fun l => no_law (s := s0) (fun y => (chrOrdLaw _ _ _ small _ s0 y).2) 5 (by decide +kernel) fun y => (l _ _ _ small 72 s0 y).2
theorem ord_wrong3 : ¬ChrOrdLaw @chr_ @ord3 := fun l => no_law (s := s0) (fun y => (chrOrdLaw _ _ _ small _ s0 y).2) 5 (by decide +kernel) fun y => (l _ _ _ small 70 s0 y).2

/-! ### print -/
/-- The separator stands behind each object -/
def print1 [DecidableEq O] (N : Env O E S) (l : List O) (sep end_ file : Option O) (flush : Option Bool) : L E S O := match file, l with
  | some f, _ :: _ => do let _ ← printLoop N none f l 0; let _ ← op (N.writeStr " " f); print_ N [] sep end_ file flush
  | _, _ => print_ N l sep end_ file flush
/-- end is dropped -/
def print2 [DecidableEq O] (N : Env O E S) (l : List O) (sep _ file : Option O) (flush : Option Bool) : L E S O := print_ N l sep none file flush
/-- sys.stdout None is written to -/
def print3 [DecidableEq O] (N : Env O E S) (l : List O) (sep end_ file : Option O) (flush : Option Bool) : L E S O := match file with
  | none => do let f ← op (N.sys "stdout"); let _ ← printLoop N none f l 0; let _ ← op (N.writeStr "\n" f); return N.none
  | some _ => print_ N l sep end_ file flush
/-- It flushes always -/
def print4 [DecidableEq O] (N : Env O E S) (l : List O) (sep end_ file : Option O) (_ : Option Bool) : L E S O := print_ N l sep end_ file (some true)
/-- end is checked behind the writing -/
def print5 [DecidableEq O] (N : Env O E S) (l : List O) (sep end_ file : Option O) (flush : Option Bool) : L E S O := match file with
  | some f => do let _ ← printLoop N none f l 0; print_ N [] sep end_ file flush
  | none => print_ N l sep end_ file flush
macro "refutePrint" f:term:max a:term:max b:term:max c:term:max d:term:max e:term:max : tactic => `(tactic| exact fun l => no_law (q := $f small $a $b $c $d $e) (fun y => printLaw _ _ _ small $a $b $c $d $e s0 y) 9 (by decide +kernel) fun y => l _ _ _ small $a $b $c $d $e s0 y)
theorem print_wrong1 : ¬PrintLaw @print1 := by refutePrint print1 [1] none none (some 9) none
theorem print_wrong2 : ¬PrintLaw @print2 := by refutePrint print2 [1] none (some 71) (some 9) none
theorem print_wrong3 : ¬PrintLaw @print3 := by refutePrint print3 [1] none none none none
theorem print_wrong4 : ¬PrintLaw @print4 := by refutePrint print4 [1] none none (some 9) none
theorem print_wrong5 : ¬PrintLaw @print5 := by refutePrint print5 [1] none (some 3) (some 9) none
end PyLean.CoreLibs.Blt
