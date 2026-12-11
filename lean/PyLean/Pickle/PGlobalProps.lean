import PyLean.Pickle.PGlobal

/-!
`_Pickler.__init__`, `_save_toplevel_by_name`, `save_global`, `save_type`, `_dump`, `_dumps` and
`_main` (`PGlobal.lean`): each body stated for all environments and states, with its literal
opcodes and messages, and pinned on concrete environments through the bytes the file receives
and the calls user code sees.
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-- The code points of a Lean string. -/
def cs (x : String) : List Nat := x.toList.map Char.toNat

def logAdd (k : String) (xs : List Nat) (s : PS) : PS := { s with log := s.log ++ [(k, xs)] }

/-! ## `_Pickler.__init__` -/

def opIdx : COp → Nat
  | .lt0 => 0 | .ge0 => 1 | .le5 => 2 | .lt5 => 3 | .ge1 => 4 | .lt3 => 5

/-- A concrete environment: object `20` is a number-like `3` whose comparisons log
(`cmp`, object, op) and answer as `3` would; `21`'s `protocol < 0` raises `TypeError`; `22`
compares as `3` but `int()` raises `ValueError('no int')`; `fix_imports` objects: `2` is `True`,
`3` is `False`, `24` a true object and `25` a false one whose `__bool__` logs, `26` one whose
`__bool__` raises; the new `dict` is `77`. -/
def I1 : IEnv where
  cmp o op := fun s =>
    let s' := logAdd "cmp" [o, opIdx op] s
    if o = 21 ∧ op = .lt0 then .error ⟨.typeError "'<' not supported between instances of 'X' and 'int'", [], []⟩ s'
    else .ok (cmpInt 3 op) s'
  toInt o := fun s =>
    let s' := logAdd "int" [o] s
    if o = 22 then .error ⟨.valueError "no int", [], []⟩ s' else .ok 3 s'
  truth o := fun s =>
    if o = 2 then .ok true s else if o = 3 then .ok false s
    else
      let s' := logAdd "bool" [o] s
      if o = 26 then .error ⟨.named "RuntimeError" "nb", [], []⟩ s' else .ok (o = 24) s'
  trueObj := 2
  falseObj := 3
  newDict _ := 77

/-- `file.write`: `1` has it (logged), `2` lacks it (`AttributeError`), `3`'s lookup raises
`RuntimeError`. -/
def getW1 (f : Nat) : PM FileW := fun s =>
  let s' := logAdd "write?" [f] s
  if f = 1 then .ok logFw s'
  else if f = 2 then .error ⟨attributeError "write", [], []⟩ s'
  else .error ⟨.named "RuntimeError" "rw", [], []⟩ s'

def isAttr1 (e : PyExc) : Bool := e.className == "AttributeError"

/-- What `__init__` set: `proto`, `bin`, `fix_imports`, `_buffer_callback`, the memo's id. -/
def iRes (r : EStateM.Result PErr PS InitR) : Option (Nat × Bool × Nat × Option Nat × Nat) :=
  match r with | .ok v _ => some (v.proto, v.bin, v.fix, v.bufcb, v.memoId) | .error _ _ => none

def f64 (b : Nat) : Binary64.F64 := Binary64.F64.ofBits b

def ini (p : PArg) (fx : Nat := 2) (cb : Option Nat := none) : IArgs := { protocol := p, fixImports := fx, bufcb := cb }

def vErr (m : String) : Option PErr := some ⟨.valueError m, [], []⟩

/-- **`_Pickler.__init__(file, protocol=None, *, fix_imports=True, buffer_callback=None)`**
(`Lib/pickle.py:436-491`), for every protocol object (comparisons and `int()` any actions),
`fix_imports` object, `buffer_callback`, `file.write` lookup and state: the body restated
(`pInit`, `pInitRest`, with `pCmp`, `cmpInt`, `cmpFloat`, `pToInt`); and for every int protocol
`i` and every environment: above 5 the `ValueError` before anything else runs; with a
`buffer_callback`, `0 <= i < 5` raises `ValueError('buffer_callback needs protocol >= 5')` before
the file is looked up; otherwise (no callback) `proto` is 5 for a negative `i` and `i` itself
from 0 to 5, `bin` is `proto >= 1`, the memo is the new `dict`, and `fix_imports` is the object
itself when false, else `proto < 3` as `True`/`False`. Pinned: `None` and `-1` give 5; `True`
gives 1; floats `2.5` (2), `-0.5` (5), `5.5` and NaN (`ValueError`); an object protocol's
comparisons in source order (`< 0`, `0 <=`, `<= 5`, `< 5` only with a callback, then after the
file and `int()`, `>= 1` and `< 3` only when `fix_imports` is true); a raising comparison or
`int()` propagates, `int()` only after the file lookup; the missing `write` gives
`TypeError("file must have a 'write' attribute")`, another lookup error propagates;
`fix_imports=0`-like objects are stored as given. -/
def InitSpec : Prop :=
  (∀ (I : IEnv) (isAttr : PyExc → Bool) (getW : PM FileW) (a : IArgs) (s : PS),
    pInit I isAttr getW a s =
      let pv := match a.protocol with | .none => PArg.int 5 | p => p
      match pCmp I pv .lt0 s with
      | .error e s1 => .error e s1
      | .ok true s1 => pInitRest I isAttr getW a (.int 5) s1
      | .ok false s1 =>
        match pCmp I pv .ge0 s1 with
        | .error e s2 => .error e s2
        | .ok false s2 => .error ⟨.valueError "pickle protocol must be <= 5", [], []⟩ s2
        | .ok true s2 =>
          match pCmp I pv .le5 s2 with
          | .error e s3 => .error e s3
          | .ok false s3 => .error ⟨.valueError "pickle protocol must be <= 5", [], []⟩ s3
          | .ok true s3 => pInitRest I isAttr getW a pv s3) ∧
  (∀ (I : IEnv) (isAttr : PyExc → Bool) (getW : PM FileW) (a : IArgs) (pv : PArg) (s : PS),
    pInitRest I isAttr getW a pv s =
      match (match a.bufcb with
        | none => .ok false s
        | some _ => pCmp I pv .lt5 s : EStateM.Result PErr PS Bool) with
      | .error e s1 => .error e s1
      | .ok true s1 => .error ⟨.valueError "buffer_callback needs protocol >= 5", [], []⟩ s1
      | .ok false s1 =>
        match getW s1 with
        | .error e s2 =>
          if isAttr e.exc then .error ⟨.typeError "file must have a 'write' attribute", [], e.held⟩ s2
          else .error e s2
        | .ok fw s2 =>
          match pToInt I pv s2 with
          | .error e s3 => .error e s3
          | .ok n s3 =>
            match pCmp I pv .ge1 s3 with
            | .error e s4 => .error e s4
            | .ok b s4 =>
              match I.truth a.fixImports s4 with
              | .error e s5 => .error e s5
              | .ok false s5 => .ok ⟨a.bufcb, fw, I.newDict s2, n, b, a.fixImports⟩ s5
              | .ok true s5 =>
                match pCmp I pv .lt3 s5 with
                | .error e s6 => .error e s6
                | .ok c s6 => .ok ⟨a.bufcb, fw, I.newDict s2, n, b, if c then I.trueObj else I.falseObj⟩ s6) ∧
  (∀ (I : IEnv) (o : Nat) (op : COp), pCmp I (.obj o) op = I.cmp o op) ∧
  (∀ (I : IEnv) (i : Int), pCmp I (.int i) .lt0 = (fun s => .ok (decide (i < 0)) s) ∧
    pCmp I (.int i) .ge0 = (fun s => .ok (decide (0 ≤ i)) s) ∧ pCmp I (.int i) .le5 = (fun s => .ok (decide (i ≤ 5)) s) ∧
    pCmp I (.int i) .lt5 = (fun s => .ok (decide (i < 5)) s) ∧ pCmp I (.int i) .ge1 = (fun s => .ok (decide (1 ≤ i)) s) ∧
    pCmp I (.int i) .lt3 = (fun s => .ok (decide (i < 3)) s)) ∧
  (∀ (I : IEnv) (f : Binary64.F64), pToInt I (.float f) = (fun s => .ok f.truncInt.toNat s) ∧
    pCmp I (.float f) .lt0 = (fun s => .ok (f.lt (.ofInt 0)) s) ∧
    pCmp I (.float f) .ge0 = (fun s => .ok ((Binary64.F64.ofInt 0).le f) s) ∧
    pCmp I (.float f) .le5 = (fun s => .ok (f.le (.ofInt 5)) s)) ∧
  (∀ (I : IEnv) (isAttr : PyExc → Bool) (getW : PM FileW) (i : Int) (fx : Nat) (cb : Option Nat) (s : PS),
    5 < i → pInit I isAttr getW { protocol := .int i, fixImports := fx, bufcb := cb } s =
      .error ⟨.valueError "pickle protocol must be <= 5", [], []⟩ s) ∧
  (∀ (I : IEnv) (isAttr : PyExc → Bool) (getW : PM FileW) (i : Int) (fx b : Nat) (s : PS),
    0 ≤ i → i < 5 → pInit I isAttr getW { protocol := .int i, fixImports := fx, bufcb := some b } s =
      .error ⟨.valueError "buffer_callback needs protocol >= 5", [], []⟩ s) ∧
  (∀ (I : IEnv) (isAttr : PyExc → Bool) (fw : FileW) (i : Int) (fx : Nat) (s : PS), i ≤ 5 →
    pInit I isAttr (fun t => .ok fw t) { protocol := .int i, fixImports := fx } s =
      let p : Nat := if i < 0 then 5 else i.toNat
      match I.truth fx s with
      | .error e s1 => .error e s1
      | .ok false s1 => .ok ⟨none, fw, I.newDict s, p, decide (1 ≤ p), fx⟩ s1
      | .ok true s1 => .ok ⟨none, fw, I.newDict s, p, decide (1 ≤ p), if p < 3 then I.trueObj else I.falseObj⟩ s1) ∧
  iRes (pInit I1 isAttr1 (getW1 1) (ini .none) {}) = some (5, true, 3, none, 77) ∧
  iRes (pInit I1 isAttr1 (getW1 1) (ini (.int (-1)) 2 (some 9)) {}) = some (5, true, 3, some 9, 77) ∧
  iRes (pInit I1 isAttr1 (getW1 1) (ini (.int 1)) {}) = some (1, true, 2, none, 77) ∧
  iRes (pInit I1 isAttr1 (getW1 1) (ini (.int 0) 25) {}) = some (0, false, 25, none, 77) ∧
  rLog (pInit I1 isAttr1 (getW1 1) (ini (.int 0) 25) {}) = [("write?", [1]), ("bool", [25])] ∧
  iRes (pInit I1 isAttr1 (getW1 1) (ini (.int 2) 24) {}) = some (2, true, 2, none, 77) ∧
  iRes (pInit I1 isAttr1 (getW1 1) (ini (.float (f64 0x4004000000000000))) {}) = some (2, true, 2, none, 77) ∧
  iRes (pInit I1 isAttr1 (getW1 1) (ini (.float (f64 0xBFE0000000000000))) {}) = some (5, true, 3, none, 77) ∧
  rExc (pInit I1 isAttr1 (getW1 1) (ini (.float (f64 0x4016000000000000))) {}) = vErr "pickle protocol must be <= 5" ∧
  rExc (pInit I1 isAttr1 (getW1 1) (ini (.float (f64 0x7FF8000000000000))) {}) = vErr "pickle protocol must be <= 5" ∧
  rExc (pInit I1 isAttr1 (getW1 1) (ini (.int 6)) {}) = vErr "pickle protocol must be <= 5" ∧
  rExc (pInit I1 isAttr1 (getW1 1) (ini (.int 4) 2 (some 9)) {}) = vErr "buffer_callback needs protocol >= 5" ∧
  rLog (pInit I1 isAttr1 (getW1 1) (ini (.int 4) 2 (some 9)) {}) = [] ∧
  iRes (pInit I1 isAttr1 (getW1 1) (ini (.obj 20) 2) {}) = some (3, true, 3, none, 77) ∧
  rLog (pInit I1 isAttr1 (getW1 1) (ini (.obj 20) 2) {}) =
    [("cmp", [20, 0]), ("cmp", [20, 1]), ("cmp", [20, 2]), ("write?", [1]), ("int", [20]),
     ("cmp", [20, 4]), ("cmp", [20, 5])] ∧
  rLog (pInit I1 isAttr1 (getW1 1) (ini (.obj 20) 3 (some 9)) {}) =
    [("cmp", [20, 0]), ("cmp", [20, 1]), ("cmp", [20, 2]), ("cmp", [20, 3])] ∧
  rExc (pInit I1 isAttr1 (getW1 1) (ini (.obj 21)) {}) =
    some ⟨.typeError "'<' not supported between instances of 'X' and 'int'", [], []⟩ ∧
  rExc (pInit I1 isAttr1 (getW1 1) (ini (.obj 22)) {}) = vErr "no int" ∧
  rExc (pInit I1 isAttr1 (getW1 2) (ini (.obj 22)) {}) = some ⟨.typeError "file must have a 'write' attribute", [], []⟩ ∧
  rExc (pInit I1 isAttr1 (getW1 3) (ini (.int 2)) {}) = some ⟨.named "RuntimeError" "rw", [], []⟩ ∧
  rExc (pInit I1 isAttr1 (getW1 1) (ini (.int 2) 26) {}) = some ⟨.named "RuntimeError" "nb", [], []⟩

theorem initSpec_proven : InitSpec := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  · intro I isAttr getW i fx cb s h
    have h1 : ¬ i < 0 := by omega
    have h2 : 0 ≤ i := by omega
    have h3 : ¬ i ≤ 5 := by omega
    simp [pInit, pCmp, cmpInt, h1, h2, h3, protoMsg]
  · intro I isAttr getW i fx b s h0 h5
    have h1 : ¬ i < 0 := by omega
    have h3 : i ≤ 5 := by omega
    simp [pInit, pInitRest, pCmp, cmpInt, h0, h1, h3, h5, bufMsg]
  · intro I isAttr fw i fx s h
    by_cases hn : i < 0
    · simp only [pInit, pInitRest, pCmp, cmpInt, pToInt, hn, decide_true, if_true]
      rcases I.truth fx s with ⟨⟨⟩ | ⟨⟩, s1⟩ | ⟨e, s1⟩ <;> rfl
    · have h2 : 0 ≤ i := by omega
      have hp : ((i.toNat : Nat) : Int) = i := Int.toNat_of_nonneg h2
      have g1 : decide (1 ≤ i) = decide (1 ≤ i.toNat) := by
        apply decide_eq_decide.mpr; omega
      have g3 : decide (i < 3) = decide (i.toNat < 3) := by
        apply decide_eq_decide.mpr; omega
      simp only [pInit, pInitRest, pCmp, cmpInt, pToInt, hn, h2, h, decide_true, decide_false,
        if_false, g1, g3]
      rcases I.truth fx s with ⟨⟨⟩ | ⟨⟩, s1⟩ | ⟨e, s1⟩
      · rfl
      · simp
      · rfl

/-! ## `_save_toplevel_by_name` -/

/-- Concrete tables and `fix_imports`: `self.fix_imports` is `fx`; objects `2` (`True`) and
`3` (`False`), `24` (true, its `__bool__` logs) and `26` (its `__bool__` raises); the real
entries `REVERSE_NAME_MAPPING[('builtins', 'range')] = ('__builtin__', 'xrange')`,
`REVERSE_IMPORT_MAPPING['builtins'] = '__builtin__'` and `['copyreg'] = 'copy_reg'`; surrogates
are not printable; `MyUEE` is a user `UnicodeEncodeError` subclass. -/
def TT1 (fx : Nat) : TopEnv where
  fixOf _ := fx
  truth o := fun s =>
    if o = 2 then .ok true s else if o = 3 then .ok false s
    else
      let s' := logAdd "bool" [o] s
      if o = 26 then .error ⟨.named "RuntimeError" "nb", [], []⟩ s' else .ok true s'
  rName _ k := if k = (cs "builtins", cs "range") then some (cs "__builtin__", cs "xrange") else none
  rImport _ m := if m = cs "builtins" then some (cs "__builtin__")
    else if m = cs "copyreg" then some (cs "copy_reg") else none
  pr c := !(0xD800 ≤ c && c ≤ 0xDFFF)
  sub e := e.className == "MyUEE"

/-- A file whose `write` raises the user `UnicodeEncodeError` subclass `MyUEE`. -/
def ueeFw : FileW := fun d s => .error ⟨.named "MyUEE" "u", [], []⟩ (logAdd "w" (d.map UInt8.toNat) s)

def pErr (m : String) : Option PErr := some ⟨picklingError m, [], []⟩

def gl (m : String) : List Nat := 0x63 :: cs m ++ [10]
def ln (m : String) : List Nat := cs m ++ [10]

/-- **`_Pickler._save_toplevel_by_name(module_name, name)`** (`Lib/pickle.py:1229-1253`), for
every `fix_imports` object, table contents, file `write`, `repr` and state: the body restated
(`pSaveTop`, `topWrite`, `asciiEnc`, `utf8Strict`). Pinned: at protocol 2 with `fix_imports`
true, `('builtins', 'range')` is written `c__builtin__\n` then `xrange\n` (the name mapping),
`('builtins', 'foo')` `c__builtin__\nfoo\n` (the import mapping, only when the pair is not
mapped), `copyreg` `copy_reg`; a false `fix_imports` or protocol 3 leaves the names (protocol 3
never tests `fix_imports`); `fix_imports`' `__bool__` runs at each call and its error
propagates before any write; at 2 `'mé'` raises `can't pickle module identifier 'mé' using
pickle protocol 2` with nothing written, a non-ASCII name `can't pickle global identifier 'aé'
...` after the module line; at 3 `é` is UTF-8 and a lone surrogate raises
`... 'm\ud800' using pickle protocol 3`; a `UnicodeEncodeError` the file's `write` raises becomes
the `PicklingError` too. -/
def SaveTopSpec : Prop :=
  (∀ (T : TopEnv) (fw : FileW) (mc nm : List Nat) (s : PS), pSaveTop T fw mc nm s =
    match (if s.proto ≥ 3 then .ok (mc, nm, true) s
      else
        match T.truth (T.fixOf s) s with
        | .error e s1 => .error e s1
        | .ok false s1 => .ok (mc, nm, false) s1
        | .ok true s1 =>
          match T.rName s1 (mc, nm) with
          | some (m', n') => .ok (m', n', false) s1
          | none =>
            match T.rImport s1 mc with
            | some m' => .ok (m', nm, false) s1
            | none => .ok (mc, nm, false) s1 : EStateM.Result PErr PS (List Nat × List Nat × Bool)) with
    | .error e s1 => .error e s1
    | .ok (m, n, u8) s1 =>
      match topWrite T fw (if u8 then utf8Strict else asciiEnc) [0x63] "module" m s1 with
      | .error e s2 => .error e s2
      | .ok _ s2 => topWrite T fw (if u8 then utf8Strict else asciiEnc) [] "global" n s2) ∧
  (∀ (T : TopEnv) (fw : FileW) (enc : List Nat → Option Bytes) (head : Bytes) (what : String) (x : List Nat) (s : PS),
    topWrite T fw enc head what x s =
      match (match enc x with
        | none => .error ⟨asciiUEE, [], []⟩ s
        | some b => fWrite fw (head ++ b ++ [10]) s : EStateM.Result PErr PS Unit) with
      | .ok _ s1 => .ok () s1
      | .error e s1 =>
        if e.exc.className == "UnicodeEncodeError" || T.sub e.exc then
          .error ⟨picklingError s!"can't pickle {what} identifier {U.strRepr T.pr x} using pickle protocol {s1.proto}", [], e.held⟩ s1
        else .error e s1) ∧
  (∀ x : List Nat, asciiEnc x = if x.all (· < 128) then some (x.map Nat.toUInt8) else none) ∧
  (∀ x : List Nat, utf8Strict x = if x.any (fun c => 0xD800 ≤ c ∧ c ≤ 0xDFFF) then none else some (utf8Enc x)) ∧
  rLog (pSaveTop (TT1 2) logFw (cs "builtins") (cs "range") (st 2 true)) = [("w", gl "__builtin__"), ("w", ln "xrange")] ∧
  rLog (pSaveTop (TT1 2) logFw (cs "builtins") (cs "foo") (st 2 true)) = [("w", gl "__builtin__"), ("w", ln "foo")] ∧
  rLog (pSaveTop (TT1 24) logFw (cs "copyreg") (cs "x") (st 0 false)) = [("bool", [24]), ("w", gl "copy_reg"), ("w", ln "x")] ∧
  rLog (pSaveTop (TT1 3) logFw (cs "builtins") (cs "range") (st 2 true)) = [("w", gl "builtins"), ("w", ln "range")] ∧
  rLog (pSaveTop (TT1 24) logFw (cs "builtins") (cs "range") (st 3 true)) = [("w", gl "builtins"), ("w", ln "range")] ∧
  rExc (pSaveTop (TT1 26) logFw (cs "builtins") (cs "range") (st 2 true)) = some ⟨.named "RuntimeError" "nb", [], []⟩ ∧
  rLog (pSaveTop (TT1 26) logFw (cs "builtins") (cs "range") (st 2 true)) = [("bool", [26])] ∧
  rExc (pSaveTop (TT1 2) logFw (cs "mé") (cs "a") (st 2 true)) = pErr "can't pickle module identifier 'mé' using pickle protocol 2" ∧
  rLog (pSaveTop (TT1 2) logFw (cs "mé") (cs "a") (st 2 true)) = [] ∧
  rExc (pSaveTop (TT1 2) logFw (cs "m") (cs "aé") (st 2 true)) = pErr "can't pickle global identifier 'aé' using pickle protocol 2" ∧
  rLog (pSaveTop (TT1 2) logFw (cs "m") (cs "aé") (st 2 true)) = [("w", gl "m")] ∧
  rLog (pSaveTop (TT1 2) logFw (cs "m") (cs "aé") (st 3 true)) = [("w", gl "m"), ("w", [0x61, 0xc3, 0xa9, 10])] ∧
  rExc (pSaveTop (TT1 2) logFw [0x6d, 0xD800] (cs "a") (st 3 true)) = pErr "can't pickle module identifier 'm\\ud800' using pickle protocol 3" ∧
  rExc (pSaveTop (TT1 2) ueeFw (cs "m") (cs "a") (st 1 true)) = pErr "can't pickle module identifier 'm' using pickle protocol 1"

theorem saveTopSpec_proven : SaveTopSpec :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## `save_global` -/

/-- The `str` objects of the pins: `40` is `'m'`, `41` `'__main__'`, `30` `'f'`, `31`
`'A.__B.C'`, `32` `'g'`, `33` `'a.b'`, `60` the joined `'A._A__B.C'`; split parts are `61`, `62`,
`63`. -/
def strOf (o : Nat) : List Nat :=
  if o = 40 then cs "m" else if o = 41 then cs "__main__" else if o = 30 then cs "f"
  else if o = 31 then cs "A.__B.C" else if o = 32 then cs "g" else if o = 60 then cs "A._A__B.C"
  else if o = 62 then cs "_A__B" else if o = 63 then cs "C" else []

/-- A concrete environment: `5`'s `__qualname__` is `'f'` (`30`); `6`'s `'A.__B.C'` (`31`);
`7` has no `__qualname__` (`AttributeError`) and `__name__` `'g'` (`32`); `8`'s `__qualname__`
and `__name__` are `None`; `9`'s `__qualname__` raises `RuntimeError`; `10`'s is `'a.b'` (`33`);
`whichmodule` logs and answers `40` (`'m'`, or `41` `'__main__'` with `main`), raising for
`12`; the extension registry has `('m', 'e1')` 1, `e0` 0, `eneg` -1, `e256` 256, `e65536`
65536, `ebig` 2**31; `self.save` is `sv`; `_save_toplevel_by_name` is the real one over
`TT1 2`; `getattr` is `50`. -/
def G1 (sv : Nat → PM Unit) (main : Bool := false) : GEnv where
  ga o a := fun s =>
    let s' := logAdd "ga" [o] s
    if a = "__qualname__" then
      (if o = 5 then .ok (some (30, cs "f")) s' else if o = 6 then .ok (some (31, cs "A.__B.C")) s'
       else if o = 8 then .ok none s' else if o = 9 then .error ⟨.named "RuntimeError" "q", [], []⟩ s'
       else if o = 10 then .ok (some (33, cs "a.b")) s'
       else .error ⟨attributeError "__qualname__", [], []⟩ s')
    else if o = 7 then .ok (some (32, cs "g")) s' else .ok none s'
  isAttr := isAttr1
  which o nm := fun s =>
    let s' := logAdd "wm" (o :: nm) s
    if o = 12 then .error ⟨picklingError "nf", [], []⟩ s' else .ok (if main then 41 else 40) s'
  modChars := strOf
  joinId _ _ := 60
  splitIds _ nm := (List.range (splitDotsN nm).length).map (· + 61)
  ext _ m n := if m ≠ cs "m" then none
    else if n = cs "e1" then some 1 else if n = cs "e0" then some 0 else if n = cs "eneg" then some (-1)
    else if n = cs "e256" then some 256 else if n = cs "e65536" then some 65536
    else if n = cs "ebig" then some 2147483648 else none
  save := sv
  saveTop := pSaveTop (TT1 2) logFw
  getattrObj := 50

def svLog : Nat → PM Unit := fun o s => .ok () (logAdd "sv" [o] s)

/-- `self.save` as `save_str` for the `str` objects (exact bytes). -/
def svStr : Nat → PM Unit := fun o => pSaveStr logFw o (strOf o)

def ext (n : String) : Option (Nat × List Nat) := some (34, cs n)

/-- **`_Pickler.save_global(obj, name=None)`** (`Lib/pickle.py:1164-1227`), for every
attribute lookup, `whichmodule`, `self.save`, `_save_toplevel_by_name`, extension registry,
file `write` and state: the body restated (`pSaveGlobal`, `gGen`, `gLoop1`, `gLoop2`,
`extWrite`, the mangling `mangleN`/`mangleGo`, `splitDotsN`, `joinDotsN`). Pinned on `G1`: at
protocol 2 `f` is `c` `m\n` `f\n` and `q\x00`; at 4 `save('m')`, `save('f')`, `\x93`, `\x94`; a
missing `__qualname__` or a `None` one falls back to `__name__`, a raising one propagates before
`whichmodule`; `__name__` `None` is `TypeError("argument of type 'NoneType' is not a container
or iterable")`; `'A.__B.C'` is mangled to `'A._A__B.C'` before `whichmodule` (and the joined
`str` is saved at 4); below 4 a dotted name is `getattr` saved per part (with `MARK` below 2),
the first part by `_save_toplevel_by_name`, then each part with `TUPLE2` (`TUPLE` below 2) and
`REDUCE`; from 2 an extension code writes `EXT1`/`EXT2`/`EXT4` and returns without memoizing
(code 0 `RuntimeError('extension code 0 is out of range')`, -1 and 2**31 `struct.error`), below 2
the registry is not read; a `whichmodule` error propagates with nothing written; exact bytes at
4 with `save_str`: `\x8c\x08__main__\x94\x8c\tA._A__B.C\x94\x93\x94`. -/
def SaveGlobalSpec : Prop :=
  (∀ (G : GEnv) (fw : FileW) (o : Nat) (name : Option (Nat × List Nat)) (s : PS), pSaveGlobal G fw o name s =
    match (match name with
      | some n => .ok (some n) s
      | none =>
        match G.ga o "__qualname__" s with
        | .ok (some n) s1 => .ok (some n) s1
        | .ok none s1 => G.ga o "__name__" s1
        | .error e s1 => if G.isAttr e.exc then G.ga o "__name__" (dropErr e s1) else .error e s1 :
        EStateM.Result PErr PS (Option (Nat × List Nat))) with
    | .error e s1 => .error e s1
    | .ok none s1 => .error ⟨.typeError "argument of type 'NoneType' is not a container or iterable", [], []⟩ s1
    | .ok (some (nid0, nm0)) s1 =>
      let nm := if hasDotDunder nm0 then joinDotsN (mangleN (splitDotsN nm0)) else nm0
      let nid := if hasDotDunder nm0 then G.joinId s1 nm else nid0
      match G.which o nm s1 with
      | .error e s2 => .error e s2
      | .ok mn s2 =>
        match (if s2.proto ≥ 2 then
            match G.ext s2 (G.modChars mn) nm with
            | some code =>
              match extWrite fw code s2 with
              | .error e s3 => .error e s3
              | .ok _ s3 => .ok true s3
            | none => .ok false s2
          else .ok false s2 : EStateM.Result PErr PS Bool) with
        | .error e s3 => .error e s3
        | .ok true s3 => .ok () s3
        | .ok false s3 =>
          match gGen G fw mn nid nm s3 with
          | .error e s4 => .error e s4
          | .ok _ s4 => pMemoize fw o s4) ∧
  (∀ (G : GEnv) (fw : FileW) (mn nid : Nat) (nm : List Nat) (s : PS), gGen G fw mn nid nm s =
    if s.proto ≥ 4 then
      match G.save mn s with
      | .error e s1 => .error e s1
      | .ok _ s1 =>
        match G.save nid s1 with
        | .error e s2 => .error e s2
        | .ok _ s2 => fWrite fw [0x93] s2
    else if 46 ∈ nm then
      match gLoop1 G fw (G.splitIds s nm).tail s with
      | .error e s1 => .error e s1
      | .ok _ s1 =>
        match G.saveTop (G.modChars mn) (splitDotsN nm).head! s1 with
        | .error e s2 => .error e s2
        | .ok _ s2 => gLoop2 G fw (G.splitIds s nm).tail s2
    else G.saveTop (G.modChars mn) nm s) ∧
  (∀ (G : GEnv) (fw : FileW) (x : Nat) (rest : List Nat) (s : PS), gLoop1 G fw (x :: rest) s =
    match G.save G.getattrObj s with
    | .error e s1 => .error e s1
    | .ok _ s1 =>
      match (if s1.proto < 2 then fWrite fw [0x28] s1 else .ok () s1 : EStateM.Result PErr PS Unit) with
      | .error e s2 => .error e s2
      | .ok _ s2 => gLoop1 G fw rest s2) ∧
  (∀ (G : GEnv) (fw : FileW) (a : Nat) (rest : List Nat) (s : PS), gLoop2 G fw (a :: rest) s =
    match G.save a s with
    | .error e s1 => .error e s1
    | .ok _ s1 =>
      match fWrite fw [if s1.proto < 2 then 0x74 else 0x86] s1 with
      | .error e s2 => .error e s2
      | .ok _ s2 =>
        match fWrite fw [0x52] s2 with
        | .error e s3 => .error e s3
        | .ok _ s3 => gLoop2 G fw rest s3) ∧
  (∀ (fw : FileW) (code : Int) (s : PS), extWrite fw code s =
    if code ≤ 255 then
      if code < 0 then .error ⟨structError "'B' format requires 0 <= number <= 255", [], []⟩ s
      else if code = 0 then .error ⟨.named "RuntimeError" "extension code 0 is out of range", [], []⟩ s
      else fWrite fw [0x82, code.toNat.toUInt8] s
    else if code ≤ 65535 then fWrite fw (0x83 :: leBytes code.toNat 2) s
    else if code > 2147483647 then
      .error ⟨structError "'i' format requires -2147483648 <= number <= 2147483647", [], []⟩ s
    else fWrite fw (0x84 :: leBytes code.toNat 4) s) ∧
  (∀ (prev sp : List Nat) (rest : List (List Nat)), mangleGo prev (sp :: rest) =
    (if isPrivN sp then (if lstripU prev ≠ [] then [95] ++ lstripU (lstripU prev) ++ sp else sp) else sp)
      :: mangleGo sp rest) ∧
  rLog (pSaveGlobal (G1 svLog) logFw 5 none (st 2 true)) =
    [("ga", [5]), ("wm", 5 :: cs "f"), ("w", gl "m"), ("w", ln "f"), ("w", [0x71, 0])] ∧
  rLog (pSaveGlobal (G1 svLog) logFw 5 none (st 4 true)) =
    [("ga", [5]), ("wm", 5 :: cs "f"), ("sv", [40]), ("sv", [30]), ("w", [0x93]), ("w", [0x94])] ∧
  rLog (pSaveGlobal (G1 svLog) logFw 7 none (st 2 true)) =
    [("ga", [7]), ("ga", [7]), ("wm", 7 :: cs "g"), ("w", gl "m"), ("w", ln "g"), ("w", [0x71, 0])] ∧
  rExc (pSaveGlobal (G1 svLog) logFw 8 none (st 2 true)) =
    some ⟨.typeError "argument of type 'NoneType' is not a container or iterable", [], []⟩ ∧
  rLog (pSaveGlobal (G1 svLog) logFw 8 none (st 2 true)) = [("ga", [8]), ("ga", [8])] ∧
  rExc (pSaveGlobal (G1 svLog) logFw 9 none (st 2 true)) = some ⟨.named "RuntimeError" "q", [], []⟩ ∧
  rLog (pSaveGlobal (G1 svLog) logFw 9 none (st 2 true)) = [("ga", [9])] ∧
  rLog (pSaveGlobal (G1 svLog) logFw 6 none (st 4 true)) =
    [("ga", [6]), ("wm", 6 :: cs "A._A__B.C"), ("sv", [40]), ("sv", [60]), ("w", [0x93]), ("w", [0x94])] ∧
  rLog (pSaveGlobal (G1 svLog) logFw 6 none (st 2 true)) =
    [("ga", [6]), ("wm", 6 :: cs "A._A__B.C"), ("sv", [50]), ("sv", [50]), ("w", gl "m"), ("w", ln "A"),
     ("sv", [62]), ("w", [0x86]), ("w", [0x52]), ("sv", [63]), ("w", [0x86]), ("w", [0x52]), ("w", [0x71, 0])] ∧
  rLog (pSaveGlobal (G1 svLog) logFw 10 none (st 1 true)) =
    [("ga", [10]), ("wm", 10 :: cs "a.b"), ("sv", [50]), ("w", [0x28]), ("w", gl "m"), ("w", ln "a"),
     ("sv", [62]), ("w", [0x74]), ("w", [0x52]), ("w", [0x71, 0])] ∧
  rLog (pSaveGlobal (G1 svLog) logFw 11 (ext "e1") (st 2 true)) = [("wm", 11 :: cs "e1"), ("w", [0x82, 1])] ∧
  rMemoOf (pSaveGlobal (G1 svLog) logFw 11 (ext "e1") (st 2 true)) = [] ∧
  rLog (pSaveGlobal (G1 svLog) logFw 11 (ext "e256") (st 4 true)) = [("wm", 11 :: cs "e256"), ("w", [0x83, 0, 1])] ∧
  rLog (pSaveGlobal (G1 svLog) logFw 11 (ext "e65536") (st 3 true)) = [("wm", 11 :: cs "e65536"), ("w", [0x84, 0, 0, 1, 0])] ∧
  rExc (pSaveGlobal (G1 svLog) logFw 11 (ext "e0") (st 2 true)) = some ⟨.named "RuntimeError" "extension code 0 is out of range", [], []⟩ ∧
  rExc (pSaveGlobal (G1 svLog) logFw 11 (ext "eneg") (st 2 true)) = some ⟨structError "'B' format requires 0 <= number <= 255", [], []⟩ ∧
  rExc (pSaveGlobal (G1 svLog) logFw 11 (ext "ebig") (st 2 true)) = some ⟨structError "'i' format requires -2147483648 <= number <= 2147483647", [], []⟩ ∧
  rLog (pSaveGlobal (G1 svLog) logFw 11 (ext "e1") (st 1 true)) = [("wm", 11 :: cs "e1"), ("w", gl "m"), ("w", ln "e1"), ("w", [0x71, 0])] ∧
  rExc (pSaveGlobal (G1 svLog) logFw 12 (ext "x") (st 2 true)) = pErr "nf" ∧
  rLog (pSaveGlobal (G1 svLog) logFw 12 (ext "x") (st 2 true)) = [("wm", 12 :: cs "x")] ∧
  rLog (pSaveGlobal (G1 svStr true) logFw 6 none (st 4 true)) =
    [("ga", [6]), ("wm", 6 :: cs "A._A__B.C"), ("w", 0x8c :: 8 :: cs "__main__"), ("w", [0x94]),
     ("w", 0x8c :: 9 :: cs "A._A__B.C"), ("w", [0x94]), ("w", [0x93]), ("w", [0x94])] ∧
  joinDotsN (mangleN (splitDotsN (cs "_.__x"))) = cs "_.__x" ∧
  joinDotsN (mangleN (splitDotsN (cs "__a.__b"))) = cs "__a._a__b" ∧
  joinDotsN (mangleN (splitDotsN (cs "a.__x__.__y"))) = cs "a.__x__._x____y" ∧
  joinDotsN (mangleN (splitDotsN (cs "a.___"))) = cs "a.___" ∧
  hasDotDunder (cs "a.__init__") = true ∧ hasDotDunder (cs "a._b.c__") = false

theorem saveGlobalSpec_proven : SaveGlobalSpec :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
   fun _ _ _ => rfl, fun _ _ _ => rfl,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel⟩

/-! ## `save_type` -/

/-- `type(None)` is `70`, `type(NotImplemented)` `71`, `type(...)` `72`, `type` `73`, `...`
`74`; `save_reduce` and `save_global` log. -/
def Y1 : YEnv where
  noneType := 70
  notImplType := 71
  ellipsisType := 72
  typeObj := 73
  ellipsis := 74
  saveReduce f xs o := fun s => .ok () (logAdd "sr" (f :: xs ++ [o]) s)
  saveGlobal o := fun s => .ok () (logAdd "sg" [o] s)

/-- **`_Pickler.save_type(obj)`** (`Lib/pickle.py:1255-1262`), for every `save_reduce`,
`save_global` and state: `NoneType`, `NotImplementedType` and `ellipsis` are
`self.save_reduce(type, (singleton,), obj=obj)`, every other class `self.save_global(obj)`,
with their outcomes. Pinned on `Y1`. -/
def SaveTypeSpec : Prop :=
  (∀ (Y : YEnv) (o : Nat), pSaveType Y o =
    if o = Y.noneType then Y.saveReduce Y.typeObj [0] o
    else if o = Y.notImplType then Y.saveReduce Y.typeObj [1] o
    else if o = Y.ellipsisType then Y.saveReduce Y.typeObj [Y.ellipsis] o
    else Y.saveGlobal o) ∧
  rLog (pSaveType Y1 70 {}) = [("sr", [73, 0, 70])] ∧
  rLog (pSaveType Y1 71 {}) = [("sr", [73, 1, 71])] ∧
  rLog (pSaveType Y1 72 {}) = [("sr", [73, 74, 72])] ∧
  rLog (pSaveType Y1 73 {}) = [("sg", [73])]

theorem saveTypeSpec_proven : SaveTypeSpec :=
  ⟨fun _ _ => rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## `_dump` and `_dumps` -/

/-- A `save()` environment for `None` (`0`, type `70`, whose `dispatch` entry `save_none` writes
`N`) and a class `5` (type `51`, a subclass of `type`) whose `save_global` writes `c__main__\nX\n`
through the framer; `fw` is the file's `write`. -/
def E0 (fw : FileW) : SEnv where
  pid _ := fun s => .ok noneId s
  savePers _ := fun s => .ok () s
  ro _ := none
  ty _ o := if o = 0 then 70 else if o = 5 then 51 else 52
  disp _ t := if t = 70 then some (fun _ => fWrite fw [0x4e]) else none
  dtGet _ := fun s => .ok none s
  isMeta _ t := t = 51
  ga _ _ := fun s => .error ⟨attributeError "a", [], []⟩ s
  isAttr := isAttr1
  call1 _ _ := fun s => .ok 0 s
  callP _ _ := fun s => .ok 0 s
  call0 _ := fun s => .ok 0 s
  tyStr _ _ := false
  tyTuple _ _ := false
  clsStr _ _ := false
  clsTuple _ _ := false
  len _ := fun s => .ok 0 s
  items _ := fun s => .ok [] s
  saveReduce _ _ := fun s => .ok () s
  saveGlobal o _ := fun s => match fWrite fw (gl "__main__" ++ ln "X" |>.map Nat.toUInt8) s with
    | .error e s1 => .error e s1
    | .ok _ s1 => pMemoize fw o s1
  tname _ _ := "?"

/-- **`_dump(obj, file, protocol=None, *, fix_imports=True, buffer_callback=None)`**
(`Lib/pickle.py:1892-1894`), for every `__init__` environment, file, `save()` environment and
state: `_Pickler(file, ...)` (`pInit`; its exception propagates before anything is written),
then its `dump(obj)` with `self.save` the `_Pickler` method, on the pickler `__init__` built
(`initPS`: no frame, an empty memo with the new `dict`'s identity, `proto`, `bin`, `fast = 0`,
`fix_imports` and `_buffer_callback` stored). Pinned with the file `1` logging writes: `None` at
the default protocol writes `\x80\x05` then `N.` (one frame under 4 bytes, no `FRAME`), at 0
`N` then `.`, at 2 `\x80\x02`, `N`, `.`; a class at 2 `c__main__\nX\n` then `q\x00`; protocol 6
and a file without `write` raise with nothing written. -/
def DumpFnSpec : Prop :=
  (∀ (I : IEnv) (isAttr : PyExc → Bool) (getW : PM FileW) (E : SEnv) (a : IArgs) (o : Nat) (s : PS),
    pDumpFn I isAttr getW E a o s =
      match pInit I isAttr getW a s with
      | .error e s1 => .error e s1
      | .ok r s1 => pDump r.fw "_Pickler" (fun x spid => pSave r.fw E x spid) o
          { s1 with frame := none, memo := [], memoId := r.memoId, proto := r.proto, bin := r.bin,
                    fast := false, inited := true,
                    user := ("fix_imports", r.fix) :: (match r.bufcb with
                      | some b => [("_buffer_callback", b)] | none => []) ++ s1.user }) ∧
  rLog (pDumpFn I1 isAttr1 (getW1 1) (E0 logFw) (ini .none) 0 {}) = [("write?", [1]), ("w", [0x80, 5]), ("w", [0x4e, 0x2e])] ∧
  rLog (pDumpFn I1 isAttr1 (getW1 1) (E0 logFw) (ini (.int 0)) 0 {}) = [("write?", [1]), ("w", [0x4e]), ("w", [0x2e])] ∧
  rLog (pDumpFn I1 isAttr1 (getW1 1) (E0 logFw) (ini (.int 2)) 0 {}) = [("write?", [1]), ("w", [0x80, 2]), ("w", [0x4e]), ("w", [0x2e])] ∧
  rLog (pDumpFn I1 isAttr1 (getW1 1) (E0 logFw) (ini (.int 2)) 5 {}) =
    [("write?", [1]), ("w", [0x80, 2]), ("w", gl "__main__" ++ ln "X"), ("w", [0x71, 0]), ("w", [0x2e])] ∧
  rExc (pDumpFn I1 isAttr1 (getW1 1) (E0 logFw) (ini (.int 6)) 0 {}) = vErr "pickle protocol must be <= 5" ∧
  rLog (pDumpFn I1 isAttr1 (getW1 2) (E0 logFw) (ini (.int 2)) 0 {}) = [("write?", [2])] ∧
  rExc (pDumpFn I1 isAttr1 (getW1 2) (E0 logFw) (ini (.int 2)) 0 {}) = some ⟨.typeError "file must have a 'write' attribute", [], []⟩

theorem dumpFnSpec_proven : DumpFnSpec :=
  ⟨fun _ _ _ _ _ _ _ => rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

def dRes (r : EStateM.Result PErr PS Bytes) : Option (List Nat) :=
  match r with | .ok b _ => some (b.map UInt8.toNat) | .error _ _ => none

def dOut (r : EStateM.Result PErr PS Bytes) : List Nat :=
  match r with | .ok _ s => s.out.map UInt8.toNat | .error _ s => s.out.map UInt8.toNat

/-- **`_dumps(obj, protocol=None, *, fix_imports=True, buffer_callback=None)`**
(`Lib/pickle.py:1896-1902`), for every `__init__` and `save()` environment and state: a new
`io.BytesIO` (its `write` appends; the lookup of `f.write` cannot fail), `_Pickler(f, ...)` and
`dump(obj)` as `_dump` does, then `f.getvalue()`: the bytes every write appended, in order; an
exception propagates; the caller's `BytesIO` (`out`) is left as it was. Pinned: `None` at
protocols 0 to 4 and the default gives what CPython's `pickle._dumps` gives (`b'N.'`, `b'N.'`,
`b'\x80\x02N.'`, `b'\x80\x03N.'`, `b'\x80\x04N.'`, `b'\x80\x05N.'`), a class
at 0 is `c__main__\nX\np0\n.` (as in CPython) and at 4, where `E0`'s `save_global` still writes a `GLOBAL` line (CPython writes `STACK_GLOBAL`), a `FRAME` wraps the 14 bytes; `buffer_callback` at
4 and protocol 6 raise. -/
def DumpsSpec : Prop :=
  (∀ (I : IEnv) (E : SEnv) (a : IArgs) (o : Nat) (s : PS), pDumps I E a o s =
    match pDumpFn I (fun _ => false) (fun t => .ok bioW t) E a o { s with out := [] } with
    | .error e s1 => .error e { s1 with out := s.out }
    | .ok _ s1 => .ok s1.out { s1 with out := s.out }) ∧
  (∀ (d : Bytes) (s : PS), bioW d s = .ok () { s with out := s.out ++ d }) ∧
  dRes (pDumps I1 (E0 bioW) (ini (.int 0)) 0 {}) = some [0x4e, 0x2e] ∧
  dRes (pDumps I1 (E0 bioW) (ini (.int 1)) 0 {}) = some [0x4e, 0x2e] ∧
  dRes (pDumps I1 (E0 bioW) (ini (.int 2)) 0 {}) = some [0x80, 2, 0x4e, 0x2e] ∧
  dRes (pDumps I1 (E0 bioW) (ini (.int 3)) 0 {}) = some [0x80, 3, 0x4e, 0x2e] ∧
  dRes (pDumps I1 (E0 bioW) (ini (.int 4)) 0 {}) = some [0x80, 4, 0x4e, 0x2e] ∧
  dRes (pDumps I1 (E0 bioW) (ini .none) 0 {}) = some [0x80, 5, 0x4e, 0x2e] ∧
  dRes (pDumps I1 (E0 bioW) (ini (.int 0)) 5 {}) = some (gl "__main__" ++ ln "X" ++ [0x70, 0x30, 10, 0x2e]) ∧
  dRes (pDumps I1 (E0 bioW) (ini (.int 4)) 5 {}) =
    some ([0x80, 4, 0x95, 14, 0, 0, 0, 0, 0, 0, 0] ++ gl "__main__" ++ ln "X" ++ [0x94, 0x2e]) ∧
  rExc (pDumps I1 (E0 bioW) (ini (.int 4) 2 (some 9)) 0 {}) = vErr "buffer_callback needs protocol >= 5" ∧
  rExc (pDumps I1 (E0 bioW) (ini (.int 6)) 0 {}) = vErr "pickle protocol must be <= 5" ∧
  dOut (pDumps I1 (E0 bioW) (ini (.int 2)) 0 { out := [7] }) = [7]

theorem dumpsSpec_proven : DumpsSpec :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## `_main` -/

/-- An `argparse` (or `open`) call as the logs show it: positional arguments, then `key=value`. -/
def fmtCall (c : ArgCall) : String :=
  String.intercalate " " (c.pos ++ c.kw.map fun kv => kv.1 ++ "=" ++ kv.2)

/-- A parser spec as the logs show it: the constructor call, then each `add_argument` call. -/
def fmtSpec (p : ParserSpec) : String :=
  "(" ++ String.intercalate "; " (fmtCall p.ctor :: p.added.map fmtCall) ++ ")"

/-- `parse_args`' argument as the logs show it. -/
def fmtArgs : Option (List String) → String
  | none => "None"
  | some l => "[" ++ String.intercalate ", " l ++ "]"

/-- The class name of an exception, for the `__exit__` log. -/
def excName (e : PErr) : String :=
  match e.exc with
  | .named n _ => n
  | _ => "?"

/-- What `argparse` does with a parser holding one positional and an option-free argument list:
`nargs='+'` needs one or more (else the usage error, `SystemExit(2)`), `'*'` takes any number,
no `nargs` exactly one; anything else is a usage error here. -/
def miniParse (p : ParserSpec) (argv : List String) : Option (List (String × List String)) :=
  match p.added with
  | [a] =>
    match a.pos with
    | [name] =>
      let n := a.kw.lookup "nargs"
      if n = some "+" then (if argv = [] then none else some [(name, argv)])
      else if n = some "*" then some [(name, argv)]
      else if n = none then (if argv.length = 1 then some [(name, argv)] else none)
      else none
    | _ => none
  | _ => none

/-- A concrete environment whose every action logs all its arguments, by value (strings, the
parser spec) or by identity (object ids): `parse_args` runs `miniParse` on the parser it
receives (`None` is `['a']`), raising `SystemExit(2)` on a usage error; `sys.stdin` is `80`, its
`buffer` `90` (any other attribute `AttributeError`); `open` answers the manager `91` for `'a'`,
`92` for `'b'`, `94` for `'s'`, `95` for `'e'`, and raises `FileNotFoundError` otherwise;
entering manager `m` answers the file `m + 10` (`95` raises `PermissionError`); `load` answers
`100 + file` but raises `UnpicklingError` on `102` and `104`; `__exit__` answers true (suppress)
only for `94`, and raises `OSError` for `92` when `cerr`. -/
def M1 (cerr : Bool := false) : MEnv where
  imp m := fun s => .ok () (logAdd ("import " ++ m) [] s)
  newParser c := fun s => .ok () (logAdd ("ArgumentParser " ++ fmtCall c) [] s)
  addArgument p c := fun s => .ok () (logAdd ("add_argument " ++ fmtCall c ++ " on " ++ fmtSpec p) [] s)
  parse p a := fun s =>
    let s' := logAdd ("parse_args " ++ fmtArgs a ++ " on " ++ fmtSpec p) [] s
    match miniParse p (a.getD ["a"]) with
    | none => .error ⟨.named "SystemExit" "2", [], []⟩ s'
    | some ns => .ok ns s'
  sysAttr n := fun s =>
    let s' := logAdd ("sys." ++ n) [] s
    if n = "stdin" then .ok 80 s' else .error ⟨.named "AttributeError" n, [], []⟩ s'
  getAttr o n := fun s =>
    let s' := logAdd ("getattr " ++ n) [o] s
    if o = 80 ∧ n = "buffer" then .ok 90 s' else .error ⟨.named "AttributeError" n, [], []⟩ s'
  openF c := fun s =>
    let s' := logAdd ("open " ++ fmtCall c) [] s
    let fn := c.pos.headD ""
    if fn = "a" then .ok 91 s' else if fn = "b" then .ok 92 s'
    else if fn = "s" then .ok 94 s' else if fn = "e" then .ok 95 s'
    else .error ⟨.named "FileNotFoundError" fn, [], []⟩ s'
  enter m := fun s =>
    let s' := logAdd "enter" [m] s
    if m = 95 then .error ⟨.named "PermissionError" "e", [], []⟩ s' else .ok (m + 10) s'
  exit m eo := fun s =>
    let s' := logAdd ("exit" ++ (match eo with | none => "" | some e => " " ++ excName e)) [m] s
    if cerr ∧ m = 92 then .error ⟨.named "OSError" "c", [], []⟩ s' else .ok (m = 94) s'
  load f := fun s =>
    let s' := logAdd "load" [f] s
    if f = 102 ∨ f = 104 then .error ⟨.named "UnpicklingError" "bad", [], []⟩ s' else .ok (100 + f) s'
  pprint v := fun s => .ok () (logAdd "pprint" [v] s)

/-- `M1` whose `parse_args` answers a `Namespace` without `pickle_file`. -/
def M2 : MEnv := { M1 with parse := fun _ _ s => .ok [("pickle", ["a"])] s }

def mLog (r : EStateM.Result PErr PS Unit) : List String := (rLog r).map fun e => e.1 ++ toString e.2

/-- The log prefix every run of `_main` on `M1` shares: the imports, the parser built with
`_main`'s literal arguments, `parse_args` of that parser with the given argument. -/
def mHead (a : String) : List String :=
  ["import argparse[]", "import pprint[]",
   "ArgumentParser description=display contents of the pickle files[]",
   "add_argument pickle_file nargs=+ help=the pickle file on (description=display contents of the pickle files)[]",
   "parse_args " ++ a ++ " on (description=display contents of the pickle files; pickle_file nargs=+ help=the pickle file)[]"]

/-- **`_main(args=None)`** (`Lib/pickle.py:1935-1951`), for every import, `ArgumentParser`,
`add_argument`, `parse_args`, `sys` attribute, attribute read, `open`, `with` entry and exit,
`load` and `pprint` (each any action) and state: `import argparse`, `import pprint`,
`ArgumentParser(description='display contents of the pickle files')`,
`add_argument('pickle_file', nargs='+', help='the pickle file')` on that parser,
`parse_args(args)` of exactly that parser (its `SystemExit` propagates), the `pickle_file`
attribute of the namespace (else `AttributeError`), then for each name in order: `'-'` loads
from `sys.stdin.buffer` (no `open`); any other name is `open(fn, 'rb')`, entered (no `__exit__`
if that raises), `load` of the entered value, `__exit__` with `None`s or with the `load` error
(its own error replacing it, a true answer suppressing it and leaving `obj` as it was, unbound
on the first file); then `pprint.pprint(obj)`. The first exception stops the loop after the
earlier objects were printed. Pinned on `M1`, which logs every argument of every call. -/
def MainSpec : Prop :=
  (∀ (M : MEnv) (args : Option (List String)) (s : PS), pMain M args s =
    match M.imp "argparse" s with
    | .error e s1 => .error e s1
    | .ok _ s1 =>
      match M.imp "pprint" s1 with
      | .error e s2 => .error e s2
      | .ok _ s2 =>
        match M.newParser ⟨[], [("description", "display contents of the pickle files")]⟩ s2 with
        | .error e s3 => .error e s3
        | .ok _ s3 =>
          match M.addArgument ⟨⟨[], [("description", "display contents of the pickle files")]⟩, []⟩
              ⟨["pickle_file"], [("nargs", "+"), ("help", "the pickle file")]⟩ s3 with
          | .error e s4 => .error e s4
          | .ok _ s4 =>
            match M.parse ⟨⟨[], [("description", "display contents of the pickle files")]⟩,
                [⟨["pickle_file"], [("nargs", "+"), ("help", "the pickle file")]⟩]⟩ args s4 with
            | .error e s5 => .error e s5
            | .ok ns s5 =>
              match nsGet ns "pickle_file" s5 with
              | .error e s6 => .error e s6
              | .ok fns s6 => mainLoop M none fns s6) ∧
  (∀ (ns : List (String × List String)) (s : PS), nsGet ns "pickle_file" s =
    match ns.lookup "pickle_file" with
    | some v => .ok v s
    | none => .error ⟨.named "AttributeError"
        "'Namespace' object has no attribute 'pickle_file'", [], []⟩ s) ∧
  (∀ (M : MEnv) (obj : Option Nat) (s : PS), mainLoop M obj [] s = .ok () s) ∧
  (∀ (M : MEnv) (obj : Option Nat) (fn : String) (rest : List String) (s : PS),
    mainLoop M obj (fn :: rest) s =
    match (if fn = "-" then
        match M.sysAttr "stdin" s with
        | .error e s1 => .error e s1
        | .ok i s1 =>
          match M.getAttr i "buffer" s1 with
          | .error e s2 => .error e s2
          | .ok b s2 =>
            match M.load b s2 with
            | .error e s3 => .error e s3
            | .ok v s3 => .ok (some v) s3
      else withOpen M fn s : EStateM.Result PErr PS (Option Nat)) with
    | .error e s1 => .error e s1
    | .ok o s1 =>
      match o <|> obj with
      | none => .error ⟨.named "UnboundLocalError"
          "cannot access local variable 'obj' where it is not associated with a value", [], []⟩ s1
      | some v =>
        match M.pprint v s1 with
        | .error e s2 => .error e s2
        | .ok _ s2 => mainLoop M (some v) rest s2) ∧
  (∀ (M : MEnv) (fn : String) (s : PS), withOpen M fn s =
    match M.openF ⟨[fn, "rb"], []⟩ s with
    | .error e s1 => .error e s1
    | .ok m s1 =>
      match M.enter m s1 with
      | .error e s2 => .error e s2
      | .ok f s2 =>
        match M.load f s2 with
        | .ok v s3 =>
          match M.exit m none s3 with
          | .error e s4 => .error e s4
          | .ok _ s4 => .ok (some v) s4
        | .error e s3 =>
          match M.exit m (some e) s3 with
          | .error e2 s4 => .error e2 s4
          | .ok true s4 => .ok none s4
          | .ok false s4 => .error e s4) ∧
  mLog (pMain (M1) (some ["a", "-"]) {}) =
    mHead "[a, -]" ++ ["open a rb[]", "enter[91]", "load[101]", "exit[91]", "pprint[201]",
      "sys.stdin[]", "getattr buffer[80]", "load[90]", "pprint[190]"] ∧
  rExc (pMain (M1) (some ["a", "-"]) {}) = none ∧
  mLog (pMain (M1) none {}) =
    mHead "None" ++ ["open a rb[]", "enter[91]", "load[101]", "exit[91]", "pprint[201]"] ∧
  mLog (pMain (M1) (some []) {}) = mHead "[]" ∧
  rExc (pMain (M1) (some []) {}) = some ⟨.named "SystemExit" "2", [], []⟩ ∧
  mLog (pMain (M1) (some ["a", "b", "a"]) {}) =
    mHead "[a, b, a]" ++ ["open a rb[]", "enter[91]", "load[101]", "exit[91]", "pprint[201]",
      "open b rb[]", "enter[92]", "load[102]", "exit UnpicklingError[92]"] ∧
  rExc (pMain (M1) (some ["a", "b", "a"]) {}) = some ⟨.named "UnpicklingError" "bad", [], []⟩ ∧
  rExc (pMain (M1 true) (some ["b"]) {}) = some ⟨.named "OSError" "c", [], []⟩ ∧
  mLog (pMain (M1) (some ["x"]) {}) = mHead "[x]" ++ ["open x rb[]"] ∧
  rExc (pMain (M1) (some ["x"]) {}) = some ⟨.named "FileNotFoundError" "x", [], []⟩ ∧
  mLog (pMain (M1) (some ["e"]) {}) = mHead "[e]" ++ ["open e rb[]", "enter[95]"] ∧
  rExc (pMain (M1) (some ["e"]) {}) = some ⟨.named "PermissionError" "e", [], []⟩ ∧
  mLog (pMain (M1) (some ["s"]) {}) =
    mHead "[s]" ++ ["open s rb[]", "enter[94]", "load[104]", "exit UnpicklingError[94]"] ∧
  rExc (pMain (M1) (some ["s"]) {}) = some unboundObj ∧
  mLog (pMain (M1) (some ["a", "s"]) {}) =
    mHead "[a, s]" ++ ["open a rb[]", "enter[91]", "load[101]", "exit[91]", "pprint[201]",
      "open s rb[]", "enter[94]", "load[104]", "exit UnpicklingError[94]", "pprint[201]"] ∧
  rExc (pMain (M1) (some ["a", "s"]) {}) = none ∧
  rExc (pMain M2 (some ["a"]) {}) =
    some ⟨.named "AttributeError" "'Namespace' object has no attribute 'pickle_file'", [], []⟩

theorem mainSpec_proven : MainSpec :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

end PyLean.Pickle.P
