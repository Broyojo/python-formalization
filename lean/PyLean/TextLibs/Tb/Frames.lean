import PyLean.TextLibs.Tb.CallsSpec

/-!
Bodies of Lib/traceback.py, `FrameSummary`, the walkers, `StackSummary` but for `format_frame_summary` and `_should_show_carets`, and
`_ExceptionPrintContext`. `self` is any object: its attributes are steps, as those of other objects are.

A generator is its body with a program `yld` for `yield`: what whoever runs the generator does with the value until the next one is asked for, which
can be anything, or an exception if it is closed or an exception is thrown into it.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

section
variable {U O : Type} (W : World U O)

/-- `a[i]`, `a + b`, `a == b` -/
def item (a : O) (i : Int) : M U O := W.call "_[_]" [a, W.int i]
def add (a b : O) : M U O := W.call "_ + _" [a, b]

/-! ### `FrameSummary` -/

structure FrameArgs (O : Type) where
  filename : O
  lineno : O
  name : O
  lookupLine : Opt O := none
  locals : Opt O := none
  line : Opt O := none
  endLineno : Opt O := none
  colno : Opt O := none
  endColno : Opt O := none
  code : Opt O := none
/-- `{k: _safe_string(v, 'local', func=repr) for k, v in locals.items()}` -/
def localsDict (n : Nat) (l : O) : M U O := do
  let x ← W.call "_.items()" [l]
  let it ← W.call "iter(_)" [x]
  let d ← W.call "{}" []
  forX W (fun d x => do
    let p ← W.pair x
    let t ← W.call "_safe_string(_, _, func=repr)" [p.2, W.str (cs "local")]
    W.call "{**_, _: _}" [d, p.1, t]) it n d
/-- `FrameSummary.__init__`, :342-366 -/
def frameInit (n : Nat) (self : O) (a : FrameArgs O) : M U Unit := do
  W.setattr "filename" self a.filename
  W.setattr "lineno" self a.lineno
  W.setattr "end_lineno" self (if W.isNone (a.endLineno.getD W.none) = true then a.lineno else a.endLineno.getD W.none)
  W.setattr "colno" self (a.colno.getD W.none)
  W.setattr "end_colno" self (a.endColno.getD W.none)
  W.setattr "name" self a.name
  W.setattr "_code" self (a.code.getD W.none)
  W.setattr "_lines" self (a.line.getD W.none)
  W.setattr "_lines_dedented" self W.none
  let look ← W.truth (a.lookupLine.getD (W.bool true))
  let _ ← if look = true then W.attr "line" self else pure W.none
  let some_ ← W.truth (a.locals.getD W.none)
  let d ← if some_ = true then localsDict W n (a.locals.getD W.none) else pure W.none
  W.setattr "locals" self d
/-- `self.a == other.a` -/
def eqAttr (n : String) (a b : O) : M U O := do W.call "_ == _" [← W.attr n a, ← W.attr n b]
/-- `x and y` -/
def andX (x y : M U O) : M U O := do
  let a ← x
  let t ← W.truth a
  if t = true then y else pure a
/-- `(self.filename, self.lineno, self.name, self.line)`, or `[...]` -/
def fields (mk : List O → O) (self : O) : M U O := do
  let a ← W.attr "filename" self
  let b ← W.attr "lineno" self
  let c ← W.attr "name" self
  let d ← W.attr "line" self
  return mk [a, b, c, d]
/-- `FrameSummary.__eq__`, :368-376 -/
def frameEq (self other : O) : M U O := do
  let f ← W.test "isinstance(_, FrameSummary)" [other]
  if f = true then andX W (eqAttr W "filename" self other) (andX W (eqAttr W "lineno" self other) (andX W (eqAttr W "name" self other) (eqAttr W "locals" self other)))
  else
    let t ← W.test "isinstance(_, tuple)" [other]
    if t = true then
      let x ← fields W W.tup self
      W.call "_ == _" [x, other]
    else pure W.notImplemented
/-- `FrameSummary.__getitem__`, :378-379; `__iter__`, :381-382 -/
def frameGetitem (self pos : O) : M U O := do W.call "_[_]" [← fields W W.tup self, pos]
def frameIter (self : O) : M U O := do W.call "iter(_)" [← fields W W.lst self]
/-- `FrameSummary.__repr__`, :384-386 -/
def frameRepr (self : O) : M U T := do
  let a ← W.attr "filename" self
  let b ← W.attr "lineno" self
  let c ← W.attr "name" self
  return cs "<FrameSummary file " ++ (← W.text a) ++ cs ", line " ++ (← W.text b) ++ cs " in " ++ (← W.text c) ++ cs ">"
/-- `FrameSummary.__len__`, :388-389 -/
def frameLen (_ : O) : Int := 4
/-- `self.a is None` -/
def attrNone (n : String) (self : O) : M U Bool := do return W.isNone (← W.attr n self)
/-- The condition of `_set_lines`, :392-396 -/
def linesMissing (self : O) : M U Bool := do
  let a ← attrNone W "_lines" self
  if a = false then return false
  let b ← attrNone W "lineno" self
  if b = true then return false
  let c ← attrNone W "end_lineno" self
  return !c
/-- `not line and self._code is not None and self.filename.startswith("<")`, :401 -/
def fromCode (self line : O) : M U Bool := do
  let a ← W.truth line
  if a = true then return false
  let b ← attrNone W "_code" self
  if b = true then return false
  W.truth (← W.call "_.startswith(_)" [← W.attr "filename" self, W.str (cs "<")])
/-- `FrameSummary._set_lines`, :391-404 -/
def setLines (n : Nat) (self : O) : M U Unit := do
  let go ← linesMissing W self
  if go = true then
    let a ← W.attr "lineno" self
    let e ← W.attr "end_lineno" self
    let r ← W.call "range(_, _)" [a, ← add W e (W.int 1)]
    let it ← W.call "iter(_)" [r]
    let lines ← forX W (fun (lines : List O) lineno => do
      let f ← W.attr "filename" self
      let line ← W.call "_.rstrip()" [← W.call "linecache.getline(_, _)" [f, lineno]]
      let c ← fromCode W self line
      let line ← if c = true then do
          let co ← W.attr "_code" self
          W.call "_.rstrip()" [← W.call "linecache._getline_from_code(_, _)" [co, lineno]]
        else pure line
      return lines ++ [line]) it n []
    let t ← W.call "'\\n'.join(_)" [W.lst lines]
    W.setattr "_lines" self (← add W t (W.str [10]))
/-- `FrameSummary._original_lines`, :407-410 -/
def originalLines (self : O) : M U O := do
  let _ ← W.call "_._set_lines()" [self]
  W.attr "_lines" self
/-- `FrameSummary._dedented_lines`, :413-418 -/
def dedentedLines (self : O) : M U O := do
  let _ ← W.call "_._set_lines()" [self]
  let a ← attrNone W "_lines_dedented" self
  let b ← if a = true then attrNone W "_lines" self else pure true
  if b = false then
    W.setattr "_lines_dedented" self (← W.call "textwrap.dedent(_)" [← W.attr "_lines" self])
  W.attr "_lines_dedented" self
/-- `FrameSummary.line`, :421-426 -/
def frameLine (self : O) : M U O := do
  let _ ← W.call "_._set_lines()" [self]
  let a ← attrNone W "_lines" self
  if a = true then return W.none
  else
    let p ← W.call "_.partition(_)" [← W.attr "_lines" self, W.str [10]]
    W.call "_.strip()" [← item W p 0]

/-! ### The walkers -/

/-- `walk_stack(f)`, :429-443: the frame that the generator which it returns begins with. -/
def walkStack (f : O) : M U O := frameOr W f
/-- `walk_stack_generator(frame)`, :438-441 -/
def walkStackGen (n : Nat) (yld : O → M U Unit) (f : O) : M U Unit := whileX (fun f => do
  if W.isNone f = true then return .inr ()
  else
    let l ← W.attr "f_lineno" f
    yld (W.tup [f, l])
    return .inl (← W.attr "f_back" f)) n f
/-- `walk_tb(tb)`, :446-454 -/
def walkTb (n : Nat) (yld : O → M U Unit) (tb : O) : M U Unit := whileX (fun tb => do
  if W.isNone tb = true then return .inr ()
  else
    let f ← W.attr "tb_frame" tb
    let l ← W.attr "tb_lineno" tb
    yld (W.tup [f, l])
    return .inl (← W.attr "tb_next" tb)) n tb
/-- `_walk_tb_with_full_positions(tb)`, :457-468 -/
def walkFull (n : Nat) (yld : O → M U Unit) (tb : O) : M U Unit := whileX (fun tb => do
  if W.isNone tb = true then return .inr ()
  else
    let f ← W.attr "tb_frame" tb
    let co ← W.attr "f_code" f
    let i ← W.attr "tb_lasti" tb
    let p ← W.call "_get_code_position(_, _)" [co, i]
    let first ← item W p 0
    let f ← W.attr "tb_frame" tb
    let p ← if W.isNone first = true then do
        let l ← W.attr "tb_lineno" tb
        add W (W.tup [l]) (← W.call "_[_:]" [p, W.int 1])
      else pure p
    yld (W.tup [f, p])
    return .inl (← W.attr "tb_next" tb)) n tb
/-- `_get_code_position(code, instruction_index)`, :471-475 -/
def codePosition (code i : O) : M U O := do
  let neg ← W.test "_ < _" [i, W.int 0]
  if neg = true then return W.tup [W.none, W.none, W.none, W.none]
  else
    let g ← W.call "_.co_positions()" [code]
    let k ← W.call "_ // _" [i, W.int 2]
    W.call "next(_)" [← W.call "itertools.islice(_, _, _)" [g, k, W.none]]

/-! ### `StackSummary` -/

/-- `StackSummary.extract(klass, frame_gen, *, limit=None, lookup_lines=True, capture_locals=False)`, :485-504; the generator that it makes is the next. -/
def extract (klass gen : O) (limit lookup capture : Opt O) : M U O := do
  let g ← W.call "extended_frame_gen()" [gen]
  W.call "_._extract_from_extended_frame_gen(_, limit=_, lookup_lines=_, capture_locals=_)"
    [klass, g, limit.getD W.none, lookup.getD (W.bool true), capture.getD (W.bool false)]
/-- `extended_frame_gen()`, :498-500 -/
def extendedGen (n : Nat) (yld : O → M U Unit) (gen : O) : M U Unit := do
  let it ← W.call "iter(_)" [gen]
  forX W (fun _ x => do
    let p ← W.pair x
    yld (W.tup [p.1, W.tup [p.2, W.none, W.none, W.none]])) it n ()
/-- `if limit is None or builtin_limit: ...`, :514-517 -/
def limitOf (limit : O) : M U O := do
  if (W.isNone limit || W.same limit W.builtinLimit) = true then
    let l ← W.call "getattr(sys, 'tracebacklimit', None)" []
    if W.isNone l = true then return l
    else
      let neg ← W.test "_ < _" [l, W.int 0]
      return if neg = true then W.int 0 else l
  else return limit
/-- `if limit is not None: ...`, :518-525 -/
def cut (builtin : Bool) (limit gen : O) : M U O := do
  if W.isNone limit = true then return gen
  else if builtin = true then
    let t ← W.call "tuple(_)" [gen]
    let k ← W.call "len(_)" [t]
    W.call "_[_:]" [t, ← W.call "_ - _" [k, limit]]
  else
    let pos ← W.test "_ >= _" [limit, W.int 0]
    if pos = true then W.call "itertools.islice(_, _)" [gen, limit]
    else W.call "collections.deque(_, maxlen=_)" [gen, ← W.call "-_" [limit]]
/-- One pass of the loop over the frames, :529-546 -/
def oneFrame (capture result fnames x : O) : M U Unit := do
  let p ← W.pair x
  let (lineno, endLineno, colno, endColno) ← W.quad p.2
  let f := p.1
  let co ← W.attr "f_code" f
  let filename ← W.attr "co_filename" co
  let name ← W.attr "co_name" co
  let _ ← W.call "_.add(_)" [fnames, filename]
  let _ ← W.call "linecache.lazycache(_, _)" [filename, ← W.attr "f_globals" f]
  let c ← W.truth capture
  let l ← if c = true then W.attr "f_locals" f else pure W.none
  let s ← W.call "FrameSummary(_, _, _, lookup_line=_, locals=_, end_lineno=_, colno=_, end_colno=_, _code=_)"
    [filename, lineno, name, W.bool false, l, endLineno, colno, endColno, ← W.attr "f_code" f]
  let _ ← W.call "_.append(_)" [result, s]
/-- `StackSummary._extract_from_extended_frame_gen`, :507-554 -/
def extractExt (n : Nat) (klass gen : O) (limit lookup capture : Opt O) : M U O := do
  let limit := limit.getD W.none
  let builtin := W.same limit W.builtinLimit
  let limit ← limitOf W limit
  let gen ← cut W builtin limit gen
  let result ← W.call "_()" [klass]
  let fnames ← W.call "set()" []
  let it ← W.call "iter(_)" [gen]
  forX W (fun _ x => oneFrame W (capture.getD (W.bool false)) result fnames x) it n ()
  let it ← W.call "iter(_)" [fnames]
  forX W (fun _ x => do let _ ← W.call "linecache.checkcache(_)" [x]) it n ()
  let l ← W.truth (lookup.getD (W.bool true))
  if l = true then
    let it ← W.call "iter(_)" [result]
    forX W (fun _ x => do let _ ← W.attr "line" x) it n ()
  return result
/-- `StackSummary.from_list(klass, a_list)`, :557-573 -/
def fromList (n : Nat) (l : O) : M U O := do
  let result ← W.call "StackSummary()" []
  let it ← W.call "iter(_)" [l]
  forX W (fun _ x => do
    let f ← W.test "isinstance(_, FrameSummary)" [x]
    if f = true then let _ ← W.call "_.append(_)" [result, x]
    else
      let (a, b, c, d) ← W.quad x
      let s ← W.call "FrameSummary(_, _, _, line=_)" [a, b, c, d]
      let _ ← W.call "_.append(_)" [result, s]) it n ()
  return result
/-- `_RECURSIVE_CUTOFF`, :478 -/
def cutoff : Nat := 3
def dec (n : Nat) : T := (Nat.toDigits 10 n).map Char.toNat
/-- `[Previous line repeated ...]`, :818-822 -/
def repeated (count : Nat) : T := let c := count - cutoff
  cs "  [Previous line repeated " ++ dec c ++ cs " more time" ++ (if c > 1 then cs "s" else []) ++ cs "]\n"
/-- The variables of the loop: `result`, `last_file`, `last_line`, `last_name`, `count`. -/
structure Loop (O : Type) where
  out : List O := []
  file : O
  line : O
  name : O
  count : Nat := 0
/-- `last is None or last != self.a` -/
def changed (last : O) (n : String) (f : O) : M U Bool := do
  if W.isNone last = true then return true else W.test "_ != _" [last, ← W.attr n f]
/-- One pass of the loop of `format`, :811-830 -/
def formatStep (self colorize : O) (b : Loop O) (f : O) : M U (Loop O) := do
  let t ← W.call "_.format_frame_summary(_, colorize=_)" [self, f, colorize]
  if W.isNone t = true then return b
  else
    let c ← changed W b.file "filename" f
    let c ← if c = true then pure true else changed W b.line "lineno" f
    let c ← if c = true then pure true else changed W b.name "name" f
    let b ← if c = true then do
        let out := if b.count > cutoff then b.out ++ [W.str (repeated b.count)] else b.out
        let x ← W.attr "filename" f
        let y ← W.attr "lineno" f
        let z ← W.attr "name" f
        pure ⟨out, x, y, z, 0⟩
      else pure b
    return { b with count := b.count + 1, out := if b.count + 1 > cutoff then b.out else b.out ++ [t] }
/-- `StackSummary.format(self, **kwargs)`, :792-838 -/
def stackFormat (n : Nat) (self : O) (colorize : Opt O) : M U O := do
  let it ← W.call "iter(_)" [self]
  let b ← forX W (formatStep W self (colorize.getD (W.bool false))) it n ⟨[], W.none, W.none, W.none, 0⟩
  return W.lst (if b.count > cutoff then b.out ++ [W.str (repeated b.count)] else b.out)

/-! ### `_ExceptionPrintContext`, `_format_note`, small methods of `TracebackException` -/

/-- `__init__`, :1071-1074 -/
def ctxInit (self : O) : M U Unit := do
  W.setattr "seen" self (← W.call "set()" [])
  W.setattr "exception_group_depth" self (W.int 0)
  W.setattr "need_close" self (W.bool false)
/-- `indent`, :1076-1077 -/
def ctxIndent (self : O) : M U O := do
  W.call "_ * _" [W.str [32], ← W.call "_ * _" [W.int 2, ← W.attr "exception_group_depth" self]]
/-- `emit`, :1079-1090 -/
def ctxEmit (n : Nat) (yld : O → M U Unit) (self gen : O) (margin : Opt O) : M U Unit := do
  let margin := if W.isNone (margin.getD W.none) = true then W.str (cs "|") else margin.getD W.none
  let ind ← W.call "_.indent()" [self]
  let deep ← W.truth (← W.attr "exception_group_depth" self)
  let ind ← if deep = true then do add W ind (← add W margin (W.str [32])) else pure ind
  let one ← W.test "isinstance(_, str)" [gen]
  if one = true then
    let t ← W.call "textwrap.indent(_, _, lambda line: True)" [gen, ind]
    yld t
  else
    let it ← W.call "iter(_)" [gen]
    forX W (fun _ x => do
      let t ← W.call "textwrap.indent(_, _, lambda line: True)" [x, ind]
      yld t) it n ()
/-- `_format_note(note, indent, theme)`, :1065-1067 -/
def formatNote (n : Nat) (yld : O → M U Unit) (note ind theme : O) : M U Unit := do
  let l ← W.call "_.split(_)" [note, W.str [10]]
  let it ← W.call "iter(_)" [l]
  forX W (fun _ x => do
    let t := (← W.text ind) ++ (← color W theme "note") ++ (← W.text x) ++ (← color W theme "reset") ++ [10]
    yld (W.str t)) it n ()
/-- `TracebackException.exc_type`, :1327-1330 -/
def excType (self : O) : M U O := do
  let _ ← W.call "warnings.warn(_, DeprecationWarning, stacklevel=_)" [W.str (cs "Deprecated in 3.13. Use exc_type_str instead."), W.int 2]
  W.attr "_exc_type" self
/-- `TracebackException.exc_type_str`, :1333-1342 -/
def excTypeStr (self : O) : M U O := do
  let h ← W.truth (← W.attr "_have_exc_type" self)
  if h = false then return W.none
  else
    let stype ← W.attr "exc_type_qualname" self
    let smod ← W.attr "exc_type_module" self
    let plain ← W.test "_ in _" [smod, W.tup [W.str (cs "__main__"), W.str (cs "builtins")]]
    if plain = true then return stype
    else
      let s ← W.test "isinstance(_, str)" [smod]
      let smod := if s = true then smod else W.str (cs "<unknown>")
      add W (← add W smod (W.str (cs "."))) stype
/-- `TracebackException._load_lines`, :1344-1347 -/
def loadLines (n : Nat) (self : O) : M U Unit := do
  let it ← W.call "iter(_)" [← W.attr "stack" self]
  forX W (fun _ x => do let _ ← W.attr "line" x) it n ()
/-- `TracebackException.__eq__`, :1349-1352; `__str__`, :1354-1355 -/
def teEq (self other : O) : M U O := do
  let t ← W.test "isinstance(_, TracebackException)" [other]
  if t = true then eqAttr W "__dict__" self other else pure W.notImplemented
def teStr (self : O) : M U O := W.attr "_str" self
end
end PyLean.TextLibs.Tb
