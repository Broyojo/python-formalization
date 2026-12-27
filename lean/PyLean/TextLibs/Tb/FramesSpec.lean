import PyLean.TextLibs.Tb.Frames

/-! What the bodies of Frames.lean do, on every path. Each statement holds of exactly one outcome. -/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

section
variable {U O α β : Type} (W : World U O)

/-- The steps one after the other: an attribute is stored. -/
def Stores (self : O) (R : Res U α) : List (String × O) → U → (U → Prop) → Prop
  | [], s, k => k s
  | (n, v) :: r, s, k => Then (W.setattr n self v s) R fun _ s => Stores self R r s k
/-- The attributes of `o` with these names, read in this order. -/
def Reads (o : O) (R : Res U α) : List String → U → (List O → U → Prop) → Prop
  | [], s, k => k [] s
  | n :: r, s, k => Then (W.attr n o s) R fun v s => Reads o R r s fun l s => k (v :: l) s
/-- A loop over what `o` gives: `step` for each item, before the next is asked for. -/
def Each (n : Nat) (R : Res U α) (o : O) (step : β → O → U → (β → U → Prop) → Prop) (b : β) (s : U) (k : β → U → Prop) : Prop :=
  Then (W.call "iter(_)" [o] s) R fun it s => ForThen W R step it k n b s
theorem each_iff (n : Nat) (R : Res U α) (o : O) {step : β → O → U → (β → U → Prop) → Prop} {body : β → O → M U β}
    (h : ∀ b x s k, step b x s k ↔ Then (body b x s) R k) (b : β) (s : U) (k : β → U → Prop) :
    Each W n R o step b s k ↔ Then (W.call "iter(_)" [o] s) R fun it s => Then (forX W body it n b s) R k := by
  unfold Each; exact then_congr fun it s => (for_iff W R h it k n b s).symm

/-! ### `FrameSummary` -/

/-- The attributes in this order: `end_lineno` is `lineno` if it is None, `_lines` is the argument `line`. Then the line is looked up, if asked for, and what
it is ignored. `locals` last: None if the argument is false, else a dict with the text of each value by `_safe_string` with `repr`. -/
def FrameInitSteps (n : Nat) (x : O × FrameArgs O) (s : U) (R : Res U Unit) : Prop :=
  let (self, a) := x
  let get (o : Opt O) : O := o.getD W.none
  let last (d : O) (s : U) : Prop := Then (W.setattr "locals" self d s) R (Ret R)
  let locals (s : U) : Prop := Then (W.truth (get a.locals) s) R fun some_ s =>
    if some_ = true then
      Then (W.call "_.items()" [get a.locals] s) R fun i s => Then (W.call "iter(_)" [i] s) R fun it s => Then (W.call "{}" [] s) R fun d s =>
        ForThen W R (fun d x s k => Then (W.pair x s) R fun p s => Then (W.call "_safe_string(_, _, func=repr)" [p.2, W.str (cs "local")] s) R fun t s =>
          Then (W.call "{**_, _: _}" [d, p.1, t] s) R k) it last n d s
    else last W.none s
  Stores W self R [("filename", a.filename), ("lineno", a.lineno), ("end_lineno", if W.isNone (get a.endLineno) = true then a.lineno else get a.endLineno), ("colno", get a.colno),
      ("end_colno", get a.endColno), ("name", a.name), ("_code", get a.code), ("_lines", get a.line), ("_lines_dedented", W.none)] s fun s =>
    Then (W.truth (a.lookupLine.getD (W.bool true)) s) R fun look s => if look = true then Then (W.attr "line" self s) R fun _ s => locals s else locals s
/-- `self.n == other.n` for each name in turn; the first answer that is false, or the last. -/
def EqChain (self other : O) (R : Res U O) : List String → U → Prop
  | [], _ => True
  | [n], s => Then (W.attr n self s) R fun a s => Then (W.attr n other s) R fun b s => R = W.call "_ == _" [a, b] s
  | n :: r, s => Then (W.attr n self s) R fun a s => Then (W.attr n other s) R fun b s => Then (W.call "_ == _" [a, b] s) R fun e s =>
      Then (W.truth e s) R fun t s => if t = true then EqChain self other R r s else Ret R e s
def four : List String := ["filename", "lineno", "name", "line"]
def FrameEqSteps (x : O × O) (s : U) (R : Res U O) : Prop :=
  Then (W.test "isinstance(_, FrameSummary)" [x.2] s) R fun f s =>
    if f = true then EqChain W x.1 x.2 R ["filename", "lineno", "name", "locals"] s
    else Then (W.test "isinstance(_, tuple)" [x.2] s) R fun t s =>
      if t = true then Reads W x.1 R four s fun l s => R = W.call "_ == _" [W.tup l, x.2] s else Ret R W.notImplemented s
def FrameGetitemSteps (x : O × O) (s : U) (R : Res U O) : Prop := Reads W x.1 R four s fun l s => R = W.call "_[_]" [W.tup l, x.2] s
def FrameIterSteps (self : O) (s : U) (R : Res U O) : Prop := Reads W self R four s fun l s => R = W.call "iter(_)" [W.lst l] s
/-- The three are read first and written then. -/
def FrameReprSteps (self : O) (s : U) (R : Res U T) : Prop :=
  Then (W.attr "filename" self s) R fun a s => Then (W.attr "lineno" self s) R fun b s => Then (W.attr "name" self s) R fun c s =>
    Then (W.text a s) R fun a s => Then (W.text b s) R fun b s => Then (W.text c s) R fun c s =>
      Ret R (cs "<FrameSummary file " ++ a ++ cs ", line " ++ b ++ cs " in " ++ c ++ cs ">") s
/-- Nothing if `_lines` is there, or `lineno` or `end_lineno` is None, each asked for only if those before do not decide. Else a line for each number from
`lineno` to `end_lineno`, without the white space at its end: from linecache, or, if that is empty, the code is known and the file name begins with <,
from the code. `_lines` is these lines, each with a newline. -/
def SetLinesSteps (n : Nat) (self : O) (s : U) (R : Res U Unit) : Prop :=
  let one (lines : List O) (lineno : O) (s : U) (k : List O → U → Prop) : Prop :=
    Then (W.attr "filename" self s) R fun f s => Then (W.call "linecache.getline(_, _)" [f, lineno] s) R fun l s => Then (W.call "_.rstrip()" [l] s) R fun line s =>
      let keep := k (lines ++ [line])
      Then (W.truth line s) R fun t s => if t = true then keep s else
        Then (W.attr "_code" self s) R fun c s => if W.isNone c = true then keep s else
          Then (W.attr "filename" self s) R fun f s => Then (W.call "_.startswith(_)" [f, W.str (cs "<")] s) R fun b s => Then (W.truth b s) R fun b s =>
            if b = true then Then (W.attr "_code" self s) R fun c s => Then (W.call "linecache._getline_from_code(_, _)" [c, lineno] s) R fun l s =>
              Then (W.call "_.rstrip()" [l] s) R fun line s => k (lines ++ [line]) s
            else keep s
  Then (W.attr "_lines" self s) R fun a s => if W.isNone a = false then Ret R () s else
    Then (W.attr "lineno" self s) R fun a s => if W.isNone a = true then Ret R () s else
      Then (W.attr "end_lineno" self s) R fun a s => if W.isNone a = true then Ret R () s else
        Then (W.attr "lineno" self s) R fun a s => Then (W.attr "end_lineno" self s) R fun e s => Then (W.call "_ + _" [e, W.int 1] s) R fun e s =>
          Then (W.call "range(_, _)" [a, e] s) R fun r s => Each W n R r one [] s fun lines s =>
            Then (W.call "'\\n'.join(_)" [W.lst lines] s) R fun t s => Then (W.call "_ + _" [t, W.str [10]] s) R fun t s => Then (W.setattr "_lines" self t s) R (Ret R)
def OriginalSteps (self : O) (s : U) (R : Res U O) : Prop := Then (W.call "_._set_lines()" [self] s) R fun _ s => R = W.attr "_lines" self s
/-- `textwrap.dedent` of the lines, once: only if there are lines and it was not done. -/
def DedentedSteps (self : O) (s : U) (R : Res U O) : Prop :=
  let last (s : U) : Prop := R = W.attr "_lines_dedented" self s
  Then (W.call "_._set_lines()" [self] s) R fun _ s => Then (W.attr "_lines_dedented" self s) R fun a s => if W.isNone a = false then last s else
    Then (W.attr "_lines" self s) R fun a s => if W.isNone a = true then last s else
      Then (W.attr "_lines" self s) R fun a s => Then (W.call "textwrap.dedent(_)" [a] s) R fun t s => Then (W.setattr "_lines_dedented" self t s) R fun _ s => last s
/-- None without lines; else what is before the first newline, stripped. -/
def LineSteps (self : O) (s : U) (R : Res U O) : Prop :=
  Then (W.call "_._set_lines()" [self] s) R fun _ s => Then (W.attr "_lines" self s) R fun a s => if W.isNone a = true then Ret R W.none s else
    Then (W.attr "_lines" self s) R fun a s => Then (W.call "_.partition(_)" [a, W.str [10]] s) R fun p s => Then (W.call "_[_]" [p, W.int 0] s) R fun l s =>
      R = W.call "_.strip()" [l] s

/-! ### The walkers -/

/-- From `o`, along `link`, until None: `pass` gives the value to yield, and the link is read only when the generator goes on. -/
def Along (yld : O → M U Unit) (link : String) (pass : O → U → (O → U → Prop) → Prop) (n : Nat) (o : O) (s : U) (R : Res U Unit) : Prop :=
  WhileThen (γ := Unit) R (fun o s k => if W.isNone o = true then k (.inr ()) s else
    pass o s fun v s => Then (yld v s) R fun _ s => Then (W.attr link o s) R fun o s => k (.inl o) s) (Ret R) n o s
def WalkStackSteps (yld : O → M U Unit) (n : Nat) (f : O) (s : U) (R : Res U Unit) : Prop :=
  Along W yld "f_back" (fun f s k => Then (W.attr "f_lineno" f s) R fun l s => k (W.tup [f, l]) s) n f s R
def WalkTbSteps (yld : O → M U Unit) (n : Nat) (tb : O) (s : U) (R : Res U Unit) : Prop :=
  Along W yld "tb_next" (fun tb s k => Then (W.attr "tb_frame" tb s) R fun f s => Then (W.attr "tb_lineno" tb s) R fun l s => k (W.tup [f, l]) s) n tb s R
/-- The positions of the instruction `tb_lasti`; `tb_lineno` in the place of the first if that is None. -/
def WalkFullSteps (yld : O → M U Unit) (n : Nat) (tb : O) (s : U) (R : Res U Unit) : Prop :=
  Along W yld "tb_next" (fun tb s k => Then (W.attr "tb_frame" tb s) R fun f s => Then (W.attr "f_code" f s) R fun co s => Then (W.attr "tb_lasti" tb s) R fun i s =>
    Then (W.call "_get_code_position(_, _)" [co, i] s) R fun p s => Then (W.call "_[_]" [p, W.int 0] s) R fun first s => Then (W.attr "tb_frame" tb s) R fun f s =>
      if W.isNone first = true then Then (W.attr "tb_lineno" tb s) R fun l s => Then (W.call "_[_:]" [p, W.int 1] s) R fun r s =>
        Then (W.call "_ + _" [W.tup [l], r] s) R fun p s => k (W.tup [f, p]) s
      else k (W.tup [f, p]) s) n tb s R
/-- The item `i // 2` of `co_positions()`; four times None for a negative `i`. -/
def PositionSteps (x : O × O) (s : U) (R : Res U O) : Prop :=
  Then (W.test "_ < _" [x.2, W.int 0] s) R fun neg s => if neg = true then Ret R (W.tup [W.none, W.none, W.none, W.none]) s else
    Then (W.call "_.co_positions()" [x.1] s) R fun g s => Then (W.call "_ // _" [x.2, W.int 2] s) R fun k s =>
      Then (W.call "itertools.islice(_, _, _)" [g, k, W.none] s) R fun i s => R = W.call "next(_)" [i] s

/-! ### `StackSummary` -/

structure ExtractArgs (O : Type) where
  klass : O
  gen : O
  limit : Opt O := none
  lookup : Opt O := none
  capture : Opt O := none
def ExtractSteps (a : ExtractArgs O) (s : U) (R : Res U O) : Prop :=
  Then (W.call "extended_frame_gen()" [a.gen] s) R fun g s => R = W.call "_._extract_from_extended_frame_gen(_, limit=_, lookup_lines=_, capture_locals=_)"
    [a.klass, g, a.limit.getD W.none, a.lookup.getD (W.bool true), a.capture.getD (W.bool false)] s
def ExtendedSteps (yld : O → M U Unit) (n : Nat) (gen : O) (s : U) (R : Res U Unit) : Prop :=
  Each W n R gen (fun _ x s k => Then (W.pair x s) R fun p s => Then (yld (W.tup [p.1, W.tup [p.2, W.none, W.none, W.none]]) s) R k) () s (Ret R)
/-- The limit: `limit`, or, for None and for the limit of the interpreter, `sys.tracebacklimit`, with 0 for a negative one. -/
def LimitThen (limit : O) (s : U) (R : Res U α) (k : O → U → Prop) : Prop :=
  if W.isNone limit = true ∨ W.same limit W.builtinLimit = true then
    Then (W.call "getattr(sys, 'tracebacklimit', None)" [] s) R fun l s => if W.isNone l = true then k l s else
      Then (W.test "_ < _" [l, W.int 0] s) R fun neg s => k (if neg = true then W.int 0 else l) s
  else k limit s
/-- The frames that are left: all for None; `tuple(gen)[len - limit:]` for the limit of the interpreter; else the first `limit`, or for a negative one
the last `-limit`. -/
def CutThen (builtin : Bool) (limit gen : O) (s : U) (R : Res U α) (k : O → U → Prop) : Prop :=
  if W.isNone limit = true then k gen s
  else if builtin = true then Then (W.call "tuple(_)" [gen] s) R fun t s => Then (W.call "len(_)" [t] s) R fun n s => Then (W.call "_ - _" [n, limit] s) R fun d s =>
    Then (W.call "_[_:]" [t, d] s) R k
  else Then (W.test "_ >= _" [limit, W.int 0] s) R fun pos s =>
    if pos = true then Then (W.call "itertools.islice(_, _)" [gen, limit] s) R k
    else Then (W.call "-_" [limit] s) R fun m s => Then (W.call "collections.deque(_, maxlen=_)" [gen, m] s) R k
/-- A FrameSummary for a frame with its positions is made, without its line, and put at the end; the file is noted, and linecache told of the globals. -/
def OneFrameThen (capture result fnames x : O) (s : U) (R : Res U α) (k : U → Prop) : Prop :=
  Then (W.pair x s) R fun p s => Then (W.quad p.2 s) R fun q s => Then (W.attr "f_code" p.1 s) R fun co s =>
    Then (W.attr "co_filename" co s) R fun file s => Then (W.attr "co_name" co s) R fun name s => Then (W.call "_.add(_)" [fnames, file] s) R fun _ s =>
      Then (W.attr "f_globals" p.1 s) R fun g s => Then (W.call "linecache.lazycache(_, _)" [file, g] s) R fun _ s => Then (W.truth capture s) R fun c s =>
        let go (l : O) (s : U) : Prop := Then (W.attr "f_code" p.1 s) R fun co s =>
          Then (W.call "FrameSummary(_, _, _, lookup_line=_, locals=_, end_lineno=_, colno=_, end_colno=_, _code=_)" [file, q.1, name, W.bool false, l, q.2.1, q.2.2.1, q.2.2.2, co] s) R fun f s =>
            Then (W.call "_.append(_)" [result, f] s) R fun _ s => k s
        if c = true then Then (W.attr "f_locals" p.1 s) R go else go W.none s
/-- The limit, the cut, a new `klass()`, the frames, `checkcache` for each file, and then the lines, if asked for. -/
def ExtractExtSteps (n : Nat) (a : ExtractArgs O) (s : U) (R : Res U O) : Prop :=
  LimitThen W (a.limit.getD W.none) s R fun limit s => CutThen W (W.same (a.limit.getD W.none) W.builtinLimit) limit a.gen s R fun gen s =>
    Then (W.call "_()" [a.klass] s) R fun result s => Then (W.call "set()" [] s) R fun fnames s =>
      Each W n R gen (fun _ x s k => OneFrameThen W (a.capture.getD (W.bool false)) result fnames x s R (k ())) () s fun _ s =>
        Each W n R fnames (fun _ x s k => Then (W.call "linecache.checkcache(_)" [x] s) R fun _ s => k () s) () s fun _ s =>
          Then (W.truth (a.lookup.getD (W.bool true)) s) R fun l s =>
            if l = true then Each W n R result (fun _ x s k => Then (W.attr "line" x s) R fun _ s => k () s) () s fun _ s => Ret R result s else Ret R result s
/-- A FrameSummary goes into the new StackSummary itself; anything else as four parts. -/
def FromListSteps (n : Nat) (l : O) (s : U) (R : Res U O) : Prop :=
  Then (W.call "StackSummary()" [] s) R fun result s => Each W n R l (fun _ x s k =>
    let put (x : O) (s : U) : Prop := Then (W.call "_.append(_)" [result, x] s) R fun _ s => k () s
    Then (W.test "isinstance(_, FrameSummary)" [x] s) R fun f s => if f = true then put x s else
      Then (W.quad x s) R fun q s => Then (W.call "FrameSummary(_, _, _, line=_)" [q.1, q.2.1, q.2.2.1, q.2.2.2] s) R put) () s fun _ s => Ret R result s

/-- Is the frame another than the last one? The three attributes in turn, up to the first that differs; None differs from everything. -/
def Differs (f : O) (s : U) (R : Res U α) (k : Bool → U → Prop) : List (O × String) → U → Prop
  | [], s => k false s
  | (last, n) :: r, s => if W.isNone last = true then k true s else Then (W.attr n f s) R fun x s => Then (W.test "_ != _" [last, x] s) R fun d s =>
      if d = true then k true s else Differs f s R k r s
/-- A frame with the text None is left out. If it is another than the last, the line for the repetitions of the last is written, if there were more than
three, and its attributes are the last from now on. It is counted, and its text written if it is one of the first three. -/
def FormatThen (self colorize : O) (b : Loop O) (f : O) (s : U) (R : Res U α) (k : Loop O → U → Prop) : Prop :=
  Then (W.call "_.format_frame_summary(_, colorize=_)" [self, f, colorize] s) R fun t s => if W.isNone t = true then k b s else
    let count (b : Loop O) (s : U) : Prop := k { b with count := b.count + 1, out := if b.count < 3 then b.out ++ [t] else b.out } s
    Differs W f s R (fun d s => if d = true then
        Then (W.attr "filename" f s) R fun x s => Then (W.attr "lineno" f s) R fun y s => Then (W.attr "name" f s) R fun z s =>
          count ⟨if 3 < b.count then b.out ++ [W.str (repeated b.count)] else b.out, x, y, z, 0⟩ s
      else count b s) [(b.file, "filename"), (b.line, "lineno"), (b.name, "name")] s
def StackFormatSteps (n : Nat) (a : O × Opt O) (s : U) (R : Res U O) : Prop :=
  Each W n R a.1 (fun b f s k => FormatThen W a.1 (a.2.getD (W.bool false)) b f s R k) ⟨[], W.none, W.none, W.none, 0⟩ s fun b s =>
    Ret R (W.lst (if 3 < b.count then b.out ++ [W.str (repeated b.count)] else b.out)) s

/-! ### `_ExceptionPrintContext`, `_format_note`, small methods of `TracebackException` -/

def CtxInitSteps (self : O) (s : U) (R : Res U Unit) : Prop :=
  Then (W.call "set()" [] s) R fun e s => Stores W self R [("seen", e), ("exception_group_depth", W.int 0), ("need_close", W.bool false)] s (Ret R ())
def CtxIndentSteps (self : O) (s : U) (R : Res U O) : Prop :=
  Then (W.attr "exception_group_depth" self s) R fun d s => Then (W.call "_ * _" [W.int 2, d] s) R fun n s => R = W.call "_ * _" [W.str [32], n] s
/-- A text, or each of the texts, with `indent()` before all of its lines, and behind that the margin and a space if the depth is not 0. -/
def EmitSteps (n : Nat) (yld : O → M U Unit) (a : O × O × Opt O) (s : U) (R : Res U Unit) : Prop :=
  let (self, gen, margin) := a
  let margin := if W.isNone (margin.getD W.none) = true then W.str (cs "|") else margin.getD W.none
  Then (W.call "_.indent()" [self] s) R fun ind s => Then (W.attr "exception_group_depth" self s) R fun d s => Then (W.truth d s) R fun d s =>
    let one (ind x : O) (s : U) (k : Unit → U → Prop) : Prop := Then (W.call "textwrap.indent(_, _, lambda line: True)" [x, ind] s) R fun t s => Then (yld t s) R k
    let go (ind : O) (s : U) : Prop := Then (W.test "isinstance(_, str)" [gen] s) R fun b s =>
      if b = true then one ind gen s (Ret R) else Each W n R gen (fun _ x s k => one ind x s k) () s (Ret R)
    if d = true then Then (W.call "_ + _" [margin, W.str [32]] s) R fun m s => Then (W.call "_ + _" [ind, m] s) R go else go ind s
/-- A line for each line of the note: the indent, the color, the line, the end of the color, a newline. -/
def NoteSteps (n : Nat) (yld : O → M U Unit) (a : O × O × O) (s : U) (R : Res U Unit) : Prop :=
  Then (W.call "_.split(_)" [a.1, W.str [10]] s) R fun l s => Each W n R l (fun _ x s k =>
    Parts W a.2.2 s R [([], .inr a.2.1), ([], .inl "note"), ([], .inr x), ([], .inl "reset")] [] fun t s => Then (yld (W.str (t ++ [10])) s) R k) () s (Ret R)
def ExcTypeSteps (self : O) (s : U) (R : Res U O) : Prop :=
  Then (W.call "warnings.warn(_, DeprecationWarning, stacklevel=_)" [W.str (cs "Deprecated in 3.13. Use exc_type_str instead."), W.int 2] s) R fun _ s => R = W.attr "_exc_type" self s
/-- The qualified name, with the module before it unless that is `__main__` or `builtins`; a module that is no text is `<unknown>`. -/
def ExcTypeStrSteps (self : O) (s : U) (R : Res U O) : Prop :=
  Then (W.attr "_have_exc_type" self s) R fun h s => Then (W.truth h s) R fun h s => if h = false then Ret R W.none s else
    Then (W.attr "exc_type_qualname" self s) R fun q s => Then (W.attr "exc_type_module" self s) R fun m s =>
      Then (W.test "_ in _" [m, W.tup [W.str (cs "__main__"), W.str (cs "builtins")]] s) R fun p s => if p = true then Ret R q s else
        Then (W.test "isinstance(_, str)" [m] s) R fun t s => Then (W.call "_ + _" [if t = true then m else W.str (cs "<unknown>"), W.str (cs ".")] s) R fun x s =>
          R = W.call "_ + _" [x, q] s
def LoadLinesSteps (n : Nat) (self : O) (s : U) (R : Res U Unit) : Prop :=
  Then (W.attr "stack" self s) R fun l s => Each W n R l (fun _ x s k => Then (W.attr "line" x s) R fun _ s => k () s) () s (Ret R)
def TeEqSteps (x : O × O) (s : U) (R : Res U O) : Prop :=
  Then (W.test "isinstance(_, TracebackException)" [x.2] s) R fun t s =>
    if t = true then Then (W.attr "__dict__" x.1 s) R fun a s => Then (W.attr "__dict__" x.2 s) R fun b s => R = W.call "_ == _" [a, b] s else Ret R W.notImplemented s
def TeStrSteps (self : O) (s : U) (R : Res U O) : Prop := R = W.attr "_str" self s

/-! ### The bodies do that -/

theorem then_unit {m : M U Unit} {R : Res U Unit} {s : U} : Then (m s) R (Ret R) ↔ Then (m s) R fun a s => R = (.ok a, s) := Iff.rfl

theorem frameInit_only (n : Nat) : Only (FrameInitSteps W n) fun x => frameInit W n x.1 x.2 := by
  intro ⟨self, a⟩ s R; rw [then_run]; unfold FrameInitSteps frameInit localsDict; steps [Stores]
  have h := fun it s k d => for_iff W R (body := fun d x => do
      let p ← W.pair x
      let t ← W.call "_safe_string(_, _, func=repr)" [p.2, W.str (cs "local")]
      W.call "{**_, _: _}" [d, p.1, t]) (step := fun d x s k => Then (W.pair x s) R fun p s => Then (W.call "_safe_string(_, _, func=repr)" [p.2, W.str (cs "local")] s) R fun t s =>
        Then (W.call "{**_, _: _}" [d, p.1, t] s) R k) (fun d x s k => by steps []) it k n d s
  simp only [h]; rfl
theorem frameEq_only : Only (FrameEqSteps W) fun x => frameEq W x.1 x.2 := by
  intro x s R; rw [then_run]; unfold FrameEqSteps frameEq eqAttr andX fields four; steps [EqChain, Reads, ← then_run]
theorem frameGetitem_only : Only (FrameGetitemSteps W) fun x => frameGetitem W x.1 x.2 := by
  intro x s R; rw [then_run]; unfold FrameGetitemSteps frameGetitem fields four; steps [Reads, ← then_run]
theorem frameIter_only : Only (FrameIterSteps W) (frameIter W) := by
  intro x s R; rw [then_run]; unfold FrameIterSteps frameIter fields four; steps [Reads, ← then_run]
theorem frameRepr_only : Only (FrameReprSteps W) (frameRepr W) := by
  intro x s R; rw [then_run]; unfold FrameReprSteps frameRepr; steps []
theorem original_only : Only (OriginalSteps W) (originalLines W) := by
  intro x s R; rw [then_run]; unfold OriginalSteps originalLines; steps [← then_run]
theorem dedented_only : Only (DedentedSteps W) (dedentedLines W) := by
  intro x s R; rw [then_run]; unfold DedentedSteps dedentedLines attrNone; steps [← then_run]
  refine then_congr fun _ s => then_congr fun a s => ?_
  cases W.isNone a <;> simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq]
  refine then_congr fun a s => ?_
  cases W.isNone a <;> simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq]
theorem line_only : Only (LineSteps W) (frameLine W) := by
  intro x s R; rw [then_run]; unfold LineSteps frameLine attrNone item; steps [← then_run]
theorem setLines_only (n : Nat) : Only (SetLinesSteps W n) (setLines W n) := by
  intro x s R; rw [then_run]; unfold SetLinesSteps setLines linesMissing attrNone; steps [add]
  refine then_congr fun a s => ?_
  cases W.isNone a <;> simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq]
  refine then_congr fun a s => ?_
  cases W.isNone a <;> simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq]
  refine then_congr fun a s => ?_
  cases W.isNone a <;> simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq, Bool.not_true, Bool.not_false]
  refine then_congr fun a s => then_congr fun e s => then_congr fun e s => then_congr fun r s => ?_
  refine (each_iff W n R r (fun lines x s k => ?_) _ _ _)
  unfold fromCode attrNone; steps []
  refine then_congr fun f s => then_congr fun l s => then_congr fun line s => then_congr fun t s => ?_
  cases t <;> simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq]
theorem walkStack_only (yld : O → M U Unit) (n : Nat) : Only (WalkStackSteps W yld n) (walkStackGen W n yld) := by
  intro x s R; rw [then_run]; unfold WalkStackSteps Along walkStackGen
  rw [while_iff]; · rfl
  intro tb s k; steps []
theorem walkTb_only (yld : O → M U Unit) (n : Nat) : Only (WalkTbSteps W yld n) (walkTb W n yld) := by
  intro x s R; rw [then_run]; unfold WalkTbSteps Along walkTb
  rw [while_iff]; · rfl
  intro tb s k; steps []
theorem walkFull_only (yld : O → M U Unit) (n : Nat) : Only (WalkFullSteps W yld n) (walkFull W n yld) := by
  intro x s R; rw [then_run]; unfold WalkFullSteps Along walkFull
  rw [while_iff]; · rfl
  intro tb s k; steps [item, add]
theorem position_only : Only (PositionSteps W) fun x => codePosition W x.1 x.2 := by
  intro x s R; rw [then_run]; unfold PositionSteps codePosition; steps [← then_run]
theorem extract_only : Only (ExtractSteps W) fun a => extract W a.klass a.gen a.limit a.lookup a.capture := by
  intro x s R; rw [then_run]; unfold ExtractSteps extract; steps [← then_run]
theorem extended_only (yld : O → M U Unit) (n : Nat) : Only (ExtendedSteps W yld n) (extendedGen W n yld) := by
  intro x s R; rw [then_run]; unfold ExtendedSteps extendedGen
  rw [each_iff W n R x (body := fun _ x => do let p ← W.pair x; yld (W.tup [p.1, W.tup [p.2, W.none, W.none, W.none]])) (fun _ x s k => by steps [])]
  steps []; rfl
theorem limit_iff (l : O) (s : U) (R : Res U α) (k : O → U → Prop) : LimitThen W l s R k ↔ Then (limitOf W l s) R k := by
  unfold LimitThen limitOf; steps [Bool.or_eq_true]
theorem cut_iff (b : Bool) (l g : O) (s : U) (R : Res U α) (k : O → U → Prop) : CutThen W b l g s R k ↔ Then (cut W b l g s) R k := by
  unfold CutThen cut; steps []
theorem oneFrame_iff (c r f x : O) (s : U) (R : Res U α) (k : U → Prop) : OneFrameThen W c r f x s R k ↔ Then (oneFrame W c r f x s) R fun _ s => k s := by
  unfold OneFrameThen oneFrame; steps []
theorem extractExt_only (n : Nat) : Only (ExtractExtSteps W n) fun a => extractExt W n a.klass a.gen a.limit a.lookup a.capture := by
  intro a s R; rw [then_run]; unfold ExtractExtSteps extractExt
  simp only [then_bind, limit_iff, cut_iff]
  refine then_congr fun l s => then_congr fun g s => then_congr fun r s => then_congr fun f s => ?_
  rw [each_iff W n R g (fun _ x s k => oneFrame_iff W _ _ _ _ _ _ _)]
  refine then_congr fun it s => then_congr fun _ s => ?_
  rw [each_iff W n R f (body := fun _ x => do let _ ← W.call "linecache.checkcache(_)" [x]) (fun _ x s k => by steps [])]
  refine then_congr fun it s => then_congr fun _ s => then_congr fun l s => ?_
  steps []
  refine ite_iff ?_ Iff.rfl
  exact each_iff W n R r (body := fun _ x => do let _ ← W.attr "line" x) (fun _ x s k => by steps []) _ _ _
theorem fromList_only (n : Nat) : Only (FromListSteps W n) (fromList W n) := by
  intro x s R; rw [then_run]; unfold FromListSteps fromList; steps []
  exact then_congr fun r s => each_iff W n R x (fun _ x s k => by steps []) _ _ _
theorem formatStep_iff (self c : O) (b : Loop O) (f : O) (s : U) (R : Res U α) (k : Loop O → U → Prop) : FormatThen W self c b f s R k ↔ Then (formatStep W self c b f s) R k := by
  unfold FormatThen formatStep changed cutoff; steps [Differs]
  refine then_congr fun t s => ite_iff Iff.rfl ?_
  have e : ∀ (c : Nat) (x y : List O), (if c < 3 then x else y) = if c + 1 > 3 then y else x := fun c x y => by split <;> split <;> first | rfl | omega
  simp only [e]
  have last : ∀ (d : Bool) (s : U) (P Q : U → Prop), (if d = true then P s else if d = true then P s else Q s) ↔ if d = true then P s else Q s := fun d s P Q => by cases d <;> simp
  cases W.isNone b.file <;> cases W.isNone b.line <;> cases W.isNone b.name <;> simp only [Bool.false_eq_true, if_false, if_true, gt_iff_lt]
theorem stackFormat_only (n : Nat) : Only (StackFormatSteps W n) fun a => stackFormat W n a.1 a.2 := by
  intro x s R; rw [then_run]; unfold StackFormatSteps stackFormat; steps []
  exact each_iff W n R x.1 (body := formatStep W x.1 (x.2.getD (W.bool false))) (fun b f s k => formatStep_iff W _ _ b f s R k) _ _ _
theorem ctxInit_only : Only (CtxInitSteps W) (ctxInit W) := by
  intro x s R; rw [then_run]; unfold CtxInitSteps ctxInit; steps [Stores]
theorem ctxIndent_only : Only (CtxIndentSteps W) (ctxIndent W) := by
  intro x s R; rw [then_run]; unfold CtxIndentSteps ctxIndent; steps [← then_run]
theorem emit_only (n : Nat) (yld : O → M U Unit) : Only (EmitSteps W n yld) fun a => ctxEmit W n yld a.1 a.2.1 a.2.2 := by
  intro ⟨self, gen, m⟩ s R; rw [then_run]; unfold EmitSteps ctxEmit add; steps []
  have h := fun ind s => each_iff W n R gen (body := fun _ x => do let t ← W.call "textwrap.indent(_, _, lambda line: True)" [x, ind]; yld t)
    (step := fun _ x s k => Then (W.call "textwrap.indent(_, _, lambda line: True)" [x, ind] s) R fun t s => Then (yld t s) R k) (fun _ x s k => by steps []) () s (Ret R)
  simp only [h]; rfl
theorem note_only (n : Nat) (yld : O → M U Unit) : Only (NoteSteps W n yld) fun a => formatNote W n yld a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [then_run]; unfold NoteSteps formatNote color; steps []
  exact then_congr fun l s => each_iff W n R l (fun _ x s k => by steps [Parts, List.nil_append, List.append_nil, List.append_assoc]) _ _ _
theorem excType_only : Only (ExcTypeSteps W) (excType W) := by
  intro x s R; rw [then_run]; unfold ExcTypeSteps excType; steps [← then_run]
theorem excTypeStr_only : Only (ExcTypeStrSteps W) (excTypeStr W) := by
  intro x s R; rw [then_run]; unfold ExcTypeStrSteps excTypeStr add; steps [← then_run]
theorem loadLines_only (n : Nat) : Only (LoadLinesSteps W n) (loadLines W n) := by
  intro x s R; rw [then_run]; unfold LoadLinesSteps loadLines; steps []
  exact then_congr fun l s => each_iff W n R l (fun _ x s k => by steps []) _ _ _
theorem teEq_only : Only (TeEqSteps W) fun x => teEq W x.1 x.2 := by
  intro x s R; rw [then_run]; unfold TeEqSteps teEq eqAttr; steps [← then_run]
theorem teStr_only : Only (TeStrSteps W) (teStr W) := fun _ _ _ => Iff.rfl
end
end PyLean.TextLibs.Tb
