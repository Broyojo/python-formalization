import PyLean.PyGrammar.AstLib.Dump

/-!
# What `dump` does (`Lib/ast.py:117-226`)

For every object, every option object and every heap.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

/-- The end of the `if not show_empty:` block, `Lib/ast.py:186-188`: unless `keywords`, the
buffered positional texts join `args`. -/
def goStep (h : Heap) (kw : KW) (args buf : List (List Nat)) : Except Exn EStep :=
  match kw.truth h with
  | .error e => .error e
  | .ok false => .ok (.go (args ++ buf) [])
  | .ok true => .ok (.go args buf)

/-- `_format`'s result for a node, `Lib/ast.py:206-209`: one line when every value was simple
and there are at most three, `simple` only when there are none; else `prefix` and `sep`. -/
def finishNode (C : DCfg) (h : Heap) (n : Ref) (pre sep : List Nat) (args : List (List Nat))
    (allsimple : Bool) : Except Exn (List Nat × Bool) :=
  let clsName := C.t.node ++ cps (h.tpName n) ++ C.t.reset
  if allsimple && args.length ≤ 3 then .ok (clsName ++ [40] ++ joinSep (cps ", ") args ++ [41], args.isEmpty)
  else .ok (clsName ++ [40] ++ pre ++ joinSep sep args ++ [41], false)

/-- `dump(node, annotate_fields, include_attributes, color=, indent=, show_empty=)`,
`Lib/ast.py:117-226`, with the current `_colorize` theme `cur`.

* `dump`: `bool(color)` (for `not color`, then `force_color or ...` in `get_theme`, the same answer)
  picks `cur` or the colourless theme; a non-node raises `TypeError('expected AST, got <repr of the
  class name>')`; `indent` becomes `None`, a `str`, or `' ' * indent`.
* `' ' * indent` (`indentOf`, `asSsize`): for an exact `int` outside `Py_ssize_t`, `OverflowError`
  with the message of the instruction's state `st`: generic (`cold`) `"cannot fit 'int' into an
  index-sized integer"`, specialized for `str * int` (`warm`) `"Python int too large to convert to C
  ssize_t"`; inside it, that many spaces (none when not positive), `True`/`False` one or none. An
  instance of a user class: its `__rmul__(' ')` first when its class defines `__mul__` or `__rmul__`
  (a `str` result is the indent, an exception goes out, `NotImplemented` passes on); then without
  `__index__` `TypeError("can't multiply sequence by non-int of type '<name>'")`, with it the
  result of `__index__` (its exception; a non-int result `TypeError('<C>.__index__() must return an
  int, not <type>')`; an int outside `Py_ssize_t` `OverflowError("cannot fit '<C>' into an
  index-sized integer")`; else that many spaces). Any other type: the same `TypeError`. Scope: an
  `__rmul__` returning a non-`str` object, `str` subclasses, and the `MemoryError` of a huge
  repeat are not modelled.
* `_format` of a node: `level + 1` and the `prefix`/`sep` texts when indenting; the fields in
  `_fields` order (`fmtFields`), then, only when `bool(include_attributes)` and `node._attributes` is
  non-empty, the attributes; the class name in the theme's node colour, one line or indented.
  A `list`: `[]` (simple), else its items formatted at the level. `bool`, `None`, `...` in the
  keyword colour, `int`/`float`/`complex` in the number colour, `str`/`bytes` in the string colour,
  anything else plain `repr` (all simple).
* A field: an `AttributeError` (subclasses too) while reading it sets `keywords` and skips it, any
  other exception propagates; `None` with a `None` class default sets `keywords` and skips it; unless
  `show_empty`, a value `== []` (the rich-comparison protocol, `bool()` taken) whose
  `cls._field_types` entry is a `list[...]` alias is skipped, its `repr` buffered while positional;
  a `Load` instance whose entry is `expr_context` is skipped, `Load()` buffered while positional;
  reading `cls._field_types` raises `AttributeError` when the class has none (a user subclass of
  `AST`, gh-135797); otherwise the buffer is flushed into `args` while positional, and the value
  formatted, `name=value` when `keywords` is true.
* An attribute: an `AttributeError` skips it, `None` with a `None` class default skips it, else
  `name=value` in the attribute colour. -/
def DumpSpec : Prop :=
  (∀ (f : Nat) (h : Heap) (C : DCfg) (kw : KW) (n v : Ref) (name : String)
      (args buf : List (List Nat)),
    emptyStep f h C kw n v name args buf =
      match truth h C.showEmpty with
      | .error e => .error e
      | .ok true => .ok (.go args buf)
      | .ok false =>
        match eqFresh h f v (.list []) with
        | .error e => .error e
        | .ok true =>
          match fieldType h n name with
          | .error e => .error e
          | .ok ft =>
            if ft == .list then
              match kw.truth h with
              | .error e => .error e
              | .ok false =>
                match reprOf h f v with
                | .error e => .error e
                | .ok r => .ok (.skip (buf ++ [r]))
              | .ok true => .ok (.skip buf)
            else goStep h kw args buf
        | .ok false =>
          if h.isa v "Load" then
            match fieldType h n name with
            | .error e => .error e
            | .ok ft =>
              if ft == .ctx then
                match kw.truth h with
                | .error e => .error e
                | .ok false => .ok (.skip (buf ++ [C.t.node ++ cps (h.tpName v) ++ C.t.reset ++ cps "()"]))
                | .ok true => .ok (.skip buf)
              else goStep h kw args buf
          else goStep h kw args buf) ∧
  (∀ (f : Nat) (h : Heap) (C : DCfg) (A : KW) (n : Ref) (level : Nat),
    fmt (f + 1) h C A n level =
      let level := if C.indent.isSome then level + 1 else level
      let pre := match C.indent with
        | some i => 10 :: strMul i level
        | none => []
      let sep := match C.indent with
        | some i => [44, 10] ++ strMul i level
        | none => cps ", "
      if h.isAst n then
        match h.fieldsOf n with
        | .error e => .error e
        | .ok fs =>
          match fmtFields f h C A n level fs A [] [] true with
          | .error e => .error e
          | .ok (args, al) =>
            match truth h C.inclAttrs with
            | .error e => .error e
            | .ok false => finishNode C h n pre sep args al
            | .ok true =>
              match h.attributesOf n with
              | .error e => .error e
              | .ok ats =>
                if ats.isEmpty then finishNode C h n pre sep args al
                else
                  match fmtAttrs f h C A n level ats args al with
                  | .error e => .error e
                  | .ok (args2, al2) => finishNode C h n pre sep args2 al2
      else if h.isList n then
        match listItems h n with
        | [] => .ok (cps "[]", true)
        | xs =>
          match fmtList f h C A xs level with
          | .error e => .error e
          | .ok ys => .ok ([91] ++ pre ++ joinSep sep ys ++ [93], false)
      else
        match reprOf h f n with
        | .error e => .error e
        | .ok r =>
          match h.get n with
          | .bool _ | .none | .ellipsis => .ok (C.t.keyword ++ r ++ C.t.reset, true)
          | .int _ | .float _ | .complex _ _ => .ok (C.t.number ++ r ++ C.t.reset, true)
          | .str _ | .bytes _ => .ok (C.t.string ++ r ++ C.t.reset, true)
          | _ => .ok (r, true)) ∧
  (∀ (f : Nat) (h : Heap) (C : DCfg) (A : KW) (x : Ref) (xs : List Ref) (level : Nat),
    fmtList (f + 1) h C A (x :: xs) level =
      match fmt f h C A x level with
      | .error e => .error e
      | .ok (s, _) =>
        match fmtList f h C A xs level with
        | .error e => .error e
        | .ok ys => .ok (s :: ys)) ∧
  (∀ (f : Nat) (h : Heap) (C : DCfg) (A : KW) (n : Ref) (level : Nat) (name : String)
      (rest : List String) (kw : KW) (args buf : List (List Nat)) (al : Bool),
    fmtFields (f + 1) h C A n level (name :: rest) kw args buf al =
      match h.getattr n name with
      | .error e =>
        if e.isa "AttributeError" then fmtFields f h C A n level rest .yes args buf al
        else .error e
      | .ok v =>
        if noneDefault h n v name then fmtFields f h C A n level rest .yes args buf al
        else
          match emptyStep f h C kw n v name args buf with
          | .error e => .error e
          | .ok (.skip buf') => fmtFields f h C A n level rest kw args buf' al
          | .ok (.go args' buf') =>
            match fmt f h C A v level with
            | .error e => .error e
            | .ok (s, simple) =>
              match kw.truth h with
              | .error e => .error e
              | .ok true => fmtFields f h C A n level rest kw
                  (args' ++ [C.t.field ++ cps name ++ C.t.reset ++ [61] ++ s]) buf' (al && simple)
              | .ok false => fmtFields f h C A n level rest kw (args' ++ [s]) buf' (al && simple)) ∧
  (∀ (f : Nat) (h : Heap) (C : DCfg) (A : KW) (n : Ref) (level : Nat) (name : String)
      (rest : List String) (args : List (List Nat)) (al : Bool),
    fmtAttrs (f + 1) h C A n level (name :: rest) args al =
      match h.getattr n name with
      | .error e =>
        if e.isa "AttributeError" then fmtAttrs f h C A n level rest args al else .error e
      | .ok v =>
        if noneDefault h n v name then fmtAttrs f h C A n level rest args al
        else
          match fmt f h C A v level with
          | .error e => .error e
          | .ok (s, simple) =>
            fmtAttrs f h C A n level rest (args ++ [C.t.attr ++ cps name ++ C.t.reset ++ [61] ++ s])
              (al && simple)) ∧
  (∀ (st : BinOpState) (cur : Theme) (f : Nat) (h : Heap) (node ann incl color indent se : Ref),
    dump st cur f h node ann incl color indent se =
      match truth h color with
      | .error e => .error e
      | .ok c =>
        if !h.isAst node then
          .error (typeErr ("expected AST, got " ++ strOf (UnicodeObj.unicodeRepr (cps (h.tpName node)))))
        else
          match indentOf st h indent with
          | .error e => .error e
          | .ok ind =>
            match fmt f h { t := if c then cur else noColors, indent := ind, showEmpty := se, inclAttrs := incl } (.ann ann) node 0 with
            | .error e => .error e
            | .ok (s, _) => .ok s) ∧
  (∀ (h : Heap) (n : Ref),
    asSsize h n =
      match h.get n with
      | .int k => some (if k < -2 ^ 63 || k ≥ 2 ^ 63 then
          .error (excOf "OverflowError" "cannot fit 'int' into an index-sized integer") else .ok k)
      | .bool b => some (.ok (if b then 1 else 0))
      | .obj c _ _ _ =>
        match (h.cls c).index with
        | none => none
        | some d =>
          some (match d.call n with
            | .raise e => .error e
            | .ret r =>
              match h.get r with
              | .int k =>
                if k < -2 ^ 63 || k ≥ 2 ^ 63 then
                  .error (excOf "OverflowError" ("cannot fit '" ++ (h.cls c).name ++ "' into an index-sized integer"))
                else .ok k
              | .bool b => .ok (if b then 1 else 0)
              | .obj c' _ _ _ => .error (typeErr ((h.cls c).fq.getD (h.cls c).name ++
                  ".__index__() must return an int, not " ++ (h.cls c').fq.getD (h.cls c').name))
              | _ => .error (typeErr ((h.cls c).fq.getD (h.cls c).name ++
                  ".__index__() must return an int, not " ++ h.tpName r)))
      | _ => none) ∧
  (∀ (st : BinOpState) (h : Heap) (indent : Ref),
    indentOf st h indent =
      let rep : Except Exn (Option (List Nat)) :=
        match asSsize h indent with
        | none => .error (typeErr ("can't multiply sequence by non-int of type '" ++ h.tpName indent ++ "'"))
        | some (.error e) => .error e
        | some (.ok k) => .ok (some (List.replicate k.toNat 32))
      match h.get indent with
      | .none => .ok none
      | .str s => .ok (some s)
      | .int k =>
        match st with
        | .warm =>
          if k < -2 ^ 63 || k ≥ 2 ^ 63 then
            .error (excOf "OverflowError" "Python int too large to convert to C ssize_t")
          else .ok (some (List.replicate k.toNat 32))
        | .cold => rep
      | .obj c _ _ _ =>
        match (h.cls c).rmul with
        | some d =>
          match d.call indent with
          | .str s => .ok (some s)
          | .raise e => .error e
          | .notImpl => rep
        | none => rep
      | _ => rep)

theorem strMul_space (n : Nat) : strMul [32] n = List.replicate n 32 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [strMul, List.replicate_succ, List.flatten_cons] at ih ⊢; rw [ih]; rfl

/-- Reduce what the last split decided, then close the goal if both sides agree. -/
macro "dnorm" : tactic => `(tactic| ((try simp only [bind, Except.bind, pure, Except.pure,
  Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, Bool.true_and,
  Bool.false_and, ite_true, ite_false]) <;> try rfl))

theorem dumpSpec_proven : DumpSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f h C kw n v name args buf
    unfold emptyStep goStep
    cases truth h C.showEmpty with
    | error e => rfl
    | ok se =>
      cases se <;> dnorm
      cases eqFresh h f v (.list []) with
      | error e => rfl
      | ok q =>
        cases q <;> dnorm
        · cases h.isa v "Load" <;> dnorm
          · cases kw.truth h with
            | error e => rfl
            | ok b => cases b <;> dnorm
          · cases fieldType h n name with
            | error e => rfl
            | ok ft =>
              cases ft <;> dnorm <;>
                (cases kw.truth h with
                 | error e => rfl
                 | ok b => cases b <;> dnorm)
        · cases fieldType h n name with
          | error e => rfl
          | ok ft =>
            cases ft <;> dnorm <;>
              (cases kw.truth h with
               | error e => rfl
               | ok b => cases b <;> dnorm <;> (cases reprOf h f v <;> rfl))
  · intro f h C A n level
    rw [fmt]
    simp only
    split
    · simp only [bind, Except.bind, pure, Except.pure]
      cases h.fieldsOf n with
      | error e => rfl
      | ok fs =>
        dnorm
        cases fmtFields f h C A n _ fs A [] [] true with
        | error e => rfl
        | ok p =>
          obtain ⟨args, al⟩ := p
          dnorm
          cases truth h C.inclAttrs with
          | error e => rfl
          | ok b =>
            cases b <;> dnorm
            cases h.attributesOf n with
            | error e => rfl
            | ok ats =>
              cases ats with
              | nil => dnorm
              | cons a as =>
                dnorm
                cases fmtAttrs f h C A n _ (a :: as) args al <;> dnorm
    · split
      · cases listItems h n with
        | nil => rfl
        | cons y ys =>
          simp only [bind, Except.bind, pure, Except.pure]
          cases fmtList f h C A _ _ <;> rfl
      · simp only [bind, Except.bind, pure, Except.pure]
        cases reprOf h f n <;> cases h.get n <;> rfl
  · intro f h C A x xs level
    rw [fmtList]
    simp only [bind, Except.bind, pure, Except.pure]
    cases fmt f h C A x level with
    | error e => rfl
    | ok p => obtain ⟨s, _⟩ := p; simp only; cases fmtList f h C A xs level <;> rfl
  · intro f h C A n level name rest kw args buf al
    rw [fmtFields]
    cases h.getattr n name with
    | error e => rfl
    | ok v =>
      simp only [bind, Except.bind, pure, Except.pure]
      cases noneDefault h n v name <;> dnorm
      cases emptyStep f h C kw n v name args buf with
      | error e => rfl
      | ok st =>
        cases st with
        | skip b => rfl
        | go a b =>
          dnorm
          cases fmt f h C A v level with
          | error e => rfl
          | ok p =>
            obtain ⟨s, simple⟩ := p
            dnorm
            cases kw.truth h with
            | error e => rfl
            | ok t => cases t <;> dnorm
  · intro f h C A n level name rest args al
    rw [fmtAttrs]
    cases h.getattr n name with
    | error e => rfl
    | ok v =>
      simp only [bind, Except.bind, pure, Except.pure]
      cases noneDefault h n v name <;> dnorm
      cases fmt f h C A v level <;> rfl
  · intro st cur f h node ann incl color indent se
    unfold dump
    simp only [bind, Except.bind, pure, Except.pure]
    cases truth h color with
    | error e => rfl
    | ok c =>
      dnorm
      cases h.isAst node <;> dnorm
      cases indentOf st h indent with
      | error e => rfl
      | ok ind => dnorm; cases fmt _ _ _ _ _ _ <;> rfl
  · intro h n
    unfold asSsize
    cases hn : h.get n with
    | int k => simp only [Heap.tpName, hn]; split <;> rfl
    | bool b => cases b <;> rfl
    | obj c x rp tr =>
      simp only
      cases (h.cls c).index with
      | none => rfl
      | some d =>
        simp only
        cases d.call n with
        | raise e => rfl
        | ret r =>
          simp only
          cases hr : h.get r <;> simp only [Heap.tpName, hn, hr] <;> (try split) <;> (try cases ‹Bool›) <;> rfl
    | _ => rfl
  · intro st h indent
    unfold indentOf
    simp only [strMul_space]
    cases h.get indent <;> rfl

end PyLean.PyGrammar.AstLib
