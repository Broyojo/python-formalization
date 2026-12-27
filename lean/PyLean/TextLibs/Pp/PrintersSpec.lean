import PyLean.TextLibs.Pp.Printers

/-!
What the printers of Printers.lean do, on every path. An exception of a step is the outcome, with what was written before it. Each statement holds of
exactly one outcome.
-/

namespace PyLean.TextLibs.Pp

open PyLean PyLean.CoreLibs.Cli

section
variable {U O α β : Type} (W : World2 U O) (S : Meths2 U O)

/-- The text is written. -/
def Wr (st : O) (t : T) (s : PS U O) (R : Res U O β) (k : PS U O → Prop) : Prop := Then (W.write st (W.str t) s) R fun _ s => k s
/-- What `_format_block_start(t, indent)` gives is written, and what `_format_block_end` gives. -/
def Start (st : O) (t : T) (i : Int) (s : PS U O) (R : Res U O β) (k : PS U O → Prop) : Prop := Then (S.blockStart t i s) R fun x s => Wr W st x s R k
def End (st : O) (t : T) (i : Int) (s : PS U O) (R : Res U O β) (k : PS U O → Prop) : Prop := Then (S.blockEnd t i s) R fun x s => Wr W st x s R k
/-- The name of the class. -/
def Named (o : O) (s : PS U O) (R : Res U O β) (k : T → PS U O → Prop) : Prop := Then (W.clsName o s) R k
/-- For an empty object its `repr` is all. -/
def Unless (o st : O) (s : PS U O) (R : Res U O Unit) (k : PS U O → Prop) : Prop :=
  Then (W.len o s) R fun n s => if n = 0 then Then (W.reprO o s) R fun r s => Then (W.write st r s) R fun _ s => Ret R () s else k s
/-- The items, sorted by `_safe_tuple` if `_sort_dicts` is true. -/
def Items (o : O) (s : PS U O) (R : Res U O β) (k : O → PS U O → Prop) : Prop :=
  Then (W.truth s.sort s) R fun b s => Then (W.meth "items" o s) R fun l s => if b = true then Then (W.sorted true l s) R k else k l s
/-- Deeper by a level in `expand` mode, else by `n`. -/
def Deeper (i n : Int) (s : PS U O) (k : Int → PS U O → Prop) : Prop := k (if s.expand = true then i + s.indentPer else i + n) s
/-- The closing `)`, a level less deep. -/
def Close (st : O) (i : Int) (s : PS U O) (R : Res U O Unit) : Prop := End W S st (cs ")") (i - s.indentPer) s R fun s => Ret R () s

def DataclassSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  Named W o s R fun n s => Deeper p.indent (n.length + 1) s fun i s => Then (W.fields o s) R fun l s => Start W S p.st (n ++ cs "(") i s R fun s =>
    Then (S.nsItems l ⟨p.st, i, p.allowance, p.ctx, p.level⟩ s) R fun _ s => Close W S p.st i s R
def DictSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  let fin (s : PS U O) : Prop := End W S p.st (cs "}") p.indent s R fun s => Ret R () s
  Start W S p.st (cs "{") p.indent s R fun s => Then (S.padding p.st s) R fun _ s => Then (W.len o s) R fun n s =>
    if n = 0 then fin s else Items W o s R fun l s => Then (S.dictItems l ⟨p.st, p.indent, p.allowance + 1, p.ctx, p.level⟩ s) R fun _ s => fin s
/-- The indent of the items is what `_child_indent(indent, len(name) + 1)` gives. -/
def FrozendictSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  Unless W o p.st s R fun s => Named W o s R fun n s => Start W S p.st (n ++ cs "({") p.indent s R fun s => Then (S.padding p.st s) R fun _ s =>
    Items W o s R fun l s => Named W o s R fun n s => Then (S.childIndent p.indent (n.length + 1) s) R fun i s =>
      Then (S.dictItems l ⟨p.st, i, p.allowance + 2, p.ctx, p.level⟩ s) R fun _ s => End W S p.st (cs "})") p.indent s R fun s => Ret R () s
def OrderedSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  Unless W o p.st s R fun s => Named W o s R fun n s => Wr W p.st (n ++ cs "(") s R fun s => Then (W.meth "items" o s) R fun l s => Then (W.toList l s) R fun l s =>
    Named W o s R fun n s => Then (S.childIndent p.indent (n.length + 1) s) R fun i s => Named W o s R fun n s =>
      Then (S.formatChild l ⟨p.st, i, p.allowance + 1, p.ctx, p.level⟩ (n.length + 1) s) R fun _ s => Wr W p.st (cs ")") s R fun s => Ret R () s
/-- Sorted by `_safe_tuple` for the view of items, by `_safe_key` for the others. -/
def ViewSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  let fin (s : PS U O) : Prop := End W S p.st (cs "])") p.indent s R fun s => Ret R () s
  let items (l : O) (s : PS U O) : Prop := Then (S.formatItems l ⟨p.st, p.indent, p.allowance + 2, p.ctx, p.level⟩ s) R fun _ s => fin s
  Then (W.isItemsView o s) R fun key s => Named W o s R fun n s => Start W S p.st (n ++ cs "([") p.indent s R fun s => Then (W.len o s) R fun n s =>
    if n = 0 then fin s else Then (W.truth s.sort s) R fun b s => if b = true then Then (W.sorted key o s) R items else items o s
def AbcViewSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  Named W o s R fun n s => Wr W p.st (n ++ cs "(") s R fun s => Then (W.attr "_mapping" o s) R fun m s => Then (S.format_ m p s) R fun _ s =>
    Wr W p.st (cs ")") s R fun s => Ret R () s
def ListSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  Start W S p.st (cs "[") p.indent s R fun s => Then (S.formatItems o ⟨p.st, p.indent, p.allowance + 1, p.ctx, p.level⟩ s) R fun _ s =>
    End W S p.st (cs "]") p.indent s R fun s => Ret R () s
/-- A tuple of one ends in `,)` unless `expand`, which writes the comma itself. -/
def TupleSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  Start W S p.st (cs "(") p.indent s R fun s => Then (W.len o s) R fun n s =>
    let e := if n = 1 ∧ s.expand = false then cs ",)" else cs ")"
    Then (S.formatItems o ⟨p.st, p.indent, p.allowance + e.length, p.ctx, p.level⟩ s) R fun _ s => End W S p.st e p.indent s R fun s => Ret R () s
/-- Braces for a set; the name and `({`, `})` for a frozenset or a subclass, whose items stand under each other behind the name unless `expand`. -/
def SetSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  let items (e : T) (i : Int) (s : PS U O) : Prop := Then (W.sorted false o s) R fun l s =>
    Then (S.formatItems l ⟨p.st, i, p.allowance + e.length, p.ctx, p.level⟩ s) R fun _ s => End W S p.st e i s R fun s => Ret R () s
  Unless W o p.st s R fun s => Then (W.isSet o s) R fun b s =>
    if b = true then Start W S p.st (cs "{") p.indent s R (items (cs "}") p.indent)
    else Named W o s R fun n s => Start W S p.st (n ++ cs "({") p.indent s R fun s =>
      if s.expand = true then items (cs "})") p.indent s else Named W o s R fun n s => items (cs "})") (p.indent + (n.length + 1)) s
def ProxySteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  Wr W p.st (cs "mappingproxy(") s R fun s => Then (W.meth "copy" o s) R fun c s => Then (S.childIndent p.indent 13 s) R fun i s =>
    Then (S.formatChild c ⟨p.st, i, p.allowance + 1, p.ctx, p.level⟩ 13 s) R fun _ s => Wr W p.st (cs ")") s R fun s => Ret R () s
/-- The name is `namespace` for a SimpleNamespace, and that of the class for a subclass. -/
def NamespaceSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  let rest (n : T) (s : PS U O) : Prop := Deeper p.indent (n.length + 1) s fun i s => Then (W.dictItems o s) R fun l s => Start W S p.st (n ++ cs "(") i s R fun s =>
    Then (S.nsItems l ⟨p.st, i, p.allowance, p.ctx, p.level⟩ s) R fun _ s => Close W S p.st i s R
  Then (W.isNamespace o s) R fun b s => if b = true then rest (cs "namespace") s else Named W o s R rest
/-- The name, the `repr` of the factory, and the dict as `_pprint_dict` prints it: in the same line if `expand`, else in the next one. -/
def DefaultSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  let dict (sep : T) (i : Int) (r : O) (s : PS U O) : Prop := Named W o s R fun n s => Then (W.text r s) R fun t s => Wr W p.st (n ++ cs "(" ++ t ++ sep) s R fun s =>
    Then (S.pprintDict o ⟨p.st, i, p.allowance + 1, p.ctx, p.level⟩ s) R fun _ s => Wr W p.st (cs ")") s R fun s => Ret R () s
  Unless W o p.st s R fun s => Then (W.attr "default_factory" o s) R fun f s => Then (S.repr f p.ctx p.level s) R fun r s =>
    if s.expand = true then dict (cs ", ") p.indent r s
    else Named W o s R fun n s => dict (cs ",\n" ++ spaces (p.indent + (n.length + 1))) (p.indent + (n.length + 1)) r s
/-- As a dict, in the order of `most_common()`. -/
def CounterSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  Unless W o p.st s R fun s => Named W o s R fun n s => Start W S p.st (n ++ cs "({") p.indent s R fun s => Then (S.padding p.st s) R fun _ s =>
    Then (W.meth "most_common" o s) R fun l s => Named W o s R fun n s => Then (S.childIndent p.indent (n.length + 1) s) R fun i s =>
      Then (S.dictItems l ⟨p.st, i, p.allowance + 2, p.ctx, p.level⟩ s) R fun _ s => End W S p.st (cs "})") p.indent s R fun s => Ret R () s
/-- With a `maxlen`, its `repr` stands in a line of its own, or behind the `]` if `expand`. -/
def DequeSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  let rest (i : Int) (s : PS U O) : Prop := Then (W.attr "maxlen" o s) R fun m s =>
    if W.isNone m = true then Then (S.formatItems o ⟨p.st, i, p.allowance + 2, p.ctx, p.level⟩ s) R fun _ s => End W S p.st (cs "])") i s R fun s => Ret R () s
    else Then (S.formatItems o ⟨p.st, i, 2, p.ctx, p.level⟩ s) R fun _ s => Then (W.attr "maxlen" o s) R fun m s => Then (S.repr m p.ctx p.level s) R fun r s =>
      let pre := if s.expand = true then cs "\n" ++ spaces i ++ cs "], maxlen=" else cs "],\n" ++ spaces i ++ cs "maxlen="
      Then (W.text r s) R fun t s => Wr W p.st (pre ++ t ++ cs ")") s R fun s => Ret R () s
  Unless W o p.st s R fun s => Named W o s R fun n s => Start W S p.st (n ++ cs "([") p.indent s R fun s =>
    if s.expand = true then rest p.indent s else Named W o s R fun n s => rest (p.indent + (n.length + 1)) s
/-- `strings` and `interpolations`, as if they were given by keyword. -/
def TemplateSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  Named W o s R fun n s => Deeper p.indent (n.length + 1) s fun i s => Then (W.attr "strings" o s) R fun a s => Then (W.attr "interpolations" o s) R fun b s =>
    Start W S p.st (n ++ cs "(") i s R fun s =>
      Then (S.nsItems (W.tuple [W.tuple [W.str (cs "strings"), a], W.tuple [W.str (cs "interpolations"), b]]) ⟨p.st, i, p.allowance, p.ctx, p.level⟩ s) R fun _ s =>
        Close W S p.st i s R
/-- The four attributes, by keyword if `expand`, else by position. -/
def InterpolationSteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  let four (s : PS U O) (k : O → O → O → O → PS U O → Prop) : Prop := Then (W.attr "value" o s) R fun a s => Then (W.attr "expression" o s) R fun b s =>
    Then (W.attr "conversion" o s) R fun c s => Then (W.attr "format_spec" o s) R fun d s => k a b c d s
  Named W o s R fun n s =>
    if s.expand = true then
      let i := p.indent + s.indentPer
      four s fun a b c d s => Start W S p.st (n ++ cs "(") i s R fun s =>
        Then (S.nsItems (W.tuple [W.tuple [W.str (cs "value"), a], W.tuple [W.str (cs "expression"), b], W.tuple [W.str (cs "conversion"), c],
          W.tuple [W.str (cs "format_spec"), d]]) ⟨p.st, i, p.allowance, p.ctx, p.level⟩ s) R fun _ s => Close W S p.st i s R
    else four s fun a b c d s => Wr W p.st (n ++ cs "(") s R fun s =>
      Then (S.formatItems (W.tuple [a, b, c, d]) ⟨p.st, p.indent + n.length, p.allowance, p.ctx, p.level⟩ s) R fun _ s => Wr W p.st (cs ")") s R fun s => Ret R () s
/-- In `expand` mode the bytes are a level deeper, else behind `bytearray(`. They are one level further in the nesting, so that they have no parentheses. -/
def BytearraySteps (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  let rest (i : Int) (s : PS U O) : Prop := Then (W.toBytes o s) R fun b s => Then (S.pprintBytes b ⟨p.st, i, p.allowance + 1, p.ctx, p.level + 1⟩ s) R fun _ s =>
    End W S p.st (cs ")") p.indent s R fun s => Ret R () s
  Start W S p.st (cs "bytearray(") p.indent s R fun s =>
    if s.expand = true then Wr W p.st (spaces s.indentPer) s R fun s => rest (p.indent + s.indentPer) s else rest (p.indent + 10) s

/-! ### Loops -/

/-- The next step is a loop of at most `n` passes from `b`: a pass goes on in `again` or ends in `done`. A loop that still runs after them is left open. -/
def Loop {V : Type} (step : V → PS U O → (V → PS U O → Prop) → (PS U O → Prop) → Prop) (R : Res U O β) (k : PS U O → Prop) : Nat → V → PS U O → Prop
  | 0, _, s => Err R .modelFuel s
  | n + 1, v, s => step v s (Loop step R k n) k

/-- The pieces of `_wrap_bytes_repr`, each but the first in a new line with `i` spaces. -/
def Pieces (st : O) (i : Int) (it : O) (fuel : Nat) (s : PS U O) (R : Res U O Unit) (k : PS U O → Prop) : Prop :=
  Loop (fun first s again done => Then (W.next it s) R fun r s => match r with
    | none => done s
    | some r => Wr W st (if first = true then [] else cs "\n" ++ spaces i) s R fun s => Then (W.write st r s) R fun _ s => again false s) R k fuel true s
/-- At most 4 bytes are not broken. At the outermost level the pieces stand in parentheses, a level deeper in `expand` mode, else one column. -/
def BytesSteps (fuel : Nat) (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  Then (W.len o s) R fun n s =>
    if n ≤ 4 then Then (W.reprO o s) R fun r s => Then (W.write p.st r s) R fun _ s => Ret R () s
    else if p.level = 1 then Deeper p.indent 1 s fun i s => Start W S p.st (cs "(") i s R fun s =>
      Then (W.wrap o (s.width - i) (p.allowance + 1) s) R fun it s => Pieces W p.st i it fuel s R fun s => Close W S p.st i s R
    else Then (W.wrap o (s.width - p.indent) p.allowance s) R fun it s => Pieces W p.st p.indent it fuel s R fun s => Ret R () s

/-- Behind an item: a comma and a new line, but behind the last one a comma if `expand` and nothing else. -/
def Delim (st : O) (last : Prop) [Decidable last] (i : Int) (s : PS U O) (R : Res U O β) (k : PS U O → Prop) : Prop :=
  if ¬last then Wr W st (cs ",\n" ++ spaces i) s R k else if s.expand = true then Wr W st (cs ",") s R k else k s
/-- The items by number; the last is the one with the number `len(items) - 1`. -/
def Each (items : O) (fuel : Nat) (s : PS U O) (R : Res U O Unit) (step : Int → Int → O → PS U O → (PS U O → Prop) → Prop) : Prop :=
  Then (W.len items s) R fun n s => Then (W.iter items s) R fun it s =>
    Loop (fun i s again done => Then (W.next it s) R fun x s => match x with | none => done s | some x => step n i x s (again (i + 1))) R (Ret R ()) fuel (0 : Int) s
/-- `key: value`, each a level deeper than `indent`: the key by `_repr`, the value by `_format_child` behind it, with room for what follows the dict
if it is the last, else for a comma. -/
def DictItemsSteps (fuel : Nat) (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (items, p) := x
  let i := p.indent + s.indentPer
  Each W items fuel s R fun n j x s next => Then (W.unpack x s) R fun kv s => Then (S.repr kv.1 p.ctx p.level s) R fun r s =>
    Then (W.write p.st r s) R fun _ s => Wr W p.st (cs ": ") s R fun s => Then (W.len r s) R fun l s => Then (S.childIndent i (l + 2) s) R fun ci s =>
      Then (W.len r s) R fun l s => Then (S.formatChild kv.2 ⟨p.st, ci, if j = n - 1 then p.allowance else 1, p.ctx, p.level⟩ (l + 2) s) R fun _ s =>
        Delim W p.st (j = n - 1) i s R next
/-- `key=value` at `indent`; a value that is in the context is `...`. -/
def NsItemsSteps (fuel : Nat) (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (items, p) := x
  Each W items fuel s R fun n j x s next => Then (W.unpack x s) R fun kv s => Then (W.write p.st kv.1 s) R fun _ s => Wr W p.st (cs "=") s R fun s =>
    Then (W.has p.ctx (W.id kv.2) s) R fun known s =>
      if known = true then Wr W p.st (cs "...") s R fun s => Delim W p.st (j = n - 1) p.indent s R next
      else Then (W.len kv.1 s) R fun l s => Then (S.childIndent p.indent (l + 1) s) R fun ci s => Then (W.len kv.1 s) R fun l s =>
        Then (S.formatChild kv.2 ⟨p.st, ci, if j = n - 1 then p.allowance else 1, p.ctx, p.level⟩ (l + 1) s) R fun _ s => Delim W p.st (j = n - 1) p.indent s R next

/-- An item. `width` is the room left in this line and `max` that of a whole one, both less by the allowance at the last item. If `compact`, the
`repr` of an item with two characters more goes into this line if there is room, else into a new one if there is room there. Otherwise, or if there is
none, `_format` prints the item in a line of its own. -/
def ItemPass (p : Pos O) (i : Int) (it : O) (R : Res U O Unit) (v : It O) (s : PS U O) (again : It O → PS U O → Prop) (done : PS U O → Prop) : Prop :=
  let nl := cs ",\n" ++ spaces i
  Then (W.next it s) R fun nxt s =>
    let less := if nxt.isNone = true then p.allowance else 0
    let max := v.max - less
    let width := v.width - less
    let plain (d : T) (w : Int) (s : PS U O) : Prop := Wr W p.st d s R fun s => match nxt with
      | none => Then (S.format_ v.ent ⟨p.st, i, p.allowance, p.ctx, p.level⟩ s) R fun _ s => if s.expand = true then Wr W p.st (cs ",") s R done else done s
      | some x => Then (S.format_ v.ent ⟨p.st, i, 1, p.ctx, p.level⟩ s) R fun _ s => again ⟨x, nl, w, max⟩ s
    if s.compact = true then Then (S.repr v.ent p.ctx p.level s) R fun r s => Then (W.len r s) R fun n s =>
      let w := n + 2
      let width' := if width < w then max else width
      let d := if width < w ∧ v.delim ≠ [] then nl else v.delim
      if width' ≥ w then Wr W p.st d s R fun s => Then (W.write p.st r s) R fun _ s => match nxt with
        | none => done s
        | some x => again ⟨x, cs ", ", width' - w, max⟩ s
      else plain d width' s
    else plain v.delim width s
def FormatItemsSteps (fuel : Nat) (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (items, p) := x
  let i := p.indent + s.indentPer
  Then (S.padding p.st s) R fun _ s => let w := s.width - i + 1
    Then (W.iter items s) R fun it s => Then (W.next it s) R fun x s => match x with
      | none => Ret R () s
      | some x => Loop (ItemPass W S p i it R) R (Ret R ()) fuel ⟨x, [], w, w⟩ s
/-- The maps, each by `_format` and with a comma and a new line behind it, but for the one with the number `len(object.maps) - 1`, which has the room for the `)`
and then the `)`. -/
def ChainSteps (fuel : Nat) (x : O × Pos O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, p) := x
  let maps (i : Int) (s : PS U O) : Prop := Then (W.attr "maps" o s) R fun l s => Then (W.iter l s) R fun it s =>
    Loop (fun j s again done => Then (W.next it s) R fun m s => match m with
      | none => done s
      | some m => Then (W.attr "maps" o s) R fun l s => Then (W.len l s) R fun n s =>
        if j = n - 1 then Then (S.format_ m ⟨p.st, i, p.allowance + 1, p.ctx, p.level⟩ s) R fun _ s =>
          let close (s : PS U O) : Prop := End W S p.st (cs ")") (i - s.indentPer) s R (again (j + 1))
          if s.expand = true then Wr W p.st (cs ",") s R close else close s
        else Then (S.format_ m ⟨p.st, i, 1, p.ctx, p.level⟩ s) R fun _ s => Wr W p.st (cs ",\n" ++ spaces i) s R (again (j + 1))) R (Ret R ()) fuel (0 : Int) s
  Then (W.attr "maps" o s) R fun l s => Then (W.len l s) R fun n s =>
    if n = 0 then Then (W.reprO o s) R fun r s => Then (W.write p.st r s) R fun _ s => Ret R () s
    else Named W o s R fun n s => Start W S p.st (n ++ cs "(") (p.indent + s.indentPer) s R fun s =>
      if s.expand = true then maps (p.indent + s.indentPer) s else Named W o s R fun n s => maps (p.indent + (n.length + 1)) s
end

section
variable {U O : Type} (W : World2 U O) (S : Meths2 U O)
set_option allowUnsafeReducibility true in
attribute [local reducible] XM

theorem ite_app {α : Type} (c : Prop) [Decidable c] (a b : M U O α) (s : PS U O) : (if c then a else b) s = if c then a s else b s := by split <;> rfl
theorem deeper_iff {β : Type} (i n : Int) (s : PS U O) (R : Res U O β) (k : Int → PS U O → Prop) : Then (deeper i n s) R k ↔ Deeper i n s k := by
  steps [deeper, Deeper]; split <;> rfl
theorem items_iff {β : Type} (o : O) (s : PS U O) (R : Res U O β) (k : O → PS U O → Prop) : Then (itemsOf W o s) R k ↔ Items W o s R k := by
  steps [itemsOf, Items]
  refine then_congr fun b s => ?_
  cases b <;> simp
theorem unless_iff (o st : O) (m : M U O Unit) (s : PS U O) (R : Res U O Unit) : Then (unlessEmpty W o st m s) R (fun a s => R = (.ok a, s)) ↔
    Unless W o st s R fun s => Then (m s) R fun a s => R = (.ok a, s) := by
  steps [unlessEmpty, Unless]
end

/-- Both sides to the same steps. -/
macro "both" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (rintro ⟨o, p⟩ s R; rw [← then_last]; steps [deeper_iff, items_iff, unless_iff, wr, wrStart, wrEnd, closeParen, Wr, Start, End, Named, Close, $l,*]))

section
variable {U O : Type} (W : World2 U O) (S : Meths2 U O)
set_option allowUnsafeReducibility true in
attribute [local reducible] XM

theorem then_congr2 {o st : O} {s : PS U O} {R : Res U O Unit} {k k' : PS U O → Prop} (h : ∀ s, k s ↔ k' s) : Unless W o st s R k ↔ Unless W o st s R k' := by
  have : k = k' := funext fun s => propext (h s)
  rw [this]
theorem dataclassP_only : Only (DataclassSteps W S) (fun x => dataclassP W S x.1 x.2) := by both [dataclassP, DataclassSteps]; first | done | exact Iff.rfl
theorem dictP_only : Only (DictSteps W S) (fun x => dictP W S x.1 x.2) := by both [dictP, DictSteps]; first | done | exact Iff.rfl
theorem frozendictP_only : Only (FrozendictSteps W S) (fun x => frozendictP W S x.1 x.2) := by both [frozendictP, FrozendictSteps]; first | done | exact Iff.rfl
theorem orderedP_only : Only (OrderedSteps W S) (fun x => orderedP W S x.1 x.2) := by both [orderedP, OrderedSteps]; first | done | exact Iff.rfl
theorem viewP_only : Only (ViewSteps W S) (fun x => viewP W S x.1 x.2) := by both [viewP, ViewSteps]; first | done | exact Iff.rfl
theorem abcViewP_only : Only (AbcViewSteps W S) (fun x => abcViewP W S x.1 x.2) := by both [abcViewP, AbcViewSteps]; first | done | exact Iff.rfl
theorem listP_only : Only (ListSteps W S) (fun x => listP W S x.1 x.2) := by both [listP, ListSteps]; first | done | exact Iff.rfl
theorem proxyP_only : Only (ProxySteps W S) (fun x => proxyP W S x.1 x.2) := by both [proxyP, ProxySteps]; first | done | exact Iff.rfl
theorem namespaceP_only : Only (NamespaceSteps W S) (fun x => namespaceP W S x.1 x.2) := by both [namespaceP, NamespaceSteps]; first | done | exact Iff.rfl
theorem defaultP_only : Only (DefaultSteps W S) (fun x => defaultP W S x.1 x.2) := by both [defaultP, DefaultSteps, List.append_assoc]; first | done | exact Iff.rfl
theorem counterP_only : Only (CounterSteps W S) (fun x => counterP W S x.1 x.2) := by both [counterP, CounterSteps]; first | done | exact Iff.rfl
theorem templateP_only : Only (TemplateSteps W S) (fun x => templateP W S x.1 x.2) := by both [templateP, TemplateSteps]; first | done | exact Iff.rfl
theorem interpolationP_only : Only (InterpolationSteps W S) (fun x => interpolationP W S x.1 x.2) := by both [interpolationP, InterpolationSteps]; first | done | exact Iff.rfl
theorem bytearrayP_only : Only (BytearraySteps W S) (fun x => bytearrayP W S x.1 x.2) := by both [bytearrayP, BytearraySteps]; first | done | exact Iff.rfl
theorem setP_only : Only (SetSteps W S) (fun x => setP' W S x.1 x.2) := by both [setP', SetSteps]; first | done | exact Iff.rfl
theorem tupleP_only : Only (TupleSteps W S) (fun x => tupleP W S x.1 x.2) := by
  both [tupleP, TupleSteps]
  refine then_congr fun _ s => then_congr fun _ s => then_congr fun n s => ?_
  by_cases h : n = 1 <;> cases h2 : s.expand <;> simp [h]
theorem dequeP_only : Only (DequeSteps W S) (fun x => dequeP W S x.1 x.2) := by
  both [dequeP, DequeSteps, List.append_assoc]
  refine then_congr2 W fun s => then_congr fun n s => then_congr fun _ s => then_congr fun _ s => ite_iff ?_ (then_congr fun n s => ?_)
  all_goals
    refine then_congr fun m s => ite_iff Iff.rfl (then_congr fun _ s => then_congr fun m s => then_congr fun r s => ?_)
    cases s.expand <;> simp <;> exact Iff.rfl

theorem loop_iff {V : Type} {R : Res U O Unit} {k : PS U O → Prop} {step : V → PS U O → (V → PS U O → Prop) → (PS U O → Prop) → Prop} {run : Nat → V → M U O Unit}
    (h0 : ∀ v s, run 0 v s = (.error .modelFuel, s)) (h : ∀ n v s, Then (run (n + 1) v s) R (fun _ s => k s) ↔ step v s (fun v s => Then (run n v s) R fun _ s => k s) k) :
    ∀ n v s, Then (run n v s) R (fun _ s => k s) ↔ Loop step R k n v s
  | 0, v, s => by rw [h0]; exact then_error _ _ _ _
  | n + 1, v, s => by
    rw [h, Loop]
    have : (fun v s => Then (run n v s) R fun _ s => k s) = Loop step R k n := by funext v s; exact propext (loop_iff h0 h n v s)
    rw [this]

theorem pieces_iff (st : O) (i : Int) (it : O) (fuel : Nat) (s : PS U O) (R : Res U O Unit) (k : PS U O → Prop) :
    Then (bytesLoop W st ([10] ++ spaces i) it fuel [] s) R (fun _ s => k s) ↔ Pieces W st i it fuel s R k := by
  unfold Pieces
  refine loop_iff (run := fun n (first : Bool) => bytesLoop W st ([10] ++ spaces i) it n (if first = true then [] else [10] ++ spaces i)) (fun _ _ => rfl) (fun n first s => ?_) fuel true s
  steps [bytesLoop]
  refine then_congr fun r s => ?_
  cases r with
  | none => steps []
  | some r =>
    steps [wr, Wr]
    cases first <;> simp <;> exact Iff.rfl
theorem bytesP_only (fuel : Nat) : Only (BytesSteps W S fuel) (fun x => bytesP W S fuel x.1 x.2) := by
  both [bytesP, BytesSteps]
  refine then_congr fun n s => ite_iff Iff.rfl (ite_iff ?_ (then_congr fun it s => (pieces_iff W _ _ _ _ _ _ _).symm))
  show Deeper _ _ _ _ ↔ Deeper _ _ _ _
  unfold Deeper
  exact then_congr fun _ s => then_congr fun _ s => then_congr fun it s => (pieces_iff W _ _ _ _ _ _ fun s => _).symm

theorem delim_iff (st : O) (last : Prop) [Decidable last] (i : Int) (s : PS U O) (R : Res U O Unit) (k : PS U O → Prop) :
    Then (delim W st (decide last) (cs ",\n" ++ spaces i) s) R (fun _ s => k s) ↔ Delim W st last i s R k := by
  steps [delim, Delim, wr, Wr]
  by_cases h : last <;> simp [h] <;> exact Iff.rfl
theorem each_iff (items : O) (fuel : Nat) (s : PS U O) (R : Res U O Unit) (body : Bool → O → M U O Unit)
    (step : Int → Int → O → PS U O → (PS U O → Prop) → Prop)
    (h : ∀ n j x s (next : PS U O → Prop), Then (body (decide (j = n - 1)) x s) R (fun _ s => next s) ↔ step n j x s next) :
    Then (W.len items s) R (fun n s => Then (W.iter items s) R fun it s => Then (eachItem W body (n - 1) it fuel 0 s) R fun _ s => R = (.ok (), s)) ↔
      Each W items fuel s R step := by
  unfold Each
  refine then_congr fun n s => then_congr fun it s => ?_
  refine loop_iff (run := fun m (j : Int) => eachItem W body (n - 1) it m j) (fun _ _ => rfl) (fun m j s => ?_) fuel 0 s
  steps [eachItem]
  refine then_congr fun x s => ?_
  cases x with
  | none => steps []
  | some x => steps []; exact h n j x s _
theorem dictItemsP_only (fuel : Nat) : Only (DictItemsSteps W S fuel) (fun x => dictItemsP W S fuel x.1 x.2) := by
  both [dictItemsP, DictItemsSteps]
  rename_i o p s R
  refine (each_iff W o fuel s R _ _ fun n j x s next => ?_).symm
  steps [dictItem, delim_iff, wr, decide_eq_true_eq]
theorem nsItemsP_only (fuel : Nat) : Only (NsItemsSteps W S fuel) (fun x => nsItemsP W S fuel x.1 x.2) := by
  both [nsItemsP, NsItemsSteps]
  rename_i o p s R
  refine (each_iff W o fuel s R _ _ fun n j x s next => ?_).symm
  steps [nsItem, delim_iff, wr, decide_eq_true_eq]
  exact Iff.rfl

theorem itemsPass_iff (p : Pos O) (i : Int) (it : O) (R : Res U O Unit) (v : It O) (s : PS U O) (again : It O → PS U O → Prop) (done : PS U O → Prop) :
    Then (itemsPass W S p i it v s) R (fun r s => match r with | none => done s | some v => again v s) ↔ ItemPass W S p i it R v s again done := by
  steps [itemsPass, itemsRest, ItemPass]
  refine then_congr fun nxt s => ?_
  cases nxt with
  | none =>
    simp only [Option.isNone_none, if_true, Option.map_none]
    steps [wr, Wr, if_true]
    try exact Iff.rfl
  | some x =>
    simp only [Option.isNone_some, Bool.false_eq_true, if_false, Option.map_some, Int.sub_zero]
    steps [wr, Wr, if_false, Bool.false_eq_true]
    try exact Iff.rfl
theorem formatItemsP_only (fuel : Nat) : Only (FormatItemsSteps W S fuel) (fun x => formatItemsP W S fuel x.1 x.2) := by
  both [formatItemsP, FormatItemsSteps]
  rename_i o p s0 R
  refine then_congr fun _ s => then_congr fun it s => then_congr fun x s => ?_
  cases x with
  | none => steps []
  | some x =>
    steps []
    symm
    refine loop_iff (k := Ret R ()) (step := ItemPass W S p (p.indent + s0.indentPer) it R) (run := fun n v => itemsLoop W S p (p.indent + s0.indentPer) it n v) (fun _ _ => rfl) (fun n v s => ?_) fuel _ s
    steps [itemsLoop]
    rw [← itemsPass_iff]
    refine then_congr fun r s => ?_
    cases r <;> steps []
theorem chainP_only (fuel : Nat) : Only (ChainSteps W S fuel) (fun x => chainP W S fuel x.1 x.2) := by
  have loop : ∀ (o it : O) (p : Pos O) (i : Int) (s : PS U O) (R : Res U O Unit), Then (mapsLoop W S o it p i fuel 0 s) R (fun _ s => R = (.ok (), s)) ↔ _ := fun o it p i s R =>
    loop_iff (run := fun n j => mapsLoop W S o it p i n j) (step := fun j s again done => Then (W.next it s) R fun m s => match m with
      | none => done s
      | some m => Then (W.attr "maps" o s) R fun l s => Then (W.len l s) R fun n s =>
        if j = n - 1 then Then (S.format_ m ⟨p.st, i, p.allowance + 1, p.ctx, p.level⟩ s) R fun _ s =>
          let close (s : PS U O) : Prop := End W S p.st (cs ")") (i - s.indentPer) s R (again (j + 1))
          if s.expand = true then Wr W p.st (cs ",") s R close else close s
        else Then (S.format_ m ⟨p.st, i, 1, p.ctx, p.level⟩ s) R fun _ s => Wr W p.st (cs ",\n" ++ spaces i) s R (again (j + 1))) (fun _ _ => rfl) (fun n j s => by
      steps [mapsLoop]
      refine then_congr fun m s => ?_
      cases m with
      | none => steps []
      | some m => steps [wr, Wr, closeParen, wrEnd, End]; exact Iff.rfl) fuel 0 s
  both [chainP, ChainSteps]
  refine then_congr fun l s => then_congr fun n s => ite_iff Iff.rfl (then_congr fun n s => then_congr fun _ s => then_congr fun _ s => ite_iff ?_ (then_congr fun n s => ?_)) <;>
    exact then_congr fun l s => then_congr fun it s => (loop _ _ _ _ _ _).symm
end

end PyLean.TextLibs.Pp
