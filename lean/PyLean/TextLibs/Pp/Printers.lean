import PyLean.TextLibs.Pp.Spec

/-!
The printers of the containers, Lib/pprint.py:263-811, CPython 3.15.2, but for `_pprint_str`. `World2` says what they do with an object beyond
`World`, and `Meths2` what the other methods of `self` do: any code.
-/

namespace PyLean.TextLibs.Pp

open PyLean PyLean.CoreLibs.Cli

structure World2 (U O : Type) extends World U O where
  /-- `o.__class__.__name__` -/
  clsName : O → M U O T
  /-- `o.name`; `o.name()`; `o.__dict__.items()` -/
  attr : String → O → M U O O
  meth : String → O → M U O O
  dictItems : O → M U O O
  /-- `repr(o)` -/
  reprO : O → M U O O
  /-- `sorted(o, key=_safe_tuple)`, or with `_safe_key` for `false` -/
  sorted : Bool → O → M U O O
  /-- `list(o)`, `bytes(o)`, and a tuple of two or more objects -/
  toList : O → M U O O
  toBytes : O → M U O O
  tuple : List O → O
  /-- `iter(o)`; the next object, `none` for StopIteration; `a, b = o` -/
  iter : O → M U O O
  next : O → M U O (Option O)
  unpack : O → M U O (O × O)
  /-- `id(o) in context` is `has`. `type(o) is SimpleNamespace`, `o.__class__ is set`, `isinstance(o, dict_items)` -/
  isNamespace : O → M U O Bool
  isSet : O → M U O Bool
  isItemsView : O → M U O Bool
  /-- `[(f.name, getattr(o, f.name)) for f in fields(o) if f.repr]` -/
  fields : O → M U O O
  /-- `'%s' % o` -/
  text : O → M U O T
  /-- The pieces of `_wrap_bytes_repr(o, width, allowance)` -/
  wrap : O → Int → Int → M U O O

/-- The arguments of a printer after `object`: `stream`, `indent`, `allowance`, `context`, `level`. -/
structure Pos (O : Type) where
  st : O
  indent : Int
  allowance : Int
  ctx : O
  level : Int

structure Meths2 (U O : Type) where
  repr : O → O → Int → M U O O
  format_ : O → Pos O → M U O Unit
  formatItems : O → Pos O → M U O Unit
  dictItems : O → Pos O → M U O Unit
  nsItems : O → Pos O → M U O Unit
  /-- with `prefix_len` -/
  formatChild : O → Pos O → Int → M U O Unit
  pprintDict : O → Pos O → M U O Unit
  pprintBytes : O → Pos O → M U O Unit
  blockStart : T → Int → M U O T
  blockEnd : T → Int → M U O T
  childIndent : Int → Int → M U O Int
  padding : O → M U O Unit

section
variable {U O : Type} (W : World2 U O) (S : Meths2 U O)

def wr (st : O) (t : T) : M U O Unit := W.write st (W.str t)
/-- `write(self._format_block_start(t, indent))`, and with `_format_block_end` -/
def wrStart (st : O) (t : T) (i : Int) : M U O Unit := do let x ← S.blockStart t i; wr W st x
def wrEnd (st : O) (t : T) (i : Int) : M U O Unit := do let x ← S.blockEnd t i; wr W st x
/-- `if not len(object): write(repr(object)); return`, else the rest -/
def unlessEmpty (o st : O) (k : M U O Unit) : M U O Unit := do
  if (← W.len o) = 0 then W.write st (← W.reprO o) else k
/-- `sorted(object.items(), key=_safe_tuple)` if `_sort_dicts`, else `object.items()` -/
def itemsOf (o : O) : M U O O := do
  if (← W.truth (← get (·.sort))) = true then W.sorted true (← W.meth "items" o) else W.meth "items" o
/-- `indent += self._indent_per_level` in `expand` mode, else `indent += n` -/
def deeper (indent n : Int) : M U O Int := do
  if (← get (·.expand)) = true then return indent + (← get (·.indentPer)) else return indent + n
/-- `write(self._format_block_end(')', indent - self._indent_per_level))` -/
def closeParen (st : O) (indent : Int) : M U O Unit := do wrEnd W S st [41] (indent - (← get (·.indentPer)))

/-- `_pprint_dataclass`, :263-275 -/
def dataclassP (o : O) (p : Pos O) : M U O Unit := do
  let n ← W.clsName o
  let i ← deeper p.indent (n.length + 1)
  let items ← W.fields o
  wrStart W S p.st (n ++ [40]) i
  S.nsItems items { p with indent := i }
  closeParen W S p.st i
/-- `_pprint_dict`, :279-291 -/
def dictP (o : O) (p : Pos O) : M U O Unit := do
  wrStart W S p.st [123] p.indent
  S.padding p.st
  if (← W.len o) = 0 then wrEnd W S p.st [125] p.indent
  else
    let items ← itemsOf W o
    S.dictItems items { p with allowance := p.allowance + 1 }
    wrEnd W S p.st [125] p.indent
/-- `_pprint_frozendict`, :295-317 -/
def frozendictP (o : O) (p : Pos O) : M U O Unit := unlessEmpty W o p.st do
  let n ← W.clsName o
  wrStart W S p.st (n ++ cs "({") p.indent
  S.padding p.st
  let items ← itemsOf W o
  let n ← W.clsName o
  let i ← S.childIndent p.indent (n.length + 1)
  S.dictItems items { p with indent := i, allowance := p.allowance + 2 }
  wrEnd W S p.st (cs "})") p.indent
/-- `_pprint_ordered_dict`, :321-336 -/
def orderedP (o : O) (p : Pos O) : M U O Unit := unlessEmpty W o p.st do
  wr W p.st ((← W.clsName o) ++ [40])
  let l ← W.toList (← W.meth "items" o)
  let n ← W.clsName o
  let i ← S.childIndent p.indent (n.length + 1)
  let n ← W.clsName o
  S.formatChild l { p with indent := i, allowance := p.allowance + 1 } (n.length + 1)
  wr W p.st [41]
/-- `_pprint_dict_view`, :340-360 -/
def viewP (o : O) (p : Pos O) : M U O Unit := do
  let key ← W.isItemsView o
  wrStart W S p.st ((← W.clsName o) ++ cs "([") p.indent
  if (← W.len o) = 0 then wrEnd W S p.st (cs "])") p.indent
  else
    let l ← if (← W.truth (← get (·.sort))) = true then W.sorted key o else pure o
    S.formatItems l { p with allowance := p.allowance + 2 }
    wrEnd W S p.st (cs "])") p.indent
/-- `_pprint_mapping_abc_view`, :362-368 -/
def abcViewP (o : O) (p : Pos O) : M U O Unit := do
  wr W p.st ((← W.clsName o) ++ [40])
  S.format_ (← W.attr "_mapping" o) p
  wr W p.st [41]
/-- `_pprint_list`, :385-389 -/
def listP (o : O) (p : Pos O) : M U O Unit := do
  wrStart W S p.st [91] p.indent
  S.formatItems o { p with allowance := p.allowance + 1 }
  wrEnd W S p.st [93] p.indent
/-- `_pprint_tuple`, :393-401 -/
def tupleP (o : O) (p : Pos O) : M U O Unit := do
  wrStart W S p.st [40] p.indent
  let one ← if (← W.len o) = 1 then (do return !(← get (·.expand))) else pure false
  let e : T := if one = true then cs ",)" else cs ")"
  S.formatItems o { p with allowance := p.allowance + e.length }
  wrEnd W S p.st e p.indent
/-- `_pprint_set`, :405-421 -/
def setP' (o : O) (p : Pos O) : M U O Unit := unlessEmpty W o p.st do
  if (← W.isSet o) = true then
    wrStart W S p.st [123] p.indent
    let l ← W.sorted false o
    S.formatItems l { p with allowance := p.allowance + 1 }
    wrEnd W S p.st [125] p.indent
  else
    wrStart W S p.st ((← W.clsName o) ++ cs "({") p.indent
    let i ← if (← get (·.expand)) = true then pure p.indent else (do return p.indent + ((← W.clsName o).length + 1))
    let l ← W.sorted false o
    S.formatItems l { p with indent := i, allowance := p.allowance + 2 }
    wrEnd W S p.st (cs "})") i
/-- The loop over the pieces, :496-501: `delim` before each but the first -/
def bytesLoop (st : O) (delim : T) (it : O) : Nat → T → M U O Unit
  | 0, _ => raise .modelFuel
  | n + 1, d => do
    match ← W.next it with
    | none => return
    | some r =>
      wr W st d
      W.write st r
      bytesLoop st delim it n (if d = [] then delim else d)
/-- `_pprint_bytes`, :483-503 -/
def bytesP (fuel : Nat) (o : O) (p : Pos O) : M U O Unit := do
  if (← W.len o) ≤ 4 then W.write p.st (← W.reprO o)
  else if p.level = 1 then
    let i ← deeper p.indent 1
    wrStart W S p.st [40] i
    let it ← W.wrap o ((← get (·.width)) - i) (p.allowance + 1)
    bytesLoop W p.st ([10] ++ spaces i) it fuel []
    closeParen W S p.st i
  else
    let it ← W.wrap o ((← get (·.width)) - p.indent) p.allowance
    bytesLoop W p.st ([10] ++ spaces p.indent) it fuel []
/-- `_pprint_bytearray`, :507-517 -/
def bytearrayP (o : O) (p : Pos O) : M U O Unit := do
  wrStart W S p.st (cs "bytearray(") p.indent
  let i ← if (← get (·.expand)) = true then (do
      wr W p.st (spaces (← get (·.indentPer)))
      return p.indent + (← get (·.indentPer))) else pure (p.indent + 10)
  S.pprintBytes (← W.toBytes o) { p with indent := i, allowance := p.allowance + 1, level := p.level + 1 }
  wrEnd W S p.st [41] p.indent
/-- `_pprint_mappingproxy`, :521-532 -/
def proxyP (o : O) (p : Pos O) : M U O Unit := do
  wr W p.st (cs "mappingproxy(")
  let c ← W.meth "copy" o
  let i ← S.childIndent p.indent 13
  S.formatChild c { p with indent := i, allowance := p.allowance + 1 } 13
  wr W p.st [41]
/-- `_pprint_simplenamespace`, :536-551 -/
def namespaceP (o : O) (p : Pos O) : M U O Unit := do
  let n ← if (← W.isNamespace o) = true then pure (cs "namespace") else W.clsName o
  let i ← deeper p.indent (n.length + 1)
  let items ← W.dictItems o
  wrStart W S p.st (n ++ [40]) i
  S.nsItems items { p with indent := i }
  closeParen W S p.st i
/-- `_pprint_default_dict`, :665-678 -/
def defaultP (o : O) (p : Pos O) : M U O Unit := unlessEmpty W o p.st do
  let rdf ← S.repr (← W.attr "default_factory" o) p.ctx p.level
  if (← get (·.expand)) = true then
    let n ← W.clsName o
    wr W p.st (n ++ [40] ++ (← W.text rdf) ++ cs ", ")
    S.pprintDict o { p with allowance := p.allowance + 1 }
    wr W p.st [41]
  else
    let i := p.indent + ((← W.clsName o).length + 1)
    let n ← W.clsName o
    wr W p.st (n ++ [40] ++ (← W.text rdf) ++ cs ",\n" ++ spaces i)
    S.pprintDict o { p with indent := i, allowance := p.allowance + 1 }
    wr W p.st [41]
/-- `_pprint_counter`, :682-698 -/
def counterP (o : O) (p : Pos O) : M U O Unit := unlessEmpty W o p.st do
  wrStart W S p.st ((← W.clsName o) ++ cs "({") p.indent
  S.padding p.st
  let items ← W.meth "most_common" o
  let n ← W.clsName o
  let i ← S.childIndent p.indent (n.length + 1)
  S.dictItems items { p with indent := i, allowance := p.allowance + 2 }
  wrEnd W S p.st (cs "})") p.indent
/-- `_pprint_deque`, :725-744 -/
def dequeP (o : O) (p : Pos O) : M U O Unit := unlessEmpty W o p.st do
  wrStart W S p.st ((← W.clsName o) ++ cs "([") p.indent
  let i ← if (← get (·.expand)) = true then pure p.indent else (do return p.indent + ((← W.clsName o).length + 1))
  if W.isNone (← W.attr "maxlen" o) then
    S.formatItems o { p with indent := i, allowance := p.allowance + 2 }
    wrEnd W S p.st (cs "])") i
  else
    S.formatItems o { p with indent := i, allowance := 2 }
    let rml ← S.repr (← W.attr "maxlen" o) p.ctx p.level
    if (← get (·.expand)) = true then wr W p.st ([10] ++ spaces i ++ cs "], maxlen=" ++ (← W.text rml) ++ [41])
    else wr W p.st (cs "],\n" ++ spaces i ++ cs "maxlen=" ++ (← W.text rml) ++ [41])
/-- `_pprint_template`, :763-780 -/
def templateP (o : O) (p : Pos O) : M U O Unit := do
  let n ← W.clsName o
  let i ← deeper p.indent (n.length + 1)
  let a ← W.attr "strings" o
  let b ← W.attr "interpolations" o
  let c := W.tuple [W.tuple [W.str (cs "strings"), a], W.tuple [W.str (cs "interpolations"), b]]
  wrStart W S p.st (n ++ [40]) i
  S.nsItems c { p with indent := i }
  closeParen W S p.st i
/-- `_pprint_interpolation`, :782-811 -/
def interpolationP (o : O) (p : Pos O) : M U O Unit := do
  let n ← W.clsName o
  if (← get (·.expand)) = true then
    let i := p.indent + (← get (·.indentPer))
    let a ← W.attr "value" o
    let b ← W.attr "expression" o
    let c ← W.attr "conversion" o
    let d ← W.attr "format_spec" o
    let q (s : String) (x : O) : O := W.tuple [W.str (cs s), x]
    wrStart W S p.st (n ++ [40]) i
    S.nsItems (W.tuple [q "value" a, q "expression" b, q "conversion" c, q "format_spec" d]) { p with indent := i }
    closeParen W S p.st i
  else
    let a ← W.attr "value" o
    let b ← W.attr "expression" o
    let c ← W.attr "conversion" o
    let d ← W.attr "format_spec" o
    wr W p.st (n ++ [40])
    S.formatItems (W.tuple [a, b, c, d]) { p with indent := p.indent + n.length }
    wr W p.st [41]

/-! ### The loops over items -/

/-- What `_format_dict_items` and `_format_namespace_items` do after each item: `last` is whether its number is `len(items) - 1`. -/
def delim (st : O) (last : Bool) (nl : T) : M U O Unit := do
  if last = false then wr W st nl
  else if (← get (·.expand)) = true then wr W st [44] else return
/-- The body of the loop of `_format_dict_items`, :562-578 -/
def dictItem (p : Pos O) (indent : Int) (last : Bool) (x : O) : M U O Unit := do
  let (k, e) ← W.unpack x
  let rep ← S.repr k p.ctx p.level
  W.write p.st rep
  wr W p.st (cs ": ")
  let n ← W.len rep
  let i ← S.childIndent indent (n + 2)
  let n ← W.len rep
  S.formatChild e { p with indent := i, allowance := if last = true then p.allowance else 1 } (n + 2)
  delim W p.st last (cs ",\n" ++ spaces indent)
/-- The same of `_format_namespace_items`, :584-605 -/
def nsItem (p : Pos O) (last : Bool) (x : O) : M U O Unit := do
  let (k, e) ← W.unpack x
  W.write p.st k
  wr W p.st [61]
  if (← W.has p.ctx (W.id e)) = true then
    wr W p.st (cs "...")
    delim W p.st last (cs ",\n" ++ spaces p.indent)
  else
    let n ← W.len k
    let i ← S.childIndent p.indent (n + 1)
    let n ← W.len k
    S.formatChild e { p with indent := i, allowance := if last = true then p.allowance else 1 } (n + 1)
    delim W p.st last (cs ",\n" ++ spaces p.indent)
/-- `for i, x in enumerate(items)` from `i` on -/
def eachItem (body : Bool → O → M U O Unit) (last : Int) (it : O) : Nat → Int → M U O Unit
  | 0, _ => raise .modelFuel
  | n + 1, i => do
    match ← W.next it with
    | none => return
    | some x =>
      body (decide (i = last)) x
      eachItem body last it n (i + 1)
/-- `_format_dict_items`, :555-578, and `_format_namespace_items`, :580-605 -/
def dictItemsP (fuel : Nat) (items : O) (p : Pos O) : M U O Unit := do
  let i := p.indent + (← get (·.indentPer))
  let n ← W.len items
  let it ← W.iter items
  eachItem W (dictItem W S p i) (n - 1) it fuel 0
def nsItemsP (fuel : Nat) (items : O) (p : Pos O) : M U O Unit := do
  let n ← W.len items
  let it ← W.iter items
  eachItem W (nsItem W S p) (n - 1) it fuel 0

/-- The variables of the loop of `_format_items`: the next object, `delim`, `width`, `max_width`. -/
structure It (O : Type) where
  ent : O
  delim : T
  width : Int
  max : Int
/-- A pass behind `next(it)`, :624-647, which gave `nxt`; `none` after the last. -/
def itemsRest (p : Pos O) (indent : Int) (v : It O) (nxt : Option O) : M U O (Option (It O)) := do
  let nl : T := cs ",\n" ++ spaces indent
  let last := nxt.isNone
  let max := if last = true then v.max - p.allowance else v.max
  let width := if last = true then v.width - p.allowance else v.width
  let go (d : T) (w : Int) : Option (It O) := nxt.map fun x => ⟨x, d, w, max⟩
  let plain (d : T) (w : Int) : M U O (Option (It O)) := do
    wr W p.st d
    S.format_ v.ent { p with indent := indent, allowance := if last = true then p.allowance else 1 }
    if last = true then
      if (← get (·.expand)) = true then
        wr W p.st [44]
        return none
      else return none
    else return go nl w
  if (← get (·.compact)) = true then
    let rep ← S.repr v.ent p.ctx p.level
    let w := (← W.len rep) + 2
    let width' := if width < w then max else width
    let d := if width < w ∧ v.delim ≠ [] then nl else v.delim
    if width' ≥ w then
      wr W p.st d
      W.write p.st rep
      return go (cs ", ") (width' - w)
    else plain d width'
  else plain v.delim width
/-- A pass, :621-647 -/
def itemsPass (p : Pos O) (indent : Int) (it : O) (v : It O) : M U O (Option (It O)) := do
  let nxt ← W.next it
  itemsRest W S p indent v nxt
def itemsLoop (p : Pos O) (indent : Int) (it : O) : Nat → It O → M U O Unit
  | 0, _ => raise .modelFuel
  | n + 1, v => do
    match ← itemsPass W S p indent it v with
    | none => return
    | some v => itemsLoop p indent it n v
/-- `_format_items`, :607-647 -/
def formatItemsP (fuel : Nat) (items : O) (p : Pos O) : M U O Unit := do
  let i := p.indent + (← get (·.indentPer))
  S.padding p.st
  let w := (← get (·.width)) - i + 1
  let it ← W.iter items
  match ← W.next it with
  | none => return
  | some x => itemsLoop W S p i it fuel ⟨x, [], w, w⟩

/-- The loop of `_pprint_chain_map`, :711-721, from `i` on -/
def mapsLoop (o it : O) (p : Pos O) (indent : Int) : Nat → Int → M U O Unit
  | 0, _ => raise .modelFuel
  | n + 1, i => do
    match ← W.next it with
    | none => return
    | some m =>
      let l ← W.len (← W.attr "maps" o)
      if i = l - 1 then
        S.format_ m { p with indent := indent, allowance := p.allowance + 1 }
        if (← get (·.expand)) = true then wr W p.st [44]
        closeParen W S p.st indent
        mapsLoop o it p indent n (i + 1)
      else
        S.format_ m { p with indent := indent, allowance := 1 }
        wr W p.st (cs ",\n" ++ spaces indent)
        mapsLoop o it p indent n (i + 1)
/-- `_pprint_chain_map`, :702-721 -/
def chainP (fuel : Nat) (o : O) (p : Pos O) : M U O Unit := do
  if (← W.len (← W.attr "maps" o)) = 0 then W.write p.st (← W.reprO o)
  else
    let n ← W.clsName o
    wrStart W S p.st (n ++ [40]) (p.indent + (← get (·.indentPer)))
    let i ← if (← get (·.expand)) = true then (do return p.indent + (← get (·.indentPer))) else (do return p.indent + ((← W.clsName o).length + 1))
    let it ← W.iter (← W.attr "maps" o)
    mapsLoop W S o it p i fuel 0
end

end PyLean.TextLibs.Pp
