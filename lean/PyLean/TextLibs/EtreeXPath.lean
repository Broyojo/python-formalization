import PyLean.TextLibs.EtreePath

/-!
Running ElementPath (Lib/xml/etree/ElementPath.py, CPython 3.15.2) on element graphs with
identity: the selector generators of `prepare_child`, `prepare_star`, `prepare_self`,
`prepare_descendant`, `prepare_parent` and `prepare_predicate`, `get_parent_map` and
`_SelectorContext`, `_prepare_tag`, and `iterfind`, `find`, `findall` and `findtext` with the
module's selector cache `_cache`. The compile half (`xpathTokenizer`, `Sel`, `iterfindPath`) is in
`EtreePath.lean`.

Element interface. ElementPath is pure Python and calls these element methods: iteration over
children, `tag`, `text`, `get`, `iter`, `iter(tag)`, `itertext`, `find`, `findall` and
`iterfind`, and it hashes elements in dicts. An element here (`XE`) is an
`xml.etree.ElementTree.Element`, either the C accelerator's or the pure-Python twin's (`EKind`),
never a subclass that overrides these methods (scope). Its identity is `id`; a graph with shared
subelements (the same element appended twice, or to two parents) is unfolded into a tree in which
every occurrence of an element carries the same id and the same contents. Cycles are out of scope
(`iter()` would never end). Tags are a str or the `Comment`/`ProcessingInstruction` factory
(`XTag.fn`), attribute keys and values are str, and the graph is not mutated while a generator
runs. The two kinds differ only where ElementPath calls back into the element: the C `find` and
`findall` take a fast path when `checkpath` finds no XPath character (Modules/_elementtree.c:
1295-1420), and the C `itertext` still walks the children of a comment (:2299-2305), where the
twin's `itertext` stops (ElementTree.py:399-416).

Generators. A generator is described by what it yields before it raises or ends (`XGen`): for a
chain of generators that only pull from their input this is exact, and `find` takes the first
element even when a later step would raise. Nested ElementPath calls made by predicates
(`elem.find(tag)`, `parent.findall(elem.tag)`, `elem.iterfind(tag)`) run through `epRun` with
`namespaces=None`; recursion is bounded by fuel (`modelFuel`; Python would raise RecursionError,
which only a tag holding a position predicate can provoke). The cache is modelled at the top-level
call (`iterfindCached`); the nested calls compile without it, which `iterfindCached_transparent`
justifies: a coherent cache returns what compiling returns.
-/

namespace PyLean.TextLibs.Etree

open PyLean

/-! ## Elements -/

/-- A tag: a str, or a non-str callable (`Comment` is `fn 0`, `ProcessingInstruction` `fn 1`). -/
inductive XTag where
  | str (s : S)
  | fn (k : Nat)
  deriving DecidableEq, Repr

/-- An element: identity, tag, text, tail, attributes (dict items), children. -/
inductive XE where
  | mk (id : Nat) (tag : XTag) (text tail : Option S) (attrib : List (S × S)) (kids : List XE)
  deriving Repr

mutual
def XE.decEq : (a b : XE) → Decidable (a = b)
  | .mk i t x y a k, .mk i' t' x' y' a' k' =>
    if h : i = i' ∧ t = t' ∧ x = x' ∧ y = y' ∧ a = a' then
      match XE.decEqList k k' with
      | isTrue hk => isTrue (by obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; rw [hk])
      | isFalse hk => isFalse (by intro he; cases he; exact hk rfl)
    else isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl, rfl, rfl⟩)
def XE.decEqList : (a b : List XE) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | a :: as, b :: bs =>
    match XE.decEq a b, XE.decEqList as bs with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse (by intro h; cases h; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro h; cases h; exact h2 rfl)
end

instance : DecidableEq XE := XE.decEq

instance : Inhabited XE := ⟨.mk 0 (.str []) none none [] []⟩

namespace XE
def id : XE → Nat | .mk i _ _ _ _ _ => i
def tag : XE → XTag | .mk _ t _ _ _ _ => t
def text : XE → Option S | .mk _ _ x _ _ _ => x
def tail : XE → Option S | .mk _ _ _ y _ _ => y
def attrib : XE → List (S × S) | .mk _ _ _ _ a _ => a
def kids : XE → List XE | .mk _ _ _ _ _ k => k
/-- `elem.get(key)`. -/
def get (e : XE) (k : S) : Option S := nsLookup e.attrib k
end XE

mutual
/-- `elem.iter()`: the element, then its subelements in document order. -/
def XE.iter : XE → List XE
  | .mk i t x y a k => .mk i t x y a k :: iterKids k
def iterKids : List XE → List XE
  | [] => []
  | e :: es => e.iter ++ iterKids es
end

/-- `elem.iter(tag)` for a str `tag` (ElementTree.py:377-397): `"*"` means every element. -/
def iterTag (e : XE) (t : S) : List XE :=
  if t = lit "*" then e.iter else e.iter.filter (·.tag == .str t)

/-- `if t: yield t` for a text or tail. -/
def nz : Option S → List S
  | some s => if s = [] then [] else [s]
  | none => []

mutual
/-- The twin's `itertext` (ElementTree.py:399-416): nothing for a non-str tag. -/
def textPy : XE → List S
  | .mk _ t x _ _ k => match t with
    | .fn _ => []
    | .str _ => nz x ++ textPyKids k
def textPyKids : List XE → List S
  | [] => []
  | e :: es => textPy e ++ nz e.tail ++ textPyKids es
end

mutual
/-- The C `itertext` (`elementiter_next`, Modules/_elementtree.c:2230-2339): a non-str tag skips
only the element's own text; its children and their tails are still visited. -/
def textC : XE → List S
  | .mk _ t x _ _ k => (match t with | .fn _ => [] | .str _ => nz x) ++ textCKids k
def textCKids : List XE → List S
  | [] => []
  | e :: es => textC e ++ nz e.tail ++ textCKids es
end

/-- Which `Element` class the graph is made of. -/
inductive EKind where
  | c
  | py
  deriving DecidableEq, Repr

/-- `"".join(elem.itertext())`. -/
def itertextK (K : EKind) (e : XE) : S :=
  match K with
  | .c => (textC e).flatten
  | .py => (textPy e).flatten

/-! ## Generators -/

/-- What a generator yields, and the exception it then raises (`none`: it ends). -/
abbrev XGen := List XE × Option PyExc

/-- `for elem in result:` where the body, for one element, yields `f elem` or raises. -/
def eachGen (f : XE → Py (List XE)) : List XE → XGen
  | [] => ([], none)
  | e :: es => match f e with
    | .error x => ([], some x)
    | .ok out => let r := eachGen f es; (out ++ r.1, r.2)

/-- A step's own outcome, then the input's exception once the input is exhausted. -/
def thenErr (r : XGen) (err : Option PyExc) : XGen :=
  (r.1, match r.2 with | some x => some x | none => err)

/-- `if cond: yield elem` with a fallible condition. -/
def keepIf (p : XE → Py Bool) (e : XE) : Py (List XE) :=
  match p e with
  | .error x => .error x
  | .ok b => .ok (if b then [e] else [])

/-! ## `_prepare_tag` (ElementPath.py:112-150) -/

/-- The `select` that `_prepare_tag` builds, by its closure variables. -/
inductive WildSel where
  /-- `'{*}*'`, :114-121. -/
  | anyStr
  /-- `'{}*'`, :122-128. -/
  | noNs
  /-- `'{*}name'`, :129-138: `tag` is `name`, `suffix` is `'}name'`. -/
  | anyNs (tag suffix : S)
  /-- `'{ns}*'`, :139-147: `ns` is `'{ns}'`. -/
  | inNs (ns : S)
  deriving DecidableEq, Repr

def strOf (s : S) : String := String.ofList (s.map Char.ofNat)

/-- `_prepare_tag(tag)`, ElementPath.py:112-150. -/
def prepareTag (tag : S) : Py WildSel :=
  if tag = lit "{*}*" then .ok .anyStr
  else if tag = lit "{}*" then .ok .noNs
  else if tag.take 3 = lit "{*}" then .ok (.anyNs (tag.drop 3) (tag.drop 2))
  else if tag.drop (tag.length - 2) = lit "}*" then .ok (.inNs (tag.take (tag.length - 1)))
  else .error (.named "RuntimeError" ("internal parser error, got " ++ strOf tag))

/-- The test inside each `select`'s loop, on one element's tag. -/
def wildTest : WildSel → XTag → Py Bool
  | .anyStr, t => .ok (match t with | .str _ => true | .fn _ => false)
  | .noNs, .str el => match el.head? with
    | some c0 => .ok (c0 ≠ ch '{')
    | none => .error (.indexError "string index out of range")
  | .noNs, .fn _ => .ok false
  | .anyNs tag suffix, t =>
    .ok (t == .str tag || match t with
      | .str el => el.drop (el.length - suffix.length) == suffix
      | .fn _ => false)
  | .inNs ns, .str el => .ok (el.take ns.length == ns)
  | .inNs _, .fn _ => .ok false

/-- `select(context, result)` of a `_prepare_tag` selector over an input generator. -/
def wildRun (w : WildSel) (g : XGen) : XGen :=
  thenErr (eachGen (keepIf fun e => wildTest w e.tag) g.1) g.2

/-! ## `get_parent_map` and `_SelectorContext` (ElementPath.py:98-105, 357-360) -/

/-- A dict keyed by element identity, as its items in insertion order. -/
abbrev PMap := List (Nat × XE)

/-- `d[k] = v`: an existing key keeps its place. -/
def pmSet (m : PMap) (k : Nat) (v : XE) : PMap :=
  if m.any (·.1 == k) then m.map (fun kv => if kv.1 == k then (kv.1, v) else kv) else m ++ [(k, v)]

/-- `d.get(k)`. -/
def pmGet (m : PMap) (k : Nat) : Option XE := (m.find? (·.1 == k)).map (·.2)

/-- A `_SelectorContext`: `root`, and `parent_map` (`None` from the class attribute, :358). -/
structure XCtx where
  root : XE
  parentMap : Option PMap

/-- `_SelectorContext(root)`, ElementPath.py:359-360. -/
def selectorContext (root : XE) : XCtx := { root := root, parentMap := none }

/-- The loops of :102-104. -/
def buildParentMap (root : XE) : PMap :=
  root.iter.foldl (fun m p => p.kids.foldl (fun m e => pmSet m e.id p) m) []

/-- `get_parent_map(context)`, ElementPath.py:98-105: the map and the context afterwards. -/
def getParentMap (ctx : XCtx) : PMap × XCtx :=
  match ctx.parentMap with
  | some m => (m, ctx)
  | none => let m := buildParentMap ctx.root; (m, { ctx with parentMap := some m })

/-! ## Selector generators -/

/-- The element methods a predicate calls back: `elem.find(tag)`, `parent.findall(elem.tag)`,
`elem.iterfind(tag)` (its call, then the generator), `"".join(elem.itertext())`. -/
structure XNested where
  find : XE → S → Py (Option XE)
  findall : XE → XTag → Py (List XE)
  iterfind : XE → S → Py XGen
  itertext : XE → S

/-- `prepare_parent`'s loop, :219-224: `seen` are the keys of `result_map`. -/
def parentLoop (pm : PMap) : List Nat → List XE → List XE
  | _, [] => []
  | seen, e :: es => match pmGet pm e.id with
    | none => parentLoop pm seen es
    | some p => if p.id ∈ seen then parentLoop pm seen es else p :: parentLoop pm (seen ++ [p.id]) es

/-- `elems[index]`, `None` on `IndexError`. -/
def pyIdx (l : List XE) (i : Int) : Option XE :=
  if 0 ≤ i then l[i.toNat]? else if 0 ≤ (l.length : Int) + i then l[((l.length : Int) + i).toNat]? else none

/-- The per-run `cache` of the position predicate, keyed by `(parent, elem.tag)`. -/
abbrev ICache := List ((Nat × XTag) × Option XE)

def icGet (c : ICache) (k : Nat × XTag) : Option (Option XE) := (c.find? (·.1 == k)).map (·.2)

/-- The loop of the position predicate's `select`, ElementPath.py:328-342. -/
def indexLoop (N : XNested) (pm : PMap) (index : Int) : ICache → List XE → XGen
  | _, [] => ([], none)
  | c, e :: es =>
    match pmGet pm e.id with
    | none => indexLoop N pm index c es
    | some parent =>
      let key := (parent.id, e.tag)
      let c' : Py ICache := match icGet c key with
        | some _ => .ok c
        | none => match N.findall parent e.tag with
          | .error x => .error x
          | .ok elems => .ok (c ++ [(key, pyIdx elems index)])
      match c' with
      | .error x => ([], some x)
      | .ok c' =>
        let r := indexLoop N pm index c' es
        match icGet c' key with
        | some (some x) => if x.id = e.id then (e :: r.1, r.2) else r
        | _ => r

/-- `for e in elem.iterfind(tag): if "".join(e.itertext()) != value: yield elem; break`
(:290-295): whether `elem` is yielded. -/
def anyTextNe (N : XNested) (value : S) : XGen → Py Bool
  | ([], none) => .ok false
  | ([], some x) => .error x
  | (e :: es, err) => if N.itertext e ≠ value then .ok true else anyTextNe N value (es, err)

/-- The test of each predicate `select` (ElementPath.py:248-305) on one element. -/
def predTest (N : XNested) : Sel → XE → Py Bool
  | .attrHas key, e => .ok (e.get key ≠ none)
  | .attrEq key value false, e => .ok (e.get key = some value)
  | .attrEq key value true, e => .ok (match e.get key with | some a => a ≠ value | none => false)
  | .hasChild tag, e => (N.find e tag).map Option.isSome
  | .textEq tag value false, e =>
    if tag = [] then .ok (N.itertext e = value)
    else (N.findall e (.str tag)).map fun es => es.any (N.itertext · == value)
  | .textEq tag value true, e =>
    if tag = [] then .ok (N.itertext e ≠ value)
    else match N.iterfind e tag with
      | .error x => .error x
      | .ok g => anyTextNe N value g
  | _, _ => .ok false

/-- One compiled step, `select(context, result)`, over the incoming generator; it returns the
context, whose `parent_map` the step may fill. -/
def xrunSel (N : XNested) (ctx : XCtx) (sel : Sel) (g : XGen) : XGen × XCtx :=
  let (es, err) := g
  match sel with
  -- prepare_child, :165-169
  | .child tag => (thenErr (eachGen (fun e => .ok (e.kids.filter (·.tag == .str tag))) es) err, ctx)
  -- prepare_child, :157-161
  | .childW tag => match prepareTag tag with
    | .ok w => (wildRun w (es.flatMap XE.kids, err), ctx)
    | .error x => (([], some x), ctx)
  -- prepare_star, :173-175
  | .star => (thenErr (eachGen (fun e => .ok e.kids) es) err, ctx)
  -- prepare_self, :179-180
  | .self => (g, ctx)
  -- prepare_parent, :215-224
  | .parent => let (pm, ctx) := getParentMap ctx; ((parentLoop pm [] es, err), ctx)
  -- prepare_descendant, :207-211
  | .desc tag => (thenErr (eachGen (fun e => .ok ((iterTag e tag).filter (·.id ≠ e.id))) es) err, ctx)
  -- prepare_descendant, :197-203
  | .descW tag => match prepareTag tag with
    | .ok w => (wildRun w (es.flatMap (fun e => e.iter.filter (·.id ≠ e.id)), err), ctx)
    | .error x => (([], some x), ctx)
  -- prepare_predicate, :325-342
  | .index i => let (pm, ctx) := getParentMap ctx; (thenErr (indexLoop N pm i [] es) err, ctx)
  -- prepare_predicate, :251-305
  | s => (thenErr (eachGen (keepIf (predTest N s)) es) err, ctx)

/-- `for select in selector: result = select(context, result)`, ElementPath.py:404-405. -/
def xrunSels (N : XNested) : XCtx → List Sel → XGen → XGen
  | _, [], g => g
  | ctx, s :: ss, g => let (g', ctx') := xrunSel N ctx s g; xrunSels N ctx' ss g'

/-! ## `iterfind`, `find`, `findall`, `findtext` -/

/-- What an `iterfind` call gives: it raises, returns `None`, or returns the generator. -/
inductive XRes where
  | err (e : PyExc)
  | none
  | gen (g : XGen)

/-- `result = [elem]; context = _SelectorContext(elem)` and the selector loop, :402-406. -/
def runOut (N : XNested) (elem : XE) : Py IterOut → XRes
  | .error e => .err e
  | .ok .none => .none
  | .ok (.gen sels) => .gen (xrunSels N (selectorContext elem) sels ([elem], none))

/-- `findall`, ElementPath.py:417-418: `list(iterfind(...))`. -/
def epFindall : XRes → Py (List XE)
  | .err x => .error x
  | .none => .error (.typeError "'NoneType' object is not iterable")
  | .gen (es, err) => match err with
    | some x => .error x
    | none => .ok es

/-- `find`, ElementPath.py:411-412: `next(iterfind(...), None)`. -/
def epFind : XRes → Py (Option XE)
  | .err x => .error x
  | .none => .error (.typeError "'NoneType' object is not an iterator")
  | .gen (es, err) => match es with
    | e :: _ => .ok (some e)
    | [] => match err with
      | some x => .error x
      | none => .ok none

/-- `findtext`, ElementPath.py:423-430: the first element's text, `""` for `None`, or `default`
on `StopIteration`. -/
def epFindtext (dflt : Option S) : XRes → Py (Option S)
  | .err x => .error x
  | .none => .error (.typeError "'NoneType' object is not an iterator")
  | .gen (es, err) => match es with
    | e :: _ => .ok (some (match e.text with | none => [] | some t => t))
    | [] => match err with
      | some x => .error x
      | none => .ok dflt

/-- The element methods, for elements of kind `K`; `rec e p` is `ElementPath.iterfind(e, p)`.
The C `find`/`findall` skip ElementPath when `checkpath(path)` is false (Modules/_elementtree.c:
1295-1324, 1387-1420); a non-str path always goes to ElementPath, whose `path[-1:]` (:369) raises. -/
def nestedOf (K : EKind) (rec : XE → S → XRes) : XNested where
  find e p :=
    if K = .c ∧ checkpath p = false then .ok (e.kids.find? (·.tag == .str p)) else epFind (rec e p)
  findall e t := match t with
    | .fn _ => .error (.typeError "'function' object is not subscriptable")
    | .str p => if K = .c ∧ checkpath p = false then .ok (e.kids.filter (·.tag == .str p))
      else epFindall (rec e p)
  iterfind e p := match rec e p with
    | .err x => .error x
    | .none => .error (.typeError "'NoneType' object is not iterable")
    | .gen g => .ok g
  itertext e := itertextK K e

/-- `ElementPath.iterfind(elem, path, namespaces)` without the cache, run to the end. -/
def epRun : Nat → EKind → XE → S → List (S × S) → XRes
  | 0, _, _, _, _ => .err .modelFuel
  | f + 1, K, elem, path, ns => runOut (nestedOf K (fun e p => epRun f K e p [])) elem (iterfindPath path ns)

/-! ## The selector cache (ElementPath.py:355, 372-400) -/

/-- Python's str ordering: code points, lexicographically. -/
def lexLe : S → S → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a = b then lexLe as bs else false

/-- `sorted(namespaces.items())` (keys are distinct, so values are never compared). -/
def sortItems (ns : List (S × S)) : List (S × S) := ns.mergeSort (fun a b => lexLe a.1 b.1)

/-- `cache_key`, :372-374: `(path,)`, plus the sorted items when `namespaces` is truthy. -/
abbrev CKey := S × List (S × S)

def cacheKey (path : S) (ns : List (S × S)) : CKey := (path, if ns = [] then [] else sortItems ns)

/-- `_cache`, as its items in insertion order. -/
abbrev XCache := List (CKey × List (Option Sel))

def cacheGet (c : XCache) (k : CKey) : Option (List (Option Sel)) := (c.find? (·.1 == k)).map (·.2)

/-- The compile on a cache miss, after `_cache.clear()`, ElementPath.py:381-399: an exception, the
bare `return` at :387 (`none`), or the selector list (with `None` for an unfinished step). -/
def compileSels (path : S) (ns : List (S × S)) : Py (Option (List (Option Sel))) :=
  if path.head? = some (ch '/') then .error (syntaxError (lit "cannot use absolute path on element"))
  else
    let s := xpathTokenizer path ns
    match s.next with
    | .error e => .error e
    | .ok none => .ok none
    | .ok (some (t, s)) =>
      match compileLoop (s.toks.length + 2) t s [] with
      | .error e => .error e
      | .ok sels => .ok (some sels)

/-- Calling each selector, :404-405: a `None` step raises. -/
def selsOut (sels : List (Option Sel)) : Py IterOut :=
  match allSome sels with
  | some ss => .ok (.gen ss)
  | none => .error (.typeError "'NoneType' object is not callable")

/-- `iterfind`'s compile, ElementPath.py:369-400, with the cache: the outcome and `_cache` after. -/
def iterfindCached (c : XCache) (path : S) (ns : List (S × S)) : Py IterOut × XCache :=
  let path := if path.getLast? = some (ch '/') then path ++ lit "*" else path
  let key := cacheKey path ns
  match cacheGet c key with
  | some sels => (selsOut sels, c)
  | none =>
    let c := if c.length > 100 then [] else c
    match compileSels path ns with
    | .error e => (.error e, c)
    | .ok none => (.ok .none, c)
    | .ok (some sels) => (selsOut sels, c ++ [(key, sels)])

/-- `ElementPath.iterfind(elem, path, namespaces)` on a graph of kind `K`: the generator, consumed,
and `_cache` after the call. -/
def xIterfind (fuel : Nat) (K : EKind) (c : XCache) (elem : XE) (path : S) (ns : List (S × S)) :
    XRes × XCache :=
  let (o, c') := iterfindCached c path ns
  (runOut (nestedOf K (fun e p => epRun fuel K e p [])) elem o, c')

def xFindall (fuel : Nat) (K : EKind) (c : XCache) (elem : XE) (path : S) (ns : List (S × S)) :
    Py (List XE) × XCache :=
  let (r, c') := xIterfind fuel K c elem path ns; (epFindall r, c')

def xFind (fuel : Nat) (K : EKind) (c : XCache) (elem : XE) (path : S) (ns : List (S × S)) :
    Py (Option XE) × XCache :=
  let (r, c') := xIterfind fuel K c elem path ns; (epFind r, c')

def xFindtext (fuel : Nat) (K : EKind) (c : XCache) (elem : XE) (path : S) (dflt : Option S)
    (ns : List (S × S)) : Py (Option S) × XCache :=
  let (r, c') := xIterfind fuel K c elem path ns; (epFindtext dflt r, c')

end PyLean.TextLibs.Etree
