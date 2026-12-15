import PyLean.TextLibs.EtreeXPath

/-!
ElementPath's selector cache as global state (Lib/xml/etree/ElementPath.py:355, 367-430,
CPython 3.15.2), threaded through the nested ElementPath calls that predicates make, with the
generators run lazily: a consumer pulls elements until it stops.

Nested calls. A predicate calls back into its element: `elem.find(tag)` (:273),
`elem.findall(tag)` (:288), `elem.iterfind(tag)` (:294) and `parent.findall(elem.tag)` (:336).
On the pure-Python twin these are `ElementPath.find/findall/iterfind(self, path, None)`
(ElementTree.py:286, 313, 325); on the C accelerator `find` and `findall` go to the same
`xml.etree.ElementPath` module (`st->elementpath_obj`, Modules/_elementtree.c:4486) only when
`checkpath(path)` holds (:1301, :1393) and otherwise scan the children without touching `_cache`,
while `iterfind` always goes to ElementPath (:1440-1441). Both twins are modelled (`EKind`), and
each nested call that reaches ElementPath looks up, clears and fills the one module-level `_cache`
exactly as a top-level call does (`iterfindCached`).

Laziness. `iterfind` compiles eagerly (it is a plain function) and returns a chain of
generators. A chain runs when pulled: each step takes one input element, makes its nested calls
(all of them before it yields: `find`, `findall` and the position predicate's `findall` complete
first, and the `for e in elem.iterfind(tag): ... break` loop pulls its nested generator only up to
the element that makes it yield), then yields its outputs one by one to the next step. `pushL`
runs the chain depth first in exactly this order and stops as soon as the consumer does:
`find`/`findtext`/`next()` stop after the first element, `list()` never stops, and the
`iterfind` loop of `[tag!='v']` stops at the first element whose text differs. Elements a
consumer never pulls cause no nested calls.

`get_parent_map(context)` (:98-105) builds the map from `context.root` at the step's first pull
and has no cache effect, so a step reads `buildParentMap root` directly (same value: the tree is
not mutated during a run). Recursion of nested calls is bounded by fuel (`modelFuel`).
-/

namespace PyLean.TextLibs.Etree

open PyLean

/-! ## Consumers and step state -/

/-- How a run ends for its consumer: the generator ran out (`StopIteration`), the consumer
stopped pulling, or the generator raised. -/
inductive Halt where
  | more
  | stop
  | raise (x : PyExc)
  deriving DecidableEq, Repr

/-- A step's own state across its inputs: `result_map`'s keys for `..` (:217), the position
predicate's per-run `cache` (:327). -/
inductive SSt where
  | none
  | seen (ids : List Nat)
  | idx (c : ICache)

def initSt : Sel → SSt
  | .parent => .seen []
  | .index _ => .idx []
  | _ => .none

/-- The element methods a predicate calls, with `_cache` threaded: `elem.find(tag)`,
`parent.findall(elem.tag)`, the loop `for e in elem.iterfind(tag): if "".join(e.itertext()) !=
value: ... break` (whether it breaks), and `"".join(elem.itertext())`. -/
structure XNestedS where
  find : XE → S → XCache → Py (Option XE) × XCache
  findall : XE → XTag → XCache → Py (List XE) × XCache
  anyNe : XE → S → S → XCache → Py Bool × XCache
  itertext : XE → S

/-- One input element through one step: what it yields, the exception it raises after them, the
step's state and `_cache` afterwards. -/
structure BOut where
  ys : List XE
  err : Option PyExc
  st : SSt
  c : XCache

/-- The predicate test of `[@k]`, `[@k='v']`, `[@k!='v']`, `[tag]`, `[tag='v']`, `[tag!='v']`,
`[.='v']`, `[.!='v']` on one element (ElementPath.py:248-305), with its nested calls. -/
def testM (N : XNestedS) (s : Sel) (e : XE) (c : XCache) : Py Bool × XCache :=
  match s with
  | .attrHas key => (.ok (e.get key ≠ none), c)
  | .attrEq key value false => (.ok (e.get key = some value), c)
  | .attrEq key value true => (.ok (match e.get key with | some a => a ≠ value | none => false), c)
  | .hasChild tag => let r := N.find e tag c; (r.1.map Option.isSome, r.2)
  | .textEq tag value false =>
    if tag = [] then (.ok (N.itertext e = value), c)
    else let r := N.findall e (.str tag) c; (r.1.map fun es => es.any (N.itertext · == value), r.2)
  | .textEq tag value true =>
    if tag = [] then (.ok (N.itertext e ≠ value), c)
    else N.anyNe e tag value c
  | _ => (.ok false, c)

/-- `if cache[key] is elem: yield elem` (:341-342). -/
def hitOf (v : Option XE) (e : XE) : List XE :=
  match v with
  | some x => if x.id = e.id then [e] else []
  | none => []

/-- One step's `select` on one input element. -/
def bodyM (N : XNestedS) (root : XE) (s : Sel) (st : SSt) (e : XE) (c : XCache) : BOut :=
  match s with
  -- prepare_child, :165-169
  | .child tag => ⟨e.kids.filter (·.tag == .str tag), none, st, c⟩
  -- prepare_child with _prepare_tag, :157-161
  | .childW tag => match prepareTag tag with
    | .ok w => let r := eachGen (keepIf fun x => wildTest w x.tag) e.kids; ⟨r.1, r.2, st, c⟩
    | .error x => ⟨[], some x, st, c⟩
  -- prepare_star, :173-175
  | .star => ⟨e.kids, none, st, c⟩
  -- prepare_self, :179-180
  | .self => ⟨[e], none, st, c⟩
  -- prepare_parent, :215-224
  | .parent => match st with
    | .seen seen => match pmGet (buildParentMap root) e.id with
      | none => ⟨[], none, st, c⟩
      | some p => if p.id ∈ seen then ⟨[], none, st, c⟩ else ⟨[p], none, .seen (seen ++ [p.id]), c⟩
    | _ => ⟨[], none, st, c⟩
  -- prepare_descendant, :207-211
  | .desc tag => ⟨(iterTag e tag).filter (·.id ≠ e.id), none, st, c⟩
  -- prepare_descendant with _prepare_tag, :197-203
  | .descW tag => match prepareTag tag with
    | .ok w => let r := eachGen (keepIf fun x => wildTest w x.tag) (e.iter.filter (·.id ≠ e.id)); ⟨r.1, r.2, st, c⟩
    | .error x => ⟨[], some x, st, c⟩
  -- prepare_predicate's position select, :325-342
  | .index i => match st with
    | .idx ic => match pmGet (buildParentMap root) e.id with
      | none => ⟨[], none, st, c⟩
      | some parent =>
        match icGet ic (parent.id, e.tag) with
        | some v => ⟨hitOf v e, none, st, c⟩
        | none =>
          let r := N.findall parent e.tag c
          match r.1 with
          | .error x => ⟨[], some x, st, r.2⟩
          | .ok elems => ⟨hitOf (pyIdx elems i) e, none, .idx (ic ++ [((parent.id, e.tag), pyIdx elems i)]), r.2⟩
    | _ => ⟨[], none, st, c⟩
  -- prepare_predicate's other selects, :251-305
  | s => let r := testM N s e c
    match r.1 with
    | .error x => ⟨[], some x, st, r.2⟩
    | .ok b => ⟨if b then [e] else [], none, st, r.2⟩

/-! ## Running a chain -/

/-- A run of (part of) a chain: what reached the consumer, how it ended, the steps' states, and
`_cache` afterwards. -/
structure POut where
  outs : List XE
  halt : Halt
  sts : List SSt
  c : XCache

/-- The consumer takes elements until `stop` holds for one. -/
def deliver (stop : XE → Bool) : List XE → List XE × Halt
  | [] => ([], .more)
  | e :: es => if stop e then ([e], .stop) else let r := deliver stop es; (e :: r.1, r.2)

/-- `for elem in result:` of one step `B`, each yield pushed through the rest of the chain
`rec` before the next input element is taken. -/
def pushLoop (B : SSt → XE → XCache → BOut) (rec : List SSt → List XE → XCache → POut) :
    SSt → List SSt → List XE → XCache → POut
  | st, sts, [], c => ⟨[], .more, st :: sts, c⟩
  | st, sts, e :: es, c =>
    let b := B st e c
    let r := rec sts b.ys b.c
    match r.halt with
    | .more => match b.err with
      | some x => ⟨r.outs, .raise x, b.st :: r.sts, r.c⟩
      | none => let r2 := pushLoop B rec b.st r.sts es r.c; ⟨r.outs ++ r2.outs, r2.halt, r2.sts, r2.c⟩
    | h => ⟨r.outs, h, b.st :: r.sts, r.c⟩

/-- The chain `sels` (with states `sts`) over the input elements `es`. -/
def pushL (N : XNestedS) (root : XE) (stop : XE → Bool) : List Sel → List SSt → List XE → XCache → POut
  | [], sts, es, c => let d := deliver stop es; ⟨d.1, d.2, sts, c⟩
  | s :: ss, sts, es, c => pushLoop (bodyM N root s) (pushL N root stop ss) (sts.headD .none) sts.tail es c

/-! ## `iterfind`, `find`, `findall`, `findtext` with the cache -/

/-- An ElementPath call under a consumer: `iterfind` raised, returned `None`, or returned a
generator that was run until the consumer stopped. -/
inductive CallR where
  | err (x : PyExc)
  | none
  | ran (outs : List XE) (h : Halt)

/-- `next(iterfind(...), None)`. -/
def findOf : CallR → Py (Option XE)
  | .err x => .error x
  | .none => .error (.typeError "'NoneType' object is not an iterator")
  | .ran outs h => match outs with
    | e :: _ => .ok (some e)
    | [] => match h with
      | .raise x => .error x
      | _ => .ok none

/-- `list(iterfind(...))`. -/
def findallOf : CallR → Py (List XE)
  | .err x => .error x
  | .none => .error (.typeError "'NoneType' object is not iterable")
  | .ran outs h => match h with
    | .raise x => .error x
    | _ => .ok outs

/-- The `for ... break` loop over `iterfind(...)`: whether it broke. -/
def anyOf : CallR → Py Bool
  | .err x => .error x
  | .none => .error (.typeError "'NoneType' object is not iterable")
  | .ran _ h => match h with
    | .stop => .ok true
    | .raise x => .error x
    | .more => .ok false

/-- `findtext`'s body, ElementPath.py:424-430. -/
def textOf (dflt : Option S) : CallR → Py (Option S)
  | .err x => .error x
  | .none => .error (.typeError "'NoneType' object is not an iterator")
  | .ran outs h => match outs with
    | e :: _ => .ok (some (match e.text with | none => [] | some t => t))
    | [] => match h with
      | .raise x => .error x
      | _ => .ok dflt

/-- The element methods of kind `K`; `call e p stop c` is `ElementPath.iterfind(e, p)` run
under the consumer `stop` from cache `c`. -/
def nestedS (K : EKind) (call : XE → S → (XE → Bool) → XCache → CallR × XCache) : XNestedS where
  find e p c :=
    if K = .c ∧ checkpath p = false then (.ok (e.kids.find? (·.tag == .str p)), c)
    else let r := call e p (fun _ => true) c; (findOf r.1, r.2)
  findall e t c := match t with
    | .fn _ => (.error (.typeError "'function' object is not subscriptable"), c)
    | .str p => if K = .c ∧ checkpath p = false then (.ok (e.kids.filter (·.tag == .str p)), c)
      else let r := call e p (fun _ => false) c; (findallOf r.1, r.2)
  anyNe e p v c := let r := call e p (fun x => decide (itertextK K x ≠ v)) c; (anyOf r.1, r.2)
  itertext e := itertextK K e

/-- `ElementPath.iterfind(elem, path, namespaces)` from `_cache = c`, its generator run under
`stop`: the compile with the cache (`iterfindCached`), then the chain over `[elem]` with context
root `elem`, nested calls threading the cache. -/
def xsCall : Nat → EKind → XE → S → List (S × S) → (XE → Bool) → XCache → CallR × XCache
  | 0, _, _, _, _, _, c => (.err .modelFuel, c)
  | f + 1, K, elem, path, ns, stop, c =>
    let o := iterfindCached c path ns
    match o.1 with
    | .error e => (.err e, o.2)
    | .ok .none => (.none, o.2)
    | .ok (.gen sels) =>
      let r := pushL (nestedS K (fun e p st c => xsCall f K e p [] st c)) elem stop sels (sels.map initSt) [elem] o.2
      (.ran r.outs r.halt, r.c)

/-- The generator `iterfind` returns for the selectors `sels`, run under `stop` from cache `c`. -/
def xsGen (f : Nat) (K : EKind) (elem : XE) (sels : List Sel) (stop : XE → Bool) (c : XCache) : POut :=
  pushL (nestedS K (fun e p st c => xsCall f K e p [] st c)) elem stop sels (sels.map initSt) [elem] c

/-- `find(elem, path, namespaces)` from `_cache = c`: the result and `_cache` after. -/
def xsFind (f : Nat) (K : EKind) (c : XCache) (elem : XE) (path : S) (ns : List (S × S)) :
    Py (Option XE) × XCache :=
  let r := xsCall f K elem path ns (fun _ => true) c; (findOf r.1, r.2)

def xsFindall (f : Nat) (K : EKind) (c : XCache) (elem : XE) (path : S) (ns : List (S × S)) :
    Py (List XE) × XCache :=
  let r := xsCall f K elem path ns (fun _ => false) c; (findallOf r.1, r.2)

def xsFindtext (f : Nat) (K : EKind) (c : XCache) (elem : XE) (path : S) (dflt : Option S)
    (ns : List (S × S)) : Py (Option S) × XCache :=
  let r := xsCall f K elem path ns (fun _ => true) c; (textOf dflt r.1, r.2)

end PyLean.TextLibs.Etree
