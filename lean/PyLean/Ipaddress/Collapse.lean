import PyLean.Ipaddress.SummarizeGen
import PyLean.Ipaddress.Hash
import PyLean.ListSort.Fallible

/-!
`collapse_addresses` (Lib/ipaddress.py:301-352) with its helpers `_find_address_range` (:161-178)
and `_collapse_addresses_internal` (:252-298), CPython 3.15.2.

`_find_address_range` and `_collapse_addresses_internal` are generators: their bodies run at the
first `next()`, and draining them gives a `Run`. `collapse_addresses` is a plain function: its loop
over the argument, the `set`, the sort and the summaries run at the call, and it returns the
generator `_collapse_addresses_internal(addrs + nets)`, so the call gives `Py (Run Net)`: the call's
own exception, or the generator's run.

Abstractions, stated where they are used:
* An iterable argument yields its items and then ends or raises (`Iterable`); a Python iterator that
  raises `StopIteration` has ended, so `err` is never `StopIteration`.
* `sorted(ips)` (:345) is a stable insertion sort with the Python `<` (`sortPy`). For a list whose
  `<` is a strict total order on its distinct elements, every correct sort gives the same list,
  CPython's `list.sort` included. The model claims nothing about CPython's order on lists that
  break this (scoped IPv6 objects whose order is not even a strict weak order, gh-151769); on
  those it compares in another order than `list.sort`, and the theorems assume them away. The
  order of `ips` before this sort is the `set`'s (below), not CPython's, so which comparison comes
  first is not modelled here; on one version none of them raises.
* `sorted(subnets.values())` (:291) is `ListSort.listSortImplF`, the model of CPython's `list.sort`
  (`list_sort_impl`, Objects/listobject.c:2965-3227) for a comparison that can raise, at every
  length (count_run, binarysort, the merge policy, merge_lo/merge_hi with galloping): its order of
  comparisons decides which pair of networks of two versions raises first, and so the
  `TypeError`'s text.
* `set(ips)` keeps the first of each class of equal elements (`dedupPy`). `__hash__` agrees with
  `==` on these objects (`HashSpec`), so the hash table finds an equal element exactly when one is
  present. Its iteration order is the hash table's, which depends on the hash values (and for
  `IPv4Address`, whose hash is that of a str, on `PYTHONHASHSEED`); the model keeps insertion
  order, and the sort after it makes the order irrelevant under the condition above.
* A `dict` is its list of entries in insertion order (`List (Net × Net)`); a key is found when one
  compares `==` to it (`netEq`, which agrees with `_BaseNetwork.__hash__`, `HashSpec`).
-/

namespace PyLean.Ipaddress

open PyLean

/-- An argument where an iterable is expected: an iterable that yields `items` and then ends
(`err = none`) or raises `err`, or an object of type `ty` that is not iterable. -/
inductive Iterable where
  | iter (items : List Operand) (err : Option PyExc)
  | notIterable (ty : String)

/-- `iter(x)` of a non-iterable object of type `ty` (Objects/abstract.c `PyObject_GetIter`). -/
def notIterableErr (ty : String) : PyExc := .typeError s!"'{ty}' object is not iterable"

/-- `AttributeError` for a missing attribute `name` on `o` (Objects/object.c
`PyObject_GenericGetAttr`): `'<type name>' object has no attribute '<name>'`. -/
def attrErr (o : Operand) (name : String) : PyExc :=
  .named "AttributeError" s!"'{tpNameOf o}' object has no attribute '{name}'"

/-! ## `_find_address_range` -/

/-- `x._ip`: an address or an interface has it, a network or another object raises. -/
def getIp : Operand → Py Nat
  | .addr _ ip _ | .iface _ ip _ _ => .ok ip
  | o => .error (attrErr o "_ip")

/-- The `for` loop of `_find_address_range`, ipaddress.py:173-177, from `first` and `last` over the
items left (`rest`) and how the iterator ends (`err`): `ip._ip != last._ip + 1` reads `ip._ip`
first, then `last._ip` (:174); a gap yields `(first, last)` (:175) and restarts at `ip` (:176);
`last = ip` (:177). At the end of the items the final `(first, last)` is yielded (:178); an
iterator that raises ends the run there, without it. -/
def findLoop (first last : Operand) : List Operand → Option PyExc → Run (Operand × Operand)
  | [], none => ([(first, last)], none)
  | [], some e => ([], some e)
  | ip :: rest, err =>
    match getIp ip with
    | .error e => ([], some e)
    | .ok a =>
      match getIp last with
      | .error e => ([], some e)
      | .ok b =>
        if a ≠ b + 1 then
          let r := findLoop ip ip rest err
          ((first, last) :: r.1, r.2)
        else findLoop first ip rest err

/-- Draining `_find_address_range(addresses)`, ipaddress.py:161-178: `iter(addresses)` (:171) and
`first = last = next(it)` (:172) run at the first `next()`; an empty iterable makes that `next`
raise `StopIteration` inside the generator, which PEP 479 turns into
`RuntimeError('generator raised StopIteration')` (Objects/genobject.c). -/
def findAddressRange : Iterable → Run (Operand × Operand)
  | .notIterable ty => ([], some (notIterableErr ty))
  | .iter [] none => ([], some (.named "RuntimeError" "generator raised StopIteration"))
  | .iter [] (some e) => ([], some e)
  | .iter (x :: xs) err => findLoop x x xs err

/-! ## Comparisons -/

/-- `type(a).__lt__(a, b)` for an operand `a`: the address method (`addrLtOp`), the interface
method (`ifaceLtFull`), the network method (`netLtOp`); `none` is `NotImplemented`. -/
def methLt (a b : Operand) : Py (Option Bool) :=
  match a with
  | .addr bits ip _ => addrLtOp bits ip b
  | .iface bits ip sc p => ifaceLtFull bits ip sc p b
  | .net n => netLtOp n b
  | .other _ => .ok none

/-- `type(s).__gt__(s, o)` for an address, interface or network `s`: `total_ordering`'s
`_gt_from_lt` (Lib/functools.py:89-94, the classes are decorated at :555 and :663):
`op_result = type(s).__lt__(s, o)`, `NotImplemented` passed on, else
`not op_result and s != o`, where `!=` is `object.__ne__`, the inverse of `==` (`pyEq`). -/
def gtFromLt (s o : Operand) : Py (Option Bool) := do
  match s with
  | .other _ => return none
  | _ =>
    match ← methLt s o with
    | none => return none
    | some r =>
      if r then return some false
      else return some (!(← pyEq s o))

/-- `a < b` as an operator (Objects/object.c `do_richcompare`): when `type(b)` is a proper subclass
of `type(a)` (an interface against an address of its version, `properSub`) the reflected
`b.__gt__(a)` comes first; then `a.__lt__(b)`; then the reflected one; two `NotImplemented` raise
`TypeError`. -/
def pyLt (a b : Operand) : Py Bool := do
  let notSupported : PyExc :=
    .typeError s!"'<' not supported between instances of '{tpNameOf a}' and '{tpNameOf b}'"
  if properSub b a then
    match ← gtFromLt b a with
    | some r => return r
    | none =>
      match ← methLt a b with
      | some r => return r
      | none => throw notSupported
  else
    match ← methLt a b with
    | some r => return r
    | none =>
      match ← gtFromLt b a with
      | some r => return r
      | none => throw notSupported

/-- `a < b` for two networks, `_BaseNetwork.__lt__`, ipaddress.py:708-718: `other` is a
`_BaseNetwork` (:709-710 pass); another version raises
`TypeError('%s and %s are not of the same version' % (self, other))` (:711-713, `str()` of both,
`versionMismatch`); else the network addresses, then the netmasks (`netLt`, :714-718). -/
def netLtPy (a b : Net) : Py Bool :=
  if versionOf a.bits ≠ versionOf b.bits then
    match versionMismatch (.net a) (.net b) with
    | .ok e | .error e => .error e
  else .ok (netLt a b)

/-- Insert `x` into the sorted list: before the first element it is `<`, else at the end. -/
def insertPy {α : Type} (lt : α → α → Py Bool) (x : α) : List α → Py (List α)
  | [] => .ok [x]
  | y :: ys => do
    if ← lt x y then return x :: y :: ys
    else return y :: (← insertPy lt x ys)

/-- `sorted(l)` (see the module note): insertion of each element in turn. -/
def sortPy {α : Type} (lt : α → α → Py Bool) (l : List α) : Py (List α) :=
  l.foldlM (fun acc x => insertPy lt x acc) []

/-- `set(l)` in insertion order (see the module note): an element is dropped when one kept before
it compares equal (`set_add_entry` compares the stored key with the new one, `stored == new`). -/
def dedupPy : List Operand → List Operand → Py (List Operand)
  | kept, [] => .ok kept
  | kept, x :: xs => do
    let dup ← kept.anyM (fun y => pyEq y x)
    if dup then dedupPy kept xs else dedupPy (kept ++ [x]) xs

/-! ## `_collapse_addresses_internal` -/

/-- `subnets.get(k)`: the value of the first entry whose key compares equal. -/
def dictGet (d : List (Net × Net)) (k : Net) : Option Net :=
  (d.find? fun e => netEq e.1 k).map (·.2)

/-- `del subnets[k]`: drop the entry whose key compares equal. -/
def dictDel (d : List (Net × Net)) (k : Net) : List (Net × Net) :=
  d.eraseP fun e => netEq e.1 k

/-- The `while to_merge:` loop of `_collapse_addresses_internal`, ipaddress.py:279-288. The stack
`to_merge` is held top first (its last element first), so `pop()` (:280) takes the head and
`append` (:288) puts on the head. `net.supernet()` (:281); `subnets.get(supernet)` (:282); no entry
stores `net` under the supernet (:283-284); an entry that is not `== net` (:285, `!=` is
`object.__ne__`, the inverse of `_BaseNetwork.__eq__`) is deleted and the supernet pushed
(:287-288); an equal one drops `net`. A non-network has no `supernet` (`AttributeError`). -/
def mergeLoop : Nat → List Operand → List (Net × Net) → Py (List (Net × Net))
  | 0, _, _ => .error .modelFuel
  | _ + 1, [], d => .ok d
  | fuel + 1, net :: rest, d =>
    match net with
    | .net n => do
      let s ← supernet n 1 none
      match dictGet d s with
      | none => mergeLoop fuel rest (d ++ [(s, n)])
      | some existing =>
        if !netEq existing n then mergeLoop fuel (.net s :: rest) (dictDel d s)
        else mergeLoop fuel rest d
    | o => .error (attrErr o "supernet")

/-- The `for` loop of `_collapse_addresses_internal`, ipaddress.py:291-298, over the sorted values:
a network is skipped when the last yielded one's broadcast address is `>=` its own (:296,
`total_ordering`'s `not <`, on the `_ip`s of the int-built broadcast addresses), else yielded
(:297) and remembered (:298). -/
def skipLoop (last : Option Net) : List Net → List Net
  | [] => []
  | n :: ns =>
    match last with
    | some l => if addrGe l.broadcast n.broadcast then skipLoop last ns else n :: skipLoop (some n) ns
    | none => n :: skipLoop (some n) ns

/-- Draining `_collapse_addresses_internal(addresses)`, ipaddress.py:252-298. At the first `next()`:
`list(addresses)` (:277, which raises what the iterable raises), the merge loop (:279-288, fuel
`2 * len + 1`: each pass lowers `2 * len(to_merge) + len(subnets)`), `sorted(subnets.values())`
(:291, `ListSort.listSortImplF` with `<` as `netLtPy`, which raises `TypeError` for networks of two
versions; `sorted`, Python/bltinmodule.c:2745-2775, copies the values into a new list and calls its
`sort()`, so the sort's exception is the generator's); then the yields (:291-298), which cannot raise. -/
def collapseInternal : Iterable → Run Net
  | .notIterable ty => ([], some (notIterableErr ty))
  | .iter _ (some e) => ([], some e)
  | .iter items none =>
    match mergeLoop (2 * items.length + 1) items.reverse [] with
    | .error e => ([], some e)
    | .ok d =>
      match ListSort.listSortImplF netLtPy (d.map (·.2)) false with
      | (_, some e) => ([], some e)
      | (vs, none) => (skipLoop none vs, none)

/-! ## `collapse_addresses` -/

/-- One pass of the `for` loop of `collapse_addresses`, ipaddress.py:324-342, on `(ips, nets)`:
an address or an interface (`isinstance(ip, _BaseAddress)`, :325) is checked against `ips[-1]`'s
version (:326-328) and appended (:329); otherwise `ip._prefixlen == ip.max_prefixlen` (:330, an
`AttributeError` for an object without `_prefixlen`) sends a network of one address the same way
(:331-333), appending `ip.ip`, which a network lacks, so `ip.network_address` (:334-337, with the
network's scope id); any other network is checked against `nets[-1]` (:339-341) and appended
(:342). The `TypeError` names `str(ip)` and `str` of the last element of its list. -/
def splitStep (acc : List Operand × List Net) (x : Operand) : Py (List Operand × List Net) :=
  let (ips, nets) := acc
  let checkIps : Py Unit :=
    match ips.getLast? with
    | some l =>
      if versionOf l.bits ≠ versionOf x.bits then
        match versionMismatch x l with
        | .ok e | .error e => .error e
      else .ok ()
    | none => .ok ()
  match x with
  | .addr _ _ _ | .iface _ _ _ _ => do
    checkIps
    return (ips ++ [x], nets)
  | .net n =>
    if n.prefixlen = n.bits then do
      checkIps
      return (ips ++ [.addr n.bits n.addr n.scope], nets)
    else
      match nets.getLast? with
      | some l =>
        if versionOf l.bits ≠ versionOf n.bits then
          match versionMismatch x (.net l) with
          | .ok e | .error e => .error e
        else .ok (ips, nets ++ [n])
      | none => .ok (ips, nets ++ [n])
  | .other _ => .error (attrErr x "_prefixlen")

/-- `for first, last in _find_address_range(ips): addrs.extend(summarize_address_range(first,
last))`, ipaddress.py:349-350: each yielded pair is summarized (and the summary drained by
`extend`) before the next pair is asked for, so an exception of a summary comes before one the range
generator would raise later. -/
def extendRanges : List (Operand × Operand) → Option PyExc → Py (List Net)
  | [], none => .ok []
  | [], some e => .error e
  | (f, l) :: ps, err =>
    match summarizeGen f l with
    | (ns, none) => do return ns ++ (← extendRanges ps err)
    | (_, some e) => .error e

/-- `collapse_addresses(addresses)`, ipaddress.py:301-352: the call runs the loop over `addresses`
(:324-342; an exception of the iterable comes after its items), `ips = sorted(set(ips))` (:345),
the summaries (:348-350, only when `ips` is not empty), and returns the generator
`_collapse_addresses_internal(addrs + nets)` (:352), whose run is the second component. -/
def collapseAddresses : Iterable → Py (Run Net)
  | .notIterable ty => .error (notIterableErr ty)
  | .iter items err => do
    let (ips, nets) ← items.foldlM splitStep ([], [])
    if let some e := err then throw e
    let s ← dedupPy [] ips
    let ips ← sortPy pyLt s
    let addrs ←
      if ips.isEmpty then pure []
      else
        let r := findAddressRange (.iter ips none)
        extendRanges r.1 r.2
    return collapseInternal (.iter ((addrs ++ nets).map .net) none)

end PyLean.Ipaddress
