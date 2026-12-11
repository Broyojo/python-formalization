import PyLean.Ipaddress.CollapseCover
import PyLean.Ipaddress.CollapseSortF

/-!
`collapse_addresses` (Lib/ipaddress.py:301-352) and `_collapse_addresses_internal` (:252-298) on
every input: objects of two versions, objects that are not IP objects, and an iterable that raises.

* The split loop (:324-342) raises at the first item that fails its checks, in iteration order:
  `AttributeError` for an object without `_prefixlen` (:330), the `TypeError` of :326-328 or
  :331-333 naming the item and the last element of `ips`, the one of :339-341 naming the item and
  the last element of `nets` (`CollapseSplitErrors`).
* `sorted(subnets.values())` (:291) is CPython's `list.sort` at every length
  (`ListSort.listSortImplF`). On valid networks of two versions, scope ids allowed, it raises, and
  its exception is exactly the one that sort raises on the dict values in dict order: the first
  comparison its algorithm (count_run, binarysort, the merges with galloping) makes between two
  networks of different versions, `TypeError('<a> and <b> are not of the same version')` with `a`
  the left operand of that `<` (`CollapseInternalExact`); no order is assumed, so scoped IPv6
  networks, on which `__lt__` is not a strict weak order, are included. `collapse_addresses` on
  addresses of one version and networks (scope ids allowed) of the other returns the generator
  `_collapse_addresses_internal(addrs + nets)` with `addrs` its summaries (:343-350), and the
  generator raises that exception; scoped addresses are included, and with scoped interfaces the
  call raises `ValueError` or the same holds for some cover `addrs` (`CollapseMixedExact`), for
  every order `set(ips)` may iterate in.
* With scope ids allowed, networks of two versions still make the generator raise the `TypeError` of
  two of them of different versions (`CollapseInternalMixed`), and when `collapse_addresses` passes
  a block of one version after a block of the other, the left operand has the first block's version
  (`CollapseInternalBlocks`, `CollapseMixedDeferred`): `SortCross.sortF_cross` follows `list.sort`
  for any comparison that answers within a version and raises across, order or not.
-/

namespace PyLean.Ipaddress

open PyLean SubnetsAux

/-! ## Statements -/

/-- `TypeError("%s and %s are not of the same version" % (a, b))` with the text `str()` gives for
well-formed objects (`versionMismatch_text`). -/
def vmsg (a b : Operand) : PyExc :=
  .typeError (String.ofList (opText a) ++ " and " ++ String.ofList (opText b) ++
    " are not of the same version")

/-- `v` contains `m`: one width, and every integer of `m` is in `v`. -/
def NetSub (v m : Net) : Prop := v.bits = m.bits ∧ ∀ z, m.covers z → v.covers z

/-- What the split loop appends to `ips` for an item (:325-337): an address or an interface itself
(:329), a network of one address its network address with the network's scope id (:334-337). -/
def ipView : Operand → Option Operand
  | .addr b ip s => some (.addr b ip s)
  | .iface b ip s p => some (.iface b ip s p)
  | .net n => if n.prefixlen = n.bits then some (.addr n.bits n.addr n.scope) else none
  | .other _ => none

/-- What the split loop appends to `nets` (:338-342): a network of more than one address. -/
def netView : Operand → Option Net
  | .net n => if n.prefixlen = n.bits then none else some n
  | _ => none

/-- Items that pass the split loop's checks: each has `_prefixlen` or is an address, the ones that
go to `ips` share a version, and so do the ones that go to `nets`. -/
def SplitOk (items : List Operand) : Prop :=
  (∀ o ∈ items, o.isOther = false) ∧
  (∀ u ∈ items.filterMap ipView, ∀ v ∈ items.filterMap ipView, versionOf u.bits = versionOf v.bits) ∧
  (∀ m ∈ items.filterMap netView, ∀ n ∈ items.filterMap netView, versionOf m.bits = versionOf n.bits)

/-- The split loop of `collapse_addresses` (:324-342) stops at the first item that fails its checks
(`pre` passes them; whatever follows `x`, and however the iterable ends, does not matter), for
items as the constructors build them (smoke-tested on 3.15.2 by the difftest's mixed and non-IP
cases):
* an object without `_prefixlen` (not an address, so :330 reads it):
  `AttributeError("'T' object has no attribute '_prefixlen'")` (`attrErr`);
* an address, an interface or a network of one address (`ipView`) when an earlier one went to
  `ips` with another version: `TypeError` naming `str()` of the item and of `ips[-1]` (:326-328,
  :331-333), where `ips[-1]` of a network of one address is its network address;
* a network of more addresses (`netView`) when an earlier one went to `nets` with another version:
  `TypeError` naming the item and `nets[-1]` (:339-341). -/
def CollapseSplitErrors : Prop :=
  ∀ (ord : List Operand → List Operand) (pre post : List Operand) (x : Operand) (err : Option PyExc),
    (∀ o ∈ pre, OpWf o) → OpWf x → SplitOk pre →
    (x.isOther = true → collapseAddresses ord (.iter (pre ++ x :: post) err) =
      .error (attrErr x "_prefixlen")) ∧
    (∀ u, ipView x = some u → (∃ v ∈ pre.filterMap ipView, versionOf v.bits ≠ versionOf u.bits) →
      collapseAddresses ord (.iter (pre ++ x :: post) err) =
        .error (vmsg x ((pre.filterMap ipView).getLastD x))) ∧
    (∀ n, netView x = some n → (∃ m ∈ pre.filterMap netView, versionOf m.bits ≠ versionOf n.bits) →
      collapseAddresses ord (.iter (pre ++ x :: post) err) =
        .error (vmsg x (.net ((pre.filterMap netView).getLastD n))))

/-- `collapse_addresses` of a non-iterable raises `iter()`'s `TypeError`; an iterable whose items
pass the split loop and which then raises makes the call raise that exception (the `for` loop,
:324). -/
def CollapseIterErrors : Prop :=
  ∀ ord : List Operand → List Operand,
  (∀ ty, collapseAddresses ord (.notIterable ty) = .error (notIterableErr ty)) ∧
  ∀ (items : List Operand) (e : PyExc), (∀ o ∈ items, OpWf o) → SplitOk items →
    collapseAddresses ord (.iter items (some e)) = .error e

/-- Items that pass the split loop, with addresses, interfaces and networks of one address (none
with a scope id) of one version and larger networks of the other: the loop does not compare the
two lists, so the call returns the generator `_collapse_addresses_internal(addrs + nets)` (:352),
whose first `next()` raises the `TypeError` of `_BaseNetwork.__lt__` (:711-713) inside `sorted()`
(:291) and yields nothing. The left operand is a network of the addresses' version holding one of
their integers, the right one a network of the other version holding one of the larger networks
(smoke-tested on 3.15.2, any list length). `CollapseMixedExact` pins the exception itself. -/
def CollapseMixedDeferred : Prop :=
  ∀ (ord : List Operand → List Operand), SetOrder ord → ∀ items : List Operand, (∀ o ∈ items, OpWf o) → SplitOk items →
    (∀ o ∈ items, ipView o ≠ none → opScope o = none) →
    ∀ u ∈ items.filterMap ipView, ∀ m ∈ items.filterMap netView, versionOf u.bits ≠ versionOf m.bits →
      ∃ a b, collapseAddresses ord (.iter items none) = .ok ([], some (vmsg (.net a) (.net b))) ∧
        a.bits = u.bits ∧ b.bits = m.bits ∧
        (∃ z, a.covers z ∧ ∃ o ∈ items, ipView o ≠ none ∧ covOp o z) ∧
        (∃ o ∈ items, ∃ m', netView o = some m' ∧ NetSub b m')

/-- `collapse_addresses` end to end: the canonical cover on objects of one version without scope
ids (`CollapseCover`), the split loop's exceptions at the first offending item, the iterable's
exception, and the deferred `TypeError` for addresses and networks of two versions. -/
def CollapseAll : Prop :=
  CollapseCover ∧ CollapseSplitErrors ∧ CollapseIterErrors ∧ CollapseMixedDeferred

/-- `_collapse_addresses_internal(nets)`, drained, for valid networks of which two differ in
version, in any order, scope ids allowed: nothing is yielded, and the generator raises
`TypeError('%s and %s are not of the same version')` (`sorted()` at :291 through
`_BaseNetwork.__lt__`, :711-713) naming two networks of different versions, each holding one of the
arguments (smoke-tested on 3.15.2, lists up to 600 networks). `CollapseInternalExact` pins the
exception itself. -/
def CollapseInternalMixed : Prop :=
  ∀ nets : List Net, (∀ n ∈ nets, OpWf (.net n)) → ∀ n1 ∈ nets, ∀ n2 ∈ nets, n1.bits ≠ n2.bits →
    ∃ a b, collapseInternal (.iter (nets.map .net) none) = ([], some (vmsg (.net a) (.net b))) ∧
      a.bits ≠ b.bits ∧ (∃ m ∈ nets, NetSub a m) ∧ (∃ m ∈ nets, NetSub b m)

/-- `_collapse_addresses_internal(xs + ys)` for valid networks `xs` of one version and `ys` of the
other, both non-empty, as `collapse_addresses` calls it: the merge loop pops `ys` first, so all
of `ys`'s values come first in the dict and `sorted()` first compares a value of `xs`'s version, on
the left, with one of `ys`'s (smoke-tested on 3.15.2 with up to 600 networks). -/
def CollapseInternalBlocks : Prop :=
  ∀ (xs ys : List Net) (A B : Nat), (∀ n ∈ xs ++ ys, OpWf (.net n)) → xs ≠ [] → ys ≠ [] →
    (∀ n ∈ xs, n.bits = A) → (∀ n ∈ ys, n.bits = B) → A ≠ B →
    ∃ a b, collapseInternal (.iter ((xs ++ ys).map .net) none) = ([], some (vmsg (.net a) (.net b))) ∧
      a.bits = A ∧ b.bits = B ∧ (∃ m ∈ xs, NetSub a m) ∧ (∃ m ∈ ys, NetSub b m)

/-- `_collapse_addresses_internal` end to end: `list(addresses)` passes the iterable's exception
on, the canonical cover for one version without scope ids (`CollapseInternalCover`), the
`TypeError` for two versions, and which version is on the left for the caller's blocks. -/
def CollapseInternalAll : Prop :=
  (∀ (items : List Operand) (e : PyExc), collapseInternal (.iter items (some e)) = ([], some e)) ∧
  CollapseInternalCover ∧ CollapseInternalMixed ∧ CollapseInternalBlocks

/-- `_collapse_addresses_internal(nets)`, drained, for valid networks of which two differ in version,
in any order, scope ids allowed: the merge loop (:279-288) builds the dict `d`; `sorted()` (:291),
CPython's `list.sort` (`ListSort.listSortImplF`, any length), raises on `d`'s values in dict order
the exception of the first `<` between networks of different versions its algorithm makes,
`TypeError('<a> and <b> are not of the same version')` (`_BaseNetwork.__lt__`, :711-713) with `a`
that comparison's left operand; the generator yields nothing and raises exactly that exception. `a`
and `b` are dict values of different versions, each holding an argument. No order is assumed: on
scoped IPv6 networks `__lt__` within a version is not a strict weak order, and the statement is still
the exact exception of the fallible timsort, whatever comparisons it makes before. Smoke-tested on
3.15.2: 12000 random lists of unscoped networks (3 seeds) with up to 600 networks, 10088 with at
least 64 dict values, and 5894 lists (3 seeds) with scoped IPv6 networks among up to 600, the
generator's message equal to `sorted(subnets.values())`'s every time; the
reviewer's `[1.0.0.0/32, 3.0.0.0/32, ::%a/64, 2::/64]` gives `'3.0.0.0/32 and ::%a/64 are not of
the same version'`. -/
def CollapseInternalExact : Prop :=
  ∀ nets : List Net, (∀ n ∈ nets, OpWf (.net n)) →
    ∀ n1 ∈ nets, ∀ n2 ∈ nets, n1.bits ≠ n2.bits →
      ∃ (d : List (Net × Net)) (a b : Net),
        mergeLoop (2 * (nets.map Operand.net).length + 1) (nets.map Operand.net).reverse [] = .ok d ∧
        (ListSort.listSortImplF netLtPy (d.map (·.2)) false).2 = some (vmsg (.net a) (.net b)) ∧
        collapseInternal (.iter (nets.map .net) none) = ([], some (vmsg (.net a) (.net b))) ∧
        a ∈ d.map (·.2) ∧ b ∈ d.map (·.2) ∧ a.bits ≠ b.bits ∧
        (∃ m ∈ nets, NetSub a m) ∧ (∃ m ∈ nets, NetSub b m)

/-- `_collapse_addresses_internal` end to end, as far as it is proven at every length: the
iterable's exception, the canonical cover for one version without scope ids, and the exact
`TypeError` for networks of two versions, scope ids allowed. -/
def CollapseInternalAllExact : Prop :=
  (∀ (items : List Operand) (e : PyExc), collapseInternal (.iter items (some e)) = ([], some e)) ∧
  CollapseInternalCover ∧ CollapseInternalExact

/-- The networks `collapse_addresses` builds from its addresses (:343-350): `set(ips)`, `sorted()`,
and `summarize_address_range` of each range `_find_address_range` yields. -/
def addrsOf (ord : List Operand → List Operand) (ips : List Operand) : Py (List Net) := do
  let s ← dedupPy [] ips
  match ListSort.listSortImplF pyLt (ord s) false with
  | (_, some e) => throw e
  | (ips, none) =>
    if ips.isEmpty then pure []
    else
      let r := findAddressRange (.iter ips none)
      extendRanges r.1 r.2

/-- What `collapse_addresses` returns for items that pass the split loop with address-like items of
one version (`u` one of them) and larger networks of the other, given the networks `addrs` it builds
from the addresses (:343-350): `addrs` are of `u`'s version and cover exactly the addresses'
integers, the call returns the generator `_collapse_addresses_internal(addrs + nets)` (:352), and its
first `next()` yields nothing and raises exactly the exception `list.sort`
(`ListSort.listSortImplF`, any length) raises on the merge loop's dict values of `addrs + nets`
(`CollapseInternalExact`), `TypeError('<a> and <b> are not of the same version')`. -/
def MixedOut (ord : List Operand → List Operand) (items : List Operand) (u : Operand) (addrs : List Net) :
    Prop :=
  (∀ n ∈ addrs, n.bits = u.bits) ∧
  (∀ z, (∃ n ∈ addrs, n.covers z) ↔ ∃ o ∈ items.filterMap ipView, o.ip = z) ∧
  collapseAddresses ord (.iter items none) =
    .ok (collapseInternal (.iter ((addrs ++ items.filterMap netView).map .net) none)) ∧
  ∃ (d : List (Net × Net)) (a b : Net),
    mergeLoop (2 * ((addrs ++ items.filterMap netView).map Operand.net).length + 1)
      ((addrs ++ items.filterMap netView).map Operand.net).reverse [] = .ok d ∧
    (ListSort.listSortImplF netLtPy (d.map (·.2)) false).2 = some (vmsg (.net a) (.net b)) ∧
    collapseAddresses ord (.iter items none) = .ok ([], some (vmsg (.net a) (.net b))) ∧
    a ∈ d.map (·.2) ∧ b ∈ d.map (·.2) ∧ a.bits ≠ b.bits ∧
    (∃ m ∈ addrs ++ items.filterMap netView, NetSub a m) ∧
    (∃ m ∈ addrs ++ items.filterMap netView, NetSub b m)

/-- Items that pass the split loop, with addresses, interfaces and networks of one address of one
version and larger networks (scope ids allowed) of the other, scope ids allowed everywhere:

1. when no item is an interface with a scope id (scoped `IPv6Address`es and scoped `/128`
   `IPv6Network`s allowed): `addrsOf`, the mirror of :343-350 (`set`, `sorted`,
   `_find_address_range`, `summarize_address_range`), returns networks `addrs`, and `MixedOut`:
   the call returns `_collapse_addresses_internal(addrs + nets)`, whose `next()` raises exactly
   `list.sort`'s exception on the dict values. A scope id on an address does not change `<`
   (:576-584 compares `_ip` only), so the order stays a strict weak order whose equivalent elements
   (one `_ip`, other scope ids) each start a run of their own in `_find_address_range` (:174) and
   are summarized from their `_ip`s alone (:239-245): `addrs` does not depend on the `set`'s
   iteration order;
2. whatever the scope ids, interfaces included: either the call raises
   `ValueError('last IP address must be greater than first')` (:229-230, a run whose first
   interface compares `>` its last, `ipaddress-collapse-scoped-ifaces`), or `MixedOut` holds for
   some `addrs`. With a scoped interface the interfaces' `<` is not a strict weak order
   (gh-151769), so which of the two happens, and which runs `addrs` summarizes, depends on the order
   `ord` in which `set(ips)` iterates (:345); `CollapseTotal` pins which, for each `ord`.

Both hold for every order `set(ips)` may iterate in (`SetOrder`). Smoke-tested on 3.15.2
(PYTHONHASHSEED 0, 1, 7 and 12345, 3 seeds each): 24000 random lists of up to
600 items, half with scoped IPv6 addresses or scoped `/128` networks among unscoped addresses,
interfaces of any prefix length and one-address networks of one version, with networks of the other
(scope ids on IPv6 ones): no exception at the call and the generator's message equal every time to
that of `_collapse_addresses_internal` on an independent recomputation of `addrsOf` (insertion-order
dedup, stable sort on the key that ignores scope ids, runs, summaries) plus the networks; 24000 more
with scoped `/128` interfaces too: 916 raise that `ValueError` at the call, the rest raise the
deferred `TypeError`. -/
def CollapseMixedExact : Prop :=
  ∀ (ord : List Operand → List Operand), SetOrder ord →
  ∀ items : List Operand, (∀ o ∈ items, OpWf o) → SplitOk items →
    ∀ u ∈ items.filterMap ipView, ∀ m ∈ items.filterMap netView, versionOf u.bits ≠ versionOf m.bits →
      ((∀ o ∈ items, ∀ b ip s p, o ≠ .iface b ip (some s) p) →
        ∃ addrs : List Net, addrsOf ord (items.filterMap ipView) = .ok addrs ∧ MixedOut ord items u addrs) ∧
      (collapseAddresses ord (.iter items none) =
          .error (.valueError "last IP address must be greater than first") ∨
        ∃ addrs : List Net, MixedOut ord items u addrs)

/-- `collapse_addresses` end to end, as far as it is proven at every length: the canonical cover,
the split loop's exceptions, the iterable's exception, and for address-like items of one version
and networks of the other, scope ids allowed, the exact deferred `TypeError` (without scoped
interfaces) or that `TypeError` for some cover of the addresses unless the call raises
`ValueError` (with them). -/
def CollapseAllExact : Prop :=
  CollapseCover ∧ CollapseSplitErrors ∧ CollapseIterErrors ∧ CollapseMixedExact

/-! ## Versions, supernets, the dict -/

theorem verInj {a b : Nat} (ha : IsVersion a) (hb : IsVersion b)
    (h : versionOf a = versionOf b) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [versionOf]

theorem netEq_version {a b : Net} (h : netEq a b = true) : versionOf a.bits = versionOf b.bits := by
  unfold netEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

theorem supernet_any (n : Net) (hv : n.Valid) : supernet n 1 none = .ok (clKey n) := by
  by_cases h0 : n.prefixlen = 0
  · simp [supernet, h0, clKey, pure, Except.pure]
  · obtain ⟨s, hs, hsb, hsv, hsp, hss, hmem⟩ := supernet_spec n 1 hv (by omega) (by omega)
    rw [show ((1 : Nat) : Int) = 1 from rfl] at hs
    rw [hs]
    have hk : clKey n = clParent n := by simp [clKey, h0]
    rw [hk]
    congr 1
    have hin := hmem n.addr (by
      unfold Net.mem; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩)
    unfold Net.mem at hin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
    change s.addr ≤ n.addr ∧ n.addr < s.addr + 2 ^ (s.bits - s.prefixlen) at hin
    have hK : s.bits - s.prefixlen = pk n + 1 := by rw [hsb, hsp]; unfold pk; have := hv.1; omega
    rw [hK] at hin
    have hsm : s.addr % 2 ^ (pk n + 1) = 0 := by rw [← hK]; exact hsv.2.2
    have hP : n.addr / 2 ^ (pk n + 1) * 2 ^ (pk n + 1) % 2 ^ (pk n + 1) = 0 := pos_pow_mod _ _
    have hlt := (align_down n.addr (pk n + 1)).2
    have hadr := aligned_same hsm hP hin.1 hin.2 (Nat.div_mul_le_self _ _) hlt
    obtain ⟨sb, sa, sp, ss⟩ := s
    simp only at hsb hsp hss hadr
    simp only [clParent, hsb, hsp, hss, hadr]

theorem clKey_wf (n : Net) (h : OpWf (.net n)) : OpWf (.net (clKey n)) ∧ (clKey n).bits = n.bits := by
  by_cases h0 : n.prefixlen = 0
  · have e : clKey n = n := by simp [clKey, h0]
    rw [e]; exact ⟨h, rfl⟩
  · have hg := clParent_good n.bits { n with scope := none } ⟨rfl, h.2.1, rfl⟩
      (show 0 < n.prefixlen by omega)
    have e : clParent { n with scope := none } = clParent n := rfl
    rw [e] at hg
    simp only [clKey, h0, ite_false]
    exact ⟨⟨by rw [hg.1]; exact h.1, hg.2.1, fun _ => hg.2.2⟩, hg.1⟩

theorem clKey_wf' (n : Net) (hv : n.Valid) : (clKey n).Valid := by
  by_cases h0 : n.prefixlen = 0
  · simp only [clKey, h0, ite_true]; exact hv
  · have hg := clParent_good n.bits { n with scope := none } ⟨rfl, hv, rfl⟩
      (show 0 < n.prefixlen by omega)
    have e : clParent { n with scope := none } = clParent n := rfl
    rw [e] at hg
    simp only [clKey, h0, ite_false]
    exact hg.2.1

theorem netSub_key (n m : Net) (hv : n.Valid) (h : NetSub n m) : NetSub (clKey n) m := by
  refine ⟨?_, fun z hz => sub_key n hv z (h.2 z hz)⟩
  rw [← h.1]
  unfold clKey clParent
  split <;> rfl

theorem dictGet_none_all {d : List (Net × Net)} {s : Net} (h : dictGet d s = none) :
    ∀ e ∈ d, netEq e.1 s = false := by
  intro e he
  unfold dictGet at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  simpa using h e he

theorem dictGet_split {d : List (Net × Net)} {s v : Net} (h : dictGet d s = some v) :
    ∃ l1 e l2, d = l1 ++ e :: l2 ∧ netEq e.1 s = true ∧ e.2 = v ∧ dictDel d s = l1 ++ l2 := by
  unfold dictGet at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some he
  have hp := List.find?_some he
  obtain ⟨a, l1, l2, h1, ha, hd, hdel⟩ := List.exists_of_eraseP (p := fun e : Net × Net => netEq e.1 s) hm hp
  have hf : (l1 ++ a :: l2).find? (fun e => netEq e.1 s) = some a := by
    rw [List.find?_append, List.find?_eq_none.mpr (fun b hb => h1 b hb)]
    have ha' : netEq a.1 s = true := ha
    simp [List.find?_cons, ha']
  rw [hd, hf] at he
  have hae : a = e := Option.some.inj he
  subst hae
  exact ⟨l1, a, l2, hd, ha, rfl, hdel⟩

theorem dictGet_append_left {l1 l2 : List (Net × Net)} {s : Net}
    (h : ∀ e ∈ l1, netEq e.1 s = false) : dictGet (l1 ++ l2) s = dictGet l2 s := by
  unfold dictGet
  rw [List.find?_append, List.find?_eq_none.mpr (fun b hb => by simp [h b hb])]
  rfl

theorem dictDel_append_left {l1 l2 : List (Net × Net)} {s : Net}
    (h : ∀ e ∈ l1, netEq e.1 s = false) : dictDel (l1 ++ l2) s = l1 ++ dictDel l2 s := by
  unfold dictDel
  exact List.eraseP_append_right _ (fun b hb => by simp [h b hb])

theorem mem_dictDel {d : List (Net × Net)} {s : Net} {e : Net × Net} (h : e ∈ dictDel d s) : e ∈ d :=
  List.eraseP_sublist.subset h

/-! ## The merge loop on networks of any versions -/

/-- A value the merge loop handles: a network as the constructors build it, holding an argument. -/
def MG (nets : List Net) (n : Net) : Prop := OpWf (.net n) ∧ ∃ m ∈ nets, NetSub n m

theorem MG_key (nets : List Net) (n : Net) (h : MG nets n) : MG nets (clKey n) := by
  obtain ⟨m, hm, hs⟩ := h.2
  exact ⟨(clKey_wf n h.1).1, m, hm, netSub_key n m h.1.2.1 hs⟩

theorem mergeLoop_any (G : Net → Prop) (hG1 : ∀ n, G n → OpWf (.net n)) (hG2 : ∀ n, G n → G (clKey n)) :
    ∀ (fuel : Nat) (stack : List Operand) (d : List (Net × Net)),
      (∀ o ∈ stack, ∃ n, o = .net n ∧ G n) → (∀ e ∈ d, G e.2 ∧ e.1 = clKey e.2) →
      2 * stack.length + d.length < fuel →
      ∃ d', mergeLoop fuel stack d = .ok d' ∧ (∀ e ∈ d', G e.2 ∧ e.1 = clKey e.2) ∧
        ∀ B, ((∃ n, Operand.net n ∈ stack ∧ n.bits = B) ∨ (∃ e ∈ d, e.2.bits = B)) →
          ∃ e ∈ d', e.2.bits = B := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; omega
  | succ fuel ih =>
    intro stack d hst hd hlen
    cases stack with
    | nil =>
      refine ⟨d, rfl, hd, fun B hB => ?_⟩
      rcases hB with ⟨n, hn, _⟩ | h
      · exact absurd hn List.not_mem_nil
      · exact h
    | cons o rest =>
      obtain ⟨n, rfl, hn⟩ := hst o List.mem_cons_self
      have hrest : ∀ o ∈ rest, ∃ n, o = .net n ∧ G n := fun o ho => hst o (List.mem_cons_of_mem _ ho)
      simp only [List.length_cons] at hlen
      have hkM := hG2 n hn
      have hkb := (clKey_wf n (hG1 n hn)).2
      simp only [mergeLoop, supernet_any n (hG1 n hn).2.1, bind, Except.bind]
      cases hg : dictGet d (clKey n) with
      | none =>
        have hd' : ∀ e ∈ d ++ [(clKey n, n)], G e.2 ∧ e.1 = clKey e.2 := by
          intro e he
          rcases List.mem_append.mp he with h | h
          · exact hd e h
          · rw [List.mem_singleton.mp h]; exact ⟨hn, rfl⟩
        obtain ⟨d', h1, h2, h3⟩ := ih rest (d ++ [(clKey n, n)]) hrest hd' (by simp; omega)
        refine ⟨d', h1, h2, fun B hB => h3 B ?_⟩
        rcases hB with ⟨m, hm, hb⟩ | ⟨e, he, hb⟩
        · rcases List.mem_cons.mp hm with hm | hm
          · exact Or.inr ⟨(clKey n, n), by simp, by rw [← Operand.net.inj hm]; exact hb⟩
          · exact Or.inl ⟨m, hm, hb⟩
        · exact Or.inr ⟨e, List.mem_append_left _ he, hb⟩
      | some existing =>
        obtain ⟨l1, e0, l2, hd0, hk0, he0, hdel⟩ := dictGet_split hg
        have he0m : e0 ∈ d := by rw [hd0]; simp
        have hbits : existing.bits = n.bits := by
          have h1 := netEq_version hk0
          obtain ⟨hM0, hkey0⟩ := hd e0 he0m
          rw [hkey0, (clKey_wf _ (hG1 _ hM0)).2, hkb, he0] at h1
          rw [← he0]
          exact verInj (hG1 _ hM0).1 (hG1 n hn).1 (by rw [he0]; exact h1)
        dsimp only
        by_cases hne : netEq existing n = true
        · simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨d', h1, h2, h3⟩ := ih rest d hrest hd (by omega)
          refine ⟨d', h1, h2, fun B hB => h3 B ?_⟩
          rcases hB with ⟨m, hm, hb⟩ | h
          · rcases List.mem_cons.mp hm with hm | hm
            · exact Or.inr ⟨e0, he0m, by rw [he0, hbits, ← Operand.net.inj hm]; exact hb⟩
            · exact Or.inl ⟨m, hm, hb⟩
          · exact Or.inr h
        · have hf : netEq existing n = false := by simpa using hne
          simp only [hf, Bool.not_false, ↓reduceIte]
          have hst' : ∀ o ∈ Operand.net (clKey n) :: rest, ∃ m, o = .net m ∧ G m := by
            intro o ho
            rcases List.mem_cons.mp ho with rfl | ho
            · exact ⟨_, rfl, hkM⟩
            · exact hrest o ho
          have hdd : ∀ e ∈ dictDel d (clKey n), G e.2 ∧ e.1 = clKey e.2 :=
            fun e he => hd e (mem_dictDel he)
          have hlen' : 2 * (rest.length + 1) + (dictDel d (clKey n)).length < fuel := by
            rw [hdel]; rw [hd0] at hlen; simp at hlen; simp; omega
          obtain ⟨d', h1, h2, h3⟩ := ih (.net (clKey n) :: rest) (dictDel d (clKey n)) hst' hdd
            (by simpa using hlen')
          refine ⟨d', h1, h2, fun B hB => h3 B ?_⟩
          rcases hB with ⟨m, hm, hb⟩ | ⟨e, he, hb⟩
          · rcases List.mem_cons.mp hm with hm | hm
            · exact Or.inl ⟨clKey n, List.mem_cons_self, by rw [hkb, ← Operand.net.inj hm]; exact hb⟩
            · exact Or.inl ⟨m, List.mem_cons_of_mem _ hm, hb⟩
          · rw [hd0] at he
            rcases List.mem_append.mp he with he | he
            · exact Or.inr ⟨e, by rw [hdel]; exact List.mem_append_left _ he, hb⟩
            · rcases List.mem_cons.mp he with rfl | he
              · exact Or.inl ⟨clKey n, List.mem_cons_self, by rw [hkb, ← hbits, ← he0]; exact hb⟩
              · exact Or.inr ⟨e, by rw [hdel]; exact List.mem_append_right _ he, hb⟩

/-- The merge loop on a stack of one version above a stack of another: the dict ends as the
entries of the first version followed by those of the second. -/
theorem mergeLoop_blocks (A B : Nat) (hA : IsVersion A) (hB : IsVersion B) (hAB : A ≠ B) :
    ∀ (fuel : Nat) (sB sA : List Operand) (dB dA d' : List (Net × Net)),
      mergeLoop fuel (sB ++ sA) (dB ++ dA) = .ok d' →
      (∀ o ∈ sB, ∃ n, o = .net n ∧ n.Valid ∧ n.bits = B) →
      (∀ o ∈ sA, ∃ n, o = .net n ∧ n.Valid ∧ n.bits = A) →
      (∀ e ∈ dB, e.1.bits = B ∧ e.2.bits = B) → (∀ e ∈ dA, e.1.bits = A ∧ e.2.bits = A) →
      (sB ≠ [] → dA = []) →
      ∃ dB' dA', d' = dB' ++ dA' ∧ (∀ e ∈ dB', e.2.bits = B) ∧ (∀ e ∈ dA', e.2.bits = A) := by
  have hv : versionOf A ≠ versionOf B := fun e => hAB (verInj hA hB e)
  have cross : ∀ (l : List (Net × Net)) (s : Net) (X Y : Nat), versionOf X ≠ versionOf Y →
      (∀ e ∈ l, e.1.bits = X) → s.bits = Y → ∀ e ∈ l, netEq e.1 s = false := by
    intro l s X Y hxy hl hs e he
    cases h : netEq e.1 s
    · rfl
    · have := netEq_version h; rw [(hl e he), hs] at this; exact absurd this hxy
  intro fuel
  induction fuel with
  | zero => intro sB sA dB dA d' h; simp [mergeLoop] at h
  | succ fuel ih =>
    intro sB sA dB dA d' h hsB hsA hdB hdA hemp
    cases sB with
    | cons o sB' =>
      obtain ⟨n, rfl, hnv, hnb⟩ := hsB o List.mem_cons_self
      have hdA : dA = [] := hemp (List.cons_ne_nil _ _)
      subst hdA
      have hkb : (clKey n).bits = B := by
        rw [← hnb]; unfold clKey clParent; split <;> rfl
      rw [List.append_nil, List.cons_append] at h
      simp only [mergeLoop, supernet_any n hnv, bind, Except.bind] at h
      have hsB' : ∀ o ∈ sB', ∃ m, o = .net m ∧ m.Valid ∧ m.bits = B :=
        fun o ho => hsB o (List.mem_cons_of_mem _ ho)
      cases hg : dictGet dB (clKey n) with
      | none =>
        rw [hg] at h
        refine ih sB' sA (dB ++ [(clKey n, n)]) [] d' (by rw [List.append_nil]; exact h) hsB' hsA ?_
          (by simp) (fun _ => rfl)
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hdB e he
        · rw [List.mem_singleton.mp he]; exact ⟨hkb, hnb⟩
      | some existing =>
        rw [hg] at h
        dsimp only at h
        by_cases hne : netEq existing n = true
        · simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          exact ih sB' sA dB [] d' (by rw [List.append_nil]; exact h) hsB' hsA hdB (by simp)
            (fun _ => rfl)
        · have hf : netEq existing n = false := by simpa using hne
          simp only [hf, Bool.not_false, ↓reduceIte] at h
          refine ih (.net (clKey n) :: sB') sA (dictDel dB (clKey n)) [] d'
            (by rw [List.append_nil, List.cons_append]; exact h) ?_ hsA
            (fun e he => hdB e (mem_dictDel he)) (by simp) (fun _ => rfl)
          intro o ho
          rcases List.mem_cons.mp ho with rfl | ho
          · exact ⟨_, rfl, (clKey_wf' n hnv), hkb⟩
          · exact hsB' o ho
    | nil =>
      cases sA with
      | nil =>
        simp only [List.nil_append, mergeLoop] at h
        cases h
        exact ⟨dB, dA, rfl, fun e he => (hdB e he).2, fun e he => (hdA e he).2⟩
      | cons o sA' =>
        obtain ⟨n, rfl, hnv, hnb⟩ := hsA o List.mem_cons_self
        have hkb : (clKey n).bits = A := by
          rw [← hnb]; unfold clKey clParent; split <;> rfl
        have hcr : ∀ e ∈ dB, netEq e.1 (clKey n) = false :=
          cross dB (clKey n) B A (fun e => hv e.symm) (fun e he => (hdB e he).1) hkb
        rw [List.nil_append] at h
        simp only [mergeLoop, supernet_any n hnv, bind, Except.bind] at h
        rw [dictGet_append_left hcr] at h
        have hsA' : ∀ o ∈ sA', ∃ m, o = .net m ∧ m.Valid ∧ m.bits = A :=
          fun o ho => hsA o (List.mem_cons_of_mem _ ho)
        cases hg : dictGet dA (clKey n) with
        | none =>
          rw [hg] at h
          refine ih [] sA' dB (dA ++ [(clKey n, n)]) d' (by rw [List.nil_append, ← List.append_assoc]; exact h)
            (by simp) hsA' hdB ?_ (fun h => absurd rfl h)
          intro e he
          rcases List.mem_append.mp he with he | he
          · exact hdA e he
          · rw [List.mem_singleton.mp he]; exact ⟨hkb, hnb⟩
        | some existing =>
          rw [hg] at h
          dsimp only at h
          by_cases hne : netEq existing n = true
          · simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            exact ih [] sA' dB dA d' (by rw [List.nil_append]; exact h) (by simp) hsA' hdB hdA
              (fun h => absurd rfl h)
          · have hf : netEq existing n = false := by simpa using hne
            simp only [hf, Bool.not_false, ↓reduceIte] at h
            rw [dictDel_append_left hcr] at h
            refine ih [] (.net (clKey n) :: sA') dB (dictDel dA (clKey n)) d'
              (by rw [List.nil_append]; exact h) (by simp) ?_ hdB
              (fun e he => hdA e (mem_dictDel he)) (fun h => absurd rfl h)
            intro o ho
            rcases List.mem_cons.mp ho with rfl | ho
            · exact ⟨_, rfl, clKey_wf' n hnv, hkb⟩
            · exact hsA' o ho

end PyLean.Ipaddress
