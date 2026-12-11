import PyLean.Ipaddress.CollapseMixedProofs

/-!
`_collapse_addresses_internal` (Lib/ipaddress.py:252-298) and `collapse_addresses` (:301-352) on
every input, one statement each, CPython 3.15.2.

* `CollapseInternalTotal`: for every list of valid networks (either version, any scope ids, any
  length, any repetitions) the drained generator's whole outcome, the networks it yields and the
  exception it ends with, is the one the source's three steps give: the dict `d` the merge loop
  builds (:279-288, `mergeLoop`, in the source's key and insertion order), CPython's `list.sort` on
  `d`'s values (:291, `ListSort.listSortImplF netLtPy`, any length), and, if that raises, nothing
  yielded and exactly its exception; otherwise the yields of the final loop (:291-298, `skipLoop`).
  On one version the sort never raises and the generator yields at least one network for a
  non-empty argument; on two versions it raises the `TypeError` of two dict values of different
  versions.
* `CollapseTotal`: for every list of addresses, interfaces, networks and other objects, every way
  the iterable ends, and every order in which `set(ips)` (:345) may iterate: the exact exception of
  the split loop at its first offending item (:324-342), or the iterable's exception, or for the
  sorted set `L` (`list.sort` on the set's order, which never raises on one version) exactly
  `ValueError('last IP address must be greater than first')` (:229-230) when a range
  `_find_address_range` yields from `L` has `first > last`, else the generator
  `_collapse_addresses_internal(addrs + nets)` with `addrs` the summaries of those ranges, whose
  outcome `CollapseInternalTotal`'s characterisation (`InternalOut`) pins. Without scoped
  interfaces no range has `first > last`.
-/

namespace PyLean.Ipaddress

open PyLean SubnetsAux

/-! ## Statements -/

/-- The outcome `r` of draining `_collapse_addresses_internal(nets)`, ipaddress.py:252-298, for
valid networks `nets`:
* the merge loop (:279-288) over `list(nets)` popped from the end ends without running out of steps
  with the dict `d` (`mergeLoop`: `subnets.get`, `del`, re-append, keys compared with
  `_BaseNetwork.__eq__`, insertion order kept), every entry of which is `(supernet(v), v)` with `v`
  a valid network containing one of the arguments, and `d` is not empty when `nets` is not;
* `r` is exactly: when `sorted(subnets.values())` (:291, CPython's `list.sort` on `d`'s values in
  dict order, `ListSort.listSortImplF` with `_BaseNetwork.__lt__` as `netLtPy`) raises, nothing
  yielded and that exception; otherwise the networks the loop of :291-298 yields from the sorted
  values (`skipLoop`: skip a network whose broadcast address the last yielded one's is `>=`), and
  no exception;
* on networks of one version the sort raises nothing and returns a permutation of the values, so
  the generator ends without an exception and, for a non-empty argument, yields at least one network;
* on networks of two versions the sort raises `TypeError('<a> and <b> are not of the same version')`
  with `a` and `b` dict values of different versions, and the generator yields nothing and raises
  it. -/
def InternalOut (nets : List Net) (r : Run Net) : Prop :=
  ∃ d : List (Net × Net),
    mergeLoop (2 * (nets.map Operand.net).length + 1) (nets.map Operand.net).reverse [] = .ok d ∧
    (∀ e ∈ d, e.1 = clKey e.2 ∧ MG nets e.2) ∧
    (nets ≠ [] → d ≠ []) ∧
    r = (match ListSort.listSortImplF netLtPy (d.map (·.2)) false with
      | (_, some e) => ([], some e)
      | (vs, none) => (skipLoop none vs, none)) ∧
    ((∀ a ∈ nets, ∀ b ∈ nets, a.bits = b.bits) →
      ∃ vs, ListSort.listSortImplF netLtPy (d.map (·.2)) false = (vs, none) ∧
        vs.Perm (d.map (·.2)) ∧ r = (skipLoop none vs, none) ∧ (nets ≠ [] → r.1 ≠ [])) ∧
    ((∃ a ∈ nets, ∃ b ∈ nets, a.bits ≠ b.bits) →
      ∃ a b, (ListSort.listSortImplF netLtPy (d.map (·.2)) false).2 = some (vmsg (.net a) (.net b)) ∧
        r = ([], some (vmsg (.net a) (.net b))) ∧
        a ∈ d.map (·.2) ∧ b ∈ d.map (·.2) ∧ a.bits ≠ b.bits)

/-- `_collapse_addresses_internal(addresses)`, drained, on every input its docstring allows ("A list
of IPv4Network's or IPv6Network's", :271-272): `list(addresses)` (:277) of a non-iterable raises
`iter()`'s `TypeError`, of an iterable that raises passes its exception on with nothing yielded, and
for every list of valid networks, of either version, with any scope ids, any length and any
repetitions, the outcome is exactly `InternalOut`'s. Smoke-tested on 3.15.2: 51000 lists (3 seeds,
PYTHONHASHSEED 11-13) of up to 230 networks of both versions, half with IPv6 scope ids, against an
independent transcription of the characterisation (merge loop over a list of entries, Python's own
`sorted()` as `list.sort`, the skip loop on broadcast integers), equal every time, generator raising
on 24378 of them; every one-version list ended without exception and yielded at least one network
(`list(_collapse_addresses_internal([IPv6Network('::%a/64')]))` is `[IPv6Network('::%a/64')]`). -/
def CollapseInternalTotal : Prop :=
  (∀ ty, collapseInternal (.notIterable ty) = ([], some (notIterableErr ty))) ∧
  (∀ (items : List Operand) (e : PyExc), collapseInternal (.iter items (some e)) = ([], some e)) ∧
  ∀ nets : List Net, (∀ n ∈ nets, OpWf (.net n)) →
    InternalOut nets (collapseInternal (.iter (nets.map .net) none))

/-- The exception of the split loop of `collapse_addresses` (:324-342) at the first item `x` that
fails its checks, after items `pre` that pass them: an address, interface or one-address network
(`ipView`) gives `TypeError` naming `x` and `ips[-1]` (:326-328, :331-333); a larger network
(`netView`) gives `TypeError` naming `x` and `nets[-1]` (:339-341); any other object has no
`_prefixlen` (:330, `AttributeError`). -/
def splitErr (pre : List Operand) (x : Operand) : PyExc :=
  match ipView x, netView x with
  | some _, _ => vmsg x ((pre.filterMap ipView).getLastD x)
  | none, some n => vmsg x (.net ((pre.filterMap netView).getLastD n))
  | none, none => attrErr x "_prefixlen"

/-- `collapse_addresses(addresses)`, ipaddress.py:301-352, on every input, for every order `ord` in
which `set(ips)` (:345) may iterate (`SetOrder`; CPython's is the hash table's, which the model does
not follow, so the statement holds for each permutation of the deduplicated addresses and pins the
result wherever the order cannot matter):

* a non-iterable raises `iter()`'s `TypeError`;
* for objects as the constructors build them (`OpWf`; any other object qualifies): when the items
  fail the split loop's checks (`SplitOk`), some item `x` is the first to fail them (`pre` passes,
  `pre ++ [x]` does not; the checks are on prefixes, so `x` is unique) and the call raises exactly
  `splitErr pre x`, whatever follows and however the iterable ends; when all pass:
  * an iterable that raises `e` after its items makes the call raise `e`;
  * otherwise `set(ips)` keeps the distinct addresses `s` (`dedupPy`: Python's `==` on them is
    equality of the objects, so which equal object the set keeps does not matter), `sorted()`
    (CPython's `list.sort`, `ListSort.listSortImplF pyLt`, on `s` in the set's order) raises nothing
    and returns a permutation `L` of `s`; `_find_address_range(L)` yields the ends of the maximal
    runs of consecutive `_ip`s of `L` (`(runs L).map pairOf`), and:
    * when no item is an interface with a scope id, no range has `first > last` (`SumGt`);
    * when a range has `first > last`, the call raises exactly
      `ValueError('last IP address must be greater than first')` (:229-230, the first such range's
      `summarize_address_range`);
    * when none has, `addrs` is the concatenation of `summarize_address_range` of the ranges, in
      order (valid networks), and the call returns the generator
      `_collapse_addresses_internal(addrs + nets)` (:352), whose outcome is exactly `InternalOut`'s
      for `addrs + nets`.

Smoke-tested on 3.15.2: 51000 random lists (3 seeds, PYTHONHASHSEED 11-13) of up to 380 addresses,
interfaces, one-address networks and networks of one or two versions, a third with IPv6 scope ids on
any of them, repetitions, some non-IP objects, against an independent transcription of this
statement run with the set's actual iteration order: equal every time (593 `ValueError`s at the
call). For the 21982 lists that pass the split loop with at most 5 distinct addresses the statement
was also run for every permutation of the set: CPython's outcome was among them every time, and
the outcome was the same for all permutations in 21947 of them; the other 35 have scoped interfaces
(gh-151769). `collapse_addresses([IPv6Interface('::%a/64'), IPv4Network('1.0.0.0/8')])`: one
range `(::%a/64, ::%a/64)`, no `first > last`, so the call returns a generator that raises
`TypeError('::/128 and 1.0.0.0/8 are not of the same version')`, as on 3.15.2. -/
def CollapseTotal : Prop :=
  ∀ ord : List Operand → List Operand, SetOrder ord →
    (∀ ty, collapseAddresses ord (.notIterable ty) = .error (notIterableErr ty)) ∧
    ∀ (items : List Operand) (err : Option PyExc), (∀ o ∈ items, OpWf o) →
      (¬ SplitOk items → ∃ pre x post, items = pre ++ x :: post ∧ SplitOk pre ∧ ¬ SplitOk (pre ++ [x]) ∧
        collapseAddresses ord (.iter items err) = .error (splitErr pre x)) ∧
      (SplitOk items →
        (∀ e, err = some e → collapseAddresses ord (.iter items err) = .error e) ∧
        (err = none →
          ∃ s L, dedupPy [] (items.filterMap ipView) = .ok s ∧ s.Nodup ∧
            (∀ y, y ∈ s ↔ y ∈ items.filterMap ipView) ∧
            ListSort.listSortImplF pyLt (ord s) false = (L, none) ∧ L.Perm s ∧
            ((∀ o ∈ items, ∀ b ip sc p, o ≠ .iface b ip (some sc) p) →
              ∀ p ∈ (runs L).map pairOf, ¬ SumGt p.1 p.2) ∧
            ((∃ p ∈ (runs L).map pairOf, SumGt p.1 p.2) →
              collapseAddresses ord (.iter items none) =
                .error (.valueError "last IP address must be greater than first")) ∧
            ((∀ p ∈ (runs L).map pairOf, ¬ SumGt p.1 p.2) →
              (∀ n ∈ ((runs L).map pairOf).flatMap (fun p => (summarizeGen p.1 p.2).1),
                OpWf (.net n)) ∧
              ∃ r, collapseAddresses ord (.iter items none) = .ok r ∧
                InternalOut (((runs L).map pairOf).flatMap (fun p => (summarizeGen p.1 p.2).1) ++
                  items.filterMap netView) r)))

/-! ## `_collapse_addresses_internal` -/

theorem internalOut_of (nets : List Net) (hw : ∀ n ∈ nets, OpWf (.net n)) :
    InternalOut nets (collapseInternal (.iter (nets.map .net) none)) := by
  obtain ⟨d, hd, hinv, hpres⟩ := mergeLoop_any (MG nets) (fun n h => h.1) (MG_key nets)
    (2 * (nets.map Operand.net).length + 1) (nets.map Operand.net).reverse [] (stack_MG nets hw)
    (by simp) (by simp)
  have hvM : ∀ v ∈ d.map (·.2), MG nets v := by
    intro v hv; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv; exact (hinv e he).1
  have hC : collapseInternal (.iter (nets.map .net) none) =
      (match ListSort.listSortImplF netLtPy (d.map (·.2)) false with
        | (_, some e) => ([], some e)
        | (vs, none) => (skipLoop none vs, none)) := by
    simp only [collapseInternal, hd]
    rcases ListSort.listSortImplF netLtPy (d.map (·.2)) false with ⟨vs, _ | e⟩ <;> rfl
  have hdne : nets ≠ [] → d ≠ [] := by
    intro hn
    obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil nets hn
    obtain ⟨e, he, -⟩ := hpres n.bits (Or.inl ⟨n, mem_stack nets n hn, rfl⟩)
    exact List.ne_nil_of_mem he
  refine ⟨d, hd, fun e he => ⟨(hinv e he).2, (hinv e he).1⟩, hdne, hC, ?_, ?_⟩
  · intro hsame
    have hvb : ∀ v ∈ d.map (·.2), ∀ w ∈ d.map (·.2), v.bits = w.bits := by
      intro v hv w hw'
      obtain ⟨m1, hm1, hs1⟩ := (hvM v hv).2
      obtain ⟨m2, hm2, hs2⟩ := (hvM w hw').2
      rw [hs1.1, hs2.1]; exact hsame m1 hm1 m2 hm2
    obtain ⟨vs, hvs, hperm⟩ := sortF_total netLtPy (d.map (·.2))
      (fun a ha b hb => ⟨_, netLtPy_same (by rw [hvb a ha b hb])⟩)
    have hr : collapseInternal (.iter (nets.map .net) none) = (skipLoop none vs, none) := by
      rw [hC, hvs]
    refine ⟨vs, hvs, hperm, hr, fun hn => ?_⟩
    rw [hr]
    have hne : vs ≠ [] := by
      intro h
      rw [h] at hperm
      have := hperm.length_eq
      simp only [List.length_nil, List.length_map] at this
      exact hdne hn (List.eq_nil_of_length_eq_zero this.symm)
    obtain ⟨v, vs', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp [skipLoop]
  · rintro ⟨n1, hn1, n2, hn2, hne⟩
    obtain ⟨e1, he1, hb1⟩ := hpres n1.bits (Or.inl ⟨n1, mem_stack nets n1 hn1, rfl⟩)
    obtain ⟨e2, he2, hb2⟩ := hpres n2.bits (Or.inl ⟨n2, mem_stack nets n2 hn2, rfl⟩)
    obtain ⟨a, b, ha, hb, -, hab, hs⟩ := sort_vmsg (fun _ _ => True) (d.map (·.2))
      (fun x hx => (hvM x hx).1)
      (List.Pairwise.imp (fun _ => trivial) (List.pairwise_of_forall (R := fun _ _ => True) (fun _ _ => trivial)))
      e1.2 e2.2 (List.mem_map_of_mem he1) (List.mem_map_of_mem he2) (by rw [hb1, hb2]; exact hne)
    exact ⟨a, b, hs, collapseInternal_err hd hs, ha, hb, hab⟩

theorem collapseInternalTotal_proven : CollapseInternalTotal :=
  ⟨fun _ => rfl, fun _ _ => rfl, internalOut_of⟩

/-! ## The split loop -/

theorem split_first : ∀ (items acc : List Operand), SplitOk acc → ¬ SplitOk (acc ++ items) →
    ∃ pre x post, items = pre ++ x :: post ∧ SplitOk (acc ++ pre) ∧ ¬ SplitOk (acc ++ pre ++ [x])
  | [], acc, h1, h2 => by simp at h2; exact absurd h1 h2
  | x :: xs, acc, h1, h2 => by
    by_cases hx : SplitOk (acc ++ [x])
    · obtain ⟨pre, y, post, e, hp, hy⟩ := split_first xs (acc ++ [x]) hx (by simpa using h2)
      refine ⟨x :: pre, y, post, by rw [e]; rfl, by simpa using hp, by simpa using hy⟩
    · exact ⟨[], x, xs, rfl, by simpa using h1, by simpa using hx⟩

theorem ipView_netView {x u : Operand} (h : ipView x = some u) : netView x = none := by
  cases x with
  | net n =>
    simp only [ipView] at h
    simp only [netView]
    split
    · rfl
    · rename_i hp; simp [hp] at h
  | _ => rfl

theorem view_of_notOther (x : Operand) (h : x.isOther = false) :
    (∃ u, ipView x = some u) ∨ (ipView x = none ∧ ∃ n, netView x = some n) := by
  cases x with
  | addr b ip s => exact Or.inl ⟨_, rfl⟩
  | iface b ip s p => exact Or.inl ⟨_, rfl⟩
  | net n =>
    by_cases hp : n.prefixlen = n.bits
    · exact Or.inl ⟨.addr n.bits n.addr n.scope, by simp [ipView, hp]⟩
    · exact Or.inr ⟨by simp [ipView, hp], n, by simp [netView, hp]⟩
  | other t => simp at h

theorem filterMap_snoc {α β : Type} (f : α → Option β) (l : List α) (x : α) :
    (l ++ [x]).filterMap f = l.filterMap f ++ (match f x with | some y => [y] | none => []) := by
  rw [List.filterMap_append]
  cases h : f x <;> simp [h]

theorem splitErr_eq (ord : List Operand → List Operand) (pre post : List Operand) (x : Operand)
    (err : Option PyExc) (hw : ∀ o ∈ pre ++ x :: post, OpWf o) (hpre : SplitOk pre)
    (hbad : ¬ SplitOk (pre ++ [x])) :
    collapseAddresses ord (.iter (pre ++ x :: post) err) = .error (splitErr pre x) := by
  have hwpre : ∀ o ∈ pre, OpWf o := fun o ho => hw o (List.mem_append_left _ ho)
  have hwx : OpWf x := hw x (List.mem_append_right _ List.mem_cons_self)
  have H := collapseSplitErrors_proven ord pre post x err hwpre hwx hpre
  cases hxo : x.isOther with
  | true =>
    rw [H.1 hxo]
    cases x with
    | other t => rfl
    | _ => simp at hxo
  | false =>
    have hoth : ∀ o ∈ pre ++ [x], o.isOther = false := by
      intro o ho
      rcases List.mem_append.mp ho with h | h
      · exact hpre.1 o h
      · rw [List.mem_singleton.mp h]; exact hxo
    rcases view_of_notOther x hxo with ⟨u, hiv⟩ | ⟨hiv, n, hnv⟩
    · have hex : ∃ v ∈ pre.filterMap ipView, versionOf v.bits ≠ versionOf u.bits := by
        apply Classical.byContradiction
        intro hcon
        have hall : ∀ v ∈ pre.filterMap ipView, versionOf v.bits = versionOf u.bits := fun v hv =>
          Classical.byContradiction fun h => hcon ⟨v, hv, h⟩
        apply hbad
        refine ⟨hoth, ?_, ?_⟩
        · rw [filterMap_snoc, hiv]
          intro a ha b hb
          simp only [List.mem_append, List.mem_singleton] at ha hb
          rcases ha with ha | rfl <;> rcases hb with hb | rfl
          · exact hpre.2.1 a ha b hb
          · exact hall a ha
          · exact (hall b hb).symm
          · rfl
        · rw [filterMap_snoc, ipView_netView hiv, List.append_nil]; exact hpre.2.2
      rw [H.2.1 u hiv hex]
      simp only [splitErr, hiv]
    · have hex : ∃ m ∈ pre.filterMap netView, versionOf m.bits ≠ versionOf n.bits := by
        apply Classical.byContradiction
        intro hcon
        have hall : ∀ m ∈ pre.filterMap netView, versionOf m.bits = versionOf n.bits := fun m hm =>
          Classical.byContradiction fun h => hcon ⟨m, hm, h⟩
        apply hbad
        refine ⟨hoth, ?_, ?_⟩
        · rw [filterMap_snoc, hiv, List.append_nil]; exact hpre.2.1
        · rw [filterMap_snoc, hnv]
          intro a ha b hb
          simp only [List.mem_append, List.mem_singleton] at ha hb
          rcases ha with ha | rfl <;> rcases hb with hb | rfl
          · exact hpre.2.2 a ha b hb
          · exact hall a ha
          · exact (hall b hb).symm
          · rfl
      rw [H.2.2 n hnv hex]
      simp only [splitErr, hiv, hnv]

/-! ## The ranges and their summaries -/

theorem runs_pairs (L : List Operand) : ∀ p ∈ (runs L).map pairOf,
    ∃ y t, p = (y, lastOf y t) ∧ List.Sublist (y :: t) L ∧ Consec (y :: t) := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  obtain ⟨y, t, rfl, hc⟩ := runs_consec _ r hr
  have hsub : List.Sublist (y :: t) L := by
    have := List.sublist_flatten_of_mem hr; rwa [runs_flatten] at this
  refine ⟨y, t, ?_, hsub, hc⟩
  simp only [pairOf, List.headD_cons]
  rw [getLastD_lastOf]

theorem extend_pairs (bits : Nat) : ∀ pairs : List (Operand × Operand),
    (∀ p ∈ pairs, (SumGt p.1 p.2 → summarizeGen p.1 p.2 =
        ([], some (.valueError "last IP address must be greater than first"))) ∧
      (¬ SumGt p.1 p.2 → ∃ ns, summarizeGen p.1 p.2 = (ns, none) ∧ ∀ n ∈ ns, NGood bits n)) →
    ((∃ p ∈ pairs, SumGt p.1 p.2) →
      extendRanges pairs none = .error (.valueError "last IP address must be greater than first")) ∧
    ((∀ p ∈ pairs, ¬ SumGt p.1 p.2) →
      extendRanges pairs none = .ok (pairs.flatMap (fun p => (summarizeGen p.1 p.2).1)) ∧
      ∀ n ∈ pairs.flatMap (fun p => (summarizeGen p.1 p.2).1), NGood bits n)
  | [], _ => ⟨fun ⟨_, h, _⟩ => absurd h List.not_mem_nil, fun _ => ⟨rfl, by simp⟩⟩
  | (f, l) :: ps, h => by
    have ih := extend_pairs bits ps (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hfl := h (f, l) List.mem_cons_self
    simp only at hfl
    refine ⟨fun ⟨p, hp, hg⟩ => ?_, fun hall => ?_⟩
    · by_cases hg0 : SumGt f l
      · simp only [extendRanges, hfl.1 hg0]
      · obtain ⟨ns, hns, -⟩ := hfl.2 hg0
        rcases List.mem_cons.mp hp with rfl | hp
        · exact absurd hg hg0
        · simp only [extendRanges, hns, ih.1 ⟨p, hp, hg⟩, bind, Except.bind]
    · obtain ⟨ns, hns, hng⟩ := hfl.2 (hall (f, l) List.mem_cons_self)
      obtain ⟨he, hg⟩ := ih.2 (fun p hp => hall p (List.mem_cons_of_mem _ hp))
      refine ⟨?_, ?_⟩
      · simp only [extendRanges, hns, he, bind, Except.bind, pure, Except.pure, List.flatMap_cons]
      · intro n hn
        rw [List.flatMap_cons, hns] at hn
        rcases List.mem_append.mp hn with hn | hn
        · exact hng n hn
        · exact hg n hn

/-- The summaries of :348-350 for a sorted list `L` of address-like items of one version: exactly
`ValueError` when a range has `first > last`, else the concatenated summaries of the ranges. -/
theorem extend_exact (bits : Nat) (L : List Operand) (hL : ∀ o ∈ L, AAny bits o) :
    ((∃ p ∈ (runs L).map pairOf, SumGt p.1 p.2) →
      (if L.isEmpty then (pure [] : Py (List Net)) else
        extendRanges (findAddressRange (.iter L none)).1 (findAddressRange (.iter L none)).2) =
        .error (.valueError "last IP address must be greater than first")) ∧
    ((∀ p ∈ (runs L).map pairOf, ¬ SumGt p.1 p.2) →
      (if L.isEmpty then (pure [] : Py (List Net)) else
        extendRanges (findAddressRange (.iter L none)).1 (findAddressRange (.iter L none)).2) =
        .ok (((runs L).map pairOf).flatMap (fun p => (summarizeGen p.1 p.2).1)) ∧
      ∀ n ∈ ((runs L).map pairOf).flatMap (fun p => (summarizeGen p.1 p.2).1), NGood bits n) := by
  cases L with
  | nil =>
    refine ⟨fun ⟨p, hp, _⟩ => by simp [runs] at hp, fun _ => ⟨rfl, by simp [runs]⟩⟩
  | cons x rest =>
    have hgood := good_of_al (x :: rest) (fun o ho => (hL o ho).2.1)
    have hf := findRangeSpec_proven.2.2.1 x rest none hgood
    simp only [↓reduceIte] at hf
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hf]
    apply extend_pairs bits
    intro p hp
    obtain ⟨y, t, rfl, hsub, hc⟩ := runs_pairs _ p hp
    have hyL : y ∈ x :: rest := hsub.subset (by simp)
    have hlL : lastOf y t ∈ x :: rest := by
      rcases lastOf_mem y t with ⟨-, h⟩ | h
      · rw [h]; exact hyL
      · exact hsub.subset (by simp [h])
    have hrs := run_sum bits y t hc (hL y hyL) (hL _ hlL)
    exact ⟨hrs.1, fun hng => by
      obtain ⟨ns, hns, hg, -⟩ := hrs.2 hng
      exact ⟨ns, hns, hg⟩⟩

/-! ## `collapse_addresses` -/

theorem collapse_bind_err (ord : List Operand → List Operand) (items : List Operand) (s L : List Operand)
    (hfold : items.foldlM splitStep ([], []) = .ok (items.filterMap ipView, items.filterMap netView))
    (hs : dedupPy [] (items.filterMap ipView) = .ok s)
    (hsort : ListSort.listSortImplF pyLt (ord s) false = (L, none)) (e : PyExc)
    (hA : (if L.isEmpty then (pure [] : Py (List Net)) else
        extendRanges (findAddressRange (.iter L none)).1 (findAddressRange (.iter L none)).2) = .error e) :
    collapseAddresses ord (.iter items none) = .error e := by
  simp only [collapseAddresses, hfold, hs, hsort, bind, Except.bind]
  by_cases he : L.isEmpty = true
  · simp only [he, ↓reduceIte, pure, Except.pure] at hA
    cases hA
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at hA ⊢
    rw [hA]

theorem collapse_bind_ok (ord : List Operand → List Operand) (items : List Operand) (s L : List Operand)
    (hfold : items.foldlM splitStep ([], []) = .ok (items.filterMap ipView, items.filterMap netView))
    (hs : dedupPy [] (items.filterMap ipView) = .ok s)
    (hsort : ListSort.listSortImplF pyLt (ord s) false = (L, none)) (addrs : List Net)
    (hA : (if L.isEmpty then (pure [] : Py (List Net)) else
        extendRanges (findAddressRange (.iter L none)).1 (findAddressRange (.iter L none)).2) = .ok addrs) :
    collapseAddresses ord (.iter items none) =
      .ok (collapseInternal (.iter ((addrs ++ items.filterMap netView).map .net) none)) := by
  simp only [collapseAddresses, hfold, hs, hsort, bind, Except.bind]
  by_cases he : L.isEmpty = true
  · simp only [he, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hA ⊢
    subst hA; rfl
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at hA ⊢
    rw [hA]; rfl

theorem collapseTotal_proven : CollapseTotal := by
  intro ord hord
  refine ⟨fun _ => rfl, ?_⟩
  intro items err hw
  refine ⟨fun hsplit => ?_, fun hsplit => ?_⟩
  rotate_left
  · refine ⟨fun e he => ?_, fun he => ?_⟩
    · subst he; exact collapseIterErrors_proven ord |>.2 items e hw hsplit
    · subst he
      have hfold := fold_ok_items items hsplit
      obtain ⟨bits, hbv, hIP⟩ : ∃ bits, IsVersion bits ∧ ∀ o ∈ items.filterMap ipView, AAny bits o := by
        cases hu : items.filterMap ipView with
        | nil => exact ⟨32, Or.inl rfl, by simp⟩
        | cons u rest =>
          have hu' : u ∈ items.filterMap ipView := by rw [hu]; exact List.mem_cons_self
          obtain ⟨iu, hiu, hiuv⟩ := List.mem_filterMap.mp hu'
          have hbv : IsVersion u.bits := ipView_ver hiuv (hw iu hiu)
          refine ⟨u.bits, hbv, ?_⟩
          rw [← hu]
          intro o ho
          obtain ⟨i, hi, hio⟩ := List.mem_filterMap.mp ho
          exact ⟨ipView_wf hio (hw i hi), ipView_AL hio,
            verInj (ipView_ver hio (hw i hi)) hbv (hsplit.2.1 o ho u hu')⟩
      obtain ⟨s, hs, hsn, hsm⟩ := dedupPy_eq (AAny bits)
        (fun a b ha hb => pyEq_any bits hbv a b ha hb) (items.filterMap ipView) [] hIP (by simp)
        List.nodup_nil
      have hsm' : ∀ y, y ∈ s ↔ y ∈ items.filterMap ipView := fun y => by
        rw [hsm y]; simp
      have hsg : ∀ o ∈ s, AAny bits o := fun o ho => hIP o ((hsm' o).mp ho)
      have hsgO : ∀ o ∈ ord s, AAny bits o := fun o ho => hsg o ((hord s).subset ho)
      obtain ⟨L, hsort, hLperm⟩ := sortF_total pyLt (ord s)
        (fun a ha b hb => ⟨_, pyLt_any bits a b (hsgO a ha) (hsgO b hb)⟩)
      have hLs : L.Perm s := hLperm.trans (hord s)
      have hLg : ∀ o ∈ L, AAny bits o := fun o ho => hsg o (hLs.subset ho)
      have hE := extend_exact bits L hLg
      refine ⟨s, L, hs, hsn, hsm', hsort, hLs, ?_, fun hg => ?_, fun hng => ?_⟩
      · -- no scoped interface: `<` is `opLt` on the set, and no range has `first > last`
        intro hnsc
        have hIPA : ∀ o ∈ s, AGoodA bits o := by
          intro o ho
          have ho' := (hsm' o).mp ho
          refine ⟨hIP o ho', fun b ip sc p e => ?_⟩
          obtain ⟨i, hi, hio⟩ := List.mem_filterMap.mp ho'
          subst e
          cases i with
          | iface b' ip' s' p' =>
            simp only [ipView, Option.some.injEq] at hio
            cases hio
            cases sc with
            | none => rfl
            | some s0 => exact absurd rfl (hnsc _ hi b ip s0 p)
          | addr _ _ _ => simp [ipView] at hio
          | net n => simp only [ipView] at hio; split at hio <;> simp at hio
          | other _ => simp [ipView] at hio
        obtain ⟨L', hsort', -, hLp⟩ := sortOp_weak (AGoodA bits)
          (fun a b ha hb => pyLt_goodA bits hbv a b ha hb) (fun a ha => rkB_AAny bits hbv a ha.1)
          (ord s) (fun o ho => hIPA o ((hord s).subset ho))
        rw [hsort] at hsort'
        have hLL : L = L' := (Prod.mk.inj hsort').1
        subst hLL
        have hLgA : ∀ o ∈ L, AGoodA bits o := fun o ho => hIPA o (hLs.subset ho)
        intro p hp
        obtain ⟨y, t, rfl, hsub, hc⟩ := runs_pairs L p hp
        show ¬ SumGt y (lastOf y t)
        have hpw := hLp.sublist hsub
        have hyL : y ∈ L := hsub.subset (by simp)
        obtain ⟨hlast, -⟩ := consec_range y t hc
        rcases lastOf_mem y t with ⟨-, h⟩ | h
        · rw [h]; exact notSumGtA bits y y (hLgA y hyL) (hLgA y hyL) (Or.inl rfl)
        · have hlL : lastOf y t ∈ L := hsub.subset (by simp [h])
          have htl : 0 < t.length := List.length_pos_of_mem h
          exact notSumGtA bits y _ (hLgA y hyL) (hLgA _ hlL)
            (Or.inr ⟨List.rel_of_pairwise_cons hpw h, by omega⟩)
      · exact collapse_bind_err ord items s L hfold hs hsort _ (hE.1 hg)
      · obtain ⟨hA, hng'⟩ := hE.2 hng
        have hwA : ∀ n ∈ ((runs L).map pairOf).flatMap (fun p => (summarizeGen p.1 p.2).1),
            OpWf (.net n) := by
          intro n hn
          obtain ⟨h1, h2, h3⟩ := hng' n hn
          exact ⟨by rw [h1]; exact hbv, h2, fun _ => h3⟩
        refine ⟨hwA, _, collapse_bind_ok ord items s L hfold hs hsort _ hA, ?_⟩
        apply internalOut_of
        intro n hn
        rcases List.mem_append.mp hn with hn | hn
        · exact hwA n hn
        · obtain ⟨i, hi, hin⟩ := List.mem_filterMap.mp hn
          have := (netView_some hin).1
          rw [this] at hi
          exact hw _ hi
  · obtain ⟨pre, x, post, e, hp, hx⟩ := split_first items [] (by
      refine ⟨by simp, by simp, by simp⟩) (by simpa using hsplit)
    simp only [List.nil_append] at hp hx
    subst e
    exact ⟨pre, x, post, rfl, hp, hx, splitErr_eq ord pre post x err hw hp hx⟩

end PyLean.Ipaddress
