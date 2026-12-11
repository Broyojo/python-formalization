import PyLean.Ipaddress.Collapse

/-!
Properties of `_find_address_range`, `_collapse_addresses_internal` and `collapse_addresses`.
-/

namespace PyLean.Ipaddress

open PyLean

/-! ## `_find_address_range` -/

/-- Has an `_ip`: an address or an interface. -/
def isAL : Operand → Bool
  | .addr .. | .iface .. => true
  | _ => false

/-- Every two neighbours have an `_ip` (a one-element list qualifies whatever it holds: the loop
never reads `_ip` then). -/
def Good : List Operand → Prop
  | a :: b :: l => isAL a = true ∧ isAL b = true ∧ Good (b :: l)
  | _ => True

/-- The maximal runs of consecutive `_ip`s, built from the right: an element starts its own run
unless the run after it begins at its `_ip + 1`. -/
def runs : List Operand → List (List Operand)
  | [] => []
  | x :: xs =>
    match runs xs with
    | b :: bs => if (b.headD x).ip = x.ip + 1 then (x :: b) :: bs else [x] :: b :: bs
    | [] => [[x]]

/-- The first and the last element of a run. -/
def pairOf (b : List Operand) : Operand × Operand := (b.headD (.other ""), b.getLastD (.other ""))

theorem runs_cons_ne (x : Operand) (xs : List Operand) : ∃ b bs, runs (x :: xs) = (x :: b) :: bs := by
  unfold runs
  split
  · rename_i b bs _
    split
    · exact ⟨b, bs, rfl⟩
    · exact ⟨[], b :: bs, rfl⟩
  · exact ⟨[], [], rfl⟩

theorem getIp_AL (o : Operand) (h : isAL o = true) : getIp o = .ok o.ip := by
  cases o <;> simp_all [isAL, getIp, Operand.ip]

theorem getIp_notAL (o : Operand) (h : isAL o = false) : getIp o = .error (attrErr o "_ip") := by
  cases o <;> simp_all [isAL, getIp]

/-- The last of `a :: l`. -/
def lastOf : Operand → List Operand → Operand
  | a, [] => a
  | _, b :: l => lastOf b l

/-- What the loop yields from a run in progress that started at `first`: the runs of the rest, the
first of which is extended back to `first`. -/
def fromFirst (first : Operand) : List (List Operand) → List (Operand × Operand)
  | b :: bs => (first, b.getLastD (.other "")) :: bs.map pairOf
  | [] => []

theorem fromFirst_ne (first : Operand) (R : List (List Operand)) (h : R ≠ []) : fromFirst first R ≠ [] := by
  cases R with
  | nil => exact absurd rfl h
  | cons b bs => simp [fromFirst]

theorem findLoop_good (err : Option PyExc) : ∀ (rest : List Operand) (first last : Operand),
    Good (last :: rest) →
    findLoop first last rest err =
      (if err = none then fromFirst first (runs (last :: rest))
        else (fromFirst first (runs (last :: rest))).dropLast, err) := by
  intro rest
  induction rest with
  | nil =>
    intro first last _
    cases err <;> simp [findLoop, runs, fromFirst]
  | cons ip rest ih =>
    intro first last hg
    obtain ⟨hl, hip, hg'⟩ := hg
    obtain ⟨b, bs, hr⟩ := runs_cons_ne ip rest
    have hrl : runs (last :: ip :: rest) =
        if ip.ip = last.ip + 1 then (last :: ip :: b) :: bs else [last] :: (ip :: b) :: bs := by
      conv => lhs; unfold runs
      rw [hr]; rfl
    simp only [findLoop, getIp_AL ip hip, getIp_AL last hl]
    rw [hrl]
    by_cases h : ip.ip = last.ip + 1
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [ih first ip hg', hr]
      cases err <;> simp [fromFirst]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [ih ip ip hg', hr]
      cases err
      · simp [fromFirst, pairOf]
      · simp only [fromFirst, reduceCtorEq, ↓reduceIte, List.map_cons]
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
        simp [pairOf]

theorem findLoop_bad (err : Option PyExc) (y : Operand) (post : List Operand) :
    ∀ (rest : List Operand) (first last : Operand),
    Good (last :: rest) → ¬(isAL (lastOf last rest) = true ∧ isAL y = true) →
    findLoop first last (rest ++ y :: post) err =
      ((fromFirst first (runs (last :: rest))).dropLast,
        some (attrErr (if isAL y then lastOf last rest else y) "_ip")) := by
  intro rest
  induction rest with
  | nil =>
    intro first last _ hbad
    simp only [lastOf] at hbad ⊢
    simp only [List.nil_append, findLoop]
    cases hy : isAL y
    · rw [getIp_notAL y hy]; simp [runs, fromFirst]
    · have hl : isAL last = false := by simp_all
      rw [getIp_AL y hy, getIp_notAL last hl]; simp [runs, fromFirst]
  | cons ip rest ih =>
    intro first last hg hbad
    obtain ⟨hl, hip, hg'⟩ := hg
    have hbad' : ¬(isAL (lastOf ip rest) = true ∧ isAL y = true) := hbad
    obtain ⟨b, bs, hr⟩ := runs_cons_ne ip rest
    have hrl : runs (last :: ip :: rest) =
        if ip.ip = last.ip + 1 then (last :: ip :: b) :: bs else [last] :: (ip :: b) :: bs := by
      conv => lhs; unfold runs
      rw [hr]; rfl
    have hgl : lastOf last (ip :: rest) = lastOf ip rest := rfl
    simp only [List.cons_append, findLoop, getIp_AL ip hip, getIp_AL last hl]
    rw [hrl, hgl]
    by_cases h : ip.ip = last.ip + 1
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [ih first ip hg' hbad', hr]
      simp [fromFirst]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [ih ip ip hg' hbad', hr]
      simp only [fromFirst, List.map_cons]
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
      simp [pairOf]

theorem fromFirst_runs (x : Operand) (rest : List Operand) :
    fromFirst x (runs (x :: rest)) = (runs (x :: rest)).map pairOf := by
  obtain ⟨b, bs, hr⟩ := runs_cons_ne x rest
  rw [hr]; simp [fromFirst, pairOf]

/-- Draining `_find_address_range(addresses)`, ipaddress.py:161-178, for every argument:

1. a non-iterable raises its `TypeError` at the first `next()`;
2. an empty iterable: `RuntimeError('generator raised StopIteration')` (PEP 479), or the exception the
   iterator raises;
3. items whose neighbours all have `_ip` (addresses, interfaces): the generator yields `(first, last)`
   of each maximal run of consecutive `_ip`s (`runs`), in order, and ends; when the iterator raises
   after its items, the last pair (still open) is not yielded and the exception follows;
4. a first neighbour pair `(p, y)` where one lacks `_ip`: the pairs of the runs closed before `p`, then
   `AttributeError` for `y` when `y` lacks `_ip` (read first, :174), else for `p`. -/
def FindRangeSpec : Prop :=
  (∀ ty, findAddressRange (.notIterable ty) = ([], some (notIterableErr ty))) ∧
  (∀ err, findAddressRange (.iter [] err) =
    ([], some (err.getD (.named "RuntimeError" "generator raised StopIteration")))) ∧
  (∀ x rest err, Good (x :: rest) →
    findAddressRange (.iter (x :: rest) err) =
      (if err = none then (runs (x :: rest)).map pairOf else ((runs (x :: rest)).map pairOf).dropLast,
        err)) ∧
  (∀ x rest y post err, Good (x :: rest) → ¬(isAL (lastOf x rest) = true ∧ isAL y = true) →
    findAddressRange (.iter (x :: rest ++ y :: post) err) =
      (((runs (x :: rest)).map pairOf).dropLast,
        some (attrErr (if isAL y then lastOf x rest else y) "_ip")))

theorem findRangeSpec_proven : FindRangeSpec := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · intro err; cases err <;> rfl
  · intro x rest err hg
    simp only [findAddressRange]
    rw [findLoop_good err rest x x hg, fromFirst_runs]
  · intro x rest y post err hg hbad
    simp only [List.cons_append, findAddressRange]
    rw [findLoop_bad err y post rest x x hg hbad, fromFirst_runs]

/-! ## `collapse_addresses` on unscoped objects (proven in `CollapseCover.lean`) -/

/-- The integers an argument of `collapse_addresses` stands for: an address or an interface its
`_ip` (`ips.append(ip)`, :329, then `summarize_address_range` over `_ip`s), a network its range. -/
def covOp : Operand → Nat → Prop
  | .addr _ ip _, a | .iface _ ip _ _, a => a = ip
  | .net n, a => n.addr ≤ a ∧ a < n.addr + 2 ^ (n.bits - n.prefixlen)
  | .other _, _ => False

/-- The scope id of an operand (`none` for another object). -/
def opScope : Operand → Option String
  | .addr _ _ s | .iface _ _ s _ => s
  | .net n => n.scope
  | .other _ => none

/-- `collapse_addresses` on addresses, interfaces and networks of one version, none with a scope id
(smoke-tested on 3.15.2 against the summary of the maximal intervals of the union, 20000 cases):
the call returns, the generator ends without an exception, and it yields the canonical cover of the
union, the networks valid, unscoped, in ascending order and disjoint, covering exactly the integers
the arguments cover, and maximal (no network's parent block is wholly covered). -/
def CollapseCover : Prop :=
  ∀ (bits : Nat) (items : List Operand), IsVersion bits →
    (∀ o ∈ items, OpWf o ∧ o.isOther = false ∧ o.bits = bits ∧ opScope o = none) →
    ∃ out, collapseAddresses (.iter items none) = .ok (out, none) ∧
      (∀ n ∈ out, n.bits = bits ∧ n.Valid ∧ n.scope = none) ∧
      out.Pairwise (fun m n => m.addr + 2 ^ (bits - m.prefixlen) ≤ n.addr) ∧
      (∀ a, (∃ n ∈ out, covOp (.net n) a) ↔ (∃ o ∈ items, covOp o a)) ∧
      (∀ n ∈ out, 0 < n.prefixlen →
        ¬ ∀ a, covOp (.net ⟨bits, n.addr / 2 ^ (bits - n.prefixlen + 1) * 2 ^ (bits - n.prefixlen + 1),
          n.prefixlen - 1, none⟩) a → ∃ m ∈ out, covOp (.net m) a)

/-! ## `collapse_addresses` on scoped networks -/

/-- The integers a network covers. -/
def Net.covers (n : Net) (a : Nat) : Prop := n.addr ≤ a ∧ a < n.addr + 2 ^ (n.bits - n.prefixlen)

/-- The documented result of `collapse_addresses` ("Collapse a list of IP objects", the networks
covering exactly the given addresses, ipaddress.py:301-322), for networks of one version whatever
their scope ids: the call returns, the generator ends without an exception, and the networks it
yields cover exactly the integers the arguments cover. -/
def CollapseUnion : Prop :=
  ∀ nets : List Net, (∀ n ∈ nets, OpWf (.net n)) → (∀ n ∈ nets, ∀ m ∈ nets, n.bits = m.bits) →
    ∃ out, collapseAddresses (.iter (nets.map .net) none) = .ok (out, none) ∧
      ∀ a, (∃ n ∈ out, n.covers a) ↔ (∃ n ∈ nets, n.covers a)

/-- `fe80::/64` with scope id `s`. -/
def fe80 (s : Option String) : Net := ⟨128, 0xfe80 <<< 112, 64, s⟩

theorem collapse_scoped_eval :
    collapseAddresses (.iter [.net (fe80 (some "a")), .net (fe80 none)] none) =
      .ok ([⟨128, 0xfe80 <<< 112, 63, none⟩], none) := by
  decide

/-- `collapse_addresses([IPv6Network('fe80::%a/64'), IPv6Network('fe80::/64')])` gives
`[IPv6Network('fe80::/63')]`: the two networks differ by scope id, so `existing != net` (:285) holds
for two networks with the same addresses, and they merge into the supernet `fe80::/63`, which also
covers `fe80:0:0:1::/64`, an address range neither argument has. -/
theorem collapseUnion_refuted : ¬CollapseUnion := by
  intro h
  obtain ⟨out, hrun, hcov⟩ := h [fe80 (some "a"), fe80 none]
    (by intro n hn; simp at hn; rcases hn with rfl | rfl <;> (simp only [OpWf]; decide))
    (by intro n hn m hm; simp at hn hm; rcases hn with rfl | rfl <;> rcases hm with rfl | rfl <;> rfl)
  rw [List.map_cons, List.map_cons, List.map_nil, collapse_scoped_eval] at hrun
  have : out = [⟨128, 0xfe80 <<< 112, 63, none⟩] := by
    simp only [Except.ok.injEq, Prod.mk.injEq] at hrun; exact hrun.1.symm
  subst this
  have h1 := (hcov ((0xfe80 <<< 112) + 2 ^ 64)).1 ⟨_, List.mem_singleton_self _, by
    unfold Net.covers; decide⟩
  obtain ⟨n, hn, hc⟩ := h1
  simp at hn
  rcases hn with rfl | rfl <;> (unfold Net.covers fe80 at hc; revert hc; decide)

/-! ## `collapse_addresses` on scoped interfaces -/

/-- `collapse_addresses` on well-formed IPv6 interfaces (of one version, any scope ids) does not
raise at the call: interfaces are accepted (:325), and the ranges `_find_address_range` builds from
the sorted, deduplicated addresses all go first to last. -/
def CollapseIfacesNoRaise : Prop :=
  ∀ xs : List (Nat × Option String × Nat), (∀ x ∈ xs, x.1 < 2 ^ 128 ∧ x.2.2 ≤ 128) →
    ∀ e, collapseAddresses (.iter (xs.map fun x => .iface 128 x.1 x.2.1 x.2.2) none) ≠ .error e

theorem collapse_scoped_ifaces_eval :
    collapseAddresses (.iter [.iface 128 0 (some "a") 64, .iface 128 1 none 65] none) =
      .error (.valueError "last IP address must be greater than first") := by
  decide

/-- `collapse_addresses([IPv6Interface('::%a/64'), IPv6Interface('::1/65')])` raises `ValueError('last
IP address must be greater than first')`: the interface order with a scope id is not a strict weak
order (gh-151769): neither is `<` the other, so the sort keeps `::%a/64` before `::1/65`,
`_find_address_range` pairs them (`_ip` 0 and 1), and `summarize_address_range` refuses the pair
because `::%a/64 > ::1/65` (not `<` and `!=`). -/
theorem collapseIfacesNoRaise_refuted : ¬CollapseIfacesNoRaise := by
  intro h
  exact h [(0, some "a", 64), (1, none, 65)] (by decide) _ collapse_scoped_ifaces_eval

end PyLean.Ipaddress
