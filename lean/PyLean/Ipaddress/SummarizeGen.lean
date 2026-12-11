import PyLean.Ipaddress.Text

/-!
`summarize_address_range`, CPython 3.15.2 `Lib/ipaddress.py:197-249`, as the generator it is.

A generator function's call only builds the generator; its body runs at the first `next()`. So the
call never raises, and draining the generator gives the values it yielded, then either the end of
the iteration or the exception that stopped it (`Run`). Every check of `summarize_address_range`
(:223-237) comes before its first `yield` (:246), so each refusal surfaces at the first `next()`,
with nothing yielded; after it the generator is finished, and further `next()` calls raise
`StopIteration`.
-/

namespace PyLean.Ipaddress

open PyLean

/-- What draining a generator gives: the values it yielded, in order, then `none` when the iteration
ended normally or the exception that the last `next()` raised. -/
abbrev Run (α : Type) := List α × Option PyExc

/-- `str(x)`: `addrStrPy` for an address, `ifaceStrPy` for an interface, `netStrPy` for a network.
No caller below formats an `other` operand, so its value here is never used. -/
def opStr : Operand → Py (List Char)
  | .addr b ip sc => addrStrPy b ip (scopeChars sc)
  | .iface b ip sc p => ifaceStrPy b ip (scopeChars sc) p
  | .net n => netStrPy n
  | .other ty => .ok ty.toList

/-- `type(self).__name__` of an operand, which is its `tp_name` (`ty` for an object of another type). -/
def tpNameOf : Operand → String
  | .addr b _ _ => s!"IPv{versionOf b}Address"
  | .iface b _ _ _ => s!"IPv{versionOf b}Interface"
  | .net n => s!"IPv{versionOf n.bits}Network"
  | .other ty => ty

/-- `TypeError("%s and %s are not of the same version" % (a, b))`, the message of
`summarize_address_range` (:226-228) and `collapse_addresses` (:327-328, :332-333, :339-340); the
formatting runs `str()` of both objects first. -/
def versionMismatch (a b : Operand) : Py PyExc := do
  let s ← opStr a
  let t ← opStr b
  return .typeError (String.ofList s ++ " and " ++ String.ofList t ++ " are not of the same version")

/-- `_ip` of an address or an interface (0 for the other operands, which never reach a use). -/
def Operand.ip : Operand → Nat
  | .addr _ ip _ | .iface _ ip _ _ => ip
  | .net n => n.addr
  | .other _ => 0

/-- The `while` loop of `summarize_address_range`, ipaddress.py:242-249, as the values it yields:
each pass builds `ip((first_int, ip_bits - nbits))` (:245), yields it (:246), advances
`first_int` (:247) and stops after the block that ends at `_ALL_ONES` (:248-249). A network the
constructor refused would end the run with that exception after the blocks before it. `fuel`
bounds the passes and never runs out for the fuel `summarizeGen` gives it. -/
def sumLoopRun (bits last : Nat) : Nat → Nat → Run Net
  | 0, _ => ([], some .modelFuel)
  | fuel + 1, first =>
    if first ≤ last then
      let nbits := min (countRighthandZeroBits first bits) (bitLength (last - first + 1) - 1)
      match mkNet bits first (bits - nbits : Nat) with
      | .error e => ([], some e)
      | .ok net =>
        let first' := first + (1 <<< nbits)
        if first' - 1 = allOnes bits then ([net], none)
        else
          let r := sumLoopRun bits last fuel first'
          (net :: r.1, r.2)
    else ([], none)

/-- Draining `summarize_address_range(first, last)`, ipaddress.py:197-249, for any two operands:

* :223-225, `isinstance` against `_BaseAddress`, which addresses and interfaces (subclasses of the
  address classes, :1413, :2207) pass;
* :226-228, `first.version != last.version`: the `TypeError` names `str(first)` and `str(last)`;
* :229-230, `first > last` (`summarizeGt`: `total_ordering`'s `not first < last and first !=
  last` for addresses, the interfaces' own `__lt__`/`__eq__`, the reflected interface `__lt__`
  first for an address and an interface);
* :232-237, the version picks the network class; any other version is `ValueError`;
* :239-249, the loop on `first._ip` and `last._ip` (`sumLoopRun`), with fuel for
  `last - first + 2` passes (each pass advances `first_int` by at least one). -/
def summarizeGen (first last : Operand) : Run Net :=
  if !(isAddrLike first && isAddrLike last) then
    ([], some (.typeError "first and last must be IP addresses, not networks"))
  else if versionOf first.bits ≠ versionOf last.bits then
    match versionMismatch first last with
    | .ok e | .error e => ([], some e)
  else if summarizeGt first last then
    ([], some (.valueError "last IP address must be greater than first"))
  else if versionOf first.bits = 4 ∨ versionOf first.bits = 6 then
    sumLoopRun first.bits last.ip (last.ip - first.ip + 2) first.ip
  else ([], some (.valueError "unknown IP version"))

/-! ## The objects the constructors build -/

/-- An operand the constructors can build: an address below `2**max_prefixlen` (no scope id for
IPv4), an interface with a prefix length up to `max_prefixlen` too, a valid network (no scope id for
IPv4), or any object of another type. -/
def OpWf : Operand → Prop
  | .addr b ip sc => IsVersion b ∧ ip < 2 ^ b ∧ (b = 32 → sc = none)
  | .iface b ip sc p => IsVersion b ∧ ip < 2 ^ b ∧ p ≤ b ∧ (b = 32 → sc = none)
  | .net n => IsVersion n.bits ∧ n.Valid ∧ (n.bits = 32 → n.scope = none)
  | .other _ => True

/-- The text `str()` gives for a well-formed operand (`opStr_text`): the address text, then for an
interface or a network `/` and the prefix length. -/
def opText : Operand → List Char
  | .addr b ip sc => addrText b ip (scopeChars sc)
  | .iface b ip sc p => slashNum (addrText b ip (scopeChars sc)) p
  | .net n => slashNum (addrText n.bits n.addr (scopeChars n.scope)) n.prefixlen
  | .other ty => ty.toList

theorem opStr_text (o : Operand) (h : OpWf o) : opStr o = .ok (opText o) := by
  cases o with
  | addr b ip sc => exact addrStrPy_text b ip _ h.1 h.2.1
  | iface b ip sc p => exact (ifaceTextSpec_proven b ip sc p h.1 h.2.1 h.2.2.1).1
  | net n => exact (netTextSpec_proven n h.1 h.2.1).1
  | other ty => rfl

theorem versionMismatch_text (a b : Operand) (ha : OpWf a) (hb : OpWf b) :
    versionMismatch a b = .ok (.typeError (String.ofList (opText a) ++ " and " ++
      String.ofList (opText b) ++ " are not of the same version")) := by
  simp [versionMismatch, opStr_text a ha, opStr_text b hb, bind, Except.bind, pure, Except.pure]

/-! ## The loop yields what `summarizeLoop` returns -/

theorem sumLoopRun_of_ok (bits last : Nat) :
    ∀ fuel first nets, summarizeLoop bits last fuel first = .ok nets →
      sumLoopRun bits last fuel first = (nets, none) := by
  intro fuel
  induction fuel with
  | zero => intro first nets h; simp [summarizeLoop] at h
  | succ fuel ih =>
    intro first nets h
    rw [summarizeLoop] at h
    rw [sumLoopRun]
    by_cases hf : first ≤ last
    · simp only [hf, ↓reduceIte] at h ⊢
      cases hm : mkNet bits first (bits - min (countRighthandZeroBits first bits)
          (bitLength (last - first + 1) - 1) : Nat) with
      | error e => simp [hm, bind, Except.bind] at h
      | ok net =>
        simp only [hm, bind, Except.bind] at h ⊢
        split
        · rename_i he
          simp only [he, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
          subst h; rfl
        · rename_i he
          simp only [he, ↓reduceIte] at h
          cases hr : summarizeLoop bits last fuel
              (first + 1 <<< min (countRighthandZeroBits first bits) (bitLength (last - first + 1) - 1)) with
          | error e => simp [hr] at h
          | ok rest =>
            simp only [hr, pure, Except.pure, Except.ok.injEq] at h
            subst h
            rw [ih _ _ hr]
    · simp only [hf, ↓reduceIte, Except.ok.injEq] at h ⊢
      subst h; rfl

/-! ## The property -/

/-- `first > last` as `summarize_address_range` sees it (:229), for two addresses or interfaces of
one version, spelled out: two addresses by `_ip`, and equal ints with different IPv6 scope ids are
"greater" (`total_ordering`'s `not a < b and a != b` with `IPv6Address.__eq__` comparing the scope
ids, gh-151769); an interface `first` and an address `last` always (the interface's `__lt__` and
`__eq__` give `False`, :1431-1453); an address `first` and an interface `last` never (the
interface's reflected `__lt__` answers first, Objects/object.c:1055-1061, and finds no `network` on
the address, :1450-1453); two interfaces unless `first` precedes or equals `last` in the interfaces' order: network address
(the scope ids compared), then prefix length, then address (scope ids again). -/
def SumGt : Operand → Operand → Prop
  | .addr b x sx, .addr _ y sy => y < x ∨ (x = y ∧ b = 128 ∧ sx ≠ sy)
  | .iface _ _ _ _, .addr _ _ _ => True
  | .iface b x sx px, .iface _ y sy py =>
    ¬ ((ifaceNet b x sx px).addr < (ifaceNet b y sy py).addr ∨
      (((ifaceNet b x sx px).addr = (ifaceNet b y sy py).addr ∧
        (b = 128 → (ifaceNet b x sx px).scope = (ifaceNet b y sy py).scope)) ∧
      (px < py ∨ (px = py ∧ (x < y ∨ (x = y ∧ (b = 128 → sx = sy)))))))
  | _, _ => False

/-- `summarize_address_range(first, last)`, ipaddress.py:197-249 (docstring :198-221: "Summarize a
network range given the first and last IP addresses ... Raise: TypeError: If the first and last
objects are not IP addresses. If the first and last objects are not the same version. ValueError:
If the last object is not greater than the first."), end to end, for every two objects the
constructors can build (addresses, interfaces, networks, of either version and any scope id) and
objects of any other type. The call itself never raises (a generator); draining it gives:

1. an argument that is neither an address nor an interface: `TypeError('first and last must be IP
   addresses, not networks')` at the first `next()`, nothing yielded (:223-225);
2. an address or interface of each version, in either order and in any mix (an `IPv4Interface`
   with an `IPv6Address` too): `TypeError('<str(first)> and <str(last)> are not of the same
   version')`, exact text, nothing yielded (:226-228);
3. one version and `first > last` (`SumGt`): `ValueError('last IP address must be greater than
   first')`, nothing yielded (:229-230);
4. otherwise, for `int(first) <= int(last)`: the networks of the summary of
   `int(first)..int(last)`, each valid, unscoped and the largest aligned block that starts where
   the previous one ended and does not pass `last` (`Greedy`, which admits one list,
   `greedy_unique`), and the run ends normally (:239-249);
5. otherwise (two interfaces ordered by network but with `int(first) > int(last)`, or an address
   `first` and an interface `last` with `int(first) > int(last)`): nothing, and the run ends
   normally. -/
def SummarizeGenSpec : Prop :=
  ∀ first last : Operand, OpWf first → OpWf last →
    ((isAddrLike first = false ∨ isAddrLike last = false) →
      summarizeGen first last =
        ([], some (.typeError "first and last must be IP addresses, not networks"))) ∧
    (isAddrLike first = true → isAddrLike last = true → versionOf first.bits ≠ versionOf last.bits →
      summarizeGen first last = ([], some (.typeError (String.ofList (opText first) ++ " and " ++
        String.ofList (opText last) ++ " are not of the same version")))) ∧
    (isAddrLike first = true → isAddrLike last = true → versionOf first.bits = versionOf last.bits →
      SumGt first last →
      summarizeGen first last = ([], some (.valueError "last IP address must be greater than first"))) ∧
    (isAddrLike first = true → isAddrLike last = true → versionOf first.bits = versionOf last.bits →
      ¬ SumGt first last → first.ip ≤ last.ip →
      ∃ nets, summarizeGen first last = (nets, none) ∧ (∀ n ∈ nets, n.Valid) ∧
        Greedy first.bits last.ip nets first.ip) ∧
    (isAddrLike first = true → isAddrLike last = true → versionOf first.bits = versionOf last.bits →
      ¬ SumGt first last → last.ip < first.ip → summarizeGen first last = ([], none))

theorem vInj {a b : Nat} (ha : IsVersion a) (hb : IsVersion b)
    (h : versionOf a = versionOf b) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | (revert h; decide)

theorem versionOf_46 {a : Nat} (ha : IsVersion a) : versionOf a = 4 ∨ versionOf a = 6 := by
  rcases ha with rfl | rfl <;> decide

/-- `summarizeGt` is `SumGt` for two addresses or interfaces of one version. -/
theorem summarizeGt_iff (f l : Operand) (hf : OpWf f) (hl : OpWf l) (haf : isAddrLike f = true)
    (hal : isAddrLike l = true) (hv : versionOf f.bits = versionOf l.bits) :
    summarizeGt f l = true ↔ SumGt f l := by
  cases f with
  | net n => simp [isAddrLike] at haf
  | other t => simp [isAddrLike] at haf
  | addr b x sx =>
    cases l with
    | net n => simp [isAddrLike] at hal
    | other t => simp [isAddrLike] at hal
    | addr b' y sy =>
      have hbb : b = b' := vInj hf.1 hl.1 hv
      subst hbb
      rw [show summarizeGt (.addr b x sx) (.addr b y sy) = addrGt b x sx y sy from rfl,
        addrGt_iff]
      simp only [SumGt]
      have h6 : versionOf b = 6 ↔ b = 128 := by rcases hf.1 with rfl | rfl <;> decide
      rw [h6]
    | iface b' y sy py => simp [summarizeGt, ifaceLtOp, SumGt]
  | iface b x sx px =>
    cases l with
    | net n => simp [isAddrLike] at hal
    | other t => simp [isAddrLike] at hal
    | addr b' y sy => simp [summarizeGt, ifaceLtOp, ifaceEqOp, SumGt]
    | iface b' y sy py =>
      have hbb : b = b' := vInj hf.1 hl.1 hv
      subst hbb
      have h6 : versionOf b = 6 ↔ b = 128 := by rcases hf.1 with rfl | rfl <;> decide
      have hc := order_core b (ifaceNet b x sx px).addr (ifaceNet b y sy py).addr px py x y
        (ifaceNet b x sx px).scope (ifaceNet b y sy py).scope sx sy hf.2.2.1 hl.2.2.1
      rw [h6] at hc
      have hc' : (ifaceLt b x sx px y sy py || ifaceEq b x sx px y sy py) = true ↔ _ := hc
      have hg : summarizeGt (.iface b x sx px) (.iface b y sy py) =
          !(ifaceLt b x sx px y sy py || ifaceEq b x sx px y sy py) := by
        simp only [summarizeGt, ifaceLtOp, ifaceEqOp, Bool.not_or]
      rw [hg, Bool.not_eq_true', ← Bool.not_eq_true, hc']
      rfl

theorem addrLike_facts (o : Operand) (h : OpWf o) (ha : isAddrLike o = true) :
    IsVersion o.bits ∧ o.ip < 2 ^ o.bits := by
  cases o with
  | addr b ip sc => exact ⟨h.1, h.2.1⟩
  | iface b ip sc p => exact ⟨h.1, h.2.1⟩
  | net n => simp [isAddrLike] at ha
  | other t => simp [isAddrLike] at ha

theorem summarizeGen_same (f l : Operand) (haf : isAddrLike f = true) (hal : isAddrLike l = true)
    (hv : versionOf f.bits = versionOf l.bits) (h46 : versionOf f.bits = 4 ∨ versionOf f.bits = 6) :
    summarizeGen f l =
      if summarizeGt f l = true then ([], some (.valueError "last IP address must be greater than first"))
      else sumLoopRun f.bits l.ip (l.ip - f.ip + 2) f.ip := by
  unfold summarizeGen
  rw [haf, hal]
  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg (fun h => h hv), if_pos h46]

theorem summarizeGenSpec_proven : SummarizeGenSpec := by
  intro f l hf hl
  refine ⟨fun h => ?_, fun haf hal hv => ?_, fun haf hal hv hg => ?_, fun haf hal hv hg hle => ?_,
    fun haf hal hv hg hlt => ?_⟩
  · have h' : (isAddrLike f && isAddrLike l) = false := by
      rcases h with h | h <;> simp [h]
    unfold summarizeGen
    rw [h']
    rfl
  · unfold summarizeGen
    rw [haf, hal]
    simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [if_pos hv, versionMismatch_text f l hf hl]
  · have hgt : summarizeGt f l = true := (summarizeGt_iff f l hf hl haf hal hv).mpr hg
    obtain ⟨hvf, -⟩ := addrLike_facts f hf haf
    rw [summarizeGen_same f l haf hal hv (versionOf_46 hvf), if_pos hgt]
  · have hgt : summarizeGt f l = false := by
      rw [Bool.eq_false_iff]; exact fun e => hg ((summarizeGt_iff f l hf hl haf hal hv).mp e)
    obtain ⟨hvf, hipf⟩ := addrLike_facts f hf haf
    obtain ⟨hvl, hipl⟩ := addrLike_facts l hl hal
    have hbb : f.bits = l.bits := vInj hvf hvl hv
    obtain ⟨nets, hn, hval, hgr⟩ := summarizeLoop_spec f.bits l.ip (by rw [hbb]; exact hipl)
      (l.ip - f.ip + 2) f.ip (by omega) (by omega)
    refine ⟨nets, ?_, hval, hgr⟩
    rw [summarizeGen_same f l haf hal hv (versionOf_46 hvf), hgt]
    exact sumLoopRun_of_ok _ _ _ _ _ hn
  · have hgt : summarizeGt f l = false := by
      rw [Bool.eq_false_iff]; exact fun e => hg ((summarizeGt_iff f l hf hl haf hal hv).mp e)
    obtain ⟨hvf, -⟩ := addrLike_facts f hf haf
    rw [summarizeGen_same f l haf hal hv (versionOf_46 hvf), hgt]
    rw [show l.ip - f.ip + 2 = 1 + 1 by omega, sumLoopRun]
    simp [show ¬ f.ip ≤ l.ip by omega]

/-- `summarize_address_range` docstring, ipaddress.py:198-221, read as a function of the two
addresses' integers, which is all the loop uses (:240-241): for two addresses of one version with
`int(first) <= int(last)` the run ends normally. Refuted:
`summarize_address_range(IPv6Address('::1%a'), IPv6Address('::1'))` raises
`ValueError('last IP address must be greater than first')` at the first `next()`, because
`::1%a > ::1` is `True` (`not a < b and a != b`), and so is `::1 > ::1%a`. Upstream: gh-151769
(open), the scope-blind ordering. -/
def SummarizeScopeBlind : Prop :=
  ∀ (bits first last : Nat) (sf sl : Option String), IsVersion bits → first ≤ last → last < 2 ^ bits →
    ∃ nets, summarizeGen (.addr bits first sf) (.addr bits last sl) = (nets, none)

theorem summarizeScopeBlind_refuted : ¬ SummarizeScopeBlind := by
  intro h
  obtain ⟨nets, hn⟩ := h 128 1 1 (some "a") none (Or.inr rfl) (Nat.le_refl _) (by decide)
  have hv := (summarizeGenSpec_proven (.addr 128 1 (some "a")) (.addr 128 1 none)
    ⟨Or.inr rfl, by decide, by decide⟩ ⟨Or.inr rfl, by decide, by decide⟩).2.2.1 rfl rfl rfl
    (Or.inr ⟨rfl, rfl, by decide⟩)
  rw [hv] at hn
  cases hn

end PyLean.Ipaddress
