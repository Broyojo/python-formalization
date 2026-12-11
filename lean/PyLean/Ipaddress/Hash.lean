import PyLean.Ipaddress.AddrOps
import PyLean.Ipaddress.Compare

/-!
`__hash__` of addresses, interfaces and networks, CPython 3.15.2 `Lib/ipaddress.py`:
`_BaseAddress.__hash__` (:604-605, `hash(hex(int(self._ip)))`, which only `IPv4Address` keeps),
`IPv6Address.__hash__` (:2006-2007, `hash((self._ip, self._scope_id))`), `_BaseNetwork.__hash__`
(:728-729, `hash((int(self.network_address), int(self.netmask)))`), `IPv4Interface.__hash__`
(:1455-1456) and `IPv6Interface.__hash__` (:2249-2250), both
`hash((self._ip, self._prefixlen, int(self.network.network_address)))`.

`hash()` of a str is randomized per process (`PYTHONHASHSEED`), so the hash function is a parameter
`hf` on the hashed value (`HKey`): the model pins what is hashed, and the theorem holds for every
hash function. `==` is the operator: when the right operand's class is a proper subclass of the left
one's that overrides `__eq__` (an interface against an address of its version) its reflected
`__eq__` is tried first (Objects/object.c `do_richcompare`), and two `NotImplemented` fall back to
identity, false for two distinct objects.
-/

namespace PyLean.Ipaddress

open PyLean

/-- The values these methods hash: an int, a str, `None`, or a tuple of them. -/
inductive HKey where
  | int (n : Nat)
  | str (s : List Char)
  | none
  | tup (l : List HKey)

/-- `hex(n)` for `n >= 0`: `0x` and the lower-case hex digits. -/
def hexText (n : Nat) : List Char := '0' :: 'x' :: Nat.toDigits 16 n

def scopeKey : Option String → HKey
  | some s => .str s.toList
  | none => .none

/-- What `__hash__` hashes, for an address, interface or network (`Operand`). -/
def hashKey : Operand → HKey
  | .addr bits ip sc => if bits = 32 then .str (hexText ip) else .tup [.int ip, scopeKey sc]
  | .iface bits ip sc p => .tup [.int ip, .int p, .int (ifaceNet bits ip sc p).addr]
  | .net n => .tup [.int n.addr, .int n.netmask]
  | .other _ => .none

/-- `hash(self)` with the interpreter's hash function `hf`. -/
def hashOf (hf : HKey → Int) (o : Operand) : Int := hf (hashKey o)

/-- The `__eq__` method of an operand's class: `IPv4Address`/`IPv6Address` (`addrEqOp`),
the interfaces (`ifaceEqFull`), the networks (`netEqOp`). -/
def methEq (a b : Operand) : Py (Option Bool) :=
  match a with
  | .addr bits ip sc => addrEqOp bits ip sc b
  | .iface bits ip sc p => ifaceEqFull bits ip sc p b
  | .net n => netEqOp n b
  | .other _ => .ok none

/-- `type(b)` is a proper subclass of `type(a)`: an interface against an address of its version. -/
def properSub (b a : Operand) : Bool :=
  match b, a with
  | .iface bb _ _ _, .addr ba _ _ => bb == ba
  | _, _ => false

/-- `a == b` for two distinct objects: the reflected method first when `properSub b a`, a
`NotImplemented` passes to the other side, and two give identity, `False`. -/
def pyEq (a b : Operand) : Py Bool :=
  let (m1, m2) := if properSub b a then (methEq b a, methEq a b) else (methEq a b, methEq b a)
  match m1 with
  | .error e => .error e
  | .ok (some r) => .ok r
  | .ok none =>
    match m2 with
    | .error e => .error e
    | .ok (some r) => .ok r
    | .ok none => .ok false

/-- The objects the constructors build: an IPv4 or IPv6 address (no scope id for IPv4), an interface
of prefix length up to `max_prefixlen`, a network with a valid prefix length. -/
def ObjOk : Operand → Prop
  | .addr bits _ sc => IsVersion bits ∧ (bits = 32 → sc = none)
  | .iface bits _ sc p => IsVersion bits ∧ (bits = 32 → sc = none) ∧ p ≤ bits
  | .net n => IsVersion n.bits ∧ n.prefixlen ≤ n.bits
  | .other _ => False

/-- `__hash__` of every address, interface and network (Python's rule, `object.__hash__` docs: "The
only required property is that objects which compare equal have the same hash value"), for every
hash function: the hashed value is `hex(_ip)` for an IPv4 address, `(_ip, _scope_id)` for an IPv6
address, `(_ip, _prefixlen, network address)` for an interface and `(network address, netmask)`
for a network (`hashKey`, conjuncts 1-4); and for every two such objects (either version, any
scope ids), `a == b` gives `True` only when they hash alike. An address and an interface never
compare equal (the interface's `__eq__` answers first and finds no `network` on the address). -/
def HashSpec : Prop :=
  ∀ hf : HKey → Int,
    (∀ ip, hashOf hf (.addr 32 ip none) = hf (.str (hexText ip))) ∧
    (∀ ip sc, hashOf hf (.addr 128 ip sc) = hf (.tup [.int ip, scopeKey sc])) ∧
    (∀ bits ip sc p, hashOf hf (.iface bits ip sc p) =
      hf (.tup [.int ip, .int p, .int (ip &&& ipIntFromPrefix bits p)])) ∧
    (∀ n, hashOf hf (.net n) = hf (.tup [.int n.addr, .int (ipIntFromPrefix n.bits n.prefixlen)])) ∧
    ∀ a b, ObjOk a → ObjOk b → pyEq a b = .ok true → hashOf hf a = hashOf hf b

theorem versionOf_eq {a b : Nat} (ha : IsVersion a) (hb : IsVersion b) (h : versionOf a = versionOf b) :
    a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [versionOf]

theorem addrEqOp_some (b1 x : Nat) (s1 : Option String) (o : Operand)
    (ho : (∃ b y s, o = .addr b y s) ∨ ∃ b y s p, o = .iface b y s p) :
    ∃ v, addrEqOp b1 x s1 o = .ok (some v) := by
  rcases ho with ⟨b, y, s, rfl⟩ | ⟨b, y, s, p, rfl⟩ <;>
  · simp only [addrEqOp]
    split
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem addrEqOp_ver (b1 x : Nat) (s1 : Option String) (o : Operand) (b : Nat)
    (ho : (∃ y s, o = .addr b y s) ∨ ∃ y s p, o = .iface b y s p) (hv : versionOf b1 ≠ versionOf b) :
    addrEqOp b1 x s1 o = .ok (some false) := by
  have hv' : (versionOf b1 == versionOf b) = false := by simp [hv]
  rcases ho with ⟨y, s, rfl⟩ | ⟨y, s, p, rfl⟩ <;> simp [addrEqOp, hv']

theorem ifaceEq_addr (b1 x : Nat) (s1 : Option String) (p1 b y : Nat) (s : Option String) :
    ifaceEqFull b1 x s1 p1 (.addr b y s) = .ok (some false) := by
  obtain ⟨v, hv⟩ := addrEqOp_some b1 x s1 (.addr b y s) (Or.inl ⟨b, y, s, rfl⟩)
  simp only [ifaceEqFull, hv, bind, Except.bind, pure, Except.pure]
  cases v <;> rfl

theorem pyEq_false_of (a b : Operand) (h1 : (if properSub b a then methEq b a else methEq a b) = .ok (some false)) :
    pyEq a b = .ok false := by
  unfold pyEq
  by_cases hp : properSub b a = true
  · rw [if_pos hp] at h1; simp only [hp, ↓reduceIte, h1]
  · rw [if_neg hp] at h1; simp only [hp, Bool.false_eq_true, ↓reduceIte, h1]

theorem pyEq_none_none (a b : Operand) (h0 : properSub b a = false) (h1 : methEq a b = .ok none)
    (h2 : methEq b a = .ok none ∨ methEq b a = .ok (some false)) : pyEq a b = .ok false := by
  unfold pyEq
  simp only [h0, Bool.false_eq_true, ↓reduceIte, h1]
  rcases h2 with h2 | h2 <;> simp only [h2]

theorem netEqOp_ao (n : Net) (o : Operand) (ho : (∃ b y s, o = .addr b y s) ∨ ∃ b y s p, o = .iface b y s p) :
    netEqOp n o = .ok none ∨ netEqOp n o = .ok (some false) := by
  rcases ho with ⟨b, y, s, rfl⟩ | ⟨b, y, s, p, rfl⟩ <;>
  · simp only [netEqOp]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem key_of_eq (a b : Operand) (ha : ObjOk a) (hb : ObjOk b) (h : pyEq a b = .ok true) :
    hashKey a = hashKey b := by
  cases a with
  | other _ => exact absurd ha id
  | addr b1 x s1 =>
    cases b with
    | other _ => exact absurd hb id
    | addr b2 y s2 =>
      obtain ⟨v, hv⟩ := addrEqOp_some b1 x s1 (.addr b2 y s2) (Or.inl ⟨_, _, _, rfl⟩)
      have hp : pyEq (.addr b1 x s1) (.addr b2 y s2) = .ok v := by
        simp [pyEq, properSub, methEq, hv]
      rw [hp] at h; cases h
      simp only [addrEqOp] at hv
      have hvb := versionOf_eq ha.1 hb.1
      split at hv
      · split at hv
        · cases hv
        · simp at hv
          rename_i h6 hbase
          simp at hbase
          obtain ⟨rfl, hver⟩ := hbase
          obtain rfl := hvb hver
          simp [hashKey, versionOf] at h6 ⊢
          rcases ha.1 with rfl | rfl
          · simp at h6
          · simp [hv]
      · simp at hv
        obtain ⟨rfl, hver⟩ := hv
        obtain rfl := hvb hver
        rcases ha.1 with rfl | rfl
        · rw [ha.2 rfl, hb.2 rfl]
        · rename_i h6; simp [versionOf] at h6
    | iface b2 y s2 p2 =>
      by_cases e : b2 = b1
      · subst e
        have := pyEq_false_of (.addr b2 x s1) (.iface b2 y s2 p2) (by
          simp only [properSub, beq_self_eq_true, ↓reduceIte, methEq]; exact ifaceEq_addr _ _ _ _ _ _ _)
        rw [this] at h; cases h
      · have hv : versionOf b1 ≠ versionOf b2 := fun h' => e (versionOf_eq ha.1 hb.1 h').symm
        have := pyEq_false_of (.addr b1 x s1) (.iface b2 y s2 p2) (by
          have e' : (b2 == b1) = false := by simp [e]
          simp only [properSub, e', Bool.false_eq_true, ↓reduceIte, methEq]
          exact addrEqOp_ver _ _ _ _ b2 (Or.inr ⟨_, _, _, rfl⟩) hv)
        rw [this] at h; cases h
    | net n =>
      have := pyEq_none_none (.addr b1 x s1) (.net n) rfl rfl
        (netEqOp_ao n (.addr b1 x s1) (Or.inl ⟨b1, x, s1, rfl⟩))
      rw [this] at h; cases h
  | iface b1 x s1 p1 =>
    cases b with
    | other _ => exact absurd hb id
    | addr b2 y s2 =>
      have := pyEq_false_of (.iface b1 x s1 p1) (.addr b2 y s2) (by
        simp only [properSub, Bool.false_eq_true, ↓reduceIte, methEq]; exact ifaceEq_addr _ _ _ _ _ _ _)
      rw [this] at h; cases h
    | iface b2 y s2 p2 =>
      obtain ⟨v, hv⟩ := addrEqOp_some b1 x s1 (.iface b2 y s2 p2) (Or.inr ⟨_, _, _, _, rfl⟩)
      have hvb := versionOf_eq ha.1 hb.1
      cases v with
      | false =>
        have := pyEq_false_of (.iface b1 x s1 p1) (.iface b2 y s2 p2) (by
          simp only [properSub, Bool.false_eq_true, ↓reduceIte, methEq, ifaceEqFull, hv, bind,
            Except.bind, pure, Except.pure])
        rw [this] at h; cases h
      | true =>
        have hp : pyEq (.iface b1 x s1 p1) (.iface b2 y s2 p2) =
            .ok (netEq (ifaceNet b1 x s1 p1) (ifaceNet b2 y s2 p2)) := by
          simp [pyEq, properSub, methEq, ifaceEqFull, hv, bind, Except.bind, pure, Except.pure]
        rw [hp] at h
        simp only [Except.ok.injEq] at h
        have hxy : x = y := by
          simp only [addrEqOp] at hv
          split at hv
          · split at hv
            · cases hv
            · rename_i hbase; simp at hbase; exact hbase.1
          · simp at hv; exact hv.1
        subst hxy
        simp only [netEq, ifaceNet, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hver, -⟩, hm⟩ := h
        obtain rfl := hvb hver
        have hpq : p1 = p2 := ipIntFromPrefix_inj ha.2.2 hb.2.2 (by simpa [Net.netmask] using hm)
        subst hpq
        rfl
    | net n =>
      have h1 : methEq (.iface b1 x s1 p1) (.net n) = .ok none := by
        simp [methEq, ifaceEqFull, addrEqOp, bind, Except.bind, pure, Except.pure]
      have := pyEq_none_none (.iface b1 x s1 p1) (.net n) rfl h1
        (netEqOp_ao n (.iface b1 x s1 p1) (Or.inr ⟨b1, x, s1, p1, rfl⟩))
      rw [this] at h; cases h
  | net n =>
    cases b with
    | other _ => exact absurd hb id
    | addr b2 y s2 =>
      have h2 : addrEqOp b2 y s2 (.net n) = .ok none := rfl
      unfold pyEq at h
      simp only [properSub, Bool.false_eq_true, ↓reduceIte, methEq, h2] at h
      rcases netEqOp_ao n _ (Or.inl ⟨b2, y, s2, rfl⟩) with h1 | h1 <;> simp [h1] at h
    | iface b2 y s2 p2 =>
      have h2 : ifaceEqFull b2 y s2 p2 (.net n) = .ok none := by
        simp [ifaceEqFull, addrEqOp, bind, Except.bind, pure, Except.pure]
      unfold pyEq at h
      simp only [properSub, Bool.false_eq_true, ↓reduceIte, methEq, h2] at h
      rcases netEqOp_ao n _ (Or.inr ⟨b2, y, s2, p2, rfl⟩) with h1 | h1 <;> simp [h1] at h
    | net m =>
      simp [pyEq, properSub, methEq, netEqOp, netEq] at h
      obtain ⟨⟨hv, ha'⟩, hm⟩ := h
      have hb' := versionOf_eq ha.1 hb.1 hv
      have hxy : n.addr = m.addr := by
        simp only [addrEq] at ha'
        split at ha'
        · cases ha'
        · rename_i hb2; simpa using hb2
      show HKey.tup [.int n.addr, .int n.netmask] = HKey.tup [.int m.addr, .int m.netmask]
      rw [hxy, hm]

theorem hashSpec_proven : HashSpec := by
  intro hf
  refine ⟨fun ip => rfl, fun ip sc => rfl, fun bits ip sc p => rfl, fun n => rfl,
    fun a b ha hb h => ?_⟩
  simp only [hashOf, key_of_eq a b ha hb h]

end PyLean.Ipaddress
