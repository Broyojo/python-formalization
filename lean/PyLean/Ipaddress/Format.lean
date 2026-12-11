import PyLean.Ipaddress.SummarizeGen
import PyLean.UnicodeObj.FormatSpec

/-!
`_BaseAddress.__format__` (Lib/ipaddress.py:613-660), `get_mixed_type_key` (:355-377) with
`_BaseAddress._get_address_key` (:607-608) and `_BaseNetwork._get_networks_key` (:911-919), and the
`_BaseNetwork._address_class` property (:776-782), CPython 3.15.2.

`format(str(self), fmt)` and `format(int(self), spec)` are `str.__format__` and `int.__format__`,
modelled in `PyLean.UnicodeObj.FormatSpec` (`formatStrAdvanced`, `formatLongAdvanced`) on code
points; the texts here are code points too.
-/

namespace PyLean.Ipaddress

open PyLean

/-! ## `__format__` -/

/-- Is `c` one of `xbnX`, the class `[xbnX]` of `_address_fmt_re` (:634)? -/
def isFmtBase (c : Char) : Bool := c == 'x' || c == 'b' || c == 'n' || c == 'X'

/-- `_address_fmt_re.fullmatch(fmt)`, `re.compile('(#?)(_?)([xbnX])')` (:631-636): the groups
`alternate`, `grouping` and `fmt_base` of a match, as two flags and the base character. The
pattern matches exactly the four shapes below; `fullmatch` refuses anything longer or shorter. -/
def fmtMatch : List Char → Option (Bool × Bool × Char)
  | [c] => if isFmtBase c then some (false, false, c) else none
  | ['#', c] => if isFmtBase c then some (true, false, c) else none
  | ['_', c] => if isFmtBase c then some (false, true, c) else none
  | ['#', '_', c] => if isFmtBase c then some (true, true, c) else none
  | _ => none

/-- The spec `__format__` builds for `int.__format__` (:640-660): `fmt_base` with `n` resolved by
version (:643-647), `padlen` from `max_prefixlen` (:649-652), plus `padlen // 4 - 1` for the
grouping (:654-655) and 2 for the alternate form (:657-658), then
`f'{alternate}0{padlen}{grouping}{fmt_base}'` (:660). -/
def intSpec (bits : Nat) (alternate grouping : Bool) (base : Char) : List Char :=
  let fmtBase := if base = 'n' then (if versionOf bits = 4 then 'b' else 'x') else base
  let padlen := if fmtBase = 'b' then bits else bits / 4
  let padlen := if grouping then padlen + padlen / 4 - 1 else padlen
  let padlen := if alternate then padlen + 2 else padlen
  (if alternate then ['#'] else []) ++ '0' :: (Nat.toDigits 10 padlen ++
    (if grouping then ['_'] else []) ++ [fmtBase])

/-- `format(self, fmt)` for an address or an interface (which inherits the method),
`_BaseAddress.__format__`, ipaddress.py:613-660, on code points:

* :627-628, an empty `fmt` or one ending in `s`: `format(str(self), fmt)`, the whole spec handed to
  `str.__format__`;
* :631-638, otherwise `_address_fmt_re.fullmatch(fmt)`; no match goes to `super().__format__(fmt)`,
  `object.__format__` (Objects/typeobject.c:8501-8513), which refuses every non-empty spec with
  `TypeError('unsupported format string passed to <type name>.__format__')`;
* :640-660, a match builds the spec `intSpec` and returns `format(int(self), spec)`.
`int.__format__` never takes the float branch (`none`) for the types `b`, `x` and `X`. -/
def addrFormat (o : Operand) (fmt : List Nat) : Py UnicodeObj.Str := do
  if fmt.isEmpty || fmt.getLast? == some 115 then
    let s ← opStr o
    UnicodeObj.formatStrAdvanced (s.map Char.toNat) fmt
  else
    match fmtMatch (fmt.map Char.ofNat) with
    | none => throw (.typeError s!"unsupported format string passed to {tpNameOf o}.__format__")
    | some (alternate, grouping, base) =>
      let r ← UnicodeObj.formatLongAdvanced o.ip "int" ((intSpec o.bits alternate grouping base).map Char.toNat) []
      match r with
      | some t => .ok t
      | none => .ok []

/-! ## `get_mixed_type_key` -/

/-- An item of a key tuple: an int, an address object (`max_prefixlen`, `_ip`, scope id), or the
argument object itself (`self`, the same object, not a copy). -/
inductive KeyItem where
  | int (n : Nat)
  | addr (bits ip : Nat) (scope : Option String)
  | self
  deriving Repr, DecidableEq

/-- What `get_mixed_type_key` returns: a tuple or `NotImplemented`. -/
inductive MixedKey where
  | tup (items : List KeyItem)
  | notImplemented
  deriving Repr, DecidableEq

/-- `self._get_address_key()`, ipaddress.py:607-608: `(self.version, self)`. -/
def getAddressKey (bits : Nat) : MixedKey := .tup [.int (versionOf bits), .self]

/-- `self._get_networks_key()`, ipaddress.py:911-919: `(self.version, self.network_address,
self.netmask)`; the network address carries the network's scope id, the netmask is an address built
from an int (no scope id). -/
def getNetworksKey (n : Net) : MixedKey :=
  .tup [.int (versionOf n.bits), .addr n.bits n.addr n.scope, .addr n.bits n.netmask none]

/-- `get_mixed_type_key(obj)`, ipaddress.py:355-377: a network (`isinstance(obj, _BaseNetwork)`,
:373-374) gives `obj._get_networks_key()`; an address or an interface (`_BaseAddress`, :375-376) gives
`obj._get_address_key()`; anything else `NotImplemented` (:377). -/
def getMixedTypeKey : Operand → MixedKey
  | .net n => getNetworksKey n
  | .addr b _ _ | .iface b _ _ _ => getAddressKey b
  | .other _ => .notImplemented

/-! ## `_BaseNetwork._address_class` -/

/-- `str(cls)` of a class whose metaclass is `type`, `type_repr` (Objects/typeobject.c:2434-2467):
`<class 'module.qualname'>` when `__module__` is a str other than `builtins`, else
`<class 'tp_name'>`. -/
def typeRepr (module : Option String) (qualname tpName : String) : List Char :=
  match module with
  | some m => if m ≠ "builtins" then s!"<class '{m}.{qualname}'>".toList else s!"<class '{tpName}'>".toList
  | none => s!"<class '{tpName}'>".toList

/-- `'%200s' % (x,)`: `str(x)` right-justified in a field of 200 characters (no truncation). -/
def pad200 (s : List Char) : List Char := List.replicate (200 - s.length) ' ' ++ s

/-- The getter of the `_BaseNetwork._address_class` property, ipaddress.py:776-782, for a receiver
whose class has `str()` `tyText`: `NotImplementedError('%200s has no associated address class' %
(type(self),))`. -/
def addressClassGetter (tyText : List Char) : Py Unit :=
  .error (.named "NotImplementedError" (String.ofList (pad200 tyText) ++ " has no associated address class"))

/-- A receiver of `self._address_class`: an `IPv4Network`, an `IPv6Network` (whose classes set the
class attribute `_address_class = IPv4Address` / `IPv6Address`, :1497, :2296, which `_PyType_Lookup`
finds before the base class's property), or an object of a class with `__module__` `module`,
`__qualname__` `qualname` and `tp_name` `tpName` whose MRO reaches `_BaseNetwork._address_class`
first (a `_BaseNetwork` subclass that sets none), or on which the getter is called directly
(`_BaseNetwork._address_class.fget(obj)`). -/
inductive NetRecv where
  | v4
  | v6
  | other (module : Option String) (qualname tpName : String)

/-- The address classes. -/
inductive AddrCls where
  | v4
  | v6
  deriving DecidableEq, Repr

/-- `self._address_class` for a receiver. -/
def addressClassOf : NetRecv → Py AddrCls
  | .v4 => .ok .v4
  | .v6 => .ok .v6
  | .other m q t => (addressClassGetter (typeRepr m q t)).map fun _ => .v4

end PyLean.Ipaddress
