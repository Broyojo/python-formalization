import PyLean.TextLibs.Rt.QnameWrong

/-! Two laws of `C14NWriterTarget` that are not true of CPython 3.15.2: an element that is written has a start tag, and the declarations of an element end with it (Lib/xml/etree/ElementTree.py:1914-1937, 2012-2023). -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- Object 4 is what has been written. -/
def put4 (t : T) : Mv V := fun s => match s.heap 4 "[]" with | some (.str u) => (.ok .none, { s with heap := s.heap.set 4 "[]" (.str (u ++ t)) }) | _ => (.error (.exc "unmodelled" []), s)
def pushO (a : String) (k : Nat) (v : V) : Mv V := do match ← attrV a (.obj k) with | .obj j => appendM j v | _ => unmodelled
def popO (k : Nat) : Mv V := withL k fun l => match l.getLast? with | some v => do let _ ← putV k (.lst l.dropLast); pure v | none => raise (bad "IndexError" (cs "pop from empty list"))
/-- `_start` for a name without namespace and no attributes: it writes the tag and adds a frame to `_preserve_space` and to `_ns_stack` (:1995-1999, 2010). `_qname` of such a name is the name. -/
def ceT (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "[]", [] => some newSetO
  | "_._start(_, _, _)", [.obj k, .str t, .dct [], _] => some do
      let _ ← put4 (60 :: t ++ [62]); let _ ← pushO "_preserve_space" k (.bool false); setV "_root_seen" (.obj k) (.bool true); pushO "_ns_stack" k (.lst [])
  | "_._qname(_)", [_, .str t] => some (pure (.tup [.str t, .str t, .str []]))
  | "_._write(_)", [_, .str t] => some (put4 t)
  | "_.pop()", [.obj k] => some (popO k)
  | _, _ => none
def ceE (n : String) (a : List V) : Mv Bool := match n, a with
  | "_ in _", [.str t, .lst l] => pure (l.any (isT t))
  | n, a => qnE n a
def ceN (n : String) (a : List V) : Mv Int := match n, a with
  | "len(_)", [.obj k] => fun s => match s.heap k "[]" with | some (.lst l) => (.ok l.length, s) | _ => (.error (.exc "unmodelled" []), s)
  | _, _ => unmodelled
abbrev Wce : World St V := vY (also ceT (also qnT base)) ceE [] ceN attrV twoOf
/-- A target with no text collected, nothing excluded, `aware` for `qname_aware_tags`, the declarations `N` of the input and the text `out` written -/
def ceSt (aware : Option (List T)) (D N : List Ns) (sp : List V) (out : T) : St := stOf [(0, "_ignored_depth", .int 0), (0, "_exclude_tags", .none), (0, "_data", .obj 5), (0, "_declared_ns_stack", .obj 1), (0, "_ns_stack", .obj 2), (0, "_preserve_space", .obj 3),
  (0, "_pending_start", .none), (0, "_root_seen", .bool false), (0, "_root_done", .bool false), (0, "_qname_aware_tags", match aware with | some l => .lst (l.map .str) | none => .none), (1, "[]", frV D), (2, "[]", frV N), (3, "[]", .lst sp), (4, "[]", .str out), (5, "[]", .lst [])]
/-- `start(tag, {})` and then `end(tag)` -/
def element (t : T) : Mv Unit := do Et.c14nStart Wce (.obj 0, .str t, .dct []); Et.c14nEnd Wce (.obj 0, .str t)
/-- An element without attributes and content whose name is in no namespace is written `<t></t>`. -/
def EmptyElement : Prop := ∀ (aware : Option (List T)) (D N : List Ns) (sp : List V) (out t : T), 58 ∉ t → t.head? ≠ some 123 →
  (element t (ceSt aware D N sp out)).2.heap 4 "[]" = some (.str (out ++ 60 :: t ++ 62 :: 60 :: 47 :: t ++ [62]))
/-- The declarations that hold behind an element are those that held before it: `start_ns(p, u)`, `start(tag, {})`, `end(tag)` leave the stack of declarations as it was. -/
def ScopeEnds : Prop := ∀ (aware : Option (List T)) (D N : List Ns) (sp : List V) (out t p u : T), N ≠ [] → 58 ∉ t → t.head? ≠ some 123 →
  ((do Et.c14nStartNs Wce (.obj 0, .str p, .str u); element t : Mv Unit) (ceSt aware D N sp out)).2.heap 2 "[]" = some (frV N)
local macro "no" h:term : term => `(absurd $h (by decide +kernel))
/-- `canonicalize('<a/>', qname_aware_tags=['a'])` is `</a>` -/
theorem emptyElement_refuted : ¬EmptyElement := fun h =>
  no (congrArg (Option.map enc) (h (some [cs "a"]) [[]] [[]] [.bool false] [] (cs "a") (by decide) (by decide)))
/-- Without `qname_aware_tags`: the declaration stands in the frame of the parent, where `end` leaves it. -/
theorem scopeEnds_refuted : ¬ScopeEnds := fun h =>
  no (congrArg (Option.map enc) (h none [[]] [[]] [.bool false] [] (cs "a") (cs "p") (cs "u") (by decide) (by decide) (by decide)))
/-- The world knows every step: without `qname_aware_tags` the element is written as the law says, and what the two counterexamples leave is this. -/
theorem canon_seen : (element (cs "a") (ceSt none [[]] [[]] [.bool false] [])).1.toOption = some () ∧ ((element (cs "a") (ceSt none [[]] [[]] [.bool false] [])).2.heap 4 "[]").map enc = some (enc (.str (cs "<a></a>"))) ∧
    ((element (cs "a") (ceSt (some [cs "a"]) [[]] [[]] [.bool false] [])).2.heap 4 "[]").map enc = some (enc (.str (cs "</a>"))) ∧
    (((do Et.c14nStartNs Wce (.obj 0, .str (cs "p"), .str (cs "u")); element (cs "a") : Mv Unit) (ceSt none [[]] [[]] [.bool false] [])).2.heap 2 "[]").map enc = some (enc (frV [[(cs "u", cs "p")]])) := by decide +kernel
end PyLean.TextLibs.Rt
