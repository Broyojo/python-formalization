import PyLean.CoreLibs.Cwx.Model

/-! The options -W and -X in sys, for C code. Python/sysmodule.c:3156-3369, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Syo
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

/-- The exception that is set, and the rest: the dict of sys, lists, dicts, and the two lists of before the start -/
structure St (S : Type) where
  exc : Option Err
  out : S
/-- What is outside. A wide string is its list of numbers without the NUL at its end. -/
structure World (O S : Type) where
  /-- PySys_GetOptionalAttr(name): `none` when sys has none; sys_set_object(name, value) -/
  lookup : T → S → Except Err (Option O) × S
  store : T → O → S → Except Err Unit × S
  /-- PyList_Check(), PyDict_Check(): subclasses count -/
  isList : O → Bool
  isDict : O → Bool
  newList : S → Except Err O × S
  newDict : S → Except Err O × S
  /-- PyList_Append(list, item), PyList_GET_SIZE(), PyList_SetSlice(list, 0, size, NULL), which empties the list and, as it is the whole list, gives 0 (Objects/listobject.c:1010-1017) -/
  append : O → O → S → Except Err Unit × S
  size : O → S → Nat
  empty : O → S → S
  /-- PyUnicode_FromWideChar(), PyDict_SetItem(dict, key, value), True -/
  wide : List Nat → S → Except Err O × S
  setItem : O → O → O → S → Except Err Unit × S
  true_ : O
  /-- The lists of before the start, for -W and for -X: _append_preinit_entry(), _clear_preinit_entries() -/
  keepWarn : List Nat → S → S
  keepX : List Nat → S → S
  dropWarn : S → S

section
variable {O S : Type} (W : World O S)
/-- get_warnoptions() (:3157-3186): the list, or NULL with an exception -/
def freshWarn_ (s : St S) : Option O × St S := match W.newList s.out with
  | (.error e, x) => (none, ⟨some e, x⟩)
  | (.ok l, x) => match W.store (cs "warnoptions") l x with
    | (.error e, x) => (none, ⟨some e, x⟩)
    | (.ok _, x) => (some l, ⟨s.exc, x⟩)
def getWarn_ (s : St S) : Option O × St S := match W.lookup (cs "warnoptions") s.out with
  | (.error e, x) => (none, ⟨some e, x⟩)
  | (.ok none, x) => freshWarn_ W ⟨s.exc, x⟩
  | (.ok (some o), x) => if W.isList o = false then freshWarn_ W ⟨s.exc, x⟩ else (some o, ⟨s.exc, x⟩)
/-- PySys_ResetWarnOptions() (:3188-3206); `thread`: there is a thread state. -/
def reset_ (thread : Bool) (s : St S) : St S :=
  if thread = false then ⟨s.exc, W.dropWarn s.out⟩ else match W.lookup (cs "warnoptions") s.out with
  | (.error _, x) => ⟨none, x⟩
  | (.ok none, x) => ⟨s.exc, x⟩
  | (.ok (some o), x) => if W.isList o = true then ⟨s.exc, W.empty o x⟩ else ⟨s.exc, x⟩
/-- _PySys_AddWarnOptionWithError() (:3208-3222) -/
def addWarnErr_ (option : O) (s : St S) : Int × St S := match getWarn_ W s with
  | (none, s) => (-1, s)
  | (some l, s) => match W.append l option s.out with
    | (.error e, x) => (-1, ⟨some e, x⟩)
    | (.ok _, x) => (0, ⟨s.exc, x⟩)
/-- PySys_AddWarnOptionUnicode() (:3224-3235) -/
def addWarnUnicode_ (option : O) (s : St S) : St S := let r := addWarnErr_ W option s; if r.1 < 0 then ⟨none, r.2.out⟩ else r.2
/-- PySys_AddWarnOption() (:3237-3255) -/
def addWarn_ (thread : Bool) (t : List Nat) (s : St S) : St S :=
  if thread = false then ⟨s.exc, W.keepWarn t s.out⟩ else match W.wide t s.out with
  | (.error e, x) => ⟨some e, x⟩
  | (.ok u, x) => addWarnUnicode_ W u ⟨s.exc, x⟩
/-- PySys_HasWarnOptions() (:3257-3270) -/
def hasWarn_ (s : St S) : Int × St S := match W.lookup (cs "warnoptions") s.out with
  | (.error _, x) => (0, ⟨none, x⟩)
  | (.ok none, x) => (0, ⟨s.exc, x⟩)
  | (.ok (some o), x) => (if W.isList o = true ∧ W.size o x > 0 then 1 else 0, ⟨s.exc, x⟩)
/-- get_xoptions() (:3272-3301) -/
def freshX_ (s : St S) : Option O × St S := match W.newDict s.out with
  | (.error e, x) => (none, ⟨some e, x⟩)
  | (.ok d, x) => match W.store (cs "_xoptions") d x with
    | (.error e, x) => (none, ⟨some e, x⟩)
    | (.ok _, x) => (some d, ⟨s.exc, x⟩)
def getX_ (s : St S) : Option O × St S := match W.lookup (cs "_xoptions") s.out with
  | (.error e, x) => (none, ⟨some e, x⟩)
  | (.ok none, x) => freshX_ W ⟨s.exc, x⟩
  | (.ok (some o), x) => if W.isDict o = false then freshX_ W ⟨s.exc, x⟩ else (some o, ⟨s.exc, x⟩)
/-- _PySys_AddXOptionWithError() (:3303-3345). wcschr(s, '=') is the first '=' (61). -/
def putX_ (opts name value : O) (s : St S) : Int × St S := match W.setItem opts name value s.out with
  | (.error e, x) => (-1, ⟨some e, x⟩)
  | (.ok _, x) => (0, ⟨s.exc, x⟩)
def addXErr_ (t : List Nat) (s : St S) : Int × St S := match getX_ W s with
  | (none, s) => (-1, s)
  | (some opts, s) => match t.dropWhile (· ≠ 61) with
    | [] => match W.wide t s.out with
      | (.error e, x) => (-1, ⟨some e, x⟩)
      | (.ok name, x) => putX_ W opts name W.true_ ⟨s.exc, x⟩
    | _ :: rest => match W.wide (t.takeWhile (· ≠ 61)) s.out with
      | (.error e, x) => (-1, ⟨some e, x⟩)
      | (.ok name, x) => match W.wide rest x with
        | (.error e, x) => (-1, ⟨some e, x⟩)
        | (.ok value, x) => putX_ W opts name value ⟨s.exc, x⟩
/-- PySys_AddXOption() (:3347-3360) -/
def addX_ (thread : Bool) (t : List Nat) (s : St S) : St S :=
  if thread = false then ⟨s.exc, W.keepX t s.out⟩ else let r := addXErr_ W t s; if r.1 < 0 then ⟨none, r.2.out⟩ else r.2
/-- PySys_GetXOptions() (:3362-3369) -/
def getXPublic_ (s : St S) : Option O × St S := getX_ W s
end
end PyLean.CoreLibs.Syo
