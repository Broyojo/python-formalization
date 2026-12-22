import PyLean.UnicodeObj.ObjectWriterProps

/-!
`%T` in `PyUnicodeWriter_WriteSubstring` ("expect str, not %T", Objects/unicode_writer.c:396-398)
in `unicodeobj-writer-text`, and wrong namings it rejects.

`%T` prints `PyType_GetFullyQualifiedName` (Objects/unicodeobject.c:3049-3073,
Objects/typeobject.c:1693-1724): `__qualname__`, after `__module__` and a dot unless the module is
`builtins` or `__main__`, uncut (`GObj.fqName`, `TpN.full`). `WriterTextBy N` is `WriterText` with
the name shown by `N`; at `GObj.fqName` it is the registered statement (`writerTextBy_iff`). The
wrong namings:
* `GObj.tpName`: `tp_name` (`__name__`), what the model said before this fix (ObjectWriter.lean:212,
  ObjectWriterProps.lean:258);
* `gAlwaysMod`: `__module__` + "." + `__qualname__` even for `__main__` and `builtins`;
* `gModName`: `__module__` (dropped for `builtins`/`__main__`) + "." + `__name__`.

Witnesses, run on CPython 3.15.2 through ctypes (difftest slice `format`, `fmt_writer`, `sub` of an
object of a `PO_MODN` class): an instance of class `C` of module `pf_mod` gives
"expect str, not pf_mod.C" (`tp_name` would say `C`); class `Num` with qualname `Outer.Num` in
`__main__` gives "expect str, not Outer.Num" (`gAlwaysMod` says `__main__.Outer.Num`, `gModName`
says `Num`).
-/

namespace PyLean.UnicodeObj.WriterTpWrong

open PyLean PyLean.UnicodeObj

def gAlwaysMod : GObj → String
  | .user tp _ _ _ _ _ => tp.module ++ "." ++ tp.qualname
  | o => o.fqName

def gModName : GObj → String
  | .user tp _ _ _ _ _ =>
    if tp.module = "builtins" ∨ tp.module = "__main__" then tp.name else tp.module ++ "." ++ tp.name
  | o => o.fqName

/-- An instance of a class with no methods of interest, of type `tp`. -/
def inst (tp : TpN) : GObj := .user tp (fun _ => .ok .none) (.ok .none) (.ok .none) (fun _ => .ok .none) none

def wMod : GObj := inst { name := "C", module := "pf_mod" }
def wIn : GObj := inst { name := "Num", qualname := "Outer.Num" }

/-- `opText` with the type named by `N`. -/
def opTextBy (N : GObj → String) : WOp → Py Str
  | .char c =>
    if c > maxUnicode then .error (.valueError "character must be in range(0x110000)")
    else .ok [c]
  | .str o => strG reprFuel o
  | .repr none => .ok (lit "<NULL>")
  | .repr (some o) => reprG reprFuel o
  | .ascii b size => .ok (asciiBytes b size)
  | .ucs4 s size =>
    if size < 0 then .error (.valueError "size must be positive") else .ok (s.take size.toNat)
  | .wide s size =>
    match (sizedWide s size).find? (· > maxUnicode) with
    | some c => .error (wideError c)
    | none => .ok (sizedWide s size)
  | .sub o start stop =>
    match o with
    | .str s =>
      if start < 0 ∨ start > stop then .error (.valueError "invalid start argument")
      else if stop > s.length then .error (.valueError "invalid end argument")
      else .ok ((s.drop start.toNat).take (stop.toNat - start.toNat))
    | o => .error (.typeError s!"expect str, not {N o}")
  | .utf8 b size => utf8Decode (sizedBytes b size) .strict
  | .decode b size h true => (utf8DecodeStateful (sizedBytes b size) h).map (·.1)
  | .decode b size h false => utf8Decode (sizedBytes b size) h

def writtenBy (N : GObj → String) (op : WOp) : Str :=
  match opTextBy N op with
  | .ok s => s
  | .error _ => []

def WriterTextBy (N : GObj → String) : Prop := ∀ (w : UWriter) (ops : List WOp),
  (runOps w ops).1.text = w.text ++ ops.flatMap (writtenBy N) ∧
    (runOps w ops).2.map okShape = ops.map fun op => okShape (opTextBy N op)

theorem opTextBy_fq : opTextBy GObj.fqName = opText := by
  funext op
  cases op with
  | sub o a b => cases o <;> rfl
  | repr o => cases o <;> rfl
  | decode b size h c => cases c <;> rfl
  | _ => rfl

theorem writtenBy_fq : writtenBy GObj.fqName = written := by
  funext op
  simp only [writtenBy, written, opTextBy_fq]
  rfl

theorem writerTextBy_iff : WriterTextBy GObj.fqName ↔ WriterText := by
  unfold WriterTextBy WriterText
  rw [writtenBy_fq, opTextBy_fq]

theorem text_rejects_of (N : GObj → String) (o : GObj) (hs : ∀ t, o ≠ .str t)
    (hN : (s!"expect str, not {N o}" : String) ≠ s!"expect str, not {o.fqName}") : ¬WriterTextBy N := by
  intro h
  have h1 := (h {} [.sub o 0 0]).2
  have h2 := (writerText_proven {} [.sub o 0 0]).2
  rw [h1] at h2
  cases o with
  | str t => exact absurd rfl (hs t)
  | _ =>
    simp only [opTextBy, opText, List.map_cons, List.map_nil, okShape, Except.map, List.cons.injEq,
      Except.error.injEq, PyExc.typeError.injEq, and_true] at h2
    exact hN h2

/-- What the model of `unicodeobj-writer-text` said before this fix: the type by `tp_name`. False
on 3.15.2: `WriteSubstring` of an instance of `pf_mod.C` names `pf_mod.C`. -/
theorem writerText_firstReading_false : ¬WriterTextBy GObj.tpName :=
  text_rejects_of _ wMod (fun _ e => by cases e) (by decide +kernel)

theorem text_rejects :
    ¬WriterTextBy GObj.tpName ∧ ¬WriterTextBy gAlwaysMod ∧ ¬WriterTextBy gModName :=
  ⟨writerText_firstReading_false,
   text_rejects_of _ wIn (fun _ e => by cases e) (by decide +kernel),
   text_rejects_of _ wIn (fun _ e => by cases e) (by decide +kernel)⟩

end PyLean.UnicodeObj.WriterTpWrong
