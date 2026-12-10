import PyLean.ImportSys.ResBase
import PyLean.ImportSys.ZipCodeProps

/-!
`zipimporter.__repr__`, `Lib/zipimport.py:234-235`, over arbitrary attribute values:

```
def __repr__(self):
    return f'<zipimporter object "{self.archive}{path_sep}{self.prefix}">'
```

The f-string compiles (3.15.2, checked with `dis`) to `LOAD_CONST '<zipimporter object "'`,
`LOAD_ATTR archive`, `FORMAT_SIMPLE`, `LOAD_GLOBAL path_sep`, `FORMAT_SIMPLE`, `LOAD_ATTR prefix`,
`FORMAT_SIMPLE`, `LOAD_CONST '">'`, `BUILD_STRING 5`. `archive` and `prefix` are ordinary
writable instance attributes (absent when `__init__` did not run) and `path_sep` is a writable
module global, so each of the three values is an arbitrary object, read by a fallible lookup.

`FORMAT_SIMPLE` (`Python/bytecodes.c:5883-5897`): an exact `str` is used as it is; any other
object goes through `PyObject_Format(v, NULL)` (`Objects/abstract.c:853-908`): an exact `int` is
`str(v)` (`:871-873`, which is what `int.__format__(v, '')` returns); otherwise
`type(v).__format__` is looked up and called with `''` (`:883-895`) and a result that is not a
`str` instance is `TypeError('%T.__format__() must return a str, not %T')` (`:897-902`). The
model folds the `int` fast path and the lookup into the callback `fmtCall` (a missing
`__format__` is that callback raising), and keeps the exact-`str` shortcut and the result check
explicit.
-/

namespace PyLean.ImportSys.Zip

open PyLean.ImportSys PyLean.ImportSys.CachePath PyLean.ImportSys.Rsrc

/-- A value an f-string field evaluates to: an exact `str` (by its text) or any other object. -/
inductive FVal (O : Type) where
  | exact (s : UStr)
  | obj (o : O)

/-- What a `__format__` call returned: a `str` instance (exact or a subclass; its text) or an
object that is not a `str`. -/
inductive FRes (O : Type) where
  | isStr (s : UStr)
  | notStr (r : O)

/-- The callbacks `__repr__` reaches, over state `S` and objects `O`. -/
structure ReprEnv (S O : Type) where
  /-- `self.archive` (`LOAD_ATTR`): may raise (`AttributeError` when absent, or a descriptor). -/
  archive : O → RE S Exc (FVal O)
  /-- `self.prefix`. -/
  prefixAttr : O → RE S Exc (FVal O)
  /-- `LOAD_GLOBAL path_sep` in `zipimport`'s globals (`NameError` when deleted). -/
  pathSep : RE S Exc (FVal O)
  /-- `type(o).__format__(o, spec)`, looked up and called. -/
  fmtCall : O → UStr → RE S Exc (FRes O)
  /-- `%T` of an object: its type's fully qualified name. -/
  qual : O → String

variable {S O : Type}

/-- `FORMAT_SIMPLE` with `PyObject_Format(v, NULL)`. -/
def fmtSimple (E : ReprEnv S O) : FVal O → RE S Exc UStr
  | .exact s => pure s
  | .obj o => do
    match ← E.fmtCall o [] with
    | .isStr s => pure s
    | .notStr r =>
      RE.raise (.typeError (E.qual o ++ ".__format__() must return a str, not " ++ E.qual r))

/-- `zipimporter.__repr__(self)`, `Lib/zipimport.py:234-235`, in bytecode order. -/
def zreprObj (E : ReprEnv S O) (self : O) : RE S Exc UStr := do
  let a ← E.archive self
  let sa ← fmtSimple E a
  let p ← E.pathSep
  let sp ← fmtSimple E p
  let b ← E.prefixAttr self
  let sb ← fmtSimple E b
  pure (u "<zipimporter object \"" ++ sa ++ sp ++ sb ++ u "\">")

/-- `zipimporter.__repr__()` over arbitrary attribute values. The body has no branch; its steps
(each fallible) are, in order: (i) read `self.archive`, (ii) format it, (iii) read the global
`path_sep`, (iv) format it, (v) read `self.prefix`, (vi) format it, then join. Formatting
(`FORMAT_SIMPLE`) has three outcomes: an exact `str` is itself with nothing called; otherwise
`__format__(v, '')` is called and either its exception propagates, or a `str` result is used, or a
non-`str` result is a `TypeError`. Clauses, for every environment, self and state:
1. (i) raising: that exception, in the state it left, and nothing else runs;
2. (ii) raising: likewise, with the state after (i) and (ii);
3. (iii) raising; 4. (iv) raising; 5. (v) raising; 6. (vi) raising: likewise;
7. all six succeed: the result is `<zipimporter object "` (code points `<`, ..., `"`), the
   archive's text, the separator's text, the prefix's text, `">`, in that order, with the state
   the six steps left;
8. formatting an exact `str` is the text itself and calls nothing;
9. formatting any other object `o` calls `__format__(o, '')` (empty spec) exactly once: its
   exception propagates; a `str` result `s` is `s`; a non-`str` result `r` is
   `TypeError(qual(o) + '.__format__() must return a str, not ' + qual(r))`;
10. with exact `str` attributes, as `__init__` stores them, and the default `path_sep = '/'`,
   every state is unchanged and the repr is `zrepr` of `ZipImp.lean`, which `ZReprRules` pins
   (exact text, injective per field, composed with `__init__`). -/
def ZReprObjRules : Prop :=
  ∀ (E : ReprEnv S O) (z : O) (s : S),
  (∀ s1 e, E.archive z s = (s1, .error e) → zreprObj E z s = (s1, .error e)) ∧
  (∀ s1 a s2 e, E.archive z s = (s1, .ok a) → fmtSimple E a s1 = (s2, .error e) →
    zreprObj E z s = (s2, .error e)) ∧
  (∀ s1 a s2 sa s3 e, E.archive z s = (s1, .ok a) → fmtSimple E a s1 = (s2, .ok sa) →
    E.pathSep s2 = (s3, .error e) → zreprObj E z s = (s3, .error e)) ∧
  (∀ s1 a s2 sa s3 p s4 e, E.archive z s = (s1, .ok a) → fmtSimple E a s1 = (s2, .ok sa) →
    E.pathSep s2 = (s3, .ok p) → fmtSimple E p s3 = (s4, .error e) →
    zreprObj E z s = (s4, .error e)) ∧
  (∀ s1 a s2 sa s3 p s4 sp s5 e, E.archive z s = (s1, .ok a) → fmtSimple E a s1 = (s2, .ok sa) →
    E.pathSep s2 = (s3, .ok p) → fmtSimple E p s3 = (s4, .ok sp) →
    E.prefixAttr z s4 = (s5, .error e) → zreprObj E z s = (s5, .error e)) ∧
  (∀ s1 a s2 sa s3 p s4 sp s5 b s6 e, E.archive z s = (s1, .ok a) →
    fmtSimple E a s1 = (s2, .ok sa) → E.pathSep s2 = (s3, .ok p) →
    fmtSimple E p s3 = (s4, .ok sp) → E.prefixAttr z s4 = (s5, .ok b) →
    fmtSimple E b s5 = (s6, .error e) → zreprObj E z s = (s6, .error e)) ∧
  (∀ s1 a s2 sa s3 p s4 sp s5 b s6 sb, E.archive z s = (s1, .ok a) →
    fmtSimple E a s1 = (s2, .ok sa) → E.pathSep s2 = (s3, .ok p) →
    fmtSimple E p s3 = (s4, .ok sp) → E.prefixAttr z s4 = (s5, .ok b) →
    fmtSimple E b s5 = (s6, .ok sb) →
    zreprObj E z s = (s6, .ok ([60] ++ u "zipimporter object " ++ [34] ++ sa ++ sp ++ sb ++
      [34, 62]))) ∧
  (∀ t : UStr, fmtSimple E (.exact t) s = (s, .ok t)) ∧
  (∀ o : O,
    (∀ s1 e, E.fmtCall o [] s = (s1, .error e) → fmtSimple E (.obj o) s = (s1, .error e)) ∧
    (∀ s1 t, E.fmtCall o [] s = (s1, .ok (.isStr t)) → fmtSimple E (.obj o) s = (s1, .ok t)) ∧
    (∀ s1 r, E.fmtCall o [] s = (s1, .ok (.notStr r)) →
      fmtSimple E (.obj o) s = (s1, .error (Exc.typeError
        (E.qual o ++ ".__format__() must return a str, not " ++ E.qual r))))) ∧
  (∀ zi : Zimp, E.archive z s = (s, .ok (.exact zi.archive)) →
    E.pathSep s = (s, .ok (.exact [SEP])) → E.prefixAttr z s = (s, .ok (.exact zi.pfx)) →
    zreprObj E z s = (s, .ok (zrepr zi)))

theorem zReprObjRules_proven : ZReprObjRules (S := S) (O := O) := by
  intro E z s
  have h1 : u "<zipimporter object \"" = [60] ++ u "zipimporter object " ++ [34] := by decide
  have h2 : u "\">" = [34, 62] := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s1 e h; simp [zreprObj, h]
  · intro s1 a s2 e h ha; simp [zreprObj, h, ha]
  · intro s1 a s2 sa s3 e h ha hp; simp [zreprObj, h, ha, hp]
  · intro s1 a s2 sa s3 p s4 e h ha hp hq; simp [zreprObj, h, ha, hp, hq]
  · intro s1 a s2 sa s3 p s4 sp s5 e h ha hp hq hb; simp [zreprObj, h, ha, hp, hq, hb]
  · intro s1 a s2 sa s3 p s4 sp s5 b s6 e h ha hp hq hb hc
    simp [zreprObj, h, ha, hp, hq, hb, hc]
  · intro s1 a s2 sa s3 p s4 sp s5 b s6 sb h ha hp hq hb hc
    simp [zreprObj, h, ha, hp, hq, hb, hc, h1, h2, List.append_assoc]
  · intro t; rfl
  · intro o
    refine ⟨fun s1 e h => ?_, fun s1 t h => ?_, fun s1 r h => ?_⟩
    · simp [fmtSimple, h]
    · simp [fmtSimple, h]
    · simp [fmtSimple, h, RE.raise, Exc.typeError]
  · intro zi ha hp hb
    simp [zreprObj, fmtSimple, ha, hp, hb, zrepr, List.append_assoc]

/-- Wrong-function check, as a theorem: a `str +` join (no `__format__` call) disagrees with the
model whenever the archive is a non-`str` object whose `__format__` returns a `str`, so clause 9
pins the call. Here: the model's value for `archive = o`, `path_sep = '/'`, `prefix = ''`. -/
theorem zreprObj_formats_object (E : ReprEnv S O) (z o : O) (s : S) (t : UStr)
    (ha : E.archive z s = (s, .ok (.obj o))) (hf : E.fmtCall o [] s = (s, .ok (.isStr t)))
    (hp : E.pathSep s = (s, .ok (.exact [SEP]))) (hb : E.prefixAttr z s = (s, .ok (.exact []))) :
    zreprObj E z s = (s, .ok (u "<zipimporter object \"" ++ t ++ [SEP] ++ u "\">")) := by
  simp [zreprObj, fmtSimple, ha, hf, hp, hb, List.append_assoc]

/-- The registry statement: the object-level rules for every state and object type, and the
exact-`str` rules of `ZReprRules` (text, injectivity, composition with `__init__`). -/
def ZReprFull : Prop := (∀ (S O : Type), ZReprObjRules (S := S) (O := O)) ∧ ZReprRules

theorem zReprFull_proven : ZReprFull := ⟨fun _ _ => zReprObjRules_proven, zReprRules_proven⟩

end PyLean.ImportSys.Zip
