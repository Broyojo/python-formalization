import PyLean.UnicodeObj.DedentTwin
import PyLean.UnicodeObj.RepTab

/-!
The other C dedent: `_PyCompile_CleanDoc(doc)` (Python/compile.c:1564-1652), which the compiler
runs on every docstring it keeps (`codegen_emit_function_body`, Python/codegen.c:1384-1392, and
`codegen_body` for module and class bodies, :941-951; skipped at `-OO`). Like `_PyUnicode_Dedent` it walks UTF-8
bytes, so it first calls `PyUnicode_AsUTF8AndSize` (compile.c:1576-1581), after
`doc.expandtabs()` (:1571-1574). Only that head is modelled here; the margin passes (:1583-1652)
are the parameter `rest`. The property is the one the compiler needs from the head: on any `str`
docstring it does not fail.
-/

namespace PyLean.UnicodeObj.CleanDoc

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CapiWide

/-- The text of what `str.expandtabs` returned for `s`. -/
def tresVal (s : Str) : RepTab.TRes → Str
  | .same _ => s
  | .empty => []
  | .latin1 c => [c]
  | .fresh _ t => t

/-- `_PyCompile_CleanDoc(doc)` up to its UTF-8 export, compile.c:1569-1581, for an exact `str`
docstring (a constant of the AST, so `expandtabs` is `str.expandtabs`): `PyObject_CallMethod(doc,
"expandtabs", NULL)` (:1571-1574, `RepTab.unicodeExpandtabs` with the default tab size), then
`PyUnicode_AsUTF8AndSize` (:1576-1581); `rest` is the remainder of the body on the expanded text
and its bytes. -/
def cleanDocHead (doc : Str) (mallocOk : Bool) (rest : Str → Bytes → Py Str) : Py Str :=
  match RepTab.unicodeExpandtabs 0 "str" doc none mallocOk with          -- :1571-1574
  | .error e => .error e
  | .ok r =>
    let d := tresVal doc r
    match (asUtf8AndSize (.str d false) true).r with                    -- :1576-1581
    | .error e => .error e
    | .ok b => rest d b

/-- The language reference allows any `\uXXXX` escape in a `str` literal ("Escape sequences",
lexical analysis), and a docstring is any `str` literal standing first in a body; `x = "\udc80"`
compiles. So, when allocation succeeds, the head of `_PyCompile_CleanDoc` should hand every `str`
docstring to the cleaning passes, whatever they do. Hypothesis: `Str.Valid doc` (type invariant:
code points). False: a lone surrogate has no UTF-8 form, and `compile('"\udc80"', 's', 'exec')`
raises `UnicodeEncodeError` on 3.15.2 (also 3.14 and main), bugs/unicodeobj-docstring-surrogate-
compile.yaml. -/
def DocstringCompiles : Prop :=
  ∀ (doc : Str) (rest : Str → Bytes → Py Str), Str.Valid doc →
    ∃ d b, cleanDocHead doc true rest = rest d b

theorem docstringCompiles_refuted : ¬ DocstringCompiles := by
  intro h
  obtain ⟨d, b, hdb⟩ := h [0xDC80] (fun _ _ => .ok []) (by unfold Str.Valid; decide)
  have he : RepTab.unicodeExpandtabs 0 "str" [0xDC80] none true = .ok (.same 0) := by decide
  have hs := (asU8_sur [] 0xDC80 [] false true (by simp) (by decide)).1
  simp only [List.nil_append] at hs
  unfold cleanDocHead at hdb
  rw [he] at hdb
  simp only [tresVal] at hdb
  rw [hs] at hdb
  cases hu : u8TooBig [0xDC80] <;> simp [hu] at hdb

end PyLean.UnicodeObj.CleanDoc
