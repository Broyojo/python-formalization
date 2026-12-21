import PyLean.CoreLibs.Functools.CLru
import PyLean.CoreLibs.Functools.Model

/-!
`functools.cmp_to_key` in C: `_functools_cmp_to_key_impl`, Modules/_functoolsmodule.c:1050-1064, `keyobject_call`,
:986-1004, `keyobject_text_signature`, :948-952, and `keyobject_richcompare`, :1006-1038, which reads what they store.
-/

namespace PyLean.CoreLibs.Functools.CRow

open PyLean PyLean.CoreLibs.Functools

/-- A `functools.KeyWrapper`: the comparison function `cmp` and the wrapped `object`, `NULL` (`none`) in the one
`cmp_to_key` returns. Objects are modelled by identity in `α`. -/
structure KeyObj (α : Type) where
  cmp : α
  object : Option α

/-- `_functools_cmp_to_key_impl`, :1050-1064: a key object with `cmp = mycmp` and `object = NULL`. -/
def cmpToKeyC {α : Type} (mycmp : α) : KeyObj α := ⟨mycmp, none⟩

/-- The keywords of `keyobject_call`, :991. -/
def keyKeywords : List String := ["obj"]

/-- `keyobject_call`, :986-1004: `PyArg_ParseTupleAndKeywords(args, kwds, "O:K", {"obj"})`, then a new key object of the same
type with the caller's `cmp` and the parsed object. Any key object can be called, so a called one can be called again. -/
def keyCallC {α : Type} (E : KEnv Unit) (ko : KeyObj α) (args : List α) (kw : List (KKey × α)) : Py (KeyObj α) := do
  let vs ← parseReq E "K" keyKeywords (fun _ v => .ok v) args kw
  match vs with
  | [o] => pure ⟨ko.cmp, some o⟩
  | _ => .error .modelFuel

/-- `keyobject_richcompare`, :1006-1038, for two key objects of the same type: `AttributeError("object")` when either has no
object, else `cmp(x, y)` with the left operand's `cmp`, then `res op 0`. -/
def keyRichC {α τ : Type} (call : α → α → α → Py τ) (cmp0 : τ → Py τ) (lhs rhs : KeyObj α) : Py τ :=
  match lhs.object, rhs.object with
  | some x, some y => do let r ← call lhs.cmp x y; cmp0 r
  | _, _ => .error (.named "AttributeError" "object")

/-- `keyobject_call` and `cmp_to_key`, all inputs. The signature `__text_signature__` reports, `(obj)`
(`keyobject_text_signature`), names exactly the parser's one keyword, and:

* more than one argument in all is "K() takes at most 1 argument (n given)" (`keyword` when all are keywords);
* one positional argument `a` gives a key of the caller's `cmp` wrapping `a`, whatever the caller wraps, so
  `cmp_to_key(f)(a)` compares by `f` and `cmp_to_key(f)(a)(b)` wraps `b`;
* one keyword argument: a stored exact `str` `"obj"` gives the same key; another exact `str`, or a `str` subclass of
  another hash, is "K() missing required argument 'obj' (pos 1)"; a `str` subclass of the hash of `"obj"` has its `__eq__`
  run, whose error propagates and whose truth decides;
* no argument is the missing-argument error;
* the key `cmp_to_key` itself returns has no object, so comparing it raises `AttributeError("object")` before `cmp` runs. -/
def KeyCallC : Prop :=
  keyTextSignature = "(" ++ ", ".intercalate keyKeywords ++ ")" ∧
  ∀ (α τ : Type) (E : KEnv Unit) (ko : KeyObj α) (args : List α) (kw : List (KKey × α)),
    (args.length + kw.length > 1 →
      keyCallC E ko args kw = .error (.typeError
        s!"K() takes at most 1 {if args.length = 0 then "keyword " else ""}argument ({args.length + kw.length} given)")) ∧
    (∀ a, keyCallC E ko [a] [] = .ok ⟨ko.cmp, some a⟩) ∧
    (∀ (k : KKey) v, keyCallC E ko [] [(k, v)] =
      if k.hash ≠ .str "obj" then .error (.typeError "K() missing required argument 'obj' (pos 1)")
      else if k.exact then
        (if k.s = "obj" then .ok ⟨ko.cmp, some v⟩
         else .error (.typeError "K() missing required argument 'obj' (pos 1)"))
      else match (E.eq k ⟨0, "obj", true, .str "obj"⟩ ()).1 with
        | .error e => .error e
        | .ok true => .ok ⟨ko.cmp, some v⟩
        | .ok false => .error (.typeError "K() missing required argument 'obj' (pos 1)")) ∧
    keyCallC E ko [] [] = .error (.typeError "K() missing required argument 'obj' (pos 1)") ∧
    (∀ (call : α → α → α → Py τ) (cmp0 : τ → Py τ) (mycmp : α) (k : KeyObj α),
      keyRichC call cmp0 (cmpToKeyC mycmp) k = .error (.named "AttributeError" "object") ∧
      keyRichC call cmp0 k (cmpToKeyC mycmp) = .error (.named "AttributeError" "object"))

theorem keyCallC_proven : KeyCallC := by
  refine ⟨rfl, ?_⟩
  intro α τ E ko args kw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : args.length + kw.length > keyKeywords.length := by simpa [keyKeywords] using h
    simp only [keyCallC, parseReq, h', if_true, bind, Except.bind]
    by_cases ha : args.length = 0 <;> simp [keyKeywords, ha] <;> rfl
  · intro a
    simp [keyCallC, parseReq, parseReqLoop, keyKeywords, bind, Except.bind, pure, Except.pure]
  · intro k v
    by_cases hh : k.hash = .str "obj"
    · by_cases he : k.exact
      · by_cases hs : k.s = "obj"
        · simp [keyCallC, parseReq, parseReqLoop, keyKeywords, kLookupStr, bind, Except.bind, pure, Except.pure, hh, he,
            hs]
        · simp [keyCallC, parseReq, parseReqLoop, keyKeywords, kLookupStr, bind, Except.bind, pure, Except.pure, hh, he,
            hs]; rfl
      · have he' : k.exact = false := by simpa using he
        cases hq : (E.eq k ⟨0, "obj", true, .str "obj"⟩ ()).1 with
        | error e =>
          simp [keyCallC, parseReq, parseReqLoop, keyKeywords, kLookupStr, bind, Except.bind, pure, Except.pure, hh,
            he', hq]
        | ok b =>
          cases b
          · simp [keyCallC, parseReq, parseReqLoop, keyKeywords, kLookupStr, bind, Except.bind, pure, Except.pure, hh,
              he', hq]; rfl
          · simp [keyCallC, parseReq, parseReqLoop, keyKeywords, kLookupStr, bind, Except.bind, pure, Except.pure, hh,
              he', hq]
    · simp [keyCallC, parseReq, parseReqLoop, keyKeywords, kLookupStr, bind, Except.bind, pure, Except.pure, hh]; rfl
  · simp [keyCallC, parseReq, parseReqLoop, keyKeywords, bind, Except.bind]; rfl
  · intro call cmp0 mycmp k
    obtain ⟨c, o⟩ := k
    exact ⟨rfl, by cases o <;> rfl⟩

end PyLean.CoreLibs.Functools.CRow
