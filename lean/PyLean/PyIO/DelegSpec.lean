import PyLean.PyIO.Deleg
import PyLean.PyIO.FileIOSpec

/-!
End-to-end statements for the delegating members (`PyIO/Deleg.lean`), each for every
state, every object behaviour (`Env`, any code, re-entrant) and every argument: the exact
answer or exception, which object each request goes to with which arguments, and the
wrapper's attributes afterwards.
-/

namespace PyLean.PyIO.Dlg

variable {V σ : Type}

/-- `obj.m(*args)` written out: the lookup's exception propagates, else the call's
answer or exception. -/
def callSpec (env : Env V σ) (obj : V) (m : String) (args : List V) (s : S V σ) : S V σ × R V :=
  match env.getattr obj m s with
  | (t, .error e) => (t, .error e)
  | (t, .ok f) => env.call f args t

theorem callMethod_eq (env : Env V σ) (o : V) (m : String) (a : List V) (s : S V σ) :
    callMethod env o m a s = callSpec env o m a s := by
  simp only [callMethod, callSpec, bnd]
  rcases env.getattr o m s with ⟨t, e | f⟩ <;> rfl

/-- `_BufferedIOMixin.__init__(raw)` stores `raw` as `_raw` and changes nothing else; the
properties `closed`, `name`, `mode` then answer that object's attribute of the same name
exactly (the object itself, not its truth; its exception unchanged; the state its code
left), and `fileno()`/`isatty()` look the method up on it and call it with no argument;
for every state the same holds of whatever `_raw` is (after a re-entrant change, or
`None`, whose lookup raises `AttributeError`). -/
def MixDelegSpec : Prop := ∀ {V σ : Type} (env : Env V σ) (s : S V σ) (raw : V),
  (Mix.init s raw).w = { s.w with inner := raw } ∧ (Mix.init s raw).world = s.world ∧
  Mix.closed env (Mix.init s raw) = env.getattr raw "closed" (Mix.init s raw) ∧
  Mix.name env (Mix.init s raw) = env.getattr raw "name" (Mix.init s raw) ∧
  Mix.mode env (Mix.init s raw) = env.getattr raw "mode" (Mix.init s raw) ∧
  Mix.fileno env (Mix.init s raw) = callSpec env raw "fileno" [] (Mix.init s raw) ∧
  Mix.isatty env (Mix.init s raw) = callSpec env raw "isatty" [] (Mix.init s raw) ∧
  Mix.closed env s = env.getattr s.w.inner "closed" s ∧
  Mix.name env s = env.getattr s.w.inner "name" s ∧
  Mix.mode env s = env.getattr s.w.inner "mode" s ∧
  Mix.fileno env s = callSpec env s.w.inner "fileno" [] s ∧
  Mix.isatty env s = callSpec env s.w.inner "isatty" [] s

theorem mixDelegSpec_proven : MixDelegSpec := by
  intro V σ env s raw
  exact ⟨rfl, rfl, rfl, rfl, rfl, callMethod_eq .., callMethod_eq .., rfl, rfl, rfl,
    callMethod_eq .., callMethod_eq ..⟩

/-- `_BufferedIOMixin.__getstate__()` (:850-851), for every class name:
`TypeError("cannot pickle " + repr(name) + " object")` with `str.__repr__`'s quote choice
and escapes (`a'b` gives `"a'b"`, a printable-ASCII name without quote or backslash its
single-quoted self). -/
def MixGetstateSpec : Prop :=
  (∀ cls : UnicodeObj.Str, Mix.getstate cls = .error ⟨"TypeError",
    "cannot pickle " ++ FIO.strOf (UnicodeObj.unicodeRepr cls) ++ " object",
    ["TypeError", "Exception", "BaseException"]⟩) ∧
  (∀ cls : UnicodeObj.Str, (∀ c ∈ cls, 32 ≤ c ∧ c < 127 ∧ c ≠ 39 ∧ c ≠ 92) →
    Mix.getstate cls = .error ⟨"TypeError",
      "cannot pickle " ++ FIO.strOf ([39] ++ cls ++ [39]) ++ " object",
      ["TypeError", "Exception", "BaseException"]⟩) ∧
  Mix.getstate (UnicodeObj.lit "a'b") = .error ⟨"TypeError", "cannot pickle \"a'b\" object",
    ["TypeError", "Exception", "BaseException"]⟩

theorem mixGetstateSpec_proven : MixGetstateSpec := by
  have e1 : FIO.strOf (UnicodeObj.unicodeRepr (UnicodeObj.lit "a'b")) = "\"a'b\"" := by decide
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro cls h
    simp only [Mix.getstate, FIO.getstateSpec_proven.2.1 cls h]
  · simp only [Mix.getstate, e1]; rfl

/-- `_BufferedIOMixin.__repr__()` (:853-861), for every state and object behaviour: it
reads `self.name` (the raw's `name`); an `AttributeError` there (any subclass, any
message) gives `<module.qualname>`, another exception propagates; otherwise `repr(name)`
(whose exception propagates) gives `<module.qualname name=REPR>`. -/
def MixReprSpec : Prop := ∀ {V σ : Type} (env : Env V σ) (m c : String) (s : S V σ),
  Mix.repr env m c s =
    match env.getattr s.w.inner "name" s with
    | (t, .error e) => if e.mro.contains "AttributeError" then (t, .ok ("<" ++ m ++ "." ++ c ++ ">"))
        else (t, .error e)
    | (t, .ok n) => match env.repr n t with
      | (u, .error e) => (u, .error e)
      | (u, .ok r) => (u, .ok ("<" ++ m ++ "." ++ c ++ " name=" ++ r ++ ">"))

theorem mixReprSpec_proven : MixReprSpec := by
  intro V σ env m c s
  rfl

/-- `_dealloc_warn(source)` of `_BufferedIOMixin` (:863-865) and of `TextIOWrapper`
(:2735-2737), for every state and object behaviour: `getattr(inner, "_dealloc_warn",
None)`, where an `AttributeError` (any subclass) means `None` and does nothing, and
another exception propagates; a found value is tested for truth (its exception
propagates; false does nothing); a true one is called with `source` itself as the only
argument, whose exception propagates and whose answer is dropped; the answer is
`None`. -/
def DeallocWarnSpec : Prop := ∀ {V σ : Type} (env : Env V σ) (source : V) (s : S V σ),
  deallocWarn env source s =
    match env.getattr s.w.inner "_dealloc_warn" s with
    | (t, .error e) => if e.mro.contains "AttributeError" then (t, .ok ()) else (t, .error e)
    | (t, .ok v) => match env.truth v t with
      | (u, .error e) => (u, .error e)
      | (u, .ok false) => (u, .ok ())
      | (u, .ok true) => match env.call v [source] u with
        | (x, .error e) => (x, .error e)
        | (x, .ok _) => (x, .ok ())

theorem deallocWarnSpec_proven : DeallocWarnSpec := by
  intro V σ env source s
  unfold deallocWarn
  rcases env.getattr s.w.inner "_dealloc_warn" s with ⟨t, e | v⟩
  · cases h : e.mro.contains "AttributeError" <;>
      simp only [Exc.isa, h, ite_true, ite_false, Bool.false_eq_true]
  · rfl

/-- `TextIOWrapper.closed` and `.name` (:2266-2272), for every state: the buffer's
attribute of that name, the object itself, its exception unchanged. -/
def TWDelegSpec : Prop := ∀ {V σ : Type} (env : Env V σ) (s : S V σ),
  TW.closed env s = env.getattr s.w.inner "closed" s ∧
  TW.name env s = env.getattr s.w.inner "name" s

theorem tWDelegSpec_proven : TWDelegSpec := fun _ _ => ⟨rfl, rfl⟩

/-- `TextIOWrapper.flush()` written out (:2255-2257): `buffer.flush()`, then `_telling` is
`_seekable` (as they stand after the call). -/
def flushSpec (env : Env V σ) (s : S V σ) : S V σ × R Unit :=
  match callSpec env s.w.inner "flush" [] s with
  | (t, .error e) => (t, .error e)
  | (t, .ok _) => ({ t with w := { t.w with telling := t.w.seekable } }, .ok ())

/-- `TextIOWrapper.close()` (:2259-2264), for every state and object behaviour: nothing
when `_buffer is None`; otherwise `buffer.closed` and its truth (either exception
propagates; a true answer does nothing); then `self.flush()` (`flushSpec`) and, whatever
it did, `close()` looked up on `_buffer` as it is after the flush and called with no
argument: its exception wins; else the flush's exception, if any, propagates; else
`None`. -/
def TWCloseSpec : Prop := ∀ {V σ : Type} (env : Env V σ) (s : S V σ),
  TW.close env s =
    if env.isNone s.w.inner then (s, .ok ()) else
    match env.getattr s.w.inner "closed" s with
    | (t, .error e) => (t, .error e)
    | (t, .ok c) => match env.truth c t with
      | (u, .error e) => (u, .error e)
      | (u, .ok true) => (u, .ok ())
      | (u, .ok false) =>
        match callSpec env (flushSpec env u).1.w.inner "close" [] (flushSpec env u).1 with
        | (x, .error e) => (x, .error e)
        | (x, .ok _) => (x, (flushSpec env u).2)

theorem flush_eq (env : Env V σ) (s : S V σ) : TW.flush env s = flushSpec env s := by
  simp only [TW.flush, flushSpec, callMethod, callSpec, bnd]
  rcases env.getattr s.w.inner "flush" s with ⟨t, e | f⟩
  · rfl
  · rfl

theorem tWCloseSpec_proven : TWCloseSpec := by
  intro V σ env s
  simp only [TW.close, TW.closed, flush_eq, callMethod_eq]
  rfl

/-- `TextIOWrapper.detach()` (:2514-2520), for every state and object behaviour:
`ValueError('buffer is already detached')` with nothing called when `_buffer is None`;
otherwise `self.flush()` (`flushSpec`), whose exception propagates with `_buffer` kept;
then `_buffer` becomes `None` and the buffer it held after the flush is answered (the
same object). -/
def TWDetachSpec : Prop := ∀ {V σ : Type} (env : Env V σ) (s : S V σ),
  TW.detach env s =
    if env.isNone s.w.inner then
      (s, .error ⟨"ValueError", "buffer is already detached", ["ValueError", "Exception", "BaseException"]⟩)
    else match flushSpec env s with
      | (t, .error e) => (t, .error e)
      | (t, .ok ()) => ({ t with w := { t.w with inner := env.none } }, .ok t.w.inner)

theorem tWDetachSpec_proven : TWDetachSpec := by
  intro V σ env s
  simp only [TW.detach, flush_eq]
  rfl

/-- `TextIOWrapper.__repr__()` (:2164-2179), for every state and object behaviour:
`<module.qualname`, then ` name=REPR` from `self.name` (the buffer's `name`; an
`AttributeError` skips it, another exception propagates, `repr`'s exception propagates),
then ` mode=REPR` from the instance attribute `mode` as it is after that (absent skips it),
then ` encoding=REPR>` of `_encoding` as it is then. -/
def TWReprSpec : Prop := ∀ {V σ : Type} (env : Env V σ) (m q : String) (s : S V σ),
  TW.repr env m q s =
    let r0 := "<" ++ m ++ "." ++ q
    let step1 : S V σ × R String := match env.getattr s.w.inner "name" s with
      | (t, .error e) => if e.mro.contains "AttributeError" then (t, .ok r0) else (t, .error e)
      | (t, .ok n) => match env.repr n t with
        | (u, .error e) => (u, .error e)
        | (u, .ok r) => (u, .ok (r0 ++ " name=" ++ r))
    match step1 with
    | (t, .error e) => (t, .error e)
    | (t, .ok r1) =>
      let step2 : S V σ × R String := match t.w.mode with
        | none => (t, .ok r1)
        | some md => match env.repr md t with
          | (u, .error e) => (u, .error e)
          | (u, .ok r) => (u, .ok (r1 ++ " mode=" ++ r))
      match step2 with
      | (u, .error e) => (u, .error e)
      | (u, .ok r2) => match env.repr u.w.encoding u with
        | (x, .error e) => (x, .error e)
        | (x, .ok r) => (x, .ok (r2 ++ " encoding=" ++ r ++ ">"))

theorem tWReprSpec_proven : TWReprSpec := by
  intro V σ env m q s
  rfl

/-- `TextIOWrapper._get_encoder()` (:2304-2307), for every state and object behaviour:
`codecs.getincrementalencoder(_encoding)` (its exception propagates, nothing stored),
then the answer called with `_errors` (as it is after the lookup) as the only argument
(its exception propagates, nothing stored); the encoder made is stored as `_encoder` and
answered (the same object). -/
def GetEncoderSpec : Prop := ∀ {V σ : Type} (env : Env V σ) (s : S V σ),
  TW.getEncoder env s =
    match env.getIncEnc s.w.encoding s with
    | (t, .error e) => (t, .error e)
    | (t, .ok mk) => match env.call mk [t.w.errors] t with
      | (u, .error e) => (u, .error e)
      | (u, .ok enc) => ({ u with w := { u.w with encoder := enc } }, .ok enc)

theorem getEncoderSpec_proven : GetEncoderSpec := fun _ _ => rfl

/-- `TextIOWrapper._get_locale_encoding()` (:2335-2342), for every state and object
behaviour: `import locale`; an `ImportError` (any subclass) answers the `str` `'utf-8'`,
another exception propagates; otherwise `locale.getencoding()` (lookup on the module, call
with no argument), whose answer or exception is the result. -/
def LocaleEncodingSpec : Prop := ∀ {V σ : Type} (env : Env V σ) (s : S V σ),
  TW.getLocaleEncoding env s =
    match env.importLocale s with
    | (t, .error e) => if e.mro.contains "ImportError" then (t, .ok (env.ofStr "utf-8")) else (t, .error e)
    | (t, .ok mod) => callSpec env mod "getencoding" [] t

theorem localeEncodingSpec_proven : LocaleEncodingSpec := by
  intro V σ env s
  simp only [TW.getLocaleEncoding, callMethod_eq]
  rfl

/-- `StringIO.__repr__()` (:2773-2776), for every class (`__module__` absent, any
`str`, or another object; any `__qualname__` and `__name__`) and every address: the
`repr` of `object`, `<module.qualname object at 0x...>` (lowercase hex of the address)
when `__module__` is a `str` other than `'builtins'`, otherwise `<name object at 0x...>`
with the class's `__name__`; in particular a plain `_pyio.StringIO` at `addr` gives
`<_pyio.StringIO object at 0x7f12ab>` at that address, which names no buffer, mode or
encoding. -/
def SIOReprSpec : Prop :=
  (∀ (mod : SIO.ModAttr) (q n : String) (addr : Nat),
    let hx := "0x" ++ String.ofList (Nat.toDigits 16 addr)
    SIO.repr mod q n addr =
      match mod with
      | .str m => if m = "builtins" then "<" ++ n ++ " object at " ++ hx ++ ">"
          else "<" ++ m ++ "." ++ q ++ " object at " ++ hx ++ ">"
      | .missing | .other => "<" ++ n ++ " object at " ++ hx ++ ">") ∧
  SIO.repr (.str "_pyio") "StringIO" "StringIO" 0x7f12ab = "<_pyio.StringIO object at 0x7f12ab>" ∧
  SIO.repr (.str "builtins") "A.B" "B" 0x10 = "<B object at 0x10>" ∧
  SIO.repr .other "A.B" "B" 255 = "<B object at 0xff>"

theorem sIOReprSpec_proven : SIOReprSpec := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro mod q n addr
  cases mod <;> rfl

end PyLean.PyIO.Dlg
