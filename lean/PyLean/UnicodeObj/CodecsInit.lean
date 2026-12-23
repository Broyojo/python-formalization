import PyLean.UnicodeObj.CodecsModule

/-!
The rest of `Python/codecs.c` (CPython 3.15.2):

* `_PyCodecInfo_GetIncrementalDecoder` and `_PyCodecInfo_GetIncrementalEncoder`, codecs.c:336-348,
  which `io.TextIOWrapper` calls on the codec object `_PyCodec_LookupTextEncoding` found
  (Modules/_io/textio.c:981 and :1038);
* `get_standard_encoding_impl` and `get_standard_encoding`, codecs.c:1148-1218, the name
  recognition of the `surrogatepass` handler;
* `_PyCodec_InitRegistry`, codecs.c:1564-1695, which fills the error registry with the eight
  builtin handlers and then imports `encodings` (:1686).

Scope, as in `CodecsRegistry`: reading an attribute (`World.getattr`) is fallible but performs no
registry operations; calls (`World.call`) can register and unregister search functions.
-/

namespace PyLean.UnicodeObj.Codecs

open PyLean PyLean.UnicodeObj

/-! ## The incremental codec of a codec object, codecs.c:333-348 -/

/-- `_PyCodecInfo_GetIncrementalDecoder`, codecs.c:336-341: `codec_makeincrementalcodec`
(codecs.c:277-293) with `"incrementaldecoder"`. -/
def infoIncDecoder (W : World) (st : Reg) (info : Val) (errors : Option Str) : Reg × Py Val :=
  makeIncremental W st info errors "incrementaldecoder"

/-- `_PyCodecInfo_GetIncrementalEncoder`, codecs.c:343-348. -/
def infoIncEncoder (W : World) (st : Reg) (info : Val) (errors : Option Str) : Reg × Py Val :=
  makeIncremental W st info errors "incrementalencoder"

/-- The arguments `codec_makeincrementalcodec` passes: `(errors,)`, or none for `NULL`. -/
def errArgs (errors : Option Str) : List Val := (errors.map Val.str).toList

/-- What one of the two getters does with the attribute `attr` of `info`: the error of reading
it, untouched registry and no call; `AttributeError` when it is absent; otherwise the attribute,
whatever it is (`None` included), called with `errArgs errors`, with the registry operations of
that call (a factory can register or unregister search functions). The last clause is the twin:
`codecs.getincremental*` (Lib/codecs.py:995-1021) reads the same attribute and the caller calls
it with the same arguments, except that Python refuses `None` with `LookupError` while C calls
it. -/
def IncSpec (f : World → Reg → Val → Option Str → Reg × Py Val) (attr : String) : Prop :=
  ∀ (W : World) (st : Reg) (info : Val) (errors : Option Str),
    (∀ e, W.getattr info attr = .error e → f W st info errors = (st, .error e)) ∧
    (W.getattr info attr = .ok none →
      f W st info errors = (st, .error (.named "AttributeError"
        s!"~'{tpCutS 100 info.tpName}' object has no attribute '{attr}'"))) ∧
    (∀ inc, W.getattr info attr = .ok (some inc) →
      f W st info errors = (runOps W st (W.call inc (errArgs errors)).1,
        (W.call inc (errArgs errors)).2)) ∧
    (W.getattr info attr ≠ .ok (some .none) →
      f W st info errors = libCall W (st, pyAttr W info attr) (errArgs errors))

/-- **The incremental getters of a codec object.** `_PyCodecInfo_GetIncrementalDecoder(info,
errors)` reads `info.incrementaldecoder` and calls it with `errors` (or no argument for `NULL`);
`_PyCodecInfo_GetIncrementalEncoder` does the same with `incrementalencoder`; see `IncSpec` for
the failure paths and the twin with Lib/codecs.py. Source: `codecs.CodecInfo` documentation
("incrementalencoder/incrementaldecoder: incremental encoder/decoder factory") and the twin
`_pyio.TextIOWrapper`, which calls `codecs.getincrementaldecoder(encoding)(errors)`. -/
def InfoIncremental : Prop :=
  IncSpec infoIncDecoder "incrementaldecoder" ∧ IncSpec infoIncEncoder "incrementalencoder"

theorem incSpec_make (attr : String) :
    IncSpec (fun W st info errors => makeIncremental W st info errors attr) attr := by
  intro W st info errors
  refine ⟨fun e h => ?_, fun h => ?_, fun inc h => ?_, fun h => ?_⟩
  · simp only [makeIncremental, h]
  · simp only [makeIncremental, h, attrErr, Val.tpCut]
  · simp only [makeIncremental, h, callVal, errArgs]
    cases errors <;> rfl
  · simp only [makeIncremental, libCall, pyAttr, callVal, errArgs]
    rcases hg : W.getattr info attr with e | _ | a
    · rfl
    · rfl
    · cases errors <;> rfl

theorem infoIncremental_proven : InfoIncremental :=
  ⟨incSpec_make "incrementaldecoder", incSpec_make "incrementalencoder"⟩

/-! ## get_standard_encoding, codecs.c:1148-1218 -/

/-- One optional `-` or `_`, as codecs.c:1154-1155, :1170-1171 and :1190-1191 skip it. -/
def dropSep : List Nat → List Nat
  | [] => []
  | s :: r => if s = 45 ∨ s = 95 then r else s :: r

/-- What may follow `utf16` or `utf32`: nothing (the build's byte order, little-endian here), or
an optional separator then `be` or `le` in any case. -/
def stdSuffix (le be bare : EncCode) : List Nat → EncCode
  | [] => bare
  | tl =>
    match dropSep tl with
    | [b, e] =>
      if cLower e = 101 then
        if cLower b = 98 then be else if cLower b = 108 then le else .unknown
      else .unknown
    | _ => .unknown

/-- What may follow `utf` and its optional separator. -/
def stdBody : List Nat → EncCode
  | [56] => .utf8
  | 49 :: 54 :: tl => stdSuffix .utf16le .utf16be .utf16le tl
  | 51 :: 50 :: tl => stdSuffix .utf32le .utf32be .utf32le tl
  | _ => .unknown

/-- The names, as a grammar: `utf` in any case, an optional `-` or `_`, then `8`, or `16` or
`32` followed by `stdSuffix`; or exactly `cp65001` (lower case only). -/
def stdSpec (enc : List Nat) : EncCode :=
  match enc with
  | u :: t :: f :: rest =>
    if cLower u = 117 ∧ cLower t = 116 ∧ cLower f = 102 then stdBody (dropSep rest)
    else if enc = lit "cp65001" then .utf8 else .unknown
  | _ => if enc = lit "cp65001" then .utf8 else .unknown

theorem cAt_zero_cons (x : Nat) (l : List Nat) : cAt (x :: l) 0 = some x := by simp [cAt]
theorem cAt_succ_cons (x : Nat) (l : List Nat) (n : Nat) : cAt (x :: l) (n + 1) = cAt l n := by
  unfold cAt
  simp only [List.length_cons, List.getElem?_cons_succ]
  by_cases h : n < l.length
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]
    by_cases h2 : n = l.length
    · rw [if_pos (by omega), if_pos h2]
    · rw [if_neg (by omega), if_neg h2]
theorem cAt_nil_zero : cAt [] 0 = some 0 := by simp [cAt]
theorem cAt_nil_succ (n : Nat) : cAt [] (n + 1) = none := by simp [cAt]

theorem stdTail_cons (le be bare : EncCode) (x : Nat) (l : List Nat) (o : Nat) :
    stdTail le be bare (x :: l) (o + 1) = stdTail le be bare l o := by
  unfold stdTail
  rw [cAt_succ_cons]
  cases cAt l o with
  | none => rfl
  | some c0 =>
    by_cases hs : c0 = 45 ∨ c0 = 95
    · simp only [Option.bind_eq_bind, Option.bind_some, hs, if_true, cAt_succ_cons]
    · simp only [Option.bind_eq_bind, Option.bind_some, hs, if_false, cAt_succ_cons]

set_option maxHeartbeats 2000000 in
/-- `stdTail` from offset 0 decides the tail as `stdSuffix` does. -/
theorem stdTail0 (le be bare : EncCode) (tl : List Nat) (h0 : ∀ x ∈ tl, x ≠ 0) :
    stdTail le be bare tl 0 = some (stdSuffix le be bare tl) := by
  match tl, h0 with
  | [], _ => simp [stdTail, cAt, stdSuffix]
  | c0 :: rest, h0 =>
    have hc0 : c0 ≠ 0 := h0 c0 (by simp)
    by_cases hs : c0 = 45 ∨ c0 = 95
    · have hs' : ¬ (¬ c0 = 45 ∧ ¬ c0 = 95) := by omega
      rcases rest with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, more⟩⟩⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h0 <;>
        simp [stdTail, cAt, stdSuffix, dropSep, hs, hs', hc0, h0] <;> (repeat' split) <;> simp_all [cLower]
    · have hs' : (¬ c0 = 45 ∧ ¬ c0 = 95) := by omega
      rcases rest with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, more⟩⟩⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h0 <;>
        simp [stdTail, cAt, stdSuffix, dropSep, hs, hs', hc0, h0] <;> (repeat' split) <;> simp_all [cLower]

/-- **`get_standard_encoding_impl` reads no byte past the terminating NUL, and recognises
exactly the names of `stdSpec`.** For every C string (bytes without NUL), the checked mirror
`stdImplM` never reads past the NUL (it is never `none`), and its code is `stdSpec`. The guard
`encoding[0] != '\0'` added in 3.15 (codecs.c:1172 and :1192) is what makes the first half hold
for names such as `utf-16-`. -/
def StdImplSpec : Prop :=
  ∀ enc : List Nat, (∀ x ∈ enc, x ≠ 0) → stdImplM enc = some (stdSpec enc)

set_option maxHeartbeats 4000000 in
theorem stdImplSpec_proven : StdImplSpec := by
  intro enc h0
  match enc, h0 with
  | [], _ => simp [stdImplM, cAt, cLower, stdSpec, lit]
  | [a], _ => simp [stdImplM, cAt, cLower, stdSpec, lit]
  | [a, b], _ => simp [stdImplM, cAt, cLower, stdSpec, lit]
  | a :: b :: c :: rest, h0 =>
    have hr : ∀ x ∈ rest, x ≠ 0 := fun x hx => h0 x (by simp [hx])
    by_cases hu : cLower a = 117 ∧ cLower b = 116 ∧ cLower c = 102
    · obtain ⟨ha, hb, hc⟩ := hu
      match rest, hr with
      | [], _ => simp [stdImplM, cAt_zero_cons, cAt_succ_cons, cAt_nil_zero, ha, hb, hc, stdSpec, stdBody, dropSep]
      | x :: r, hr =>
        have hx : x ≠ 0 := hr x (by simp)
        have hr' : ∀ y ∈ r, y ≠ 0 := fun y hy => hr y (by simp [hy])
        have S := fun x (l : List Nat) => stdTail_cons .utf16le .utf16be .utf16le x l
        have T := fun x (l : List Nat) => stdTail_cons .utf32le .utf32be .utf32le x l
        by_cases hs : x = 45 ∨ x = 95
        · match r, hr' with
          | [], _ => simp [stdImplM, cAt_zero_cons, cAt_succ_cons, cAt_nil_zero, ha, hb, hc, hs, stdSpec, stdBody, dropSep]
          | [y0], hr' =>
            have hy : y0 ≠ 0 := hr' y0 (by simp)
            simp [stdImplM, cAt_zero_cons, cAt_succ_cons, cAt_nil_zero, ha, hb, hc, hs, stdSpec, stdBody, dropSep, hy]
            (repeat' split) <;> simp_all
          | y0 :: y1 :: tl, hr' =>
            have hy1 : y1 ≠ 0 := hr' y1 (by simp)
            have htl : ∀ z ∈ tl, z ≠ 0 := fun z hz => hr' z (by simp [hz])
            simp [stdImplM, cAt_zero_cons, cAt_succ_cons, ha, hb, hc, hs, stdSpec, stdBody, dropSep, hy1, S, T,
              stdTail0 _ _ _ tl htl]
            (repeat' split) <;> simp_all
        · match r, hr' with
          | [], _ =>
            simp [stdImplM, cAt_zero_cons, cAt_succ_cons, cAt_nil_zero, ha, hb, hc, hs, stdSpec, stdBody, dropSep, hx]
            (repeat' split) <;> simp_all
          | y1 :: tl, hr' =>
            have hy1 : y1 ≠ 0 := hr' y1 (by simp)
            have htl : ∀ z ∈ tl, z ≠ 0 := fun z hz => hr' z (by simp [hz])
            simp [stdImplM, cAt_zero_cons, cAt_succ_cons, ha, hb, hc, hs, stdSpec, stdBody, dropSep, hy1, S, T,
              stdTail0 _ _ _ tl htl]
            (repeat' split) <;> simp_all
    · have hu' := hu
      simp only [not_and] at hu'
      by_cases ha : cLower a = 117
      · by_cases hb : cLower b = 116
        · have hc := hu' ha hb
          simp [stdImplM, cAt_zero_cons, cAt_succ_cons, stdSpec, ha, hb, hc]; split <;> rfl
        · simp [stdImplM, cAt_zero_cons, cAt_succ_cons, stdSpec, ha, hb]; split <;> rfl
      · simp [stdImplM, cAt_zero_cons, cAt_succ_cons, stdSpec, ha]; split <;> rfl

/-- The bytes `PyUnicode_AsUTF8` gives when it succeeds, as `get_standard_encoding` passes them
on: the C string ends at the first NUL (an embedded NUL is not refused). -/
theorem takeWhile_noNul : ∀ (u : List Nat), ∀ x ∈ u.takeWhile (· ≠ 0), x ≠ 0
  | [] => by simp
  | y :: ys => by
    intro x hx
    by_cases hy : y = 0
    · simp [hy] at hx
    · rw [List.takeWhile_cons_of_pos (by simpa using hy)] at hx
      rcases List.mem_cons.mp hx with h | h
      · rw [h]; exact hy
      · exact takeWhile_noNul ys x h

/-- **`get_standard_encoding`, the whole function.** For every `str` the `encoding` attribute
holds: a lone surrogate makes `PyUnicode_AsUTF8` fail with the UTF-8 encoder's
`UnicodeEncodeError` (codecs.c:1212-1215), which the handler propagates (:1231-1235); otherwise the code is
`stdSpec` of the UTF-8 bytes up to the first NUL. With `stdSpec`: the seven names the
documentation lists for `surrogatepass` (utf-8, utf-16, utf-32, utf-16-be, utf-16-le, utf-32-be,
utf-32-le; codecs.rst, Error Handlers) get their byte order, `utf-16` and `utf-32` the
little-endian one of the build. `*bytelength` is `EncCode.bytelength` of a known code; the C
function also writes it on some unknown names, where the handler never reads it. -/
def StdEncodingSpec : Prop :=
  (∀ enc : Str,
    stdEncoding enc = match utf8Encode enc .strict with
      | .error x => .error (.exc x)
      | .ok u => .ok (stdSpec (u.takeWhile (· ≠ 0)))) ∧
  stdSpec (lit "utf-8") = .utf8 ∧ stdSpec (lit "utf-16") = .utf16le ∧
  stdSpec (lit "utf-32") = .utf32le ∧ stdSpec (lit "utf-16-be") = .utf16be ∧
  stdSpec (lit "utf-16-le") = .utf16le ∧ stdSpec (lit "utf-32-be") = .utf32be ∧
  stdSpec (lit "utf-32-le") = .utf32le

theorem stdEncodingSpec_proven : StdEncodingSpec := by
  refine ⟨fun enc => ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  unfold stdEncoding
  cases utf8Encode enc .strict with
  | error x => rfl
  | ok u =>
    simp only [stdEncodingImpl, stdImplSpec_proven _ (takeWhile_noNul u), Option.getD_some]

/-! ## The error registry at start-up, codecs.c:1564-1695 -/

/-- One row of `methods`, codecs.c:1567-1651: the registry name, `ml_name` (the function's
`__name__`), `ml_doc` (`__doc__`; `surrogatepass` and `surrogateescape` have none) and the
`PyCodec_*Errors` the wrapper (codecs.c:1508-1561) calls. -/
structure MethodRow where
  name : String
  mlName : String
  doc : Option String
  impl : ErrHandler
  deriving Repr, DecidableEq

/-- `methods`, codecs.c:1567-1651. -/
def initMethods : List MethodRow :=
  [⟨"strict", "strict_errors",
     some "Implements the 'strict' error handling, which raises a UnicodeError on coding errors.",
     .strict⟩,
   ⟨"ignore", "ignore_errors",
     some "Implements the 'ignore' error handling, which ignores malformed data and continues.",
     .ignore⟩,
   ⟨"replace", "replace_errors",
     some "Implements the 'replace' error handling, which replaces malformed data with a replacement marker.",
     .replace⟩,
   ⟨"xmlcharrefreplace", "xmlcharrefreplace_errors",
     some "Implements the 'xmlcharrefreplace' error handling, which replaces an unencodable character with the appropriate XML character reference.",
     .xmlcharrefreplace⟩,
   ⟨"backslashreplace", "backslashreplace_errors",
     some "Implements the 'backslashreplace' error handling, which replaces malformed data with a backslashed escape sequence.",
     .backslashreplace⟩,
   ⟨"namereplace", "namereplace_errors",
     some "Implements the 'namereplace' error handling, which replaces an unencodable character with a \\N{...} escape sequence.",
     .namereplace⟩,
   ⟨"surrogatepass", "surrogatepass", none, .surrogatepass⟩,
   ⟨"surrogateescape", "surrogateescape", none, .surrogateescape⟩]

/-- The function `PyCFunction_NewEx(&methods[k].def, NULL, NULL)` creates (codecs.c:1669). -/
def builtinVal (k : Nat) : Val := .obj (500 + k) "builtin_function_or_method"

/-- The loop of codecs.c:1668-1680: `PyDict_SetItemString` of each row, in order. -/
def fillErrors : List (MethodRow × Nat) → List (String × Val) → List (String × Val)
  | [], d => d
  | (m, k) :: ms, d => fillErrors ms (dictSet d m.name (builtinVal k))

/-- The registry before `encodings` is imported, codecs.c:1656-1682: an empty search path, an
empty cache, the error registry filled. -/
def initState : Reg :=
  { path := [], cache := [], errors := fillErrors initMethods.zipIdx [] }

/-- `_PyCodec_InitRegistry`, codecs.c:1564-1695. `imp` is what importing `encodings` does: the
registry operations its code performs (Lib/encodings/__init__.py:157 registers
`search_function`) and whether it succeeded. A failure is a fatal start-up error
(`PyStatus_Error`), not a Python exception. Failed allocations (`PyStatus_NoMemory`) are not
modelled. -/
def initRegistry (W : World) (imp : List Op × Py Unit) : Except String Reg :=
  match imp.2 with
  | .error _ => .error "Failed to import encodings module"
  | .ok () => .ok (runOps W initState imp.1)

/-- Calling the function registered for row `m`: `METH_O` (Objects/methodobject.c,
`cfunction_vectorcall_O`) refuses keywords and any count but one, naming `ml_name`; then the
wrapper calls `PyCodec_*Errors`. `kw` is whether keyword arguments were passed. -/
def callRow (H : Hier) (capi : Except PyExc (Nat → Option Str)) (m : MethodRow) (kw : Bool)
    (args : List ExcObj) : HPy (Rep × Nat) :=
  if kw then .error (.exc (.typeError s!"{m.mlName}() takes no keyword arguments"))
  else
    match args with
    | [e] => callBuiltin H capi m.impl e
    | _ => .error (.exc (.typeError s!"{m.mlName}() takes exactly one argument ({args.length} given)"))

/-- The handler the documentation describes under each builtin name (codecs.rst, Error
Handlers). -/
def docHandler : String → Option ErrHandler
  | "strict" => some .strict
  | "ignore" => some .ignore
  | "replace" => some .replace
  | "xmlcharrefreplace" => some .xmlcharrefreplace
  | "backslashreplace" => some .backslashreplace
  | "namereplace" => some .namereplace
  | "surrogatepass" => some .surrogatepass
  | "surrogateescape" => some .surrogateescape
  | _ => none

/-- **The error registry after start-up.** For every outcome of importing `encodings` that
succeeds: the search path is what the import registered (from an empty list, cache empty);
`codecs.lookup_error(name)` finds a function for exactly the eight names `_PyCodec_UnregisterError`
refuses to remove (`builtinNames`, codecs.c:22-26), each a distinct builtin whose row runs the
handler the documentation describes under that name, called with one exception; its `__name__` is
`<name>_errors`, except `surrogatepass` and `surrogateescape`, which are named alike and have no
`__doc__`; other names raise `LookupError`. A failed import is a fatal start-up error. -/
def InitRegistryDoc : Prop :=
  ∀ (W : World) (ops : List Op),
    (∀ e, initRegistry W (ops, .error e) = .error "Failed to import encodings module") ∧
    ∃ st, initRegistry W (ops, .ok ()) = .ok st ∧
      st.path = (runOps W initState ops).path ∧ st.errors = initState.errors ∧
      initState.path = [] ∧ initState.cache = [] ∧
      (∀ name : String, (lookupError st (some name)).isOk = builtinNames.contains name) ∧
      ∀ k (m : MethodRow), initMethods[k]? = some m →
        builtinNames[k]? = some m.name ∧
        lookupError st (some m.name) = .ok (builtinVal k) ∧
        docHandler m.name = some m.impl ∧
        m.mlName = (if m.name = "surrogatepass" ∨ m.name = "surrogateescape" then m.name
          else m.name ++ "_errors") ∧
        (m.doc.isNone ↔ (m.name = "surrogatepass" ∨ m.name = "surrogateescape")) ∧
        (∀ H capi e, callRow H capi m false [e] = callBuiltin H capi m.impl e)

theorem runOps_errors (W : World) : ∀ (st : Reg) (ops : List Op), (runOps W st ops).errors = st.errors
  | _, [] => rfl
  | st, .register f :: ops => by
    simp only [runOps]; rw [runOps_errors W _ ops]; unfold register; split <;> rfl
  | st, .unregister f :: ops => by
    simp only [runOps]; rw [runOps_errors W _ ops]; unfold unregister; split <;> rfl

theorem initState_errors : initState.errors =
    [("strict", builtinVal 0), ("ignore", builtinVal 1), ("replace", builtinVal 2),
     ("xmlcharrefreplace", builtinVal 3), ("backslashreplace", builtinVal 4),
     ("namereplace", builtinVal 5), ("surrogatepass", builtinVal 6),
     ("surrogateescape", builtinVal 7)] := by
  simp [initState, initMethods, fillErrors, dictSet, List.zipIdx]

theorem lookup_isSome (name : String) :
    ∀ l : List (String × Val), (l.lookup name).isSome = (l.map Prod.fst).contains name
  | [] => rfl
  | (k, v) :: l => by
    simp only [List.lookup, List.map_cons, List.contains_cons]
    cases h : name == k <;> simp [h, lookup_isSome name l]

theorem initRegistryDoc_proven : InitRegistryDoc := by
  intro W ops
  refine ⟨fun e => rfl, runOps W initState ops, rfl, rfl, runOps_errors W _ _, rfl, rfl, ?_, ?_⟩
  · intro name
    simp only [lookupError, runOps_errors, Option.getD_some]
    have h := lookup_isSome name initState.errors
    rw [show initState.errors.map Prod.fst = builtinNames by rw [initState_errors]; rfl] at h
    cases hl : initState.errors.lookup name <;> simp_all [Except.isOk, Except.toBool]
  · intro k m hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [initMethods] at hk <;> subst hk <;>
      exact ⟨by decide, by simp [lookupError, runOps_errors, initState_errors, List.lookup],
        by decide, by decide, by decide, fun _ _ _ => rfl⟩

end PyLean.UnicodeObj.Codecs
