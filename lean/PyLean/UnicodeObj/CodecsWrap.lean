import PyLean.UnicodeObj.CodecsModule
import PyLean.UnicodeObj.CodecCallback
import PyLean.UnicodeObj.ObjectEscape
import PyLean.UnicodeObj.CodecUtf7
import PyLean.UnicodeObj.CodecWideEnc
import PyLean.UnicodeObj.CodecUcs1Thm
import PyLean.UnicodeObj.CharmapNone
import PyLean.UnicodeObj.CharmapBuild
import PyLean.UnicodeObj.CodecDispatch

/-!
The wrappers of `Modules/_codecsmodule.c` (CPython 3.15.2) around the codecs of
`Objects/unicodeobject.c`, with the conversion of their arguments (`Modules/clinic/_codecsmodule.c.h`):
which arguments they take, their defaults, what they ask of an argument and in which order, what
they give to the codec, and the pair or triple that they make of its answer. The codecs themselves
are the models that `CodecCallback`, `ObjectEscape`, `CodecWideEnc`, `CodecUcs1`, `CharmapNone`,
`CodecUtf7` and `CharmapBuild` have, and `PyCodec_Encode` and `PyCodec_Decode` those of
`CodecsRegistry`.
-/

namespace PyLean.UnicodeObj.Wrap

open PyLean PyLean.UnicodeObj

/-- An argument, by what these functions can ask of it. -/
structure O where
  /-- `Py_TYPE(o)->tp_name` -/
  tp : String
  isNone : Bool := false
  /-- The characters, when `PyUnicode_Check` holds. -/
  text : Option Str := none
  /-- `PyObject_GetBuffer(o, PyBUF_SIMPLE)`: `none` when the type has no buffer, else the bytes or
  the exception of the request. -/
  buffer : Option (Py Bytes) := none
  /-- `PyNumber_Index`: `none` when the type has no `__index__`, else the int or the exception. -/
  index : Option (Py Int) := none
  /-- `PyObject_IsTrue` -/
  truth : Py Bool := .ok true
  /-- As the mapping of `charmap_decode`: an exact `str`, or what `__getitem__` answers. -/
  decMap : DecMap := .map fun _ => .wrong
  /-- As the mapping of `charmap_encode`: an `EncodingMap`, or what `__getitem__` answers. -/
  encMap : EncMap := .map fun _ => .missing

/-- What is outside: the error handlers that were registered, other than the standard ones, the names
of the characters (`unicodedata`), and whether a warning is an error. -/
structure Env where
  dec : Str → Option DecCB := fun _ => none
  enc : Str → Option EncCB := fun _ => none
  code : List Nat → Option Nat := fun _ => none
  name : Nat → Option Str := fun _ => none
  warn : Bool := false

/-- The standard handlers, by their names -/
def stdName (t : Str) : Option ErrHandler :=
  if t = lit "strict" then some .strict else if t = lit "ignore" then some .ignore
  else if t = lit "replace" then some .replace else if t = lit "surrogateescape" then some .surrogateescape
  else if t = lit "backslashreplace" then some .backslashreplace else if t = lit "surrogatepass" then some .surrogatepass
  else if t = lit "xmlcharrefreplace" then some .xmlcharrefreplace else if t = lit "namereplace" then some .namereplace
  else none

/-- The handler of `errors`; NULL is strict. -/
def decH (E : Env) : Option Str → DH
  | none => .std .strict
  | some t => match stdName t with
    | some h => .std h
    | none => match E.dec t with | some f => .custom f | none => .missing (toLeanString t)
def encH (E : Env) : Option Str → EH
  | none => .std .strict
  | some t => match stdName t with
    | some h => .std h
    | none => match E.enc t with | some f => .custom f | none => .missing (toLeanString t)

/-! ### The conversion of the arguments -/

/-- `_PyArg_BadArgument`, Python/getargs.c -/
def badArg (fn arg want : String) (o : O) : PyExc :=
  .typeError s!"{fn}() {arg} must be {want}, not {if o.isNone then "None" else tpCutS 50 o.tp}"
/-- `_PyArg_CheckPositional`, for a function with fewer needed than possible arguments -/
def countErr (fn most : String) (n got : Nat) : PyExc :=
  .typeError (fn ++ s!" expected {most} {n} argument{if n = 1 then "" else "s"}, got {got}")
def count (fn : String) (hi : Nat) (a : List O) : Py O :=
  match a with
  | [] => .error (countErr fn "at least" 1 0)
  | o :: _ => if a.length > hi then .error (countErr fn "at most" hi a.length) else .ok o
/-- `PyObject_GetBuffer` -/
def bufferOf (o : O) : Py Bytes := match o.buffer with
  | none => .error (.typeError s!"a bytes-like object is required, not '{tpCutS 100 o.tp}'")
  | some r => r
/-- `Py_buffer(accept={str, buffer})`: the UTF-8 of a text -/
def bufferOrText (o : O) : Py Bytes := match o.text with | some t => utf8Encode t .strict | none => bufferOf o
/-- A `const char *` made of a text -/
def cText (t : Str) : Py Str := match utf8Encode t .strict with
  | .error e => .error e
  | .ok u => if 0 ∈ u then .error (.valueError "embedded null character") else .ok t
/-- `errors: str(accept={str, NoneType}) = None` -/
def errorsArg (fn : String) : Option O → Py (Option Str)
  | none => .ok none
  | some o => if o.isNone then .ok none else match o.text with
    | none => .error (badArg fn "argument 2" "str or None" o)
    | some t => (cText t).map some
/-- `final: bool = d` -/
def finalArg (d : Bool) : Option O → Py Bool | none => .ok d | some o => o.truth
/-- `byteorder: int = 0`, `PyLong_AsInt` -/
def orderArg : Option O → Py Int
  | none => .ok 0
  | some o => match o.index with
    | none => .error (.typeError s!"'{tpCutS 200 o.tp}' object cannot be interpreted as an integer")
    | some (.error e) => .error e
    | some (.ok i) => if i < -2147483648 ∨ 2147483647 < i then .error (.overflowError "Python int too large to convert to C int") else .ok i
/-- `str: unicode` -/
def textArg (fn arg : String) (o : O) : Py Str := match o.text with | none => .error (badArg fn arg "str" o) | some t => .ok t

/-! ### The same as relations -/

/-- The step ends with its exception, or goes on with its value. -/
def Then {α β : Type} (r : Py α) (y : Py β) (K : α → Prop) : Prop := (∀ e, r = .error e → y = .error e) ∧ ∀ v, r = .ok v → K v
theorem then_iff {α β} {r : Py α} {y : Py β} {K} {k : α → Py β} (h : ∀ v, K v ↔ y = k v) : Then r y K ↔ y = r.bind k := by
  unfold Then
  cases r with
  | error e => exact ⟨fun l => l.1 e rfl, fun l => ⟨fun _ q => by cases q; exact l, fun _ q => by cases q⟩⟩
  | ok v => exact ⟨fun l => (h v).1 (l.2 v rfl), fun l => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact (h v).2 l⟩⟩

/-- One to hi arguments; the first one goes on. -/
def Count {β} (fn : String) (hi : Nat) (a : List O) (y : Py β) (K : O → Prop) : Prop :=
  (a = [] → y = .error (.typeError (fn ++ " expected at least 1 argument, got 0"))) ∧
  (hi < a.length → y = .error (.typeError (fn ++ " expected at most " ++ toString hi ++ " argument" ++ (if hi = 1 then "" else "s") ++ ", got " ++ toString a.length))) ∧
  ∀ o l, a = o :: l → a.length ≤ hi → K o
theorem count_iff {β} {fn hi a} {y : Py β} {K} {k : O → Py β} (h : ∀ v, K v ↔ y = k v) : Count fn hi a y K ↔ y = (count fn hi a).bind k := by
  unfold Count count
  cases a with
  | nil =>
    have q : countErr fn "at least" 1 0 = .typeError (fn ++ " expected at least 1 argument, got 0") :=
      congrArg (fun t => PyExc.typeError (fn ++ t)) (show s!" expected {"at least"} {1} argument{if 1 = 1 then "" else "s"}, got {0}" = " expected at least 1 argument, got 0" by decide +kernel)
    simp [q, Except.bind]
  | cons o l =>
    by_cases q : (o :: l).length > hi
    · simp only [if_pos q]
      refine ⟨fun z => ?_, fun z => ⟨fun q => (by cases q), fun _ => ?_, fun _ _ _ w => absurd w (by omega)⟩⟩
      · rw [z.2.1 q]; simp [countErr, Except.bind, toString, String.append_assoc]
      · rw [z]; simp [countErr, Except.bind, toString, String.append_assoc]
    · simp only [if_neg q]
      exact ⟨fun z => (h o).1 (z.2.2 o l rfl (by omega)), fun z => ⟨fun q => (by cases q), fun w => absurd w q, fun _ _ e _ => by cases e; exact (h o).2 z⟩⟩
/-- The bytes of an object that has a buffer -/
def Buffer {β} (o : O) (y : Py β) (K : Bytes → Prop) : Prop :=
  (o.buffer = none → y = .error (.typeError ("a bytes-like object is required, not '" ++ tpCutS 100 o.tp ++ "'"))) ∧ ∀ r, o.buffer = some r → Then r y K
theorem buffer_iff {β} {o} {y : Py β} {K} {k : Bytes → Py β} (h : ∀ v, K v ↔ y = k v) : Buffer o y K ↔ y = (bufferOf o).bind k := by
  unfold Buffer bufferOf
  cases o.buffer with
  | none => simp [Except.bind, toString, String.append_assoc]
  | some r => exact ⟨fun l => (then_iff h).1 (l.2 r rfl), fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact (then_iff h).2 l⟩⟩
/-- The same, and a text stands for its UTF-8. -/
def BufferOrText {β} (o : O) (y : Py β) (K : Bytes → Prop) : Prop :=
  (o.text = none → Buffer o y K) ∧ ∀ t, o.text = some t → Then (utf8Encode t .strict) y K
theorem bufferOrText_iff {β} {o} {y : Py β} {K} {k : Bytes → Py β} (h : ∀ v, K v ↔ y = k v) : BufferOrText o y K ↔ y = (bufferOrText o).bind k := by
  unfold BufferOrText bufferOrText
  cases o.text with
  | none => exact ⟨fun l => (buffer_iff h).1 (l.1 rfl), fun l => ⟨fun _ => (buffer_iff h).2 l, fun _ q => by cases q⟩⟩
  | some t => exact ⟨fun l => (then_iff h).1 (l.2 t rfl), fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact (then_iff h).2 l⟩⟩
/-- A text without a NUL and without a surrogate -/
def CText {β} (t : Str) (y : Py β) (K : Str → Prop) : Prop :=
  Then (utf8Encode t .strict) y fun u => (0 ∈ u → y = .error (.valueError "embedded null character")) ∧ (0 ∉ u → K t)
theorem cText_iff {β} {t} {y : Py β} {K} {k : Str → Py β} (h : ∀ v, K v ↔ y = k v) : CText t y K ↔ y = (cText t).bind k := by
  unfold CText cText
  rw [then_iff (k := fun u => if 0 ∈ u then .error (.valueError "embedded null character") else k t) fun u => ?_]
  · cases utf8Encode t .strict with
    | error e => rfl
    | ok u => by_cases q : 0 ∈ u <;> simp [Except.bind, q]
  · by_cases q : 0 ∈ u <;> simp [q, h]
/-- Left out, None, a text, or an error -/
def Errors {β} (fn : String) (o : Option O) (y : Py β) (K : Option Str → Prop) : Prop :=
  (o = none → K none) ∧ ∀ v, o = some v → (v.isNone = true → K none) ∧ (v.isNone = false →
    (v.text = none → y = .error (.typeError (fn ++ "() argument 2 must be str or None, not " ++ tpCutS 50 v.tp))) ∧ ∀ t, v.text = some t → CText t y fun t => K (some t))
theorem errors_iff {β} {fn o} {y : Py β} {K} {k : Option Str → Py β} (h : ∀ v, K v ↔ y = k v) : Errors fn o y K ↔ y = (errorsArg fn o).bind k := by
  unfold Errors errorsArg
  cases o with
  | none => simp [Except.bind, h]
  | some v =>
    cases q : v.isNone with
    | true => simp [Except.bind, h, q]
    | false =>
      cases z : v.text with
      | none => simp [Except.bind, q, z, badArg, toString, String.append_assoc]
      | some t =>
        have := cText_iff (t := t) (y := y) (K := fun t => K (some t)) (k := fun t => k (some t)) fun v => h _
        simp only [q, z, reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', Bool.false_eq_true, forall_const, if_false, this]
        cases cText t <;> rfl
/-- A truth value with a default -/
def Final {β} (d : Bool) (o : Option O) (y : Py β) (K : Bool → Prop) : Prop := (o = none → K d) ∧ ∀ v, o = some v → Then v.truth y K
theorem final_iff {β} {d o} {y : Py β} {K} {k : Bool → Py β} (h : ∀ v, K v ↔ y = k v) : Final d o y K ↔ y = (finalArg d o).bind k := by
  unfold Final finalArg
  cases o with
  | none => simp [Except.bind, h]
  | some v => exact ⟨fun l => (then_iff h).1 (l.2 v rfl), fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact (then_iff h).2 l⟩⟩
/-- A C int, 0 when it is left out -/
def Order {β} (o : Option O) (y : Py β) (K : Int → Prop) : Prop :=
  (o = none → K 0) ∧ ∀ v, o = some v →
    (v.index = none → y = .error (.typeError ("'" ++ tpCutS 200 v.tp ++ "' object cannot be interpreted as an integer"))) ∧
    ∀ r, v.index = some r → Then r y fun i => (i < -2^31 ∨ 2^31 ≤ i → y = .error (.overflowError "Python int too large to convert to C int")) ∧ (-2^31 ≤ i ∧ i < 2^31 → K i)
theorem order_iff {β} {o} {y : Py β} {K} {k : Int → Py β} (h : ∀ v, K v ↔ y = k v) : Order o y K ↔ y = (orderArg o).bind k := by
  unfold Order orderArg
  cases o with
  | none => simp [Except.bind, h]
  | some v =>
    cases z : v.index with
    | none => simp [Except.bind, z, toString, String.append_assoc]
    | some r =>
      simp only [z, reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
      rw [then_iff (k := fun i => if i < -2147483648 ∨ 2147483647 < i then .error (.overflowError "Python int too large to convert to C int") else k i) fun i => ?_]
      · cases r with
        | error e => rfl
        | ok i => by_cases q : i < -2147483648 ∨ 2147483647 < i <;> simp [Except.bind, q]
      · by_cases q : i < -2147483648 ∨ 2147483647 < i
        · rw [if_pos q]; exact ⟨fun l => l.1 (by omega), fun l => ⟨fun _ => l, fun w => by omega⟩⟩
        · rw [if_neg q]; exact ⟨fun l => (h i).1 (l.2 (by omega)), fun l => ⟨fun w => by omega, fun _ => (h i).2 l⟩⟩
/-- A text, or a TypeError that names the argument -/
def Text {β} (fn arg : String) (o : O) (y : Py β) (K : Str → Prop) : Prop :=
  (o.text = none → y = .error (.typeError (fn ++ "() " ++ arg ++ " must be str, not " ++ (if o.isNone then "None" else tpCutS 50 o.tp)))) ∧ ∀ t, o.text = some t → K t
theorem text_iff {β} {fn arg o} {y : Py β} {K} {k : Str → Py β} (h : ∀ v, K v ↔ y = k v) : Text fn arg o y K ↔ y = (textArg fn arg o).bind k := by
  unfold Text textArg
  cases o.text <;> simp [Except.bind, h, badArg, toString, String.append_assoc]

/-- The mapping of `charmap_decode`: left out and None are NULL. -/
def decMapOf : Option O → CmDecMap
  | none => .none
  | some o => if o.isNone then .none else match o.decMap with | .str t => .str t | .map m => .map m
def encMapOf : Option O → Option EncMap | none => none | some o => if o.isNone then none else some o.encMap
def UsesDec (o : Option O) (K : CmDecMap → Prop) : Prop := (o = none → K .none) ∧ ∀ v, o = some v → (v.isNone = true → K .none) ∧
  (v.isNone = false → (∀ t, v.decMap = .str t → K (.str t)) ∧ ∀ m, v.decMap = .map m → K (.map m))
theorem usesDec_iff {β} {o K} {y : Py β} {k : CmDecMap → Py β} (h : ∀ v, K v ↔ y = k v) : UsesDec o K ↔ y = k (decMapOf o) := by
  unfold UsesDec decMapOf
  cases o with
  | none => simp [h]
  | some v => cases q : v.isNone <;> cases z : v.decMap <;> simp [h, q, z]
def UsesEnc (o : Option O) (K : Option EncMap → Prop) : Prop := (o = none → K none) ∧ ∀ v, o = some v → (v.isNone = true → K none) ∧ (v.isNone = false → K (some v.encMap))
theorem usesEnc_iff {β} {o K} {y : Py β} {k : Option EncMap → Py β} (h : ∀ v, K v ↔ y = k v) : UsesEnc o K ↔ y = k (encMapOf o) := by
  unfold UsesEnc encMapOf
  cases o with
  | none => simp [h]
  | some v => cases q : v.isNone <;> simp [h, q]

/-- What a wrapper does: `p E n a` for the arguments a, with n steps for a handler that goes back -/
abbrev Fn (β : Type) := Env → Nat → List O → Py β
def Law {β} (At : Env → Nat → List O → Py β → Prop) (p : Fn β) : Prop := ∀ E n a, At E n a (p E n a)

/-! ### The decoders -/

/-- `codec_tuple(decoded, consumed)`: consumed is the length of the data, and the codec writes over it unless final is true. -/
def decoded (data : Bytes) (final : Bool) (r : Py (Str × Nat)) : Py (Str × Nat) := match r with
  | .error e => .error e
  | .ok (t, c) => .ok (t, if final then data.length else c)
/-- The text, and as second value the length of the data when final is true, else what the codec says that it used -/
def Decoded (data : Bytes) (final : Bool) (r : Py (Str × Nat)) (y : Py (Str × Nat)) : Prop :=
  Then r y fun p => (final = true → y = .ok (p.1, data.length)) ∧ (final = false → y = .ok p)
theorem decoded_iff {data final r y} : Decoded data final r y ↔ y = decoded data final r := by
  rw [Decoded, then_iff (k := fun p => .ok (p.1, if final then data.length else p.2)) fun p => by cases final <;> simp]
  rcases r with _ | ⟨_, _⟩ <;> rfl

/-- `_codecs_utf_7_decode_impl`, _codecsmodule.c:262-271. -/
def utf7Dec : Fn (Str × Nat) := fun E n a =>
  (count "utf_7_decode" 3 a).bind fun o =>
  (bufferOf o).bind fun data =>
  (errorsArg "utf_7_decode" a[1]?).bind fun errors =>
  (finalArg false a[2]?).bind fun final =>
  decoded data final (utf7DecodeX data (decH E errors) final n)
def Utf7DecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat)) : Prop :=
  Count "utf_7_decode" 3 a y fun o =>
  Buffer o y fun data =>
  Errors "utf_7_decode" a[1]? y fun errors =>
  Final false a[2]? y fun final =>
  Decoded data final (utf7DecodeX data (decH E errors) final n) y
theorem utf7Dec_iff {E n a} {y : Py (Str × Nat)} : Utf7DecAt E n a y ↔ y = utf7Dec E n a :=
  count_iff fun o => buffer_iff fun data => errors_iff fun errors => final_iff fun final => decoded_iff

/-- `_codecs_utf_8_decode_impl`, _codecsmodule.c:282-291. -/
def utf8Dec : Fn (Str × Nat) := fun E n a =>
  (count "utf_8_decode" 3 a).bind fun o =>
  (bufferOf o).bind fun data =>
  (errorsArg "utf_8_decode" a[1]?).bind fun errors =>
  (finalArg false a[2]?).bind fun final =>
  decoded data final (utf8DecodeX data (decH E errors) (!final) n)
def Utf8DecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat)) : Prop :=
  Count "utf_8_decode" 3 a y fun o =>
  Buffer o y fun data =>
  Errors "utf_8_decode" a[1]? y fun errors =>
  Final false a[2]? y fun final =>
  Decoded data final (utf8DecodeX data (decH E errors) (!final) n) y
theorem utf8Dec_iff {E n a} {y : Py (Str × Nat)} : Utf8DecAt E n a y ↔ y = utf8Dec E n a :=
  count_iff fun o => buffer_iff fun data => errors_iff fun errors => final_iff fun final => decoded_iff

/-- `_codecs_utf_16_decode_impl`, _codecsmodule.c:302-313. -/
def utf16Dec : Fn (Str × Nat) := fun E n a =>
  (count "utf_16_decode" 3 a).bind fun o =>
  (bufferOf o).bind fun data =>
  (errorsArg "utf_16_decode" a[1]?).bind fun errors =>
  (finalArg false a[2]?).bind fun final =>
  decoded data final (utf16DecodeX data 0 (decH E errors) final n)
def Utf16DecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat)) : Prop :=
  Count "utf_16_decode" 3 a y fun o =>
  Buffer o y fun data =>
  Errors "utf_16_decode" a[1]? y fun errors =>
  Final false a[2]? y fun final =>
  Decoded data final (utf16DecodeX data 0 (decH E errors) final n) y
theorem utf16Dec_iff {E n a} {y : Py (Str × Nat)} : Utf16DecAt E n a y ↔ y = utf16Dec E n a :=
  count_iff fun o => buffer_iff fun data => errors_iff fun errors => final_iff fun final => decoded_iff

/-- `_codecs_utf_16_le_decode_impl`, _codecsmodule.c:324-335. -/
def utf16LeDec : Fn (Str × Nat) := fun E n a =>
  (count "utf_16_le_decode" 3 a).bind fun o =>
  (bufferOf o).bind fun data =>
  (errorsArg "utf_16_le_decode" a[1]?).bind fun errors =>
  (finalArg false a[2]?).bind fun final =>
  decoded data final (utf16DecodeX data (-1) (decH E errors) final n)
def Utf16LeDecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat)) : Prop :=
  Count "utf_16_le_decode" 3 a y fun o =>
  Buffer o y fun data =>
  Errors "utf_16_le_decode" a[1]? y fun errors =>
  Final false a[2]? y fun final =>
  Decoded data final (utf16DecodeX data (-1) (decH E errors) final n) y
theorem utf16LeDec_iff {E n a} {y : Py (Str × Nat)} : Utf16LeDecAt E n a y ↔ y = utf16LeDec E n a :=
  count_iff fun o => buffer_iff fun data => errors_iff fun errors => final_iff fun final => decoded_iff

/-- `_codecs_utf_16_be_decode_impl`, _codecsmodule.c:346-357. -/
def utf16BeDec : Fn (Str × Nat) := fun E n a =>
  (count "utf_16_be_decode" 3 a).bind fun o =>
  (bufferOf o).bind fun data =>
  (errorsArg "utf_16_be_decode" a[1]?).bind fun errors =>
  (finalArg false a[2]?).bind fun final =>
  decoded data final (utf16DecodeX data 1 (decH E errors) final n)
def Utf16BeDecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat)) : Prop :=
  Count "utf_16_be_decode" 3 a y fun o =>
  Buffer o y fun data =>
  Errors "utf_16_be_decode" a[1]? y fun errors =>
  Final false a[2]? y fun final =>
  Decoded data final (utf16DecodeX data 1 (decH E errors) final n) y
theorem utf16BeDec_iff {E n a} {y : Py (Str × Nat)} : Utf16BeDecAt E n a y ↔ y = utf16BeDec E n a :=
  count_iff fun o => buffer_iff fun data => errors_iff fun errors => final_iff fun final => decoded_iff

/-- `_codecs_utf_32_decode_impl`, _codecsmodule.c:400-411. -/
def utf32Dec : Fn (Str × Nat) := fun E n a =>
  (count "utf_32_decode" 3 a).bind fun o =>
  (bufferOf o).bind fun data =>
  (errorsArg "utf_32_decode" a[1]?).bind fun errors =>
  (finalArg false a[2]?).bind fun final =>
  decoded data final (utf32DecodeX data 0 (decH E errors) final n)
def Utf32DecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat)) : Prop :=
  Count "utf_32_decode" 3 a y fun o =>
  Buffer o y fun data =>
  Errors "utf_32_decode" a[1]? y fun errors =>
  Final false a[2]? y fun final =>
  Decoded data final (utf32DecodeX data 0 (decH E errors) final n) y
theorem utf32Dec_iff {E n a} {y : Py (Str × Nat)} : Utf32DecAt E n a y ↔ y = utf32Dec E n a :=
  count_iff fun o => buffer_iff fun data => errors_iff fun errors => final_iff fun final => decoded_iff

/-- `_codecs_utf_32_le_decode_impl`, _codecsmodule.c:422-433. -/
def utf32LeDec : Fn (Str × Nat) := fun E n a =>
  (count "utf_32_le_decode" 3 a).bind fun o =>
  (bufferOf o).bind fun data =>
  (errorsArg "utf_32_le_decode" a[1]?).bind fun errors =>
  (finalArg false a[2]?).bind fun final =>
  decoded data final (utf32DecodeX data (-1) (decH E errors) final n)
def Utf32LeDecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat)) : Prop :=
  Count "utf_32_le_decode" 3 a y fun o =>
  Buffer o y fun data =>
  Errors "utf_32_le_decode" a[1]? y fun errors =>
  Final false a[2]? y fun final =>
  Decoded data final (utf32DecodeX data (-1) (decH E errors) final n) y
theorem utf32LeDec_iff {E n a} {y : Py (Str × Nat)} : Utf32LeDecAt E n a y ↔ y = utf32LeDec E n a :=
  count_iff fun o => buffer_iff fun data => errors_iff fun errors => final_iff fun final => decoded_iff

/-- `_codecs_utf_32_be_decode_impl`, _codecsmodule.c:444-455. -/
def utf32BeDec : Fn (Str × Nat) := fun E n a =>
  (count "utf_32_be_decode" 3 a).bind fun o =>
  (bufferOf o).bind fun data =>
  (errorsArg "utf_32_be_decode" a[1]?).bind fun errors =>
  (finalArg false a[2]?).bind fun final =>
  decoded data final (utf32DecodeX data 1 (decH E errors) final n)
def Utf32BeDecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat)) : Prop :=
  Count "utf_32_be_decode" 3 a y fun o =>
  Buffer o y fun data =>
  Errors "utf_32_be_decode" a[1]? y fun errors =>
  Final false a[2]? y fun final =>
  Decoded data final (utf32DecodeX data 1 (decH E errors) final n) y
theorem utf32BeDec_iff {E n a} {y : Py (Str × Nat)} : Utf32BeDecAt E n a y ↔ y = utf32BeDec E n a :=
  count_iff fun o => buffer_iff fun data => errors_iff fun errors => final_iff fun final => decoded_iff

/-- `_codecs_unicode_escape_decode_impl`, _codecsmodule.c:496-505. -/
def uniEscDec : Fn (Str × Nat) := fun E n a =>
  (count "unicode_escape_decode" 3 a).bind fun o =>
  (bufferOrText o).bind fun data =>
  (errorsArg "unicode_escape_decode" a[1]?).bind fun errors =>
  (finalArg true a[2]?).bind fun final =>
  decoded data final (unicodeEscapeStateful data (decH E errors) E.code final E.warn n)
def UniEscDecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat)) : Prop :=
  Count "unicode_escape_decode" 3 a y fun o =>
  BufferOrText o y fun data =>
  Errors "unicode_escape_decode" a[1]? y fun errors =>
  Final true a[2]? y fun final =>
  Decoded data final (unicodeEscapeStateful data (decH E errors) E.code final E.warn n) y
theorem uniEscDec_iff {E n a} {y : Py (Str × Nat)} : UniEscDecAt E n a y ↔ y = uniEscDec E n a :=
  count_iff fun o => bufferOrText_iff fun data => errors_iff fun errors => final_iff fun final => decoded_iff

/-- `_codecs_raw_unicode_escape_decode_impl`, _codecsmodule.c:516-525. -/
def rawEscDec : Fn (Str × Nat) := fun E n a =>
  (count "raw_unicode_escape_decode" 3 a).bind fun o =>
  (bufferOrText o).bind fun data =>
  (errorsArg "raw_unicode_escape_decode" a[1]?).bind fun errors =>
  (finalArg true a[2]?).bind fun final =>
  decoded data final (rawEscapeDecodeX data (decH E errors) final n)
def RawEscDecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat)) : Prop :=
  Count "raw_unicode_escape_decode" 3 a y fun o =>
  BufferOrText o y fun data =>
  Errors "raw_unicode_escape_decode" a[1]? y fun errors =>
  Final true a[2]? y fun final =>
  Decoded data final (rawEscapeDecodeX data (decH E errors) final n) y
theorem rawEscDec_iff {E n a} {y : Py (Str × Nat)} : RawEscDecAt E n a y ↔ y = rawEscDec E n a :=
  count_iff fun o => bufferOrText_iff fun data => errors_iff fun errors => final_iff fun final => decoded_iff

/-- The triple of the two ex functions: with the byte order that the codec leaves behind, which it takes
from a byte order mark at the beginning when it was 0 -/
def decodedEx (data : Bytes) (final : Bool) (order : Int) (r : Py (Str × Nat)) : Py (Str × Nat × Int) := match decoded data final r with
  | .error e => .error e
  | .ok (t, c) => .ok (t, c, order)
def DecodedEx (data : Bytes) (final : Bool) (order : Int) (r : Py (Str × Nat)) (y : Py (Str × Nat × Int)) : Prop :=
  Then r y fun p => (final = true → y = .ok (p.1, data.length, order)) ∧ (final = false → y = .ok (p.1, p.2, order))
theorem decodedEx_iff {data final order r y} : DecodedEx data final order r y ↔ y = decodedEx data final order r := by
  rw [DecodedEx, then_iff (k := fun p => .ok (p.1, if final then data.length else p.2, order)) fun p => by cases final <;> simp]
  rcases r with _ | ⟨_, _⟩ <;> rfl
/-- The byte order after the decoding, unicodeobject.c:6206-6221 and 5886-5902 -/
def orderAfter (mark : Bytes) (data : Bytes) (order : Int) : Int :=
  if order = 0 then (if data.take mark.length = mark then -1 else if data.take mark.length = mark.reverse then 1 else 0) else order

/-- `_codecs_utf_16_ex_decode_impl`, _codecsmodule.c:376-389. -/
def utf16ExDec : Fn (Str × Nat × Int) := fun E n a =>
  (count "utf_16_ex_decode" 4 a).bind fun o =>
  (bufferOf o).bind fun data =>
  (errorsArg "utf_16_ex_decode" a[1]?).bind fun errors =>
  (orderArg a[2]?).bind fun byteorder =>
  (finalArg false a[3]?).bind fun final =>
  decodedEx data final (orderAfter [0xFF, 0xFE] data byteorder) (utf16DecodeX data byteorder (decH E errors) final n)
def Utf16ExDecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat × Int)) : Prop :=
  Count "utf_16_ex_decode" 4 a y fun o =>
  Buffer o y fun data =>
  Errors "utf_16_ex_decode" a[1]? y fun errors =>
  Order a[2]? y fun byteorder =>
  Final false a[3]? y fun final =>
  DecodedEx data final (orderAfter [0xFF, 0xFE] data byteorder) (utf16DecodeX data byteorder (decH E errors) final n) y
theorem utf16ExDec_iff {E n a} {y : Py (Str × Nat × Int)} : Utf16ExDecAt E n a y ↔ y = utf16ExDec E n a :=
  count_iff fun o => buffer_iff fun data => errors_iff fun errors => order_iff fun byteorder => final_iff fun final => decodedEx_iff

/-- `_codecs_utf_32_ex_decode_impl`, _codecsmodule.c:474-485. -/
def utf32ExDec : Fn (Str × Nat × Int) := fun E n a =>
  (count "utf_32_ex_decode" 4 a).bind fun o =>
  (bufferOf o).bind fun data =>
  (errorsArg "utf_32_ex_decode" a[1]?).bind fun errors =>
  (orderArg a[2]?).bind fun byteorder =>
  (finalArg false a[3]?).bind fun final =>
  decodedEx data final (orderAfter [0xFF, 0xFE, 0, 0] data byteorder) (utf32DecodeX data byteorder (decH E errors) final n)
def Utf32ExDecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat × Int)) : Prop :=
  Count "utf_32_ex_decode" 4 a y fun o =>
  Buffer o y fun data =>
  Errors "utf_32_ex_decode" a[1]? y fun errors =>
  Order a[2]? y fun byteorder =>
  Final false a[3]? y fun final =>
  DecodedEx data final (orderAfter [0xFF, 0xFE, 0, 0] data byteorder) (utf32DecodeX data byteorder (decH E errors) final n) y
theorem utf32ExDec_iff {E n a} {y : Py (Str × Nat × Int)} : Utf32ExDecAt E n a y ↔ y = utf32ExDec E n a :=
  count_iff fun o => buffer_iff fun data => errors_iff fun errors => order_iff fun byteorder => final_iff fun final => decodedEx_iff

/-- `codec_tuple(x, len)` -/
def Pair {α : Type} (r : Py α) (len : Nat) (y : Py (α × Nat)) : Prop := Then r y fun v => y = .ok (v, len)
theorem pair_iff {α : Type} {r : Py α} {len y} : Pair r len y ↔ y = Codecs.codecTuple r len := by
  rw [Pair, then_iff (k := fun v => .ok (v, len)) fun _ => Iff.rfl]; cases r <;> rfl

/-- `_codecs_latin_1_decode_impl`, _codecsmodule.c:535-541. -/
def latin1Dec : Fn (Str × Nat) := fun E n a =>
  (count "latin_1_decode" 2 a).bind fun o =>
  (bufferOf o).bind fun data =>
  (errorsArg "latin_1_decode" a[1]?).bind fun errors =>
  Codecs.codecTuple ((latin1DecodeC data (decH E errors)).map (·.1)) data.length
def Latin1DecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat)) : Prop :=
  Count "latin_1_decode" 2 a y fun o =>
  Buffer o y fun data =>
  Errors "latin_1_decode" a[1]? y fun errors =>
  Pair ((latin1DecodeC data (decH E errors)).map (·.1)) data.length y
theorem latin1Dec_iff {E n a} {y : Py (Str × Nat)} : Latin1DecAt E n a y ↔ y = latin1Dec E n a :=
  count_iff fun o => buffer_iff fun data => errors_iff fun errors => pair_iff

/-- `_codecs_ascii_decode_impl`, _codecsmodule.c:551-557. -/
def asciiDec : Fn (Str × Nat) := fun E n a =>
  (count "ascii_decode" 2 a).bind fun o =>
  (bufferOf o).bind fun data =>
  (errorsArg "ascii_decode" a[1]?).bind fun errors =>
  Codecs.codecTuple (asciiDecodeX data (decH E errors) n) data.length
def AsciiDecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat)) : Prop :=
  Count "ascii_decode" 2 a y fun o =>
  Buffer o y fun data =>
  Errors "ascii_decode" a[1]? y fun errors =>
  Pair (asciiDecodeX data (decH E errors) n) data.length y
theorem asciiDec_iff {E n a} {y : Py (Str × Nat)} : AsciiDecAt E n a y ↔ y = asciiDec E n a :=
  count_iff fun o => buffer_iff fun data => errors_iff fun errors => pair_iff

/-- `_codecs_charmap_decode_impl`, _codecsmodule.c:568-579. -/
def charmapDec : Fn (Str × Nat) := fun E n a =>
  (count "charmap_decode" 3 a).bind fun o =>
  (bufferOf o).bind fun data =>
  (errorsArg "charmap_decode" a[1]?).bind fun errors =>
  let mapping := decMapOf a[2]?
  Codecs.codecTuple (charmapDecodeC data mapping (decH E errors) n) data.length
def CharmapDecAt (E : Env) (n : Nat) (a : List O) (y : Py (Str × Nat)) : Prop :=
  Count "charmap_decode" 3 a y fun o =>
  Buffer o y fun data =>
  Errors "charmap_decode" a[1]? y fun errors =>
  UsesDec a[2]? fun mapping =>
  Pair (charmapDecodeC data mapping (decH E errors) n) data.length y
theorem charmapDec_iff {E n a} {y : Py (Str × Nat)} : CharmapDecAt E n a y ↔ y = charmapDec E n a :=
  count_iff fun o => buffer_iff fun data => errors_iff fun errors => usesDec_iff (k := fun mapping => Codecs.codecTuple (charmapDecodeC data mapping (decH E errors) n) data.length) fun mapping => pair_iff

/-! ### The encoders -/

/-- `_codecs_readbuffer_encode_impl`, _codecsmodule.c:655-661. -/
def readbufferEnc : Fn (Bytes × Nat) := fun E n a =>
  (count "readbuffer_encode" 2 a).bind fun o =>
  (bufferOrText o).bind fun data =>
  (errorsArg "readbuffer_encode" a[1]?).bind fun errors =>
  Codecs.codecTuple ((.ok data : Py Bytes)) data.length
def ReadbufferEncAt (E : Env) (n : Nat) (a : List O) (y : Py (Bytes × Nat)) : Prop :=
  Count "readbuffer_encode" 2 a y fun o =>
  BufferOrText o y fun data =>
  Errors "readbuffer_encode" a[1]? y fun errors =>
  Pair ((.ok data : Py Bytes)) data.length y
theorem readbufferEnc_iff {E n a} {y : Py (Bytes × Nat)} : ReadbufferEncAt E n a y ↔ y = readbufferEnc E n a :=
  count_iff fun o => bufferOrText_iff fun data => errors_iff fun errors => pair_iff

/-- `_codecs_utf_7_encode_impl`, _codecsmodule.c:671-677. -/
def utf7Enc : Fn (Bytes × Nat) := fun E n a =>
  (count "utf_7_encode" 2 a).bind fun o =>
  (textArg "utf_7_encode" "argument 1" o).bind fun s =>
  (errorsArg "utf_7_encode" a[1]?).bind fun errors =>
  Codecs.codecTuple ((.ok (utf7Encode s) : Py Bytes)) s.length
def Utf7EncAt (E : Env) (n : Nat) (a : List O) (y : Py (Bytes × Nat)) : Prop :=
  Count "utf_7_encode" 2 a y fun o =>
  Text "utf_7_encode" "argument 1" o y fun s =>
  Errors "utf_7_encode" a[1]? y fun errors =>
  Pair ((.ok (utf7Encode s) : Py Bytes)) s.length y
theorem utf7Enc_iff {E n a} {y : Py (Bytes × Nat)} : Utf7EncAt E n a y ↔ y = utf7Enc E n a :=
  count_iff fun o => text_iff fun s => errors_iff fun errors => pair_iff

/-- `_codecs_utf_8_encode_impl`, _codecsmodule.c:687-693. -/
def utf8Enc : Fn (Bytes × Nat) := fun E n a =>
  (count "utf_8_encode" 2 a).bind fun o =>
  (textArg "utf_8_encode" "argument 1" o).bind fun s =>
  (errorsArg "utf_8_encode" a[1]?).bind fun errors =>
  Codecs.codecTuple (utf8EncodeLoopX s (encH E errors) E.name n [] 0 s []) s.length
def Utf8EncAt (E : Env) (n : Nat) (a : List O) (y : Py (Bytes × Nat)) : Prop :=
  Count "utf_8_encode" 2 a y fun o =>
  Text "utf_8_encode" "argument 1" o y fun s =>
  Errors "utf_8_encode" a[1]? y fun errors =>
  Pair (utf8EncodeLoopX s (encH E errors) E.name n [] 0 s []) s.length y
theorem utf8Enc_iff {E n a} {y : Py (Bytes × Nat)} : Utf8EncAt E n a y ↔ y = utf8Enc E n a :=
  count_iff fun o => text_iff fun s => errors_iff fun errors => pair_iff

/-- `_codecs_utf_16_encode_impl`, _codecsmodule.c:711-717. -/
def utf16Enc : Fn (Bytes × Nat) := fun E n a =>
  (count "utf_16_encode" 3 a).bind fun o =>
  (textArg "utf_16_encode" "argument 1" o).bind fun s =>
  (errorsArg "utf_16_encode" a[1]?).bind fun errors =>
  (orderArg a[2]?).bind fun byteorder =>
  Codecs.codecTuple ((utf16Encode315 s byteorder (encH E errors) E.name n).2) s.length
def Utf16EncAt (E : Env) (n : Nat) (a : List O) (y : Py (Bytes × Nat)) : Prop :=
  Count "utf_16_encode" 3 a y fun o =>
  Text "utf_16_encode" "argument 1" o y fun s =>
  Errors "utf_16_encode" a[1]? y fun errors =>
  Order a[2]? y fun byteorder =>
  Pair ((utf16Encode315 s byteorder (encH E errors) E.name n).2) s.length y
theorem utf16Enc_iff {E n a} {y : Py (Bytes × Nat)} : Utf16EncAt E n a y ↔ y = utf16Enc E n a :=
  count_iff fun o => text_iff fun s => errors_iff fun errors => order_iff fun byteorder => pair_iff

/-- `_codecs_utf_16_le_encode_impl`, _codecsmodule.c:727-733. -/
def utf16LeEnc : Fn (Bytes × Nat) := fun E n a =>
  (count "utf_16_le_encode" 2 a).bind fun o =>
  (textArg "utf_16_le_encode" "argument 1" o).bind fun s =>
  (errorsArg "utf_16_le_encode" a[1]?).bind fun errors =>
  Codecs.codecTuple ((utf16Encode315 s (-1) (encH E errors) E.name n).2) s.length
def Utf16LeEncAt (E : Env) (n : Nat) (a : List O) (y : Py (Bytes × Nat)) : Prop :=
  Count "utf_16_le_encode" 2 a y fun o =>
  Text "utf_16_le_encode" "argument 1" o y fun s =>
  Errors "utf_16_le_encode" a[1]? y fun errors =>
  Pair ((utf16Encode315 s (-1) (encH E errors) E.name n).2) s.length y
theorem utf16LeEnc_iff {E n a} {y : Py (Bytes × Nat)} : Utf16LeEncAt E n a y ↔ y = utf16LeEnc E n a :=
  count_iff fun o => text_iff fun s => errors_iff fun errors => pair_iff

/-- `_codecs_utf_16_be_encode_impl`, _codecsmodule.c:743-749. -/
def utf16BeEnc : Fn (Bytes × Nat) := fun E n a =>
  (count "utf_16_be_encode" 2 a).bind fun o =>
  (textArg "utf_16_be_encode" "argument 1" o).bind fun s =>
  (errorsArg "utf_16_be_encode" a[1]?).bind fun errors =>
  Codecs.codecTuple ((utf16Encode315 s 1 (encH E errors) E.name n).2) s.length
def Utf16BeEncAt (E : Env) (n : Nat) (a : List O) (y : Py (Bytes × Nat)) : Prop :=
  Count "utf_16_be_encode" 2 a y fun o =>
  Text "utf_16_be_encode" "argument 1" o y fun s =>
  Errors "utf_16_be_encode" a[1]? y fun errors =>
  Pair ((utf16Encode315 s 1 (encH E errors) E.name n).2) s.length y
theorem utf16BeEnc_iff {E n a} {y : Py (Bytes × Nat)} : Utf16BeEncAt E n a y ↔ y = utf16BeEnc E n a :=
  count_iff fun o => text_iff fun s => errors_iff fun errors => pair_iff

/-- `_codecs_utf_32_encode_impl`, _codecsmodule.c:767-773. -/
def utf32Enc : Fn (Bytes × Nat) := fun E n a =>
  (count "utf_32_encode" 3 a).bind fun o =>
  (textArg "utf_32_encode" "argument 1" o).bind fun s =>
  (errorsArg "utf_32_encode" a[1]?).bind fun errors =>
  (orderArg a[2]?).bind fun byteorder =>
  Codecs.codecTuple ((utf32Encode315 s byteorder (encH E errors) E.name n).2) s.length
def Utf32EncAt (E : Env) (n : Nat) (a : List O) (y : Py (Bytes × Nat)) : Prop :=
  Count "utf_32_encode" 3 a y fun o =>
  Text "utf_32_encode" "argument 1" o y fun s =>
  Errors "utf_32_encode" a[1]? y fun errors =>
  Order a[2]? y fun byteorder =>
  Pair ((utf32Encode315 s byteorder (encH E errors) E.name n).2) s.length y
theorem utf32Enc_iff {E n a} {y : Py (Bytes × Nat)} : Utf32EncAt E n a y ↔ y = utf32Enc E n a :=
  count_iff fun o => text_iff fun s => errors_iff fun errors => order_iff fun byteorder => pair_iff

/-- `_codecs_utf_32_le_encode_impl`, _codecsmodule.c:783-789. -/
def utf32LeEnc : Fn (Bytes × Nat) := fun E n a =>
  (count "utf_32_le_encode" 2 a).bind fun o =>
  (textArg "utf_32_le_encode" "argument 1" o).bind fun s =>
  (errorsArg "utf_32_le_encode" a[1]?).bind fun errors =>
  Codecs.codecTuple ((utf32Encode315 s (-1) (encH E errors) E.name n).2) s.length
def Utf32LeEncAt (E : Env) (n : Nat) (a : List O) (y : Py (Bytes × Nat)) : Prop :=
  Count "utf_32_le_encode" 2 a y fun o =>
  Text "utf_32_le_encode" "argument 1" o y fun s =>
  Errors "utf_32_le_encode" a[1]? y fun errors =>
  Pair ((utf32Encode315 s (-1) (encH E errors) E.name n).2) s.length y
theorem utf32LeEnc_iff {E n a} {y : Py (Bytes × Nat)} : Utf32LeEncAt E n a y ↔ y = utf32LeEnc E n a :=
  count_iff fun o => text_iff fun s => errors_iff fun errors => pair_iff

/-- `_codecs_utf_32_be_encode_impl`, _codecsmodule.c:799-805. -/
def utf32BeEnc : Fn (Bytes × Nat) := fun E n a =>
  (count "utf_32_be_encode" 2 a).bind fun o =>
  (textArg "utf_32_be_encode" "argument 1" o).bind fun s =>
  (errorsArg "utf_32_be_encode" a[1]?).bind fun errors =>
  Codecs.codecTuple ((utf32Encode315 s 1 (encH E errors) E.name n).2) s.length
def Utf32BeEncAt (E : Env) (n : Nat) (a : List O) (y : Py (Bytes × Nat)) : Prop :=
  Count "utf_32_be_encode" 2 a y fun o =>
  Text "utf_32_be_encode" "argument 1" o y fun s =>
  Errors "utf_32_be_encode" a[1]? y fun errors =>
  Pair ((utf32Encode315 s 1 (encH E errors) E.name n).2) s.length y
theorem utf32BeEnc_iff {E n a} {y : Py (Bytes × Nat)} : Utf32BeEncAt E n a y ↔ y = utf32BeEnc E n a :=
  count_iff fun o => text_iff fun s => errors_iff fun errors => pair_iff

/-- `_codecs_unicode_escape_encode_impl`, _codecsmodule.c:815-821. -/
def uniEscEnc : Fn (Bytes × Nat) := fun E n a =>
  (count "unicode_escape_encode" 2 a).bind fun o =>
  (textArg "unicode_escape_encode" "argument 1" o).bind fun s =>
  (errorsArg "unicode_escape_encode" a[1]?).bind fun errors =>
  Codecs.codecTuple ((.ok (unicodeEscapeEncode s) : Py Bytes)) s.length
def UniEscEncAt (E : Env) (n : Nat) (a : List O) (y : Py (Bytes × Nat)) : Prop :=
  Count "unicode_escape_encode" 2 a y fun o =>
  Text "unicode_escape_encode" "argument 1" o y fun s =>
  Errors "unicode_escape_encode" a[1]? y fun errors =>
  Pair ((.ok (unicodeEscapeEncode s) : Py Bytes)) s.length y
theorem uniEscEnc_iff {E n a} {y : Py (Bytes × Nat)} : UniEscEncAt E n a y ↔ y = uniEscEnc E n a :=
  count_iff fun o => text_iff fun s => errors_iff fun errors => pair_iff

/-- `_codecs_raw_unicode_escape_encode_impl`, _codecsmodule.c:831-837. -/
def rawEscEnc : Fn (Bytes × Nat) := fun E n a =>
  (count "raw_unicode_escape_encode" 2 a).bind fun o =>
  (textArg "raw_unicode_escape_encode" "argument 1" o).bind fun s =>
  (errorsArg "raw_unicode_escape_encode" a[1]?).bind fun errors =>
  Codecs.codecTuple ((.ok (rawEscapeEncode s) : Py Bytes)) s.length
def RawEscEncAt (E : Env) (n : Nat) (a : List O) (y : Py (Bytes × Nat)) : Prop :=
  Count "raw_unicode_escape_encode" 2 a y fun o =>
  Text "raw_unicode_escape_encode" "argument 1" o y fun s =>
  Errors "raw_unicode_escape_encode" a[1]? y fun errors =>
  Pair ((.ok (rawEscapeEncode s) : Py Bytes)) s.length y
theorem rawEscEnc_iff {E n a} {y : Py (Bytes × Nat)} : RawEscEncAt E n a y ↔ y = rawEscEnc E n a :=
  count_iff fun o => text_iff fun s => errors_iff fun errors => pair_iff

/-- `_codecs_latin_1_encode_impl`, _codecsmodule.c:847-853. -/
def latin1Enc : Fn (Bytes × Nat) := fun E n a =>
  (count "latin_1_encode" 2 a).bind fun o =>
  (textArg "latin_1_encode" "argument 1" o).bind fun s =>
  (errorsArg "latin_1_encode" a[1]?).bind fun errors =>
  Codecs.codecTuple (ucs1Api 256 (.str s) (encH E errors) E.name n) s.length
def Latin1EncAt (E : Env) (n : Nat) (a : List O) (y : Py (Bytes × Nat)) : Prop :=
  Count "latin_1_encode" 2 a y fun o =>
  Text "latin_1_encode" "argument 1" o y fun s =>
  Errors "latin_1_encode" a[1]? y fun errors =>
  Pair (ucs1Api 256 (.str s) (encH E errors) E.name n) s.length y
theorem latin1Enc_iff {E n a} {y : Py (Bytes × Nat)} : Latin1EncAt E n a y ↔ y = latin1Enc E n a :=
  count_iff fun o => text_iff fun s => errors_iff fun errors => pair_iff

/-- `_codecs_ascii_encode_impl`, _codecsmodule.c:863-869. -/
def asciiEnc : Fn (Bytes × Nat) := fun E n a =>
  (count "ascii_encode" 2 a).bind fun o =>
  (textArg "ascii_encode" "argument 1" o).bind fun s =>
  (errorsArg "ascii_encode" a[1]?).bind fun errors =>
  Codecs.codecTuple (ucs1Api 128 (.str s) (encH E errors) E.name n) s.length
def AsciiEncAt (E : Env) (n : Nat) (a : List O) (y : Py (Bytes × Nat)) : Prop :=
  Count "ascii_encode" 2 a y fun o =>
  Text "ascii_encode" "argument 1" o y fun s =>
  Errors "ascii_encode" a[1]? y fun errors =>
  Pair (ucs1Api 128 (.str s) (encH E errors) E.name n) s.length y
theorem asciiEnc_iff {E n a} {y : Py (Bytes × Nat)} : AsciiEncAt E n a y ↔ y = asciiEnc E n a :=
  count_iff fun o => text_iff fun s => errors_iff fun errors => pair_iff

/-- `_codecs_charmap_encode_impl`, _codecsmodule.c:880-889. -/
def charmapEnc : Fn (Bytes × Nat) := fun E n a =>
  (count "charmap_encode" 3 a).bind fun o =>
  (textArg "charmap_encode" "argument 1" o).bind fun s =>
  (errorsArg "charmap_encode" a[1]?).bind fun errors =>
  let mapping := encMapOf a[2]?
  Codecs.codecTuple (charmapEncodeC s mapping (encH E errors) E.name n) s.length
def CharmapEncAt (E : Env) (n : Nat) (a : List O) (y : Py (Bytes × Nat)) : Prop :=
  Count "charmap_encode" 3 a y fun o =>
  Text "charmap_encode" "argument 1" o y fun s =>
  Errors "charmap_encode" a[1]? y fun errors =>
  UsesEnc a[2]? fun mapping =>
  Pair (charmapEncodeC s mapping (encH E errors) E.name n) s.length y
theorem charmapEnc_iff {E n a} {y : Py (Bytes × Nat)} : CharmapEncAt E n a y ↔ y = charmapEnc E n a :=
  count_iff fun o => text_iff fun s => errors_iff fun errors => usesEnc_iff (k := fun mapping => Codecs.codecTuple (charmapEncodeC s mapping (encH E errors) E.name n) s.length) fun mapping => pair_iff

/-- `_codecs_charmap_build_impl`, _codecsmodule.c:898-902, for its one argument. -/
def charmapBuild (o : O) : Py EMap := (textArg "charmap_build" "argument" o).bind fun map => CmBuild.buildEncodingMapC (.str map)
def CharmapBuildAt (o : O) (y : Py EMap) : Prop :=
  Text "charmap_build" "argument" o y fun map => (map = [] → y = .error (.typeError "bad argument type for built-in operation")) ∧ (map ≠ [] → y = .ok (buildEncodingMap map))
theorem charmapBuild_iff {o y} : CharmapBuildAt o y ↔ y = charmapBuild o := text_iff fun map => by
  unfold CmBuild.buildEncodingMapC
  by_cases h : map = [] <;> simp [h]

/-! ### encode and decode -/

open Codecs in
/-- `encoding: str(c_default="NULL")` and `errors`, given or left out; None is no text. -/
def nameArg (fn arg : String) : Option O → Py (Option Str)
  | none => .ok none
  | some o => match o.text with | none => .error (badArg fn arg "str" o) | some t => (cText t).map some
def Name {β} (fn arg : String) (o : Option O) (y : Py β) (K : Option Str → Prop) : Prop :=
  (o = none → K none) ∧ ∀ v, o = some v → Text fn arg v y fun t => CText t y fun t => K (some t)
theorem name_iff {β} {fn arg o} {y : Py β} {K} {k : Option Str → Py β} (h : ∀ v, K v ↔ y = k v) : Name fn arg o y K ↔ y = (nameArg fn arg o).bind k := by
  unfold Name nameArg
  cases o with
  | none => simp [Except.bind, h]
  | some v =>
    have := text_iff (fn := fn) (arg := arg) (o := v) (y := y) (K := fun t => CText t y fun t => K (some t)) fun t => cText_iff (t := t) (k := fun t => k (some t)) fun v => h _
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', this, textArg]
    cases v.text with
    | none => rfl
    | some t => simp only [Except.bind]; cases cText t <;> rfl
/-- What a call leaves: the registry, and the object or the exception with its notes. As long as the
arguments are converted, the registry is as it was. -/
abbrev Left := Codecs.Reg × Codecs.NPy Codecs.Val
def names (fn : String) (encoding errors : Option O) : Py (Option Str × Option Str) :=
  (nameArg fn "argument 'encoding'" encoding).bind fun c => (nameArg fn "argument 'errors'" errors).bind fun e => .ok (c, e)
/-- `PyUnicode_GetDefaultEncoding()` for NULL, and the C string of a name -/
def encodingOf : Option Str → List Nat | none => lit "utf-8" | some t => (utf8Encode t .strict).toOption.getD []
/-- `_codecs_encode_impl`, _codecsmodule.c:127-136, and `_codecs_decode_impl`, :154-163. -/
def encode (W : Codecs.World) (st : Codecs.Reg) (obj : Codecs.Val) (encoding errors : Option O) : Left :=
  match names "encode" encoding errors with
  | .error e => (st, .error ⟨e, []⟩)
  | .ok (c, e) => Codecs.pyCodecEncode W st obj (encodingOf c) e
def decode (W : Codecs.World) (st : Codecs.Reg) (obj : Codecs.Val) (encoding errors : Option O) : Left :=
  match names "decode" encoding errors with
  | .error e => (st, .error ⟨e, []⟩)
  | .ok (c, e) => Codecs.pyCodecDecode W st obj (encodingOf c) e
/-- encoding is converted before errors. An exception of this is the result, and the registry stays; else the codec
is asked, with the name in UTF-8, utf-8 when it was left out, and with errors, or without it when it was left out. -/
def CodedAt (fn : String) (codec : List Nat → Option Str → Left) (st : Codecs.Reg) (encoding errors : Option O) (y : Left) : Prop :=
  ∃ r : Py (Option Str × Option Str), (Name fn "argument 'encoding'" encoding r fun c => Name fn "argument 'errors'" errors r fun e => r = .ok (c, e)) ∧
    (∀ e, r = .error e → y = (st, .error ⟨e, []⟩)) ∧
    (∀ e, r = .ok (none, e) → y = codec (lit "utf-8") e) ∧
    ∀ t e, r = .ok (some t, e) → ∀ u, utf8Encode t .strict = .ok u → y = codec u e
theorem name_text {fn arg o t} (h : nameArg fn arg o = .ok (some t)) : ∃ u, utf8Encode t .strict = .ok u := by
  cases o with
  | none => cases h
  | some o =>
    simp only [nameArg, cText] at h
    cases q : o.text with
    | none => rw [q] at h; cases h
    | some t' =>
      rw [q] at h
      simp only at h
      cases z : utf8Encode t' .strict with
      | error e => rw [z] at h; cases h
      | ok u =>
        rw [z] at h
        by_cases w : 0 ∈ u
        · simp [w, Except.map] at h
        · simp only [w, if_false, Except.map, Except.ok.injEq, Option.some.injEq] at h
          exact ⟨u, h ▸ z⟩
theorem coded_iff {fn codec st encoding errors y} : CodedAt fn codec st encoding errors y ↔
    y = match names fn encoding errors with | .error e => (st, .error ⟨e, []⟩) | .ok (c, e) => codec (encodingOf c) e := by
  have hr : ∀ r : Py (Option Str × Option Str), (Name fn "argument 'encoding'" encoding r fun c => Name fn "argument 'errors'" errors r fun e => r = .ok (c, e)) ↔ r = names fn encoding errors :=
    fun r => name_iff fun c => name_iff fun e => Iff.rfl
  unfold CodedAt
  simp only [hr, exists_eq_left]
  cases h : names fn encoding errors with
  | error e => simp
  | ok p =>
    obtain ⟨c, e⟩ := p
    cases c with
    | none => simp [encodingOf]
    | some t =>
      have : nameArg fn "argument 'encoding'" encoding = .ok (some t) := by
        unfold names at h
        cases q : nameArg fn "argument 'encoding'" encoding with
        | error e => rw [q] at h; cases h
        | ok c =>
          rw [q] at h
          simp only [Except.bind] at h
          cases z : nameArg fn "argument 'errors'" errors with
          | error e => rw [z] at h; cases h
          | ok c => rw [z] at h; cases h; rfl
      obtain ⟨u, hu⟩ := name_text this
      simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq, false_and, and_imp, forall_eq', forall_apply_eq_imp_iff₂, encodingOf, hu, Except.toOption, Option.getD_some]
      constructor
      · intro l; exact l t e rfl rfl u hu
      · intro l t' e' h1 h2 u' h3; subst h1; subst h2; rw [hu] at h3; cases h3; exact l
abbrev Coder := Codecs.World → Codecs.Reg → Codecs.Val → Option O → Option O → Left
def EncodeLaw (p : Coder) : Prop := ∀ W st obj c e, CodedAt "encode" (Codecs.pyCodecEncode W st obj) st c e (p W st obj c e)
def DecodeLaw (p : Coder) : Prop := ∀ W st obj c e, CodedAt "decode" (Codecs.pyCodecDecode W st obj) st c e (p W st obj c e)
theorem encode_here : EncodeLaw encode := fun _ _ _ _ _ => coded_iff.2 rfl
theorem decode_here : DecodeLaw decode := fun _ _ _ _ _ => coded_iff.2 rfl

end PyLean.UnicodeObj.Wrap
