import PyLean.UnicodeObj.CodecsPyRead
import PyLean.UnicodeObj.CodecsPyStreamProps

/-! Properties of `StreamReader.read` and `StreamReader.readline` (Lib/codecs.py:457-610). Each body
is stated as the exact sequence of its steps over every world, decoder, `self.read` override,
argument and state (`Step` stops at the first exception with the state it left), the loops by
their base case and every step, and the builtin operations they use by exact equations: on values
(`ReadOpsSpec`), on `bytearray` objects, whose `+=` mutates in place (`ReadBAOpsSpec`), and the
unpacking `newchars, decodedbytes = ...` (`ReadUnpackSpec`). -/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

theorem ite_app {α β : Type} (c : Prop) [Decidable c] (f g : α → β) (x : α) :
    (if c then f else g) x = if c then f x else g x := by
  split <;> rfl

/-- `self` with one attribute changed, the world unchanged. -/
def withCb {σ : Type} (s : RS σ) (v : Val) : RS σ := ({ s.1 with charbuffer := v }, s.2)
def withBb {σ : Type} (s : RS σ) (v : Val) : RS σ := ({ s.1 with bytebuffer := v }, s.2)
def withLb {σ : Type} (s : RS σ) (v : Option (List Val)) : RS σ := ({ s.1 with linebuffer := v }, s.2)

theorem bind'_Step {S α β : Type} (x : PyS S α) (f : α → PyS S β) (s : S) :
    PyS.bind' x f s = Step x s (fun s1 a => f a s1) :=
  (Step_eq_bind x s _).symm

theorem Step_pure {S α β : Type} (a : α) (s : S) (k : S → α → S × Py β) :
    Step (PyS.pure' a) s k = k s a := rfl

theorem Step_raise {S α β : Type} (e : PyExc) (s : S) (k : S → α → S × Py β) :
    Step (PyS.raise' e) s k = (s, .error e) := rfl

theorem Step_rget {σ α β : Type} (f : RB → α) (s : RS σ) (k : RS σ → α → RS σ × Py β) :
    Step (rget f) s k = k s (f s.1) := rfl

theorem Step_rset {σ β : Type} (f : RB → RB) (s : RS σ) (k : RS σ → Unit → RS σ × Py β) :
    Step (rset f) s k = k (f s.1, s.2) () := rfl

theorem Step_Step {S α β γ : Type} (x : PyS S α) (f : α → PyS S β) (s : S) (k : S → β → S × Py γ) :
    Step (PyS.bind' x f) s k = Step x s (fun s1 a => Step (f a) s1 k) := by
  simp only [Step, PyS.bind']
  rcases x s with ⟨_, _ | _⟩ <;> rfl

theorem Step_ite {S α β : Type} (c : Prop) [Decidable c] (x y : PyS S α) (s : S)
    (k : S → α → S × Py β) :
    Step (if c then x else y) s k = if c then Step x s k else Step y s k := by
  split <;> rfl

theorem pure'_app {S α : Type} (a : α) (s : S) : PyS.pure' a s = (s, .ok a) := rfl
theorem raise'_app {S α : Type} (e : PyExc) (s : S) : (PyS.raise' e : PyS S α) s = (s, .error e) := rfl
theorem rget_app {σ α : Type} (f : RB → α) (s : RS σ) : rget f s = (s, .ok (f s.1)) := rfl
theorem rset_app {σ : Type} (f : RB → RB) (s : RS σ) : rset f s = ((f s.1, s.2), .ok ()) := rfl

theorem Step_congr {S α β : Type} (x : PyS S α) (s : S) (k1 k2 : S → α → S × Py β)
    (h : ∀ s a, k1 s a = k2 s a) : Step x s k1 = Step x s k2 := by
  simp only [Step]
  rcases x s with ⟨s1, _ | a⟩
  · rfl
  · exact h s1 a

theorem toString_str (x : String) : toString x = x := rfl

/-! ## Values that are no `bytearray` object -/

theorem deref_none {b : RB} {v : Val} (h : baAt b v = none) : deref b v = v := by
  simp only [deref, h]

theorem strJoinR_ok {σ : Type} (X : RX (RS σ)) (b : RB) (items : List Val) (ts : List Str)
    (h : items.mapM (strItemR X b) = some ts) (i : Nat) : strJoinR X b i items = .ok ts := by
  induction items generalizing ts i with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | cons v rest ih =>
    simp only [List.mapM_cons] at h
    cases hv : strItemR X b v with
    | none => simp [hv] at h
    | some x =>
      cases hr : rest.mapM (strItemR X b) with
      | none => simp [hv, hr] at h
      | some r =>
        simp [hv, hr] at h
        subst h
        simp only [strJoinR, hv, ih r hr (i + 1), bind, Except.bind, pure, Except.pure]

theorem strJoinR_bad {σ : Type} (X : RX (RS σ)) (b : RB) (pre : List Val) (ts : List Str) (v : Val)
    (rest : List Val) (hp : pre.mapM (strItemR X b) = some ts) (hv : strItemR X b v = none) (i : Nat) :
    strJoinR X b i (pre ++ v :: rest) = .error (.typeError
      s!"sequence item {i + pre.length}: expected str instance, {String.ofList (cutUtf8 80 v.tpName.toList)} found") := by
  induction pre generalizing ts i with
  | nil => simp only [List.nil_append, strJoinR, hv, List.length_nil, Nat.add_zero]
  | cons x xs ih =>
    simp only [List.mapM_cons] at hp
    cases hx : strItemR X b x with
    | none => simp [hx] at hp
    | some y =>
      cases hr : xs.mapM (strItemR X b) with
      | none => simp [hx, hr] at hp
      | some r =>
        have e : i + 1 + xs.length = i + (x :: xs).length := by simp only [List.length_cons]; omega
        simp only [List.cons_append, strJoinR, hx, ih r hr (i + 1), bind, Except.bind, e]

/-- **The operations `read`/`readline` apply to values that are no `bytearray` object.**
* `a op b` with an ordering `op`: two ints (`True`/`False` count as 1/0) compare exactly; a user
  object (not a `bytearray` object) decides through the hook, given the operands themselves; any
  other pair raises `TypeError("'op' not supported between instances of 'A' and 'B'")`;
* `len(v)`: the length of a `str`/`bytes`, `TypeError("object of type 'T' has no len()")` for `None`;
* `v[:stop]` of a `str`/`bytes` converts `stop` first (`_PyEval_SliceIndex`): `None` is no bound,
  an `int` its value, a user object goes to `__index__` (its answer, or its exception with the state
  it left), and a `str`, `bytes`, `bytearray` or tuple raises
  `TypeError("slice indices must be integers or have an __index__ method")`; the result is the
  prefix up to the clamped stop (from the end for a negative stop, the whole value for no bound),
  the same type; `None` is not subscriptable;
* `a += b`: `str` + `str`, `bytes` + bytes concatenate; `str` + other raises "can only concatenate
  str (not "T") to str", `bytes` + other "can't concat T to bytes"; `None` + anything "unsupported
  operand type(s) for +=";
* `v.splitlines(keepends=k)` of a `str` is `StrSearch.strSplitlines`, of `bytes` `bytesSplitlines`;
  `None` raises `AttributeError`;
* `sep.join(arg)` of a `str` `sep` evaluates `arg` and, over a list whose items all pass
  `PyUnicode_Check` (`strItemR`: a `str`, or an instance of a `str` subclass, read as its characters
  `RX.strSub`, never `True`/`False`, `bytes`, a `bytearray` object, `int`, `None` or a tuple),
  answers their characters joined by `sep`, and the first item `i` that does not pass raises
  "sequence item i: expected str instance, T found"; over `None` it raises "can only join an
  iterable"; `b''.join` of a list whose first item is a user object whose buffer request fails (the
  hook answers `none` or raises) raises "sequence item 0: expected a bytes-like object, T found" in
  the state the hook left, the hook's own exception replaced (Objects/stringlib/join.h:65-71); for a
  user `sep` the callee `sep.join` is loaded (its hook, which may change the state) before `arg` is
  evaluated, and the loaded callable then runs on `arg`'s value; `None.join` raises
  `AttributeError` without evaluating `arg`;
* `a != b` on two `str`s or two `bytes` compares content;
* the `\r` test: a `str` or `bytes` ending in `\r` (not `None`, an `int`, `True`, `False` or a
  tuple); for an instance of a `str` subclass the truth of its `data.endswith("\r")` method call,
  for a `bytes` subclass that of `data.endswith(b"\r")`, each run once with its state and exception;
  any other user object is false.
None of them changes the state unless a hook runs. -/
def ReadOpsSpec : Prop :=
  ∀ (σ : Type) (H : Hooks (RS σ)) (X : RX (RS σ)) (s : RS σ),
    (∀ op (x y : Int), cmpR X op (.int x) (.int y) s = (s, .ok (cmpInt op x y))) ∧
    (∀ op x, cmpR X op (.int x) vTrue s = (s, .ok (cmpInt op x 1))) ∧
    (∀ op a b, baAt s.1 a = none → (intOf a).isNone → plainUser a = true →
      cmpR X op a b s = X.cmp op a b s) ∧
    (∀ op (t : Str) (x : Int), cmpR X op (.str t) (.int x) s =
      (s, .error (.typeError s!"'{op}' not supported between instances of 'str' and 'int'"))) ∧
    (∀ op (x : Int), cmpR X op .none (.int x) s =
      (s, .error (.typeError s!"'{op}' not supported between instances of 'NoneType' and 'int'"))) ∧
    (∀ t : Str, lenR X (.str t) s = (s, .ok t.length)) ∧
    (∀ t : Bytes, lenR X (.bytes t) s = (s, .ok t.length)) ∧
    (lenR X .none s = (s, .error (.typeError "object of type 'NoneType' has no len()"))) ∧
    (∀ t : Str, ∀ n : Int, sliceToR H X (.str t) (.int n) s =
      (s, .ok (.str (t.take (if n < 0 then (n + t.length).toNat else min n.toNat t.length))))) ∧
    (∀ t : Bytes, ∀ n : Int, sliceToR H X (.bytes t) (.int n) s =
      (s, .ok (.bytes (t.take (if n < 0 then (n + t.length).toNat else min n.toNat t.length))))) ∧
    (sliceIdxR H .none s = (s, .ok none)) ∧
    (∀ n : Int, sliceIdxR H (.int n) s = (s, .ok (some n))) ∧
    (∀ v, baAt s.1 v = none → userV v = true →
      sliceIdxR H v s = Step (H.index v) s fun s1 n => Done s1 (some n)) ∧
    (∀ t : Str, sliceIdxR H (.str t) s = (s, .error (.typeError sliceIdxMsg))) ∧
    (∀ t : Bytes, sliceIdxR H (.bytes t) s = (s, .error (.typeError sliceIdxMsg))) ∧
    (∀ i xs, sliceIdxR H (.tuple i xs true) s = (s, .error (.typeError sliceIdxMsg))) ∧
    (sliceIdxMsg = "slice indices must be integers or have an __index__ method") ∧
    (∀ (t : Str) v, sliceToR H X (.str t) v s =
      Step (sliceIdxR H v) s fun s1 i => Done s1 (.str (t.take (stopOf i t.length)))) ∧
    (∀ (t : Bytes) v, sliceToR H X (.bytes t) v s =
      Step (sliceIdxR H v) s fun s1 i => Done s1 (.bytes (t.take (stopOf i t.length)))) ∧
    (∀ (t : Str) v, sliceFromR H (.str t) v s =
      Step (sliceIdxR H v) s fun s1 i => Done s1 (.str (t.drop (startOf i t.length)))) ∧
    (∀ (t : Bytes) v, sliceFromR H (.bytes t) v s =
      Step (sliceIdxR H v) s fun s1 i => Done s1 (.bytes (t.drop (startOf i t.length)))) ∧
    (∀ len, stopOf none len = len) ∧
    (∀ (n : Int) len, stopOf (some n) len = if n < 0 then (n + len).toNat else min n.toNat len) ∧
    (∀ n : Int, sliceToR H X .none (.int n) s =
      (s, .error (.typeError "'NoneType' object is not subscriptable"))) ∧
    (∀ x y : Str, iaddR X (.str x) (.str y) s = (s, .ok (.str (x ++ y)))) ∧
    (∀ x y : Bytes, iaddR X (.bytes x) (.bytes y) s = (s, .ok (.bytes (x ++ y)))) ∧
    (∀ x : Str, ∀ y : Bytes, iaddR X (.str x) (.bytes y) s =
      (s, .error (.typeError "can only concatenate str (not \"bytes\") to str"))) ∧
    (∀ x : Bytes, ∀ y : Str, iaddR X (.bytes x) (.str y) s =
      (s, .error (.typeError "can't concat str to bytes"))) ∧
    (∀ y : Str, iaddR X .none (.str y) s =
      (s, .error (.typeError "unsupported operand type(s) for +=: 'NoneType' and 'str'"))) ∧
    (∀ x y : Str, addR H (.str x) (.str y) s = (s, .ok (.str (x ++ y)))) ∧
    (∀ (x : Str) k, splitR X (.str x) k s = (s, .ok ((StrSearch.strSplitlines x k).map .str))) ∧
    (∀ (x : Bytes) k, splitR X (.bytes x) k s = (s, .ok ((StrSearch.bytesSplitlines x k).map .bytes))) ∧
    (∀ k, splitR X .none k s =
      (s, .error (.named "AttributeError" "'NoneType' object has no attribute 'splitlines'"))) ∧
    (∀ (sep : Str) (arg : PyS (RS σ) (Option (List Val))), joinR X (.str sep) arg s =
      Step arg s fun s1 a => match a with
        | some items => match strJoinR X s1.1 0 items with
          | .ok xs => Done s1 (.str (sep.intercalate xs))
          | .error e => (s1, .error e)
        | none => (s1, .error (.typeError "can only join an iterable"))) ∧
    (∀ (sep : Str) (items : List Val) (ts : List Str), items.mapM (strItemR X s.1) = some ts →
      joinR X (.str sep) (pure (some items)) s = (s, .ok (.str (sep.intercalate ts)))) ∧
    (∀ (sep : Str) (pre : List Val) (ts : List Str) (v : Val) (rest : List Val),
      pre.mapM (strItemR X s.1) = some ts → strItemR X s.1 v = none →
      joinR X (.str sep) (pure (some (pre ++ v :: rest))) s =
        (s, .error (.typeError
          s!"sequence item {pre.length}: expected str instance, {String.ofList (cutUtf8 80 v.tpName.toList)} found"))) ∧
    (∀ t, strItemR X s.1 (.str t) = some t) ∧
    (∀ i tp, baAt s.1 (.obj i tp) = none → (intOf (.obj i tp)).isNone →
      strItemR X s.1 (.obj i tp) = X.strSub (.obj i tp)) ∧
    (strItemR X s.1 vTrue = none) ∧ (strItemR X s.1 vFalse = none) ∧
    (∀ t, strItemR X s.1 (.bytes t) = none) ∧ (∀ t, strItemR X s.1 (.bytearray t) = none) ∧
    (∀ n, strItemR X s.1 (.int n) = none) ∧ (strItemR X s.1 .none = none) ∧
    (∀ i xs e, strItemR X s.1 (.tuple i xs e) = none) ∧
    (∀ (sep : Bytes) (i : Nat) (t : String) (rest : List Val) (s1 : RS σ),
      baAt s.1 (.obj i t) = none → (intOf (.obj i t)).isNone →
      ((∃ e, X.buffer (.obj i t) s = (s1, .error e)) ∨ X.buffer (.obj i t) s = (s1, .ok none)) →
      joinR X (.bytes sep) (pure (some (.obj i t :: rest))) s =
        (s1, .error (.typeError
          s!"sequence item 0: expected a bytes-like object, {String.ofList (cutUtf8 80 t.toList)} found"))) ∧
    (∀ v (arg : PyS (RS σ) (Option (List Val))), baAt s.1 v = none → userV v = true → joinR X v arg s =
      Step (X.join v) s fun s1 f => Step arg s1 fun s2 a => f a s2) ∧
    (∀ (arg : PyS (RS σ) (Option (List Val))), joinR X .none arg s =
      (s, .error (.named "AttributeError" "'NoneType' object has no attribute 'join'"))) ∧
    (∀ x y : Str, neR X (.str x) (.str y) s = (s, .ok (x != y))) ∧
    (∀ x y : Bytes, neR X (.bytes x) (.bytes y) s = (s, .ok (x != y))) ∧
    (∀ t : Str, endsR H X (.str t) s = (s, .ok (t.getLast? == some 13))) ∧
    (∀ t : Bytes, endsR H X (.bytes t) s = (s, .ok (t.getLast? == some 13))) ∧
    (∀ i tp t, baAt s.1 (.obj i tp) = none → (intOf (.obj i tp)).isNone → X.strSub (.obj i tp) = some t →
      endsR H X (.obj i tp) s =
        Step (H.method (.obj i tp) "endswith" [.str [13]]) s fun s1 r => truthV H r s1) ∧
    (∀ i tp, baAt s.1 (.obj i tp) = none → (intOf (.obj i tp)).isNone → X.strSub (.obj i tp) = none →
      X.bytesSub (.obj i tp) = true →
      endsR H X (.obj i tp) s =
        Step (H.method (.obj i tp) "endswith" [.bytes [13]]) s fun s1 r => truthV H r s1) ∧
    (∀ i tp, baAt s.1 (.obj i tp) = none → (intOf (.obj i tp)).isNone → X.strSub (.obj i tp) = none →
      X.bytesSub (.obj i tp) = false → endsR H X (.obj i tp) s = (s, .ok false)) ∧
    (endsR H X vTrue s = (s, .ok false)) ∧ (endsR H X vFalse s = (s, .ok false)) ∧
    (∀ n, endsR H X (.int n) s = (s, .ok false)) ∧
    (endsR H X .none s = (s, .ok false)) ∧
    (∀ i xs e, endsR H X (.tuple i xs e) s = (s, .ok false)) ∧
    (item0L ([] : List Val) s = (s, .error (.indexError "list index out of range"))) ∧
    (∀ x xs, item0L (x :: xs) s = (s, .ok x))

theorem readOpsSpec_proven : ReadOpsSpec := by
  intro σ H X s
  refine ⟨fun _ _ _ => rfl, fun op x => ?c2, fun op a b hb ha hu => ?c3, fun op t x => ?c4,
    fun op x => ?c5, fun _ => rfl, fun _ => rfl, rfl, fun t n => ?c9, fun t n => ?c10,
    rfl, fun _ => rfl, fun v hb hv => ?ci, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl,
    fun t v => ?st1, fun t v => ?st2, fun t v => ?sf1, fun t v => ?sf2, fun _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => ?ia3, fun _ _ => ?ia4, fun _ => ?ia5,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun sep arg => ?c20, fun sep items ts h => ?c21, fun sep pre ts v rest hp hv => ?c22,
    fun _ => rfl, fun i tp hb h => ?csi, ?cst, ?csf, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
    fun _ _ _ => rfl, fun sep i t rest s1 hb hio hbuf => ?cj,
    fun v arg hb hv => ?cu, fun arg => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i tp t hb hi hs => ?ce1, fun i tp hb hi hs hbs => ?ce2, fun i tp hb hi hs hbs => ?ce3,
    ?cet, ?cef, fun _ => rfl, rfl, fun _ _ _ => rfl, rfl, fun _ _ => rfl⟩
  case c2 => simp [cmpR, deref, baAt, vTrue, intOf]
  case c3 =>
    simp only [Option.isNone_iff_eq_none] at ha
    simp only [cmpR, deref_none hb, ha]
    simp [hu]
  case c4 =>
    simp only [cmpR, deref, baAt, intOf, plainUser, userV, isTup, Val.tpName, Val.tpCut, tpCutS, utf8CutN, Bool.false_and,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, toString_str, String.append_assoc]
    congr
    all_goals decide +kernel
  case c5 =>
    simp only [cmpR, deref, baAt, intOf, plainUser, userV, isTup, Val.tpName, Val.tpCut, tpCutS, utf8CutN, Bool.false_and,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, toString_str, String.append_assoc]
    congr
    all_goals decide +kernel
  case c9 => simp only [sliceToR, baAt, sliceIdxR, deref, sliceIdx, stopOf, PyS.bind_eq, PyS.bind',
    PyS.pure_eq, PyS.pure']
  case c10 => simp only [sliceToR, baAt, sliceIdxR, deref, sliceIdx, stopOf, PyS.bind_eq, PyS.bind',
    PyS.pure_eq, PyS.pure']
  case ci =>
    simp only [sliceIdxR, deref_none hb]
    rcases v with _ | _ | _ | _ | _ | ⟨i, xs, _ | _⟩ | ⟨i, t⟩
    all_goals first
      | (simp [userV] at hv; done)
      | simp only [sliceIdx, userV, ↓reduceIte, PyS.bind_eq, PyS.pure_eq, bind'_Step, pure'_app, Done]
  case st1 => simp only [sliceToR, baAt, PyS.bind_eq, PyS.pure_eq, bind'_Step, pure'_app, Done]
  case st2 => simp only [sliceToR, baAt, PyS.bind_eq, PyS.pure_eq, bind'_Step, pure'_app, Done]
  case sf1 => simp only [sliceFromR, baAt, PyS.bind_eq, PyS.pure_eq, bind'_Step, pure'_app, Done]
  case sf2 => simp only [sliceFromR, baAt, PyS.bind_eq, PyS.pure_eq, bind'_Step, pure'_app, Done]
  case ia3 => rfl
  case ia4 => rfl
  case ia5 => rfl
  case csi =>
    simp only [Option.isNone_iff_eq_none] at h
    simp only [strItemR, hb, strItem, h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  case cst => simp [strItemR, baAt, vTrue, strItem, intOf]
  case csf => simp [strItemR, baAt, vFalse, strItem, intOf]
  case cj =>
    have hb' : bufTry X (.obj i t) s = (s1, .ok none) := by
      rcases hbuf with ⟨e, he⟩ | he <;> simp only [bufTry, he]
    have hb2 : baAt s.1 (.bytes sep) = none := rfl
    simp only [Option.isNone_iff_eq_none] at hio
    have hit : bjItem X 0 (.obj i t) s = (s1, .error (joinItemErr 0 (.obj i t))) := by
      simp only [bjItem, hb, hio, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hb']
    simp only [joinR, hb2, pure, PyS.pure', bjoin, bjPre, hit, bjRel, List.foldl_nil, joinItemErr,
      Val.tpName]
    rfl
  case c20 =>
    simp only [joinR, baAt, Step]
    rcases arg s with ⟨s1, e | (_ | items)⟩
    · rfl
    · rfl
    · simp only
      cases strJoinR X s1.1 0 items <;> rfl
  case c21 =>
    simp only [joinR, baAt, pure, PyS.pure', strJoinR_ok X s.1 items ts h]
  case c22 =>
    simp only [joinR, baAt, pure, PyS.pure', strJoinR_bad X s.1 pre ts v rest hp hv 0, Nat.zero_add]
  case cu =>
    simp only [joinR, hb]
    rcases v with _ | _ | _ | _ | _ | ⟨i, xs, _ | _⟩ | ⟨i, t⟩
    all_goals first
      | (simp [userV] at hv; done)
      | simp only [PyS.bind_eq, bind'_Step, Step_Step]
  case ce1 =>
    simp only [Option.isNone_iff_eq_none] at hi
    simp only [endsR, deref_none hb, endsCR, hi, hs, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte, PyS.bind_eq, bind'_Step]
  case ce2 =>
    simp only [Option.isNone_iff_eq_none] at hi
    simp only [endsR, deref_none hb, endsCR, hi, hs, hbs, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, PyS.bind_eq, bind'_Step]
  case ce3 =>
    simp only [Option.isNone_iff_eq_none] at hi
    simp only [endsR, deref_none hb, endsCR, hi, hs, hbs, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  case cet => simp [endsR, deref, baAt, vTrue, endsCR, intOf]; rfl
  case cef => simp [endsR, deref, baAt, vFalse, endsCR, intOf]; rfl

/-! ## `bytearray` objects -/

theorem baMod_some {σ : Type} (s : RS σ) (a : Nat) (x : BA) (f : BA → BA) (h : s.1.heap[a]? = some x) :
    baMod a f s = ({ s.1 with heap := s.1.heap.set a (f x) }, s.2) := by
  simp only [baMod, h]

theorem baAt_obj (b : RB) (p : Nat) (x : BA) (h : b.heap[p]? = some x) :
    baAt b (.obj p "bytearray") = some (p, x) := by
  simp only [baAt, h, ↓reduceIte, Option.map_some]

theorem baDec_baInc {σ : Type} (s : RS σ) (a : Nat) (x : BA) (h : s.1.heap[a]? = some x) :
    baDec a (baInc a s) = s := by
  rcases s with ⟨b, w⟩
  simp only at h
  have hl : a < b.heap.length := by
    rcases (List.getElem?_eq_some_iff.mp h) with ⟨hl, _⟩; exact hl
  simp only [baInc, baDec, baMod, h, List.getElem?_set_self hl, List.set_set]
  have hx : b.heap[a] = x := by
    rcases (List.getElem?_eq_some_iff.mp h) with ⟨_, hx⟩; exact hx
  have : ({ x with exports := x.exports + 1 - 1 } : BA) = x := by
    cases x; simp
  rw [this, ← hx, List.set_getElem_self]

/-- The pre-pass over exact `bytes` items whose total size (with the separators still to add)
fits in `Py_ssize_t`: every item is taken as is, no state change, no error. -/
theorem bjPre_bytes {σ : Type} (X : RX (RS σ)) (seplen : Nat) (bs : List Bytes) :
    ∀ (i sz : Nat) (acc : List JB) (s : RS σ),
    sz + (bs.map List.length).sum + (if i = 0 then bs.length - 1 else bs.length) * seplen ≤ ssizeMaxJ →
    bjPre X seplen i sz acc (bs.map Val.bytes) s = (s, (acc ++ bs.map JB.val, none)) := by
  induction bs with
  | nil => intro i sz acc s _; simp [bjPre]
  | cons b bs ih =>
    intro i sz acc s h
    have hit : bjItem X i (.bytes b) s = (s, .ok (.val b)) := rfl
    simp only [List.map_cons, List.sum_cons, List.length_cons] at h
    have hk : (bs.length + 1) * seplen = bs.length * seplen + seplen := Nat.succ_mul _ _
    have h1 : ¬ (ssizeMaxJ - sz < (JB.val b).len) := by
      simp only [JB.len]
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte, Nat.add_sub_cancel] at h; omega
      · simp only [hi, ↓reduceIte, hk] at h; omega
    have h2 : ¬ (i ≠ 0 ∧ ssizeMaxJ - (sz + (JB.val b).len) < seplen) := by
      simp only [JB.len]
      by_cases hi : i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte, hk] at h; omega
    have h3 := ih (i + 1) (if i = 0 then sz + (JB.val b).len else sz + (JB.val b).len + seplen)
      (acc ++ [JB.val b]) s (by
        simp only [JB.len, Nat.add_one_ne_zero, ↓reduceIte]
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte, Nat.add_sub_cancel] at h ⊢; omega
        · simp only [hi, ↓reduceIte, hk] at h ⊢; omega)
    simp only [List.map_cons, bjPre, hit, h1, h2, ↓reduceIte, h3, List.append_assoc, List.cons_append,
      List.nil_append]

theorem bjCopy_vals (bs : List Bytes) (b : RB) : bjCopy (bs.map JB.val) b = bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih => simp only [bjCopy, List.map_cons, List.map_map] at ih ⊢; simp [ih, jbRead]

theorem bjRel_vals {σ : Type} (X : RX (RS σ)) (bs : List Bytes) (s : RS σ) :
    bjRel X (bs.map JB.val) s = s := by
  induction bs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [bjRel, List.map_cons, List.foldl_cons] at ih ⊢; exact ih s

/-- **`bytearray` objects: `+=` in place, every other operation on the current bytes.** For every
world, hook and state, and a `bytearray` object `.obj p "bytearray"` holding `x` (bytes and export
count):
* `len` is its current size, its truth whether it is non-empty, it has no ordering against an
  `int` (`TypeError ... 'bytearray' and 'int'`), no `__index__` as a slice bound (`TypeError`), it
  is neither a `str` for `''.join` nor a `str`/`bytes` for the `\r` test;
* `obj[:stop]` and `obj[start:]` convert the bound first (any hook, its state) and then copy the
  bytes the object holds at that point into a new object (`newBA`: a fresh address appended to the
  heap); `obj + bytes` is a new object; `bytes + obj` is `bytes`; `splitlines` gives new objects;
  `obj != bytes` compares content;
* `obj += y` with `y` bytes, or another `bytearray` object `q`'s bytes, answers `obj` itself: an empty
  `y` changes nothing; else an exported `obj` raises `BufferError("Existing exports of data: object
  cannot be re-sized")` and changes nothing; else `obj`'s bytes become `x ++ y` in the heap, so
  every name holding `obj` sees them; `obj += obj` with `obj` non-empty raises `BufferError` (the
  buffer request on the right exports `obj`); `obj += str` raises "can't concat str to bytearray";
  `bytes += obj` is `bytes`; `str += obj` raises "can only concatenate str (not "bytearray") to str";
* `obj *= 2` repeats in place under the same export rule;
* `obj.join(list of bytes)` is a new object holding the items joined by `obj`'s bytes, the export
  counts restored; `b''.join([obj])` is `obj`'s bytes as `bytes`; `''.join([obj])` raises "sequence
  item 0: expected str instance, bytearray found";
* `a, b = obj` unpacks its two bytes as ints, and three or more raise "too many values to unpack
  (expected 2)". -/
def ReadBAOpsSpec : Prop :=
  ∀ (σ : Type) (H : Hooks (RS σ)) (X : RX (RS σ)) (s : RS σ) (p : Nat) (x : BA),
    s.1.heap[p]? = some x →
    (baAt s.1 (.obj p "bytearray") = some (p, x)) ∧
    (lenR X (.obj p "bytearray") s = (s, .ok x.data.length)) ∧
    (truthR H (.obj p "bytearray") s = (s, .ok !x.data.isEmpty)) ∧
    (∀ op (n : Int), cmpR X op (.obj p "bytearray") (.int n) s =
      (s, .error (.typeError s!"'{op}' not supported between instances of 'bytearray' and 'int'"))) ∧
    (sliceIdxR H (.obj p "bytearray") s = (s, .error (.typeError sliceIdxMsg))) ∧
    (∀ stop, sliceToR H X (.obj p "bytearray") stop s =
      Step (sliceIdxR H stop) s fun s1 i =>
        newBA ((baData s1.1 p).take (stopOf i (baData s1.1 p).length)) s1) ∧
    (∀ start, sliceFromR H (.obj p "bytearray") start s =
      Step (sliceIdxR H start) s fun s1 i =>
        newBA ((baData s1.1 p).drop (startOf i (baData s1.1 p).length)) s1) ∧
    (∀ y : Bytes, newBA y s =
      (({ s.1 with heap := s.1.heap ++ [{ data := y }] }, s.2), .ok (.obj s.1.heap.length "bytearray"))) ∧
    (∀ y : Bytes, addR H (.obj p "bytearray") (.bytes y) s = newBA (x.data ++ y) s) ∧
    (∀ y : Bytes, addR H (.bytes y) (.obj p "bytearray") s = (s, .ok (.bytes (y ++ x.data)))) ∧
    (∀ y : Bytes, iaddR X (.obj p "bytearray") (.bytes y) s =
      if y.isEmpty then (s, .ok (.obj p "bytearray"))
      else if 0 < x.exports then (s, .error bufErr)
      else (({ s.1 with heap := s.1.heap.set p { x with data := x.data ++ y } }, s.2),
            .ok (.obj p "bytearray"))) ∧
    (∀ (q : Nat) (z : BA), q ≠ p → s.1.heap[q]? = some z →
      iaddR X (.obj p "bytearray") (.obj q "bytearray") s =
      if z.data.isEmpty then (s, .ok (.obj p "bytearray"))
      else if 0 < x.exports then (s, .error bufErr)
      else (({ s.1 with heap := s.1.heap.set p { x with data := x.data ++ z.data } }, s.2),
            .ok (.obj p "bytearray"))) ∧
    (iaddR X (.obj p "bytearray") (.obj p "bytearray") s =
      if x.data.isEmpty then (s, .ok (.obj p "bytearray")) else (s, .error bufErr)) ∧
    (bufErr = .named "BufferError" "Existing exports of data: object cannot be re-sized") ∧
    (∀ t : Str, iaddR X (.obj p "bytearray") (.str t) s =
      (s, .error (.typeError "can't concat str to bytearray"))) ∧
    (∀ y : Bytes, iaddR X (.bytes y) (.obj p "bytearray") s = (s, .ok (.bytes (y ++ x.data)))) ∧
    (∀ t : Str, iaddR X (.str t) (.obj p "bytearray") s =
      (s, .error (.typeError "can only concatenate str (not \"bytearray\") to str"))) ∧
    (imulR X (.obj p "bytearray") s =
      if x.data.isEmpty then (s, .ok (.obj p "bytearray"))
      else if 0 < x.exports then (s, .error bufErr)
      else (({ s.1 with heap := s.1.heap.set p { x with data := x.data ++ x.data } }, s.2),
            .ok (.obj p "bytearray"))) ∧
    (∀ k, splitR X (.obj p "bytearray") k s = newBAs (StrSearch.bytesSplitlines x.data k) s) ∧
    (∀ y : Bytes, neR X (.obj p "bytearray") (.bytes y) s = (s, .ok (x.data != y))) ∧
    (strItemR X s.1 (.obj p "bytearray") = none) ∧
    (endsR H X (.obj p "bytearray") s = (s, .ok false)) ∧
    (∀ bs : List Bytes,
      (bs.map List.length).sum + (bs.length - 1) * x.data.length ≤ ssizeMaxJ →
      joinR X (.obj p "bytearray") (PyS.pure' (some (bs.map Val.bytes))) s =
      newBA (x.data.intercalate bs) s) ∧
    (∀ t : Bytes, x.data.length ≤ ssizeMaxJ → joinR X (.bytes t) (PyS.pure' (some [.obj p "bytearray"])) s =
      (s, .ok (.bytes x.data))) ∧
    (∀ t : Str, joinR X (.str t) (PyS.pure' (some [.obj p "bytearray"])) s =
      (s, .error (.typeError "sequence item 0: expected str instance, bytearray found"))) ∧
    (∀ a b : Nat, x.data = [a, b] → unpack2R H X (.obj p "bytearray") s = (s, .ok (.int a, .int b))) ∧
    (∀ a b c : Nat, ∀ rest : Bytes, x.data = a :: b :: c :: rest →
      unpack2R H X (.obj p "bytearray") s =
        (s, .error (.valueError "too many values to unpack (expected 2)")))

theorem readBAOpsSpec_proven : ReadBAOpsSpec := by
  intro σ H X s p x hx
  have hb : baAt s.1 (.obj p "bytearray") = some (p, x) := baAt_obj s.1 p x hx
  have hd : deref s.1 (.obj p "bytearray") = .bytearray x.data := by simp only [deref, hb]
  have hdata : baData s.1 p = x.data := by simp only [baData, hx, Option.map_some, Option.getD_some]
  refine ⟨hb, ?_, ?_, fun op n => ?_, ?_, fun stop => ?_, fun start => ?_, fun y => rfl, fun y => ?_,
    fun y => ?_, fun y => ?_, fun q z hq hz => ?_, ?_, rfl, fun t => ?_, fun y => ?_, fun t => ?_, ?_,
    fun k => ?_, fun y => ?_, ?_, ?_, fun bs hbs => ?_, fun t hlen => ?_, fun t => ?_, fun a b hab => ?_,
    fun a b c rest habc => ?_⟩
  · simp only [lenR, hd]; rfl
  · simp only [truthR, hd]; rfl
  · have hi : deref s.1 (.int n) = .int n := rfl
    simp only [cmpR, hd, hi, intOf, plainUser, userV, isTup, Val.tpName, Val.tpCut, tpCutS, utf8CutN, Bool.false_and,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, toString_str, String.append_assoc]
    congr
    all_goals decide +kernel
  · simp only [sliceIdxR, hd]; rfl
  · simp only [sliceToR, hb, PyS.bind_eq, bind'_Step, baRead]; rfl
  · simp only [sliceFromR, hb, PyS.bind_eq, bind'_Step, baRead]; rfl
  · simp only [addR, hd, userV, isTup, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [addR, hd, userV, isTup, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [iaddR, hd, hb, userV, isTup, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Val.is, baMod_some s p x _ hx]
    have : (if (p == p) = true then 1 else 0) = (0 : Nat) ∨ True := Or.inr trivial
    simp [Val.is, deref, baAt]
  · have hbq : baAt s.1 (.obj q "bytearray") = some (q, z) := baAt_obj s.1 q z hz
    have hdq : deref s.1 (.obj q "bytearray") = .bytearray z.data := by simp only [deref, hbq]
    have hne : (q == p) = false := by simp [hq]
    have hne' : (p == q) = false := by simp [Ne.symm hq]
    simp only [iaddR, hd, hdq, hb, userV, isTup, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Val.is, hne', baMod_some s p x _ hx]
    simp
  · simp only [iaddR, hd, hb, userV, isTup, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Val.is]
    by_cases he : x.data.isEmpty <;> simp [he]
  · have hdt : deref s.1 (.str t) = .str t := rfl
    have hc : tpCutS 100 "str" = "str" := by decide +kernel
    simp only [iaddR, hd, hb, hdt, userV, isTup, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Val.tpName, Val.tpCut, hc]
    rfl
  · simp only [iaddR, hd, userV, isTup, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [iaddR, hd, userV, isTup, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [imulR, hb, baMod_some s p x _ hx]
  · simp only [splitR, hb]
  · simp only [neR, hd]; rfl
  · simp only [strItemR, hb]
  · simp only [endsR, hd]; rfl
  · have hi : (baInc p s).1.heap[p]? = some { x with exports := x.exports + 1 } := by
      rcases s with ⟨b, w⟩
      simp only at hx
      have hl : p < b.heap.length := (List.getElem?_eq_some_iff.mp hx).1
      simp only [baInc, baMod, hx, List.getElem?_set_self hl]
    have hd2 : baData (baInc p s).1 p = x.data := by simp only [baData, hi, Option.map_some, Option.getD_some]
    have hpre := bjPre_bytes X x.data.length bs 0 0 [] (baInc p s) (by simpa using hbs)
    simp only [joinR, hb, PyS.pure', bjoin, hdata, hpre, List.nil_append, bjRel_vals, bjCopy_vals,
      hd2, List.take_length, baDec_baInc s p x hx]
  · have hbt : baAt s.1 (.bytes t) = none := rfl
    have hi : (baInc p s).1.heap[p]? = some { x with exports := x.exports + 1 } := by
      rcases s with ⟨b, w⟩
      simp only at hx
      have hl : p < b.heap.length := (List.getElem?_eq_some_iff.mp hx).1
      simp only [baInc, baMod, hx, List.getElem?_set_self hl]
    have hd2 : baData (baInc p s).1 p = x.data := by simp only [baData, hi, Option.map_some, Option.getD_some]
    have hit : bjItem X 0 (.obj p "bytearray") s = (baInc p s, .ok (.view p 0 x.data.length)) := by
      simp only [bjItem, hb]
    have h1 : ¬ (ssizeMaxJ - 0 < (JB.view p 0 x.data.length).len) := by simp only [JB.len]; omega
    simp only [joinR, hbt, PyS.pure', bjoin, bjPre, hit, h1, ↓reduceIte, ne_eq, not_true_eq_false,
      false_and, bjRel, bjCopy, List.nil_append, List.foldl_cons, List.foldl_nil, List.map_cons,
      List.map_nil, jbRead, hd2, List.drop_zero, List.take_length, baDec_baInc s p x hx]
    simp [List.intercalate]
  · have hbs : baAt s.1 (.str t) = none := rfl
    simp only [joinR, hbs, PyS.pure', strJoinR, strItemR, hb, Val.tpName]
    rfl
  · simp only [unpack2R, hd, hab]
    rfl
  · simp only [unpack2R, hd, habc]
    rfl

/-! ## Unpacking `newchars, decodedbytes` -/

/-- **`a, b = v` (`UNPACK_SEQUENCE 2`, Python/ceval.c:2358-2428).** For every world, hook and state:
an exact tuple of two items unpacks directly, of `k ≠ 2` items raises "not enough values to unpack
(expected 2, got k)" (`k < 2`) or "too many values to unpack (expected 2, got k)"; `None` raises
"cannot unpack non-iterable NoneType object"; any other object that is no `bytearray` object is
iterated: `iter(v)` (a `TypeError` from a type with no `__iter__` that is no sequence becomes
"cannot unpack non-iterable T object" with `T` the type name cut to 200 UTF-8 bytes), `next` once,
twice (an exhausted iterator raises "not enough values to unpack (expected 2, got 0)" / "got 1"),
a third time: exhausted gives the two items, an item raises "too many values to unpack (expected
2, got N)" when `v` is an exact `list` or `dict` whose size `N` (read then) exceeds 2, and "too
many values to unpack (expected 2)" otherwise. -/
def ReadUnpackSpec : Prop :=
  ∀ (σ : Type) (H : Hooks (RS σ)) (X : RX (RS σ)) (s : RS σ),
    (∀ i a b, unpack2R H X (.tuple i [a, b] true) s = (s, .ok (a, b))) ∧
    (∀ i (items : List Val), items.length < 2 → unpack2R H X (.tuple i items true) s =
      (s, .error (.valueError s!"not enough values to unpack (expected 2, got {items.length})"))) ∧
    (∀ i (items : List Val), 2 < items.length → unpack2R H X (.tuple i items true) s =
      (s, .error (.valueError s!"too many values to unpack (expected 2, got {items.length})"))) ∧
    (unpack2R H X .none s = (s, .error (.typeError "cannot unpack non-iterable NoneType object"))) ∧
    (∀ i tp, baAt s.1 (.obj i tp) = none → unpack2R H X (.obj i tp) s =
      Step (unpackIterR H (.obj i tp)) s fun s1 it =>
      Step (nextI H it) s1 fun s2 o1 => match o1 with
      | none => (s2, .error (.valueError "not enough values to unpack (expected 2, got 0)"))
      | some (a, it) => Step (nextI H it) s2 fun s3 o2 => match o2 with
        | none => (s3, .error (.valueError "not enough values to unpack (expected 2, got 1)"))
        | some (b, it) => Step (nextI H it) s3 fun s4 o3 => match o3 with
          | none => Done s4 (a, b)
          | some _ => tooMany X (.obj i tp) s4) ∧
    (∀ v m s1, H.noIter v = true → iterV H v s = (s1, .error (.typeError m)) →
      unpackIterR H v s = (s1, .error (.typeError s!"cannot unpack non-iterable {tp200 v} object"))) ∧
    (∀ v, tp200 v = String.ofList (cutUtf8 200 v.tpName.toList)) ∧
    (tp200 (.obj 0 (String.ofList (List.replicate 250 'T'))) = String.ofList (List.replicate 200 'T')) ∧
    (tp200 (.obj 0 (String.ofList (List.replicate 150 'é'))) = String.ofList (List.replicate 100 'é')) ∧
    (∀ i tp n, (intOf (.obj i tp)).isNone → X.seqSize (.obj i tp) s = some n → 2 < n →
      tooMany X (.obj i tp) s = (s, .error (.valueError s!"too many values to unpack (expected 2, got {n})"))) ∧
    (∀ i tp, (intOf (.obj i tp)).isNone → X.seqSize (.obj i tp) s = none →
      tooMany X (.obj i tp) s = (s, .error (.valueError "too many values to unpack (expected 2)"))) ∧
    (∀ t : Bytes, tooMany X (.bytearray t) s =
      (s, .error (.valueError "too many values to unpack (expected 2)")))

theorem readUnpackSpec_proven : ReadUnpackSpec := by
  intro σ H X s
  refine ⟨fun _ _ _ => rfl, fun i items h => ?_, fun i items h => ?_, ?_, fun i tp hb => ?_,
    fun v m s1 hn hi => ?_, fun _ => rfl, by decide +kernel, by decide +kernel,
    fun i tp n hi hs hn => ?_, fun i tp hi hs => ?_, fun _ => rfl⟩
  · rcases items with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    all_goals simp only [List.length_cons, List.length_nil] at h
    all_goals first | omega | rfl
  · rcases items with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    all_goals simp only [List.length_cons, List.length_nil] at h
    all_goals try omega
    simp only [unpack2R, deref, baAt, List.length_cons]
    have : ¬ (rest.length + 1 + 1 + 1 < 2) := by omega
    simp [this]
  · have h : tp200 .none = "NoneType" := by decide +kernel
    simp only [unpack2R, deref, baAt, h]
    rfl
  · simp only [unpack2R, deref_none hb, PyS.bind_eq, bind'_Step, Step_Step]
    refine Step_congr _ _ _ _ fun s1 it => Step_congr _ _ _ _ fun s2 o1 => ?_
    rcases o1 with _ | ⟨a, it⟩
    · rfl
    · simp only [Step_Step, bind'_Step]
      refine Step_congr _ _ _ _ fun s3 o2 => ?_
      rcases o2 with _ | ⟨b, it⟩
      · rfl
      · simp only [Step_Step, bind'_Step]
        refine Step_congr _ _ _ _ fun s4 o3 => ?_
        rcases o3 with _ | _ <;> rfl
  · simp only [unpackIterR, hi, hn, ↓reduceIte]
  · simp only [Option.isNone_iff_eq_none] at hi
    simp only [tooMany, hi, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hs, hn]
  · simp only [Option.isNone_iff_eq_none] at hi
    simp only [tooMany, hi, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hs]

/-! ## StreamReader.read -/

/-- **`StreamReader.read(size, chars, firstline)`, the whole body.** For every world, decoder,
argument and state:
* the body: merge cached lines, then `chars < 0` (once) and `chars = size` when true, then the loop,
  then the result, each step stopping the call at its first exception;
* the merge (:485-487): when `self.linebuffer` is a non-empty list, `self._empty_charbuffer.join` is
  loaded, then `self.linebuffer` read again as its argument (see `ReadOpsSpec` for `joinV`'s order),
  the answer becomes `charbuffer` and `linebuffer` becomes `None`; otherwise nothing happens;
* the loop (:495-526), by its base case (fuel) and every step: `chars >= 0` and then
  `len(self.charbuffer) >= chars` stop it; else `self.stream.read()` when `size < 0`, else
  `self.stream.read(size)`; `data = self.bytebuffer + newdata` (the attribute read after the
  stream call); a false `data` stops it; then the decode step; `self.bytebuffer =
  data[decodedbytes:]`; `self.charbuffer += newchars`; a false `newdata` stops it; else the next
  iteration;
* the decode step (:509-519): `self.decode` loaded (the hook, which may change the state), then
  `self.errors` read in the state the load left, then the loaded callable called on them, and its
  answer unpacked into two; an
  exception that is not a `UnicodeDecodeError` (subclasses included) propagates unchanged; a
  `UnicodeDecodeError` `exc` propagates when `firstline` is false (its truth tested first); when it
  is true, `self.decode` is loaded first (the callee, before its arguments; a rebinding by the code
  below does not change what runs), then `exc.start` is read (the member's `int`, or a subclass override's code, whose exception
  propagates with the state it left and whose answer may be any object), then `data[:start]` with
  that answer as the stop bound (see `ReadOpsSpec`: `None` slices nothing off, a `str` raises
  `TypeError`, an `__index__` object runs its hook), then `self.errors` is read (after the override
  ran) and the callable loaded before them called and its answer unpacked (their exceptions
  propagate), and the
  decoded text's `splitlines(keepends=True)` decides: at most one line re-raises `exc` itself, more
  continue with the shorter decode;
* `exc.start` (:514): `StartAttr.member n` answers `int n` with the state unchanged;
  `StartAttr.user g` is exactly `g` run on the state;
* the result (:527-534): `chars < 0` (evaluated again) returns the whole `charbuffer` and stores
  `_empty_charbuffer`; else `result = self.charbuffer[:chars]` and then
  `self.charbuffer = self.charbuffer[chars:]` (`chars` converted twice). -/
def ReadBodySpec : Prop :=
  ∀ (σ : Type) (H : Hooks (RS σ)) (X : RX (RS σ)) (s : RS σ),
    (∀ fuel size chars firstline, srRead H X fuel size chars firstline s =
      Step (readMerge X) s fun s1 _ =>
      Step (cmpR X "<" chars (.int 0)) s1 fun s2 neg =>
      Step (readLoop H X size (if neg then size else chars) firstline fuel) s2 fun s3 _ =>
      readResult H X (if neg then size else chars) s3) ∧
    (readMerge X s = match s.1.linebuffer with
      | some (_ :: _) => Step (joinR X s.1.empty (rget (·.linebuffer))) s fun s1 j =>
          Done (withLb (withCb s1 j) none) ()
      | _ => Done s ()) ∧
    (∀ size chars firstline, readLoop H X size chars firstline 0 s = (s, .error .modelFuel)) ∧
    (∀ fuel size chars firstline, readLoop H X size chars firstline (fuel + 1) s =
      Step (readFull X chars) s fun s1 full =>
      if full then Done s1 () else
      Step (readNew H X size) s1 fun s2 newdata =>
      Step (addR H s2.1.bytebuffer newdata) s2 fun s3 data =>
      Step (truthR H data) s3 fun s4 t =>
      if !t then Done s4 () else
      Step (decodeStep H X data firstline) s4 fun s5 p =>
      Step (sliceFromR H data p.2) s5 fun s6 rest =>
      Step (iaddR X (withBb s6 rest).1.charbuffer p.1) (withBb s6 rest) fun s7 cb =>
      Step (truthR H newdata) (withCb s7 cb) fun s8 t2 =>
      if !t2 then Done s8 () else readLoop H X size chars firstline fuel s8) ∧
    (∀ chars, readFull X chars s =
      Step (cmpR X ">=" chars (.int 0)) s fun s1 nonneg =>
      if nonneg then
        Step (lenR X s1.1.charbuffer) s1 fun s2 n => cmpR X ">=" (.int n) chars s2
      else Done s1 false) ∧
    (∀ size, readNew H X size s =
      Step (cmpR X "<" size (.int 0)) s fun s1 neg =>
      if neg then H.method s1.1.stream "read" [] s1 else H.method s1.1.stream "read" [size] s1) ∧
    (∀ data, decodeTry H X data s =
      Step X.decode s fun s1 dec => Step (dec data s1.1.errors) s1 fun s2 r => unpack2R H X r s2) ∧
    (∀ data firstline, decodeStep H X data firstline s =
      match decodeTry H X data s with
      | (s1, .ok p) => (s1, .ok p)
      | (s1, .error exc) =>
        if X.ude exc then
          Step (truthR H firstline) s1 fun s2 f =>
          if f then
            Step X.decode s2 fun s3 dec =>
            Step (readStart X exc) s3 fun s4 st =>
            Step (sliceToR H X data st) s4 fun s5 d =>
            Step (dec d s5.1.errors) s5 fun s6 r =>
            Step (unpack2R H X r) s6 fun s7 p =>
            Step (splitR X p.1 true) s7 fun s8 lines =>
            if lines.length ≤ 1 then (s8, .error exc) else Done s8 p
          else (s2, .error exc)
        else (s1, .error exc)) ∧
    (∀ exc, readStart X exc s = match X.start exc with
      | .member n => (s, .ok (.int n))
      | .user g => g s) ∧
    (∀ chars, readResult H X chars s =
      Step (cmpR X "<" chars (.int 0)) s fun s1 neg =>
      if neg then Done (withCb s1 s1.1.empty) s1.1.charbuffer
      else
        Step (sliceToR H X s1.1.charbuffer chars) s1 fun s2 r =>
        Step (sliceFromR H s2.1.charbuffer chars) s2 fun s3 rest =>
        Done (withCb s3 rest) r)

theorem readBodySpec_proven : ReadBodySpec := by
  intro σ H X s
  refine ⟨fun fuel size chars firstline => ?_, ?_, fun _ _ _ => rfl, fun fuel size chars firstline => ?_,
    fun chars => ?_, fun size => ?_, fun data => ?_, fun data firstline => ?_, fun exc => ?_,
    fun chars => ?_⟩
  · simp only [srRead, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_ite, Step_pure]
    refine Step_congr _ _ _ _ fun s1 _ => Step_congr _ _ _ _ fun s2 neg => ?_
    cases neg <;> rfl
  · rcases s with ⟨⟨st, er, bb, e, cb, _ | _ | ⟨l, ls⟩, hp⟩, w⟩ <;> rfl
  · simp only [readLoop, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_pure, Step_raise,
      Step_rget, Step_rset, Step_ite, ite_app, pure'_app, raise'_app, rget_app, rset_app, Done,
      withCb, withBb]
  · simp only [readFull, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_pure, Step_rget,
      Step_ite, ite_app, pure'_app, rget_app, Done]
  · simp only [readNew, PyS.bind_eq, bind'_Step, Step_Step, Step_rget, Step_ite, ite_app, rget_app]
  · simp only [decodeTry, PyS.bind_eq, bind'_Step, Step_Step, Step_rget, rget_app]
  · simp only [decodeStep]
    rcases decodeTry H X data s with ⟨s1, e | p⟩
    · simp only
      cases hu : X.ude e with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_true, PyS.bind_eq, PyS.pure_eq,
          bind'_Step, Step_Step, Step_pure, Step_raise, Step_ite, ite_app, pure'_app, raise'_app, Done,
          decodeTry, Step_rget, rget_app]
    · rfl
  · simp only [readStart]
    cases X.start exc <;> rfl
  · simp only [readResult, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_pure, Step_rget,
      Step_rset, Step_ite, ite_app, pure'_app, rget_app, rset_app, Done, withCb]

/-! ## StreamReader.readline -/

/-- **`StreamReader.readline(size, keepends)`, the whole body**, with `self.read` any callable `R`
(the base `read` is `srReadCall`). For every world, decoder, `R`, argument and state:
* cached lines (:548-558): when `self.linebuffer` is a non-empty list, its first item is removed and
  returned (cut at its line end by `splitlines(keepends=False)[0]` when `keepends` is false); when
  exactly one item is left it moves into `charbuffer` and `linebuffer` becomes `None`;
* otherwise `readsize = size or 72` (the truth of `size`), `line = self._empty_charbuffer`, then the
  loop (:563-609), by its base case and every step: `self.read(readsize, firstline=True)`; when that
  is true, the `\r` test (`endsCR`, see `ReadOpsSpec`: a method call for a `str`/`bytes` subclass
  instance) and, when it holds, `data += self.read(size=1, chars=1)`; `line += data`;
  `lines = line.splitlines(keepends=True)`; two or more lines return the first (the rest cached as
  below); exactly one line that `!=` its cut form really ends, so `''.join([]) + self.charbuffer`
  is stored and the line returned with or without its end; else a false `data` or a `size` that is
  not `None` returns `line` (cut when it is true and `keepends` false); else `readsize` doubles
  while below 8000 and the loop goes on;
* more than one line (:576-591): with three or more, the last gets `+= self.charbuffer`, the
  remaining list becomes `linebuffer` and `charbuffer` becomes `None`; with exactly two, the second
  `+ self.charbuffer` becomes `charbuffer`. -/
def ReadlineBodySpec : Prop :=
  ∀ (σ : Type) (H : Hooks (RS σ)) (X : RX (RS σ)) (s : RS σ),
    (∀ R fuel size keepends, srReadline H X R fuel size keepends s =
      match s.1.linebuffer with
      | some (line :: rest) =>
        dropEnd H X keepends line
          (match rest with
           | [x] => withLb (withCb (withLb s (some rest)) x) none
           | _ => withLb s (some rest))
      | _ =>
        Step (truthR H size) s fun s1 t =>
        rlLoop H X R size keepends fuel (if t then size else .int 72) s1.1.empty s1) ∧
    (∀ keepends line, dropEnd H X keepends line s =
      Step (truthR H keepends) s fun s1 k => if !k then firstNoEnd X line s1 else Done s1 line) ∧
    (∀ line, firstNoEnd X line s = Step (splitR X line false) s fun s1 ls => item0L ls s1) ∧
    (∀ R size keepends readsize line, rlLoop H X R size keepends 0 readsize line s =
      (s, .error .modelFuel)) ∧
    (∀ R size keepends fuel readsize line, rlLoop H X R size keepends (fuel + 1) readsize line s =
      Step (R (.line readsize)) s fun s1 d0 =>
      Step (rlCR H X R d0) s1 fun s2 data =>
      Step (iaddR X line data) s2 fun s3 line' =>
      Step (splitR X line' true) s3 fun s4 lines =>
      match lines with
      | l0 :: r1 :: rs => rlMany H X keepends l0 (r1 :: rs) s4
      | _ =>
        Step (match lines with
              | [l0] => rlOne H X keepends l0
              | _ => PyS.pure' none) s4 fun s5 hit =>
        match hit with
        | some l => Done s5 l
        | none =>
          Step (rlEnd H X size keepends data line') s5 fun s6 e =>
          match e with
          | some l => Done s6 l
          | none => Step (rlNext X readsize) s6 fun s7 rs => rlLoop H X R size keepends fuel rs line' s7) ∧
    (∀ R data, rlCR H X R data s =
      Step (truthR H data) s fun s1 t =>
      if t then
        Step (endsR H X data) s1 fun s2 cr =>
        if cr then Step (R .one) s2 fun s3 d1 => iaddR X data d1 s3 else Done s2 data
      else Done s1 data) ∧
    (∀ keepends l0 rest, rlMany H X keepends l0 rest s =
      match rest with
      | r1 :: r2 :: rs =>
        Step (iaddR X ((r2 :: rs).getLastD .none) s.1.charbuffer) s fun s1 last =>
        dropEnd H X keepends l0 (withCb (withLb s1 (some (r1 :: (r2 :: rs).dropLast ++ [last]))) .none)
      | [r1] =>
        Step (addR H r1 s.1.charbuffer) s fun s1 x => dropEnd H X keepends l0 (withCb s1 x)
      | [] => dropEnd H X keepends l0 s) ∧
    (∀ keepends l0, rlOne H X keepends l0 s =
      Step (firstNoEnd X l0) s fun s1 w =>
      Step (neR X l0 w) s1 fun s2 ne =>
      if ne then
        Step (joinR X s2.1.empty (PyS.pure' (some []))) s2 fun s3 j =>
        Step (addR H j s3.1.charbuffer) s3 fun s4 x =>
        Step (truthR H keepends) (withCb s4 x) fun s5 k =>
        Done s5 (some (if k then l0 else w))
      else Done s2 none) ∧
    (∀ size keepends data line, rlEnd H X size keepends data line s =
      Step (truthR H data) s fun s1 t =>
      if !t || (match size with | .none => false | _ => true) then
        Step (truthR H line) s1 fun s2 tl =>
        if tl then Step (dropEnd H X keepends line) s2 fun s3 l => Done s3 (some l)
        else Done s2 (some line)
      else Done s1 none) ∧
    (∀ readsize, rlNext X readsize s =
      Step (cmpR X "<" readsize (.int 8000)) s fun s1 lt =>
      if lt then imulR X readsize s1 else Done s1 readsize)

theorem readlineBodySpec_proven : ReadlineBodySpec := by
  intro σ H X s
  refine ⟨fun R fuel size keepends => ?_, fun keepends line => ?_, fun line => ?_, fun _ _ _ _ _ => rfl,
    fun R size keepends fuel readsize line => ?_, fun R data => ?_, fun keepends l0 rest => ?_,
    fun keepends l0 => ?_, fun size keepends data line => ?_, fun readsize => ?_⟩
  · rcases s with ⟨⟨st, er, bb, e, cb, _ | _ | ⟨l, _ | ⟨x, _ | ⟨y, ys⟩⟩⟩, hp⟩, w⟩
    all_goals simp only [srReadline, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_pure,
      Step_rget, Step_rset, Step_ite, ite_app, pure'_app, rget_app, rset_app, Done, withCb, withLb]
    all_goals (try refine Step_congr _ _ _ _ fun s1 t => ?_)
    all_goals (try (cases t <;> rfl))
  · simp only [dropEnd, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_pure, Step_ite, ite_app,
      pure'_app, Done]
  · simp only [firstNoEnd, PyS.bind_eq, bind'_Step]
  · simp only [rlLoop, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_pure]
    refine Step_congr _ _ _ _ fun s1 d0 => Step_congr _ _ _ _ fun s2 data =>
      Step_congr _ _ _ _ fun s3 line' => Step_congr _ _ _ _ fun s4 lines => ?_
    rcases lines with _ | ⟨l0, _ | ⟨r1, rs⟩⟩
    all_goals simp only [Step_Step, Step_pure, pure'_app, Done, bind'_Step]
    all_goals (try refine Step_congr _ _ _ _ fun s5 hit => ?_)
    all_goals (try rcases hit with _ | l)
    all_goals simp only [Step_Step, Step_pure, pure'_app, Done, bind'_Step]
    all_goals (try refine Step_congr _ _ _ _ fun s6 e => ?_)
    all_goals (try rcases e with _ | l)
    all_goals simp only [Step_Step, Step_pure, pure'_app, Done, bind'_Step]
  · simp only [rlCR, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_pure, Step_ite, ite_app,
      pure'_app, Done]
  · rcases rest with _ | ⟨r1, _ | ⟨r2, rs⟩⟩
    all_goals simp only [rlMany, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_pure, Step_rget,
      Step_rset, pure'_app, rget_app, rset_app, withCb, withLb]
  · simp only [rlOne, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_pure, Step_rget,
      Step_rset, Step_ite, ite_app, pure'_app, rget_app, rset_app, Done, withCb]
    refine Step_congr _ _ _ _ fun s1 w => Step_congr _ _ _ _ fun s2 ne => ?_
    cases ne
    · rfl
    · simp only [↓reduceIte]
      refine Step_congr _ _ _ _ fun s3 j => Step_congr _ _ _ _ fun s4 x =>
        Step_congr _ _ _ _ fun s5 k => ?_
      cases k <;> rfl
  · simp only [rlEnd, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_pure, Step_ite, ite_app,
      pure'_app, Done]
    refine Step_congr _ _ _ _ fun s1 t => ?_
    cases t <;> cases size <;> simp only [Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or,
      ↓reduceIte, Bool.false_eq_true] <;> rfl
  · simp only [rlNext, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_pure, Step_ite, ite_app,
      pure'_app, Done]

/-! ## What `read(chars=n)` returns -/

/-- **`read(..., chars=n)` with `n >= 0` returns at most `n` characters and loses none** (docstring,
codecs.py:462-464: "read() will never return more data than requested"): `chars` is kept (not
replaced by `size`), and when the loop leaves a `str` buffer `c`, the result is exactly its first `n`
code points and the rest `c[n:]` stays in `charbuffer`, so result ++ rest = c. Holds for every world,
decoder, `size`, `firstline` and state. -/
def ReadCharsBound : Prop :=
  ∀ (σ : Type) (H : Hooks (RS σ)) (X : RX (RS σ)) (s : RS σ) (n : Int), 0 ≤ n →
    (∀ fuel size firstline, srRead H X fuel size (.int n) firstline s =
      Step (readMerge X) s fun s1 _ =>
      Step (readLoop H X size (.int n) firstline fuel) s1 fun s2 _ => readResult H X (.int n) s2) ∧
    (∀ c : Str, s.1.charbuffer = .str c →
      readResult H X (.int n) s = (withCb s (.str (c.drop n.toNat)), .ok (.str (c.take n.toNat))) ∧
      (c.take n.toNat).length ≤ n.toNat ∧ c.take n.toNat ++ c.drop n.toNat = c)

theorem readCharsBound_proven : ReadCharsBound := by
  intro σ H X s n hn
  have hlt : cmpInt "<" n 0 = false := by simp [cmpInt]; omega
  refine ⟨fun fuel size firstline => ?_, fun c hc => ?_⟩
  · rw [(readBodySpec_proven σ H X s).1]
    refine Step_congr _ _ _ _ fun s1 _ => ?_
    simp only [Step, cmpR, deref, baAt, intOf, PyS.pure_eq, PyS.pure', hlt, Bool.false_eq_true, ↓reduceIte]
  · refine ⟨?_, List.length_take_le _ _, List.take_append_drop _ _⟩
    rcases s with ⟨b, w⟩
    simp only at hc
    have hnn : ¬ n < 0 := by omega
    simp only [readResult, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_pure, Step_rget,
      Step_rset, Step_ite, ite_app, pure'_app, rget_app, rset_app, withCb, cmpR, deref, baAt, intOf, hlt,
      Bool.false_eq_true, ↓reduceIte, hc, Step, sliceToR, sliceFromR, sliceIdxR, sliceIdx, startOf, stopOf, hnn,
      PyS.bind', PyS.pure']
    have h1 : min n.toNat c.length = n.toNat ∨ min n.toNat c.length = c.length := by omega
    rcases h1 with h1 | h1
    · rw [h1]
    · have hl : c.length ≤ n.toNat := by omega
      simp only [List.take_of_length_le hl, List.drop_of_length_le hl, h1, List.take_length,
        List.drop_length]
