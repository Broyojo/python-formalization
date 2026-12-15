import PyLean.UnicodeObj.CodecsPyRead
import PyLean.UnicodeObj.CodecsPyStreamProps

/-! Properties of `StreamReader.read` and `StreamReader.readline` (Lib/codecs.py:457-610). Each body
is stated as the exact sequence of its steps over every world, decoder, `self.read` override,
argument and state (`Step` stops at the first exception with the state it left), the loops by
their base case and every step, and the builtin operations they use by exact equations. -/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

theorem ite_app {α β : Type} (c : Prop) [Decidable c] (f g : α → β) (x : α) :
    (if c then f else g) x = if c then f x else g x := by
  split <;> rfl

/-- `self` with one attribute changed, the world unchanged. -/
def withCb {σ : Type} (s : RS σ) (v : Val) : RS σ := ({ s.1 with charbuffer := v }, s.2)
def withBb {σ : Type} (s : RS σ) (v : Val) : RS σ := ({ s.1 with bytebuffer := v }, s.2)
def withLb {σ : Type} (s : RS σ) (v : Option (List Val)) : RS σ := ({ s.1 with linebuffer := v }, s.2)

/-! ## The builtin operations -/

/-- **The operations `read`/`readline` apply to their values.**
* `a op b` with an ordering `op`: two ints (`True`/`False` count as 1/0) compare exactly; a user
  object or a tuple decides through the hook; any other pair raises
  `TypeError("'op' not supported between instances of 'A' and 'B'")`;
* `len(v)`: the length of a `str`/`bytes`/`bytearray`, `TypeError("object of type 'T' has no len()")`
  for `None`, `int`, `bool`, the hook for a user object;
* `v[:stop]` of a `str`/`bytes`/`bytearray` converts `stop` first (`_PyEval_SliceIndex`): `None`
  is no bound, an `int` its value, a user object goes to `__index__` (its answer, or its exception
  with the state it left), and a `str`, `bytes`, `bytearray` or tuple raises
  `TypeError("slice indices must be integers or have an __index__ method")`; the result is the
  prefix up to the clamped stop (from the end for a negative stop, the whole value for no bound),
  the same type; `None`/`int` are not subscriptable;
* `a += b`: `str` + `str`, `bytes`/`bytearray` + bytes-like concatenate (the left type kept);
  `str` + other raises "can only concatenate str (not "T") to str", `bytes` + other "can't concat
  T to bytes"; `None` + anything "unsupported operand type(s) for +=";
* `v.splitlines(keepends=k)` of a `str` is `StrSearch.strSplitlines`, of `bytes`/`bytearray`
  `bytesSplitlines` (the type kept); `None`/`int` raise `AttributeError`; a user object's answer;
* `sep.join(arg)` of a `str` `sep` evaluates `arg` and, over a list whose items all pass
  `PyUnicode_Check` (`strItem`: a `str`, or an instance of a `str` subclass, read as its characters
  `RX.strSub`, never `True`/`False`, `bytes`, `int`, `None` or a tuple), answers their characters
  joined by `sep`, and the first item `i` that does not pass raises "sequence item i: expected str
  instance, T found"; over `None` it raises "can only join an iterable"; `b''.join` of a list whose first item
  is a user object whose buffer request fails (the hook answers `none` or raises) raises "sequence
  item 0: expected a bytes-like object, T found" in the state the hook left, the hook's own exception
  replaced (Objects/stringlib/join.h:65-70); for a user `sep` the callee `sep.join` is loaded (its
  hook, which may change the state) before `arg` is evaluated, and the loaded callable then runs on
  `arg`'s value; `None.join` raises `AttributeError` without evaluating `arg`;
* `a != b` on two `str`s or two bytes-likes compares content;
* the `\r` test: a `str` or `bytes` ending in `\r` (not `bytearray`, `None`, an `int`, `True`,
  `False` or a tuple); for an instance of a `str` subclass the truth of its `data.endswith("\r")`
  method call, for a `bytes` subclass that of `data.endswith(b"\r")`, each run once with its state
  and exception; any other user object is false.
None of them changes the state unless a hook runs. -/
def ReadOpsSpec : Prop :=
  ∀ (σ : Type) (H : Hooks (RS σ)) (X : RX (RS σ)) (s : RS σ),
    (∀ op (x y : Int), cmpV X op (.int x) (.int y) s = (s, .ok (cmpInt op x y))) ∧
    (∀ op x, cmpV X op (.int x) vTrue s = (s, .ok (cmpInt op x 1))) ∧
    (∀ op a b, (intOf a).isNone → plainUser a = true → cmpV X op a b s = X.cmp op a b s) ∧
    (∀ op (t : Str) (x : Int), cmpV X op (.str t) (.int x) s =
      (s, .error (.typeError s!"'{op}' not supported between instances of 'str' and 'int'"))) ∧
    (∀ op (x : Int), cmpV X op .none (.int x) s =
      (s, .error (.typeError s!"'{op}' not supported between instances of 'NoneType' and 'int'"))) ∧
    (∀ t : Str, lenV X (.str t) s = (s, .ok t.length)) ∧
    (∀ t : Bytes, lenV X (.bytes t) s = (s, .ok t.length)) ∧
    (lenV X .none s = (s, .error (.typeError "object of type 'NoneType' has no len()"))) ∧
    (∀ t : Str, ∀ n : Int, sliceTo H X (.str t) (.int n) s =
      (s, .ok (.str (t.take (if n < 0 then (n + t.length).toNat else min n.toNat t.length))))) ∧
    (∀ t : Bytes, ∀ n : Int, sliceTo H X (.bytes t) (.int n) s =
      (s, .ok (.bytes (t.take (if n < 0 then (n + t.length).toNat else min n.toNat t.length))))) ∧
    (sliceIdx H .none s = (s, .ok none)) ∧
    (∀ n : Int, sliceIdx H (.int n) s = (s, .ok (some n))) ∧
    (∀ v, userV v = true → sliceIdx H v s = Step (H.index v) s fun s1 n => Done s1 (some n)) ∧
    (∀ t : Str, sliceIdx H (.str t) s = (s, .error (.typeError sliceIdxMsg))) ∧
    (∀ t : Bytes, sliceIdx H (.bytes t) s = (s, .error (.typeError sliceIdxMsg))) ∧
    (∀ t : Bytes, sliceIdx H (.bytearray t) s = (s, .error (.typeError sliceIdxMsg))) ∧
    (∀ i xs, sliceIdx H (.tuple i xs true) s = (s, .error (.typeError sliceIdxMsg))) ∧
    (sliceIdxMsg = "slice indices must be integers or have an __index__ method") ∧
    (∀ (t : Str) v, sliceTo H X (.str t) v s =
      Step (sliceIdx H v) s fun s1 i => Done s1 (.str (t.take (stopOf i t.length)))) ∧
    (∀ (t : Bytes) v, sliceTo H X (.bytes t) v s =
      Step (sliceIdx H v) s fun s1 i => Done s1 (.bytes (t.take (stopOf i t.length)))) ∧
    (∀ (t : Bytes) v, sliceTo H X (.bytearray t) v s =
      Step (sliceIdx H v) s fun s1 i => Done s1 (.bytearray (t.take (stopOf i t.length)))) ∧
    (∀ len, stopOf none len = len) ∧
    (∀ (n : Int) len, stopOf (some n) len = if n < 0 then (n + len).toNat else min n.toNat len) ∧
    (∀ n : Int, sliceTo H X .none (.int n) s =
      (s, .error (.typeError "'NoneType' object is not subscriptable"))) ∧
    (∀ x y : Str, iaddV X (.str x) (.str y) s = (s, .ok (.str (x ++ y)))) ∧
    (∀ x y : Bytes, iaddV X (.bytes x) (.bytes y) s = (s, .ok (.bytes (x ++ y)))) ∧
    (∀ x y : Bytes, iaddV X (.bytearray x) (.bytes y) s = (s, .ok (.bytearray (x ++ y)))) ∧
    (∀ x : Str, ∀ y : Bytes, iaddV X (.str x) (.bytes y) s =
      (s, .error (.typeError "can only concatenate str (not \"bytes\") to str"))) ∧
    (∀ x : Bytes, ∀ y : Str, iaddV X (.bytes x) (.str y) s =
      (s, .error (.typeError "can't concat str to bytes"))) ∧
    (∀ y : Str, iaddV X .none (.str y) s =
      (s, .error (.typeError "unsupported operand type(s) for +=: 'NoneType' and 'str'"))) ∧
    (∀ (x : Str) k, splitL X (.str x) k s = (s, .ok ((StrSearch.strSplitlines x k).map .str))) ∧
    (∀ (x : Bytes) k, splitL X (.bytes x) k s = (s, .ok ((StrSearch.bytesSplitlines x k).map .bytes))) ∧
    (∀ k, splitL X .none k s =
      (s, .error (.named "AttributeError" "'NoneType' object has no attribute 'splitlines'"))) ∧
    (∀ (sep : Str) (arg : PyS (RS σ) (Option (List Val))), joinV X (.str sep) arg s =
      Step arg s fun s1 a => match a with
        | some items => match strJoinR X 0 items with
          | .ok xs => Done s1 (.str (sep.intercalate xs))
          | .error e => (s1, .error e)
        | none => (s1, .error (.typeError "can only join an iterable"))) ∧
    (∀ (sep : Str) (items : List Val) (ts : List Str), items.mapM (strItem X) = some ts →
      joinV X (.str sep) (pure (some items)) s = (s, .ok (.str (sep.intercalate ts)))) ∧
    (∀ (sep : Str) (pre : List Val) (ts : List Str) (v : Val) (rest : List Val),
      pre.mapM (strItem X) = some ts → strItem X v = none →
      joinV X (.str sep) (pure (some (pre ++ v :: rest))) s =
        (s, .error (.typeError
          s!"sequence item {pre.length}: expected str instance, {String.ofList (cutUtf8 80 v.tpName.toList)} found"))) ∧
    (∀ t, strItem X (.str t) = some t) ∧
    (∀ i tp, (intOf (.obj i tp)).isNone → strItem X (.obj i tp) = X.strSub (.obj i tp)) ∧
    (strItem X vTrue = none) ∧ (strItem X vFalse = none) ∧
    (∀ t, strItem X (.bytes t) = none) ∧ (∀ t, strItem X (.bytearray t) = none) ∧
    (∀ n, strItem X (.int n) = none) ∧ (strItem X .none = none) ∧
    (∀ i xs e, strItem X (.tuple i xs e) = none) ∧
    (∀ (sep : Bytes) (i : Nat) (t : String) (rest : List Val) (s1 : RS σ),
      ((∃ e, X.buffer (.obj i t) s = (s1, .error e)) ∨ X.buffer (.obj i t) s = (s1, .ok none)) →
      joinV X (.bytes sep) (pure (some (.obj i t :: rest))) s =
        (s1, .error (.typeError
          s!"sequence item 0: expected a bytes-like object, {String.ofList (cutUtf8 80 t.toList)} found"))) ∧
    (∀ v (arg : PyS (RS σ) (Option (List Val))), userV v = true → joinV X v arg s =
      Step (X.join v) s fun s1 f => Step arg s1 fun s2 a => f a s2) ∧
    (∀ (arg : PyS (RS σ) (Option (List Val))), joinV X .none arg s =
      (s, .error (.named "AttributeError" "'NoneType' object has no attribute 'join'"))) ∧
    (∀ x y : Str, neV X (.str x) (.str y) s = (s, .ok (x != y))) ∧
    (∀ x y : Bytes, neV X (.bytes x) (.bytes y) s = (s, .ok (x != y))) ∧
    (∀ t : Str, endsCR H X (.str t) s = (s, .ok (t.getLast? == some 13))) ∧
    (∀ t : Bytes, endsCR H X (.bytes t) s = (s, .ok (t.getLast? == some 13))) ∧
    (∀ t : Bytes, endsCR H X (.bytearray t) s = (s, .ok false)) ∧
    (∀ i tp t, (intOf (.obj i tp)).isNone → X.strSub (.obj i tp) = some t →
      endsCR H X (.obj i tp) s =
        Step (H.method (.obj i tp) "endswith" [.str [13]]) s fun s1 r => truthV H r s1) ∧
    (∀ i tp, (intOf (.obj i tp)).isNone → X.strSub (.obj i tp) = none → X.bytesSub (.obj i tp) = true →
      endsCR H X (.obj i tp) s =
        Step (H.method (.obj i tp) "endswith" [.bytes [13]]) s fun s1 r => truthV H r s1) ∧
    (∀ i tp, (intOf (.obj i tp)).isNone → X.strSub (.obj i tp) = none → X.bytesSub (.obj i tp) = false →
      endsCR H X (.obj i tp) s = (s, .ok false)) ∧
    (∀ v, (intOf v).isSome → endsCR H X v s = (s, .ok false)) ∧
    (endsCR H X .none s = (s, .ok false)) ∧
    (∀ i xs e, endsCR H X (.tuple i xs e) s = (s, .ok false)) ∧
    (item0L ([] : List Val) s = (s, .error (.indexError "list index out of range"))) ∧
    (∀ x xs, item0L (x :: xs) s = (s, .ok x))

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

theorem strJoinR_ok {σ : Type} (X : RX (RS σ)) (items : List Val) (ts : List Str)
    (h : items.mapM (strItem X) = some ts) (i : Nat) : strJoinR X i items = .ok ts := by
  induction items generalizing ts i with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | cons v rest ih =>
    simp only [List.mapM_cons] at h
    cases hv : strItem X v with
    | none => simp [hv] at h
    | some x =>
      cases hr : rest.mapM (strItem X) with
      | none => simp [hv, hr] at h
      | some r =>
        simp [hv, hr] at h
        subst h
        simp only [strJoinR, hv, ih r hr (i + 1), bind, Except.bind, pure, Except.pure]

theorem strJoinR_bad {σ : Type} (X : RX (RS σ)) (pre : List Val) (ts : List Str) (v : Val)
    (rest : List Val) (hp : pre.mapM (strItem X) = some ts) (hv : strItem X v = none) (i : Nat) :
    strJoinR X i (pre ++ v :: rest) = .error (.typeError
      s!"sequence item {i + pre.length}: expected str instance, {String.ofList (cutUtf8 80 v.tpName.toList)} found") := by
  induction pre generalizing ts i with
  | nil => simp only [List.nil_append, strJoinR, hv, List.length_nil, Nat.add_zero]
  | cons x xs ih =>
    simp only [List.mapM_cons] at hp
    cases hx : strItem X x with
    | none => simp [hx] at hp
    | some y =>
      cases hr : xs.mapM (strItem X) with
      | none => simp [hx, hr] at hp
      | some r =>
        have e : i + 1 + xs.length = i + (x :: xs).length := by simp only [List.length_cons]; omega
        simp only [List.cons_append, strJoinR, hx, ih r hr (i + 1), bind, Except.bind, e]

theorem toString_str (x : String) : toString x = x := rfl

theorem readOpsSpec_proven : ReadOpsSpec := by
  intro σ H X s
  refine ⟨?_, ?_, fun op a b ha hu => ?c3, ?_, ?_, ?_, ?_, ?_, fun t n => ?c9, fun t n => ?c10,
    ?_, ?_, fun v hv => ?ci, ?_, ?_, ?_, ?_, ?_, fun t v => ?st1, fun t v => ?st2, fun t v => ?st3, ?_, ?_,
    ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun sep arg => ?c20, fun sep items ts h => ?c21, fun sep pre ts v rest hp hv => ?c22,
    fun t => rfl, fun i tp h => ?csi, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
    fun _ _ _ => rfl, fun sep i t rest s1 hb => ?cj,
    fun v arg hv => ?cu, fun arg => ?cn, ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i tp t hi hs => ?ce1, fun i tp hi hs hb => ?ce2, fun i tp hi hs hb => ?ce3, fun v hv => ?ce4,
    rfl, fun _ _ _ => rfl,
    ?_, ?_⟩
  case csi =>
    simp only [Option.isNone_iff_eq_none] at h
    simp only [strItem, h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  case ce1 =>
    simp only [Option.isNone_iff_eq_none] at hi
    simp only [endsCR, hi, hs, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
      PyS.bind_eq, bind'_Step]
  case ce2 =>
    simp only [Option.isNone_iff_eq_none] at hi
    simp only [endsCR, hi, hs, hb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      PyS.bind_eq, bind'_Step]
  case ce3 =>
    simp only [Option.isNone_iff_eq_none] at hi
    simp only [endsCR, hi, hs, hb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  case ce4 =>
    rcases v with _ | _ | _ | _ | n | ⟨i, xs, _ | _⟩ | ⟨i, t⟩
    all_goals first
      | (simp [intOf] at hv; done)
      | rfl
      | (simp only [endsCR, hv, ↓reduceIte]; rfl)
  case c3 =>
    simp only [cmpV, Option.isNone_iff_eq_none.mp ha]
    simp [hu]
  case c9 => simp only [sliceTo, sliceIdx, stopOf, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure']
  case c10 => simp only [sliceTo, sliceIdx, stopOf, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure']
  case ci =>
    rcases v with _ | _ | _ | _ | _ | ⟨i, xs, _ | _⟩ | ⟨i, t⟩
    all_goals first
      | (simp [userV] at hv; done)
      | simp only [sliceIdx, userV, ↓reduceIte, PyS.bind_eq, PyS.pure_eq, bind'_Step, pure'_app, Done]
  case st1 => simp only [sliceTo, PyS.bind_eq, PyS.pure_eq, bind'_Step, pure'_app, Done]
  case st2 => simp only [sliceTo, PyS.bind_eq, PyS.pure_eq, bind'_Step, pure'_app, Done]
  case st3 => simp only [sliceTo, PyS.bind_eq, PyS.pure_eq, bind'_Step, pure'_app, Done]
  case cj =>
    have hb' : bufTry X (.obj i t) s = (s1, .ok none) := by
      rcases hb with ⟨e, he⟩ | he <;> simp only [bufTry, he]
    simp only [joinV, bytesJoinR, PyS.bind_eq, PyS.pure_eq, bind'_Step, pure'_app, Step, hb',
      Val.tpName, raise'_app]
    rfl
  case c20 =>
    simp only [joinV, PyS.bind_eq, bind'_Step]
    refine Step_congr _ _ _ _ fun s1 a => ?_
    rcases a with _ | items
    · rfl
    · simp only
      cases strJoinR X 0 items <;> rfl
  case c21 => simp only [joinV, PyS.bind_eq, bind'_Step, PyS.pure_eq, Step_pure, strJoinR_ok X items ts h, pure'_app]
  case c22 => simp only [joinV, PyS.bind_eq, bind'_Step, PyS.pure_eq, Step_pure, strJoinR_bad X pre ts v rest hp hv 0, Nat.zero_add]; rfl
  case cu =>
    rcases v with _ | _ | _ | _ | _ | ⟨i, xs, _ | _⟩ | ⟨i, t⟩
    all_goals first
      | (simp [userV] at hv; done)
      | simp only [joinV, PyS.bind_eq, bind'_Step, Step_Step]
  case cn => rfl
  all_goals first
    | rfl
    | (intros; rfl)
    | (intros; simp [cmpV, lenV, iaddV, splitL, intOf, plainUser, userV, isTup, Val.tpName,
        PyS.raise', PyS.pure', attrMissing, item0L]; done)
    | (intros; simp only [cmpV, intOf, plainUser, userV, isTup, Val.tpName, PyS.raise',
        Bool.false_eq_true, Bool.or_false, ↓reduceIte, toString_str, String.append_assoc]
       congr
       all_goals decide +kernel)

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
      Step (cmpV X "<" chars (.int 0)) s1 fun s2 neg =>
      Step (readLoop H X size (if neg then size else chars) firstline fuel) s2 fun s3 _ =>
      readResult H X (if neg then size else chars) s3) ∧
    (readMerge X s = match s.1.linebuffer with
      | some (_ :: _) => Step (joinV X s.1.empty (rget (·.linebuffer))) s fun s1 j =>
          Done (withLb (withCb s1 j) none) ()
      | _ => Done s ()) ∧
    (∀ size chars firstline, readLoop H X size chars firstline 0 s = (s, .error .modelFuel)) ∧
    (∀ fuel size chars firstline, readLoop H X size chars firstline (fuel + 1) s =
      Step (readFull X chars) s fun s1 full =>
      if full then Done s1 () else
      Step (readNew H X size) s1 fun s2 newdata =>
      Step (addV H s2.1.bytebuffer newdata) s2 fun s3 data =>
      Step (truthV H data) s3 fun s4 t =>
      if !t then Done s4 () else
      Step (decodeStep H X data firstline) s4 fun s5 p =>
      Step (sliceFrom H data p.2) s5 fun s6 rest =>
      Step (iaddV X (withBb s6 rest).1.charbuffer p.1) (withBb s6 rest) fun s7 cb =>
      Step (truthV H newdata) (withCb s7 cb) fun s8 t2 =>
      if !t2 then Done s8 () else readLoop H X size chars firstline fuel s8) ∧
    (∀ chars, readFull X chars s =
      Step (cmpV X ">=" chars (.int 0)) s fun s1 nonneg =>
      if nonneg then
        Step (lenV X s1.1.charbuffer) s1 fun s2 n => cmpV X ">=" (.int n) chars s2
      else Done s1 false) ∧
    (∀ size, readNew H X size s =
      Step (cmpV X "<" size (.int 0)) s fun s1 neg =>
      if neg then H.method s1.1.stream "read" [] s1 else H.method s1.1.stream "read" [size] s1) ∧
    (∀ data, decodeTry H X data s =
      Step X.decode s fun s1 dec => Step (dec data s1.1.errors) s1 fun s2 r => unpack2 H r s2) ∧
    (∀ data firstline, decodeStep H X data firstline s =
      match decodeTry H X data s with
      | (s1, .ok p) => (s1, .ok p)
      | (s1, .error exc) =>
        if X.ude exc then
          Step (truthV H firstline) s1 fun s2 f =>
          if f then
            Step X.decode s2 fun s3 dec =>
            Step (readStart X exc) s3 fun s4 st =>
            Step (sliceTo H X data st) s4 fun s5 d =>
            Step (dec d s5.1.errors) s5 fun s6 r =>
            Step (unpack2 H r) s6 fun s7 p =>
            Step (splitL X p.1 true) s7 fun s8 lines =>
            if lines.length ≤ 1 then (s8, .error exc) else Done s8 p
          else (s2, .error exc)
        else (s1, .error exc)) ∧
    (∀ exc, readStart X exc s = match X.start exc with
      | .member n => (s, .ok (.int n))
      | .user g => g s) ∧
    (∀ chars, readResult H X chars s =
      Step (cmpV X "<" chars (.int 0)) s fun s1 neg =>
      if neg then Done (withCb s1 s1.1.empty) s1.1.charbuffer
      else
        Step (sliceTo H X s1.1.charbuffer chars) s1 fun s2 r =>
        Step (sliceFrom H s2.1.charbuffer chars) s2 fun s3 rest =>
        Done (withCb s3 rest) r)

theorem readBodySpec_proven : ReadBodySpec := by
  intro σ H X s
  refine ⟨fun fuel size chars firstline => ?_, ?_, fun _ _ _ => rfl, fun fuel size chars firstline => ?_,
    fun chars => ?_, fun size => ?_, fun data => ?_, fun data firstline => ?_, fun exc => ?_,
    fun chars => ?_⟩
  · simp only [srRead, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_ite, Step_pure]
    refine Step_congr _ _ _ _ fun s1 _ => Step_congr _ _ _ _ fun s2 neg => ?_
    cases neg <;> rfl
  · rcases s with ⟨⟨st, er, bb, e, cb, _ | _ | ⟨l, ls⟩⟩, w⟩ <;> rfl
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
        Step (truthV H size) s fun s1 t =>
        rlLoop H X R size keepends fuel (if t then size else .int 72) s1.1.empty s1) ∧
    (∀ keepends line, dropEnd H X keepends line s =
      Step (truthV H keepends) s fun s1 k => if !k then firstNoEnd X line s1 else Done s1 line) ∧
    (∀ line, firstNoEnd X line s = Step (splitL X line false) s fun s1 ls => item0L ls s1) ∧
    (∀ R size keepends readsize line, rlLoop H X R size keepends 0 readsize line s =
      (s, .error .modelFuel)) ∧
    (∀ R size keepends fuel readsize line, rlLoop H X R size keepends (fuel + 1) readsize line s =
      Step (R (.line readsize)) s fun s1 d0 =>
      Step (rlCR H X R d0) s1 fun s2 data =>
      Step (iaddV X line data) s2 fun s3 line' =>
      Step (splitL X line' true) s3 fun s4 lines =>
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
      Step (truthV H data) s fun s1 t =>
      if t then
        Step (endsCR H X data) s1 fun s2 cr =>
        if cr then Step (R .one) s2 fun s3 d1 => iaddV X data d1 s3 else Done s2 data
      else Done s1 data) ∧
    (∀ keepends l0 rest, rlMany H X keepends l0 rest s =
      match rest with
      | r1 :: r2 :: rs =>
        Step (iaddV X ((r2 :: rs).getLastD .none) s.1.charbuffer) s fun s1 last =>
        dropEnd H X keepends l0 (withCb (withLb s1 (some (r1 :: (r2 :: rs).dropLast ++ [last]))) .none)
      | [r1] =>
        Step (addV H r1 s.1.charbuffer) s fun s1 x => dropEnd H X keepends l0 (withCb s1 x)
      | [] => dropEnd H X keepends l0 s) ∧
    (∀ keepends l0, rlOne H X keepends l0 s =
      Step (firstNoEnd X l0) s fun s1 w =>
      Step (neV X l0 w) s1 fun s2 ne =>
      if ne then
        Step (joinV X s2.1.empty (PyS.pure' (some []))) s2 fun s3 j =>
        Step (addV H j s3.1.charbuffer) s3 fun s4 x =>
        Step (truthV H keepends) (withCb s4 x) fun s5 k =>
        Done s5 (some (if k then l0 else w))
      else Done s2 none) ∧
    (∀ size keepends data line, rlEnd H X size keepends data line s =
      Step (truthV H data) s fun s1 t =>
      if !t || (match size with | .none => false | _ => true) then
        Step (truthV H line) s1 fun s2 tl =>
        if tl then Step (dropEnd H X keepends line) s2 fun s3 l => Done s3 (some l)
        else Done s2 (some line)
      else Done s1 none) ∧
    (∀ readsize, rlNext X readsize s =
      Step (cmpV X "<" readsize (.int 8000)) s fun s1 lt =>
      if lt then imulV X readsize s1 else Done s1 readsize)

theorem readlineBodySpec_proven : ReadlineBodySpec := by
  intro σ H X s
  refine ⟨fun R fuel size keepends => ?_, fun keepends line => ?_, fun line => ?_, fun _ _ _ _ _ => rfl,
    fun R size keepends fuel readsize line => ?_, fun R data => ?_, fun keepends l0 rest => ?_,
    fun keepends l0 => ?_, fun size keepends data line => ?_, fun readsize => ?_⟩
  · rcases s with ⟨⟨st, er, bb, e, cb, _ | _ | ⟨l, _ | ⟨x, _ | ⟨y, ys⟩⟩⟩⟩, w⟩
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
    simp only [Step, cmpV, intOf, PyS.pure_eq, PyS.pure', hlt, Bool.false_eq_true, ↓reduceIte]
  · refine ⟨?_, List.length_take_le _ _, List.take_append_drop _ _⟩
    rcases s with ⟨b, w⟩
    simp only at hc
    have hnn : ¬ n < 0 := by omega
    simp only [readResult, PyS.bind_eq, PyS.pure_eq, bind'_Step, Step_Step, Step_pure, Step_rget,
      Step_rset, Step_ite, ite_app, pure'_app, rget_app, rset_app, withCb, cmpV, intOf, hlt,
      Bool.false_eq_true, ↓reduceIte, hc, Step, sliceTo, sliceFrom, sliceIdx, startOf, stopOf, hnn,
      PyS.bind', PyS.pure']
    have h1 : min n.toNat c.length = n.toNat ∨ min n.toNat c.length = c.length := by omega
    rcases h1 with h1 | h1
    · rw [h1]
    · have hl : c.length ≤ n.toNat := by omega
      simp only [List.take_of_length_le hl, List.drop_of_length_le hl, h1, List.take_length,
        List.drop_length]

end PyLean.UnicodeObj.CodecsPy
