import PyLean.UnicodeObj.CodecsPyStream
import PyLean.UnicodeObj.CodecsPyInc

/-! Properties of the stream wrappers, `open` and `EncodedFile` of `Lib/codecs.py` (outside
`StreamReader.read`/`readline`). Each body is stated as the exact sequence of its steps: every
step is a primitive pinned here (attribute reads on `self`, `''.join`, `b''.join`, `splitlines`,
`== 0`) or a reviewed operation (`unpack2`, `truthV`, `addV`, `strV`) or a hook called with the
source's arguments, and the first exception stops the body with the state it left. -/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

/-- Run `x` from `s`, then `k` on the state and value it gave; an exception stops with its state. -/
def Step {S α β : Type} (x : PyS S α) (s : S) (k : S → α → S × Py β) : S × Py β :=
  match x s with
  | (s1, .ok a) => k s1 a
  | (s1, .error e) => (s1, .error e)

theorem Step_eq_bind {S α β : Type} (x : PyS S α) (s : S) (k : S → α → S × Py β) :
    Step x s k = PyS.bind' x (fun a s1 => k s1 a) s := by
  simp only [Step, PyS.bind']
  rcases x s with ⟨_, _ | _⟩ <;> rfl

/-- End with `v`. -/
def Done {S β : Type} (s : S) (v : β) : S × Py β := (s, .ok v)

/-! ## Attribute reads on `self`, `__getattr__` -/

/-- **Attribute reads on a stream wrapper fall back to the wrapped stream.** For every class,
world and instance state:
* `__getattr__(name)` (all four wrappers) reads `self.stream` (instance `__dict__`, then the class)
  and returns `getattr(stream, name)`: the hook's value or exception for a `str` name, the
  `TypeError` "attribute name must be string, not 'T'" for any other name; with no `stream`
  anywhere it raises `RecursionError` "maximum recursion depth exceeded", changing nothing;
* `self.n` gives the `__dict__` value, else the class attribute (a Python function as its bound
  method), else `__getattr__('n')`;
* `self.n(args)` calls a `__dict__` value or a non-function class attribute with exactly `args`, a
  Python function with `self` bound and `args`, `str()` gives `''`, and a name found by
  `__getattr__` is called with `args`. -/
def StreamAttrSpec : Prop :=
  ∀ (σ : Type) (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (s : St σ),
    (∀ name, s.1.lookup "stream" = none → C.attr "stream" = none →
      wGetattr C X name s = (s, .error (.named "RecursionError" "maximum recursion depth exceeded"))) ∧
    (∀ st, (s.1.lookup "stream" = some st ∨
          (s.1.lookup "stream" = none ∧ ∃ a, C.attr "stream" = some a ∧ a.asVal = st)) →
      (∀ n, wGetattr C X (.str n) s = X.getattr st n s) ∧
      (∀ v, (∀ n, v ≠ .str n) → wGetattr C X v s =
        (s, .error (.typeError s!"attribute name must be string, not '{String.ofList (cutUtf8 200 v.tpName.toList)}'")))) ∧
    (∀ n v, s.1.lookup n = some v → selfGet C X n s = (s, .ok v)) ∧
    (∀ n a, s.1.lookup n = none → C.attr n = some a → selfGet C X n s = (s, .ok a.asVal)) ∧
    (∀ n, s.1.lookup n = none → C.attr n = none → selfGet C X n s = wGetattr C X (.str (lit n)) s) ∧
    (∀ n v args, s.1.lookup n = some v →
      Step (selfMeth C X n) s (fun s1 f => callC H f args s1) = H.call v args [] s) ∧
    (∀ n v args, s.1.lookup n = none → C.attr n = some (.val v) →
      Step (selfMeth C X n) s (fun s1 f => callC H f args s1) = H.call v args [] s) ∧
    (∀ n b f args, s.1.lookup n = none → C.attr n = some (.fn b f) →
      Step (selfMeth C X n) s (fun s1 f => callC H f args s1) = f args s) ∧
    (∀ n, s.1.lookup n = none → C.attr n = some .strType →
      Step (selfMeth C X n) s (fun s1 f => callC H f [] s1) = (s, .ok (.str []))) ∧
    (∀ n args, s.1.lookup n = none → C.attr n = none →
      Step (selfMeth C X n) s (fun s1 f => callC H f args s1) =
        Step (wGetattr C X (.str (lit n))) s (fun s1 v => H.call v args [] s1))

theorem streamAttrSpec_proven : StreamAttrSpec := by
  intro σ C H X s
  refine ⟨fun name h1 h2 => ?_, fun st hst => ⟨fun n => ?_, fun v hv => ?_⟩, fun n v h => ?_,
    fun n a h1 h2 => ?_, fun n h1 h2 => ?_, fun n v args h => ?_, fun n v args h1 h2 => ?_,
    fun n b f args h1 h2 => ?_, fun n h1 h2 => ?_, fun n args h1 h2 => ?_⟩
  · simp [wGetattr, streamOf, selfFind, h1, h2, PyS.bind', recErr]
  · rcases hst with h | ⟨h1, a, h2, h3⟩
    · simp [wGetattr, streamOf, selfFind, h, PyS.bind']
    · subst h3; simp [wGetattr, streamOf, selfFind, h1, h2, PyS.bind']
  · have hs : streamOf C s = (s, .ok st) := by
      rcases hst with h | ⟨h1, a, h2, h3⟩
      · simp [streamOf, selfFind, h]
      · subst h3; simp [streamOf, selfFind, h1, h2]
    cases v with
    | str n => exact absurd rfl (hv n)
    | _ => simp [wGetattr, PyS.bind', hs, PyS.raise']
  · simp [selfGet, selfFind, h]
  · simp [selfGet, selfFind, h1, h2]
  · simp [selfGet, selfFind, h1, h2]
  · simp [Step, selfMeth, selfFind, h, callC]
  · simp [Step, selfMeth, selfFind, h1, h2, callC]
  · simp [Step, selfMeth, selfFind, h1, h2, callC]
  · simp [Step, selfMeth, selfFind, h1, h2, callC, PyS.pure']
  · simp only [Step, selfMeth, selfFind, h1, h2, Option.map_none]
    rcases wGetattr C X (.str (lit n)) s with ⟨s1, _ | v⟩ <;> rfl

/-! ## Joining, splitting, comparing with 0 -/

/-- **`''.join`, `b''.join`, `splitlines` and `== 0` as the wrappers use them.** For every world:
* `''.join(seq)` (`PyUnicode_Join`): `iter(seq)`'s `TypeError` (from `None`, an `int`, or a user
  `__iter__`) becomes "can only join an iterable", any other exception passes; the iterator is
  drained first, its exception passing; then the result is the concatenation when every item is a
  `str`, else the `TypeError` "sequence item i: expected str instance, T found" for the first
  other item `i` (`T` cut to 80 bytes);
* `b''.join(seq)`: the same iteration, then items in order: `bytes` and `bytearray` contribute
  their bytes, a user object its buffer (hook, effects kept), and anything else or a refused
  buffer gives "sequence item i: expected a bytes-like object, T found";
* `x.splitlines(k)` of a `str` (`bytes`, `bytearray`) is the list of `StrSearch.strSplitlines`
  (`bytesSplitlines`) lines of the same type, with `k`'s truth; `None`, `int` and exact tuples
  raise `AttributeError`; a user object's method answers;
* `v == 0` as a condition is `n == 0` for an `int`, false for `None`, `str`, `bytes`, `bytearray`
  and exact tuples, and the hook otherwise. -/
def StreamOpsSpec : Prop :=
  ∀ (σ : Type) (H : Hooks (St σ)) (X : SX (St σ)) (fuel : Nat) (s : St σ),
    (∀ seq s1 m, iterV H seq s = (s1, .error (.typeError m)) →
      strJoin H fuel seq s = (s1, .error (.typeError "can only join an iterable")) ∧
      bytesJoin H X fuel seq s = (s1, .error (.typeError "can only join an iterable"))) ∧
    (∀ seq s1 e, iterV H seq s = (s1, .error e) → (∀ m, e ≠ .typeError m) →
      strJoin H fuel seq s = (s1, .error e) ∧ bytesJoin H X fuel seq s = (s1, .error e)) ∧
    (∀ seq s1 it s2 e, iterV H seq s = (s1, .ok it) → drainI H fuel it s1 = (s2, .error e) →
      strJoin H fuel seq s = (s2, .error e) ∧ bytesJoin H X fuel seq s = (s2, .error e)) ∧
    (∀ seq s1 it s2 items, iterV H seq s = (s1, .ok it) → drainI H fuel it s1 = (s2, .ok items) →
      (∀ xs : List Str, items = xs.map Val.str → strJoin H fuel seq s = (s2, .ok xs.flatten)) ∧
      (∀ (pre : List Str) v post, items = pre.map Val.str ++ v :: post → (∀ x, v ≠ .str x) →
        strJoin H fuel seq s = (s2, .error (.typeError
          s!"sequence item {pre.length}: expected str instance, {String.ofList (cutUtf8 80 v.tpName.toList)} found"))) ∧
      bytesJoin H X fuel seq s = bytesJoinItems X 0 items s2) ∧
    (∀ i, bytesJoinItems X i [] s = (s, .ok [])) ∧
    (∀ i b rest, bytesJoinItems X i (.bytes b :: rest) s =
      Step (bytesJoinItems X (i + 1) rest) s (fun s1 r => (s1, .ok (b ++ r)))) ∧
    (∀ i b rest, bytesJoinItems X i (.bytearray b :: rest) s =
      Step (bytesJoinItems X (i + 1) rest) s (fun s1 r => (s1, .ok (b ++ r)))) ∧
    (∀ i v rest, (match v with | .obj _ _ | .tuple _ _ false => true | _ => false) = true →
      bytesJoinItems X i (v :: rest) s = Step (X.buffer v) s (fun s1 o => match o with
        | some b => Step (bytesJoinItems X (i + 1) rest) s1 (fun s2 r => (s2, .ok (b ++ r)))
        | none => (s1, .error (.typeError
            s!"sequence item {i}: expected a bytes-like object, {String.ofList (cutUtf8 80 v.tpName.toList)} found")))) ∧
    (∀ i v rest, (match v with | .none | .int _ | .str _ | .tuple _ _ true => true | _ => false) = true →
      bytesJoinItems X i (v :: rest) s = (s, .error (.typeError
        s!"sequence item {i}: expected a bytes-like object, {String.ofList (cutUtf8 80 v.tpName.toList)} found"))) ∧
    (∀ x k kw, splitlinesV H X (.str x) k kw s =
      Step (truthV H k) s (fun s1 b => (s1, .ok (.list ((StrSearch.strSplitlines x b).map .str))))) ∧
    (∀ x k kw, splitlinesV H X (.bytes x) k kw s =
      Step (truthV H k) s (fun s1 b => (s1, .ok (.list ((StrSearch.bytesSplitlines x b).map .bytes))))) ∧
    (∀ x k kw, splitlinesV H X (.bytearray x) k kw s =
      Step (truthV H k) s (fun s1 b => (s1, .ok (.list ((StrSearch.bytesSplitlines x b).map .bytearray))))) ∧
    (∀ v k kw, (match v with | .none | .int _ | .tuple _ _ true => true | _ => false) = true →
      splitlinesV H X v k kw s = (s, .error (attrMissing v.tpName "splitlines"))) ∧
    (∀ v k, userV v = true →
      splitlinesV H X v k true s = Step (X.methodKw v "splitlines" [] [("keepends", k)]) s
        (fun s1 r => (s1, .ok (.other r))) ∧
      splitlinesV H X v k false s = Step (H.method v "splitlines" [k]) s (fun s1 r => (s1, .ok (.other r)))) ∧
    (∀ n, eqZero X (.int n) s = (s, .ok (n == 0))) ∧
    (∀ v, (match v with | .none | .str _ | .bytes _ | .bytearray _ | .tuple _ _ true => true | _ => false) = true →
      eqZero X v s = (s, .ok false)) ∧
    (∀ v, userV v = true → eqZero X v s = X.eqZero v s)

theorem strJoinItems_strs (xs : List Str) (i : Nat) :
    strJoinItems i (xs.map Val.str) = .ok xs.flatten := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [strJoinItems, ih, bind, Except.bind, pure, Except.pure]

theorem strJoinItems_bad (pre : List Str) (v : Val) (post : List Val) (hv : ∀ x, v ≠ .str x) (i : Nat) :
    strJoinItems i (pre.map Val.str ++ v :: post) = .error (.typeError
      s!"sequence item {i + pre.length}: expected str instance, {String.ofList (cutUtf8 80 v.tpName.toList)} found") := by
  induction pre generalizing i with
  | nil =>
    cases v with
    | str x => exact absurd rfl (hv x)
    | _ => simp [strJoinItems]
  | cons x xs ih =>
    have e : i + (xs.length + 1) = i + 1 + xs.length := by omega
    simp only [List.map_cons, List.cons_append, List.length_cons, e]
    simp only [strJoinItems, ih (i + 1), bind, Except.bind]

theorem streamOpsSpec_proven : StreamOpsSpec := by
  intro σ H X fuel s
  refine ⟨fun seq s1 m h => ?_, fun seq s1 e h he => ?_, fun seq s1 it s2 e h1 h2 => ?_,
    fun seq s1 it s2 items h1 h2 => ⟨fun xs hx => ?_, fun pre v post hx hv => ?_, ?_⟩,
    fun i => rfl, fun i b rest => ?_, fun i b rest => ?_, fun i v rest hv => ?_, fun i v rest hv => ?_,
    fun x k kw => ?_, fun x k kw => ?_, fun x k kw => ?_, fun v k kw hv => ?_, fun v k hv => ?_,
    fun n => rfl, fun v hv => ?_, fun v hv => ?_⟩
  · exact ⟨by simp [strJoin, seqFast, h, PyS.bind'], by simp [bytesJoin, seqFast, h, PyS.bind']⟩
  · have : seqFast H fuel seq s = (s1, .error e) := by
      simp only [seqFast, h] <;> (try (cases e <;> simp_all))
    exact ⟨by simp [strJoin, this, PyS.bind'], by simp [bytesJoin, this, PyS.bind']⟩
  · have : seqFast H fuel seq s = (s2, .error e) := by simp [seqFast, h1, h2]
    exact ⟨by simp [strJoin, this, PyS.bind'], by simp [bytesJoin, this, PyS.bind']⟩
  · have : seqFast H fuel seq s = (s2, .ok items) := by simp [seqFast, h1, h2]
    subst hx
    simp [strJoin, this, PyS.bind', strJoinItems_strs, PyS.pure']
  · have : seqFast H fuel seq s = (s2, .ok items) := by simp [seqFast, h1, h2]
    subst hx
    have := strJoinItems_bad pre v post hv 0
    simp only [Nat.zero_add] at this
    simp [strJoin, *, PyS.bind', PyS.raise']
  · have : seqFast H fuel seq s = (s2, .ok items) := by simp [seqFast, h1, h2]
    simp [bytesJoin, this, PyS.bind']
  · simp only [bytesJoinItems, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', Step]
    rcases bytesJoinItems X (i + 1) rest s with ⟨s1, _ | _⟩ <;> rfl
  · simp only [bytesJoinItems, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', Step]
    rcases bytesJoinItems X (i + 1) rest s with ⟨s1, _ | _⟩ <;> rfl
  · have key : ∀ (o : PyS (St σ) (Option Bytes)), o = X.buffer v →
        bytesJoinItems X i (v :: rest) s = Step o s (fun s1 o => match o with
          | some b => Step (bytesJoinItems X (i + 1) rest) s1 (fun s2 r => (s2, .ok (b ++ r)))
          | none => (s1, .error (.typeError
              s!"sequence item {i}: expected a bytes-like object, {String.ofList (cutUtf8 80 v.tpName.toList)} found"))) := by
      intro o ho
      subst ho
      cases v with
      | obj id tp =>
        simp only [bytesJoinItems, PyS.bind_eq, PyS.bind', Step]
        rcases X.buffer _ s with ⟨s1, _ | (_ | b)⟩
        · rfl
        · rfl
        · simp only [PyS.pure_eq, PyS.pure', PyS.bind']
          rcases bytesJoinItems X (i + 1) rest s1 with ⟨s2, _ | _⟩ <;> rfl
      | tuple id items ex =>
        cases ex
        · simp only [bytesJoinItems, PyS.bind_eq, PyS.bind', Step]
          rcases X.buffer _ s with ⟨s1, _ | (_ | b)⟩
          · rfl
          · rfl
          · simp only [PyS.pure_eq, PyS.pure', PyS.bind']
            rcases bytesJoinItems X (i + 1) rest s1 with ⟨s2, _ | _⟩ <;> rfl
        · simp at hv
      | _ => simp at hv
    exact key _ rfl
  · cases v with
    | tuple id items ex => cases ex <;> simp at hv; rfl
    | none | int _ | str _ => rfl
    | _ => simp at hv
  · simp only [splitlinesV, PyS.bind_eq, PyS.bind', Step, PyS.pure_eq, PyS.pure']
    rcases truthV H k s with ⟨s1, _ | _⟩ <;> rfl
  · simp only [splitlinesV, PyS.bind_eq, PyS.bind', Step, PyS.pure_eq, PyS.pure']
    rcases truthV H k s with ⟨s1, _ | _⟩ <;> rfl
  · simp only [splitlinesV, PyS.bind_eq, PyS.bind', Step, PyS.pure_eq, PyS.pure']
    rcases truthV H k s with ⟨s1, _ | _⟩ <;> rfl
  · cases v with
    | tuple id items ex => cases ex <;> simp at hv; rfl
    | none | int _ => rfl
    | _ => simp at hv
  · have h2 : ∀ (r : PyS (St σ) Val), (Step r s (fun s1 r => (s1, Except.ok (Lines.other r))) =
        PyS.bind' r (fun r => PyS.pure' (Lines.other r)) s) := by
      intro r; simp only [Step, PyS.bind', PyS.pure']; rcases r s with ⟨s1, _ | _⟩ <;> rfl
    cases v with
    | obj id tp => exact ⟨by rw [h2]; rfl, by rw [h2]; rfl⟩
    | tuple id items ex =>
      cases ex
      · exact ⟨by rw [h2]; rfl, by rw [h2]; rfl⟩
      · simp [userV] at hv
    | _ => simp [userV] at hv
  · cases v with
    | tuple id items ex => cases ex <;> simp at hv; rfl
    | none | str _ | bytes _ | bytearray _ => rfl
    | _ => simp at hv
  · cases v with
    | obj id tp => rfl
    | tuple id items ex =>
      cases ex
      · rfl
      · simp [userV] at hv
    | _ => simp [userV] at hv

end PyLean.UnicodeObj.CodecsPy
