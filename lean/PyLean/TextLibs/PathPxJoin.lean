import PyLean.TextLibs.PathPxSplit

/-!
`posixpath.join` (`Lib/posixpath.py:73-93`, 3.15.2) for every argument list. `__fspath__` of an argument, and what
`genericpath._check_arg_types` asks of it (`isinstance`, which a `__class__` property can answer, and the name of the class), are
arbitrary functions of the interpreter state, which may raise, so that how often and in which order they are asked is part of the result.

`joinJ` mirrors the body; `PxJoinAny` gives its result for every input; `join_unique` says that no other function satisfies it; the
end of the file refutes wrong ones. (`joinP` of `PathModel.lean` is the stateless model that the callers of `join` use.)

Scope: a `str` or `bytes` is one that behaves as its text: an instance of a subclass that overrides something `join` uses (`__bool__`,
`__len__`, `startswith`, `endswith`, `+`, or `__class__`) is not modelled.
-/

namespace PyLean.TextLibs.Path

open PyLean

/-- An exception raised by Python code; `caught` is `isinstance(e, (TypeError, AttributeError, BytesWarning))`. -/
structure Raised where
  exc : PyExc
  caught : Bool
  deriving Repr, DecidableEq, Inhabited

/-- What a call of `__fspath__` gives: a `str` or `bytes`, an object of another class, or an exception. -/
inductive FsRes where
  | path (v : PV)
  | bad (cls : String)
  | raised (e : Raised)
  deriving Repr, DecidableEq, Inhabited

/-- An object that is neither a `str` nor a `bytes`: the name of its type, its `__fspath__` if it has one, and what
`_check_arg_types` finds: `isinstance(s, str)`, `isinstance(s, bytes)` and the text of `{s.__class__.__name__!r}`. -/
structure ObjArg (σ : Type) where
  name : String
  fspath : Option (σ → FsRes × σ)
  isStr : σ → Py Bool × σ
  isBytes : σ → Py Bool × σ
  clsRepr : σ → Py String × σ

/-- An argument: a `str` or `bytes`, or another object. -/
inductive JArg (σ : Type) where
  | val (v : PV)
  | obj (o : ObjArg σ)

variable {σ : Type}

def typeE (m : String) : Raised := ⟨.typeError m, true⟩

/-- `%.200s` of a type name: whole characters of the first 200 bytes of its UTF-8. -/
def cut200 (t : String) : String :=
  let rec go : Nat → List Char → List Char
    | _, [] => []
    | n, c :: cs => if c.utf8Size ≤ n then c :: go (n - c.utf8Size) cs else []
  String.ofList (go 200 t.toList)

/-- `os.fspath(a)`, `PyOS_FSPath`, `Modules/posixmodule.c:17370-17406`. -/
def fspathJ (a : JArg σ) (s : σ) : Except Raised PV × σ :=
  match a with
  | .val v => (.ok v, s)
  | .obj o =>
    match o.fspath with
    | none => (.error (typeE s!"expected str, bytes or os.PathLike object, not {cut200 o.name}"), s)
    | some call =>
      match call s with
      | (.path v, s) => (.ok v, s)
      | (.bad t, s) => (.error (typeE s!"expected {cut200 o.name}.__fspath__() to return str or bytes, not {cut200 t}"), s)
      | (.raised e, s) => (.error e, s)

/-- `isinstance(s, str)`, `isinstance(s, bytes)` and `{s.__class__.__name__!r}` (never asked of a `str` or `bytes`). -/
def JArg.isStr : JArg σ → σ → Py Bool × σ
  | .val v, s => (.ok (!v.isb), s)
  | .obj o, s => o.isStr s
def JArg.isBytes : JArg σ → σ → Py Bool × σ
  | .val v, s => (.ok v.isb, s)
  | .obj o, s => o.isBytes s
def JArg.clsRepr : JArg σ → σ → Py String × σ
  | .val v, s => (.ok (if v.isb then "'bytes'" else "'str'"), s)
  | .obj o, s => o.clsRepr s

def kindName (b : Bool) : String := if b then "bytes" else "str"

/-- `v.startswith(sep)` and `v.endswith(sep)`; `m` is the name of the method. -/
def affixJ (m : String) (test : List Nat → Bool) (v sep : PV) : Except Raised Bool :=
  if v.isb = sep.isb then .ok (test v.s)
  else .error (typeE s!"{m} first arg must be {kindName v.isb} or a tuple of {kindName v.isb}, not {kindName sep.isb}")

/-- `a + b`. -/
def addJ (a b : PV) : Except Raised PV :=
  if a.isb = b.isb then .ok ⟨a.isb, a.s ++ b.s⟩
  else if a.isb then .error (typeE "can't concat str to bytes")
  else .error (typeE "can only concatenate str (not \"bytes\") to str")

/-- The body of the loop after `b = os.fspath(b)`, `Lib/posixpath.py:83-88`. -/
def stepJ (sep path b : PV) : Except Raised PV := do
  if (← affixJ "startswith" (fun s => s.head? == some 47) b sep) || path.s.isEmpty then return b
  else if ← affixJ "endswith" (fun s => s.getLast? == some 47) path sep then addJ path b
  else addJ path (← addJ sep b)

/-- `for b in p:`, `Lib/posixpath.py:81-88`. -/
def loopJ (sep : PV) : List (JArg σ) → PV → σ → Except Raised PV × σ
  | [], path, s => (.ok path, s)
  | b :: p, path, s =>
    match fspathJ b s with
    | (.error e, s) => (.error e, s)
    | (.ok b, s) =>
      match stepJ sep path b with
      | .error e => (.error e, s)
      | .ok path => loopJ sep p path s

/-- `genericpath._check_arg_types`, `Lib/genericpath.py:190-201`. -/
def checkJ (fn : String) : List (JArg σ) → (hasstr hasbytes : Bool) → σ → Py Unit × σ
  | [], hasstr, hasbytes, s =>
    if hasstr && hasbytes then (.error (.typeError "Can't mix strings and bytes in path components"), s) else (.ok (), s)
  | x :: r, hasstr, hasbytes, s =>
    match x.isStr s with
    | (.error e, s) => (.error e, s)
    | (.ok true, s) => checkJ fn r true hasbytes s
    | (.ok false, s) =>
      match x.isBytes s with
      | (.error e, s) => (.error e, s)
      | (.ok true, s) => checkJ fn r hasstr true s
      | (.ok false, s) =>
        match x.clsRepr s with
        | (.error e, s) => (.error e, s)
        | (.ok n, s) => (.error (.typeError s!"{fn}() argument must be str, bytes, or os.PathLike object, not {n}"), s)

/-- `except (TypeError, AttributeError, BytesWarning): genericpath._check_arg_types(fn, *args); raise`. -/
def exceptJ {α : Type} (fn : String) (args : List (JArg σ)) (e : Raised) (s : σ) : Py α × σ :=
  if e.caught then
    match checkJ fn args false false s with
    | (.error x, s) => (.error x, s)
    | (.ok (), s) => (.error e.exc, s)
  else (.error e.exc, s)

/-- `posixpath.join(a, *p)`, `Lib/posixpath.py:73-93`. `_get_sep(a)` is of the kind of `a`. -/
def joinJ (a : JArg σ) (p : List (JArg σ)) (s : σ) : Py PV × σ :=
  match fspathJ a s with
  | (.error e, s) => (.error e.exc, s)
  | (.ok a, s) =>
    let sep := getSepP (.val a)
    match loopJ sep p a s with
    | (.ok path, s) => (.ok path, s)
    | (.error e, s) => exceptJ "join" (.val a :: p) e s

/-! ### The statement -/

/-- One more part `b` after the path `p`: an absolute `b` replaces it, as does any `b` after an empty path; otherwise `b` follows it,
after a `/` unless the path ends in one. -/
def glue (p b : List Nat) : List Nat :=
  if b.head? = some 47 ∨ p = [] then b else if p.getLast? = some 47 then p ++ b else p ++ [47] ++ b

/-- The parts put together, from the left. -/
def joined (a : List Nat) (ts : List (List Nat)) : List Nat := ts.foldl glue a

/-- `os.fspath` of the arguments, called in order from the state `s`, gives the texts `ts`, all of the kind `k`, and leaves `s'`. -/
inductive Reads (k : Bool) : List (JArg σ) → σ → List (List Nat) → σ → Prop where
  | nil {s : σ} : Reads k [] s [] s
  | cons {b : JArg σ} {r : List (JArg σ)} {s s1 s2 : σ} {t : List Nat} {ts : List (List Nat)} :
    fspathJ b s = (.ok ⟨k, t⟩, s1) → Reads k r s1 ts s2 → Reads k (b :: r) s (t :: ts) s2

/-- The text of `b.startswith(sep)` for a `b` of the kind `kb` and a `sep` of the other one. -/
def mixText (kb : Bool) : String :=
  if kb then "startswith first arg must be bytes or a tuple of bytes, not str" else "startswith first arg must be str or a tuple of str, not bytes"

/-- `os.fspath(b)` fails with `x`, a `TypeError`, an `AttributeError` or a `BytesWarning`, or it gives the other kind than `k`, and
then `x` is the `TypeError` of `startswith`. -/
def BadPart (k : Bool) (b : JArg σ) (s s' : σ) (x : PyExc) : Prop :=
  (∃ e, fspathJ b s = (.error e, s') ∧ e.caught = true ∧ x = e.exc) ∨ ∃ v, fspathJ b s = (.ok v, s') ∧ v.isb ≠ k ∧ x = .typeError (mixText v.isb)

/-- `isinstance` finds each argument, asked in order from the state `s`, to be a `str` or a `bytes`; the list says which are `bytes`.
The second question is put only when the answer to the first is no. -/
inductive Kinds : List (JArg σ) → σ → List Bool → σ → Prop where
  | nil {s : σ} : Kinds [] s [] s
  | str {x : JArg σ} {r : List (JArg σ)} {s s1 s2 : σ} {ks : List Bool} : x.isStr s = (.ok true, s1) → Kinds r s1 ks s2 → Kinds (x :: r) s (false :: ks) s2
  | bytes {x : JArg σ} {r : List (JArg σ)} {s s1 s2 s3 : σ} {ks : List Bool} :
    x.isStr s = (.ok false, s1) → x.isBytes s1 = (.ok true, s2) → Kinds r s2 ks s3 → Kinds (x :: r) s (true :: ks) s3

/-- The arguments `args` of `fn` as `isinstance` sees them decide what comes of the exception `x`, from the state `s`.
* All are `str` or `bytes`, and there are both: the `TypeError` "Can't mix ...".
* All are of one kind: `x` itself.
* The first that is neither: the `TypeError` with the name of its class. An exception of these questions replaces `x`. -/
def Explained {α : Type} (fn : String) (args : List (JArg σ)) (x : PyExc) (s : σ) (R : Py α × σ) : Prop :=
  (∀ ks s', Kinds args s ks s' →
    (true ∈ ks → false ∈ ks → R = (.error (.typeError "Can't mix strings and bytes in path components"), s')) ∧
    (true ∉ ks ∨ false ∉ ks → R = (.error x, s'))) ∧
  (∀ pre (b : JArg σ) post ks s1 s2, args = pre ++ b :: post → Kinds pre s ks s1 →
    (∀ e, b.isStr s1 = (.error e, s2) → R = (.error e, s2)) ∧
    (b.isStr s1 = (.ok false, s2) → ∀ s3,
      (∀ e, b.isBytes s2 = (.error e, s3) → R = (.error e, s3)) ∧
      (b.isBytes s2 = (.ok false, s3) → ∀ s4,
        (∀ e, b.clsRepr s3 = (.error e, s4) → R = (.error e, s4)) ∧
        (∀ n, b.clsRepr s3 = (.ok n, s4) →
          R = (.error (.typeError (fn ++ "() argument must be str, bytes, or os.PathLike object, not " ++ n)), s4)))))

abbrev JoinFn := ∀ {σ : Type}, JArg σ → List (JArg σ) → σ → Py PV × σ

/-- The arguments are read by `os.fspath` in order, each once, up to the first that is not good, and none after it.
* An error of `os.fspath(a)` is the result.
* When all are of one kind, the result is `joined`, of that kind.
* An exception of a later argument that is no `TypeError`, `AttributeError` or `BytesWarning` is the result.
* When a later one fails with one of these, or is of the other kind than `a`, the arguments as they were given are looked at
  (`Explained`), those that were never read too. -/
def PxJoinSpec (F : JoinFn) : Prop :=
  ∀ (σ : Type) (a : JArg σ) (p : List (JArg σ)) (s s1 : σ),
    (∀ e, fspathJ a s = (.error e, s1) → F a p s = (.error e.exc, s1)) ∧
    (∀ v, fspathJ a s = (.ok v, s1) →
      (∀ ts s2, Reads v.isb p s1 ts s2 → F a p s = (.ok ⟨v.isb, joined v.s ts⟩, s2)) ∧
      (∀ (pre : List (JArg σ)) (b : JArg σ) (post : List (JArg σ)) (ts : List (List Nat)) (s2 s3 : σ), p = pre ++ b :: post → Reads v.isb pre s1 ts s2 →
        (∀ e, fspathJ b s2 = (.error e, s3) → e.caught = false → F a p s = (.error e.exc, s3)) ∧
        (∀ x, BadPart v.isb b s2 s3 x → Explained "join" (.val v :: p) x s3 (F a p s))))

/-- What the documentation says of the parts: an absolute part discards all before it; an empty last part gives a path that ends in
`/`, unless it is empty; and with no absolute part and `a` not empty, the path begins with `a`. -/
def PxJoinedDoc : Prop :=
  (∀ a l b r, List.head? b = some 47 → joined a (l ++ b :: r) = joined b r) ∧
  (∀ a l, joined a (l ++ [[]]) = [] ∨ (joined a (l ++ [[]])).getLast? = some 47) ∧
  (∀ a ts, a ≠ [] → (∀ t ∈ ts, List.head? t ≠ some 47) → a <+: joined a ts)

def PxJoinAny : Prop := PxJoinSpec @joinJ ∧ PxJoinedDoc

/-! ### The proof -/

theorem stepJ_same (k : Bool) (p b : List Nat) : stepJ ⟨k, [47]⟩ ⟨k, p⟩ ⟨k, b⟩ = .ok ⟨k, glue p b⟩ := by
  simp only [stepJ, affixJ, addJ, glue, ite_true, bind, Except.bind, pure, Except.pure, List.append_assoc]
  by_cases h1 : b.head? = some 47
  · simp [h1]
  · by_cases h2 : p = []
    · simp [h2]
    · by_cases h3 : p.getLast? = some 47
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

theorem stepJ_mixed (k : Bool) (p : List Nat) (b : PV) (h : b.isb ≠ k) : stepJ ⟨k, [47]⟩ ⟨k, p⟩ b = .error (typeE (mixText b.isb)) := by
  simp only [stepJ, affixJ, if_neg h, bind, Except.bind]
  cases hb : b.isb <;> cases k <;> simp_all [mixText, kindName, toString]

theorem loopJ_reads {k : Bool} {pre : List (JArg σ)} {s s2 : σ} {ts : List (List Nat)} (h : Reads k pre s ts s2) :
    ∀ (rest : List (JArg σ)) (a : List Nat),
      loopJ ⟨k, [47]⟩ (pre ++ rest) ⟨k, a⟩ s = loopJ ⟨k, [47]⟩ rest ⟨k, joined a ts⟩ s2 := by
  induction h with
  | nil => intro rest a; rfl
  | cons h1 _ ih =>
    intro rest a
    simp only [List.cons_append, loopJ, h1, stepJ_same]
    exact ih rest _

/-- `_check_arg_types` once the arguments `pre` have been seen. -/
theorem checkJ_kinds (fn : String) {pre : List (JArg σ)} {s s1 : σ} {ks : List Bool} (h : Kinds pre s ks s1) :
    ∀ (rest : List (JArg σ)) (i j : Bool),
      checkJ fn (pre ++ rest) i j s = checkJ fn rest (i || decide (false ∈ ks)) (j || decide (true ∈ ks)) s1 := by
  induction h with
  | nil => intro rest i j; simp
  | str h1 _ ih =>
    intro rest i j
    simp only [List.cons_append, checkJ, h1]
    rw [ih]
    simp
  | bytes h1 h2 _ ih =>
    intro rest i j
    simp only [List.cons_append, checkJ, h1, h2]
    rw [ih]
    simp

theorem explained_except {α : Type} (fn : String) (args : List (JArg σ)) (x : Raised) (hx : x.caught = true) (s : σ) :
    Explained fn args x.exc s (exceptJ (α := α) fn args x s) := by
  simp only [exceptJ, hx, ite_true]
  refine ⟨fun ks s' h => ?_, fun pre b post ks s1 s2 e h => ?_⟩
  · have := checkJ_kinds fn h [] false false
    rw [List.append_nil] at this
    rw [this]
    refine ⟨fun h1 h2 => by simp [checkJ, h1, h2], fun h1 => ?_⟩
    rcases h1 with h1 | h1 <;> simp [checkJ, h1]
  · rw [e, checkJ_kinds fn h]
    refine ⟨fun e h1 => by simp only [checkJ, h1], fun h1 s3 => ⟨fun e h2 => by simp only [checkJ, h1, h2], fun h2 s4 =>
      ⟨fun e h3 => by simp only [checkJ, h1, h2, h3], fun n h3 => ?_⟩⟩⟩
    simp only [checkJ, h1, h2, h3]
    rfl

/-- All arguments are found to be a `str` or a `bytes`, or there is a first one that is not. -/
theorem kinds_cases : ∀ (p : List (JArg σ)) (s : σ),
    (∃ ks s', Kinds p s ks s') ∨
    ∃ pre b post ks s1 s2, p = pre ++ b :: post ∧ Kinds pre s ks s1 ∧
      ((∃ e, b.isStr s1 = (.error e, s2)) ∨ (b.isStr s1 = (.ok false, s2) ∧ ∃ s3,
        ((∃ e, b.isBytes s2 = (.error e, s3)) ∨ b.isBytes s2 = (.ok false, s3))))
  | [], s => .inl ⟨_, _, .nil⟩
  | b :: p, s => by
    rcases h : b.isStr s with ⟨e | t, s1⟩
    · exact .inr ⟨[], b, p, [], s, s1, rfl, .nil, .inl ⟨e, h⟩⟩
    · cases t with
      | true =>
        rcases kinds_cases p s1 with ⟨ks, s', hk⟩ | ⟨pre, b', post, ks, s2, s3, e, hk, hx⟩
        · exact .inl ⟨_, _, .str h hk⟩
        · exact .inr ⟨b :: pre, b', post, _, s2, s3, by rw [e]; rfl, .str h hk, hx⟩
      | false =>
        rcases h2 : b.isBytes s1 with ⟨e | t, s2⟩
        · exact .inr ⟨[], b, p, [], s, s1, rfl, .nil, .inr ⟨h, s2, .inl ⟨e, h2⟩⟩⟩
        · cases t with
          | false => exact .inr ⟨[], b, p, [], s, s1, rfl, .nil, .inr ⟨h, s2, .inr h2⟩⟩
          | true =>
            rcases kinds_cases p s2 with ⟨ks, s', hk⟩ | ⟨pre, b', post, ks, s3, s4, e, hk, hx⟩
            · exact .inl ⟨_, _, .bytes h h2 hk⟩
            · exact .inr ⟨b :: pre, b', post, _, s3, s4, by rw [e]; rfl, .bytes h h2 hk, hx⟩

theorem explained_unique {α : Type} {fn : String} {args : List (JArg σ)} {x : PyExc} {s : σ} {R R' : Py α × σ}
    (h : Explained fn args x s R) (h' : Explained fn args x s R') : R = R' := by
  rcases kinds_cases args s with ⟨ks, s', hk⟩ | ⟨pre, b, post, ks, s1, s2, e, hk, ⟨e', h1⟩ | ⟨h1, s3, ⟨e', h2⟩ | h2⟩⟩
  · by_cases h1 : true ∈ ks
    · by_cases h2 : false ∈ ks
      · exact ((h.1 ks s' hk).1 h1 h2).trans ((h'.1 ks s' hk).1 h1 h2).symm
      · exact ((h.1 ks s' hk).2 (.inr h2)).trans ((h'.1 ks s' hk).2 (.inr h2)).symm
    · exact ((h.1 ks s' hk).2 (.inl h1)).trans ((h'.1 ks s' hk).2 (.inl h1)).symm
  · exact ((h.2 pre b post ks s1 s2 e hk).1 e' h1).trans ((h'.2 pre b post ks s1 s2 e hk).1 e' h1).symm
  · exact (((h.2 pre b post ks s1 s2 e hk).2 h1 s3).1 e' h2).trans (((h'.2 pre b post ks s1 s2 e hk).2 h1 s3).1 e' h2).symm
  · have f := ((h.2 pre b post ks s1 s2 e hk).2 h1 s3).2 h2
    have g := ((h'.2 pre b post ks s1 s2 e hk).2 h1 s3).2 h2
    rcases h3 : b.clsRepr s3 with ⟨e' | n, s4⟩
    · exact ((f s4).1 e' h3).trans ((g s4).1 e' h3).symm
    · exact ((f s4).2 n h3).trans ((g s4).2 n h3).symm

theorem getSep_pv (v : PV) : getSepP (.val v) = ⟨v.isb, [47]⟩ := by
  obtain ⟨b, t⟩ := v; cases b <;> simp [getSepP]

theorem joinJ_ok {a : JArg σ} {p : List (JArg σ)} {s s1 : σ} {v : PV} (h : fspathJ a s = (.ok v, s1)) :
    joinJ a p s = match loopJ ⟨v.isb, [47]⟩ p v s1 with
      | (.ok path, s) => (.ok path, s)
      | (.error e, s) => exceptJ "join" (.val v :: p) e s := by
  simp only [joinJ, h, getSep_pv]

theorem loopJ_bad {k : Bool} {b : JArg σ} {post : List (JArg σ)} {s s' : σ} {t : List Nat} {x : PyExc} (h : BadPart k b s s' x) :
    ∃ e, loopJ ⟨k, [47]⟩ (b :: post) ⟨k, t⟩ s = (.error e, s') ∧ e.caught = true ∧ e.exc = x := by
  rcases h with ⟨e, h, hc, rfl⟩ | ⟨u, h, hu, rfl⟩
  · exact ⟨e, by simp only [loopJ, h], hc, rfl⟩
  · exact ⟨typeE (mixText u.isb), by simp only [loopJ, h, stepJ_mixed k t u hu], rfl, rfl⟩

theorem pxJoinSpec_joinJ : PxJoinSpec @joinJ := by
  intro σ a p s s1
  refine ⟨fun e h => by simp only [joinJ, h], fun v h => ⟨fun ts s2 hr => ?_, fun pre b post ts s2 s3 hp hr => ?_⟩⟩
  · have := loopJ_reads hr [] v.s
    rw [List.append_nil] at this
    rw [joinJ_ok h, this]
    rfl
  · have hl := loopJ_reads hr (b :: post) v.s
    rw [← hp] at hl
    refine ⟨fun e h1 hc => ?_, fun x hb => ?_⟩
    · have h2 : loopJ ⟨v.isb, [47]⟩ (b :: post) ⟨v.isb, joined v.s ts⟩ s2 = (.error e, s3) := by simp only [loopJ, h1]
      rw [joinJ_ok h, hl.trans h2]
      simp only [exceptJ, hc, Bool.false_eq_true, ite_false]
    · obtain ⟨e, h2, hc, rfl⟩ := loopJ_bad (post := post) (t := joined v.s ts) hb
      rw [joinJ_ok h, hl.trans h2]
      exact explained_except "join" _ e hc s3

theorem pxJoinedDoc : PxJoinedDoc := by
  refine ⟨fun a l b r h => ?_, fun a l => ?_, fun a ts => ?_⟩
  · simp only [joined, List.foldl_append, List.foldl_cons]
    rw [show glue (l.foldl glue a) b = b by simp [glue, h]]
  · simp only [joined, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize l.foldl glue a = p
    by_cases h1 : p = []
    · left; simp [glue, h1]
    · right
      by_cases h2 : p.getLast? = some 47
      · simp [glue, h1, h2]
      · simp [glue, h1, h2]
  · have key : ∀ (ts : List (List Nat)) (b : List Nat), a ≠ [] → a <+: b → (∀ t ∈ ts, t.head? ≠ some 47) → a <+: joined b ts := by
      intro ts
      induction ts with
      | nil => intro b _ h _; exact h
      | cons t ts ih =>
        intro b ha hb ht
        have hne : b ≠ [] := by
          rintro rfl
          exact ha (List.prefix_nil.1 hb)
        refine ih _ ha ?_ (fun x hx => ht x (List.mem_cons_of_mem _ hx))
        have h1 := ht t (List.mem_cons_self ..)
        by_cases h2 : b.getLast? = some 47
        · rw [show glue b t = b ++ t by simp [glue, h1, hne, h2]]
          exact hb.trans (List.prefix_append _ _)
        · rw [show glue b t = b ++ ([47] ++ t) by simp [glue, h1, hne, h2]]
          exact hb.trans (List.prefix_append _ _)
    exact fun ha ht => key ts a ha (List.prefix_refl _) ht

theorem pxJoinAny_proven : PxJoinAny := ⟨pxJoinSpec_joinJ, pxJoinedDoc⟩

/-- The arguments are all good, or there is a first one that is not. -/
theorem reads_cases (k : Bool) : ∀ (p : List (JArg σ)) (s : σ),
    (∃ ts s2, Reads k p s ts s2) ∨
    ∃ pre b post ts s2 s3, p = pre ++ b :: post ∧ Reads k pre s ts s2 ∧
      ((∃ e, fspathJ b s2 = (.error e, s3) ∧ e.caught = false) ∨ ∃ x, BadPart k b s2 s3 x)
  | [], s => .inl ⟨_, _, .nil⟩
  | b :: p, s => by
    rcases h : fspathJ b s with ⟨e | v, s1⟩
    · refine .inr ⟨[], b, p, [], s, s1, rfl, .nil, ?_⟩
      cases hc : e.caught with
      | false => exact .inl ⟨e, h, hc⟩
      | true => exact .inr ⟨_, .inl ⟨e, h, hc, rfl⟩⟩
    · by_cases hk : v.isb = k
      · have h : fspathJ b s = (.ok ⟨k, v.s⟩, s1) := by rw [h, ← hk]
        rcases reads_cases k p s1 with ⟨ts, s2, hr⟩ | ⟨pre, b', post, ts, s2, s3, e, hr, hx⟩
        · exact .inl ⟨_, _, .cons h hr⟩
        · exact .inr ⟨b :: pre, b', post, _, s2, s3, by rw [e]; rfl, .cons h hr, hx⟩
      · exact .inr ⟨[], b, p, [], s, s1, rfl, .nil, .inr ⟨_, .inr ⟨v, h, hk, rfl⟩⟩⟩

theorem join_unique {F : JoinFn} (hF : PxJoinSpec F) (a : JArg σ) (p : List (JArg σ)) (s : σ) : F a p s = joinJ a p s := by
  rcases h : fspathJ a s with ⟨e | v, s1⟩
  · exact ((hF σ a p s s1).1 e h).trans ((pxJoinSpec_joinJ σ a p s s1).1 e h).symm
  · have f := (hF σ a p s s1).2 v h
    have g := (pxJoinSpec_joinJ σ a p s s1).2 v h
    rcases reads_cases v.isb p s1 with ⟨ts, s2, hr⟩ | ⟨pre, b, post, ts, s2, s3, hp, hr, ⟨e, h1, hc⟩ | ⟨x, hb⟩⟩
    · exact (f.1 ts s2 hr).trans (g.1 ts s2 hr).symm
    · exact ((f.2 pre b post ts s2 s3 hp hr).1 e h1 hc).trans ((g.2 pre b post ts s2 s3 hp hr).1 e h1 hc).symm
    · exact explained_unique ((f.2 pre b post ts s2 s3 hp hr).2 x hb) ((g.2 pre b post ts s2 s3 hp hr).2 x hb)

/-! ### Wrong functions -/

namespace WrongJoin

/-- Only the first two parts are joined: `JoinLaw`, for two parts, lets it through. -/
def joinTwo : JoinFn := fun a p s => joinJ a (p.take 1) s
/-- An absolute part does not discard what is before it. -/
def joinKeeps : JoinFn := fun {σ} a p s =>
  joinJ a (p.map fun (b : JArg σ) => match b with | .val v => .val ⟨v.isb, v.s.dropWhile (· == 47)⟩ | b => b) s
/-- An empty path gets its `/` too. -/
def joinEmpty : JoinFn := fun a p s =>
  match a, p with
  | .val ⟨k, []⟩, .val ⟨k', b⟩ :: _ => if k = k' then (.ok ⟨k, 47 :: b⟩, s) else joinJ a p s
  | a, p => joinJ a p s
/-- All arguments are read first. -/
def joinReadsAll : JoinFn := fun a p s =>
  match joinJ a p s with
  | (.error e, _) => (.error e, p.foldl (fun s b => (fspathJ b s).2) (fspathJ a s).2)
  | r => r
/-- The exception of the loop is raised as it is, with no check of the arguments. -/
def joinNoCheck : JoinFn := fun a p s =>
  match fspathJ a s with
  | (.error e, s) => (.error e.exc, s)
  | (.ok a, s) =>
    match loopJ (getSepP (.val a)) p a s with
    | (.ok path, s) => (.ok path, s)
    | (.error e, s) => (.error e.exc, s)
/-- Every exception of the loop leads to the check. -/
def joinCatchAll : JoinFn := fun {σ} a p s =>
  joinJ a (p.map fun (b : JArg σ) => match b with
    | .obj o => .obj { o with fspath := o.fspath.map fun f s => match f s with | (.raised e, s) => (.raised { e with caught := true }, s) | r => r }
    | b => b) s
/-- `isinstance` is the type of the object. -/
def joinTypeOnly : JoinFn := fun {σ} a p s =>
  joinJ a (p.map fun (b : JArg σ) => match b with
    | .obj o => .obj { o with isStr := fun s => (.ok false, s), isBytes := fun s => (.ok false, s) }
    | b => b) s
/-- The mix is seen before a wrong type. -/
def joinMixFirst : JoinFn := fun a p s =>
  match joinJ a p s with
  | (.error (.typeError _), s) => (.error (.typeError "Can't mix strings and bytes in path components"), s)
  | r => r

def str (t : List Nat) : JArg (List Nat) := .val ⟨false, t⟩
/-- `__fspath__` logs its number; `isinstance` finds a `str` when `lie` is set. -/
def pl (n : Nat) (r : FsRes) (lie : Bool := false) : JArg (List Nat) :=
  .obj ⟨"PL", some fun s => (r, n :: s), fun s => (.ok lie, s), fun s => (.ok false, s), fun s => (.ok "'PL'", s)⟩

theorem not_joinTwo : ¬ PxJoinSpec @joinTwo := fun h => by
  have := join_unique h (str [97]) [str [98], str [99]] []; revert this; decide +kernel
theorem not_joinKeeps : ¬ PxJoinSpec @joinKeeps := fun h => by
  have := join_unique h (str [97]) [str [47, 98]] []; revert this; decide +kernel
theorem not_joinEmpty : ¬ PxJoinSpec @joinEmpty := fun h => by
  have := join_unique h (str []) [str [98]] []; revert this; decide +kernel
theorem not_joinReadsAll : ¬ PxJoinSpec @joinReadsAll := fun h => by
  have := join_unique h (str [97]) [.val ⟨true, [98]⟩, pl 1 (.path ⟨false, [99]⟩)] []; revert this; decide +kernel
theorem not_joinNoCheck : ¬ PxJoinSpec @joinNoCheck := fun h => by
  have := join_unique h (str [97]) [.val ⟨true, [98]⟩] []; revert this; decide +kernel
theorem not_joinCatchAll : ¬ PxJoinSpec @joinCatchAll := fun h => by
  have := join_unique h (str [97]) [pl 1 (.raised ⟨.valueError "x", false⟩)] []; revert this; decide +kernel
theorem not_joinMixFirst : ¬ PxJoinSpec @joinMixFirst := fun h => by
  have := join_unique h (str [97]) [pl 1 (.path ⟨true, [98]⟩)] []; revert this; decide +kernel
/-- `join('a', Mock(spec=str))`. -/
theorem not_joinTypeOnly : ¬ PxJoinSpec @joinTypeOnly := fun h => by
  have := join_unique h (str [97]) [pl 1 (.bad "int") true] []; revert this; decide +kernel

end WrongJoin

end PyLean.TextLibs.Path
