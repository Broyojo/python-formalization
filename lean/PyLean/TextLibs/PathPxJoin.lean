import PyLean.TextLibs.PathPxSplit

/-!
`posixpath.join` (`Lib/posixpath.py:73-93`, 3.15.2) for every argument list. `__fspath__` of an argument is an arbitrary function of
the interpreter state, which may raise, so that how often and in which order the arguments are read is part of the result.

`joinJ` mirrors the body; `PxJoinAny` gives its result for every input; `join_unique` says that no other function satisfies it; the
end of the file refutes wrong ones. (`joinP` of `PathModel.lean` is the stateless model that the callers of `join` use.)

Scope: an instance of a subclass of `str` or `bytes` that overrides `startswith`, `endswith` or `+` is not modelled.
-/

namespace PyLean.TextLibs.Path

open PyLean

/-- A class as the messages show it: its name in the text of `os.fspath`, and `repr(s.__class__.__name__)`. -/
structure ClsName where
  name : String
  repr : String
  deriving Repr, DecidableEq, Inhabited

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

/-- An argument: a `str` or `bytes`, an object with `__fspath__`, or any other object. -/
inductive JArg (σ : Type) where
  | val (v : PV)
  | fsp (cls : ClsName) (call : σ → FsRes × σ)
  | other (cls : ClsName)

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
  | .other c => (.error (typeE s!"expected str, bytes or os.PathLike object, not {cut200 c.name}"), s)
  | .fsp c call =>
    match call s with
    | (.path v, s) => (.ok v, s)
    | (.bad t, s) => (.error (typeE s!"expected {cut200 c.name}.__fspath__() to return str or bytes, not {cut200 t}"), s)
    | (.raised e, s) => (.error e, s)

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
def checkJ (fn : String) : List (JArg σ) → Bool → Bool → Except PyExc Unit
  | [], hasstr, hasbytes => if hasstr && hasbytes then .error (.typeError "Can't mix strings and bytes in path components") else .ok ()
  | .val v :: r, hasstr, hasbytes => if v.isb then checkJ fn r hasstr true else checkJ fn r true hasbytes
  | .fsp c _ :: _, _, _ => .error (.typeError s!"{fn}() argument must be str, bytes, or os.PathLike object, not {c.repr}")
  | .other c :: _, _, _ => .error (.typeError s!"{fn}() argument must be str, bytes, or os.PathLike object, not {c.repr}")

/-- `posixpath.join(a, *p)`, `Lib/posixpath.py:73-93`. `_get_sep(a)` is of the kind of `a`. -/
def joinJ (a : JArg σ) (p : List (JArg σ)) (s : σ) : Py PV × σ :=
  match fspathJ a s with
  | (.error e, s) => (.error e.exc, s)
  | (.ok a, s) =>
    let sep := getSepP (.val a)
    match loopJ sep p a s with
    | (.ok path, s) => (.ok path, s)
    | (.error e, s) =>
      if e.caught then
        match checkJ "join" (.val a :: p) false false with
        | .error x => (.error x, s)
        | .ok () => (.error e.exc, s) -- `raise`
      else (.error e.exc, s)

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

/-- `os.fspath(b)` fails with a `TypeError`, an `AttributeError` or a `BytesWarning`, or gives the other kind than `k`. -/
def BadPart (k : Bool) (b : JArg σ) (s s' : σ) : Prop :=
  (∃ e, fspathJ b s = (.error e, s') ∧ e.caught = true) ∨ ∃ v, fspathJ b s = (.ok v, s') ∧ v.isb ≠ k

/-- The class of an argument that is neither a `str` nor a `bytes`. -/
def JArg.cls? : JArg σ → Option ClsName
  | .val _ => none
  | .fsp c _ => some c
  | .other c => some c

abbrev JoinFn := ∀ {σ : Type}, JArg σ → List (JArg σ) → σ → Py PV × σ

/-- The arguments are read by `os.fspath` in order, each once, up to the first that is not good, and none after it.
* An error of `os.fspath(a)` is the result.
* When all are of one kind, the result is `joined`, of that kind.
* An exception of a later argument that is no `TypeError`, `AttributeError` or `BytesWarning` is the result.
* When a later one fails with one of these, or is of the other kind than `a`, the result is a `TypeError` about the arguments as they
  were given: it names the class of the first of `p` that is no `str` or `bytes`, an `os.PathLike` too and even one that was never
  read, and only when there is none says that the kinds are mixed. -/
def PxJoinSpec (F : JoinFn) : Prop :=
  ∀ (σ : Type) (a : JArg σ) (p : List (JArg σ)) (s s1 : σ),
    (∀ e, fspathJ a s = (.error e, s1) → F a p s = (.error e.exc, s1)) ∧
    (∀ v, fspathJ a s = (.ok v, s1) →
      (∀ ts s2, Reads v.isb p s1 ts s2 → F a p s = (.ok ⟨v.isb, joined v.s ts⟩, s2)) ∧
      (∀ (pre : List (JArg σ)) (b : JArg σ) (post : List (JArg σ)) (ts : List (List Nat)) (s2 s3 : σ), p = pre ++ b :: post → Reads v.isb pre s1 ts s2 →
        (∀ e, fspathJ b s2 = (.error e, s3) → e.caught = false → F a p s = (.error e.exc, s3)) ∧
        (BadPart v.isb b s2 s3 →
          (∀ (q : List (JArg σ)) (x : JArg σ) (r : List (JArg σ)) (c : ClsName), p = q ++ x :: r → (∀ y ∈ q, y.cls? = none) → x.cls? = some c →
            F a p s = (.error (.typeError ("join() argument must be str, bytes, or os.PathLike object, not " ++ c.repr)), s3)) ∧
          ((∀ y ∈ p, y.cls? = none) → F a p s = (.error (.typeError "Can't mix strings and bytes in path components"), s3)))))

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

theorem stepJ_mixed (k : Bool) (p : List Nat) (b : PV) (h : b.isb ≠ k) : ∃ e, stepJ ⟨k, [47]⟩ ⟨k, p⟩ b = .error e ∧ e.caught = true := by
  refine ⟨_, by simp only [stepJ, affixJ, if_neg h, bind, Except.bind]; rfl, rfl⟩

theorem loopJ_reads {k : Bool} {pre : List (JArg σ)} {s s2 : σ} {ts : List (List Nat)} (h : Reads k pre s ts s2) :
    ∀ (rest : List (JArg σ)) (a : List Nat),
      loopJ ⟨k, [47]⟩ (pre ++ rest) ⟨k, a⟩ s = loopJ ⟨k, [47]⟩ rest ⟨k, joined a ts⟩ s2 := by
  induction h with
  | nil => intro rest a; rfl
  | cons h1 _ ih =>
    intro rest a
    simp only [List.cons_append, loopJ, h1, stepJ_same]
    exact ih rest _

theorem checkJ_first (fn : String) (c : ClsName) (x : JArg σ) (r : List (JArg σ)) (hx : x.cls? = some c) :
    ∀ (q : List (JArg σ)) (i j : Bool), (∀ y ∈ q, y.cls? = none) →
      checkJ fn (q ++ x :: r) i j = .error (.typeError s!"{fn}() argument must be str, bytes, or os.PathLike object, not {c.repr}")
  | [], i, j, _ => by
    cases x with
    | val v => simp [JArg.cls?] at hx
    | fsp c' f => simp only [JArg.cls?, Option.some.injEq] at hx; subst hx; rfl
    | other c' => simp only [JArg.cls?, Option.some.injEq] at hx; subst hx; rfl
  | y :: q, i, j, h => by
    have ih := fun i j => checkJ_first fn c x r hx q i j (fun z hz => h z (List.mem_cons_of_mem _ hz))
    cases y with
    | val v => cases hv : v.isb <;> simp [checkJ, hv, ih]
    | fsp c' f => simpa [JArg.cls?] using h _ (List.mem_cons_self ..)
    | other c' => simpa [JArg.cls?] using h _ (List.mem_cons_self ..)

theorem checkJ_mixed (fn : String) : ∀ (p : List (JArg σ)) (i j : Bool), (∀ y ∈ p, y.cls? = none) →
    (i = true ∨ ∃ v, .val v ∈ p ∧ v.isb = false) → (j = true ∨ ∃ v, .val v ∈ p ∧ v.isb = true) →
    checkJ fn p i j = .error (.typeError "Can't mix strings and bytes in path components")
  | [], i, j, _, hi, hj => by
    have hi : i = true := by simpa using hi
    have hj : j = true := by simpa using hj
    simp [checkJ, hi, hj]
  | y :: p, i, j, h, hi, hj => by
    have ih := fun i j => checkJ_mixed fn p i j (fun z hz => h z (List.mem_cons_of_mem _ hz))
    cases y with
    | fsp c' f => simpa [JArg.cls?] using h _ (List.mem_cons_self ..)
    | other c' => simpa [JArg.cls?] using h _ (List.mem_cons_self ..)
    | val v =>
      cases hv : v.isb with
      | true =>
        simp only [checkJ, hv, ite_true]
        refine ih _ _ ?_ (.inl rfl)
        rcases hi with hi | ⟨u, hu, hu2⟩
        · exact .inl hi
        · rcases List.mem_cons.1 hu with e | hu
          · cases e; rw [hv] at hu2; cases hu2
          · exact .inr ⟨u, hu, hu2⟩
      | false =>
        simp only [checkJ, hv, Bool.false_eq_true, ite_false]
        refine ih _ _ (.inl rfl) ?_
        rcases hj with hj | ⟨u, hu, hu2⟩
        · exact .inl hj
        · rcases List.mem_cons.1 hu with e | hu
          · cases e; rw [hv] at hu2; cases hu2
          · exact .inr ⟨u, hu, hu2⟩

theorem getSep_pv (v : PV) : getSepP (.val v) = ⟨v.isb, [47]⟩ := by
  obtain ⟨b, t⟩ := v; cases b <;> simp [getSepP]

theorem joinJ_ok {a : JArg σ} {p : List (JArg σ)} {s s1 : σ} {v : PV} (h : fspathJ a s = (.ok v, s1)) :
    joinJ a p s = match loopJ ⟨v.isb, [47]⟩ p v s1 with
      | (.ok path, s) => (.ok path, s)
      | (.error e, s) =>
        if e.caught then
          match checkJ "join" (.val v :: p) false false with
          | .error x => (.error x, s)
          | .ok () => (.error e.exc, s)
        else (.error e.exc, s) := by
  simp only [joinJ, h, getSep_pv]

theorem loopJ_bad {k : Bool} {b : JArg σ} {post : List (JArg σ)} {s s' : σ} {t : List Nat} (h : BadPart k b s s') :
    ∃ e, loopJ ⟨k, [47]⟩ (b :: post) ⟨k, t⟩ s = (.error e, s') ∧ e.caught = true := by
  rcases h with ⟨e, h, hc⟩ | ⟨u, h, hu⟩
  · exact ⟨e, by simp only [loopJ, h], hc⟩
  · obtain ⟨e, h2, hc⟩ := stepJ_mixed k t u hu
    exact ⟨e, by simp only [loopJ, h, h2], hc⟩

theorem pxJoinSpec_joinJ : PxJoinSpec @joinJ := by
  intro σ a p s s1
  refine ⟨fun e h => by simp only [joinJ, h], fun v h => ⟨fun ts s2 hr => ?_, fun pre b post ts s2 s3 hp hr => ?_⟩⟩
  · have := loopJ_reads hr [] v.s
    rw [List.append_nil] at this
    rw [joinJ_ok h, this]
    rfl
  · have hl := loopJ_reads hr (b :: post) v.s
    rw [← hp] at hl
    refine ⟨fun e h1 hc => ?_, fun hb => ?_⟩
    · have h2 : loopJ ⟨v.isb, [47]⟩ (b :: post) ⟨v.isb, joined v.s ts⟩ s2 = (.error e, s3) := by simp only [loopJ, h1]
      rw [joinJ_ok h, hl.trans h2]
      simp only [hc, Bool.false_eq_true, ite_false]
    · obtain ⟨e, h2, hc⟩ := loopJ_bad (post := post) (t := joined v.s ts) hb
      have key : ∀ x, checkJ "join" (.val v :: p) false false = .error x → joinJ a p s = (.error x, s3) := by
        intro x hx
        rw [joinJ_ok h, hl.trans h2]
        simp only [hc, ite_true, hx]
      refine ⟨fun q x r c e1 hq hx => ?_, fun hall => ?_⟩
      · refine key _ ?_
        have := checkJ_first "join" c x r hx (.val v :: q) false false (by
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · rfl
          · exact hq y hy)
        rw [List.cons_append, ← e1] at this
        rw [this]
        rfl
      · refine key _ ?_
        have hbm : b ∈ p := by rw [hp]; simp
        obtain ⟨u, rfl⟩ : ∃ u, b = .val u := by
          have := hall b hbm
          cases b with
          | val u => exact ⟨u, rfl⟩
          | fsp c f => simp [JArg.cls?] at this
          | other c => simp [JArg.cls?] at this
        have hu : u.isb ≠ v.isb := by
          rcases hb with ⟨e, h3, _⟩ | ⟨u', h3, h4⟩
          · simp [fspathJ] at h3
          · simp only [fspathJ, Prod.mk.injEq, Except.ok.injEq] at h3
            rw [h3.1]; exact h4
        refine checkJ_mixed "join" (.val v :: p) false false ?_ (.inr ?_) (.inr ?_)
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · rfl
          · exact hall y hy
        · cases hv : v.isb with
          | false => exact ⟨v, List.mem_cons_self .., hv⟩
          | true => exact ⟨u, List.mem_cons_of_mem _ hbm, by rw [hv] at hu; simpa using hu⟩
        · cases hv : v.isb with
          | true => exact ⟨v, List.mem_cons_self .., hv⟩
          | false => exact ⟨u, List.mem_cons_of_mem _ hbm, by rw [hv] at hu; simpa using hu⟩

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
      ((∃ e, fspathJ b s2 = (.error e, s3) ∧ e.caught = false) ∨ BadPart k b s2 s3)
  | [], s => .inl ⟨_, _, .nil⟩
  | b :: p, s => by
    rcases h : fspathJ b s with ⟨e | v, s1⟩
    · refine .inr ⟨[], b, p, [], s, s1, rfl, .nil, ?_⟩
      cases hc : e.caught with
      | false => exact .inl ⟨e, h, hc⟩
      | true => exact .inr (.inl ⟨e, h, hc⟩)
    · by_cases hk : v.isb = k
      · have h : fspathJ b s = (.ok ⟨k, v.s⟩, s1) := by rw [h, ← hk]
        rcases reads_cases k p s1 with ⟨ts, s2, hr⟩ | ⟨pre, b', post, ts, s2, s3, e, hr, hx⟩
        · exact .inl ⟨_, _, .cons h hr⟩
        · exact .inr ⟨b :: pre, b', post, _, s2, s3, by rw [e]; rfl, .cons h hr, hx⟩
      · exact .inr ⟨[], b, p, [], s, s1, rfl, .nil, .inr (.inr ⟨v, h, hk⟩)⟩

/-- There is a first argument that is no `str` or `bytes`, or none. -/
theorem cls_cases : ∀ (p : List (JArg σ)),
    (∀ y ∈ p, y.cls? = none) ∨ ∃ q x r c, p = q ++ x :: r ∧ (∀ y ∈ q, y.cls? = none) ∧ x.cls? = some c
  | [] => .inl (by simp)
  | y :: p => by
    cases hy : y.cls? with
    | some c => exact .inr ⟨[], y, p, c, rfl, by simp, hy⟩
    | none =>
      rcases cls_cases p with h | ⟨q, x, r, c, e, hq, hx⟩
      · left
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hy
        · exact h z hz
      · refine .inr ⟨y :: q, x, r, c, by rw [e]; rfl, ?_, hx⟩
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hy
        · exact hq z hz

theorem join_unique {F : JoinFn} (hF : PxJoinSpec F) (a : JArg σ) (p : List (JArg σ)) (s : σ) : F a p s = joinJ a p s := by
  rcases h : fspathJ a s with ⟨e | v, s1⟩
  · exact ((hF σ a p s s1).1 e h).trans ((pxJoinSpec_joinJ σ a p s s1).1 e h).symm
  · have f := (hF σ a p s s1).2 v h
    have g := (pxJoinSpec_joinJ σ a p s s1).2 v h
    rcases reads_cases v.isb p s1 with ⟨ts, s2, hr⟩ | ⟨pre, b, post, ts, s2, s3, hp, hr, ⟨e, h1, hc⟩ | hb⟩
    · exact (f.1 ts s2 hr).trans (g.1 ts s2 hr).symm
    · exact ((f.2 pre b post ts s2 s3 hp hr).1 e h1 hc).trans ((g.2 pre b post ts s2 s3 hp hr).1 e h1 hc).symm
    · have f := (f.2 pre b post ts s2 s3 hp hr).2 hb
      have g := (g.2 pre b post ts s2 s3 hp hr).2 hb
      rcases cls_cases p with hall | ⟨q, x, r, c, e, hq, hx⟩
      · exact (f.2 hall).trans (g.2 hall).symm
      · exact (f.1 q x r c e hq hx).trans (g.1 q x r c e hq hx).symm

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
    | .fsp c f => .fsp c fun s => match f s with | (.raised e, s) => (.raised { e with caught := true }, s) | r => r
    | b => b) s
/-- The mix is seen before a wrong type. -/
def joinMixFirst : JoinFn := fun a p s =>
  match joinJ a p s with
  | (.error (.typeError _), s) => (.error (.typeError "Can't mix strings and bytes in path components"), s)
  | r => r

def str (t : List Nat) : JArg (List Nat) := .val ⟨false, t⟩
def PL : ClsName := ⟨"PL", "'PL'"⟩
/-- `__fspath__` logs its number. -/
def pl (n : Nat) (r : FsRes) : JArg (List Nat) := .fsp PL fun s => (r, n :: s)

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

end WrongJoin

end PyLean.TextLibs.Path
