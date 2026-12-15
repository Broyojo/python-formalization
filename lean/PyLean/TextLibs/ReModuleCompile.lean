import PyLean.TextLibs.ReModuleBind

/-! `_compile`, `Lib/re/__init__.py:332-374`, case by case: what it returns and what its two caches hold
afterwards, with every dict operation on its key tuple (hash, then a lookup whose comparisons run the
flags object's `__eq__` and may raise). -/

namespace PyLean.TextLibs.Re.Mod

open PyLean PyLean.TextLibs.Re

/-- The lookup of `_cache` and `_cache2` (`_Py_dict_lookup` with `compare_generic`, as `dlook` models it):
the key tuple `(type(pattern), pattern, flags)` compares with a stored one item by item, the classes by
identity, the patterns by their characters, the flags by identity, then by value for two `int`s, and
otherwise by `stored == new` (`feq`, Python code); only entries with the same stored hash are compared,
in dict order. The lookup finds the first entry that compares equal, raises what the first raising
comparison raises, and otherwise finds nothing; an entry is only reached when every earlier entry of the
same hash compared unequal. -/
def LookLaw : Prop :=
  ∀ (E : Env),
    (∀ a b, flagsEq E (.int a) (.int b) = .ok (decide (a = b))) ∧
    (∀ a b : FObj, a.id = b.id → flagsEq E (.obj a) (.obj b) = .ok true) ∧
    (∀ a b : FObj, a.id ≠ b.id → flagsEq E (.obj a) (.obj b) = E.feq (.obj a) (.obj b)) ∧
    (∀ a (o : FObj), flagsEq E (.int a) (.obj o) = E.feq (.int a) (.obj o)) ∧
    (∀ (o : FObj) b, flagsEq E (.obj o) (.int b) = E.feq (.obj o) (.int b)) ∧
    (∀ sk k : KObj, keyEq E sk k =
      if sk.cls = k.cls ∧ sk.isbytes = k.isbytes ∧ sk.s = k.s then flagsEq E sk.f k.f else .ok false) ∧
    ∀ (k : KObj) (h : Int) (d : List Ent),
      (∀ i, dlook E k h d = .ok (some i) ↔
        ∃ q : Ent, d[i]? = some q ∧ q.2.1 = h ∧ keyEq E q.1 k = .ok true ∧
          ∀ j < i, ∀ r : Ent, d[j]? = some r → r.2.1 = h → keyEq E r.1 k = .ok false) ∧
      (dlook E k h d = .ok none ↔ ∀ r ∈ d, r.2.1 = h → keyEq E r.1 k = .ok false) ∧
      (∀ e, dlook E k h d = .error e ↔
        ∃ (i : Nat) (q : Ent), d[i]? = some q ∧ q.2.1 = h ∧ keyEq E q.1 k = .error e ∧
          ∀ j < i, ∀ r : Ent, d[j]? = some r → r.2.1 = h → keyEq E r.1 k = .ok false)

/-- One step of the lookup. -/
theorem dlook_cons (E : Env) (k : KObj) (h : Int) (q : Ent) (rest : List Ent) :
    dlook E k h (q :: rest) =
      if q.2.1 = h then
        match keyEq E q.1 k with
        | .error e => .error e
        | .ok true => .ok (some 0)
        | .ok false => (dlook E k h rest).map (Option.map (· + 1))
      else (dlook E k h rest).map (Option.map (· + 1)) := by
  obtain ⟨sk, eh, v⟩ := q
  simp only [dlook]
  split
  · cases keyEq E sk k with
    | error e => rfl
    | ok b => cases b <;> (try rfl) <;> (cases dlook E k h rest <;> rfl)
  · cases dlook E k h rest <;> rfl

/-- Every entry before position `i` of the key's hash compared unequal. -/
def Before (E : Env) (k : KObj) (h : Int) (d : List Ent) (i : Nat) : Prop :=
  ∀ j < i, ∀ r : Ent, d[j]? = some r → r.2.1 = h → keyEq E r.1 k = .ok false

theorem before_zero (E : Env) (k : KObj) (h : Int) (d : List Ent) : Before E k h d 0 :=
  fun j hj => absurd hj (Nat.not_lt_zero j)

theorem before_succ (E : Env) (k : KObj) (h : Int) (q : Ent) (rest : List Ent) (i : Nat) :
    Before E k h (q :: rest) (i + 1) ↔
      (q.2.1 = h → keyEq E q.1 k = .ok false) ∧ Before E k h rest i := by
  constructor
  · intro hb
    refine ⟨fun hq => hb 0 (by omega) q (by simp) hq, fun j hj r hr hrh => ?_⟩
    exact hb (j + 1) (by omega) r (by simpa using hr) hrh
  · rintro ⟨h0, hb⟩ j hj r hr hrh
    cases j with
    | zero => simp at hr; subst hr; exact h0 hrh
    | succ j => exact hb j (by omega) r (by simpa using hr) hrh

theorem dlook_spec (E : Env) (k : KObj) (h : Int) : ∀ (d : List Ent),
    (∀ i, dlook E k h d = .ok (some i) ↔
      ∃ q : Ent, d[i]? = some q ∧ q.2.1 = h ∧ keyEq E q.1 k = .ok true ∧ Before E k h d i) ∧
    (dlook E k h d = .ok none ↔ ∀ r ∈ d, r.2.1 = h → keyEq E r.1 k = .ok false) ∧
    (∀ e, dlook E k h d = .error e ↔
      ∃ (i : Nat) (q : Ent), d[i]? = some q ∧ q.2.1 = h ∧ keyEq E q.1 k = .error e ∧ Before E k h d i) := by
  intro d
  induction d with
  | nil => exact ⟨fun i => by simp [dlook], by simp [dlook], fun e => by simp [dlook]⟩
  | cons q rest ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    -- the head compares as `hd` says, when its hash matches; the tail's lookup is shifted by one
    have tail : ∀ (hd : q.2.1 = h → keyEq E q.1 k = .ok false),
        dlook E k h (q :: rest) = (dlook E k h rest).map (Option.map (· + 1)) := by
      intro hd
      rw [dlook_cons]
      by_cases hq : q.2.1 = h
      · rw [if_pos hq, hd hq]
      · rw [if_neg hq]
    have mem_iff : ∀ (P : Ent → Prop), (∀ r ∈ q :: rest, P r) ↔ P q ∧ ∀ r ∈ rest, P r := by
      intro P; simp
    by_cases hq : q.2.1 = h
    · cases hk : keyEq E q.1 k with
      | error e0 =>
        have hl : dlook E k h (q :: rest) = .error e0 := by rw [dlook_cons, if_pos hq, hk]
        rw [hl]
        refine ⟨fun i => ⟨fun hc => (by cases hc), ?_⟩, ⟨fun hc => (by cases hc), ?_⟩, fun e => ⟨?_, ?_⟩⟩
        · rintro ⟨r, hr, hrh, hrk, hb⟩
          cases i with
          | zero => simp at hr; subst hr; rw [hk] at hrk; cases hrk
          | succ i => have := ((before_succ E k h q rest i).mp hb).1 hq; rw [hk] at this; cases this
        · intro hall; have := hall q List.mem_cons_self hq; rw [hk] at this; cases this
        · intro he; cases he; exact ⟨0, q, by simp, hq, hk, before_zero E k h _⟩
        · rintro ⟨i, r, hr, hrh, hrk, hb⟩
          cases i with
          | zero => simp at hr; subst hr; rw [hk] at hrk; cases hrk; rfl
          | succ i => have := ((before_succ E k h q rest i).mp hb).1 hq; rw [hk] at this; cases this
      | ok b =>
        cases b with
        | true =>
          have hl : dlook E k h (q :: rest) = .ok (some 0) := by rw [dlook_cons, if_pos hq, hk]
          rw [hl]
          refine ⟨fun i => ⟨fun hc => ?_, ?_⟩, ⟨fun hc => (by cases hc), ?_⟩, fun e => ⟨fun hc => (by cases hc), ?_⟩⟩
          · cases hc; exact ⟨q, by simp, hq, hk, before_zero E k h _⟩
          · rintro ⟨r, hr, hrh, hrk, hb⟩
            cases i with
            | zero => rfl
            | succ i => have := ((before_succ E k h q rest i).mp hb).1 hq; rw [hk] at this; cases this
          · intro hall; have := hall q List.mem_cons_self hq; rw [hk] at this; cases this
          · rintro ⟨i, r, hr, hrh, hrk, hb⟩
            cases i with
            | zero => simp at hr; subst hr; rw [hk] at hrk; cases hrk
            | succ i => have := ((before_succ E k h q rest i).mp hb).1 hq; rw [hk] at this; cases this
        | false =>
          have hd : q.2.1 = h → keyEq E q.1 k = .ok false := fun _ => hk
          rw [tail hd]
          refine ⟨fun i => ?_, ?_, fun e => ?_⟩
          · cases i with
            | zero =>
              constructor
              · intro hc
                cases hr : dlook E k h rest with
                | error e => rw [hr] at hc; cases hc
                | ok o => rw [hr] at hc; cases o <;> cases hc
              · rintro ⟨r, hr, hrh, hrk, hb⟩
                simp at hr; subst hr; rw [hk] at hrk; cases hrk
            | succ i =>
              rw [show (∃ r : Ent, (q :: rest)[i + 1]? = some r ∧ r.2.1 = h ∧ keyEq E r.1 k = .ok true ∧
                  Before E k h (q :: rest) (i + 1)) ↔
                  (∃ r : Ent, rest[i]? = some r ∧ r.2.1 = h ∧ keyEq E r.1 k = .ok true ∧ Before E k h rest i) by
                simp only [List.getElem?_cons_succ, before_succ, eq_true hd, true_and]]
              rw [← ih1 i]
              constructor
              · intro hc
                cases hr : dlook E k h rest with
                | error e => rw [hr] at hc; cases hc
                | ok o =>
                  rw [hr] at hc
                  cases o with
                  | none => cases hc
                  | some i' =>
                    simp only [Except.map, Option.map_some, Except.ok.injEq, Option.some.injEq] at hc
                    rw [show i = i' by omega]
              · intro hr; rw [hr]; rfl
          · rw [mem_iff, ← ih2]
            simp only [eq_true hd, true_and]
            constructor
            · intro hc
              cases hr : dlook E k h rest with
              | error e => rw [hr] at hc; cases hc
              | ok o => rw [hr] at hc; cases o with
                | none => rfl
                | some _ => cases hc
            · intro hr; rw [hr]; rfl
          · constructor
            · intro hc
              cases hr : dlook E k h rest with
              | ok o => rw [hr] at hc; cases o <;> cases hc
              | error e' =>
                rw [hr] at hc
                have hee : e' = e := by simpa [Except.map] using hc
                subst hee
                obtain ⟨i, r, hr', hrh, hrk, hb⟩ := (ih3 e').mp hr
                exact ⟨i + 1, r, by simpa using hr', hrh, hrk, (before_succ E k h q rest i).mpr ⟨hd, hb⟩⟩
            · rintro ⟨i, r, hr, hrh, hrk, hb⟩
              cases i with
              | zero => simp at hr; subst hr; rw [hk] at hrk; cases hrk
              | succ i =>
                have hr' : dlook E k h rest = .error e :=
                  (ih3 e).mpr ⟨i, r, by simpa using hr, hrh, hrk, ((before_succ E k h q rest i).mp hb).2⟩
                rw [hr']; rfl
    · have hd : q.2.1 = h → keyEq E q.1 k = .ok false := fun h' => absurd h' hq
      rw [tail hd]
      refine ⟨fun i => ?_, ?_, fun e => ?_⟩
      · cases i with
        | zero =>
          constructor
          · intro hc
            cases hr : dlook E k h rest with
            | error e => rw [hr] at hc; cases hc
            | ok o => rw [hr] at hc; cases o <;> cases hc
          · rintro ⟨r, hr, hrh, hrk, hb⟩
            simp at hr; subst hr; exact absurd hrh hq
        | succ i =>
          rw [show (∃ r : Ent, (q :: rest)[i + 1]? = some r ∧ r.2.1 = h ∧ keyEq E r.1 k = .ok true ∧
              Before E k h (q :: rest) (i + 1)) ↔
              (∃ r : Ent, rest[i]? = some r ∧ r.2.1 = h ∧ keyEq E r.1 k = .ok true ∧ Before E k h rest i) by
            simp only [List.getElem?_cons_succ, before_succ, eq_true hd, true_and]]
          rw [← ih1 i]
          constructor
          · intro hc
            cases hr : dlook E k h rest with
            | error e => rw [hr] at hc; cases hc
            | ok o =>
              rw [hr] at hc
              cases o with
              | none => cases hc
              | some i' =>
                simp only [Except.map, Option.map_some, Except.ok.injEq, Option.some.injEq] at hc
                rw [show i = i' by omega]
          · intro hr; rw [hr]; rfl
      · rw [mem_iff, ← ih2]
        simp only [hq, false_implies, true_and]
        constructor
        · intro hc
          cases hr : dlook E k h rest with
          | error e => rw [hr] at hc; cases hc
          | ok o => rw [hr] at hc; cases o with
            | none => rfl
            | some _ => cases hc
        · intro hr; rw [hr]; rfl
      · constructor
        · intro hc
          cases hr : dlook E k h rest with
          | ok o => rw [hr] at hc; cases o <;> cases hc
          | error e' =>
            rw [hr] at hc
            have hee : e' = e := by simpa [Except.map] using hc
            subst hee
            obtain ⟨i, r, hr', hrh, hrk, hb⟩ := (ih3 e').mp hr
            exact ⟨i + 1, r, by simpa using hr', hrh, hrk, (before_succ E k h q rest i).mpr ⟨hd, hb⟩⟩
        · rintro ⟨i, r, hr, hrh, hrk, hb⟩
          cases i with
          | zero => simp at hr; subst hr; exact absurd hrh hq
          | succ i =>
            have hr' : dlook E k h rest = .error e :=
              (ih3 e).mpr ⟨i, r, by simpa using hr, hrh, hrk, ((before_succ E k h q rest i).mp hb).2⟩
            rw [hr']; rfl

theorem lookLaw_proven : LookLaw := by
  unfold LookLaw
  intro E
  refine ⟨fun a b => rfl, fun a b h => by simp [flagsEq, h], fun a b h => by simp [flagsEq, h],
    fun a o => rfl, fun o b => rfl, fun sk k => ?_, fun k h d => dlook_spec E k h d⟩
  unfold keyEq
  by_cases h1 : sk.cls = k.cls <;> by_cases h2 : sk.isbytes = k.isbytes <;> by_cases h3 : sk.s = k.s <;>
    simp [h1, h2, h3]

/-- The dict operations `_compile` runs on its key, `Objects/dictobject.c`: the hash of the key tuple
item by item (`hash(type(pattern))` and `hash(pattern)` of a `str` or `bytes` cannot fail; `hash(flags)`
is the `int`'s or the object's own, which may raise); `d[key]` (a failed hash that is exactly a
`TypeError` becomes `cannot use 'tuple' as a dict key (...)`, a raising comparison propagates, a miss is
`none`); `d.pop(key, None)` (an empty dict returns `None` without hashing; otherwise as `d[key]`, the
entry found being removed); and `d[key] = p` (the entry found keeps its key and stored hash and gets `p`
in its place; otherwise the key goes at the end). -/
def DictOpsLaw : Prop :=
  ∀ (E : Env),
    (∀ v, fhashV E (.int v) = .ok (E.ihash v)) ∧ (∀ o, fhashV E (.obj o) = o.hash) ∧
    (∀ m, dictErr (.typeError m) = .typeError s!"cannot use 'tuple' as a dict key ({m})") ∧
    (∀ e, (∀ m, e ≠ .typeError m) → dictErr e = e) ∧
    (∀ pattern f,
      (∀ e, phash pattern = some e → keyHash E pattern f = .error e) ∧
      (phash pattern = none → ∀ e, fhashV E f = .error e → keyHash E pattern f = .error e) ∧
      (∀ fh, fhashV E f = .ok fh →
        (∀ c s, pattern = .str c s → keyHash E pattern f = .ok (some (⟨c, false, s, f⟩, E.thash ⟨c, false, s⟩ fh))) ∧
        (∀ c s, pattern = .bytes c s → keyHash E pattern f = .ok (some (⟨c, true, s, f⟩, E.thash ⟨c, true, s⟩ fh))) ∧
        (∀ o, pattern = .pat o → keyHash E pattern f = .ok none) ∧
        (∀ c, pattern = .obj c none → keyHash E pattern f = .ok none))) ∧
    (∀ (d : List Ent),
      (∀ e, getD E (.error e) d = .error (dictErr e)) ∧ getD E (.ok none) d = .ok none ∧
      (∀ k h,
        (∀ e, dlook E k h d = .error e → getD E (.ok (some (k, h))) d = .error e) ∧
        (dlook E k h d = .ok none → getD E (.ok (some (k, h))) d = .ok none) ∧
        (∀ i q, dlook E k h d = .ok (some i) → d[i]? = some q → getD E (.ok (some (k, h))) d = .ok (some q.2.2)))) ∧
    (∀ kh, popD E kh [] = .ok (none, [])) ∧
    (∀ (d : List Ent), d ≠ [] →
      (∀ e, popD E (.error e) d = .error (dictErr e)) ∧ popD E (.ok none) d = .ok (none, d) ∧
      (∀ k h,
        (∀ e, dlook E k h d = .error e → popD E (.ok (some (k, h))) d = .error e) ∧
        (dlook E k h d = .ok none → popD E (.ok (some (k, h))) d = .ok (none, d)) ∧
        (∀ i q, dlook E k h d = .ok (some i) → d[i]? = some q →
          popD E (.ok (some (k, h))) d = .ok (some q.2.2, d.eraseIdx i)))) ∧
    (∀ (d : List Ent) (p : PObj),
      (∀ e, setD E (.error e) p d = .error (dictErr e)) ∧
      (∀ k h,
        (∀ e, dlook E k h d = .error e → setD E (.ok (some (k, h))) p d = .error e) ∧
        (dlook E k h d = .ok none → setD E (.ok (some (k, h))) p d = .ok (d ++ [(k, h, p)])) ∧
        (∀ i, dlook E k h d = .ok (some i) →
          setD E (.ok (some (k, h))) p d = .ok (d.modify i fun q => (q.1, q.2.1, p))))) ∧
    (∀ m (d : List Ent), evict m d = if d.length ≥ m then d.drop 1 else d)

theorem dictOpsLaw_proven : DictOpsLaw := by
  unfold DictOpsLaw
  intro E
  refine ⟨fun v => rfl, fun o => rfl, fun m => rfl, fun e he => ?_, fun pattern f => ?_,
    fun d => ?_, fun kh => ?_, fun d hd => ?_, fun d p => ?_, fun m d => rfl⟩
  · cases e with
    | typeError m => exact absurd rfl (he m)
    | _ => rfl
  · refine ⟨fun e he => by simp [keyHash, he], fun hp e he => by simp [keyHash, hp, he],
      fun fh hf => ⟨fun c s h => ?_, fun c s h => ?_, fun o h => ?_, fun c h => ?_⟩⟩ <;>
      subst h <;> simp [keyHash, phash, hf]
  · refine ⟨fun e => rfl, rfl, fun k h => ⟨fun e he => ?_, fun he => ?_, fun i q he hq => ?_⟩⟩
    · simp [getD, he]
    · simp [getD, he]
    · simp [getD, he, hq]
  · simp [popD]
  · have hne : d.isEmpty = false := by cases d <;> simp_all
    refine ⟨fun e => by simp [popD, hne], by simp [popD, hne],
      fun k h => ⟨fun e he => ?_, fun he => ?_, fun i q he hq => ?_⟩⟩
    · simp [popD, hne, he]
    · simp [popD, hne, he]
    · simp [popD, hne, he, hq]
  · refine ⟨fun e => rfl, fun k h => ⟨fun e he => ?_, fun he => ?_, fun i he => ?_⟩⟩
    · simp [setD, he]
    · simp [setD, he]
    · simp [setD, he]

/-- `_compile(pattern, flags)`, `Lib/re/__init__.py:332-374`, every path, for any state of the two
caches. `flags` is first replaced by its `.value` if it is a `RegexFlag` (`:334-335`). `kh` is the key
`(type(pattern), pattern, flags)` with its hash, or the exception hashing it raises (`DictOpsLaw`).

- `return _cache2[key]` (`:336-337`): a hit returns with nothing changed; an exception other than a
  `KeyError` propagates with nothing changed; a miss, or a `KeyError` (from a hash or a comparison:
  `except KeyError: pass`, `:338-339`), goes on.
- `p = _cache.pop(key, None)` (`:341-343`): its exception propagates with nothing changed; a hit (the
  entry removed) goes to the tail (`StoreLaw`).
- Otherwise, with the entry-free `_cache` as `pop` left it: a compiled pattern (`:345-349`) whose
  `flags` is false (`__bool__` may raise) is returned as it is, and one with true flags is a
  `ValueError`; another object that is not a `str` or `bytes` is a `TypeError` (`:350-351`); a string is
  compiled by `_compiler.compile` (`:352`), whose exception propagates; the new pattern object (the next
  identity) is returned uncached when `flags & DEBUG` (`:353-354`; may raise) is true, and otherwise the
  oldest entry of `_cache` goes when it holds `_MAXCACHE` or more (`:355-363`) and the tail stores it. -/
def CompileLaw : Prop :=
  (∀ v, flagsValue (.int v) = .int v ∧ flagsValue (.rflag v) = .int v ∧
    truthF (.int v) = .ok (decide (v ≠ 0)) ∧ debugF (.int v) = .ok (decide (v / 128 % 2 = 1))) ∧
  (∀ o, flagsValue (.obj o) = .obj o ∧ truthF (.obj o) = o.truth ∧ debugF (.obj o) = o.band) ∧
  ∀ (E : Env) (st : St) (pattern : MArg) (flags : FArg),
    let f := flagsValue flags
    let kh := keyHash E pattern f
    (∀ p, getD E kh st.c2 = .ok (some p) → compileM E st pattern flags = (.ok p, st)) ∧
    (∀ e, getD E kh st.c2 = .error e → E.isKE e = false → compileM E st pattern flags = (.error e, st)) ∧
    ((getD E kh st.c2 = .ok none ∨ ∃ e, getD E kh st.c2 = .error e ∧ E.isKE e = true) →
      (∀ e, popD E kh st.c1 = .error e → compileM E st pattern flags = (.error e, st)) ∧
      (∀ p c1, popD E kh st.c1 = .ok (some p, c1) →
        compileM E st pattern flags = store E kh p { st with c1 }) ∧
      (∀ c1, popD E kh st.c1 = .ok (none, c1) →
        (∀ o, pattern = .pat o →
          (∀ e, truthF f = .error e → compileM E st pattern flags = (.error e, { st with c1 })) ∧
          (truthF f = .ok true → compileM E st pattern flags =
            (.error (.valueError "cannot process flags argument with a compiled pattern"), { st with c1 })) ∧
          (truthF f = .ok false → compileM E st pattern flags = (.ok o, { st with c1 }))) ∧
        (∀ c he, pattern = .obj c he → compileM E st pattern flags =
            (.error (.typeError "first argument must be string or compiled pattern"), { st with c1 })) ∧
        (∀ c s (b : Bool), pattern = (if b then .bytes c s else .str c s) →
          (∀ e, E.cc ⟨c, b, s⟩ f = .error e → compileM E st pattern flags = (.error e, { st with c1 })) ∧
          (∀ q, E.cc ⟨c, b, s⟩ f = .ok q →
            (∀ e, debugF f = .error e →
              compileM E st pattern flags = (.error e, { st with c1, next := st.next + 1 })) ∧
            (debugF f = .ok true →
              compileM E st pattern flags = (.ok ⟨st.next, q⟩, { st with c1, next := st.next + 1 })) ∧
            (debugF f = .ok false →
              compileM E st pattern flags = store E kh ⟨st.next, q⟩
                { st with next := st.next + 1,
                          c1 := if c1.length ≥ st.max1 then c1.drop 1 else c1 })))))

/-- The tail of `_compile`, `:363-374`: `_cache[key] = p` (its exception propagates with `_cache` as it
was); then the oldest entry of `_cache2` goes when it holds `_MAXCACHE2` or more, and
`_cache2[key] = p` (its exception propagates with `_cache` stored and `_cache2` trimmed); then `p`. -/
def StoreLaw : Prop :=
  ∀ (E : Env) (kh : Py (Option (KObj × Int))) (p : PObj) (st : St),
    let ev2 := if st.c2.length ≥ st.max2 then st.c2.drop 1 else st.c2
    (∀ e, setD E kh p st.c1 = .error e → store E kh p st = (.error e, st)) ∧
    (∀ c1, setD E kh p st.c1 = .ok c1 →
      (∀ e, setD E kh p ev2 = .error e → store E kh p st = (.error e, { st with c1, c2 := ev2 })) ∧
      (∀ c2, setD E kh p ev2 = .ok c2 → store E kh p st = (.ok p, { st with c1, c2 })))

theorem storeLaw_proven : StoreLaw := by
  unfold StoreLaw
  intro E kh p st ev2
  have hev : evict st.max2 st.c2 = ev2 := rfl
  refine ⟨fun e he => by simp [store, he], fun c1 h1 => ⟨fun e he => ?_, fun c2 h2 => ?_⟩⟩
  · simp [store, h1, hev, he]
  · simp [store, h1, hev, h2]

theorem compileLaw_proven : CompileLaw := by
  unfold CompileLaw
  refine ⟨fun v => ⟨rfl, rfl, rfl, rfl⟩, fun o => ⟨rfl, rfl, rfl⟩, ?_⟩
  intro E st pattern flags f kh
  have hkh : keyHash E pattern (flagsValue flags) = kh := rfl
  have hmiss : (getD E kh st.c2 = .ok none ∨ ∃ e, getD E kh st.c2 = .error e ∧ E.isKE e = true) →
      compileM E st pattern flags = compileMiss E st pattern f kh := by
    rintro (h | ⟨e, h, hk⟩)
    · simp only [compileM, hkh, h]; rfl
    · simp only [compileM, hkh, h, hk, ite_true]; rfl
  refine ⟨fun p h => ?_, fun e h hk => ?_, fun hm => ?_⟩
  · simp only [compileM, hkh, h]
  · simp only [compileM, hkh, h, hk, Bool.false_eq_true, ite_false]
  rw [hmiss hm]
  refine ⟨fun e he => by simp [compileMiss, he], fun p c1 he => by simp [compileMiss, he],
    fun c1 he => ⟨fun o ho => ?_, fun c he' ho => ?_, fun c s b ho => ?_⟩⟩
  · subst ho
    refine ⟨fun e ht => ?_, fun ht => ?_, fun ht => ?_⟩ <;> simp [compileMiss, he, ht]
  · subst ho; simp [compileMiss, he, isstring]
  · have hstr : isstring pattern = true := by subst ho; cases b <;> rfl
    have hsrc : srcOf pattern = ⟨c, b, s⟩ := by subst ho; cases b <;> rfl
    have hnp : ∀ o, pattern ≠ .pat o := by intro o h; subst ho; cases b <;> cases h
    have hmid : ∀ (r : Py PObj × St), (∀ o, pattern ≠ .pat o) →
        compileMiss E st pattern f kh =
          (match E.cc (srcOf pattern) f with
           | .error e => (.error e, { st with c1 })
           | .ok q =>
             match debugF f with
             | .error e => (.error e, { st with c1, next := st.next + 1 })
             | .ok true => (.ok ⟨st.next, q⟩, { st with c1, next := st.next + 1 })
             | .ok false => store E kh ⟨st.next, q⟩
                 { st with next := st.next + 1, c1 := if c1.length ≥ st.max1 then c1.drop 1 else c1 }) := by
      intro _ hnp'
      cases pattern with
      | pat o => exact absurd rfl (hnp' o)
      | obj c' e' => cases hstr
      | _ =>
        simp only [compileMiss, he, hstr, Bool.not_true, Bool.false_eq_true, ite_false]
        cases E.cc _ f with
        | error e => rfl
        | ok q => cases debugF f with
          | error e => rfl
          | ok b => cases b <;> rfl
    rw [hmid (.ok default, st) hnp, hsrc]
    refine ⟨fun e hc => by rw [hc], fun q hc => ⟨fun e hd => by rw [hc, hd], fun hd => by rw [hc, hd],
      fun hd => by rw [hc, hd]⟩⟩

/-- `_compile`, `Lib/re/__init__.py:332-374`, whole: the lookups of its caches (`LookLaw`), the dict
operations on its key (`DictOpsLaw`), its tail (`StoreLaw`) and its paths (`CompileLaw`). -/
def CompileCacheLaw : Prop := LookLaw ∧ DictOpsLaw ∧ StoreLaw ∧ CompileLaw

theorem compileCacheLaw_proven : CompileCacheLaw :=
  ⟨lookLaw_proven, dictOpsLaw_proven, storeLaw_proven, compileLaw_proven⟩

end PyLean.TextLibs.Re.Mod
