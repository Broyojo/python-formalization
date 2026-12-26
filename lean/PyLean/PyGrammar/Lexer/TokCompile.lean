import PyLean.CoreLibs.Functools.CLru
import PyLean.CoreLibs.Functools.LruProps

/-!
`_compile(expr)` of Lib/tokenize.py:101-103: `re.compile(expr, re.UNICODE)` under `functools.lru_cache`, which is the C wrapper of
CoreLibs/Functools/CLru.lean (`lruCallC`) with `maxsize=128` and `typed=False`.

`rc e flags` is what `re.compile(e, flags)` gives or raises. `H e` is the exception of `hash(e)`. Two arguments are the same key when
they are equal; for the `str` and `bytes` that `re.compile` accepts, equality runs no Python code.

Limit: `re.compile` does not call `_compile` again, which holds of Lib/re; `rc` does not depend on the time of the call.
-/

namespace PyLean.PyGrammar.TokCompile

open PyLean PyLean.CoreLibs.Functools PyLean.CoreLibs.Functools.CRow

variable {α V : Type}

/-- `re.UNICODE`. -/
def UNICODE : Int := 32

/-- The argument `expr` of a call, from its key: `_compile(e)` or `_compile(expr=e)`. -/
def bind : CacheKey α → Option α
  | .scalar a => some a
  | .tuple [.val a] => some a
  | .tuple [.mark, .name n, .val a] => if n = "expr" then some a else none
  | _ => none

/-- The body, :102-103. -/
def body (rc : α → Int → Py V) (key : CacheKey α) : Prog (CacheKey α) V :=
  match bind key with
  | none => .raise (.typeError "~_compile() takes 1 positional argument")
  | some e => match rc e UNICODE with
    | .ok v => .ret v
    | .error x => .raise x

/-- The arguments in a key, in order. -/
def keyVals : CacheKey α → List α
  | .scalar a => [a]
  | .tuple l => l.filterMap fun | .val a => some a | _ => none

/-- `hash(key)` is that of its items in order; the first that cannot be hashed raises. -/
def faults (H : α → Option PyExc) : Faults (CacheKey α) :=
  { noFaults (CacheKey α) with get := fun key _ => (keyVals key).findSome? H }

/-- The decorated `_compile`, called with `args` and `kwds`; `fn` is the undecorated function object, which a call does not look at,
and `none` is `None`. -/
def compile [DecidableEq α] (KO : MkKeyOps α) (rc : α → Int → Py V) (H : α → Option PyExc) (fn : α) (none : V) (args : List α)
    (kwds : List (String × α)) (s : CLru (CacheKey α) V) : Py V × CLru (CacheKey α) V :=
  lruCallC KO (fun key _ => body rc key) (faults H) none 3 ⟨.bounded 128, false, 128, fn, fn⟩ args kwds s

/-- What holds of the cache before and after every call: no key twice, the dict and the list have the same keys, there are at most
128, and each is the key of a call that has the argument `expr`. -/
def Inv (s : CLru (CacheKey α) V) : Prop :=
  ((s.links.map Prod.fst).Nodup ∧ s.cache.Perm (s.links.map Prod.fst) ∧ s.links.length ≤ 128) ∧
    ∀ k ∈ s.links.map Prod.fst, (bind k).isSome = true

abbrev CompileFn := {α V : Type} → [DecidableEq α] → MkKeyOps α → (α → Int → Py V) → (α → Option PyExc) → α → V → List α →
  List (String × α) → CLru (CacheKey α) V → Py V × CLru (CacheKey α) V

/-- `f` is `_compile`, for a cache `s` from oldest to newest use. `kw` says whether the argument is given by name, which is
another key. An unhashable argument raises before anything is counted. A cached one gives the stored object, without a call of
`re.compile`, and is the newest again. Otherwise there is one call, `re.compile(e, re.UNICODE)`: its exception is not stored, and its
result is, in place of the oldest entry when there are 128. -/
def CompileIs (f : CompileFn) : Prop :=
  ∀ (α V : Type) [DecidableEq α] (KO : MkKeyOps α) (rc : α → Int → Py V) (H : α → Option PyExc) (fn : α) (none : V) (e : α) (kw : Bool)
    (s : CLru (CacheKey α) V), Inv s →
    let key := if kw then .tuple [.mark, .name "expr", .val e] else if KO.fast e then .scalar e else .tuple [.val e]
    let r := if kw then f KO rc H fn none [] [("expr", e)] s else f KO rc H fn none [e] [] s
    Inv r.2 ∧
    (∀ x, H e = some x → r = (.error x, s)) ∧
    (H e = .none →
      (∀ v, s.links.lookup key = some v →
        r.1 = .ok v ∧ r.2.links = s.links.filter (·.1 ≠ key) ++ [(key, v)] ∧ r.2.hits = s.hits + 1 ∧ r.2.misses = s.misses) ∧
      (s.links.lookup key = .none →
        r.2.hits = s.hits ∧ r.2.misses = s.misses + 1 ∧
        (∀ x, rc e 32 = .error x → r.1 = .error x ∧ r.2.links = s.links) ∧
        ∀ v, rc e 32 = .ok v → r.1 = .ok v ∧
          r.2.links = (if s.links.length = 128 then s.links.drop 1 else s.links) ++ [(key, v)]))

section
variable {K : Type} [DecidableEq K]

theorem dropLast_filter (k : K) : ∀ l : List (K × V), (l.map Prod.fst).Nodup →
    dropLastP (fun p => decide (p.1 = k)) l = l.filter (·.1 ≠ k)
  | [], _ => rfl
  | x :: xs, hn => by
    have hn' := List.nodup_cons.mp hn
    have ih := dropLast_filter k xs hn'.2
    rw [dropLastP]
    by_cases h1 : (xs.any fun p => decide (p.1 = k)) = true
    · have hx : x.1 ≠ k := by
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h1
        rintro rfl
        exact hn'.1 (List.mem_map.mpr ⟨q, hq, by simpa using e⟩)
      rw [ite_eq_left h1, ih, List.filter_cons, ite_eq_left (by simpa using hx)]
    · have hf : xs.filter (·.1 ≠ k) = xs := by
        rw [List.filter_eq_self]
        intro q hq
        have : ¬ q.1 = k := fun e => h1 (List.any_eq_true.mpr ⟨q, hq, by simpa using e⟩)
        simpa using this
      rw [ite_eq_right h1, List.filter_cons, hf]
      by_cases h2 : x.1 = k <;> simp [h2]

theorem lookup_none (k : K) (l : List (K × V)) : l.lookup k = none ↔ k ∉ l.map Prod.fst := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.lookup_cons]
    by_cases h : k = p.1
    · simp [h]
    · simp only [beq_eq_false_iff_ne.2 h, List.map_cons, List.mem_cons, not_or]
      simp [h, ih]

theorem hit_inv (s : CLru (CacheKey α) V) [DecidableEq α] (h : Inv s) (key : CacheKey α) (v : V) (hl : s.links.lookup key = some v) :
    ((s.links.filter (·.1 ≠ key) ++ [(key, v)]).map Prod.fst).Nodup ∧
    s.cache.Perm ((s.links.filter (·.1 ≠ key) ++ [(key, v)]).map Prod.fst) ∧ (s.links.filter (·.1 ≠ key) ++ [(key, v)]).length ≤ 128 := by
  obtain ⟨⟨h1, h2, h3⟩, _⟩ := h
  have hm : key ∈ s.links.map Prod.fst := by
    refine Decidable.byContradiction fun hn => ?_
    rw [(lookup_none _ _).2 hn] at hl; simp at hl
  have hf : (s.links.filter (·.1 ≠ key)).map Prod.fst = (s.links.map Prod.fst).erase key := by
    rw [h1.erase_eq_filter, List.filter_map]
    congr 1
  have hp : (s.links.map Prod.fst).Perm ((s.links.filter (·.1 ≠ key) ++ [(key, v)]).map Prod.fst) := by
    rw [List.map_append, hf]
    exact (List.perm_cons_erase hm).trans (List.perm_append_singleton _ _).symm
  refine ⟨hp.nodup_iff.1 h1, h2.trans hp, ?_⟩
  have := hp.length_eq
  simp only [List.length_map] at this
  omega

end

theorem compile_is : CompileIs @compile := by
  intro α V _ KO rc H fn none e kw s hi key r
  have hbind : bind key = some e := by
    cases kw
    · by_cases hf : KO.fast e = true <;> simp [key, hf, bind]
    · simp [key, bind]
  have hr : r = callC ⟨128, fun key _ => body rc key, faults H, none⟩ 3 key s := by
    cases kw
    · by_cases hf : KO.fast e = true <;> simp [r, key, hf, compile, lruCallC, makeKeyC]
    · simp [r, key, compile, lruCallC, makeKeyC]
  have hget : (faults H).get key s.cache = H e := by
    have : keyVals key = [e] := by
      cases kw
      · by_cases hf : KO.fast e = true <;> simp [key, hf, keyVals]
      · simp [key, keyVals]
    cases h : H e <;> simp [faults, this, h]
  have hrec : ∀ c, (faults H).recheck key c = .none := fun _ => rfl
  have hins : ∀ c, (faults H).insert key c = .none := fun _ => rfl
  have hev : ∀ k c, (faults H).evict k c = .none := fun _ _ => rfl
  clear_value key r
  subst hr
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := id hi
  have hks : (bind key).isSome = true := by rw [hbind]; rfl
  have hlen : s.cache.length = s.links.length := by rw [h2.length_eq, List.length_map]
  cases hH : H e with
  | some x =>
    have : callC ⟨128, fun key _ => body rc key, faults H, none⟩ 3 key s = (.error x, s) := by simp only [callC, hget, hH]
    rw [this]
    exact ⟨hi, fun y hy => by simp only [Option.some.injEq] at hy; rw [hy], nofun⟩
  | none =>
    cases hl : s.links.lookup key with
    | some v =>
      have : callC ⟨128, fun key _ => body rc key, faults H, none⟩ 3 key s =
          (.ok v, { s with links := s.links.filter (·.1 ≠ key) ++ [(key, v)], hits := s.hits + 1 }) := by
        simp only [callC, hget, hH, hl]
        rw [dropLast_filter key s.links h1]
      rw [this]
      refine ⟨⟨hit_inv s hi key v hl, fun k hk => ?_⟩, nofun, fun _ => ⟨fun w hw => ?_, nofun⟩⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hk
        rcases hk with hk | rfl
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
          exact h4 _ (List.mem_map_of_mem (List.mem_filter.1 hp).1)
        · exact hks
      simp only [Option.some.injEq] at hw; subst hw; exact ⟨rfl, rfl, rfl, rfl⟩
    | none =>
      have hk : key ∉ s.links.map Prod.fst := (lookup_none _ _).1 hl
      cases hc : rc e 32 with
      | error x =>
        have : callC ⟨128, fun key _ => body rc key, faults H, none⟩ 3 key s = (.error x, { s with misses := s.misses + 1 }) := by
          simp only [callC, hget, hH, hl, body, hbind, UNICODE, hc, runC]
        rw [this]
        exact ⟨hi, nofun, fun _ => ⟨nofun, fun _ => ⟨rfl, rfl, fun y hy => by
          simp only [Except.error.injEq] at hy; subst hy; exact ⟨rfl, rfl⟩, nofun⟩⟩⟩
      | ok v =>
        by_cases hfull : s.links.length = 128
        · obtain ⟨old, rest, hs⟩ : ∃ old rest, s.links = old :: rest := by
            cases hs : s.links with
            | nil => rw [hs] at hfull; simp at hfull
            | cons a b => exact ⟨a, b, rfl⟩
          have hold : old.1 ∈ s.cache := h2.mem_iff.2 (by rw [hs]; simp)
          have hcond : ¬ (s.cache.length < 128 ∨ (old :: rest).isEmpty = true) := by rw [hlen, hfull]; simp
          have hl' : (old :: rest).lookup key = .none := hs ▸ hl
          have : callC ⟨128, fun key _ => body rc key, faults H, none⟩ 3 key s =
              (.ok v, { s with links := rest ++ [(key, v)], cache := s.cache.erase old.1 ++ [key], misses := s.misses + 1 }) := by
            simp only [callC, hget, hH, hs, hl', body, hbind, UNICODE, hc, runC, hrec, hins, hev, ite_eq_right hcond,
              ite_eq_right (not_not_intro hold)]
          rw [this]
          rw [hs] at h1 h2 h3 h4 hk
          have hrest := List.nodup_cons.1 h1
          refine ⟨⟨⟨nodup_snoc rest key v hrest.2 fun hm => hk (List.mem_cons_of_mem _ hm), ?_, ?_⟩, fun k hm => ?_⟩, nofun, fun _ => ⟨nofun, fun _ =>
            ⟨rfl, rfl, nofun, fun w hw => ?_⟩⟩⟩
          · show (s.cache.erase old.1 ++ [key]).Perm ((rest ++ [(key, v)]).map Prod.fst)
            rw [List.map_append]
            refine List.Perm.append_right _ ?_
            have := h2.erase old.1
            rwa [List.map_cons, List.erase_cons_head] at this
          · show (rest ++ [(key, v)]).length ≤ 128
            simpa using h3
          · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | rfl
            · exact h4 _ (List.mem_cons_of_mem _ hm)
            · exact hks
          · simp only [Except.ok.injEq] at hw; subst hw
            rw [ite_eq_left hfull, hs]; exact ⟨rfl, rfl⟩
        · have hcond : s.cache.length < 128 ∨ s.links.isEmpty = true := .inl (by omega)
          have : callC ⟨128, fun key _ => body rc key, faults H, none⟩ 3 key s =
              (.ok v, { s with links := s.links ++ [(key, v)], cache := s.cache ++ [key], misses := s.misses + 1 }) := by
            simp only [callC, hget, hH, hl, body, hbind, UNICODE, hc, runC, hrec, hins, ite_eq_left hcond]
          rw [this]
          refine ⟨⟨⟨nodup_snoc s.links key v h1 hk, ?_, ?_⟩, fun k hm => ?_⟩, nofun, fun _ => ⟨nofun, fun _ => ⟨rfl, rfl, nofun, fun w hw => ?_⟩⟩⟩
          · show (s.cache ++ [key]).Perm ((s.links ++ [(key, v)]).map Prod.fst)
            rw [List.map_append]
            exact h2.append_right _
          · show (s.links ++ [(key, v)]).length ≤ 128
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
          · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | rfl
            · exact h4 _ hm
            · exact hks
          · simp only [Except.ok.injEq] at hw; subst hw
            rw [ite_eq_right hfull]; exact ⟨rfl, rfl⟩

/-! ### Other calls, and wrong functions -/

/-- Every other call, one without `expr`, with more than one argument or with another name: the first argument that cannot be hashed
raises, and nothing is counted; else a miss is counted and the call of the body is a `TypeError`. -/
def BadCallLaw : Prop :=
  ∀ (α V : Type) [DecidableEq α] (KO : MkKeyOps α) (rc : α → Int → Py V) (H : α → Option PyExc) (fn : α) (none : V) (args : List α)
    (kwds : List (String × α)) (s : CLru (CacheKey α) V), Inv s →
    (∀ e, ¬ (args = [e] ∧ kwds = []) ∧ ¬ (args = [] ∧ kwds = [("expr", e)])) →
    let r := compile KO rc H fn none args kwds s
    (∀ x, (args ++ kwds.map (·.2)).findSome? H = some x → r = (.error x, s)) ∧
    ((args ++ kwds.map (·.2)).findSome? H = .none →
      r = (.error (.typeError "~_compile() takes 1 positional argument"), { s with misses := s.misses + 1 }))

theorem keyVals_make (KO : MkKeyOps α) (args : List α) (kwds : List (String × α)) :
    keyVals (makeKeyC KO args kwds false) = args ++ kwds.map (·.2) := by
  have h1 : ∀ l : List α, (l.map KeyItem.val).filterMap (fun | .val a => some a | _ => none) = l := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.filterMap_cons]; simp only [ih]
  have h2 : ∀ l : List (String × α),
      (l.flatMap fun p => [KeyItem.name p.1, KeyItem.val p.2]).filterMap (fun | .val a => some a | _ => none) = l.map (·.2) := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.filterMap_append, ih]; rfl
  cases kwds with
  | nil =>
    match args with
    | [] => rfl
    | [a] => by_cases hf : KO.fast a = true <;> simp [makeKeyC, hf, keyVals]
    | a :: b :: l => simpa [makeKeyC, keyVals] using h1 (a :: b :: l)
  | cons p l =>
    simp only [makeKeyC, List.isEmpty_cons, Bool.not_false, Bool.and_false, Bool.false_eq_true, ite_false, List.append_nil, keyVals,
      List.filterMap_append, h1]
    rw [List.filterMap_cons]
    simp only [h2]

theorem bind_bad (KO : MkKeyOps α) (args : List α) (kwds : List (String × α))
    (h : ∀ e, ¬ (args = [e] ∧ kwds = []) ∧ ¬ (args = [] ∧ kwds = [("expr", e)])) : bind (makeKeyC KO args kwds false) = none := by
  match args, kwds with
  | [], [] => rfl
  | [a], [] => exact absurd ⟨rfl, rfl⟩ (h a).1
  | _ :: _ :: _, [] => rfl
  | [], [(n, a)] =>
    have : n ≠ "expr" := by rintro rfl; exact (h a).2 ⟨rfl, rfl⟩
    simp [makeKeyC, bind, this]
  | [], _ :: _ :: _ => rfl
  | [_], _ :: _ => rfl
  | _ :: _ :: _, _ :: _ => rfl

theorem badCallLaw_proven : BadCallLaw := by
  intro α V _ KO rc H fn none args kwds s hi h r
  have hb := bind_bad KO args kwds h
  have hr : r = callC ⟨128, fun key _ => body rc key, faults H, none⟩ 3 (makeKeyC KO args kwds false) s := rfl
  have hget : (faults H).get (makeKeyC KO args kwds false) s.cache = (args ++ kwds.map (·.2)).findSome? H := by
    show (keyVals _).findSome? H = _
    rw [keyVals_make]
  have hl : s.links.lookup (makeKeyC KO args kwds false) = .none := by
    rw [lookup_none]
    intro hm
    have := hi.2 _ hm
    rw [hb] at this; cases this
  rw [hr]
  exact ⟨fun x hx => by simp only [callC, hget, hx], fun hx => by simp only [callC, hget, hx, hl, body, hb, runC]⟩

/-- `_compile` with other flags, another size and another `typed`. -/
def compileWith (flags : Int) (mode : LruMode) (typed : Bool) : CompileFn := fun KO rc H fn none args kwds s =>
  lruCallC KO (fun key _ => body (fun e _ => rc e flags) key) (faults H) none 3 ⟨mode, typed, 128, fn, fn⟩ args kwds s

/-- `re.compile(expr)`. -/
def noFlag : CompileFn := compileWith 0 (.bounded 128) false
def noCache : CompileFn := compileWith 32 .uncached false
def one : CompileFn := compileWith 32 (.bounded 1) false
def forever : CompileFn := compileWith 32 .infinite false

def KO : MkKeyOps Nat := ⟨fun _ => true, fun _ => 0⟩
/-- `re.compile` gives its flags. -/
def flagsOf : Nat → Int → Py Int := fun _ f => .ok f
/-- A full cache. -/
def fullC (n : Nat) : CLru (CacheKey Nat) Int :=
  ⟨(List.range n).map fun i => (.scalar i, 32), (List.range n).map .scalar, 0, n⟩

theorem fullC_inv (n : Nat) (h : n ≤ 128) : Inv (fullC n) := by
  have e : (fullC n).links.map Prod.fst = (List.range n).map .scalar := by simp [fullC, List.map_map, Function.comp_def]
  refine ⟨⟨?_, by rw [e]; exact .refl _, by simpa [fullC] using h⟩, ?_⟩
  · rw [e]
    exact List.Pairwise.map _ (fun a b h e => h (CacheKey.scalar.inj e)) List.nodup_range
  · rw [e]; intro k hk
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hk
    rfl

theorem noFlag_wrong : ¬ CompileIs @noFlag := fun h => by
  have := ((((h Nat Int KO flagsOf (fun _ => none) 0 0 7 false emptyC ⟨⟨.nil, .nil, by decide⟩, by simp [emptyC]⟩).2.2 rfl).2 rfl).2.2.2 32 rfl).1
  exact absurd this (by decide +kernel)
theorem noCache_wrong : ¬ CompileIs @noCache := fun h => by
  have := (((h Nat Int KO flagsOf (fun _ => none) 0 0 0 false (fullC 1) (fullC_inv 1 (by decide))).2.2 rfl).1 32 rfl).2.2.1
  exact absurd this (by decide +kernel)
theorem one_wrong : ¬ CompileIs @one := fun h => by
  have := ((((h Nat Int KO flagsOf (fun _ => none) 0 0 7 false (fullC 1) (fullC_inv 1 (by decide))).2.2 rfl).2 rfl).2.2.2 32 rfl).2
  exact absurd this (by decide +kernel)
theorem forever_wrong : ¬ CompileIs @forever := fun h => by
  have := (h Nat Int KO flagsOf (fun _ => none) 0 0 200 false (fullC 128) (fullC_inv 128 (by decide))).1.1.2.2
  exact absurd this (by decide +kernel)

/-- The entry. -/
def CompileLaw : Prop :=
  CompileIs @compile ∧ (∀ α V : Type, Inv (emptyC : CLru (CacheKey α) V)) ∧ BadCallLaw ∧
  ¬ CompileIs @noFlag ∧ ¬ CompileIs @noCache ∧ ¬ CompileIs @one ∧ ¬ CompileIs @forever

theorem compileLaw_proven : CompileLaw :=
  ⟨compile_is, fun _ _ => ⟨⟨.nil, .nil, Nat.zero_le _⟩, by simp [emptyC]⟩, badCallLaw_proven, noFlag_wrong, noCache_wrong, one_wrong, forever_wrong⟩

end PyLean.PyGrammar.TokCompile
