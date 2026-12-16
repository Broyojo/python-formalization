import PyLean.TypeObj.ExcPropsStrRepr

/-!
Whole-body statements for `OSError_new` and `OSError_reduce` (`Objects/exceptions.c`, CPython
3.15.2), over every world and every `rt : Rt`.

Hypotheses used below, and what they are:

* `t < w.heap.size`: `t` is an allocated type (a type invariant of a class argument).
* `oserrorUseInit w c = false` for a class taken from `errnomap`: every builtin `OSError`
  subclass inherits `OSError_new` and `OSError_init` (`_PyExc_InitTypes`), a type invariant of
  the builtin classes.
* `rt.hash e = long_hash(i)` without side effects, for an exact `int` or `bool` errno: hashing an
  exact `int` runs no Python code (`long_hash`, `Objects/longobject.c`); this is the `rt` of the
  interpreter, which computes it the same way (`pyHash`).
* `excNumberCheck w (.int n)`: `int` has `nb_index`, a type invariant of the builtin `int`.

Windows `winerror` handling is outside the scope (the model is the POSIX build: position 3 is
parsed and dropped, `:2084-2090`).
-/

namespace PyLean.TypeObj

/-! ## Heap lemmas -/

theorem tdata_push_val (w : World) (o : Obj) (a : Addr) :
    tdata { w with heap := w.heap.push (.val o) } a = tdata w a := by
  simp only [tdata, World.get]
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  by_cases h : a = w.heap.size
  · rw [if_pos h]
    have hn : w.heap[a]? = none := by simp [h]
    rw [hn]
    rfl
  · rw [if_neg h]

theorem hasGroup_push (w : World) (o : Obj) (t : Addr) (g : SlotGroup) :
    hasGroup { w with heap := w.heap.push (.val o) } t g = hasGroup w t g := by
  cases g <;> simp [hasGroup, tdata_push_val]

theorem slotOf_push (w : World) (o : Obj) (t : Addr) (sl : Slot) :
    slotOf { w with heap := w.heap.push (.val o) } t sl = slotOf w t sl := by
  simp [slotOf, tdata_push_val]

theorem oserrorUseInit_push (w : World) (o : Obj) (t : Addr) :
    oserrorUseInit { w with heap := w.heap.push (.val o) } t = oserrorUseInit w t := by
  simp [oserrorUseInit, slotOf, tdata_push_val]

theorem excNumberCheck_push_int (w : World) (o : Obj) (n : Int) :
    excNumberCheck { w with heap := w.heap.push (.val o) } (.int n) = excNumberCheck w (.int n) := by
  simp only [excNumberCheck, excSlotIn, typeOf, hasGroup_push, slotOf_push]
  all_goals rfl

theorem typeName_push_int (w : World) (o : Obj) (n : Int) :
    typeName { w with heap := w.heap.push (.val o) } (.int n) = typeName w (.int n) := by
  simp [typeName, tpName, typeOf, tdata_push_val]

theorem typeOf_excUpdW_self {w : World} {a : Addr} {d : ExcData} (hx : IsExc w a d)
    (f : ExcData → ExcData) : typeOf (excUpdW w a f) (.obj a) = typeOf w (.obj a) := by
  obtain ⟨o, hc, hb⟩ := hx.cell
  simp [excUpdW, hc, hb, typeOf, get_setCell_same _ _ _ hx.size]

/-! ## The errno map -/

/-- `errnomap` keys are their own hash: each is a small positive `int`. -/
theorem errnoMap_hash : ∀ p ∈ errnoMap, longHash p.1 = p.1 := by
  decide

/-- The dict lookup by hash and then `==`, on a list whose keys are their own hash, finds the
entry whose key is the number itself. -/
theorem find_hash_eq (L : List (Int × Addr)) (hL : ∀ p ∈ L, longHash p.1 = p.1) (i : Int) :
    (match L.find? (fun p => p.1 == longHash i) with
     | none => none
     | some (k, t) => if i == k then some t else none) = (L.find? (fun p => p.1 == i)).map (·.2) := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    have hq : longHash q.1 = q.1 := hL q (List.mem_cons_self ..)
    have hL' : ∀ p ∈ L, longHash p.1 = p.1 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
    obtain ⟨k, t⟩ := q
    simp only at hq
    by_cases h1 : k = i
    · subst h1
      have h2 : (k == longHash k) = true := by rw [hq]; exact beq_self_eq_true k
      simp only [List.find?_cons, h2, beq_self_eq_true, if_true, Option.map_some]
    · have h3 : (k == i) = false := beq_eq_false_iff_ne.mpr h1
      have h3' : (i == k) = false := beq_eq_false_iff_ne.mpr (fun h => h1 h.symm)
      by_cases h2 : k = longHash i
      · have h2' : (k == longHash i) = true := beq_iff_eq.mpr h2
        have hnone : L.find? (fun p => p.1 == i) = none := by
          rw [List.find?_eq_none]
          intro r hr hri
          have hri' : r.1 = i := beq_iff_eq.mp hri
          have hr' := hL' r hr
          rw [hri'] at hr'
          exact h1 (h2.trans hr')
        simp only [List.find?_cons, h2', h3, h3', hnone, Option.map_none, Bool.false_eq_true,
          if_false]
      · have h2' : (k == longHash i) = false := beq_eq_false_iff_ne.mpr h2
        simp only [List.find?_cons, h2', h3]
        exact ih hL'

/-- The class `OSError(errno, ...)` returns for an `int` errno `i`: the `errnomap` entry, or
`OSError`. -/
def errnoClass (i : Int) : Addr := ((errnoMap.find? (fun p => p.1 == i)).map (·.2)).getD B.OSError

/-! ## `OSError_new`, `Objects/exceptions.c:2204-2269` -/

/-- What `oserror_init` leaves in a fresh object outside `BlockingIOError`'s count
(`:2124-2178`): `errno` and `strerror` are positions 0 and 1; a filename that is neither NULL nor
`None` is stored with `filename2` (when that is not `None`) and cuts `args` to two items; the
fields `tp_alloc` and `:2240-2242` set are NULL and `written` is `-1`. -/
def OsNewFields (d : ExcData) (args : List Val) : Prop :=
  let p := oserrorParseArgs args
  memGet d "errno" = p.myerrno ∧ memGet d "strerror" = p.strerror ∧
  memGet d "filename" = (if nonNone p.filename then p.filename else none) ∧
  memGet d "filename2" = (if nonNone p.filename && nonNone p.filename2 then p.filename2 else none) ∧
  d.args = (if nonNone p.filename then args.take 2 else args) ∧
  d.written = -1 ∧ d.traceback = .none ∧ d.context = none ∧ d.cause = none ∧
  d.suppressContext = false

/-- **`OSError(...)`: which class, which fields, which refusals.**

1. When `oserror_use_init(type)` holds (a subclass with its own `__init__` and the inherited
   `__new__`), the object is made with empty `args` and nothing else, whatever the arguments and
   keywords (`:2215`, `:2240-2242`, `:2253-2256`).
2. Otherwise a keyword is `TypeError: <tp_name>() takes no keyword arguments` (`:2216-2217`).
3. Otherwise the class is `type` unless `type` is `OSError` itself and `errno` is an `int`
   (`:2227-2237`); for an exact `int` or a `bool` it is the `errnomap` entry for that number, or
   `OSError` when there is none; a raise of `__hash__` or `__eq__` of the errno is the result,
   with nothing allocated.
4. The object then has the class chosen and the fields of `oserror_init` (`OsNewFields`) when
   that class is not `BlockingIOError`.
5. For `BlockingIOError` with an `int` third argument `n`, `characters_written` is `n` and
   `args` keeps every item (`:2141-2148`); an `n` outside `Py_ssize_t` is the `ValueError` of
   `PyNumber_AsSsize_t`. -/
def OsErrorNewWhole : Prop :=
  -- 1
  (∀ (rt : Rt) (t : Addr) (args : List Val) (kw : Kw) (w : World), oserrorUseInit w t = true →
    osErrorNew rt t args kw w =
      .ok (.obj w.heap.size) { w with heap := w.heap.push (.val { cls := t, body := .exc {} }) }) ∧
  -- 2
  (∀ (rt : Rt) (t : Addr) (args : List Val) (kw : Kw) (w : World), oserrorUseInit w t = false →
    kw ≠ [] → osErrorNew rt t args kw w = .err (.exc B.TypeError (noKwMsg (tpName w t)) none) w) ∧
  -- 3: no lookup
  (∀ (rt : Rt) (t : Addr) (args : List Val) (w : World), oserrorUseInit w t = false →
    (t ≠ B.OSError ∨ ∀ e, (oserrorParseArgs args).myerrno = some e → intOf w e = none) →
    osErrorNewClass rt t args [] w = .ok (t, oserrorParseArgs args) w) ∧
  -- 3: lookup of an exact int or bool
  (∀ (rt : Rt) (args : List Val) (e : Val) (i : Int) (w : World), oserrorUseInit w B.OSError = false →
    (oserrorParseArgs args).myerrno = some e →
    (e = .int i ∨ ∃ b : Bool, e = .bool b ∧ i = if b then 1 else 0) →
    (∀ w', rt.hash e w' = .ok (longHash i) w') →
    osErrorNewClass rt B.OSError args [] w = .ok (errnoClass i, oserrorParseArgs args) w) ∧
  -- 3: a raising lookup
  (∀ (rt : Rt) (args : List Val) (e : Val) (ex : PyErr) (w w1 : World),
    oserrorUseInit w B.OSError = false → (oserrorParseArgs args).myerrno = some e →
    (intOf w e).isSome → errnoLookup rt e w = .err ex w1 →
    osErrorNew rt B.OSError args [] w = .err ex w1) ∧
  -- 4
  (∀ (rt : Rt) (t c : Addr) (args : List Val) (w w1 : World),
    osErrorNewClass rt t args [] w = .ok (c, oserrorParseArgs args) w1 →
    oserrorUseInit w1 c = false → c ≠ B.BlockingIOError →
    ∃ w', osErrorNew rt t args [] w = .ok (.obj w1.heap.size) w' ∧
      typeOf w' (.obj w1.heap.size) = c ∧ OsNewFields (excDataOf w' (.obj w1.heap.size)) args) ∧
  -- 5
  (∀ (rt : Rt) (t : Addr) (args : List Val) (n : Int) (w w1 : World),
    osErrorNewClass rt t args [] w = .ok (B.BlockingIOError, oserrorParseArgs args) w1 →
    oserrorUseInit w1 B.BlockingIOError = false →
    (oserrorParseArgs args).filename = some (.int n) → excNumberCheck w1 (.int n) = true →
    (inSsize n = true →
      ∃ w', osErrorNew rt t args [] w = .ok (.obj w1.heap.size) w' ∧
        typeOf w' (.obj w1.heap.size) = B.BlockingIOError ∧
        (excDataOf w' (.obj w1.heap.size)).written = n ∧
        (excDataOf w' (.obj w1.heap.size)).args = args ∧
        memGet (excDataOf w' (.obj w1.heap.size)) "filename" = none ∧
        memGet (excDataOf w' (.obj w1.heap.size)) "errno" = (oserrorParseArgs args).myerrno ∧
        memGet (excDataOf w' (.obj w1.heap.size)) "strerror" = (oserrorParseArgs args).strerror) ∧
    (inSsize n = false →
      ∃ w', osErrorNew rt t args [] w =
        .err (.exc B.ValueError s!"cannot fit '{trunc 200 (typeName w1 (.int n))}' into an index-sized integer" none) w'))

theorem osErrorNew_of_class {rt : Rt} {t c : Addr} {args : List Val} {kw : Kw} {p : OsParsed}
    {w w1 : World} (h : osErrorNewClass rt t args kw w = .ok (c, p) w1) :
    osErrorNew rt t args kw w =
      (do
        let self ← alloc c (.exc {})
        let w ← getW
        if !oserrorUseInit w c then oserrorInit rt self args p
        pure self : M Val) w1 := by
  simp only [osErrorNew, M.bind_app, h]

theorem parse_filename_range {args : List Val} {fn : Val}
    (h : (oserrorParseArgs args).filename = some fn) : 2 ≤ args.length ∧ args.length ≤ 5 := by
  unfold oserrorParseArgs at h
  split at h
  · assumption
  · simp at h

theorem nonNone_some {fn : Val} (h : fn.is .none = false) : nonNone (some fn) = true := by
  cases fn <;> simp_all [nonNone, Val.is]

theorem is_none_of_nonNone {fn : Val} (h : fn.is .none = true) : nonNone (some fn) = false := by
  cases fn <;> simp_all [nonNone, Val.is]

/-- The world after `tp_alloc` of a fresh exception object of class `c`. -/
abbrev allocW (w : World) (c : Addr) : World :=
  { w with heap := w.heap.push (.val { cls := c, body := .exc {} }) }

theorem osErrorNew_init_ok {rt : Rt} {t c : Addr} {args : List Val} {w w1 W : World}
    (hc : osErrorNewClass rt t args [] w = .ok (c, oserrorParseArgs args) w1)
    (hu : oserrorUseInit w1 c = false)
    (h : oserrorInit rt (.obj w1.heap.size) args (oserrorParseArgs args) (allocW w1 c) = .ok () W) :
    osErrorNew rt t args [] w = .ok (.obj w1.heap.size) W := by
  rw [osErrorNew_of_class hc]
  have hu' : oserrorUseInit (allocW w1 c) c = false := by simp [allocW, oserrorUseInit_push, hu]
  simp only [M.bind_app, alloc_app, getW_app, hu', Bool.not_false, if_true]
  simp only [allocW] at h
  simp [allocCell, h]

theorem osErrorNew_init_err {rt : Rt} {t c : Addr} {args : List Val} {w w1 W : World} {e : PyErr}
    (hc : osErrorNewClass rt t args [] w = .ok (c, oserrorParseArgs args) w1)
    (hu : oserrorUseInit w1 c = false)
    (h : oserrorInit rt (.obj w1.heap.size) args (oserrorParseArgs args) (allocW w1 c) = .err e W) :
    osErrorNew rt t args [] w = .err e W := by
  rw [osErrorNew_of_class hc]
  have hu' : oserrorUseInit (allocW w1 c) c = false := by simp [allocW, oserrorUseInit_push, hu]
  simp only [M.bind_app, alloc_app, getW_app, hu', Bool.not_false, if_true]
  simp only [allocW] at h
  simp [allocCell, h]

theorem osNew_ex {P Q : World → Prop} {rt : Rt} {t c : Addr} {args : List Val}
    {w w1 W : World} {a : Addr} {d : ExcData}
    (hc : osErrorNewClass rt t args [] w = .ok (c, oserrorParseArgs args) w1)
    (hu : oserrorUseInit w1 c = false) (_h6 : IsExc W a d)
    (heq : oserrorInit rt (.obj w1.heap.size) args (oserrorParseArgs args) (allocW w1 c) = .ok () W)
    (hp : P W) (hq : Q W) : ∃ w', osErrorNew rt t args [] w = .ok (.obj w1.heap.size) w' ∧ P w' ∧ Q w' :=
  ⟨W, osErrorNew_init_ok hc hu heq, hp, hq⟩

theorem memGet_empty (n : Name) : memGet ({} : ExcData) n = none := rfl

theorem osErrorNewWhole_proven : OsErrorNewWhole := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1
    intro rt t args kw w hu
    have hc : osErrorNewClass rt t args kw w = .ok (t, {}) w := by
      simp [osErrorNewClass, hu]
    rw [osErrorNew_of_class hc]
    simp [alloc_app, allocCell, oserrorUseInit_push, hu]
  · -- 2
    intro rt t args kw w hu hk
    have hk' : kw.isEmpty = false := by cases kw <;> simp_all
    simp [osErrorNew, osErrorNewClass, hu, argNoKeywords, hk', typeErr, raiseC]
  · -- 3, no lookup
    intro rt t args w hu h
    simp only [osErrorNewClass, M.bind_app, getW_app, hu, argNoKeywords]
    simp only [Bool.false_eq_true, if_false, List.isEmpty_nil, Bool.not_true]
    cases hm : (oserrorParseArgs args).myerrno with
    | none => simp [hm]
    | some e =>
      rcases h with h | h
      · have ht : (t == B.OSError) = false := by simpa using h
        simp [hm, ht]
      · simp [hm, h e hm]
  · -- 3, exact int or bool
    intro rt args e i w hu hm he hh
    have hlook : errnoLookup rt e w = .ok ((errnoMap.find? (fun p => p.1 == i)).map (·.2)) w := by
      rw [← find_hash_eq errnoMap errnoMap_hash i]
      rcases he with he | ⟨b, he, hi⟩
      · subst he
        simp only [errnoLookup, M.bind_app, hh]
        generalize errnoMap.find? (fun p => p.1 == longHash i) = r
        rcases r with _ | ⟨k, t⟩ <;> rfl
      · subst he
        simp only [errnoLookup, M.bind_app, hh]
        subst hi
        generalize errnoMap.find? (fun p => p.1 == longHash (if b then 1 else 0)) = r
        rcases r with _ | ⟨k, t⟩ <;> rfl
    have hint : (intOf w e).isSome = true := by
      rcases he with he | ⟨b, he, _⟩ <;> subst he <;> simp [intOf]
    simp [osErrorNewClass, hu, argNoKeywords, hm, hint, hlook]
    unfold errnoClass
    generalize errnoMap.find? (fun p => p.1 == i) = r
    rcases r with _ | ⟨k, t⟩ <;> rfl
  · -- 3, raising lookup
    intro rt args e ex w w1 hu hm hi hl
    simp [osErrorNew, osErrorNewClass, hu, argNoKeywords, hm, hi, hl]
  · -- 4
    intro rt t c args w w1 hc hu hb
    have hx : IsExc (allocW w1 c) w1.heap.size {} := isExc_alloc w1 c {}
    have hnd : MemNodup ({} : ExcData) := by simp [MemNodup]
    have hty : typeOf (allocW w1 c) (.obj w1.heap.size) = c := by
      simp [allocW, typeOf, get_push_size]
    have hbt : (typeOf (allocW w1 c) (.obj w1.heap.size) == B.BlockingIOError) = false := by
      rw [hty]; simpa using hb
    cases hf : (oserrorParseArgs args).filename with
    | none =>
      have h4 := isExc_memSet hx "errno" (oserrorParseArgs args).myerrno
      have h5 := isExc_memSet h4 "strerror" (oserrorParseArgs args).strerror
      have h6 := h5.update (fun d => { d with args := args })
      refine osNew_ex hc hu h6 ?_ ?_ ?_
      · simp only [oserrorInit, M.bind_app, getW_app, hf]
        simp [excUpdate_app]
        try rfl
      · rw [typeOf_excUpdW_self h5, typeOf_excUpdW_self h4, typeOf_excUpdW_self hx, hty]
      · simp only [OsNewFields, hf, nonNone, Bool.false_and, if_false, Bool.false_eq_true]
        rw [h6.data]
        simp only [memGet_withArgs]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [memGet_memSet_ne _ "strerror" "errno" _ (by decide), memGet_memSet_self hnd]
        · exact memGet_memSet_self (memSet_nodup hnd "errno" _) _ _
        · rw [memGet_memSet_ne _ "strerror" "filename" _ (by decide),
            memGet_memSet_ne _ "errno" "filename" _ (by decide), memGet_empty]
        · rw [memGet_memSet_ne _ "strerror" "filename2" _ (by decide),
            memGet_memSet_ne _ "errno" "filename2" _ (by decide), memGet_empty]
        all_goals first | rfl | trivial
    | some fn =>
      by_cases hfn : fn.is .none = true
      · have hnn := is_none_of_nonNone hfn
        have h4 := isExc_memSet hx "errno" (oserrorParseArgs args).myerrno
        have h5 := isExc_memSet h4 "strerror" (oserrorParseArgs args).strerror
        have h6 := h5.update (fun d => { d with args := args })
        refine osNew_ex hc hu h6 ?_ ?_ ?_
        · simp only [oserrorInit, M.bind_app, getW_app, hf]
          simp [hfn, excUpdate_app]
          try rfl
        · rw [typeOf_excUpdW_self h5, typeOf_excUpdW_self h4, typeOf_excUpdW_self hx, hty]
        · simp only [OsNewFields, hf, hnn, Bool.false_and, if_false, Bool.false_eq_true]
          rw [h6.data]
          simp only [memGet_withArgs]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [memGet_memSet_ne _ "strerror" "errno" _ (by decide), memGet_memSet_self hnd]
          · exact memGet_memSet_self (memSet_nodup hnd "errno" _) _ _
          · rw [memGet_memSet_ne _ "strerror" "filename" _ (by decide),
              memGet_memSet_ne _ "errno" "filename" _ (by decide), memGet_empty]
          · rw [memGet_memSet_ne _ "strerror" "filename2" _ (by decide),
              memGet_memSet_ne _ "errno" "filename2" _ (by decide), memGet_empty]
          all_goals first | rfl | trivial
      · have hfn' : fn.is .none = false := by simpa using hfn
        have hnn := nonNone_some hfn'
        have hr := parse_filename_range hf
        have n1 := memSet_nodup hnd "filename" (some fn)
        have h1 := isExc_memSet hx "filename" (some fn)
        by_cases h2 : nonNone (oserrorParseArgs args).filename2 = true
        · have n2 := memSet_nodup n1 "filename2" (oserrorParseArgs args).filename2
          have h3 := isExc_memSet h1 "filename2" (oserrorParseArgs args).filename2
          have h4 := isExc_memSet h3 "errno" (oserrorParseArgs args).myerrno
          have h5 := isExc_memSet h4 "strerror" (oserrorParseArgs args).strerror
          have h6 := h5.update (fun d => { d with args := args.take 2 })
          refine osNew_ex hc hu h6 ?_ ?_ ?_
          · simp only [oserrorInit, M.bind_app, getW_app, hf]
            simp [hfn', hbt, excUpdate_app, h2, hr]
            try rfl
          · rw [typeOf_excUpdW_self h5, typeOf_excUpdW_self h4, typeOf_excUpdW_self h3, typeOf_excUpdW_self h1,
              typeOf_excUpdW_self hx, hty]
          · simp only [OsNewFields, hf, hnn, h2, Bool.and_self, if_true]
            rw [h6.data]
            simp only [memGet_withArgs]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [memGet_memSet_ne _ "strerror" "errno" _ (by decide),
                memGet_memSet_self n2]
            · exact memGet_memSet_self (memSet_nodup n2 "errno" _) _ _
            · rw [memGet_memSet_ne _ "strerror" "filename" _ (by decide),
                memGet_memSet_ne _ "errno" "filename" _ (by decide),
                memGet_memSet_ne _ "filename2" "filename" _ (by decide), memGet_memSet_same]
            · rw [memGet_memSet_ne _ "strerror" "filename2" _ (by decide),
                memGet_memSet_ne _ "errno" "filename2" _ (by decide), memGet_memSet_self n1]
            all_goals first | rfl | trivial
        · have h2' : nonNone (oserrorParseArgs args).filename2 = false := by simpa using h2
          have h4 := isExc_memSet h1 "errno" (oserrorParseArgs args).myerrno
          have h5 := isExc_memSet h4 "strerror" (oserrorParseArgs args).strerror
          have h6 := h5.update (fun d => { d with args := args.take 2 })
          refine osNew_ex hc hu h6 ?_ ?_ ?_
          · simp only [oserrorInit, M.bind_app, getW_app, hf]
            simp [hfn', hbt, excUpdate_app, h2', hr]
            try rfl
          · rw [typeOf_excUpdW_self h5, typeOf_excUpdW_self h4, typeOf_excUpdW_self h1, typeOf_excUpdW_self hx, hty]
          · simp only [OsNewFields, hf, hnn, h2', Bool.and_false, if_true, Bool.false_eq_true,
              if_false]
            rw [h6.data]
            simp only [memGet_withArgs]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [memGet_memSet_ne _ "strerror" "errno" _ (by decide), memGet_memSet_self n1]
            · exact memGet_memSet_self (memSet_nodup n1 "errno" _) _ _
            · rw [memGet_memSet_ne _ "strerror" "filename" _ (by decide),
                memGet_memSet_ne _ "errno" "filename" _ (by decide), memGet_memSet_same]
            · rw [memGet_memSet_ne _ "strerror" "filename2" _ (by decide),
                memGet_memSet_ne _ "errno" "filename2" _ (by decide),
                memGet_memSet_ne _ "filename" "filename2" _ (by decide), memGet_empty]
            all_goals first | rfl | trivial
  · -- 5
    intro rt t args n w w1 hc hu hf hnum
    have hx : IsExc (allocW w1 B.BlockingIOError) w1.heap.size {} := isExc_alloc w1 _ {}
    have hnd : MemNodup ({} : ExcData) := by simp [MemNodup]
    have hty : typeOf (allocW w1 B.BlockingIOError) (.obj w1.heap.size) = B.BlockingIOError := by
      simp [allocW, typeOf, get_push_size]
    have hnum' : excNumberCheck (allocW w1 B.BlockingIOError) (.int n) = true := by
      simp only [allocW, excNumberCheck_push_int, hnum]
    have htn : typeName (allocW w1 B.BlockingIOError) (.int n) = typeName w1 (.int n) := by
      simp only [allocW, typeName_push_int]
    refine ⟨?_, ?_⟩
    · intro hs
      have hnd1 : MemNodup ({ ({} : ExcData) with written := n }) := by simp [MemNodup]
      have h1 := hx.update (fun d => { d with written := n })
      have h4 := isExc_memSet h1 "errno" (oserrorParseArgs args).myerrno
      have h5 := isExc_memSet h4 "strerror" (oserrorParseArgs args).strerror
      have h6 := h5.update (fun d => { d with args := args })
      refine osNew_ex hc hu h6 ?_ ?_ ?_
      · simp only [oserrorInit, M.bind_app, getW_app, hf]
        simp [Val.is, hty, hnum', excAsSsizeValueError, excNumberIndex, intOf, hs, excUpdate_app]
        try rfl
      · rw [typeOf_excUpdW_self h5, typeOf_excUpdW_self h4, typeOf_excUpdW_self h1, typeOf_excUpdW_self hx, hty]
      · rw [h6.data]
        refine ⟨rfl, rfl, ?_, ?_, ?_⟩
        · simp only [memGet_withArgs]
          rw [memGet_memSet_ne _ "strerror" "filename" _ (by decide),
            memGet_memSet_ne _ "errno" "filename" _ (by decide)]
          rfl
        · simp only [memGet_withArgs]
          rw [memGet_memSet_ne _ "strerror" "errno" _ (by decide), memGet_memSet_self hnd1]
        · simp only [memGet_withArgs]
          exact memGet_memSet_self (memSet_nodup hnd1 "errno" _) _ _
    · intro hs
      refine ⟨allocW w1 B.BlockingIOError, osErrorNew_init_err hc hu ?_⟩
      simp only [oserrorInit, M.bind_app, getW_app, hf]
      simp [Val.is, hty, hnum', excAsSsizeValueError, excNumberIndex, intOf, hs, htn, valueErr,
        raiseC]
/-! ## `OSError_reduce`, `Objects/exceptions.c:2392-2431` -/

/-- **`OSError.__reduce__` puts the filenames back where `OSError(*args)` reads them.** The
result is `(type(e), args)` or `(type(e), args, e.__dict__)` with the instance dict itself when
it exists (`:2425-2428`), never raises and changes nothing. `args` is `self->args`, except that
when it has two items and `filename` is set it becomes `(a, b, filename)`, or
`(a, b, filename, None, filename2)` when `filename2` is set too, `None` standing for `winerror`
(`:2401-2421`). A set `filename2` without `filename` is not carried. -/
def OsErrorReduceWhole : Prop :=
  ∀ (a : Addr) (d : ExcData) (w : World), IsExc w a d →
    let shape (xs : List Val) : Val :=
      match instDictAddr w (.obj a) with
      | some da => .tuple [.obj (typeOf w (.obj a)), .tuple xs, .obj da]
      | none => .tuple [.obj (typeOf w (.obj a)), .tuple xs]
    (∀ x y fn f2, d.args = [x, y] → memGet d "filename" = some fn → memGet d "filename2" = some f2 →
      osErrorReduce (.obj a) w = .ok (shape [x, y, fn, .none, f2]) w) ∧
    (∀ x y fn, d.args = [x, y] → memGet d "filename" = some fn → memGet d "filename2" = none →
      osErrorReduce (.obj a) w = .ok (shape [x, y, fn]) w) ∧
    ((∀ x y, d.args ≠ [x, y]) ∨ memGet d "filename" = none →
      osErrorReduce (.obj a) w = .ok (shape d.args) w)

theorem osErrorReduceWhole_proven : OsErrorReduceWhole := by
  intro a d w hx
  simp only
  have hd := hx.data
  refine ⟨?_, ?_, ?_⟩
  · intro x y fn f2 h1 h2 h3
    simp only [osErrorReduce, M.bind_app, getW_app, hd, osReduceArgs, h1, h2, h3]
    cases instDictAddr w (.obj a) <;> rfl
  · intro x y fn h1 h2 h3
    simp only [osErrorReduce, M.bind_app, getW_app, hd, osReduceArgs, h1, h2, h3]
    cases instDictAddr w (.obj a) <;> rfl
  · intro h
    have hr : osReduceArgs d = d.args := by
      unfold osReduceArgs
      rcases h with h | h
      · rcases hargs : d.args with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
        · rfl
        · rfl
        · exact absurd hargs (h x y)
        · rfl
      · rw [h]
        split <;> simp_all
    simp only [osErrorReduce, M.bind_app, getW_app, hd, hr]
    cases instDictAddr w (.obj a) <;> rfl

end PyLean.TypeObj
