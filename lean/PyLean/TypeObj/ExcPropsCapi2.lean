import PyLean.TypeObj.ExcPropsOsNew

/-!
Whole-body statements for `_PyUnicodeError_GetParams`, the `__traceback__`, `__context__` and
`__cause__` getters, `PyException_SetTraceback`, `PyException_SetArgs` and
`_PyException_AddNote` (`Objects/exceptions.c`, CPython 3.15.2).
-/

namespace PyLean.TypeObj

/-! ## `_PyUnicodeError_GetParams`, `Objects/exceptions.c:3382-3431` -/

/-- The clipped `start`: `start` in `[0, max(0, len - 1)]`, a negative value being `0` and not
an offset from the end. -/
def clampStart (s n : Int) : Int := if n = 0 then 0 else max 0 (min s (n - 1))

/-- The clipped `end`: `end` in `[min(1, len), len]`. -/
def clampEnd (e n : Int) : Int := if n = 0 then 0 else max 1 (min e n)

/-- **`_PyUnicodeError_GetParams` checks the object, then clips `start` and `end` into it.**
For every `UnicodeError` object and every stored `start`, `end` and `object`: a NULL object is
`TypeError: UnicodeError 'object' attribute is not set`, an object that is not a `bytes`
(`as_bytes`) or a `str` is `TypeError: UnicodeError 'object' attribute must be a bytes` (or
`a string`) (`as_unicode_error_attribute`, `:3065-3098`, called at `:3391`). Otherwise the
result is the object, its length `n`, `start` clipped into `[0, max(0, n - 1)]`, `end` clipped
into `[min(1, n), n]`, and `slen = max(0, end - start)` (`:3397-3424`, with
`unicode_error_adjust_start`, `_end` and `_len`, `:3242-3337`). So `start + slen <= n`, and a
nonempty slice starts inside the object: the codec error handlers that read `slen` items from
`start` (`Python/codecs.c`) stay in bounds whatever values Python code assigned. Nothing is
called and the world is unchanged. -/
def UnicodeGetParamsWhole : Prop :=
  ∀ (self : Val) (asBytes : Bool) (w : World),
    (memGet (excDataOf w self) "object" = none →
      unicodeErrorGetParams self asBytes w =
        .err (.exc B.TypeError "UnicodeError 'object' attribute is not set" none) w) ∧
    (∀ o, memGet (excDataOf w self) "object" = some o →
      (if asBytes then (bytesOf w o).isSome else (strOf w o).isSome) = false →
      unicodeErrorGetParams self asBytes w =
        .err (.exc B.TypeError (if asBytes then "UnicodeError 'object' attribute must be a bytes"
          else "UnicodeError 'object' attribute must be a string") none) w) ∧
    (∀ o, memGet (excDataOf w self) "object" = some o →
      (if asBytes then (bytesOf w o).isSome else (strOf w o).isSome) = true →
      let n := unicodeObjectLen w o asBytes
      let s := clampStart (ssizeMember (excDataOf w self) "start") n
      let e := clampEnd (ssizeMember (excDataOf w self) "end") n
      ∃ p : UParams, unicodeErrorGetParams self asBytes w = .ok p w ∧
        p.obj = o ∧ p.objlen = n ∧ p.start = s ∧ p.«end» = e ∧ p.slen = max 0 (e - s) ∧
        p.start + p.slen ≤ n ∧ (0 < p.slen → 0 ≤ p.start ∧ p.start < n))

theorem adjustStart_clamp (s n : Int) (hn : 0 ≤ n) :
    unicodeErrorAdjustStart s n = clampStart s n := by
  simp only [unicodeErrorAdjustStart, clampStart, Int.min_def, Int.max_def]
  repeat' split
  all_goals (try simp only [beq_iff_eq, beq_eq_false_iff_ne] at *)
  all_goals omega

theorem adjustEnd_clamp (e n : Int) (hn : 0 ≤ n) :
    unicodeErrorAdjustEnd e n = clampEnd e n := by
  simp only [unicodeErrorAdjustEnd, clampEnd, Int.min_def, Int.max_def]
  repeat' split
  all_goals (try simp only [beq_iff_eq, beq_eq_false_iff_ne] at *)
  all_goals omega

theorem unicodeGetParamsWhole_proven : UnicodeGetParamsWhole := by
  intro self asBytes w
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases asBytes <;>
      simp [unicodeErrorGetParams, asUnicodeErrorAttribute, checkUnicodeErrorAttribute, h, typeErr,
        raiseC] <;> rfl
  · intro o h hb
    cases asBytes <;> simp at hb <;>
      simp [unicodeErrorGetParams, asUnicodeErrorAttribute, checkUnicodeErrorAttribute, h, hb,
        typeErr, raiseC] <;> rfl
  · intro o h hb
    simp only
    have ha := asAttr_ok (name := "object") hb
    have hn := unicodeObjectLen_nonneg w o asBytes
    let n := unicodeObjectLen w o asBytes
    let st := unicodeErrorAdjustStart (ssizeMember (excDataOf w self) "start") n
    let en := unicodeErrorAdjustEnd (ssizeMember (excDataOf w self) "end") n
    have hs := adjustStart_clamp (ssizeMember (excDataOf w self) "start") n hn
    have he := adjustEnd_clamp (ssizeMember (excDataOf w self) "end") n hn
    refine ⟨{ obj := o, objlen := n, start := st, «end» := en, slen := unicodeErrorAdjustLen st en },
      ?_, rfl, rfl, hs, he, ?_, ?_, ?_⟩
    · simp only [unicodeErrorGetParams, M.bind_app, getW_app, h, ha]
      rfl
    · show unicodeErrorAdjustLen st en =
        max 0 (clampEnd (ssizeMember (excDataOf w self) "end") (unicodeObjectLen w o asBytes) -
          clampStart (ssizeMember (excDataOf w self) "start") (unicodeObjectLen w o asBytes))
      simp only [unicodeErrorAdjustLen, st, en, n, hs, he, Int.max_def]
      repeat' split
      all_goals omega
    · show st + unicodeErrorAdjustLen st en ≤ n
      simp only [unicodeErrorAdjustLen, st, en, hs, he, clampStart, clampEnd, Int.min_def,
        Int.max_def]
      repeat' split
      all_goals omega
    · show 0 < unicodeErrorAdjustLen st en → 0 ≤ st ∧ st < n
      simp only [unicodeErrorAdjustLen, st, en, hs, he, clampStart, clampEnd, Int.min_def,
        Int.max_def]
      repeat' split
      all_goals omega

/-! ## The getters of `__traceback__`, `__context__`, `__cause__`, `:373-381`, `:420-428`, `:464-472` -/

theorem Val.eq_none_of_is {v : Val} (h : v.is .none = true) : v = .none := by
  cases v <;> simp_all [Val.is]

/-- **`e.__traceback__` reads the field, `None` when it is NULL** (`:377-380`; the model stores
NULL as `None`), and reads back what the setter stored: a traceback, or `None` after
`e.__traceback__ = None`. A fresh exception has none. -/
def TracebackGetWhole : Prop :=
  (∀ (rt : Rt) (owner a : Addr) (d : ExcData) (w : World), IsExc w a d →
    excGetsetGet rt owner "__traceback__" (.obj a) w = .ok d.traceback w) ∧
  (∀ (rt : Rt) (owner t : Addr) (args : List Val) (w : World),
    excGetsetGet rt owner "__traceback__" (.obj w.heap.size)
      { w with heap := w.heap.push (.val { cls := t, body := .exc { args := args } }) } =
      .ok .none { w with heap := w.heap.push (.val { cls := t, body := .exc { args := args } }) }) ∧
  (∀ (rt : Rt) (owner a : Addr) (d : ExcData) (v : Val) (w w' : World), IsExc w a d →
    baseExceptionTracebackSet (.obj a) (some v) w = .ok () w' →
    excGetsetGet rt owner "__traceback__" (.obj a) w' = .ok v w')

theorem tracebackGetWhole_proven : TracebackGetWhole := by
  refine ⟨?_, ?_, ?_⟩
  · intro rt owner a d w hx
    simp [excGetsetGet, hx.body, baseExceptionTracebackGet]
  · intro rt owner t args w
    have hx := isExc_alloc w t { args := args }
    simp [excGetsetGet, hx.body, baseExceptionTracebackGet]
  · intro rt owner a d v w w' hx h
    simp only [baseExceptionTracebackSet, M.bind_app, getW_app] at h
    split at h
    · simp [excUpdate_app] at h
      subst h
      simp [excGetsetGet, (hx.update _).body, baseExceptionTracebackGet]
    · split at h
      · rename_i hn
        simp [excUpdate_app] at h
        subst h
        simp [excGetsetGet, (hx.update _).body, baseExceptionTracebackGet, Val.eq_none_of_is hn]
      · simp [typeErr, raiseC] at h

/-- **`e.__context__` reads the field, `None` when it is NULL** (`:424-427`), and reads back
what the setter accepted: an exception, or `None` (stored as NULL, `:445-446`). A fresh
exception has none. -/
def ContextGetWhole : Prop :=
  (∀ (rt : Rt) (owner a : Addr) (d : ExcData) (w : World), IsExc w a d →
    excGetsetGet rt owner "__context__" (.obj a) w = .ok (d.context.getD .none) w) ∧
  (∀ (rt : Rt) (owner t : Addr) (args : List Val) (w : World),
    excGetsetGet rt owner "__context__" (.obj w.heap.size)
      { w with heap := w.heap.push (.val { cls := t, body := .exc { args := args } }) } =
      .ok .none { w with heap := w.heap.push (.val { cls := t, body := .exc { args := args } }) }) ∧
  (∀ (rt : Rt) (owner a : Addr) (d : ExcData) (v : Val) (w w' : World), IsExc w a d →
    baseExceptionContextSet (.obj a) (some v) w = .ok () w' →
    excGetsetGet rt owner "__context__" (.obj a) w' = .ok v w')

theorem contextGetWhole_proven : ContextGetWhole := by
  refine ⟨?_, ?_, ?_⟩
  · intro rt owner a d w hx
    simp [excGetsetGet, hx.body]
  · intro rt owner t args w
    have hx := isExc_alloc w t { args := args }
    simp [excGetsetGet, hx.body]
  · intro rt owner a d v w w' hx h
    simp only [baseExceptionContextSet, M.bind_app, getW_app] at h
    split at h
    · rename_i hn
      simp [pyExceptionSetContext, excUpdate_app] at h
      subst h
      simp [excGetsetGet, (hx.update _).body, Val.eq_none_of_is hn]
    · split at h
      · simp [typeErr, raiseC] at h
      · simp [pyExceptionSetContext, excUpdate_app] at h
        subst h
        simp [excGetsetGet, (hx.update _).body]

/-- **`e.__cause__` reads the field, `None` when it is NULL** (`:468-471`), and reads back what
the setter accepted: an exception, or `None` (stored as NULL, `:489-490`). A fresh exception
has none. -/
def CauseGetWhole : Prop :=
  (∀ (rt : Rt) (owner a : Addr) (d : ExcData) (w : World), IsExc w a d →
    excGetsetGet rt owner "__cause__" (.obj a) w = .ok (d.cause.getD .none) w) ∧
  (∀ (rt : Rt) (owner t : Addr) (args : List Val) (w : World),
    excGetsetGet rt owner "__cause__" (.obj w.heap.size)
      { w with heap := w.heap.push (.val { cls := t, body := .exc { args := args } }) } =
      .ok .none { w with heap := w.heap.push (.val { cls := t, body := .exc { args := args } }) }) ∧
  (∀ (rt : Rt) (owner a : Addr) (d : ExcData) (v : Val) (w w' : World), IsExc w a d →
    baseExceptionCauseSet (.obj a) (some v) w = .ok () w' →
    excGetsetGet rt owner "__cause__" (.obj a) w' = .ok v w')

theorem causeGetWhole_proven : CauseGetWhole := by
  refine ⟨?_, ?_, ?_⟩
  · intro rt owner a d w hx
    simp [excGetsetGet, hx.body]
  · intro rt owner t args w
    have hx := isExc_alloc w t { args := args }
    simp [excGetsetGet, hx.body]
  · intro rt owner a d v w w' hx h
    simp only [baseExceptionCauseSet, M.bind_app, getW_app] at h
    split at h
    · rename_i hn
      simp [pyExceptionSetCause, excUpdate_app] at h
      subst h
      simp [excGetsetGet, (hx.update _).body, Val.eq_none_of_is hn]
    · split at h
      · simp [typeErr, raiseC] at h
      · simp [pyExceptionSetCause, excUpdate_app] at h
        subst h
        simp [excGetsetGet, (hx.update _).body]

/-! ## `PyException_SetTraceback`, `:525-533` -/

/-- **`PyException_SetTraceback` is the `__traceback__` setter**: NULL is
`TypeError: __traceback__ may not be deleted`, a traceback is stored, `None` clears the field,
anything else is `TypeError: __traceback__ must be a traceback or None`; a refusal changes
nothing, a success changes only the field, and `PyException_GetTraceback` then returns the
traceback, or NULL after `None`. -/
def PyExceptionSetTracebackWhole : Prop :=
  ∀ (a : Addr) (d : ExcData) (w : World), IsExc w a d →
    pyExceptionSetTraceback (.obj a) none w =
      .err (.exc B.TypeError "__traceback__ may not be deleted" none) w ∧
    (∀ tb, tracebackCheck w tb = true →
      pyExceptionSetTraceback (.obj a) (some tb) w =
        .ok () (excUpdW w a fun d => { d with traceback := tb }) ∧
      excDataOf (excUpdW w a fun d => { d with traceback := tb }) (.obj a) = { d with traceback := tb } ∧
      pyExceptionGetTraceback (excUpdW w a fun d => { d with traceback := tb }) (.obj a) = some tb) ∧
    (pyExceptionSetTraceback (.obj a) (some .none) w =
        .ok () (excUpdW w a fun d => { d with traceback := .none }) ∧
      pyExceptionGetTraceback (excUpdW w a fun d => { d with traceback := .none }) (.obj a) = none) ∧
    (∀ v, tracebackCheck w v = false → v ≠ .none →
      pyExceptionSetTraceback (.obj a) (some v) w =
        .err (.exc B.TypeError "__traceback__ must be a traceback or None" none) w)

theorem pyExceptionSetTracebackWhole_proven : PyExceptionSetTracebackWhole := by
  intro a d w hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pyExceptionSetTraceback, baseExceptionTracebackSet, typeErr, raiseC]
  · intro tb ht
    have hnn : tb ≠ .none := by
      intro h; subst h; simp [tracebackCheck_none] at ht
    refine ⟨?_, excUpdW_data hx _, ?_⟩
    · simp [pyExceptionSetTraceback, baseExceptionTracebackSet, ht, excUpdate_app]
    · cases tb <;> simp_all [pyExceptionGetTraceback, excUpdW_data hx]
  · refine ⟨?_, ?_⟩
    · simp [pyExceptionSetTraceback, baseExceptionTracebackSet, tracebackCheck_none, Val.is,
        excUpdate_app]
    · simp [pyExceptionGetTraceback, excUpdW_data hx]
  · intro v hv hn
    have hn' : v.is .none = false := by cases v <;> simp_all [Val.is]
    simp [pyExceptionSetTraceback, baseExceptionTracebackSet, hv, hn', typeErr, raiseC]

/-! ## `PyException_SetArgs`, `:585-592` -/

/-- **`PyException_SetArgs` replaces `args` and nothing else**, and `PyException_GetArgs` and
`str()` then see the new tuple. The C argument is a tuple (the documented use; any other object
is a misuse that `BaseException_str`'s `PyTuple_GET_SIZE` would read as one), which the model's
`List Val` represents. -/
def PyExceptionSetArgsWhole : Prop :=
  ∀ (rt : Rt) (a : Addr) (d : ExcData) (xs : List Val) (w : World), IsExc w a d →
    pyExceptionSetArgs (.obj a) xs w = .ok () (excUpdW w a fun d => { d with args := xs }) ∧
    excDataOf (excUpdW w a fun d => { d with args := xs }) (.obj a) = { d with args := xs } ∧
    pyExceptionGetArgs (excUpdW w a fun d => { d with args := xs }) (.obj a) = .tuple xs ∧
    (xs = [] → baseExceptionStr rt (.obj a) (excUpdW w a fun d => { d with args := xs }) =
      .ok (.str "") (excUpdW w a fun d => { d with args := xs }))

theorem pyExceptionSetArgsWhole_proven : PyExceptionSetArgsWhole := by
  intro rt a d xs w hx
  have hd := excUpdW_data hx (fun d => { d with args := xs })
  refine ⟨?_, hd, ?_, ?_⟩
  · simp [pyExceptionSetArgs, excUpdate_app]
  · simp [pyExceptionGetArgs, excArgs, hd]
  · intro h
    subst h
    exact baseExceptionStrWhole_proven.1 rt _ _ (by simp [excArgs, hd])

/-! ## `_PyException_AddNote`, `:4645-4658` -/

/-- **`_PyException_AddNote` refuses a non-exception, then runs `BaseException.add_note` with
its argument check.** A non-exception is `TypeError: exc must be an exception, not '<tp_name>'`
with the full `tp_name` (`:4648-4653`); a note that is not a `str` is the clinic wrapper's
`TypeError: add_note() argument must be str, not <type>` (`Objects/clinic/exceptions.c.h:96-98`;
the function calls the wrapper, not the `_impl`); then a failed `__notes__` lookup is the result,
a `__notes__` that is not a list is `TypeError: Cannot add note: __notes__ is not a list`
(`:307-311`), and a list gets the note at its end (`:312`). When the lookup finds no `__notes__`
(`:297-306`), a new empty list is made and assigned with `setattr` (which may run a user
`__setattr__`, and that may change the list or raise): a raise of the assignment is the result,
and otherwise the note is appended to that new list, after whatever the assignment put in it.
The `0`/`-1` result is success or the raise. -/
def PyExceptionAddNoteWhole : Prop :=
  (∀ (rt : Rt) (exc note : Val) (w : World), excInstanceCheck w exc = false →
    pyExceptionAddNote rt exc note w =
      .err (.exc B.TypeError s!"exc must be an exception, not '{typeName w exc}'" none) w) ∧
  (∀ (rt : Rt) (exc note : Val) (w : World), excInstanceCheck w exc = true →
    strOf w note = none →
    pyExceptionAddNote rt exc note w =
      .err (.exc B.TypeError s!"add_note() argument must be str, not {excArgName w note}" none) w) ∧
  (∀ (rt : Rt) (exc note : Val) (e : PyErr) (w w1 : World), excInstanceCheck w exc = true →
    (strOf w note).isSome → rt.getOptionalAttr exc "__notes__" w = .err e w1 →
    pyExceptionAddNote rt exc note w = .err e w1) ∧
  (∀ (rt : Rt) (exc note n : Val) (w w1 : World), excInstanceCheck w exc = true →
    (strOf w note).isSome → rt.getOptionalAttr exc "__notes__" w = .ok (some n) w1 →
    listOf w1 n = none →
    pyExceptionAddNote rt exc note w =
      .err (.exc B.TypeError "Cannot add note: __notes__ is not a list" none) w1) ∧
  (∀ (rt : Rt) (exc note : Val) (l : Addr) (ys : List Val) (o : Obj) (w w1 : World),
    excInstanceCheck w exc = true → (strOf w note).isSome →
    rt.getOptionalAttr exc "__notes__" w = .ok (some (.obj l)) w1 →
    w1.get l = .val o → o.body = .list ys → l < w1.heap.size →
    ∃ w', pyExceptionAddNote rt exc note w = .ok () w' ∧ listOf w' (.obj l) = some (ys ++ [note])) ∧
  (∀ (rt : Rt) (exc note : Val) (w w1 w2 : World) (o : Obj) (ys : List Val),
    excInstanceCheck w exc = true → (strOf w note).isSome →
    rt.getOptionalAttr exc "__notes__" w = .ok none w1 →
    rt.setAttr exc "__notes__" (some (.obj w1.heap.size))
      { w1 with heap := w1.heap.push (.val { cls := B.list, body := .list [] }) } = .ok () w2 →
    w2.get w1.heap.size = .val o → o.body = .list ys → w1.heap.size < w2.heap.size →
    ∃ w', pyExceptionAddNote rt exc note w = .ok () w' ∧
      listOf w' (.obj w1.heap.size) = some (ys ++ [note])) ∧
  (∀ (rt : Rt) (exc note : Val) (e : PyErr) (w w1 w2 : World),
    excInstanceCheck w exc = true → (strOf w note).isSome →
    rt.getOptionalAttr exc "__notes__" w = .ok none w1 →
    rt.setAttr exc "__notes__" (some (.obj w1.heap.size))
      { w1 with heap := w1.heap.push (.val { cls := B.list, body := .list [] }) } = .err e w2 →
    pyExceptionAddNote rt exc note w = .err e w2)

theorem pyExceptionAddNoteWhole_proven : PyExceptionAddNoteWhole := by
  have hs' : ∀ (w : World) (note : Val), (strOf w note).isSome → strOf w note ≠ none := by
    intro w note h; cases hh : strOf w note <;> simp_all
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rt exc note w h
    simp [pyExceptionAddNote, h, typeErr, raiseC]
  · intro rt exc note w h hs
    simp [pyExceptionAddNote, baseExceptionAddNote, h, hs, typeErr, raiseC]
  · intro rt exc note e w w1 h hs hg
    simp only [pyExceptionAddNote, baseExceptionAddNote, M.bind_app, getW_app]
    simp [h, hs' w note hs, hg]
  · intro rt exc note n w w1 h hs hg hl
    simp only [pyExceptionAddNote, baseExceptionAddNote, M.bind_app, getW_app]
    simp [h, hs' w note hs, hg, hl, typeErr, raiseC]
  · intro rt exc note l ys o w w1 h hs hg hc hb hlt
    have hlist : listOf w1 (.obj l) = some ys := by simp [listOf, payloadOf, hc, hb]
    refine ⟨w1.setCell l (.val { o with body := .list (ys ++ [note]) }), ?_, ?_⟩
    · simp only [pyExceptionAddNote, baseExceptionAddNote, M.bind_app, getW_app]
      simp [h, hs' w note hs, hg, hlist, modObj, hc]
    · simp [listOf, payloadOf, get_setCell_same _ _ _ hlt]
  · intro rt exc note w w1 w2 o ys h hs hg hset hc hb hl
    have hlist : listOf w2 (.obj w1.heap.size) = some ys := by simp [listOf, payloadOf, hc, hb]
    refine ⟨w2.setCell w1.heap.size (.val { o with body := .list (ys ++ [note]) }), ?_, ?_⟩
    · simp only [pyExceptionAddNote, baseExceptionAddNote, M.bind_app, getW_app]
      simp [h, hs' w note hs, hg, alloc_app, allocCell, hset, modObj, hlist, hc]
    · simp [listOf, payloadOf, get_setCell_same _ _ _ hl]
  · intro rt exc note e w w1 w2 h hs hg hset
    simp only [pyExceptionAddNote, baseExceptionAddNote, M.bind_app, getW_app]
    simp [h, hs' w note hs, hg, alloc_app, allocCell, hset]

end PyLean.TypeObj
