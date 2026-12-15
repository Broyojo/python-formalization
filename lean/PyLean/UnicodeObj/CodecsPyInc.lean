import PyLean.UnicodeObj.CodecsPyInfo

/-! Properties of the incremental coder base classes, Lib/codecs.py:183-340. -/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

/-! ## Stores into `__dict__` -/

theorem lookup_map_set (d : Dict) (k k' : String) (v : Val) (h : k' ≠ k) :
    (d.map fun e => if e.1 == k then (k, v) else e).lookup k' = d.lookup k' := by
  induction d with
  | nil => rfl
  | cons e es ih =>
    by_cases he : e.1 = k
    · have h1 : (k' == k) = false := by simp [h]
      have h2 : (k' == e.1) = false := by simp [he, h]
      simp only [List.map_cons, he, beq_self_eq_true, if_true, List.lookup, h1, h2]
      exact ih
    · have h1 : (e.1 == k) = false := by simp [he]
      simp only [List.map_cons, h1, Bool.false_eq_true, if_false, List.lookup]
      split
      · rfl
      · exact ih

theorem lookup_append_ne (d : Dict) (k k' : String) (v : Val) (h : k' ≠ k) :
    (d ++ [(k, v)]).lookup k' = d.lookup k' := by
  induction d with
  | nil =>
    have hk : (k' == k) = false := by simp [h]
    simp [List.lookup, hk]
  | cons e es ih =>
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact ih

theorem dictSet_lookup_ne (d : Dict) (k k' : String) (v : Val) (h : k' ≠ k) :
    (Codecs.dictSet d k v).lookup k' = d.lookup k' := by
  unfold Codecs.dictSet
  split
  · exact lookup_map_set d k k' v h
  · exact lookup_append_ne d k k' v h

theorem dictSet_idem (d : Dict) (k : String) (v : Val) :
    Codecs.dictSet (Codecs.dictSet d k v) k v = Codecs.dictSet d k v := by
  unfold Codecs.dictSet
  by_cases ha : (d.any fun x => x.1 == k) = true
  · have hb : ((d.map fun e => if e.1 == k then (k, v) else e).any fun x => x.1 == k) = true := by
      obtain ⟨x, hx, hxk⟩ := List.any_eq_true.mp ha
      exact List.any_eq_true.mpr ⟨(k, v), List.mem_map.mpr ⟨x, hx, by simp [hxk]⟩, by simp⟩
    simp only [ha, hb, if_true, List.map_map]
    congr 1
    funext e
    by_cases he : e.1 = k <;> simp [he]
  · have hb : ((d ++ [(k, v)]).any fun x => x.1 == k) = true := by simp
    simp only [ha, hb, if_true, Bool.false_eq_true, if_false, List.map_append, List.map_cons,
      List.map_nil, beq_self_eq_true]
    have hm : (d.map fun e => if e.1 == k then (k, v) else e) = d := by
      have hp : ∀ e ∈ d, (if (e.1 == k) = true then (k, v) else e) = id e := by
        intro e he
        have : (e.1 == k) = false := by
          cases hx : e.1 == k
          · rfl
          · exact absurd (List.any_eq_true.mpr ⟨e, he, hx⟩) ha
        simp [this]
      rw [List.map_congr_left hp, List.map_id]
    rw [hm]

/-- `self.k = v` on a plain instance: `k` reads `v`, every other name reads what it read. -/
def Stored (d' d : Dict) (k : String) (v : Val) : Prop :=
  d'.lookup k = some v ∧ ∀ k', k' ≠ k → d'.lookup k' = d.lookup k'

theorem dictSet_stored (d : Dict) (k : String) (v : Val) : Stored (Codecs.dictSet d k v) d k v :=
  ⟨dictSet_lookupS d k v, fun _ h => dictSet_lookup_ne d k _ v h⟩

/-- `bool(v)` of the values whose truth needs no hook. -/
def builtinTruth : Val → Option Bool
  | .none => some false
  | .int n => some (n != 0)
  | .str s | .bytes s | .bytearray s => some !s.isEmpty
  | .tuple _ items true => some !items.isEmpty
  | _ => none

theorem truthV_builtin {σ : Type} (H : Hooks σ) (v : Val) (t : Bool) (h : builtinTruth v = some t)
    (s : σ) : truthV H v s = (s, .ok t) := by
  cases v with
  | tuple i items ex =>
    cases ex <;> simp [builtinTruth] at h
    have : t = !items.isEmpty := by cases t <;> simp_all
    subst this; rfl
  | obj => simp [builtinTruth] at h
  | none => simp [builtinTruth] at h; subst h; rfl
  | int n => simp [builtinTruth] at h; subst h; rfl
  | str x | bytes x | bytearray x =>
    simp [builtinTruth] at h
    have : t = !x.isEmpty := by cases t <;> simp_all
    subst this; rfl

theorem truthV_hook {σ : Type} (H : Hooks σ) (v : Val) (h : builtinTruth v = none) :
    truthV H v = H.truth v := by
  cases v with
  | tuple i items ex => cases ex <;> simp [builtinTruth] at h; rfl
  | obj => rfl
  | _ => simp [builtinTruth] at h

/-! ## IncrementalEncoder and BufferedIncrementalEncoder -/

/-- **The encoder state protocol.** For every instance, world and `__dict__`:
`IncrementalEncoder.__init__(errors)` stores `errors`, then `buffer = ""` (on a fresh instance the
`__dict__` is exactly `{'errors': errors, 'buffer': ''}`), and `BufferedIncrementalEncoder.__init__`
leaves the same; `reset` stores `buffer = ""` and touches nothing else; `getstate` is
`self.buffer or 0`: a missing buffer raises `AttributeError`, a builtin buffer gives itself when
true and `0` when false, and a user object's `__bool__` decides (its exception propagates);
`setstate(state)` stores `state` when it is true and `""` otherwise, by the same test. After
`__init__` or `reset`, `getstate()` is `0`; and for every `str` buffer, `setstate(getstate())`
leaves the buffer as it was (the docstring: "state must have been returned by getstate()").
Nothing raises except through the buffer read and `__bool__`. -/
def IncEncStateSpec : Prop :=
  ∀ (σ : Type) (I : Inst) (H : Hooks (St σ)) (errors : Val) (d : Dict) (w : σ),
    -- IncrementalEncoder.__init__, codecs.py:189-198
    (incEncInit errors ([], w) = (([("errors", errors), ("buffer", .str [])], w), .ok ())) ∧
    (∃ d', incEncInit errors (d, w) = ((d', w), .ok ()) ∧ d'.lookup "errors" = some errors ∧
      Stored d' (Codecs.dictSet d "errors" errors) "buffer" (.str [])) ∧
    -- BufferedIncrementalEncoder.__init__, codecs.py:229-232
    (bufEncInit errors (d, w) = incEncInit errors (d, w)) ∧
    -- reset, codecs.py:247-249
    (bufEncReset (d, w) = ((Codecs.dictSet d "buffer" (.str []), w), .ok ())) ∧
    -- getstate, codecs.py:251-252
    (instRead d I.clsAttr "buffer" = none →
      bufEncGetstate I H (d, w) = ((d, w), .error (attrMissing I.tp "buffer"))) ∧
    (∀ b t, instRead d I.clsAttr "buffer" = some b → builtinTruth b = some t →
      bufEncGetstate I H (d, w) = ((d, w), .ok (if t then b else .int 0))) ∧
    (∀ b s1 r, instRead d I.clsAttr "buffer" = some b → builtinTruth b = none → H.truth b (d, w) = (s1, r) →
      bufEncGetstate I H (d, w) = (s1, r.map fun t => if t then b else .int 0)) ∧
    -- setstate, codecs.py:254-255
    (∀ st t, builtinTruth st = some t →
      bufEncSetstate H st (d, w) = ((Codecs.dictSet d "buffer" (if t then st else .str []), w), .ok ())) ∧
    (∀ st s1 t, builtinTruth st = none → H.truth st (d, w) = (s1, .ok t) →
      bufEncSetstate H st (d, w) = ((Codecs.dictSet s1.1 "buffer" (if t then st else .str []), s1.2), .ok ())) ∧
    (∀ st s1 e, builtinTruth st = none → H.truth st (d, w) = (s1, .error e) →
      bufEncSetstate H st (d, w) = (s1, .error e)) ∧
    -- the initial state, and the round trip
    (∀ s1, (bufEncInit errors (d, w)).1 = s1 ∨ (bufEncReset (d, w)).1 = s1 →
      bufEncGetstate I H s1 = (s1, .ok (.int 0))) ∧
    (∀ b, d.lookup "buffer" = some (.str b) → ∃ st d',
      bufEncGetstate I H (d, w) = ((d, w), .ok st) ∧ bufEncSetstate H st (d, w) = ((d', w), .ok ()) ∧
      Stored d' d "buffer" (.str b))

theorem getA_some {σ : Type} (I : Inst) (n : String) (s : St σ) (v : Val)
    (h : instRead s.1 I.clsAttr n = some v) : getA I n s = (s, .ok v) := by
  rw [getA_eq, h]

theorem getA_none {σ : Type} (I : Inst) (n : String) (s : St σ)
    (h : instRead s.1 I.clsAttr n = none) : getA I n s = (s, .error (attrMissing I.tp n)) := by
  rw [getA_eq, h]

theorem instRead_dict (d : Dict) (cls : String → Option Val) (n : String) (v : Val)
    (h : d.lookup n = some v) : instRead d cls n = some v := by
  simp [instRead, h]

theorem incEncStateSpec_proven : IncEncStateSpec := by
  intro σ I H errors d w
  have hinit : incEncInit errors (d, w) =
      ((Codecs.dictSet (Codecs.dictSet d "errors" errors) "buffer" (.str []), w), .ok ()) := rfl
  have hreset : bufEncReset (d, w) = ((Codecs.dictSet d "buffer" (.str []), w), .ok ()) := rfl
  refine ⟨by simp [incEncInit, setA, Codecs.dictSet, PyS.bind'], ⟨_, hinit, ?_, dictSet_stored _ _ _⟩,
    ?_, hreset, fun h => ?_, fun b t hb ht => ?_, fun b s1 r hb ht hr => ?_, fun st t ht => ?_,
    fun st s1 t ht hr => ?_, fun st s1 e ht hr => ?_, fun s1 hs => ?_, fun b hb => ?_⟩
  · rw [dictSet_lookup_ne _ _ _ _ (by decide)]; exact dictSet_lookupS _ _ _
  · show ((Codecs.dictSet (Codecs.dictSet (Codecs.dictSet d "errors" errors) "buffer" (.str [])) "buffer"
      (.str []), w), Except.ok ()) = _
    rw [dictSet_idem, hinit]
  · simp [bufEncGetstate, PyS.bind', getA_none I "buffer" (d, w) h]
  · simp [bufEncGetstate, PyS.bind', getA_some I "buffer" (d, w) b hb, truthV_builtin H b t ht]
    cases t <;> rfl
  · simp only [bufEncGetstate, PyS.bind_eq, PyS.bind', getA_some I "buffer" (d, w) b hb,
      truthV_hook H b ht, hr]
    cases r with
    | error e => rfl
    | ok t => cases t <;> rfl
  · simp only [bufEncSetstate, PyS.bind_eq, PyS.bind', truthV_builtin H st t ht]
    cases t <;> rfl
  · simp only [bufEncSetstate, PyS.bind_eq, PyS.bind', truthV_hook H st ht, hr]
    cases t <;> rfl
  · simp only [bufEncSetstate, PyS.bind_eq, PyS.bind', truthV_hook H st ht, hr]
  · have hl : s1.1.lookup "buffer" = some (.str []) := by
      rcases hs with hs | hs
      · rw [← hs]
        show (Codecs.dictSet (Codecs.dictSet (Codecs.dictSet d "errors" errors) "buffer" (.str [])) "buffer"
          (.str [])).lookup "buffer" = _
        exact dictSet_lookupS _ _ _
      · rw [← hs, hreset]; exact dictSet_lookupS _ _ _
    simp [bufEncGetstate, PyS.bind', PyS.pure', getA_some I "buffer" s1 _ (instRead_dict _ _ _ _ hl),
      truthV_builtin H (.str []) false rfl]
  · have hr : instRead d I.clsAttr "buffer" = some (.str b) := instRead_dict _ _ _ _ hb
    cases b with
    | nil =>
      refine ⟨.int 0, _, ?_, ?_, dictSet_stored d "buffer" (.str [])⟩
      · simp [bufEncGetstate, PyS.bind', PyS.pure', getA_some I "buffer" (d, w) _ hr, truthV_builtin H (.str []) false rfl]
      · simp [bufEncSetstate, PyS.bind', truthV_builtin H (.int 0) false rfl]; rfl
    | cons c cs =>
      refine ⟨.str (c :: cs), _, ?_, ?_, dictSet_stored d "buffer" (.str (c :: cs))⟩
      · simp [bufEncGetstate, PyS.bind', PyS.pure', getA_some I "buffer" (d, w) _ hr,
          truthV_builtin H (.str (c :: cs)) true rfl]
      · simp [bufEncSetstate, PyS.bind', truthV_builtin H (.str (c :: cs)) true rfl]; rfl

/-! ## IncrementalDecoder and BufferedIncrementalDecoder -/

/-- `v[0]` of the values that need no hook. -/
def builtinItem0 : Val → Option (Py Val)
  | .str (c :: _) => some (.ok (.str [c]))
  | .str [] => some (.error (.indexError "string index out of range"))
  | .bytes (c :: _) | .bytearray (c :: _) => some (.ok (.int c))
  | .bytes [] => some (.error (.indexError "index out of range"))
  | .bytearray [] => some (.error (.indexError "bytearray index out of range"))
  | .tuple _ (x :: _) true => some (.ok x)
  | .tuple _ [] true => some (.error (.indexError "tuple index out of range"))
  | .none => some (.error (.typeError "'NoneType' object is not subscriptable"))
  | .int _ => some (.error (.typeError "'int' object is not subscriptable"))
  | _ => none

theorem item0_builtin {σ : Type} (H : Hooks σ) (v : Val) (r : Py Val) (h : builtinItem0 v = some r)
    (s : σ) : item0 H v s = (s, r) := by
  cases v with
  | str x => cases x <;> simp [builtinItem0] at h <;> subst h <;> rfl
  | bytes x => cases x <;> simp [builtinItem0] at h <;> subst h <;> rfl
  | bytearray x => cases x <;> simp [builtinItem0] at h <;> subst h <;> rfl
  | tuple i items ex => cases ex <;> cases items <;> simp [builtinItem0] at h <;> subst h <;> rfl
  | obj => simp [builtinItem0] at h
  | _ => simp [builtinItem0] at h <;> subst h <;> rfl

theorem item0_hook {σ : Type} (H : Hooks σ) (v : Val) (h : builtinItem0 v = none) :
    item0 H v = H.item0 v := by
  cases v with
  | str x => cases x <;> simp [builtinItem0] at h
  | bytes x => cases x <;> simp [builtinItem0] at h
  | bytearray x => cases x <;> simp [builtinItem0] at h
  | tuple i items ex => cases ex <;> cases items <;> simp [builtinItem0] at h <;> rfl
  | obj => rfl
  | _ => simp [builtinItem0] at h

/-- **The decoder state protocol.** For every instance, world and `__dict__`:
`IncrementalDecoder.__init__(errors)` stores only `errors` (no buffer);
`BufferedIncrementalDecoder.__init__` stores `errors`, then `buffer = b""` (exactly
`{'errors': errors, 'buffer': b''}` on a fresh instance); `reset` stores `buffer = b""`;
`getstate` reads the buffer (a missing one raises `AttributeError`) and returns the new tuple
`(buffer, 0)`, changing nothing; `setstate(state)` stores `state[0]`: the first item of a tuple,
the first character of a `str`, the first byte of a `bytes`, the `IndexError` or `TypeError`
`state[0]` raises for an empty or unsubscriptable state (nothing stored), or what a user object's
`__getitem__` gives or raises. The docstrings' contract holds: after `__init__` and after
`reset`, `getstate()` is `(b"", 0)`; `setstate((b"", 0))` has the effect of `reset()`; and for
every buffer, `setstate(getstate())` leaves the buffer as it was. -/
def IncDecStateSpec : Prop :=
  ∀ (σ : Type) (I : Inst) (H : Hooks (St σ)) (errors : Val) (d : Dict) (w : σ) (fid : Nat),
    -- IncrementalDecoder.__init__, codecs.py:263-271
    (incDecInit errors (d, w) = ((Codecs.dictSet d "errors" errors, w), .ok ())) ∧
    -- BufferedIncrementalDecoder.__init__, codecs.py:312-315
    (bufDecInit errors ([], w) = (([("errors", errors), ("buffer", .bytes [])], w), .ok ())) ∧
    (bufDecInit errors (d, w) =
      ((Codecs.dictSet (Codecs.dictSet d "errors" errors) "buffer" (.bytes []), w), .ok ())) ∧
    -- reset, codecs.py:330-332
    (bufDecReset (d, w) = ((Codecs.dictSet d "buffer" (.bytes []), w), .ok ())) ∧
    -- getstate, codecs.py:334-336
    (instRead d I.clsAttr "buffer" = none →
      bufDecGetstate I fid (d, w) = ((d, w), .error (attrMissing I.tp "buffer"))) ∧
    (∀ b, instRead d I.clsAttr "buffer" = some b →
      bufDecGetstate I fid (d, w) = ((d, w), .ok (.tuple fid [b, .int 0] true))) ∧
    -- setstate, codecs.py:338-340
    (∀ st x, builtinItem0 st = some (.ok x) →
      bufDecSetstate H st (d, w) = ((Codecs.dictSet d "buffer" x, w), .ok ())) ∧
    (∀ st e, builtinItem0 st = some (.error e) → bufDecSetstate H st (d, w) = ((d, w), .error e)) ∧
    (∀ st s1 x, builtinItem0 st = none → H.item0 st (d, w) = (s1, .ok x) →
      bufDecSetstate H st (d, w) = ((Codecs.dictSet s1.1 "buffer" x, s1.2), .ok ())) ∧
    (∀ st s1 e, builtinItem0 st = none → H.item0 st (d, w) = (s1, .error e) →
      bufDecSetstate H st (d, w) = (s1, .error e)) ∧
    -- the contract of the docstrings, codecs.py:284-304
    (∀ s1, (bufDecInit errors (d, w)).1 = s1 ∨ (bufDecReset (d, w)).1 = s1 →
      bufDecGetstate I fid s1 = (s1, .ok (.tuple fid [.bytes [], .int 0] true))) ∧
    (∀ i, bufDecSetstate H (.tuple i [.bytes [], .int 0] true) (d, w) = bufDecReset (d, w)) ∧
    (∀ b, instRead d I.clsAttr "buffer" = some b → ∃ d',
      bufDecSetstate H (.tuple fid [b, .int 0] true) (d, w) = ((d', w), .ok ()) ∧
      Stored d' d "buffer" b)

theorem incDecStateSpec_proven : IncDecStateSpec := by
  intro σ I H errors d w fid
  have hinit : bufDecInit errors (d, w) =
      ((Codecs.dictSet (Codecs.dictSet d "errors" errors) "buffer" (.bytes []), w), .ok ()) := rfl
  have hreset : bufDecReset (d, w) = ((Codecs.dictSet d "buffer" (.bytes []), w), .ok ()) := rfl
  refine ⟨rfl, by simp [bufDecInit, incDecInit, setA, Codecs.dictSet, PyS.bind'], hinit, hreset,
    fun h => ?_, fun b hb => ?_, fun st x hx => ?_, fun st e he => ?_, fun st s1 x hx hr => ?_,
    fun st s1 e hx hr => ?_, fun s1 hs => ?_, fun i => rfl, fun b hb => ?_⟩
  · simp [bufDecGetstate, PyS.bind', getA_none I "buffer" (d, w) h]
  · simp [bufDecGetstate, PyS.bind', PyS.pure', getA_some I "buffer" (d, w) b hb]
  · simp [bufDecSetstate, PyS.bind', item0_builtin H st _ hx]; rfl
  · simp [bufDecSetstate, PyS.bind', item0_builtin H st _ he]
  · simp only [bufDecSetstate, PyS.bind_eq, PyS.bind', item0_hook H st hx, hr]; rfl
  · simp only [bufDecSetstate, PyS.bind_eq, PyS.bind', item0_hook H st hx, hr]
  · have hl : s1.1.lookup "buffer" = some (.bytes []) := by
      rcases hs with hs | hs
      · rw [← hs, hinit]; exact dictSet_lookupS _ _ _
      · rw [← hs, hreset]; exact dictSet_lookupS _ _ _
    simp [bufDecGetstate, PyS.bind', PyS.pure', getA_some I "buffer" s1 _ (instRead_dict _ _ _ _ hl)]
  · exact ⟨_, by simp [bufDecSetstate, PyS.bind', item0_builtin H (.tuple fid [b, .int 0] true) (.ok b) rfl]; rfl,
      dictSet_stored d "buffer" b⟩

end PyLean.UnicodeObj.CodecsPy
