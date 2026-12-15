import PyLean.TextLibs.ReModuleFns

/-! `_compile_template`, `Lib/re/__init__.py:376-379`, and `_compiler.isstring`, `Lib/re/_compiler.py:587-588`. -/

namespace PyLean.TextLibs.Re.Mod

open PyLean PyLean.TextLibs.Re PyLean.CoreLibs.Functools

/-- `_compile_template(pattern, repl)`, called with two positional arguments, from a cache state that
holds the `lru_cache` invariant (the dict and the linked list hold the same keys, once each). An
unhashable `repl` raises `unhashable type` before anything else. A key already cached (the pattern
compares as `pattern_richcompare` does) returns the same template object, which becomes the most
recent, and counts a hit. Otherwise it counts a miss and runs the body
`_sre.template(pattern, _parser.parse_template(repl, pattern))` (a `str` repl is parsed as text, a
bytes-like one as latin-1, anything else is the `TypeError` of `Tokenizer`), whose exception propagates
uncached; its new template object is stored as the most recent, the least recent going when 512 are
held. -/
def TemplateLaw : Prop :=
  (∀ id p s, templateBody id p (.str s) = (parseTemplate true s p.groups p.groupindex).bind (sreTemplate id)) ∧
  (∀ id p s, templateBody id p (.bytes s) = (parseTemplate false s p.groups p.groupindex).bind (sreTemplate id)) ∧
  (∀ id p c, templateBody id p (.unhashable c) =
    .error (.typeError s!"decoding to str: need a bytes-like object, {c} found")) ∧
  (∀ id p c, templateBody id p (.obj c) =
    .error (.typeError s!"decoding to str: need a bytes-like object, {c} found")) ∧
  (∀ id items, items.length % 2 = 1 → sreTemplate id items = .ok ⟨id, items⟩) ∧
  (∀ id items, items.length % 2 = 0 → sreTemplate id items = .error (.typeError "invalid template")) ∧
  ∀ (st : St) (p : Pat) (r : RArg),
    st.tpl.cache = st.tpl.links.map Prod.fst → st.tpl.cache.Nodup →
    let k := tkeyOf p r
    (∀ c, r = .unhashable c →
      compileTemplate st p r = (.error (.typeError s!"unhashable type: '{c}'"), st)) ∧
    ((∀ c, r ≠ .unhashable c) →
      (∀ t, st.tpl.links.lookup k = some t →
        compileTemplate st p r = (.ok t, { st with tpl := { st.tpl with
          links := dropLastP (fun q => decide (q.1 = k)) st.tpl.links ++ [(k, t)],
          hits := st.tpl.hits + 1 } })) ∧
      (st.tpl.links.lookup k = none →
        (∀ e, templateBody st.tnext p r = .error e →
          compileTemplate st p r = (.error e, { st with tpl := { st.tpl with misses := st.tpl.misses + 1 } })) ∧
        (∀ t, templateBody st.tnext p r = .ok t →
          (st.tpl.cache.length < 512 →
            compileTemplate st p r = (.ok t, { st with tnext := st.tnext + 1, tpl :=
              ⟨st.tpl.links ++ [(k, t)], st.tpl.cache ++ [k], st.tpl.hits, st.tpl.misses + 1⟩ })) ∧
          (∀ old rest, st.tpl.cache.length ≥ 512 → st.tpl.links = old :: rest →
            compileTemplate st p r = (.ok t, { st with tnext := st.tnext + 1, tpl :=
              ⟨rest ++ [(k, t)], st.tpl.cache.erase old.1 ++ [k], st.tpl.hits, st.tpl.misses + 1⟩ })))))

theorem templateLaw_proven : TemplateLaw := by
  refine ⟨fun id p s => rfl, fun id p s => rfl, fun id p c => rfl, fun id p c => rfl,
    fun id items h => ?_, fun id items h => ?_, ?_⟩
  · unfold sreTemplate
    rw [if_neg (by omega)]
  · unfold sreTemplate
    rw [if_pos (by omega)]
  intro st p r hinv hnd k
  refine ⟨fun c hc => ?_, fun hnu => ⟨fun t ht => ?_, fun hn => ⟨fun e he => ?_, fun t ht => ⟨fun hlt => ?_, fun old rest hge hl => ?_⟩⟩⟩⟩
  · subst hc
    simp [compileTemplate, callC, tkeyOf, tkeyErr]
  · have hk : tkeyErr k = none := by
      cases r with
      | unhashable c => exact absurd rfl (hnu c)
      | _ => rfl
    simp only [compileTemplate, callC]
    rw [show tkeyOf p r = k from rfl, hk]
    simp [ht]
  · have hk : tkeyErr k = none := by
      cases r with
      | unhashable c => exact absurd rfl (hnu c)
      | _ => rfl
    simp only [compileTemplate, callC]
    rw [show tkeyOf p r = k from rfl, hk]
    simp only [hn, he, progOf, runC]
    rfl
  · have hk : tkeyErr k = none := by
      cases r with
      | unhashable c => exact absurd rfl (hnu c)
      | _ => rfl
    have hlt' : st.tpl.cache.length < 512 ∨ st.tpl.links.isEmpty = true := Or.inl hlt
    simp only [compileTemplate, callC]
    rw [show tkeyOf p r = k from rfl, hk]
    simp only [hn, ht, progOf, runC, hk, if_pos hlt']
    simp
  · have hk : tkeyErr k = none := by
      cases r with
      | unhashable c => exact absurd rfl (hnu c)
      | _ => rfl
    have hnot : ¬(st.tpl.cache.length < 512 ∨ st.tpl.links.isEmpty = true) := by
      rw [hl]; simp; omega
    have hmem : old.1 ∈ st.tpl.cache := by rw [hinv, hl]; simp
    have hn' : List.lookup k (old :: rest) = none := hl ▸ hn
    simp only [compileTemplate, callC]
    rw [show tkeyOf p r = k from rfl, hk]
    simp only [hl] at hnot ⊢
    simp only [hn', ht, progOf, runC, hk, if_neg hnot, hmem]
    simp

/-- `typed=False` is observable and the model keeps it: a `str` subclass replacement and an equal `str`
are one key (`RArg` has no class), so the second call is a hit. On 3.15.2, with `class S(str)`, `p =
re.compile('a')`, `re.purge()`, `re._compile_template(p, S(r'\0'))` then `re._compile_template(p,
r'\0')` return the same object and `cache_info()` is `hits=1, misses=1`; under `typed=True` the second
call would be a miss. -/
theorem template_untyped_witness :
    let p : Pat := default
    let st1 := (compileTemplate (St.init 0 0) p (.str [92, 48])).2
    let st2 := (compileTemplate st1 p (.str [92, 48])).2
    st1.tpl.hits = 0 ∧ st1.tpl.misses = 1 ∧ st2.tpl.hits = 1 ∧ st2.tpl.misses = 1 ∧
      st2.tnext = 1 := by
  decide +kernel

/-- A flags object whose `__eq__` raises, under a hash that matches a cached key: on 3.15.2, with
`class F: __hash__ = lambda s: hash(0); __eq__` raising `RuntimeError('eq')`, `re.purge();
re.compile('a'); re.compile('a', F())` raises `RuntimeError('eq')` from the `_cache2` lookup; with
`KeyError('eqk')` instead, `except KeyError` swallows it there and the `_cache.pop` lookup raises it
again. -/
theorem compile_eq_raises_witness :
    let F : FObj := ⟨7, "F", .ok 0, .ok true, .ok false⟩
    let E (e : PyExc) : Env :=
      ⟨fun _ _ => .ok default, fun _ _ => .error e, fun s fh => (s.s.length : Int) * 1000 + fh,
        fun v => v, fun e => e.className == "KeyError", fun _ => false⟩
    let run (e : PyExc) : Bool :=
      let st1 := (compileM (E e) (St.init 0 0) (.str "str" [97]) (.int 0)).2
      match (compileM (E e) st1 (.str "str" [97]) (.obj F)).1 with
      | .error e' => decide (e' = e) && st1.c1.used == 1 && st1.c2.used == 1
      | .ok _ => false
    run (.named "RuntimeError" "eq") = true ∧ run (.keyError "'eqk'") = true := by
  decide +kernel

/-- `_compiler.isstring(obj)`, `Lib/re/_compiler.py:587-588`: true exactly for instances of `str` and
`bytes` (subclasses included), and it is what makes `_compile` refuse every argument that is neither a
string nor a compiled pattern. -/
def IsstringLaw : Prop :=
  (∀ a, isstring a = true ↔ (∃ c s, a = .str c s) ∨ (∃ c s, a = .bytes c s)) ∧
  ∀ (E : Env) (st : St) (c : String) (flags : FArg) (fh : Int),
    fhashV E (flagsValue flags) = .ok fh →
    compileM E st (.obj c none) flags = (.error (.typeError "first argument must be string or compiled pattern"), st)

theorem isstringLaw_proven : IsstringLaw := by
  refine ⟨fun a => ?_, fun E st c flags fh hf => ?_⟩
  · cases a <;> simp [isstring]
  · have hk : keyHash E (.obj c none) (flagsValue flags) = .ok none := by simp [keyHash, phash, hf]
    have hp : popD E (.ok none) st.c1 = .ok (none, st.c1) := by
      unfold popD; split <;> rfl
    simp only [compileM, hk, getD, compileMiss, hp, isstring]
    rfl

end PyLean.TextLibs.Re.Mod
