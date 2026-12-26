import PyLean.JsonMod.DecObjSpec
import PyLean.JsonMod.DecSteps
import PyLean.LongObj.PylongStr

/-!
What comes out of the bodies of `DecObj.lean`: positions of real documents, the `StopIteration` without a value, an
instance or a decoder with plain attributes, the call `JSONDecoder(...)`, the values of `_CONSTANTS`, `dict(pairs)`, and
that the loops end.
-/

namespace PyLean.JsonMod.DecObj

open PyLean PyLean.JsonMod PyLean.LongObj PyLean.Binary64

/-! ### `'%d'` of an int -/

/-- `'%d' % v` at the digit limit `lim`: `_PyLong_FormatWriter`, Objects/longobject.c. -/
def decText (lim : Nat) (v : Int) : Py PStr :=
  match longToDecimalString lim (Long.ofInt v) with
  | .ok t => .ok (t.map Char.toNat)
  | .error e => .error e

/-- The decimal digits of `v`, with `-` when it is negative. -/
def dec (v : Int) : PStr := (decStr v).map Char.toNat

theorem decText_small {lim : Nat} (hl : ValidLimit lim) {v : Int} (hv : v.natAbs < 10 ^ 20) : decText lim v = .ok (dec v) := by
  have h20 : numDigits v ≤ 20 := numDigits_lt_of_lt (by decide) hv
  have hlim : lim = 0 ∨ 640 ≤ lim := hl
  rw [decText, longToDecimalString_eq hl]
  by_cases h1 : sizeOf' v ≤ 1000
  · rw [ite_eq_left h1, ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right h1, ite_eq_right]
    · rfl
    · rintro ⟨h2, h3⟩
      have := precheck_digits (v := v) (by omega) h2 h3
      omega

section
variable {σ O α β : Type}

theorem percentD_int (W : JWorld σ O) (n : Nat) (i : Int) : percentD W n (W.int i) = lift (W.decInt i) := by
  simp only [percentD, W.int_int]

theorem notNone_int (W : JWorld σ O) (i : Int) : W.isNone (W.int i) = false := by
  cases h : W.isNone (W.int i)
  · rfl
  · have := W.none_int _ h; rw [W.int_int] at this; cases this

/-- `JSONDecodeError(msg, doc, pos)` for a `str` message and an int position, at every digit limit the interpreter
accepts: with `n` the end of the slice `doc[:pos]`, `lineno` is 1 and the newlines in it, `colno` is `pos - j` for its
last newline `j` (`pos + 1` without one), and the text is `msg: line lineno column colno (char pos)`. Nothing runs and
nothing fails. `doc` has the length of a `str`, and `pos` is within `2**64`, as every position in a `str` is. -/
def JdeText : Prop :=
  ∀ (σ O : Type) (W : JWorld σ O) (lim : Nat) (msg doc : PStr) (pos : Int) (st : σ), ValidLimit lim → W.decInt = decText lim →
    (doc.length : Int) ≤ ssizeMax → pos.natAbs ≤ 2 ^ 64 →
    ∃ j, LastNl (doc.take (upto doc (some pos))) j ∧
      let lineno : Int := 1 + (doc.take (upto doc (some pos))).count 10
      jdeCompute W (W.text msg) doc (W.int pos) st = (.ok (lineno, W.int (pos - j), msg ++ cs ": line " ++ dec lineno ++
        cs " column " ++ dec (pos - j) ++ cs " (char " ++ dec pos ++ cs ")"), st)

theorem lastNl_bounds {t : PStr} {j : Int} (h : LastNl t j) : -1 ≤ j ∧ j < t.length := by
  rcases h with ⟨h, -⟩ | ⟨i, h, h2, -⟩
  · omega
  · have := (List.getElem?_eq_some_iff.mp h2).1; omega

theorem jdeText_proven : JdeText := by
  intro σ O W lim msg doc pos st hl hd hlen hp
  refine ⟨_, rfindTo_last doc (some pos), ?_⟩
  have hb := lastNl_bounds (rfindTo_last doc (some pos))
  have hm : ssizeMax = 2 ^ 63 - 1 := rfl
  have ht : (doc.take (upto doc (some pos))).length ≤ doc.length := by rw [List.length_take]; omega
  have hc : (doc.take (upto doc (some pos))).count 10 ≤ doc.length := Nat.le_trans List.count_le_length ht
  have e1 := decText_small hl (v := 1 + ((doc.take (upto doc (some pos))).count 10 : Nat)) (by omega)
  have e2 := decText_small hl (v := pos - rfindTo doc (some pos)) (by omega)
  have e3 := decText_small hl (v := pos) (by omega)
  have hn := notNone_int W pos
  simp only [jdeCompute, sliceEnd, hn, W.int_int, Bool.false_eq_true, ite_false, pure_bind', subInt, percentD_int, hd,
    countTo_eq, e1, e2, e3, lift, bind_run, pure_run, W.str_text]

/-- A `StopIteration` without a value: `JSONDecodeError(msg, doc, None)` raises the `TypeError` of :33, whatever the
message and the document, and runs nothing. -/
theorem raiseJde_none (W : JWorld σ O) (msg : String) (doc : PStr) (b : Bool) (st : σ) :
    (raiseJde W msg doc W.none b : JM σ O α) st =
      (.error (.py (.typeError "unsupported operand type(s) for -: 'NoneType' and 'int'")), st) := by
  simp only [raiseJde, jdeCompute, sliceEnd, W.none_none, ite_true, pure_bind', subInt, W.none_int _ W.none_none]; rfl

/-- What `except StopIteration as err` makes of a `StopIteration` that `scan_once` lets out, in `raw_decode`, `JSONObject`
and `JSONArray`: without a value (`None`) the `TypeError` of `None - int`, not a `JSONDecodeError`; with an int `p` the
`JSONDecodeError("Expecting value", s, p)`. -/
def StopLaw : Prop :=
  ∀ (σ O : Type) (W : JWorld σ O) (s : PStr) (st st' : σ),
    (∀ (self : O) (idx : Option O) (v : O), (do
        let m ← W.getattr self "scan_once"
        let r ← W.call m [W.text s, idx.getD (W.int 0)] []
        W.unpack2 r : JM σ O (O × O)) st = (.error (.stop v), st') →
      (v = W.none → rawDecode W self s idx st =
        (.error (.py (.typeError "unsupported operand type(s) for -: 'NoneType' and 'int'")), st')) ∧
      Raises W "Expecting value" s v true st' (rawDecode W self s idx st)) ∧
    (∀ (scan hook : O) (fuel : Nat) (e : Int) (vs : List O) (v : O),
      W.call scan [W.text s, W.int e] [] st = (.error (.stop v), st') →
      (v = W.none → arrLoop W s scan hook (fuel + 1) e vs st =
        (.error (.py (.typeError "unsupported operand type(s) for -: 'NoneType' and 'int'")), st')) ∧
      Raises W "Expecting value" s v true st' (arrLoop W s scan hook (fuel + 1) e vs st)) ∧
    ∀ (strict scan ohook phook : O) (fuel : Nat) (e e' : Int) (key : PStr) (ps : List (PStr × O)) (v : O) (s0 s1 : σ),
      W.scanstring s e strict s0 = (.ok (key, e'), s1) → (∃ i, objColon W s e' s1 = (.ok i, st) ∧
        W.call scan [W.text s, W.int i] [] st = (.error (.stop v), st')) →
      (v = W.none → objLoop W s strict scan ohook phook (fuel + 1) e ps s0 =
        (.error (.py (.typeError "unsupported operand type(s) for -: 'NoneType' and 'int'")), st')) ∧
      Raises W "Expecting value" s v true st' (objLoop W s strict scan ohook phook (fuel + 1) e ps s0)

theorem scanValue_stop {W : JWorld σ O} {s : PStr} {scan v : O} {e : Int} {st st' : σ}
    (h : W.call scan [W.text s, W.int e] [] st = (.error (.stop v), st')) :
    scanValue W s scan e st = raiseJde W "Expecting value" s v true st' := by
  simp only [scanValue, tryStop, bind_run, h]

theorem err_bind {m : JM σ O α} {f : α → JM σ O β} {st st' : σ} {e : Exn O} (h : m st = (.error e, st')) :
    (m >>= f) st = (.error e, st') := by rw [bind_run, h]

theorem ok_bind {m : JM σ O α} {f : α → JM σ O β} {st st' : σ} {a : α} (h : m st = (.ok a, st')) :
    (m >>= f) st = f a st' := by rw [bind_run, h]

theorem congr_bind {m m' : JM σ O α} {f : α → JM σ O β} {st st' : σ} (h : m st = m' st') :
    (m >>= f) st = (m' >>= f) st' := by rw [bind_run, bind_run, h]

theorem stopLaw_proven : StopLaw := by
  intro σ O W s st st'
  refine ⟨fun self idx v h => ?_, fun scan hook fuel e vs v h => ?_,
    fun strict scan ohook phook fuel e e' key ps v s0 s1 h0 ⟨i, h1, h⟩ => ?_⟩
  · have hr : rawDecode W self s idx st = raiseJde W "Expecting value" s v true st' := by
      simp only [rawDecode, tryStop, h]
    exact ⟨fun hv => by rw [hr, hv, raiseJde_none], raises_step hr⟩
  · have hr : arrLoop W s scan hook (fuel + 1) e vs st = raiseJde W "Expecting value" s v true st' := by
      rw [arrLoop_succ, congr_bind (scanValue_stop h), raiseJde_bind]
    exact ⟨fun hv => by rw [hr, hv, raiseJde_none], raises_step hr⟩
  · have hr : objLoop W s strict scan ohook phook (fuel + 1) e ps s0 = raiseJde W "Expecting value" s v true st' := by
      rw [objLoop_succ, ok_bind h0, ok_bind h1, congr_bind (scanValue_stop h), raiseJde_bind]
    exact ⟨fun hv => by rw [hr, hv, raiseJde_none], raises_step hr⟩

/-! ### An object with plain attributes -/

/-- `o` keeps what is stored in it and gives it back, `get` being its attributes: no `__setattr__`, `__getattribute__`
or property of a subclass changes this. -/
structure Plain (W : JWorld σ O) (o : O) (get : σ → String → Option O) : Prop where
  set : ∀ k v st, ∃ st', W.setattr o k v st = (.ok (), st') ∧ get st' = fun x => if x = k then some v else get st x
  read : ∀ k v st, get st k = some v → W.getattr o k st = (.ok v, st)

/-- Pickling: when `JSONDecodeError.__init__` of an instance of a class `cls`, `JSONDecodeError` or a subclass, with plain
attributes returns, `__reduce__` gives `cls` and the `msg`, `doc` and `pos` of the constructor, so `cls(msg, doc, pos)` is
the same error; `lineno` and `colno` are stored too. An attribute stored since then is the one that `__reduce__` gives. -/
def ReduceLaw : Prop :=
  ∀ (σ O : Type) (W : JWorld σ O) (self cls msg pos : O) (doc : PStr) (get : σ → String → Option O) (st st' : σ) (r : O),
    Plain W self get → (∀ t st, ∃ st', W.valueErrorInit self t st = (.ok (), st') ∧ get st' = get st) →
    (∀ st, get st "__class__" = some cls) →
    jdeInit W self msg doc pos st = (.ok r, st') →
    jdeReduce W self st' = (.ok (cls, msg, W.text doc, pos), st') ∧
    (∃ l c t s1, jdeCompute W msg doc pos st = (.ok (l, c, t), s1) ∧ get st' "lineno" = some (W.int l) ∧
      get st' "colno" = some c) ∧
    (∀ v s2, W.setattr self "msg" v st' = (.ok (), s2) → jdeReduce W self s2 = (.ok (cls, v, W.text doc, pos), s2)) ∧
    (∀ v s2, W.setattr self "doc" v st' = (.ok (), s2) → jdeReduce W self s2 = (.ok (cls, msg, v, pos), s2)) ∧
    ∀ v s2, W.setattr self "pos" v st' = (.ok (), s2) → jdeReduce W self s2 = (.ok (cls, msg, W.text doc, v), s2)

theorem reduce_get {W : JWorld σ O} {self c m d p : O} {get : σ → String → Option O} {st : σ} (hP : Plain W self get)
    (hc : get st "__class__" = some c) (hm : get st "msg" = some m) (hd : get st "doc" = some d) (hp : get st "pos" = some p) :
    jdeReduce W self st = (.ok (c, m, d, p), st) := by
  simp only [jdeReduce, bind_run, hP.read _ _ _ hc, hP.read _ _ _ hm, hP.read _ _ _ hd, hP.read _ _ _ hp]; rfl

theorem set_get {W : JWorld σ O} {self v : O} {k : String} {get : σ → String → Option O} {st st' : σ} (hP : Plain W self get)
    (h : W.setattr self k v st = (.ok (), st')) : get st' = fun x => if x = k then some v else get st x := by
  obtain ⟨s', h1, h2⟩ := hP.set k v st
  rw [h] at h1; cases h1; exact h2

theorem reduceLaw_proven : ReduceLaw := by
  intro σ O W self cls msg pos doc get st st' r hP hV hC h
  rcases hc : jdeCompute W msg doc pos st with ⟨e | ⟨l, c, t⟩, s1⟩
  · simp only [jdeInit, bind_run, hc] at h; cases h
  obtain ⟨s2, h2, g2⟩ := hV t s1
  obtain ⟨s3, h3, g3⟩ := hP.set "msg" msg s2
  obtain ⟨s4, h4, g4⟩ := hP.set "doc" (W.text doc) s3
  obtain ⟨s5, h5, g5⟩ := hP.set "pos" pos s4
  obtain ⟨s6, h6, g6⟩ := hP.set "lineno" (W.int l) s5
  obtain ⟨s7, h7, g7⟩ := hP.set "colno" c s6
  simp only [jdeInit, bind_run, hc, h2, h3, h4, h5, h6, h7, pure_run, Prod.mk.injEq, Except.ok.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have gm : get s7 "msg" = some msg := by simp [g7, g6, g5, g4, g3]
  have gd : get s7 "doc" = some (W.text doc) := by simp [g7, g6, g5, g4]
  have gp : get s7 "pos" = some pos := by simp [g7, g6, g5]
  refine ⟨reduce_get hP (hC _) gm gd gp, ⟨l, c, t, s1, rfl, by simp [g7, g6], by simp [g7]⟩, fun v s hs => ?_,
    fun v s hs => ?_, fun v s hs => ?_⟩ <;> have g := set_get hP hs <;>
    exact reduce_get hP (hC _) (by simp [g, gm]) (by simp [g, gd]) (by simp [g, gp])

/-- `JSONDecoder.__init__` on a decoder with plain attributes, where `bool()` of the three `parse_*` arguments answers and
`make_scanner` returns `sc`: every attribute afterwards. An argument given is there itself (`strict`, `object_hook`,
`object_pairs_hook` and `array_hook` whatever they are, `parse_float`, `parse_int` and `parse_constant` when true), and
one left out or false gives the default. -/
def DecoderInitLaw : Prop :=
  ∀ (σ O : Type) (W : JWorld σ O) (self sc : O) (a : InitArgs O) (get : σ → String → Option O) (tr : O → Bool) (st : σ),
    Plain W self get → (∀ o, o = a.parseFloat.getD W.none ∨ o = a.parseInt.getD W.none ∨ o = a.parseConstant.getD W.none →
      ∀ st, W.truth o st = (.ok (tr o), st)) → (∀ st, get (W.newDict st).2 = get st) →
    (∀ st, W.call (W.glob "scanner.make_scanner") [self] [] st = (.ok sc, st)) →
    ∃ st' memo, decoderInit W self a st = (.ok W.none, st') ∧
      get st' "object_hook" = some (a.objectHook.getD W.none) ∧
      get st' "object_pairs_hook" = some (a.objectPairsHook.getD W.none) ∧
      get st' "array_hook" = some (a.arrayHook.getD W.none) ∧
      get st' "strict" = some (a.strict.getD (W.glob "True")) ∧
      (∀ f, a.parseFloat = some f → get st' "parse_float" = some (if tr f then f else W.glob "float")) ∧
      (∀ f, a.parseInt = some f → get st' "parse_int" = some (if tr f then f else W.glob "int")) ∧
      (∀ f, a.parseConstant = some f →
        get st' "parse_constant" = some (if tr f then f else W.glob "_CONSTANTS.__getitem__")) ∧
      (a.parseFloat = none → get st' "parse_float" = some (W.glob "float")) ∧
      (a.parseInt = none → get st' "parse_int" = some (W.glob "int")) ∧
      (a.parseConstant = none → get st' "parse_constant" = some (W.glob "_CONSTANTS.__getitem__")) ∧
      get st' "parse_object" = some (W.glob "JSONObject") ∧ get st' "parse_array" = some (W.glob "JSONArray") ∧
      get st' "parse_string" = some (W.glob "scanstring") ∧ get st' "memo" = some memo ∧ get st' "scan_once" = some sc

theorem orElse_run {W : JWorld σ O} {o d : O} {b : Bool} {st : σ} (h : W.truth o st = (.ok b, st)) :
    orElse W o d st = (.ok (if b then o else d), st) := by
  simp only [orElse, bind_run, h]; rfl

theorem decoderInitLaw_proven : DecoderInitLaw := by
  intro σ O W self sc a get tr st hP hT hN hS
  have hn : (∃ x : O, x = W.none ∧ (a.parseFloat = none ∨ a.parseInt = none ∨ a.parseConstant = none)) → tr W.none = false := by
    rintro ⟨x, rfl, h⟩
    have := hT W.none (by rcases h with h | h | h <;> simp [h]) st
    rw [W.truth_none] at this; simpa using this.symm
  obtain ⟨s1, h1, g1⟩ := hP.set "object_hook" (a.objectHook.getD W.none) st
  have e1 := orElse_run (d := W.glob "float") (hT _ (Or.inl rfl) s1)
  obtain ⟨s2, h2, g2⟩ := hP.set "parse_float" (if tr (a.parseFloat.getD W.none) then a.parseFloat.getD W.none else W.glob "float") s1
  have e2 := orElse_run (d := W.glob "int") (hT _ (Or.inr (Or.inl rfl)) s2)
  obtain ⟨s3, h3, g3⟩ := hP.set "parse_int" (if tr (a.parseInt.getD W.none) then a.parseInt.getD W.none else W.glob "int") s2
  have e3 := orElse_run (d := W.glob "_CONSTANTS.__getitem__") (hT _ (Or.inr (Or.inr rfl)) s3)
  obtain ⟨s4, h4, g4⟩ := hP.set "parse_constant"
    (if tr (a.parseConstant.getD W.none) then a.parseConstant.getD W.none else W.glob "_CONSTANTS.__getitem__") s3
  obtain ⟨s5, h5, g5⟩ := hP.set "strict" (a.strict.getD (W.glob "True")) s4
  obtain ⟨s6, h6, g6⟩ := hP.set "object_pairs_hook" (a.objectPairsHook.getD W.none) s5
  obtain ⟨s7, h7, g7⟩ := hP.set "array_hook" (a.arrayHook.getD W.none) s6
  obtain ⟨s8, h8, g8⟩ := hP.set "parse_object" (W.glob "JSONObject") s7
  obtain ⟨s9, h9, g9⟩ := hP.set "parse_array" (W.glob "JSONArray") s8
  obtain ⟨s10, h10, g10⟩ := hP.set "parse_string" (W.glob "scanstring") s9
  obtain ⟨s11, h11, g11⟩ := hP.set "memo" (W.newDict s10).1 (W.newDict s10).2
  obtain ⟨s12, h12, g12⟩ := hP.set "scan_once" sc s11
  rw [hN] at g11
  refine ⟨s12, (W.newDict s10).1, ?_, ?_⟩
  · rw [decoderInit, ok_bind h1, ok_bind e1, ok_bind h2, ok_bind e2, ok_bind h3, ok_bind e3, ok_bind h4, ok_bind h5,
      ok_bind h6, ok_bind h7, ok_bind h8, ok_bind h9, ok_bind h10,
      ok_bind (m := (fun s => (.ok (W.newDict s).1, (W.newDict s).2) : JM σ O O)) (st := s10) rfl, ok_bind h11, ok_bind (hS _), ok_bind h12]; rfl
  · refine ⟨?_, ?_, ?_, ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_, fun hf => ?_, fun hf => ?_, fun hf => ?_, ?_, ?_,
      ?_, ?_, ?_⟩ <;> simp [g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, *]

end

/-! ### `_CONSTANTS` and the call `JSONDecoder(...)` -/

/-- The default `parse_constant`: `'NaN'` gives a nan, `'Infinity'` and `'-Infinity'` the two infinities, and every other
key a `KeyError`. -/
def ConstantsLaw : Prop :=
  (∃ x, constantsGet (cs "NaN") = some x ∧ x.isNaN = true) ∧ constantsGet (cs "Infinity") = some (F64.inf false) ∧
  constantsGet (cs "-Infinity") = some (F64.inf true) ∧
  ∀ k, k ≠ cs "NaN" → k ≠ cs "Infinity" → k ≠ cs "-Infinity" → constantsGet k = none

theorem constantsLaw_proven : ConstantsLaw := by
  refine ⟨⟨F64.qnan, by decide, by decide⟩, by decide, by decide, fun k h1 h2 h3 => ?_⟩
  simp only [constantsGet, constants, List.lookup, beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2,
    beq_eq_false_iff_ne.2 h3]

/-- The names of the parameters. -/
def initParams : List String :=
  ["object_hook", "parse_float", "parse_int", "parse_constant", "strict", "object_pairs_hook", "array_hook"]

/-- `JSONDecoder.__init__(self, *args, **kws)` takes no positional argument and seven keywords. With distinct names of
those seven, each parameter gets its own argument and the others are left out; the first other keyword is a `TypeError`
that names it, before the positional arguments are looked at; and with a positional argument it is a `TypeError`, whatever
the keywords. -/
def BindLaw : Prop :=
  ∀ (O : Type) (suggest : String → Option String) (args : List O) (kws : List (String × O)),
    ((∀ p ∈ kws, p.1 ∈ initParams) → (kws.map (·.1)).Nodup →
      bindInit suggest args kws = if args = [] then
        .ok { objectHook := kws.lookup "object_hook", parseFloat := kws.lookup "parse_float", parseInt := kws.lookup "parse_int",
              parseConstant := kws.lookup "parse_constant", strict := kws.lookup "strict",
              objectPairsHook := kws.lookup "object_pairs_hook", arrayHook := kws.lookup "array_hook" }
      else .error (.typeError (tooMany args.length kws.length))) ∧
    (args ≠ [] → ∃ m, bindInit suggest args kws = .error (.typeError m)) ∧
    ∀ (good : List (String × O)) k v bad, kws = good ++ (k, v) :: bad → (∀ p ∈ good, p.1 ∈ initParams) → k ∉ initParams → k ≠ "self" →
      bindInit suggest args kws = .error (.typeError (match suggest k with
        | some w => s!"JSONDecoder.__init__() got an unexpected keyword argument '{k}'. Did you mean '{w}'?"
        | none => s!"JSONDecoder.__init__() got an unexpected keyword argument '{k}'"))

theorem or_none' {α : Type} (o : Option α) : o.or none = o := by cases o <;> rfl

theorem bindKws_ok {O : Type} (suggest : String → Option String) : ∀ (kws : List (String × O)) (a : InitArgs O),
    (∀ p ∈ kws, p.1 ∈ initParams) → (kws.map (·.1)).Nodup →
    bindKws suggest a kws = .ok { objectHook := (kws.lookup "object_hook").or a.objectHook, parseFloat := (kws.lookup "parse_float").or a.parseFloat, parseInt := (kws.lookup "parse_int").or a.parseInt, parseConstant := (kws.lookup "parse_constant").or a.parseConstant, strict := (kws.lookup "strict").or a.strict, objectPairsHook := (kws.lookup "object_pairs_hook").or a.objectPairsHook, arrayHook := (kws.lookup "array_hook").or a.arrayHook }
  | [], a, _, _ => rfl
  | (k, v) :: t, a, h, hd => by
    have hk := h (k, v) (by simp)
    have hd : k ∉ t.map (·.1) ∧ (t.map (·.1)).Nodup := List.nodup_cons.1 hd
    have hl : t.lookup k = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp
      have : ¬ k = p.1 := fun he => hd.1 (by simp only [List.mem_map]; exact ⟨p, hp, he.symm⟩)
      simpa using this
    have ih := fun a => bindKws_ok suggest t a (fun p hp => h p (by simp [hp])) hd.2
    simp only [initParams, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [bindKws, bindKw, ih, List.lookup, hl]

theorem bindKws_err {O : Type} (suggest : String → Option String) : ∀ (kws : List (String × O)) (a : InitArgs O) (e : PyExc),
    bindKws suggest a kws = .error e → ∃ m, e = .typeError m
  | [], _, _, h => by cases h
  | (k, v) :: t, a, e, h => by
    simp only [bindKws] at h
    split at h
    · cases h; exact ⟨_, rfl⟩
    · split at h
      · exact bindKws_err suggest t _ e h
      · cases h; exact ⟨_, rfl⟩

theorem bindKw_mem {O : Type} (a : InitArgs O) {k : String} (v : O) (h : k ∈ initParams) :
    k ≠ "self" ∧ ∃ b, bindKw a k v = some b := by
  simp only [initParams, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, _, rfl⟩

theorem bindKw_not {O : Type} (a : InitArgs O) {k : String} (v : O) (h : k ∉ initParams) : bindKw a k v = none := by
  simp only [initParams, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [bindKw, h, ite_false]

theorem bindKws_bad {O : Type} (suggest : String → Option String) (k : String) (v : O) (bad : List (String × O))
    (hk : k ∉ initParams) (hs : k ≠ "self") : ∀ (good : List (String × O)) (a : InitArgs O), (∀ p ∈ good, p.1 ∈ initParams) →
    bindKws suggest a (good ++ (k, v) :: bad) = .error (.typeError (match suggest k with
        | some w => s!"{initName} got an unexpected keyword argument '{k}'. Did you mean '{w}'?"
        | none => s!"{initName} got an unexpected keyword argument '{k}'"))
  | [], a, _ => by simp only [List.nil_append, bindKws, hs, ite_false, bindKw_not a v hk]; rfl
  | (k', v') :: t, a, h => by
    obtain ⟨h1, b, h2⟩ := bindKw_mem a v' (h (k', v') (by simp))
    simp only [List.cons_append, bindKws, h1, ite_false, h2]
    exact bindKws_bad suggest k v bad hk hs t b fun p hp => h p (by simp [hp])

theorem bindLaw_proven : BindLaw := by
  intro O suggest args kws
  refine ⟨fun h hd => ?_, fun ha => ?_, fun good k v bad hk hg h1 h2 => ?_⟩
  · simp only [bindInit, bindKws_ok suggest kws {} h hd, or_none']
  · cases hb : bindKws suggest {} kws with
    | error e =>
      obtain ⟨m, rfl⟩ := bindKws_err suggest kws _ e hb
      exact ⟨m, by simp only [bindInit, hb]⟩
    | ok a => exact ⟨tooMany args.length kws.length, by simp only [bindInit, hb, ha, ite_false]⟩
  · subst hk
    simp only [bindInit, bindKws_bad suggest k v bad h1 h2 good {} hg]; rfl

/-! ### `dict(pairs)` -/

/-- `dict(pairs)`: every key has the value of its last pair, and the keys come in the order of their first pairs. -/
def DictLaw : Prop :=
  ∀ (O : Type) (ps : List (PStr × O)),
    (∀ k, (dictItems ps).lookup k = ps.reverse.lookup k) ∧ (dictItems ps).map (·.1) = (ps.map (·.1)).eraseDups

theorem setKey_lookup {O : Type} (k : PStr) (v : O) (x : PStr) : ∀ d : List (PStr × O),
    (setKey k v d).lookup x = if x = k then some v else d.lookup x
  | [] => by by_cases h : x = k <;> simp [setKey, List.lookup, h, beq_eq_false_iff_ne.2]
  | (k', v') :: t => by
    simp only [setKey]
    by_cases h1 : k' = k
    · subst h1
      by_cases h : x = k' <;> simp [List.lookup, h, beq_eq_false_iff_ne.2]
    · rw [ite_eq_right h1]
      by_cases h : x = k'
      · subst h; simp [List.lookup, h1]
      · simp only [List.lookup, beq_eq_false_iff_ne.2 h]; exact setKey_lookup k v x t

theorem setKey_keys {O : Type} (k : PStr) (v : O) : ∀ d : List (PStr × O),
    (setKey k v d).map (·.1) = if k ∈ d.map (·.1) then d.map (·.1) else d.map (·.1) ++ [k]
  | [] => by simp [setKey]
  | (k', v') :: t => by
    simp only [setKey]
    by_cases h1 : k' = k
    · simp [h1]
    · rw [ite_eq_right h1, List.map_cons, setKey_keys k v t]
      by_cases h2 : k ∈ t.map (·.1)
      · rw [ite_eq_left h2, ite_eq_left (by simp only [List.map_cons, List.mem_cons]; exact Or.inr h2)]; rfl
      · rw [ite_eq_right h2, ite_eq_right (by
          simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨fun h => h1 h.symm, h2⟩)]; rfl

theorem dictLaw_proven : DictLaw := by
  intro O ps
  have key : ∀ (r ps : List (PStr × O)), ps = r.reverse →
      (∀ k, (dictItems ps).lookup k = ps.reverse.lookup k) ∧ (dictItems ps).map (·.1) = (ps.map (·.1)).eraseDups := by
    intro r
    induction r with
    | nil => rintro _ rfl; exact ⟨fun _ => rfl, rfl⟩
    | cons p r ih =>
      rintro _ rfl
      obtain ⟨h1, h2⟩ := ih _ rfl
      obtain ⟨k, v⟩ := p
      have hs : dictItems ((k, v) :: r).reverse = setKey k v (dictItems r.reverse) := by
        simp [dictItems, List.foldl_append]
      refine ⟨fun x => ?_, ?_⟩
      · rw [hs, setKey_lookup, h1]
        by_cases h : x = k <;> simp [List.lookup, h, beq_eq_false_iff_ne.2]
      · rw [hs, setKey_keys, h2, List.reverse_cons, List.map_append, List.eraseDups_append]
        by_cases h : k ∈ r.reverse.map (·.1)
        · rw [ite_eq_left (List.mem_eraseDups.2 h)]
          simp only [List.map_cons, List.map_nil, List.removeAll, List.filter_cons, List.elem_eq_mem, h, decide_true,
            Bool.not_true, Bool.false_eq_true, ite_false, List.filter_nil, List.eraseDups_nil, List.append_nil]
        · rw [ite_eq_right (fun h' => h (List.mem_eraseDups.1 h'))]
          simp only [List.map_cons, List.map_nil, List.removeAll, List.filter_cons, List.elem_eq_mem, h, decide_false,
            Bool.not_false, ite_true, List.filter_nil, List.eraseDups_cons, List.eraseDups_nil]
  exact key ps.reverse ps (by simp)

/-! ### Positions inside the document -/

section
variable {σ O : Type}

theorem wsMatch_in {s : PStr} {e : Nat} (hs : (s.length : Int) < ssizeMax) (he : e ≤ s.length) :
    (wsMatch s e : JM σ O Int) = pure ((wsEnd s e : Nat) : Int) := by
  have : ssizeMin = -(2 ^ 63) := rfl
  rw [wsMatch, ite_eq_right (by omega), wsEndPy_nat he]

theorem at1_nat (s : PStr) (e : Nat) : at1 s e = (s[e]?).toList := slice_nat s e

theorem skipFrom_in {s : PStr} {e : Nat} (hs : (s.length : Int) < ssizeMax) (he : e ≤ s.length) :
    (skipFrom s e : JM σ O Int) = pure ((wsEnd s e : Nat) : Int) := by
  have : ssizeMin = -(2 ^ 63) := rfl
  unfold skipFrom
  rw [at1_nat]
  split
  · rename_i h
    rw [wsMatch, ite_eq_right (by omega), wsEndPy_succ he (ws_or_none_of h)]
  · rename_i h
    obtain ⟨c, hc, hw⟩ := not_ws_of h
    rw [wsEnd_of_not_ws hc hw]

theorem toList_eq {o : Option Nat} {c : Nat} : o.toList = [c] ↔ o = some c := by cases o <;> simp

/-- What `JSONObject` and `JSONArray` do between the tokens, for a position `e` inside `s`, `i` being the first position
from `e` on that is no white space. In an array after an element: `]` at `i` ends it, `,` at `i` leads to the next
element at the first `j` after it that is no white space, unless `]` is there ("Illegal trailing comma before end of
array", at the comma), and anything else, or the end of `s`, is "Expecting ',' delimiter" at `i`. In an object after a
value the same holds with `}`, except that a `"` must be at `j` ("Expecting property name enclosed in double quotes", at
`j`), and the next key starts after it. After a key, `:` at `i` leads to the value at the first `j` after it that is
no white space, and anything else is "Expecting ':' delimiter" at `i`. -/
def StepLaw : Prop :=
  ∀ (σ O : Type) (W : JWorld σ O) (s : PStr) (e i : Nat) (st : σ), (s.length : Int) < ssizeMax → FirstNonWs s e i →
    (s[i]? = some 93 → arrAfter W s e st = (.ok (.close (i + 1)), st)) ∧
    (s[i]? ≠ some 93 → s[i]? ≠ some 44 → arrAfter W s e st = raiseJde W "Expecting ',' delimiter" s (W.int i) false st) ∧
    (s[i]? = some 44 → ∀ j, FirstNonWs s (i + 1) j →
      (s[j]? = some 93 →
        arrAfter W s e st = raiseJde W "Illegal trailing comma before end of array" s (W.int i) false st) ∧
      (s[j]? ≠ some 93 → arrAfter W s e st = (.ok (.next j), st))) ∧
    (s[i]? = some 125 → objAfter W s e st = (.ok (.close (i + 1)), st)) ∧
    (s[i]? ≠ some 125 → s[i]? ≠ some 44 → objAfter W s e st = raiseJde W "Expecting ',' delimiter" s (W.int i) false st) ∧
    (s[i]? = some 44 → ∀ j, FirstNonWs s (i + 1) j →
      (s[j]? = some 34 → objAfter W s e st = (.ok (.next (j + 1)), st)) ∧
      (s[j]? = some 125 →
        objAfter W s e st = raiseJde W "Illegal trailing comma before end of object" s (W.int i) false st) ∧
      (s[j]? ≠ some 34 → s[j]? ≠ some 125 →
        objAfter W s e st = raiseJde W "Expecting property name enclosed in double quotes" s (W.int j) false st)) ∧
    (s[i]? = some 58 → ∀ j, FirstNonWs s (i + 1) j → objColon W s e st = (.ok (j : Int), st)) ∧
    (s[i]? ≠ some 58 → objColon W s e st = raiseJde W "Expecting ':' delimiter" s (W.int i) false st)

theorem pyNextChar_nat {s : PStr} {e : Nat} (he : e ≤ s.length) :
    pyNextChar s e = (((wsEnd s e : Nat) : Int), s[wsEnd s e]?) := by
  unfold pyNextChar
  rw [pyIndex_nat]
  cases h : s[e]? with
  | none => simp [wsEnd_of_none h, h]
  | some c =>
    cases hw : isWs c with
    | true => simp only [hw, ite_true, wsEndPy_succ he (Or.inr ⟨c, h, hw⟩), pyIndex_nat]
    | false => simp only [hw, Bool.false_eq_true, ite_false, wsEnd_of_not_ws h hw, h]

theorem stepLaw_proven : StepLaw := by
  intro σ O W s e i st hs hi
  have he : e ≤ s.length := Nat.le_trans hi.1 hi.2.1
  obtain rfl := first_unique hi (wsEnd_first he)
  have hj : ∀ j, FirstNonWs s (wsEnd s e + 1) j → j = wsEnd s (wsEnd s e + 1) := fun j h =>
    first_unique h (wsEnd_first (Nat.le_trans h.1 h.2.1))
  have hlt : ∀ c, s[wsEnd s e]? = some c → wsEnd s e + 1 ≤ s.length := fun c h => (List.getElem?_eq_some_iff.mp h).1
  have hsub : ((wsEnd s e : Nat) : Int) + 1 - 1 = (wsEnd s e : Nat) := by omega
  have hsub' : ((wsEnd s e + 1 : Nat) : Int) - 1 = (wsEnd s e : Nat) := by omega
  have hadd : ((wsEnd s e : Nat) : Int) + 1 = ((wsEnd s e + 1 : Nat) : Int) := by omega
  have ha : arrAfter W s e = (do
      let nc := (s[wsEnd s e]?).toList
      if nc = [93] then pure (.close ((wsEnd s e : Nat) + 1))
      else if nc ≠ [44] then raiseJde W "Expecting ',' delimiter" s (W.int (wsEnd s e : Nat)) false
      else
        let (e', nc') := pyTryWs s ((wsEnd s e + 1 : Nat) : Int) nc
        if nc' = [93] then raiseJde W "Illegal trailing comma before end of array" s (W.int (wsEnd s e : Nat)) false
        else pure (.next e')) := by
    unfold arrAfter
    rw [skipFrom_in hs he, pure_bind']
    simp only [at1_nat, hadd, hsub']
  have ho : objAfter W s e = (
      if s[wsEnd s e]? = some 125 then pure (.close ((wsEnd s e : Nat) + 1))
      else if s[wsEnd s e]? ≠ some 44 then raiseJde W "Expecting ',' delimiter" s (W.int (wsEnd s e : Nat)) false
      else wsMatch s ((wsEnd s e + 1 : Nat) : Int) >>= fun e' =>
        if at1 s e' ≠ [34] then
          if at1 s e' = [125] then raiseJde W "Illegal trailing comma before end of object" s (W.int (wsEnd s e : Nat)) false
          else raiseJde W "Expecting property name enclosed in double quotes" s (W.int (e' + 1 - 1)) false
        else pure (.next (e' + 1))) := by
    unfold objAfter
    rw [pyNextChar_nat he]
    simp only [hadd, hsub']
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h j hj' => ?_, fun h => ?_, fun h1 h2 => ?_, fun h j hj' => ?_,
    fun h j hj' => ?_, fun h => ?_⟩
  · rw [ha]; simp only [h, Option.toList, ite_true]; rfl
  · rw [ha]; simp only [toList_eq, h1, h2, ne_eq, not_false_eq_true, ite_false, ite_true]
  · obtain rfl := hj j hj'
    have t := pyTryWs_nat s (wsEnd s e + 1) [44]
    rw [ha]
    simp only [h, Option.toList, show ¬ ([44] : PStr) = [93] by decide, ne_eq, not_true_eq_false, ite_false]
    generalize pyTryWs s ((wsEnd s e + 1 : Nat) : Int) [44] = x at t ⊢
    obtain ⟨e', nc'⟩ := x
    simp only at t ⊢
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · rw [t.2.1 _ h3]; simp only [ite_true]
    · have : ¬ nc' = [93] := by
        cases h4 : s[wsEnd s (wsEnd s e + 1)]? with
        | none => rcases t.2.2 h4 with h5 | h5 <;> rw [h5] <;> decide
        | some c => rw [t.2.1 c h4]; intro h5; apply h3; rw [h4]; simpa using h5
      simp only [this, ite_false, t.1]; rfl
  · rw [ho]; simp only [h, ite_true]; rfl
  · rw [ho]; simp only [h1, h2, ne_eq, not_false_eq_true, ite_false, ite_true]
  · obtain rfl := hj j hj'
    have hle := hlt _ h
    have h3 : objAfter W s e = (
        if at1 s (wsEnd s (wsEnd s e + 1) : Nat) ≠ [34] then
          if at1 s (wsEnd s (wsEnd s e + 1) : Nat) = [125] then
            raiseJde W "Illegal trailing comma before end of object" s (W.int (wsEnd s e : Nat)) false
          else raiseJde W "Expecting property name enclosed in double quotes" s (W.int (wsEnd s (wsEnd s e + 1) : Nat)) false
        else pure (.next ((wsEnd s (wsEnd s e + 1) : Nat) + 1))) := by
      rw [ho, wsMatch_in hs hle, pure_bind',
        show ((wsEnd s (wsEnd s e + 1) : Nat) : Int) + 1 - 1 = (wsEnd s (wsEnd s e + 1) : Nat) by omega]
      simp only [h, show ¬ (some 44 = some 125) by decide, ne_eq, not_true_eq_false, ite_false]
    simp only [at1_nat, ne_eq, toList_eq] at h3
    refine ⟨fun h4 => ?_, fun h4 => ?_, fun h4 h5 => ?_⟩
    · rw [h3]; simp only [h4, ne_eq, not_true_eq_false, ite_false]; rfl
    · rw [h3]; simp only [h4, show ¬ (some 125 = some 34) by decide, ne_eq, not_false_eq_true, ite_true]
    · rw [h3]; simp only [h4, h5, ne_eq, not_false_eq_true, ite_true, ite_false]
  all_goals
    unfold objColon
    rw [wsMatch_in hs he, pure_bind']
    simp only [at1_nat, ne_eq, toList_eq, hadd]
  · obtain rfl := hj j hj'
    have t := (pyTryWs_nat s (wsEnd s e + 1) []).1
    by_cases h0 : s[e]? = some 58
    · have : wsEnd s e = e := wsEnd_of_not_ws h0 (by decide)
      simp only [h0, Option.toList, ne_eq, not_true_eq_false, ite_false]
      rw [this] at t ⊢
      rw [show (e : Int) + 1 = ((e + 1 : Nat) : Int) by omega, t]; rfl
    · simp only [toList_eq, h0, h, ne_eq, not_true_eq_false, not_false_eq_true, ite_false, ite_true, t]; rfl
  · have h0 : ¬ s[e]? = some 58 := by
      intro h0
      have : wsEnd s e = e := wsEnd_of_not_ws h0 (by decide)
      rw [this] at h; exact h h0
    simp only [toList_eq, h0, h, ne_eq, not_false_eq_true, ite_true]

/-! ### The loops end -/

/-- An outcome of Python. -/
def Real (r : Except (Exn O) α × σ) : Prop := ∀ s, r ≠ (.error .fuel, s)

/-- `JSONArray` and `JSONObject` end, for every document and start inside it: when `scan_once` and `scanstring` give an end
that is not before their start and not past the end of `s`, as every scanner does, `len(s) + 1` units of fuel are
enough, so `Exn.fuel` never shows. The operations of the world are Python: they have no fuel. -/
def Ends : Prop :=
  ∀ (σ O : Type) (W : JWorld σ O) (s : PStr) (strict scan ohook phook hook : O) (fuel e : Nat) (st : σ),
    (s.length : Int) < ssizeMax → e ≤ s.length → s.length < fuel →
    (∀ f a st, Real (W.call f a [] st)) →
    (∀ (e : Nat) st, Real ((do let r ← W.call scan [W.text s, W.int e] []; W.unpackEnd r : JM σ O (O × Int)) st) ∧
      ∀ v e' st', (do let r ← W.call scan [W.text s, W.int e] []; W.unpackEnd r : JM σ O (O × Int)) st = (.ok (v, e'), st') →
        (e : Int) ≤ e' ∧ e' ≤ s.length) →
    (∀ (e : Nat) st, Real (W.scanstring s e strict st) ∧ ∀ k e' st', W.scanstring s e strict st = (.ok (k, e'), st') →
      (e : Int) ≤ e' ∧ e' ≤ s.length) →
    (∀ o st, Real (W.index o st)) → (∀ o k st, Real (W.sub o k st)) → (∀ n o st, Real (W.fmtD n o st)) →
    Real (jsonArray W fuel s e scan hook st) ∧ Real (jsonObject W fuel s e strict scan ohook phook st)

theorem real_bind {m : JM σ O α} {f : α → JM σ O β} {st : σ} (h : Real (m st)) (hf : ∀ a st', m st = (.ok a, st') → Real (f a st')) :
    Real ((m >>= f) st) := by
  rw [bind_run]
  rcases hm : m st with ⟨e | a, s⟩
  · intro s' h'
    rw [hm] at h
    simp only [Prod.mk.injEq, Except.error.injEq] at h'
    exact h s (by rw [h'.1])
  · exact hf a s hm

theorem real_pure (a : α) (st : σ) : Real ((pure a : JM σ O α) st) := by intro s h; cases h
theorem real_ok {a : α} {st : σ} : Real ((.ok a, st) : Except (Exn O) α × σ) := by intro s h; cases h

theorem real_lift (p : Py α) (st : σ) : Real ((lift p : JM σ O α) st) := by
  intro s h; cases p <;> cases h

theorem real_sliceEnd (W : JWorld σ O) (h1 : ∀ o st, Real (W.index o st)) (pos : O) (st : σ) : Real (sliceEnd W pos st) := by
  unfold sliceEnd
  split
  · exact real_pure _ _
  · cases W.asInt pos with
    | some i => exact real_pure _ _
    | none =>
      dsimp only
      split
      · exact real_bind (h1 _ _) fun _ _ _ => real_pure _ _
      · intro s h; cases h

theorem real_percent (W : JWorld σ O) (h3 : ∀ n o st, Real (W.fmtD n o st)) (n : Nat) (o : O) (st : σ) : Real (percentD W n o st) := by
  unfold percentD
  cases W.asInt o with
  | some i => exact real_lift _ _
  | none => exact h3 _ _ _

theorem real_raise (W : JWorld σ O) (h1 : ∀ o st, Real (W.index o st)) (h2 : ∀ o k st, Real (W.sub o k st))
    (h3 : ∀ n o st, Real (W.fmtD n o st)) (msg : String) (doc : PStr) (pos : O) (b : Bool) (st : σ) :
    Real ((raiseJde W msg doc pos b : JM σ O α) st) := by
  unfold raiseJde
  refine real_bind ?_ fun _ _ _ => by intro s h; cases h
  unfold jdeCompute
  refine real_bind (real_sliceEnd W h1 _ _) fun _ _ _ => real_bind (real_sliceEnd W h1 _ _) fun _ _ _ =>
    real_bind ?_ fun _ _ _ => real_bind ?_ fun _ _ _ => real_bind (real_lift _ _) fun _ _ _ =>
    real_bind (real_percent W h3 _ _ _) fun _ _ _ => real_bind (real_percent W h3 _ _ _) fun _ _ _ => real_pure _ _
  · unfold subInt
    cases W.asInt pos with
    | some i => exact real_pure _ _
    | none =>
      dsimp only
      split
      · intro s h; cases h
      · exact h2 _ _ _
  · rw [W.str_text]; exact real_ok

theorem raiseJde_ne (W : JWorld σ O) (msg : String) (doc : PStr) (pos : O) (b : Bool) (st st' : σ) (a : α) :
    (raiseJde W msg doc pos b : JM σ O α) st ≠ (.ok a, st') := by
  intro h
  rw [raiseJde, bind_run] at h
  rcases hc : jdeCompute W (W.text (cs msg)) doc pos st with ⟨_ | _, _⟩ <;> rw [hc] at h <;> cases h

theorem ends_proven : Ends := by
  intro σ O W s strict scan ohook phook hook fuel e st hs he hf hc hS hK h1 h2 h3
  have hR : ∀ {α : Type} msg pos b st, Real ((raiseJde W msg s pos b : JM σ O α) st) := fun msg pos b st =>
    real_raise W h1 h2 h3 msg s pos b st
  have hV : ∀ (e : Nat) st, Real (scanValue W s scan e st) ∧ ∀ v e' st', scanValue W s scan e st = (.ok (v, e'), st') →
      ∃ x : Nat, e' = x ∧ e ≤ x ∧ x ≤ s.length := by
    intro e st
    have h := hS e st
    unfold scanValue tryStop
    generalize (do let r ← W.call scan [W.text s, W.int e] []; W.unpackEnd r : JM σ O (O × Int)) st = r at h ⊢
    rcases r with ⟨x | ⟨v, e'⟩, s'⟩
    · cases x with
      | stop v =>
        exact ⟨hR _ _ _ _, fun v' e' st' h' => absurd h' (raiseJde_ne _ _ _ _ _ _ _ _)⟩
      | fuel => exact absurd rfl (h.1 s')
      | _ => exact ⟨(by intro s h; cases h), (by intro _ _ _ h; cases h)⟩
    · refine ⟨real_ok, fun v' e2 st' h' => ?_⟩
      cases h'
      have := h.2 _ _ _ rfl
      exact ⟨e'.toNat, by omega, by omega, by omega⟩
  have hA : ∀ (vs : List O) (i : Int) st, Real ((finishArr W hook vs >>= fun r => pure (r, i) : JM σ O (O × Int)) st) := by
    intro vs i st
    refine real_bind ?_ fun _ _ _ => real_pure _ _
    unfold finishArr; split
    · exact real_pure _ _
    · exact hc _ _ _
  have hO : ∀ (ps : List (PStr × O)) (i : Int) st, Real ((finishObj W ohook phook ps >>= fun r => pure (r, i) : JM σ O (O × Int)) st) := by
    intro ps i st
    refine real_bind ?_ fun _ _ _ => real_pure _ _
    unfold finishObj; split
    · split
      · exact real_pure _ _
      · exact hc _ _ _
    · exact hc _ _ _
  have hnn : ∀ {α : Type} msg pos b st st' (a : α), (raiseJde W msg s pos b : JM σ O α) st ≠ (.ok a, st') :=
    fun msg pos b st st' a => raiseJde_ne W msg s pos b st st' a
  have aAfter : ∀ (e : Nat) st, e ≤ s.length → Real (arrAfter W s e st) ∧ ∀ i st', arrAfter W s e st = (.ok (.next i), st') →
      ∃ x : Nat, i = x ∧ e < x ∧ x ≤ s.length := by
    intro e st he
    have hw := wsEnd_first he
    obtain ⟨a1, a2, a3, -⟩ := stepLaw_proven σ O W s e _ st hs hw
    by_cases c1 : s[wsEnd s e]? = some 93
    · rw [a1 c1]; exact ⟨real_ok, by intro _ _ h; cases h⟩
    by_cases c2 : s[wsEnd s e]? = some 44
    · have hj := wsEnd_first (s := s) (a := wsEnd s e + 1) (List.getElem?_eq_some_iff.mp c2).1
      have a3 := a3 c2 _ hj
      by_cases c3 : s[wsEnd s (wsEnd s e + 1)]? = some 93
      · rw [a3.1 c3]; exact ⟨hR _ _ _ _, fun _ _ h => absurd h (hnn _ _ _ _ _ _)⟩
      · rw [a3.2 c3]
        refine ⟨real_ok, fun i st' h => ?_⟩
        cases h
        exact ⟨_, rfl, by have := hw.1; have := hj.1; omega, hj.2.1⟩
    · rw [a2 c1 c2]; exact ⟨hR _ _ _ _, fun _ _ h => absurd h (hnn _ _ _ _ _ _)⟩
  have oAfter : ∀ (e : Nat) st, e ≤ s.length → Real (objAfter W s e st) ∧ ∀ i st', objAfter W s e st = (.ok (.next i), st') →
      ∃ x : Nat, i = x ∧ e < x ∧ x ≤ s.length := by
    intro e st he
    have hw := wsEnd_first he
    obtain ⟨-, -, -, a1, a2, a3, -⟩ := stepLaw_proven σ O W s e _ st hs hw
    by_cases c1 : s[wsEnd s e]? = some 125
    · rw [a1 c1]; exact ⟨real_ok, by intro _ _ h; cases h⟩
    by_cases c2 : s[wsEnd s e]? = some 44
    · have hj := wsEnd_first (s := s) (a := wsEnd s e + 1) (List.getElem?_eq_some_iff.mp c2).1
      have a3 := a3 c2 _ hj
      by_cases c3 : s[wsEnd s (wsEnd s e + 1)]? = some 34
      · rw [a3.1 c3]
        refine ⟨real_ok, fun i st' h => ?_⟩
        cases h
        exact ⟨wsEnd s (wsEnd s e + 1) + 1, by omega, by have := hw.1; have := hj.1; omega, (List.getElem?_eq_some_iff.mp c3).1⟩
      by_cases c4 : s[wsEnd s (wsEnd s e + 1)]? = some 125
      · rw [a3.2.1 c4]; exact ⟨hR _ _ _ _, fun _ _ h => absurd h (hnn _ _ _ _ _ _)⟩
      · rw [a3.2.2 c3 c4]; exact ⟨hR _ _ _ _, fun _ _ h => absurd h (hnn _ _ _ _ _ _)⟩
    · rw [a2 c1 c2]; exact ⟨hR _ _ _ _, fun _ _ h => absurd h (hnn _ _ _ _ _ _)⟩
  have oColon : ∀ (e : Nat) st, e ≤ s.length → Real (objColon W s e st) ∧ ∀ i st', objColon W s e st = (.ok i, st') →
      ∃ x : Nat, i = x ∧ e < x ∧ x ≤ s.length := by
    intro e st he
    have hw := wsEnd_first he
    obtain ⟨-, -, -, -, -, -, a1, a2⟩ := stepLaw_proven σ O W s e _ st hs hw
    by_cases c1 : s[wsEnd s e]? = some 58
    · have hj := wsEnd_first (s := s) (a := wsEnd s e + 1) (List.getElem?_eq_some_iff.mp c1).1
      rw [a1 c1 _ hj]
      refine ⟨real_ok, fun i st' h => ?_⟩
      cases h
      exact ⟨_, rfl, by have := hw.1; have := hj.1; omega, hj.2.1⟩
    · rw [a2 c1]; exact ⟨hR _ _ _ _, fun _ _ h => absurd h (hnn _ _ _ _ _ _)⟩
  have aLoop : ∀ (n e : Nat) (vs : List O) st, e ≤ s.length → s.length < n + e → Real (arrLoop W s scan hook n e vs st) := by
    intro n
    induction n with
    | zero => intro e vs st h h'; omega
    | succ n ih =>
      intro e vs st he hn
      rw [arrLoop_succ]
      refine real_bind (hV e st).1 ?_
      rintro ⟨v, e1⟩ st1 h
      obtain ⟨x, rfl, hx1, hx2⟩ := (hV e st).2 _ _ _ h
      refine real_bind (aAfter x st1 hx2).1 fun a st2 h => ?_
      cases a with
      | close i => exact hA _ _ _
      | next i =>
        obtain ⟨y, rfl, hy1, hy2⟩ := (aAfter x st1 hx2).2 _ _ h
        exact ih y _ st2 hy2 (by omega)
  have oLoop : ∀ (n e : Nat) (ps : List (PStr × O)) st, e ≤ s.length → s.length < n + e →
      Real (objLoop W s strict scan ohook phook n e ps st) := by
    intro n
    induction n with
    | zero => intro e vs st h h'; omega
    | succ n ih =>
      intro e ps st he hn
      rw [objLoop_succ]
      refine real_bind (hK e st).1 ?_
      rintro ⟨k, e1⟩ st1 h
      have hk := (hK e st).2 _ _ _ h
      obtain ⟨z, rfl⟩ : ∃ z : Nat, e1 = z := ⟨e1.toNat, by omega⟩
      refine real_bind (oColon z st1 (by omega)).1 fun c st2 h => ?_
      obtain ⟨y, rfl, hy1, hy2⟩ := (oColon z st1 (by omega)).2 _ _ h
      refine real_bind (hV y st2).1 ?_
      rintro ⟨v, e2⟩ st3 h
      obtain ⟨x, rfl, hx1, hx2⟩ := (hV y st2).2 _ _ _ h
      refine real_bind (oAfter x st3 hx2).1 fun a st4 h => ?_
      cases a with
      | close i => exact hO _ _ _
      | next i =>
        obtain ⟨w, rfl, hw1, hw2⟩ := (oAfter x st3 hx2).2 _ _ h
        exact ih w _ st4 hw2 (by omega)
  have ho : ∀ (e : Nat) st, e ≤ s.length → Real (objOpen W fuel s strict scan ohook phook e st) := by
    intro e st he
    unfold objOpen
    split
    · exact hO _ _ _
    · split
      · exact hR _ _ _ _
      · rename_i h
        have h : s[e]? = some 34 := by
          have h := Decidable.not_not.1 h
          rwa [at1_nat, toList_eq] at h
        have := (List.getElem?_eq_some_iff.mp h).1
        exact oLoop fuel (e + 1) [] st this (by omega)
  constructor
  · unfold jsonArray
    rw [skipFrom_in hs he, pure_bind']
    split
    · exact hA _ _ _
    · exact aLoop fuel _ [] st (wsEnd_le he) (by omega)
  · unfold jsonObject
    split
    · split
      · rw [wsMatch_in hs he, pure_bind']; exact ho _ _ (wsEnd_le he)
      · rw [pure_bind']; exact ho _ _ he
    · rename_i h
      have h : s[e]? = some 34 := by
        have h := Decidable.not_not.1 h
        rwa [at1_nat, toList_eq] at h
      have := (List.getElem?_eq_some_iff.mp h).1
      exact oLoop fuel (e + 1) [] st this (by omega)

end

end PyLean.JsonMod.DecObj
