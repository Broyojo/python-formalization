import PyLean.JsonMod.ApiObjTape

/-!
What the bodies of `ApiObj.lean` do on plain values: `detect_encoding` on every byte string, a call without options, and a
keyword that neither the function nor the class knows.
-/

namespace PyLean.JsonMod.ApiObj

open PyLean PyLean.JsonMod PyLean.JsonMod.DecObj

/-! ### `detect_encoding` on bytes -/

/-- `b` is a `bytes` or `bytearray` of the bytes `l`, in the state `s`: `startswith`, `len` and an item in range do what
those of the two types do, and change nothing. -/
structure BytesLike {σ O : Type} (W : IWorld σ O) (b : O) (l : List Nat) (s : σ) : Prop where
  startswith : ∃ m, W.getattr b "startswith" s = (.ok m, s) ∧
    (∀ p q, callTruth W m [W.tuple [W.bytes p, W.bytes q]] s = (.ok (startsWith l p || startsWith l q), s)) ∧
    ∀ p, callTruth W m [W.bytes p] s = (.ok (startsWith l p), s)
  len : W.len b s = (.ok (l.length : Int), s)
  item : ∀ (i : Nat) x, l[i]? = some x → itemTruth W b i s = (.ok (decide (x ≠ 0)), s)

/-- The name for every byte string: the BOMs of UTF-32, then those of UTF-16, then that of UTF-8; without one, the zeros
among the first four bytes of four or more, or among two; and `utf-8` for the rest. -/
def TableIs (enc : List Nat → String) : Prop :=
  ∀ l : List Nat,
    let u32 := [0, 0, 0xfe, 0xff] <+: l ∨ [0xff, 0xfe, 0, 0] <+: l
    let u16 := [0xfe, 0xff] <+: l ∨ [0xff, 0xfe] <+: l
    let u8 := [0xef, 0xbb, 0xbf] <+: l
    (u32 → enc l = "utf-32") ∧ (¬u32 → u16 → enc l = "utf-16") ∧ (u8 → enc l = "utf-8-sig") ∧
    (¬u32 → ¬u16 → ¬u8 →
      (∀ a b c d t, l = a :: b :: c :: d :: t →
        (a = 0 → b = 0 → enc l = "utf-32-be") ∧ (a = 0 → b ≠ 0 → enc l = "utf-16-be") ∧
        (a ≠ 0 → b = 0 → c = 0 → d = 0 → enc l = "utf-32-le") ∧ (a ≠ 0 → b = 0 → c ≠ 0 ∨ d ≠ 0 → enc l = "utf-16-le") ∧
        (a ≠ 0 → b ≠ 0 → enc l = "utf-8")) ∧
      (∀ a b, l = [a, b] →
        (a = 0 → enc l = "utf-16-be") ∧ (a ≠ 0 → b = 0 → enc l = "utf-16-le") ∧ (a ≠ 0 → b ≠ 0 → enc l = "utf-8")) ∧
      (l.length < 4 → l.length ≠ 2 → enc l = "utf-8"))

def DetectBytes : Prop :=
  TableIs detectEncoding ∧
  ∀ (σ O : Type) (W : IWorld σ O) (b : O) (l : List Nat) (s : σ), BytesLike W b l s →
    detect W b s = (.ok (W.text (cs (detectEncoding l))), s)

theorem startsWith_iff (l p : List Nat) : startsWith l p = true ↔ p <+: l := by
  simp only [startsWith, beq_iff_eq, List.prefix_iff_eq_take]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem table_proven : TableIs detectEncoding := by
  intro l
  simp only [← startsWith_iff]
  let u32 := startsWith l [0, 0, 0xfe, 0xff] = true ∨ startsWith l [0xff, 0xfe, 0, 0] = true
  let u16 := startsWith l [0xfe, 0xff] = true ∨ startsWith l [0xff, 0xfe] = true
  let u8 := startsWith l [0xef, 0xbb, 0xbf] = true
  have h8 : u8 → ¬u32 ∧ ¬u16 := by
    intro h
    obtain ⟨t, rfl⟩ := (startsWith_iff _ _).1 h
    simp [u32, u16, startsWith]
  have d : detectEncoding l = if u32 then "utf-32" else if u16 then "utf-16" else if u8 then "utf-8-sig" else
      if l.length ≥ 4 then
        if l.getD 0 0 = 0 then (if l.getD 1 0 ≠ 0 then "utf-16-be" else "utf-32-be")
        else if l.getD 1 0 = 0 then (if l.getD 2 0 ≠ 0 ∨ l.getD 3 0 ≠ 0 then "utf-16-le" else "utf-32-le")
        else "utf-8"
      else if l.length = 2 then
        if l.getD 0 0 = 0 then "utf-16-be" else if l.getD 1 0 = 0 then "utf-16-le" else "utf-8"
      else "utf-8" := by
    simp only [detectEncoding, Bool.or_eq_true]
    rfl
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_, fun h1 h2 h3 => ⟨fun a b c d' t hl => ?_, fun a b hl => ?_, fun h4 h5 => ?_⟩⟩
  · rw [d, if_pos h]
  · rw [d, if_neg h, if_pos h']
  · rw [d, if_neg (h8 h).1, if_neg (h8 h).2, if_pos h]
  · rw [d, if_neg h1, if_neg h2, if_neg h3]
    clear d h8 h1 h2 h3
    subst hl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
  · rw [d, if_neg h1, if_neg h2, if_neg h3]
    clear d h8 h1 h2 h3
    subst hl
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all
  · have h4 : ¬ l.length ≥ 4 := by omega
    rw [d, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]

theorem detectBytes_proven : DetectBytes := by
  refine ⟨table_proven, fun σ O W b l s h => ?_⟩
  obtain ⟨m, h1, h2, h3⟩ := h.startswith
  have ok {α β : Type} {m : JM σ O α} {a : α} {s s' : σ} {f : α → JM σ O β} (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by
    rw [bind_run, h]
  have hi := h.item
  rw [detect, ok h1, ok (h2 _ _)]
  cases e1 : startsWith l bomU32Be || startsWith l bomU32Le with
  | true => simp only [detectEncoding, e1, ite_true]; rfl
  | false =>
  simp only [Bool.false_eq_true, ite_false]
  rw [ok (h2 _ _)]
  cases e2 : startsWith l bomU16Be || startsWith l bomU16Le with
  | true => simp only [detectEncoding, e1, e2, ite_true, Bool.false_eq_true, ite_false]; rfl
  | false =>
  simp only [Bool.false_eq_true, ite_false]
  rw [ok (h3 _)]
  cases e3 : startsWith l bomUtf8 with
  | true => simp only [detectEncoding, e1, e2, e3, ite_true, Bool.false_eq_true, ite_false]; rfl
  | false =>
  simp only [detectEncoding, e1, e2, e3, Bool.false_eq_true, ite_false]
  rw [ok h.len]
  match l, h.len, hi with
  | [], hn, _ => simp only [List.length_nil]; exact ok hn
  | [x], hn, _ => simp only [List.length_cons, List.length_nil]; exact ok hn
  | [x, y, z], hn, _ => simp only [List.length_cons, List.length_nil]; exact ok hn
  | [x, y], hn, hi =>
    refine (ok hn).trans ?_
    have i0 := hi 0 x rfl
    have i1 := hi 1 y rfl
    refine (ok i0).trans ?_
    by_cases hx : x = 0
    · simp [hx]; rfl
    · simp only [hx, ne_eq, not_false_eq_true, decide_true, Bool.true_eq_false, ite_false]
      refine (ok i1).trans ?_
      by_cases hy : y = 0 <;> simp [hx, hy] <;> rfl
  | x :: y :: z :: u :: t, hn, hi =>
    have hl : ((x :: y :: z :: u :: t).length : Int) ≥ 4 := by simp only [List.length_cons]; omega
    have hl' : (x :: y :: z :: u :: t).length ≥ 4 := by simp only [List.length_cons]; omega
    simp only [hl, hl', ite_true]
    have i0 := hi 0 x rfl
    have i1 := hi 1 y rfl
    have i2 := hi 2 z rfl
    have i3 := hi 3 u rfl
    refine (ok i0).trans ?_
    by_cases hx : x = 0
    · simp only [hx, ne_eq, not_true_eq_false, decide_false, ite_true]
      refine (ok i1).trans ?_
      by_cases hy : y = 0 <;> simp [hy] <;> rfl
    · simp only [hx, ne_eq, not_false_eq_true, decide_true, Bool.true_eq_false, ite_false]
      refine (ok i1).trans ?_
      by_cases hy : y = 0
      · simp only [hy, ne_eq, not_true_eq_false, decide_false, ite_true]
        refine (ok i2).trans ?_
        by_cases hz : z = 0
        · simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
          refine (ok i3).trans ?_
          by_cases hu : u = 0 <;> simp [hx, hz, hu] <;> rfl
        · simp [hx, hz]; rfl
      · simp [hx, hy]; rfl

/-! ### No options, and an unknown keyword -/

section
variable {σ O : Type}

/-- `True` and `False` are true and false. -/
def PlainBools (W : IWorld σ O) : Prop :=
  ∀ s, W.truth (W.glob "True") s = (.ok true, s) ∧ W.truth (W.glob "False") s = (.ok false, s)

/-- `x` is a `str` without a BOM: the tests at the start of `loads` pass and change nothing. -/
def PlainStr (W : IWorld σ O) (x : O) (s : σ) : Prop :=
  W.isinstance x (W.glob "str") s = (.ok true, s) ∧
  ∃ m, W.getattr x "startswith" s = (.ok m, s) ∧ callTruth W m [W.text [0xfeff]] s = (.ok false, s)

/-- `cls(**kws)` refuses the first keyword that is no parameter, and `self`, with the `TypeError` of the interpreter, before
the body of `__init__` runs. -/
def Refuses (W : IWorld σ O) (suggest : String → Option String) (cls : String) (params : List String) : Prop :=
  ∀ kws e s, badKw cls params suggest kws = some e → W.call (W.glob cls) [] kws s = (.error (.py e), s)

end

/-- With no argument but the first (and `fp`), and with all of them given at their defaults, `dumps`, the iterable of
`dump`, and `loads` of a `str` use the cached encoder and decoder, and call no class. -/
def Defaults : Prop :=
  ∀ (σ O : Type) (W : IWorld σ O) (x : O) (s : σ), PlainBools W →
    let cached (o name : String) : JM σ O O := do
      let m ← W.getattr (W.glob o) name
      W.call m [x] []
    dumps W x (dumpDefaults W) s = cached "_default_encoder" "encode" s ∧
    (∀ fuel fp, dump W fuel x fp (dumpDefaults W) s = (do
      let r ← cached "_default_encoder" "iterencode"
      let it ← W.iter r
      writeLoop W fp it fuel) s) ∧
    (PlainStr W x s → loads W x (loadDefaults W) s = cached "_default_decoder" "decode" s)

/-- A keyword that the function does not have goes to the class: without `cls=`, `dumps` and `dump` raise the `TypeError`
of `JSONEncoder.__init__`, and `loads` that of `JSONDecoder.__init__`, for the first one that is no parameter of it
(`strict` is one of `JSONDecoder`). -/
def UnknownKw : Prop :=
  ∀ (σ O : Type) (W : IWorld σ O) (suggest : String → Option String) (x v : O) (name : String) (s : σ), name ≠ "self" →
    let msg (cls : String) := match suggest name with
      | some w => cls ++ ".__init__() got an unexpected keyword argument '" ++ name ++ "'. Did you mean '" ++ w ++ "'?"
      | none => cls ++ ".__init__() got an unexpected keyword argument '" ++ name ++ "'"
    (∀ a rest, Refuses W suggest "JSONEncoder" encParams → (∀ o s, ∃ b, W.truth o s = (.ok b, s)) →
      name ∉ encParams → W.isNone a.cls = true → a.kw = (name, v) :: rest →
      dumps W x a s = (.error (.py (.typeError (msg "JSONEncoder"))), s) ∧
      ∀ fuel fp, dump W fuel x fp a s = (.error (.py (.typeError (msg "JSONEncoder"))), s)) ∧
    (∀ a strict rest, Refuses W suggest "JSONDecoder" initParams → PlainStr W x s →
      name ∉ initParams → W.isNone a.cls = true → (∀ p ∈ strict, p.1 = "strict") → a.kw = strict ++ (name, v) :: rest →
      loads W x a s = (.error (.py (.typeError (msg "JSONDecoder"))), s))

theorem ok_bind' {σ O α β : Type} {m : JM σ O α} {a : α} {s s' : σ} {f : α → JM σ O β} (h : m s = (.ok a, s')) :
    (m >>= f) s = f a s' := by rw [bind_run, h]
theorem err_bind' {σ O α β : Type} {m : JM σ O α} {e : Exn O} {s s' : σ} {f : α → JM σ O β} (h : m s = (.error e, s')) :
    (m >>= f) s = (.error e, s') := by rw [bind_run, h]

theorem fastDump_defaults {σ O : Type} (W : IWorld σ O) (h : PlainBools W) (s : σ) :
    fastDump W (dumpDefaults W) s = (.ok true, s) := by
  have hf := (h s).2
  have ht := (h s).1
  simp only [fastDump, dumpDefaults]
  rw [ok_bind' hf]; simp only [Bool.false_eq_true, ite_false]
  rw [ok_bind' ht]; simp only [Bool.true_eq_false, ite_false]
  rw [ok_bind' ht]; simp only [Bool.true_eq_false, ite_false]
  rw [ok_bind' ht]; simp only [Bool.true_eq_false, ite_false, W.none_none]
  rw [ok_bind' hf]; rfl

theorem defaults_proven : Defaults := by
  intro σ O W x s h
  have e : ∀ name, encodeVia W name x (dumpDefaults W) s = (do
      let m ← W.getattr (W.glob "_default_encoder") name
      W.call m [x] []) s := fun name => by
    rw [encodeVia, ok_bind' (fastDump_defaults W h s)]; rfl
  refine ⟨e _, fun fuel fp => ?_, fun ⟨h1, m, h2, h3⟩ => ?_⟩
  · rw [dump, bind_run, e, ← bind_run]
  · rw [loads, ok_bind' h1]; simp only [ite_true]
    rw [ok_bind' h2, ok_bind' h3]
    simp only [Bool.false_eq_true, ite_false]
    have : fastLoad W (loadDefaults W) = true := by simp [fastLoad, loadDefaults, W.none_none]
    simp only [decodeVia, this, ite_true]

theorem fastDump_kw {σ O : Type} (W : IWorld σ O) (a : DumpArgs O) (h : ∀ o s, ∃ b, W.truth o s = (.ok b, s))
    (hk : a.kw ≠ []) (s : σ) : fastDump W a s = (.ok false, s) := by
  have hk' : a.kw.isEmpty = false := by simpa using hk
  obtain ⟨b1, h1⟩ := h a.skipkeys s
  obtain ⟨b2, h2⟩ := h a.ensureAscii s
  obtain ⟨b3, h3⟩ := h a.checkCircular s
  obtain ⟨b4, h4⟩ := h a.allowNan s
  obtain ⟨b5, h5⟩ := h a.sortKeys s
  rw [fastDump, ok_bind' h1]
  cases b1 with | true => rfl | false => ?_
  simp only [Bool.false_eq_true, ite_false]; rw [ok_bind' h2]
  cases b2 with | false => rfl | true => ?_
  simp only [Bool.true_eq_false, ite_false]; rw [ok_bind' h3]
  cases b3 with | false => rfl | true => ?_
  simp only [Bool.true_eq_false, ite_false]; rw [ok_bind' h4]
  cases b4 with | false => rfl | true => ?_
  simp only [Bool.true_eq_false, ite_false, hk']
  cases W.isNone a.cls with | false => rfl | true => ?_
  cases W.isNone a.indent with | false => rfl | true => ?_
  cases W.isNone a.separators with | false => rfl | true => ?_
  cases W.isNone a.default with | false => rfl | true => ?_
  simp only [Bool.true_eq_false, ite_false]; rw [ok_bind' h5]
  cases b5 <;> rfl

theorem badKw_skip {O : Type} (cls : String) (ps : List String) (sg : String → Option String) (hs : "self" ∉ ps) :
    ∀ (good rest : List (String × O)), (∀ p ∈ good, p.1 ∈ ps) → badKw cls ps sg (good ++ rest) = badKw cls ps sg rest
  | [], _, _ => rfl
  | (k, v) :: t, rest, h => by
    have hk : k ∈ ps := h (k, v) (by simp)
    have h0 : k ≠ "self" := fun e => hs (e ▸ hk)
    simp only [List.cons_append, badKw, h0, hk, ite_true, ite_false]
    exact badKw_skip cls ps sg hs t rest fun p hp => h p (by simp [hp])

theorem badKw_bad {O : Type} (cls : String) (ps : List String) (sg : String → Option String) (name : String) (v : O)
    (rest : List (String × O)) (h0 : name ≠ "self") (hn : name ∉ ps) : badKw cls ps sg ((name, v) :: rest) =
      some (.typeError (match sg name with
        | some w => cls ++ ".__init__() got an unexpected keyword argument '" ++ name ++ "'. Did you mean '" ++ w ++ "'?"
        | none => cls ++ ".__init__() got an unexpected keyword argument '" ++ name ++ "'")) := by
  simp only [badKw, h0, hn, ite_false]
  cases sg name <;> simp [toString, String.append_assoc]

theorem unknownKw_proven : UnknownKw := by
  intro σ O W sg x v name s h0
  refine ⟨fun a rest hr ht hn hc hk => ?_, fun a strict rest hr hp hn hc hst hk => ?_⟩
  · have e : ∀ meth, encodeVia W meth x a s = (.error (.py (.typeError (match sg name with
        | some w => "JSONEncoder" ++ ".__init__() got an unexpected keyword argument '" ++ name ++ "'. Did you mean '" ++ w ++ "'?"
        | none => "JSONEncoder" ++ ".__init__() got an unexpected keyword argument '" ++ name ++ "'"))), s) := by
      intro meth
      rw [encodeVia, ok_bind' (fastDump_kw W a ht (by simp [hk]) s)]
      simp only [Bool.false_eq_true, ite_false, hc, ite_true]
      refine err_bind' (hr _ _ _ ?_)
      rw [badKw_skip _ _ _ (by decide) _ _ (by simp [encParams]), hk, badKw_bad _ _ _ _ _ _ h0 hn]
    exact ⟨e _, fun fuel fp => err_bind' (e _)⟩
  · obtain ⟨h1, m, h2, h3⟩ := hp
    rw [loads, ok_bind' h1]; simp only [ite_true]
    rw [ok_bind' h2, ok_bind' h3]
    simp only [Bool.false_eq_true, ite_false]
    have hf : ¬ fastLoad W a = true := by simp [fastLoad, hk]
    simp only [decodeVia, hf, hc, ite_true, ite_false]
    refine err_bind' (hr _ _ _ ?_)
    rw [loadKws_eq, hk]
    simp only [List.append_assoc, List.cons_append]
    rw [badKw_skip _ _ _ (by decide) _ _ (fun p hp => by simp [hst p hp, initParams]), badKw_bad _ _ _ _ _ _ h0 hn]

end PyLean.JsonMod.ApiObj
