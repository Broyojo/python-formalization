import PyLean.TextLibs.PlistXmlWrite
import PyLean.TextLibs.PlistLeafProps

/-!
Whole-body statements of the XML writer, `Lib/plistlib.py:305-431` (3.15.2). Each gives the exact
`file.write` calls a method makes (the frames left at each, and the exact object written) and how
it ends, for every input and every number of frames left. The file's own behaviour (a
`file.write` that raises) is applied by `replay`, so these statements hold for every file.

`lineEvs r w b` are the three `file.write` calls of `writeln` on a non-empty line whose bytes are
`b`, from a writer whose fields are `w`: the indent `self._indent_level * self.indent`, the line,
`b'\n'`.
-/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs PyLean.Binary64

def nlC : Chunk := .bytes [10]
def indC (w : XW) : Chunk := w.indent.times w.level
def lineEvs (r : Nat) (w : XW) (b : List Nat) : List Ev := [(r, indC w), (r, .bytes b), (r, nlC)]

/-! ### `TW` steps -/

@[simp] theorem tw_bind {α β : Type} (m : TW α) (f : α → TW β) (w : XW) :
    (m >>= f) w = match m w with
      | (o, .error e) => (o, .error e)
      | (o, .ok (a, w')) => (o ++ (f a w').1, (f a w').2) := rfl
@[simp] theorem tw_pure {α : Type} (a : α) (w : XW) : (pure a : TW α) w = ([], .ok (a, w)) := rfl
@[simp] theorem tw_emit (r : Nat) (x : Chunk) (w : XW) : emit r x w = ([(r, x)], .ok ((), w)) := rfl
@[simp] theorem tw_getW (w : XW) : getW w = ([], .ok (w, w)) := rfl
@[simp] theorem tw_modW (f : XW → XW) (w : XW) : modW f w = ([], .ok ((), f w)) := rfl
@[simp] theorem tw_fail {α : Type} (e : PyExc) (w : XW) : (TW.fail e : TW α) w = ([], .error e) := rfl
@[simp] theorem tw_liftPy {α : Type} (p : Py α) (w : XW) : liftPy p w =
    (match p with | .ok a => ([], .ok (a, w)) | .error e => ([], .error e)) := rfl
@[simp] theorem callT_zero {α : Type} (body : Nat → TW α) : callT 0 body = TW.fail recErr := rfl
@[simp] theorem callT_succ {α : Type} (r : Nat) (body : Nat → TW α) : callT (r + 1) body = body r := rfl

theorem flatMap_ascii (s : List Nat) (h : ∀ c ∈ s, c < 128) :
    s.flatMap UnicodeObj.utf8EncodeChar = s := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    rw [List.flatMap_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [UnicodeObj.utf8EncodeChar, hc]

theorem utf8_ascii (s : List Nat) (h : ∀ c ∈ s, c < 128) : UnicodeObj.utf8Encode s .strict = .ok s := by
  unfold UnicodeObj.utf8Encode
  rw [UnicodeObj.utf8EncodeLoop_plain s .strict s
    (fun c hc => by have := h c hc; unfold UnicodeObj.isSurrogate; simp; omega) _ _ _ (by omega)]
  rw [List.nil_append, flatMap_ascii s h]

/-! ## `writeln`, :331-340 -/

/-- `writeln(line)` with `r` frames left (:331-340): with no frame left, `RecursionError`; an
empty line (`if line:` is false for `''` and `b''`) is the single call `file.write(b'\n')`; any
other line is first UTF-8 encoded if it is a `str` (`line.encode('utf-8')`, strict: a lone
surrogate raises before anything is written), then written as the three calls
`self._indent_level * self.indent`, the line's bytes, `b'\n'`. The writer's fields do not change. -/
def WritelnSpec : Prop :=
  ∀ (r : Nat) (line : Chunk) (w : XW), writelnT r line w =
    if r = 0 then ([], .error recErr)
    else if line.content = [] then ([(r - 1, nlC)], .ok ((), w))
    else match line with
      | .bytes b => (lineEvs (r - 1) w b, .ok ((), w))
      | .str s => match UnicodeObj.utf8Encode s .strict with
        | .error e => ([], .error e)
        | .ok b => (lineEvs (r - 1) w b, .ok ((), w))

theorem writelnSpec_proven : WritelnSpec := by
  intro r line w
  cases r with
  | zero => rfl
  | succ r =>
    simp only [writelnT, callT_succ, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    by_cases hc : line.content = []
    · simp [hc, nlC]
    · rw [if_neg hc]
      cases line with
      | bytes b => simp [hc, lineEvs, indC, nlC]
      | str s =>
        simp only [hc, if_true, ne_eq, not_false_eq_true, tw_bind, tw_liftPy]
        cases UnicodeObj.utf8Encode s .strict <;> simp [lineEvs, indC, nlC]

theorem writelnT_eq (r : Nat) (line : Chunk) (w : XW) : writelnT r line w =
    if r = 0 then ([], .error recErr)
    else if line.content = [] then ([(r - 1, nlC)], .ok ((), w))
    else match line with
      | .bytes b => (lineEvs (r - 1) w b, .ok ((), w))
      | .str s => match UnicodeObj.utf8Encode s .strict with
        | .error e => ([], .error e)
        | .ok b => (lineEvs (r - 1) w b, .ok ((), w)) := writelnSpec_proven r line w

/-- `writeln` of a non-empty `str` line. -/
theorem writelnT_str (r : Nat) (s : List Nat) (w : XW) (hs : s ≠ []) : writelnT (r + 1) (.str s) w =
    match UnicodeObj.utf8Encode s .strict with
    | .error e => ([], .error e)
    | .ok b => (lineEvs r w b, .ok ((), w)) := by
  rw [writelnT_eq]; simp [Chunk.content, hs]

/-! ## `begin_element`, :312-315 -/

/-- `begin_element(element)` with `r` frames left (:312-315): `RecursionError` unless `writeln`
can run (two frames); `"<%s>" % element` is UTF-8 encoded (a lone surrogate raises, nothing
written), then written at the current level; only then is the element pushed on `self.stack`
and `self._indent_level` raised by one. -/
def BeginElementSpec : Prop :=
  ∀ (r : Nat) (e : List Nat) (w : XW), beginElementT r e w =
    if r < 2 then ([], .error recErr)
    else match UnicodeObj.utf8Encode (asc "<" ++ e ++ asc ">") .strict with
      | .error ex => ([], .error ex)
      | .ok b => (lineEvs (r - 2) w b, .ok ((), { w with stack := w.stack ++ [e], level := w.level + 1 }))

theorem beginElementSpec_proven : BeginElementSpec := by
  intro r e w
  rcases r with _ | _ | r
  · rfl
  · rfl
  · rw [if_neg (by omega)]
    simp only [beginElementT, callT_succ, tw_bind, tw_modW]
    rw [writelnT_str _ _ _ (by simp [asc])]
    cases UnicodeObj.utf8Encode (asc "<" ++ e ++ asc ">") .strict <;> simp [lineEvs, indC]

/-! ## `end_element`, :317-321 -/

/-- `end_element(element)` with `r` frames left (:317-321). With assertions on: `assert
self._indent_level > 0` (`AssertionError`), then `assert self.stack.pop() == element`: an empty
stack's `pop` raises `IndexError('pop from empty list')`, a different top was already popped when
`AssertionError` is raised. Under `-O` neither runs, so nothing is popped. Then the level drops by
one and `"</%s>" % element` is written at the new level (UTF-8 encoded first). -/
def EndElementSpec : Prop :=
  ∀ (asserts : Bool) (r : Nat) (e : List Nat) (w : XW), endElementT asserts r e w =
    if r = 0 then ([], .error recErr)
    else
      let chk : Py (List (List Nat)) :=
        if ¬ asserts then .ok w.stack
        else if ¬ w.level > 0 then .error (.assertionError "")
        else match w.stack.getLast? with
          | none => .error (.indexError "pop from empty list")
          | some top => if top = e then .ok w.stack.dropLast else .error (.assertionError "")
      match chk with
      | .error ex => ([], .error ex)
      | .ok st =>
        let w' : XW := { w with level := w.level - 1, stack := st }
        if r = 1 then ([], .error recErr)
        else match UnicodeObj.utf8Encode (asc "</" ++ e ++ asc ">") .strict with
          | .error ex => ([], .error ex)
          | .ok b => (lineEvs (r - 2) w' b, .ok ((), w'))

theorem endElementSpec_proven : EndElementSpec := by
  intro a r e w
  rcases r with _ | r
  · rfl
  · rw [if_neg (by omega)]
    have tail : ∀ st : List (List Nat),
        writelnT r (.str (asc "</" ++ e ++ asc ">")) ⟨w.level - 1, st, w.indent⟩ =
        (if r + 1 = 1 then ([], .error recErr)
         else match UnicodeObj.utf8Encode (asc "</" ++ e ++ asc ">") .strict with
          | .error ex => ([], .error ex)
          | .ok b => (lineEvs (r + 1 - 2) ⟨w.level - 1, st, w.indent⟩ b,
              .ok ((), ⟨w.level - 1, st, w.indent⟩))) := by
      intro st
      rcases r with _ | r
      · rfl
      · rw [writelnT_str _ _ _ (by simp [asc])]; simp
    cases a
    · simp only [endElementT, callT_succ, tw_bind, tw_modW, Bool.false_eq_true, if_false]
      exact tail w.stack
    · simp only [endElementT, callT_succ, tw_bind, tw_getW, if_true]
      by_cases hl : w.level > 0
      · simp only [hl, not_true_eq_false, if_false, Bool.not_true]
        cases hs : w.stack.getLast? with
        | none => simp
        | some top =>
          by_cases ht : top = e
          · subst ht
            simp only [tw_bind, tw_modW, tw_pure, if_true, ne_eq, not_true_eq_false, if_false,
              List.nil_append, List.append_nil]
            exact tail w.stack.dropLast
          · simp [ht]
      · simp [hl]

/-! ## `simple_element`, :323-329 -/

/-- `simple_element(element, value=None)` with `r` frames left (:323-329): a value that is not
`None` goes through `_escape` (a Python call: its `ValueError` for control characters raises before
anything is written) and is written as `<element>escaped</element>`; `None` writes `<element/>`.
The line is UTF-8 encoded, then written at the current level; the fields do not change. -/
def SimpleElementSpec : Prop :=
  ∀ (r : Nat) (e : List Nat) (v : Option (List Nat)) (w : XW), simpleElementT r e v w =
    if r < 2 then ([], .error recErr)
    else
      let line : Py (List Nat) := match v with
        | none => .ok (asc "<" ++ e ++ asc "/>")
        | some t => match escape t with
          | .error ex => .error ex
          | .ok t' => .ok (asc "<" ++ e ++ asc ">" ++ t' ++ asc "</" ++ e ++ asc ">")
      match line with
      | .error ex => ([], .error ex)
      | .ok l => match UnicodeObj.utf8Encode l .strict with
        | .error ex => ([], .error ex)
        | .ok b => (lineEvs (r - 2) w b, .ok ((), w))

theorem simpleElementSpec_proven : SimpleElementSpec := by
  intro r e v w
  rcases r with _ | _ | r
  · rfl
  · cases v <;> rfl
  · rw [if_neg (by omega)]
    cases v with
    | none =>
      simp only [simpleElementT, callT_succ]
      rw [writelnT_str _ _ _ (by simp [asc])]
      simp
    | some t =>
      simp only [simpleElementT, callT_succ, tw_bind, tw_liftPy, call]
      cases escape t with
      | error ex => simp
      | ok t' =>
        simp only [List.nil_append]
        rw [writelnT_str _ _ _ (by simp [asc])]
        simp

/-! ## `_DumbXMLWriter.__init__`, :306-310, and `_PlistWriter.__init__`, :344-353 -/

/-- `_DumbXMLWriter.__init__(file, indent_level, indent)` (:306-310) writes nothing and sets the
fields: the level and indent given, an empty stack. -/
def DumbInitSpec : Prop :=
  ∀ (r : Nat) (level : Int) (indent : Chunk) (w : XW), dumbInitT r level indent w =
    if r = 0 then ([], .error recErr) else ([], .ok ((), ⟨level, [], indent⟩))

theorem dumbInitSpec_proven : DumbInitSpec := by
  intro r level indent w
  rcases r with _ | r <;> rfl

/-- `_PlistWriter.__init__(file, indent_level, indent, writeHeader, ...)` (:344-353): when
`writeHeader` is true, the one call `file.write(PLISTHEADER)` with the exact XML declaration and
DOCTYPE bytes; then `_DumbXMLWriter.__init__` (a Python call) sets the fields. -/
def PlistWriterInitSpec : Prop :=
  plistHeader = asc "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">\n" ∧
  ∀ (r : Nat) (hdr : Bool) (level : Int) (indent : Chunk) (w : XW),
    plistWriterInitT r hdr level indent w =
      if r = 0 then ([], .error recErr)
      else ((if hdr then [(r - 1, .bytes plistHeader)] else []),
        if r = 1 then .error recErr else .ok ((), ⟨level, [], indent⟩))

theorem plistWriterInitSpec_proven : PlistWriterInitSpec := by
  refine ⟨rfl, ?_⟩
  intro r hdr level indent w
  rcases r with _ | _ | r <;> cases hdr <;> rfl

/-! ## `write_bytes`, :395-405 -/

theorem writeLinesT_eq (r : Nat) (w : XW) (ls : List (List Nat)) :
    writeLinesT (r + 1) ls w = ((ls.filter (· ≠ [])).flatMap (lineEvs r w), .ok ((), w)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    by_cases hl : l = []
    · subst hl
      simp only [writeLinesT, ne_eq, not_true_eq_false, if_false, tw_bind, tw_pure, ih]
      simp
    · simp only [writeLinesT, tw_bind]
      rw [if_pos hl]
      simp only [tw_bind]
      rw [writelnT_eq]
      simp [Chunk.content, hl, lineEvs, ih]

/-- `write_bytes(data)` with `r` frames left (:395-405), for a `bytes` or `bytearray` (its values
below 256: type invariant). It writes `<data>` at the current level `L` (`begin_element`), drops
the level back to `L`, computes `wrapcol = max(16, 76 - len((indent * L).expandtabs()))`, writes
each non-empty line of `binascii.b2a_base64(data, wrapcol=wrapcol, newline=False)` (standard
padded base64, a newline every `wrapcol // 4 * 4` characters) at level `L`, raises the level, and
calls `end_element('data')`: with assertions on, `AssertionError` when `L + 1 <= 0`, else the pop
of the `'data'` it pushed; then `</data>` at level `L`. -/
def WriteBytesSpec : Prop :=
  ∀ (asserts : Bool) (r : Nat) (data : List Nat) (w : XW), (∀ x ∈ data, x < 256) →
    writeBytesT asserts r data w =
      if r < 3 then ([], .error recErr)
      else
        let wc : Int := max 16 (76 - ((expandTabs 0 (indC w).content).length : Int))
        let lines := (splitNl (Binascii.wraplinesC (Binascii.b2aBase64 data false)
          (wc.toNat / 4 * 4))).filter (· ≠ [])
        let o := lineEvs (r - 3) w (asc "<data>") ++ lines.flatMap (lineEvs (r - 2) w)
        if asserts ∧ ¬ (w.level + 1 > 0) then (o, .error (.assertionError ""))
        else
          let w' : XW := if asserts then w else { w with stack := w.stack ++ [asc "data"] }
          (o ++ lineEvs (r - 3) w' (asc "</data>"), .ok ((), w'))

theorem asc_data : UnicodeObj.utf8Encode (asc "<" ++ asc "data" ++ asc ">") .strict = .ok (asc "<data>") := by
  rw [utf8_ascii _ (by decide)]; rfl
theorem asc_edata : UnicodeObj.utf8Encode (asc "</" ++ asc "data" ++ asc ">") .strict = .ok (asc "</data>") := by
  rw [utf8_ascii _ (by decide)]; rfl
theorem asc_edata' : UnicodeObj.utf8Encode (asc "</" ++ (asc "data" ++ asc ">")) .strict = .ok (asc "</data>") := by
  rw [utf8_ascii _ (by decide)]; rfl

theorem lineEvs_stack (r : Nat) (w : XW) (st : List (List Nat)) :
    lineEvs r ⟨w.level, st, w.indent⟩ = lineEvs r w := rfl

theorem writeBytesSpec_proven : WriteBytesSpec := by
  intro a r data w hd
  rcases r with _ | _ | _ | r
  · rfl
  · rfl
  · simp only [writeBytesT, callT_succ, tw_bind]
    rw [show beginElementT 1 (asc "data") w = ([], .error recErr) from rfl]
    simp
  · rw [if_neg (by omega)]
    have hb := beginElementSpec_proven (r + 2) (asc "data") w
    simp only [show ¬ (r + 2 < 2) by omega, if_false, asc_data, Nat.add_sub_cancel] at hb
    have hwc : ∀ wc : Int, 16 ≤ wc → wc ≤ 76 →
        Binascii.b2aB64 (.bytes data) true wc false none =
          .ok (Binascii.wraplinesC (Binascii.b2aBase64 data false) (wc.toNat / 4 * 4)) := by
      intro wc h1 h2
      have := (encodeBase64Spec_proven).1 data wc.toNat hd (by omega)
      have hw : wrapWidth wc.toNat = wc.toNat / 4 * 4 := by
        unfold wrapWidth; rw [if_neg (by omega), if_neg (by omega)]
      simp only [encodeBase64] at this
      rw [hw, if_neg (by omega), show ((wc.toNat : Nat) : Int) = wc by omega] at this
      exact this
    have hwc' := hwc (max 16 (76 - ((expandTabs 0 (indC w).content).length : Int)))
      (by omega) (by omega)
    simp only [writeBytesT, callT_succ, tw_bind, hb, tw_modW, tw_getW, tw_liftPy, dataWrapcol]
    have hi : indC w = ({ w with stack := w.stack ++ [asc "data"], level := w.level + 1 - 1 } : XW).indent.times
        ({ w with stack := w.stack ++ [asc "data"], level := w.level + 1 - 1 } : XW).level := by
      simp [indC]
    rw [← hi, hwc']
    simp only [show r + 2 + 1 = (r + 1) + 1 + 1 from rfl, writeLinesT_eq]
    have he := endElementSpec_proven a (r + 2) (asc "data")
      { w with stack := w.stack ++ [asc "data"], level := w.level + 1 - 1 + 1 }
    rw [he]
    have hlv : w.level + 1 - 1 = w.level := by omega
    have hlv2 : w.level + 1 - 1 + 1 - 1 = w.level := by omega
    cases a
    · simp [asc_edata, asc_edata', hlv, hlv2, lineEvs_stack]
    · by_cases hl : w.level + 1 > 0
      · have hl' : w.level + 1 - 1 + 1 > 0 := by omega
        simp [hl, hl', asc_edata, asc_edata', hlv, hlv2, lineEvs_stack]
      · have hl' : ¬ (w.level + 1 - 1 + 1 > 0) := by omega
        simp [hl, hl', hlv, lineEvs_stack]


/-! ## `write_array`, :423-431, and `write_dict`, :407-421

`wv` is `self.write_value` as called from their bodies: any behaviour at all (it may write, raise,
or change the writer's fields), so these statements hold whatever `write_value` does. -/

theorem tw_assoc {α β γ : Type} (m : TW α) (f : α → TW β) (g : β → TW γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext w
  simp only [tw_bind]
  rcases m w with ⟨o, e | ⟨a, w'⟩⟩
  · rfl
  · rcases hf : f a w' with ⟨o2, e | ⟨b, w''⟩⟩
    · simp [hf]
    · simp [hf]

theorem tw_pure_bind {α β : Type} (a : α) (f : α → TW β) : (pure a >>= f) = f a := by
  funext w; simp

theorem tw_fail_bind {α β : Type} (e : PyExc) (f : α → TW β) : (TW.fail e >>= f) = TW.fail e := by
  funext w; rfl

theorem arrayLoopT_eq (wv : Nat → TW Unit) (xs : List Nat) : arrayLoopT wv xs = xs.forM wv := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show _ = (wv x >>= fun _ => xs.forM wv)
    rw [← ih]; rfl

/-- `write_array(array)` with `r` frames left (:423-431): an empty list or tuple writes
`<array/>`; otherwise `<array>` at the current level (`begin_element`: pushed, level + 1), then
`self.write_value(value)` for each item in order, the first exception stopping it, then
`end_element('array')` from the fields `write_value` left. -/
def WriteArraySpec : Prop :=
  ∀ (asserts : Bool) (r : Nat) (wv : Nat → TW Unit) (xs : List Nat) (w : XW),
    writeArrayT asserts r wv xs w =
      if r < 3 then ([], .error recErr)
      else if xs = [] then (lineEvs (r - 3) w (asc "<array/>"), .ok ((), w))
      else
        let w1 : XW := { w with stack := w.stack ++ [asc "array"], level := w.level + 1 }
        let o1 := lineEvs (r - 3) w (asc "<array>")
        match xs.forM wv w1 with
        | (o2, .error ex) => (o1 ++ o2, .error ex)
        | (o2, .ok ((), w2)) =>
          let t := endElementT asserts (r - 1) (asc "array") w2
          (o1 ++ o2 ++ t.1, t.2)

theorem writeArraySpec_proven : WriteArraySpec := by
  intro a r wv xs w
  rcases r with _ | _ | _ | r
  · rfl
  · by_cases h : xs = [] <;> simp [writeArrayT, h] <;> rfl
  · by_cases h : xs = []
    · simp only [writeArrayT, callT_succ, h, ne_eq, not_true_eq_false, if_false]; rfl
    · simp only [writeArrayT, callT_succ, h, ne_eq, not_false_eq_true, if_true, tw_bind]
      rw [show beginElementT 1 (asc "array") w = ([], .error recErr) from rfl]
      simp
  · rw [if_neg (by omega)]
    by_cases h : xs = []
    · subst h
      simp only [writeArrayT, callT_succ, ne_eq, not_true_eq_false, if_false, if_true]
      rw [simpleElementSpec_proven, if_neg (by omega)]
      simp only [utf8_ascii _ (show ∀ c ∈ asc "<" ++ asc "array" ++ asc "/>", c < 128 by decide)]
      rfl
    · rw [if_neg h]
      simp only [writeArrayT, callT_succ, h, ne_eq, not_false_eq_true, if_true, tw_bind]
      rw [beginElementSpec_proven, if_neg (by omega),
        utf8_ascii _ (show ∀ c ∈ asc "<" ++ asc "array" ++ asc ">", c < 128 by decide)]
      simp only [arrayLoopT_eq]
      rcases hm : xs.forM wv { w with stack := w.stack ++ [asc "array"], level := w.level + 1 } with
        ⟨o2, _ | ⟨⟨⟩, w2⟩⟩
      · simp [hm]; rfl
      · simp [hm]; rfl

/-- One iteration of `write_dict`'s loop (:411-417) on the item `kv`, `simple_element` called
with `r` frames left: a non-`str` key is skipped under `skipkeys` and raises otherwise; a `str`
key is written by `simple_element('key', key)`, then its value by `write_value`. -/
def dictStep (H : WHeap) (skipkeys : Bool) (r : Nat) (wv : Nat → TW Unit) (kv : Nat × Nat) : TW Unit :=
  match keyStr H kv.1 with
  | none => if skipkeys then pure () else TW.fail (.typeError "keys must be strings")
  | some ks => do simpleElementT r (asc "key") (some ks); wv kv.2

theorem dictLoopT_eq (H : WHeap) (skip : Bool) (r : Nat) (wv : Nat → TW Unit) (its : List (Nat × Nat)) :
    dictLoopT H skip r wv its = its.forM (dictStep H skip r wv) := by
  induction its with
  | nil => rfl
  | cons kv its ih =>
    obtain ⟨k, v⟩ := kv
    show _ = (dictStep H skip r wv (k, v) >>= fun _ => its.forM (dictStep H skip r wv))
    rw [← ih]
    simp only [dictLoopT, dictStep]
    cases keyStr H k with
    | none =>
      cases skip
      · simp only [Bool.false_eq_true, if_false, tw_fail_bind]
      · simp only [if_true, tw_pure_bind]
    | some ks => simp only [tw_assoc]

/-- `write_dict(d)` with `r` frames left (:407-421), for a dict or frozendict with items `items`:
an empty one writes `<dict/>`; otherwise `<dict>` (`begin_element`), then
`_dict_items(d, sort_keys, skipkeys)` (its `TypeError` for non-`str` keys when sorting), then for
each item in that order: a non-`str` key is skipped under `skipkeys` and otherwise raises
`TypeError('keys must be strings')`; a `str` key is written by `simple_element('key', key)`
(escaped) and its value by `self.write_value(value)` (`dictStep`); the first exception stops the
loop. Then
`end_element('dict')` from the fields left. -/
def WriteDictSpec : Prop :=
  ∀ (cfg : WCfg) (H : WHeap) (asserts : Bool) (r : Nat) (wv : Nat → TW Unit)
    (items : List (Nat × Nat)) (w : XW),
    writeDictT cfg H asserts r wv items w =
      if r < 3 then ([], .error recErr)
      else if items = [] then (lineEvs (r - 3) w (asc "<dict/>"), .ok ((), w))
      else
        let w1 : XW := { w with stack := w.stack ++ [asc "dict"], level := w.level + 1 }
        let o1 := lineEvs (r - 3) w (asc "<dict>")
        match dictItems H cfg items with
        | .error ex => (o1, .error ex)
        | .ok its =>
          match its.forM (dictStep H cfg.skipkeys (r - 1) wv) w1 with
          | (o2, .error ex) => (o1 ++ o2, .error ex)
          | (o2, .ok ((), w2)) =>
            let t := endElementT asserts (r - 1) (asc "dict") w2
            (o1 ++ o2 ++ t.1, t.2)

theorem writeDictSpec_proven : WriteDictSpec := by
  intro cfg H a r wv items w
  rcases r with _ | _ | _ | r
  · rfl
  · by_cases h : items = [] <;> simp [writeDictT, h] <;> rfl
  · by_cases h : items = []
    · simp only [writeDictT, callT_succ, h, ne_eq, not_true_eq_false, if_false]; rfl
    · simp only [writeDictT, callT_succ, h, ne_eq, not_false_eq_true, if_true, tw_bind]
      rw [show beginElementT 1 (asc "dict") w = ([], .error recErr) from rfl]
      simp
  · rw [if_neg (by omega)]
    by_cases h : items = []
    · subst h
      simp only [writeDictT, callT_succ, ne_eq, not_true_eq_false, if_false, if_true]
      rw [simpleElementSpec_proven, if_neg (by omega)]
      simp only [utf8_ascii _ (show ∀ c ∈ asc "<" ++ asc "dict" ++ asc "/>", c < 128 by decide)]
      rfl
    · rw [if_neg h]
      simp only [writeDictT, callT_succ, h, ne_eq, not_false_eq_true, if_true, tw_bind]
      rw [beginElementSpec_proven, if_neg (by omega),
        utf8_ascii _ (show ∀ c ∈ asc "<" ++ asc "dict" ++ asc ">", c < 128 by decide)]
      simp only [dictItemsR, call, tw_liftPy, Nat.add_sub_cancel]
      cases hd : dictItems H cfg items with
      | error ex => simp; rfl
      | ok its =>
        simp only [dictLoopT_eq]
        rcases hm : its.forM (dictStep H cfg.skipkeys (r + 1 + 1) wv)
            { w with stack := w.stack ++ [asc "dict"], level := w.level + 1 } with
          ⟨o2, _ | ⟨⟨⟩, w2⟩⟩
        · simp; rfl
        · simp; rfl

/-! ## `write_value`, :360-393, and `write`, :355-358 -/

/-- `write_value(value)` with `r` frames left (:360-393): the `isinstance` chain in source order.
A `str` is `simple_element('string', value)`; `True`/`False` (tested by identity before `int`)
are `<true/>`/`<false/>`; an `int` in `-2**63 <= value < 2**64` is
`simple_element('integer', '%d' % value)`, any other `int` raises `OverflowError(value)` before
writing; a `float` is `simple_element('real', repr(value))`; a dict or frozendict goes to
`write_dict`, `bytes`/`bytearray` to `write_bytes`, a `datetime` to
`simple_element('date', _date_to_string(value, self._aware_datetime))` (a Python call whose
exception comes first), a tuple or list to `write_array`; anything else (None, UID, ...) raises
`TypeError('unsupported type: %s' % type(value))`. `write_dict` and `write_array` call
`write_value` back with the frames left in their bodies. -/
def WriteValueSpec : Prop :=
  ∀ (cfg : WCfg) (H : WHeap) (asserts : Bool) (r : Nat) (c : Nat) (w : XW),
    writeValueT cfg H asserts r c w =
      if r = 0 then ([], .error recErr)
      else match H.getD c .none with
        | .str s => simpleElementT (r - 1) (asc "string") (some s) w
        | .bool true => simpleElementT (r - 1) (asc "true") none w
        | .bool false => simpleElementT (r - 1) (asc "false") none w
        | .int v =>
          if -2 ^ 63 ≤ v ∧ v < 2 ^ 64 then simpleElementT (r - 1) (asc "integer") (some (decimal v)) w
          else ([], .error (.overflowError (toString v)))
        | .float bits =>
          match floatReprB bits with
          | .error ex => ([], .error ex)
          | .ok t => simpleElementT (r - 1) (asc "real") (some t) w
        | .dict items | .fdict items => writeDictT cfg H asserts (r - 1) (writeValueT cfg H asserts (r - 2)) items w
        | .bytes b | .bytearray b => writeBytesT asserts (r - 1) b w
        | .date us off =>
          if r = 1 then ([], .error recErr)
          else match dateToString cfg.localToUtc us off cfg.awareDatetime with
            | .error ex => ([], .error ex)
            | .ok t => simpleElementT (r - 1) (asc "date") (some t) w
        | .list xs | .tuple xs => writeArrayT asserts (r - 1) (writeValueT cfg H asserts (r - 2)) xs w
        | .none => ([], .error (.typeError "unsupported type: <class 'NoneType'>"))
        | .uid _ => ([], .error (.typeError "unsupported type: <class 'plistlib.UID'>"))
        | .other _ ty => ([], .error (.typeError ("unsupported type: " ++ ty)))

theorem wv_eq (cfg : WCfg) (H : WHeap) (a : Bool) (r : Nat) :
    (fun x => match r with
      | 0 => TW.fail recErr
      | r' + 1 => writeValueT cfg H a r' x) = writeValueT cfg H a (r - 1) := by
  funext x
  rcases r with _ | r
  · rfl
  · rfl

theorem writeValueSpec_proven : WriteValueSpec := by
  intro cfg H a r c w
  rcases r with _ | r
  · rfl
  · simp only [writeValueT, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, wv_eq]
    rw [show r + 1 - 2 = r - 1 by omega]
    cases H.getD c .none with
    | bool b => cases b <;> rfl
    | float bits =>
      simp only [tw_bind, tw_liftPy]
      cases floatReprB bits <;> simp
    | date us off =>
      simp only [tw_bind, tw_liftPy, call]
      rcases r with _ | r
      · rfl
      · simp only [Nat.add_one_ne_zero, if_false]
        cases dateToString cfg.localToUtc us off cfg.awareDatetime <;> simp
    | int v =>
      dsimp only
      by_cases h : -2 ^ 63 ≤ v ∧ v < 2 ^ 64
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]; rfl
    | list xs => rcases r with _ | r <;> rfl
    | tuple xs => rcases r with _ | r <;> rfl
    | dict items => rcases r with _ | r <;> rfl
    | fdict items => rcases r with _ | r <;> rfl
    | _ => rfl

/-- `_PlistWriter.write(value)` with `r` frames left (:355-358): `<plist version="1.0">` at the
current level, then `write_value(value)`, then (unless it raised) `</plist>` at the level it
left. -/
def WriteSpec : Prop :=
  ∀ (cfg : WCfg) (H : WHeap) (asserts : Bool) (r : Nat) (root : Nat) (w : XW),
    plistWriteT cfg H asserts r root w =
      if r < 2 then ([], .error recErr)
      else
        let o1 := lineEvs (r - 2) w (asc "<plist version=\"1.0\">")
        match writeValueT cfg H asserts (r - 1) root w with
        | (o, .error ex) => (o1 ++ o, .error ex)
        | (o, .ok ((), w')) => (o1 ++ o ++ lineEvs (r - 2) w' (asc "</plist>"), .ok ((), w'))

theorem writeSpec_proven : WriteSpec := by
  intro cfg H a r root w
  rcases r with _ | _ | r
  · rfl
  · rfl
  · rw [if_neg (by omega)]
    simp only [plistWriteT, callT_succ, tw_bind]
    rw [writelnT_str _ _ _ (by simp [asc]), utf8_ascii _ (by decide)]
    simp only [Nat.add_sub_cancel]
    rcases hv : writeValueT cfg H a (r + 1) root w with ⟨o, e | ⟨⟨⟩, w'⟩⟩
    · simp
    · simp only []
      rw [writelnT_str _ _ _ (by simp [asc]), utf8_ascii _ (by decide)]
      simp

end PyLean.TextLibs.Plist
