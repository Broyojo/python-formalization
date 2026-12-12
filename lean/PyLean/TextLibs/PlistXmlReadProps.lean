import PyLean.TextLibs.PlistXmlRead

/-!
Whole-body theorems for the XML reader `_PlistParser` (`PlistXmlRead.lean`), CPython 3.15.2,
`Lib/plistlib.py`: one per method, each stating the method's exact outcome from any instance
state, for every argument, every frame count and every behaviour of the parameters (expat's
event stream, `dict_type()`, `int()`, `float()`). A method that calls another names it; the
callee has its own theorem.
-/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs

theorem xbind {α β : Type} (m : XM α) (f : α → XM β) (s : XS) :
    (bind m f : XM β) s = (match m s with
      | .error e => .error e
      | .ok (a, s') => f a s') := rfl

theorem xpure {α : Type} (a : α) (s : XS) : (pure a : XM α) s = .ok (a, s) := rfl

theorem ite_app {α : Type} {c : Prop} [Decidable c] (f g : XM α) (s : XS) :
    (if c then f else g) s = if c then f s else g s := by
  split <;> rfl

theorem asc_names : asc "dict" = [100, 105, 99, 116] ∧ asc "array" = [97, 114, 114, 97, 121] ∧
    asc "key" = [107, 101, 121] ∧ asc "true" = [116, 114, 117, 101] ∧
    asc "false" = [102, 97, 108, 115, 101] ∧ asc "integer" = [105, 110, 116, 101, 103, 101, 114] ∧
    asc "real" = [114, 101, 97, 108] ∧ asc "string" = [115, 116, 114, 105, 110, 103] ∧
    asc "data" = [100, 97, 116, 97] ∧ asc "date" = [100, 97, 116, 101] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `__init__(dict_type, aware_datetime)` (:194-199): `stack = []`, `current_key = None`,
`root = None`, the two arguments stored; no `self.data` yet. So a fresh parser fed no events
returns `None`, and its first value becomes the root. -/
def XInitSpec : Prop :=
  ∀ (r : Nat) (dt : Py DKind) (aw : Bool),
    xInit r dt aw = (if r = 0 then .error recErr
      else .ok { heap := [], stack := [], key := none, root := none, data := none,
                 dictType := dt, aware := aw }) ∧
    ∀ (cv : XConv) (q : Nat) (s : XS), xInit r dt aw = .ok s →
      parseX cv (q + 1) [] none s = .ok (none, []) ∧
      ∀ (line : Nat) (v : XVal), 1 ≤ q → addObjectX q line v s = .ok ((), { s with root := some v })

theorem xInitSpec_proven : XInitSpec := by
  intro r dt aw
  refine ⟨by rcases r with _ | r <;> rfl, ?_⟩
  intro cv q s h
  rcases r with _ | r
  · cases h
  · simp only [xInit, Except.ok.injEq] at h
    subst h
    refine ⟨rfl, ?_⟩
    intro line v hq
    obtain ⟨q, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
    rfl

/-- One handler call as `parse` set them (:203-206), its state only. -/
def xStepS (cv : XConv) (r : Nat) (s : XS) (e : XEv) : Py XS :=
  match e with
  | .start n l => (handleBeginX r l n s).map Prod.snd
  | .stop n l => (handleEndX cv r l n s).map Prod.snd
  | .chars d _ => (handleDataX r d s).map Prod.snd
  | .entity _ => (handleEntityDeclX r s).map Prod.snd

/-- `parse(fileobj)` (:201-208): with `r` frames, each event expat delivers goes, in order, to
the handler set for it (`StartElementHandler = handle_begin_element`, `EndElementHandler =
handle_end_element`, `CharacterDataHandler = handle_data`, `EntityDeclHandler =
handle_entity_decl`), called with `r - 1` frames left; the first exception is raised; otherwise
`ParseFile`'s own `ExpatError`, if any; otherwise `self.root`. -/
def XParseSpec : Prop :=
  ∀ (cv : XConv) (r : Nat) (evs : List XEv) (fin : Option PyExc) (s : XS),
    parseX cv r evs fin s =
      if r = 0 then .error recErr
      else match evs.foldlM (xStepS cv (r - 1)) s with
        | .error e => .error e
        | .ok s' => match fin with
          | some e => .error e
          | none => .ok (s'.root, s'.heap)

theorem xRun_fold (cv : XConv) (r : Nat) (evs : List XEv) (s : XS) :
    xRun cv r evs s = (evs.foldlM (xStepS cv r) s).map (fun s' => ((), s')) := by
  induction evs generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [xRun, xbind, List.foldlM_cons]
    have key : ∀ x : Py (Unit × XS), x = (x.map Prod.snd).map (fun s' => ((), s')) := by
      intro x; rcases x with e | ⟨⟨⟩, s'⟩ <;> rfl
    have hstep : xStep cv r e s = (xStepS cv r s e).map (fun s' => ((), s')) := by
      cases e <;> exact key _
    rw [hstep]
    cases xStepS cv r s e with
    | error e => rfl
    | ok s' => simp only [Except.map, bind, Except.bind]; exact ih s'

theorem xParseSpec_proven : XParseSpec := by
  intro cv r evs fin s
  rcases r with _ | r
  · rfl
  · simp only [parseX, xRun_fold, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    cases evs.foldlM (xStepS cv r) s <;> rfl

/-- `handle_entity_decl(...)` (:210-214) refuses every entity declaration:
`InvalidFileException("XML entity declarations are not supported in plist files")`, whose
`__init__` (:468-469) is one more frame. -/
def XEntityDeclSpec : Prop :=
  ∀ (r : Nat) (s : XS), handleEntityDeclX r s =
    if r < 2 then .error recErr
    else .error (.named "InvalidFileException" "XML entity declarations are not supported in plist files")

theorem xEntityDeclSpec_proven : XEntityDeclSpec := by
  intro r s
  rcases r with _ | _ | r <;> rfl

/-- `handle_begin_element(element, attrs)` (:216-220): `self.data = []`, then `begin_dict` for
`dict`, `begin_array` for `array`, nothing for any other element name. -/
def XBeginElementSpec : Prop :=
  ∀ (r line : Nat) (name : List Nat) (s : XS), handleBeginX r line name s =
    if r = 0 then .error recErr
    else
      let s1 := { s with data := some [] }
      if name = [100, 105, 99, 116] then beginDictX (r - 1) line s1
      else if name = [97, 114, 114, 97, 121] then beginArrayX (r - 1) line s1
      else .ok ((), s1)

theorem xBeginElementSpec_proven : XBeginElementSpec := by
  intro r line name s
  rcases r with _ | r
  · rfl
  · obtain ⟨h1, h2, -⟩ := asc_names
    simp only [handleBeginX, xcall, xbind, xget, xset, ite_app, xpure, h1, h2, Nat.add_one_ne_zero,
      if_false, Nat.add_sub_cancel]

/-- `handle_end_element(element)` (:222-225): the method `end_<element>` for the ten element
names that have one, nothing for any other. -/
def XEndElementSpec : Prop :=
  ∀ (cv : XConv) (r line : Nat) (name : List Nat) (s : XS), handleEndX cv r line name s =
    if r = 0 then .error recErr
    else
      let q := r - 1
      if name = [100, 105, 99, 116] then endDictX q line s
      else if name = [107, 101, 121] then endKeyX q line s
      else if name = [97, 114, 114, 97, 121] then endArrayX q s
      else if name = [116, 114, 117, 101] then endTrueX q line s
      else if name = [102, 97, 108, 115, 101] then endFalseX q line s
      else if name = [105, 110, 116, 101, 103, 101, 114] then endIntegerX cv q line s
      else if name = [114, 101, 97, 108] then endRealX cv q line s
      else if name = [115, 116, 114, 105, 110, 103] then endStringX q line s
      else if name = [100, 97, 116, 97] then endDataX q line s
      else if name = [100, 97, 116, 101] then endDateX q line s
      else .ok ((), s)

theorem xEndElementSpec_proven : XEndElementSpec := by
  intro cv r line name s
  rcases r with _ | r
  · rfl
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := asc_names
    simp only [handleEndX, xcall, ite_app, xpure, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]

/-- `handle_data(data)` (:227-228) appends to `self.data` (an `AttributeError` before the first
`handle_begin_element` made it). -/
def XDataSpec : Prop :=
  ∀ (r : Nat) (d : List Nat) (s : XS), handleDataX r d s =
    if r = 0 then .error recErr
    else match s.data with
      | none => .error (.named "AttributeError" "'_PlistParser' object has no attribute 'data'")
      | some ds => .ok ((), { s with data := some (ds ++ [d]) })

theorem xDataSpec_proven : XDataSpec := by
  intro r d s
  rcases r with _ | r
  · rfl
  · cases h : s.data <;> simp [handleDataX, xcall, xbind, xget, xset, xfail, h, noDataAttr]

/-- `add_object(value)` (:230-244). With a `current_key` (`is not None`, so the empty key too):
`self.stack[-1]` (an `IndexError` on an empty stack) must be a `dict`, else
`ValueError("unexpected element at line N")`; the value is stored under the key (an equal key
keeps its place) and the key reset to `None`. Without one: on an empty stack the value becomes
`self.root` (replacing any earlier root); otherwise the top must be a `list`, which gets it
appended, else the same `ValueError`. -/
def XAddObjectSpec : Prop :=
  ∀ (r line : Nat) (v : XVal) (s : XS), addObjectX r line v s =
    if r = 0 then .error recErr
    else
      let unexpected : Py (Unit × XS) := .error (.valueError s!"unexpected element at line {line}")
      match s.key with
      | some k =>
        match s.stack.getLast? with
        | none => .error (.indexError "list index out of range")
        | some a =>
          match s.heap.getD a .other with
          | .dict items =>
            let items' := if items.any (fun p => p.1 == k)
              then items.map (fun p => if p.1 = k then (p.1, v) else p) else items ++ [(k, v)]
            .ok ((), { s with heap := s.heap.set a (.dict items'), key := none })
          | _ => unexpected
      | none =>
        match s.stack.getLast? with
        | none => .ok ((), { s with root := some v })
        | some a =>
          match s.heap.getD a .other with
          | .list xs => .ok ((), { s with heap := s.heap.set a (.list (xs ++ [v])) })
          | _ => unexpected

theorem xAddObjectSpec_proven : XAddObjectSpec := by
  intro r line v s
  rcases r with _ | r
  · rfl
  · simp only [addObjectX, xcall, xbind, xget, xset, xfail, Nat.add_one_ne_zero, if_false, strDictSet]
    rcases s with ⟨heap, stack, key, root, data, dt, aw⟩
    dsimp only
    rcases key with _ | k <;> rcases stack.getLast? with _ | a <;> dsimp only <;> try rfl
    all_goals (rcases heap.getD a .other with items | xs | _ <;> rfl)

/-- `get_data()` (:246-249): `''.join(self.data)`, and `self.data` reset to `[]`. -/
def XGetDataSpec : Prop :=
  ∀ (r : Nat) (s : XS), getDataX r s =
    if r = 0 then .error recErr
    else match s.data with
      | none => .error (.named "AttributeError" "'_PlistParser' object has no attribute 'data'")
      | some ds => .ok (ds.flatten, { s with data := some [] })

theorem xGetDataSpec_proven : XGetDataSpec := by
  intro r s
  rcases r with _ | r
  · rfl
  · cases h : s.data <;> simp [getDataX, xcall, xbind, xget, xset, xfail, h, noDataAttr] <;> rfl

theorem getData_succ (r : Nat) (s : XS) : getDataX (r + 1) s =
    match s.data with
    | none => .error (.named "AttributeError" "'_PlistParser' object has no attribute 'data'")
    | some ds => .ok (ds.flatten, { s with data := some [] }) := by
  rw [xGetDataSpec_proven]; rfl

/-- `begin_dict(attrs)` (:253-256): `self._dict_type()` (its exception first), a new empty
object at the next address, `add_object` of it, then pushed on the stack. -/
def XBeginDictSpec : Prop :=
  ∀ (r line : Nat) (s : XS), beginDictX r line s =
    if r = 0 then .error recErr
    else match s.dictType with
      | .error e => .error e
      | .ok k =>
        let c : XCont := match k with
          | .dict => .dict []
          | .list => .list []
          | .other => .other
        match addObjectX (r - 1) line (.ref s.heap.length) { s with heap := s.heap ++ [c] } with
        | .error e => .error e
        | .ok ((), s2) => .ok ((), { s2 with stack := s2.stack ++ [s.heap.length] })

theorem xBeginDictSpec_proven : XBeginDictSpec := by
  intro r line s
  rcases r with _ | r
  · rfl
  · rcases h : s.dictType with e | k
    · simp [beginDictX, xcall, xbind, xget, xlift, h]
    · simp only [beginDictX, xcall, xbind, xget, xlift, xAlloc, xset, xpure, h, Nat.add_one_ne_zero,
        if_false, Nat.add_sub_cancel]
      rcases k <;> dsimp only [emptyOf] <;> (rcases addObjectX r line _ _ with e | ⟨⟨⟩, s2⟩ <;> rfl)

/-- `end_dict()` (:258-262): a `current_key` that is a non-empty `str` (truthiness) is
`ValueError("missing value for key '<key>' at line N")`; an empty key or `None` passes, and
`self.stack.pop()` (an `IndexError` on an empty stack) drops the top. -/
def XEndDictSpec : Prop :=
  ∀ (r line : Nat) (s : XS), endDictX r line s =
    if r = 0 then .error recErr
    else match s.key with
      | some (c :: cs) =>
        .error (.valueError s!"missing value for key '{String.ofList ((c :: cs).map Char.ofNat)}' at line {line}")
      | _ =>
        if s.stack = [] then .error (.indexError "pop from empty list")
        else .ok ((), { s with stack := s.stack.dropLast })

theorem xEndDictSpec_proven : XEndDictSpec := by
  intro r line s
  rcases r with _ | r
  · rfl
  · rcases hk : s.key with _ | _ | ⟨c, cs⟩ <;>
      simp [endDictX, xcall, xbind, xget, xpop, xset, xfail, hk, cpStr] <;>
      by_cases h : s.stack = [] <;> simp [h] <;> rfl

/-- `end_key()` (:264-268): a truthy `current_key` is `ValueError("unexpected key at line N")`;
otherwise `self.stack[-1]` (an `IndexError` on an empty stack) must be a `dict`, else the same
`ValueError`; then `current_key = get_data()` (`''.join(self.data)`, which resets it). -/
def XEndKeySpec : Prop :=
  ∀ (r line : Nat) (s : XS), endKeyX r line s =
    if r = 0 then .error recErr
    else
      let bad : Py (Unit × XS) := .error (.valueError s!"unexpected key at line {line}")
      match s.key with
      | some (_ :: _) => bad
      | _ =>
        match s.stack.getLast? with
        | none => .error (.indexError "list index out of range")
        | some a =>
          match s.heap.getD a .other with
          | .dict _ =>
            if r = 1 then .error recErr
            else match s.data with
              | none => .error (.named "AttributeError" "'_PlistParser' object has no attribute 'data'")
              | some ds => .ok ((), { s with data := some [], key := some ds.flatten })
          | _ => bad

theorem xEndKeySpec_proven : XEndKeySpec := by
  intro r line s
  rcases r with _ | _ | r
  · rfl
  · simp only [endKeyX, xcall, xbind, xget, xset, xfail, getDataX, Nat.add_one_ne_zero, if_false]
    rcases s with ⟨heap, stack, key, root, data, dt, aw⟩
    dsimp only
    rcases key with _ | _ | ⟨c, cs⟩ <;> dsimp only <;> try rfl
    all_goals (rcases stack.getLast? with _ | a <;> dsimp only <;> try rfl)
    all_goals (rcases heap.getD a .other with items | xs | _ <;> rfl)
  · simp only [endKeyX, xcall, xbind, xget, xset, xfail, getDataX, Nat.add_one_ne_zero, if_false,
      show r + 1 + 1 ≠ 1 by omega]
    rcases s with ⟨heap, stack, key, root, data, dt, aw⟩
    dsimp only
    rcases key with _ | _ | ⟨c, cs⟩ <;> dsimp only <;> try rfl
    all_goals (rcases stack.getLast? with _ | a <;> dsimp only <;> try rfl)
    all_goals (rcases heap.getD a .other with items | xs | _ <;> dsimp only <;> try rfl)
    all_goals (rcases data with _ | ds <;> rfl)

/-- `begin_array(attrs)` (:270-273): a new empty list at the next address, `add_object` of it,
then pushed on the stack. -/
def XBeginArraySpec : Prop :=
  ∀ (r line : Nat) (s : XS), beginArrayX r line s =
    if r = 0 then .error recErr
    else match addObjectX (r - 1) line (.ref s.heap.length) { s with heap := s.heap ++ [.list []] } with
      | .error e => .error e
      | .ok ((), s2) => .ok ((), { s2 with stack := s2.stack ++ [s.heap.length] })

theorem xBeginArraySpec_proven : XBeginArraySpec := by
  intro r line s
  rcases r with _ | r
  · rfl
  · simp only [beginArrayX, xcall, xbind, xget, xAlloc, xset, xpure, Nat.add_one_ne_zero, if_false,
      Nat.add_sub_cancel]
    rcases addObjectX r line _ _ with e | ⟨⟨⟩, s2⟩ <;> rfl

/-- `end_array()` (:275-276): `self.stack.pop()`, with no check of what the top is (an
`IndexError` on an empty stack). -/
def XEndArraySpec : Prop :=
  ∀ (r : Nat) (s : XS), endArrayX r s =
    if r = 0 then .error recErr
    else if s.stack = [] then .error (.indexError "pop from empty list")
    else .ok ((), { s with stack := s.stack.dropLast })

theorem xEndArraySpec_proven : XEndArraySpec := by
  intro r s
  rcases r with _ | r
  · rfl
  · by_cases h : s.stack = [] <;> simp [endArrayX, xcall, xpop, xbind, xget, xset, xfail, h] <;> rfl

/-- `end_true()` (:278-279) and `end_false()` (:281-282): `add_object(True)` /
`add_object(False)`, whatever text the element held. -/
def XEndBoolSpec : Prop :=
  ∀ (r line : Nat) (s : XS),
    endTrueX r line s = (if r = 0 then .error recErr
      else addObjectX (r - 1) line (.leaf (.bool true)) s) ∧
    endFalseX r line s = (if r = 0 then .error recErr
      else addObjectX (r - 1) line (.leaf (.bool false)) s)

theorem xEndBoolSpec_proven : XEndBoolSpec := by
  intro r line s
  rcases r with _ | r <;> exact ⟨rfl, rfl⟩

/-- The common start of `end_integer`, `end_real`, `end_string`, `end_data`, `end_date`:
`self.get_data()` with the frames left in the method; on success `k` gets the text and the
state with `self.data = []`. -/
def afterData (r : Nat) (s : XS) (k : List Nat → XS → Py (Unit × XS)) : Py (Unit × XS) :=
  if r < 2 then .error recErr
  else match s.data with
    | none => .error (.named "AttributeError" "'_PlistParser' object has no attribute 'data'")
    | some ds => k ds.flatten { s with data := some [] }

/-- `end_integer()` (:284-289): the text is passed to `int(raw, 16)` when it starts with `0x` or
`0X`, else to `int(raw)` (base 10); its exception, or `add_object` of the int. -/
def XEndIntegerSpec : Prop :=
  ∀ (cv : XConv) (r line : Nat) (s : XS), endIntegerX cv r line s =
    afterData r s fun raw s1 =>
      match (if [48, 120].isPrefixOf raw || [48, 88].isPrefixOf raw then cv.int raw 16
             else cv.int raw 10) with
      | .error e => .error e
      | .ok v => addObjectX (r - 1) line (.leaf (.int v)) s1

theorem xEndIntegerSpec_proven : XEndIntegerSpec := by
  intro cv r line s
  rcases r with _ | _ | r
  · rfl
  · rfl
  · have h2 : ¬ (r + 1 + 1 < 2) := by omega
    simp only [afterData, endIntegerX, xcall, xbind, xlift, getData_succ, h2, Nat.add_one_ne_zero,
      if_false, Nat.add_sub_cancel, hexPrefix]
    cases s.data with
    | none => rfl
    | some ds =>
      simp only
      cases cv.int ds.flatten 16 <;> cases cv.int ds.flatten 10 <;>
        by_cases hc : ([48, 120].isPrefixOf ds.flatten || [48, 88].isPrefixOf ds.flatten) = true <;>
        simp [hc]

/-- `end_real()` (:291-292): `float(text)`'s exception, or `add_object` of the float. -/
def XEndRealSpec : Prop :=
  ∀ (cv : XConv) (r line : Nat) (s : XS), endRealX cv r line s =
    afterData r s fun raw s1 =>
      match cv.float raw with
      | .error e => .error e
      | .ok b => addObjectX (r - 1) line (.leaf (.real b)) s1

theorem xEndRealSpec_proven : XEndRealSpec := by
  intro cv r line s
  rcases r with _ | _ | r
  · rfl
  · rfl
  · have h2 : ¬ (r + 1 + 1 < 2) := by omega
    simp only [afterData, endRealX, xcall, xbind, xlift, getData_succ, h2, Nat.add_one_ne_zero,
      if_false, Nat.add_sub_cancel]
    cases s.data with
    | none => rfl
    | some ds =>
      simp only
      cases cv.float _ <;> rfl

/-- `end_string()` (:294-295): `add_object` of the text itself. -/
def XEndStringSpec : Prop :=
  ∀ (r line : Nat) (s : XS), endStringX r line s =
    afterData r s fun raw s1 => addObjectX (r - 1) line (.leaf (.str raw)) s1

theorem xEndStringSpec_proven : XEndStringSpec := by
  intro r line s
  rcases r with _ | _ | r
  · rfl
  · rfl
  · have h2 : ¬ (r + 1 + 1 < 2) := by omega
    simp only [afterData, endStringX, xcall, xbind, xlift, getData_succ, h2, Nat.add_one_ne_zero,
      if_false, Nat.add_sub_cancel]
    cases s.data <;> rfl

/-- `end_data()` (:297-298): `_decode_base64(text)` (a Python call: the text UTF-8 encoded, then
`binascii.a2b_base64` with its defaults; its exception), or `add_object` of the bytes. -/
def XEndDataSpec : Prop :=
  ∀ (r line : Nat) (s : XS), endDataX r line s =
    afterData r s fun raw s1 =>
      match UnicodeObj.utf8Encode raw .strict with
      | .error e => .error e
      | .ok b =>
        match Binascii.a2bB64 (.bytes b) none true .absent none false with
        | .error e => .error e
        | .ok d => addObjectX (r - 1) line (.leaf (.data d)) s1

theorem xEndDataSpec_proven : XEndDataSpec := by
  intro r line s
  rcases r with _ | _ | r
  · rfl
  · rfl
  · have h2 : ¬ (r + 1 + 1 < 2) := by omega
    simp only [afterData, endDataX, xcall, xbind, xlift, getData_succ, h2, Nat.add_one_ne_zero,
      if_false, Nat.add_sub_cancel, call, decodeBase64]
    cases s.data with
    | none => rfl
    | some ds =>
      simp only
      cases UnicodeObj.utf8Encode _ _ with
      | error e => rfl
      | ok b => simp only [bind, Except.bind]; cases Binascii.a2bB64 _ _ _ _ _ _ <;> rfl

/-- `end_date()` (:300-302): `_date_from_string(text, aware_datetime=self._aware_datetime)` (a
Python call; its exception), or `add_object` of the datetime. -/
def XEndDateSpec : Prop :=
  ∀ (r line : Nat) (s : XS), endDateX r line s =
    afterData r s fun raw s1 =>
      match dateFromString raw s.aware with
      | .error e => .error e
      | .ok o => addObjectX (r - 1) line (.leaf o) s1

theorem xEndDateSpec_proven : XEndDateSpec := by
  intro r line s
  rcases r with _ | _ | r
  · rfl
  · rfl
  · have h2 : ¬ (r + 1 + 1 < 2) := by omega
    simp only [afterData, endDateX, xcall, xbind, xlift, getData_succ, h2, Nat.add_one_ne_zero,
      if_false, Nat.add_sub_cancel, call, xget]
    cases s.data with
    | none => rfl
    | some ds =>
      simp only
      cases dateFromString _ _ <;> rfl

end PyLean.TextLibs.Plist
