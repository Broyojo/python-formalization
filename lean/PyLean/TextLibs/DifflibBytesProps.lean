import PyLean.TextLibs.DifflibBytes

/-! `diff_bytes` (`Lib/difflib.py:1294-1322`): the whole body, over any objects and any `dfunc`. -/

namespace PyLean.TextLibs.Difflib

open PyLean

/-- `str.encode('ascii', 'surrogateescape')` one character at a time: ASCII as it is, `U+DC80..U+DCFF` as
the byte it escapes, and at any other character the `UnicodeEncodeError` for the run of non-ASCII
characters from it on. -/
def encSpec : Str → Nat → Py (List Nat)
  | [], _ => .ok []
  | c :: r, pos =>
    if c < 128 then
      match encSpec r (pos + 1) with
      | .error e => .error e
      | .ok l => .ok (c :: l)
    else if isEsc c then
      match encSpec r (pos + 1) with
      | .error e => .error e
      | .ok l => .ok ((c - 0xDC00) :: l)
    else .error (encodeErr c pos (pos + 1 + (r.takeWhile (fun x => !(x < 128))).length))

def pcons (pre : List Nat) : Py (List Nat) → Py (List Nat)
  | .error e => .error e
  | .ok l => .ok (pre ++ l)

theorem encSpec_run (t : Str) (ht : ∀ x ∈ t.head?, x < 128) :
    ∀ (u : Str) pos, (∀ x ∈ u, ¬ x < 128) →
      encSpec (u ++ t) pos =
        match u.findIdx? (fun x => !isEsc x) with
        | some k => .error (encodeErr (u.getD k 0) (pos + k) (pos + u.length))
        | none => pcons (u.map (· - 0xDC00)) (encSpec t (pos + u.length)) := by
  intro u
  induction u with
  | nil =>
    intro pos _
    simp only [List.nil_append, List.findIdx?_nil, List.map_nil, List.length_nil, Nat.add_zero]
    cases encSpec t pos <;> rfl
  | cons c u ih =>
    intro pos hu
    have hc : ¬ c < 128 := hu c (by simp)
    have hu' : ∀ x ∈ u, ¬ x < 128 := fun x hx => hu x (by simp [hx])
    have htw : (u ++ t).takeWhile (fun x => !decide (x < 128)) = u := by
      rw [List.takeWhile_append_of_pos (by intro x hx; simpa using hu' x hx)]
      cases t with
      | nil => simp
      | cons y t' =>
        have : y < 128 := ht y (by simp)
        simp [List.takeWhile_cons, this]
    show encSpec (c :: (u ++ t)) pos = _
    rw [encSpec.eq_2, if_neg hc]
    by_cases he : isEsc c = true
    · rw [if_pos he, ih (pos + 1) hu', List.findIdx?_cons]
      simp only [he, Bool.not_true, Bool.false_eq_true, if_false]
      have e2 : pos + 1 + u.length = pos + (c :: u).length := by simp; omega
      cases hf : u.findIdx? (fun x => !isEsc x) with
      | some k =>
        simp only [Option.map_some]
        have e1 : pos + 1 + k = pos + (k + 1) := by omega
        rw [e1, e2]; rfl
      | none =>
        simp only [Option.map_none]
        rw [e2]
        cases encSpec t (pos + (c :: u).length) <;> rfl
    · rw [if_neg he, htw, List.findIdx?_cons]
      simp only [show (!isEsc c) = true by simpa using he, if_true]
      have e : pos + 1 + u.length = pos + (c :: u).length := by simp; omega
      rw [e]; rfl

theorem tw_all (p : Nat → Bool) : ∀ l : List Nat, ∀ x ∈ l.takeWhile p, p x = true := by
  intro l
  induction l with
  | nil => simp
  | cons y r ih =>
    intro x hx
    rw [List.takeWhile_cons] at hx
    split at hx
    · rcases List.mem_cons.1 hx with h | h
      · subst h; assumption
      · exact ih x h
    · simp at hx

theorem dw_head (p : Nat → Bool) : ∀ l : List Nat, ∀ x ∈ (l.dropWhile p).head?, p x = false := by
  intro l
  induction l with
  | nil => simp
  | cons y r ih =>
    intro x hx
    rw [List.dropWhile_cons] at hx
    split at hx
    · exact ih x hx
    · simp at hx; subst hx; simpa using ‹¬ p y = true›

theorem tw_app (u t : List Nat) (hu : ∀ x ∈ u, ¬ x < 128) (ht : ∀ x ∈ t.head?, x < 128) :
    (u ++ t).takeWhile (fun x => !decide (x < 128)) = u := by
  induction u with
  | nil =>
    cases t with
    | nil => rfl
    | cons y t' =>
      have : y < 128 := ht y (by simp)
      simp [List.takeWhile_cons, this]
  | cons c u ih =>
    have hc : ¬ c < 128 := hu c (by simp)
    rw [List.cons_append, List.takeWhile_cons]
    simp only [hc, decide_false, Bool.not_false, if_true]
    rw [ih (fun x hx => hu x (by simp [hx]))]

theorem encodeSE_run (u t : Str) (hu : ∀ x ∈ u, ¬ x < 128) (hne : u ≠ []) (ht : ∀ x ∈ t.head?, x < 128) (pos : Nat) :
    encodeSE (u ++ t) pos =
      match u.findIdx? (fun x => !isEsc x) with
      | some k => .error (encodeErr (u.getD k 0) (pos + k) (pos + u.length))
      | none => pcons (u.map (· - 0xDC00)) (encodeSE t (pos + u.length)) := by
  obtain ⟨c, u', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc : ¬ c < 128 := hu c (by simp)
  have htw := tw_app (c :: u') t hu ht
  have hd : List.drop (c :: u').length (c :: u' ++ t) = t := List.drop_left
  rw [encodeSE.eq_def]
  dsimp only [List.cons_append] at htw hd ⊢
  rw [if_neg hc, htw, hd]
  cases u'.findIdx? (fun x => !isEsc x) <;> cases (c :: u').findIdx? (fun x => !isEsc x) <;>
    cases encodeSE t (pos + (c :: u').length) <;> rfl

theorem encodeSE_eq_spec : ∀ (n : Nat) (s : Str), s.length ≤ n → ∀ pos, encodeSE s pos = encSpec s pos := by
  intro n
  induction n with
  | zero =>
    intro s hs pos
    cases s with
    | nil => rw [encodeSE]; rfl
    | cons _ _ => simp at hs
  | succ n ih =>
    intro s hs pos
    cases s with
    | nil => rw [encodeSE]; rfl
    | cons c r =>
      by_cases hc : c < 128
      · rw [encodeSE.eq_def]
        rw [encSpec.eq_2]
        dsimp only
        rw [if_pos hc, if_pos hc, ih r (by simp at hs; omega) (pos + 1)]
        cases encSpec r (pos + 1) <;> rfl
      · have hsplit := List.takeWhile_append_dropWhile (p := fun x => !decide (x < 128)) (l := c :: r)
        have hA := tw_all (fun x => !decide (x < 128)) (c :: r)
        have hB := dw_head (fun x => !decide (x < 128)) (c :: r)
        have hne : (c :: r).takeWhile (fun x => !decide (x < 128)) ≠ [] := by
          simp [List.takeWhile_cons, hc]
        generalize (c :: r).takeWhile (fun x => !decide (x < 128)) = u at hsplit hA hne
        generalize (c :: r).dropWhile (fun x => !decide (x < 128)) = t at hsplit hB
        have hu : ∀ x ∈ u, ¬ x < 128 := fun x hx => by simpa using hA x hx
        have ht : ∀ x ∈ t.head?, x < 128 := fun x hx => by simpa using hB x hx
        rw [← hsplit] at hs ⊢
        have hul : 0 < u.length := List.length_pos_iff.2 hne
        have htl : t.length ≤ n := by simp only [List.length_append] at hs; omega
        rw [encodeSE_run u t hu hne ht, encSpec_run t ht u pos hu, ih t htl]

theorem encSpec_decode (b : List Nat) (hb : ∀ x ∈ b, x < 256) : ∀ pos, encSpec (decodeSE b) pos = .ok b := by
  induction b with
  | nil => intro; rfl
  | cons x r ih =>
    intro pos
    have hx : x < 256 := hb x (by simp)
    have hr := ih (fun y hy => hb y (by simp [hy]))
    show encSpec ((if x < 128 then x else 0xDC00 + x) :: decodeSE r) pos = _
    by_cases h : x < 128
    · simp only [h, if_true]; rw [encSpec.eq_2, if_pos h, hr]
    · simp only [h, if_false]; rw [encSpec.eq_2]
      rw [if_neg (by omega), if_pos (by simp [isEsc]; omega), hr, Nat.add_sub_cancel_left]

/-! ### The loops, declaratively -/

/-- Where the decoding of a list stops: the first item whose `decode` raises. -/
def decFirst (W : BWorld) (xs : List BObj) : Nat := xs.findIdx (fun x => (decodeObj W x).toOption.isNone)

/-- The decoded values before it. -/
def decVals (W : BWorld) (xs : List BObj) : List BObj :=
  (xs.take (decFirst W xs)).filterMap (fun x => (decodeObj W x).toOption)

/-- How it stops: that item's exception, or else how the iterator ended. -/
def decStop (W : BWorld) (xs : List BObj) (fin : Py Unit) : Py Unit :=
  match xs[decFirst W xs]? with
  | some x => (decodeObj W x).map (fun _ => ())
  | none => fin

/-- `list(map(decode, it))` read declaratively: the decoded values of the items before the first whose
`decode` raises; that exception, or else how the iterator ended, ends the list quietly if it is a
`StopIteration` and is raised otherwise. -/
def decSpec (W : BWorld) (xs : List BObj) (fin : Py Unit) : Py (List BObj) :=
  match decStop W xs fin with
  | .ok () => .ok (decVals W xs)
  | .error e => if isStop W e then .ok (decVals W xs) else .error e

/-- `for line in lines: yield line.encode(...)` read declaratively: the encodings of the lines before
the first whose `encode` raises, then that exception (a `StopIteration` becoming the PEP 479
`RuntimeError`), or else how iterating `lines` ended (a `StopIteration` being its normal end). -/
def encSpecG (W : BWorld) (ls : List BObj) (fin : Py Unit) : Gen BObj :=
  let k := ls.findIdx (fun x => (encodeObj W x).toOption.isNone)
  ((ls.take k).filterMap (fun x => (encodeObj W x).toOption),
    match ls[k]? with
    | some x =>
      match encodeObj W x with
      | .error e => .error (if isStop W e then .named "RuntimeError" "generator raised StopIteration" else e)
      | .ok _ => .ok ()
    | none =>
      match fin with
      | .ok () => .ok ()
      | .error e => if isStop W e then .ok () else .error e)

/-- What the successive `next()` calls of the generator give, from what each step does. -/
def bodySpec (W : BWorld) (dfunc : DFunc) (a b : Py (Gen BObj)) (f t fd td n lt : BObj) : Gen BObj :=
  let fail : PyExc → Gen BObj := fun e =>
    ([], .error (if isStop W e then .named "RuntimeError" "generator raised StopIteration" else e))
  match a with
  | .error e => fail e
  | .ok ga =>
    match decSpec W ga.1 ga.2 with
    | .error e => fail e
    | .ok as =>
      match b with
      | .error e => fail e
      | .ok gb =>
        match decSpec W gb.1 gb.2 with
        | .error e => fail e
        | .ok bs =>
          match [f, t, fd, td, lt].mapM (decodeObj W) with
          | .error e => fail e
          | .ok ds =>
            match dfunc as bs (ds.getD 0 f) (ds.getD 1 t) (ds.getD 2 fd) (ds.getD 3 td) n (ds.getD 4 lt) with
            | .error e => fail e
            | .ok g => encSpecG W g.1 g.2

/-- `diff_bytes(dfunc, a, b, fromfile, tofile, fromfiledate, tofiledate, n, lineterm)`,
`Lib/difflib.py:1294-1322`, for every world of objects, every `dfunc`, `a`, `b` and arguments:
* `decode(x)`: an exact `bytes`/`bytearray` gives the `str` mapping a byte below 128 to itself and any
  other byte `x` to `U+DC00 + x`; an exact `str` gives the `TypeError` with its `repr`; any other object's
  `decode` result is returned as it is, whatever it is; an exception from it that is an `AttributeError`
  (a subclass included) becomes the `TypeError` with `type(x).__name__` and `repr(x)` (or what that
  `repr` raises), and any other exception passes unchanged;
* `line.encode(...)`: a `str` gives the bytes of `encSpec` (ASCII as itself, `U+DC80..U+DCFF` as the
  byte, else the `UnicodeEncodeError` for the run); `bytes`/`bytearray` raise `AttributeError`; any other
  object's `encode` is called and its result yielded as it is;
* every `bytes` decoded then encoded gives itself back (`Inputs are losslessly converted`);
* the generator: `iter(a)`, the decoded items of `a` up to the first failure (a `StopIteration` from the
  iterator or from `decode` ending the list quietly), then the same for `b`, then the five named
  arguments in order, then `dfunc` on the results with `n` as given; the first exception on that way is
  what the first `next()` raises (a `StopIteration` as PEP 479's `RuntimeError`) and nothing is yielded;
  else the encodings of the lines `dfunc`'s result yields, up to the first that raises (raised, PEP 479
  applying) or the end of iterating it (a non-`StopIteration` from it raised).
`bytes` holds values below 256 (type invariant). -/
def DiffBytesBody : Prop :=
  (∀ W arr b, decodeObj W (.bytes arr b) = .ok (.str (b.map fun x => if x < 128 then x else 0xDC00 + x))) ∧
  (∀ W s, decodeObj W (.str s) = .error (.typeError ("all arguments must be bytes, not str (" ++
    String.ofList ((UnicodeObj.unicodeRepr s).map Char.ofNat) ++ ")"))) ∧
  (∀ W k v, W.decode k = .ok v → decodeObj W (.user k) = .ok v) ∧
  (∀ W k c m, W.decode k = .error (.named c m) → (c = "AttributeError" ∨ W.attrSub c = true) →
    decodeObj W (.user k) = .error (match W.repr k with
      | .error e' => e'
      | .ok r => .typeError ("all arguments must be bytes, not " ++ W.tyName k ++ " (" ++
          String.ofList (r.map Char.ofNat) ++ ")"))) ∧
  (∀ W k e, W.decode k = .error e → (∀ c m, e = .named c m → c ≠ "AttributeError" ∧ W.attrSub c = false) →
    decodeObj W (.user k) = .error e) ∧
  (∀ W s, encodeObj W (.str s) = match encSpec s 0 with
    | .ok l => .ok (.bytes false l)
    | .error e => .error e) ∧
  (∀ W b, encodeObj W (.bytes false b) = .error (.named "AttributeError" "'bytes' object has no attribute 'encode'")) ∧
  (∀ W b, encodeObj W (.bytes true b) = .error (.named "AttributeError" "'bytearray' object has no attribute 'encode'")) ∧
  (∀ W k, encodeObj W (.user k) = W.encode k) ∧
  (∀ W arr (b : List Nat), (∀ x ∈ b, x < 256) →
    (decodeObj W (.bytes arr b)).bind (encodeObj W) = .ok (.bytes false b)) ∧
  (∀ W e, isStop W e = true ↔ (e = .stopIteration ∨ ∃ c m, e = .named c m ∧ (c = "StopIteration" ∨ W.stopSub c = true))) ∧
  (∀ W dfunc a b f t fd td n lt, diffBytes W dfunc a b f t fd td n lt = bodySpec W dfunc a b f t fd td n lt)

theorem decFirst_ok (W : BWorld) (x : BObj) (r : List BObj) (v : BObj) (h : decodeObj W x = .ok v) :
    decFirst W (x :: r) = decFirst W r + 1 := by
  simp [decFirst, List.findIdx_cons, h, Except.toOption]

theorem decodeList_eq (W : BWorld) : ∀ (xs : List BObj) (fin : Py Unit), decodeList W xs fin = decSpec W xs fin
  | [], fin => by cases fin <;> simp [decodeList, decSpec, decStop, decVals, decFirst]
  | x :: r, fin => by
    have ih := decodeList_eq W r fin
    cases h : decodeObj W x with
    | error e =>
      have h0 : decFirst W (x :: r) = 0 := by simp [decFirst, List.findIdx_cons, h, Except.toOption]
      simp [decodeList, decSpec, decStop, decVals, h0, h, Except.map]
    | ok v =>
      have hs : decStop W (x :: r) fin = decStop W r fin := by
        simp only [decStop, decFirst_ok W x r v h, List.getElem?_cons_succ]
      have hv : decVals W (x :: r) = v :: decVals W r := by
        simp [decVals, decFirst_ok W x r v h, List.take_succ_cons, List.filterMap_cons, h, Except.toOption]
      simp only [decodeList, h]
      rw [ih]
      simp only [decSpec, hs, hv]
      cases decStop W r fin with
      | ok u => rfl
      | error e => dsimp only; cases isStop W e <;> rfl

theorem encodeLoop_eq (W : BWorld) : ∀ (ls : List BObj) (fin : Py Unit), encodeLoop W ls fin = encSpecG W ls fin
  | [], fin => by cases fin <;> simp [encodeLoop, encSpecG]
  | x :: r, fin => by
    have ih := encodeLoop_eq W r fin
    cases h : encodeObj W x with
    | error e => simp [encodeLoop, encSpecG, h, List.findIdx_cons, Except.toOption, genRaise]
    | ok v =>
      simp only [encodeLoop, h, ih]
      simp only [encSpecG, List.findIdx_cons, h, Except.toOption, Option.isNone_some, Bool.false_eq_true,
        if_false, List.take_succ_cons, List.filterMap_cons, List.getElem?_cons_succ]

theorem diffBytesBody_proven : DiffBytesBody := by
  refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun W k v h => by simp [decodeObj, h],
    fun W k c m h hc => ?_, fun W k e h hc => ?_, fun W s => ?_, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun W arr b hb => ?_, fun W e => ?_, ?_⟩
  · have : isAttr W (.named c m) = true := by
      rcases hc with hc | hc <;> simp [isAttr, hc]
    cases hr : W.repr k <;> simp [decodeObj, h, decodeCatch, this, badArg, hr]
  · have : isAttr W e = false := by
      cases e <;> simp [isAttr]
      rename_i c m
      exact ⟨(hc c m rfl).1, (hc c m rfl).2⟩
    simp [decodeObj, h, decodeCatch, this]
  · simp only [encodeObj, encodeSE_eq_spec s.length s (Nat.le_refl _)]
    cases encSpec s 0 <;> rfl
  · show (Except.ok (BObj.str (decodeSE b))).bind (encodeObj W) = _
    simp only [Except.bind, encodeObj, encodeSE_eq_spec _ _ (Nat.le_refl _), encSpec_decode b hb]
  · cases e <;> simp [isStop]
  · intro W dfunc a b f t fd td n lt
    simp only [diffBytes, dbPrelude, bodySpec, genRaise, bind, Except.bind, decodeList_eq, encodeLoop_eq,
      List.mapM_cons, List.mapM_nil, pure, Except.pure]
    cases a with
    | error e => rfl
    | ok ga =>
      dsimp only
      cases decSpec W ga.1 ga.2 with
      | error e => rfl
      | ok as =>
        dsimp only
        cases b with
        | error e => rfl
        | ok gb =>
          dsimp only
          cases decSpec W gb.1 gb.2 with
          | error e => rfl
          | ok bs =>
            dsimp only
            cases decodeObj W f <;> dsimp only <;> cases decodeObj W t <;> dsimp only <;>
              cases decodeObj W fd <;> dsimp only <;> cases decodeObj W td <;> dsimp only <;>
              cases decodeObj W lt <;> dsimp only <;> rfl

/-! ### Witnesses against wrong functions, each run on CPython 3.15.2 (`difftest/textlibs_diff.py`
`difflib_bytes_witnesses`) -/

/-- The objects of the witnesses: `.user 0` has a `decode` returning `'x'`, `.user 1` one raising
`ValueError('v')`, `.user 2` one raising `StopIteration`, `.user 4` one raising `MyAttr('v')` (a subclass of
`AttributeError`); `.user 3` has an `encode` returning `b'E'`; all have the type name `D` and the `repr`
`D!`. -/
def wW : BWorld where
  decode k := match k with
    | 0 => .ok (.str [120])
    | 1 => .error (.valueError "v")
    | 2 => .error .stopIteration
    | 4 => .error (.named "MyAttr" "v")
    | _ => .error (.named "AttributeError" "'D' object has no attribute 'decode'")
  encode k := match k with
    | 3 => .ok (.bytes false [69])
    | _ => .error (.named "AttributeError" "'D' object has no attribute 'encode'")
  tyName _ := "D"
  repr _ := .ok [68, 33]
  attrSub c := c == "MyAttr"
  stopSub _ := false

/-- `def idf(a, b, f, t, fd, td, n, lt): yield from a; yield from b; yield f; ...; yield lt`. -/
def wDf : DFunc := fun as bs f t fd td _ lt => .ok (as ++ bs ++ [f, t, fd, td, lt], .ok ())

def eB : BObj := .bytes false []
def nlB : BObj := .bytes false [10]
def tail5 : List BObj := [eB, eB, eB, eB, nlB]

/-- An object whose `decode` returns a `str` is accepted (an `isinstance(s, (bytes, bytearray))` test
instead of the call would refuse it). -/
theorem dbW_decode_duck : diffBytes wW wDf (.ok ([.user 0], .ok ())) (.ok ([], .ok ())) eB eB eB eB (.user 9) nlB =
    ([.bytes false [120]] ++ tail5, .ok ()) := by decide +kernel

/-- A `decode` raising `ValueError` passes it on (`except Exception` would turn it into `TypeError`). -/
theorem dbW_decode_other : diffBytes wW wDf (.ok ([.user 1], .ok ())) (.ok ([], .ok ())) eB eB eB eB (.user 9) nlB =
    ([], .error (.valueError "v")) := by decide +kernel

/-- A subclass of `AttributeError` is caught. -/
theorem dbW_decode_sub : diffBytes wW wDf (.ok ([.user 4], .ok ())) (.ok ([], .ok ())) eB eB eB eB (.user 9) nlB =
    ([], .error (.typeError "all arguments must be bytes, not D (D!)")) := by decide +kernel

/-- A yielded line that is not a `str` but has an `encode` is encoded by it (an `isinstance(line, str)`
test would refuse it). -/
theorem dbW_encode_duck : diffBytes wW (fun _ _ _ _ _ _ _ _ => .ok ([.user 3], .ok ())) (.ok ([], .ok ())) (.ok ([], .ok ()))
    eB eB eB eB (.user 9) nlB = ([.bytes false [69]], .ok ()) := by decide +kernel

/-- A `StopIteration` from `decode` ends the list `list(map(decode, a))` quietly. -/
theorem dbW_stop_truncates : diffBytes wW wDf (.ok ([.bytes false [97], .user 2, .bytes false [122]], .ok ()))
    (.ok ([.bytes false [113]], .ok ())) eB eB eB eB (.user 9) nlB =
    ([.bytes false [97], .bytes false [113]] ++ tail5, .ok ()) := by decide +kernel

/-- A `StopIteration` from decoding a named argument is PEP 479's `RuntimeError`. -/
theorem dbW_stop_named : diffBytes wW wDf (.ok ([], .ok ())) (.ok ([], .ok ())) (.user 2) eB eB eB (.user 9) nlB =
    ([], .error (.named "RuntimeError" "generator raised StopIteration")) := by decide +kernel


end PyLean.TextLibs.Difflib
