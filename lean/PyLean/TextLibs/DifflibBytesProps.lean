import PyLean.TextLibs.DifflibBytes

/-! `diff_bytes` (`Lib/difflib.py:1294-1322`): the whole body, for any `dfunc`. -/

namespace PyLean.TextLibs.Difflib

open PyLean

/-- What `decode(x)` raises for an argument without `decode`. -/
def badArgErr (ty : String) : Py Str → PyExc
  | .error e => e
  | .ok rs => .typeError s!"all arguments must be bytes, not {ty} ({String.ofList (rs.map Char.ofNat)})"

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

/-- `diff_bytes(dfunc, a, b, fromfile, tofile, fromfiledate, tofiledate, n, lineterm)`, `Lib/difflib.py:1294-1322`,
for any `dfunc`, any iterables `a` and `b` and any arguments:
* every byte string, decoded, encodes back to itself, and so does any `str` made of such pieces and ASCII
  (`Inputs are losslessly converted`);
* `a` then `b` are read and decoded item by item, then the five named arguments in the order of the
  source; the first argument without `decode` raises a `TypeError` naming its type and `repr` (or what
  that `repr` raises), an iterator that raises raises the same, and `dfunc` is not called;
* otherwise `dfunc` is called once with the decoded lists and strings and the `n` it was given, and each
  line it yields is encoded as it comes (`encSpec`: the first character that is neither ASCII nor an
  escape is a `UnicodeEncodeError` for its run; an object without `encode` is an `AttributeError`), the
  lines before a failure having been yielded, and how iterating the result ends is how `diff_bytes` ends.
`bytes` is a list of values below 256 (type invariant). -/
def DiffBytesBody : Prop :=
  (∀ (b : List Nat), (∀ x ∈ b, x < 256) → ∀ pos, encodeSE (decodeSE b) pos = .ok b) ∧
  (∀ (s : Str) pos, encodeSE s pos = encSpec s pos) ∧
  (∀ (bs : List (List Nat)) (fin : Py Unit), decodeAll (bs.map .bytes) fin =
    (match fin with | .ok () => .ok (bs.map decodeSE) | .error e => .error e : Py (List Str))) ∧
  (∀ (bs : List (List Nat)) ty r rest fin, decodeAll (bs.map .bytes ++ .other ty r :: rest) fin = .error (badArgErr ty r)) ∧
  (∀ (dfunc : DFunc) (a b : Gen BArg) (args : List BArg) (n : Int),
    args.length = 5 →
    let go := diffBytes dfunc a b (args.getD 0 (.bytes [])) (args.getD 1 (.bytes [])) (args.getD 2 (.bytes []))
      (args.getD 3 (.bytes [])) n (args.getD 4 (.bytes []))
    (∀ e, decodeAll a.1 a.2 = .error e → go = ([], .error e)) ∧
    (∀ as e, decodeAll a.1 a.2 = .ok as → decodeAll b.1 b.2 = .error e → go = ([], .error e)) ∧
    (∀ as bs (pre : List (List Nat)) ty r rest, decodeAll a.1 a.2 = .ok as → decodeAll b.1 b.2 = .ok bs →
      args = pre.map .bytes ++ .other ty r :: rest → go = ([], .error (badArgErr ty r))) ∧
    (∀ as bs f t fd td lt, decodeAll a.1 a.2 = .ok as → decodeAll b.1 b.2 = .ok bs →
      args = [.bytes f, .bytes t, .bytes fd, .bytes td, .bytes lt] →
      go = encodeAll (dfunc as bs (decodeSE f) (decodeSE t) (decodeSE fd) (decodeSE td) n (decodeSE lt)).1
        (dfunc as bs (decodeSE f) (decodeSE t) (decodeSE fd) (decodeSE td) n (decodeSE lt)).2)) ∧
  (∀ (pre : List DLine) (x : DLine) (rest : List DLine) (fin : Py Unit) e,
    (∀ p ∈ pre, ∃ s, encodeLine p = .ok s) → encodeLine x = .error e →
    encodeAll (pre ++ x :: rest) fin = ((pre.filterMap (fun p => (encodeLine p).toOption)), .error e)) ∧
  (∀ (ls : List DLine) (fin : Py Unit), (∀ p ∈ ls, ∃ s, encodeLine p = .ok s) →
    encodeAll ls fin = (ls.filterMap (fun p => (encodeLine p).toOption), fin)) ∧
  (∀ s, encodeLine (.str s) = encSpec s 0) ∧
  (∀ ty, encodeLine (.other ty) = .error (.named "AttributeError" s!"'{ty}' object has no attribute 'encode'"))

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

theorem decodeAll_bytes (bs : List (List Nat)) (fin : Py Unit) : decodeAll (bs.map .bytes) fin =
    (match fin with | .ok () => .ok (bs.map decodeSE) | .error e => .error e : Py (List Str)) := by
  induction bs with
  | nil => cases fin <;> rfl
  | cons b r ih =>
    show (match decodeAll (r.map .bytes) fin with | .error e => .error e | .ok l => .ok (decodeSE b :: l) : Py (List Str)) = _
    rw [ih]; cases fin <;> rfl

theorem decodeAll_bad (bs : List (List Nat)) (ty : String) (r : Py Str) (rest : List BArg) (fin : Py Unit) :
    decodeAll (bs.map .bytes ++ .other ty r :: rest) fin = .error (badArgErr ty r) := by
  induction bs with
  | nil => cases r <;> rfl
  | cons b q ih =>
    show (match decodeAll (q.map .bytes ++ .other ty r :: rest) fin with
      | .error e => .error e | .ok l => .ok (decodeSE b :: l) : Py (List Str)) = _
    rw [ih]

theorem encodeAll_ok (ls : List DLine) (fin : Py Unit) (h : ∀ p ∈ ls, ∃ s, encodeLine p = .ok s) :
    encodeAll ls fin = (ls.filterMap (fun p => (encodeLine p).toOption), fin) := by
  induction ls with
  | nil => rfl
  | cons x r ih =>
    obtain ⟨s, hs⟩ := h x (by simp)
    have := ih (fun p hp => h p (by simp [hp]))
    simp only [encodeAll, hs, this, Gen.and, List.filterMap_cons, Except.toOption]
    rfl

theorem encodeAll_err (pre : List DLine) (x : DLine) (rest : List DLine) (fin : Py Unit) (e : PyExc)
    (h : ∀ p ∈ pre, ∃ s, encodeLine p = .ok s) (hx : encodeLine x = .error e) :
    encodeAll (pre ++ x :: rest) fin = (pre.filterMap (fun p => (encodeLine p).toOption), .error e) := by
  induction pre with
  | nil => simp [encodeAll, hx]
  | cons y r ih =>
    obtain ⟨s, hs⟩ := h y (by simp)
    have := ih (fun p hp => h p (by simp [hp]))
    simp only [List.cons_append, encodeAll, hs, this, Gen.and, List.filterMap_cons, Except.toOption]
    rfl

theorem diffBytesBody_proven : DiffBytesBody := by
  refine ⟨fun b hb pos => ?_, fun s pos => encodeSE_eq_spec s.length s (Nat.le_refl _) pos,
    decodeAll_bytes, decodeAll_bad, ?_, fun pre x rest fin e h hx => ?_, encodeAll_ok,
    fun s => by simp [encodeLine, encodeSE_eq_spec s.length s (Nat.le_refl _)], fun _ => rfl⟩
  · rw [encodeSE_eq_spec _ _ (Nat.le_refl _), encSpec_decode b hb]
  · intro dfunc a b args n hl
    refine ⟨fun e he => ?_, fun as e ha hb => ?_, fun as bs pre ty r rest ha hb hargs => ?_,
      fun as bs f t fd td lt ha hb hargs => ?_⟩
    · simp only [diffBytes, he]
    · simp only [diffBytes, ha, hb]
    · subst hargs
      have hp : pre.length < 5 := by simp at hl; omega
      match pre, hp with
      | [], _ => cases r <;> simp [diffBytes, ha, hb, decodeArg, badArgErr]
      | [p0], _ => cases r <;> simp [diffBytes, ha, hb, decodeArg, badArgErr]
      | [p0, p1], _ => cases r <;> simp [diffBytes, ha, hb, decodeArg, badArgErr]
      | [p0, p1, p2], _ => cases r <;> simp [diffBytes, ha, hb, decodeArg, badArgErr]
      | [p0, p1, p2, p3], _ => cases r <;> simp [diffBytes, ha, hb, decodeArg, badArgErr]
    · subst hargs
      simp [diffBytes, ha, hb, decodeArg]
  · simpa using encodeAll_err pre x rest fin e h hx

end PyLean.TextLibs.Difflib
