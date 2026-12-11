import PyLean.ImportSys.MetaMsg

/-!
Properties of `RawPolicy.fold`, `Message`, `_assemble_message` and `FoldedCase.lower`/`split`
(`MetaMsg.lean`).
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-- `RawPolicy.fold` (`_adapters.py:10-17`), every branch and every raising call (the list is at
`rawFold`). Reading `self.linesep` raising propagates (1). For an exact `str` linesep `l`, a `str`
value `v` and a `str` name, the result is `name: ` + the lines of `indent(v, 8 spaces).lstrip()`
joined by `l` + the linesep read a second time (2): every continuation line keeps its 8-space
indent, the first loses its leading whitespace. A linesep that is not a `str` has its `join` read
before the value is touched: raising propagates (3). A value that is not a `str`: its
`splitlines(True)` raising propagates (4). The second read of `linesep` raising propagates (5).
The f-string's order: a name that is not a `str` is formatted BEFORE the second read, so its
`format()` raising propagates with `linesep` read only once (6); formatted, the second read
follows (7) and its exception comes after the name's formatting (8); a second linesep that is not
a `str` is formatted last, raising propagating (9). A non-`str` value: `iter()` of its
`splitlines` result (10), its drain (11) and the `''.join` (12) raising propagate. A non-`str`
linesep: the `join` call raising propagates (13); a non-`str` join result's `format()` raising
propagates (14). A fold that reads `linesep` the second time before formatting the name fails 6
(its dispatcher may raise there); reading it once fails 5. -/
def RawFoldRules : Prop :=
  ∀ (d : D S O) (M : MM S O) (fuel : Nat) (self name value : V O),
  (∀ (s s1 : S) e, d.getattr self "linesep" s = (s1, .error e) → rawFold d M fuel self name value s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) l l2 n v, d.getattr self "linesep" s = (s1, .ok (.str l)) → strCodes M value = some v →
    d.getattr self "linesep" s1 = (s2, .ok (.str l2)) → name = .str n →
    rawFold d M fuel self name value s =
      (s2, .ok (.str (n ++ u ": " ++ l.intercalate (splitlinesS ((twIndentAll eight v).dropWhile isSp)) ++ l2)))) ∧
  (∀ (s s1 s2 : S) ls e, d.getattr self "linesep" s = (s1, .ok ls) → (∀ l, ls ≠ .str l) →
    d.getattr ls "join" s1 = (s2, .error e) → rawFold d M fuel self name value s = (s2, .error e)) ∧
  (∀ (s s1 s2 : S) l e, d.getattr self "linesep" s = (s1, .ok (.str l)) → strCodes M value = none →
    callm d value "splitlines" [.bool true] [] s1 = (s2, .error e) →
    rawFold d M fuel self name value s = (s2, .error e)) ∧
  (∀ (s s1 s2 : S) l v n e, d.getattr self "linesep" s = (s1, .ok (.str l)) → strCodes M value = some v →
    name = .str n → d.getattr self "linesep" s1 = (s2, .error e) → rawFold d M fuel self name value s = (s2, .error e)) ∧
  (∀ (s s1 s2 : S) l v e, d.getattr self "linesep" s = (s1, .ok (.str l)) → strCodes M value = some v →
    (∀ t, name ≠ .str t) → d.fmt name s1 = (s2, .error e) → rawFold d M fuel self name value s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) l l2 v n, d.getattr self "linesep" s = (s1, .ok (.str l)) → strCodes M value = some v →
    (∀ t, name ≠ .str t) → d.fmt name s1 = (s2, .ok n) → d.getattr self "linesep" s2 = (s3, .ok (.str l2)) →
    rawFold d M fuel self name value s =
      (s3, .ok (.str (n ++ u ": " ++ l.intercalate (splitlinesS ((twIndentAll eight v).dropWhile isSp)) ++ l2)))) ∧
  (∀ (s s1 s2 s3 : S) l v n e, d.getattr self "linesep" s = (s1, .ok (.str l)) → strCodes M value = some v →
    (∀ t, name ≠ .str t) → d.fmt name s1 = (s2, .ok n) → d.getattr self "linesep" s2 = (s3, .error e) →
    rawFold d M fuel self name value s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 : S) l v n ls2 e, d.getattr self "linesep" s = (s1, .ok (.str l)) → strCodes M value = some v →
    name = .str n → d.getattr self "linesep" s1 = (s2, .ok ls2) → (∀ t, ls2 ≠ .str t) → d.fmt ls2 s2 = (s3, .error e) →
    rawFold d M fuel self name value s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) l sl lsv e, d.getattr self "linesep" s = (s1, .ok (.str l)) → strCodes M value = none →
    d.getattr value "splitlines" s1 = (s2, .ok sl) → d.call sl [.bool true] [] s2 = (s3, .ok lsv) →
    d.iter lsv s3 = (s4, .error e) → rawFold d M fuel self name value s = (s4, .error e)) ∧
  (∀ (s s1 s2 s3 s4 s5 : S) l sl lsv it e, d.getattr self "linesep" s = (s1, .ok (.str l)) → strCodes M value = none →
    d.getattr value "splitlines" s1 = (s2, .ok sl) → d.call sl [.bool true] [] s2 = (s3, .ok lsv) →
    d.iter lsv s3 = (s4, .ok it) → drainIt d fuel it [] s4 = (s5, .error e) → rawFold d M fuel self name value s = (s5, .error e)) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 : S) l sl lsv it xs e, d.getattr self "linesep" s = (s1, .ok (.str l)) → strCodes M value = none →
    d.getattr value "splitlines" s1 = (s2, .ok sl) → d.call sl [.bool true] [] s2 = (s3, .ok lsv) →
    d.iter lsv s3 = (s4, .ok it) → drainIt d fuel it [] s4 = (s5, .ok xs) →
    joinStrs M [] (xs.flatMap fun x => [.str eight, x]) s5 = (s6, .error e) → rawFold d M fuel self name value s = (s6, .error e)) ∧
  (∀ (s s1 s2 s3 : S) ls f v e, d.getattr self "linesep" s = (s1, .ok ls) → (∀ l, ls ≠ .str l) →
    d.getattr ls "join" s1 = (s2, .ok f) → strCodes M value = some v →
    d.call f [.tup ((splitlinesS ((twIndentAll eight v).dropWhile isSp)).map .str)] [] s2 = (s3, .error e) →
    rawFold d M fuel self name value s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) ls f v n fo e, d.getattr self "linesep" s = (s1, .ok ls) → (∀ l, ls ≠ .str l) →
    d.getattr ls "join" s1 = (s2, .ok f) → strCodes M value = some v →
    d.call f [.tup ((splitlinesS ((twIndentAll eight v).dropWhile isSp)).map .str)] [] s2 = (s3, .ok fo) →
    name = .str n → (∀ t, fo ≠ .str t) → d.fmt fo s3 = (s4, .error e) → rawFold d M fuel self name value s = (s4, .error e))

set_option maxHeartbeats 1000000 in
theorem rawFoldRules_proven : RawFoldRules (S := S) (O := O) := by
  intro d M fuel self name value
  refine ⟨fun s s1 e h => by simp [rawFold, h],
    fun s s1 s2 l l2 n v h hv h2 hn => ?_,
    fun s s1 s2 ls e h hl h2 => ?_,
    fun s s1 s2 l e h hv h2 => ?_,
    fun s s1 s2 l v n e h hv hn h2 => ?_,
    fun s s1 s2 l v e h hv hn h2 => ?_,
    fun s s1 s2 s3 l l2 v n h hv hn h2 h3 => ?_,
    fun s s1 s2 s3 l v n e h hv hn h2 h3 => ?_,
    fun s s1 s2 s3 l v n ls2 e h hv hn h2 hl h3 => ?_,
    fun s s1 s2 s3 s4 l sl lsv e h hv h2 h3 h4 => by simp [rawFold, h, twIndentV, hv, callm, h2, h3, h4],
    fun s s1 s2 s3 s4 s5 l sl lsv it e h hv h2 h3 h4 h5 => by
      simp [rawFold, h, twIndentV, hv, callm, h2, h3, h4, h5],
    fun s s1 s2 s3 s4 s5 s6 l sl lsv it xs e h hv h2 h3 h4 h5 h6 => by
      simp [rawFold, h, twIndentV, hv, callm, h2, h3, h4, h5, h6],
    fun s s1 s2 s3 ls f v e h hl h2 hv h3 => ?_,
    fun s s1 s2 s3 s4 ls f v n fo e h hl h2 hv h3 hn hf h4 => ?_⟩
  · subst hn
    simp [rawFold, h, twIndentV, hv, h2, fmtS]
  · cases ls with
    | str l => exact absurd rfl (hl l)
    | _ => simp [rawFold, h, h2]
  · simp [rawFold, h, twIndentV, hv]
    simp [callm] at h2 ⊢
    revert h2
    cases hg : d.getattr value "splitlines" s1 with
    | mk s3 r => cases r <;> simp_all
  · subst hn
    simp [rawFold, h, twIndentV, hv, h2, fmtS]
  · cases name with
    | str t => exact absurd rfl (hn t)
    | _ => simp [rawFold, h, twIndentV, hv, fmtS, h2]
  · cases name with
    | str t => exact absurd rfl (hn t)
    | _ => simp [rawFold, h, twIndentV, hv, fmtS, h2, h3]
  · cases name with
    | str t => exact absurd rfl (hn t)
    | _ => simp [rawFold, h, twIndentV, hv, fmtS, h2, h3]
  · subst hn
    cases ls2 with
    | str t => exact absurd rfl (hl t)
    | _ => simp [rawFold, h, twIndentV, hv, fmtS, h2, h3]
  · cases ls with
    | str l => exact absurd rfl (hl l)
    | _ => simp only [rawFold, RE.bind_apply, RE.pure_apply, h, h2, twIndentV, hv, h3]
  · subst hn
    have hfo : fmtS d fo = d.fmt fo := by
      cases fo with
      | str t => exact absurd rfl (hf t)
      | _ => rfl
    have hn' : fmtS d (.str n) = pure n := rfl
    cases ls with
    | str l => exact absurd rfl (hl l)
    | _ =>
      simp only [rawFold, RE.bind_apply, RE.pure_apply, h, h2, twIndentV, hv]
      simp only [h3]
      simp only [hn', RE.pure_apply]
      simp only [hfo, h4]

/-- `redent` (`_adapters.py:106-111`) and `textwrap.dedent` on the docstring's header: `'blah\n
        de-blah'` becomes `'blah\nde-blah'` (`_adapters.py:44-48`, smoke on 3.15.2). -/
theorem dedent_example : (twDedent (O := Nat) (eight ++ [98, 108, 97, 104, 10, 32, 32, 32, 32, 32, 32, 32, 32, 100, 101, 45, 98, 108, 97, 104])).toOption = some [98, 108, 97, 104, 10, 100, 101, 45, 98, 108, 97, 104] := by
  decide

/-- `Message` (`_adapters.py:78-117`), every branch. `__new__`: `object.__new__(cls)` raising
propagates (1); `vars(orig)` raising propagates (2); else the new instance's dictionary is
`orig`'s copied in (3). `redent`: an empty or unindented `str` value is returned as it is, no
state touched (4); an indented one is `dedent(8 spaces + value)` (5); another object: its truth
false (6), `in` false (7) return it; the truth, `in` or `+` raising propagate (8-10).
`_repair_headers`: no `_headers` in the instance dictionary is `KeyError('_headers')` (11);
`iter()` of it raising propagates (12); the loop: the end (13), a pair redented and kept in
order (14), a tuple of another length is the unpacking `ValueError` (15); `self._payload` raising
propagates (16); a false payload returns the pairs (17); a true one appends
`('Description', self.get_payload())` and calls `set_payload('')` (18), each raising propagating
(19-20). `__init__` stores the repaired list as `_headers` (21). -/
def MessageRules : Prop :=
  ∀ (d : D S O) (T : Ext S O) (X : MX5 S O) (MD : V O → Lens S (List (String × V O))) (fuel : Nat),
  (∀ o, (MD o).Lawful) →
  (∀ (s s1 : S) cls orig e, X.alloc cls s = (s1, .error e) → msgNew X MD cls orig s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) cls orig res e, X.alloc cls s = (s1, .ok res) → X.vars orig s1 = (s2, .error e) →
    msgNew X MD cls orig s = (s2, .error e)) ∧
  (∀ (s s1 s2 : S) cls orig res dv, X.alloc cls s = (s1, .ok res) → X.vars orig s1 = (s2, .ok dv) →
    msgNew X MD cls orig s = ((MD res).set s2 (dictUpdate ((MD res).get s2) dv), .ok res)) ∧
  (∀ (s : S) v, (v = [] ∨ strIn nlEight v = false) → redent d T X (.str v) s = (s, .ok (.str v))) ∧
  (∀ (s : S) v r, v ≠ [] → strIn nlEight v = true → twDedent (O := O) (eight ++ v) = .ok r →
    redent d T X (.str v) s = (s, .ok (.str r))) ∧
  (∀ (s s1 : S) v, (∀ t, v ≠ .str t) → d.truth v s = (s1, .ok false) → redent d T X v s = (s1, .ok v)) ∧
  (∀ (s s1 s2 : S) v, (∀ t, v ≠ .str t) → d.truth v s = (s1, .ok true) →
    T.contains (.str nlEight) v s1 = (s2, .ok false) → redent d T X v s = (s2, .ok v)) ∧
  (∀ (s s1 : S) v e, (∀ t, v ≠ .str t) → d.truth v s = (s1, .error e) → redent d T X v s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) v e, (∀ t, v ≠ .str t) → d.truth v s = (s1, .ok true) →
    T.contains (.str nlEight) v s1 = (s2, .error e) → redent d T X v s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) v e, (∀ t, v ≠ .str t) → d.truth v s = (s1, .ok true) →
    T.contains (.str nlEight) v s1 = (s2, .ok true) → T.binop "+" (.str eight) v s2 = (s3, .error e) →
    redent d T X v s = (s3, .error e)) ∧
  (∀ (s : S) self, ((MD self).get s).lookup "_headers" = none →
    msgRepair d T X MD self fuel s = (s, .error (mkEA "KeyError" [.str (u "_headers")]))) ∧
  (∀ (s s1 : S) self hs e, ((MD self).get s).lookup "_headers" = some hs → d.iter hs s = (s1, .error e) →
    msgRepair d T X MD self fuel s = (s1, .error e)) ∧
  (∀ (s s1 : S) it n acc, (d.next it s = (s1, .ok none) ∨ ∃ e : PE O, d.next it s = (s1, .error e) ∧ e.isA "StopIteration") →
    repairLoop d T X it (n + 1) acc s = (s1, .ok acc)) ∧
  (∀ (s s1 s2 : S) it n acc k v rv, d.next it s = (s1, .ok (some (.tup [k, v]))) → redent d T X v s1 = (s2, .ok rv) →
    repairLoop d T X it (n + 1) acc s = repairLoop d T X it n (acc ++ [.tup [k, rv]]) s2) ∧
  (∀ (s s1 : S) it n acc xs, d.next it s = (s1, .ok (some (.tup xs))) → xs.length ≠ 2 →
    repairLoop d T X it (n + 1) acc s = (s1, .error (if xs.length < 2
      then mkE "ValueError" s!"not enough values to unpack (expected 2, got {xs.length})"
      else mkE "ValueError" s!"too many values to unpack (expected 2, got {xs.length})"))) ∧
  (∀ (s s1 s2 s3 : S) self hs it pairs e, ((MD self).get s).lookup "_headers" = some hs → d.iter hs s = (s1, .ok it) →
    repairLoop d T X it fuel [] s1 = (s2, .ok pairs) → d.getattr self "_payload" s2 = (s3, .error e) →
    msgRepair d T X MD self fuel s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) self hs it pairs pay, ((MD self).get s).lookup "_headers" = some hs → d.iter hs s = (s1, .ok it) →
    repairLoop d T X it fuel [] s1 = (s2, .ok pairs) → d.getattr self "_payload" s2 = (s3, .ok pay) →
    d.truth pay s3 = (s4, .ok false) → msgRepair d T X MD self fuel s = (s4, .ok pairs)) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 : S) self hs it pairs pay gp r, ((MD self).get s).lookup "_headers" = some hs →
    d.iter hs s = (s1, .ok it) → repairLoop d T X it fuel [] s1 = (s2, .ok pairs) →
    d.getattr self "_payload" s2 = (s3, .ok pay) → d.truth pay s3 = (s4, .ok true) →
    callm d self "get_payload" [] [] s4 = (s5, .ok gp) → callm d self "set_payload" [.str []] [] s5 = (s6, .ok r) →
    msgRepair d T X MD self fuel s = (s6, .ok (pairs ++ [.tup [.str (u "Description"), gp]]))) ∧
  (∀ (s s1 s2 s3 s4 s5 : S) self hs it pairs pay e, ((MD self).get s).lookup "_headers" = some hs →
    d.iter hs s = (s1, .ok it) → repairLoop d T X it fuel [] s1 = (s2, .ok pairs) →
    d.getattr self "_payload" s2 = (s3, .ok pay) → d.truth pay s3 = (s4, .ok true) →
    callm d self "get_payload" [] [] s4 = (s5, .error e) → msgRepair d T X MD self fuel s = (s5, .error e)) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 : S) self hs it pairs pay gp e, ((MD self).get s).lookup "_headers" = some hs →
    d.iter hs s = (s1, .ok it) → repairLoop d T X it fuel [] s1 = (s2, .ok pairs) →
    d.getattr self "_payload" s2 = (s3, .ok pay) → d.truth pay s3 = (s4, .ok true) →
    callm d self "get_payload" [] [] s4 = (s5, .ok gp) → callm d self "set_payload" [.str []] [] s5 = (s6, .error e) →
    msgRepair d T X MD self fuel s = (s6, .error e)) ∧
  (∀ (s s1 : S) self hs, msgRepair d T X MD self fuel s = (s1, .ok hs) →
    msgInit d T X MD self fuel s = ((MD self).set s1 (dictSet ((MD self).get s1) "_headers" (.tup hs)), .ok ()))

theorem messageRules_proven : MessageRules (S := S) (O := O) := by
  intro d T X MD fuel hMD
  refine ⟨fun s s1 cls orig e h => by simp [msgNew, h],
    fun s s1 s2 cls orig res e h h2 => by simp [msgNew, h, h2],
    fun s s1 s2 cls orig res dv h h2 => by simp [msgNew, rdL, wrL, h, h2],
    fun s v hv => ?_,
    fun s v r hv hi hd => by simp [redent, hv, hi, hd],
    fun s s1 v hv h => ?_,
    fun s s1 s2 v hv h h2 => ?_,
    fun s s1 v e hv h => ?_,
    fun s s1 s2 v e hv h h2 => ?_,
    fun s s1 s2 s3 v e hv h h2 h3 => ?_,
    fun s self h => by simp [msgRepair, rdL, h],
    fun s s1 self hs e h h2 => by simp [msgRepair, rdL, h, h2],
    fun s s1 it n acc h => ?_,
    fun s s1 s2 it n acc k v rv h h2 => by simp [repairLoop, pyNext, catchC, unpack2, h, h2],
    fun s s1 it n acc xs h hx => ?_,
    fun s s1 s2 s3 self hs it pairs e h h2 h3 h4 => by simp [msgRepair, rdL, h, h2, h3, h4],
    fun s s1 s2 s3 s4 self hs it pairs pay h h2 h3 h4 h5 => by simp [msgRepair, rdL, h, h2, h3, h4, h5],
    fun s s1 s2 s3 s4 s5 s6 self hs it pairs pay gp r h h2 h3 h4 h5 h6 h7 => by
      simp [msgRepair, rdL, h, h2, h3, h4, h5, h6, h7],
    fun s s1 s2 s3 s4 s5 self hs it pairs pay e h h2 h3 h4 h5 h6 => by
      simp [msgRepair, rdL, h, h2, h3, h4, h5, h6],
    fun s s1 s2 s3 s4 s5 s6 self hs it pairs pay gp e h h2 h3 h4 h5 h6 h7 => by
      simp [msgRepair, rdL, h, h2, h3, h4, h5, h6, h7],
    fun s s1 self hs h => by simp [msgInit, rdL, wrL, h]⟩
  · rcases hv with hv | hv
    · subst hv; simp [redent]
    · simp [redent, hv]
  · cases v with
    | str t => exact absurd rfl (hv t)
    | _ => simp [redent, h]
  · cases v with
    | str t => exact absurd rfl (hv t)
    | _ => simp [redent, h, h2]
  · cases v with
    | str t => exact absurd rfl (hv t)
    | _ => simp [redent, h]
  · cases v with
    | str t => exact absurd rfl (hv t)
    | _ => simp [redent, h, h2]
  · cases v with
    | str t => exact absurd rfl (hv t)
    | _ => simp [redent, h, h2, h3]
  · rcases h with h | ⟨e, h, he⟩
    · simp [repairLoop, pyNext, catchC, h]
    · simp [repairLoop, pyNext, catchC, h, he]
  · rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
    · simp [repairLoop, pyNext, catchC, unpack2, h]
    · simp [repairLoop, pyNext, catchC, unpack2, h]
    · simp at hx
    · have h3 : ¬ (r.length + 1 + 1 + 1 < 2) := by omega
      simp [repairLoop, pyNext, catchC, unpack2, h, h3]

/-- `Message(orig)` end to end (`type_call`): for an original whose `vars()` is `dv` with
`_headers` `hs`, the new message's dictionary is `dv` copied, then `_headers` replaced, in place,
by the repaired list (the pairs redented, plus `('Description', payload)` when the payload was
true); `orig` itself is never written. -/
def MessageCallRules : Prop :=
  ∀ (d : D S O) (T : Ext S O) (X : MX5 S O) (MD : V O → Lens S (List (String × V O))) (fuel : Nat)
    (s s1 s2 s3 : S) cls orig res dv hs,
  (∀ o, (MD o).Lawful) →
  X.alloc cls s = (s1, .ok res) → X.vars orig s1 = (s2, .ok dv) →
  msgRepair d T X MD res fuel ((MD res).set s2 (dictUpdate ((MD res).get s2) dv)) = (s3, .ok hs) →
  msgCall d T X MD cls orig fuel s = ((MD res).set s3 (dictSet ((MD res).get s3) "_headers" (.tup hs)), .ok res)

theorem messageCallRules_proven : MessageCallRules (S := S) (O := O) := by
  intro d T X MD fuel s s1 s2 s3 cls orig res dv hs hMD h h2 h3
  simp [msgCall, msgNew, msgInit, rdL, wrL, h, h2, h3]

/-- `Message.as_string()` (`_adapters.py:119-120`): `RawPolicy()` raising propagates (1); else the
parent's `as_string` with that policy, every header folded by `RawPolicy.fold` on it (2). A
`super().as_string()` with the default policy (a different fold) fails 2. -/
def AsStringRules : Prop :=
  ∀ (d : D S O) (M : MM S O) (X : MX5 S O) (fuel : Nat) (self : V O),
  (∀ (s s1 : S) e, X.rawPolicy s = (s1, .error e) → msgAsString d M X fuel self s = (s1, .error e)) ∧
  (∀ (s s1 : S) p, X.rawPolicy s = (s1, .ok p) →
    msgAsString d M X fuel self s = X.emailAsString self p (fun n v => rawFold d M fuel p n v) s1)

theorem asStringRules_proven : AsStringRules (S := S) (O := O) := by
  intro d M X fuel self
  exact ⟨fun s s1 e h => by simp [msgAsString, h], fun s s1 p h => by simp [msgAsString, h]⟩

/-- `Distribution._assemble_message(text)` (`__init__.py:545-550`): the `_adapters` import
raising propagates (1); `email.message_from_string` raising propagates (2); else `Message` of
the parsed message (3). -/
def AssembleRules : Prop :=
  ∀ (d : D S O) (T : Ext S O) (X : MX5 S O) (MD : V O → Lens S (List (String × V O))) (msgCls text : V O) (fuel : Nat),
  (∀ (s s1 : S) e, X.impAdapters s = (s1, .error e) → assembleMessage d T X MD msgCls text fuel s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) e, X.impAdapters s = (s1, .ok ()) → X.msgFromString text s1 = (s2, .error e) →
    assembleMessage d T X MD msgCls text fuel s = (s2, .error e)) ∧
  (∀ (s s1 s2 : S) parsed, X.impAdapters s = (s1, .ok ()) → X.msgFromString text s1 = (s2, .ok parsed) →
    assembleMessage d T X MD msgCls text fuel s = msgCall d T X MD msgCls parsed fuel s2)

theorem assembleRules_proven : AssembleRules (S := S) (O := O) := by
  intro d T X MD msgCls text fuel
  exact ⟨fun s s1 e h => by simp [assembleMessage, h],
    fun s s1 s2 e h h2 => by simp [assembleMessage, h, h2],
    fun s s1 s2 parsed h h2 => by simp [assembleMessage, h, h2]⟩

/-! ### `FoldedCase.lower` -/

/-- Every link of the instance's `lower` cache holds `str.lower` of the instance. -/
def FcInv (C : V O → Lens S (Option (Lru O))) (self : V O) (sv : UStr) (s : S) : Prop :=
  ∀ p ∈ ((fcLL C self).get s).ents, p.2 = .str (lowerS sv)

theorem fcLL_lawful (C : V O → Lens S (Option (Lru O))) (self : V O) (hC : (C self).Lawful) :
    (fcLL C self).Lawful := by
  obtain ⟨gs, ss⟩ := hC
  exact ⟨fun s t => by simp [fcLL, gs], fun s t t' => by simp [fcLL, ss]⟩

/-- `FoldedCase.lower()` (`_text.py:90-92`): from a state where the instance's cache (if any) holds
only its lower-cased text (initially none), the call returns `str.lower` of the instance and
keeps that invariant (1); a second call then hits the cache, returning the same object without
calling `str.lower` again (2). A `lower` returning the instance itself fails 1; one without the
per-instance cache fails 2 (a hit must not run the method: `lruCall`'s hit path). -/
def FcLowerRules : Prop :=
  ∀ (K : V O → V O → Bool) (C : V O → Lens S (Option (Lru O))) (self : V O) (sv : UStr),
  (C self).Lawful →
  (∀ (s s1 : S) r, FcInv C self sv s → fcLower K C self sv s = (s1, r) →
    r = .ok (.str (lowerS sv)) ∧ FcInv C self sv s1) ∧
  (∀ (s s1 : S) r, K (lruKey []) (lruKey []) = true → fcLower K C self sv s = (s1, .ok r) →
    fcLower K C self sv s1 = ((fcLL C self).set s1 (lruTouch K ((fcLL C self).get s1) (lruKey []) r), .ok r))

theorem fcLower_ensure (K : V O → V O → Bool) (C : V O → Lens S (Option (Lru O))) (self : V O) (sv : UStr)
    (hC : (C self).Lawful) (s : S) : ∃ s', fcLower K C self sv s =
      lruCall K 128 (fcLL C self) (lruKey []) (pure (.str (lowerS sv))) s' ∧
      (fcLL C self).get s' = (fcLL C self).get s := by
  obtain ⟨gs, ss⟩ := hC
  cases hl : (C self).get s with
  | some c => exact ⟨s, by simp [fcLower, rdL, hl], rfl⟩
  | none =>
    refine ⟨(C self).set s (some {}), by simp [fcLower, rdL, wrL, hl], ?_⟩
    simp [fcLL, gs, hl]

theorem fcLowerRules_proven : FcLowerRules (S := S) (O := O) := by
  intro K C self sv hC
  have hL := fcLL_lawful C self hC
  obtain ⟨lgs, lss⟩ := hL
  refine ⟨fun s s1 r hinv h => ?_, fun s s1 r hk h => ?_⟩
  · obtain ⟨s', hs', hg⟩ := fcLower_ensure K C self sv hC s
    rw [hs'] at h
    have hinv' : ∀ p ∈ ((fcLL C self).get s').ents, p.2 = .str (lowerS sv) := by rw [hg]; exact hinv
    revert h
    simp only [lruCall, RE.bind_apply, rdL]
    cases hf : ((fcLL C self).get s').ents.find? (fun p => K p.1 (lruKey [])) with
    | some p =>
      obtain ⟨k1, r0⟩ := p
      have hm := List.mem_of_find?_eq_some hf
      have hr0 : r0 = .str (lowerS sv) := hinv' _ hm
      simp only [wrL, RE.pure_apply]
      intro h; simp at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨by rw [hr0], ?_⟩
      intro q hq
      rw [lgs] at hq
      simp [lruTouch, List.mem_filter] at hq
      rcases hq with ⟨hq, -⟩ | hq
      · exact hinv' q hq
      · rw [hq]; exact hr0
    | none =>
      simp only [RE.pure_apply, RE.bind_apply, rdL]
      split
      · intro h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, hinv'⟩
      · split
        · simp only [wrL, RE.bind_apply, RE.pure_apply]
          intro h; simp at h; obtain ⟨rfl, rfl⟩ := h
          refine ⟨rfl, ?_⟩
          intro q hq; rw [lgs] at hq
          simp at hq
          rcases hq with hq | hq
          · exact hinv' q hq
          · rw [hq]
        · simp only [wrL, RE.bind_apply, RE.pure_apply]
          intro h; simp at h; obtain ⟨rfl, rfl⟩ := h
          refine ⟨rfl, ?_⟩
          intro q hq; rw [lgs] at hq
          simp at hq
          rcases hq with hq | hq
          · exact hinv' q (List.mem_of_mem_tail hq)
          · rw [hq]
  · obtain ⟨s', hs', hg⟩ := fcLower_ensure K C self sv hC s
    rw [hs'] at h
    have hfind := lru_find_after K 128 (fcLL C self) (lruKey []) _ s' s1 r ⟨lgs, lss⟩ hk (fun _ => rfl) h
    cases hl : (C self).get s1 with
    | none => simp [fcLL, hl] at hfind
    | some c => simp [fcLower, rdL, hl, lruCall, wrL, hfind]

/-! ### `FoldedCase.split` -/

/-- An `IGNORECASE` test that is ASCII case folding (what sre's agrees with on ASCII letters). -/
def asciiCI (p c : Nat) : Bool :=
  let f := fun x => if 65 ≤ x ∧ x ≤ 90 then x + 32 else x
  f p == f c

/-- `FoldedCase.split` (`_text.py:97-99`), every branch. An `int` (any non-bytes-like non-`str`)
splitter is `re.escape`'s `TypeError` (1); a `str` splitter with a `maxsplit` that is not an
`int` fails its conversion (2), one past `Py_ssize_t` is `OverflowError` (3); a bytes-like
splitter, after `maxsplit` converts, is the bytes pattern's `TypeError` on a `str` (4); else
the split of the instance's text by the literal case-insensitively (5). The split: a negative
`maxsplit` does not split at all (6); no match anywhere gives the whole text (7); the
docstring-style cases (8, smoke on 3.15.2): `FoldedCase('hello world').split('O')` is
`['hell', ' w', 'rld']` (case-insensitive), `FoldedCase('aXbxc').split('x', 1)` is
`['a', 'bxc']`, `split('')` of `'abc'` is `['', 'a', 'b', 'c', '']` and with `maxsplit=2`
`['', 'a', 'bc']`. A case-sensitive split fails 8. -/
def FcSplitRules : Prop :=
  ∀ (M : MM S O) (X : MX5 S O) (ci : Nat → Nat → Bool) (self : UStr),
  (∀ (s : S) i mx, fcSplit M X ci self (.int i) mx s =
    (s, .error (mkE "TypeError" s!"~decoding to str: need a bytes-like object, {"int"} found"))) ∧
  (∀ (s s1 : S) p mx e, (∀ i, mx ≠ .int i) → (∀ b, mx ≠ .bool b) → X.index mx s = (s1, .error e) →
    fcSplit M X ci self (.str p) mx s = (s1, .error e)) ∧
  (∀ (s : S) p i, (i < -(2 ^ 63) ∨ 2 ^ 63 ≤ i) →
    fcSplit M X ci self (.str p) (.int i) s = (s, .error (mkE "OverflowError" "Python int too large to convert to C ssize_t"))) ∧
  (∀ (s s1 : S) o i n, M.strSub o = none → M.getBuffer o s = (s1, some n) → -(2 ^ 63) ≤ i → i < 2 ^ 63 →
    fcSplit M X ci self (.obj o) (.int i) s = (s1, .error (mkE "TypeError" "cannot use a bytes pattern on a string-like object"))) ∧
  (∀ (s : S) p i, -(2 ^ 63) ≤ i → i < 2 ^ 63 →
    fcSplit M X ci self (.str p) (.int i) s = (s, .ok (.tup ((reSplit ci p self i).map .str)))) ∧
  (∀ p (i : Int), i < 0 → reSplit ci p self i = [self]) ∧
  (∀ p, litSearch ci p self 0 false = none → reSplit ci p self 0 = [self]) ∧
  (reSplit asciiCI [79] [104, 101, 108, 108, 111, 32, 119, 111, 114, 108, 100] 0 = [[104, 101, 108, 108], [32, 119], [114, 108, 100]] ∧
   reSplit asciiCI [120] [97, 88, 98, 120, 99] 1 = [[97], [98, 120, 99]] ∧
   reSplit asciiCI [] [97, 98, 99] 0 = [[], [97], [98], [99], []] ∧
   reSplit asciiCI [] [97, 98, 99] 2 = [[], [97], [98, 99]])

theorem fcSplitRules_proven : FcSplitRules (S := S) (O := O) := by
  intro M X ci self
  refine ⟨fun s i mx => by simp [fcSplit, V.tname],
    fun s s1 p mx e h1 h2 h => ?_,
    fun s p i hi => ?_,
    fun s s1 o i n h h2 hi1 hi2 => ?_,
    fun s p i hi1 hi2 => ?_,
    fun p i hi => ?_,
    fun p h => ?_,
    by decide⟩
  · cases mx with
    | int i => exact absurd rfl (h1 i)
    | bool b => exact absurd rfl (h2 b)
    | _ => simp [fcSplit, ssizeOf, ssizeCheck, h]
  · have h3 : (i < -9223372036854775808 ∨ 9223372036854775808 ≤ i) := by omega
    simp [fcSplit, ssizeOf, ssizeCheck, h3]
  · have h3 : ¬ (i < -9223372036854775808 ∨ 9223372036854775808 ≤ i) := by omega
    simp [fcSplit, ssizeOf, ssizeCheck, bufOf, h, h2, h3]
  · have h3 : ¬ (i < -9223372036854775808 ∨ 9223372036854775808 ≤ i) := by omega
    simp [fcSplit, ssizeOf, ssizeCheck, h3]
  · unfold reSplit
    simp [reSplitLoop]
    omega
  · unfold reSplit
    simp [reSplitLoop, h]

end PyLean.ImportSys.Meta
