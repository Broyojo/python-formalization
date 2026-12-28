import PyLean.TextLibs.Rt.Collapse
import PyLean.TextLibs.Rt.MailBack
import PyLean.TextLibs.Rt.MailDateWrong
import PyLean.TextLibs.Rt.Params2

/-! Wrong versions of `parsedate_to_datetime`, `collapse_rfc2231_value` and `decode_params` that differ in a result on actual values. -/

set_option linter.deprecated false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Rt.Mail
open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out raise lift bind_run pure_run)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def seen (r : Out St V V) : Option V × String := match r.1 with | .ok v => (some v, "") | .error (.py e) => (none, e.className ++ e.message) | .error _ => (none, "")
theorem back_at {f : V → JM St V V} (h : BackLaw f) :
    seen (f (.str (cs "Fri, 09 Nov 2001 01:08:47 -0000")) st0) = (some (stampV 1005268127 .none), "") ∧
    seen (f (.str (cs "Fri, 09 Nov 2001 01:08:47 GMT")) st0) = (some (stampV 1005268127 (fixedV 0)), "") ∧
    seen (f (.str (cs "Fri, 09 Nov 2001 01:08:47 -0130")) st0) = (some (stampV 1005268127 (fixedV (-5400))), "") := by
  obtain ⟨a, b, c, d⟩ := (h st0).2.2.2 _ _ _ _ _ _ _ fri (by decide)
  have e1 : dateText 1005268127 2001 11 9 1 8 47 (cs "-0000") = cs "Fri, 09 Nov 2001 01:08:47 -0000" := by decide +kernel
  have e2 : dateText 1005268127 2001 11 9 1 8 47 (cs "GMT") = cs "Fri, 09 Nov 2001 01:08:47 GMT" := by decide +kernel
  have e3 : dateText 1005268127 2001 11 9 1 8 47 (offText (-90)) = cs "Fri, 09 Nov 2001 01:08:47 -0130" := by decide +kernel
  have d := d (-90) (by decide) (by decide)
  rw [e1] at a; rw [e2] at c; rw [e3] at d
  exact ⟨congrArg seen a, congrArg seen c, congrArg seen d⟩
/-- `datetime.datetime(*l)` and `datetime.datetime(*l, tzinfo=z)` are `p l z`. -/
def bW3 (p : List V → V → JM St V V) : XWorld St V := { bW (parsedateTzP dtQ0) with prim := fun f l => match f, l with
  | "f(*args)", [_, .list l] => p l.items .none
  | "f(*args, tzinfo=)", [_, .list l, z] => p l.items z
  | f, l => (bW (parsedateTzP dtQ0)).prim f l }
def bW2 (c : V → List V → Option (JM St V V)) : XWorld St V := let w := bW (parsedateTzP dtQ0); { w with call := fun f l => (c f l).getD (w.call f l) }
/-- -0000 counts as UTC; the sign of the offset is the other one; day and month change their places; the time is that of UTC with the offset still there; the offset counts as minutes -/
theorem back_wrong :
    ¬BackLaw (toDatetimeP (bW3 fun l z => match l with | [.int y, .int m, .int d, .int h, .int mi, .int s] => give (newStamp y m d h mi s (if z = .none then fixedV 0 else z)) | _ => outside)) ∧
    ¬BackLaw (toDatetimeP (bW2 fun f l => match f, l with | .glob "datetime.timedelta(seconds=)", [.int i] => some (give (newDelta (-i))) | _, _ => none)) ∧
    ¬BackLaw (toDatetimeP (bW3 fun l z => match l with | [.int y, .int m, .int d, .int h, .int mi, .int s] => give (newStamp y d m h mi s z) | _ => outside)) ∧
    ¬BackLaw (toDatetimeP (bW3 fun l z => match l, z with
      | [.int y, .int m, .int d, .int h, .int mi, .int s], .cons _ (.int i) => pure (stampV (secondsTo y.toNat m.toNat d h mi s - i) (fixedV i))
      | [.int y, .int m, .int d, .int h, .int mi, .int s], z => give (newStamp y m d h mi s z)
      | _, _ => outside)) ∧
    ¬BackLaw (toDatetimeP (bW2 fun f l => match f, l with | .glob "datetime.timedelta(seconds=)", [.int i] => some (give (newDelta (60 * i))) | _, _ => none)) :=
  ⟨fun h => no (back_at h).1, fun h => no (back_at h).2.2, fun h => no (back_at h).2.1, fun h => no (back_at h).2.2, fun h => no (back_at h).2.2⟩
end PyLean.TextLibs.Rt.Mail

namespace PyLean.TextLibs.Rt.Par
open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out raise lift bind_run pure_run)
open Mail (seen st0)
local macro "no" h:term : term => `(absurd $h (by decide +kernel))

/-- The law leaves one result only. -/
theorem collapse_one {f g : ColFn} (h : CollapseLaw f) (h' : CollapseLaw g) (K : Codecs) (s : St) (e fb : PStr) (c l : Option PStr) (t : PStr) (ht : ∀ x ∈ t, x < 1114112) :
    f K (.tup (.chain [optT c, optT l, .str t]), .str e, .str fb) s = g K (.tup (.chain [optT c, optT l, .str t]), .str e, .str fb) s := by
  have a := (h K s e fb).2 c l t _ (raw_total t ht)
  have b := (h' K s e fb).2 c l t _ (raw_total t ht)
  dsimp only at a b
  cases h1 : K.look (c.getD fb) with
  | error x => rw [h1] at a b; exact a.trans b.symm
  | ok x =>
    rw [h1] at a b
    dsimp only at a b
    cases h2 : K.dec (rawEsc t) (c.getD fb) e with
    | error x => rw [h2] at a b; exact a.trans b.symm
    | ok x => rw [h2] at a b; exact a.trans b.symm
/-- Codecs for the test: `x-no` is not known, `x-bad` cannot read anything, and the text that another one gives shows the codec, `errors` and the bytes. -/
def K0 : Codecs := ⟨fun c => if c = cs "x-no" then .error (.named "LookupError" "unknown encoding: x-no") else .ok (), fun b c e => if c = cs "x-bad" then .error (.valueError "bad") else .ok (c ++ [32] ++ e ++ [32] ++ b)⟩
theorem collapse_at {f : ColFn} (h : CollapseLaw f) (c : Option PStr) (t : PStr) (ht : ∀ x ∈ t, x < 1114112) :
    seen (f K0 (.tup (.chain [optT c, .str (cs "en"), .str t]), .str (cs "replace"), .str (cs "us-ascii")) st0) =
    seen (collapseReal K0 (.tup (.chain [optT c, .str (cs "en"), .str t]), .str (cs "replace"), .str (cs "us-ascii")) st0) :=
  congrArg seen (collapse_one h collapseReal_proven.1 K0 st0 _ _ c (some (cs "en")) t ht)
def kW2 (K : Codecs) (c : V → List V → Option (JM St V V)) : XWorld St V := { kW K with call := fun f l => (c f l).getD ((kW K).call f l) }
/-- The fallback always counts; no fallback, but UTF-8, for None; the text is written in UTF-8; a codec that is not known is an exception; then the text stays in its quotes; `errors` is always strict -/
theorem collapse_wrong :
    ¬CollapseLaw (fun K a => match a with | (.tup (.chain [_, l, t]), e, fb) => collapseP (kW K) (.tup (.chain [.none, l, t]), e, fb) | a => collapseP (kW K) a) ∧
    ¬CollapseLaw (fun K a => collapseP (kW K) (a.1, a.2.1, .str (cs "utf-8"))) ∧
    ¬CollapseLaw (fun K => collapseP (kW2 K fun f l => match f, l with | .glob "bytes", [.str t, _] => some (pure (.bytes (t.flatMap fun c => if c < 128 then [c] else if c < 2048 then [192 + c / 64, 128 + c % 64] else [224 + c / 4096, 128 + c / 64 % 64, 128 + c % 64]))) | _, _ => none)) ∧
    ¬CollapseLaw (fun K => collapseP { kW K with excIs := fun _ _ => false }) ∧
    ¬CollapseLaw (fun K => collapseP (kW2 K fun f l => match f, l with | .glob "unquote", [t] => some (pure t) | _, _ => none)) ∧
    ¬CollapseLaw (fun K a => collapseP (kW K) (a.1, .str (cs "strict"), a.2.2)) :=
  ⟨fun h => no (collapse_at h (some (cs "latin-1")) (cs "a") (by decide)), fun h => no (collapse_at h none (cs "a") (by decide)), fun h => no (collapse_at h none [233] (by decide)),
   fun h => no (collapse_at h (some (cs "x-no")) (cs "a") (by decide)), fun h => no (collapse_at h (some (cs "x-no")) (cs "\"a\"") (by decide)), fun h => no (collapse_at h none (cs "a") (by decide))⟩

/-! ### `decode_params` -/

theorem pct_one {t u : PStr} (h : Pct t u) : u = hexPair t := by
  have go : ∀ {t u u'}, Pct t u → Pct t u' → u = u' := by
    intro t u u' h
    induction h generalizing u' with
    | nil => intro h'; cases h'; rfl
    | hex a b _ ih => intro h'; cases h' with
      | hex a' b' h' => rw [a] at a'; rw [b] at b'; cases a'; cases b'; rw [ih h']
      | lone n _ => rcases n _ _ _ rfl with n | n; rw [a] at n; cases n; rw [b] at n; cases n
      | char n _ => exact absurd rfl n
    | lone n _ ih => intro h'; cases h' with
      | hex a' b' _ => rcases n _ _ _ rfl with n | n; rw [a'] at n; cases n; rw [b'] at n; cases n
      | lone _ h' => rw [ih h']
      | char n _ => exact absurd rfl n
    | char n _ ih => intro h'; cases h' with
      | hex _ _ _ => exact absurd rfl n
      | lone _ _ => exact absurd rfl n
      | char _ h' => rw [ih h']
  exact go h (pct_hex _ t (Nat.le_refl _))
theorem order_one : ∀ (r r' : List Num), r.Pairwise (fun a b => a.1 ≤ b.1) → r'.Pairwise (fun a b => a.1 ≤ b.1) → (∀ k, r.filter (·.1 = k) = r'.filter (·.1 = k)) → r = r'
  | [], [], _, _, _ => rfl
  | [], b :: r', _, _, h => by have := h b.1; simp at this
  | a :: r, [], _, _, h => by have := h a.1; simp at this
  | a :: r, b :: r', p, p', h => by
    rw [List.pairwise_cons] at p p'
    have m1 : a ∈ b :: r' := (List.mem_filter.1 (show a ∈ (b :: r').filter (·.1 = a.1) by rw [← h]; simp)).1
    have m2 : b ∈ a :: r := (List.mem_filter.1 (show b ∈ (a :: r).filter (·.1 = b.1) by rw [h]; simp)).1
    have l1 : b.1 ≤ a.1 := by rcases List.mem_cons.1 m1 with e | m; rw [e]; exact Nat.le_refl _; exact p'.1 _ m
    have l2 : a.1 ≤ b.1 := by rcases List.mem_cons.1 m2 with e | m; rw [e]; exact Nat.le_refl _; exact p.1 _ m
    have e : a.1 = b.1 := Nat.le_antisymm l2 l1
    have hh := h a.1
    rw [List.filter_cons, List.filter_cons, if_pos (by simp), if_pos (by simp [e])] at hh
    obtain ⟨ab, _⟩ := List.cons.inj hh
    subst ab
    rw [order_one r r' p.2 p'.2 fun k => by
      have := h k
      rw [List.filter_cons, List.filter_cons] at this
      split at this
      · exact (List.cons.inj this).2
      · exact this]
theorem cut_one : ∀ {a a' b b' : PStr}, 39 ∉ a → 39 ∉ a' → a ++ 39 :: b = a' ++ 39 :: b' → a = a' ∧ b = b'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], c :: a', _, _, _, h', h => by simp at h h'; exact absurd h.1 h'.1
  | c :: a, [], _, _, h', _, h => by simp at h h'; exact absurd h.1.symm h'.1
  | c :: a, d :: a', _, _, h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨x, y⟩ := cut_one (fun m => h1 (List.mem_cons_of_mem _ m)) (fun m => h2 (List.mem_cons_of_mem _ m)) h.2
    exact ⟨by rw [h.1, x], y⟩
theorem split_one {t : PStr} {v v' : V} (h : Split t v) (h' : Split t v') : v = v' := by
  have two : ∀ {a b c : PStr}, t = a ++ [39] ++ b ++ [39] ++ c → 2 ≤ t.count 39 := fun e => by subst e; simp [List.count_append]; omega
  rcases h with ⟨c, e⟩ | ⟨a, b, c, h1, h2, e, ev⟩ <;> rcases h' with ⟨c', e'⟩ | ⟨a', b', c', h1', h2', e', ev'⟩
  · rw [e, e']
  · have := two e'; omega
  · have := two e; omega
  · have : a ++ 39 :: (b ++ 39 :: c) = a' ++ 39 :: (b' ++ 39 :: c') := by have := e.symm.trans e'; simpa using this
    obtain ⟨rfl, x⟩ := cut_one h1 h1' this
    obtain ⟨rfl, rfl⟩ := cut_one h2 h2' x
    rw [ev, ev']
/-- What the sections of a name give is one value only. -/
theorem joined_one {l : List Sec} {v v' : V} (h : Joined l v) (h' : Joined l v') : v = v' := by
  obtain ⟨r, us, o, n, p, e⟩ := h
  obtain ⟨r', us', o', n', p', e'⟩ := h'
  have : r = r' := order_one r r' o.1 o'.1 fun k => (o.2 k).trans (o'.2 k).symm
  subst this
  have : us = us' := by
    have go : ∀ (r : List Num) (us us' : List PStr), us.length = r.length → us'.length = r.length → (∀ p ∈ r.zip us, if p.1.2.2 = true then Pct p.1.2.1 p.2 else p.2 = p.1.2.1) →
        (∀ p ∈ r.zip us', if p.1.2.2 = true then Pct p.1.2.1 p.2 else p.2 = p.1.2.1) → us = us' := by
      intro r; induction r with
      | nil => intro us us' a b _ _; rw [List.length_eq_zero_iff.1 a, List.length_eq_zero_iff.1 b]
      | cons x r ih =>
        intro us us' a b p p'
        cases us with
        | nil => cases a
        | cons u us => cases us' with
          | nil => cases b
          | cons u' us' =>
            have h1 := p (x, u) (by simp); have h2 := p' (x, u') (by simp)
            rw [ih us us' (by simpa using a) (by simpa using b) (fun q m => p q (by simp [m])) (fun q m => p' q (by simp [m]))]
            dsimp only at h1 h2
            split at h1
            · rename_i c; rw [if_pos c] at h2; rw [pct_one h1, pct_one h2]
            · rename_i c; rw [if_neg c] at h2; rw [h1, h2]
    exact go r us us' n n' p p'
  subst this
  split at e
  · rename_i c; rw [if_pos c] at e'; exact split_one e e'
  · rename_i c; rw [if_neg c] at e'; rw [e, e']
def shortNums (l : List Par) : Bool := l.all fun p => match contMatch p.1 with | some (_, some ds) => decide (ds.length ≤ 4300) | _ => true
theorem params_one {f g : ParFn} (h : ParamsLaw f) (h' : ParamsLaw g) (F n : Nat) (s : St) (first : Par) (l : List Par) (hF : l.length + 1 < F) (hd : shortNums l = true) :
    (f F n (.list (.chain ((first :: l).map parV))) s).1 = (g F n (.list (.chain ((first :: l).map parV))) s).1 := by
  have d : ∀ p ∈ l, ∀ b ds, contMatch p.1 = some (b, some ds) → ds.length ≤ 4300 := fun p hp b ds e => by
    have := List.all_eq_true.1 hd p hp; rw [e] at this; simpa using this
  obtain ⟨vs, s1, e, n1, j⟩ := h F n s first l hF d
  obtain ⟨vs', s1', e', n1', j'⟩ := h' F n s first l hF d
  rw [e, e']
  have : vs = vs' := by
    have go : ∀ (b : List PStr) (vs vs' : List V), vs.length = b.length → vs'.length = b.length → (∀ p ∈ b.zip vs, Joined (partsOf p.1 l) p.2) → (∀ p ∈ b.zip vs', Joined (partsOf p.1 l) p.2) → vs = vs' := by
      intro b; induction b with
      | nil => intro us us' a b _ _; rw [List.length_eq_zero_iff.1 a, List.length_eq_zero_iff.1 b]
      | cons x r ih =>
        intro us us' a b p p'
        cases us with
        | nil => cases a
        | cons u us => cases us' with
          | nil => cases b
          | cons u' us' =>
            rw [ih us us' (by simpa using a) (by simpa using b) (fun q m => p q (by simp [m])) (fun q m => p' q (by simp [m])), (joined_one (p (x, u) (by simp)) (p' (x, u') (by simp)) : u = u')]
    exact go _ vs vs' n1 n1' j j'
  rw [this]
def okV (r : Except (Exn V) V) : Option V := match r with | .ok v => some v | _ => none
theorem params_at {f : ParFn} (h : ParamsLaw f) (l : List (String × String)) (hF : l.length + 1 < 30) (hd : shortNums (l.map fun p => (cs p.1, cs p.2)) = true) :
    okV (f 30 0 (.list (.chain (((cs "a", cs "b") :: l.map fun p => (cs p.1, cs p.2)).map parV))) st0).1 = okV (real 30 0 (.list (.chain (((cs "a", cs "b") :: l.map fun p => (cs p.1, cs p.2)).map parV))) st0).1 :=
  congrArg okV (params_one h paramsReal_proven.1 30 0 st0 _ _ (by simpa using hF) hd)
def qW (F n : Nat) (c : V → List V → Option (JM St V V)) (p : String → List V → Option (JM St V V)) (o : Op → List V → Option (JM St V V)) : XWorld St V :=
  let w := utQ F (n + 3)
  { w with call := fun f l => (c f l).getD (w.call f l), prim := fun f l => (p f l).getD (w.prim f l), op := fun f l => (o f l).getD (w.op f l) }
/-- The sections stay as they came; their numbers are ordered as texts, 10 before 2; a section without a number stays beside one with 0; `%XY` stays; the value keeps its own quotes; the charset and
the language are not cut off; a quote in the value gets no backslash -/
theorem params_wrong :
    ¬ParamsLaw (fun F n => decParamsP F (qW F n (fun _ _ => none) (fun f l => match f, l with | "sort(key=x[0])", [l] => some (pure l) | _, _ => none) fun _ _ => none)) ∧
    ¬ParamsLaw (fun F n => decParamsP F (qW F n (fun f l => match f, l with | .glob "int", [.str t] => some (pure (.int (val t * 10 ^ (9 - t.length) : Nat))) | _, _ => none) (fun _ _ => none) fun _ _ => none)) ∧
    ¬ParamsLaw (fun F n => decParamsP F (qW F n (fun _ _ => none) (fun _ _ => none) fun f l => match f, l with | .eq, [_, .int 0] => some (pure (.bool false)) | _, _ => none)) ∧
    ¬ParamsLaw (fun F n => decParamsP F (qW F n (fun f l => match f, l with | .glob "urllib.parse.unquote(encoding=)", [t, _] => some (pure t) | _, _ => none) (fun _ _ => none) fun _ _ => none)) ∧
    ¬ParamsLaw (fun F n => decParamsP F (qW F n (fun f l => match f, l with | .glob "unquote", [t] => some (pure t) | _, _ => none) (fun _ _ => none) fun _ _ => none)) ∧
    ¬ParamsLaw (fun F n => decParamsP F (qW F n (fun f l => match f, l with | .glob "decode_rfc2231", [t] => some (pure (.tup (.chain [.none, .none, t]))) | _, _ => none) (fun _ _ => none) fun _ _ => none)) ∧
    ¬ParamsLaw (fun F n => decParamsP F (qW F n (fun f l => match f, l with | .glob "quote", [t] => some (pure t) | _, _ => none) (fun _ _ => none) fun _ _ => none)) :=
  ⟨fun h => no (params_at h [("n*1", "y"), ("n*0", "x")] (by decide) (by decide +kernel)),
   fun h => no (params_at h [("n*0", "x"), ("n*10", "z"), ("n*2", "y")] (by decide) (by decide +kernel)),
   fun h => no (params_at h [("n*", "y"), ("n*0", "x")] (by decide) (by decide +kernel)),
   fun h => no (params_at h [("n*0*", "%41")] (by decide) (by decide +kernel)),
   fun h => no (params_at h [("n*0", "\"x\"")] (by decide) (by decide +kernel)),
   fun h => no (params_at h [("n*0*", "us'en'x")] (by decide) (by decide +kernel)),
   fun h => no (params_at h [("n", "a\"b")] (by decide) (by decide +kernel))⟩
end PyLean.TextLibs.Rt.Par
