import PyLean.LongObj.PylongStr
import PyLean.MathInt.Divmod

/-!
Four functions of `Lib/_pylong.py` with every branch of their bodies: `compute_powers` with `show` and over any kind of
base, `int_to_decimal_string` with and without the C `_decimal` and over any `str`, `_int2digits`, and `int_divmod` with
`b == 0` and the call of `_divmod_pos`.
-/

namespace PyLean.LongObj

open PyLean PyLean.MathInt

/-! ## `compute_powers` -/

section
variable {α : Type}

/-- What a run printed, and its value or exception. -/
abbrev Shown (β : Type) := List Char × Py β

/-- `r = m; k(r)` where `m` prints nothing. -/
def Shown.step {β γ : Type} (out : List Char) (m : Py β) (k : β → Shown γ) : Shown γ :=
  match m with
  | .ok v => k v
  | .error e => (out, .error e)

/-- `if show: print(t, end="")`. -/
def say (sh : Bool) (out : List Char) (t : String) : List Char := if sh then out ++ t.toList else out

/-- `if show: print(" at", n, "needed" if n in need else "extra")`, _pylong.py:122-123. -/
def sayAt (sh : Bool) (need : List Nat) (out : List Char) (n : Nat) : List Char :=
  if sh then out ++ (" at ".toList ++ Nat.toDigits 10 n ++ (if n ∈ need then " needed\n" else " extra\n").toList) else out

/-- The third loop, _pylong.py:100-124: `mul` is `*`, `pow` is `**`, and both can raise. `out` is what is printed so far.
`-1 in d` is false at `n = 0`. -/
def cpBuildS (mul : α → α → Py α) (pow : α → Nat → Py α) (base : α) (sh : Bool) (need : List Nat) :
    List Nat → PowDict α → List Char → Shown (PowDict α)
  | [], d, out => (out, .ok d)
  | n :: ns, d, out =>
    let lo := n >>> 1
    let hi := n - lo
    let next := fun out r => cpBuildS mul pow base sh need ns (d ++ [(n, r)]) (sayAt sh need out n)
    match if n = 0 then none else dGet (n - 1) d with
    | some v =>
      let out := say sh out "* base"
      Shown.step out (mul v base) fun r => next out r
    | none =>
      match dGet lo d with
      | some v =>
        let out := say sh out "square"
        Shown.step out (mul v v) fun r =>
          if hi ≠ lo then
            let out := say sh out " * base"
            if 2 * lo + 1 = n then Shown.step out (mul r base) fun r => next out r
            else (out, .error (.assertionError ""))
          else next out r
      | none =>
        let out := say sh out "pow"
        Shown.step out (pow base n) fun r => next out r

/-- `compute_powers(w, base, more_than, need_hi=needHi, show=sh)`, _pylong.py:57-131. -/
def computePowersS (mul : α → α → Py α) (pow : α → Nat → Py α) (base : α) (w moreThan : Nat) (needHi sh : Bool) :
    Shown (PowDict α) :=
  Shown.step [] (cpWork needHi moreThan (4 * w + 4) [w] [] []) fun need =>
  Shown.step [] (cpExtra moreThan ((need.map (· + 1)).sum + 1) need []) fun extra =>
  if ¬ (needHi = true ∨ extra = []) then ([], .error (.assertionError ""))
  else
    let r := cpBuildS mul pow base sh need ((need.foldr List.insert extra).mergeSort (· ≤ ·)) [] []
    Shown.step r.1 r.2 fun d =>
      if ¬ need.all (fun k => (dGet k d).isSome) then (r.1, .error (.assertionError ""))
      else if d.filter (fun kv => kv.1 ∉ need) ≠ [] ∧ ¬ needHi = true then (r.1, .error (.assertionError ""))
      else (r.1, .ok (d.filter (fun kv => kv.1 ∈ need)))

/-- What is printed for the exponent `n` when all of `keys` are computed: how `base ** n` was got, `n`, and whether a
caller needs it. -/
def powLine (need keys : List Nat) (n : Nat) : List Char :=
  (if n ≠ 0 ∧ n - 1 ∈ keys then "* base"
    else if n ≠ 0 ∧ n / 2 ∈ keys then (if n % 2 = 1 then "square * base" else "square")
    else "pow").toList ++ (" at ".toList ++ Nat.toDigits 10 n ++ (if n ∈ need then " needed\n" else " extra\n").toList)

/-- `compute_powers(w, base, more_than, need_hi=, show=)` for a base of any type and any `*` and `**`, which can raise.
`need` is the exponents that the callers' recursion asks for: `x >> 1`, or `x - (x >> 1)` with `need_hi`, for every width
`x > more_than` that halving (into `x >> 1` and `x - (x >> 1)`) reaches from `w`. `keys` is those computed: `need`, and
with `need_hi` maybe others.
* An exception comes from a `*` or a `**`: no assertion of the function fails.
* When every `*` and `**` gives the power it should, `P k` being `base ** k`, the result is the dict `{k: P k}` for the `k`
  of `need`, in increasing order, and no other key is left.
* Nothing is printed without `show`; with it there is one line for each of `keys`, in increasing order. -/
def ComputePowersIs (f : {α : Type} → (α → α → Py α) → (α → Nat → Py α) → α → Nat → Nat → Bool → Bool → Shown (PowDict α)) :
    Prop :=
  ∀ (α : Type) (mul : α → α → Py α) (pow : α → Nat → Py α) (base : α) (w M : Nat) (needHi sh : Bool),
    ∃ need keys : List Nat, need.Pairwise (· < ·) ∧ keys.Pairwise (· < ·) ∧
      (∀ k, k ∈ need ↔ ∃ x, Reach M w x ∧ M < x ∧ k = whichOf needHi x) ∧ (∀ k ∈ need, k ∈ keys) ∧
      (needHi = false → keys = need) ∧
      (∀ e, (f mul pow base w M needHi sh).2 = .error e →
        (∃ a b, mul a b = .error e) ∨ ∃ n, pow base n = .error e) ∧
      (sh = false → (f mul pow base w M needHi sh).1 = []) ∧
      ∀ P : Nat → α, (∀ n, pow base n = .ok (P n)) → (∀ n, mul (P n) base = .ok (P (n + 1))) →
        (∀ n, mul (P n) (P n) = .ok (P (n + n))) →
        f mul pow base w M needHi sh =
          (if sh then (keys.map (powLine need keys)).flatten else [], .ok (need.map fun k => (k, P k)))

def ComputePowersAny : Prop := ComputePowersIs computePowersS

/-- The two kinds of base that the module uses: an `int`, and a `Decimal` of any sign and exponent (`D(2)`, `D(256)` and
`1 / D(256)`) in the unbounded context. -/
def ComputePowersKinds : Prop :=
  (∀ base n : Nat, base ^ n * base = base ^ (n + 1) ∧ base ^ n * base ^ n = base ^ (n + n)) ∧
  ∀ (base : Dec) (n : Nat), (base.pow n).mul base = base.pow (n + 1) ∧ (base.pow n).mul (base.pow n) = base.pow (n + n)

theorem computePowersKinds_proven : ComputePowersKinds :=
  ⟨fun b n => ⟨(Nat.pow_succ ..).symm, (Nat.pow_add ..).symm⟩, fun b n => ⟨(Dec.pow_succ b n).symm, (Dec.pow_add b n).symm⟩⟩

theorem dGet_ofKeys (P : Nat → α) (k : Nat) : ∀ l : List Nat, dGet k (l.map fun k => (k, P k)) = if k ∈ l then some (P k) else none
  | [] => rfl
  | a :: l => by
    have ih := dGet_ofKeys P k l
    unfold dGet at ih ⊢
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : k = a
    · subst h; simp
    · have h' : (k == a) = false := by simpa using h
      simp only [h', ih, List.mem_cons, h, false_or]

theorem dGet_mem {k : Nat} : ∀ {d : PowDict α}, k ∈ d.map (·.1) → (dGet k d).isSome = true := by
  intro d h
  obtain ⟨⟨k', v⟩, h1, rfl⟩ := List.mem_map.1 h
  exact dGet_isSome_of_mem h1

theorem cpBuildS_good {mul : α → α → Py α} {pow : α → Nat → Py α} {base : α} {P : Nat → α} (sh : Bool) (need : List Nat)
    (h1 : ∀ n, pow base n = .ok (P n)) (h2 : ∀ n, mul (P n) base = .ok (P (n + 1)))
    (h3 : ∀ n, mul (P n) (P n) = .ok (P (n + n))) : ∀ (ns ds : List Nat) (out : List Char),
    (ds ++ ns).Pairwise (· < ·) → cpBuildS mul pow base sh need ns (ds.map fun k => (k, P k)) out =
      (if sh then out ++ (ns.map (powLine need (ds ++ ns))).flatten else out, .ok ((ds ++ ns).map fun k => (k, P k)))
  | [], ds, out, _ => by simp [cpBuildS]
  | n :: ns, ds, out, hs => by
    have ih : ∀ out, cpBuildS mul pow base sh need ns ((ds.map fun k => (k, P k)) ++ [(n, P n)]) out =
        (if sh then out ++ (ns.map (powLine need (ds ++ n :: ns))).flatten else out,
          .ok ((ds ++ n :: ns).map fun k => (k, P k))) := by
      intro out
      have := cpBuildS_good sh need h1 h2 h3 ns (ds ++ [n]) out (by simpa using hs)
      simpa using this
    have hsm : ∀ m, m < n → (m ∈ ds ++ n :: ns ↔ m ∈ ds) := by
      intro m hm
      refine ⟨fun h => ?_, fun h => List.mem_append_left _ h⟩
      rcases List.mem_append.1 h with h | h
      · exact h
      · have h' := (List.pairwise_append.1 hs).2.1
        rcases List.mem_cons.1 h with h | h
        · omega
        · have := (List.pairwise_cons.1 h').1 m h; omega
    have hlt : ∀ m ∈ ds, m < n := fun m hm => (List.pairwise_append.1 hs).2.2 m hm n (by simp)
    have hsh := shr1 n
    rw [cpBuildS]
    simp only [dGet_ofKeys, hsh]
    by_cases ha : n ≠ 0 ∧ n - 1 ∈ ds
    · have hl : powLine need (ds ++ n :: ns) n = "* base".toList ++
          (" at ".toList ++ Nat.toDigits 10 n ++ (if n ∈ need then " needed\n" else " extra\n").toList) := by
        rw [powLine, if_pos ⟨ha.1, (hsm _ (by omega)).2 ha.2⟩]
      rw [if_neg ha.1, if_pos ha.2]
      simp only [Shown.step, h2, show n - 1 + 1 = n by omega, ih]
      cases sh <;> simp [say, sayAt, hl]
    · have hn : (if n = 0 then none else if n - 1 ∈ ds then some (P (n - 1)) else none) = none := by
        by_cases h0 : n = 0
        · rw [if_pos h0]
        · rw [if_neg h0, if_neg (fun h => ha ⟨h0, h⟩)]
      have ha' : ¬ (n ≠ 0 ∧ n - 1 ∈ ds ++ n :: ns) := fun h => ha ⟨h.1, (hsm _ (by omega)).1 h.2⟩
      rw [hn]
      by_cases hb : n / 2 ∈ ds
      · have h0 : n ≠ 0 := by have := hlt _ hb; omega
        rw [if_pos hb]
        by_cases hodd : n % 2 = 1
        · have hl : powLine need (ds ++ n :: ns) n = "square".toList ++ (" * base".toList ++
              (" at ".toList ++ Nat.toDigits 10 n ++ (if n ∈ need then " needed\n" else " extra\n").toList)) := by
            rw [powLine, if_neg ha', if_pos ⟨h0, (hsm _ (by omega)).2 hb⟩, if_pos hodd, ← List.append_assoc]; rfl
          have e1 : n - n / 2 ≠ n / 2 := by omega
          have e2 : 2 * (n / 2) + 1 = n := by omega
          have e3 : n / 2 + n / 2 + 1 = n := by omega
          simp only [Shown.step, h3, e1, e2, ne_eq, not_false_eq_true, if_true, h2, e3, ih]
          cases sh <;> simp [say, sayAt, hl]
        · have hl : powLine need (ds ++ n :: ns) n = "square".toList ++
              (" at ".toList ++ Nat.toDigits 10 n ++ (if n ∈ need then " needed\n" else " extra\n").toList) := by
            rw [powLine, if_neg ha', if_pos ⟨h0, (hsm _ (by omega)).2 hb⟩, if_neg hodd]
          have e1 : n - n / 2 = n / 2 := by omega
          have e3 : n / 2 + n / 2 = n := by omega
          simp only [Shown.step, h3, e1, ne_eq, not_true_eq_false, if_false, e3, ih]
          cases sh <;> simp [say, sayAt, hl]
      · have hl : powLine need (ds ++ n :: ns) n = "pow".toList ++
            (" at ".toList ++ Nat.toDigits 10 n ++ (if n ∈ need then " needed\n" else " extra\n").toList) := by
          rw [powLine, if_neg ha', if_neg (fun h => hb ((hsm _ (by omega)).1 h.2))]
        rw [if_neg hb]
        simp only [Shown.step, h1, ih]
        cases sh <;> simp [say, sayAt, hl]

/-- A run of the third loop: the keys it adds, where an exception comes from, and silence without `show`. -/
theorem cpBuildS_any {mul : α → α → Py α} {pow : α → Nat → Py α} {base : α} (sh : Bool) (need : List Nat) :
    ∀ (ns : List Nat) (d : PowDict α) (out : List Char),
    (∀ d', (cpBuildS mul pow base sh need ns d out).2 = .ok d' → d'.map (·.1) = d.map (·.1) ++ ns) ∧
    (∀ e, (cpBuildS mul pow base sh need ns d out).2 = .error e → (∃ a b, mul a b = .error e) ∨ ∃ n, pow base n = .error e) ∧
    (sh = false → (cpBuildS mul pow base sh need ns d out).1 = out)
  | [], d, out => by
    refine ⟨fun d' h => ?_, fun e h => ?_, fun _ => rfl⟩
    · cases h; simp
    · cases h
  | n :: ns, d, out => by
    have ih : ∀ r out', (sh = false → out' = out) →
        (∀ d', (cpBuildS mul pow base sh need ns (d ++ [(n, r)]) (sayAt sh need out' n)).2 = .ok d' →
          d'.map (·.1) = d.map (·.1) ++ n :: ns) ∧
        (∀ e, (cpBuildS mul pow base sh need ns (d ++ [(n, r)]) (sayAt sh need out' n)).2 = .error e →
          (∃ a b, mul a b = .error e) ∨ ∃ n, pow base n = .error e) ∧
        (sh = false → (cpBuildS mul pow base sh need ns (d ++ [(n, r)]) (sayAt sh need out' n)).1 = out) := by
      intro r out' ho
      obtain ⟨a, b, c⟩ := cpBuildS_any sh need ns (d ++ [(n, r)]) (sayAt sh need out' n)
      refine ⟨fun d' h => by simpa using a d' h, b, fun h => ?_⟩
      rw [c h, ← ho h]; subst h; rfl
    have hsay : ∀ t o, (sh = false → o = out) → sh = false → say sh o t = out := by
      intro t o ho h; rw [← ho h]; subst h; rfl
    have hstep : ∀ (m : Py α) (o : List Char) (k : α → Shown (PowDict α)), (sh = false → o = out) →
        (∀ e, m = .error e → (∃ a b, mul a b = .error e) ∨ ∃ n, pow base n = .error e) →
        (∀ r, (∀ d', (k r).2 = .ok d' → d'.map (·.1) = d.map (·.1) ++ n :: ns) ∧
          (∀ e, (k r).2 = .error e → (∃ a b, mul a b = .error e) ∨ ∃ n, pow base n = .error e) ∧
          (sh = false → (k r).1 = out)) →
        (∀ d', (Shown.step o m k).2 = .ok d' → d'.map (·.1) = d.map (·.1) ++ n :: ns) ∧
          (∀ e, (Shown.step o m k).2 = .error e → (∃ a b, mul a b = .error e) ∨ ∃ n, pow base n = .error e) ∧
          (sh = false → (Shown.step o m k).1 = out) := by
      intro m o k ho he hk
      cases m with
      | ok v => exact hk v
      | error e =>
        refine ⟨fun d' h => (by cases h), fun e' h => ?_, ho⟩
        cases h; exact he e rfl
    have hsh := shr1 n
    rw [cpBuildS]
    dsimp only
    split
    · exact hstep _ _ _ (hsay _ _ fun _ => rfl) (fun e h => Or.inl ⟨_, _, h⟩) fun r => ih r _ (hsay _ _ fun _ => rfl)
    · split
      · refine hstep _ _ _ (hsay _ _ fun _ => rfl) (fun e h => Or.inl ⟨_, _, h⟩) fun r => ?_
        by_cases hh : n - n >>> 1 ≠ n >>> 1
        · rw [if_pos hh, if_pos (by omega)]
          exact hstep _ _ _ (hsay _ _ (hsay _ _ fun _ => rfl)) (fun e h => Or.inl ⟨_, _, h⟩) fun r =>
            ih r _ (hsay _ _ (hsay _ _ fun _ => rfl))
        · rw [if_neg hh]; exact ih r _ (hsay _ _ fun _ => rfl)
      · exact hstep _ _ _ (hsay _ _ fun _ => rfl) (fun e h => Or.inr ⟨_, h⟩) fun r => ih r _ (hsay _ _ fun _ => rfl)

theorem filter_sorted : ∀ {l l' : List Nat}, l.Pairwise (· < ·) → l'.Pairwise (· < ·) → (∀ x, x ∈ l ↔ x ∈ l') → l = l' := by
  intro l l' h h' hm
  exact ((List.perm_ext_iff_of_nodup (h.imp Nat.ne_of_lt) (h'.imp Nat.ne_of_lt)).2 hm).eq_of_pairwise
    (fun a b _ _ h1 h2 => absurd h1 (Nat.lt_asymm h2)) h h'

theorem computePowersAny_proven : ComputePowersAny := by
  intro α mul pow base w M needHi sh
  obtain ⟨need, e1, hn, hc, hr⟩ := cpWork_result needHi M w
  obtain ⟨extra, e2, hex⟩ := cpExtra_term (M := M) ((need.map (· + 1)).sum + 1) need [] (by omega) List.nodup_nil
  obtain ⟨keys, hkeys⟩ : ∃ keys, (need.foldr List.insert extra).mergeSort (· ≤ ·) = keys := ⟨_, rfl⟩
  have hperm := List.mergeSort_perm (need.foldr List.insert extra) (· ≤ ·)
  have hsort : keys.Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b)) (fun a b c h1 h2 => by simp at *; omega)
      (fun a b => by simp; omega) (need.foldr List.insert extra)
    rw [← hkeys]; exact this.imp (by simp)
  rw [hkeys] at hperm
  have hkn : keys.Nodup := hperm.nodup_iff.2 (nodup_foldr_insert hex need)
  have hks : keys.Pairwise (· < ·) := by
    have := List.Pairwise.and hsort hkn
    exact this.imp fun h => Nat.lt_of_le_of_ne h.1 h.2
  have hkm : ∀ x, x ∈ keys ↔ x ∈ need ∨ x ∈ extra := fun x => by rw [hperm.mem_iff, mem_foldr_insert]
  have hneed : ∀ k, k ∈ need ↔ ∃ x, Reach M w x ∧ M < x ∧ k = whichOf needHi x :=
    fun k => ⟨hr k, fun ⟨x, h1, h2, h3⟩ => h3 ▸ hc x h1 h2⟩
  have hextra : needHi = false → extra = [] := by
    intro hf
    subst hf
    have hclosed : ∀ w' ∈ need, M < w' >>> 1 → w' >>> 1 ∈ need := by
      intro w' hw' hM
      obtain ⟨x, hx, hxM, rfl⟩ := hr w' hw'
      have hlo : Reach M w (whichOf false x) := by simpa [whichOf] using Reach.lo hx hxM
      have hM2 : M < whichOf false x := by
        have h5 : whichOf false x = x >>> 1 := by simp [whichOf]
        rw [h5] at hM ⊢
        have := shr1 (x >>> 1)
        omega
      simpa [whichOf] using hc _ hlo hM2
    have := cpExtra_false (M := M) ((need.map (· + 1)).sum + 1) need (by have := length_le_sum need; omega) hclosed
    rw [this] at e2
    injection e2 with h
    exact h.symm
  have hassert1 : needHi = true ∨ extra = [] := by
    cases needHi
    · exact Or.inr (hextra rfl)
    · exact Or.inl rfl
  have hfs : (keys.filter (· ∈ need)).Pairwise (· < ·) := hks.filter _
  have hfm : ∀ k, k ∈ keys.filter (· ∈ need) ↔ k ∈ need := fun k => by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨(hkm k).2 (Or.inl h), h⟩⟩
  have hrun : computePowersS mul pow base w M needHi sh =
      let r := cpBuildS mul pow base sh need keys [] []
      Shown.step r.1 r.2 fun d => (r.1, .ok (d.filter (fun kv => kv.1 ∈ need))) := by
    unfold computePowersS
    simp only [e1, e2, Shown.step, hkeys]
    rw [if_neg (fun h => h hassert1)]
    have hb := (cpBuildS_any (mul := mul) (pow := pow) (base := base) sh need keys [] []).1
    cases hd : (cpBuildS mul pow base sh need keys [] []).2 with
    | error e => rfl
    | ok d =>
      have hk := hb d hd
      simp only [List.map_nil, List.nil_append] at hk
      have hall : (need.all (fun k => (dGet k d).isSome)) = true := by
        rw [List.all_eq_true]
        intro k h
        exact dGet_mem (by rw [hk]; exact (hkm k).2 (Or.inl h))
      have hexc : ¬ (d.filter (fun kv => decide (kv.1 ∉ need)) ≠ [] ∧ ¬ needHi = true) := by
        rintro ⟨h1, h2⟩
        apply h1
        apply List.filter_eq_nil_iff.2
        rintro ⟨k, v⟩ hkv
        have h4 := (hkm k).1 (by rw [← hk]; exact List.mem_map_of_mem hkv)
        rw [hextra (by simpa using h2)] at h4
        simpa using h4.resolve_right (by simp)
      dsimp only
      rw [if_neg (fun h => h hall), if_neg hexc]
  have hln : ∀ n, powLine (keys.filter (· ∈ need)) keys n = powLine need keys n := by
    intro n
    simp only [powLine, hfm]
  obtain ⟨-, b2, b3⟩ := cpBuildS_any (mul := mul) (pow := pow) (base := base) sh need keys [] []
  refine ⟨keys.filter (· ∈ need), keys, hfs, hks, fun k => (hfm k).trans (hneed k), fun k h => (List.mem_filter.1 h).1,
    fun h => ?_, fun e h => ?_, fun h => ?_, fun P h1 h2 h3 => ?_⟩
  · refine (List.filter_eq_self.2 fun k hk => ?_).symm
    have := (hkm k).1 hk
    rw [hextra h] at this
    simpa using this
  · change (computePowersS mul pow base w M needHi sh).2 = _ at h
    rw [hrun] at h
    cases hd : (cpBuildS mul pow base sh need keys [] []).2 with
    | error e' => simp only [hd, Shown.step] at h; cases h; exact b2 _ hd
    | ok d => simp only [hd, Shown.step] at h; cases h
  · change (computePowersS mul pow base w M needHi sh).1 = _
    rw [hrun]
    have := b3 h
    cases hd : (cpBuildS mul pow base sh need keys [] []).2 <;> simp only [hd, Shown.step, this]
  · have := cpBuildS_good sh need h1 h2 h3 keys [] [] (by simpa using hks)
    simp only [List.map_nil, List.nil_append] at this
    have hf : powLine (keys.filter (· ∈ need)) keys = powLine need keys := funext hln
    change computePowersS mul pow base w M needHi sh = _
    rw [hrun, this, hf]
    simp only [Shown.step, List.filter_map]
    rfl

end

/-! ## `int_to_decimal_string` -/

/-- `int(w * 0.3010299956639812 + 1)`, _pylong.py:207, in binary64. The double is `5422874305198591 * 2**-54`; the
product and the sum are held as multiples of `2**-54`, each rounded as the hardware does (`rne53`). -/
def digitGuess (w : Nat) : Nat := rne53 (rne53 (rne53 w * 5422874305198591) + 2 ^ 54) / 2 ^ 54

/-- `int_to_decimal_string(n)`, _pylong.py:178-221. `cdec` is `_decimal is not None`; `strf` is `str` of an `int`. -/
def intToDecimalStringB (cdec : Bool) (strf : Int → Py (List Char)) (n : Int) : Py (List Char) :=
  let w := bitLength n.natAbs
  if w > 450000 ∧ cdec = true then do
    let d ← intToDecimal n
    return d.toSciStr
  else do
    let w := digitGuess w
    let pow10 ← computePowersNat w 5 1000 false
    let pow10 := pow10.map (fun kv => (kv.1, kv.2 <<< kv.1))
    let m := n.natAbs
    let sign := if n < 0 then ['-'] else []
    let s ← itdsInner strf pow10 (w + 1) m w
    let s := if s.head? = some '0' ∧ m ≠ 0 then s.dropWhile (· == '0') else s
    return sign ++ s

/-- The ints that `str` is called on when a value `n` is taken to have `w` digits: `n` itself up to 1000 digits, else
those of the upper `w - (w >> 1)` digits, then those of the lower `w >> 1`. -/
def pieces : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, n, w =>
    if w ≤ 1000 then [n]
    else pieces f (n / 10 ^ (w >>> 1)) (w - w >>> 1) ++ pieces f (n % 10 ^ (w >>> 1)) (w >>> 1)

/-- `int_to_decimal_string(n)` for every int `n`, with and without the C `_decimal`, for a `str` that gives the decimal
digits of an int or raises `E`, and which `str` may do at any size. Above 450000 bits with `_decimal`, `str` is not called
and the result is the decimal text of `n`. In all other cases the result is that text when `str` answers on every piece,
and `E` when it raises on one. -/
def IntToDecimalStringIs (f : Bool → (Int → Py (List Char)) → Int → Py (List Char)) : Prop :=
  ∀ (cdec : Bool) (strf : Int → Py (List Char)) (E : PyExc) (n : Int),
    (∀ m : Nat, strf m = .ok (Nat.toDigits 10 m) ∨ strf m = .error E) →
    let ps := pieces (digitGuess (bitLength n.natAbs) + 1) n.natAbs (digitGuess (bitLength n.natAbs))
    (bitLength n.natAbs > 450000 ∧ cdec = true → f cdec strf n = .ok (decStr n)) ∧
    (¬(bitLength n.natAbs > 450000 ∧ cdec = true) →
      ((∀ m ∈ ps, strf m = .ok (Nat.toDigits 10 m)) → f cdec strf n = .ok (decStr n)) ∧
      ((∃ m ∈ ps, strf m = .error E) → f cdec strf n = .error E))

def IntToDecimalStringAny : Prop := IntToDecimalStringIs intToDecimalStringB

/-- The same with the real `str` at any digit limit that `sys.set_int_max_str_digits` takes (0 or at least 640): the
result is the decimal text of `n` or the `ValueError` of the limit; and it is the text when `n` itself is within the
limit, when there is none, or when the C `_decimal` is used. -/
def IntToDecimalStringLimit : Prop :=
  ∀ (cdec : Bool) (lim : Nat) (n : Int), ValidLimit lim →
    let r := intToDecimalStringB cdec (fun m => longToDecimalString lim (Long.ofInt m)) n
    (r = .ok (decStr n) ∨ r = .error (.valueError (limitToStrMsg lim))) ∧
    (lim = 0 ∨ numDigits n ≤ lim ∨ (bitLength n.natAbs > 450000 ∧ cdec = true) → r = .ok (decStr n)) ∧
    (¬(bitLength n.natAbs > 450000 ∧ cdec = true) →
      (r = .error (.valueError (limitToStrMsg lim)) ↔
        ∃ m ∈ pieces (digitGuess (bitLength n.natAbs) + 1) n.natAbs (digitGuess (bitLength n.natAbs)),
          longToDecimalString lim (Long.ofInt (m : Int)) = .error (.valueError (limitToStrMsg lim))))

theorem rne53_ge {x : Nat} (h : 2 ^ 54 ≤ x) : 2 ^ 54 ≤ rne53 x := by
  have h1 := lt_two_pow_bitLength' x
  have hb : 54 < bitLength x := by
    apply Decidable.byContradiction
    intro hc
    have : 2 ^ bitLength x ≤ 2 ^ 54 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2 := (bitLength_bounds x (by omega)).1
  unfold rne53
  rw [if_neg (by omega)]
  dsimp only
  obtain ⟨s, hs⟩ : ∃ s, bitLength x - 53 = s := ⟨_, rfl⟩
  rw [hs, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h3 : 2 ^ 52 ≤ x / 2 ^ s := by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)), ← Nat.pow_add, show 52 + s = bitLength x - 1 by omega]
    exact h2
  have h4 : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
  have h5 : 2 ^ 52 * 2 ^ 2 ≤ x / 2 ^ s * 2 ^ s := Nat.mul_le_mul h3 h4
  have h6 : x / 2 ^ s ≤ (if x % 2 ^ s > 2 ^ (s - 1) ∨ x % 2 ^ s = 2 ^ (s - 1) ∧ x / 2 ^ s % 2 = 1 then x / 2 ^ s + 1
      else x / 2 ^ s) := by split <;> omega
  exact Nat.le_trans (Nat.le_trans (by decide) h5) (Nat.mul_le_mul_right _ h6)

theorem digitGuess_pos (w : Nat) : 1 ≤ digitGuess w := by
  unfold digitGuess
  rw [Nat.le_div_iff_mul_le (by decide), Nat.one_mul]
  exact rne53_ge (by omega)

theorem itds_any {strf : Int → Py (List Char)} {E : PyExc} {d : PowDict Nat} {W : Nat}
    (hleaf : ∀ m : Nat, strf m = .ok (Nat.toDigits 10 m) ∨ strf m = .error E)
    (hk : ∀ x, Reach 1000 W x → 1000 < x → dGet (x >>> 1) d = some (10 ^ (x >>> 1))) :
    ∀ (f n w : Nat), w < f → Reach 1000 W w → 1 ≤ w →
      ((∀ m ∈ pieces f n w, strf m = .ok (Nat.toDigits 10 m)) →
        ∃ s, itdsInner strf d f n w = .ok s ∧ ZForm s n ∧ (n < 10 ^ w → s.length ≤ w)) ∧
      ((∃ m ∈ pieces f n w, strf m = .error E) → itdsInner strf d f n w = .error E)
  | 0, _, _, h, _, _ => by omega
  | f + 1, n, w, h, hr, hw1 => by
    rw [itdsInner, pieces]
    by_cases hw : w ≤ 1000
    · rw [if_pos hw, if_pos hw]
      refine ⟨fun hg => ⟨_, hg n (by simp), ⟨0, by simp⟩, fun hlt => ?_⟩, fun ⟨m, hm, he⟩ => ?_⟩
      · exact (Nat.length_toDigits_le_iff (by decide) hw1).2 hlt
      · simp only [List.mem_singleton] at hm; subst hm; exact he
    · rw [if_neg hw, if_neg hw]
      have hsh := shr1 w
      have hM : 1000 < w := by omega
      have e3 := hk w hr hM
      obtain ⟨w2, hw2⟩ : ∃ w2, w >>> 1 = w2 := ⟨_, rfl⟩
      rw [hw2] at e3 hsh
      have r1 : Reach 1000 W w2 := hw2 ▸ Reach.lo hr hM
      have r2 : Reach 1000 W (w - w2) := hw2 ▸ Reach.hi hr hM
      have hw2pos : 1 ≤ w2 := by omega
      simp only [hw2, e3]
      have hP : 0 < 10 ^ w2 := Nat.pow_pos (by decide)
      have hlo : n % 10 ^ w2 < 10 ^ w2 := Nat.mod_lt _ hP
      obtain ⟨a1, a2⟩ := itds_any hleaf hk f (n / 10 ^ w2) (w - w2) (by omega) r2 (by omega)
      obtain ⟨b1, b2⟩ := itds_any hleaf hk f (n % 10 ^ w2) w2 (by omega) r1 hw2pos
      refine ⟨fun hg => ?_, fun ⟨m, hm, he⟩ => ?_⟩
      · obtain ⟨a, ea, a1, a2⟩ := a1 fun m hm => hg m (List.mem_append_left _ hm)
        obtain ⟨b, eb, b1, b2⟩ := b1 fun m hm => hg m (List.mem_append_right _ hm)
        have hblen := b2 hlo
        have hz : zfill b w2 = zdigits 10 w2 (n % 10 ^ w2) := by
          obtain ⟨E, rfl⟩ : ∃ E, w2 = E + 1 := ⟨w2 - 1, by omega⟩
          exact zform_zdigits (zform_zfill b1) (length_zfill hblen) hlo
        have hndec : n = n / 10 ^ w2 * 10 ^ w2 + n % 10 ^ w2 := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod n _).symm
        refine ⟨a ++ zfill b w2, by simp only [ea, eb, bindOk, pureOk], ?_, ?_⟩
        · rw [hz]
          obtain ⟨k, rfl⟩ := a1
          by_cases h0 : n / 10 ^ w2 = 0
          · have hnl : n = n % 10 ^ w2 := by rw [h0, Nat.zero_mul, Nat.zero_add] at hndec; exact hndec
            obtain ⟨E, hE⟩ : ∃ E, w2 = E + 1 := ⟨w2 - 1, by omega⟩
            have hzf := zdigits_form E (n % 10 ^ w2) (by rw [← hE]; exact hlo)
            rw [← hE] at hzf
            rw [hzf, h0, Nat.toDigits_zero]
            refine ⟨k + (1 + (w2 - (Nat.toDigits 10 (n % 10 ^ w2)).length)), ?_⟩
            conv => rhs; rw [hnl]
            rw [← List.replicate_append_replicate, ← List.replicate_append_replicate]
            simp [List.append_assoc]
          · have hpos : 0 < n / 10 ^ w2 := Nat.pos_of_ne_zero h0
            refine ⟨k, ?_⟩
            conv => rhs; rw [hndec]
            rw [toDigits_add_pow (by decide) w2 _ _ hpos hlo, List.append_assoc]
        · intro hlt
          have hhi2 : n / 10 ^ w2 < 10 ^ (w - w2) := by
            apply Nat.div_lt_of_lt_mul
            rw [← Nat.pow_add, show w2 + (w - w2) = w by omega]
            exact hlt
          have := a2 hhi2
          rw [List.length_append, length_zfill hblen]
          omega
      · by_cases hx : ∃ m ∈ pieces f (n / 10 ^ w2) (w - w2), strf m = .error E
        · rw [a2 hx]; rfl
        · have hgood : ∀ m ∈ pieces f (n / 10 ^ w2) (w - w2), strf m = .ok (Nat.toDigits 10 m) :=
            fun m hm => (hleaf m).resolve_right fun h => hx ⟨m, hm, h⟩
          obtain ⟨a, ea, -⟩ := a1 hgood
          have hy : ∃ m ∈ pieces f (n % 10 ^ w2) w2, strf m = .error E := by
            rcases List.mem_append.1 hm with hm | hm
            · exact absurd ⟨m, hm, he⟩ hx
            · exact ⟨m, hm, he⟩
          rw [ea, b2 hy]; rfl

theorem intToDecimalStringAny_proven : IntToDecimalStringAny := by
  intro cdec strf E n hleaf
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold intToDecimalStringB
    dsimp only
    rw [if_pos h]
    simp only [intToDecimal_spec, bindOk, pureOk, toSciStr_ofInt]
  · unfold intToDecimalStringB
    dsimp only
    rw [if_neg h]
    unfold decStr
    obtain ⟨m, hm⟩ : ∃ m, n.natAbs = m := ⟨_, rfl⟩
    rw [hm]
    have hW1 := digitGuess_pos (bitLength m)
    obtain ⟨W, hW⟩ : ∃ W, digitGuess (bitLength m) = W := ⟨_, rfl⟩
    rw [hW] at hW1 ⊢
    obtain ⟨d, e, hv, hk⟩ := computePowersNat_spec W 5 1000 false
    have hkey : ∀ x, Reach 1000 W x → 1000 < x →
        dGet (x >>> 1) (d.map (fun kv => (kv.1, kv.2 <<< kv.1))) = some (10 ^ (x >>> 1)) := by
      intro x hr hx
      have h1 := dGet_key hv hk hr hx
      rw [whichOf_false] at h1
      have h2 := dGet_mapK (fun k v => v <<< k) (x >>> 1) d
      rw [h2, h1]
      simp only [Option.map_some]
      congr 1
      rw [Nat.shiftLeft_eq, ← Nat.mul_pow]
    obtain ⟨g1, g2⟩ := itds_any hleaf hkey (W + 1) m W (Nat.lt_succ_self _) Reach.top hW1
    refine ⟨fun hg => ?_, fun hb => ?_⟩
    · obtain ⟨s, es, ⟨k, hs⟩, hlen⟩ := g1 hg
      simp only [e, bindOk, es, pureOk]
      congr 2
      by_cases hm0 : m = 0
      · subst hm0
        have hW2 : W = 1 := by rw [← hW]; decide
        subst hW2
        have hl := hlen (by decide)
        rw [hs] at hl ⊢
        simp at hl
        subst hl
        simp
      · obtain ⟨c, t, ed, hc⟩ := toDigits_head (by omega : 0 < m)
        rw [hs, ed]
        cases k with
        | zero =>
          have : ¬ (((List.replicate 0 '0' ++ c :: t).head? = some '0') ∧ m ≠ 0) := by simp [hc]
          rw [if_neg this]
          rfl
        | succ k =>
          have : ((List.replicate (k + 1) '0' ++ c :: t).head? = some '0') ∧ m ≠ 0 :=
            ⟨by simp [List.replicate_succ], hm0⟩
          rw [if_pos this]
          exact dropWhile_zeros hc (k + 1)
    · simp only [e, bindOk, g2 hb]; rfl

theorem str_cases {lim : Nat} (hl : ValidLimit lim) (m : Nat) :
    (longToDecimalString lim (Long.ofInt (m : Int)) = .ok (Nat.toDigits 10 m) ∨
      longToDecimalString lim (Long.ofInt (m : Int)) = .error (.valueError (limitToStrMsg lim))) ∧
    ((lim = 0 ∨ numDigits (m : Int) ≤ lim) → longToDecimalString lim (Long.ofInt (m : Int)) = .ok (Nat.toDigits 10 m)) := by
  have hd : decStr (m : Int) = Nat.toDigits 10 m := by simp [decStr]
  rw [longToDecimalString_eq hl, hd]
  by_cases h1 : sizeOf' (m : Int) ≤ 1000
  · rw [if_pos h1]
    by_cases h2 : lim > 0 ∧ numDigits (m : Int) > lim
    · rw [if_pos h2]; exact ⟨Or.inr rfl, fun h => by omega⟩
    · rw [if_neg h2]; exact ⟨Or.inl rfl, fun _ => rfl⟩
  · rw [if_neg h1]
    by_cases h2 : lim > 0 ∧ lim / 90 ≤ (sizeOf' (m : Int) - 11) / 10
    · rw [if_pos h2]
      refine ⟨Or.inr rfl, fun h => ?_⟩
      have := precheck_digits (v := (m : Int)) (by omega) h2.1 h2.2
      omega
    · rw [if_neg h2]; exact ⟨Or.inl rfl, fun _ => rfl⟩

theorem pieces_le : ∀ (f n w : Nat), ∀ m ∈ pieces f n w, m ≤ n
  | 0, _, _, m, h => by simp [pieces] at h
  | f + 1, n, w, m, h => by
    rw [pieces] at h
    split at h
    · simp only [List.mem_singleton] at h; omega
    · rcases List.mem_append.1 h with h | h
      · exact Nat.le_trans (pieces_le f _ _ m h) (Nat.div_le_self _ _)
      · exact Nat.le_trans (pieces_le f _ _ m h) (Nat.mod_le _ _)

theorem numDigits_mono {a b : Nat} (h : a ≤ b) : numDigits (a : Int) ≤ numDigits (b : Int) := by
  unfold numDigits
  simp only [Int.natAbs_natCast]
  have hp : 0 < (Nat.toDigits 10 b).length := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0; simp
    · obtain ⟨c, t, e, -⟩ := toDigits_head h0; rw [e]; simp
  rw [Nat.length_toDigits_le_iff (by decide) hp]
  exact Nat.lt_of_le_of_lt h ((Nat.length_toDigits_le_iff (b := 10) (by decide) hp).1 (Nat.le_refl _))

theorem intToDecimalStringLimit_proven : IntToDecimalStringLimit := by
  intro cdec lim n hl
  obtain ⟨h1, h2⟩ := intToDecimalStringAny_proven cdec (fun m => longToDecimalString lim (Long.ofInt m))
    (.valueError (limitToStrMsg lim)) n (fun m => (str_cases hl m).1)
  dsimp only at h1 h2 ⊢
  by_cases hc : bitLength n.natAbs > 450000 ∧ cdec = true
  · exact ⟨Or.inl (h1 hc), fun _ => h1 hc, fun h => absurd hc h⟩
  · obtain ⟨g1, g2⟩ := h2 hc
    by_cases hb : ∃ m ∈ pieces (digitGuess (bitLength n.natAbs) + 1) n.natAbs (digitGuess (bitLength n.natAbs)),
        longToDecimalString lim (Long.ofInt (m : Int)) = .error (.valueError (limitToStrMsg lim))
    · refine ⟨Or.inr (g2 hb), fun h => ?_, fun _ => ⟨fun _ => hb, fun _ => g2 hb⟩⟩
      obtain ⟨m, hm, he⟩ := hb
      have hle := numDigits_mono (pieces_le _ _ _ m hm)
      have hn : numDigits (n.natAbs : Int) = numDigits n := by simp [numDigits]
      rw [hn] at hle
      have := (str_cases hl m).2 (h.elim Or.inl fun h => h.elim (fun h => Or.inr (by omega)) fun h => absurd h hc)
      rw [he] at this; cases this
    · have hg := g1 fun m hm => (str_cases hl m).1.resolve_right fun h => hb ⟨m, hm, h⟩
      refine ⟨Or.inl hg, fun _ => hg, fun _ => ⟨fun h => ?_, fun h => absurd h hb⟩⟩
      rw [hg] at h; cases h

/-! ## `_int2digits` -/

/-- The docstring of `_int2digits(a, n)`: the list has the digits of `a` in base `2**n`, the lowest first, each below
`2**n`, with the value `a`; the last one is not zero, and the list is empty for 0. `n >= 1`, since there is no base
`2**0`. -/
def Int2DigitsIs (f : Nat → Nat → Py (List Nat)) : Prop :=
  ∀ a n : Nat, 1 ≤ n → ∃ l, f a n = .ok l ∧ (∀ d ∈ l, d < 2 ^ n) ∧ limbVal (2 ^ n) l = a ∧
    (∀ i d, l[i]? = some d → d = a / 2 ^ (i * n) % 2 ^ n) ∧ (∀ d, l.getLast? = some d → d ≠ 0) ∧ (a = 0 ↔ l = [])

def Int2DigitsExact : Prop := Int2DigitsIs int2digits

theorem limbVal_digit {n : Nat} : ∀ {l : List Nat}, (∀ d ∈ l, d < 2 ^ n) → ∀ i d, l[i]? = some d →
    d = limbVal (2 ^ n) l / 2 ^ (i * n) % 2 ^ n
  | [], _, i, d, h => by simp at h
  | x :: l, hb, i, d, h => by
    have hP : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have hx : x < 2 ^ n := hb x (by simp)
    rw [limbVal_cons]
    cases i with
    | zero =>
      simp at h; subst h
      simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ i =>
      have ih := limbVal_digit (l := l) (fun d hd => hb d (by simp [hd])) i d (by simpa using h)
      rw [show (i + 1) * n = n + i * n by rw [Nat.succ_mul, Nat.add_comm], Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hx, Nat.zero_add]
      exact ih

theorem int2DigitsExact_proven : Int2DigitsExact := by
  intro a n hn
  obtain ⟨l, h1, -, h2, h3, h4⟩ := int2digits_spec (a := a) hn
  refine ⟨l, h1, h2, h3, fun i d h => by rw [limbVal_digit h2 i d h, h3], fun d hd => ?_, fun h => ?_, fun h => ?_⟩
  · have hne : l ≠ [] := by intro h; subst h; cases hd
    rw [List.getLast?_eq_some_getLast hne] at hd
    cases hd; exact h4 hne
  · subst h
    have : int2digits 0 n = .ok [] := by
      have h0 : (bitLength 0 + n - 1) / n = 0 := by
        rw [show bitLength 0 = 0 from rfl, Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
      simp only [int2digits, h0]; rfl
    rw [this] at h1; cases h1; rfl
  · subst h; rw [← h3]; rfl

/-! ## `int_divmod` -/

/-- `int_divmod(a, b)`, _pylong.py:528-541, with fuel for its two calls of itself: `~a` is `-a - 1`. -/
def intDivmodF : Nat → Int → Int → Py (Int × Int)
  | 0, _, _ => .error .modelFuel
  | f + 1, a, b =>
    if b = 0 then .error (.zeroDivisionError "division by zero")
    else if b < 0 then do
      let (q, r) ← intDivmodF f (-a) (-b)
      return (q, -r)
    else if a < 0 then do
      let (q, r) ← intDivmodF f (-a - 1) b
      return (-q - 1, b + (-r - 1))
    else do
      let (q, r) ← divmodPos a.toNat b.toNat
      return ((q : Int), (r : Int))

/-- `int_divmod(a, b)`: at most `b < 0`, then `a < 0`, then `_divmod_pos`. -/
def intDivmod (a b : Int) : Py (Int × Int) := intDivmodF 3 a b

/-- `int_divmod(a, b)` for all ints: `ZeroDivisionError('division by zero')` for `b == 0`, and else the pair `q, r` with
`q * b + r == a`, where `r` is 0 or has the sign of `b` and is smaller in absolute value; there is one such pair. -/
def IntDivmodIs (f : Int → Int → Py (Int × Int)) : Prop :=
  ∀ a b : Int, (b = 0 → f a b = .error (.zeroDivisionError "division by zero")) ∧
    (b ≠ 0 → ∃ q r, f a b = .ok (q, r) ∧ IsFloorDivmod a b q r ∧ q = a.fdiv b ∧ r = a.fmod b)

def IntDivmodExact : Prop := IntDivmodIs intDivmod

theorem floor_unique {a b q r q' r' : Int} (hb : b ≠ 0) (h : IsFloorDivmod a b q r) (h' : IsFloorDivmod a b q' r') :
    q = q' ∧ r = r' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := h'
  have key : (q - q') * b = r' - r := by rw [Int.sub_mul]; omega
  have hq : q - q' = 0 := by
    rcases Int.lt_or_gt_of_ne hb with hb | hb
    · have a1 := h3 hb; have a2 := k3 hb
      rcases Int.lt_trichotomy (q - q') 0 with h | h | h
      · have := Int.mul_le_mul_of_nonpos_right (show q - q' ≤ -1 by omega) (Int.le_of_lt hb); omega
      · exact h
      · have := Int.mul_le_mul_of_nonpos_right (show 1 ≤ q - q' by omega) (Int.le_of_lt hb); omega
    · have a1 := h2 hb; have a2 := k2 hb
      rcases Int.lt_trichotomy (q - q') 0 with h | h | h
      · have := Int.mul_le_mul_of_nonneg_right (show q - q' ≤ -1 by omega) (Int.le_of_lt hb); omega
      · exact h
      · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ q - q' by omega) (Int.le_of_lt hb); omega
  rw [hq] at key
  exact ⟨by omega, by omega⟩

theorem intDivmod_pos (f : Nat) (a b : Int) (hb : 0 < b) (ha : 0 ≤ a) :
    ∃ q r, intDivmodF (f + 1) a b = .ok (q, r) ∧ q * b + r = a ∧ 0 ≤ r ∧ r < b := by
  rw [intDivmodF, if_neg (by omega), if_neg (by omega), if_neg (by omega), divmodPos_spec _ _ (by omega)]
  refine ⟨_, _, rfl, ?_, by omega, ?_⟩
  · have := Nat.div_add_mod a.toNat b.toNat
    have h2 : ((b.toNat * (a.toNat / b.toNat) + a.toNat % b.toNat : Nat) : Int) = a := by rw [this]; omega
    rw [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg (Int.le_of_lt hb), Int.mul_comm] at h2
    exact h2
  · have := Nat.mod_lt a.toNat (show 0 < b.toNat by omega); omega

theorem intDivmod_posb (f : Nat) (a b : Int) (hb : 0 < b) :
    ∃ q r, intDivmodF (f + 2) a b = .ok (q, r) ∧ q * b + r = a ∧ 0 ≤ r ∧ r < b := by
  by_cases ha : 0 ≤ a
  · exact intDivmod_pos (f + 1) a b hb ha
  · obtain ⟨q, r, h1, h2, h3, h4⟩ := intDivmod_pos f (-a - 1) b hb (by omega)
    rw [intDivmodF, if_neg (by omega), if_neg (by omega), if_pos (by omega), h1]
    refine ⟨-q - 1, b + (-r - 1), rfl, ?_, by omega, by omega⟩
    rw [Int.sub_mul, Int.neg_mul]; omega

theorem fdiv_floor (a b : Int) (hb : b ≠ 0) : IsFloorDivmod a b (a.fdiv b) (a.fmod b) := by
  refine ⟨by rw [Int.mul_comm]; exact Int.mul_fdiv_add_fmod a b, fun h => ⟨Int.fmod_nonneg_of_pos a h, Int.fmod_lt_of_pos a h⟩,
    fun h => ?_⟩
  have e : a.fmod b = -((-a).fmod (-b)) := by rw [Int.neg_fmod_neg]; omega
  have h1 := Int.fmod_nonneg_of_pos (-a) (show 0 < -b by omega)
  have h2 := Int.fmod_lt_of_pos (-a) (show 0 < -b by omega)
  omega

theorem intDivmodExact_proven : IntDivmodExact := by
  intro a b
  refine ⟨fun h => by rw [intDivmod, intDivmodF, if_pos h], fun hb => ?_⟩
  have key : ∃ q r, intDivmod a b = .ok (q, r) ∧ IsFloorDivmod a b q r := by
    by_cases h : b < 0
    · obtain ⟨q, r, h1, h2, h3, h4⟩ := intDivmod_posb 0 (-a) (-b) (by omega)
      rw [intDivmod, intDivmodF, if_neg hb, if_pos h, h1]
      refine ⟨q, -r, rfl, ?_, fun _ => by omega, fun _ => by omega⟩
      rw [Int.mul_neg] at h2; omega
    · obtain ⟨q, r, h1, h2, h3, h4⟩ := intDivmod_posb 1 a b (by omega)
      exact ⟨q, r, h1, h2, fun _ => ⟨h3, h4⟩, fun _ => by omega⟩
  obtain ⟨q, r, h1, h2⟩ := key
  obtain ⟨h3, h4⟩ := floor_unique hb h2 (fdiv_floor a b hb)
  exact ⟨q, r, h1, h2, h3, h4⟩

end PyLean.LongObj
