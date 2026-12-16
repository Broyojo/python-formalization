import PyLean.Datetime.ZoneInstTd

/-!
# Identity of the timedeltas `zoneinfo` hands out, both twins

`LruIdentity` characterises Python's `_load_timedelta` exactly: between two calls for the same
`x`, the object is the same if and only if fewer than 512 distinct other accepted values were
looked up in between, or the value is the shared `timedelta(0)`; otherwise the second call builds
a new object. C's dict never forgets (`TdCIdentity`). So the twins disagree on identity
(`TdTwins`, refuted) once 512 other offsets were loaded in between, as loading zones with many
distinct offsets does.
-/

namespace PyLean.Datetime.Zone.Inst

open PyLean PyLean.Datetime PyLean.Datetime.Zone.Tzpath

def isOkZ {V : Type} (r : ZPy V) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

/-- The object `p` stands for is the shared one exactly for an interned value, and otherwise one
allocated before `n`. -/
def IdOk {V : Type} (intern : V → Bool) (n : Nat) (p : TdId × V) : Prop :=
  match p.1 with
  | .zero => intern p.2 = true
  | .serial m => intern p.2 = false ∧ m < n

theorem idOk_mono {V : Type} {intern : V → Bool} {n m : Nat} {p : TdId × V}
    (h : IdOk intern n p) (hnm : n ≤ m) : IdOk intern m p := by
  obtain ⟨o, w⟩ := p
  cases o with
  | zero => exact h
  | serial k => exact ⟨h.1, Nat.lt_of_lt_of_le h.2 hnm⟩

theorem nextAfter_ge {V : Type} (intern : V → Bool) (v : V) (n : Nat) :
    n ≤ nextAfter intern v n := by
  unfold nextAfter; split <;> omega

theorem idOk_new {V : Type} (intern : V → Bool) (v : V) (n : Nat) :
    IdOk intern (nextAfter intern v n) (newId intern v n, v) := by
  unfold IdOk newId nextAfter
  cases h : intern v <;> simp [h]

/-- The states the cache passes through, from the empty one (`lruValid_empty`, `lruValid_step`):
keys without repeats, at most `maxsize` of them, each accepted by `timedelta` and holding its
value, in the shared object exactly when interned and otherwise in one allocated before `next`. -/
structure LruValid {V : Type} (mk : Int → ZPy V) (intern : V → Bool) (st : Lru V) : Prop where
  nodup : st.keys.Nodup
  len : st.keys.length ≤ lruMax
  obj : ∀ k ∈ st.keys, ∃ v, mk k = .ok v ∧ (st.res k).2 = v ∧ IdOk intern st.next (st.res k)

theorem lruValid_empty {V : Type} (mk : Int → ZPy V) (intern : V → Bool) (res : Int → TdId × V)
    (next : Nat) : LruValid mk intern ⟨[], res, next⟩ :=
  ⟨List.nodup_nil, by simp [lruMax], by simp⟩

theorem mem_keys1 {l : List Int} {c : Prop} [Decidable c] {k : Int}
    (h : k ∈ (if c then l else l.dropLast)) : k ∈ l := by
  split at h
  · exact h
  · exact (List.dropLast_sublist l).subset h

theorem nodup_keys1 {l : List Int} {c : Prop} [Decidable c] (h : l.Nodup) :
    (if c then l else l.dropLast).Nodup := by
  split
  · exact h
  · exact h.sublist (List.dropLast_sublist l)

theorem lruValid_step {V : Type} (mk : Int → ZPy V) (intern : V → Bool) (st : Lru V) (x : Int)
    (h : LruValid mk intern st) : LruValid mk intern (loadTdPy mk intern st x).1 := by
  unfold loadTdPy
  by_cases hx : x ∈ st.keys
  · simp only [hx, if_true]
    refine ⟨List.nodup_cons.2 ⟨h.nodup.not_mem_erase, h.nodup.erase x⟩, ?_, ?_⟩
    · simp only [List.length_cons, List.length_erase_of_mem hx]
      have := List.length_pos_of_mem hx
      have := h.len; omega
    · intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact h.obj _ hx
      · exact h.obj k (List.mem_of_mem_erase hk)
  · simp only [hx, if_false]
    cases hm : mk x with
    | error e => exact h
    | ok v =>
      refine ⟨List.nodup_cons.2 ⟨fun hm' => hx (mem_keys1 hm'), nodup_keys1 h.nodup⟩, ?_, ?_⟩
      · have := h.len
        by_cases hl : st.keys.length < lruMax
        · simp only [hl, if_true, List.length_cons]; omega
        · rw [if_neg hl, List.length_cons, List.length_dropLast]
          have hp : 0 < st.keys.length := by
            have : ¬ (st.keys.length < lruMax) := hl
            simp only [lruMax] at this ⊢; omega
          omega
      · intro k hk
        rcases List.mem_cons.1 hk with rfl | hk
        · exact ⟨v, hm, by simp, by simpa using idOk_new intern v st.next⟩
        · have hkx : k ≠ x := fun e => hx (e ▸ mem_keys1 hk)
          obtain ⟨w, h1, h2, h3⟩ := h.obj k (mem_keys1 hk)
          simp only [hkx, if_false]
          exact ⟨w, h1, h2, idOk_mono h3 (nextAfter_ge intern v st.next)⟩

/-- `acc` after a call with `y`: `distOk`'s step. -/
def accStep {V : Type} (mk : Int → ZPy V) (acc : List Int) (y : Int) : List Int :=
  match mk y with
  | .ok _ => if y ∈ acc then acc else acc ++ [y]
  | .error _ => acc

theorem distOk_cons {V : Type} (mk : Int → ZPy V) (acc : List Int) (y : Int) (ys : List Int) :
    distOk mk acc (y :: ys) = distOk mk (accStep mk acc y) ys := by
  cases h : mk y with
  | ok _ => by_cases hy : y ∈ acc <;> simp [distOk, accStep, h, hy]
  | error _ => simp [distOk, accStep, h]

/-- Since the call for `x` that gave `nv`, `acc` lists the distinct accepted other values called:
while fewer than 512, `x`'s link is behind exactly their links; from 512 on, `x` is out. -/
def XInv {V : Type} (intern : V → Bool) (st : Lru V) (x : Int) (nv : TdId × V)
    (acc : List Int) : Prop :=
  st.res x = nv ∧ IdOk intern st.next nv ∧ x ∉ acc ∧ acc.Nodup ∧
    ((acc.length < lruMax ∧ ∃ pre post, st.keys = pre ++ x :: post ∧ (∀ k, k ∈ pre ↔ k ∈ acc) ∧
        pre.length = acc.length) ∨
      (lruMax ≤ acc.length ∧ x ∉ st.keys))

theorem accStep_sub {V : Type} (mk : Int → ZPy V) (acc : List Int) (y : Int) :
    acc.length ≤ (accStep mk acc y).length := by
  unfold accStep
  split
  · split <;> simp
  · exact Nat.le_refl _

theorem accStep_x {V : Type} (mk : Int → ZPy V) (acc : List Int) (x y : Int) (hx : x ∉ acc)
    (hyx : y ≠ x) : x ∉ accStep mk acc y := by
  unfold accStep
  split
  · split
    · exact hx
    · simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hx, fun e => hyx e.symm⟩
  · exact hx

theorem accStep_nodup {V : Type} (mk : Int → ZPy V) (acc : List Int) (y : Int) (h : acc.Nodup) :
    (accStep mk acc y).Nodup := by
  unfold accStep
  split
  · split
    · exact h
    · rename_i hy
      rw [List.nodup_append]
      exact ⟨h, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, fun a ha b hb => by
        simp at hb; subst hb; exact fun e => hy (e ▸ ha)⟩
  · exact h

theorem xinv_step {V : Type} (mk : Int → ZPy V) (intern : V → Bool) (st : Lru V) (x y : Int)
    (nv : TdId × V) (acc : List Int) (hv : LruValid mk intern st) (hi : XInv intern st x nv acc)
    (hyx : y ≠ x) : XInv intern (loadTdPy mk intern st y).1 x nv (accStep mk acc y) := by
  obtain ⟨hres, hn, hxacc, hnd, hcase⟩ := hi
  have hx' := accStep_x mk acc x y hxacc hyx
  have hnd' := accStep_nodup mk acc y hnd
  have hge' := accStep_sub mk acc y
  have hxy : ¬((x == y) = true) := by simpa using fun e => hyx e.symm
  unfold loadTdPy
  by_cases hy : y ∈ st.keys
  · simp only [hy, if_true]
    obtain ⟨v', hmk, _, _⟩ := hv.obj y hy
    refine ⟨hres, hn, hx', hnd', ?_⟩
    rcases hcase with ⟨hlt, pre, post, hk, hmem, hlen⟩ | ⟨hge, hxk⟩
    · have hndk := hv.nodup
      rw [hk] at hndk
      have hpre : pre.Nodup := (List.nodup_append.1 hndk).1
      by_cases hya : y ∈ acc
      · have hyp : y ∈ pre := (hmem y).2 hya
        have hacc : accStep mk acc y = acc := by simp [accStep, hmk, hya]
        rw [hacc]
        refine Or.inl ⟨hlt, y :: pre.erase y, post, ?_, ?_, ?_⟩
        · show y :: st.keys.erase y = (y :: pre.erase y) ++ x :: post
          rw [hk, List.erase_append_left _ hyp]; rfl
        · intro k
          rw [List.mem_cons, hpre.mem_erase_iff, ← hmem k]
          constructor
          · rintro (rfl | ⟨_, h⟩)
            · exact hyp
            · exact h
          · intro h; by_cases e : k = y
            · exact Or.inl e
            · exact Or.inr ⟨e, h⟩
        · rw [List.length_cons, List.length_erase_of_mem hyp]
          have := List.length_pos_of_mem hyp; omega
      · have hyp : y ∉ pre := fun h => hya ((hmem y).1 h)
        have hypost : y ∈ post := by
          rw [hk] at hy
          rcases List.mem_append.1 hy with h | h
          · exact absurd h hyp
          · rcases List.mem_cons.1 h with e | h
            · exact absurd e hyx
            · exact h
        have hacc : accStep mk acc y = acc ++ [y] := by simp [accStep, hmk, hya]
        rw [hacc]
        have hl := hv.len
        rw [hk] at hl
        simp only [List.length_append, List.length_cons] at hl
        have := List.length_pos_of_mem hypost
        refine Or.inl ⟨?_, y :: pre, post.erase y, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil, lruMax] at hl ⊢
          omega
        · show y :: st.keys.erase y = (y :: pre) ++ x :: post.erase y
          rw [hk, List.erase_append_right _ hyp, List.erase_cons_tail hxy]; rfl
        · intro k
          rw [List.mem_cons, List.mem_append, List.mem_singleton, hmem k]
          constructor
          · rintro (h | h)
            · exact Or.inr h
            · exact Or.inl h
          · rintro (h | h)
            · exact Or.inr h
            · exact Or.inl h
        · simp [hlen]
    · refine Or.inr ⟨Nat.le_trans hge hge', ?_⟩
      intro hm
      rcases List.mem_cons.1 hm with e | hm
      · exact hyx e.symm
      · exact hxk (List.mem_of_mem_erase hm)
  · simp only [hy, if_false]
    cases hmk : mk y with
    | error e =>
      have hacc : accStep mk acc y = acc := by simp [accStep, hmk]
      rw [hacc]
      exact ⟨hres, hn, hxacc, hnd, hcase⟩
    | ok v' =>
      have hxres : (if x = y then (newId intern v' st.next, v') else st.res x) = nv := by
        rw [if_neg (fun e => hyx e.symm)]; exact hres
      refine ⟨hxres, idOk_mono hn (nextAfter_ge intern v' st.next), hx', hnd', ?_⟩
      rcases hcase with ⟨hlt, pre, post, hk, hmem, hlen⟩ | ⟨hge, hxk⟩
      · have hya : y ∉ acc := fun h => hy (by rw [hk]; exact List.mem_append_left _ ((hmem y).2 h))
        have hacc : accStep mk acc y = acc ++ [y] := by simp [accStep, hmk, hya]
        rw [hacc]
        have hndk := hv.nodup
        rw [hk] at hndk
        have hxpre : x ∉ pre := by
          intro h
          have := (List.nodup_append.1 hndk).2.2 x h x (List.mem_cons_self)
          exact this rfl
        have hmem' : ∀ k, k ∈ y :: pre ↔ k ∈ acc ++ [y] := by
          intro k
          rw [List.mem_cons, List.mem_append, List.mem_singleton, hmem k]
          constructor
          · rintro (h | h)
            · exact Or.inr h
            · exact Or.inl h
          · rintro (h | h)
            · exact Or.inr h
            · exact Or.inl h
        have hlen' : (y :: pre).length = (acc ++ [y]).length := by simp [hlen]
        by_cases hl : st.keys.length < lruMax
        · simp only [hl, if_true]
          refine Or.inl ⟨?_, y :: pre, post, by rw [hk]; rfl, hmem', hlen'⟩
          rw [hk] at hl
          simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
          omega
        · simp only [hl, if_false]
          have hl2 := hv.len
          by_cases hpost : post = []
          · subst hpost
            refine Or.inr ⟨?_, ?_⟩
            · rw [hk] at hl
              simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
              omega
            · rw [hk, List.dropLast_concat]
              intro hm
              rcases List.mem_cons.1 hm with e | hm
              · exact hyx e.symm
              · exact hxpre hm
          · refine Or.inl ⟨?_, y :: pre, post.dropLast, ?_, hmem', hlen'⟩
            · rw [hk] at hl2
              have := List.length_pos_iff.2 hpost
              simp only [List.length_append, List.length_cons, List.length_nil, lruMax] at hl2 ⊢
              omega
            · rw [hk, List.dropLast_append_cons, List.dropLast_cons_of_ne_nil hpost]; rfl
      · refine Or.inr ⟨Nat.le_trans hge hge', ?_⟩
        intro hm
        rcases List.mem_cons.1 hm with e | hm
        · exact hyx e.symm
        · exact hxk (mem_keys1 hm)

theorem xinv_run {V : Type} (mk : Int → ZPy V) (intern : V → Bool) (x : Int) (nv : TdId × V) :
    ∀ (ys : List Int) (st : Lru V) (acc : List Int), LruValid mk intern st →
      XInv intern st x nv acc → x ∉ ys →
      LruValid mk intern (runTdPy mk intern st ys).1 ∧
        XInv intern (runTdPy mk intern st ys).1 x nv (distOk mk acc ys)
  | [], st, acc, hv, hi, _ => ⟨hv, hi⟩
  | y :: ys, st, acc, hv, hi, hx => by
    have hyx : y ≠ x := fun e => hx (e ▸ List.mem_cons_self)
    have hx' : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    have := xinv_run mk intern x nv ys (loadTdPy mk intern st y).1 (accStep mk acc y)
      (lruValid_step mk intern st y hv) (xinv_step mk intern st x y nv acc hv hi hyx) hx'
    simp only [runTdPy, distOk_cons]
    exact this

/-- Exact identity of `_load_timedelta`'s objects, over any value type and constructor `mk` whose
values `intern` says are shared. For every reachable cache state, every `x` and every sequence
`ys` of other `int`s called after it: if `timedelta(seconds=x)` raises, the call raises it and
leaves the cache as it was; otherwise the call returns an object holding that value, and the next
call for `x` returns the same object if and only if fewer than 512 distinct values among `ys` were
accepted by the constructor or the value is interned (`timedelta(0)`); from 512 on it returns the
object built then. Hypotheses: `LruValid` is the type invariant of the cache's states;
`x ∉ ys` makes the two calls consecutive calls for `x`. -/
def LruIdentity : Prop :=
  ∀ (V : Type) (mk : Int → ZPy V) (intern : V → Bool) (st : Lru V) (x : Int) (ys : List Int),
    LruValid mk intern st → x ∉ ys →
    (∀ e, mk x = .error e → loadTdPy mk intern st x = (st, .error e)) ∧
    (∀ v, mk x = .ok v →
      (∃ o, (loadTdPy mk intern st x).2 = .ok (o, v)) ∧
      ((loadTdPy mk intern (runTdPy mk intern (loadTdPy mk intern st x).1 ys).1 x).2 =
          (loadTdPy mk intern st x).2 ↔
        (distOk mk [] ys).length < lruMax ∨ intern v = true) ∧
      (lruMax ≤ (distOk mk [] ys).length →
        (loadTdPy mk intern (runTdPy mk intern (loadTdPy mk intern st x).1 ys).1 x).2 =
          .ok (newId intern v (runTdPy mk intern (loadTdPy mk intern st x).1 ys).1.next, v)))

theorem xinv_first {V : Type} (mk : Int → ZPy V) (intern : V → Bool) (st : Lru V) (x : Int)
    (v : V) (hv : LruValid mk intern st) (hm : mk x = .ok v) :
    ∃ o, (loadTdPy mk intern st x).2 = .ok (o, v) ∧
      XInv intern (loadTdPy mk intern st x).1 x (o, v) [] := by
  unfold loadTdPy
  by_cases hx : x ∈ st.keys
  · simp only [hx, if_true]
    obtain ⟨w, hw, h2, h3⟩ := hv.obj x hx
    rw [hm] at hw
    cases hw
    have he : st.res x = ((st.res x).1, v) := by rw [← h2]
    refine ⟨(st.res x).1, by rw [← he], ?_⟩
    refine ⟨he, by rw [← he]; exact h3, List.not_mem_nil, List.nodup_nil,
      Or.inl ⟨by simp [lruMax], [], st.keys.erase x, rfl, by simp, rfl⟩⟩
  · simp only [hx, if_false, hm]
    exact ⟨newId intern v st.next, rfl, by simp, idOk_new intern v st.next, List.not_mem_nil,
      List.nodup_nil, Or.inl ⟨by simp [lruMax], [], _, rfl, by simp, rfl⟩⟩

theorem newId_eq_iff {V : Type} (intern : V → Bool) (v : V) (n : Nat) (o : TdId)
    (hid : IdOk intern n (o, v)) : ((newId intern v n, v) = (o, v) ↔ intern v = true) := by
  cases o with
  | zero =>
    have h : intern v = true := hid
    simp [newId, h]
  | serial m =>
    have h : intern v = false ∧ m < n := hid
    simp only [newId, h.1, Bool.false_eq_true, if_false, Prod.mk.injEq, TdId.serial.injEq,
      and_true, iff_false]
    omega

theorem lruIdentity_proven : LruIdentity := by
  intro V mk intern st x ys hv hx
  refine ⟨fun e he => ?_, fun v hm => ?_⟩
  · have hxk : x ∉ st.keys := fun h => by
      obtain ⟨w, hw, _⟩ := hv.obj x h
      rw [he] at hw; cases hw
    simp [loadTdPy, he, hxk]
  obtain ⟨o, h1, hi⟩ := xinv_first mk intern st x v hv hm
  obtain ⟨hv2, hi2⟩ := xinv_run mk intern x (o, v) ys _ [] (lruValid_step mk intern st x hv) hi hx
  refine ⟨⟨o, h1⟩, ?_⟩
  rw [h1]
  generalize (runTdPy mk intern (loadTdPy mk intern st x).1 ys).1 = s2 at hv2 hi2 ⊢
  obtain ⟨hres, hn, _, _, hcase⟩ := hi2
  rcases hcase with ⟨hlt, pre, post, hk, _, _⟩ | ⟨hge, hxk⟩
  · have hxin : x ∈ s2.keys := by rw [hk]; simp
    have : (loadTdPy mk intern s2 x).2 = .ok (o, v) := by simp [loadTdPy, hxin, hres]
    rw [this]
    exact ⟨⟨fun _ => Or.inl hlt, fun _ => rfl⟩, fun h => absurd hlt (Nat.not_lt.2 h)⟩
  · have : (loadTdPy mk intern s2 x).2 = .ok (newId intern v s2.next, v) := by
      simp [loadTdPy, hxk, hm]
    rw [this]
    refine ⟨?_, fun _ => rfl⟩
    rw [Except.ok.injEq, newId_eq_iff intern v s2.next o hn]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · exact absurd h (Nat.not_lt.2 hge)
      · exact h

/-- C's `load_timedelta` always returns the object it returned before for the same value, after any
calls in between. -/
def TdCIdentity : Prop :=
  ∀ (st : TdDict) (x : Int) (ys : List Int),
    (loadTdC (runTdC (loadTdC st x).1 ys).1 x).2 = (loadTdC st x).2

theorem tdC_keep (x : Int) (s : TdId) :
    ∀ (ys : List Int) (st : TdDict), x ∈ st.keys → st.res x = s →
      x ∈ (runTdC st ys).1.keys ∧ (runTdC st ys).1.res x = s
  | [], st, h1, h2 => ⟨h1, h2⟩
  | y :: ys, st, h1, h2 => by
    simp only [runTdC]
    apply tdC_keep x s ys
    · unfold loadTdC; split
      · exact h1
      · exact List.mem_cons_of_mem _ h1
    · unfold loadTdC; split
      · exact h2
      · rename_i hy
        have : x ≠ y := fun e => hy (e ▸ h1)
        simp [this, h2]

theorem tdCIdentity_proven : TdCIdentity := by
  intro st x ys
  have hfirst : x ∈ (loadTdC st x).1.keys ∧ (loadTdC st x).1.res x = (loadTdC st x).2 := by
    unfold loadTdC; split
    · exact ⟨by assumption, rfl⟩
    · simp
  obtain ⟨h1, h2⟩ := tdC_keep x _ ys _ hfirst.1 hfirst.2
  have key : ∀ s : TdDict, x ∈ s.keys → (loadTdC s x).2 = s.res x :=
    fun s h => by simp [loadTdC, h]
  rw [key _ h1, h2]

/-- The broad twin statement: from fresh caches, the next call for `x` gives the object the
previous one gave in Python exactly when it does in C. -/
def TdTwins : Prop :=
  ∀ (x : Int) (ys : List Int), x ∉ ys →
    ((loadTdPy tdOfSeconds deltaInterned (runTdPy tdOfSeconds deltaInterned
        (loadTdPy tdOfSeconds deltaInterned ⟨[], fun _ => (.zero, ⟨0, 0, 0⟩), 0⟩ x).1 ys).1 x).2
        = (loadTdPy tdOfSeconds deltaInterned ⟨[], fun _ => (.zero, ⟨0, 0, 0⟩), 0⟩ x).2 ↔
      (loadTdC (runTdC (loadTdC ⟨[], fun _ => .zero, 0⟩ x).1 ys).1 x).2 =
        (loadTdC ⟨[], fun _ => .zero, 0⟩ x).2)

theorem tdOfSeconds_val (n : Nat) (h : n < 86400) : tdOfSeconds (n : Int) = .ok ⟨0, n, 0⟩ := by
  have e : (0 : Int) + 0 * 1000 + (n : Int) * 1000000 + 0 * 60000000 + 0 * 3600000000 +
      0 * 86400000000 + 0 * 604800000000 = (n : Int) * 1000000 := by omega
  have h1 : (n : Int) * 1000000 / 1000000 / 86400 = 0 := by omega
  have h2 : (n : Int) / 86400 = 0 := by omega
  have h3 : (n : Int) % 86400 = n := by omega
  simp [tdOfSeconds, deltaC, e, usToDeltaC, h1, h2, h3, asCInt, checkDeltaDayRange,
    MAX_DELTA_DAYS, liftPy, bind, Except.bind, pure, Except.pure]

theorem tdOfSeconds_ok (n : Nat) (h : n < 86400) : isOkZ (tdOfSeconds (n : Int)) = true := by
  rw [tdOfSeconds_val n h]; rfl

theorem distOk_all {V : Type} (mk : Int → ZPy V) :
    ∀ (ys acc : List Int), (∀ y ∈ ys, isOkZ (mk y) = true) → (acc ++ ys).Nodup →
      distOk mk acc ys = acc ++ ys
  | [], acc, _, _ => by simp [distOk]
  | y :: ys, acc, hok, hnd => by
    rw [distOk_cons]
    have hy : y ∉ acc := fun h => by
      have := (List.nodup_append.1 hnd).2.2 y h y (List.mem_cons_self)
      exact this rfl
    have hacc : accStep mk acc y = acc ++ [y] := by
      have := hok y List.mem_cons_self
      unfold accStep
      cases h : mk y with
      | ok _ => simp [hy]
      | error _ => simp [isOkZ, h] at this
    rw [hacc, distOk_all mk ys (acc ++ [y]) (fun z hz => hok z (List.mem_cons_of_mem _ hz))
      (by simpa using hnd)]
    simp

/-- The 512 offsets `1..512` seconds. -/
def manyOffsets : List Int := (List.range' 1 512).map (fun n : Nat => (n : Int))

/-- After offset 3600, then the 512 offsets `1..512`, offset 3600 again: Python's
`_load_timedelta` builds a new `timedelta(seconds=3600)` (the first one was evicted), C's cache
returns the first one. -/
theorem tdTwins_refuted : ¬TdTwins := by
  intro H
  have hnd : manyOffsets.Nodup :=
    List.Pairwise.map (fun n : Nat => (n : Int)) (fun a b (h : a ≠ b) e => h (by omega))
      (List.nodup_range' (s := 1) (n := 512))
  have hok : ∀ y ∈ manyOffsets, isOkZ (tdOfSeconds y) = true := by
    intro y hy
    simp only [manyOffsets, List.mem_map, List.mem_range'] at hy
    obtain ⟨n, ⟨_, hn⟩, rfl⟩ := hy
    exact tdOfSeconds_ok n (by omega)
  have hx : (3600 : Int) ∉ manyOffsets := by
    simp only [manyOffsets, List.mem_map, List.mem_range', not_exists, not_and]
    intro n ⟨h1, _⟩ e; omega
  have hlen : (distOk tdOfSeconds [] manyOffsets).length = 512 := by
    rw [distOk_all tdOfSeconds manyOffsets [] hok (by simpa using hnd)]
    simp [manyOffsets]
  have h0 : tdOfSeconds 3600 = .ok ⟨0, 3600, 0⟩ := tdOfSeconds_val 3600 (by omega)
  have hP := (lruIdentity_proven Delta tdOfSeconds deltaInterned
    ⟨[], fun _ => (.zero, ⟨0, 0, 0⟩), 0⟩ 3600 manyOffsets (lruValid_empty _ _ _ _) hx).2 _ h0
  have hC := tdCIdentity_proven ⟨[], fun _ => .zero, 0⟩ 3600 manyOffsets
  have := hP.2.1.1 ((H 3600 manyOffsets hx).2 hC)
  rw [hlen] at this
  exact absurd this (by decide)

end PyLean.Datetime.Zone.Inst
