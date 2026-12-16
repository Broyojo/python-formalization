import PyLean.UnicodeObj.FormatPercent
import PyLean.UnicodeObj.FormatProps

/-!
Properties of `%`-formatting.
-/

namespace PyLean.UnicodeObj

open PyLean

theorem percentIntFastSlow_proven : PercentIntFastSlow := by
  intro v alt t base hb hlen
  obtain ⟨hd, hm⟩ := digitsOf_spec base v.natAbs
  have hneg : ∀ n : Nat, ¬ ((-1 : Int) > n) := by intro n; omega
  have hbase : (if t == 111 then 8 else if t == 120 || t == 88 then 16 else 10) = base := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  simp only [formatLongStr, hbase, longFormat, bind, Except.bind]
  generalize digitsOf base v.natAbs = ds at *
  obtain ⟨d, r, rfl⟩ : ∃ d r, ds = d :: r := by
    cases ds with
    | nil => exact absurd rfl hd
    | cons d r => exact ⟨d, r, rfl⟩
  simp only [List.length_cons] at hlen
  have hd45 : (d == 45) = false := by simpa using hm d List.mem_cons_self
  by_cases hlim : 4300 < r.length + 1 <;>
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    by_cases hv : v < 0 <;> cases alt <;> simp [hv, hd45, hneg, hlim] <;> omega

theorem takeWhile_all {p : Nat → Bool} (l : List Nat) (h : ∀ a ∈ l, p a = true) :
    l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.takeWhile_cons, h x List.mem_cons_self, if_true]
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem dropWhile_all {p : Nat → Bool} (l : List Nat) (h : ∀ a ∈ l, p a = true) :
    l.dropWhile p = [] := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.dropWhile_cons, h x List.mem_cons_self, if_true]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- A format with no `%` is one run, written at once. -/
theorem formatLoop_plain (fmtlen fuel : Nat) (s : Str) (ctx : FCtx) (out : Str)
    (hs : ∀ c ∈ s, c ≠ 37) (hf : 2 ≤ fuel) :
    formatLoop fmtlen fuel s ctx out =
      if s = [] then .ok (out, ctx)
      else if prepareFails out.length s.length then .error writerNoMemory
      else .ok (out ++ s, ctx) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
  cases s with
  | nil => simp [formatLoop]
  | cons c t =>
    have hall : ∀ x ∈ c :: t, (x != 37) = true := fun x hx => by simpa using hs x hx
    have hc : (c != 37) = true := hall c List.mem_cons_self
    have htw : (c :: t).takeWhile (· != 37) = c :: t := takeWhile_all _ hall
    have hdw : (c :: t).dropWhile (· != 37) = [] := dropWhile_all _ hall
    simp only [formatLoop, hc, if_true, htw, hdw, reduceCtorEq, if_false]

/-- A format with no `%` gives itself for an empty tuple, and raises `TypeError` for a
non-empty one, saying none was required and how many came. For every such format (shorter than
`2 ^ 47`, the writer's stated machine limit: no longer `str` exists) and tuple. -/
def PercentNoDirective : Prop :=
  ∀ (fmt : Str) (items : List FObj), (∀ c ∈ fmt, c ≠ 37) → fmt.length < 2 ^ 47 →
    pyUnicodeFormat fmt (.tuple items) =
      if items = [] then .ok fmt
      else .error (.typeError (notConvertedMsg 0 items.length))

theorem percentNoDirective_proven : PercentNoDirective := by
  intro fmt items h hlen
  simp only [pyUnicodeFormat, bind, Except.bind]
  cases fmt with
  | nil =>
    cases items with
    | nil => simp [formatLoop]
    | cons x xs =>
      have : (0 : Int) < ((x :: xs).length : Int) := by simp
      have hn : ¬((xs.length : Int) + 1 < 0) := by omega
      simp [formatLoop, this, hn, FArgs.dictOf]
  | cons c t =>
    rw [formatLoop_plain _ _ _ _ _ h (by simp)]
    have hp : prepareFails 0 ((t.length : Int) + 1) = false := by
      simp only [prepareFails, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      simp only [List.length_cons] at hlen
      refine ⟨?_, by omega⟩
      unfold ssizeMax; omega
    cases items with
    | nil => simp [hp]
    | cons x xs =>
      have : (0 : Int) < ((x :: xs).length : Int) := by simp
      have hn : ¬((xs.length : Int) + 1 < 0) := by omega
      simp [hp, this, hn, FArgs.dictOf]

end PyLean.UnicodeObj
