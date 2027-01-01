import PyLean.CoreLibs.Sqa.Laws

/-! Sqa: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Sqa
open PyLean.CoreLibs.Flp (T cs)

section
variable {O File S : Type} (W : World O File S)
theorem done_is (c : Int × St O S) (r : Option O × St O S) : Done W c r ↔ r = if c.1 < 0 then (none, c.2) else (some W.nothing, c.2) := by
  unfold Done
  by_cases n : c.1 < 0
  · rw [if_pos n]; exact ⟨fun h => h.1 n, fun h => ⟨fun _ => h, fun p => by omega⟩⟩
  · rw [if_neg n]; exact ⟨fun h => h.2 (by omega), fun h => ⟨fun p => absurd p n, fun _ => h⟩⟩
theorem zero_is (c : Int × St O S) (r : Option O × St O S) : Zero W c r ↔ r = if c.1 ≠ 0 then (none, c.2) else (some W.nothing, c.2) := by
  unfold Zero
  by_cases n : c.1 ≠ 0
  · rw [if_pos n]; exact ⟨fun h => h.1 n, fun h => ⟨fun _ => h, fun p => absurd p n⟩⟩
  · rw [if_neg n]; exact ⟨fun h => h.2 (by omega), fun h => ⟨fun p => absurd p n, fun _ => h⟩⟩
theorem item_fills {o : O} {i : Nat} {x : Item} {l : List Item} {s : St O S} {k : Nat → St O S → Option O × St O S} (h : ∀ t, Fills W o (i + 1) l t (k (i + 1) t)) : Fills W o i (x :: l) s (item_ W o i x s k) := by
  unfold item_
  rcases q : W.make x s with ⟨_ | v, t⟩
  · exact .fails q
  · exact .next q (h _)
theorem fills_one {o : O} {i : Nat} {l : List Item} {s : St O S} {a b : Option O × St O S} (h : Fills W o i l s a) (k : Fills W o i l s b) : a = b := by
  induction h with
  | over => cases k; rfl
  | fails q => cases k with
    | fails p => rw [q] at p; cases p; rfl
    | next p => rw [q] at p; cases p
  | next q _ ih => cases k with
    | fails p => rw [q] at p; cases p
    | next p h => rw [q] at p; cases p; exact ih h
theorem hashFills (h : O) (s : St O S) : Fills W h 0 (hashItems W) s (item_ W h 0 (.long (8 * 8)) s fun field s =>
    item_ W h field (.ssize (2 ^ 61 - 1)) s fun field s => item_ W h field (.long 314159) s fun field s => item_ W h field (.long 0) s fun field s =>
    item_ W h field (.long 1000003) s fun field s => item_ W h field (.str W.hashName) s fun field s => item_ W h field (.long W.hashBits) s fun field s =>
    item_ W h field (.long W.seedBits) s fun field s => item_ W h field (.long 0) s fun _ s => (some h, s)) :=
  item_fills W fun _ => item_fills W fun _ => item_fills W fun _ => item_fills W fun _ => item_fills W fun _ => item_fills W fun _ => item_fills W fun _ => item_fills W fun _ => item_fills W fun _ => .over
end

theorem law : Law fns where
  allocatedBlocks _ _ := rfl
  internedSize W n s := ⟨fun h => if_neg (fun k => k h), fun h => if_pos h⟩
  debugStats W s := by
    refine ⟨fun p => by simp [fns, debugStats_, p], fun p => ⟨fun h => ?_, fun h => ?_⟩⟩ <;> simp [fns, debugStats_, p, h]
  clearTypeCache W s := by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> dsimp only [fns, clearTypeCache_]
    · exact if_pos h
    · exact if_neg (Int.not_lt.2 h)
  clearCaches W s t a b := by
    have e : (if W.tier2 = true then W.invalidateAll 0 s else s) = t := by
      cases h : W.tier2
      · exact (a h).symm
      · exact (b h).symm
    refine ⟨fun h => ?_, fun h => ⟨fun k => ?_, fun k => ?_⟩⟩
    · simp [fns, clearCaches_, e, h]
    · simp [fns, clearCaches_, e, h, k]
    · simp [fns, clearCaches_, e, h, show ¬(W.clearUnused t).1 < 0 by omega]
  isFinalizing W s := ⟨fun h => by simp [fns, isFinalizing_, bool_, h], fun h => by simp [fns, isFinalizing_, bool_, h]⟩
  cpuCount _ _ := rfl
  baserepl _ _ := rfl
  gilEnabled W s := ⟨fun h => by simp [fns, gilEnabled_, h], fun h => by simp [fns, gilEnabled_, h]⟩
  dumpTracelets W path s := by
    dsimp only [fns, dumpTracelets_]
    rcases W.fopen path (cs "wb") s with ⟨_ | f, t⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    · exact ⟨fun h => by (cases h), fun _ h => by cases h; rw [zero_is]⟩
  jitAvailable W s := ⟨fun h => by simp [fns, jitAvailable_, h], fun h => by simp [fns, jitAvailable_, h]⟩
  jitEnabled W s := ⟨fun h => by simp [fns, jitEnabled_, h], fun h => by simp [fns, jitEnabled_, h]⟩
  jitActive W s := ⟨fun h => by simp [fns, jitActive_, h], fun h => by simp [fns, jitActive_, h]⟩
  setFilter W f s := (done_is W _ _).2 rfl
  getFilter W s := by
    dsimp only [fns, getFilter_]
    rcases W.getFilter s with ⟨_ | f, t⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    · exact ⟨fun h => by (cases h), fun _ h => by cases h; rfl⟩
  setLazy W mode s := by
    dsimp only [fns, setLazy_]
    refine ⟨fun h => by rw [h], fun h => ?_, fun h => ?_, fun t h a b => ?_⟩
    · rw [h, zero_is]; exact if_pos rfl
    · rw [h, zero_is]; exact (if_neg (by decide)).trans (if_pos rfl)
    · rw [h]; exact (if_neg a).trans (if_neg b)
  getLazy W s := by
    dsimp only [fns, getLazy_]
    exact ⟨fun h => if_pos h, fun h => (if_neg (by rw [h]; decide)).trans (if_pos h), fun a b => (if_neg a).trans (if_neg b)⟩
  hashInfo W s := by
    dsimp only [fns, hashInfo_]
    rcases W.newHashInfo s with ⟨_ | h, t⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    · exact ⟨fun h => by (cases h), fun _ h => by cases h; exact hashFills W _ _⟩

/-! What has the laws gives the answers of the functions as they are written. -/
section
variable {F : Fns} (q : Law F) {O File S : Type} (W : World O File S) (s : St O S)
include q
theorem allocatedBlocks_det : F.allocatedBlocks W s = allocatedBlocks_ W s := q.allocatedBlocks W s
theorem internedSize_det (n : Int) : F.internedSize W n s = internedSize_ W n s := by
  by_cases h : n = 0
  · rw [(q.internedSize W n s).1 h]; exact ((law.internedSize W n s).1 h).symm
  · rw [(q.internedSize W n s).2 h]; exact ((law.internedSize W n s).2 h).symm
theorem debugStats_det : F.debugStats W s = debugStats_ W s := by
  have h := q.debugStats W s
  have k := law.debugStats W s
  cases p : W.pymalloc with
  | false => exact (h.1 p).trans (k.1 p).symm
  | true => by_cases c : (W.mallocStats .stderr s).1 = 0
            · exact ((h.2 p).1 c).trans ((k.2 p).1 c).symm
            · exact ((h.2 p).2 c).trans ((k.2 p).2 c).symm
theorem clearTypeCache_det : F.clearTypeCache W s = clearTypeCache_ W s := by
  have h := q.clearTypeCache W s
  have k := law.clearTypeCache W s
  rcases Int.lt_or_le (W.warn W.deprecation (cs "sys._clear_type_cache() is deprecated and scheduled for removal in a future version. Use sys._clear_internal_caches() instead.") 1 s).1 0 with c | c
  · exact (h.1 c).trans (k.1 c).symm
  · exact (h.2 c).trans (k.2 c).symm
theorem clearCaches_det : F.clearCaches W s = clearCaches_ W s := by
  have a : W.tier2 = false → (if W.tier2 = true then W.invalidateAll 0 s else s) = s := fun h => by simp [h]
  have b : W.tier2 = true → (if W.tier2 = true then W.invalidateAll 0 s else s) = W.invalidateAll 0 s := fun h => if_pos h
  have h := q.clearCaches W s _ a b
  have k := law.clearCaches W s _ a b
  cases p : W.gilDisabled with
  | false => exact (h.1 p).trans (k.1 p).symm
  | true =>
    rcases Int.lt_or_le (W.clearUnused (if W.tier2 = true then W.invalidateAll 0 s else s)).1 0 with c | c
    · exact ((h.2 p).1 c).trans ((k.2 p).1 c).symm
    · exact ((h.2 p).2 c).trans ((k.2 p).2 c).symm
theorem isFinalizing_det : F.isFinalizing W s = isFinalizing_ W s := by
  cases p : s.finalizing with
  | false => exact ((q.isFinalizing W s).2 p).trans ((law.isFinalizing W s).2 p).symm
  | true => exact ((q.isFinalizing W s).1 p).trans ((law.isFinalizing W s).1 p).symm
theorem gilEnabled_det : F.gilEnabled W s = gilEnabled_ W s := by
  cases p : W.gilDisabled with
  | false => exact ((q.gilEnabled W s).1 p).trans ((law.gilEnabled W s).1 p).symm
  | true => exact ((q.gilEnabled W s).2 p).trans ((law.gilEnabled W s).2 p).symm
theorem dumpTracelets_det (path : O) : F.dumpTracelets W path s = dumpTracelets_ W path s := by
  have h := q.dumpTracelets W path s
  have k := law.dumpTracelets W path s
  cases o : (W.fopen path (cs "wb") s).1 with
  | none => exact (h.1 o).trans (k.1 o).symm
  | some f => exact ((zero_is W _ _).1 (h.2 f o)).trans ((zero_is W _ _).1 (k.2 f o)).symm
theorem jitAvailable_det : F.jitAvailable W s = jitAvailable_ W s := by
  cases p : W.tier2 with
  | false => exact ((q.jitAvailable W s).2 p).trans ((law.jitAvailable W s).2 p).symm
  | true => exact ((q.jitAvailable W s).1 p).trans ((law.jitAvailable W s).1 p).symm
theorem jitEnabled_det : F.jitEnabled W s = jitEnabled_ s := by
  cases p : s.jit with
  | false => exact ((q.jitEnabled W s).2 p).trans ((law.jitEnabled W s).2 p).symm
  | true => exact ((q.jitEnabled W s).1 p).trans ((law.jitEnabled W s).1 p).symm
theorem jitActive_det : F.jitActive W s = jitActive_ s := by
  cases p : s.executor with
  | false => exact ((q.jitActive W s).2 p).trans ((law.jitActive W s).2 p).symm
  | true => exact ((q.jitActive W s).1 p).trans ((law.jitActive W s).1 p).symm
theorem setFilter_det (f : O) : F.setFilter W f s = setFilter_ W f s := (done_is W _ _).1 (q.setFilter W f s)
theorem getFilter_det : F.getFilter W s = getFilter_ W s := by
  have h := q.getFilter W s
  have k := law.getFilter W s
  cases o : (W.getFilter s).1 with
  | none => exact (h.1 o).trans (k.1 o).symm
  | some f => exact (h.2 f o).trans (k.2 f o).symm
theorem setLazy_det (mode : O) : F.setLazy W mode s = setLazy_ W mode s := by
  have h := q.setLazy W mode s
  have k := law.setLazy W mode s
  cases o : W.text mode with
  | none => exact (h.1 o).trans (k.1 o).symm
  | some t =>
    by_cases a : t = cs "normal"
    · rw [a] at o; exact ((zero_is W _ _).1 (h.2.1 o)).trans ((zero_is W _ _).1 (k.2.1 o)).symm
    · by_cases b : t = cs "all"
      · rw [b] at o; exact ((zero_is W _ _).1 (h.2.2.1 o)).trans ((zero_is W _ _).1 (k.2.2.1 o)).symm
      · exact (h.2.2.2 t o a b).trans (k.2.2.2 t o a b).symm
theorem getLazy_det : F.getLazy W s = getLazy_ W s := by
  have h := q.getLazy W s
  have k := law.getLazy W s
  by_cases a : (W.getMode s).1 = 0
  · exact (h.1 a).trans (k.1 a).symm
  · by_cases b : (W.getMode s).1 = 1
    · exact (h.2.1 b).trans (k.2.1 b).symm
    · exact (h.2.2 a b).trans (k.2.2 a b).symm
theorem hashInfo_det : F.hashInfo W s = hashInfo_ W s := by
  have h := q.hashInfo W s
  have k := law.hashInfo W s
  cases o : (W.newHashInfo s).1 with
  | none => exact (h.1 o).trans (k.1 o).symm
  | some f => exact fills_one W (h.2 f o) (k.2 f o)
end
end PyLean.CoreLibs.Sqa
