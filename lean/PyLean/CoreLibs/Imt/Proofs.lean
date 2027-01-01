import PyLean.CoreLibs.Imt.Laws

/-! Imt: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Imt
open PyLean.CoreLibs.Flp (T cs)

theorem lookup_is {G : Type} (text : Nat → Bytes) (name : Bytes) : ∀ (table : List (Entry G)), ((∀ e ∈ table, text e.name ≠ name) → lookup_ text name table = none) ∧
    ∀ (before : List (Entry G)) (e : Entry G) after, table = before ++ e :: after → (∀ e ∈ before, text e.name ≠ name) → text e.name = name → lookup_ text name table = some before.length := by
  intro table
  unfold lookup_
  refine ⟨fun h => List.findIdx?_eq_none_iff.2 fun e m => decide_eq_false (h e m), fun before e after h1 h2 h3 => ?_⟩
  subst h1
  rw [List.findIdx?_append, List.findIdx?_eq_none_iff.2 fun e m => decide_eq_false (h2 e m), List.findIdx?_cons]
  simp [h3]
section
variable {P G S O : Type} {W : World P G S O}
theorem names_is {text : Nat → Bytes} : ∀ (t : List (Entry G)) (l : List O) (s : S), Names W text t l s (names_ W text t l s)
  | [], _, _ => rfl
  | e :: t, l, s => by
    unfold Names names_
    rcases ho : W.str (text e.name) s with ⟨_ | o, s1⟩
    · exact ⟨fun _ => rfl, fun _ h => (by cases h)⟩
    · refine ⟨fun h => (by cases h), fun x h => ?_⟩
      cases h
      dsimp only
      rcases ha : W.append o s1 with ⟨_ | _, s2⟩
      · exact ⟨fun _ => rfl, fun h => (by cases h)⟩
      · exact ⟨fun h => (by cases h), fun _ => names_is t (l ++ [o]) s2⟩
theorem names_one {text : Nat → Bytes} : ∀ {t : List (Entry G)} {l : List O} {s : S} {r r' : Option (List O) × S}, Names W text t l s r → Names W text t l s r' → r = r'
  | [], _, _, _, _, h, k => h.trans k.symm
  | e :: t, l, s, r, r', h, k => by
    unfold Names at h k
    cases ho : (W.str (text e.name) s).1 with
    | none => exact (h.1 ho).trans (k.1 ho).symm
    | some x =>
      have h := h.2 x ho
      have k := k.2 x ho
      dsimp only at h k
      cases ha : (W.append x (W.str (text e.name) s).2).1 with
      | false => exact (h.1 ha).trans (k.1 ha).symm
      | true => exact names_one (h.2 ha) (k.2 ha)
theorem upd [DecidableEq P] {p : P} {m mem : P → List (Entry G)} {v : List (Entry G)} (h1 : mem p = v) (h2 : ∀ x, x ≠ p → mem x = m x) : (fun x => if x = p then v else m x) = mem := funext fun x => by
  by_cases c : x = p
  · rw [if_pos c, c, h1]
  · rw [if_neg c, h2 x c]
end

theorem law : Law fns where
  lookup := lookup_is
  extend {P G S O _} W new s := by
    dsimp only [fns, extend_]
    refine ⟨fun h => if_pos (Option.isSome_iff_ne_none.2 h), fun h => ?_⟩
    rw [h]
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    refine ⟨fun e => by rw [e]; rfl, fun e => ?_⟩
    have n0 : new.length ≠ 0 := fun q => e (List.length_eq_zero_iff.1 q)
    rw [if_neg n0, List.length_append]
    have m : most = 2 ^ 60 - 2 := by decide
    rw [m]
    refine ⟨fun c => ?_, fun c => ?_⟩
    · rw [if_neg (by omega)]
      rcases s with ⟨_, _, _, _, _, _⟩
      cases h
      rfl
    · rw [if_pos c]
      simp only [size]
      rcases ha : W.realloc s.copy (16 * ((s.mem s.inittab).length + new.length + 1)) s.out with ⟨_ | p, o⟩
      · exact ⟨fun _ => rfl, fun _ _ h => (by cases h)⟩
      · refine ⟨fun h => (by cases h), fun x mem h h1 h2 => ?_⟩
        cases h
        dsimp only
        by_cases z : s.copy = some s.inittab
        · simp only [z, ne_eq, not_true_eq_false, if_false, List.take_length, upd h1 h2]
        · simp only [if_pos z, List.take_length, upd h1 h2]
  append W name init s := by
    dsimp only [fns, append_]
    refine ⟨fun h => if_pos (Option.isSome_iff_ne_none.2 h), fun h => ?_⟩
    rw [h]
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    refine ⟨fun e => ?_, fun n e => by rw [e]⟩
    rw [e]
    unfold extend_
    rw [h]
    rfl
  init W s := by
    dsimp only [fns, init_]
    rw [show ((s.mem s.inittab).length + 1) * size = 16 * ((s.mem s.inittab).length + 1) from Nat.mul_comm _ _]
    rcases ha : W.malloc (16 * ((s.mem s.inittab).length + 1)) s.out with ⟨_ | p, o⟩
    · exact ⟨fun _ => rfl, fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => (by cases h), fun x mem h h1 h2 => ?_⟩
      cases h
      dsimp only
      rw [upd h1 h2]
  fini _ _ := rfl
  getNames W text table s := by
    dsimp only [fns, getNames_]
    rcases hl : W.newList s with ⟨_ | _, s1⟩
    · exact ⟨fun _ => rfl, fun h => (by cases h)⟩
    · exact ⟨fun h => (by cases h), fun _ => names_is table [] s1⟩

section
variable {F : Fns} (q : Law F)
include q
theorem lookup_det {G : Type} (text : Nat → Bytes) (name : Bytes) (table : List (Entry G)) : F.lookup text name table = lookup_ text name table := by
  by_cases h : ∀ e ∈ table, text e.name ≠ name
  · exact ((q.lookup text name table).1 h).trans ((lookup_is text name table).1 h).symm
  · have : ∃ (before : List (Entry G)) (e : Entry G) (after : List (Entry G)), table = before ++ e :: after ∧ (∀ e ∈ before, text e.name ≠ name) ∧ text e.name = name := by
      induction table with
      | nil => exact absurd (fun _ m => absurd m List.not_mem_nil) h
      | cons x t ih =>
        by_cases c : text x.name = name
        · exact ⟨[], x, t, rfl, fun _ m => absurd m List.not_mem_nil, c⟩
        · obtain ⟨b, e, a, h1, h2, h3⟩ := ih fun k => h fun e m => (List.mem_cons.1 m).elim (fun m => by rw [m]; exact c) (k e)
          exact ⟨x :: b, e, a, by rw [h1]; rfl, fun e m => (List.mem_cons.1 m).elim (fun m => by rw [m]; exact c) (h2 e), h3⟩
    obtain ⟨b, e, a, h1, h2, h3⟩ := this
    exact ((q.lookup text name table).2 b e a h1 h2 h3).trans ((lookup_is text name table).2 b e a h1 h2 h3).symm
variable {P G S O : Type} (W : World P G S O)
theorem extend_det [DecidableEq P] (new : List (Entry G)) (s : St P G S) : F.extend W new s = extend_ W new s := by
  have a := q.extend W new s
  have b := law.extend W new s
  by_cases h : s.internal = none
  · have a := a.2 h
    have b := b.2 h
    by_cases e : new = []
    · exact (a.1 e).trans (b.1 e).symm
    · have a := a.2 e
      have b := b.2 e
      rcases Nat.lt_or_ge (2 ^ 60 - 2) (s.mem s.inittab ++ new).length with c | c
      · exact (a.1 c).trans (b.1 c).symm
      · have a := a.2 c
        have b := b.2 c
        cases hr : (W.realloc s.copy (16 * ((s.mem s.inittab ++ new).length + 1)) s.out).1 with
        | none => exact (a.1 hr).trans (b.1 hr).symm
        | some p =>
          have h1 : (fun x => if x = p then s.mem s.inittab ++ new else s.mem x) p = s.mem s.inittab ++ new := if_pos rfl
          have h2 : ∀ x, x ≠ p → (fun x => if x = p then s.mem s.inittab ++ new else s.mem x) x = s.mem x := fun x h => if_neg h
          exact (a.2 p _ hr h1 h2).trans (b.2 p _ hr h1 h2).symm
  · exact (a.1 h).trans (b.1 h).symm
theorem append_det [DecidableEq P] (name : Option Nat) (init : Option G) (s : St P G S) : F.append W name init s = append_ W name init s := by
  have a := q.append W name init s
  have b := law.append W name init s
  by_cases h : s.internal = none
  · cases name with
    | none => exact ((a.2 h).1 rfl).trans ((b.2 h).1 rfl).symm
    | some n => exact (((a.2 h).2 n rfl).trans (extend_det q W _ s)).trans ((b.2 h).2 n rfl).symm
  · exact (a.1 h).trans (b.1 h).symm
theorem init_det [DecidableEq P] (s : St P G S) : F.init W s = init_ W s := by
  have a := q.init W s
  have b := law.init W s
  cases hr : (W.malloc (16 * ((s.mem s.inittab).length + 1)) s.out).1 with
  | none => exact (a.1 hr).trans (b.1 hr).symm
  | some p =>
    have h1 : (fun x => if x = p then s.mem s.inittab else s.mem x) p = s.mem s.inittab := if_pos rfl
    have h2 : ∀ x, x ≠ p → (fun x => if x = p then s.mem s.inittab else s.mem x) x = s.mem x := fun x h => if_neg h
    exact (a.2 p _ hr h1 h2).trans (b.2 p _ hr h1 h2).symm
theorem fini_det (s : St P G S) : F.fini W s = fini_ W s := q.fini W s
theorem getNames_det (text : Nat → Bytes) (table : List (Entry G)) (s : S) : F.getNames W text table s = getNames_ W text table s := by
  have a := q.getNames W text table s
  have b := law.getNames W text table s
  cases hl : (W.newList s).1 with
  | false => exact (a.1 hl).trans (b.1 hl).symm
  | true => exact names_one (a.2 hl) (b.2 hl)
end
end PyLean.CoreLibs.Imt
