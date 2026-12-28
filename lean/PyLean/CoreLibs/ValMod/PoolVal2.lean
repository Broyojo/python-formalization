import PyLean.CoreLibs.ValMod.PoolVal
import PyLean.CoreLibs.ValMod.UqAuth

/-! # `as_completed`, `KqueueSelector.select` and `_args_from_interpreter_flags` on actual values -/

namespace PyLean.CoreLibs.ValMod.Pool

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

/-! ## `as_completed(fs, timeout)` (`Lib/concurrent/futures/_base.py:193-253`) -/

/-- How the iteration ends: it is over; TimeoutError with "n (of m) futures unfinished"; or it still waits
when nothing more happens -/
inductive Stop | over | timeout (n m : Nat) | waits
deriving DecidableEq
/-- One turn of `while pending`: `left` is `end_time - time.monotonic()`, `futures` those that have
completed when the waiter is asked -/
structure Turn where
  left : Int
  futures : List Nat

/-- `_yield_finished_futures` (`:171-190`) for a list that was reversed yields it in its order; `pending`
loses each one. -/
def turns (timed : Bool) (total : Nat) : List Turn → (pending : List Nat) → List Nat × Stop
  | ts, pending =>
    if pending = [] then ([], .over)
    else match ts with
      | [] => ([], .waits)
      | t :: r =>
        if timed && decide (t.left < 0) then ([], .timeout pending.length total)
        else let x := turns timed total r (t.futures.foldl (fun p f => p.erase f) pending); (t.futures ++ x.1, x.2)
/-- `order` is the order in which `list` takes the futures of a set. -/
def asCompleted (done : Nat → Bool) (order : List Nat → List Nat) (fs0 : List Nat) (timed : Bool) (ts : List Turn) : List Nat × Stop :=
  let fs := fs0.eraseDups
  let finished := fs.filter done
  let pending := fs.filter fun f => !finished.contains f
  let x := turns timed fs.length ts pending
  ((order finished).reverse ++ x.1, x.2)

/-- **`as_completed(fs, timeout)`**, if each future completes once: it gives first, in some order, the
futures that are complete at the beginning, and then the others in the order in which they complete, turn by
turn, so each future at most once. It is over when it has given all; before a turn that begins after the end
of the time it raises TimeoutError with the numbers of the futures that are left and of all. -/
def AsCompletedSpec (F : (Nat → Bool) → (List Nat → List Nat) → List Nat → Bool → List Turn → List Nat × Stop) : Prop :=
  ∀ done order fs0 timed ts, (∀ l, (order l).Perm l) → (ts.flatMap (·.futures)).Nodup → (∀ t ∈ ts, ∀ f ∈ t.futures, f ∈ fs0 ∧ done f = false) →
    ∃ first j, (F done order fs0 timed ts).1 = first ++ (ts.take j).flatMap (·.futures) ∧ first.Nodup ∧ (∀ f, f ∈ first ↔ f ∈ fs0 ∧ done f = true) ∧
      (F done order fs0 timed ts).1.Nodup ∧ j ≤ ts.length ∧ (timed = true → ∀ t ∈ ts.take j, 0 ≤ t.left) ∧
      let all := fun i => ∀ f ∈ fs0, f ∈ first ++ (ts.take i).flatMap (·.futures)
      (∀ i, i < j → ¬all i) ∧
      ((F done order fs0 timed ts).2 = .over ↔ all j) ∧
      ((F done order fs0 timed ts).2 = .waits ↔ ¬all j ∧ j = ts.length) ∧
      ∀ n m, (F done order fs0 timed ts).2 = .timeout n m → ¬all j ∧ timed = true ∧ (∃ t, ts[j]? = some t ∧ t.left < 0) ∧
        m = fs0.eraseDups.length ∧ n + (F done order fs0 timed ts).1.length = m

theorem foldl_erase (l : List Nat) : ∀ (p : List Nat), p.Nodup → (l.foldl (fun p f => p.erase f) p) = p.filter fun f => !l.contains f := by
  induction l with
  | nil => intro p _; exact (List.filter_eq_self.2 (by simp)).symm
  | cons a l ih =>
    intro p hp
    rw [List.foldl_cons, ih _ (hp.erase a), hp.erase_eq_filter, List.filter_filter]
    apply List.filter_congr; intro x _; by_cases e : x = a <;> simp [e]

theorem turns_spec (timed : Bool) (total : Nat) : ∀ (ts : List Turn) (pending : List Nat), pending.Nodup → (ts.flatMap (·.futures)).Nodup → (∀ t ∈ ts, ∀ f ∈ t.futures, f ∈ pending) →
    ∃ j, (turns timed total ts pending).1 = (ts.take j).flatMap (·.futures) ∧ j ≤ ts.length ∧ (timed = true → ∀ t ∈ ts.take j, 0 ≤ t.left) ∧
      let all := fun i => ∀ f ∈ pending, f ∈ (ts.take i).flatMap (·.futures)
      (∀ i, i < j → ¬all i) ∧
      ((turns timed total ts pending).2 = .over ↔ all j) ∧
      ((turns timed total ts pending).2 = .waits ↔ ¬all j ∧ j = ts.length) ∧
      ∀ n m, (turns timed total ts pending).2 = .timeout n m → ¬all j ∧ timed = true ∧ (∃ t, ts[j]? = some t ∧ t.left < 0) ∧
        m = total ∧ n + ((ts.take j).flatMap (·.futures)).length = pending.length := by
  intro ts
  induction ts with
  | nil =>
    intro pending _ _ _
    refine ⟨0, ?_⟩
    unfold turns
    by_cases h : pending = []
    · subst h; simp
    · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ h
      rw [if_neg h]; simp only [List.take_nil, List.flatMap_nil, List.not_mem_nil]
      refine ⟨trivial, Nat.le_refl _, by simp, by simp, ?_, ?_, by simp⟩
      · simp only [reduceCtorEq, false_iff]; exact fun h2 => h2 f hf
      · simp only [true_iff]; exact ⟨fun h2 => h2 f hf, rfl⟩
  | cons t r ih =>
    intro pending hp hn hm
    unfold turns
    by_cases h : pending = []
    · subst h; exact ⟨0, by simp⟩
    · obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ h
      rw [if_neg h]
      dsimp only
      by_cases c : (timed && decide (t.left < 0)) = true
      · rw [if_pos c]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        refine ⟨0, rfl, by simp, by simp, by simp, ?_, ?_, ?_⟩
        · simp only [reduceCtorEq, false_iff]; exact fun h2 => by simpa using h2 g hg
        · simp only [reduceCtorEq, false_iff]; rintro ⟨_, h2⟩; simp at h2
        · intro n m h2; injection h2 with h2 h3; subst h2 h3
          exact ⟨fun h2 => by simpa using h2 g hg, c.1, ⟨t, rfl, c.2⟩, rfl, by simp⟩
      · rw [if_neg c]
        rw [List.flatMap_cons, List.nodup_append] at hn
        have hq := foldl_erase t.futures pending hp
        have hqm : ∀ f, f ∈ pending.filter (fun f => !t.futures.contains f) ↔ f ∈ pending ∧ f ∉ t.futures := fun f => by simp
        rw [hq]
        obtain ⟨j, h1, h2, h3, h4, h5, h6, h7⟩ := ih (pending.filter fun f => !t.futures.contains f) (hp.filter _) hn.2.1 (fun u hu f hf => (hqm f).2 ⟨hm u (by simp [hu]) f hf, fun h9 =>
          hn.2.2 f h9 f (List.mem_flatMap.2 ⟨u, hu, hf⟩) rfl⟩)
        have hall : ∀ i, (∀ f ∈ pending.filter (fun f => !t.futures.contains f), f ∈ (r.take i).flatMap (·.futures)) ↔ ∀ f ∈ pending, f ∈ ((t :: r).take (i + 1)).flatMap (·.futures) := by
          intro i
          simp only [List.take_succ_cons, List.flatMap_cons, List.mem_append, hqm]
          exact ⟨fun h f hf => if h9 : f ∈ t.futures then .inl h9 else .inr (h f ⟨hf, h9⟩), fun h f hf => (h f hf.1).resolve_left hf.2⟩
        refine ⟨j + 1, by rw [h1]; rfl, by simpa using h2, ?_, ?_, by rw [h5]; exact hall j, by rw [h6]; show ¬(∀ f ∈ _, _) ∧ _ ↔ _; rw [hall j]; simp, ?_⟩
        · intro ht u hu
          rw [List.take_succ_cons, List.mem_cons] at hu
          rcases hu with rfl | hu
          · subst ht; simp at c; exact c
          · exact h3 ht u hu
        · intro i hi
          cases i with
          | zero => exact fun h2 => by simpa using h2 g hg
          | succ i => show ¬(∀ f ∈ pending, _); rw [← hall i]; exact h4 i (by omega)
        · intro n m h9
          obtain ⟨a1, a2, a3, a4, a5⟩ := h7 n m h9
          refine ⟨by show ¬(∀ f ∈ pending, _); rw [← hall j]; exact a1, a2, a3, a4, ?_⟩
          rw [List.take_succ_cons, List.flatMap_cons, List.length_append]
          have e : (pending.filter fun f => !t.futures.contains f).length + t.futures.length = pending.length := by
            have e1 : (pending.filter fun f => t.futures.contains f).Perm t.futures := by
              rw [List.perm_ext_iff_of_nodup (hp.filter _) hn.1]
              intro f; rw [List.mem_filter, List.contains_iff_mem]; exact ⟨fun h => h.2, fun h => ⟨hm t (by simp) f h, h⟩⟩
            rw [← e1.length_eq, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter, Nat.add_comm]
            exact (List.length_eq_countP_add_countP _).symm
          omega

theorem asCompleted_spec : AsCompletedSpec asCompleted := by
  intro done order fs0 timed ts ho hn hm
  have hn0 := nodup_eraseDups fs0
  have hp : (fs0.eraseDups.filter fun f => !(fs0.eraseDups.filter done).contains f) = fs0.eraseDups.filter fun f => !done f := by
    apply List.filter_congr; intro x hx; cases hd : done x <;> simp [hd, List.mem_eraseDups.1 hx]
  have hpm : ∀ f, f ∈ fs0.eraseDups.filter (fun f => !done f) ↔ f ∈ fs0 ∧ done f = false := fun f => by simp [List.mem_eraseDups]
  obtain ⟨j, h1, h2, h3, h4, h5, h6, h7⟩ := turns_spec timed fs0.eraseDups.length ts _ (hn0.filter fun f => !done f) hn fun t ht f hf => (hpm f).2 (hm t ht f hf)
  have hf : ∀ f, f ∈ (order (fs0.eraseDups.filter done)).reverse ↔ f ∈ fs0 ∧ done f = true := fun f => by
    rw [List.mem_reverse, (ho _).mem_iff, List.mem_filter, List.mem_eraseDups]
  have hfn : (order (fs0.eraseDups.filter done)).reverse.Nodup := (List.reverse_perm _).nodup_iff.2 ((ho _).nodup_iff.2 (hn0.filter _))
  have hall : ∀ i, (∀ f ∈ fs0.eraseDups.filter (fun f => !done f), f ∈ (ts.take i).flatMap (·.futures)) ↔ ∀ f ∈ fs0, f ∈ (order (fs0.eraseDups.filter done)).reverse ++ (ts.take i).flatMap (·.futures) := by
    intro i
    simp only [List.mem_append, hf, hpm]
    constructor
    · intro h f h8; cases hd : done f with
      | true => exact .inl ⟨h8, rfl⟩
      | false => exact .inr (h f ⟨h8, hd⟩)
    · rintro h f ⟨h8, h9⟩; exact (h f h8).resolve_left fun h => by rw [h9] at h; cases h.2
  have hs : ((ts.take j).flatMap (·.futures)).Sublist (ts.flatMap (·.futures)) := by
    conv => rhs; rw [← List.take_append_drop j ts, List.flatMap_append]
    exact List.sublist_append_left _ _
  unfold asCompleted
  dsimp only
  rw [hp, h1]
  refine ⟨_, j, rfl, hfn, hf, ?_, h2, h3, fun i hi => by rw [← hall i]; exact h4 i hi, by rw [h5, ← hall j], by rw [h6, ← hall j], fun n m h => ?_⟩
  · refine List.nodup_append.2 ⟨hfn, hs.nodup hn, ?_⟩
    rintro a h8 b h9 rfl
    obtain ⟨t, ht, h10⟩ := List.mem_flatMap.1 (hs.subset h9)
    have := (hm t ht a h10).2; rw [((hf a).1 h8).2] at this; cases this
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h7 n m h
    refine ⟨by rw [← hall j]; exact a1, a2, a3, a4, ?_⟩
    rw [List.length_append, List.length_reverse, (ho _).length_eq, a4]
    have e : (fs0.eraseDups.filter done).length + (fs0.eraseDups.filter fun f => !done f).length = fs0.eraseDups.length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      have := List.length_eq_countP_add_countP done (l := fs0.eraseDups)
      simp only [Bool.not_eq_true, Bool.decide_eq_false] at this; exact this.symm
    omega

/-! ## `KqueueSelector.select(timeout)` (`Lib/selectors.py:540-561`) -/

/-- KQ_FILTER_READ, KQ_FILTER_WRITE, and another filter -/
inductive Filter | read | write | other
deriving DecidableEq
/-- A key has its file descriptor and what it is registered for; the events are EVENT_READ = 1 and
EVENT_WRITE = 2. The first part is what `control` is asked: `max_ev` and the timeout. -/
def kqSelect (keys : List (Int × Nat)) (maxEvents : Nat) (timeout : Option Int) (events : Option (List (Int × Filter))) : (Nat × Option Int) × List (Int × Nat) :=
  let timeout := timeout.map fun t => max t 0
  let maxEv := if maxEvents = 0 then 1 else maxEvents
  match events with
  | none => ((maxEv, timeout), [])
  | some l => ((maxEv, timeout), l.filterMap fun kev =>
      (keys.find? fun k => k.1 == kev.1).map fun key =>
        ((key.1, ((if kev.2 = .read then 1 else 0) ||| (if kev.2 = .write then 2 else 0)) &&& key.2) : Int × Nat))
/-- **`select(timeout)`**: `control` is asked for as many events as are registered, but for one at least, with
no negative timeout. For each event of a registered descriptor, in the order of the system, there is a pair
of its key and READ or WRITE, the event that came, if the key is registered for it, else 0; nothing for
other descriptors, and nothing if the call is interrupted (`none`). -/
def KqSpec (F : List (Int × Nat) → Nat → Option Int → Option (List (Int × Filter)) → (Nat × Option Int) × List (Int × Nat)) : Prop :=
  ∀ keys n timeout events, (keys.map Prod.fst).Nodup → (∀ k ∈ keys, k.2 < 4) →
    (F keys n timeout events).1.1 = max n 1 ∧
    ((timeout = none → (F keys n timeout events).1.2 = none) ∧ ∀ t, timeout = some t → ∃ u, (F keys n timeout events).1.2 = some u ∧ 0 ≤ u ∧ (0 ≤ t → u = t) ∧ (t ≤ 0 → u = 0)) ∧
    (events = none → (F keys n timeout events).2 = []) ∧
    ∀ l, events = some l → ∃ masks : List (Option (Int × Nat)), (F keys n timeout events).2 = masks.filterMap id ∧ masks.length = l.length ∧
      ∀ i (h : i < l.length) (h2 : i < masks.length), ((∀ r, (l[i].1, r) ∉ keys) → masks[i] = none) ∧
        ∀ r, (l[i].1, r) ∈ keys → masks[i] = some (l[i].1, match l[i].2 with
          | .read => if r = 1 ∨ r = 3 then 1 else 0 | .write => if r = 2 ∨ r = 3 then 2 else 0 | .other => 0)

theorem kq_spec : KqSpec kqSelect := by
  intro keys n timeout events hn hk
  have e1 : (kqSelect keys n timeout events).1 = (if n = 0 then 1 else n, timeout.map fun t => max t 0) := by cases events <;> rfl
  refine ⟨by rw [e1]; dsimp only; split <;> omega, ⟨fun h => by rw [e1, h]; rfl, fun t h => ⟨max t 0, by rw [e1, h]; rfl, by omega, by omega, by omega⟩⟩, fun h => by subst h; rfl, fun l h => ?_⟩
  subst h
  refine ⟨l.map fun kev => (keys.find? fun k => k.1 == kev.1).map fun key =>
        ((key.1, ((if kev.2 = .read then 1 else 0) ||| (if kev.2 = .write then 2 else 0)) &&& key.2) : Int × Nat), ?_, by simp, fun i h h2 => ?_⟩
  · rw [List.filterMap_map]; rfl
  · rw [List.getElem_map]
    generalize l[i] = kev
    constructor
    · intro h3
      have : (keys.find? fun k => k.1 == kev.1) = none := by
        rw [List.find?_eq_none]; intro k hk h4; simp only [beq_iff_eq] at h4; exact h3 k.2 (h4 ▸ hk)
      rw [this]; rfl
    · intro r h3
      have : (keys.find? fun k => k.1 == kev.1) = some (kev.1, r) := by
        cases hf : (keys.find? fun k => k.1 == kev.1) with
        | none => rw [List.find?_eq_none] at hf; exact absurd (hf _ h3) (by simp)
        | some k =>
          have h4 := List.mem_of_find?_eq_some hf
          have h5 := List.find?_some hf; simp only [beq_iff_eq] at h5
          congr 1; exact inj_nodup hn h4 h3 h5
      rw [this]
      have h5 := hk _ h3
      dsimp only at h5
      obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      all_goals rcases kev with ⟨a, _ | _ | _⟩ <;> simp
where
  inj_nodup : ∀ {l : List (Int × Nat)}, (l.map Prod.fst).Nodup → ∀ {a b}, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
    intro l; induction l with
    | nil => intro _ a b h; cases h
    | cons x l ih =>
      intro hn a b ha hb e
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 ha with e1 | ha1 <;> rcases List.mem_cons.1 hb with e2 | hb1
      · rw [e1, e2]
      · exact absurd (by rw [← e1, e]; exact List.mem_map_of_mem (f := Prod.fst) hb1) hn.1
      · exact absurd (by rw [← e2, ← e]; exact List.mem_map_of_mem (f := Prod.fst) ha1) hn.1
      · exact ih hn.2 ha1 hb1 e

/-! ## `_args_from_interpreter_flags()` (`Lib/subprocess.py:421-480`, with `:411-418`) -/

structure Flags where
  optimize : Nat
  debug : Nat
  dontWriteBytecode : Nat
  noSite : Nat
  verbose : Nat
  bytesWarning : Nat
  quiet : Nat
  isolated : Bool
  ignoreEnvironment : Bool
  noUserSite : Bool
  safePath : Bool
  devMode : Bool
  warnoptions : List T
  /-- `none` is the value True -/
  xoptions : List (T × Option T)
/-- `list.remove(x)` -/
def removeV (l : List T) (x : T) : Except V (List T) := if x ∈ l then .ok (l.erase x) else .error (.exc "ValueError" [.str (cs "list.remove(x): x not in list")])
/-- `le` is the order of texts. -/
def interpreterArgs (le : T → T → Bool) (f : Flags) : Except V (List T) := do
  let args := if f.optimize > 0 then [cs "-" ++ List.replicate f.optimize 79] else []
  let args := [(f.debug, 100), (f.dontWriteBytecode, 66), (f.noSite, 83), (f.verbose, 118), (f.bytesWarning, 98), (f.quiet, 113)].foldl
    (fun args (p : Nat × Nat) => if p.1 > 0 then args ++ [cs "-" ++ List.replicate p.1 p.2] else args) args
  let args := if f.isolated then args ++ [cs "-I"] else
    let args := if f.ignoreEnvironment then args ++ [cs "-E"] else args
    let args := if f.noUserSite then args ++ [cs "-s"] else args
    if f.safePath then args ++ [cs "-P"] else args
  let warnopts ← (if f.bytesWarning > 1 then removeV f.warnoptions (cs "error::BytesWarning")
    else if f.bytesWarning ≠ 0 then removeV f.warnoptions (cs "default::BytesWarning") else .ok f.warnoptions)
  let warnopts ← (if f.devMode then removeV warnopts (cs "default") else .ok warnopts)
  let args := warnopts.foldl (fun args opt => args ++ [cs "-W" ++ opt]) args
  let args := if f.devMode then args ++ [cs "-X", cs "dev"] else args
  return ((f.xoptions.map Prod.fst).mergeSort le).foldl (fun args opt =>
    if opt = cs "dev" then args
    else args ++ [cs "-X", match (Uq.dget f.xoptions opt).getD none with | none => opt | some value => opt ++ cs "=" ++ value]) args

/-- An option of the command line: a letter that is written `n` times, -W or -X -/
inductive Opt | letter (c n : Nat) | warn (t : T) | x (name : T) (value : Option T)
deriving DecidableEq
def Opt.text : Opt → List T
  | .letter c n => [45 :: List.replicate n c]
  | .warn t => [45 :: 87 :: t]
  | .x o v => [[45, 88], match v with | none => o | some v => o ++ 61 :: v]
/-- The letters that say the flags: O, d, B, S, v, b and q as often as the flag counts; I for the isolated
mode, else E, s and P. -/
def Letter (f : Flags) (c n : Nat) : Prop :=
  (0 < n ∧ ((c = 79 ∧ n = f.optimize) ∨ (c = 100 ∧ n = f.debug) ∨ (c = 66 ∧ n = f.dontWriteBytecode) ∨ (c = 83 ∧ n = f.noSite) ∨ (c = 118 ∧ n = f.verbose) ∨
    (c = 98 ∧ n = f.bytesWarning) ∨ (c = 113 ∧ n = f.quiet))) ∨
  (n = 1 ∧ ((c = 73 ∧ f.isolated = true) ∨ (f.isolated = false ∧ ((c = 69 ∧ f.ignoreEnvironment = true) ∨ (c = 115 ∧ f.noUserSite = true) ∨ (c = 80 ∧ f.safePath = true)))))
/-- `rest` is `l` without its first `t`. -/
def Without (l : List T) (t : T) (rest : List T) : Prop := ∃ a b, l = a ++ t :: b ∧ t ∉ a ∧ rest = a ++ b
/-- The options of the warnings that the interpreter did not add itself: it adds one for -b and one for -X dev. -/
def Own (f : Flags) (w : List T) : Prop := ∃ v, (1 < f.bytesWarning → Without f.warnoptions (cs "error::BytesWarning") v) ∧ (f.bytesWarning = 1 → Without f.warnoptions (cs "default::BytesWarning") v) ∧
  (f.bytesWarning = 0 → v = f.warnoptions) ∧ (f.devMode = true → Without v (cs "default") w) ∧ (f.devMode = false → w = v)
/-- **`_args_from_interpreter_flags()`**: the letters of the flags, each once; then a -W for each own option
of the warnings, in their order; then `-X dev` in the development mode, and a -X for every other option of
`sys._xoptions`, in the order of the names, with `=` and its value unless this is True. ValueError if a
warning that the interpreter adds itself is not there. -/
def InterpreterArgsSpec (F : (T → T → Bool) → Flags → Except V (List T)) : Prop := ∀ le f,
  (∀ a b c, le a b = true → le b c = true → le a c = true) → (∀ a b, (le a b || le b a) = true) → (f.xoptions.map Prod.fst).Nodup →
  (∀ w, Own f w → ∃ letters xs, F le f = .ok ((letters ++ w.map Opt.warn ++ (if f.devMode then [Opt.x (cs "dev") none] else []) ++ xs).flatMap Opt.text) ∧
    letters.Nodup ∧ (∀ o, o ∈ letters ↔ ∃ c n, o = .letter c n ∧ Letter f c n) ∧
    ∃ l : List (T × Option T), xs = l.map (fun p => Opt.x p.1 p.2) ∧ l.Perm (f.xoptions.filter fun p => p.1 ≠ cs "dev") ∧ (l.map Prod.fst).Pairwise (fun a b => le a b = true)) ∧
  ((¬∃ w, Own f w) → F le f = .error (.exc "ValueError" [.str (cs "list.remove(x): x not in list")]))

theorem removeV_ok {l : List T} {x : T} (h : x ∈ l) : ∃ r, removeV l x = .ok r ∧ Without l x r := by
  obtain ⟨a, b, h1, h2, h3⟩ := List.exists_erase_eq h
  exact ⟨_, if_pos h, a, b, h2, h1, h3⟩
theorem without_one {l : List T} {x : T} {r : List T} (h : Without l x r) : removeV l x = .ok r := by
  obtain ⟨a, b, rfl, h2, rfl⟩ := h
  unfold removeV; rw [if_pos (by simp), List.erase_append_right _ h2]; simp
theorem without_no {l : List T} {x : T} (h : ¬∃ r, Without l x r) : removeV l x = .error (.exc "ValueError" [.str (cs "list.remove(x): x not in list")]) :=
  if_neg fun h2 => h (by obtain ⟨r, _, h3⟩ := removeV_ok h2; exact ⟨r, h3⟩)

/-- The letters, as they are written -/
def lettersOf (f : Flags) : List Opt :=
  ([(f.optimize, 79), (f.debug, 100), (f.dontWriteBytecode, 66), (f.noSite, 83), (f.verbose, 118), (f.bytesWarning, 98), (f.quiet, 113)].filter fun p => decide (p.1 > 0)).map (fun p : Nat × Nat => .letter p.2 p.1) ++
  if f.isolated then [.letter 73 1] else (if f.ignoreEnvironment then [.letter 69 1] else []) ++ (if f.noUserSite then [.letter 115 1] else []) ++ if f.safePath then [.letter 80 1] else []

theorem foldl_flat {A : Type} (g : A → List T) : ∀ (l : List A) (a : List T), l.foldl (fun a x => a ++ g x) a = a ++ l.flatMap g
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_flat g l]; simp

theorem dget_mem {l : List (T × Option T)} (hn : (l.map Prod.fst).Nodup) {p : T × Option T} (h : p ∈ l) : Uq.dget l p.1 = some p.2 := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with rfl | h
    · simp [Uq.dget]
    · have : ¬x.1 = p.1 := fun e => hn.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) h)
      rw [Uq.dget, if_neg this]; exact ih hn.2 h

theorem args_body (le : T → T → Bool) (f : Flags) (w v : List T)
    (h1 : (if f.bytesWarning > 1 then removeV f.warnoptions (cs "error::BytesWarning") else if f.bytesWarning ≠ 0 then removeV f.warnoptions (cs "default::BytesWarning") else .ok f.warnoptions) = .ok v)
    (h2 : (if f.devMode then removeV v (cs "default") else .ok v) = .ok w) :
    interpreterArgs le f = .ok ((lettersOf f).flatMap Opt.text ++ w.flatMap (fun t => [cs "-W" ++ t]) ++ (if f.devMode then [cs "-X", cs "dev"] else []) ++
      ((f.xoptions.map Prod.fst).mergeSort le).flatMap fun opt => if opt = cs "dev" then [] else [cs "-X", match (Uq.dget f.xoptions opt).getD none with | none => opt | some value => opt ++ cs "=" ++ value]) := by
  unfold interpreterArgs
  dsimp only
  rw [h1]
  simp only [bind, Except.bind]
  rw [h2]
  simp only [pure, Except.pure]
  have e1 : ∀ (l : List T) (a : List T), l.foldl (fun args opt => if opt = cs "dev" then args else args ++ [cs "-X", match (Uq.dget f.xoptions opt).getD none with | none => opt | some value => opt ++ cs "=" ++ value]) a =
      a ++ l.flatMap fun opt => if opt = cs "dev" then [] else [cs "-X", match (Uq.dget f.xoptions opt).getD none with | none => opt | some value => opt ++ cs "=" ++ value] := by
    intro l; induction l with
    | nil => simp
    | cons x l ih => intro a; rw [List.foldl_cons, ih]; by_cases e : x = cs "dev" <;> simp [e]
  have e2 : ∀ (l : List (Nat × Nat)) (a : List T), l.foldl (fun args p => if p.1 > 0 then args ++ [cs "-" ++ List.replicate p.1 p.2] else args) a =
      a ++ ((l.filter fun p => decide (p.1 > 0)).map (fun p : Nat × Nat => Opt.letter p.2 p.1)).flatMap Opt.text := by
    intro l; induction l with
    | nil => simp
    | cons x l ih => intro a; rw [List.foldl_cons, ih]; by_cases e : x.1 > 0 <;> simp [e, Opt.text, List.filter_cons, show cs "-" = [45] from rfl]
  rw [e1, foldl_flat (fun t => [cs "-W" ++ t]), e2]
  congr 1; unfold lettersOf
  rw [List.filter_cons, List.flatMap_append]
  cases f.isolated <;> cases f.ignoreEnvironment <;> cases f.noUserSite <;> cases f.safePath <;> cases f.devMode <;> by_cases e : f.optimize > 0 <;>
    simp [e, Opt.text, List.filter_cons, show cs "-" = [45] from rfl, show cs "-I" = [45, 73] from rfl, show cs "-E" = [45, 69] from rfl, show cs "-s" = [45, 115] from rfl, show cs "-P" = [45, 80] from rfl]

theorem letters_ok (f : Flags) : (lettersOf f).Nodup ∧ ∀ o, o ∈ lettersOf f ↔ ∃ c n, o = .letter c n ∧ Letter f c n := by
  constructor
  · let code : Opt → Nat := fun o => match o with | .letter c _ => c | _ => 0
    have hs : ((lettersOf f).map code).Sublist ([79, 100, 66, 83, 118, 98, 113] ++ [73, 69, 115, 80]) := by
      unfold lettersOf; rw [List.map_append]
      refine List.Sublist.append ?_ ?_
      · rw [List.map_map]
        exact (List.filter_sublist (l := [(f.optimize, 79), (f.debug, 100), (f.dontWriteBytecode, 66), (f.noSite, 83), (f.verbose, 118), (f.bytesWarning, 98), (f.quiet, 113)])).map Prod.snd
      · cases f.isolated <;> cases f.ignoreEnvironment <;> cases f.noUserSite <;> cases f.safePath <;> decide
    exact List.Pairwise.of_map code (fun a b h e => h (by rw [e])) (hs.nodup (by decide))
  · intro o; unfold lettersOf Letter
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
    constructor
    · rintro (⟨p, ⟨h1, h2⟩, rfl⟩ | h)
      · refine ⟨_, _, rfl, .inl ⟨h2, ?_⟩⟩; rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · revert h; cases f.isolated <;> cases f.ignoreEnvironment <;> cases f.noUserSite <;> cases f.safePath <;> simp <;> grind
    · rintro ⟨c, n, rfl, ⟨h1, h2⟩ | ⟨rfl, h2⟩⟩
      · exact .inl ⟨(n, c), ⟨by simpa [and_comm] using h2, h1⟩, rfl⟩
      · right; revert h2; cases f.isolated <;> cases f.ignoreEnvironment <;> cases f.noUserSite <;> cases f.safePath <;> simp <;> grind

theorem interpreterArgs_spec : InterpreterArgsSpec interpreterArgs := by
  intro le f ht htot hn
  constructor
  · rintro w ⟨v, h1, h2, h3, h4, h5⟩
    have e1 : (if f.bytesWarning > 1 then removeV f.warnoptions (cs "error::BytesWarning") else if f.bytesWarning ≠ 0 then removeV f.warnoptions (cs "default::BytesWarning") else .ok f.warnoptions) = .ok v := by
      by_cases c : f.bytesWarning > 1
      · rw [if_pos c]; exact without_one (h1 c)
      · rw [if_neg c]; by_cases c2 : f.bytesWarning = 0
        · rw [if_neg (by simp [c2]), h3 c2]
        · rw [if_pos c2]; exact without_one (h2 (by omega))
    have e2 : (if f.devMode then removeV v (cs "default") else .ok v) = .ok w := by
      cases hd : f.devMode with
      | true => rw [if_pos rfl]; exact without_one (h4 hd)
      | false => rw [if_neg (by simp), h5 hd]
    -- the pairs in the order of their names
    let ks := (f.xoptions.map Prod.fst).mergeSort le
    let l := (ks.filter fun k => decide (k ≠ cs "dev")).map fun k => (k, (Uq.dget f.xoptions k).getD none)
    have hp : ks.Perm (f.xoptions.map Prod.fst) := List.mergeSort_perm _ _
    refine ⟨lettersOf f, l.map fun p => Opt.x p.1 p.2, ?_, (letters_ok f).1, (letters_ok f).2, l, rfl, ?_, ?_⟩
    · rw [args_body le f w v e1 e2]
      congr 1
      simp only [List.flatMap_append, List.flatMap_map, l]
      congr 1
      · cases f.devMode <;> rfl
      · show ks.flatMap _ = _
        induction ks with
        | nil => rfl
        | cons k ks ih =>
          rw [List.flatMap_cons, List.filter_cons]
          by_cases e : k = cs "dev"
          · simp [e] at ih ⊢; exact ih
          · simp only [e, ne_eq, not_false_iff, decide_true, if_true, if_false, List.flatMap_cons]
            rw [← ih]; congr 1
            simp only [Opt.text]; cases (Uq.dget f.xoptions k).getD none <;> simp [show cs "=" = [61] from rfl, show cs "-X" = [45, 88] from rfl]
    · have e3 : (f.xoptions.map Prod.fst).filter (fun k => decide (k ≠ cs "dev")) = (f.xoptions.filter fun p => decide (p.1 ≠ cs "dev")).map Prod.fst := by rw [List.filter_map]; rfl
      have e4 := ((hp.filter fun k => decide (k ≠ cs "dev")).map fun k => (k, (Uq.dget f.xoptions k).getD none))
      rw [e3, List.map_map] at e4
      refine e4.trans (List.Perm.of_eq ?_)
      conv => rhs; rw [← List.map_id (f.xoptions.filter _)]
      apply List.map_congr_left
      intro p hp; show (p.1, (Uq.dget f.xoptions p.1).getD none) = p
      rw [dget_mem hn (List.mem_filter.1 hp).1]; rfl
    · show ((List.map _ _).map Prod.fst).Pairwise _
      rw [List.map_map, show (Prod.fst ∘ fun k : T => (k, (Uq.dget f.xoptions k).getD none)) = id from rfl, List.map_id]
      exact (List.pairwise_mergeSort ht htot _).filter _
  · intro h
    have key : ∀ v, (if f.bytesWarning > 1 then removeV f.warnoptions (cs "error::BytesWarning") else if f.bytesWarning ≠ 0 then removeV f.warnoptions (cs "default::BytesWarning") else .ok f.warnoptions) = .ok v →
        (if f.devMode then removeV v (cs "default") else .ok v) = .error (.exc "ValueError" [.str (cs "list.remove(x): x not in list")]) := by
      intro v hv
      have hv2 : (1 < f.bytesWarning → Without f.warnoptions (cs "error::BytesWarning") v) ∧ (f.bytesWarning = 1 → Without f.warnoptions (cs "default::BytesWarning") v) ∧ (f.bytesWarning = 0 → v = f.warnoptions) := by
        have ok : ∀ x, removeV f.warnoptions x = .ok v → Without f.warnoptions x v := fun x hx => by
          by_cases c : x ∈ f.warnoptions
          · obtain ⟨r, h1, h2⟩ := removeV_ok c; rw [h1] at hx; injection hx with hx; exact hx ▸ h2
          · unfold removeV at hx; rw [if_neg c] at hx; cases hx
        refine ⟨fun c => ok _ (by rw [if_pos c] at hv; exact hv), fun c => ok _ (by rw [if_neg (by omega), if_pos (by omega)] at hv; exact hv), fun c => ?_⟩
        rw [if_neg (by omega), if_neg (by omega)] at hv; injection hv with hv; exact hv.symm
      cases hd : f.devMode with
      | true =>
        rw [if_pos rfl]; apply without_no; rintro ⟨w, hw⟩
        exact h ⟨w, v, hv2.1, hv2.2.1, hv2.2.2, fun _ => hw, fun c => by rw [hd] at c; cases c⟩
      | false => exact absurd ⟨v, v, hv2.1, hv2.2.1, hv2.2.2, (fun c => by rw [hd] at c; cases c), fun _ => rfl⟩ h
    unfold interpreterArgs
    dsimp only
    have ez : ∀ l x e, removeV l x = .error e → e = .exc "ValueError" [.str (cs "list.remove(x): x not in list")] := fun l x e h => by
      unfold removeV at h; split at h
      · cases h
      · injection h with h; exact h.symm
    have ez2 : ∀ e, (if f.bytesWarning > 1 then removeV f.warnoptions (cs "error::BytesWarning") else if f.bytesWarning ≠ 0 then removeV f.warnoptions (cs "default::BytesWarning") else .ok f.warnoptions) = .error e →
        e = .exc "ValueError" [.str (cs "list.remove(x): x not in list")] := fun e h => by
      split at h
      · exact ez _ _ _ h
      · split at h
        · exact ez _ _ _ h
        · cases h
    generalize (if f.bytesWarning > 1 then removeV f.warnoptions (cs "error::BytesWarning") else if f.bytesWarning ≠ 0 then removeV f.warnoptions (cs "default::BytesWarning") else .ok f.warnoptions) = z at key ez2 ⊢
    cases z with
    | error e => simp only [bind, Except.bind]; rw [ez2 e rfl]
    | ok v => simp only [bind, Except.bind]; rw [key v rfl]

end PyLean.CoreLibs.ValMod.Pool
