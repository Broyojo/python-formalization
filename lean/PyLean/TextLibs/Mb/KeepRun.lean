import PyLean.TextLibs.Mb.MemFile

/-! The methods of `mbox` and `MMDF` on files in memory: a mailbox holds a list of numbered texts, and each method does to it what it says. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb.Law

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)

/-- The messages of a mailbox under their keys, in the order of the table -/
abbrev Dict := List (Nat × B)
/-- The entry of the message `x` in the table says where in `d` its text is. -/
def Stand (d : B) (x : Nat × B) (t : Key × Ent) : Prop := t.1 = .n x.1 ∧ ∃ a : Nat, t.2 = ((a : Int), ((a + x.2.length : Nat) : Int)) ∧ a + x.2.length ≤ d.length ∧ (d.drop a).take x.2.length = x.2
def Stands (d : B) : Dict → Toc → Prop | [], [] => True | x :: l, t :: r => Stand d x t ∧ Stands d l r | _, _ => False
theorem stand_app {d y : B} {x : Nat × B} {t : Key × Ent} (h : Stand d x t) : Stand (d ++ y) x t := by
  obtain ⟨h1, a, h2, h3, h4⟩ := h
  refine ⟨h1, a, h2, by simp; omega, ?_⟩
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega), h4]
theorem stands_app {d y : B} : ∀ {l : Dict} {t : Toc}, Stands d l t → Stands (d ++ y) l t
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨stand_app h.1, stands_app h.2⟩
theorem stands_snoc {d : B} {x : Nat × B} {e : Key × Ent} (h : Stand d x e) : ∀ {l : Dict} {t : Toc}, Stands d l t → Stands d (l ++ [x]) (t ++ [e])
  | [], [], _ => ⟨h, trivial⟩
  | _ :: _, _ :: _, g => ⟨g.1, stands_snoc h g.2⟩
theorem stands_keys {d : B} : ∀ {l : Dict} {t : Toc}, Stands d l t → t.map (·.1) = l.map fun x => .n x.1
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [List.map_cons, List.map_cons, stands_keys h.2, h.1.1]
theorem stands_map {d : B} {k : Nat} {c : B} {e : Ent} (h : Stand d (k, c) (.n k, e)) : ∀ {l : Dict} {t : Toc}, Stands d l t →
    Stands d (l.map fun x => if x.1 = k then (k, c) else x) (t.map fun p => if p.1 = .n k then (.n k, e) else p)
  | [], [], _ => trivial
  | x :: _, y :: _, g => by
    refine ⟨?_, stands_map h g.2⟩
    have := g.1.1; by_cases c : x.1 = k
    · simp only [this, c, ite_true]; exact h
    · have c' : ¬((Key.n (x.1 : Int)) = .n k) := by simp; omega
      simp only [this, c, c', ite_false]; exact g.1
theorem stands_del {d : B} {k : Nat} : ∀ {l : Dict} {t : Toc}, Stands d l t → Stands d (l.filter fun x => x.1 ≠ k) (t.filter fun p => p.1 ≠ .n k)
  | [], [], _ => trivial
  | x :: l, y :: t, g => by
    have := g.1.1; by_cases c : x.1 = k
    · have c' : y.1 = .n k := by rw [this, c]
      rw [List.filter_cons_of_neg (by simp [c]), List.filter_cons_of_neg (by simp [c'])]; exact stands_del g.2
    · have c' : ¬(y.1 = .n k) := by rw [this]; simp; omega
      rw [List.filter_cons_of_pos (by simp [c]), List.filter_cons_of_pos (by simp [c'])]; exact ⟨g.1, stands_del g.2⟩
theorem stands_look {d : B} {k : Nat} : ∀ {l : Dict} {t : Toc}, Stands d l t → match l.find? fun x => x.1 = k with
    | none => lookK t (.n k) = none
    | some x => ∃ e, lookK t (.n k) = some e ∧ Stand d x (.n k, e) ∧ x.1 = k
  | [], [], _ => rfl
  | x :: l, y :: t, g => by
    have h := g.1.1; unfold lookK; by_cases c : x.1 = k
    · have c' : y.1 = .n k := by rw [h, c]
      rw [List.find?_cons_of_pos (by simp [c])]; dsimp only
      refine ⟨y.2, by rw [List.find?_cons_of_pos (by simp [c'])]; rfl, ?_, c⟩
      rw [← c']; exact g.1
    · have c' : ¬(y.1 = .n k) := by rw [h]; simp; omega
      rw [List.find?_cons_of_neg (by simp [c]), List.find?_cons_of_neg (by simp [c'])]; exact stands_look g.2
/-- A row of texts, each between `a` and `b`, behind `x`: `places` tells where they are. -/
theorem places_stand (a b : B) : ∀ (l : Dict) (x : B), Stands (x ++ glue a b (l.map (·.2))) l ((l.map fun y => Key.n y.1).zip (places a b x.length (l.map (·.2))))
  | [], x => trivial
  | y :: l, x => by
    have g : x ++ glue a b ((y :: l).map (·.2)) = (x ++ a ++ y.2 ++ b) ++ glue a b (l.map (·.2)) := by simp [glue]
    refine ⟨⟨rfl, x.length + a.length, rfl, by rw [g]; simp; omega, ?_⟩, ?_⟩
    · rw [g, show x ++ a ++ y.2 ++ b ++ glue a b (l.map (·.2)) = (x ++ a) ++ (y.2 ++ (b ++ glue a b (l.map (·.2)))) by simp, ← List.length_append, List.drop_left, List.take_left]
    · have := places_stand a b l (x ++ a ++ y.2 ++ b)
      rw [g]; simpa [Nat.add_assoc, List.zip] using this
/-- The texts under the numbers from `k` on -/
def number (k : Nat) (l : List B) : Dict := (l.zipIdx k).map fun p => (p.2, p.1)
theorem number_snd : ∀ (l : List B) (k : Nat), (number k l).map (·.2) = l
  | [], _ => rfl
  | c :: l, k => by have := number_snd l (k + 1); simp only [number, List.zipIdx_cons, List.map_cons] at this ⊢; rw [this]
theorem number_mem : ∀ {l : List B} {k : Nat} {x : Nat × B}, x ∈ number k l → k ≤ x.1 ∧ x.1 < k + l.length ∧ x.2 ∈ l
  | [], _, _, h => by simp [number] at h
  | c :: l, k, x, h => by
    simp only [number, List.zipIdx_cons, List.map_cons, List.mem_cons] at h
    rcases h with h | h
    · subst h; simp
    · have := number_mem (l := l) (k := k + 1) h; simp only [List.length_cons, List.mem_cons]; exact ⟨by omega, by omega, .inr this.2.2⟩
theorem number_up : ∀ (l : List B) (k : Nat), ((number k l).map (·.1)).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | c :: l, k => by
    have h := number_up l (k + 1)
    simp only [number, List.zipIdx_cons, List.map_cons, List.pairwise_cons]
    refine ⟨fun a m => ?_, h⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m; have := (number_mem (l := l) (k := k + 1) hx).1; omega
theorem enum_zip {β : Type} : ∀ (l : List B) (t : List β) (k : Nat), l.length = t.length → (t.zipIdx k).map (fun p => (Key.n (p.2 : Int), p.1)) = ((number k l).map fun y => Key.n y.1).zip t
  | [], [], _, _ => rfl
  | c :: l, e :: t, k, h => by
    have := enum_zip l t (k + 1) (by simpa using h)
    simp only [number, List.zipIdx_cons, List.map_cons, List.zip_cons_cons] at this ⊢; rw [this]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem catch_ok {U α : Type} {c : PyExc → Bool} {m : M U α} {g : PyExc → M U α} {s s' : U} {a : α} (h : m s = (.ok a, s')) : catch_ c m g s = (.ok a, s') := by unfold catch_ tryX; rw [h]
/-- The KeyError for a number that is no key -/
def missing (k : Nat) : PyExc := match keyError (.n k) with | .ok e => e | .error e => e

section
variable {E : Env} {X : BoxW Mem Nat Nat} {i : Nat} {p : T} {c : Fac} {n : Nat} {s : Sf (Nat × T)} {u : Mem}
theorem miss_run {α : Type} (k : Nat) (s : Sf (Nat × T) × Mem) : (do raise (← lift (keyError (.n k))) : SM Mem (Nat × T) α) s = (.error (missing k), s) := rfl
theorem look_none {gen : SM Mem (Nat × T) Unit} {t : Toc} (h : s.toc = some t) : lookup (memW E X) gen .none_ (s, u) = (.ok none, s, u) := by
  unfold lookup; rw [bind_of (self_run _), ite_run, ite_eq_right (by simp [h])]; dsimp only; rw [ite_run, ite_eq_left rfl]; rfl
theorem toc_run {e : PyExc} {t : Toc} (h : s.toc = some t) : tocOr (U := Mem) e (s, u) = (.ok t, s, u) := by unfold tocOr; rw [bind_of (self_run _)]; dsimp only; rw [h]; rfl
theorem look_key {gen : SM Mem (Nat × T) Unit} {t : Toc} (h : s.toc = some t) (k : Nat) : lookup (memW E X) gen (.n k) (s, u) = (match lookK t (.n k) with | some e => .ok (some e) | none => .error (missing k), s, u) := by
  unfold lookup; rw [bind_of (self_run _), ite_run, ite_eq_right (by simp [h])]; dsimp only; rw [ite_run, ite_eq_right (by simp), bind_of (toc_run h)]
  cases lookK t (.n k) with | none => exact miss_run k _ | some e => rfl

/-! ### `_append_message` -/

theorem preMsg_run (h : End u i) : (hooks c (memW E X) n).preMsg (i, p) (s, u) = (.ok (), s, app u i (pre c E.ls)) := by
  cases c with
  | mbox => show ((.ok (), s, u) : Py Unit × _) = _; rw [show pre .mbox E.ls = [] from rfl, app_nil h]
  | mmdf => exact low_of (write_end h _)
theorem postMsg_run (h : End u i) : (hooks c (memW E X) n).postMsg (i, p) (s, u) = (.ok (), s, app u i (post c E.ls)) := by
  cases c <;> exact low_of (write_end h _)
theorem hpre_run (f : Nat × T) (x : Sf (Nat × T) × Mem) : (hooks c (memW E X) n).pre f x = (.ok (), x) := by cases c <;> rfl
theorem hinstall : (hooks c (memW E X) n).install = mbInstall (memW E X) (decide (c = .mbox)) true n := by cases c <;> rfl
theorem append_run (hf : s.file = (i, p)) {t : Toc} (ht : s.toc = some t) (now : Zf.encUtf8 E.now = .ok E.now) {m : In} {x : B} (hx : text c E m = some x) :
    appendMsg (memW E X) (hooks c (memW E X) n) m (s, u) = (.ok (((u.files i).length + (pre c E.ls).length : Nat), ((u.files i).length + (pre c E.ls).length + x.length : Nat)),
      { s with length := some ((u.files i ++ (pre c E.ls ++ x ++ post c E.ls)).length : Int) }, app u i (pre c E.ls ++ x ++ post c E.ls)) := by
  have sk : (memW E X).seek s.file 0 (some 2) u = (.ok (), app u i []) := by rw [hf]; exact seek_end u
  have tl : ∀ b, (memW E X).tell s.file (app u i b) = (.ok ((u.files i ++ b).length : Int), app u i b) := by intro b; rw [hf]; exact tell_app u b
  have pm : ∀ v, End v i → (hooks c (memW E X) n).preMsg s.file (s, v) = (.ok (), s, app v i (pre c E.ls)) := by intro v h; rw [hf]; exact preMsg_run h
  have qm : ∀ v, End v i → (hooks c (memW E X) n).postMsg s.file (s, v) = (.ok (), s, app v i (post c E.ls)) := by intro v h; rw [hf]; exact postMsg_run h
  unfold appendMsg
  rw [bind_of (self_run _)]; dsimp only
  rw [bind_of (low_of sk), bind_of (self_run _)]; dsimp only
  rw [bind_of (low_of (tl [])), bind_of (toc_run ht), bind_of (self_run _)]; dsimp only
  have body : (do
      (hooks c (memW E X) n).preMsg (← self_).file
      let r ← (hooks c (memW E X) n).install m
      (hooks c (memW E X) n).postMsg (← self_).file
      return r : SM Mem (Nat × T) Ent) (s, app u i []) = (.ok (((u.files i).length + (pre c E.ls).length : Nat), ((u.files i).length + (pre c E.ls).length + x.length : Nat)), s, app u i (pre c E.ls ++ x ++ post c E.ls)) := by
    rw [bind_of (self_run _)]; dsimp only
    rw [bind_of (pm _ (end_app u [])), app_app, List.nil_append, hinstall, bind_of (install_run hf (end_app u _) now hx n), bind_of (self_run _)]; dsimp only
    rw [app_app, bind_of (qm _ (end_app u _)), app_app, ret_run, app_file]; simp [Nat.add_assoc]
  have rest : ∀ g : PyExc → SM Mem (Nat × T) Ent, (do
      let r ← catch_ (fun _ => true) (do
        (hooks c (memW E X) n).preMsg (← self_).file
        let r ← (hooks c (memW E X) n).install m
        (hooks c (memW E X) n).postMsg (← self_).file
        return r) g
      low ((memW E X).flush (← self_).file)
      let p ← low ((memW E X).tell (← self_).file)
      set_ fun s => { s with length := some p }
      return r : SM Mem (Nat × T) Ent) (s, app u i []) = (.ok (((u.files i).length + (pre c E.ls).length : Nat), ((u.files i).length + (pre c E.ls).length + x.length : Nat)),
      { s with length := some ((u.files i ++ (pre c E.ls ++ x ++ post c E.ls)).length : Int) }, app u i (pre c E.ls ++ x ++ post c E.ls)) := by
    intro g
    rw [bind_of (catch_ok body), bind_of (self_run _), bind_of (low_of (fl_run _ _)), bind_of (self_run _)]; dsimp only
    rw [bind_of (low_of (tl _)), bind_of (set_run _ _)]; rfl
  rw [ite_run]; split
  · rw [bind_of (self_run _), bind_of (hpre_run _ _)]; exact rest _
  · exact rest _
end
end PyLean.TextLibs.Mb.Law
