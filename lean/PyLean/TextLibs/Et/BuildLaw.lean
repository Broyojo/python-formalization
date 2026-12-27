import PyLean.TextLibs.Et.LawBase
import PyLean.TextLibs.Et.Parse

/-! `TreeBuilder` makes the tree whose events it gets, and refuses events that do not fit. -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lh (tryX_ok do_run)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- An element as an object: its children are the numbers of other elements. -/
structure Cell where
  tag : T
  attrs : Z
  text : Option T
  tail : Option T
  kids : List Nat
/-- The builder with all elements that it made: `next` is the number of the next one, `opened` is `_elem` from its end. -/
structure Bld where
  cell : Nat → Cell
  next : Nat
  data : List T
  opened : List Nat
  last : Option Nat
  root : Option Nat
  isTail : Bool
def upd (c : Nat → Cell) (i : Nat) (v : Cell) : Nat → Cell := fun j => if j = i then v else c j
theorem upd_same (c : Nat → Cell) (i : Nat) (v : Cell) : upd c i v i = v := by unfold upd; rw [ite_eq_left rfl]
theorem upd_other (c : Nat → Cell) {i j : Nat} (v : Cell) (h : j ≠ i) : upd c i v j = c j := by unfold upd; rw [ite_eq_right h]
def numZ : Option Nat → Z | some i => .int i | none => .none
def strZ : Option T → Z | some t => .str t | none => .none
def buildW0 : World (Q Bld) Z := { base _ with
  attr := fun m o => match m, o with
    | "_data", .self => give (.the "data")
    | "_elem", .self => give (.the "elem")
    | "_last", .self => fun s => (.ok (numZ s.1.last), s)
    | "_root", .self => fun s => (.ok (numZ s.1.root), s)
    | "_tail", .self => fun s => (.ok (.bo s.1.isTail), s)
    | "text", .int i => fun s => (.ok (strZ (s.1.cell i.toNat).text), s)
    | "tail", .int i => fun s => (.ok (strZ (s.1.cell i.toNat).tail), s)
    | "tag", .int i => fun s => (.ok (.str (s.1.cell i.toNat).tag), s)
    | m, _ => no m
  setattr := fun m o v => match m, o, v with
    | "_data", .self, .list [] => fun s => (.ok (), ({ s.1 with data := [] }, s.2))
    | "_last", .self, .int i => fun s => (.ok (), ({ s.1 with last := some i.toNat }, s.2))
    | "_root", .self, .int i => fun s => (.ok (), ({ s.1 with root := some i.toNat }, s.2))
    | "_tail", .self, .int i => fun s => (.ok (), ({ s.1 with isTail := decide (i ≠ 0) }, s.2))
    | "text", .int i, .str t => fun s => (.ok (), ({ s.1 with cell := upd s.1.cell i.toNat { s.1.cell i.toNat with text := some t } }, s.2))
    | "tail", .int i, .str t => fun s => (.ok (), ({ s.1 with cell := upd s.1.cell i.toNat { s.1.cell i.toNat with tail := some t } }, s.2))
    | m, _, _ => no m
  truth := fun o => match o with
    | .the "data" => fun s => (.ok (!s.1.data.isEmpty), s)
    | .the "elem" => fun s => (.ok (!s.1.opened.isEmpty), s)
    | o => give o.truth
  num := fun m a => match m, a with
    | "len(_)", [.the "elem"] => fun s => (.ok s.1.opened.length, s)
    | m, _ => no m
  call := fun m a => match m, a with
    | "[]", [] => give (.list [])
    | "_.join(_)", [.str [], .the "data"] => fun s => (.ok (.str s.1.data.flatten), s)
    | "_._factory(_, _)", [.self, .str t, a] => fun s => (.ok (.int s.1.next), ({ s.1 with cell := upd s.1.cell s.1.next ⟨t, a, none, none, []⟩, next := s.1.next + 1 }, s.2))
    | "_.append(_)", [.the "data", .str t] => fun s => (.ok .none, ({ s.1 with data := s.1.data ++ [t] }, s.2))
    | "_.append(_)", [.the "elem", .int i] => fun s => (.ok .none, ({ s.1 with opened := i.toNat :: s.1.opened }, s.2))
    | "_.append(_)", [.int p, .int i] => fun s => (.ok .none, ({ s.1 with cell := upd s.1.cell p.toNat { s.1.cell p.toNat with kids := (s.1.cell p.toNat).kids ++ [i.toNat] } }, s.2))
    | "_[-1]", [.the "elem"] => fun s => match s.1.opened with | i :: _ => (.ok (.int i), s) | [] => no "IndexError" s
    | "_.pop()", [.the "elem"] => fun s => match s.1.opened with | i :: r => (.ok (.int i), ({ s.1 with opened := r }, s.2)) | [] => no "IndexError" s
    | m, _ => no m }
/-- The world of `TreeBuilder`; `_flush` runs its own body. -/
def buildW : World (Q Bld) Z := { buildW0 with
  call := fun m a => match m, a with
    | "_._flush()", [o] => do buildFlush buildW0 o; return .none
    | m, a => buildW0.call m a }

/-! ### What each call does -/

/-- The next step gives `a` and leaves the state `s`. -/
local macro "run_ " a:term ", " s:term : tactic => `(tactic| (refine Eq.trans (bind_ok (a := $a) (s' := $s) ?_) ?_; · rfl))

/-- After `_flush` -/
def Bld.F (s : Bld) : Bld := if s.data = [] then s else match s.last with
  | none => { s with data := [] }
  | some i => { s with data := [], cell := upd s.cell i (if s.isTail = true then { s.cell i with tail := some s.data.flatten } else { s.cell i with text := some s.data.flatten }) }
/-- The assertions of `_flush` hold. -/
def Bld.G (s : Bld) : Prop := s.data = [] ∨ ∀ i, s.last = some i → (if s.isTail = true then (s.cell i).tail else (s.cell i).text) = none
theorem flush_run {s : Bld} (h : s.G) (q) : buildFlush buildW0 .self (s, q) = (.ok (), (s.F, q)) := by
  obtain ⟨cell, next, data, opened, last, root, tl⟩ := s
  unfold Bld.F
  cases data with
  | nil => rfl
  | cons a l =>
    rw [ite_eq_right (by simp)]
    cases last with
    | none => rfl
    | some i =>
      have h := h.resolve_left (by simp) i rfl
      cases tl
      · have h : (cell i).text = none := h
        have h1 : giveText buildW0 "text" .self (.str (a :: l).flatten) (⟨cell, next, a :: l, opened, some i, root, false⟩, q) = (.ok (), (⟨upd cell i { cell i with text := some (a :: l).flatten }, next, a :: l, opened, some i, root, false⟩, q)) := by
          unfold giveText
          run_ Z.int i, (⟨cell, next, a :: l, opened, some i, root, false⟩, q)
          run_ strZ (cell i).text, (⟨cell, next, a :: l, opened, some i, root, false⟩, q)
          rw [h]; rfl
        unfold buildFlush
        run_ Z.the "data", (⟨cell, next, a :: l, opened, some i, root, false⟩, q)
        run_ true, (⟨cell, next, a :: l, opened, some i, root, false⟩, q)
        rw [ite_eq_left rfl]
        run_ Z.int i, (⟨cell, next, a :: l, opened, some i, root, false⟩, q)
        rw [ite_eq_left (show buildW0.isNone (.int i) = false from rfl)]
        run_ Z.the "data", (⟨cell, next, a :: l, opened, some i, root, false⟩, q)
        run_ Z.str (a :: l).flatten, (⟨cell, next, a :: l, opened, some i, root, false⟩, q)
        run_ Z.bo false, (⟨cell, next, a :: l, opened, some i, root, false⟩, q)
        run_ false, (⟨cell, next, a :: l, opened, some i, root, false⟩, q)
        exact (bind_ok h1).trans rfl
      · have h : (cell i).tail = none := h
        have h1 : giveText buildW0 "tail" .self (.str (a :: l).flatten) (⟨cell, next, a :: l, opened, some i, root, true⟩, q) = (.ok (), (⟨upd cell i { cell i with tail := some (a :: l).flatten }, next, a :: l, opened, some i, root, true⟩, q)) := by
          unfold giveText
          run_ Z.int i, (⟨cell, next, a :: l, opened, some i, root, true⟩, q)
          run_ strZ (cell i).tail, (⟨cell, next, a :: l, opened, some i, root, true⟩, q)
          rw [h]; rfl
        unfold buildFlush
        run_ Z.the "data", (⟨cell, next, a :: l, opened, some i, root, true⟩, q)
        run_ true, (⟨cell, next, a :: l, opened, some i, root, true⟩, q)
        rw [ite_eq_left rfl]
        run_ Z.int i, (⟨cell, next, a :: l, opened, some i, root, true⟩, q)
        rw [ite_eq_left (show buildW0.isNone (.int i) = false from rfl)]
        run_ Z.the "data", (⟨cell, next, a :: l, opened, some i, root, true⟩, q)
        run_ Z.str (a :: l).flatten, (⟨cell, next, a :: l, opened, some i, root, true⟩, q)
        run_ Z.bo true, (⟨cell, next, a :: l, opened, some i, root, true⟩, q)
        run_ true, (⟨cell, next, a :: l, opened, some i, root, true⟩, q)
        exact (bind_ok h1).trans rfl
/-- The cells after a new element, which is a child of the open one -/
def withNew (s : Bld) (tag : T) (a : Z) : Nat → Cell :=
  let c := upd s.cell s.next ⟨tag, a, none, none, []⟩
  match s.opened with | [] => c | p :: _ => upd c p { c p with kids := (c p).kids ++ [s.next] }
def Bld.S (s : Bld) (tag : T) (a : Z) : Bld := { cell := withNew s tag a, next := s.next + 1, data := s.data, opened := s.next :: s.opened, last := some s.next, root := if s.opened = [] ∧ s.root = none then some s.next else s.root, isTail := false }
theorem F_data (s : Bld) : s.F.data = [] := by unfold Bld.F; split; · assumption
                                               · split <;> rfl
theorem F_opened (s : Bld) : s.F.opened = s.opened := by unfold Bld.F; split; · rfl
                                                         · split <;> rfl
theorem F_next (s : Bld) : s.F.next = s.next := by unfold Bld.F; split; · rfl
                                                   · split <;> rfl
theorem F_root (s : Bld) : s.F.root = s.root := by unfold Bld.F; split; · rfl
                                                   · split <;> rfl
theorem flushed {s : Bld} (h : s.G) (q) : do_ buildW "_._flush()" [.self] (s, q) = (.ok (), (s.F, q)) := do_run (x := .none) ((bind_ok (flush_run h q)).trans rfl)
theorem start_ev {s : Bld} (h : s.G) (tag : T) (a : Z) (q) : buildStart buildW (.self, .str tag, a) (s, q) = (.ok (.int s.next), (s.F.S tag a, q)) := by
  unfold buildStart
  refine (bind_ok (flushed h q)).trans ?_
  rw [← F_next s]
  generalize s.F = s
  obtain ⟨cell, next, data, opened, last, root, tl⟩ := s
  cases opened <;> cases root <;> rfl
def Bld.E (s : Bld) : Bld := { s with opened := s.opened.tail, last := s.opened.head?, isTail := true }
theorem end_ev {s : Bld} (h : s.G) {i : Nat} {r : List Nat} (ho : s.opened = i :: r) (tag : T) (q) :
    buildEnd buildW (.self, .str tag) (s, q) = if (s.F.cell i).tag = tag then (.ok (.int i), (s.F.E, q)) else (.error (.exc "AssertionError" [.str (cs "end tag mismatch (expected " ++ (s.F.cell i).tag ++ cs ", got " ++ tag ++ cs ")")]), ({ s.F with opened := r, last := some i }, q)) := by
  unfold buildEnd
  refine (bind_ok (flushed h q)).trans ?_
  rw [← F_opened s] at ho
  generalize s.F = s at ho ⊢
  obtain ⟨cell, next, data, opened, last, root, tl⟩ := s
  dsimp only at ho; subst ho
  run_ Z.the "elem", (⟨cell, next, data, i :: r, last, root, tl⟩, q)
  run_ Z.int i, (⟨cell, next, data, r, last, root, tl⟩, q)
  run_ (), (⟨cell, next, data, r, some i, root, tl⟩, q)
  run_ Z.int i, (⟨cell, next, data, r, some i, root, tl⟩, q)
  run_ Z.str (cell i).tag, (⟨cell, next, data, r, some i, root, tl⟩, q)
  run_ decide ((cell i).tag = tag), (⟨cell, next, data, r, some i, root, tl⟩, q)
  by_cases he : (cell i).tag = tag
  · rw [decide_eq_true he, ite_eq_right (by simp), ite_eq_left he]; rfl
  · rw [decide_eq_false he, ite_eq_left rfl, ite_eq_right he]; rfl

/-! ### The events of a tree -/

inductive Ev where | start (tag : T) (attrs : Z) | data (t : T) | stop (tag : T)
/-- What a parser calls for the events, in their order -/
def runEv : List Ev → M (Q Bld) Z Unit
  | [] => pure ()
  | .start t a :: r => do let _ ← buildStart buildW (.self, .str t, a); runEv r
  | .data t :: r => do buildData buildW (.self, .str t); runEv r
  | .stop t :: r => do let _ ← buildEnd buildW (.self, .str t); runEv r
/-- The events of a tree without the text after it. `cut` cuts each text into the pieces in which it is reported. -/
def N.events (cut : T → List T) : N → List Ev
  | .mk tag text _ attrs kids => .start tag (pairsZ attrs) :: (cut text).map .data ++ eventss cut kids ++ [.stop tag]
where eventss (cut : T → List T) : List N → List Ev
  | [] => []
  | .mk tag text tail attrs kids :: r => events cut (.mk tag text tail attrs kids) ++ (cut tail).map .data ++ eventss cut r
theorem runEv_append (a b : List Ev) : runEv (a ++ b) = (do runEv a; runEv b) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    funext s
    have hb {α : Type} (m : M (Q Bld) Z α) : (do let _ ← m; runEv (a ++ b)) s = (do (do let _ ← m; runEv a); runEv b) s := by
      rw [ih]; simp only [bind_run]
      rcases m s with ⟨x | x, s⟩
      · rfl
      · rfl
    cases x
    · exact hb _
    · exact hb _
    · exact hb _
theorem data_run (l : List T) : ∀ (s : Bld) (q), runEv (l.map .data) (s, q) = (.ok (), ({ s with data := s.data ++ l }, q)) := by
  induction l with
  | nil => intro s q; rw [List.append_nil]; rfl
  | cons t l ih =>
    intro s q
    have h := ih { s with data := s.data ++ [t] } q
    rw [show s.data ++ t :: l = s.data ++ [t] ++ l by simp]
    exact Eq.trans (bind_ok (a := ()) (s' := ({ s with data := s.data ++ [t] }, q)) rfl) h
/-- The element `i` is the tree `t`, without the text after it. Its parts are the elements from `i` up to `hi`, each used once. None and `''` are not told apart. -/
def Body (c : Nat → Cell) (i hi : Nat) : N → Prop
  | .mk tag text _ attrs kids => (c i).tag = tag ∧ (c i).attrs = pairsZ attrs ∧ (c i).text.getD [] = text ∧ Bodies c (c i).kids (i + 1) hi kids
where Bodies (c : Nat → Cell) : List Nat → Nat → Nat → List N → Prop
  | ids, lo, hi, [] => ids = [] ∧ lo = hi
  | ids, lo, hi, .mk tag text tail attrs kids :: r => ∃ ids' mid, ids = lo :: ids' ∧ lo < mid ∧ mid ≤ hi ∧ Body c lo mid (.mk tag text tail attrs kids) ∧ (c lo).tail.getD [] = tail ∧ Bodies c ids' mid hi r
mutual
theorem body_frame {c c' : Nat → Cell} : ∀ (t : N) {i hi : Nat}, (c' i).tag = (c i).tag ∧ (c' i).attrs = (c i).attrs ∧ (c' i).text = (c i).text ∧ (c' i).kids = (c i).kids → (∀ j, i < j → j < hi → c' j = c j) → Body c i hi t → Body c' i hi t
  | .mk _ _ _ _ kids, i, hi, h0, h, hb => by
    rw [Body] at hb ⊢; rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
    exact ⟨hb.1, hb.2.1, hb.2.2.1, bodies_frame kids (fun j h1 h2 => h j (by omega) h2) hb.2.2.2⟩
theorem bodies_frame {c c' : Nat → Cell} : ∀ (l : List N) {ids : List Nat} {lo hi : Nat}, (∀ j, lo ≤ j → j < hi → c' j = c j) → Body.Bodies c ids lo hi l → Body.Bodies c' ids lo hi l
  | [], _, _, _, _, hb => by rw [Body.Bodies] at hb ⊢; exact hb
  | .mk a b d e f :: r, ids, lo, hi, h, hb => by
    rw [Body.Bodies] at hb ⊢
    obtain ⟨ids', mid, h1, h2, h3, h4, h5, h6⟩ := hb
    have h0 := h lo (Nat.le_refl _) (by omega)
    exact ⟨ids', mid, h1, h2, h3, body_frame _ (by rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩) (fun j h1 h2 => h j (by omega) (by omega)) h4, by rw [h0]; exact h5, bodies_frame r (fun j h1 h2 => h j (by omega) h2) h6⟩
end
theorem bodies_le {c : Nat → Cell} : ∀ (l : List N) {ids lo hi}, Body.Bodies c ids lo hi l → lo ≤ hi
  | [], _, _, _, h => by rw [Body.Bodies] at h; omega
  | .mk _ _ _ _ _ :: r, _, _, _, h => by rw [Body.Bodies] at h; obtain ⟨_, _, _, h1, h2, _⟩ := h; omega
/-- The elements that are open or last have been made, and if one is open there is a root. -/
def Bld.Wf (s : Bld) : Prop := (∀ i ∈ s.opened, i < s.next) ∧ (∀ i, s.last = some i → i < s.next) ∧ (s.opened ≠ [] → s.root ≠ none)
/-- The cells below `m` stay, only the open element `p` has the new children `ids`. -/
def Grown (p : Option Nat) (m : Nat) (c c' : Nat → Cell) (ids : List Nat) : Prop := ∀ i, i < m → (p = some i → c' i = { c i with kids := (c i).kids ++ ids }) ∧ (p ≠ some i → c' i = c i)
/-- `_flush` when the last element is `i` -/
theorem F_last {s : Bld} {i : Nat} (hl : s.last = some i) : (∀ j, j ≠ i → s.F.cell j = s.cell j) ∧ s.F.cell i = if s.data = [] then s.cell i else if s.isTail = true then { s.cell i with tail := some s.data.flatten } else { s.cell i with text := some s.data.flatten } := by
  unfold Bld.F
  by_cases hd : s.data = []
  · rw [ite_eq_left hd, ite_eq_left hd]; exact ⟨fun _ _ => rfl, rfl⟩
  · rw [ite_eq_right hd, ite_eq_right hd, hl]; exact ⟨fun j hj => upd_other _ _ hj, upd_same _ _ _⟩
section
variable {cut : T → List T} (hcut : ∀ t, (cut t).flatten = t)
include hcut
theorem cut_nil {t : T} (h : cut t = []) : t = [] := by rw [← hcut t, h]; rfl
mutual
theorem tree_run : ∀ (t : N) (s : Bld) (q), s.G → s.Wf → ∃ s' : Bld, runEv (t.events cut) (s, q) = (.ok (), (s', q)) ∧ s'.opened = s.opened ∧ s'.data = [] ∧ s'.last = some s.next ∧ s'.isTail = true ∧
      (s'.root = if s.opened = [] ∧ s.root = none then some s.next else s.root) ∧ s.next < s'.next ∧ (s'.cell s.next).tail = none ∧ Body s'.cell s.next s'.next t ∧ Grown s.opened.head? s.next s.F.cell s'.cell [s.next]
  | .mk tag text tail attrs kids, s, q, hg, hw => by
    have h1 := start_ev hg tag (pairsZ attrs) q
    have hnew : (s.F.S tag (pairsZ attrs)).cell s.next = ⟨tag, pairsZ attrs, none, none, []⟩ ∧ Grown s.opened.head? s.next s.F.cell (s.F.S tag (pairsZ attrs)).cell [s.next] := by
      show withNew s.F tag (pairsZ attrs) s.next = _ ∧ Grown _ _ _ (withNew s.F tag (pairsZ attrs)) _
      unfold withNew; rw [F_opened, F_next]
      cases ho : s.opened with
      | nil => exact ⟨upd_same _ _ _, fun i hi => ⟨fun h => absurd h (by simp), fun _ => upd_other _ _ (by omega)⟩⟩
      | cons p r =>
        have hp : p < s.next := hw.1 p (by rw [ho]; exact List.mem_cons_self)
        refine ⟨(upd_other _ _ (by omega)).trans (upd_same _ _ _), fun i hi => ⟨fun h => ?_, fun h => ?_⟩⟩
        · have : p = i := Option.some.inj h
          subst this; dsimp only; rw [upd_same, upd_other _ _ (by omega)]
        · have : i ≠ p := fun e => h (by rw [e]; rfl)
          dsimp only; rw [upd_other _ _ this, upd_other _ _ (by omega)]
    generalize hs1 : s.F.S tag (pairsZ attrs) = s1 at h1 hnew
    have e1 : s1.opened = s.next :: s.opened := by rw [← hs1]; show s.F.next :: s.F.opened = _; rw [F_next, F_opened]
    have e2 : s1.data = [] := by rw [← hs1]; exact F_data s
    have e3 : s1.last = some s.next := by rw [← hs1]; show some s.F.next = _; rw [F_next]
    have e4 : s1.isTail = false := by rw [← hs1]; rfl
    have e5 : s1.next = s.next + 1 := by rw [← hs1]; show s.F.next + 1 = _; rw [F_next]
    have e6 : s1.root = if s.opened = [] ∧ s.root = none then some s.next else s.root := by rw [← hs1]; show (if s.F.opened = [] ∧ s.F.root = none then some s.F.next else s.F.root) = _; rw [F_next, F_opened, F_root]
    have h2 := data_run (cut text) s1 q
    rw [e2, List.nil_append] at h2
    generalize hs2 : ({ s1 with data := cut text } : Bld) = s2 at h2
    have a1 : s2.cell = s1.cell := by rw [← hs2]
    have a2 : s2.data = cut text := by rw [← hs2]
    have a3 : s2.last = some s.next := by rw [← hs2]; exact e3
    have a4 : s2.isTail = false := by rw [← hs2]; exact e4
    have a5 : s2.next = s.next + 1 := by rw [← hs2]; exact e5
    have a6 : s2.root = s1.root := by rw [← hs2]
    have a7 : s2.opened = s.next :: s.opened := by rw [← hs2]; exact e1
    have g2 : s2.G := .inr fun i hi => by
      have : s.next = i := by rw [a3] at hi; exact Option.some.inj hi
      subst this; rw [a4, a1, hnew.1]; rfl
    have w2 : s2.Wf := by
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun _ => ?_⟩
      · rw [a7] at hi; rw [a5]
        rcases List.mem_cons.1 hi with rfl | hi
        · omega
        · have := hw.1 i hi; omega
      · rw [a3] at hi; have := Option.some.inj hi; omega
      · rw [a6, e6]; split
        · simp
        · next h =>
          by_cases ho : s.opened = []
          · intro hr; exact h ⟨ho, hr⟩
          · exact hw.2.2 ho
    have hF := F_last a3
    rw [a2, a4, a1, hnew.1, hcut] at hF
    obtain ⟨s3, ids, r1, r2, r3, r4, r5, r6, r7⟩ := kids_run kids s2 q s.next s.opened g2 w2 a7
    have h3 := end_ev r4 r2 tag q
    have hm := (r7 s.next (by omega)).1 rfl
    have hm1 : (s3.F.cell s.next).tag = tag := by rw [hm, hF.2]; split <;> rfl
    have hm2 : (s3.F.cell s.next).attrs = pairsZ attrs := by rw [hm, hF.2]; split <;> rfl
    have hm3 : (s3.F.cell s.next).text.getD [] = text := by
      rw [hm, hF.2]; split
      · next h => exact (cut_nil hcut h).symm
      · rfl
    have hm4 : (s3.F.cell s.next).tail = none := by rw [hm, hF.2]; split <;> rfl
    have hm5 : (s3.F.cell s.next).kids = ids := by rw [hm, hF.2]; split <;> rfl
    rw [ite_eq_left hm1] at h3
    have hle := bodies_le _ r6
    have o3 : s3.F.opened = s.next :: s.opened := (F_opened s3).trans r2
    refine ⟨s3.F.E, ?_, ?_, F_data s3, ?_, rfl, ?_, ?_, hm4, ?_, ?_⟩
    · rw [N.events, runEv_append, runEv_append]
      refine Eq.trans (bind_ok (a := ()) (s' := (s3, q)) ((bind_ok ((bind_ok h1).trans h2)).trans r1)) ?_
      exact Eq.trans (bind_ok (m := buildEnd buildW (.self, .str tag)) h3) rfl
    · show s3.F.opened.tail = _; rw [o3]; rfl
    · show s3.F.opened.head? = _; rw [o3]; rfl
    · show s3.F.root = _; rw [F_root, r3, a6, e6]
    · show s.next < s3.F.next; rw [F_next]; omega
    · show Body s3.F.cell s.next s3.F.next _
      rw [Body, F_next, hm5, ← a5]; exact ⟨hm1, hm2, hm3, r6⟩
    · intro i hi
      have e : s3.F.cell i = s1.cell i := ((r7 i (by omega)).2 (by simp; omega)).trans (hF.1 i (by omega))
      show (_ → s3.F.cell i = _) ∧ (_ → s3.F.cell i = _)
      rw [e]; exact hnew.2 i hi
theorem kids_run : ∀ (l : List N) (s : Bld) (q) (p : Nat) (r : List Nat), s.G → s.Wf → s.opened = p :: r → ∃ (s' : Bld) (ids : List Nat), runEv (N.events.eventss cut l) (s, q) = (.ok (), (s', q)) ∧ s'.opened = p :: r ∧ s'.root = s.root ∧ s'.G ∧ s'.Wf ∧
      Body.Bodies s'.F.cell ids s.next s'.next l ∧ Grown (some p) s.next s.F.cell s'.F.cell ids
  | [], s, q, p, r, hg, hw, ho => ⟨s, [], rfl, ho, rfl, hg, hw, by rw [Body.Bodies]; exact ⟨rfl, rfl⟩, fun i _ => ⟨fun _ => by rw [List.append_nil], fun _ => rfl⟩⟩
  | .mk tag text tail attrs kids :: l, s, q, p, r, hg, hw, ho => by
    obtain ⟨s1, h1, o1, d1, l1, t1, w1, n1, c1, b1, g1⟩ := tree_run (.mk tag text tail attrs kids) s q hg hw
    have h2 := data_run (cut tail) s1 q
    rw [d1, List.nil_append] at h2
    generalize hs2 : ({ s1 with data := cut tail } : Bld) = s2 at h2
    have a1 : s2.cell = s1.cell := by rw [← hs2]
    have a2 : s2.data = cut tail := by rw [← hs2]
    have a3 : s2.last = some s.next := by rw [← hs2]; exact l1
    have a4 : s2.isTail = true := by rw [← hs2]; exact t1
    have a5 : s2.next = s1.next := by rw [← hs2]
    have a6 : s2.root = s.root := by rw [← hs2]; show s1.root = _; rw [w1, ho, ite_eq_right (by simp)]
    have a7 : s2.opened = p :: r := by rw [← hs2]; exact o1.trans ho
    have hp : p < s.next := hw.1 p (by rw [ho]; exact List.mem_cons_self)
    have g2 : s2.G := .inr fun i hi => by
      have : s.next = i := by rw [a3] at hi; exact Option.some.inj hi
      subst this; rw [a4, a1]; exact c1
    have w2 : s2.Wf := by
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun _ => ?_⟩
      · rw [a7, ← ho] at hi; have := hw.1 i hi; omega
      · rw [a3] at hi; have := Option.some.inj hi; omega
      · rw [a6]; exact hw.2.2 (by rw [ho]; simp)
    have hF := F_last a3
    rw [a2, a4, a1, hcut] at hF
    obtain ⟨s3, ids, r1, r2, r3, r4, r5, r6, r7⟩ := kids_run l s2 q p r g2 w2 a7
    have hle := bodies_le _ r6
    have hsame (j : Nat) (h : j < s1.next) (hj : j ≠ p) : s3.F.cell j = s2.F.cell j := (r7 j (by omega)).2 (by simpa using fun e => hj e.symm)
    have hm := (hsame s.next n1 (by omega)).trans hF.2
    refine ⟨s3, s.next :: ids, ?_, r2, r3.trans a6, r4, r5, ?_, ?_⟩
    · rw [N.events.eventss, runEv_append, runEv_append]
      exact (bind_ok ((bind_ok h1).trans h2)).trans r1
    · rw [Body.Bodies]
      refine ⟨ids, s1.next, rfl, n1, by omega, ?_, ?_, by rw [← a5]; exact r6⟩
      · refine body_frame _ ?_ (fun j h1 h2 => (hsame j h2 (by omega)).trans (hF.1 j (by omega))) b1
        rw [hm]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [hm]; split
        · next h => rw [c1]; exact (cut_nil hcut h).symm
        · rfl
    · intro i hi
      have h2 := hF.1 i (by omega)
      have g1 := g1 i hi
      rw [ho] at g1
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [(r7 i (by omega)).1 h, h2, g1.1 h]; simp
      · rw [(r7 i (by omega)).2 h, h2, g1.2 h]
end
end
/-- The builder that `__init__` leaves -/
def newBld : Bld := ⟨fun _ => ⟨[], .none, none, none, []⟩, 0, [], [], none, none, false⟩
/-- For any tree and any way to cut its texts into pieces: the builder takes the events of the tree without an exception, and `close` returns the first element, which is that tree: the tags, attributes, texts, the texts after its children and the children in their order, every child a new element that is used once. The root has no text after it. -/
def BuildLaw : Prop := ∀ (t : N) (cut : T → List T), (∀ x, (cut x).flatten = x) →
  ∃ s : Bld, runEv (t.events cut) (newBld, []) = (.ok (), (s, [])) ∧ buildClose buildW .self (s, []) = (.ok (.int 0), (s, [])) ∧ Body s.cell 0 s.next t ∧ (s.cell 0).tail = none
theorem buildLaw_proven : BuildLaw := by
  intro t cut hcut
  obtain ⟨s, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := tree_run hcut t newBld [] (.inl rfl) ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h (by simp [newBld]), fun h => absurd rfl h⟩
  refine ⟨s, h1, ?_, h9, h8⟩
  obtain ⟨cell, next, data, opened, last, root, tl⟩ := s
  dsimp only at h2 h6; subst h2; subst h6; rfl
/-- For any state: `close` raises AssertionError while an element is open, and when there was none at all; `end` with a tag that is not that of the open element raises AssertionError with both tags, and without an open element IndexError. -/
def RefuseLaw : Prop := ∀ (s : Bld) (q : List (List Z)) (tag : T),
  (s.opened ≠ [] → buildClose buildW .self (s, q) = (.error (.exc "AssertionError" [.str (cs "missing end tags")]), (s, q))) ∧
  (s.opened = [] → s.root = none → buildClose buildW .self (s, q) = (.error (.exc "AssertionError" [.str (cs "missing toplevel element")]), (s, q))) ∧
  (∀ i r, s.G → s.opened = i :: r → (s.cell i).tag ≠ tag → (buildEnd buildW (.self, .str tag) (s, q)).1 = .error (.exc "AssertionError" [.str (cs "end tag mismatch (expected " ++ (s.cell i).tag ++ cs ", got " ++ tag ++ cs ")")])) ∧
  (s.G → s.opened = [] → (buildEnd buildW (.self, .str tag) (s, q)).1 = .error (.exc "IndexError" []))
theorem F_tag (s : Bld) (i : Nat) : (s.F.cell i).tag = (s.cell i).tag := by
  cases hl : s.last with
  | none =>
    unfold Bld.F; split
    · rfl
    · simp only [hl]
  | some j =>
    have := F_last hl
    by_cases h : i = j
    · subst h; rw [this.2]; split
      · rfl
      · split <;> rfl
    · rw [this.1 i h]
theorem refuseLaw_proven : RefuseLaw := by
  intro s q tag
  refine ⟨fun h => ?_, fun h h' => ?_, fun i r hg ho ht => ?_, fun hg ho => ?_⟩
  · obtain ⟨cell, next, data, opened, last, root, tl⟩ := s
    cases opened with
    | nil => exact absurd rfl h
    | cons a l =>
      unfold buildClose
      run_ Z.the "elem", (⟨cell, next, data, a :: l, last, root, tl⟩, q)
      run_ ((a :: l).length : Int), (⟨cell, next, data, a :: l, last, root, tl⟩, q)
      rw [ite_eq_left (by simp; omega)]; rfl
  · obtain ⟨cell, next, data, opened, last, root, tl⟩ := s
    dsimp only at h h'; subst h; subst h'; rfl
  · rw [end_ev hg ho tag q, F_tag, ite_eq_right ht]
  · unfold buildEnd; dsimp only
    rw [bind_ok (flushed hg q)]
    rw [← F_opened s] at ho
    generalize s.F = s at ho
    obtain ⟨cell, next, data, opened, last, root, tl⟩ := s
    dsimp only at ho; subst ho; rfl
end PyLean.TextLibs.Et
