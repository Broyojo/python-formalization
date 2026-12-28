import PyLean.TextLibs.Mb.KeepRun

/-! `flush` of `mbox` and `MMDF` on files in memory: the new file is the row of the messages, and stands under the old name. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb.Law

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)

/-- `b` was written at the end of the file `j`, and nothing else has changed but places. -/
def Put (j : Nat) (b : B) (u v : Mem) : Prop := v.files = upd u.files j (u.files j ++ b) ∧ v.dir = u.dir ∧ v.next = u.next ∧ End v j
theorem Put.trans {j : Nat} {a b : B} {u v w : Mem} (h : Put j a u v) (g : Put j b v w) : Put j (a ++ b) u w := by
  obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨g1, g2, g3, g4⟩ := g
  exact ⟨by rw [g1, h1]; simp, g2.trans h2, g3.trans h3, g4⟩
theorem put_app (u : Mem) (j : Nat) (b : B) : Put j b u (app u j b) := ⟨rfl, rfl, rfl, end_app u b⟩

section
variable {E : Env} {X : BoxW Mem Nat Nat} {i j : Nat} {p q : T} {c : Fac} {n : Nat} {s : Sf (Nat × T)}
theorem copy_run (hij : i ≠ j) {d : B} : ∀ {n m a : Nat} {u : Mem}, u.files i = d → u.pos i = a → a + m ≤ d.length → End u j → m < n →
    ∃ v, copyMsg (memW E X) (i, p) (j, q) ((a + m : Nat) : Int) n u = (.ok (), v) ∧ Put j ((d.drop a).take m) u v
  | 0, _, _, _, _, _, _, _, hn => absurd hn (by omega)
  | n + 1, m, a, u, hd, ha, hm, hj, hn => by
    have r : (memW E X).read (i, p) (min 4096 (((a + m : Nat) : Int) - (a : Int))) u = (.ok ((d.drop a).take (min 4096 m)), { u with pos := upd u.pos i (a + min 4096 m) }) := by
      have e : min 4096 (((a + m : Nat) : Int) - (a : Int)) = ((min 4096 m : Nat) : Int) := by omega
      rw [e]; simp only [memW]
      have z : ¬(((min 4096 m : Nat) : Int) < 0) := by omega
      simp only [z, ite_false, hd, ha, Int.toNat_natCast, List.length_take, List.length_drop]; rw [show min (min 4096 m) (d.length - a) = min 4096 m by omega]
    unfold copyMsg
    rw [bind_of (tell_run u), ha, bind_of r, ite_run]
    by_cases hz : m = 0
    · subst hz
      rw [ite_eq_left (by simp)]
      exact ⟨_, rfl, by simp [upd_id], rfl, rfl, by unfold End; simp only; rw [upd_other _ _ (Ne.symm hij)]; exact hj⟩
    · have ne : ¬((d.drop a).take (min 4096 m) = []) := by intro h; have := congrArg List.length h; simp at this; omega
      rw [ite_eq_right ne]
      have hj' : End ({ u with pos := upd u.pos i (a + min 4096 m) } : Mem) j := by unfold End; simp only; rw [upd_other _ _ (Ne.symm hij)]; exact hj
      rw [bind_of (write_end hj' _)]
      obtain ⟨v, h1, h2⟩ := copy_run hij (d := d) (n := n) (m := m - min 4096 m) (a := a + min 4096 m) (u := app { u with pos := upd u.pos i (a + min 4096 m) } j ((d.drop a).take (min 4096 m)))
        (by simp only [app]; rw [upd_other _ _ hij]; exact hd) (by simp only [app]; rw [upd_other _ _ hij, upd_same]) (by omega) (end_app _ _) (by omega)
      refine ⟨v, by rw [← h1]; congr 2; omega, ?_⟩
      have := Put.trans (u := u) (v := app { u with pos := upd u.pos i (a + min 4096 m) } j ((d.drop a).take (min 4096 m))) ⟨rfl, rfl, rfl, end_app _ _⟩ h2
      rw [← List.drop_drop] at this
      rw [show m = min 4096 m + (m - min 4096 m) by omega, List.take_add]
      exact this
theorem lookK_snoc {β : Type} {l : List (Key × β)} {k k' : Key} {e : β} (h : lookK l k' = none) (hk : k ≠ k') : lookK (l ++ [(k, e)]) k' = none := by
  unfold lookK at h ⊢; rw [List.find?_append, Option.map_or]; simp [h, hk]
theorem copyAll_run (hij : i ≠ j) {t : Toc} {d : B} (hf : s.file = (i, p)) (ht : s.toc = some t) : ∀ {l : Dict} {new : Toc} {u : Mem}, u.files i = d → End u j → (l.map (·.1)).Pairwise (· < ·) →
    (∀ x ∈ l, (∃ e, lookK t (.n x.1) = some e ∧ Stand d x (.n x.1, e)) ∧ x.2.length < n ∧ lookK new (.n x.1) = none) →
    ∃ v, copyAll (memW E X) (hooks c (memW E X) n) n (j, q) (l.map fun x => .n x.1) new (s, u) = (.ok (new ++ (l.map fun x => Key.n x.1).zip (places (pre c E.ls) (post c E.ls) (u.files j).length (l.map (·.2)))), s, v) ∧
      Put j (glue (pre c E.ls) (post c E.ls) (l.map (·.2))) u v
  | [], new, u, hd, hj, _, _ => ⟨u, by simp [copyAll]; rfl, by simp [glue, upd_id], rfl, rfl, hj⟩ 
  | x :: l, new, u, hd, hj, hp, hx => by
    obtain ⟨⟨e, h1, _, a, h2, h3, h4⟩, hn, hw⟩ := hx x List.mem_cons_self
    dsimp only at h2; subst h2
    rw [List.map_cons, List.pairwise_cons] at hp
    have sk : (memW E X).seek s.file (a : Int) none u = (.ok (), { u with pos := upd u.pos i a }) := by rw [hf]; simp [memW]
    let u1 : Mem := { u with pos := upd u.pos i a }
    have e1 : End u1 j := by unfold End; simp only [u1]; rw [upd_other _ _ (Ne.symm hij)]; exact hj
    let u2 := app u1 j (pre c E.ls)
    have f2 : u2.files i = d := by simp only [u2, u1, app]; rw [upd_other _ _ hij]; exact hd
    obtain ⟨u3, h5, h6⟩ := copy_run (E := E) (X := X) (p := p) (q := q) hij (n := n) (m := x.2.length) (a := a) (u := u2) f2 (by simp only [u2, u1, app]; rw [upd_other _ _ hij, upd_same]) h3 (end_app _ _) hn
    rw [h4] at h6
    have p3 : Put j (pre c E.ls ++ x.2) u u3 := Put.trans (v := u2) ⟨rfl, rfl, rfl, end_app _ _⟩ h6
    have p4 := p3.trans (put_app u3 j (post c E.ls))
    have l3 : u3.files j = u.files j ++ (pre c E.ls ++ x.2) := by rw [p3.1, upd_same]
    have l4 : (app u3 j (post c E.ls)).files j = u.files j ++ (pre c E.ls ++ x.2 ++ post c E.ls) := by rw [p4.1, upd_same]
    have f4 : (app u3 j (post c E.ls)).files i = d := by rw [p4.1, upd_other _ _ hij, hd]
    obtain ⟨v, h7, h8⟩ := copyAll_run hij hf ht (l := l) (new := new ++ [(.n x.1, (((u.files j).length + (pre c E.ls).length : Nat) : Int), (((u.files j).length + (pre c E.ls).length + x.2.length : Nat) : Int))]) f4 (end_app _ _) hp.2 fun y m => by
      obtain ⟨g1, g2, g3⟩ := hx y (List.mem_cons_of_mem _ m)
      refine ⟨g1, g2, lookK_snoc g3 ?_⟩
      have := hp.1 y.1 (List.mem_map_of_mem m); simp; omega
    refine ⟨v, ?_, ?_⟩
    · rw [List.map_cons]; unfold copyAll
      rw [bind_of (toc_run ht), h1]; dsimp only
      rw [bind_of (ret_run _ _), bind_of (self_run _)]; dsimp only
      rw [bind_of (low_of sk), bind_of (preMsg_run e1), bind_of (low_of (tell_app u1 _)), bind_of (self_run _)]; dsimp only
      rw [hf, bind_of (low_of h5), bind_of (low_of (tell_end p3.2.2.2)), bind_of (postMsg_run p3.2.2.2), l3]
      have pk : putK new (.n x.1) ((((u1.files j ++ pre c E.ls).length : Nat) : Int), (((u.files j ++ (pre c E.ls ++ x.2)).length : Nat) : Int)) = new ++ [(.n x.1, (((u.files j).length + (pre c E.ls).length : Nat) : Int), (((u.files j).length + (pre c E.ls).length + x.2.length : Nat) : Int))] := by
        unfold putK; rw [hw]; simp [u1, Nat.add_assoc]
      rw [pk, h7, l4]
      simp only [List.map_cons, places, List.zip_cons_cons, List.append_assoc, List.singleton_append, List.length_append]
      simp only [Nat.add_assoc]
    · have := p4.trans h8
      simpa [glue] using this
theorem ints_map : ∀ (l : List Nat), ints (l.map fun k : Nat => Key.n k) = l.map fun k : Nat => (k : Int)
  | [] => rfl
  | k :: l => by simp [ints, ints_map l]
theorem ins_low {i : Int} : ∀ {l : List Int}, (∀ j ∈ l, i < j) → insKey i l = i :: l
  | [], _ => rfl
  | j :: l, h => by unfold insKey; rw [ite_eq_left (by have := h j List.mem_cons_self; omega)]
theorem sort_up {l : List Nat} (h : l.Pairwise (· < ·)) : sortKeys (l.map fun k : Nat => Key.n k) = .ok (l.map fun k : Nat => .n k) := by
  have g : ∀ {l : List Nat}, l.Pairwise (· < ·) → (l.map fun k : Nat => (k : Int)).foldr insKey [] = l.map fun k : Nat => (k : Int) := by
    intro l h; induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.pairwise_cons] at h
      rw [List.map_cons, List.foldr_cons, ih h.2, ins_low]; intro j m; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m; have := h.1 a ha; omega
  unfold sortKeys; split; rfl
  rw [ite_eq_right (by simp), ints_map, g h, List.map_map]; rfl

/-! ### The whole of `flush` -/

def tmpName (E : Env) (p : T) : T := p ++ [46] ++ Zf.dec E.clock ++ [46] ++ E.host ++ [46] ++ Zf.dec E.pid
theorem tmp_ne (E : Env) (p : T) : tmpName E p ≠ p := by intro h; have := congrArg List.length h; simp [tmpName] at this
/-- The mailbox `s` over the files `u` holds the messages `l`, and `nx` is the next key. With nothing pending, the file is the row of the messages. -/
structure Inv (c : Fac) (E : Env) (p : T) (i : Nat) (s : Sf (Nat × T)) (u : Mem) (l : Dict) (nx : Nat) : Prop where
  file : s.file = (i, p)
  path : s.path = p
  dir : u.dir p = some i
  lt : i < u.next
  tmp : u.dir (tmpName E p) = none
  toc : ∃ t, s.toc = some t ∧ Stands (u.files i) l t
  next : s.next = nx
  len : s.length = some ((u.files i).length : Int)
  free : s.locked = false
  up : (l.map (·.1)).Pairwise (· < ·)
  low : ∀ x ∈ l, x.1 < nx
  good : ∀ x ∈ l, Good c E.ls x.2
  clean : s.pending = false → u.files i = glue (pre c E.ls) (post c E.ls) (l.map (·.2))
  build : s.build = some c
theorem find_self {l : Dict} (h : (l.map (·.1)).Pairwise (· < ·)) {x : Nat × B} (m : x ∈ l) : (l.find? fun y => y.1 = x.1) = some x := by
  induction l with
  | nil => simp at m
  | cons y l ih =>
    rw [List.map_cons, List.pairwise_cons] at h
    rcases List.mem_cons.1 m with e | m
    · subst e; simp
    · have := h.1 x.1 (List.mem_map_of_mem m)
      rw [List.find?_cons_of_neg (by simp; omega)]; exact ih h.2 m
theorem glue_mem {a b : B} : ∀ {l : List B} {x : B}, x ∈ l → x.length ≤ (glue a b l).length
  | y :: l, x, h => by
    have g : glue a b (y :: l) = a ++ y ++ b ++ glue a b l := by simp [glue]
    rw [g]; rcases List.mem_cons.1 h with h | h
    · subst h; simp; omega
    · have := glue_mem (a := a) (b := b) h; simp; omega
theorem sync_run (f : Nat × T) (u : Mem) : syncFlush (memW E X).toLkW f u = (.ok (), u) := rfl
theorem sclose_run (f : Nat × T) (u : Mem) : syncClose (memW E X).toLkW f u = (.ok (), u) := rfl
theorem flush_run {l : Dict} {nx : Nat} {u : Mem} (h : Inv c E p i s u l nx) (hn : (glue (pre c E.ls) (post c E.ls) (l.map (·.2))).length < n) :
    ∃ i' s' u', sfFlush (memW E X) (hooks c (memW E X) n) n (s, u) = (.ok (), s', u') ∧ Inv c E p i' s' u' l nx ∧ s'.pending = false := by
  obtain ⟨t, ht, hs⟩ := h.toc
  by_cases hp : s.pending = false
  · by_cases hy : s.sync = true
    · refine ⟨i, { s with sync := false }, u, ?_, ⟨h.file, h.path, h.dir, h.lt, h.tmp, ⟨t, ht, hs⟩, h.next, h.len, h.free, h.up, h.low, h.good, h.clean, h.build⟩, hp⟩
      unfold sfFlush; rw [bind_of (self_run _), ite_run, ite_eq_left hp, bind_of (self_run _), ite_run, ite_eq_left hy, bind_of (self_run _), bind_of (low_of (sync_run _ _))]; rfl
    · refine ⟨i, s, u, ?_, h, hp⟩
      unfold sfFlush; rw [bind_of (self_run _), ite_run, ite_eq_left hp, bind_of (self_run _), ite_run, ite_eq_right hy]; rfl
  · have hij : i ≠ u.next := by have := h.lt; omega
    let u1 := app u i []
    let g : Nat × T := (u.next, tmpName E p)
    let u2 : Mem := { files := upd u1.files u.next [], pos := upd u1.pos u.next 0, dir := upd u.dir (tmpName E p) (some u.next), next := u.next + 1 }
    have op : createTemporary (memW E X).toLkW p u1 = (.ok g, u2) := by
      have : u1.dir (tmpName E p) = none := h.tmp
      show (memW E X).openF (tmpName E p) (cs "xb+") u1 = _
      simp only [memW, this]; rfl
    have f2 : u2.files i = u.files i := by simp only [u2, u1, app]; rw [upd_other _ _ hij, upd_same, List.append_nil]
    have j2 : u2.files u.next = [] := by simp [u2]
    have e2 : End u2 u.next := by simp [End, u2]
    have facts : ∀ x ∈ l, (∃ e, lookK t (.n x.1) = some e ∧ Stand (u.files i) x (.n x.1, e)) ∧ x.2.length < n ∧ lookK ([] : Toc) (.n x.1) = none := by
      intro x m
      have := stands_look (k := x.1) hs; rw [find_self h.up m] at this
      obtain ⟨e, h1, h2, _⟩ := this
      exact ⟨⟨e, h1, h2⟩, Nat.lt_of_le_of_lt (glue_mem (List.mem_map_of_mem m)) hn, rfl⟩
    obtain ⟨u3, h3, h4⟩ := copyAll_run (E := E) (X := X) (q := tmpName E p) (c := c) (n := n) hij h.file ht f2 e2 h.up facts
    rw [j2, List.length_nil, List.nil_append] at h3
    rw [Put, j2, List.nil_append] at h4
    let new : Toc := (l.map fun x => Key.n x.1).zip (places (pre c E.ls) (post c E.ls) 0 (l.map (·.2)))
    let G := glue (pre c E.ls) (post c E.ls) (l.map (·.2))
    have j3 : u3.files u.next = G := by rw [h4.1, upd_same]
    have fill : fillNew (memW E X) (hooks c (memW E X) n) n g (s, u2) = (.ok new, { s with length := some (G.length : Int) }, u3) := by
      unfold fillNew
      rw [bind_of (hpre_run _ _), bind_of (toc_run ht), stands_keys hs]
      have so := sort_up h.up; rw [List.map_map] at so
      have so' : sortKeys (l.map fun x => Key.n x.1) = .ok (l.map fun x => Key.n x.1) := so
      rw [so', bind_of (lift_run _ _), bind_of h3, bind_of (low_of (tell_end h4.2.2.2)), bind_of (set_run _ _), j3]; rfl
    let u4 : Mem := { u3 with dir := upd (upd u3.dir (tmpName E p) none) p (some u.next) }
    have sw : swapIn (memW E X) g p u3 = (.ok (), u4) := by
      have d3 : u3.dir (tmpName E p) = some u.next := by rw [h4.2.1]; simp [u2]
      have ren : (memW E X).rename (tmpName E p) p u3 = (.ok (), u4) := by simp only [memW, d3]; rfl
      unfold swapIn
      have a1 : (memW E X).stat p u3 = (.ok (384, 0, 0), u3) := rfl
      have a2 : (memW E X).chmod ((memW E X).nameOf g) 384 u3 = (.ok (), u3) := rfl
      have a3 : (memW E X).chown ((memW E X).nameOf g) 0 0 u3 = (.ok (), u3) := rfl
      rw [bind_of a1, bind_of a2, bind_of (catch_ok a3)]
      exact catch_ok ren
    let u5 : Mem := { u4 with pos := upd u4.pos u.next 0 }
    have op2 : (memW E X).openF p (cs "rb+") u4 = (.ok (u.next, p), u5) := by
      have : u4.dir p = some u.next := by simp [u4]
      simp only [memW, this]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨u.next, { s with file := (u.next, p), toc := some new, pending := false, sync := false, length := some (G.length : Int) }, u5, ?_, ?_, rfl⟩
    · have sk : (memW E X).seek s.file 0 (some 2) u = (.ok (), u1) := by rw [h.file]; exact seek_end u
      have tl : (memW E X).tell s.file u1 = (.ok ((u.files i).length : Int), u1) := by rw [h.file]; have := tell_app (E := E) (X := X) (p := p) (i := i) u []; rwa [List.append_nil] at this
      have cl : ∀ f v, (memW E X).close f v = (.ok (), v) := fun _ _ => rfl
      unfold sfFlush
      rw [bind_of (self_run _), ite_run, ite_eq_right hp, bind_of (self_run _), ite_run, ite_eq_right (by simp [ht])]
      dsimp only
      rw [bind_of (self_run _), bind_of (low_of sk), bind_of (self_run _), bind_of (low_of tl), bind_of (self_run _), ite_run, ite_eq_right (by simp [h.len])]
      rw [bind_of (self_run _)]; dsimp only
      rw [h.path, bind_of (low_of op), bind_of (catch_ok fill), bind_of (low_of (sclose_run _ _)), bind_of (self_run _), bind_of (low_of (cl _ _)), bind_of (self_run _)]; dsimp only
      rw [h.path, bind_of (low_of sw), bind_of (self_run _)]; dsimp only
      rw [bind_of (low_of op2), bind_of (set_run _ _), bind_of (self_run _), ite_run, ite_eq_right (by simp [h.free])]; rfl
    · have j5 : u5.files u.next = G := j3
      refine ⟨rfl, h.path, by simp [u5, u4], ?_, ?_, ⟨new, rfl, ?_⟩, h.next, by rw [j5], h.free, h.up, h.low, h.good, fun _ => j5, h.build⟩
      · show u.next < u3.next; rw [h4.2.2.1]; exact Nat.lt_succ_self _
      · show upd (upd u3.dir (tmpName E p) none) p (some u.next) (tmpName E p) = none
        rw [upd_other _ _ (tmp_ne E p), upd_same]
      · rw [j5]; exact places_stand _ _ l []
end
end PyLean.TextLibs.Mb.Law
