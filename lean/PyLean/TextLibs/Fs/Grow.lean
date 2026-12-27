import PyLean.TextLibs.Fs.Rm

/-! What is at a path, and what the calls that make something change of it -/

namespace PyLean.TextLibs.Fs

/-- What can be seen at a path: the contents of a file, the text of a link, or a directory -/
inductive Seen | file (d : List Nat) | link (t : Txt) | dir deriving DecidableEq, Repr
def FS.seen (s : FS) (n : Node) : Seen := match n.kind with | .file => .file (s.data n.ino) | .link t => .link t | .dir => .dir
def FS.view (s : FS) (q : Path) : Option Seen := (s.get q).map s.seen
theorem view_some {s : FS} {q : Path} {n : Node} (h : s.get q = some n) : s.view q = some (s.seen n) := by unfold FS.view; rw [h]; rfl
theorem view_none {s : FS} {q : Path} : s.view q = none ↔ s.get q = none := by unfold FS.view; cases s.get q <;> simp
/-- `u` has all that `s` has, and perhaps more. -/
structure Ext (s u : FS) : Prop where
  get : ∀ q n, s.get q = some n → u.get q = some n
  data : ∀ i, i < s.next → u.data i = s.data i
  next : s.next ≤ u.next
  fd : u.fd = s.fd
  cwd : u.cwd = s.cwd
  mount : u.mount = s.mount
  wf : Wf u
theorem Ext.refl {s : FS} (h : Wf s) : Ext s s := ⟨fun _ _ h => h, fun _ _ => rfl, Nat.le_refl _, rfl, rfl, rfl, h⟩
theorem Ext.trans {s t u : FS} (a : Ext s t) (b : Ext t u) : Ext s u :=
  ⟨fun q n h => b.get _ _ (a.get _ _ h), fun i h => (b.data i (Nat.lt_of_lt_of_le h a.next)).trans (a.data i h), Nat.le_trans a.next b.next, b.fd.trans a.fd, b.cwd.trans a.cwd, b.mount.trans a.mount, b.wf⟩
theorem Ext.view {s u : FS} (h : Ext s u) (hw : Wf s) {q : Path} {n : Node} (e : s.get q = some n) : u.view q = s.view q := by
  rw [view_some e, view_some (h.get _ _ e)]; unfold FS.seen; rw [h.data _ (hw.fresh _ _ e)]
theorem Ext.dir {s u : FS} (h : Ext s u) {q : Path} (e : s.isDir q = true) : u.isDir q = true := by obtain ⟨i, e⟩ := isDir_iff.1 e; exact isDir_iff.2 ⟨i, h.get _ _ e⟩
theorem Ext.locate {s u : FS} (h : Ext s u) {at_ : Option Nat} {t : Txt} {f : Bool} {D : Path} (hD : (∃ n, s.get D = some n) ∨ f = false ∨ ∀ i t, u.get D ≠ some ⟨i, .link t⟩) (e : s.locate at_ t f = .ok D) : u.locate at_ t f = .ok D :=
  locate_mono h.get h.fd h.cwd (.inl rfl) (hD.imp (fun ⟨n, e⟩ => ⟨n, e, .inl rfl⟩) id) e
/-- Only `p` is new, with `v`. -/
structure Put (s u : FS) (p : Path) (v : Seen) : Prop extends Ext s u where
  new : ∀ q, u.view q = if q = p then some v else s.view q
theorem add_wf {s : FS} (hw : Wf s) {D : Path} {c : Name} {k : Kind} (hD : s.isDir D = true) (hc : Plain c) (hn : s.get (D ++ [c]) = none) (hl : ∀ t, k = .link t → ¬(t.abs = false ∧ t.comps = [])) : Wf (s.add (D ++ [c]) k) := by
  have G (q : Path) (n : Node) (e : (s.add (D ++ [c]) k).get q = some n) : s.get q = some n ∨ (q = D ++ [c] ∧ n = ⟨s.next, k⟩) := by
    rw [get_add] at e; split at e
    · rename_i h; exact .inl (h.trans e)
    · split at e
      · cases e; exact .inr ⟨by assumption, rfl⟩
      · cases e
  have U (q : Path) (h : s.isDir q = true) : (s.add (D ++ [c]) k).isDir q = true := by obtain ⟨i, e⟩ := isDir_iff.1 h; exact isDir_iff.2 ⟨i, by rw [get_add, e]⟩
  refine ⟨U _ hw.root, ?_, fun p x n e => ?_, fun p q n m a b e => ?_, fun p n e => ?_, fun p x n e => ?_, fun p i t e => ?_⟩
  · unfold FS.add; dsimp only
    rw [List.map_append, List.nodup_append]
    refine ⟨hw.keys, by simp, fun a ha b hb e => ?_⟩
    rw [List.map_singleton, List.mem_singleton] at hb
    obtain ⟨⟨a', n⟩, ha', rfl⟩ := List.mem_map.1 ha
    have := (mem_get hw.keys).1 ha'
    rw [show a' = D ++ [c] from e.trans hb, hn] at this; cases this
  · rcases G _ _ e with e | ⟨e, _⟩
    · exact U _ (hw.up _ _ _ e)
    · replace e := List.append_inj' e rfl; exact U _ (e.1 ▸ hD)
  · rcases G _ _ a with a | ⟨rfl, rfl⟩ <;> rcases G _ _ b with b | ⟨rfl, rfl⟩
    · exact hw.inos _ _ _ _ a b e
    · have := hw.fresh _ _ a; rw [e] at this; exact (Nat.lt_irrefl _ this).elim
    · have := hw.fresh _ _ b; rw [← e] at this; exact (Nat.lt_irrefl _ this).elim
    · rfl
  · rcases G _ _ e with e | ⟨_, rfl⟩
    · exact Nat.lt_succ_of_lt (hw.fresh _ _ e)
    · exact Nat.lt_succ_self _
  · rcases G _ _ e with e | ⟨e, _⟩
    · exact hw.names _ _ _ e
    · replace e := List.append_inj' e rfl; have := e.2; simp only [List.cons.injEq, and_true] at this; exact this ▸ hc
  · rcases G _ _ e with e | ⟨_, e⟩
    · exact hw.links _ _ _ e
    · injection e with _ e; exact hl t e.symm
theorem add_put {s : FS} (hw : Wf s) {D : Path} {c : Name} {k : Kind} (hD : s.isDir D = true) (hc : Plain c) (hn : s.get (D ++ [c]) = none) (hl : ∀ t, k = .link t → ¬(t.abs = false ∧ t.comps = [])) (hk : k ≠ .file) :
    Put s (s.add (D ++ [c]) k) (D ++ [c]) (match k with | .link t => .link t | _ => .dir) := by
  refine { get := fun q n e => by rw [get_add, e], data := fun _ _ => rfl, next := Nat.le_succ _, fd := rfl, cwd := rfl, mount := rfl, wf := add_wf hw hD hc hn hl, new := fun q => ?_ }
  unfold FS.view; rw [get_add]
  by_cases e : q = D ++ [c]
  · rw [e, hn]; simp only [ite_true, Option.map_some]; cases k
    · exact (hk rfl).elim
    · rfl
    · rfl
  · rcases s.get q with _ | n
    · simp [e]
    · simp only [e, ite_false]; rfl
theorem file_put {s : FS} (hw : Wf s) {D : Path} {c : Name} (d : List Nat) (hD : s.isDir D = true) (hc : Plain c) (hn : s.get (D ++ [c]) = none) : Put s ((s.add (D ++ [c]) .file).setData s.next d) (D ++ [c]) (.file d) := by
  have w := add_wf (k := .file) hw hD hc hn fun _ h => nomatch h
  refine { get := fun q n e => by show (s.add _ _).get q = _; rw [get_add, e], data := fun i h => by simp [FS.setData, FS.add, Nat.ne_of_lt h], next := Nat.le_succ _, fd := rfl, cwd := rfl, mount := rfl, wf := ⟨w.1, w.2, w.3, w.4, w.5, w.6, w.7⟩, new := fun q => ?_ }
  unfold FS.view; rw [show ((s.add (D ++ [c]) .file).setData s.next d).get q = (s.add (D ++ [c]) .file).get q from rfl, get_add]
  by_cases e : q = D ++ [c]
  · rw [e, hn]; simp [FS.seen, FS.setData]
  · rcases x : s.get q with _ | n
    · simp [e]
    · have := hw.fresh _ _ x
      simp only [e, ite_false, Option.map_some, FS.seen, FS.setData, FS.add]; rw [ite_eq_right (Nat.ne_of_lt this)]

/-! ### The calls -/

theorem join_plain (t : Txt) {n : Name} (h : Plain n) : t.join n = { t with comps := t.comps ++ [n], slash := false } := by unfold Txt.join; rw [ite_eq_right h.1]
theorem join_special (t : Txt) {n : Name} (h : Plain n) : (t.join n).special = false := by rw [join_plain t h]; simp [Txt.special, Txt.last, h.2.1, h.2.2]
/-- A name in a directory that a path leads to -/
theorem locate_join {s : FS} {at_ : Option Nat} {t : Txt} {D : Path} {c : Name} {f : Bool} (h : s.locate at_ t true = .ok D) (hD : s.isDir D = true) (hc : Plain c) (hl : f = false ∨ ∀ i t, s.get (D ++ [c]) ≠ some ⟨i, .link t⟩) : s.locate at_ (t.join c) f = .ok (D ++ [c]) := by
  rw [join_plain t hc]; unfold FS.locate at h ⊢
  split at h
  · cases h
  · rw [ite_eq_right (by simp)]
    rw [show s.start at_ { t with comps := t.comps ++ [c], slash := false } = s.start at_ t from rfl]
    rcases x : s.start at_ t with e | p <;> rw [x] at h
    · cases h
    · exact walk_join s f hD hc hl _ _ _ h
theorem look_of {s : FS} {at_ : Option Nat} {t : Txt} {p : Path} {n : Node} {f : Bool} (h : s.locate at_ t (f || t.slash) = .ok p) (hn : s.get p = some n) (hs : t.slash = false ∨ n.kind = .dir) : s.look at_ t f = .ok (p, n) := by
  unfold FS.look; rw [h]; show (match s.get p with | none => _ | some n => _) = _
  rw [hn]; dsimp only; rw [ite_eq_right]; rintro ⟨a, b⟩; rcases hs with h | h
  · rw [h] at a; cases a
  · exact b h
/-- What leads to a place whose name is the last of the text leads, without it, to the directory of the place. -/
theorem walk_split (s : FS) {c : Name} {q : Path} (hc : Plain c) : ∀ (k : Nat) (r : List Name) (p : Path), walk s false k p (r ++ [c]) = .ok q → ∃ D, walk s true k p r = .ok D ∧ s.isDir D = true ∧ q = D ++ [c] := by
  intro k
  have inner (deep deep' : Path → List Name → R Path) (H : ∀ r p, deep p (r ++ [c]) = .ok q → ∃ D, deep' p r = .ok D ∧ s.isDir D = true ∧ q = D ++ [c]) :
      ∀ (r : List Name) (p : Path), walkIn s false deep p (r ++ [c]) = .ok q → ∃ D, walkIn s true deep' p r = .ok D ∧ s.isDir D = true ∧ q = D ++ [c] := by
    intro r
    induction r with
    | nil =>
      intro p h
      by_cases h0 : s.isDir p = true
      · refine ⟨p, walkIn_nil p, h0, ?_⟩
        rw [List.nil_append, walkIn_plain h0 hc] at h
        split at h
        · cases h; rfl
        · cases h; rfl
        · rw [walkIn_nil] at h; cases h; rfl
      · rw [List.nil_append] at h; unfold walkIn at h; rw [ite_eq_left (by simpa using h0)] at h; cases h
    | cons x r ih =>
      intro p h
      rw [List.cons_append] at h
      unfold walkIn at h ⊢
      by_cases h0 : s.isDir p = false
      · rw [ite_eq_left h0] at h; cases h
      rw [ite_eq_right h0] at h ⊢
      by_cases h1 : x = dot
      · rw [ite_eq_left h1] at h ⊢; exact ih p h
      rw [ite_eq_right h1] at h ⊢
      by_cases h2 : x = dotdot
      · rw [ite_eq_left h2] at h ⊢; exact ih _ h
      rw [ite_eq_right h2] at h ⊢
      rcases e : s.get (p ++ [x]) with _ | ⟨i, _ | t | _⟩ <;> rw [e] at h <;> dsimp only at h ⊢
      · rw [ite_eq_right (by simp)] at h; cases h
      · exact ih _ h
      · rw [ite_eq_right (by simp)] at h ⊢
        rw [← List.append_assoc] at h; exact H _ _ h
      · exact ih _ h
  induction k with
  | zero => exact inner _ _ fun _ _ h => nomatch h
  | succ k ih => exact inner _ _ ih
/-- A text without its last name -/
def Txt.head (t : Txt) : Txt := { t with comps := t.comps.dropLast, slash := false }
theorem special_last {t : Txt} (h : t.special = false) : ∃ c r, t.comps = r ++ [c] ∧ t.last = some c ∧ c ≠ dot ∧ c ≠ dotdot := by
  unfold Txt.special Txt.last at h
  rcases List.eq_nil_or_concat t.comps with e | ⟨r, c, e⟩
  · rw [e] at h; cases h
  · rw [List.concat_eq_append] at e; refine ⟨c, r, e, by unfold Txt.last; rw [e]; simp, ?_, ?_⟩ <;> rintro rfl <;> rw [e] at h <;> simp at h
/-- No name of the text is empty. -/
def Txt.Ok (t : Txt) : Prop := ∀ c ∈ t.comps, c ≠ []
theorem locate_split {s : FS} {at_ : Option Nat} {t : Txt} {q : Path} (ho : t.Ok) (hs : t.special = false) (h : s.locate at_ t false = .ok q) :
    ∃ D c, t.last = some c ∧ Plain c ∧ q = D ++ [c] ∧ s.isDir D = true ∧ (t.head.comps = [] ∨ s.locate at_ t.head true = .ok D) := by
  obtain ⟨c, r, e, hl, h1, h2⟩ := special_last hs
  have pc : Plain c := ⟨ho c (by rw [e]; simp), h1, h2⟩
  have hh : t.head.comps = r := by simp [Txt.head, e]
  unfold FS.locate at h
  rw [ite_eq_right (by simp [e])] at h
  rcases x : s.start at_ t with y | p <;> rw [x] at h
  · cases h
  · obtain ⟨D, a, b, d⟩ := walk_split s pc 40 r p (by rw [← e]; exact h)
    refine ⟨D, c, hl, pc, d, b, ?_⟩
    by_cases hr : r = []
    · exact .inl (hh.trans hr)
    · right; unfold FS.locate; rw [ite_eq_right (by rw [hh]; simp [hr]), show s.start at_ t.head = s.start at_ t from rfl, x, hh]; exact a
end PyLean.TextLibs.Fs
