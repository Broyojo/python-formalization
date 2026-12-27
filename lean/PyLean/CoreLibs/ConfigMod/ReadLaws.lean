import PyLean.CoreLibs.ConfigMod.Rows

/-! Laws of the reader over a list of lines: what a strict parser keeps, and the line numbers of the errors. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U F I α : Type} [DecidableEq U] (W : World ω U F I) (C : Conf U)

/-- From the state `st`, `s` the lines `l` are read without an exception, to `st'`, `s'`. -/
def Reads (fpname : Obj U) : RS U → St ω U → List PStr → RS U → St ω U → Prop
  | st, s, [], st', s' => st' = st ∧ s' = s
  | st, s, x :: l, st', s' => ∃ st1 s1, readLine W C fpname { st with lineno := st.lineno + 1 } x s = (.ok st1, s1) ∧ Reads fpname st1 s1 l st' s'
theorem reads_inner (fpname : Obj U) : ∀ (l : List PStr) (st : RS U) (s : St ω U) (n : Nat) (es : List (Err U)) (s' : St ω U), l.length < n →
    (readInner W C nextStr fpname n l st s = (.ok es, s') ↔ ∃ st', Reads W C fpname st s l st' s' ∧ es = st'.errors)
  | [], st, s, n + 1, es, s', _ => by
    show ((.ok st.errors, s) : Out (Exc U) (St ω U) _) = _ ↔ _
    constructor
    · intro h; cases h; exact ⟨st, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨st', ⟨rfl, rfl⟩, rfl⟩; rfl
  | x :: l, st, s, n + 1, es, s', h => by
    have e : readInner W C nextStr fpname (n + 1) (x :: l) st s = (readLine W C fpname { st with lineno := st.lineno + 1 } x >>= readInner W C nextStr fpname n l) s := rfl
    rw [e, bind_run]
    unfold Reads
    rcases readLine W C fpname { st with lineno := st.lineno + 1 } x s with ⟨e | st1, s1⟩
    · constructor
      · intro h; cases h
      · rintro ⟨_, ⟨_, _, h, _⟩, _⟩; cases h
    · dsimp only
      rw [reads_inner fpname l st1 s1 n es s' (by simp at h; omega)]
      constructor
      · rintro ⟨st', h1, h2⟩; exact ⟨st', ⟨st1, s1, rfl, h1⟩, h2⟩
      · rintro ⟨st', ⟨_, _, h, h1⟩, h2⟩; cases h; exact ⟨st', h1, h2⟩
  | _, _, _, 0, _, _, h => by omega
theorem reads_append (fpname : Obj U) : ∀ (l1 l2 : List PStr) (st : RS U) (s : St ω U) (st' : RS U) (s' : St ω U),
    Reads W C fpname st s (l1 ++ l2) st' s' ↔ ∃ st1 s1, Reads W C fpname st s l1 st1 s1 ∧ Reads W C fpname st1 s1 l2 st' s'
  | [], l2, st, s, st', s' => by
    constructor
    · intro h; exact ⟨st, s, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; exact h
  | x :: l1, l2, st, s, st', s' => by
    constructor
    · rintro ⟨st1, s1, h, g⟩
      obtain ⟨a, b, h1, h2⟩ := (reads_append fpname l1 l2 st1 s1 st' s').1 g
      exact ⟨a, b, ⟨st1, s1, h, h1⟩, h2⟩
    · rintro ⟨a, b, ⟨st1, s1, h, h1⟩, h2⟩
      exact ⟨st1, s1, h, (reads_append fpname l1 l2 st1 s1 st' s').2 ⟨a, b, h1, h2⟩⟩

/-! ### Dicts -/

theorem lookup_put {K A : Type} [BEq K] [LawfulBEq K] [DecidableEq K] (k k' : K) (v : A) : ∀ l : List (K × A), (put k v l).lookup k' = if k' = k then some v else l.lookup k'
  | [] => by
    unfold put; rw [List.lookup_cons]
    by_cases h : k' = k
    · simp [h]
    · have : (k' == k) = false := by simpa using h
      rw [this, if_neg h]
  | (a, b) :: l => by
    unfold put
    by_cases h : a = k
    · subst h; rw [if_pos rfl, List.lookup_cons, List.lookup_cons]
      by_cases g : k' = a
      · subst g; simp
      · have : (k' == a) = false := by simpa using g
        rw [this, if_neg g]
    · rw [if_neg h, List.lookup_cons, List.lookup_cons, lookup_put k k' v l]
      by_cases g : k' = a
      · subst g; simp [h]
      · have : (k' == a) = false := by simpa using g
        rw [this]
theorem dict_set (l l' : Loc U) (o o' : PStr) (v : Obj U) (s : St ω U) : (dictAt l' (setSt l o v s)).lookup o' = if l' = l ∧ o' = o then some v else (dictAt l' s).lookup o' := by
  cases l <;> cases l' <;> simp only [dictAt, setSt, reduceCtorEq, false_and, ite_false, true_and, Loc.sect.injEq]
  · exact lookup_put ..
  · next k k' =>
    rw [lookup_put]
    by_cases h : k' = k
    · subst h; simp only [ite_true, Option.getD_some, true_and]; exact lookup_put ..
    · simp only [h, ite_false, false_and]

/-! ### A strict parser -/

/-- The dict of a section. -/
def locOf (sec : Obj U) : Loc U := if sec = C.dflt then .dflt else .sect sec
/-- The same value, or the same list with more lines at its end. -/
def Grows (v v' : Obj U) : Prop := v' = v ∨ ∃ l l', v = .list l ∧ v' = .list (l ++ l')
theorem grows_trans {a b c : Obj U} (h : Grows a b) (g : Grows b c) : Grows a c := by
  rcases h with rfl | ⟨l, l', rfl, rfl⟩
  · exact g
  · rcases g with rfl | ⟨m, m', h, rfl⟩
    · exact .inr ⟨l, l', rfl, rfl⟩
    · cases h; exact .inr ⟨l, l' ++ m', rfl, by rw [List.append_assoc]⟩
/-- No section is gone, and every option that this source has given has its value still, or that value with more lines. -/
def Keeps (st : RS U) (s : St ω U) (st' : RS U) (s' : St ω U) : Prop := (∀ e ∈ st.added, e ∈ st'.added) ∧ (∀ sec ∈ s.sections.map (·.1), sec ∈ s'.sections.map (·.1)) ∧
  ∀ sec o v, .opt sec o ∈ st.added → (dictAt (locOf C sec) s).lookup o = some v → ∃ v', (dictAt (locOf C sec) s').lookup o = some v' ∧ Grows v v'
theorem keeps_refl (st : RS U) (s : St ω U) : Keeps C st s st s := ⟨fun _ h => h, fun _ h => h, fun _ _ v _ h => ⟨v, h, .inl rfl⟩⟩
theorem keeps_trans {st1 st2 st3 : RS U} {s1 s2 s3 : St ω U} (h : Keeps C st1 s1 st2 s2) (g : Keeps C st2 s2 st3 s3) : Keeps C st1 s1 st3 s3 :=
  ⟨fun e m => g.1 e (h.1 e m), fun e m => g.2.1 e (h.2.1 e m), fun sec o v m l => by
    obtain ⟨v1, l1, g1⟩ := h.2.2 sec o v m l
    obtain ⟨v2, l2, g2⟩ := g.2.2 sec o v1 (h.1 _ m) l1
    exact ⟨v2, l2, grows_trans g1 g2⟩⟩
/-- The open dict is that of the section with the name `sectname`, and the default section is not one of the others: `add_section` and the reader see to that. -/
def Open (st : RS U) (s : St ω U) : Prop := (∀ l, st.cursect = some l → l = locOf C st.sectname) ∧ C.dflt ∉ s.sections.map (·.1)
theorem set_keys (l : Loc U) (o : PStr) (v : Obj U) (s : St ω U) : ∀ sec ∈ s.sections.map (·.1), sec ∈ (setSt l o v s).sections.map (·.1) := by
  intro sec h
  cases l with
  | dflt => exact h
  | sect k => simp only [setSt, put_keys]; split <;> simp_all
/-- More lines for a value. -/
theorem keeps_append (st : RS U) (s : St ω U) (l : Loc U) (o : PStr) (v x : List PStr) (h : (dictAt l s).lookup o = some (.list v)) : Keeps C st s st (setSt l o (.list (v ++ x)) s) := by
  refine ⟨fun _ h => h, set_keys _ _ _ _, fun sec o' w _ hw => ?_⟩
  rw [dict_set]
  by_cases e : locOf C sec = l ∧ o' = o
  · obtain ⟨e1, rfl⟩ := e; rw [e1, h] at hw; cases hw
    exact ⟨_, by rw [if_pos ⟨e1, rfl⟩], .inr ⟨v, x, rfl, rfl⟩⟩
  · exact ⟨w, by rw [if_neg e]; exact hw, .inl rfl⟩
theorem run_dicts (f : Op ω U α) (s s' : St ω U) (r : Except (Exc U) α) (h : run f s = (r, s')) : s' = { s with ext := s'.ext } := by
  unfold run at h; cases h; rfl

variable {W C}
theorem of_ok {P : Out (Exc U) (St ω U) α → (α → St ω U → Prop) → Prop} {r : Out (Exc U) (St ω U) α} {a : α} {t : St ω U}
    (h : ∀ R k, P R k ↔ Then r R k) (e : r = (.ok a, t)) : P (.ok a, t) fun b u => ((.ok a, t) : Out (Exc U) (St ω U) α) = (.ok b, u) := (h _ _).2 ((then_last ..).2 e.symm)
theorem then_inv {β : Type} {r : Out (Exc U) (St ω U) α} {b : β} {t : St ω U} {k : α → St ω U → Prop} (h : Then r (.ok b, t) k) : ∃ a u, r = (.ok a, u) ∧ k a u := by
  rcases r with ⟨e | a, u⟩
  · rw [then_error] at h; cases h
  · rw [then_ok] at h; exact ⟨a, u, rfl, h⟩
theorem then_no {β : Type} {r : Out (Exc U) (St ω U) α} {b : β} {t : St ω U} {f : α → St ω U → Exc U} (h : Then r (.ok b, t) fun a u => ((.ok b, t) : Out (Exc U) (St ω U) β) = (.error (f a u), u)) : False := by
  obtain ⟨_, _, _, h⟩ := then_inv h; cases h
theorem parsing_ok {fpname : Obj U} {n : Nat} {line : PStr} {s s' : St ω U} {e : Err U} (h : parsingError W fpname (some (.int n, .str line)) s = (.ok e, s')) :
    e.cls = .parsing ∧ e.errors = [(.int n, .str line)] ∧ e.args = [fpname] ∧ s' = { s with ext := s'.ext } := by
  have hr : ∀ (o : Obj U) (s s' : St ω U) (r : Except (Exc U) PStr), reprM W o s = (r, s') → s' = { s with ext := s'.ext } := by
    intro o s s' r h
    cases o <;> first | (cases h; rfl) | exact run_dicts _ _ _ _ h
  have := (parsing_iff W fpname (some (.int n, .str line)) s (.ok e, s')).2 h.symm
  obtain ⟨r, u, h1, h2⟩ := then_inv this
  obtain ⟨q, h3, h4⟩ := h2
  unfold AppendIs at h3; simp only [textOf, exists_eq_left] at h3
  have hu := hr _ _ _ _ h1
  rcases ht : lineText W (.int n) (.str line) u with ⟨x | t, w⟩
  · rw [ht] at h3; dsimp only at h3; subst h3; cases h4
  · rw [ht] at h3; dsimp only at h3; subst h3; dsimp only at h4; cases h4
    refine ⟨rfl, rfl, rfl, ?_⟩
    have : Then (lineText W (.int n) (.str line) u) (.ok t, s') fun a b => (Except.ok t, s') = ((.ok a, b) : Out (Exc U) (St ω U) PStr) := (then_last ..).2 ht.symm
    rw [← lineText_iff] at this; unfold LineTextIs at this
    obtain ⟨_, u1, g1, g2⟩ := then_inv this
    obtain ⟨_, u2, g3, g4⟩ := then_inv g2
    cases g4
    have e1 : u1 = u := by cases g1; rfl
    have e2 := hr _ _ _ _ g3
    rw [e2, e1, hu]

/-! ### One line -/

variable (W C)
/-- What a line without an exception does: the open dict is that of the section, a strict parser keeps everything, and an error that is kept has the number of
this line, its text and the name of the file. -/
structure StepOk (fpname : Obj U) (val : PStr) (st : RS U) (s : St ω U) (st' : RS U) (s' : St ω U) : Prop where
  isOpen : Open C st s → Open C st' s'
  keeps : C.strict = true → Open C st s → Keeps C st s st' s'
  number : st'.lineno = st.lineno
  errors : ∃ es, st'.errors = st.errors ++ es ∧ es.length ≤ 1 ∧ ∀ e ∈ es, e.cls = .parsing ∧ e.args = [fpname] ∧ e.errors = [(.int st.lineno, .str val)]
variable {W C}
theorem keeps_ext {st : RS U} {s s' : St ω U} (h : s' = { s with ext := s'.ext }) : Keeps C st s st s' := by rw [h]; exact keeps_refl C st s
theorem noNew {l : List (Err U)} {P : Err U → Prop} : ∃ es, l = l ++ es ∧ es.length ≤ 1 ∧ ∀ e ∈ es, P e := ⟨[], by simp, by simp, by simp⟩
theorem header_ok {β : Type} {st : RS U} {name fpname : Obj U} {val : PStr} {s : St ω U} {b : β} {t : St ω U} {k : RS U → St ω U → Prop} (h : HeaderIs W C st name fpname s (.ok b, t) k) :
    ∃ st1 s1, k st1 s1 ∧ StepOk C fpname val st s st1 s1 := by
  unfold HeaderIs at h
  split at h
  · next hin =>
    split at h
    · exact (then_no h).elim
    · refine ⟨_, _, h, ⟨fun ho => ⟨fun l hl => ?_, ho.2⟩, fun _ _ => ⟨fun e m => by simp [m], fun _ m => m, fun _ _ v _ l => ⟨v, l, .inl rfl⟩⟩, rfl, noNew⟩⟩
      cases hl
      unfold locOf
      rw [if_neg]
      rintro rfl; exact ho.2 ((isSome_mem ..).1 hin)
  · split at h
    · next e => 
      refine ⟨_, _, h, ⟨fun ho => ⟨fun l hl => ?_, ho.2⟩, fun _ _ => ⟨fun _ m => m, fun _ m => m, fun _ _ v _ l => ⟨v, l, .inl rfl⟩⟩, rfl, noNew⟩⟩
      cases hl; unfold locOf; rw [if_pos e]
    · next hn e =>
      rw [proxy_iff] at h
      obtain ⟨p, u, hp, h⟩ := then_inv h
      have hu := (proxy_state W _ _ _ _ hp).1
      have hn' : name ∉ s.sections.map (·.1) := by rw [← isSome_mem]; exact hn
      refine ⟨_, _, h, ⟨fun ho => ⟨fun l hl => ?_, ?_⟩, fun _ _ => ⟨fun e m => by simp [m], fun sec m => ?_, fun sec o v _ hv => ⟨v, ?_, .inl rfl⟩⟩, rfl, noNew⟩⟩
      · cases hl; unfold locOf; rw [if_neg e]
      · rw [hu]; show C.dflt ∉ (put name [] s.sections).map (·.1); rw [put_keys, if_neg hn']
        intro m; rcases List.mem_append.1 m with m | m
        · exact ho.2 m
        · exact e (List.mem_singleton.1 m).symm
      · rw [hu]; show sec ∈ (put name [] s.sections).map (·.1); rw [put_keys]; split <;> simp_all
      · rw [hu]
        unfold locOf at hv ⊢
        split
        · next q => rw [if_pos q] at hv; exact hv
        · next q =>
          rw [if_neg q] at hv
          show (((put name [] s.sections).lookup sec).getD []).lookup o = some v
          rw [lookup_put]
          have : sec ≠ name := by
            rintro rfl
            have : s.sections.lookup sec = none := by
              cases q : s.sections.lookup sec with
              | none => rfl
              | some d => rw [q] at hn; exact absurd rfl hn
            simp [dictAt, this] at hv
          rw [if_neg this]; exact hv
variable {fpname : Obj U} {val : PStr}
theorem step_same {st st' : RS U} {s s' : St ω U} (hs : s' = { s with ext := s'.ext }) (h1 : st'.cursect = st.cursect) (h2 : st'.sectname = st.sectname) (h3 : st'.added = st.added)
    (h4 : st'.lineno = st.lineno) (h5 : st'.errors = st.errors) : StepOk C fpname val st s st' s' := by
  refine ⟨fun ho => ⟨fun l hl => by rw [h2]; exact ho.1 l (h1 ▸ hl), by rw [hs]; exact ho.2⟩, fun _ _ => ⟨fun e m => h3 ▸ m, fun _ m => by rw [hs]; exact m, fun _ _ v _ l => ⟨v, by rw [hs]; exact l, .inl rfl⟩⟩, h4, by rw [h5]; exact noNew⟩
theorem step_append {st st' : RS U} {s : St ω U} (l : Loc U) (o : PStr) (v x : List PStr) (h : (dictAt l s).lookup o = some (.list v)) (hl : st.cursect = some l)
    (h1 : st'.cursect = st.cursect) (h2 : st'.sectname = st.sectname) (h3 : st'.added = st.added) (h4 : st'.lineno = st.lineno) (h5 : st'.errors = st.errors) :
    StepOk C fpname val st s st' (setSt l o (.list (v ++ x)) s) := by
  refine ⟨fun ho => ⟨fun l hl => by rw [h2]; exact ho.1 l (h1 ▸ hl), ?_⟩, fun _ _ => ?_, h4, by rw [h5]; exact noNew⟩
  · cases l with
    | dflt => exact ho.2
    | sect k =>
      have e := ho.1 _ hl
      unfold locOf at e
      split at e
      · cases e
      · next q =>
        cases e
        simp only [setSt, put_keys]
        have ho2 := ho.2
        split
        · exact ho2
        · intro m; rcases List.mem_append.1 m with m | m
          · exact ho2 m
          · exact q (List.mem_singleton.1 m).symm
  · have k := keeps_append C st s l o v x h
    exact ⟨fun e m => h3 ▸ m, k.2.1, k.2.2⟩
theorem step_trans {st1 st2 st3 : RS U} {s1 s2 s3 : St ω U} (h : StepOk C fpname val st1 s1 st2 s2) (g : StepOk C fpname val st2 s2 st3 s3) (hn : st2.errors = st1.errors ∨ st3.errors = st2.errors) :
    StepOk C fpname val st1 s1 st3 s3 := by
  refine ⟨fun o => g.isOpen (h.isOpen o), fun c o => keeps_trans C (h.keeps c o) (g.keeps c (h.isOpen o)), g.number.trans h.number, ?_⟩
  rcases hn with e | e
  · obtain ⟨es, a, b, c⟩ := g.errors
    exact ⟨es, by rw [a, e], b, by rw [h.number] at c; exact c⟩
  · obtain ⟨es, a, b, c⟩ := h.errors
    exact ⟨es, by rw [e, a], b, c⟩
theorem header_errors {β : Type} {st : RS U} {name : Obj U} {s : St ω U} {b : β} {t : St ω U} {k : RS U → St ω U → Prop} (h : HeaderIs W C st name fpname s (.ok b, t) k) :
    ∃ st1 s1, k st1 s1 ∧ StepOk C fpname val st s st1 s1 ∧ st1.errors = st.errors := by
  have : HeaderIs W C st name fpname s (.ok b, t) fun st1 s1 => k st1 s1 ∧ st1.errors = st.errors := by
    unfold HeaderIs at h ⊢
    split at h
    · next q => rw [if_pos q]; split at h
                · next q => rw [if_pos q]; exact h
                · next q => rw [if_neg q]; exact ⟨h, rfl⟩
    · next q => rw [if_neg q]; split at h
                · next q => rw [if_pos q]; exact ⟨h, rfl⟩
                · next q =>
                  rw [if_neg q]; rw [proxy_iff] at h ⊢
                  exact (then_congr fun _ _ => ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩).1 h
  obtain ⟨a, b, h1, h2⟩ := header_ok (val := val) this
  exact ⟨a, b, h1.1, h2, h1.2⟩
theorem keepsError_ok {β : Type} {st : RS U} {line : Line} {s : St ω U} {b : β} {t : St ω U} {k : RS U → St ω U → Prop} (hv : line.val = val) (h : KeepsError W st line fpname s (.ok b, t) k) :
    ∃ e s1, k { st with errors := st.errors ++ [e] } s1 ∧ StepOk C fpname val st s { st with errors := st.errors ++ [e] } s1 ∧ s1 = { s with ext := s1.ext } := by
  rw [keeps_iff] at h
  obtain ⟨e, s1, h1, h2⟩ := then_inv h
  obtain ⟨p1, p2, p3, p4⟩ := parsing_ok h1
  have q := step_same (C := C) (fpname := fpname) (val := val) (st := st) (st' := st) p4 rfl rfl rfl rfl rfl
  refine ⟨e, s1, h2, ⟨q.isOpen, q.keeps, rfl, [e], rfl, by simp, ?_⟩, p4⟩
  intro e' m; cases List.mem_singleton.1 m; exact ⟨p1, p3, by rw [p2, hv]⟩
theorem option_ok {β : Type} {st : RS U} {l : Loc U} {line : Line} {s : St ω U} {b : β} {t : St ω U} {k : RS U → St ω U → Prop} (hl : st.cursect = some l) (hv : line.val = val)
    (h : OptionIs W C st l line fpname s (.ok b, t) k) : ∃ st1 s1, k st1 s1 ∧ StepOk C fpname val st s st1 s1 := by
  unfold OptionIs at h
  split at h
  · obtain ⟨e, s1, h1, h2, _⟩ := keepsError_ok (C := C) hv h
    exact ⟨_, _, h1, ⟨h2.isOpen, h2.keeps, h2.number, h2.errors⟩⟩
  · next name _ v _ =>
    dsimp only at h
    -- the storing, from any state that is like the first
    have store : ∀ (V : Obj U) (st2 : RS U) (s2 : St ω U), st2.cursect = some l → Then (run (W.xform (.str (rstrip name))) s2) (.ok b, t) (fun o s =>
        if C.strict ∧ .opt st2.sectname o ∈ st2.added then Then (dupOptionError W st2.sectname (.str o) fpname (.int st2.lineno) s) (.ok b, t) fun e s => ((.ok b, t) : Out (Exc U) (St ω U) β) = (.error (.cfg e), s)
        else k { st2 with optname := some o, added := st2.added ++ [.opt st2.sectname o] } (setSt l o V s)) →
        ∃ st1 s1, k st1 s1 ∧ StepOk C fpname val st2 s2 st1 s1 ∧ st1.errors = st2.errors := by
      intro V st2 s2 hc h
      obtain ⟨o, u, hr, h⟩ := then_inv h
      have hu := run_dicts _ _ _ _ hr
      split at h
      · exact (then_no h).elim
      · next hn =>
        refine ⟨_, _, h, ⟨fun ho => ⟨ho.1, ?_⟩, fun hs ho => ⟨fun e m => by simp [m], fun sec m => set_keys _ _ _ _ _ (by rw [hu]; exact m), fun sec o' w m hw => ?_⟩, rfl, noNew⟩, rfl⟩
        · cases l with
          | dflt => simp only [setSt]; rw [hu]; exact ho.2
          | sect k =>
            have e := ho.1 _ hc
            unfold locOf at e
            split at e
            · cases e
            · next q =>
              cases e
              simp only [setSt, put_keys]; rw [hu]
              have ho2 := ho.2
              dsimp only
              split
              · exact ho2
              · intro m; rcases List.mem_append.1 m with m | m
                · exact ho2 m
                · exact q (List.mem_singleton.1 m).symm
        · refine ⟨w, ?_, .inl rfl⟩
          rw [dict_set, if_neg, hu]
          · exact hw
          · rintro ⟨e1, rfl⟩
            have e2 := ho.1 _ hc
            rw [e2] at e1
            have : sec = st2.sectname := by
              unfold locOf at e1
              by_cases a : sec = C.dflt <;> by_cases b : st2.sectname = C.dflt <;> simp [a, b] at e1 ⊢
              exact e1
            subst this
            exact hn ⟨hs, m⟩
    split at h
    · obtain ⟨e, s1, h1, h2, _⟩ := keepsError_ok (C := C) hv h
      have h1 := store _ { st with indent := st.cur, errors := st.errors ++ [e] } s1 hl h1
      obtain ⟨st3, s3, h3, h4, h5⟩ := h1
      refine ⟨st3, s3, h3, ?_⟩
      exact step_trans ⟨h2.isOpen, h2.keeps, h2.number, h2.errors⟩ h4 (.inr h5)
    · obtain ⟨st3, s3, h3, h4, h5⟩ := store _ { st with indent := st.cur } s hl h
      exact ⟨st3, s3, h3, ⟨h4.isOpen, h4.keeps, h4.number, h4.errors⟩⟩
theorem rest_ok {β : Type} {st : RS U} {line : Line} {s : St ω U} {b : β} {t : St ω U} {k : RS U → St ω U → Prop} (hv : line.val = val)
    (h : RestIs W C st line fpname s (.ok b, t) k) : ∃ st1 s1, k st1 s1 ∧ StepOk C fpname val st s st1 s1 := by
  unfold RestIs at h
  dsimp only at h
  have rest : ∀ (st : RS U) (s : St ω U), (match C.sect line.clean, st.cursect with
      | some h, _ => HeaderIs W C { st with indent := st.cur } (.str h) fpname s (.ok b, t) k
      | none, none => Then (missingHeaderError W fpname (.int st.lineno) (.str line.val) s) (.ok b, t) fun e s => ((.ok b, t) : Out (Exc U) (St ω U) β) = (.error (.cfg e), s)
      | none, some l => OptionIs W C { st with indent := st.cur } l line fpname s (.ok b, t) k) → ∃ st1 s1, k st1 s1 ∧ StepOk C fpname val st s st1 s1 := by
    intro st s h
    split at h
    · obtain ⟨a, b, h1, h2⟩ := header_ok (val := val) h
      exact ⟨a, b, h1, ⟨h2.isOpen, h2.keeps, h2.number, h2.errors⟩⟩
    · exact (then_no h).elim
    · next hc =>
      obtain ⟨a, b, h1, h2⟩ := option_ok (st := { st with indent := st.cur }) hc hv h
      exact ⟨a, b, h1, ⟨h2.isOpen, h2.keeps, h2.number, h2.errors⟩⟩
  split at h
  · obtain ⟨a, c, h1, h2, h3⟩ := header_errors (val := val) h
    obtain ⟨d, e, h4, h5⟩ := rest a c h1
    exact ⟨d, e, h4, step_trans h2 h5 (.inl h3)⟩
  · exact rest st s h
theorem line_ok {st st' : RS U} {s s' : St ω U} (h : readLine W C fpname st val s = (.ok st', s')) : StepOk C fpname val st s st' s' := by
  have H := of_ok (fun R k => line_runs W C fpname st val s R k) h
  unfold LineRuns at H
  dsimp only at H
  have triv : ∀ {st1 : RS U} {s1 : St ω U}, (((.ok st', s') : Out (Exc U) (St ω U) (RS U)) = (.ok st1, s1)) → StepOk C fpname val st s st1 s1 → StepOk C fpname val st s st' s' := by
    intro st1 s1 e h; cases e; exact h
  split at H
  · split at H
    · split at H
      · exact triv H (step_same rfl rfl rfl rfl rfl rfl)
      · split at H
        · next l c o hc _ =>
          split at H
          · cases H
          · exact triv H (step_same rfl rfl rfl rfl rfl rfl)
          · next v hv => exact triv H (step_append _ _ v [[]] hv hc rfl rfl rfl rfl rfl)
          · cases H
        · exact triv H (step_same rfl rfl rfl rfl rfl rfl)
    · exact triv H (step_same rfl rfl rfl rfl rfl rfl)
  · have after : ∀ (st1 : RS U) (r : Obj U) (s1 : St ω U), StepOk C fpname val st s { st with cur := indentOf val } s1 →
        Then (truth W r s1) (.ok st', s') (fun b s => if b then ((.ok st', s') : Out (Exc U) (St ω U) (RS U)) = (.ok { st with cur := indentOf val }, s)
          else RestIs W C { st with cur := indentOf val } (wrapLine C.strip val) fpname s (.ok st', s') fun st1 s => ((.ok st', s') : Out (Exc U) (St ω U) (RS U)) = (.ok st1, s)) →
        StepOk C fpname val st s st' s' := by
      intro _ r s1 h1 h
      obtain ⟨b, u, hb, h⟩ := then_inv h
      have hu : u = { s1 with ext := u.ext } := by
        cases r <;> first | (cases hb; rfl) | exact run_dicts _ _ _ _ hb
      have h2 := step_trans h1 (step_same (C := C) (fpname := fpname) (val := val) (st := { st with cur := indentOf val }) (st' := { st with cur := indentOf val }) hu rfl rfl rfl rfl rfl) (.inl rfl)
      split at h
      · exact triv h h2
      · obtain ⟨a, b, h3, h4⟩ := rest_ok (val := val) rfl h
        exact triv h3 (step_trans h2 h4 (.inl rfl))
    unfold ContIs at H
    have same := fun s1 (hs : s1 = { s with ext := s1.ext }) => step_same (C := C) (fpname := fpname) (val := val) (st := st) (st' := { st with cur := indentOf val }) (s := s) (s' := s1) hs rfl rfl rfl rfl rfl
    split at H
    · exact after st _ _ (same _ rfl) H
    · exact after st _ _ (same _ rfl) H
    · exact after st _ _ (same _ rfl) H
    · next l c o hc _ =>
      split at H
      · split at H
        · cases H
        · exact (then_no H).elim
        · next v hv => exact after st _ _ (step_append _ _ v [_] hv hc rfl rfl rfl rfl rfl) H
        · cases H
      · exact after st _ _ (same _ rfl) H

/-! ### Many lines -/

theorem reads_ok : ∀ (l : List PStr) (st st' : RS U) (s s' : St ω U), Reads W C fpname st s l st' s' → (Open C st s → Open C st' s') ∧ (C.strict = true → Open C st s → Keeps C st s st' s') ∧
    st'.lineno = st.lineno + l.length ∧ ∃ es, st'.errors = st.errors ++ es ∧ (es.map (·.errors)).Pairwise (fun a b => ∀ i x j y, a = [(.int i, x)] → b = [(.int j, y)] → i < j) ∧
      ∀ e ∈ es, ∃ (i : Nat) (x : PStr), l[i]? = some x ∧ e.cls = .parsing ∧ e.args = [fpname] ∧ e.errors = [(.int (st.lineno + i + 1 : Nat), .str x)]
  | [], st, st', s, s', ⟨h1, h2⟩ => by
    subst h1; subst h2
    exact ⟨fun h => h, fun _ _ => keeps_refl C _ _, rfl, [], by simp, by simp, by simp⟩
  | x :: l, st, st', s, s', ⟨st1, s1, h, g⟩ => by
    have a := line_ok h
    obtain ⟨b1, b2, b3, es, b4, b5, b6⟩ := reads_ok l st1 st' s1 s' g
    have ho : Open C st s → Open C st1 s1 := a.isOpen
    obtain ⟨es1, c1, c2, c3⟩ := a.errors
    have hn : st1.lineno = st.lineno + 1 := a.number
    refine ⟨fun h => b1 (ho h), fun hs h => keeps_trans C (a.keeps hs h) (b2 hs (ho h)), by rw [b3, hn]; simp; omega, es1 ++ es, by rw [b4, c1, List.append_assoc], ?_, ?_⟩
    · rw [List.map_append, List.pairwise_append]
      refine ⟨?_, b5, ?_⟩
      · match es1, c2 with
        | [], _ => simp
        | [e], _ => simp
        | _ :: _ :: _, h => simp at h
      · intro p hp q hq i x' j y hi hj
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 hq
        obtain ⟨m, z, _, _, _, h4⟩ := b6 e' he'
        have h5 := (c3 e he).2.2
        rw [h5] at hi; rw [h4] at hj
        simp only [List.cons.injEq, Prod.mk.injEq, Obj.int.injEq, and_true] at hi hj
        obtain ⟨rfl, _⟩ := hi; obtain ⟨rfl, _⟩ := hj
        show ((st.lineno + 1 : Nat) : Int) < _
        rw [hn]; omega
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact ⟨0, x, rfl, (c3 e he).1, (c3 e he).2.1, (c3 e he).2.2⟩
      · obtain ⟨i, y, h1, h2, h3, h4⟩ := b6 e he
        exact ⟨i + 1, y, by simpa using h1, h2, h3, by rw [h4, hn]; congr 3; omega⟩
end

/-- `_read_inner` over a list of lines is the reading of one line after the other. Whatever a strict parser has read in this source stays: no section goes, and
each option has its value, perhaps with more lines at its end. In between, any lines `l1` have been read. -/
def StrictLaw : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U) (fpname : Obj U) (l1 l2 : List PStr) (s s2 : St ω U) (es : List (Err U)),
  readInner W C nextStr fpname ((l1 ++ l2).length + 1) (l1 ++ l2) {} s = (.ok es, s2) → C.strict = true → C.dflt ∉ s.sections.map (·.1) →
  ∃ st1 s1, Reads W C fpname {} s l1 st1 s1 ∧ Keeps C st1 s1 st1 s2
theorem strictLaw_proven : StrictLaw := by
  intro ω U F I _ W C fpname l1 l2 s s2 es h hs hd
  obtain ⟨st2, h1, _⟩ := (reads_inner W C fpname _ {} s _ es s2 (Nat.lt_succ_self _)).1 h
  obtain ⟨st1, s1, h2, h3⟩ := (reads_append ..).1 h1
  have o1 := (reads_ok _ _ _ _ _ h2).1 ⟨fun l h => (nomatch h), hd⟩
  have k := (reads_ok _ _ _ _ _ h3).2.1 hs o1
  exact ⟨st1, s1, h2, fun _ m => m, k.2.1, k.2.2⟩
/-- The errors that the reader keeps are ParsingErrors of this source, in the order of the lines; each has one pair: the number of a line, from 1 on, and that line. -/
def LineNumberLaw : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U) (fpname : Obj U) (l : List PStr) (s s' : St ω U) (es : List (Err U)),
  readInner W C nextStr fpname (l.length + 1) l {} s = (.ok es, s') →
    (es.map (·.errors)).Pairwise (fun a b => ∀ i x j y, a = [(.int i, x)] → b = [(.int j, y)] → i < j) ∧
    ∀ e ∈ es, ∃ (i : Nat) (x : PStr), l[i]? = some x ∧ e.cls = .parsing ∧ e.args = [fpname] ∧ e.errors = [(.int (i + 1 : Nat), .str x)]
theorem lineNumberLaw_proven : LineNumberLaw := by
  intro ω U F I _ W C fpname l s s' es h
  obtain ⟨st2, h1, rfl⟩ := (reads_inner W C fpname _ {} s _ es s' (Nat.lt_succ_self _)).1 h
  obtain ⟨_, _, _, es, h2, h3, h4⟩ := reads_ok _ _ _ _ _ h1
  rw [h2]
  exact ⟨by simpa using h3, fun e he => by
    obtain ⟨i, x, a, b, c, d⟩ := h4 e (by simpa using he)
    exact ⟨i, x, a, b, c, by rw [d]; simp⟩⟩
end PyLean.CoreLibs.ConfigMod
