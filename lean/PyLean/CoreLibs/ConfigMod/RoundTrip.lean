import PyLean.CoreLibs.ConfigMod.Refute

/-! What `write` writes is read back as the same sections, options and values, for the parsers and contents that `Writable` describes. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U F I : Type} [DecidableEq U]

/-! ### The contents -/

/-- A line that the reader keeps as it is: not empty, one line, no white space at its ends, no comment in it. -/
structure Kept (a : Args U) (t : PStr) : Prop where
  ne : t ≠ []
  one : 10 ∉ t
  trimmed : trim t = t
  whole : begins a.comments t = false
  inline : cutInline a.inline true t = t
/-- The delimiter that `write` writes. -/
def delimOf (a : Args U) (space : Bool) : PStr := match a.delims with
  | [] => []
  | d :: _ => if space then cs " " ++ d ++ cs " " else d
/-- A name that `write` does not refuse and that `optionxform` leaves as it is. -/
structure KeyOk (a : Args U) (f : PStr → PStr) (key : PStr) : Prop where
  ne : key ≠ []
  right : rstrip key = key
  one : 10 ∉ key
  same : f key = key
  noHeader : sectMatch key = none
  noDelim : a.delims.find? (isIn · key) = none
/-- An option with a value of the lines `v0`, `ls`: the first line is an option with this name and value and no header; every other one is kept, or is empty if
the parser takes empty lines into values; the value has no white space at its end, and no carriage return. Or an option without a value. -/
inductive OptionOk (a : Args U) (space : Bool) (f : PStr → PStr) : PStr × Obj U → Prop
  | value (key v0 vi : PStr) (ls : List PStr) : KeyOk a f key → Kept a (trim (key ++ delimOf a space ++ v0)) → sectMatch (trim (key ++ delimOf a space ++ v0)) = none →
      IsOption a.delims (trim (key ++ delimOf a space ++ v0)) key vi v0 → 10 ∉ delimOf a space → 10 ∉ v0 → trim v0 = v0 → (∀ t ∈ ls, Kept a t ∨ t = [] ∧ a.emptyLines = true) → (∀ t ∈ v0 :: ls, 13 ∉ t) →
      rstrip (List.intercalate [10] (v0 :: ls)) = List.intercalate [10] (v0 :: ls) → OptionOk a space f (key, .str (List.intercalate [10] (v0 :: ls)))
  | bare (key : PStr) : a.allowNoValue = true → KeyOk a f key → Kept a key → (∀ t, t <:+ key → delimAt a.delims t = false) → OptionOk a space f (key, .none)
/-- The options have different names. -/
def DictOk (a : Args U) (space : Bool) (f : PStr → PStr) (d : Dict U) : Prop := (d.map (·.1)).Nodup ∧ ∀ p ∈ d, OptionOk a space f p
def NameOk (a : Args U) (o : Obj U) : Prop := ∃ n, o = .str n ∧ n ≠ [] ∧ Kept a (91 :: n ++ [93])
/-- The contents that are read back. -/
structure Writable (a : Args U) (space : Bool) (f : PStr → PStr) (sections : List (Obj U × Dict U)) (defaults : Dict U) : Prop where
  named : a.allowUnnamed = false
  delims : a.delims ≠ []
  dflt : defaults ≠ [] → NameOk a a.dflt
  defaults : DictOk a space f defaults
  names : (a.dflt :: sections.map (·.1)).Nodup
  sections : ∀ p ∈ sections, NameOk a p.1 ∧ DictOk a space f p.2

/-! ### Texts and lines -/

theorem trim_ends (t : PStr) (h : trim t = t) : (∀ c ∈ t.head?, isS c = false) ∧ ∀ c ∈ t.getLast?, isS c = false := by
  have := trimmed_trim t
  rw [h] at this
  obtain ⟨_, _, _, _, h1, h2⟩ := this
  exact ⟨h1, h2⟩
theorem trim_mid (a t b : PStr) (h : trim t = t) (ha : ∀ c ∈ a ++ b, isS c = true) : trim (a ++ t ++ b) = t :=
  ((trimmed_iff _ _).1 ⟨a, b, rfl, ha, (trim_ends t h).1, (trim_ends t h).2⟩).symm
theorem rstrip_of_trim (t : PStr) (h : trim t = t) : rstrip t = t := by
  have : lstrip t = t := by
    unfold lstrip
    cases t with
    | nil => rfl
    | cons c t => rw [List.dropWhile_cons, (trim_ends _ h).1 c (by simp)]; rfl
  unfold trim at h; rw [this] at h; exact h
theorem trim_nl (t : PStr) : trim (t ++ [10]) = trim t := by
  symm; rw [← trimmed_iff]
  obtain ⟨a, b, h1, h2, h3, h4⟩ := trimmed_trim t
  refine ⟨a, b ++ [10], by rw [← List.append_assoc, ← h1], fun c m => ?_, h3, h4⟩
  simp only [List.mem_append, List.mem_singleton] at m h2
  rcases m with m | m | rfl
  · exact h2 c (.inl m)
  · exact h2 c (.inr m)
  · decide
theorem clean_kept (a : Args U) (t val : PStr) (k : Kept a t) (h : trim val = t) : wrapLine a.conf.strip val = ⟨val, t, false⟩ := by
  have : commentStrip a.comments a.inline t = t := by rw [comment_law _ _ _ k.one, k.whole, k.inline]; exact rstrip_of_trim t k.trimmed
  unfold wrapLine Args.conf; dsimp only; rw [h, this]; simp
theorem clean_blank (a : Args U) (val : PStr) (h : trim val = []) : wrapLine a.conf.strip val = ⟨val, [], false⟩ := by
  have : commentStrip a.comments a.inline [] = [] := by
    rw [comment_law _ _ _ (by simp)]; split
    · rfl
    · rfl
  unfold wrapLine Args.conf; dsimp only; rw [h, this]; simp
theorem indent_zero (t r : PStr) (ne : t ≠ []) (h : ∀ c ∈ t.head?, isS c = false) : indentOf (t ++ r) = 0 := by
  cases t with
  | nil => exact absurd rfl ne
  | cons c t => have := h c (by simp); unfold indentOf; simp [this]
theorem indent_tab (t r : PStr) (ne : t ≠ []) (h : ∀ c ∈ t.head?, isS c = false) : indentOf (9 :: t ++ r) = 1 := by
  cases t with
  | nil => exact absurd rfl ne
  | cons c t => have := h c (by simp); have t9 : isS 9 = true := by decide
                unfold indentOf; simp [this, t9]
theorem linesOf_line : ∀ (t r : PStr), 10 ∉ t → linesOf (t ++ 10 :: r) = (t ++ [10]) :: linesOf r
  | [], r, _ => by simp [linesOf]
  | c :: t, r, h => by
    have h1 : c ≠ 10 := fun e => h (by simp [e])
    rw [List.cons_append, linesOf, if_neg h1, linesOf_line t r fun m => h (by simp [m])]; rfl
theorem unix_free : ∀ t : PStr, 13 ∉ t → unixLines t = t
  | [], _ => rfl
  | c :: t, h => by
    have h1 : c ≠ 13 := fun e => h (by simp [e])
    have h2 := unix_free t fun m => h (by simp [m])
    rw [unixLines, h2, if_neg h1]
    rintro s rfl; exact absurd rfl h1
theorem inter_cons (v0 : PStr) (ls : List PStr) : List.intercalate [10] (v0 :: ls) = v0 ++ ls.flatMap fun t => 10 :: t := by
  induction ls generalizing v0 with
  | nil => simp [List.intercalate]
  | cons t ls ih =>
    have := ih t
    simp only [List.intercalate, List.intersperse, List.flatten_cons, List.flatMap_cons] at this ⊢
    rw [this]; simp
theorem inter_snoc (l : List PStr) (t : PStr) (h : l ≠ []) : List.intercalate [10] (l ++ [t]) = List.intercalate [10] l ++ 10 :: t := by
  cases l with
  | nil => exact absurd rfl h
  | cons v l => rw [List.cons_append, inter_cons, inter_cons]; simp
theorem indented_value (v0 : PStr) (ls : List PStr) (h : ∀ t ∈ v0 :: ls, 13 ∉ t) (h0 : 10 ∉ v0) (hl : ∀ t ∈ ls, 10 ∉ t) :
    indented (List.intercalate [10] (v0 :: ls)) = v0 ++ ls.flatMap fun t => 10 :: 9 :: t := by
  have same : ∀ t : PStr, 10 ∉ t → (t.flatMap fun c => if c = 10 then [10, 9] else [c]) = t := by
    intro t; induction t with
    | nil => intro _; rfl
    | cons c t ih =>
      intro h
      have h1 : c ≠ 10 := fun e => h (by simp [e])
      rw [List.flatMap_cons, if_neg h1, ih fun m => h (by simp [m])]; rfl
  have free : 13 ∉ List.intercalate [10] (v0 :: ls) := by
    rw [inter_cons]; intro m
    rcases List.mem_append.1 m with m | m
    · exact h v0 (by simp) m
    · obtain ⟨t, ht, m⟩ := List.mem_flatMap.1 m
      rcases List.mem_cons.1 m with m | m
      · cases m
      · exact h t (by simp [ht]) m
  unfold indented
  rw [unix_free _ free, inter_cons, List.flatMap_append, same v0 h0]
  congr 1
  clear free h
  induction ls with
  | nil => rfl
  | cons t ls ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons, ih fun t m => hl t (by simp [m]), same t (hl t (by simp))]
    simp
/-- The lines of one option. -/
def optionText (delim : PStr) : PStr × Obj U → PStr
  | (key, .str v) => key ++ (delim ++ indented v) ++ [10]
  | (key, _) => key ++ [] ++ [10]
def dictText (delim : PStr) (d : Dict U) : PStr := d.flatMap (optionText delim) ++ [10]
def nameText : Obj U → PStr
  | .str n => cs "[" ++ n ++ cs "]\n"
  | _ => []
def secText (delim : PStr) (p : Obj U × Dict U) : PStr := nameText p.1 ++ dictText delim p.2

/-! ### Dicts -/

theorem put_new {K A : Type} [DecidableEq K] (k : K) (v : A) : ∀ l : List (K × A), k ∉ l.map (·.1) → put k v l = l ++ [(k, v)]
  | [], _ => rfl
  | (a, b) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [put, if_neg fun e => h.1 e.symm, put_new k v l h.2]; rfl
theorem put_mid {K A : Type} [DecidableEq K] (k : K) (v w : A) (r : List (K × A)) : ∀ l : List (K × A), k ∉ l.map (·.1) → put k v (l ++ (k, w) :: r) = l ++ (k, v) :: r
  | [], _ => by simp [put]
  | (a, b) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.cons_append, put, if_neg fun e => h.1 e.symm, put_mid k v w r l h.2]; rfl
theorem look_mid {K A : Type} [BEq K] [LawfulBEq K] (k : K) (w : A) (r : List (K × A)) : ∀ l : List (K × A), k ∉ l.map (·.1) → (l ++ (k, w) :: r).lookup k = some w
  | [], _ => by simp
  | (a, b) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (k == a) = false := by simpa using h.1
    rw [List.cons_append, List.lookup_cons, this]; exact look_mid k w r l h.2
/-- The state with another dict at `l`. -/
def withDict (l : Loc U) (d : Dict U) (s : St ω U) : St ω U := match l with
  | .dflt => { s with defaults := d }
  | .sect k => { s with sections := put k d s.sections }
theorem setSt_with (l : Loc U) (o : PStr) (v : Obj U) (s : St ω U) : setSt l o v s = withDict l (put o v (dictAt l s)) s := by cases l <;> rfl
theorem dictAt_with (l : Loc U) (d : Dict U) (s : St ω U) : dictAt l (withDict l d s) = d := by
  cases l with
  | dflt => rfl
  | sect k => simp only [withDict, dictAt]; rw [lookup_put, if_pos rfl]; rfl
theorem put_put {K A : Type} [DecidableEq K] (k : K) (v w : A) : ∀ l : List (K × A), put k v (put k w l) = put k v l
  | [] => by simp [put]
  | (a, b) :: l => by
    by_cases h : a = k
    · simp [put, h]
    · simp [put, h, put_put k v w l]
theorem with_with (l : Loc U) (d e : Dict U) (s : St ω U) : withDict l d (withDict l e s) = withDict l d s := by
  cases l with
  | dflt => rfl
  | sect k => simp only [withDict, put_put]

/-! ### Reading one line -/

variable {W : World ω U F I} {a : Args U}
theorem line_eq {fp : Obj U} {st st' : RS U} {val : PStr} {s s' : St ω U}
    (H : LineRuns W a.conf fp st val s ((.ok st', s') : Out (Exc U) (St ω U) (RS U)) fun x y => ((.ok st', s') : Out (Exc U) (St ω U) (RS U)) = (.ok x, y)) : readLine W a.conf fp st val s = (.ok st', s') :=
  ((then_last ..).1 ((line_runs ..).1 H)).symm
/-- A line without white space in front is no continuation. -/
theorem no_cont {fp : Obj U} {st : RS U} {line : Line} {s : St ω U} {R : Out (Exc U) (St ω U) (RS U)} {k : St ω U → Prop} (hc : st.cur = 0) (h : k s) :
    ContIs W st line fp s R fun r s => Then (truth W r s) R fun b s => if b then R = (.ok st, s) else k s := by
  unfold ContIs
  split
  · show Then ((.ok false, s) : Out (Exc U) (St ω U) Bool) R _; rw [then_ok]; simpa using h
  · show Then ((.ok false, s) : Out (Exc U) (St ω U) Bool) R _; rw [then_ok]; simpa using h
  · show Then ((.ok false, s) : Out (Exc U) (St ω U) Bool) R _; rw [then_ok]; simpa using h
  · rw [if_neg (by omega)]
    show Then ((.ok false, s) : Out (Exc U) (St ω U) Bool) R _; rw [then_ok]; simpa using h
theorem read_option {f : PStr → PStr} (hf : Pure W f) (hu : a.allowUnnamed = false) (fp : Obj U) (st : RS U) (s : St ω U) (l : Loc U) (L line key : PStr) (vi val : Option PStr) (hl : st.cursect = some l)
    (hL : Kept a L) (ht : trim line = L) (hi : indentOf line = 0) (hs : sectMatch L = none) (ho : optMatch a.delims a.allowNoValue L = some (key, vi, val)) (hk : KeyOk a f key)
    (hn : .opt st.sectname key ∉ st.added) :
    readLine W a.conf fp st line s = (.ok { st with cur := 0, indent := 0, optname := some key, added := st.added ++ [.opt st.sectname key] },
      setSt l key (match val with | some v => .list [trim v] | none => .none) s) := by
  apply line_eq
  unfold LineRuns
  rw [clean_kept a L line hL ht, hi]
  dsimp only
  rw [if_neg hL.ne]
  refine no_cont rfl ?_
  unfold RestIs
  rw [show a.conf.allowUnnamed = false from hu]
  simp only [Bool.false_eq_true, false_and, ite_false]
  rw [show a.conf.sect L = none from hs, hl]
  dsimp only
  unfold OptionIs
  dsimp only
  rw [show a.conf.opt L = _ from ho]
  dsimp only
  rw [if_neg hk.ne, hk.right, run_pure hf, then_ok, hk.same, if_neg (fun h => hn h.2)]
  cases val <;> simp [hl]
theorem read_more (fp : Obj U) (st : RS U) (s : St ω U) (l : Loc U) (key t : PStr) (v : List PStr) (hl : st.cursect = some l) (hk : st.optname = some key) (hn : key ≠ []) (hi : st.indent = 0)
    (hv : (dictAt l s).lookup key = some (.list v)) (ht : Kept a t ∨ t = [] ∧ a.emptyLines = true) :
    ∃ n, readLine W a.conf fp st (9 :: t ++ [10]) s = (.ok { st with cur := n }, setSt l key (.list (v ++ [t])) s) := by
  obtain ⟨c, o, rfl⟩ := List.exists_cons_of_ne_nil hn
  rcases ht with h | ⟨rfl, he⟩
  · refine ⟨1, line_eq ?_⟩
    have tr : trim (9 :: t ++ [10]) = t := trim_mid [9] t [10] h.trimmed (by intro c m; simp at m; rcases m with rfl | rfl <;> decide)
    unfold LineRuns
    rw [clean_kept a t _ h tr, indent_tab t [10] h.ne (trim_ends t h.trimmed).1]
    dsimp only
    rw [if_neg h.ne]
    unfold ContIs
    rw [show ({ st with cur := 1 } : RS U).cursect = _ from hl, show ({ st with cur := 1 } : RS U).optname = _ from hk]
    dsimp only
    rw [if_pos (by omega), hv]
    show Then ((.ok true, _) : Out (Exc U) (St ω U) Bool) _ _
    rw [then_ok]; simp
  · refine ⟨st.cur, line_eq ?_⟩
    unfold LineRuns
    rw [clean_blank a _ (by decide)]
    dsimp only
    rw [if_pos rfl, if_pos (show a.conf.emptyLines = true from he)]
    simp only [Bool.false_eq_true, ite_false]
    rw [hl, hk]
    dsimp only
    rw [hv]
    dsimp only
    rw [← hl, ← hk]

/-! ### The options of a section -/

/-- What the reader has in its dict for the value `v` before the joining. -/
def RawOf (r v : Obj U) : Prop := r = .none ∧ v = .none ∨ ∃ l, l ≠ [] ∧ r = .list l ∧ v = .str (rstrip (List.intercalate [10] l))
inductive Raws : Dict U → Dict U → Prop
  | nil : Raws [] []
  | cons (k : PStr) (v r : Obj U) (d e : Dict U) : RawOf r v → Raws d e → Raws ((k, v) :: d) ((k, r) :: e)
theorem raws_keys {d e : Dict U} (h : Raws d e) : e.map (·.1) = d.map (·.1) := by induction h <;> simp_all
theorem raws_app {d e d' e' : Dict U} (h : Raws d e) (g : Raws d' e') : Raws (d ++ d') (e ++ e') := by
  induction h with
  | nil => exact g
  | cons k v r d e h _ ih => exact .cons k v r _ _ h ih
theorem raws_put {d e : Dict U} (h : Raws d e) (k : PStr) (r r' : Obj U) (hr : e.lookup k = some r) (hv : ∀ v, RawOf r v → RawOf r' v) : Raws d (put k r' e) := by
  induction h with
  | nil => simp at hr
  | cons k1 v r1 d e h h' ih =>
    unfold put
    by_cases g : k1 = k
    · subst g; simp at hr; subst hr; rw [if_pos rfl]; exact .cons _ _ _ _ _ (hv v h) h'
    · have : (k == k1) = false := by simpa using fun e : k = k1 => g e.symm
      rw [List.lookup_cons, this] at hr
      rw [if_neg g]; exact .cons _ _ _ _ _ h (ih hr)
theorem read_mores (fp : Obj U) (l : Loc U) (key : PStr) (hn : key ≠ []) (p : Dict U) (hp : key ∉ p.map (·.1)) : ∀ (ls : List PStr) (v : List PStr) (st : RS U) (s : St ω U),
    st.cursect = some l → st.optname = some key → st.indent = 0 → dictAt l s = p ++ [(key, .list v)] → (∀ t ∈ ls, Kept a t ∨ t = [] ∧ a.emptyLines = true) → 
    ∃ st' n m, st' = { st with cur := n, lineno := m } ∧ Reads W a.conf fp st s (ls.map fun t => 9 :: t ++ [10]) st' (if ls = [] then s else withDict l (p ++ [(key, .list (v ++ ls))]) s)
  | [], v, st, s, _, _, _, _, _ => ⟨st, st.cur, st.lineno, rfl, rfl, rfl⟩
  | t :: ls, v, st, s, h1, h2, h3, h4, h5 => by
    obtain ⟨n, h⟩ := read_more (W := W) (a := a) fp { st with lineno := st.lineno + 1 } s l key t v h1 h2 hn h3 (by rw [h4]; exact look_mid key _ [] p hp) (h5 t (by simp))
    rw [setSt_with, h4, put_mid key _ _ [] p hp] at h
    obtain ⟨st', n', m', e, g⟩ := read_mores fp l key hn p hp ls (v ++ [t]) { st with lineno := st.lineno + 1, cur := n } (withDict l (p ++ [(key, .list (v ++ [t]))]) s) h1 h2 h3 (dictAt_with ..)
      fun t m => h5 t (by simp [m])
    refine ⟨st', n', m', by rw [e], _, _, h, ?_⟩
    rw [if_neg (by simp)]
    split at g
    · next q => subst q; exact g
    · rw [with_with] at g; simpa using g
theorem lines_value (delim key v0 r : PStr) (ls : List PStr) (h1 : 10 ∉ key) (h2 : 10 ∉ delim) (h3 : 10 ∉ v0) (h4 : ∀ t ∈ ls, 10 ∉ t) (h5 : ∀ t ∈ v0 :: ls, 13 ∉ t) :
    linesOf (optionText delim (key, (.str (List.intercalate [10] (v0 :: ls)) : Obj U)) ++ r) = (key ++ delim ++ v0 ++ [10]) :: ls.map (fun t => 9 :: t ++ [10]) ++ linesOf r := by
  unfold optionText
  dsimp only
  rw [indented_value v0 ls h5 h3 h4]
  have rest : ∀ (ls : List PStr) (x : PStr), 10 ∉ x → (∀ t ∈ ls, 10 ∉ t) → linesOf (x ++ (ls.flatMap fun t => 10 :: 9 :: t) ++ 10 :: r) = (x ++ [10]) :: ls.map (fun t => 9 :: t ++ [10]) ++ linesOf r := by
    intro ls; induction ls with
    | nil => intro x hx _; simp only [List.flatMap_nil, List.append_nil, List.map_nil]; exact linesOf_line x r hx
    | cons t ls ih =>
      intro x hx hl
      have := ih (9 :: t) (by simp only [List.mem_cons, not_or]; exact ⟨by decide, hl t (by simp)⟩) fun t m => hl t (by simp [m])
      rw [List.flatMap_cons, List.append_assoc]
      simp only [List.cons_append, List.append_assoc] at this ⊢
      rw [linesOf_line x _ hx, this]; rfl
  have := rest ls (key ++ delim ++ v0) (by simp [h1, h2, h3]) h4
  simpa [List.append_assoc] using this
theorem read_one {space : Bool} {f : PStr → PStr} (hf : Pure W f) (hu : a.allowUnnamed = false) (fp : Obj U) (l : Loc U) (st : RS U) (s : St ω U) (p : Dict U) (q : PStr × Obj U)
    (hq : OptionOk a space f q) (hd : dictAt l s = p) (hp : q.1 ∉ p.map (·.1)) (hc : st.cursect = some l) (hn : .opt st.sectname q.1 ∉ st.added) :
    ∃ lines raw st', (∀ r, linesOf (optionText (delimOf a space) q ++ r) = lines ++ linesOf r) ∧ RawOf raw q.2 ∧ Reads W a.conf fp st s lines st' (withDict l (p ++ [(q.1, raw)]) s) ∧
      st'.cursect = some l ∧ st'.sectname = st.sectname ∧ st'.errors = st.errors ∧ st'.added = st.added ++ [.opt st.sectname q.1] ∧ st'.optname = some q.1 := by
  cases hq with
  | value key v0 vi ls hk hL hs ho h2 h3 ht hls hr hv =>
    have h4 : ∀ t ∈ ls, 10 ∉ t := fun t m => by rcases hls t m with h | ⟨rfl, _⟩; exact h.one; simp
    have hm : optMatch a.delims a.allowNoValue (trim (key ++ delimOf a space ++ v0)) = some (key, some vi, some v0) :=
      ((opt_law _ _ _ hL.one fun _ => rstrip_of_trim _ hL.trimmed).1 _ _ _).2 ho
    have hi : indentOf (key ++ delimOf a space ++ v0 ++ [10]) = 0 := by
      have hh : ∀ c ∈ key.head?, isS c = false := by
        obtain ⟨g, t, e, _⟩ := ho
        have := (trim_ends _ hL.trimmed).1
        rw [e] at this
        cases key with
        | nil => simp
        | cons c key => simpa using this
      rw [List.append_assoc, List.append_assoc]; exact indent_zero key _ hk.ne hh
    have h := read_option (W := W) hf hu fp { st with lineno := st.lineno + 1 } s l _ (key ++ delimOf a space ++ v0 ++ [10]) key (some vi) (some v0) hc hL (trim_nl _) hi hs hm hk hn
    rw [setSt_with, hd, put_new key _ p hp] at h
    dsimp only at h
    rw [ht] at h
    obtain ⟨st', n, m, e, g⟩ := read_mores (W := W) (a := a) fp l key hk.ne p hp ls [v0] { st with lineno := st.lineno + 1, cur := 0, indent := 0, optname := some key, added := st.added ++ [.opt st.sectname key] } _ hc rfl rfl (dictAt_with ..) hls
    refine ⟨_, .list (v0 :: ls), st', fun r => lines_value _ _ _ r ls hk.one h2 h3 h4 hr, .inr ⟨v0 :: ls, by simp, rfl, by rw [hv]⟩, ⟨_, _, h, ?_⟩, ?_⟩
    · split at g
      · next q => subst q; exact g
      · rw [with_with] at g; exact g
    · rw [e]; exact ⟨hc, rfl, rfl, rfl, rfl⟩
  | bare key ha hk hL hd' =>
    have hm : optMatch a.delims a.allowNoValue key = some (key, none, none) := by
      rw [(opt_law _ _ _ hL.one fun _ => rstrip_of_trim _ hL.trimmed).2.2 hd', ha]; rfl
    have h := read_option (W := W) hf hu fp { st with lineno := st.lineno + 1 } s l key (key ++ [10]) key none none hc hL ((trim_nl _).trans hL.trimmed)
      (indent_zero key _ hk.ne (trim_ends _ hL.trimmed).1) hk.noHeader hm hk hn
    rw [setSt_with, hd, put_new key _ p hp] at h
    refine ⟨[key ++ [10]], .none, _, fun r => ?_, .inl ⟨rfl, rfl⟩, ⟨_, _, h, rfl, rfl⟩, hc, rfl, rfl, rfl, rfl⟩
    unfold optionText; simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
    exact linesOf_line key r hk.one
theorem read_options {space : Bool} {f : PStr → PStr} (hf : Pure W f) (hu : a.allowUnnamed = false) (fp : Obj U) (l : Loc U) : ∀ (d : Dict U) (st : RS U) (s : St ω U) (p : Dict U),
    (∀ q ∈ d, OptionOk a space f q) → dictAt l s = p → withDict l p s = s → (p.map (·.1) ++ d.map (·.1)).Nodup → st.cursect = some l → (∀ k ∈ d.map (·.1), .opt st.sectname k ∉ st.added) →
    ∃ lines e st', (∀ r, linesOf (d.flatMap (optionText (delimOf a space)) ++ r) = lines ++ linesOf r) ∧ Raws d e ∧ Reads W a.conf fp st s lines st' (withDict l (p ++ e) s) ∧
      st'.cursect = some l ∧ st'.sectname = st.sectname ∧ st'.errors = st.errors ∧ st'.added = st.added ++ d.map (fun q => .opt st.sectname q.1) ∧
      (st'.optname = st.optname ∨ ∃ k ∈ d.map (·.1), st'.optname = some k)
  | [], st, s, p, _, _, hs, _, hc, _ => ⟨[], [], st, fun _ => rfl, .nil, by rw [List.append_nil, hs]; exact ⟨rfl, rfl⟩, hc, rfl, rfl, by simp, .inl rfl⟩
  | q :: d, st, s, p, hq, hd, hs, hn, hc, ha => by
    have hq1 : q.1 ∉ p.map (·.1) := fun m => (List.nodup_append.1 hn).2.2 _ m _ (by simp) rfl
    obtain ⟨l1, raw, st1, h1, h2, h3, h4, h5, h6, h7, h8⟩ := read_one (W := W) hf hu fp l st s p q (hq q (by simp)) hd hq1 hc (ha _ (by simp))
    obtain ⟨l2, e, st2, g1, g2, g3, g4, g5, g6, g7, g8⟩ := read_options hf hu fp l d st1 (withDict l (p ++ [(q.1, raw)]) s) (p ++ [(q.1, raw)]) (fun q m => hq q (by simp [m])) (dictAt_with ..)
      (with_with ..) (by simpa [List.append_assoc] using hn) h4 (by
        intro k m hm
        rw [h5, h7] at hm
        rcases List.mem_append.1 hm with hm | hm
        · exact ha k (by simp at m ⊢; exact .inr m) hm
        · have : k = q.1 := by simpa using hm
          subst this
          have := (List.nodup_append.1 hn).2.1
          rw [List.map_cons, List.nodup_cons] at this
          exact this.1 m)
    refine ⟨l1 ++ l2, (q.1, raw) :: e, st2, fun r => ?_, .cons _ _ _ _ _ h2 g2, (reads_append ..).2 ⟨_, _, h3, ?_⟩, g4, g5.trans h5, g6.trans h6, ?_, ?_⟩
    · rw [List.flatMap_cons, List.append_assoc, h1, g1, List.append_assoc]
    · rw [with_with] at g3; simpa using g3
    · rw [g7, h7, h5]; simp
    · rcases g8 with g | ⟨k, m, g⟩
      · exact .inr ⟨q.1, by simp, by rw [g, h8]⟩
      · exact .inr ⟨k, by simp only [List.map_cons, List.mem_cons]; exact .inr m, g⟩
/-- The empty line behind a section. -/
theorem read_blank (fp : Obj U) (l : Loc U) (st : RS U) (s : St ω U) (d e : Dict U) (hr : Raws d e) (hd : dictAt l s = e) (hs : withDict l e s = s) (hc : st.cursect = some l)
    (ho : st.optname = none ∨ ∃ k ∈ d.map (·.1), st.optname = some k) :
    ∃ e' st', Raws d e' ∧ readLine W a.conf fp st [10] s = (.ok st', withDict l e' s) ∧ st'.cursect = some l ∧ st'.sectname = st.sectname ∧ st'.errors = st.errors ∧ st'.added = st.added := by
  have same : ∀ st' : RS U, LineRuns W a.conf fp st [10] s ((.ok st', s) : Out (Exc U) (St ω U) (RS U)) (fun x y => ((.ok st', s) : Out (Exc U) (St ω U) (RS U)) = (.ok x, y)) →
      st'.cursect = st.cursect → st'.sectname = st.sectname → st'.errors = st.errors → st'.added = st.added →
      ∃ e' st', Raws d e' ∧ readLine W a.conf fp st [10] s = (.ok st', withDict l e' s) ∧ st'.cursect = some l ∧ st'.sectname = st.sectname ∧ st'.errors = st.errors ∧ st'.added = st.added :=
    fun st' h h1 h2 h3 h4 => ⟨e, st', hr, by rw [hs]; exact line_eq h, h1.trans hc, h2, h3, h4⟩
  by_cases he : a.emptyLines = true
  · rcases ho with ho | ⟨k, hk, ho⟩
    · refine same st ?_ rfl rfl rfl rfl
      unfold LineRuns
      rw [clean_blank a _ (by decide)]; dsimp only
      rw [if_pos rfl, if_pos (show a.conf.emptyLines = true from he), if_neg (by simp), hc, ho]
    · cases k with
      | nil =>
        refine same st ?_ rfl rfl rfl rfl
        unfold LineRuns
        rw [clean_blank a _ (by decide)]; dsimp only
        rw [if_pos rfl, if_pos (show a.conf.emptyLines = true from he), if_neg (by simp), hc, ho]
      | cons c o =>
        have : (e.lookup (c :: o)).isSome = true := by rw [isSome_mem, raws_keys hr]; exact hk
        obtain ⟨r, hl⟩ := Option.isSome_iff_exists.1 this
        have hraw : r = .none ∨ ∃ v, v ≠ [] ∧ r = .list v := by
          clear hs hd ho hk this same
          induction hr with
          | nil => simp at hl
          | cons k v r1 d e h _ ih =>
            rw [List.lookup_cons] at hl
            by_cases g : c :: o = k
            · simp only [g, beq_self_eq_true] at hl; cases hl
              rcases h with ⟨h, _⟩ | ⟨v, h1, h, _⟩
              · exact .inl h
              · exact .inr ⟨v, h1, h⟩
            · have : (c :: o == k) = false := by simpa using g
              rw [this] at hl; exact ih hl
        rcases hraw with rfl | ⟨v, hv, rfl⟩
        · refine same st ?_ rfl rfl rfl rfl
          unfold LineRuns
          rw [clean_blank a _ (by decide)]; dsimp only
          rw [if_pos rfl, if_pos (show a.conf.emptyLines = true from he), if_neg (by simp), hc, ho]
          dsimp only; rw [hd, hl]
        · refine ⟨put (c :: o) (.list (v ++ [[]])) e, st, raws_put hr _ _ _ hl fun w hw => ?_, line_eq ?_, hc, rfl, rfl, rfl⟩
          · rcases hw with ⟨h, _⟩ | ⟨v', _, h, h'⟩
            · cases h
            · cases h; exact .inr ⟨v ++ [[]], by simp, rfl, by rw [h', inter_snoc v [] hv, rstrip_white _ 10 (by decide)]⟩
          · unfold LineRuns
            rw [clean_blank a _ (by decide)]; dsimp only
            rw [if_pos rfl, if_pos (show a.conf.emptyLines = true from he), if_neg (by simp), hc, ho]
            dsimp only; rw [hd, hl]; dsimp only; rw [setSt_with, hd]
  · refine same { st with indent := maxsize } ?_ rfl rfl rfl rfl
    unfold LineRuns
    rw [clean_blank a _ (by decide)]; dsimp only
    rw [if_pos rfl, if_neg (show ¬ a.conf.emptyLines = true from he)]

/-! ### Sections -/

/-- The getters of the converters are there: a new proxy can be made. -/
def GettersOk (W : World ω U F I) (s : St ω U) : Prop := ∀ c ∈ s.convs.map (·.1), ∃ f, attrOf W s (cs "get" ++ c) = some f
theorem getters_ok (s : St ω U) : ∀ l : List PStr, (∀ c ∈ l, ∃ f, attrOf W s (cs "get" ++ c) = some f) → ∃ g, getters W l s = (.ok g, s)
  | [], _ => ⟨[], rfl⟩
  | c :: l, h => by
    obtain ⟨f, hf⟩ := h c (by simp)
    obtain ⟨g, hg⟩ := getters_ok s l fun c m => h c (by simp [m])
    refine ⟨(cs "get" ++ c, f) :: g, ?_⟩
    symm; refine (then_last ..).1 ?_
    rw [← getters_iff]; unfold GettersIs; rw [hf]; dsimp only
    rw [getters_iff, hg, then_ok]
theorem proxy_ok (name : Obj U) (s : St ω U) (h : GettersOk W s) : ∃ p, newProxy W name s = (.ok p, { s with count := s.count + 1 }) := by
  obtain ⟨g, hg⟩ := getters_ok (W := W) s _ h
  refine ⟨⟨s.count, name, g⟩, ?_⟩
  symm; refine (then_last ..).1 ?_
  rw [← proxy_iff]; unfold ProxyIs; rw [getters_iff, hg, then_ok]
/-- What the reader does not touch. -/
structure Like (s s' : St ω U) : Prop where
  convs : s'.convs = s.convs
  attrs : s'.attrs = s.attrs
  interp : s'.interp = s.interp
theorem like_getters {s s' : St ω U} (h : Like s s') (g : GettersOk W s) : GettersOk W s' := by
  intro c m; rw [h.convs] at m; unfold attrOf; rw [h.attrs]; exact g c m
theorem like_with (l : Loc U) (d : Dict U) (s : St ω U) : Like s (withDict l d s) := by cases l <;> exact ⟨rfl, rfl, rfl⟩
theorem like_trans {s s' s'' : St ω U} (h : Like s s') (g : Like s' s'') : Like s s'' := ⟨g.convs.trans h.convs, g.attrs.trans h.attrs, g.interp.trans h.interp⟩
theorem header_match (n : PStr) (h : n ≠ []) (h1 : 10 ∉ n) : sectMatch (91 :: n ++ [93]) = some n := by
  rw [sect_law]
  refine ⟨h, h1, ⟨[], rfl⟩, fun h' r e _ => ?_⟩
  have := congrArg List.length e
  simp at this; omega
/-- The line of a header, from any state of the reader. -/
theorem read_header (hu : a.allowUnnamed = false) (fp : Obj U) (st : RS U) (s : St ω U) (n : PStr) (hn : NameOk a (.str n)) (g : GettersOk W s)
    (hh : if (.str n : Obj U) = a.dflt then s.sections.lookup (.str n) = none else (.str n : Obj U) ∉ s.sections.map (·.1)) :
    ∃ st' s', readLine W a.conf fp st (91 :: n ++ [93] ++ [10]) s = (.ok st', s') ∧ st'.cursect = some (locOf a.conf (.str n)) ∧ st'.sectname = .str n ∧ st'.optname = none ∧ st'.errors = st.errors ∧
      (∀ e ∈ st'.added, e ∈ st.added ∨ e = .sect (.str n)) ∧ Like s s' ∧ s'.defaults = s.defaults ∧
      s'.sections = if (.str n : Obj U) = a.dflt then s.sections else s.sections ++ [(.str n, [])] := by
  obtain ⟨_, e, h1, h2⟩ := hn; cases e
  have h3 : 10 ∉ n := fun m => h2.one (by simp [m])
  have start : ∀ st' s', HeaderIs W a.conf { st with cur := 0, indent := 0 } (.str n) fp s ((.ok st', s') : Out (Exc U) (St ω U) (RS U)) (fun x y => ((.ok st', s') : Out (Exc U) (St ω U) (RS U)) = (.ok x, y)) →
      readLine W a.conf fp st (91 :: n ++ [93] ++ [10]) s = (.ok st', s') := by
    intro st' s' H
    apply line_eq
    unfold LineRuns
    rw [clean_kept a _ _ h2 ((trim_nl _).trans h2.trimmed), indent_zero _ _ (by simp) (trim_ends _ h2.trimmed).1]
    dsimp only
    rw [if_neg h2.ne]
    refine no_cont rfl ?_
    unfold RestIs
    rw [show a.conf.allowUnnamed = false from hu]
    simp only [Bool.false_eq_true, false_and, ite_false]
    rw [show a.conf.sect _ = some n from header_match n h1 h3]
    exact H
  by_cases d : (.str n : Obj U) = a.dflt
  · rw [if_pos d] at hh
    refine ⟨{ st with cur := 0, indent := 0, sectname := .str n, cursect := some .dflt, optname := none }, s, start _ _ ?_, ?_, rfl, rfl, rfl, fun e m => .inl m, ⟨rfl, rfl, rfl⟩, rfl, by rw [if_pos d]⟩
    · unfold HeaderIs; rw [hh, if_neg (by simp), if_pos (show _ = a.conf.dflt from d)]
    · show some Loc.dflt = _; unfold locOf; rw [if_pos (show _ = a.conf.dflt from d)]
  · rw [if_neg d] at hh
    have hl : ¬ (s.sections.lookup (.str n)).isSome = true := by rw [isSome_mem]; exact hh
    obtain ⟨p, hp⟩ := proxy_ok (W := W) (.str n) { s with sections := put (.str n) [] s.sections } g
    refine ⟨{ st with cur := 0, indent := 0, sectname := .str n, cursect := some (.sect (.str n)), added := st.added ++ [.sect (.str n)], optname := none },
      { s with sections := put (.str n) [] s.sections, count := s.count + 1, proxies := put (.str n) p s.proxies }, start _ _ ?_, ?_, rfl, rfl, rfl, fun e m => ?_, ⟨rfl, rfl, rfl⟩, rfl, ?_⟩
    · unfold HeaderIs; rw [if_neg hl, if_neg (show ¬ _ = a.conf.dflt from d), proxy_iff, hp, then_ok]
    · show some (Loc.sect _) = _; unfold locOf; rw [if_neg (show ¬ _ = a.conf.dflt from d)]
    · simpa using m
    · rw [if_neg d]; exact put_new _ _ _ hh
/-- A header, its options and the empty line. -/
theorem read_section {space : Bool} {f : PStr → PStr} (hf : Pure W f) (hu : a.allowUnnamed = false) (fp : Obj U) (st : RS U) (s : St ω U) (q : Obj U × Dict U) (hn : NameOk a q.1) (hd : DictOk a space f q.2)
    (g : GettersOk W s) (hh : if q.1 = a.dflt then s.sections.lookup q.1 = none ∧ s.defaults = [] else q.1 ∉ s.sections.map (·.1)) (ha : ∀ k, .opt q.1 k ∉ st.added) :
    ∃ lines e st' s', (∀ r, linesOf (secText (delimOf a space) q ++ r) = lines ++ linesOf r) ∧ Raws q.2 e ∧ Reads W a.conf fp st s lines st' s' ∧ Like s s' ∧ st'.errors = st.errors ∧
      (∀ x ∈ st'.added, x ∈ st.added ∨ x = .sect q.1 ∨ ∃ k, x = .opt q.1 k) ∧
      (if q.1 = a.dflt then s'.sections = s.sections ∧ s'.defaults = e else s'.sections = s.sections ++ [(q.1, e)] ∧ s'.defaults = s.defaults) := by
  obtain ⟨name, d⟩ := q
  obtain ⟨n, rfl, h1, h2⟩ := id hn
  dsimp only at hh hd ha hn ⊢
  obtain ⟨st1, s1, r1, c1, n1, o1, e1, a1, l1, d1, x1⟩ := read_header (W := W) hu fp { st with lineno := st.lineno + 1 } s n hn g (by
    split at hh
    · next q => rw [if_pos q]; exact hh.1
    · next q => rw [if_neg q]; exact hh)
  have hdict : dictAt (locOf a.conf (.str n)) s1 = [] ∧ withDict (locOf a.conf (.str n)) [] s1 = s1 := by
    unfold locOf
    split at hh
    · next q =>
      rw [if_pos (show _ = a.conf.dflt from q)]
      have : s1.defaults = [] := d1.trans hh.2
      exact ⟨this, by unfold withDict; dsimp only; rw [← this]⟩
    · next q =>
      rw [if_neg (show ¬ _ = a.conf.dflt from q)]
      rw [if_neg q] at x1
      unfold dictAt withDict
      dsimp only
      rw [x1, look_mid _ _ [] _ hh, put_mid _ _ _ [] _ hh, ← x1]; exact ⟨rfl, rfl⟩
  obtain ⟨l2, e, st2, g1, g2, g3, g4, g5, g6, g7, g8⟩ := read_options (W := W) hf hu fp _ d st1 s1 [] hd.2 hdict.1 hdict.2 (by simpa using hd.1) c1 (by
    intro k _ m
    rw [n1] at m
    rcases a1 _ m with m | m
    · exact ha k m
    · cases m)
  rw [List.nil_append] at g3
  obtain ⟨e', st3, b1, b2, b3, b4, b5, b6⟩ := read_blank (W := W) (a := a) fp _ { st2 with lineno := st2.lineno + 1 } _ d e g2 (dictAt_with ..) (with_with ..) g4 (by rw [← o1]; exact g8)
  refine ⟨_ :: (l2 ++ [[10]]), e', st3, withDict (locOf a.conf (.str n)) e' s1, fun r => ?_, b1, ⟨_, _, r1, (reads_append ..).2 ⟨_, _, g3, _, _, b2, rfl, (with_with ..).symm⟩⟩, like_trans l1 (like_with ..), (b5.trans g6).trans e1, fun x m => ?_, ?_⟩
  · unfold secText dictText nameText
    dsimp only
    have h3 : 10 ∉ 91 :: n ++ [93] := h2.one
    have e : cs "[" ++ n ++ cs "]\n" ++ (d.flatMap (optionText (delimOf a space)) ++ [10]) ++ r = (91 :: n ++ [93]) ++ 10 :: (d.flatMap (optionText (delimOf a space)) ++ ([] ++ 10 :: r)) := by
      simp [cs]
    rw [e, linesOf_line _ _ h3, g1, linesOf_line [] r (by simp)]; simp
  · rw [b6] at m
    change x ∈ st2.added at m
    rw [g7, n1] at m
    rcases List.mem_append.1 m with m | m
    · rcases a1 x m with m | m
      · exact .inl m
      · exact .inr (.inl m)
    · obtain ⟨q, _, rfl⟩ := List.mem_map.1 m; exact .inr (.inr ⟨q.1, rfl⟩)
  · unfold locOf
    split at hh
    · next q =>
      rw [if_pos q, if_pos (show _ = a.conf.dflt from q)]
      rw [if_pos q] at x1
      exact ⟨x1, rfl⟩
    · next q =>
      rw [if_neg q, if_neg (show ¬ _ = a.conf.dflt from q)]
      rw [if_neg q] at x1
      refine ⟨?_, d1⟩
      show put _ _ s1.sections = _
      rw [x1, put_mid _ _ _ [] _ hh]
inductive SecsRaw : List (Obj U × Dict U) → List (Obj U × Dict U) → Prop
  | nil : SecsRaw [] []
  | cons (n : Obj U) (d e : Dict U) (l m) : Raws d e → SecsRaw l m → SecsRaw ((n, d) :: l) ((n, e) :: m)
theorem read_sections {space : Bool} {f : PStr → PStr} (hf : Pure W f) (hu : a.allowUnnamed = false) (fp : Obj U) : ∀ (l : List (Obj U × Dict U)) (st : RS U) (s : St ω U),
    (∀ q ∈ l, NameOk a q.1 ∧ DictOk a space f q.2) → GettersOk W s → (s.sections.map (·.1) ++ l.map (·.1)).Nodup → a.dflt ∉ l.map (·.1) → (∀ n ∈ l.map (·.1), ∀ k, .opt n k ∉ st.added) →
    ∃ lines m st' s', (∀ r, linesOf (l.flatMap (secText (delimOf a space)) ++ r) = lines ++ linesOf r) ∧ SecsRaw l m ∧ Reads W a.conf fp st s lines st' s' ∧ Like s s' ∧ st'.errors = st.errors ∧
      s'.sections = s.sections ++ m ∧ s'.defaults = s.defaults
  | [], st, s, _, _, _, _, _ => ⟨[], [], st, s, fun _ => rfl, .nil, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, by simp, rfl⟩
  | q :: l, st, s, hq, hg, hn, hd, ha => by
    have h1 : q.1 ∉ s.sections.map (·.1) := fun m => (List.nodup_append.1 hn).2.2 _ m _ (by simp) rfl
    have h2 : ¬ q.1 = a.dflt := fun e => hd (by simp [e])
    obtain ⟨l1, e, st1, s1, a1, a2, a3, a4, a5, a6, a7⟩ := read_section (W := W) hf hu fp st s q (hq q (by simp)).1 (hq q (by simp)).2 hg (by rw [if_neg h2]; exact h1) (ha _ (by simp))
    rw [if_neg h2] at a7
    obtain ⟨l2, m, st2, s2, b1, b2, b3, b4, b5, b6, b7⟩ := read_sections hf hu fp l st1 s1 (fun q m => hq q (by simp [m])) (like_getters a4 hg) (by rw [a7.1]; simpa [List.append_assoc] using hn)
      (fun m => hd (by simp only [List.map_cons, List.mem_cons]; exact .inr m)) (by
        intro n hm k h
        rcases a6 _ h with h | h | ⟨k', h⟩
        · exact ha n (by simp only [List.map_cons, List.mem_cons]; exact .inr hm) k h
        · cases h
        · cases h
          have := (List.nodup_append.1 hn).2.1
          rw [List.map_cons, List.nodup_cons] at this; exact this.1 hm)
    refine ⟨l1 ++ l2, (q.1, e) :: m, st2, s2, fun r => ?_, .cons _ _ _ _ _ a2 b2, (reads_append ..).2 ⟨_, _, a3, b3⟩, like_trans a4 b4, b5.trans a5, ?_, b7.trans a7.2⟩
    · rw [List.flatMap_cons, List.append_assoc, a1, b1, List.append_assoc]
    · rw [b6, a7.1]; simp

/-! ### Joining -/

theorem join_options {l : Loc U} {sec : Obj U} {R : Out (Exc U) (St ω U) Unit} {k : St ω U → Prop} {d e : Dict U} (h : Raws d e) : ∀ (p : Dict U) (s : St ω U), dictAt l s = p ++ e → withDict l (p ++ e) s = s →
    (p.map (·.1) ++ e.map (·.1)).Nodup → s.interp ≠ .user → k (withDict l (p ++ d) s) → JoinOptionsIs W l sec e s R k := by
  induction h with
  | nil => intro p s _ hs _ _ hk; rw [hs] at hk; exact hk
  | cons key v r d e hr _ ih =>
    intro p s hd hs hn hi hk
    have h1 : key ∉ p.map (·.1) := fun m => (List.nodup_append.1 hn).2.2 _ m _ (by simp) rfl
    have next : JoinOptionsIs W l sec e (setSt l key v s) R k := by
      have e1 : setSt l key v s = withDict l ((p ++ [(key, v)]) ++ e) s := by rw [setSt_with, hd, put_mid key v r e p h1]; simp
      rw [e1]
      refine ih (p ++ [(key, v)]) _ (dictAt_with ..) (with_with ..) (by simpa [List.append_assoc] using hn) (by rw [(like_with ..).interp]; exact hi) ?_
      rw [with_with]; simpa using hk
    unfold JoinOptionsIs JoinedIs
    rcases hr with ⟨rfl, rfl⟩ | ⟨x, _, rfl, rfl⟩ <;> dsimp only <;> rw [if_neg hi] <;> exact next
theorem join_sections {R : Out (Exc U) (St ω U) Unit} {k : St ω U → Prop} {l m : List (Obj U × Dict U)} (h : SecsRaw l m) : ∀ (S : List (Obj U × Dict U)) (s : St ω U), s.sections = S ++ m →
    (S.map (·.1) ++ m.map (·.1)).Nodup → (∀ q ∈ l, (q.2.map (·.1)).Nodup) → s.interp ≠ .user → k { s with sections := S ++ l } → JoinSectionsIs W m s R k := by
  induction h with
  | nil => intro S s hs _ _ _ hk; rw [← hs] at hk; exact hk
  | cons n d e l m hr _ ih =>
    intro S s hs hn hd hi hk
    have h1 : n ∉ S.map (·.1) := fun x => (List.nodup_append.1 hn).2.2 _ x _ (by simp) rfl
    unfold JoinSectionsIs
    refine join_options hr [] s ?_ ?_ (by rw [raws_keys hr]; simpa using hd (n, d) (by simp)) hi ?_
    · simp only [dictAt, hs]; rw [look_mid n e m S h1]; rfl
    · simp only [withDict, hs, List.nil_append]; rw [put_mid n e e m S h1, ← hs]
    · have e1 : withDict (.sect n) ([] ++ d) s = { s with sections := (S ++ [(n, d)]) ++ m } := by
        simp only [withDict, hs, List.nil_append]; rw [put_mid n d e m S h1]; simp
      rw [e1]
      exact ih (S ++ [(n, d)]) _ rfl (by simpa [List.append_assoc] using hn) (fun q m => hd q (by simp [m])) hi (by simpa using hk)
theorem secs_keys {l m : List (Obj U × Dict U)} (h : SecsRaw l m) : m.map (·.1) = l.map (·.1) := by induction h <;> simp_all

/-! ### Writing -/

/-- `f.write(t)` puts the text at the end of what is there. -/
def Writes (W : World ω U F I) (fp : F) (out : ω → PStr) : Prop := ∀ t s, (W.write fp t s).1 = .ok () ∧ out (W.write fp t s).2 = out s.ext ++ t
variable {fp : F} {out : ω → PStr}
theorem run_write (hw : Writes W fp out) (t : PStr) (s : St ω U) : ∃ x, run (W.write fp t) s = (.ok (), { s with ext := x }) ∧ out x = out s.ext ++ t :=
  ⟨(W.write fp t s).2, by unfold run; rw [(hw t s).1], (hw t s).2⟩
theorem write_options {space : Bool} {f : PStr → PStr} (hw : Writes W fp out) (sec : Obj U) : ∀ (d : Dict U) (s : St ω U), (∀ q ∈ d, OptionOk a space f q) →
    s.interp ≠ .user → ∃ x, out x = out s.ext ++ d.flatMap (optionText (delimOf a space)) ∧
      ∀ (R : Out (Exc U) (St ω U) Unit) (k : St ω U → Prop), k { s with ext := x } → WriteOptionsIs W a.conf fp sec (delimOf a space) d s R k
  | [], s, _, _ => ⟨s.ext, by simp, fun _ _ h => h⟩
  | q :: d, s, hq, hi => by
    obtain ⟨x, h1, h2⟩ := run_write hw (optionText (delimOf a space) q) s
    obtain ⟨y, h3, h4⟩ := write_options hw sec d { s with ext := x } (fun q m => hq q (by simp [m])) hi
    refine ⟨y, by rw [h3]; dsimp only; rw [h2]; simp, fun R k h => ?_⟩
    have go : ∀ t, optionText (delimOf a space) q = t → Then (run (W.write fp t) s) R fun _ s => WriteOptionsIs W a.conf fp sec (delimOf a space) d s R k := by
      rintro t rfl
      rw [h1, then_ok]; exact h4 R k h
    have key : ∀ key v, KeyOk a f key → ((KeyIs a.conf key s R fun s => Then (beforeWrite W sec (.str key) v s) R fun v s =>
        let k1 : PStr → St ω U → Prop := fun t s => Then (run (W.write fp (key ++ t ++ [10])) s) R fun _ s => WriteOptionsIs W a.conf fp sec (delimOf a space) d s R k
        if v = .none ∧ a.conf.allowNoValue then k1 [] s else Then (strM W v s) R fun t s => k1 (delimOf a space ++ indented t) s) ↔
        (let k1 : PStr → St ω U → Prop := fun t s => Then (run (W.write fp (key ++ t ++ [10])) s) R fun _ s => WriteOptionsIs W a.conf fp sec (delimOf a space) d s R k
        if v = .none ∧ a.conf.allowNoValue then k1 [] s else Then (strM W v s) R fun t s => k1 (delimOf a space ++ indented t) s)) := by
      intro key v hk
      unfold KeyIs
      rw [show a.conf.sect key = none from hk.noHeader, if_neg (by simp), show a.conf.delims.find? (isIn · key) = none from hk.noDelim]
      dsimp only
      rw [((constRow_proven ω U F I Unit W).2.2.2.2.2.2.2.2 sec (.str key) v s hi).2, then_ok]
    have hq1 := hq q (by simp)
    unfold WriteOptionsIs
    cases hq1 with
    | value kk v0 vi ls hk =>
      rw [key kk _ hk]
      dsimp only
      rw [if_neg (by simp)]
      show Then ((.ok _, s) : Out (Exc U) (St ω U) PStr) R _
      rw [then_ok]
      exact go _ rfl
    | bare kk ha hk =>
      rw [key kk _ hk]
      dsimp only
      rw [if_pos ⟨rfl, ha⟩]
      exact go _ rfl
theorem write_section {space : Bool} {f : PStr → PStr} (hw : Writes W fp out) (q : Obj U × Dict U) (s : St ω U) (hn : NameOk a q.1)
    (hq : ∀ x ∈ q.2, OptionOk a space f x) (hi : s.interp ≠ .user) : ∃ x, out x = out s.ext ++ secText (delimOf a space) q ∧
      ∀ (R : Out (Exc U) (St ω U) Unit) (k : St ω U → Prop), k { s with ext := x } → WriteSectionIs W a.conf fp q.1 q.2 (delimOf a space) false s R k := by
  obtain ⟨name, d⟩ := q
  obtain ⟨n, rfl, _, _⟩ := hn
  obtain ⟨x, h1, h2⟩ := run_write hw (cs "[" ++ n ++ cs "]\n") s
  obtain ⟨y, h5, h6⟩ := write_options hw (.str n) d { s with ext := x } hq hi
  obtain ⟨z, h3, h4⟩ := run_write hw [10] { s with ext := y }
  refine ⟨z, by rw [h4]; dsimp only; rw [h5]; dsimp only; rw [h2]; simp [secText, nameText, dictText], fun R k h => ?_⟩
  unfold WriteSectionIs
  dsimp only
  rw [if_neg (by simp)]
  show Then ((.ok n, s) : Out (Exc U) (St ω U) PStr) R _
  rw [then_ok, h1, then_ok]
  refine h6 R _ ?_
  rw [h3, then_ok]; exact h
theorem write_sections {space : Bool} {f : PStr → PStr} (hw : Writes W fp out) : ∀ (l : List (Obj U × Dict U)) (s : St ω U),
    (∀ q ∈ l, NameOk a q.1 ∧ DictOk a space f q.2) → s.interp ≠ .user → ∃ x, out x = out s.ext ++ l.flatMap (secText (delimOf a space)) ∧
      ∀ (R : Out (Exc U) (St ω U) Unit) (k : St ω U → Prop), k { s with ext := x } → WriteSectionsIs W a.conf fp (delimOf a space) l s R k
  | [], s, _, _ => ⟨s.ext, by simp, fun _ _ h => h⟩
  | q :: l, s, hq, hi => by
    obtain ⟨x, h1, h2⟩ := write_section hw q s (hq q (by simp)).1 (hq q (by simp)).2.2 hi
    obtain ⟨y, h3, h4⟩ := write_sections hw l { s with ext := x } (fun q m => hq q (by simp [m])) hi
    refine ⟨y, by rw [h3]; dsimp only; rw [h1]; simp, fun R k h => ?_⟩
    unfold WriteSectionsIs
    rw [if_neg (by obtain ⟨n, e, _⟩ := (hq q (by simp)).1; rw [e]; simp)]
    exact h2 R _ (h4 R k h)
end
/-- `write` gives no error for a parser with contents that are `Writable`, and changes nothing in it; and a parser with the same arguments and nothing in it, with
any interpolation of the module, reads the text without an error to the same sections, options and values in the same order, and the same defaults. -/
def WriteReadLaw : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (a : Args U) (space : Bool) (f : PStr → PStr) (fp : F) (out : ω → PStr) (s : St ω U), Pure W f → Writes W fp out →
  s.interp ≠ .user → Writable a space f s.sections s.defaults →
  ∃ x text, write W a.conf fp space s = (.ok (), { s with ext := x }) ∧ out x = out s.ext ++ text ∧
    ∀ (source : PStr) (s0 : St ω U), s0.sections = [] → s0.defaults = [] → s0.interp ≠ .user → GettersOk W s0 →
      ∃ s2, readString W a.conf text (.str source) s0 = (.ok (), s2) ∧ s2.sections = s.sections ∧ s2.defaults = s.defaults
theorem writeReadLaw_proven : WriteReadLaw := by
  intro ω U F I _ W a space f fp out s hf hw hi H
  let dl : List (Obj U × Dict U) := if s.defaults = [] then [] else [(a.dflt, s.defaults)]
  have hnd := List.nodup_cons.1 H.names
  have hun : s.sections.lookup .unnamed = none := by
    cases q : s.sections.lookup .unnamed with
    | none => rfl
    | some d =>
      have := (isSome_mem ..).1 (show (s.sections.lookup .unnamed).isSome = true by rw [q]; rfl)
      obtain ⟨p, hp, e⟩ := List.mem_map.1 this
      obtain ⟨n, e', _⟩ := (H.sections p hp).1
      rw [e] at e'; cases e'
  have hwr : ∃ x, write W a.conf fp space s = (.ok (), { s with ext := x }) ∧ out x = out s.ext ++ (dl.flatMap (secText (delimOf a space)) ++ s.sections.flatMap (secText (delimOf a space))) := by
    obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil H.delims
    have hdel : (if space then cs " " ++ d ++ cs " " else d) = delimOf a space := by unfold delimOf; rw [hds]
    have first : ∃ y, out y = out s.ext ++ dl.flatMap (secText (delimOf a space)) ∧ ∀ (R : Out (Exc U) (St ω U) Unit) (k : St ω U → Prop), k { s with ext := y } →
        if s.defaults = [] then k s else WriteSectionIs W a.conf fp a.dflt s.defaults (delimOf a space) false s R k := by
      by_cases h : s.defaults = []
      · refine ⟨s.ext, by simp [dl, h], fun R k hk => ?_⟩
        rw [if_pos h]; exact hk
      · obtain ⟨y, h1, h2⟩ := write_section hw (a.dflt, s.defaults) s (H.dflt h) H.defaults.2 hi
        refine ⟨y, by simp [dl, h, h1], fun R k hk => ?_⟩
        rw [if_neg h]; exact h2 R k hk
    obtain ⟨y, h1, h2⟩ := first
    obtain ⟨x, h3, h4⟩ := write_sections hw s.sections { s with ext := y } H.sections hi
    refine ⟨x, ?_, by rw [h3]; dsimp only; rw [h1, List.append_assoc]⟩
    symm; rw [← write_iff]
    unfold WriteIs
    rw [show a.conf.delims = d :: ds from hds]
    dsimp only
    rw [hdel, hun]
    exact h2 _ _ (h4 _ _ rfl)
  obtain ⟨x, h1, h2⟩ := hwr
  refine ⟨x, _, h1, h2, fun source s0 e1 e2 e3 e4 => ?_⟩
  -- the defaults
  have part1 : ∃ lines e st' s', (∀ r, linesOf (dl.flatMap (secText (delimOf a space)) ++ r) = lines ++ linesOf r) ∧ Raws s.defaults e ∧ Reads W a.conf (.str source) {} s0 lines st' s' ∧ Like s0 s' ∧
      st'.errors = [] ∧ (∀ n ∈ s.sections.map (·.1), ∀ k, .opt n k ∉ st'.added) ∧ s'.sections = [] ∧ s'.defaults = e := by
    by_cases h : s.defaults = []
    · exact ⟨[], [], {}, s0, fun r => by simp [dl, h], h ▸ .nil, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, by simp, e1, e2⟩
    · obtain ⟨lines, e, st', s', a1, a2, a3, a4, a5, a6, a7⟩ := read_section (W := W) hf H.named (.str source) {} s0 (a.dflt, s.defaults) (H.dflt h) H.defaults e4
        (by rw [if_pos rfl]; exact ⟨by rw [e1]; rfl, e2⟩) (by simp)
      rw [if_pos rfl] at a7
      refine ⟨lines, e, st', s', fun r => by simp only [dl, if_neg h, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact a1 r, a2, a3, a4, a5, fun n hn k m => ?_, a7.1.trans e1, a7.2⟩
      rcases a6 _ m with m | m | ⟨k', m⟩
      · simp at m
      · cases m
      · cases m; exact hnd.1 hn
  obtain ⟨l1, e, st1, s1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := part1
  obtain ⟨l2, m, st2, s2, b1, b2, b3, b4, b5, b6, b7⟩ := read_sections (W := W) hf H.named (.str source) s.sections st1 s1 H.sections (like_getters a4 e4) (by rw [a7]; exact hnd.2) hnd.1 a6
  rw [a7, List.nil_append] at b6
  have hlines : linesOf (dl.flatMap (secText (delimOf a space)) ++ s.sections.flatMap (secText (delimOf a space))) = l1 ++ l2 := by
    have := b1 []
    rw [List.append_nil] at this
    rw [a1, this]; simp [linesOf]
  have hint : s2.interp ≠ .user := by rw [b4.interp, a4.interp]; exact e3
  have hd2 : s2.defaults = e := b7.trans a8
  refine ⟨{ s2 with defaults := s.defaults, sections := s.sections }, ?_, rfl, rfl⟩
  symm
  have hr : readString W a.conf (dl.flatMap (secText (delimOf a space)) ++ s.sections.flatMap (secText (delimOf a space))) (.str source) s0 =
      read W a.conf nextStr (l1 ++ l2) (.str source) ((l1 ++ l2).length + 1) s0 := by
    unfold readString; rw [hlines]
    symm; rw [← file_iff]; unfold FileIs; rw [if_neg (by simp)]
  rw [hr, ← read_iff]
  refine ⟨(.ok (), s2), ?_, ?_⟩
  · rw [inner_iff, (reads_inner W a.conf (.str source) (l1 ++ l2) {} s0 _ [] s2 (Nat.lt_succ_self _)).2 ⟨st2, (reads_append ..).2 ⟨_, _, a3, b3⟩, by rw [b5, a5]⟩, then_ok, raiseAll_iff]
    exact ((raiseAllLaw_proven ω U F I W s2 1).1).symm
  · unfold JoinIs
    dsimp only
    rw [hd2]
    refine join_options a2 [] s2 ?_ ?_ ?_ hint ?_
    · exact hd2
    · show ({ s2 with defaults := e } : St ω U) = s2; rw [← hd2]
    · rw [raws_keys a2]; simpa using H.defaults.1
    · rw [b6]
      refine join_sections b2 [] (withDict .dflt ([] ++ s.defaults) s2) b6 (by rw [secs_keys b2]; simpa using hnd.2) (fun q hq => (H.sections q hq).2.1) hint ?_
      rfl

/-! ### The contents for the default arguments -/

theorem cut_none : ∀ (b : Bool) (s : PStr), cutInline [] b s = s := by
  intro b s; induction s generalizing b with
  | nil => rfl
  | cons c s ih => simp [cutInline, begins, ih]
theorem isIn_mem (c : Nat) : ∀ s : PStr, isIn [c] s = true → c ∈ s
  | [], h => by simp [isIn] at h
  | x :: s, h => by
    simp only [isIn, List.isPrefixOf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · simp [h.1]
    · simp [isIn_mem c s h]
theorem delim_head (t : PStr) (h : ∀ c ∈ t.head?, c ≠ 61 ∧ c ≠ 58) : delimAt [cs "=", cs ":"] t = false := by
  cases t with
  | nil => decide
  | cons c t => have := h c (by simp); simp [delimAt, alts, cs, List.isPrefixOf]; exact ⟨fun e => this.1 e.symm, fun e => this.2 e.symm⟩
/-- For the default arguments of the constructor: every name without `=`, `:`, a newline and white space at its ends, which does not begin with `#`, `;` or `[` and
is as `optionxform` leaves it, and every value of one line without white space at its ends. -/
def PlainLaw : Prop := ∀ (U : Type) (f : PStr → PStr) (key v : PStr), key ≠ [] → trim key = key → 10 ∉ key → 61 ∉ key → 58 ∉ key → (∀ c ∈ key.head?, c ≠ 35 ∧ c ≠ 59 ∧ c ≠ 91) → f key = key →
  trim v = v → 10 ∉ v → 13 ∉ v → OptionOk ({} : Args U) true f (key, .str v)
theorem plainLaw_proven : PlainLaw := by
  intro U f key v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨c, o, rfl⟩ := List.exists_cons_of_ne_nil h1
  have hc := h6 c (by simp)
  have hdel : delimOf ({} : Args U) true = [32, 61, 32] := rfl
  have hends := trim_ends _ h2
  -- the line that is left
  obtain ⟨t, hL, ht⟩ : ∃ t, trim ((c :: o) ++ delimOf ({} : Args U) true ++ v) = (c :: o) ++ [32] ++ 61 :: t ∧ lstrip t = v ∧ 10 ∉ t := by
    rw [hdel]
    by_cases e : v = []
    · subst e
      refine ⟨[], ?_, rfl, by simp⟩
      have : (c :: o) ++ [32, 61, 32] ++ ([] : PStr) = [] ++ ((c :: o) ++ [32] ++ [61]) ++ [32] := by simp
      rw [this]
      symm; rw [← trimmed_iff]
      exact ⟨[], [32], rfl, by intro x m; simp at m; subst m; decide, by simpa using hends.1, by intro x m; rw [List.getLast?_concat] at m; cases m; decide⟩
    · refine ⟨32 :: v, ?_, ?_, by simp only [List.mem_cons, not_or]; exact ⟨by decide, h9⟩⟩
      · symm; rw [← trimmed_iff]
        refine ⟨[], [], by simp, by simp, by simpa using hends.1, ?_⟩
        intro x m
        refine (trim_ends v h8).2 x ?_
        have e2 : (c :: o) ++ [32] ++ 61 :: 32 :: v = ((c :: o) ++ [32, 61, 32]) ++ v := by simp
        rw [e2, List.getLast?_append] at m
        cases q : v.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.1 q) e
        | some y => rw [q] at m; exact m
      · unfold lstrip
        obtain ⟨x, v', rfl⟩ := List.exists_cons_of_ne_nil e
        have := (trim_ends _ h8).1 x (by simp)
        have s32 : isS 32 = true := by decide
        rw [List.dropWhile_cons, s32]; simp [List.dropWhile_cons, this]
  have hmem : 10 ∉ (c :: o) ++ [32] ++ 61 :: t := by
    intro m; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with (m | m) | m | m
    · exact h3 (by simpa using m)
    · cases m
    · cases m
    · exact ht.2 m
  have nohead : ∀ x : PStr, sectMatch (c :: x) = none := by
    intro x
    cases q : sectMatch (c :: x) with
    | none => rfl
    | some h => obtain ⟨_, _, ⟨r, e⟩, _⟩ := (sect_law _ _).1 q; simp at e; exact absurd e.1 hc.2.2
  have hkey : KeyOk ({} : Args U) f (c :: o) := by
    refine ⟨h1, rstrip_of_trim _ h2, h3, h7, nohead o, ?_⟩
    rw [List.find?_eq_none]
    intro d hd hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact h4 (isIn_mem 61 _ hi)
    · exact h5 (isIn_mem 58 _ hi)
  have kept : Kept ({} : Args U) (trim ((c :: o) ++ delimOf ({} : Args U) true ++ v)) := by
    refine ⟨by rw [hL]; simp, by rw [hL]; exact hmem, ?_, ?_, cut_none ..⟩
    · have := trimmed_trim ((c :: o) ++ delimOf ({} : Args U) true ++ v)
      obtain ⟨_, _, _, _, x, y⟩ := this
      exact ((trimmed_iff _ _).1 ⟨[], [], by simp, by simp, x, y⟩).symm
    · rw [hL]; simp [begins, cs, List.isPrefixOf]; exact ⟨fun e => hc.1 e.symm, fun e => hc.2.1 e.symm⟩
  have hopt : IsOption ({} : Args U).delims (trim ((c :: o) ++ delimOf ({} : Args U) true ++ v)) (c :: o) [61] v := by
    rw [hL]
    refine ⟨[32], 61 :: t, rfl, by intro x m; simp at m; subst m; decide, by simp [delimAt, alts, cs, List.isPrefixOf], by simp [firstDelim, alts, cs, List.isPrefixOf], ht.1.symm, rstrip_of_trim _ h2, ?_, ?_⟩
    · intro i hi
      refine delim_head _ fun x hx => ?_
      rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_lt hi)] at hx
      have hne : (c :: o).drop i ≠ [] := by intro e; have := congrArg List.length e; simp at this hi; omega
      obtain ⟨y, z, hy⟩ := List.exists_cons_of_ne_nil hne
      rw [hy] at hx; simp at hx; subst hx
      have : y ∈ c :: o := List.mem_of_mem_drop (by rw [hy]; simp)
      exact ⟨fun e => h4 (e ▸ this), fun e => h5 (e ▸ this)⟩
    · intro g' t' e hw hl
      exfalso
      simp only [List.append_assoc, List.append_cancel_left_eq] at e
      cases g' with
      | nil => simp at hl
      | cons x g' => cases g' with
        | nil => simp at hl
        | cons y g' =>
          simp at e
          have := hw y (by simp)
          rw [← e.2.1] at this; revert this; decide
  have := OptionOk.value (a := ({} : Args U)) (space := true) (f := f) (c :: o) v [61] [] hkey kept (by rw [hL]; exact nohead _) hopt (by rw [hdel]; decide) h9 h8 (by simp)
    (by simpa using h10) (by simpa [List.intercalate] using rstrip_of_trim v h8)
  simpa [List.intercalate] using this
end PyLean.CoreLibs.ConfigMod
