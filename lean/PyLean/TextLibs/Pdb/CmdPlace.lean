import PyLean.TextLibs.Pdb.CmdText

/-! The laws of the places that `break` takes: lookupmodule, defaultFile, lineinfo, checkline, do_break, do_tbreak -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W BP Num num numE bnd dget dset ddel canonic getByNumber strip)

/-! ### lookupmodule -/
/-- From d, at most k links lead to e, which is no link. -/
inductive Leads (link : T → Option T) : Nat → T → T → Prop
  | stop {k d} : link d = none → Leads link k d d
  | step {k d d' e} : link d = some d' → Leads link k d' e → Leads link (k + 1) d e
theorem follow_leads {link : T → Option T} {k d e} (h : Leads link k d e) : follow link k d = e := by
  induction h with
  | @stop k d h => cases k <;> simp [follow, h]
  | step h _ ih => simp only [follow, h, ih]
instance (name : T) : Decidable (∃ a, name = a ++ cs ".py") := decidable_of_iff ((cs ".py").isSuffixOf name = true) (by rw [List.isSuffixOf_iff_suffix]; exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩)
/-- The name of the file: a name that ends in '.py' as it is; another with '/' for each '.', and '.py' behind it -/
def fileName (name : T) : T := if ∃ a, name = a ++ cs ".py" then name else name.map (fun c => if c = 46 then 47 else c) ++ cs ".py"
/-- The first directory of sys.path, at the end of its links, that has the file -/
def LookupLaw (p : Env → Nat → T → Option T) : Prop := ∀ env n name,
  let file := fileName name
  (file.head? = some 47 → (env.exists_ file = true → p env n name = some file) ∧ (env.exists_ file = false → p env n name = none)) ∧
  (file.head? ≠ some 47 →
    (∀ as d bs e, env.path = as ++ d :: bs → (∀ a ∈ as, ∃ e, Leads env.link n a e ∧ env.exists_ (PyLean.TextLibs.Path.glue e file) = false) →
      Leads env.link n d e → env.exists_ (PyLean.TextLibs.Path.glue e file) = true → p env n name = some (PyLean.TextLibs.Path.glue e file)) ∧
    ((∀ a ∈ env.path, ∃ e, Leads env.link n a e ∧ env.exists_ (PyLean.TextLibs.Path.glue e file) = false) → p env n name = none))
theorem lookup_eq (env : Env) (n : Nat) (name : T) : lookup env n name = if (fileName name).head? = some 47 then (if env.exists_ (fileName name) = true then some (fileName name) else none) else firstFound env n (fileName name) env.path := by
  have e : fileName name = if (cs ".py").isSuffixOf name = true then name else name.map (fun c => if c = 46 then 47 else c) ++ cs ".py" := by
    unfold fileName
    by_cases h : ∃ a, name = a ++ cs ".py"
    · rw [if_pos h, if_pos (List.isSuffixOf_iff_suffix.2 (h.elim fun a h => ⟨a, h.symm⟩))]
    · rw [if_neg h, if_neg fun h' => h ((List.isSuffixOf_iff_suffix.1 h').elim fun a h => ⟨a, h.symm⟩)]
  rw [e]; rfl
theorem firstFound_skip {env : Env} {n : Nat} {file : T} : ∀ {as : List T} (r : List T), (∀ a ∈ as, ∃ e, Leads env.link n a e ∧ env.exists_ (PyLean.TextLibs.Path.glue e file) = false) → firstFound env n file (as ++ r) = firstFound env n file r
  | [], _, _ => rfl
  | a :: as, r, h => by
    obtain ⟨e, h1, h2⟩ := h a (List.mem_cons_self ..)
    rw [← firstFound_skip r fun x hx => h x (List.mem_cons_of_mem _ hx)]
    show (if env.exists_ _ = true then _ else _) = _
    rw [follow_leads h1, h2]; rfl
theorem lookup_proven : LookupLaw lookup := fun env n name => by
  refine ⟨fun h => ⟨fun h' => ?_, fun h' => ?_⟩, fun h => ⟨fun as d bs e h1 h2 h3 h4 => ?_, fun h1 => ?_⟩⟩
  · rw [lookup_eq, if_pos h, if_pos h']
  · rw [lookup_eq, if_pos h, if_neg (by simp [h'])]
  · rw [lookup_eq, if_neg h, h1, firstFound_skip _ h2]; unfold firstFound; simp only [follow_leads h3, h4, if_true]
  · rw [lookup_eq, if_neg h, ← List.append_nil env.path, firstFound_skip _ h1]; rfl

/-! ### defaultFile, lineinfo, checkline -/
def DefaultLaw (p : C T) : Prop := ∀ s, (s.cur = none → p s = (.error (err "AttributeError" (cs "'NoneType' object has no attribute 'f_code'")), s)) ∧
  ∀ f, s.cur = some f → ((s.w.fr f).code.file = cs "<string>" → s.main ≠ [] → p s = (.ok s.main, s)) ∧
    ((s.w.fr f).code.file ≠ cs "<string>" ∨ s.main = [] → p s = (.ok (s.w.fr f).code.file, s))
theorem default_proven : DefaultLaw defaultFile := fun s => by
  refine ⟨fun h => ?_, fun f h => ⟨fun h1 h2 => ?_, fun h1 => ?_⟩⟩
  · have : err "AttributeError" (cs "'NoneType' object has no attribute 'f_code'") = noneAttr "f_code" := by decide +kernel
    rw [this]; simp only [defaultFile, h]
  · simp only [defaultFile, h, if_pos (And.intro h1 h2)]
  · simp only [defaultFile, h]; rw [if_neg (by rintro ⟨a, b⟩; exact h1.elim (· a) b)]
theorem default_only {p : C T} (L : DefaultLaw p) : p = defaultFile := by
  funext s
  cases h : s.cur with
  | none => rw [(L s).1 h, (default_proven s).1 h]
  | some f =>
    by_cases c : (s.w.fr f).code.file = cs "<string>" ∧ s.main ≠ []
    · rw [((L s).2 f h).1 c.1 c.2, ((default_proven s).2 f h).1 c.1 c.2]
    · have c : (s.w.fr f).code.file ≠ cs "<string>" ∨ s.main = [] := by
        by_cases a : (s.w.fr f).code.file = cs "<string>"
        · exact .inr (Classical.byContradiction fun b => c ⟨a, b⟩)
        · exact .inl a
      rw [((L s).2 f h).2 c, ((default_proven s).2 f h).2 c]

/-- The word in the identifier: all of it when it has no quote; what is between its two quotes; none with another number of quotes -/
def quotedId (t : T) : Option T := match splitC 39 t with | [a] => some (strip a) | [_, b, _] => some (strip b) | _ => none
theorem quotedId_plain {t : T} (h : 39 ∉ t) : quotedId t = some (strip t) := by
  have : splitC 39 t = [t] := splitC_iff.2 ⟨by simp, rfl, by simpa using h⟩
  simp only [quotedId, this]
theorem quotedId_quoted {a b c : T} (h1 : 39 ∉ a) (h2 : 39 ∉ b) (h3 : 39 ∉ c) : quotedId (a ++ 39 :: (b ++ 39 :: c)) = some (strip b) := by
  have : splitC 39 (a ++ 39 :: (b ++ 39 :: c)) = [a, b, c] := splitC_iff.2 ⟨by simp, rfl, by simp [h1, h2, h3]⟩
  simp only [quotedId, this]
/-- The parts between the dots, without a 'self' at their head -/
def idParts (id : T) : List T := match splitC 46 id with | [] => [] | a :: r => if a = cs "self" then r else a :: r
/-- `lineinfo`. In the plain case the file is the default one; with a module it is the one that lookupmodule finds, and the parts behind the second are not read. The default file is asked for in each case. -/
def LineinfoLaw (p : Env → Nat → T → C (Option (T × T × Int))) : Prop := ∀ env n t s,
  (quotedId t = none ∨ quotedId t = some [] → p env n t s = (.ok none, s)) ∧
  ∀ id, quotedId t = some id → id ≠ [] →
    (idParts id = [] → p env n t s = (.ok none, s)) ∧
    ∀ i r, idParts id = i :: r →
      (∀ e, defaultFile s = (.error e, s) → p env n t s = (.error e, s)) ∧
      ∀ f, defaultFile s = (.ok f, s) →
        (r = [] → p env n t s = (findFunction env.io i (canonic f s.w).1, { s with w := (canonic f s.w).2 })) ∧
        ∀ m q, r = m :: q → (lookup env n i = none → p env n t s = (.ok none, s)) ∧
          ∀ g, lookup env n i = some g → p env n t s = (findFunction env.io m (canonic g s.w).1, { s with w := (canonic g s.w).2 })
theorem default_same (s : P) : (defaultFile s).2 = s := by unfold defaultFile; split <;> rfl
theorem parts_eq (id : T) : (if (splitC 46 id).head? = some (cs "self") then (splitC 46 id).tail else splitC 46 id) = idParts id := by
  unfold idParts
  cases splitC 46 id with
  | nil => rfl
  | cons a r => simp
theorem lineinfo_eq (env : Env) (n : Nat) (t : T) (s : P) : lineinfo env n t s = match quotedId t with
    | none | some [] => (.ok none, s)
    | some id => match idParts id with
      | [] => (.ok none, s)
      | i :: r => match defaultFile s with
        | (.error e, s) => (.error e, s)
        | (.ok f, s) => match r with
          | [] => (findFunction env.io i (canonic f s.w).1, { s with w := (canonic f s.w).2 })
          | m :: _ => match lookup env n i with
            | none => (.ok none, s)
            | some g => (findFunction env.io m (canonic g s.w).1, { s with w := (canonic g s.w).2 }) := by
  have fin : ∀ (i f : T) (s : P), (do let file ← bd1 (canonic f); lift (findFunction env.io i file) : C (Option (T × T × Int))) s = (findFunction env.io i (canonic f s.w).1, { s with w := (canonic f s.w).2 }) := by
    intro i f s; simp only [bind_eq, bd1]; cases findFunction env.io i (canonic f s.w).1 <;> rfl
  unfold lineinfo
  change (match quotedId t with | none | some [] => (pure none : C _) | some id => _) s = _
  cases quotedId t with
  | none => rfl
  | some id =>
    cases id with
    | nil => rfl
    | cons c id =>
      simp only [parts_eq]
      cases hp : idParts (c :: id) with
      | nil => rfl
      | cons i r =>
        simp only [reduceCtorEq, if_false, bind_eq]
        cases hd : defaultFile s with
        | mk a s' =>
          cases a with
          | error e => rfl
          | ok f =>
            cases r with
            | nil => exact fin i f s'
            | cons m q =>
              cases hl : lookup env n i with
              | none => simp only [hl]; rfl
              | some g => simp only [hl]; exact fin m g s'
theorem lineinfo_proven : LineinfoLaw lineinfo := fun env n t s => by
  refine ⟨fun h => ?_, fun id h h' => ⟨fun h1 => ?_, fun i r h1 => ⟨fun e h2 => ?_, fun f h2 => ⟨fun h3 => ?_, fun m q h3 => ⟨fun h4 => ?_, fun g h4 => ?_⟩⟩⟩⟩⟩
  · rcases h with h | h <;> simp only [lineinfo_eq, h]
  all_goals (cases id with | nil => exact absurd rfl h' | cons c id => ?_)
  · simp only [lineinfo_eq, h, h1]
  · simp only [lineinfo_eq, h, h1, h2]
  · subst h3; simp only [lineinfo_eq, h, h1, h2]
  · subst h3; simp only [lineinfo_eq, h, h1, h2, h4]
  · subst h3; simp only [lineinfo_eq, h, h1, h2, h4]
theorem lineinfo_only {p : Env → Nat → T → C (Option (T × T × Int))} (L : LineinfoLaw p) : p = lineinfo := by
  funext env n t s
  have l := L env n t s; have m := lineinfo_proven env n t s
  by_cases h : quotedId t = none ∨ quotedId t = some []
  · rw [l.1 h, m.1 h]
  · cases hq : quotedId t with
    | none => exact absurd (.inl hq) h
    | some id =>
      have hi : id ≠ [] := fun e => h (.inr (e ▸ hq))
      cases h1 : idParts id with
      | nil => rw [(l.2 id hq hi).1 h1, (m.2 id hq hi).1 h1]
      | cons i r =>
        have l := (l.2 id hq hi).2 i r h1; have m := (m.2 id hq hi).2 i r h1
        have hs := default_same s
        cases hd : defaultFile s with
        | mk a s' =>
          rw [hd] at hs; cases hs
          cases a with
          | error e => rw [l.1 e hd, m.1 e hd]
          | ok f => cases r with
            | nil => rw [(l.2 f hd).1 rfl, (m.2 f hd).1 rfl]
            | cons x q => cases hl : lookup env n i with
              | none => rw [((l.2 f hd).2 x q rfl).1 hl, ((m.2 f hd).2 x q rfl).1 hl]
              | some g => rw [((l.2 f hd).2 x q rfl).2 g hl, ((m.2 f hd).2 x q rfl).2 g hl]

theorem colon : cs ":" = [58] := by decide +kernel
/-- The globals that linecache gets -/
def globalsOr (env : Env) (s : P) : Option Nat → Option Nat | some g => some g | none => s.cur.map env.globals
/-- `checkline`, with module_globals left out or None (none), or a dict. `line` is the line of that number, counted from 1, among those that linecache has for the file with these globals; without a frame None is given to it. -/
def Blank (l : T) : Prop := l = [] ∨ (∃ r, l = cs "#" ++ r) ∨ (∃ r, l = cs "\"\"\"" ++ r) ∨ ∃ r, l = cs "'''" ++ r
def ChecklineLaw (p : Env → T → Int → Option Nat → C Int) : Prop := ∀ env f (l : Int) g s,
  let lines := env.lines f (globalsOr env s g)
  ((l < 1 ∨ lines.length < l ∨ (∃ k : Nat, l = k + 1 ∧ lines[k]? = some [])) → p env f l g s = (.ok 0, say (cs "End of file") s)) ∧
  ∀ (k : Nat) x, l = k + 1 → lines[k]? = some x → x ≠ [] → (Blank (strip x) → p env f l g s = (.ok 0, complain (cs "Blank or comment") s)) ∧ (¬Blank (strip x) → p env f l g s = (.ok l, s))
theorem take3 {l : T} {a b c : Nat} : l.take 3 = [a, b, c] ↔ ∃ r, l = [a, b, c] ++ r := by
  constructor
  · intro h; exact ⟨l.drop 3, by rw [← h, List.take_append_drop]⟩
  · rintro ⟨r, h⟩; rw [h]; rfl
theorem blank_iff (l : T) : (l = [] ∨ l.head? = some 35 ∨ l.take 3 = [34, 34, 34] ∨ l.take 3 = [39, 39, 39]) ↔ Blank l := by
  have h1 : cs "#" = [35] := by decide +kernel
  have h2 : cs "\"\"\"" = [34, 34, 34] := by decide +kernel
  have h3 : cs "'''" = [39, 39, 39] := by decide +kernel
  unfold Blank; rw [take3, take3, h1, h2, h3]
  have : l.head? = some 35 ↔ ∃ r, l = [35] ++ r := by
    cases l with
    | nil => simp
    | cons a r => simp
  rw [this]
theorem checkline_eq (env : Env) (f : T) (l : Int) (g : Option Nat) (s : P) : checkline env f l g s =
    let x := lineAt (env.lines f (globalsOr env s g)) l
    if x = [] then (.ok 0, say (cs "End of file") s) else
    if strip x = [] ∨ (strip x).head? = some 35 ∨ (strip x).take 3 = [34, 34, 34] ∨ (strip x).take 3 = [39, 39, 39] then (.ok 0, complain (cs "Blank or comment") s) else (.ok l, s) := by
  have : checkline env f l g s = (do
      let line := lineAt (env.lines f (globalsOr env s g)) l
      if line = [] then message (cs "End of file"); return 0
      let line := strip line
      if line = [] ∨ line.head? = some 35 ∨ line.take 3 = [34, 34, 34] ∨ line.take 3 = [39, 39, 39] then error (cs "Blank or comment"); return 0
      return l : C Int) s := by cases g <;> rfl
  rw [this]
  generalize lineAt (env.lines f (globalsOr env s g)) l = x
  by_cases h : x = []
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]
    by_cases h' : strip x = [] ∨ (strip x).head? = some 35 ∨ (strip x).take 3 = [34, 34, 34] ∨ (strip x).take 3 = [39, 39, 39]
    · rw [if_pos h', if_pos h']; simp only [bind_eq, error_eq, pure_eq]
    · rw [if_neg h', if_neg h']; rfl
theorem checkline_proven : ChecklineLaw checkline := fun env f l g s => by
  refine ⟨fun h => ?_, fun k x h1 h2 h3 => ?_⟩
  · rw [checkline_eq]
    simp only
    rw [if_pos]
    unfold lineAt
    split
    · rename_i h'
      rcases h with h | h | ⟨k, h, h2⟩
      · omega
      · omega
      · have : l.toNat - 1 = k := by omega
        rw [this, List.getD_eq_getElem?_getD, h2]; rfl
    · rfl
  · have hk := (List.getElem?_eq_some_iff.1 h2).1
    have e : lineAt (env.lines f (globalsOr env s g)) l = x := by
      unfold lineAt; rw [if_pos (by omega), show l.toNat - 1 = k by omega, List.getD_eq_getElem?_getD, h2]; rfl
    rw [checkline_eq, e]
    exact ⟨fun h => by simp only [if_neg h3]; rw [if_pos ((blank_iff _).2 h)], fun h => by simp only [if_neg h3]; rw [if_neg fun h' => h ((blank_iff _).1 h')]⟩
theorem checkline_only {p : Env → T → Int → Option Nat → C Int} (L : ChecklineLaw p) : p = checkline := by
  funext env f l g s
  have a := L env f l g s; have b := checkline_proven env f l g s
  simp only at a b
  generalize env.lines f (globalsOr env s g) = ls at a b
  by_cases h : l < 1 ∨ ls.length < l ∨ ∃ k : Nat, l = k + 1 ∧ ls[k]? = some []
  · rw [a.1 h, b.1 h]
  · have hl : l = ((l.toNat - 1 : Nat) : Int) + 1 := by omega
    have hk : l.toNat - 1 < ls.length := by omega
    have hx := List.getElem?_eq_getElem hk
    have hn : ls[l.toNat - 1] ≠ [] := fun e => h (.inr (.inr ⟨_, hl, by rw [hx, e]⟩))
    by_cases hb : Blank (strip ls[l.toNat - 1])
    · rw [(a.2 _ _ hl hx hn).1 hb, (b.2 _ _ hl hx hn).1 hb]
    · rw [(a.2 _ _ hl hx hn).2 hb, (b.2 _ _ hl hx hn).2 hb]

/-! ### do_break -/
/-- What a value stands for: a function, with its code object and its globals; a method stands for its `__func__`, which has them. One step only: a `__func__` of the `__func__` is not read. -/
inductive FuncOf : Obj → CodeO → Nat → Prop
  | func {c g} : FuncOf (.mk .no (.has c) (.has g)) c g
  | method {f c g a b} : FuncOf (.mk (.has (.mk f (.has c) (.has g))) a b) c g
theorem plain_iff {o : Obj} {x} : plain o = some x ↔ ∃ f c g, o = .mk f (.has c) (.has g) ∧ x = (c.code.name, ffel c.code, c.file, g) := by
  constructor
  · intro h; unfold plain at h; split at h
    · cases h; exact ⟨_, _, _, rfl, rfl⟩
    · cases h
  · rintro ⟨f, c, g, rfl, rfl⟩; rfl
theorem ofObj_iff {o : Obj} {x} : ofObj o = some x ↔ ∃ c g, FuncOf o c g ∧ x = (c.code.name, ffel c.code, c.file, g) := by
  constructor
  · intro h; unfold ofObj at h; split at h
    · obtain ⟨f, c, g, rfl, e⟩ := plain_iff.1 h; exact ⟨c, g, .method, e⟩
    · obtain ⟨f, c, g, e, e'⟩ := plain_iff.1 h; cases e; exact ⟨c, g, .func, e'⟩
    · cases h
  · rintro ⟨c, g, h, rfl⟩; cases h <;> rfl
/-- The part of do_break before the comma: the file, the line, the name of the function and the globals. An empty file stands for the default one. -/
def PlaceLaw (p : Env → Nat → T → C (Option Place)) : Prop := ∀ env n a s,
  (∀ f l, a = f ++ cs ":" ++ l → 58 ∉ l →
    (lookup env n (rstrip f) = none → p env n a s = (.ok none, complain (quoted (rstrip f) ++ cs " not found from sys.path") s)) ∧
    ∀ file, lookup env n (rstrip f) = some file →
      (int (lstrip l) = none → p env n a s = (.ok none, complain (cs "Bad lineno: " ++ lstrip l) s)) ∧
      ∀ k, int (lstrip l) = some k → p env n a s = (.ok (some ⟨file, k, none, none⟩), s)) ∧
  (58 ∉ a → (∀ k, int a = some k → p env n a s = (.ok (some ⟨[], k, none, none⟩), s)) ∧
    (int a = none →
      let known (c : CodeO) (g : Nat) := ∃ f o, s.cur = some f ∧ env.eval a f = some o ∧ FuncOf o c g
      (∀ c g, known c g → p env n a s = (.ok (some ⟨c.file, ffel c.code, some c.code.name, some g⟩), s)) ∧
      ((∀ c g, ¬known c g) → ∀ r s', lineinfo env n a s = (r, s') →
        (∀ e, r = .error e → p env n a s = (.error e, s')) ∧
        (∀ f l, r = .ok none ∨ r = .ok (some ([], f, l)) → p env n a s = (.ok none, complain (cs "The specified object " ++ quoted a ++ cs " is not a function or was not found along sys.path.") s')) ∧
        ∀ name f l, r = .ok (some (name, f, l)) → name ≠ [] → p env n a s = (.ok (some ⟨f, l, some name, none⟩), s'))))
theorem place_colon {env : Env} {n : Nat} {f l : T} {s : P} (h : 58 ∉ l) : place env n (f ++ cs ":" ++ l) s = match lookup env n (rstrip f) with
    | none => (.ok none, complain (quoted (rstrip f) ++ cs " not found from sys.path") s)
    | some file => match int (lstrip l) with
      | none => (.ok none, complain (cs "Bad lineno: " ++ lstrip l) s)
      | some k => (.ok (some ⟨file, k, none, none⟩), s) := by
  have e : cutR 58 (f ++ cs ":" ++ l) = some (f, l) := cutR_iff.2 ⟨by rw [colon]; simp, h⟩
  unfold place; simp only [e]
  cases lookup env n (rstrip f) with
  | none => simp only [bind_eq, error_eq, pure_eq]
  | some file => cases int (lstrip l) with
    | none => simp only [bind_eq, error_eq, pure_eq]
    | some k => rfl
theorem place_plain {env : Env} {n : Nat} {a : T} {s : P} (h : 58 ∉ a) : place env n a s = match int a with
    | some l => (.ok (some ⟨[], l, none, none⟩), s)
    | none => match (s.cur.bind (env.eval a)).bind ofObj with
      | some (name, l, file, g) => (.ok (some ⟨file, l, some name, some g⟩), s)
      | none => match lineinfo env n a s with
        | (.error e, s) => (.error e, s)
        | (.ok none, s) | (.ok (some ([], _)), s) => (.ok none, complain (cs "The specified object " ++ quoted a ++ cs " is not a function or was not found along sys.path.") s)
        | (.ok (some (c :: r, file, l)), s) => (.ok (some ⟨file, l, some (c :: r), none⟩), s) := by
  unfold place; simp only [cutR_none.2 h]
  cases int a with
  | some l => rfl
  | none =>
    simp only [bind_eq, get_eq]
    cases (s.cur.bind (env.eval a)).bind ofObj with
    | some x => rfl
    | none =>
      simp only [bind_eq]
      cases lineinfo env n a s with
      | mk r s' => cases r with
        | error e => rfl
        | ok r => match r with
          | none => simp only [bind_eq, error_eq, pure_eq]
          | some ([], _) => simp only [bind_eq, error_eq, pure_eq]
          | some (c :: r, file, l) => rfl
theorem known_iff {env : Env} {a : T} {s : P} {x} : (s.cur.bind (env.eval a)).bind ofObj = some x ↔ ∃ c g, (∃ f o, s.cur = some f ∧ env.eval a f = some o ∧ FuncOf o c g) ∧ x = (c.code.name, ffel c.code, c.file, g) := by
  constructor
  · intro h
    obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨f, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨c, g, h5, h6⟩ := ofObj_iff.1 h2
    exact ⟨c, g, ⟨f, o, h3, h4, h5⟩, h6⟩
  · rintro ⟨c, g, ⟨f, o, h3, h4, h5⟩, h6⟩
    rw [h3, Option.bind_some, h4, Option.bind_some]; exact ofObj_iff.2 ⟨c, g, h5, h6⟩
theorem place_proven : PlaceLaw place := fun env n a s => by
  refine ⟨fun f l h h' => ⟨fun h1 => ?_, fun file h1 => ⟨fun h2 => ?_, fun k h2 => ?_⟩⟩, fun h => ⟨fun k h1 => ?_, fun h1 => ⟨fun c g h2 => ?_, fun h2 r s' h3 => ⟨fun e h4 => ?_, fun f l h4 => ?_, fun name f l h4 h5 => ?_⟩⟩⟩⟩
  · rw [h, place_colon h', h1]
  · rw [h, place_colon h', h1]; simp only [h2]
  · rw [h, place_colon h', h1]; simp only [h2]
  · rw [place_plain h, h1]
  · rw [place_plain h, h1]; simp only [known_iff.2 ⟨c, g, h2, rfl⟩]
  all_goals
    have hn : (s.cur.bind (env.eval a)).bind ofObj = none := Option.eq_none_iff_forall_ne_some.2 fun x hx => by
      obtain ⟨c, g, h, _⟩ := known_iff.1 hx; exact h2 c g h
    rw [place_plain h, h1]; simp only [hn, h3]
  · rw [h4]
  · rcases h4 with h4 | h4 <;> rw [h4]
  · rw [h4]; cases name with
    | nil => exact absurd rfl h5
    | cons c r => rfl
theorem place_only {p : Env → Nat → T → C (Option Place)} (L : PlaceLaw p) : p = place := by
  funext env n a s
  have l := L env n a s; have m := place_proven env n a s
  by_cases h : 58 ∈ a
  · cases hc : cutR 58 a with
    | none => exact absurd h (cutR_none.1 hc)
    | some x =>
      obtain ⟨e, h'⟩ := cutR_iff.1 (show cutR 58 a = some (x.1, x.2) from hc)
      have e : a = x.1 ++ cs ":" ++ x.2 := by rw [e, colon]; simp
      have l := l.1 _ _ e h'; have m := m.1 _ _ e h'
      cases h1 : lookup env n (rstrip x.1) with
      | none => rw [l.1 h1, m.1 h1]
      | some file => cases h2 : int (lstrip x.2) with
        | none => rw [(l.2 _ h1).1 h2, (m.2 _ h1).1 h2]
        | some k => rw [(l.2 _ h1).2 k h2, (m.2 _ h1).2 k h2]
  · have l := l.2 h; have m := m.2 h
    cases h1 : int a with
    | some k => rw [l.1 k h1, m.1 k h1]
    | none =>
      have l := l.2 h1; have m := m.2 h1
      by_cases hk : ∃ c g, ∃ f o, s.cur = some f ∧ env.eval a f = some o ∧ FuncOf o c g
      · obtain ⟨c, g, hk⟩ := hk; rw [l.1 c g hk, m.1 c g hk]
      · have hk : ∀ c g, ¬∃ f o, s.cur = some f ∧ env.eval a f = some o ∧ FuncOf o c g := fun c g h => hk ⟨c, g, h⟩
        cases hl : lineinfo env n a s with
        | mk r s' =>
          have l := l.2 hk r s' hl; have m := m.2 hk r s' hl
          match r with
          | .error e => rw [l.1 e rfl, m.1 e rfl]
          | .ok none => rw [l.2.1 [] 0 (.inl rfl), m.2.1 [] 0 (.inl rfl)]
          | .ok (some ([], f, k)) => rw [l.2.1 f k (.inr rfl), m.2.1 f k (.inr rfl)]
          | .ok (some (c :: r, f, k)) => rw [l.2.2 _ f k rfl (by simp), m.2.2 _ f k rfl (by simp)]

/-- The rest of do_break: the line is checked, then set in the Bdb, and the last breakpoint of the line is told. -/
def SetLaw (p : Env → Bool → Option T → Place → C Unit) : Prop := ∀ env t c x s,
  (∀ e, x.file = [] → defaultFile s = (.error e, s) → p env t c x s = (.error e, s)) ∧
  ∀ f0, (x.file ≠ [] ∧ f0 = x.file) ∨ (x.file = [] ∧ defaultFile s = (.ok f0, s)) → ∀ f w, canonic f0 s.w = (f, w) →
    ∀ r s1, checkline env f x.line x.globals { s with w := w } = (r, s1) →
      (∀ e, r = .error e → p env t c x s = (.error e, s1)) ∧ (r = .ok 0 → p env t c x s = (.ok (), s1)) ∧
      ∀ l, r = .ok l → l ≠ 0 → ∀ q w2, Bd.setBreak f l t c x.func s1.w = (q, w2) →
        (∀ e, q = .error e → p env t c x s = (.error e, { s1 with w := w2 })) ∧
        (∀ m, q = .ok (some m) → m ≠ [] → p env t c x s = (.ok (), complain m { s1 with w := w2 })) ∧
        (q = .ok none ∨ q = .ok (some []) → ∀ g w3, Bd.getBreaks f l w2 = (g, w3) →
          (∀ e, g = .error e → p env t c x s = (.error e, { s1 with w := w3 })) ∧
          (g = .ok [] → p env t c x s = (.error (err "IndexError" (cs "list index out of range")), { s1 with w := w3 })) ∧
          ∀ as i, g = .ok (as ++ [i]) → p env t c x s = Says (do return cs "Breakpoint " ++ (← numE (w3.bp i).number) ++ cs " at " ++ (w3.bp i).file ++ cs ":" ++ (← numE (w3.bp i).line)) { s1 with w := w3 })
theorem set_eq (env : Env) (t : Bool) (c : Option T) (x : Place) (s : P) : setAt env t c x s =
    match (if x.file = [] then defaultFile s else (.ok x.file, s)) with
    | (.error e, s) => (.error e, s)
    | (.ok f0, s) => match checkline env (canonic f0 s.w).1 x.line x.globals { s with w := (canonic f0 s.w).2 } with
      | (.error e, s) => (.error e, s)
      | (.ok l, s1) => if l ≠ 0 then match Bd.setBreak (canonic f0 s.w).1 l t c x.func s1.w with
        | (.error e, w) => (.error e, { s1 with w := w })
        | (.ok (some (a :: b)), w) => (.ok (), complain (a :: b) { s1 with w := w })
        | (.ok _, w) => match Bd.getBreaks (canonic f0 s.w).1 l w with
          | (.error e, w) => (.error e, { s1 with w := w })
          | (.ok g, w) => match g.getLast? with
            | none => (.error (err "IndexError" (cs "list index out of range")), { s1 with w := w })
            | some i => Says (do return cs "Breakpoint " ++ (← numE (w.bp i).number) ++ cs " at " ++ (w.bp i).file ++ cs ":" ++ (← numE (w.bp i).line)) { s1 with w := w }
        else (.ok (), s1) := by
  have h0 : fileOr x.file s = if x.file = [] then defaultFile s else (.ok x.file, s) := by unfold fileOr; split <;> rfl
  unfold setAt
  simp only [bind_eq, h0]
  generalize (if x.file = [] then defaultFile s else (Except.ok x.file, s)) = d
  match d with
  | (.error e, s) => rfl
  | (.ok f0, s) =>
    simp only [bd1]
    generalize checkline env (canonic f0 s.w).1 x.line x.globals { s with w := (canonic f0 s.w).2 } = k
    match k with
    | (.error e, s) => rfl
    | (.ok l, s1) =>
      simp only
      by_cases hl : l ≠ 0
      · rw [if_pos hl, if_pos hl]
        simp only [bind_eq, bd]
        generalize Bd.setBreak (canonic f0 s.w).1 l t c x.func s1.w = q
        have rest : ∀ w, (do match (← bd (Bd.getBreaks (canonic f0 s.w).1 l)).getLast? with
              | none => raise (err "IndexError" (cs "list index out of range"))
              | some i => (do
                let b := (← get).w.bp i
                message (cs "Breakpoint " ++ (← lift (numE b.number)) ++ cs " at " ++ b.file ++ cs ":" ++ (← lift (numE b.line)))) : C Unit) { s1 with w := w } =
            match Bd.getBreaks (canonic f0 s.w).1 l w with
            | (.error e, w) => (.error e, { s1 with w := w })
            | (.ok g, w) => match g.getLast? with
              | none => (.error (err "IndexError" (cs "list index out of range")), { s1 with w := w })
              | some i => Says (do return cs "Breakpoint " ++ (← numE (w.bp i).number) ++ cs " at " ++ (w.bp i).file ++ cs ":" ++ (← numE (w.bp i).line)) { s1 with w := w } := by
          intro w
          simp only [bind_eq, bd]
          generalize Bd.getBreaks (canonic f0 s.w).1 l w = g
          match g with
          | (.error e, w) => rfl
          | (.ok g, w) =>
            simp only
            cases g.getLast? with
            | none => rfl
            | some i =>
              simp only [bind_eq, get_eq]
              cases numE (w.bp i).number with
              | error e => rfl
              | ok a => cases numE (w.bp i).line with
                | error e => rfl
                | ok b => rfl
        match q with
        | (.error e, w) => rfl
        | (.ok (some (a :: b)), w) => simp only [error_eq]
        | (.ok none, w) => exact rest w
        | (.ok (some []), w) => exact rest w
      · rw [if_neg hl, if_neg hl]; rfl
theorem set_proven : SetLaw setAt := fun env t c x s => by
  refine ⟨fun e h h' => by rw [set_eq, if_pos h, h'], fun f0 h0 f w hc r s1 hk => ?_⟩
  have h1 : (if x.file = [] then defaultFile s else (Except.ok x.file, s)) = (.ok f0, s) := by
    rcases h0 with ⟨h, e⟩ | ⟨h, e⟩
    · rw [if_neg h, e]
    · rw [if_pos h, e]
  rw [set_eq, h1]; simp only [hc, hk]
  refine ⟨fun e h => by rw [h], fun h => by rw [h]; rfl, fun l h hl q w2 hq => ?_⟩
  rw [h]; simp only [if_pos hl, hq]
  refine ⟨fun e h => by rw [h], fun m h hm => ?_, fun h g w3 hg => ?_⟩
  · rw [h]; cases m with
    | nil => exact absurd rfl hm
    | cons a b => rfl
  · rcases h with h | h <;> subst h <;> simp only [hg] <;>
      exact ⟨fun e h => by rw [h], fun h => by rw [h]; rfl, fun as i h => by rw [h]; simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]⟩
theorem set_only {p : Env → Bool → Option T → Place → C Unit} (L : SetLaw p) : p = setAt := by
  funext env t c x s
  have l := L env t c x s; have m := set_proven env t c x s
  have go : ∀ f0, (x.file ≠ [] ∧ f0 = x.file) ∨ (x.file = [] ∧ defaultFile s = (.ok f0, s)) → p env t c x s = setAt env t c x s := by
    intro f0 h0
    rcases hc : canonic f0 s.w with ⟨f, w⟩
    rcases hk : checkline env f x.line x.globals { s with w := w } with ⟨r, s1⟩
    have l := l.2 f0 h0 f w hc r s1 hk; have m := m.2 f0 h0 f w hc r s1 hk
    cases r with
    | error e => rw [l.1 e rfl, m.1 e rfl]
    | ok k =>
      by_cases hz : k = 0
      · subst hz; rw [l.2.1 rfl, m.2.1 rfl]
      · rcases hq : Bd.setBreak f k t c x.func s1.w with ⟨q, w2⟩
        have l := l.2.2 k rfl hz q w2 hq; have m := m.2.2 k rfl hz q w2 hq
        have rest : q = .ok none ∨ q = .ok (some []) → p env t c x s = setAt env t c x s := by
          intro h
          rcases hg : Bd.getBreaks f k w2 with ⟨g, w3⟩
          have l := l.2.2 h g w3 hg; have m := m.2.2 h g w3 hg
          cases g with
          | error e => rw [l.1 e rfl, m.1 e rfl]
          | ok g =>
            rcases List.eq_nil_or_concat g with h | ⟨as, i, h⟩
            · subst h; rw [l.2.1 rfl, m.2.1 rfl]
            · rw [List.concat_eq_append] at h; subst h; rw [l.2.2 as i rfl, m.2.2 as i rfl]
        match q, l, m, rest with
        | .error e, l, m, _ => rw [l.1 e rfl, m.1 e rfl]
        | .ok none, _, _, rest => exact rest (.inl rfl)
        | .ok (some []), _, _, rest => exact rest (.inr rfl)
        | .ok (some (a :: b)), l, m, _ => rw [l.2.1 _ rfl (by simp), m.2.1 _ rfl (by simp)]
  by_cases hf : x.file = []
  · have hs := default_same s
    rcases hd : defaultFile s with ⟨a, s'⟩
    rw [hd] at hs; cases hs
    cases a with
    | error e => rw [l.1 e hf hd, m.1 e hf hd]
    | ok f => exact go f (.inr ⟨hf, hd⟩)
  · exact go x.file (.inl ⟨hf, rfl⟩)

/-- do_break behind the condition: the place is found, and then the breakpoint set; without a place nothing more is done. -/
def SpotLaw (p : Env → Nat → T → Bool → Option T → C Unit) : Prop := ∀ env n a t c s, ∀ r s', place env n a s = (r, s') →
  (∀ e, r = .error e → p env n a t c s = (.error e, s')) ∧ (r = .ok none → p env n a t c s = (.ok (), s')) ∧ ∀ x, r = .ok (some x) → p env n a t c s = setAt env t c x s'
theorem spot_proven : SpotLaw spot := fun env n a t c s r s' h =>
  ⟨fun e h' => by simp only [spot, bind_eq, h, h'], fun h' => by simp only [spot, bind_eq, h, h']; rfl, fun x h' => by simp only [spot, bind_eq, h, h']⟩
/-- `do_break`, with temporary left out or given. Without an argument: all breakpoints, those that were deleted left out, in the order of their numbers. Else the first comma, unless it is the first character, begins the condition, which is compiled first. -/
def BreakLaw (p : Env → Nat → T → Option Bool → C Unit) : Prop := ∀ env n arg t s,
  (arg = [] → (s.w.breaks = [] → p env n arg t s = (.ok (), s)) ∧
    (s.w.breaks ≠ [] → p env n arg t s = saysAll (.ok (cs "Num Type         Disp Enb   Where") :: (s.w.bynum.filterMap id).map fun i => Bd.bpformat (s.w.bp i)) s)) ∧
  (∀ a b, arg = a ++ cs "," ++ b → a ≠ [] → 44 ∉ a →
    (∀ e, compileE env (lstrip b) = .error e → p env n arg t s = (.error e, s)) ∧
    (∀ m, compileE env (lstrip b) = .ok m → m ≠ [] → p env n arg t s = (.ok (), complain (cs "Invalid condition " ++ lstrip b ++ cs ": " ++ m) s)) ∧
    (compileE env (lstrip b) = .ok [] → p env n arg t s = spot env n (rstrip a) (t.getD false) (some (lstrip b)) s)) ∧
  (arg ≠ [] → 44 ∉ arg ∨ arg.head? = some 44 → p env n arg t s = spot env n arg (t.getD false) none s)
def breakO (env : Env) (n : Nat) (arg : T) (t : Option Bool) : C Unit := match t with | none => doBreak env n arg | some t => doBreak env n arg t
theorem breakO_eq (env : Env) (n : Nat) (arg : T) (t : Option Bool) : breakO env n arg t = doBreak env n arg (t.getD false) := by cases t <;> rfl
theorem listAll_eq (s : P) : ∀ l s', s'.w = s.w → listAll l s' = saysAll ((l.filterMap id).map fun i => Bd.bpformat (s.w.bp i)) s'
  | [], _, _ => rfl
  | none :: r, s', h => listAll_eq s r s' h
  | some i :: r, s', h => by
    unfold listAll
    simp only [bind_eq, get_eq, h]
    show _ = saysAll (Bd.bpformat (s.w.bp i) :: _) s'
    cases Bd.bpformat (s.w.bp i) with
    | error e => rfl
    | ok m => exact listAll_eq s r (say m s') h
theorem comma : cs "," = [44] := by decide +kernel
theorem break_nil (env : Env) (n : Nat) (t : Bool) (s : P) : doBreak env n [] t s = if s.w.breaks ≠ [] then listAll s.w.bynum (say (cs "Num Type         Disp Enb   Where") s) else (.ok (), s) := by
  unfold doBreak
  rw [if_pos rfl]
  simp only [bind_eq, get_eq]
  by_cases h : s.w.breaks ≠ []
  · rw [if_pos h, if_pos h]; simp only [bind_eq, message_eq, get_eq]
    have e : (say (cs "Num Type         Disp Enb   Where") s).w.bynum = s.w.bynum := rfl
    rw [e]
    generalize listAll s.w.bynum (say (cs "Num Type         Disp Enb   Where") s) = x
    match x with
    | (.ok (), p) => rfl
    | (.error e, p) => rfl
  · rw [if_neg h, if_neg h]; rfl
theorem break_plain {env : Env} {n : Nat} {arg : T} {t : Bool} {s : P} (h : arg ≠ []) (h' : 44 ∉ arg ∨ arg.head? = some 44) : doBreak env n arg t s = spot env n arg t none s := by
  have hc : cutL 44 arg = none ∨ ∃ b, cutL 44 arg = some ([], b) := by
    rcases h' with h' | h'
    · exact .inl (cutL_none.2 h')
    · cases arg with
      | nil => exact absurd rfl h
      | cons c r => cases h'; exact .inr ⟨r, cutL_iff.2 ⟨rfl, by simp⟩⟩
  unfold doBreak
  rw [if_neg h]
  rcases hc with hc | ⟨b, hc⟩ <;> simp only [hc] <;> rfl
theorem break_cond {env : Env} {n : Nat} {a b : T} {t : Bool} {s : P} (h : a ≠ []) (h' : 44 ∉ a) : doBreak env n (a ++ cs "," ++ b) t s = match compileE env (lstrip b) with
    | .error e => (.error e, s)
    | .ok m => if m ≠ [] then (.ok (), complain (cs "Invalid condition " ++ lstrip b ++ cs ": " ++ m) s) else spot env n (rstrip a) t (some (lstrip b)) s := by
  have hc : cutL 44 (a ++ cs "," ++ b) = some (a, b) := cutL_iff.2 ⟨by rw [comma]; simp, h'⟩
  unfold doBreak
  rw [if_neg (by simp [h]), hc]
  cases a with
  | nil => exact absurd rfl h
  | cons x a =>
    simp only [bind_eq, compileMsg]
    cases compileE env (lstrip b) with
    | error e => rfl
    | ok m =>
      simp only [lift_ok]
      by_cases hm : m ≠ []
      · rw [if_pos hm, if_pos hm]; simp only [error_eq, Option.getD_some]
      · rw [if_neg hm, if_neg hm]
theorem break_proven : BreakLaw breakO := fun env n arg t s => by
  rw [breakO_eq]
  refine ⟨fun h => ⟨fun h1 => ?_, fun h1 => ?_⟩, fun a b h h1 h2 => ⟨fun e h3 => ?_, fun m h3 h4 => ?_, fun h3 => ?_⟩, fun h h1 => break_plain h h1⟩
  · rw [h, break_nil, if_neg (by simp [h1])]
  · rw [h, break_nil, if_pos h1]; exact listAll_eq s _ _ rfl
  · rw [h, break_cond h1 h2, h3]
  · rw [h, break_cond h1 h2, h3]; simp only [if_pos h4]
  · rw [h, break_cond h1 h2, h3]; rfl
theorem break_only {p : Env → Nat → T → Option Bool → C Unit} (L : BreakLaw p) : p = breakO := by
  funext env n arg t s
  have l := L env n arg t s; have m := break_proven env n arg t s
  by_cases h : arg = []
  · by_cases h1 : s.w.breaks = []
    · rw [(l.1 h).1 h1, (m.1 h).1 h1]
    · rw [(l.1 h).2 h1, (m.1 h).2 h1]
  · by_cases h1 : 44 ∉ arg ∨ arg.head? = some 44
    · rw [l.2.2 h h1, m.2.2 h h1]
    · cases hc : cutL 44 arg with
      | none => exact absurd (.inl (cutL_none.1 hc)) h1
      | some x =>
        obtain ⟨e, h2⟩ := cutL_iff.1 (show cutL 44 arg = some (x.1, x.2) from hc)
        have h3 : x.1 ≠ [] := fun h => h1 (.inr (by rw [e, h]; rfl))
        have e : arg = x.1 ++ cs "," ++ x.2 := by rw [e, comma]; simp
        have l := l.2.1 _ _ e h3 h2; have m := m.2.1 _ _ e h3 h2
        cases hk : compileE env (lstrip x.2) with
        | error e => rw [l.1 e hk, m.1 e hk]
        | ok q =>
          by_cases hq : q = []
          · subst hq; rw [l.2.2 hk, m.2.2 hk]
          · rw [l.2.1 q hk hq, m.2.1 q hk hq]
/-- `do_tbreak`: do_break with temporary true, and its answer, None -/
def TbreakLaw (p : Env → Nat → T → C Unit) : Prop := ∀ env n arg s, p env n arg s = breakO env n arg (some true) s
theorem tbreak_proven : TbreakLaw doTbreak := fun _ _ _ _ => rfl
end PyLean.TextLibs.Pdb
