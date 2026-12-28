import PyLean.TextLibs.Rt.LogInst

/-! `_install_handlers` (Lib/logging/config.py:141-177) on actual sections: the dict that it returns and the handlers in it -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Li

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)

/-- A handler: the class and the arguments that it is made with, and what is set on it. `target` is a handler by its number, `fmt` a formatter. -/
structure Hd where
  cls : Nat
  args : Nat
  kw : Nat
  name : T
  level : Option Int
  fmt : Option Nat
  target : Option Nat
  deriving DecidableEq, Repr

/-- What is outside: the value of the text of a class (`eval`, or `_resolve` after an AttributeError or NameError), of the arguments, the call of the class, which may raise, and which classes are MemoryHandlers. -/
structure Out where
  klass : T → Except E Nat
  eval : T → Except E Nat
  make : Nat → Nat → Nat → Except E Unit
  mem : Nat → Bool

/-- The state of the loop: the handlers made (the number is the place), `fixups` and `handlers` -/
abbrev Loop := List Hd × List (Nat × T) × List (T × Nat)

/-- `if "level" in section: h.setLevel(section["level"])` (:165-167) -/
def levelOf (c : Cfg) (sec : List (T × T)) : Except E (Option Int) := match get (cs "level") sec with
  | none => .ok none
  | some t => match checkLevel c t with | .ok n => .ok (some n) | .error e => .error e
/-- `if len(fmt): h.setFormatter(formatters[fmt])` (:168-169) -/
def fmtOf (fs : List (T × Nat)) (fmt : T) : Except E (Option Nat) :=
  if fmt.length ≠ 0 then (match key fmt (get fmt fs) with | .ok f => .ok (some f) | .error e => .error e) else .ok none
/-- The body of the loop (:151-174) -/
def oneH (c : Cfg) (o : Out) (fs : List (T × Nat)) (hand : T) (s : Loop) : Except E Loop := do
  let section_ ← key (cs "handler_" ++ hand) (c.sect (cs "handler_" ++ hand))
  let klass ← key (cs "class") (get (cs "class") section_)
  let fmt := (get (cs "formatter") section_).getD []
  let klass ← o.klass klass
  let args ← o.eval ((get (cs "args") section_).getD (cs "()"))
  let kwargs ← o.eval ((get (cs "kwargs") section_).getD (cs "{}"))
  o.make klass args kwargs
  let level ← levelOf c section_
  let f ← fmtOf fs fmt
  let fixups := if o.mem klass = true then
      let target := (get (cs "target") section_).getD []
      if target.length ≠ 0 then s.2.1 ++ [(s.1.length, target)] else s.2.1
    else s.2.1
  return (s.1 ++ [⟨klass, args, kwargs, hand, level, f, none⟩], fixups, dput hand s.1.length s.2.2)
def allH (c : Cfg) (o : Out) (fs : List (T × Nat)) : List T → Loop → Except E Loop
  | [], s => .ok s
  | h :: r, s => match oneH c o fs h s with | .ok s => allH c o fs r s | .error e => .error e
/-- `for h, t in fixups: h.setTarget(handlers[t])` (:176-177) -/
def fix (d : List (T × Nat)) : List (Nat × T) → List Hd → Except E (List Hd)
  | [], hp => .ok hp
  | (h, t) :: r, hp => match key t (get t d) with
    | .ok g => fix d r (hp.modify h fun x => { x with target := some g })
    | .error e => .error e
def installHandlers (c : Cfg) (o : Out) (fs : List (T × Nat)) : Except E (List (T × Nat) × List Hd) := do
  let sec ← key (cs "handlers") (c.sect (cs "handlers"))
  let hlist ← key (cs "keys") (get (cs "keys") sec)
  if hlist.length = 0 then return ([], [])
  let s ← allH c o fs (names hlist) ([], [], [])
  let hp ← fix s.2.2 s.2.1 s.1
  return (s.2.2, hp)

/-! ### What the result is -/

/-- What a section says of its handler; `target` is the text of the option of a MemoryHandler, if it is there and not empty. -/
structure HSec where
  cls : Nat
  args : Nat
  kw : Nat
  level : Option Int
  fmt : Option Nat
  target : Option T
def ReadsH (c : Cfg) (o : Out) (fs : List (T × Nat)) (n : T) (x : HSec) : Prop :=
  ∃ sec k, c.sect (cs "handler_" ++ n) = some sec ∧ get (cs "class") sec = some k ∧ o.klass k = .ok x.cls ∧
    o.eval ((get (cs "args") sec).getD (cs "()")) = .ok x.args ∧ o.eval ((get (cs "kwargs") sec).getD (cs "{}")) = .ok x.kw ∧
    o.make x.cls x.args x.kw = .ok () ∧
    (match get (cs "level") sec with | none => x.level = none | some t => x.level = c.lvl t ∧ x.level ≠ none) ∧
    (x.fmt = none ↔ (get (cs "formatter") sec).getD [] = []) ∧ (∀ f, x.fmt = some f → get ((get (cs "formatter") sec).getD []) fs = some f) ∧
    x.target = (if o.mem x.cls = true ∧ (get (cs "target") sec).getD [] ≠ [] then get (cs "target") sec else none)
/-- The place where `n` stands last, counted from `k` on -/
def lastAt (n : T) (k : Nat) : List T → Option Nat
  | [] => none
  | m :: r => match lastAt n (k + 1) r with | some i => some i | none => if m = n then some k else none
/-- The handlers of the names and their sections, a target looked up in the finished dict -/
def made (d : List (T × Nat)) : List T → List HSec → List Hd
  | n :: r, x :: l => ⟨x.cls, x.args, x.kw, n, x.level, x.fmt, x.target.bind (get · d)⟩ :: made d r l
  | _, _ => []
/-- For empty `keys` nothing; else one new handler for each name, made and set up as its section says, where a target may also be a handler that comes later; the dict has under each name the last handler that was made for it. -/
def InstallHandlersIs : Prop := ∀ (c : Cfg) (o : Out) (fs d : List (T × Nat)) (hp : List Hd),
  installHandlers c o fs = .ok (d, hp) →
  ∃ sec t, c.sect (cs "handlers") = some sec ∧ get (cs "keys") sec = some t ∧
    (t = [] → d = [] ∧ hp = []) ∧
    (t ≠ [] → ∃ ss, All2 (ReadsH c o fs) (names t) ss ∧ hp = made d (names t) ss ∧ (∀ x ∈ ss, ∀ u, x.target = some u → get u d ≠ none) ∧
      ∀ n, get n d = lastAt n 0 (names t))

/-! ### Proof -/
def raw : List T → List HSec → List Hd
  | n :: r, x :: l => ⟨x.cls, x.args, x.kw, n, x.level, x.fmt, none⟩ :: raw r l
  | _, _ => []
def fixes (k : Nat) : List HSec → List (Nat × T)
  | [] => []
  | x :: r => (match x.target with | some t => [(k, t)] | none => []) ++ fixes (k + 1) r
def puts (k : Nat) : List T → List (T × Nat) → List (T × Nat)
  | [], d => d
  | n :: r, d => puts (k + 1) r (dput n k d)
theorem puts_get (n : T) (l : List T) (k : Nat) (d : List (T × Nat)) : get n (puts k l d) = match lastAt n k l with | some i => some i | none => get n d := by
  induction l generalizing k d with
  | nil => rfl
  | cons m r ih =>
    simp only [puts, lastAt, ih]
    cases lastAt n (k + 1) r with
    | some i => rfl
    | none => simp only [get_dput]; by_cases h : m = n <;> simp [h]
theorem key_ok {k : T} {o : Option α} {v : α} (h : key k o = .ok v) : o = some v := by cases o <;> simp [key] at h; exact congrArg some h
theorem bind_ok {x : Except E α} {f : α → Except E β} {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem oneH_ok (c : Cfg) (o : Out) (fs : List (T × Nat)) (n : T) (s s' : Loop) (h : oneH c o fs n s = .ok s') :
    ∃ x, ReadsH c o fs n x ∧ s' = (s.1 ++ [⟨x.cls, x.args, x.kw, n, x.level, x.fmt, none⟩], s.2.1 ++ (match x.target with | some t => [(s.1.length, t)] | none => []), dput n s.1.length s.2.2) := by
  unfold oneH at h
  obtain ⟨sec, h1, h⟩ := bind_ok h
  obtain ⟨k, h2, h⟩ := bind_ok h
  obtain ⟨cl, h3, h⟩ := bind_ok h
  obtain ⟨ar, h4, h⟩ := bind_ok h
  obtain ⟨kw, h5, h⟩ := bind_ok h
  obtain ⟨u, h6, h⟩ := bind_ok h
  obtain ⟨lv, h7, h⟩ := bind_ok h
  obtain ⟨f, h8, h⟩ := bind_ok h
  have h := Except.ok.inj h
  unfold fmtOf at h8
  refine ⟨⟨cl, ar, kw, lv, f, if o.mem cl = true ∧ (get (cs "target") sec).getD [] ≠ [] then get (cs "target") sec else none⟩, ⟨sec, k, key_ok h1, key_ok h2, h3, h4, h5, h6, ?_, ?_, ?_, rfl⟩, ?_⟩
  · unfold levelOf at h7
    cases e : get (cs "level") sec with
    | none => simp [e] at h7; exact h7.symm
    | some t =>
      simp only [e, checkLevel] at h7
      cases e2 : c.lvl t with
      | none => simp [e2] at h7
      | some v => simp [e2] at h7; subst h7; simp [e2]
  · by_cases e : (get (cs "formatter") sec).getD [] = []
    · simp [e] at h8; simp [e, ← h8]
    · rw [if_pos (by simpa using e)] at h8
      cases e2 : get ((get (cs "formatter") sec).getD []) fs with
      | none => simp [e2, key] at h8
      | some v => simp [e2, key] at h8; subst h8; simp [e]
  · intro f' hf
    simp only at hf; subst hf
    by_cases e : (get (cs "formatter") sec).getD [] = []
    · simp [e] at h8
    · rw [if_pos (by simpa using e)] at h8
      cases e2 : get ((get (cs "formatter") sec).getD []) fs with
      | none => simp [e2, key] at h8
      | some v => simp [e2, key] at h8; rw [h8]
  · rw [← h]
    congr 2
    by_cases e : o.mem cl = true
    · cases e2 : get (cs "target") sec with
      | none => simp [e, e2]
      | some t => cases t <;> simp [e, e2]
    · simp [e]
theorem allH_ok (c : Cfg) (o : Out) (fs : List (T × Nat)) (l : List T) (s s' : Loop) (h : allH c o fs l s = .ok s') :
    ∃ ss, All2 (ReadsH c o fs) l ss ∧ s' = (s.1 ++ raw l ss, s.2.1 ++ fixes s.1.length ss, puts s.1.length l s.2.2) := by
  induction l generalizing s with
  | nil => cases h; exact ⟨[], .nil, by simp [raw, fixes, puts]⟩
  | cons n r ih =>
    simp only [allH] at h
    cases e : oneH c o fs n s with
    | error x => simp [e] at h
    | ok s1 =>
      simp only [e] at h
      obtain ⟨x, h1, h2⟩ := oneH_ok _ _ _ _ _ _ e
      obtain ⟨ss, h3, h4⟩ := ih _ h
      refine ⟨x :: ss, .cons h1 h3, ?_⟩
      rw [h4, h2]
      simp [raw, fixes, puts, List.append_assoc]
theorem modify_mid (a : List Hd) (x : Hd) (b : List Hd) (f : Hd → Hd) : (a ++ x :: b).modify a.length f = a ++ f x :: b := by
  induction a with
  | nil => rfl
  | cons y r ih => simp [List.modify_succ_cons, ih]
theorem fix_ok (c : Cfg) (o : Out) (fs d : List (T × Nat)) (l : List T) (ss : List HSec) (hl : All2 (ReadsH c o fs) l ss) (pre hp : List Hd)
    (h : fix d (fixes pre.length ss) (pre ++ raw l ss) = .ok hp) : hp = pre ++ made d l ss ∧ ∀ x ∈ ss, ∀ u, x.target = some u → get u d ≠ none := by
  induction hl generalizing pre with
  | nil => cases h; exact ⟨rfl, by simp⟩
  | @cons n x r l' hx _ ih =>
    cases e : x.target with
    | none =>
      simp only [fixes, e, List.nil_append, raw] at h
      have := ih (pre ++ [⟨x.cls, x.args, x.kw, n, x.level, x.fmt, none⟩]) (by simpa using h)
      refine ⟨by rw [this.1]; simp [made, e], ?_⟩
      intro y hy u hu
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [e] at hu; cases hu
      · exact this.2 y hy u hu
    | some t =>
      simp only [fixes, e, List.singleton_append, raw, fix] at h
      cases e2 : get t d with
      | none => simp [e2, key] at h
      | some g =>
        simp only [e2, key, modify_mid] at h
        have := ih (pre ++ [⟨x.cls, x.args, x.kw, n, x.level, x.fmt, some g⟩]) (by simpa using h)
        refine ⟨by rw [this.1]; simp [made, e, e2], ?_⟩
        intro y hy u hu
        rcases List.mem_cons.1 hy with rfl | hy
        · rw [e] at hu; cases hu; simp [e2]
        · exact this.2 y hy u hu
theorem installHandlersIs_proven : InstallHandlersIs := by
  intro c o fs d hp h
  unfold installHandlers at h
  obtain ⟨sec, h1, h⟩ := bind_ok h
  obtain ⟨t, h2, h⟩ := bind_ok h
  refine ⟨sec, t, key_ok h1, key_ok h2, ?_, ?_⟩
  · rintro rfl
    have h := Except.ok.inj h
    cases h; exact ⟨rfl, rfl⟩
  · intro ht
    rw [if_neg (by simpa using ht)] at h
    obtain ⟨s, h3, h⟩ := bind_ok h
    obtain ⟨hp', h4, h⟩ := bind_ok h
    have h := Except.ok.inj h
    cases h
    obtain ⟨ss, h5, rfl⟩ := allH_ok _ _ _ _ _ _ h3
    have := fix_ok c o fs _ _ _ h5 [] hp (by simpa using h4)
    refine ⟨ss, h5, this.1, this.2, fun n => ?_⟩
    simp only [puts_get]
    cases lastAt n ([] : List Hd).length (names t) <;> rfl
end PyLean.TextLibs.Rt.Li
