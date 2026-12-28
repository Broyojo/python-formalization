import PyLean.TextLibs.Em.HvParam
import PyLean.TextLibs.Em.HvAddr
import PyLean.CoreLibs.ValMod.Mail

/-! `AddressHeader.parse` (Lib/email/headerregistry.py:335-361) on a text, and on Address and Group objects -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Ah

open PyLean.CoreLibs.ValMod.Sm (groupTextOf commas)
abbrev Addr := PyLean.CoreLibs.ValMod.Sm.Addr
abbrev Grp := PyLean.CoreLibs.ValMod.Sm.Grp

/-! ### The body -/
/-- What the kwds hold here, groups among it -/
inductive AKV
  | kv (x : KV) | groups (l : List Grp)
abbrev AKw := List (String × AKV) × Option AExc
def up {α : Type} : EPy α → Except AExc α | .ok a => .ok a | .error e => .error (.parser e)
/-- `x or ''` -/
def orE (s : Option Str) : Str := s.getD []
/-- `Address(mb.display_name or '', mb.local_part or '', mb.domain or '')` -/
def mbAddr (m : Tok) : Except AExc Addr := do
  let d ← up m.dispName
  let u ← up m.localPart
  let h ← up m.domain
  if crlf (orE d ++ orE u ++ orE h) = true then .error badChars else .ok ⟨orE d, orE u, orE h⟩
def mbAddrs : List Tok → Except AExc (List Addr)
  | [] => .ok []
  | m :: ms => do let a ← mbAddr m; let l ← mbAddrs ms; .ok (a :: l)
/-- `Group(addr.display_name, [Address(..) for mb in addr.all_mailboxes])` -/
def adGroup (x : Tok) : Except AExc Grp := do
  let n ← up x.dispName
  let ms ← up (x.mbs true)
  let l ← mbAddrs ms
  .ok ⟨n, l⟩
def adGroups : List Tok → Except AExc (List Grp)
  | [] => .ok []
  | x :: xs => do let g ← adGroup x; let l ← adGroups xs; .ok (g :: l)
/-- An object that is given: an Address, or a Group -/
inductive Item | addr (a : Addr) | group (g : Grp)
/-- A text, one object, or the objects that an iterable gives -/
inductive AVal | text (v : Str) | one (i : Item) | many (l : List Item)
/-- `Group(None, [item]) if not hasattr(item, 'addresses') else item` -/
def wrap : Item → Grp | .addr a => ⟨none, [a]⟩ | .group g => g
/-- `', '.join([str(item) for item in groups])` -/
def decodedOf (gs : List Grp) : Str := commas (gs.map groupTextOf)
def ahObjects (cfg : Cfg) (n : Nat) (l : List Item) : AKw :=
  let gs := l.map wrap
  let base : List (String × AKV) := [("defects", .kv (.defs [])), ("groups", .groups gs), ("decoded", .kv (.text (decodedOf gs)))]
  match addrValueParser cfg n (decodedOf gs) with
  | .error e => (base, some (.parser e))
  | .ok t => (base ++ [("parse_tree", .kv (.tree t))], none)
/-- `AddressHeader.parse`, with the defects d0 in the kwds -/
def ahParse (cfg : Cfg) (n : Nat) (a : AVal) (d0 : List Defect) : AKw := match a with
  | .text v => match addrValueParser cfg n v with
    | .error e => ([("defects", .kv (.defs d0))], some (.parser e))
    | .ok t => match adGroups (addressesOf t.kids) with
      | .error e => ([("defects", .kv (.defs d0)), ("parse_tree", .kv (.tree t))], some e)
      | .ok gs => ([("defects", .kv (.defs t.allDefects)), ("parse_tree", .kv (.tree t)), ("groups", .groups gs), ("decoded", .kv (.text (decodedOf gs)))], none)
  | .one i => ahObjects cfg n [i]
  | .many l => ahObjects cfg n l

/-! ### The law -/
/-- The parts of the mailbox m, '' for a part that it has not, are those of a; and no part has a line break -/
def IsMb (m : Tok) (a : Addr) : Prop :=
  (∃ d u h, m.dispName = .ok d ∧ m.localPart = .ok u ∧ m.domain = .ok h ∧ a = ⟨orE d, orE u, orE h⟩) ∧ ∀ c ∈ a.name ++ a.user ++ a.domain, c ≠ 10 ∧ c ≠ 13
/-- The address x gives the group g: its name, and all its mailboxes in their order, the invalid ones among them -/
def IsGrp (x : Tok) (g : Grp) : Prop := x.dispName = .ok g.name ∧ ∃ ms, x.mbs true = .ok ms ∧ All2 IsMb ms g.addrs
/-- The first of the parts that cannot be read, or, if all can, a line break in one of them -/
def MbFails (m : Tok) (e : AExc) : Prop :=
  (∃ x, m.dispName = .error x ∧ e = .parser x) ∨ (∃ d, m.dispName = .ok d) ∧ ((∃ x, m.localPart = .error x ∧ e = .parser x) ∨ (∃ u, m.localPart = .ok u) ∧ ((∃ x, m.domain = .error x ∧ e = .parser x) ∨
    ∃ h, m.domain = .ok h ∧ (∃ d u, m.dispName = .ok d ∧ m.localPart = .ok u ∧ ∃ c ∈ orE d ++ orE u ++ orE h, c = 10 ∨ c = 13) ∧ e = badChars))
/-- The first element for which there is no result raises e -/
def FirstFails {β : Type} (R : Tok → β → Prop) (F : Tok → AExc → Prop) (l : List Tok) (e : AExc) : Prop := ∃ pre x post, l = pre ++ x :: post ∧ (∃ r, All2 R pre r) ∧ F x e
def GrpFails (x : Tok) (e : AExc) : Prop :=
  (∃ y, x.dispName = .error y ∧ e = .parser y) ∨ (∃ n, x.dispName = .ok n) ∧ ((∃ y, x.mbs true = .error y ∧ e = .parser y) ∨ ∃ ms, x.mbs true = .ok ms ∧ FirstFails IsMb MbFails ms e)
abbrev AF := Cfg → Nat → AVal → List Defect → AKw
def AddrHeadLaw (f : AF) : Prop := ∀ cfg n d0,
  (∀ v e, addrValueParser cfg n v = .error e → f cfg n (.text v) d0 = ([("defects", .kv (.defs d0))], some (.parser e))) ∧
  (∀ v t, addrValueParser cfg n v = .ok t →
    (∃ gs, All2 IsGrp (addressesOf t.kids) gs ∧
      f cfg n (.text v) d0 = ([("defects", .kv (.defs t.allDefects)), ("parse_tree", .kv (.tree t)), ("groups", .groups gs), ("decoded", .kv (.text (decodedOf gs)))], none)) ∨
    (∃ e, FirstFails IsGrp GrpFails (addressesOf t.kids) e ∧ f cfg n (.text v) d0 = ([("defects", .kv (.defs d0)), ("parse_tree", .kv (.tree t))], some e))) ∧
  (∀ i, f cfg n (.one i) d0 = f cfg n (.many [i]) d0) ∧
  (∀ l, ∃ gs, All2 (fun i g => (∀ a, i = .addr a → g = ⟨none, [a]⟩) ∧ (∀ h, i = .group h → g = h)) l gs ∧
    let base : List (String × AKV) := [("defects", .kv (.defs [])), ("groups", .groups gs), ("decoded", .kv (.text (decodedOf gs)))]
    (∀ t, addrValueParser cfg n (decodedOf gs) = .ok t → f cfg n (.many l) d0 = (base ++ [("parse_tree", .kv (.tree t))], none)) ∧
    (∀ e, addrValueParser cfg n (decodedOf gs) = .error e → f cfg n (.many l) d0 = (base, some (.parser e))))

theorem crlf_iff (s : Str) : crlf s = true ↔ ∃ c ∈ s, c = 10 ∨ c = 13 := by
  unfold crlf; rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem]
  constructor
  · rintro (h | h); exact ⟨_, h, .inr rfl⟩; exact ⟨_, h, .inl rfl⟩
  · rintro ⟨c, h, rfl | rfl⟩; exact .inr h; exact .inl h
theorem mb_ok (m : Tok) : (∃ a, mbAddr m = .ok a ∧ IsMb m a) ∨ ∃ e, mbAddr m = .error e ∧ MbFails m e := by
  unfold mbAddr MbFails IsMb
  cases h1 : m.dispName with
  | error e => exact .inr ⟨_, rfl, .inl ⟨e, rfl, rfl⟩⟩
  | ok d => cases h2 : m.localPart with
    | error e => exact .inr ⟨_, rfl, .inr ⟨⟨d, rfl⟩, .inl ⟨e, rfl, rfl⟩⟩⟩
    | ok u => cases h3 : m.domain with
      | error e => exact .inr ⟨_, rfl, .inr ⟨⟨d, rfl⟩, .inr ⟨⟨u, rfl⟩, .inl ⟨e, rfl, rfl⟩⟩⟩⟩
      | ok h =>
        simp only [up, bind, Except.bind]
        split
        · rename_i hc
          exact .inr ⟨_, rfl, .inr ⟨⟨d, rfl⟩, .inr ⟨⟨u, rfl⟩, .inr ⟨h, rfl, ⟨d, u, rfl, rfl, (crlf_iff _).1 hc⟩, rfl⟩⟩⟩⟩
        · rename_i hc
          refine .inl ⟨_, rfl, ⟨d, u, h, rfl, rfl, rfl, rfl⟩, fun c hm => ⟨fun e => hc ((crlf_iff _).2 ⟨c, hm, .inl e⟩), fun e => hc ((crlf_iff _).2 ⟨c, hm, .inr e⟩)⟩⟩
theorem mbs_ok : ∀ ms : List Tok, (∃ l, mbAddrs ms = .ok l ∧ All2 IsMb ms l) ∨ ∃ e, mbAddrs ms = .error e ∧ FirstFails IsMb MbFails ms e
  | [] => .inl ⟨[], rfl, .nil⟩
  | m :: ms => by
    unfold mbAddrs
    rcases mb_ok m with ⟨a, h, ha⟩ | ⟨e, h, he⟩
    · rw [h]
      rcases mbs_ok ms with ⟨l, h2, hl⟩ | ⟨e, h2, pre, x, post, e1, ⟨r, hr⟩, e2⟩
      · rw [h2]; exact .inl ⟨_, rfl, .cons ha hl⟩
      · rw [h2]; exact .inr ⟨_, rfl, m :: pre, x, post, by rw [e1]; rfl, ⟨_, .cons ha hr⟩, e2⟩
    · rw [h]; exact .inr ⟨_, rfl, [], m, ms, rfl, ⟨_, .nil⟩, he⟩
theorem grp_ok (x : Tok) : (∃ a, adGroup x = .ok a ∧ IsGrp x a) ∨ ∃ e, adGroup x = .error e ∧ GrpFails x e := by
  unfold adGroup GrpFails IsGrp
  cases h1 : x.dispName with
  | error e => exact .inr ⟨_, rfl, .inl ⟨e, rfl, rfl⟩⟩
  | ok d => cases h2 : x.mbs true with
    | error e => exact .inr ⟨_, rfl, .inr ⟨⟨d, rfl⟩, .inl ⟨e, rfl, rfl⟩⟩⟩
    | ok ms =>
      simp only [up, bind, Except.bind]
      rcases mbs_ok ms with ⟨l, h, hl⟩ | ⟨e, h, hl⟩
      · rw [h]; exact .inl ⟨_, rfl, rfl, ms, rfl, hl⟩
      · rw [h]; exact .inr ⟨_, rfl, .inr ⟨⟨d, rfl⟩, .inr ⟨ms, rfl, hl⟩⟩⟩
theorem grps_ok : ∀ ms : List Tok, (∃ l, adGroups ms = .ok l ∧ All2 IsGrp ms l) ∨ ∃ e, adGroups ms = .error e ∧ FirstFails IsGrp GrpFails ms e
  | [] => .inl ⟨[], rfl, .nil⟩
  | m :: ms => by
    unfold adGroups
    rcases grp_ok m with ⟨a, h, ha⟩ | ⟨e, h, he⟩
    · rw [h]
      rcases grps_ok ms with ⟨l, h2, hl⟩ | ⟨e, h2, pre, x, post, e1, ⟨r, hr⟩, e2⟩
      · rw [h2]; exact .inl ⟨_, rfl, .cons ha hl⟩
      · rw [h2]; exact .inr ⟨_, rfl, m :: pre, x, post, by rw [e1]; rfl, ⟨_, .cons ha hr⟩, e2⟩
    · rw [h]; exact .inr ⟨_, rfl, [], m, ms, rfl, ⟨_, .nil⟩, he⟩
theorem wrap_ok : ∀ l : List Item, All2 (fun i g => (∀ a, i = .addr a → g = ⟨none, [a]⟩) ∧ (∀ h, i = .group h → g = h)) l (l.map wrap)
  | [] => .nil
  | i :: l => .cons ⟨fun a h => by rw [h]; rfl, fun a h => by rw [h]; rfl⟩ (wrap_ok l)
theorem addrHeadLaw_proven : AddrHeadLaw ahParse := by
  intro cfg n d0
  refine ⟨fun v e h => by unfold ahParse; simp only [h], fun v t h => ?_, fun i => rfl, fun l => ⟨_, wrap_ok l, fun t h => ?_, fun e h => ?_⟩⟩
  · unfold ahParse; simp only [h]
    rcases grps_ok (addressesOf t.kids) with ⟨gs, e, hg⟩ | ⟨e, h2, hf⟩
    · exact .inl ⟨gs, hg, by rw [e]⟩
    · exact .inr ⟨e, hf, by rw [h2]⟩
  · unfold ahParse ahObjects; simp only [h]
  · unfold ahParse ahObjects; simp only [h]

/-! ### The law leaves one result -/
theorem mb_unique (m : Tok) (a b : Addr) (h : IsMb m a) (g : IsMb m b) : a = b := by
  obtain ⟨⟨d, u, x, h1, h2, h3, rfl⟩, _⟩ := h; obtain ⟨⟨d', u', x', g1, g2, g3, rfl⟩, _⟩ := g
  rw [h1] at g1; rw [h2] at g2; rw [h3] at g3; cases g1; cases g2; cases g3; rfl
theorem mb_not (m : Tok) (a : Addr) (e : AExc) (h : IsMb m a) (g : MbFails m e) : False := by
  obtain ⟨⟨d, u, x, h1, h2, h3, rfl⟩, h4⟩ := h
  rcases g with ⟨y, g, _⟩ | ⟨_, ⟨y, g, _⟩ | ⟨_, ⟨y, g, _⟩ | ⟨x', g3, ⟨d', u', g1, g2, c, hc, hb⟩, _⟩⟩⟩
  · rw [h1] at g; cases g
  · rw [h2] at g; cases g
  · rw [h3] at g; cases g
  · rw [h1] at g1; rw [h2] at g2; rw [h3] at g3; cases g1; cases g2; cases g3
    rcases hb with hb | hb
    · exact (h4 c hc).1 hb
    · exact (h4 c hc).2 hb
theorem first_not {β : Type} {R : Tok → β → Prop} {F : Tok → AExc → Prop} (h : ∀ x r e, R x r → F x e → False) : ∀ (pre : List Tok) (x : Tok) (post : List Tok) (r : List β) (e : AExc), All2 R (pre ++ x :: post) r → F x e → False
  | [], x, _, _, e, .cons a _, f => h x _ e a f
  | _ :: pre, x, post, _, e, .cons _ a, f => first_not h pre x post _ e a f
theorem grp_unique (x : Tok) (a b : Grp) (h : IsGrp x a) (g : IsGrp x b) : a = b := by
  obtain ⟨h1, ms, h2, h3⟩ := h; obtain ⟨g1, ms', g2, g3⟩ := g
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  rw [h1] at g1; rw [h2] at g2; cases g1; cases g2
  exact congrArg (PyLean.CoreLibs.ValMod.Sm.Grp.mk _) (all2_unique mb_unique h3 g3)
theorem grp_not (x : Tok) (a : Grp) (e : AExc) (h : IsGrp x a) (g : GrpFails x e) : False := by
  obtain ⟨h1, ms, h2, h3⟩ := h
  rcases g with ⟨y, g, _⟩ | ⟨_, ⟨y, g, _⟩ | ⟨ms', g, pre, x, post, rfl, _, f⟩⟩
  · rw [h1] at g; cases g
  · rw [h2] at g; cases g
  · rw [h2] at g; cases g; exact first_not mb_not pre x post _ e h3 f
/-- Where CPython raises nothing, what fits the law gives what CPython gives. -/
theorem ah_eq {f : AF} (h : AddrHeadLaw f) (cfg : Cfg) (n : Nat) (v : Str) (d0 : List Defect) (h3 : (ahParse cfg n (.text v) d0).2 = none) : f cfg n (.text v) d0 = ahParse cfg n (.text v) d0 := by
  obtain ⟨a1, a2, _⟩ := h cfg n d0
  obtain ⟨b1, b2, _⟩ := addrHeadLaw_proven cfg n d0
  cases ht : addrValueParser cfg n v with
  | error e => rw [a1 v e ht, b1 v e ht]
  | ok t =>
    rcases b2 v t ht with ⟨gs, p, e⟩ | ⟨x, p, e⟩
    · rcases a2 v t ht with ⟨gs', p', e'⟩ | ⟨x, ⟨pre, y, post, e1, _, e2⟩, e'⟩
      · rw [e, e', all2_unique grp_unique p p']
      · rw [e1] at p; exact (first_not grp_not pre y post _ x p e2).elim
    · rw [e] at h3; cases h3
theorem wrap_unique : ∀ (l : List Item) (gs : List Grp), All2 (fun i g => (∀ a, i = .addr a → g = ⟨none, [a]⟩) ∧ (∀ h, i = .group h → g = h)) l gs → gs = l.map wrap
  | [], _, .nil => rfl
  | i :: l, _, .cons h r => by
    rw [wrap_unique l _ r]
    cases i with
    | addr a => rw [h.1 a rfl]; rfl
    | group g => rw [h.2 g rfl]; rfl
theorem ah_eq2 {f : AF} (h : AddrHeadLaw f) (cfg : Cfg) (n : Nat) (l : List Item) (d0 : List Defect) : f cfg n (.many l) d0 = ahParse cfg n (.many l) d0 := by
  obtain ⟨gs, p, a, b⟩ := (h cfg n d0).2.2.2 l
  cases wrap_unique l gs p
  unfold ahParse ahObjects
  cases ht : addrValueParser cfg n (decodedOf (l.map wrap)) with
  | error e => rw [b e ht]; simp only [ht]
  | ok t => rw [a t ht]; simp only [ht]
end PyLean.TextLibs.Email.Ah
