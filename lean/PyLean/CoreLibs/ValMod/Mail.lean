import PyLean.CoreLibs.ValMod.Rich
import PyLean.CoreLibs.ValMod.Policy
import PyLean.CoreLibs.EmailRest.HeaderReg
import PyLean.CoreLibs.EmailRest.Charset
import PyLean.TextLibs.EmailBase

/-! Small functions of email.headerregistry, email.header and email.charset on actual values -/

namespace PyLean.CoreLibs.ValMod.Sm

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over join)
open PyLean.CoreLibs.EmailRest
open PyLean.CoreLibs.EmailMod
open PyLean.TextLibs.Email (isSpecial isDotAtomEnd quoteString makeQuotedPairs)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

def catV : List V → Option T
  | [] => some []
  | .str t :: l => (catV l).map (t ++ ·)
  | _ => none
/-- `sep.join(l)` for texts -/
def joinV (sep : T) : List V → Option T
  | [] => some []
  | [.str t] => some t
  | .str t :: l => (joinV sep l).map (t ++ sep ++ ·)
  | _ => none
def allBlank (t : T) : Bool := !t.isEmpty && t.all isSpace
def showV : V → T | .str t => t | _ => cs "None"
/-- `==` of two lists whose items are compared by `f` -/
def allEq (f : V → V → M1) : List V → List V → M1
  | [], [] => pure (.bool true)
  | a :: l, b :: r => do match ← f a b with | .bool true => allEq f l r | _ => pure (.bool false)
  | _, _ => pure (.bool false)
def mailT (n : String) (a : List V) : Option M1 := match n, a with
  | "parser.DOT_ATOM_ENDS.isdisjoint(_)", [.str t] => some (pure (.bool (!t.any isDotAtomEnd)))
  | "parser.SPECIALS.isdisjoint(_)", [.str t] => some (pure (.bool (!t.any isSpecial)))
  | "parser.quote_string(_)", [.str t] => some (pure (.str (quoteString t)))
  | "_.format(_, _)", [.str f, a, b] => some (if f = cs "{} <{}>" then pure (.str (showV a ++ cs " <" ++ showV b ++ cs ">")) else if f = cs "{}:{};" then pure (.str (showV a ++ cs ":" ++ showV b ++ cs ";")) else unmodelled)
  | "_ == _", [.str a, .str b] => some (pure (.bool (a == b)))
  | "_ == _", [.none, .none] => some (pure (.bool true))
  | "_ == _", [.none, .str _] => some (pure (.bool false))
  | "_ == _", [.str _, .none] => some (pure (.bool false))
  | "_.join(_)", [.str s, .lst l] => some (match joinV s l with | some t => pure (.str t) | none => unmodelled)
  | "_.join(_)", [.str s, .tup l] => some (match joinV s l with | some t => pure (.str t) | none => unmodelled)
  | "_.isspace()", [.str t] => some (pure (.bool (allBlank t)))
  | _, _ => none
table mailT
def mailC (n : String) (a : List V) : Option Bool := match n, a with
  | "isinstance(_, Address)", [.obj c _] => some (c == "Address")
  | "isinstance(_, Address)", [_] => some false
  | "isinstance(_, Group)", [.obj c _] => some (c == "Group")
  | "isinstance(_, Group)", [_] => some false
  | _, _ => none
table mailC
abbrev Wma : World St V := vX (also mailT txt) (alsoT mailC cmps) [] {}
/-- `address.addr_spec` is the property of the class. -/
def specAt (n : String) (v : V) : Option M1 := match n, v with | "addr_spec", v => some (addrSpec Wma v) | _, _ => none
table specAt
def specE : Ext := { at' := specAt }
@[vrun] theorem specE_at (n : String) (a : V) : specE.at' n a = specAt n a := rfl
@[vrun] theorem specE_nm (n : String) (a : List V) : specE.nm n a = none := rfl
@[vrun] theorem specE_tr (a : V) : specE.tr a = none := rfl
abbrev Wmb : World St V := vX (also mailT txt) (alsoT mailC cmps) [] specE
/-- `str(address)` is its `__str__`, and `==` of two tuples of addresses their `__eq__`, one pair after the other. -/
def groupT (n : String) (a : List V) : Option M1 := match n, a with | "_ == _", [.tup a, .tup b] => some (allEq (fun a b => addressEq Wma (a, b)) a b) | _, _ => none
table groupT
def groupE : Ext := { tx := fun v => do match ← addressStr Wmb v with | .str t => pure t | _ => unmodelled }
@[vrun] theorem groupE_tx (v : V) : groupE.tx v = (do match ← addressStr Wmb v with | .str t => pure t | _ => unmodelled) := rfl
@[vrun] theorem groupE_at (n : String) (a : V) : groupE.at' n a = none := rfl
@[vrun] theorem groupE_nm (n : String) (a : List V) : groupE.nm n a = none := rfl
@[vrun] theorem groupE_tr (a : V) : groupE.tr a = none := rfl
@[vrun] theorem noE_at (n : String) (a : V) : ({} : Ext).at' n a = none := rfl
@[vrun] theorem noE_nm (n : String) (a : List V) : ({} : Ext).nm n a = none := rfl
@[vrun] theorem noE_tr (a : V) : ({} : Ext).tr a = none := rfl
abbrev Wmc : World St V := vX (also groupT (also mailT txt)) (alsoT mailC cmps) [] groupE

/-! ### Addresses -/

structure Addr where
  name : T
  user : T
  domain : T
deriving DecidableEq
def Addr.v (a : Addr) : V := .obj "Address" [("display_name", .str a.name), ("username", .str a.user), ("domain", .str a.domain)]
/-- `m` is `t` with a backslash before each quotation mark and backslash, and with no other. -/
inductive Escaped : T → T → Prop
  | nil : Escaped [] []
  | plain (c : Nat) (m t : T) (h : c ≠ 34 ∧ c ≠ 92) (r : Escaped m t) : Escaped (c :: m) (c :: t)
  | pair (c : Nat) (m t : T) (h : c = 34 ∨ c = 92) (r : Escaped m t) : Escaped (92 :: c :: m) (c :: t)
/-- `q` shows the text `t`: `t` itself if it has none of the characters `sp`, else a quoted string of it -/
def Shows (sp : T) (t q : T) : Prop := ((∀ c ∈ t, c ∉ sp) ∧ q = t) ∨ ((∃ c ∈ t, c ∈ sp) ∧ ∃ m, q = 34 :: (m ++ [34]) ∧ Escaped m t)
def dotEnds : T := cs "()<>@,:;\\\"[] \t"
def specials : T := cs "()<>@,:;.\\\"[]"
theorem escaped_iff (t : T) : ∀ m, Escaped m t ↔ m = makeQuotedPairs t := by
  unfold makeQuotedPairs
  induction t with
  | nil => intro m; constructor
           · intro h; cases h; rfl
           · rintro rfl; exact .nil
  | cons c t ih =>
    intro m
    constructor
    · intro h
      cases h with
      | plain _ m _ h r => rw [(ih _).1 r]; simp [h.1, h.2]
      | pair _ m _ h r => rw [(ih _).1 r]; rcases h with rfl | rfl <;> simp
    · rintro rfl
      by_cases h1 : c = 92
      · subst h1; exact .pair _ _ _ (.inr rfl) ((ih _).2 rfl)
      · by_cases h2 : c = 34
        · subst h2; exact .pair _ _ _ (.inl rfl) ((ih _).2 rfl)
        · simp [h1, h2]; exact .plain _ _ _ ⟨h2, h1⟩ ((ih _).2 (by simp))
theorem quote_shows {p : Nat → Bool} {sp : T} (hp : ∀ c, p c = true ↔ c ∈ sp) (t : T) : ∀ q, Shows sp t q ↔ q = if t.any p = true then quoteString t else t := by
  intro q
  unfold Shows
  by_cases h : ∃ c ∈ t, c ∈ sp
  · have h1 : t.any p = true := by rw [List.any_eq_true]; obtain ⟨c, h1, h2⟩ := h; exact ⟨c, h1, (hp c).2 h2⟩
    have h2 : ¬∀ c ∈ t, c ∉ sp := fun h2 => by obtain ⟨c, h3, h4⟩ := h; exact h2 c h3 h4
    simp only [h, h1, h2, false_and, true_and, false_or, ite_true]
    constructor
    · rintro ⟨m, rfl, hm⟩; rw [(escaped_iff _ _).1 hm]; rfl
    · rintro rfl; exact ⟨_, rfl, (escaped_iff _ _).2 rfl⟩
  · have h1 : t.any p = false := by rw [Bool.eq_false_iff]; intro h1; obtain ⟨c, h2, h3⟩ := List.any_eq_true.1 h1; exact h ⟨c, h2, (hp c).1 h3⟩
    have h2 : ∀ c ∈ t, c ∉ sp := fun c hc h3 => h ⟨c, hc, h3⟩
    simp only [h, h1, false_and, or_false, Bool.false_eq_true, ite_false]
    exact ⟨fun h => h.2, fun h => ⟨h2, h⟩⟩
theorem dot_ends (c : Nat) : isDotAtomEnd c = true ↔ c ∈ dotEnds := by
  have h1 : TextLibs.Email.mem "()<>@,:;.\\\"[]" c = decide (c ∈ specials) := List.contains_eq_mem _ _
  have h2 : dotEnds = [40, 41, 60, 62, 64, 44, 58, 59, 92, 34, 91, 93, 32, 9] := by decide
  have h3 : specials = [40, 41, 60, 62, 64, 44, 58, 59, 46, 92, 34, 91, 93] := by decide
  unfold isDotAtomEnd TextLibs.Email.isAtomEnd isSpecial TextLibs.Email.isWsp
  rw [h1, h2, h3]
  simp
  omega
theorem special_ends (c : Nat) : isSpecial c = true ↔ c ∈ specials := by
  have h1 : TextLibs.Email.mem "()<>@,:;.\\\"[]" c = decide (c ∈ specials) := List.contains_eq_mem _ _
  unfold isSpecial
  rw [h1, decide_eq_true_iff]
def userQ (u : T) : T := if u.any isDotAtomEnd = true then quoteString u else u
def nameQ (u : T) : T := if u.any isSpecial = true then quoteString u else u
def specOf (a : Addr) : T := if a.domain = [] then (if userQ a.user = [] then cs "<>" else userQ a.user) else userQ a.user ++ 64 :: a.domain
theorem user_run (e : Ext) (he : e.tr = fun _ => none) (u : T) (s : St) : quoted (vX (also mailT txt) (alsoT mailC cmps) [] e) "parser.DOT_ATOM_ENDS" (.str u) s = (.ok (.str (userQ u)), s) := by
  unfold quoted asks userQ
  run2 [String.reduceAppend, he]
  cases u.any isDotAtomEnd <;> rfl
theorem name_run {l : Tbl St} (hl : l = also mailT txt ∨ l = also groupT (also mailT txt)) (e : Ext) (he : e.tr = fun _ => none) (u : T) (s : St) : quoted (vX l (alsoT mailC cmps) [] e) "parser.SPECIALS" (.str u) s = (.ok (.str (nameQ u)), s) := by
  unfold quoted asks nameQ
  rcases hl with rfl | rfl
  all_goals
    run2 [String.reduceAppend, he]
    cases u.any isSpecial <;> rfl
theorem empty_dec (t : T) : t.isEmpty = decide (t = []) := by cases t <;> rfl
theorem addrSpec_v (s : St) (a : Addr) : addrSpec Wma a.v s = (.ok (.str (specOf a)), s) := by
  unfold addrSpec Addr.v specOf add
  run2 [user_run {} rfl, empty_dec]
  by_cases h : a.domain = [] <;> by_cases h2 : userQ a.user = [] <;> simp [h, h2, pure_run]
  all_goals rfl
/-- `str(address)`: the address alone, or the name before it in < >, with nothing between for an empty address -/
def addrText (a : Addr) : T := if a.name = [] then specOf a else nameQ a.name ++ cs " <" ++ (if specOf a = cs "<>" then [] else specOf a) ++ cs ">"
theorem nameQ_nil (t : T) : nameQ t = [] ↔ t = [] := by
  unfold nameQ
  constructor
  · intro h; split at h
    · simp [quoteString] at h
    · exact h
  · rintro rfl; rfl
theorem addressStr_v (s : St) (a : Addr) : addressStr Wmb a.v s = (.ok (.str (addrText a)), s) := by
  have h1 : specAt "addr_spec" a.v = some (addrSpec Wma a.v) := rfl
  have h2 : specAt "display_name" a.v = none := rfl
  have h3 : attrI "display_name" a.v = pure (.str a.name) := rfl
  unfold addressStr addrText
  run2 [h1, h2, h3, name_run (.inl rfl) specE rfl, empty_dec, addrSpec_v, nameQ_nil, showV]
  by_cases h : a.name = [] <;> by_cases h2 : specOf a = cs "<>" <;> simp [h, h2, pure_run, showV]
  all_goals rfl
theorem addressEq_v (s : St) (a b : Addr) : addressEq Wma (a.v, b.v) s = (.ok (.bool (decide (a = b))), s) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  unfold addressEq sameField andV Addr.v
  run2 [beq_self_eq_true]
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> by_cases h3 : a3 = b3 <;> simp [h1, h2, h3, pure_run, truthV]
/-- What is no Address -/
def Other (c : String) (v : V) : Prop := ∀ l, v ≠ .obj c l
theorem addressEq_other (s : St) (a : Addr) (v : V) (h : Other "Address" v) : addressEq Wma (a.v, v) s = (.ok (.name "NotImplemented"), s) := by
  have : mailC "isinstance(_, Address)" [v] = some false := by
    cases v <;> try rfl
    rename_i c l
    have : c ≠ "Address" := fun e => h l (by rw [e])
    simp [mailC, this]
  unfold addressEq
  run [this]

/-! ### Groups -/

structure Grp where
  name : Option T
  addrs : List Addr
deriving DecidableEq
def optV : Option T → V | some t => .str t | none => .none
def Grp.v (g : Grp) : V := .obj "Group" [("display_name", optV g.name), ("addresses", .tup (g.addrs.map Addr.v))]
theorem allEq_v (s : St) : ∀ l m : List Addr, allEq (fun a b => addressEq Wma (a, b)) (l.map Addr.v) (m.map Addr.v) s = (.ok (.bool (decide (l = m))), s)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by
    simp only [List.map_cons, allEq]
    rw [bind_run, addressEq_v]
    by_cases h : a = b
    · simp only [h, decide_true]; rw [allEq_v s l m]; simp
    · simp only [h, decide_false]; simp [h, pure_run]
theorem groupEq_v (s : St) (a b : Grp) : groupEq Wmc (a.v, b.v) s = (.ok (.bool (decide (a = b))), s) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  unfold groupEq sameField andV Grp.v
  cases a1 <;> cases b1 <;> run2 [beq_self_eq_true, optV, allEq_v]
  · simp
  · simp
  · simp
  · rename_i x y; by_cases h : x = y <;> simp [h]
theorem groupEq_other (s : St) (a : Grp) (v : V) (h : Other "Group" v) : groupEq Wmc (a.v, v) s = (.ok (.name "NotImplemented"), s) := by
  have : mailC "isinstance(_, Group)" [v] = some false := by
    cases v <;> try rfl
    rename_i c l
    have : c ≠ "Group" := fun e => h l (by rw [e])
    simp [mailC, this]
  unfold groupEq
  run [this]
def commas (l : List T) : T := TextLibs.Url.joinWith (cs ", ") l
theorem joinV_v (l : List T) : joinV (cs ", ") (l.map .str) = some (commas l) := by
  unfold commas
  induction l with
  | nil => rfl
  | cons a l ih => cases l with
    | nil => rfl
    | cons b l => simp only [List.map_cons] at ih ⊢; simp only [joinV, ih, TextLibs.Url.joinWith, Option.map_some]
/-- `str(group)`: one address without a name is that address; else the name, None for none, a colon, the addresses after a blank, with a comma and a blank between, and a semicolon -/
def groupTextOf (g : Grp) : T := match g.name, g.addrs with
  | none, [a] => addrText a
  | n, l => (match n with | some n => nameQ n | none => cs "None") ++ cs ":" ++ (if commas (l.map addrText) = [] then [] else 32 :: commas (l.map addrText)) ++ cs ";"
theorem text_v (s : St) (a : Addr) : groupE.tx a.v s = (.ok (addrText a), s) := by run [addressStr_v]
theorem fold_app {α : Type} (f : α → V) (l : List α) : ∀ b : List V, (l.map f).foldl (fun b x => b ++ [x]) b = b ++ l.map f := by
  induction l with
  | nil => simp
  | cons a l ih => intro b; simp [ih]
theorem fmtG : (cs "{}:{};" = cs "{} <{}>") = False := eq_false (by decide)
def txOf (v : V) : T := match (groupE.tx v ⟨[], []⟩).1 with | .ok t => t | .error _ => []
theorem txOf_v (a : Addr) : txOf a.v = addrText a := by unfold txOf; rw [text_v]
theorem groupText_v (n : Nat) (g : Grp) (hn : g.addrs.length < n) : Gives (groupText Wmc n g.v) (.str ((match g.name with | some n => nameQ n | none => cs "None") ++ cs ":" ++ (if commas (g.addrs.map addrText) = [] then [] else 32 :: commas (g.addrs.map addrText)) ++ cs ";")) := fun s => by
  refine ⟨[[]], ?_⟩
  have h1 : attrI "display_name" g.v = pure (optV g.name) := rfl
  have h2 : attrI "addresses" g.v = pure (.tup (g.addrs.map Addr.v)) := rfl
  have h3 : ∀ s : St, over Wmc n (.tup (g.addrs.map Addr.v)) [] (fun l x => do return l ++ [Wmc.str (← Wmc.text x)]) s = (.ok ((g.addrs.map addrText).map .str), { s with cells := s.cells ++ [[]] }) := by
    intro s
    rw [over_x (step := fun l x => l ++ [.str (txOf x)]) n _ (g.addrs.map Addr.v) rfl (by simpa using hn) _ _ (by
      intro l x hx s
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
      run [text_v, txOf_v])]
    rw [List.foldl_map]
    have := fold_app (fun a => V.str (addrText a)) g.addrs []
    rw [List.foldl_map] at this
    simp only [txOf_v, List.map_map]
    rw [this]; rfl
  unfold groupText join add
  cases hn : g.name with
  | none =>
    run2 [h1, h2, ↓h3, hn, fmtG, optV, joinV_v, empty_dec]
    by_cases h : commas (g.addrs.map addrText) = [] <;> simp [h, pure_run, showV]
    all_goals rfl
  | some t =>
    run2 [h1, h2, ↓h3, hn, fmtG, optV, joinV_v, empty_dec, name_run (.inr rfl) groupE rfl]
    by_cases h : commas (g.addrs.map addrText) = [] <;> simp [h, pure_run, showV]
    all_goals rfl
theorem first1 (a : V) : (itemV (.tup [a]) 0 : M1) = pure a := rfl
theorem groupStr_v (n : Nat) (g : Grp) (hn : g.addrs.length < n) : Gives (groupStr Wmc n g.v) (.str (groupTextOf g)) := fun s => by
  have h1 : attrI "display_name" g.v = pure (optV g.name) := rfl
  have h2 : attrI "addresses" g.v = pure (.tup (g.addrs.map Addr.v)) := rfl
  obtain ⟨c, hc⟩ := groupText_v n g hn s
  unfold groupStr groupTextOf idx
  cases hn : g.name with
  | some t => rw [hn] at hc; exact ⟨c, by run2 [h1, h2, hn, optV]; exact hc⟩
  | none =>
    rw [hn] at hc
    match ha : g.addrs with
    | [a] => exact ⟨[], by run2 [h1, h2, hn, optV, ha, List.map_cons, List.map_nil, addressStr_v, ↓first1]; try simp⟩
    | [] => rw [ha] at hc; exact ⟨c, by run2 [h1, h2, hn, optV, ha, List.map_nil]; exact hc⟩
    | a :: b :: l =>
      rw [ha] at hc
      have : ¬((((a :: b :: l).map Addr.v).length : Int) = 1) := by simp; omega
      exact ⟨c, by run2 [h1, h2, hn, optV, ha]; simp only [this, not_false_eq_true, ite_true, ne_eq]; exact hc⟩

/-! ### Header -/

/-- White space, a parenthesis or a backslash -/
theorem nonctext_v (s : St) (p : V) (c : Nat) : nonctext Wma (p, .str [c]) s = (.ok (.bool (decide (isSpace c = true ∨ c = 40 ∨ c = 41 ∨ c = 92))), s) := by
  unfold nonctext TextLibs.Lg.orV TextLibs.Op.oneOf
  unfold seekX seekX seekX seekX
  run2 [allBlank, List.isEmpty_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, show cs "(" = [40] from rfl, show cs ")" = [41] from rfl, show cs "\\" = [92] from rfl]
  cases h : isSpace c <;> by_cases h1 : c = 40 <;> by_cases h2 : c = 41 <;> by_cases h3 : c = 92 <;> simp [h1, h2, h3, pure_run, bind_run]
def partV (p : T × T) : V := .tup [.str p.1, .str p.2]
def PartList (l : List (T × T)) : V := .lst (l.map partV)
def sizeN (k : Int) (n : String) (a : List V) : Option (M St V Int) := match n, a with | "._initial_size", [_] => some (pure k) | _, _ => none
table sizeN
def accE0 (k : Int) : Ext := { nm := sizeN k }
@[vrun] theorem accE0_at (k : Int) (n : String) (a : V) : (accE0 k).at' n a = none := rfl
@[vrun] theorem accE0_nm (k : Int) (n : String) (a : List V) : (accE0 k).nm n a = sizeN k n a := rfl
@[vrun] theorem accE0_tr (k : Int) (a : V) : (accE0 k).tr a = none := rfl
abbrev Wac (k : Int) : World St V := vX (also mailT txt) cmps [] (accE0 k)
def written (l : List (T × T)) : T := l.flatMap fun p => p.1 ++ p.2
def bothOf (v : V) : T := match v with | .tup [.str a, .str b] => a ++ b | _ => []
theorem joined_v (l : List (T × T)) : joinV [] ((l.map fun p => p.1 ++ p.2).map V.str) = some (written l) := by
  unfold written
  induction l with
  | nil => rfl
  | cons a l ih => cases l with
    | nil => simp [joinV]
    | cons b l => simp only [List.map_cons] at ih ⊢; simp only [joinV, ih, Option.map_some, List.flatMap_cons, List.append_nil]
theorem accStr_v {t : TTbl} (e : Ext) (n : Nat) (l : List (T × T)) (hn : l.length < n) : Gives (accStr (vX (also mailT txt) t [] e) n (PartList l)) (.str (written l)) := fun s => by
  refine ⟨[[]], ?_⟩
  unfold accStr overP join PartList
  run []
  rw [over_x (step := fun l x => l ++ [.str (bothOf x)]) n _ (l.map partV) rfl (by simpa using hn) _ _ (by
    intro b x hx s
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    run [partV, bothOf, show cs "" = [] from rfl, joinV, Option.map_some, List.append_nil])]
  rw [List.foldl_map]
  have := fold_app (fun p : T × T => V.str (p.1 ++ p.2)) l []
  rw [List.foldl_map] at this
  simp only [bothOf, partV]
  rw [this]
  have h := joined_v l
  rw [List.map_map] at h
  run [List.nil_append, show cs "" = [] from rfl, show (fun p : T × T => V.str (p.1 ++ p.2)) = V.str ∘ (fun p => p.1 ++ p.2) from rfl, h]
theorem written_len (l : List (T × T)) : ∀ k : Int, l.foldl (fun k p => k + ((p.1.length : Int) + p.2.length)) k = k + (written l).length := by
  unfold written
  induction l with
  | nil => simp
  | cons a l ih => intro k; rw [List.foldl_cons, ih]; simp; omega
theorem accLen_v (k : Int) (n : Nat) (l : List (T × T)) (hn : l.length < n) : Gives (accLen (Wac k) n (PartList l)) (.int (k + (written l).length)) := fun s => by
  refine ⟨[[]], ?_⟩
  have h := over_x (l := also mailT txt) (t := cmps) (g := []) (e := accE0 k) (step := fun k x => k + ((match x with | .tup [.str a, .str b] => (a.length : Int) + b.length | _ => 0) : Int)) n (PartList l) (l.map partV) rfl (by simpa using hn) k (fun k p => do
      let (fws, part) ← (Wac k).pair p
      let a ← (Wac k).num "len(_)" [fws]
      return k + (a + (← (Wac k).num "len(_)" [part]))) (by
    intro b x hx s
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    run [partV]) s
  rw [List.foldl_map] at h
  simp only [partV] at h
  rw [written_len] at h
  unfold accLen PartList
  unfold over PartList at h
  have h0 : newCell (l.map partV) s = (.ok (cellV s.cells.length), { s with cells := s.cells ++ [l.map partV] }) := rfl
  run [elems, Option.map_some, h0] at h
  run [elems, Option.map_some, h0]
  rw [h]
/-- `not self` asks `__len__`, the number of characters and not of parts; `str(self)` is `__str__`. -/
def accE (k : Int) (n : Nat) : Ext := { accE0 k with tr := fun v => some (do match ← accLen (Wac k) n v with | .int i => pure (i != 0) | _ => unmodelled), tx := fun v => do match ← accStr (Wac k) n v with | .str t => pure t | _ => unmodelled }
@[vrun] theorem accE_nm (k : Int) (m : Nat) (n : String) (a : List V) : (accE k m).nm n a = sizeN k n a := rfl
/-- No initial size, and nothing but white space or nothing at all -/
theorem accOnlyws_v (k : Int) (n : Nat) (l : List (T × T)) (hn : l.length < n) : Gives (accOnlyws (vX (also mailT txt) cmps [] (accE k n)) (PartList l)) (.bool (decide (k = 0 ∧ ∀ c ∈ written l, isSpace c = true))) := fun s => by
  unfold accOnlyws
  by_cases hk : k = 0
  · subst hk
    obtain ⟨c, h1⟩ := accLen_v 0 n l hn s
    obtain ⟨d, h2⟩ := accStr_v (t := cmps) (accE0 0) n l hn { s with cells := s.cells ++ c }
    have h3 : ((accE 0 n).tr (PartList l)).getD (pure (truthV (PartList l))) s = (.ok (((0 : Int) + (written l).length) != 0), { s with cells := s.cells ++ c }) := by
      show (do match ← accLen (Wac 0) n (PartList l) with | .int i => pure (i != 0) | _ => unmodelled : M St V Bool) s = _
      rw [bind_run, h1]; rfl
    have h4 : (accE 0 n).tx (PartList l) { s with cells := s.cells ++ c } = (.ok (written l), { s with cells := s.cells ++ c ++ d }) := by
      show (do match ← accStr (Wac 0) n (PartList l) with | .str t => pure t | _ => unmodelled : M St V T) _ = _
      rw [bind_run, h2]; rfl
    by_cases hw : written l = []
    · refine ⟨c, ?_⟩
      run2 [h3]
      simp [hw]
    · refine ⟨c ++ d, ?_⟩
      run2 [h3, h4]
      have : ((0 : Int) + (written l).length != 0) = true := by simp [hw]
      simp only [this]
      have h5 : allBlank (written l) = decide (∀ c ∈ written l, isSpace c = true) := by
        unfold allBlank; rw [Bool.eq_iff_iff]; simp [hw]
      simp [h5]
  · refine ⟨[], ?_⟩
    run []
    simp [hk, pure_run]

/-! ### Charset -/

theorem beq_dec (a b : T) : (a == b) = decide (a = b) := by rw [Bool.eq_iff_iff]; simp

def charE : Ext := { tx := fun v => match v with
  | .str t => pure t
  | v => do match ← charsetRepr Wma v with | .str t => pure t | _ => unmodelled }
@[vrun] theorem charE_at (n : String) (a : V) : charE.at' n a = none := rfl
@[vrun] theorem charE_nm (n : String) (a : List V) : charE.nm n a = none := rfl
@[vrun] theorem charE_tr (a : V) : charE.tr a = none := rfl
@[vrun] theorem charE_str (t : T) : charE.tx (.str t) = pure t := rfl
def Cset (t : T) : V := .obj "Charset" [("input_charset", .str t)]
theorem charE_set (t : T) (s : St) : charE.tx (Cset t) s = (.ok (lower t), s) := rfl
abbrev Wch : World St V := vX (also mailT txt) cmps [] charE
theorem charsetEq_v (s : St) (a b : T) : charsetEq Wch (Cset a, .str b) s = (.ok (.bool (decide (lower a = lower b))), s) ∧ charsetEq Wch (Cset a, Cset b) s = (.ok (.bool (decide (lower a = lower (lower b)))), s) := by
  unfold charsetEq
  constructor <;> run2 [charE_set, beq_dec]
end PyLean.CoreLibs.ValMod.Sm
