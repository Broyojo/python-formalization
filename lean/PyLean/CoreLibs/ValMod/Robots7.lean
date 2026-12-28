import PyLean.CoreLibs.ValMod.Robots6
import PyLean.CoreLibs.ValMod.Policy

/-! `str(entry)`, `str(parser)` and what `parse` reads back of them, Lib/urllib/robotparser.py:223-227, 282-297 -/

namespace PyLean.CoreLibs.ValMod.Web

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-- `sep.join(l)` -/
abbrev joinT (sep : T) (l : List T) : T := TextLibs.Url.joinWith sep l
abbrev MS := M (List V × List T) V V
def textOf : Except V V → Option T | .ok (.str t) => some t | _ => none
/-- `str(rule)`, by its body -/
def ruleText (r : V) : Option T := textOf (ruleStr Whd r ⟨[], []⟩).1
def allT (l : List V) (f : V → Option T) : Option (List T) := l.mapM f
def esT (n : String) (a : List V) : Option MS := match n, a with
  | "[]", [] => some fun s => (.ok (.name "ret"), (s.1, []))
  | "iter(_)", [.lst l] => some fun s => (.ok (.name "agents"), (l, s.2))
  | "f'User-agent: {_}'", [.str t] => some fun s => (.ok (.str (cs "User-agent: " ++ t)), s)
  | "f'Crawl-delay: {_}'", [.int i] => some fun s => (.ok (.str (cs "Crawl-delay: " ++ cs (toString i))), s)
  | "f'Request-rate: {_}/{_}'", [.int i, .int j] => some fun s => (.ok (.str (cs "Request-rate: " ++ cs (toString i) ++ 47 :: cs (toString j))), s)
  | "_.append(_)", [.name "ret", .str t] => some fun s => (.ok .none, (s.1, s.2 ++ [t]))
  | "map(_, _)", [.name "str", .lst l] => some fun s => (.ok (.clo "map" [.lst l]), s)
  | "_.extend(_)", [.name "ret", .clo "map" [.lst l]] => some fun s => match l.mapM ruleText with | some ts => (.ok .none, (s.1, s.2 ++ ts)) | none => unmodelled s
  | "'\\n'.join(_)", [.name "ret"] => some fun s => (.ok (.str (joinT [10] s.2)), s)
  | _, _ => none
def esA (n : String) (v : V) : MS := match n, v with
  | "requests", .tup [a, _] => pure a
  | "seconds", .tup [_, b] => pure b
  | n, v => attrV n v
def Wes : World (List V × List T) V := { vW esT cmps with attr := esA, next := fun _ s => match s.1 with | x :: r => (.ok (some x), (r, s.2)) | [] => (.ok none, s) }
/-- An entry as `parse` makes them: a delay and a rate are None or whole numbers, the rules are those of `RuleLine`. -/
structure Plain where
  agents : List T
  rules : List Rule
  delay : Option Int
  rate : Option (Int × Int)
def Plain.ent (p : Plain) : Ent := ⟨p.agents, p.rules.map Rule.v, match p.delay with | some i => .int i | none => .none, match p.rate with | some (i, j) => .tup [.int i, .int j] | none => .none⟩
def rText (r : Rule) : T := (if r.allow = true then cs "Allow: " else cs "Disallow: ") ++ r.path ++ (if r.full = true then [36] else [])
/-- The lines of an entry -/
def Plain.lines (p : Plain) : List T :=
  p.agents.map (cs "User-agent: " ++ ·) ++ (match p.delay with | some i => [cs "Crawl-delay: " ++ cs (toString i)] | none => []) ++
  (match p.rate with | some (i, j) => [cs "Request-rate: " ++ cs (toString i) ++ 47 :: cs (toString j)] | none => []) ++ (if p.rules = [] then [cs "Allow:"] else p.rules.map rText)
def Plain.text (p : Plain) : T := if p.agents = [] then [] else joinT [10] p.lines
theorem mapM_rules (rs : List Rule) : (rs.map Rule.v).mapM ruleText = some (rs.map rText) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.mapM_cons, ih]
    have : ruleText r.v = some (rText r) := by unfold ruleText; rw [ruleStr_v]; rfl
    rw [this]; rfl
theorem entryStr_v (n : Nat) (p : Plain) (hn : p.agents.length < n) (l : List V) (o : List T) : ∃ s', entryStr Wes n p.ent.v (l, o) = (.ok (.str p.text), s') := by
  have a1 : Wes.attr "useragents" p.ent.v = (pure (.lst (p.agents.map .str)) : MS) := rfl
  have a2 : Wes.attr "delay" p.ent.v = (pure p.ent.delay : MS) := rfl
  have a3 : Wes.attr "req_rate" p.ent.v = (pure p.ent.rate : MS) := rfl
  have a4 : Wes.attr "rulelines" p.ent.v = (pure (.lst (p.rules.map Rule.v)) : MS) := rfl
  have a5 : ∀ v, Wes.truth v = (pure (truthV v) : M (List V × List T) V Bool) := fun _ => rfl
  have a6 : ∀ v, Wes.isNone v = isNoneV v := fun _ => id rfl
  have a7 : ∀ t, Wes.s t = .str (cs t) := fun _ => rfl
  have c1 : ∀ s, Wes.call "[]" [] s = (.ok (.name "ret"), (s.1, [])) := fun _ => rfl
  have c2 : ∀ t s, Wes.call "f'User-agent: {_}'" [.str t] s = (.ok (.str (cs "User-agent: " ++ t)), s) := fun _ _ => rfl
  have c3 : ∀ i s, Wes.call "f'Crawl-delay: {_}'" [.int i] s = (.ok (.str (cs "Crawl-delay: " ++ cs (toString i))), s) := fun _ _ => rfl
  have c4 : ∀ i j s, Wes.call "f'Request-rate: {_}/{_}'" [.int i, .int j] s = (.ok (.str (cs "Request-rate: " ++ cs (toString i) ++ 47 :: cs (toString j))), s) := fun _ _ _ => rfl
  have c5 : ∀ t s, Wes.call "_.append(_)" [.name "ret", .str t] s = (.ok .none, (s.1, s.2 ++ [t])) := fun _ _ => rfl
  have c6 : ∀ l s, Wes.call "map(_, _)" [Wes.glob "str", .lst l] s = (.ok (.clo "map" [.lst l]), s) := fun _ _ => rfl
  have c7 : ∀ s, Wes.call "_.extend(_)" [.name "ret", .clo "map" [.lst (p.rules.map Rule.v)]] s = (.ok .none, (s.1, s.2 ++ p.rules.map rText)) := fun s => by
    show (match (p.rules.map Rule.v).mapM ruleText with | some ts => _ | none => _) = _
    rw [mapM_rules]
  have c8 : ∀ s, Wes.call "'\\n'.join(_)" [.name "ret"] s = (.ok (.str (joinT [10] s.2)), s) := fun _ => rfl
  have a8 : ∀ a b, Wes.attr "requests" (.tup [a, b]) = (pure a : MS) := fun _ _ => rfl
  have a9 : ∀ a b, Wes.attr "seconds" (.tup [a, b]) = (pure b : MS) := fun _ _ => rfl
  unfold entryStr
  dsimp only
  by_cases h : p.agents = []
  · refine ⟨(l, o), ?_⟩
    simp only [bind_run, a1, a5, a7, pure_run, h, List.map_nil, truthV, List.isEmpty_nil, Bool.not_true, Bool.not_false, ite_true, Plain.text]; rfl
  · have ht : truthV (.lst (p.agents.map .str)) = true := by cases h2 : p.agents with | nil => exact absurd h2 h | cons _ _ => rfl
    have hf : ∀ (ns : List T) (o : List T), (ns.map V.str).foldl (fun (q : Unit × List T) x => match x with | .str t => ((), q.2 ++ [cs "User-agent: " ++ t]) | _ => q) ((), o) = ((), o ++ ns.map (cs "User-agent: " ++ ·)) := by
      intro ns
      induction ns with
      | nil => intro o; simp
      | cons a ns ih => intro o; rw [List.map_cons, List.foldl_cons]; dsimp only; rw [ih]; simp
    have H := fun body hb => over_pair Wes (.name "agents") (fun _ _ => rfl) (fun s => rfl) body (fun (q : Unit × List T) x => match x with | .str t => ((), q.2 ++ [cs "User-agent: " ++ t]) | _ => q) (fun _ => True) (p.agents.map .str) n () (l, []) trivial hb (by simpa using hn)
    rw [hf] at H
    simp only [bind_run, a1, a5, pure_run, ht, Bool.not_true, Bool.false_eq_true, ite_false, c1, joined, do_]
    rw [H _ ?_]
    · dsimp only
      unfold Plain.text Plain.lines
      rw [ite_eq_right h]
      obtain ⟨ns, rs, d, q⟩ := p
      dsimp only [Plain.ent] at *
      have hr : truthV (.lst (rs.map Rule.v)) = !decide (rs = []) := by cases rs <;> rfl
      cases d <;> rcases q with _ | ⟨i, j⟩ <;> by_cases hrs : rs = [] <;>
        simp only [a2, a3, a4, a5, a6, a7, a8, a9, c3, c4, c5, c6, c7, c8, bind_run, pure_run, isNoneV, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, hr, hrs, decide_true, decide_false, List.nil_append, List.append_nil] <;> exact ⟨_, rfl⟩
    · rintro b g l x hx -
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
      refine ⟨trivial, ?_⟩
      simp only [bind_run, c2, c5, pure_run]

/-! ### str(parser) -/

def fsT (n : String) (a : List V) : Option M1 := match n, a with
  | "[_]", [x] => some (pure (.lst [x]))
  | "_ + _", [.lst a, .lst b] => some (pure (.lst (a ++ b)))
  | "map(_, _)", [.name "str", .lst l] => some (pure (.clo "map" [.lst l]))
  | "filter(_, _)", [.none, .clo "map" [.lst l]] => some (match l.mapM entText with | some ts => pure (.lst ((ts.filter (· ≠ [])).map .str)) | none => unmodelled)
  | "'\\n\\n'.join(_)", [.lst l] => some (match l.mapM (fun x => textOf (.ok x)) with | some ts => pure (.str (joinT [10, 10] ts)) | none => unmodelled)
  | _, _ => none
where
  /-- `str(entry)`, by its body -/
  entText (v : V) : Option T := match v with
    | .obj _ ((_, .lst l) :: _) => textOf (entryStr Wes (l.length + 1) v ([], [])).1
    | _ => none
def Wfs : World St V := vX (also fsT txt) cmps
def fileS (es : List Plain) (d : Option Plain) : V := .obj "RobotFileParser" [("entries", .lst (es.map fun p => p.ent.v)), ("default_entry", match d with | some p => p.ent.v | none => .none)]
/-- The entries, and the default one if there is one; those without an agent are left out; an empty line between two -/
def fileText (es : List Plain) (d : Option Plain) : T := joinT [10, 10] (((es ++ d.toList).filter (·.agents ≠ [])).map Plain.text)
theorem mapM_all {α β γ : Type} (f : α → β) (g : β → Option γ) (h : α → γ) (H : ∀ a, g (f a) = some (h a)) (l : List α) : (l.map f).mapM g = some (l.map h) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.mapM_cons, ih, H]; rfl
theorem ent_text (p : Plain) : fsT.entText p.ent.v = some p.text := by
  unfold fsT.entText
  obtain ⟨s', h⟩ := entryStr_v (p.agents.length + 1) p (Nat.lt_succ_self _) [] []
  show textOf (entryStr Wes ((p.agents.map V.str).length + 1) p.ent.v ([], [])).1 = _
  rw [List.length_map, h]; rfl
theorem text_nil (p : Plain) : p.text = [] ↔ p.agents = [] := by
  unfold Plain.text
  constructor
  · intro h
    by_cases h2 : p.agents = []
    · exact h2
    · rw [ite_eq_right h2] at h
      exfalso
      unfold Plain.lines at h
      cases h3 : p.agents with
      | nil => exact h2 h3
      | cons a as' =>
        rw [h3] at h
        simp only [List.map_cons, List.cons_append] at h
        generalize List.map _ as' ++ _ ++ _ ++ _ = m at h
        cases m <;> simp [TextLibs.Url.joinWith, cs] at h
  · intro h; rw [ite_eq_left h]
theorem fileStr_v (es : List Plain) (d : Option Plain) (s : St) : rpStr Wfs (fileS es d) s = (.ok (.str (fileText es d)), s) := by
  have b1 : Wfs.attr "entries" (fileS es d) = (pure (.lst (es.map fun p => p.ent.v)) : M1) := rfl
  have b2 : Wfs.attr "default_entry" (fileS es d) = (pure (d.elim .none fun p => p.ent.v) : M1) := by cases d <;> rfl
  have c1 : ∀ x, Wfs.call "[_]" [x] = (pure (.lst [x]) : M1) := fun _ => rfl
  have c2 : ∀ a b, Wfs.call "_ + _" [.lst a, .lst b] = (pure (.lst (a ++ b)) : M1) := fun _ _ => rfl
  have c3 : ∀ l, Wfs.call "map(_, _)" [Wfs.glob "str", .lst l] = (pure (.clo "map" [.lst l]) : M1) := fun _ => rfl
  have c4 : ∀ l : List Plain, Wfs.call "filter(_, _)" [Wfs.none, .clo "map" [.lst (l.map fun p => p.ent.v)]] = (pure (.lst (((l.map Plain.text).filter (· ≠ [])).map .str)) : M1) := fun l => by
    show (match (l.map fun p => p.ent.v).mapM fsT.entText with | some ts => _ | none => _) = _
    rw [mapM_all _ _ Plain.text ent_text]
  have c5 : ∀ l : List T, Wfs.call "'\\n\\n'.join(_)" [.lst (l.map .str)] = (pure (.str (joinT [10, 10] l)) : M1) := fun l => by
    show (match (l.map V.str).mapM (fun x => textOf (.ok x)) with | some ts => _ | none => _) = _
    rw [mapM_all V.str (fun x => textOf (.ok x)) id (fun _ => rfl), List.map_id]
  have hf : ∀ l : List Plain, (l.map Plain.text).filter (· ≠ []) = (l.filter (·.agents ≠ [])).map Plain.text := fun l => by
    rw [List.filter_map]; congr 1; refine List.filter_congr fun p _ => ?_
    simp only [Function.comp, ne_eq, decide_not, text_nil]
  have n1 : ∀ p : Plain, Wfs.isNone p.ent.v = false := fun _ => id rfl
  have n2 : Wfs.isNone .none = true := id rfl
  unfold rpStr fileText
  cases d with
  | none =>
    simp only [bind_run, b1, b2, Option.elim_none, pure_run, joined, n2, Bool.not_true, Bool.false_eq_true, ite_false, c3, c4, c5, hf, Option.toList, List.append_nil]
  | some p =>
    simp only [bind_run, b1, b2, Option.elim_some, pure_run, joined, n1, Bool.not_false, ite_true, c1, c2, c3]
    rw [show (es.map fun p => p.ent.v) ++ [p.ent.v] = (es ++ [p]).map fun p => p.ent.v by simp]
    simp only [c4, c5, hf, pure_run, Option.toList]

/-! ### What `parse` reads of it -/

theorem dir_kv (k v : T) (h1 : 58 ∉ k) (h2 : 35 ∉ k) (h3 : 35 ∉ v) (h4 : strip v = v) : dirOf (k ++ 58 :: 32 :: v) = dirKV (lower (strip k)) v := by
  have := dir_line k (32 :: v) [] h1 h2 (by simp [h3]) (.inl rfl)
  rw [List.append_nil] at this
  rw [this]
  have : strip (32 :: v) = strip v := by unfold strip lstrip; rw [List.dropWhile_cons, ite_eq_left (by decide)]
  rw [this, h4]
/-- A text that stays as it is after the colon of a line -/
def Clean (t : T) : Prop := 35 ∉ t ∧ strip t = t
/-- The path of a rule with its sign for the end -/
def Rule.pat (r : Rule) : T := r.path ++ (if r.full = true then [36] else [])
def natT (n : Nat) : T := cs (toString (n : Int))
theorem digits_in (n : Nat) : ∀ c ∈ natT n, 48 ≤ c ∧ c ≤ 57 := by
  intro c hc
  unfold natT cs at hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  have h1 : d ∈ Nat.toDigits 10 n := by simpa [toString, instToStringInt, Int.repr, Nat.repr] using hd
  have h2 := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h1
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h2.1, h2.2⟩
theorem strip_id (t : T) (h : ∀ c ∈ t, isSpace c = false) : strip t = t := by
  have dw : ∀ l : T, (∀ c ∈ l, isSpace c = false) → l.dropWhile isSpace = l := fun l h => by cases l with | nil => rfl | cons a l => rw [List.dropWhile_cons, h a (by simp)]; rfl
  unfold strip rstrip lstrip
  rw [dw t h, dw _ (fun c hc => h c (List.mem_reverse.1 hc)), List.reverse_reverse]
theorem digit_plain : ∀ c, 47 ≤ c ∧ c ≤ 57 → isSpace c = false := by
  intro c h
  have : ∀ c < 58, 47 ≤ c → isSpace c = false := by decide
  exact this c (by omega) h.1
/-- The directives of an entry; one without rules has `Allow:` with nothing -/
def Plain.dirs (ns : List T) (d : Option Nat) (q : Option (Nat × Nat)) (rs : List Rule) : List Dir :=
  (match d with | some i => [.delay (natT i)] | none => []) ++ (match q with | some (i, j) => [.rate (natT i ++ 47 :: natT j)] | none => []) ++
  (if rs = [] then [.rule true []] else rs.map fun r => .rule r.allow r.pat)
def plainOf (ns : List T) (d : Option Nat) (q : Option (Nat × Nat)) (rs : List Rule) : Plain := ⟨ns, rs, d.map Int.ofNat, q.map fun p => ((p.1 : Int), (p.2 : Int))⟩
theorem lines_dirs (ns : List T) (d : Option Nat) (q : Option (Nat × Nat)) (rs : List Rule) (hn : ∀ a ∈ ns, Clean a) (hr : ∀ r ∈ rs, Clean r.pat) :
    (plainOf ns d q rs).lines.map dirOf = ns.map .agent ++ Plain.dirs ns d q rs := by
  have k1 : ∀ v, Clean v → dirOf (cs "User-agent: " ++ v) = .agent v := fun v h => (dir_kv (cs "User-agent") v (by decide) (by decide) h.1 h.2).trans (by rw [show lower (strip (cs "User-agent")) = cs "user-agent" by decide]; rfl)
  have k2 : ∀ v, Clean v → dirOf (cs "Crawl-delay: " ++ v) = .delay v := fun v h => (dir_kv (cs "Crawl-delay") v (by decide) (by decide) h.1 h.2).trans (by rw [show lower (strip (cs "Crawl-delay")) = cs "crawl-delay" by decide]; rfl)
  have k3 : ∀ v, Clean v → dirOf (cs "Request-rate: " ++ v) = .rate v := fun v h => (dir_kv (cs "Request-rate") v (by decide) (by decide) h.1 h.2).trans (by rw [show lower (strip (cs "Request-rate")) = cs "request-rate" by decide]; rfl)
  have k4 : ∀ v, Clean v → dirOf (cs "Allow: " ++ v) = .rule true v := fun v h => (dir_kv (cs "Allow") v (by decide) (by decide) h.1 h.2).trans (by rw [show lower (strip (cs "Allow")) = cs "allow" by decide]; rfl)
  have k5 : ∀ v, Clean v → dirOf (cs "Disallow: " ++ v) = .rule false v := fun v h => (dir_kv (cs "Disallow") v (by decide) (by decide) h.1 h.2).trans (by rw [show lower (strip (cs "Disallow")) = cs "disallow" by decide]; rfl)
  have k6 : dirOf (cs "Allow:") = .rule true [] := by rw [show dirOf (cs "Allow:") = dirKV (cs "allow") [] by unfold dirOf; rfl]; rfl
  have n1 : ∀ n, Clean (natT n) := fun n => ⟨fun h => by have := digits_in n _ h; omega, strip_id _ fun c hc => digit_plain c (by have := digits_in n c hc; omega)⟩
  have n2 : ∀ n m, Clean (natT n ++ 47 :: natT m) := fun n m => by
    have : ∀ c ∈ natT n ++ 47 :: natT m, 47 ≤ c ∧ c ≤ 57 := fun c hc => by
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with h | rfl | h
      · have := digits_in n c h; omega
      · omega
      · have := digits_in m c h; omega
    exact ⟨fun h => by have := this _ h; omega, strip_id _ fun c hc => digit_plain c (this c hc)⟩
  have r1 : (rs.map rText).map dirOf = rs.map fun r => .rule r.allow r.pat := by
    rw [List.map_map]
    refine List.map_congr_left fun r h => ?_
    show dirOf (rText r) = _
    unfold rText
    rw [List.append_assoc]
    cases h2 : r.allow
    · exact k5 _ (hr r h)
    · exact k4 _ (hr r h)
  have a1 : (ns.map (cs "User-agent: " ++ ·)).map dirOf = ns.map .agent := by rw [List.map_map]; exact List.map_congr_left fun a h => k1 a (hn a h)
  have q1 : ∀ i j : Nat, dirOf (cs "Request-rate: " ++ cs (toString (i : Int)) ++ 47 :: cs (toString (j : Int))) = .rate (natT i ++ 47 :: natT j) := fun i j => by rw [List.append_assoc]; exact k3 _ (n2 i j)
  have q3 : ∀ i j : Nat, dirOf (cs "Request-rate: " ++ (cs (toString (i : Int)) ++ 47 :: cs (toString (j : Int)))) = .rate (natT i ++ 47 :: natT j) := fun i j => k3 _ (n2 i j)
  have q2 : ∀ i : Nat, dirOf (cs "Crawl-delay: " ++ cs (toString (i : Int))) = .delay (natT i) := fun i => k2 _ (n1 i)
  unfold Plain.lines plainOf Plain.dirs
  dsimp only
  simp only [List.map_append, a1]
  by_cases h : rs = []
  · subst h; cases d <;> rcases q with _ | ⟨i, j⟩ <;> simp only [Option.map_none, Option.map_some, Int.ofNat_eq_natCast, q3, q2, k6, List.map_cons, List.map_nil, ite_true, List.append_assoc, List.nil_append]
  · simp only [ite_eq_right h, r1]
    cases d <;> rcases q with _ | ⟨i, j⟩ <;> simp only [Option.map_none, Option.map_some, Int.ofNat_eq_natCast, q3, q2, List.map_cons, List.map_nil, List.append_assoc, List.nil_append]
/-- Entries as `parse` makes them: a name at least, texts that a line keeps, and numbers that are not negative -/
structure Kept (p : Plain) (ns : List T) (d : Option Nat) (q : Option (Nat × Nat)) (rs : List Rule) : Prop where
  is : p = plainOf ns d q rs
  some' : ns ≠ []
  names : ∀ a ∈ ns, Clean a
  rules : ∀ r ∈ rs, Clean r.pat
/-- The lines of `str(parser)`: those of the entries with an empty line between two -/
def fileLines : List Plain → List T
  | [] => []
  | [p] => p.lines
  | p :: l => p.lines ++ [] :: fileLines l
theorem lines_ne (p : Plain) : p.lines ≠ [] := by
  unfold Plain.lines
  intro h
  have := congrArg List.length h
  by_cases h2 : p.rules = []
  · rw [ite_eq_left h2] at this; simp at this
  · rw [ite_eq_right h2] at this; simp at this; exact h2 this.2.2.2
/-- The text of the file is these lines, joined by line ends. -/
theorem file_lines (l : List Plain) (h : ∀ p ∈ l, p.agents ≠ []) : fileText l none = joinT [10] (fileLines l) := by
  unfold fileText
  rw [Option.toList, List.append_nil, List.filter_eq_self.2 (by simpa using h)]
  induction l with
  | nil => rfl
  | cons p l ih =>
    have ih := ih (fun x hx => h x (by simp [hx]))
    have hp : p.text = joinT [10] p.lines := by unfold Plain.text; rw [ite_eq_right (h p (by simp))]
    cases l with
    | nil => exact hp
    | cons q l =>
      have e : fileLines (p :: q :: l) = p.lines ++ [] :: fileLines (q :: l) := rfl
      have ne : fileLines (q :: l) ≠ [] := by cases l with | nil => exact lines_ne q | cons r l => simp [fileLines]
      rw [e, show joinT [10] (p.lines ++ [] :: fileLines (q :: l)) = _ from joinWith_app 10 (lines_ne p) (List.cons_ne_nil _ _)]
      have : TextLibs.Url.joinWith [10] ([] :: fileLines (q :: l)) = 10 :: TextLibs.Url.joinWith [10] (fileLines (q :: l)) := by
        cases h2 : fileLines (q :: l) with
        | nil => exact absurd h2 ne
        | cons a m => rfl
      dsimp only [joinT] at ih hp ⊢
      rw [this, ← ih, ← hp]
      simp [TextLibs.Url.joinWith]
/-- `parse` finds in the lines of `str(parser)` the groups of the entries, each with the names and the directives of its entry. -/
theorem read_back (l : List (Plain × Grp)) (h : ∀ x ∈ l, ∃ d q rs, Kept x.1 x.2.1 d q rs ∧ x.2.2 = Plain.dirs x.2.1 d q rs) :
    Cut ((fileLines (l.map Prod.fst)).map dirOf) [] (l.map Prod.snd) := by
  have na : ∀ ns d q rs, ∀ e ∈ Plain.dirs ns d q rs, isAgent e = false ∧ inert e = false := by
    intro ns d q rs e he
    unfold Plain.dirs at he
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · cases d with | none => simp at he | some i => simp at he; subst he; exact ⟨rfl, rfl⟩
    · rcases q with _ | ⟨i, j⟩
      · simp at he
      · simp at he; subst he; exact ⟨rfl, rfl⟩
    · split at he
      · simp at he; subst he; exact ⟨rfl, rfl⟩
      · obtain ⟨r, _, rfl⟩ := List.mem_map.1 he; exact ⟨rfl, rfl⟩
  have one : ∀ x ∈ l, (x.1.lines.map dirOf) = x.2.1.map .agent ++ x.2.2 ∧ (x.1.lines.map dirOf).filter (fun d => !inert d) = x.1.lines.map dirOf := by
    intro x hx
    obtain ⟨d, q, rs, ⟨h1, _, h3, h4⟩, h5⟩ := h x hx
    have e : x.1.lines.map dirOf = x.2.1.map .agent ++ x.2.2 := by rw [h1, h5, lines_dirs _ d q rs h3 h4]
    refine ⟨e, ?_⟩
    rw [e, List.filter_eq_self]
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨t, _, rfl⟩ := List.mem_map.1 ha; rfl
    · rw [h5] at ha; rw [(na _ _ _ _ a ha).2]; rfl
  have d0 : dirOf [] = .skip := rfl
  refine ⟨?_, by simp, ?_, ?_, ?_⟩
  · rw [List.nil_append]
    clear h
    induction l with
    | nil => rfl
    | cons x l ih =>
      have h1 := one x (by simp)
      have ih := ih (fun y hy => one y (by simp [hy]))
      cases l with
      | nil => simp only [List.map_cons, List.map_nil, fileLines, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [h1.2, h1.1]
      | cons y l =>
        rw [List.map_cons (l := y :: l), List.map_cons (l := y :: l), show fileLines (x.1 :: (y :: l).map Prod.fst) = x.1.lines ++ [] :: fileLines ((y :: l).map Prod.fst) from rfl, List.map_append, List.filter_append, h1.2, h1.1,
          List.map_cons, d0, List.filter_cons, List.flatMap_cons]
        rw [show (!inert Dir.skip) = false from rfl]
        simp only [Bool.false_eq_true, ite_false]
        rw [ih]
  · intro g hg; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg; obtain ⟨d, q, rs, h1, _⟩ := h x hx; exact h1.some'
  · intro g hg e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg; obtain ⟨d, q, rs, _, h2⟩ := h x hx; rw [h2] at he; exact (na _ _ _ _ e he).1
  · intro g hg; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((List.dropLast_sublist _).subset hg); obtain ⟨d, q, rs, _, h2⟩ := h x hx; rw [h2]
    unfold Plain.dirs
    by_cases h3 : rs = [] <;> simp [h3]

/-! ### The rules that `parse` keeps -/

/-- `RuleLine(t, b)` is a rule with a pattern, or it is refused; so the entries of `parse` are such as `can_fetch` is spoken of. -/
theorem newRule_v (t : T) (b : Bool) (h : Esc t) :
    (36 ∉ t → ∃ r, NormP (squash t) r ∧ newRule t b = .ok (Rule.v ⟨r, false, b || t.isEmpty⟩)) ∧
    (∀ a w, t = a ++ 36 :: w → 36 ∉ a → (∀ c ∈ w, c = 36 ∨ c = 42) → ∃ r, NormP (squash a) r ∧ newRule t b = .ok (Rule.v ⟨r, true, b⟩)) ∧
    (∀ a w, t = a ++ 36 :: w → 36 ∉ a → (∃ c ∈ w, c ≠ 36 ∧ c ≠ 42) → newRule t b = .error (bad "ValueError" "$ not at the end of path")) := by
  obtain ⟨h1, h2, h3⟩ := ruleInit_law t b ⟨[], []⟩ h
  have made : ∀ (s' : St) r f a, ruleInit Wri (.name "self", .str t, .bool b) ⟨[], []⟩ = (.ok .none, s') → Made s' r f a → newRule t b = .ok (Rule.v ⟨r, f, a⟩) := by
    rintro s' r f a e ⟨m1, m2, m3, m4, m5⟩
    unfold newRule
    rw [e]; dsimp only
    rw [m1, m2, m3]
    by_cases h42 : 42 ∈ r
    · obtain ⟨x, _, hx⟩ := m5 h42
      rw [hx]; simp only [Rule.v, h42, ite_true]; cases f <;> rfl
    · rw [m4 h42]; simp only [Rule.v, h42, ite_false]; rfl
  refine ⟨fun h36 => ?_, fun a w e ha hw => ?_, fun a w e ha hw => ?_⟩
  · obtain ⟨r, s', hr, e, m⟩ := h1 h36; exact ⟨r, hr, made s' _ _ _ e m⟩
  · obtain ⟨r, s', hr, e', m⟩ := h2 a w e ha hw; exact ⟨r, hr, made s' _ _ _ e' m⟩
  · obtain ⟨s', e'⟩ := h3 a w e ha hw
    unfold newRule; rw [show ruleInit Wri (.name "self", .str t, .bool b) ⟨[], []⟩ = _ from e']
end PyLean.CoreLibs.ValMod.Web
